module

public import PaperLib.Geometry.Sphere.Circumradius
public import PaperLib.Optimization.Conic.EllipsoidCut
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ellipsoidal Cones, Spherical Circumradius, and Support Theory

Geometry, spectral circumradius, and support properties for ellipsoidal cones in
`EuclideanSpace ℝ (Fin (m + 1))`:
1. `stdEllipsoidalCone`, `ellipsoidalCone`, convexity/closedness/pointedness, and slice bridges.
2. Exact `sphericalCapRadius` and `sphericalCircumradius` (`Real.arctan (Real.sqrt λ_max)`),
   uniqueness of the circumcenter at `U.col 0`, dual support, and angular inclusion.
-/

public section

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Optimization

section Helpers

private lemma mul_transpose_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    U * Uᵀ = 1 := by
  have hd : U.det * U.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hU
  rw [← Matrix.inv_eq_left_inv hU]
  exact Matrix.mul_nonsing_inv U (isUnit_iff_exists_inv.mpr ⟨U.det, hd⟩)

private lemma mulVec_transpose_mulVec_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin k → ℝ) : Uᵀ *ᵥ (U *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma mulVec_mulVec_transpose_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin k → ℝ) : U *ᵥ (Uᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, mul_transpose_one hU, Matrix.one_mulVec]

private lemma dotProduct_transpose_mulVec {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin k → ℝ) : (Uᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (U *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mulVec_self {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x y : Fin k → ℝ) : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_transpose_mulVec, mulVec_mulVec_transpose_one hU]

private lemma inner_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_sq {k : ℕ} (x : Fin k → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by change |x i| ^ 2 = x i * x i; rw [sq_abs, sq]

private lemma norm_toLp_transpose_mulVec {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin k)) : ‖WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_sq,
    dotProduct_transpose_mulVec_self hU, ← norm_toLp_sq x.ofLp]

private lemma norm_toLp_col_zero {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) : ‖WithLp.toLp 2 (U.col 0)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (U.col 0)‖ ^ 2 = 1 := by
    rw [norm_toLp_sq, ← Matrix.mulVec_single_one U 0, ← dotProduct_transpose_mulVec,
      mulVec_transpose_mulVec_one hU, dotProduct_single, Pi.single_eq_same, mul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (U.col 0))]

/-- When `Uᵀ * U = 1`, `WithLp.toLp 2 (U.col 0)` lies on the unit sphere. -/
theorem mem_unitSphere_col_zero {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) :
    WithLp.toLp 2 (U.col 0) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_toLp_col_zero hU)

private lemma inner_toLp_col_zero {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ = (Uᵀ *ᵥ δ.ofLp) 0 := by
  rw [inner_eq_dotProduct,
    show (WithLp.toLp 2 (U.col 0)).ofLp = U *ᵥ Pi.single 0 (1 : ℝ) from
      (Matrix.mulVec_single_one U 0).symm,
    ← dotProduct_transpose_mulVec, dotProduct_single, mul_one]

private lemma inner_eq_zero_add_tail {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) (δ c : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪δ, c⟫_ℝ = (Uᵀ *ᵥ δ.ofLp) 0 * (Uᵀ *ᵥ c.ofLp) 0 +
      Fin.tail (Uᵀ *ᵥ δ.ofLp) ⬝ᵥ Fin.tail (Uᵀ *ᵥ c.ofLp) := by
  rw [inner_eq_dotProduct, ← dotProduct_transpose_mulVec_self hU, dotProduct, Fin.sum_univ_succ]
  rfl

private noncomputable def orthLinearIsometryEquiv {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU⟩

private lemma orthLinearIsometryEquiv_apply {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin k)) :
    orthLinearIsometryEquiv hU x = WithLp.toLp 2 (U *ᵥ x.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply _ x

private lemma orthLinearIsometryEquiv_symm_apply {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin k)) :
    (orthLinearIsometryEquiv hU).symm x = WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp) := by
  apply (orthLinearIsometryEquiv hU).injective
  rw [LinearIsometryEquiv.apply_symm_apply, orthLinearIsometryEquiv_apply]
  ext i; exact (congrFun (mulVec_mulVec_transpose_one hU x.ofLp) i).symm

private lemma orthLinearIsometryEquiv_unitSphere_single_zero {m : ℕ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1) :
    (orthLinearIsometryEquiv hU).unitSphereEquiv ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ =
      ⟨WithLp.toLp 2 (U.col 0), mem_unitSphere_col_zero hU⟩ := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, orthLinearIsometryEquiv_apply]
  ext i; change (U *ᵥ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)).ofLp) i = (U.col 0) i
  rw [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]

private lemma diagonal_inv_of_ne_zero {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i)

private lemma dotProduct_diagonal_self {k : ℕ} (d x : Fin k → ℝ) :
    x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i : Fin k, d i * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_comm_hermitian {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (x y : Fin k → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have hT : Aᵀ = A := by simpa using hA.eq
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]

private lemma eigenvaluesInc_pos_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (i : Fin k) : 0 < hA.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩ := by
  have h := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _)
    (⟨i.1, by simp⟩ : Fin (Fintype.card (Fin k))).rev)
  simpa [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues] using h

end Helpers

/-! ### 1. Standard-Position and Rotated Ellipsoidal Cones -/

section EllipsoidalConeDefs

/-- Standard-position ellipsoidal cone
`{c | 0 ≤ c 0 ∧ (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) ≤ (c 0) ^ 2}`. -/
noncomputable def stdEllipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {c | 0 ≤ c 0 ∧ (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) ≤ (c 0) ^ 2}

/-- Defining formula for `Optimization.stdEllipsoidalCone`. -/
theorem stdEllipsoidalCone_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : stdEllipsoidalCone W =
    {c | 0 ≤ c 0 ∧ (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) ≤ (c 0) ^ 2} := by rfl

/-- Membership characterization for `Optimization.stdEllipsoidalCone`. -/
@[simp, grind =] theorem mem_stdEllipsoidalCone_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1))} : c ∈ stdEllipsoidalCone W ↔
      0 ≤ c 0 ∧ (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) ≤ (c 0) ^ 2 := by rfl

/-- The origin belongs to `stdEllipsoidalCone W`. -/
theorem zero_mem_stdEllipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ stdEllipsoidalCone W := by
  simp [stdEllipsoidalCone_def, show Fin.tail (0 : Fin (m + 1) → ℝ) = 0 from rfl]

/-- `stdEllipsoidalCone W` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_stdEllipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (ht : 0 ≤ t) {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c ∈ stdEllipsoidalCone W) :
    t • c ∈ stdEllipsoidalCone W := by
  rw [mem_stdEllipsoidalCone_iff] at hc ⊢; refine ⟨mul_nonneg ht hc.1, ?_⟩
  rw [show Fin.tail (t • c).ofLp = t • Fin.tail c.ofLp from rfl, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, PiLp.smul_apply, smul_eq_mul,
    mul_pow]; nlinarith [sq_nonneg t, hc.2]

private lemma add_mem_stdEllipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {c₁ c₂ : EuclideanSpace ℝ (Fin (m + 1))} (hc₁ : c₁ ∈ stdEllipsoidalCone W)
    (hc₂ : c₂ ∈ stdEllipsoidalCone W) : c₁ + c₂ ∈ stdEllipsoidalCone W := by
  rw [mem_stdEllipsoidalCone_iff] at hc₁ hc₂ ⊢; refine ⟨add_nonneg hc₁.1 hc₂.1, ?_⟩
  set v₁ := Fin.tail c₁.ofLp; set v₂ := Fin.tail c₂.ofLp
  have hcs : (v₁ ⬝ᵥ (W⁻¹ *ᵥ v₂)) ^ 2 ≤ (v₁ ⬝ᵥ (W⁻¹ *ᵥ v₁)) * (v₂ ⬝ᵥ (W⁻¹ *ᵥ v₂)) := by
    simpa [star_trivial, sq] using hW.inv.star_dotProduct_mulVec_mul_le v₁ v₂
  have hcross : v₁ ⬝ᵥ (W⁻¹ *ᵥ v₂) ≤ c₁ 0 * c₂ 0 := by
    nlinarith [hcs, mul_le_mul hc₁.2 hc₂.2 (hW.inv.posSemidef.dotProduct_mulVec_nonneg v₂)
      (sq_nonneg _), mul_nonneg hc₁.1 hc₂.1]
  have hsymm : v₂ ⬝ᵥ (W⁻¹ *ᵥ v₁) = v₁ ⬝ᵥ (W⁻¹ *ᵥ v₂) := by
    rw [← dotProduct_mulVec_comm_hermitian hW.inv.isHermitian, dotProduct_comm]
  change (v₁ + v₂) ⬝ᵥ (W⁻¹ *ᵥ (v₁ + v₂)) ≤ (c₁ 0 + c₂ 0) ^ 2
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
  nlinarith [hc₁.2, hc₂.2, hcross]

private noncomputable def stdEllipsoidalConvexCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) : ConvexCone ℝ (EuclideanSpace ℝ (Fin (m + 1))) where
  carrier := stdEllipsoidalCone W
  smul_mem' _ hr _ hc := smul_mem_stdEllipsoidalCone hr.le hc
  add_mem' _ hx _ hy := add_mem_stdEllipsoidalCone hW hx hy

/-- For positive definite `W`, `stdEllipsoidalCone W` is convex. -/
theorem convex_stdEllipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) :
    Convex ℝ (stdEllipsoidalCone W) := (stdEllipsoidalConvexCone hW).convex

/-- `stdEllipsoidalCone W` is closed in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isClosed_stdEllipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    IsClosed (stdEllipsoidalCone W) :=
  let L0 : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ := ⟨⟨fun c ↦ c 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L1 : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨⟨fun c ↦ WithLp.toLp 2 (Fin.tail c.ofLp), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L2 : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨⟨fun c ↦ WithLp.toLp 2 (W⁻¹ *ᵥ Fin.tail c.ofLp), fun _ _ ↦ by
        ext i; exact congrFun (Matrix.mulVec_add W⁻¹ _ _) i⟩,
      fun r _ ↦ by ext i; exact congrFun (Matrix.mulVec_smul W⁻¹ r _) i⟩
  have hquad : Continuous fun c : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) := by
    rw [show (fun c ↦ (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp)) = fun c ↦ ⟪L1 c, L2 c⟫_ℝ
      from funext fun c ↦ (inner_eq_dotProduct (L1 c) (L2 c)).symm]
    exact L1.continuous_of_finiteDimensional.inner L2.continuous_of_finiteDimensional
  (isClosed_le continuous_const L0.continuous_of_finiteDimensional).inter
    (isClosed_le hquad (L0.continuous_of_finiteDimensional.pow 2))

/-- For positive definite `W`, `stdEllipsoidalCone W` is pointed. -/
theorem pointed_stdEllipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c ∈ stdEllipsoidalCone W)
    (hnc : -c ∈ stdEllipsoidalCone W) : c = 0 := by
  rw [mem_stdEllipsoidalCone_iff] at hc hnc
  have hc0 : c 0 = 0 := by linarith [hc.1, show (-c) 0 = -c 0 from rfl, hnc.1]
  have htail0 : Fin.tail c.ofLp = 0 := by
    by_contra hne
    have hpos : 0 < (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) := by
      simpa using hW.inv.dotProduct_mulVec_pos hne
    linarith [show (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp) ≤ 0 by simpa [hc0] using hc.2]
  ext i; exact Fin.cases hc0 (fun j ↦ congrFun htail0 j) i

/-- The unit sphere section of `stdEllipsoidalCone W` is weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_sphere_inter_stdEllipsoidalCone {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) :
    InnerProductGeometry.IsWeaklyGeodesicallyConvex
      {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (c : EuclideanSpace ℝ (Fin (m + 1))) ∈ stdEllipsoidalCone W} :=
  InnerProductGeometry.isWeaklyGeodesicallyConvex_of_sub_sphere_inter_cone
    (stdEllipsoidalConvexCone hW) fun _ hx hnx ↦ pointed_stdEllipsoidalCone hW hx hnx

/-- Projecting `c ∈ stdEllipsoidalCone W` with `0 < c 0` yields `(c 0)⁻¹ • tail c ∈ slice W`. -/
theorem tail_div_mem_ellipsoidSlice_of_mem_stdEllipsoidalCone {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {c : EuclideanSpace ℝ (Fin (m + 1))}
    (hc : c ∈ stdEllipsoidalCone W) (hc0 : 0 < c 0) :
    (c 0)⁻¹ • Fin.tail c.ofLp ∈ ellipsoidSlice W := by
  rw [mem_stdEllipsoidalCone_iff] at hc
  rw [mem_ellipsoidSlice_iff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hc.2 (sq_nonneg (c 0)⁻¹)
  calc (c 0)⁻¹ * ((c 0)⁻¹ * ((Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp)))
      ≤ (c 0)⁻¹ ^ 2 * (c 0) ^ 2 := by nlinarith
    _ = 1 := by field_simp [hc0.ne']

/-- Lifting `(c 0)⁻¹ • Fin.tail c.ofLp ∈ ellipsoidSlice W` with `0 < c 0` gives
`c ∈ stdEllipsoidalCone W`. -/
theorem mem_stdEllipsoidalCone_of_tail_div_mem_ellipsoidSlice {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {c : EuclideanSpace ℝ (Fin (m + 1))} (hc0 : 0 < c 0)
    (hv : (c 0)⁻¹ • Fin.tail c.ofLp ∈ ellipsoidSlice W) : c ∈ stdEllipsoidalCone W := by
  rw [mem_ellipsoidSlice_iff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at hv
  rw [mem_stdEllipsoidalCone_iff]; refine ⟨hc0.le, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg (c 0))
  calc (Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp)
      = (c 0) ^ 2 * ((c 0)⁻¹ * ((c 0)⁻¹ * ((Fin.tail c.ofLp) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail c.ofLp)))) := by
        field_simp [hc0.ne']
    _ ≤ (c 0) ^ 2 * 1 := h1
    _ = (c 0) ^ 2 := mul_one _

/-- Rotated ellipsoidal cone `{c | WithLp.toLp 2 (Uᵀ *ᵥ c.ofLp) ∈ stdEllipsoidalCone W}`. -/
noncomputable def ellipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {c | WithLp.toLp 2 (Uᵀ *ᵥ c.ofLp) ∈ stdEllipsoidalCone W}

/-- Defining formula for `Optimization.ellipsoidalCone`. -/
theorem ellipsoidalCone_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ellipsoidalCone W U = {c | WithLp.toLp 2 (Uᵀ *ᵥ c.ofLp) ∈ stdEllipsoidalCone W} := by rfl

/-- Membership characterization for `Optimization.ellipsoidalCone`. -/
@[simp, grind =] theorem mem_ellipsoidalCone_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (m + 1))} :
    c ∈ ellipsoidalCone W U ↔ 0 ≤ (Uᵀ *ᵥ c.ofLp) 0 ∧
      (Fin.tail (Uᵀ *ᵥ c.ofLp)) ⬝ᵥ (W⁻¹ *ᵥ Fin.tail (Uᵀ *ᵥ c.ofLp)) ≤
        ((Uᵀ *ᵥ c.ofLp) 0) ^ 2 := by rfl

/-- An unrotated ellipsoidal cone (`U = 1`) equals `stdEllipsoidalCone W`. -/
@[simp, grind =] theorem ellipsoidalCone_one {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    ellipsoidalCone W (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = stdEllipsoidalCone W := by
  ext c; simp [ellipsoidalCone_def]

/-- When `Uᵀ * U = 1`, `c ∈ ellipsoidalCone W U ↔ WithLp.toLp 2 (U⁻¹ *ᵥ c.ofLp) ∈ ...`. -/
theorem mem_ellipsoidalCone_iff_inv {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {c : EuclideanSpace ℝ (Fin (m + 1))} :
    c ∈ ellipsoidalCone W U ↔ WithLp.toLp 2 (U⁻¹ *ᵥ c.ofLp) ∈ stdEllipsoidalCone W := by
  rw [Matrix.inv_eq_left_inv hU]; rfl

/-- Forward-rotation membership characterization when `Uᵀ * U = 1`. -/
theorem mulVec_mem_ellipsoidalCone_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {y : EuclideanSpace ℝ (Fin (m + 1))} :
    WithLp.toLp 2 (U *ᵥ y.ofLp) ∈ ellipsoidalCone W U ↔ y ∈ stdEllipsoidalCone W := by
  simp [ellipsoidalCone_def, mulVec_transpose_mulVec_one hU]

/-- The origin belongs to `ellipsoidalCone W U`. -/
theorem zero_mem_ellipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ ellipsoidalCone W U := by
  simp [ellipsoidalCone_def, show Fin.tail (0 : Fin (m + 1) → ℝ) = 0 from rfl]

private def rotLinearMap {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun c := WithLp.toLp 2 (Uᵀ *ᵥ c.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]

/-- `ellipsoidalCone W U` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_ellipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c ∈ ellipsoidalCone W U) :
    t • c ∈ ellipsoidalCone W U := by
  change rotLinearMap U (t • c) ∈ stdEllipsoidalCone W
  rw [map_smul]; exact smul_mem_stdEllipsoidalCone ht hc

/-- For positive definite `W`, `ellipsoidalCone W U` is convex. -/
theorem convex_ellipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Convex ℝ (ellipsoidalCone W U) :=
  (convex_stdEllipsoidalCone hW).linear_preimage (rotLinearMap U)

/-- `ellipsoidalCone W U` is closed. -/
theorem isClosed_ellipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : IsClosed (ellipsoidalCone W U) :=
  (isClosed_stdEllipsoidalCone W).preimage (rotLinearMap U).continuous_of_finiteDimensional

/-- For positive definite `W` and orthogonal `U`, `ellipsoidalCone W U` is pointed. -/
theorem pointed_ellipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c ∈ ellipsoidalCone W U)
    (hnc : -c ∈ ellipsoidalCone W U) : c = 0 := by
  have hnc' : -rotLinearMap U c ∈ stdEllipsoidalCone W := by rw [← map_neg]; exact hnc
  have hmul : Uᵀ *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp (pointed_stdEllipsoidalCone hW hc hnc')
  ext i; have hback := congrFun (mulVec_mulVec_transpose_one hU c.ofLp) i
  rw [hmul, Matrix.mulVec_zero] at hback; exact hback.symm

/-- For positive definite `W` and orthogonal `U`, the unit sphere section of
`ellipsoidalCone W U` is weakly geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_sphere_inter_ellipsoidalCone {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) : InnerProductGeometry.IsWeaklyGeodesicallyConvex
      {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (c : EuclideanSpace ℝ (Fin (m + 1))) ∈ ellipsoidalCone W U} :=
  InnerProductGeometry.isWeaklyGeodesicallyConvex_of_sub_sphere_inter_cone
    { carrier := ellipsoidalCone W U
      smul_mem' := fun _ hr _ hc ↦ smul_mem_ellipsoidalCone hr.le hc
      add_mem' := fun x hx y hy ↦ by
        change rotLinearMap U (x + y) ∈ stdEllipsoidalCone W
        rw [map_add]; exact add_mem_stdEllipsoidalCone hW hx hy }
    fun _ hx hnx ↦ pointed_ellipsoidalCone hW hU hx hnx

/-- When `Uᵀ * U = 1`, `WithLp.toLp 2 (U.col 0) ∈ ellipsoidalCone W U`. -/
theorem axis_mem_ellipsoidalCone {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1) :
    WithLp.toLp 2 (U.col 0) ∈ ellipsoidalCone W U := by
  rw [mem_ellipsoidalCone_iff, ← Matrix.mulVec_single_one U 0, mulVec_transpose_mulVec_one hU,
    show Fin.tail (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) = 0 from by ext i; simp [Fin.tail]]
  simp

end EllipsoidalConeDefs

/-! ### 2. Spherical Circumradius, Circumcenter, and Support Function -/

section CircumradiusAndSupport

private lemma eigenvaluesInc_last_diagonal_eq_sup' {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ) :
    (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w := by
  set hD := Matrix.isHermitian_diagonal w
  set lam := hD.eigenvaluesInc ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
  set supw := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
    let j0 : Fin m := e ⟨0, Fintype.card_pos⟩; let v := hD.eigenvectorBasis j0
    have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      rw [← norm_toLp_sq, show WithLp.toLp 2 v.ofLp = v from rfl,
        hD.eigenvectorBasis.norm_eq_one j0, one_pow]
    have heig : hD.eigenvalues j0 = lam := by
      rw [show lam = hD.eigenvaluesInc ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos
          Nat.one_pos⟩ from congrArg hD.eigenvaluesInc (Fin.ext (by simp)),
        Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]
      dsimp only [j0]; rw [e.symm_apply_apply]; congr 1
      exact Fin.ext (by simp [Fin.val_rev]; omega)
    have hdot : v.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp) = lam := by
      rw [← heig, hD.mulVec_eigenvectorBasis j0, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    calc lam = ∑ i : Fin m, w i * (v.ofLp i) ^ 2 := by rw [← hdot, dotProduct_diagonal_self]
      _ ≤ ∑ i : Fin m, supw * (v.ofLp i) ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (sq_nonneg _)
      _ = supw := by
          rw [← Finset.mul_sum, show ∑ i : Fin m, (v.ofLp i) ^ 2 = 1 by
            simpa [dotProduct, sq] using hv_norm, mul_one]
  · have hne : (Pi.single i (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 i; simp at h1
    have hray := hD.rayleighQuotient_le_eigenvaluesInc_last hne
    rw [show (⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin m))) = ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ from
      Fin.ext (by simp)] at hray
    simpa [Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using hray

private lemma stdEllipsoidalCone_capRadius_single_zero_le {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {c : EuclideanSpace ℝ (Fin (m + 1))}
    (hc : c ∈ stdEllipsoidalCone (Matrix.diagonal w)) :
    InnerProductGeometry.sphericalRayAngle c (EuclideanSpace.single 0 (1 : ℝ)) ≤
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  set lam := (Matrix.isHermitian_diagonal w).eigenvaluesInc
    ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
  have hlam_eq : lam = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w :=
    eigenvaluesInc_last_diagonal_eq_sup' hm w
  have hlam_pos : 0 < lam := hlam_eq ▸ lt_of_lt_of_le (hw ⟨0, hm⟩)
    (Finset.le_sup' w (Finset.mem_univ ⟨0, hm⟩))
  by_cases hc0 : c = 0
  · subst hc0; rw [InnerProductGeometry.sphericalRayAngle_zero_left]
    exact Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  · have hc_pos : 0 < c 0 := lt_of_le_of_ne hc.1 fun h0 ↦ hc0 (pointed_stdEllipsoidalCone
      (Matrix.PosDef.diagonal hw) hc (by
        rw [mem_stdEllipsoidalCone_iff, show (-c) 0 = -c 0 from rfl, ← h0, neg_zero]
        refine ⟨le_rfl, ?_⟩
        rw [show Fin.tail (-c).ofLp = -Fin.tail c.ofLp from rfl, Matrix.mulVec_neg,
          neg_dotProduct, dotProduct_neg, neg_neg]
        simpa [← h0] using hc.2))
    rw [mem_stdEllipsoidalCone_iff, diagonal_inv_of_ne_zero (fun i ↦ (hw i).ne'),
      dotProduct_diagonal_self] at hc
    have h1 : lam⁻¹ * ∑ i : Fin m, (Fin.tail c.ofLp i) ^ 2 ≤
        ∑ i : Fin m, (w i)⁻¹ * (Fin.tail c.ofLp i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
        (sq_nonneg _)
      rw [inv_le_inv₀ hlam_pos (hw i), hlam_eq]; exact Finset.le_sup' w (Finset.mem_univ i)
    have htail_le : ∑ i : Fin m, (Fin.tail c.ofLp i) ^ 2 ≤ lam * (c 0) ^ 2 := by
      calc ∑ i : Fin m, (Fin.tail c.ofLp i) ^ 2
          = lam * (lam⁻¹ * ∑ i : Fin m, (Fin.tail c.ofLp i) ^ 2) := by field_simp [hlam_pos.ne']
        _ ≤ lam * (c 0) ^ 2 := mul_le_mul_of_nonneg_left (h1.trans hc.2) hlam_pos.le
    have hnorm_sq : ‖c‖ ^ 2 ≤ (1 + lam) * (c 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp only [Real.norm_eq_abs, sq_abs]
      change (c 0) ^ 2 + ∑ i : Fin m, (Fin.tail c.ofLp i) ^ 2 ≤ (1 + lam) * (c 0) ^ 2
      linarith only [htail_le]
    have hnorm_le : ‖c‖ ≤ Real.sqrt (1 + lam) * c 0 := by
      rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_sq hc_pos.le,
        ← Real.sqrt_mul (by linarith only [hlam_pos] : 0 ≤ 1 + lam)]
      exact Real.sqrt_le_sqrt hnorm_sq
    have hcos_le : Real.cos (Real.arctan (Real.sqrt lam)) ≤
        ⟪‖c‖⁻¹ • c, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
      rw [Real.cos_arctan, Real.sq_sqrt hlam_pos.le, real_inner_smul_left,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, ← div_eq_inv_mul,
        div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hlam_pos])) (norm_pos_iff.mpr hc0)]
      simpa [mul_comm] using hnorm_le
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hc0 (by simp)]
    have harccos := Real.arccos_le_arccos hcos_le
    rwa [Real.arccos_cos (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
      ((Real.arctan_lt_pi_div_two _).le.trans (by linarith only [Real.pi_pos]))] at harccos

private lemma cos_capRadius_le_inner {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hxS : x ∈ S) (hx_norm : ‖x‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Real.cos (InnerProductGeometry.sphericalCapRadius S u) ≤
      ⟪x, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_norm; exact zero_ne_one hx_norm
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hle := InnerProductGeometry.le_sphericalCapRadius_of_mem hxS u
  rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hx_ne hu_norm, hx_norm, inv_one,
    one_smul] at hle
  have hIcc : ⟪x, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]
    simpa [hx_norm, hu_norm] using abs_real_inner_le_norm x (u : EuclideanSpace ℝ (Fin (m + 1)))
  calc Real.cos (InnerProductGeometry.sphericalCapRadius S u)
      ≤ Real.cos (Real.arccos ⟪x, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
          (InnerProductGeometry.sphericalCapRadius_le_pi _ _) hle
    _ = ⟪x, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := Real.cos_arccos hIcc.1 hIcc.2

private lemma stdEllipsoidalCone_lower_bound {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) ≤
      InnerProductGeometry.sphericalCapRadius (Metric.sphere 0 1 ∩
        stdEllipsoidalCone (Matrix.diagonal w)) u ∧
      (InnerProductGeometry.sphericalCapRadius (Metric.sphere 0 1 ∩
        stdEllipsoidalCone (Matrix.diagonal w)) u ≤ Real.arctan (Real.sqrt
          ((Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨m - 1, by rw [Fintype.card_fin]; omega⟩))
        → u = ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩) := by
  set lam := (Matrix.isHermitian_diagonal w).eigenvaluesInc
    ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w
  have hw0 : w i0 = lam := hi0.symm.trans (eigenvaluesInc_last_diagonal_eq_sup' hm w).symm
  have hlam_pos : 0 < lam := hw0 ▸ hw i0
  set r := Real.sqrt (1 + lam)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith only [hlam_pos])
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let ei : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i0.succ (Real.sqrt lam)
  have he_orth : ⟪e0, ei⟫_ℝ = 0 := by
    simp [e0, ei, EuclideanSpace.inner_single_left, (Fin.succ_ne_zero i0).symm]
  have hnorm_vec : ∀ s : ℝ, s ^ 2 = 1 → ‖r⁻¹ • (e0 + s • ei)‖ = 1 := fun s hs2 ↦ by
    have hsq : ‖r⁻¹ • (e0 + s • ei)‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt (by linarith only [hlam_pos]), norm_add_sq_real, real_inner_smul_right,
        he_orth, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs2, one_mul,
        show ‖e0‖ = 1 by simp [e0],
        show ‖ei‖ = Real.sqrt lam by simp [ei, Real.norm_of_nonneg (Real.sqrt_nonneg _)],
        one_pow, Real.sq_sqrt hlam_pos.le]
      field_simp [(by linarith only [hlam_pos] : 1 + lam ≠ 0)]; ring
    nlinarith [norm_nonneg (r⁻¹ • (e0 + s • ei))]
  have hc_cone : ∀ s : ℝ, s ^ 2 = 1 →
      r⁻¹ • (e0 + s • ei) ∈ stdEllipsoidalCone (Matrix.diagonal w) := fun s hs2 ↦ by
    refine smul_mem_stdEllipsoidalCone (inv_nonneg.mpr hr_pos.le) ?_
    rw [mem_stdEllipsoidalCone_iff, diagonal_inv_of_ne_zero (fun i ↦ (hw i).ne')]
    have htail : Fin.tail (e0 + s • ei).ofLp = Pi.single i0 (s * Real.sqrt lam) := by
      ext j; change e0 j.succ + s * ei j.succ = (Pi.single i0 (s * Real.sqrt lam) : Fin m → ℝ) j
      simp [e0, ei, EuclideanSpace.single, Pi.single_apply, eq_comm]
    rw [show (e0 + s • ei) 0 = 1 by simp [e0, ei], htail, Matrix.diagonal_mulVec_single,
      dotProduct_single, Pi.single_eq_same]
    refine ⟨zero_le_one, ?_⟩
    rw [show s * Real.sqrt lam * ((w i0)⁻¹ * (s * Real.sqrt lam)) =
      s ^ 2 * ((w i0)⁻¹ * (Real.sqrt lam) ^ 2) by ring, hs2, Real.sq_sqrt hlam_pos.le, hw0,
      inv_mul_cancel₀ hlam_pos.ne']; norm_num
  let cpos := r⁻¹ • (e0 + (1 : ℝ) • ei); let cneg := r⁻¹ • (e0 + (-1 : ℝ) • ei)
  have hcpos_n := hnorm_vec 1 (by norm_num); have hcneg_n := hnorm_vec (-1) (by norm_num)
  have hcpos_m : cpos ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩
      stdEllipsoidalCone (Matrix.diagonal w) :=
    ⟨mem_sphere_zero_iff_norm.mpr hcpos_n, hc_cone 1 (by norm_num)⟩
  have hcneg_m : cneg ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩
      stdEllipsoidalCone (Matrix.diagonal w) :=
    ⟨mem_sphere_zero_iff_norm.mpr hcneg_n, hc_cone (-1) (by norm_num)⟩
  have hsum_inner : ⟪cpos, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ +
      ⟪cneg, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ =
      2 * r⁻¹ * (u : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
    have hvec : cpos + cneg = (2 * r⁻¹) • e0 := by
      dsimp only [cpos, cneg]; rw [← smul_add, add_add_add_comm, ← add_smul, add_neg_cancel,
        zero_smul, add_zero, ← two_smul ℝ, smul_smul]; ring_nf
    rw [← inner_add_left, hvec, real_inner_smul_left,
      show ⟪e0, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = (u : EuclideanSpace ℝ (Fin (m + 1))) 0
        from by simp [e0, EuclideanSpace.inner_single_left]]
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hu0_le : (u : EuclideanSpace ℝ (Fin (m + 1))) 0 ≤ 1 := by
    simpa [e0, EuclideanSpace.inner_single_left, hu_norm] using
      real_inner_le_norm e0 (u : EuclideanSpace ℝ (Fin (m + 1)))
  have hcos_alpha : Real.cos (Real.arctan (Real.sqrt lam)) = r⁻¹ := by
    rw [Real.cos_arctan, Real.sq_sqrt hlam_pos.le, one_div]
  set R := InnerProductGeometry.sphericalCapRadius
    (Metric.sphere 0 1 ∩ stdEllipsoidalCone (Matrix.diagonal w)) u
  have hR_Icc : R ∈ Set.Icc 0 Real.pi := ⟨InnerProductGeometry.sphericalCapRadius_nonneg _ _,
    InnerProductGeometry.sphericalCapRadius_le_pi _ _⟩
  have hα_pi : Real.arctan (Real.sqrt lam) ≤ Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith only [Real.pi_pos])
  have h1 := cos_capRadius_le_inner hcpos_m hcpos_n u
  have h2 := cos_capRadius_le_inner hcneg_m hcneg_n u
  have hcos_R_le : Real.cos R ≤ r⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hu0_le (inv_nonneg.mpr hr_pos.le)
    linarith only [h1, h2, hsum_inner, hmul]
  refine ⟨(Real.strictAntiOn_cos.le_iff_ge hR_Icc ⟨Real.arctan_nonneg.mpr (Real.sqrt_nonneg _),
    hα_pi⟩).mp (hcos_alpha ▸ hcos_R_le), fun hR ↦ ?_⟩
  have hcos_ge : r⁻¹ ≤ Real.cos R :=
    hcos_alpha ▸ Real.cos_le_cos_of_nonneg_of_le_pi hR_Icc.1 hα_pi hR
  have hu0_ge : 1 ≤ (u : EuclideanSpace ℝ (Fin (m + 1))) 0 :=
    le_of_mul_le_mul_left (by linarith only [h1, h2, hcos_ge, hsum_inner] :
      2 * r⁻¹ * 1 ≤ 2 * r⁻¹ * (u : EuclideanSpace ℝ (Fin (m + 1))) 0) (by positivity)
  have hu0_eq : ⟪e0, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 1 := by
    simp only [e0, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    exact le_antisymm hu0_le hu0_ge
  exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (by simp [e0]) hu_norm).mp hu0_eq).symm

/-- Spherical cap radius of `stdEllipsoidalCone (diagonal w)` around `single 0 1`. -/
theorem sphericalCapRadius_stdEllipsoidalCone_single_zero {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) : InnerProductGeometry.sphericalCapRadius
      (stdEllipsoidalCone (Matrix.diagonal w)) ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) :=
  le_antisymm ((InnerProductGeometry.sphericalCapRadius_le_iff
    ⟨0, zero_mem_stdEllipsoidalCone _⟩ _).mpr fun _ ↦
      stdEllipsoidalCone_capRadius_single_zero_le hm hw)
    ((stdEllipsoidalCone_lower_bound hm hw _).1.trans
      (InnerProductGeometry.sphericalCapRadius_mono Set.inter_subset_right _))

/-- Spherical cap radius of `Metric.sphere 0 1 ∩ stdEllipsoidalCone (diagonal w)` at `e₀`. -/
theorem sphericalCapRadius_sphere_inter_stdEllipsoidalCone_single_zero {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) : InnerProductGeometry.sphericalCapRadius
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩
        stdEllipsoidalCone (Matrix.diagonal w)) ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) :=
  le_antisymm ((InnerProductGeometry.sphericalCapRadius_mono Set.inter_subset_right _).trans_eq
    (sphericalCapRadius_stdEllipsoidalCone_single_zero hm hw))
    (stdEllipsoidalCone_lower_bound hm hw _).1

/-- Spherical circumradius of `stdEllipsoidalCone (Matrix.diagonal w)`. -/
theorem sphericalCircumradius_stdEllipsoidalCone {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    InnerProductGeometry.sphericalCircumradius (stdEllipsoidalCone (Matrix.diagonal w)) =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  refine le_antisymm ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius
    e0).trans_eq (sphericalCapRadius_stdEllipsoidalCone_single_zero hm hw)) ?_
  rw [InnerProductGeometry.sphericalCircumradius_def]
  exact le_csInf ⟨_, e0, rfl⟩ fun _ ⟨u, hu⟩ ↦ hu ▸ (stdEllipsoidalCone_lower_bound hm hw u).1.trans
    (InnerProductGeometry.sphericalCapRadius_mono Set.inter_subset_right u)

/-- `Finset.univ.sup'` form of `sphericalCircumradius_stdEllipsoidalCone`. -/
theorem sphericalCircumradius_stdEllipsoidalCone_eq_sup' {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    InnerProductGeometry.sphericalCircumradius (stdEllipsoidalCone (Matrix.diagonal w)) =
      Real.arctan (Real.sqrt (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w)) := by
  rw [sphericalCircumradius_stdEllipsoidalCone hm hw, eigenvaluesInc_last_diagonal_eq_sup' hm w]

/-- Spherical circumradius of `Metric.sphere 0 1 ∩ stdEllipsoidalCone (Matrix.diagonal w)`. -/
theorem sphericalCircumradius_sphere_inter_stdEllipsoidalCone {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) : InnerProductGeometry.sphericalCircumradius
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩
        stdEllipsoidalCone (Matrix.diagonal w)) =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  refine le_antisymm ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius
    e0).trans_eq (sphericalCapRadius_sphere_inter_stdEllipsoidalCone_single_zero hm hw)) ?_
  rw [InnerProductGeometry.sphericalCircumradius_def]
  exact le_csInf ⟨_, e0, rfl⟩ fun _ ⟨u, hu⟩ ↦ hu ▸ (stdEllipsoidalCone_lower_bound hm hw u).1

/-- `Finset.univ.sup'` form of `sphericalCircumradius_sphere_inter_stdEllipsoidalCone`. -/
theorem sphericalCircumradius_sphere_inter_stdEllipsoidalCone_eq_sup' {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) : InnerProductGeometry.sphericalCircumradius
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩
        stdEllipsoidalCone (Matrix.diagonal w)) =
      Real.arctan (Real.sqrt (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w)) := by
  rw [sphericalCircumradius_sphere_inter_stdEllipsoidalCone hm hw,
    eigenvaluesInc_last_diagonal_eq_sup' hm w]

/-- Uniqueness of the spherical circumcenter of `stdEllipsoidalCone (Matrix.diagonal w)`. -/
theorem isSphericalCircumcenter_stdEllipsoidalCone {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    InnerProductGeometry.IsSphericalCircumcenter (stdEllipsoidalCone (Matrix.diagonal w)) u ↔
      u = ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [InnerProductGeometry.isSphericalCircumcenter_iff,
      sphericalCircumradius_stdEllipsoidalCone hm hw] at hu
    exact (stdEllipsoidalCone_lower_bound hm hw u).2
      ((InnerProductGeometry.sphericalCapRadius_mono Set.inter_subset_right u).trans_eq hu)
  · subst hu; rw [InnerProductGeometry.isSphericalCircumcenter_iff,
      sphericalCapRadius_stdEllipsoidalCone_single_zero hm hw,
      sphericalCircumradius_stdEllipsoidalCone hm hw]

/-- Uniqueness of the spherical circumcenter of `Metric.sphere 0 1 ∩ stdEllipsoidalCone`. -/
theorem isSphericalCircumcenter_sphere_inter_stdEllipsoidalCone {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    InnerProductGeometry.IsSphericalCircumcenter (Metric.sphere 0 1 ∩
      stdEllipsoidalCone (Matrix.diagonal w)) u ↔
      u = ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [InnerProductGeometry.isSphericalCircumcenter_iff,
      sphericalCircumradius_sphere_inter_stdEllipsoidalCone hm hw] at hu
    exact (stdEllipsoidalCone_lower_bound hm hw u).2 hu.le
  · subst hu; rw [InnerProductGeometry.isSphericalCircumcenter_iff,
      sphericalCapRadius_sphere_inter_stdEllipsoidalCone_single_zero hm hw,
      sphericalCircumradius_sphere_inter_stdEllipsoidalCone hm hw]

private lemma image_orthLinearIsometryEquiv_stdEllipsoidalCone {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) : orthLinearIsometryEquiv hU '' stdEllipsoidalCone W =
      ellipsoidalCone W U := by
  ext c; refine ⟨?_, fun hc ↦ ⟨(orthLinearIsometryEquiv hU).symm c, ?_,
    (orthLinearIsometryEquiv hU).apply_symm_apply c⟩⟩
  · rintro ⟨y, hy, rfl⟩; rwa [orthLinearIsometryEquiv_apply, mulVec_mem_ellipsoidalCone_iff hU]
  · rwa [orthLinearIsometryEquiv_symm_apply]

private lemma image_orthLinearIsometryEquiv_sphere_inter_stdEllipsoidalCone {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) : orthLinearIsometryEquiv hU ''
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ stdEllipsoidalCone W) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ ellipsoidalCone W U := by
  have himg : orthLinearIsometryEquiv hU '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    ext c; refine ⟨?_, fun hc ↦ ⟨(orthLinearIsometryEquiv hU).symm c, ?_,
      (orthLinearIsometryEquiv hU).apply_symm_apply c⟩⟩ <;> simp_all
  rw [Set.image_inter (orthLinearIsometryEquiv hU).injective, himg,
    image_orthLinearIsometryEquiv_stdEllipsoidalCone W hU]

/-- Spherical circumradius of `ellipsoidalCone (Matrix.diagonal w) U` when `Uᵀ * U = 1`. -/
theorem sphericalCircumradius_ellipsoidalCone {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1) :
    InnerProductGeometry.sphericalCircumradius (ellipsoidalCone (Matrix.diagonal w) U) =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  rw [← image_orthLinearIsometryEquiv_stdEllipsoidalCone (Matrix.diagonal w) hU,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv,
    sphericalCircumradius_stdEllipsoidalCone hm hw]

/-- `Finset.univ.sup'` form of `sphericalCircumradius_ellipsoidalCone`. -/
theorem sphericalCircumradius_ellipsoidalCone_eq_sup' {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1) :
    InnerProductGeometry.sphericalCircumradius (ellipsoidalCone (Matrix.diagonal w) U) =
      Real.arctan (Real.sqrt (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ w)) := by
  rw [sphericalCircumradius_ellipsoidalCone hm hw hU, eigenvaluesInc_last_diagonal_eq_sup' hm w]

/-- Spherical circumradius of `Metric.sphere 0 1 ∩ ellipsoidalCone (Matrix.diagonal w) U`. -/
theorem sphericalCircumradius_sphere_inter_ellipsoidalCone {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1) :
    InnerProductGeometry.sphericalCircumradius (Metric.sphere 0 1 ∩
      ellipsoidalCone (Matrix.diagonal w) U) =
      Real.arctan (Real.sqrt ((Matrix.isHermitian_diagonal w).eigenvaluesInc
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  rw [← image_orthLinearIsometryEquiv_sphere_inter_stdEllipsoidalCone (Matrix.diagonal w) hU,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv,
    sphericalCircumradius_sphere_inter_stdEllipsoidalCone hm hw]

private lemma isSphericalCircumcenter_image_orth {m : ℕ}
    {S T : Set (EuclideanSpace ℝ (Fin (m + 1)))} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) (himg : orthLinearIsometryEquiv hU '' S = T)
    (hS : ∀ v, InnerProductGeometry.IsSphericalCircumcenter S v ↔
      v = ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    InnerProductGeometry.IsSphericalCircumcenter T u ↔
      u = ⟨WithLp.toLp 2 (U.col 0), mem_unitSphere_col_zero hU⟩ := by
  let e := orthLinearIsometryEquiv hU
  obtain ⟨v, rfl⟩ : ∃ v, u = e.unitSphereEquiv v :=
    ⟨e.unitSphereEquiv.symm u, (e.unitSphereEquiv.apply_symm_apply u).symm⟩
  rw [InnerProductGeometry.isSphericalCircumcenter_iff, ← himg,
    InnerProductGeometry.sphericalCapRadius_linearIsometryEquiv,
    InnerProductGeometry.sphericalCircumradius_linearIsometryEquiv,
    ← InnerProductGeometry.isSphericalCircumcenter_iff, hS v,
    ← orthLinearIsometryEquiv_unitSphere_single_zero hU, e.unitSphereEquiv.injective.eq_iff]

/-- Uniqueness of the spherical circumcenter of `ellipsoidalCone (Matrix.diagonal w) U`. -/
theorem isSphericalCircumcenter_ellipsoidalCone {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    InnerProductGeometry.IsSphericalCircumcenter (ellipsoidalCone (Matrix.diagonal w) U) u ↔
      u = ⟨WithLp.toLp 2 (U.col 0), mem_unitSphere_col_zero hU⟩ :=
  isSphericalCircumcenter_image_orth hU
    (image_orthLinearIsometryEquiv_stdEllipsoidalCone (Matrix.diagonal w) hU)
    (isSphericalCircumcenter_stdEllipsoidalCone hm hw) u

/-- Uniqueness of the spherical circumcenter of `Metric.sphere 0 1 ∩ ellipsoidalCone`. -/
theorem isSphericalCircumcenter_sphere_inter_ellipsoidalCone {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    InnerProductGeometry.IsSphericalCircumcenter (Metric.sphere 0 1 ∩
      ellipsoidalCone (Matrix.diagonal w) U) u ↔
      u = ⟨WithLp.toLp 2 (U.col 0), mem_unitSphere_col_zero hU⟩ :=
  isSphericalCircumcenter_image_orth hU
    (image_orthLinearIsometryEquiv_sphere_inter_stdEllipsoidalCone (Matrix.diagonal w) hU)
    (isSphericalCircumcenter_sphere_inter_stdEllipsoidalCone hm hw) u

/-- **Cone support bound**: for `W.PosDef`, `Uᵀ * U = 1`, `c ∈ ellipsoidalCone W U`, `‖c‖ ≤ 1`,
and `⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0`, `⟪δ, c⟫_ℝ ≤ √(tail(Uᵀ δ)ᵀ W tail(Uᵀ δ))`. -/
theorem inner_le_sqrt_quad_of_mem_ellipsoidalCone {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c ∈ ellipsoidalCone W U) (hc_norm : ‖c‖ ≤ 1)
    {δ : EuclideanSpace ℝ (Fin (m + 1))} (hδ_orth : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0) :
    ⟪δ, c⟫_ℝ ≤
      Real.sqrt ((Fin.tail (Uᵀ *ᵥ δ.ofLp)) ⬝ᵥ (W *ᵥ Fin.tail (Uᵀ *ᵥ δ.ofLp))) := by
  set y := Uᵀ *ᵥ c.ofLp; set z := Uᵀ *ᵥ δ.ofLp
  have hz0 : z 0 ≤ 0 := by simpa [z, ← inner_toLp_col_zero U δ] using hδ_orth
  rw [mem_ellipsoidalCone_iff] at hc
  have hy_norm_sq : y ⬝ᵥ y ≤ 1 := by
    rw [← norm_toLp_sq, norm_toLp_transpose_mulVec hU c]; nlinarith [norm_nonneg c, hc_norm]
  have hy0_sq : (y 0) ^ 2 ≤ 1 := by
    rw [dotProduct, Fin.sum_univ_succ] at hy_norm_sq
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
      fun (i : Fin m) _ ↦ mul_self_nonneg (y i.succ), hy_norm_sq]
  have hsupp := (support_ellipsoidSlice hW (Fin.tail z)).2
    ⟨Fin.tail y, mem_ellipsoidSlice_iff.mpr (hc.2.trans hy0_sq), rfl⟩
  rw [inner_eq_zero_add_tail hU δ c]
  linarith only [hsupp, mul_nonpos_of_nonpos_of_nonneg hz0 hc.1]

/-- **Angular inscribed-cone inclusion**: if `0 < t`, `Uᵀ * U = 1`, `‖c‖ = 1`, and
`sphericalRayAngle c (U.col 0) ≤ arctan √t`, then `c ∈ ellipsoidalCone (diagonal fun _ ↦ t) U`. -/
theorem mem_ellipsoidalCone_diagonal_const_of_angle_le {m : ℕ} {t : ℝ} (ht : 0 < t)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : ‖c‖ = 1)
    (hang : InnerProductGeometry.sphericalRayAngle c (WithLp.toLp 2 (U.col 0)) ≤
      Real.arctan (Real.sqrt t)) : c ∈ ellipsoidalCone (Matrix.diagonal fun _ ↦ t) U := by
  set y := Uᵀ *ᵥ c.ofLp
  have hc_ne : c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hu_norm : ‖WithLp.toLp 2 (U.col 0)‖ = 1 := norm_toLp_col_zero hU
  rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hc_ne hu_norm, hc, inv_one, one_smul,
    inner_toLp_col_zero] at hang
  have hy_Icc : y 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]; simpa [inner_toLp_col_zero, hc, hu_norm] using
      abs_real_inner_le_norm c (WithLp.toLp 2 (U.col 0))
  have hy0_ge : (Real.sqrt (1 + t))⁻¹ ≤ y 0 := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      ((Real.arctan_lt_pi_div_two _).le.trans (by linarith only [Real.pi_pos])) hang
    rwa [Real.cos_arccos hy_Icc.1 hy_Icc.2, Real.cos_arctan, Real.sq_sqrt ht.le, one_div] at hcos
  have hy0_pos : 0 < y 0 := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) hy0_ge
  have hy_norm : (y 0) ^ 2 + ∑ i : Fin m, (Fin.tail y i) ^ 2 = 1 := by
    have h1 : y ⬝ᵥ y = 1 := by rw [← norm_toLp_sq, norm_toLp_transpose_mulVec hU, hc, one_pow]
    rw [dotProduct, Fin.sum_univ_succ] at h1; simpa [sq, Fin.tail] using h1
  have hy0_sq_ge : (1 + t)⁻¹ ≤ (y 0) ^ 2 := by
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (1 + t))) hy0_ge 2
    rwa [inv_pow, Real.sq_sqrt (by linarith only [ht])] at h2
  have h1t_mul : 1 ≤ (1 + t) * (y 0) ^ 2 := by
    rw [← div_le_iff₀' (by positivity : 0 < 1 + t), one_div]; exact hy0_sq_ge
  rw [mem_ellipsoidalCone_iff, diagonal_inv_of_ne_zero (fun _ ↦ ht.ne'), dotProduct_diagonal_self]
  refine ⟨hy0_pos.le, ?_⟩
  rw [← Finset.mul_sum, inv_mul_le_iff₀ ht]; linarith only [hy_norm, h1t_mul]

end CircumradiusAndSupport

end Optimization
