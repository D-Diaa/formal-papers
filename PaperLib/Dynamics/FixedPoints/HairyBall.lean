module

public import PaperLib.Dynamics.FixedPoints.RadialCone

import PaperLib.Dynamics.FixedPoints.ProductDegree

/-!
# Antipodal and Orthogonal Spherical Degrees, the Hairy Ball Theorem, and Sphere Tangent Bundles

This module evaluates the spherical topological degree of the antipodal map
(`Dynamics.sphericalAntipodalMap`, `Dynamics.sphericalDegree_sphericalAntipodalMap`) and of linear
isometric equivalences (`Dynamics.sphericalIsometryMap`,
`Dynamics.sphericalDegree_sphericalIsometryMap`) on the Euclidean unit sphere,
proves the Hairy Ball Theorem on even-dimensional unit spheres $S^{2m} \subseteq \mathbb{R}^{2m+1}$
(`Dynamics.exists_mem_sphere_eq_zero_of_inner_eq_zero`,
`Dynamics.exists_mem_sphere_eq_zero_of_continuousOn_inner_eq_zero`), formalizes the sphere tangent
bundle total space `Dynamics.SphereTangentSpace` and its non-triviality / non-existence of
nowhere-vanishing sections, fiberwise-injective trivializations, and tangent frames on $S^{2m}$
(`Dynamics.not_exists_continuous_section_sphereTangentSpace_ne_zero`,
`Dynamics.not_exists_continuous_fiberwise_injective_sphereTangentSpace`,
`Dynamics.not_exists_homeomorph_zero_preserving_sphereTangentSpace`,
`Dynamics.not_exists_continuous_tangent_frame_sphere`), and constructs the canonical symplectic
nowhere-vanishing tangent vector field and section on odd-dimensional spheres $S^{2m+1}$
(`Dynamics.oddSphereSymplecticField`, `Dynamics.oddSphereTangentSection`).

## Main declarations

- `Dynamics.sphericalAntipodalMap`, `Dynamics.sphericalDegree_sphericalAntipodalMap`,
  `Dynamics.sphericalIsometryMap`, `Dynamics.sphericalDegree_sphericalIsometryMap`: antipodal and
  orthogonal sphere maps and their spherical degrees `(-1) ^ d` and `SignType.sign (det O)`.
- `Dynamics.exists_mem_sphere_eq_zero_of_inner_eq_zero`,
  `Dynamics.exists_mem_sphere_eq_zero_of_continuousOn_inner_eq_zero`: Hairy Ball Theorem on
  $S^{2m} \subseteq \mathbb{R}^{2m+1}$.
- `Dynamics.sphereTangentSet`, `Dynamics.SphereTangentSpace`, `Dynamics.sphereTangentProj`,
  `Dynamics.sphereTangentZeroSection`,
  `Dynamics.not_exists_continuous_section_sphereTangentSpace_ne_zero`,
  `Dynamics.not_exists_continuous_fiberwise_injective_sphereTangentSpace`,
  `Dynamics.not_exists_homeomorph_zero_preserving_sphereTangentSpace`,
  `Dynamics.not_exists_continuous_tangent_frame_sphere`: tangent bundle $TS^{d-1}$ and
  non-triviality of $TS^{2m}$ for $m \ge 1$.
- `Dynamics.oddSphereSymplecticField`, `Dynamics.inner_oddSphereSymplecticField_eq_zero`,
  `Dynamics.oddSphereSymplecticField_ne_zero_of_mem_sphere`, `Dynamics.oddSphereTangentSection`,
  `Dynamics.exists_continuous_section_sphereTangentSpace_odd_ne_zero`: nowhere-vanishing symplectic
  tangent field and section on $S^{2m+1}$.
-/

@[expose] public section

namespace Dynamics

open Set

section AntipodalAndIsometrySphericalDegree

/-- The antipodal self-map `u ↦ -u` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
def sphericalAntipodalMap (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  fun u ↦ ⟨-(u : EuclideanSpace ℝ (Fin d)),
    mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp u.2))⟩

/-- Definitional equality for `Dynamics.sphericalAntipodalMap`. -/
theorem sphericalAntipodalMap_def (d : ℕ) :
    sphericalAntipodalMap d = fun u ↦ ⟨-(u : EuclideanSpace ℝ (Fin d)),
      mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp u.2))⟩ := rfl

/-- Vector coercion of `Dynamics.sphericalAntipodalMap`: `↑(sphericalAntipodalMap d u) = -u`. -/
@[simp, grind =]
theorem coe_sphericalAntipodalMap (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphericalAntipodalMap d u : EuclideanSpace ℝ (Fin d)) = -(u : EuclideanSpace ℝ (Fin d)) := rfl

/-- Involutivity of `Dynamics.sphericalAntipodalMap`. -/
@[simp, grind =]
theorem sphericalAntipodalMap_sphericalAntipodalMap (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphericalAntipodalMap d (sphericalAntipodalMap d u) = u := by
  ext i; simp

/-- Continuity of `Dynamics.sphericalAntipodalMap`. -/
@[continuity, fun_prop]
theorem continuous_sphericalAntipodalMap (d : ℕ) : Continuous (sphericalAntipodalMap d) := by
  rw [sphericalAntipodalMap_def]
  exact Continuous.subtype_mk continuous_subtype_val.neg _

/-- Pointwise evaluation of `radialConeExtension (sphericalAntipodalMap d)` as negation `-x`. -/
@[simp, grind =]
theorem radialConeExtension_sphericalAntipodalMap_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeExtension (sphericalAntipodalMap d) x = -x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [radialConeExtension_of_ne_zero _ hx (norm_inv_smul_mem_sphere hx),
      coe_sphericalAntipodalMap, smul_neg, Subtype.coe_mk,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

/-- The radial cone extension of `sphericalAntipodalMap d` equals negation `x ↦ -x`. -/
theorem radialConeExtension_sphericalAntipodalMap (d : ℕ) :
    radialConeExtension (sphericalAntipodalMap d) = fun x ↦ -x :=
  funext (radialConeExtension_sphericalAntipodalMap_apply d)

/-- The antipodal map on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` has spherical topological
degree `(-1 : ℤ) ^ d`. -/
@[simp, grind =]
theorem sphericalDegree_sphericalAntipodalMap (d : ℕ) :
    sphericalDegree (sphericalAntipodalMap d) = (-1 : ℤ) ^ d := by
  rw [sphericalDegree_def, radialConeExtension_sphericalAntipodalMap]
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hdet : LinearMap.det L = (-1 : ℝ) ^ d := by
    have hsmul : L = (-1 : ℝ) • (LinearMap.id :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext x : 1; simp [L]
    rw [hsmul, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, LinearMap.det_id,
      mul_one]
  have hdet_ne : LinearMap.det L ≠ 0 := hdet ▸ pow_ne_zero d (by norm_num)
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) = L := rfl
  rw [hfun, PaperLib.Dynamics.brouwerDegree_linearMap_ball hdet_ne zero_lt_one, hdet]
  rcases Nat.even_or_odd d with heven | hodd
  · rw [heven.neg_one_pow, heven.neg_one_pow, sign_one]; rfl
  · rw [hodd.neg_one_pow, hodd.neg_one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl

/-- Sphere self-map induced by a linear isometric equivalence `O` of `EuclideanSpace ℝ (Fin d)`. -/
def sphericalIsometryMap {d : ℕ} (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  fun u ↦ ⟨O (u : EuclideanSpace ℝ (Fin d)),
    mem_sphere_zero_iff_norm.mpr ((O.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.2))⟩

/-- Definitional equality for `Dynamics.sphericalIsometryMap`. -/
theorem sphericalIsometryMap_def {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphericalIsometryMap O = fun u ↦ ⟨O (u : EuclideanSpace ℝ (Fin d)),
      mem_sphere_zero_iff_norm.mpr ((O.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.2))⟩ := rfl

/-- Vector coercion of `Dynamics.sphericalIsometryMap`: `↑(sphericalIsometryMap O u) = O u`. -/
@[simp, grind =]
theorem coe_sphericalIsometryMap {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphericalIsometryMap O u : EuclideanSpace ℝ (Fin d)) = O (u : EuclideanSpace ℝ (Fin d)) := rfl

/-- `Dynamics.sphericalIsometryMap` sends the identity linear isometry to `id`. -/
@[simp, grind =]
theorem sphericalIsometryMap_refl (d : ℕ) :
    sphericalIsometryMap (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) = id := by
  ext u i; rfl

/-- Functoriality of `Dynamics.sphericalIsometryMap` under `LinearIsometryEquiv.trans`. -/
@[simp, grind =]
theorem sphericalIsometryMap_trans {d : ℕ}
    (O₁ O₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphericalIsometryMap (O₁.trans O₂) = sphericalIsometryMap O₂ ∘ sphericalIsometryMap O₁ := by
  ext u i; rfl

/-- Continuity of `Dynamics.sphericalIsometryMap`. -/
@[continuity, fun_prop]
theorem continuous_sphericalIsometryMap {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (sphericalIsometryMap O) := by
  rw [sphericalIsometryMap_def]
  exact Continuous.subtype_mk (O.continuous.comp continuous_subtype_val) _

/-- Pointwise evaluation of `radialConeExtension (sphericalIsometryMap O)` as `O x`. -/
@[simp, grind =]
theorem radialConeExtension_sphericalIsometryMap_apply {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeExtension (sphericalIsometryMap O) x = O x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [radialConeExtension_of_ne_zero _ hx (norm_inv_smul_mem_sphere hx),
      coe_sphericalIsometryMap, Subtype.coe_mk, map_smul, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- The radial cone extension of `sphericalIsometryMap O` equals `O`. -/
theorem radialConeExtension_sphericalIsometryMap {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    radialConeExtension (sphericalIsometryMap O) = O :=
  funext (radialConeExtension_sphericalIsometryMap_apply O)

/-- The sphere restriction of a linear isometric equivalence `O` of `EuclideanSpace ℝ (Fin d)` has
spherical topological degree `SignType.sign (LinearMap.det O.toLinearEquiv.toLinearMap)`. -/
@[simp, grind =]
theorem sphericalDegree_sphericalIsometryMap {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphericalDegree (sphericalIsometryMap O) =
      (SignType.sign (LinearMap.det O.toLinearEquiv.toLinearMap) : ℤ) := by
  rw [sphericalDegree_def, radialConeExtension_sphericalIsometryMap]
  exact PaperLib.Dynamics.brouwerDegree_continuousLinearEquiv_ball
    O.toContinuousLinearEquiv zero_lt_one

/-- Unit-determinant form of `sphericalDegree_sphericalIsometryMap`: the spherical degree of
`sphericalIsometryMap O` equals `SignType.sign (O.toLinearEquiv.det : ℝ)`. -/
theorem sphericalDegree_sphericalIsometryMap_eq_sign_det {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphericalDegree (sphericalIsometryMap O) = (SignType.sign (O.toLinearEquiv.det : ℝ) : ℤ) := by
  rw [sphericalDegree_sphericalIsometryMap, LinearEquiv.coe_det]

end AntipodalAndIsometrySphericalDegree

section HairyBallAndSphereTangentBundle

/-- **Hairy Ball Theorem**: every continuous tangent vector field `v` on the even-dimensional unit
sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1` satisfying
$\langle x, v(x) \rangle = 0$ for all $x \in S^{2m}$ vanishes at some point of $S^{2m}$. -/
theorem exists_mem_sphere_eq_zero_of_inner_eq_zero {m : ℕ}
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * m + 1))}
    (hv : Continuous v)
    (horth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (v x) = 0) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, v x = 0 := by
  by_contra hno
  push Not at hno
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * m + 1)) := fun x ↦ ‖v x‖⁻¹ • v x
  have hw_cont : Continuous w :=
    ((continuous_norm.comp hv).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hno x)).smul hv
  have hw_norm : ∀ x, ‖w x‖ = 1 := fun x ↦ norm_smul_inv_norm (hno x)
  have hw_orth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (w x) = 0 := fun x ↦ by
    dsimp [w]; rw [real_inner_smul_right, horth x, mul_zero]
  let U : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    fun t x ↦ Real.cos (Real.pi * t) • (x : EuclideanSpace ℝ (Fin (2 * m + 1))) +
      Real.sin (Real.pi * t) • w x
  have hU_mem : ∀ (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1),
      U t x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 := by
    intro t x
    have hx_norm : ‖(x : EuclideanSpace ℝ (Fin (2 * m + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖U t x‖ ^ 2 = 1 := by
      dsimp [U]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hw_orth x, hx_norm, hw_norm x, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
        sq_abs, sq_abs]
      linear_combination Real.cos_sq_add_sin_sq (Real.pi * t)
    have h1 : ‖U t x‖ = 1 := (sq_eq_one_iff.mp hsq).resolve_right
      fun hneg ↦ by linarith [norm_nonneg (U t x)]
    exact mem_sphere_zero_iff_norm.mpr h1
  let H : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 :=
    fun t x ↦ ⟨U t x, hU_mem t x⟩
  have hU_cont : Continuous (Function.uncurry U) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul
        (hw_cont.comp continuous_snd))
  have hH_cont : Continuous (Function.uncurry H) := Continuous.subtype_mk hU_cont _
  have hhom := sphericalDegree_homotopy_invariant hH_cont.continuousOn
    (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = id := by ext x : 1; apply Subtype.ext; dsimp [H, U]; simp
  have hH1 : H 1 = sphericalAntipodalMap (2 * m + 1) := by
    ext x : 1; apply Subtype.ext; dsimp [H, U]; simp
  rw [hH1, hH0, sphericalDegree_sphericalAntipodalMap, sphericalDegree_id,
    Odd.neg_one_pow ⟨m, rfl⟩] at hhom
  omega

/-- Ambient-domain formulation of the Hairy Ball Theorem for vector fields on
`EuclideanSpace ℝ (Fin (2 * m + 1))` continuous on the unit sphere `Metric.sphere 0 1`. -/
theorem exists_mem_sphere_eq_zero_of_continuousOn_inner_eq_zero {m : ℕ}
    {v : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1))}
    (hv : ContinuousOn v (Metric.sphere 0 1))
    (horth : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ x (v x) = 0) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, v x = 0 := by
  obtain ⟨u, hu⟩ := exists_mem_sphere_eq_zero_of_inner_eq_zero
    (continuousOn_iff_continuous_domRestrict.mp hv) fun u ↦ horth u.1 u.2
  exact ⟨u.1, u.2, hu⟩

/-- Subset of $S^{d-1} \times \mathbb{R}^d$ consisting of tangent pairs `(x, w)` satisfying
$\langle x, w \rangle = 0$. -/
def sphereTangentSet (d : ℕ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)) :=
  {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d) |
    inner ℝ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 = 0}

/-- Definitional equality for `Dynamics.sphereTangentSet`. -/
theorem sphereTangentSet_def (d : ℕ) :
    sphereTangentSet d =
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d) |
        inner ℝ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 = 0} := rfl

/-- Membership characterization for `Dynamics.sphereTangentSet`. -/
@[simp, grind =]
theorem mem_sphereTangentSet_iff {d : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)} :
    p ∈ sphereTangentSet d ↔ inner ℝ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 = 0 := Iff.rfl

/-- Total space $TS^{d-1}$ of the tangent bundle of the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, realized as `↥(sphereTangentSet d)`. -/
abbrev SphereTangentSpace (d : ℕ) : Type := ↥(sphereTangentSet d)

/-- Basepoint projection $\pi : TS^{d-1} \to S^{d-1}$ sending `((x, w), h)` to `x`. -/
def sphereTangentProj (d : ℕ) (v : SphereTangentSpace d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := v.1.1

/-- Definitional equality for `Dynamics.sphereTangentProj`. -/
theorem sphereTangentProj_def (d : ℕ) :
    sphereTangentProj d = fun v : SphereTangentSpace d ↦ v.1.1 := rfl

/-- Evaluation formula for `Dynamics.sphereTangentProj`. -/
@[grind =]
theorem sphereTangentProj_apply (d : ℕ) (v : SphereTangentSpace d) :
    sphereTangentProj d v = v.1.1 := rfl

/-- `Dynamics.sphereTangentProj` on a subtype constructor `⟨(x, w), h⟩` yields `x`. -/
@[simp, grind =]
theorem sphereTangentProj_mk {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (w : EuclideanSpace ℝ (Fin d)) (h : (x, w) ∈ sphereTangentSet d) :
    sphereTangentProj d ⟨(x, w), h⟩ = x := rfl

/-- Continuity of `Dynamics.sphereTangentProj`. -/
@[continuity, fun_prop]
theorem continuous_sphereTangentProj (d : ℕ) : Continuous (sphereTangentProj d) := by
  rw [sphereTangentProj_def]
  exact continuous_fst.comp continuous_subtype_val

/-- Zero section `x ↦ (x, 0)` of `SphereTangentSpace d`. -/
def sphereTangentZeroSection (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : SphereTangentSpace d :=
  ⟨(x, 0), inner_zero_right (x : EuclideanSpace ℝ (Fin d))⟩

/-- Definitional equality for `Dynamics.sphereTangentZeroSection`. -/
theorem sphereTangentZeroSection_def (d : ℕ) :
    sphereTangentZeroSection d =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟨(x, 0), inner_zero_right (x : EuclideanSpace ℝ (Fin d))⟩ := rfl

/-- Underlying pair coercion of `Dynamics.sphereTangentZeroSection`. -/
@[simp, grind =]
theorem coe_sphereTangentZeroSection (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphereTangentZeroSection d x :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)) = (x, 0) := rfl

/-- `Dynamics.sphereTangentZeroSection` is a section of `Dynamics.sphereTangentProj`. -/
@[simp, grind =]
theorem sphereTangentProj_sphereTangentZeroSection (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereTangentProj d (sphereTangentZeroSection d x) = x := rfl

/-- Continuity of `Dynamics.sphereTangentZeroSection`. -/
@[continuity, fun_prop]
theorem continuous_sphereTangentZeroSection (d : ℕ) :
    Continuous (sphereTangentZeroSection d) := by
  rw [sphereTangentZeroSection_def]
  exact Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

/-- Non-existence of continuous nowhere-vanishing sections of $TS^{2m}$
(`SphereTangentSpace (2 * m + 1)`). -/
theorem not_exists_continuous_section_sphereTangentSpace_ne_zero (m : ℕ) :
    ¬ ∃ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
        SphereTangentSpace (2 * m + 1),
      Continuous σ ∧
      (∀ x, sphereTangentProj (2 * m + 1) (σ x) = x) ∧
      ∀ x, σ x ≠ sphereTangentZeroSection (2 * m + 1) x := by
  rintro ⟨σ, hσ_cont, hσ_proj, hσ_ne⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * m + 1)) := fun x ↦ (σ x).1.2
  have hv_cont : Continuous v := continuous_snd.comp (continuous_subtype_val.comp hσ_cont)
  have hv_orth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (v x) = 0 := fun x ↦ by
    have hmem := (σ x).2
    rwa [mem_sphereTangentSet_iff, ← sphereTangentProj_apply, hσ_proj x] at hmem
  obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_eq_zero_of_inner_eq_zero hv_cont hv_orth
  refine hσ_ne x₀ (Subtype.ext (Prod.ext ?_ hx₀))
  rw [← sphereTangentProj_apply, hσ_proj x₀]; rfl

/-- For every `m ≥ 1`, there is no continuous map
$\Theta : S^{2m} \times \mathbb{R}^{2m} \to TS^{2m}$ over $S^{2m}$ sending `(x, 0)` to the zero
section and injective on every fiber. -/
theorem not_exists_continuous_fiberwise_injective_sphereTangentSpace {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ×
          EuclideanSpace ℝ (Fin (2 * m)) → SphereTangentSpace (2 * m + 1),
      Continuous Θ ∧
      (∀ x w, sphereTangentProj (2 * m + 1) (Θ (x, w)) = x) ∧
      (∀ x, Θ (x, 0) = sphereTangentZeroSection (2 * m + 1) x) ∧
      ∀ x, Function.Injective (fun w ↦ Θ (x, w)) := by
  rintro ⟨Θ, hΘ_cont, hΘ_proj, hΘ_zero, hΘ_inj⟩
  have hdim : 0 < 2 * m := by omega
  let e₀ : EuclideanSpace ℝ (Fin (2 * m)) := EuclideanSpace.single ⟨0, hdim⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * m)) ↦ w ⟨0, hdim⟩) h
    simp [e₀] at this
  exact not_exists_continuous_section_sphereTangentSpace_ne_zero m
    ⟨fun x ↦ Θ (x, e₀), hΘ_cont.comp (continuous_id.prodMk continuous_const),
      fun x ↦ hΘ_proj x e₀, fun x hEq ↦ he₀_ne (hΘ_inj x (hEq.trans (hΘ_zero x).symm))⟩

/-- Non-triviality of $TS^{2m}$ for `m ≥ 1`: there exists no homeomorphism between
$S^{2m} \times \mathbb{R}^{2m}$ and `SphereTangentSpace (2 * m + 1)` over $S^{2m}$ preserving the
zero section. -/
theorem not_exists_homeomorph_zero_preserving_sphereTangentSpace {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ×
          EuclideanSpace ℝ (Fin (2 * m)) ≃ₜ SphereTangentSpace (2 * m + 1),
      (∀ x w, sphereTangentProj (2 * m + 1) (e (x, w)) = x) ∧
      ∀ x, e (x, 0) = sphereTangentZeroSection (2 * m + 1) x := by
  rintro ⟨e, he_proj, he_zero⟩
  exact not_exists_continuous_fiberwise_injective_sphereTangentSpace hm
    ⟨e, e.continuous, he_proj, he_zero, fun _ _ _ hEq ↦ (Prod.mk.inj (e.injective hEq)).2⟩

/-- For every `m ≥ 1`, the even-dimensional sphere $S^{2m}$ admits no continuous tangent frame:
there exists no continuous family $e : S^{2m} \to \mathrm{Fin}\,(2m) \to \mathbb{R}^{2m + 1}$ of
pointwise tangent linearly independent vectors. -/
theorem not_exists_continuous_tangent_frame_sphere {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 →
          Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * m + 1)),
      Continuous e ∧
      (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) (i : Fin (2 * m)),
        inner ℝ (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (e x i) = 0) ∧
      ∀ x, LinearIndependent ℝ (e x) := by
  rintro ⟨e, he_cont, he_orth, he_lin⟩
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩
  obtain ⟨x₀, hx₀⟩ := exists_mem_sphere_eq_zero_of_inner_eq_zero
    ((continuous_apply i₀).comp he_cont) fun x ↦ he_orth x i₀
  exact (he_lin x₀).ne_zero i₀ hx₀

end HairyBallAndSphereTangentBundle

section OddSphereSymplecticSharpness

/-- Canonical symplectic tangent vector field on $\mathbb{R}^{2m + 2}$ flipping consecutive
coordinate pairs $(x_{2k}, x_{2k + 1}) \mapsto (-x_{2k + 1}, x_{2k})$, demonstrating sharpness of
the Hairy Ball Theorem on odd-dimensional spheres $S^{2m + 1}$. -/
def oddSphereSymplecticField (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    EuclideanSpace ℝ (Fin (2 * m + 2)) :=
  WithLp.toLp 2 fun i : Fin (2 * m + 2) ↦
    if h : (i : ℕ) % 2 = 0 then
      -x ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
    else
      x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

/-- Definitional equality for `Dynamics.oddSphereSymplecticField`. -/
theorem oddSphereSymplecticField_def (m : ℕ) :
    oddSphereSymplecticField m = fun x : EuclideanSpace ℝ (Fin (2 * m + 2)) ↦
      WithLp.toLp 2 fun i : Fin (2 * m + 2) ↦
        if h : (i : ℕ) % 2 = 0 then
          -x ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
        else
          x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := rfl

/-- Coordinatewise evaluation of `Dynamics.oddSphereSymplecticField`. -/
@[simp, grind =]
theorem oddSphereSymplecticField_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (i : Fin (2 * m + 2)) :
    oddSphereSymplecticField m x i =
      if h : (i : ℕ) % 2 = 0 then
        -x ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      else
        x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := rfl

/-- Continuity of `Dynamics.oddSphereSymplecticField` on `EuclideanSpace ℝ (Fin (2 * m + 2))`. -/
@[continuity, fun_prop]
theorem continuous_oddSphereSymplecticField (m : ℕ) :
    Continuous (oddSphereSymplecticField m) := by
  rw [oddSphereSymplecticField_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : (i : ℕ) % 2 = 0
  · simp only [h, ↓reduceDIte]; exact (PiLp.continuous_apply 2 _ _).neg
  · simp only [h, ↓reduceDIte]; exact PiLp.continuous_apply 2 _ _

private def pairIndexEquiv (m : ℕ) : Fin (m + 1) × Fin 2 ≃ Fin (2 * m + 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

private lemma val_pairIndexEquiv (m : ℕ) (k : Fin (m + 1)) (j : Fin 2) :
    ((pairIndexEquiv m (k, j) : Fin (2 * m + 2)) : ℕ) = 2 * (k : ℕ) + (j : ℕ) := by
  simp [pairIndexEquiv, Nat.add_comm]

private lemma oddSphereSymplecticField_pair_zero (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * m + 2))) (k : Fin (m + 1)) :
    oddSphereSymplecticField m x (pairIndexEquiv m (k, 0)) =
      -x (pairIndexEquiv m (k, 1)) := by
  have hval0 := val_pairIndexEquiv m k 0
  have hval1 := val_pairIndexEquiv m k 1
  have hmod : ((pairIndexEquiv m (k, 0) : Fin (2 * m + 2)) : ℕ) % 2 = 0 := by simp [hval0]
  rw [oddSphereSymplecticField_apply, dite_eq_left_of_eq_true (eq_true hmod)]
  exact congrArg (-x ·) (Fin.ext (by simp [hval0, hval1]))

private lemma oddSphereSymplecticField_pair_one (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * m + 2))) (k : Fin (m + 1)) :
    oddSphereSymplecticField m x (pairIndexEquiv m (k, 1)) =
      x (pairIndexEquiv m (k, 0)) := by
  have hval0 := val_pairIndexEquiv m k 0
  have hval1 := val_pairIndexEquiv m k 1
  have hmod : ((pairIndexEquiv m (k, 1) : Fin (2 * m + 2)) : ℕ) % 2 ≠ 0 := by simp [hval1]
  rw [oddSphereSymplecticField_apply, dite_eq_right_of_eq_false (eq_false hmod)]
  exact congrArg (x ·) (Fin.ext (by simp [hval0, hval1]))

/-- Orthogonality $\langle x, J(x) \rangle = 0$ of `oddSphereSymplecticField m` at every vector
`x : EuclideanSpace ℝ (Fin (2 * m + 2))`. -/
@[simp, grind =]
theorem inner_oddSphereSymplecticField_eq_zero (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    inner ℝ x (oddSphereSymplecticField m x) = 0 := by
  rw [PiLp.inner_apply, ← (pairIndexEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Fin.sum_univ_two, oddSphereSymplecticField_pair_zero, oddSphereSymplecticField_pair_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `oddSphereSymplecticField m` preserves Euclidean norms: `‖J x‖ = ‖x‖`. -/
@[simp, grind =]
theorem norm_oddSphereSymplecticField (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    ‖oddSphereSymplecticField m x‖ = ‖x‖ := by
  have hsq : ‖oddSphereSymplecticField m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (pairIndexEquiv m).sum_comp, ← (pairIndexEquiv m).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, oddSphereSymplecticField_pair_zero,
      oddSphereSymplecticField_pair_one]
    simp only [Real.norm_eq_abs, sq_abs, abs_neg]
    ring
  nlinarith [norm_nonneg (oddSphereSymplecticField m x), norm_nonneg x]

/-- Sharpness of the Hairy Ball Theorem on odd-dimensional spheres: `oddSphereSymplecticField m` is
nowhere vanishing on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1`. -/
theorem oddSphereSymplecticField_ne_zero_of_mem_sphere (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (2 * m + 2))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    oddSphereSymplecticField m x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_oddSphereSymplecticField, mem_sphere_zero_iff_norm.mp hx]
  exact one_ne_zero

/-- Canonical nowhere-vanishing tangent section `x ↦ (x, J x)` of `SphereTangentSpace (2 * m + 2)`
on the odd-dimensional sphere $S^{2m + 1}$. -/
def oddSphereTangentSection (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    SphereTangentSpace (2 * m + 2) :=
  ⟨(x, oddSphereSymplecticField m (x : EuclideanSpace ℝ (Fin (2 * m + 2)))),
    inner_oddSphereSymplecticField_eq_zero m (x : EuclideanSpace ℝ (Fin (2 * m + 2)))⟩

/-- Definitional equality for `Dynamics.oddSphereTangentSection`. -/
theorem oddSphereTangentSection_def (m : ℕ) :
    oddSphereTangentSection m =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 ↦
        ⟨(x, oddSphereSymplecticField m (x : EuclideanSpace ℝ (Fin (2 * m + 2)))),
          inner_oddSphereSymplecticField_eq_zero m (x : EuclideanSpace ℝ (Fin (2 * m + 2)))⟩ := rfl

/-- Underlying pair coercion of `Dynamics.oddSphereTangentSection`. -/
@[simp, grind =]
theorem coe_oddSphereTangentSection (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    (oddSphereTangentSection m x :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 ×
        EuclideanSpace ℝ (Fin (2 * m + 2))) =
      (x, oddSphereSymplecticField m (x : EuclideanSpace ℝ (Fin (2 * m + 2)))) := rfl

/-- `Dynamics.oddSphereTangentSection` is a section of `Dynamics.sphereTangentProj`. -/
@[simp, grind =]
theorem sphereTangentProj_oddSphereTangentSection (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    sphereTangentProj (2 * m + 2) (oddSphereTangentSection m x) = x := rfl

/-- Continuity of `Dynamics.oddSphereTangentSection`. -/
@[continuity, fun_prop]
theorem continuous_oddSphereTangentSection (m : ℕ) :
    Continuous (oddSphereTangentSection m) := by
  rw [oddSphereTangentSection_def]
  exact Continuous.subtype_mk
    (continuous_id.prodMk ((continuous_oddSphereSymplecticField m).comp continuous_subtype_val)) _

/-- `oddSphereTangentSection m` is nowhere equal to the zero section on $S^{2m+1}$. -/
theorem oddSphereTangentSection_ne_zeroSection (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    oddSphereTangentSection m x ≠ sphereTangentZeroSection (2 * m + 2) x := fun h ↦
  oddSphereSymplecticField_ne_zero_of_mem_sphere m x.2
    (congrArg Prod.snd (congrArg Subtype.val h))

/-- Satisfiability witness: every odd-dimensional sphere $S^{2m + 1}$ admits a continuous
nowhere-vanishing section of `SphereTangentSpace (2 * m + 2)`. -/
theorem exists_continuous_section_sphereTangentSpace_odd_ne_zero (m : ℕ) :
    ∃ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 →
        SphereTangentSpace (2 * m + 2),
      Continuous σ ∧
      (∀ x, sphereTangentProj (2 * m + 2) (σ x) = x) ∧
      ∀ x, σ x ≠ sphereTangentZeroSection (2 * m + 2) x :=
  ⟨oddSphereTangentSection m, continuous_oddSphereTangentSection m,
    sphereTangentProj_oddSphereTangentSection m, oddSphereTangentSection_ne_zeroSection m⟩

end OddSphereSymplecticSharpness

end Dynamics
