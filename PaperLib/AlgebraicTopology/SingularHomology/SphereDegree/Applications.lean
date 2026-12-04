module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange

import PaperLib.AlgebraicTopology.Disk.Symmetry

/-!
# Algebraic Mapping Degree on Spheres: Orthogonal Parity, Coincidence, and Hairy Ball Theorems

Building on `PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange`, this module
develops the geometric and topological applications of algebraic mapping degree on spheres:

1. **Orthogonal determinant and antipodal parity**: for every linear isometry equivalence `L` of
   `ℝ^{n+1}`, `sphereIntDegree L.diskBoundaryMap.hom = SignType.sign (det L)`; hyperplane
   reflections have degree `-1`; and the antipodal involution `diskBoundaryNeg (n + 1)` has degree
   `(-1) ^ (n + 1)`.
2. **Fixed-point, antipodal-coincidence, Hairy Ball, and free-action theorems**: fixed-point-free
   self-maps are homotopic to the antipodal map (degree `(-1) ^ (n + 1)`), maps avoiding `-x` are
   homotopic to the identity (degree `1`), every self-map of `S^{2m}` fixes or negates a point,
   every continuous tangent vector field on `S^{2m}` vanishes somewhere (Hairy Ball Theorem), and
   every group acting freely by homeomorphisms on `S^{2m}` embeds via degree into `ℤˣ` and hence
   has cardinality at most `2`.
3. **Even vs. odd sphere dichotomy witnesses**: explicit degree, fixed-point-free, and
   nowhere-zero tangent vector field witnesses on `S^2` versus `S^1`.

## Main declarations

- `TauCeti.sphereIntDegree_diskBoundaryMap`, `TauCeti.sphereDegree_diskBoundaryMap`,
  `TauCeti.sphereIntDegree_diskBoundaryMap_eq_one_or_neg_one`,
  `TauCeti.sphereIntDegree_reflection_hyperplane`,
  `TauCeti.sphereIntDegree_reflection_orthogonal_span`,
  `TauCeti.sphereDegree_reflection_orthogonal_span`, `TauCeti.sphereIntDegree_diskBoundaryNeg`,
  `TauCeti.sphereDegree_diskBoundaryNeg`: orthogonal determinant, reflection, and antipodal parity
  formulas.
- `TauCeti.nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.sphereDegree_eq_one_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.exists_eq_diskBoundaryNeg_of_sphereIntDegree_ne_one`,
  `TauCeti.nonempty_homotopy_diskBoundaryNeg_of_forall_ne`,
  `TauCeti.sphereIntDegree_eq_neg_one_pow_of_forall_ne`,
  `TauCeti.sphereDegree_eq_neg_one_pow_of_forall_ne`,
  `TauCeti.exists_fixed_of_sphereIntDegree_ne_neg_one_pow`: homotopy, antipodal-coincidence, and
  fixed-point criteria on `S^n`.
- `TauCeti.exists_fixed_or_diskBoundaryNeg_even`, `TauCeti.exists_fixed_or_neg_sphere_even`,
  `TauCeti.exists_zero_of_inner_eq_zero_sphere_of_finrank_even`,
  `TauCeti.exists_zero_of_inner_eq_zero_sphere_even`: fixed-or-antipodal and Hairy Ball theorems
  on even-dimensional spheres.
- `TauCeti.homeomorphSphereIntDegreeUnitsHom`, `TauCeti.homeomorphSphereIntDegreeUnitsHom_def`,
  `TauCeti.coe_homeomorphSphereIntDegreeUnitsHom_apply`,
  `TauCeti.injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free`,
  `TauCeti.finite_of_free_homeomorph_even_sphere`,
  `TauCeti.natCard_le_two_of_free_homeomorph_even_sphere`,
  `TauCeti.finite_of_free_action_even_sphere`, `TauCeti.natCard_le_two_of_free_action_even_sphere`:
  degree homomorphism on `Homeomorph` and cardinality bound `≤ 2` for free actions on `S^{2m}`.
- `TauCeti.sphereIntDegree_id_two`, `TauCeti.sphereIntDegree_diskBoundaryNeg_three`,
  `TauCeti.forall_diskBoundaryNeg_three_ne_self`, `TauCeti.sphereIntDegree_diskBoundaryNeg_two`,
  `TauCeti.forall_diskBoundaryNeg_two_ne_self`, `TauCeti.exists_nowhere_zero_tangent_circle`:
  non-vacuity and sharpness witnesses on `S^2` and `S^1`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module

universe w u

namespace TauCeti

/-! ### Orthogonal transformations, hyperplane reflections, and antipodal parity -/

section Orthogonal

/-- **Degree of an orthogonal transformation.** Restricting a linear isometry equivalence `L` of
`ℝ^{n+1}` to `TopCat.sphere n` produces a map of integral degree `SignType.sign (det L)`. -/
@[simp]
theorem sphereIntDegree_diskBoundaryMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom =
      SignType.sign (LinearMap.det L.toLinearMap) := by
  let M : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w, 0} ℤ)
  let fS : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
    TopCat.ofHom (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom
  have hmap : (reducedSingularHomologyFunctor M n).map fS =
      (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • 𝟙 _ :=
    reducedSingularHomologyFunctor_map_diskBoundaryMap.{w} M L
  refine (sphereIntDegree_def (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans <|
    (sphereDegree_def ℤ (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans ?_
  dsimp only
  change (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫
    (reducedSingularHomologyFunctor M n).map fS ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : ℤ))).down = _
  rw [hmap, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
  have hsmul : (((SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • 𝟙 M)
      (ULift.up (1 : ℤ))).down = (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • (1 : ℤ) := rfl
  rw [hsmul, smul_eq_mul, mul_one]

/-- Over any ring `R`, the sphere restriction of `L : ℝ^{n+1} ≃ₗᵢ[ℝ] ℝ^{n+1}` has degree
`(SignType.sign (det L) : R)`. -/
@[simp]
theorem sphereDegree_diskBoundaryMap (R : Type u) [Ring R] {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDegree R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom =
      (SignType.sign (LinearMap.det L.toLinearMap) : R) :=
  (sphereDegree_eq_intCast R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans <| by
    rw [sphereIntDegree_diskBoundaryMap]
    exact SignType.map_cast (Int.castRingHom R) _

/-- The integral degree of an orthogonal transformation on `S^n` is `1` or `-1`. -/
theorem sphereIntDegree_diskBoundaryMap_eq_one_or_neg_one {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom = 1 ∨
      sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom = -1 := by
  let hL : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n :=
    TopCat.homeoOfIso (L.diskBoundaryIso.{w} : TopCat.sphere.{w} n ≅ TopCat.sphere.{w} n)
  have heq : (hL : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) =
      (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom := by
    ext s
    exact ULift.ext (Subtype.ext ((L.coe_diskBoundaryIso_hom_apply_down s).trans
      (L.coe_diskBoundaryMap_apply_down s).symm))
  exact heq ▸ sphereIntDegree_homeomorph_eq_one_or_neg_one hL

/-- **Hyperplane reflections have integral degree `-1`.** For any subspace `K` of
`EuclideanSpace ℝ (Fin (n + 1))` of codimension `1` (`finrank ℝ Kᗮ = 1`), the reflection
`K.reflection` restricts to a map of degree `-1` on `S^n`. -/
theorem sphereIntDegree_reflection_hyperplane {n : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hK : Module.finrank ℝ Kᗮ = 1) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} K.reflection).hom = -1 := by
  rw [sphereIntDegree_diskBoundaryMap]
  have hdet : LinearMap.det K.reflection.toLinearMap = -1 := by simp [hK]
  rw [hdet]
  norm_num

/-- For any nonzero vector `v` in `ℝ^{n+1}`, reflection across the orthogonal hyperplane `(ℝ ∙ v)ᗮ`
has integral degree `-1` on `S^n`. -/
theorem sphereIntDegree_reflection_orthogonal_span {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom =
      -1 := by
  refine sphereIntDegree_reflection_hyperplane (ℝ ∙ v)ᗮ ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv]

/-- Over any ring `R`, reflection across `(ℝ ∙ v)ᗮ` (`v ≠ 0`) has `R`-degree `-1` on `S^n`. -/
theorem sphereDegree_reflection_orthogonal_span (R : Type u) [Ring R] {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereDegree R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom =
      -1 :=
  (sphereDegree_eq_intCast R (n := n)
    (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom).trans <| by
      rw [sphereIntDegree_reflection_orthogonal_span hv, Int.cast_neg, Int.cast_one]

/-- **Degree of the antipodal involution.** The antipodal map `diskBoundaryNeg (n + 1)` on
`TopCat.sphere n` has integral degree `(-1) ^ (n + 1)`. -/
@[simp]
theorem sphereIntDegree_diskBoundaryNeg (n : ℕ) :
    sphereIntDegree (n := n) (diskBoundaryNeg.{w} (n + 1)).hom = (-1 : ℤ) ^ (n + 1) := by
  rw [← LinearIsometryEquiv.diskBoundaryMap_neg, sphereIntDegree_diskBoundaryMap,
    det_neg_euclideanSpace_fin (n + 1)]
  simp [sign_pow]

/-- Over any ring `R`, the antipodal involution `diskBoundaryNeg (n + 1)` on `TopCat.sphere n` has
`R`-degree `(-1) ^ (n + 1)`. -/
@[simp]
theorem sphereDegree_diskBoundaryNeg (R : Type u) [Ring R] (n : ℕ) :
    sphereDegree R (n := n) (diskBoundaryNeg.{w} (n + 1)).hom = (-1 : R) ^ (n + 1) :=
  (sphereDegree_eq_intCast R (n := n) (diskBoundaryNeg.{w} (n + 1)).hom).trans <| by
    rw [sphereIntDegree_diskBoundaryNeg, Int.cast_pow, Int.cast_neg, Int.cast_one]

end Orthogonal

/-! ### Fixed-point, antipodal-coincidence, Hairy Ball, and free-action theorems -/

section CoincidenceAndHairyBall

private lemma segment_ne_zero_of_ne_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ -u) (t : unitInterval) :
    (1 - (t : ℝ)) • v + (t : ℝ) • u ≠ 0 := by
  intro h0
  have h1 : (1 - (t : ℝ)) • v = (t : ℝ) • (-u) := by
    rw [smul_neg, ← sub_eq_zero]
    simpa [sub_eq_add_neg] using h0
  have hnorm : |1 - (t : ℝ)| = |(t : ℝ)| := by
    simpa [norm_smul, hu, hv, Real.norm_eq_abs] using congrArg norm h1
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have h2 := congrArg ((2 : ℝ) • ·) h1
  rw [smul_smul, smul_smul, ht] at h2
  norm_num at h2
  exact huv h2

/-- **Homotopy to the identity when `-x` is avoided.** If `f : S^n → S^n` satisfies
`f x ≠ -x` (`diskBoundaryNeg (n + 1) x`) for all `x`, then `f` is homotopic to the identity map. -/
theorem nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    Nonempty (f.Homotopy (ContinuousMap.id (TopCat.sphere.{w} n))) := by
  let seg : unitInterval × TopCat.sphere.{w} n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ (1 - (p.1 : ℝ)) • (f p.2).down.1 + (p.1 : ℝ) • p.2.down.1
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp
        (continuous_uliftDown.comp (f.continuous.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)))
  have hseg_ne (p : unitInterval × TopCat.sphere.{w} n) : seg p ≠ 0 :=
    segment_ne_zero_of_ne_neg
      (mem_sphere_zero_iff_norm.1 p.2.down.2)
      (mem_sphere_zero_iff_norm.1 (f p.2).down.2)
      (fun h ↦ hf p.2 <| ULift.ext <|
        (Subtype.ext h).trans (diskBoundaryNeg_apply_down p.2).symm)
      p.1
  let H₀ := normalizeToSphere seg hseg_cont hseg_ne
  refine ⟨
    { toFun := fun p ↦ ULift.up (H₀ p)
      continuous_toFun := continuous_uliftUp.comp H₀.continuous
      map_zero_left := fun x ↦ ULift.ext <| Subtype.ext <| by
        rw [coe_normalizeToSphere_apply]
        simp [seg, NormedSpace.normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.1 (f x).down.2)]
      map_one_left := fun x ↦ ULift.ext <| Subtype.ext <| by
        rw [coe_normalizeToSphere_apply]
        simp [seg, NormedSpace.normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.1 x.down.2)] }⟩

/-- If `f x ≠ -x` for all `x ∈ S^n`, then `sphereIntDegree f = 1`. -/
theorem sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    sphereIntDegree f = 1 := by
  obtain ⟨H⟩ := nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg hf
  rw [sphereIntDegree_eq_of_homotopy H, sphereIntDegree_id]

/-- Over any ring `R`, if `f x ≠ -x` for all `x ∈ S^n`, then `sphereDegree R f = 1`. -/
theorem sphereDegree_eq_one_of_forall_ne_diskBoundaryNeg (R : Type u) [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    sphereDegree R f = 1 := by
  rw [sphereDegree_eq_intCast, sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg hf, Int.cast_one]

/-- **Antipodal coincidence criterion.** If `sphereIntDegree f ≠ 1`, then there exists `x ∈ S^n`
with `f x = -x`. -/
theorem exists_eq_diskBoundaryNeg_of_sphereIntDegree_ne_one {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : sphereIntDegree f ≠ 1) :
    ∃ x : TopCat.sphere.{w} n, f x = diskBoundaryNeg.{w} (n + 1) x := by
  by_contra! h
  exact hf (sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg h)

/-- **Homotopy to the antipodal map when fixed-point-free.** If `f x ≠ x` for all `x ∈ S^n`, then
`f` is homotopic to `diskBoundaryNeg (n + 1)`. -/
theorem nonempty_homotopy_diskBoundaryNeg_of_forall_ne {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    Nonempty (f.Homotopy ((diskBoundaryNeg.{w} (n + 1)).hom :
      C(TopCat.sphere.{w} n, TopCat.sphere.{w} n))) := by
  let α : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n) := (diskBoundaryNeg.{w} (n + 1)).hom
  have hα_inv (y : TopCat.sphere.{w} n) : α (α y) = y :=
    diskBoundaryNeg_diskBoundaryNeg_apply y
  have hαf : ∀ x, (α.comp f) x ≠ diskBoundaryNeg.{w} (n + 1) x := fun x h ↦
    hf x <| by
      have h' := congrArg α h
      exact (hα_inv (f x)).symm.trans (h'.trans (hα_inv x))
  obtain ⟨H⟩ := nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg hαf
  have H' := (ContinuousMap.Homotopy.refl α).comp H
  have hleft : α.comp (α.comp f) = f := ContinuousMap.ext fun x ↦ hα_inv (f x)
  have hright : α.comp (ContinuousMap.id (TopCat.sphere.{w} n)) = α := ContinuousMap.comp_id α
  rw [hleft, hright] at H'
  exact ⟨H'⟩

/-- If `f x ≠ x` for all `x ∈ S^n`, then `sphereIntDegree f = (-1) ^ (n + 1)`. -/
theorem sphereIntDegree_eq_neg_one_pow_of_forall_ne {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    sphereIntDegree f = (-1 : ℤ) ^ (n + 1) := by
  obtain ⟨H⟩ := nonempty_homotopy_diskBoundaryNeg_of_forall_ne hf
  exact (sphereIntDegree_eq_of_homotopy H).trans (sphereIntDegree_diskBoundaryNeg n)

/-- Over any ring `R`, if `f x ≠ x` for all `x ∈ S^n`, then `sphereDegree R f = (-1) ^ (n + 1)`. -/
theorem sphereDegree_eq_neg_one_pow_of_forall_ne (R : Type u) [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    sphereDegree R f = (-1 : R) ^ (n + 1) := by
  rw [sphereDegree_eq_intCast, sphereIntDegree_eq_neg_one_pow_of_forall_ne hf, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **Fixed-point criterion on spheres.** If `sphereIntDegree f ≠ (-1) ^ (n + 1)`, then `f` admits
a fixed point on `S^n`. -/
theorem exists_fixed_of_sphereIntDegree_ne_neg_one_pow {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : sphereIntDegree f ≠ (-1 : ℤ) ^ (n + 1)) :
    ∃ x : TopCat.sphere.{w} n, f x = x := by
  by_contra! h
  exact hf (sphereIntDegree_eq_neg_one_pow_of_forall_ne h)

/-- **Fixed-or-antipodal theorem on even-dimensional spheres (`TopCat.sphere (2 * m)`).** Every
continuous self-map `f` of `TopCat.sphere (2 * m)` admits a point `x` with `f x = x` or
`f x = -x`. -/
theorem exists_fixed_or_diskBoundaryNeg_even {m : ℕ}
    (f : C(TopCat.sphere.{w} (2 * m), TopCat.sphere.{w} (2 * m))) :
    ∃ x : TopCat.sphere.{w} (2 * m), f x = x ∨ f x = diskBoundaryNeg.{w} (2 * m + 1) x := by
  by_contra! h
  have h1 : sphereIntDegree f = (-1 : ℤ) ^ (2 * m + 1) :=
    sphereIntDegree_eq_neg_one_pow_of_forall_ne fun x ↦ (h x).1
  have h2 : sphereIntDegree f = 1 :=
    sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg fun x ↦ (h x).2
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  linarith

/-- **Fixed-or-antipodal theorem on `Metric.sphere` in `ℝ^{2m+1}`.** Every continuous self-map `f`
of the Euclidean unit `2m`-sphere admits `x` with `f x = x` or `f x = -x`. -/
theorem exists_fixed_or_neg_sphere_even {m : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, f x = x ∨ f x = -x := by
  let e : TopCat.sphere.{0} (2 * m) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 :=
    Homeomorph.ulift
  let g : C(TopCat.sphere.{0} (2 * m), TopCat.sphere.{0} (2 * m)) :=
    (e.symm : C(_, _)).comp (f.comp (e : C(_, _)))
  obtain ⟨y, hy | hy⟩ := exists_fixed_or_diskBoundaryNeg_even g
  · exact ⟨e y, Or.inl (e.symm.injective hy)⟩
  · refine ⟨e y, Or.inr ?_⟩
    have h1 : f (e y) = e (diskBoundaryNeg.{0} (2 * m + 1) y) := by
      have h' := congrArg e hy
      exact (e.apply_symm_apply (f (e y))).symm.trans h'
    exact h1.trans (diskBoundaryNeg_apply_down y)

/-- **Hairy Ball Theorem (general inner product space form).** On the unit sphere of any real inner
product space `E` of odd vector-space dimension `2 * m + 1`, every continuous tangent vector field
`v : C(sphere (0 : E) 1, E)` satisfying `⟪v x, x⟫_ℝ = 0` everywhere vanishes at some point. -/
theorem exists_zero_of_inner_eq_zero_sphere_of_finrank_even
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (hE : Module.finrank ℝ E = 2 * m + 1)
    (v : C(sphere (0 : E) 1, E))
    (hv : ∀ x : sphere (0 : E) 1, inner ℝ (v x) (x : E) = 0) :
    ∃ x : sphere (0 : E) 1, v x = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    (stdOrthonormalBasis ℝ E).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq (by simp [hE])))
  let eS : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ≃ₜ sphere (0 : E) 1 :=
    (L.symm.toHomeomorph.subtype fun x ↦ by simp)
  by_contra! hne
  let w : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      EuclideanSpace ℝ (Fin (2 * m + 1))) :=
    ⟨fun y ↦ L (v (eS y)), L.continuous.comp (v.continuous.comp eS.continuous)⟩
  have hw0 (y) : w y ≠ 0 := fun h0 ↦ hne (eS y) (L.injective (h0.trans L.map_zero.symm))
  let g := normalizeToSphere w w.continuous hw0
  obtain ⟨y, hy⟩ := exists_fixed_or_neg_sphere_even g
  have horth : inner ℝ ((g y : sphere _ 1) : EuclideanSpace ℝ (Fin (2 * m + 1))) y = 0 := by
    rw [coe_normalizeToSphere_apply, NormedSpace.normalize, real_inner_smul_left]
    have hinner : inner ℝ (w y) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) = 0 := by
      have hyE : (y : EuclideanSpace ℝ (Fin (2 * m + 1))) = L (eS y) :=
        (L.apply_symm_apply y).symm
      rw [hyE, show w y = L (v (eS y)) from rfl, L.inner_map_map]
      exact hv (eS y)
    rw [hinner, mul_zero]
  rcases hy with hy | hy
  · rw [hy, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 y.2, one_pow] at horth
    norm_num at horth
  · rw [hy, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 y.2, one_pow] at horth
    norm_num at horth

/-- **Hairy Ball Theorem on `S^{2m} ⊆ ℝ^{2m+1}`.** Every continuous tangent vector field
`v : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, EuclideanSpace ℝ (Fin (2 * m + 1)))`
satisfying `⟪v x, x⟫_ℝ = 0` for all `x` admits some `x` with `v x = 0`. -/
theorem exists_zero_of_inner_eq_zero_sphere_even {m : ℕ}
    (v : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      EuclideanSpace ℝ (Fin (2 * m + 1))))
    (hv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ (v x) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) = 0) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, v x = 0 :=
  exists_zero_of_inner_eq_zero_sphere_of_finrank_even finrank_euclideanSpace_fin v hv

/-- The group homomorphism `(TopCat.sphere n ≃ₜ TopCat.sphere n) →* ℤˣ` sending each
self-homeomorphism of `S^n` to its integral mapping degree in `ℤˣ = {1, -1}`. -/
def homeomorphSphereIntDegreeUnitsHom {n : ℕ} :
    (TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) →* ℤˣ where
  toFun e := (isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit
  map_one' := by
    ext
    exact ((isUnit_sphereDegree_homotopyEquiv ℤ
      (1 : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n).toHomotopyEquiv).unit_spec).trans
        (sphereDegree_id ℤ n)
  map_mul' e₁ e₂ := by
    ext
    rw [Units.val_mul,
      (isUnit_sphereDegree_homotopyEquiv ℤ (e₁ * e₂).toHomotopyEquiv).unit_spec,
      (isUnit_sphereDegree_homotopyEquiv ℤ e₁.toHomotopyEquiv).unit_spec,
      (isUnit_sphereDegree_homotopyEquiv ℤ e₂.toHomotopyEquiv).unit_spec]
    have hmul : ((e₁ * e₂ : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n).toHomotopyEquiv.toFun :
        C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) =
        (e₁ : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)).comp
          (e₂ : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) := rfl
    exact (congrArg (sphereDegree ℤ) hmul).trans (sphereDegree_comp_comm ℤ _ _)

/-- Explicit definition of `TauCeti.homeomorphSphereIntDegreeUnitsHom`. -/
theorem homeomorphSphereIntDegreeUnitsHom_def {n : ℕ}
    (e : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) :
    homeomorphSphereIntDegreeUnitsHom e =
      (isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit :=
  (rfl)

/-- Coercing `TauCeti.homeomorphSphereIntDegreeUnitsHom e` to `ℤ` recovers `sphereIntDegree e`. -/
@[simp]
theorem coe_homeomorphSphereIntDegreeUnitsHom_apply {n : ℕ}
    (e : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) :
    (homeomorphSphereIntDegreeUnitsHom e : ℤ) =
      sphereIntDegree (e : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :=
  ((isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit_spec).trans
    (sphereIntDegree_def _).symm

/-- **Injectivity of degree on free homeomorphism actions on even spheres.** If a group `G` acts
freely by homeomorphisms on `TopCat.sphere (2 * m)` via `ρ : G →* (S^{2m} ≃ₜ S^{2m})`, then the
composite degree homomorphism `G →* ℤˣ` is injective. -/
theorem injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Function.Injective (homeomorphSphereIntDegreeUnitsHom.comp ρ) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  have hdeg1 : sphereIntDegree (ρ g : C(TopCat.sphere.{w} (2 * m), TopCat.sphere.{w} (2 * m))) =
      1 := by
    have hv := congrArg Units.val hg
    rwa [MonoidHom.comp_apply, coe_homeomorphSphereIntDegreeUnitsHom_apply, Units.val_one] at hv
  have hdeg_neg : sphereIntDegree (ρ g : C(TopCat.sphere.{w} (2 * m), TopCat.sphere.{w} (2 * m))) =
      (-1 : ℤ) ^ (2 * m + 1) :=
    sphereIntDegree_eq_neg_one_pow_of_forall_ne (hfree g hg1)
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  linarith

/-- Any group acting freely by homeomorphisms on `TopCat.sphere (2 * m)` is finite. -/
theorem finite_of_free_homeomorph_even_sphere {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Finite G :=
  Finite.of_injective _ (injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free hfree)

/-- **Bound on free group actions on even spheres.** Any group `G` acting freely by homeomorphisms
on `TopCat.sphere (2 * m)` has cardinality `Nat.card G ≤ 2`. -/
theorem natCard_le_two_of_free_homeomorph_even_sphere {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Nat.card G ≤ 2 := by
  have : Finite G := finite_of_free_homeomorph_even_sphere hfree
  have hle := Nat.card_le_card_of_injective _
    (injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free hfree)
  have hcard : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact hle.trans_eq hcard

/-- `MulAction` form of finiteness for free continuous group actions on `TopCat.sphere (2 * m)`. -/
theorem finite_of_free_action_even_sphere {G : Type*} [Group G] {m : ℕ}
    [MulAction G (TopCat.sphere.{w} (2 * m))]
    [ContinuousConstSMul G (TopCat.sphere.{w} (2 * m))]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), g • x ≠ x) :
    Finite G :=
  let ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m)) :=
    { toFun := Homeomorph.smul
      map_one' := Homeomorph.ext (one_smul G)
      map_mul' g₁ g₂ := Homeomorph.ext (mul_smul g₁ g₂) }
  finite_of_free_homeomorph_even_sphere (ρ := ρ) hfree

/-- `MulAction` form of the `Nat.card G ≤ 2` bound for free continuous group actions on
`TopCat.sphere (2 * m)`. -/
theorem natCard_le_two_of_free_action_even_sphere {G : Type*} [Group G] {m : ℕ}
    [MulAction G (TopCat.sphere.{w} (2 * m))]
    [ContinuousConstSMul G (TopCat.sphere.{w} (2 * m))]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), g • x ≠ x) :
    Nat.card G ≤ 2 :=
  let ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m)) :=
    { toFun := Homeomorph.smul
      map_one' := Homeomorph.ext (one_smul G)
      map_mul' g₁ g₂ := Homeomorph.ext (mul_smul g₁ g₂) }
  natCard_le_two_of_free_homeomorph_even_sphere (ρ := ρ) hfree

end CoincidenceAndHairyBall

/-! ### Non-vacuity and sharpness witnesses on `S^2` vs. `S^1` -/

section Witnesses

/-- Positive witness on `S^2`: `deg(id_{S^2}) = 1`. -/
theorem sphereIntDegree_id_two :
    sphereIntDegree (ContinuousMap.id (TopCat.sphere.{w} 2)) = 1 :=
  sphereIntDegree_id 2

/-- Negative witness on `S^2`: the antipodal involution on `S^2 = ∂D^3` has integral degree `-1`. -/
theorem sphereIntDegree_diskBoundaryNeg_three :
    sphereIntDegree (n := 2) (diskBoundaryNeg.{w} 3).hom = -1 := by
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- The antipodal involution on `S^2` is fixed-point-free. -/
theorem forall_diskBoundaryNeg_three_ne_self (x : TopCat.sphere.{w} 2) :
    diskBoundaryNeg.{w} 3 x ≠ x :=
  not_isFixedPt_diskBoundaryNeg x

/-- Odd-sphere sharpness witness on `S^1`: the antipodal involution on `S^1 = ∂D^2` has integral
degree `1`. -/
theorem sphereIntDegree_diskBoundaryNeg_two :
    sphereIntDegree (n := 1) (diskBoundaryNeg.{w} 2).hom = 1 := by
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- The antipodal involution on `S^1` has degree `1` yet is fixed-point-free, showing that the
even-dimension hypothesis on `S^{2m}` is sharp. -/
theorem forall_diskBoundaryNeg_two_ne_self (x : TopCat.sphere.{w} 1) :
    diskBoundaryNeg.{w} 2 x ≠ x :=
  not_isFixedPt_diskBoundaryNeg x

/-- Odd-sphere sharpness witness for the Hairy Ball Theorem: on `S^1 ⊆ ℝ^2`, the quarter-turn
rotation `(x₀, x₁) ↦ (-x₁, x₀)` defines a continuous nowhere-zero tangent vector field. -/
theorem exists_nowhere_zero_tangent_circle :
    ∃ v : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, EuclideanSpace ℝ (Fin 2)),
      (∀ x, inner ℝ (v x) (x : EuclideanSpace ℝ (Fin 2)) = 0) ∧ ∀ x, v x ≠ 0 := by
  let rot : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun f ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -f 1 else f 0
  have hrot : Continuous rot :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply 1).neg
      · exact continuous_apply 0)
  let v : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ rot (WithLp.ofLp x.1),
      hrot.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩
  refine ⟨v, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hv0 : (v x).ofLp 0 = -(x.1.ofLp 1) := rfl
    have hv1 : (v x).ofLp 1 = x.1.ofLp 0 := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, hv0, hv1]
    ring
  · have hx1 : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hx1
    have hv0 : v x 0 = -(x.1 1) := rfl
    have hv1 : v x 1 = x.1 0 := rfl
    rw [hx] at hv0 hv1
    simp only [PiLp.zero_apply] at hv0 hv1
    nlinarith

end Witnesses

end TauCeti
