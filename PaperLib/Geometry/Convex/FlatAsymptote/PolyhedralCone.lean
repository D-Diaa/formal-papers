module

public import PaperLib.Geometry.Convex.FlatAsymptote.Klee
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Minkowski–Weyl Polyhedral Cone Equivalence and Stability of Convex Polyhedra

This module bridges `TauCeti.IsConvexPolyhedron` (finite intersections of closed affine
halfspaces) and `PointedCone.FG` (finitely generated pointed convex cones) in finite-dimensional
real normed spaces via the Minkowski–Weyl theorem, establishes stability of convex polyhedra
under Cartesian products, affine images (Fourier–Motzkin elimination), Minkowski sums, and
absence of flat asymptotes, and proves the affine Minkowski–Weyl decomposition for nonempty
convex polyhedra.

## Main results

- `PaperLib.Geometry.Convex.isConvexPolyhedron_prod`: Cartesian product of two convex polyhedra.
- `PaperLib.Geometry.Convex.isConvexPolyhedron_affineSubspace`,
  `PaperLib.Geometry.Convex.isConvexPolyhedron_submodule`: affine and linear subspaces are convex
  polyhedra.
- `PaperLib.Geometry.Convex.fg_isConvexPolyhedron`,
  `PaperLib.Geometry.Convex.fg_of_isConvexPolyhedron`,
  `PaperLib.Geometry.Convex.fg_iff_isConvexPolyhedron`: Minkowski–Weyl equivalence between
  finitely generated pointed cones and polyhedral cones.
- `PaperLib.Geometry.Convex.isConvexPolyhedron_image_affineMap`,
  `PaperLib.Geometry.Convex.isConvexPolyhedron_image_continuousAffineMap`: Fourier–Motzkin
  elimination / affine image stability of convex polyhedra.
- `PaperLib.Geometry.Convex.isConvexPolyhedron_minkowskiAdd`: Minkowski sum of two convex
  polyhedra is a convex polyhedron.
- `PaperLib.Geometry.Convex.isConvexPolyhedron_hasNoFlatAsymptotes`,
  `PaperLib.Geometry.Convex.fg_hasNoFlatAsymptotes`,
  `PaperLib.Geometry.Convex.fg_isClosed`: absence of flat asymptotes and closedness for convex
  polyhedra and finitely generated pointed cones.
- `PaperLib.Geometry.Convex.exists_minkowskiWeyl_polyhedron`: affine Minkowski–Weyl
  decomposition of a nonempty convex polyhedron into finitely many points in the polyhedron and
  finitely many recession directions.

## References

- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- Victor Klee, *Some characterizations of convex polyhedra*, Acta Math. 102 (1959), 79–107,
  DOI `10.1007/bf02559569`.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003,
  DOI `10.1007/978-1-4613-0019-9`.
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014, DOI `10.1017/cbo9781139003858`.
-/

public section

open scoped Pointwise

namespace PaperLib.Geometry.Convex

/-- The Cartesian product of two convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : TauCeti.IsConvexPolyhedron P₁) (h₂ : TauCeti.IsConvexPolyhedron P₂) :
    TauCeti.IsConvexPolyhedron (P₁ ×ˢ P₂) := by
  rw [show P₁ ×ˢ P₂ = ((ContinuousLinearMap.fst ℝ E₁ E₂).toContinuousAffineMap ⁻¹' P₁) ∩
    ((ContinuousLinearMap.snd ℝ E₁ E₂).toContinuousAffineMap ⁻¹' P₂) by ext p; simp]
  exact (h₁.preimage _).inter (h₂.preimage _)

section PolyhedronNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every affine subspace of a finite-dimensional real normed space is a convex polyhedron. -/
theorem isConvexPolyhedron_affineSubspace (M : AffineSubspace ℝ E) :
    TauCeti.IsConvexPolyhedron (M : Set E) := by
  classical
  rcases (M : Set E).eq_empty_or_nonempty with hM | ⟨x₀, hx₀⟩
  · rw [hM, show (∅ : Set E) = {x : E | ContinuousAffineMap.const ℝ E (1 : ℝ) x ≤ 0} by
      ext x; simp]
    exact TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E (1 : ℝ))
  · let L : Submodule ℝ E := M.direction
    let b := Module.Free.chooseBasis ℝ (E ⧸ L)
    let φ : _ → (E →ᴬ[ℝ] ℝ) := fun i ↦
      ((b.coord i).comp L.mkQ).toContinuousLinearMap.toContinuousAffineMap -
        ContinuousAffineMap.const ℝ E ((b.coord i) (L.mkQ x₀))
    have hM_eq : (M : Set E) = {x : E | ∀ i, φ i x ≤ 0} ∩ {x : E | ∀ i, (-φ i) x ≤ 0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq, φ,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply, ContinuousAffineMap.coe_const,
        Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, sub_nonpos, neg_nonpos]
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub,
        ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ⟨fun hq ↦ ⟨fun i ↦ by simp [hq], fun i ↦ by simp [hq]⟩,
        fun ⟨hle, hge⟩ ↦ b.ext_elem fun i ↦ le_antisymm (hle i) (sub_nonneg.mp (hge i))⟩
    rw [hM_eq]
    exact (TauCeti.isConvexPolyhedron_setOf_forall φ).inter
      (TauCeti.isConvexPolyhedron_setOf_forall fun i ↦ -φ i)

/-- Every linear subspace of a finite-dimensional real normed space is a convex polyhedron. -/
theorem isConvexPolyhedron_submodule (L : Submodule ℝ E) :
    TauCeti.IsConvexPolyhedron (L : Set E) := by
  simpa using isConvexPolyhedron_affineSubspace L.toAffineSubspace

/-- Every finitely generated pointed convex cone in a finite-dimensional real normed space is a
convex polyhedron. -/
theorem fg_isConvexPolyhedron {C : PointedCone ℝ E} (hC : C.FG) :
    TauCeti.IsConvexPolyhedron (C : Set E) := by
  obtain ⟨s, hs⟩ := PointedCone.fg_iff_dualFG.mp hC
  let g : s → (E →ᴬ[ℝ] ℝ) := fun f ↦ (-f.1).toContinuousLinearMap.toContinuousAffineMap
  rw [show (C : Set E) = {x : E | ∀ f : s, g f x ≤ 0} by
    ext x; rw [SetLike.mem_coe, ← hs, PointedCone.mem_dual]; simp [g]]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every pointed convex cone whose carrier is a convex polyhedron in a finite-dimensional real
normed space is finitely generated. -/
theorem fg_of_isConvexPolyhedron {C : PointedCone ℝ E}
    (hC : TauCeti.IsConvexPolyhedron (C : Set E)) : C.FG := by
  classical
  obtain ⟨n, g, hC_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hC
  have hC_mem : ∀ y : E, y ∈ C ↔ ∀ i : Fin n, g i y ≤ 0 := fun y ↦ by
    rw [← SetLike.mem_coe, hC_eq]; rfl
  have h0 : ∀ i : Fin n, g i 0 ≤ 0 := fun i ↦ (hC_mem 0).mp C.zero_mem i
  have hlin_le : ∀ x ∈ C, ∀ i : Fin n, (g i).contLinear x ≤ 0 := fun x hx i ↦ by
    by_contra hgt; push Not at hgt
    let t : ℝ := (-g i 0 + 1) / (g i).contLinear x
    have htx : g i (t • x) ≤ 0 :=
      (hC_mem _).mp (C.smul_mem (div_nonneg (by linarith [h0 i]) hgt.le) hx) i
    have hval := (g i).contLinear_apply_vsub (t • x) 0
    simp only [vsub_eq_sub, sub_zero, map_smul, smul_eq_mul] at hval
    have hmul : t * (g i).contLinear x = -g i 0 + 1 := div_mul_cancel₀ _ hgt.ne'; linarith
  refine PointedCone.fg_iff_dualFG.mpr
    ⟨Finset.univ.image fun i ↦ -(g i).contLinear.toLinearMap, ?_⟩
  ext x
  rw [PointedCone.mem_dual]; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, LinearMap.id_coe, id_eq,
    LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff]
  refine ⟨fun hx ↦ (hC_mem x).mpr fun i ↦ ?_, fun hx i ↦ hlin_le x hx i⟩
  have h := (g i).contLinear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h
  linarith [hx i, h0 i]

/-- **Minkowski–Weyl polyhedral cone equivalence:** in a finite-dimensional real normed space, a
pointed convex cone is finitely generated if and only if its carrier is a convex polyhedron. -/
theorem fg_iff_isConvexPolyhedron (C : PointedCone ℝ E) :
    C.FG ↔ TauCeti.IsConvexPolyhedron (C : Set E) :=
  ⟨fg_isConvexPolyhedron, fg_of_isConvexPolyhedron⟩

/-- **Fourier–Motzkin elimination / affine image stability:** the image of a convex polyhedron
under any affine map between finite-dimensional real normed spaces is a convex polyhedron. -/
theorem isConvexPolyhedron_image_affineMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (T : E →ᵃ[ℝ] F) :
    TauCeti.IsConvexPolyhedron (T '' P) := by
  classical
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let S : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image fun i ↦
    -((g i).contLinear.toLinearMap.comp (LinearMap.fst ℝ E ℝ) + (g i 0) • LinearMap.snd ℝ E ℝ))
  let K : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (S : Set (Module.Dual ℝ (E × ℝ)))
  have hK_mem : ∀ p : E × ℝ,
      p ∈ K ↔ 0 ≤ p.2 ∧ ∀ i : Fin n, (g i).contLinear p.1 + p.2 * g i 0 ≤ 0 := fun p ↦ by
    rw [PointedCone.mem_dual]; simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_insert_iff, Set.mem_range, forall_eq_or_imp, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.id_coe, id_eq, LinearMap.snd_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
      LinearMap.smul_apply, smul_eq_mul, Left.nonneg_neg_iff]
    exact ⟨fun ⟨hp2, hi⟩ ↦ ⟨hp2, fun i ↦ by linarith [hi i]⟩,
      fun ⟨hp2, hi⟩ ↦ ⟨hp2, fun i ↦ by linarith [hi i]⟩⟩
  let Φ : (E × ℝ) →ₗ[ℝ] (F × ℝ) :=
    (T.linear.comp (LinearMap.fst ℝ E ℝ) + (LinearMap.snd ℝ E ℝ).smulRight (T 0)).prod
      (LinearMap.snd ℝ E ℝ)
  have hΦ_one : ∀ x : E, Φ (x, (1 : ℝ)) = (T x, (1 : ℝ)) := fun x ↦ by
    change (T.linear x + (1 : ℝ) • T 0, (1 : ℝ)) = (T x, (1 : ℝ)); congr 1
    have h := T.linear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h
    rw [one_smul, h]; abel
  let ι : F →ᴬ[ℝ] (F × ℝ) := (ContinuousLinearMap.inl ℝ F ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ F ((0 : F), (1 : ℝ))
  have himg_eq :
      T '' {x : E | ∀ i, g i x ≤ 0} = ι ⁻¹' ((K.map Φ : PointedCone ℝ (F × ℝ)) : Set (F × ℝ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, ι,
      ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.inl_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      Prod.mk_add_mk, add_zero, zero_add, SetLike.mem_coe, PointedCone.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x, (1 : ℝ)), (hK_mem (x, 1)).mpr ⟨zero_le_one, fun i ↦ ?_⟩, hΦ_one x⟩
      have h := (g i).contLinear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h
      linarith [hx i]
    · rintro ⟨p, hpK, hΦp⟩
      change (T.linear p.1 + p.2 • T 0, p.2) = (y, (1 : ℝ)) at hΦp
      rw [Prod.mk.injEq] at hΦp; obtain ⟨hy, hp2⟩ := hΦp; refine ⟨p.1, fun i ↦ ?_, ?_⟩
      · have h := (g i).contLinear_apply_vsub p.1 0; simp only [vsub_eq_sub, sub_zero] at h
        have h1 := ((hK_mem p).mp hpK).2 i; rw [hp2, one_mul] at h1; linarith
      · have h := T.linear_apply_vsub p.1 0; simp only [vsub_eq_sub, sub_zero] at h
        rw [h, hp2, one_smul, sub_add_cancel] at hy; exact hy
  rw [himg_eq]
  exact (fg_isConvexPolyhedron
    (Submodule.FG.map (Φ.restrictScalars _) (PointedCone.DualFG.fg ⟨S, rfl⟩))).preimage ι

/-- The image of a convex polyhedron under a continuous affine map between finite-dimensional
real normed spaces is a convex polyhedron. -/
theorem isConvexPolyhedron_image_continuousAffineMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (T : E →ᴬ[ℝ] F) :
    TauCeti.IsConvexPolyhedron (T '' P) :=
  isConvexPolyhedron_image_affineMap hP T.toAffineMap

/-- The Minkowski sum of two convex polyhedra in a finite-dimensional real normed space is a
convex polyhedron. -/
theorem isConvexPolyhedron_minkowskiAdd {P Q : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hQ : TauCeti.IsConvexPolyhedron Q) :
    TauCeti.IsConvexPolyhedron (P + Q) := by
  let S : (E × E) →ᵃ[ℝ] E := (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E).toAffineMap
  rw [show P + Q = S '' (P ×ˢ Q) by ext z; simp [S, Set.mem_add]]
  exact isConvexPolyhedron_image_affineMap (isConvexPolyhedron_prod hP hQ) S

omit [FiniteDimensional ℝ E] in
private theorem hasNoFlatAsymptotes_setOf_le (g : E →ᴬ[ℝ] ℝ) :
    HasNoFlatAsymptotes {x : E | g x ≤ 0} := by
  rw [hasNoFlatAsymptotes_def]; intro M hM
  obtain ⟨y₀, hy₀⟩ := hM.nonempty_affine; have hdisj := hM.disjoint; have hy₀_pos : 0 < g y₀ := by
    by_contra hle; push Not at hle; exact Set.disjoint_left.mp hdisj hle hy₀
  have hdir_zero : ∀ v ∈ M.direction, g.contLinear v = 0 := fun v hv ↦ by
    by_contra hne
    let t : ℝ := (-g y₀) / g.contLinear v; have hyM : t • v +ᵥ y₀ ∈ M :=
      (AffineSubspace.vadd_mem_iff_mem_direction _ hy₀).mpr (M.direction.smul_mem t hv)
    have hgy : g (t • v +ᵥ y₀) = 0 := by
      have h := g.contLinear_apply_vsub (t • v +ᵥ y₀) y₀
      rw [vadd_vsub, map_smul, smul_eq_mul, vsub_eq_sub] at h
      have hmul : t * g.contLinear v = -g y₀ := div_mul_cancel₀ _ hne; linarith
    exact Set.disjoint_left.mp hdisj (le_of_eq hgy) hyM
  have hg_const : ∀ y ∈ M, g y = g y₀ := fun y hy ↦ by
    have h := g.contLinear_apply_vsub y y₀
    rw [hdir_zero _ (AffineSubspace.vsub_mem_direction hy hy₀), vsub_eq_sub] at h; linarith
  let C : ℝ := ‖g.contLinear‖ + 1; have hC : 0 < C := by positivity
  obtain ⟨x, hx, y, hy, hdist⟩ := (isFlatAsymptote_iff.mp hM).2.2
    (g y₀ / C) (div_pos hy₀_pos hC)
  have hdiff : g y - g x = g.contLinear (y - x) := by
    have h := g.contLinear_apply_vsub y x; simpa [vsub_eq_sub] using h.symm
  have hbound : g y - g x ≤ C * dist x y := by
    rw [hdiff, dist_comm, dist_eq_norm]
    exact (Real.le_norm_self _).trans ((g.contLinear.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg g.contLinear]) (norm_nonneg _)))
  have hlt : C * dist x y < g y₀ := (lt_div_iff₀' hC).mp hdist
  have hgy : g y = g y₀ := hg_const y hy; have hgx : g x ≤ 0 := hx; linarith

/-- Every convex polyhedron in a finite-dimensional real normed space has no flat asymptotes. -/
theorem isConvexPolyhedron_hasNoFlatAsymptotes {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) : HasNoFlatAsymptotes P := by
  let m := Module.finrank ℝ E; let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin m))
      finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
  obtain ⟨n, g, hg_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (hP.preimage e.symm.toContinuousLinearMap.toContinuousAffineMap)
  have hno_eucl : HasNoFlatAsymptotes (e.symm ⁻¹' P) := by
    rw [show (e.symm : EuclideanSpace ℝ (Fin m) → E) ⁻¹' P =
        ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin m) | g i z ≤ 0} by
      ext z
      simpa using Set.ext_iff.mp hg_eq z]
    simpa using hasNoFlatAsymptotes_biInter Finset.univ
      (fun i ↦ {z : EuclideanSpace ℝ (Fin m) | g i z ≤ 0})
      (fun i _ ↦ (TauCeti.isConvexPolyhedron_setOf_le (g i)).isClosed)
      (fun i _ ↦ (TauCeti.isConvexPolyhedron_setOf_le (g i)).convex)
      (fun i _ ↦ hasNoFlatAsymptotes_setOf_le (g i))
  rw [show P = e.toAffineMap ⁻¹' (e.symm ⁻¹' P) by ext x; simp]
  exact hno_eucl.preimage_affineMap e.toAffineMap

/-- Every finitely generated pointed convex cone in a finite-dimensional real normed space has no
flat asymptotes. -/
theorem fg_hasNoFlatAsymptotes {C : PointedCone ℝ E} (hC : C.FG) :
    HasNoFlatAsymptotes (C : Set E) :=
  isConvexPolyhedron_hasNoFlatAsymptotes (fg_isConvexPolyhedron hC)

/-- Every finitely generated pointed convex cone in a finite-dimensional real normed space is
closed. -/
theorem fg_isClosed {C : PointedCone ℝ E} (hC : C.FG) : IsClosed (C : Set E) :=
  (fg_isConvexPolyhedron hC).isClosed

/-- **Affine Minkowski–Weyl decomposition for convex polyhedra:** every nonempty convex
polyhedron `P` in a finite-dimensional real normed space is generated by finitely many points
`v : Fin p → E` in `P` and finitely many recession directions
`g : Fin q → E` in `Set.recessionCone ℝ P`, so that every `y ∈ P` decomposes as a convex
combination of `v` plus a nonnegative conical combination of `g`. -/
theorem exists_minkowskiWeyl_polyhedron {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) :
    ∃ (p q : ℕ) (v : Fin p → E) (g : Fin q → E),
      (∀ j, v j ∈ P) ∧
      (∀ j, g j ∈ Set.recessionCone ℝ P) ∧
      ∀ y ∈ P,
        ∃ (θ : Fin p → ℝ) (α : Fin q → ℝ),
          (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j = 1) ∧ (∀ j, 0 ≤ α j) ∧
          y = ∑ j, θ j • v j + ∑ j, α j • g j := by
  classical
  obtain ⟨m, b, hb_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  have hP_mem : ∀ x : E, x ∈ P ↔ ∀ i : Fin m, b i x ≤ 0 := fun x ↦ by
    rw [hb_eq]; rfl
  let S : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image fun i ↦
    -((b i).contLinear.toLinearMap.comp (LinearMap.fst ℝ E ℝ) + (b i 0) • LinearMap.snd ℝ E ℝ))
  let K : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (S : Set (Module.Dual ℝ (E × ℝ)))
  have hK_mem : ∀ z : E × ℝ,
      z ∈ K ↔ 0 ≤ z.snd ∧ ∀ i : Fin m, (b i).contLinear z.fst + z.snd * b i 0 ≤ 0 := fun z ↦ by
    rw [PointedCone.mem_dual]
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, forall_eq_or_imp, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.id_coe, id_eq, LinearMap.snd_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
      LinearMap.smul_apply, smul_eq_mul, Left.nonneg_neg_iff]
    exact ⟨fun ⟨hz2, hi⟩ ↦ ⟨hz2, fun i ↦ by linarith [hi i]⟩,
      fun ⟨hz2, hi⟩ ↦ ⟨hz2, fun i ↦ by linarith [hi i]⟩⟩
  have hK_fg : K.FG := PointedCone.DualFG.fg ⟨S, rfl⟩
  obtain ⟨S_gen, hS_gen⟩ := hK_fg
  have hS_mem_K : ∀ z ∈ S_gen, z ∈ K := fun z hz ↦ by
    rw [← hS_gen]
    exact PointedCone.subset_hull hz
  have hS_nonneg : ∀ z ∈ S_gen, 0 ≤ z.snd := fun z hz ↦ ((hK_mem z).mp (hS_mem_K z hz)).left
  let eV := S_gen.positiveSliceGenerators.equivFin
  let eG := S_gen.zeroSliceGenerators.equivFin
  refine ⟨S_gen.positiveSliceGenerators.card, S_gen.zeroSliceGenerators.card,
    fun j ↦ (eV.symm j).val, fun j ↦ (eG.symm j).val, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨z, hzS, ht, hxt⟩ := Finset.mem_positiveSliceGenerators.mp (eV.symm j).property
    refine (hP_mem _).mpr fun i ↦ ?_
    have hi := ((hK_mem z).mp (hS_mem_K z hzS)).right i
    have hv := (b i).contLinear_apply_vsub (eV.symm j).val 0
    have hlin : (b i).contLinear (eV.symm j).val = z.snd⁻¹ * (b i).contLinear z.fst := by
      rw [← hxt, map_smul, smul_eq_mul]
    simp only [vsub_eq_sub, sub_zero] at hv
    have hmul : z.snd⁻¹ * ((b i).contLinear z.fst + z.snd * b i 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hi
    rw [mul_add, inv_mul_cancel_left₀ ht.ne'] at hmul
    dsimp only
    linarith
  · intro j
    obtain ⟨z, hzS, ht, hxt⟩ := Finset.mem_zeroSliceGenerators.mp (eG.symm j).property
    have hne' : {y : E | ∀ i : Fin m, (b i).toAffineMap y ≤ 0}.Nonempty := by
      simpa [← hb_eq] using hne
    rw [hb_eq]
    refine (Set.mem_recessionCone_setOf_forall_iff (g := fun i ↦ (b i).toAffineMap) hne').mpr
      fun i ↦ ?_
    have hi := ((hK_mem z).mp (hS_mem_K z hzS)).right i
    change z.snd = 0 at ht
    change z.fst = (eG.symm j).val at hxt
    change (b i).contLinear (eG.symm j).val ≤ 0
    rw [ht, zero_mul, add_zero, hxt] at hi
    exact hi
  · intro y hy
    have hyK : (y, (1 : ℝ)) ∈ K := (hK_mem (y, 1)).mpr ⟨zero_le_one, fun i ↦ by
      have h := (b i).contLinear_apply_vsub y 0
      simp only [vsub_eq_sub, sub_zero] at h
      linarith [(hP_mem y).mp hy i]⟩
    have hy_slice : y ∈ {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (S_gen : Set (E × ℝ))} := by
      simpa [hS_gen] using hyK
    rw [Finset.setOf_prod_one_mem_hull_eq_convexHull_add S_gen hS_nonneg] at hy_slice
    obtain ⟨y₀, hy₀, y₁, hy₁, hy_eq⟩ := Set.mem_add.mp hy_slice
    obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hy₀_eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp hy₀
    obtain ⟨c, hc_supp, hc_nonneg, hy₁_eq⟩ := PointedCone.mem_hull_set.mp hy₁
    let φ : ι → Fin S_gen.positiveSliceGenerators.card := fun i ↦ eV ⟨z i, hz_mem i⟩
    refine ⟨fun j ↦ ∑ i ∈ Finset.univ with φ i = j, w i, fun j ↦ c (eG.symm j).val,
      fun j ↦ Finset.sum_nonneg fun i _ ↦ hw_nonneg i, ?_, fun j ↦ hc_nonneg _, ?_⟩
    · rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w]
      exact hw_sum
    · have hsum_v :
          ∑ j : Fin S_gen.positiveSliceGenerators.card,
            (∑ i ∈ Finset.univ with φ i = j, w i) • (eV.symm j).val = y₀ := by
        calc
          ∑ j, (∑ i ∈ Finset.univ with φ i = j, w i) • (eV.symm j).val
              = ∑ j, ∑ i ∈ Finset.univ with φ i = j, w i • (eV.symm j).val :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
          _ = ∑ j, ∑ i ∈ Finset.univ with φ i = j, w i • z i := by
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
                have hφ : φ i = j := (Finset.mem_filter.mp hi).right
                have hvz : (eV.symm j).val = z i := by
                  rw [← hφ]
                  exact congrArg Subtype.val (eV.symm_apply_apply ⟨z i, hz_mem i⟩)
                rw [hvz]
          _ = ∑ i, w i • z i :=
                Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ w i • z i)
          _ = y₀ := hy₀_eq
      have hsum_g :
          ∑ j : Fin S_gen.zeroSliceGenerators.card, c (eG.symm j).val • (eG.symm j).val = y₁ := by
        calc
          ∑ j, c (eG.symm j).val • (eG.symm j).val
              = ∑ u : S_gen.zeroSliceGenerators, c u.val • u.val :=
                Fintype.sum_equiv eG.symm _ (fun u ↦ c u.val • u.val) fun _ ↦ rfl
          _ = ∑ u ∈ S_gen.zeroSliceGenerators, c u • u :=
                Finset.sum_coe_sort S_gen.zeroSliceGenerators fun u ↦ c u • u
          _ = ∑ u ∈ c.support, c u • u := by
                symm
                refine Finset.sum_subset (Finset.coe_subset.mp hc_supp) fun u _ hu ↦ ?_
                simp [Finsupp.notMem_support_iff.mp hu]
          _ = y₁ := hy₁_eq
      rw [hsum_v, hsum_g, hy_eq]

end PolyhedronNormed

end PaperLib.Geometry.Convex
