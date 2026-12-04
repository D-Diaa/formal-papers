module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Piecewise-Affine Fiber Polytopes and the Fiber-Switch Face-Polynomial Identity

General piecewise-affine fiber polytopes $Q(B, L, U) = \{(x, z) \in B \times \mathbb{R} :
L(x) \le z \le U(x)\}$ for convex piecewise-affine $L = \max_i \ell_i$ and concave
piecewise-affine $U = \min_j u_j$ over a convex polytope $B$, built on
`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly,Subdivision}`:
Minkowski–Weyl polytopality of fiber polytopes, identification of the min-subdivision of
$u_j - \ell_i$ with the common refinement of the max-subdivision of $\ell$ and min-subdivision of
$u$, complete classification of vertical, lower-graph, upper-graph, and overlap faces, the general
fiber-polytope face-polynomial expansion, Fourier's fiber-switch face-polynomial identity,
and concrete non-vacuity witnesses on `ℝ × ℝ`.

## Main declarations

- `Convex.fiberPolytope`, `Convex.fiberPolytope_def`, `Convex.mem_fiberPolytope_iff`,
  `Convex.fiberPolytope_nonempty`, `Convex.fst_image_fiberPolytope`,
  `Convex.isFace_fiberPolytope_of_isFace`, `Convex.affineDim_fiberPolytope_of_exists_lt`,
  `Convex.isPolytope_fiberPolytope_pwMax_pwMin`.
- `Convex.pwMin_sub_eq_pwMin_sub_pwMax`, `Convex.minCell_sub_eq_inter`,
  `Convex.minSubdivision_sub_eq_refinement`.
- `Convex.IsVerticalFace`, `Convex.isVerticalFace_def`, `Convex.isVerticalFace_iff`,
  `Convex.isFace_and_subset_lowerGraph_iff`, `Convex.isFace_and_subset_upperGraph_iff`,
  `Convex.isFace_and_subset_bothGraphs_iff`, `Convex.affineDim_lowerGraph_image`,
  `Convex.affineDim_upperGraph_image`.
- `Convex.facePoly_fiberPolytope_pwMax_pwMin`, `Convex.facePoly_fiberSwitch`.
- Concrete witnesses: `Convex.facePoly_fiberSwitch_unitTriangle_real`,
  `Convex.exists_isVerticalFace_and_not_isVerticalFace_real`.
-/

@[expose] public section

open Set Filter Topology
open scoped Polynomial

namespace Convex

/-! ### Fiber polytopes -/

section FiberPolytopeBasic

variable {E : Type*}

/-- The **fiber polytope** over a base `B ⊆ E` bounded below by `L` and above by `U`:
`{(x, z) ∈ E × ℝ | x ∈ B ∧ L x ≤ z ∧ z ≤ U x}`. -/
def fiberPolytope (B : Set E) (L U : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ B ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1}

theorem fiberPolytope_def (B : Set E) (L U : E → ℝ) :
    fiberPolytope B L U = {p | p.1 ∈ B ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1} := rfl

@[simp, grind =]
theorem mem_fiberPolytope_iff {B : Set E} {L U : E → ℝ} {p : E × ℝ} :
    p ∈ fiberPolytope B L U ↔ p.1 ∈ B ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1 := Iff.rfl

/-- A fiber polytope is nonempty whenever its base is nonempty and `L ≤ U` on the base. -/
theorem fiberPolytope_nonempty {B : Set E} {L U : E → ℝ}
    (hBne : B.Nonempty) (hle : ∀ x ∈ B, L x ≤ U x) :
    (fiberPolytope B L U).Nonempty :=
  let ⟨x, hx⟩ := hBne
  ⟨(x, L x), hx, le_rfl, hle x hx⟩

/-- When `L ≤ U` on `B`, the first projection maps `fiberPolytope B L U` onto `B`. -/
theorem fst_image_fiberPolytope {B : Set E} {L U : E → ℝ} (hle : ∀ x ∈ B, L x ≤ U x) :
    Prod.fst '' fiberPolytope B L U = B :=
  Subset.antisymm (fun _ ⟨_, hp, hpeq⟩ ↦ hpeq ▸ hp.1)
    fun x hx ↦ ⟨(x, L x), ⟨hx, le_rfl, hle x hx⟩, rfl⟩

private lemma graph_image_fst_image {F : Set (E × ℝ)} {g : E → ℝ}
    (hF : F ⊆ {p | p.2 = g p.1}) :
    (fun x ↦ (x, g x)) '' (Prod.fst '' F) = F := by
  ext ⟨x, z⟩; simp only [mem_image, Prod.exists]
  exact ⟨fun ⟨_, ⟨a, b, hab, hya⟩, hEq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; subst hya; rwa [← hF hab],
    fun h ↦ ⟨x, ⟨x, z, h, rfl⟩, Prod.ext rfl (hF h).symm⟩⟩

end FiberPolytopeBasic

section FiberPolytopeGeom

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `L ≤ U` on `G` and `L x₀ < U x₀` for some `x₀ ∈ G`, then the fiber polytope over `G`
has affine dimension `affineDim G + 1`. -/
theorem affineDim_fiberPolytope_of_exists_lt [FiniteDimensional ℝ E] {G : Set E} {L U : E → ℝ}
    (hle : ∀ x ∈ G, L x ≤ U x) (hlt : ∃ x ∈ G, L x < U x) :
    affineDim (fiberPolytope G L U) = affineDim G + 1 := by
  set F := fiberPolytope G L U
  have hspan : vectorSpan ℝ F = (vectorSpan ℝ G).prod (⊤ : Submodule ℝ ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact ⟨vsub_mem_vectorSpan ℝ hp.1 hq.1, trivial⟩
    · obtain ⟨x₀, hx₀G, hx₀lt⟩ := hlt
      have h01 : ((0 : E), (1 : ℝ)) ∈ vectorSpan ℝ F := by
        have hdiff : ((0 : E), U x₀ - L x₀) ∈ vectorSpan ℝ F := by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ
            (show (x₀, U x₀) ∈ F from ⟨hx₀G, hx₀lt.le, le_rfl⟩)
            (show (x₀, L x₀) ∈ F from ⟨hx₀G, le_rfl, hx₀lt.le⟩)
        simpa [inv_mul_cancel₀ (sub_pos.mpr hx₀lt).ne'] using
          (vectorSpan ℝ F).smul_mem (U x₀ - L x₀)⁻¹ hdiff
      have hle_in : vectorSpan ℝ G ≤ (vectorSpan ℝ F).comap (LinearMap.inl ℝ E ℝ) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hxG, y, hyG, rfl⟩
        have hxy : (x - y, L x - L y) ∈ vectorSpan ℝ F :=
          vsub_mem_vectorSpan ℝ (show (x, L x) ∈ F from ⟨hxG, le_rfl, hle x hxG⟩)
            (show (y, L y) ∈ F from ⟨hyG, le_rfl, hle y hyG⟩)
        have hvert : ((0 : E), L x - L y) ∈ vectorSpan ℝ F := by
          simpa using (vectorSpan ℝ F).smul_mem (L x - L y) h01
        simpa [LinearMap.inl_apply] using (vectorSpan ℝ F).sub_mem hxy hvert
      rintro ⟨v, t⟩ ⟨hvG, -⟩
      have h1 : (v, (0 : ℝ)) ∈ vectorSpan ℝ F := hle_in hvG
      have h2 : ((0 : E), t) ∈ vectorSpan ℝ F := by simpa using (vectorSpan ℝ F).smul_mem t h01
      simpa using (vectorSpan ℝ F).add_mem h1 h2
  let e : (vectorSpan ℝ G × ℝ) ≃ₗ[ℝ] ((vectorSpan ℝ G).prod (⊤ : Submodule ℝ ℝ)) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
      invFun := fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [affineDim_def, hspan, ← e.finrank_eq, Module.finrank_prod, Module.finrank_self, affineDim_def]

end FiberPolytopeGeom

section FiberPolytopeNormed

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any face `G` of `B` (with `L ≤ U` on `B`), `fiberPolytope G L U` is a face of
`fiberPolytope B L U`. -/
theorem isFace_fiberPolytope_of_isFace {B G : Set E} {L U : E → ℝ}
    (hle : ∀ x ∈ B, L x ≤ U x) (hG : IsFace B G) :
    IsFace (fiberPolytope B L U) (fiberPolytope G L U) := by
  rintro ⟨p₀, hp₀G, _, _⟩
  obtain ⟨f, hGf⟩ := hG ⟨p₀.1, hp₀G⟩
  refine ⟨f.comp (ContinuousLinearMap.fst ℝ E ℝ), ?_⟩
  ext ⟨x, z⟩
  simp only [mem_fiberPolytope_iff, mem_ofPred_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst']
  refine ⟨fun ⟨hxG, hLx, hxU⟩ ↦ ?_, fun ⟨⟨hxB, hLx, hxU⟩, hmax⟩ ↦ ?_⟩
  · rw [hGf] at hxG; exact ⟨⟨hxG.1, hLx, hxU⟩, fun q hq ↦ hxG.2 q.1 hq.1⟩
  · refine ⟨?_, hLx, hxU⟩; rw [hGf]
    exact ⟨hxB, fun y hyB ↦ hmax (y, L y) ⟨hyB, le_rfl, hle y hyB⟩⟩

variable [FiniteDimensional ℝ E]

private def toContAffineProd (f : (E × ℝ) →ᵃ[ℝ] ℝ) : (E × ℝ) →ᴬ[ℝ] ℝ :=
  ⟨f, f.continuous_of_finiteDimensional⟩

/-- A fiber polytope over a nonempty polytope `B` bounded by `pwMax ℓ ≤ pwMin u` is again a
convex polytope. -/
theorem isPolytope_fiberPolytope_pwMax_pwMin [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) :
    IsPolytope (fiberPolytope B (pwMax ℓ) (pwMin u)) := by
  set Q := fiberPolytope B (pwMax ℓ) (pwMin u)
  have hQne : Q.Nonempty := fiberPolytope_nonempty hBne hle
  obtain ⟨n, gB, hBeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hBne, hB⟩).isConvexPolyhedron
  let fstA : (E × ℝ) →ᵃ[ℝ] E := (LinearMap.fst ℝ E ℝ).toAffineMap
  let sndA : (E × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ E ℝ).toAffineMap
  let fB : Fin n → ((E × ℝ) →ᴬ[ℝ] ℝ) := fun r ↦ toContAffineProd ((gB r).toAffineMap.comp fstA)
  let fL : ι → ((E × ℝ) →ᴬ[ℝ] ℝ) := fun i ↦ toContAffineProd ((ℓ i).comp fstA - sndA)
  let fU : κ → ((E × ℝ) →ᴬ[ℝ] ℝ) := fun j ↦ toContAffineProd (sndA - (u j).comp fstA)
  have hQeq : Q = ({p | ∀ r, fB r p ≤ 0} ∩ {p | ∀ i, fL i p ≤ 0}) ∩ {p | ∀ j, fU j p ≤ 0} := by
    ext ⟨x, z⟩
    simp only [Q, mem_fiberPolytope_iff, mem_inter_iff, mem_ofPred_eq, fB, fL, fU,
      toContAffineProd, fstA, sndA, ContinuousAffineMap.coe_mk, ContinuousAffineMap.coe_toAffineMap,
      AffineMap.coe_comp, FunLike.coe_sub, LinearMap.coe_toAffineMap, Function.comp_apply,
      Pi.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_nonpos, hBeq]
    have hL_iff : pwMax ℓ x ≤ z ↔ ∀ i, ℓ i x ≤ z := by
      rw [pwMax_def, Finset.sup'_le_iff]; simp
    have hU_iff : z ≤ pwMin u x ↔ ∀ j, z ≤ u j x := by
      rw [pwMin_def, Finset.le_inf'_iff]; simp
    rw [hL_iff, hU_iff, and_assoc]
  have hQpoly : TauCeti.IsConvexPolyhedron Q := hQeq ▸
    ((TauCeti.isConvexPolyhedron_setOf_forall fB).inter
      (TauCeti.isConvexPolyhedron_setOf_forall fL)).inter
      (TauCeti.isConvexPolyhedron_setOf_forall fU)
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨j₀⟩ := ‹Nonempty κ›
  obtain ⟨x₁, -, hx₁min⟩ := hB.isCompact.exists_isMinOn hBne
    (ℓ i₀).continuous_of_finiteDimensional.continuousOn
  obtain ⟨x₂, -, hx₂max⟩ := hB.isCompact.exists_isMaxOn hBne
    (u j₀).continuous_of_finiteDimensional.continuousOn
  have hQcomp : IsCompact Q := (hB.isCompact.prod isCompact_Icc).of_isClosed_subset hQpoly.isClosed
    fun ⟨x, z⟩ ⟨hxB, hLz, hzU⟩ ↦ ⟨hxB, (hx₁min hxB).trans ((le_pwMax ℓ i₀ x).trans hLz),
      hzU.trans ((pwMin_le u j₀ x).trans (hx₂max hxB))⟩
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hQne, hQcomp, hQpoly⟩).2

end FiberPolytopeNormed

/-! ### Common refinement as the min-subdivision of `u j - ℓ i` -/

section MinSubdivisionSub

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pointwise identity `pwMin (u j - ℓ i) x = pwMin u x - pwMax ℓ x`. -/
theorem pwMin_sub_eq_pwMin_sub_pwMax [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ)) (x : E) :
    pwMin (fun p : ι × κ ↦ u p.2 - ℓ p.1) x = pwMin u x - pwMax ℓ x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_pwMax ℓ x
    obtain ⟨j, hj⟩ := exists_eq_pwMin u x
    calc pwMin (fun p : ι × κ ↦ u p.2 - ℓ p.1) x
        ≤ (u j - ℓ i) x := pwMin_le (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j) x
      _ = pwMin u x - pwMax ℓ x := by simp [hi, hj]
  · refine Finset.le_inf' _ _ fun ⟨i, j⟩ _ ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply]
    linarith [pwMin_le u j x, le_pwMax ℓ i x]

/-- Each min-cell of `u j - ℓ i` is the intersection of the corresponding `maxCell` of `ℓ` and
`minCell` of `u`. -/
theorem minCell_sub_eq_inter (B : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (i : ι) (j : κ) :
    minCell B (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j) = maxCell B ℓ i ∩ minCell B u j := by
  ext x
  simp only [mem_minCell_iff, mem_inter_iff, mem_maxCell_iff, FunLike.coe_sub, Pi.sub_apply,
    Prod.forall]
  refine ⟨fun ⟨hxB, h⟩ ↦ ⟨⟨hxB, fun i' ↦ by linarith [h i' j]⟩,
      ⟨hxB, fun j' ↦ by linarith [h i j']⟩⟩,
    fun ⟨⟨hxB, hℓ⟩, ⟨_, hu⟩⟩ ↦ ⟨hxB, fun i' j' ↦ by linarith [hℓ i', hu j']⟩⟩

end MinSubdivisionSub

section MinSubdivisionSubNormed

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The min-subdivision of `B` induced by `(i, j) ↦ u j - ℓ i` equals the common refinement of
`maxSubdivision B ℓ` and `minSubdivision B u`. -/
theorem minSubdivision_sub_eq_refinement [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ)) :
    minSubdivision B (fun p : ι × κ ↦ u p.2 - ℓ p.1) =
      subdivisionRefinement (maxSubdivision B ℓ) (minSubdivision B u) := by
  have h𝒮 := isPolyhedralSubdivision_maxSubdivision hB ℓ
  have h𝒯 := isPolyhedralSubdivision_minSubdivision hB u
  have hℛ := h𝒮.refinement h𝒯
  have hℳ := isPolyhedralSubdivision_minSubdivision hB (fun p : ι × κ ↦ u p.2 - ℓ p.1)
  have hcell_mem (i : ι) (j : κ)
      (hdim : affineDim (minCell B (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j)) = affineDim B)
      (hne : (minCell B (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j)).Nonempty) :
      minCell B (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j) ∈
        subdivisionRefinement (maxSubdivision B ℓ) (minSubdivision B u) := by
    rw [minCell_sub_eq_inter] at hdim hne ⊢
    have hdim_i : affineDim (maxCell B ℓ i) = affineDim B :=
      le_antisymm (affineDim_mono fun _ h ↦ h.1) (hdim ▸ affineDim_mono inter_subset_left)
    have hdim_j : affineDim (minCell B u j) = affineDim B :=
      le_antisymm (affineDim_mono fun _ h ↦ h.1) (hdim ▸ affineDim_mono inter_subset_right)
    exact mem_subdivisionRefinement_iff.mpr
      ⟨⟨maxCell B ℓ i, (mem_maxSubdivision_iff hB ℓ).mpr
          ⟨i, hdim_i, isFace_self _, hne.mono inter_subset_left⟩,
        minCell B u j, (mem_minSubdivision_iff hB u).mpr
          ⟨j, hdim_j, isFace_self _, hne.mono inter_subset_right⟩, rfl⟩, hne⟩
  ext C
  constructor
  · intro hC
    obtain ⟨⟨i, j⟩, hdim, hface, hCne⟩ := (mem_minSubdivision_iff hB _).mp hC
    exact hℛ.face_mem (hcell_mem i j hdim (hCne.mono hface.subset)) hface hCne
  · intro hC
    have hCne := hℛ.nonempty_of_mem hC
    obtain ⟨x₀, hx₀int⟩ := hCne.intrinsicInterior (hℛ.isPolytope_of_mem hC).convex
    obtain ⟨D, hDmem, hx₀D⟩ := mem_iUnion₂.mp
      (hℳ.biUnion_eq.symm ▸ hℛ.subset_of_mem hC (intrinsicInterior_subset hx₀int))
    obtain ⟨⟨i, j⟩, hdim, hDface, hDne⟩ := (mem_minSubdivision_iff hB _).mp hDmem
    set M := minCell B (fun p : ι × κ ↦ u p.2 - ℓ p.1) (i, j)
    have hMmem := hcell_mem i j hdim (hDne.mono hDface.subset)
    have hCM_eq : C ∩ M = C := (hℛ.isFace_inter_left hC hMmem).eq_of_mem_intrinsicInterior
      ⟨intrinsicInterior_subset hx₀int, hDface.subset hx₀D⟩ hx₀int
    exact (mem_minSubdivision_iff hB _).mpr
      ⟨(i, j), hdim, hCM_eq ▸ hℛ.isFace_inter_right hC hMmem, hCne⟩

end MinSubdivisionSubNormed

/-! ### Face classification of piecewise-affine fiber polytopes -/

section FaceClassificationDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A **vertical face** of `Q ⊆ E × ℝ` is a nonempty face of `Q` containing two distinct points in
the same vertical fiber `{x} × ℝ`. -/
def IsVerticalFace (Q F : Set (E × ℝ)) : Prop :=
  IsFace Q F ∧ F.Nonempty ∧ ∃ x z₁ z₂, (x, z₁) ∈ F ∧ (x, z₂) ∈ F ∧ z₁ ≠ z₂

theorem isVerticalFace_def (Q F : Set (E × ℝ)) :
    IsVerticalFace Q F =
      (IsFace Q F ∧ F.Nonempty ∧ ∃ x z₁ z₂, (x, z₁) ∈ F ∧ (x, z₂) ∈ F ∧ z₁ ≠ z₂) := rfl

end FaceClassificationDef

section FaceClassification

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineMap_combo (f : E →ᵃ[ℝ] ℝ) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have h := f.apply_lineMap x y b
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
    show (1 : ℝ) - b = a by linarith] at h
  simpa [add_comm] using h

private lemma pwMax_combo_le [Fintype ι] [Nonempty ι] (ℓ : ι → (E →ᵃ[ℝ] ℝ))
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    pwMax ℓ (a • x + b • y) ≤ a * pwMax ℓ x + b * pwMax ℓ y := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [affineMap_combo (ℓ i) hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_pwMax ℓ i x) ha)
    (mul_le_mul_of_nonneg_left (le_pwMax ℓ i y) hb)

private lemma le_pwMin_combo [Fintype κ] [Nonempty κ] (u : κ → (E →ᵃ[ℝ] ℝ))
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * pwMin u x + b * pwMin u y ≤ pwMin u (a • x + b • y) := by
  have h := pwMax_combo_le (fun j ↦ -u j) x y ha hb hab
  rw [pwMin_eq_neg_pwMax_neg, pwMin_eq_neg_pwMax_neg, pwMin_eq_neg_pwMax_neg]
  linarith

private lemma exists_mem_openSegment_of_mem_intrinsicInterior {C : Set E}
    {x₀ x : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ C) (hx : x ∈ C) :
    ∃ y ∈ C, x₀ ∈ openSegment ℝ y x := by
  have hdir : x₀ - x ∈ (affineSpan ℝ C).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx₀) hx
  have hcont : Continuous (fun ε : ℝ ↦ x₀ + ε • (x₀ - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun ε : ℝ ↦ x₀ + ε • (x₀ - x)) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨ε, hεpos, hεmem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx₀).2)).exists
  have hε_pos : 0 < ε := hεpos
  have h1e_pos : 0 < 1 + ε := by linarith
  refine ⟨x₀ + ε • (x₀ - x), hεmem ?_, (1 + ε)⁻¹, ε * (1 + ε)⁻¹,
    inv_pos.mpr h1e_pos, mul_pos hε_pos (inv_pos.mpr h1e_pos), by field_simp, ?_⟩
  · rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ ε hdir)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hx₀))
  · simp only [smul_add, smul_sub, smul_smul]
    rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
      one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]

private lemma affineDim_graph_image_affine (φ : E →ᵃ[ℝ] ℝ) (C : Set E) :
    affineDim ((fun x ↦ (x, φ x)) '' C) = affineDim C := by
  let ψ : E →ᵃ[ℝ] E × ℝ :=
    { toFun := fun x ↦ (x, φ x)
      linear := LinearMap.prod LinearMap.id φ.linear
      map_vadd' := fun p v ↦ by
        ext
        · simp [vadd_eq_add]
        · simpa [vadd_eq_add] using φ.map_vadd p v }
  have hψ_inj : Function.Injective ψ.linear := fun _ _ h ↦ congrArg Prod.fst h
  change affineDim (ψ '' C) = affineDim C
  rw [affineDim_def, affineDim_def, (ψ.map_vectorSpan (s := C)).symm]
  exact (Submodule.equivMapOfInjective ψ.linear hψ_inj (vectorSpan ℝ C)).finrank_eq.symm

private lemma face_fiberPolytope_trichotomy {B : Set E} {L U : E → ℝ}
    (hle : ∀ x ∈ B, L x ≤ U x) {F : Set (E × ℝ)}
    (hF : IsFace (fiberPolytope B L U) F) (hFne : F.Nonempty) :
    (IsFace B (Prod.fst '' F) ∧ F = fiberPolytope (Prod.fst '' F) L U) ∨
      F ⊆ {p | p.2 = L p.1} ∨ F ⊆ {p | p.2 = U p.1} := by
  obtain ⟨φ, hFφ⟩ := hF hFne
  let f : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α : ℝ := φ (0, 1)
  have hφ_eval (p : E × ℝ) : φ p = f p.1 + α * p.2 := by
    have hsplit : p = (p.1, (0 : ℝ)) + p.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  rcases lt_trichotomy α 0 with hαlt | hαeq | hαgt
  · refine Or.inr (Or.inl fun ⟨x, z⟩ hxz ↦ ?_)
    have hpair : (x, z) ∈ fiberPolytope B L U ∧ ∀ q ∈ fiberPolytope B L U, φ q ≤ φ (x, z) := by
      rwa [hFφ] at hxz
    have hle_L := hpair.2 (x, L x) ⟨hpair.1.1, le_rfl, hle x hpair.1.1⟩
    rw [hφ_eval, hφ_eval] at hle_L
    change z = L x; nlinarith [hpair.1.2.1]
  · refine Or.inl ⟨?_, ?_⟩
    · intro _; refine ⟨f, ?_⟩
      ext x; simp only [mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨p, hpF, hpeq⟩ ↦ ?_, fun ⟨hxB, hmax⟩ ↦ ?_⟩
      · rw [hFφ] at hpF; subst hpeq
        exact ⟨hpF.1.1, fun y hyB ↦ by
          simpa [hφ_eval, hαeq] using hpF.2 (y, L y) ⟨hyB, le_rfl, hle y hyB⟩⟩
      · refine ⟨(x, L x), ?_, rfl⟩; rw [hFφ]
        exact ⟨⟨hxB, le_rfl, hle x hxB⟩, fun q hq ↦ by simpa [hφ_eval, hαeq] using hmax q.1 hq.1⟩
    · ext ⟨x, z⟩; simp only [mem_fiberPolytope_iff, mem_image]
      refine ⟨fun hxz ↦ ?_, fun ⟨⟨p, hpF, hpeq⟩, hLz, hzU⟩ ↦ ?_⟩
      · have hxQ := hF.subset hxz; exact ⟨⟨(x, z), hxz, rfl⟩, hxQ.2.1, hxQ.2.2⟩
      · rw [hFφ] at hpF ⊢; subst hpeq
        exact ⟨⟨hpF.1.1, hLz, hzU⟩, fun q hq ↦ by simpa [hφ_eval, hαeq] using hpF.2 q hq⟩
  · refine Or.inr (Or.inr fun ⟨x, z⟩ hxz ↦ ?_)
    have hpair : (x, z) ∈ fiberPolytope B L U ∧ ∀ q ∈ fiberPolytope B L U, φ q ≤ φ (x, z) := by
      rwa [hFφ] at hxz
    have hle_U := hpair.2 (x, U x) ⟨hpair.1.1, hle x hpair.1.1, le_rfl⟩
    rw [hφ_eval, hφ_eval] at hle_U
    change z = U x; nlinarith [hpair.1.2.2]

/-- **Vertical face classification**: a nonempty face `F` of
`Q = fiberPolytope B (pwMax ℓ) (pwMin u)` is vertical if and only if
`F = fiberPolytope G (pwMax ℓ) (pwMin u)` for a nonempty face `G` of `B` on which
`pwMax ℓ < pwMin u` at some point (necessarily `G = Prod.fst '' F`, with
`affineDim F = affineDim G + 1`). -/
theorem isVerticalFace_iff [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) {F : Set (E × ℝ)} :
    IsVerticalFace (fiberPolytope B (pwMax ℓ) (pwMin u)) F ↔
      ∃ G, IsFace B G ∧ G.Nonempty ∧ (∃ x ∈ G, pwMax ℓ x < pwMin u x) ∧
        F = fiberPolytope G (pwMax ℓ) (pwMin u) := by
  constructor
  · rintro ⟨hF, hFne, x, z₁, z₂, hz₁, hz₂, hzne⟩
    rcases face_fiberPolytope_trichotomy hle hF hFne with ⟨hGface, hFeq⟩ | hL | hU
    · refine ⟨Prod.fst '' F, hGface, hFne.image _, ⟨x, ⟨(x, z₁), hz₁, rfl⟩, ?_⟩, hFeq⟩
      have h1 := hF.subset hz₁; have h2 := hF.subset hz₂
      exact lt_of_le_of_ne (hle x h1.1) fun heq ↦
        hzne (by linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2])
    · exact False.elim (hzne ((hL hz₁).trans (hL hz₂).symm))
    · exact False.elim (hzne ((hU hz₁).trans (hU hz₂).symm))
  · rintro ⟨G, hG, hGne, ⟨x, hxG, hxlt⟩, rfl⟩
    exact ⟨isFace_fiberPolytope_of_isFace hle hG,
      fiberPolytope_nonempty hGne fun y hy ↦ hle y (hG.subset hy),
      x, pwMax ℓ x, pwMin u x, ⟨hxG, le_rfl, hxlt.le⟩, ⟨hxG, hxlt.le, le_rfl⟩, hxlt.ne⟩

private def flipEquiv : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ) :=
  (LinearEquiv.prodCongr (LinearEquiv.refl ℝ E) (LinearEquiv.neg ℝ)).toAffineEquiv

private lemma flipEquiv_apply (p : E × ℝ) : (flipEquiv (E := E)) p = (p.1, -p.2) := rfl

private lemma flipEquiv_image_fiberPolytope [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (B : Set E) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ)) :
    (flipEquiv (E := E)) '' fiberPolytope B (pwMax ℓ) (pwMin u) =
      fiberPolytope B (pwMax fun j ↦ -u j) (pwMin fun i ↦ -ℓ i) := by
  ext ⟨x, z⟩
  simp only [mem_image, mem_fiberPolytope_iff, Prod.exists, flipEquiv_apply, Prod.mk.injEq]
  refine ⟨fun ⟨a, b, ⟨haB, hLb, hbU⟩, ⟨hax, hbz⟩⟩ ↦ ⟨hax ▸ haB, ?_, ?_⟩,
    fun ⟨hxB, hLz, hzU⟩ ↦ ⟨x, -z, ⟨hxB, ?_, ?_⟩, rfl, neg_neg z⟩⟩
  · subst hax; rw [pwMin_eq_neg_pwMax_neg] at hbU; linarith
  · subst hax; rw [pwMin_eq_neg_pwMax_neg]; simp only [neg_neg]; linarith
  · rw [pwMin_eq_neg_pwMax_neg] at hzU; simp only [neg_neg] at hzU; linarith
  · rw [pwMin_eq_neg_pwMax_neg]; linarith

variable [FiniteDimensional ℝ E]

/-- The graph of `pwMax ℓ` over a cell `C ∈ maxSubdivision B ℓ` has the same affine dimension
as `C`. -/
theorem affineDim_lowerGraph_image [Fintype ι] [Nonempty ι]
    {B : Set E} (hB : IsPolytope B) (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {C : Set E}
    (hC : C ∈ maxSubdivision B ℓ) :
    affineDim ((fun x ↦ (x, pwMax ℓ x)) '' C) = affineDim C := by
  obtain ⟨i, -, hCface, -⟩ := (mem_maxSubdivision_iff hB ℓ).mp hC
  rw [show (fun x ↦ (x, pwMax ℓ x)) '' C = (fun x ↦ (x, ℓ i x)) '' C from
    Set.image_congr fun x hx ↦ Prod.ext rfl (mem_maxCell_iff_pwMax.mp (hCface.subset hx)).2]
  exact affineDim_graph_image_affine (ℓ i) C

/-- **Lower-graph face classification**: the nonempty faces of `fiberPolytope B (pwMax ℓ) (pwMin u)`
contained in the lower graph `{p | p.2 = pwMax ℓ p.1}` are precisely the graphs of `pwMax ℓ` over
the cells of `maxSubdivision B ℓ`. -/
theorem isFace_and_subset_lowerGraph_iff [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) {F : Set (E × ℝ)} :
    (IsFace (fiberPolytope B (pwMax ℓ) (pwMin u)) F ∧ F.Nonempty ∧
        F ⊆ {p | p.2 = pwMax ℓ p.1}) ↔
      ∃ C ∈ maxSubdivision B ℓ, F = (fun x ↦ (x, pwMax ℓ x)) '' C := by
  set Q := fiberPolytope B (pwMax ℓ) (pwMin u)
  have hQ : IsPolytope Q := isPolytope_fiberPolytope_pwMax_pwMin hB hBne ℓ u hle
  constructor
  · rintro ⟨hF, hFne, hFsub⟩
    set C := Prod.fst '' F
    have hCne : C.Nonempty := hFne.image _
    have hCconv : Convex ℝ C := (hF.convex hQ.convex).linear_image (LinearMap.fst ℝ E ℝ)
    have hFeq : F = (fun x ↦ (x, pwMax ℓ x)) '' C := (graph_image_fst_image hFsub).symm
    have hCB : C ⊆ B := fun _ ⟨_, hp, hpeq⟩ ↦ hpeq ▸ (hF.subset hp).1
    obtain ⟨x₀, hx₀int⟩ := hCne.intrinsicInterior hCconv
    have h𝒮 := isPolyhedralSubdivision_maxSubdivision hB ℓ
    obtain ⟨S, hSmem, hx₀S⟩ := mem_iUnion₂.mp
      (h𝒮.biUnion_eq.symm ▸ hCB (intrinsicInterior_subset hx₀int))
    obtain ⟨i, hdim_i, hSface, -⟩ := (mem_maxSubdivision_iff hB ℓ).mp hSmem
    have hx₀_eq : pwMax ℓ x₀ = ℓ i x₀ := (mem_maxCell_iff_pwMax.mp (hSface.subset hx₀S)).2
    have hCsub_i : C ⊆ maxCell B ℓ i := fun x hxC ↦ by
      obtain ⟨y, hyC, a, b, ha, hb, hab, hmix⟩ :=
        exists_mem_openSegment_of_mem_intrinsicInterior hx₀int hxC
      have hyF : (y, pwMax ℓ y) ∈ F := hFeq ▸ ⟨y, hyC, rfl⟩
      have hxF : (x, pwMax ℓ x) ∈ F := hFeq ▸ ⟨x, hxC, rfl⟩
      have hcombF : (x₀, a * pwMax ℓ y + b * pwMax ℓ x) ∈ F := by
        simpa [hmix, smul_eq_mul] using (hF.convex hQ.convex) hyF hxF ha.le hb.le hab
      have hL_mix : pwMax ℓ x₀ = a * pwMax ℓ y + b * pwMax ℓ x := (hFsub hcombF).symm
      have hℓ_mix : ℓ i x₀ = a * ℓ i y + b * ℓ i x := hmix ▸ affineMap_combo (ℓ i) hab
      exact mem_maxCell_iff_pwMax.mpr ⟨hCB hxC,
        le_antisymm (by nlinarith [le_pwMax ℓ i y, le_pwMax ℓ i x]) (le_pwMax ℓ i x)⟩
    have hCface : IsFace (maxCell B ℓ i) C := by
      refine ((isPolytope_maxCell hB ℓ i).isFace_iff_isExtreme hCconv).mpr ⟨hCsub_i, ?_⟩
      rintro x₁ hx₁ x₂ hx₂ x hxC ⟨a, b, ha, hb, hab, hmix⟩
      have h1eq := (mem_maxCell_iff_pwMax.mp hx₁).2
      have h2eq := (mem_maxCell_iff_pwMax.mp hx₂).2
      have h1Q : (x₁, ℓ i x₁) ∈ Q := ⟨hx₁.1, h1eq.le, h1eq ▸ hle x₁ hx₁.1⟩
      have h2Q : (x₂, ℓ i x₂) ∈ Q := ⟨hx₂.1, h2eq.le, h2eq ▸ hle x₂ hx₂.1⟩
      have hxF : (x, ℓ i x) ∈ F := by
        rw [← (mem_maxCell_iff_pwMax.mp (hCsub_i hxC)).2]; exact hFeq ▸ ⟨x, hxC, rfl⟩
      have hℓ_mix : ℓ i x = a * ℓ i x₁ + b * ℓ i x₂ := hmix ▸ affineMap_combo (ℓ i) hab
      have hmem := hF.isExtreme.left_mem_of_mem_openSegment h1Q h2Q hxF
        ⟨a, b, ha, hb, hab, Prod.ext hmix (by simp [smul_eq_mul, hℓ_mix])⟩
      exact ⟨(x₁, ℓ i x₁), hmem, rfl⟩
    exact ⟨C, (mem_maxSubdivision_iff hB ℓ).mpr ⟨i, hdim_i, hCface, hCne⟩, hFeq⟩
  · rintro ⟨C, hCmem, rfl⟩
    obtain ⟨i, -, hCface, hCne⟩ := (mem_maxSubdivision_iff hB ℓ).mp hCmem
    let ψ : E →ᵃ[ℝ] E × ℝ :=
      { toFun := fun x ↦ (x, ℓ i x)
        linear := LinearMap.prod LinearMap.id (ℓ i).linear
        map_vadd' := fun p v ↦ by
          ext
          · simp [vadd_eq_add]
          · simpa [vadd_eq_add] using (ℓ i).map_vadd p v }
    have hFconv : Convex ℝ ((fun x ↦ (x, pwMax ℓ x)) '' C) := by
      rw [show (fun x ↦ (x, pwMax ℓ x)) '' C = ψ '' C from
        Set.image_congr fun x hx ↦ Prod.ext rfl (mem_maxCell_iff_pwMax.mp (hCface.subset hx)).2]
      exact (hCface.convex (isPolytope_maxCell hB ℓ i).convex).affine_image ψ
    refine ⟨(hQ.isFace_iff_isExtreme hFconv).mpr ⟨?_, ?_⟩, hCne.image _,
      fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ rfl⟩
    · rintro _ ⟨x, hxC, rfl⟩
      exact ⟨(hCface.subset hxC).1, le_rfl, hle x (hCface.subset hxC).1⟩
    · rintro ⟨x₁, z₁⟩ h1Q ⟨x₂, z₂⟩ h2Q _ ⟨x, hxC, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
      have hmix_x : a • x₁ + b • x₂ = x := congrArg Prod.fst hmix
      have hmix_z : a * z₁ + b * z₂ = pwMax ℓ x := by
        simpa [smul_eq_mul] using congrArg Prod.snd hmix
      have hx_eq : pwMax ℓ x = ℓ i x := (mem_maxCell_iff_pwMax.mp (hCface.subset hxC)).2
      have hℓ_mix : ℓ i x = a * ℓ i x₁ + b * ℓ i x₂ := hmix_x ▸ affineMap_combo (ℓ i) hab
      have h1L : ℓ i x₁ ≤ pwMax ℓ x₁ := le_pwMax ℓ i x₁
      have h2L : ℓ i x₂ ≤ pwMax ℓ x₂ := le_pwMax ℓ i x₂
      have h1eq : pwMax ℓ x₁ = ℓ i x₁ ∧ z₁ = pwMax ℓ x₁ :=
        ⟨by nlinarith [h1Q.2.1, h2Q.2.1], by nlinarith [h1Q.2.1, h2Q.2.1]⟩
      have h2eq : pwMax ℓ x₂ = ℓ i x₂ := by nlinarith [h1Q.2.1, h2Q.2.1]
      have hx₁C := hCface.isExtreme.left_mem_of_mem_openSegment
        (mem_maxCell_iff_pwMax.mpr ⟨h1Q.1, h1eq.1⟩) (mem_maxCell_iff_pwMax.mpr ⟨h2Q.1, h2eq⟩)
        hxC ⟨a, b, ha, hb, hab, hmix_x⟩
      exact ⟨x₁, hx₁C, Prod.ext rfl h1eq.2.symm⟩

/-- The graph of `pwMin u` over a cell `C ∈ minSubdivision B u` has the same affine dimension
as `C`. -/
theorem affineDim_upperGraph_image [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (u : κ → (E →ᵃ[ℝ] ℝ)) {C : Set E}
    (hC : C ∈ minSubdivision B u) :
    affineDim ((fun x ↦ (x, pwMin u x)) '' C) = affineDim C := by
  rw [← affineDim_image_affineEquiv (flipEquiv (E := E)), ← Set.image_comp]
  have hcomp :
      (flipEquiv (E := E)) ∘ (fun x ↦ (x, pwMin u x)) = fun x ↦ (x, pwMax (fun j ↦ -u j) x) :=
    funext fun x ↦ by simp [flipEquiv_apply, pwMin_eq_neg_pwMax_neg]
  rw [hcomp]
  exact affineDim_lowerGraph_image hB (fun j ↦ -u j) hC

/-- **Upper-graph face classification**: dual to `isFace_and_subset_lowerGraph_iff`, the nonempty
faces of `fiberPolytope B (pwMax ℓ) (pwMin u)` contained in `{p | p.2 = pwMin u p.1}` are precisely
the graphs of `pwMin u` over the cells of `minSubdivision B u`. -/
theorem isFace_and_subset_upperGraph_iff [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) {F : Set (E × ℝ)} :
    (IsFace (fiberPolytope B (pwMax ℓ) (pwMin u)) F ∧ F.Nonempty ∧
        F ⊆ {p | p.2 = pwMin u p.1}) ↔
      ∃ C ∈ minSubdivision B u, F = (fun x ↦ (x, pwMin u x)) '' C := by
  have hle' : ∀ x ∈ B, pwMax (fun j ↦ -u j) x ≤ pwMin (fun i ↦ -ℓ i) x := fun x hx ↦ by
    have := hle x hx
    rw [pwMin_eq_neg_pwMax_neg] at this ⊢; simp only [neg_neg]; linarith
  have hface_iff : IsFace (fiberPolytope B (pwMax ℓ) (pwMin u)) F ↔
      IsFace (fiberPolytope B (pwMax fun j ↦ -u j) (pwMin fun i ↦ -ℓ i))
        ((flipEquiv (E := E)) '' F) := by
    rw [← flipEquiv_image_fiberPolytope, isFace_image_affineEquiv_iff]
  have hsub_iff : F ⊆ {p | p.2 = pwMin u p.1} ↔
      (flipEquiv (E := E)) '' F ⊆ {p | p.2 = pwMax (fun j ↦ -u j) p.1} := by
    constructor
    · rintro h _ ⟨⟨x, z⟩, hxz, rfl⟩
      change -z = pwMax (fun j ↦ -u j) x
      have := h hxz; change z = pwMin u x at this; rw [pwMin_eq_neg_pwMax_neg] at this; linarith
    · intro h ⟨x, z⟩ hxz
      have := h ⟨(x, z), hxz, rfl⟩; change -z = pwMax (fun j ↦ -u j) x at this
      change z = pwMin u x; rw [pwMin_eq_neg_pwMax_neg]; linarith
  rw [hface_iff, ← Set.image_nonempty (f := flipEquiv (E := E)), hsub_iff,
    isFace_and_subset_lowerGraph_iff hB hBne (fun j ↦ -u j) (fun i ↦ -ℓ i) hle',
    minSubdivision_def]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (fun s ↦ (flipEquiv (E := E)).symm '' s) h
    rw [← Set.image_comp, ← Set.image_comp,
      show ((flipEquiv (E := E)).symm ∘ flipEquiv (E := E) : E × ℝ → E × ℝ) = id from
        funext (flipEquiv (E := E)).symm_apply_apply, Set.image_id] at h2
    have hsymm : ∀ p : E × ℝ, (flipEquiv (E := E)).symm p = (p.1, -p.2) := fun _ ↦ rfl
    rw [h2]; congr 1; funext x; simp [hsymm, pwMin_eq_neg_pwMax_neg]
  · rw [h, ← Set.image_comp]; congr 1; funext x; simp [flipEquiv_apply, pwMin_eq_neg_pwMax_neg]

/-- **Overlap face classification**: the nonempty faces of `fiberPolytope B (pwMax ℓ) (pwMin u)`
contained in both the lower and upper graphs are precisely the graphs over nonempty faces `G` of
`B` on which `pwMax ℓ = pwMin u`. -/
theorem isFace_and_subset_bothGraphs_iff [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) {F : Set (E × ℝ)} :
    (IsFace (fiberPolytope B (pwMax ℓ) (pwMin u)) F ∧ F.Nonempty ∧
        F ⊆ {p | p.2 = pwMax ℓ p.1} ∧ F ⊆ {p | p.2 = pwMin u p.1}) ↔
      ∃ G, IsFace B G ∧ G.Nonempty ∧ (∀ x ∈ G, pwMax ℓ x = pwMin u x) ∧
        F = (fun x ↦ (x, pwMax ℓ x)) '' G := by
  set Q := fiberPolytope B (pwMax ℓ) (pwMin u)
  have hQ : IsPolytope Q := isPolytope_fiberPolytope_pwMax_pwMin hB hBne ℓ u hle
  constructor
  · rintro ⟨hF, hFne, hFL, hFU⟩
    set G := Prod.fst '' F
    have hGconv : Convex ℝ G := (hF.convex hQ.convex).linear_image (LinearMap.fst ℝ E ℝ)
    have hGB : G ⊆ B := fun _ ⟨_, hp, hpeq⟩ ↦ hpeq ▸ (hF.subset hp).1
    have hGeq : ∀ x ∈ G, pwMax ℓ x = pwMin u x := fun _ ⟨_, hp, hpeq⟩ ↦
      hpeq ▸ (hFL hp).symm.trans (hFU hp)
    have hFeq : F = (fun x ↦ (x, pwMax ℓ x)) '' G := (graph_image_fst_image hFL).symm
    have hGface : IsFace B G := by
      refine (hB.isFace_iff_isExtreme hGconv).mpr ⟨hGB, ?_⟩
      rintro x₁ hx₁ x₂ hx₂ x hxG ⟨a, b, ha, hb, hab, hmix⟩
      have hL_le : pwMax ℓ x ≤ a * pwMax ℓ x₁ + b * pwMax ℓ x₂ :=
        hmix ▸ pwMax_combo_le ℓ x₁ x₂ ha.le hb.le hab
      have hU_ge : a * pwMin u x₁ + b * pwMin u x₂ ≤ pwMin u x :=
        hmix ▸ le_pwMin_combo u x₁ x₂ ha.le hb.le hab
      have hL1 := hle x₁ hx₁; have hL2 := hle x₂ hx₂; have hLUx := hGeq x hxG
      have hmix_z : a * pwMax ℓ x₁ + b * pwMax ℓ x₂ = pwMax ℓ x := by nlinarith
      have h1Q : (x₁, pwMax ℓ x₁) ∈ Q := ⟨hx₁, le_rfl, hL1⟩
      have h2Q : (x₂, pwMax ℓ x₂) ∈ Q := ⟨hx₂, le_rfl, hL2⟩
      have hxF : (x, pwMax ℓ x) ∈ F := hFeq ▸ ⟨x, hxG, rfl⟩
      have hmem := hF.isExtreme.left_mem_of_mem_openSegment h1Q h2Q hxF
        ⟨a, b, ha, hb, hab, Prod.ext hmix (by simp [smul_eq_mul, hmix_z])⟩
      exact ⟨(x₁, pwMax ℓ x₁), hmem, rfl⟩
    exact ⟨G, hGface, hFne.image _, hGeq, hFeq⟩
  · rintro ⟨G, hG, hGne, hGeq, rfl⟩
    have hfib : (fun x ↦ (x, pwMax ℓ x)) '' G = fiberPolytope G (pwMax ℓ) (pwMin u) := by
      ext ⟨x, z⟩; simp only [mem_image, mem_fiberPolytope_iff]
      exact ⟨fun ⟨y, hyG, hEq⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨hyG, le_rfl, (hGeq y hyG).le⟩,
        fun ⟨hxG, hLz, hzU⟩ ↦ ⟨x, hxG, Prod.ext rfl (by linarith [hGeq x hxG])⟩⟩
    exact ⟨hfib ▸ isFace_fiberPolytope_of_isFace hle hG, hGne.image _,
      fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ rfl, fun _ ⟨x, hxG, hEq⟩ ↦ hEq ▸ hGeq x hxG⟩

end FaceClassification

/-! ### Face polynomial of a fiber polytope and Fourier's fiber-switch identity -/

section FiberSwitchIdentity

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **General fiber-polytope face-polynomial formula**: decomposing the nonempty faces of
`Q = fiberPolytope B (pwMax ℓ) (pwMin u)` into vertical, lower-graph, upper-graph, and overlap
faces expresses `facePoly Q` via `maxSubdivision B ℓ`, `minSubdivision B u`, and two sums over
faces of `B`. -/
theorem facePoly_fiberPolytope_pwMax_pwMin [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x)
    [DecidablePred fun G : Set E ↦ ∃ x ∈ G, pwMax ℓ x < pwMin u x]
    [DecidablePred fun G : Set E ↦ ∀ x ∈ G, pwMax ℓ x = pwMin u x] :
    facePoly (fiberPolytope B (pwMax ℓ) (pwMin u)) =
      (∑ G ∈ hB.nonemptyFacesFinset.filter (fun G ↦ ∃ x ∈ G, pwMax ℓ x < pwMin u x),
          (Polynomial.X : ℤ[X]) ^ (affineDim G + 1)) +
        subdivisionFacePoly (maxSubdivision B ℓ) +
        subdivisionFacePoly (minSubdivision B u) -
      (∑ G ∈ hB.nonemptyFacesFinset.filter (fun G ↦ ∀ x ∈ G, pwMax ℓ x = pwMin u x),
          (Polynomial.X : ℤ[X]) ^ affineDim G) := by
  classical
  set Q := fiberPolytope B (pwMax ℓ) (pwMin u)
  have hQ : IsPolytope Q := isPolytope_fiberPolytope_pwMax_pwMin hB hBne ℓ u hle
  let V := hQ.nonemptyFacesFinset.filter fun F ↦ IsVerticalFace Q F
  let Lo := hQ.nonemptyFacesFinset.filter fun F ↦ F ⊆ {p | p.2 = pwMax ℓ p.1}
  let Hi := hQ.nonemptyFacesFinset.filter fun F ↦ F ⊆ {p | p.2 = pwMin u p.1}
  have hdisj : Disjoint V (Lo ∪ Hi) := Finset.disjoint_left.mpr fun F hFV hFLH ↦ by
    obtain ⟨-, -, x, z₁, z₂, h1, h2, hne⟩ := (Finset.mem_filter.mp hFV).2
    rcases Finset.mem_union.mp hFLH with hFL | hFH
    · exact hne (((Finset.mem_filter.mp hFL).2 h1).trans ((Finset.mem_filter.mp hFL).2 h2).symm)
    · exact hne (((Finset.mem_filter.mp hFH).2 h1).trans ((Finset.mem_filter.mp hFH).2 h2).symm)
  have hunion : hQ.nonemptyFacesFinset = V ∪ (Lo ∪ Hi) := by
    ext F; simp only [V, Lo, Hi, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hFmem ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    obtain ⟨hF, hFne⟩ := hQ.mem_nonemptyFacesFinset_iff.mp hFmem
    rcases face_fiberPolytope_trichotomy hle hF hFne with ⟨hGface, hFeq⟩ | hL | hU
    · by_cases hlt : ∃ x ∈ Prod.fst '' F, pwMax ℓ x < pwMin u x
      · exact Or.inl ⟨hFmem, (isVerticalFace_iff ℓ u hle).mpr
          ⟨Prod.fst '' F, hGface, hFne.image _, hlt, hFeq⟩⟩
      · push Not at hlt
        refine Or.inr (Or.inl ⟨hFmem, fun ⟨x, z⟩ hxz ↦ ?_⟩)
        have hsub := hF.subset hxz
        exact le_antisymm (hsub.2.2.trans (hlt x ⟨(x, z), hxz, rfl⟩)) hsub.2.1
    · exact Or.inr (Or.inl ⟨hFmem, hL⟩)
    · exact Or.inr (Or.inr ⟨hFmem, hU⟩)
  have hsum_split : facePoly Q =
      (∑ F ∈ V, (Polynomial.X : ℤ[X]) ^ affineDim F) +
      (∑ F ∈ Lo, (Polynomial.X : ℤ[X]) ^ affineDim F) +
      (∑ F ∈ Hi, (Polynomial.X : ℤ[X]) ^ affineDim F) -
      (∑ F ∈ Lo ∩ Hi, (Polynomial.X : ℤ[X]) ^ affineDim F) := by
    rw [facePoly_eq_sum_nonemptyFaces hQ, hunion, Finset.sum_union hdisj]
    have hie := eq_sub_of_add_eq (Finset.sum_union_inter (s₁ := Lo) (s₂ := Hi)
      (f := fun F ↦ (Polynomial.X : ℤ[X]) ^ affineDim F))
    rw [hie]; ring
  have hV : ∑ F ∈ V, (Polynomial.X : ℤ[X]) ^ affineDim F =
      ∑ G ∈ hB.nonemptyFacesFinset.filter (fun G ↦ ∃ x ∈ G, pwMax ℓ x < pwMin u x),
        (Polynomial.X : ℤ[X]) ^ (affineDim G + 1) := by
    refine (Finset.sum_nbij' (fun G ↦ fiberPolytope G (pwMax ℓ) (pwMin u))
      (fun F ↦ Prod.fst '' F) ?_ ?_ ?_ ?_ ?_).symm
    · intro G hG
      obtain ⟨hGmem, hGlt⟩ := Finset.mem_filter.mp hG
      obtain ⟨hGface, hGne⟩ := hB.mem_nonemptyFacesFinset_iff.mp hGmem
      have hVface := (isVerticalFace_iff ℓ u hle).mpr ⟨G, hGface, hGne, hGlt, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hVface.1, hVface.2.1⟩, hVface⟩
    · intro F hF
      obtain ⟨G, hGface, hGne, hGlt, hFeq⟩ :=
        (isVerticalFace_iff ℓ u hle).mp (Finset.mem_filter.mp hF).2
      have hfst : Prod.fst '' F = G :=
        hFeq ▸ fst_image_fiberPolytope fun x hx ↦ hle x (hGface.subset hx)
      rw [hfst]
      exact Finset.mem_filter.mpr ⟨hB.mem_nonemptyFacesFinset_iff.mpr ⟨hGface, hGne⟩, hGlt⟩
    · intro G hG
      exact fst_image_fiberPolytope fun x hx ↦
        hle x ((hB.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hG).1).1.subset hx)
    · intro F hF
      obtain ⟨G, hGface, -, -, hFeq⟩ := (isVerticalFace_iff ℓ u hle).mp (Finset.mem_filter.mp hF).2
      have hfst : Prod.fst '' F = G :=
        hFeq ▸ fst_image_fiberPolytope fun x hx ↦ hle x (hGface.subset hx)
      rw [hfst, hFeq]
    · intro G hG
      obtain ⟨hGmem, hGlt⟩ := Finset.mem_filter.mp hG
      rw [affineDim_fiberPolytope_of_exists_lt
        (fun x hx ↦ hle x ((hB.mem_nonemptyFacesFinset_iff.mp hGmem).1.subset hx)) hGlt]
  have hLo : ∑ F ∈ Lo, (Polynomial.X : ℤ[X]) ^ affineDim F =
      subdivisionFacePoly (maxSubdivision B ℓ) := by
    rw [subdivisionFacePoly_def]
    refine (Finset.sum_nbij' (fun C ↦ (fun x ↦ (x, pwMax ℓ x)) '' C) (fun F ↦ Prod.fst '' F)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro C hC
      obtain ⟨hF, hFne, hFsub⟩ :=
        (isFace_and_subset_lowerGraph_iff hB hBne ℓ u hle).mpr ⟨C, hC, rfl⟩
      exact Finset.mem_filter.mpr ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, hFsub⟩
    · intro F hF
      obtain ⟨hFmem, hFsub⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFface, hFne⟩ := hQ.mem_nonemptyFacesFinset_iff.mp hFmem
      obtain ⟨C, hCmem, hFeq⟩ := (isFace_and_subset_lowerGraph_iff hB hBne ℓ u hle).mp
        ⟨hFface, hFne, hFsub⟩
      have hfst : Prod.fst '' F = C := by rw [hFeq, ← Set.image_comp]; simp
      rwa [hfst]
    · intro C _; rw [← Set.image_comp]; simp
    · intro F hF; exact graph_image_fst_image (Finset.mem_filter.mp hF).2
    · intro C hC; rw [affineDim_lowerGraph_image hB ℓ hC]
  have hHi : ∑ F ∈ Hi, (Polynomial.X : ℤ[X]) ^ affineDim F =
      subdivisionFacePoly (minSubdivision B u) := by
    rw [subdivisionFacePoly_def]
    refine (Finset.sum_nbij' (fun C ↦ (fun x ↦ (x, pwMin u x)) '' C) (fun F ↦ Prod.fst '' F)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro C hC
      obtain ⟨hF, hFne, hFsub⟩ :=
        (isFace_and_subset_upperGraph_iff hB hBne ℓ u hle).mpr ⟨C, hC, rfl⟩
      exact Finset.mem_filter.mpr ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, hFsub⟩
    · intro F hF
      obtain ⟨hFmem, hFsub⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFface, hFne⟩ := hQ.mem_nonemptyFacesFinset_iff.mp hFmem
      obtain ⟨C, hCmem, hFeq⟩ := (isFace_and_subset_upperGraph_iff hB hBne ℓ u hle).mp
        ⟨hFface, hFne, hFsub⟩
      have hfst : Prod.fst '' F = C := by rw [hFeq, ← Set.image_comp]; simp
      rwa [hfst]
    · intro C _; rw [← Set.image_comp]; simp
    · intro F hF; exact graph_image_fst_image (Finset.mem_filter.mp hF).2
    · intro C hC; rw [affineDim_upperGraph_image hB u hC]
  have hOv : ∑ F ∈ Lo ∩ Hi, (Polynomial.X : ℤ[X]) ^ affineDim F =
      ∑ G ∈ hB.nonemptyFacesFinset.filter (fun G ↦ ∀ x ∈ G, pwMax ℓ x = pwMin u x),
        (Polynomial.X : ℤ[X]) ^ affineDim G := by
    refine (Finset.sum_nbij' (fun G ↦ (fun x ↦ (x, pwMax ℓ x)) '' G) (fun F ↦ Prod.fst '' F)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro G hG
      obtain ⟨hGmem, hGeq⟩ := Finset.mem_filter.mp hG
      obtain ⟨hGface, hGne⟩ := hB.mem_nonemptyFacesFinset_iff.mp hGmem
      obtain ⟨hF, hFne, hFL, hFU⟩ := (isFace_and_subset_bothGraphs_iff hB hBne ℓ u hle).mpr
        ⟨G, hGface, hGne, hGeq, rfl⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, hFL⟩,
         Finset.mem_filter.mpr ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, hFU⟩⟩
    · intro F hF
      obtain ⟨hFL, hFH⟩ := Finset.mem_inter.mp hF
      obtain ⟨hFmem, hFLsub⟩ := Finset.mem_filter.mp hFL
      obtain ⟨hFface, hFne⟩ := hQ.mem_nonemptyFacesFinset_iff.mp hFmem
      obtain ⟨G, hGface, hGne, hGeq, hFeq⟩ := (isFace_and_subset_bothGraphs_iff hB hBne ℓ u hle).mp
        ⟨hFface, hFne, hFLsub, (Finset.mem_filter.mp hFH).2⟩
      have hfst : Prod.fst '' F = G := by rw [hFeq, ← Set.image_comp]; simp
      rw [hfst]
      exact Finset.mem_filter.mpr ⟨hB.mem_nonemptyFacesFinset_iff.mpr ⟨hGface, hGne⟩, hGeq⟩
    · intro G _; rw [← Set.image_comp]; simp
    · intro F hF; exact graph_image_fst_image (Finset.mem_filter.mp (Finset.mem_inter.mp hF).1).2
    · intro G hG
      obtain ⟨hGmem, hGeq⟩ := Finset.mem_filter.mp hG
      obtain ⟨hGface, hGne⟩ := hB.mem_nonemptyFacesFinset_iff.mp hGmem
      obtain ⟨hF, hFne, hFL, -⟩ := (isFace_and_subset_bothGraphs_iff hB hBne ℓ u hle).mpr
        ⟨G, hGface, hGne, hGeq, rfl⟩
      obtain ⟨C, hCmem, hFeq⟩ := (isFace_and_subset_lowerGraph_iff hB hBne ℓ u hle).mp
        ⟨hF, hFne, hFL⟩
      have hGC : G = C := by
        simpa [← Set.image_comp] using congrArg (fun s : Set (E × ℝ) ↦ Prod.fst '' s) hFeq
      rw [hGC, affineDim_lowerGraph_image hB ℓ hCmem]
  rw [hsum_split, hV, hLo, hHi, hOv]

/-- **Piecewise-affine fiber-switch face-polynomial identity**: switching the fiber polytope
`L(x) ≤ z ≤ U(x)` to `0 ≤ z ≤ U(x) - L(x)` changes the face polynomial by
`F_B + F_{𝒮 ∨ 𝒯} - F_𝒮 - F_𝒯`. -/
theorem facePoly_fiberSwitch [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : IsPolytope B) (hBne : B.Nonempty)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) (u : κ → (E →ᵃ[ℝ] ℝ))
    (hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x) :
    facePoly (fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x)) -
      facePoly (fiberPolytope B (pwMax ℓ) (pwMin u)) =
    facePoly B +
      subdivisionFacePoly (subdivisionRefinement (maxSubdivision B ℓ) (minSubdivision B u)) -
      subdivisionFacePoly (maxSubdivision B ℓ) -
      subdivisionFacePoly (minSubdivision B u) := by
  classical
  let ℓ₀ : Unit → (E →ᵃ[ℝ] ℝ) := fun _ ↦ 0
  let u₀ : ι × κ → (E →ᵃ[ℝ] ℝ) := fun p ↦ u p.2 - ℓ p.1
  have hℓ₀ : pwMax ℓ₀ = fun _ ↦ (0 : ℝ) := funext fun x ↦ by rw [pwMax_def]; simp [ℓ₀]
  have hu₀ : pwMin u₀ = fun x ↦ pwMin u x - pwMax ℓ x :=
    funext fun x ↦ pwMin_sub_eq_pwMin_sub_pwMax ℓ u x
  have hle₀ : ∀ x ∈ B, pwMax ℓ₀ x ≤ pwMin u₀ x := fun x hx ↦ by
    rw [hℓ₀, hu₀]; linarith [hle x hx]
  have h1 := facePoly_fiberPolytope_pwMax_pwMin hB hBne ℓ u hle
  have h2 := facePoly_fiberPolytope_pwMax_pwMin hB hBne ℓ₀ u₀ hle₀
  rw [hℓ₀, hu₀] at h2
  have hmax₀ : maxSubdivision B ℓ₀ = hB.nonemptyFacesFinset :=
    maxSubdivision_eq_nonemptyFacesFinset_of_isAffineOn hB ℓ₀ ⟨0, fun _ _ ↦ by rw [hℓ₀]; rfl⟩
  have hfiltV :
      hB.nonemptyFacesFinset.filter (fun G ↦ ∃ x ∈ G, (0 : ℝ) < pwMin u x - pwMax ℓ x) =
      hB.nonemptyFacesFinset.filter (fun G ↦ ∃ x ∈ G, pwMax ℓ x < pwMin u x) := by
    ext G; simp [sub_pos]
  have hfiltO :
      hB.nonemptyFacesFinset.filter (fun G ↦ ∀ x ∈ G, (0 : ℝ) = pwMin u x - pwMax ℓ x) =
      hB.nonemptyFacesFinset.filter (fun G ↦ ∀ x ∈ G, pwMax ℓ x = pwMin u x) := by
    ext G; simp [eq_comm, sub_eq_zero]
  rw [hmax₀, subdivisionFacePoly_nonemptyFacesFinset hB,
    minSubdivision_sub_eq_refinement hB ℓ u, hfiltV, hfiltO] at h2
  rw [h1, h2]; ring

end FiberSwitchIdentity

/-! ### Non-vacuity witnesses on `ℝ × ℝ` -/

section Witnesses

private lemma isPolytope_unitIcc : IsPolytope (Icc (0 : ℝ) 1) :=
  ⟨{0, 1}, by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one]⟩

private lemma pwMax_const_id (x : ℝ) : pwMax (fun _ : Bool ↦ AffineMap.id ℝ ℝ) x = x :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Bool ↦ (AffineMap.id ℝ ℝ) x) (Finset.mem_univ true))

private lemma pwMin_const_one (x : ℝ) : pwMin (fun _ : Bool ↦ AffineMap.const ℝ ℝ 1) x = 1 :=
  le_antisymm (Finset.inf'_le (fun _ : Bool ↦ (AffineMap.const ℝ ℝ 1) x) (Finset.mem_univ true))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Concrete triangle witness on `B = [0, 1] ⊆ ℝ` with `L(x) = x`, `U(x) = 1`:
both fiber polytopes have face polynomial `3 + 3X + X²` and difference `0`. -/
theorem facePoly_fiberSwitch_unitTriangle_real :
    let B : Set ℝ := Icc (0 : ℝ) 1
    let ℓ : Bool → (ℝ →ᵃ[ℝ] ℝ) := fun _ ↦ AffineMap.id ℝ ℝ
    let u : Bool → (ℝ →ᵃ[ℝ] ℝ) := fun _ ↦ AffineMap.const ℝ ℝ 1
    facePoly (fiberPolytope B (pwMax ℓ) (pwMin u)) = 3 + 3 * Polynomial.X + Polynomial.X ^ 2 ∧
    facePoly (fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x)) =
      3 + 3 * Polynomial.X + Polynomial.X ^ 2 ∧
    facePoly (fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x)) -
      facePoly (fiberPolytope B (pwMax ℓ) (pwMin u)) = 0 := by
  intro B ℓ u
  have hBne : B.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x := fun x hx ↦ by
    rw [pwMax_const_id, pwMin_const_one]; exact hx.2
  have hdiff : facePoly (fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x)) -
      facePoly (fiberPolytope B (pwMax ℓ) (pwMin u)) = 0 := by
    rw [facePoly_fiberSwitch isPolytope_unitIcc hBne ℓ u hle,
      maxSubdivision_eq_nonemptyFacesFinset_of_isAffineOn isPolytope_unitIcc ℓ
        ⟨AffineMap.id ℝ ℝ, fun x _ ↦ pwMax_const_id x⟩,
      minSubdivision_eq_nonemptyFacesFinset_of_isAffineOn isPolytope_unitIcc u
        ⟨AffineMap.const ℝ ℝ 1, fun x _ ↦ pwMin_const_one x⟩,
      subdivisionRefinement_nonemptyFacesFinset_left isPolytope_unitIcc
        (isPolyhedralSubdivision_nonemptyFacesFinset isPolytope_unitIcc),
      subdivisionFacePoly_nonemptyFacesFinset isPolytope_unitIcc]
    ring
  let le : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let e : (ℝ × ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) := le.toAffineEquiv
  have himg : e '' fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x) =
      pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1] := by
    ext v
    rw [mem_pyramid_iff (convex_pyramid _ _) ⟨0, subset_pyramid _ _ (mem_singleton _)⟩]
    constructor
    · rintro ⟨⟨x, z⟩, ⟨⟨hx0, hx1⟩, hz0, hzu⟩, rfl⟩
      dsimp only at hx0 hx1 hz0 hzu
      rw [pwMin_const_one, pwMax_const_id] at hzu
      by_cases hz1 : z = 1
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, subset_pyramid _ _ (mem_singleton _), ?_⟩
        ext i; fin_cases i <;> simp [e, le, hz1]; linarith
      · have h1z : 0 < 1 - z := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hz1)).symm
        refine ⟨z, ⟨hz0, by linarith⟩, ![x / (1 - z), 0],
          (mem_pyramid_iff (convex_singleton 0) (singleton_nonempty 0)).mpr
            ⟨x / (1 - z), ⟨div_nonneg hx0 h1z.le, (div_le_one h1z).mpr (by linarith)⟩, 0,
              mem_singleton _, by ext i; fin_cases i <;> simp⟩, ?_⟩
        ext i; fin_cases i
        · simp [e, le, mul_div_cancel₀ _ h1z.ne']
        · simp [e, le]
    · rintro ⟨t, ht, q, hq, rfl⟩
      obtain ⟨s, hs, r, hr, rfl⟩ :=
        (mem_pyramid_iff (convex_singleton 0) (singleton_nonempty 0)).mp hq
      rw [mem_singleton_iff] at hr; subst hr
      refine ⟨((1 - t) * s, t),
        ⟨⟨mul_nonneg (sub_nonneg.mpr ht.2) hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩,
          ht.1, by
            dsimp only; rw [pwMin_const_one, pwMax_const_id]; nlinarith [ht.1, ht.2, hs.1, hs.2]⟩,
        ?_⟩
      ext i; fin_cases i <;> simp [e, le]
  have hQ2 : facePoly (fiberPolytope B (fun _ ↦ 0) (fun x ↦ pwMin u x - pwMax ℓ x)) =
      3 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [← facePoly_image_affineEquiv e, himg, facePoly_unitTriangle_fin_two]
  refine ⟨?_, hQ2, hdiff⟩
  rw [hQ2] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- Positive and negative witnesses for `IsVerticalFace` on the unit triangle in `ℝ × ℝ`:
the full triangle is a vertical face, while the vertex `{(0, 0)}` is a non-vertical face. -/
theorem exists_isVerticalFace_and_not_isVerticalFace_real :
    ∃ (Q F₁ F₂ : Set (ℝ × ℝ)),
      IsPolytope Q ∧ IsVerticalFace Q F₁ ∧ IsFace Q F₂ ∧ F₂.Nonempty ∧ ¬ IsVerticalFace Q F₂ := by
  let B : Set ℝ := Icc (0 : ℝ) 1
  let ℓ : Bool → (ℝ →ᵃ[ℝ] ℝ) := fun _ ↦ AffineMap.id ℝ ℝ
  let u : Bool → (ℝ →ᵃ[ℝ] ℝ) := fun _ ↦ AffineMap.const ℝ ℝ 1
  have hBne : B.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hle : ∀ x ∈ B, pwMax ℓ x ≤ pwMin u x := fun x hx ↦ by
    rw [pwMax_const_id, pwMin_const_one]; exact hx.2
  let Q := fiberPolytope B (pwMax ℓ) (pwMin u)
  have hQ : IsPolytope Q := isPolytope_fiberPolytope_pwMax_pwMin isPolytope_unitIcc hBne ℓ u hle
  have hV : IsVerticalFace Q Q := (isVerticalFace_iff ℓ u hle).mpr
    ⟨B, isFace_self B, hBne, ⟨0, left_mem_Icc.mpr zero_le_one,
      by rw [pwMax_const_id, pwMin_const_one]; norm_num⟩, rfl⟩
  have h0face : IsFace Q ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
    intro _; refine ⟨-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
    ext ⟨x, z⟩
    simp only [mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq, sub_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    refine ⟨fun ⟨hx, hz⟩ ↦ ⟨by simp [Q, B, ℓ, u, hx, hz, pwMax_const_id, pwMin_const_one],
        fun ⟨y, w⟩ ⟨hyB, hLw, _⟩ ↦ by rw [pwMax_const_id] at hLw; linarith [hyB.1]⟩,
      fun ⟨⟨hxB, hLx, _⟩, hmax⟩ ↦ ?_⟩
    have h0 := hmax (0, 0) (by simp [Q, B, ℓ, u, pwMax_const_id, pwMin_const_one])
    rw [pwMax_const_id] at hLx; exact ⟨by linarith [hxB.1], by linarith [hxB.1]⟩
  refine ⟨Q, Q, {((0 : ℝ), (0 : ℝ))}, hQ, hV, h0face, singleton_nonempty _, fun hvert ↦ ?_⟩
  obtain ⟨-, -, x, z₁, z₂, h1, h2, hne⟩ := hvert
  rw [mem_singleton_iff] at h1 h2
  exact hne ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm)

end Witnesses

end Convex
