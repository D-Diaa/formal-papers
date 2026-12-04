module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal

/-!
# Affine Mesh Transport and Lagrange $P_1$ Nodal Interpolation

This module develops affine and positive-homothety transport for $d$-simplices and conforming
simplicial triangulations in `EuclideanSpace ℝ (Fin d)`, together with the global piecewise-affine
Lagrange $P_1$ nodal interpolation operator on conforming meshes (`IsConformingMesh Ω mesh σ Q`),
proven purely under standard Lean axioms:

1. **Affine simplex and mesh transport**: `mapSimplex`, `mapSimplex_points`,
   `closedInterior_mapSimplex`, `mapSimplexMesh`, and `mem_mapSimplexMesh_iff`.
2. **Positive homothety invariance of conforming triangulations**: scaling of mesh size
   `simplexMeshDiam_homothety` and preservation of both `(σ, Q)`-conformity
   (`isConformingMesh_homothety`) and simplicial-complex compatibility
   (`isTriangulationSimplicialComplex_homothety`) under `Φ(x) = p₀ + c • x` (`c > 0`).
3. **Global Lagrange $P_1$ nodal interpolant**: `p1NodalInterpolant`, vertex Kronecker interpolation
   `p1NodalInterpolant_apply_vertex`, vanishing from vertex values
   `p1NodalInterpolant_eq_zero_of_forall_vertices`, and preservation of homogeneous Dirichlet
   boundary conditions `p1NodalInterpolant_mem_zeroOnFacets_of_zero_frontier`.

## Main declarations

* `FiniteElement.mapSimplex`, `FiniteElement.mapSimplex_def`, `FiniteElement.mapSimplex_points`,
  `FiniteElement.closedInterior_mapSimplex`, `FiniteElement.mapSimplexMesh`,
  `FiniteElement.mem_mapSimplexMesh_iff`.
* `FiniteElement.simplexMeshDiam_homothety`, `FiniteElement.isConformingMesh_homothety`,
  `FiniteElement.isTriangulationSimplicialComplex_homothety`.
* `FiniteElement.p1NodalInterpolant`, `FiniteElement.p1NodalInterpolant_def`,
  `FiniteElement.p1NodalInterpolant_apply`, `FiniteElement.p1NodalInterpolant_apply_vertex`,
  `FiniteElement.p1NodalInterpolant_eq_zero_of_forall_vertices`,
  `FiniteElement.p1NodalInterpolant_mem_zeroOnFacets_of_zero_frontier`.

## Formalization notes

None.
-/

public section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Affine Simplex and Mesh Transport -/

section AffineTransport

/-- Image of a `d`-simplex `T` under an affine equivalence `Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]`. -/
noncomputable def mapSimplex {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (T : MeshSimplex[d]) :
    MeshSimplex[d] :=
  T.map Φ.toAffineMap Φ.injective

theorem mapSimplex_def {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (T : MeshSimplex[d]) :
    mapSimplex Φ T = T.map Φ.toAffineMap Φ.injective := by
  rfl

/-- Vertices of the affine-transported simplex `mapSimplex Φ T`. -/
@[simp]
theorem mapSimplex_points {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (T : MeshSimplex[d])
    (i : Fin (d + 1)) : (mapSimplex Φ T).points i = Φ (T.points i) := by
  rfl

/-- Closed simplex image `(mapSimplex Φ T).closedInterior = Φ '' T.closedInterior`. -/
theorem closedInterior_mapSimplex {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (T : MeshSimplex[d]) :
    (mapSimplex Φ T).closedInterior = Φ '' T.closedInterior := by
  exact T.closedInterior_map (f := Φ.toAffineMap) Φ.injective

private lemma mapSimplex_injective {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) :
    Function.Injective (mapSimplex Φ) := fun _ _ h ↦
  Affine.Simplex.ext fun i ↦ Φ.injective (congrArg (fun S : MeshSimplex[d] ↦ S.points i) h)

private lemma barycentricCoord_mapSimplex {d : ℕ} (T : MeshSimplex[d]) (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d])
    (i : Fin (d + 1)) (x : Euc[d]) :
    barycentricCoord (mapSimplex Φ T) i (Φ x) = barycentricCoord T i x := by
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun j ↦ (simplexAffineBasis T).coord j x) hw
    ((barycentricCoord (mapSimplex Φ T) i).comp Φ.toAffineMap)
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun j ↦ (simplexAffineBasis T).coord j x) hw (barycentricCoord T i)
  rw [hx] at hf hg
  change ((barycentricCoord (mapSimplex Φ T) i).comp Φ.toAffineMap) x = barycentricCoord T i x
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : ((barycentricCoord (mapSimplex Φ T) i).comp Φ.toAffineMap) (T.points j) =
      barycentricCoord T i (T.points j) := by
    change barycentricCoord (mapSimplex Φ T) i (Φ (T.points j)) = barycentricCoord T i (T.points j)
    rw [← mapSimplex_points Φ T j, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
  simp only [comp_apply, simplexAffineBasis_apply, hv]

private lemma simplexFace_mapSimplex {d : ℕ} (T : MeshSimplex[d]) (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d])
    (i : Fin (d + 1)) : simplexFace (mapSimplex Φ T) i = Φ '' simplexFace T i := by
  ext y
  rw [mem_simplexFace_iff]
  constructor
  · rintro ⟨hy_cl, hy_z⟩
    rw [closedInterior_mapSimplex] at hy_cl
    obtain ⟨x, hx, rfl⟩ := hy_cl
    refine ⟨x, mem_simplexFace_iff.mpr ⟨hx, ?_⟩, rfl⟩
    rw [← barycentricCoord_mapSimplex T Φ i x]
    exact hy_z
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx_cl, hx_z⟩ := mem_simplexFace_iff.mp hx
    refine ⟨closedInterior_mapSimplex Φ T ▸ mem_image_of_mem Φ hx_cl, ?_⟩
    rw [barycentricCoord_mapSimplex]
    exact hx_z

private lemma openSimplexFace_mapSimplex {d : ℕ} (T : MeshSimplex[d]) (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d])
    (i : Fin (d + 1)) : openSimplexFace (mapSimplex Φ T) i = Φ '' openSimplexFace T i := by
  ext y
  rw [mem_openSimplexFace_iff]
  constructor
  · rintro ⟨hy0, hyp⟩
    refine ⟨Φ.symm y, mem_openSimplexFace_iff.mpr ⟨?_, fun j hj ↦ ?_⟩, Φ.apply_symm_apply y⟩
    · have h := barycentricCoord_mapSimplex T Φ i (Φ.symm y)
      rw [Φ.apply_symm_apply] at h
      exact h ▸ hy0
    · have h := barycentricCoord_mapSimplex T Φ j (Φ.symm y)
      rw [Φ.apply_symm_apply] at h
      exact h ▸ hyp j hj
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx0, hxp⟩ := mem_openSimplexFace_iff.mp hx
    refine ⟨(barycentricCoord_mapSimplex T Φ i x).trans hx0, fun j hj ↦ ?_⟩
    rw [barycentricCoord_mapSimplex]
    exact hxp j hj

/-- Image of a finite-element mesh under an affine equivalence `Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]`. -/
noncomputable def mapSimplexMesh {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d])
    (mesh : Finset MeshSimplex[d]) : Finset MeshSimplex[d] := by
  classical
  exact mesh.image (mapSimplex Φ)

/-- Membership criterion in `mapSimplexMesh Φ mesh`. -/
@[simp]
theorem mem_mapSimplexMesh_iff {d : ℕ} {Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]}
    {mesh : Finset MeshSimplex[d]} {S : MeshSimplex[d]} :
    S ∈ mapSimplexMesh Φ mesh ↔ ∃ T ∈ mesh, mapSimplex Φ T = S := by
  classical
  simp [mapSimplexMesh]

private lemma diam_closedInterior_homothety {d : ℕ} (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (p₀ : Euc[d])
    {c : ℝ} (hc : 0 < c) (hΦ : ∀ x, Φ x = p₀ + c • x) (T : MeshSimplex[d]) :
    Metric.diam (mapSimplex Φ T).closedInterior = c * Metric.diam T.closedInterior := by
  have hpts : ∀ i : Fin (d + 1),
      (mapSimplex Φ T).points i =
        p₀ + c • (LinearIsometryEquiv.refl ℝ Euc[d]) (T.points i) := fun i ↦ by
    rw [mapSimplex_points, hΦ]; rfl
  exact diam_closedInterior_of_similarity hc hpts

/-- Scaling of `simplexMeshDiam` under a positive homothety `Φ(x) = p₀ + c • x` (`c > 0`). -/
theorem simplexMeshDiam_homothety {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (p₀ : Euc[d])
    {c : ℝ} (hc : 0 < c) (hΦ : ∀ x, Φ x = p₀ + c • x) :
    simplexMeshDiam (mapSimplexMesh Φ mesh) = c * simplexMeshDiam mesh := by
  classical
  have hmesh_eq : mapSimplexMesh Φ mesh = mesh.image (mapSimplex Φ) := by
    ext S; simp
  have hdiam := diam_closedInterior_homothety Φ p₀ hc hΦ
  rw [hmesh_eq, simplexMeshDiam_eq_sup' (hmesh.nonempty.image _),
    simplexMeshDiam_eq_sup' hmesh.nonempty]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    rw [hdiam T]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun S ↦ Metric.diam S.closedInterior) hT) hc.le
  · have hs : (mesh.sup' hmesh.nonempty fun S ↦ Metric.diam S.closedInterior) ≤
        ((mesh.image (mapSimplex Φ)).sup' (hmesh.nonempty.image _) fun S ↦
          Metric.diam S.closedInterior) / c := by
      rw [Finset.sup'_le_iff]
      intro T hT
      rw [le_div_iff₀ hc, mul_comm, ← hdiam T]
      exact Finset.le_sup' (f := fun S : MeshSimplex[d] ↦ Metric.diam S.closedInterior)
        (Finset.mem_image_of_mem (mapSimplex Φ) hT)
    nlinarith only [hc, hs, mul_div_cancel₀ ((mesh.image (mapSimplex Φ)).sup'
      (hmesh.nonempty.image _) fun S ↦ Metric.diam S.closedInterior) hc.ne']

/-- A positive homothety `Φ(x) = p₀ + c • x` (`c > 0`) preserves `(σ, Q)`-mesh conformity. -/
theorem isConformingMesh_homothety {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (p₀ : Euc[d]) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ x, Φ x = p₀ + c • x) :
    IsConformingMesh (Φ '' Ω) (mapSimplexMesh Φ mesh) σ Q := by
  classical
  let Ψ : Euc[d] ≃ₜ Euc[d] :=
    { toEquiv := Φ.toEquiv
      continuous_toFun := by
        have hfn : (fun x ↦ Φ x) = fun x ↦ p₀ + c • x := funext hΦ
        change Continuous (fun x ↦ Φ x)
        rw [hfn]
        exact continuous_const.add (continuous_id.const_smul c)
      continuous_invFun := by
        have hinv : (fun y ↦ Φ.symm y) = fun y ↦ c⁻¹ • (y - p₀) := funext fun y ↦
          Φ.injective <| by rw [Φ.apply_symm_apply, hΦ, smul_inv_smul₀ hc.ne', add_sub_cancel]
        change Continuous (fun y ↦ Φ.symm y)
        rw [hinv]
        exact (continuous_id.sub continuous_const).const_smul c⁻¹ }
  have hmesh_eq : mapSimplexMesh Φ mesh = mesh.image (mapSimplex Φ) := by
    ext S; simp
  have hΨ_img (s : Set Euc[d]) : Ψ '' s = Φ '' s := rfl
  have hpts (T : MeshSimplex[d]) (i : Fin (d + 1)) :
      (mapSimplex Φ T).points i =
        p₀ + c • (LinearIsometryEquiv.refl ℝ Euc[d]) (T.points i) := by
    rw [mapSimplex_points, hΦ]; rfl
  have hdiam := diam_closedInterior_homothety Φ p₀ hc hΦ
  have hmesh_diam := simplexMeshDiam_homothety hmesh Φ p₀ hc hΦ
  have hdisj : ∀ {T₁'}, T₁' ∈ mapSimplexMesh Φ mesh → ∀ {T₂'}, T₂' ∈ mapSimplexMesh Φ mesh →
      T₁' ≠ T₂' → Disjoint (interior T₁'.closedInterior) (interior T₂'.closedInterior) := by
    intro T₁' h₁ T₂' h₂ hne
    rw [hmesh_eq] at h₁ h₂
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp h₂
    rw [closedInterior_mapSimplex, closedInterior_mapSimplex, ← hΨ_img, ← hΨ_img,
      ← Ψ.image_interior, ← Ψ.image_interior]
    exact Set.disjoint_image_of_injective Ψ.injective
      (hmesh.disjoint_interior hT₁ hT₂ fun h ↦ hne (congrArg (mapSimplex Φ) h))
  refine
    { isOpen := Ψ.isOpen_image.mpr hmesh.isOpen
      nonempty := hmesh_eq ▸ hmesh.nonempty.image _
      one_le_Q := hmesh.one_le_Q
      iUnion_closedInterior := by
        rw [hmesh_eq, ← hΨ_img, ← Ψ.image_closure, ← hmesh.iUnion_closedInterior, hΨ_img]
        ext y
        simp only [mem_iUnion, Finset.mem_image, exists_prop, mem_image]
        constructor
        · rintro ⟨T', ⟨T, hT, rfl⟩, hy⟩
          rw [closedInterior_mapSimplex] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨x, ⟨T, hT, hx⟩, rfl⟩
        · rintro ⟨x, ⟨T, hT, hx⟩, rfl⟩
          exact ⟨mapSimplex Φ T, ⟨T, hT, rfl⟩,
            by rw [closedInterior_mapSimplex]; exact ⟨x, hx, rfl⟩⟩
      interior_subset := @fun T' hT' ↦ by
        rw [hmesh_eq] at hT'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
        rw [closedInterior_mapSimplex, ← hΨ_img, ← Ψ.image_interior]
        exact Set.image_mono (hmesh.interior_subset hT)
      interior_closure := by
        rw [← hΨ_img, ← Ψ.image_closure, ← Ψ.image_interior, hmesh.interior_closure]
      disjoint_interior := @hdisj
      isShapeRegularSimplex := @fun T' hT' ↦ by
        rw [hmesh_eq] at hT'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
        exact (isShapeRegularSimplex_iff_of_similarity hc (hpts T)).mpr
          (hmesh.isShapeRegularSimplex hT)
      simplexMeshDiam_le_mul_diam := @fun T' hT' ↦ by
        rw [hmesh_eq] at hT'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
        rw [hmesh_diam, hdiam T]
        calc c * simplexMeshDiam mesh
            ≤ c * (Q * Metric.diam T.closedInterior) :=
              mul_le_mul_of_nonneg_left (hmesh.simplexMeshDiam_le_mul_diam hT) hc.le
          _ = Q * (c * Metric.diam T.closedInterior) := by ring
      frontier_eq := by
        have hfr_sub (T : MeshSimplex[d]) (i : Fin (d + 1)) :
            simplexFace (mapSimplex Φ T) i ⊆ Ψ '' frontier Ω ↔
              simplexFace T i ⊆ frontier Ω := by
          rw [simplexFace_mapSimplex, ← hΨ_img]
          exact Set.image_subset_image_iff Ψ.injective
        rw [hmesh_eq, ← hΨ_img, ← Ψ.image_frontier]
        nth_rw 1 [hmesh.frontier_eq]
        ext y
        simp only [mem_image, mem_iUnion, Finset.mem_image, exists_prop]
        constructor
        · rintro ⟨x, ⟨T, hT, i, hsub, hx⟩, rfl⟩
          exact ⟨mapSimplex Φ T, ⟨T, hT, rfl⟩, i, (hfr_sub T i).mpr hsub,
            by rw [simplexFace_mapSimplex]; exact ⟨x, hx, rfl⟩⟩
        · rintro ⟨T', ⟨T, hT, rfl⟩, i, hsub, hy⟩
          rw [simplexFace_mapSimplex] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨x, ⟨T, hT, i, (hfr_sub T i).mp hsub, hx⟩, rfl⟩
      facet_dichotomy := @fun T' hT' i ↦ by
        rw [hmesh_eq] at hT'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
        rcases hmesh.facet_dichotomy hT i with hfr | ⟨ho, T₂, hT₂, i₂, hface, hnorm⟩
        · refine Or.inl ?_
          rw [simplexFace_mapSimplex, ← hΨ_img Ω, ← Ψ.image_frontier, hΨ_img]
          exact Set.image_mono hfr
        · have hface' : simplexFace (mapSimplex Φ T) i = simplexFace (mapSimplex Φ T₂) i₂ := by
            rw [simplexFace_mapSimplex, simplexFace_mapSimplex, hface]
          have hne : mapSimplex Φ T ≠ mapSimplex Φ T₂ := fun heq ↦ by
            have hT_eq : T = T₂ := mapSimplex_injective Φ heq
            subst hT_eq
            by_cases hi : i = i₂
            · subst hi
              have hn := congrArg norm (show (2 : ℝ) • simplexOutwardNormal T i = 0 by
                rw [two_smul]; nth_rw 2 [hnorm]; rw [add_neg_cancel])
              simp only [norm_smul, norm_simplexOutwardNormal, norm_zero, Real.norm_ofNat] at hn
              norm_num at hn
            · have hmem : T.points i ∈ simplexFace T i := hface ▸
                mem_simplexFace_iff.mpr ⟨T.point_mem_closedInterior i,
                  by simp [barycentricCoord_apply_vertex, Ne.symm hi]⟩
              have h1 := (mem_simplexFace_iff.mp hmem).2
              simp [barycentricCoord_apply_vertex] at h1
          refine Or.inr ⟨?_, mapSimplex Φ T₂, hmesh_eq ▸ Finset.mem_image_of_mem _ hT₂, i₂, hface',
            simplexOutwardNormal_eq_neg_of_simplexFace_eq
              (hdisj (hmesh_eq ▸ Finset.mem_image_of_mem _ hT₂)
                (hmesh_eq ▸ Finset.mem_image_of_mem _ hT) hne.symm)
              hface'.symm⟩
          rw [openSimplexFace_mapSimplex]
          exact Set.image_mono ho }

/-- A positive homothety `Φ(x) = p₀ + c • x` (`c > 0`) preserves simplicial-complex
compatibility. -/
theorem isTriangulationSimplicialComplex_homothety {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (Φ : Euc[d] ≃ᵃ[ℝ] Euc[d]) (p₀ : Euc[d])
    {c : ℝ} (hc : 0 < c) (hΦ : ∀ x, Φ x = p₀ + c • x) :
    IsTriangulationSimplicialComplex (Φ '' Ω) (mapSimplexMesh Φ mesh) := by
  classical
  have hmesh_eq : mapSimplexMesh Φ mesh = mesh.image (mapSimplex Φ) := by
    ext S; simp
  let K := simplicialComplexOfMesh htri
  refine isTriangulationSimplicialComplex_of_inter_subset
    (isConformingMesh_homothety hmesh Φ p₀ hc hΦ) fun T₁' h₁ T₂' h₂ y ⟨hy₁, hy₂⟩ ↦ ?_
  rw [hmesh_eq] at h₁ h₂
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp h₂
  rw [closedInterior_mapSimplex] at hy₁ hy₂
  obtain ⟨x, hx₁, rfl⟩ := hy₁
  obtain ⟨x', hx₂, hx_eq⟩ := hy₂
  rw [Φ.injective hx_eq] at hx₂
  have hset (T : MeshSimplex[d]) :
      ((Finset.univ.image T.points : Finset Euc[d]) : Set Euc[d]) = Set.range T.points := by
    ext z; simp
  have hx_hull : x ∈ convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := by
    have hinter := K.inter_subset_convexHull (simplicialComplexOfMesh_mem_faces_of_mem htri hT₁)
      (simplicialComplexOfMesh_mem_faces_of_mem htri hT₂)
      ⟨by rwa [hset, T₁.convexHull_eq_closedInterior],
        by rwa [hset, T₂.convexHull_eq_closedInterior]⟩
    rwa [hset, hset] at hinter
  have himg := Φ.toAffineMap.image_convexHull (Set.range T₁.points ∩ Set.range T₂.points)
  have hrange_inter : Φ '' (Set.range T₁.points ∩ Set.range T₂.points) =
      Set.range (mapSimplex Φ T₁).points ∩ Set.range (mapSimplex Φ T₂).points := by
    rw [Set.image_inter Φ.injective]
    congr 1 <;> ext z <;> simp [mapSimplex_points]
  change Φ '' convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) =
    convexHull ℝ (Φ '' (Set.range T₁.points ∩ Set.range T₂.points)) at himg
  rw [hrange_inter] at himg
  exact himg ▸ Set.mem_image_of_mem Φ hx_hull

end AffineTransport

/-! ### 2. Global Lagrange $P_1$ Nodal Interpolant -/

section P1NodalInterpolant

private lemma conformingScalarFE_sum_apply {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → ConformingScalarFE hmesh k) (x : Euc[d]) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a + ∑ i ∈ s, g i) x = _
    rw [← ih]
    rfl

/-- Piecewise-affine $P_1$ nodal interpolant `I_h f = ∑_{P ∈ V_h} f(P) w_P` in
`ConformingScalarFE hmesh 1`. -/
noncomputable def p1NodalInterpolant {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (f : Euc[d] → ℝ) :
    ConformingScalarFE hmesh 1 :=
  ∑ P ∈ meshVertices mesh, f P • p1NodalHat hmesh htri P

theorem p1NodalInterpolant_def {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (f : Euc[d] → ℝ) :
    p1NodalInterpolant hmesh htri f =
      ∑ P ∈ meshVertices mesh, f P • p1NodalHat hmesh htri P := by
  rfl

/-- Pointwise evaluation of `p1NodalInterpolant hmesh htri f`. -/
@[simp]
theorem p1NodalInterpolant_apply {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (f : Euc[d] → ℝ) (x : Euc[d]) :
    p1NodalInterpolant hmesh htri f x =
      ∑ P ∈ meshVertices mesh, f P * (simplicialComplexOfMesh htri).nodalP1Basis P x := by
  rw [p1NodalInterpolant_def, conformingScalarFE_sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul, p1NodalHat_apply]

/-- Vertex Kronecker interpolation property `(I_h f)(P) = f(P)` for `P ∈ meshVertices mesh`. -/
theorem p1NodalInterpolant_apply_vertex {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (f : Euc[d] → ℝ) {P : Euc[d]}
    (hP : P ∈ meshVertices mesh) :
    p1NodalInterpolant hmesh htri f P = f P := by
  classical
  rw [p1NodalInterpolant_def, conformingScalarFE_sum_apply,
    Finset.sum_eq_single P ?_ (fun hPn ↦ (hPn hP).elim)]
  · rw [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul,
      p1NodalHat_apply_vertex hmesh htri P hP]
    simp only [↓reduceIte, mul_one]
  · intro Q _ hQP
    rw [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul,
      p1NodalHat_apply_vertex hmesh htri Q hP,
      ite_eq_right_iff.mpr fun h ↦ (hQP h.symm).elim, mul_zero]

/-- If `f` vanishes at every vertex in `meshVertices mesh`, then
`p1NodalInterpolant hmesh htri f = 0`. -/
theorem p1NodalInterpolant_eq_zero_of_forall_vertices {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {f : Euc[d] → ℝ}
    (hf : ∀ P ∈ meshVertices mesh, f P = 0) :
    p1NodalInterpolant hmesh htri f = 0 := by
  rw [p1NodalInterpolant_def]
  exact Finset.sum_eq_zero fun P hP ↦ by rw [hf P hP, zero_smul]

/-- If `f` vanishes at every boundary mesh vertex `P ∈ meshVertices mesh ∩ frontier Ω`, then
`p1NodalInterpolant hmesh htri f` belongs to the homogeneous Dirichlet finite element subspace
`zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh)`. -/
theorem p1NodalInterpolant_mem_zeroOnFacets_of_zero_frontier {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {f : Euc[d] → ℝ}
    (hf : ∀ P ∈ meshVertices mesh, P ∈ frontier Ω → f P = 0) :
    p1NodalInterpolant hmesh htri f ∈
      zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh) := by
  rw [p1NodalInterpolant_def]
  refine Submodule.sum_mem _ fun P hP ↦ ?_
  by_cases hfr : P ∈ frontier Ω
  · rw [hf P hP hfr, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _
      (p1NodalHat_mem_zeroOnFacets hmesh htri (mem_interiorVertices_iff.mpr ⟨hP, hfr⟩))

end P1NodalInterpolant

end FiniteElement

end
