module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

/-!
# Consistent Simplicial Mesh Orientations and Coordinate Lexicographical Ordering

Formalizes simplicial and tetrahedral vertex-ordering orientations, the unique affine equivalence
mapping an oriented affinely independent tetrahedron onto the unit reference tetrahedron, global
mesh orientation consistency across shared edges and faces, total-order orientations, strict
coordinate lexicographical ordering on `EuclideanSpace ℝ (Fin 3)` with translation invariance,
and concrete geometric positive and negative witnesses.

## Main declarations

* `PaperLib.FiniteElement.SimplexOrientation`, `PaperLib.FiniteElement.TetraOrientation`,
  `PaperLib.FiniteElement.orientationTuple`, `PaperLib.FiniteElement.simplexOfOrientation`:
  vertex-ordering orientations of `(d + 1)`-vertex simplices and `4`-vertex tetrahedra.
* `PaperLib.FiniteElement.refSimplexVertex`, `PaperLib.FiniteElement.simplexRefAffineEquiv`,
  `PaperLib.FiniteElement.tetraRefAffineEquiv`,
  `PaperLib.FiniteElement.existsUnique_affineMap_tetraRef`: unit reference vertices and the unique
  affine equivalence onto the reference simplex/tetrahedron, bridged to
  `Affine.Simplex.refAffineEquiv`.
* `PaperLib.FiniteElement.tetraJacobianMatrix`, `PaperLib.FiniteElement.tetraJacobianDet`,
  `PaperLib.FiniteElement.tetraJacobianDet_eq_linearMap_det`: signed Jacobian matrix and
  determinant of an oriented tetrahedron in `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.FiniteElement.IsConsistentOrientation`,
  `PaperLib.FiniteElement.isConsistentOrientation_iff_two_clause`,
  `PaperLib.FiniteElement.isConsistentOrientation_iff_edge_or_face`,
  `PaperLib.FiniteElement.sharedLocalIndices`, `PaperLib.FiniteElement.sharedLocalEmb`,
  `PaperLib.FiniteElement.sharedInterfaceEquiv`,
  `PaperLib.FiniteElement.IsConsistentOrientation.sharedEdge_vertex_eq`,
  `PaperLib.FiniteElement.IsConsistentOrientation.sharedFace_vertex_eq`,
  `PaperLib.FiniteElement.IsConsistentOrientation.sharedInterfaceEquiv_eq_refl`: global mesh
  orientation consistency, equivalence with the two-clause shared-simplex condition, and identity
  interface matching on shared edges and faces.
* `PaperLib.FiniteElement.totalOrderOrientation`,
  `PaperLib.FiniteElement.totalOrderOrientation_isConsistent`,
  `PaperLib.FiniteElement.orientationTuple_totalOrderOrientation_eq_of_eq`,
  `PaperLib.FiniteElement.exists_reindex_after_vertex_deletion_flips_totalOrderOrientation`: global
  consistency from any linear vertex order, submesh stability, and vertex-deletion reindexing
  non-invariance witness.
* `PaperLib.FiniteElement.coordLexLt`, `PaperLib.FiniteElement.coordLexLe`,
  `PaperLib.FiniteElement.CoordLex3`, `PaperLib.FiniteElement.equivCoordLex3`,
  `PaperLib.FiniteElement.coordLexOrientation`,
  `PaperLib.FiniteElement.coordLexOrientation_isConsistent`,
  `PaperLib.FiniteElement.orientationTuple_coordLexOrientation_map_add_right`: coordinate
  lexicographical strict total order on `EuclideanSpace ℝ (Fin 3)`, consistent tetrahedral
  orientation, and strict translation invariance.
* `PaperLib.FiniteElement.mirrorPosTet`, `PaperLib.FiniteElement.mirrorNegTet`,
  `PaperLib.FiniteElement.mirrorTet_coordLexOrientation_consistent`,
  `PaperLib.FiniteElement.oppositeSignTet_coordLexOrientation_consistent`,
  `PaperLib.FiniteElement.mirrorTet_cyclic_not_consistent`: concrete shared-face mirror witnesses
  demonstrating global consistency with negative/opposite-sign Jacobian determinants and cyclic
  face-permutation inconsistency.

## References

* P. G. Ciarlet and P.-A. Raviart, *General Lagrange and Hermite interpolation in ℝⁿ with
  applications to finite element methods*, Arch. Ration. Mech. Anal. 46 (1972), 177–199,
  `doi:10.1007/bf00252458`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2007, `doi:10.1007/978-0-387-75934-0`.
-/

public section

namespace PaperLib.FiniteElement

open scoped Matrix

/-! ### 1. Simplicial Orientations and Affine Reference Map -/

section SimplicialOrientation

/-- An orientation of a `(d + 1)`-vertex simplex `T : Finset V`, modeled as a bijection
`Fin (d + 1) ≃ T` ordering its vertices. -/
abbrev SimplexOrientation {V : Type*} (d : ℕ) (T : Finset V) : Type _ :=
  Fin (d + 1) ≃ T

/-- An orientation of a `4`-vertex tetrahedron `T : Finset V`, modeled as a bijection
`Fin 4 ≃ T` ordering its four vertices `(v_0, v_1, v_2, v_3)`. -/
abbrev TetraOrientation {V : Type*} (T : Finset V) : Type _ :=
  SimplexOrientation 3 T

/-- Ordered vertex tuple `Fin (d + 1) → V` induced by `O : SimplexOrientation d T`. -/
def orientationTuple {V : Type*} {d : ℕ} {T : Finset V} (O : SimplexOrientation d T) :
    Fin (d + 1) → V :=
  fun a ↦ (O a).1

/-- Definitional formula for `orientationTuple`. -/
theorem orientationTuple_def {V : Type*} {d : ℕ} {T : Finset V} (O : SimplexOrientation d T) :
    orientationTuple O = fun a ↦ (O a).1 := by
  rfl

/-- Evaluation formula for `orientationTuple`. -/
@[simp, grind =]
theorem orientationTuple_apply {V : Type*} {d : ℕ} {T : Finset V} (O : SimplexOrientation d T)
    (a : Fin (d + 1)) : orientationTuple O a = (O a).1 := by
  rfl

/-- Every vertex in `orientationTuple O` belongs to the underlying finset `T`. -/
theorem orientationTuple_mem {V : Type*} {d : ℕ} {T : Finset V} (O : SimplexOrientation d T)
    (a : Fin (d + 1)) : orientationTuple O a ∈ T := (O a).2

/-- The ordered vertex tuple `orientationTuple O` of a simplicial orientation is injective. -/
theorem orientationTuple_injective {V : Type*} {d : ℕ} {T : Finset V}
    (O : SimplexOrientation d T) : Function.Injective (orientationTuple O) :=
  fun _ _ h ↦ O.injective (Subtype.ext h)

/-- The set-theoretic range of `orientationTuple O` equals `T`. -/
@[simp]
theorem range_orientationTuple {V : Type*} {d : ℕ} {T : Finset V} (O : SimplexOrientation d T) :
    Set.range (orientationTuple O) = (T : Set V) := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨O.symm ⟨v, hv⟩, by simp⟩⟩
  rintro ⟨a, rfl⟩
  exact orientationTuple_mem O a

/-- The finset image of `Finset.univ` under `orientationTuple O` equals `T`. -/
@[simp]
theorem image_orientationTuple {V : Type*} [DecidableEq V] {d : ℕ} {T : Finset V}
    (O : SimplexOrientation d T) : Finset.univ.image (orientationTuple O) = T := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_orientationTuple]

/-- Applying `O.symm` to `orientationTuple O a` recovers the local index `a`. -/
theorem symm_apply_orientationTuple {V : Type*} {d : ℕ} {T : Finset V}
    (O : SimplexOrientation d T) (a : Fin (d + 1)) (h : orientationTuple O a ∈ T) :
    O.symm ⟨orientationTuple O a, h⟩ = a := by
  have hsub : (⟨orientationTuple O a, h⟩ : T) = O a := Subtype.ext rfl
  rw [hsub, O.symm_apply_apply]

/-- Evaluating `orientationTuple O` at `O.symm ⟨u, hu⟩` recovers `u`. -/
theorem orientationTuple_symm_apply {V : Type*} {d : ℕ} {T : Finset V}
    (O : SimplexOrientation d T) {u : V} (hu : u ∈ T) :
    orientationTuple O (O.symm ⟨u, hu⟩) = u := by
  rw [orientationTuple_apply, O.apply_symm_apply]

/-- Construct an `Affine.Simplex ℝ P d` from an orientation `O : SimplexOrientation d T` whose
ordered vertex tuple is affinely independent. -/
@[expose]
def simplexOfOrientation {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {d : ℕ} {T : Finset P} (O : SimplexOrientation d T)
    (hind : AffineIndependent ℝ (orientationTuple O)) : Affine.Simplex ℝ P d where
  points := orientationTuple O
  independent := hind

/-- Vertex tuple of `simplexOfOrientation`. -/
@[simp]
theorem simplexOfOrientation_points {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {d : ℕ} {T : Finset P} (O : SimplexOrientation d T)
    (hind : AffineIndependent ℝ (orientationTuple O)) (a : Fin (d + 1)) :
    (simplexOfOrientation O hind).points a = orientationTuple O a := rfl

end SimplicialOrientation

section ReferenceAffineEquiv

/-- Standard reference `d`-simplex vertices in `EuclideanSpace ℝ (Fin d)`: `V_0 = 0` and
`V_{j+1} = e_j` (`j : Fin d`). For `d = 3`, these are `(0,0,0), (1,0,0), (0,1,0), (0,0,1)`. -/
noncomputable def refSimplexVertex (d : ℕ) (a : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun j ↦ EuclideanSpace.single j 1) a

/-- Definitional formula for `refSimplexVertex`. -/
theorem refSimplexVertex_def (d : ℕ) (a : Fin (d + 1)) :
    refSimplexVertex d a = Fin.cases 0 (fun j ↦ EuclideanSpace.single j 1) a := by
  rfl

/-- The `0`-th reference simplex vertex is the origin `0`. -/
@[simp, grind =]
theorem refSimplexVertex_zero (d : ℕ) : refSimplexVertex d 0 = 0 := by
  rfl

/-- The `(j + 1)`-st reference simplex vertex is `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem refSimplexVertex_succ {d : ℕ} (j : Fin d) :
    refSimplexVertex d j.succ = EuclideanSpace.single j 1 := by
  rfl

/-- Explicit coordinates `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` of the four reference
tetrahedron vertices. -/
theorem refTetraVertex_eq :
    refSimplexVertex 3 0 = 0 ∧ refSimplexVertex 3 1 = EuclideanSpace.single 0 1 ∧
      refSimplexVertex 3 2 = EuclideanSpace.single 1 1 ∧
      refSimplexVertex 3 3 = EuclideanSpace.single 2 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The standard reference `d`-simplex vertices are affinely independent over `ℝ`. -/
theorem affineIndependent_refSimplexVertex (d : ℕ) :
    AffineIndependent ℝ (refSimplexVertex d) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (refSimplexVertex d) 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (d + 1)))]
  have heq : (fun j : Fin d ↦ refSimplexVertex d (finSuccAboveEquiv (0 : Fin (d + 1)) j) -ᵥ
      refSimplexVertex d 0) = fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ) := by
    ext j i; simp [finSuccAboveEquiv_apply, vsub_eq_sub]
  rw [Function.comp_def, heq]
  convert (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent using 1
  ext j; simp [EuclideanSpace.basisFun_apply]

/-- Cyclic shift on `Fin (d + 1)` aligning `0 ↦ Fin.last d` and `j.succ ↦ Fin.castSucc j`. -/
@[expose]
def shiftCycleEquiv (d : ℕ) : Fin (d + 1) ≃ Fin (d + 1) where
  toFun := Fin.cases (Fin.last d) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv a := by induction a using Fin.cases with | zero => simp | succ j => simp
  right_inv a := by induction a using Fin.lastCases with | last => simp | cast j => simp

/-- Inverse of `shiftCycleEquiv` maps `Fin.last d` to `0`. -/
@[simp]
theorem shiftCycleEquiv_symm_last (d : ℕ) : (shiftCycleEquiv d).symm (Fin.last d) = 0 := by
  simp [shiftCycleEquiv]

/-- Inverse of `shiftCycleEquiv` maps `Fin.castSucc j` to `j.succ`. -/
@[simp]
theorem shiftCycleEquiv_symm_castSucc {d : ℕ} (j : Fin d) :
    (shiftCycleEquiv d).symm (Fin.castSucc j) = j.succ := by
  simp [shiftCycleEquiv]

/-- Unique affine equivalence `E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)` mapping an affinely independent
`(d + 1)`-tuple `O : Fin (d + 1) → E` (with `Module.finrank ℝ E = d`) onto the unit reference
vertices `refSimplexVertex d`. Constructed via `Affine.Simplex.refAffineEquiv`. -/
noncomputable def simplexRefAffineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O) :
    E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((((⟨O, hind⟩ : Affine.Simplex ℝ E d).reindex (shiftCycleEquiv d)).refAffineEquiv
    hdim).symm).trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAffineEquiv

/-- Bridge expressing `simplexRefAffineEquiv` in terms of `Affine.Simplex.refAffineEquiv`. -/
theorem simplexRefAffineEquiv_eq_refAffineEquiv_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O) (x : E) :
    simplexRefAffineEquiv hdim O hind x =
      WithLp.toLp 2 ((((⟨O, hind⟩ : Affine.Simplex ℝ E d).reindex
        (shiftCycleEquiv d)).refAffineEquiv hdim).symm x) := by
  rfl

/-- `simplexRefAffineEquiv` maps `O a` onto the reference vertex `refSimplexVertex d a`. -/
@[simp]
theorem simplexRefAffineEquiv_apply_vertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O) (a : Fin (d + 1)) :
    simplexRefAffineEquiv hdim O hind (O a) = refSimplexVertex d a := by
  let S' : Affine.Simplex ℝ E d :=
    (⟨O, hind⟩ : Affine.Simplex ℝ E d).reindex (shiftCycleEquiv d)
  rw [simplexRefAffineEquiv_eq_refAffineEquiv_symm]
  induction a using Fin.cases with
  | zero =>
    have h0 : O 0 = S'.refAffineEquiv hdim 0 := by
      rw [Affine.Simplex.refAffineEquiv_zero S' hdim]; simp [S']
    rw [h0, AffineEquiv.symm_apply_apply]; ext i; simp
  | succ j =>
    have hj : O j.succ = S'.refAffineEquiv hdim (Pi.single j 1) := by
      rw [Affine.Simplex.refAffineEquiv_single S' hdim j]; simp [S']
    rw [hj, AffineEquiv.symm_apply_apply]; ext i; simp [PiLp.single_apply, Pi.single_apply]

/-- The inverse of `simplexRefAffineEquiv` maps `refSimplexVertex d a` back to `O a`. -/
@[simp, grind =]
theorem simplexRefAffineEquiv_symm_refSimplexVertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O) (a : Fin (d + 1)) :
    (simplexRefAffineEquiv hdim O hind).symm (refSimplexVertex d a) = O a := by
  rw [← simplexRefAffineEquiv_apply_vertex hdim O hind a, AffineEquiv.symm_apply_apply]

/-- Any affine map `E →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)` sending `O a ↦ refSimplexVertex d a` for all
`a : Fin (d + 1)` equals `(simplexRefAffineEquiv hdim O hind).toAffineMap`. -/
theorem eq_simplexRefAffineEquiv_toAffineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O)
    {Φ : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hΦ : ∀ a : Fin (d + 1), Φ (O a) = refSimplexVertex d a) :
    Φ = (simplexRefAffineEquiv hdim O hind).toAffineMap := by
  refine AffineMap.ext_on
    (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])) ?_
  rintro - ⟨a, rfl⟩; simp [hΦ a]

/-- Any affine equivalence `E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)` sending `O a ↦ refSimplexVertex d a`
equals `simplexRefAffineEquiv hdim O hind`. -/
theorem eq_simplexRefAffineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O)
    {Φ : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hΦ : ∀ a : Fin (d + 1), Φ (O a) = refSimplexVertex d a) :
    Φ = simplexRefAffineEquiv hdim O hind :=
  AffineEquiv.toAffineMap_inj.mp (eq_simplexRefAffineEquiv_toAffineMap hdim O hind hΦ)

/-- **Existence and uniqueness** of the affine map sending an affinely independent simplex
`(O 0, ..., O d)` in a `d`-dimensional real vector space `E` to `refSimplexVertex d`. -/
theorem existsUnique_affineMap_simplexRef {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hdim : Module.finrank ℝ E = d)
    (O : Fin (d + 1) → E) (hind : AffineIndependent ℝ O) :
    ∃! Φ : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ a : Fin (d + 1), Φ (O a) = refSimplexVertex d a :=
  ⟨(simplexRefAffineEquiv hdim O hind).toAffineMap,
    fun a ↦ simplexRefAffineEquiv_apply_vertex hdim O hind a,
    fun _ hΦ ↦ eq_simplexRefAffineEquiv_toAffineMap hdim O hind hΦ⟩

/-- Unique affine equivalence `EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)` induced
by an affinely independent oriented tetrahedron `O : Fin 4 → EuclideanSpace ℝ (Fin 3)`, mapping
`(O 0, O 1, O 2, O 3)` onto `((0,0,0), (1,0,0), (0,1,0), (0,0,1))`. -/
noncomputable def tetraRefAffineEquiv (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  simplexRefAffineEquiv finrank_euclideanSpace_fin O hind

/-- Definitional formula for `tetraRefAffineEquiv`. -/
theorem tetraRefAffineEquiv_def (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) :
    tetraRefAffineEquiv O hind = simplexRefAffineEquiv finrank_euclideanSpace_fin O hind := by
  rfl

/-- Bridge expressing `tetraRefAffineEquiv` directly via `Affine.Simplex.refAffineEquiv`. -/
theorem tetraRefAffineEquiv_eq_refAffineEquiv_symm (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) (x : EuclideanSpace ℝ (Fin 3)) :
    tetraRefAffineEquiv O hind x =
      WithLp.toLp 2 ((((⟨O, hind⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3).reindex
        (shiftCycleEquiv 3)).refAffineEquiv finrank_euclideanSpace_fin).symm x) := by
  rfl

/-- `tetraRefAffineEquiv O hind` maps each vertex `O a` to `refSimplexVertex 3 a`. -/
@[simp]
theorem tetraRefAffineEquiv_apply_vertex (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) (a : Fin 4) :
    tetraRefAffineEquiv O hind (O a) = refSimplexVertex 3 a :=
  simplexRefAffineEquiv_apply_vertex finrank_euclideanSpace_fin O hind a

/-- `(tetraRefAffineEquiv O hind).symm` maps each reference vertex `refSimplexVertex 3 a` to
`O a`. -/
@[simp]
theorem tetraRefAffineEquiv_symm_refSimplexVertex (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) (a : Fin 4) :
    (tetraRefAffineEquiv O hind).symm (refSimplexVertex 3 a) = O a :=
  simplexRefAffineEquiv_symm_refSimplexVertex finrank_euclideanSpace_fin O hind a

/-- `tetraRefAffineEquiv` maps `(O 0, O 1, O 2, O 3)` onto `((0,0,0), (1,0,0), (0,1,0), (0,0,1))`.
-/
theorem tetraRefAffineEquiv_apply_vertices (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) :
    tetraRefAffineEquiv O hind (O 0) = 0 ∧
      tetraRefAffineEquiv O hind (O 1) = EuclideanSpace.single 0 1 ∧
      tetraRefAffineEquiv O hind (O 2) = EuclideanSpace.single 1 1 ∧
      tetraRefAffineEquiv O hind (O 3) = EuclideanSpace.single 2 1 :=
  ⟨tetraRefAffineEquiv_apply_vertex O hind 0, tetraRefAffineEquiv_apply_vertex O hind 1,
    tetraRefAffineEquiv_apply_vertex O hind 2, tetraRefAffineEquiv_apply_vertex O hind 3⟩

/-- Uniqueness of the affine equivalence sending `(O 0, O 1, O 2, O 3)` to
`(refSimplexVertex 3 0, ..., refSimplexVertex 3 3)`. -/
theorem eq_tetraRefAffineEquiv (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O)
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ a : Fin 4, Φ (O a) = refSimplexVertex 3 a) :
    Φ = tetraRefAffineEquiv O hind :=
  eq_simplexRefAffineEquiv finrank_euclideanSpace_fin O hind hΦ

/-- **Existence and uniqueness** of the affine map `EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ]
EuclideanSpace ℝ (Fin 3)` sending `O a` to the `a`-th reference tetrahedron vertex for all
`a : Fin 4`. -/
theorem existsUnique_affineMap_tetraRef (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) :
    ∃! Φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ a : Fin 4, Φ (O a) = refSimplexVertex 3 a :=
  existsUnique_affineMap_simplexRef finrank_euclideanSpace_fin O hind

/-- The `3 × 3` Jacobian matrix of an oriented tetrahedron `O : Fin 4 → EuclideanSpace ℝ (Fin 3)`,
whose `j`-th column is `O (j + 1) - O 0`. -/
noncomputable def tetraJacobianMatrix (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (O j.succ - O 0) i

/-- Definitional formula for `tetraJacobianMatrix`. -/
theorem tetraJacobianMatrix_def (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    tetraJacobianMatrix O = Matrix.of fun i j ↦ (O j.succ - O 0) i := by
  rfl

/-- Entry evaluation formula for `tetraJacobianMatrix`. -/
@[simp, grind =]
theorem tetraJacobianMatrix_apply (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    tetraJacobianMatrix O i j = (O j.succ - O 0) i := by
  rfl

/-- Signed Jacobian determinant of an oriented tetrahedron. -/
noncomputable def tetraJacobianDet (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (tetraJacobianMatrix O).det

/-- Definitional formula for `tetraJacobianDet`. -/
theorem tetraJacobianDet_def (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    tetraJacobianDet O = (tetraJacobianMatrix O).det := by
  rfl

/-- `tetraJacobianDet O` equals `LinearMap.det (tetraRefAffineEquiv O hind).symm.linear`. -/
theorem tetraJacobianDet_eq_linearMap_det (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) :
    tetraJacobianDet O = LinearMap.det (tetraRefAffineEquiv O hind).symm.linear.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (tetraRefAffineEquiv O hind).symm.linear.toLinearMap =
      tetraJacobianMatrix O := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hbj : b j = refSimplexVertex 3 j.succ -ᵥ refSimplexVertex 3 0 := by
      simp [b, EuclideanSpace.basisFun_apply, vsub_eq_sub]
    have hlin : (tetraRefAffineEquiv O hind).symm.linear.toLinearMap (b j) = O j.succ - O 0 := by
      change (tetraRefAffineEquiv O hind).symm.toAffineMap.linear (b j) = O j.succ - O 0
      rw [hbj, AffineMap.linear_apply_vsub]
      simp only [AffineEquiv.coe_toAffineMap, tetraRefAffineEquiv_symm_refSimplexVertex,
        vsub_eq_sub]
    rw [hlin]; rfl
  rw [tetraJacobianDet_def, ← hmat, LinearMap.det_toMatrix]

/-- Product of `LinearMap.det (tetraRefAffineEquiv O hind).linear` and `tetraJacobianDet O`
equals `1`. -/
theorem linearMap_det_tetraRefAffineEquiv_mul_jacobianDet
    (O : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hind : AffineIndependent ℝ O) :
    LinearMap.det (tetraRefAffineEquiv O hind).linear.toLinearMap * tetraJacobianDet O = 1 := by
  rw [tetraJacobianDet_eq_linearMap_det O hind, ← LinearMap.det_comp]
  have hcomp : (tetraRefAffineEquiv O hind).linear.toLinearMap.comp
      (tetraRefAffineEquiv O hind).symm.linear.toLinearMap = LinearMap.id := by ext x; simp
  rw [hcomp, LinearMap.det_id]

/-- Every affinely independent oriented tetrahedron has nonzero Jacobian determinant. -/
theorem tetraJacobianDet_ne_zero (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hind : AffineIndependent ℝ O) : tetraJacobianDet O ≠ 0 := by
  intro h0
  have h1 := linearMap_det_tetraRefAffineEquiv_mul_jacobianDet O hind
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end ReferenceAffineEquiv

/-! ### 2. Global Mesh Orientation Consistency and Shared-Interface Matching -/

section MeshConsistency

/-- A family of orientations `O : ∀ i : I, SimplexOrientation d (T i)` is **globally consistent**
if for all `i, j : I` and all shared vertices `u, v ∈ T i ∩ T j`, the relative local index order
of `u` and `v` in `O i` coincides with that in `O j`. -/
def IsConsistentOrientation {I V : Type*} {d : ℕ} (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) : Prop :=
  ∀ i j : I, ∀ u v : V, ∀ hu : u ∈ T i, ∀ hv : v ∈ T i,
    ∀ hu' : u ∈ T j, ∀ hv' : v ∈ T j,
    (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔ (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩

/-- Definitional unfolding of `IsConsistentOrientation`. -/
theorem isConsistentOrientation_def {I V : Type*} {d : ℕ} (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) :
    IsConsistentOrientation T O =
      (∀ i j : I, ∀ u v : V, ∀ hu : u ∈ T i, ∀ hv : v ∈ T i,
        ∀ hu' : u ∈ T j, ∀ hv' : v ∈ T j,
        (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔ (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩) := by
  rfl

/-- Characterization of `IsConsistentOrientation`. -/
@[grind =]
theorem isConsistentOrientation_iff {I V : Type*} {d : ℕ} {T : I → Finset V}
    {O : ∀ i : I, SimplexOrientation d (T i)} :
    IsConsistentOrientation T O ↔
      ∀ i j : I, ∀ u v : V, ∀ hu : u ∈ T i, ∀ hv : v ∈ T i,
        ∀ hu' : u ∈ T j, ∀ hv' : v ∈ T j,
        (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔ (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩ :=
  Iff.rfl

/-- Global orientation consistency is preserved under mesh restriction `f : I' → I`. -/
theorem IsConsistentOrientation.comp {I I' V : Type*} {d : ℕ} {T : I → Finset V}
    {O : ∀ i : I, SimplexOrientation d (T i)} (h : IsConsistentOrientation T O) (f : I' → I) :
    IsConsistentOrientation (fun i' ↦ T (f i')) (fun i' ↦ O (f i')) :=
  fun i' j' ↦ h (f i') (f j')

/-- When `(T i ∩ T j).card ≤ 1` (empty or single-vertex intersection), any two shared vertices
`u, v ∈ T i ∩ T j` coincide, so the relative-order condition holds vacuously. -/
theorem consistent_order_of_inter_card_le_one {I V : Type*} [DecidableEq V] {d : ℕ}
    (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i)) {i j : I}
    (hcard : (T i ∩ T j).card ≤ 1) {u v : V} (hu : u ∈ T i) (hv : v ∈ T i)
    (hu' : u ∈ T j) (hv' : v ∈ T j) :
    (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔ (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩ := by
  have huv : u = v := Finset.card_le_one.mp hcard
    u (Finset.mem_inter.mpr ⟨hu, hu'⟩) v (Finset.mem_inter.mpr ⟨hv, hv'⟩)
  subst huv; simp

/-- Global consistency holds if and only if it holds for all distinct `i ≠ j` with
`1 < (T i ∩ T j).card`. -/
theorem isConsistentOrientation_iff_ne_of_one_lt_card {I V : Type*} [DecidableEq V] {d : ℕ}
    {T : I → Finset V} {O : ∀ i : I, SimplexOrientation d (T i)} :
    IsConsistentOrientation T O ↔
      ∀ ⦃i j : I⦄, i ≠ j → 1 < (T i ∩ T j).card →
        ∀ ⦃u v : V⦄ (hu : u ∈ T i) (hv : v ∈ T i) (hu' : u ∈ T j) (hv' : v ∈ T j),
          (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔
            (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩ := by
  refine ⟨fun h i j _ _ u v hu hv hu' hv' ↦ h i j u v hu hv hu' hv',
    fun h i j u v hu hv hu' hv' ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hle : (T i ∩ T j).card ≤ 1
    · exact consistent_order_of_inter_card_le_one T O hle hu hv hu' hv'
    · exact h hij (Nat.lt_of_not_le hle) hu hv hu' hv'

/-- Exact equivalence with the two-clause consistency condition: for every pair of distinct
indices `i ≠ j`, either `|(T i ∩ T j)| ≤ 1` (empty or single vertex) or `1 < |(T i ∩ T j)|` and
the relative strict orderings induced on `T i ∩ T j` by `O i` and `O j` coincide. -/
theorem isConsistentOrientation_iff_two_clause {I V : Type*} [DecidableEq V] {d : ℕ}
    {T : I → Finset V} {O : ∀ i : I, SimplexOrientation d (T i)} :
    IsConsistentOrientation T O ↔
      ∀ ⦃i j : I⦄, i ≠ j →
        (T i ∩ T j).card ≤ 1 ∨
          (1 < (T i ∩ T j).card ∧
            ∀ ⦃u v : V⦄ (hu : u ∈ T i) (hv : v ∈ T i) (hu' : u ∈ T j) (hv' : v ∈ T j),
              (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔
                (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩) := by
  rw [isConsistentOrientation_iff_ne_of_one_lt_card]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij hgt u v hu hv hu' hv' ↦ ?_⟩
  · by_cases hle : (T i ∩ T j).card ≤ 1
    · exact Or.inl hle
    · have hgt : 1 < (T i ∩ T j).card := Nat.lt_of_not_le hle
      exact Or.inr ⟨hgt, h hij hgt⟩
  · rcases h hij with hle | ⟨_, hrel⟩
    · exact False.elim (Nat.not_lt_of_ge hle hgt)
    · exact hrel hu hv hu' hv'

/-- For a mesh of distinct `4`-vertex tetrahedra (`T i ≠ T j` whenever `i ≠ j`), global consistency
holds if and only if the relative strict orderings coincide on every shared edge (`card = 2`) and
every shared face (`card = 3`). -/
theorem isConsistentOrientation_iff_edge_or_face {I V : Type*} [DecidableEq V]
    {T : I → Finset V} (hcard : ∀ i, (T i).card = 4) (hinj : Function.Injective T)
    {O : ∀ i : I, TetraOrientation (T i)} :
    IsConsistentOrientation T O ↔
      ∀ ⦃i j : I⦄, i ≠ j → ((T i ∩ T j).card = 2 ∨ (T i ∩ T j).card = 3) →
        ∀ ⦃u v : V⦄ (hu : u ∈ T i) (hv : v ∈ T i) (hu' : u ∈ T j) (hv' : v ∈ T j),
          (O i).symm ⟨u, hu⟩ < (O i).symm ⟨v, hv⟩ ↔
            (O j).symm ⟨u, hu'⟩ < (O j).symm ⟨v, hv'⟩ := by
  rw [isConsistentOrientation_iff_ne_of_one_lt_card]
  refine ⟨fun h i j hij h23 ↦ h hij (by rcases h23 with h2 | h3 <;> omega), ?_⟩
  intro h i j hij hgt
  have hle : (T i ∩ T j).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard i)
  have hne4 : (T i ∩ T j).card ≠ 4 := fun h4 ↦ hij <| hinj <|
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, hcard i])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h4, hcard j]))
  exact h hij (by omega)

section SharedInterface

variable {I V : Type*} [DecidableEq V] {d : ℕ}

/-- Local indices in `Fin (d + 1)` of `O i` whose physical vertices belong to `T i ∩ T j`. -/
def sharedLocalIndices (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    (i j : I) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun a ↦ (O i a : V) ∈ T j

/-- Definitional formula for `sharedLocalIndices`. -/
theorem sharedLocalIndices_def (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    (i j : I) :
    sharedLocalIndices T O i j = Finset.univ.filter fun a ↦ (O i a : V) ∈ T j := by
  rfl

/-- Membership characterization for `sharedLocalIndices`. -/
@[simp, grind =]
theorem mem_sharedLocalIndices_iff (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) (i j : I) (a : Fin (d + 1)) :
    a ∈ sharedLocalIndices T O i j ↔ (O i a : V) ∈ T j := by
  simp [sharedLocalIndices_def]

/-- `sharedLocalIndices T O i j` has the same cardinality as `T i ∩ T j`. -/
@[simp]
theorem card_sharedLocalIndices (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    (i j : I) : (sharedLocalIndices T O i j).card = (T i ∩ T j).card := by
  refine Finset.card_bij (fun a _ ↦ (O i a).1)
    (fun a ha ↦ Finset.mem_inter.mpr ⟨(O i a).2, (mem_sharedLocalIndices_iff T O i j a).mp ha⟩)
    (fun _ _ _ _ h ↦ (O i).injective (Subtype.ext h)) ?_
  intro v hv
  rcases Finset.mem_inter.mp hv with ⟨hvi, hvj⟩
  exact ⟨(O i).symm ⟨v, hvi⟩, (mem_sharedLocalIndices_iff T O i j _).mpr (by simpa using hvj),
    by simp⟩

/-- The unique monotone local index embedding `Fin k ↪o Fin (d + 1)` parametrizing `T i ∩ T j`
inside `O i` when `(T i ∩ T j).card = k`. -/
def sharedLocalEmb (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    (i j : I) {k : ℕ} (hk : (T i ∩ T j).card = k) : Fin k ↪o Fin (d + 1) :=
  (sharedLocalIndices T O i j).orderEmbOfFin (by rw [card_sharedLocalIndices, hk])

/-- Definitional formula for `sharedLocalEmb`. -/
theorem sharedLocalEmb_def (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    (i j : I) {k : ℕ} (hk : (T i ∩ T j).card = k) :
    sharedLocalEmb T O i j hk =
      (sharedLocalIndices T O i j).orderEmbOfFin (by rw [card_sharedLocalIndices, hk]) := by
  rfl

/-- Every vertex parametrized by `sharedLocalEmb` belongs to `T j`. -/
@[simp]
theorem sharedLocalEmb_mem_right (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k) (r : Fin k) :
    (O i (sharedLocalEmb T O i j hk r) : V) ∈ T j := by
  have hmem := Finset.orderEmbOfFin_mem (sharedLocalIndices T O i j)
    (by rw [card_sharedLocalIndices, hk]) r
  change sharedLocalEmb T O i j hk r ∈ sharedLocalIndices T O i j at hmem
  exact (mem_sharedLocalIndices_iff _ _ _ _ _).mp hmem

/-- Every vertex parametrized by `sharedLocalEmb` lies in `T i ∩ T j`. -/
theorem sharedLocalEmb_mem_inter (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k) (r : Fin k) :
    (O i (sharedLocalEmb T O i j hk r) : V) ∈ T i ∩ T j :=
  Finset.mem_inter.mpr ⟨(O i _).2, sharedLocalEmb_mem_right T O hk r⟩

/-- Uniqueness of `sharedLocalEmb`: any order embedding `Fin k ↪o Fin (d + 1)` whose mapped
vertices under `O i` lie in `T j` equals `sharedLocalEmb T O i j hk`. -/
theorem sharedLocalEmb_unique (T : I → Finset V) (O : ∀ i : I, SimplexOrientation d (T i))
    {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k) (emb : Fin k ↪o Fin (d + 1))
    (hemb : ∀ r : Fin k, (O i (emb r) : V) ∈ T j) :
    emb = sharedLocalEmb T O i j hk :=
  Finset.orderEmbOfFin_unique' (by rw [card_sharedLocalIndices, hk])
    fun r ↦ (mem_sharedLocalIndices_iff T O i j (emb r)).mpr (hemb r)

/-- Image of `sharedLocalEmb` in `V` equals `T i ∩ T j`. -/
@[simp]
theorem image_sharedLocalEmb_vertex (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k) :
    Finset.univ.image (fun r : Fin k ↦ (O i (sharedLocalEmb T O i j hk r) : V)) = T i ∩ T j := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
  · rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact sharedLocalEmb_mem_inter T O hk r
  · rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦
        (sharedLocalEmb T O i j hk).injective ((O i).injective (Subtype.ext h)),
      Finset.card_univ, Fintype.card_fin, hk]

private lemma existsUnique_shared_index (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k)
    (r : Fin k) :
    ∃! s : Fin k,
      (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk) s) : V) =
        (O i (sharedLocalEmb T O i j hk r) : V) := by
  have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
  have hv : (O i (sharedLocalEmb T O i j hk r) : V) ∈ T j ∩ T i := by
    rw [Finset.inter_comm]; exact sharedLocalEmb_mem_inter T O hk r
  rw [← image_sharedLocalEmb_vertex T O hk', Finset.mem_image] at hv
  rcases hv with ⟨s, -, hs⟩
  exact ⟨s, hs, fun s' hs' ↦
    (sharedLocalEmb T O j i hk').injective ((O j).injective (Subtype.ext (hs'.trans hs.symm)))⟩

/-- Inter-element vertex permutation `Fin k ≃ Fin k` aligning the local monotone parametrizations
of `T i ∩ T j` in `O i` and `O j`. -/
noncomputable def sharedInterfaceEquiv (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k) :
    Fin k ≃ Fin k where
  toFun r := (existsUnique_shared_index T O hk r).choose
  invFun s := (existsUnique_shared_index T O (Finset.inter_comm (T i) (T j) ▸ hk) s).choose
  left_inv r := by
    have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
    have hs := (existsUnique_shared_index T O hk r).choose_spec.1
    have hr' := (existsUnique_shared_index T O hk'
      (existsUnique_shared_index T O hk r).choose).choose_spec.1
    exact (sharedLocalEmb T O i j hk).injective ((O i).injective (Subtype.ext (hr'.trans hs)))
  right_inv s := by
    have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
    have hr := (existsUnique_shared_index T O hk' s).choose_spec.1
    have hs' := (existsUnique_shared_index T O hk
      (existsUnique_shared_index T O hk' s).choose).choose_spec.1
    exact (sharedLocalEmb T O j i hk').injective ((O j).injective (Subtype.ext (hs'.trans hr)))

/-- Characteristic physical-vertex matching property of `sharedInterfaceEquiv`. -/
@[simp]
theorem sharedInterfaceEquiv_apply_vertex (T : I → Finset V)
    (O : ∀ i : I, SimplexOrientation d (T i)) {i j : I} {k : ℕ} (hk : (T i ∩ T j).card = k)
    (r : Fin k) :
    (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk)
        (sharedInterfaceEquiv T O hk r)) : V) =
      (O i (sharedLocalEmb T O i j hk r) : V) :=
  (existsUnique_shared_index T O hk r).choose_spec.1

/-- Under a consistent orientation, the monotone local index embeddings of `T i ∩ T j` in `O i`
and `O j` map identical local indices `r : Fin k` to the exact same physical vertex. -/
theorem IsConsistentOrientation.sharedLocalEmb_vertex_eq {T : I → Finset V}
    {O : ∀ i : I, SimplexOrientation d (T i)} (h : IsConsistentOrientation T O) {i j : I}
    {k : ℕ} (hk : (T i ∩ T j).card = k) (r : Fin k) :
    (O i (sharedLocalEmb T O i j hk r) : V) =
      (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk) r) : V) := by
  have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
  let _ : LinearOrder ↥(T i ∩ T j) :=
    LinearOrder.lift'
      (fun x : ↥(T i ∩ T j) ↦ (O i).symm ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)
      fun x y hxy ↦ Subtype.ext <| by simpa using congrArg (fun a ↦ ((O i a : T i) : V)) hxy
  let fi : Fin k → ↥(T i ∩ T j) :=
    fun r ↦ ⟨(O i (sharedLocalEmb T O i j hk r) : V), sharedLocalEmb_mem_inter T O hk r⟩
  let fj : Fin k → ↥(T i ∩ T j) :=
    fun r ↦ ⟨(O j (sharedLocalEmb T O j i hk' r) : V), by
      rw [Finset.inter_comm]; exact sharedLocalEmb_mem_inter T O hk' r⟩
  have hfi_mono : StrictMono fi := fun r₁ r₂ hr ↦ by
    change (O i).symm ⟨(O i (sharedLocalEmb T O i j hk r₁) : V), _⟩ <
      (O i).symm ⟨(O i (sharedLocalEmb T O i j hk r₂) : V), _⟩
    simpa [Subtype.ext_iff] using (sharedLocalEmb T O i j hk).strictMono hr
  have hfj_mono : StrictMono fj := fun r₁ r₂ hr ↦ by
    change (O i).symm ⟨(O j (sharedLocalEmb T O j i hk' r₁) : V), _⟩ <
      (O i).symm ⟨(O j (sharedLocalEmb T O j i hk' r₂) : V), _⟩
    have hmem1 := sharedLocalEmb_mem_inter T O hk' r₁
    have hmem2 := sharedLocalEmb_mem_inter T O hk' r₂
    rw [Finset.inter_comm] at hmem1 hmem2
    rw [h i j _ _ (Finset.mem_inter.mp hmem1).1 (Finset.mem_inter.mp hmem2).1
      (Finset.mem_inter.mp hmem1).2 (Finset.mem_inter.mp hmem2).2]
    simpa [Subtype.ext_iff] using (sharedLocalEmb T O j i hk').strictMono hr
  have hcardU : (Finset.univ : Finset ↥(T i ∩ T j)).card = k := by
    rw [Finset.card_univ, Fintype.card_coe, hk]
  exact congrArg Subtype.val (congrFun ((Finset.orderEmbOfFin_unique hcardU
    (fun _ ↦ Finset.mem_univ _) hfi_mono).trans (Finset.orderEmbOfFin_unique hcardU
      (fun _ ↦ Finset.mem_univ _) hfj_mono).symm) r)

/-- Under a consistent orientation, the inter-element interface permutation on `T i ∩ T j` is the
identity `Equiv.refl (Fin k)`. -/
theorem IsConsistentOrientation.sharedInterfaceEquiv_eq_refl {T : I → Finset V}
    {O : ∀ i : I, SimplexOrientation d (T i)} (h : IsConsistentOrientation T O) {i j : I}
    {k : ℕ} (hk : (T i ∩ T j).card = k) :
    sharedInterfaceEquiv T O hk = Equiv.refl (Fin k) := by
  apply Equiv.ext
  intro r
  have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
  exact (sharedLocalEmb T O j i hk').injective ((O j).injective (Subtype.ext
    ((sharedInterfaceEquiv_apply_vertex T O hk r).trans (h.sharedLocalEmb_vertex_eq hk r))))

/-- Consistency characterization via physical-vertex agreement of `sharedLocalEmb`. -/
theorem isConsistentOrientation_iff_sharedLocalEmb_vertex_eq {T : I → Finset V}
    {O : ∀ i : I, SimplexOrientation d (T i)} :
    IsConsistentOrientation T O ↔
      ∀ (i j : I) (k : ℕ) (hk : (T i ∩ T j).card = k) (r : Fin k),
        (O i (sharedLocalEmb T O i j hk r) : V) =
          (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk) r) : V) := by
  refine ⟨fun h i j k hk r ↦ h.sharedLocalEmb_vertex_eq hk r, fun h i j u v hu hv hu' hv' ↦ ?_⟩
  set k := (T i ∩ T j).card
  have hk : (T i ∩ T j).card = k := rfl
  have hk' : (T j ∩ T i).card = k := Finset.inter_comm (T i) (T j) ▸ hk
  have hu_im : u ∈ Finset.univ.image (fun r : Fin k ↦ (O i (sharedLocalEmb T O i j hk r) : V)) :=
    by rw [image_sharedLocalEmb_vertex]; exact Finset.mem_inter.mpr ⟨hu, hu'⟩
  have hv_im : v ∈ Finset.univ.image (fun r : Fin k ↦ (O i (sharedLocalEmb T O i j hk r) : V)) :=
    by rw [image_sharedLocalEmb_vertex]; exact Finset.mem_inter.mpr ⟨hv, hv'⟩
  rcases Finset.mem_image.mp hu_im with ⟨ru, -, hru⟩
  rcases Finset.mem_image.mp hv_im with ⟨rv, -, hrv⟩
  have hru_j : (O j (sharedLocalEmb T O j i hk' ru) : V) = u := (h i j k hk ru).symm.trans hru
  have hrv_j : (O j (sharedLocalEmb T O j i hk' rv) : V) = v := (h i j k hk rv).symm.trans hrv
  rw [(O i).symm_apply_eq.mpr (Subtype.ext hru.symm),
    (O i).symm_apply_eq.mpr (Subtype.ext hrv.symm),
    (O j).symm_apply_eq.mpr (Subtype.ext hru_j.symm),
    (O j).symm_apply_eq.mpr (Subtype.ext hrv_j.symm),
    (sharedLocalEmb T O i j hk).lt_iff_lt, (sharedLocalEmb T O j i hk').lt_iff_lt]

/-- On a shared edge `(T i ∩ T j).card = 2` under a consistent tetrahedral orientation, the
monotone edge embeddings `Fin 2 ↪o Fin 4` agree vertex-by-vertex. -/
theorem IsConsistentOrientation.sharedEdge_vertex_eq {T : I → Finset V}
    {O : ∀ i : I, TetraOrientation (T i)} (h : IsConsistentOrientation T O) {i j : I}
    (hk : (T i ∩ T j).card = 2) (r : Fin 2) :
    (O i (sharedLocalEmb T O i j hk r) : V) =
      (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk) r) : V) :=
  h.sharedLocalEmb_vertex_eq hk r

/-- On a shared face `(T i ∩ T j).card = 3` under a consistent tetrahedral orientation, the
monotone face embeddings `Fin 3 ↪o Fin 4` agree vertex-by-vertex. -/
theorem IsConsistentOrientation.sharedFace_vertex_eq {T : I → Finset V}
    {O : ∀ i : I, TetraOrientation (T i)} (h : IsConsistentOrientation T O) {i j : I}
    (hk : (T i ∩ T j).card = 3) (r : Fin 3) :
    (O i (sharedLocalEmb T O i j hk r) : V) =
      (O j (sharedLocalEmb T O j i (Finset.inter_comm (T i) (T j) ▸ hk) r) : V) :=
  h.sharedLocalEmb_vertex_eq hk r

/-- Under a consistent tetrahedral orientation, the shared-edge permutation `Fin 2 ≃ Fin 2` is
`Equiv.refl (Fin 2)`. -/
theorem IsConsistentOrientation.sharedEdgeEquiv_eq_refl {T : I → Finset V}
    {O : ∀ i : I, TetraOrientation (T i)} (h : IsConsistentOrientation T O) {i j : I}
    (hk : (T i ∩ T j).card = 2) : sharedInterfaceEquiv T O hk = Equiv.refl (Fin 2) :=
  h.sharedInterfaceEquiv_eq_refl hk

/-- Under a consistent tetrahedral orientation, the shared-face permutation `Fin 3 ≃ Fin 3` is
`Equiv.refl (Fin 3)`. -/
theorem IsConsistentOrientation.sharedFaceEquiv_eq_refl {T : I → Finset V}
    {O : ∀ i : I, TetraOrientation (T i)} (h : IsConsistentOrientation T O) {i j : I}
    (hk : (T i ∩ T j).card = 3) : sharedInterfaceEquiv T O hk = Equiv.refl (Fin 3) :=
  h.sharedInterfaceEquiv_eq_refl hk

end SharedInterface

end MeshConsistency

/-! ### 3. Total-Order Orientation and Stability -/

section TotalOrderOrientation

/-- Orientation of a `(d + 1)`-element finset `T` in any `[LinearOrder V]`, sorting `T` in
strictly ascending `<`-order via `Finset.orderIsoOfFin`. -/
def totalOrderOrientation {V : Type*} [LinearOrder V] {d : ℕ} (T : Finset V)
    (hcard : T.card = d + 1) : SimplexOrientation d T :=
  (T.orderIsoOfFin hcard).toEquiv

/-- Definitional formula for `totalOrderOrientation`. -/
theorem totalOrderOrientation_def {V : Type*} [LinearOrder V] {d : ℕ} (T : Finset V)
    (hcard : T.card = d + 1) :
    totalOrderOrientation T hcard = (T.orderIsoOfFin hcard).toEquiv := by
  rfl

/-- Applying `totalOrderOrientation` yields the `a`-th smallest vertex of `T`. -/
@[simp, grind =]
theorem totalOrderOrientation_apply {V : Type*} [LinearOrder V] {d : ℕ} (T : Finset V)
    (hcard : T.card = d + 1) (a : Fin (d + 1)) :
    (totalOrderOrientation T hcard a : V) = T.orderEmbOfFin hcard a := by
  rfl

/-- Local index comparison under `totalOrderOrientation` coincides with the ambient global linear
order `u < v`. -/
@[simp, grind =]
theorem totalOrderOrientation_symm_lt_iff {V : Type*} [LinearOrder V] {d : ℕ}
    (T : Finset V) (hcard : T.card = d + 1) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    (totalOrderOrientation T hcard).symm ⟨u, hu⟩ <
      (totalOrderOrientation T hcard).symm ⟨v, hv⟩ ↔ u < v :=
  (T.orderIsoOfFin hcard).symm.lt_iff_lt

/-- The ordered vertex tuple of `totalOrderOrientation T hcard` is strictly increasing. -/
theorem strictMono_orientationTuple_totalOrderOrientation {V : Type*} [LinearOrder V] {d : ℕ}
    (T : Finset V) (hcard : T.card = d + 1) :
    StrictMono (orientationTuple (totalOrderOrientation T hcard)) :=
  (T.orderEmbOfFin hcard).strictMono

/-- Any linear order on `V` induces a globally consistent orientation on every mesh
`T : I → Finset V` of `(d + 1)`-element simplices (in particular, `d = 3` tetrahedra). -/
theorem totalOrderOrientation_isConsistent {I V : Type*} [LinearOrder V] {d : ℕ}
    (T : I → Finset V) (hcard : ∀ i, (T i).card = d + 1) :
    IsConsistentOrientation T (fun i ↦ totalOrderOrientation (T i) (hcard i)) := by
  intro i j u v hu hv hu' hv'; simp

/-- Any submesh or restricted cell `T' = T` preserves the ordered vertex tuple of
`totalOrderOrientation`. -/
theorem orientationTuple_totalOrderOrientation_eq_of_eq {V : Type*} [LinearOrder V] {d : ℕ}
    {T₁ T₂ : Finset V} (heq : T₁ = T₂) (h₁ : T₁.card = d + 1) (h₂ : T₂.card = d + 1) :
    orientationTuple (totalOrderOrientation T₁ h₁) =
      orientationTuple (totalOrderOrientation T₂ h₂) := by
  subst heq; rfl

/-- Global consistency of `totalOrderOrientation` on any restricted submesh `I' → I`. -/
theorem totalOrderOrientation_comp_isConsistent {I I' V : Type*} [LinearOrder V] {d : ℕ}
    (T : I → Finset V) (hcard : ∀ i, (T i).card = d + 1) (f : I' → I) :
    IsConsistentOrientation (fun i' ↦ T (f i'))
      (fun i' ↦ totalOrderOrientation (T (f i')) (hcard (f i'))) :=
  (totalOrderOrientation_isConsistent T hcard).comp f

/-- An order-preserving vertex embedding `φ : V ↪o W` commutes with `orientationTuple` of
`totalOrderOrientation`. -/
theorem orientationTuple_totalOrderOrientation_map_orderEmbedding {V W : Type*} [LinearOrder V]
    [LinearOrder W] {d : ℕ} (T : Finset V) (hcard : T.card = d + 1) (φ : V ↪o W)
    (hcard' : (T.map φ.toEmbedding).card = d + 1) :
    orientationTuple (totalOrderOrientation (T.map φ.toEmbedding) hcard') =
      φ ∘ orientationTuple (totalOrderOrientation T hcard) := by
  have hemb :
      (fun a ↦ φ (orientationTuple (totalOrderOrientation T hcard) a)) =
        (T.map φ.toEmbedding).orderEmbOfFin hcard' :=
    Finset.orderEmbOfFin_unique hcard'
      (fun a ↦ Finset.mem_map_of_mem φ.toEmbedding (orientationTuple_mem _ a))
      (φ.strictMono.comp (strictMono_orientationTuple_totalOrderOrientation T hcard))
  ext a; exact congrFun hemb.symm a

/-- Re-indexing vertices via a bijection `σ : V ≃ W` that reverses `u < v` flips their relative
local ordering under `totalOrderOrientation`. -/
theorem totalOrderOrientation_symm_lt_flip_of_reversing_pair {V W : Type*} [LinearOrder V]
    [LinearOrder W] {d : ℕ} (T : Finset V) (hcard : T.card = d + 1) (σ : V ≃ W)
    (hcard' : (T.map σ.toEmbedding).card = d + 1) {u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (huv : u < v) (hrev : σ v < σ u) :
    (totalOrderOrientation T hcard).symm ⟨u, hu⟩ <
        (totalOrderOrientation T hcard).symm ⟨v, hv⟩ ∧
      (totalOrderOrientation (T.map σ.toEmbedding) hcard').symm
          ⟨σ v, Finset.mem_map_of_mem σ.toEmbedding hv⟩ <
        (totalOrderOrientation (T.map σ.toEmbedding) hcard').symm
          ⟨σ u, Finset.mem_map_of_mem σ.toEmbedding hu⟩ :=
  ⟨(totalOrderOrientation_symm_lt_iff T hcard hu hv).mpr huv,
    (totalOrderOrientation_symm_lt_iff (T.map σ.toEmbedding) hcard' _ _).mpr hrev⟩

/-- **Vertex-deletion re-indexing witness**: deleting vertex `0` from `Fin 5` and re-indexing the
surviving four vertices `{1, 2, 3, 4}` into `Fin 4` via a non-monotone renumbering flips the
relative `totalOrderOrientation` ordering of vertices `1` and `2` in the tetrahedron. -/
theorem exists_reindex_after_vertex_deletion_flips_totalOrderOrientation :
    ∃ (T : Finset (Fin 5)) (hT : T.card = 4)
      (reidx : ↥T ≃ Fin 4) (hT' : (T.attach.map reidx.toEmbedding).card = 4)
      (u v : Fin 5) (hu : u ∈ T) (hv : v ∈ T),
      (totalOrderOrientation T hT).symm ⟨u, hu⟩ <
          (totalOrderOrientation T hT).symm ⟨v, hv⟩ ∧
        (totalOrderOrientation (T.attach.map reidx.toEmbedding) hT').symm
            ⟨reidx ⟨v, hv⟩, Finset.mem_map_of_mem reidx.toEmbedding (Finset.mem_attach T ⟨v, hv⟩)⟩ <
          (totalOrderOrientation (T.attach.map reidx.toEmbedding) hT').symm
            ⟨reidx ⟨u, hu⟩, Finset.mem_map_of_mem reidx.toEmbedding
              (Finset.mem_attach T ⟨u, hu⟩)⟩ := by
  let T : Finset (Fin 5) := ({0}ᶜ : Finset (Fin 5))
  have hT : T.card = 4 := by decide
  let invF : Fin 4 → ↥T :=
    ![⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  have hinv_inj : Function.Injective invF := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (congrArg Subtype.val hab) (by decide)
  let reidx : ↥T ≃ Fin 4 :=
    (Equiv.ofBijective invF ((Fintype.bijective_iff_injective_and_card invF).mpr
      ⟨hinv_inj, by simp [hT]⟩)).symm
  have hT' : (T.attach.map reidx.toEmbedding).card = 4 := by
    rw [Finset.card_map, Finset.card_attach, hT]
  have h1 : (1 : Fin 5) ∈ T := by decide
  have h2 : (2 : Fin 5) ∈ T := by decide
  have hr1 : reidx ⟨1, h1⟩ = 1 :=
    (Equiv.ofBijective invF _).symm_apply_eq.mpr (Subtype.ext rfl)
  have hr2 : reidx ⟨2, h2⟩ = 0 :=
    (Equiv.ofBijective invF _).symm_apply_eq.mpr (Subtype.ext rfl)
  refine ⟨T, hT, reidx, hT', 1, 2, h1, h2, ?_, ?_⟩
  · rw [totalOrderOrientation_symm_lt_iff]; decide
  · rw [totalOrderOrientation_symm_lt_iff, hr1, hr2]; decide

end TotalOrderOrientation

/-! ### 4. Coordinate Lexicographical Ordering and Translation Invariance -/

section CoordLex

/-- Coordinate lexicographical strict relation on `EuclideanSpace ℝ (Fin 3)`:
`u < v` iff `u 0 < v 0`, or `u 0 = v 0 ∧ u 1 < v 1`, or `u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 < v 2`. -/
def coordLexLt (u v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 < v 1) ∨ (u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 < v 2)

/-- Definitional formula for `coordLexLt`. -/
theorem coordLexLt_def (u v : EuclideanSpace ℝ (Fin 3)) :
    coordLexLt u v =
      (u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 < v 1) ∨ (u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 < v 2)) := by
  rfl

/-- Coordinate lexicographical non-strict relation on `EuclideanSpace ℝ (Fin 3)`. -/
def coordLexLe (u v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  coordLexLt u v ∨ u = v

/-- Definitional formula for `coordLexLe`. -/
theorem coordLexLe_def (u v : EuclideanSpace ℝ (Fin 3)) :
    coordLexLe u v = (coordLexLt u v ∨ u = v) := by
  rfl

/-- Bridge identifying `coordLexLt u v` with `Pi.Lex (· < ·) (· < ·) u.ofLp v.ofLp`. -/
theorem coordLexLt_iff_piLex (u v : EuclideanSpace ℝ (Fin 3)) :
    coordLexLt u v ↔ Pi.Lex (· < ·) (· < ·) u.ofLp v.ofLp := by
  rw [Pi.Lex]
  constructor
  · rintro (h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, fun j hj ↦ by omega, h0⟩
    · refine ⟨1, fun j hj ↦ ?_, h1⟩
      have : j = 0 := by omega
      subst this; exact h0
    · refine ⟨2, fun j hj ↦ ?_, h2⟩
      fin_cases j <;> simp_all
  · rintro ⟨i, hi, hlt⟩
    fin_cases i
    · exact Or.inl hlt
    · exact Or.inr (Or.inl ⟨hi 0 (by decide), hlt⟩)
    · exact Or.inr (Or.inr ⟨hi 0 (by decide), hi 1 (by decide), hlt⟩)

/-- Irreflexivity of `coordLexLt`. -/
theorem coordLexLt_irrefl (u : EuclideanSpace ℝ (Fin 3)) : ¬ coordLexLt u u := by
  rintro (h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩) <;> exact lt_irrefl _ ‹_›

/-- Transitivity of `coordLexLt`. -/
theorem coordLexLt_trans {u v w : EuclideanSpace ℝ (Fin 3)}
    (huv : coordLexLt u v) (hvw : coordLexLt v w) : coordLexLt u w := by
  rw [coordLexLt_iff_piLex] at huv hvw ⊢
  exact (Pi.Lex.isStrictOrder (β := fun _ : Fin 3 ↦ ℝ)).trans _ _ _ huv hvw

/-- Asymmetry of `coordLexLt`. -/
theorem coordLexLt_asymm {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : coordLexLt u v) : ¬ coordLexLt v u :=
  fun hvu ↦ coordLexLt_irrefl u (coordLexLt_trans huv hvu)

/-- Trichotomy of `coordLexLt`. -/
theorem coordLexLt_trichotomous (u v : EuclideanSpace ℝ (Fin 3)) :
    coordLexLt u v ∨ u = v ∨ coordLexLt v u := by
  rcases lt_trichotomy (u 0) (v 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (u 1) (v 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr (Or.inl ⟨h0, h1⟩))
    · rcases lt_trichotomy (u 2) (v 2) with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inr ⟨h0, h1, h2⟩))
      · refine Or.inr (Or.inl ?_); ext i; fin_cases i <;> assumption
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0.symm, h1.symm, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.symm, h1⟩)))
  · exact Or.inr (Or.inr (Or.inl h0))

/-- `coordLexLt` is a strict total order on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
instance instIsStrictTotalOrderCoordLexLt :
    IsStrictTotalOrder (EuclideanSpace ℝ (Fin 3)) coordLexLt where
  irrefl := coordLexLt_irrefl
  trans _ _ _ := coordLexLt_trans
  trichotomous a b h1 h2 := (coordLexLt_trichotomous a b).resolve_left h1 |>.resolve_right h2

/-- Type synonym of `EuclideanSpace ℝ (Fin 3)` equipped with the coordinate lexicographical
`LinearOrder`. -/
@[ext]
structure CoordLex3 where
  /-- Constructor wrapping a point of `EuclideanSpace ℝ (Fin 3)` into `CoordLex3`. -/
  ofEuclidean ::
  /-- Underlying point in `EuclideanSpace ℝ (Fin 3)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin 3)

/-- Inhabited instance on `CoordLex3` via the origin. -/
instance instInhabitedCoordLex3 : Inhabited CoordLex3 :=
  ⟨CoordLex3.ofEuclidean 0⟩

/-- Unwrapping `CoordLex3.ofEuclidean u` yields `u`. -/
@[simp]
theorem CoordLex3.toEuclidean_ofEuclidean (u : EuclideanSpace ℝ (Fin 3)) :
    (CoordLex3.ofEuclidean u).toEuclidean = u := rfl

/-- Wrapping `x.toEuclidean` yields `x`. -/
@[simp]
theorem CoordLex3.ofEuclidean_toEuclidean (x : CoordLex3) :
    CoordLex3.ofEuclidean x.toEuclidean = x := rfl

/-- Canonical bijection between `EuclideanSpace ℝ (Fin 3)` and `CoordLex3`. -/
@[expose]
def equivCoordLex3 : EuclideanSpace ℝ (Fin 3) ≃ CoordLex3 where
  toFun := CoordLex3.ofEuclidean
  invFun := CoordLex3.toEuclidean
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `equivCoordLex3`. -/
@[simp, grind =]
theorem equivCoordLex3_apply (u : EuclideanSpace ℝ (Fin 3)) :
    equivCoordLex3 u = CoordLex3.ofEuclidean u := rfl

/-- Inverse evaluation of `equivCoordLex3`. -/
@[simp, grind =]
theorem equivCoordLex3_symm_apply (x : CoordLex3) :
    equivCoordLex3.symm x = x.toEuclidean := rfl

/-- Coordinate lexicographical `LinearOrder` on `CoordLex3`. -/
noncomputable instance instLinearOrderCoordLex3 : LinearOrder CoordLex3 where
  le x y := coordLexLe x.toEuclidean y.toEuclidean
  lt x y := coordLexLt x.toEuclidean y.toEuclidean
  le_refl _ := by rw [coordLexLe_def]; exact Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    rw [coordLexLe_def] at hxy hyz ⊢
    rcases hxy with h1 | heq
    · rcases hyz with h2 | heq
      · exact Or.inl (coordLexLt_trans h1 h2)
      · exact Or.inl (heq ▸ h1)
    · exact (CoordLex3.ext heq) ▸ hyz
  lt_iff_le_not_ge x y := by
    rw [coordLexLe_def, coordLexLe_def]
    refine ⟨fun h ↦ ⟨Or.inl h, fun h' ↦ ?_⟩,
      fun ⟨hxy, hvu⟩ ↦ hxy.resolve_right fun heq ↦ hvu (heq ▸ Or.inr rfl)⟩
    rcases h' with hlt | heq
    · exact coordLexLt_asymm h hlt
    · exact coordLexLt_irrefl _ (heq ▸ h)
  le_antisymm _ _ hxy hyx := by
    rw [coordLexLe_def] at hxy hyx
    refine CoordLex3.ext ?_
    rcases hxy with h1 | heq
    · rcases hyx with h2 | heq
      · exact False.elim (coordLexLt_asymm h1 h2)
      · exact heq.symm
    · exact heq
  le_total x y := by
    rw [coordLexLe_def, coordLexLe_def]
    rcases coordLexLt_trichotomous x.toEuclidean y.toEuclidean with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

/-- Characterization of `<` on `CoordLex3` via `coordLexLt`. -/
@[simp, grind =]
theorem CoordLex3.lt_iff_coordLexLt {x y : CoordLex3} :
    x < y ↔ coordLexLt x.toEuclidean y.toEuclidean := Iff.rfl

/-- Characterization of `≤` on `CoordLex3` via `coordLexLe`. -/
@[simp, grind =]
theorem CoordLex3.le_iff_coordLexLe {x y : CoordLex3} :
    x ≤ y ↔ coordLexLe x.toEuclidean y.toEuclidean := Iff.rfl

/-- Strict right-translation invariance of `coordLexLt`. -/
@[simp]
theorem coordLexLt_add_right_iff (u v w : EuclideanSpace ℝ (Fin 3)) :
    coordLexLt (u + w) (v + w) ↔ coordLexLt u v := by
  simp [coordLexLt_def]

/-- Strict left-translation invariance of `coordLexLt`. -/
@[simp]
theorem coordLexLt_add_left_iff (u v w : EuclideanSpace ℝ (Fin 3)) :
    coordLexLt (w + u) (w + v) ↔ coordLexLt u v := by
  simp [coordLexLt_def]

/-- Right-translation invariance of `coordLexLe`. -/
@[simp]
theorem coordLexLe_add_right_iff (u v w : EuclideanSpace ℝ (Fin 3)) :
    coordLexLe (u + w) (v + w) ↔ coordLexLe u v := by
  simp [coordLexLe_def]

/-- Left-translation invariance of `coordLexLe`. -/
@[simp]
theorem coordLexLe_add_left_iff (u v w : EuclideanSpace ℝ (Fin 3)) :
    coordLexLe (w + u) (w + v) ↔ coordLexLe u v := by
  simp [coordLexLe_def]

/-- Canonical coordinate-lexicographical tetrahedral orientation of a `4`-vertex subset
`T : Finset (EuclideanSpace ℝ (Fin 3))`, sorting its vertices in strictly ascending `coordLexLt`
order. -/
noncomputable def coordLexOrientation (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hcard : T.card = 4) : TetraOrientation T :=
  (totalOrderOrientation (T.map equivCoordLex3.toEmbedding) (by simpa using hcard)).trans
    { toFun := fun x ↦ ⟨x.1.toEuclidean, by
        rcases Finset.mem_map.mp x.2 with ⟨a, ha, hax⟩
        simpa [← hax] using ha⟩
      invFun := fun y ↦ ⟨equivCoordLex3 y.1, Finset.mem_map_of_mem equivCoordLex3.toEmbedding y.2⟩
      left_inv := fun _ ↦ Subtype.ext (CoordLex3.ofEuclidean_toEuclidean _)
      right_inv := fun _ ↦ Subtype.ext (CoordLex3.toEuclidean_ofEuclidean _) }

/-- Local index comparison under `coordLexOrientation` coincides with `coordLexLt`. -/
@[simp, grind =]
theorem coordLexOrientation_symm_lt_iff (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hcard : T.card = 4) {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ T) (hv : v ∈ T) :
    (coordLexOrientation T hcard).symm ⟨u, hu⟩ <
      (coordLexOrientation T hcard).symm ⟨v, hv⟩ ↔ coordLexLt u v :=
  totalOrderOrientation_symm_lt_iff (T.map equivCoordLex3.toEmbedding) (by simpa using hcard)
    (Finset.mem_map_of_mem equivCoordLex3.toEmbedding hu)
    (Finset.mem_map_of_mem equivCoordLex3.toEmbedding hv)

/-- The ordered vertex tuple `(v_0, v_1, v_2, v_3)` induced by `coordLexOrientation` is strictly
increasing with respect to `coordLexLt`. -/
theorem coordLexOrientation_strictMono_lt (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hcard : T.card = 4) {a b : Fin 4} (hab : a < b) :
    coordLexLt (orientationTuple (coordLexOrientation T hcard) a)
      (orientationTuple (coordLexOrientation T hcard) b) := by
  rw [← coordLexOrientation_symm_lt_iff T hcard (orientationTuple_mem _ a)
    (orientationTuple_mem _ b)]
  simpa using hab

/-- Uniqueness of the `coordLexLt`-increasing enumeration of a `4`-vertex tetrahedron `T`. -/
theorem orientationTuple_coordLexOrientation_unique (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hcard : T.card = 4) {f : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hfmem : ∀ a, f a ∈ T)
    (hfmono : ∀ ⦃a b : Fin 4⦄, a < b → coordLexLt (f a) (f b)) :
    f = orientationTuple (coordLexOrientation T hcard) := by
  let fLex : Fin 4 → CoordLex3 := fun a ↦ equivCoordLex3 (f a)
  have heq : fLex = (T.map equivCoordLex3.toEmbedding).orderEmbOfFin (by simpa using hcard) :=
    Finset.orderEmbOfFin_unique (by simpa using hcard)
      (fun a ↦ Finset.mem_map_of_mem equivCoordLex3.toEmbedding (hfmem a)) fun _ _ hab ↦ hfmono hab
  ext a i
  have ha := congrArg CoordLex3.toEuclidean (congrFun heq a)
  simpa [fLex, coordLexOrientation] using congrArg (fun u ↦ u i) ha

/-- **Coordinate lexicographical global consistency**: `coordLexOrientation` induces a globally
consistent orientation on every tetrahedral mesh `T : I → Finset (EuclideanSpace ℝ (Fin 3))`. -/
theorem coordLexOrientation_isConsistent {I : Type*}
    (T : I → Finset (EuclideanSpace ℝ (Fin 3))) (hcard : ∀ i, (T i).card = 4) :
    IsConsistentOrientation T (fun i ↦ coordLexOrientation (T i) (hcard i)) := by
  intro i j u v hu hv hu' hv'; simp

/-- **Strict right-translation invariance of `coordLexOrientation`**: translating `T` by `+ w`
maps its `coordLexOrientation` tuple `(v_0, v_1, v_2, v_3)` to
`(v_0 + w, v_1 + w, v_2 + w, v_3 + w)`. -/
theorem orientationTuple_coordLexOrientation_map_add_right
    (T : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : T.card = 4)
    (w : EuclideanSpace ℝ (Fin 3)) (hcard' : (T.map (Equiv.addRight w).toEmbedding).card = 4)
    (a : Fin 4) :
    orientationTuple (coordLexOrientation (T.map (Equiv.addRight w).toEmbedding) hcard') a =
      orientationTuple (coordLexOrientation T hcard) a + w := by
  have heq : (fun b ↦ orientationTuple (coordLexOrientation T hcard) b + w) =
      orientationTuple (coordLexOrientation (T.map (Equiv.addRight w).toEmbedding) hcard') :=
    orientationTuple_coordLexOrientation_unique _ hcard'
      (fun b ↦ Finset.mem_map_of_mem (Equiv.addRight w).toEmbedding (orientationTuple_mem _ b))
      fun _ _ hb ↦ (coordLexLt_add_right_iff _ _ w).mpr
        (coordLexOrientation_strictMono_lt T hcard hb)
  exact congrFun heq.symm a

/-- **Strict left-translation invariance of `coordLexOrientation`**: translating `T` by `w + ·`
maps its `coordLexOrientation` tuple `(v_0, v_1, v_2, v_3)` to
`(w + v_0, w + v_1, w + v_2, w + v_3)`. -/
theorem orientationTuple_coordLexOrientation_map_add_left
    (T : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : T.card = 4)
    (w : EuclideanSpace ℝ (Fin 3)) (hcard' : (T.map (Equiv.addLeft w).toEmbedding).card = 4)
    (a : Fin 4) :
    orientationTuple (coordLexOrientation (T.map (Equiv.addLeft w).toEmbedding) hcard') a =
      w + orientationTuple (coordLexOrientation T hcard) a := by
  have heq : (fun b ↦ w + orientationTuple (coordLexOrientation T hcard) b) =
      orientationTuple (coordLexOrientation (T.map (Equiv.addLeft w).toEmbedding) hcard') :=
    orientationTuple_coordLexOrientation_unique _ hcard'
      (fun b ↦ Finset.mem_map_of_mem (Equiv.addLeft w).toEmbedding (orientationTuple_mem _ b))
      fun _ _ hb ↦ (coordLexLt_add_left_iff _ _ w).mpr
        (coordLexOrientation_strictMono_lt T hcard hb)
  exact congrFun heq.symm a

/-- Translation invariance of `coordLexOrientation` via membership characterization
`∀ y, y ∈ T' ↔ ∃ x ∈ T, x + w = y` (covering `Finset.image (· + w) T` without `DecidableEq`). -/
theorem orientationTuple_coordLexOrientation_translate
    (T T' : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : T.card = 4) (hcard' : T'.card = 4)
    (w : EuclideanSpace ℝ (Fin 3)) (htrans : ∀ y, y ∈ T' ↔ ∃ x ∈ T, x + w = y) (a : Fin 4) :
    orientationTuple (coordLexOrientation T' hcard') a =
      orientationTuple (coordLexOrientation T hcard) a + w := by
  have heq : T' = T.map (Equiv.addRight w).toEmbedding := by
    ext y; rw [htrans, Finset.mem_map]; rfl
  subst heq
  exact orientationTuple_coordLexOrientation_map_add_right T hcard w hcard' a

end CoordLex

/-! ### 5. Concrete Geometric Positive and Negative Witnesses -/

section GeometricWitnesses

/-- Every oriented tetrahedron `O : Fin 4 → EuclideanSpace ℝ (Fin 3)` with nonzero Jacobian
determinant is affinely independent. -/
theorem affineIndependent_of_tetraJacobianDet_ne_zero (O : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hdet : tetraJacobianDet O ≠ 0) : AffineIndependent ℝ O := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ O 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toLin b b (tetraJacobianMatrix O)
  have hne : LinearMap.det f ≠ 0 := by rwa [LinearMap.det_toLin]
  have hker : LinearMap.ker f = ⊥ :=
    not_ne_iff.mp (LinearMap.det_eq_zero_iff_ker_ne_bot.not.mp hne)
  have heq : (fun j : Fin 3 ↦ O (finSuccAboveEquiv (0 : Fin 4) j) -ᵥ O 0) =
      fun j : Fin 3 ↦ f (b j) := by
    ext j i
    rw [show f (b j) = ∑ k : Fin 3, tetraJacobianMatrix O k j • b k from
      Matrix.toLin_self b b (tetraJacobianMatrix O) j]
    simp [b, EuclideanSpace.basisFun_apply, finSuccAboveEquiv_apply, vsub_eq_sub, Pi.single_apply]
  rw [Function.comp_def, heq]
  exact b.linearIndependent.map' f hker

/-- Ordered vertices `((0,0,0), (1,0,0), (0,1,0), (0,0,1))` of the positive mirror tetrahedron. -/
@[expose]
noncomputable def mirrorPosVec : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]

/-- Ordered vertices `((0,0,0), (1,0,0), (0,1,0), (0,0,-1))` of the negative mirror tetrahedron. -/
@[expose]
noncomputable def mirrorNegVec : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 (-1)]

/-- Jacobian determinant of `mirrorPosVec` equals `1`. -/
@[simp]
theorem tetraJacobianDet_mirrorPosVec : tetraJacobianDet mirrorPosVec = 1 := by
  rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [mirrorPosVec]

/-- Jacobian determinant of `mirrorNegVec` equals `-1`. -/
@[simp]
theorem tetraJacobianDet_mirrorNegVec : tetraJacobianDet mirrorNegVec = -1 := by
  rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [mirrorNegVec]

/-- Unit reference tetrahedron vertex set `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}`. -/
@[expose]
noncomputable def mirrorPosTet : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.map ⟨mirrorPosVec,
    (affineIndependent_of_tetraJacobianDet_ne_zero _ (by simp)).injective⟩

/-- Mirror tetrahedron vertex set `{(0,0,0), (1,0,0), (0,1,0), (0,0,-1)}` sharing the face
`{(0,0,0), (1,0,0), (0,1,0)}` with `mirrorPosTet`. -/
@[expose]
noncomputable def mirrorNegTet : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.map ⟨mirrorNegVec,
    (affineIndependent_of_tetraJacobianDet_ne_zero _ (by simp)).injective⟩

/-- `mirrorPosTet` has cardinality `4`. -/
@[simp]
theorem mirrorPosTet_card : mirrorPosTet.card = 4 := by
  simp [mirrorPosTet]

/-- `mirrorNegTet` has cardinality `4`. -/
@[simp]
theorem mirrorNegTet_card : mirrorNegTet.card = 4 := by
  simp [mirrorNegTet]

/-- `mirrorPosTet` and `mirrorNegTet` share the `3`-vertex face `{(0,0,0), (1,0,0), (0,1,0)}`. -/
theorem mem_mirrorPosTet_and_mem_mirrorNegTet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (x ∈ mirrorPosTet ∧ x ∈ mirrorNegTet) ↔
      x = 0 ∨ x = EuclideanSpace.single 0 1 ∨ x = EuclideanSpace.single 1 1 := by
  constructor
  · rintro ⟨hp, hn⟩
    rw [mirrorPosTet, Finset.mem_map] at hp
    rw [mirrorNegTet, Finset.mem_map] at hn
    rcases hp with ⟨a, -, rfl⟩
    rcases hn with ⟨b, -, hb⟩
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    all_goals
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (exfalso
         have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hb
         have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hb
         have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hb
         simp [mirrorPosVec, mirrorNegVec, hne] at h0 h1 h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩⟩
    · exact ⟨Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩⟩
    · exact ⟨Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩⟩

/-- Shared-face cardinality `(mirrorPosTet ∩ mirrorNegTet).card = 3`. -/
@[simp]
theorem mirrorPosTet_inter_mirrorNegTet_card [DecidableEq (EuclideanSpace ℝ (Fin 3))] :
    (mirrorPosTet ∩ mirrorNegTet).card = 3 := by
  have heq : mirrorPosTet ∩ mirrorNegTet =
      {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} := by
    ext x
    rw [Finset.mem_inter, mem_mirrorPosTet_and_mem_mirrorNegTet_iff]
    simp
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h
    rw [Finset.mem_singleton] at h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    simp at h0
  · intro h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h; simp at h0
    · have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h; simp at h1

/-- **Positive shared-face mirror witness**: on the two mirror tetrahedra sharing
`{(0,0,0), (1,0,0), (0,1,0)}` with opposite apexes `(0,0,1)` and `(0,0,-1)`, `coordLexOrientation`
produces globally consistent affinely independent orientations with negative Jacobian determinants
(`-1`), while the apex-last consistent pair has opposite-sign Jacobian determinants `+1` and `-1`.
-/
theorem mirrorTet_coordLexOrientation_consistent :
    let T : Bool → Finset (EuclideanSpace ℝ (Fin 3)) := fun b ↦
      if b then mirrorPosTet else mirrorNegTet
    let hcard : ∀ b, (T b).card = 4 := fun b ↦ by cases b <;> simp [T]
    IsConsistentOrientation T (fun b ↦ coordLexOrientation (T b) (hcard b)) ∧
      (AffineIndependent ℝ (orientationTuple (coordLexOrientation (T true) (hcard true))) ∧
        AffineIndependent ℝ (orientationTuple (coordLexOrientation (T false) (hcard false)))) ∧
      (tetraJacobianDet (orientationTuple (coordLexOrientation (T true) (hcard true))) = -1 ∧
        tetraJacobianDet (orientationTuple (coordLexOrientation (T false) (hcard false))) = -1) ∧
      (tetraJacobianDet mirrorPosVec = 1 ∧ tetraJacobianDet mirrorNegVec = -1) := by
  let T : Bool → Finset (EuclideanSpace ℝ (Fin 3)) := fun b ↦
    if b then mirrorPosTet else mirrorNegTet
  have hcard : ∀ b, (T b).card = 4 := fun b ↦ by cases b <;> simp [T]
  let fPos : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 2 1, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
  let fNeg : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 2 (-1), 0, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
  have hfPos_eq : orientationTuple (coordLexOrientation (T true) (hcard true)) = fPos := by
    symm; refine orientationTuple_coordLexOrientation_unique _ (hcard true) ?_ ?_
    · intro a; fin_cases a
      · exact Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(3 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      all_goals simp [fPos, coordLexLt_def]
  have hfNeg_eq : orientationTuple (coordLexOrientation (T false) (hcard false)) = fNeg := by
    symm; refine orientationTuple_coordLexOrientation_unique _ (hcard false) ?_ ?_
    · intro a; fin_cases a
      · exact Finset.mem_map.mpr ⟨(3 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      all_goals simp [fNeg, coordLexLt_def]
  have hdet_pos : tetraJacobianDet fPos = -1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [fPos]
  have hdet_neg : tetraJacobianDet fNeg = -1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [fNeg]
  refine ⟨coordLexOrientation_isConsistent T hcard, ⟨?_, ?_⟩, ?_,
    tetraJacobianDet_mirrorPosVec, tetraJacobianDet_mirrorNegVec⟩
  · rw [hfPos_eq]
    exact affineIndependent_of_tetraJacobianDet_ne_zero fPos (by rw [hdet_pos]; norm_num)
  · rw [hfNeg_eq]
    exact affineIndependent_of_tetraJacobianDet_ne_zero fNeg (by rw [hdet_neg]; norm_num)
  · rw [hfPos_eq, hfNeg_eq]; exact ⟨hdet_pos, hdet_neg⟩

/-- **Opposite-sign `coordLexOrientation` Jacobian witness**: two mirror tetrahedra sharing the
face `{(0,0,0), (1,0,0), (0,1,0)}` with opposite apexes `(1, 1, 1)` and `(1, 1, -1)` have
globally consistent `coordLexOrientation`s whose Jacobian determinants have strictly opposite signs
(`-1 < 0` and `+1 > 0`). -/
theorem oppositeSignTet_coordLexOrientation_consistent :
    ∃ (T : Bool → Finset (EuclideanSpace ℝ (Fin 3))) (hcard : ∀ b, (T b).card = 4),
      IsConsistentOrientation T (fun b ↦ coordLexOrientation (T b) (hcard b)) ∧
        tetraJacobianDet (orientationTuple (coordLexOrientation (T true) (hcard true))) < 0 ∧
        0 < tetraJacobianDet (orientationTuple (coordLexOrientation (T false) (hcard false))) := by
  let vPos : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, WithLp.toLp 2 ![1, 1, 1]]
  let vNeg : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, WithLp.toLp 2 ![1, 1, -1]]
  have hdet_vPos : tetraJacobianDet vPos = 1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [vPos]
  have hdet_vNeg : tetraJacobianDet vNeg = -1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [vNeg]
  let T : Bool → Finset (EuclideanSpace ℝ (Fin 3)) := fun b ↦
    if b then Finset.univ.map ⟨vPos,
        (affineIndependent_of_tetraJacobianDet_ne_zero _ (by rw [hdet_vPos]; norm_num)).injective⟩
    else Finset.univ.map ⟨vNeg,
        (affineIndependent_of_tetraJacobianDet_ne_zero _ (by rw [hdet_vNeg]; norm_num)).injective⟩
  have hcard : ∀ b, (T b).card = 4 := fun b ↦ by cases b <;> simp [T]
  let fPos : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1, WithLp.toLp 2 ![1, 1, 1]]
  let fNeg : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1, WithLp.toLp 2 ![1, 1, -1]]
  have hfPos_eq : orientationTuple (coordLexOrientation (T true) (hcard true)) = fPos := by
    symm; refine orientationTuple_coordLexOrientation_unique _ (hcard true) ?_ ?_
    · intro a; fin_cases a
      · exact Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(3 : Fin 4), Finset.mem_univ _, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      all_goals simp [fPos, coordLexLt_def]
  have hfNeg_eq : orientationTuple (coordLexOrientation (T false) (hcard false)) = fNeg := by
    symm; refine orientationTuple_coordLexOrientation_unique _ (hcard false) ?_ ?_
    · intro a; fin_cases a
      · exact Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(3 : Fin 4), Finset.mem_univ _, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      all_goals simp [fNeg, coordLexLt_def]
  have hdet_pos : tetraJacobianDet fPos = -1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [fPos]
  have hdet_neg : tetraJacobianDet fNeg = 1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [fNeg]
  refine ⟨T, hcard, coordLexOrientation_isConsistent T hcard, ?_, ?_⟩
  · rw [hfPos_eq, hdet_pos]; norm_num
  · rw [hfNeg_eq, hdet_neg]; norm_num

/-- **Negative inconsistent orientation witness**: on the two mirror tetrahedra `mirrorPosTet`
and `mirrorNegTet` sharing face `{(0,0,0), (1,0,0), (0,1,0)}`, pairing `(V_0, V_1, V_2, V_3)`
with the cyclically permuted `(V_1, V_2, V_0, V'_3)` yields two affinely independent orientations
that fail `IsConsistentOrientation`. -/
theorem mirrorTet_cyclic_not_consistent :
    let T : Bool → Finset (EuclideanSpace ℝ (Fin 3)) := fun b ↦
      if b then mirrorPosTet else mirrorNegTet
    ∃ O : ∀ b, TetraOrientation (T b),
      AffineIndependent ℝ (orientationTuple (O true)) ∧
      AffineIndependent ℝ (orientationTuple (O false)) ∧
      ¬ IsConsistentOrientation T O := by
  let T : Bool → Finset (EuclideanSpace ℝ (Fin 3)) := fun b ↦
    if b then mirrorPosTet else mirrorNegTet
  let fNegCyc : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 0, EuclideanSpace.single 2 (-1)]
  have hdet_neg : tetraJacobianDet fNegCyc = -1 := by
    rw [tetraJacobianDet_def, Matrix.det_fin_three]; simp [fNegCyc]
  have hind_pos : AffineIndependent ℝ mirrorPosVec :=
    affineIndependent_of_tetraJacobianDet_ne_zero _ (by simp)
  have hind_neg : AffineIndependent ℝ fNegCyc :=
    affineIndependent_of_tetraJacobianDet_ne_zero _ (by rw [hdet_neg]; norm_num)
  let Opos : TetraOrientation (T true) :=
    Equiv.ofBijective (fun a ↦ ⟨mirrorPosVec a,
      Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ hind_pos.injective (Subtype.ext_iff.mp h), by simp [T]⟩)
  let Oneg : TetraOrientation (T false) :=
    Equiv.ofBijective (fun a ↦ ⟨fNegCyc a, by
        fin_cases a
        · exact Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_map.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_map.mpr ⟨(3 : Fin 4), Finset.mem_univ _, rfl⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ hind_neg.injective (Subtype.ext_iff.mp h), by simp [T]⟩)
  let O : ∀ b, TetraOrientation (T b) := fun b ↦ match b with | true => Opos | false => Oneg
  refine ⟨O, hind_pos, hind_neg, fun hcons ↦ ?_⟩
  have hu_pos : (0 : EuclideanSpace ℝ (Fin 3)) ∈ T true :=
    Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
  have hv_pos : EuclideanSpace.single 0 (1 : ℝ) ∈ T true :=
    Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
  have hu_neg : (0 : EuclideanSpace ℝ (Fin 3)) ∈ T false :=
    Finset.mem_map.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
  have hv_neg : EuclideanSpace.single 0 (1 : ℝ) ∈ T false :=
    Finset.mem_map.mpr ⟨(1 : Fin 4), Finset.mem_univ _, rfl⟩
  have hiff := hcons true false 0 (EuclideanSpace.single 0 1) hu_pos hv_pos hu_neg hv_neg
  have hlt_pos : (O true).symm ⟨0, hu_pos⟩ < (O true).symm ⟨EuclideanSpace.single 0 1, hv_pos⟩ := by
    have hs0 : (O true).symm ⟨0, hu_pos⟩ = 0 := (O true).symm_apply_eq.mpr (Subtype.ext rfl)
    have hs1 : (O true).symm ⟨EuclideanSpace.single 0 1, hv_pos⟩ = 1 :=
      (O true).symm_apply_eq.mpr (Subtype.ext rfl)
    rw [hs0, hs1]; decide
  have hlt_neg := hiff.mp hlt_pos
  have hs0' : (O false).symm ⟨0, hu_neg⟩ = 2 := (O false).symm_apply_eq.mpr (Subtype.ext rfl)
  have hs1' : (O false).symm ⟨EuclideanSpace.single 0 1, hv_neg⟩ = 0 :=
    (O false).symm_apply_eq.mpr (Subtype.ext rfl)
  rw [hs0', hs1'] at hlt_neg
  exact absurd hlt_neg (by decide)

end GeometricWitnesses

end PaperLib.FiniteElement
