module

public import PaperLib.Topology.UniformSpace.CoveringUniformity.Defs
public import PaperLib.Topology.UniformSpace.CoverUniformity

import all PaperLib.Topology.UniformSpace.CoverUniformity

/-!
# The Tukey--Weil Correspondence Between Covering Uniformities and Entourage Uniformities

This module establishes the two-way dictionary between Tukey--Isbell--Willard covering uniformities
(`PaperLib.CoveringUniformity X`) and Weil entourage uniformities (`UniformSpace X`): entourage
slices $D[x]$, entourage covers $\mathcal{U}_D$, cover relations $R_{\mathcal{U}}$, the mutually
inverse translations `PaperLib.CoveringUniformity.ofUniformSpace` and
`PaperLib.CoveringUniformity.toEntourageUniformSpace` (with compatibility alias
`PaperLib.CoveringUniformity.toUniformSpace`), full basis independence in both directions,
topological and uniform-continuity compatibility, preservation of discrete and indiscrete
uniformities, bundled equivalences `PaperLib.CoveringUniformity.equivUniformSpace` and
`PaperLib.UniformSpace.equivCoveringUniformity` on nonempty types (with explicit empty-carrier
boundary analysis), concrete positive and negative uniform-cover benchmarks on pseudometric spaces
and $\mathbb{R}$, and exact bidirectional bridges and $T_0$-separation comparison with separated
cover uniformities (`UniformSpace.CoverUniformity` and
`UniformSpace.CoverUniformity.toUniformSpace`).

## Main definitions

- `PaperLib.UniformSpace.entourageSlice`, `PaperLib.UniformSpace.entourageCover`: forward entourage
  slices $D[x] = \{y \in X \mid (x, y) \in D\}$ and entourage covers
  $\mathcal{U}_D = \{D[x] \mid x \in X\}$.
- `PaperLib.CoveringUniformity.coverRel`: cover relations $R_{\mathcal{U}} = \{(x, y) \mid \exists U
  \in \mathcal{U},\; x \in U \wedge y \in U\}$.
- `PaperLib.CoveringUniformity.ofUniformSpace`,
  `PaperLib.CoveringUniformity.toEntourageUniformSpace`,
  `PaperLib.CoveringUniformity.toUniformSpace`: translations between `UniformSpace X` and
  `PaperLib.CoveringUniformity X` on arbitrary types $X$.
- `PaperLib.CoveringUniformity.equivUniformSpace`,
  `PaperLib.UniformSpace.equivCoveringUniformity`: bundled Tukey--Weil equivalences on nonempty
  types.
- `PaperLib.UniformSpace.CoverUniformity.toCoveringUniformity`,
  `PaperLib.CoveringUniformity.toCoverUniformity`: bidirectional bridges with separated
  `UniformSpace.CoverUniformity`.
- `PaperLib.CoveringUniformity.metricBallCover`: open $\varepsilon$-ball covers on pseudometric
  spaces.

## Main results

- `PaperLib.CoveringUniformity.hasBasis_ofUniformSpace_of_hasBasis`,
  `PaperLib.CoveringUniformity.hasBasis_ofUniformSpace_image_entourageCover`,
  `PaperLib.CoveringUniformity.HasBasis.hasBasis_uniformity_toEntourageUniformSpace`: full basis
  independence in both directions.
- `PaperLib.CoveringUniformity.toEntourageUniformSpace_toTopologicalSpace`,
  `PaperLib.CoveringUniformity.toEntourageUniformSpace_ofUniformSpace`,
  `PaperLib.CoveringUniformity.ofUniformSpace_toEntourageUniformSpace`,
  `PaperLib.CoveringUniformity.isUniformContinuous_ofUniformSpace_iff`: topological agreement,
  unconditional entourage recovery, nonempty-carrier covering recovery, extremal/order bridges, and
  equivalence of uniform continuity notions.
- `PaperLib.UniformSpace.CoverUniformity.toUniformSpace_eq_toEntourageUniformSpace`,
  `PaperLib.CoveringUniformity.toCoverUniformity_toUniformSpace`,
  `PaperLib.CoveringUniformity.indiscreteBool_not_t0Space`: compatibility with
  `UniformSpace.CoverUniformity.toUniformSpace` and the non-$T_0$ separation witness
  `PaperLib.CoveringUniformity.indiscrete Bool`.
- `PaperLib.CoveringUniformity.hasBasis_ofUniformSpace_metricBallCover`,
  `PaperLib.CoveringUniformity.mem_ofUniformSpace_iff_exists_metricBallCover`,
  `PaperLib.CoveringUniformity.metricBallCover_real_mem_ofUniformSpace`,
  `PaperLib.CoveringUniformity.singletonCover_real_notMem_ofUniformSpace`,
  `PaperLib.CoveringUniformity.exists_open_cover_real_notMem_ofUniformSpace`: Lebesgue-number
  $\varepsilon$-ball bases and positive/negative benchmarks on $\mathbb{R}$.

## References

- J. W. Tukey, *Convergence and Uniformity in Topology*, Princeton University Press, 1940.
- J. R. Isbell, *Uniform Spaces*, American Mathematical Society, 1964,
  DOI `10.1090/surv/012`.
- S. Willard, *General Topology*, Dover Publications, 2004 (reprint of 1970 ed.),
  ISBN `0-486-43479-6`, §36.
- N. Bourbaki, *General Topology*, Springer, 1989 (original ed. 1966),
  DOI `10.1007/978-3-642-61703-4`.
-/

public section

open scoped Uniformity SetRel

universe u v

namespace PaperLib

/-! ### Entourage slices and entourage covers -/

namespace UniformSpace

section EntourageCovers

variable {X : Type u}

/-- The **entourage slice** (forward section) $D[x] = \{y \in X \mid (x, y) \in D\}$ of a relation
$D \subseteq X \times X$ at $x \in X$. -/
def entourageSlice (D : SetRel X X) (x : X) : Set X :=
  {y : X | (x, y) ∈ D}

theorem entourageSlice_def (D : SetRel X X) (x : X) :
    entourageSlice D x = {y : X | (x, y) ∈ D} := by rfl

@[simp, grind =]
theorem mem_entourageSlice_iff {D : SetRel X X} {x y : X} :
    y ∈ entourageSlice D x ↔ (x, y) ∈ D := by exact Iff.rfl

/-- `entourageSlice D x` coincides with `D.inv.ball x`. -/
theorem entourageSlice_eq_inv_ball (D : SetRel X X) (x : X) :
    entourageSlice D x = D.inv.ball x := by rfl

/-- For a symmetric relation $D$, `entourageSlice D x` coincides with `D.ball x`. -/
theorem entourageSlice_eq_ball_of_isSymm (D : SetRel X X) [D.IsSymm] (x : X) :
    entourageSlice D x = D.ball x := by
  ext y
  exact ⟨fun h ↦ D.symm h, fun h ↦ D.symm h⟩

/-- If $D$ is reflexive, every point $x$ belongs to its slice $D[x]$. -/
theorem self_mem_entourageSlice_of_isRefl (D : SetRel X X) [D.IsRefl] (x : X) :
    x ∈ entourageSlice D x := by exact D.refl x

/-- Monotonicity of `entourageSlice` in the relation argument. -/
theorem entourageSlice_mono {D₁ D₂ : SetRel X X} (h : D₁ ⊆ D₂) (x : X) :
    entourageSlice D₁ x ⊆ entourageSlice D₂ x := by exact fun _ hy ↦ h hy

/-- `entourageSlice` commutes with binary intersections of relations. -/
theorem entourageSlice_inter (D₁ D₂ : SetRel X X) (x : X) :
    entourageSlice (D₁ ∩ D₂) x = entourageSlice D₁ x ∩ entourageSlice D₂ x := by rfl

@[simp, grind =]
theorem entourageSlice_id (x : X) : entourageSlice (SetRel.id : SetRel X X) x = {x} := by
  ext y
  simp [eq_comm]

@[simp, grind =]
theorem entourageSlice_univ (x : X) :
    entourageSlice (Set.univ : SetRel X X) x = Set.univ := by rfl

/-- The **entourage cover** $\mathcal{U}_D = \{D[x] \mid x \in X\}$ associated to a relation
$D \subseteq X \times X$. -/
def entourageCover (D : SetRel X X) : Set (Set X) :=
  {U : Set X | ∃ x : X, U = entourageSlice D x}

theorem entourageCover_def (D : SetRel X X) :
    entourageCover D = {U : Set X | ∃ x : X, U = entourageSlice D x} := by rfl

theorem mem_entourageCover_iff {D : SetRel X X} {U : Set X} :
    U ∈ entourageCover D ↔ ∃ x : X, U = entourageSlice D x := by exact Iff.rfl

/-- Every slice $D[x]$ belongs to `entourageCover D`. -/
theorem entourageSlice_mem_entourageCover (D : SetRel X X) (x : X) :
    entourageSlice D x ∈ entourageCover D := by exact ⟨x, rfl⟩

/-- For any reflexive relation $D$, `entourageCover D` is an unrestricted cover of $X$. -/
theorem isUnrestrictedCover_entourageCover (D : SetRel X X) [D.IsRefl] :
    Topology.IsUnrestrictedCover (entourageCover D) := by
  exact Topology.isUnrestrictedCover_iff.mpr <|
    Set.eq_univ_iff_forall.mpr fun x ↦
      Set.mem_sUnion.mpr ⟨entourageSlice D x, ⟨x, rfl⟩, D.refl x⟩

/-- Inclusion of relations $E \subseteq D$ induces refinement of entourage covers
$\mathcal{U}_E \preceq \mathcal{U}_D$. -/
theorem isRefinement_entourageCover_of_subset {E D : SetRel X X} (h : E ⊆ D) :
    Topology.IsRefinement (entourageCover E) (entourageCover D) := by
  refine Topology.isRefinement_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨entourageSlice D x, ⟨x, rfl⟩, entourageSlice_mono h x⟩

/-- If $E^{-1} \circ E \subseteq D$, then $\mathrm{St}(x, \mathcal{U}_E) \subseteq D[x]$ for every
$x \in X$. -/
theorem coverPointStar_entourageCover_subset {E D : SetRel X X} (h : E.inv ○ E ⊆ D) (x : X) :
    CoveringUniformity.coverPointStar (entourageCover E) x ⊆ entourageSlice D x := by
  intro y hy
  obtain ⟨_, ⟨z, rfl⟩, hxE, hyE⟩ := CoveringUniformity.mem_coverPointStar_iff.mp hy
  exact h ⟨z, hxE, hyE⟩

/-- If $E^{-1} \circ E \subseteq D$, then $\mathcal{U}_E$ is a barycentric refinement of
$\mathcal{U}_D$. -/
theorem isBarycentricRefinement_entourageCover {E D : SetRel X X} (h : E.inv ○ E ⊆ D) :
    CoveringUniformity.IsBarycentricRefinement (entourageCover E) (entourageCover D) := by
  intro x
  exact ⟨entourageSlice D x, ⟨x, rfl⟩, coverPointStar_entourageCover_subset h x⟩

/-- If $(E \circ E^{-1}) \circ E \subseteq D$, then $\mathrm{St}(E[x], \mathcal{U}_E) \subseteq
D[x]$ for every $x \in X$. -/
theorem coverSetStar_entourageCover_subset {E D : SetRel X X} (h : (E ○ E.inv) ○ E ⊆ D) (x : X) :
    CoveringUniformity.coverSetStar (entourageCover E) (entourageSlice E x) ⊆ entourageSlice D x :=
  by
  intro y hy
  obtain ⟨_, ⟨z, rfl⟩, ⟨w, hxw, hzw⟩, hzy⟩ := CoveringUniformity.mem_coverSetStar_iff.mp hy
  exact h ⟨z, ⟨w, hxw, hzw⟩, hzy⟩

/-- If $(E \circ E^{-1}) \circ E \subseteq D$, then $\mathcal{U}_E$ is a star refinement of
$\mathcal{U}_D$. -/
theorem isStarRefinement_entourageCover {E D : SetRel X X} (h : (E ○ E.inv) ○ E ⊆ D) :
    CoveringUniformity.IsStarRefinement (entourageCover E) (entourageCover D) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨entourageSlice D x, ⟨x, rfl⟩, coverSetStar_entourageCover_subset h x⟩

/-- The entourage cover of the diagonal `SetRel.id` is `CoveringUniformity.singletonCover X`. -/
@[simp]
theorem entourageCover_id (X : Type u) :
    entourageCover (SetRel.id : SetRel X X) = CoveringUniformity.singletonCover X := by
  ext U
  simp [mem_entourageCover_iff, CoveringUniformity.mem_singletonCover_iff]

/-- On a nonempty type $X$, the entourage cover of `Set.univ` is `{Set.univ}`. -/
@[simp]
theorem entourageCover_univ (X : Type u) [Nonempty X] :
    entourageCover (Set.univ : SetRel X X) = {Set.univ} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  ext U
  simp only [mem_entourageCover_iff, entourageSlice_univ, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hU⟩ ↦ hU, fun hU ↦ ⟨x₀, hU⟩⟩

end EntourageCovers

end UniformSpace

/-! ### Cover relations, mutual translations, basis independence, and equivalence -/

namespace CoveringUniformity

section CoverRelations

variable {X : Type u}

/-- The **cover relation** $R_{\mathcal{U}} = \{(x, y) \in X \times X \mid \exists U \in
\mathcal{U},\; x \in U \wedge y \in U\}$ associated to a family $\mathcal{U} \subseteq
\mathcal{P}(X)$. -/
def coverRel (𝒰 : Set (Set X)) : SetRel X X :=
  {p : X × X | ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U}

theorem coverRel_def (𝒰 : Set (Set X)) :
    coverRel 𝒰 = {p : X × X | ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U} := by rfl

theorem mem_coverRel_iff {𝒰 : Set (Set X)} {p : X × X} :
    p ∈ coverRel 𝒰 ↔ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U := by exact Iff.rfl

/-- Every cover relation `coverRel 𝒰` is symmetric. -/
instance isSymm_coverRel (𝒰 : Set (Set X)) : (coverRel 𝒰).IsSymm where
  symm _ _ h := by
    obtain ⟨U, hU, h₁, h₂⟩ := mem_coverRel_iff.mp h
    exact mem_coverRel_iff.mpr ⟨U, hU, h₂, h₁⟩

/-- The converse `(coverRel 𝒰).inv` of any cover relation coincides with `coverRel 𝒰`. -/
theorem coverRel_inv (𝒰 : Set (Set X)) : (coverRel 𝒰).inv = coverRel 𝒰 := by
  ext ⟨x, y⟩
  simp [mem_coverRel_iff, and_comm]

/-- For an unrestricted cover $\mathcal{U}$ of $X$, `coverRel 𝒰` is reflexive. -/
theorem isRefl_coverRel_of_isUnrestrictedCover {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsUnrestrictedCover 𝒰) : (coverRel 𝒰).IsRefl where
  refl x := by
    have hx : x ∈ ⋃₀ 𝒰 := (Topology.isUnrestrictedCover_iff.mp h𝒰).symm ▸ Set.mem_univ x
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
    exact mem_coverRel_iff.mpr ⟨U, hU, hxU, hxU⟩

/-- Monotonicity of `coverRel` along a set refinement. -/
theorem coverRel_mono_of_isRefinement {𝒱 𝒰 : Set (Set X)} (h : Topology.IsRefinement 𝒱 𝒰) :
    coverRel 𝒱 ⊆ coverRel 𝒰 := by
  rintro ⟨x, y⟩ ⟨V, hV, hxV, hyV⟩
  obtain ⟨U, hU, hVU⟩ := Topology.isRefinement_iff.mp h V hV
  exact ⟨U, hU, hVU hxV, hVU hyV⟩

/-- If $\mathcal{V}$ is a barycentric refinement of $\mathcal{U}$, then $R_{\mathcal{V}} \circ
R_{\mathcal{V}} \subseteq R_{\mathcal{U}}$. -/
theorem coverRel_comp_subset_of_isBarycentricRefinement {𝒱 𝒰 : Set (Set X)}
    (h : CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰) :
    coverRel 𝒱 ○ coverRel 𝒱 ⊆ coverRel 𝒰 := by
  rintro ⟨x, z⟩ ⟨y, ⟨V₁, hV₁, hxV₁, hyV₁⟩, ⟨V₂, hV₂, hyV₂, hzV₂⟩⟩
  obtain ⟨U, hU, hsub⟩ := h y
  exact ⟨U, hU,
    hsub (CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₁, hV₁, hyV₁, hxV₁⟩),
    hsub (CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₂, hV₂, hyV₂, hzV₂⟩)⟩

/-- The slice of `coverRel 𝒰` at $x$ equals the point star $\mathrm{St}(x, \mathcal{U})$. -/
@[simp]
theorem entourageSlice_coverRel_eq_coverPointStar (𝒰 : Set (Set X)) (x : X) :
    UniformSpace.entourageSlice (coverRel 𝒰) x = CoveringUniformity.coverPointStar 𝒰 x := by
  ext y
  simp [mem_coverRel_iff, CoveringUniformity.mem_coverPointStar_iff]

/-- `SetRel.ball (coverRel 𝒰) x` equals the point star $\mathrm{St}(x, \mathcal{U})$. -/
@[simp]
theorem ball_coverRel_eq_coverPointStar (𝒰 : Set (Set X)) (x : X) :
    (coverRel 𝒰).ball x = CoveringUniformity.coverPointStar 𝒰 x := by
  rw [← UniformSpace.entourageSlice_eq_ball_of_isSymm, entourageSlice_coverRel_eq_coverPointStar]

/-- The entourage cover of `coverRel 𝒰` is the family of point stars of $\mathcal{U}$. -/
theorem entourageCover_coverRel (𝒰 : Set (Set X)) :
    UniformSpace.entourageCover (coverRel 𝒰) =
      {W : Set X | ∃ x : X, W = CoveringUniformity.coverPointStar 𝒰 x} := by
  ext W
  simp [UniformSpace.mem_entourageCover_iff]

/-- Exact relational identity $R_{\mathcal{U}_D} = D^{-1} \circ D$ for any relation $D$ on $X$. -/
theorem coverRel_entourageCover (D : SetRel X X) :
    coverRel (UniformSpace.entourageCover D) = D.inv ○ D := by
  ext ⟨x, y⟩
  simp only [mem_coverRel_iff, UniformSpace.mem_entourageCover_iff, SetRel.mem_comp, SetRel.mem_inv]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, hx, hy⟩
    exact ⟨z, hx, hy⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨UniformSpace.entourageSlice D z, ⟨z, rfl⟩, hx, hy⟩

/-- Every reflexive relation $D$ is contained in $R_{\mathcal{U}_D}$. -/
theorem subset_coverRel_entourageCover (D : SetRel X X) [D.IsRefl] :
    D ⊆ coverRel (UniformSpace.entourageCover D) := by
  intro ⟨x, _⟩ hxy
  exact ⟨UniformSpace.entourageSlice D x, ⟨x, rfl⟩, D.refl x, hxy⟩

@[simp]
theorem coverRel_singletonCover (X : Type u) :
    coverRel (singletonCover X) = SetRel.id := by
  ext ⟨x, y⟩
  simp only [mem_coverRel_iff, mem_singletonCover_iff, SetRel.mem_id]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, hx, hy⟩
    exact hx.trans hy.symm
  · rintro rfl
    exact ⟨{x}, ⟨x, rfl⟩, rfl, rfl⟩

@[simp]
theorem coverRel_singleton_univ (X : Type u) :
    coverRel {(Set.univ : Set X)} = Set.univ := by
  ext ⟨x, y⟩
  simp [mem_coverRel_iff]

end CoverRelations

/-! ### `ofUniformSpace`, `toEntourageUniformSpace`, and basis independence -/

section TranslationsAndBases

variable {X : Type u}

/-- For any entourage uniformity `u : UniformSpace X`, the family of entourage covers
`{UniformSpace.entourageCover D | D ∈ 𝓤[u]}` satisfies `CoveringUniformity.IsBasis`. -/
theorem isBasis_entourageCover_uniformity (u : UniformSpace X) :
    IsBasis (UniformSpace.entourageCover '' (𝓤[u]).sets) := by
  let _ : UniformSpace X := u
  refine ⟨⟨UniformSpace.entourageCover Set.univ, Set.univ, Filter.univ_mem, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    have : D.IsRefl := isRefl_of_mem_uniformity hD
    exact UniformSpace.isUnrestrictedCover_entourageCover D
  · rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
    exact ⟨UniformSpace.entourageCover (D₁ ∩ D₂), ⟨D₁ ∩ D₂, Filter.inter_mem hD₁ hD₂, rfl⟩,
      UniformSpace.isRefinement_entourageCover_of_subset Set.inter_subset_left,
      UniformSpace.isRefinement_entourageCover_of_subset Set.inter_subset_right⟩
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨E, hE, hEsymm, hEcomp⟩ := comp_symm_mem_uniformity_sets hD
    have hEinv : SetRel.inv E ○ E ⊆ D :=
      fun ⟨_, _⟩ ⟨y, hxy, hyz⟩ ↦ hEcomp ⟨y, hEsymm.symm _ _ hxy, hyz⟩
    exact ⟨UniformSpace.entourageCover E, ⟨E, hE, rfl⟩,
      UniformSpace.isBarycentricRefinement_entourageCover hEinv⟩

/-- The **covering uniformity associated to an entourage uniformity** `u : UniformSpace X`,
generated by the basis `{UniformSpace.entourageCover D | D ∈ 𝓤[u]}`. -/
def ofUniformSpace (u : UniformSpace X) : CoveringUniformity X :=
  ofBasis (UniformSpace.entourageCover '' (𝓤[u]).sets) (isBasis_entourageCover_uniformity u)

theorem ofUniformSpace_def (u : UniformSpace X) :
    ofUniformSpace u =
      ofBasis (UniformSpace.entourageCover '' (𝓤[u]).sets) (isBasis_entourageCover_uniformity u) :=
  by rfl

/-- Membership characterization for `ofUniformSpace u` in terms of entourages of `u`. -/
theorem mem_ofUniformSpace_iff {u : UniformSpace X} {𝒰 : Set (Set X)} :
    𝒰 ∈ ofUniformSpace u ↔
      Topology.IsUnrestrictedCover 𝒰 ∧
        ∃ D ∈ 𝓤[u], Topology.IsRefinement (UniformSpace.entourageCover D) 𝒰 := by
  rw [ofUniformSpace_def, mem_ofBasis_iff]
  simp only [Set.mem_image, Filter.mem_sets, exists_exists_and_eq_and]

/-- `ofUniformSpace u` admits `UniformSpace.entourageCover '' (𝓤[u]).sets` as a basis. -/
theorem hasBasis_ofUniformSpace (u : UniformSpace X) :
    (ofUniformSpace u).HasBasis (UniformSpace.entourageCover '' (𝓤[u]).sets) := by
  exact hasBasis_ofBasis _ _

/-- **Basis independence for `ofUniformSpace` (polymorphic `Filter.HasBasis` form)**: for any
filter basis `(𝓤[u]).HasBasis p s`, the family `{UniformSpace.entourageCover (s i) | p i}` is a
basis of `ofUniformSpace u`. -/
theorem hasBasis_ofUniformSpace_of_hasBasis {u : UniformSpace X} {ι : Sort*} {p : ι → Prop}
    {s : ι → SetRel X X} (h : (𝓤[u]).HasBasis p s) :
    (ofUniformSpace u).HasBasis
      {𝒞 : Set (Set X) | ∃ i, p i ∧ UniformSpace.entourageCover (s i) = 𝒞} := by
  refine hasBasis_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact (hasBasis_ofUniformSpace u).mem_of_mem ⟨s i, h.mem_of_mem hi, rfl⟩
  · intro 𝒰 h𝒰
    obtain ⟨_, D, hD, href⟩ := mem_ofUniformSpace_iff.mp h𝒰
    obtain ⟨i, hi, hsub⟩ := h.mem_iff.mp hD
    exact ⟨UniformSpace.entourageCover (s i), ⟨i, hi, rfl⟩,
      (UniformSpace.isRefinement_entourageCover_of_subset hsub).trans href⟩

/-- Any indexed filter basis of `𝓤[u]` maps under `UniformSpace.entourageCover` to a
covering-uniformity basis (`IsBasis`). -/
theorem isBasis_entourageCover_of_hasBasis {u : UniformSpace X} {ι : Sort*} {p : ι → Prop}
    {s : ι → SetRel X X} (h : (𝓤[u]).HasBasis p s) :
    IsBasis {𝒞 : Set (Set X) | ∃ i, p i ∧ UniformSpace.entourageCover (s i) = 𝒞} :=
  (hasBasis_ofUniformSpace_of_hasBasis h).isBasis

/-- Generating a covering uniformity from any indexed filter basis of `𝓤[u]` recovers
`ofUniformSpace u`. -/
theorem ofBasis_entourageCover_eq_ofUniformSpace_of_hasBasis {u : UniformSpace X} {ι : Sort*}
    {p : ι → Prop} {s : ι → SetRel X X} (h : (𝓤[u]).HasBasis p s)
    (hβ : IsBasis {𝒞 : Set (Set X) | ∃ i, p i ∧ UniformSpace.entourageCover (s i) = 𝒞} :=
      isBasis_entourageCover_of_hasBasis h) :
    ofBasis {𝒞 : Set (Set X) | ∃ i, p i ∧ UniformSpace.entourageCover (s i) = 𝒞} hβ =
      ofUniformSpace u :=
  ((hasBasis_ofUniformSpace_of_hasBasis h).eq_ofBasis hβ).symm

/-- **Basis independence for `ofUniformSpace` (set-basis form)**: for any `ℬ : Set (SetRel X X)`
satisfying `(𝓤[u]).HasBasis (· ∈ ℬ) id`, `UniformSpace.entourageCover '' ℬ` is a basis of
`ofUniformSpace u`. -/
theorem hasBasis_ofUniformSpace_image_entourageCover {u : UniformSpace X} {ℬ : Set (SetRel X X)}
    (h : (𝓤[u]).HasBasis (· ∈ ℬ) id) :
    (ofUniformSpace u).HasBasis (UniformSpace.entourageCover '' ℬ) :=
  hasBasis_ofUniformSpace_of_hasBasis h

/-- For any `ℬ : Set (SetRel X X)` with `(𝓤[u]).HasBasis (· ∈ ℬ) id`,
`UniformSpace.entourageCover '' ℬ` satisfies `CoveringUniformity.IsBasis`. -/
theorem isBasis_image_entourageCover {u : UniformSpace X} {ℬ : Set (SetRel X X)}
    (h : (𝓤[u]).HasBasis (· ∈ ℬ) id) :
    IsBasis (UniformSpace.entourageCover '' ℬ) :=
  (hasBasis_ofUniformSpace_image_entourageCover h).isBasis

/-- Generating a covering uniformity from `UniformSpace.entourageCover '' ℬ` for any filter basis
`ℬ` of `𝓤[u]` yields `ofUniformSpace u`. -/
theorem ofBasis_image_entourageCover_eq_ofUniformSpace {u : UniformSpace X} {ℬ : Set (SetRel X X)}
    (h : (𝓤[u]).HasBasis (· ∈ ℬ) id)
    (hβ : IsBasis (UniformSpace.entourageCover '' ℬ) := isBasis_image_entourageCover h) :
    ofBasis (UniformSpace.entourageCover '' ℬ) hβ = ofUniformSpace u :=
  ((hasBasis_ofUniformSpace_image_entourageCover h).eq_ofBasis hβ).symm

/-- The filter basis `{coverRel 𝒰 | 𝒰 ∈ μ}` on $X \times X$ associated to a covering uniformity
$\mu$. -/
def coverRelFilterBasis (μ : CoveringUniformity X) : FilterBasis (X × X) where
  sets := coverRel '' μ.covers
  nonempty :=
    let ⟨𝒰₀, h𝒰₀⟩ := μ.nonempty
    ⟨coverRel 𝒰₀, 𝒰₀, h𝒰₀, rfl⟩
  inter_sets := by
    rintro _ _ ⟨𝒰₁, h₁, rfl⟩ ⟨𝒰₂, h₂, rfl⟩
    obtain ⟨𝒲, h𝒲, h𝒲₁, h𝒲₂⟩ := μ.exists_common_refinement h₁ h₂
    exact ⟨coverRel 𝒲, ⟨𝒲, h𝒲, rfl⟩,
      Set.subset_inter (coverRel_mono_of_isRefinement h𝒲₁) (coverRel_mono_of_isRefinement h𝒲₂)⟩

/-- `UniformSpace.Core` constructed from `{coverRel 𝒰 | 𝒰 ∈ μ}`. -/
def toUniformSpaceCore (μ : CoveringUniformity X) : _root_.UniformSpace.Core X :=
  _root_.UniformSpace.Core.mkOfBasis (coverRelFilterBasis μ)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩ x
      exact (isRefl_coverRel_of_isUnrestrictedCover (μ.isUnrestrictedCover h𝒰)).refl x)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩
      exact ⟨coverRel 𝒰, ⟨𝒰, h𝒰, rfl⟩, (coverRel_inv 𝒰).symm.subset⟩)
    (by
      rintro _ ⟨𝒰, h𝒰, rfl⟩
      obtain ⟨𝒱, h𝒱, h𝒱𝒰⟩ := μ.exists_isBarycentricRefinement h𝒰
      exact ⟨coverRel 𝒱, ⟨𝒱, h𝒱, rfl⟩, coverRel_comp_subset_of_isBarycentricRefinement h𝒱𝒰⟩)

/-- Agreement of `μ.toTopologicalSpace` with `(toUniformSpaceCore μ).toTopologicalSpace`. -/
theorem toTopologicalSpace_eq_core_toTopologicalSpace (μ : CoveringUniformity X) :
    μ.toTopologicalSpace = (toUniformSpaceCore μ).toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [(toUniformSpaceCore μ).nhds_toTopologicalSpace]
  have hB : (toUniformSpaceCore μ).uniformity.HasBasis (· ∈ μ) coverRel := by
    refine Filter.hasBasis_iff.mpr fun S ↦ ?_
    rw [toUniformSpaceCore, _root_.UniformSpace.Core.mkOfBasis, FilterBasis.mem_filter_iff]
    change (∃ s ∈ coverRel '' μ.covers, s ⊆ S) ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
    simp
  refine (hasBasis_nhds_toTopologicalSpace μ x).eq_of_same_basis ?_
  have hcomap := hB.comap (Prod.mk x)
  convert hcomap using 1
  ext 𝒰 y
  simp [mem_coverRel_iff, mem_coverPointStar_iff]

/-- The **entourage uniformity associated to a covering uniformity** $\mu$ on $X$, generated by
the cover-relation basis `{coverRel 𝒰 | 𝒰 ∈ μ}` and carrying `μ.toTopologicalSpace` definitionally
as its underlying topology. Distinct from `UniformSpace.CoverUniformity.toUniformSpace` in that
`PaperLib.CoveringUniformity` does not require $T_0$ separation (`indiscrete Bool` yields
`⊤ : UniformSpace Bool`). -/
@[expose, instance_reducible]
def toEntourageUniformSpace (μ : CoveringUniformity X) : UniformSpace X :=
  _root_.UniformSpace.ofCoreEq (toUniformSpaceCore μ) μ.toTopologicalSpace
    (toTopologicalSpace_eq_core_toTopologicalSpace μ)

/-- Transparent compatibility alias for `PaperLib.CoveringUniformity.toEntourageUniformSpace`.
Distinct from `UniformSpace.CoverUniformity.toUniformSpace`, which acts on separated ($T_0$) cover
uniformities. -/
abbrev toUniformSpace (μ : CoveringUniformity X) : UniformSpace X :=
  μ.toEntourageUniformSpace

/-- The topology induced by `μ.toEntourageUniformSpace` coincides definitionally with
`μ.toTopologicalSpace`. -/
@[simp]
theorem toEntourageUniformSpace_toTopologicalSpace (μ : CoveringUniformity X) :
    (μ.toEntourageUniformSpace).toTopologicalSpace = μ.toTopologicalSpace := rfl

/-- Compatibility alias for
`PaperLib.CoveringUniformity.toEntourageUniformSpace_toTopologicalSpace`. -/
theorem toUniformSpace_toTopologicalSpace (μ : CoveringUniformity X) :
    (μ.toUniformSpace).toTopologicalSpace = μ.toTopologicalSpace := rfl

/-- `(𝓤[μ.toEntourageUniformSpace])` has basis `{coverRel 𝒰 | 𝒰 ∈ μ}`. -/
theorem hasBasis_uniformity_toEntourageUniformSpace (μ : CoveringUniformity X) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ μ) coverRel := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  change S ∈ (coverRelFilterBasis μ).filter ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
  rw [FilterBasis.mem_filter_iff]
  change (∃ s ∈ coverRel '' μ.covers, s ⊆ S) ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S
  simp

/-- Compatibility alias for `CoveringUniformity.hasBasis_uniformity_toEntourageUniformSpace`. -/
theorem hasBasis_uniformity_toUniformSpace (μ : CoveringUniformity X) :
    (𝓤[μ.toUniformSpace]).HasBasis (· ∈ μ) coverRel :=
  hasBasis_uniformity_toEntourageUniformSpace μ

/-- Membership characterization for entourages in `𝓤[μ.toEntourageUniformSpace]`. -/
theorem mem_uniformity_toEntourageUniformSpace_iff {μ : CoveringUniformity X}
    {S : SetRel X X} :
    S ∈ 𝓤[μ.toEntourageUniformSpace] ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S :=
  (hasBasis_uniformity_toEntourageUniformSpace μ).mem_iff

/-- Compatibility alias for `CoveringUniformity.mem_uniformity_toEntourageUniformSpace_iff`. -/
theorem mem_uniformity_toUniformSpace_iff {μ : CoveringUniformity X} {S : SetRel X X} :
    S ∈ 𝓤[μ.toUniformSpace] ↔ ∃ 𝒰 ∈ μ, coverRel 𝒰 ⊆ S :=
  mem_uniformity_toEntourageUniformSpace_iff

/-- **Basis independence for `toEntourageUniformSpace` (indexed form)**: for any basis `β` of `μ`,
`(𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ β) coverRel`. -/
theorem HasBasis.hasBasis_uniformity_toEntourageUniformSpace {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ β) coverRel := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  rw [mem_uniformity_toEntourageUniformSpace_iff]
  constructor
  · rintro ⟨𝒰, h𝒰, hsub⟩
    obtain ⟨ℬ, hℬ, href⟩ := hβ.2 𝒰 h𝒰
    exact ⟨ℬ, hℬ, (coverRel_mono_of_isRefinement href).trans hsub⟩
  · rintro ⟨ℬ, hℬ, hsub⟩
    exact ⟨ℬ, hβ.1 hℬ, hsub⟩

/-- Compatibility alias for
`CoveringUniformity.HasBasis.hasBasis_uniformity_toEntourageUniformSpace`. -/
theorem HasBasis.hasBasis_uniformity_toUniformSpace {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toUniformSpace]).HasBasis (· ∈ β) coverRel :=
  hβ.hasBasis_uniformity_toEntourageUniformSpace

/-- **Basis independence for `toEntourageUniformSpace` (image-set form)**: for any basis `β` of
`μ`, `(𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ coverRel '' β) id`. -/
theorem HasBasis.hasBasis_uniformity_toEntourageUniformSpace_image {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toEntourageUniformSpace]).HasBasis (· ∈ coverRel '' β) id := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ?_
  rw [(hβ.hasBasis_uniformity_toEntourageUniformSpace).mem_iff]
  simp

/-- Compatibility alias for
`CoveringUniformity.HasBasis.hasBasis_uniformity_toEntourageUniformSpace_image`. -/
theorem HasBasis.hasBasis_uniformity_toUniformSpace_image {μ : CoveringUniformity X}
    {β : Set (Set (Set X))} (hβ : μ.HasBasis β) :
    (𝓤[μ.toUniformSpace]).HasBasis (· ∈ coverRel '' β) id :=
  hβ.hasBasis_uniformity_toEntourageUniformSpace_image

end TranslationsAndBases

/-! ### The Tukey--Weil round-trip theorem, equivalences, and functoriality -/

section EquivalenceAndFunctoriality

variable {X : Type u} {Y : Type v}

/-- **Unconditional entourage recovery**: for every type $X$ (both nonempty and empty) and every
`u : UniformSpace X`, `(ofUniformSpace u).toEntourageUniformSpace = u`. -/
@[simp]
theorem toEntourageUniformSpace_ofUniformSpace (u : _root_.UniformSpace X) :
    (ofUniformSpace u).toEntourageUniformSpace = u := by
  let _ : _root_.UniformSpace X := u
  refine _root_.UniformSpace.ext <| Filter.ext fun R ↦ ?_
  rw [((hasBasis_ofUniformSpace u).hasBasis_uniformity_toEntourageUniformSpace).mem_iff]
  simp only [Set.mem_image, Filter.mem_sets, exists_exists_and_eq_and]
  constructor
  · rintro ⟨D, hD, hsub⟩
    have : D.IsRefl := isRefl_of_mem_uniformity hD
    exact Filter.mem_of_superset hD ((subset_coverRel_entourageCover D).trans hsub)
  · intro hR
    obtain ⟨E, hE, hEsymm, hEcomp⟩ := comp_symm_mem_uniformity_sets hR
    refine ⟨E, hE, fun ⟨_, _⟩ hxz ↦ ?_⟩
    obtain ⟨y, hxy, hyz⟩ := (coverRel_entourageCover E).subset hxz
    exact hEcomp ⟨y, hEsymm.symm _ _ hxy, hyz⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.toEntourageUniformSpace_ofUniformSpace`. -/
theorem toUniformSpace_ofUniformSpace (u : _root_.UniformSpace X) :
    (ofUniformSpace u).toUniformSpace = u :=
  toEntourageUniformSpace_ofUniformSpace u

/-- The induced topology of `ofUniformSpace u` agrees with `u.toTopologicalSpace` for every type
$X$. -/
@[simp]
theorem toTopologicalSpace_ofUniformSpace (u : _root_.UniformSpace X) :
    (ofUniformSpace u).toTopologicalSpace = u.toTopologicalSpace := by
  rw [← toEntourageUniformSpace_toTopologicalSpace, toEntourageUniformSpace_ofUniformSpace]

/-- For every type $X$ and every covering uniformity $\mu$ on $X$, every uniform cover in $\mu$
belongs to `ofUniformSpace μ.toEntourageUniformSpace`. -/
theorem subset_ofUniformSpace_toEntourageUniformSpace (μ : CoveringUniformity X) :
    μ ≤ ofUniformSpace μ.toEntourageUniformSpace := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱, h𝒱𝒰⟩ := μ.exists_isBarycentricRefinement h𝒰
  refine mem_ofUniformSpace_iff.mpr ⟨μ.isUnrestrictedCover h𝒰, coverRel 𝒱,
    mem_uniformity_toEntourageUniformSpace_iff.mpr ⟨𝒱, h𝒱, Set.Subset.rfl⟩, ?_⟩
  refine Topology.isRefinement_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  rw [entourageSlice_coverRel_eq_coverPointStar]
  exact h𝒱𝒰 x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.subset_ofUniformSpace_toEntourageUniformSpace`. -/
theorem subset_ofUniformSpace_toUniformSpace (μ : CoveringUniformity X) :
    μ ≤ ofUniformSpace μ.toUniformSpace :=
  subset_ofUniformSpace_toEntourageUniformSpace μ

/-- **Covering recovery on nonempty types**: for every nonempty type $X$ and every covering
uniformity $\mu$ on $X$, `ofUniformSpace μ.toEntourageUniformSpace = μ`. -/
@[simp]
theorem ofUniformSpace_toEntourageUniformSpace [Nonempty X] (μ : CoveringUniformity X) :
    ofUniformSpace μ.toEntourageUniformSpace = μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm ?_ (subset_ofUniformSpace_toEntourageUniformSpace μ)
  have hbasis :=
    hasBasis_ofUniformSpace_of_hasBasis (hasBasis_uniformity_toEntourageUniformSpace μ)
  intro 𝒰 h𝒰
  obtain ⟨hcov, _, ⟨𝒱, h𝒱, rfl⟩, href⟩ := hbasis.mem_iff.mp h𝒰
  have h𝒱_ref : Topology.IsRefinement 𝒱 (UniformSpace.entourageCover (coverRel 𝒱)) := by
    refine Topology.isRefinement_iff.mpr fun V hV ↦ ?_
    rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨UniformSpace.entourageSlice (coverRel 𝒱) x₀, ⟨x₀, rfl⟩, Set.empty_subset _⟩
    · refine ⟨UniformSpace.entourageSlice (coverRel 𝒱) x, ⟨x, rfl⟩, ?_⟩
      rw [entourageSlice_coverRel_eq_coverPointStar]
      exact CoveringUniformity.subset_coverPointStar_of_mem hV hx
  have hcov_rel : Topology.IsUnrestrictedCover (UniformSpace.entourageCover (coverRel 𝒱)) := by
    have : (coverRel 𝒱).IsRefl := isRefl_coverRel_of_isUnrestrictedCover (μ.isUnrestrictedCover h𝒱)
    exact UniformSpace.isUnrestrictedCover_entourageCover (coverRel 𝒱)
  exact μ.mem_of_isRefinement (μ.mem_of_isRefinement h𝒱 hcov_rel h𝒱_ref) hcov href

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.ofUniformSpace_toEntourageUniformSpace`. -/
theorem ofUniformSpace_toUniformSpace [Nonempty X] (μ : CoveringUniformity X) :
    ofUniformSpace μ.toUniformSpace = μ :=
  ofUniformSpace_toEntourageUniformSpace μ

/-- Empty-carrier sharpness for `ofUniformSpace_toEntourageUniformSpace`: on `Empty`,
`ofUniformSpace (indiscrete Empty).toEntourageUniformSpace` equals `discrete Empty`, which is
strictly finer than `indiscrete Empty`. -/
theorem ofUniformSpace_toEntourageUniformSpace_indiscrete_empty :
    ofUniformSpace (indiscrete Empty).toEntourageUniformSpace ≠ indiscrete Empty := by
  intro heq
  have hempty_mem :
      (∅ : Set (Set Empty)) ∈ ofUniformSpace (indiscrete Empty).toEntourageUniformSpace := by
    refine mem_ofUniformSpace_iff.mpr
      ⟨Topology.isUnrestrictedCover_iff.mpr (Set.eq_univ_of_forall fun x ↦ x.elim),
        Set.univ, Filter.univ_mem, Topology.isRefinement_iff.mpr ?_⟩
    rintro _ ⟨x, _⟩
    exact x.elim
  rw [heq, mem_indiscrete_iff] at hempty_mem
  exact hempty_mem

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`CoveringUniformity.ofUniformSpace_toEntourageUniformSpace_indiscrete_empty`. -/
theorem ofUniformSpace_toUniformSpace_indiscrete_empty :
    ofUniformSpace (indiscrete Empty).toUniformSpace ≠ indiscrete Empty :=
  ofUniformSpace_toEntourageUniformSpace_indiscrete_empty

/-- **The Tukey--Weil equivalence**: canonical equivalence `CoveringUniformity X ≃ UniformSpace X`
on any nonempty type $X$. -/
def equivUniformSpace (X : Type u) [Nonempty X] :
    CoveringUniformity X ≃ _root_.UniformSpace X where
  toFun := toEntourageUniformSpace
  invFun := ofUniformSpace
  left_inv := ofUniformSpace_toEntourageUniformSpace
  right_inv := toEntourageUniformSpace_ofUniformSpace

@[simp, grind =]
theorem equivUniformSpace_apply [Nonempty X] (μ : CoveringUniformity X) :
    equivUniformSpace X μ = μ.toEntourageUniformSpace := by rfl

@[simp, grind =]
theorem equivUniformSpace_symm_apply [Nonempty X] (u : _root_.UniformSpace X) :
    (equivUniformSpace X).symm u = ofUniformSpace u := by rfl

/-- `toEntourageUniformSpace` reverses the inclusion order (since finer `UniformSpace` structures
are smaller in Mathlib's `≤`, whereas finer `CoveringUniformity` structures contain more covers).
-/
theorem toEntourageUniformSpace_antitone :
    Antitone (toEntourageUniformSpace : CoveringUniformity X → _root_.UniformSpace X) := by
  intro μ₁ μ₂ h S hS
  obtain ⟨𝒰, h𝒰, hsub⟩ := mem_uniformity_toEntourageUniformSpace_iff.mp hS
  exact mem_uniformity_toEntourageUniformSpace_iff.mpr ⟨𝒰, h h𝒰, hsub⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.toEntourageUniformSpace_antitone`. -/
theorem toUniformSpace_antitone :
    Antitone (toUniformSpace : CoveringUniformity X → _root_.UniformSpace X) :=
  toEntourageUniformSpace_antitone

/-- `ofUniformSpace` reverses the order from `UniformSpace X` to `CoveringUniformity X`. -/
theorem ofUniformSpace_antitone :
    Antitone (ofUniformSpace : _root_.UniformSpace X → CoveringUniformity X) := by
  intro u₁ u₂ h 𝒰 h𝒰
  obtain ⟨hcov, D, hD, href⟩ := mem_ofUniformSpace_iff.mp h𝒰
  exact mem_ofUniformSpace_iff.mpr ⟨hcov, D, h hD, href⟩

/-- On a nonempty type $X$, $\mu_1 \le \mu_2 \iff \mu_2.\mathrm{toEntourageUniformSpace} \le
\mu_1.\mathrm{toEntourageUniformSpace}$. -/
theorem le_iff_toEntourageUniformSpace_le [Nonempty X] {μ₁ μ₂ : CoveringUniformity X} :
    μ₁ ≤ μ₂ ↔ μ₂.toEntourageUniformSpace ≤ μ₁.toEntourageUniformSpace :=
  ⟨fun h ↦ toEntourageUniformSpace_antitone h, fun h ↦ by
    simpa only [ofUniformSpace_toEntourageUniformSpace] using ofUniformSpace_antitone h⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.le_iff_toEntourageUniformSpace_le`. -/
theorem le_iff_toUniformSpace_le [Nonempty X] {μ₁ μ₂ : CoveringUniformity X} :
    μ₁ ≤ μ₂ ↔ μ₂.toUniformSpace ≤ μ₁.toUniformSpace :=
  le_iff_toEntourageUniformSpace_le

/-- `ofUniformSpace` sends the discrete entourage uniformity `⊥` to `discrete X` on every type
$X$. -/
@[simp]
theorem ofUniformSpace_bot (X : Type u) :
    ofUniformSpace (⊥ : _root_.UniformSpace X) = discrete X := by
  have hbot :
      (𝓤[(⊥ : _root_.UniformSpace X)]).HasBasis (· ∈ ({SetRel.id} : Set (SetRel X X))) id := by
    refine Filter.hasBasis_iff.mpr fun S ↦ ?_
    rw [bot_uniformity, Filter.mem_principal]
    simp
  have hbas :=
    hasBasis_ofUniformSpace_image_entourageCover (u := (⊥ : _root_.UniformSpace X)) hbot
  rw [Set.image_singleton, UniformSpace.entourageCover_id] at hbas
  exact hbas.eq_of_same_basis (hasBasis_discrete X)

/-- `toEntourageUniformSpace` sends `discrete X` to `⊥` on every type $X$. -/
@[simp]
theorem toEntourageUniformSpace_discrete (X : Type u) :
    (discrete X).toEntourageUniformSpace = (⊥ : _root_.UniformSpace X) := by
  rw [← ofUniformSpace_bot X, toEntourageUniformSpace_ofUniformSpace]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.toEntourageUniformSpace_discrete`. -/
theorem toUniformSpace_discrete (X : Type u) :
    (discrete X).toUniformSpace = (⊥ : _root_.UniformSpace X) :=
  toEntourageUniformSpace_discrete X

/-- `toEntourageUniformSpace` sends `indiscrete X` to `⊤` on every type $X$. -/
@[simp]
theorem toEntourageUniformSpace_indiscrete (X : Type u) :
    (indiscrete X).toEntourageUniformSpace = (⊤ : _root_.UniformSpace X) := by
  refine _root_.UniformSpace.ext <| Filter.ext fun S ↦ ?_
  rw [((hasBasis_indiscrete X).hasBasis_uniformity_toEntourageUniformSpace).mem_iff, top_uniformity]
  simp [Set.univ_subset_iff]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CoveringUniformity.toEntourageUniformSpace_indiscrete`. -/
theorem toUniformSpace_indiscrete (X : Type u) :
    (indiscrete X).toUniformSpace = (⊤ : UniformSpace X) :=
  toEntourageUniformSpace_indiscrete X

/-- On a nonempty type $X$, `ofUniformSpace` sends the indiscrete entourage uniformity `⊤` to
`indiscrete X`. -/
@[simp]
theorem ofUniformSpace_top (X : Type u) [Nonempty X] :
    ofUniformSpace (⊤ : UniformSpace X) = indiscrete X := by
  rw [← toEntourageUniformSpace_indiscrete X, ofUniformSpace_toEntourageUniformSpace]

/-- Every covering uniformly continuous map is uniformly continuous with respect to the associated
entourage uniformities (unconditionally for all types $X, Y$). -/
theorem IsUniformContinuous.uniformContinuous {μX : CoveringUniformity X}
    {μY : CoveringUniformity Y} {f : X → Y} (hf : IsUniformContinuous μX μY f) :
    UniformContinuous[μX.toEntourageUniformSpace, μY.toEntourageUniformSpace] f := by
  let _ : UniformSpace X := μX.toEntourageUniformSpace
  let _ : UniformSpace Y := μY.toEntourageUniformSpace
  rw [(hasBasis_uniformity_toEntourageUniformSpace μX).uniformContinuous_iff
    (hasBasis_uniformity_toEntourageUniformSpace μY)]
  intro 𝒱 h𝒱
  refine ⟨CoveringUniformity.coverPreimage f 𝒱, hf h𝒱, ?_⟩
  rintro x₁ x₂ ⟨_, hU, hx₁, hx₂⟩
  obtain ⟨V, hV, rfl⟩ := CoveringUniformity.mem_coverPreimage_iff.mp hU
  exact ⟨V, hV, hx₁, hx₂⟩

/-- When $Y$ is nonempty, covering uniform continuity is equivalent to entourage uniform continuity
between the associated `UniformSpace` structures. -/
theorem isUniformContinuous_iff_uniformContinuous [Nonempty Y] {μX : CoveringUniformity X}
    {μY : CoveringUniformity Y} {f : X → Y} :
    IsUniformContinuous μX μY f ↔
      UniformContinuous[μX.toEntourageUniformSpace, μY.toEntourageUniformSpace] f := by
  let _ : UniformSpace X := μX.toEntourageUniformSpace
  let _ : UniformSpace Y := μY.toEntourageUniformSpace
  refine ⟨IsUniformContinuous.uniformContinuous, fun hf 𝒱 h𝒱 ↦ ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hy₀ : y₀ ∈ ⋃₀ 𝒱 := (Topology.isUnrestrictedCover_iff.mp (μY.isUnrestrictedCover h𝒱)).symm ▸
    Set.mem_univ y₀
  obtain ⟨V₀, hV₀, _⟩ := Set.mem_sUnion.mp hy₀
  obtain ⟨𝒱', h𝒱', h𝒱'𝒱⟩ := μY.exists_isBarycentricRefinement h𝒱
  rw [(hasBasis_uniformity_toEntourageUniformSpace μX).uniformContinuous_iff
    (hasBasis_uniformity_toEntourageUniformSpace μY)] at hf
  obtain ⟨𝒰, h𝒰, hrel⟩ := hf 𝒱' h𝒱'
  refine μX.mem_of_isRefinement h𝒰
    (CoveringUniformity.isUnrestrictedCover_coverPreimage f (μY.isUnrestrictedCover h𝒱)) ?_
  refine Topology.isRefinement_iff.mpr fun U hU ↦ ?_
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨f ⁻¹' V₀, CoveringUniformity.mem_coverPreimage_iff.mpr ⟨V₀, hV₀, rfl⟩,
      Set.empty_subset _⟩
  · obtain ⟨V, hV, hstarV⟩ := h𝒱'𝒱 (f x₀)
    refine ⟨f ⁻¹' V, CoveringUniformity.mem_coverPreimage_iff.mpr ⟨V, hV, rfl⟩,
      fun x hx ↦ hstarV ?_⟩
    obtain ⟨V', hV', hfx₀, hfx⟩ := hrel x₀ x ⟨U, hU, hx₀, hx⟩
    exact CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V', hV', hfx₀, hfx⟩

/-- Unconditional equivalence of `UniformContinuous` and `CoveringUniformity.IsUniformContinuous`
on `ofUniformSpace` for arbitrary types $X, Y$. -/
theorem isUniformContinuous_ofUniformSpace_iff {uX : UniformSpace X} {uY : UniformSpace Y}
    {f : X → Y} :
    IsUniformContinuous (ofUniformSpace uX) (ofUniformSpace uY) f ↔
      UniformContinuous[uX, uY] f := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have : Nonempty Y := ⟨f x₀⟩
    rw [isUniformContinuous_iff_uniformContinuous, toEntourageUniformSpace_ofUniformSpace,
      toEntourageUniformSpace_ofUniformSpace]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    constructor
    · intro _ D _
      exact Filter.mem_map.mpr (Filter.univ_mem' fun p ↦ isEmptyElim p.1)
    · intro _ 𝒱 h𝒱
      refine mem_ofUniformSpace_iff.mpr
        ⟨CoveringUniformity.isUnrestrictedCover_coverPreimage f
          ((ofUniformSpace uY).isUnrestrictedCover h𝒱), Set.univ, Filter.univ_mem,
          Topology.isRefinement_iff.mpr ?_⟩
      rintro _ ⟨x, _⟩
      exact isEmptyElim x

end EquivalenceAndFunctoriality

end CoveringUniformity

namespace UniformSpace

/-- **The Weil--Tukey equivalence**: canonical equivalence `UniformSpace X ≃ CoveringUniformity X`
on any nonempty type $X$. -/
def equivCoveringUniformity (X : Type u) [Nonempty X] :
    _root_.UniformSpace X ≃ CoveringUniformity X where
  toFun := CoveringUniformity.ofUniformSpace
  invFun := CoveringUniformity.toEntourageUniformSpace
  left_inv := CoveringUniformity.toEntourageUniformSpace_ofUniformSpace
  right_inv := CoveringUniformity.ofUniformSpace_toEntourageUniformSpace

@[simp, grind =]
theorem equivCoveringUniformity_apply {X : Type u} [Nonempty X] (u : _root_.UniformSpace X) :
    equivCoveringUniformity X u = CoveringUniformity.ofUniformSpace u := by rfl

@[simp, grind =]
theorem equivCoveringUniformity_symm_apply {X : Type u} [Nonempty X] (μ : CoveringUniformity X) :
    (equivCoveringUniformity X).symm μ = μ.toEntourageUniformSpace := by rfl

end UniformSpace

/-! ### Bridges to separated `UniformSpace.CoverUniformity` and non-$T_0$ separation -/

section CoverUniformityBridges

namespace UniformSpace

namespace CoverUniformity

variable {X : Type u}

/-- Forgetful conversion sending any separated ($T_0$) `UniformSpace.CoverUniformity X` to a
general `PaperLib.CoveringUniformity X`. -/
@[expose]
def toCoveringUniformity (Φ : _root_.UniformSpace.CoverUniformity X) : CoveringUniformity X where
  covers := Φ.covers
  nonempty' := Φ.nonempty'
  isCover' 𝒰 h𝒰 := Topology.isUnrestrictedCover_iff.mpr (Φ.isCover' 𝒰 h𝒰)
  inter_refinement' 𝒰₁ h₁ 𝒰₂ h₂ := by
    obtain ⟨𝒱, h𝒱, href₁, href₂⟩ := Φ.directed' 𝒰₁ h₁ 𝒰₂ h₂
    exact ⟨𝒱, h𝒱, Topology.isRefinement_iff.mpr (_root_.UniformSpace.coverRefines_iff.mp href₁),
      Topology.isRefinement_iff.mpr (_root_.UniformSpace.coverRefines_iff.mp href₂)⟩
  barycentric_refinement' 𝒰 h𝒰 := by
    obtain ⟨𝒱, h𝒱, hstar⟩ := Φ.star_refine' 𝒰 h𝒰
    refine ⟨𝒱, h𝒱, ?_⟩
    have hstar' : CoveringUniformity.IsStarRefinement 𝒱 𝒰 := fun V hV ↦ by
      obtain ⟨U, hU, hsub⟩ := _root_.UniformSpace.coverStarRefines_iff.mp hstar V hV
      refine ⟨U, hU, fun y hy ↦ hsub (_root_.UniformSpace.mem_coverSetStar_iff.mpr ?_)⟩
      obtain ⟨V', hV', ⟨x, hxV, hxV'⟩, hyV'⟩ :=
        CoveringUniformity.mem_coverSetStar_iff.mp hy
      exact ⟨x, hxV, V', hV', hxV', hyV'⟩
    exact hstar'.isBarycentricRefinement (Topology.isUnrestrictedCover_iff.mpr (Φ.isCover h𝒱))
  upward_closed' 𝒰 h𝒰 𝒱 h𝒱 href :=
    Φ.upward_closed' 𝒰 𝒱 h𝒰 (Topology.isUnrestrictedCover_iff.mp h𝒱)
      (_root_.UniformSpace.coverRefines_iff.mpr (Topology.isRefinement_iff.mp href))

@[simp, grind =]
theorem mem_toCoveringUniformity_iff {Φ : _root_.UniformSpace.CoverUniformity X}
    {𝒰 : Set (Set X)} :
    𝒰 ∈ toCoveringUniformity Φ ↔ 𝒰 ∈ Φ.covers := by
  exact Iff.rfl

/-- `toCoveringUniformity Φ` induces the same topology as `Φ.inducedTopology`. -/
@[simp]
theorem toCoveringUniformity_inducedTopology (Φ : _root_.UniformSpace.CoverUniformity X) :
    (toCoveringUniformity Φ).toTopologicalSpace = Φ.inducedTopology := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [CoveringUniformity.isOpen_toTopologicalSpace_iff,
    _root_.UniformSpace.CoverUniformity.isOpen_inducedTopology_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun 𝒰 ↦ and_congr_right fun _ ↦ ?_
  have hstar : CoveringUniformity.coverPointStar 𝒰 x = _root_.UniformSpace.coverStar 𝒰 x := by
    ext y
    rw [CoveringUniformity.mem_coverPointStar_iff, _root_.UniformSpace.mem_coverStar_iff]
  rw [hstar]

/-- Compatibility between `UniformSpace.CoverUniformity.toUniformSpace` and
`PaperLib.CoveringUniformity.toEntourageUniformSpace`: for every separated
`Φ : UniformSpace.CoverUniformity X`,
`Φ.toUniformSpace = (toCoveringUniformity Φ).toEntourageUniformSpace`. -/
theorem toUniformSpace_eq_toEntourageUniformSpace (Φ : _root_.UniformSpace.CoverUniformity X) :
    Φ.toUniformSpace = (toCoveringUniformity Φ).toEntourageUniformSpace := by
  let _ : _root_.UniformSpace X := Φ.toUniformSpace
  refine _root_.UniformSpace.ext (Filter.ext fun R ↦ ?_)
  rw [CoveringUniformity.mem_uniformity_toEntourageUniformSpace_iff]
  change R ∈ Filter.generate _ ↔ _
  constructor
  · intro hR
    rw [Filter.mem_generate_iff] at hR
    obtain ⟨t, htsub, htfin, htsubR⟩ := hR
    have hdir : ∃ 𝒰 ∈ Φ.covers, CoveringUniformity.coverRel 𝒰 ⊆ ⋂₀ t := by
      revert htsub
      refine Set.Finite.induction_on t htfin ?_ ?_
      · intro _
        obtain ⟨𝒰, h𝒰⟩ := Φ.nonempty'
        exact ⟨𝒰, h𝒰, by simp⟩
      · intro E s _ _ ih htsub'
        obtain ⟨𝒰₁, h𝒰₁, hE₁⟩ := htsub' (Set.mem_insert E s)
        obtain ⟨𝒰₂, h𝒰₂, hs⟩ := ih fun F hF ↦ htsub' (Set.mem_insert_of_mem _ hF)
        obtain ⟨𝒱, h𝒱, href₁, href₂⟩ := Φ.directed' 𝒰₁ h𝒰₁ 𝒰₂ h𝒰₂
        refine ⟨𝒱, h𝒱, ?_⟩
        rw [Set.sInter_insert]
        refine Set.subset_inter ?_ ?_
        · intro ⟨x, y⟩ hxy
          rw [← hE₁]
          obtain ⟨V, hV, hxV, hyV⟩ := hxy
          obtain ⟨U, hU, hVU⟩ := _root_.UniformSpace.coverRefines_iff.mp href₁ V hV
          exact _root_.UniformSpace.mem_coverStar_iff.mpr ⟨U, hU, hVU hxV, hVU hyV⟩
        · exact (CoveringUniformity.coverRel_mono_of_isRefinement
            (Topology.isRefinement_iff.mpr (_root_.UniformSpace.coverRefines_iff.mp href₂))).trans
            hs
    obtain ⟨𝒰, h𝒰, h𝒰t⟩ := hdir
    exact ⟨𝒰, h𝒰, h𝒰t.trans htsubR⟩
  · rintro ⟨𝒰, h𝒰, hsub⟩
    refine Filter.mem_of_superset (Filter.mem_generate_of_mem ⟨𝒰, h𝒰, rfl⟩) ?_
    rintro ⟨x, y⟩ hxy
    apply hsub
    obtain ⟨U, hU, hxU, hyU⟩ := _root_.UniformSpace.mem_coverStar_iff.mp hxy
    exact ⟨U, hU, hxU, hyU⟩

end CoverUniformity

end UniformSpace

namespace CoveringUniformity

variable {X : Type u}

/-- Upgrade a `PaperLib.CoveringUniformity X` satisfying the $T_0$ point-star separation property to
a separated `UniformSpace.CoverUniformity X`. -/
def toCoverUniformity (μ : CoveringUniformity X)
    (ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ _root_.UniformSpace.coverStar 𝒰 y) :
    _root_.UniformSpace.CoverUniformity X where
  covers := μ.covers
  nonempty' := μ.nonempty'
  isCover' _ h𝒰 := Topology.isUnrestrictedCover_iff.mp (μ.isUnrestrictedCover h𝒰)
  upward_closed' _ 𝒱 h𝒰 h𝒱cov href :=
    μ.mem_of_isRefinement h𝒰 (Topology.isUnrestrictedCover_iff.mpr h𝒱cov)
      (Topology.isRefinement_iff.mpr (_root_.UniformSpace.coverRefines_iff.mp href))
  directed' _ h₁ _ h₂ := by
    obtain ⟨𝒲, h𝒲, href₁, href₂⟩ := μ.exists_common_refinement h₁ h₂
    exact ⟨𝒲, h𝒲, _root_.UniformSpace.coverRefines_iff.mpr (Topology.isRefinement_iff.mp href₁),
      _root_.UniformSpace.coverRefines_iff.mpr (Topology.isRefinement_iff.mp href₂)⟩
  star_refine' _ h𝒰 := by
    obtain ⟨𝒱, h𝒱, hstar⟩ := μ.exists_isStarRefinement h𝒰
    refine ⟨𝒱, h𝒱, _root_.UniformSpace.coverStarRefines_iff.mpr fun V hV ↦ ?_⟩
    obtain ⟨U, hU, hsub⟩ := hstar V hV
    refine ⟨U, hU, fun y hy ↦ hsub (CoveringUniformity.mem_coverSetStar_iff.mpr ?_)⟩
    obtain ⟨x, hxV, V', hV', hxV', hyV'⟩ := _root_.UniformSpace.mem_coverSetStar_iff.mp hy
    exact ⟨V', hV', ⟨x, hxV, hxV'⟩, hyV'⟩
  t0' := ht0

@[simp, grind =]
theorem mem_toCoverUniformity_iff {μ : CoveringUniformity X}
    {ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ _root_.UniformSpace.coverStar 𝒰 y}
    {𝒰 : Set (Set X)} :
    𝒰 ∈ (μ.toCoverUniformity ht0).covers ↔ 𝒰 ∈ μ := by
  exact Iff.rfl

/-- `μ.toCoverUniformity ht0` induces the same topology as `μ.toTopologicalSpace`. -/
@[simp]
theorem toCoverUniformity_inducedTopology (μ : CoveringUniformity X)
    (ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ _root_.UniformSpace.coverStar 𝒰 y) :
    (μ.toCoverUniformity ht0).inducedTopology = μ.toTopologicalSpace :=
  (UniformSpace.CoverUniformity.toCoveringUniformity_inducedTopology
    (μ.toCoverUniformity ht0)).symm

/-- Round-trip `UniformSpace.CoverUniformity.toCoveringUniformity (μ.toCoverUniformity ht0) = μ`.
-/
@[simp]
theorem toCoverUniformity_toCoveringUniformity (μ : CoveringUniformity X)
    (ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ _root_.UniformSpace.coverStar 𝒰 y) :
    UniformSpace.CoverUniformity.toCoveringUniformity (μ.toCoverUniformity ht0) = μ := by
  ext 𝒰
  rfl

/-- Round-trip `(UniformSpace.CoverUniformity.toCoveringUniformity Φ).toCoverUniformity Φ.t0' = Φ`.
-/
@[simp]
theorem toCoveringUniformity_toCoverUniformity (Φ : _root_.UniformSpace.CoverUniformity X) :
    (UniformSpace.CoverUniformity.toCoveringUniformity Φ).toCoverUniformity Φ.t0' = Φ := by
  ext 𝒰
  rfl

/-- Compatibility between `(μ.toCoverUniformity ht0).toUniformSpace` and
`μ.toEntourageUniformSpace`. -/
@[simp]
theorem toCoverUniformity_toUniformSpace (μ : CoveringUniformity X)
    (ht0 : ∀ x y : X, x ≠ y → ∃ 𝒰 ∈ μ, x ∉ _root_.UniformSpace.coverStar 𝒰 y) :
    (μ.toCoverUniformity ht0).toUniformSpace = μ.toEntourageUniformSpace := by
  rw [UniformSpace.CoverUniformity.toUniformSpace_eq_toEntourageUniformSpace,
    toCoverUniformity_toCoveringUniformity]

/-- Strict generality witness separating `PaperLib.CoveringUniformity` (and
`PaperLib.CoveringUniformity.toEntourageUniformSpace`) from `UniformSpace.CoverUniformity` (and
`UniformSpace.CoverUniformity.toUniformSpace`): `indiscrete Bool` is a valid
`PaperLib.CoveringUniformity Bool` whose induced topology is indiscrete `⊤` and hence not $T_0$, so
it fails the $T_0$ axiom `UniformSpace.CoverUniformity.t0'`. -/
theorem indiscreteBool_not_t0Space :
    ¬ @T0Space Bool (indiscrete Bool).toTopologicalSpace ∧
      ¬ ∃ Φ : _root_.UniformSpace.CoverUniformity Bool,
        UniformSpace.CoverUniformity.toCoveringUniformity Φ = indiscrete Bool := by
  refine ⟨?_, ?_⟩
  · intro ht0
    let _ : TopologicalSpace Bool := (indiscrete Bool).toTopologicalSpace
    have htop : (⊤ : TopologicalSpace Bool) = (indiscrete Bool).toTopologicalSpace :=
      (toTopologicalSpace_indiscrete Bool).symm
    have hind : @Inseparable Bool (indiscrete Bool).toTopologicalSpace false true := by
      rw [← htop]
      exact (@inseparable_iff_forall_isOpen Bool ⊤ false true).mpr fun s hs ↦ by
        rw [TopologicalSpace.isOpen_top_iff] at hs
        rcases hs with rfl | rfl <;> simp
    exact Bool.false_ne_true (T0Space.t0 hind)
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨𝒰, h𝒰, hnot⟩ := Φ.t0' false true Bool.false_ne_true
    have hmem : 𝒰 ∈ indiscrete Bool :=
      hΦ ▸ (UniformSpace.CoverUniformity.mem_toCoveringUniformity_iff.mpr h𝒰)
    have huniv : Set.univ ∈ 𝒰 := mem_indiscrete_iff.mp hmem
    exact hnot (_root_.UniformSpace.mem_coverStar_iff.mpr ⟨Set.univ, huniv, trivial, trivial⟩)

end CoveringUniformity

end CoverUniformityBridges

/-! ### Pseudometric Lebesgue-number bases and concrete benchmarks on $\mathbb{R}$ -/

namespace CoveringUniformity

section MetricAndRealBenchmarks

/-- The open $\varepsilon$-ball family $\{\mathrm{ball}(x, \varepsilon) \mid x \in X\}$ on a
pseudometric space $X$. -/
def metricBallCover (X : Type u) [PseudoMetricSpace X] (ε : ℝ) : Set (Set X) :=
  {U : Set X | ∃ x : X, U = Metric.ball x ε}

theorem metricBallCover_def (X : Type u) [PseudoMetricSpace X] (ε : ℝ) :
    metricBallCover X ε = {U : Set X | ∃ x : X, U = Metric.ball x ε} := by rfl

@[grind =]
theorem mem_metricBallCover_iff {X : Type u} [PseudoMetricSpace X] {ε : ℝ} {U : Set X} :
    U ∈ metricBallCover X ε ↔ ∃ x : X, U = Metric.ball x ε := by exact Iff.rfl

private theorem entourageCover_dist_lt_eq_metricBallCover (X : Type u) [PseudoMetricSpace X]
    (ε : ℝ) :
    UniformSpace.entourageCover {p : X × X | dist p.1 p.2 < ε} =
      CoveringUniformity.metricBallCover X ε := by
  ext U
  simp only [UniformSpace.mem_entourageCover_iff, CoveringUniformity.mem_metricBallCover_iff]
  refine exists_congr fun x ↦ ?_
  have hslice : UniformSpace.entourageSlice {p : X × X | dist p.1 p.2 < ε} x = Metric.ball x ε := by
    ext y
    simp [Metric.mem_ball, dist_comm]
  rw [hslice]

/-- On any pseudometric space $X$, the open $\varepsilon$-ball covers (`ε > 0`) form a basis for
`ofUniformSpace (inferInstance : UniformSpace X)`. -/
theorem hasBasis_ofUniformSpace_metricBallCover (X : Type u) [PseudoMetricSpace X] :
    (ofUniformSpace (inferInstance : _root_.UniformSpace X)).HasBasis
      {𝒞 : Set (Set X) | ∃ ε > 0, CoveringUniformity.metricBallCover X ε = 𝒞} := by
  have hbas := hasBasis_ofUniformSpace_of_hasBasis
    (u := (inferInstance : _root_.UniformSpace X)) Metric.uniformity_basis_dist
  convert hbas using 1
  ext 𝒞
  simp only [Set.mem_ofPred_eq, entourageCover_dist_lt_eq_metricBallCover]

/-- For every `ε > 0`, `PaperLib.CoveringUniformity.metricBallCover X ε` belongs to
`ofUniformSpace (inferInstance : UniformSpace X)`. -/
theorem metricBallCover_mem_ofUniformSpace (X : Type u) [PseudoMetricSpace X] {ε : ℝ}
    (hε : 0 < ε) :
    CoveringUniformity.metricBallCover X ε ∈
      ofUniformSpace (inferInstance : _root_.UniformSpace X) :=
  (hasBasis_ofUniformSpace_metricBallCover X).mem_of_mem ⟨ε, hε, rfl⟩

/-- Lebesgue-number characterization of uniform covers on a pseudometric space $X$: a family
$\mathcal{U}$ belongs to `ofUniformSpace` if and only if $\mathcal{U}$ covers $X$ and admits some
`ε > 0` such that every open ball `Metric.ball x ε` lies in a member of $\mathcal{U}$. -/
theorem mem_ofUniformSpace_iff_exists_metricBallCover {X : Type u} [PseudoMetricSpace X]
    {𝒰 : Set (Set X)} :
    𝒰 ∈ ofUniformSpace (inferInstance : _root_.UniformSpace X) ↔
      Topology.IsUnrestrictedCover 𝒰 ∧
        ∃ ε > 0, Topology.IsRefinement (CoveringUniformity.metricBallCover X ε) 𝒰 := by
  rw [(hasBasis_ofUniformSpace_metricBallCover X).mem_iff]
  simp only [Set.mem_ofPred_eq, exists_exists_and_eq_and]

/-- **Positive benchmark on $\mathbb{R}$**: for every $\varepsilon > 0$, the open $\varepsilon$-ball
cover `{U : Set ℝ | ∃ x : ℝ, U = Metric.ball x ε}` belongs to the Euclidean covering uniformity
`ofUniformSpace (inferInstance : UniformSpace ℝ)`. -/
theorem metricBallCover_real_mem_ofUniformSpace {ε : ℝ} (hε : 0 < ε) :
    {U : Set ℝ | ∃ x : ℝ, U = Metric.ball x ε} ∈
      ofUniformSpace (inferInstance : _root_.UniformSpace ℝ) := by
  exact metricBallCover_mem_ofUniformSpace ℝ hε

/-- The Euclidean covering uniformity on $\mathbb{R}$ is strictly finer than `indiscrete ℝ`. -/
theorem ofUniformSpace_real_ne_indiscrete :
    ofUniformSpace (inferInstance : _root_.UniformSpace ℝ) ≠ indiscrete ℝ := by
  intro heq
  have hmem := metricBallCover_real_mem_ofUniformSpace (ε := 1) zero_lt_one
  rw [heq, mem_indiscrete_iff] at hmem
  obtain ⟨x, hx⟩ := hmem
  have h2 : x + 2 ∈ Metric.ball x 1 := hx ▸ Set.mem_univ (x + 2)
  rw [Metric.mem_ball, Real.dist_eq] at h2
  have habs : |(x + 2) - x| = 2 := by
    rw [show (x + 2) - x = 2 by ring]
    norm_num
  linarith

/-- **Negative benchmark on $\mathbb{R}$**: the singleton cover `{{x} | x : ℝ}` does not belong to
`ofUniformSpace (inferInstance : UniformSpace ℝ)`. -/
theorem singletonCover_real_notMem_ofUniformSpace :
    singletonCover ℝ ∉ ofUniformSpace (inferInstance : _root_.UniformSpace ℝ) := by
  intro hmem
  obtain ⟨_, ε, hε, href⟩ := mem_ofUniformSpace_iff_exists_metricBallCover.mp hmem
  obtain ⟨U, hU, hsub⟩ :=
    Topology.isRefinement_iff.mp href (Metric.ball 0 ε) ⟨0, rfl⟩
  obtain ⟨z, rfl⟩ := mem_singletonCover_iff.mp hU
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hz0 : (0 : ℝ) = z := Set.mem_singleton_iff.mp (hsub h0)
  have hzhalf : ε / 2 = z := Set.mem_singleton_iff.mp (hsub hhalf)
  linarith

/-- The Euclidean covering uniformity on $\mathbb{R}$ is strictly coarser than `discrete ℝ`. -/
theorem ofUniformSpace_real_ne_discrete :
    ofUniformSpace (inferInstance : _root_.UniformSpace ℝ) ≠ discrete ℝ := by
  intro heq
  apply singletonCover_real_notMem_ofUniformSpace
  rw [heq, mem_discrete_iff]
  exact isUnrestrictedCover_singletonCover ℝ

/-- **Topological-vs-uniform negative benchmark on $\mathbb{R}$**: there exists a genuine open
cover of $\mathbb{R}$ (namely $\{\mathrm{ball}(x, (1 + |x|)^{-1}) \mid x \in \mathbb{R}\}$) that
does not belong to `ofUniformSpace (inferInstance : UniformSpace ℝ)`. -/
theorem exists_open_cover_real_notMem_ofUniformSpace :
    ∃ 𝒰 : Set (Set ℝ), Topology.IsUnrestrictedCover 𝒰 ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      𝒰 ∉ ofUniformSpace (inferInstance : _root_.UniformSpace ℝ) := by
  let r : ℝ → ℝ := fun x ↦ 1 / (1 + |x|)
  have hr_pos : ∀ x : ℝ, 0 < r x := fun x ↦
    div_pos one_pos (by positivity)
  have hr_le_one : ∀ x : ℝ, r x ≤ 1 := fun x ↦
    div_le_one_of_le₀ (by linarith [abs_nonneg x]) (by positivity)
  let 𝒰 : Set (Set ℝ) := {U : Set ℝ | ∃ x : ℝ, U = Metric.ball x (r x)}
  refine ⟨𝒰, ?_, ?_, ?_⟩
  · refine Topology.isUnrestrictedCover_iff.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    exact Set.mem_sUnion.mpr ⟨Metric.ball x (r x), ⟨x, rfl⟩, Metric.mem_ball_self (hr_pos x)⟩
  · rintro _ ⟨x, rfl⟩
    exact Metric.isOpen_ball
  · intro hmem
    obtain ⟨_, ε, hε, href⟩ := mem_ofUniformSpace_iff_exists_metricBallCover.mp hmem
    let x₀ : ℝ := 2 + 2 / ε
    obtain ⟨_, ⟨x, rfl⟩, hsub⟩ :=
      Topology.isRefinement_iff.mp href (Metric.ball x₀ ε) ⟨x₀, rfl⟩
    have hx₀_mem : x₀ ∈ Metric.ball x (r x) := hsub (Metric.mem_ball_self hε)
    rw [Metric.mem_ball, Real.dist_eq] at hx₀_mem
    have hx_gt : 1 + 2 / ε < x := by
      have h1 := (abs_lt.mp hx₀_mem).2
      have h2 := hr_le_one x
      linarith
    have hx_pos : 0 < x := by
      have : 0 < 2 / ε := div_pos two_pos hε
      linarith
    have hr_lt : r x < ε / 2 := by
      have hden : 2 / ε < 1 + |x| := by
        rw [abs_of_pos hx_pos]
        linarith
      rw [show r x = 1 / (1 + |x|) from rfl, div_lt_iff₀ (by positivity)]
      have hmul : (2 / ε) * (ε / 2) < (1 + |x|) * (ε / 2) :=
        mul_lt_mul_of_pos_right hden (half_pos hε)
      have hcancel : (2 / ε) * (ε / 2) = 1 := by
        field_simp [hε.ne']
      linarith
    have ha_mem : x₀ - ε / 2 ∈ Metric.ball x (r x) := by
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, show (x₀ - ε / 2) - x₀ = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    have hb_mem : x₀ + ε / 2 ∈ Metric.ball x (r x) := by
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, show (x₀ + ε / 2) - x₀ = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith
    have hdist_ab : dist (x₀ - ε / 2) (x₀ + ε / 2) = ε := by
      rw [Real.dist_eq, show (x₀ - ε / 2) - (x₀ + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε]
    have htri : dist (x₀ - ε / 2) (x₀ + ε / 2) ≤
        dist (x₀ - ε / 2) x + dist x (x₀ + ε / 2) := dist_triangle _ _ _
    rw [Metric.mem_ball] at ha_mem hb_mem
    rw [dist_comm x (x₀ + ε / 2)] at htri
    linarith

end MetricAndRealBenchmarks

end CoveringUniformity

end PaperLib
