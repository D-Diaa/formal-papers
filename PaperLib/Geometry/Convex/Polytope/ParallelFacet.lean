/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Polygon.Regular.Basic

import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
import TauCeti.Analysis.Convex.Exposed

/-!
# Unpaired Facets of Simplices, Odd-Facet Polytope Theory, and Convex Polygons

Affine, normal-cone, combinatorial, and planar polygonal theory of unpaired facets of convex
polytopes (`Convex.HasUnpairedFacet`), built directly on `Convex.IsFacet`, `Convex.normalCone`,
`Convex.IsSimplex`, and `Polygon.IsStrictlyPosConvex`. All definitions and theorems are established
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unpaired facets and affine/symmetry properties** (`Convex.HasUnpairedFacet`): a subset
  $P \subseteq E$ has an unpaired facet if some facet $F_0$ of $P$ satisfies
  $\mathrm{dir}(F) \ne \mathrm{dir}(F_0)$ for every other facet $F \ne F_0$ of $P$. Having an
  unpaired facet is invariant under continuous affine equivalences, translations, linear isometry
  equivalences, and finite-dimensional affine equivalences, and is obstructed by central symmetry
  on convex sets with nonempty interior (`Convex.not_hasUnpairedFacet_of_centrally_symmetric`).
- **Outward-normal characterization of parallel facets**: for a full-dimensional polytope $P$ in a
  finite-dimensional real inner product space, two facets $F_1, F_2$ with unit outward normals
  $u_1 \in N_P(F_1)$ and $u_2 \in N_P(F_2)$ satisfy
  $\mathrm{dir}(F_1) = \mathrm{dir}(F_2) \iff u_1 = u_2 \lor u_1 = -u_2$
  (`Convex.IsPolytope.direction_affineSpan_facet_eq_iff`), and when $F_1 \ne F_2$,
  $\mathrm{dir}(F_1) = \mathrm{dir}(F_2) \iff u_1 = -u_2$
  (`Convex.IsPolytope.direction_affineSpan_facet_eq_iff_of_ne`).
- **Simplices and odd-facet polytopes**: in dimension $\dim_{\mathbb{R}} E \ge 2$, any two distinct
  facets of a full-dimensional simplex have distinct direction subspaces
  (`Convex.IsSimplex.forall_isFacet_direction_ne`), so every simplex has an unpaired facet
  (`Convex.IsSimplex.hasUnpairedFacet`). Moreover, every full-dimensional polytope with an odd
  number of facets has an unpaired facet (`Convex.IsPolytope.hasUnpairedFacet_of_odd_facets`).
- **Strictly positively convex planar polygons**: for `poly : Polygon E n` with
  `poly.IsStrictlyPosConvex o`, the map `i ↦ poly.edgeSet ℝ i` is a bijection from `Fin n` onto the
  facets of `poly.hull ℝ` (`Polygon.IsStrictlyPosConvex.isFacet_edgeSet`,
  `Polygon.IsStrictlyPosConvex.facet_eq_edgeSet`, `Polygon.IsStrictlyPosConvex.ncard_facets_hull`),
  so `poly.hull ℝ` has an unpaired facet whenever `Odd n`
  (`Polygon.IsStrictlyPosConvex.hasUnpairedFacet_of_odd`).
- **Concrete positive and sharpness witnesses**: `TauCeti.fullSimplex 2` and
  `(Polygon.regular 5 0 1 0).hull ℝ` have unpaired facets, whereas `Convex.symmUnitCube 2` has $4$
  facets in $2$ antipodal parallel pairs and no unpaired facet, and `[0, 1] ⊂ ℝ` is a $1$-simplex
  with no unpaired facet.

## Main definitions

- `Convex.HasUnpairedFacet`: predicate asserting that a set has a facet whose affine-span direction
  subspace differs from that of every other facet.

## Main results

- `Convex.hasUnpairedFacet_def`, `Convex.hasUnpairedFacet_iff`
- `Convex.hasUnpairedFacet_image_continuousAffineEquiv`, `Convex.HasUnpairedFacet.vadd`,
  `Convex.hasUnpairedFacet_vadd_iff`, `Convex.hasUnpairedFacet_image_linearIsometryEquiv`,
  `Convex.hasUnpairedFacet_image_affineEquiv`
- `Convex.not_hasUnpairedFacet_of_neg_eq`, `Convex.not_hasUnpairedFacet_of_centrally_symmetric`
- `Convex.IsPolytope.direction_affineSpan_facet_eq_iff`,
  `Convex.IsPolytope.direction_affineSpan_facet_eq_iff_of_ne`
- `Convex.IsSimplex.forall_isFacet_direction_ne`, `Convex.IsSimplex.hasUnpairedFacet`
- `Convex.IsPolytope.hasUnpairedFacet_of_odd_facets`
- `Polygon.hull_isPolytope`, `Polygon.IsStrictlyPosConvex.isFacet_edgeSet`,
  `Polygon.IsStrictlyPosConvex.facet_eq_edgeSet`, `Polygon.IsStrictlyPosConvex.edgeSet_injective`,
  `Polygon.IsStrictlyPosConvex.ncard_facets_hull`,
  `Polygon.IsStrictlyPosConvex.hasUnpairedFacet_of_odd`
- `Convex.hasUnpairedFacet_fullSimplex_two`, `Polygon.hasUnpairedFacet_regular_five`,
  `Convex.isPolytope_symmUnitCube_two`, `Convex.ncard_facets_symmUnitCube_two`,
  `Convex.not_hasUnpairedFacet_symmUnitCube`, `Convex.not_hasUnpairedFacet_symmUnitCube_two`,
  `Convex.not_hasUnpairedFacet_Icc_zero_one`

## Implementation notes

Paired 1-to-1 with the textbook outline.

## References

* R. Schneider, *Convex bodies: the Brunn-Minkowski theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  Section 2.4, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, zbl:1287.52001.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Unpaired facets, affine invariance, and central-symmetry obstruction -/

private lemma direction_affineSpan_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (S : Set E) :
    (affineSpan ℝ (e '' S)).direction = (affineSpan ℝ S).direction.map e.linear.toLinearMap := by
  rw [show e '' S = e.toAffineMap '' S from rfl, ← AffineSubspace.map_span,
    AffineSubspace.map_direction]
  rfl

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `P ⊆ E` **has an unpaired facet** if there exists a facet `F₀` of `P` whose affine
span has direction subspace distinct from that of every other facet `F ≠ F₀` of `P`. -/
@[expose]
def HasUnpairedFacet (P : Set E) : Prop :=
  ∃ F₀ : Set E, IsFacet P F₀ ∧
    ∀ F : Set E, IsFacet P F → F ≠ F₀ →
      (affineSpan ℝ F).direction ≠ (affineSpan ℝ F₀).direction

/-- Definitional unfolding of `Convex.HasUnpairedFacet`. -/
theorem hasUnpairedFacet_def (P : Set E) :
    HasUnpairedFacet P = (∃ F₀ : Set E, IsFacet P F₀ ∧
      ∀ F : Set E, IsFacet P F → F ≠ F₀ →
        (affineSpan ℝ F).direction ≠ (affineSpan ℝ F₀).direction) :=
  rfl

/-- Characterization of `Convex.HasUnpairedFacet`. -/
@[simp, grind =]
theorem hasUnpairedFacet_iff {P : Set E} :
    HasUnpairedFacet P ↔ ∃ F₀ : Set E, IsFacet P F₀ ∧
      ∀ F : Set E, IsFacet P F → F ≠ F₀ →
        (affineSpan ℝ F).direction ≠ (affineSpan ℝ F₀).direction :=
  Iff.rfl

private lemma hasUnpairedFacet_of_continuousAffineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (e : E ≃ᴬ[ℝ] F) {P : Set E} (h : HasUnpairedFacet P) :
    HasUnpairedFacet (e '' P) := by
  obtain ⟨F₀, hF₀, hpair⟩ := h
  refine ⟨e '' F₀, (isFacet_image_continuousAffineEquiv e P F₀).mpr hF₀, fun G hG hGne hdir ↦ ?_⟩
  let Q : Set E := e.symm '' G
  have heQ : e '' Q = G := by ext y; simp [Q]
  have hQ_fac : IsFacet P Q :=
    (isFacet_image_continuousAffineEquiv e P Q).mp (heQ.symm ▸ hG)
  have hQ_ne : Q ≠ F₀ := fun hEq ↦ hGne (heQ.symm.trans (congrArg (e '' ·) hEq))
  refine hpair Q hQ_fac hQ_ne ?_
  rw [← heQ, show (e : E → F) '' Q = (e.toAffineEquiv : E → F) '' Q from rfl,
    show (e : E → F) '' F₀ = (e.toAffineEquiv : E → F) '' F₀ from rfl,
    direction_affineSpan_image_affineEquiv e.toAffineEquiv,
    direction_affineSpan_image_affineEquiv e.toAffineEquiv] at hdir
  ext v
  simpa [Submodule.mem_map] using SetLike.ext_iff.mp hdir (e.toAffineEquiv.linear v)

/-- Continuous affine equivalences preserve and reflect `Convex.HasUnpairedFacet`. -/
theorem hasUnpairedFacet_image_continuousAffineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (e : E ≃ᴬ[ℝ] F) (P : Set E) :
    HasUnpairedFacet (e '' P) ↔ HasUnpairedFacet P := by
  refine ⟨fun h ↦ ?_, hasUnpairedFacet_of_continuousAffineEquiv e⟩
  have hback := hasUnpairedFacet_of_continuousAffineEquiv e.symm h
  rwa [show e.symm '' (e '' P) = P by ext; simp] at hback

/-- Translation preserves and reflects `Convex.HasUnpairedFacet`. -/
theorem hasUnpairedFacet_vadd_iff [IsTopologicalAddGroup E] (v : E) (P : Set E) :
    HasUnpairedFacet (v +ᵥ P) ↔ HasUnpairedFacet P := by
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E v
  have himg : e '' P = v +ᵥ P := by ext; rfl
  rw [← himg]
  exact hasUnpairedFacet_image_continuousAffineEquiv e P

/-- Translation preserves `Convex.HasUnpairedFacet`. -/
theorem HasUnpairedFacet.vadd [IsTopologicalAddGroup E] {P : Set E} (h : HasUnpairedFacet P)
    (v : E) : HasUnpairedFacet (v +ᵥ P) :=
  (hasUnpairedFacet_vadd_iff v P).mpr h

end Basic

section NormedInvarianceAndSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear isometry equivalences preserve and reflect `Convex.HasUnpairedFacet`. -/
theorem hasUnpairedFacet_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    HasUnpairedFacet (e '' P) ↔ HasUnpairedFacet P :=
  hasUnpairedFacet_image_continuousAffineEquiv e.toContinuousLinearEquiv.toContinuousAffineEquiv P

/-- In finite-dimensional real normed spaces, affine equivalences preserve and reflect
`Convex.HasUnpairedFacet`. -/
theorem hasUnpairedFacet_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    HasUnpairedFacet (e '' P) ↔ HasUnpairedFacet P :=
  hasUnpairedFacet_image_continuousAffineEquiv
    { toAffineEquiv := e
      continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional } P

private lemma direction_affineSpan_neg (S : Set E) :
    (affineSpan ℝ (-S)).direction = (affineSpan ℝ S).direction := by
  rw [direction_affineSpan, direction_affineSpan]
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ vectorSpan ℝ S
    rw [show a - b = -((-a) - (-b)) by abel]
    exact (vectorSpan ℝ S).neg_mem (vsub_mem_vectorSpan ℝ ha hb)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ vectorSpan ℝ (-S)
    have hmem : (-a) - (-b) ∈ vectorSpan ℝ (-S) :=
      vsub_mem_vectorSpan ℝ (Set.neg_mem_neg.mpr ha) (Set.neg_mem_neg.mpr hb)
    rw [show a - b = -((-a) - (-b)) by abel]
    exact (vectorSpan ℝ (-S)).neg_mem hmem

/-- **Origin-symmetry obstruction**: an origin-symmetric convex set (`-K = K`) with nonempty
interior in a real normed space has no unpaired facet. -/
theorem not_hasUnpairedFacet_of_neg_eq {K : Set E} (hK : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hneg : -K = K) :
    ¬ HasUnpairedFacet K := by
  rintro ⟨F₀, hF₀, hpair⟩
  obtain ⟨p, hp⟩ := hKint
  have hneg_p : -p ∈ interior K := by
    have hmem : -p ∈ (Homeomorph.neg E) '' interior K := ⟨p, hp, rfl⟩
    rw [Homeomorph.image_interior] at hmem
    simpa [Set.image_neg_eq_neg, hneg] using hmem
  have h0_int : (0 : E) ∈ interior K := by
    simpa using hK.interior hp hneg_p (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnegF₀_fac : IsFacet K (-F₀) := by
    have himgP : (LinearIsometryEquiv.neg ℝ (E := E)) '' K = K := by
      simpa [Set.image_neg_eq_neg] using hneg
    have himgF : (LinearIsometryEquiv.neg ℝ (E := E)) '' F₀ = -F₀ := by
      ext x; simp
    rw [← himgP, ← himgF]
    exact (isFacet_image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) K F₀).mpr hF₀
  have hne : -F₀ ≠ F₀ := by
    intro heq
    obtain ⟨x₀, hx₀⟩ := hF₀.nonempty
    have hnx₀ : -x₀ ∈ F₀ := heq ▸ Set.neg_mem_neg.mpr hx₀
    have h0F₀ : (0 : E) ∈ F₀ := by
      simpa using (hF₀.isFace.convex hK) hx₀ hnx₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨l, hl⟩ := hF₀.isFace hF₀.nonempty
    have hl_le : ∀ z ∈ K, l z ≤ 0 := by
      intro z hz
      have h0mem : (0 : E) ∈ {y ∈ K | ∀ w ∈ K, l w ≤ l y} := hl ▸ h0F₀
      simpa using h0mem.2 z hz
    have hl_zero : l = 0 := by
      ext w
      simp only [zero_apply]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
      let t : ℝ := ε / (2 * (‖w‖ + 1))
      have ht : 0 < t := div_pos hε (by positivity)
      have htw_mem : t • w ∈ K := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
        nlinarith [norm_nonneg w]
      have hntw_mem : (-t) • w ∈ K := by
        rw [neg_smul, ← hneg]
        exact Set.neg_mem_neg.mpr htw_mem
      have h1 : t * l w ≤ 0 := by simpa [map_smul] using hl_le (t • w) htw_mem
      have h2 : (-t) * l w ≤ 0 := by simpa [map_smul] using hl_le ((-t) • w) hntw_mem
      nlinarith
    refine hF₀.ne ?_
    rw [hl, hl_zero]
    ext y
    simp
  exact hpair (-F₀) hnegF₀_fac hne (direction_affineSpan_neg F₀)

/-- **Central-symmetry obstruction**: a centrally symmetric convex set (`∃ c, c +ᵥ (-K) = K`) with
nonempty interior in a real normed space has no unpaired facet. -/
theorem not_hasUnpairedFacet_of_centrally_symmetric {K : Set E} (hK : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hsym : ∃ c : E, c +ᵥ (-K) = K) :
    ¬ HasUnpairedFacet K := by
  obtain ⟨c, hc⟩ := hsym
  let v : E := -((1 / 2 : ℝ) • c)
  rw [← hasUnpairedFacet_vadd_iff v K]
  refine not_hasUnpairedFacet_of_neg_eq (hK.vadd v) ?_ ?_
  · obtain ⟨p, hp⟩ := hKint
    exact ⟨v +ᵥ p, by rw [interior_vadd]; exact Set.vadd_mem_vadd_set hp⟩
  · ext x
    simp only [Set.mem_neg, mem_vadd_set, vadd_eq_add]
    have hcy {y : E} (hyK : y ∈ K) : c - y ∈ K := by
      rw [← hc]
      exact ⟨-y, Set.neg_mem_neg.mpr hyK, (sub_eq_add_neg c y).symm⟩
    constructor
    · rintro ⟨y, hyK, hyx⟩
      refine ⟨c - y, hcy hyK, ?_⟩
      have hsum : v + (c - y) = -(v + y) := by dsimp [v]; module
      rw [hsum, hyx, neg_neg]
    · rintro ⟨y, hyK, rfl⟩
      refine ⟨c - y, hcy hyK, ?_⟩
      dsimp [v]; module

end NormedInvarianceAndSymmetry

/-! ### 2. Outward-normal characterization of parallel facets -/

section NormalParallelCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma orthogonal_vectorSpan_eq_span_unit_normal {P F : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ normalCone P F) :
    (vectorSpan ℝ F)ᗮ = Submodule.span ℝ {u} := by
  rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty]
  have hray := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).2
  refine le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hu_mem)))
  rw [Submodule.span_le]
  intro v hv
  obtain ⟨r, -, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ v = r • u := by rwa [hray] at hv
  exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩

/-- **Outward-normal characterization of parallel facets**: for a convex polytope `P` with nonempty
interior in a finite-dimensional real inner product space, if `F₁, F₂` are facets of `P` with unit
outward normals `u₁ ∈ normalCone P F₁` and `u₂ ∈ normalCone P F₂`, then `F₁` and `F₂` have equal
direction subspaces if and only if `u₁ = u₂ ∨ u₁ = -u₂`. -/
theorem IsPolytope.direction_affineSpan_facet_eq_iff {P F₁ F₂ : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    {u₁ u₂ : E} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ normalCone P F₂) :
    (affineSpan ℝ F₁).direction = (affineSpan ℝ F₂).direction ↔
      u₁ = u₂ ∨ u₁ = -u₂ := by
  rw [direction_affineSpan, direction_affineSpan]
  have horth1 := orthogonal_vectorSpan_eq_span_unit_normal hP hPint hF₁ hu₁_norm hu₁_mem
  have horth2 := orthogonal_vectorSpan_eq_span_unit_normal hP hPint hF₂ hu₂_norm hu₂_mem
  have hspan_iff : vectorSpan ℝ F₁ = vectorSpan ℝ F₂ ↔
      Submodule.span ℝ {u₁} = Submodule.span ℝ {u₂} := by
    rw [← horth1, ← horth2]
    refine ⟨fun h ↦ congrArg Submodule.orthogonal h, fun h ↦ ?_⟩
    have h2 := congrArg Submodule.orthogonal h
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h2
  rw [hspan_iff]
  constructor
  · intro hspan
    have hu₁_in : u₁ ∈ Submodule.span ℝ {u₂} := hspan ▸ Submodule.mem_span_singleton_self u₁
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu₁_in
    have habs : |r| = 1 := by
      simpa [norm_smul, Real.norm_eq_abs, hu₂_norm] using hu₁_norm
    rcases abs_eq (zero_le_one' ℝ) |>.mp habs with rfl | rfl
    · exact Or.inl (one_smul ℝ u₂)
    · exact Or.inr (neg_one_smul ℝ u₂)
  · rintro (rfl | rfl)
    · rfl
    · refine le_antisymm
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((Submodule.span ℝ {u₂}).neg_mem (Submodule.mem_span_singleton_self u₂))))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      simpa using (Submodule.span ℝ {-u₂}).neg_mem (Submodule.mem_span_singleton_self (-u₂))

/-- **Antipodal-normal characterization of distinct parallel facets**: for distinct facets
`F₁ ≠ F₂` of a full-dimensional convex polytope `P` with unit outward normals
`u₁ ∈ normalCone P F₁` and `u₂ ∈ normalCone P F₂`,
`(affineSpan ℝ F₁).direction = (affineSpan ℝ F₂).direction ↔ u₁ = -u₂`. -/
theorem IsPolytope.direction_affineSpan_facet_eq_iff_of_ne {P F₁ F₂ : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hne : F₁ ≠ F₂)
    {u₁ u₂ : E} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ normalCone P F₂) :
    (affineSpan ℝ F₁).direction = (affineSpan ℝ F₂).direction ↔ u₁ = -u₂ := by
  rw [hP.direction_affineSpan_facet_eq_iff hPint hF₁ hF₂ hu₁_norm hu₁_mem hu₂_norm hu₂_mem]
  refine ⟨fun h ↦ h.resolve_left fun heq ↦ hne ?_, Or.inr⟩
  have hsupp1 := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).1
  have hsupp2 := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).1
  rw [hsupp1, hsupp2, heq]

end NormalParallelCharacterization

/-! ### 3. Simplices and odd-facet polytopes -/

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_omitted_vertex_of_isFacet_closedSimplex {d : ℕ}
    (s : Affine.Simplex ℝ E d) (hd : d = Module.finrank ℝ E) {F : Set E}
    (hF : IsFacet s.closedSimplex F) :
    ∃ j : Fin (d + 1), F.extremePoints ℝ = s.points '' ({j}ᶜ : Set (Fin (d + 1))) := by
  have hdimS : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = d := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      s.affineSpan_eq_top hd.symm, AffineSubspace.direction_top, finrank_top, hd]
  have hK : IsSimplex s.closedSimplex := ⟨inferInstance, hd ▸ s, by subst hd; rfl⟩
  have hF_card : (F.extremePoints ℝ).ncard = d := by
    have h1 := (IsSimplex.isSimplicialPolytope hK).ncard_extremePoints_of_isFacet hF
    have h2 := hF.finrank_vectorSpan
    omega
  have hS_ext : s.closedSimplex.extremePoints ℝ = Set.range s.points :=
    extremePoints_closedSimplex s
  have hsub : F.extremePoints ℝ ⊆ Set.range s.points := by
    rw [hF.isFace.extremePoints_eq, hS_ext]
    exact inter_subset_left
  have hfin : (Set.range s.points).Finite := Set.finite_range s.points
  have hS_card : (Set.range s.points).ncard = d + 1 := by
    rw [Set.ncard_range_of_injective s.independent.injective, Nat.card_fin]
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  have hsdiff_one : (Set.range s.points \ F.extremePoints ℝ).ncard = 1 := by omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hsdiff_one
  have hv_mem : v ∈ Set.range s.points \ F.extremePoints ℝ := hv ▸ mem_singleton v
  obtain ⟨j, rfl⟩ := hv_mem.1
  refine ⟨j, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_image, Set.mem_compl_iff, mem_singleton_iff]
  constructor
  · intro hxF
    obtain ⟨i, rfl⟩ := hsub hxF
    exact ⟨i, fun hij ↦ hv_mem.2 (hij ▸ hxF), rfl⟩
  · rintro ⟨i, hij, rfl⟩
    by_contra hnot
    have hi_diff : s.points i ∈ Set.range s.points \ F.extremePoints ℝ := ⟨mem_range_self i, hnot⟩
    exact hij (s.independent.injective (mem_singleton_iff.mp (hv ▸ hi_diff)))

/-- **Pairwise non-parallel facets of simplices**: in a finite-dimensional real normed space with
`2 ≤ Module.finrank ℝ E`, any two distinct facets `F₁ ≠ F₂` of a simplex `K` have distinct
direction subspaces `(affineSpan ℝ F₁).direction ≠ (affineSpan ℝ F₂).direction`. -/
theorem IsSimplex.forall_isFacet_direction_ne {K F₁ F₂ : Set E}
    (hK : IsSimplex K) (hd : 2 ≤ Module.finrank ℝ E)
    (hF₁ : IsFacet K F₁) (hF₂ : IsFacet K F₂) (hne : F₁ ≠ F₂) :
    (affineSpan ℝ F₁).direction ≠ (affineSpan ℝ F₂).direction := by
  have hpoly : IsPolytope K := IsSimplex.isPolytope hK
  have hF₁_poly : IsPolytope F₁ := hpoly.of_isFace hF₁.isFace
  have hF₂_poly : IsPolytope F₂ := hpoly.of_isFace hF₂.isFace
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  obtain ⟨j₁, hj₁⟩ := exists_omitted_vertex_of_isFacet_closedSimplex s rfl hF₁
  obtain ⟨j₂, hj₂⟩ := exists_omitted_vertex_of_isFacet_closedSimplex s rfl hF₂
  have hj12 : j₁ ≠ j₂ := fun heq ↦ hne <| by
    rw [hF₁_poly.convexHull_extremePoints, hF₂_poly.convexHull_extremePoints, hj₁, hj₂, heq]
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin (Module.finrank ℝ E + 1), k ≠ j₁ ∧ k ≠ j₂ := by
    classical
    let A : Finset (Fin (Module.finrank ℝ E + 1)) := Finset.univ \ {j₁, j₂}
    have hA_card : 1 ≤ A.card := by
      dsimp [A]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hj12]
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hk' := Finset.mem_sdiff.mp hk
    exact ⟨k, fun h1 ↦ hk'.2 (by simp [h1]), fun h2 ↦ hk'.2 (by simp [h2])⟩
  have hk_F₁ : s.points k ∈ F₁ :=
    extremePoints_subset (𝕜 := ℝ) (by rw [hj₁]; exact ⟨k, hk1, rfl⟩)
  have hk_F₂ : s.points k ∈ F₂ :=
    extremePoints_subset (𝕜 := ℝ) (by rw [hj₂]; exact ⟨k, hk2, rfl⟩)
  intro hdir_eq
  have hall_aff : Set.range s.points ⊆ (affineSpan ℝ F₁ : Set E) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi1 : i = j₁
    · subst hi1
      have hi_F₂ : s.points i ∈ F₂ :=
        extremePoints_subset (𝕜 := ℝ) (by rw [hj₂]; exact ⟨i, hj12, rfl⟩)
      have hvsub : s.points i -ᵥ s.points k ∈ (affineSpan ℝ F₁).direction := by
        rw [hdir_eq, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hi_F₂ hk_F₂
      simpa using AffineSubspace.vadd_mem_of_mem_direction hvsub (subset_affineSpan ℝ F₁ hk_F₁)
    · exact subset_affineSpan ℝ F₁
        (extremePoints_subset (𝕜 := ℝ) (by rw [hj₁]; exact ⟨i, hi1, rfl⟩))
  have hspan_le : vectorSpan ℝ s.closedSimplex ≤ vectorSpan ℝ F₁ := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hall_aff)
  have hdim_le := Submodule.finrank_mono hspan_le
  have hdimS : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = Module.finrank ℝ E := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      s.affineSpan_eq_top rfl, AffineSubspace.direction_top, finrank_top]
  have hfac1 := hF₁.finrank_vectorSpan
  rw [hdimS] at hdim_le hfac1
  omega

/-- **Unpaired facets of simplices**: in a finite-dimensional real normed space with
`2 ≤ Module.finrank ℝ E`, every full-dimensional simplex `K` satisfies `HasUnpairedFacet K`. -/
theorem IsSimplex.hasUnpairedFacet {K : Set E}
    (hK : IsSimplex K) (hd : 2 ≤ Module.finrank ℝ E) :
    HasUnpairedFacet K := by
  have hpoly : IsPolytope K := IsSimplex.isPolytope hK
  obtain ⟨s, hs⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  have hv0_ext : s.points 0 ∈ K.extremePoints ℝ := by
    rw [hs, extremePoints_closedSimplex s]
    exact mem_range_self 0
  have hv0_face : IsFace K {s.points 0} := by
    rw [hpoly.isFace_iff_isExtreme (convex_singleton _), isExtreme_singleton]
    exact hv0_ext
  have hv0_ne : ({s.points 0} : Set E) ≠ K := fun heq ↦ by
    have hdimK : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
      rw [hs, Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
        s.affineSpan_eq_top rfl, AffineSubspace.direction_top, finrank_top]
    rw [← heq, vectorSpan_singleton, finrank_bot] at hdimK
    omega
  obtain ⟨F₀, hF₀, -⟩ :=
    exists_isFacet_superset hpoly hv0_face (singleton_nonempty (s.points 0)) hv0_ne
  exact ⟨F₀, hF₀, fun F hF hne ↦ IsSimplex.forall_isFacet_direction_ne hK hd hF hF₀ hne⟩

end Simplices

section OddFacets

private lemma even_card_of_involutive_of_ne {α : Type*} {s : Finset α}
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let t : Finset α := (s.erase a).erase (f a)
      have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a ha, hmem a ha⟩
      have hcard : t.card + 2 = s.card := by
        have h1 : 1 ≤ s.card := Finset.one_le_card.mpr ⟨a, ha⟩
        have h2 : 1 ≤ (s.erase a).card := Finset.one_le_card.mpr ⟨f a, hfa_mem⟩
        have he1 := Finset.card_erase_of_mem hfa_mem
        have he2 := Finset.card_erase_of_mem ha
        dsimp [t]
        omega
      have ht_sub : t ⊂ s := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
      have ht_mem : ∀ x ∈ t, f x ∈ t := fun x hx ↦ by
        have hx_s : x ∈ s := ht_sub.subset hx
        have hx_ne_fa : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        refine Finset.mem_erase.mpr ⟨fun hfx ↦ hx_ne_a ?_,
          Finset.mem_erase.mpr ⟨fun hfx ↦ hx_ne_fa ?_, hmem x hx_s⟩⟩
        · rw [← hinv x hx_s, hfx, hinv a ha]
        · rw [← hinv x hx_s, hfx]
      have ht_even : Even t.card := ih t ht_sub ht_mem
        (fun x hx ↦ hinv x (ht_sub.subset hx))
        (fun x hx ↦ hne x (ht_sub.subset hx))
      rw [← hcard]
      exact ht_even.add (by decide)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Odd-facet parity criterion**: in a finite-dimensional real inner product space (in
particular when `Module.finrank ℝ E = 2`), every convex polytope `P` with nonempty interior and an
odd number of facets satisfies `HasUnpairedFacet P`. -/
theorem IsPolytope.hasUnpairedFacet_of_odd_facets {P : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hodd : Odd {F : Set E | IsFacet P F}.ncard) :
    HasUnpairedFacet P := by
  classical
  by_contra hnot
  rw [hasUnpairedFacet_iff] at hnot
  push Not at hnot
  let S : Finset (Set E) := hP.finite_facets.toFinset
  have hS_mem (F : Set E) : F ∈ S ↔ IsFacet P F := hP.finite_facets.mem_toFinset
  have hS_odd : Odd S.card := by
    rwa [Set.ncard_eq_toFinset_card _ hP.finite_facets] at hodd
  let u : Set E → E := fun F ↦
    if hF : IsFacet P F then (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose else 0
  have hu_spec {F : Set E} (hF : IsFacet P F) :
      ‖u F‖ = 1 ∧ u F ∈ normalCone P F ∧ F = supportFaceSet P (u F) := by
    have hspec : ‖u F‖ = 1 ∧ u F ∈ normalCone P F := by
      dsimp only [u]
      simp only [hF, ↓reduceDIte]
      exact (hP.existsUnique_unit_normal_of_isFacet hPint hF).choose_spec.1
    exact ⟨hspec.1, hspec.2,
      (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hspec.1 hspec.2).1⟩
  let π : Set E → Set E := fun F ↦ supportFaceSet P (-u F)
  have hπ_partner {F : Set E} (hF : IsFacet P F) :
      IsFacet P (π F) ∧ π F ≠ F ∧ u (π F) = -u F := by
    obtain ⟨G, hG_fac, hGF_ne, hdir⟩ := hnot F hF
    obtain ⟨huF_norm, huF_mem, -⟩ := hu_spec hF
    obtain ⟨huG_norm, huG_mem, hG_supp⟩ := hu_spec hG_fac
    have huG_eq : u G = -u F :=
      (hP.direction_affineSpan_facet_eq_iff_of_ne hPint hG_fac hF hGF_ne
        huG_norm huG_mem huF_norm huF_mem).mp hdir
    have hG_eq : π F = G := by dsimp [π]; rw [← huG_eq, ← hG_supp]
    exact ⟨hG_eq ▸ hG_fac, hG_eq ▸ hGF_ne, hG_eq ▸ huG_eq⟩
  have heven : Even S.card := even_card_of_involutive_of_ne π
    (fun F hF ↦ (hS_mem _).mpr (hπ_partner ((hS_mem F).mp hF)).1)
    (fun F hF ↦ by
      have hF_fac := (hS_mem F).mp hF
      obtain ⟨-, -, hu_neg⟩ := hπ_partner hF_fac
      dsimp [π]
      rw [hu_neg, neg_neg, ← (hu_spec hF_fac).2.2])
    (fun F hF ↦ (hπ_partner ((hS_mem F).mp hF)).2.1)
  exact Nat.not_odd_iff_even.mpr heven hS_odd

end OddFacets

end Convex

/-! ### 4. Facet-edge bijection and unpaired facets of strictly positively convex polygons -/

namespace Polygon

/-- The convex hull `poly.hull ℝ` of any polygon `poly : Polygon E n` in a real vector space is a
convex polytope. -/
theorem hull_isPolytope {E : Type*} {n : ℕ} [AddCommGroup E] [Module ℝ E]
    (poly : Polygon E n) : Convex.IsPolytope (poly.hull ℝ) := by
  classical
  refine ⟨Finset.univ.image poly, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hull_def, vertexSet_def]

section StrictlyPosConvexFacets

variable {E : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

private lemma finRotate_finRotate_ne_self_of_three_le (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn i

private lemma edgeSet_eq_supportFaceSet {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (i : Fin n) :
    poly.edgeSet ℝ i =
      Convex.supportFaceSet (poly.hull ℝ) (-o.rightAngleRotation (poly.edgeVec i)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let u : E := -o.rightAngleRotation (poly.edgeVec i)
  have hinner_diff (y : E) :
      ⟪y, u⟫ - ⟪poly i, u⟫ = -o.areaForm (poly.edgeVec i) (y - poly i) := by
    rw [← inner_sub_left, real_inner_comm]
    dsimp [u]
    rw [inner_neg_left, o.inner_rightAngleRotation_left]
  have hsub1 : poly.edgeSet ℝ i ⊆ Convex.supportFaceSet (poly.hull ℝ) u := by
    intro y hy
    refine ⟨poly.edgeSet_subset_hull ℝ i hy, fun z hz ↦ ?_⟩
    have hy0 : o.areaForm (poly.edgeVec i) (y - poly i) = 0 := by
      obtain ⟨s, -, rfl⟩ := hy
      rw [AffineMap.lineMap_apply, vadd_eq_add, add_comm, add_sub_cancel_left, ← edgeVec_def,
        map_smul, o.areaForm_apply_self, smul_zero]
    have hz_nn : 0 ≤ o.areaForm (poly.edgeVec i) (z - poly i) :=
      mem_closedEdgeHalfPlane_iff.mp <| Set.mem_iInter.mp
        (hull_subset_iInter_closedEdgeHalfPlane h.isWeaklyPosConvex hz) i
    linarith [hinner_diff y, hinner_diff z]
  refine Subset.antisymm hsub1 ?_
  have hface : Convex.IsFace (poly.hull ℝ) (Convex.supportFaceSet (poly.hull ℝ) u) :=
    Convex.isFace_supportFaceSet (poly.hull ℝ) u
  rw [hface.eq_convexHull_extremePoints poly.hull_isPolytope, h.extremePoints_hull,
    edgeSet, affineSegment_eq_segment, ← convexHull_pair]
  refine convexHull_mono ?_
  rintro _ ⟨⟨k, rfl⟩, hk_supp⟩
  have hk_le : ⟪poly i, u⟫ ≤ ⟪poly k, u⟫ := hk_supp.2 (poly i) (poly.apply_mem_hull ℝ i)
  have hk_nn : 0 ≤ o.areaForm (poly.edgeVec i) (poly k - poly i) :=
    mem_closedEdgeHalfPlane_iff.mp (h.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i k)
  have hk_zero : o.areaForm (poly.edgeVec i) (poly k - poly i) = 0 := by
    linarith [hinner_diff (poly k)]
  by_cases hki : k = i
  · exact Or.inl (congrArg poly hki)
  · by_cases hkr : k = finRotate n i
    · exact Or.inr (Set.mem_singleton_iff.mpr (congrArg poly hkr))
    · exfalso
      have hpos : 0 < o.areaForm (poly.edgeVec i) (poly k - poly i) :=
        mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane i k hki hkr)
      linarith

/-- **Edges are facets**: for every strictly positively convex polygon `poly : Polygon E n` in an
oriented $2$-dimensional real inner product space, every edge segment `poly.edgeSet ℝ i` is a facet
of `poly.hull ℝ`. -/
theorem IsStrictlyPosConvex.isFacet_edgeSet {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) (i : Fin n) :
    Convex.IsFacet (poly.hull ℝ) (poly.edgeSet ℝ i) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  have hface : Convex.IsFace (poly.hull ℝ) (poly.edgeSet ℝ i) := by
    rw [edgeSet_eq_supportFaceSet h i]
    exact Convex.isFace_supportFaceSet _ _
  have hdim_hull : Module.finrank ℝ (vectorSpan ℝ (poly.hull ℝ)) = 2 := by
    have hint : (interior (poly.hull ℝ)).Nonempty := ⟨_, h.centroid_mem_interior_hull⟩
    have haff : affineSpan ℝ (poly.hull ℝ) = ⊤ :=
      eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hint).symm.le.trans
        (affineSpan_mono ℝ interior_subset))
    rw [← direction_affineSpan, haff, AffineSubspace.direction_top, finrank_top,
      (Fact.out : Module.finrank ℝ E = 2)]
  have hspan_edge : vectorSpan ℝ (poly.edgeSet ℝ i) = Submodule.span ℝ {poly.edgeVec i} := by
    rw [edgeSet, affineSegment_eq_segment, ← convexHull_pair, ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by rw [edgeVec_def]; simp [vsub_eq_sub]⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by rw [edgeVec_def]; simp [vsub_eq_sub]⟩
      · simp
    · exact vsub_mem_vectorSpan ℝ (Or.inr rfl) (Or.inl rfl)
  have hedge_ne : poly.edgeVec i ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (h.isWeaklyPosConvex.hasNondegenerateEdges i).symm
  rw [hdim_hull, hspan_edge, finrank_span_singleton hedge_ne]
  exact ⟨hface, ⟨poly i, poly.apply_mem_edgeSet_self ℝ i⟩, rfl⟩

/-- **Distinct edges have distinct edge sets**: for a strictly positively convex polygon
`poly : Polygon E n`, `poly.edgeSet ℝ` is injective on `Fin n`. -/
theorem IsStrictlyPosConvex.edgeSet_injective {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) :
    Function.Injective (poly.edgeSet ℝ) := by
  intro i j hij
  by_contra hne
  have hmem_iff (m k : Fin n) : poly k ∈ poly.edgeSet ℝ m ↔ k = m ∨ k = finRotate n m := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim (fun h1 ↦ h1 ▸ poly.apply_mem_edgeSet_self ℝ m)
      (fun h2 ↦ h2 ▸ poly.apply_finRotate_mem_edgeSet ℝ m)⟩
    by_contra! hnot
    obtain ⟨s, -, hs⟩ := hk
    have hzero : o.areaForm (poly.edgeVec m) (poly k - poly m) = 0 := by
      rw [← hs, AffineMap.lineMap_apply, vadd_eq_add, add_comm, add_sub_cancel_left, ← edgeVec_def,
        map_smul, o.areaForm_apply_self, smul_zero]
    have hpos : 0 < o.areaForm (poly.edgeVec m) (poly k - poly m) :=
      mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane m k hnot.1 hnot.2)
    linarith
  have hi_in_j : i = j ∨ i = finRotate n j :=
    (hmem_iff j i).mp (hij ▸ poly.apply_mem_edgeSet_self ℝ i)
  have hj_in_i : j = i ∨ j = finRotate n i :=
    (hmem_iff i j).mp (hij.symm ▸ poly.apply_mem_edgeSet_self ℝ j)
  have hi_eq : i = finRotate n j := hi_in_j.resolve_left hne
  have hj_eq : j = finRotate n i := hj_in_i.resolve_left (Ne.symm hne)
  exact finRotate_finRotate_ne_self_of_three_le h.three_le j (by rw [← hi_eq, ← hj_eq])

/-- **Facet-edge bijection**: for a strictly positively convex polygon `poly : Polygon E n`, every
facet `F` of `poly.hull ℝ` equals `poly.edgeSet ℝ i` for a unique index `i : Fin n`. -/
theorem IsStrictlyPosConvex.facet_eq_edgeSet {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) {F : Set E} (hF : Convex.IsFacet (poly.hull ℝ) F) :
    ∃! i : Fin n, F = poly.edgeSet ℝ i := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hF_conv : Convex ℝ F := hF.isFace.convex (poly.convex_hull ℝ)
  obtain ⟨x, hx_ri⟩ := hF.nonempty.intrinsicInterior hF_conv
  have hx_F : x ∈ F := intrinsicInterior_subset hx_ri
  have hx_not_int : x ∉ interior (poly.hull ℝ) := fun hx_int ↦
    hF.ne (hF.isFace.eq_of_mem_intrinsicInterior hx_F (interior_subset_intrinsicInterior hx_int))
  have hx_bdry : x ∈ poly.boundary ℝ := by
    rw [← h.frontier_hull_eq_boundary]
    exact ⟨subset_closure (hF.isFace.subset hx_F), hx_not_int⟩
  obtain ⟨i, s, hs, rfl⟩ := mem_boundary_iff.mp hx_bdry
  have hx_edge : poly.edgePath ℝ i s ∈ poly.edgeSet ℝ i := poly.edgePath_mem_edgeSet i hs
  have hEi : Convex.IsFacet (poly.hull ℝ) (poly.edgeSet ℝ i) := h.isFacet_edgeSet i
  have hexp_inter : IsExposed ℝ F (poly.edgeSet ℝ i ∩ F) :=
    hEi.isFace.inter_of_subset hF.isFace.subset
  have hsub : F ⊆ poly.edgeSet ℝ i := by
    have heq := hexp_inter.eq_of_mem_intrinsicInterior ⟨hx_edge, hx_F⟩ hx_ri
    exact fun y hy ↦ (heq.symm ▸ hy).1
  have hFeq : F = poly.edgeSet ℝ i := by
    by_contra hne
    have hdisj : Disjoint (intrinsicInterior ℝ F) (intrinsicInterior ℝ (poly.edgeSet ℝ i)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have hexp2 : IsExposed ℝ (poly.edgeSet ℝ i) F := by
        simpa [Set.inter_eq_left.mpr hsub] using hF.isFace.inter_of_subset hEi.isFace.subset
      exact hne (hexp2.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hy1) hy2)
    have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
      hF_conv hF.nonempty hsub hdisj
    have h1 := hF.finrank_vectorSpan
    have h2 := hEi.finrank_vectorSpan
    omega
  exact ⟨i, hFeq, fun j hj ↦ h.edgeSet_injective (hj.symm.trans hFeq)⟩

/-- **Facet count of a strictly positively convex polygon**: the convex hull `poly.hull ℝ` of any
strictly positively convex `n`-gon has exactly `n` facets. -/
theorem IsStrictlyPosConvex.ncard_facets_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : poly.IsStrictlyPosConvex o) :
    {F : Set E | Convex.IsFacet (poly.hull ℝ) F}.ncard = n := by
  have hrange : {F : Set E | Convex.IsFacet (poly.hull ℝ) F} = Set.range (poly.edgeSet ℝ) := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hF ↦ let ⟨i, hi, _⟩ := h.facet_eq_edgeSet hF; ⟨i, hi.symm⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ h.isFacet_edgeSet i⟩
  rw [hrange, Set.ncard_range_of_injective h.edgeSet_injective, Nat.card_fin]

/-- **Unpaired facet of an odd strictly positively convex polygon**: if `poly : Polygon E n` is
strictly positively convex and `Odd n`, then `Convex.HasUnpairedFacet (poly.hull ℝ)`. -/
theorem IsStrictlyPosConvex.hasUnpairedFacet_of_odd {o : Orientation ℝ E (Fin 2)}
    {poly : Polygon E n} (h : poly.IsStrictlyPosConvex o) (hn : Odd n) :
    Convex.HasUnpairedFacet (poly.hull ℝ) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  exact poly.hull_isPolytope.hasUnpairedFacet_of_odd_facets
    ⟨_, h.centroid_mem_interior_hull⟩ (by rwa [h.ncard_facets_hull])

end StrictlyPosConvexFacets

/-! ### 5. Concrete positive and sharpness witnesses -/

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the regular pentagon
`(Polygon.regular 5 0 1 0).hull ℝ` has an unpaired facet. -/
theorem hasUnpairedFacet_regular_five :
    Convex.HasUnpairedFacet ((Polygon.regular 5 0 1 0).hull ℝ) :=
  (isStrictlyPosConvex_regular (by decide : 3 ≤ 5) 0 zero_lt_one 0).hasUnpairedFacet_of_odd
    (by decide : Odd 5)

end Polygon

namespace Convex
open _root_.PaperLib.Convex

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the standard $2$-simplex `TauCeti.fullSimplex 2`
has an unpaired facet. -/
theorem hasUnpairedFacet_fullSimplex_two :
    HasUnpairedFacet (TauCeti.fullSimplex 2) :=
  IsSimplex.hasUnpairedFacet (by simpa using isSimplex_stdEuclideanSimplex 2) (by simp)

private noncomputable def unitToSymmSquareEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) (2 : ℝ) two_ne_zero).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ !₂[(-1 : ℝ), -1])

private lemma image_unitSquarePolygon_hull_eq_symmUnitCube_two :
    (unitToSymmSquareEquiv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
      (Polygon.unitSquarePolygon.hull ℝ) = symmUnitCube 2 := by
  have hunit : Polygon.unitSquarePolygon.hull ℝ =
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1} := by
    ext z
    rw [Polygon.isStrictlyPosConvex_unitSquarePolygon.hull_eq_iInter_closedEdgeHalfPlane,
      Set.mem_iInter]
    simp only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [Fin.isValue, finRotate_apply, zero_add, Polygon.unitSquarePolygon_one,
        Polygon.unitSquarePolygon_zero, map_sub, LinearMap.sub_apply,
        EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, one_mul, zero_mul, sub_self,
        Fin.reduceAdd, Polygon.unitSquarePolygon_two, sub_sub_cancel_left,
        Polygon.unitSquarePolygon_three, zero_sub, sub_neg_eq_add] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hz0, hz01, hz1, hz11⟩ i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, finRotate_apply, zero_add,
          Polygon.unitSquarePolygon_one, Polygon.unitSquarePolygon_zero, map_sub,
          LinearMap.sub_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, one_mul, zero_mul, sub_self]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, finRotate_apply, Fin.reduceAdd,
          Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_one, map_sub,
          LinearMap.sub_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero, one_mul, zero_mul, sub_sub_cancel_left, sub_nonneg]
        linarith
      · simp only [Fin.reduceFinMk, finRotate_apply, Fin.isValue, Fin.reduceAdd,
          Polygon.unitSquarePolygon_three, Polygon.unitSquarePolygon_two, map_sub,
          LinearMap.sub_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, one_mul, zero_sub, sub_nonneg]
        linarith
      · simp only [Fin.reduceFinMk, finRotate_apply, Fin.isValue, Fin.reduceAdd,
          Polygon.unitSquarePolygon_zero, Polygon.unitSquarePolygon_three, map_sub,
          LinearMap.sub_apply, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, sub_zero, sub_self, one_mul, zero_sub, sub_neg_eq_add, zero_add]
        linarith
  ext x
  rw [hunit, mem_symmUnitCube_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.forall_fin_two, abs_le]
  constructor
  · rintro ⟨z, ⟨hz0, hz01, hz1, hz11⟩, rfl⟩
    have hx0 : unitToSymmSquareEquiv z 0 = 2 * z 0 - 1 := by
      simp only [Fin.isValue, unitToSymmSquareEquiv, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      ring
    have hx1 : unitToSymmSquareEquiv z 1 = 2 * z 1 - 1 := by
      simp only [Fin.isValue, unitToSymmSquareEquiv, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hx0, hx1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
    let z : EuclideanSpace ℝ (Fin 2) := !₂[(x 0 + 1) / 2, (x 1 + 1) / 2]
    have hz0 : z 0 = (x 0 + 1) / 2 := by simp [z]
    have hz1 : z 1 = (x 1 + 1) / 2 := by simp [z]
    refine ⟨z, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    · simp only [unitToSymmSquareEquiv, Fin.isValue, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply,
        vadd_eq_add, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, z]
      ring
    · simp only [unitToSymmSquareEquiv, Fin.isValue, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply,
        vadd_eq_add, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, z]
      ring

/-- The planar symmetric unit square `Convex.symmUnitCube 2` is a convex polytope. -/
theorem isPolytope_symmUnitCube_two : IsPolytope (symmUnitCube 2) := by
  classical
  rw [← image_unitSquarePolygon_hull_eq_symmUnitCube_two]
  obtain ⟨S, hS⟩ := Polygon.unitSquarePolygon.hull_isPolytope
  refine ⟨S.image unitToSymmSquareEquiv, ?_⟩
  rw [Finset.coe_image,
    show (unitToSymmSquareEquiv : EuclideanSpace ℝ (Fin 2) → _) =
      unitToSymmSquareEquiv.toAffineMap from rfl,
    ← unitToSymmSquareEquiv.toAffineMap.image_convexHull, hS]

/-- The planar symmetric unit square `Convex.symmUnitCube 2` has `4` facets. -/
theorem ncard_facets_symmUnitCube_two :
    {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet (symmUnitCube 2) F}.ncard = 4 := by
  rw [← image_unitSquarePolygon_hull_eq_symmUnitCube_two]
  let P := Polygon.unitSquarePolygon.hull ℝ
  have himg (T : Set (EuclideanSpace ℝ (Fin 2))) :
      unitToSymmSquareEquiv '' (unitToSymmSquareEquiv.symm '' T) = T := by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨w, ⟨z, hz, hzw⟩, hwy⟩ ↦ by rwa [← hwy, ← hzw, AffineEquiv.apply_symm_apply],
      fun hy ↦ ⟨unitToSymmSquareEquiv.symm y, ⟨y, hy, rfl⟩, AffineEquiv.apply_symm_apply _ _⟩⟩
  have hbij : {F : Set (EuclideanSpace ℝ (Fin 2)) |
      IsFacet (unitToSymmSquareEquiv '' P) F} =
      (fun G ↦ unitToSymmSquareEquiv '' G) '' {G : Set _ | IsFacet P G} := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hF ↦ ⟨unitToSymmSquareEquiv.symm '' F, ?_, himg F⟩,
      fun ⟨G, hG, hGF⟩ ↦ hGF ▸ (isFacet_image_affineEquiv unitToSymmSquareEquiv P G).mpr hG⟩
    exact (isFacet_image_affineEquiv unitToSymmSquareEquiv P _).mp ((himg F).symm ▸ hF)
  rw [hbij, Set.ncard_image_of_injective _ fun A B hAB ↦ by
    have h := congrArg (unitToSymmSquareEquiv.symm '' ·) hAB
    simpa [Set.image_image] using h]
  exact Polygon.isStrictlyPosConvex_unitSquarePolygon.ncard_facets_hull

/-- For every `n : ℕ`, the symmetric unit cube `Convex.symmUnitCube n` has no unpaired facet. -/
theorem not_hasUnpairedFacet_symmUnitCube (n : ℕ) :
    ¬ HasUnpairedFacet (symmUnitCube n) :=
  not_hasUnpairedFacet_of_neg_eq (isConvexBody_symmUnitCube n).convex
    (isConvexBody_symmUnitCube n).nonempty_interior (neg_symmUnitCube n)

/-- Sharpness witness in `EuclideanSpace ℝ (Fin 2)`: `Convex.symmUnitCube 2` is a full-dimensional
polytope with `4` facets in `2` antipodal parallel pairs and satisfies
`¬ HasUnpairedFacet (symmUnitCube 2)`, showing that the `Odd` facet-count hypothesis in
`IsPolytope.hasUnpairedFacet_of_odd_facets` cannot be dropped. -/
theorem not_hasUnpairedFacet_symmUnitCube_two :
    ¬ HasUnpairedFacet (symmUnitCube 2) :=
  not_hasUnpairedFacet_symmUnitCube 2

/-- Sharpness witness in `ℝ` (`Module.finrank ℝ ℝ = 1`): the unit interval `[0, 1]` is a
$1$-simplex whose two facets `{0}` and `{1}` have the same direction subspace `⊥`, so
`¬ HasUnpairedFacet (Icc (0 : ℝ) 1)`. Thus `2 ≤ Module.finrank ℝ E` in
`IsSimplex.forall_isFacet_direction_ne` and `IsSimplex.hasUnpairedFacet` cannot be dropped. -/
theorem not_hasUnpairedFacet_Icc_zero_one :
    ¬ HasUnpairedFacet (Icc (0 : ℝ) 1) := by
  refine not_hasUnpairedFacet_of_centrally_symmetric (convex_Icc 0 1)
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩ ⟨1, ?_⟩
  ext x
  simp only [mem_vadd_set, Set.mem_neg, vadd_eq_add]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨x - 1, ⟨by linarith, by linarith⟩, by ring⟩⟩

end Convex
