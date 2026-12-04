module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Polytope.BoundaryComplex
public import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.ConditionalProbability

/-!
# Radial Facet-Cone Triangulation of Simplicial Polytopes

Let $E$ be a finite-dimensional real inner product space of dimension $d = \dim_{\mathbb{R}} E$, and
let $P \subseteq E$ be a simplicial convex polytope (`Convex.IsSimplicialPolytope P`) with nonempty
interior (`(interior P).Nonempty`). Choosing any interior apex $p_0 \in \mathrm{int}(P)$, the radial
pyramids $\mathrm{pyr}(F, p_0) = \mathrm{conv}(\{p_0\} \cup F)$ over the facets $F$ of $P$ form an
interior-disjoint triangulation of $P$ into full-dimensional simplices:

- **Apex separation and full-dimensional facet pyramids**: for every proper face $F \ne P$ (and in
  particular every facet $F$), $p_0 \notin \mathrm{aff}(F)$ (`notMem_affineSpan_of_isFace_ne`,
  `notMem_affineSpan_of_isFacet`); when $P$ is simplicial, $\mathrm{pyr}(F, p_0)$ is a
  full-dimensional simplex (`IsSimplicialPolytope.isSimplex_pyramid_of_isFacet`), is affinely
  equivalent to `TauCeti.fullSimplex (Module.finrank ℝ E)`
  (`exists_affineEquiv_fullSimplex_eq_pyramid`), and has strictly positive Lebesgue volume
  (`volumeReal_pyramid_pos_of_isFacet`).
- **Radial facet covering**: in positive dimension $1 \le \dim_{\mathbb{R}} E$, every convex
  polytope $P$ with nonempty interior equals the union of $\mathrm{pyr}(F, p_0)$ over its facets $F$
  (`eq_iUnion_pyramid_facets`), whereas in dimension $0$ the set of facets is empty and
  $P = \{p_0\}$.
- **Interior disjointness, volume decomposition, and uniform law transport**: for distinct facets
  $F_1 \ne F_2$, $\mathrm{int}(\mathrm{pyr}(F_1, p_0))$ and $\mathrm{int}(\mathrm{pyr}(F_2, p_0))$
  are disjoint (`disjoint_interior_pyramid_of_isFacet`), hence $\mathrm{pyr}(F_1, p_0)$ and
  $\mathrm{pyr}(F_2, p_0)$ are `AEDisjoint volume` (`aeDisjoint_pyramid_of_isFacet`), yielding
  $\mathrm{vol}(P) = \sum_F \mathrm{vol}(\mathrm{pyr}(F, p_0))$ in positive dimension
  (`volumeReal_eq_sum_pyramid_facets`, `volume_eq_sum_pyramid_facets`). Moreover, every affine
  equivalence $e \colon \mathbb{R}^d \simeq_{\mathrm{aff}} E$ mapping `TauCeti.fullSimplex d` onto a
  measurable target $S$ pushes the uniform conditional Lebesgue measure on `TauCeti.fullSimplex d`
  onto `volume[|S]` (`map_cond_fullSimplex_affineEquiv`,
  `map_cond_fullSimplex_pyramid_of_isFacet`).
- **Two-dimensional triangle and square witnesses**: explicit radial facet-pyramid decompositions
  and positive volume identities for `TauCeti.fullSimplex 2` and `Convex.symmUnitCube 2`.

All declarations in this module compile under standard Lean axioms.

## Main declarations

- `Convex.notMem_affineSpan_of_isFace_ne`, `Convex.notMem_affineSpan_of_isFacet`
- `Convex.IsSimplicialPolytope.exists_affineSimplex_eq_pyramid_of_isFacet`,
  `Convex.IsSimplicialPolytope.isSimplex_pyramid_of_isFacet`,
  `Convex.exists_affineEquiv_fullSimplex_eq_pyramid`,
  `Convex.volumeReal_pyramid_pos_of_isFacet`
- `Convex.pyramid_subset_of_isFace`, `Convex.pyramid_subset_of_isFacet`,
  `Convex.exists_isFacet_of_nonempty_interior`, `Convex.eq_iUnion_pyramid_facets`
- `Convex.disjoint_interior_pyramid_of_isFacet`, `Convex.aeDisjoint_pyramid_of_isFacet`,
  `Convex.volume_eq_sum_pyramid_facets`, `Convex.volumeReal_eq_sum_pyramid_facets`
- `Convex.map_cond_fullSimplex_affineEquiv`,
  `Convex.map_cond_fullSimplex_pyramid_of_isFacet`
- `Convex.eq_iUnion_pyramid_facets_fullSimplex_two`,
  `Convex.volumeReal_fullSimplex_two_eq_sum_pyramid_facets`,
  `Convex.eq_iUnion_pyramid_facets_symmUnitCube_two`,
  `Convex.volumeReal_symmUnitCube_two_eq_sum_pyramid_facets`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Apex separation and full-dimensional facet pyramids -/

section FacetPyramidSimplex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma finrank_vectorSpan_eq_of_nonempty_interior {K : Set E}
    (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

omit [FiniteDimensional ℝ E] in
private lemma intrinsicInterior_eq_interior_of_nonempty_interior {K : Set E}
    (hK : (interior K).Nonempty) :
    intrinsicInterior ℝ K = interior K := by
  have htop : affineSpan ℝ K = ⊤ := eq_top_iff.mpr
    ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans (affineSpan_mono ℝ interior_subset))
  ext x
  refine ⟨?_, fun hx ↦ interior_subset_intrinsicInterior hx⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, htop]
  rintro ⟨-, hev⟩
  exact mem_interior_iff_mem_nhds.mpr (hev.mono fun y hy ↦ hy (AffineSubspace.mem_top ℝ E y))

omit [FiniteDimensional ℝ E] in
private lemma intrinsicFrontier_eq_frontier_of_isClosed_of_nonempty_interior {K : Set E}
    (hKcl : IsClosed K) (hK : (interior K).Nonempty) :
    intrinsicFrontier ℝ K = frontier K := by
  rw [← hKcl.sdiff_intrinsicInterior (𝕜 := ℝ),
    intrinsicInterior_eq_interior_of_nonempty_interior hK, hKcl.frontier_eq]

/-- An interior point `p₀ ∈ interior P` of a convex polytope `P` never lies in the affine span of a
proper face `F ≠ P`. -/
theorem notMem_affineSpan_of_isFace_ne {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFP : F ≠ P) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    p₀ ∉ affineSpan ℝ F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [AffineSubspace.notMem_bot]
  have hcp : IsCompactPolyhedron P :=
    isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨p₀, interior_subset hp₀⟩, hP⟩
  have hor := ((hcp.isFace_tfae hFne).out 1 3).mp hF
  rcases hor with rfl | ⟨l, c, hl_ne, hsub, hFeq⟩
  · exact (hFP rfl).elim
  intro hp₀_aff
  have hp₀_lt : l p₀ < c := by
    have hmem : p₀ ∈ interior (l.supportingHalfspace c) := interior_mono hsub hp₀
    rwa [ContinuousLinearMap.interior_supportingHalfspace hl_ne] at hmem
  have hF_const : ∀ x ∈ F, l.toLinearMap.toAffineMap x = (AffineMap.const ℝ E c) x := by
    intro x hx
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hx
    exact hx.2
  have hp₀_eq : l p₀ = c :=
    AffineMap.eqOn_affineSpan hF_const hp₀_aff
  exact hp₀_lt.ne hp₀_eq

/-- An interior point `p₀ ∈ interior P` of a convex polytope `P` never lies in the affine span of a
facet `F` of `P`. -/
theorem notMem_affineSpan_of_isFacet {P F : Set E} (hP : IsPolytope P)
    (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    p₀ ∉ affineSpan ℝ F :=
  notMem_affineSpan_of_isFace_ne hP hF.isFace hF.ne hp₀

omit [FiniteDimensional ℝ E] in
private lemma affineIndependent_cons_of_notMem_affineSpan {k : ℕ}
    (s : Affine.Simplex ℝ E k) {p₀ : E} (hp₀ : p₀ ∉ affineSpan ℝ s.closedSimplex) :
    AffineIndependent ℝ (Fin.cons p₀ s.points : Fin (k + 2) → E) := by
  have hp₀_range : p₀ ∉ affineSpan ℝ (Set.range s.points) := by
    rwa [Affine.Simplex.closedSimplex_def, affineSpan_convexHull] at hp₀
  rw [affineIndependent_iff_linearIndependent_sub_zero]
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hsum_pts : (∑ i : Fin (k + 1), g i • s.points i) = (∑ i : Fin (k + 1), g i) • p₀ := by
    have h1 : ∑ i : Fin (k + 1), g i • (s.points i - p₀) = 0 := by
      simpa [Fin.cons_succ, Fin.cons_zero] using hg
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h1
    exact sub_eq_zero.mp h1
  by_cases hsum0 : ∑ i : Fin (k + 1), g i = 0
  · rw [hsum0, zero_smul] at hsum_pts
    have hcomb : Finset.univ.weightedVSub s.points g = 0 := by
      rwa [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0]
    exact fun i ↦ s.independent Finset.univ g hsum0 hcomb i (Finset.mem_univ i)
  · exfalso
    let w : Fin (k + 1) → ℝ := fun i ↦ (∑ j : Fin (k + 1), g j)⁻¹ * g i
    have hw_sum : ∑ i : Fin (k + 1), w i = 1 := by
      simp only [w, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum0
    have hp₀_comb : Finset.univ.affineCombination ℝ s.points w = p₀ := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ s.points w hw_sum]
      simp only [w, mul_smul, ← Finset.smul_sum, hsum_pts, inv_smul_smul₀ hsum0]
    exact hp₀_range (hp₀_comb ▸ affineCombination_mem_affineSpan hw_sum s.points)

/-- Adjoining any interior point `p₀ ∈ interior P` to a facet `F` of a full-dimensional simplicial
polytope `P` produces an `Affine.Simplex ℝ E (Module.finrank ℝ E)` whose closed simplex equals
`pyramid F p₀`. -/
theorem IsSimplicialPolytope.exists_affineSimplex_eq_pyramid_of_isFacet {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), pyramid F p₀ = s.closedSimplex := by
  have hint : (interior P).Nonempty := ⟨p₀, hp₀⟩
  have hdimP := finrank_vectorSpan_eq_of_nonempty_interior hint
  have hd_pos : 1 ≤ Module.finrank ℝ E := by
    have := hF.finrank_vectorSpan
    omega
  obtain ⟨sF, hFsF⟩ := hP.exists_affineSimplex_of_isFacet hint hF
  have hp₀_not : p₀ ∉ affineSpan ℝ sF.closedSimplex :=
    hFsF ▸ notMem_affineSpan_of_isFacet hP.isPolytope hF hp₀
  have hind := affineIndependent_cons_of_notMem_affineSpan sF hp₀_not
  have hcast : (Module.finrank ℝ E - 1) + 2 = Module.finrank ℝ E + 1 := by omega
  let p : Fin (Module.finrank ℝ E + 1) → E := Fin.cons p₀ sF.points ∘ Fin.cast hcast.symm
  have hp_ind : AffineIndependent ℝ p :=
    hind.comp_embedding (finCongr hcast.symm).toEmbedding
  refine ⟨⟨p, hp_ind⟩, ?_⟩
  have hrange : Set.range p = insert p₀ (Set.range sF.points) := by
    ext x
    simp only [p, Function.comp_apply, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases j : Fin.cast hcast.symm i using Fin.cases with
      | zero => exact Or.inl (by simp)
      | succ m => exact Or.inr ⟨m, by simp⟩
    · rintro (rfl | ⟨m, rfl⟩)
      · exact ⟨Fin.cast hcast 0, by simp⟩
      · exact ⟨Fin.cast hcast m.succ, by simp⟩
  rw [pyramid_def, hFsF, Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def, hrange]
  refine Subset.antisymm ?_ (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))
  refine convexHull_min (Set.insert_subset ?_ ?_) (convex_convexHull ℝ _)
  · exact subset_convexHull ℝ _ (Set.mem_insert p₀ _)
  · exact convexHull_mono (Set.subset_insert p₀ _)

/-- For every facet `F` of a full-dimensional simplicial polytope `P` and every interior point
`p₀ ∈ interior P`, the facet pyramid `pyramid F p₀` is a full-dimensional simplex (`IsSimplex`). -/
theorem IsSimplicialPolytope.isSimplex_pyramid_of_isFacet {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    IsSimplex (pyramid F p₀) :=
  isSimplex_iff_of_finiteDimensional.mpr (hP.exists_affineSimplex_eq_pyramid_of_isFacet hF hp₀)

/-- For every facet `F` of a full-dimensional simplicial polytope `P` and every interior point
`p₀ ∈ interior P`, there exists an affine equivalence
`e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E` carrying
`TauCeti.fullSimplex (Module.finrank ℝ E)` onto `pyramid F p₀`. -/
theorem exists_affineEquiv_fullSimplex_eq_pyramid {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E,
      e '' TauCeti.fullSimplex (Module.finrank ℝ E) = pyramid F p₀ := by
  obtain ⟨s, hs⟩ := hP.exists_affineSimplex_eq_pyramid_of_isFacet hF hp₀
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      Module.finrank ℝ E := finrank_euclideanSpace_fin
  have hbij : Function.Bijective s.coordLinear :=
    ⟨s.coordLinear_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp
        s.coordLinear_injective⟩
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective s.coordLinear hbij
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (s.points 0))
  have he_eq : (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E) = s.coordMap := by
    ext α
    simp [e, L, Affine.Simplex.coordMap_eq_add_coordLinear, add_comm]
  refine ⟨e, ?_⟩
  rw [he_eq, s.image_coordMap_fullSimplex, hs]

end Normed

section VolumePos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every facet pyramid `pyramid F p₀` of a full-dimensional simplicial polytope `P` with
`p₀ ∈ interior P` has strictly positive real Lebesgue volume. -/
theorem volumeReal_pyramid_pos_of_isFacet {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    0 < volume.real (pyramid F p₀) := by
  have hS : IsSimplex (pyramid F p₀) := hP.isSimplex_pyramid_of_isFacet hF hp₀
  have hpos : 0 < volume (pyramid F p₀) :=
    hS.convex.addHaar_pos_iff_interior_nonempty.mpr hS.nonempty_interior
  have hlt : volume (pyramid F p₀) < ∞ := hS.isCompact.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

end VolumePos

end FacetPyramidSimplex

/-! ### 2. Radial facet-pyramid covering -/

section RadialFacetCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- For every face `F` of a convex polytope `P` and every `p₀ ∈ P`, `pyramid F p₀ ⊆ P`. -/
theorem pyramid_subset_of_isFace {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) {p₀ : E} (hp₀ : p₀ ∈ P) :
    pyramid F p₀ ⊆ P := by
  rw [pyramid_def]
  exact convexHull_min (Set.insert_subset hp₀ hF.subset) hP.convex

omit [FiniteDimensional ℝ E] in
/-- For every facet `F` of a convex polytope `P` and every `p₀ ∈ P`, `pyramid F p₀ ⊆ P`. -/
theorem pyramid_subset_of_isFacet {P F : Set E} (hP : IsPolytope P)
    (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ P) :
    pyramid F p₀ ⊆ P :=
  pyramid_subset_of_isFace hP hF.isFace hp₀

private lemma eq_of_isFacet_subset_isFacet {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hsub : F₁ ⊆ F₂) : F₁ = F₂ := by
  by_contra hne
  have hdisj : Disjoint (intrinsicInterior ℝ F₁) (intrinsicInterior ℝ F₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hexp : IsExposed ℝ F₂ F₁ := by
      simpa [Set.inter_eq_left.mpr hsub] using hF₁.isFace.inter_of_subset hF₂.isFace.subset
    exact hne (hexp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hx1) hx2)
  have hlt := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    (hF₁.isFace.convex hP.convex) hF₁.nonempty hsub hdisj
  have h1 := hF₁.finrank_vectorSpan
  have h2 := hF₂.finrank_vectorSpan
  omega

omit [FiniteDimensional ℝ E] in
private lemma exists_ray_exit {P : Set E} (hP : IsPolytope P)
    {p₀ v : E} (hv : v ≠ 0) {t₀ : ℝ} (ht₀_nonneg : 0 ≤ t₀) (ht₀_mem : p₀ + t₀ • v ∈ P) :
    ∃ T : ℝ, t₀ ≤ T ∧ p₀ + T • v ∈ frontier P := by
  let g : ℝ → E := fun t ↦ p₀ + t • v
  have hg_cont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg_emb : Topology.IsClosedEmbedding g := by
    change Topology.IsClosedEmbedding ((Homeomorph.addLeft p₀) ∘ fun t : ℝ ↦ t • v)
    exact (Homeomorph.addLeft p₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  have hmem₀ : t₀ ∈ g ⁻¹' P ∩ Ici 0 := ⟨ht₀_mem, ht₀_nonneg⟩
  obtain ⟨T, ⟨hTP, hT0⟩, hTmax⟩ :=
    ((hg_emb.isCompact_preimage hP.isCompact).inter_right isClosed_Ici).exists_isGreatest
      ⟨t₀, hmem₀⟩
  refine ⟨T, hTmax hmem₀, ?_⟩
  rw [hP.isCompact.isClosed.frontier_eq]
  refine ⟨hTP, fun hTint ↦ ?_⟩
  have hnhds : g ⁻¹' interior P ∈ 𝓝 T := (isOpen_interior.preimage hg_cont).mem_nhds hTint
  obtain ⟨s, hTs, hsub⟩ := exists_Ico_subset_of_mem_nhds hnhds ⟨T + 1, by linarith⟩
  have hmid : (T + s) / 2 ∈ Ico T s := ⟨by linarith, by linarith⟩
  have hmemP : g ((T + s) / 2) ∈ P := interior_subset (hsub hmid)
  linarith [hTmax ⟨hmemP, mem_Ici.mpr (by linarith [mem_Ici.mp hT0])⟩]

private lemma exists_isFacet_mem_of_mem_frontier {P : Set E} (hP : IsPolytope P)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) {y : E} (hy : y ∈ frontier P) :
    ∃ F : Set E, IsFacet P F ∧ y ∈ F := by
  rw [hP.isCompact.isClosed.frontier_eq] at hy
  have hy_union : y ∈ ⋃ G ∈ {G : Set E | IsFace P G ∧ G.Nonempty}, intrinsicInterior ℝ G := by
    rw [← eq_biUnion_intrinsicInterior_nonemptyFaces hP]
    exact hy.1
  obtain ⟨G, ⟨hG, hGne⟩, hyG⟩ := mem_iUnion₂.mp hy_union
  have hGP : G ≠ P := by
    rintro rfl
    rw [intrinsicInterior_eq_interior_of_nonempty_interior ⟨p₀, hp₀⟩] at hyG
    exact hy.2 hyG
  obtain ⟨F, hF, hGF⟩ := exists_isFacet_superset hP hG hGne hGP
  exact ⟨F, hF, hGF (intrinsicInterior_subset hyG)⟩

/-- Every convex polytope `P` with nonempty interior in a space of dimension at least `1` has at
least one facet. -/
theorem exists_isFacet_of_nonempty_interior {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ F : Set E, IsFacet P F := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  obtain ⟨p₀, hp₀⟩ := hint
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨T, -, hTfr⟩ := exists_ray_exit hP hu le_rfl (by simpa using interior_subset hp₀)
  obtain ⟨F, hF, -⟩ := exists_isFacet_mem_of_mem_frontier hP hp₀ hTfr
  exact ⟨F, hF⟩

/-- In positive ambient dimension `1 ≤ Module.finrank ℝ E`, every convex polytope `P` with nonempty
interior equals the union of the radial pyramids `pyramid F p₀` over its facets `F` from any
interior apex `p₀ ∈ interior P`. -/
theorem eq_iUnion_pyramid_facets {P : Set E} (hP : IsPolytope P)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) (hd : 1 ≤ Module.finrank ℝ E) :
    P = ⋃ F ∈ {F : Set E | IsFacet P F}, pyramid F p₀ := by
  refine Subset.antisymm (fun x hxP ↦ ?_)
    (iUnion₂_subset fun F hF ↦ pyramid_subset_of_isFacet hP hF (interior_subset hp₀))
  by_cases hxp₀ : x = p₀
  · subst hxp₀
    obtain ⟨F, hF⟩ := exists_isFacet_of_nonempty_interior hP ⟨x, hp₀⟩ hd
    exact mem_iUnion₂.mpr ⟨F, hF, apex_mem_pyramid F x⟩
  · have hv : x - p₀ ≠ 0 := sub_ne_zero.mpr hxp₀
    have hx1 : p₀ + (1 : ℝ) • (x - p₀) ∈ P := by simpa using hxP
    obtain ⟨T, hT1, hTfr⟩ := exists_ray_exit hP hv zero_le_one hx1
    obtain ⟨F, hF, hyF⟩ := exists_isFacet_mem_of_mem_frontier hP hp₀ hTfr
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hTinv_le : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
    refine mem_iUnion₂.mpr ⟨F, hF, (mem_pyramid_iff (hF.isFace.convex hP.convex) hF.nonempty).mpr
      ⟨1 - T⁻¹, ⟨sub_nonneg.mpr hTinv_le, by linarith [inv_pos.mpr hTpos]⟩,
        p₀ + T • (x - p₀), hyF, ?_⟩⟩
    have h1 : 1 - (1 - T⁻¹) = T⁻¹ := by ring
    rw [h1, smul_add, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
    module

end RadialFacetCovering

/-! ### 3. Interior disjointness, volume decomposition, and uniform law transport -/

section DisjointVolumeAndTransport

section InteriorDisjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_facet_supportingHalfspace {P F : Set E} (hP : IsPolytope P)
    (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    ∃ (l : StrongDual ℝ E) (c : ℝ),
      l ≠ 0 ∧ P ⊆ l.supportingHalfspace c ∧
      F = P ∩ frontier (l.supportingHalfspace c) := by
  have hcp : IsCompactPolyhedron P :=
    isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨p₀, interior_subset hp₀⟩, hP⟩
  have hor := ((hcp.isFace_tfae hF.nonempty).out 1 3).mp hF.isFace
  rcases hor with rfl | h
  · exact (hF.ne rfl).elim
  · exact h

omit [FiniteDimensional ℝ E] in
private lemma ray_exit_of_mem_interior_pyramid {P F : Set E} (hP : IsPolytope P)
    (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P)
    {l : StrongDual ℝ E} {c : ℝ} (hl_ne : l ≠ 0) (hsub : P ⊆ l.supportingHalfspace c)
    (hFeq : F = P ∩ frontier (l.supportingHalfspace c))
    {z : E} (hz : z ∈ interior (pyramid F p₀)) :
    ∃ (t : ℝ) (q : E), t ∈ Ioo (0 : ℝ) 1 ∧ q ∈ F ∧ z = (1 - t) • q + t • p₀ ∧
      ∀ s : ℝ, (1 - t)⁻¹ < s → p₀ + s • (z - p₀) ∉ P := by
  have hp₀_lt : l p₀ < c := by
    have hmem : p₀ ∈ interior (l.supportingHalfspace c) := interior_mono hsub hp₀
    rwa [ContinuousLinearMap.interior_supportingHalfspace hl_ne] at hmem
  let δ : ℝ := c - l p₀
  have hδ_pos : 0 < δ := sub_pos.mpr hp₀_lt
  have hF_val : ∀ q ∈ F, l q = c := by
    intro q hq
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hq
    exact hq.2
  have hpyr_bounds : ∀ y ∈ pyramid F p₀, l p₀ ≤ l y ∧ l y ≤ c := by
    intro y hy
    obtain ⟨u, hu, q, hq, rfl⟩ :=
      (mem_pyramid_iff (hF.isFace.convex hP.convex) hF.nonempty).mp hy
    have hly : l ((1 - u) • q + u • p₀) = c - u * δ := by
      simp only [map_add, map_smul, smul_eq_mul, hF_val q hq, δ]
      ring
    rw [hly]
    exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  obtain ⟨t, ht, q, hq, rfl⟩ :=
    (mem_pyramid_iff (hF.isFace.convex hP.convex) hF.nonempty).mp (interior_subset hz)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun ht0 ↦ ?_
    subst ht0
    have hcont : Continuous (fun r : ℝ ↦ ((1 - (0 : ℝ)) • q + (0 : ℝ) • p₀) + r • (q - p₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun r : ℝ ↦ ((1 - (0 : ℝ)) • q + (0 : ℝ) • p₀) + r • (q - p₀)) ⁻¹'
        pyramid F p₀ ∈ 𝓝 (0 : ℝ) :=
      (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_pyr := hε_sub (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      simp [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2), half_lt_self hε_pos])
    have hle := (hpyr_bounds _ hmem_pyr).2
    simp only [sub_zero, one_smul, zero_smul, add_zero, map_add, map_sub, map_smul,
      smul_eq_mul, hF_val q hq] at hle
    nlinarith
  have ht_lt_one : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun ht1 ↦ ?_
    subst ht1
    obtain ⟨q₀, hq₀⟩ := hF.nonempty
    have hcont : Continuous (fun r : ℝ ↦ ((1 - (1 : ℝ)) • q + (1 : ℝ) • p₀) - r • (q₀ - p₀)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hnhds : (fun r : ℝ ↦ ((1 - (1 : ℝ)) • q + (1 : ℝ) • p₀) - r • (q₀ - p₀)) ⁻¹'
        pyramid F p₀ ∈ 𝓝 (0 : ℝ) :=
      (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_pyr := hε_sub (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      simp [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2), half_lt_self hε_pos])
    have hge := (hpyr_bounds _ hmem_pyr).1
    simp only [sub_self, zero_smul, one_smul, zero_add, map_sub, map_smul,
      smul_eq_mul, hF_val q₀ hq₀] at hge
    nlinarith
  refine ⟨t, q, ⟨ht_pos, ht_lt_one⟩, hq, rfl, fun s hs hsP ↦ ?_⟩
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have hs_le : l (p₀ + s • (((1 - t) • q + t • p₀) - p₀)) ≤ c := hsub hsP
  have hval : l (p₀ + s • (((1 - t) • q + t • p₀) - p₀)) = l p₀ + s * (1 - t) * δ := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hF_val q hq, δ]
    ring
  rw [hval] at hs_le
  have hgt : 1 < s * (1 - t) := by
    calc (1 : ℝ) = (1 - t)⁻¹ * (1 - t) := (inv_mul_cancel₀ h1t_pos.ne').symm
      _ < s * (1 - t) := mul_lt_mul_of_pos_right hs h1t_pos
  nlinarith

omit [FiniteDimensional ℝ E] in
private lemma unique_ray_exit_of_mem_inter_interior_pyramid {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) {p₀ : E} (hp₀ : p₀ ∈ interior P)
    {l₁ l₂ : StrongDual ℝ E} {c₁ c₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hsub₁ : P ⊆ l₁.supportingHalfspace c₁) (hsub₂ : P ⊆ l₂.supportingHalfspace c₂)
    (hFeq₁ : F₁ = P ∩ frontier (l₁.supportingHalfspace c₁))
    (hFeq₂ : F₂ = P ∩ frontier (l₂.supportingHalfspace c₂))
    {z : E} (hz₁ : z ∈ interior (pyramid F₁ p₀)) (hz₂ : z ∈ interior (pyramid F₂ p₀)) :
    ∃ (t : ℝ) (q : E), t ∈ Ioo (0 : ℝ) 1 ∧ q ∈ F₁ ∩ F₂ ∧ z = (1 - t) • q + t • p₀ := by
  obtain ⟨t₁, q₁, ht₁, hq₁, hzq₁, hout₁⟩ :=
    ray_exit_of_mem_interior_pyramid hP hF₁ hp₀ hl₁ hsub₁ hFeq₁ hz₁
  obtain ⟨t₂, q₂, ht₂, hq₂, hzq₂, hout₂⟩ :=
    ray_exit_of_mem_interior_pyramid hP hF₂ hp₀ hl₂ hsub₂ hFeq₂ hz₂
  have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
  have h1t₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂.2
  have hray₁ : p₀ + (1 - t₁)⁻¹ • (z - p₀) = q₁ := by
    rw [hzq₁]
    have hdiff : ((1 - t₁) • q₁ + t₁ • p₀) - p₀ = (1 - t₁) • (q₁ - p₀) := by module
    rw [hdiff, smul_smul, inv_mul_cancel₀ h1t₁.ne', one_smul, add_sub_cancel]
  have hray₂ : p₀ + (1 - t₂)⁻¹ • (z - p₀) = q₂ := by
    rw [hzq₂]
    have hdiff : ((1 - t₂) • q₂ + t₂ • p₀) - p₀ = (1 - t₂) • (q₂ - p₀) := by module
    rw [hdiff, smul_smul, inv_mul_cancel₀ h1t₂.ne', one_smul, add_sub_cancel]
  have hs_le₁ : (1 - t₁)⁻¹ ≤ (1 - t₂)⁻¹ := by
    by_contra hlt
    push Not at hlt
    exact hout₂ _ hlt (hray₁ ▸ hF₁.isFace.subset hq₁)
  have hs_le₂ : (1 - t₂)⁻¹ ≤ (1 - t₁)⁻¹ := by
    by_contra hlt
    push Not at hlt
    exact hout₁ _ hlt (hray₂ ▸ hF₂.isFace.subset hq₂)
  have hs_eq : (1 - t₁)⁻¹ = (1 - t₂)⁻¹ := le_antisymm hs_le₁ hs_le₂
  have hq_eq : q₁ = q₂ := by rw [← hray₁, ← hray₂, hs_eq]
  exact ⟨t₁, q₁, ht₁, ⟨hq₁, hq_eq ▸ hq₂⟩, hzq₁⟩

/-- For distinct facets `F₁ ≠ F₂` of a convex polytope `P` and any interior apex `p₀ ∈ interior P`,
the interiors of the radial facet pyramids `pyramid F₁ p₀` and `pyramid F₂ p₀` are disjoint. -/
theorem disjoint_interior_pyramid_of_isFacet {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hne : F₁ ≠ F₂)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    Disjoint (interior (pyramid F₁ p₀)) (interior (pyramid F₂ p₀)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨l₁, c₁, hl₁, hsub₁, hFeq₁⟩ := exists_facet_supportingHalfspace hP hF₁ hp₀
  obtain ⟨l₂, c₂, hl₂, hsub₂, hFeq₂⟩ := exists_facet_supportingHalfspace hP hF₂ hp₀
  obtain ⟨t, q, ht, hq, hzq⟩ := unique_ray_exit_of_mem_inter_interior_pyramid
    hP hF₁ hF₂ hp₀ hl₁ hl₂ hsub₁ hsub₂ hFeq₁ hFeq₂ hz₁ hz₂
  have hnot_sub : ¬ (F₁ ⊆ F₂) := fun hsub ↦ hne (eq_of_isFacet_subset_isFacet hP hF₁ hF₂ hsub)
  obtain ⟨w, hwF₁, hwF₂⟩ := Set.not_subset.mp hnot_sub
  have hl₁_q : l₁ q = c₁ := by
    have hq₁ := hq.1
    rw [hFeq₁, ContinuousLinearMap.frontier_supportingHalfspace hl₁] at hq₁
    exact hq₁.2
  have hl₁_w : l₁ w = c₁ := by
    rw [hFeq₁, ContinuousLinearMap.frontier_supportingHalfspace hl₁] at hwF₁
    exact hwF₁.2
  have hl₂_q : l₂ q = c₂ := by
    have hq₂ := hq.2
    rw [hFeq₂, ContinuousLinearMap.frontier_supportingHalfspace hl₂] at hq₂
    exact hq₂.2
  have hl₂_w_lt : l₂ w < c₂ := by
    refine lt_of_le_of_ne (hsub₂ (hF₁.isFace.subset hwF₁)) fun heq ↦ hwF₂ ?_
    rw [hFeq₂, ContinuousLinearMap.frontier_supportingHalfspace hl₂]
    exact ⟨hF₁.isFace.subset hwF₁, heq⟩
  have hcont : Continuous (fun ε : ℝ ↦ z + ε • (w - q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun ε : ℝ ↦ z + ε • (w - q)) ⁻¹'
      (interior (pyramid F₁ p₀) ∩ interior (pyramid F₂ p₀)) ∈ 𝓝 (0 : ℝ) :=
    (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa using (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hz₁, hz₂⟩)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hz' : z + ε • (w - q) ∈ interior (pyramid F₁ p₀) ∩ interior (pyramid F₂ p₀) :=
    hδ_sub (by simp [ε, Real.norm_of_nonneg hε_pos.le, half_lt_self hδ_pos])
  obtain ⟨t', q', ht', hq', hzq'⟩ := unique_ray_exit_of_mem_inter_interior_pyramid
    hP hF₁ hF₂ hp₀ hl₁ hl₂ hsub₁ hsub₂ hFeq₁ hFeq₂ hz'.1 hz'.2
  have hl₁_z' : l₁ (z + ε • (w - q)) = l₁ z := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hl₁_w, hl₁_q, sub_self, mul_zero, add_zero]
  have hl₁_q' : l₁ q' = c₁ := by
    have hq'₁ := hq'.1
    rw [hFeq₁, ContinuousLinearMap.frontier_supportingHalfspace hl₁] at hq'₁
    exact hq'₁.2
  have hp₀_lt₁ : l₁ p₀ < c₁ := by
    have hmem : p₀ ∈ interior (l₁.supportingHalfspace c₁) := interior_mono hsub₁ hp₀
    rwa [ContinuousLinearMap.interior_supportingHalfspace hl₁] at hmem
  have ht_eq : t' = t := by
    have h1 : l₁ ((1 - t') • q' + t' • p₀) = c₁ - t' * (c₁ - l₁ p₀) := by
      simp only [map_add, map_smul, smul_eq_mul, hl₁_q']; ring
    have h2 : l₁ ((1 - t) • q + t • p₀) = c₁ - t * (c₁ - l₁ p₀) := by
      simp only [map_add, map_smul, smul_eq_mul, hl₁_q]; ring
    rw [← hzq', hl₁_z'] at h1
    rw [← hzq] at h2
    rw [h2] at h1
    have hmul : t' * (c₁ - l₁ p₀) = t * (c₁ - l₁ p₀) := by linarith
    exact mul_right_cancel₀ (sub_ne_zero.mpr hp₀_lt₁.ne') hmul
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hq'_formula : q' = q + ((1 - t)⁻¹ * ε) • (w - q) := by
    have hstep : (1 - t) • q' = (1 - t) • q + ε • (w - q) := by
      have hlin : (1 - t) • q' + t • p₀ = ((1 - t) • q + t • p₀) + ε • (w - q) := by
        rw [← hzq, ← ht_eq, ← hzq']
      calc (1 - t) • q' = ((1 - t) • q' + t • p₀) - t • p₀ := by module
        _ = (((1 - t) • q + t • p₀) + ε • (w - q)) - t • p₀ := by rw [hlin]
        _ = (1 - t) • q + ε • (w - q) := by module
    calc q' = (1 - t)⁻¹ • ((1 - t) • q') := by
          rw [smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul]
      _ = (1 - t)⁻¹ • ((1 - t) • q + ε • (w - q)) := by rw [hstep]
      _ = q + ((1 - t)⁻¹ * ε) • (w - q) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul, smul_smul]
  have hl₂_q' : l₂ q' = c₂ := by
    have hq'₂ := hq'.2
    rw [hFeq₂, ContinuousLinearMap.frontier_supportingHalfspace hl₂] at hq'₂
    exact hq'₂.2
  rw [hq'_formula, map_add, map_smul, map_sub, smul_eq_mul, hl₂_q] at hl₂_q'
  have hprod_pos : 0 < (1 - t)⁻¹ * ε := mul_pos (inv_pos.mpr h1t_pos) hε_pos
  nlinarith

end InteriorDisjoint

section VolumeAndTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For distinct facets `F₁ ≠ F₂` of a convex polytope `P` and any interior apex `p₀ ∈ interior P`,
the radial facet pyramids `pyramid F₁ p₀` and `pyramid F₂ p₀` are almost everywhere disjoint with
respect to `volume`. -/
theorem aeDisjoint_pyramid_of_isFacet {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hne : F₁ ≠ F₂)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    AEDisjoint volume (pyramid F₁ p₀) (pyramid F₂ p₀) :=
  (convex_pyramid F₁ p₀).aedisjoint_of_disjoint_interior (convex_pyramid F₂ p₀)
    (disjoint_interior_pyramid_of_isFacet hP hF₁ hF₂ hne hp₀)

/-- In positive ambient dimension `1 ≤ Module.finrank ℝ E`, the Lebesgue measure of a convex
polytope `P` with nonempty interior equals the sum of the Lebesgue measures of the radial facet
pyramids `pyramid F p₀` over `hP.finite_facets.toFinset` for any interior apex `p₀ ∈ interior P`. -/
theorem volume_eq_sum_pyramid_facets {P : Set E} (hP : IsPolytope P)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) (hd : 1 ≤ Module.finrank ℝ E) :
    volume P = ∑ F ∈ hP.finite_facets.toFinset, volume (pyramid F p₀) := by
  have hunion : P = ⋃ F ∈ hP.finite_facets.toFinset, pyramid F p₀ := by
    conv_lhs => rw [eq_iUnion_pyramid_facets hP hp₀ hd]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, Set.Finite.mem_toFinset]
  conv_lhs => rw [hunion]
  refine measure_biUnion_finset₀ (fun F₁ hF₁ F₂ hF₂ hne ↦ ?_)
    (fun F _ ↦ (convex_pyramid F p₀).nullMeasurableSet volume)
  exact aeDisjoint_pyramid_of_isFacet hP (hP.finite_facets.mem_toFinset.mp hF₁)
    (hP.finite_facets.mem_toFinset.mp hF₂) hne hp₀

/-- In positive ambient dimension `1 ≤ Module.finrank ℝ E`, the real Lebesgue volume of a convex
polytope `P` with nonempty interior equals the sum of the real volumes of the radial facet
pyramids `pyramid F p₀` over `hP.finite_facets.toFinset` for any interior apex `p₀ ∈ interior P`. -/
theorem volumeReal_eq_sum_pyramid_facets {P : Set E} (hP : IsPolytope P)
    {p₀ : E} (hp₀ : p₀ ∈ interior P) (hd : 1 ≤ Module.finrank ℝ E) :
    volume.real P = ∑ F ∈ hP.finite_facets.toFinset, volume.real (pyramid F p₀) := by
  simp only [measureReal_def, volume_eq_sum_pyramid_facets hP hp₀ hd]
  refine ENNReal.toReal_sum fun F hF ↦ ?_
  have hF_fac : IsFacet P F := hP.finite_facets.mem_toFinset.mp hF
  exact (isPolytope_pyramid (hP.of_isFace hF_fac.isFace) p₀).isCompact.measure_lt_top.ne

/-- Any affine equivalence `e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E` mapping
`TauCeti.fullSimplex (Module.finrank ℝ E)` onto a measurable set `S` transports the uniform
conditional Lebesgue measure `volume[|TauCeti.fullSimplex (Module.finrank ℝ E)]` onto
`volume[|S]`. -/
theorem map_cond_fullSimplex_affineEquiv
    (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E)
    {S : Set E} (hS : MeasurableSet S)
    (heS : e '' TauCeti.fullSimplex (Module.finrank ℝ E) = S) :
    (volume[|TauCeti.fullSimplex (Module.finrank ℝ E)]).map e = volume[|S] := by
  let d := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin d)
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let φ : F ≃ᵃ[ℝ] F := e.trans b.repr.toLinearEquiv.toAffineEquiv
  let c : ℝ := |LinearMap.det (φ.linear : F →ₗ[ℝ] F)|
  have hdet_ne : LinearMap.det (φ.linear : F →ₗ[ℝ] F) ≠ 0 := by
    have hcomp :
        (φ.linear : F →ₗ[ℝ] F).comp (φ.linear.symm : F →ₗ[ℝ] F) = LinearMap.id := by
      ext x
      simp
    have hdet1 :
        LinearMap.det (φ.linear : F →ₗ[ℝ] F) * LinearMap.det (φ.linear.symm : F →ₗ[ℝ] F) = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hdet1
  have hc_pos : 0 < c := abs_pos.mpr hdet_ne
  let k : ENNReal := (ENNReal.ofReal c)⁻¹
  have hk₀ : k ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hk_top : k ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hscale : ∀ A : Set E, MeasurableSet A → volume (e ⁻¹' A) = k * volume A := by
    intro A hA
    have hpre : e ⁻¹' A = φ ⁻¹' (b.repr '' A) := by
      ext x
      simp [φ, b.repr.injective.mem_set_image]
    have hvol_φ := Measure.addHaar_image_affineEquiv volume φ (φ ⁻¹' (b.repr '' A))
    rw [φ.surjective.image_preimage] at hvol_φ
    have hvol_img : volume (b.repr '' A) = volume A := by
      have hmeas_img : MeasurableSet (b.repr '' A) :=
        b.repr.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hA
      have hmp := b.repr.measurePreserving.measure_preimage hmeas_img.nullMeasurableSet
      rw [b.repr.injective.preimage_image] at hmp
      exact hmp.symm
    calc volume (e ⁻¹' A)
        = volume (φ ⁻¹' (b.repr '' A)) := by rw [hpre]
      _ = k * (ENNReal.ofReal c * volume (φ ⁻¹' (b.repr '' A))) := by
          rw [← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ = k * volume (b.repr '' A) := by rw [← hvol_φ]
      _ = k * volume A := by rw [hvol_img]
  have he_pre : e ⁻¹' S = TauCeti.fullSimplex d := by
    rw [← heS, e.injective.preimage_image]
  have he_meas : Measurable e := e.toAffineMap.continuous_of_finiteDimensional.measurable
  rw [← he_pre]
  exact ProbabilityTheory.map_cond_preimage he_meas hk₀ hk_top hscale hS

/-- For every facet `F` of a full-dimensional simplicial polytope `P` and every interior apex
`p₀ ∈ interior P`, there exists an affine equivalence
`e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E` mapping
`TauCeti.fullSimplex (Module.finrank ℝ E)` onto `pyramid F p₀` and pushing
`volume[|TauCeti.fullSimplex (Module.finrank ℝ E)]` onto `volume[|pyramid F p₀]`. -/
theorem map_cond_fullSimplex_pyramid_of_isFacet {P F : Set E}
    (hP : IsSimplicialPolytope P) (hF : IsFacet P F) {p₀ : E} (hp₀ : p₀ ∈ interior P) :
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E,
      e '' TauCeti.fullSimplex (Module.finrank ℝ E) = pyramid F p₀ ∧
      (volume[|TauCeti.fullSimplex (Module.finrank ℝ E)]).map e = volume[|pyramid F p₀] := by
  obtain ⟨e, he⟩ := exists_affineEquiv_fullSimplex_eq_pyramid hP hF hp₀
  have hmeas : MeasurableSet (pyramid F p₀) :=
    (isPolytope_pyramid (hP.isPolytope.of_isFace hF.isFace) p₀).isCompact.isClosed.measurableSet
  exact ⟨e, he, map_cond_fullSimplex_affineEquiv e hmeas he⟩

end VolumeAndTransport

end DisjointVolumeAndTransport

/-! ### 4. Two-dimensional triangle and square witnesses -/

section TwoDimWitnesses

/-- Two-dimensional triangle witness: for any `p₀ ∈ interior (TauCeti.fullSimplex 2)`,
`TauCeti.fullSimplex 2` is the union of the radial pyramids `pyramid F p₀` over its facets `F`. -/
theorem eq_iUnion_pyramid_facets_fullSimplex_two
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior (TauCeti.fullSimplex 2)) :
    TauCeti.fullSimplex 2 =
      ⋃ F ∈ {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet (TauCeti.fullSimplex 2) F},
        pyramid F p₀ :=
  eq_iUnion_pyramid_facets (isSimplicialPolytope_fullSimplex 2).isPolytope hp₀
    (by rw [finrank_euclideanSpace_fin]; omega)

/-- Two-dimensional triangle volume witness: for any `p₀ ∈ interior (TauCeti.fullSimplex 2)`,
`volume.real (TauCeti.fullSimplex 2)` equals the sum of `volume.real (pyramid F p₀)` over all
facets `F` of `TauCeti.fullSimplex 2`. -/
theorem volumeReal_fullSimplex_two_eq_sum_pyramid_facets
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior (TauCeti.fullSimplex 2)) :
    volume.real (TauCeti.fullSimplex 2) =
      ∑ F ∈ (isSimplicialPolytope_fullSimplex 2).isPolytope.finite_facets.toFinset,
        volume.real (pyramid F p₀) :=
  volumeReal_eq_sum_pyramid_facets (isSimplicialPolytope_fullSimplex 2).isPolytope hp₀
    (by rw [finrank_euclideanSpace_fin]; omega)

/-- Two-dimensional square witness: for any interior point `p₀ ∈ interior (symmUnitCube 2)`,
`symmUnitCube 2` is the union of the radial pyramids `pyramid F p₀` over its facets `F`. -/
theorem eq_iUnion_pyramid_facets_symmUnitCube_two
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior (symmUnitCube 2)) :
    symmUnitCube 2 =
      ⋃ F ∈ {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet (symmUnitCube 2) F},
        pyramid F p₀ :=
  eq_iUnion_pyramid_facets isSimplicialPolytope_symmUnitCube_two.isPolytope hp₀
    (by rw [finrank_euclideanSpace_fin]; omega)

/-- Two-dimensional square volume witness: for any `p₀ ∈ interior (symmUnitCube 2)`,
`volume.real (symmUnitCube 2)` equals the sum of `volume.real (pyramid F p₀)` over all facets `F`
of `symmUnitCube 2`. -/
theorem volumeReal_symmUnitCube_two_eq_sum_pyramid_facets
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior (symmUnitCube 2)) :
    volume.real (symmUnitCube 2) =
      ∑ F ∈ isSimplicialPolytope_symmUnitCube_two.isPolytope.finite_facets.toFinset,
        volume.real (pyramid F p₀) :=
  volumeReal_eq_sum_pyramid_facets isSimplicialPolytope_symmUnitCube_two.isPolytope hp₀
    (by rw [finrank_euclideanSpace_fin]; omega)

end TwoDimWitnesses

end Convex
