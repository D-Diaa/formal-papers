module

public import PaperLib.Geometry.Convex.Polytope.Flags

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Geometric Pulling Triangulations of Convex Polytopes Indexed by Graded Flags

Reusable geometric and measure-theoretic theory of pulling triangulations of convex polytopes in
finite-dimensional real normed and inner product spaces (C. W. Lee, *Subdivisions and
triangulations of polytopes*, in *Handbook of Discrete and Computational Geometry*, 1997; J. A.
De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and Applications*,
Springer, 2010, §4.3.4), built directly on `Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsFacet`,
`Convex.IsGradedFlag`, and `Convex.addHaar_frontier`:

- **Face-minimizing vertices and pulling simplices** (`Convex.faceMinVertex`,
  `Convex.flagPullingVertices`, `Convex.flagPullingSimplex`): for any ranking $r \colon E \to
  \mathbb{N}$ injective on $\mathrm{ext}(P)$, each nonempty face $F$ of $P$ has a unique vertex
  $\mathrm{faceMinVertex}(P, r, F) \in \mathrm{ext}(P) \cap F$ minimizing $r$, inclusion reverses
  minimum ranks (`r_faceMinVertex_mono`), subfaces preserve minimizing vertices
  (`faceMinVertex_of_isFace`), and every graded flag $F = (F_0 \subset \dots \subset F_k = P)$
  determines a pulling simplex $\Delta_r(F) = \mathrm{conv}\{\mathrm{faceMinVertex}(P, r, F_i) \mid
  0 \le i \le k\} \subseteq P$ (`flagPullingSimplex_subset`).
- **Covering and interior disjointness**: $P$ equals the union of $\Delta_r(F)$ over all graded
  flags $F$ of $P$ (`eq_iUnion_flagPullingSimplex`); distinct graded flags with affinely
  independent pulling vertices span simplices with disjoint intrinsic interiors
  (`disjoint_intrinsicInterior_flagPullingSimplex`); and in dimension $d = \dim_{\mathbb{R}} E$,
  distinct graded flags of length $d + 1$ span pulling simplices with disjoint ambient interiors
  (`disjoint_interior_flagPullingSimplex`, with degenerate pulling simplices having empty
  interior).
- **Almost-everywhere disjointness and Lebesgue volume decomposition**: in a $d$-dimensional real
  inner product space, distinct graded flags have `AEDisjoint volume` pulling simplices
  (`aeDisjoint_flagPullingSimplex`), yielding the exact volume decomposition
  $\mathrm{vol}(P) = \sum_F \mathrm{vol}(\Delta_r(F))$ (`volumeReal_eq_sum_flagPullingSimplex`,
  `volumeReal_eq_finsum_flagPullingSimplex`, `volumeReal_eq_tsum_flagPullingSimplex`).

## Main declarations

- `Convex.faceMinVertex`, `Convex.faceMinVertex_def`, `Convex.faceMinVertex_singleton`,
  `Convex.faceMinVertex_mem_extremePoints`, `Convex.faceMinVertex_mem`,
  `Convex.r_faceMinVertex_le`, `Convex.faceMinVertex_eq_iff`, `Convex.r_faceMinVertex_mono`,
  `Convex.faceMinVertex_of_isFace`
- `Convex.flagPullingVertices`, `Convex.flagPullingVertices_def`,
  `Convex.flagPullingVertices_apply`, `Convex.flagPullingSimplex`, `Convex.flagPullingSimplex_def`,
  `Convex.convex_flagPullingSimplex`, `Convex.flagPullingSimplex_subset`
- `Convex.eq_iUnion_flagPullingSimplex`, `Convex.disjoint_intrinsicInterior_flagPullingSimplex`,
  `Convex.disjoint_interior_flagPullingSimplex`, `Convex.aeDisjoint_flagPullingSimplex`,
  `Convex.volumeReal_eq_sum_flagPullingSimplex`,
  `Convex.volumeReal_eq_finsum_flagPullingSimplex`, `Convex.volumeReal_eq_tsum_flagPullingSimplex`
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Convex

/-! ### 1. Face-minimizing vertices and pulling simplices -/

section PullingDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For `P ⊆ E`, `r : E → ℕ`, and `F ⊆ E`, `faceMinVertex P r F` selects an `r`-minimizing vertex
in `P.extremePoints ℝ ∩ F` when one exists (unique when `P` is a polytope, `F` is a nonempty face,
and `r` is injective on `P.extremePoints ℝ`). -/
noncomputable def faceMinVertex (P : Set E) (r : E → ℕ) (F : Set E) : E :=
  Classical.epsilon fun v : E ↦
    v ∈ P.extremePoints ℝ ∩ F ∧ ∀ w ∈ P.extremePoints ℝ ∩ F, r v ≤ r w

/-- Definitional unfolding of `Convex.faceMinVertex`. -/
theorem faceMinVertex_def (P : Set E) (r : E → ℕ) (F : Set E) :
    faceMinVertex P r F = Classical.epsilon fun v : E ↦
      v ∈ P.extremePoints ℝ ∩ F ∧ ∀ w ∈ P.extremePoints ℝ ∩ F, r v ≤ r w := rfl

/-- On `{x}` at an extreme point `x ∈ P.extremePoints ℝ`, `faceMinVertex P r {x} = x`. -/
theorem faceMinVertex_singleton {P : Set E} (r : E → ℕ) {x : E} (hx : x ∈ P.extremePoints ℝ) :
    faceMinVertex P r {x} = x := by
  have hex : ∃ v : E, v ∈ P.extremePoints ℝ ∩ ({x} : Set E) ∧
      ∀ w ∈ P.extremePoints ℝ ∩ ({x} : Set E), r v ≤ r w :=
    ⟨x, ⟨hx, mem_singleton x⟩, fun w hw ↦ by rw [mem_singleton_iff.mp hw.2]⟩
  exact mem_singleton_iff.mp (Classical.epsilon_spec hex).1.2

@[simp]
theorem faceMinVertex_singleton_self (r : E → ℕ) (x : E) :
    faceMinVertex ({x} : Set E) r {x} = x := faceMinVertex_singleton r (by simp)

/-- The **pulling vertices** `i ↦ faceMinVertex P r (F i)` of a face chain `F` in `P`. -/
noncomputable def flagPullingVertices (P : Set E) (r : E → ℕ) {k : ℕ}
    (F : Fin (k + 1) → Set E) : Fin (k + 1) → E := fun i ↦ faceMinVertex P r (F i)

/-- Definitional unfolding of `Convex.flagPullingVertices`. -/
theorem flagPullingVertices_def (P : Set E) (r : E → ℕ) {k : ℕ} (F : Fin (k + 1) → Set E) :
    flagPullingVertices P r F = fun i ↦ faceMinVertex P r (F i) := rfl

@[simp, grind =]
theorem flagPullingVertices_apply (P : Set E) (r : E → ℕ) {k : ℕ}
    (F : Fin (k + 1) → Set E) (i : Fin (k + 1)) :
    flagPullingVertices P r F i = faceMinVertex P r (F i) := rfl

/-- The **pulling simplex** `convexHull ℝ (Set.range (flagPullingVertices P r F))`. -/
noncomputable def flagPullingSimplex (P : Set E) (r : E → ℕ) {k : ℕ}
    (F : Fin (k + 1) → Set E) : Set E := convexHull ℝ (Set.range (flagPullingVertices P r F))

/-- Definitional unfolding of `Convex.flagPullingSimplex`. -/
theorem flagPullingSimplex_def (P : Set E) (r : E → ℕ) {k : ℕ} (F : Fin (k + 1) → Set E) :
    flagPullingSimplex P r F = convexHull ℝ (Set.range (flagPullingVertices P r F)) := rfl

/-- Every pulling simplex is convex. -/
theorem convex_flagPullingSimplex (P : Set E) (r : E → ℕ) {k : ℕ} (F : Fin (k + 1) → Set E) :
    Convex ℝ (flagPullingSimplex P r F) := convex_convexHull ℝ _

end PullingDefs

section PullingNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_min_extremePoint_of_isFace {P F : Set E} (hP : IsPolytope P)
    (r : E → ℕ) (hF : IsFace P F) (hFne : F.Nonempty) :
    ∃ v : E, v ∈ P.extremePoints ℝ ∩ F ∧ ∀ w ∈ P.extremePoints ℝ ∩ F, r v ≤ r w := by
  classical
  have hfin : (P.extremePoints ℝ ∩ F).Finite := hP.extremePoints_finite.subset inter_subset_left
  have hne : (P.extremePoints ℝ ∩ F).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq := IsFace.eq_convexHull_extremePoints hP hF
    rw [hemp, convexHull_empty] at heq; exact hFne.ne_empty heq
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image hfin.toFinset r
    (by rwa [← Finset.coe_nonempty, hfin.coe_toFinset])
  exact ⟨v, hfin.mem_toFinset.mp hv, fun w hw ↦ hmin w (hfin.mem_toFinset.mpr hw)⟩

/-- For any nonempty face `F` of a polytope `P`, `faceMinVertex P r F ∈ P.extremePoints ℝ ∩ F`. -/
theorem faceMinVertex_mem_extremePoints {P F : Set E} (hP : IsPolytope P) (r : E → ℕ)
    (hF : IsFace P F) (hFne : F.Nonempty) : faceMinVertex P r F ∈ P.extremePoints ℝ ∩ F :=
  (Classical.epsilon_spec (exists_min_extremePoint_of_isFace hP r hF hFne)).1

/-- For any nonempty face `F` of a convex polytope `P`, `faceMinVertex P r F ∈ F`. -/
theorem faceMinVertex_mem {P F : Set E} (hP : IsPolytope P) (r : E → ℕ)
    (hF : IsFace P F) (hFne : F.Nonempty) : faceMinVertex P r F ∈ F :=
  (faceMinVertex_mem_extremePoints hP r hF hFne).2

/-- `faceMinVertex P r F` minimizes `r` over all vertices in `P.extremePoints ℝ ∩ F`. -/
theorem r_faceMinVertex_le {P F : Set E} (hP : IsPolytope P) (r : E → ℕ)
    (hF : IsFace P F) (hFne : F.Nonempty) {w : E} (hw : w ∈ P.extremePoints ℝ ∩ F) :
    r (faceMinVertex P r F) ≤ r w :=
  (Classical.epsilon_spec (exists_min_extremePoint_of_isFace hP r hF hFne)).2 w hw

/-- Uniqueness characterization of `faceMinVertex P r F` when `r` is injective on
`P.extremePoints ℝ`. -/
theorem faceMinVertex_eq_iff {P F : Set E} {r : E → ℕ} {v : E} (hP : IsPolytope P)
    (hr : Set.InjOn r (P.extremePoints ℝ)) (hF : IsFace P F) (hFne : F.Nonempty) :
    faceMinVertex P r F = v ↔
      v ∈ P.extremePoints ℝ ∩ F ∧ ∀ w ∈ P.extremePoints ℝ ∩ F, r v ≤ r w :=
  ⟨fun h ↦ h ▸ ⟨faceMinVertex_mem_extremePoints hP r hF hFne,
      fun _ hw ↦ r_faceMinVertex_le hP r hF hFne hw⟩,
   fun ⟨hv, hmin⟩ ↦
     have hu := faceMinVertex_mem_extremePoints hP r hF hFne
     hr hu.1 hv.1 (le_antisymm (r_faceMinVertex_le hP r hF hFne hv) (hmin _ hu))⟩

/-- Inclusion reverses minimum vertex ranks: if `F₁ ⊆ F₂` are nonempty faces of `P`, then
`r (faceMinVertex P r F₂) ≤ r (faceMinVertex P r F₁)`. -/
theorem r_faceMinVertex_mono {P F₁ F₂ : Set E} (hP : IsPolytope P) (r : E → ℕ)
    (hF₁ : IsFace P F₁) (hF₂ : IsFace P F₂) (hF₁ne : F₁.Nonempty) (hsub : F₁ ⊆ F₂) :
    r (faceMinVertex P r F₂) ≤ r (faceMinVertex P r F₁) := by
  have hm := faceMinVertex_mem_extremePoints hP r hF₁ hF₁ne
  exact r_faceMinVertex_le hP r hF₂ (hF₁ne.mono hsub) ⟨hm.1, hsub hm.2⟩

/-- Every pulling simplex of a graded flag of a convex polytope `P` is contained in `P`. -/
theorem flagPullingSimplex_subset {P : Set E} (hP : IsPolytope P) (r : E → ℕ)
    {k : ℕ} {F : Fin (k + 1) → Set E} (hF : IsGradedFlag P F) : flagPullingSimplex P r F ⊆ P :=
  convexHull_min (by
    rintro _ ⟨i, rfl⟩
    exact (hF.isFace i).subset (faceMinVertex_mem hP r (hF.isFace i) (hF.nonempty i))) hP.convex

end PullingNormed

/-! ### 2. Covering and disjointness of intrinsic and ambient interiors -/

section PullingFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Consistency of `faceMinVertex` on subfaces: for `IsFace P H` and nonempty `IsFace H G`,
`faceMinVertex H r G = faceMinVertex P r G`. -/
theorem faceMinVertex_of_isFace {P H G : Set E} {r : E → ℕ} (hP : IsPolytope P)
    (hr : Set.InjOn r (P.extremePoints ℝ)) (hH : IsFace P H) (hG : IsFace H G) (hGne : G.Nonempty) :
    faceMinVertex H r G = faceMinVertex P r G := by
  have hGP : IsFace P G := hH.trans hP hG
  have hext_eq : H.extremePoints ℝ ∩ G = P.extremePoints ℝ ∩ G := by
    rw [hH.extremePoints_eq, inter_assoc, inter_eq_self_of_subset_right hG.subset]
  rw [faceMinVertex_eq_iff (hP.of_isFace hH) (hr.mono (hH.extremePoints_eq ▸ inter_subset_left))
    hG hGne, hext_eq]
  exact ⟨faceMinVertex_mem_extremePoints hP r hGP hGne,
    fun _ hw ↦ r_faceMinVertex_le hP r hGP hGne hw⟩

private lemma isPolytope_eq_affineSpan_inter_facets {P : Set E} (hP : IsPolytope P)
    (hdim : 1 ≤ affineDim P) :
    ∃ (l : Set E → StrongDual ℝ E) (c : Set E → ℝ),
      (∀ H ∈ hP.finite_facets.toFinset, (∀ u ∈ P, l H u ≤ c H) ∧ H = {u ∈ P | l H u = c H}) ∧
      P = {z ∈ (affineSpan ℝ P : Set E) | ∀ H ∈ hP.finite_facets.toFinset, l H z ≤ c H} := by
  classical
  have hPne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, affineDim_empty] at hdim; omega
  have hex_exp (H : Set E) : ∃ p : StrongDual ℝ E × ℝ, IsFacet P H →
      (∀ u ∈ P, p.1 u ≤ p.2) ∧ H = {u ∈ P | p.1 u = p.2} := by
    by_cases hH : IsFacet P H
    · obtain ⟨l₀, hl₀⟩ := (isFace_iff.mp hH.isFace) hH.nonempty
      obtain ⟨y₀, hy₀⟩ := hH.nonempty
      have hy₀_max : y₀ ∈ P ∧ ∀ v ∈ P, l₀ v ≤ l₀ y₀ := by rwa [hl₀] at hy₀
      refine ⟨(l₀, l₀ y₀), fun _ ↦ ⟨hy₀_max.2, ?_⟩⟩; rw [hl₀]; ext u
      exact and_congr_right fun huP ↦
        ⟨fun hmax ↦ le_antisymm (hy₀_max.2 u huP) (hmax y₀ hy₀_max.1),
         fun heq v hvP ↦ heq ▸ hy₀_max.2 v hvP⟩
    · exact ⟨(0, 0), fun h ↦ False.elim (hH h)⟩
  choose p hp using hex_exp
  refine ⟨fun H ↦ (p H).1, fun H ↦ (p H).2,
    fun H hH ↦ hp H (hP.finite_facets.mem_toFinset.mp hH),
    Subset.antisymm (fun z hz ↦ ⟨subset_affineSpan ℝ P hz,
      fun H hH ↦ (hp H (hP.finite_facets.mem_toFinset.mp hH)).1 z hz⟩) ?_⟩
  rintro z ⟨hzA, hzle⟩; by_contra hznot
  obtain ⟨q₀, hq₀int⟩ := hPne.intrinsicInterior hP.convex
  have hq₀P : q₀ ∈ P := intrinsicInterior_subset hq₀int
  let f : ℝ → E := AffineMap.lineMap q₀ z
  have hf_cont : Continuous f := AffineMap.lineMap_continuous
  obtain ⟨s₀, ⟨hs₀P, hs₀0, hs₀1⟩, hs₀max⟩ := (isCompact_Icc.of_isClosed_subset
    ((hP.isCompact.isClosed.preimage hf_cont).inter isClosed_Icc)
    inter_subset_right).exists_isGreatest ⟨0, by simpa [f] using hq₀P, le_rfl, zero_le_one⟩
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀1 fun h1 ↦ hznot (by simpa [f, h1] using hs₀P)
  let w : E := f s₀
  have hw_not_int : w ∉ intrinsicInterior ℝ P := fun hw_int ↦ by
    obtain ⟨u, hs₀u, hsub⟩ := exists_Ico_subset_of_mem_nhds (hf_cont.continuousAt.preimage_mem_nhds
      (TauCeti.mem_intrinsicInterior_iff_eventually.mp hw_int).2) ⟨1, hs₀_lt1⟩
    let t : ℝ := (s₀ + min u 1) / 2
    have hftP : f t ∈ P := hsub ⟨by dsimp [t]; linarith [lt_min hs₀u hs₀_lt1],
      by dsimp [t]; linarith [min_le_left u 1, lt_min hs₀u hs₀_lt1]⟩
      (AffineMap.lineMap_mem t (subset_affineSpan ℝ P hq₀P) hzA)
    have ht_le : t ≤ s₀ := hs₀max ⟨hftP, by dsimp [t]; linarith [lt_min hs₀u hs₀_lt1],
      by dsimp [t]; linarith [min_le_right u 1]⟩
    dsimp [t] at ht_le; linarith [lt_min hs₀u hs₀_lt1]
  obtain ⟨H, hHfac, hMH⟩ := exists_isFacet_superset hP (isFace_minimalFace hP hs₀P)
    (minimalFace_nonempty P w) fun heq ↦
      hw_not_int ((eq_minimalFace_iff_mem_intrinsicInterior hP (isFace_self P) hs₀P).mp heq.symm)
  obtain ⟨hlH_le, hH_eq⟩ := hp H hHfac
  have hlH_w : (p H).1 w = (p H).2 := (hH_eq ▸ hMH (mem_minimalFace P w)).2
  have hlH_q₀_lt : (p H).1 q₀ < (p H).2 := lt_of_le_of_ne (hlH_le q₀ hq₀P) fun heq ↦
    hHfac.ne ((isFace_iff.mp hHfac.isFace).eq_of_mem_intrinsicInterior (hH_eq ▸ ⟨hq₀P, heq⟩) hq₀int)
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀0 fun h0 ↦ by
    have : w = q₀ := by simp [w, f, ← h0]
    linarith [this ▸ hlH_w]
  have haff : (p H).1 w = (1 - s₀) * (p H).1 q₀ + s₀ * (p H).1 z := by
    simp only [w, f, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
  nlinarith [hzle H (hP.finite_facets.mem_toFinset.mpr hHfac)]

private lemma exists_isFacet_exit_ray {P : Set E} (hP : IsPolytope P) (hdim : 1 ≤ affineDim P)
    {p₀ x : E} (hp₀ : p₀ ∈ P) (hx : x ∈ P) (hxp₀ : x ≠ p₀) :
    ∃ (H : Set E) (y : E) (t : ℝ),
      IsFacet P H ∧ p₀ ∉ H ∧ y ∈ H ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ x = (1 - t) • p₀ + t • y := by
  classical
  obtain ⟨l, c, hlc, hP_eq⟩ := isPolytope_eq_affineSpan_inter_facets hP hdim
  let f : ℝ → E := AffineMap.lineMap p₀ x
  have hf_emb : Topology.IsClosedEmbedding f := by
    have hfun : f = (· + p₀) ∘ fun t : ℝ ↦ t • (x - p₀) := by
      ext t; simp [f, AffineMap.lineMap_apply]
    exact hfun ▸ (Homeomorph.addRight p₀).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (sub_ne_zero.mpr hxp₀))
  obtain ⟨T, ⟨hTP, hT1_mem⟩, hTmax⟩ :=
    ((hf_emb.isCompact_preimage hP.isCompact).inter_right isClosed_Ici).exists_isGreatest
      ⟨1, by simpa [f] using hx, le_rfl⟩
  have hT1 : 1 ≤ T := hT1_mem; have hT_pos : 0 < T := by linarith
  let y : E := f T
  have hex_H : ∃ H ∈ hP.finite_facets.toFinset, y ∈ H ∧ p₀ ∉ H := by
    by_contra hnone; push Not at hnone
    have hev : ∀ᶠ t : ℝ in 𝓝 T, ∀ H ∈ hP.finite_facets.toFinset, l H (f t) ≤ c H := by
      rw [Filter.eventually_all_finset]; intro H hH
      obtain ⟨hl_le, hH_eq⟩ := hlc H hH
      by_cases hyH : y ∈ H
      · have hl_y : l H y = c H := (hH_eq ▸ hyH).2
        have hl_p₀ : l H p₀ = c H := (hH_eq ▸ hnone H hH hyH).2
        have hl_x : l H x = c H := by
          have h1 : l H y = (1 - T) * l H p₀ + T * l H x := by
            simp only [y, f, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
          rw [hl_y, hl_p₀] at h1; nlinarith
        exact Filter.Eventually.of_forall fun t ↦ by
          simp only [f, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul, hl_p₀, hl_x]
          linarith
      · exact (((l H).continuous.comp hf_emb.continuous).continuousAt.eventually_lt
          continuousAt_const (lt_of_le_of_ne (hl_le y hTP)
            fun heq ↦ hyH (hH_eq ▸ ⟨hTP, heq⟩))).mono fun _ ht ↦ ht.le
    obtain ⟨u, hTu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨T + 1, by linarith⟩
    let t₁ : ℝ := (T + u) / 2
    have ht₁_mem : f t₁ ∈ P := hP_eq ▸ ⟨AffineMap.lineMap_mem t₁ (subset_affineSpan ℝ P hp₀)
      (subset_affineSpan ℝ P hx), hsub ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩⟩
    have ht₁_le : t₁ ≤ T := hTmax ⟨ht₁_mem, Set.mem_Ici.mpr (by dsimp [t₁]; linarith)⟩
    dsimp [t₁] at ht₁_le; linarith
  obtain ⟨H, hHfin, hyH, hp₀not⟩ := hex_H
  have hc1 : (1 - T⁻¹) + T⁻¹ * (1 - T) = 0 := by field_simp [hT_pos.ne']; ring
  refine ⟨H, y, T⁻¹, hP.finite_facets.mem_toFinset.mp hHfin, hp₀not, hyH,
    ⟨inv_nonneg.mpr hT_pos.le, inv_le_one_of_one_le₀ hT1⟩, ?_⟩
  calc x = ((1 - T⁻¹) + T⁻¹ * (1 - T)) • p₀ + (T⁻¹ * T) • x := by
        rw [hc1, zero_smul, zero_add, inv_mul_cancel₀ hT_pos.ne', one_smul]
    _ = (1 - T⁻¹) • p₀ + T⁻¹ • ((1 - T) • p₀ + T • x) := by module
    _ = (1 - T⁻¹) • p₀ + T⁻¹ • y := by simp [y, f, AffineMap.lineMap_apply_module]

/-- **Pulling triangulation covering theorem** (Lee 1997; De Loera–Rambau–Santos 2010): every
nonempty convex polytope `P` of affine dimension `k` in a finite-dimensional real normed space is
the union of its pulling simplices `flagPullingSimplex P r F` over all graded flags `F` of `P`. -/
theorem eq_iUnion_flagPullingSimplex {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    {k : ℕ} (hk : affineDim P = k) {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) :
    P = ⋃ F : {F : Fin (k + 1) → Set E // IsGradedFlag P F}, flagPullingSimplex P r F.1 := by
  refine Subset.antisymm ?_ (iUnion_subset fun F ↦ flagPullingSimplex_subset hP r F.2)
  induction k generalizing P with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hne
    have hsub := affineDim_eq_zero_iff_subsingleton.mp hk
    obtain rfl : P = {x₀} := Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hx₀))
      (singleton_subset_iff.mpr hx₀)
    let F₀ : {F : Fin 1 → Set E // IsGradedFlag ({x₀} : Set E) F} := ⟨fun _ ↦ {x₀},
      isGradedFlag_iff.mpr ⟨fun i ↦ Fin.eq_zero i ▸ isKFace_iff.mpr
        ⟨isFace_self _, singleton_nonempty x₀, affineDim_singleton x₀⟩, fun i ↦ Fin.elim0 i, rfl⟩⟩
    intro y hy; rw [mem_singleton_iff.mp hy]
    exact mem_iUnion.mpr ⟨F₀, subset_convexHull ℝ _ ⟨0, by simp [F₀]⟩⟩
  | succ k ih =>
    intro x hx
    let p₀ : E := faceMinVertex P r P
    have hp₀P : p₀ ∈ P := faceMinVertex_mem hP r (isFace_self P) hne
    by_cases hxp₀ : x = p₀
    · subst hxp₀
      obtain ⟨F⟩ := hP.nonempty_gradedFlag hne
      let F' := gradedFlagCongr hk F
      exact mem_iUnion.mpr ⟨F', subset_convexHull ℝ _
        ⟨Fin.last (k + 1), by simp [flagPullingVertices_apply, F'.2.last_eq, p₀]⟩⟩
    · obtain ⟨H, y, t, hHfac, _, hyH, ht, hxeq⟩ :=
        exists_isFacet_exit_ray hP (by omega) hp₀P hx hxp₀
      have hHdim : affineDim H = k := by
        have h1 := hHfac.finrank_vectorSpan; rw [← affineDim_def, ← affineDim_def, hk] at h1; omega
      obtain ⟨F₀, hyF₀⟩ := mem_iUnion.mp (ih (hP.of_isFace hHfac.isFace) ⟨y, hyH⟩ hHdim
        (hr.mono (hHfac.isFace.extremePoints_eq ▸ inter_subset_left)) hyH)
      let S := (gradedFlagFacetSigmaEquiv hP hk).symm
        ⟨⟨H, hP.finite_facets.mem_toFinset.mpr hHfac⟩, F₀⟩
      have hsub_s : flagPullingSimplex H r F₀.1 ⊆ flagPullingSimplex P r S.1 :=
        convexHull_mono <| by
          rintro _ ⟨i, rfl⟩; refine ⟨i.castSucc, ?_⟩
          simp only [flagPullingVertices_apply, S, gradedFlagFacetSigmaEquiv_symm_apply,
            Fin.lastCases_castSucc]
          exact (faceMinVertex_of_isFace hP hr hHfac.isFace (F₀.2.isFace i) (F₀.2.nonempty i)).symm
      have hp₀_mem : p₀ ∈ flagPullingSimplex P r S.1 := subset_convexHull ℝ _
        ⟨Fin.last (k + 1), by simp [flagPullingVertices_apply, S,
          gradedFlagFacetSigmaEquiv_symm_apply, Fin.lastCases_last, p₀]⟩
      exact hxeq ▸ mem_iUnion.mpr ⟨S, (convex_flagPullingSimplex P r S.1) hp₀_mem
        (hsub_s hyF₀) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩

private lemma isFace_inter_affineSpan_eq {Q G : Set E} (hQ : IsPolytope Q) (hG : IsFace Q G)
    (hGne : G.Nonempty) : Q ∩ (affineSpan ℝ G : Set E) = G := by
  refine Subset.antisymm (fun x ⟨hxQ, hxA⟩ ↦ ?_)
    (fun x hxG ↦ ⟨hG.subset hxG, subset_affineSpan ℝ G hxG⟩)
  obtain ⟨g₀, hg₀int⟩ := hGne.intrinsicInterior (hG.convex hQ.convex)
  have hg₀G : g₀ ∈ G := intrinsicInterior_subset hg₀int
  have hg₀A : g₀ ∈ affineSpan ℝ G := subset_affineSpan ℝ G hg₀G
  let γ : ℝ → E := fun t ↦ g₀ + t • (g₀ - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : γ ⁻¹' {y | y ∈ affineSpan ℝ G → y ∈ G} ∈ 𝓝 (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds
      ((show γ 0 = g₀ by simp [γ]) ▸ (TauCeti.mem_intrinsicInterior_iff_eventually.mp hg₀int).2)
  obtain ⟨ε, hε_mem_Ioi, hε_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
    (Filter.mem_of_superset (nhdsWithin_le_nhds hnhds) fun _ h ↦ h)).exists
  have hε0 : 0 < ε := hε_mem_Ioi; have h1e : 0 < 1 + ε := by linarith
  have hzG : γ ε ∈ G := hε_mem <| by
    simpa [γ, vsub_eq_sub, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ G).direction.smul_mem ε (AffineSubspace.vsub_mem_direction hg₀A hxA)) hg₀A
  let s : ℝ := ε / (1 + ε)
  have hcomb : (1 - s) • γ ε + s • x = g₀ := by
    have h1s : 1 - s = (1 + ε)⁻¹ := by dsimp [s]; field_simp; ring
    have hc : (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 := by field_simp [h1e.ne']
    rw [h1s]; dsimp [γ, s]
    calc (1 + ε)⁻¹ • (g₀ + ε • (g₀ - x)) + (ε / (1 + ε)) • x
        = ((1 + ε)⁻¹ + (1 + ε)⁻¹ * ε) • g₀ + (ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε) • x := by
          rw [div_eq_mul_inv]; module
      _ = g₀ := by rw [hc, mul_comm ε]; simp
  exact hG.mem_right_of_open_combo (hG.subset hzG) hxQ
    ⟨div_pos hε0 h1e, (div_lt_one h1e).mpr (by linarith)⟩ (hcomb ▸ hg₀G)

private lemma affineIndependent_flagPullingVertices_iff {P : Set E} (hP : IsPolytope P)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ))
    {k : ℕ} {F : Fin (k + 1) → Set E} (hF : IsGradedFlag P F) :
    AffineIndependent ℝ (flagPullingVertices P r F) ↔
      (∀ i : Fin k, faceMinVertex P r (F i.succ) ∉ F i.castSucc) := by
  refine ⟨fun hind i hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hv_ext := (faceMinVertex_mem_extremePoints hP r (hF.isFace i.succ) (hF.nonempty i.succ)).1
    have heq := (faceMinVertex_eq_iff hP hr (hF.isFace i.castSucc) (hF.nonempty i.castSucc)).mpr
      ⟨⟨hv_ext, hmem⟩, fun w hw ↦ r_faceMinVertex_le hP r (hF.isFace i.succ) (hF.nonempty i.succ)
        ⟨hw.1, hF.subset_succ i hw.2⟩⟩
    have hval := congrArg Fin.val (hind.injective heq); simp at hval
  · suffices hdim : ∀ m : ℕ, (hm : m ≤ k) → affineDim (convexHull ℝ (Set.range
        fun j : Fin (m + 1) ↦ flagPullingVertices P r F ⟨j.val, by omega⟩)) = m by
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin _)]
      have hk := hdim k le_rfl
      rwa [affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at hk
    intro m; induction m with
    | zero =>
      intro hm
      rw [show (Set.range fun j : Fin 1 ↦ flagPullingVertices P r F ⟨j.val, by omega⟩) =
          {flagPullingVertices P r F ⟨0, by omega⟩} by
        ext x; exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj.symm, fun hx ↦ ⟨0, hx.symm⟩⟩,
        convexHull_singleton, affineDim_singleton]
    | succ m ih =>
      intro hm
      let vm : Fin (m + 1) → E := fun j ↦ flagPullingVertices P r F ⟨j.val, by omega⟩
      let Q : Set E := convexHull ℝ (Set.range vm)
      let o : E := flagPullingVertices P r F ⟨m + 1, by omega⟩
      have hpyr : convexHull ℝ (Set.range fun j : Fin (m + 2) ↦
          flagPullingVertices P r F ⟨j.val, by omega⟩) = pyramid Q o := by
        have hrng : (Set.range fun j : Fin (m + 2) ↦
            flagPullingVertices P r F ⟨j.val, by omega⟩) = insert o (Set.range vm) := by
          ext x; simp only [Set.mem_range, mem_insert_iff, o, vm]
          refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ hx.elim (fun h ↦ ⟨Fin.last (m + 1), h.symm⟩)
            fun ⟨j₀, h⟩ ↦ ⟨j₀.castSucc, h⟩⟩
          revert hj; exact j.lastCases (fun hj ↦ Or.inl hj.symm) (fun j₀ hj ↦ Or.inr ⟨j₀, hj⟩)
        rw [hrng, pyramid_def]; dsimp only [Q]
        exact Subset.antisymm (convexHull_mono (insert_subset_insert (subset_convexHull ℝ _)))
          (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert o _))
            (convexHull_mono (subset_insert o _))) (convex_convexHull ℝ _))
      let idx : Fin k := ⟨m, by omega⟩
      have hQ_sub : Q ⊆ F idx.castSucc := convexHull_min (by
        rintro _ ⟨j, rfl⟩; exact hF.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))
          (faceMinVertex_mem hP r (hF.isFace ⟨j.val, _⟩) (hF.nonempty ⟨j.val, _⟩)))
        ((hF.isFace idx.castSucc).convex hP.convex)
      have ho_not_aff : o ∉ affineSpan ℝ Q := fun hoA ↦ hnot idx <|
        (isFace_inter_affineSpan_eq (hP.of_isFace (hF.isFace idx.succ))
          (isFace_iff.mpr ((isFace_iff.mp (hF.isFace idx.castSucc)).mono
            (hF.isFace idx.succ).subset (hF.subset_succ idx))) (hF.nonempty idx.castSucc)) ▸
          ⟨faceMinVertex_mem hP r (hF.isFace idx.succ) (hF.nonempty idx.succ),
           affineSpan_mono ℝ hQ_sub hoA⟩
      rw [hpyr, affineDim_pyramid ⟨vm 0, subset_convexHull ℝ (Set.range vm) ⟨0, rfl⟩⟩ ho_not_aff,
        ih (by omega)]

private lemma step_pulling_barycentric {P : Set E} (hP : IsPolytope P)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) {k : ℕ}
    {F : Fin (k + 2) → Set E} (hF : IsGradedFlag P F)
    (hind : AffineIndependent ℝ (flagPullingVertices P r F))
    {x : E} (hx : x ∈ intrinsicInterior ℝ (flagPullingSimplex P r F)) :
    let H := F (Fin.last k).castSucc
    let F₀ : Fin (k + 1) → Set E := fun i ↦ F i.castSucc
    ∃ (t : ℝ) (y : E),
      IsFacet P H ∧ IsGradedFlag H F₀ ∧ AffineIndependent ℝ (flagPullingVertices H r F₀) ∧
      faceMinVertex P r P ∉ H ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - t) • y + t • faceMinVertex P r P = x ∧
      y ∈ intrinsicInterior ℝ (flagPullingSimplex H r F₀) ∧ y ∈ intrinsicInterior ℝ H := by
  intro H F₀; let last := Fin.last (k + 1); let p₀ := faceMinVertex P r P
  have hkP : affineDim P = k + 1 := hF.affineDim_self
  have hH_fac : IsFacet P H := by
    have hmem := (gradedFlagFacetSigmaEquiv hP hkP ⟨F, hF⟩).1.2
    rw [Set.Finite.mem_toFinset, gradedFlagFacetSigmaEquiv_apply_fst] at hmem
    exact hmem
  have hF₀ : IsGradedFlag H F₀ := by
    simpa [H, F₀] using (gradedFlagFacetSigmaEquiv hP hkP ⟨F, hF⟩).2.2
  have hp₀_not : p₀ ∉ H := by
    simpa [H, Fin.succ_last, hF.last_eq, p₀] using
      (affineIndependent_flagPullingVertices_iff hP hr hF).mp hind (Fin.last k)
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ := hind.mem_intrinsicInterior_convexHull_iff.mp hx
  rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw_sum] at hw_eq
  let t : ℝ := w last
  have h1t : 1 - t = ∑ i : Fin (k + 1), w i.castSucc := by
    have h := Fin.sum_univ_castSucc w; dsimp [last, t] at *; linarith
  have h1t_pos : 0 < 1 - t :=
    h1t ▸ Finset.sum_pos (fun i _ ↦ hw_pos i.castSucc) Finset.univ_nonempty
  let y : E := (1 - t)⁻¹ • ∑ i : Fin (k + 1), w i.castSucc • flagPullingVertices P r F i.castSucc
  have hx_y : (1 - t) • y + t • p₀ = x := by
    rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul,
      ← (show flagPullingVertices P r F last = p₀ by simp [last, hF.last_eq, p₀])]
    simpa [Fin.sum_univ_castSucc, last, t] using hw_eq
  have hv₀_eq : flagPullingVertices H r F₀ = fun i ↦ flagPullingVertices P r F i.castSucc :=
    funext fun i ↦ faceMinVertex_of_isFace hP hr hH_fac.isFace (hF₀.isFace i) (hF₀.nonempty i)
  have hind₀ : AffineIndependent ℝ (flagPullingVertices H r F₀) :=
    hv₀_eq ▸ hind.comp_embedding Fin.castSuccEmb
  have hy_intS : y ∈ intrinsicInterior ℝ (flagPullingSimplex H r F₀) := by
    rw [flagPullingSimplex_def, hind₀.mem_intrinsicInterior_convexHull_iff]
    have hsum1 : ∑ i : Fin (k + 1), (1 - t)⁻¹ * w i.castSucc = 1 := by
      rw [← Finset.mul_sum, ← h1t, inv_mul_cancel₀ h1t_pos.ne']
    refine ⟨fun i ↦ (1 - t)⁻¹ * w i.castSucc,
      fun i ↦ mul_pos (inv_pos.mpr h1t_pos) (hw_pos i.castSucc), hsum1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ _ hsum1, hv₀_eq]
    dsimp only [y]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
  have hsub := flagPullingSimplex_subset (hP.of_isFace hH_fac.isFace) r hF₀
  have hspan : affineSpan ℝ (flagPullingSimplex H r F₀) = affineSpan ℝ H := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨y, subset_affineSpan ℝ _ (intrinsicInterior_subset hy_intS),
        subset_affineSpan ℝ _ (hsub (intrinsicInterior_subset hy_intS))⟩
    rw [direction_affineSpan, direction_affineSpan]
    refine Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub) ?_
    rw [flagPullingSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan, hind₀.finrank_vectorSpan (Fintype.card_fin _), ← affineDim_def]
    exact hF₀.affineDim_self.symm
  exact ⟨t, y, hH_fac, hF₀, hind₀, hp₀_not, ⟨hw_pos last, by linarith⟩, hx_y, hy_intS,
    TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub hspan hy_intS⟩

/-- **Disjointness of intrinsic interiors of pulling simplices**: for a convex polytope `P` and
injective vertex ranking `r`, any two distinct graded flags `F₁ ≠ F₂` whose pulling vertex tuples
are affinely independent span pulling simplices with disjoint intrinsic interiors. -/
theorem disjoint_intrinsicInterior_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) {k : ℕ}
    {F₁ F₂ : Fin (k + 1) → Set E} (hF₁ : IsGradedFlag P F₁) (hF₂ : IsGradedFlag P F₂)
    (hind₁ : AffineIndependent ℝ (flagPullingVertices P r F₁))
    (hind₂ : AffineIndependent ℝ (flagPullingVertices P r F₂)) (hne : F₁ ≠ F₂) :
    Disjoint (intrinsicInterior ℝ (flagPullingSimplex P r F₁))
      (intrinsicInterior ℝ (flagPullingSimplex P r F₂)) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; clear hne
  induction k generalizing P x with
  | zero => funext i; rw [Fin.eq_zero i]; exact hF₁.last_eq.trans hF₂.last_eq.symm
  | succ k ih =>
    obtain ⟨t₁, y₁, hH₁, hF₁₀, hind₁₀, hp₀_not₁, ht₁, hx_y₁, hy₁_intS, hy₁_intH⟩ :=
      step_pulling_barycentric hP hr hF₁ hind₁ hx₁
    obtain ⟨t₂, y₂, hH₂, hF₂₀, hind₂₀, hp₀_not₂, ht₂, hx_y₂, hy₂_intS, hy₂_intH⟩ :=
      step_pulling_barycentric hP hr hF₂ hind₂ hx₂
    let p₀ := faceMinVertex P r P
    have hp₀P : p₀ ∈ P := faceMinVertex_mem hP r (isFace_self P) hF₁.self_nonempty
    have hno_lt {H_a H_b : Set E} {ta tb : ℝ} {ya yb : E}
        (hHa : IsFacet P H_a) (hHb : IsFacet P H_b) (hp₀a : p₀ ∉ H_a)
        (hta : ta ∈ Set.Ioo (0 : ℝ) 1) (htb : tb ∈ Set.Ioo (0 : ℝ) 1)
        (hya : ya ∈ H_a) (hyb : yb ∈ H_b)
        (heq_ab : (1 - tb) • yb + tb • p₀ = (1 - ta) • ya + ta • p₀) (hlt : ta < tb) : False := by
      have h1ta : 0 < 1 - ta := sub_pos.mpr hta.2
      have hs : (tb - ta) / (1 - ta) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) h1ta, (div_lt_one h1ta).mpr (by linarith [hta.1, htb.2])⟩
      have hcomb : (1 - (tb - ta) / (1 - ta)) • yb + ((tb - ta) / (1 - ta)) • p₀ = ya := by
        have h1 : 1 - (tb - ta) / (1 - ta) = (1 - tb) / (1 - ta) := by field_simp [h1ta.ne']; ring
        have heq : (1 - tb) • yb + (tb - ta) • p₀ = (1 - ta) • ya := by
          calc (1 - tb) • yb + (tb - ta) • p₀
              = ((1 - tb) • yb + tb • p₀) - ta • p₀ := by module
            _ = ((1 - ta) • ya + ta • p₀) - ta • p₀ := by rw [heq_ab]
            _ = (1 - ta) • ya := by abel
        rw [h1, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, heq,
          inv_smul_smul₀ h1ta.ne']
      exact hp₀a (hHa.isFace.mem_right_of_open_combo (hHb.isFace.subset hyb) hp₀P hs (hcomb ▸ hya))
    have ht_eq : t₁ = t₂ := by_contra fun hne_t ↦ (lt_or_gt_of_ne hne_t).elim
      (hno_lt hH₁ hH₂ hp₀_not₁ ht₁ ht₂ (intrinsicInterior_subset hy₁_intH)
        (intrinsicInterior_subset hy₂_intH) (hx_y₂.trans hx_y₁.symm))
      (hno_lt hH₂ hH₁ hp₀_not₂ ht₂ ht₁ (intrinsicInterior_subset hy₂_intH)
        (intrinsicInterior_subset hy₁_intH) (hx_y₁.trans hx_y₂.symm))
    have hy_eq : y₁ = y₂ := by
      have h := hx_y₁.trans hx_y₂.symm; rw [← ht_eq] at h
      simpa [inv_smul_smul₀ (sub_pos.mpr ht₁.2).ne'] using
        congrArg ((1 - t₁)⁻¹ • ·) (add_right_cancel h)
    have hH_eq : F₁ (Fin.last k).castSucc = F₂ (Fin.last k).castSucc := by_contra fun hHne ↦
      Set.disjoint_left.mp (disjoint_intrinsicInterior_of_isFace_ne hH₁.isFace hH₂.isFace hHne)
        hy₁_intH (hy_eq ▸ hy₂_intH)
    have hy₂_intS' : y₁ ∈ intrinsicInterior ℝ (flagPullingSimplex
        (F₁ (Fin.last k).castSucc) r (fun i ↦ F₂ i.castSucc)) := by
      rw [hH_eq, hy_eq]; exact hy₂_intS
    have hF₀_eq := ih (hP.of_isFace hH₁.isFace)
      (hr.mono (hH₁.isFace.extremePoints_eq ▸ inter_subset_left))
      hF₁₀ (hH_eq ▸ hF₂₀) hind₁₀ (hH_eq ▸ hind₂₀) hy₁_intS hy₂_intS'
    funext i; exact i.lastCases (hF₁.last_eq.trans hF₂.last_eq.symm) (congrFun hF₀_eq)

/-- **Disjointness of ambient interiors of pulling simplices**: in a space `E` of dimension `d`,
distinct graded flags `F₁ ≠ F₂` in `{F : Fin (d + 1) → Set E // IsGradedFlag P F}` have pulling
simplices with disjoint interiors (degenerate pulling simplices have empty interior). -/
theorem disjoint_interior_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    {d : ℕ} (hd : Module.finrank ℝ E = d) {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ))
    {F₁ F₂ : {F : Fin (d + 1) → Set E // IsGradedFlag P F}} (hne : F₁ ≠ F₂) :
    Disjoint (interior (flagPullingSimplex P r F₁.1))
      (interior (flagPullingSimplex P r F₂.1)) := by
  rcases (interior (flagPullingSimplex P r F₁.1)).eq_empty_or_nonempty with h1 | h1
  · rw [h1]; exact disjoint_bot_left
  rcases (interior (flagPullingSimplex P r F₂.1)).eq_empty_or_nonempty with h2 | h2
  · rw [h2]; exact disjoint_bot_right
  have hind_of_int {F : Fin (d + 1) → Set E}
      (hint : (interior (flagPullingSimplex P r F)).Nonempty) :
      AffineIndependent ℝ (flagPullingVertices P r F) := by
    have htop := (convex_flagPullingSimplex P r F).interior_nonempty_iff_affineSpan_eq_top.mp hint
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin _)]
    rw [flagPullingSimplex_def, affineSpan_convexHull] at htop
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top, hd]
  exact (disjoint_intrinsicInterior_flagPullingSimplex hP hr F₁.2 F₂.2
    (hind_of_int h1) (hind_of_int h2) (Subtype.coe_ne_coe.mpr hne)).mono
    interior_subset_intrinsicInterior interior_subset_intrinsicInterior

end PullingFiniteDim

/-! ### 3. Almost-everywhere disjointness and Lebesgue volume decomposition -/

section PullingVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distinct graded flags of a full-dimensional polytope yield `volume`-almost-everywhere disjoint
pulling simplices (`Convex.addHaar_frontier`). -/
theorem aeDisjoint_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    {d : ℕ} (hd : Module.finrank ℝ E = d) {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ))
    {F₁ F₂ : {F : Fin (d + 1) → Set E // IsGradedFlag P F}} (hne : F₁ ≠ F₂) :
    AEDisjoint volume (flagPullingSimplex P r F₁.1) (flagPullingSimplex P r F₂.1) :=
  (convex_flagPullingSimplex P r F₁.1).aedisjoint_of_disjoint_interior
    (convex_flagPullingSimplex P r F₂.1) (disjoint_interior_flagPullingSimplex hP hd hr hne)

/-- **Lebesgue volume decomposition along a pulling triangulation**: for any full-dimensional
convex polytope `P` in dimension `d` and injective vertex ranking `r` on `P.extremePoints ℝ`,
`volume.real P` equals the sum of `volume.real (flagPullingSimplex P r F)` over all graded flags
`F ∈ (hP.finite_gradedFlags d).toFinset`. -/
theorem volumeReal_eq_sum_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) :
    volume.real P =
      ∑ F ∈ (hP.finite_gradedFlags d).toFinset, volume.real (flagPullingSimplex P r F) := by
  classical
  let S := (hP.finite_gradedFlags d).toFinset
  have hcov : P = ⋃ F ∈ S, flagPullingSimplex P r F := by
    nth_rw 1 [eq_iUnion_flagPullingSimplex hP hfull.nonempty (hfull.affineDim_eq.trans hd) hr]
    ext x; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨F, hF, hx⟩ ↦ ⟨F, (hP.finite_gradedFlags d).mem_toFinset.mpr hF, hx⟩,
      fun ⟨F, hFS, hx⟩ ↦ ⟨F, (hP.finite_gradedFlags d).mem_toFinset.mp hFS, hx⟩⟩
  have hdisj : (S : Set (Fin (d + 1) → Set E)).Pairwise
      (fun F₁ F₂ ↦ AEDisjoint volume (flagPullingSimplex P r F₁) (flagPullingSimplex P r F₂)) :=
    fun F₁ h₁ F₂ h₂ hne ↦ aeDisjoint_flagPullingSimplex hP hd hr
      (F₁ := ⟨F₁, (hP.finite_gradedFlags d).mem_toFinset.mp h₁⟩)
      (F₂ := ⟨F₂, (hP.finite_gradedFlags d).mem_toFinset.mp h₂⟩) (Subtype.coe_ne_coe.mp hne)
  have hvol : volume P = ∑ F ∈ S, volume (flagPullingSimplex P r F) := by
    conv_lhs => rw [hcov]
    exact measure_biUnion_finset₀ hdisj
      fun F _ ↦ (convex_flagPullingSimplex P r F).nullMeasurableSet volume
  have hF_ne_top : ∀ F ∈ S, volume (flagPullingSimplex P r F) ≠ ∞ := fun F hF ↦
    ((measure_mono (flagPullingSimplex_subset hP r
      ((hP.finite_gradedFlags d).mem_toFinset.mp hF))).trans_lt hP.isCompact.measure_lt_top).ne
  rw [measureReal_def, hvol, ENNReal.toReal_sum hF_ne_top]; rfl

/-- `finsum` formulation of the pulling-triangulation volume decomposition over the subtype
`{F : Fin (d + 1) → Set E // IsGradedFlag P F}`. -/
theorem volumeReal_eq_finsum_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) :
    volume.real P = ∑ᶠ F : {F : Fin (d + 1) → Set E // IsGradedFlag P F},
      volume.real (flagPullingSimplex P r F.1) := by
  have : Finite {F : Fin (d + 1) → Set E // IsGradedFlag P F} :=
    (hP.finite_gradedFlags d).to_subtype
  cases nonempty_fintype {F : Fin (d + 1) → Set E // IsGradedFlag P F}
  rw [finsum_eq_sum_of_fintype, volumeReal_eq_sum_flagPullingSimplex hP hfull hd hr]
  refine Finset.sum_bij (fun F hF ↦ ⟨F, (hP.finite_gradedFlags d).mem_toFinset.mp hF⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun F _ ↦ ⟨F.1, (hP.finite_gradedFlags d).mem_toFinset.mpr F.2, rfl⟩) (fun _ _ ↦ rfl)

/-- `tsum` formulation of the pulling-triangulation volume decomposition over the subtype
`{F : Fin (d + 1) → Set E // IsGradedFlag P F}`. -/
theorem volumeReal_eq_tsum_flagPullingSimplex {P : Set E} (hP : IsPolytope P)
    (hfull : IsFullDimensional P) {d : ℕ} (hd : Module.finrank ℝ E = d)
    {r : E → ℕ} (hr : Set.InjOn r (P.extremePoints ℝ)) :
    volume.real P = ∑' F : {F : Fin (d + 1) → Set E // IsGradedFlag P F},
      volume.real (flagPullingSimplex P r F.1) := by
  have : Finite {F : Fin (d + 1) → Set E // IsGradedFlag P F} :=
    (hP.finite_gradedFlags d).to_subtype
  cases nonempty_fintype {F : Fin (d + 1) → Set E // IsGradedFlag P F}
  rw [tsum_fintype, ← finsum_eq_sum_of_fintype,
    volumeReal_eq_finsum_flagPullingSimplex hP hfull hd hr]

end PullingVolume

end Convex
