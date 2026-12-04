module

public import PaperLib.Geometry.Convex.PolytopeTriangulation.Boundary
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# General-Point Stellar Subdivision and Boundary Simplicial Complexes

This module develops general-point stellar subdivision of a geometric simplicial complex
(`Geometry.SimplicialComplex.stellarSubdivideAt`), iterated finite stellar insertion of prescribed
points (`Geometry.SimplicialComplex.exists_finite_subdivision_inserting_finset`), the conversion
between triangulation families and `Geometry.SimplicialComplex`
(`Convex.simplicialComplexOfTriangulation`), and boundary simplicial complexes of full-dimensional
convex polytopes (`Convex.exists_boundary_simplicialComplex_of_isPolytope`).

- **General-point stellar subdivision**: given any face `τ ∈ K.faces` with `2 ≤ τ.card` and any
  point `x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))` (arbitrary strictly positive
  barycentric coordinates on `τ`), `K.stellarSubdivideAt hτ hcard hx` produces a subdivision of `K`
  inserting `x` into `K.vertices` while preserving finiteness of faces and simplex purity.
- **Iterated finite insertion**: any finite set `S ⊆ K.space` can be absorbed into the vertex set
  of a finite pure subdivision `K'` of `K` (`exists_finite_subdivision_inserting_finset`).
- **Boundary simplicial complexes & maximal simplex extraction**: any polytope boundary
  triangulation from `PaperLib.Geometry.Convex.PolytopeTriangulation.Boundary` lifts to a pure
  finite `SimplicialComplex ℝ E` whose underlying space is `frontier Q` and whose top-dimensional
  faces cover `K.space` and intersect strictly along their intrinsic frontiers.

## Main declarations

- `Geometry.SimplicialComplex.stellarSubdivideAt`,
  `Geometry.SimplicialComplex.stellarSubdivideAt_faces_def`,
  `Geometry.SimplicialComplex.mem_stellarSubdivideAt_iff`,
  `Geometry.SimplicialComplex.notMem_vertices_of_mem_intrinsicInterior`,
  `Geometry.SimplicialComplex.finite_faces_stellarSubdivideAt`,
  `Geometry.SimplicialComplex.space_stellarSubdivideAt`,
  `Geometry.SimplicialComplex.vertices_stellarSubdivideAt`,
  `Geometry.SimplicialComplex.isSubdivision_stellarSubdivideAt`,
  `Geometry.SimplicialComplex.exists_finite_subdivision_inserting_finset`.
- `Convex.simplicialComplexOfTriangulation`,
  `Convex.exists_boundary_simplicialComplex_of_isPolytope`,
  `Convex.exists_maximal_simplices_of_pure`,
  `Convex.stellarSubdivideAt_edge_fullSimplex_two_witness`,
  `Convex.exists_not_mem_intrinsicInterior_stellar_sharpness`.
-/

@[expose] public section

open Set Finset Filter Topology

namespace Geometry.SimplicialComplex

section GeneralStellar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma extend_sub_weights_zero
    (U : Finset E) (t : Finset ↥U) (w : ↥U → ℝ) (hw1 : t.sum w = 0)
    (hw2 : ∑ e ∈ t, w e • (e : E) = 0) :
    ∃ w₀ : E → ℝ, (∑ v ∈ U, w₀ v = 0) ∧ (∑ v ∈ U, w₀ v • v = 0) ∧ (∀ i ∈ t, w i = w₀ i.1) := by
  classical
  let w₀ : E → ℝ := fun v ↦ if hv : v ∈ U then if (⟨v, hv⟩ : ↥U) ∈ t then w ⟨v, hv⟩ else 0 else 0
  have heq : ∀ i ∈ t, w₀ i.1 = w i := fun i hi ↦ by simp [w₀, i.2, hi]
  refine ⟨w₀, ?_, ?_, fun i hi ↦ (heq i hi).symm⟩
  · rw [← Finset.sum_coe_sort U, ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.2, hx]]
    exact (Finset.sum_congr rfl heq).trans hw1
  · rw [← Finset.sum_coe_sort U (fun v ↦ w₀ v • v), ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.2, hx]]
    exact (Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]).trans hw2

private lemma exists_weights_of_mem_convexHull
    {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≠ 0 → v ∈ s) ∧
      (∑ v ∈ s, w v = 1) ∧ (∑ v ∈ s, w v • v = x) := by
  classical
  rw [Finset.mem_convexHull] at hx
  obtain ⟨w₀, hw0, hwsum, rfl⟩ := hx
  refine ⟨fun v ↦ if v ∈ s then w₀ v else 0,
    fun v ↦ by dsimp only; split_ifs with hv; exacts [hw0 v hv, le_refl 0],
    fun v hv ↦ by by_contra h; simp [h] at hv,
    (Finset.sum_congr rfl fun v hv ↦ by simp [hv]).trans hwsum, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]

private lemma mem_convexHull_of_weights
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) (hwc : ∑ v ∈ s, w v • v = x) : x ∈ convexHull ℝ (s : Set E) :=
  Finset.mem_convexHull.mpr
    ⟨w, hw0, hw1, by rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp only [id_eq, hwc]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma sum_superset_of_support {M : Type*} [AddCommMonoid M] {s σ : Finset E}
    (hsσ : s ⊆ σ) {f : E → M} (hf : ∀ v, v ∉ s → f v = 0) :
    ∑ v ∈ σ, f v = ∑ v ∈ s, f v :=
  (Finset.sum_subset hsσ fun v _ hvs ↦ hf v hvs).symm

private lemma filter_pos_weights
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v, 0 ≤ w v) (hsup : ∀ v, w v ≠ 0 → v ∈ s)
    (hsum : ∑ v ∈ s, w v = 1) (hcomb : ∑ v ∈ s, w v • v = x) :
    ∃ ω ⊆ s, (∀ v ∈ ω, 0 < w v) ∧ (∀ v, v ∉ ω → w v = 0) ∧
      (∑ v ∈ ω, w v = 1) ∧ (∑ v ∈ ω, w v • v = x) := by
  classical
  let ω := s.filter fun v ↦ 0 < w v
  have hout : ∀ v, v ∉ ω → w v = 0 := fun v hv ↦ by
    by_cases hvs : v ∈ s
    · exact le_antisymm (not_lt.mp fun h ↦ hv (Finset.mem_filter.mpr ⟨hvs, h⟩)) (hw0 v)
    · by_contra hne
      exact hvs (hsup v hne)
  exact ⟨ω, Finset.filter_subset _ _, fun v hv ↦ (Finset.mem_filter.mp hv).2, hout,
    (sum_superset_of_support (Finset.filter_subset _ _) hout).symm.trans hsum,
    (sum_superset_of_support (Finset.filter_subset _ _)
      fun v hv ↦ by rw [hout v hv, zero_smul]).symm.trans hcomb⟩

private lemma eq_weights_of_affineIndep
    {σ s₁ s₂ : Finset E} {w₁ w₂ : E → ℝ} {x : E}
    (hind : AffineIndependent ℝ (Subtype.val : σ → E)) (h1 : s₁ ⊆ σ) (h2 : s₂ ⊆ σ)
    (ho1 : ∀ v, v ∉ s₁ → w₁ v = 0) (ho2 : ∀ v, v ∉ s₂ → w₂ v = 0)
    (hs1 : ∑ v ∈ s₁, w₁ v = 1) (hs2 : ∑ v ∈ s₂, w₂ v = 1)
    (hc1 : ∑ v ∈ s₁, w₁ v • v = x) (hc2 : ∑ v ∈ s₂, w₂ v • v = x) :
    ∀ v ∈ σ, w₁ v = w₂ v :=
  hind.eq_of_sum_eq_sum_subtype
    ((sum_superset_of_support h1 ho1).trans (hs1.trans (hs2.symm.trans
      (sum_superset_of_support h2 ho2).symm)))
    ((sum_superset_of_support h1 fun v hv ↦ by rw [ho1 v hv, zero_smul]).trans (hc1.trans
      (hc2.symm.trans (sum_superset_of_support h2 fun v hv ↦ by rw [ho2 v hv, zero_smul]).symm)))

private lemma exists_pos_weights_of_mem_intrinsicInterior
    {τ : Finset E} (hτ : AffineIndependent ℝ (Subtype.val : τ → E)) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    ∃ α : E → ℝ, (∀ v ∈ τ, 0 < α v) ∧ (∀ v, v ∉ τ → α v = 0) ∧
      (∑ v ∈ τ, α v = 1) ∧ (∑ v ∈ τ, α v • v = x) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := (Convex.mem_intrinsicInterior_convexHull_finset_iff hτ).mp hx
  refine ⟨fun v ↦ if hv : v ∈ τ then w ⟨v, hv⟩ else 0,
    fun v hv ↦ by simp only [hv, ↓reduceDIte]; exact hw0 ⟨v, hv⟩,
    fun v hv ↦ by simp only [hv, ↓reduceDIte], ?_, ?_⟩
  · rw [← Finset.sum_coe_sort τ fun v ↦ if hv : v ∈ τ then w ⟨v, hv⟩ else 0]
    simpa using hw1
  · rw [← Finset.sum_coe_sort τ fun v ↦ (if hv : v ∈ τ then w ⟨v, hv⟩ else 0) • v]
    simpa using hwx

/-- Any point in the intrinsic interior of a face `τ ∈ K.faces` of cardinality at least `2` is not
a vertex of `K`. -/
theorem notMem_vertices_of_mem_intrinsicInterior {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) : x ∉ K.vertices := by
  intro hv
  have hface : ({x} : Finset E) ∈ K.faces := hv
  have hx_sing : x ∈ intrinsicInterior ℝ (convexHull ℝ (({x} : Finset E) : Set E)) := by
    rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
    exact Set.mem_singleton x
  have heq : ({x} : Finset E) = τ := eq_of_mem_intrinsicInterior hface hτ hx_sing hx
  have hc : ({x} : Finset E).card = τ.card := congrArg Finset.card heq
  rw [Finset.card_singleton] at hc
  omega

private lemma replace_sums_general [DecidableEq E]
    {τ σ : Finset E} {b u : E} (hτσ : τ ⊆ σ) (huτ : u ∈ τ) (hb : b ∉ σ)
    {α : E → ℝ} (hα1 : ∑ v ∈ τ, α v = 1) (hb_eq : ∑ v ∈ τ, α v • v = b) (μ : E → ℝ) :
    let ν : E → ℝ := fun v ↦ (if v ∈ τ then μ b * α v else 0) + (if v = u then 0 else μ v)
    (∑ v ∈ σ, ν v = ∑ v ∈ insert b (σ.erase u), μ v) ∧
      (∑ v ∈ σ, ν v • v = ∑ v ∈ insert b (σ.erase u), μ v • v) := by
  intro ν
  have hber : b ∉ σ.erase u := fun h ↦ hb (Finset.mem_of_mem_erase h)
  have h1 : ∑ v ∈ σ, (if v ∈ τ then μ b * α v else 0) = μ b := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hτσ,
      ← Finset.mul_sum, hα1, mul_one]
  have h2 : ∑ v ∈ σ, (if v = u then 0 else μ v) = ∑ v ∈ σ.erase u, μ v := by
    rw [← Finset.add_sum_erase σ _ (hτσ huτ)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  have h1c : ∑ v ∈ σ, (if v ∈ τ then μ b * α v else 0) • v = μ b • b := by
    have hite : ∀ v : E, (if v ∈ τ then μ b * α v else 0) • v =
        if v ∈ τ then (μ b * α v) • v else 0 := fun v ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hτσ, ← hb_eq, Finset.smul_sum, smul_smul]
  have h2c : ∑ v ∈ σ, (if v = u then (0 : ℝ) else μ v) • v = ∑ v ∈ σ.erase u, μ v • v := by
    rw [← Finset.add_sum_erase σ _ (hτσ huτ)]
    simp only [↓reduceIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  exact ⟨by simp only [ν, Finset.sum_add_distrib, h1, h2]; exact (Finset.sum_insert hber).symm,
    by
      simp only [ν, add_smul, Finset.sum_add_distrib, h1c, h2c]
      exact (Finset.sum_insert (f := fun v ↦ μ v • v) hber).symm⟩

private lemma redist_sums_general [DecidableEq E]
    {τ ω ω_rest : Finset E} {b : E} {m : ℝ} {α lw : E → ℝ}
    (hsub : ω_rest ⊆ ω) (hb : b ∉ ω) (hα1 : ∑ v ∈ τ, α v = 1) (hb_eq : ∑ v ∈ τ, α v • v = b)
    (hpart : ∀ v ∈ ω \ ω_rest, v ∈ τ ∧ lw v = m * α v) (htau_diff : τ \ ω_rest = ω \ ω_rest) :
    let w : E → ℝ := fun v ↦
      if v = b then m else if v ∈ τ then lw v - m * α v else lw v
    (∑ v ∈ insert b ω_rest, w v = ∑ v ∈ ω, lw v) ∧
      (∑ v ∈ insert b ω_rest, w v • v = ∑ v ∈ ω, lw v • v) := by
  intro w
  have hbr : b ∉ ω_rest := fun h ↦ hb (hsub h)
  have h1 : ∀ v ∈ ω_rest, w v = lw v - if v ∈ τ then m * α v else 0 := fun v hv ↦ by
    have hne : v ≠ b := fun e ↦ hbr (e ▸ hv)
    dsimp [w]
    simp only [hne, ↓reduceIte]
    split_ifs <;> ring
  have h1c : ∀ v ∈ ω_rest, w v • v = lw v • v - (if v ∈ τ then m * α v else 0) • v :=
    fun v hv ↦ by
      have hne : v ≠ b := fun e ↦ hbr (e ▸ hv)
      dsimp [w]
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp [sub_smul]
  have hm_eq : m = ∑ v ∈ τ, m * α v := by rw [← Finset.mul_sum, hα1, mul_one]
  have hbm : m • b = ∑ v ∈ τ, (m * α v) • v := by
    rw [← hb_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hbr, show w b = m from by simp [w],
      Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hfilt : ∑ v ∈ ω_rest, (if v ∈ τ then m * α v else 0) =
        ∑ v ∈ ω_rest ∩ τ, m * α v := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    rw [hfilt]
    have hsplit := Finset.sum_sdiff (f := lw) hsub
    have hsd : ∑ v ∈ ω \ ω_rest, lw v = ∑ v ∈ τ \ ω_rest, m * α v := by
      rw [htau_diff]
      exact Finset.sum_congr rfl fun v hv ↦ (hpart v hv).2
    have htau_sp : ∑ v ∈ ω_rest ∩ τ, m * α v + ∑ v ∈ τ \ ω_rest, m * α v =
        ∑ v ∈ τ, m * α v := by
      rw [Finset.inter_comm, add_comm]
      simpa [Finset.sdiff_inter_self_left, Finset.inter_comm] using
        Finset.sum_sdiff (f := fun v ↦ m * α v)
          (Finset.inter_subset_left (s₁ := τ) (s₂ := ω_rest))
    linarith
  · rw [Finset.sum_insert hbr, show w b = m from by simp [w],
      Finset.sum_congr rfl h1c, Finset.sum_sub_distrib, hbm]
    have h2 : ∀ v ∈ ω_rest, (if v ∈ τ then m * α v else 0) • v =
        if v ∈ τ then (m * α v) • v else 0 := fun v _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    have hsplit := Finset.sum_sdiff (f := fun v ↦ lw v • v) hsub
    have hsd : ∑ v ∈ ω \ ω_rest, lw v • v = ∑ v ∈ τ \ ω_rest, (m * α v) • v := by
      rw [htau_diff]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [(hpart v hv).2]
    have htau_sp : ∑ v ∈ ω_rest ∩ τ, (m * α v) • v + ∑ v ∈ τ \ ω_rest, (m * α v) • v =
        ∑ v ∈ τ, (m * α v) • v := by
      rw [Finset.inter_comm, add_comm]
      simpa [Finset.sdiff_inter_self_left, Finset.inter_comm] using
        Finset.sum_sdiff (f := fun v ↦ (m * α v) • v)
          (Finset.inter_subset_left (s₁ := τ) (s₂ := ω_rest))
    rw [← hsplit, hsd, ← htau_sp]
    abel

private lemma redist_mem_convexHull_general [DecidableEq E]
    {τ ω ω_rest : Finset E} {b : E} {m : ℝ} {α lw : E → ℝ} {y : E}
    (hsub : ω_rest ⊆ ω) (hb : b ∉ ω) (hα1 : ∑ v ∈ τ, α v = 1) (hb_eq : ∑ v ∈ τ, α v • v = b)
    (hsum_ω : ∑ v ∈ ω, lw v = 1) (hy_ω : ∑ v ∈ ω, lw v • v = y)
    (hm0 : 0 ≤ m) (hlw0 : ∀ v, 0 ≤ lw v) (hm_le : ∀ v ∈ τ, m * α v ≤ lw v)
    (hpart : ∀ v ∈ ω \ ω_rest, v ∈ τ ∧ lw v = m * α v) (htau_diff : τ \ ω_rest = ω \ ω_rest) :
    y ∈ convexHull ℝ ((insert b ω_rest : Finset E) : Set E) := by
  let w : E → ℝ := fun v ↦
    if v = b then m else if v ∈ τ then lw v - m * α v else lw v
  have hbr : b ∉ ω_rest := fun h ↦ hb (hsub h)
  have hw0 : ∀ v ∈ insert b ω_rest, 0 ≤ w v := fun v hv ↦ by
    dsimp [w]
    rcases Finset.mem_insert.mp hv with rfl | hm
    · simp only [↓reduceIte]
      exact hm0
    · have hne : v ≠ b := fun e ↦ hbr (e ▸ hm)
      simp only [hne, ↓reduceIte]
      split_ifs with hvτ
      · linarith [hm_le v hvτ]
      · exact hlw0 v
  obtain ⟨hs, hc⟩ := redist_sums_general hsub hb hα1 hb_eq hpart htau_diff
  exact mem_convexHull_of_weights hw0 (hs.trans hsum_ω) (hc.trans hy_ω)

private lemma sub_convexHull_insert_general
    {τ σ s : Finset E} {x u : E} (hτσ : τ ⊆ σ)
    (hx : x ∈ convexHull ℝ (τ : Set E))
    (hs : (s : Set E) ⊆ insert x ((σ : Set E) \ {u})) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  refine convexHull_min (fun v hv ↦ ?_) (convex_convexHull ℝ _)
  rcases hs (Finset.mem_coe.mp hv) with rfl | hm
  · exact convexHull_mono (Finset.coe_subset.mpr hτσ) hx
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hm.1)

private lemma stellar_branch_general
    {K : SimplicialComplex ℝ E} {τ ω s : Finset E} {x y : E} {α lw : E → ℝ}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card)
    (hα_pos : ∀ v ∈ τ, 0 < α v) (hα1 : ∑ v ∈ τ, α v = 1) (hx_eq : ∑ v ∈ τ, α v • v = x)
    (hx_int : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)))
    (hω_pos : ∀ v ∈ ω, 0 < lw v) (hlw0 : ∀ v, 0 ≤ lw v) (hlw_out : ∀ v, v ∉ ω → lw v = 0)
    (hsum_ω : ∑ v ∈ ω, lw v = 1) (hy_ω_eq : ∑ v ∈ ω, lw v • v = y)
    (hω_sub_conv : ∀ {σ : Finset E}, σ ∈ K.faces → y ∈ convexHull ℝ (σ : Set E) → ω ⊆ σ)
    (hcase : (∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
      (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u})))
    (hys : y ∈ convexHull ℝ (s : Set E)) :
    (¬ τ ⊆ ω ∧ ω ⊆ s) ∨
      (τ ⊆ ω ∧ ∃ u ∈ τ, (∀ w ∈ τ, lw u / α u ≤ lw w / α w) ∧ (∀ v ∈ ω, v ∉ τ → v ∈ s) ∧
        (∀ v ∈ ω, v ∈ τ → lw u / α u < lw v / α v → v ∈ s) ∧ x ∈ s) := by
  classical
  obtain ⟨μ, hμ0, hμ_sup, hμ_sum, hμ_comb⟩ := exists_weights_of_mem_convexHull hys
  have hμ_out : ∀ v, v ∉ s → μ v = 0 := fun v hv ↦ by by_contra h; exact hv (hμ_sup v h)
  have hμ_mem : ∀ v, 0 < μ v → v ∈ s := fun v hv ↦ hμ_sup v (ne_of_gt hv)
  rcases hcase with ⟨σ, hσ, hnot, hsσ⟩ | ⟨σ, hσ, hτσ, u, huτ, hsσ⟩
  · have hωσ := hω_sub_conv hσ (convexHull_mono (Finset.coe_subset.mpr hsσ) hys)
    have hμ_eq := eq_weights_of_affineIndep (K.indep hσ) hsσ hωσ hμ_out hlw_out
      hμ_sum hsum_ω hμ_comb hy_ω_eq
    have hωs : ω ⊆ s := fun v hv ↦ hμ_mem v (by rw [hμ_eq v (hωσ hv)]; exact hω_pos v hv)
    exact Or.inl ⟨fun hτω ↦ hnot (hτω.trans (hωs.trans hsσ)), hωs⟩
  · have hxσ : x ∉ σ := fun hxmem ↦ notMem_vertices_of_mem_intrinsicInterior hτ hcard hx_int
      (K.down_closed hσ (Finset.singleton_subset_iff.mpr hxmem) (Finset.singleton_nonempty x))
    have hs_sub : s ⊆ insert x (σ.erase u) := fun v hv ↦ by
      rcases hsσ hv with rfl | ⟨hvσ, hvu⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hvσ⟩)
    have hωσ :=
      hω_sub_conv hσ (sub_convexHull_insert_general hτσ (intrinsicInterior_subset hx_int) hsσ hys)
    obtain ⟨hνs, hνc⟩ := replace_sums_general hτσ huτ hxσ hα1 hx_eq μ
    have hν_eq := AffineIndependent.eq_of_sum_eq_sum_subtype (K.indep hσ)
      ((hνs.trans ((sum_superset_of_support hs_sub hμ_out).trans hμ_sum)).trans
        (hsum_ω.symm.trans (sum_superset_of_support hωσ hlw_out).symm))
      ((hνc.trans ((sum_superset_of_support hs_sub fun v hv ↦ by
        rw [hμ_out v hv, zero_smul]).trans hμ_comb)).trans
        (hy_ω_eq.symm.trans (sum_superset_of_support hωσ fun v hv ↦ by
          rw [hlw_out v hv, zero_smul]).symm))
    have hlu : lw u = μ x * α u := by
      have h := hν_eq u (hτσ huτ)
      simpa [huτ] using h.symm
    have hratio_u : lw u / α u = μ x := by
      rw [hlu, mul_div_cancel_right₀ _ (hα_pos u huτ).ne']
    have hle_tau : ∀ w ∈ τ, lw u / α u ≤ lw w / α w := fun w hw ↦ by
      have h := hν_eq w (hτσ hw)
      simp only [hw, ↓reduceIte] at h
      rw [hratio_u, ← h]
      by_cases hwu : w = u
      · subst hwu
        simp [mul_div_cancel_right₀ _ (hα_pos w hw).ne']
      · simp only [hwu, ↓reduceIte]
        have hpos : 0 < α w := hα_pos w hw
        rw [add_div, mul_div_cancel_right₀ _ hpos.ne', le_add_iff_nonneg_right]
        exact div_nonneg (hμ0 w) hpos.le
    by_cases hτω : τ ⊆ ω
    · refine Or.inr ⟨hτω, u, huτ, hle_tau, fun v hv hvτ ↦ ?_, fun v hv hvτ hlt ↦ ?_, ?_⟩
      · have h := hν_eq v (hωσ hv)
        simp only [hvτ, ↓reduceIte, zero_add, show v ≠ u from fun e ↦ hvτ (e ▸ huτ)] at h
        exact hμ_mem v (h.symm ▸ hω_pos v hv)
      · have h := hν_eq v (hωσ hv)
        have hvu : v ≠ u := fun e ↦ by rw [e] at hlt; exact lt_irrefl _ hlt
        simp only [hvτ, ↓reduceIte, hvu] at h
        have hpos : 0 < α v := hα_pos v hvτ
        have hμv_pos : 0 < μ v := by
          have hdiv : lw v / α v = μ x + μ v / α v := by
            rw [← h, add_div, mul_div_cancel_right₀ _ hpos.ne']
          rw [hratio_u, hdiv] at hlt
          have hquot : 0 < μ v / α v := by linarith
          simpa [div_mul_cancel₀ _ hpos.ne'] using mul_pos hquot hpos
        exact hμ_mem v hμv_pos
      · have hμx_pos : 0 < μ x := by
          rw [← hratio_u]
          exact div_pos (hω_pos u (hτω huτ)) (hα_pos u huτ)
        exact hμ_mem x hμx_pos
    · obtain ⟨w, hwτ, hwω⟩ := Finset.not_subset.mp hτω
      have hlu0 : lw u = 0 := by
        have hle_w := hle_tau w hwτ
        rw [hlw_out w hwω, zero_div] at hle_w
        have hnonpos : lw u ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hle_w (hα_pos u huτ).le
          simpa [div_mul_cancel₀ _ (hα_pos u huτ).ne'] using this
        exact le_antisymm hnonpos (hlw0 u)
      refine Or.inl ⟨hτω, fun v hv ↦ ?_⟩
      have h := hν_eq v (hωσ hv)
      by_cases hvτ : v ∈ τ
      · have hvu : v ≠ u := fun e ↦ by
          have hp := hω_pos v hv
          rw [e, hlu0] at hp
          exact lt_irrefl 0 hp
        simp only [hvτ, ↓reduceIte, hvu] at h
        have hμx0 : μ x = 0 := by
          have hmul : μ x * α u = 0 := hlu.symm.trans hlu0
          exact (mul_eq_zero.mp hmul).resolve_right (hα_pos u huτ).ne'
        rw [hμx0, zero_mul, zero_add] at h
        exact hμ_mem v (h.symm ▸ hω_pos v hv)
      · simp only [hvτ, ↓reduceIte, zero_add, show v ≠ u from fun e ↦ hvτ (e ▸ huτ)] at h
        exact hμ_mem v (h.symm ▸ hω_pos v hv)

/-- **General-point stellar subdivision** of a geometric simplicial complex `K` at a face
`τ ∈ K.faces` of cardinality at least `2` and any intrinsic interior point
`x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))`. -/
def stellarSubdivideAt (K : SimplicialComplex ℝ E) {τ : Finset E} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧
    ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
     (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u})))}
  indep := by
    classical
    rintro s ⟨-, ⟨σ, hσ, -, hs⟩ | ⟨σ, hσ, hτσ, u, huτ, hs⟩⟩
    · exact (K.indep hσ).mono fun v hv ↦ hs (Finset.mem_coe.mp hv)
    · obtain ⟨α, hα_pos, -, hα1, hx_eq⟩ :=
        exists_pos_weights_of_mem_intrinsicInterior (K.indep hτ) hx
      have hxσ : x ∉ σ := fun hxmem ↦ notMem_vertices_of_mem_intrinsicInterior hτ hcard hx
        (K.down_closed hσ (Finset.singleton_subset_iff.mpr hxmem) (Finset.singleton_nonempty x))
      have hind_all :
          AffineIndependent ℝ (Subtype.val : (insert x (σ.erase u) : Finset E) → E) := by
        rw [affineIndependent_iff]
        intro t w hw_sum hw_comb i hi
        obtain ⟨w₀, hw0_sum, hw0_comb, hw0_eq⟩ := extend_sub_weights_zero _ t w hw_sum hw_comb
        obtain ⟨hsum_eq, hcomb_eq⟩ :=
          replace_sums_general hτσ huτ hxσ hα1 hx_eq w₀
        have hall := AffineIndependent.eq_zero_of_sum_eq_zero_subtype (K.indep hσ)
          (hsum_eq.trans hw0_sum) (hcomb_eq.trans hw0_comb)
        have hwx : w₀ x = 0 := by
          have hu := hall u (hτσ huτ)
          simp only [huτ, ↓reduceIte, add_zero, mul_eq_zero] at hu
          exact hu.resolve_right (hα_pos u huτ).ne'
        rw [hw0_eq i hi]
        rcases Finset.mem_insert.mp i.2 with hix | him
        · rw [hix, hwx]
        · simpa [hwx, (Finset.mem_erase.mp him).1] using hall i.1 (Finset.mem_of_mem_erase him)
      exact hind_all.mono fun v hv ↦ by
        rcases hs (Finset.mem_coe.mp hv) with rfl | ⟨hvσ, hvu⟩
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hvσ⟩))
  isRelLowerSet_faces := fun {s} ⟨hsne, hcase⟩ ↦ ⟨hsne, fun _ hts htne ↦ ⟨htne, hcase.elim
    (fun ⟨σ, hσ, hnot, hs⟩ ↦ Or.inl ⟨σ, hσ, hnot, hts.trans hs⟩)
    (fun ⟨σ, hσ, hsub, u, hu, hs⟩ ↦
      Or.inr ⟨σ, hσ, hsub, u, hu, (Finset.coe_subset.mpr hts).trans hs⟩)⟩⟩
  inter_subset_convexHull := by
    classical
    rintro s₁ s₂ ⟨_, hcase1⟩ ⟨_, hcase2⟩ y ⟨hy1, hy2⟩
    obtain ⟨α, hα_pos, -, hα1, hx_eq⟩ :=
      exists_pos_weights_of_mem_intrinsicInterior (K.indep hτ) hx
    have hsub_K : ∀ {s : Finset E},
        ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
         (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u}))) →
        ∃ σ ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
      rintro s (⟨σ, hσ, -, hs⟩ | ⟨σ, hσ, hτσ, u, -, hs⟩)
      · exact ⟨σ, hσ, convexHull_mono (Finset.coe_subset.mpr hs)⟩
      · exact ⟨σ, hσ, sub_convexHull_insert_general hτσ (intrinsicInterior_subset hx) hs⟩
    obtain ⟨σ₁, hσ₁, hsub1⟩ := hsub_K hcase1
    obtain ⟨σ₂, hσ₂, hsub2⟩ := hsub_K hcase2
    have hy_inter := K.inter_subset_convexHull hσ₁ hσ₂ ⟨hsub1 hy1, hsub2 hy2⟩
    rw [← Finset.coe_inter] at hy_inter
    obtain ⟨lw, hlw0, hlw_sup, hlw_sum, hlw_comb⟩ := exists_weights_of_mem_convexHull hy_inter
    obtain ⟨ω, hω_sub, hω_pos, hlw_out, hsum_ω, hy_ω_eq⟩ :=
      filter_pos_weights hlw0 hlw_sup hlw_sum hlw_comb
    have hω_ne : ω.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hsum_ω
    have hω_conv : y ∈ convexHull ℝ (ω : Set E) :=
      mem_convexHull_of_weights (fun v _ ↦ hlw0 v) hsum_ω hy_ω_eq
    have hω_face : ω ∈ K.faces := K.down_closed hσ₁ (hω_sub.trans Finset.inter_subset_left) hω_ne
    have hω_sub_conv : ∀ {σ : Finset E}, σ ∈ K.faces → y ∈ convexHull ℝ (σ : Set E) → ω ⊆ σ :=
      fun {σ} hσ hys v hv ↦ by
        have hinter := K.inter_subset_convexHull hσ hω_face ⟨hys, hω_conv⟩
        rw [← Finset.coe_inter] at hinter
        obtain ⟨γ, -, hγ_sup, hγ_sum, hγ_comb⟩ := exists_weights_of_mem_convexHull hinter
        have hγ_out : ∀ z, z ∉ σ ∩ ω → γ z = 0 := fun z hz ↦ by by_contra h; exact hz (hγ_sup z h)
        have hγ_eq := eq_weights_of_affineIndep (K.indep hω_face) Finset.inter_subset_right
          Finset.Subset.rfl hγ_out hlw_out hγ_sum hsum_ω hγ_comb hy_ω_eq
        exact (Finset.mem_inter.mp (hγ_sup v (ne_of_gt (by rw [hγ_eq v hv]; exact hω_pos v hv)))).1
    let hbr := fun {s : Finset E}
        (hc : (∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
          (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u})))
        (hys : y ∈ convexHull ℝ (s : Set E)) ↦
      stellar_branch_general hτ hcard hα_pos hα1 hx_eq hx hω_pos hlw0 hlw_out hsum_ω hy_ω_eq
        hω_sub_conv hc hys
    rw [← Finset.coe_inter]
    rcases hbr hcase1 hy1 with ⟨hnot, hs1⟩ | ⟨hτω, u₁, hu₁, hle₁, hout₁, hin₁, hx₁⟩
    · rcases hbr hcase2 hy2 with ⟨-, hs2⟩ | ⟨hτω, -⟩
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_inter hs1 hs2)) hω_conv
      · exact absurd hτω hnot
    · rcases hbr hcase2 hy2 with ⟨hnot, -⟩ | ⟨-, u₂, hu₂, hle₂, hout₂, hin₂, hx₂⟩
      · exact absurd hτω hnot
      · have hm_eq : lw u₁ / α u₁ = lw u₂ / α u₂ := le_antisymm (hle₁ u₂ hu₂) (hle₂ u₁ hu₁)
        let m := lw u₁ / α u₁
        let ωr := ω.filter fun v ↦ v ∉ τ ∨ m < lw v / α v
        have hsub : insert x ωr ⊆ s₁ ∩ s₂ := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hm
          · exact Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
          · obtain ⟨hvω, hc⟩ := Finset.mem_filter.mp hm
            by_cases hvτ : v ∈ τ
            · have hlt : m < lw v / α v := hc.resolve_left fun h ↦ h hvτ
              exact Finset.mem_inter.mpr ⟨hin₁ v hvω hvτ hlt, hin₂ v hvω hvτ (hm_eq ▸ hlt)⟩
            · exact Finset.mem_inter.mpr ⟨hout₁ v hvω hvτ, hout₂ v hvω hvτ⟩
        have hpart : ∀ v ∈ ω \ ωr, v ∈ τ ∧ lw v = m * α v := fun v hv ↦ by
          obtain ⟨hvω, hvnot⟩ := Finset.mem_sdiff.mp hv
          simp only [ωr, Finset.mem_filter, not_and, not_or, not_not, not_lt] at hvnot
          have hvτ : v ∈ τ := (hvnot hvω).1
          have hle_v : lw v / α v ≤ m := (hvnot hvω).2
          have hge_v : m ≤ lw v / α v := hle₁ v hvτ
          have heq_div : lw v / α v = m := le_antisymm hle_v hge_v
          exact ⟨hvτ, by rw [← heq_div, div_mul_cancel₀ _ (hα_pos v hvτ).ne']⟩
        have htd : τ \ ωr = ω \ ωr := by
          ext v
          simp only [Finset.mem_sdiff, ωr, Finset.mem_filter]
          refine ⟨fun ⟨hvτ, h⟩ ↦ ⟨hτω hvτ, fun h' ↦ h ⟨hτω hvτ, h'.2⟩⟩,
            fun ⟨hvω, h⟩ ↦ ⟨by by_contra hnt; exact h ⟨hvω, Or.inl hnt⟩, fun h' ↦ h ⟨hvω, h'.2⟩⟩⟩
        have hxω : x ∉ ω := fun hxm ↦
          notMem_vertices_of_mem_intrinsicInterior hτ hcard hx
            (K.down_closed hω_face (Finset.singleton_subset_iff.mpr hxm)
              (Finset.singleton_nonempty x))
        have hm0 : 0 ≤ m := div_nonneg (hlw0 u₁) (hα_pos u₁ hu₁).le
        have hm_le : ∀ v ∈ τ, m * α v ≤ lw v := fun v hvτ ↦ by
          have h := hle₁ v hvτ
          calc m * α v ≤ (lw v / α v) * α v := mul_le_mul_of_nonneg_right h (hα_pos v hvτ).le
            _ = lw v := div_mul_cancel₀ _ (hα_pos v hvτ).ne'
        exact convexHull_mono (Finset.coe_subset.mpr hsub) (redist_mem_convexHull_general
          (Finset.filter_subset _ _) hxω hα1 hx_eq hsum_ω hy_ω_eq hm0 hlw0 hm_le hpart htd)

/-- Definitional unfolding of the faces of `Geometry.SimplicialComplex.stellarSubdivideAt`. -/
theorem stellarSubdivideAt_faces_def (K : SimplicialComplex ℝ E) {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    (K.stellarSubdivideAt hτ hcard hx).faces =
      {s : Finset E | s.Nonempty ∧
        ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
         (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u})))} := rfl

/-- Membership characterization for `Geometry.SimplicialComplex.stellarSubdivideAt`. -/
@[simp, grind =]
theorem mem_stellarSubdivideAt_iff {K : SimplicialComplex ℝ E} {τ : Finset E}
    {hτ : τ ∈ K.faces} {hcard : 2 ≤ τ.card} {x : E}
    {hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))} {s : Finset E} :
    s ∈ (K.stellarSubdivideAt hτ hcard hx).faces ↔
      s.Nonempty ∧ ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
        (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, (s : Set E) ⊆ insert x ((σ : Set E) \ {u}))) :=
  Iff.rfl

/-- `[DecidableEq E]` membership characterization for `stellarSubdivideAt`. -/
theorem mem_stellarSubdivideAt_iff_of_decidable [DecidableEq E]
    {K : SimplicialComplex ℝ E} {τ : Finset E} {hτ : τ ∈ K.faces}
    {hcard : 2 ≤ τ.card} {x : E} {hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))}
    {s : Finset E} :
    s ∈ (K.stellarSubdivideAt hτ hcard hx).faces ↔
      s.Nonempty ∧ ((∃ σ ∈ K.faces, ¬ τ ⊆ σ ∧ s ⊆ σ) ∨
        (∃ σ ∈ K.faces, τ ⊆ σ ∧ ∃ u ∈ τ, s ⊆ insert x (σ.erase u))) := by
  rw [mem_stellarSubdivideAt_iff]
  constructor
  · rintro ⟨hsne, ⟨σ, hσ, hnot, hs⟩ | ⟨σ, hσ, hτσ, u, huτ, hs⟩⟩
    · exact ⟨hsne, Or.inl ⟨σ, hσ, hnot, hs⟩⟩
    · refine ⟨hsne, Or.inr ⟨σ, hσ, hτσ, u, huτ, fun v hv ↦ ?_⟩⟩
      rcases hs (Finset.mem_coe.mpr hv) with rfl | ⟨hvσ, hvu⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hvσ⟩)
  · rintro ⟨hsne, ⟨σ, hσ, hnot, hs⟩ | ⟨σ, hσ, hτσ, u, huτ, hs⟩⟩
    · exact ⟨hsne, Or.inl ⟨σ, hσ, hnot, hs⟩⟩
    · refine ⟨hsne, Or.inr ⟨σ, hσ, hτσ, u, huτ, fun v hv ↦ ?_⟩⟩
      rcases Finset.mem_insert.mp (hs (Finset.mem_coe.mp hv)) with rfl | hmem
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _
          ⟨(Finset.mem_erase.mp hmem).2, (Finset.mem_erase.mp hmem).1⟩

/-- If `K` has finitely many faces, `K.stellarSubdivideAt hτ hcard hx` has finitely many faces. -/
theorem finite_faces_stellarSubdivideAt {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) (hfin : K.faces.Finite) :
    (K.stellarSubdivideAt hτ hcard hx).faces.Finite := by
  classical
  have hVfin : (insert x K.vertices).Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact (hfin.biUnion fun σ _ ↦ σ.finite_toSet).insert x
  refine hVfin.toFinset.powerset.finite_toSet.subset fun s hs ↦
    Finset.mem_powerset.mpr fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_insert_iff]
  obtain ⟨-, ⟨σ, hσ, -, hsσ⟩ | ⟨σ, hσ, -, u, -, hsσ⟩⟩ := mem_stellarSubdivideAt_iff.mp hs
  · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr (hsσ hv))
      (Finset.singleton_nonempty v))
  · rcases hsσ (Finset.mem_coe.mpr hv) with rfl | ⟨hvσ, -⟩
    · exact Or.inl rfl
    · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr hvσ)
        (Finset.singleton_nonempty v))

/-- General-point stellar subdivision preserves the underlying space `K.space`. -/
theorem space_stellarSubdivideAt {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    (K.stellarSubdivideAt hτ hcard hx).space = K.space := by
  classical
  obtain ⟨α, hα_pos, -, hα1, hx_eq⟩ :=
    exists_pos_weights_of_mem_intrinsicInterior (K.indep hτ) hx
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨-, ⟨σ, hσ, -, hsσ⟩ | ⟨σ, hσ, hτσ, u, -, hsσ⟩⟩ := mem_stellarSubdivideAt_iff.mp hs
    · exact (convexHull_mono (Finset.coe_subset.mpr hsσ)).trans (K.convexHull_subset_space hσ)
    · exact (sub_convexHull_insert_general hτσ (intrinsicInterior_subset hx) hsσ).trans
        (K.convexHull_subset_space hσ)
  · rw [SimplicialComplex.mem_space_iff] at hy ⊢
    obtain ⟨σ, hσ, hyσ⟩ := hy
    by_cases hτσ : τ ⊆ σ
    · obtain ⟨lw, hlw0, -, hlw_sum, hlw_comb⟩ := exists_weights_of_mem_convexHull hyσ
      obtain ⟨u, huτ, humin⟩ := τ.exists_min_image (fun v ↦ lw v / α v) hτne
      let m := lw u / α u
      have hx_not : x ∉ σ := fun hxmem ↦ notMem_vertices_of_mem_intrinsicInterior hτ hcard hx
        (K.down_closed hσ (Finset.singleton_subset_iff.mpr hxmem) (Finset.singleton_nonempty x))
      have hpart : ∀ v ∈ σ \ σ.erase u, v ∈ τ ∧ lw v = m * α v := fun v hv ↦ by
        obtain ⟨hvσ, hvn⟩ := Finset.mem_sdiff.mp hv
        have hvu : v = u := by
          by_contra hne
          exact hvn (Finset.mem_erase.mpr ⟨hne, hvσ⟩)
        subst hvu
        exact ⟨huτ, (div_mul_cancel₀ _ (hα_pos v huτ).ne').symm⟩
      have htd : τ \ σ.erase u = σ \ σ.erase u := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨hvτ, hvn⟩ ↦ ⟨hτσ hvτ, fun h ↦ hvn h⟩, fun ⟨hvσ, hvn⟩ ↦
          ⟨by by_contra hvu; exact hvn ⟨fun h ↦ hvu (h ▸ huτ), hvσ⟩, hvn⟩⟩
      have hm0 : 0 ≤ m := div_nonneg (hlw0 u) (hα_pos u huτ).le
      have hm_le : ∀ v ∈ τ, m * α v ≤ lw v := fun v hvτ ↦ by
        calc m * α v ≤ (lw v / α v) * α v :=
              mul_le_mul_of_nonneg_right (humin v hvτ) (hα_pos v hvτ).le
          _ = lw v := div_mul_cancel₀ _ (hα_pos v hvτ).ne'
      have hsub_set : ((insert x (σ.erase u) : Finset E) : Set E) ⊆
          insert x ((σ : Set E) \ {u}) := by
        intro v hv
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hmem
        · exact Set.mem_insert _ _
        · obtain ⟨hvu, hvσ⟩ := Finset.mem_erase.mp hmem
          exact Set.mem_insert_of_mem _ ⟨hvσ, hvu⟩
      exact ⟨insert x (σ.erase u), mem_stellarSubdivideAt_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ, hσ, hτσ, u, huτ, hsub_set⟩⟩,
        redist_mem_convexHull_general (Finset.erase_subset _ _) hx_not hα1 hx_eq hlw_sum
          hlw_comb hm0 hlw0 hm_le hpart htd⟩
    · exact ⟨σ, mem_stellarSubdivideAt_iff.mpr
        ⟨K.nonempty_of_mem_faces hσ, Or.inl ⟨σ, hσ, hτσ, Finset.Subset.rfl⟩⟩, hyσ⟩

/-- The vertex set of `K.stellarSubdivideAt hτ hcard hx` is `insert x K.vertices`. -/
theorem vertices_stellarSubdivideAt {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    (K.stellarSubdivideAt hτ hcard hx).vertices = insert x K.vertices := by
  ext v
  simp only [SimplicialComplex.mem_vertices, mem_stellarSubdivideAt_iff,
    Set.mem_insert_iff, Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨σ, hσ, -, hv⟩ | ⟨σ, hσ, -, u, -, hv⟩)
    · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    · rcases hv (Finset.mem_coe.mpr (Finset.mem_singleton_self v)) with rfl | ⟨hvσ, -⟩
      · exact Or.inl rfl
      · exact Or.inr (K.down_closed hσ (Finset.singleton_subset_iff.mpr hvσ)
          (Finset.singleton_nonempty v))
  · rintro (rfl | hv)
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
      exact Or.inr ⟨τ, hτ, Finset.Subset.rfl, u, hu, fun z hz ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hz
        subst hz
        exact Set.mem_insert _ _⟩
    · refine Or.inl ⟨{v}, hv, fun hsub ↦ ?_, Finset.mem_singleton_self v⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega

/-- `K.stellarSubdivideAt hτ hcard hx` is a subdivision of `K`. -/
theorem isSubdivision_stellarSubdivideAt {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    (K.stellarSubdivideAt hτ hcard hx).IsSubdivision K := by
  refine ⟨space_stellarSubdivideAt hτ hcard hx, fun s hs ↦ ?_⟩
  obtain ⟨-, ⟨σ, hσ, -, hsσ⟩ | ⟨σ, hσ, hτσ, u, -, hsσ⟩⟩ := mem_stellarSubdivideAt_iff.mp hs
  · exact ⟨σ, hσ, convexHull_mono (Finset.coe_subset.mpr hsσ)⟩
  · exact ⟨σ, hσ, sub_convexHull_insert_general hτσ (intrinsicInterior_subset hx) hsσ⟩

/-- Purity (every face extends to a `k`-element face and every face has size `≤ k`) is preserved
under `stellarSubdivideAt`. -/
theorem pure_card_stellarSubdivideAt {K : SimplicialComplex ℝ E} {k : ℕ}
    (hcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = k)
    {τ : Finset E} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E))) :
    (∀ s ∈ (K.stellarSubdivideAt hτ hcard hx).faces,
      ∃ σ ∈ (K.stellarSubdivideAt hτ hcard hx).faces, s ⊆ σ ∧ σ.card = k) ∧
    (∀ s ∈ (K.stellarSubdivideAt hτ hcard hx).faces, s.card ≤ k) := by
  classical
  have hx_not : ∀ {σ : Finset E}, σ ∈ K.faces → x ∉ σ := fun hσ hmem ↦
    notMem_vertices_of_mem_intrinsicInterior hτ hcard hx
      (K.down_closed hσ (Finset.singleton_subset_iff.mpr hmem) (Finset.singleton_nonempty x))
  have hcof' : ∀ s ∈ (K.stellarSubdivideAt hτ hcard hx).faces,
      ∃ σ ∈ (K.stellarSubdivideAt hτ hcard hx).faces, s ⊆ σ ∧ σ.card = k := by
    intro s hs
    obtain ⟨-, ⟨σ, hσ, hnot, hsσ⟩ | ⟨σ, hσ, hτσ, u, huτ, hsσ⟩⟩ :=
      mem_stellarSubdivideAt_iff.mp hs
    · obtain ⟨σ', hσ', hσσ', hσ'card⟩ := hcof σ hσ
      by_cases hτσ' : τ ⊆ σ'
      · obtain ⟨u, huτ, huσ⟩ := Finset.not_subset.mp hnot
        let σ'' : Finset E := insert x (σ'.erase u)
        have hsub_set : (σ'' : Set E) ⊆ insert x ((σ' : Set E) \ {u}) := by
          intro v hv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hmem
          · exact Set.mem_insert _ _
          · obtain ⟨hvu, hvσ'⟩ := Finset.mem_erase.mp hmem
            exact Set.mem_insert_of_mem _ ⟨hvσ', hvu⟩
        refine ⟨σ'', mem_stellarSubdivideAt_iff.mpr
          ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ', hσ', hτσ', u, huτ, hsub_set⟩⟩,
          fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun hvu ↦ huσ (hvu ▸ hsσ hv), hσσ' (hsσ hv)⟩), ?_⟩
        rw [Finset.card_insert_of_notMem fun h ↦ hx_not hσ' (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem (hτσ' huτ)]
        have hpos : 0 < σ'.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ')
        omega
      · exact ⟨σ', mem_stellarSubdivideAt_iff.mpr
          ⟨K.nonempty_of_mem_faces hσ', Or.inl ⟨σ', hσ', hτσ', Finset.Subset.rfl⟩⟩,
          hsσ.trans hσσ', hσ'card⟩
    · obtain ⟨σ', hσ', hσσ', hσ'card⟩ := hcof σ hσ
      let σ'' : Finset E := insert x (σ'.erase u)
      have hτσ' : τ ⊆ σ' := hτσ.trans hσσ'
      have hsub_set : (σ'' : Set E) ⊆ insert x ((σ' : Set E) \ {u}) := by
        intro v hv
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hmem
        · exact Set.mem_insert _ _
        · obtain ⟨hvu, hvσ'⟩ := Finset.mem_erase.mp hmem
          exact Set.mem_insert_of_mem _ ⟨hvσ', hvu⟩
      refine ⟨σ'', mem_stellarSubdivideAt_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ', hσ', hτσ', u, huτ, hsub_set⟩⟩, fun v hv ↦ ?_, ?_⟩
      · rcases hsσ (Finset.mem_coe.mp hv) with rfl | ⟨hvσ, hvu⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hσσ' hvσ⟩)
      · rw [Finset.card_insert_of_notMem fun h ↦ hx_not hσ' (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem (hτσ' huτ)]
        have hpos : 0 < σ'.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ')
        omega
  exact ⟨hcof', fun s hs ↦ let ⟨σ, _, hsσ, hσk⟩ := hcof' s hs; hσk ▸ Finset.card_le_card hsσ⟩

/-- **Iterated stellar insertion**: given any finite pure `SimplicialComplex ℝ E` (every face
contained in a `k`-element face) and any finite set `S : Finset E` contained in `K.space`, there
exists a finite subdivision `K'` of `K` with `K'.vertices = K.vertices ∪ (S : Set E)` and the same
simplex cardinality `k`. -/
theorem exists_finite_subdivision_inserting_finset {K : SimplicialComplex ℝ E} {k : ℕ}
    (hKfin : K.faces.Finite) (hcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = k)
    (S : Finset E) (hSK : (S : Set E) ⊆ K.space) :
    ∃ K' : SimplicialComplex ℝ E,
      K'.faces.Finite ∧ K'.IsSubdivision K ∧ K'.vertices = K.vertices ∪ (S : Set E) ∧
      (∀ s ∈ K'.faces, ∃ σ ∈ K'.faces, s ⊆ σ ∧ σ.card = k) ∧
      (∀ s ∈ K'.faces, s.card ≤ k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨K, hKfin, IsSubdivision.refl K, by simp, hcof, fun s hs ↦ ?_⟩
    obtain ⟨σ, _, hsσ, hσk⟩ := hcof s hs
    exact hσk ▸ Finset.card_le_card hsσ
  | @insert p S hpS ih =>
    have hSK_sub : (S : Set E) ⊆ K.space := fun z hz ↦
      hSK (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
    obtain ⟨K₁, hK₁fin, hK₁sub, hK₁vert, hK₁cof, _⟩ := ih hSK_sub
    have hpK₁ : p ∈ K₁.space :=
      hK₁sub.space_eq ▸ hSK (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    by_cases hpv : p ∈ K₁.vertices
    · refine ⟨K₁, hK₁fin, hK₁sub, ?_, hK₁cof, fun s hs ↦ ?_⟩
      · rw [hK₁vert] at hpv
        rw [hK₁vert, Finset.coe_insert]
        ext z
        simp only [Set.mem_union, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim Or.inl (fun hz ↦ Or.inr (Or.inr hz)),
          fun h ↦ h.elim Or.inl (fun hz ↦ hz.elim (fun hzp ↦ hzp ▸ hpv) Or.inr)⟩
      · obtain ⟨σ, _, hsσ, hσk⟩ := hK₁cof s hs
        exact hσk ▸ Finset.card_le_card hsσ
    · obtain ⟨τ, ⟨hτ, hpτ⟩, -⟩ := existsUnique_mem_intrinsicInterior hpK₁
      have hcard : 2 ≤ τ.card := by
        by_contra hlt
        have hpos : 0 < τ.card := Finset.card_pos.mpr (K₁.nonempty_of_mem_faces hτ)
        have hcard1 : τ.card = 1 := by omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hpq : p = q := by
          have := intrinsicInterior_subset hpτ
          simpa using this
        exact hpv (hpq ▸ hτ)
      let K₂ := K₁.stellarSubdivideAt hτ hcard hpτ
      refine ⟨K₂, finite_faces_stellarSubdivideAt hτ hcard hpτ hK₁fin,
        (isSubdivision_stellarSubdivideAt hτ hcard hpτ).trans hK₁sub, ?_,
        (pure_card_stellarSubdivideAt hK₁cof hτ hcard hpτ).1,
        (pure_card_stellarSubdivideAt hK₁cof hτ hcard hpτ).2⟩
      rw [vertices_stellarSubdivideAt hτ hcard hpτ, hK₁vert, Finset.coe_insert]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_union]
      tauto

end GeneralStellar

end Geometry.SimplicialComplex

namespace Convex

section BoundaryComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a geometric `Geometry.SimplicialComplex ℝ E` from a finite triangulation family
`ℬ : Finset (Finset E)` of nonempty affinely independent cells intersecting along convex hulls of
shared vertices. -/
def simplicialComplexOfTriangulation (ℬ : Finset (Finset E))
    (hℬ : ∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hinter : ∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧ ∃ V ∈ ℬ, s ⊆ V}
  indep := fun ⟨_, V, hV, hsV⟩ ↦ (hℬ V hV).2.mono fun _ hv ↦ hsV (Finset.mem_coe.mp hv)
  isRelLowerSet_faces := fun {_} ⟨hsne, V, hV, hsV⟩ ↦
    ⟨hsne, fun _ hts htne ↦ ⟨htne, V, hV, hts.trans hsV⟩⟩
  inter_subset_convexHull := by
    classical
    rintro s₁ s₂ ⟨_, V₁, hV₁, hs₁V₁⟩ ⟨_, V₂, hV₂, hs₂V₂⟩ x ⟨hx₁, hx₂⟩
    have hxV : x ∈ convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) :=
      ⟨convexHull_mono (Finset.coe_subset.mpr hs₁V₁) hx₁,
        convexHull_mono (Finset.coe_subset.mpr hs₂V₂) hx₂⟩
    rw [hinter V₁ hV₁ V₂ hV₂, ← Finset.coe_inter] at hxV
    have hx_left : x ∈ convexHull ℝ ((s₁ ∩ (V₁ ∩ V₂) : Finset E) : Set E) := by
      have h1 := convexHull_inter_of_subset_affineIndependent (hℬ V₁ hV₁).2 hs₁V₁
        (Finset.inter_subset_left (s₂ := V₂))
      rw [← Finset.coe_inter] at h1
      exact h1 ▸ ⟨hx₁, hxV⟩
    have hx_right : x ∈ convexHull ℝ (((s₁ ∩ (V₁ ∩ V₂)) ∩ s₂ : Finset E) : Set E) := by
      have hsub1 : s₁ ∩ (V₁ ∩ V₂) ⊆ V₂ :=
        Finset.inter_subset_right.trans Finset.inter_subset_right
      have h2 := convexHull_inter_of_subset_affineIndependent (hℬ V₂ hV₂).2 hsub1 hs₂V₂
      rw [← Finset.coe_inter] at h2
      exact h2 ▸ ⟨hx_left, hx₂⟩
    have hsub_inter : (s₁ ∩ (V₁ ∩ V₂)) ∩ s₂ ⊆ s₁ ∩ s₂ := by
      intro z hz
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mp (Finset.mem_inter.mp hz).1 |>.1, (Finset.mem_inter.mp hz).2⟩
    exact convexHull_mono (by simpa [Finset.coe_inter] using Finset.coe_subset.mpr hsub_inter)
      hx_right

/-- Face membership characterization for `Convex.simplicialComplexOfTriangulation`. -/
@[simp, grind =]
theorem mem_simplicialComplexOfTriangulation_faces_iff {ℬ : Finset (Finset E)}
    {hℬ : ∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E)}
    {hinter : ∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))}
    {s : Finset E} :
    s ∈ (simplicialComplexOfTriangulation ℬ hℬ hinter).faces ↔
      s.Nonempty ∧ ∃ V ∈ ℬ, s ⊆ V := Iff.rfl

/-- The underlying space of `simplicialComplexOfTriangulation ℬ` equals the union of the convex
hulls of cells in `ℬ`. -/
theorem space_simplicialComplexOfTriangulation {ℬ : Finset (Finset E)}
    (hℬ : ∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hinter : ∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) :
    (simplicialComplexOfTriangulation ℬ hℬ hinter).space =
      ⋃ V ∈ ℬ, convexHull ℝ (V : Set E) := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff,
    mem_simplicialComplexOfTriangulation_faces_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, V, hV, hsV⟩, hxs⟩
    exact ⟨V, hV, convexHull_mono (Finset.coe_subset.mpr hsV) hxs⟩
  · rintro ⟨V, hV, hxV⟩
    exact ⟨V, ⟨(hℬ V hV).1, V, hV, Finset.Subset.rfl⟩, hxV⟩

/-- The vertex set of `simplicialComplexOfTriangulation ℬ` equals the union of the vertex sets in
`ℬ`. -/
theorem vertices_simplicialComplexOfTriangulation {ℬ : Finset (Finset E)}
    (hℬ : ∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hinter : ∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) :
    (simplicialComplexOfTriangulation ℬ hℬ hinter).vertices = ⋃ V ∈ ℬ, (V : Set E) := by
  ext v
  simp [Geometry.SimplicialComplex.mem_vertices, mem_simplicialComplexOfTriangulation_faces_iff]

/-- Every finite triangulation family induces a simplicial complex with finitely many faces. -/
theorem finite_faces_simplicialComplexOfTriangulation {ℬ : Finset (Finset E)}
    (hℬ : ∀ V ∈ ℬ, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E))
    (hinter : ∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) :
    (simplicialComplexOfTriangulation ℬ hℬ hinter).faces.Finite := by
  classical
  let V : Finset E := ℬ.biUnion id
  refine V.powerset.finite_toSet.subset fun s hs ↦ Finset.mem_powerset.mpr fun v hv ↦ ?_
  obtain ⟨-, U, hU, hsU⟩ := (mem_simplicialComplexOfTriangulation_faces_iff.mp hs)
  exact Finset.mem_biUnion.mpr ⟨U, hU, hsU hv⟩

/-- **Boundary simplicial complex of a full-dimensional convex polytope**: every polytope `Q` with
`(interior Q).Nonempty` in a finite-dimensional real normed space of dimension `d ≥ 1` admits a
finite pure simplicial complex `K` triangulating `frontier Q` with `K.vertices = Q.extremePoints ℝ`
and top-dimensional cells of cardinality `d`. -/
theorem exists_boundary_simplicialComplex_of_isPolytope [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : IsPolytope Q)
    (hQint : (interior Q).Nonempty) :
    ∃ K : Geometry.SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = frontier Q ∧ K.vertices = Q.extremePoints ℝ ∧
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = Module.finrank ℝ E) ∧
      (∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ E) := by
  obtain ⟨ℬ, hℬprop, hℬcov, hℬinter, -, hℬext⟩ :=
    exists_boundary_simplicialTriangulation_of_isPolytope hdim hQ hQint
  let K := simplicialComplexOfTriangulation ℬ
    (fun V hV ↦ ⟨(hℬprop V hV).1, (hℬprop V hV).2.1⟩) hℬinter
  refine ⟨K, finite_faces_simplicialComplexOfTriangulation _ _, ?_, ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [space_simplicialComplexOfTriangulation, hℬcov]
  · rw [vertices_simplicialComplexOfTriangulation]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun V hV ↦ (hℬprop V hV).2.2.1) hℬext
  · obtain ⟨-, V, hV, hsV⟩ := mem_simplicialComplexOfTriangulation_faces_iff.mp hs
    exact ⟨V, mem_simplicialComplexOfTriangulation_faces_iff.mpr
      ⟨(hℬprop V hV).1, V, hV, Finset.Subset.rfl⟩, hsV, (hℬprop V hV).2.2.2⟩
  · obtain ⟨-, V, hV, hsV⟩ := mem_simplicialComplexOfTriangulation_faces_iff.mp hs
    exact (Finset.card_le_card hsV).trans (hℬprop V hV).2.2.2.le

/-- **Maximal-simplex facet extraction**: for any finite pure `SimplicialComplex ℝ E` whose faces
all extend to `k`-element faces, the family `ℱ` of convex hulls of `k`-element faces is a finite
family of `(k - 1)`-simplices covering `K.space` whose distinct members intersect solely inside
their intrinsic frontiers. -/
theorem exists_maximal_simplices_of_pure {K : Geometry.SimplicialComplex ℝ E} {k : ℕ}
    (hfin : K.faces.Finite)
    (hcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = k) :
    ∃ ℱ : Finset (Set E),
      (∀ F ∈ ℱ, ∃ V ∈ K.faces, V.card = k ∧ (V : Set E) ⊆ K.vertices ∧
        F = convexHull ℝ (V : Set E)) ∧
      (⋃ F ∈ ℱ, F) = K.space ∧
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
        F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∩ intrinsicFrontier ℝ F₂) := by
  classical
  let topFaces : Finset (Finset E) := hfin.toFinset.filter (fun V ↦ V.card = k)
  let ℱ : Finset (Set E) := topFaces.image (fun V : Finset E ↦ convexHull ℝ (V : Set E))
  have hℱ_mem {F : Set E} : F ∈ ℱ ↔ ∃ V ∈ K.faces, V.card = k ∧ convexHull ℝ (V : Set E) = F := by
    simp only [ℱ, Finset.mem_image, topFaces, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨V, hV, hVF⟩ ↦ ⟨V, hV.1, hV.2, hVF⟩, fun ⟨V, hV, hVk, hVF⟩ ↦ ⟨V, ⟨hV, hVk⟩, hVF⟩⟩
  refine ⟨ℱ, fun F hF ↦ ?_, ?_, fun F₁ hF₁ F₂ hF₂ hne x hx ↦ ?_⟩
  · obtain ⟨V, hV, hVk, rfl⟩ := hℱ_mem.mp hF
    refine ⟨V, hV, hVk, fun v hv ↦ K.down_closed hV (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v), rfl⟩
  · ext x
    simp only [Set.mem_iUnion, exists_prop, hℱ_mem, Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨F, ⟨V, hV, -, rfl⟩, hxV⟩
      exact ⟨V, hV, hxV⟩
    · rintro ⟨s, hs, hxs⟩
      obtain ⟨V, hV, hsV, hVk⟩ := hcof s hs
      exact ⟨convexHull ℝ (V : Set E), ⟨V, hV, hVk, rfl⟩,
        convexHull_mono (Finset.coe_subset.mpr hsV) hxs⟩
  · obtain ⟨V₁, hV₁, hV₁k, rfl⟩ := hℱ_mem.mp hF₁
    obtain ⟨V₂, hV₂, hV₂k, rfl⟩ := hℱ_mem.mp hF₂
    have hVne : V₁ ≠ V₂ := fun h ↦ hne (by subst h; rfl)
    have hinter := K.inter_subset_convexHull hV₁ hV₂ hx
    have hnot₁ : x ∉ intrinsicInterior ℝ (convexHull ℝ (V₁ : Set E)) := fun hxint ↦ by
      have hset : (V₁ : Set E) ∩ (V₂ : Set E) = Subtype.val '' {v : V₁ | (v : E) ∈ V₂} := by
        ext z
        simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_image]
        exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz1⟩, hz2, rfl⟩, fun ⟨⟨_, hv1⟩, hv2, h⟩ ↦ h ▸ ⟨hv1, hv2⟩⟩
      have huniv := (K.indep hV₁).eq_univ_of_mem_intrinsicInterior_convexHull
        (by simpa [Subtype.range_coe] using hxint) (hset ▸ hinter)
      have hsub : V₁ ⊆ V₂ := fun z hz ↦ by
        have : (⟨z, hz⟩ : V₁) ∈ {v : V₁ | (v : E) ∈ V₂} := huniv ▸ Set.mem_univ _
        exact this
      exact hVne (Finset.eq_of_subset_of_card_le hsub (by rw [hV₁k, hV₂k]))
    have hnot₂ : x ∉ intrinsicInterior ℝ (convexHull ℝ (V₂ : Set E)) := fun hxint ↦ by
      have hset : (V₁ : Set E) ∩ (V₂ : Set E) = Subtype.val '' {v : V₂ | (v : E) ∈ V₁} := by
        ext z
        simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_image]
        exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz2⟩, hz1, rfl⟩, fun ⟨⟨_, hv2⟩, hv1, h⟩ ↦ h ▸ ⟨hv1, hv2⟩⟩
      have huniv := (K.indep hV₂).eq_univ_of_mem_intrinsicInterior_convexHull
        (by simpa [Subtype.range_coe] using hxint) (hset ▸ hinter)
      have hsub : V₂ ⊆ V₁ := fun z hz ↦ by
        have : (⟨z, hz⟩ : V₂) ∈ {v : V₂ | (v : E) ∈ V₁} := huniv ▸ Set.mem_univ _
        exact this
      exact hVne (Finset.eq_of_subset_of_card_le hsub (by rw [hV₁k, hV₂k])).symm
    have hcl₁ : IsClosed (convexHull ℝ (V₁ : Set E)) := V₁.finite_toSet.isClosed_convexHull ℝ
    have hcl₂ : IsClosed (convexHull ℝ (V₂ : Set E)) := V₂.finite_toSet.isClosed_convexHull ℝ
    exact ⟨(hcl₁.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ ⟨hx.1, hnot₁⟩,
      (hcl₂.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ ⟨hx.2, hnot₂⟩⟩

end BoundaryComplex

section Witnesses

/-- Positive witness on `TauCeti.fullSimplex 2`: subdividing a boundary triangulation along edge
`{0, e₀}` at `(1/3, 0)` yields a finite subdivision with `(1/3, 0)` in the vertex set and the
same boundary space `frontier (TauCeti.fullSimplex 2)`. -/
theorem stellarSubdivideAt_edge_fullSimplex_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀
    ∃ K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)),
      K'.faces.Finite ∧
      K'.space = frontier (TauCeti.fullSimplex 2) ∧
      x ∈ K'.vertices ∧
      (∀ s ∈ K'.faces, ∃ σ ∈ K'.faces, s ⊆ σ ∧ σ.card = 2) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀
  obtain ⟨ℬ, -, hℬprop, hℬcov, hinter⟩ := exists_boundary_triangulation_fullSimplex_two
  let K := simplicialComplexOfTriangulation ℬ
    (fun V hV ↦ ⟨(hℬprop V hV).1, (hℬprop V hV).2.1⟩) hinter
  have hKfin : K.faces.Finite := finite_faces_simplicialComplexOfTriangulation _ _
  have hKcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = 2 := fun s hs ↦ by
    obtain ⟨-, V, hV, hsV⟩ := mem_simplicialComplexOfTriangulation_faces_iff.mp hs
    exact ⟨V, mem_simplicialComplexOfTriangulation_faces_iff.mpr
      ⟨(hℬprop V hV).1, V, hV, Finset.Subset.rfl⟩, hsV, (hℬprop V hV).2.2.2⟩
  have hx_mem : x ∈ frontier (TauCeti.fullSimplex 2) := by
    rw [(TauCeti.isClosed_fullSimplex 2).frontier_eq]
    have hx0 : x 0 = 1 / 3 := by
      simp [x, e₀]
    have hx1 : x 1 = 0 := by
      simp [x, e₀]
    refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun hxint ↦ ?_⟩
    · fin_cases i
      · exact hx0.symm ▸ by norm_num
      · exact hx1.symm ▸ le_rfl
    · rw [Fin.sum_univ_two, hx0, hx1]; norm_num
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      let t : ℝ := r / 2
      have ht_pos : 0 < t := half_pos hr
      let y : EuclideanSpace ℝ (Fin 2) := x - t • e₁
      have he1_norm : ‖e₁‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = -(t • e₁) := by
          ext i
          simp [y, sub_eq_neg_add]
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, he1_norm, mul_one]
        exact half_lt_self hr
      have hy_mem := TauCeti.mem_fullSimplex_iff.mp (interior_subset (hball hy_ball))
      have hy1_nonneg : 0 ≤ y 1 := hy_mem.1 1
      have hy1_eq : y 1 = -t := by
        simp [y, e₁, hx1]
      linarith
  have hxK : x ∈ K.space := by
    rwa [space_simplicialComplexOfTriangulation, hℬcov]
  obtain ⟨K', hK'fin, hK'sub, hK'vert, hK'cof, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_subdivision_inserting_finset hKfin hKcof {x}
      (by simpa using hxK)
  refine ⟨K', hK'fin, ?_, ?_, hK'cof⟩
  · rw [hK'sub.space_eq, space_simplicialComplexOfTriangulation, hℬcov]
  · rw [hK'vert]
    exact Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_singleton_self x))

/-- Sharpness witness for `notMem_vertices_of_mem_intrinsicInterior`: on the edge `{0, e₀}` in
`EuclideanSpace ℝ (Fin 2)`, an endpoint `e₀` lies in `convexHull ℝ {0, e₀}` yet IS already a
vertex and fails `e₀ ∈ intrinsicInterior ℝ (convexHull ℝ {0, e₀})`. -/
theorem exists_not_mem_intrinsicInterior_stellar_sharpness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let τ : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
    2 ≤ τ.card ∧ e₀ ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      e₀ ∉ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let τ : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at this
  have hcard : 2 ≤ τ.card := by simp [τ, Finset.card_pair h0e₀]
  have hind : AffineIndependent ℝ (Subtype.val : τ → EuclideanSpace ℝ (Fin 2)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    let i0 : τ := ⟨0, by simp [τ]⟩
    let i1 : τ := ⟨e₀, by simp [τ]⟩
    have huniv : (Finset.univ : Finset τ) = {i0, i1} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        i0, i1, true_iff]
      simpa [τ] using hz
    have h01' : i0 ≠ i1 := fun h ↦ h0e₀ (congrArg Subtype.val h)
    rw [Finset.univ.weightedVSub_eq_linear_combination hw, huniv, Finset.sum_pair h01'] at hsum
    rw [huniv, Finset.sum_pair h01'] at hw
    have hw1 : w i1 = 0 := by
      have h0c := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
      simpa [i0, i1, e₀] using h0c
    have hw0 : w i0 = 0 := by linarith
    have hi : i ∈ ({i0, i1} : Finset τ) := huniv ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;> rw [h] <;> assumption
  refine ⟨hcard, subset_convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))) (by simp [τ, e₀]),
    fun hint ↦ ?_⟩
  obtain ⟨w, hw0, hw1, hwx⟩ := (mem_intrinsicInterior_convexHull_finset_iff hind).mp hint
  let i0 : τ := ⟨0, by simp [τ]⟩
  let i1 : τ := ⟨e₀, by simp [τ]⟩
  have huniv : (Finset.univ : Finset τ) = {i0, i1} := by
    ext ⟨z, hz⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      i0, i1, true_iff]
    simpa [τ] using hz
  have h01' : i0 ≠ i1 := fun h ↦ h0e₀ (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair h01'] at hw1 hwx
  have h0c : w i1 = 1 := by
    simpa [i0, i1, e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hwx
  linarith [hw0 i0]

end Witnesses

end Convex
