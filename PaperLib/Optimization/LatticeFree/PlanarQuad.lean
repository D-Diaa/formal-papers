module

public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Basic
public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Continuous
public import PaperLib.Optimization.LatticeFree.Polyhedron

/-!
# Planar Triangle and Quadrilateral Geometry for Continuous Relaxations

Reusable two-dimensional convex polygon geometry, alternating edge ratios, and the
Cornuéjols–Margot planar triangle facet theorem for continuous cut relaxations on `Fin 2 → ℝ`,
formulated directly in terms of interior disjointness `Disjoint (interior K) S`:

1. **Planar quadrilaterals and cyclic edge order**: `IsPlanarQuad`, `IsOrderedPlanarQuad`,
   facet–vertex incidence counting on `Fin 2 → ℝ`, and the equivalence bridges
   `IsOrderedPlanarQuad.isPlanarQuad`, `IsOrderedPlanarQuad.exists_ordered_halfspaceRep`, and
   `IsPlanarQuad.exists_isOrderedPlanarQuad`.
2. **Alternating quadrilateral edge ratios**: `HasAlternatingQuadRatio`, its open-segment
   barycentric characterization (`hasAlternatingQuadRatio_iff_of_openSegment_weights`), and
   norm-independence across arbitrary linear equivalences
   (`hasAlternatingQuadRatio_iff_linearEquiv_norm`).
3. **Vertex gauges and planar triangle facets**: `gauge_planar_triangle_vertex_eq_one`,
   `gauge_planar_quad_vertex_eq_one`, and the triangle facet theorem
   `isCutFacet_continuousFeasibleSet_planar_triangle`.
4. **Nontrivial separation witnesses**: positive and negative witnesses on `Fin 2 → ℝ` for
   `IsPlanarQuad`, `IsOrderedPlanarQuad`, and `HasAlternatingQuadRatio`.

The lattice-free planar quadrilateral parallelogram classification and Cornuéjols–Margot
quadrilateral facet characterization live in
`PaperLib.Optimization.LatticeFree.PlanarQuadFacet`.

## Main declarations

- `Optimization.LatticeFree.IsPlanarQuad`, `Optimization.LatticeFree.IsOrderedPlanarQuad`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.eq_convexHull`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.injective`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.extremePoints_eq`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.isFacet_edge`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.isPlanarQuad`,
  `Optimization.LatticeFree.IsOrderedPlanarQuad.exists_ordered_halfspaceRep`,
  `Optimization.LatticeFree.IsPlanarQuad.exists_isOrderedPlanarQuad`
- `Optimization.LatticeFree.HasAlternatingQuadRatio`,
  `Optimization.LatticeFree.norm_sub_div_norm_sub_eq_of_openSegment_weight`,
  `Optimization.LatticeFree.hasAlternatingQuadRatio_iff_of_openSegment_weights`,
  `Optimization.LatticeFree.hasAlternatingQuadRatio_iff_linearEquiv_norm`
- `Optimization.LatticeFree.gauge_planar_triangle_vertex_eq_one`,
  `Optimization.LatticeFree.gauge_planar_quad_vertex_eq_one`,
  `Optimization.LatticeFree.isCutFacet_continuousFeasibleSet_planar_triangle`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Matrix Topology

namespace Optimization.LatticeFree

/-! ### 1. Planar quadrilaterals and cyclic facet–vertex duality -/

section PlanarQuadGeometry

/-- A **planar quadrilateral** in `Fin 2 → ℝ`: a bounded polyhedron admitting an irredundant
four-halfspace representation `K = halfspaceInter a c`. -/
def IsPlanarQuad (K : Set (Fin 2 → ℝ)) : Prop :=
  Bornology.IsBounded K ∧
    ∃ (a : Fin 4 → Fin 2 → ℝ) (c : Fin 4 → ℝ),
      IsIrredundantHalfspaceRep a c ∧ K = halfspaceInter a c

lemma isPlanarQuad_def (K : Set (Fin 2 → ℝ)) :
    IsPlanarQuad K = (Bornology.IsBounded K ∧
      ∃ (a : Fin 4 → Fin 2 → ℝ) (c : Fin 4 → ℝ),
        IsIrredundantHalfspaceRep a c ∧ K = halfspaceInter a c) := rfl

@[simp, grind =]
lemma isPlanarQuad_iff {K : Set (Fin 2 → ℝ)} :
    IsPlanarQuad K ↔
      Bornology.IsBounded K ∧
        ∃ (a : Fin 4 → Fin 2 → ℝ) (c : Fin 4 → ℝ),
          IsIrredundantHalfspaceRep a c ∧ K = halfspaceInter a c := Iff.rfl

theorem IsPlanarQuad.isBounded {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) :
    Bornology.IsBounded K := hK.1

theorem IsPlanarQuad.convex {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) : Convex ℝ K := by
  obtain ⟨_, a, c, _, rfl⟩ := hK; exact convex_halfspaceInter a c

theorem IsPlanarQuad.isClosed {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) : IsClosed K := by
  obtain ⟨_, a, c, _, rfl⟩ := hK; exact isClosed_halfspaceInter a c

theorem IsPlanarQuad.isCompact {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded

theorem IsPlanarQuad.interior_nonempty {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) :
    (interior K).Nonempty := by
  obtain ⟨_, a, c, hirr, rfl⟩ := hK; exact hirr.interior_nonempty

/-- A **cyclically ordered planar quadrilateral**: `K = convexHull ℝ (Set.range r)` with four
distinct extreme vertices `r 0, r 1, r 2, r 3` whose cyclic edges `segment ℝ (r i) (r (i + 1))`
are facets of `K`. -/
def IsOrderedPlanarQuad (K : Set (Fin 2 → ℝ)) (r : Fin 4 → Fin 2 → ℝ) : Prop :=
  K = convexHull ℝ (Set.range r) ∧
    Function.Injective r ∧
    K.extremePoints ℝ = Set.range r ∧
    ∀ i : Fin 4, Convex.IsFacet K (segment ℝ (r i) (r (i + 1)))

lemma isOrderedPlanarQuad_def (K : Set (Fin 2 → ℝ)) (r : Fin 4 → Fin 2 → ℝ) :
    IsOrderedPlanarQuad K r =
      (K = convexHull ℝ (Set.range r) ∧
        Function.Injective r ∧
        K.extremePoints ℝ = Set.range r ∧
        ∀ i : Fin 4, Convex.IsFacet K (segment ℝ (r i) (r (i + 1)))) := rfl

@[simp, grind =]
lemma isOrderedPlanarQuad_iff {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ} :
    IsOrderedPlanarQuad K r ↔
      K = convexHull ℝ (Set.range r) ∧
        Function.Injective r ∧
        K.extremePoints ℝ = Set.range r ∧
        ∀ i : Fin 4, Convex.IsFacet K (segment ℝ (r i) (r (i + 1))) := Iff.rfl

theorem IsOrderedPlanarQuad.eq_convexHull {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : K = convexHull ℝ (Set.range r) :=
  h.1

theorem IsOrderedPlanarQuad.injective {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : Function.Injective r :=
  h.2.1

theorem IsOrderedPlanarQuad.extremePoints_eq {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : K.extremePoints ℝ = Set.range r :=
  h.2.2.1

theorem IsOrderedPlanarQuad.isFacet_edge {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) (i : Fin 4) :
    Convex.IsFacet K (segment ℝ (r i) (r (i + 1))) :=
  h.2.2.2 i

theorem IsOrderedPlanarQuad.convex {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : Convex ℝ K :=
  h.eq_convexHull ▸ convex_convexHull ℝ (Set.range r)

theorem IsOrderedPlanarQuad.isCompact {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : IsCompact K :=
  h.eq_convexHull ▸ (Set.finite_range r).isCompact_convexHull ℝ

theorem IsOrderedPlanarQuad.isBounded {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : Bornology.IsBounded K :=
  h.isCompact.isBounded

theorem IsOrderedPlanarQuad.mem_vertex {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) (i : Fin 4) : r i ∈ K :=
  h.eq_convexHull ▸ subset_convexHull ℝ (Set.range r) ⟨i, rfl⟩

/-- No three vectors in `Fin 2 → ℝ` admit three dual functionals each vanishing on its own vector
and strictly negative on the other two. -/
private lemma not_exists_three_strict_neg_dotProduct {u a : Fin 3 → Fin 2 → ℝ}
    (hzero : ∀ k : Fin 3, a k ⬝ᵥ u k = 0)
    (hneg : ∀ k j : Fin 3, j ≠ k → a k ⬝ᵥ u j < 0) : False := by
  have hlin : LinearIndependent ℝ ![u 0, u 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hd : ∀ k : Fin 2, a k.castSucc ⬝ᵥ (c 0 • u 0 + c 1 • u 1) = 0 := fun k ↦ by
      have : c 0 • u 0 + c 1 • u 1 = 0 := by simpa [Fin.sum_univ_two] using hc
      rw [this, dotProduct_zero]
    have h0 := hd 0; have h1 := hd 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hzero 0, hzero 1, mul_zero, zero_add, add_zero] at h0 h1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h0).resolve_right (hneg 0 1 (by decide)).ne
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right (hneg 1 0 (by decide)).ne
    intro i; fin_cases i <;> assumption
  let B := Module.Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank (by simp)).ge
  let c : Fin 2 → ℝ := B.repr (u 2)
  have hc : c 0 • u 0 + c 1 • u 1 = u 2 := by simpa [B, c, Fin.sum_univ_two] using B.sum_repr (u 2)
  have h0 : a 0 ⬝ᵥ u 2 = c 1 * (a 0 ⬝ᵥ u 1) := by
    rw [← hc, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hzero 0, mul_zero, zero_add]
  have h1 : a 1 ⬝ᵥ u 2 = c 0 * (a 1 ⬝ᵥ u 0) := by
    rw [← hc, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hzero 1, mul_zero, add_zero]
  have h2 : a 2 ⬝ᵥ u 2 = c 0 * (a 2 ⬝ᵥ u 0) + c 1 * (a 2 ⬝ᵥ u 1) := by
    rw [← hc, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hc1_pos : 0 < c 1 := by nlinarith [hneg 0 2 (by decide), hneg 0 1 (by decide)]
  have hc0_pos : 0 < c 0 := by nlinarith [hneg 1 2 (by decide), hneg 1 0 (by decide)]
  nlinarith [hzero 2, hneg 2 0 (by decide), hneg 2 1 (by decide)]

/-- Every facet of a bounded irredundant half-space polyhedron in `Fin 2 → ℝ` is a nondegenerate
closed segment `[u, v]` whose extreme points are `{u, v}`. -/
private lemma exists_pair_extremePoints_segment_of_halfspaceFacet_fin2 {m : ℕ}
    {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hbdd : Bornology.IsBounded (halfspaceInter a c)) (i : Fin m) :
    ∃ u v : Fin 2 → ℝ, u ≠ v ∧
      (halfspaceFacet a c i).extremePoints ℝ = {u, v} ∧
      halfspaceFacet a c i = segment ℝ u v := by
  set K := halfspaceInter a c
  set F := halfspaceFacet a c i
  have hKcp : Convex.IsCompactPolyhedron K :=
    ⟨hirr.nonempty, Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a c) hbdd,
      isConvexPolyhedron_halfspaceInter a c⟩
  obtain ⟨hFface, _, _, hFdim_add⟩ := Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i)
  have hFhull : F = convexHull ℝ (F.extremePoints ℝ) :=
    ((Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hKcp).2.of_isFace
      hFface).convexHull_extremePoints
  have hKdim : Convex.affineDim K = 2 := by
    obtain ⟨x, hx⟩ := hirr.interior_nonempty
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hcb : Metric.closedBall x (ρ / 2) ⊆ K :=
      (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
    refine le_antisymm (by simpa [Convex.affineDim_def] using Submodule.finrank_le (vectorSpan ℝ K))
      ?_
    have hball_dim := Convex.affineDim_closedBall_eq_finrank x (half_pos hρ)
    rw [Module.finrank_pi, Fintype.card_fin] at hball_dim
    exact le_trans (le_of_eq hball_dim.symm) (Convex.affineDim_mono hcb)
  have hFdim : Convex.affineDim F = 1 := by
    change Convex.affineDim F + 1 = Convex.affineDim K at hFdim_add; omega
  have hext_not_sub : ¬ (F.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have hFsub : F.Subsingleton := by
      rw [hFhull]
      rcases hsub.eq_empty_or_singleton with hemp | ⟨x, hx⟩
      · rw [hemp, convexHull_empty]; exact Set.subsingleton_empty
      · rw [hx, convexHull_singleton]; exact Set.subsingleton_singleton
    have := (Convex.affineDim_eq_zero_iff_subsingleton (P := F)).mpr hFsub; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hext_not_sub
  have hext_eq : F.extremePoints ℝ = {u, v} := by
    refine Subset.antisymm (fun w hw ↦ ?_) (by rintro _ (rfl | rfl) <;> assumption)
    have hspan_vu : Submodule.span ℝ ({v - u} : Set (Fin 2 → ℝ)) = vectorSpan ℝ F :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (vsub_mem_vectorSpan ℝ (extremePoints_subset hv) (extremePoints_subset hu))))
        (by rw [finrank_span_singleton (sub_ne_zero.mpr huv.symm), ← Convex.affineDim_def, hFdim])
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hspan_vu.symm ▸ vsub_mem_vectorSpan ℝ (extremePoints_subset hw) (extremePoints_subset hu))
    have hw_eq : w = (1 - t) • u + t • v := by
      ext j; have := congrFun ht.symm j
      simp only [vsub_eq_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    by_cases ht0 : t = 0
    · left; simp [hw_eq, ht0]
    · by_cases ht1 : t = 1
      · right; simp [hw_eq, ht1]
      · exfalso
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hu_seg : u ∈ openSegment ℝ v w :=
            ⟨-t / (1 - t), 1 / (1 - t), div_pos (by linarith) (by linarith),
              div_pos zero_lt_one (by linarith), by field_simp; ring, by
              ext j; have := congrFun hw_eq j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
              rw [this]; field_simp; ring⟩
          exact huv ((mem_extremePoints_iff_left.mp hu).2 v (extremePoints_subset hv)
            w (extremePoints_subset hw) hu_seg).symm
        · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
          · have hw_seg : w ∈ openSegment ℝ u v :=
              ⟨1 - t, t, by linarith, hpos, by ring, hw_eq.symm⟩
            exact huv (((mem_extremePoints_iff_left.mp hw).2 u (extremePoints_subset hu)
              v (extremePoints_subset hv) hw_seg).trans
              ((mem_extremePoints_iff_left.mp hw).2 v (extremePoints_subset hv)
                u (extremePoints_subset hu) (by rwa [openSegment_symm])).symm)
          · have hv_seg : v ∈ openSegment ℝ u w :=
              ⟨(t - 1) / t, 1 / t, div_pos (by linarith) hpos, div_pos zero_lt_one hpos,
                by field_simp; ring, by
                ext j; have := congrFun hw_eq j
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
                rw [this]; field_simp; ring⟩
            exact huv ((mem_extremePoints_iff_left.mp hv).2 u (extremePoints_subset hu)
              w (extremePoints_subset hw) hv_seg)
  exact ⟨u, v, huv, hext_eq, by rw [hFhull, hext_eq, convexHull_pair]⟩

/-- For a bounded irredundant H-polyhedron in `Fin 2 → ℝ`, every extreme point lies on exactly
two active facets. -/
private lemma card_activeRows_eq_two_of_mem_extremePoints_fin2 {m : ℕ}
    {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hbdd : Bornology.IsBounded (halfspaceInter a c)) {x : Fin 2 → ℝ}
    (hx : x ∈ (halfspaceInter a c).extremePoints ℝ) :
    (Finset.univ.filter fun i : Fin m ↦ a i ⬝ᵥ x = c i).card = 2 := by
  classical
  set K := halfspaceInter a c
  set act : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ a i ⬝ᵥ x = c i
  have hge2 : 2 ≤ act.card := by
    have hx_char := (Matrix.mem_extremePoints_halfspacePolyhedron_iff
      (A := Matrix.of a) (b := c)).mp (by rwa [← halfspaceInter_def])
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (act → ℝ) :=
      LinearMap.pi fun j ↦
        { toFun := fun w ↦ a j.1 ⬝ᵥ w
          map_add' := dotProduct_add (a j.1)
          map_smul' := fun t w ↦ by simp [dotProduct_smul] }
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).mpr fun w hw ↦ hx_char.2 w fun j hj ↦ by
        change a j ⬝ᵥ x = c j at hj
        change a j ⬝ᵥ w = 0
        simpa [L] using congrFun (LinearMap.mem_ker.mp hw)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
  have hle2 : act.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
    let idx : Fin 3 → Fin m := fun k ↦ (t.equivFinOfCardEq ht_card).symm k
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦
      (t.equivFinOfCardEq ht_card).symm.injective (Subtype.ext h)
    have hidx_act : ∀ k : Fin 3, a (idx k) ⬝ᵥ x = c (idx k) := fun k ↦
      (Finset.mem_filter.mp (ht_sub ((t.equivFinOfCardEq ht_card).symm k).2)).2
    have hex_other : ∀ k : Fin 3, ∃ y : Fin 2 → ℝ,
        y ≠ x ∧ (halfspaceFacet a c (idx k)).extremePoints ℝ = {x, y} ∧
          halfspaceFacet a c (idx k) = segment ℝ x y := fun k ↦ by
      obtain ⟨u, v, huv, hext, hseg⟩ :=
        exists_pair_extremePoints_segment_of_halfspaceFacet_fin2 hirr hbdd (idx k)
      have hx_in : x ∈ (halfspaceFacet a c (idx k)).extremePoints ℝ := by
        rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr (idx k))).1.extremePoints_eq]
        exact ⟨hx, mem_halfspaceFacet_iff.mpr
          ⟨mem_halfspaceInter_iff.mp (extremePoints_subset hx), hidx_act k⟩⟩
      rcases hext ▸ hx_in with rfl | rfl
      · exact ⟨v, huv.symm, hext, hseg⟩
      · exact ⟨u, huv, by rw [hext, Set.pair_comm], by rw [hseg, segment_symm]⟩
    choose y hy_ne hy_ext hy_seg using hex_other
    have hy_Kext : ∀ k : Fin 3, y k ∈ K.extremePoints ℝ := fun k ↦ by
      have hmem : y k ∈ (halfspaceFacet a c (idx k)).extremePoints ℝ := by rw [hy_ext k]; simp
      rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr (idx k))).1.extremePoints_eq] at hmem
      exact hmem.1
    have hy_inj : Function.Injective y := fun k₁ k₂ h ↦
      hidx_inj (halfspaceFacet_injective hirr (by rw [hy_seg k₁, hy_seg k₂, h]))
    refine not_exists_three_strict_neg_dotProduct (u := fun k ↦ y k - x) (a := fun k ↦ a (idx k))
      (fun k ↦ by
        rw [dotProduct_sub, (mem_halfspaceFacet_iff.mp (hy_seg k ▸ right_mem_segment ℝ _ _)).2,
          hidx_act k, sub_self])
      (fun k j hjk ↦ ?_)
    have hyj_lt : a (idx k) ⬝ᵥ y j < c (idx k) :=
      lt_of_le_of_ne (mem_halfspaceInter_iff.mp (extremePoints_subset (hy_Kext j)) (idx k))
        fun heq ↦ by
          have hmem : y j ∈ (halfspaceFacet a c (idx k)).extremePoints ℝ := by
            rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr (idx k))).1.extremePoints_eq]
            exact ⟨hy_Kext j, mem_halfspaceFacet_iff.mpr
              ⟨mem_halfspaceInter_iff.mp (extremePoints_subset (hy_Kext j)), heq⟩⟩
          rcases (hy_ext k ▸ hmem) with h1 | h2
          · exact hy_ne j h1
          · exact hjk (hy_inj h2)
    rw [dotProduct_sub, hidx_act k]; linarith
  exact le_antisymm hle2 hge2

/-- Double counting facet–vertex incidences: a bounded irredundant `m`-halfspace polyhedron in
`Fin 2 → ℝ` has exactly `m` extreme points. -/
private lemma card_extremePoints_eq_of_isIrredundantHalfspaceRep_fin2 {m : ℕ}
    {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hbdd : Bornology.IsBounded (halfspaceInter a c)) :
    ∃ V : Finset (Fin 2 → ℝ), (V : Set (Fin 2 → ℝ)) = (halfspaceInter a c).extremePoints ℝ ∧
      V.card = m := by
  classical
  set K := halfspaceInter a c
  have hKcp : Convex.IsCompactPolyhedron K :=
    ⟨hirr.nonempty, Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a c) hbdd,
      isConvexPolyhedron_halfspaceInter a c⟩
  have hVfin : (K.extremePoints ℝ).Finite :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hKcp).2.extremePoints_finite
  let V : Finset (Fin 2 → ℝ) := hVfin.toFinset
  have hVcoe : (V : Set (Fin 2 → ℝ)) = K.extremePoints ℝ := hVfin.coe_toFinset
  have hcard_i : ∀ i : Fin m, (V.filter fun x ↦ x ∈ halfspaceFacet a c i).card = 2 := fun i ↦ by
    obtain ⟨u, v, huv, hext, _⟩ :=
      exists_pair_extremePoints_segment_of_halfspaceFacet_fin2 hirr hbdd i
    have hfin_eq : V.filter (fun x ↦ x ∈ halfspaceFacet a c i) = {u, v} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [← Finset.mem_coe, hVcoe]
      change x ∈ K.extremePoints ℝ ∩ halfspaceFacet a c i ↔ x = u ∨ x = v
      rw [← (Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i)).1.extremePoints_eq, hext]; rfl
    rw [hfin_eq, Finset.card_pair huv]
  have hcard_x : ∀ x ∈ V,
      (Finset.univ.filter fun i : Fin m ↦ x ∈ halfspaceFacet a c i).card = 2 := fun x hx ↦ by
    have hxext : x ∈ K.extremePoints ℝ := hVcoe ▸ Finset.mem_coe.mpr hx
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ x ∈ halfspaceFacet a c i) =
        Finset.univ.filter fun i : Fin m ↦ a i ⬝ᵥ x = c i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_halfspaceFacet_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_halfspaceInter_iff.mp (extremePoints_subset hxext), h⟩⟩
    rw [hfilt]; exact card_activeRows_eq_two_of_mem_extremePoints_fin2 hirr hbdd hxext
  have hleft : ∑ i : Fin m, (V.filter fun x ↦ x ∈ halfspaceFacet a c i).card = 2 * m := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcard_i i]; simp [mul_comm]
  have hright : ∑ x ∈ V, (Finset.univ.filter fun i : Fin m ↦ x ∈ halfspaceFacet a c i).card =
      2 * V.card := by
    rw [Finset.sum_congr rfl hcard_x, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ i : Fin m, (V.filter fun x ↦ x ∈ halfspaceFacet a c i).card =
      ∑ x ∈ V, (Finset.univ.filter fun i : Fin m ↦ x ∈ halfspaceFacet a c i).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  exact ⟨V, hVcoe, by omega⟩

theorem IsOrderedPlanarQuad.interior_nonempty {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : (interior K).Nonempty := by
  have hF : Convex.IsFacet K (segment ℝ (r 0) (r 1)) := h.2.2.2 0
  obtain ⟨_, _, _, hdim_add⟩ := Convex.isFacet_iff.mp hF
  have hFne_sub : ¬ (segment ℝ (r 0) (r 1)).Subsingleton := fun hsub ↦
    h.2.1.ne (by decide : (0 : Fin 4) ≠ 1)
      (hsub (left_mem_segment ℝ (r 0) (r 1)) (right_mem_segment ℝ (r 0) (r 1)))
  have hFdim_pos : 0 < Convex.affineDim (segment ℝ (r 0) (r 1)) :=
    Nat.pos_of_ne_zero fun h0 ↦ hFne_sub ((Convex.affineDim_eq_zero_iff_subsingleton).mp h0)
  have hKdim : Module.finrank ℝ (vectorSpan ℝ K) = 2 := by
    have hle : Module.finrank ℝ (vectorSpan ℝ K) ≤ 2 := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (vectorSpan ℝ K)
    rw [Convex.affineDim_def, Convex.affineDim_def] at hdim_add
    rw [Convex.affineDim_def] at hFdim_pos; omega
  have hvec_top : vectorSpan ℝ K = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hKdim, Module.finrank_pi, Fintype.card_fin])
  have haff_top : affineSpan ℝ K = ⊤ :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by rw [direction_affineSpan, hvec_top, AffineSubspace.direction_top])
      ⟨r 0, subset_affineSpan ℝ K (h.mem_vertex 0)⟩ le_top
  have hKne : K.Nonempty := ⟨r 0, h.mem_vertex 0⟩
  obtain ⟨_, ⟨⟨y, hy⟩, hyint, rfl⟩⟩ := hKne.intrinsicInterior h.convex
  obtain ⟨U, hUK, hUopen, hyU⟩ := mem_interior.mp hyint
  obtain ⟨V, hVopen, hVU⟩ := isOpen_induced_iff.mp hUopen
  refine ⟨y, mem_interior.mpr ⟨V, fun z hzV ↦ ?_, hVopen, Set.mem_preimage.mp (hVU.symm ▸ hyU)⟩⟩
  have hz_span : z ∈ affineSpan ℝ K := by rw [haff_top]; trivial
  exact hUK (hVU ▸ hzV : (⟨z, hz_span⟩ : affineSpan ℝ K) ∈ U)

/-- Every cyclically ordered planar quadrilateral admits an irredundant four-halfspace
representation aligned with its cyclic edges. -/
theorem IsOrderedPlanarQuad.exists_ordered_halfspaceRep {K : Set (Fin 2 → ℝ)}
    {r : Fin 4 → Fin 2 → ℝ} (h : IsOrderedPlanarQuad K r) :
    ∃ (a : Fin 4 → Fin 2 → ℝ) (c : Fin 4 → ℝ),
      IsIrredundantHalfspaceRep a c ∧
      K = halfspaceInter a c ∧
      ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1)) := by
  classical
  have hKcp : Convex.IsCompactPolyhedron K :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨⟨r 0, h.mem_vertex 0⟩, ⟨Finset.univ.image r, by rw [h.1]; simp⟩⟩
  obtain ⟨m, a₀, c₀, hirr₀, hK₀⟩ :=
    exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
      hKcp.isConvexPolyhedron h.interior_nonempty
  obtain ⟨V, hVcoe, hVcard⟩ :=
    card_extremePoints_eq_of_isIrredundantHalfspaceRep_fin2 hirr₀ (hK₀ ▸ h.isBounded)
  have hV_eq : V = Finset.univ.image r := by
    ext x
    rw [← Finset.mem_coe, hVcoe, ← hK₀, h.extremePoints_eq, Finset.mem_image, Set.mem_range]
    simp
  have hm4 : m = 4 := by
    rw [← hVcard, hV_eq, Finset.card_image_of_injective _ h.2.1]; simp
  subst hm4
  choose σ hσ using fun i : Fin 4 ↦ (isFacet_halfspaceInter_iff hirr₀).mp (hK₀ ▸ h.2.2.2 i)
  have hext_seg : ∀ i : Fin 4, (segment ℝ (r i) (r (i + 1))).extremePoints ℝ = {r i, r (i + 1)} :=
    fun i ↦ by
      rw [← convexHull_pair]; refine Subset.antisymm extremePoints_convexHull_subset ?_
      rintro _ (rfl | rfl)
      · rw [convexHull_pair, (Convex.isFacet_iff.mp (h.2.2.2 i)).1.extremePoints_eq]
        exact ⟨h.2.2.1 ▸ ⟨i, rfl⟩, left_mem_segment ℝ _ _⟩
      · rw [convexHull_pair, (Convex.isFacet_iff.mp (h.2.2.2 i)).1.extremePoints_eq]
        exact ⟨h.2.2.1 ▸ ⟨i + 1, rfl⟩, right_mem_segment ℝ _ _⟩
  have hσ_inj : Function.Injective σ := fun i j hij ↦ by
    have hex_eq : ({r i, r (i + 1)} : Set (Fin 2 → ℝ)) = {r j, r (j + 1)} := by
      rw [← hext_seg i, hσ i, hij, ← hσ j, hext_seg j]
    have hi_mem : r i ∈ ({r j, r (j + 1)} : Set (Fin 2 → ℝ)) := hex_eq ▸ Set.mem_insert _ _
    have hi1_mem : r (i + 1) ∈ ({r j, r (j + 1)} : Set (Fin 2 → ℝ)) :=
      hex_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hi_mem with h1 | h1 <;> rcases hi1_mem with h2 | h2
    · exact h.2.1 h1
    · exact h.2.1 h1
    · have ha := h.2.1 h1; have hb := h.2.1 h2; fin_cases i <;> fin_cases j <;> simp at ha hb
    · have ha := h.2.1 h1; have hb := h.2.1 h2; fin_cases i <;> fin_cases j <;> simp at ha hb
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
  let a : Fin 4 → Fin 2 → ℝ := fun i ↦ a₀ (σ i)
  let c : Fin 4 → ℝ := fun i ↦ c₀ (σ i)
  have hK_eq : K = halfspaceInter a c := by
    rw [hK₀]; ext x; simp only [mem_halfspaceInter_iff, a, c]
    exact ⟨fun hx i ↦ hx (σ i), fun hx k ↦ by obtain ⟨i, rfl⟩ := hσ_bij.2 k; exact hx i⟩
  have hirr : IsIrredundantHalfspaceRep a c := by
    refine ⟨fun i ↦ hirr₀.1 (σ i), ?_, fun i ↦ ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hirr₀.2.1; exact ⟨x₀, fun i ↦ hx₀ (σ i)⟩
    · obtain ⟨x, hxi, hxj⟩ := hirr₀.2.2 (σ i)
      exact ⟨x, hxi, fun j hji ↦ hxj (σ j) fun hseq ↦ hji (hσ_inj hseq)⟩
  refine ⟨a, c, hirr, hK_eq, fun i ↦ ?_⟩
  rw [hσ i]; ext x; simp only [mem_halfspaceFacet_iff, a, c]
  exact and_congr_left fun _ ↦
    ⟨fun hx k ↦ by obtain ⟨j, rfl⟩ := hσ_bij.2 k; exact hx j, fun hx j ↦ hx (σ j)⟩

/-- Every cyclically ordered planar quadrilateral satisfies `IsPlanarQuad`. -/
theorem IsOrderedPlanarQuad.isPlanarQuad {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (h : IsOrderedPlanarQuad K r) : IsPlanarQuad K :=
  let ⟨a, c, hirr, hK, _⟩ := h.exists_ordered_halfspaceRep; ⟨h.isBounded, a, c, hirr, hK⟩

private lemma exists_other_endpoint_halfspaceFacet_fin2 {m : ℕ} {a : Fin m → Fin 2 → ℝ}
    {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hbdd : Bornology.IsBounded (halfspaceInter a c)) {x : Fin 2 → ℝ} {i : Fin m}
    (hx : x ∈ (halfspaceInter a c).extremePoints ℝ) (hxi : x ∈ halfspaceFacet a c i) :
    ∃ y ∈ (halfspaceInter a c).extremePoints ℝ, y ≠ x ∧ halfspaceFacet a c i = segment ℝ x y := by
  obtain ⟨u, v, huv, hext, hseg⟩ :=
    exists_pair_extremePoints_segment_of_halfspaceFacet_fin2 hirr hbdd i
  have hfac_ext : (halfspaceFacet a c i).extremePoints ℝ =
      (halfspaceInter a c).extremePoints ℝ ∩ halfspaceFacet a c i :=
    (Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i)).1.extremePoints_eq
  have hKext_of : ∀ z ∈ ({u, v} : Set (Fin 2 → ℝ)), z ∈ (halfspaceInter a c).extremePoints ℝ :=
    fun z hz ↦ (hfac_ext ▸ (hext.symm ▸ hz)).1
  have hx_fext : x ∈ ({u, v} : Set (Fin 2 → ℝ)) := hext ▸ (hfac_ext.symm ▸ ⟨hx, hxi⟩)
  rcases hx_fext with rfl | rfl
  · exact ⟨v, hKext_of v (by simp), huv.symm, hseg⟩
  · exact ⟨u, hKext_of u (by simp), huv, by rw [hseg, segment_symm]⟩

private lemma exists_other_halfspaceFacet_fin2 {m : ℕ} {a : Fin m → Fin 2 → ℝ} {c : Fin m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c) (hbdd : Bornology.IsBounded (halfspaceInter a c))
    {x : Fin 2 → ℝ} (hx : x ∈ (halfspaceInter a c).extremePoints ℝ) (i : Fin m) :
    ∃ j : Fin m, j ≠ i ∧ x ∈ halfspaceFacet a c j := by
  classical
  have hcard2 := card_activeRows_eq_two_of_mem_extremePoints_fin2 hirr hbdd hx
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne
    (by omega : 1 < (Finset.univ.filter fun k : Fin m ↦ a k ⬝ᵥ x = c k).card) i
  exact ⟨j, hji, mem_halfspaceFacet_iff.mpr
    ⟨mem_halfspaceInter_iff.mp (extremePoints_subset hx), (Finset.mem_filter.mp hj).2⟩⟩

private lemma eq_or_eq_of_mem_three_halfspaceFacets_fin2 {m : ℕ} {a : Fin m → Fin 2 → ℝ}
    {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hbdd : Bornology.IsBounded (halfspaceInter a c)) {x : Fin 2 → ℝ} {i j k : Fin m}
    (hx : x ∈ (halfspaceInter a c).extremePoints ℝ)
    (hxi : x ∈ halfspaceFacet a c i) (hxj : x ∈ halfspaceFacet a c j)
    (hxk : x ∈ halfspaceFacet a c k) (hij : i ≠ j) : k = i ∨ k = j := by
  classical
  by_contra hne; push Not at hne
  have hcard2 := card_activeRows_eq_two_of_mem_extremePoints_fin2 hirr hbdd hx
  have hsub : ({i, j, k} : Finset (Fin m)) ⊆ Finset.univ.filter fun l ↦ a l ⬝ᵥ x = c l := by
    intro l hl; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ l, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (mem_halfspaceFacet_iff.mp hxi).2
    · exact (mem_halfspaceFacet_iff.mp hxj).2
    · exact (mem_halfspaceFacet_iff.mp hxk).2
  have h3 : ({i, j, k} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]; simp [hij, hne.1.symm]
  have := Finset.card_le_card hsub; omega

private lemma eq_or_eq_of_mem_halfspaceFacet_segment {m : ℕ} {a : Fin m → Fin 2 → ℝ}
    {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c) {i : Fin m} {u v z : Fin 2 → ℝ}
    (hz : z ∈ (halfspaceInter a c).extremePoints ℝ)
    (hseg : halfspaceFacet a c i = segment ℝ u v) (hzi : z ∈ halfspaceFacet a c i) :
    z = u ∨ z = v :=
  show z ∈ ({u, v} : Set (Fin 2 → ℝ)) from
    extremePoints_convexHull_subset (𝕜 := ℝ) (by
      rw [convexHull_pair, ← hseg,
        (Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i)).1.extremePoints_eq]
      exact ⟨hz, hzi⟩)

private lemma not_closed_triangle_of_four_facets_fin2 {a : Fin 4 → Fin 2 → ℝ} {c : Fin 4 → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c) (hbdd : Bornology.IsBounded (halfspaceInter a c))
    {V : Finset (Fin 2 → ℝ)} (hVcoe : (V : Set (Fin 2 → ℝ)) = (halfspaceInter a c).extremePoints ℝ)
    (hVcard : V.card = 4) {r0 r1 r3 : Fin 2 → ℝ} {i0 i1 i3 : Fin 4}
    (hr0 : r0 ∈ (halfspaceInter a c).extremePoints ℝ)
    (hr1 : r1 ∈ (halfspaceInter a c).extremePoints ℝ)
    (hr3 : r3 ∈ (halfspaceInter a c).extremePoints ℝ)
    (hr10 : r1 ≠ r0) (hr30 : r3 ≠ r0) (hr13 : r1 ≠ r3)
    (hi3_ne : i3 ≠ i0) (hi1_ne0 : i1 ≠ i0) (hi1_ne3 : i1 ≠ i3)
    (hr0_i0 : r0 ∈ halfspaceFacet a c i0) (hr0_i3 : r0 ∈ halfspaceFacet a c i3)
    (hr1_i0 : r1 ∈ halfspaceFacet a c i0) (hr1_i1 : r1 ∈ halfspaceFacet a c i1)
    (hr3_i3 : r3 ∈ halfspaceFacet a c i3) (hr3_i1 : r3 ∈ halfspaceFacet a c i1) : False := by
  classical
  have h3card : ({i0, i1, i3} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hi1_ne3]; simp [hi1_ne0.symm, hi3_ne.symm]
  obtain ⟨i2, -, hi2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simp [h3card] :
      ({i0, i1, i3} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi2_not
  obtain ⟨u, v, huv, hext2, _⟩ :=
    exists_pair_extremePoints_segment_of_halfspaceFacet_fin2 hirr hbdd i2
  have hKext2 : ∀ z ∈ ({u, v} : Set (Fin 2 → ℝ)), z ∈ (halfspaceInter a c).extremePoints ℝ :=
    fun z hz ↦ ((Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i2)).1.extremePoints_eq ▸
      (hext2.symm ▸ hz)).1
  have hnot_in3 : ∀ z ∈ ({u, v} : Set (Fin 2 → ℝ)), z ≠ r0 ∧ z ≠ r1 ∧ z ≠ r3 := fun z hz ↦ by
    have hz_i2 : z ∈ halfspaceFacet a c i2 := extremePoints_subset (hext2.symm ▸ hz)
    refine ⟨fun heq ↦
        (eq_or_eq_of_mem_three_halfspaceFacets_fin2 hirr hbdd hr0 hr0_i0 hr0_i3
          (heq ▸ hz_i2) hi3_ne.symm).elim hi2_not.1 hi2_not.2.2,
      fun heq ↦
        (eq_or_eq_of_mem_three_halfspaceFacets_fin2 hirr hbdd hr1 hr1_i0 hr1_i1
          (heq ▸ hz_i2) hi1_ne0.symm).elim hi2_not.1 hi2_not.2.1,
      fun heq ↦
        (eq_or_eq_of_mem_three_halfspaceFacets_fin2 hirr hbdd hr3 hr3_i3 hr3_i1
          (heq ▸ hz_i2) hi1_ne3.symm).elim hi2_not.2.2 hi2_not.2.1⟩
  have hu_not := hnot_in3 u (by simp); have hv_not := hnot_in3 v (by simp)
  have hsub5 : ({r0, r1, r3, u, v} : Finset (Fin 2 → ℝ)) ⊆ V := fun z hz ↦ by
    rw [← Finset.mem_coe, hVcoe]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hr0
    · exact hr1
    · exact hr3
    · exact hKext2 z (by simp)
    · exact hKext2 z (by simp)
  have hcard5 : ({r0, r1, r3, u, v} : Finset (Fin 2 → ℝ)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair huv]
    · simp [hu_not.2.2.symm, hv_not.2.2.symm]
    · simp [hr13, hu_not.2.1.symm, hv_not.2.1.symm]
    · simp [hr10.symm, hr30.symm, hu_not.1.symm, hv_not.1.symm]
  have := Finset.card_le_card hsub5; omega

/-- Every planar quadrilateral admits a cyclic ordering of its four extreme vertices satisfying
`IsOrderedPlanarQuad`. -/
theorem IsPlanarQuad.exists_isOrderedPlanarQuad {K : Set (Fin 2 → ℝ)} (hK : IsPlanarQuad K) :
    ∃ r : Fin 4 → Fin 2 → ℝ, IsOrderedPlanarQuad K r := by
  classical
  obtain ⟨hbdd, a, c, hirr, rfl⟩ := hK
  set K := halfspaceInter a c
  have hKcp : Convex.IsCompactPolyhedron K :=
    ⟨hirr.nonempty, Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a c) hbdd,
      isConvexPolyhedron_halfspaceInter a c⟩
  have hKhull : K = convexHull ℝ (K.extremePoints ℝ) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hKcp).2.convexHull_extremePoints
  obtain ⟨V, hVcoe, hVcard⟩ := card_extremePoints_eq_of_isIrredundantHalfspaceRep_fin2 hirr hbdd
  obtain ⟨r0, hr0V⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  have hr0 : r0 ∈ K.extremePoints ℝ := hVcoe ▸ Finset.mem_coe.mpr hr0V
  have hcard0 := card_activeRows_eq_two_of_mem_extremePoints_fin2 hirr hbdd hr0
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun l : Fin 4 ↦
    a l ⬝ᵥ r0 = c l).card)
  have hr0_i0 : r0 ∈ halfspaceFacet a c i0 := mem_halfspaceFacet_iff.mpr
    ⟨mem_halfspaceInter_iff.mp (extremePoints_subset hr0), (Finset.mem_filter.mp hi0).2⟩
  obtain ⟨i3, hi3_ne, hr0_i3⟩ := exists_other_halfspaceFacet_fin2 hirr hbdd hr0 i0
  obtain ⟨r1, hr1, hr10, hseg0⟩ := exists_other_endpoint_halfspaceFacet_fin2 hirr hbdd hr0 hr0_i0
  obtain ⟨r3, hr3, hr30, hseg3⟩ := exists_other_endpoint_halfspaceFacet_fin2 hirr hbdd hr0 hr0_i3
  have hr13 : r1 ≠ r3 := fun h ↦ hi3_ne (halfspaceFacet_injective hirr (by rw [hseg3, hseg0, h]))
  have hr1_i0 : r1 ∈ halfspaceFacet a c i0 := hseg0 ▸ right_mem_segment ℝ r0 r1
  obtain ⟨i1, hi1_ne0, hr1_i1⟩ := exists_other_halfspaceFacet_fin2 hirr hbdd hr1 i0
  obtain ⟨r2, hr2, hr21, hseg1⟩ := exists_other_endpoint_halfspaceFacet_fin2 hirr hbdd hr1 hr1_i1
  have hr20 : r2 ≠ r0 := fun h ↦
    hi1_ne0 (halfspaceFacet_injective hirr (by rw [hseg1, h, segment_symm, ← hseg0]))
  have hi1_ne3 : i1 ≠ i3 := fun h ↦
    (eq_or_eq_of_mem_halfspaceFacet_segment hirr hr1 hseg3 (h ▸ hr1_i1)).elim hr10 hr13
  have hr23 : r2 ≠ r3 := fun h ↦
    not_closed_triangle_of_four_facets_fin2 hirr hbdd hVcoe hVcard hr0 hr1 hr3 hr10 hr30 hr13
      hi3_ne hi1_ne0 hi1_ne3 hr0_i0 hr0_i3 hr1_i0 hr1_i1 (hseg3 ▸ right_mem_segment ℝ _ _)
      (h ▸ (hseg1 ▸ right_mem_segment ℝ _ _))
  obtain ⟨i2, hi2_ne1, hr2_i2⟩ := exists_other_halfspaceFacet_fin2 hirr hbdd hr2 i1
  have hi2_ne0 : i2 ≠ i0 := fun h ↦
    (eq_or_eq_of_mem_halfspaceFacet_segment hirr hr2 hseg0 (h ▸ hr2_i2)).elim hr20 hr21
  have hi2_ne3 : i2 ≠ i3 := fun h ↦
    (eq_or_eq_of_mem_halfspaceFacet_segment hirr hr2 hseg3 (h ▸ hr2_i2)).elim hr20 hr23
  obtain ⟨w, hwK, hwr2, hseg2⟩ := exists_other_endpoint_halfspaceFacet_fin2 hirr hbdd hr2 hr2_i2
  have hV_eq4 : V = {r0, r1, r2, r3} :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [← Finset.mem_coe, hVcoe]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by
      rw [hVcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hr23]
      · simp [hr21.symm, hr13]
      · simp [hr10.symm, hr20.symm, hr30.symm])).symm
  have hw_eq_r3 : w = r3 := by
    have hwV : w ∈ ({r0, r1, r2, r3} : Finset (Fin 2 → ℝ)) :=
      hV_eq4 ▸ Finset.mem_coe.mp (hVcoe.symm ▸ hwK)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV
    rcases hwV with hw0 | hw1 | hw2 | hw3
    · exact False.elim ((eq_or_eq_of_mem_three_halfspaceFacets_fin2 hirr hbdd hr0 hr0_i0 hr0_i3
        (hw0 ▸ (hseg2 ▸ right_mem_segment ℝ _ _)) hi3_ne.symm).elim hi2_ne0 hi2_ne3)
    · exact False.elim ((eq_or_eq_of_mem_three_halfspaceFacets_fin2 hirr hbdd hr1 hr1_i0 hr1_i1
        (hw1 ▸ (hseg2 ▸ right_mem_segment ℝ _ _)) hi1_ne0.symm).elim hi2_ne0 hi2_ne1)
    · exact absurd hw2 hwr2
    · exact hw3
  let r : Fin 4 → Fin 2 → ℝ := ![r0, r1, r2, r3]
  have hrange : Set.range r = K.extremePoints ℝ := by
    rw [← hVcoe, hV_eq4]; ext x
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [r],
      fun hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩⟩
  refine ⟨r, by rw [hKhull, hrange], fun j₁ j₂ h ↦ ?_, hrange.symm, fun i ↦ ?_⟩
  · fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | exact absurd h (by
          simp [r, hr10, hr10.symm, hr20, hr20.symm, hr30, hr30.symm, hr21, hr21.symm,
            hr13, hr13.symm, hr23, hr23.symm])
  · fin_cases i
    · simpa [r, ← hseg0] using halfspaceFacet_isFacet hirr i0
    · simpa [r, ← hseg1] using halfspaceFacet_isFacet hirr i1
    · simpa [r, ← hw_eq_r3, ← hseg2] using halfspaceFacet_isFacet hirr i2
    · simpa [r, segment_symm, ← hseg3] using halfspaceFacet_isFacet hirr i3

end PlanarQuadGeometry

/-! ### 2. Alternating quadrilateral edge ratios -/

section AlternatingQuadRatio

/-- The **alternating quadrilateral edge-ratio condition**: there exists `t > 0` such that
`w i` divides edge `[r i, r (i + 1)]` in ratio `t` for `i ∈ {0, 2}` and `1 / t` for
`i ∈ {1, 3}`. -/
def HasAlternatingQuadRatio (r w : Fin 4 → Fin 2 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ‖w 0 - r 0‖ / ‖w 0 - r 1‖ = t ∧
    ‖w 1 - r 1‖ / ‖w 1 - r 2‖ = 1 / t ∧
    ‖w 2 - r 2‖ / ‖w 2 - r 3‖ = t ∧
    ‖w 3 - r 3‖ / ‖w 3 - r 0‖ = 1 / t

lemma hasAlternatingQuadRatio_def (r w : Fin 4 → Fin 2 → ℝ) :
    HasAlternatingQuadRatio r w =
      (∃ t : ℝ, 0 < t ∧
        ‖w 0 - r 0‖ / ‖w 0 - r 1‖ = t ∧
        ‖w 1 - r 1‖ / ‖w 1 - r 2‖ = 1 / t ∧
        ‖w 2 - r 2‖ / ‖w 2 - r 3‖ = t ∧
        ‖w 3 - r 3‖ / ‖w 3 - r 0‖ = 1 / t) := rfl

@[simp, grind =]
lemma hasAlternatingQuadRatio_iff {r w : Fin 4 → Fin 2 → ℝ} :
    HasAlternatingQuadRatio r w ↔
      ∃ t : ℝ, 0 < t ∧
        ‖w 0 - r 0‖ / ‖w 0 - r 1‖ = t ∧
        ‖w 1 - r 1‖ / ‖w 1 - r 2‖ = 1 / t ∧
        ‖w 2 - r 2‖ / ‖w 2 - r 3‖ = t ∧
        ‖w 3 - r 3‖ / ‖w 3 - r 0‖ = 1 / t := Iff.rfl

/-- For any real normed space `E`, if `w = (1 - θ) • u + θ • v` with `u ≠ v` and `θ ∈ (0, 1)`,
then `‖w - u‖ / ‖w - v‖ = θ / (1 - θ)`, independently of the choice of norm on `E`. -/
theorem norm_sub_div_norm_sub_eq_of_openSegment_weight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v w : E} (huv : u ≠ v) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hw : w = (1 - θ) • u + θ • v) :
    ‖w - u‖ / ‖w - v‖ = θ / (1 - θ) := by
  have h1 : w - u = θ • (v - u) := by rw [hw, sub_smul, one_smul, smul_sub]; abel
  have h2 : w - v = (-(1 - θ)) • (v - u) := by
    rw [hw, sub_smul, one_smul, neg_smul, sub_smul, one_smul, smul_sub]; abel
  have hne : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv.symm)
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hθ0.le, norm_neg,
    Real.norm_of_nonneg (sub_pos.mpr hθ1).le]
  field_simp [hne]

/-- Barycentric characterization of `HasAlternatingQuadRatio`: when each `w i` has open-segment
weight `θ i ∈ (0, 1)` along `segment ℝ (r i) (r (i + 1))`, the alternating ratio condition holds
if and only if `θ 0 = θ 2`, `θ 1 = 1 - θ 0`, and `θ 3 = 1 - θ 0`. -/
theorem hasAlternatingQuadRatio_iff_of_openSegment_weights {r w : Fin 4 → Fin 2 → ℝ}
    {θ : Fin 4 → ℝ} (hr : ∀ i : Fin 4, r i ≠ r (i + 1))
    (hθ : ∀ i : Fin 4, 0 < θ i ∧ θ i < 1)
    (hw : ∀ i : Fin 4, w i = (1 - θ i) • r i + θ i • r (i + 1)) :
    HasAlternatingQuadRatio r w ↔ θ 0 = θ 2 ∧ θ 1 = 1 - θ 0 ∧ θ 3 = 1 - θ 0 := by
  have hratio : ∀ i : Fin 4, ‖w i - r i‖ / ‖w i - r (i + 1)‖ = θ i / (1 - θ i) := fun i ↦
    norm_sub_div_norm_sub_eq_of_openSegment_weight (hr i) (hθ i).1 (hθ i).2 (hw i)
  have hr0 : ‖w 0 - r 0‖ / ‖w 0 - r 1‖ = θ 0 / (1 - θ 0) := hratio 0
  have hr1 : ‖w 1 - r 1‖ / ‖w 1 - r 2‖ = θ 1 / (1 - θ 1) := hratio 1
  have hr2 : ‖w 2 - r 2‖ / ‖w 2 - r 3‖ = θ 2 / (1 - θ 2) := hratio 2
  have hr3 : ‖w 3 - r 3‖ / ‖w 3 - r 0‖ = θ 3 / (1 - θ 3) := hratio 3
  rw [hasAlternatingQuadRatio_iff]; constructor
  · rintro ⟨t, ht, h0, h1, h2, h3⟩
    rw [hr0] at h0; rw [hr1] at h1; rw [hr2] at h2; rw [hr3] at h3
    have e0 : θ 0 = t * (1 - θ 0) := (div_eq_iff (sub_pos.mpr (hθ 0).2).ne').mp h0
    have e2 : θ 2 = t * (1 - θ 2) := (div_eq_iff (sub_pos.mpr (hθ 2).2).ne').mp h2
    have e1 : t * θ 1 = 1 - θ 1 := by
      have := (div_eq_iff (sub_pos.mpr (hθ 1).2).ne').mp h1; field_simp [ht.ne'] at this; linarith
    have e3 : t * θ 3 = 1 - θ 3 := by
      have := (div_eq_iff (sub_pos.mpr (hθ 3).2).ne').mp h3; field_simp [ht.ne'] at this; linarith
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h02, h10, h30⟩
    refine ⟨θ 0 / (1 - θ 0), div_pos (hθ 0).1 (sub_pos.mpr (hθ 0).2), hr0, ?_, ?_, ?_⟩
    · rw [hr1, h10, sub_sub_cancel, one_div_div]
    · rw [hr2, h02]
    · rw [hr3, h30, sub_sub_cancel, one_div_div]

/-- Norm-independence of `HasAlternatingQuadRatio`: for any real normed space `E` and linear
equivalence `e : (Fin 2 → ℝ) ≃ₗ[ℝ] E` (such as `EuclideanSpace.equiv (Fin 2) ℝ`), the alternating
ratio condition for `w i ∈ openSegment ℝ (r i) (r (i + 1))` is invariant under measuring edge
segments in the norm of `E`. -/
theorem hasAlternatingQuadRatio_iff_linearEquiv_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {r w : Fin 4 → Fin 2 → ℝ}
    (hr : ∀ i : Fin 4, r i ≠ r (i + 1))
    (hw : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) :
    HasAlternatingQuadRatio r w ↔
      ∃ t : ℝ, 0 < t ∧
        ‖e (w 0 - r 0)‖ / ‖e (w 0 - r 1)‖ = t ∧
        ‖e (w 1 - r 1)‖ / ‖e (w 1 - r 2)‖ = 1 / t ∧
        ‖e (w 2 - r 2)‖ / ‖e (w 2 - r 3)‖ = t ∧
        ‖e (w 3 - r 3)‖ / ‖e (w 3 - r 0)‖ = 1 / t := by
  have hex : ∀ i : Fin 4, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ w i = (1 - θ) • r i + θ • r (i + 1) := by
    intro i; obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hw i
    exact ⟨b, hb, by linarith, by rw [← hcomb, show 1 - b = a by linarith]⟩
  choose θ hθ0 hθ1 hθeq using hex
  have hnorm_eq : ∀ i : Fin 4,
      ‖e (w i - r i)‖ / ‖e (w i - r (i + 1))‖ = ‖w i - r i‖ / ‖w i - r (i + 1)‖ := fun i ↦ by
    have hew : e (w i) = (1 - θ i) • e (r i) + θ i • e (r (i + 1)) := by
      rw [hθeq i, map_add, map_smul, map_smul]
    rw [map_sub, map_sub,
      norm_sub_div_norm_sub_eq_of_openSegment_weight (e.injective.ne (hr i)) (hθ0 i) (hθ1 i) hew,
      norm_sub_div_norm_sub_eq_of_openSegment_weight (hr i) (hθ0 i) (hθ1 i) (hθeq i)]
  have h0 : ‖e (w 0 - r 0)‖ / ‖e (w 0 - r 1)‖ = ‖w 0 - r 0‖ / ‖w 0 - r 1‖ := hnorm_eq 0
  have h1 : ‖e (w 1 - r 1)‖ / ‖e (w 1 - r 2)‖ = ‖w 1 - r 1‖ / ‖w 1 - r 2‖ := hnorm_eq 1
  have h2 : ‖e (w 2 - r 2)‖ / ‖e (w 2 - r 3)‖ = ‖w 2 - r 2‖ / ‖w 2 - r 3‖ := hnorm_eq 2
  have h3 : ‖e (w 3 - r 3)‖ / ‖e (w 3 - r 0)‖ = ‖w 3 - r 3‖ / ‖w 3 - r 0‖ := hnorm_eq 3
  rw [hasAlternatingQuadRatio_iff, h0, h1, h2, h3]

end AlternatingQuadRatio

/-! ### 3. Vertex gauges and planar triangle facet theorem -/

section PlanarTriangleFacet

private lemma gauge_eq_one_of_mem_extremePoints {K : Set (Fin 2 → ℝ)} (hconv : Convex ℝ K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) {x : Fin 2 → ℝ} (hx : x ∈ K.extremePoints ℝ) :
    gauge K x = 1 := by
  have hnhds : K ∈ 𝓝 (0 : Fin 2 → ℝ) := mem_interior_iff_mem_nhds.mp h0
  refine le_antisymm (gauge_le_one_of_mem (extremePoints_subset hx)) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior x ((gauge_lt_one_iff_mem_interior hconv hnhds).mp hlt)
  let v : Fin 2 → ℝ := (ρ / 2) • ![1, 0]
  have hv_norm : ‖v‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hρ).le]
    have h1 : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by fin_cases j <;> norm_num)
        (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
    rw [h1, mul_one]
  have hplus : x + v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
  have hminus : x - v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith
  have hseg : x ∈ openSegment ℝ (x + v) (x - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp [Pi.smul_apply]; ring⟩
  have heq := (mem_extremePoints_iff_left.mp hx).2 (x + v) hplus (x - v) hminus hseg
  have hv0 : v = 0 := by ext j; simpa using congrFun heq j
  have h00 := congrFun hv0 0; simp [v] at h00; linarith

/-- For any planar triangle `K = convexHull ℝ (Set.range r)` with affinely independent vertices
`r : Fin 3 → Fin 2 → ℝ` and `0 ∈ interior K`, every vertex satisfies `gauge K (r i) = 1`. -/
theorem gauge_planar_triangle_vertex_eq_one {K : Set (Fin 2 → ℝ)} {r : Fin 3 → Fin 2 → ℝ}
    (haff : AffineIndependent ℝ r) (hK : K = convexHull ℝ (Set.range r))
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (i : Fin 3) :
    gauge K (r i) = 1 := by
  have hsimp : IsFullDimSimplex K := isFullDimSimplex_iff.mpr ⟨r, haff, hK⟩
  refine gauge_eq_one_of_mem_extremePoints (hK ▸ convex_convexHull ℝ _) h0 ?_
  rw [hsimp.extremePoints_eq_range hK]; exact ⟨i, rfl⟩

/-- For any cyclically ordered planar quadrilateral `K` with `0 ∈ interior K`, every vertex
satisfies `gauge K (r i) = 1`. -/
theorem gauge_planar_quad_vertex_eq_one {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ}
    (hord : IsOrderedPlanarQuad K r) (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (i : Fin 4) :
    gauge K (r i) = 1 :=
  gauge_eq_one_of_mem_extremePoints hord.convex h0 (hord.extremePoints_eq ▸ ⟨i, rfl⟩)

/-- **Planar Triangle Facet Theorem** (Cornuéjols–Margot): if `K = convexHull ℝ (Set.range r)` is
a planar triangle with affinely independent vertices `r : Fin 3 → Fin 2 → ℝ`, `0 ∈ interior K`,
`Disjoint (interior K) S`, and each open edge `openSegment ℝ (r i) (r (i + 1))` contains a point
of `S`, then `∑ i, s i ≥ 1` defines a cut facet of `continuousFeasibleSet S r`. -/
theorem isCutFacet_continuousFeasibleSet_planar_triangle {K S : Set (Fin 2 → ℝ)}
    {r : Fin 3 → Fin 2 → ℝ} (haff : AffineIndependent ℝ r)
    (hK : K = convexHull ℝ (Set.range r)) (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    (hdisj : Disjoint (interior K) S)
    (hw : ∀ i : Fin 3, ∃ w ∈ S, w ∈ openSegment ℝ (r i) (r (i + 1))) :
    IsCutFacet (continuousFeasibleSet S r) (fun _ ↦ 1) := by
  have hcgf : IsContinuousCGF S (gauge K) :=
    (isContinuousCGF_gauge_iff (hK ▸ convex_convexHull ℝ _) h0).mpr hdisj
  have hg1 : ∀ i : Fin 3, gauge K (r i) = 1 := gauge_planar_triangle_vertex_eq_one haff hK h0
  have hvalid : IsCutIneq (continuousFeasibleSet S r) (fun _ ↦ 1) :=
    isCutIneq_iff.mpr fun s hs ↦ by
      simpa [dotProduct, hg1] using isContinuousCGF_iff.mp hcgf 3 r s hs
  have hex : ∀ i : Fin 3, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) • r i + θ • r (i + 1) ∈ S := fun i ↦ by
    obtain ⟨w, hwS, a, b, ha, hb, hab, hcomb⟩ := hw i
    exact ⟨b, hb, by linarith, by rwa [show 1 - b = a by linarith, hcomb]⟩
  choose θ hθ0 hθ1 hθS using hex
  let s : Fin 3 → Fin 3 → ℝ := ![![1 - θ 0, θ 0, 0], ![0, 1 - θ 1, θ 1], ![θ 2, 0, 1 - θ 2]]
  refine isCutFacet_iff.mpr ⟨hvalid, s, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 0, hθ1 0],
         by simpa [s, Fin.sum_univ_three] using hθS 0⟩, by simp [s, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 1, hθ1 1],
         by simpa [s, Fin.sum_univ_three] using hθS 1⟩, by simp [s, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨mem_continuousFeasibleSet_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> simp [s] <;> linarith [hθ0 2, hθ1 2],
         by simpa [s, Fin.sum_univ_three, add_comm] using hθS 2⟩,
        by simp [s, dotProduct, Fin.sum_univ_three]⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have h0' : c 0 * (1 - θ 0) + c 2 * θ 2 = 0 := by
      have := congrFun hc 0; simp [s, Fin.sum_univ_three] at this; linarith
    have h1' : c 0 * θ 0 + c 1 * (1 - θ 1) = 0 := by
      have := congrFun hc 1; simp [s, Fin.sum_univ_three] at this; linarith
    have h2' : c 1 * θ 1 + c 2 * (1 - θ 2) = 0 := by
      have := congrFun hc 2; simp [s, Fin.sum_univ_three] at this; linarith
    have hdet_pos : 0 < (1 - θ 0) * (1 - θ 1) * (1 - θ 2) + θ 0 * θ 1 * θ 2 := by
      have ha : 0 < (1 - θ 0) * (1 - θ 1) * (1 - θ 2) :=
        mul_pos (mul_pos (sub_pos.mpr (hθ1 0)) (sub_pos.mpr (hθ1 1))) (sub_pos.mpr (hθ1 2))
      have hb : 0 < θ 0 * θ 1 * θ 2 := mul_pos (mul_pos (hθ0 0) (hθ0 1)) (hθ0 2)
      linarith
    have hc0_mul : c 0 * ((1 - θ 0) * (1 - θ 1) * (1 - θ 2) + θ 0 * θ 1 * θ 2) = 0 := by
      linear_combination (1 - θ 1) * (1 - θ 2) * h0' + θ 1 * θ 2 * h1' - (1 - θ 1) * θ 2 * h2'
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_mul).resolve_right hdet_pos.ne'
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add] at h1'
      exact (mul_eq_zero.mp h1').resolve_right (sub_pos.mpr (hθ1 1)).ne'
    have hc2 : c 2 = 0 := by
      rw [hc1, zero_mul, zero_add] at h2'
      exact (mul_eq_zero.mp h2').resolve_right (sub_pos.mpr (hθ1 2)).ne'
    intro j; fin_cases j <;> assumption

end PlanarTriangleFacet

/-! ### 4. Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def unitBoxRows : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

private def unitBoxRhs : Fin 4 → ℝ := fun _ ↦ 1

/-- Positive witness on `Fin 2 → ℝ`: the closed square `[-1, 1]²` is a planar quadrilateral. -/
theorem exists_isPlanarQuad_fin_two : ∃ K : Set (Fin 2 → ℝ), IsPlanarQuad K := by
  refine ⟨halfspaceInter unitBoxRows unitBoxRhs, ?_, unitBoxRows, unitBoxRhs, ?_, rfl⟩
  · refine Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mpr ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := mem_halfspaceInter_iff.mp hx 0; have h1 := mem_halfspaceInter_iff.mp hx 1
    have h2 := mem_halfspaceInter_iff.mp hx 2; have h3 := mem_halfspaceInter_iff.mp hx 3
    simp only [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    intro j; match j with
    | 0 => rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    | 1 => rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · refine isIrredundantHalfspaceRep_iff.mpr ⟨fun i h0 ↦ ?_, ⟨0, fun i ↦ by
        fin_cases i <;> norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two]⟩,
      fun i ↦ ?_⟩
    · fin_cases i
      · have := congrFun h0 0; norm_num [unitBoxRows] at this
      · have := congrFun h0 1; norm_num [unitBoxRows] at this
      · have := congrFun h0 0; norm_num [unitBoxRows] at this
      · have := congrFun h0 1; norm_num [unitBoxRows] at this
    · fin_cases i
      · refine ⟨![1, 0], by norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
            norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two]⟩
      · refine ⟨![0, 1], by norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
            norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two]⟩
      · refine ⟨![-1, 0], by norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
            norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two]⟩
      · refine ⟨![0, -1], by norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
            norm_num [unitBoxRows, unitBoxRhs, dotProduct, Fin.sum_univ_two]⟩

/-- Negative witness on `Fin 2 → ℝ`: `Set.univ` is unbounded and therefore not a planar
quadrilateral. -/
theorem exists_not_isPlanarQuad_fin_two : ∃ K : Set (Fin 2 → ℝ), ¬ IsPlanarQuad K := by
  refine ⟨Set.univ, fun h ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mp h.isBounded
  have hmem : (![max R 0 + 1, 0] : Fin 2 → ℝ) ∈ Metric.closedBall 0 R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h0 : ‖(max R 0 + 1 : ℝ)‖ ≤ R :=
    (norm_le_pi_norm (![max R 0 + 1, 0] : Fin 2 → ℝ) 0).trans hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h0; linarith [le_max_left R 0]

/-- Positive witness on `Fin 2 → ℝ`: there exist a quadrilateral and cyclic vertices satisfying
`IsOrderedPlanarQuad`. -/
theorem exists_isOrderedPlanarQuad_fin_two :
    ∃ (K : Set (Fin 2 → ℝ)) (r : Fin 4 → Fin 2 → ℝ), IsOrderedPlanarQuad K r := by
  obtain ⟨K, hK⟩ := exists_isPlanarQuad_fin_two
  obtain ⟨r, hr⟩ := hK.exists_isOrderedPlanarQuad
  exact ⟨K, r, hr⟩

/-- Negative witness on `Fin 2 → ℝ`: `Set.univ` fails `IsOrderedPlanarQuad` for every vertex
family. -/
theorem exists_not_isOrderedPlanarQuad_fin_two :
    ∃ (K : Set (Fin 2 → ℝ)) (r : Fin 4 → Fin 2 → ℝ), ¬ IsOrderedPlanarQuad K r := by
  obtain ⟨K, hnot⟩ := exists_not_isPlanarQuad_fin_two
  exact ⟨K, ![0, ![1, 0], ![1, 1], ![0, 1]], fun h ↦ hnot h.isPlanarQuad⟩

/-- Positive witness on `Fin 2 → ℝ`: the edge midpoints of `[-1, 1]²` satisfy
`HasAlternatingQuadRatio` with `t = 1`. -/
theorem exists_hasAlternatingQuadRatio_fin_two :
    ∃ r w : Fin 4 → Fin 2 → ℝ, HasAlternatingQuadRatio r w := by
  let r : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]]
  let w : Fin 4 → Fin 2 → ℝ := ![![0, -1], ![1, 0], ![0, 1], ![-1, 0]]
  refine ⟨r, w, ?_⟩
  rw [hasAlternatingQuadRatio_iff_of_openSegment_weights (θ := fun _ ↦ (1 / 2 : ℝ))]
  · norm_num
  · intro i; fin_cases i <;> intro h
    · have := congrFun h 0; norm_num [r] at this
    · have := congrFun h 1; norm_num [r] at this
    · have := congrFun h 0; norm_num [r] at this
    · have := congrFun h 1; norm_num [r] at this
  · intro i; norm_num
  · intro i; fin_cases i <;> ext j <;> fin_cases j <;> norm_num [r, w]

/-- Negative witness on `Fin 2 → ℝ`: breaking edge-ratio symmetry on `[-1, 1]²` refutes
`HasAlternatingQuadRatio`. -/
theorem exists_not_hasAlternatingQuadRatio_fin_two :
    ∃ r w : Fin 4 → Fin 2 → ℝ, ¬ HasAlternatingQuadRatio r w := by
  let r : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]]
  let w : Fin 4 → Fin 2 → ℝ := ![![0, -1], ![1, 1 / 2], ![0, 1], ![-1, 0]]
  refine ⟨r, w, ?_⟩
  rw [hasAlternatingQuadRatio_iff_of_openSegment_weights (θ := ![1 / 2, 3 / 4, 1 / 2, 1 / 2])]
  · norm_num
  · intro i; fin_cases i <;> intro h
    · have := congrFun h 0; norm_num [r] at this
    · have := congrFun h 1; norm_num [r] at this
    · have := congrFun h 0; norm_num [r] at this
    · have := congrFun h 1; norm_num [r] at this
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> ext j <;> fin_cases j <;> norm_num [r, w]

end Witnesses

end Optimization.LatticeFree
