module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity

/-!
# Symmetric Edge Polytopes of Simple Graphs

Convex-geometric and polyhedral theory of the **symmetric edge polytope**
$\mathcal{P}_G = \mathrm{conv}\{\pm(e_u - e_v) \mid \{u, v\} \in E(G)\} \subseteq \mathbb{R}^V$ of
a simple graph $G = (V, E(G))$, along with its Euclidean lattice realization in
`EuclideanSpace ℝ V`.

## Main declarations

- **Core API**: `SimpleGraph.symmetricEdgePolytope`, `symmetricEdgePolytope_def`,
  `symmetricEdgePolytope_eq_convexHull_symm`, `convex_symmetricEdgePolytope`,
  `single_sub_single_mem_symmetricEdgePolytope`, `symmetricEdgePolytope_mono`,
  `symmetricEdgePolytope_bot`, `zero_mem_symmetricEdgePolytope`, `neg_mem_symmetricEdgePolytope`,
  `neg_mem_symmetricEdgePolytope_iff`, `isPolytope_symmetricEdgePolytope`,
  `sum_apply_eq_zero_of_mem_symmetricEdgePolytope`,
  `sum_subset_le_one_of_mem_symmetricEdgePolytope`.
- **Vertices and dimension**: `SimpleGraph.extremePoints_symmetricEdgePolytope`,
  `ncard_extremePoints_symmetricEdgePolytope_le`, `ncard_extremePoints_symmetricEdgePolytope_eq`,
  `ncard_extremePoints_symmetricEdgePolytope_le_card_mul_pred`,
  `ncard_extremePoints_symmetricEdgePolytope_le_twelve`, `symmetricEdgeHyperplane`,
  `Connected.vectorSpan_symmetricEdgePolytope`, `Connected.affineDim_symmetricEdgePolytope`.
- **Complete graphs and $K_4$ facets (`[HJM, Proposition 3.5]`)**:
  `SimpleGraph.mem_symmetricEdgePolytope_top_iff`, `mem_symmetricEdgePolytope_top_fin_four_iff`,
  `affineDim_symmetricEdgePolytope_top_fin_four`, `finThreeEquivZeroSumFinFour`,
  `completeFourFacet`, `isFacet_completeFourFacet`,
  `isFacet_symmetricEdgePolytope_top_fin_four_iff`, `completeFourFacet_injective_on_proper`,
  `completeFourFacetEquiv`, `card_facets_symmetricEdgePolytope_top_fin_four`,
  `faceCount_symmetricEdgePolytope_top_fin_four_two`.
- **Euclidean realization and witnesses**: `SimpleGraph.euclideanSymmetricEdgePolytope`,
  `isPolytope_euclideanSymmetricEdgePolytope`, `isLatticePolytope_euclideanSymmetricEdgePolytope`,
  `zero_notMem_symmetricEdgePolytope_bot_fin_four`,
  `exists_nontrivial_zero_notMem_symmetricEdgePolytope`,
  `mem_symmetricEdgePolytope_top_fin_two_iff`, `affineDim_symmetricEdgePolytope_top_fin_two`,
  `extremePoints_symmetricEdgePolytope_top_fin_two`,
  `ncard_extremePoints_symmetricEdgePolytope_top_fin_two`,
  `faceCount_symmetricEdgePolytope_top_fin_two_zero`,
  `card_facets_symmetricEdgePolytope_top_fin_two`.
-/

@[expose] public section

open Set Finset

namespace SimpleGraph

/-! ### 1. Definition and Elementary Properties -/

section Basic

variable {V : Type*}

/-- The **symmetric edge polytope** of `G : SimpleGraph V` in `V → ℝ`, defined as
`convexHull ℝ { x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = e_u - e_v }`. -/
noncomputable def symmetricEdgePolytope (G : SimpleGraph V) : Set (V → ℝ) := by
  classical
  exact convexHull ℝ
    {x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)}

/-- Definitional expansion of `SimpleGraph.symmetricEdgePolytope`. -/
theorem symmetricEdgePolytope_def [DecidableEq V] (G : SimpleGraph V) :
    G.symmetricEdgePolytope = convexHull ℝ
      {x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)} := by
  classical
  simp only [symmetricEdgePolytope]; congr 1; ext x
  exact exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ by convert Iff.rfl

/-- Symmetric-pair form `conv { ±(e_u - e_v) | G.Adj u v }`. -/
theorem symmetricEdgePolytope_eq_convexHull_symm [DecidableEq V] (G : SimpleGraph V) :
    G.symmetricEdgePolytope = convexHull ℝ {x : V → ℝ | ∃ u v : V, G.Adj u v ∧
      (x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ) ∨
        x = Pi.single v (1 : ℝ) - Pi.single u (1 : ℝ))} := by
  rw [symmetricEdgePolytope_def]; congr 1; ext x; constructor
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, Or.inl rfl⟩
  · rintro ⟨u, v, huv, rfl | rfl⟩; exacts [⟨u, v, huv, rfl⟩, ⟨v, u, huv.symm, rfl⟩]

/-- Every symmetric edge polytope is convex over `ℝ`. -/
theorem convex_symmetricEdgePolytope (G : SimpleGraph V) : Convex ℝ G.symmetricEdgePolytope := by
  classical
  rw [symmetricEdgePolytope_def]; exact convex_convexHull ℝ _

/-- For every edge `G.Adj u v`, `e_u - e_v` belongs to `G.symmetricEdgePolytope`. -/
theorem single_sub_single_mem_symmetricEdgePolytope [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) :
    Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ) ∈ G.symmetricEdgePolytope := by
  rw [symmetricEdgePolytope_def]; exact subset_convexHull ℝ _ ⟨u, v, h, rfl⟩

/-- `SimpleGraph.symmetricEdgePolytope` is monotone under subgraph inclusion `G ≤ H`. -/
theorem symmetricEdgePolytope_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.symmetricEdgePolytope ⊆ H.symmetricEdgePolytope := by
  classical
  rw [symmetricEdgePolytope_def, symmetricEdgePolytope_def]
  exact convexHull_mono (by rintro _ ⟨u, v, huv, rfl⟩; exact ⟨u, v, h huv, rfl⟩)

/-- The symmetric edge polytope of the edgeless graph `⊥` is empty. -/
@[simp]
theorem symmetricEdgePolytope_bot : (⊥ : SimpleGraph V).symmetricEdgePolytope = ∅ := by
  classical
  rw [symmetricEdgePolytope_def, show {x : V → ℝ | ∃ u v : V, (⊥ : SimpleGraph V).Adj u v ∧
    x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)} = ∅ by ext; simp, convexHull_empty]

/-- Whenever `G` has at least one edge, `0 ∈ G.symmetricEdgePolytope`. -/
theorem zero_mem_symmetricEdgePolytope {G : SimpleGraph V} (hne : ∃ u v : V, G.Adj u v) :
    (0 : V → ℝ) ∈ G.symmetricEdgePolytope := by
  classical
  obtain ⟨u, v, huv⟩ := hne
  have hmid := (convex_symmetricEdgePolytope G) (single_sub_single_mem_symmetricEdgePolytope huv)
    (single_sub_single_mem_symmetricEdgePolytope huv.symm)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rwa [show (1 / 2 : ℝ) • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) +
      (1 / 2 : ℝ) • ((Pi.single v (1 : ℝ) : V → ℝ) - Pi.single u (1 : ℝ)) = 0 by
    ext w; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    ring] at hmid

/-- `G.symmetricEdgePolytope` is closed under negation (`x ∈ P_G → -x ∈ P_G`). -/
theorem neg_mem_symmetricEdgePolytope {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ G.symmetricEdgePolytope) : -x ∈ G.symmetricEdgePolytope := by
  classical
  rw [symmetricEdgePolytope_def] at hx ⊢
  refine convexHull_min (t := {y : V → ℝ | -y ∈ convexHull ℝ
    {z : V → ℝ | ∃ u v : V, G.Adj u v ∧ z = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)}})
    ?_ ?_ hx
  · rintro _ ⟨u, v, huv, rfl⟩; simp only [mem_ofPred_eq, neg_sub]
    exact subset_convexHull ℝ _ ⟨v, u, huv.symm, rfl⟩
  · intro a ha b hb s t hs ht hst
    have hneg : -(s • a + t • b) = s • (-a) + t • (-b) := by
      ext w; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [mem_ofPred_eq, hneg]; exact (convex_convexHull ℝ _) ha hb hs ht hst

/-- **Central symmetry**: `-x ∈ G.symmetricEdgePolytope ↔ x ∈ G.symmetricEdgePolytope`. -/
@[simp, grind =]
theorem neg_mem_symmetricEdgePolytope_iff {G : SimpleGraph V} {x : V → ℝ} :
    -x ∈ G.symmetricEdgePolytope ↔ x ∈ G.symmetricEdgePolytope :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_symmetricEdgePolytope h,
    neg_mem_symmetricEdgePolytope⟩

/-- On a finite vertex type `V`, `G.symmetricEdgePolytope` is a convex polytope. -/
theorem isPolytope_symmetricEdgePolytope [Finite V] (G : SimpleGraph V) :
    Convex.IsPolytope G.symmetricEdgePolytope := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (V → ℝ) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).image
      fun p ↦ Pi.single p.1 (1 : ℝ) - Pi.single p.2 (1 : ℝ)
  refine ⟨S, ?_⟩; rw [symmetricEdgePolytope_def]; congr 1; ext x
  refine ⟨fun hx ↦ ?_, fun ⟨u, v, huv, hxeq⟩ ↦ Finset.mem_coe.mpr <| Finset.mem_image.mpr
    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u,
      Finset.mem_univ v⟩, huv⟩, hxeq.symm⟩⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨⟨u, v⟩, hp, rfl⟩
  exact ⟨u, v, (Finset.mem_filter.mp hp).2, rfl⟩

/-- Every point `x ∈ G.symmetricEdgePolytope` lies in the zero-sum hyperplane `∑ v, x v = 0`. -/
theorem sum_apply_eq_zero_of_mem_symmetricEdgePolytope [Fintype V] {G : SimpleGraph V}
    {x : V → ℝ} (hx : x ∈ G.symmetricEdgePolytope) : ∑ v : V, x v = 0 := by
  classical
  rw [symmetricEdgePolytope_def] at hx
  refine convexHull_min (t := {y : V → ℝ | ∑ v : V, y v = 0}) ?_ ?_ hx
  · rintro _ ⟨u, v, _, rfl⟩; simp [Finset.sum_sub_distrib, Finset.sum_pi_single']
  · intro a ha b hb s t _ _ _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at ha hb ⊢; rw [ha, hb, mul_zero, mul_zero, add_zero]

/-- For every subset `S : Finset V` and every `x ∈ G.symmetricEdgePolytope`, `∑ v ∈ S, x v ≤ 1`. -/
theorem sum_subset_le_one_of_mem_symmetricEdgePolytope {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ G.symmetricEdgePolytope) (S : Finset V) : ∑ v ∈ S, x v ≤ 1 := by
  classical
  rw [symmetricEdgePolytope_def] at hx
  refine convexHull_min (t := {y : V → ℝ | ∑ v ∈ S, y v ≤ 1}) ?_ ?_ hx
  · rintro _ ⟨u, v, _, rfl⟩; simp only [Set.mem_ofPred_eq, Pi.sub_apply, Finset.sum_sub_distrib,
      Finset.sum_pi_single']; split_ifs <;> norm_num
  · intro a ha b hb s t _ _ _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at ha hb ⊢; nlinarith

end Basic

/-! ### 2. Extreme Points, Vertex Bounds, and Affine Dimension -/

section VerticesAndDim

private lemma single_sub_single_inj_of_ne {V : Type*} [DecidableEq V] {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (heq : (Pi.single u₁ (1 : ℝ) : V → ℝ) -
      Pi.single v₁ (1 : ℝ) = Pi.single u₂ (1 : ℝ) - Pi.single v₂ (1 : ℝ)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hu := congrFun heq u₁; have hv := congrFun heq v₁
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₁.symm,
    Pi.single_eq_of_ne h₁, sub_zero, zero_sub] at hu hv
  have hu' : u₁ = u₂ := by
    by_contra hne; rcases eq_or_ne v₂ u₁ with rfl | hne2
    · simp only [Pi.single_eq_of_ne hne, Pi.single_eq_same] at hu; norm_num at hu
    · simp only [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne2.symm] at hu; norm_num at hu
  subst hu'; exact ⟨rfl, by_contra fun hne ↦ by
    simp only [Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne hne, sub_zero] at hv; norm_num at hv⟩

private lemma coord_and_neg_coord_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {z : V → ℝ} (hz : z ∈ G.symmetricEdgePolytope) (u v : V) : z u ≤ 1 ∧ -z v ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  refine ⟨by simpa using sum_subset_le_one_of_mem_symmetricEdgePolytope hz {u}, ?_⟩
  have hsum := sum_apply_eq_zero_of_mem_symmetricEdgePolytope hz
  have hcomp : ∑ w ∈ ({v} : Finset V)ᶜ, z w = -z v := by
    have := Finset.sum_add_sum_compl ({v} : Finset V) z; simp only [Finset.sum_singleton] at this
    linarith
  simpa [hcomp] using sum_subset_le_one_of_mem_symmetricEdgePolytope hz ({v} : Finset V)ᶜ

/-- **Exact vertex classification**: for any finite simple graph `G`, the extreme points of
`G.symmetricEdgePolytope` are precisely the incidence differences `e_u - e_v` (`G.Adj u v`). -/
theorem extremePoints_symmetricEdgePolytope {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) : G.symmetricEdgePolytope.extremePoints ℝ =
      {x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)} := by
  have := Fintype.ofFinite V; refine Subset.antisymm ?_ ?_
  · rw [symmetricEdgePolytope_def]; exact extremePoints_convexHull_subset
  rintro _ ⟨u, v, huv, rfl⟩
  refine exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr ?_)
  have hmem := single_sub_single_mem_symmetricEdgePolytope huv
  let l : StrongDual ℝ (V → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  have hlx : l ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) = 2 := by
    simp only [l, sub_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne huv.ne, Pi.single_eq_of_ne huv.ne.symm]; norm_num
  intro _; refine ⟨l, ?_⟩; ext y; refine ⟨fun hy ↦ ⟨hy ▸ hmem, fun z hz ↦ ?_⟩, fun ⟨hyG, hmax⟩ ↦ ?_⟩
  · obtain ⟨hzu, hzv⟩ := coord_and_neg_coord_le_one hz u v; rw [mem_singleton_iff.mp hy]
    change z u - z v ≤ l ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)); rw [hlx]; linarith
  · rw [mem_singleton_iff]; ext k
    have h2 : 2 ≤ y u - y v := by simpa [l, hlx] using hmax _ hmem
    obtain ⟨hyu, hyv⟩ := coord_and_neg_coord_le_one hyG u v
    have hyu_eq : y u = 1 := by linarith
    have hyv_eq : y v = -1 := by linarith
    by_cases hku : k = u; · subst hku; simp [hyu_eq, huv.ne]
    · by_cases hkv : k = v; · subst hkv; simp [hyv_eq, huv.ne.symm]
      · have hle0 : y k ≤ 0 := by
          have := sum_subset_le_one_of_mem_symmetricEdgePolytope hyG {u, k}
          rw [Finset.sum_pair (Ne.symm hku), hyu_eq] at this; linarith
        have hge0 : 0 ≤ y k := by
          have hsum := sum_apply_eq_zero_of_mem_symmetricEdgePolytope hyG
          have hcomp : ∑ w ∈ ({v, k} : Finset V)ᶜ, y w = -(y v + y k) := by
            have := Finset.sum_add_sum_compl ({v, k} : Finset V) y
            rw [Finset.sum_pair (Ne.symm hkv)] at this; linarith
          have hsub := sum_subset_le_one_of_mem_symmetricEdgePolytope hyG ({v, k} : Finset V)ᶜ
          rw [hcomp, hyv_eq] at hsub; linarith
        simp [le_antisymm hle0 hge0, hku, hkv]

/-- Upper bound on the number of vertices of `G.symmetricEdgePolytope`: at most `2 * |E(G)|`. -/
theorem ncard_extremePoints_symmetricEdgePolytope_le {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (G.symmetricEdgePolytope.extremePoints ℝ).ncard ≤ 2 * G.edgeFinset.card := by
  classical
  let f : G.edgeFinset × Bool → (V → ℝ)
    | (e, false) => Pi.single (Quot.out e.1).1 (1 : ℝ) - Pi.single (Quot.out e.1).2 (1 : ℝ)
    | (e, true) => Pi.single (Quot.out e.1).2 (1 : ℝ) - Pi.single (Quot.out e.1).1 (1 : ℝ)
  have hsub : G.symmetricEdgePolytope.extremePoints ℝ ⊆ Set.range f := by
    intro x hx; rw [symmetricEdgePolytope_def] at hx
    obtain ⟨u, v, huv, rfl⟩ := extremePoints_convexHull_subset hx
    let e : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
    rcases Sym2.eq_iff.mp (Quot.out_eq e.1 : s((Quot.out e.1).1, (Quot.out e.1).2) = s(u, v)) with
      ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : (Quot.out e.1).1 = u := hu; have hv' : (Quot.out e.1).2 = v := hv
      exact ⟨(e, false), by dsimp only [f]; rw [hu', hv']⟩
    · have hu' : (Quot.out e.1).1 = v := hu; have hv' : (Quot.out e.1).2 = u := hv
      exact ⟨(e, true), by dsimp only [f]; rw [hu', hv']⟩
  have hle : (Set.range f).ncard ≤ Fintype.card (G.edgeFinset × Bool) := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  calc (G.symmetricEdgePolytope.extremePoints ℝ).ncard ≤ (Set.range f).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Fintype.card (G.edgeFinset × Bool) := hle
    _ = 2 * G.edgeFinset.card := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]

/-- Exact vertex count of `G.symmetricEdgePolytope`: `2 * G.edgeFinset.card`. -/
theorem ncard_extremePoints_symmetricEdgePolytope_eq {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.symmetricEdgePolytope.extremePoints ℝ).ncard = 2 * G.edgeFinset.card := by
  classical
  have := Fintype.ofFinite V; rw [extremePoints_symmetricEdgePolytope]
  let f : G.Dart → (V → ℝ) := fun d ↦ Pi.single d.fst (1 : ℝ) - Pi.single d.snd (1 : ℝ)
  have hrange : Set.range f =
      {x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)} := by
    ext x; exact ⟨fun ⟨d, hd⟩ ↦ ⟨d.fst, d.snd, d.adj, hd.symm⟩,
      fun ⟨u, v, huv, hx⟩ ↦ ⟨⟨(u, v), huv⟩, hx.symm⟩⟩
  have hinj : Function.Injective f := fun d₁ d₂ h ↦ by
    obtain ⟨h1, h2⟩ := single_sub_single_inj_of_ne d₁.fst_ne_snd d₂.fst_ne_snd h
    exact Dart.ext _ _ (Prod.ext h1 h2)
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  convert G.dart_card_eq_twice_card_edges

/-- Quadratic vertex-count bound:
`(G.symmetricEdgePolytope.extremePoints ℝ).ncard ≤ Fintype.card V * (Fintype.card V - 1)`. -/
theorem ncard_extremePoints_symmetricEdgePolytope_le_card_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.symmetricEdgePolytope.extremePoints ℝ).ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  have h1 := ncard_extremePoints_symmetricEdgePolytope_le G
  have h2 := G.card_edgeFinset_le_card_choose_two
  have h3 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]
  omega

/-- On any `4`-vertex graph, `G.symmetricEdgePolytope` has at most `12` vertices. -/
theorem ncard_extremePoints_symmetricEdgePolytope_le_twelve {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 4) (G : SimpleGraph V) :
    (G.symmetricEdgePolytope.extremePoints ℝ).ncard ≤ 12 := by
  have h := ncard_extremePoints_symmetricEdgePolytope_le_card_mul_pred G; rw [hcard] at h; exact h

/-- The zero-sum hyperplane `{x : V → ℝ | ∑ v, x v = 0}` as a `Submodule ℝ (V → ℝ)`. -/
noncomputable def symmetricEdgeHyperplane (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) :=
  LinearMap.ker
    ({  toFun := fun x : V → ℝ ↦ ∑ v : V, x v
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum, smul_eq_mul] } : (V → ℝ) →ₗ[ℝ] ℝ)

/-- Membership characterization for `SimpleGraph.symmetricEdgeHyperplane`. -/
@[simp, grind =]
theorem mem_symmetricEdgeHyperplane_iff {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ symmetricEdgeHyperplane V ↔ ∑ v : V, x v = 0 := Iff.rfl

private lemma single_sub_single_mem_vectorSpan_of_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h0 : (0 : V → ℝ) ∈ G.symmetricEdgePolytope) :
    (Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ) ∈
      vectorSpan ℝ G.symmetricEdgePolytope := by
  induction p with
  | nil => rw [sub_self]; exact (vectorSpan ℝ G.symmetricEdgePolytope).zero_mem
  | @cons a b c hab _ ih =>
    have hstep : (Pi.single a (1 : ℝ) : V → ℝ) - Pi.single b (1 : ℝ) ∈
        vectorSpan ℝ G.symmetricEdgePolytope := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ
        (single_sub_single_mem_symmetricEdgePolytope hab) h0
    rw [show (Pi.single a (1 : ℝ) : V → ℝ) - Pi.single c (1 : ℝ) =
        ((Pi.single a (1 : ℝ) : V → ℝ) - Pi.single b (1 : ℝ)) +
          ((Pi.single b (1 : ℝ) : V → ℝ) - Pi.single c (1 : ℝ)) by
      ext w; simp only [Pi.add_apply, Pi.sub_apply]; ring]
    exact (vectorSpan ℝ G.symmetricEdgePolytope).add_mem hstep ih

/-- For any finite connected graph `G`, the direction of the affine span of
`G.symmetricEdgePolytope` is `symmetricEdgeHyperplane V`. -/
theorem Connected.vectorSpan_symmetricEdgePolytope {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : vectorSpan ℝ G.symmetricEdgePolytope = symmetricEdgeHyperplane V := by
  classical
  have : Nonempty V := hconn.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro hadj; exact hadj.ne (Subsingleton.elim u v)
    rw [hbot, symmetricEdgePolytope_bot, vectorSpan_empty, eq_comm, Submodule.eq_bot_iff]
    intro x hx; ext v; obtain ⟨u⟩ := ‹Nonempty V›; have hx0 := mem_symmetricEdgeHyperplane_iff.mp hx
    rw [show (Finset.univ : Finset V) = {u} by ext w; simp [Subsingleton.elim w u],
      Finset.sum_singleton] at hx0; rw [Subsingleton.elim v u, hx0, Pi.zero_apply]
  · obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V; obtain ⟨w₀⟩ := hconn.preconnected v₀ v₁
    have hedge : ∃ a b : V, G.Adj a b := by
      cases w₀ with | nil => exact absurd rfl hne | @cons _ b _ hab _ => exact ⟨_, b, hab⟩
    have h0 := zero_mem_symmetricEdgePolytope hedge; refine le_antisymm ?_ fun x hx ↦ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, mem_symmetricEdgeHyperplane_iff]; simp only [vsub_eq_sub, Pi.sub_apply,
        Finset.sum_sub_distrib, sum_apply_eq_zero_of_mem_symmetricEdgePolytope ha,
        sum_apply_eq_zero_of_mem_symmetricEdgePolytope hb, sub_self]
    · have hxsum := mem_symmetricEdgeHyperplane_iff.mp hx
      have hx_eq : x = ∑ v : V, x v • ((Pi.single v (1 : ℝ) : V → ℝ) - Pi.single v₀ (1 : ℝ)) := by
        ext w; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib]
        have h1 : (∑ v : V, x v * (Pi.single v (1 : ℝ) : V → ℝ) w) = x w := by
          rw [show (∑ v : V, x v * (Pi.single v (1 : ℝ) : V → ℝ) w) =
              ∑ v : V, (if v = w then x w else 0) from Finset.sum_congr rfl fun v _ ↦ by
            by_cases hvw : v = w <;> simp [hvw, Ne.symm]]
          simp
        rw [h1, show (∑ v : V, x v * (Pi.single v₀ (1 : ℝ) : V → ℝ) w) = 0 by
          rw [← Finset.sum_mul, hxsum, zero_mul], sub_zero]
      rw [hx_eq]; exact (vectorSpan ℝ G.symmetricEdgePolytope).sum_mem fun v _ ↦
        (vectorSpan ℝ G.symmetricEdgePolytope).smul_mem (x v)
          (single_sub_single_mem_vectorSpan_of_walk (hconn v v₀).some h0)

/-- For any finite connected graph `G`, `Convex.affineDim G.symmetricEdgePolytope = |V| - 1`. -/
theorem Connected.affineDim_symmetricEdgePolytope {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : Convex.affineDim G.symmetricEdgePolytope = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let sumLin : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ v : V, x v
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum, smul_eq_mul] }
  rw [Convex.affineDim_def, hconn.vectorSpan_symmetricEdgePolytope,
    show symmetricEdgeHyperplane V = LinearMap.ker sumLin from by
      ext x; rw [mem_symmetricEdgeHyperplane_iff, LinearMap.mem_ker]; rfl]
  have hne : sumLin ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; have hv := LinearMap.congr_fun h0 (Pi.single v₀ (1 : ℝ))
    simp [sumLin] at hv
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hne; rw [Module.finrank_pi] at hker; omega

end VerticesAndDim

/-! ### 3. Complete-Graph H-Representation -/

section CompleteHRep

/-- **H-representation of the symmetric edge polytope of `K_V`**: on any finite nontrivial type `V`,
`x ∈ P_{K_V}` iff `∑ v, x v = 0` and `∑ v ∈ S, x v ≤ 1` for every nonempty proper subset `S ⊊ V`. -/
theorem mem_symmetricEdgePolytope_top_iff {V : Type*} [Fintype V] [Nontrivial V] {x : V → ℝ} :
    x ∈ (⊤ : SimpleGraph V).symmetricEdgePolytope ↔
      (∑ v : V, x v = 0) ∧
        ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∑ v ∈ S, x v ≤ 1 := by
  classical
  refine ⟨fun hx ↦ ⟨sum_apply_eq_zero_of_mem_symmetricEdgePolytope hx,
      fun S _ _ ↦ sum_subset_le_one_of_mem_symmetricEdgePolytope hx S⟩, fun ⟨hsum, hS⟩ ↦ ?_⟩
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  have h0 := zero_mem_symmetricEdgePolytope (G := (⊤ : SimpleGraph V)) ⟨u₀, v₀, huv₀⟩
  let Spos : Finset V := Finset.univ.filter fun v ↦ 0 < x v
  let Sneg : Finset V := Finset.univ.filter fun v ↦ x v < 0
  by_cases hpos_empty : Spos = ∅
  · have hx_le0 : ∀ v : V, x v ≤ 0 := fun v ↦ by
      by_contra hgt; push Not at hgt
      exact Finset.notMem_empty v (hpos_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩)
    have hx0 : x = 0 := by
      ext v; by_contra hv0; have hlt := Finset.sum_lt_sum (fun w _ ↦ hx_le0 w)
        ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hx_le0 v) hv0⟩; simp [hsum] at hlt
    rwa [hx0]
  · have hpos_ne := Finset.nonempty_iff_ne_empty.mpr hpos_empty
    let M : ℝ := ∑ i ∈ Spos, x i
    have hM_pos : 0 < M := Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) hpos_ne
    have hM_le1 : M ≤ 1 := hS Spos hpos_ne fun huniv ↦ by
      have hall : ∀ v : V, 0 < x v := fun v ↦
        (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v : v ∈ Spos)).2
      linarith [Finset.sum_pos (fun v _ ↦ hall v) Finset.univ_nonempty]
    have hsum_neg : ∑ j ∈ Sneg, (-x j) = M := by
      have hsneg : ∑ v ∈ Sposᶜ, x v = ∑ v ∈ Sneg, x v := (Finset.sum_subset
        (fun v hv ↦ Finset.mem_compl.mpr fun h ↦ by
          linarith [(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp h).2])
        fun v hv hn ↦ le_antisymm (not_lt.mp fun hlt ↦ Finset.mem_compl.mp hv
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩))
          (not_lt.mp fun hlt ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩))).symm
      have hadd := Finset.sum_add_sum_compl Spos x; rw [hsum, hsneg] at hadd
      have hneg : ∑ j ∈ Sneg, (-x j) = -∑ j ∈ Sneg, x j := by rw [Finset.sum_neg_distrib]
      dsimp [M]; linarith
    let P := Spos ×ˢ Sneg; let w : V × V → ℝ := fun p ↦ x p.1 * (-x p.2) / M
    let vec : V × V → (V → ℝ) := fun p ↦ Pi.single p.1 (1 : ℝ) - Pi.single p.2 (1 : ℝ)
    have hrow : ∀ i ∈ Spos, ∑ j ∈ Sneg, w (i, j) = x i := fun i _ ↦ by
      have : ∑ j ∈ Sneg, w (i, j) = x i * (∑ j ∈ Sneg, -x j) / M := by
        rw [Finset.mul_sum, Finset.sum_div]
      rw [this, hsum_neg, mul_div_cancel_right₀ _ hM_pos.ne']
    have hcol : ∀ j ∈ Sneg, ∑ i ∈ Spos, w (i, j) = -x j := fun j _ ↦ by
      have : ∑ i ∈ Spos, w (i, j) = (∑ i ∈ Spos, x i) * (-x j) / M := by
        rw [Finset.sum_mul, Finset.sum_div]
      rw [this, show ∑ i ∈ Spos, x i = M from rfl, mul_comm M (-x j),
        mul_div_cancel_right₀ _ hM_pos.ne']
    have hw_nn : ∀ p ∈ P, 0 ≤ w p := fun ⟨i, j⟩ hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      exact div_nonneg (mul_nonneg (Finset.mem_filter.mp hi).2.le
        (neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le)) hM_pos.le
    have hw_sum : ∑ p ∈ P, w p = M := by rw [Finset.sum_product, Finset.sum_congr rfl hrow]
    have hmem_vec : ∀ p ∈ P, vec p ∈ (⊤ : SimpleGraph V).symmetricEdgePolytope := fun ⟨i, j⟩ hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      exact single_sub_single_mem_symmetricEdgePolytope (fun h ↦ by
        rw [h] at hi; linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
    have hx_eq : ∑ p ∈ P, w p • vec p = x := by
      ext k; rw [Finset.sum_apply, Finset.sum_product]
      simp only [Pi.smul_apply, smul_eq_mul, vec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ Spos, ∑ j ∈ Sneg, w (i, j) * (Pi.single i (1 : ℝ) : V → ℝ) k =
          if 0 < x k then x k else 0 := by
        rw [show ∑ i ∈ Spos, ∑ j ∈ Sneg, w (i, j) * (Pi.single i (1 : ℝ) : V → ℝ) k =
            ∑ i ∈ Spos, (if i = k then x k else 0) from Finset.sum_congr rfl fun i hi ↦ by
          by_cases hik : i = k
          · subst hik; simp [Pi.single_eq_same, hrow i hi]
          · simp [hik]]
        simp [Spos]
      have h2 : ∑ i ∈ Spos, ∑ j ∈ Sneg, w (i, j) * (Pi.single j (1 : ℝ) : V → ℝ) k =
          if x k < 0 then -x k else 0 := by
        rw [Finset.sum_comm, show ∑ j ∈ Sneg, ∑ i ∈ Spos,
            w (i, j) * (Pi.single j (1 : ℝ) : V → ℝ) k =
            ∑ j ∈ Sneg, (if j = k then -x k else 0) from Finset.sum_congr rfl fun j hj ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [Pi.single_eq_same, hcol j hj]
          · simp [hjk]]
        simp [Sneg]
      rw [h1, h2]; rcases lt_trichotomy 0 (x k) with hk | hk | hk
      · simp [hk, not_lt.mpr hk.le]
      · simp [← hk]
      · simp [not_lt.mpr hk.le, hk]
    rw [← hx_eq]; by_cases hM1 : M = 1
    · exact (convex_symmetricEdgePolytope (⊤ : SimpleGraph V)).sum_mem hw_nn (by rw [hw_sum, hM1])
        hmem_vec
    · have hcomb : ∑ p ∈ P, (w p / M) • vec p ∈ (⊤ : SimpleGraph V).symmetricEdgePolytope :=
        (convex_symmetricEdgePolytope (⊤ : SimpleGraph V)).sum_mem
          (fun p hp ↦ div_nonneg (hw_nn p hp) hM_pos.le)
          (by rw [← Finset.sum_div, hw_sum, div_self hM_pos.ne']) hmem_vec
      rw [← show (1 - M) • (0 : V → ℝ) + M • (∑ p ∈ P, (w p / M) • vec p) =
          ∑ p ∈ P, w p • vec p by
        rw [smul_zero, zero_add, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hM_pos.ne']]
      exact (convex_symmetricEdgePolytope (⊤ : SimpleGraph V)) h0 hcomb (sub_nonneg.mpr hM_le1)
        hM_pos.le (sub_add_cancel 1 M)

/-- **H-representation of $\mathcal{P}_{K_4}$**: `x ∈ P_{K_4}` iff `∑ i, x i = 0` and
`∑ i ∈ S, x i ≤ 1` for every nonempty proper subset `S ⊊ Fin 4`. -/
theorem mem_symmetricEdgePolytope_top_fin_four_iff {x : Fin 4 → ℝ} :
    x ∈ (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope ↔
      (∑ i : Fin 4, x i = 0) ∧
        ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≤ 1 :=
  mem_symmetricEdgePolytope_top_iff

/-- The symmetric edge polytope of `K_4` has affine dimension `3`. -/
theorem affineDim_symmetricEdgePolytope_top_fin_four :
    Convex.affineDim ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) = 3 := by
  simpa using (connected_top (V := Fin 4)).affineDim_symmetricEdgePolytope

end CompleteHRep

/-! ### 4. Facet Classification and Facet Count of $\mathcal{P}_{K_4}$ -/

section CompleteFourFacets

/-- Explicit linear equivalence `(Fin 3 → ℝ) ≃ₗ[ℝ] symmetricEdgeHyperplane (Fin 4)` identifying
`ℝ^3` with the zero-sum hyperplane `{x : Fin 4 → ℝ // ∑ i, x i = 0}`. -/
noncomputable def finThreeEquivZeroSumFinFour :
    (Fin 3 → ℝ) ≃ₗ[ℝ] symmetricEdgeHyperplane (Fin 4) where
  toFun y := ⟨fun j ↦ match j with | 0 => y 0 | 1 => y 1 | 2 => y 2 | 3 => -(y 0 + y 1 + y 2),
    mem_symmetricEdgeHyperplane_iff.mpr (by rw [Fin.sum_univ_four]; simp)⟩
  invFun x i := x.1 i.castSucc
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv x := Subtype.ext <| by
    ext j; fin_cases j
    · rfl
    · rfl
    · rfl
    · have hx := mem_symmetricEdgeHyperplane_iff.mp x.2
      rw [Fin.sum_univ_four] at hx; dsimp; linarith
  map_add' y₁ y₂ := Subtype.ext <| by ext j; fin_cases j <;> [rfl; rfl; rfl; (dsimp; ring)]
  map_smul' c y := Subtype.ext <| by ext j; fin_cases j <;> [rfl; rfl; rfl; (dsimp; ring)]

@[simp]
theorem finThreeEquivZeroSumFinFour_apply (y : Fin 3 → ℝ) :
    (finThreeEquivZeroSumFinFour y).1 =
      fun j ↦ match j with | 0 => y 0 | 1 => y 1 | 2 => y 2 | 3 => -(y 0 + y 1 + y 2) := rfl

@[simp]
theorem finThreeEquivZeroSumFinFour_symm_apply (x : symmetricEdgeHyperplane (Fin 4)) (i : Fin 3) :
    finThreeEquivZeroSumFinFour.symm x i = x.1 i.castSucc := rfl

private noncomputable def embedThreeToFour : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((symmetricEdgeHyperplane (Fin 4)).subtype.comp finThreeEquivZeroSumFinFour.toLinearMap)

private noncomputable def projFourToThree : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i ↦ x i.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma projFourToThree_embedThreeToFour (y : Fin 3 → ℝ) :
    projFourToThree (embedThreeToFour y) = y := by
  ext i; fin_cases i <;> simp [projFourToThree, embedThreeToFour]

private lemma sum_embedThreeToFour (y : Fin 3 → ℝ) : ∑ j : Fin 4, embedThreeToFour y j = 0 :=
  mem_symmetricEdgeHyperplane_iff.mp (finThreeEquivZeroSumFinFour y).2

private lemma embedThreeToFour_projFourToThree {x : Fin 4 → ℝ} (hx : ∑ j : Fin 4, x j = 0) :
    embedThreeToFour (projFourToThree x) = x :=
  congrArg Subtype.val
    (finThreeEquivZeroSumFinFour.apply_symm_apply ⟨x, mem_symmetricEdgeHyperplane_iff.mpr hx⟩)

section RetractionTransport

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma isFace_image_of_retraction (i : E₁ →L[ℝ] E₂) (r : E₂ →L[ℝ] E₁)
    (hri : ∀ y : E₁, r (i y) = y) {Q F : Set E₁} :
    Convex.IsFace (i '' Q) (i '' F) ↔ Convex.IsFace Q F := by
  have hinj : Function.Injective i := fun _ _ h ↦ by simpa [hri] using congrArg r h
  refine ⟨fun hG ⟨y₀, hy₀⟩ ↦ ?_, fun hF ⟨_, y₀, hy₀, rfl⟩ ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hG ⟨i y₀, ⟨y₀, hy₀, rfl⟩⟩; refine ⟨l.comp i, ?_⟩; ext y
    rw [← hinj.mem_set_image, hl]
    simp only [mem_ofPred_eq, ContinuousLinearMap.coe_comp, Function.comp_apply, hinj.mem_set_image]
    exact and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ h (i y') ⟨y', hy', rfl⟩,
      fun h _ ⟨y', hy', hz'⟩ ↦ hz' ▸ h y' hy'⟩
  · obtain ⟨l, hl⟩ := hF ⟨y₀, hy₀⟩; refine ⟨l.comp r, ?_⟩; ext z
    simp only [mem_ofPred_eq, ContinuousLinearMap.coe_comp, Function.comp_apply]
    refine ⟨fun ⟨y, hyF, hzy⟩ ↦ ?_, fun ⟨⟨y, hyQ, hzy⟩, hmax⟩ ↦ ?_⟩
    · subst hzy; rw [hl] at hyF
      exact ⟨⟨y, hyF.1, rfl⟩, fun _ ⟨y', hyQ', hz'⟩ ↦ hz' ▸ by simpa [hri] using hyF.2 y' hyQ'⟩
    · subst hzy; refine ⟨y, ?_, rfl⟩; rw [hl]
      exact ⟨hyQ, fun y' hyQ' ↦ by simpa [hri] using hmax (i y') ⟨y', hyQ', rfl⟩⟩

private lemma affineDim_image_of_retraction (i : E₁ →L[ℝ] E₂) (r : E₂ →L[ℝ] E₁)
    (hri : ∀ y : E₁, r (i y) = y) (A : Set E₁) :
    Convex.affineDim (i '' A) = Convex.affineDim A := by
  have hinj : Function.Injective i.toLinearMap := fun _ _ h ↦ by simpa [hri] using congrArg r h
  rw [Convex.affineDim_def, Convex.affineDim_def,
    show vectorSpan ℝ (i '' A) = (vectorSpan ℝ A).map i.toLinearMap from by
      simpa using (i.toAffineMap.map_vectorSpan (s := A)).symm]
  let e : E₁ ≃ₗ[ℝ] LinearMap.range i.toLinearMap := LinearEquiv.ofInjective i.toLinearMap hinj
  rw [show (vectorSpan ℝ A).map i.toLinearMap =
      ((vectorSpan ℝ A).map e.toLinearMap).map (LinearMap.range i.toLinearMap).subtype by
    rw [← Submodule.map_comp]; rfl, Submodule.finrank_map_subtype_eq, e.finrank_map_eq]

private lemma isFacet_image_of_retraction (i : E₁ →L[ℝ] E₂) (r : E₂ →L[ℝ] E₁)
    (hri : ∀ y : E₁, r (i y) = y) {Q F : Set E₁} :
    Convex.IsFacet (i '' Q) (i '' F) ↔ Convex.IsFacet Q F := by
  have hinj : Function.Injective i := fun _ _ h ↦ by simpa [hri] using congrArg r h
  rw [Convex.isFacet_iff, Convex.isFacet_iff, isFace_image_of_retraction i r hri,
    Set.image_nonempty, hinj.image_injective.ne_iff, affineDim_image_of_retraction i r hri,
    affineDim_image_of_retraction i r hri]

end RetractionTransport

private def clmSubConst {P : Type*} (f : StrongDual ℝ (P → ℝ)) (c : ℝ) : (P → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := f x - c; linear := f.toLinearMap
  map_vadd' _ _ := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.sub continuous_const

private lemma isFace_hyperplane_slice {P : Type*} {Q : Set (P → ℝ)}
    (f : StrongDual ℝ (P → ℝ)) (c : ℝ) (hle : ∀ x ∈ Q, f x ≤ c) :
    Convex.IsFace Q {x ∈ Q | f x = c} := fun ⟨x₀, hx₀Q, hx₀eq⟩ ↦
  ⟨f, by ext x; exact and_congr_right fun hxQ ↦
    ⟨fun hfx y hyQ ↦ hfx ▸ hle y hyQ, fun hmax ↦ le_antisymm (hle x hxQ) (hx₀eq ▸ hmax x₀ hx₀Q)⟩⟩

private lemma exists_tight_defining {P ι : Type*} [Finite ι]
    (g : ι → (P → ℝ) →ᴬ[ℝ] ℝ) {Q F : Set (P → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hF : Convex.IsFacet Q F) : ∃ i, ∀ y ∈ F, g i y = 0 := by
  have htight := Convex.isFace_eq_inter_tight_defining g hQ hF.1 hF.2.1
  by_contra hnone; push Not at hnone; apply hF.2.2.1; rw [htight]; ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun i hi ↦ ?_⟩⟩
  obtain ⟨y, hyF, hyne⟩ := hnone i; exact absurd (hi y hyF) hyne

private lemma isFacet_of_slice_defining {P ι : Type*} [Fintype P] [Finite ι]
    (g : ι → (P → ℝ) →ᴬ[ℝ] ℝ) {Q : Set (P → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hQdim : Convex.affineDim Q = Fintype.card P) (f : StrongDual ℝ (P → ℝ)) (c : ℝ)
    (hf : f ≠ 0) (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c) {x₀ : P → ℝ}
    (hx₀Q : x₀ ∈ Q) (hx₀eq : f x₀ = c)
    (hactive : ∀ i, g i x₀ = 0 → ∀ v : P → ℝ, f v = 0 → (g i).linear v = 0) :
    Convex.IsFacet Q {x ∈ Q | f x = c} := by
  classical
  have := Fintype.ofFinite ι; have hgx₀ : ∀ i, g i x₀ ≤ 0 := fun i ↦ (hQ ▸ hx₀Q) i
  have hcont_g (i : ι) (v : P → ℝ) : g i (x₀ + v) = g i x₀ + (g i).linear v := by
    have h := (g i).toAffineMap.linear_apply_vsub (x₀ + v) x₀
    change (g i).linear (x₀ + v - x₀) = g i (x₀ + v) - g i x₀ at h; rw [add_sub_cancel_left] at h
    linarith
  have hnhds : ∀ᶠ v : P → ℝ in nhds (0 : P → ℝ), ∀ i : ι, g i x₀ < 0 → g i (x₀ + v) ≤ 0 :=
    ((Filter.eventually_all_finset _).mpr fun i hi ↦
      ((g i).continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually_lt
        continuousAt_const (by simpa using (Finset.mem_filter.mp hi).2)).mono
      fun v hv i hi ↦ (hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hspan : vectorSpan ℝ {x ∈ Q | f x = c} = LinearMap.ker f.toLinearMap := by
    refine le_antisymm ?_ fun v hv ↦ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
        map_sub, ha.2, hb.2, sub_self]
    · have hfv : f v = 0 := LinearMap.mem_ker.mp hv
      let t : ℝ := (ε / 2) / (‖v‖ + 1); have htp : 0 < t := div_pos (half_pos hε) (by positivity)
      have hnorm : ‖t • v‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg htp.le]
        have : t * ‖v‖ ≤ ε / 2 := by
          dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]; nlinarith
        linarith
      have hmem : x₀ + t • v ∈ {x ∈ Q | f x = c} := by
        refine ⟨?_, by rw [map_add, map_smul, hx₀eq, hfv, smul_zero, add_zero]⟩
        rw [hQ]; intro i; by_cases hi : g i x₀ = 0
        · rw [hcont_g i (t • v), hi, hactive i hi (t • v) (by rw [map_smul, hfv, smul_zero]),
            add_zero]
        · exact hball (by rwa [Metric.mem_ball, dist_zero_right]) i (lt_of_le_of_ne (hgx₀ i) hi)
      have htv : t • v ∈ vectorSpan ℝ {x ∈ Q | f x = c} := by
        simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem ⟨hx₀Q, hx₀eq⟩
      simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ {x ∈ Q | f x = c}).smul_mem t⁻¹ htv
  refine ⟨isFace_hyperplane_slice f c hle, ⟨x₀, hx₀Q, hx₀eq⟩, fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2, ?_⟩
  rw [Convex.affineDim_def, hspan, hQdim]
  simpa [Module.finrank_pi] using Module.Dual.finrank_ker_add_one_of_ne_zero
    (show f.toLinearMap ≠ 0 from fun h ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h)))

private lemma facet_eq_slice_of_subset {P : Type*} [Fintype P] {Q F : Set (P → ℝ)}
    (hQconv : Convex ℝ Q) (hQdim : Convex.affineDim Q = Fintype.card P)
    (hF : Convex.IsFacet Q F) (f : StrongDual ℝ (P → ℝ)) (c : ℝ)
    (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c) (hFeq : ∀ x ∈ F, f x = c) :
    F = {x ∈ Q | f x = c} := by
  have hHface := isFace_hyperplane_slice f c hle
  have hFH : F ⊆ {x ∈ Q | f x = c} := fun x hx ↦ ⟨hF.1.subset hx, hFeq x hx⟩
  have hHdim := Convex.affineDim_lt_of_isFace_ne hQconv hHface (hF.2.1.mono hFH) fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2
  by_contra hne
  have hFlt := Convex.affineDim_lt_of_isFace_ne (hHface.convex hQconv)
    (hF.1.mono hHface.subset hFH) hF.2.1 hne
  have := hF.2.2.2; rw [hQdim] at this hHdim; omega

/-- The subset slice `{x ∈ P_{K_4} | ∑ i ∈ S, x i = 1}` of
`(⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope` for a subset `S : Finset (Fin 4)`. -/
def completeFourFacet (S : Finset (Fin 4)) : Set (Fin 4 → ℝ) :=
  {x ∈ (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope | ∑ i ∈ S, x i = 1}

/-- Definitional unfolding of `SimpleGraph.completeFourFacet`. -/
theorem completeFourFacet_def (S : Finset (Fin 4)) :
    completeFourFacet S =
      {x ∈ (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope | ∑ i ∈ S, x i = 1} := rfl

/-- Membership characterization for `SimpleGraph.completeFourFacet`. -/
@[simp, grind =]
theorem mem_completeFourFacet_iff {S : Finset (Fin 4)} {x : Fin 4 → ℝ} :
    x ∈ completeFourFacet S ↔
      x ∈ (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope ∧ ∑ i ∈ S, x i = 1 := Iff.rfl

private noncomputable def completeFourCore : Set (Fin 3 → ℝ) :=
  embedThreeToFour ⁻¹' (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope

private lemma embedThreeToFour_image_core :
    embedThreeToFour '' completeFourCore = (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope := by
  ext x; refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨projFourToThree x, ?_,
    embedThreeToFour_projFourToThree (sum_apply_eq_zero_of_mem_symmetricEdgePolytope hx)⟩⟩
  rw [completeFourCore, Set.mem_preimage, embedThreeToFour_projFourToThree
    (sum_apply_eq_zero_of_mem_symmetricEdgePolytope hx)]; exact hx

private noncomputable def completeFourDual (S : Finset (Fin 4)) : StrongDual ℝ (Fin 3 → ℝ) :=
  ∑ i ∈ S, (ContinuousLinearMap.proj i).comp embedThreeToFour

private lemma completeFourDual_apply (S : Finset (Fin 4)) (y : Fin 3 → ℝ) :
    completeFourDual S y = ∑ i ∈ S, embedThreeToFour y i := by simp [completeFourDual]

private lemma embedThreeToFour_image_slice (S : Finset (Fin 4)) :
    embedThreeToFour '' {y ∈ completeFourCore | completeFourDual S y = 1} =
      completeFourFacet S := by
  ext x; constructor
  · rintro ⟨y, ⟨hycore, hyS⟩, rfl⟩; exact ⟨hycore, completeFourDual_apply S y ▸ hyS⟩
  · rintro ⟨hxP, hxS⟩
    refine ⟨projFourToThree x, ⟨?_, ?_⟩,
      embedThreeToFour_projFourToThree (sum_apply_eq_zero_of_mem_symmetricEdgePolytope hxP)⟩
    · rw [completeFourCore, Set.mem_preimage, embedThreeToFour_projFourToThree
        (sum_apply_eq_zero_of_mem_symmetricEdgePolytope hxP)]; exact hxP
    · rw [completeFourDual_apply,
        embedThreeToFour_projFourToThree (sum_apply_eq_zero_of_mem_symmetricEdgePolytope hxP)]
      exact hxS

private noncomputable def completeFourWitness (S : Finset (Fin 4)) : Fin 4 → ℝ :=
  fun i ↦ if i ∈ S then (1 : ℝ) / (S.card : ℝ) else -(1 : ℝ) / (Sᶜ.card : ℝ)

private lemma compl_nonempty_of_ne_univ {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S ≠ Finset.univ) : Sᶜ.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.compl_eq_empty_iff] using hS)

private lemma sum_subset_completeFourWitness {S T : Finset (Fin 4)}
    (hSne : S.Nonempty) (hSuni : S ≠ Finset.univ) :
    ∑ i ∈ T, completeFourWitness S i ≤ 1 ∧ (∑ i ∈ T, completeFourWitness S i = 1 ↔ T = S) ∧
      ∑ i : Fin 4, completeFourWitness S i = 0 := by
  have hSc := compl_nonempty_of_ne_univ hSuni
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hScpos : (0 : ℝ) < Sᶜ.card := Nat.cast_pos.mpr hSc.card_pos
  have hsplit : ∀ U : Finset (Fin 4), ∑ i ∈ U, completeFourWitness S i =
      ((U ∩ S).card : ℝ) / (S.card : ℝ) - ((U \ S).card : ℝ) / (Sᶜ.card : ℝ) := fun U ↦ by
    conv_lhs =>
      rw [← Finset.sdiff_union_inter U S, Finset.sum_union (Finset.disjoint_sdiff_inter U S)]
    have h1 : ∑ i ∈ U ∩ S, completeFourWitness S i = ((U ∩ S).card : ℝ) / (S.card : ℝ) := by
      rw [show ∑ i ∈ U ∩ S, completeFourWitness S i = ∑ _i ∈ U ∩ S, (1 : ℝ) / (S.card : ℝ) from
        Finset.sum_congr rfl fun i hi ↦ by simp [completeFourWitness, (Finset.mem_inter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ i ∈ U \ S, completeFourWitness S i = -(((U \ S).card : ℝ) / (Sᶜ.card : ℝ)) := by
      rw [show ∑ i ∈ U \ S, completeFourWitness S i = ∑ _i ∈ U \ S, -(1 : ℝ) / (Sᶜ.card : ℝ) from
        Finset.sum_congr rfl fun i hi ↦ by simp [completeFourWitness, (Finset.mem_sdiff.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  have hle1 : ((T ∩ S).card : ℝ) / (S.card : ℝ) ≤ 1 := by
    rw [div_le_one hSpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hge0 : 0 ≤ ((T \ S).card : ℝ) / (Sᶜ.card : ℝ) := by positivity
  refine ⟨by rw [hsplit T]; linarith, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, ?_⟩
  · rw [hsplit T] at heq
    have hA : ((T ∩ S).card : ℝ) / (S.card : ℝ) = 1 := by linarith
    have hB : ((T \ S).card : ℝ) / (Sᶜ.card : ℝ) = 0 := by linarith
    have hcardA : (T ∩ S).card = S.card := by exact_mod_cast (div_eq_one_iff_eq hSpos.ne').mp hA
    have hcardB : (T \ S).card = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp hB).resolve_right hScpos.ne'
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hcardB)) ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        hcardA.ge).symm ▸ Finset.inter_subset_left)
  · rw [heq, hsplit S, Finset.inter_self, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero,
      zero_div, sub_zero, div_self hSpos.ne']
  · rw [hsplit Finset.univ, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, div_self hSpos.ne',
      div_self hScpos.ne', sub_self]

private lemma completeFourCore_eq_defining :
    completeFourCore =
      {y : Fin 3 → ℝ | ∀ S : {S : Finset (Fin 4) // S.Nonempty ∧ S ≠ Finset.univ},
        clmSubConst (completeFourDual S.1) 1 y ≤ 0} := by
  ext y; simp only [completeFourCore, Set.mem_preimage, mem_symmetricEdgePolytope_top_fin_four_iff,
    sum_embedThreeToFour, true_and, Set.mem_ofPred_eq, Subtype.forall, clmSubConst,
    completeFourDual_apply]
  exact ⟨fun h S ⟨hne, huni⟩ ↦ sub_nonpos.mpr (h S hne huni),
    fun h S hne huni ↦ sub_nonpos.mp (h S ⟨hne, huni⟩)⟩

private lemma completeFourDual_ne_zero {S : Finset (Fin 4)} (hSne : S.Nonempty)
    (hSuni : S ≠ Finset.univ) : completeFourDual S ≠ 0 := by
  obtain ⟨u, huS⟩ := hSne; obtain ⟨v, hvS⟩ := compl_nonempty_of_ne_univ hSuni
  have hvnot : v ∉ S := Finset.mem_compl.mp hvS
  intro h0; let x : Fin 4 → ℝ := Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)
  have hxsum : ∑ i : Fin 4, x i = 0 := by simp [x, Finset.sum_sub_distrib, Finset.sum_pi_single']
  have hev := DFunLike.congr_fun h0 (projFourToThree x)
  rw [completeFourDual_apply, embedThreeToFour_projFourToThree hxsum] at hev
  simp only [x, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', huS, hvnot,
    ↓reduceIte, sub_zero, zero_apply] at hev; exact one_ne_zero hev

private lemma completeFourCore_affineDim :
    Convex.affineDim completeFourCore = Fintype.card (Fin 3) := by
  rw [← affineDim_image_of_retraction embedThreeToFour projFourToThree
    projFourToThree_embedThreeToFour, embedThreeToFour_image_core,
    affineDim_symmetricEdgePolytope_top_fin_four, Fintype.card_fin]

private lemma zero_mem_completeFourCore : (0 : Fin 3 → ℝ) ∈ completeFourCore := by
  rw [completeFourCore, Set.mem_preimage, map_zero]
  exact zero_mem_symmetricEdgePolytope ⟨0, 1, by decide⟩

/-- For every nonempty proper subset `S ⊊ Fin 4`, `SimpleGraph.completeFourFacet S` is a facet of
`(⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope`. -/
theorem isFacet_completeFourFacet {S : Finset (Fin 4)} (hSne : S.Nonempty)
    (hSuni : S ≠ Finset.univ) :
    Convex.IsFacet ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) (completeFourFacet S) := by
  rw [← embedThreeToFour_image_core, ← embedThreeToFour_image_slice S,
    isFacet_image_of_retraction embedThreeToFour projFourToThree projFourToThree_embedThreeToFour]
  have hsum0 := (sum_subset_completeFourWitness (T := Finset.univ) hSne hSuni).2.2
  have hw_mem : completeFourWitness S ∈ (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope :=
    mem_symmetricEdgePolytope_top_fin_four_iff.mpr ⟨hsum0, fun T _ _ ↦
      (sum_subset_completeFourWitness hSne hSuni).1⟩
  let y₀ : Fin 3 → ℝ := projFourToThree (completeFourWitness S)
  have hy₀_eq : embedThreeToFour y₀ = completeFourWitness S :=
    embedThreeToFour_projFourToThree hsum0
  have hy₀_mem : y₀ ∈ completeFourCore := by
    rw [completeFourCore, Set.mem_preimage, hy₀_eq]; exact hw_mem
  have hy₀_dual : completeFourDual S y₀ = 1 := by
    rw [completeFourDual_apply, hy₀_eq]
    exact (sum_subset_completeFourWitness hSne hSuni).2.1.mpr rfl
  refine isFacet_of_slice_defining
    (fun T : {T : Finset (Fin 4) // T.Nonempty ∧ T ≠ Finset.univ} ↦
      clmSubConst (completeFourDual T.1) 1)
    completeFourCore_eq_defining completeFourCore_affineDim (completeFourDual S) 1
    (completeFourDual_ne_zero hSne hSuni)
    (fun y hy ↦ by
      rw [completeFourDual_apply]
      exact (mem_symmetricEdgePolytope_top_fin_four_iff.mp hy).2 S hSne hSuni)
    ⟨0, zero_mem_completeFourCore, by simp⟩ hy₀_mem hy₀_dual ?_
  rintro ⟨T, _, _⟩ hact v hv
  have hTeq : ∑ i ∈ T, completeFourWitness S i = 1 := by
    have h0' : completeFourDual T y₀ - 1 = 0 := hact
    rw [completeFourDual_apply, hy₀_eq] at h0'; linarith
  obtain rfl : T = S := (sum_subset_completeFourWitness hSne hSuni).2.1.mp hTeq; exact hv

/-- **Exact facet classification for $\mathcal{P}_{K_4}$ (`[HJM, Proposition 3.5]`)**: a subset
`F ⊆ (Fin 4 → ℝ)` is a facet of `(⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope` iff `F =
completeFourFacet S` for some nonempty proper subset `S ⊊ Fin 4`. -/
theorem isFacet_symmetricEdgePolytope_top_fin_four_iff {F : Set (Fin 4 → ℝ)} :
    Convex.IsFacet ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) F ↔
      ∃ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ ∧ F = completeFourFacet S := by
  refine ⟨fun hF ↦ ?_, fun ⟨S, hSne, hSuni, hFeq⟩ ↦ hFeq ▸ isFacet_completeFourFacet hSne hSuni⟩
  let Fcore : Set (Fin 3 → ℝ) := embedThreeToFour ⁻¹' F
  have himgF : embedThreeToFour '' Fcore = F := by
    ext x; refine ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨projFourToThree x, ?_, ?_⟩⟩
    · rw [Set.mem_preimage, embedThreeToFour_projFourToThree
        (sum_apply_eq_zero_of_mem_symmetricEdgePolytope (hF.1.subset hx))]; exact hx
    · exact embedThreeToFour_projFourToThree
        (sum_apply_eq_zero_of_mem_symmetricEdgePolytope (hF.1.subset hx))
  have hFcore : Convex.IsFacet completeFourCore Fcore := by
    rwa [← isFacet_image_of_retraction embedThreeToFour projFourToThree
      projFourToThree_embedThreeToFour, embedThreeToFour_image_core, himgF]
  have hQconv : Convex ℝ completeFourCore := by
    change Convex ℝ (embedThreeToFour ⁻¹' (⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope)
    exact (convex_symmetricEdgePolytope _).linear_preimage embedThreeToFour.toLinearMap
  obtain ⟨⟨S, hSne, hSuni⟩, hact⟩ := exists_tight_defining
    (fun T : {T : Finset (Fin 4) // T.Nonempty ∧ T ≠ Finset.univ} ↦
      clmSubConst (completeFourDual T.1) 1)
    completeFourCore_eq_defining hFcore
  have hEqCore := facet_eq_slice_of_subset hQconv completeFourCore_affineDim hFcore
    (completeFourDual S) 1 (fun y hy ↦ by
      rw [completeFourDual_apply]
      exact (mem_symmetricEdgePolytope_top_fin_four_iff.mp hy).2 S hSne hSuni)
    ⟨0, zero_mem_completeFourCore, by simp⟩
    (fun y hy ↦ by have h0' : completeFourDual S y - 1 = 0 := hact y hy; linarith)
  refine ⟨S, hSne, hSuni, ?_⟩; rw [← himgF, hEqCore, embedThreeToFour_image_slice]

/-- Distinct nonempty proper subsets of `Fin 4` yield distinct facets `completeFourFacet S`. -/
theorem completeFourFacet_injective_on_proper :
    ∀ {S₁ S₂ : Finset (Fin 4)}, S₁.Nonempty → S₁ ≠ Finset.univ → S₂.Nonempty → S₂ ≠ Finset.univ →
      completeFourFacet S₁ = completeFourFacet S₂ → S₁ = S₂ := by
  intro S₁ S₂ h1ne h1uni h2ne h2uni hEq
  have hw1 : completeFourWitness S₁ ∈ completeFourFacet S₁ :=
    ⟨mem_symmetricEdgePolytope_top_fin_four_iff.mpr
      ⟨(sum_subset_completeFourWitness (T := Finset.univ) h1ne h1uni).2.2,
        fun _ _ _ ↦ (sum_subset_completeFourWitness h1ne h1uni).1⟩,
      (sum_subset_completeFourWitness h1ne h1uni).2.1.mpr rfl⟩
  rw [hEq] at hw1; exact ((sum_subset_completeFourWitness h1ne h1uni).2.1.mp hw1.2).symm

/-- Canonical bijection between nonempty proper subsets of `Fin 4` and the facets of
`(⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope`. -/
noncomputable def completeFourFacetEquiv :
    {S : Finset (Fin 4) // S.Nonempty ∧ S ≠ Finset.univ} ≃
      {F : Set (Fin 4 → ℝ) // Convex.IsFacet ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) F} :=
  Equiv.ofBijective
    (fun S ↦ ⟨completeFourFacet S.1, isFacet_completeFourFacet S.2.1 S.2.2⟩)
    ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ h ↦ Subtype.ext <|
      completeFourFacet_injective_on_proper h1.1 h1.2 h2.1 h2.2 (congrArg Subtype.val h),
    fun ⟨_, hF⟩ ↦ let ⟨S, hSne, hSuni, hEq⟩ := isFacet_symmetricEdgePolytope_top_fin_four_iff.mp hF
      ⟨⟨S, hSne, hSuni⟩, Subtype.ext hEq.symm⟩⟩

/-- **Facet count of $\mathcal{P}_{K_4}$ (`[HJM, Proposition 3.5]`)**: `P_{K_4}` has `14` facets. -/
theorem card_facets_symmetricEdgePolytope_top_fin_four :
    Nat.card {F : Set (Fin 4 → ℝ) //
      Convex.IsFacet ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) F} = 14 := by
  rw [← Nat.card_congr completeFourFacetEquiv, Nat.card_eq_fintype_card]; decide

/-- The `2`-face count (`faceCount _ 2`) of `(⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope` equals
`14`. -/
theorem faceCount_symmetricEdgePolytope_top_fin_four_two :
    Convex.faceCount ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) 2 = 14 := by
  have heq : {F : Set (Fin 4 → ℝ) //
      Convex.IsKFace ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) 2 F} ≃
      {F : Set (Fin 4 → ℝ) //
        Convex.IsFacet ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) F} :=
    Equiv.subtypeEquivRight fun F ↦ by
      have hdim : 1 ≤ Convex.affineDim ((⊤ : SimpleGraph (Fin 4)).symmetricEdgePolytope) := by
        rw [affineDim_symmetricEdgePolytope_top_fin_four]; decide
      rw [Convex.isFacet_iff_isKFace_sub_one hdim, affineDim_symmetricEdgePolytope_top_fin_four]
  rw [Convex.faceCount_def, Nat.card_congr heq, card_facets_symmetricEdgePolytope_top_fin_four]

end CompleteFourFacets

/-! ### 5. Euclidean Realization, Lattice Polytopality, and Concrete Witnesses -/

section EuclideanAndWitnesses

/-- The symmetric edge polytope of `G : SimpleGraph V` realized in `EuclideanSpace ℝ V` via
`WithLp.toLp 2`. -/
noncomputable def euclideanSymmetricEdgePolytope {V : Type*} (G : SimpleGraph V) :
    Set (EuclideanSpace ℝ V) := WithLp.toLp 2 '' G.symmetricEdgePolytope

/-- Definitional unfolding of `SimpleGraph.euclideanSymmetricEdgePolytope`. -/
theorem euclideanSymmetricEdgePolytope_def {V : Type*} (G : SimpleGraph V) :
    G.euclideanSymmetricEdgePolytope = WithLp.toLp 2 '' G.symmetricEdgePolytope := rfl

/-- Membership characterization for `SimpleGraph.euclideanSymmetricEdgePolytope`. -/
@[simp, grind =]
theorem mem_euclideanSymmetricEdgePolytope_iff {V : Type*} {G : SimpleGraph V}
    {x : EuclideanSpace ℝ V} :
    x ∈ G.euclideanSymmetricEdgePolytope ↔ WithLp.ofLp x ∈ G.symmetricEdgePolytope := by
  rw [euclideanSymmetricEdgePolytope_def]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩

/-- On a finite vertex type `V`, `G.euclideanSymmetricEdgePolytope` is a convex polytope. -/
theorem isPolytope_euclideanSymmetricEdgePolytope {V : Type*} [Finite V] (G : SimpleGraph V) :
    Convex.IsPolytope G.euclideanSymmetricEdgePolytope := by
  let e : (V → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ V := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toAffineEquiv
  change Convex.IsPolytope (e '' G.symmetricEdgePolytope)
  exact (isPolytope_symmetricEdgePolytope G).image_affineEquiv e

/-- For any finite graph `G : SimpleGraph (Fin n)`, `G.euclideanSymmetricEdgePolytope` is an
integral lattice polytope (`AlgebraicGeometry.IsLatticePolytope`). -/
theorem isLatticePolytope_euclideanSymmetricEdgePolytope {n : ℕ} (G : SimpleGraph (Fin n)) :
    AlgebraicGeometry.IsLatticePolytope G.euclideanSymmetricEdgePolytope := by
  classical
  let S : Finset (Fin n → ℤ) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).image
      fun p ↦ Pi.single p.1 (1 : ℤ) - Pi.single p.2 (1 : ℤ)
  refine ⟨S, ?_⟩
  rw [AlgebraicGeometry.latticePolytope_def, euclideanSymmetricEdgePolytope_def,
    symmetricEdgePolytope_def]
  let L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  change L '' _ = convexHull ℝ _
  rw [L.image_convexHull]; congr 1; ext y
  simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ), ⟨(u, v), huv, rfl⟩, by
      ext i; simp [L, Pi.single_apply]⟩
  · rintro ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, rfl⟩
    exact ⟨Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ), ⟨u, v, huv, rfl⟩, by
      ext i; simp [L, Pi.single_apply]⟩

/-- Negative emptiness witness: `0 ∉ (⊥ : SimpleGraph (Fin 4)).symmetricEdgePolytope`. -/
theorem zero_notMem_symmetricEdgePolytope_bot_fin_four :
    (0 : Fin 4 → ℝ) ∉ (⊥ : SimpleGraph (Fin 4)).symmetricEdgePolytope := by
  rw [symmetricEdgePolytope_bot]; exact Set.notMem_empty 0

/-- Negative non-vacuity witness: there exists a nontrivial finite simple graph whose symmetric
edge polytope does not contain `0`. -/
theorem exists_nontrivial_zero_notMem_symmetricEdgePolytope :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      (0 : V → ℝ) ∉ G.symmetricEdgePolytope :=
  ⟨Fin 4, inferInstance, inferInstance, ⊥, zero_notMem_symmetricEdgePolytope_bot_fin_four⟩

/-- Coordinate characterization of `P_{K_2}`: `x ∈ (⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope`
iff `x 0 + x 1 = 0` and `x 0 ∈ [-1, 1]`. -/
theorem mem_symmetricEdgePolytope_top_fin_two_iff {x : Fin 2 → ℝ} :
    x ∈ (⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope ↔
      x 0 + x 1 = 0 ∧ x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_symmetricEdgePolytope_top_iff, Fin.sum_univ_two]
  refine ⟨fun ⟨hsum, hS⟩ ↦ ⟨hsum, ?_, ?_⟩, fun ⟨hsum, hx0⟩ ↦ ⟨hsum, fun S hSne hSuni ↦ ?_⟩⟩
  · have h1 := hS {1} (Finset.singleton_nonempty 1) (by decide)
    simp only [Finset.sum_singleton] at h1; linarith
  · have h0 := hS {0} (Finset.singleton_nonempty 0) (by decide); simpa using h0
  · fin_cases S <;> simp at hSne hSuni ⊢ <;> linarith [hx0.1, hx0.2]

/-- The symmetric edge polytope of `K_2` has affine dimension `1`. -/
theorem affineDim_symmetricEdgePolytope_top_fin_two :
    Convex.affineDim ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) = 1 := by
  simpa using (connected_top (V := Fin 2)).affineDim_symmetricEdgePolytope

/-- The extreme points of `P_{K_2}` are `{e_0 - e_1, e_1 - e_0}`. -/
theorem extremePoints_symmetricEdgePolytope_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope).extremePoints ℝ =
      {Pi.single (0 : Fin 2) (1 : ℝ) - Pi.single 1 (1 : ℝ),
        Pi.single (1 : Fin 2) (1 : ℝ) - Pi.single 0 (1 : ℝ)} := by
  rw [extremePoints_symmetricEdgePolytope]; ext x
  simp only [top_adj, ne_eq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl huv
  · rintro (rfl | rfl); exacts [⟨0, 1, by decide, rfl⟩, ⟨1, 0, by decide, rfl⟩]

/-- `K_2` vertex count witness: `P_{K_2}` has `2` extreme points. -/
theorem ncard_extremePoints_symmetricEdgePolytope_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope).extremePoints ℝ).ncard = 2 := by
  have h := ncard_extremePoints_symmetricEdgePolytope_eq (⊤ : SimpleGraph (Fin 2))
  rw [h, card_edgeFinset_top_eq_card_choose_two]; decide

/-- `K_2` `0`-face count witness: `P_{K_2}` has `2` `0`-faces. -/
theorem faceCount_symmetricEdgePolytope_top_fin_two_zero :
    Convex.faceCount ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) 0 = 2 := by
  rw [Convex.faceCount_zero_eq_card_extremePoints
    (isPolytope_symmetricEdgePolytope (⊤ : SimpleGraph (Fin 2))),
    Nat.card_coe_set_eq, ncard_extremePoints_symmetricEdgePolytope_top_fin_two]

/-- `K_2` facet count witness: `P_{K_2}` has `2` facets. -/
theorem card_facets_symmetricEdgePolytope_top_fin_two :
    Nat.card {F : Set (Fin 2 → ℝ) //
      Convex.IsFacet ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) F} = 2 := by
  have heq : {F : Set (Fin 2 → ℝ) //
      Convex.IsFacet ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) F} ≃
      {F : Set (Fin 2 → ℝ) //
        Convex.IsKFace ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) 0 F} :=
    Equiv.subtypeEquivRight fun F ↦ by
      have hdim : 1 ≤ Convex.affineDim ((⊤ : SimpleGraph (Fin 2)).symmetricEdgePolytope) := by
        rw [affineDim_symmetricEdgePolytope_top_fin_two]
      rw [Convex.isFacet_iff_isKFace_sub_one hdim, affineDim_symmetricEdgePolytope_top_fin_two]
  rw [Nat.card_congr heq, ← Convex.faceCount_def, faceCount_symmetricEdgePolytope_top_fin_two_zero]

end EuclideanAndWitnesses

end SimpleGraph
