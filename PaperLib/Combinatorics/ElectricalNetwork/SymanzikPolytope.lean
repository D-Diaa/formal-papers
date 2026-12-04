/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Combinatorics.ElectricalNetwork.Symanzik
public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Vertices

/-!
# Newton Polytopes of Kirchhoff--Symanzik Polynomials as Generalized Permutahedra

Facet presentations and generalized-permutahedron structure for the Euclidean Newton polytopes
`WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope` and
`WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope` of the first and second
Kirchhoff--Symanzik polynomials `Ψ_G` and `Φ_G` of a finite connected multigraph `G`:

- **Supermodular subgraph functions (`Graph.zPsi`, `Graph.zPhi`)**:
  `zPsi G γ = ℓ(G ↾ γ)` and `zPhi G p m γ = ℓ(G ↾ γ) + δ_{m.m.}(γ)` on `Finset E(G)`, their
  boundary values at `∅` and `Finset.univ`, and unconditional supermodularity
  `Graph.isSupermodular_zPsi` and `Graph.isSupermodular_zPhi` on finite multigraphs (proved via
  forest-extension uncrossing and path uniqueness in forests).
- **Facet presentation for `Ψ_G`**:
  exact exponent-support characterization `Graph.mem_image_toLp_exponentSupport_symanzikPsi_iff`,
  Kruskal greedy-vertex identification `Graph.greedyVertex_zPsi_eq_indicatorVec`, exact polytope
  equality `Graph.newtonPolytope_symanzikPsi_eq_basePolyhedron`, and
  `Graph.isGeneralizedPermutahedron_newtonPolytope_symanzikPsi`.
- **Facet presentation for `Φ_G`**:
  exact exponent-support characterization `Graph.mem_image_toLp_exponentSupport_symanzikPhi_iff`,
  extended-Kruskal greedy-vertex membership `Graph.greedyVertex_zPhi_mem_exponentSupport`, exact
  polytope equality `Graph.newtonPolytope_symanzikPhi_eq_basePolyhedron`, and
  `Graph.isGeneralizedPermutahedron_newtonPolytope_symanzikPhi` under Euclidean non-exceptional
  kinematics with at least one nonzero mass or nonzero incoming momentum.
- **Concrete witness and sharpness disproofs**:
  explicit realization on the 2-edge massive banana graph (`Graph.banana_symanzikPolytope_witness`)
  together with counterexamples showing that both connectedness of `G` and non-triviality of the
  kinematics `(∃ e, m e ≠ 0) ∨ (∃ v, p v ≠ 0)` are indispensable.

## Main declarations

- `Graph.zPsi`, `Graph.zPsi_def`, `Graph.zPsi_empty`, `Graph.zPsi_univ`,
  `Graph.zPsi_eq_card_sub_rk`, `Graph.isSupermodular_zPsi`.
- `Graph.zPhi`, `Graph.zPhi_def`, `Graph.IsMassMomentumSpanning.mono`,
  `Graph.not_isMassMomentumSpanning_empty`, `Graph.isMassMomentumSpanning_edgeSet`,
  `Graph.zPhi_empty`, `Graph.zPhi_univ`, `Graph.isSupermodular_zPhi`.
- `Graph.mem_image_toLp_exponentSupport_symanzikPsi_iff`,
  `Graph.greedyVertex_zPsi_eq_indicatorVec`,
  `Graph.newtonPolytope_symanzikPsi_eq_basePolyhedron`,
  `Graph.isGeneralizedPermutahedron_newtonPolytope_symanzikPsi`.
- `Graph.mem_image_toLp_exponentSupport_symanzikPhi_iff`,
  `Graph.greedyVertex_zPhi_mem_exponentSupport`,
  `Graph.newtonPolytope_symanzikPhi_eq_basePolyhedron`,
  `Graph.isGeneralizedPermutahedron_newtonPolytope_symanzikPhi`.
- `Graph.banana_symanzikPolytope_witness`,
  `Graph.symanzikPhi_zero_kinematics_counterexample`,
  `Graph.symanzikPsi_disconnected_counterexample`.
-/

@[expose] public section

open Set Finset Matroid MvPolynomial
open scoped Graph Matroid

universe u v

namespace Graph

/-! ### 1. Supermodular Subgraph Functions `zPsi` and `zPhi` -/

section SetFunctions

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma image_val_subset_edgeSet (G : Graph α β) (γ : Finset E(G)) :
    Subtype.val '' (γ : Set E(G)) ⊆ E(G) :=
  fun _ ⟨e, _, he⟩ ↦ he ▸ e.2

private lemma image_val_univ (G : Graph α β) [Fintype E(G)] :
    Subtype.val '' ((Finset.univ : Finset E(G)) : Set E(G)) = E(G) := by
  ext e; simp

private lemma ncard_image_val (G : Graph α β) (γ : Finset E(G)) :
    (Subtype.val '' (γ : Set E(G))).ncard = γ.card := by
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma restrict_edgeSet_eq_self (G : Graph α β) : G.restrict E(G) = G :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [restrict_isLink, and_iff_right_iff_imp]; exact IsLink.edge_mem

private lemma isSpanningForest_of_isBasis {X F : Set β} (hX : X ⊆ E(G))
    (hB : G.cycleMatroid.IsBasis F X) :
    (G.restrict F).IsSpanningForest (G.restrict X) := by
  have hbase : (G.restrict X).cycleMatroid.IsBase F := by
    rw [cycleMatroid_restrict hX]; exact hB.isBase_restrict
  have hSF := (cycleMatroid_isBase_iff.mp hbase).2
  rwa [restrict_restrict, inter_eq_right.mpr hB.subset] at hSF

private lemma reachable_of_forall_isLink {H₁ H₂ : Graph α β} (hV : V(H₁) ⊆ V(H₂))
    (hlink : ∀ {f x y}, H₁.IsLink f x y → H₂.Reachable x y) {x y : α} (hr : H₁.Reachable x y) :
    H₂.Reachable x y := by
  obtain ⟨hx, ⟨w⟩⟩ := reachable_def.mp hr; clear hr
  induction w with
  | nil => exact Reachable.refl (hV hx)
  | cons f hf _ ih => exact (hlink hf).trans (ih hf.right_mem)

/-- The loop-number set function `z_{Ψ_G}(γ) = ℓ(G ↾ γ) ∈ ℝ` on finite subsets of edges
`γ : Finset E(G)`. -/
noncomputable def zPsi (G : Graph α β) (γ : Finset E(G)) : ℝ :=
  ((G.restrict (Subtype.val '' (γ : Set E(G)))).firstBetti : ℝ)

/-- Definitional unfolding of `Graph.zPsi`. -/
theorem zPsi_def (G : Graph α β) (γ : Finset E(G)) :
    G.zPsi γ = ((G.restrict (Subtype.val '' (γ : Set E(G)))).firstBetti : ℝ) := rfl

/-- The loop-number set function vanishes on the empty edge subset: `zPsi G ∅ = 0`. -/
@[simp, grind =]
theorem zPsi_empty (G : Graph α β) : G.zPsi ∅ = 0 := by
  rw [zPsi_def, Finset.coe_empty, Set.image_empty, firstBetti_def]
  have hE : (G.restrict (∅ : Set β)).bondMatroid.E = ∅ := by simp
  have hr : (G.restrict (∅ : Set β)).bondMatroid.rank = 0 := by
    rw [Matroid.rank_def, ← Matroid.eRk_ground, hE, Matroid.eRk_empty]; rfl
  simp [hr]

/-- On `Finset.univ`, `zPsi` recovers the ambient first Betti number `G.firstBetti`. -/
@[simp, grind =]
theorem zPsi_univ (G : Graph α β) [Fintype E(G)] :
    G.zPsi Finset.univ = (G.firstBetti : ℝ) := by
  rw [zPsi_def, image_val_univ, restrict_edgeSet_eq_self]

/-- On a finite multigraph, `G.zPsi γ = |γ| - rk_{M(G)}(γ)`. -/
theorem zPsi_eq_card_sub_rk [Finite V(G)] [Finite E(G)] (γ : Finset E(G)) :
    G.zPsi γ = (γ.card : ℝ) - (G.cycleMatroid.rk (Subtype.val '' (γ : Set E(G))) : ℝ) := by
  rw [zPsi_def, firstBetti_restrict (image_val_subset_edgeSet G γ), ncard_image_val G γ,
    Nat.cast_sub (ncard_image_val G γ ▸ Matroid.rk_le_ncard (γ.finite_toSet.image _))]

/-- Supermodularity of the loop-number set function `Graph.zPsi` on any finite multigraph. -/
theorem isSupermodular_zPsi [Finite V(G)] [Finite E(G)] [DecidableEq E(G)] :
    PaperLib.GeneralizedPermutahedron.IsSupermodular G.zPsi := by
  classical
  intro A B
  have hu : ((A ⊔ B : Finset E(G)) : Set E(G)) = (A : Set E(G)) ∪ (B : Set E(G)) := by ext e; simp
  have hi : ((A ⊓ B : Finset E(G)) : Set E(G)) = (A : Set E(G)) ∩ (B : Set E(G)) := by ext e; simp
  simpa only [zPsi_def, hu, hi, Finset.coe_union, Finset.coe_inter] using
    firstBetti_restrict_supermod (G := G) A B

/-- The mass--momentum set function
`z_{Φ_G}(γ) = ℓ(G ↾ γ) + 1` if `γ` is mass--momentum spanning in `G` and `ℓ(G ↾ γ)` otherwise. -/
noncomputable def zPhi {E : Type*} [Zero E] (G : Graph α β) (p : V(G) → E)
    (m : E(G) → ℝ) (γ : Finset E(G)) : ℝ :=
  G.zPsi γ + @ite ℝ (G.IsMassMomentumSpanning p m (Subtype.val '' (γ : Set E(G))))
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Graph.zPhi`. -/
theorem zPhi_def {E : Type*} [Zero E] (G : Graph α β) (p : V(G) → E)
    (m : E(G) → ℝ) (γ : Finset E(G)) :
    G.zPhi p m γ =
      G.zPsi γ + @ite ℝ (G.IsMassMomentumSpanning p m (Subtype.val '' (γ : Set E(G))))
        (Classical.propDecidable _) 1 0 := rfl

/-- Mass--momentum spanning is monotone under edge-set inclusion inside `E(G)`. -/
theorem IsMassMomentumSpanning.mono {E : Type*} [Zero E] {p : V(G) → E} {m : E(G) → ℝ}
    {γ₁ γ₂ : Set β} (h : G.IsMassMomentumSpanning p m γ₁) (h₁₂ : γ₁ ⊆ γ₂) (h₂ : γ₂ ⊆ E(G)) :
    G.IsMassMomentumSpanning p m γ₂ := by
  rw [isMassMomentumSpanning_iff] at h ⊢
  exact ⟨h₂, fun e hme ↦ h₁₂ (h.2.1 e hme),
    fun u v hu hv ↦ (h.2.2 u v hu hv).mono (G.restrict_mono_right h₁₂)⟩

/-- Under momentum conservation `∑ v, p v = 0`, if either some edge is massive or some vertex
carries nonzero momentum, then `∅` is not mass--momentum spanning in `G`. -/
theorem not_isMassMomentumSpanning_empty {E : Type*} [AddCommMonoid E]
    (G : Graph α β) [Fintype V(G)]
    {p : V(G) → E} (hp : ∑ v : V(G), p v = 0) {m : E(G) → ℝ}
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) :
    ¬ G.IsMassMomentumSpanning p m ∅ := by
  intro hmm
  rw [isMassMomentumSpanning_iff] at hmm
  rcases hact with ⟨e, he⟩ | ⟨u, hu⟩
  · exact Set.notMem_empty e.1 (hmm.2.1 e he)
  · have hex : ∃ v : V(G), v ≠ u ∧ p v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu ((Finset.sum_eq_single u (fun v _ hvu ↦ hall v hvu) (by simp)).symm.trans hp)
    obtain ⟨v, hvu, hv⟩ := hex
    have hhr := hmm.2.2 u v hu hv
    rcases u with ⟨a, ha⟩; rcases v with ⟨b, hb⟩
    have hab : a ≠ b := fun h ↦ hvu (Subtype.ext h.symm)
    obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hhr
    cases w with
    | nil => exact hab rfl
    | cons _ he _ => exact he.1

/-- On a connected multigraph `G`, the full edge set `E(G)` is always mass--momentum spanning. -/
theorem isMassMomentumSpanning_edgeSet {E : Type*} [Zero E] (hG : G.Connected)
    (p : V(G) → E) (m : E(G) → ℝ) :
    G.IsMassMomentumSpanning p m E(G) := by
  rw [isMassMomentumSpanning_iff]
  exact ⟨Subset.rfl, fun e _ ↦ e.2, fun u v _ _ ↦ by
    rw [restrict_edgeSet_eq_self]; exact hG.reachable u.2 v.2⟩

/-- Normalization of `zPhi` at `∅`: under momentum conservation and at least one nonzero mass or
momentum, `G.zPhi p m ∅ = 0`. -/
theorem zPhi_empty {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)] {p : V(G) → E}
    (hp : ∑ v : V(G), p v = 0) {m : E(G) → ℝ}
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) :
    G.zPhi p m ∅ = 0 := by
  rw [zPhi_def, zPsi_empty, Finset.coe_empty, Set.image_empty, zero_add]
  exact ite_eq_right (G.not_isMassMomentumSpanning_empty hp hact)

/-- On a finite connected multigraph, `G.zPhi p m Finset.univ = G.firstBetti + 1`. -/
theorem zPhi_univ {E : Type*} [Zero E] (G : Graph α β) [Fintype E(G)] (hG : G.Connected)
    (p : V(G) → E) (m : E(G) → ℝ) :
    G.zPhi p m Finset.univ = (G.firstBetti : ℝ) + 1 := by
  rw [zPhi_def, zPsi_univ, image_val_univ, ite_eq_left (isMassMomentumSpanning_edgeSet hG p m)]

private lemma rk_submod_strict_of_disconnect_inter [Finite V(G)] [Finite E(G)]
    {SA SB : Set β} (hSA : SA ⊆ E(G)) (hSB : SB ⊆ E(G)) {u v : V(G)}
    (hrA : (G.restrict SA).Reachable u.1 v.1) (hrB : (G.restrict SB).Reachable u.1 v.1)
    (hnr : ¬ (G.restrict (SA ∩ SB)).Reachable u.1 v.1) :
    G.cycleMatroid.rk (SA ∪ SB) + G.cycleMatroid.rk (SA ∩ SB) + 1 ≤
      G.cycleMatroid.rk SA + G.cycleMatroid.rk SB := by
  obtain ⟨F₀, hF₀⟩ := G.cycleMatroid.exists_isBasis (SA ∩ SB)
    (inter_subset_left.trans (hSA.trans G.cycleMatroid_ground.symm.subset))
  obtain ⟨FA, hFA, hF₀FA⟩ := hF₀.indep.subset_isBasis_of_subset
    (hF₀.subset.trans inter_subset_left) (hSA.trans G.cycleMatroid_ground.symm.subset)
  obtain ⟨FB, hFB, hF₀FB⟩ := hF₀.indep.subset_isBasis_of_subset
    (hF₀.subset.trans inter_subset_right) (hSB.trans G.cycleMatroid_ground.symm.subset)
  have hFAFB_inter : FA ∩ FB = F₀ :=
    (hF₀.eq_of_subset_indep (hFA.indep.subset inter_subset_left)
      (subset_inter hF₀FA hF₀FB) (inter_subset_inter hFA.subset hFB.subset)).symm
  have hnotF : ¬ (G.restrict (FA ∪ FB)).IsForest := fun hFor ↦ by
    obtain ⟨pA, hpA⟩ := ((isSpanningForest_of_isBasis hSA hFA).reachable_iff.mpr hrA).exists_isPath
    obtain ⟨pB, hpB⟩ := ((isSpanningForest_of_isBasis hSB hFB).reachable_iff.mpr hrB).exists_isPath
    have hleA : G.restrict FA ≤ G.restrict (FA ∪ FB) := G.restrict_mono_right subset_union_left
    have hleB : G.restrict FB ≤ G.restrict (FA ∪ FB) := G.restrict_mono_right subset_union_right
    have hedges : pA.edges = pB.edges := by
      have h := congrArg Walk.edges (hFor.eq_of_isPath (hpA.mapLe hleA) (hpB.mapLe hleB))
      rwa [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges] at h
    have hpA₀ : ∀ e, e ∈ pA.edges → e ∈ E(G.restrict F₀) := fun e he ↦ by
      have heA := pA.edges_subset_edgeSet he
      have heB := pB.edges_subset_edgeSet (hedges ▸ he)
      rw [edgeSet_restrict] at heA heB ⊢
      exact ⟨heA.1, hFAFB_inter ▸ ⟨heA.2, heB.2⟩⟩
    have hr₀ : (G.restrict F₀).Reachable u.1 v.1 :=
      (pA.transfer (G.restrict_mono_right hF₀FA) hpA₀).reachable (by simp [u.2])
    exact hnr (hr₀.mono (G.restrict_mono_right hF₀.subset))
  have hUsubE : FA ∪ FB ⊆ E(G) := union_subset (hFA.subset.trans hSA) (hFB.subset.trans hSB)
  obtain ⟨K, hK⟩ := G.cycleMatroid.exists_isBasis (FA ∪ FB)
    (hUsubE.trans G.cycleMatroid_ground.symm.subset)
  have hKlt : K.ncard < (FA ∪ FB).ncard :=
    Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hK.subset, fun hEq ↦
      hnotF (cycleMatroid_indep_iff.mp (hEq ▸ hK.indep)).2⟩) ((Set.toFinite E(G)).subset hUsubE)
  have hrk_U : G.cycleMatroid.rk (SA ∪ SB) ≤ G.cycleMatroid.rk (FA ∪ FB) := by
    have hsubcl : SA ∪ SB ⊆ G.cycleMatroid.closure (FA ∪ FB) :=
      union_subset
        (hFA.subset_closure.trans (G.cycleMatroid.closure_subset_closure subset_union_left))
        (hFB.subset_closure.trans (G.cycleMatroid.closure_subset_closure subset_union_right))
    exact (G.cycleMatroid.rk_mono hsubcl).trans_eq (G.cycleMatroid.rk_closure_eq _)
  have hcard_union : (FA ∪ FB).ncard + F₀.ncard = FA.ncard + FB.ncard := by
    rw [← hFAFB_inter]
    exact Set.ncard_union_add_ncard_inter FA FB
      ((Set.toFinite E(G)).subset (hFA.subset.trans hSA))
      ((Set.toFinite E(G)).subset (hFB.subset.trans hSB))
  rw [hFA.rk_eq_ncard, hFB.rk_eq_ncard, hF₀.rk_eq_ncard]
  rw [hK.rk_eq_ncard] at hrk_U
  omega

/-- Unconditional supermodularity of `Graph.zPhi p m` on any finite multigraph. -/
theorem isSupermodular_zPhi {E : Type*} [Zero E] [Finite V(G)] [Finite E(G)] [DecidableEq E(G)]
    (p : V(G) → E) (m : E(G) → ℝ) :
    PaperLib.GeneralizedPermutahedron.IsSupermodular (G.zPhi p m) := by
  classical
  intro A B
  let S : Finset E(G) → Set β := fun X ↦ Subtype.val '' (X : Set E(G))
  let δ : Finset E(G) → ℝ := fun X ↦
    @ite ℝ (G.IsMassMomentumSpanning p m (S X)) (Classical.propDecidable _) 1 0
  have hSu : S (A ⊔ B) = S A ∪ S B := by ext e; simp [S, Set.mem_image]
  have hSi : S (A ⊓ B) = S A ∩ S B := by
    ext e; simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_inter, Set.mem_inter_iff]
    exact ⟨fun ⟨x, ⟨h1, h2⟩, hxe⟩ ↦ ⟨⟨x, h1, hxe⟩, ⟨x, h2, hxe⟩⟩,
      fun ⟨⟨x, h1, hxe⟩, ⟨y, h2, hye⟩⟩ ↦ ⟨x, ⟨h1, by rwa [Subtype.ext (hxe.trans hye.symm)]⟩, hxe⟩⟩
  have hδ_mono : ∀ {X Y : Finset E(G)}, X ⊆ Y → δ X ≤ δ Y := fun {X Y} hXY ↦ by
    dsimp only [δ]; split_ifs with hX hY
    · exact le_rfl
    · exact absurd (hX.mono (Set.image_mono (Finset.coe_subset.mpr hXY))
        (image_val_subset_edgeSet G Y)) hY
    · norm_num
    · exact le_rfl
  have hδ_nn : ∀ X, 0 ≤ δ X := fun X ↦ by dsimp only [δ]; split_ifs <;> norm_num
  have hpsi := isSupermodular_zPsi (G := G) A B
  change G.zPsi A + δ A + (G.zPsi B + δ B) ≤
    G.zPsi (A ⊔ B) + δ (A ⊔ B) + (G.zPsi (A ⊓ B) + δ (A ⊓ B))
  by_cases hA : G.IsMassMomentumSpanning p m (S A)
  · by_cases hB : G.IsMassMomentumSpanning p m (S B)
    · have hU : G.IsMassMomentumSpanning p m (S (A ⊔ B)) :=
        hA.mono (by rw [hSu]; exact subset_union_left) (image_val_subset_edgeSet G _)
      have hδA : δ A = 1 := ite_eq_left hA
      have hδB : δ B = 1 := ite_eq_left hB
      have hδU : δ (A ⊔ B) = 1 := ite_eq_left hU
      by_cases hI : G.IsMassMomentumSpanning p m (S (A ⊓ B))
      · have hδI : δ (A ⊓ B) = 1 := ite_eq_left hI; linarith
      · have hδI : δ (A ⊓ B) = 0 := ite_eq_right hI
        have hex : ∃ u v : V(G), p u ≠ 0 ∧ p v ≠ 0 ∧
            ¬ (G.restrict (S A ∩ S B)).Reachable u.1 v.1 := by
          by_contra hall; push Not at hall; apply hI; rw [hSi, isMassMomentumSpanning_iff]
          exact ⟨inter_subset_left.trans (image_val_subset_edgeSet G A),
            fun e hme ↦ ⟨((isMassMomentumSpanning_iff _ _ _ _).mp hA).2.1 e hme,
              ((isMassMomentumSpanning_iff _ _ _ _).mp hB).2.1 e hme⟩, hall⟩
        obtain ⟨u, v, hu, hv, hnr⟩ := hex
        have hrk_nat := rk_submod_strict_of_disconnect_inter (image_val_subset_edgeSet G A)
          (image_val_subset_edgeSet G B)
          (((isMassMomentumSpanning_iff _ _ _ _).mp hA).2.2 u v hu hv)
          (((isMassMomentumSpanning_iff _ _ _ _).mp hB).2.2 u v hu hv) hnr
        have hrk_strict : (G.cycleMatroid.rk (S A ∪ S B) : ℝ) +
            (G.cycleMatroid.rk (S A ∩ S B) : ℝ) + 1 ≤
            (G.cycleMatroid.rk (S A) : ℝ) + (G.cycleMatroid.rk (S B) : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hrk_nat
          push_cast at h; exact h
        have hcards : ((A ⊔ B).card : ℝ) + ((A ⊓ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast Finset.card_union_add_card_inter A B
        have hpsiA := zPsi_eq_card_sub_rk (G := G) A
        have hpsiB := zPsi_eq_card_sub_rk (G := G) B
        have hpsiU : G.zPsi (A ⊔ B) = ((A ⊔ B).card : ℝ) - (G.cycleMatroid.rk (S A ∪ S B) : ℝ) := by
          rw [← hSu]; exact zPsi_eq_card_sub_rk (G := G) (A ⊔ B)
        have hpsiI : G.zPsi (A ⊓ B) = ((A ⊓ B).card : ℝ) - (G.cycleMatroid.rk (S A ∩ S B) : ℝ) := by
          rw [← hSi]; exact zPsi_eq_card_sub_rk (G := G) (A ⊓ B)
        linarith
    · have hδB : δ B = 0 := ite_eq_right hB
      have hδAU : δ A ≤ δ (A ⊔ B) := hδ_mono Finset.subset_union_left
      linarith [hδ_nn (A ⊓ B)]
  · have hδA : δ A = 0 := ite_eq_right hA
    have hδBU : δ B ≤ δ (A ⊔ B) := hδ_mono Finset.subset_union_right
    linarith [hδ_nn (A ⊓ B)]

end SetFunctions

/-! ### 2. Exponent Supports, Kruskal Greedy Vertices, and Facet Presentation of `Ψ_G` -/

section SymanzikPsiPolytope

variable {α : Type u} {β : Type v} {G : Graph α β}

private noncomputable def indFinsupp {ι : Type*} (S : Finset ι) : ι →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 1

private lemma indFinsupp_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (e : ι) :
    indFinsupp S e = if e ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [indFinsupp]
  | @insert a s ha ih =>
    rw [indFinsupp, Finset.sum_insert ha, Finsupp.add_apply, ← indFinsupp, ih, Finsupp.single_apply]
    by_cases h : a = e
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

private lemma prod_X_eq_monomial_indFinsupp {ι : Type*} (S : Finset ι) :
    (∏ e ∈ S, (MvPolynomial.X e : MvPolynomial ι ℝ)) =
      MvPolynomial.monomial (indFinsupp S) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [indFinsupp, MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [indFinsupp, Finset.sum_insert ha]

private lemma toLp_exponentCast_indFinsupp {ι : Type*} (S : Finset ι) :
    WithLp.toLp 2 (MvPolynomial.exponentCast (indFinsupp S)) =
      PaperLib.GeneralizedPermutahedron.indicatorVec S := by
  classical
  ext e
  change ((indFinsupp S e : ℕ) : ℝ) = PaperLib.GeneralizedPermutahedron.indicatorVec S e
  rw [indFinsupp_apply, PaperLib.GeneralizedPermutahedron.indicatorVec_apply]
  split_ifs <;> simp

private lemma toLp_exponentCast_single {ι : Type*} (e₀ : ι) :
    WithLp.toLp 2 (MvPolynomial.exponentCast (Finsupp.single e₀ 1)) =
      PaperLib.GeneralizedPermutahedron.indicatorVec {e₀} := by
  simpa [indFinsupp] using toLp_exponentCast_indFinsupp ({e₀} : Finset ι)

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hpos : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun i hi ↦ hall i hi]

private lemma image_toLp_newtonPolytope {ι : Type*} (f : MvPolynomial ι ℝ) :
    WithLp.toLp 2 '' f.newtonPolytope =
      convexHull ℝ (WithLp.toLp 2 '' f.exponentSupport) := by
  let e : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  simpa [e, MvPolynomial.newtonPolytope_def] using e.image_convexHull f.exponentSupport

private lemma card_coEdgeFinset_eq_ncard_sdiff (G : Graph α β) [Fintype E(G)] (S : Set β) :
    (G.coEdgeFinset S).card = (E(G) \ S).ncard := by
  have himg : Subtype.val '' ((G.coEdgeFinset S : Finset E(G)) : Set E(G)) = E(G) \ S := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, mem_coEdgeFinset, mem_sdiff]
    exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ ⟨e.2, he⟩, fun ⟨hxE, hxS⟩ ↦ ⟨⟨x, hxE⟩, hxS, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma sum_indicatorVec_coEdgeFinset (G : Graph α β) [Fintype E(G)] (S : Set β)
    (γ : Finset E(G)) :
    ∑ e ∈ γ, PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset S) e =
      (γ.card : ℝ) - (((Subtype.val '' (γ : Set E(G))) ∩ S).ncard : ℝ) := by
  classical
  have hsum : ∑ e ∈ γ, PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset S) e =
      ((γ.filter (fun e : E(G) ↦ (e : β) ∉ S)).card : ℝ) := by
    simp only [PaperLib.GeneralizedPermutahedron.indicatorVec_apply, mem_coEdgeFinset,
      Finset.sum_boole]
  have hpart := Finset.card_filter_add_card_filter_not (s := γ) (fun e : E(G) ↦ (e : β) ∈ S)
  have himg : Subtype.val '' ((γ.filter (fun e : E(G) ↦ (e : β) ∈ S) : Finset E(G)) : Set E(G)) =
      (Subtype.val '' (γ : Set E(G))) ∩ S := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff]
    exact ⟨fun ⟨e, ⟨heγ, heS⟩, hxe⟩ ↦ ⟨⟨e, heγ, hxe⟩, hxe ▸ heS⟩,
      fun ⟨⟨e, heγ, hxe⟩, hxS⟩ ↦ ⟨e, ⟨heγ, hxe.symm ▸ hxS⟩, hxe⟩⟩
  have hncard : ((Subtype.val '' (γ : Set E(G))) ∩ S).ncard =
      (γ.filter (fun e : E(G) ↦ (e : β) ∈ S)).card := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hpartR : ((γ.filter (fun e : E(G) ↦ (e : β) ∈ S)).card : ℝ) +
      ((γ.filter (fun e : E(G) ↦ (e : β) ∉ S)).card : ℝ) = (γ.card : ℝ) := by
    exact_mod_cast hpart
  rw [hsum, hncard]; linarith

private lemma finsetRk_restrictSubtype_cycleMatroid (γ : Finset E(G)) :
    (G.cycleMatroid.restrictSubtype E(G)).finsetRk γ =
      G.cycleMatroid.rk (Subtype.val '' (γ : Set E(G))) := by
  let M : Matroid E(G) := G.cycleMatroid.restrictSubtype E(G)
  have hE : M.E = Set.univ := by simp [M, Matroid.restrictSubtype_ground]
  obtain ⟨I, hI⟩ := M.exists_isBasis (γ : Set E(G)) (by simp [hE])
  have hIM : M.finsetRk γ = I.ncard := by
    rw [Matroid.finsetRk_def, ← hI.encard_eq_eRk, Set.ncard_def]
  have hInd : G.cycleMatroid.Indep (Subtype.val '' I) :=
    Matroid.restrictSubtype_indep_iff.mp hI.indep
  obtain ⟨B, hB, hIB⟩ := hInd.subset_isBasis_of_subset (Set.image_mono hI.subset)
    ((image_val_subset_edgeSet G γ).trans G.cycleMatroid_ground.symm.subset)
  have hval_pre : Subtype.val '' (Subtype.val ⁻¹' B : Set E(G)) = B := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha,
      fun hx ↦ ⟨x, (image_val_subset_edgeSet G γ) (hB.subset hx), hx, rfl⟩⟩
  have hB' : M.Indep (Subtype.val ⁻¹' B) := by
    rw [Matroid.restrictSubtype_indep_iff, hval_pre]; exact hB.indep
  have hIsub : I ⊆ Subtype.val ⁻¹' B := fun e he ↦ hIB ⟨e, he, rfl⟩
  have hBsub : Subtype.val ⁻¹' B ⊆ (γ : Set E(G)) := fun e he ↦ by
    obtain ⟨z, hz, hze⟩ := hB.subset he; exact Subtype.ext hze.symm ▸ hz
  have hEq : Subtype.val '' I = B := by
    rw [hI.eq_of_subset_indep hB' hIsub hBsub, hval_pre]
  rw [hIM, hB.rk_eq_ncard, ← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Exact characterization of the Euclidean exponent support of `G.symanzikPsi`: a vector `v` lies
in `WithLp.toLp 2 '' G.symanzikPsi.exponentSupport` if and only if
`v = PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset T)` for some
`T ∈ G.spanningTreeSets`. -/
theorem mem_image_toLp_exponentSupport_symanzikPsi_iff (G : Graph α β) [Fintype E(G)]
    {v : EuclideanSpace ℝ E(G)} :
    v ∈ WithLp.toLp 2 '' G.symanzikPsi.exponentSupport ↔
      ∃ T ∈ G.spanningTreeSets, v =
        PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset T) := by
  classical
  have hcoeff : ∀ d : E(G) →₀ ℕ, G.symanzikPsi.coeff d =
      ∑ T ∈ G.finite_spanningTreeSets.toFinset,
        if indFinsupp (G.coEdgeFinset T) = d then (1 : ℝ) else 0 := fun d ↦ by
    rw [symanzikPsi_def, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [prod_X_eq_monomial_indFinsupp, MvPolynomial.coeff_monomial]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hx
    have hne : G.symanzikPsi.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hcoeff d] at hne
    have hex : ∃ T ∈ G.finite_spanningTreeSets.toFinset,
        (if indFinsupp (G.coEdgeFinset T) = d then (1 : ℝ) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    obtain ⟨T, hT, hTd⟩ := hex
    have heq : indFinsupp (G.coEdgeFinset T) = d := by
      by_contra h; exact hTd (ite_eq_right h)
    exact ⟨T, G.finite_spanningTreeSets.mem_toFinset.mp hT, by
      rw [← heq, toLp_exponentCast_indFinsupp]⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨MvPolynomial.exponentCast (indFinsupp (G.coEdgeFinset T)), ?_,
      toLp_exponentCast_indFinsupp _⟩
    rw [MvPolynomial.exponentCast_mem_exponentSupport_iff, MvPolynomial.mem_support_iff, hcoeff]
    have hpos : (0 : ℝ) < ∑ T' ∈ G.finite_spanningTreeSets.toFinset,
        if indFinsupp (G.coEdgeFinset T') = indFinsupp (G.coEdgeFinset T) then (1 : ℝ) else 0 :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) <| by
        have hle := Finset.single_le_sum
          (f := fun T' ↦ if indFinsupp (G.coEdgeFinset T') = indFinsupp (G.coEdgeFinset T)
            then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (G.finite_spanningTreeSets.mem_toFinset.mpr hT)
        simpa using hle
    exact hpos.ne'

/-- **Kruskal greedy vertex for `zPsi`**: on a finite connected multigraph `G`, for every
edge ordering `σ : Fin n ≃ E(G)`, the greedy vector `greedyVertex σ G.zPsi` equals the co-edge
indicator `indicatorVec (G.coEdgeFinset T_σ)` of the Kruskal spanning tree `T_σ`. -/
theorem greedyVertex_zPsi_eq_indicatorVec (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) {n : ℕ} (σ : Fin n ≃ E(G)) :
    let M : Matroid E(G) := G.cycleMatroid.restrictSubtype E(G)
    let Tfin : Finset E(G) := greedyFinset {S : Finset E(G) | M.Indep (S : Set E(G))} σ
    let Tσ : Set β := Subtype.val '' (Tfin : Set E(G))
    Tσ ∈ G.spanningTreeSets ∧
      PaperLib.GeneralizedPermutahedron.greedyVertex σ G.zPsi =
        PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset Tσ) := by
  classical
  intro M Tfin Tσ
  have hBaseM : M.IsBase (Tfin : Set E(G)) := M.isBase_greedyFinset σ
  have hTσ : Tσ ∈ G.spanningTreeSets := by
    rw [hG.mem_spanningTreeSets_iff_isBase, ← Matroid.isBasis_ground_iff, G.cycleMatroid_ground]
    have hBasis' := Matroid.restrictSubtype_isBase_iff.mp hBaseM
    rwa [Matroid.isBasis'_iff_isBasis_inter_ground, G.cycleMatroid_ground, Set.inter_self]
      at hBasis'
  refine ⟨hTσ, ?_⟩
  have hco_mem : ∀ e : E(G), e ∈ G.coEdgeFinset Tσ ↔ e ∉ Tfin := fun e ↦ by
    rw [mem_coEdgeFinset]; simp [Tσ, Subtype.val_injective.mem_set_image]
  have hpref : ∀ k : Fin (n + 1),
      G.zPsi (chainPrefix σ k) =
        (((chainPrefix σ k).filter (fun e : E(G) ↦ e ∉ Tfin)).card : ℝ) := fun k ↦ by
    rw [zPsi_eq_card_sub_rk, ← finsetRk_restrictSubtype_cycleMatroid (chainPrefix σ k),
      ← M.card_greedyChain_indep_eq_finsetRk σ k, ← greedyFinset_inter_chainPrefix]
    have hpart := Finset.card_filter_add_card_filter_not (s := chainPrefix σ k) (· ∈ Tfin)
    have hinter : Tfin ∩ chainPrefix σ k = (chainPrefix σ k).filter (· ∈ Tfin) := by
      ext e; simp [and_comm]
    have hpartR : (((chainPrefix σ k).filter (· ∈ Tfin)).card : ℝ) +
        (((chainPrefix σ k).filter (· ∉ Tfin)).card : ℝ) = ((chainPrefix σ k).card : ℝ) := by
      exact_mod_cast hpart
    rw [hinter]; linarith
  ext e
  obtain ⟨k, rfl⟩ := σ.surjective e
  rw [PaperLib.GeneralizedPermutahedron.greedyVertex_apply_sigma, hpref k.succ, hpref k.castSucc,
    chainPrefix_succ, PaperLib.GeneralizedPermutahedron.indicatorVec_apply]
  by_cases hk : σ k ∈ Tfin
  · have hnot : σ k ∉ G.coEdgeFinset Tσ := (hco_mem (σ k)).not.mpr (not_not.mpr hk)
    rw [Finset.filter_insert, ite_eq_right (not_not.mpr hk), sub_self, ite_eq_right hnot]
  · have hmem : σ k ∈ G.coEdgeFinset Tσ := (hco_mem (σ k)).mpr hk
    rw [Finset.filter_insert, ite_eq_left hk, Finset.card_insert_of_notMem
      (fun h ↦ notMem_chainPrefix_castSucc σ k (Finset.mem_filter.mp h).1),
      Nat.cast_add, Nat.cast_one, add_sub_cancel_left, ite_eq_left hmem]

private lemma indicatorVec_coEdgeFinset_spanningTree_mem_basePolyhedron [Finite V(G)]
    [Fintype E(G)] (hG : G.Connected) {T : Set β} (hT : T ∈ G.spanningTreeSets) :
    PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset T) ∈
      PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi := by
  classical
  rw [PaperLib.GeneralizedPermutahedron.mem_basePolyhedron_iff]
  refine ⟨?_, fun γ ↦ ?_⟩
  · rw [zPsi_univ, firstBetti_eq_card_sdiff_spanningTree hT, ← card_coEdgeFinset_eq_ncard_sdiff]
    simp only [PaperLib.GeneralizedPermutahedron.indicatorVec_apply, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  · rw [zPsi_eq_card_sub_rk, sum_indicatorVec_coEdgeFinset]
    have hIndI : G.cycleMatroid.Indep ((Subtype.val '' (γ : Set E(G))) ∩ T) :=
      (hG.mem_spanningTreeSets_iff_isBase.mp hT).indep.subset inter_subset_right
    have hrk : ((Subtype.val '' (γ : Set E(G))) ∩ T).ncard ≤
        G.cycleMatroid.rk (Subtype.val '' (γ : Set E(G))) := by
      rw [← hIndI.rk_eq_ncard]; exact G.cycleMatroid.rk_mono inter_subset_left
    have hrkR : (((Subtype.val '' (γ : Set E(G))) ∩ T).ncard : ℝ) ≤
        (G.cycleMatroid.rk (Subtype.val '' (γ : Set E(G))) : ℝ) := by exact_mod_cast hrk
    linarith

/-- **Facet presentation of the Newton polytope of `Ψ_G`**: on any finite connected multigraph `G`,
the Euclidean Newton polytope `WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope` equals the
supermodular base polyhedron `PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi`. -/
theorem newtonPolytope_symanzikPsi_eq_basePolyhedron (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) :
    WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope =
      PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi := by
  classical
  rw [image_toLp_newtonPolytope]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (PaperLib.GeneralizedPermutahedron.convex_basePolyhedron G.zPsi)
    intro v hv
    obtain ⟨T, hT, rfl⟩ := (G.mem_image_toLp_exponentSupport_symanzikPsi_iff).mp hv
    exact indicatorVec_coEdgeFinset_spanningTree_mem_basePolyhedron hG hT
  · rw [PaperLib.GeneralizedPermutahedron.basePolyhedron_eq_convexHull_greedyVertex G.zPsi_empty
      G.isSupermodular_zPsi]
    refine convexHull_mono ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨hTσ, hEq⟩ := G.greedyVertex_zPsi_eq_indicatorVec hG σ
    exact (G.mem_image_toLp_exponentSupport_symanzikPsi_iff).mpr ⟨_, hTσ, hEq⟩

/-- On any finite connected multigraph `G`, the Euclidean Newton polytope of `Ψ_G` is a generalized
permutahedron. -/
theorem isGeneralizedPermutahedron_newtonPolytope_symanzikPsi (G : Graph α β) [Finite V(G)]
    [Fintype E(G)] (hG : G.Connected) :
    PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
      (WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope) := by
  classical
  rw [G.newtonPolytope_symanzikPsi_eq_basePolyhedron hG]
  exact PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_basePolyhedron G.zPsi_empty
    G.isSupermodular_zPsi

end SymanzikPsiPolytope

/-! ### 3. Exponent Support, Extended Kruskal Vertices, and Facet Presentation of `Φ_G` -/

section SymanzikPhiPolytope

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Exact characterization of the Euclidean exponent support of `G.symanzikPhi p m`: a vector `v`
lies in `WithLp.toLp 2 '' (G.symanzikPhi p m).exponentSupport` if and only if either
`v = indicatorVec (G.coEdgeFinset F)` for a spanning 2-forest `F` with `0 < twoForestMomentumSq p F`
or `v = indicatorVec (G.coEdgeFinset T) + indicatorVec {e}` for a spanning tree `T` and a massive
edge `e` (`m e ≠ 0`). -/
theorem mem_image_toLp_exponentSupport_symanzikPhi_iff {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ)
    {v : EuclideanSpace ℝ E(G)} :
    v ∈ WithLp.toLp 2 '' (G.symanzikPhi p m).exponentSupport ↔
      (∃ F ∈ G.spanningTwoForestSets, 0 < G.twoForestMomentumSq p F ∧
        v = PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset F)) ∨
      (∃ T ∈ G.spanningTreeSets, ∃ e : E(G), m e ≠ 0 ∧
        v = PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset T) +
          PaperLib.GeneralizedPermutahedron.indicatorVec {e}) := by
  classical
  have hmass_expand :
      G.symanzikPsi * (∑ e : E(G), MvPolynomial.C (m e ^ 2) * MvPolynomial.X e) =
        ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e : E(G),
          MvPolynomial.monomial (indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1) (m e ^ 2) := by
    rw [symanzikPsi_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [prod_X_eq_monomial_indFinsupp, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hcoeff : ∀ d : E(G) →₀ ℕ, (G.symanzikPhi p m).coeff d =
      (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        if indFinsupp (G.coEdgeFinset F) = d then G.twoForestMomentumSq p F else 0) +
      (∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e : E(G),
        if indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1 = d then m e ^ 2 else 0) := fun d ↦ by
    rw [symanzikPhi_def, hmass_expand, AddMonoidAlgebra.coeff_add]
    change (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        MvPolynomial.C (G.twoForestMomentumSq p F) *
          ∏ e ∈ G.coEdgeFinset F, MvPolynomial.X e).coeff d +
      (∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e : E(G),
        MvPolynomial.monomial
          (indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1) (m e ^ 2)).coeff d = _
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    congr 1
    · refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, prod_X_eq_monomial_indFinsupp, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun e _ ↦ MvPolynomial.coeff_monomial _ _ _
  have hterm1_nn : ∀ d, 0 ≤ ∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
      if indFinsupp (G.coEdgeFinset F) = d then G.twoForestMomentumSq p F else 0 := fun d ↦
    Finset.sum_nonneg fun F _ ↦ by
      split_ifs
      · exact G.twoForestMomentumSq_nonneg p F
      · exact le_rfl
  have hterm2_nn : ∀ d, 0 ≤ ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e : E(G),
      if indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1 = d then m e ^ 2 else 0 := fun d ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hx
    have hpos : 0 < (G.symanzikPhi p m).coeff d :=
      lt_of_le_of_ne (G.coeff_symanzikPhi_nonneg p m d)
        (Ne.symm (MvPolynomial.mem_support_iff.mp hd))
    rw [hcoeff d] at hpos
    by_cases h1 : 0 < ∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        if indFinsupp (G.coEdgeFinset F) = d then G.twoForestMomentumSq p F else 0
    · obtain ⟨F, hF, hFpos⟩ := exists_pos_of_sum_pos h1
      have hFd : indFinsupp (G.coEdgeFinset F) = d := by
        by_contra h; rw [ite_eq_right h] at hFpos; exact lt_irrefl 0 hFpos
      rw [ite_eq_left hFd] at hFpos
      exact Or.inl ⟨F, G.finite_spanningTwoForestSets.mem_toFinset.mp hF, hFpos, by
        rw [← hFd, toLp_exponentCast_indFinsupp]⟩
    · obtain ⟨T, hT, hTpos⟩ := exists_pos_of_sum_pos (by linarith :
        0 < ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e : E(G),
          if indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1 = d then m e ^ 2 else 0)
      obtain ⟨e, -, hepos⟩ := exists_pos_of_sum_pos hTpos
      have hTd : indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1 = d := by
        by_contra h; rw [ite_eq_right h] at hepos; exact lt_irrefl 0 hepos
      rw [ite_eq_left hTd] at hepos
      refine Or.inr ⟨T, G.finite_spanningTreeSets.mem_toFinset.mp hT, e,
        fun h0 ↦ by simp [h0] at hepos, ?_⟩
      rw [← hTd, MvPolynomial.exponentCast_add, WithLp.toLp_add,
        toLp_exponentCast_indFinsupp, toLp_exponentCast_single]
  · rintro (⟨F, hF, hFpos, rfl⟩ | ⟨T, hT, e, hme, rfl⟩)
    · refine ⟨MvPolynomial.exponentCast (indFinsupp (G.coEdgeFinset F)), ?_,
        toLp_exponentCast_indFinsupp _⟩
      rw [MvPolynomial.exponentCast_mem_exponentSupport_iff, MvPolynomial.mem_support_iff, hcoeff]
      have hle := Finset.single_le_sum
        (f := fun F' ↦ if indFinsupp (G.coEdgeFinset F') = indFinsupp (G.coEdgeFinset F)
          then G.twoForestMomentumSq p F' else 0)
        (fun F' _ ↦ by
          split_ifs
          · exact G.twoForestMomentumSq_nonneg p F'
          · exact le_rfl)
        (G.finite_spanningTwoForestSets.mem_toFinset.mpr hF)
      simp only [↓reduceIte] at hle
      linarith [hterm2_nn (indFinsupp (G.coEdgeFinset F))]
    · let d : E(G) →₀ ℕ := indFinsupp (G.coEdgeFinset T) + Finsupp.single e 1
      refine ⟨MvPolynomial.exponentCast d, ?_, by
        rw [MvPolynomial.exponentCast_add, WithLp.toLp_add,
          toLp_exponentCast_indFinsupp, toLp_exponentCast_single]⟩
      rw [MvPolynomial.exponentCast_mem_exponentSupport_iff, MvPolynomial.mem_support_iff, hcoeff]
      have hinner := Finset.single_le_sum
        (f := fun e' ↦ if indFinsupp (G.coEdgeFinset T) + Finsupp.single e' 1 = d
          then m e' ^ 2 else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ e)
      simp only [d, ↓reduceIte] at hinner
      have houter := Finset.single_le_sum
        (f := fun T' ↦ ∑ e' : E(G),
          if indFinsupp (G.coEdgeFinset T') + Finsupp.single e' 1 = d then m e' ^ 2 else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        (G.finite_spanningTreeSets.mem_toFinset.mpr hT)
      have hsq : 0 < m e ^ 2 := sq_pos_of_ne_zero hme
      linarith [hterm1_nn d]

private lemma indicatorVec_coEdgeFinset_twoForest_mem_basePolyhedron {E : Type*}
    [NormedAddCommGroup E] [Fintype V(G)] [Fintype E(G)] (hG : G.Connected)
    {p : V(G) → E} (hp : ∑ v : V(G), p v = 0) (m : E(G) → ℝ)
    {F : Set β} (hF : F ∈ G.spanningTwoForestSets) (hFpos : 0 < G.twoForestMomentumSq p F) :
    PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset F) ∈
      PaperLib.GeneralizedPermutahedron.basePolyhedron (G.zPhi p m) := by
  classical
  rw [PaperLib.GeneralizedPermutahedron.mem_basePolyhedron_iff]
  refine ⟨?_, fun γ ↦ ?_⟩
  · rw [G.zPhi_univ hG, ← Nat.cast_one, ← Nat.cast_add,
      ← ncard_sdiff_of_mem_spanningTwoForestSets hG hF, ← card_coEdgeFinset_eq_ncard_sdiff]
    simp only [PaperLib.GeneralizedPermutahedron.indicatorVec_apply, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  · rw [zPhi_def, zPsi_eq_card_sub_rk, sum_indicatorVec_coEdgeFinset]
    let Sγ : Set β := Subtype.val '' (γ : Set E(G))
    have hSγE : Sγ ⊆ E(G) := image_val_subset_edgeSet G γ
    have hIndI : G.cycleMatroid.Indep (Sγ ∩ F) :=
      (cycleMatroid_indep_iff.mpr ⟨hF.1, hF.2.1⟩).subset inter_subset_right
    have hrk_le : (Sγ ∩ F).ncard ≤ G.cycleMatroid.rk Sγ := by
      rw [← hIndI.rk_eq_ncard]; exact G.cycleMatroid.rk_mono inter_subset_left
    split_ifs with hmm
    · have hrk_lt : (Sγ ∩ F).ncard < G.cycleMatroid.rk Sγ := by
        refine lt_of_le_of_ne hrk_le fun hEq ↦ ?_
        obtain ⟨B, hB, hIB⟩ := hIndI.subset_isBasis_of_subset inter_subset_left
          (hSγE.trans G.cycleMatroid_ground.symm.subset)
        have hEqB : Sγ ∩ F = B := Set.eq_of_subset_of_ncard_le hIB (by rw [hEq, hB.rk_eq_ncard])
          ((Set.toFinite E(G)).subset (hB.subset.trans hSγE))
        have hSF := isSpanningForest_of_isBasis hSγE (hEqB ▸ hB)
        have hzero : G.twoForestMomentumSq p F = 0 := by
          by_cases hex : ∃ u : V(G), p u ≠ 0
          · obtain ⟨u, hu⟩ := hex
            rw [G.twoForestMomentumSq_eq_sum_of_mem_component hp hF u]
            have hsum_eq :
                (∑ v : V(G), @ite E ((G.restrict F).Reachable u.1 v.1)
                  (Classical.propDecidable _) (p v) 0) = ∑ v : V(G), p v :=
              Finset.sum_congr rfl fun v _ ↦ by
                by_cases hv : p v = 0
                · split_ifs <;> simp [hv]
                · exact ite_eq_left <|
                    (hSF.reachable_iff.mpr (((isMassMomentumSpanning_iff _ _ _ _).mp hmm).2.2
                      u v hu hv)).mono (G.restrict_mono_right Set.inter_subset_right)
            rw [hsum_eq, hp, norm_zero, sq_eq_zero_iff]
          · push Not at hex; rw [twoForestMomentumSq_def]; split_ifs <;> simp [hex]
        linarith
      have hrk_ltR : ((Sγ ∩ F).ncard : ℝ) + 1 ≤ (G.cycleMatroid.rk Sγ : ℝ) := by
        exact_mod_cast hrk_lt
      linarith
    · have hrk_leR : ((Sγ ∩ F).ncard : ℝ) ≤ (G.cycleMatroid.rk Sγ : ℝ) := by exact_mod_cast hrk_le
      linarith

private lemma indicatorVec_massTerm_mem_basePolyhedron {E : Type*} [Zero E]
    [Finite V(G)] [Fintype E(G)] (hG : G.Connected) (p : V(G) → E) (m : E(G) → ℝ)
    {T : Set β} (hT : T ∈ G.spanningTreeSets) {e₀ : E(G)} (hm₀ : m e₀ ≠ 0) :
    PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset T) +
        PaperLib.GeneralizedPermutahedron.indicatorVec {e₀} ∈
      PaperLib.GeneralizedPermutahedron.basePolyhedron (G.zPhi p m) := by
  classical
  have hTmem := indicatorVec_coEdgeFinset_spanningTree_mem_basePolyhedron hG hT
  rw [PaperLib.GeneralizedPermutahedron.mem_basePolyhedron_iff] at hTmem ⊢
  refine ⟨?_, fun γ ↦ ?_⟩
  · simp only [PiLp.add_apply, Finset.sum_add_distrib, hTmem.1, zPsi_univ, G.zPhi_univ hG]
    congr 1
    rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [he]) (by simp)]
    simp
  · rw [zPhi_def]; simp only [PiLp.add_apply, Finset.sum_add_distrib]
    have hpsi := hTmem.2 γ
    have he₀_sum : ∑ e ∈ γ, PaperLib.GeneralizedPermutahedron.indicatorVec ({e₀} : Finset E(G)) e =
        if e₀ ∈ γ then 1 else 0 := by
      by_cases h : e₀ ∈ γ
      · rw [ite_eq_left h, Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [he])
          (fun hnot ↦ absurd h hnot)]
        simp
      · rw [ite_eq_right h, Finset.sum_eq_zero fun e he ↦ by
          simp [show e ≠ e₀ from fun h' ↦ h (h' ▸ he)]]
    rw [he₀_sum]
    split_ifs with hmm hmem
    · linarith
    · exfalso
      obtain ⟨e', he'γ, he'eq⟩ := ((isMassMomentumSpanning_iff _ _ _ _).mp hmm).2.1 e₀ hm₀
      exact hmem (Subtype.ext he'eq ▸ he'γ)
    · linarith
    · linarith

private lemma exists_mm_transition_step {E : Type*} [AddCommMonoid E] [Fintype V(G)]
    (hG : G.Connected) {p : V(G) → E} (hp : ∑ v : V(G), p v = 0) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) {n : ℕ} (σ : Fin n ≃ E(G)) :
    let δ : Finset E(G) → ℝ := fun γ ↦
      @ite ℝ (G.IsMassMomentumSpanning p m (Subtype.val '' (γ : Set E(G))))
        (Classical.propDecidable _) 1 0
    ∃ kStar : Fin n,
      ¬ G.IsMassMomentumSpanning p m (Subtype.val '' (chainPrefix σ kStar.castSucc : Set E(G))) ∧
      G.IsMassMomentumSpanning p m (Subtype.val '' (chainPrefix σ kStar.succ : Set E(G))) ∧
      PaperLib.GeneralizedPermutahedron.greedyVertex σ δ =
        PaperLib.GeneralizedPermutahedron.indicatorVec {σ kStar} := by
  classical
  have : Fintype E(G) := Fintype.ofEquiv (Fin n) σ
  intro δ
  let P : Fin (n + 1) → Prop := fun k ↦
    G.IsMassMomentumSpanning p m (Subtype.val '' (chainPrefix σ k : Set E(G)))
  have hP0 : ¬ P 0 := by
    simpa only [P, chainPrefix_zero, Finset.coe_empty, Set.image_empty] using
      G.not_isMassMomentumSpanning_empty hp hact
  have hPlast : P (Fin.last n) := by
    simpa only [P, chainPrefix_last, image_val_univ] using isMassMomentumSpanning_edgeSet hG p m
  have hPmono : ∀ {j k : Fin (n + 1)}, j ≤ k → P j → P k := fun {j k} hjk hj ↦
    hj.mono (Set.image_mono (Finset.coe_subset.mpr (chainPrefix_mono σ hjk)))
      (image_val_subset_edgeSet G _)
  let J : Finset (Fin (n + 1)) := Finset.univ.filter P
  have hJne : J.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlast⟩⟩
  let j₀ : Fin (n + 1) := J.min' hJne
  have hj₀P : P j₀ := (Finset.mem_filter.mp (Finset.min'_mem J hJne)).2
  have hj₀_pos : 0 < j₀.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hP0 ((show j₀ = 0 from Fin.ext h0) ▸ hj₀P)
  let kStar : Fin n := ⟨j₀.val - 1, by omega⟩
  have hkStar_succ : kStar.succ = j₀ := Fin.ext (by simp [kStar]; omega)
  have hkStar_not : ¬ P kStar.castSucc := fun h ↦ by
    have hle := Finset.min'_le J kStar.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlt : kStar.castSucc < j₀ :=
      Fin.lt_def.mpr (show kStar.val < j₀.val by dsimp [kStar]; omega)
    exact (not_le_of_gt hlt) hle
  have hkStar_yes : P kStar.succ := hkStar_succ ▸ hj₀P
  refine ⟨kStar, hkStar_not, hkStar_yes, ?_⟩
  ext e
  obtain ⟨k, rfl⟩ := σ.surjective e
  rw [PaperLib.GeneralizedPermutahedron.greedyVertex_apply_sigma,
    PaperLib.GeneralizedPermutahedron.indicatorVec_apply]
  dsimp only [δ]
  rcases lt_trichotomy k kStar with hlt | rfl | hgt
  · have hle : k.succ ≤ kStar.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
    have h1 : ¬ P k.succ := fun h ↦ hkStar_not (hPmono hle h)
    have h2 : ¬ P k.castSucc := fun h ↦ h1 (hPmono (Fin.castSucc_le_succ k) h)
    have hnot : σ k ∉ ({σ kStar} : Finset E(G)) := by simp [ne_of_lt hlt]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot, sub_self]
  · have hmem : σ kStar ∈ ({σ kStar} : Finset E(G)) := Finset.mem_singleton_self _
    rw [ite_eq_left hkStar_yes, ite_eq_right hkStar_not, ite_eq_left hmem, sub_zero]
  · have hle : kStar.succ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)
    have h1 : P k.castSucc := hPmono hle hkStar_yes
    have h2 : P k.succ := hPmono (Fin.castSucc_le_succ k) h1
    have hnot : σ k ∉ ({σ kStar} : Finset E(G)) := by simp [ne_of_gt hgt]
    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right hnot, sub_self]

/-- **Extended Kruskal greedy vertex for `zPhi`**: on a finite connected multigraph `G` with
non-exceptional incoming momenta `p` and edge masses `m` having at least one nonzero mass or
nonzero momentum, every greedy vertex `greedyVertex σ (G.zPhi p m)` lies in the Euclidean exponent
support `WithLp.toLp 2 '' (G.symanzikPhi p m).exponentSupport`. -/
theorem greedyVertex_zPhi_mem_exponentSupport {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) {p : V(G) → E}
    (hnonex : G.IsNonExceptionalMomenta p) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0))
    {n : ℕ} (σ : Fin n ≃ E(G)) :
    PaperLib.GeneralizedPermutahedron.greedyVertex σ (G.zPhi p m) ∈
      WithLp.toLp 2 '' (G.symanzikPhi p m).exponentSupport := by
  classical
  let M : Matroid E(G) := G.cycleMatroid.restrictSubtype E(G)
  let Tfin : Finset E(G) := greedyFinset {S : Finset E(G) | M.Indep (S : Set E(G))} σ
  let Tσ : Set β := Subtype.val '' (Tfin : Set E(G))
  let δ : Finset E(G) → ℝ := fun γ ↦
    @ite ℝ (G.IsMassMomentumSpanning p m (Subtype.val '' (γ : Set E(G))))
      (Classical.propDecidable _) 1 0
  have hzPhi_eq : G.zPhi p m = G.zPsi + δ := funext fun γ ↦ G.zPhi_def p m γ
  obtain ⟨hTσ, hPsi_eq⟩ := G.greedyVertex_zPsi_eq_indicatorVec hG σ
  obtain ⟨kStar, hkStar_not, hkStar_yes, hδ_greedy⟩ :=
    exists_mm_transition_step hG hnonex.1 m hact σ
  let eStar : E(G) := σ kStar
  have hw_eq : PaperLib.GeneralizedPermutahedron.greedyVertex σ (G.zPhi p m) =
      PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset Tσ) +
        PaperLib.GeneralizedPermutahedron.indicatorVec {eStar} := by
    rw [hzPhi_eq, PaperLib.GeneralizedPermutahedron.greedyVertex_add, hPsi_eq, hδ_greedy]
  rw [G.mem_image_toLp_exponentSupport_symanzikPhi_iff, hw_eq]
  by_cases hmStar : m eStar ≠ 0
  · exact Or.inr ⟨Tσ, hTσ, eStar, hmStar, rfl⟩
  · push Not at hmStar
    let A : Finset E(G) := chainPrefix σ kStar.castSucc
    let A' : Finset E(G) := chainPrefix σ kStar.succ
    let SA : Set β := Subtype.val '' (A : Set E(G))
    let SA' : Set β := Subtype.val '' (A' : Set E(G))
    have hSA'_eq : SA' = insert eStar.1 SA := by
      simp only [SA', SA, A', A, chainPrefix_succ, Finset.coe_insert, Set.image_insert_eq, eStar]
    have hmassA : ∀ e : E(G), m e ≠ 0 → e.1 ∈ SA := fun e hme ↦ by
      have heA' : e.1 ∈ SA' := ((isMassMomentumSpanning_iff _ _ _ _).mp hkStar_yes).2.1 e hme
      rw [hSA'_eq, Set.mem_insert_iff] at heA'
      exact heA'.resolve_left fun heq ↦ hme (Subtype.ext heq ▸ hmStar)
    have hex : ∃ u v : V(G), p u ≠ 0 ∧ p v ≠ 0 ∧ ¬ (G.restrict SA).Reachable u.1 v.1 := by
      by_contra hall; push Not at hall
      exact hkStar_not ⟨image_val_subset_edgeSet G A, hmassA, hall⟩
    obtain ⟨u, v, hu, hv, hnrA⟩ := hex
    have hrA' : (G.restrict SA').Reachable u.1 v.1 :=
      ((isMassMomentumSpanning_iff _ _ _ _).mp hkStar_yes).2.2 u v hu hv
    let Gk : Finset E(G) := greedyChain {S : Finset E(G) | M.Indep (S : Set E(G))} σ kStar.castSucc
    let Gk' : Finset E(G) := greedyChain {S : Finset E(G) | M.Indep (S : Set E(G))} σ kStar.succ
    have hGk_sub : Gk ⊆ A := greedyChain_subset_chainPrefix _ σ kStar.castSucc
    have hGk_indep : G.cycleMatroid.Indep (Subtype.val '' (Gk : Set E(G))) :=
      Matroid.restrictSubtype_indep_iff.mp (M.indep_greedyChain σ kStar.castSucc)
    have heStar_in_Gk' : eStar ∈ Gk' := by
      by_contra hnot
      have hnotFor : ¬ (G.restrict (insert eStar.1 (Subtype.val '' (Gk : Set E(G))))).IsForest := by
        intro hFor
        have hInd : M.Indep ((insert eStar Gk : Finset E(G)) : Set E(G)) := by
          rw [Matroid.restrictSubtype_indep_iff, Finset.coe_insert, Set.image_insert_eq,
            cycleMatroid_indep_iff]
          exact ⟨Set.insert_subset eStar.2 (image_val_subset_edgeSet G Gk), hFor⟩
        have hstep : Gk' = insert eStar Gk := greedyChain_succ_of_mem hInd
        exact hnot (hstep ▸ Finset.mem_insert_self eStar Gk)
      have heStar_not_Gk : eStar.1 ∉ Subtype.val '' (Gk : Set E(G)) := by
        rintro ⟨e, heGk, heq⟩
        have : eStar ∈ Gk := (Subtype.ext heq) ▸ heGk
        exact notMem_chainPrefix_castSucc σ kStar (hGk_sub this)
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet eStar.2
      have hrab_A : (G.restrict SA).Reachable a b :=
        ((cycleMatroid_indep_iff.mp hGk_indep).2.reachable_restrict_of_not_isForest_insert
          hab heStar_not_Gk hnotFor).mono
          (G.restrict_mono_right (Set.image_mono (Finset.coe_subset.mpr hGk_sub)))
      refine hnrA (reachable_of_forall_isLink (by simp) (fun {f x y} hf ↦ ?_) hrA')
      rw [restrict_isLink, hSA'_eq, Set.mem_insert_iff] at hf
      rcases hf.1 with rfl | hfA
      · rcases hf.2.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hrab_A
        · exact hrab_A.symm
      · exact IsLink.reachable (e := f) (⟨hfA, hf.2⟩ : (G.restrict SA).IsLink f x y)
    have heStar_Tσ : eStar.1 ∈ Tσ :=
      Set.mem_image_of_mem Subtype.val (greedyChain_mono _ σ (Fin.le_last kStar.succ) heStar_in_Gk')
    let F : Set β := Tσ \ {eStar.1}
    have hF : F ∈ G.spanningTwoForestSets :=
      (mem_spanningTwoForestSets_iff_exists_spanningTree hG).mpr ⟨Tσ, hTσ, eStar.1, heStar_Tσ, rfl⟩
    have hcoF : PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset F) =
        PaperLib.GeneralizedPermutahedron.indicatorVec (G.coEdgeFinset Tσ) +
          PaperLib.GeneralizedPermutahedron.indicatorVec {eStar} := by
      ext e
      simp only [PiLp.add_apply, PaperLib.GeneralizedPermutahedron.indicatorVec_apply,
        mem_coEdgeFinset, F,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_singleton]
      by_cases he : e = eStar
      · subst he; simp [heStar_Tσ]
      · have hval : e.1 ≠ eStar.1 := fun h ↦ he (Subtype.ext h)
        by_cases heT : e.1 ∈ Tσ <;> simp [he, hval, heT]
    have hGk'_basis : G.cycleMatroid.IsBasis (Subtype.val '' (Gk' : Set E(G))) SA' := by
      have hInd' : G.cycleMatroid.Indep (Subtype.val '' (Gk' : Set E(G))) :=
        Matroid.restrictSubtype_indep_iff.mp (M.indep_greedyChain σ kStar.succ)
      obtain ⟨B, hB, hGk'B⟩ := hInd'.subset_isBasis_of_subset
        (Set.image_mono (Finset.coe_subset.mpr (greedyChain_subset_chainPrefix _ σ kStar.succ)))
        ((image_val_subset_edgeSet G A').trans G.cycleMatroid_ground.symm.subset)
      have hcard' : (Subtype.val '' (Gk' : Set E(G))).ncard = B.ncard := by
        rw [ncard_image_val, M.card_greedyChain_indep_eq_finsetRk σ kStar.succ,
          finsetRk_restrictSubtype_cycleMatroid, hB.rk_eq_ncard]
      rwa [Set.eq_of_subset_of_ncard_le hGk'B hcard'.ge
        ((Set.toFinite E(G)).subset (hB.subset.trans (image_val_subset_edgeSet G A')))]
    obtain ⟨p₁, hp₁⟩ :=
      ((isSpanningForest_of_isBasis (image_val_subset_edgeSet G A') hGk'_basis).reachable_iff.mpr
        hrA').exists_isPath
    have heStar_in_p₁ : eStar.1 ∈ p₁.edges := by
      by_contra hnot
      have hsubSA : Subtype.val '' (Gk' : Set E(G)) \ {eStar.1} ⊆ SA := fun f ⟨hf, hne⟩ ↦
        (hSA'_eq ▸ hGk'_basis.subset hf).resolve_left hne
      have hrDiff : (G.restrict (Subtype.val '' (Gk' : Set E(G)) \ {eStar.1})).Reachable u.1 v.1 :=
        (p₁.transfer (G.restrict_mono_right Set.sdiff_subset) fun g hg ↦ by
          have hg' := p₁.edges_subset_edgeSet hg
          rw [edgeSet_restrict] at hg' ⊢
          exact ⟨hg'.1, hg'.2, fun hge ↦ hnot (hge ▸ hg)⟩).reachable (by simp [u.2])
      exact hnrA (hrDiff.mono (G.restrict_mono_right hsubSA))
    have hnrF : ¬ (G.restrict F).Reachable u.1 v.1 := fun hrF ↦ by
      obtain ⟨p₂, hp₂⟩ := hrF.exists_isPath
      have hle₁ : G.restrict (Subtype.val '' (Gk' : Set E(G))) ≤ G.restrict Tσ :=
        G.restrict_mono_right (Set.image_mono (Finset.coe_subset.mpr
          (greedyChain_mono _ σ (Fin.le_last kStar.succ))))
      have hle₂ : G.restrict F ≤ G.restrict Tσ := G.restrict_mono_right Set.sdiff_subset
      have hedges : p₁.edges = p₂.edges := by
        have h := congrArg Walk.edges
          (hTσ.2.isTree.isForest.eq_of_isPath (hp₁.mapLe hle₁) (hp₂.mapLe hle₂))
        rwa [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges] at h
      have he₂ := p₂.edges_subset_edgeSet (hedges ▸ heStar_in_p₁)
      rw [edgeSet_restrict] at he₂
      exact he₂.2.2 rfl
    have hFpos : 0 < G.twoForestMomentumSq p F := by
      rw [G.twoForestMomentumSq_eq_sum_of_mem_component hnonex.1 hF u]
      let C : Finset V(G) := Finset.univ.filter fun w : V(G) ↦ (G.restrict F).Reachable u.1 w.1
      have hsumC :
          (∑ w : V(G), @ite E ((G.restrict F).Reachable u.1 w.1)
            (Classical.propDecidable _) (p w) 0) = ∑ w ∈ C, p w := by
        rw [Finset.sum_filter]
      have hne : ∑ w ∈ C, p w ≠ 0 :=
        hnonex.2 C
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl (by simp [u.2])⟩, hu⟩
          ⟨v, by simp [C, hnrF], hv⟩
      rw [hsumC]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact Or.inl ⟨F, hF, hFpos, hcoF.symm⟩

/-- **Facet presentation of the Newton polytope of `Φ_G`**: on a finite connected multigraph `G`
with non-exceptional incoming momenta `p` and edge masses `m` having at least one nonzero mass or
nonzero momentum, `WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope` equals
`PaperLib.GeneralizedPermutahedron.basePolyhedron (G.zPhi p m)`. -/
theorem newtonPolytope_symanzikPhi_eq_basePolyhedron {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) {p : V(G) → E}
    (hnonex : G.IsNonExceptionalMomenta p) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) :
    WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope =
      PaperLib.GeneralizedPermutahedron.basePolyhedron (G.zPhi p m) := by
  classical
  rw [image_toLp_newtonPolytope]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (PaperLib.GeneralizedPermutahedron.convex_basePolyhedron (G.zPhi p m))
    intro v hv
    rcases (G.mem_image_toLp_exponentSupport_symanzikPhi_iff p m).mp hv with
      ⟨F, hF, hFpos, rfl⟩ | ⟨T, hT, e, hme, rfl⟩
    · exact indicatorVec_coEdgeFinset_twoForest_mem_basePolyhedron hG hnonex.1 m hF hFpos
    · exact indicatorVec_massTerm_mem_basePolyhedron hG p m hT hme
  · rw [PaperLib.GeneralizedPermutahedron.basePolyhedron_eq_convexHull_greedyVertex
      (G.zPhi_empty hnonex.1 hact) (G.isSupermodular_zPhi p m)]
    refine convexHull_mono ?_
    rintro _ ⟨σ, rfl⟩
    exact G.greedyVertex_zPhi_mem_exponentSupport hG hnonex m hact σ

/-- On a finite connected multigraph `G` with non-exceptional incoming momenta `p` and edge masses
`m` having at least one nonzero mass or nonzero momentum, the Euclidean Newton polytope of `Φ_G` is
a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_newtonPolytope_symanzikPhi {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) {p : V(G) → E}
    (hnonex : G.IsNonExceptionalMomenta p) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) :
    PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
      (WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope) := by
  classical
  rw [G.newtonPolytope_symanzikPhi_eq_basePolyhedron hG hnonex m hact]
  exact PaperLib.GeneralizedPermutahedron.isGeneralizedPermutahedron_basePolyhedron
    (G.zPhi_empty hnonex.1 hact) (G.isSupermodular_zPhi p m)

end SymanzikPhiPolytope

/-! ### 4. Concrete Banana Witness and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- Concrete witness on the 2-edge massive banana graph `G = Graph.banana a b Set.univ` (`a ≠ b`)
with opposite Euclidean momenta `p(a) = q`, `p(b) = -q` and nonzero edge masses `m eF ≠ 0`,
`m eT ≠ 0`: all hypotheses of the facet theorems hold jointly, `WithLp.toLp 2 '' Ψ_G.newtonPolytope`
equals `basePolyhedron G.zPsi = {v | v eF + v eT = 1 ∧ 0 ≤ v eF ∧ 0 ≤ v eT}`, and
`WithLp.toLp 2 '' Φ_G.newtonPolytope` equals
`basePolyhedron (G.zPhi p m) = {v | v eF + v eT = 2 ∧ 0 ≤ v eF ∧ 0 ≤ v eT}`. -/
theorem banana_symanzikPolytope_witness {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {D : ℕ} (q : EuclideanSpace ℝ (Fin D))
    {m : E(Graph.banana a b (Set.univ : Set Bool)) → ℝ}
    (hmF : m ⟨false, by simp⟩ ≠ 0) (hmT : m ⟨true, by simp⟩ ≠ 0) :
    let G : Graph α Bool := Graph.banana a b Set.univ
    let _ : Fintype V(G) :=
      @Fintype.ofFinite _ (show V(G).Finite from by
        rw [show V(G) = {a, b} by ext z; simp [G]]
        exact (Set.finite_singleton b).insert a).to_subtype
    let _ : Fintype E(G) := Fintype.ofFinite _
    let vA : V(G) := ⟨a, by simp [G]⟩
    let eF : E(G) := ⟨false, by simp [G]⟩
    let eT : E(G) := ⟨true, by simp [G]⟩
    let p : V(G) → EuclideanSpace ℝ (Fin D) := fun v ↦ if v = vA then q else -q
    G.Connected ∧ G.IsNonExceptionalMomenta p ∧
      ((∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) ∧
      WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope =
        PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi ∧
      PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
        (WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope) ∧
      WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope =
        {v : EuclideanSpace ℝ E(G) | v eF + v eT = 1 ∧ 0 ≤ v eF ∧ 0 ≤ v eT} ∧
      WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope =
        PaperLib.GeneralizedPermutahedron.basePolyhedron (G.zPhi p m) ∧
      PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
        (WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope) ∧
      WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope =
        {v : EuclideanSpace ℝ E(G) | v eF + v eT = 2 ∧ 0 ≤ v eF ∧ 0 ≤ v eT} := by
  classical
  intro G _ _ vA eF eT p
  let vB : V(G) := ⟨b, by simp [G]⟩
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  have hvAB : vA ≠ vB := fun h ↦ hab (congrArg Subtype.val h)
  have heFT : eF ≠ eT := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  have hVmem : ∀ x : V(G), x = vA ∨ x = vB := fun x ↦ by
    rcases (by simpa [G] using x.2 : x.1 = a ∨ x.1 = b) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hEmem : ∀ e : E(G), e = eF ∨ e = eT := fun e ↦ by
    cases he : e.1
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)
  have hVuniv : (Finset.univ : Finset V(G)) = {vA, vB} := by
    ext x; rcases hVmem x with rfl | rfl <;> simp
  have hEuniv : (Finset.univ : Finset E(G)) = {eF, eT} := by
    ext e; rcases hEmem e with rfl | rfl <;> simp
  have hp_sum : ∑ v : V(G), p v = 0 := by
    rw [hVuniv, Finset.sum_pair hvAB]; simp [p, hvAB.symm]
  have hnonex : G.IsNonExceptionalMomenta p := by
    refine ⟨hp_sum, fun S ⟨u, huS, hu⟩ ⟨v, hvS, _⟩ ↦ ?_⟩
    rcases hVmem u with rfl | rfl <;> rcases hVmem v with rfl | rfl
    · exact (hvS huS).elim
    · have hS : S = {vA} := by
        ext x; rcases hVmem x with rfl | rfl <;> simp [huS, hvS, hvAB.symm]
      simpa [hS, p] using hu
    · have hS : S = {vB} := by
        ext x; rcases hVmem x with rfl | rfl <;> simp [huS, hvS, hvAB]
      simpa [hS, p] using hu
    · exact (hvS huS).elim
  have hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0) := Or.inl ⟨eF, hmF⟩
  have hPsi_eq := G.newtonPolytope_symanzikPsi_eq_basePolyhedron hconn
  have hPhi_eq := G.newtonPolytope_symanzikPhi_eq_basePolyhedron hconn hnonex m hact
  have hbetti : G.firstBetti = 1 := by
    have htr : {false} ∈ G.spanningTreeSets :=
      ⟨by simp [G], (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, by
        rw [show G.restrict ({false} : Set Bool) = Graph.banana a b {false} by ext <;> simp [G]]
        exact isTree_banana_singleton hab false⟩⟩
    rw [firstBetti_eq_card_sdiff_spanningTree htr,
      show E(G) \ {false} = {true} by ext c; cases c <;> simp [G], Set.ncard_singleton]
  have hPsi_sing : ∀ c : E(G), G.zPsi {c} = 0 := fun c ↦ by
    have : Finite V(G.restrict {c.1}) := by simpa using ‹Fintype V(G)›.finite
    have : Finite E(G.restrict {c.1}) := by
      rw [edgeSet_restrict]; exact ((Set.toFinite E(G)).subset inter_subset_left).to_subtype
    rw [zPsi_def, Finset.coe_singleton, Set.image_singleton, firstBetti_eq_cyclomaticNumber]
    have hres : G.restrict {c.1} = Graph.banana a b {c.1} := by ext <;> simp [G]
    have hfor : (G.restrict {c.1}).IsForest := hres ▸ (isTree_banana_singleton hab c.1).isForest
    rw [cyclomaticNumber_eq_zero_iff_isForest.mpr hfor, Nat.cast_zero]
  have hPhi_sing : ∀ c : E(G), G.zPhi p m {c} = 0 := fun c ↦ by
    rw [zPhi_def, hPsi_sing c, zero_add]
    refine ite_eq_right fun hmm ↦ ?_
    rw [isMassMomentumSpanning_iff, Finset.coe_singleton, Set.image_singleton] at hmm
    cases hc : c.1
    · have hmem := hmm.2.1 eT hmT; simp [eT, hc] at hmem
    · have hmem := hmm.2.1 eF hmF; simp [eF, hc] at hmem
  have hsub4 : ∀ S : Finset E(G), S = ∅ ∨ S = {eF} ∨ S = {eT} ∨ S = Finset.univ := fun S ↦ by
    by_cases hF : eF ∈ S <;> by_cases hT : eT ∈ S
    · right; right; right; rw [hEuniv]; ext e; rcases hEmem e with rfl | rfl <;> simp [hF, hT]
    · right; left; ext e; rcases hEmem e with rfl | rfl <;> simp [hF, hT, heFT.symm]
    · right; right; left; ext e; rcases hEmem e with rfl | rfl <;> simp [hF, hT, heFT]
    · left; ext e; rcases hEmem e with rfl | rfl <;> simp [hF, hT]
  have hbase2 : ∀ z : Finset E(G) → ℝ, z ∅ = 0 → z {eF} = 0 → z {eT} = 0 →
      PaperLib.GeneralizedPermutahedron.basePolyhedron z =
        {v : EuclideanSpace ℝ E(G) | v eF + v eT = z Finset.univ ∧ 0 ≤ v eF ∧ 0 ≤ v eT} :=
    fun z h0 hF0 hT0 ↦ by
      ext v
      simp only [PaperLib.GeneralizedPermutahedron.mem_basePolyhedron_iff, Set.mem_ofPred_eq]
      rw [show ∑ e : E(G), v e = v eF + v eT from by rw [hEuniv, Finset.sum_pair heFT]]
      refine ⟨fun ⟨htot, hS⟩ ↦ ⟨htot, by simpa [hF0] using hS {eF}, by simpa [hT0] using hS {eT}⟩,
        fun ⟨htot, hF, hT⟩ ↦ ⟨htot, fun S ↦ ?_⟩⟩
      rcases hsub4 S with rfl | rfl | rfl | rfl
      · simp [h0]
      · simpa [hF0] using hF
      · simpa [hT0] using hT
      · conv_rhs => rw [hEuniv, Finset.sum_pair heFT]
        linarith
  have hPsi_set := hbase2 G.zPsi G.zPsi_empty (hPsi_sing eF) (hPsi_sing eT)
  rw [zPsi_univ, hbetti, Nat.cast_one] at hPsi_set
  have hPhi_set := hbase2 (G.zPhi p m) (G.zPhi_empty hp_sum hact) (hPhi_sing eF) (hPhi_sing eT)
  rw [G.zPhi_univ hconn, hbetti, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at hPhi_set
  exact ⟨hconn, hnonex, hact, hPsi_eq,
    G.isGeneralizedPermutahedron_newtonPolytope_symanzikPsi hconn,
    hPsi_eq.trans hPsi_set, hPhi_eq,
    G.isGeneralizedPermutahedron_newtonPolytope_symanzikPhi hconn hnonex m hact,
    hPhi_eq.trans hPhi_set⟩

/-- **Sharpness of non-trivial kinematics**: on the connected 2-edge banana graph
`G = Graph.banana false true Set.univ` with zero incoming momenta `p = 0` and zero edge masses
`m = 0`, both `G.Connected` and `G.IsNonExceptionalMomenta p` hold, yet `G.symanzikPhi p m = 0`,
its Euclidean Newton polytope is empty (hence not a generalized permutahedron), and
`G.zPhi p m ∅ = 1 ≠ 0`. -/
theorem symanzikPhi_zero_kinematics_counterexample :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    let _ : Fintype V(G) := Fintype.ofFinite _
    let _ : Fintype E(G) := Fintype.ofFinite _
    let p : V(G) → ℝ := fun _ ↦ 0
    let m : E(G) → ℝ := fun _ ↦ 0
    G.Connected ∧ G.IsNonExceptionalMomenta p ∧
      G.symanzikPhi p m = 0 ∧
      WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope = ∅ ∧
      ¬ PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
          (WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope) ∧
      G.zPhi p m ∅ = 1 := by
  intro G _ _ p m
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  have hnonex : G.IsNonExceptionalMomenta p :=
    ⟨by simp [p], fun _ ⟨_, _, hu⟩ _ ↦ (hu rfl).elim⟩
  have hphi0 : G.symanzikPhi p m = 0 := by
    rw [symanzikPhi_def]
    have h1 : (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        MvPolynomial.C (G.twoForestMomentumSq p F) *
          ∏ e ∈ G.coEdgeFinset F, MvPolynomial.X e) = 0 :=
      Finset.sum_eq_zero fun F _ ↦ by
        have hsq : G.twoForestMomentumSq p F = 0 := by
          rw [twoForestMomentumSq_def]; split_ifs <;> simp [p]
        simp [hsq]
    have h2 : (∑ e : E(G), MvPolynomial.C (m e ^ 2) * MvPolynomial.X e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by simp [m]
    rw [h1, h2, mul_zero, add_zero]
  have hnewt : WithLp.toLp 2 '' (G.symanzikPhi p m).newtonPolytope = ∅ := by
    rw [hphi0, MvPolynomial.newtonPolytope_zero, Set.image_empty]
  have hz0 : G.zPhi p m ∅ = 1 := by
    rw [zPhi_def, zPsi_empty, zero_add, Finset.coe_empty, Set.image_empty]
    refine ite_eq_left ?_
    rw [isMassMomentumSpanning_iff]
    exact ⟨empty_subset _, fun _ hme ↦ (hme rfl).elim, fun _ _ hu _ ↦ (hu rfl).elim⟩
  exact ⟨hconn, hnonex, hphi0, hnewt, fun hgp ↦ by simpa [hnewt] using hgp.nonempty, hz0⟩

/-- **Sharpness of connectedness**: on the disconnected 2-vertex edgeless graph
`G = Graph.noEdge {false, true} Bool`, `G.symanzikPsi = 0` has empty Newton polytope (hence is not
a generalized permutahedron), whereas `basePolyhedron G.zPsi = {0}` is nonempty. -/
theorem symanzikPsi_disconnected_counterexample :
    let G : Graph Bool Bool := Graph.noEdge {false, true} Bool
    let _ : Fintype E(G) := Fintype.ofFinite _
    ¬ G.Connected ∧
      G.symanzikPsi = 0 ∧
      WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope = ∅ ∧
      PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi = {0} ∧
      WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope ≠
        PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi ∧
      ¬ PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron
          (WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope) := by
  intro G _
  have hnc : ¬ G.Connected := fun hconn ↦ by
    obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp (hconn.reachable (by simp [G] : false ∈ V(G))
      (by simp [G] : true ∈ V(G)))
    cases w with | cons _ he _ => exact he
  have hST : G.spanningTreeSets = ∅ := spanningTreeSets_eq_empty_of_not_connected hnc
  have hpsi0 : G.symanzikPsi = 0 := by
    rw [symanzikPsi_def, show G.finite_spanningTreeSets.toFinset = ∅ by ext T; simp [hST],
      Finset.sum_empty]
  have hnewt : WithLp.toLp 2 '' G.symanzikPsi.newtonPolytope = ∅ := by
    rw [hpsi0, MvPolynomial.newtonPolytope_zero, Set.image_empty]
  have hEempty : IsEmpty E(G) := ⟨fun e ↦ by simpa [G] using e.2⟩
  have hbase : PaperLib.GeneralizedPermutahedron.basePolyhedron G.zPsi = {0} := by
    ext v
    simp only [PaperLib.GeneralizedPermutahedron.mem_basePolyhedron_iff, Set.mem_singleton_iff]
    have hv0 : v = 0 := by ext e; exact hEempty.elim e
    have hfin_empty : ∀ S : Finset E(G), S = ∅ := fun S ↦ Finset.eq_empty_of_isEmpty S
    refine ⟨fun _ ↦ hv0, fun _ ↦ ⟨?_, fun S ↦ ?_⟩⟩
    · rw [hfin_empty Finset.univ, zPsi_empty]; simp
    · rw [hfin_empty S, zPsi_empty]; simp
  exact ⟨hnc, hpsi0, hnewt, hbase, by rw [hnewt, hbase]; exact Set.empty_ne_singleton 0,
    fun hgp ↦ by simpa [hnewt] using hgp.nonempty⟩

end Witnesses

end Graph
