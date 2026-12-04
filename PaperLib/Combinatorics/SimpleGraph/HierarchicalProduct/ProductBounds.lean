module

public import PaperLib.Combinatorics.SimpleGraph.HierarchicalProduct.Basic
public import PaperLib.Combinatorics.SimpleGraph.HierarchicalProduct.KMetricDimension
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.FinCases

/-!
# Product Bounds and Exact Formulas for $k$-Metric Dimension

This module establishes $k$-metric generator criteria, general upper bounds, rooted lower bounds,
exact cluster formulas, unconditional splice and link additive lower bounds, and concrete sharpness
witnesses for hierarchical, splice (`SimpleGraph.onePointUnionPair`), and link products of simple
graphs under standard Lean axioms.

## Main results

* **Zero-threshold simplifications**: `PaperLib.SimpleGraph.kMetricDim_zero`,
  `PaperLib.SimpleGraph.relKMetricDim_zero`.
* **Product-set $k$-metric generator criterion**:
  `PaperLib.SimpleGraph.isKMetricGenerator_hierarchicalProd_prod`,
  `PaperLib.SimpleGraph.isKMetricGenerator_hierarchicalProd_finset_prod`,
  `PaperLib.SimpleGraph.kMetricDim_hierarchicalProd_le_of_prod_sep`, proving that `S₀ × W` is a
  $k$-metric generator of `hierarchicalProd G U H` whenever `k ≤ S₀.card` and the horizontal plus
  $(|W| - 1)$-weighted constrained-distance separation count is at least `k` for all distinct
  `g, g' ∈ V`.
* **General full-dimension upper bound**:
  `PaperLib.SimpleGraph.kMetricDim_hierarchicalProd_le_mul_kMetricDim`, bounding
  `kMetricDim (hierarchicalProd G U H) k ≤ |W| * kMetricDim G k` for nontrivial connected `G`,
  finite connected `H`, and nonempty `U`.
* **Rooted lower bound and exact cluster formula**:
  `PaperLib.SimpleGraph.mul_relKMetricDim_le_kMetricDim_rootedHierarchicalProd` (unconditional on
  arbitrary `G`, finite `H`, `u : V`, and `k : ℕ`),
  `PaperLib.SimpleGraph.isKMetricGenerator_rootedHierarchicalProd_prod`,
  `PaperLib.SimpleGraph.kMetricDim_rootedHierarchicalProd_le`, and
  `PaperLib.SimpleGraph.kMetricDim_rootedHierarchicalProd_eq`, giving exact equality
  `kMetricDim (hierarchicalProd G {u} H) k = |W| * relKMetricDim G k {u}` when `G` is finite and
  connected, `H` is finite, connected, and nontrivial, and `(G, u)` is not a rooted path.
* **Splice and link additive lower bounds**:
  `PaperLib.SimpleGraph.relKMetricDim_add_le_kMetricDim_onePointUnionPair` and
  `PaperLib.SimpleGraph.relKMetricDim_add_le_kMetricDim_linkProd`, unconditional over arbitrary
  simple graphs `G` and `H`.
* **Sharpness and counterexample witnesses**:
  `PaperLib.SimpleGraph.not_isRootedPath_top_fin_three`,
  `PaperLib.SimpleGraph.relKMetricDim_top_fin_three_two`,
  `PaperLib.SimpleGraph.kMetricDim_top_fin_three_hierarchicalProd_pathGraph_two`,
  `PaperLib.SimpleGraph.kMetricDim_top_fin_three_hierarchicalProd_pathGraph_one`,
  `PaperLib.SimpleGraph.relKMetricDim_cycleGraph_four_even_two`,
  `PaperLib.SimpleGraph.kMetricDim_cycleGraph_four_hierarchicalProd_pathGraph_two`,
  `PaperLib.SimpleGraph.kMetricDim_butterfly_two`, and
  `PaperLib.SimpleGraph.kMetricDim_top_fin_three_linkProd_two`.

## References

* L. Barrière, F. Comellas, C. Dalfó, and M. À. Fiol, *The hierarchical product of graphs*,
  Discrete Appl. Math. (2009), doi:10.1016/j.dam.2008.04.018.
* J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood,
  *On the metric dimension of Cartesian products of graphs*, SIAM J. Discrete Math. (2007),
  doi:10.1137/050641867.
* A. F. Beardon and J. A. Rodríguez-Velázquez, *On the $k$-metric dimension of metric spaces*,
  Ars Math. Contemp. (2018), doi:10.26493/1855-3974.1281.c7f.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  doi:10.1201/b10959.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, Berlin, 2017,
  doi:10.1007/978-3-662-53622-3.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Zero-Threshold Simplifications and Preimage Sphere Extraction -/

section Preliminaries

variable {V : Type*}

/-- Every simple graph has $0$-metric dimension `0`. -/
@[simp] theorem kMetricDim_zero (G : SimpleGraph V) : kMetricDim G 0 = 0 := by
  refine le_antisymm ?_ bot_le
  have hgen : IsKMetricGenerator G 0 ((∅ : Finset V) : Set V) :=
    isKMetricGeneratorFor_zero G Set.univ _
  exact (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq (by simp)

/-- Every simple graph has relative $0$-metric dimension `0` with respect to any root subset `U`. -/
@[simp] theorem relKMetricDim_zero (G : SimpleGraph V) (U : Set V) :
    relKMetricDim G 0 U = 0 := by
  refine le_antisymm ?_ bot_le
  have hgen : IsRelKMetricGenerator G 0 U ((∅ : Finset V) : Set V) :=
    fun u _ l _ ↦ isKMetricGeneratorFor_zero G (G.distSphere u l) _
  exact (relKMetricDim_le_card_of_isRelKMetricGenerator hgen).trans_eq (by simp)

private lemma dist_pos_of_connected_of_ne {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (huv : u ≠ v) : 0 < G.dist u v :=
  Nat.pos_of_ne_zero fun h0 ↦ huv (hG.dist_eq_zero_iff.mp h0)

/-- General relative-generator extraction along an isometric embedding `ι : V → α` whenever every
landmark outside `Set.range ι` is equidistant from all vertices of each sphere `G.distSphere a l`
(`1 ≤ l`). -/
private lemma isRelKMetricGenerator_preimage_of_edist_eq {α : Type*} {Z : SimpleGraph α}
    {G : SimpleGraph V} {a : V} {k : ℕ} {S : Finset α} (ι : V → α) (hι : Function.Injective ι)
    (hed_in : ∀ x x' : V, Z.edist (ι x) (ι x') = G.edist x x')
    (hed_out : ∀ z : α, z ∉ Set.range ι → ∀ l : ℕ, 1 ≤ l →
      ∀ u₁ ∈ G.distSphere a l, ∀ u₂ ∈ G.distSphere a l, Z.edist z (ι u₁) = Z.edist z (ι u₂))
    (hS : IsKMetricGenerator Z k (S : Set α)) :
    IsRelKMetricGenerator G k {a} ((S.preimage ι hι.injOn : Finset V) : Set V) := by
  classical
  rw [isRelKMetricGenerator_def]
  intro u hu l hl u₁ u₂ hu₁ hu₂ hu₁₂
  obtain rfl : u = a := Set.mem_singleton_iff.mp hu
  obtain ⟨T, hTS, hTcard, hTdiff⟩ :=
    (isKMetricGenerator_iff_forall Z k (S : Set α)).mp hS (hι.ne hu₁₂)
  have hTrange : ∀ z ∈ T, z ∈ Set.range ι := by
    intro z hz
    by_contra hnot
    exact hTdiff z hz (hed_out z hnot l hl u₁ hu₁ u₂ hu₂)
  let T₀ : Finset V := T.preimage ι hι.injOn
  have hT₀_img : T₀.image ι = T := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr hTrange
  refine ⟨T₀, ?_, ?_, ?_⟩
  · intro x hx
    have hxT : ι x ∈ T := Finset.mem_preimage.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (Finset.mem_preimage.mpr (Finset.mem_coe.mp (hTS hxT)))
  · rw [← Finset.card_image_of_injective T₀ hι, hT₀_img, hTcard]
  · intro x hx
    have hxT : ι x ∈ T := Finset.mem_preimage.mp hx
    simpa only [hed_in] using hTdiff (ι x) hxT

end Preliminaries

/-! ### 2. Product-Set $k$-Metric Generator Criterion and Full-Dimension Upper Bound -/

section ProductCriterionAndUpperBound

variable {V W : Type*}

private lemma hierarchicalProd_case1_sep {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty) {k : ℕ} {S₀ : Finset V}
    (hkS : k ≤ S₀.card) (g : V) {h h' : W} (hh' : h ≠ h') :
    ∃ T : Finset (V × W), (T : Set (V × W)) ⊆ (S₀ : Set V) ×ˢ Set.univ ∧ T.card = k ∧
      ∀ x ∈ T, (hierarchicalProd G U H).dist x (g, h) ≠
        (hierarchicalProd G U H).dist x (g, h') := by
  classical
  obtain ⟨T₀, hT₀S, hT₀card⟩ := Finset.exists_subset_card_eq hkS
  let f : V → V × W := fun s ↦ (s, h)
  have hf_inj : Function.Injective f := Prod.mk_left_injective h
  refine ⟨T₀.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨Finset.mem_coe.mpr (hT₀S hs), Set.mem_univ h⟩
  · rw [Finset.card_image_of_injective T₀ hf_inj, hT₀card]
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    change (hierarchicalProd G U H).dist (s, h) (g, h) ≠
      (hierarchicalProd G U H).dist (s, h) (g, h')
    rw [dist_hierarchicalProd hG hH hU (s, h) (g, h),
      dist_hierarchicalProd hG hH hU (s, h) (g, h')]
    simp only [↓reduceIte, hh']
    have hle : G.dist s g ≤ distThrough G U s g := Connected.dist_le_distThrough hG hU s g
    have hpos : 0 < H.dist h h' := dist_pos_of_connected_of_ne hH hh'
    omega

private lemma hierarchicalProd_case2_sep [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {U : Set V} (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty) {k : ℕ} {S₀ : Finset V}
    (g g' : V) (h : W)
    (hcnt : k ≤ (S₀.filter fun s ↦ G.dist s g ≠ G.dist s g').card +
      (Fintype.card W - 1) *
        (S₀.filter fun s ↦ distThrough G U g s ≠ distThrough G U g' s).card) :
    ∃ T : Finset (V × W), (T : Set (V × W)) ⊆ (S₀ : Set V) ×ˢ Set.univ ∧ T.card = k ∧
      ∀ x ∈ T, (hierarchicalProd G U H).dist x (g, h) ≠
        (hierarchicalProd G U H).dist x (g', h) := by
  classical
  let A : Finset V := S₀.filter fun s ↦ G.dist s g ≠ G.dist s g'
  let B : Finset V := S₀.filter fun s ↦ distThrough G U g s ≠ distThrough G U g' s
  let W' : Finset W := (Finset.univ : Finset W).erase h
  let P : Finset (V × W) := (A ×ˢ ({h} : Finset W)) ∪ (B ×ˢ W')
  have hdisj : Disjoint (A ×ˢ ({h} : Finset W)) (B ×ˢ W') := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx_eq : x.2 = h := Finset.mem_singleton.mp (Finset.mem_product.mp hx₁).2
    exact (Finset.mem_erase.mp (Finset.mem_product.mp hx₂).2).1 hx_eq
  have hPcard : k ≤ P.card := by
    have hcardW' : W'.card = Fintype.card W - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ h)
    have hsum : P.card = A.card + (Fintype.card W - 1) * B.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, mul_one,
        Finset.card_product, hcardW', mul_comm]
    exact hcnt.trans_eq hsum.symm
  obtain ⟨T, hTP, hTcard⟩ := Finset.exists_subset_card_eq hPcard
  refine ⟨T, ?_, hTcard, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (hTP (Finset.mem_coe.mp hx)) with hxA | hxB
    · exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hxA).1).1,
        Set.mem_univ x.2⟩
    · exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hxB).1).1,
        Set.mem_univ x.2⟩
  · intro x hx
    rcases x with ⟨s, h''⟩
    rcases Finset.mem_union.mp (hTP hx) with hxA | hxB
    · obtain ⟨hsA, hh''⟩ := Finset.mem_product.mp hxA
      have hh''_eq : h'' = h := Finset.mem_singleton.mp hh''
      rw [hh''_eq, dist_hierarchicalProd hG hH hU (s, h) (g, h),
        dist_hierarchicalProd hG hH hU (s, h) (g', h)]
      simpa using (Finset.mem_filter.mp hsA).2
    · obtain ⟨hsB, hh''⟩ := Finset.mem_product.mp hxB
      have hne : h'' ≠ h := (Finset.mem_erase.mp hh'').1
      rw [dist_hierarchicalProd hG hH hU (s, h'') (g, h),
        dist_hierarchicalProd hG hH hU (s, h'') (g', h)]
      simp only [hne, ↓reduceIte, ne_eq, add_left_inj]
      rw [distThrough_comm G U s g, distThrough_comm G U s g']
      exact (Finset.mem_filter.mp hsB).2

private lemma hierarchicalProd_case3_sep {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty) {k : ℕ} {S₀ : Finset V}
    (hkS : k ≤ S₀.card) (g g' : V) {h h' : W} (hh' : h ≠ h') :
    ∃ T : Finset (V × W), (T : Set (V × W)) ⊆ (S₀ : Set V) ×ˢ Set.univ ∧ T.card = k ∧
      ∀ x ∈ T, (hierarchicalProd G U H).dist x (g, h) ≠
        (hierarchicalProd G U H).dist x (g', h') := by
  classical
  obtain ⟨T₀, hT₀S, hT₀card⟩ := Finset.exists_subset_card_eq hkS
  let f : V → V × W := fun s ↦ (s, if G.dist s g' ≤ G.dist s g then h' else h)
  have hf_inj : Function.Injective f := fun s₁ s₂ hs ↦ congrArg Prod.fst hs
  refine ⟨T₀.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨Finset.mem_coe.mpr (hT₀S hs), Set.mem_univ _⟩
  · rw [Finset.card_image_of_injective T₀ hf_inj, hT₀card]
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [f]
    split_ifs with hle
    · rw [dist_hierarchicalProd hG hH hU (s, h') (g, h),
        dist_hierarchicalProd hG hH hU (s, h') (g', h')]
      simp only [hh'.symm, ↓reduceIte]
      have hdt : G.dist s g ≤ distThrough G U s g := Connected.dist_le_distThrough hG hU s g
      have hpos : 0 < H.dist h' h := dist_pos_of_connected_of_ne hH hh'.symm
      omega
    · rw [dist_hierarchicalProd hG hH hU (s, h) (g, h),
        dist_hierarchicalProd hG hH hU (s, h) (g', h')]
      simp only [hh', ↓reduceIte]
      have hdt : G.dist s g' ≤ distThrough G U s g' := Connected.dist_le_distThrough hG hU s g'
      omega

/-- **Product-set $k$-metric generator criterion**: if `G` and `H` are connected, `W` is finite,
`U` is nonempty, `k ≤ S₀.card`, and every pair of distinct `g, g' ∈ V` satisfies the combined
horizontal and $(|W| - 1)$-weighted constrained-distance separation bound, then
`(S₀ : Set V) ×ˢ Set.univ` is a $k$-metric generator of `hierarchicalProd G U H`. -/
theorem isKMetricGenerator_hierarchicalProd_prod [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty)
    {k : ℕ} {S₀ : Finset V} (hkS : k ≤ S₀.card)
    (hcase2 : ∀ ⦃g g' : V⦄, g ≠ g' →
      k ≤ (S₀.filter fun s ↦ G.dist s g ≠ G.dist s g').card +
        (Fintype.card W - 1) *
          (S₀.filter fun s ↦ distThrough G U g s ≠ distThrough G U g' s).card) :
    IsKMetricGenerator (hierarchicalProd G U H) k ((S₀ : Set V) ×ˢ Set.univ) := by
  have hX : (hierarchicalProd G U H).Connected := Connected.hierarchicalProd hG hH (Or.inl hU)
  rw [Connected.isKMetricGenerator_iff_dist hX]
  rintro ⟨g, h⟩ ⟨g', h'⟩ hpq
  by_cases hgg' : g = g'
  · subst hgg'
    exact hierarchicalProd_case1_sep hG hH hU hkS g (fun hh' ↦ hpq (Prod.ext rfl hh'))
  · by_cases hh' : h = h'
    · subst hh'
      exact hierarchicalProd_case2_sep hG hH hU g g' h (hcase2 hgg')
    · exact hierarchicalProd_case3_sep hG hH hU hkS g g' hh'

/-- `Finset`-product version of `PaperLib.SimpleGraph.isKMetricGenerator_hierarchicalProd_prod`
for `S₀ ×ˢ (Finset.univ : Finset W)`. -/
theorem isKMetricGenerator_hierarchicalProd_finset_prod [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty)
    {k : ℕ} {S₀ : Finset V} (hkS : k ≤ S₀.card)
    (hcase2 : ∀ ⦃g g' : V⦄, g ≠ g' →
      k ≤ (S₀.filter fun s ↦ G.dist s g ≠ G.dist s g').card +
        (Fintype.card W - 1) *
          (S₀.filter fun s ↦ distThrough G U g s ≠ distThrough G U g' s).card) :
    IsKMetricGenerator (hierarchicalProd G U H) k
      ((S₀ ×ˢ (Finset.univ : Finset W) : Finset (V × W)) : Set (V × W)) := by
  rw [Finset.coe_product, Finset.coe_univ]
  exact isKMetricGenerator_hierarchicalProd_prod hG hH hU hkS hcase2

/-- **Product-set $k$-metric dimension upper bound**: under the hypotheses of
`PaperLib.SimpleGraph.isKMetricGenerator_hierarchicalProd_prod`,
`kMetricDim (hierarchicalProd G U H) k ≤ (Fintype.card W : ℕ∞) * S₀.card`. -/
theorem kMetricDim_hierarchicalProd_le_of_prod_sep [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty)
    {k : ℕ} {S₀ : Finset V} (hkS : k ≤ S₀.card)
    (hcase2 : ∀ ⦃g g' : V⦄, g ≠ g' →
      k ≤ (S₀.filter fun s ↦ G.dist s g ≠ G.dist s g').card +
        (Fintype.card W - 1) *
          (S₀.filter fun s ↦ distThrough G U g s ≠ distThrough G U g' s).card) :
    kMetricDim (hierarchicalProd G U H) k ≤ (Fintype.card W : ℕ∞) * S₀.card := by
  have hgen := isKMetricGenerator_hierarchicalProd_finset_prod hG hH hU hkS hcase2
  refine (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq ?_
  rw [Finset.card_product, Finset.card_univ, mul_comm, Nat.cast_mul]

/-- **General full-dimension upper bound**: for any nontrivial connected graph `G`, finite
connected graph `H`, nonempty root set `U`, and `k : ℕ`,
`kMetricDim (hierarchicalProd G U H) k ≤ (Fintype.card W : ℕ∞) * kMetricDim G k`. -/
theorem kMetricDim_hierarchicalProd_le_mul_kMetricDim [Nontrivial V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (hG : G.Connected) (hH : H.Connected) (hU : U.Nonempty) (k : ℕ) :
    kMetricDim (hierarchicalProd G U H) k ≤ (Fintype.card W : ℕ∞) * kMetricDim G k := by
  by_cases htop : kMetricDim G k = ⊤
  · have : Nonempty W := hH.nonempty
    have hW0 : (Fintype.card W : ℕ∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    rw [htop, ENat.mul_top hW0]
    exact le_top
  · obtain ⟨S₀, hbasis, hcard⟩ :=
      exists_finset_isKMetricBasis_of_lt_top (lt_top_iff_ne_top.mpr htop)
    have hgen : IsKMetricGenerator G k (S₀ : Set V) := (isKMetricBasis_def G k _).mp hbasis |>.2.1
    have hkS : k ≤ S₀.card := by
      have hkle : (k : ℕ∞) ≤ (S₀.card : ℕ∞) :=
        (le_kMetricDim_of_nontrivial G k).trans_eq hcard.symm
      exact Nat.cast_le.mp hkle
    have hfilt := (Connected.isKMetricGenerator_finset_iff_card_filter hG k S₀).mp hgen
    have hle := kMetricDim_hierarchicalProd_le_of_prod_sep hG hH hU hkS fun g g' hgg' ↦
      (hfilt hgg').trans (Nat.le_add_right _ _)
    rwa [hcard] at hle

end ProductCriterionAndUpperBound

/-! ### 3. Rooted Lower Bound and Exact Cluster Formula -/

section RootedClusterFormula

variable {V W : Type*}

/-- **Rooted hierarchical-product lower bound**: for any simple graph `G`, finite simple graph `H`,
root vertex `u : V`, and `k : ℕ`,
`(Fintype.card W : ℕ∞) * relKMetricDim G k {u} ≤ kMetricDim (hierarchicalProd G {u} H) k`. -/
theorem mul_relKMetricDim_le_kMetricDim_rootedHierarchicalProd [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (k : ℕ) :
    (Fintype.card W : ℕ∞) * relKMetricDim G k {u} ≤ kMetricDim (hierarchicalProd G {u} H) k := by
  classical
  rw [kMetricDim_def]
  refine le_iInf₂ fun S' hS' ↦ ?_
  let fib : W → Finset V := fun h ↦
    S'.preimage (fun g ↦ (g, h)) (Prod.mk_left_injective h).injOn
  have hrel : ∀ h : W, IsRelKMetricGenerator G k {u} ((fib h : Finset V) : Set V) := by
    intro h
    refine isRelKMetricGenerator_preimage_of_edist_eq (fun g : V ↦ (g, h))
      (Prod.mk_left_injective h)
      (fun x x' ↦ by simp [edist_hierarchicalProd])
      (fun z hz l _ u₁ hu₁ u₂ hu₂ ↦ ?_) hS'
    rcases z with ⟨s, h''⟩
    have hh'' : h'' ≠ h := fun heq ↦ hz ⟨s, Prod.ext rfl heq.symm⟩
    have hu₁' : G.edist u u₁ = (l : ℕ∞) := hu₁
    have hu₂' : G.edist u u₂ = (l : ℕ∞) := hu₂
    rw [edist_hierarchicalProd G {u} H (s, h'') (u₁, h),
      edist_hierarchicalProd G {u} H (s, h'') (u₂, h)]
    simp [hh'', edistThrough_singleton, hu₁', hu₂']
  have hcard_fib : ∀ h : W, (fib h).card = (S'.filter fun z ↦ z.2 = h).card := by
    intro h
    rw [Finset.card_preimage]
    congr 1; ext ⟨s, h''⟩
    simp [Set.mem_range, eq_comm]
  have hsum_card : ∑ h ∈ (Finset.univ : Finset W), (fib h).card = S'.card := by
    simp_rw [hcard_fib]
    exact (Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset W))
      (f := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)).symm
  calc (Fintype.card W : ℕ∞) * relKMetricDim G k {u}
      = ∑ _h ∈ (Finset.univ : Finset W), relKMetricDim G k {u} := by simp [nsmul_eq_mul]
    _ ≤ ∑ h ∈ (Finset.univ : Finset W), ((fib h).card : ℕ∞) :=
        Finset.sum_le_sum fun h _ ↦ relKMetricDim_le_card_of_isRelKMetricGenerator (hrel h)
    _ = ((∑ h ∈ (Finset.univ : Finset W), (fib h).card : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
    _ = (S'.card : ℕ∞) := by rw [hsum_card]

/-- In a rooted cluster product `hierarchicalProd G {u} H` with connected `G` and `H` and finite
nontrivial `W`, if `S₀` is a relative $k$-metric generator for `G({u})` with `k ≤ S₀.card`, then
`(S₀ : Set V) ×ˢ Set.univ` is a $k$-metric generator of `hierarchicalProd G {u} H`. -/
theorem isKMetricGenerator_rootedHierarchicalProd_prod [Finite W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V}
    (hG : G.Connected) (hH : H.Connected) {k : ℕ} {S₀ : Finset V}
    (hkS : k ≤ S₀.card) (hrel : IsRelKMetricGenerator G k {u} (S₀ : Set V)) :
    IsKMetricGenerator (hierarchicalProd G {u} H) k ((S₀ : Set V) ×ˢ Set.univ) := by
  let _ : Fintype W := Fintype.ofFinite W
  refine isKMetricGenerator_hierarchicalProd_prod hG hH ⟨u, Set.mem_singleton u⟩ hkS
    fun g g' hgg' ↦ ?_
  by_cases hd : G.dist u g = G.dist u g'
  · let l : ℕ := G.dist u g
    have hl : 1 ≤ l := by
      by_contra hlt
      have h0 : G.dist u g = 0 := by omega
      have hu_eq_g : u = g := hG.dist_eq_zero_iff.mp h0
      have hu_eq_g' : u = g' := hG.dist_eq_zero_iff.mp (hd.symm.trans h0)
      exact hgg' (hu_eq_g.symm.trans hu_eq_g')
    have hg : g ∈ G.distSphere u l := by rw [Connected.distSphere_eq hG]; rfl
    have hg' : g' ∈ G.distSphere u l := by rw [Connected.distSphere_eq hG]; exact hd.symm
    have hsph := (isRelKMetricGenerator_def G k {u} (S₀ : Set V)).mp hrel u rfl l hl
    have hfilt :=
      (Connected.isKMetricGeneratorFor_finset_iff_card_filter hG k (G.distSphere u l) S₀).mp
        hsph hg hg' hgg'
    exact hfilt.trans (Nat.le_add_right _ _)
  · have hW : 2 ≤ Fintype.card W := Fintype.one_lt_card
    have hall : (S₀.filter fun s ↦ distThrough G {u} g s ≠ distThrough G {u} g' s) = S₀ := by
      refine Finset.filter_eq_self.mpr fun s _ ↦ ?_
      rw [Connected.distThrough_singleton hG, Connected.distThrough_singleton hG,
        dist_comm (u := g), dist_comm (u := g')]
      omega
    rw [hall]
    calc k ≤ 1 * S₀.card := by simpa using hkS
      _ ≤ (Fintype.card W - 1) * S₀.card := Nat.mul_le_mul_right S₀.card (by omega)
      _ ≤ (S₀.filter fun s ↦ G.dist s g ≠ G.dist s g').card +
            (Fintype.card W - 1) * S₀.card := Nat.le_add_left _ _

/-- **Rooted cluster upper bound**: if `G` is finite and connected, `H` is finite, connected, and
nontrivial, and `(G, u)` is not a rooted path, then
`kMetricDim (hierarchicalProd G {u} H) k ≤ (Fintype.card W : ℕ∞) * relKMetricDim G k {u}`. -/
theorem kMetricDim_rootedHierarchicalProd_le [Finite V] [Fintype W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V}
    (hG : G.Connected) (hH : H.Connected) (hu : ¬ IsRootedPath G u) (k : ℕ) :
    kMetricDim (hierarchicalProd G {u} H) k ≤ (Fintype.card W : ℕ∞) * relKMetricDim G k {u} := by
  by_cases htop : relKMetricDim G k {u} = ⊤
  · have hW0 : (Fintype.card W : ℕ∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.one_lt_card.trans_le' (by decide)).ne'
    rw [htop, ENat.mul_top hW0]
    exact le_top
  · obtain ⟨S₀, hrel, hcard⟩ :=
      exists_finset_card_eq_relKMetricDim_of_lt_top (lt_top_iff_ne_top.mpr htop)
    have hkS : k ≤ S₀.card := by
      have hkle : (k : ℕ∞) ≤ (S₀.card : ℕ∞) :=
        (le_relKMetricDim_of_not_isRootedPath hG k hu).trans_eq hcard.symm
      exact Nat.cast_le.mp hkle
    have hgen :
        IsKMetricGenerator (hierarchicalProd G {u} H) k
          ((S₀ ×ˢ (Finset.univ : Finset W) : Finset (V × W)) : Set (V × W)) := by
      rw [Finset.coe_product, Finset.coe_univ]
      exact isKMetricGenerator_rootedHierarchicalProd_prod hG hH hkS hrel
    refine (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, mul_comm, Nat.cast_mul, hcard]

/-- **Exact cluster $k$-metric dimension formula**: if `G` is finite and connected, `H` is finite,
connected, and nontrivial, and `(G, u)` is not a rooted path, then
`kMetricDim (hierarchicalProd G {u} H) k = (Fintype.card W : ℕ∞) * relKMetricDim G k {u}`. -/
theorem kMetricDim_rootedHierarchicalProd_eq [Finite V] [Fintype W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V}
    (hG : G.Connected) (hH : H.Connected) (hu : ¬ IsRootedPath G u) (k : ℕ) :
    kMetricDim (hierarchicalProd G {u} H) k = (Fintype.card W : ℕ∞) * relKMetricDim G k {u} :=
  le_antisymm (kMetricDim_rootedHierarchicalProd_le hG hH hu k)
    (mul_relKMetricDim_le_kMetricDim_rootedHierarchicalProd G H u k)

end RootedClusterFormula

/-! ### 4. Unconditional Splice and Link Additive Lower Bounds -/

section SpliceAndLinkLowerBounds

variable {V W : Type*}

/-- **Splice (`SimpleGraph.onePointUnionPair`) additive lower bound**: for any simple graphs `G` and
`H`, basepoints `a : V` and `b : W`, and `k : ℕ`,
`relKMetricDim G k {a} + relKMetricDim H k {b} ≤ kMetricDim (onePointUnionPair G H a b) k`. -/
theorem relKMetricDim_add_le_kMetricDim_onePointUnionPair
    (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) (k : ℕ) :
    relKMetricDim G k {a} + relKMetricDim H k {b} ≤
      kMetricDim (onePointUnionPair G H a b) k := by
  classical
  let φ := onePointUnionPairIso G H a b
  rw [kMetricDim_def]
  refine le_iInf₂ fun S hS ↦ ?_
  let A_G : Finset V := S.preimage (gluingInl φ) (gluingInl_injective φ).injOn
  let A_H : Finset W := S.preimage (gluingInr φ) (gluingInr_injective φ).injOn
  let S_G : Finset V := A_G.erase a
  let S_H : Finset W := A_H.erase b
  have hrelG_raw : IsRelKMetricGenerator G k {a} (A_G : Set V) :=
    isRelKMetricGenerator_preimage_of_edist_eq (gluingInl φ) (gluingInl_injective φ)
      (edist_onePointUnionPair_inl_inl G H a b)
      (fun z hz l _ u₁ hu₁ u₂ hu₂ ↦ by
        rcases gluingVertex_eq_inl_or_inr φ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact (hz ⟨x, rfl⟩).elim
        · have hu₁' : G.edist a u₁ = (l : ℕ∞) := hu₁
          have hu₂' : G.edist a u₂ = (l : ℕ∞) := hu₂
          rw [edist_onePointUnionPair_inr_inl, edist_onePointUnionPair_inr_inl, hu₁', hu₂']) hS
  have hrelH_raw : IsRelKMetricGenerator H k {b} (A_H : Set W) :=
    isRelKMetricGenerator_preimage_of_edist_eq (gluingInr φ) (gluingInr_injective φ)
      (edist_onePointUnionPair_inr_inr G H a b)
      (fun z hz l _ v₁ hv₁ v₂ hv₂ ↦ by
        rcases gluingVertex_eq_inl_or_inr φ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · have hv₁' : H.edist b v₁ = (l : ℕ∞) := hv₁
          have hv₂' : H.edist b v₂ = (l : ℕ∞) := hv₂
          rw [edist_onePointUnionPair_inl_inr, edist_onePointUnionPair_inl_inr, hv₁', hv₂']
        · exact (hz ⟨y, rfl⟩).elim) hS
  have hrelG : IsRelKMetricGenerator G k {a} (S_G : Set V) := by
    rw [Finset.coe_erase]; exact hrelG_raw.diff_singleton
  have hrelH : IsRelKMetricGenerator H k {b} (S_H : Set W) := by
    rw [Finset.coe_erase]; exact hrelH_raw.diff_singleton
  let I_G : Finset (GluingVertex φ) := S_G.image (gluingInl φ)
  let I_H : Finset (GluingVertex φ) := S_H.image (gluingInr φ)
  have hdisj : Disjoint I_G I_H := by
    rw [Finset.disjoint_left]
    intro z hzG hzH
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzG
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hzH
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    exact hxa ((gluingInl_onePointUnionPair_eq_gluingInr_iff G H a b x y).mp heq.symm).1
  have hsub : I_G ∪ I_H ⊆ S := Finset.union_subset
    (Finset.image_subset_iff.mpr fun x hx ↦ Finset.mem_preimage.mp (Finset.mem_of_mem_erase hx))
    (Finset.image_subset_iff.mpr fun y hy ↦ Finset.mem_preimage.mp (Finset.mem_of_mem_erase hy))
  have hcard_le : S_G.card + S_H.card ≤ S.card := by
    rw [← Finset.card_image_of_injective S_G (gluingInl_injective φ),
      ← Finset.card_image_of_injective S_H (gluingInr_injective φ),
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  calc relKMetricDim G k {a} + relKMetricDim H k {b}
      ≤ (S_G.card : ℕ∞) + (S_H.card : ℕ∞) :=
        add_le_add (relKMetricDim_le_card_of_isRelKMetricGenerator hrelG)
          (relKMetricDim_le_card_of_isRelKMetricGenerator hrelH)
    _ = ((S_G.card + S_H.card : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    _ ≤ (S.card : ℕ∞) := Nat.cast_le.mpr hcard_le

/-- **Link-product additive lower bound**: for any simple graphs `G` and `H`, attachment vertices
`a : V` and `b : W`, and `k : ℕ`,
`relKMetricDim G k {a} + relKMetricDim H k {b} ≤ kMetricDim (linkProd G H a b) k`. -/
theorem relKMetricDim_add_le_kMetricDim_linkProd
    (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) (k : ℕ) :
    relKMetricDim G k {a} + relKMetricDim H k {b} ≤ kMetricDim (linkProd G H a b) k := by
  classical
  rw [kMetricDim_def]
  refine le_iInf₂ fun S hS ↦ ?_
  let S_G : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
  let S_H : Finset W := S.preimage Sum.inr Sum.inr_injective.injOn
  have hrelG : IsRelKMetricGenerator G k {a} (S_G : Set V) :=
    isRelKMetricGenerator_preimage_of_edist_eq Sum.inl Sum.inl_injective
      (edist_linkProd_inl_inl G H a b)
      (fun z hz l _ u₁ hu₁ u₂ hu₂ ↦ by
        rcases z with x | y
        · exact (hz ⟨x, rfl⟩).elim
        · have hu₁' : G.edist a u₁ = (l : ℕ∞) := hu₁
          have hu₂' : G.edist a u₂ = (l : ℕ∞) := hu₂
          rw [edist_linkProd_inr_inl, edist_linkProd_inr_inl, hu₁', hu₂']) hS
  have hrelH : IsRelKMetricGenerator H k {b} (S_H : Set W) :=
    isRelKMetricGenerator_preimage_of_edist_eq Sum.inr Sum.inr_injective
      (edist_linkProd_inr_inr G H a b)
      (fun z hz l _ v₁ hv₁ v₂ hv₂ ↦ by
        rcases z with x | y
        · have hv₁' : H.edist b v₁ = (l : ℕ∞) := hv₁
          have hv₂' : H.edist b v₂ = (l : ℕ∞) := hv₂
          rw [edist_linkProd_inl_inr, edist_linkProd_inl_inr, hv₁', hv₂']
        · exact (hz ⟨y, rfl⟩).elim) hS
  let I_G : Finset (V ⊕ W) := S_G.image Sum.inl
  let I_H : Finset (V ⊕ W) := S_H.image Sum.inr
  have hdisj : Disjoint I_G I_H := by
    rw [Finset.disjoint_left]
    intro z hzG hzH
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hzG
    obtain ⟨y, -, heq⟩ := Finset.mem_image.mp hzH
    exact Sum.inl_ne_inr heq.symm
  have hsub : I_G ∪ I_H ⊆ S := Finset.union_subset
    (Finset.image_subset_iff.mpr fun x hx ↦ Finset.mem_preimage.mp hx)
    (Finset.image_subset_iff.mpr fun y hy ↦ Finset.mem_preimage.mp hy)
  have hcard_le : S_G.card + S_H.card ≤ S.card := by
    rw [← Finset.card_image_of_injective S_G (Sum.inl_injective (β := W)),
      ← Finset.card_image_of_injective S_H (Sum.inr_injective (α := V)),
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  calc relKMetricDim G k {a} + relKMetricDim H k {b}
      ≤ (S_G.card : ℕ∞) + (S_H.card : ℕ∞) :=
        add_le_add (relKMetricDim_le_card_of_isRelKMetricGenerator hrelG)
          (relKMetricDim_le_card_of_isRelKMetricGenerator hrelH)
    _ = ((S_G.card + S_H.card : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    _ ≤ (S.card : ℕ∞) := Nat.cast_le.mpr hcard_le

end SpliceAndLinkLowerBounds

/-! ### 5. Concrete Sharpness and Counterexample Witnesses -/

section Witnesses

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, `(K₃, 0)` is not a rooted path. -/
theorem not_isRootedPath_top_fin_three : ¬ IsRootedPath (⊤ : SimpleGraph (Fin 3)) 0 := by
  rw [isRootedPath_iff_forall_distSphere_subsingleton connected_top 0]
  intro hsph
  have h1 : (1 : Fin 3) ∈ (⊤ : SimpleGraph (Fin 3)).distSphere 0 1 := by
    rw [mem_distSphere, Nat.cast_one, edist_eq_one_iff_adj]; decide
  have h2 : (2 : Fin 3) ∈ (⊤ : SimpleGraph (Fin 3)).distSphere 0 1 := by
    rw [mem_distSphere, Nat.cast_one, edist_eq_one_iff_adj]; decide
  have heq : (1 : Fin 3) = 2 := hsph 1 le_rfl h1 h2
  exact absurd heq (by decide)

private lemma top_fin_three_dist (u v : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).dist u v = if u = v then 0 else 1 := by
  split_ifs with h
  · subst h; exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by simp [h])

/-- The relative $2$-metric dimension of `K₃` rooted at `{0}` is `2`. -/
theorem relKMetricDim_top_fin_three_two :
    relKMetricDim (⊤ : SimpleGraph (Fin 3)) 2 {0} = 2 := by
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top (V := Fin 3)
  refine le_antisymm ?_ (le_relKMetricDim_of_not_isRootedPath hG 2 not_isRootedPath_top_fin_three)
  have hgen :
      IsRelKMetricGenerator (⊤ : SimpleGraph (Fin 3)) 2 {0}
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [isRelKMetricGenerator_def]
    intro u hu l hl
    obtain rfl : u = 0 := Set.mem_singleton_iff.mp hu
    rw [Connected.isKMetricGeneratorFor_iff_dist hG]
    intro x y hx hy hxy
    have hx0 : x ≠ 0 := fun h ↦ by
      rw [h, mem_distSphere, edist_self, eq_comm, Nat.cast_eq_zero] at hx; omega
    have hy0 : y ≠ 0 := fun h ↦ by
      rw [h, mem_distSphere, edist_self, eq_comm, Nat.cast_eq_zero] at hy; omega
    refine ⟨{1, 2}, Set.Subset.rfl, by decide, fun s hs ↦ ?_⟩
    rw [top_fin_three_dist, top_fin_three_dist]
    revert hx0 hy0 hxy hs
    fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
  exact (relKMetricDim_le_card_of_isRelKMetricGenerator hgen).trans_eq (by decide)

/-- Sharpness witness for the exact cluster formula:
`kMetricDim (hierarchicalProd (⊤ : SimpleGraph (Fin 3)) {0} (pathGraph 2)) 2 = 4`. -/
theorem kMetricDim_top_fin_three_hierarchicalProd_pathGraph_two :
    kMetricDim (hierarchicalProd (⊤ : SimpleGraph (Fin 3)) {0} (pathGraph 2)) 2 = 4 := by
  rw [kMetricDim_rootedHierarchicalProd_eq (connected_top (V := Fin 3))
    (connected_pathGraph_of_one_le (by omega)) not_isRootedPath_top_fin_three 2,
    relKMetricDim_top_fin_three_two, Fintype.card_fin]
  rfl

/-- Sharpness witness for `[Nontrivial W]` in the cluster formula: when `H = pathGraph 1` has
cardinality `1`, `K₃({0}) ⊓ P₁ ≃g K₃` has $2$-metric dimension `3 > 1 * 2`. -/
theorem kMetricDim_top_fin_three_hierarchicalProd_pathGraph_one :
    kMetricDim (hierarchicalProd (⊤ : SimpleGraph (Fin 3)) {0} (pathGraph 1)) 2 = 3 := by
  rw [Iso.kMetricDim_eq (hierarchicalProdUniqueRightIso (⊤ : SimpleGraph (Fin 3)) {0} (pathGraph 1))
    2, kMetricDim_top_two, Fintype.card_fin]
  rfl

private def cycleFourDist (u v : Fin 4) : ℕ :=
  if u = v then 0 else if u + 2 = v then 2 else 1

private lemma edist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).edist u v = (cycleFourDist u v : ℕ∞) := by
  fin_cases u <;> fin_cases v <;> simp only [cycleFourDist, ↓reduceIte] <;>
    first
    | exact edist_self
    | exact edist_eq_one_iff_adj.mpr (by decide)
    | exact edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by rw [mem_commonNeighbors]; decide⟩⟩
    | exact edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨0, by rw [mem_commonNeighbors]; decide⟩⟩

private lemma dist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).dist u v = cycleFourDist u v := by
  rw [SimpleGraph.dist, edist_cycleGraph_four, ENat.toNat_natCast]

private lemma natCast_min_enat (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (Nat.cast_le.mpr hab)]
  · rw [min_eq_right hba, min_eq_right (Nat.cast_le.mpr hba)]

private lemma distThrough_cycleGraph_four_even (g s : Fin 4) :
    distThrough (cycleGraph 4) ({0, 2} : Set (Fin 4)) g s =
      min (cycleFourDist g 0 + cycleFourDist 0 s) (cycleFourDist g 2 + cycleFourDist 2 s) := by
  have hC4 : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  apply Nat.cast_injective (R := ℕ∞)
  rw [Connected.coe_distThrough_eq_edistThrough hC4 ⟨0, by simp⟩, edistThrough_def,
    natCast_min_enat, Nat.cast_add, Nat.cast_add, ← edist_cycleGraph_four,
    ← edist_cycleGraph_four, ← edist_cycleGraph_four, ← edist_cycleGraph_four]
  refine le_antisymm ?_ (le_iInf₂ fun u hu ↦ ?_)
  · exact le_min
      (biInf_le (fun u ↦ (cycleGraph 4).edist g u + (cycleGraph 4).edist u s) (by simp))
      (biInf_le (fun u ↦ (cycleGraph 4).edist g u + (cycleGraph 4).edist u s) (by simp))
  · rcases hu with rfl | hu2
    · exact min_le_left _ _
    · rw [Set.mem_singleton_iff.mp hu2]; exact min_le_right _ _

/-- On `cycleGraph 4` with antipodal root subset `{0, 2}`, the relative $2$-metric dimension is
`2`. -/
theorem relKMetricDim_cycleGraph_four_even_two :
    relKMetricDim (cycleGraph 4) 2 ({0, 2} : Set (Fin 4)) = 2 := by
  have hC4 : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hnot_path : ¬ IsRootedPath (cycleGraph 4) 0 := by
    rw [isRootedPath_iff_forall_distSphere_subsingleton hC4 0]
    intro hsph
    have h1 : (1 : Fin 4) ∈ (cycleGraph 4).distSphere 0 1 := by
      rw [mem_distSphere, edist_cycleGraph_four]; rfl
    have h3 : (3 : Fin 4) ∈ (cycleGraph 4).distSphere 0 1 := by
      rw [mem_distSphere, edist_cycleGraph_four]; rfl
    exact absurd (hsph 1 le_rfl h1 h3) (by decide)
  refine le_antisymm ?_ ?_
  · have hgen :
        IsRelKMetricGenerator (cycleGraph 4) 2 ({0, 2} : Set (Fin 4))
          (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isRelKMetricGenerator_def]
      intro u hu l _ x y hx hy hxy
      rw [mem_distSphere, edist_cycleGraph_four, Nat.cast_inj] at hx hy
      have hxy_dist : cycleFourDist u x = cycleFourDist u y := hx.trans hy.symm
      refine ⟨{1, 3}, Set.Subset.rfl, by decide, fun s hs ↦ ?_⟩
      rw [edist_cycleGraph_four, edist_cycleGraph_four, ne_eq, Nat.cast_inj]
      rcases hu with rfl | hu2
      · revert hxy hxy_dist hs; fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
      · obtain rfl : u = 2 := Set.mem_singleton_iff.mp hu2
        revert hxy hxy_dist hs; fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
    exact (relKMetricDim_le_card_of_isRelKMetricGenerator hgen).trans_eq (by decide)
  · calc (2 : ℕ∞) ≤ relKMetricDim (cycleGraph 4) 2 {0} :=
          le_relKMetricDim_of_not_isRootedPath hC4 2 hnot_path
      _ ≤ relKMetricDim (cycleGraph 4) 2 ({0, 2} : Set (Fin 4)) :=
          relKMetricDim_mono_set (cycleGraph 4) 2 (by simp)

private lemma isTwin_cycleGraph_four_hierarchicalProd (h : Fin 2) :
    (hierarchicalProd (cycleGraph 4) ({0, 2} : Set (Fin 4)) (pathGraph 2)).IsTwin
      (1, h) (3, h) := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine ⟨fun heq ↦ absurd (show (1 : Fin 4) = 3 from congrArg Prod.fst heq) (by decide),
    fun ⟨g, h'⟩ _ _ ↦ ?_⟩
  have h1not : (1 : Fin 4) ∉ ({0, 2} : Set (Fin 4)) := by simp
  have h3not : (3 : Fin 4) ∉ ({0, 2} : Set (Fin 4)) := by simp
  have hadj : (cycleGraph 4).Adj 1 g ↔ (cycleGraph 4).Adj 3 g := by fin_cases g <;> decide
  simp [hierarchicalProd_adj, h1not, h3not, hadj]

/-- Multi-root witness showing that `|W| * relKMetricDim G k U` does not bound
`kMetricDim (hierarchicalProd G U H) k` when `|U| ≥ 2`: for `C₄` with `U = {0, 2}` and `H = P₂`,
`relKMetricDim (cycleGraph 4) 2 {0, 2} = 2` whereas
`kMetricDim (hierarchicalProd (cycleGraph 4) {0, 2} (pathGraph 2)) 2 = 6 > 2 * 2`. -/
theorem kMetricDim_cycleGraph_four_hierarchicalProd_pathGraph_two :
    kMetricDim (hierarchicalProd (cycleGraph 4) ({0, 2} : Set (Fin 4)) (pathGraph 2)) 2 = 6 := by
  let U : Set (Fin 4) := {0, 2}
  let X := hierarchicalProd (cycleGraph 4) U (pathGraph 2)
  have hC4 : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hP2 : (pathGraph 2).Connected := connected_pathGraph_of_one_le (by omega)
  have hU : U.Nonempty := ⟨0, by simp [U]⟩
  have hX : X.Connected := Connected.hierarchicalProd hC4 hP2 (Or.inl hU)
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (Fin 4) := {0, 1, 3}
    have hkS : 2 ≤ S₀.card := by decide
    have hle := kMetricDim_hierarchicalProd_le_of_prod_sep hC4 hP2 hU hkS fun g g' hgg' ↦ by
      simp only [U, S₀, dist_cycleGraph_four, distThrough_cycleGraph_four_even, Fintype.card_fin]
      revert hgg'; fin_cases g <;> fin_cases g' <;> decide
    exact hle.trans_eq (by decide)
  · rw [kMetricDim_def]
    refine le_iInf₂ fun S hS ↦ ?_
    have hmem0 := mem_of_isTwin_of_isKMetricGenerator
      (isTwin_cycleGraph_four_hierarchicalProd 0) (by decide) le_rfl hS
    have hmem1 := mem_of_isTwin_of_isKMetricGenerator
      (isTwin_cycleGraph_four_hierarchicalProd 1) (by decide) le_rfl hS
    let F₄ : Finset (Fin 4 × Fin 2) := {(1, 0), (3, 0), (1, 1), (3, 1)}
    have hF₄_sub : F₄ ⊆ S := fun z hz ↦ by
      simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [Finset.mem_coe.mp hmem0.1, Finset.mem_coe.mp hmem0.2,
        Finset.mem_coe.mp hmem1.1, Finset.mem_coe.mp hmem1.2]
    obtain ⟨T, hTS, hTcard, hTdiff⟩ :=
      (Connected.isKMetricGenerator_iff_dist hX 2 (S : Set (Fin 4 × Fin 2))).mp hS
        (by decide : ((0 : Fin 4), (0 : Fin 2)) ≠ (2, 0))
    have hdisj : Disjoint F₄ T := Finset.disjoint_left.mpr fun z hzF hzT ↦ hTdiff z hzT <| by
      simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with rfl | rfl | rfl | rfl <;>
        simp [X, U, dist_hierarchicalProd hC4 hP2 hU, dist_cycleGraph_four,
          distThrough_cycleGraph_four_even, cycleFourDist]
    have hunion_sub : F₄ ∪ T ⊆ S :=
      Finset.union_subset hF₄_sub (fun z hz ↦ Finset.mem_coe.mp (hTS hz))
    have hF₄_card : F₄.card = 4 := by decide
    have hu : (F₄ ∪ T).card = 6 := by rw [Finset.card_union_of_disjoint hdisj, hF₄_card, hTcard]
    exact Nat.cast_le.mpr (hu.symm.trans_le (Finset.card_le_card hunion_sub))

/-- Sharpness witness for the splice (`SimpleGraph.onePointUnionPair`) additive lower bound: on the
butterfly graph `onePointUnionPair K₃ K₃ 0 0`, the $2$-metric dimension equals `2 + 2 = 4`. -/
theorem kMetricDim_butterfly_two :
    kMetricDim (onePointUnionPair (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 0) 2 =
      4 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let hG : G.Connected := connected_top (V := Fin 3)
  let φ := onePointUnionPairIso G G 0 0
  let B := onePointUnionPair G G 0 0
  have hB : B.Connected := (connected_onePointUnionPair_iff G G 0 0).mpr ⟨hG, hG⟩
  refine le_antisymm ?_ ?_
  · let L : Finset (GluingVertex φ) := {gluingInl φ 1, gluingInl φ 2}
    let R : Finset (GluingVertex φ) := {gluingInr φ 1, gluingInr φ 2}
    let S : Finset (GluingVertex φ) := L ∪ R
    have hLcard : L.card = 2 := Finset.card_pair ((gluingInl_injective φ).ne (by decide))
    have hRcard : R.card = 2 := Finset.card_pair ((gluingInr_injective φ).ne (by decide))
    have hScard : S.card ≤ 4 := (Finset.card_union_le L R).trans (by omega)
    have hLsub : (L : Set (GluingVertex φ)) ⊆ (S : Set (GluingVertex φ)) := by simp [S]
    have hRsub : (R : Set (GluingVertex φ)) ⊆ (S : Set (GluingVertex φ)) := by simp [S]
    have hLmem : ∀ z ∈ L, ∃ i : Fin 3, (i = 1 ∨ i = 2) ∧ gluingInl φ i = z := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ ⟨1, Or.inl rfl, h.symm⟩)
        fun h ↦ ⟨2, Or.inr rfl, (Finset.mem_singleton.mp h).symm⟩
    have hRmem : ∀ z ∈ R, ∃ i : Fin 3, (i = 1 ∨ i = 2) ∧ gluingInr φ i = z := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ ⟨1, Or.inl rfl, h.symm⟩)
        fun h ↦ ⟨2, Or.inr rfl, (Finset.mem_singleton.mp h).symm⟩
    have hgen : IsKMetricGenerator B 2 (S : Set (GluingVertex φ)) := by
      rw [Connected.isKMetricGenerator_iff_dist hB]
      intro u v huv
      have hrep : ∀ w : GluingVertex φ,
          (∃ x : Fin 3, gluingInl φ x = w) ∨ (∃ y : Fin 3, y ≠ 0 ∧ gluingInr φ y = w) :=
        fun w ↦ (gluingVertex_eq_inl_or_inr φ w).elim (fun ⟨x, hx⟩ ↦ Or.inl ⟨x, hx⟩)
          fun ⟨y, hy⟩ ↦ if hy0 : y = 0 then
            Or.inl ⟨0, (hy0 ▸ hy).symm ▸ gluingInl_onePointUnionPair_basepoint G G 0 0⟩
          else Or.inr ⟨y, hy0, hy⟩
      rcases hrep u with ⟨x, rfl⟩ | ⟨y, hy0, rfl⟩ <;>
        rcases hrep v with ⟨x', rfl⟩ | ⟨y', hy'0, rfl⟩
      · have hxx' : x ≠ x' := fun h ↦ huv (congrArg (gluingInl φ) h)
        by_cases hx0 : x = 0 ∨ x' = 0
        · refine ⟨R, hRsub, hRcard, fun z hz ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := hRmem z hz
          rw [dist_onePointUnionPair_inr_inl hG hG, dist_onePointUnionPair_inr_inl hG hG]
          revert hxx' hx0 hi; simp only [G, top_fin_three_dist]
          fin_cases i <;> fin_cases x <;> fin_cases x' <;> decide
        · refine ⟨L, hLsub, hLcard, fun z hz ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := hLmem z hz
          rw [dist_onePointUnionPair_inl_inl, dist_onePointUnionPair_inl_inl]
          revert hxx' hx0 hi; simp only [G, top_fin_three_dist]
          fin_cases i <;> fin_cases x <;> fin_cases x' <;> decide
      · refine ⟨L, hLsub, hLcard, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := hLmem z hz
        rw [dist_onePointUnionPair_inl_inl, dist_onePointUnionPair_inl_inr hG hG]
        revert hy'0 hi; simp only [G, top_fin_three_dist]
        fin_cases i <;> fin_cases x <;> fin_cases y' <;> decide
      · refine ⟨L, hLsub, hLcard, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := hLmem z hz
        rw [dist_onePointUnionPair_inl_inr hG hG, dist_onePointUnionPair_inl_inl]
        revert hy0 hi; simp only [G, top_fin_three_dist]
        fin_cases i <;> fin_cases y <;> fin_cases x' <;> decide
      · have hyy' : y ≠ y' := fun h ↦ huv (congrArg (gluingInr φ) h)
        refine ⟨R, hRsub, hRcard, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := hRmem z hz
        rw [dist_onePointUnionPair_inr_inr, dist_onePointUnionPair_inr_inr]
        revert hy0 hy'0 hyy' hi; simp only [G, top_fin_three_dist]
        fin_cases i <;> fin_cases y <;> fin_cases y' <;> decide
    exact (kMetricDim_le_card_of_isKMetricGenerator hgen).trans (Nat.cast_le.mpr hScard)
  · calc (4 : ℕ∞) = 2 + 2 := rfl
      _ = relKMetricDim G 2 {0} + relKMetricDim G 2 {0} := by
            rw [relKMetricDim_top_fin_three_two]
      _ ≤ kMetricDim B 2 := relKMetricDim_add_le_kMetricDim_onePointUnionPair G G 0 0 2

private def linkTopThreeDist : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℕ
  | .inl x, .inl x' => if x = x' then 0 else 1
  | .inr y, .inr y' => if y = y' then 0 else 1
  | .inl x, .inr y => (if x = 0 then 0 else 1) + 1 + (if 0 = y then 0 else 1)
  | .inr y, .inl x => (if y = 0 then 0 else 1) + 1 + (if 0 = x then 0 else 1)

private lemma dist_linkProd_top_fin_three (p q : Fin 3 ⊕ Fin 3) :
    (linkProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 0).dist p q =
      linkTopThreeDist p q := by
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top (V := Fin 3)
  rcases p with x | y <;> rcases q with x' | y'
  · rw [dist_linkProd_inl_inl, top_fin_three_dist]; rfl
  · rw [dist_linkProd_inl_inr hG hG, top_fin_three_dist, top_fin_three_dist]; rfl
  · rw [dist_linkProd_inr_inl hG hG, top_fin_three_dist, top_fin_three_dist]; rfl
  · rw [dist_linkProd_inr_inr, top_fin_three_dist]; rfl

/-- Sharpness witness for the link-product additive lower bound: on
`linkProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 0`, the $2$-metric dimension
equals `2 + 2 = 4`. -/
theorem kMetricDim_top_fin_three_linkProd_two :
    kMetricDim (linkProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 0) 2 = 4 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let Y := linkProd G G 0 0
  have hY : Y.Connected :=
    (connected_linkProd_iff G G 0 0).mpr ⟨connected_top (V := Fin 3), connected_top (V := Fin 3)⟩
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 3 ⊕ Fin 3) := {.inl 1, .inl 2, .inr 1, .inr 2}
    have hgen : IsKMetricGenerator Y 2 (S : Set (Fin 3 ⊕ Fin 3)) := by
      rw [Connected.isKMetricGenerator_finset_iff_card_filter hY]
      intro p q hpq
      simp only [Y, G, S, dist_linkProd_top_fin_three]
      revert hpq
      fin_cases p <;> fin_cases q <;> decide
    exact (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq (by decide)
  · calc (4 : ℕ∞) = 2 + 2 := rfl
      _ = relKMetricDim G 2 {0} + relKMetricDim G 2 {0} := by
            rw [relKMetricDim_top_fin_three_two]
      _ ≤ kMetricDim Y 2 := relKMetricDim_add_le_kMetricDim_linkProd G G 0 0 2

end Witnesses

end PaperLib.SimpleGraph
