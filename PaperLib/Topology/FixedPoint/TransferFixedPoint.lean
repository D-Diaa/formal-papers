/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.AbstractConvex.Regularity
public import PaperLib.Topology.FixedPoint.CorrespondenceSelection

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Transfer Open-Valued Fixed-Point Theorems and Product Correspondence Fixed Points

This module develops fixed-point theorems for correspondences with open lower sections or open
subsets of lower sections (Ansari–Yao and Tarafdar) in real topological vector spaces,
characterizes transfer open-valued lower-section correspondences, and proves Wu's product
fixed-point theorem for lower hemicontinuous correspondences into compact metrizable subsets of
Hausdorff locally convex real topological vector spaces. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `TopologicalSpace.transferOpenValued_lowerSection_iff_eq_iUnion_interior`: equivalence between
  `TransferOpenValued` on lower sections with nonempty values and covering $X$ by the interiors
  of lower sections.
- `TopologicalSpace.exists_fixedPoint_of_eq_iUnion_interior_lowerSection`,
  `TopologicalSpace.exists_fixedPoint_of_transferOpenValued_lowerSection`: Ansari–Yao fixed-point
  theorem on nonempty compact convex subsets of real topological vector spaces.
- `TopologicalSpace.exists_pi_fixedPoint_of_open_subset_lowerSection`: Tarafdar's product
  fixed-point theorem for correspondences whose lower sections contain an open cover of the
  product domain.
- `TopologicalSpace.exists_pi_fixedPoint_of_lowerHemicontinuous`: Wu's product fixed-point
  theorem for lower hemicontinuous correspondences whose closed convex hulls lie in correspondences
  taking values in compact metrizable subsets of Hausdorff locally convex spaces.

## References

- E. Tarafdar, *A fixed point theorem equivalent to the Fan–Knaster–Kuratowski–Mazurkiewicz
  theorem* (1987), Journal of Mathematical Analysis and Applications **128**, 475–479,
  doi:10.1016/0022-247x(87)90198-3.
- X. Wu, *A new fixed point theorem and its applications* (1997), Proceedings of the American
  Mathematical Society **125**, 1779–1783, doi:10.1090/s0002-9939-97-03903-8.
- Q. H. Ansari and J.-C. Yao, *A fixed point theorem and its applications to a system of
  variational inequalities* (1999), Bulletin of the Australian Mathematical Society **59**,
  433–442, doi:10.1017/s0004972700033116.
- G. X. Yuan, *KKM Theory and Applications in Nonlinear Analysis* (1999), Marcel Dekker.
- A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer, ISBN 9781441918055,
  doi:10.1007/978-0-387-21593-8.
-/

public section

open PaperLib.Topology (TransferOpenValued transferOpenValued_iff)

namespace TopologicalSpace

section TransferOpenLowerSection

/-- Equivalence between transfer open-valued lower sections with nonempty values and covering
the domain $X$ by the interiors of the lower sections $S^{-1}(y)$ ($y \in Y$). -/
theorem transferOpenValued_lowerSection_iff_eq_iUnion_interior {X Y : Type*}
    [TopologicalSpace X] {S : X → Set Y} :
    (TransferOpenValued (correspondenceLowerSection S) ∧ ∀ x : X, (S x).Nonempty) ↔
      (⋃ y : Y, interior (correspondenceLowerSection S y)) = Set.univ := by
  rw [transferOpenValued_iff]
  have huniv : (⋃ y : Y, correspondenceLowerSection S y) = Set.univ ↔ ∀ x : X, (S x).Nonempty := by
    simp [Set.ext_iff, Set.Nonempty]
  constructor
  · rintro ⟨htr, hne⟩
    rw [← htr, huniv.mpr hne]
  · intro hcov
    have hunion_univ : (⋃ y : Y, correspondenceLowerSection S y) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hcov]
      exact Set.iUnion_mono fun _ ↦ interior_subset
    exact ⟨hunion_univ.trans hcov.symm, huniv.mp hunion_univ⟩

end TransferOpenLowerSection

section AnsariYaoAndTarafdar

/-- Given a finite family of points $z : \iota \to E$ and open sets $O : \iota \to
\mathrm{Set}\,X$ covering a normal paracompact space $X$ such that $z_i \in S(x)$ for every
$x \in O_i$, there is a continuous map $g : X \to (\iota \to \mathbb{R})$ into the standard
simplex $\Delta_\iota$ with $\sum_{i \in \iota} g(x)_i z_i \in S(x)$ for every $x \in X$ whenever
$S(x)$ is convex. -/
private lemma exists_continuous_simplex_weights {X E ι : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {S : X → Set E} (hS_conv : ∀ x : X, Convex ℝ (S x)) {z : ι → E} {O : ι → Set X}
    (hO_open : ∀ i, IsOpen (O i)) (hO_mem : ∀ i, ∀ x ∈ O i, z i ∈ S x)
    (hO_cov : (⋃ i : ι, O i) = Set.univ) :
    ∃ g : X → (ι → ℝ), Continuous g ∧ ∀ x : X,
      g x ∈ kkmSimplex ι ∧ simplexBarycenter z (g x) ∈ S x := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ O hO_open
    fun x _ ↦ by rw [hO_cov]; exact Set.mem_univ x
  let g : X → (ι → ℝ) := fun x i ↦ φ i x
  have hg_cont : Continuous g := continuous_pi fun i ↦ (φ i).continuous
  have hsum : ∀ x : X, ∑ i : ι, φ i x = 1 := fun x ↦ by
    simpa [finsum_eq_sum_of_fintype] using φ.sum_eq_one (Set.mem_univ x)
  refine ⟨g, hg_cont, fun x ↦ ⟨⟨fun i ↦ φ.nonneg i x, hsum x⟩, ?_⟩⟩
  simp only [simplexBarycenter_apply, g, ← finsum_eq_sum_of_fintype]
  exact (hS_conv x).finsum_mem (fun i ↦ φ.nonneg i x) (φ.sum_eq_one (Set.mem_univ x))
    fun i hi ↦ hO_mem i x (hφ i (subset_tsupport _ hi))

/-- Given a nonempty compact normal paracompact space $X$, a convex-valued correspondence
$S : X \to \mathcal{P}(E)$ taking values in $K \subseteq E$, and an open cover
$\{V_y\}_{y \in E}$ of $X$ with $y \in S(x)$ for $x \in V_y$, there exist a nonempty finite
vertex set $t \subseteq E$ contained in $K$ and continuous barycentric weights
$g : X \to \Delta_t$ such that $\sum_{y \in t} g(x)_y y \in S(x)$ for all $x \in X$. -/
private lemma exists_continuous_simplex_weights_of_open_cover {X E : Type*} [TopologicalSpace X]
    [Nonempty X] [CompactSpace X] [NormalSpace X] [ParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] {K : Set E} {S : X → Set E}
    (hS_conv : ∀ x : X, Convex ℝ (S x)) (hS_sub : ∀ x : X, S x ⊆ K)
    {V : E → Set X} (hV_open : ∀ y : E, IsOpen (V y))
    (hV_mem : ∀ y : E, ∀ x ∈ V y, y ∈ S x) (hV_cov : (⋃ y : E, V y) = Set.univ) :
    ∃ (t : Finset E) (z : t → E) (g : X → (t → ℝ)),
      Nonempty t ∧ (∀ a : t, z a ∈ K) ∧ Continuous g ∧
        ∀ x : X, g x ∈ kkmSimplex t ∧ simplexBarycenter z (g x) ∈ S x := by
  classical
  -- Step 1: Extract a finite subcover and discard empty open sets so all vertices lie in `K`.
  have hcov_sub : (Set.univ : Set X) ⊆ ⋃ y : E, V y := by rw [hV_cov]
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov_sub
  let t' : Finset E := t.filter fun y ↦ (V y).Nonempty
  have ht'_cov : (⋃ a : t', V a.1) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x)) with ⟨y, hyt, hxVy⟩
    exact ⟨⟨y, Finset.mem_filter.mpr ⟨hyt, ⟨x, hxVy⟩⟩⟩, hxVy⟩
  have hnt : Nonempty t' := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ : x₀ ∈ ⋃ a : t', V a.1 := by rw [ht'_cov]; exact Set.mem_univ x₀
    rcases Set.mem_iUnion.mp hx₀ with ⟨a, _⟩
    exact ⟨a⟩
  -- Step 2: Build continuous simplex weights subordinate to `{V a}_{a ∈ t'}`.
  let z : t' → E := Subtype.val
  have hz_mem : ∀ a : t', z a ∈ K := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hxVy⟩ := (Finset.mem_filter.mp hy).2
    exact hS_sub x (hV_mem y x hxVy)
  obtain ⟨g, hg_cont, hg_prop⟩ := exists_continuous_simplex_weights
    hS_conv (fun a : t' ↦ hV_open a.1) (fun a x hx ↦ hV_mem a.1 x hx) ht'_cov
  exact ⟨t', z, g, hnt, hz_mem, hg_cont, hg_prop⟩

/-- Ansari–Yao fixed-point theorem in transfer open-valued subspace form: if $K \subseteq E$ is
nonempty, compact, and convex in a real topological vector space $E$, and
$S : E \to \mathcal{P}(E)$ has nonempty convex values contained in $K$ such that its restricted
lower-section correspondence $y \mapsto \{x \in K \mid y \in S(x)\}$ is transfer open-valued in
$K$, then $S$ admits a fixed point in $K$. -/
theorem exists_fixedPoint_of_transferOpenValued_lowerSection {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} {S : E → Set E} (hne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hS_ne : ∀ x ∈ K, (S x).Nonempty)
    (hS_conv : ∀ x ∈ K, Convex ℝ (S x)) (hS_sub : ∀ x ∈ K, S x ⊆ K)
    (hS_tr : TransferOpenValued (correspondenceLowerSection (fun x : K ↦ S x.1))) :
    ∃ xStar ∈ K, xStar ∈ S xStar := by
  classical
  have : Nonempty K := hne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : NormalSpace K := NormalSpace.of_compactSpace_r1Space
  have : ParacompactSpace K := paracompact_of_compact
  -- Step 1: Convert transfer open-valuedness into an open cover of `K` and extract weights.
  have hcovK : (⋃ y : E, interior (correspondenceLowerSection (fun x : K ↦ S x.1) y)) = Set.univ :=
    transferOpenValued_lowerSection_iff_eq_iUnion_interior.mp ⟨hS_tr, fun x : K ↦ hS_ne x.1 x.2⟩
  obtain ⟨t', z, g, hnt, hz_mem, hg_cont, hg_prop⟩ :=
    exists_continuous_simplex_weights_of_open_cover
      (fun x : K ↦ hS_conv x.1 x.2) (fun x : K ↦ hS_sub x.1 x.2)
      (fun _ ↦ isOpen_interior)
      (fun y x hx ↦ by
        have hmem : x ∈ correspondenceLowerSection (fun u : K ↦ S u.1) y := interior_subset hx
        exact mem_correspondenceLowerSection_iff.mp hmem)
      hcovK
  -- Step 2: Apply the locally convex fixed-point theorem on the finite simplex `kkmSimplex t'`.
  let ψ : kkmSimplex t' → K := fun w ↦
    ⟨simplexBarycenter z w.1, simplexBarycenter_mem_of_convex hK_conv hz_mem w.2⟩
  have hψ_cont : Continuous ψ :=
    ((continuous_simplexBarycenter z).comp continuous_subtype_val).subtype_mk _
  let Φ : (t' → ℝ) → (t' → ℝ) := fun w ↦ if hw : w ∈ kkmSimplex t' then g (ψ ⟨w, hw⟩) else 0
  have hΦ_on : ContinuousOn Φ (kkmSimplex t') := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (kkmSimplex t').domRestrict Φ = g ∘ ψ := by
      ext w
      dsimp only [Φ, Set.domRestrict_apply, Function.comp_apply]
      exact congrFun (dite_eq_left w.2) _
    rw [heq]
    exact hg_cont.comp hψ_cont
  have hΦ_maps : Set.MapsTo Φ (kkmSimplex t') (kkmSimplex t') := fun w hw ↦ by
    have hΦeq : Φ w = g (ψ ⟨w, hw⟩) := dite_eq_left hw
    rw [hΦeq]
    exact (hg_prop (ψ ⟨w, hw⟩)).1
  obtain ⟨wStar, hwStar_mem, hwStar_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
    (kkmSimplex_nonempty t') (isCompact_kkmSimplex t') (convex_kkmSimplex t') hΦ_on hΦ_maps
  -- Step 3: Map the simplex fixed point back into `K`.
  let xStar : E := simplexBarycenter z wStar
  have hxStarK : xStar ∈ K := simplexBarycenter_mem_of_convex hK_conv hz_mem hwStar_mem
  have hg_fix : g ⟨xStar, hxStarK⟩ = wStar := by
    have hΦeq : Φ wStar = g ⟨xStar, hxStarK⟩ := dite_eq_left hwStar_mem
    rw [← hΦeq]
    exact hwStar_fix.eq
  refine ⟨xStar, hxStarK, ?_⟩
  have hmemS := (hg_prop ⟨xStar, hxStarK⟩).2
  rwa [hg_fix] at hmemS

/-- Ansari–Yao fixed-point theorem: let $K$ be a nonempty compact convex subset of a real
topological vector space $E$, and let $S : E \to \mathcal{P}(E)$ be a correspondence with
convex values contained in $K$ such that $K \subseteq \bigcup_{y \in E} \mathrm{int}(S^{-1}(y))$.
Then there exists $x^* \in K$ such that $x^* \in S(x^*)$. -/
theorem exists_fixedPoint_of_eq_iUnion_interior_lowerSection {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} {S : E → Set E} (hne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hS_conv : ∀ x ∈ K, Convex ℝ (S x))
    (hS_sub : ∀ x ∈ K, S x ⊆ K)
    (hcov : K ⊆ ⋃ y : E, interior (correspondenceLowerSection S y)) :
    ∃ xStar ∈ K, xStar ∈ S xStar := by
  have hcovK :
      (⋃ y : E, interior (correspondenceLowerSection (fun x : K ↦ S x.1) y)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hcov x.2) with ⟨y, hxVy⟩
    refine ⟨y, mem_interior.mpr ⟨((↑) : K → E) ⁻¹' interior (correspondenceLowerSection S y), ?_,
      isOpen_interior.preimage continuous_subtype_val, hxVy⟩⟩
    intro u hu
    exact mem_correspondenceLowerSection_iff.mpr
      (mem_correspondenceLowerSection_iff.mp (interior_subset hu))
  obtain ⟨hS_tr, hS_ne⟩ := transferOpenValued_lowerSection_iff_eq_iUnion_interior.mpr hcovK
  exact exists_fixedPoint_of_transferOpenValued_lowerSection hne hK_cpt hK_conv
    (fun x hx ↦ hS_ne ⟨x, hx⟩) hS_conv hS_sub hS_tr

/-- Tarafdar's product fixed-point theorem: for each $i \in \iota$, let $K_i$ be a nonempty compact
convex subset of a real topological vector space $E_i$, and let $S_i : \prod_j E_j \to
\mathcal{P}(E_i)$ have convex values in $K_i$ such that each lower section $S_i^{-1}(y_i)$
contains an open subset $O_{i, y_i}$ with $\prod_j K_j \subseteq \bigcup_{y_i \in E_i} O_{i, y_i}$.
Then there exists $x^* \in \prod_j K_j$ such that $x^*_i \in S_i(x^*)$ for every $i \in \iota$. -/
theorem exists_pi_fixedPoint_of_open_subset_lowerSection {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    {K : ∀ i, Set (E i)} {S : ∀ i, (∀ j, E j) → Set (E i)}
    (hne : ∀ i, (K i).Nonempty) (hK_cpt : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hS_conv : ∀ i, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (S i x))
    (hS_sub : ∀ i, ∀ x ∈ Set.pi Set.univ K, S i x ⊆ K i)
    (O : ∀ i, E i → Set (∀ j, E j))
    (hO_open : ∀ i (y : E i), IsOpen (O i y))
    (hO_sub : ∀ i (y : E i), O i y ⊆ correspondenceLowerSection (S i) y)
    (hO_cov : ∀ i, Set.pi Set.univ K ⊆ ⋃ y : E i, O i y) :
    ∃ xStar ∈ Set.pi Set.univ K, ∀ i, xStar i ∈ S i xStar := by
  classical
  let X : Set (∀ j, E j) := Set.pi Set.univ K
  have hX_ne : X.Nonempty := ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  have hX_cpt : IsCompact X := isCompact_univ_pi hK_cpt
  have : Nonempty X := hX_ne.to_subtype
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_cpt
  have : NormalSpace X := NormalSpace.of_compactSpace_r1Space
  have : ParacompactSpace X := paracompact_of_compact
  -- Step 1: For each coordinate `i`, construct finite simplex weights over `X`.
  have hsel_i : ∀ i : ι, ∃ (t : Finset (E i)) (z : t → E i) (g : X → (t → ℝ)),
      Nonempty t ∧ (∀ a : t, z a ∈ K i) ∧ Continuous g ∧
        ∀ x : X, g x ∈ kkmSimplex t ∧ simplexBarycenter z (g x) ∈ S i x.1 := by
    intro i
    refine exists_continuous_simplex_weights_of_open_cover
      (fun x : X ↦ hS_conv i x.1 x.2) (fun x : X ↦ hS_sub i x.1 x.2)
      (fun y : E i ↦ (hO_open i y).preimage continuous_subtype_val)
      (fun y x hx ↦ hO_sub i y hx) ?_
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hO_cov i x.2)
  choose t z g hnt hz_mem hg_cont hg_prop using hsel_i
  -- Step 2: Apply Fan–Glicksberg–Tychonoff on the product simplex `Δ = ∏ i, kkmSimplex (t i)`.
  let Δ : Set (∀ i : ι, t i → ℝ) := Set.pi Set.univ fun i ↦ kkmSimplex (t i)
  have hΔ_ne : Δ.Nonempty :=
    ⟨fun i ↦ (kkmSimplex_nonempty (t i)).choose, fun i _ ↦ (kkmSimplex_nonempty (t i)).choose_spec⟩
  have hΔ_cpt : IsCompact Δ := isCompact_univ_pi fun i ↦ isCompact_kkmSimplex (t i)
  have hΔ_conv : Convex ℝ Δ := convex_pi fun i _ ↦ convex_kkmSimplex (t i)
  let ψ : Δ → X := fun w ↦
    ⟨fun i ↦ simplexBarycenter (z i) (w.1 i),
      fun i _ ↦ simplexBarycenter_mem_of_convex (hK_conv i) (hz_mem i) (w.2 i trivial)⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk
    (continuous_pi fun i ↦
      (continuous_simplexBarycenter (z i)).comp ((continuous_apply i).comp continuous_subtype_val))
    _
  let Φ : (∀ i : ι, t i → ℝ) → (∀ i : ι, t i → ℝ) := fun w i ↦
    if hw : w ∈ Δ then g i (ψ ⟨w, hw⟩) else 0
  have hΦ_on : ContinuousOn Φ Δ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Δ.domRestrict Φ = fun w : Δ ↦ fun i ↦ g i (ψ w) := by
      ext w i
      simp [Φ, w.2]
    rw [heq]
    exact continuous_pi fun i ↦ (hg_cont i).comp hψ_cont
  have hΦ_maps : Set.MapsTo Φ Δ Δ := fun w hw i _ ↦ by
    have hΦeq : Φ w i = g i (ψ ⟨w, hw⟩) := by simp [Φ, hw]
    rw [hΦeq]
    exact (hg_prop i (ψ ⟨w, hw⟩)).1
  obtain ⟨wStar, hwStar_mem, hwStar_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
    hΔ_ne hΔ_cpt hΔ_conv hΦ_on hΦ_maps
  -- Step 3: Map the product-simplex fixed point back to `X`.
  let xStar : ∀ j, E j := (ψ ⟨wStar, hwStar_mem⟩).1
  have hxStar : xStar ∈ X := (ψ ⟨wStar, hwStar_mem⟩).2
  refine ⟨xStar, hxStar, fun i ↦ ?_⟩
  have hΦeq : Φ wStar i = g i ⟨xStar, hxStar⟩ := by simp [Φ, xStar, ψ, hwStar_mem]
  have hg_fix : g i ⟨xStar, hxStar⟩ = wStar i := by
    rw [← hΦeq]
    exact congrFun hwStar_fix.eq i
  have hmemS := (hg_prop i ⟨xStar, hxStar⟩).2
  rwa [hg_fix] at hmemS

end AnsariYaoAndTarafdar

section WuLowerHemicontinuousPi

private lemma lowerHemicontinuous_convexHull {X E : Type*} [TopologicalSpace X] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : X → Set E}
    (hS : LowerHemicontinuous S) :
    LowerHemicontinuous (fun x ↦ convexHull ℝ (S x)) := by
  rw [lowerHemicontinuous_iff] at hS ⊢
  intro x
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y₀, hy₀_hull, hy₀U⟩
  rw [convexHull_eq] at hy₀_hull
  rcases hy₀_hull with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  classical
  let fComb : (t → E) → E := fun v ↦ ∑ i : t, w i.1 • v i
  have hfComb_cont : Continuous fComb := by fun_prop
  let z₀ : t → E := fun i ↦ z i.1
  have hz_pre : z₀ ∈ fComb ⁻¹' U := by
    change ∑ i : t, w i.1 • z i.1 ∈ U
    rw [Finset.sum_coe_sort t (fun i ↦ w i • z i), ← t.centerMass_eq_of_sum_1 z hw1]
    exact hy₀U
  rcases isOpen_pi_iff.mp (hU.preimage hfComb_cont) z₀ hz_pre with ⟨J, V, hV_open, hJV⟩
  let W : t → Set E := fun i ↦ if i ∈ J then V i else Set.univ
  have hW_open : ∀ i : t, IsOpen (W i) := fun i ↦ by
    dsimp only [W]; split_ifs with hiJ
    · exact (hV_open i hiJ).1
    · exact isOpen_univ
  have hzW : ∀ i : t, z₀ i ∈ W i := fun i ↦ by
    dsimp only [W]; split_ifs with hiJ
    · exact (hV_open i hiJ).2
    · exact Set.mem_univ _
  have hK_lhc : ∀ i ∈ (Finset.univ : Finset t), ∀ᶠ x' in nhds x, (S x' ∩ W i).Nonempty := fun i _ ↦
    lowerHemicontinuousAt_iff.mp (hS x) (W i) (hW_open i) ⟨z₀ i, hzS i.1 i.2, hzW i⟩
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr hK_lhc] with x' hx'
  choose v hvS hvW using fun i : t ↦ hx' i (Finset.mem_univ i)
  let v' : ι → E := fun i ↦ if hi : i ∈ t then v ⟨i, hi⟩ else z i
  refine ⟨fComb v, ?_, hJV fun j hjJ ↦ ?_⟩
  · rw [convexHull_eq]
    refine ⟨ι, t, w, v', hw0, hw1, fun i hi ↦ ?_, ?_⟩
    · simp only [v', hi, ↓reduceDIte]
      exact hvS ⟨i, hi⟩
    · rw [t.centerMass_eq_of_sum_1 v' hw1, ← Finset.sum_coe_sort t (fun i ↦ w i • v' i)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v', i.2]
  · have h1 : v j ∈ W j := hvW j
    dsimp only [W] at h1
    rwa [ite_eq_left] at h1

private lemma lowerHemicontinuous_closure {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {S : X → Set E} (hS : LowerHemicontinuous S) :
    LowerHemicontinuous (fun x ↦ closure (S x)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hS ⊢
  intro U hU
  have heq : {x | (closure (S x) ∩ U).Nonempty} = {x | (S x ∩ U).Nonempty} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy_cl, hyU⟩
      obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.mp hy_cl U hU hyU
      exact ⟨z, hzS, hzU⟩
    · exact fun h ↦ h.mono (Set.inter_subset_inter_left U subset_closure)
  rw [heq]
  exact hS U hU

/-- Given a compact metrizable subset $D$ of a Hausdorff locally convex real topological vector
space $E$, there exists a continuous linear map $\Phi : E \to \mathbb{R}^{\mathbb{N}}$ that is
injective on $\overline{\mathrm{conv}}(D)$. -/
private lemma exists_continuousLinearMap_injOn_closure_convexHull {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [LocallyConvexSpace ℝ E] {D : Set E}
    (hD_cpt : IsCompact D) (hD_metr : TopologicalSpace.MetrizableSpace D) :
    ∃ Φ : E →L[ℝ] (ℕ → ℝ), Set.InjOn Φ (closure (convexHull ℝ D)) := by
  classical
  have : TopologicalSpace.MetrizableSpace D := hD_metr
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_cpt
  -- Step 1: Pick a countable dense subset of restricted continuous linear functionals on `D`.
  let res : StrongDual ℝ E → C(D, ℝ) :=
    fun ℓ ↦ ⟨fun y : D ↦ ℓ y.1, ℓ.continuous.comp continuous_subtype_val⟩
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range res)
  let A : Set C(D, ℝ) := Subtype.val '' s
  have hA_sub : A ⊆ Set.range res := Subtype.coe_image_subset (Set.range res) s
  have hA_cnt : A.Countable := hs_cnt.image Subtype.val
  have hA_dense : Set.range res ⊆ closure A := by
    intro g hg
    have hg_cl : (⟨g, hg⟩ : Set.range res) ∈ closure s := hs_dense ⟨g, hg⟩
    rw [mem_closure_iff]
    intro U hU hgU
    obtain ⟨⟨y, hy_range⟩, hyU, hys⟩ :=
      mem_closure_iff.mp hg_cl (((↑) : Set.range res → C(D, ℝ)) ⁻¹' U)
        (hU.preimage continuous_subtype_val) hgU
    exact ⟨y, hyU, ⟨⟨y, hy_range⟩, hys, rfl⟩⟩
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    rw [Set.not_nonempty_iff_eq_empty] at hA_emp
    have h0 : res 0 ∈ closure A := hA_dense (Set.mem_range_self 0)
    simp [hA_emp] at h0
  obtain ⟨a, ha_surj⟩ := hA_cnt.exists_surjective hA_ne
  choose ℓ hℓ using fun m : ℕ ↦ hA_sub (a m).2
  -- Step 2: Verify `Φ = ContinuousLinearMap.pi ℓ` separates points of `closure (convexHull ℝ D)`.
  refine ⟨ContinuousLinearMap.pi ℓ, ?_⟩
  intro x hxC y hyC hΦxy
  by_contra hxy
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_point_point hxy
  let ε : ℝ := (f y - f x) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let P : Set (D × C(D, ℝ)) := {p | |p.2 p.1 - res f p.1| < ε}
  have hP_open : IsOpen P := isOpen_lt
    (continuous_abs.comp
      ((continuous_eval.comp (continuous_snd.prodMk continuous_fst)).sub
        ((map_continuous (res f)).comp continuous_fst)))
    continuous_const
  have hP_sub : (Set.univ : Set D) ×ˢ ({res f} : Set C(D, ℝ)) ⊆ P := by
    rintro ⟨z, g⟩ ⟨_, rfl⟩
    simpa [P] using hε
  obtain ⟨V, W, _, hW_open, hV_univ, hresW, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hP_open hP_sub
  obtain ⟨g, hgW, hgA⟩ := mem_closure_iff.mp (hA_dense (Set.mem_range_self f)) W hW_open (hresW rfl)
  obtain ⟨m, hm⟩ := ha_surj ⟨g, hgA⟩
  have hgm : res (ℓ m) = g := by
    rw [hℓ m]
    exact congrArg Subtype.val hm
  let Sε : Set E := {z : E | |ℓ m z - f z| ≤ ε}
  have hSε_closed : IsClosed Sε :=
    isClosed_le (continuous_abs.comp ((ℓ m).continuous.sub f.continuous)) continuous_const
  have hSε_conv : Convex ℝ Sε := by
    have heq : Sε = (ℓ m - f) ⁻¹' Set.Icc (-ε) ε := by
      ext z
      simp [Sε, abs_le]
    rw [heq]
    exact (convex_Icc (-ε) ε).linear_preimage (ℓ m - f).toLinearMap
  have hDSε : D ⊆ Sε := fun z hzD ↦ by
    have hzP : (⟨z, hzD⟩, g) ∈ P := hVW (Set.mk_mem_prod (hV_univ (Set.mem_univ _)) hgW)
    rw [← hgm] at hzP
    exact le_of_lt (show |ℓ m z - f z| < ε from hzP)
  have hCSε : closure (convexHull ℝ D) ⊆ Sε :=
    hSε_closed.closure_subset_iff.mpr (convexHull_min hDSε hSε_conv)
  have hx_le : |ℓ m x - f x| ≤ ε := hCSε hxC
  have hy_le : |ℓ m y - f y| ≤ ε := hCSε hyC
  have hℓ_eq : ℓ m x = ℓ m y := congrFun hΦxy m
  have hfyx : f y - f x ≤ |ℓ m x - f x| + |ℓ m y - f y| := by
    rw [hℓ_eq]
    linarith [le_abs_self (ℓ m y - f x), neg_abs_le (ℓ m y - f y)]
  have : f y - f x ≤ 2 * ε := by linarith
  dsimp [ε] at this
  linarith

private lemma exists_continuous_selection_closedConvexHull_compactMetrizable {X E : Type*}
    [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    {K D : Set E} {S : X → Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hD_sub : D ⊆ K) (hD_cpt : IsCompact D) (hD_metr : TopologicalSpace.MetrizableSpace D)
    (hS_ne : ∀ x : X, (S x).Nonempty) (hS_sub : ∀ x : X, S x ⊆ D)
    (hS_lhc : LowerHemicontinuous S) :
    ∃ g : X → E, Continuous g ∧ ∀ x : X, g x ∈ closure (convexHull ℝ (S x)) := by
  classical
  -- Step 1: Embed `C := closure (convexHull ℝ D)` homeomorphically into `ℕ → ℝ`.
  let C : Set E := closure (convexHull ℝ D)
  have hCK : C ⊆ K := hK_cpt.isClosed.closure_subset_iff.mpr (convexHull_min hD_sub hK_conv)
  have hC_cpt : IsCompact C := hK_cpt.of_isClosed_subset isClosed_closure hCK
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  obtain ⟨Φ, hinj⟩ := exists_continuousLinearMap_injOn_closure_convexHull hD_cpt hD_metr
  let φC : C → (ℕ → ℝ) := fun c ↦ Φ c.1
  have hφC_emb : Topology.IsClosedEmbedding φC :=
    (Φ.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun c₁ c₂ h ↦ Subtype.ext (hinj c₁.2 c₂.2 h))
  let e : C ≃ₜ Set.range φC := hφC_emb.toHomeomorph
  -- Step 2: Push `F x := closure (convexHull ℝ (S x))` forward to `ℕ → ℝ` and apply Michael.
  let F : X → Set E := fun x ↦ closure (convexHull ℝ (S x))
  have hFC : ∀ x : X, F x ⊆ C := fun x ↦ closure_mono (convexHull_mono (hS_sub x))
  have hF_lhc : LowerHemicontinuous F :=
    lowerHemicontinuous_closure (lowerHemicontinuous_convexHull hS_lhc)
  let G : X → Set (ℕ → ℝ) := fun x ↦ Φ '' F x
  have hG_lhc : LowerHemicontinuous G := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hF_lhc ⊢
    intro U hU
    have heq : {x | (G x ∩ U).Nonempty} = {x | (F x ∩ Φ ⁻¹' U).Nonempty} := by
      ext x
      simp only [Set.mem_ofPred_eq, G, Set.Nonempty, Set.mem_inter_iff, Set.mem_image,
        Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨z, hzF, rfl⟩, hzU⟩
        exact ⟨z, hzF, hzU⟩
      · rintro ⟨z, hzF, hzU⟩
        exact ⟨Φ z, ⟨z, hzF, rfl⟩, hzU⟩
    rw [heq]
    exact hF_lhc (Φ ⁻¹' U) (hU.preimage Φ.continuous)
  have hG_ne : ∀ x : X, (G x).Nonempty := fun x ↦
    ((hS_ne x).mono ((subset_convexHull ℝ (S x)).trans subset_closure)).image Φ
  have hG_conv : ∀ x : X, Convex ℝ (G x) := fun x ↦
    (convex_convexHull ℝ (S x)).closure.linear_image Φ.toLinearMap
  have hG_closed : ∀ x : X, IsClosed (G x) := fun x ↦
    ((hC_cpt.of_isClosed_subset isClosed_closure (hFC x)).image Φ.continuous).isClosed
  obtain ⟨g', hg'_cont, hg'_mem⟩ := hG_lhc.exists_continuous_selection hG_ne hG_conv hG_closed
  -- Step 3: Pull the continuous selection `g'` back along `e.symm`.
  have hg'_range : ∀ x : X, g' x ∈ Set.range φC := by
    intro x
    rcases hg'_mem x with ⟨z, hzF, hΦz⟩
    exact ⟨⟨z, hFC x hzF⟩, hΦz⟩
  let g : X → E := fun x ↦ (e.symm ⟨g' x, hg'_range x⟩).1
  refine ⟨g, continuous_subtype_val.comp (e.symm.continuous.comp (hg'_cont.subtype_mk _)),
    fun x ↦ ?_⟩
  rcases hg'_mem x with ⟨z, hzF, hΦz⟩
  have hΦg : Φ (g x) = Φ z := by
    rw [hΦz]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g' x, hg'_range x⟩)
  have hgz : g x = z := hinj (e.symm ⟨g' x, hg'_range x⟩).2 (hFC x hzF) hΦg
  rwa [hgz]

/-- Wu's product fixed-point theorem: for each $i \in \iota$, let $K_i$ be a nonempty compact convex
subset of a Hausdorff locally convex real topological vector space $E_i$, let $D_i \subseteq K_i$
be a compact metrizable subset, and let $S_i, T_i : \prod_j E_j \to \mathcal{P}(E_i)$ be
correspondences such that on $X = \prod_j K_j$, $S_i$ is lower hemicontinuous with nonempty values
contained in $D_i$ and $\overline{\mathrm{co}}\, S_i(x) \subseteq T_i(x)$. Then there exists
$x^* \in \prod_j K_j$ such that $x^*_i \in T_i(x^*)$ for every $i \in \iota$. -/
theorem exists_pi_fixedPoint_of_lowerHemicontinuous {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)]
    {K D : ∀ i, Set (E i)} {S T : ∀ i, (∀ j, E j) → Set (E i)}
    (hne : ∀ i, (K i).Nonempty) (hK_cpt : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hD_sub : ∀ i, D i ⊆ K i) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_metr : ∀ i, TopologicalSpace.MetrizableSpace (D i))
    (hS_ne : ∀ i, ∀ x ∈ Set.pi Set.univ K, (S i x).Nonempty)
    (hS_sub : ∀ i, ∀ x ∈ Set.pi Set.univ K, S i x ⊆ D i)
    (hS_lhc : ∀ i, LowerHemicontinuousOn (S i) (Set.pi Set.univ K))
    (hST : ∀ i, ∀ x ∈ Set.pi Set.univ K, closure (convexHull ℝ (S i x)) ⊆ T i x) :
    ∃ xStar ∈ Set.pi Set.univ K, ∀ i, xStar i ∈ T i xStar := by
  classical
  let X : Set (∀ j, E j) := Set.pi Set.univ K
  have hX_ne : X.Nonempty := ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  have hX_cpt : IsCompact X := isCompact_univ_pi hK_cpt
  have hX_conv : Convex ℝ X := convex_pi fun i _ ↦ hK_conv i
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_cpt
  have : NormalSpace X := NormalSpace.of_compactSpace_r1Space
  have : ParacompactSpace X := paracompact_of_compact
  -- Step 1: Select a continuous map `g i : X → E i` inside `closure (convexHull ℝ (S i x))`.
  have hsel : ∀ i : ι, ∃ g : X → E i, Continuous g ∧
      ∀ x : X, g x ∈ closure (convexHull ℝ (S i x.1)) := by
    intro i
    refine exists_continuous_selection_closedConvexHull_compactMetrizable
      (hK_cpt i) (hK_conv i) (hD_sub i) (hD_cpt i) (hD_metr i)
      (fun x : X ↦ hS_ne i x.1 x.2) (fun x : X ↦ hS_sub i x.1 x.2) ?_
    rw [lowerHemicontinuous_iff]
    intro x
    rw [lowerHemicontinuousAt_iff]
    intro U hU hneU
    have hlhc := lowerHemicontinuousWithinAt_iff.mp
      (lowerHemicontinuousOn_iff.mp (hS_lhc i) x.1 x.2) U hU hneU
    rwa [nhdsWithin_eq_map_subtype_coe] at hlhc
  choose g hg_cont hg_mem using hsel
  have hg_K : ∀ i : ι, ∀ x : X, g i x ∈ K i := by
    intro i x
    have hsub : closure (convexHull ℝ (S i x.1)) ⊆ K i :=
      (hK_cpt i).isClosed.closure_subset_iff.mpr
        (convexHull_min ((hS_sub i x.1 x.2).trans (hD_sub i)) (hK_conv i))
    exact hsub (hg_mem i x)
  -- Step 2: Apply Fan–Glicksberg–Tychonoff to the product selection `x ↦ (g i x)_i` on `X`.
  let Φ : (∀ j, E j) → (∀ j, E j) := fun x i ↦ if hx : x ∈ X then g i ⟨x, hx⟩ else x i
  have hΦ_on : ContinuousOn Φ X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : X.domRestrict Φ = fun x : X ↦ fun i ↦ g i x := by
      ext x i
      simp [Φ, x.2]
    rw [heq]
    exact continuous_pi hg_cont
  have hΦ_maps : Set.MapsTo Φ X X := fun x hx i _ ↦ by
    have hΦeq : Φ x i = g i ⟨x, hx⟩ := by simp [Φ, hx]
    rw [hΦeq]
    exact hg_K i ⟨x, hx⟩
  obtain ⟨xStar, hxStar, hxStar_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
    hX_ne hX_cpt hX_conv hΦ_on hΦ_maps
  refine ⟨xStar, hxStar, fun i ↦ hST i xStar hxStar ?_⟩
  have hΦeq : Φ xStar i = g i ⟨xStar, hxStar⟩ := by simp [Φ, hxStar]
  have hg_fix : g i ⟨xStar, hxStar⟩ = xStar i := by
    rw [← hΦeq]
    exact congrFun hxStar_fix.eq i
  rw [← hg_fix]
  exact hg_mem i ⟨xStar, hxStar⟩

end WuLowerHemicontinuousPi

end TopologicalSpace
