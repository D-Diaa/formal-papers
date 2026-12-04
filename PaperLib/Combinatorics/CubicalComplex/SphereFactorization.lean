module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.Combinatorics.CubicalComplex.Factorization
public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import PaperLib.Combinatorics.BlockDesign.SkolemSteinerTriple
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Danzer's Exponential Complex, Kühnel–Schulz Correspondence, and Cube-Sphere Conjecture

Domain-agnostic theory of Danzer's exponential complex $2^K$, the Kühnel–Schulz manifold/sphere
equivalence and Eulerian cubical manifold theorem, factorization transport
$L \mid K \Rightarrow 2^L \mid 2^K$, Steiner-design cube-skeleton constructions, and the canonical
open conjecture on cube-skeleton factorizations into canonical cubical spheres:

1. **Danzer's Exponential Complex (`PreAbstractSimplicialComplex.danzerComplex`)**:
   - Construction of `K.danzerComplex : CubicalComplex ι` ($2^K$), finiteness, and exact vertex
     links (`K.danzerComplex.vertexLink x = K`) and face links
     (`K.danzerComplex.faceLink c = K.link c.freeFinset`).
   - Exact cube-skeleton and boundary identifications:
     `danzerComplex_skeleton_top` (`2^{\Delta_{n-1}^{l-1}} = \mathcal{Q}_n^l`) and
     `danzerComplex_simplexBoundary` (`2^{\partial \Delta_k} = \mathcal{Q}_{k+1}^k`).
   - Purity equivalence (`isPure_danzerComplex_iff`) and factorization transport
     (`PreAbstractSimplicialComplex.Factors.danzerComplex`:
     $L \mid_d K \Rightarrow 2^L \mid_{d+1} 2^K$).
   - **Kühnel–Schulz theorems**:
     - `PreAbstractSimplicialComplex.isCombinatorialManifold_danzerComplex_iff`: $2^K$ is a
       combinatorial cubical `k`-manifold iff `K` is a combinatorial `(k - 1)`-sphere.
     - `PreAbstractSimplicialComplex.IsCombinatorialSphere.isEulerianCubicalManifold_danzerComplex`:
       if `K` is a combinatorial `(k - 1)`-sphere (`1 ≤ k`), then $2^K$ is an Eulerian cubical
       `k`-manifold (`CubicalComplex.IsEulerianCubicalManifold`).
2. **Design Constructions and Canonical Open Conjecture**:
   - `CubicalComplex.factors_cubeSkeleton_of_isTDesign`: every nonempty Steiner system
     $S(l, l+1, n)$ (`Finset.IsTDesign l n (l + 1) 1`) yields a cubical factorization of
     `(⊤ : CubicalComplex (Fin n)).skeleton l` by `(⊤ : CubicalComplex (Fin (l + 1))).skeleton l`.
   - `CubicalComplex.CubeCanonicalSphereFactorizationConjecture`: the open necessity conjecture
     (Hammack–Kainen 2021) asserting that when `(⊤ : CubicalComplex (Fin (l + 1))).skeleton l`
     factors `(⊤ : CubicalComplex (Fin n)).skeleton l`, `n` does not lie in
     `PaperLib.BlockDesign.steinerExceptionalSet (l + 1) l`, together with unconditional proofs at
     `l = 1` (`factors_cubeSkeleton_one_iff`) and `l = 2` (`factors_cubeSkeleton_two_iff`).

## Main declarations

- `PreAbstractSimplicialComplex.danzerComplex`, `PreAbstractSimplicialComplex.danzerComplex_def`,
  `PreAbstractSimplicialComplex.mem_danzerComplex_iff`,
  `PreAbstractSimplicialComplex.mem_danzerComplex_iff_of_dim_pos`,
  `PreAbstractSimplicialComplex.danzerComplex_bot`,
  `PreAbstractSimplicialComplex.danzerComplex_eq_bot_iff`,
  `PreAbstractSimplicialComplex.finite_cells_danzerComplex`,
  `PreAbstractSimplicialComplex.danzerComplex_skeleton_top`,
  `PreAbstractSimplicialComplex.danzerComplex_simplexBoundary`,
  `PreAbstractSimplicialComplex.vertexLink_danzerComplex`,
  `PreAbstractSimplicialComplex.faceLink_danzerComplex`,
  `PreAbstractSimplicialComplex.isPure_danzerComplex_iff`,
  `CubicalComplex.IsCombinatorialManifold`, `CubicalComplex.isCombinatorialManifold_def`,
  `CubicalComplex.isCombinatorialManifold_iff`,
  `PreAbstractSimplicialComplex.isCombinatorialManifold_danzerComplex_iff`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.isEulerianCubicalManifold_danzerComplex`,
  `PreAbstractSimplicialComplex.Factors.danzerComplex`,
  `CubicalComplex.factors_cubeSkeleton_of_isTDesign`,
  `CubicalComplex.CubeCanonicalSphereFactorizationConjecture`,
  `CubicalComplex.cubeCanonicalSphereFactorizationConjecture_def`,
  `CubicalComplex.cubeCanonicalSphereFactorizationConjecture_iff`,
  `CubicalComplex.cubeCanonicalSphereFactorizationConjecture_iff_exists_isTDesign`,
  `CubicalComplex.factors_cubeSkeleton_one_iff`,
  `CubicalComplex.factors_cubeSkeleton_two_iff`.
-/

@[expose] public section

open Finset

/-! ### 1. Danzer's Exponential Complex `2^K`, Vertex/Face Links, and Kühnel–Schulz Theorem -/

namespace PreAbstractSimplicialComplex

section DanzerExponential

variable {ι κ : Type*}

/-- **Danzer's exponential complex** $2^K$ of a simplicial precomplex
`K : PreAbstractSimplicialComplex ι`: the cubical complex on `ι` whose cells are all
finite-dimensional subcubes `c` whose free coordinates are contained in some simplex `σ ∈ K` and
whose unused coordinates (`{i} ∉ K`) are pinned to `false`. -/
def danzerComplex (K : PreAbstractSimplicialComplex ι) : CubicalComplex ι where
  cells :=
    {c : Subcube ι |
      (∃ σ ∈ K, ∃ hfin : c.IsFiniteDim, hfin.freeFinset ⊆ σ) ∧
      ∀ i : ι, ({i} : Finset ι) ∉ K → c i = some false}
  isFiniteDim_mem' _ hc := hc.1.choose_spec.2.choose
  down_closed' c d hc hdc := by
    obtain ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩ := hc
    have hdfin : d.IsFiniteDim := hfin.mono hdc
    refine ⟨⟨σ, hσK, hdfin, ?_⟩, ?_⟩
    · intro i hi
      rw [Subcube.mem_freeFinset_iff] at hi
      exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr (Subcube.freeSet_mono hdc hi))
    · intro i hi
      exact hdc i false (hpin i hi)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.danzerComplex`. -/
lemma danzerComplex_def (K : PreAbstractSimplicialComplex ι) :
    K.danzerComplex =
      ⟨{c : Subcube ι |
        (∃ σ ∈ K, ∃ hfin : c.IsFiniteDim, hfin.freeFinset ⊆ σ) ∧
        ∀ i : ι, ({i} : Finset ι) ∉ K → c i = some false},
        fun _ hc ↦ hc.1.choose_spec.2.choose,
        fun _ _ hc hdc ↦ by
          obtain ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩ := hc
          refine ⟨⟨σ, hσK, hfin.mono hdc, fun i hi ↦ ?_⟩, fun i hi ↦ hdc i false (hpin i hi)⟩
          rw [Subcube.mem_freeFinset_iff] at hi
          exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr (Subcube.freeSet_mono hdc hi))⟩ := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.danzerComplex`. -/
@[simp, grind =] theorem mem_danzerComplex_iff {K : PreAbstractSimplicialComplex ι}
    {c : Subcube ι} :
    c ∈ K.danzerComplex ↔
      (∃ σ ∈ K, ∃ hfin : c.IsFiniteDim, hfin.freeFinset ⊆ σ) ∧
      ∀ i : ι, ({i} : Finset ι) ∉ K → c i = some false := Iff.rfl

/-- Characterization of positive-dimensional cells of `K.danzerComplex`. -/
theorem mem_danzerComplex_iff_of_dim_pos {K : PreAbstractSimplicialComplex ι} {c : Subcube ι}
    (hpos : 1 ≤ c.dim) :
    c ∈ K.danzerComplex ↔
      (∃ hfin : c.IsFiniteDim, hfin.freeFinset ∈ K) ∧
      ∀ i : ι, ({i} : Finset ι) ∉ K → c i = some false := by
  constructor
  · rintro ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩
    have hne : hfin.freeFinset.Nonempty := by
      rw [← Finset.card_pos, hfin.card_freeFinset]
      exact hpos
    exact ⟨⟨hfin, (K.isRelLowerSet_faces hσK).2 hsub hne⟩, hpin⟩
  · rintro ⟨⟨hfin, hcK⟩, hpin⟩
    exact ⟨⟨hfin.freeFinset, hcK, hfin, Finset.Subset.rfl⟩, hpin⟩

/-- Danzer's exponential complex of the empty simplicial complex `⊥` is `⊥`. -/
@[simp] theorem danzerComplex_bot : (⊥ : PreAbstractSimplicialComplex ι).danzerComplex = ⊥ := by
  ext c
  simp only [mem_danzerComplex_iff, CubicalComplex.mem_bot_iff, iff_false, not_and]
  rintro ⟨σ, hσ, -⟩ _
  exact hσ

/-- `K.danzerComplex = ⊥ ↔ K = ⊥`. -/
@[simp] theorem danzerComplex_eq_bot_iff {K : PreAbstractSimplicialComplex ι} :
    K.danzerComplex = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hex : ∃ σ : Finset ι, σ ∈ K := by
      by_contra hnone
      push Not at hnone
      exact hne (SetLike.ext fun σ ↦ ⟨fun hs ↦ (hnone σ hs).elim, False.elim⟩)
    obtain ⟨σ, hσK⟩ := hex
    let x : ι → Bool := fun _ ↦ false
    have hc : Subcube.vertex x ∈ K.danzerComplex := by
      refine ⟨⟨σ, hσK, Subcube.isFiniteDim_vertex x, ?_⟩, fun i _ ↦ Subcube.vertex_apply x i⟩
      intro i hi
      rw [Subcube.mem_freeFinset_iff] at hi
      simp [Subcube.vertex_apply] at hi
    rw [h] at hc
    exact hc
  · rintro rfl; exact danzerComplex_bot

/-- If `K` has finitely many faces, then `K.danzerComplex` has finitely many cells. -/
theorem finite_cells_danzerComplex {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.danzerComplex.cells.Finite := by
  classical
  let Vset : Set ι := ⋃ σ ∈ K.faces, (σ : Set ι)
  have hVfin : Vset.Finite := hK.biUnion fun σ _ ↦ σ.finite_toSet
  let V : Finset ι := hVfin.toFinset
  let f : Subcube ι → (V → Option Bool) := fun c i ↦ c i.1
  have hf_inj : Set.InjOn f K.danzerComplex.cells := by
    intro c₁ hc₁ c₂ hc₂ heq
    refine Subcube.ext fun i ↦ ?_
    by_cases hiV : i ∈ V
    · exact congrFun heq ⟨i, hiV⟩
    · have hinot : ({i} : Finset ι) ∉ K := by
        intro hising
        apply hiV
        rw [hVfin.mem_toFinset]
        exact Set.mem_biUnion hising (Finset.mem_singleton_self i)
      exact (hc₁.2 i hinot).trans (hc₂.2 i hinot).symm
  exact Set.Finite.of_finite_image (Set.toFinite _) hf_inj

/-- **Kühnel–Schulz skeleton identity**: for `1 ≤ l` and `1 ≤ n`, Danzer's exponential complex of
the `(l - 1)`-skeleton of the `(n - 1)`-simplex equals the `l`-skeleton of the `n`-cube:
`2^{\Delta_{n-1}^{l-1}} = \mathcal{Q}_n^l`. -/
theorem danzerComplex_skeleton_top {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (((⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)).toPreAbstractSimplicialComplex
      ).danzerComplex = (⊤ : CubicalComplex (Fin n)).skeleton l := by
  ext c
  rw [mem_danzerComplex_iff, CubicalComplex.mem_skeleton_iff, CubicalComplex.mem_top_iff]
  have hsing : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈
      ((⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)
        ).toPreAbstractSimplicialComplex := by
    intro i
    change ({i} : Finset (Fin n)) ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)
    rw [AbstractSimplicialComplex.mem_skeleton]
    exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.singleton_nonempty i),
      by rw [Finset.card_singleton]; omega⟩
  constructor
  · rintro ⟨⟨σ, hσ, hfin, hsub⟩, -⟩
    change σ ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1) at hσ
    rw [AbstractSimplicialComplex.mem_skeleton] at hσ
    have hcard : c.dim ≤ l := by
      rw [← hfin.card_freeFinset]
      exact (Finset.card_le_card hsub).trans (by omega)
    exact ⟨hfin, hcard⟩
  · rintro ⟨hfin, hcard⟩
    refine ⟨?_, fun i hi ↦ (hi (hsing i)).elim⟩
    rcases (hfin.freeFinset).eq_empty_or_nonempty with hemp | hne
    · let i0 : Fin n := ⟨0, hn⟩
      refine ⟨{i0}, hsing i0, hfin, ?_⟩
      rw [hemp]
      exact Finset.empty_subset _
    · refine ⟨hfin.freeFinset, ?_, hfin, Finset.Subset.rfl⟩
      change hfin.freeFinset ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)
      rw [AbstractSimplicialComplex.mem_skeleton]
      refine ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne, ?_⟩
      rw [hfin.card_freeFinset]
      omega

/-- Danzer's exponential complex of the canonical `(k - 1)`-sphere `simplexBoundary Finset.univ`
on `Fin (k + 1)` (`1 ≤ k`) equals the `k`-skeleton `(⊤ : CubicalComplex (Fin (k + 1))).skeleton k`
(the boundary of the `(k + 1)`-cube). -/
theorem danzerComplex_simplexBoundary {k : ℕ} (hk : 1 ≤ k) :
    (simplexBoundary (Finset.univ : Finset (Fin (k + 1)))).danzerComplex =
      (⊤ : CubicalComplex (Fin (k + 1))).skeleton k := by
  ext c
  rw [mem_danzerComplex_iff, CubicalComplex.mem_skeleton_iff, CubicalComplex.mem_top_iff]
  have hsing : ∀ i : Fin (k + 1),
      ({i} : Finset (Fin (k + 1))) ∈ simplexBoundary (Finset.univ : Finset (Fin (k + 1))) := by
    intro i
    rw [mem_simplexBoundary]
    refine ⟨Finset.singleton_nonempty i, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    omega
  constructor
  · rintro ⟨⟨σ, hσ, hfin, hsub⟩, -⟩
    rw [mem_simplexBoundary] at hσ
    have hlt : σ.card < k + 1 := by
      simpa using Finset.card_lt_card hσ.2
    have hcard : c.dim ≤ k := by
      rw [← hfin.card_freeFinset]
      exact Nat.le_of_lt_succ ((Finset.card_le_card hsub).trans_lt hlt)
    exact ⟨hfin, hcard⟩
  · rintro ⟨hfin, hcard⟩
    refine ⟨?_, fun i hi ↦ (hi (hsing i)).elim⟩
    rcases (hfin.freeFinset).eq_empty_or_nonempty with hemp | hne
    · refine ⟨{0}, hsing 0, hfin, ?_⟩
      rw [hemp]
      exact Finset.empty_subset _
    · refine ⟨hfin.freeFinset, mem_simplexBoundary.mpr ⟨hne, ?_⟩, hfin, Finset.Subset.rfl⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
      have hc := congrArg Finset.card h
      rw [hfin.card_freeFinset, Finset.card_univ, Fintype.card_fin] at hc
      omega

/-- Exact vertex link of Danzer's exponential complex: for every vertex
`x ∈ K.danzerComplex.vertexSet`, `(K.danzerComplex).vertexLink x = K`. -/
theorem vertexLink_danzerComplex {K : PreAbstractSimplicialComplex ι} {x : ι → Bool}
    (hx : x ∈ K.danzerComplex.vertexSet) :
    K.danzerComplex.vertexLink x = K := by
  classical
  rw [CubicalComplex.mem_vertexSet_iff, mem_danzerComplex_iff] at hx
  obtain ⟨⟨σ₀, hσ₀, -, -⟩, hpin⟩ := hx
  refine SetLike.ext fun σ ↦ ?_
  rw [CubicalComplex.mem_vertexLink_iff]
  constructor
  · rintro ⟨hσne, hc⟩
    have hpos : 1 ≤ (Subcube.ofVertexFinset x σ).dim := by
      rw [Subcube.dim_ofVertexFinset]
      exact Finset.card_pos.mpr hσne
    obtain ⟨⟨hfin, hcK⟩, -⟩ := (mem_danzerComplex_iff_of_dim_pos hpos).mp hc
    have hfree_eq : hfin.freeFinset = σ := by
      apply Finset.coe_injective
      rw [Subcube.coe_freeFinset, Subcube.freeSet_ofVertexFinset]
    rwa [← hfree_eq]
  · intro hσK
    refine ⟨(K.isRelLowerSet_faces hσK).1, ?_⟩
    refine ⟨⟨σ, hσK, Subcube.isFiniteDim_ofVertexFinset x σ, ?_⟩, fun i hi ↦ ?_⟩
    · intro i hi
      rw [Subcube.mem_freeFinset_iff] at hi
      by_cases his : i ∈ σ
      · exact his
      · simp [Subcube.ofVertexFinset_apply_of_notMem his] at hi
    · have hiσ : i ∉ σ := K.notMem_of_singleton_notMem hi hσK
      rw [Subcube.ofVertexFinset_apply_of_notMem hiσ]
      simpa [Subcube.vertex_apply] using hpin i hi

/-- Exact face link of Danzer's exponential complex at any positive-dimensional cell `c`:
`(K.danzerComplex).faceLink c = K.link (K.danzerComplex.isFiniteDim_of_mem hc).freeFinset`. -/
theorem faceLink_danzerComplex [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {c : Subcube ι}
    (hc : c ∈ K.danzerComplex) (hpos : 1 ≤ c.dim) :
    K.danzerComplex.faceLink c =
      K.link (K.danzerComplex.isFiniteDim_of_mem hc).freeFinset := by
  let hcfin : c.IsFiniteDim := K.danzerComplex.isFiniteDim_of_mem hc
  let fc := hcfin.freeFinset
  have hfc_eq : c.freeSet = (fc : Set ι) := (Subcube.coe_freeFinset hcfin).symm
  refine SetLike.ext fun τ ↦ ?_
  rw [CubicalComplex.mem_faceLink_iff, mem_link_nonempty]
  constructor
  · rintro ⟨hτne, hdisj, hcτ⟩
    have hdisj' : Disjoint τ fc := by
      rw [← Finset.disjoint_coe]
      simpa [hfc_eq] using hdisj
    have hpos_ext : 1 ≤ (c.freeExtend τ).dim := by
      rw [hcfin.dim_freeExtend_of_disjoint hdisj]
      omega
    obtain ⟨⟨hfin_ext, hmem_ext⟩, -⟩ := (mem_danzerComplex_iff_of_dim_pos hpos_ext).mp hcτ
    have hfree_eq : hfin_ext.freeFinset = τ ∪ fc := by
      apply Finset.coe_injective
      rw [Subcube.coe_freeFinset, Subcube.freeSet_freeExtend, Finset.coe_union, hfc_eq]
      exact Set.union_comm _ _
    rw [hfree_eq] at hmem_ext
    exact ⟨hτne, hdisj', hmem_ext⟩
  · rintro ⟨hτne, hdisj, hτfcK⟩
    have hdisj' : Disjoint (τ : Set ι) c.freeSet := by
      rw [hfc_eq, Finset.disjoint_coe]
      exact hdisj
    have hext_fin : (c.freeExtend τ).IsFiniteDim := by
      change (c.freeExtend τ).freeSet.Finite
      rw [Subcube.freeSet_freeExtend]
      exact hcfin.union τ.finite_toSet
    refine ⟨hτne, hdisj', ⟨⟨τ ∪ fc, hτfcK, hext_fin, ?_⟩, fun i hi ↦ ?_⟩⟩
    · intro i hi'
      have hii : i ∈ (c.freeExtend τ).freeSet :=
        Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff hext_fin).mp hi')
      rw [Subcube.freeSet_freeExtend, hfc_eq] at hii
      simp only [Set.mem_union, Finset.mem_coe] at hii
      exact Finset.mem_union.mpr hii.symm
    · have hi_not_union : i ∉ τ ∪ fc := K.notMem_of_singleton_notMem hi hτfcK
      have hiτ : i ∉ τ := fun h ↦ hi_not_union (Finset.mem_union_left fc h)
      rw [Subcube.freeExtend_apply_of_notMem hiτ]
      exact hc.2 i hi

/-- Purity correspondence for Danzer's exponential complex: for `1 ≤ k` and `K ≠ ⊥`,
`K.danzerComplex` is pure of cubical dimension `k` iff `K` is pure of simplicial dimension
`k - 1`. -/
theorem isPure_danzerComplex_iff {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hk : 1 ≤ k) (hKne : K ≠ ⊥) :
    K.danzerComplex.IsPure k ↔ K.IsPure (k - 1) := by
  classical
  have hbot : K.danzerComplex ≠ ⊥ := by
    rw [ne_eq, danzerComplex_eq_bot_iff]
    exact hKne
  have hex_x : ∃ x : ι → Bool, x ∈ K.danzerComplex.vertexSet := by
    rw [ne_eq, CubicalComplex.ext_iff] at hbot
    simp only [CubicalComplex.mem_bot_iff, iff_false, not_forall, not_not] at hbot
    obtain ⟨c, hc⟩ := hbot
    exact ⟨c.lowerVertex, CubicalComplex.mem_vertexSet_iff.mpr
      (K.danzerComplex.vertex_mem_of_mem_verts hc c.lowerVertex_mem_verts)⟩
  constructor
  · intro hpure
    obtain ⟨x, hx⟩ := hex_x
    have hv := hpure.isPure_vertexLink hk x
    rwa [vertexLink_danzerComplex hx] at hv
  · intro hpure c hc
    obtain ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩ := hc
    obtain ⟨τ, hτK, hστ, hτcard⟩ := (isPure_iff.mp hpure) σ hσK
    let x : ι → Bool := fun i ↦ match c i with
      | some b => b
      | none => false
    have hx_verts : x ∈ c.verts := fun i b hci ↦ by dsimp [x]; rw [hci]
    have hceq : c = Subcube.ofVertexFinset x hfin.freeFinset :=
      (Subcube.ofVertexFinset_mem_verts_freeFinset hx_verts hfin).symm
    let e : Subcube ι := Subcube.ofVertexFinset x τ
    have he_dim : e.dim = k := by
      rw [Subcube.dim_ofVertexFinset, hτcard]
      omega
    have he_mem : e ∈ K.danzerComplex := by
      refine ⟨⟨τ, hτK, Subcube.isFiniteDim_ofVertexFinset x τ, ?_⟩, fun i hi ↦ ?_⟩
      · intro i hi'
        rw [Subcube.mem_freeFinset_iff] at hi'
        by_contra hit
        simp [e, Subcube.ofVertexFinset_apply_of_notMem hit] at hi'
      · have hit : i ∉ τ := K.notMem_of_singleton_notMem hi hτK
        rw [Subcube.ofVertexFinset_apply_of_notMem hit]
        have hci : c i = some false := hpin i hi
        dsimp [x]
        rw [hci]
    refine ⟨e, he_mem, ?_, he_dim⟩
    rw [hceq, Subcube.ofVertexFinset_le_ofVertexFinset_iff]
    exact hsub.trans hστ

end DanzerExponential

end PreAbstractSimplicialComplex

namespace CubicalComplex

section CombinatorialManifold

variable {ι : Type*} [DecidableEq ι]

/-- A cubical complex `C : CubicalComplex ι` is a **combinatorial cubical `k`-manifold** without
boundary (`1 ≤ k`) if `C` is finite, nonempty, pure of dimension `k`, and every vertex link
`C.vertexLink x` (`x ∈ C.vertexSet`) is a combinatorial simplicial `(k - 1)`-sphere. -/
def IsCombinatorialManifold (C : CubicalComplex ι) (k : ℕ) : Prop :=
  1 ≤ k ∧ C.cells.Finite ∧ C ≠ ⊥ ∧ C.IsPure k ∧
    ∀ x ∈ C.vertexSet, (C.vertexLink x).IsCombinatorialSphere (k - 1)

/-- Definitional unfolding of `CubicalComplex.IsCombinatorialManifold`. -/
lemma isCombinatorialManifold_def (C : CubicalComplex ι) (k : ℕ) :
    C.IsCombinatorialManifold k =
      (1 ≤ k ∧ C.cells.Finite ∧ C ≠ ⊥ ∧ C.IsPure k ∧
        ∀ x ∈ C.vertexSet, (C.vertexLink x).IsCombinatorialSphere (k - 1)) := rfl

/-- Characterization of `CubicalComplex.IsCombinatorialManifold`. -/
theorem isCombinatorialManifold_iff {C : CubicalComplex ι} {k : ℕ} :
    C.IsCombinatorialManifold k ↔
      1 ≤ k ∧ C.cells.Finite ∧ C ≠ ⊥ ∧ C.IsPure k ∧
        ∀ x ∈ C.vertexSet, (C.vertexLink x).IsCombinatorialSphere (k - 1) := Iff.rfl

end CombinatorialManifold

end CubicalComplex

namespace PreAbstractSimplicialComplex

section KuhnelSchulz

variable {ι κ : Type*}

/-- **Kühnel–Schulz Manifold–Sphere Equivalence**: for `1 ≤ k`, Danzer's exponential complex
`K.danzerComplex` (`2^K`) is a combinatorial cubical `k`-manifold without boundary if and only if
`K` is a combinatorial `(k - 1)`-sphere. -/
theorem isCombinatorialManifold_danzerComplex_iff [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k) :
    K.danzerComplex.IsCombinatorialManifold k ↔ K.IsCombinatorialSphere (k - 1) := by
  constructor
  · rintro ⟨-, -, hne, -, hlinks⟩
    rw [ne_eq, CubicalComplex.ext_iff] at hne
    simp only [CubicalComplex.mem_bot_iff, iff_false, not_forall, not_not] at hne
    obtain ⟨c, hc⟩ := hne
    have hx : c.lowerVertex ∈ K.danzerComplex.vertexSet :=
      CubicalComplex.mem_vertexSet_iff.mpr
        (K.danzerComplex.vertex_mem_of_mem_verts hc c.lowerVertex_mem_verts)
    have hs := hlinks c.lowerVertex hx
    rwa [vertexLink_danzerComplex hx] at hs
  · intro hK
    have hKne : K ≠ ⊥ := hK.ne_bot
    refine ⟨hk, finite_cells_danzerComplex hK.finite_faces, ?_, ?_, ?_⟩
    · rw [ne_eq, danzerComplex_eq_bot_iff]
      exact hKne
    · exact (isPure_danzerComplex_iff hk hKne).mpr (IsCombinatorialSphere.isPure hK)
    · intro x hx
      rw [vertexLink_danzerComplex hx]
      exact hK

/-- **Kühnel–Schulz Eulerian Cubical Manifold Theorem**: if `K` is a combinatorial
`(k - 1)`-sphere (`1 ≤ k`), then Danzer's exponential complex `K.danzerComplex` (`2^K`) is an
Eulerian cubical `k`-manifold: every cell `c ∈ 2^K` satisfies
`∑_{e ∈ 2^K, c ≤ e} (-1)^{\dim(e)} = (-1)^k`. -/
theorem IsCombinatorialSphere.isEulerianCubicalManifold_danzerComplex [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hK : K.IsCombinatorialSphere (k - 1)) :
    K.danzerComplex.IsEulerianCubicalManifold k := by
  classical
  have hfin : K.danzerComplex.cells.Finite := finite_cells_danzerComplex hK.finite_faces
  have hKne : K ≠ ⊥ := hK.ne_bot
  have hKpure : K.IsPure (k - 1) := IsCombinatorialSphere.isPure hK
  have hpure : K.danzerComplex.IsPure k := (isPure_danzerComplex_iff hk hKne).mpr hKpure
  have hdim_le : ∀ c ∈ K.danzerComplex, c.dim ≤ k := by
    intro c hc
    obtain ⟨f, hfK, hcf, hfdim⟩ := hpure hc
    have hffin : f.IsFiniteDim := K.danzerComplex.isFiniteDim_of_mem hfK
    exact (hffin.dim_mono hcf).trans_eq hfdim
  refine ⟨hfin, danzerComplex_eq_bot_iff.not.mpr hKne, hdim_le, fun c hc ↦ ?_⟩
  have hcoface := CubicalComplex.finsum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink
    hfin hc
  have hlink_chi : 1 - (K.danzerComplex.faceLink c).eulerChar = (-1 : ℤ) ^ (k - c.dim) := by
    by_cases h0 : c.dim = 0
    · have hcfin : c.IsFiniteDim := K.danzerComplex.isFiniteDim_of_mem hc
      obtain ⟨x, rfl⟩ := hcfin.dim_eq_zero_iff.mp h0
      have hx : x ∈ K.danzerComplex.vertexSet := CubicalComplex.mem_vertexSet_iff.mpr hc
      rw [CubicalComplex.faceLink_vertex_eq_vertexLink, vertexLink_danzerComplex hx,
        h0, Nat.sub_zero,
        PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hK]
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    · have hpos : 1 ≤ c.dim := Nat.pos_of_ne_zero h0
      let fc := (K.danzerComplex.isFiniteDim_of_mem hc).freeFinset
      have hfcK : fc ∈ K := ((mem_danzerComplex_iff_of_dim_pos hpos).mp hc).1.2
      have hfc_card : fc.card = c.dim := (K.danzerComplex.isFiniteDim_of_mem hc).card_freeFinset
      have hle : c.dim ≤ k := hdim_le c hc
      rw [faceLink_danzerComplex hc hpos]
      rcases eq_or_lt_of_le hle with hdim_eq | hdim_lt
      · have hbot_lk : link K fc = ⊥ :=
          (hKpure.link_eq_bot_iff hfcK).mpr (by omega)
        rw [hbot_lk, eulerChar_bot, hdim_eq, Nat.sub_self, pow_zero, sub_zero]
      · have hs : IsCombinatorialSphere (link K fc) (k - 1 - fc.card) :=
          hK.link_isCombinatorialSphere hfcK (by omega)
        rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hs]
        conv_rhs => rw [show k - c.dim = (k - 1 - fc.card) + 1 by omega]
        rw [pow_succ]
        ring
  have hsub : ∀ e : {e : Subcube ι // e ∈ K.danzerComplex ∧ c ≤ e},
      (-1 : ℤ) ^ e.1.dim = (-1 : ℤ) ^ c.dim * (-1 : ℤ) ^ (e.1.dim - c.dim) := by
    intro e
    have hefin : e.1.IsFiniteDim := K.danzerComplex.isFiniteDim_of_mem e.2.1
    have hce := hefin.dim_mono e.2.2
    conv_lhs => rw [show e.1.dim = c.dim + (e.1.dim - c.dim) by omega]
    exact pow_add (-1 : ℤ) c.dim (e.1.dim - c.dim)
  rw [CubicalComplex.cofaceEulerSum_def, finsum_congr hsub, ← mul_finsum, hcoface, hlink_chi]
  have hle : c.dim ≤ k := hdim_le c hc
  rw [← pow_add, show c.dim + (k - c.dim) = k by omega]

private lemma danzerComplex_iso_of_iso {A : PreAbstractSimplicialComplex κ}
    {B : PreAbstractSimplicialComplex ι} (e : A.Iso B) :
    Nonempty (A.danzerComplex.Iso B.danzerComplex) := by
  classical
  let φ : {i : κ // ({i} : Finset κ) ∈ A} ≃ {j : ι // ({j} : Finset ι) ∈ B} := e.vertexEquiv
  let mapSub : Subcube κ → Subcube ι := fun c ↦
    ⟨fun j ↦ if hj : ({j} : Finset ι) ∈ B then c (φ.symm ⟨j, hj⟩).1 else some false⟩
  let invSub : Subcube ι → Subcube κ := fun d ↦
    ⟨fun i ↦ if hi : ({i} : Finset κ) ∈ A then d (φ ⟨i, hi⟩).1 else some false⟩
  have hmap_apply_pos : ∀ (c : Subcube κ) {j : ι} (hj : ({j} : Finset ι) ∈ B),
      mapSub c j = c (φ.symm ⟨j, hj⟩).1 := fun c {j} hj ↦ by
    change (if hj' : ({j} : Finset ι) ∈ B then c (φ.symm ⟨j, hj'⟩).1 else some false) = _
    split_ifs; rfl
  have hmap_apply_neg : ∀ (c : Subcube κ) {j : ι} (hj : ({j} : Finset ι) ∉ B),
      mapSub c j = some false := fun c {j} hj ↦ by
    change (if hj' : ({j} : Finset ι) ∈ B then c (φ.symm ⟨j, hj'⟩).1 else some false) = _
    split_ifs; rfl
  have hinv_apply_pos : ∀ (d : Subcube ι) {i : κ} (hi : ({i} : Finset κ) ∈ A),
      invSub d i = d (φ ⟨i, hi⟩).1 := fun d {i} hi ↦ by
    change (if hi' : ({i} : Finset κ) ∈ A then d (φ ⟨i, hi'⟩).1 else some false) = _
    split_ifs; rfl
  have hinv_apply_neg : ∀ (d : Subcube ι) {i : κ} (hi : ({i} : Finset κ) ∉ A),
      invSub d i = some false := fun d {i} hi ↦ by
    change (if hi' : ({i} : Finset κ) ∈ A then d (φ ⟨i, hi'⟩).1 else some false) = _
    split_ifs; rfl
  have hmap_mem : ∀ c : A.danzerComplex.Cell, mapSub c.1 ∈ B.danzerComplex := by
    intro c
    obtain ⟨⟨σ, hσA, hcfin, hsub⟩, -⟩ := c.2
    let hσface : TauCeti.SetLike.Face A := ⟨σ, hσA⟩
    have hfin_map : (mapSub c.1).IsFiniteDim := by
      refine ((e hσface).1.finite_toSet).subset fun j hj ↦ ?_
      change j ∈ (mapSub c.1).freeSet at hj
      rw [Subcube.mem_freeSet_iff] at hj
      by_cases hjB : ({j} : Finset ι) ∈ B
      · rw [hmap_apply_pos c.1 hjB] at hj
        let i := φ.symm ⟨j, hjB⟩
        have hiσ : i.1 ∈ hσface.1 := hsub ((Subcube.mem_freeFinset_iff hcfin).mpr hj)
        exact (e.mem_image_vertexEquiv_iff hσface hjB).mpr
          ⟨i, hiσ, congrArg Subtype.val (φ.apply_symm_apply ⟨j, hjB⟩)⟩
      · rw [hmap_apply_neg c.1 hjB] at hj; exact (Option.some_ne_none _ hj).elim
    refine ⟨⟨(e hσface).1, (e hσface).2, hfin_map, fun j hj ↦ ?_⟩,
      fun j hj ↦ hmap_apply_neg c.1 hj⟩
    rw [Subcube.mem_freeFinset_iff] at hj
    by_cases hjB : ({j} : Finset ι) ∈ B
    · rw [hmap_apply_pos c.1 hjB] at hj
      let i := φ.symm ⟨j, hjB⟩
      have hiσ : i.1 ∈ hσface.1 := hsub ((Subcube.mem_freeFinset_iff hcfin).mpr hj)
      exact (e.mem_image_vertexEquiv_iff hσface hjB).mpr
        ⟨i, hiσ, congrArg Subtype.val (φ.apply_symm_apply ⟨j, hjB⟩)⟩
    · rw [hmap_apply_neg c.1 hjB] at hj; exact (Option.some_ne_none _ hj).elim
  have hinv_mem : ∀ d : B.danzerComplex.Cell, invSub d.1 ∈ A.danzerComplex := by
    intro d
    obtain ⟨⟨τ, hτB, hdfin, hsub⟩, -⟩ := d.2
    let hτface : TauCeti.SetLike.Face B := ⟨τ, hτB⟩
    have hfin_inv : (invSub d.1).IsFiniteDim := by
      refine ((e.symm hτface).1.finite_toSet).subset fun i hi ↦ ?_
      change i ∈ (invSub d.1).freeSet at hi
      rw [Subcube.mem_freeSet_iff] at hi
      by_cases hiA : ({i} : Finset κ) ∈ A
      · rw [hinv_apply_pos d.1 hiA] at hi
        let j := φ ⟨i, hiA⟩
        have hjτ : j.1 ∈ (e (e.symm hτface)).1 := by
          rw [e.apply_symm_apply]
          exact hsub ((Subcube.mem_freeFinset_iff hdfin).mpr hi)
        obtain ⟨i', hi'mem, hi'eq⟩ := (e.mem_image_vertexEquiv_iff (e.symm hτface) j.2).mp hjτ
        have hi_val : i'.1 = i := congrArg Subtype.val (φ.injective (Subtype.ext hi'eq))
        rw [← hi_val]
        exact hi'mem
      · rw [hinv_apply_neg d.1 hiA] at hi; exact (Option.some_ne_none _ hi).elim
    refine ⟨⟨(e.symm hτface).1, (e.symm hτface).2, hfin_inv, fun i hi ↦ ?_⟩,
      fun i hi ↦ hinv_apply_neg d.1 hi⟩
    rw [Subcube.mem_freeFinset_iff] at hi
    by_cases hiA : ({i} : Finset κ) ∈ A
    · rw [hinv_apply_pos d.1 hiA] at hi
      let j := φ ⟨i, hiA⟩
      have hjτ : j.1 ∈ (e (e.symm hτface)).1 := by
        rw [e.apply_symm_apply]
        exact hsub ((Subcube.mem_freeFinset_iff hdfin).mpr hi)
      obtain ⟨i', hi'mem, hi'eq⟩ := (e.mem_image_vertexEquiv_iff (e.symm hτface) j.2).mp hjτ
      have hi_val : i'.1 = i := congrArg Subtype.val (φ.injective (Subtype.ext hi'eq))
      rw [← hi_val]
      exact hi'mem
    · rw [hinv_apply_neg d.1 hiA] at hi; exact (Option.some_ne_none _ hi).elim
  refine ⟨{
    toFun := fun c ↦ ⟨mapSub c.1, hmap_mem c⟩
    invFun := fun d ↦ ⟨invSub d.1, hinv_mem d⟩
    left_inv := fun c ↦ Subtype.ext <| Subcube.ext fun i ↦ by
      by_cases hiA : ({i} : Finset κ) ∈ A
      · rw [hinv_apply_pos _ hiA, hmap_apply_pos _ (φ ⟨i, hiA⟩).2, φ.symm_apply_apply]
      · rw [hinv_apply_neg _ hiA, c.2.2 i hiA]
    right_inv := fun d ↦ Subtype.ext <| Subcube.ext fun j ↦ by
      by_cases hjB : ({j} : Finset ι) ∈ B
      · rw [hmap_apply_pos _ hjB, hinv_apply_pos _ (φ.symm ⟨j, hjB⟩).2, φ.apply_symm_apply]
      · rw [hmap_apply_neg _ hjB, d.2.2 j hjB]
    map_rel_iff' := by
      intro c₁ c₂
      change (∀ j b, mapSub c₂.1 j = some b → mapSub c₁.1 j = some b) ↔
        (∀ i b, c₂.1 i = some b → c₁.1 i = some b)
      constructor
      · intro h i b h2
        by_cases hiA : ({i} : Finset κ) ∈ A
        · have h' := h (φ ⟨i, hiA⟩).1 b
          rw [hmap_apply_pos _ (φ ⟨i, hiA⟩).2, hmap_apply_pos _ (φ ⟨i, hiA⟩).2,
            φ.symm_apply_apply] at h'
          exact h' h2
        · exact (c₁.2.2 i hiA).trans (c₂.2.2 i hiA).symm ▸ h2
      · intro h j b h2
        by_cases hjB : ({j} : Finset ι) ∈ B
        · rw [hmap_apply_pos _ hjB] at h2 ⊢
          exact h (φ.symm ⟨j, hjB⟩).1 b h2
        · rw [hmap_apply_neg _ hjB] at h2 ⊢
          exact h2
  }⟩

private lemma danzerComplex_hasDim {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.HasDim d) : K.danzerComplex.HasDim (d + 1) := by
  classical
  obtain ⟨hKne, hle, σ, hσK, hσcard⟩ := hK
  have hc_ne : K.danzerComplex ≠ ⊥ := danzerComplex_eq_bot_iff.not.mpr hKne
  have hdim_le : ∀ c ∈ K.danzerComplex, c.dim ≤ d + 1 := by
    intro c hc
    obtain ⟨⟨τ, hτK, hfin, hsub⟩, -⟩ := hc
    rw [← hfin.card_freeFinset]
    exact (Finset.card_le_card hsub).trans (hle τ hτK)
  let x : ι → Bool := fun _ ↦ false
  let c : Subcube ι := Subcube.ofVertexFinset x σ
  have hc_mem : c ∈ K.danzerComplex := by
    refine ⟨⟨σ, hσK, Subcube.isFiniteDim_ofVertexFinset x σ, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [Subcube.mem_freeFinset_iff] at hi
      by_contra his
      simp [c, Subcube.ofVertexFinset_apply_of_notMem his] at hi
    · rw [Subcube.ofVertexFinset_apply_of_notMem (K.notMem_of_singleton_notMem hi hσK)]
  refine ⟨hc_ne, hdim_le, c, hc_mem, ?_⟩
  rw [Subcube.dim_ofVertexFinset, hσcard]

/-- **Danzer Factorization Transport**: if `K` has finitely many faces and a simplicial complex `L`
factors `K` at dimension `d`, then Danzer's exponential complex `L.danzerComplex` (`2^L`) factors
`K.danzerComplex` (`2^K`) at dimension `d + 1`. -/
theorem Factors.danzerComplex {L : PreAbstractSimplicialComplex κ}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKfin : K.faces.Finite)
    (hfac : L.Factors K d) :
    L.danzerComplex.Factors K.danzerComplex (d + 1) := by
  classical
  obtain ⟨hLdim, hKdim, pieces, hpieces, hcov, huniq⟩ := hfac
  refine ⟨danzerComplex_hasDim hLdim, danzerComplex_hasDim hKdim, ?_⟩
  let Vset : Set ι := {i : ι | ({i} : Finset ι) ∈ K}
  have hVfin : Vset.Finite := by
    refine (hKfin.biUnion fun σ _ ↦ σ.finite_toSet).subset fun i hi ↦ ?_
    exact Set.mem_biUnion hi (Finset.mem_singleton_self i)
  let V : Finset ι := hVfin.toFinset
  have hmemV : ∀ {i : ι}, i ∈ V ↔ ({i} : Finset ι) ∈ K := fun {i} ↦ hVfin.mem_toFinset
  let shiftVal : (V → Bool) → ι → Bool := fun y i ↦
    if hiV : i ∈ V then y ⟨i, hiV⟩ else false
  have hshiftVal_pos : ∀ (y : V → Bool) {i : ι} (hiV : i ∈ V), shiftVal y i = y ⟨i, hiV⟩ :=
    fun y {i} hiV ↦ by
      change (if hiV' : i ∈ V then y ⟨i, hiV'⟩ else false) = _
      split_ifs; rfl
  have hshiftVal_neg : ∀ (y : V → Bool) {i : ι} (hiV : i ∉ V), shiftVal y i = false :=
    fun y {i} hiV ↦ by
      change (if hiV' : i ∈ V then y ⟨i, hiV'⟩ else false) = _
      split_ifs; rfl
  let shiftDanzer : PreAbstractSimplicialComplex ι → (V → Bool) → CubicalComplex ι :=
    fun M y ↦
      { cells := {c : Subcube ι |
          (∃ σ ∈ M, ∃ hfin : c.IsFiniteDim, hfin.freeFinset ⊆ σ) ∧
          (∀ i : ι, ({i} : Finset ι) ∉ M → c i = some (shiftVal y i))}
        isFiniteDim_mem' := fun _ hc ↦ hc.1.choose_spec.2.choose
        down_closed' := fun c d' hc hdc ↦ by
          obtain ⟨⟨σ, hσM, hfin, hsub⟩, hpin⟩ := hc
          refine ⟨⟨σ, hσM, hfin.mono hdc, fun i hi ↦ ?_⟩, fun i hi ↦ hdc i _ (hpin i hi)⟩
          rw [Subcube.mem_freeFinset_iff] at hi
          exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr (Subcube.freeSet_mono hdc hi)) }
  let pieceProd : Finset (PreAbstractSimplicialComplex ι × (V → Bool)) :=
    pieces ×ˢ (Finset.univ : Finset (V → Bool))
  let canonShift : PreAbstractSimplicialComplex ι × (V → Bool) →
      PreAbstractSimplicialComplex ι × (V → Bool) := fun p ↦
    (p.1, fun i : V ↦ if ({i.1} : Finset ι) ∈ p.1 then false else p.2 i)
  let mkShift : PreAbstractSimplicialComplex ι × (V → Bool) → CubicalComplex ι :=
    fun p ↦ shiftDanzer p.1 p.2
  let cubPieces : Finset (CubicalComplex ι) :=
    (pieceProd.image canonShift).image mkShift
  have hshift_le : ∀ {M : PreAbstractSimplicialComplex ι} (hMK : M ≤ K) (y : V → Bool),
      shiftDanzer M y ≤ K.danzerComplex := by
    intro M hMK y c ⟨⟨σ, hσM, hfin, hsub⟩, hpin⟩
    refine ⟨⟨σ, hMK hσM, hfin, hsub⟩, fun i hiK ↦ ?_⟩
    have hiM : ({i} : Finset ι) ∉ M := fun h ↦ hiK (hMK h)
    have hiV : i ∉ V := fun h ↦ hiK (hmemV.mp h)
    have hp := hpin i hiM
    rwa [hshiftVal_neg y hiV] at hp
  have hshift_iso : ∀ {M : PreAbstractSimplicialComplex ι} (y : V → Bool),
      Nonempty (M.danzerComplex.Iso (shiftDanzer M y)) := by
    intro M y
    let fwd : Subcube ι → Subcube ι := fun c ↦
      ⟨fun i ↦ if ({i} : Finset ι) ∈ M then c i else some (shiftVal y i)⟩
    let bwd : Subcube ι → Subcube ι := fun c ↦
      ⟨fun i ↦ if ({i} : Finset ι) ∈ M then c i else some false⟩
    have hfwd_pos : ∀ (c : Subcube ι) {i : ι} (hi : ({i} : Finset ι) ∈ M), fwd c i = c i :=
      fun c {i} hi ↦ by change (if ({i} : Finset ι) ∈ M then c i else _) = _; split_ifs; rfl
    have hfwd_neg : ∀ (c : Subcube ι) {i : ι} (hi : ({i} : Finset ι) ∉ M),
        fwd c i = some (shiftVal y i) :=
      fun c {i} hi ↦ by change (if ({i} : Finset ι) ∈ M then c i else _) = _; split_ifs; rfl
    have hbwd_pos : ∀ (c : Subcube ι) {i : ι} (hi : ({i} : Finset ι) ∈ M), bwd c i = c i :=
      fun c {i} hi ↦ by change (if ({i} : Finset ι) ∈ M then c i else _) = _; split_ifs; rfl
    have hbwd_neg : ∀ (c : Subcube ι) {i : ι} (hi : ({i} : Finset ι) ∉ M),
        bwd c i = some false :=
      fun c {i} hi ↦ by change (if ({i} : Finset ι) ∈ M then c i else _) = _; split_ifs; rfl
    have hfwd_mem : ∀ c : M.danzerComplex.Cell, fwd c.1 ∈ shiftDanzer M y := by
      intro c
      obtain ⟨⟨σ, hσM, hfin, hsub⟩, -⟩ := c.2
      have hfin' : (fwd c.1).IsFiniteDim := by
        refine (σ.finite_toSet).subset fun i hi ↦ ?_
        change i ∈ (fwd c.1).freeSet at hi
        rw [Subcube.mem_freeSet_iff] at hi
        by_cases hiM : ({i} : Finset ι) ∈ M
        · rw [hfwd_pos c.1 hiM] at hi
          exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr hi)
        · rw [hfwd_neg c.1 hiM] at hi
          exact (Option.some_ne_none _ hi).elim
      refine ⟨⟨σ, hσM, hfin', fun i hi ↦ ?_⟩, fun i hiM ↦ hfwd_neg c.1 hiM⟩
      rw [Subcube.mem_freeFinset_iff] at hi
      by_cases hiM : ({i} : Finset ι) ∈ M
      · rw [hfwd_pos c.1 hiM] at hi
        exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr hi)
      · rw [hfwd_neg c.1 hiM] at hi
        exact (Option.some_ne_none _ hi).elim
    have hbwd_mem : ∀ d : (shiftDanzer M y).Cell, bwd d.1 ∈ M.danzerComplex := by
      intro d
      obtain ⟨⟨σ, hσM, hfin, hsub⟩, -⟩ := d.2
      have hfin' : (bwd d.1).IsFiniteDim := by
        refine (σ.finite_toSet).subset fun i hi ↦ ?_
        change i ∈ (bwd d.1).freeSet at hi
        rw [Subcube.mem_freeSet_iff] at hi
        by_cases hiM : ({i} : Finset ι) ∈ M
        · rw [hbwd_pos d.1 hiM] at hi
          exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr hi)
        · rw [hbwd_neg d.1 hiM] at hi
          exact (Option.some_ne_none _ hi).elim
      refine ⟨⟨σ, hσM, hfin', fun i hi ↦ ?_⟩, fun i hiM ↦ hbwd_neg d.1 hiM⟩
      rw [Subcube.mem_freeFinset_iff] at hi
      by_cases hiM : ({i} : Finset ι) ∈ M
      · rw [hbwd_pos d.1 hiM] at hi
        exact hsub ((Subcube.mem_freeFinset_iff hfin).mpr hi)
      · rw [hbwd_neg d.1 hiM] at hi
        exact (Option.some_ne_none _ hi).elim
    refine ⟨{
      toFun := fun c ↦ ⟨fwd c.1, hfwd_mem c⟩
      invFun := fun d ↦ ⟨bwd d.1, hbwd_mem d⟩
      left_inv := fun c ↦ Subtype.ext <| Subcube.ext fun i ↦ by
        by_cases hiM : ({i} : Finset ι) ∈ M
        · rw [hbwd_pos _ hiM, hfwd_pos _ hiM]
        · rw [hbwd_neg _ hiM, c.2.2 i hiM]
      right_inv := fun d ↦ Subtype.ext <| Subcube.ext fun i ↦ by
        by_cases hiM : ({i} : Finset ι) ∈ M
        · rw [hfwd_pos _ hiM, hbwd_pos _ hiM]
        · rw [hfwd_neg _ hiM, d.2.2 i hiM]
      map_rel_iff' := by
        intro c₁ c₂
        change (∀ i b, fwd c₂.1 i = some b → fwd c₁.1 i = some b) ↔
          (∀ i b, c₂.1 i = some b → c₁.1 i = some b)
        constructor
        · intro h i b hb
          by_cases hiM : ({i} : Finset ι) ∈ M
          · have h' := h i b
            rw [hfwd_pos _ hiM, hfwd_pos _ hiM] at h'
            exact h' hb
          · exact (c₁.2.2 i hiM).trans (c₂.2.2 i hiM).symm ▸ hb
        · intro h i b hb
          by_cases hiM : ({i} : Finset ι) ∈ M
          · rw [hfwd_pos _ hiM] at hb ⊢; exact h i b hb
          · rw [hfwd_neg _ hiM] at hb ⊢; exact hb
    }⟩
  refine ⟨cubPieces, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨⟨M, y⟩, hMy, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨⟨M', y'⟩, hM'y', heq⟩ := Finset.mem_image.mp hMy
    have hMp : M' ∈ pieces := (Finset.mem_product.mp hM'y').1
    have hMM' : M = M' := (congrArg Prod.fst heq).symm
    subst hMM'
    obtain ⟨hMK, ⟨isoLM⟩⟩ := hpieces M hMp
    obtain ⟨isoMD⟩ := hshift_iso y (M := M)
    exact ⟨hshift_le hMK y, ⟨(danzerComplex_iso_of_iso isoLM).some.trans isoMD⟩⟩
  · intro c hc
    obtain ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩ := hc
    obtain ⟨M, hMp, hσM⟩ := hcov σ hσK
    let y : V → Bool := fun i ↦ match c i.1 with
      | some b => b
      | none => false
    let y' : V → Bool := fun i ↦ if ({i.1} : Finset ι) ∈ M then false else y i
    have hmem_cub : shiftDanzer M y' ∈ cubPieces :=
      Finset.mem_image_of_mem mkShift (Finset.mem_image.mpr
        ⟨(M, y), Finset.mem_product.mpr ⟨hMp, Finset.mem_univ y⟩, rfl⟩)
    refine ⟨shiftDanzer M y', hmem_cub, ⟨σ, hσM, hfin, hsub⟩, fun i hiM ↦ ?_⟩
    by_cases hiV : i ∈ V
    · rw [hshiftVal_pos y' hiV]
      have hy'eq : y' ⟨i, hiV⟩ = y ⟨i, hiV⟩ := by
        change (if ({i} : Finset ι) ∈ M then false else y ⟨i, hiV⟩) = _
        split_ifs; rfl
      rw [hy'eq]
      dsimp only [y]
      have hnot_free : i ∉ hfin.freeFinset :=
        fun hmem ↦ hiM (M.singleton_mem_of_mem hσM (hsub hmem))
      rw [Subcube.mem_freeFinset_iff] at hnot_free
      cases hci : c i with
      | none => exact (hnot_free hci).elim
      | some b => rfl
    · rw [hshiftVal_neg y' hiV]
      exact hpin i (fun hK ↦ hiV (hmemV.mpr hK))
  · intro c hc hcdim
    obtain ⟨⟨σ, hσK, hfin, hsub⟩, hpin⟩ := hc
    have hσ_card : σ.card = d + 1 := by
      have hle : σ.card ≤ d + 1 := hKdim.2.1 σ hσK
      have hge : d + 1 ≤ σ.card := by
        rw [← hcdim, ← hfin.card_freeFinset]
        exact Finset.card_le_card hsub
      omega
    have hfree_eq : hfin.freeFinset = σ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hfin.card_freeFinset, hcdim, hσ_card])
    obtain ⟨M₀, ⟨hM₀p, hσM₀⟩, hM₀u⟩ := huniq σ hσK hσ_card
    let z₀ : V → Bool := fun i : V ↦ match c i.1 with
      | some b => b
      | none => false
    let y₀ : V → Bool := fun i : V ↦ if ({i.1} : Finset ι) ∈ M₀ then false else z₀ i
    have hc_in : c ∈ shiftDanzer M₀ y₀ := by
      refine ⟨⟨σ, hσM₀, hfin, hsub⟩, fun i hiM₀ ↦ ?_⟩
      by_cases hiV : i ∈ V
      · rw [hshiftVal_pos y₀ hiV]
        have hy₀eq : y₀ ⟨i, hiV⟩ = z₀ ⟨i, hiV⟩ := by
          change (if ({i} : Finset ι) ∈ M₀ then false else z₀ ⟨i, hiV⟩) = _
          split_ifs; rfl
        rw [hy₀eq]
        dsimp only [z₀]
        have hnot_free : i ∉ hfin.freeFinset :=
          fun hm ↦ hiM₀ (M₀.singleton_mem_of_mem hσM₀ (hsub hm))
        rw [Subcube.mem_freeFinset_iff] at hnot_free
        cases hci : c i with
        | none => exact (hnot_free hci).elim
        | some b => rfl
      · rw [hshiftVal_neg y₀ hiV]
        exact hpin i (fun hK ↦ hiV (hmemV.mpr hK))
    have hmem_cub : shiftDanzer M₀ y₀ ∈ cubPieces :=
      Finset.mem_image_of_mem mkShift (Finset.mem_image.mpr
        ⟨(M₀, z₀), Finset.mem_product.mpr ⟨hM₀p, Finset.mem_univ z₀⟩, rfl⟩)
    refine ⟨shiftDanzer M₀ y₀, ⟨hmem_cub, hc_in⟩, ?_⟩
    rintro C ⟨hCim, hcC⟩
    obtain ⟨⟨M, y⟩, hMy, rfl⟩ := Finset.mem_image.mp hCim
    obtain ⟨⟨M', z⟩, hM'z, heq⟩ := Finset.mem_image.mp hMy
    have hMp : M' ∈ pieces := (Finset.mem_product.mp hM'z).1
    have hMM' : M = M' := (congrArg Prod.fst heq).symm
    subst hMM'
    have hy_eq : y = fun i : V ↦ if ({i.1} : Finset ι) ∈ M then false else z i :=
      (congrArg Prod.snd heq).symm
    dsimp only [mkShift] at hcC ⊢
    obtain ⟨⟨τ, hτM, hfin', hsub'⟩, hpin'⟩ := hcC
    have hfree_eq' : hfin'.freeFinset = σ := by
      apply Finset.coe_injective
      rw [Subcube.coe_freeFinset, ← Subcube.coe_freeFinset hfin, hfree_eq]
    have hτ_free : σ ⊆ τ := hfree_eq' ▸ hsub'
    have hσM : σ ∈ M := (M.isRelLowerSet_faces hτM).2 hτ_free (Finset.card_pos.mp (by omega))
    have hMeq : M = M₀ := hM₀u M ⟨hMp, hσM⟩
    subst hMeq
    congr 1
    ext i
    by_cases hiM : ({i.1} : Finset ι) ∈ M
    · have hy1 : y i = false := by
        rw [hy_eq]
        change (if ({i.1} : Finset ι) ∈ M then false else z i) = false
        split_ifs; rfl
      have hy0 : y₀ i = false := by
        change (if ({i.1} : Finset ι) ∈ M then false else z₀ i) = false
        split_ifs; rfl
      rw [hy1, hy0]
    · have hy1 : y i = z i := by
        rw [hy_eq]
        change (if ({i.1} : Finset ι) ∈ M then false else z i) = z i
        split_ifs; rfl
      have hy0 : y₀ i = z₀ i := by
        change (if ({i.1} : Finset ι) ∈ M then false else z₀ i) = z₀ i
        split_ifs; rfl
      rw [hy1, hy0]
      have hpin_c : c i.1 = some (y i) := by
        have hp := hpin' i.1 hiM
        rwa [hshiftVal_pos y i.2] at hp
      rw [hy1] at hpin_c
      dsimp only [z₀]
      rw [hpin_c]

end KuhnelSchulz

end PreAbstractSimplicialComplex

/-! ### 2. Design Constructions and the Canonical Cube-Sphere Factorization Conjecture -/

namespace CubicalComplex

section ConjectureAndSmallDimensions

/-- **Steiner-design cube-skeleton factorization**: every nonempty Steiner system $S(l, l+1, n)$
(`1 ≤ l`) gives a cubical factorization
`((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors`
`((⊤ : CubicalComplex (Fin n)).skeleton l) l`. -/
theorem factors_cubeSkeleton_of_isTDesign {l n : ℕ} (hl : 1 ≤ l)
    (hD : ∃ D : Finset (Finset (Fin n)), D.Nonempty ∧ D.IsTDesign l n (l + 1) 1) :
    ((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
      ((⊤ : CubicalComplex (Fin n)).skeleton l) l := by
  classical
  obtain ⟨D, ⟨B₀, hB₀D⟩, hD⟩ := hD
  have hB₀_card : B₀.card = l + 1 := hD.card_block hB₀D
  have hl1_le : l + 1 ≤ n := by
    have := hB₀_card ▸ Finset.card_le_univ B₀
    simpa using this
  have hn_pos : 1 ≤ n := by omega
  let K : PreAbstractSimplicialComplex (Fin n) :=
    ((⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)).toPreAbstractSimplicialComplex
  let L : PreAbstractSimplicialComplex (Fin (l + 1)) :=
    ((⊤ : AbstractSimplicialComplex (Fin (l + 1))).skeleton (l - 1)).toPreAbstractSimplicialComplex
  have hK_eq : K.danzerComplex = (⊤ : CubicalComplex (Fin n)).skeleton l :=
    PreAbstractSimplicialComplex.danzerComplex_skeleton_top hn_pos hl
  have hL_eq : L.danzerComplex = (⊤ : CubicalComplex (Fin (l + 1))).skeleton l :=
    PreAbstractSimplicialComplex.danzerComplex_skeleton_top (by omega) hl
  rw [← hK_eq, ← hL_eq]
  have hLdim : L.HasDim (l - 1) := by
    let σ₀ : Finset (Fin (l + 1)) := Finset.univ.erase 0
    have hσ₀_card : σ₀.card = l := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
    have hσ₀_ne : σ₀.Nonempty := Finset.card_pos.mp (by omega)
    have hσ₀L : σ₀ ∈ L := by
      change σ₀ ∈ (⊤ : AbstractSimplicialComplex (Fin (l + 1))).skeleton (l - 1)
      rw [AbstractSimplicialComplex.mem_skeleton]
      exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hσ₀_ne, by omega⟩
    refine ⟨fun hbot ↦ ?_, fun σ hσ ↦ ?_, σ₀, hσ₀L, by omega⟩
    · rw [hbot] at hσ₀L; exact hσ₀L
    · change σ ∈ (⊤ : AbstractSimplicialComplex (Fin (l + 1))).skeleton (l - 1) at hσ
      rw [AbstractSimplicialComplex.mem_skeleton] at hσ
      omega
  have hKdim : K.HasDim (l - 1) := by
    let σ₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < l
    have hσ₀_card : σ₀.card = l := by
      let f : {x // x ∈ Finset.range l} → Fin n := fun i ↦
        ⟨i.1, (Finset.mem_range.mp i.2).trans_le (by omega)⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
      have hbij : σ₀ = (Finset.range l).attach.map ⟨f, hf_inj⟩ := by
        ext i
        simp only [σ₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hσ₀_ne : σ₀.Nonempty := Finset.card_pos.mp (by omega)
    have hσ₀K : σ₀ ∈ K := by
      change σ₀ ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)
      rw [AbstractSimplicialComplex.mem_skeleton]
      exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hσ₀_ne, by omega⟩
    refine ⟨fun hbot ↦ ?_, fun σ hσ ↦ ?_, σ₀, hσ₀K, by omega⟩
    · rw [hbot] at hσ₀K; exact hσ₀K
    · change σ ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1) at hσ
      rw [AbstractSimplicialComplex.mem_skeleton] at hσ
      omega
  have hKfin : K.faces.Finite := Set.toFinite _
  have huniq_block : ∀ τ : Finset (Fin n), τ.card = l → ∃! B ∈ D, τ ⊆ B := by
    intro τ hτ
    have hflt := hD.card_filter_subset_eq hτ
    obtain ⟨B₁, hB₁eq⟩ := Finset.card_eq_one.mp hflt
    have hmem₁ : B₁ ∈ D.filter (τ ⊆ ·) := by rw [hB₁eq]; exact Finset.mem_singleton_self B₁
    obtain ⟨hB₁D, hτB₁⟩ := Finset.mem_filter.mp hmem₁
    refine ⟨B₁, ⟨hB₁D, hτB₁⟩, fun B ⟨hBD, hτB⟩ ↦ ?_⟩
    have hBm : B ∈ D.filter (τ ⊆ ·) := Finset.mem_filter.mpr ⟨hBD, hτB⟩
    rw [hB₁eq, Finset.mem_singleton] at hBm
    exact hBm
  have hfac_simp : L.Factors K (l - 1) := by
    refine ⟨hLdim, hKdim, D.image PreAbstractSimplicialComplex.simplexBoundary, ?_, ?_, ?_⟩
    · intro M hMp
      obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hMp
      have hB_card : B.card = l + 1 := hD.card_block hBD
      refine ⟨fun σ hσ ↦ ?_, ?_⟩
      · have hσ' : σ ∈ PreAbstractSimplicialComplex.simplexBoundary B := hσ
        rw [PreAbstractSimplicialComplex.mem_simplexBoundary] at hσ'
        change σ ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1)
        rw [AbstractSimplicialComplex.mem_skeleton]
        have hlt := Finset.card_lt_card hσ'.2
        exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hσ'.1, by omega⟩
      · have hcard_eq : Fintype.card B = l + 1 := by simp [hB_card]
        let eB : Fin (l + 1) ≃ B := (Fintype.equivFinOfCardEq hcard_eq).symm
        let mapFace : Finset (Fin (l + 1)) → Finset (Fin n) := fun σ ↦
          σ.image (fun i ↦ (eB i).1)
        have hL_sb : L = PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
          refine SetLike.ext fun σ ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
          change σ ∈ (⊤ : AbstractSimplicialComplex (Fin (l + 1))).skeleton (l - 1) ↔ _
          rw [AbstractSimplicialComplex.mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]
          constructor
          · rintro ⟨hne, hcard⟩
            refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
            have hc := congrArg Finset.card h
            rw [Finset.card_univ, Fintype.card_fin] at hc
            omega
          · rintro ⟨hne, hss⟩
            have hlt := Finset.card_lt_card hss
            rw [Finset.card_univ, Fintype.card_fin] at hlt
            exact ⟨hne, by omega⟩
        rw [hL_sb]
        refine ⟨{
          toFun := fun σ ↦ ⟨mapFace σ.1, by
            rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
            have hσ := (PreAbstractSimplicialComplex.mem_simplexBoundary).mp σ.2
            refine ⟨hσ.1.image _, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h ↦ ?_⟩⟩
            · intro j hj
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
              exact (eB i).2
            · have hc := congrArg Finset.card h
              rw [Finset.card_image_of_injective _ (fun a b hab ↦ eB.injective (Subtype.ext hab)),
                hB_card] at hc
              have hlt := Finset.card_lt_card hσ.2
              rw [Finset.card_univ, Fintype.card_fin] at hlt
              omega⟩
          invFun := fun τ ↦
            ⟨Finset.univ.filter fun i : Fin (l + 1) ↦ (eB i).1 ∈ τ.1, by
              rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
              have hτ := (PreAbstractSimplicialComplex.mem_simplexBoundary).mp τ.2
              obtain ⟨b, hbτ⟩ := hτ.1
              have hbB : b ∈ B := hτ.2.subset hbτ
              let i₀ : Fin (l + 1) := eB.symm ⟨b, hbB⟩
              have hi₀ : (eB i₀).1 = b := congrArg Subtype.val (eB.apply_symm_apply ⟨b, hbB⟩)
              refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀ ▸ hbτ⟩⟩,
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
              have hsub : B ⊆ τ.1 := by
                intro x hxB
                let ix := eB.symm ⟨x, hxB⟩
                have hix_mem : ix ∈ Finset.univ.filter fun i : Fin (l + 1) ↦ (eB i).1 ∈ τ.1 := by
                  rw [h]; exact Finset.mem_univ ix
                have hix_eq : (eB ix).1 = x :=
                  congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
                exact hix_eq ▸ (Finset.mem_filter.mp hix_mem).2
              exact hτ.2.not_subset hsub⟩
          left_inv := fun σ ↦ Subtype.ext <| by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapFace, Finset.mem_image]
            constructor
            · rintro ⟨a, ha, heq⟩
              exact (eB.injective (Subtype.ext heq)) ▸ ha
            · intro hi
              exact ⟨i, hi, rfl⟩
          right_inv := fun τ ↦ Subtype.ext <| by
            ext x
            simp only [mapFace, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hxτ
              have hτ := (PreAbstractSimplicialComplex.mem_simplexBoundary).mp τ.2
              have hxB : x ∈ B := hτ.2.subset hxτ
              refine ⟨eB.symm ⟨x, hxB⟩, ?_, ?_⟩
              · rw [congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)]; exact hxτ
              · exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
          map_rel_iff' := by
            intro σ₁ σ₂
            change mapFace σ₁.1 ⊆ mapFace σ₂.1 ↔ σ₁.1 ⊆ σ₂.1
            exact Finset.image_subset_image_iff (fun a b hab ↦ eB.injective (Subtype.ext hab))
        }⟩
    · intro σ hσ
      change σ ∈ (⊤ : AbstractSimplicialComplex (Fin n)).skeleton (l - 1) at hσ
      rw [AbstractSimplicialComplex.mem_skeleton,
        TauCeti.AbstractSimplicialComplex.mem_top_iff] at hσ
      have hσ_le : σ.card ≤ l := by omega
      obtain ⟨τ, hστ, hτcard⟩ : ∃ τ : Finset (Fin n), σ ⊆ τ ∧ τ.card = l := by
        have hcomp : l - σ.card ≤ (σᶜ : Finset (Fin n)).card := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        obtain ⟨ρ, hρsub, hρcard⟩ := Finset.exists_subset_card_eq hcomp
        refine ⟨σ ∪ ρ, Finset.subset_union_left, ?_⟩
        have hdisj : Disjoint σ ρ := Finset.disjoint_left.mpr fun a ha hρ ↦
          (Finset.mem_compl.mp (hρsub hρ)) ha
        rw [Finset.card_union_of_disjoint hdisj, hρcard]
        omega
      obtain ⟨B, ⟨hBD, hτB⟩, -⟩ := huniq_block τ hτcard
      refine ⟨PreAbstractSimplicialComplex.simplexBoundary B, Finset.mem_image_of_mem _ hBD, ?_⟩
      rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
      refine ⟨hσ.1, Finset.ssubset_iff_subset_ne.mpr ⟨hστ.trans hτB, fun h ↦ ?_⟩⟩
      have hc := congrArg Finset.card h
      rw [hD.card_block hBD] at hc
      omega
    · intro σ _ hσcard
      have hσ_l : σ.card = l := by omega
      obtain ⟨B₁, ⟨hB₁D, hσB₁⟩, hB₁u⟩ := huniq_block σ hσ_l
      have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨PreAbstractSimplicialComplex.simplexBoundary B₁,
        ⟨Finset.mem_image_of_mem _ hB₁D, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
          ⟨hσ_ne, Finset.ssubset_iff_subset_ne.mpr ⟨hσB₁, fun h ↦ ?_⟩⟩⟩, ?_⟩
      · have hc := congrArg Finset.card h; rw [hD.card_block hB₁D] at hc; omega
      · rintro M ⟨hMim, hσM⟩
        obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hMim
        rw [PreAbstractSimplicialComplex.mem_simplexBoundary] at hσM
        rw [hB₁u B ⟨hBD, hσM.2.subset⟩]
  have hres := hfac_simp.danzerComplex hKfin
  rwa [show (l - 1 + 1) = l by omega] at hres

/-- **Canonical Cube–Sphere Factorization Conjecture** (Hammack–Kainen 2021):
for every `1 ≤ l` and `n : ℕ`, if `(⊤ : CubicalComplex (Fin (l + 1))).skeleton l` factors
`(⊤ : CubicalComplex (Fin n)).skeleton l`, then `n` does not lie in the Steiner exceptional set
`PaperLib.BlockDesign.steinerExceptionalSet (l + 1) l`. -/
def CubeCanonicalSphereFactorizationConjecture : Prop :=
  ∀ l n : ℕ, 1 ≤ l →
    ((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
      ((⊤ : CubicalComplex (Fin n)).skeleton l) l →
      n ∉ PaperLib.BlockDesign.steinerExceptionalSet (l + 1) l

/-- Definitional unfolding of `CubicalComplex.CubeCanonicalSphereFactorizationConjecture`. -/
lemma cubeCanonicalSphereFactorizationConjecture_def :
    CubeCanonicalSphereFactorizationConjecture =
      (∀ l n : ℕ, 1 ≤ l →
        ((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
          ((⊤ : CubicalComplex (Fin n)).skeleton l) l →
          n ∉ PaperLib.BlockDesign.steinerExceptionalSet (l + 1) l) := rfl

/-- Characterization of `CubicalComplex.CubeCanonicalSphereFactorizationConjecture` in terms of
non-exceptional Steiner admissible orders. -/
theorem cubeCanonicalSphereFactorizationConjecture_iff :
    CubeCanonicalSphereFactorizationConjecture ↔
      ∀ l n : ℕ, 1 ≤ l →
        ((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
          ((⊤ : CubicalComplex (Fin n)).skeleton l) l →
          n ∈ {v : ℕ | PaperLib.BlockDesign.IsTDesignAdmissible l v (l + 1) 1} \
            PaperLib.BlockDesign.steinerExceptionalSet (l + 1) l := by
  refine ⟨fun h l n hl hfac ↦ ?_, fun h l n hl hfac ↦ (h l n hl hfac).2⟩
  exact ⟨Factors.isTDesignAdmissible_of_cubeSkeleton hl hfac, h l n hl hfac⟩

/-- Equivalence with existence of Steiner systems $S(l, l + 1, n)$: the conjecture holds iff for
all `1 ≤ l` and `n`, `Factors` holds iff a nonempty `S(l, l + 1, n)` design exists. -/
theorem cubeCanonicalSphereFactorizationConjecture_iff_exists_isTDesign :
    CubeCanonicalSphereFactorizationConjecture ↔
      ∀ l n : ℕ, 1 ≤ l →
        (((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
          ((⊤ : CubicalComplex (Fin n)).skeleton l) l ↔
          ∃ D : Finset (Finset (Fin n)), D.Nonempty ∧ D.IsTDesign l n (l + 1) 1) := by
  rw [cubeCanonicalSphereFactorizationConjecture_iff]
  constructor
  · intro h l n hl
    refine ⟨fun hfac ↦ ?_, fun ⟨D, hne, hD⟩ ↦ factors_cubeSkeleton_of_isTDesign hl ⟨D, hne, hD⟩⟩
    exact (PaperLib.BlockDesign.exists_nonempty_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet
      (Nat.le_succ l)).mpr (h l n hl hfac)
  · intro h l n hl hfac
    exact (PaperLib.BlockDesign.exists_nonempty_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet
      (Nat.le_succ l)).mp ((h l n hl).mp hfac)

/-- Unconditional `l = 1` case (Hammack–Kainen 2021): the `4`-cycle `Q_2^1` factors `Q_n^1`
iff `2 ≤ n` and `Even n`. -/
theorem factors_cubeSkeleton_one_iff {n : ℕ} :
    ((⊤ : CubicalComplex (Fin 2)).skeleton 1).Factors
      ((⊤ : CubicalComplex (Fin n)).skeleton 1) 1 ↔ 2 ≤ n ∧ Even n := by
  constructor
  · intro hfac
    have hadm := Factors.isTDesignAdmissible_of_cubeSkeleton le_rfl hfac
    obtain ⟨_, h2n, _, hdvd⟩ := hadm
    have hd : (1 + 1 - 0).choose (1 - 0) ∣ 1 * (n - 0).choose (1 - 0) := hdvd 0 (by omega)
    simp only [Nat.sub_zero, Nat.choose_one_right, one_mul] at hd
    exact ⟨h2n, even_iff_two_dvd.mpr hd⟩
  · rintro ⟨h2n, heven⟩
    obtain ⟨B, hB⟩ := PaperLib.BlockDesign.exists_isTDesign_one_fin_of_dvd (k := 2) (v := n)
      (by decide) (even_iff_two_dvd.mp heven)
    exact factors_cubeSkeleton_of_isTDesign le_rfl ⟨B, hB.nonempty (by omega), hB⟩

/-- Unconditional `l = 2` case (Hammack–Kainen 2020): the `2`-skeleton `Q_3^2` of the `3`-cube
factors `Q_n^2` iff `3 ≤ n` and `n % 6 = 1 ∨ n % 6 = 3` (Kirkman Steiner triple systems). -/
theorem factors_cubeSkeleton_two_iff {n : ℕ} :
    ((⊤ : CubicalComplex (Fin 3)).skeleton 2).Factors
      ((⊤ : CubicalComplex (Fin n)).skeleton 2) 2 ↔
      3 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 3) := by
  constructor
  · intro hfac
    have hadm := Factors.isTDesignAdmissible_of_cubeSkeleton (by decide) hfac
    exact (PaperLib.BlockDesign.isTDesignAdmissible_two_three_one_iff).mp hadm
  · intro hcond
    obtain ⟨blocks, hne, hsts⟩ := SteinerTriple.exists_nonempty_isSteinerTriple_fin_iff.mpr hcond
    have hdes : blocks.IsTDesign 2 n 3 1 := by
      refine Finset.isTDesign_iff.mpr ⟨Fintype.card_fin n, Nat.one_pos,
        fun B hB ↦ hsts.card_eq_three B hB, fun T hT ↦ ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
      obtain ⟨B₀, ⟨hB₀, hxB₀, hyB₀⟩, hB₀u⟩ := hsts.existsUnique_block hxy
      rw [Finset.card_eq_one]
      refine ⟨B₀, ?_⟩
      ext B
      rw [Finset.mem_filter, Finset.mem_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨hB, hxB, hyB⟩ ↦ hB₀u B ⟨hB, hxB, hyB⟩,
        fun h ↦ h ▸ ⟨hB₀, hxB₀, hyB₀⟩⟩
    exact factors_cubeSkeleton_of_isTDesign (by decide) ⟨blocks, hne, hdes⟩

end ConjectureAndSmallDimensions

end CubicalComplex
