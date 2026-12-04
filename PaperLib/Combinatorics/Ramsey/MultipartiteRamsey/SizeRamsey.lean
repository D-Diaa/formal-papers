module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.Ramsey.StarClique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Multipartite Size Ramsey Numbers and Star-Forcing Criteria

This module develops two-color multipartite size Ramsey numbers `m_j(H₀, H₁)` on complete
equipartite host graphs `completeEquipartiteGraph j s` (`K_j(s)`) together with degree-sum,
subgraph-decomposition, and handshaking-parity criteria for star graphs.

## Main definitions

- `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂`: the least part size `s : ℕ` such that
  `completeEquipartiteGraph j s` is two-color edge-Ramsey for `(H₀, H₁)`.
- `PaperLib.SimpleGraph.completeEquipartiteGraphEmbeddingOfLe`: the canonical embedding
  `completeEquipartiteGraph j s ↪g completeEquipartiteGraph j s'` for `s ≤ s'`.

## Main results

- `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_def`,
  `PaperLib.SimpleGraph.completeEquipartiteGraphEmbeddingOfLe_apply`,
  `PaperLib.SimpleGraph.IsEdgeRamsey₂.completeEquipartiteGraph_mono`
- `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂`,
  `PaperLib.SimpleGraph.lt_multipartiteSizeRamseyNumber₂_of_not_isEdgeRamsey₂`,
  `PaperLib.SimpleGraph.le_multipartiteSizeRamseyNumber₂_of_not_isEdgeRamsey₂`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_multipartiteSizeRamseyNumber₂`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_le_iff`,
  `PaperLib.SimpleGraph.le_multipartiteSizeRamseyNumber₂_iff`,
  `PaperLib.SimpleGraph.le_multipartiteSizeRamseyNumber₂_of_forall_isEdgeRamsey₂`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_comm`,
  `PaperLib.SimpleGraph.Iso.multipartiteSizeRamseyNumber₂_eq`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_mono`
- `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_one_of_edgeRamseyNumber₂_le`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_le_one_of_edgeRamseyNumber₂_le`
- `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_degree_bound`,
  `PaperLib.SimpleGraph.not_isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_subgraph`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_odd_handshaking`,
  `PaperLib.SimpleGraph.exists_isEdgeRamsey₂_completeEquipartiteGraph_starGraph`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_starGraph_le`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_starGraph_two_left`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_starGraph_two_right`,
  `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂_starGraph_three_two_two`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_three_one_starGraph_three`,
  `PaperLib.SimpleGraph.not_isEdgeRamsey₂_completeEquipartiteGraph_three_one_starGraph_two_four`

## References

- A. P. Burger and J. H. van Vuuren, *Ramsey numbers in complete balanced multipartite graphs.
  Part II: Size numbers*, Discrete Math. 283 (2004), no. 1–3, 45–49,
  DOI: 10.1016/j.disc.2004.02.003.
- P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *The size Ramsey number*, Period.
  Math. Hungar. 9 (1978), no. 1–2, 145–161, DOI: 10.1007/bf02018930.
- J. Beck, *On size Ramsey number of paths, trees, and circuits. I*, J. Graph Theory 7 (1983),
  no. 1, 115–129, DOI: 10.1002/jgt.3190070115.
- V. Rödl and E. Szemerédi, *On Size Ramsey Numbers of Graphs with Bounded Degree*, Combinatorica
  20 (2000), no. 2, 257–262, DOI: 10.1007/s004930070024.
- Y. Li and Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  DOI: 10.1007/978-3-031-12762-5.
- C. Magnant and P. Salehi Nowbandegani, *Topics in Gallai-Ramsey Theory*, Springer, 2020,
  DOI: 10.1007/978-3-030-48897-0.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Multipartite Size Ramsey Numbers and Threshold API -/

section DefsAndThreshold

/-- The two-color multipartite size Ramsey number `m_j(H₀, H₁)`: the least part size `s : ℕ`
such that `completeEquipartiteGraph j s` is two-color edge-Ramsey for `(H₀, H₁)`. -/
noncomputable def multipartiteSizeRamseyNumber₂ {W₀ W₁ : Type*} (j : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {s : ℕ | (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁}

/-- Definitional unfolding of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂`. -/
lemma multipartiteSizeRamseyNumber₂_def {W₀ W₁ : Type*} (j : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ =
      sInf {s : ℕ | (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁} := by rfl

/-- Canonical graph embedding `completeEquipartiteGraph j s ↪g completeEquipartiteGraph j s'`
induced by `Fin.castLEEmb h` on the part-index coordinate whenever `s ≤ s'`. -/
def completeEquipartiteGraphEmbeddingOfLe {j s s' : ℕ} (h : s ≤ s') :
    completeEquipartiteGraph j s ↪g completeEquipartiteGraph j s' where
  toFun := Prod.map id (Fin.castLEEmb h)
  inj' := Function.Injective.prodMap Function.injective_id (Fin.castLEEmb h).injective
  map_rel_iff' := by
    intro v w
    rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.completeEquipartiteGraphEmbeddingOfLe`. -/
@[simp, grind =]
lemma completeEquipartiteGraphEmbeddingOfLe_apply {j s s' : ℕ} (h : s ≤ s')
    (v : Fin j × Fin s) :
    completeEquipartiteGraphEmbeddingOfLe h v = (v.1, Fin.castLE h v.2) := by rfl

/-- Upward monotonicity of `SimpleGraph.IsEdgeRamsey₂` on `completeEquipartiteGraph j s` in the
part size `s`. -/
theorem IsEdgeRamsey₂.completeEquipartiteGraph_mono {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j s s' : ℕ}
    (hs : (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁) (h : s ≤ s') :
    (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁ :=
  (completeEquipartiteGraphEmbeddingOfLe h).isContained.isEdgeRamsey₂ hs

/-- Upper bound `multipartiteSizeRamseyNumber₂ j H₀ H₁ ≤ s` from a witness
`(completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁`. -/
theorem multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂ {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j s : ℕ}
    (hs : (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁) :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ ≤ s :=
  Nat.sInf_le hs

/-- Attainment of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂`: whenever some part size `s`
makes `completeEquipartiteGraph j s` two-color edge-Ramsey for `(H₀, H₁)`, the infimum part size
`multipartiteSizeRamseyNumber₂ j H₀ H₁` also satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_multipartiteSizeRamseyNumber₂
    {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j : ℕ}
    (hex : ∃ s, (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁) :
    (completeEquipartiteGraph j (multipartiteSizeRamseyNumber₂ j H₀ H₁)).IsEdgeRamsey₂ H₀ H₁ :=
  Nat.sInf_mem (s := {s : ℕ | (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁}) hex

/-- Upper threshold characterization of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂`: given
existence of an edge-Ramsey part size, `multipartiteSizeRamseyNumber₂ j H₀ H₁ ≤ s` if and only if
`(completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁`. -/
theorem multipartiteSizeRamseyNumber₂_le_iff {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j s : ℕ}
    (hex : ∃ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁) :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ ≤ s ↔
      (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁ :=
  ⟨fun hle ↦
      IsEdgeRamsey₂.completeEquipartiteGraph_mono
        (isEdgeRamsey₂_completeEquipartiteGraph_multipartiteSizeRamseyNumber₂ hex) hle,
   multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂⟩

/-- Strict lower bound `s < multipartiteSizeRamseyNumber₂ j H₀ H₁` when
`completeEquipartiteGraph j s` fails `IsEdgeRamsey₂ H₀ H₁` and some valid part size exists. -/
theorem lt_multipartiteSizeRamseyNumber₂_of_not_isEdgeRamsey₂ {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j : ℕ}
    (hex : ∃ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁) {s : ℕ}
    (hs : ¬ (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁) :
    s < multipartiteSizeRamseyNumber₂ j H₀ H₁ :=
  lt_of_not_ge fun hle ↦ hs ((multipartiteSizeRamseyNumber₂_le_iff hex).mp hle)

/-- Lower bound `s + 1 ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁` when
`completeEquipartiteGraph j s` fails `IsEdgeRamsey₂ H₀ H₁` and some valid part size exists. -/
theorem le_multipartiteSizeRamseyNumber₂_of_not_isEdgeRamsey₂ {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j : ℕ}
    (hex : ∃ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁) {s : ℕ}
    (hs : ¬ (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁) :
    s + 1 ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁ :=
  lt_multipartiteSizeRamseyNumber₂_of_not_isEdgeRamsey₂ hex hs

/-- Lower threshold characterization of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂`: given
existence of an edge-Ramsey part size, `s ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁` if and only if
every smaller part size `s' < s` fails `(completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁`. -/
theorem le_multipartiteSizeRamseyNumber₂_iff {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j s : ℕ}
    (hex : ∃ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁) :
    s ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁ ↔
      ∀ s' < s, ¬ (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁ :=
  ⟨fun hs _ hlt hR ↦ absurd (multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂ hR)
      (not_le_of_gt (hlt.trans_le hs)),
   fun h ↦ not_lt.mp fun hlt ↦
      h _ hlt (isEdgeRamsey₂_completeEquipartiteGraph_multipartiteSizeRamseyNumber₂ hex)⟩

/-- Lower bound for `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂` from a uniform lower bound
on all edge-Ramsey part sizes `s'`. -/
theorem le_multipartiteSizeRamseyNumber₂_of_forall_isEdgeRamsey₂ {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {j s : ℕ}
    (hex : ∃ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁)
    (h : ∀ s', (completeEquipartiteGraph j s').IsEdgeRamsey₂ H₀ H₁ → s ≤ s') :
    s ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁ :=
  le_csInf hex h

/-- Symmetry of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂` under swapping the two target
graphs. -/
theorem multipartiteSizeRamseyNumber₂_comm {W₀ W₁ : Type*} (j : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ = multipartiteSizeRamseyNumber₂ j H₁ H₀ := by
  rw [multipartiteSizeRamseyNumber₂_def, multipartiteSizeRamseyNumber₂_def]
  congr 1
  ext s
  exact ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩

/-- Invariance of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂` under graph isomorphisms of
both target graphs. -/
theorem Iso.multipartiteSizeRamseyNumber₂_eq {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (j : ℕ) (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ = multipartiteSizeRamseyNumber₂ j H₀' H₁' := by
  rw [multipartiteSizeRamseyNumber₂_def, multipartiteSizeRamseyNumber₂_def]
  congr 1
  ext s
  exact isEdgeRamsey₂_iff_of_target_iso e₀ e₁

/-- Monotonicity of `PaperLib.SimpleGraph.multipartiteSizeRamseyNumber₂` in both target graphs under
`⊑`. -/
theorem multipartiteSizeRamseyNumber₂_mono {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    {j : ℕ} (hex : ∃ s, (completeEquipartiteGraph j s).IsEdgeRamsey₂ H₀ H₁)
    (h₀ : H₀' ⊑ H₀) (h₁ : H₁' ⊑ H₁) :
    multipartiteSizeRamseyNumber₂ j H₀' H₁' ≤ multipartiteSizeRamseyNumber₂ j H₀ H₁ :=
  multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂
    ((isEdgeRamsey₂_completeEquipartiteGraph_multipartiteSizeRamseyNumber₂
      hex).mono_target h₀ h₁)

private def completeEquipartiteGraphOneIsoTop (j : ℕ) :
    completeEquipartiteGraph j 1 ≃g (⊤ : SimpleGraph (Fin j)) where
  toFun := Prod.fst
  invFun i := (i, 0)
  left_inv v := Prod.ext rfl (Fin.eq_zero v.2).symm
  right_inv _ := rfl
  map_rel_iff' {_ _} := Iff.rfl

/-- When `edgeRamseyNumber₂ H₀ H₁ ≤ j`, a single vertex per part suffices for
`completeEquipartiteGraph j 1` to be two-color edge-Ramsey for finite target graphs
`(H₀, H₁)`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_one_of_edgeRamseyNumber₂_le
    {W₀ W₁ : Type*} [Finite W₀] [Finite W₁] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    {j : ℕ} (hj : edgeRamseyNumber₂ H₀ H₁ ≤ j) :
    (completeEquipartiteGraph j 1).IsEdgeRamsey₂ H₀ H₁ :=
  (completeEquipartiteGraphOneIsoTop j).isEdgeRamsey₂_iff.mpr
    (edgeRamseyNumber₂_le_iff.mp hj)

/-- When `edgeRamseyNumber₂ H₀ H₁ ≤ j`, the multipartite size Ramsey number
`multipartiteSizeRamseyNumber₂ j H₀ H₁` is at most `1`. -/
theorem multipartiteSizeRamseyNumber₂_le_one_of_edgeRamseyNumber₂_le
    {W₀ W₁ : Type*} [Finite W₀] [Finite W₁] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    {j : ℕ} (hj : edgeRamseyNumber₂ H₀ H₁ ≤ j) :
    multipartiteSizeRamseyNumber₂ j H₀ H₁ ≤ 1 :=
  multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂
    (isEdgeRamsey₂_completeEquipartiteGraph_one_of_edgeRamseyNumber₂_le hj)

end DefsAndThreshold

/-! ### 2. Degree and Star-Ramsey Criteria on Complete Equipartite Graphs -/

section StarCriteria

private lemma starGraph_isContained_iff_exists_le_degree_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) :
    starGraph (⟨0, by omega⟩ : Fin n) ⊑ G ↔ ∃ v : V, n - 1 ≤ G.degree v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact starGraph_isContained_iff_exists_le_degree

private lemma degree_labelGraph_zero_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    [DecidableRel (C.labelGraph 0).Adj] [DecidableRel (C.labelGraph 1).Adj] (v : V) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hdisj : Disjoint ((C.labelGraph 0).neighborFinset v)
      ((C.labelGraph 1).neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hw0 hw1
    exact zero_ne_one (hw0.2.symm.trans hw1.2)
  have hunion : (C.labelGraph 0).neighborFinset v ∪ (C.labelGraph 1).neighborFinset v =
      G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    · intro hadj
      have hfin : C ⟨s(v, w), hadj⟩ = 0 ∨ C ⟨s(v, w), hadj⟩ = 1 := by omega
      exact hfin.imp (fun h ↦ ⟨hadj, h⟩) (fun h ↦ ⟨hadj, h⟩)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma le_mul_ceilDiv_nat {a b : ℕ} (ha : 0 < a) : b ≤ a * (b ⌈/⌉ a) :=
  (ceilDiv_le_iff_le_mul ha).mp le_rfl

private lemma one_le_ceilDiv_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ b ⌈/⌉ a := by
  by_contra! h0
  have hzero : b ⌈/⌉ a = 0 := by omega
  have hmul : b ≤ a * (b ⌈/⌉ a) := le_mul_ceilDiv_nat ha
  rw [hzero, mul_zero] at hmul
  omega

/-- **Pigeonhole degree-sum star-forcing criterion.** If `1 ≤ j`, `1 ≤ s`, `2 ≤ n`, `2 ≤ m`, and
`(n - 2) + (m - 2) < (j - 1) * s`, then every two-coloring of `completeEquipartiteGraph j s`
yields a monochromatic `starGraph 0` on `Fin n` in color `0` or on `Fin m` in color `1`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_degree_bound
    {j s n m : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hbound : (n - 2) + (m - 2) < (j - 1) * s) :
    (completeEquipartiteGraph j s).IsEdgeRamsey₂
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (⟨0, by omega⟩ : Fin m)) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro C
  let v₀ : Fin j × Fin s := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hsum := degree_labelGraph_zero_add_one (completeEquipartiteGraph j s) C v₀
  rw [degree_completeEquipartiteGraph v₀] at hsum
  have hbranch : n - 1 ≤ (C.labelGraph 0).degree v₀ ∨
      m - 1 ≤ (C.labelGraph 1).degree v₀ := by omega
  rcases hbranch with h0 | h1
  · exact Or.inl ((starGraph_isContained_iff_exists_le_degree_of_pos (by omega)).mpr ⟨v₀, h0⟩)
  · exact Or.inr ((starGraph_isContained_iff_exists_le_degree_of_pos (by omega)).mpr ⟨v₀, h1⟩)

/-- **Subgraph degree obstruction for star Ramsey arrows.** If `H ≤ completeEquipartiteGraph j s`
has maximum degree at most `n - 2` and its complement inside `completeEquipartiteGraph j s` has
maximum degree at most `m - 2`, then `completeEquipartiteGraph j s` fails `IsEdgeRamsey₂` for
`(starGraph (⟨0, by omega⟩ : Fin n), starGraph (⟨0, by omega⟩ : Fin m))`. -/
theorem not_isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_subgraph
    {j s n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (H : SimpleGraph (Fin j × Fin s)) [DecidableRel H.Adj]
    (hH : H ≤ completeEquipartiteGraph j s)
    (hdeg₀ : ∀ v, H.degree v ≤ n - 2)
    (hdeg₁ : ∀ v, (j - 1) * s - H.degree v ≤ m - 2) :
    ¬ (completeEquipartiteGraph j s).IsEdgeRamsey₂
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (⟨0, by omega⟩ : Fin m)) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro hR
  let G := completeEquipartiteGraph j s
  let C : G.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ H.edgeSet then 0 else 1
  have hC0 : C.labelGraph 0 = H := by
    ext u v
    rw [EdgeLabeling.labelGraph_adj]
    simp only [C, mem_edgeSet, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hH hadj, hadj⟩⟩
  have hC1 : C.labelGraph 1 = G \ H := by
    ext u v
    rw [EdgeLabeling.labelGraph_adj, sdiff_adj]
    simp only [C, mem_edgeSet, ite_eq_right_iff, zero_ne_one, imp_false]
    exact exists_prop
  rcases hR C with h0 | h1
  · rw [hC0, starGraph_isContained_iff_exists_le_degree_of_pos (by omega)] at h0
    obtain ⟨v, hv⟩ := h0
    have hle := hdeg₀ v
    omega
  · rw [hC1, starGraph_isContained_iff_exists_le_degree_of_pos (by omega)] at h1
    obtain ⟨v, hv⟩ := h1
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
      (G.mem_neighborFinset v w).mpr (hH ((H.mem_neighborFinset v w).mp hw))
    have hdeg_sdiff : (G \ H).degree v = (j - 1) * s - H.degree v := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_sdiff,
        Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, degree_completeEquipartiteGraph v]
    have hle := hdeg₁ v
    omega

/-- **Handshaking-parity star-forcing criterion.** At the exact degree-sum threshold
`(j - 1) * s = n + m - 4` (`1 ≤ j`, `1 ≤ s`, `2 ≤ n`, `2 ≤ m`), if `j`, `s`, and `n` are all odd,
then any star-avoiding two-coloring forces color `0` to be `(n - 2)`-regular on `j * s` vertices,
contradicting the handshaking lemma; hence `completeEquipartiteGraph j s` is two-color edge-Ramsey
for `(starGraph 0, starGraph 0)`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_odd_handshaking
    {j s n m : ℕ} (_hj : 1 ≤ j) (_hs : 1 ≤ s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (heq : (j - 1) * s = n + m - 4) (hoddj : Odd j) (hodds : Odd s) (hoddn : Odd n) :
    (completeEquipartiteGraph j s).IsEdgeRamsey₂
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (⟨0, by omega⟩ : Fin m)) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra hno
  rw [not_or, starGraph_isContained_iff_exists_le_degree_of_pos (by omega),
    starGraph_isContained_iff_exists_le_degree_of_pos (by omega)] at hno
  obtain ⟨hno0, hno1⟩ := hno
  push Not at hno0 hno1
  have hdeg0 : ∀ v : Fin j × Fin s, (C.labelGraph 0).degree v = n - 2 := by
    intro v
    have hsum := degree_labelGraph_zero_add_one (completeEquipartiteGraph j s) C v
    rw [degree_completeEquipartiteGraph v] at hsum
    have hv0 := hno0 v
    have hv1 := hno1 v
    omega
  have hhand := (C.labelGraph 0).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ ↦ hdeg0 v, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hhand
  have heven : Even (j * s * (n - 2)) := ⟨#(C.labelGraph 0).edgeFinset, by omega⟩
  have hodd_sub : Odd (n - 2) := by
    obtain ⟨k, rfl⟩ := hoddn
    exact ⟨k - 1, by omega⟩
  have hodd_prod : Odd (j * s * (n - 2)) := (hoddj.mul hodds).mul hodd_sub
  exact Nat.not_odd_iff_even.mpr heven hodd_prod

/-- Existence of an edge-Ramsey part size for any pair of stars when `2 ≤ j`. -/
theorem exists_isEdgeRamsey₂_completeEquipartiteGraph_starGraph
    {j n m : ℕ} (hj : 2 ≤ j) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ s, (completeEquipartiteGraph j s).IsEdgeRamsey₂
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (⟨0, by omega⟩ : Fin m)) := by
  refine ⟨n + m, isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_degree_bound
    (by omega) (by omega) hn hm ?_⟩
  have hle : n + m ≤ (j - 1) * (n + m) := Nat.le_mul_of_pos_left (n + m) (by omega)
  omega

/-- General pigeonhole upper bound on `multipartiteSizeRamseyNumber₂` for two stars (`2 ≤ j`,
`2 ≤ n`, `2 ≤ m`). -/
theorem multipartiteSizeRamseyNumber₂_starGraph_le
    {j n m : ℕ} (hj : 2 ≤ j) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    multipartiteSizeRamseyNumber₂ j
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (⟨0, by omega⟩ : Fin m)) ≤
      (n + m - 3) ⌈/⌉ (j - 1) := by
  have hj_pos : 0 < j - 1 := by omega
  have hmul := le_mul_ceilDiv_nat (b := n + m - 3) hj_pos
  have hs_pos := one_le_ceilDiv_of_pos hj_pos (by omega : 0 < n + m - 3)
  exact multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂
    (isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_degree_bound
      (by omega) hs_pos hn hm (by omega))

/-- **Exact multipartite size Ramsey number of `K₂` versus a star.** For every `2 ≤ j` and
`2 ≤ m`, `multipartiteSizeRamseyNumber₂ j (starGraph (0 : Fin 2)) (starGraph 0)` equals
`(m - 1) ⌈/⌉ (j - 1)`. -/
theorem multipartiteSizeRamseyNumber₂_starGraph_two_left {j m : ℕ} (hj : 2 ≤ j) (hm : 2 ≤ m) :
    multipartiteSizeRamseyNumber₂ j
      (starGraph (0 : Fin 2)) (starGraph (⟨0, by omega⟩ : Fin m)) =
      (m - 1) ⌈/⌉ (j - 1) := by
  have hj_pos : 0 < j - 1 := by omega
  set s := (m - 1) ⌈/⌉ (j - 1)
  have hmul := le_mul_ceilDiv_nat (b := m - 1) hj_pos
  have hs_pos := one_le_ceilDiv_of_pos hj_pos (by omega : 0 < m - 1)
  have hramsey : (completeEquipartiteGraph j s).IsEdgeRamsey₂
      (starGraph (0 : Fin 2)) (starGraph (⟨0, by omega⟩ : Fin m)) :=
    isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_degree_bound
      (by omega) hs_pos le_rfl hm (by omega)
  apply le_antisymm
  · exact multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂ hramsey
  · refine le_multipartiteSizeRamseyNumber₂_of_forall_isEdgeRamsey₂ ⟨s, hramsey⟩ fun s' hs' ↦ ?_
    refine (ceilDiv_le_iff_le_mul hj_pos).mpr ?_
    by_contra! hlt
    have hnot := not_isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_subgraph
      (j := j) (s := s') (n := 2) (m := m) le_rfl hm ⊥ bot_le
      (fun v ↦ by simp) (fun v ↦ by simp; omega)
    exact hnot hs'

/-- **Exact multipartite size Ramsey number of a star versus `K₂`.** For every `2 ≤ j` and
`2 ≤ n`, `multipartiteSizeRamseyNumber₂ j (starGraph 0) (starGraph (0 : Fin 2))` equals
`(n - 1) ⌈/⌉ (j - 1)`. -/
theorem multipartiteSizeRamseyNumber₂_starGraph_two_right {j n : ℕ} (hj : 2 ≤ j) (hn : 2 ≤ n) :
    multipartiteSizeRamseyNumber₂ j
      (starGraph (⟨0, by omega⟩ : Fin n)) (starGraph (0 : Fin 2)) =
      (n - 1) ⌈/⌉ (j - 1) := by
  rw [multipartiteSizeRamseyNumber₂_comm, multipartiteSizeRamseyNumber₂_starGraph_two_left hj hn]

/-- Concrete witness:
`multipartiteSizeRamseyNumber₂ 3 (starGraph (0 : Fin 2)) (starGraph (0 : Fin 2)) = 1`. -/
theorem multipartiteSizeRamseyNumber₂_starGraph_three_two_two :
    multipartiteSizeRamseyNumber₂ 3 (starGraph (0 : Fin 2)) (starGraph (0 : Fin 2)) = 1 :=
  (multipartiteSizeRamseyNumber₂_starGraph_two_left (j := 3) (m := 2) (by decide)
    (by decide)).trans (by decide)

/-- Positive handshaking witness: `K₃(1)` (`completeEquipartiteGraph 3 1`) is two-color edge-Ramsey
for `(K_{1, 2}, K_{1, 2})` even though `(3 - 1) * 1 = 3 + 3 - 4` hits the degree-sum boundary. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_three_one_starGraph_three :
    (completeEquipartiteGraph 3 1).IsEdgeRamsey₂
      (starGraph (0 : Fin 3)) (starGraph (0 : Fin 3)) :=
  isEdgeRamsey₂_completeEquipartiteGraph_starGraph_of_odd_handshaking
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Sharpness witness for odd-handshaking parity: `K₃(1)` fails `IsEdgeRamsey₂` for
`(K₂, K_{1, 3})` even though `(3 - 1) * 1 = 2 + 4 - 4`, because `2` is even. -/
theorem not_isEdgeRamsey₂_completeEquipartiteGraph_three_one_starGraph_two_four :
    ¬ (completeEquipartiteGraph 3 1).IsEdgeRamsey₂
      (starGraph (0 : Fin 2)) (starGraph (0 : Fin 4)) := by
  have hval : multipartiteSizeRamseyNumber₂ 3
      (starGraph (0 : Fin 2)) (starGraph (0 : Fin 4)) = 2 :=
    (multipartiteSizeRamseyNumber₂_starGraph_two_left (j := 3) (m := 4) (by decide)
      (by decide)).trans (by decide)
  intro h1
  have hle := multipartiteSizeRamseyNumber₂_le_of_isEdgeRamsey₂ h1
  omega

end StarCriteria

end PaperLib.SimpleGraph
