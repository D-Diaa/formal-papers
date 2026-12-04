module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# $(q + 1)$-Regular Oriented Shimura Quotient Graphs and Ribet's $2 \times 2$ Gram Matrix

This module develops the combinatorial structure and vertex-degeneracy operator calculus of finite
$(q + 1)$-regular oriented Shimura and Bruhat–Tits quotient graphs underlying K. A. Ribet's
level-lowering theorem (*Invent. Math.* **100** (1990), 431–476, §3) and F. Diamond and R. Taylor's
level-raising and level-lowering congruences (*Invent. Math.* **115** (1994), 435–462, §2),
following:
* $(q + 1)$-regular oriented Shimura graphs `RegularShimuraGraph` carrying inversion-free edge
  reversal `opp`, outgoing and incoming stars `outEdges` and `inEdges`, unoriented geometric edges
  `unorientedEdge` and `geometricEdges`, incoming valency $q + 1$, $2 \mid |E|$, and
  $|E| = (q + 1)|V|$;
* the $R$-linear vertex Hecke operator `vertexHecke` ($T_q$), its constant eigenvalue $q + 1$ and
  self-adjointness with respect to `vertexPairing`, the two-degeneracy pullback `twoDegeneracy`
  ($\alpha$) and formal adjoint pushforward `dualDegeneracy` ($\alpha^*$), and Ribet's exact
  $2 \times 2$ Gram matrix identity $\alpha^* \circ \alpha = \bigl(\begin{smallmatrix} q + 1 & T_q
  \\ T_q & q + 1 \end{smallmatrix}\bigr)$;
* the oldspace adjugate `ribetGramAdjugate` and discriminant `oldspaceDiscriminant`
  ($\Delta_q = (q + 1)^2 - T_q^2$), the scalar Gram matrix `ribetScalarGramMatrix` of determinant
  $(q + 1 - a)(q + 1 + a)$, and the non-Eisenstein direct-sum decomposition
  $R^E = \mathrm{im}(\alpha) \oplus \ker(\alpha^*)$;
* three explicit infinite families of $(q + 1)$-regular graphs (`thetaShimuraGraph`,
  `completeShimuraGraph` including the non-bipartite tetrahedral graph $K_4$ at $q = 2$, and
  `crownBipartiteGraph`), oriented edge counts at $q = 2, 3$, and the closed form of $T_q$ on
  $K_{q + 2}$.

## Main declarations

- `NumberTheory.GaloisRepresentations.RegularShimuraGraph`: finite $(q + 1)$-regular oriented
  Shimura graph with fixed-point-free edge reversal
- `NumberTheory.GaloisRepresentations.RegularShimuraGraph.vertexHecke`,
  `NumberTheory.GaloisRepresentations.RegularShimuraGraph.twoDegeneracy`,
  `NumberTheory.GaloisRepresentations.RegularShimuraGraph.dualDegeneracy`: vertex Hecke operator
  $T_q$, two-degeneracy pullback $\alpha$, and formal adjoint pushforward $\alpha^*$
- `NumberTheory.GaloisRepresentations.RegularShimuraGraph.dualDegeneracy_twoDegeneracy`,
  `RegularShimuraGraph.isCompl_range_twoDegeneracy_ker_dualDegeneracy`:
  Ribet's $2 \times 2$ Gram matrix formula and non-Eisenstein old/new direct-sum splitting
- `NumberTheory.GaloisRepresentations.RegularShimuraGraph.thetaShimuraGraph`,
  `NumberTheory.GaloisRepresentations.RegularShimuraGraph.completeShimuraGraph`,
  `NumberTheory.GaloisRepresentations.RegularShimuraGraph.tetrahedralShimuraGraph`,
  `NumberTheory.GaloisRepresentations.RegularShimuraGraph.crownBipartiteGraph`: concrete bipartite
  and non-bipartite $(q + 1)$-regular Shimura quotient graphs

- Companion TeX (`\label{subsec:rll-regular-shimura-graph}`): module overview
- Definition (`\label{def:rll-regular-shimura-graph}`): `RegularShimuraGraph`,
  `RegularShimuraGraph.outEdges`, `RegularShimuraGraph.inEdges`, `RegularShimuraGraph.oppEquiv`,
  `RegularShimuraGraph.unorientedEdge`, `RegularShimuraGraph.geometricEdges`,
  `RegularShimuraGraph.IsBipartite`
- Proposition (`\label{prop:rll-orientation-bijection-and-counting}`):
  `RegularShimuraGraph.tgt_opp`, `RegularShimuraGraph.opp_eq_iff`,
  `RegularShimuraGraph.mem_outEdges`, `RegularShimuraGraph.mem_inEdges`,
  `RegularShimuraGraph.opp_mem_outEdges`, `RegularShimuraGraph.opp_mem_inEdges`,
  `RegularShimuraGraph.map_opp_outEdges`, `RegularShimuraGraph.map_opp_inEdges`,
  `RegularShimuraGraph.outEdgesEquivInEdges`, `RegularShimuraGraph.card_outEdges_eq`,
  `RegularShimuraGraph.card_inEdges_eq`, `RegularShimuraGraph.sum_univ_eq_sum_outEdges`,
  `RegularShimuraGraph.sum_univ_eq_sum_inEdges`, `RegularShimuraGraph.sum_opp`,
  `RegularShimuraGraph.sum_inEdges_eq_sum_outEdges_opp`,
  `RegularShimuraGraph.sum_outEdges_eq_sum_inEdges_opp`, `RegularShimuraGraph.card_unorientedEdge`,
  `RegularShimuraGraph.card_edges_eq_two_mul_geometricEdges`,
  `RegularShimuraGraph.even_card_edges`, `RegularShimuraGraph.card_edges_eq`
- Definition (`\label{def:rll-hecke-and-degeneracy-operators}`):
  `RegularShimuraGraph.vertexPairing`, `RegularShimuraGraph.edgePairing`,
  `RegularShimuraGraph.prodVertexPairing`, `RegularShimuraGraph.vertexHecke`,
  `RegularShimuraGraph.twoDegeneracy`, `RegularShimuraGraph.dualDegeneracy`,
  `RegularShimuraGraph.ribetGramOperator`, `RegularShimuraGraph.ribetGramAdjugate`,
  `RegularShimuraGraph.oldspaceDiscriminant`, `RegularShimuraGraph.ribetScalarGramMatrix`
- Proposition (`\label{prop:rll-vertex-hecke-self-adjoint}`):
  `RegularShimuraGraph.vertexPairing_comm`, `RegularShimuraGraph.edgePairing_comm`,
  `RegularShimuraGraph.edgePairing_sub_left`,
  `RegularShimuraGraph.prodVertexPairing_zero_right`,
  `RegularShimuraGraph.prodVertexPairing_zero_fst`,
  `RegularShimuraGraph.prodVertexPairing_single_fst`,
  `RegularShimuraGraph.prodVertexPairing_single_snd`, `RegularShimuraGraph.edgePairing_opp`,
  `RegularShimuraGraph.vertexHecke_apply`, `RegularShimuraGraph.vertexHecke_apply_eq_sum_inEdges`,
  `RegularShimuraGraph.vertexHecke_const`, `RegularShimuraGraph.vertexHecke_selfAdjoint`,
  `RegularShimuraGraph.twoDegeneracy_apply`, `RegularShimuraGraph.dualDegeneracy_fst_apply`,
  `RegularShimuraGraph.dualDegeneracy_snd_apply`,
  `RegularShimuraGraph.twoDegeneracy_dualDegeneracy_adjoint`
- Theorem (`\label{thm:rll-ribet-gram-matrix}`):
  `RegularShimuraGraph.dualDegeneracy_twoDegeneracy`, `RegularShimuraGraph.ribetGramOperator_apply`
- Corollary (`\label{cor:rll-oldspace-discriminant-and-injectivity}`):
  `RegularShimuraGraph.ribetGramAdjugate_dualDegeneracy_twoDegeneracy`,
  `RegularShimuraGraph.ribetGramOperator_comp_ribetGramAdjugate`,
  `RegularShimuraGraph.dualDegeneracy_twoDegeneracy_smul_eigenform`,
  `RegularShimuraGraph.det_ribetScalarGramMatrix`,
  `RegularShimuraGraph.det_ribetScalarGramMatrix_factored`,
  `RegularShimuraGraph.twoDegeneracy_injective_of_oldspaceDiscriminant_injective`,
  `RegularShimuraGraph.range_twoDegeneracy_inf_ker_dualDegeneracy_eq_bot`,
  `RegularShimuraGraph.isCompl_range_twoDegeneracy_ker_dualDegeneracy`
- Definition (`\label{def:rll-concrete-shimura-producers}`):
  `RegularShimuraGraph.thetaShimuraGraph`, `RegularShimuraGraph.CompleteGraphEdge`,
  `RegularShimuraGraph.completeShimuraGraph`, `RegularShimuraGraph.tetrahedralShimuraGraph`,
  `RegularShimuraGraph.crownBipartiteGraph`
- Proposition (`\label{prop:rll-concrete-graph-properties}`):
  `RegularShimuraGraph.thetaShimuraGraph_src`, `RegularShimuraGraph.thetaShimuraGraph_tgt`,
  `RegularShimuraGraph.thetaShimuraGraph_opp`, `RegularShimuraGraph.sum_outEdges_thetaShimuraGraph`,
  `RegularShimuraGraph.completeShimuraGraph_src`, `RegularShimuraGraph.completeShimuraGraph_tgt`,
  `RegularShimuraGraph.completeShimuraGraph_opp`,
  `RegularShimuraGraph.thetaShimuraGraph_isBipartite`,
  `RegularShimuraGraph.crownBipartiteGraph_isBipartite`,
  `RegularShimuraGraph.completeShimuraGraph_succ_not_isBipartite`,
  `RegularShimuraGraph.tetrahedralShimuraGraph_not_isBipartite`,
  `RegularShimuraGraph.card_edges_thetaShimuraGraph_two`,
  `RegularShimuraGraph.card_edges_thetaShimuraGraph_three`,
  `RegularShimuraGraph.card_edges_tetrahedralShimuraGraph`,
  `RegularShimuraGraph.card_edges_completeShimuraGraph_three`,
  `RegularShimuraGraph.vertexHecke_completeShimuraGraph_apply`,
  `RegularShimuraGraph.vertexHecke_completeShimuraGraph_eq_neg_of_sum_zero`
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations

open scoped BigOperators Matrix

/-! ### Section 1: $(q + 1)$-Regular Oriented Shimura Quotient Graphs -/

/-- A finite $(q + 1)$-regular oriented Shimura / Bruhat–Tits quotient graph in the sense of Serre,
equipped with source/target maps `src, tgt : E → V` and an inversion-free orientation-reversing
involution `opp : E → E` such that every vertex has outgoing valency $q + 1$. -/
structure RegularShimuraGraph (V E : Type*) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (q : ℕ) where
  /-- Source vertex $s(e)$ of an oriented edge $e$. -/
  src : E → V
  /-- Target vertex $t(e)$ of an oriented edge $e$. -/
  tgt : E → V
  /-- Orientation-reversing edge involution $e \mapsto \bar{e}$. -/
  opp : E → E
  /-- Orientation reversal is an involution: $\bar{\bar{e}} = e$. -/
  opp_opp : ∀ e : E, opp (opp e) = e
  /-- Orientation reversal has no fixed edges: $\bar{e} \neq e$. -/
  opp_ne_self : ∀ e : E, opp e ≠ e
  /-- Orientation reversal sends the source of $\bar{e}$ to the target of $e$. -/
  src_opp : ∀ e : E, src (opp e) = tgt e
  /-- Every vertex has exact outgoing valency $q + 1$. -/
  card_outEdges : ∀ v : V, (Finset.univ.filter (fun e : E ↦ src e = v)).card = q + 1

namespace RegularShimuraGraph

section GraphCombinatorics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}

attribute [simp] opp_opp src_opp

/-- Orientation reversal sends the target of $\bar{e}$ to the source of $e$. -/
@[simp]
theorem tgt_opp (G : RegularShimuraGraph V E q) (e : E) :
    G.tgt (G.opp e) = G.src e := by
  have h := G.src_opp (G.opp e)
  rw [G.opp_opp] at h
  exact h.symm

/-- Orientation reversal packaged as a self-inverse permutation `E ≃ E`. -/
def oppEquiv (G : RegularShimuraGraph V E q) : E ≃ E where
  toFun := G.opp
  invFun := G.opp
  left_inv := G.opp_opp
  right_inv := G.opp_opp

/-- `G.opp e₁ = e₂` holds if and only if `e₁ = G.opp e₂`. -/
theorem opp_eq_iff (G : RegularShimuraGraph V E q) (e₁ e₂ : E) :
    G.opp e₁ = e₂ ↔ e₁ = G.opp e₂ := by
  constructor
  · intro h
    rw [← h, G.opp_opp]
  · intro h
    rw [h, G.opp_opp]

/-- The outgoing star $E^+(v) = \{e \in E \mid s(e) = v\}$ of oriented edges leaving $v$. -/
def outEdges (G : RegularShimuraGraph V E q) (v : V) : Finset E :=
  Finset.univ.filter (fun e : E ↦ G.src e = v)

/-- The incoming star $E^-(v) = \{e \in E \mid t(e) = v\}$ of oriented edges entering $v$. -/
def inEdges (G : RegularShimuraGraph V E q) (v : V) : Finset E :=
  Finset.univ.filter (fun e : E ↦ G.tgt e = v)

/-- An oriented edge lies in `outEdges G v` iff its source is `v`. -/
theorem mem_outEdges (G : RegularShimuraGraph V E q) (v : V) (e : E) :
    e ∈ G.outEdges v ↔ G.src e = v := by
  simp [outEdges]

/-- An oriented edge lies in `inEdges G v` iff its target is `v`. -/
theorem mem_inEdges (G : RegularShimuraGraph V E q) (v : V) (e : E) :
    e ∈ G.inEdges v ↔ G.tgt e = v := by
  simp [inEdges]

/-- `G.opp e` lies in `outEdges G v` iff `e` lies in `inEdges G v`. -/
theorem opp_mem_outEdges (G : RegularShimuraGraph V E q) (v : V) (e : E) :
    G.opp e ∈ G.outEdges v ↔ e ∈ G.inEdges v := by
  rw [mem_outEdges, mem_inEdges, G.src_opp]

/-- `G.opp e` lies in `inEdges G v` iff `e` lies in `outEdges G v`. -/
theorem opp_mem_inEdges (G : RegularShimuraGraph V E q) (v : V) (e : E) :
    G.opp e ∈ G.inEdges v ↔ e ∈ G.outEdges v := by
  rw [mem_inEdges, mem_outEdges, G.tgt_opp]

/-- Mapping `outEdges G v` along `G.oppEquiv` produces `inEdges G v`. -/
theorem map_opp_outEdges (G : RegularShimuraGraph V E q) (v : V) :
    (G.outEdges v).map G.oppEquiv.toEmbedding = G.inEdges v := by
  ext e
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, oppEquiv, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact (G.opp_mem_inEdges v e').2 he'
  · intro he
    exact ⟨G.opp e, (G.opp_mem_outEdges v e).2 he, G.opp_opp e⟩

/-- Mapping `inEdges G v` along `G.oppEquiv` produces `outEdges G v`. -/
theorem map_opp_inEdges (G : RegularShimuraGraph V E q) (v : V) :
    (G.inEdges v).map G.oppEquiv.toEmbedding = G.outEdges v := by
  ext e
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, oppEquiv, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact (G.opp_mem_outEdges v e').2 he'
  · intro he
    exact ⟨G.opp e, (G.opp_mem_inEdges v e).2 he, G.opp_opp e⟩

/-- Explicit equivalence between outgoing and incoming edges at `v` given by `G.opp`. -/
def outEdgesEquivInEdges (G : RegularShimuraGraph V E q) (v : V) :
    { e : E // e ∈ G.outEdges v } ≃ { e : E // e ∈ G.inEdges v } where
  toFun x := ⟨G.opp x.1, (G.opp_mem_inEdges v x.1).2 x.2⟩
  invFun y := ⟨G.opp y.1, (G.opp_mem_outEdges v y.1).2 y.2⟩
  left_inv x := Subtype.ext (G.opp_opp x.1)
  right_inv y := Subtype.ext (G.opp_opp y.1)

/-- Outgoing valency of every vertex `v` equals `q + 1`. -/
theorem card_outEdges_eq (G : RegularShimuraGraph V E q) (v : V) :
    (G.outEdges v).card = q + 1 :=
  G.card_outEdges v

/-- Incoming valency of every vertex `v` equals `q + 1`. -/
theorem card_inEdges_eq (G : RegularShimuraGraph V E q) (v : V) :
    (G.inEdges v).card = q + 1 := by
  rw [← G.map_opp_outEdges v, Finset.card_map, G.card_outEdges_eq v]

/-- Fiberwise decomposition of a sum over `E` into outgoing stars `outEdges G v`. -/
theorem sum_univ_eq_sum_outEdges {M : Type*} [AddCommMonoid M]
    (G : RegularShimuraGraph V E q) (φ : E → M) :
    ∑ e : E, φ e = ∑ v : V, ∑ e ∈ G.outEdges v, φ e := by
  simpa [outEdges] using
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E))
      (t := (Finset.univ : Finset V)) (g := G.src) (fun _ _ ↦ Finset.mem_univ _) φ).symm

/-- Fiberwise decomposition of a sum over `E` into incoming stars `inEdges G v`. -/
theorem sum_univ_eq_sum_inEdges {M : Type*} [AddCommMonoid M]
    (G : RegularShimuraGraph V E q) (φ : E → M) :
    ∑ e : E, φ e = ∑ v : V, ∑ e ∈ G.inEdges v, φ e := by
  simpa [inEdges] using
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E))
      (t := (Finset.univ : Finset V)) (g := G.tgt) (fun _ _ ↦ Finset.mem_univ _) φ).symm

/-- Re-indexing a global edge sum along `G.opp` leaves the sum unchanged. -/
theorem sum_opp {M : Type*} [AddCommMonoid M]
    (G : RegularShimuraGraph V E q) (φ : E → M) :
    ∑ e : E, φ (G.opp e) = ∑ e : E, φ e :=
  Equiv.sum_comp G.oppEquiv φ

/-- Re-indexing an incoming-star sum along `G.opp` yields an outgoing-star sum. -/
theorem sum_inEdges_eq_sum_outEdges_opp {M : Type*} [AddCommMonoid M]
    (G : RegularShimuraGraph V E q) (v : V) (φ : E → M) :
    ∑ e ∈ G.inEdges v, φ e = ∑ e ∈ G.outEdges v, φ (G.opp e) := by
  rw [← G.map_opp_outEdges v, Finset.sum_map]
  rfl

/-- Re-indexing an outgoing-star sum along `G.opp` yields an incoming-star sum. -/
theorem sum_outEdges_eq_sum_inEdges_opp {M : Type*} [AddCommMonoid M]
    (G : RegularShimuraGraph V E q) (v : V) (φ : E → M) :
    ∑ e ∈ G.outEdges v, φ e = ∑ e ∈ G.inEdges v, φ (G.opp e) := by
  rw [← G.map_opp_inEdges v, Finset.sum_map]
  rfl

/-- The two-element unoriented geometric edge $\{e, \bar{e}\} \subseteq E$ associated to `e`. -/
def unorientedEdge (G : RegularShimuraGraph V E q) (e : E) : Finset E :=
  {e, G.opp e}

/-- The finite set $\mathcal{E}(G)$ of unoriented geometric edges of `G`. -/
def geometricEdges (G : RegularShimuraGraph V E q) : Finset (Finset E) :=
  Finset.univ.image G.unorientedEdge

/-- Every unoriented geometric edge $\{e, \bar{e}\}$ consists of exactly $2$ oriented edges. -/
theorem card_unorientedEdge (G : RegularShimuraGraph V E q) (e : E) :
    (G.unorientedEdge e).card = 2 :=
  Finset.card_pair (G.opp_ne_self e).symm

/-- The total number of oriented edges equals twice the number of geometric edges. -/
theorem card_edges_eq_two_mul_geometricEdges (G : RegularShimuraGraph V E q) :
    Fintype.card E = 2 * G.geometricEdges.card := by
  have hpart :
      (Finset.univ : Finset E).card =
        ∑ u ∈ G.geometricEdges,
          (Finset.univ.filter (fun e' : E ↦ G.unorientedEdge e' = u)).card := by
    simpa [geometricEdges] using
      Finset.card_eq_sum_card_image G.unorientedEdge (Finset.univ : Finset E)
  have hfiber :
      ∀ u ∈ G.geometricEdges,
        (Finset.univ.filter (fun e' : E ↦ G.unorientedEdge e' = u)).card = 2 := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨e, _, rfl⟩
    have hset :
        Finset.univ.filter (fun e' : E ↦ G.unorientedEdge e' = G.unorientedEdge e) =
          G.unorientedEdge e := by
      ext e'
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, unorientedEdge]
      constructor
      · intro heq
        have hmem : e' ∈ ({e', G.opp e'} : Finset E) := Finset.mem_insert_self e' _
        rw [heq] at hmem
        exact hmem
      · intro he'
        rcases Finset.mem_insert.1 he' with rfl | hsingle
        · rfl
        · rcases Finset.mem_singleton.1 hsingle with rfl
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, G.opp_opp]
          exact or_comm
    rw [hset, G.card_unorientedEdge e]
  rw [Fintype.card, hpart, Finset.sum_const_nat hfiber, mul_comm]

/-- The oriented edge cardinality `Fintype.card E` is always even (`2 ∣ Fintype.card E`). -/
theorem even_card_edges (G : RegularShimuraGraph V E q) :
    2 ∣ Fintype.card E :=
  ⟨G.geometricEdges.card, G.card_edges_eq_two_mul_geometricEdges⟩

/-- Total oriented edge count identity: `Fintype.card E = (q + 1) * Fintype.card V`. -/
theorem card_edges_eq (G : RegularShimuraGraph V E q) :
    Fintype.card E = (q + 1) * Fintype.card V := by
  calc
    Fintype.card E = ∑ _e : E, (1 : ℕ) := by simp
    _ = ∑ v : V, ∑ _e ∈ G.outEdges v, (1 : ℕ) := G.sum_univ_eq_sum_outEdges (fun _ ↦ 1)
    _ = ∑ v : V, (G.outEdges v).card := by simp
    _ = ∑ _v : V, (q + 1) := Finset.sum_congr rfl (fun v _ ↦ G.card_outEdges_eq v)
    _ = Fintype.card V * (q + 1) := by simp
    _ = (q + 1) * Fintype.card V := Nat.mul_comm _ _

/-- Bipartiteness of an oriented Shimura graph: existence of a `Bool`-valued vertex two-coloring
inverted by every oriented edge. -/
def IsBipartite (G : RegularShimuraGraph V E q) : Prop :=
  ∃ color : V → Bool, ∀ e : E, color (G.tgt e) = !color (G.src e)

end GraphCombinatorics

/-! ### Section 2: Vertex Hecke Operator $T_q$, Degeneracy Maps, and Ribet's Gram Matrix -/

section Pairings

/-- Standard dot-product pairing $\langle f_1, f_2 \rangle_V = \sum_{v \in V} f_1(v) f_2(v)$ on
vertex functions. -/
def vertexPairing {V R : Type*} [Fintype V] [CommRing R] (f₁ f₂ : V → R) : R :=
  ∑ v : V, f₁ v * f₂ v

/-- Standard dot-product pairing $\langle \varphi_1, \varphi_2 \rangle_E = \sum_{e \in E}
\varphi_1(e) \varphi_2(e)$ on oriented edge functions. -/
def edgePairing {E R : Type*} [Fintype E] [CommRing R] (φ₁ φ₂ : E → R) : R :=
  ∑ e : E, φ₁ e * φ₂ e

/-- Orthogonal direct-sum pairing on pairs of vertex functions `(V → R) × (V → R)`. -/
def prodVertexPairing {V R : Type*} [Fintype V] [CommRing R]
    (x y : (V → R) × (V → R)) : R :=
  vertexPairing x.1 y.1 + vertexPairing x.2 y.2

/-- Symmetry of `vertexPairing`. -/
theorem vertexPairing_comm {V R : Type*} [Fintype V] [CommRing R] (f₁ f₂ : V → R) :
    vertexPairing f₁ f₂ = vertexPairing f₂ f₁ :=
  Finset.sum_congr rfl (fun v _ ↦ mul_comm (f₁ v) (f₂ v))

/-- Symmetry of `edgePairing`. -/
theorem edgePairing_comm {E R : Type*} [Fintype E] [CommRing R] (φ₁ φ₂ : E → R) :
    edgePairing φ₁ φ₂ = edgePairing φ₂ φ₁ :=
  Finset.sum_congr rfl (fun e _ ↦ mul_comm (φ₁ e) (φ₂ e))

/-- Left subtraction linearity of `edgePairing`. -/
theorem edgePairing_sub_left {E R : Type*} [Fintype E] [CommRing R] (φ₁ φ₂ ψ : E → R) :
    edgePairing (φ₁ - φ₂) ψ = edgePairing φ₁ ψ - edgePairing φ₂ ψ := by
  unfold edgePairing
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun e _ ↦ sub_mul (φ₁ e) (φ₂ e) (ψ e))

/-- Pairing `(0, g)` with `y` reduces to `vertexPairing g y.2`. -/
@[simp]
theorem prodVertexPairing_zero_fst {V R : Type*} [Fintype V] [CommRing R]
    (g : V → R) (y : (V → R) × (V → R)) :
    prodVertexPairing (0, g) y = vertexPairing g y.2 := by
  simp [prodVertexPairing, vertexPairing]

/-- Pairing any vertex-function pair with `0` yields `0`. -/
@[simp]
theorem prodVertexPairing_zero_right {V R : Type*} [Fintype V] [CommRing R]
    (x : (V → R) × (V → R)) :
    prodVertexPairing x 0 = 0 := by
  simp [prodVertexPairing, vertexPairing]

/-- Pairing `(Pi.single v 1, 0)` extracts the `v`-th coordinate of the first component. -/
theorem prodVertexPairing_single_fst {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (v : V) (y : (V → R) × (V → R)) :
    prodVertexPairing (Pi.single v 1, 0) y = y.1 v := by
  simp [prodVertexPairing, vertexPairing, Pi.single_apply]

/-- Pairing `(0, Pi.single v 1)` extracts the `v`-th coordinate of the second component. -/
theorem prodVertexPairing_single_snd {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (v : V) (y : (V → R) × (V → R)) :
    prodVertexPairing (0, Pi.single v 1) y = y.2 v := by
  simp [prodVertexPairing, vertexPairing, Pi.single_apply]

end Pairings

section HeckeAndGram

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}
variable {R : Type*} [CommRing R]

/-- Precomposing with `G.opp` is self-adjoint under `edgePairing`. -/
theorem edgePairing_opp (G : RegularShimuraGraph V E q) (φ₁ φ₂ : E → R) :
    edgePairing (fun e ↦ φ₁ (G.opp e)) φ₂ = edgePairing φ₁ (fun e ↦ φ₂ (G.opp e)) := by
  unfold edgePairing
  rw [← G.sum_opp (fun e ↦ φ₁ (G.opp e) * φ₂ e)]
  simp

/-- The $R$-linear vertex Hecke operator $T_q : R^V \to R^V$ summing target values over outgoing
edges: $(T_q f)(v) = \sum_{e \in E^+(v)} f(t(e))$. -/
def vertexHecke (G : RegularShimuraGraph V E q) : (V → R) →ₗ[R] (V → R) where
  toFun f v := ∑ e ∈ G.outEdges v, f (G.tgt e)
  map_add' f₁ f₂ := by
    ext v
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext v
    simp [Finset.mul_sum]

/-- Pointwise evaluation formula for `vertexHecke`. -/
theorem vertexHecke_apply (G : RegularShimuraGraph V E q) (f : V → R) (v : V) :
    vertexHecke G f v = ∑ e ∈ G.outEdges v, f (G.tgt e) :=
  rfl

/-- Alternative incoming-edge formula `(T_q f)(v) = ∑ e ∈ G.inEdges v, f (G.src e)`. -/
theorem vertexHecke_apply_eq_sum_inEdges (G : RegularShimuraGraph V E q) (f : V → R) (v : V) :
    vertexHecke G f v = ∑ e ∈ G.inEdges v, f (G.src e) := by
  rw [G.sum_inEdges_eq_sum_outEdges_opp v (fun e ↦ f (G.src e))]
  simp [vertexHecke_apply]

/-- Constant functions on `V` are $T_q$-eigenforms with Eisenstein eigenvalue $q + 1$. -/
theorem vertexHecke_const (G : RegularShimuraGraph V E q) (c : R) :
    vertexHecke G (fun _ : V ↦ c) = fun _ : V ↦ ((q + 1 : ℕ) : R) * c := by
  ext v
  simp [vertexHecke_apply, G.card_outEdges_eq v]

/-- Self-adjointness of `vertexHecke` ($T_q$) with respect to `vertexPairing`, proved by
re-indexing along `e ↦ G.opp e`. -/
theorem vertexHecke_selfAdjoint (G : RegularShimuraGraph V E q) (f₁ f₂ : V → R) :
    vertexPairing (vertexHecke G f₁) f₂ = vertexPairing f₁ (vertexHecke G f₂) := by
  have hL : vertexPairing (vertexHecke G f₁) f₂ = ∑ e : E, f₁ (G.tgt e) * f₂ (G.src e) := by
    rw [G.sum_univ_eq_sum_outEdges (fun e ↦ f₁ (G.tgt e) * f₂ (G.src e))]
    unfold vertexPairing
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [vertexHecke_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_outEdges v e).1 he])
  have hR : vertexPairing f₁ (vertexHecke G f₂) = ∑ e : E, f₁ (G.src e) * f₂ (G.tgt e) := by
    rw [G.sum_univ_eq_sum_outEdges (fun e ↦ f₁ (G.src e) * f₂ (G.tgt e))]
    unfold vertexPairing
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [vertexHecke_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_outEdges v e).1 he])
  rw [hL, hR, ← G.sum_opp (fun e ↦ f₁ (G.tgt e) * f₂ (G.src e))]
  simp

/-- The $R$-linear two-degeneracy pullback $\alpha : R^V \times R^V \to R^E$ defined by
$\alpha(f, g)(e) = f(s(e)) + g(t(e))$. -/
def twoDegeneracy (G : RegularShimuraGraph V E q) : ((V → R) × (V → R)) →ₗ[R] (E → R) where
  toFun x e := x.1 (G.src e) + x.2 (G.tgt e)
  map_add' x y := by
    ext e
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c x := by
    ext e
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The $R$-linear formal adjoint pushforward $\alpha^* : R^E \to R^V \times R^V$ summing over
outgoing and incoming stars at each vertex. -/
def dualDegeneracy (G : RegularShimuraGraph V E q) : (E → R) →ₗ[R] ((V → R) × (V → R)) where
  toFun φ := (fun v ↦ ∑ e ∈ G.outEdges v, φ e, fun v ↦ ∑ e ∈ G.inEdges v, φ e)
  map_add' φ₁ φ₂ := by
    ext v
    · simp [Finset.sum_add_distrib]
    · simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    ext v
    · simp [Finset.mul_sum]
    · simp [Finset.mul_sum]

/-- Pointwise formula for `twoDegeneracy`. -/
theorem twoDegeneracy_apply (G : RegularShimuraGraph V E q) (x : (V → R) × (V → R)) (e : E) :
    twoDegeneracy G x e = x.1 (G.src e) + x.2 (G.tgt e) :=
  rfl

/-- Pointwise formula for the outgoing component of `dualDegeneracy`. -/
theorem dualDegeneracy_fst_apply (G : RegularShimuraGraph V E q) (φ : E → R) (v : V) :
    (dualDegeneracy G φ).1 v = ∑ e ∈ G.outEdges v, φ e :=
  rfl

/-- Pointwise formula for the incoming component of `dualDegeneracy`. -/
theorem dualDegeneracy_snd_apply (G : RegularShimuraGraph V E q) (φ : E → R) (v : V) :
    (dualDegeneracy G φ).2 v = ∑ e ∈ G.inEdges v, φ e :=
  rfl

/-- Formal adjointness between `twoDegeneracy` ($\alpha$) and `dualDegeneracy` ($\alpha^*$):
$\langle \alpha(x), \varphi \rangle_E = \langle x, \alpha^*(\varphi) \rangle_{V \oplus V}$. -/
theorem twoDegeneracy_dualDegeneracy_adjoint (G : RegularShimuraGraph V E q)
    (x : (V → R) × (V → R)) (φ : E → R) :
    edgePairing (twoDegeneracy G x) φ = prodVertexPairing x (dualDegeneracy G φ) := by
  have hsplit :
      edgePairing (twoDegeneracy G x) φ =
        (∑ e : E, x.1 (G.src e) * φ e) + ∑ e : E, x.2 (G.tgt e) * φ e := by
    unfold edgePairing
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ ↦ by rw [twoDegeneracy_apply, add_mul])
  have h1 : (∑ e : E, x.1 (G.src e) * φ e) = vertexPairing x.1 (dualDegeneracy G φ).1 := by
    rw [G.sum_univ_eq_sum_outEdges (fun e ↦ x.1 (G.src e) * φ e)]
    unfold vertexPairing
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [dualDegeneracy_fst_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_outEdges v e).1 he])
  have h2 : (∑ e : E, x.2 (G.tgt e) * φ e) = vertexPairing x.2 (dualDegeneracy G φ).2 := by
    rw [G.sum_univ_eq_sum_inEdges (fun e ↦ x.2 (G.tgt e) * φ e)]
    unfold vertexPairing
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [dualDegeneracy_snd_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he ↦ by rw [(G.mem_inEdges v e).1 he])
  rw [hsplit, h1, h2]
  rfl

/-- **Ribet's Exact $2 \times 2$ Gram Matrix Theorem** (Ribet 1990, §3): $\alpha^* \circ \alpha$
acts on $(f, g)$ as $((q + 1) f + T_q g, T_q f + (q + 1) g)$. -/
theorem dualDegeneracy_twoDegeneracy (G : RegularShimuraGraph V E q) (f g : V → R) :
    dualDegeneracy G (twoDegeneracy G (f, g)) =
      (((q + 1 : ℕ) : R) • f + vertexHecke G g,
       vertexHecke G f + ((q + 1 : ℕ) : R) • g) := by
  ext v
  · rw [dualDegeneracy_fst_apply]
    have hsum :
        (∑ e ∈ G.outEdges v, twoDegeneracy G (f, g) e) =
          (∑ _e ∈ G.outEdges v, f v) + ∑ e ∈ G.outEdges v, g (G.tgt e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e he ↦ by rw [twoDegeneracy_apply, (G.mem_outEdges v e).1 he])
    rw [hsum, Finset.sum_const, G.card_outEdges_eq v, nsmul_eq_mul]
    rfl
  · rw [dualDegeneracy_snd_apply]
    have hsum :
        (∑ e ∈ G.inEdges v, twoDegeneracy G (f, g) e) =
          (∑ e ∈ G.inEdges v, f (G.src e)) + ∑ _e ∈ G.inEdges v, g v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e he ↦ by rw [twoDegeneracy_apply, (G.mem_inEdges v e).1 he])
    rw [hsum, ← vertexHecke_apply_eq_sum_inEdges G f v, Finset.sum_const,
      G.card_inEdges_eq v, nsmul_eq_mul]
    rfl

/-- Ribet's Gram operator $\mathcal{G}_q = \alpha^* \circ \alpha$ on `(V → R) × (V → R)`. -/
def ribetGramOperator (G : RegularShimuraGraph V E q) :
    ((V → R) × (V → R)) →ₗ[R] ((V → R) × (V → R)) :=
  (dualDegeneracy G).comp (twoDegeneracy G)

/-- Evaluation of `ribetGramOperator` on `(f, g)`. -/
theorem ribetGramOperator_apply (G : RegularShimuraGraph V E q) (f g : V → R) :
    ribetGramOperator G (f, g) =
      (((q + 1 : ℕ) : R) • f + vertexHecke G g,
       vertexHecke G f + ((q + 1 : ℕ) : R) • g) :=
  dualDegeneracy_twoDegeneracy G f g

/-- The formal $2 \times 2$ adjugate $\mathcal{G}_q^{\mathrm{adj}} =
\bigl(\begin{smallmatrix} q + 1 & -T_q \\ -T_q & q + 1 \end{smallmatrix}\bigr)$. -/
def ribetGramAdjugate (G : RegularShimuraGraph V E q) :
    ((V → R) × (V → R)) →ₗ[R] ((V → R) × (V → R)) where
  toFun x :=
    (((q + 1 : ℕ) : R) • x.1 - vertexHecke G x.2,
     -vertexHecke G x.1 + ((q + 1 : ℕ) : R) • x.2)
  map_add' x y := by
    ext v
    · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Pi.add_apply, Pi.sub_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Pi.add_apply, Pi.neg_apply]
      ring
  map_smul' c x := by
    ext v
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, smul_eq_mul, RingHom.id_apply]
      ring

/-- The oldspace discriminant operator $\Delta_q = (q + 1)^2 \mathrm{id} - T_q^2$ on $R^V$. -/
def oldspaceDiscriminant (G : RegularShimuraGraph V E q) : (V → R) →ₗ[R] (V → R) :=
  (((q + 1 : ℕ) : R) ^ 2) • LinearMap.id - vertexHecke G ^ 2

/-- Left adjugate-Gram identity: $\mathcal{G}_q^{\mathrm{adj}}(\alpha^*(\alpha(f, g))) =
(\Delta_q f, \Delta_q g)$. -/
theorem ribetGramAdjugate_dualDegeneracy_twoDegeneracy
    (G : RegularShimuraGraph V E q) (f g : V → R) :
    ribetGramAdjugate G (dualDegeneracy G (twoDegeneracy G (f, g))) =
      (oldspaceDiscriminant G f, oldspaceDiscriminant G g) := by
  rw [dualDegeneracy_twoDegeneracy]
  ext v
  · simp only [ribetGramAdjugate, oldspaceDiscriminant, pow_two, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [ribetGramAdjugate, oldspaceDiscriminant, pow_two, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Right Gram-adjugate operator identity $\mathcal{G}_q \circ \mathcal{G}_q^{\mathrm{adj}} =
\Delta_q \times \Delta_q$. -/
theorem ribetGramOperator_comp_ribetGramAdjugate
    (G : RegularShimuraGraph V E q) (x : (V → R) × (V → R)) :
    (ribetGramOperator G).comp (ribetGramAdjugate G) x =
      (oldspaceDiscriminant G x.1, oldspaceDiscriminant G x.2) := by
  change dualDegeneracy G (twoDegeneracy G (ribetGramAdjugate G x)) = _
  rw [dualDegeneracy_twoDegeneracy]
  ext v
  · simp only [ribetGramAdjugate, oldspaceDiscriminant, pow_two, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [ribetGramAdjugate, oldspaceDiscriminant, pow_two, LinearMap.coe_mk, AddHom.coe_mk,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Explicit $2 \times 2$ scalar Ribet Gram matrix $\bigl(\begin{smallmatrix} q + 1 & a \\
a & q + 1 \end{smallmatrix}\bigr)$ for a $T_q$-eigenvalue $a \in R$. -/
def ribetScalarGramMatrix (q : ℕ) (a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![((q + 1 : ℕ) : R), a], ![a, ((q + 1 : ℕ) : R)]]

/-- On $(c_0 f, c_1 f)$ for a $T_q$-eigenform $f$ ($T_q f = a f$), $\alpha^* \circ \alpha$ acts via
`ribetScalarGramMatrix q a *ᵥ c`. -/
theorem dualDegeneracy_twoDegeneracy_smul_eigenform
    (G : RegularShimuraGraph V E q) {f : V → R} {a : R}
    (hf : vertexHecke G f = a • f) (c : Fin 2 → R) :
    dualDegeneracy G (twoDegeneracy G (c 0 • f, c 1 • f)) =
      ((ribetScalarGramMatrix q a *ᵥ c) 0 • f,
       (ribetScalarGramMatrix q a *ᵥ c) 1 • f) := by
  rw [dualDegeneracy_twoDegeneracy, map_smul, map_smul, hf]
  ext v
  · simp only [ribetScalarGramMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [ribetScalarGramMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Determinant of `ribetScalarGramMatrix q a` equals $(q + 1)^2 - a^2$. -/
theorem det_ribetScalarGramMatrix (q : ℕ) (a : R) :
    (ribetScalarGramMatrix q a).det = ((q + 1 : ℕ) : R) ^ 2 - a ^ 2 := by
  rw [ribetScalarGramMatrix, Matrix.det_fin_two_of]
  ring

/-- Factored determinant identity $\det M_q(a) = (q + 1 - a)(q + 1 + a)$. -/
theorem det_ribetScalarGramMatrix_factored (q : ℕ) (a : R) :
    (ribetScalarGramMatrix q a).det =
      (((q + 1 : ℕ) : R) - a) * (((q + 1 : ℕ) : R) + a) := by
  rw [det_ribetScalarGramMatrix]
  ring

/-- Non-Eisenstein Ihara injectivity criterion: if `oldspaceDiscriminant G` is injective, then
`twoDegeneracy G` is injective. -/
theorem twoDegeneracy_injective_of_oldspaceDiscriminant_injective
    (G : RegularShimuraGraph V E q)
    (hinj : Function.Injective (oldspaceDiscriminant (R := R) G)) :
    Function.Injective (twoDegeneracy (R := R) G) := by
  intro x y hxy
  have hgram :
      ribetGramAdjugate G (dualDegeneracy G (twoDegeneracy G x)) =
        ribetGramAdjugate G (dualDegeneracy G (twoDegeneracy G y)) := by
    rw [hxy]
  rw [ribetGramAdjugate_dualDegeneracy_twoDegeneracy,
    ribetGramAdjugate_dualDegeneracy_twoDegeneracy] at hgram
  exact Prod.ext (hinj (Prod.mk.inj hgram).1) (hinj (Prod.mk.inj hgram).2)

/-- When `oldspaceDiscriminant G` is injective, `range (twoDegeneracy G)` and
`ker (dualDegeneracy G)` intersect trivially. -/
theorem range_twoDegeneracy_inf_ker_dualDegeneracy_eq_bot
    (G : RegularShimuraGraph V E q)
    (hinj : Function.Injective (oldspaceDiscriminant (R := R) G)) :
    LinearMap.range (twoDegeneracy (R := R) G) ⊓
      LinearMap.ker (dualDegeneracy (R := R) G) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ψ ⟨⟨x, rfl⟩, hker⟩
  have hadj : ribetGramAdjugate G (dualDegeneracy G (twoDegeneracy G x)) = 0 := by
    rw [LinearMap.mem_ker.1 hker, map_zero]
  rw [ribetGramAdjugate_dualDegeneracy_twoDegeneracy] at hadj
  have hx1 : x.1 = 0 := hinj (by simpa using (Prod.mk.inj hadj).1)
  have hx2 : x.2 = 0 := hinj (by simpa using (Prod.mk.inj hadj).2)
  have hx : x = 0 := Prod.ext hx1 hx2
  rw [hx, map_zero]

/-- When `oldspaceDiscriminant G` is bijective, `E → R` decomposes as the internal direct sum
`range (twoDegeneracy G) ⊕ ker (dualDegeneracy G)`. -/
theorem isCompl_range_twoDegeneracy_ker_dualDegeneracy
    (G : RegularShimuraGraph V E q)
    (hbij : Function.Bijective (oldspaceDiscriminant (R := R) G)) :
    IsCompl (LinearMap.range (twoDegeneracy (R := R) G))
      (LinearMap.ker (dualDegeneracy (R := R) G)) := by
  refine ⟨disjoint_iff.2 (range_twoDegeneracy_inf_ker_dualDegeneracy_eq_bot G hbij.1), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro φ _
  set eΔ := Equiv.ofBijective (oldspaceDiscriminant (R := R) G) hbij
  set y := ribetGramAdjugate G (dualDegeneracy G φ)
  set x : (V → R) × (V → R) := (eΔ.symm y.1, eΔ.symm y.2)
  have hgram : dualDegeneracy G (twoDegeneracy G x) = dualDegeneracy G φ := by
    have hcomp :
        ribetGramAdjugate G (dualDegeneracy G (twoDegeneracy G x)) =
          ribetGramAdjugate G (dualDegeneracy G φ) := by
      rw [ribetGramAdjugate_dualDegeneracy_twoDegeneracy]
      exact Prod.ext (eΔ.apply_symm_apply y.1) (eΔ.apply_symm_apply y.2)
    have hadj_inj : Function.Injective (ribetGramAdjugate (R := R) G) := by
      intro u w huw
      have hprod := congrArg (ribetGramOperator G) huw
      change (ribetGramOperator G).comp (ribetGramAdjugate G) u =
        (ribetGramOperator G).comp (ribetGramAdjugate G) w at hprod
      rw [ribetGramOperator_comp_ribetGramAdjugate,
        ribetGramOperator_comp_ribetGramAdjugate] at hprod
      exact Prod.ext (hbij.1 (Prod.mk.inj hprod).1) (hbij.1 (Prod.mk.inj hprod).2)
    exact hadj_inj hcomp
  have hdecomp : φ = twoDegeneracy G x + (φ - twoDegeneracy G x) := by abel
  rw [hdecomp]
  refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
  rw [LinearMap.mem_ker, map_sub, hgram, sub_self]

end HeckeAndGram

/-! ### Section 3: Concrete Bipartite and Non-Bipartite Shimura Quotient Graphs -/

section ConcreteGraphs

private theorem theta_filter_src_eq (q : ℕ) (v : Bool) :
    Finset.univ.filter (fun e : Bool × Fin (q + 1) ↦ e.1 = v) =
      (Finset.univ : Finset (Fin (q + 1))).map
        ⟨fun i ↦ (v, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  ext ⟨b, i⟩
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨Finset.mem_univ _, ((Prod.mk.inj hj).1).symm⟩

/-- **Producer 1 (`thetaShimuraGraph q`)**: the $2$-vertex $(q + 1)$-regular bipartite theta
multigraph on `Bool` and `Bool × Fin (q + 1)` modeling a genus-$q$ Shimura special fiber. -/
def thetaShimuraGraph (q : ℕ) : RegularShimuraGraph Bool (Bool × Fin (q + 1)) q where
  src e := e.1
  tgt e := !e.1
  opp e := (!e.1, e.2)
  opp_opp e := by
    rcases e with ⟨b, i⟩
    simp
  opp_ne_self e := by
    rcases e with ⟨b, i⟩
    intro h
    have hb : (!b) = b := (Prod.mk.inj h).1
    cases b
    · nomatch hb
    · nomatch hb
  src_opp _ := rfl
  card_outEdges v := by
    rw [theta_filter_src_eq q v, Finset.card_map, Finset.card_fin]

/-- Source vertex of an edge in `thetaShimuraGraph q`. -/
@[simp]
theorem thetaShimuraGraph_src (q : ℕ) (e : Bool × Fin (q + 1)) :
    (thetaShimuraGraph q).src e = e.1 :=
  rfl

/-- Target vertex of an edge in `thetaShimuraGraph q`. -/
@[simp]
theorem thetaShimuraGraph_tgt (q : ℕ) (e : Bool × Fin (q + 1)) :
    (thetaShimuraGraph q).tgt e = !e.1 :=
  rfl

/-- Reversed edge in `thetaShimuraGraph q`. -/
@[simp]
theorem thetaShimuraGraph_opp (q : ℕ) (b : Bool) (i : Fin (q + 1)) :
    (thetaShimuraGraph q).opp (b, i) = (!b, i) :=
  rfl

/-- Summing over `outEdges` of `thetaShimuraGraph q` at vertex `v` reduces to summing over
`i : Fin (q + 1)` at `(v, i)`. -/
theorem sum_outEdges_thetaShimuraGraph {M : Type*} [AddCommMonoid M]
    (q : ℕ) (v : Bool) (φ : Bool × Fin (q + 1) → M) :
    ∑ e ∈ (thetaShimuraGraph q).outEdges v, φ e = ∑ i : Fin (q + 1), φ (v, i) := by
  change ∑ e ∈ Finset.univ.filter (fun e : Bool × Fin (q + 1) ↦ e.1 = v), φ e = _
  rw [theta_filter_src_eq q v, Finset.sum_map]
  rfl

/-- Type of oriented off-diagonal edges of the complete graph $K_{q + 2}$. -/
abbrev CompleteGraphEdge (q : ℕ) : Type :=
  { p : Fin (q + 2) × Fin (q + 2) // p.1 ≠ p.2 }

private theorem complete_filter_src_eq (q : ℕ) (u : Fin (q + 2)) :
    Finset.univ.filter (fun e : CompleteGraphEdge q ↦ e.1.1 = u) =
      ((Finset.univ : Finset (Fin (q + 2))).erase u).attach.map
        ⟨fun v ↦ ⟨(u, v.1), (Finset.ne_of_mem_erase v.2).symm⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun e : CompleteGraphEdge q ↦ e.1.2) h)⟩ := by
  ext ⟨⟨a, b⟩, hab⟩
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, rfl⟩
    refine ⟨⟨b, Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩⟩, Finset.mem_attach _ _, ?_⟩
    rfl
  · rintro ⟨⟨v, _⟩, _, hv⟩
    exact ⟨Finset.mem_univ _, (congrArg (fun e : CompleteGraphEdge q ↦ e.1.1) hv).symm⟩

/-- **Producer 2 (`completeShimuraGraph q`)**: the $(q + 2)$-vertex $(q + 1)$-regular complete
graph $K_{q + 2}$ with fixed-point-free edge reversal `(u, v) ↦ (v, u)`. -/
def completeShimuraGraph (q : ℕ) :
    RegularShimuraGraph (Fin (q + 2)) (CompleteGraphEdge q) q where
  src e := e.1.1
  tgt e := e.1.2
  opp e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  opp_opp _ := Subtype.ext rfl
  opp_ne_self e := fun h ↦ e.2 (congrArg (fun x : CompleteGraphEdge q ↦ x.1.1) h).symm
  src_opp _ := rfl
  card_outEdges u := by
    rw [complete_filter_src_eq q u, Finset.card_map, Finset.card_attach,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega

/-- Source vertex of an edge in `completeShimuraGraph q`. -/
@[simp]
theorem completeShimuraGraph_src (q : ℕ) (e : CompleteGraphEdge q) :
    (completeShimuraGraph q).src e = e.1.1 :=
  rfl

/-- Target vertex of an edge in `completeShimuraGraph q`. -/
@[simp]
theorem completeShimuraGraph_tgt (q : ℕ) (e : CompleteGraphEdge q) :
    (completeShimuraGraph q).tgt e = e.1.2 :=
  rfl

/-- Reversed edge in `completeShimuraGraph q`. -/
@[simp]
theorem completeShimuraGraph_opp (q : ℕ) (e : CompleteGraphEdge q) :
    (completeShimuraGraph q).opp e = ⟨(e.1.2, e.1.1), e.2.symm⟩ :=
  rfl

/-- The non-bipartite $4$-vertex, $12$-edge $3$-regular tetrahedral graph $K_4$ ($q = 2$). -/
abbrev tetrahedralShimuraGraph : RegularShimuraGraph (Fin 4) (CompleteGraphEdge 2) 2 :=
  completeShimuraGraph 2

/-- **Producer 3 (`crownBipartiteGraph q`)**: the $2(q + 1)$-vertex $(q + 1)$-regular complete
bipartite graph $K_{q + 1, q + 1}$ on `Bool × Fin (q + 1)`. -/
def crownBipartiteGraph (q : ℕ) :
    RegularShimuraGraph (Bool × Fin (q + 1)) (Bool × Fin (q + 1) × Fin (q + 1)) q where
  src e := (e.1, e.2.1)
  tgt e := (!e.1, e.2.2)
  opp e := (!e.1, e.2.2, e.2.1)
  opp_opp e := by
    rcases e with ⟨b, i, j⟩
    simp
  opp_ne_self e := by
    rcases e with ⟨b, i, j⟩
    intro h
    have hb : (!b) = b := (Prod.mk.inj h).1
    cases b
    · nomatch hb
    · nomatch hb
  src_opp _ := rfl
  card_outEdges v := by
    rcases v with ⟨b, i⟩
    have heq :
        Finset.univ.filter
          (fun e : Bool × Fin (q + 1) × Fin (q + 1) ↦ (e.1, e.2.1) = (b, i)) =
          (Finset.univ : Finset (Fin (q + 1))).map
            ⟨fun j ↦ (b, i, j), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
      ext ⟨b', i', j'⟩
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨_, hbi⟩
        rcases Prod.mk.inj hbi with ⟨rfl, rfl⟩
        exact ⟨j', Finset.mem_univ j', rfl⟩
      · rintro ⟨j, _, hj⟩
        rcases Prod.mk.inj hj with ⟨rfl, hij⟩
        rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        exact ⟨Finset.mem_univ _, rfl⟩
    rw [heq, Finset.card_map, Finset.card_fin]

/-- `thetaShimuraGraph q` is bipartite for every `q : ℕ`. -/
theorem thetaShimuraGraph_isBipartite (q : ℕ) :
    (thetaShimuraGraph q).IsBipartite :=
  ⟨id, fun _ ↦ rfl⟩

/-- `crownBipartiteGraph q` is bipartite for every `q : ℕ`. -/
theorem crownBipartiteGraph_isBipartite (q : ℕ) :
    (crownBipartiteGraph q).IsBipartite :=
  ⟨Prod.fst, fun _ ↦ rfl⟩

/-- Every complete Shimura graph $K_{q + 3}$ (`completeShimuraGraph (q + 1)`) is non-bipartite. -/
theorem completeShimuraGraph_succ_not_isBipartite (q : ℕ) :
    ¬ (completeShimuraGraph (q + 1)).IsBipartite := by
  rintro ⟨color, hcol⟩
  let v0 : Fin (q + 3) := ⟨0, by omega⟩
  let v1 : Fin (q + 3) := ⟨1, by omega⟩
  let v2 : Fin (q + 3) := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := fun h ↦ by
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    nomatch hval
  have h12 : v1 ≠ v2 := fun h ↦ by
    have hval : (1 : ℕ) = 2 := congrArg Fin.val h
    nomatch hval
  have h20 : v2 ≠ v0 := fun h ↦ by
    have hval : (2 : ℕ) = 0 := congrArg Fin.val h
    nomatch hval
  have c01 : color v1 = !color v0 := hcol ⟨(v0, v1), h01⟩
  have c12 : color v2 = !color v1 := hcol ⟨(v1, v2), h12⟩
  have c20 : color v0 = !color v2 := hcol ⟨(v2, v0), h20⟩
  rw [c12, c01, Bool.not_not] at c20
  cases h : color v0
  · rw [h] at c20
    nomatch c20
  · rw [h] at c20
    nomatch c20

/-- The tetrahedral Shimura graph $K_4$ ($q = 2$) is non-bipartite. -/
theorem tetrahedralShimuraGraph_not_isBipartite :
    ¬ tetrahedralShimuraGraph.IsBipartite :=
  completeShimuraGraph_succ_not_isBipartite 1

/-- Explicit oriented edge count on `thetaShimuraGraph 2` ($q = 2$): $6$ oriented edges. -/
theorem card_edges_thetaShimuraGraph_two :
    Fintype.card (Bool × Fin (2 + 1)) = 6 := by
  rw [(thetaShimuraGraph 2).card_edges_eq]
  decide

/-- Explicit oriented edge count on `thetaShimuraGraph 3` ($q = 3$): $8$ oriented edges. -/
theorem card_edges_thetaShimuraGraph_three :
    Fintype.card (Bool × Fin (3 + 1)) = 8 := by
  rw [(thetaShimuraGraph 3).card_edges_eq]
  decide

/-- Explicit oriented edge count on `tetrahedralShimuraGraph` ($K_4$, $q = 2$): $12$ edges. -/
theorem card_edges_tetrahedralShimuraGraph :
    Fintype.card (CompleteGraphEdge 2) = 12 := by
  rw [tetrahedralShimuraGraph.card_edges_eq]
  decide

/-- Explicit oriented edge count on `completeShimuraGraph 3` ($K_5$, $q = 3$): $20$ edges. -/
theorem card_edges_completeShimuraGraph_three :
    Fintype.card (CompleteGraphEdge 3) = 20 := by
  rw [(completeShimuraGraph 3).card_edges_eq]
  decide

/-- On $K_{q + 2}$ (`completeShimuraGraph q`), $(T_q f)(u) = \bigl(\sum_v f(v)\bigr) - f(u)$. -/
theorem vertexHecke_completeShimuraGraph_apply
    (q : ℕ) {R : Type*} [CommRing R] (f : Fin (q + 2) → R) (u : Fin (q + 2)) :
    vertexHecke (completeShimuraGraph q) f u = (∑ v : Fin (q + 2), f v) - f u := by
  have hmap :
      (∑ e ∈ Finset.univ.filter (fun e : CompleteGraphEdge q ↦ e.1.1 = u), f e.1.2) =
        ∑ x ∈ ((Finset.univ : Finset (Fin (q + 2))).erase u).attach, f x.1 := by
    rw [complete_filter_src_eq q u, Finset.sum_map]
    rfl
  change ∑ e ∈ Finset.univ.filter (fun e : CompleteGraphEdge q ↦ e.1.1 = u), f e.1.2 = _
  rw [hmap, Finset.sum_attach ((Finset.univ : Finset (Fin (q + 2))).erase u) f,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin (q + 2))) f (Finset.mem_univ u)]
  ring

/-- Every zero-sum vertex function on $K_{q + 2}$ satisfies $T_q f = -f$. -/
theorem vertexHecke_completeShimuraGraph_eq_neg_of_sum_zero
    (q : ℕ) {R : Type*} [CommRing R] {f : Fin (q + 2) → R}
    (hsum : ∑ v : Fin (q + 2), f v = 0) :
    vertexHecke (completeShimuraGraph q) f = -f := by
  ext u
  rw [vertexHecke_completeShimuraGraph_apply, hsum, zero_sub, Pi.neg_apply]

end ConcreteGraphs

end RegularShimuraGraph

end NumberTheory.GaloisRepresentations
