module

public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.SimpleGraph.LinePowerClique
import PaperLib.Combinatorics.SimpleGraph.StrongCliqueOre

/-!
# Strong Clique Reduction, Line-Graph Distance-Power Clique Bounds, and Pentagonal Blowups

This module proves three extremal theorems on strong cliques, $2K_2$-free line-graph squares, and
cliques in $t$-th distance powers of line graphs on canonical `SimpleGraph` carriers, derives their
consequences for `SimpleGraph.strongCliqueIndex` and `SimpleGraph.edgeDegDiamNum`, and establishes
tight blowup evaluations, $t = 1$ base-case formulas, and hypothesis-sharpness counterexamples under
standard Lean axioms:

1. **Extremal strong-clique and line-graph power pillars**:
   - `SimpleGraph.faron_postle_strongClique_oreDegree_reduction` (Faron–Postle, *J. Graph Theory*
     92 (2019), Theorem 1.7): conditional reduction bounding $|E(H)| \le \frac{1 + \beta}{4}
     \sigma_G(H)^2$ for any strong clique $H \le G$ from induced Ore-degree bounds on strictly
     smaller bipartite subgraphs $H' \le H$ when $\beta \in [\frac{1}{4}, \frac{1}{3}]$.
   - `SimpleGraph.chung_gyarfas_tuza_trotter_lineGraph_square_top`
     (Chung–Gyárfás–Tuza–Trotter, *Discrete Math.* 81 (1990), Theorem 1): every finite simple graph
     $G$ whose line-graph square is complete ($L(G)^{(2)} = \top$, i.e. $G$ is $2K_2$-free)
     satisfies $|E(G)| \le \frac{5}{4} \Delta(G)^2$.
   - `SimpleGraph.cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le`
     (Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, *SIAM J. Discrete Math.* 36 (2022),
     Theorem 1.3): for every integer $t \ge 1$ and every finite simple graph $G$,
     $\omega(L(G)^{(t)}) \le \frac{3}{2} \Delta(G)^t$.
2. **Derived reductions and extremal bounds**:
   - General $(1 + \beta) \Delta(G)^2$ reduction
     `SimpleGraph.strongCliqueIndex_le_of_bipartite_oreDegree_bound` and the conjecture implication
     `SimpleGraph.FaronPostleBipartiteConjecture.strongCliqueConjecture`.
   - Strong-induction proof of Faron–Postle's $\frac{1}{3} \sigma_G(H)^2$ Ore-degree bound
     `SimpleGraph.strongClique_ncard_edgeSet_le_one_third_oreDegree_sq` and the resulting
     $\frac{4}{3} \Delta(G)^2$ bound `SimpleGraph.faron_postle_strongCliqueIndex_le`.
   - Edge degree-diameter upper bounds `SimpleGraph.edgeDegDiamNum_two_le`,
     `SimpleGraph.edgeDegDiamNum_two_two_mul`, and
     `SimpleGraph.edgeDegDiamNum_le_three_halves_pow_add_one`.
3. **Pentagonal blowup family, $t = 1$ exact formula, and sharpness counterexamples**:
   - The balanced $5$-cycle blowup `SimpleGraph.cycleFiveBlowup` ($C_5^{(t)}$), its
     $(2t)$-regularity, maximum degree $2t$, edge count $5 t^2$, completeness of
     $L(C_5^{(t)})^{(2)}$, exact strong clique attainment
     $\omega_s(C_5^{(t)}) = \frac{5}{4} \Delta(C_5^{(t)})^2$, and lower bound
     $5 t^2 + 1 \le h_2(2t)$.
   - Exact $t = 1$ and $t = 0$ evaluations (`SimpleGraph.edgeDegDiamNum_one`,
     `SimpleGraph.edgeDegDiamNum_zero`).
   - Hypothesis-sharpness witnesses refuting $\beta < \frac{1}{4}$ in Faron–Postle's bipartite
     bound, completeness $L(G)^{(2)} = \top$ in Chung–Gyárfás–Tuza–Trotter, and $t = 0$ in the
     line-graph diameter-power clique identity.

## Main declarations

* **Extremal pillars**:
  `SimpleGraph.faron_postle_strongClique_oreDegree_reduction`,
  `SimpleGraph.chung_gyarfas_tuza_trotter_lineGraph_square_top`,
  `SimpleGraph.cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le`.
* **Derived corollaries**:
  `SimpleGraph.strongCliqueIndex_le_of_bipartite_oreDegree_bound`,
  `SimpleGraph.FaronPostleBipartiteConjecture.strongCliqueConjecture`,
  `SimpleGraph.strongClique_ncard_edgeSet_le_one_third_oreDegree_sq`,
  `SimpleGraph.strongClique_bipartite_le_one_third_oreDegree_sq`,
  `SimpleGraph.faron_postle_strongCliqueIndex_le`,
  `SimpleGraph.edgeDegDiamNum_two_le`,
  `SimpleGraph.edgeDegDiamNum_two_two_mul`,
  `SimpleGraph.edgeDegDiamNum_le_three_halves_pow_add_one`.
* **Pentagonal blowups, $t = 1$ evaluation, and sharpness witnesses**:
  `SimpleGraph.cycleFiveBlowup`, `SimpleGraph.cycleFiveBlowup_isRegularOfDegree`,
  `SimpleGraph.maxDegree_cycleFiveBlowup`, `SimpleGraph.ncard_edgeSet_cycleFiveBlowup`,
  `SimpleGraph.lineGraph_cycleFiveBlowup_graphPower_two_eq_top`,
  `SimpleGraph.strongCliqueIndex_cycleFiveBlowup_nat`,
  `SimpleGraph.strongCliqueIndex_cycleFiveBlowup`,
  `SimpleGraph.five_mul_sq_add_one_le_edgeDegDiamNum_two`,
  `SimpleGraph.edgeDegDiamNum_one`, `SimpleGraph.edgeDegDiamNum_zero`,
  `SimpleGraph.exists_bipartite_isStrongClique_gt_of_lt_quarter`,
  `SimpleGraph.exists_graph_edgeSet_gt_five_quarters_maxDegree_sq`,
  `SimpleGraph.exists_lineGraph_graphPower_zero_cliqueNum_lt_edgeSet`.
-/

public section

namespace SimpleGraph

/-! ### 1. Extremal Pillars on Strong Cliques and Line-Graph Powers -/

section Pillars

/-- **Faron–Postle conditional Ore-degree reduction for strong cliques**
(M. Faron and L. Postle, "On the clique number of the square of a line graph and its relation to
maximum degree of the line graph", *J. Graph Theory* 92 (2019), no. 3, 261–274, Theorem 1.7): let
$H \le G$ be a strong clique in a finite simple graph $G$, and let
$\beta \in [\frac{1}{4}, \frac{1}{3}]$. If every bipartite subgraph $H' \le H$ with
$|E(H')| < |E(H)|$ satisfies $|E(H')| \le \beta \, \sigma_{G[V(H')]}(H')^2$, then
$|E(H)| \le \frac{1 + \beta}{4} \sigma_G(H)^2$. -/
theorem faron_postle_strongClique_oreDegree_reduction
    {V : Type*} [Finite V] (G : SimpleGraph V) (H : G.Subgraph)
    (hH : H.IsStrongClique) {β : ℝ} (hβ_lo : (1 / 4 : ℝ) ≤ β) (hβ_hi : β ≤ 1 / 3)
    (hbip : ∀ H' : G.Subgraph, H' ≤ H → H'.coe.IsBipartite →
      H'.edgeSet.ncard < H.edgeSet.ncard →
        (H'.edgeSet.ncard : ℝ) ≤ β * (H'.toInducedSubgraph.oreDegree : ℝ) ^ 2) :
    (H.edgeSet.ncard : ℝ) ≤ ((1 + β) / 4) * (H.oreDegree : ℝ) ^ 2 :=
  Subgraph.IsStrongClique.ncard_edgeSet_le_of_bipartite_oreDegree
    (G := G) (H := H) hH hβ_lo hβ_hi hbip

/-- **Chung–Gyárfás–Tuza–Trotter bound on graphs with complete line-graph square**
(F. R. K. Chung, A. Gyárfás, Z. Tuza, and W. T. Trotter, "The maximum number of edges in
$2K_2$-free graphs of bounded degree", *Discrete Math.* 81 (1990), no. 2, 129–135, Theorem 1):
every finite simple graph $G$ whose line-graph square is complete ($L(G)^{(2)} = \top$,
equivalently $G$ is $2K_2$-free) satisfies $|E(G)| \le \frac{5}{4} \Delta(G)^2$. -/
theorem chung_gyarfas_tuza_trotter_lineGraph_square_top
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcomp : G.lineGraph.graphPower 2 = ⊤) :
    (G.edgeSet.ncard : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  have h16 : (16 : ℝ) * (G.edgeSet.ncard : ℝ) ≤
      5 * ((⊤ : G.Subgraph).oreDegree : ℝ) ^ 2 := by
    exact_mod_cast sixteen_mul_ncard_edgeSet_le_five_mul_oreDegree_sq_of_lineGraph_square_top
      G hcomp
  have hore : ((⊤ : G.Subgraph).oreDegree : ℝ) ≤ 2 * (G.maxDegree : ℝ) := by
    exact_mod_cast Subgraph.oreDegree_le_two_mul_maxDegree G (⊤ : G.Subgraph)
  have hsq : ((⊤ : G.Subgraph).oreDegree : ℝ) ^ 2 ≤ (2 * (G.maxDegree : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (⊤ : G.Subgraph).oreDegree,
      Nat.cast_nonneg (α := ℝ) G.maxDegree]) hore
  linarith

/-- **Cambie–Cames van Batenburg–de Joannis de Verclos–Kang distance-$t$ line-graph clique bound**
(S. Cambie, W. Cames van Batenburg, R. de Joannis de Verclos, and R. J. Kang, "Maximizing line
subgraphs of diameter at most $t$", *SIAM J. Discrete Math.* 36 (2022), no. 2, 939–950,
Theorem 1.3): for every integer $t \ge 1$ and every finite simple graph $G$, the clique number of
the $t$-th distance power of $L(G)$ satisfies $\omega(L(G)^{(t)}) \le \frac{3}{2} \Delta(G)^t$. -/
theorem cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    ((G.lineGraph.graphPower t).cliqueNum : ℝ) ≤ (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ t := by
  have h2 : (2 : ℝ) * ((G.lineGraph.graphPower t).cliqueNum : ℝ) ≤
      3 * (G.maxDegree : ℝ) ^ t := by
    exact_mod_cast two_mul_cliqueNum_lineGraph_graphPower_le G ht
  linarith

end Pillars

/-! ### 2. Faron–Postle Reduction Corollaries and the $\frac{4}{3} \Delta(G)^2$ Bound -/

section FaronPostleCorollaries

private def comapEquivGraphPillar {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) :
    SimpleGraph β where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl (e.symm x) h⟩

private def comapEquivIsoPillar {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) :
    G ≃g comapEquivGraphPillar e G where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
    simp

private def mapIsoSubgraphPillar {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (H : G.Subgraph) : G'.Subgraph where
  verts := f '' H.verts
  Adj x y := H.Adj (f.symm x) (f.symm y)
  adj_sub h := by simpa using f.map_rel_iff.mpr (H.adj_sub h)
  edge_vert h := ⟨f.symm _, H.edge_vert h, f.apply_symm_apply _⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

private def mapIsoSubgraphCoeIsoPillar {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (H : G.Subgraph) : H.coe ≃g (mapIsoSubgraphPillar f H).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨f.symm y.1, by
        rcases y.2 with ⟨x, hx, hfx⟩
        simpa [← hfx] using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  map_rel_iff' := by
    intro x y
    change H.Adj (f.symm (f x.1)) (f.symm (f y.1)) ↔ H.Adj x.1 y.1
    simp

private lemma natCard_neighborSet_congr_pillar {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} (f : G ≃g H) (v : α) :
    Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (f v)) :=
  Nat.card_congr
    { toFun := fun w ↦ ⟨f w.1, f.map_rel_iff.mpr w.2⟩
      invFun := fun w ↦ ⟨f.symm w.1, by simpa using f.symm.map_rel_iff.mpr w.2⟩
      left_inv := fun w ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp }

private lemma mapIsoSubgraphPillar_ncard_edgeSet {α β : Type*} {G : SimpleGraph α}
    {G' : SimpleGraph β} (f : G ≃g G') (H : G.Subgraph) :
    (mapIsoSubgraphPillar f H).edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map f '' H.edgeSet = (mapIsoSubgraphPillar f H).edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        change H.Adj (f.symm (f u)) (f.symm (f v))
        simpa using Subgraph.mem_edgeSet.mp he'
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨s(f.symm x, f.symm y), Subgraph.mem_edgeSet.mpr he, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

private lemma mapIsoSubgraphPillar_isStrongClique {α β : Type*} {G : SimpleGraph α}
    {G' : SimpleGraph β} (f : G ≃g G') {H : G.Subgraph} (hH : H.IsStrongClique) :
    (mapIsoSubgraphPillar f H).IsStrongClique := by
  refine Subgraph.isStrongClique_of_adj fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ ?_
  rcases hH.eq_or_adj_of_adj h₁ h₂ with h | h | h | h | h | h | h | h
  · exact Or.inl (f.symm.injective h)
  · exact Or.inr (Or.inl (f.symm.injective h))
  · exact Or.inr (Or.inr (Or.inl (f.symm.injective h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (f.symm.injective h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using f.map_rel_iff.mpr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using f.map_rel_iff.mpr h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by simpa using f.map_rel_iff.mpr h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by simpa using f.map_rel_iff.mpr h)))))))

private lemma mapIsoSubgraphPillar_oreDegree {α β : Type*} [Finite α] [Finite β]
    {G : SimpleGraph α} {G' : SimpleGraph β} (f : G ≃g G') (H : G.Subgraph) :
    (mapIsoSubgraphPillar f H).oreDegree = H.oreDegree := by
  refine le_antisymm ?_ ?_
  · rw [Subgraph.oreDegree_le_iff]
    intro x y hxy
    have hx : Nat.card (G'.neighborSet x) = Nat.card (G.neighborSet (f.symm x)) := by
      simpa using (natCard_neighborSet_congr_pillar f (f.symm x)).symm
    have hy : Nat.card (G'.neighborSet y) = Nat.card (G.neighborSet (f.symm y)) := by
      simpa using (natCard_neighborSet_congr_pillar f (f.symm y)).symm
    rw [hx, hy]
    exact H.le_oreDegree_of_adj hxy
  · rw [Subgraph.oreDegree_le_iff]
    intro u v huv
    have hxy : (mapIsoSubgraphPillar f H).Adj (f u) (f v) := by
      change H.Adj (f.symm (f u)) (f.symm (f v))
      simpa using huv
    rw [natCard_neighborSet_congr_pillar f u, natCard_neighborSet_congr_pillar f v]
    exact (mapIsoSubgraphPillar f H).le_oreDegree_of_adj hxy

private lemma lift_bipartite_oreDegree_bound {β : ℝ}
    (hbip : ∀ (n : ℕ) (G₀ : SimpleGraph (Fin n)) (H₀ : G₀.Subgraph),
      H₀.coe.IsBipartite → H₀.IsStrongClique →
        (H₀.edgeSet.ncard : ℝ) ≤ β * (H₀.oreDegree : ℝ) ^ 2)
    {W : Type*} [Finite W] (G' : SimpleGraph W) (H' : G'.Subgraph)
    (hB : H'.coe.IsBipartite) (hS : H'.IsStrongClique) :
    (H'.edgeSet.ncard : ℝ) ≤ β * (H'.oreDegree : ℝ) ^ 2 := by
  cases nonempty_fintype W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let iso := comapEquivIsoPillar e G'
  have hB' : (mapIsoSubgraphPillar iso H').coe.IsBipartite :=
    hB.of_hom (mapIsoSubgraphCoeIsoPillar iso H').symm.toHom
  have hS' : (mapIsoSubgraphPillar iso H').IsStrongClique :=
    mapIsoSubgraphPillar_isStrongClique iso hS
  rw [← mapIsoSubgraphPillar_ncard_edgeSet iso H', ← mapIsoSubgraphPillar_oreDegree iso H']
  exact hbip (Fintype.card W) (comapEquivGraphPillar e G') (mapIsoSubgraphPillar iso H') hB' hS'

/-- **General $(1 + \beta) \Delta(G)^2$ strong clique reduction**: if $\beta \in [\frac{1}{4},
\frac{1}{3}]$ and every bipartite strong clique $H_0 \le G_0$ on `Fin n` satisfies
$|E(H_0)| \le \beta \, \sigma_{G_0}(H_0)^2$, then every finite simple graph $G$ satisfies
$\omega_s(G) \le (1 + \beta) \Delta(G)^2$. -/
theorem strongCliqueIndex_le_of_bipartite_oreDegree_bound {β : ℝ}
    (hβ_lo : (1 / 4 : ℝ) ≤ β) (hβ_hi : β ≤ 1 / 3)
    (hbip : ∀ (n : ℕ) (G₀ : SimpleGraph (Fin n)) (H₀ : G₀.Subgraph),
      H₀.coe.IsBipartite → H₀.IsStrongClique →
        (H₀.edgeSet.ncard : ℝ) ≤ β * (H₀.oreDegree : ℝ) ^ 2)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (1 + β) * (G.maxDegree : ℝ) ^ 2 := by
  obtain ⟨H, hH, hcard⟩ := G.exists_isStrongClique_ncard_edgeSet_eq
  rw [← hcard]
  have hred : (H.edgeSet.ncard : ℝ) ≤ ((1 + β) / 4) * (H.oreDegree : ℝ) ^ 2 := by
    refine faron_postle_strongClique_oreDegree_reduction G H hH hβ_lo hβ_hi ?_
    intro H' hle hB _
    have hS' : H'.toInducedSubgraph.IsStrongClique := (hH.mono hle).toInducedSubgraph
    have hB' : H'.toInducedSubgraph.coe.IsBipartite :=
      (Subgraph.isBipartite_coe_toInducedSubgraph H').mpr hB
    simpa only [Subgraph.ncard_edgeSet_toInducedSubgraph] using
      lift_bipartite_oreDegree_bound hbip (G.induce H'.verts) H'.toInducedSubgraph hB' hS'
  have hore : (H.oreDegree : ℝ) ≤ 2 * (G.maxDegree : ℝ) := by
    exact_mod_cast Subgraph.oreDegree_le_two_mul_maxDegree G H
  have hpos : (0 : ℝ) ≤ (1 + β) / 4 := by linarith
  have hsq : (H.oreDegree : ℝ) ^ 2 ≤ (2 * (G.maxDegree : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) H.oreDegree,
      Nat.cast_nonneg (α := ℝ) G.maxDegree]) hore
  calc
    (H.edgeSet.ncard : ℝ) ≤ ((1 + β) / 4) * (H.oreDegree : ℝ) ^ 2 := hred
    _ ≤ ((1 + β) / 4) * (2 * (G.maxDegree : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hpos
    _ = (1 + β) * (G.maxDegree : ℝ) ^ 2 := by ring

/-- **Faron–Postle conjecture implication**: the Faron–Postle bipartite strong clique conjecture
($\beta = \frac{1}{4}$) implies the strong clique conjecture
$\omega_s(G) \le \frac{5}{4} \Delta(G)^2$. -/
theorem FaronPostleBipartiteConjecture.strongCliqueConjecture
    (h : FaronPostleBipartiteConjecture) : StrongCliqueConjecture := by
  rw [strongCliqueConjecture_iff]
  rw [faronPostleBipartiteConjecture_iff] at h
  intro n G _
  have hle := strongCliqueIndex_le_of_bipartite_oreDegree_bound
    (β := 1 / 4) le_rfl (by norm_num) h G
  linarith

/-- **Faron–Postle inductive $\frac{1}{3} \sigma_G(H)^2$ Ore-degree bound**: every strong clique
subgraph $H \le G$ of a finite simple graph $G$ satisfies
$|E(H)| \le \frac{1}{3} \sigma_G(H)^2$. -/
theorem strongClique_ncard_edgeSet_le_one_third_oreDegree_sq.{u}
    {V : Type u} [Finite V] (G : SimpleGraph V) (H : G.Subgraph) (hH : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ (1 / 3 : ℝ) * (H.oreDegree : ℝ) ^ 2 := by
  suffices hind : ∀ (m : ℕ) {W : Type u} [Finite W] (G₀ : SimpleGraph W) (H₀ : G₀.Subgraph),
      H₀.IsStrongClique → H₀.edgeSet.ncard = m →
        (H₀.edgeSet.ncard : ℝ) ≤ (1 / 3 : ℝ) * (H₀.oreDegree : ℝ) ^ 2 from
    hind H.edgeSet.ncard G H hH rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ G₀ H₀ hH₀ hm
    have hred := faron_postle_strongClique_oreDegree_reduction G₀ H₀ hH₀
      (β := 1 / 3) (by norm_num) le_rfl (fun H' hle _ hlt ↦ by
        have hlt_m : H'.toInducedSubgraph.edgeSet.ncard < m := by
          simpa only [Subgraph.ncard_edgeSet_toInducedSubgraph, hm] using hlt
        simpa only [Subgraph.ncard_edgeSet_toInducedSubgraph] using
          ih H'.toInducedSubgraph.edgeSet.ncard hlt_m (G₀.induce H'.verts)
            H'.toInducedSubgraph (hH₀.mono hle).toInducedSubgraph rfl)
    linarith

/-- Specialization of `SimpleGraph.strongClique_ncard_edgeSet_le_one_third_oreDegree_sq` to
bipartite strong clique subgraphs ($\beta = \frac{1}{3}$ case of Faron–Postle's bipartite
hypothesis). -/
theorem strongClique_bipartite_le_one_third_oreDegree_sq
    {V : Type*} [Finite V] (G : SimpleGraph V) (H : G.Subgraph)
    (_hbip : H.coe.IsBipartite) (hH : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ (1 / 3 : ℝ) * (H.oreDegree : ℝ) ^ 2 :=
  strongClique_ncard_edgeSet_le_one_third_oreDegree_sq G H hH

/-- **Faron–Postle $\frac{4}{3} \Delta(G)^2$ strong clique bound** (*J. Graph Theory* 92 (2019),
Theorem 1.6): every finite simple graph $G$ satisfies
$\omega_s(G) \le \frac{4}{3} \Delta(G)^2$. -/
theorem faron_postle_strongCliqueIndex_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (4 / 3 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  have hle := strongCliqueIndex_le_of_bipartite_oreDegree_bound
    (β := 1 / 3) (by norm_num) le_rfl
    (fun _ G₀ H₀ hbip hsc ↦ strongClique_bipartite_le_one_third_oreDegree_sq G₀ H₀ hbip hsc) G
  linarith

end FaronPostleCorollaries

/-! ### 3. The Balanced Pentagonal Blowup Family $C_5^{(t)}$ -/

section CycleFiveBlowup

/-- The balanced blowup $C_5^{(t)}$ of the $5$-cycle on vertex set $\mathrm{Fin}\;5 \times
\mathrm{Fin}\;t$, obtained by replacing each vertex of $C_5$ with an independent fiber of size $t$
and each edge of $C_5$ with a complete bipartite graph $K_{t, t}$. -/
def cycleFiveBlowup (t : ℕ) : SimpleGraph (Fin 5 × Fin t) where
  Adj u v := (cycleGraph 5).Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ (cycleGraph 5).loopless.irrefl u.1 h⟩

/-- Definitional unfolding of `SimpleGraph.cycleFiveBlowup`. -/
theorem cycleFiveBlowup_def (t : ℕ) :
    cycleFiveBlowup t =
      { Adj := fun u v ↦ (cycleGraph 5).Adj u.1 v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ (cycleGraph 5).loopless.irrefl u.1 h⟩ } := by
  rfl

@[simp, grind =]
theorem cycleFiveBlowup_adj {t : ℕ} {u v : Fin 5 × Fin t} :
    (cycleFiveBlowup t).Adj u v ↔ (cycleGraph 5).Adj u.1 v.1 := Iff.rfl

/-- Canonical decidable adjacency instance on `SimpleGraph.cycleFiveBlowup`. -/
instance instDecidableRelCycleFiveBlowupAdj (t : ℕ) :
    DecidableRel (cycleFiveBlowup t).Adj := fun u v ↦
  decidable_of_iff' ((cycleGraph 5).Adj u.1 v.1) cycleFiveBlowup_adj

private lemma card_neighborFinset_cycleGraph_five (i : Fin 5) :
    ((cycleGraph 5).neighborFinset i).card = 2 := by
  fin_cases i <;> decide

private lemma cycleGraph_five_common_or_connecting (i₁ j₁ i₂ j₂ : Fin 5)
    (h₁ : (cycleGraph 5).Adj i₁ j₁) (h₂ : (cycleGraph 5).Adj i₂ j₂) :
    i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ ∨
      (cycleGraph 5).Adj i₁ i₂ ∨ (cycleGraph 5).Adj i₁ j₂ ∨
      (cycleGraph 5).Adj j₁ i₂ ∨ (cycleGraph 5).Adj j₁ j₂ := by
  revert h₁ h₂
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide

/-- For every $t \in \mathbb{N}$, the blowup $C_5^{(t)}$ is $(2t)$-regular. -/
theorem cycleFiveBlowup_isRegularOfDegree (t : ℕ) :
    (cycleFiveBlowup t).IsRegularOfDegree (2 * t) := by
  intro u
  have hset : (cycleFiveBlowup t).neighborFinset u =
      ((cycleGraph 5).neighborFinset u.1) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext v
    simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_product,
    card_neighborFinset_cycleGraph_five u.1, Finset.card_univ, Fintype.card_fin]

/-- The maximum degree of $C_5^{(t)}$ is $2t$ for all $t \in \mathbb{N}$. -/
@[simp]
theorem maxDegree_cycleFiveBlowup (t : ℕ) :
    (cycleFiveBlowup t).maxDegree = 2 * t := by
  cases t with
  | zero =>
    exact Nat.eq_zero_of_le_zero
      ((cycleFiveBlowup 0).maxDegree_le_of_forall_degree_le 0 fun u ↦ Fin.elim0 u.2)
  | succ k =>
    have hNonempty : Nonempty (Fin 5 × Fin (k + 1)) := ⟨(0, 0)⟩
    exact (cycleFiveBlowup_isRegularOfDegree (k + 1)).maxDegree_eq

/-- The blowup $C_5^{(t)}$ has $5 t^2$ edges for all $t \in \mathbb{N}$. -/
@[simp]
theorem ncard_edgeSet_cycleFiveBlowup (t : ℕ) :
    (cycleFiveBlowup t).edgeSet.ncard = 5 * t ^ 2 := by
  have hsum : ∑ v : Fin 5 × Fin t, (cycleFiveBlowup t).degree v =
      2 * (cycleFiveBlowup t).edgeFinset.card :=
    (cycleFiveBlowup t).sum_degrees_eq_twice_card_edges
  have hreg : ∀ v : Fin 5 × Fin t, (cycleFiveBlowup t).degree v = 2 * t :=
    cycleFiveBlowup_isRegularOfDegree t
  have hlhs : ∑ v : Fin 5 × Fin t, (cycleFiveBlowup t).degree v = (5 * t) * (2 * t) := by
    simp [hreg, Fintype.card_prod]
  have hcard : (cycleFiveBlowup t).edgeFinset.card = 5 * t ^ 2 := by
    rw [hlhs] at hsum
    nlinarith
  rw [← (cycleFiveBlowup t).coe_edgeFinset, Set.ncard_coe_finset, hcard]

/-- The square $L(C_5^{(t)})^{(2)}$ of the line graph of $C_5^{(t)}$ is complete for every
$t \in \mathbb{N}$. -/
theorem lineGraph_cycleFiveBlowup_graphPower_two_eq_top (t : ℕ) :
    (cycleFiveBlowup t).lineGraph.graphPower 2 = ⊤ := by
  have htop : (⊤ : (cycleFiveBlowup t).Subgraph).IsStrongClique := by
    refine Subgraph.isStrongClique_of_adj fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
    rw [Subgraph.top_adj, cycleFiveBlowup_adj] at h₁ h₂
    rcases cycleGraph_five_common_or_connecting u₁.1 v₁.1 u₂.1 v₂.1 h₁ h₂ with
      h | h | h | h | h | h | h | h
    · by_cases hb : u₁.2 = u₂.2
      · exact Or.inl (Prod.ext h hb)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (cycleFiveBlowup_adj.mpr (h ▸ h₂)))))))
    · by_cases hb : u₁.2 = v₂.2
      · exact Or.inr (Or.inl (Prod.ext h hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (cycleFiveBlowup_adj.mpr (h ▸ h₂.symm))))))
    · by_cases hb : v₁.2 = u₂.2
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (cycleFiveBlowup_adj.mpr (h ▸ h₂))))))))
    · by_cases hb : v₁.2 = v₂.2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext h hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (cycleFiveBlowup_adj.mpr (h ▸ h₂.symm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cycleFiveBlowup_adj.mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cycleFiveBlowup_adj.mpr h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (cycleFiveBlowup_adj.mpr h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (cycleFiveBlowup_adj.mpr h)))))))
  ext e₁ e₂
  simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
  intro _
  exact Subgraph.isStrongClique_iff_edist.mp htop e₁ e₂
    (by simp [Subgraph.edgeSet_top, e₁.2]) (by simp [Subgraph.edgeSet_top, e₂.2])

/-- Exact natural-number strong clique index of $C_5^{(t)}$: $\omega_s(C_5^{(t)}) = 5 t^2$. -/
@[simp]
theorem strongCliqueIndex_cycleFiveBlowup_nat (t : ℕ) :
    (cycleFiveBlowup t).strongCliqueIndex = 5 * t ^ 2 := by
  rw [strongCliqueIndex_def, lineGraph_cycleFiveBlowup_graphPower_two_eq_top, cliqueNum_top,
    Nat.card_coe_set_eq, ncard_edgeSet_cycleFiveBlowup]

/-- Tightness of the $\frac{5}{4} \Delta^2$ bound on $C_5^{(t)}$: for every $t \in \mathbb{N}$,
$\omega_s(C_5^{(t)}) = \frac{5}{4} \Delta(C_5^{(t)})^2$. -/
theorem strongCliqueIndex_cycleFiveBlowup (t : ℕ) :
    ((cycleFiveBlowup t).strongCliqueIndex : ℝ) =
      (5 / 4 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 := by
  rw [strongCliqueIndex_cycleFiveBlowup_nat, maxDegree_cycleFiveBlowup]
  push_cast
  ring

/-- Lower bound $5 t^2 + 1 \le h_2(2t)$ witnessed by $C_5^{(t)}$. -/
theorem five_mul_sq_add_one_le_edgeDegDiamNum_two (t : ℕ) :
    5 * t ^ 2 + 1 ≤ edgeDegDiamNum 2 (2 * t) := by
  have hle := ncard_edgeSet_add_one_le_edgeDegDiamNum (cycleFiveBlowup t)
    (t := 2) (Δ := 2 * t) (maxDegree_cycleFiveBlowup t).le
    (lineGraph_cycleFiveBlowup_graphPower_two_eq_top t)
  simpa only [ncard_edgeSet_cycleFiveBlowup] using hle

end CycleFiveBlowup

/-! ### 4. Edge Degree-Diameter Corollaries -/

section EdgeDegDiamCorollaries

/-- **Chung–Gyárfás–Tuza–Trotter upper bound on $h_2(\Delta)$**: for every $\Delta \in \mathbb{N}$,
$h_2(\Delta) \le \frac{5}{4} \Delta^2 + 1$. -/
theorem edgeDegDiamNum_two_le (Δ : ℕ) :
    (edgeDegDiamNum 2 Δ : ℝ) ≤ (5 / 4 : ℝ) * (Δ : ℝ) ^ 2 + 1 := by
  classical
  have hmem : sSup (edgeDegDiamSet 2 Δ) ∈ edgeDegDiamSet 2 Δ :=
    Nat.sSup_mem ⟨0, zero_mem_edgeDegDiamSet 2 Δ⟩ (bddAbove_edgeDegDiamSet 2 Δ)
  obtain ⟨n, G, hdeg, hcomp, hcard⟩ := mem_edgeDegDiamSet_iff.mp hmem
  have hmax : G.maxDegree ≤ Δ := by
    refine G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  have hcgtt := chung_gyarfas_tuza_trotter_lineGraph_square_top G hcomp
  have hsq : (G.maxDegree : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) G.maxDegree,
      Nat.cast_nonneg (α := ℝ) Δ]) (Nat.cast_le.mpr hmax)
  rw [edgeDegDiamNum_def, ← hcard]
  push_cast
  nlinarith

/-- **Exact even-degree evaluation of $h_2(2t)$**: combining $C_5^{(t)}$ with the
Chung–Gyárfás–Tuza–Trotter bound yields $h_2(2t) = 5 t^2 + 1$ for every $t \in \mathbb{N}$. -/
theorem edgeDegDiamNum_two_two_mul (t : ℕ) :
    edgeDegDiamNum 2 (2 * t) = 5 * t ^ 2 + 1 := by
  have hlo : 5 * t ^ 2 + 1 ≤ edgeDegDiamNum 2 (2 * t) :=
    five_mul_sq_add_one_le_edgeDegDiamNum_two t
  have hhi_real : (edgeDegDiamNum 2 (2 * t) : ℝ) ≤ ((5 * t ^ 2 + 1 : ℕ) : ℝ) := by
    calc
      (edgeDegDiamNum 2 (2 * t) : ℝ) ≤ (5 / 4 : ℝ) * ((2 * t : ℕ) : ℝ) ^ 2 + 1 :=
        edgeDegDiamNum_two_le (2 * t)
      _ = ((5 * t ^ 2 + 1 : ℕ) : ℝ) := by
        push_cast
        ring
  exact le_antisymm (Nat.cast_le.mp hhi_real) hlo

/-- **Cambie–Cames van Batenburg–de Joannis de Verclos–Kang upper bound on $h_t(\Delta)$**: for
every integer $t \ge 1$ and every $\Delta \in \mathbb{N}$,
$h_t(\Delta) \le \frac{3}{2} \Delta^t + 1$. -/
theorem edgeDegDiamNum_le_three_halves_pow_add_one {t : ℕ} (ht : 1 ≤ t) (Δ : ℕ) :
    (edgeDegDiamNum t Δ : ℝ) ≤ (3 / 2 : ℝ) * (Δ : ℝ) ^ t + 1 := by
  classical
  have hmem : sSup (edgeDegDiamSet t Δ) ∈ edgeDegDiamSet t Δ :=
    Nat.sSup_mem ⟨0, zero_mem_edgeDegDiamSet t Δ⟩ (bddAbove_edgeDegDiamSet t Δ)
  obtain ⟨n, G, hdeg, hcomp, hcard⟩ := mem_edgeDegDiamSet_iff.mp hmem
  have hmax : G.maxDegree ≤ Δ := by
    refine G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  have hclq_eq : (G.lineGraph.graphPower t).cliqueNum = G.edgeSet.ncard := by
    rw [hcomp, cliqueNum_top, Nat.card_coe_set_eq]
  have hcbvk := cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le G ht
  rw [hclq_eq] at hcbvk
  have hpow : (G.maxDegree : ℝ) ^ t ≤ (Δ : ℝ) ^ t :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmax) t
  rw [edgeDegDiamNum_def, ← hcard]
  push_cast
  nlinarith

end EdgeDegDiamCorollaries

/-! ### 5. Exact $t = 1$ Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

private def starFinGraph (Δ : ℕ) : SimpleGraph (Fin (Δ + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro u (⟨h, hn⟩ | ⟨h, hn⟩) <;> exact hn h⟩

private instance instDecidableRelStarFinGraphAdj (Δ : ℕ) :
    DecidableRel (starFinGraph Δ).Adj := fun u v ↦
  decidable_of_iff' ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)) Iff.rfl

private lemma starFinGraph_degree_zero (Δ : ℕ) :
    (starFinGraph Δ).degree 0 = Δ := by
  have hset : (starFinGraph Δ).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    rw [mem_neighborFinset]
    change ((0 : Fin (Δ + 1)) = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ (0 : Fin (Δ + 1)) ≠ 0) ↔
      v ∈ Finset.univ.erase 0
    simp
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma starFinGraph_degree_le (Δ : ℕ) (v : Fin (Δ + 1)) :
    (starFinGraph Δ).degree v ≤ Δ := by
  by_cases hv : v = 0
  · subst hv
    exact (starFinGraph_degree_zero Δ).le
  · have hsub : (starFinGraph Δ).neighborFinset v ⊆ {0} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases hw with ⟨h1, _⟩ | ⟨hw0, _⟩
      · exact False.elim (hv h1)
      · exact Finset.mem_singleton.mpr hw0
    have hle1 : (starFinGraph Δ).degree v ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hpos : 1 ≤ Δ := by
      have hvlt := v.isLt
      have hvne : v.val ≠ 0 := Fin.val_ne_of_ne hv
      omega
    exact hle1.trans hpos

private lemma starFinGraph_ncard_edgeSet (Δ : ℕ) :
    (starFinGraph Δ).edgeSet.ncard = Δ := by
  have hinc : (starFinGraph Δ).edgeFinset = (starFinGraph Δ).incidenceFinset 0 := by
    ext e
    rw [mem_edgeFinset, mem_incidenceFinset]
    refine ⟨fun he ↦ ⟨he, ?_⟩, fun h ↦ h.1⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Sym2.mem_mk_left 0 v
      · exact Sym2.mem_mk_right u 0
  rw [← (starFinGraph Δ).coe_edgeFinset, Set.ncard_coe_finset, hinc,
    card_incidenceFinset_eq_degree, starFinGraph_degree_zero]

private lemma starFinGraph_lineGraph_graphPower_one_eq_top (Δ : ℕ) :
    (starFinGraph Δ).lineGraph.graphPower 1 = ⊤ := by
  rw [graphPower_one]
  ext e₁ e₂
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  have hmem : ∀ e : (starFinGraph Δ).edgeSet, (0 : Fin (Δ + 1)) ∈ (e : Sym2 (Fin (Δ + 1))) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Sym2.mem_mk_left 0 v
      · exact Sym2.mem_mk_right u 0
  exact lineGraph_adj_iff_exists.mpr ⟨hne, 0, hmem e₁, hmem e₂⟩

/-- **Exact $t = 1$ edge degree-diameter formula** (under standard Lean axioms): for every
$\Delta \in \mathbb{N}$ with $\Delta \ne 2$, $h_1(\Delta) = \Delta + 1$, whereas at $\Delta = 2$
the triangle $K_3$ attains $3$ pairwise incident edges so $h_1(2) = 4$. -/
theorem edgeDegDiamNum_one (Δ : ℕ) :
    edgeDegDiamNum 1 Δ = if Δ = 2 then 4 else Δ + 1 := by
  classical
  have hstar_le : Δ + 1 ≤ edgeDegDiamNum 1 Δ := by
    have hmax : (starFinGraph Δ).maxDegree ≤ Δ :=
      (starFinGraph Δ).maxDegree_le_of_forall_degree_le Δ (starFinGraph_degree_le Δ)
    have hle := ncard_edgeSet_add_one_le_edgeDegDiamNum (starFinGraph Δ)
      (t := 1) (Δ := Δ) hmax (starFinGraph_lineGraph_graphPower_one_eq_top Δ)
    simpa only [starFinGraph_ncard_edgeSet] using hle
  split_ifs with hΔ2
  · subst hΔ2
    refine le_antisymm ?_ ?_
    · rw [edgeDegDiamNum_def]
      refine Nat.add_le_add_right (csSup_le ⟨0, zero_mem_edgeDegDiamSet 1 2⟩ ?_) 1
      intro m hm
      obtain ⟨n, G, hdeg, hcomp, rfl⟩ := mem_edgeDegDiamSet_iff.mp hm
      have hmax : G.maxDegree ≤ 2 := by
        refine G.maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_
        rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
        exact hdeg v
      have hclq : G.lineGraph.cliqueNum = G.edgeSet.ncard := by
        rw [graphPower_one] at hcomp
        rw [hcomp, cliqueNum_top, Nat.card_coe_set_eq]
      have h32 := G.cliqueNum_lineGraph_le_three_halves_maxDegree
      rw [hclq] at h32
      have hmaxR : (G.maxDegree : ℝ) ≤ 2 := by exact_mod_cast hmax
      have hmR : (G.edgeSet.ncard : ℝ) ≤ 3 := by linarith
      exact_mod_cast hmR
    · let K3 : SimpleGraph (Fin 3) := ⊤
      have hmax : K3.maxDegree ≤ 2 := by decide
      have hcomp : K3.lineGraph.graphPower 1 = ⊤ := by
        rw [graphPower_one]
        ext e₁ e₂
        simp only [top_adj]
        refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
        rcases e₁ with ⟨e₁, he₁⟩
        rcases e₂ with ⟨e₂, he₂⟩
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have hshare : ∃ w : Fin 3, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂) := by
              have hne₁ : u₁ ≠ v₁ := (K3.mem_edgeSet).mp he₁
              have hne₂ : u₂ ≠ v₂ := (K3.mem_edgeSet).mp he₂
              revert hne₁ hne₂
              fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> decide
            obtain ⟨w, hw₁, hw₂⟩ := hshare
            exact lineGraph_adj_iff_exists.mpr ⟨hne, w, hw₁, hw₂⟩
      have hcard : K3.edgeSet.ncard = 3 := by
        rw [← K3.coe_edgeFinset, Set.ncard_coe_finset]
        decide
      have hle := ncard_edgeSet_add_one_le_edgeDegDiamNum K3 (t := 1) (Δ := 2) hmax hcomp
      omega
  · refine le_antisymm ?_ hstar_le
    rw [edgeDegDiamNum_def]
    refine Nat.add_le_add_right (csSup_le ⟨0, zero_mem_edgeDegDiamSet 1 Δ⟩ ?_) 1
    intro m hm
    obtain ⟨n, G, hdeg, hcomp, rfl⟩ := mem_edgeDegDiamSet_iff.mp hm
    rw [graphPower_one] at hcomp
    have hmax : G.maxDegree ≤ Δ := by
      refine G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
      rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact hdeg v
    rcases lt_or_ge G.edgeSet.ncard 2 with hlt | hge
    · rcases Nat.eq_zero_or_pos Δ with rfl | hpos
      · have hemp : G.edgeSet = ∅ := by
          ext e
          simp only [Set.mem_empty_iff_false, iff_false]
          intro he
          induction e using Sym2.ind with
          | _ u v =>
            have hu := hdeg u
            have h1 : 1 ≤ Nat.card (G.neighborSet u) :=
              @Nat.card_pos (G.neighborSet u) ⟨⟨v, (G.mem_edgeSet).mp he⟩⟩ _
            omega
        simp [hemp]
      · omega
    · let s : Finset G.edgeSet := Finset.univ
      have hcard_s : s.card = G.edgeSet.ncard := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hclq : G.lineGraph.IsClique (s : Set G.edgeSet) := by
        rw [hcomp]
        intro a _ b _ hne
        exact hne
      obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ := Finset.one_lt_card.mp (hcard_s ▸ hge)
      obtain ⟨_, u, hu₁, hu₂⟩ := lineGraph_adj_iff_exists.mp (hclq he₁ he₂ hne₁₂)
      by_cases hstar : ∀ e ∈ s, u ∈ (e : Sym2 (Fin n))
      · have hinj : s.card ≤ (G.incidenceFinset u).card := by
          refine Finset.card_le_card_of_injOn (fun e ↦ (e : Sym2 (Fin n)))
            (fun e hes ↦ G.mem_incidenceFinset.mpr ⟨e.2, hstar e hes⟩) ?_
          intro a _ b _ hab
          exact Subtype.ext hab
        rw [← hcard_s]
        exact hinj.trans ((G.card_incidenceFinset_eq_degree u).trans_le
          ((G.degree_le_maxDegree u).trans hmax))
      · push Not at hstar
        obtain ⟨e₃, he₃, hu₃⟩ := hstar
        rcases lt_or_ge Δ 3 with hlt3 | hge3
        · interval_cases Δ
          · exfalso
            rcases e₁ with ⟨e₁, he₁G⟩
            induction e₁ using Sym2.ind with
            | _ a b =>
              have h1 : 1 ≤ Nat.card (G.neighborSet a) :=
                @Nat.card_pos (G.neighborSet a) ⟨⟨b, (G.mem_edgeSet).mp he₁G⟩⟩ _
              have ha := hdeg a
              omega
          · exfalso
            obtain ⟨v, huv_ne, he₁_eq⟩ : ∃ v, u ≠ v ∧ (e₁ : Sym2 (Fin n)) = s(u, v) := by
              obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu₁
              refine ⟨v, ?_, hv⟩
              rintro rfl
              exact G.not_isDiag_of_mem_edgeSet e₁.2 (hv ▸ Sym2.mk_isDiag_iff.mpr rfl)
            obtain ⟨w, huw_ne, he₂_eq⟩ : ∃ w, u ≠ w ∧ (e₂ : Sym2 (Fin n)) = s(u, w) := by
              obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu₂
              refine ⟨w, ?_, hw⟩
              rintro rfl
              exact G.not_isDiag_of_mem_edgeSet e₂.2 (hw ▸ Sym2.mk_isDiag_iff.mpr rfl)
            have hvw_ne : v ≠ w := fun h ↦ hne₁₂ (Subtype.ext (he₁_eq.trans (h ▸ he₂_eq.symm)))
            have hvw_sub : ({v, w} : Finset (Fin n)) ⊆ G.neighborFinset u := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hxv | hxw
              · subst x
                exact (G.mem_neighborFinset u v).mpr ((G.mem_edgeSet).mp (he₁_eq ▸ e₁.2))
              · subst x
                exact (G.mem_neighborFinset u w).mpr ((G.mem_edgeSet).mp (he₂_eq ▸ e₂.2))
            have h2 : 2 ≤ G.degree u := by
              calc
                2 = ({v, w} : Finset (Fin n)).card := (Finset.card_pair hvw_ne).symm
                _ ≤ (G.neighborFinset u).card := Finset.card_le_card hvw_sub
                _ = G.degree u := G.card_neighborFinset_eq_degree u
            have hu_le : G.degree u ≤ 1 := (G.degree_le_maxDegree u).trans hmax
            omega
          · exact False.elim (hΔ2 rfl)
        · have he₃_ne₁ : e₃ ≠ e₁ := fun h ↦ hu₃ (h ▸ hu₁)
          have he₃_ne₂ : e₃ ≠ e₂ := fun h ↦ hu₃ (h ▸ hu₂)
          obtain ⟨v, huv_ne, he₁_eq⟩ : ∃ v, u ≠ v ∧ (e₁ : Sym2 (Fin n)) = s(u, v) := by
            obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu₁
            refine ⟨v, ?_, hv⟩
            rintro rfl
            exact G.not_isDiag_of_mem_edgeSet e₁.2 (hv ▸ Sym2.mk_isDiag_iff.mpr rfl)
          obtain ⟨w, huw_ne, he₂_eq⟩ : ∃ w, u ≠ w ∧ (e₂ : Sym2 (Fin n)) = s(u, w) := by
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu₂
            refine ⟨w, ?_, hw⟩
            rintro rfl
            exact G.not_isDiag_of_mem_edgeSet e₂.2 (hw ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have hvw_ne : v ≠ w := fun h ↦ hne₁₂ (Subtype.ext (he₁_eq.trans (h ▸ he₂_eq.symm)))
          have sym2_eq : ∀ {e : Sym2 (Fin n)} {a b : Fin n},
              a ∈ e → b ∈ e → a ≠ b → e = s(a, b) := by
            intro e a b ha hb hab
            induction e using Sym2.ind with
            | _ x y =>
              simp only [Sym2.mem_iff] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact False.elim (hab rfl)
              · rfl
              · exact Sym2.eq_swap
              · exact False.elim (hab rfl)
          have hv₃ : v ∈ (e₃ : Sym2 (Fin n)) := by
            obtain ⟨_, z, hz₃, hz₁⟩ := lineGraph_adj_iff_exists.mp (hclq he₃ he₁ he₃_ne₁)
            rw [he₁_eq, Sym2.mem_iff] at hz₁
            rcases hz₁ with rfl | rfl
            · exact False.elim (hu₃ hz₃)
            · exact hz₃
          have hw₃ : w ∈ (e₃ : Sym2 (Fin n)) := by
            obtain ⟨_, z, hz₃, hz₂⟩ := lineGraph_adj_iff_exists.mp (hclq he₃ he₂ he₃_ne₂)
            rw [he₂_eq, Sym2.mem_iff] at hz₂
            rcases hz₂ with rfl | rfl
            · exact False.elim (hu₃ hz₃)
            · exact hz₃
          have he₃_eq : (e₃ : Sym2 (Fin n)) = s(v, w) := sym2_eq hv₃ hw₃ hvw_ne
          have hsub : s ⊆ {e₁, e₂, e₃} := by
            intro e hes
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hue : u ∈ (e : Sym2 (Fin n))
            · have he_ne₃ : e ≠ e₃ := fun h ↦ hu₃ (h ▸ hue)
              obtain ⟨_, z, hze, hz₃⟩ := lineGraph_adj_iff_exists.mp (hclq hes he₃ he_ne₃)
              rw [he₃_eq, Sym2.mem_iff] at hz₃
              rcases hz₃ with rfl | rfl
              · exact Or.inl (Subtype.ext ((sym2_eq hue hze huv_ne).trans he₁_eq.symm))
              · exact Or.inr (Or.inl (Subtype.ext ((sym2_eq hue hze huw_ne).trans he₂_eq.symm)))
            · have he_ne₁ : e ≠ e₁ := fun h ↦ hue (h ▸ hu₁)
              have he_ne₂ : e ≠ e₂ := fun h ↦ hue (h ▸ hu₂)
              have hve : v ∈ (e : Sym2 (Fin n)) := by
                obtain ⟨_, z, hze, hz₁⟩ := lineGraph_adj_iff_exists.mp (hclq hes he₁ he_ne₁)
                rw [he₁_eq, Sym2.mem_iff] at hz₁
                rcases hz₁ with rfl | rfl
                · exact False.elim (hue hze)
                · exact hze
              have hwe : w ∈ (e : Sym2 (Fin n)) := by
                obtain ⟨_, z, hze, hz₂⟩ := lineGraph_adj_iff_exists.mp (hclq hes he₂ he_ne₂)
                rw [he₂_eq, Sym2.mem_iff] at hz₂
                rcases hz₂ with rfl | rfl
                · exact False.elim (hue hze)
                · exact hze
              exact Or.inr (Or.inr (Subtype.ext ((sym2_eq hve hwe hvw_ne).trans he₃_eq.symm)))
          have hc3 : s.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three
          omega

/-- **Hypothesis-sharpness of $\beta \ge \frac{1}{4}$ in Faron–Postle's bipartite strong clique
bound**: for every real $\beta < \frac{1}{4}$, the single-edge complete graph $K_2$ on `Fin 2`
with $H = \top$ is a bipartite strong clique satisfying $|E(H)| = 1 > \beta \, \sigma_G(H)^2$. -/
theorem exists_bipartite_isStrongClique_gt_of_lt_quarter {β : ℝ} (hβ : β < 1 / 4) :
    ∃ (G : SimpleGraph (Fin 2)) (H : G.Subgraph),
      H.coe.IsBipartite ∧ H.IsStrongClique ∧
        β * (H.oreDegree : ℝ) ^ 2 < (H.edgeSet.ncard : ℝ) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let H : G.Subgraph := ⊤
  refine ⟨G, H, ?_, ?_, ?_⟩
  · refine ⟨fun x ↦ x.1, ?_⟩
    intro x y hxy
    have hne : x.1 ≠ y.1 := G.ne_of_adj (H.adj_sub hxy)
    exact hne
  · refine Subgraph.isStrongClique_of_adj fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
    have hne₁ : u₁ ≠ v₁ := G.ne_of_adj (H.adj_sub h₁)
    have hne₂ : u₂ ≠ v₂ := G.ne_of_adj (H.adj_sub h₂)
    revert hne₁ hne₂
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> decide
  · have hcard : H.edgeSet.ncard = 1 := by
      rw [Subgraph.edgeSet_top, ← G.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hore : H.oreDegree = 2 := by
      refine le_antisymm ?_ ?_
      · have hle := Subgraph.oreDegree_le_two_mul_maxDegree G H
        have hmax : G.maxDegree = 1 := by decide
        omega
      · exact H.two_le_oreDegree_of_nonempty ⟨s(0, 1), by simp [H, G]⟩
    rw [hcard, hore]
    push_cast
    linarith

private def threeMatchingGraph : SimpleGraph (Fin 6) where
  Adj u v := (u.val / 2 = v.val / 2) ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

private instance instDecidableRelThreeMatchingGraphAdj :
    DecidableRel threeMatchingGraph.Adj := fun u v ↦
  decidable_of_iff' ((u.val / 2 = v.val / 2) ∧ u ≠ v) Iff.rfl

private lemma threeMatchingGraph_lineGraph_adj_false {a b : threeMatchingGraph.edgeSet}
    (hab : threeMatchingGraph.lineGraph.Adj a b) : False := by
  obtain ⟨hab_ne, w, hwa, hwb⟩ := lineGraph_adj_iff_exists.mp hab
  rcases a with ⟨ea, hea⟩
  rcases b with ⟨eb, heb⟩
  induction ea using Sym2.ind with
  | _ x₁ y₁ =>
    induction eb using Sym2.ind with
    | _ x₂ y₂ =>
      rw [mem_edgeSet] at hea heb
      obtain ⟨hd₁, hne₁⟩ := hea
      obtain ⟨hd₂, hne₂⟩ := heb
      simp only [Sym2.mem_iff] at hwa hwb
      have heq_pair : s(x₁, y₁) = s(x₂, y₂) := by
        rw [Sym2.eq_iff]
        have hx₁_lt := x₁.isLt
        have hy₁_lt := y₁.isLt
        have hx₂_lt := x₂.isLt
        have hy₂_lt := y₂.isLt
        have hne₁_val : x₁.val ≠ y₁.val := Fin.val_ne_of_ne hne₁
        have hne₂_val : x₂.val ≠ y₂.val := Fin.val_ne_of_ne hne₂
        rcases hwa with rfl | rfl <;> rcases hwb with rfl | rfl
        · exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
        · exact Or.inr ⟨rfl, Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), rfl⟩
        · exact Or.inl ⟨Fin.ext (by omega), rfl⟩
      exact hab_ne (Subtype.ext heq_pair)

private lemma threeMatchingGraph_walk_false {a b : threeMatchingGraph.edgeSet}
    (hne : a ≠ b) (p : threeMatchingGraph.lineGraph.Walk a b) : False := by
  match p with
  | .nil => exact hne rfl
  | .cons hadj _ => exact threeMatchingGraph_lineGraph_adj_false hadj

/-- **Hypothesis-sharpness of $L(G)^{(2)} = \top$ in Chung–Gyárfás–Tuza–Trotter**: the $3$-edge
matching $3 K_2$ on `Fin 6` has $\Delta(G) = 1$ and $|E(G)| = 3 > \frac{5}{4} \Delta(G)^2$,
confirming that completeness of $L(G)^{(2)}$ cannot be omitted. -/
theorem exists_graph_edgeSet_gt_five_quarters_maxDegree_sq :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.lineGraph.graphPower 2 ≠ ⊤ ∧
        (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 < (G.edgeSet.ncard : ℝ) := by
  refine ⟨threeMatchingGraph, instDecidableRelThreeMatchingGraphAdj, ?_, ?_⟩
  · intro hcomp
    let e₁ : threeMatchingGraph.edgeSet := ⟨s(0, 1), ⟨by decide, by decide⟩⟩
    let e₂ : threeMatchingGraph.edgeSet := ⟨s(2, 3), ⟨by decide, by decide⟩⟩
    have hne : e₁ ≠ e₂ := by
      intro h
      have hs : (s((0 : Fin 6), 1) : Sym2 (Fin 6)) = s(2, 3) := congrArg Subtype.val h
      revert hs
      decide
    have hadj : (threeMatchingGraph.lineGraph.graphPower 2).Adj e₁ e₂ := by
      rw [hcomp]
      exact hne
    have hle : threeMatchingGraph.lineGraph.edist e₁ e₂ ≤ 2 := (graphPower_adj.mp hadj).2
    have hne_top : threeMatchingGraph.lineGraph.edist e₁ e₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, _⟩ := threeMatchingGraph.lineGraph.exists_walk_of_edist_ne_top hne_top
    exact threeMatchingGraph_walk_false hne p
  · have hmax : threeMatchingGraph.maxDegree = 1 := by decide
    have hcard : threeMatchingGraph.edgeSet.ncard = 3 := by
      rw [← threeMatchingGraph.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hmax, hcard]
    norm_num

/-- **Exact $t = 0$ evaluation of `SimpleGraph.edgeDegDiamNum`**: since $L(G)^{(0)} = \bot$ is
complete if and only if $|E(G)| \le 1$, we have $h_0(0) = 1$ and $h_0(\Delta) = 2$ for every
$\Delta \ge 1$. -/
theorem edgeDegDiamNum_zero (Δ : ℕ) :
    edgeDegDiamNum 0 Δ = if Δ = 0 then 1 else 2 := by
  rw [edgeDegDiamNum_def]
  split_ifs with hΔ0
  · subst hΔ0
    have hset : edgeDegDiamSet 0 0 = {0} := by
      ext m
      rw [mem_edgeDegDiamSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hm ↦ mem_edgeDegDiamSet_iff.mp (hm ▸ zero_mem_edgeDegDiamSet 0 0)⟩
      rintro ⟨n, G, hdeg, _, rfl⟩
      have hemp : G.edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : 1 ≤ Nat.card (G.neighborSet u) :=
            @Nat.card_pos (G.neighborSet u) ⟨⟨v, (G.mem_edgeSet).mp he⟩⟩ _
          have hu := hdeg u
          omega
      simp [hemp]
    rw [hset, csSup_singleton]
  · refine congrArg (· + 1) (le_antisymm ?_ ?_)
    · refine csSup_le ⟨0, zero_mem_edgeDegDiamSet 0 Δ⟩ ?_
      intro m hm
      obtain ⟨n, G, _, hcomp, rfl⟩ := mem_edgeDegDiamSet_iff.mp hm
      rw [graphPower_zero] at hcomp
      have hsub : G.edgeSet.Subsingleton := by
        intro e₁ he₁ e₂ he₂
        by_contra hne
        have htop : (⊤ : SimpleGraph G.edgeSet).Adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ :=
          Subtype.coe_ne_coe.mp hne
        rw [← hcomp] at htop
        exact htop
      exact Set.ncard_le_one_iff_subsingleton.mpr hsub
    · refine le_csSup (bddAbove_edgeDegDiamSet 0 Δ) (mem_edgeDegDiamSet_iff.mpr ⟨2, ⊤, ?_, ?_, ?_⟩)
      · intro v
        have h1 : Nat.card ((⊤ : SimpleGraph (Fin 2)).neighborSet v) = 1 := by
          rw [Nat.card_eq_fintype_card, (⊤ : SimpleGraph (Fin 2)).card_neighborSet_eq_degree]
          fin_cases v <;> decide
        omega
      · ext e₁ e₂
        have hsub : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
          refine ⟨fun a b ↦ Subtype.ext ?_⟩
          rcases a with ⟨ea, hea⟩
          rcases b with ⟨eb, heb⟩
          induction ea using Sym2.ind with
          | _ x₁ y₁ =>
            induction eb using Sym2.ind with
            | _ x₂ y₂ =>
              have hne₁ : x₁.val ≠ y₁.val :=
                Fin.val_ne_of_ne (((⊤ : SimpleGraph (Fin 2)).mem_edgeSet).mp hea)
              have hne₂ : x₂.val ≠ y₂.val :=
                Fin.val_ne_of_ne (((⊤ : SimpleGraph (Fin 2)).mem_edgeSet).mp heb)
              have hx₁ := x₁.isLt
              have hy₁ := y₁.isLt
              have hx₂ := x₂.isLt
              have hy₂ := y₂.isLt
              change s(x₁, y₁) = s(x₂, y₂)
              rw [Sym2.eq_iff]
              by_cases hxx : x₁.val = x₂.val
              · exact Or.inl ⟨Fin.ext hxx, Fin.ext (by omega)⟩
              · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        exact ⟨fun h ↦ False.elim (h.ne (Subsingleton.elim e₁ e₂)),
          fun h ↦ False.elim (h (Subsingleton.elim e₁ e₂))⟩
      · rw [← (⊤ : SimpleGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset]
        decide

/-- **Sharpness of $t \ge 1$ in the diameter characterization of $L(G)^{(t)} = \top$**: on $3 K_2$
(`Fin 6`), $\mathrm{ediam}(L(G)) = \top > 0$ fails $L(G)^{(0)} = \top$, and on $K_3$ (`Fin 3`),
$\mathrm{ediam}(L(K_3)) = 1$ has $L(K_3)^{(0)} = \bot \ne \top$ with
$\omega(L(K_3)^{(0)}) = 1 < 3 = |E(K_3)|$, confirming that $t \ge 1$ is indispensable whenever
converting $L(G)^{(t)} = \top$ into $|E(G)| = \omega(L(G)^{(t)})$. -/
theorem exists_lineGraph_graphPower_zero_cliqueNum_lt_edgeSet :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.lineGraph.ediam ≤ 1 ∧ G.lineGraph.graphPower 0 ≠ ⊤ ∧
        (G.lineGraph.graphPower 0).cliqueNum < G.edgeSet.ncard := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  refine ⟨K3, inferInstance, ?_, ?_, ?_⟩
  · refine (lineGraph_graphPower_eq_top_iff_ediam_le le_rfl).mp ?_
    rw [graphPower_one]
    ext e₁ e₂
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hshare : ∃ w : Fin 3, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂) := by
          have hne₁ : u₁ ≠ v₁ := (K3.mem_edgeSet).mp he₁
          have hne₂ : u₂ ≠ v₂ := (K3.mem_edgeSet).mp he₂
          revert hne₁ hne₂
          fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> decide
        obtain ⟨w, hw₁, hw₂⟩ := hshare
        exact lineGraph_adj_iff_exists.mpr ⟨hne, w, hw₁, hw₂⟩
  · intro hcomp
    rw [graphPower_zero] at hcomp
    let e₁ : K3.edgeSet := ⟨s(0, 1), by decide⟩
    let e₂ : K3.edgeSet := ⟨s(0, 2), by decide⟩
    have hne : e₁ ≠ e₂ := by
      intro h
      have hs : (s((0 : Fin 3), 1) : Sym2 (Fin 3)) = s(0, 2) := congrArg Subtype.val h
      revert hs
      decide
    have htop : (⊤ : SimpleGraph K3.edgeSet).Adj e₁ e₂ := hne
    rw [← hcomp] at htop
    exact htop
  · rw [graphPower_zero]
    have hcard : K3.edgeSet.ncard = 3 := by
      rw [← K3.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hclq : (⊥ : SimpleGraph K3.edgeSet).cliqueNum ≤ 1 := by
      obtain ⟨s, hs⟩ := (⊥ : SimpleGraph K3.edgeSet).exists_isNClique_cliqueNum
      rw [← hs.card_eq, Finset.card_le_one_iff]
      intro a b ha hb
      by_contra hne
      exact hs.isClique ha hb hne
    omega

end BaseAndSharpness

end SimpleGraph
