module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Computability.Complexity.HamiltonianPath.PortOrdering
public import PaperLib.Computability.Complexity.ThreeColoring
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian Paths and Maximum-Degree-Bounded Connected Spanning Subgraphs

Proves that a finite simple graph admits a Hamiltonian path (`SimpleGraph.HasHamiltonianPath`) if
and only if it admits a connected spanning subgraph of maximum degree at most `2` (and, when
`|V| ≥ 2`, if and only if it admits a spanning subgraph of maximum degree at most `2` with positive
Laplacian algebraic connectivity `0 < H.algebraicConnectivity`), defines the Hamiltonian Path and
bounded-degree connected spanning subgraph decision languages
(`Computability.finGraphHamPathLanguage`, `Computability.maxDegLeConnectedSubgraphLanguage`), and
establishes polynomial-time tractability of the maximum-degree-`1` base case together with
degree-bound (`K_{1, 3}`) and connectivity (`C_3 ⊔ C_3`) sharpness counterexamples.

## Main declarations

- **Maximum-degree-two connected spanning subgraph characterization**:
  `SimpleGraph.exists_connected_subgraph_degree_le_two_iff_exists_isHamiltonian`,
  `SimpleGraph.exists_subgraph_degree_le_two_algebraicConnectivity_pos_iff_exists_isHamiltonian`.
- **Languages and concrete yes/no witnesses**:
  `Computability.finGraphHamPathLanguage`, `Computability.finGraphHamPathLanguage_def`,
  `Computability.mem_finGraphHamPathLanguage_iff`,
  `Computability.completeFinGraph_mem_finGraphHamPathLanguage_iff`,
  `Computability.triangleFinGraph_mem_finGraphHamPathLanguage`,
  `Computability.bot_fin_two_not_mem_finGraphHamPathLanguage`,
  `Computability.bot_fin_zero_not_mem_finGraphHamPathLanguage`,
  `Computability.exists_mem_and_not_mem_finGraphHamPathLanguage`,
  `Computability.maxDegLeConnectedSubgraphLanguage`,
  `Computability.maxDegLeConnectedSubgraphLanguage_def`,
  `Computability.mem_maxDegLeConnectedSubgraphLanguage_iff`,
  `Computability.maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage`.
- **Base cases and sharpness counterexamples**:
  `Computability.maxDegLeOneConnectedSubgraph_iff`,
  `Computability.inP_maxDegLeConnectedSubgraphLanguage_one`,
  `Computability.starFinFour`, `Computability.starFinFour_def`,
  `Computability.starFinFour_connected_maxDeg_three_not_mem_finGraphHamPathLanguage`,
  `Computability.twoTrianglesFinSix`, `Computability.twoTrianglesFinSix_def`,
  `Computability.twoTrianglesFinSix_regular_two_not_mem_finGraphHamPathLanguage`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Section 1: Maximum-Degree-Two Connected Spanning Subgraph Characterization -/

private lemma card_insert_three_eq {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- A simple graph `G` on a finite vertex set `V` admits a connected spanning subgraph `H ≤ G` with
maximum degree at most `2` if and only if `G` admits a Hamiltonian path (`HasHamiltonianPath`). -/
theorem exists_connected_subgraph_degree_le_two_iff_exists_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∃ H ≤ G, H.Connected ∧
      ∀ v : V, (let _ := Classical.decRel H.Adj; H.degree v ≤ 2)) ↔
      G.HasHamiltonianPath := by
  rw [hasHamiltonianPath_def]
  constructor
  · rintro ⟨H, hHG, hconn, hdeg⟩
    have : Nonempty V := hconn.nonempty
    have : Finite H.edgeSet := Set.toFinite H.edgeSet
    obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
    refine ⟨u, v, p.mapLe hHG, (Walk.isHamiltonian_mapLe hHG).mpr ?_⟩
    refine hp.isHamiltonian_of_mem fun z ↦ ?_
    by_contra hz
    obtain ⟨w₀⟩ := hconn u z
    obtain ⟨d, _, hds, hde⟩ :=
      w₀.exists_boundary_dart {x : V | x ∈ p.support} p.start_mem_support hz
    have hw : d.fst ∈ p.support := hds
    have hy : d.snd ∉ p.support := hde
    have hadj : H.Adj d.fst d.snd := d.adj
    obtain ⟨q, r, hq, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hw
    by_cases hq_nil : q.Nil
    · have huw : u = d.fst := hq_nil.eq
      subst huw
      have hp' : (Walk.cons hadj.symm p).IsPath := hp.cons hy
      have hlen := hmax d.snd v (Walk.cons hadj.symm p) hp'
      simp only [Walk.length_cons] at hlen
      omega
    · by_cases hr_nil : r.Nil
      · have hwv : d.fst = v := hr_nil.eq
        subst hwv
        have hp' : (p.concat hadj).IsPath := hp.concat hy hadj
        have hlen := hmax u d.snd (p.concat hadj) hp'
        simp only [Walk.length_concat] at hlen
        omega
      · have hqr : (q.append r).IsPath := hp_eq ▸ hp
        have hdisj := hqr.disjoint_support_of_append hr_nil
        have h1_adj : H.Adj d.fst q.penultimate := (q.adj_penultimate hq_nil).symm
        have h2_adj : H.Adj d.fst r.snd := r.adj_snd hr_nil
        have h1_mem_q : q.penultimate ∈ q.support := q.getVert_mem_support _
        have h2_mem_r : r.snd ∈ r.tail.support := by
          rw [r.support_tail_of_not_nil hr_nil]
          exact r.snd_mem_tail_support hr_nil
        have h12 : q.penultimate ≠ r.snd := fun hEq ↦ by
          rw [hEq] at h1_mem_q
          exact hdisj h1_mem_q h2_mem_r
        have h1_mem_p : q.penultimate ∈ p.support := by
          rw [hp_eq, Walk.support_append]
          exact List.mem_append_left _ h1_mem_q
        have h2_mem_p : r.snd ∈ p.support := by
          rw [hp_eq, Walk.support_append]
          exact List.mem_append_right _ (r.snd_mem_tail_support hr_nil)
        have h1y : q.penultimate ≠ d.snd := fun hEq ↦ hy (hEq ▸ h1_mem_p)
        have h2y : r.snd ≠ d.snd := fun hEq ↦ hy (hEq ▸ h2_mem_p)
        let _ := Classical.decRel H.Adj
        have hsub : ({q.penultimate, r.snd, d.snd} : Finset V) ⊆ H.neighborFinset d.fst := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact h1_adj
          · exact h2_adj
          · exact hadj
        have hcard3 : 3 ≤ H.degree d.fst := by
          rw [← card_neighborFinset_eq_degree, ← card_insert_three_eq h12 h1y h2y]
          exact Finset.card_le_card hsub
        have hle2 : H.degree d.fst ≤ 2 := hdeg d.fst
        omega
  · rintro ⟨u, v, p, hp⟩
    let H : SimpleGraph V :=
      { Adj x y := s(x, y) ∈ p.edges
        symm.symm x y h := by rwa [Sym2.eq_swap]
        loopless.irrefl x h := G.loopless.irrefl x (p.edges_subset_edgeSet h) }
    have hHG : H ≤ G := fun _ _ h ↦ p.edges_subset_edgeSet h
    have hpH : (p.transfer H fun e he ↦ by
        induction e using Sym2.ind
        exact he).IsHamiltonian :=
      (Walk.isHamiltonian_transfer _).mpr hp
    refine ⟨H, hHG, hpH.connected, fun w ↦ ?_⟩
    let _ := Classical.decRel H.Adj
    obtain ⟨q, r, hq, hr, hp_eq⟩ := hp.isPath.mem_support_iff_exists_append.mp (hp.mem_support w)
    have hsub : H.neighborFinset w ⊆ {q.penultimate, r.snd} := by
      intro z hz
      have hedge : s(w, z) ∈ p.edges := (mem_neighborFinset H w z).mp hz
      rw [hp_eq, Walk.edges_append, List.mem_append] at hedge
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hedge with hqe | hre
      · exact Or.inl (hq.eq_penultimate_of_mem_edges hqe)
      · exact Or.inr (hr.eq_snd_of_mem_edges hre)
    calc
      H.degree w = (H.neighborFinset w).card := (card_neighborFinset_eq_degree H w).symm
      _ ≤ ({q.penultimate, r.snd} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- When `2 ≤ Fintype.card V`, a simple graph `G` on `V` admits a spanning subgraph `H ≤ G` with
maximum degree at most `2` and strictly positive Laplacian algebraic connectivity
(`0 < H.algebraicConnectivity`) if and only if `G` admits a Hamiltonian path. -/
theorem exists_subgraph_degree_le_two_algebraicConnectivity_pos_iff_exists_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    (∃ H ≤ G, (∀ v : V, (let _ := Classical.decRel H.Adj; H.degree v ≤ 2)) ∧
      0 < H.algebraicConnectivity) ↔
      G.HasHamiltonianPath := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← exists_connected_subgraph_degree_le_two_iff_exists_isHamiltonian G]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  rw [algebraicConnectivity_pos_iff_connected H, and_comm]

end SimpleGraph

namespace Computability

/-! ### Section 2: Languages, Bounded-Degree Base Cases, and Sharpness Obstructions -/

private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

private lemma pconst {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  (((computableInPolyTime_length SimpleGraph.encodeFinGraph).of_eq fun I ↦
    SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    exact Nat.sqrt_eq I.1

/-- The canonical Hamiltonian Path decision language over `SimpleGraph.FinGraph`: finite simple
graphs `I = ⟨n, G⟩` admitting a Hamiltonian path (`SimpleGraph.HasHamiltonianPath`). -/
def finGraphHamPathLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.HasHamiltonianPath}

/-- Definitional unfolding of `Computability.finGraphHamPathLanguage`. -/
lemma finGraphHamPathLanguage_def :
    finGraphHamPathLanguage = {I : SimpleGraph.FinGraph | I.2.HasHamiltonianPath} := rfl

/-- Membership characterization for `Computability.finGraphHamPathLanguage`. -/
@[simp, grind =]
lemma mem_finGraphHamPathLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ finGraphHamPathLanguage ↔ I.2.HasHamiltonianPath := Iff.rfl

private lemma isChain_top_of_nodup {V : Type*} :
    ∀ {l : List V}, l.Nodup → l.IsChain (⊤ : SimpleGraph V).Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: tl, hl => by
    rw [List.nodup_cons] at hl
    have hab : a ≠ b := fun h ↦ hl.1 (h ▸ List.mem_cons_self)
    exact .cons_cons ((SimpleGraph.top_adj a b).mpr hab) (isChain_top_of_nodup hl.2)

/-- The complete graph $K_n = \langle n, \top \rangle$ belongs to `finGraphHamPathLanguage` if
and only if `0 < n`. -/
theorem completeFinGraph_mem_finGraphHamPathLanguage_iff (n : ℕ) :
    (⟨n, ⊤⟩ : SimpleGraph.FinGraph) ∈ finGraphHamPathLanguage ↔ 0 < n := by
  rw [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def]
  dsimp only
  constructor
  · rintro ⟨u, _, _, _⟩
    exact Fin.pos u
  · intro hn
    have hne : List.finRange n ≠ [] :=
      List.ne_nil_of_length_pos (by simp [hn])
    have hchain : (List.finRange n).IsChain (⊤ : SimpleGraph (Fin n)).Adj :=
      isChain_top_of_nodup (List.nodup_finRange n)
    let p := SimpleGraph.Walk.ofSupport (List.finRange n) hne hchain
    have hp_path : p.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by
        rw [SimpleGraph.Walk.support_ofSupport]
        exact List.nodup_finRange n)
    refine ⟨_, _, p, hp_path.isHamiltonian_of_mem fun v ↦ ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport]
    exact List.mem_finRange v

/-- Concrete positive witness: `triangleFinGraph` ($K_3$) belongs to
`finGraphHamPathLanguage`. -/
theorem triangleFinGraph_mem_finGraphHamPathLanguage :
    triangleFinGraph ∈ finGraphHamPathLanguage :=
  (completeFinGraph_mem_finGraphHamPathLanguage_iff 3).mpr (by decide)

/-- Concrete negative witness on `2` vertices: the edgeless graph $\langle 2, \bot \rangle$ does
not belong to `finGraphHamPathLanguage`. -/
theorem bot_fin_two_not_mem_finGraphHamPathLanguage :
    (⟨2, ⊥⟩ : SimpleGraph.FinGraph) ∉ finGraphHamPathLanguage := by
  rw [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def]
  rintro ⟨u, v, p, hp⟩
  obtain ⟨w⟩ := hp.connected (0 : Fin 2) (1 : Fin 2)
  exact (by decide : (0 : Fin 2) ≠ 1) w.nil_of_bot.eq

/-- Concrete negative witness on `0` vertices: the empty graph $\langle 0, \bot \rangle$ does not
belong to `finGraphHamPathLanguage`. -/
theorem bot_fin_zero_not_mem_finGraphHamPathLanguage :
    (⟨0, ⊥⟩ : SimpleGraph.FinGraph) ∉ finGraphHamPathLanguage := by
  rw [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def]
  rintro ⟨u, _⟩
  exact Fin.elim0 u

/-- Non-vacuity: `finGraphHamPathLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_finGraphHamPathLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ finGraphHamPathLanguage ∧ I₂ ∉ finGraphHamPathLanguage :=
  ⟨triangleFinGraph, ⟨2, ⊥⟩,
    triangleFinGraph_mem_finGraphHamPathLanguage, bot_fin_two_not_mem_finGraphHamPathLanguage⟩

/-- Decision language of finite simple graphs `I = ⟨n, G⟩` admitting a connected spanning subgraph
`H ≤ G` in which every vertex has degree at most `d`. -/
def maxDegLeConnectedSubgraphLanguage (d : ℕ) : Set SimpleGraph.FinGraph :=
  {I | ∃ H ≤ I.2, H.Connected ∧
    ∀ v : Fin I.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ d)}

/-- Definitional unfolding of `Computability.maxDegLeConnectedSubgraphLanguage`. -/
lemma maxDegLeConnectedSubgraphLanguage_def (d : ℕ) :
    maxDegLeConnectedSubgraphLanguage d =
      {I : SimpleGraph.FinGraph | ∃ H ≤ I.2, H.Connected ∧
        ∀ v : Fin I.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ d)} := rfl

/-- Membership characterization for `Computability.maxDegLeConnectedSubgraphLanguage`. -/
@[simp, grind =]
lemma mem_maxDegLeConnectedSubgraphLanguage_iff {d : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ maxDegLeConnectedSubgraphLanguage d ↔
      ∃ H ≤ I.2, H.Connected ∧
        ∀ v : Fin I.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ d) := Iff.rfl

/-- Exact language identity: `maxDegLeConnectedSubgraphLanguage 2 = finGraphHamPathLanguage`. -/
theorem maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage :
    maxDegLeConnectedSubgraphLanguage 2 = finGraphHamPathLanguage := by
  ext I
  exact SimpleGraph.exists_connected_subgraph_degree_le_two_iff_exists_isHamiltonian I.2

/-- Exact characterization of the maximum-degree-`1` connected spanning subgraph language:
`I = ⟨n, G⟩ ∈ maxDegLeConnectedSubgraphLanguage 1` if and only if `n = 1`, or `n = 2` and vertices
`0` and `1` are adjacent in `G`. -/
theorem maxDegLeOneConnectedSubgraph_iff (I : SimpleGraph.FinGraph) :
    I ∈ maxDegLeConnectedSubgraphLanguage 1 ↔
      I.1 = 1 ∨
        (I.1 = 2 ∧ ∃ (h0 : 0 < I.1) (h1 : 1 < I.1), I.2.Adj ⟨0, h0⟩ ⟨1, h1⟩) := by
  rw [mem_maxDegLeConnectedSubgraphLanguage_iff]
  constructor
  · rintro ⟨H, hHI, hconn, hdeg⟩
    have hdeg2 : ∀ v : Fin I.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ 2) :=
      fun v ↦ (hdeg v).trans (by decide)
    obtain ⟨u, v, p, hp⟩ := (SimpleGraph.hasHamiltonianPath_def H).mp
      ((SimpleGraph.exists_connected_subgraph_degree_le_two_iff_exists_isHamiltonian H).mp
        ⟨H, le_rfl, hconn, hdeg2⟩)
    have hn : 0 < I.1 := Fin.pos u
    have hplen : p.length = I.1 - 1 := by simpa [Fintype.card_fin] using hp.length_eq
    have hle2 : I.1 ≤ 2 := by
      by_contra hgt
      have hlen2 : 2 ≤ p.length := by omega
      let w0 := p.getVert 0
      let w1 := p.getVert 1
      let w2 := p.getVert 2
      have hadj0 : H.Adj w1 w0 := (p.adj_getVert_succ (by omega : 0 < p.length)).symm
      have hadj2 : H.Adj w1 w2 := p.adj_getVert_succ (by omega : 1 < p.length)
      have hne02 : w0 ≠ w2 := fun hEq ↦
        absurd (hp.isPath.getVert_injOn (by simp) (by simp; omega) hEq) (by decide)
      let _ := Classical.decRel H.Adj
      have hsub : ({w0, w2} : Finset (Fin I.1)) ⊆ H.neighborFinset w1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hadj0
        · exact hadj2
      have hcard2 : 2 ≤ H.degree w1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hne02]
        exact Finset.card_le_card hsub
      have h1 : H.degree w1 ≤ 1 := hdeg w1
      omega
    rcases (by omega : I.1 = 1 ∨ I.1 = 2) with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ⟨h2, by omega, by omega, ?_⟩
      obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
      cases w with
      | @cons _ b _ hadj _ =>
        have hb1 : b = ⟨1, by omega⟩ := by
          have hne0 : b.1 ≠ 0 := fun h0 ↦ by
            have hb0 : b = ⟨0, by omega⟩ := Fin.ext h0
            exact H.loopless.irrefl ⟨0, by omega⟩ (hb0 ▸ hadj)
          ext; dsimp only; omega
        exact hHI (hb1 ▸ hadj)
  · rintro (h1 | ⟨h2, h0, h1, hadj⟩)
    · refine ⟨⊥, bot_le, ?_, fun v ↦ ?_⟩
      · have : Nonempty (Fin I.1) := ⟨⟨0, by omega⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        have hab : a = b := Fin.ext (by omega)
        exact hab ▸ SimpleGraph.Reachable.refl a
      · let _ := Classical.decRel (⊥ : SimpleGraph (Fin I.1)).Adj
        have hlt := (⊥ : SimpleGraph (Fin I.1)).degree_lt_card_verts v
        rw [Fintype.card_fin] at hlt
        change (⊥ : SimpleGraph (Fin I.1)).degree v ≤ 1
        omega
    · refine ⟨I.2, le_rfl, ?_, fun v ↦ ?_⟩
      · have : Nonempty (Fin I.1) := ⟨⟨0, h0⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        have ha : a = ⟨0, h0⟩ ∨ a = ⟨1, h1⟩ := by
          rcases (by omega : a.1 = 0 ∨ a.1 = 1) with ha0 | ha1
          · exact Or.inl (Fin.ext ha0)
          · exact Or.inr (Fin.ext ha1)
        have hb : b = ⟨0, h0⟩ ∨ b = ⟨1, h1⟩ := by
          rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1
          · exact Or.inl (Fin.ext hb0)
          · exact Or.inr (Fin.ext hb1)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hadj.reachable
        · exact hadj.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      · let _ := Classical.decRel I.2.Adj
        have hlt := I.2.degree_lt_card_verts v
        rw [Fintype.card_fin] at hlt
        change I.2.degree v ≤ 1
        omega

/-- The maximum-degree-`1` connected spanning subgraph language
`maxDegLeConnectedSubgraphLanguage 1` belongs to `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_maxDegLeConnectedSubgraphLanguage_one :
    InP SimpleGraph.encodeFinGraph (maxDegLeConnectedSubgraphLanguage 1) := by
  let f : SimpleGraph.FinGraph → Bool := fun I ↦
    decide (I.1 = 1) || (decide (I.1 = 2) && (SimpleGraph.encodeFinGraph I).getD 1 false)
  have hf : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool f :=
    (peq computableInPolyTime_finGraph_n (pconst 1)).or
      ((peq computableInPolyTime_finGraph_n (pconst 2)).and
        (pgetD computableInPolyTime_finGraph_bits (pconst 1)))
  refine inP_iff.mpr ⟨f, fun I ↦ ?_, hf⟩
  let _ := Classical.decRel I.2.Adj
  rw [maxDegLeOneConnectedSubgraph_iff]
  dsimp only [f]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨fun ⟨h2, ⟨h0, h1, hadj⟩⟩ ↦ ⟨h2, ?_⟩,
    fun ⟨h2, hbit⟩ ↦ ⟨h2, ⟨by omega, by omega, ?_⟩⟩⟩
  · have hget := encodeFinGraph_getD_entry_eq I ⟨0, h0⟩ ⟨1, h1⟩
    simp only [Nat.zero_mul, Nat.zero_add] at hget
    rw [hget]
    exact decide_eq_true hadj
  · have hget := encodeFinGraph_getD_entry_eq I ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [Nat.zero_mul, Nat.zero_add] at hget
    rw [hget] at hbit
    exact of_decide_eq_true hbit

/-- The $4$-vertex claw/star graph $K_{1, 3}$ on `Fin 4` with center `0` adjacent to leaves
`1, 2, 3`. -/
def starFinFour : SimpleGraph.FinGraph :=
  ⟨4,
    { Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
      symm.symm _ _ h := h.symm
      loopless.irrefl _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1 }⟩

/-- Definitional unfolding of `Computability.starFinFour`. -/
lemma starFinFour_def :
    starFinFour =
      ⟨4,
        { Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
          symm.symm _ _ h := h.symm
          loopless.irrefl _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1 }⟩ := rfl

private instance instDecidableRelStarFinFourAdj : DecidableRel starFinFour.2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)))

/-- **Degree-bound sharpness**: `starFinFour` ($K_{1, 3}$ on `Fin 4`) is connected and has maximum
degree `3`, yet does not belong to `finGraphHamPathLanguage`. -/
theorem starFinFour_connected_maxDeg_three_not_mem_finGraphHamPathLanguage :
    starFinFour.2.Connected ∧
      (∀ v : Fin starFinFour.1, (let _ := Classical.decRel starFinFour.2.Adj;
        starFinFour.2.degree v ≤ 3)) ∧
      starFinFour ∉ finGraphHamPathLanguage := by
  let v0 : Fin starFinFour.1 := ⟨0, by decide⟩
  let v1 : Fin starFinFour.1 := ⟨1, by decide⟩
  let v2 : Fin starFinFour.1 := ⟨2, by decide⟩
  let v3 : Fin starFinFour.1 := ⟨3, by decide⟩
  refine ⟨?_, fun v ↦ ?_, ?_⟩
  · have hreach0 : ∀ u : Fin 4, starFinFour.2.Reachable v0 u := fun u ↦ by
      fin_cases u
      · exact SimpleGraph.Reachable.refl v0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, by decide⟩)
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, by decide⟩)
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, by decide⟩)
    have : Nonempty (Fin starFinFour.1) := ⟨v0⟩
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  · let _ := Classical.decRel starFinFour.2.Adj
    have hlt := starFinFour.2.degree_lt_card_verts v
    have hcard : Fintype.card (Fin starFinFour.1) = 4 := rfl
    rw [hcard] at hlt
    change starFinFour.2.degree v ≤ 3
    omega
  · rw [← maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage,
      mem_maxDegLeConnectedSubgraphLanguage_iff]
    rintro ⟨H, hH, hconn, hdeg⟩
    let _ := Classical.decRel H.Adj
    have hadj_leaf : ∀ (u : Fin starFinFour.1), u.1 ≠ 0 → H.Adj v0 u := fun u hu ↦ by
      obtain ⟨w⟩ := hconn u v0
      cases w with
      | nil => exact (hu rfl).elim
      | @cons _ b _ hadj _ =>
        have hstar := hH hadj
        rcases hstar with ⟨hu0, _⟩ | ⟨hb0, _⟩
        · exact (hu hu0).elim
        · have hb : b = v0 := Fin.ext hb0
          exact (hb ▸ hadj).symm
    have hsub : ({v1, v2, v3} : Finset (Fin starFinFour.1)) ⊆ H.neighborFinset v0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl <;> exact hadj_leaf _ (by decide)
    have hcard : 3 ≤ H.degree v0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (by decide : ({v1, v2, v3} : Finset (Fin starFinFour.1)).card = 3) ▸
        Finset.card_le_card hsub
    have h0 : H.degree v0 ≤ 2 := hdeg v0
    omega

/-- The $6$-vertex disjoint union $C_3 \sqcup C_3$ of two triangles `{0, 1, 2}` and `{3, 4, 5}` on
`Fin 6`. -/
def twoTrianglesFinSix : SimpleGraph.FinGraph :=
  ⟨6,
    { Adj u v := u ≠ v ∧ u.1 / 3 = v.1 / 3
      symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
      loopless.irrefl _ h := h.1 rfl }⟩

/-- Definitional unfolding of `Computability.twoTrianglesFinSix`. -/
lemma twoTrianglesFinSix_def :
    twoTrianglesFinSix =
      ⟨6,
        { Adj u v := u ≠ v ∧ u.1 / 3 = v.1 / 3
          symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
          loopless.irrefl _ h := h.1 rfl }⟩ := rfl

private instance instDecidableRelTwoTrianglesFinSixAdj :
    DecidableRel twoTrianglesFinSix.2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1 / 3 = v.1 / 3))

/-- **Connectivity sharpness**: `twoTrianglesFinSix` ($C_3 \sqcup C_3$ on `Fin 6`) is `2`-regular
(`degree v = 2` for every vertex `v`), yet is disconnected, has zero Laplacian algebraic
connectivity (`algebraicConnectivity = 0`), and does not belong to `finGraphHamPathLanguage`. -/
theorem twoTrianglesFinSix_regular_two_not_mem_finGraphHamPathLanguage :
    (∀ v : Fin twoTrianglesFinSix.1,
      (let _ := Classical.decRel twoTrianglesFinSix.2.Adj; twoTrianglesFinSix.2.degree v = 2)) ∧
      ¬ twoTrianglesFinSix.2.Connected ∧
      twoTrianglesFinSix.2.algebraicConnectivity = 0 ∧
      twoTrianglesFinSix ∉ finGraphHamPathLanguage := by
  have hnotconn : ¬ twoTrianglesFinSix.2.Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn (0 : Fin 6) (3 : Fin 6)
    have hdiv : ∀ {a b : Fin 6}, twoTrianglesFinSix.2.Walk a b → a.1 / 3 = b.1 / 3 := by
      intro a b p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact hadj.2.trans ih
    have h03 := hdiv w
    revert h03; decide
  refine ⟨fun v ↦ ?_, hnotconn, ?_, ?_⟩
  · dsimp only
    rw [degree_congr_fintype twoTrianglesFinSix.2 v _
      (@Subtype.fintype (Fin 6) (· ∈ twoTrianglesFinSix.2.neighborSet v)
        (fun a ↦ instDecidableRelTwoTrianglesFinSixAdj v a) (Fin.fintype 6))]
    revert v; decide
  · have hnn := SimpleGraph.algebraicConnectivity_nonneg twoTrianglesFinSix.2
    by_contra hne
    have hpos : 0 < twoTrianglesFinSix.2.algebraicConnectivity :=
      lt_of_le_of_ne hnn (Ne.symm hne)
    have : Nontrivial (Fin twoTrianglesFinSix.1) := inferInstanceAs (Nontrivial (Fin 6))
    exact hnotconn ((SimpleGraph.algebraicConnectivity_pos_iff_connected _).mp hpos)
  · rw [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def]
    rintro ⟨_, _, p, hp⟩
    exact hnotconn hp.connected

end Computability
