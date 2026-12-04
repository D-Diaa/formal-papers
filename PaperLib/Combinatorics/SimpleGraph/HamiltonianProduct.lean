module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Component-Removal Obstructions, Cartesian Product Hamiltonicity, and Hypercube Gray Codes

This module establishes three foundational results on Hamiltonian paths and cycles in simple
graphs, Cartesian box products, and binary hypercubes:

1. **Component-removal obstructions**: Removing a vertex subset $S$ from a graph with a
   Hamiltonian path leaves at most $|S| + 1$ connected components, and removing a nonempty
   subset $S$ from a Hamiltonian graph leaves at most $|S|$ connected components.
2. **Cartesian box-product Hamiltonicity**: The Cartesian box product $G \mathbin{\square} H$ of
   two graphs with Hamiltonian paths always admits a Hamiltonian path, and is Hamiltonian
   whenever $|V(G)|, |V(H)| \ge 2$ and at least one factor has even order.
3. **Hypercube Gray codes**: Every $n$-dimensional hypercube graph $Q_n$ admits a Hamiltonian
   path (specifically from $\mathbf{0}$ to $e_0$ for $n \ge 1$, realized via reflected binary
   Gray codes) and is Hamiltonian for all $n \ge 2$.

## Main declarations

* `SimpleGraph.HasHamiltonianPath.card_connectedComponent_induce_compl_le`,
  `SimpleGraph.HasHamiltonianPath.fintypeCard_connectedComponent_induce_compl_le`:
  component-removal upper bound $c(G - S) \le |S| + 1$ for graphs with a Hamiltonian path.
* `SimpleGraph.Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le`,
  `SimpleGraph.Walk.IsHamiltonianCycle.fintypeCard_connectedComponent_induce_compl_le`,
  `SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le`,
  `SimpleGraph.IsHamiltonian.fintypeCard_connectedComponent_induce_compl_le`:
  component-removal upper bound $c(G - S) \le |S|$ for nonempty $S$ in Hamiltonian graphs.
* `SimpleGraph.HasHamiltonianPath.boxProd`,
  `SimpleGraph.exists_isHamiltonianCycle_boxProd_of_hasHamiltonianPath`,
  `SimpleGraph.IsHamiltonian.of_boxProd_hasHamiltonianPath`:
  Hamiltonian paths and cycles in Cartesian box products $G \mathbin{\square} H$.
* `SimpleGraph.hypercubeGraph_exists_isHamiltonian_walk_zero_single`,
  `SimpleGraph.hypercubeGraph_hasHamiltonianPath`,
  `SimpleGraph.exists_isHamiltonianCycle_hypercubeGraph`,
  `SimpleGraph.hypercubeGraph_isHamiltonian`:
  Gray-code Hamiltonian paths and cycles in hypercube graphs $Q_n$.
* `SimpleGraph.not_hasHamiltonianPath_apexCone_bot_fin_three`,
  `SimpleGraph.not_isHamiltonian_apexCone_bot_fin_three`,
  `SimpleGraph.hasHamiltonianPath_apexCone_bot_fin_two`,
  `SimpleGraph.not_isHamiltonian_apexCone_bot_fin_two`,
  `SimpleGraph.isHamiltonian_hypercubeGraph_three`,
  `SimpleGraph.isHamiltonian_boxProd_cycleGraph_three_four`:
  sharpness and concrete non-degenerate witnesses.
-/

public section

open Finset Function

namespace SimpleGraph

section ComponentRemoval

private lemma card_connectedComponent_induce_compl_le_of_isHamiltonian_walk
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (S : Finset V) :
    Nat.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card + 1 ∧
      (u ∈ S → Nat.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card) := by
  classical
  let _ := hp.fintype
  let H := G.induce {x : V | x ∉ S}
  let e : Fin p.support.length ≃ V := hp.getVertEquiv
  have he_apply : ∀ i : Fin p.support.length, e i = p.getVert i.1 := fun _ ↦ rfl
  have hcomp_nonempty : ∀ C : H.ConnectedComponent,
      (Finset.univ.filter fun i : Fin p.support.length ↦
        ∃ hx : e i ∉ S, H.connectedComponentMk ⟨e i, hx⟩ = C).Nonempty := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    refine ⟨e.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hx' : e (e.symm x.1) ∉ S := by rw [e.apply_symm_apply]; exact x.2
    exact ⟨hx', congrArg H.connectedComponentMk (Subtype.ext (by simp))⟩
  let idx : H.ConnectedComponent → Fin p.support.length := fun C ↦
    (Finset.univ.filter fun i : Fin p.support.length ↦
      ∃ hx : e i ∉ S, H.connectedComponentMk ⟨e i, hx⟩ = C).min' (hcomp_nonempty C)
  have hidx_spec : ∀ C : H.ConnectedComponent,
      ∃ hx : e (idx C) ∉ S, H.connectedComponentMk ⟨e (idx C), hx⟩ = C := fun C ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hcomp_nonempty C))).2
  have hidx_inj : Function.Injective idx := by
    intro C₁ C₂ hEq
    obtain ⟨hx₁, hC₁⟩ := hidx_spec C₁
    obtain ⟨hx₂, hC₂⟩ := hidx_spec C₂
    rw [← hC₁, ← hC₂]
    exact congrArg H.connectedComponentMk (Subtype.ext (congrArg e hEq))
  have hprev_mem_S : ∀ C : H.ConnectedComponent, 0 < (idx C).1 →
      e ⟨(idx C).1 - 1, by omega⟩ ∈ S := by
    intro C hpos
    by_contra hnot
    obtain ⟨hxC, hCC⟩ := hidx_spec C
    let prev : Fin p.support.length := ⟨(idx C).1 - 1, by omega⟩
    have hsup : p.support.length = p.length + 1 := Walk.length_support p
    have hadjG : G.Adj (e prev) (e (idx C)) := by
      have hidx_lt : (idx C).1 < p.length + 1 := hsup ▸ (idx C).2
      have hprev_val : prev.1 = (idx C).1 - 1 := rfl
      rw [he_apply, he_apply, show (idx C).1 = ((idx C).1 - 1) + 1 by omega]
      exact p.adj_getVert_succ (by omega)
    have hprev_mem : prev ∈ Finset.univ.filter fun i : Fin p.support.length ↦
        ∃ hx : e i ∉ S, H.connectedComponentMk ⟨e i, hx⟩ = C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hnot,
        (ConnectedComponent.eq.mpr
          (show H.Adj ⟨e prev, hnot⟩ ⟨e (idx C), hxC⟩ from hadjG).reachable).trans hCC⟩
    have hle : (idx C).1 ≤ prev.1 := Finset.min'_le _ prev hprev_mem
    dsimp only [prev] at hle
    omega
  constructor
  · let f : H.ConnectedComponent → Option S := fun C ↦
      if h0 : (idx C).1 = 0 then none
      else some ⟨e ⟨(idx C).1 - 1, by omega⟩, hprev_mem_S C (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro C₁ C₂ hEq
      dsimp only [f] at hEq
      rcases eq_or_ne (idx C₁).1 0 with h1 | h1 <;> rcases eq_or_ne (idx C₂).1 0 with h2 | h2
      · exact hidx_inj (Fin.ext (by omega))
      · simp [h1, h2] at hEq
      · simp [h1, h2] at hEq
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
        have hnat : (idx C₁).1 - 1 = (idx C₂).1 - 1 := congrArg Fin.val (e.injective hEq)
        exact hidx_inj (Fin.ext (by omega))
    simpa [Nat.card_eq_fintype_card,
      Fintype.card_option] using Nat.card_le_card_of_injective f hf_inj
  · intro huS
    have hpos : ∀ C : H.ConnectedComponent, 0 < (idx C).1 := by
      intro C
      by_contra h0
      obtain ⟨hxC, _⟩ := hidx_spec C
      apply hxC
      have hlt0 : 0 < p.support.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (idx C).2
      have hidx0 : idx C = ⟨0, hlt0⟩ := Fin.ext (show (idx C).1 = 0 by omega)
      rw [hidx0, he_apply, Walk.getVert_zero]
      exact huS
    let g : H.ConnectedComponent → S := fun C ↦
      ⟨e ⟨(idx C).1 - 1, by omega⟩, hprev_mem_S C (hpos C)⟩
    have hg_inj : Function.Injective g := by
      intro C₁ C₂ hEq
      have hnat : (idx C₁).1 - 1 = (idx C₂).1 - 1 :=
        congrArg Fin.val (e.injective (congrArg Subtype.val hEq))
      have hp1 := hpos C₁
      have hp2 := hpos C₂
      exact hidx_inj (Fin.ext (by omega))
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hg_inj

/-- If `G` admits a Hamiltonian path, then deleting any vertex subset `S` leaves at most
`S.card + 1` connected components. -/
theorem HasHamiltonianPath.card_connectedComponent_induce_compl_le
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.HasHamiltonianPath) (S : Finset V) :
    Nat.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card + 1 := by
  obtain ⟨_, _, p, hp⟩ := hG
  exact (card_connectedComponent_induce_compl_le_of_isHamiltonian_walk hp S).1

/-- `Fintype.card` version of `HasHamiltonianPath.card_connectedComponent_induce_compl_le`. -/
theorem HasHamiltonianPath.fintypeCard_connectedComponent_induce_compl_le
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.HasHamiltonianPath) (S : Finset V)
    [Fintype (G.induce {x : V | x ∉ S}).ConnectedComponent] :
    Fintype.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card + 1 := by
  simpa [Nat.card_eq_fintype_card] using hG.card_connectedComponent_induce_compl_le S

/-- If `p` is a Hamiltonian cycle in `G` and `S` is a nonempty subset of vertices, then deleting `S`
leaves at most `S.card` connected components. -/
theorem Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsHamiltonianCycle) {S : Finset V} (hS : S.Nonempty) :
    Nat.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hs₀_mem : s₀ ∈ p.support := hp.mem_support s₀
  exact (card_connectedComponent_induce_compl_le_of_isHamiltonian_walk
    ((hp.rotate hs₀_mem).isHamiltonian_dropLast) S).2 hs₀

/-- `Fintype.card` version of `Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le`. -/
theorem Walk.IsHamiltonianCycle.fintypeCard_connectedComponent_induce_compl_le
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsHamiltonianCycle) {S : Finset V} (hS : S.Nonempty)
    [Fintype (G.induce {x : V | x ∉ S}).ConnectedComponent] :
    Fintype.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card := by
  simpa [Nat.card_eq_fintype_card] using hp.card_connectedComponent_induce_compl_le hS

/-- If `G` is Hamiltonian and `S` is a nonempty subset of vertices, then deleting `S` leaves at most
`S.card` connected components. -/
theorem IsHamiltonian.card_connectedComponent_induce_compl_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) {S : Finset V} (hS : S.Nonempty) :
    Nat.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card := by
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
    obtain ⟨s₀, hs₀⟩ := hS
    have hemp : IsEmpty {x : V | x ∉ S} := ⟨fun ⟨x, hx⟩ ↦ hx (hu x ▸ hu s₀ ▸ hs₀)⟩
    have hempC : IsEmpty (G.induce {x : V | x ∉ S}).ConnectedComponent :=
      ⟨fun C ↦ let ⟨x, _⟩ := C.exists_rep; hemp.false x⟩
    simp
  · obtain ⟨_, p, hp⟩ := hG h1
    exact hp.card_connectedComponent_induce_compl_le hS

/-- `Fintype.card` version of `IsHamiltonian.card_connectedComponent_induce_compl_le`. -/
theorem IsHamiltonian.fintypeCard_connectedComponent_induce_compl_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) {S : Finset V} (hS : S.Nonempty)
    [Fintype (G.induce {x : V | x ∉ S}).ConnectedComponent] :
    Fintype.card (G.induce {x : V | x ∉ S}).ConnectedComponent ≤ S.card := by
  simpa [Nat.card_eq_fintype_card] using hG.card_connectedComponent_induce_compl_le hS

end ComponentRemoval

section CartesianProduct

private def zigzagCol (n k : ℕ) : ℕ :=
  if Even (k / n) then k % n else n - 1 - k % n

private lemma zigzagCol_lt {n k : ℕ} (hn : 1 ≤ n) : zigzagCol n k < n := by
  dsimp only [zigzagCol]; have hmod : k % n < n := Nat.mod_lt k hn; split_ifs <;> omega

private def combCol (n' t : ℕ) : ℕ :=
  if Even (t / n') then 1 + t % n' else n' - t % n'

private lemma combCol_bounds {n' t : ℕ} (hn' : 1 ≤ n') : 1 ≤ combCol n' t ∧ combCol n' t ≤ n' := by
  dsimp only [combCol]; have := Nat.mod_lt t hn'; split_ifs <;> omega

private lemma div_succ_of_mod_succ_lt {i n : ℕ} (h : i % n + 1 < n) : (i + 1) / n = i / n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  conv_lhs => rw [← Nat.div_add_mod i n]
  rw [show n * (i / n) + i % n + 1 = n * (i / n) + (i % n + 1) by ring,
    Nat.mul_add_div hn, Nat.div_eq_of_lt h, add_zero]

private lemma mod_succ_of_mod_succ_lt {i n : ℕ} (h : i % n + 1 < n) : (i + 1) % n = i % n + 1 := by
  conv_lhs => rw [← Nat.div_add_mod i n]
  rw [show n * (i / n) + i % n + 1 = n * (i / n) + (i % n + 1) by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private lemma div_succ_of_mod_succ_eq {i n : ℕ} (h : i % n + 1 = n) : (i + 1) / n = i / n + 1 := by
  have hn : 0 < n := by omega
  conv_lhs => rw [← Nat.div_add_mod i n]
  have h1 : n * (i / n) + i % n + 1 = n * (i / n + 1) + 0 := by
    calc n * (i / n) + i % n + 1 = n * (i / n) + (i % n + 1) := by ring
      _ = n * (i / n) + n := by rw [h]
      _ = n * (i / n + 1) + 0 := by ring
  rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt hn, add_zero]

private lemma mod_succ_of_mod_succ_eq {i n : ℕ} (h : i % n + 1 = n) : (i + 1) % n = 0 := by
  have hn : 0 < n := by omega
  conv_lhs => rw [← Nat.div_add_mod i n]
  have h1 : n * (i / n) + i % n + 1 = n * (i / n + 1) + 0 := by
    calc n * (i / n) + i % n + 1 = n * (i / n) + (i % n + 1) := by ring
      _ = n * (i / n) + n := by rw [h]
      _ = n * (i / n + 1) + 0 := by ring
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]

private lemma not_even_add_one_of_even {k : ℕ} (h : Even k) : ¬ Even (k + 1) := by
  rcases h with ⟨r, hr⟩; rintro ⟨s, hs⟩; omega

private lemma even_add_one_of_not_even {k : ℕ} (h : ¬ Even k) : Even (k + 1) := by
  obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp h; exact ⟨r + 1, by omega⟩

private lemma not_even_sub_one {m : ℕ} (hm : 2 ≤ m) (h : Even m) : ¬ Even (m - 1) := by
  rcases h with ⟨r, hr⟩; rintro ⟨s, hs⟩; omega

private lemma exists_walk_of_adj_seq {α : Type*} {G : SimpleGraph α} (f : ℕ → α) :
    ∀ (a d : ℕ), (∀ i, a ≤ i → i < a + d → G.Adj (f i) (f (i + 1))) →
      ∃ w : G.Walk (f a) (f (a + d)), w.length = d ∧ ∀ k ≤ d, w.getVert k = f (a + k)
  | a, 0, _ => ⟨.nil, rfl, fun k hk ↦ by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; simp⟩
  | a, d + 1, hadj => by
      obtain ⟨w', hlen', hget'⟩ :=
        exists_walk_of_adj_seq f (a + 1) d fun i hi1 hi2 ↦ hadj i (by omega) (by omega)
      refine ⟨(Walk.cons (hadj a (le_refl a) (by omega)) w').copy rfl (congrArg f (by omega)),
        by simp [hlen'], fun k hk ↦ ?_⟩
      rcases k with _ | k
      · simp
      · simp only [Walk.getVert_copy, Walk.getVert_cons_succ]; rw [hget' k (by omega)]
        exact congrArg f (by omega)

private lemma getVert_injOn_of_isPath {α : Type*} {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hEq : p.getVert i = p.getVert j) : i = j := by
  have hsup : p.support.length = p.length + 1 := Walk.length_support p
  have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
  have h1 : p.support[i]'(by omega) = p.support[j]'(by omega) := by
    rw [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj]; exact hEq
  exact congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨j, by omega⟩ h1)

private lemma isPath_of_getVert_injOn {α : Type*} {G : SimpleGraph α} {u v : α} (w : G.Walk u v)
    (hinj : ∀ i ≤ w.length, ∀ j ≤ w.length, w.getVert i = w.getVert j → i = j) : w.IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro i j hEq
  have hsup : w.support.length = w.length + 1 := Walk.length_support w
  have hi : w.getVert i.1 = w.support[i.1] := Walk.getVert_eq_support_getElem w (by omega)
  have hj : w.getVert j.1 = w.support[j.1] := Walk.getVert_eq_support_getElem w (by omega)
  exact Fin.ext (hinj i.1 (by omega) j.1 (by omega) (hi.trans (hEq.trans hj.symm)))

private lemma mem_edges_exists_getVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) {e : Sym2 α}, e ∈ w.edges →
      ∃ i < w.length, s(w.getVert i, w.getVert (i + 1)) = e
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons hadj w', e, he => by
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, heq⟩ := mem_edges_exists_getVert w' he'
        exact ⟨i + 1, by simp; omega, by simpa using heq⟩

private lemma isCycle_cons_of_isPath {α : Type*} {G : SimpleGraph α} {x y : α}
    (hadj : G.Adj x y) {w : G.Walk y x} (hw : w.IsPath)
    (hinj : ∀ i ≤ w.length, ∀ j ≤ w.length, w.getVert i = w.getVert j → i = j)
    (hlen : 2 ≤ w.length) :
    (Walk.cons hadj w).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp, by simpa using hw.support_nodup⟩
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
  refine ⟨?_, hw.isTrail.edges_nodup⟩
  intro hmem
  obtain ⟨i, hi, heq⟩ := mem_edges_exists_getVert w hmem
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := hinj i (by omega) w.length (le_refl _) (h1.trans w.getVert_length.symm); omega
  · have := hinj i (by omega) 0 (Nat.zero_le _) (h1.trans w.getVert_zero.symm)
    have := hinj (i + 1) (by omega) w.length (le_refl _) (h2.trans w.getVert_length.symm); omega

/-- The Cartesian box product `G □ H` of two graphs with Hamiltonian paths admits a Hamiltonian
path (constructed via a zig-zag snake traversal of the vertex grid). -/
theorem HasHamiltonianPath.boxProd {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasHamiltonianPath) (hH : H.HasHamiltonianPath) :
    (G □ H).HasHamiltonianPath := by
  obtain ⟨uG, _, pG, hpG⟩ := hG
  obtain ⟨uH, _, pH, hpH⟩ := hH
  let _ := hpG.fintype
  let _ := hpH.fintype
  obtain ⟨m, hm_card⟩ : ∃ m, Fintype.card V = m := ⟨_, rfl⟩
  obtain ⟨n, hn_card⟩ : ∃ n, Fintype.card W = n := ⟨_, rfl⟩
  have hm : 1 ≤ m := hm_card ▸ Fintype.card_pos_iff.mpr ⟨uG⟩
  have hn : 1 ≤ n := hn_card ▸ Fintype.card_pos_iff.mpr ⟨uH⟩
  have hpG_len : pG.length = m - 1 := hm_card ▸ hpG.length_eq
  have hpH_len : pH.length = n - 1 := hn_card ▸ hpH.length_eq
  let f : ℕ → V × W := fun k ↦ (pG.getVert (k / n), pH.getVert (zigzagCol n k))
  have hadj : ∀ i, 0 ≤ i → i < 0 + (m * n - 1) → (G □ H).Adj (f i) (f (i + 1)) := by
    intro i _ hi
    have hdiv_lt : i / n < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hmod_lt : i % n < n := Nat.mod_lt i (by omega)
    by_cases hwrap : i % n + 1 < n
    · have hdiv_eq : (i + 1) / n = i / n := div_succ_of_mod_succ_lt hwrap
      have hmod_eq : (i + 1) % n = i % n + 1 := mod_succ_of_mod_succ_lt hwrap
      change (G □ H).Adj (pG.getVert (i / n), pH.getVert (zigzagCol n i))
        (pG.getVert ((i + 1) / n), pH.getVert (zigzagCol n (i + 1)))
      rw [hdiv_eq, boxProd_adj_right]
      dsimp only [zigzagCol]; rw [hdiv_eq, hmod_eq]
      split_ifs with hev
      · exact pH.adj_getVert_succ (by omega)
      · rw [show n - 1 - i % n = (n - 1 - (i % n + 1)) + 1 by omega]
        exact (pH.adj_getVert_succ (by omega)).symm
    · have hmod_eq_top : i % n + 1 = n := by omega
      have hdiv_eq : (i + 1) / n = i / n + 1 := div_succ_of_mod_succ_eq hmod_eq_top
      have hmod_eq : (i + 1) % n = 0 := mod_succ_of_mod_succ_eq hmod_eq_top
      have hdiv1_lt : i / n + 1 < m := by
        rw [← hdiv_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hcol_eq : zigzagCol n (i + 1) = zigzagCol n i := by
        dsimp only [zigzagCol]; rw [hdiv_eq, hmod_eq]
        by_cases hev : Even (i / n)
        · simp only [hev, ↓reduceIte, not_even_add_one_of_even hev]; omega
        · simp only [hev, ↓reduceIte, even_add_one_of_not_even hev]; omega
      change (G □ H).Adj (pG.getVert (i / n), pH.getVert (zigzagCol n i))
        (pG.getVert ((i + 1) / n), pH.getVert (zigzagCol n (i + 1)))
      rw [hdiv_eq, hcol_eq, boxProd_adj_left]
      exact pG.adj_getVert_succ (by omega)
  obtain ⟨w, hw_len, hw_get⟩ := exists_walk_of_adj_seq f 0 (m * n - 1) hadj
  have hinj : ∀ i ≤ w.length, ∀ j ≤ w.length, w.getVert i = w.getVert j → i = j := by
    intro i hi j hj hEq
    rw [hw_get i (by omega), hw_get j (by omega)] at hEq
    simp only [Nat.zero_add] at hEq
    have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
    have hi' : i ≤ m * n - 1 := hw_len ▸ hi
    have hj' : j ≤ m * n - 1 := hw_len ▸ hj
    have hidiv : i / n < m := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hjdiv : j / n < m := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hdiv_eq : i / n = j / n :=
      getVert_injOn_of_isPath hpG.isPath (by omega) (by omega) (congrArg Prod.fst hEq)
    have hci_le : zigzagCol n i ≤ pH.length := by
      rw [hpH_len]; exact Nat.le_sub_one_of_lt (zigzagCol_lt (k := i) hn)
    have hcj_le : zigzagCol n j ≤ pH.length := by
      rw [hpH_len]; exact Nat.le_sub_one_of_lt (zigzagCol_lt (k := j) hn)
    have hcol_eq : zigzagCol n i = zigzagCol n j :=
      getVert_injOn_of_isPath hpH.isPath hci_le hcj_le (congrArg Prod.snd hEq)
    have hmod_eq : i % n = j % n := by
      dsimp only [zigzagCol] at hcol_eq; rw [hdiv_eq] at hcol_eq
      have hmi : i % n < n := Nat.mod_lt i hn
      have hmj : j % n < n := Nat.mod_lt j hn
      split_ifs at hcol_eq with h1
      · exact hcol_eq
      · omega
    have hi_decomp := Nat.div_add_mod i n
    have hj_decomp := Nat.div_add_mod j n
    rw [hdiv_eq] at hi_decomp; omega
  refine ⟨f 0, f (0 + (m * n - 1)), w, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨isPath_of_getVert_injOn w hinj, by rw [hw_len, Fintype.card_prod, hm_card, hn_card]⟩

private lemma exists_isHamiltonianCycle_boxProd_of_even_left
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasHamiltonianPath) (hH : H.HasHamiltonianPath)
    (hV : 1 < Fintype.card V) (hW : 1 < Fintype.card W)
    (heven : Even (Fintype.card V)) :
    ∃ v, ∃ c : (G □ H).Walk v v, c.IsHamiltonianCycle := by
  obtain ⟨_, _, pG, hpG⟩ := hG
  obtain ⟨_, _, pH, hpH⟩ := hH
  obtain ⟨m, hm_card⟩ : ∃ m, Fintype.card V = m := ⟨_, rfl⟩
  obtain ⟨n', hn_card⟩ : ∃ n', Fintype.card W = n' + 1 := ⟨Fintype.card W - 1, by omega⟩
  have hm : 2 ≤ m := hm_card ▸ hV
  have hn' : 1 ≤ n' := by omega
  have heven_m : Even m := hm_card ▸ heven
  have hpG_len : pG.length = m - 1 := hm_card ▸ hpG.length_eq
  have hpH_len : pH.length = n' := by have := hpH.length_eq; omega
  have hmn_decomp : m * (n' + 1) = m + m * n' := by ring
  let g : ℕ → V × W := fun k ↦
    if k < m then (pG.getVert k, pH.getVert 0)
    else (pG.getVert (m - 1 - (k - m) / n'), pH.getVert (combCol n' (k - m)))
  have hadj : ∀ i, 0 ≤ i → i < 0 + (m * (n' + 1) - 1) → (G □ H).Adj (g i) (g (i + 1)) := by
    intro i _ hi
    by_cases h1 : i + 1 < m
    · dsimp only [g]; simp only [show i < m by omega, h1, ↓reduceIte, boxProd_adj_left]
      exact pG.adj_getVert_succ (by omega)
    · by_cases h2 : i < m
      · dsimp only [g]; split_ifs
        rw [show i = m - 1 by omega, show m - 1 + 1 - m = 0 by omega, Nat.zero_div,
          Nat.sub_zero, show combCol n' 0 = 1 by simp [combCol], boxProd_adj_right]
        exact pH.adj_getVert_succ (by omega)
      · dsimp only [g]; simp only [h2, show ¬ i + 1 < m by omega, ↓reduceIte]
        rw [show i + 1 - m = (i - m) + 1 by omega]
        have ht_lt : (i - m) + 1 < m * n' := by omega
        have hq_lt : (i - m) / n' < m := (Nat.div_lt_iff_lt_mul hn').mpr (by omega)
        have hs_lt : (i - m) % n' < n' := Nat.mod_lt (i - m) hn'
        by_cases hwrap : (i - m) % n' + 1 < n'
        · have hdiv_eq : ((i - m) + 1) / n' = (i - m) / n' := div_succ_of_mod_succ_lt hwrap
          have hmod_eq : ((i - m) + 1) % n' = (i - m) % n' + 1 := mod_succ_of_mod_succ_lt hwrap
          rw [hdiv_eq, boxProd_adj_right]; dsimp only [combCol]; rw [hdiv_eq, hmod_eq]
          split_ifs with hev
          · rw [show 1 + ((i - m) % n' + 1) = (1 + (i - m) % n') + 1 by omega]
            exact pH.adj_getVert_succ (by omega)
          · rw [show n' - (i - m) % n' = (n' - ((i - m) % n' + 1)) + 1 by omega]
            exact (pH.adj_getVert_succ (by omega)).symm
        · have hs_top : (i - m) % n' + 1 = n' := by omega
          have hdiv_eq : ((i - m) + 1) / n' = (i - m) / n' + 1 := div_succ_of_mod_succ_eq hs_top
          have hmod_eq : ((i - m) + 1) % n' = 0 := mod_succ_of_mod_succ_eq hs_top
          have hq1_lt : (i - m) / n' + 1 < m := by
            rw [← hdiv_eq]; exact (Nat.div_lt_iff_lt_mul hn').mpr ht_lt
          have hcol_eq : combCol n' ((i - m) + 1) = combCol n' (i - m) := by
            dsimp only [combCol]; rw [hdiv_eq, hmod_eq]
            by_cases hev : Even ((i - m) / n')
            · simp only [hev, ↓reduceIte, not_even_add_one_of_even hev]; omega
            · simp only [hev, ↓reduceIte, even_add_one_of_not_even hev]; omega
          rw [hdiv_eq, hcol_eq, boxProd_adj_left,
            show m - 1 - (i - m) / n' = (m - 1 - ((i - m) / n' + 1)) + 1 by omega]
          have hstep_lt : m - 1 - ((i - m) / n' + 1) < pG.length := by
            rw [hpG_len]; exact Nat.sub_lt (by omega) (Nat.zero_lt_succ _)
          exact (pG.adj_getVert_succ hstep_lt).symm
  obtain ⟨w, hw_len, hw_get⟩ := exists_walk_of_adj_seq g 0 (m * (n' + 1) - 1) hadj
  have hinj : ∀ i ≤ w.length, ∀ j ≤ w.length, w.getVert i = w.getVert j → i = j := by
    intro i hi j hj hEq
    rw [hw_get i (by omega), hw_get j (by omega)] at hEq
    simp only [Nat.zero_add] at hEq
    by_cases him : i < m <;> by_cases hjm : j < m
    · dsimp only [g] at hEq; simp only [him, hjm, ↓reduceIte] at hEq
      exact getVert_injOn_of_isPath hpG.isPath (by omega) (by omega) (congrArg Prod.fst hEq)
    · dsimp only [g] at hEq; simp only [him, hjm, ↓reduceIte] at hEq
      have ⟨hc1, hc2⟩ := combCol_bounds (t := j - m) hn'
      have := getVert_injOn_of_isPath hpH.isPath (Nat.zero_le _) (by omega)
        (congrArg Prod.snd hEq); omega
    · dsimp only [g] at hEq; simp only [him, hjm, ↓reduceIte] at hEq
      have ⟨hc1, hc2⟩ := combCol_bounds (t := i - m) hn'
      have := getVert_injOn_of_isPath hpH.isPath (by omega) (Nat.zero_le _)
        (congrArg Prod.snd hEq); omega
    · dsimp only [g] at hEq; simp only [him, hjm, ↓reduceIte] at hEq
      have hi' : i ≤ m * (n' + 1) - 1 := hw_len ▸ hi
      have hj' : j ≤ m * (n' + 1) - 1 := hw_len ▸ hj
      have hqi : (i - m) / n' < m := (Nat.div_lt_iff_lt_mul hn').mpr (by omega)
      have hqj : (j - m) / n' < m := (Nat.div_lt_iff_lt_mul hn').mpr (by omega)
      have hri_le : m - 1 - (i - m) / n' ≤ pG.length := by rw [hpG_len]; exact Nat.sub_le _ _
      have hrj_le : m - 1 - (j - m) / n' ≤ pG.length := by rw [hpG_len]; exact Nat.sub_le _ _
      have hrow_eq := getVert_injOn_of_isPath hpG.isPath hri_le hrj_le
        (congrArg Prod.fst hEq)
      have hq_eq : (i - m) / n' = (j - m) / n' := by omega
      have hci_le : combCol n' (i - m) ≤ pH.length := by
        rw [hpH_len]; exact (combCol_bounds (t := i - m) hn').2
      have hcj_le : combCol n' (j - m) ≤ pH.length := by
        rw [hpH_len]; exact (combCol_bounds (t := j - m) hn').2
      have hcol_eq := getVert_injOn_of_isPath hpH.isPath hci_le hcj_le
        (congrArg Prod.snd hEq)
      have hs_eq : (i - m) % n' = (j - m) % n' := by
        dsimp only [combCol] at hcol_eq; rw [hq_eq] at hcol_eq
        have hsi := Nat.mod_lt (i - m) hn'; have hsj := Nat.mod_lt (j - m) hn'
        split_ifs at hcol_eq with h1 <;> omega
      have hdi := Nat.div_add_mod (i - m) n'; have hdj := Nat.div_add_mod (j - m) n'
      rw [hq_eq] at hdi; omega
  have hmn_ge : 4 ≤ m * (n' + 1) := Nat.mul_le_mul hm (show 2 ≤ n' + 1 by omega)
  have hlast_ge_m : ¬ (0 + (m * (n' + 1) - 1) < m) := by
    have : 2 * m ≤ m * (n' + 1) := by
      calc 2 * m = m * 2 := by ring
        _ ≤ m * (n' + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  have hlast_sub : 0 + (m * (n' + 1) - 1) - m = n' * (m - 1) + (n' - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have h1 : m * n' = n' * (m - 1) + n' := by
      calc m * n' = ((m - 1) + 1) * n' := by rw [← hm_eq]
        _ = n' * (m - 1) + n' := by ring
    omega
  have hlast_div : (0 + (m * (n' + 1) - 1) - m) / n' = m - 1 := by
    rw [hlast_sub, Nat.mul_add_div hn', Nat.div_eq_of_lt (by omega), add_zero]
  have hlast_mod : (0 + (m * (n' + 1) - 1) - m) % n' = n' - 1 := by
    rw [hlast_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hodd_m1 : ¬ Even (m - 1) := not_even_sub_one hm heven_m
  have hlast_val : g (0 + (m * (n' + 1) - 1)) = (pG.getVert 0, pH.getVert 1) := by
    dsimp only [g]; simp only [hlast_ge_m, ↓reduceIte, hlast_div, Nat.sub_self]
    dsimp only [combCol]; simp only [hlast_div, hlast_mod, hodd_m1, ↓reduceIte]
    rw [show n' - (n' - 1) = 1 by omega]
  have hzero_val : g 0 = (pG.getVert 0, pH.getVert 0) := by
    dsimp only [g]; simp only [show 0 < m by omega, ↓reduceIte]
  have hadj_close : (G □ H).Adj (g (0 + (m * (n' + 1) - 1))) (g 0) := by
    rw [hlast_val, hzero_val, boxProd_adj_right]; exact (pH.adj_getVert_succ (by omega)).symm
  let c : (G □ H).Walk (g (0 + (m * (n' + 1) - 1))) (g (0 + (m * (n' + 1) - 1))) :=
    Walk.cons hadj_close w
  refine ⟨g (0 + (m * (n' + 1) - 1)), c, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨isCycle_cons_of_isPath hadj_close (isPath_of_getVert_injOn w hinj) hinj (by omega), ?_⟩
  have hcard_prod : Fintype.card (V × W) = m * (n' + 1) := by
    rw [Fintype.card_prod, hm_card, hn_card]
  simp only [c, Walk.length_cons, hw_len, hcard_prod]; omega

/-- If `G` and `H` both admit Hamiltonian paths, `1 < Fintype.card V`, `1 < Fintype.card W`, and
at least one of `Fintype.card V` or `Fintype.card W` is even, then `G □ H` admits a Hamiltonian
cycle. -/
theorem exists_isHamiltonianCycle_boxProd_of_hasHamiltonianPath
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasHamiltonianPath) (hH : H.HasHamiltonianPath)
    (hV : 1 < Fintype.card V) (hW : 1 < Fintype.card W)
    (heven : Even (Fintype.card V) ∨ Even (Fintype.card W)) :
    ∃ v, ∃ c : (G □ H).Walk v v, c.IsHamiltonianCycle := by
  rcases heven with hVeven | hWeven
  · exact exists_isHamiltonianCycle_boxProd_of_even_left hG hH hV hW hVeven
  · obtain ⟨w, c, hc⟩ := exists_isHamiltonianCycle_boxProd_of_even_left hH hG hW hV hWeven
    let e := (SimpleGraph.boxProdComm (G := G) (H := H)).symm
    exact ⟨e w, c.map e.toHom, hc.map e.bijective⟩

/-- If `G` and `H` both admit Hamiltonian paths, `1 < Fintype.card V`, `1 < Fintype.card W`, and
at least one of `Fintype.card V` or `Fintype.card W` is even, then `G □ H` is Hamiltonian. -/
theorem IsHamiltonian.of_boxProd_hasHamiltonianPath
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasHamiltonianPath) (hH : H.HasHamiltonianPath)
    (hV : 1 < Fintype.card V) (hW : 1 < Fintype.card W)
    (heven : Even (Fintype.card V) ∨ Even (Fintype.card W)) :
    (G □ H).IsHamiltonian := by
  obtain ⟨_, c, hc⟩ := exists_isHamiltonianCycle_boxProd_of_hasHamiltonianPath hG hH hV hW heven
  exact hc.isHamiltonian

end CartesianProduct

section HypercubeGrayCode

private def hypercubeGraphCongr {m n : ℕ} (e : Fin m ≃ Fin n) :
    hypercubeGraph m ≃g hypercubeGraph n where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  map_rel_iff' := by
    simp only [hypercubeGraph_eq_hammingGraph]
    exact (hammingGraphCongr e (Equiv.refl Bool)).map_rel_iff'

private theorem hypercubeGraphCongr_apply {m n : ℕ} (e : Fin m ≃ Fin n)
    (x : Fin m → Bool) (i : Fin n) :
    hypercubeGraphCongr e x i = x (e.symm i) := rfl

/-- For every `1 ≤ n`, the hypercube graph `hypercubeGraph n` admits a Hamiltonian path from the
all-`false` vertex to the basis vector with a single `true` at coordinate `0` (constructed
inductively via reflected binary Gray codes). -/
theorem hypercubeGraph_exists_isHamiltonian_walk_zero_single {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : (hypercubeGraph n).Walk (fun _ ↦ false)
      (Function.update (fun _ ↦ false) ⟨0, by omega⟩ true),
    p.IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    let z : Fin 1 → Bool := fun _ ↦ false
    let o : Fin 1 → Bool := Function.update z ⟨0, by omega⟩ true
    have hadj : (hypercubeGraph 1).Adj z o := by
      rw [hypercubeGraph_adj_iff_exists_update_not]
      exact ⟨⟨0, by omega⟩, by ext i; fin_cases i; simp [z, o]⟩
    refine ⟨Walk.cons hadj .nil, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨Walk.IsPath.cons Walk.IsPath.nil ?_, by simp⟩
    simp only [Walk.support_nil, List.mem_singleton]
    intro hzo; have h0 := congrFun hzo ⟨0, by omega⟩; simp at h0
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    let f0 : Fin 1 → Bool := fun _ ↦ false
    let f1 : Fin 1 → Bool := fun _ ↦ true
    let emb0 := SimpleGraph.boxProdLeft (G := hypercubeGraph (m + 1)) (H := hypercubeGraph 1) f0
    let emb1 := SimpleGraph.boxProdLeft (G := hypercubeGraph (m + 1)) (H := hypercubeGraph 1) f1
    have hadj_f : (hypercubeGraph 1).Adj f0 f1 := by
      rw [hypercubeGraph_adj_iff_exists_update_not]
      exact ⟨⟨0, by omega⟩, by ext i; fin_cases i; simp [f0, f1]⟩
    have hadj_mid : (hypercubeGraph (m + 1) □ hypercubeGraph 1).Adj
        (emb0.toHom (Function.update (fun _ ↦ false) ⟨0, by omega⟩ true))
        (emb1.toHom (Function.update (fun _ ↦ false) ⟨0, by omega⟩ true)) :=
      boxProd_adj_right.mpr hadj_f
    let p₁ := p.map emb0.toHom
    let p₂ := p.reverse.map emb1.toHom
    let q := p₁.append (Walk.cons hadj_mid p₂)
    have hq_ham : q.IsHamiltonian := by
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        have hsup : q.support = p₁.support ++ p₂.support := by
          dsimp only [q]; rw [Walk.support_append, Walk.support_cons, List.tail_cons]
        rw [hsup, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [p₁]; rw [Walk.support_map]
          exact hp.isPath.support_nodup.map fun _ _ h ↦ (Prod.mk.inj h).1
        · dsimp only [p₂]; rw [Walk.support_map]
          exact hp.reverse.isPath.support_nodup.map fun _ _ h ↦ (Prod.mk.inj h).1
        · intro x hx y hy hxy
          dsimp only [p₁, p₂] at hx hy
          rw [Walk.support_map, List.mem_map] at hx hy
          obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
          have h0 := congrFun (Prod.mk.inj hxy).2 ⟨0, by omega⟩; simp [f0, f1] at h0
      · dsimp only [q, p₁, p₂]
        rw [Walk.length_append, Walk.length_cons, Walk.length_map, Walk.length_map,
          Walk.length_reverse, hp.length_eq]
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        simp [pow_succ]; omega
    let sw : Fin (m + 1 + 1) ≃ Fin (m + 1 + 1) := Equiv.swap ⟨0, by omega⟩ ⟨m + 1, by omega⟩
    let iso : (hypercubeGraph (m + 1) □ hypercubeGraph 1) ≃g hypercubeGraph (m + 1 + 1) :=
      (hypercubeGraphAddIsoBoxProd (m + 1) 1).symm.trans (hypercubeGraphCongr sw)
    have hstart : iso (emb0.toHom fun _ ↦ false) = fun _ ↦ false := by
      ext i
      rw [RelIso.trans_apply, hypercubeGraphCongr_apply, hypercubeGraphAddIsoBoxProd_symm_apply]
      dsimp only [emb0, SimpleGraph.Embedding.coe_toHom, SimpleGraph.boxProdLeft_apply,
        finSumFinEquiv, Equiv.coe_fn_symm_mk]
      rw [Function.comp_apply]
      by_cases hlt : (sw.symm i).1 < m + 1
      · rw [show sw.symm i = Fin.castAdd 1 ⟨(sw.symm i).1, hlt⟩ from Fin.ext rfl,
          Fin.addCases_left]
        rfl
      · have hge : m + 1 ≤ (sw.symm i).1 := Nat.le_of_not_lt hlt
        have hsub : (sw.symm i).1 - (m + 1) < 1 := by
          have hlt2 := (sw.symm i).2; omega
        rw [show sw.symm i = Fin.natAdd (m + 1) ⟨(sw.symm i).1 - (m + 1), hsub⟩ from
          Fin.ext (by dsimp; omega), Fin.addCases_right]
        rfl
    have hend : iso (emb1.toHom fun _ ↦ false) =
        Function.update (fun _ ↦ false) ⟨0, by omega⟩ true := by
      ext i
      rw [RelIso.trans_apply, hypercubeGraphCongr_apply, hypercubeGraphAddIsoBoxProd_symm_apply]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        rw [Function.update_self]
        dsimp only [emb1, SimpleGraph.Embedding.coe_toHom, SimpleGraph.boxProdLeft_apply,
          finSumFinEquiv, Equiv.coe_fn_symm_mk, sw]
        rw [Equiv.symm_swap, Equiv.swap_apply_left, Function.comp_apply,
          show (⟨m + 1, by omega⟩ : Fin (m + 1 + 1)) = Fin.natAdd (m + 1) ⟨0, by omega⟩ from
            Fin.ext (by simp), Fin.addCases_right]
        rfl
      · have hne_last : sw.symm i ≠ ⟨m + 1, by omega⟩ := by
          intro h
          have h' := (Equiv.symm_apply_eq sw).mp h
          dsimp only [sw] at h'
          rw [Equiv.swap_apply_right] at h'
          exact hi0 h'
        have hlt : (sw.symm i).1 < m + 1 := by
          have h1 := (sw.symm i).2
          have h2 : (sw.symm i).1 ≠ m + 1 := fun hv ↦ hne_last (Fin.ext hv)
          exact (Nat.lt_succ_iff_lt_or_eq.mp h1).resolve_right h2
        rw [Function.update_of_ne hi0]
        dsimp only [emb1, SimpleGraph.Embedding.coe_toHom, SimpleGraph.boxProdLeft_apply,
          finSumFinEquiv, Equiv.coe_fn_symm_mk]
        rw [Function.comp_apply,
          show sw.symm i = Fin.castAdd 1 ⟨(sw.symm i).1, hlt⟩ from Fin.ext rfl,
          Fin.addCases_left]
        rfl
    exact ⟨(q.map iso.toHom).copy hstart hend,
      Walk.isHamiltonian_copy.mpr ((Walk.isHamiltonian_map iso.bijective).mpr hq_ham)⟩

/-- Every `n`-dimensional hypercube graph `hypercubeGraph n` admits a Hamiltonian path. -/
theorem hypercubeGraph_hasHamiltonianPath (n : ℕ) : (hypercubeGraph n).HasHamiltonianPath := by
  rcases n with _ | n
  · exact hasHamiltonianPath_of_unique (hypercubeGraph 0)
  · obtain ⟨p, hp⟩ := hypercubeGraph_exists_isHamiltonian_walk_zero_single (n := n + 1) (by omega)
    exact ⟨_, _, p, hp⟩

/-- Every `n`-dimensional hypercube graph `hypercubeGraph n` with `2 ≤ n` admits a Hamiltonian
cycle. -/
theorem exists_isHamiltonianCycle_hypercubeGraph {n : ℕ} (hn : 2 ≤ n) :
    ∃ v, ∃ c : (hypercubeGraph n).Walk v v, c.IsHamiltonianCycle := by
  obtain ⟨m, rfl⟩ : ∃ m, n = (m + 1) + 1 := ⟨n - 2, by omega⟩
  let iso := hypercubeGraphAddIsoBoxProd (m + 1) 1
  have hcard1 : 1 < Fintype.card (Fin (m + 1) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have heven1 : Even (Fintype.card (Fin (m + 1) → Bool)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, mul_comm]
    exact even_two_mul _
  obtain ⟨v, c, hc⟩ := exists_isHamiltonianCycle_boxProd_of_hasHamiltonianPath
    (hypercubeGraph_hasHamiltonianPath (m + 1)) (hypercubeGraph_hasHamiltonianPath 1)
    hcard1 (by simp) (Or.inl heven1)
  exact ⟨iso.symm v, c.map iso.symm.toHom, hc.map iso.symm.bijective⟩

/-- Every `n`-dimensional hypercube graph `hypercubeGraph n` with `2 ≤ n` is Hamiltonian. -/
theorem hypercubeGraph_isHamiltonian {n : ℕ} (hn : 2 ≤ n) : (hypercubeGraph n).IsHamiltonian := by
  obtain ⟨_, c, hc⟩ := exists_isHamiltonianCycle_hypercubeGraph hn
  exact hc.isHamiltonian

end HypercubeGrayCode

section Witnesses

private lemma card_connectedComponent_apexCone_bot_compl (k : ℕ) :
    k ≤ Nat.card ((apexCone (⊥ : SimpleGraph (Fin k))).induce
      {x : Option (Fin k) | x ∉ ({none} : Finset (Option (Fin k)))}).ConnectedComponent := by
  set G' := (apexCone (⊥ : SimpleGraph (Fin k))).induce
    {x : Option (Fin k) | x ∉ ({none} : Finset (Option (Fin k)))}
  let emb : Fin k → G'.ConnectedComponent := fun i ↦
    G'.connectedComponentMk ⟨some i, by simp⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hEq
    obtain ⟨w⟩ := ConnectedComponent.exact hEq
    cases w with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      rcases y with ⟨_ | m, hm⟩
      · simp at hm
      · exact False.elim hadj
  simpa using Nat.card_le_card_of_injective emb hemb_inj

/-- The star graph `K_{1, 3} = apexCone (⊥ : SimpleGraph (Fin 3))` has no Hamiltonian path:
deleting the center vertex `none` leaves three isolated components, exceeding `1 + 1 = 2`. -/
theorem not_hasHamiltonianPath_apexCone_bot_fin_three :
    ¬ (apexCone (⊥ : SimpleGraph (Fin 3))).HasHamiltonianPath := by
  intro hham
  have hle := hham.card_connectedComponent_induce_compl_le ({none} : Finset (Option (Fin 3)))
  have h3 := card_connectedComponent_apexCone_bot_compl 3
  simp only [Finset.card_singleton] at hle
  omega

/-- The star graph `K_{1, 3} = apexCone (⊥ : SimpleGraph (Fin 3))` is not Hamiltonian. -/
theorem not_isHamiltonian_apexCone_bot_fin_three :
    ¬ (apexCone (⊥ : SimpleGraph (Fin 3))).IsHamiltonian :=
  fun h ↦ not_hasHamiltonianPath_apexCone_bot_fin_three h.hasHamiltonianPath

/-- The path graph `P_3 = apexCone (⊥ : SimpleGraph (Fin 2))` admits a Hamiltonian path, showing
that the component-removal bound `c(G - S) ≤ |S| + 1` is sharp (`2 ≤ 1 + 1`). -/
theorem hasHamiltonianPath_apexCone_bot_fin_two :
    (apexCone (⊥ : SimpleGraph (Fin 2))).HasHamiltonianPath := by
  rw [hasHamiltonianPath_iff_apexCone_isHamiltonian (by simp)]
  let G := apexCone (apexCone (⊥ : SimpleGraph (Fin 2)))
  let v0 : Option (Option (Fin 2)) := none
  let v1 : Option (Option (Fin 2)) := some (some 0)
  let v2 : Option (Option (Fin 2)) := some none
  let v3 : Option (Option (Fin 2)) := some (some 1)
  let c : G.Walk v0 v0 :=
    .cons (show G.Adj v0 v1 from trivial)
      (.cons (show G.Adj v1 v2 from trivial)
        (.cons (show G.Adj v2 v3 from trivial)
          (.cons (show G.Adj v3 v0 from trivial) .nil)))
  have hc : c.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨?_, by simp [c]⟩
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], ?_⟩
    · rw [Walk.isTrail_def]; dsimp only [c, v0, v1, v2, v3]; decide +revert
    · dsimp only [c, v0, v1, v2, v3]; decide +revert
  exact hc.isHamiltonian

/-- The path graph `P_3 = apexCone (⊥ : SimpleGraph (Fin 2))` is not Hamiltonian, showing that
removing a single vertex can leave two components when no Hamiltonian cycle exists. -/
theorem not_isHamiltonian_apexCone_bot_fin_two :
    ¬ (apexCone (⊥ : SimpleGraph (Fin 2))).IsHamiltonian := by
  intro hham
  have hle := hham.card_connectedComponent_induce_compl_le
    (S := ({none} : Finset (Option (Fin 2)))) (Finset.singleton_nonempty none)
  have h2 := card_connectedComponent_apexCone_bot_compl 2
  simp only [Finset.card_singleton] at hle
  omega

/-- The 3-dimensional hypercube graph `Q_3` is Hamiltonian. -/
theorem isHamiltonian_hypercubeGraph_three : (hypercubeGraph 3).IsHamiltonian :=
  hypercubeGraph_isHamiltonian (by decide)

/-- The Cartesian box product `cycleGraph 3 □ cycleGraph 4` of an odd cycle and an even cycle is
Hamiltonian. -/
theorem isHamiltonian_boxProd_cycleGraph_three_four :
    (cycleGraph 3 □ cycleGraph 4).IsHamiltonian :=
  IsHamiltonian.of_boxProd_hasHamiltonianPath
    (isHamiltonian_cycleGraph (by decide)).hasHamiltonianPath
    (isHamiltonian_cycleGraph (by decide)).hasHamiltonianPath
    (by decide) (by decide) (Or.inr ⟨2, rfl⟩)

end Witnesses

end SimpleGraph
