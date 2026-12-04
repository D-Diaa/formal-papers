module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Structural.StrongCondensation
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Structural Tournament Theory: Condensation, Kings, Rédei, Camion–Moon, and Landau Majorization

This module develops structural tournament theorems on canonical `Digraph V` carriers for arbitrary
universe-polymorphic and finite vertex types, bridging `Digraph.Structural.StrongCondensation`,
`Digraph.Tournament`, and vertex-list directed paths and cycles (`Digraph.DirectedPathCycle`):

1. **Tournament digraphs, degree sums, and transitive condensation**:
   the direct adjacency predicate `Digraph.Structural.IsTournamentDigraph`, exact equivalence with
   `Digraph.IsTournament`, converse/induced/isomorphism invariance, out-degree and in-degree sums
   `∑ v, D.outDegree v = (Fintype.card V).choose 2`, and the tournament condensation decomposition:
   the condensation of any tournament is a transitive tournament with complete inter-component
   dominance and unique source and sink strongly connected components on finite nonempty sets.
2. **Landau's king theorem**:
   every maximum-out-degree vertex in a finite tournament reaches every vertex in at most two steps
   (`Digraph.Structural.landau_king_exists`), and every king of an arbitrary tournament belongs to
   a source component of its condensation digraph.
3. **Rédei's Hamiltonian dipath theorem**:
   vertex-list Hamiltonian directed paths (`Digraph.Structural.IsHamiltonianDipath`), Rédei's
   existence theorem (`Digraph.Structural.redei_hamiltonian_dipath`), and uniqueness of the
   Hamiltonian directed path in every finite nonempty transitive tournament.
4. **Camion–Moon pancyclicity and Hamiltonian dicycle theorem**:
   vertex-pancyclicity (`Digraph.Structural.IsVertexPancyclic`) and vertex-list Hamiltonian
   directed cycles (`Digraph.Structural.IsHamiltonianDicycle`), Moon–Camion's theorem
   (`Digraph.Structural.camion_hamiltonian_dicycle`), and equivalence with strong connectivity on
   at least three vertices.
5. **Landau's score-sequence majorization theorem and strong-tournament criterion**:
   Landau majorization (`Digraph.Structural.IsLandauScoreSeq`,
   `Digraph.Structural.landau_score_sequence_iff`, `landau_score_sequence_subset_iff`), together
   with the strict-prefix characterization of strongly connected tournaments
   (`Digraph.Structural.isStronglyConnected_iff_strict_landau_prefix`).
6. **Non-vacuity and separating witnesses**:
   explicit three-vertex cyclic tournament and four-vertex non-strong tournament separating
   Hamiltonian dipaths from Hamiltonian dicycles and weak from strict Landau majorization.

## Main declarations

- `Digraph.Structural.IsTournamentDigraph`,
  `Digraph.Structural.isTournamentDigraph_iff_isTournament`,
  `Digraph.Structural.IsTournamentDigraph.sum_outDegree_eq_choose_two`,
  `Digraph.Structural.IsTournamentDigraph.condensation_all_arcs`,
  `Digraph.Structural.IsTournamentDigraph.condensation_isTournamentDigraph`,
  `Digraph.Structural.IsTournamentDigraph.condensation_isTrans`,
  `Digraph.Structural.IsTournamentDigraph.existsUnique_source_condensationVert`,
  `Digraph.Structural.IsTournamentDigraph.existsUnique_sink_condensationVert`
- `Digraph.Structural.IsTournamentDigraph.isKing_of_max_outDegree`,
  `Digraph.Structural.landau_king_exists`,
  `Digraph.Structural.king_condensation_isSource`
- `Digraph.Structural.IsHamiltonianDipath`, `Digraph.Structural.redei_hamiltonian_dipath`,
  `Digraph.Structural.redei_hamiltonian_dipath_length`,
  `Digraph.Structural.IsTournamentDigraph.unique_hamiltonian_dipath_of_isTrans`
- `Digraph.Structural.IsVertexPancyclic`, `Digraph.Structural.IsHamiltonianDicycle`,
  `Digraph.Structural.moon_vertex_pancyclic`, `Digraph.Structural.camion_hamiltonian_dicycle`,
  `Digraph.Structural.camion_hamiltonian_dicycle_iff`
- `Digraph.Structural.IsLandauScoreSeq`, `Digraph.Structural.landau_score_sequence_iff`,
  `Digraph.Structural.landau_score_sequence_subset_iff`,
  `Digraph.Structural.isStronglyConnected_iff_strict_landau_prefix`
- `Digraph.Structural.nonStrongTournamentFinFour`
-/

public section

open Finset Function Relation

namespace Digraph.Structural

/-! ### 1. Tournament Digraphs, Out-Degree Sum, and Condensation Decomposition -/

section TournamentBasics
variable {V W : Type*}

/-- A digraph `D` on `V` is a tournament digraph if it is loopless and between every pair of
distinct vertices exactly one directed arc is present. -/
def IsTournamentDigraph (D : Digraph V) : Prop :=
  D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)

/-- Definitional unfolding of `IsTournamentDigraph`. -/
lemma isTournamentDigraph_def (D : Digraph V) :
    IsTournamentDigraph D = (D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)) := by
  rfl

/-- Characterization of `IsTournamentDigraph`. -/
@[grind =] theorem isTournamentDigraph_iff {D : Digraph V} :
    IsTournamentDigraph D ↔ D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u) := by
  rfl

/-- `IsTournamentDigraph D` is equivalent to `Digraph.IsTournament D`. -/
theorem isTournamentDigraph_iff_isTournament {D : Digraph V} :
    IsTournamentDigraph D ↔ D.IsTournament :=
  isTournament_iff_isLoopless_and_forall_ne.symm

/-- Extract `D.IsTournament` from `IsTournamentDigraph D`. -/
theorem IsTournamentDigraph.isTournament {D : Digraph V} (hD : IsTournamentDigraph D) :
    D.IsTournament :=
  isTournamentDigraph_iff_isTournament.mp hD

/-- Every tournament digraph is loopless. -/
theorem IsTournamentDigraph.isLoopless {D : Digraph V} (hD : IsTournamentDigraph D) :
    D.IsLoopless := hD.1

/-- Every tournament digraph is oriented (asymmetric). -/
theorem IsTournamentDigraph.isOriented {D : Digraph V} (hD : IsTournamentDigraph D) :
    D.IsOriented := hD.isTournament.isOriented

/-- Between distinct vertices of a tournament digraph, at least one arc is present. -/
theorem IsTournamentDigraph.adj_or_adj {D : Digraph V} (hD : IsTournamentDigraph D) {u v : V}
    (hne : u ≠ v) : D.Adj u v ∨ D.Adj v u :=
  hD.isTournament.adj_or_adj hne

/-- Between distinct vertices of a tournament digraph, `(u, v)` is an arc iff `(v, u)` is not. -/
theorem IsTournamentDigraph.adj_iff_not_adj {D : Digraph V} (hD : IsTournamentDigraph D) {u v : V}
    (hne : u ≠ v) : D.Adj u v ↔ ¬ D.Adj v u :=
  hD.2 hne

/-- Reversing all arcs preserves and reflects `IsTournamentDigraph`. -/
@[simp] theorem isTournamentDigraph_reverse_iff {D : Digraph V} :
    IsTournamentDigraph D.reverse ↔ IsTournamentDigraph D := by
  rw [isTournamentDigraph_iff_isTournament, isTournamentDigraph_iff_isTournament,
    isTournament_reverse_iff]

/-- Every induced subdigraph of a tournament digraph is a tournament digraph. -/
theorem IsTournamentDigraph.induce {D : Digraph V} (hD : IsTournamentDigraph D) (S : Set V) :
    IsTournamentDigraph (D.induce S) :=
  isTournamentDigraph_iff_isTournament.mpr (hD.isTournament.induce S)

/-- Digraph isomorphisms preserve and reflect `IsTournamentDigraph`. -/
theorem iso_isTournamentDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsTournamentDigraph D ↔ IsTournamentDigraph E := by
  rw [isTournamentDigraph_iff_isTournament, isTournamentDigraph_iff_isTournament,
    φ.isTournament_iff]

/-- At every vertex of a finite tournament digraph, `outDegree v + inDegree v = |V| - 1`. -/
theorem IsTournamentDigraph.outDegree_add_inDegree [Fintype V] {D : Digraph V}
    (hD : IsTournamentDigraph D) (v : V) :
    D.outDegree v + D.inDegree v = Fintype.card V - 1 :=
  hD.isTournament.outDegree_add_inDegree v

/-- The sum of all out-degrees in a finite tournament digraph equals `(Fintype.card V).choose 2`.
-/
theorem IsTournamentDigraph.sum_outDegree_eq_choose_two [Fintype V] {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    ∑ v : V, D.outDegree v = (Fintype.card V).choose 2 := by
  rw [sum_outDegree_eq_arcCount, hD.isTournament.arcCount_eq_choose_two]

/-- The sum of all in-degrees in a finite tournament digraph equals `(Fintype.card V).choose 2`.
-/
theorem IsTournamentDigraph.sum_inDegree_eq_choose_two [Fintype V] {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    ∑ v : V, D.inDegree v = (Fintype.card V).choose 2 := by
  rw [sum_inDegree_eq_arcCount, hD.isTournament.arcCount_eq_choose_two]

/-- **Complete inter-component dominance**: if `c₁ → c₂` is an arc in the condensation of a
tournament `D`, then every vertex in the fiber of `c₁` dominates every vertex in the fiber of `c₂`.
-/
theorem IsTournamentDigraph.condensation_all_arcs {D : Digraph V} (hD : IsTournamentDigraph D)
    {c₁ c₂ : CondensationVert D} (hc : (condensationDigraph D).Adj c₁ c₂)
    {u v : V} (hu : u ∈ condensationFiber D c₁) (hv : v ∈ condensationFiber D c₂) :
    D.Adj u v := by
  obtain ⟨hne, u₀, v₀, hu₀, hv₀, hu₀v₀⟩ := (condensationDigraph_adj D c₁ c₂).mp hc
  rw [mem_condensationFiber] at hu hv
  have huv_ne : u ≠ v := fun heq ↦ hne (hu.symm.trans ((congrArg _ heq).trans hv))
  refine (hD.adj_iff_not_adj huv_ne).mpr fun hvu ↦ hne ?_
  have hv₀v : ReflTransGen D.Adj v₀ v := (condensationMk_eq_iff.mp (hv₀.trans hv.symm)).1
  have huu₀ : ReflTransGen D.Adj u u₀ := (condensationMk_eq_iff.mp (hu.trans hu₀.symm)).1
  have hv₀u₀ : ReflTransGen D.Adj v₀ u₀ := (hv₀v.tail hvu).trans huu₀
  exact hu₀.symm.trans ((condensationMk_eq_iff.mpr ⟨.single hu₀v₀, hv₀u₀⟩).trans hv₀)

/-- The condensation digraph of any tournament digraph is itself a tournament digraph. -/
theorem IsTournamentDigraph.condensation_isTournamentDigraph {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    IsTournamentDigraph (condensationDigraph D) := by
  refine ⟨condensationDigraph_isLoopless D, fun c₁ c₂ hne ↦ ?_⟩
  refine ⟨fun h₁₂ ↦ (condensationDigraph_isOriented D).not_adj_symm h₁₂, fun hnot ↦ ?_⟩
  obtain ⟨u, hu⟩ := condensationFiber_nonempty D c₁
  obtain ⟨v, hv⟩ := condensationFiber_nonempty D c₂
  rw [mem_condensationFiber] at hu hv
  have huv_ne : u ≠ v := fun heq ↦ hne (hu.symm.trans ((congrArg _ heq).trans hv))
  rcases hD.adj_or_adj huv_ne with huv | hvu
  · exact (condensationDigraph_adj D c₁ c₂).mpr ⟨hne, u, v, hu, hv, huv⟩
  · exact (hnot ((condensationDigraph_adj D c₂ c₁).mpr ⟨hne.symm, v, u, hv, hu, hvu⟩)).elim

/-- The condensation digraph of any tournament digraph is transitive (a transitive tournament). -/
theorem IsTournamentDigraph.condensation_isTrans {D : Digraph V} (hD : IsTournamentDigraph D) :
    IsTrans (CondensationVert D) (condensationDigraph D).Adj :=
  (hD.condensation_isTournamentDigraph.isTournament.isTrans_iff_irrefl_transGen).mpr
    (condensationDigraph_isAcyclic D)

/-- Every finite nonempty tournament digraph has a unique source strongly connected component. -/
theorem IsTournamentDigraph.existsUnique_source_condensationVert [Finite V] [Nonempty V]
    {D : Digraph V} (hD : IsTournamentDigraph D) :
    ∃! c : CondensationVert D, (condensationDigraph D).IsSource c := by
  obtain ⟨c, hc⟩ := exists_source_condensationVert D
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  by_contra hne
  rcases hD.condensation_isTournamentDigraph.adj_or_adj hne with hcc' | hc'c
  · exact (isSource_iff.mp hc) c' hcc'
  · exact (isSource_iff.mp hc') c hc'c

/-- Every finite nonempty tournament digraph has a unique sink strongly connected component. -/
theorem IsTournamentDigraph.existsUnique_sink_condensationVert [Finite V] [Nonempty V]
    {D : Digraph V} (hD : IsTournamentDigraph D) :
    ∃! c : CondensationVert D, (condensationDigraph D).IsSink c := by
  obtain ⟨c, hc⟩ := exists_sink_condensationVert D
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  by_contra hne
  rcases hD.condensation_isTournamentDigraph.adj_or_adj hne with hcc' | hc'c
  · exact (isSink_iff.mp hc') c hcc'
  · exact (isSink_iff.mp hc) c' hc'c

end TournamentBasics

/-! ### 2. Landau's King Theorem -/

section LandauKing
variable {V : Type*}

/-- Every vertex of maximum out-degree in a finite tournament digraph is a king (reaches every
vertex in at most two directed steps). -/
theorem IsTournamentDigraph.isKing_of_max_outDegree [Fintype V] {D : Digraph V}
    (hD : IsTournamentDigraph D) {v : V} (hv : ∀ w : V, D.outDegree w ≤ D.outDegree v) :
    D.IsKing v :=
  hD.isTournament.isKing_of_forall_outDegree_le hv

/-- **Landau's king theorem**: every finite nonempty tournament digraph has a maximum-out-degree
vertex `v` that reaches every vertex `w` in at most two directed steps
(`w = v ∨ D.Adj v w ∨ ∃ u, D.Adj v u ∧ D.Adj u w`). -/
theorem landau_king_exists [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    ∃ v : V, (∀ w : V, D.outDegree w ≤ D.outDegree v) ∧
      ∀ w : V, w = v ∨ D.Adj v w ∨ ∃ u : V, D.Adj v u ∧ D.Adj u w := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ D.outDegree Finset.univ_nonempty
  have hmax : ∀ w : V, D.outDegree w ≤ D.outDegree v := fun w ↦ hv w (Finset.mem_univ w)
  exact ⟨v, hmax, isKing_iff.mp (hD.isKing_of_max_outDegree hmax)⟩

/-- Every king of a digraph (finite or infinite) lies in a source component of its condensation
digraph. -/
theorem king_condensation_isSource {D : Digraph V} {v : V} (hv : D.IsKing v) :
    (condensationDigraph D).IsSource (condensationMk D v) := by
  rw [isSource_iff]
  intro c hc
  obtain ⟨w, hw⟩ := condensationFiber_nonempty D c
  rw [mem_condensationFiber] at hw
  have hreach_vw : ReflTransGen D.Adj v w := by
    rcases isKing_iff.mp hv w with rfl | hvw | ⟨u, hvu, huw⟩
    · exact .refl
    · exact .single hvw
    · exact (ReflTransGen.single hvu).tail huw
  have hreach_c : ReflTransGen (condensationDigraph D).Adj (condensationMk D v) c := by
    rw [← hw]
    exact condensationDigraph_reflTransGen_iff.mpr hreach_vw
  exact condensationDigraph_isAcyclic D c
    (TransGen.head'_iff.mpr ⟨condensationMk D v, hc, hreach_c⟩)

end LandauKing

/-! ### 3. Rédei's Hamiltonian Dipath Theorem -/

section RedeiHamiltonianDipath
variable {V : Type*}

/-- A list `P : List V` is a Hamiltonian directed path in `D` if it is a simple directed path
visiting every vertex of `V`. -/
def IsHamiltonianDipath (D : Digraph V) (P : List V) : Prop :=
  D.IsDirectedPath P ∧ ∀ v : V, v ∈ P

/-- Definitional unfolding of `IsHamiltonianDipath`. -/
lemma isHamiltonianDipath_def (D : Digraph V) (P : List V) :
    IsHamiltonianDipath D P = (D.IsDirectedPath P ∧ ∀ v : V, v ∈ P) := by rfl

/-- Characterization of `IsHamiltonianDipath`. -/
@[simp, grind =] theorem isHamiltonianDipath_iff {D : Digraph V} {P : List V} :
    IsHamiltonianDipath D P ↔ D.IsDirectedPath P ∧ ∀ v : V, v ∈ P := by rfl

/-- Every Hamiltonian directed path in a finite digraph has vertex length `Fintype.card V`. -/
theorem IsHamiltonianDipath.length_eq_card [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsHamiltonianDipath D P) : P.length = Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup hP.1.nodup]
  have huniv : P.toFinset = Finset.univ := by
    ext v; simp [hP.2 v]
  rw [huniv, Finset.card_univ]

/-- **Rédei's theorem**: every finite nonempty tournament digraph admits a Hamiltonian directed
path. -/
theorem redei_hamiltonian_dipath [Finite V] [Nonempty V] {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    ∃ P : List V, IsHamiltonianDipath D P := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨P, hnd, hmem, hlen, hchain⟩ := hD.isTournament.exists_hamiltonian_chain
  have hne : P ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    exact Fintype.card_ne_zero hlen.symm
  exact ⟨P, ⟨hne, hnd, hchain⟩, hmem⟩

/-- Length-explicit form of Rédei's theorem: every finite nonempty tournament digraph admits a
Hamiltonian directed path of length `Fintype.card V`. -/
theorem redei_hamiltonian_dipath_length [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : IsTournamentDigraph D) :
    ∃ P : List V, IsHamiltonianDipath D P ∧ P.length = Fintype.card V := by
  obtain ⟨P, hP⟩ := redei_hamiltonian_dipath hD
  exact ⟨P, hP, hP.length_eq_card⟩

/-- A finite nonempty transitive tournament digraph has a unique Hamiltonian directed path. -/
theorem IsTournamentDigraph.unique_hamiltonian_dipath_of_isTrans [Finite V] [Nonempty V]
    {D : Digraph V} (hD : IsTournamentDigraph D) (htrans : IsTrans V D.Adj) :
    ∃! P : List V, IsHamiltonianDipath D P := by
  obtain ⟨P, hP⟩ := redei_hamiltonian_dipath hD
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  have hperm : Q.Perm P :=
    (List.perm_ext_iff_of_nodup hQ.1.nodup hP.1.nodup).mpr fun v ↦ ⟨fun _ ↦ hP.2 v, fun _ ↦ hQ.2 v⟩
  have hQpair : Q.Pairwise D.Adj := List.isChain_iff_pairwise.mp hQ.1.isChain
  have hPpair : P.Pairwise D.Adj := List.isChain_iff_pairwise.mp hP.1.isChain
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ (hD.isOriented.not_adj_symm h₁ h₂).elim)
    hQpair hPpair hperm

end RedeiHamiltonianDipath

/-! ### 4. Camion–Moon Pancyclicity and Hamiltonian Dicycle Theorem -/

section CamionMoon
variable {V : Type*}

/-- A finite digraph `D` is vertex-pancyclic if every vertex lies on a simple directed cycle of
every length `k` with `3 ≤ k ≤ Fintype.card V`. -/
def IsVertexPancyclic [Fintype V] (D : Digraph V) : Prop :=
  ∀ (v : V) (k : ℕ), 3 ≤ k → k ≤ Fintype.card V →
    ∃ C : List V, D.IsDirectedCycle C ∧ v ∈ C ∧ C.length = k

/-- Definitional unfolding of `IsVertexPancyclic`. -/
lemma isVertexPancyclic_def [Fintype V] (D : Digraph V) :
    IsVertexPancyclic D =
      ∀ (v : V) (k : ℕ), 3 ≤ k → k ≤ Fintype.card V →
        ∃ C : List V, D.IsDirectedCycle C ∧ v ∈ C ∧ C.length = k := by rfl

/-- Characterization of `IsVertexPancyclic`. -/
@[simp, grind =] theorem isVertexPancyclic_iff [Fintype V] {D : Digraph V} :
    IsVertexPancyclic D ↔
      ∀ (v : V) (k : ℕ), 3 ≤ k → k ≤ Fintype.card V →
        ∃ C : List V, D.IsDirectedCycle C ∧ v ∈ C ∧ C.length = k := by rfl

/-- A list `C : List V` is a Hamiltonian directed cycle in `D` if it is a simple directed cycle
visiting every vertex of `V`. -/
def IsHamiltonianDicycle (D : Digraph V) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C

/-- Definitional unfolding of `IsHamiltonianDicycle`. -/
lemma isHamiltonianDicycle_def (D : Digraph V) (C : List V) :
    IsHamiltonianDicycle D C = (D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C) := by rfl

/-- Characterization of `IsHamiltonianDicycle`. -/
@[simp, grind =] theorem isHamiltonianDicycle_iff {D : Digraph V} {C : List V} :
    IsHamiltonianDicycle D C ↔ D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C := by rfl

/-- On a finite vertex type, a directed cycle is Hamiltonian if and only if its vertex length
equals `Fintype.card V`. -/
theorem isHamiltonianDicycle_iff_length_eq_card [Fintype V] {D : Digraph V} {C : List V} :
    IsHamiltonianDicycle D C ↔ D.IsDirectedCycle C ∧ C.length = Fintype.card V := by
  classical
  refine and_congr_right fun hC ↦ ⟨fun hmem ↦ ?_, fun hlen v ↦ ?_⟩
  · rw [← List.toFinset_card_of_nodup hC.nodup]
    have huniv : C.toFinset = Finset.univ := by ext v; simp [hmem v]
    rw [huniv, Finset.card_univ]
  · have huniv : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hC.nodup).trans hlen)
    exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)

/-- Existence of a vertex-list Hamiltonian directed cycle coincides with
`Digraph.HasDirectedHamiltonCycle`. -/
theorem exists_isHamiltonianDicycle_iff [Fintype V] {D : Digraph V} :
    (∃ C : List V, IsHamiltonianDicycle D C) ↔ D.HasDirectedHamiltonCycle := by
  simp_rw [isHamiltonianDicycle_iff_length_eq_card]
  exact exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle

/-- Convert a closed `TauCeti.ArrowWalk` satisfying `IsCycle` into a vertex-list
`Digraph.IsDirectedCycle` containing its basepoint and preserving its arc length. -/
private lemma arrowWalk_isCycle_to_isDirectedCycle {D : Digraph V} {v : V}
    (c : TauCeti.ArrowWalk D.AdjHom v v) (hc : c.IsCycle) :
    ∃ C : List V, D.IsDirectedCycle C ∧ v ∈ C ∧ C.length = c.length := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  have htail_nd : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
  cases c with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | @cons x _ q e =>
    have hq_verts_len : (TauCeti.ArrowWalk.vertices q).length = TauCeti.ArrowWalk.length q + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ q
    have hverts_eq : TauCeti.ArrowWalk.vertices (q.cons e) =
        TauCeti.ArrowWalk.vertices q ++ [v] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have hq_head : (TauCeti.ArrowWalk.vertices q).head? = some v := by
      have : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b), p.vertices.head? = some a := by
        intro a b p
        induction p with
        | nil => simp [TauCeti.ArrowWalk.vertices]
        | cons q' e' ih =>
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.head?_append_of_ne_nil]
          · exact ih
          · intro hnil
            have hl : (TauCeti.ArrowWalk.vertices q').length = TauCeti.ArrowWalk.length q' + 1 :=
              @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ q'
            rw [hnil, List.length_nil] at hl
            omega
      exact this q
    have hq_last : (TauCeti.ArrowWalk.vertices q).getLast? = some x := by
      have : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b), p.vertices.getLast? = some b := by
        intro a b p
        induction p with
        | nil => simp [TauCeti.ArrowWalk.vertices]
        | cons _ _ _ =>
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp
      exact this q
    have hq_ne : TauCeti.ArrowWalk.vertices q ≠ [] := by
      intro h; rw [h, List.length_nil] at hq_verts_len; omega
    have hq_nd : (TauCeti.ArrowWalk.vertices q).Nodup := by
      cases hqv : TauCeti.ArrowWalk.vertices q with
      | nil => exact absurd hqv hq_ne
      | cons a t =>
        have ha : a = v := by simpa [hqv] using hq_head
        subst a
        rw [hverts_eq, hqv, List.cons_append, List.tail_cons] at htail_nd
        have hpair := List.nodup_append.mp htail_nd
        rw [List.nodup_cons]
        refine ⟨fun hv_mem ↦ hpair.2.2 v hv_mem v (List.mem_singleton_self v) rfl, hpair.1⟩
    have hq_path : TauCeti.ArrowWalk.IsPath q := (TauCeti.ArrowWalk.isPath_def q).mpr hq_nd
    obtain ⟨hDpath, _⟩ := arrowWalk_isPath_isDirectedPath q hq_path
    refine ⟨TauCeti.ArrowWalk.vertices q, ?_, ?_, ?_⟩
    · refine ⟨hq_ne, hDpath.nodup, hDpath.isChain, ?_⟩
      have hhead : (TauCeti.ArrowWalk.vertices q).head hq_ne = v := by
        have := List.head?_eq_some_head hq_ne
        rw [hq_head] at this
        exact Option.some.inj this.symm
      have hlast : (TauCeti.ArrowWalk.vertices q).getLast hq_ne = x := by
        have := List.getLast?_eq_some_getLast hq_ne
        rw [hq_last] at this
        exact Option.some.inj this.symm
      rw [hhead, hlast]
      exact e.down
    · exact List.mem_of_head? hq_head
    · exact hq_verts_len

/-- **Moon's vertex-pancyclicity theorem**: every strongly connected finite tournament digraph with
at least three vertices is vertex-pancyclic. -/
theorem moon_vertex_pancyclic [Fintype V] {D : Digraph V} (hD : IsTournamentDigraph D)
    (hcard : 3 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) :
    IsVertexPancyclic D := by
  intro v k hk₃ hkV
  have hq : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ :=
    isStronglyConnected_iff_quiver.mp hstrong
  obtain ⟨c, hc, hlen⟩ := hD.isTournament.exists_isCycle_of_isStronglyConnected hcard hq v hk₃ hkV
  obtain ⟨C, hC, hvC, hClen⟩ := arrowWalk_isCycle_to_isDirectedCycle c hc
  exact ⟨C, hC, hvC, hClen.trans hlen⟩

/-- **Camion–Moon theorem**: every strongly connected finite tournament digraph with at least three
vertices is vertex-pancyclic and admits a Hamiltonian directed cycle. -/
theorem camion_hamiltonian_dicycle [Fintype V] {D : Digraph V} (hD : IsTournamentDigraph D)
    (hcard : 3 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) :
    IsVertexPancyclic D ∧ ∃ C : List V, IsHamiltonianDicycle D C := by
  have hpan : IsVertexPancyclic D := moon_vertex_pancyclic hD hcard hstrong
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C, hC, -, hClen⟩ := hpan v (Fintype.card V) hcard le_rfl
  exact ⟨hpan, C, isHamiltonianDicycle_iff_length_eq_card.mpr ⟨hC, hClen⟩⟩

/-- **Camion's equivalence**: a finite tournament digraph on at least three vertices is strongly
connected if and only if it admits a Hamiltonian directed cycle. -/
theorem camion_hamiltonian_dicycle_iff [Fintype V] {D : Digraph V} (hD : IsTournamentDigraph D)
    (hcard : 3 ≤ Fintype.card V) :
    D.IsStronglyConnected ↔ ∃ C : List V, IsHamiltonianDicycle D C := by
  refine ⟨fun hstrong ↦ (camion_hamiltonian_dicycle hD hcard hstrong).2, fun ⟨C, hC⟩ ↦ ?_⟩
  have hreach_cycle : ∀ u v : V, u ∈ C → v ∈ C → ReflTransGen D.Adj u v := by
    have hstep : ∀ {L : List V} (hL : L.IsChain D.Adj) {i j : ℕ} (hi : i < L.length)
        (hj : j < L.length), i ≤ j → ReflTransGen D.Adj L[i] L[j] := by
      intro L hL i j hi hj hij
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact .refl
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact .refl
        · have hj' : j < L.length := by omega
          have hstep_j : D.Adj L[j] L[j + 1] :=
            (List.isChain_iff_getElem.mp hL) j hj
          exact (ih hj' (by omega)).tail hstep_j
    intro u v hu hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases le_or_gt i j with hij | hij
    · exact hstep hC.1.isChain hi hj hij
    · have hne := hC.1.ne_nil
      have hlen_pos : 0 < C.length := List.length_pos_iff.mpr hne
      have h_to_last : ReflTransGen D.Adj C[i] (C.getLast hne) := by
        rw [List.getLast_eq_getElem]
        exact hstep hC.1.isChain hi (by omega) (by omega)
      have h_head_to_j : ReflTransGen D.Adj (C.head hne) C[j] := by
        rw [List.head_eq_getElem]
        exact hstep hC.1.isChain hlen_pos hj (Nat.zero_le j)
      exact (h_to_last.tail hC.1.adj_getLast_head).trans h_head_to_j
  exact isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦
    hreach_cycle u v (hC.2 u) (hC.2 v)

end CamionMoon

/-! ### 5. Landau's Majorization Score-Sequence Theorem and Strong Score Criterion -/

section LandauScores

/-- A sequence `s : Fin n → ℕ` satisfies Landau's majorization criterion if it is monotone
nondecreasing, every initial `k`-prefix sums to at least `k.choose 2`, and the total sum equals
`n.choose 2`. -/
def IsLandauScoreSeq {n : ℕ} (s : Fin n → ℕ) : Prop :=
  Monotone s ∧
    (∀ k : ℕ, k ≤ n → k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i) ∧
    ∑ i : Fin n, s i = n.choose 2

/-- Definitional unfolding of `IsLandauScoreSeq`. -/
lemma isLandauScoreSeq_def {n : ℕ} (s : Fin n → ℕ) :
    IsLandauScoreSeq s =
      (Monotone s ∧
        (∀ k : ℕ, k ≤ n →
          k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i) ∧
        ∑ i : Fin n, s i = n.choose 2) := by rfl

/-- Characterization of `IsLandauScoreSeq`. -/
@[simp, grind =] theorem isLandauScoreSeq_iff {n : ℕ} {s : Fin n → ℕ} :
    IsLandauScoreSeq s ↔
      Monotone s ∧
        (∀ k : ℕ, k ≤ n →
          k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i) ∧
        ∑ i : Fin n, s i = n.choose 2 := by rfl

/-- **Landau's majorization theorem**: a nondecreasing sequence `s : Fin n → ℕ` is the out-degree
sequence of a tournament digraph on `Fin n` if and only if `k.choose 2 ≤ ∑_{i < k} s i` for every
`k ≤ n` and `∑ i, s i = n.choose 2`. -/
theorem landau_score_sequence_iff {n : ℕ} {s : Fin n → ℕ} (hs : Monotone s) :
    (∃ D : Digraph (Fin n), IsTournamentDigraph D ∧ ∀ i : Fin n, D.outDegree i = s i) ↔
      (∀ k : ℕ, k ≤ n →
        k.choose 2 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i) ∧
        ∑ i : Fin n, s i = n.choose 2 := by
  simp_rw [isTournamentDigraph_iff_isTournament]
  rw [exists_isTournament_fin_outDegree_eq_iff_of_monotone hs, and_comm]

/-- **Landau's score theorem (subset form)**: on any finite vertex type `V`, `d : V → ℕ` is the
out-degree function of a tournament digraph on `V` if and only if `(#S).choose 2 ≤ ∑ v ∈ S, d v`
for all `S : Finset V` and `∑ v, d v = (Fintype.card V).choose 2`. -/
theorem landau_score_sequence_subset_iff {V : Type*} [Fintype V] (d : V → ℕ) :
    (∃ D : Digraph V, IsTournamentDigraph D ∧ ∀ v : V, D.outDegree v = d v) ↔
      (∀ S : Finset V, (#S).choose 2 ≤ ∑ v ∈ S, d v) ∧
        ∑ v : V, d v = (Fintype.card V).choose 2 := by
  simp_rw [isTournamentDigraph_iff_isTournament]
  rw [exists_isTournament_outDegree_eq_iff d, and_comm]

/-- Helper: in any finite tournament digraph, summing `D.outDegree` over `S : Finset V` decomposes
into `(#S).choose 2` internal arcs plus the number of arcs leaving `S`. -/
private lemma sum_outDegree_eq_choose_two_add_cross {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : IsTournamentDigraph D) (S : Finset V) :
    ∑ v ∈ S, D.outDegree v =
      (#S).choose 2 + ∑ v ∈ S, #{w ∈ Sᶜ | D.Adj v w} := by
  have hsplit : ∀ v ∈ S, D.outDegree v = #{w ∈ S | D.Adj v w} + #{w ∈ Sᶜ | D.Adj v w} := by
    intro v _
    rw [D.outDegree_eq_card_filter v]
    have hdisj : Disjoint (S.filter (D.Adj v)) (Sᶜ.filter (D.Adj v)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hunion : (S.filter (D.Adj v)) ∪ (Sᶜ.filter (D.Adj v)) =
        Finset.univ.filter (D.Adj v) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  have hind := (hD.induce (S : Set V)).sum_outDegree_eq_choose_two
  have hcardS : Fintype.card (S : Set V) = #S := by simp
  rw [hcardS] at hind
  rw [← hind, ← Finset.sum_coe_sort S fun v ↦ #{w ∈ S | D.Adj v w}]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  classical
  rw [(D.induce (S : Set V)).outDegree_eq_card_filter v]
  symm
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩, by simp [induce_adj, hadj], rfl⟩

/-- **Strict-prefix characterization of strongly connected tournaments**: a tournament digraph `D`
on `Fin n` with monotone out-degree sequence `s` is strongly connected if and only if every proper
nonempty prefix satisfies the strict Landau inequality `k.choose 2 < ∑_{i < k} s i`. -/
theorem isStronglyConnected_iff_strict_landau_prefix {n : ℕ} {D : Digraph (Fin n)}
    (hD : IsTournamentDigraph D) {s : Fin n → ℕ} (hs : Monotone s)
    (hdeg : ∀ i : Fin n, D.outDegree i = s i) :
    D.IsStronglyConnected ↔
      ∀ k : ℕ, 1 ≤ k → k < n →
        k.choose 2 < ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), s i := by
  classical
  have hprefix_card : ∀ k : ℕ, k ≤ n →
      #(Finset.univ.filter (fun j : Fin n ↦ j.1 < k)) = k := by
    intro k hk
    have hmap : Finset.univ.filter (fun j : Fin n ↦ j.1 < k) =
        Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, i.2.trans_le hk⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  constructor
  · intro hstrong k hk1 hkn
    set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < k)
    have hcardS : #S = k := hprefix_card k (le_of_lt hkn)
    have hSne : (S : Set (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, by
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega⟩
    have hSnu : (S : Set (Fin n)) ≠ Set.univ := by
      intro huniv
      have hmem : (⟨k, hkn⟩ : Fin n) ∈ S := by
        have : (⟨k, hkn⟩ : Fin n) ∈ (S : Set (Fin n)) := huniv.symm ▸ Set.mem_univ _
        exact this
      simp [S] at hmem
    obtain ⟨u, huS, v, hvS, huv⟩ := hstrong.exists_adj_mem_notMem hSne hSnu
    have hcross_pos : 0 < ∑ x ∈ S, #{w ∈ Sᶜ | D.Adj x w} := by
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, huS, ?_⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hvS, huv⟩⟩
    have hsum : ∑ i ∈ S, s i = ∑ i ∈ S, D.outDegree i :=
      Finset.sum_congr rfl fun i _ ↦ (hdeg i).symm
    rw [hsum, sum_outDegree_eq_choose_two_add_cross hD S, hcardS]
    omega
  · intro hstrict
    by_cases hn0 : n = 0
    · subst hn0; exact isStronglyConnected_of_subsingleton D
    have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    by_contra hnot
    obtain ⟨c, hcsink, -⟩ := hD.existsUnique_sink_condensationVert
    set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ condensationMk D i = c)
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := condensationFiber_nonempty D c
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, mem_condensationFiber.mp hv⟩⟩
    have hSproper : S ≠ Finset.univ := by
      intro huniv
      apply hnot
      rw [← subsingleton_condensationVert_iff_isStronglyConnected]
      refine ⟨fun c₁ c₂ ↦ ?_⟩
      obtain ⟨u, hu⟩ := condensationFiber_nonempty D c₁
      obtain ⟨v, hv⟩ := condensationFiber_nonempty D c₂
      have huS : u ∈ S := huniv.symm ▸ Finset.mem_univ u
      have hvS : v ∈ S := huniv.symm ▸ Finset.mem_univ v
      have hu' : condensationMk D u = c := (Finset.mem_filter.mp huS).2
      have hv' : condensationMk D v = c := (Finset.mem_filter.mp hvS).2
      exact (mem_condensationFiber.mp hu).symm.trans (hu'.trans (hv'.symm.trans
        (mem_condensationFiber.mp hv)))
    have hno_out : ∀ v ∈ S, ∀ w ∉ S, ¬ D.Adj v w := by
      intro v hv w hw hvw
      have hvc : condensationMk D v = c := (Finset.mem_filter.mp hv).2
      have hwc : condensationMk D w = c := (isSink_condensationVert_iff.mp hcsink) v w hvc hvw
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc⟩)
    have hlt_deg : ∀ v ∈ S, ∀ w ∉ S, s v < s w := by
      intro v hv w hw
      rw [← hdeg v, ← hdeg w, D.outDegree_eq_card_filter v, D.outDegree_eq_card_filter w]
      have hv_sub : Finset.univ.filter (D.Adj v) ⊆ S.erase v := by
        intro x hx
        have hvx : D.Adj v x := (Finset.mem_filter.mp hx).2
        have hxS : x ∈ S := by
          by_contra hxnot
          exact hno_out v hv x hxnot hvx
        exact Finset.mem_erase.mpr ⟨(hD.isLoopless.ne_of_adj hvx).symm, hxS⟩
      have hv_le : #{x : Fin n | D.Adj v x} ≤ #S - 1 := by
        have hle := Finset.card_le_card hv_sub
        rwa [Finset.card_erase_of_mem hv] at hle
      have hw_sub : S ⊆ Finset.univ.filter (D.Adj w) := by
        intro x hx
        have hwx_ne : w ≠ x := fun heq ↦ hw (heq ▸ hx)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          (hD.adj_iff_not_adj hwx_ne).mpr (hno_out x hx w hw)⟩
      have hw_ge : #S ≤ #{x : Fin n | D.Adj w x} := Finset.card_le_card hw_sub
      have hSpos : 0 < #S := hSne.card_pos
      omega
    have hS_lt : ∀ v ∈ S, ∀ w ∉ S, v < w := by
      intro v hv w hw
      by_contra hle
      exact absurd (hs (not_lt.mp hle)) (not_le_of_gt (hlt_deg v hv w hw))
    have hS_eq : S = Finset.univ.filter (fun j : Fin n ↦ j.1 < #S) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        by_contra hge
        have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ v.1) ⊆ S := by
          intro x hx
          by_contra hxnot
          have hvx := hS_lt v hv x hxnot
          have hxv : x.1 ≤ v.1 := (Finset.mem_filter.mp hx).2
          exact absurd hvx (not_lt_of_ge hxv)
        have hcard_le : #(Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ v.1)) ≤ #S :=
          Finset.card_le_card hsub
        have hcard_eq : #(Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ v.1)) = v.1 + 1 := by
          have : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ v.1) =
              Finset.univ.filter (fun j : Fin n ↦ j.1 < v.1 + 1) := by
            ext j; simp
          rw [this, hprefix_card (v.1 + 1) v.2]
        omega
      · rw [hprefix_card #S (by simpa using Finset.card_le_univ S)]
    have hcard_pos : 1 ≤ #S := hSne.card_pos
    have hcard_lt : #S < n := by
      have hle : #S ≤ n := by simpa using Finset.card_le_univ S
      have hne_card : #S ≠ n := fun heq ↦
        hSproper (Finset.eq_univ_of_card S (heq.trans (Fintype.card_fin n).symm))
      omega
    have hsum_eq : ∑ i ∈ S, s i = (#S).choose 2 := by
      have hsum : ∑ i ∈ S, s i = ∑ i ∈ S, D.outDegree i :=
        Finset.sum_congr rfl fun i _ ↦ (hdeg i).symm
      rw [hsum, sum_outDegree_eq_choose_two_add_cross hD S]
      have hzero : ∑ v ∈ S, #{w ∈ Sᶜ | D.Adj v w} = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ Finset.card_eq_zero.mpr ?_
        rw [Finset.filter_eq_empty_iff]
        intro w hw
        exact hno_out v hv w (Finset.mem_compl.mp hw)
      omega
    have hlt := hstrict #S hcard_pos hcard_lt
    rw [← hS_eq, hsum_eq] at hlt
    exact Nat.lt_irrefl _ hlt

end LandauScores

/-! ### 6. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- A four-vertex tournament digraph in which vertex `3` dominates `{0, 1, 2}` and `{0, 1, 2}`
forms the directed 3-cycle `0 → 1 → 2 → 0`. Its out-degree sequence is `(1, 1, 1, 3)`. -/
def nonStrongTournamentFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v ≠ 3)

/-- Definitional unfolding of `nonStrongTournamentFinFour`. -/
lemma nonStrongTournamentFinFour_def :
    nonStrongTournamentFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v ≠ 3)⟩ := by
  rfl

/-- Adjacency characterization for `nonStrongTournamentFinFour`. -/
@[simp] theorem nonStrongTournamentFinFour_adj (u v : Fin 4) :
    nonStrongTournamentFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v ≠ 3) := by rfl

/-- Decidability of adjacency on `nonStrongTournamentFinFour`. -/
instance instDecidableRelNonStrongTournamentFinFour :
    DecidableRel nonStrongTournamentFinFour.Adj := fun u v ↦
  decidable_of_iff _ (nonStrongTournamentFinFour_adj u v).symm

/-- `nonStrongTournamentFinFour` is a tournament digraph with monotone Landau score sequence
`(1, 1, 1, 3)` that admits a Hamiltonian directed path `[3, 0, 1, 2]`, has `3` as its unique
king (and source SCC), is not strongly connected, and admits no Hamiltonian directed cycle. -/
theorem nonStrongTournamentFinFour_properties :
    IsTournamentDigraph nonStrongTournamentFinFour ∧
      ¬ nonStrongTournamentFinFour.IsStronglyConnected ∧
      IsHamiltonianDipath nonStrongTournamentFinFour ([3, 0, 1, 2] : List (Fin 4)) ∧
      (¬ ∃ C : List (Fin 4), IsHamiltonianDicycle nonStrongTournamentFinFour C) ∧
      (∀ v : Fin 4, nonStrongTournamentFinFour.IsKing v ↔ v = 3) ∧
      (condensationDigraph nonStrongTournamentFinFour).IsSource
        (condensationMk nonStrongTournamentFinFour 3) ∧
      IsLandauScoreSeq (fun i : Fin 4 ↦ if i.1 < 3 then 1 else 3) ∧
      (∀ i : Fin 4,
        nonStrongTournamentFinFour.outDegree i = if i.1 < 3 then 1 else 3) := by
  have hT : IsTournamentDigraph nonStrongTournamentFinFour := by
    rw [isTournamentDigraph_iff]
    refine ⟨fun v ↦ by fin_cases v <;> simp, fun u v hne ↦ by
      fin_cases u <;> fin_cases v <;> simp_all⟩
  have hdeg : ∀ i : Fin 4,
      nonStrongTournamentFinFour.outDegree i = if i.1 < 3 then 1 else 3 := by
    intro i
    rw [nonStrongTournamentFinFour.outDegree_eq_card_filter i]
    fin_cases i <;> decide
  have hno_in3 : ∀ x : Fin 4, ¬ nonStrongTournamentFinFour.Adj x 3 := by
    intro x; fin_cases x <;> simp
  have hnot_strong : ¬ nonStrongTournamentFinFour.IsStronglyConnected := by
    intro hstrong
    have h03 : ReflTransGen nonStrongTournamentFinFour.Adj 0 3 := hstrong 0 3
    have h0_eq : (0 : Fin 4) = 3 := (isSource_iff.mpr hno_in3).eq_of_reflTransGen h03
    omega
  have hpath : IsHamiltonianDipath nonStrongTournamentFinFour ([3, 0, 1, 2] : List (Fin 4)) := by
    refine ⟨⟨by simp, by decide, ?_⟩, fun v ↦ by fin_cases v <;> simp⟩
    simp
  have hno_cyc : ¬ ∃ C : List (Fin 4), IsHamiltonianDicycle nonStrongTournamentFinFour C := by
    rw [← camion_hamiltonian_dicycle_iff hT (by simp)]
    exact hnot_strong
  have hking3 : nonStrongTournamentFinFour.IsKing 3 := by
    rw [isKing_iff]
    intro w
    by_cases hw : w = 3
    · exact .inl hw
    · exact .inr (.inl (by simp [hw]))
  have hking_uniq : ∀ v : Fin 4, nonStrongTournamentFinFour.IsKing v ↔ v = 3 := by
    intro v
    constructor
    · intro hv
      by_contra hne
      rcases (isKing_iff.mp hv) 3 with h | h | ⟨u, _, hu3⟩
      · exact hne h.symm
      · exact hno_in3 v h
      · exact hno_in3 u hu3
    · rintro rfl
      exact hking3
  have hsrc : (condensationDigraph nonStrongTournamentFinFour).IsSource
      (condensationMk nonStrongTournamentFinFour 3) :=
    king_condensation_isSource hking3
  have hmono : Monotone (fun i : Fin 4 ↦ if i.1 < 3 then 1 else 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hlandau : IsLandauScoreSeq (fun i : Fin 4 ↦ if i.1 < 3 then 1 else 3) := by
    rw [isLandauScoreSeq_iff]
    refine ⟨hmono, (landau_score_sequence_iff hmono).mp ⟨nonStrongTournamentFinFour, hT, hdeg⟩⟩
  exact ⟨hT, hnot_strong, hpath, hno_cyc, hking_uniq, hsrc, hlandau, hdeg⟩

/-- The cyclic three-vertex tournament `cycTournamentFinThree` is a strongly connected,
vertex-pancyclic tournament digraph with Hamiltonian directed cycle `[0, 1, 2]` and out-degree
sequence `(1, 1, 1)` satisfying both `IsLandauScoreSeq` and the strict Landau prefix bounds. -/
theorem cycTournamentFinThree_structural_properties :
    IsTournamentDigraph cycTournamentFinThree ∧
      cycTournamentFinThree.IsStronglyConnected ∧
      IsVertexPancyclic cycTournamentFinThree ∧
      IsHamiltonianDicycle cycTournamentFinThree ([0, 1, 2] : List (Fin 3)) ∧
      IsLandauScoreSeq (fun _ : Fin 3 ↦ 1) ∧
      (∀ i : Fin 3, cycTournamentFinThree.outDegree i = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k < 3 →
        k * (k - 1) / 2 < ∑ i : Fin 3 with i.1 < k, (1 : ℕ)) := by
  have hT : IsTournamentDigraph cycTournamentFinThree :=
    isTournamentDigraph_iff_isTournament.mpr isTournament_cycTournamentFinThree
  have hstrong : cycTournamentFinThree.IsStronglyConnected :=
    isStronglyConnected_iff_quiver.mpr isStronglyConnected_cycTournamentFinThree
  have hpan : IsVertexPancyclic cycTournamentFinThree :=
    moon_vertex_pancyclic hT (by simp) hstrong
  have hcyc : IsHamiltonianDicycle cycTournamentFinThree ([0, 1, 2] : List (Fin 3)) := by
    refine ⟨⟨by simp, by decide, ?_, ?_⟩, fun v ↦ by fin_cases v <;> simp⟩
    · simp [cycTournamentFinThree_adj]
    · simp [cycTournamentFinThree_adj]
  have hdeg : ∀ i : Fin 3, cycTournamentFinThree.outDegree i = 1 := by
    intro i
    rw [cycTournamentFinThree.outDegree_eq_card_filter i]
    fin_cases i <;> decide
  have hmono : Monotone (fun _ : Fin 3 ↦ 1) := monotone_const
  have hlandau : IsLandauScoreSeq (fun _ : Fin 3 ↦ 1) :=
    ⟨hmono, (landau_score_sequence_iff hmono).mp ⟨cycTournamentFinThree, hT, hdeg⟩⟩
  have hstrict : ∀ k : ℕ, 1 ≤ k → k < 3 →
      k * (k - 1) / 2 < ∑ i : Fin 3 with i.1 < k, (1 : ℕ) := by
    intro k hk1 hk3
    interval_cases k <;> decide
  exact ⟨hT, hstrong, hpan, hcyc, hlandau, hdeg, hstrict⟩

end Witnesses

end Digraph.Structural
