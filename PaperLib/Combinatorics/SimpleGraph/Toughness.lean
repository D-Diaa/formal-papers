module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# 1-Toughness and the Hamiltonian Vertex-Cut Component Bound

This module develops the theory of 1-tough simple graphs (`PaperLib.SimpleGraph.IsOneTough`),
Chvátal's necessary condition for Hamiltonicity asserting that deleting any nonempty proper vertex
cut `S` leaves at most `|S|` connected components (`c(G - S) ≤ |S|`), component-count lower bounds
from anti-complete independent subsets, minimum-degree and connectivity consequences, and concrete
witnesses on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsOneTough`: a simple graph `G` on `V` is 1-tough if `V` is finite and
  every nonempty proper vertex cut `S` leaves at most `S.ncard` connected components in
  `G.induce Sᶜ`.

## Main results

* `PaperLib.SimpleGraph.isOneTough_def`, `PaperLib.SimpleGraph.isOneTough_iff`,
  `PaperLib.SimpleGraph.IsOneTough.card_connectedComponent_induce_compl_le`,
  `PaperLib.SimpleGraph.IsOneTough.finite`, `PaperLib.SimpleGraph.IsOneTough.of_subsingleton`,
  `PaperLib.SimpleGraph.IsOneTough.of_iso`, `PaperLib.SimpleGraph.Iso.isOneTough_iff`,
  `PaperLib.SimpleGraph.IsOneTough.mono`, `PaperLib.SimpleGraph.isOneTough_top`:
  foundational invariance, monotonicity, finiteness, and complete-graph laws for 1-toughness.
* `PaperLib.SimpleGraph.Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard`,
  `PaperLib.SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le_ncard`,
  `PaperLib.SimpleGraph.IsHamiltonian.isOneTough`,
  `PaperLib.SimpleGraph.not_isHamiltonian_of_ncard_lt_card_connectedComponent`,
  `PaperLib.SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent`,
  `PaperLib.SimpleGraph.isOneTough_cycleGraph`:
  the Hamiltonian vertex-cut component bound `c(G - S) ≤ |S|`, non-Hamiltonicity obstructions,
  and 1-toughness of all cycle graphs.
* `PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce`,
  `PaperLib.SimpleGraph.IsIndepSet.ncard_add_one_le_card_connectedComponent_induce`,
  `PaperLib.SimpleGraph.IsIndepSet.not_isOneTough_of_compl`,
  `PaperLib.SimpleGraph.IsIndepSet.not_isOneTough_of_compl_ssubset`,
  `PaperLib.SimpleGraph.IsOneTough.connected_of_three_le_natCard`,
  `PaperLib.SimpleGraph.not_isOneTough_bot_of_three_le_natCard`,
  `PaperLib.SimpleGraph.IsOneTough.two_le_ncard_neighborSet`,
  `PaperLib.SimpleGraph.IsOneTough.two_le_degree`:
  component-count lower bounds from anti-complete independent subsets, connectivity, and the
  minimum-degree-`2` bound for 1-tough graphs on at least three vertices.
* `PaperLib.SimpleGraph.not_isOneTough_k23Graph`,
  `PaperLib.SimpleGraph.isOneTough_chvatalFiveGraph`,
  `PaperLib.SimpleGraph.isOneTough_pathGraph_iff`,
  `PaperLib.SimpleGraph.not_isOneTough_pathGraph_three`:
  concrete `[Nontrivial]` witnesses and the complete 1-toughness classification of path graphs.

## References

* V. Chvátal, *Tough graphs and Hamiltonian circuits*, Discrete Math. 5 (1973), no. 3, 215–228,
  doi:10.1016/0012-365x(73)90138-6.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007, doi:10.1007/978-1-84628-970-5.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  doi:10.1007/978-3-662-53622-3.
-/

public section

namespace PaperLib

open SimpleGraph

namespace SimpleGraph

/-! ### 1. 1-Toughness and Basic Structural Laws -/

section OneTough

variable {V W : Type*}

/-- A simple graph `G` is **1-tough** if its vertex type `V` is finite and deleting any nonempty
proper vertex cut `S` leaves at most `S.ncard` connected components in `G.induce Sᶜ`. -/
@[expose]
def IsOneTough (G : SimpleGraph V) : Prop :=
  Finite V ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOneTough`. -/
theorem isOneTough_def (G : SimpleGraph V) :
    IsOneTough G = (Finite V ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) := rfl

-- `@[simp]` omitted so `isOneTough_top` remains in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.IsOneTough`. -/
@[grind =]
theorem isOneTough_iff (G : SimpleGraph V) :
    IsOneTough G ↔ Finite V ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := Iff.rfl

/-- Applying 1-toughness to a nonempty proper vertex cut `S` yields the component bound
`Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard`. -/
theorem IsOneTough.card_connectedComponent_induce_compl_le {G : SimpleGraph V}
    (hG : IsOneTough G) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard :=
  hG.2 S hS hSc

/-- Every 1-tough graph has finitely many vertices. -/
theorem IsOneTough.finite {G : SimpleGraph V} (hG : IsOneTough G) : Finite V :=
  hG.1

/-- Every graph on a subsingleton vertex type (including empty and single-vertex graphs) is
vacuously 1-tough, since `V` is finite and no vertex subset has both `S.Nonempty` and
`Sᶜ.Nonempty`. -/
@[nontriviality]
theorem IsOneTough.of_subsingleton [Subsingleton V] (G : SimpleGraph V) : IsOneTough G :=
  ⟨Finite.of_subsingleton, fun _ hS hSc ↦ by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hy⟩ := hSc
    exact False.elim (hy (Subsingleton.elim x y ▸ hx))⟩

/-- 1-toughness transfers forward along a graph isomorphism. -/
theorem IsOneTough.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsOneTough G) (e : G ≃g H) : IsOneTough H := by
  have : Finite V := hG.1
  refine ⟨Finite.of_equiv V e.toEquiv, fun S hS hSc ↦ ?_⟩
  let T : Set V := e ⁻¹' S
  obtain ⟨y₁, hy₁⟩ := hS
  obtain ⟨y₂, hy₂⟩ := hSc
  have hT : T.Nonempty := ⟨e.symm y₁, by simpa [T] using hy₁⟩
  have hTc : Tᶜ.Nonempty := ⟨e.symm y₂, by simpa [T] using hy₂⟩
  let eComp : G.induce Tᶜ ≃g H.induce Sᶜ :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa [T] using h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_adj_iff }
  have hcardComp :
      Nat.card (H.induce Sᶜ).ConnectedComponent = Nat.card (G.induce Tᶜ).ConnectedComponent :=
    Nat.card_congr eComp.connectedComponentEquiv.symm
  have hcardSet : T.ncard = S.ncard := by
    have himg : e '' T = S := e.surjective.image_preimage S
    rw [← himg, Set.ncard_image_of_injective T e.injective]
  rw [hcardComp, ← hcardSet]
  exact hG.2 T hT hTc

/-- Graph isomorphisms preserve and reflect 1-toughness. -/
theorem Iso.isOneTough_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOneTough G ↔ IsOneTough H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- 1-toughness is upward monotone in the spanning subgraph order: adding edges preserves
1-toughness. -/
@[gcongr]
theorem IsOneTough.mono {G H : SimpleGraph V} (hGH : G ≤ H) (hG : IsOneTough G) :
    IsOneTough H := by
  refine ⟨hG.finite, fun S hS hSc ↦ ?_⟩
  have : Finite V := hG.finite
  have hle : G.induce Sᶜ ≤ H.induce Sᶜ := fun _ _ hadj ↦ hGH hadj
  exact (Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE hle)).trans
    (hG.2 S hS hSc)

/-- Every complete graph on a finite vertex type is 1-tough. -/
@[simp]
theorem isOneTough_top [Finite V] : IsOneTough (⊤ : SimpleGraph V) := by
  refine ⟨‹Finite V›, fun S hS hSc ↦ ?_⟩
  have : Nonempty (↥Sᶜ) := Set.Nonempty.to_subtype hSc
  have hconn : ((⊤ : SimpleGraph V).induce Sᶜ).Connected := by
    rw [induce_top]
    exact connected_top
  rw [card_connectedComponent_eq_one_iff.mpr hconn]
  exact hS.ncard_pos

end OneTough

/-! ### 2. Hamiltonian Vertex-Cut Component Bound -/

section HamiltonianCutBound

private lemma reachable_induce_getVert_add {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (U : Set V) (a : ℕ) :
    ∀ (d : ℕ) (_ : a + d ≤ c.length) (hU : ∀ t, a ≤ t → t ≤ a + d → c.getVert t ∈ U),
      (G.induce U).Reachable
        ⟨c.getVert a, hU a le_rfl (Nat.le_add_right a d)⟩
        ⟨c.getVert (a + d), hU (a + d) (Nat.le_add_right a d) le_rfl⟩
  | 0, _, _ => by simp
  | d + 1, hd, hU => by
    have hprev := reachable_induce_getVert_add c U a d (by omega) fun t ht1 ht2 ↦
      hU t ht1 (by omega)
    have hadj : (G.induce U).Adj
        ⟨c.getVert (a + d), hU (a + d) (by omega) (by omega)⟩
        ⟨c.getVert (a + d + 1), hU (a + d + 1) (by omega) le_rfl⟩ :=
      c.adj_getVert_succ (by omega : a + d < c.length)
    exact hprev.trans hadj.reachable

private lemma reachable_induce_getVert_of_le {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (U : Set V) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ c.length)
    (hU : ∀ t, a ≤ t → t ≤ b → c.getVert t ∈ U) :
    (G.induce U).Reachable ⟨c.getVert a, hU a le_rfl hab⟩ ⟨c.getVert b, hU b hab le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact reachable_induce_getVert_add c U a d hb hU

/-- **Hamiltonian cycle vertex-cut component bound**: deleting any nonempty proper vertex cut `S`
from a graph admitting a Hamiltonian cycle leaves at most `S.ncard` connected components. -/
theorem Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
  classical
  have := hp.finite
  cases nonempty_fintype V
  -- Step 1: Rotate the Hamiltonian cycle to start at a cut vertex `v₀ ∈ S` and index `V`.
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := hSc
  let c : G.Walk v₀ v₀ := p.rotate v₀ (hp.mem_support v₀)
  have hc : c.IsHamiltonianCycle := hp.rotate (hp.mem_support v₀)
  let n : ℕ := Fintype.card V
  have hlen : c.length = n := hc.length_eq
  have hidx_ex : ∀ x : V, ∃ i < n, c.getVert i = x := by
    intro x
    obtain ⟨i, hix, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support x)
    rcases hi_le.eq_or_lt with hic | hilt
    · refine ⟨0, Fintype.card_pos_iff.mpr ⟨v₀⟩, ?_⟩
      rw [Walk.getVert_zero, ← hix, hic, Walk.getVert_length]
    · exact ⟨i, hlen ▸ hilt, hix⟩
  let idx : V → ℕ := fun x ↦ (hidx_ex x).choose
  have hidx_lt : ∀ x : V, idx x < n := fun x ↦ (hidx_ex x).choose_spec.1
  have hidx_eq : ∀ x : V, c.getVert (idx x) = x := fun x ↦ (hidx_ex x).choose_spec.2
  -- Step 2: Map each `s ∈ S` to the component of its cycle successor `c.getVert (idx s + 1)`.
  let K₀ : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk ⟨w₀, hw₀⟩
  let ψ : S → (G.induce Sᶜ).ConnectedComponent := fun s ↦
    if h : c.getVert (idx s.1 + 1) ∈ Sᶜ then
      (G.induce Sᶜ).connectedComponentMk ⟨c.getVert (idx s.1 + 1), h⟩
    else K₀
  -- Step 3: Prove `ψ` is surjective by taking the last cut vertex before a component rep `w`.
  have hψ_surj : Function.Surjective ψ := by
    intro K
    obtain ⟨w, hwK⟩ := K.exists_rep
    obtain ⟨k, hkw, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support w.1)
    have hk_lt : k < n := by
      rcases hk_le.eq_or_lt with hkn | hklt
      · exfalso
        have hweq : w.1 = v₀ := by rw [← hkw, hkn, Walk.getVert_length]
        exact w.2 (hweq ▸ hv₀)
      · exact hlen ▸ hklt
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      have hweq : w.1 = v₀ := by rw [← hkw, hk0', Walk.getVert_zero]
      exact w.2 (hweq ▸ hv₀)
    let A : Finset ℕ := (Finset.range k).filter fun i ↦ c.getVert i ∈ S
    have hA_ne : A.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, by simpa using hv₀⟩⟩
    let j := A.max' hA_ne
    have hjA : j ∈ A := Finset.max'_mem A hA_ne
    rw [Finset.mem_filter, Finset.mem_range] at hjA
    have hj_lt_k : j < k := hjA.1
    have hjS : c.getVert j ∈ S := hjA.2
    have hcompl : ∀ t, j + 1 ≤ t → t ≤ k → c.getVert t ∈ Sᶜ := by
      intro t ht1 ht2 htS
      rcases ht2.eq_or_lt with rfl | htk
      · exact w.2 (hkw ▸ htS)
      · have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, htS⟩
        have hle := Finset.le_max' A t htA
        omega
    let s : S := ⟨c.getVert j, hjS⟩
    have hidx_j : idx s.1 = j := by
      have h1 : idx s.1 ≤ c.length - 1 := by have := hidx_lt s.1; omega
      have h2 : j ≤ c.length - 1 := by omega
      exact hc.isCycle.getVert_injOn' h1 h2 (hidx_eq s.1)
    have hj1_compl : c.getVert (idx s.1 + 1) ∈ Sᶜ := by
      rw [hidx_j]
      exact hcompl (j + 1) le_rfl hj_lt_k
    refine ⟨s, ?_⟩
    dsimp [ψ]
    simp only [hj1_compl, ↓reduceDIte]
    have hreach := reachable_induce_getVert_of_le c Sᶜ (Nat.succ_le_of_lt hj_lt_k)
      (hlen ▸ hk_lt.le) hcompl
    have hw_eq : (⟨c.getVert k, hcompl k hj_lt_k le_rfl⟩ : ↥Sᶜ) = w := Subtype.ext hkw
    have hpt : (⟨c.getVert (idx s.1 + 1), hj1_compl⟩ : ↥Sᶜ) =
        ⟨c.getVert (j + 1), hcompl (j + 1) le_rfl hj_lt_k⟩ := by
      congr 1; rw [hidx_j]
    rw [hpt, ← hwK, ← hw_eq]
    exact ConnectedComponent.sound hreach
  exact (Nat.card_le_card_of_surjective ψ hψ_surj).trans_eq (Nat.card_coe_set_eq S)

/-- **Hamiltonian vertex-cut component bound**: deleting any nonempty proper vertex cut `S` from
a finite Hamiltonian graph leaves at most `S.ncard` connected components. -/
theorem IsHamiltonian.card_connectedComponent_induce_compl_le_ncard
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsHamiltonian)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hSc
  have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
  have : Nontrivial V := ⟨⟨x, y, hne⟩⟩
  obtain ⟨a, p, hp⟩ := hG Fintype.one_lt_card.ne'
  exact Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard hp ⟨x, hx⟩ ⟨y, hy⟩

/-- Every finite Hamiltonian graph is 1-tough (Chvátal's necessary condition). -/
theorem IsHamiltonian.isOneTough {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) : IsOneTough G :=
  ⟨inferInstance, fun _ hS hSc ↦
    IsHamiltonian.card_connectedComponent_induce_compl_le_ncard hG hS hSc⟩

/-- If deleting a nonempty proper vertex cut `S` leaves strictly more than `S.ncard` connected
components, then `G` is not Hamiltonian. -/
theorem not_isHamiltonian_of_ncard_lt_card_connectedComponent
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hlt : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent) : ¬ G.IsHamiltonian :=
  fun hG ↦ absurd (IsHamiltonian.card_connectedComponent_induce_compl_le_ncard hG hS hSc)
    (not_le_of_gt hlt)

/-- If deleting a nonempty proper vertex cut `S` leaves strictly more than `S.ncard` connected
components, then `G` contains no Hamiltonian cycle. -/
theorem not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hlt : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent) :
    ¬ ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  rintro ⟨a, p, hp⟩
  exact absurd (Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard hp hS hSc)
    (not_le_of_gt hlt)

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is 1-tough. -/
theorem isOneTough_cycleGraph (n : ℕ) : IsOneTough (cycleGraph n) := by
  rcases Nat.lt_trichotomy n 2 with hn | rfl | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact IsOneTough.of_subsingleton _
  · have htop : cycleGraph 2 = ⊤ := by
      ext u v
      fin_cases u <;> fin_cases v <;> decide
    rw [htop]
    exact isOneTough_top
  · exact IsHamiltonian.isOneTough (isHamiltonian_cycleGraph (by omega))

end HamiltonianCutBound

/-! ### 3. Component-Count Lower Bounds and Minimum-Degree Consequences -/

section AntiCompleteIndependent

variable {V : Type*}

private lemma isIndepSet_antiComplete_eq_of_reachable {G : SimpleGraph V} {U I : Set V}
    (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I))
    {x : I} {z : U} (hreach : (G.induce U).Reachable ⟨x.1, hIU x.2⟩ z) :
    z.1 = x.1 := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | @cons _ y _ hadj _ =>
    exfalso
    have hadjG : G.Adj x.1 y.1 := hadj
    by_cases hyI : y.1 ∈ I
    · exact hI x.2 hyI (G.ne_of_adj hadjG) hadjG
    · exact hanti x.2 ⟨y.2, hyI⟩ hadjG

private lemma isIndepSet_antiComplete_mk_injective {G : SimpleGraph V} {U I : Set V}
    (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I)) :
    Function.Injective (fun x : I ↦ (G.induce U).connectedComponentMk ⟨x.1, hIU x.2⟩) :=
  fun _ _ hxy ↦ Subtype.ext
    (isIndepSet_antiComplete_eq_of_reachable hI hIU hanti (ConnectedComponent.exact hxy)).symm

/-- **Component lower bound from an anti-complete independent subset**: if `I ⊆ U` is an
independent set in `G` with no edges to `U \ I` in a finite graph, then `G.induce U` has at
least `I.ncard` connected components (each vertex of `I` forms an isolated component). -/
theorem IsIndepSet.ncard_le_card_connectedComponent_induce [Finite V] {G : SimpleGraph V}
    {U I : Set V} (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I)) :
    I.ncard ≤ Nat.card (G.induce U).ConnectedComponent := by
  simpa only [Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ (isIndepSet_antiComplete_mk_injective hI hIU hanti)

/-- **Strict component lower bound with an extra vertex**: under the hypotheses of
`PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce`, if in addition
`(U \ I).Nonempty`, then `G.induce U` has at least `I.ncard + 1` connected components. -/
theorem IsIndepSet.ncard_add_one_le_card_connectedComponent_induce [Finite V] {G : SimpleGraph V}
    {U I : Set V} (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I))
    (hne : (U \ I).Nonempty) :
    I.ncard + 1 ≤ Nat.card (G.induce U).ConnectedComponent := by
  obtain ⟨u₀, hu₀U, hu₀I⟩ := hne
  let C₀ : (G.induce U).ConnectedComponent := (G.induce U).connectedComponentMk ⟨u₀, hu₀U⟩
  let f : I → (G.induce U).ConnectedComponent :=
    fun x ↦ (G.induce U).connectedComponentMk ⟨x.1, hIU x.2⟩
  have hdisj : ∀ x : I, f x ≠ C₀ := fun x hx ↦ by
    have heq : u₀ = x.1 :=
      isIndepSet_antiComplete_eq_of_reachable hI hIU hanti (ConnectedComponent.exact hx)
    rw [heq] at hu₀I
    exact hu₀I x.2
  have hf_inj := isIndepSet_antiComplete_mk_injective hI hIU hanti
  let g : Option I → (G.induce U).ConnectedComponent := fun o ↦ Option.elim o C₀ f
  have hg_inj : Function.Injective g := by
    rintro (x | x) (y | y) hxy
    · rfl
    · exact absurd hxy.symm (hdisj y)
    · exact absurd hxy (hdisj x)
    · exact congrArg Option.some (hf_inj hxy)
  have hle := Nat.card_le_card_of_injective g hg_inj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at hle

/-- If `I ⊆ Sᶜ` is an independent set anti-complete to `Sᶜ \ I` with `S.ncard < I.ncard`
(and `S` is nonempty on a finite vertex type), then `G` is not 1-tough. -/
theorem IsIndepSet.not_isOneTough_of_compl [Finite V] {G : SimpleGraph V} {S I : Set V}
    (hI : G.IsIndepSet I) (hS : S.Nonempty) (hISc : I ⊆ Sᶜ)
    (hanti : G.IsAntiCompleteBetween I (Sᶜ \ I)) (hlt : S.ncard < I.ncard) :
    ¬ IsOneTough G := by
  intro hG
  have hI_ne : I.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hSc : Sᶜ.Nonempty := hI_ne.mono hISc
  have h1 := IsIndepSet.ncard_le_card_connectedComponent_induce hI hISc hanti
  have h2 := hG.2 S hS hSc
  omega

/-- If `I ⊆ Sᶜ` is an independent set anti-complete to `Sᶜ \ I` with `(Sᶜ \ I).Nonempty` and
`S.ncard ≤ I.ncard` (and `S` is nonempty on a finite vertex type), then `G` is not 1-tough. -/
theorem IsIndepSet.not_isOneTough_of_compl_ssubset [Finite V] {G : SimpleGraph V} {S I : Set V}
    (hI : G.IsIndepSet I) (hS : S.Nonempty) (hISc : I ⊆ Sᶜ)
    (hanti : G.IsAntiCompleteBetween I (Sᶜ \ I)) (hne : (Sᶜ \ I).Nonempty)
    (hle : S.ncard ≤ I.ncard) : ¬ IsOneTough G := by
  intro hG
  have h1 := IsIndepSet.ncard_add_one_le_card_connectedComponent_induce hI hISc hanti hne
  obtain ⟨u₀, hu₀, -⟩ := hne
  have h2 := hG.2 S hS ⟨u₀, hu₀⟩
  omega

section

variable {G : SimpleGraph V}

/-- Every 1-tough graph on at least three vertices is connected. -/
theorem IsOneTough.connected_of_three_le_natCard (hcard : 3 ≤ Nat.card V)
    (hG : IsOneTough G) : G.Connected := by
  have : Finite V := hG.finite
  have hne : Nonempty V := by
    rw [← Finite.card_pos_iff]
    omega
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, hne⟩
  by_contra hnreach
  have hsub : ¬ Set.univ ⊆ ({u, v} : Set V) := fun hsub ↦ by
    have hle : Nat.card V ≤ ({u, v} : Set V).ncard := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard hsub
    have h2 : ({u, v} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le u {v}).trans (by simp)
    omega
  rw [Set.not_subset] at hsub
  obtain ⟨w, -, hw⟩ := hsub
  have huw : u ∈ ({w}ᶜ : Set V) := fun h ↦ hw (Or.inl (Set.mem_singleton_iff.mp h).symm)
  have hvw : v ∈ ({w}ᶜ : Set V) := fun h ↦ hw (Or.inr (Set.mem_singleton_iff.mp h).symm)
  have hS : ({w} : Set V).Nonempty := ⟨w, rfl⟩
  have hSc : ({w}ᶜ : Set V).Nonempty := ⟨u, huw⟩
  have hneComp : (G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨u, huw⟩ ≠
      (G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v, hvw⟩ := by
    intro heq
    exact hnreach ((ConnectedComponent.exact heq).map (Embedding.induce ({w}ᶜ : Set V)).toHom)
  have : Nontrivial (G.induce ({w}ᶜ : Set V)).ConnectedComponent := ⟨⟨_, _, hneComp⟩⟩
  have hlt : 1 < Nat.card (G.induce ({w}ᶜ : Set V)).ConnectedComponent := Finite.one_lt_card
  have hle := hG.2 {w} hS hSc
  rw [Set.ncard_singleton] at hle
  omega

/-- No edgeless graph `⊥` on at least three vertices is 1-tough. -/
theorem not_isOneTough_bot_of_three_le_natCard (hcard : 3 ≤ Nat.card V) :
    ¬ IsOneTough (⊥ : SimpleGraph V) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  intro hbot
  have hconn := hbot.connected_of_three_le_natCard hcard
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact not_connected_bot hconn

/-- Every vertex in a 1-tough graph on at least three vertices has at least two neighbors. -/
theorem IsOneTough.two_le_ncard_neighborSet (hcard : 3 ≤ Nat.card V)
    (hG : IsOneTough G) (v : V) : 2 ≤ (G.neighborSet v).ncard := by
  have : Finite V := hG.finite
  have hconn := hG.connected_of_three_le_natCard hcard
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : (G.neighborSet v).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hconn v w).nonempty_neighborSet_left hw.symm
  by_cases hfull : ((G.neighborSet v)ᶜ \ {v}).Nonempty
  · have hI : G.IsIndepSet ({v} : Set V) := by simp [isIndepSet_iff]
    have hvSc : {v} ⊆ (G.neighborSet v)ᶜ := by
      intro x hx hadj
      rw [Set.mem_singleton_iff.mp hx] at hadj
      exact G.irrefl hadj
    have hanti : G.IsAntiCompleteBetween {v} ((G.neighborSet v)ᶜ \ {v}) := by
      intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx] at hadj
      exact hy.1 hadj
    have h1 := IsIndepSet.ncard_add_one_le_card_connectedComponent_induce hI hvSc hanti hfull
    obtain ⟨u, hu, -⟩ := hfull
    have h2 := hG.2 (G.neighborSet v) hS ⟨u, hu⟩
    rw [Set.ncard_singleton] at h1
    omega
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hfull
    have hsub : ({v}ᶜ : Set V) ⊆ G.neighborSet v := fun x hx ↦ by
      by_contra hxS
      exact hx (hfull hxS)
    have hle := Set.ncard_le_ncard hsub
    have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton] at hsum
    omega

/-- `Fintype`-degree specialization of `PaperLib.SimpleGraph.IsOneTough.two_le_ncard_neighborSet`:
every vertex of a 1-tough graph on `3 ≤ Fintype.card V` vertices has degree at least `2`. -/
theorem IsOneTough.two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hG : IsOneTough G) (v : V) : 2 ≤ G.degree v := by
  rw [← ncard_neighborSet]
  exact hG.two_le_ncard_neighborSet (by simpa [Nat.card_eq_fintype_card] using hcard) v

end

end AntiCompleteIndependent

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Path Classification -/

section Witnesses

/-- The complete bipartite graph `K_{2, 3}` on `Fin 5` is not 1-tough, witnessed by the two-vertex
cut `S = {0, 1}` whose deletion leaves the `3`-element independent set `{2, 3, 4}`. -/
theorem not_isOneTough_k23Graph : ¬ IsOneTough k23Graph := by
  let S : Set (Fin 5) := {0, 1}
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hI : k23Graph.IsIndepSet Sᶜ := by
    intro u hu v hv _ hadj
    have hu2 : 2 ≤ u.val := by
      fin_cases u <;> simp_all [S]
    have hv2 : 2 ≤ v.val := by
      fin_cases v <;> simp_all [S]
    rw [k23Graph_adj] at hadj
    omega
  have hSc_card : Sᶜ.ncard = 3 := by
    have hS_card : S.ncard = 2 := Set.ncard_pair h01
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hlt : S.ncard < Sᶜ.ncard := by
    rw [Set.ncard_pair h01, hSc_card]
    omega
  exact IsIndepSet.not_isOneTough_of_compl hI hS Set.Subset.rfl (by simp) hlt

/-- The five-vertex Chvátal witness `chvatalFiveGraph` is 1-tough (since it is Hamiltonian). -/
theorem isOneTough_chvatalFiveGraph : IsOneTough chvatalFiveGraph :=
  IsHamiltonian.isOneTough isHamiltonian_chvatalFiveGraph

/-- A path graph `pathGraph n` (`n : ℕ`) is 1-tough if and only if `n ≤ 2`. -/
theorem isOneTough_pathGraph_iff (n : ℕ) : IsOneTough (pathGraph n) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra! hn
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let S : Set (Fin n) := {v1}
    let I : Set (Fin n) := {v0}
    have hI : (pathGraph n).IsIndepSet I := Set.pairwise_singleton _ _
    have hISc : I ⊆ Sᶜ := by
      intro x hx hxS
      have h01 : v0 = v1 := (Set.mem_singleton_iff.mp hx).symm.trans
        (Set.mem_singleton_iff.mp hxS)
      exact absurd (congrArg Fin.val h01) (by dsimp [v0, v1]; omega)
    have hanti : (pathGraph n).IsAntiCompleteBetween I (Sᶜ \ I) := by
      intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx, pathGraph_adj] at hadj
      have hy1 : y.val = 1 := by
        rcases hadj with hdist | hdist <;> dsimp [v0] at hdist <;> omega
      exact hy.1 (Fin.ext hy1)
    have hne : (Sᶜ \ I).Nonempty := by
      refine ⟨v2, ?_, ?_⟩
      · intro h21
        exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h21)) (by dsimp [v1, v2]; omega)
      · intro h20
        exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h20)) (by dsimp [v0, v2]; omega)
    have hle : S.ncard ≤ I.ncard := by simp [S, I]
    exact IsIndepSet.not_isOneTough_of_compl_ssubset hI ⟨v1, rfl⟩ hISc hanti hne hle h
  · intro hn
    rcases Nat.lt_trichotomy n 2 with hn' | rfl | hn'
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact IsOneTough.of_subsingleton _
    · have htop : pathGraph 2 = ⊤ := by
        ext u v
        fin_cases u <;> fin_cases v <;> decide
      rw [htop]
      exact isOneTough_top
    · omega

/-- Concrete `[Nontrivial]` non-1-tough path witness: `pathGraph 3` is not 1-tough. -/
theorem not_isOneTough_pathGraph_three : ¬ IsOneTough (pathGraph 3) := by
  rw [isOneTough_pathGraph_iff]
  omega

end Witnesses

end SimpleGraph

end PaperLib
