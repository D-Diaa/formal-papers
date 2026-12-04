module

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.HamiltonianCounting
public import PaperLib.Combinatorics.Digraph.Tournament
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Hamiltonian Vertex Lists, Berge's Complement Parity, and Tournament Arc-Reversal Parity

This module develops the list-based Hamiltonian path representation and modulo-`2` Hamiltonian
path parity theorems for finite directed graphs (`Digraph V`) on universe-polymorphic vertex
types, building on `PaperLib.Combinatorics.Digraph.HamiltonianCounting`,
`PaperLib.Combinatorics.Digraph.Tournament`, and `PaperLib.Combinatorics.Digraph.ArcReversal`:

1. **Hamiltonian vertex lists (`Digraph.IsHamiltonianList`)**:
   uniform characterization of Hamiltonian vertex lists `l : List V` valid for both `n = 0` and
   `n ≥ 1` (`l.Nodup ∧ (∀ x : V, x ∈ l) ∧ l.IsChain D.Adj`), converse reversal invariance
   (`Digraph.isHamiltonianList_reverse_iff`), canonical equivalence
   `Digraph.hamiltonianOrderingEquivList` with `Digraph.IsHamiltonianOrdering`, cardinality
   identity `Digraph.hamiltonianPathCount_eq_card_isHamiltonianList`, and existence bridge
   `Digraph.exists_isHamiltonianList_iff_hasDirectedHamiltonPath` to
   `Digraph.HasDirectedHamiltonPath`.
2. **Berge's complement parity theorem**:
   `Digraph.compl_hamiltonianPathCount_modEq` proving
   `(Dᶜ).hamiltonianPathCount ≡ D.hamiltonianPathCount [MOD 2]` for every finite digraph `D` via
   Grinberg–Stanley reciprocity on `PaperLib.Digraph.looplessCompl D`.
3. **Rédei's single-arc reversal parity lemma for tournaments**:
   `Digraph.IsTournament.hamiltonianPathCount_reverseArc_modEq` proving that reversing any pair
   `(v, w)` in a finite tournament `D` (`D.reverseArc v w`) preserves the parity of
   `hamiltonianPathCount`.
4. **Strong connectivity from a directed Hamilton cycle**:
   `Digraph.HasDirectedHamiltonCycle.digraphIsStronglyConnected` bridging
   `Digraph.HasDirectedHamiltonCycle` to `Digraph.IsStronglyConnected`.
5. **Non-vacuity and boundary witnesses (`Fin 0` and `Fin 3`)**:
   empty-type list witness (`Digraph.isHamiltonianList_finZero_nil`) and `3`-tournament parity
   witnesses (`Digraph.isHamiltonianList_cycTournamentFinThree`,
   `Digraph.berge_redei_parity_cycTournamentFinThree_witness`).

## Main declarations

- `Digraph.IsHamiltonianList`, `Digraph.isHamiltonianList_def`, `Digraph.isHamiltonianList_iff`,
  `Digraph.IsHamiltonianList.nodup`, `Digraph.IsHamiltonianList.mem_all`,
  `Digraph.IsHamiltonianList.isChain`, `Digraph.IsHamiltonianList.length_eq_card`
- `Digraph.isHamiltonianList_reverse_iff`, `Digraph.hamiltonianOrderingEquivList`,
  `Digraph.hamiltonianOrderingEquivList_apply`,
  `Digraph.hamiltonianPathCount_eq_card_isHamiltonianList`,
  `Digraph.exists_isHamiltonianList_iff_hasDirectedHamiltonPath`
- `Digraph.compl_hamiltonianPathCount_modEq`
- `Digraph.IsTournament.hamiltonianPathCount_reverseArc_modEq`
- `Digraph.HasDirectedHamiltonCycle.digraphIsStronglyConnected`
- `Digraph.isHamiltonianList_finZero_nil`, `Digraph.isHamiltonianList_cycTournamentFinThree`,
  `Digraph.berge_redei_parity_cycTournamentFinThree_witness`
-/

public section

open Finset Function

namespace Digraph

/-! ### 1. Hamiltonian Vertex Lists -/

section

variable {V : Type*}

/-- A list `l : List V` is a Hamiltonian vertex list of `D` if it is duplicate-free, contains every
vertex of `V`, and consecutive vertices in `l` are joined by directed arcs of `D`. This definition
applies uniformly to both `Fintype.card V = 0` (`l = []`) and `1 ≤ Fintype.card V`. -/
@[expose] def IsHamiltonianList (D : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ (∀ x : V, x ∈ l) ∧ l.IsChain D.Adj

/-- Definitional unfolding of `Digraph.IsHamiltonianList`. -/
lemma isHamiltonianList_def (D : Digraph V) (l : List V) :
    D.IsHamiltonianList l = (l.Nodup ∧ (∀ x : V, x ∈ l) ∧ l.IsChain D.Adj) := rfl

/-- Characterization of `Digraph.IsHamiltonianList`. -/
@[simp, grind =] theorem isHamiltonianList_iff {D : Digraph V} {l : List V} :
    D.IsHamiltonianList l ↔ l.Nodup ∧ (∀ x : V, x ∈ l) ∧ l.IsChain D.Adj := .rfl

/-- A Hamiltonian vertex list has no duplicate vertices. -/
theorem IsHamiltonianList.nodup {D : Digraph V} {l : List V} (hl : D.IsHamiltonianList l) :
    l.Nodup := hl.1

/-- Every vertex of `V` appears in a Hamiltonian vertex list of `D`. -/
theorem IsHamiltonianList.mem_all {D : Digraph V} {l : List V} (hl : D.IsHamiltonianList l)
    (x : V) : x ∈ l := hl.2.1 x

/-- Consecutive vertices in a Hamiltonian vertex list are adjacent in `D`. -/
theorem IsHamiltonianList.isChain {D : Digraph V} {l : List V} (hl : D.IsHamiltonianList l) :
    l.IsChain D.Adj := hl.2.2

/-- Every Hamiltonian vertex list on a finite vertex type has length `Fintype.card V`. -/
theorem IsHamiltonianList.length_eq_card [Fintype V] {D : Digraph V} {l : List V}
    (hl : D.IsHamiltonianList l) : l.length = Fintype.card V := by
  classical
  have hfin : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (hl.mem_all x)
  rw [← List.toFinset_card_of_nodup hl.nodup, hfin, Finset.card_univ]

/-- Reversing a vertex list `l` yields a Hamiltonian list of `D.reverse` if and only if `l` is a
Hamiltonian list of `D`. -/
theorem isHamiltonianList_reverse_iff (D : Digraph V) (l : List V) :
    D.reverse.IsHamiltonianList l.reverse ↔ D.IsHamiltonianList l := by
  simp only [isHamiltonianList_iff, List.nodup_reverse, List.mem_reverse, List.isChain_reverse]
  rfl

/-- Canonical bijection between Hamiltonian orderings `Fin (Fintype.card V) ≃ V` and Hamiltonian
vertex lists `l : List V`, uniform across `Fintype.card V = 0` and `1 ≤ Fintype.card V`. -/
@[expose] noncomputable def hamiltonianOrderingEquivList [Fintype V] (D : Digraph V) :
    {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f} ≃
      {l : List V // D.IsHamiltonianList l} where
  toFun f := ⟨List.ofFn f.1,
    ⟨List.nodup_ofFn.mpr f.1.injective,
      fun x ↦ List.mem_ofFn.mpr ⟨f.1.symm x, f.1.apply_symm_apply x⟩,
      List.isChain_iff_getElem.mpr fun i hi ↦ by
        have hi' : i + 1 < Fintype.card V := by simpa using hi
        simpa using (isHamiltonianOrdering_iff D).mp f.2 i hi'⟩⟩
  invFun l :=
    let hlen : l.1.length = Fintype.card V := l.2.length_eq_card
    let fn : Fin (Fintype.card V) → V := fun i ↦ l.1[i.1]'(hlen.symm ▸ i.isLt)
    have hinj : Function.Injective fn := fun i j hij ↦ Fin.ext <| Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.mp l.2.nodup)
        (a₁ := ⟨i.1, hlen.symm ▸ i.isLt⟩) (a₂ := ⟨j.1, hlen.symm ▸ j.isLt⟩) hij
    ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr
        ⟨hinj, Fintype.card_fin _⟩),
      (isHamiltonianOrdering_iff D).mpr fun i hi ↦ by
        simpa [fn] using List.isChain_iff_getElem.mp l.2.isChain i (hlen.symm ▸ hi)⟩
  left_inv f := Subtype.ext <| Equiv.ext fun i ↦ by
    change (List.ofFn f.1)[i.1]'(by simp) = f.1 i
    rw [List.getElem_ofFn]
  right_inv l := Subtype.ext <| List.ext_getElem (by simp [l.2.length_eq_card]) fun i hi _ ↦ by
    change (List.ofFn (fun j : Fin (Fintype.card V) ↦
      l.1[j.1]'(l.2.length_eq_card.symm ▸ j.isLt)))[i]'(by
        simpa [l.2.length_eq_card] using hi) = l.1[i]
    rw [List.getElem_ofFn]

/-- Underlying list of `D.hamiltonianOrderingEquivList f`. -/
@[simp] theorem hamiltonianOrderingEquivList_apply [Fintype V] (D : Digraph V)
    (f : {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f}) :
    ((D.hamiltonianOrderingEquivList f : List V)) = List.ofFn f.1 := rfl

/-- `D.hamiltonianPathCount` equals `Fintype.card` of the subtype of Hamiltonian vertex lists. -/
theorem hamiltonianPathCount_eq_card_isHamiltonianList [Fintype V] (D : Digraph V)
    [Fintype {l : List V // D.IsHamiltonianList l}] :
    D.hamiltonianPathCount = Fintype.card {l : List V // D.IsHamiltonianList l} := by
  rw [hamiltonianPathCount_def, Nat.card_congr D.hamiltonianOrderingEquivList,
    Nat.card_eq_fintype_card]

/-- On finite nonempty `V`, `D` admits a Hamiltonian vertex list if and only if
`D.HasDirectedHamiltonPath`. -/
theorem exists_isHamiltonianList_iff_hasDirectedHamiltonPath [Fintype V] [Nonempty V]
    (D : Digraph V) :
    (∃ l : List V, D.IsHamiltonianList l) ↔ D.HasDirectedHamiltonPath := by
  rw [← exists_isHamiltonianOrdering_iff_hasDirectedHamiltonPath]
  exact ⟨fun ⟨l, hl⟩ ↦ ⟨(D.hamiltonianOrderingEquivList.symm ⟨l, hl⟩).1,
      (D.hamiltonianOrderingEquivList.symm ⟨l, hl⟩).2⟩,
    fun ⟨f, hf⟩ ↦ ⟨(D.hamiltonianOrderingEquivList ⟨f, hf⟩).1,
      (D.hamiltonianOrderingEquivList ⟨f, hf⟩).2⟩⟩

end

/-! ### 2. Berge's Complement Parity Theorem -/

section

variable {V : Type*}

private lemma compl_loopless_eq_looplessCompl (D : Digraph V) :
    (Dᶜ).loopless = PaperLib.Digraph.looplessCompl D := by
  ext u v
  simp only [loopless_adj, compl_adj, PaperLib.Digraph.looplessCompl_adj]
  exact and_comm

private lemma two_dvd_neg_one_pow_sub_neg_one_pow (a b : ℕ) :
    (2 : ℤ) ∣ (-1 : ℤ) ^ a - (-1 : ℤ) ^ b := by
  rcases neg_one_pow_eq_or ℤ a with ha | ha <;> rcases neg_one_pow_eq_or ℤ b with hb | hb <;>
    rw [ha, hb] <;> norm_num

/-- **Berge's complement parity theorem**: for every finite directed graph `D`, the number of
directed Hamiltonian paths in the complement digraph `Dᶜ` has the same parity as in `D`. -/
theorem compl_hamiltonianPathCount_modEq [Fintype V] (D : Digraph V) :
    (Dᶜ).hamiltonianPathCount ≡ D.hamiltonianPathCount [MOD 2] := by
  classical
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hcompl : (Dᶜ).hamiltonianPathCount =
      (PaperLib.Digraph.looplessCompl D).hamiltonianPathCount := by
    rw [← (Dᶜ).hamiltonianPathCount_loopless, compl_loopless_eq_looplessCompl]
  rw [hcompl, (PaperLib.Digraph.looplessCompl D).hamiltonianPathCount_eq_sum_grinbergStanley,
    D.hamiltonianPathCount_eq_sum_grinbergStanley]
  have hfilt : (Finset.univ : Finset (Equiv.Perm V)).filter
      (PaperLib.Digraph.looplessCompl D).IsGrinbergStanleyPerm =
      (Finset.univ : Finset (Equiv.Perm V)).filter D.IsGrinbergStanleyPerm := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isGrinbergStanleyPerm_looplessCompl_iff]
  rw [hfilt, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun σ _ ↦
    two_dvd_neg_one_pow_sub_neg_one_pow (D.grinbergStanleyPhi σ)
      ((PaperLib.Digraph.looplessCompl D).grinbergStanleyPhi σ)

end

/-! ### 3. Rédei's Single-Arc Reversal Lemma and Hamilton-Cycle Strong Connectivity -/

section

variable {V : Type*}

/-- **Rédei's single-arc reversal parity lemma**: reversing any pair `(v, w)` in a finite
tournament `D` preserves the parity of the number of directed Hamiltonian paths. -/
theorem IsTournament.hamiltonianPathCount_reverseArc_modEq [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (v w : V) :
    D.hamiltonianPathCount ≡ (D.reverseArc v w).hamiltonianPathCount [MOD 2] := by
  have hrevT : (D.reverseArc v w).IsTournament :=
    isOrientationOf_reverseArc_iff.mpr hD.isOrientationOf_top
  rw [Nat.ModEq, Nat.odd_iff.mp hD.odd_hamiltonianPathCount,
    Nat.odd_iff.mp hrevT.odd_hamiltonianPathCount]

/-- Every finite directed graph admitting a directed Hamilton cycle is strongly connected in the
sense of `Digraph.IsStronglyConnected`. -/
theorem HasDirectedHamiltonCycle.digraphIsStronglyConnected [Fintype V] {D : Digraph V}
    (h : D.HasDirectedHamiltonCycle) : D.IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_quiver.mpr h.isStronglyConnected

end

/-! ### 4. Boundary and Non-Vacuity Witnesses (`Fin 0` and `Fin 3`) -/

section

/-- On `Fin 0`, the empty vertex list `[]` is a Hamiltonian list of `(⊥ : Digraph (Fin 0))`. -/
theorem isHamiltonianList_finZero_nil : (⊥ : Digraph (Fin 0)).IsHamiltonianList [] :=
  ⟨List.nodup_nil, fun x ↦ Fin.elim0 x, List.IsChain.nil⟩

/-- Positive and negative witnesses for `IsHamiltonianList` on `cycTournamentFinThree`:
`[0, 1, 2]` is a Hamiltonian list, whereas `[0, 2, 1]` is not. -/
theorem isHamiltonianList_cycTournamentFinThree :
    cycTournamentFinThree.IsHamiltonianList [0, 1, 2] ∧
      ¬ cycTournamentFinThree.IsHamiltonianList [0, 2, 1] := by
  refine ⟨⟨by decide, fun x ↦ by fin_cases x <;> decide, ?_⟩, fun h ↦ ?_⟩
  · simp [List.isChain_cons_cons]
  · have hchain := h.isChain
    simp [List.isChain_cons_cons] at hchain

/-- Parity witness on `cycTournamentFinThree`: both `(cycTournamentFinThreeᶜ).hamiltonianPathCount`
and `(cycTournamentFinThree.reverseArc 0 1).hamiltonianPathCount` are congruent to
`cycTournamentFinThree.hamiltonianPathCount` modulo `2`. -/
theorem berge_redei_parity_cycTournamentFinThree_witness :
    (cycTournamentFinThreeᶜ).hamiltonianPathCount ≡
      cycTournamentFinThree.hamiltonianPathCount [MOD 2] ∧
    cycTournamentFinThree.hamiltonianPathCount ≡
      (cycTournamentFinThree.reverseArc 0 1).hamiltonianPathCount [MOD 2] :=
  ⟨compl_hamiltonianPathCount_modEq cycTournamentFinThree,
    isTournament_cycTournamentFinThree.hamiltonianPathCount_reverseArc_modEq 0 1⟩

end

end Digraph
