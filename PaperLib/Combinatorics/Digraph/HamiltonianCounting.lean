module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Permutation.PermCycle.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Hamiltonian Path Counting, Grinberg–Stanley Reciprocity, and Berge's Parity Theorem

Exact enumeration and parity theory for directed Hamiltonian paths in finite directed graphs
(`Digraph V`), proving the Grinberg–Stanley permutation expansion (Grinberg and Stanley,
*The Rédei–Berge symmetric function and Hamiltonian paths in directed graphs*), its tournament
specialization, Berge's oddness theorem, Rédei's theorem, and transitive uniqueness:

1. **Loopless complement bridges**: additional properties of `PaperLib.Digraph.looplessCompl`
   (imported from `PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic`), including
   loop-truncation invariance, `looplessCompl_top`, antitonicity, `mapEquiv` equivariance, and
   tournament reversal.
2. **Hamiltonian orderings and path counts**: `IsHamiltonianOrdering`, `hamiltonianPathCount`,
   `hamiltonianPathListSet`, functoriality (`Iso`, `mapEquiv`, `reverse`), and `IsDirectedPath`
   bijection.
3. **Grinberg–Stanley reciprocity**: `IsGrinbergStanleyPerm`, `grinbergStanleyPhi`,
   `concreteCycles`/`IsOneFactor`/`sign` bridges, and `hamiltonianPathCount_eq_sum_grinbergStanley`.
4. **Tournaments, Berge's parity, and Rédei's theorem**: `hamiltonianPathCount_eq_sum_oddOrder`,
   `odd_hamiltonianPathCount`, `hamiltonianPathCount_pos`, and `hamiltonianPathCount_ofLinearOrder`.
5. **Three-vertex benchmarks (`Fin 3`)**: `cycTournamentFinThree` (`3`), `ofLinearOrder` (`1`),
   `(⊥ : Digraph (Fin 3))` (`0`), and Grinberg–Stanley witnesses.

## Main declarations

- `Digraph.looplessCompl_loopless`, `Digraph.looplessCompl_top`, `Digraph.looplessCompl_anti`,
  `Digraph.looplessCompl_mapEquiv`, `Digraph.IsTournament.looplessCompl_eq_reverse`
- `Digraph.IsHamiltonianOrdering`, `Digraph.hamiltonianPathCount`, `Digraph.hamiltonianPathListSet`,
  `Digraph.hamiltonianPathCount_loopless`, `Digraph.Iso.hamiltonianPathCount_eq`,
  `Digraph.hamiltonianPathCount_mapEquiv`, `Digraph.hamiltonianPathCount_bot_of_two_le`,
  `Digraph.hamiltonianPathCount_eq_card_isDirectedPath`,
  `Digraph.hamiltonianPathCount_eq_ncard_hamiltonianPathListSet`
- `Digraph.IsGrinbergStanleyPerm`, `Digraph.grinbergStanleyPhi`,
  `Digraph.hamiltonianPathCount_eq_sum_grinbergStanley`
- `Digraph.IsTournament.hamiltonianPathCount_eq_sum_oddOrder`,
  `Digraph.IsTournament.odd_hamiltonianPathCount`, `Digraph.IsTournament.hamiltonianPathCount_pos`,
  `Digraph.hamiltonianPathCount_ofLinearOrder`
- `Digraph.hamiltonianPathCount_cycTournamentFinThree`, `Digraph.hamiltonianPathCount_bot_finThree`,
  `Digraph.hamiltonianPathCount_ofLinearOrder_finThree`,
  `Digraph.grinbergStanley_finThree_witnesses`
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Loopless Complement Bridges -/

section LooplessCompl
variable {V W : Type*}

/-- Decidable adjacency instance for `PaperLib.Digraph.looplessCompl D`. -/
instance instDecidableRelLooplessComplAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (PaperLib.Digraph.looplessCompl D).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ D.Adj u v) (PaperLib.Digraph.looplessCompl_adj D u v).symm

/-- Loopless truncation does not change `PaperLib.Digraph.looplessCompl D`. -/
@[simp] theorem looplessCompl_loopless (D : Digraph V) :
    PaperLib.Digraph.looplessCompl D.loopless = PaperLib.Digraph.looplessCompl D := by
  ext; simp; tauto

/-- The loopless complement of `⊤` is `⊥`. -/
@[simp] theorem looplessCompl_top : PaperLib.Digraph.looplessCompl (⊤ : Digraph V) = ⊥ := by
  ext; simp

/-- `PaperLib.Digraph.looplessCompl` reverses spanning subdigraph inclusion. -/
theorem looplessCompl_anti : Antitone (PaperLib.Digraph.looplessCompl (V := V)) :=
  fun _ _ h u v hadj ↦ by
    rw [PaperLib.Digraph.looplessCompl_adj] at hadj ⊢
    exact ⟨hadj.1, fun hD ↦ hadj.2 (h hD)⟩

/-- `PaperLib.Digraph.looplessCompl` commutes with vertex-bijection pushforward
`Digraph.mapEquiv`. -/
@[simp] theorem looplessCompl_mapEquiv (D : Digraph V) (e : V ≃ W) :
    PaperLib.Digraph.looplessCompl (D.mapEquiv e) = (PaperLib.Digraph.looplessCompl D).mapEquiv e :=
  by ext; simp [e.symm.injective.ne_iff]

/-- In a tournament `D`, `PaperLib.Digraph.looplessCompl D = D.reverse`. -/
theorem IsTournament.looplessCompl_eq_reverse {D : Digraph V} (hD : D.IsTournament) :
    PaperLib.Digraph.looplessCompl D = D.reverse := by
  ext u v; rw [PaperLib.Digraph.looplessCompl_adj, reverse_adj]
  exact ⟨fun ⟨hne, hnuv⟩ ↦ (hD.adj_iff_not_adj hne.symm).mpr hnuv,
    fun hvu ↦ ⟨(hD.isLoopless.ne_of_adj hvu).symm, hD.isOriented.not_adj_symm hvu⟩⟩

end LooplessCompl

/-! ### 2. Hamiltonian Orderings, Path Counts, and Directed-Path Bridges -/

section HamiltonianCount
variable {V W : Type*}

/-- A bijection `f : Fin (Fintype.card V) ≃ V` is a Hamiltonian ordering of `D` if consecutive
vertices `f ⟨i, _⟩` and `f ⟨i + 1, _⟩` are joined by an arc of `D`. -/
def IsHamiltonianOrdering (D : Digraph V) [Fintype V] (f : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < Fintype.card V), D.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)

/-- Definitional unfolding of `Digraph.IsHamiltonianOrdering`. -/
lemma isHamiltonianOrdering_def (D : Digraph V) [Fintype V] (f : Fin (Fintype.card V) ≃ V) :
    D.IsHamiltonianOrdering f = ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      D.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := rfl

/-- Characterization of `Digraph.IsHamiltonianOrdering`. -/
@[grind =] theorem isHamiltonianOrdering_iff (D : Digraph V) [Fintype V]
    {f : Fin (Fintype.card V) ≃ V} : D.IsHamiltonianOrdering f ↔
      ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
        D.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := .rfl

/-- Decidability of `D.IsHamiltonianOrdering` given `[DecidableRel D.Adj]`. -/
instance instDecidablePredIsHamiltonianOrdering [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] : DecidablePred D.IsHamiltonianOrdering := fun f ↦ decidable_of_iff
  (∀ i : Fin (Fintype.card V - 1), D.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩))
  ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- Hamiltonian orderings are preserved under spanning superdigraphs. -/
theorem IsHamiltonianOrdering.mono [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {f : Fin (Fintype.card V) ≃ V} (hf : D₁.IsHamiltonianOrdering f) :
    D₂.IsHamiltonianOrdering f := fun i hi ↦ hle (hf i hi)

/-- Self-loops do not affect Hamiltonian orderings. -/
@[simp] theorem isHamiltonianOrdering_loopless_iff [Fintype V] (D : Digraph V)
    (f : Fin (Fintype.card V) ≃ V) :
    D.loopless.IsHamiltonianOrdering f ↔ D.IsHamiltonianOrdering f :=
  ⟨fun h ↦ h.mono D.loopless_le, fun h i hi ↦ ⟨h i hi, fun heq ↦ by
    have hfin := congrArg Fin.val (f.injective heq); simp only at hfin; omega⟩⟩

/-- Reversing `f` along `Fin.revPerm` gives a Hamiltonian ordering of `D.reverse` iff `f` is one
of `D`. -/
theorem isHamiltonianOrdering_reverse_iff [Fintype V] (D : Digraph V)
    (f : Fin (Fintype.card V) ≃ V) :
    D.reverse.IsHamiltonianOrdering (Fin.revPerm.trans f) ↔ D.IsHamiltonianOrdering f := by
  set n := Fintype.card V
  have hrev (j : ℕ) (hj : j + 1 < n) : Fin.rev ⟨j, Nat.lt_of_succ_lt hj⟩ =
      ⟨(n - 2 - j) + 1, by omega⟩ ∧ Fin.rev ⟨j + 1, hj⟩ = ⟨n - 2 - j, by omega⟩ :=
    ⟨Fin.ext (by simp [Fin.val_rev]; omega), Fin.ext (by simp [Fin.val_rev]; omega)⟩
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hrev (n - 2 - i) (by omega); have hs := h (n - 2 - i) (by omega)
    simp only [Equiv.trans_apply, Fin.revPerm_apply, h1, h2, reverse_adj] at hs
    rwa [show (⟨n - 2 - (n - 2 - i), by omega⟩ : Fin n) = ⟨i, Nat.lt_of_succ_lt hi⟩ from Fin.ext
      (by dsimp; omega), show (⟨n - 2 - (n - 2 - i) + 1, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ from
      Fin.ext (by dsimp; omega)] at hs
  · obtain ⟨h1, h2⟩ := hrev i hi; simp only [Equiv.trans_apply, Fin.revPerm_apply, h1, h2,
      reverse_adj]; exact h (n - 2 - i) (by omega)

/-- On finite nonempty `V`, `D` has a Hamiltonian ordering iff `D.HasDirectedHamiltonPath`. -/
theorem exists_isHamiltonianOrdering_iff_hasDirectedHamiltonPath [Fintype V] [Nonempty V]
    (D : Digraph V) :
    (∃ f : Fin (Fintype.card V) ≃ V, D.IsHamiltonianOrdering f) ↔ D.HasDirectedHamiltonPath := by
  rw [hasDirectedHamiltonPath_iff]; exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

/-- Number of directed Hamiltonian orderings `Fin (Fintype.card V) ≃ V` of a finite digraph `D`. -/
noncomputable def hamiltonianPathCount (D : Digraph V) [Fintype V] : ℕ :=
  Nat.card {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f}

/-- Definitional unfolding of `Digraph.hamiltonianPathCount`. -/
lemma hamiltonianPathCount_def (D : Digraph V) [Fintype V] : D.hamiltonianPathCount =
    Nat.card {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f} := rfl

/-- `D.hamiltonianPathCount` equals `Fintype.card` of the subtype of Hamiltonian orderings. -/
theorem hamiltonianPathCount_eq_card_subtype [Fintype V] (D : Digraph V)
    [Fintype {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f}] : D.hamiltonianPathCount =
      Fintype.card {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f} :=
  Nat.card_eq_fintype_card

/-- On decidable adjacency, `D.hamiltonianPathCount` is the filtered finset cardinality. -/
theorem hamiltonianPathCount_eq_card_filter [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : D.hamiltonianPathCount =
      #{f : Fin (Fintype.card V) ≃ V | D.IsHamiltonianOrdering f} := by
  rw [hamiltonianPathCount_eq_card_subtype, Fintype.card_subtype]

/-- Hamiltonian path count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem hamiltonianPathCount_mono [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₁.hamiltonianPathCount ≤ D₂.hamiltonianPathCount := by
  classical rw [hamiltonianPathCount_eq_card_filter, hamiltonianPathCount_eq_card_filter]
  exact Finset.card_le_card fun f hf ↦ by
    simp only [Finset.mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.mono hle⟩

/-- Deleting self-loops leaves `hamiltonianPathCount` unchanged. -/
@[simp] theorem hamiltonianPathCount_loopless [Fintype V] (D : Digraph V) :
    D.loopless.hamiltonianPathCount = D.hamiltonianPathCount := by
  simp only [hamiltonianPathCount_def, isHamiltonianOrdering_loopless_iff]

/-- Reversing all arcs preserves `hamiltonianPathCount`. -/
@[simp] theorem hamiltonianPathCount_reverse [Fintype V] (D : Digraph V) :
    D.reverse.hamiltonianPathCount = D.hamiltonianPathCount := Nat.card_congr
  { toFun := fun f ↦ ⟨Fin.revPerm.trans f.1, by
      have h := isHamiltonianOrdering_reverse_iff D (Fin.revPerm.trans f.1)
      rw [show Fin.revPerm.trans (Fin.revPerm.trans f.1) = f.1 from Equiv.ext fun _ ↦ by
        simp] at h; exact h.mp f.2⟩
    invFun := fun f ↦ ⟨Fin.revPerm.trans f.1, (isHamiltonianOrdering_reverse_iff D f.1).mpr f.2⟩
    left_inv := fun _ ↦ Subtype.ext <| Equiv.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| Equiv.ext fun _ ↦ by simp }

/-- Digraph isomorphisms preserve `hamiltonianPathCount`. -/
theorem Iso.hamiltonianPathCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.hamiltonianPathCount = D.hamiltonianPathCount := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  exact Nat.card_congr <| Equiv.subtypeEquiv
    { toFun := fun g ↦ (Fin.castOrderIso hcard).toEquiv.trans (g.trans φ.symm.toEquiv)
      invFun := fun f ↦ (Fin.castOrderIso hcard.symm).toEquiv.trans (f.trans φ.toEquiv)
      left_inv := fun _ ↦ Equiv.ext fun _ ↦ by simp
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ by simp } fun g ↦
    ⟨fun hg i hi ↦ φ.symm.map_rel_iff.mpr (hg i (hcard ▸ hi)),
     fun hf i hi ↦ φ.symm.map_rel_iff.mp (hf i (hcard.symm ▸ hi))⟩

/-- Transporting a digraph along a vertex bijection preserves `hamiltonianPathCount`. -/
@[simp] theorem hamiltonianPathCount_mapEquiv [Fintype V] [Fintype W] (D : Digraph V)
    (e : V ≃ W) : (D.mapEquiv e).hamiltonianPathCount = D.hamiltonianPathCount :=
  (D.isoMapEquiv e).hamiltonianPathCount_eq

/-- Every digraph on a subsingleton vertex type has `hamiltonianPathCount = 1`. -/
theorem hamiltonianPathCount_of_subsingleton [Fintype V] [Subsingleton V] (D : Digraph V) :
    D.hamiltonianPathCount = 1 := by
  classical
  have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  rw [hamiltonianPathCount_eq_card_filter, Finset.filter_true_of_mem (fun f _ i hi ↦ by omega),
    Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1 <;> simp [*]

/-- On at least two vertices, the empty digraph `⊥` has `hamiltonianPathCount = 0`. -/
theorem hamiltonianPathCount_bot_of_two_le [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    (⊥ : Digraph V).hamiltonianPathCount = 0 := by
  classical rw [hamiltonianPathCount_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; exact fun f _ hf ↦ hf 0 (by omega)

/-- `(⊤ : Digraph V).loopless` has `(Fintype.card V)!` Hamiltonian orderings. -/
theorem hamiltonianPathCount_top_loopless [Fintype V] :
    (⊤ : Digraph V).loopless.hamiltonianPathCount = (Fintype.card V).factorial := by
  classical
  rw [hamiltonianPathCount_eq_card_filter, Finset.filter_true_of_mem fun f _ i hi ↦ ⟨trivial,
      fun heq ↦ by have hfin := congrArg Fin.val (f.injective heq); simp only at hfin; omega⟩,
    Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]

/-- The complete digraph `⊤` has `(Fintype.card V)!` Hamiltonian orderings. -/
theorem hamiltonianPathCount_top [Fintype V] :
    (⊤ : Digraph V).hamiltonianPathCount = (Fintype.card V).factorial := by
  rw [← hamiltonianPathCount_loopless]; exact hamiltonianPathCount_top_loopless

/-- On finite nonempty `V`, `0 < D.hamiltonianPathCount` iff `D.HasDirectedHamiltonPath`. -/
theorem hamiltonianPathCount_pos_iff_hasDirectedHamiltonPath [Fintype V] [Nonempty V]
    (D : Digraph V) : 0 < D.hamiltonianPathCount ↔ D.HasDirectedHamiltonPath := by
  rw [hamiltonianPathCount_def, Nat.card_pos_iff,
    ← exists_isHamiltonianOrdering_iff_hasDirectedHamiltonPath]
  exact ⟨fun ⟨⟨f, hf⟩, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩, Subtype.finite⟩⟩

/-- The set of spanning simple directed path lists `P : List V` of length `Fintype.card V`. -/
def hamiltonianPathListSet (D : Digraph V) [Fintype V] : Set (List V) :=
  {P : List V | D.IsDirectedPath P ∧ P.length = Fintype.card V}

/-- Definitional unfolding of `Digraph.hamiltonianPathListSet`. -/
lemma hamiltonianPathListSet_def (D : Digraph V) [Fintype V] :
    D.hamiltonianPathListSet = {P : List V | D.IsDirectedPath P ∧ P.length = Fintype.card V} := rfl

/-- Membership characterization for `Digraph.hamiltonianPathListSet`. -/
@[simp, grind =] theorem mem_hamiltonianPathListSet_iff (D : Digraph V) [Fintype V]
    {P : List V} : P ∈ D.hamiltonianPathListSet ↔ D.IsDirectedPath P ∧ P.length = Fintype.card V :=
  .rfl

/-- `D.hamiltonianPathListSet` is finite whenever `V` is finite. -/
theorem hamiltonianPathListSet_finite (D : Digraph V) [Fintype V] :
    D.hamiltonianPathListSet.Finite :=
  (Set.finite_range (List.ofFn : (Fin (Fintype.card V) → V) → List V)).subset fun P ⟨_, hlen⟩ ↦
    ⟨fun i ↦ P[i.val]'(by omega), List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by
      rw [List.getElem_ofFn]⟩

/-- Finite type instance on spanning directed-path vertex lists. -/
noncomputable instance fintypeSubtypeHamiltonianPathList [Fintype V] (D : Digraph V) :
    Fintype {P : List V // D.IsDirectedPath P ∧ P.length = Fintype.card V} :=
  (D.hamiltonianPathListSet_finite).fintype

/-- Canonical bijection between Hamiltonian orderings and spanning directed-path vertex lists. -/
noncomputable def hamiltonianOrderingEquivPathList [Fintype V] [Nonempty V] (D : Digraph V) :
    {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f} ≃
      {P : List V // D.IsDirectedPath P ∧ P.length = Fintype.card V} where
  toFun f := ⟨List.ofFn f.1, ⟨List.length_pos_iff_ne_nil.mp (by simp [Fintype.card_pos]),
    List.nodup_ofFn.mpr f.1.injective, List.isChain_iff_getElem.mpr fun i hi ↦ by
      simpa using f.2 i (by simpa using hi)⟩, List.length_ofFn⟩
  invFun P := ⟨Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ P.1[i.1]'(P.2.2.symm ▸ i.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj
      ((List.nodup_iff_injective_getElem.mp P.2.1.nodup) (a₁ := ⟨i.1, P.2.2.symm ▸ i.isLt⟩)
        (a₂ := ⟨j.1, P.2.2.symm ▸ j.isLt⟩) hij)), Fintype.card_fin _⟩),
    fun i hi ↦ List.isChain_iff_getElem.mp P.2.1.isChain i (P.2.2.symm ▸ hi)⟩
  left_inv f := Subtype.ext <| Equiv.ext fun _ ↦ by dsimp only; simp
  right_inv P := Subtype.ext <| List.ext_getElem (by simp [P.2.2]) fun i hi _ ↦ by
    change (List.ofFn (fun j : Fin (Fintype.card V) ↦ P.1[j.1]'(P.2.2.symm ▸ j.isLt)))[i]'
      (by simpa [P.2.2] using hi) = P.1[i]; rw [List.getElem_ofFn]

/-- Evaluation of `hamiltonianOrderingEquivPathList` on a Hamiltonian ordering `f`. -/
@[simp] theorem hamiltonianOrderingEquivPathList_apply [Fintype V] [Nonempty V] (D : Digraph V)
    (f : {f : Fin (Fintype.card V) ≃ V // D.IsHamiltonianOrdering f}) :
    ((D.hamiltonianOrderingEquivPathList f : List V)) = List.ofFn f.1 := rfl

/-- On nonempty finite `V`, `D.hamiltonianPathCount` equals the cardinality of spanning
directed-path vertex lists. -/
theorem hamiltonianPathCount_eq_card_isDirectedPath [Fintype V] [Nonempty V] (D : Digraph V) :
    D.hamiltonianPathCount = Fintype.card
      {P : List V // D.IsDirectedPath P ∧ P.length = Fintype.card V} := by
  rw [hamiltonianPathCount_def, Nat.card_congr D.hamiltonianOrderingEquivPathList,
    Nat.card_eq_fintype_card]

/-- On nonempty finite `V`, `D.hamiltonianPathCount` equals `(D.hamiltonianPathListSet).ncard`. -/
theorem hamiltonianPathCount_eq_ncard_hamiltonianPathListSet [Fintype V] [Nonempty V]
    (D : Digraph V) : D.hamiltonianPathCount = D.hamiltonianPathListSet.ncard := by
  rw [D.hamiltonianPathCount_eq_card_isDirectedPath, ← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq D.hamiltonianPathListSet

end HamiltonianCount

/-! ### 3. Grinberg–Stanley Permutations and Reciprocity Theorem -/

section GrinbergStanley
variable {V : Type*}

/-- A permutation `σ : Equiv.Perm V` is Grinberg–Stanley for `D` if every cycle factor
`c ∈ σ.cycleFactorsFinset` is a directed cycle of `D` or of `PaperLib.Digraph.looplessCompl D`. -/
def IsGrinbergStanleyPerm (D : Digraph V) [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) : Prop :=
  ∀ c ∈ σ.cycleFactorsFinset,
    (∀ x ∈ c.support, D.Adj x (c x)) ∨
      (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x))

/-- Definitional unfolding of `Digraph.IsGrinbergStanleyPerm`. -/
lemma isGrinbergStanleyPerm_def (D : Digraph V) [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    D.IsGrinbergStanleyPerm σ = ∀ c ∈ σ.cycleFactorsFinset,
      (∀ x ∈ c.support, D.Adj x (c x)) ∨
        (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)) := rfl

/-- Characterization of `Digraph.IsGrinbergStanleyPerm`. -/
@[grind =] theorem isGrinbergStanleyPerm_iff (D : Digraph V) [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} : D.IsGrinbergStanleyPerm σ ↔ ∀ c ∈ σ.cycleFactorsFinset,
      (∀ x ∈ c.support, D.Adj x (c x)) ∨
        (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)) := .rfl

/-- Decidability of `D.IsGrinbergStanleyPerm` given `[DecidableRel D.Adj]`. -/
instance instDecidablePredIsGrinbergStanleyPerm [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] : DecidablePred D.IsGrinbergStanleyPerm :=
  fun _ ↦ inferInstanceAs (Decidable (∀ c ∈ _, _ ∨ _))

/-- Self-loops do not affect `IsGrinbergStanleyPerm`. -/
@[simp] theorem isGrinbergStanleyPerm_loopless_iff [Fintype V] [DecidableEq V] (D : Digraph V)
    (σ : Equiv.Perm V) : D.loopless.IsGrinbergStanleyPerm σ ↔ D.IsGrinbergStanleyPerm σ := by
  simp only [isGrinbergStanleyPerm_iff, loopless_adj, looplessCompl_loopless]
  exact forall₂_congr fun _ _ ↦ or_congr (forall₂_congr fun _ hx ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Equiv.Perm.mem_support.mp hx).symm⟩⟩) Iff.rfl

/-- Passing to the loopless complement preserves `IsGrinbergStanleyPerm`. -/
@[simp] theorem isGrinbergStanleyPerm_looplessCompl_iff [Fintype V] [DecidableEq V]
    (D : Digraph V) (σ : Equiv.Perm V) :
    (PaperLib.Digraph.looplessCompl D).IsGrinbergStanleyPerm σ ↔ D.IsGrinbergStanleyPerm σ := by
  simp only [isGrinbergStanleyPerm_iff, PaperLib.Digraph.looplessCompl_looplessCompl_eq_loopless]
  refine forall₂_congr fun _ _ ↦ or_comm.trans (or_congr (forall₂_congr fun _ hx ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Equiv.Perm.mem_support.mp hx).symm⟩⟩) Iff.rfl)

private lemma perm_apply_inv_eq {α : Type*} (c : Equiv.Perm α) (x : α) : c (c⁻¹ x) = x := by
  change (c * c⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]
private lemma perm_inv_apply_eq {α : Type*} (c : Equiv.Perm α) (x : α) : c⁻¹ (c x) = x := by
  change (c⁻¹ * c) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]
private lemma mem_cycleFactorsFinset_inv_iff [Fintype V] [DecidableEq V] (σ c : Equiv.Perm V) :
    c ∈ σ⁻¹.cycleFactorsFinset ↔ c⁻¹ ∈ σ.cycleFactorsFinset := by
  simp only [Equiv.Perm.mem_cycleFactorsFinset_iff, Equiv.Perm.support_inv]
  refine and_congr ⟨fun h ↦ h.inv, fun h ↦ by simpa using h.inv⟩ ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hmem : c⁻¹ a ∈ c.support := by
      rw [← Equiv.Perm.support_inv c]; exact Equiv.Perm.apply_mem_support.mpr (by simpa using ha)
    have h1 := h (c⁻¹ a) hmem; rw [perm_apply_inv_eq] at h1
    have h2 := congrArg (fun x ↦ σ x) h1; rw [perm_apply_inv_eq] at h2; exact h2.symm
  · have h1 := h (c a) (Equiv.Perm.apply_mem_support.mpr ha); rw [perm_inv_apply_eq] at h1
    have h2 := congrArg (fun x ↦ σ⁻¹ x) h1; rw [perm_inv_apply_eq] at h2; exact h2.symm
private lemma forall_inv_adj_iff [Fintype V] [DecidableEq V] (E : Digraph V) (c : Equiv.Perm V) :
    (∀ x ∈ c⁻¹.support, E.reverse.Adj x (c⁻¹ x)) ↔ ∀ x ∈ c.support, E.Adj x (c x) := by
  rw [Equiv.Perm.support_inv]; refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := h (c x) (Equiv.Perm.apply_mem_support.mpr hx); rwa [perm_inv_apply_eq] at h1
  · have hmem : c⁻¹ x ∈ c.support := by
      rw [← Equiv.Perm.support_inv c]; exact Equiv.Perm.apply_mem_support.mpr (by simpa using hx)
    have h1 := h (c⁻¹ x) hmem; rwa [perm_apply_inv_eq] at h1

/-- `σ⁻¹` is Grinberg–Stanley in `D.reverse` iff `σ` is Grinberg–Stanley in `D`. -/
@[simp] theorem isGrinbergStanleyPerm_reverse_iff [Fintype V] [DecidableEq V] (D : Digraph V)
    (σ : Equiv.Perm V) : D.reverse.IsGrinbergStanleyPerm σ⁻¹ ↔ D.IsGrinbergStanleyPerm σ := by
  simp only [isGrinbergStanleyPerm_iff, ← PaperLib.Digraph.reverse_looplessCompl]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have h' := h c⁻¹ (by rwa [mem_cycleFactorsFinset_inv_iff, inv_inv])
    rwa [forall_inv_adj_iff D c, forall_inv_adj_iff (PaperLib.Digraph.looplessCompl D) c] at h'
  · have h' := h c⁻¹ ((mem_cycleFactorsFinset_inv_iff σ c).mp hc)
    rwa [← forall_inv_adj_iff D c⁻¹, ← forall_inv_adj_iff (PaperLib.Digraph.looplessCompl D) c⁻¹,
      inv_inv] at h'

/-- The identity permutation `1` is always a Grinberg–Stanley permutation of `D`. -/
@[simp] theorem isGrinbergStanleyPerm_one [Fintype V] [DecidableEq V] (D : Digraph V) :
    D.IsGrinbergStanleyPerm 1 := fun _ hc ↦ by simp [Equiv.Perm.cycleFactorsFinset_one] at hc

/-- Every directed 1-factor of `D` is a Grinberg–Stanley permutation of `D`. -/
theorem isGrinbergStanleyPerm_of_isOneFactor [Fintype V] [DecidableEq V] {D : Digraph V}
    {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) : D.IsGrinbergStanleyPerm σ := fun c hc ↦
  .inl fun x hx ↦ by rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]; exact hσ x

/-- Characterization of `D.IsGrinbergStanleyPerm σ` in terms of
`PaperLib.Equiv.Perm.concreteCycles σ`. -/
theorem isGrinbergStanleyPerm_iff_concreteCycles [Fintype V] [DecidableEq V]
    (D : Digraph V) (σ : Equiv.Perm V) :
    D.IsGrinbergStanleyPerm σ ↔ ∀ b ∈ PaperLib.Equiv.Perm.concreteCycles σ, 2 ≤ #b.support →
      (∀ x ∈ b.support, D.Adj x (b.toPerm x)) ∨
        (∀ x ∈ b.support, (PaperLib.Digraph.looplessCompl D).Adj x (b.toPerm x)) := by
  refine ⟨fun h b hb h2 ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := PaperLib.Equiv.Perm.ConcreteCycle.two_le_card_support_iff.mp h2
    simpa only [PaperLib.Equiv.Perm.ConcreteCycle.support_ofIsCycle,
      PaperLib.Equiv.Perm.ConcreteCycle.toPerm_ofIsCycle] using
      h c (PaperLib.Equiv.Perm.ofIsCycle_mem_concreteCycles_iff.mp hb)
  · have hc_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    simpa only [PaperLib.Equiv.Perm.ConcreteCycle.support_ofIsCycle,
      PaperLib.Equiv.Perm.ConcreteCycle.toPerm_ofIsCycle] using
      h (.ofIsCycle c hc_is) (PaperLib.Equiv.Perm.ofIsCycle_mem_concreteCycles_iff.mpr hc)
        (by
          rw [PaperLib.Equiv.Perm.ConcreteCycle.support_ofIsCycle]
          exact hc_is.two_le_card_support)

/-- Grinberg–Stanley exponent `φ_D(σ)`: sum of `#c.support - 1` over
`PaperLib.Digraph.looplessCompl D`-cycles. -/
noncomputable def grinbergStanleyPhi (D : Digraph V) [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : ℕ := by
  classical exact ∑ c ∈ σ.cycleFactorsFinset with
    (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)), (c.support.card - 1)

/-- Definitional unfolding of `Digraph.grinbergStanleyPhi`. -/
lemma grinbergStanleyPhi_def (D : Digraph V) [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    D.grinbergStanleyPhi σ = by classical exact ∑ c ∈ σ.cycleFactorsFinset with
      (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)), (c.support.card - 1) := rfl

/-- Explicit `Finset.filter` evaluation of `D.grinbergStanleyPhi σ` under `[DecidableRel D.Adj]`. -/
theorem grinbergStanleyPhi_eq_sum_filter [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (σ : Equiv.Perm V) :
    D.grinbergStanleyPhi σ = ∑ c ∈ σ.cycleFactorsFinset with
      (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)), (c.support.card - 1) := by
  rw [grinbergStanleyPhi_def]; congr 1; ext c; simp

/-- The identity permutation has `grinbergStanleyPhi` equal to `0`. -/
@[simp] theorem grinbergStanleyPhi_one [Fintype V] [DecidableEq V] (D : Digraph V) :
    D.grinbergStanleyPhi 1 = 0 := by
  classical simp [grinbergStanleyPhi_def, Equiv.Perm.cycleFactorsFinset_one]

/-- Every directed 1-factor of `D` has `grinbergStanleyPhi` equal to `0`. -/
theorem grinbergStanleyPhi_eq_zero_of_isOneFactor [Fintype V] [DecidableEq V] {D : Digraph V}
    {σ : Equiv.Perm V} (hσ : D.IsOneFactor σ) : D.grinbergStanleyPhi σ = 0 := by
  classical
  rw [grinbergStanleyPhi_def]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨hc_mem, hcomp⟩ := Finset.mem_filter.mp hc
  obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1.nonempty_support
  have hbad := (PaperLib.Digraph.looplessCompl_adj D x (c x)).mp (hcomp x hx)
  rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 x hx] at hbad; exact (hbad.2 (hσ x)).elim

/-- For any directed 1-factor `σ` of `PaperLib.Digraph.looplessCompl D`,
`D.grinbergStanleyPhi σ = Fintype.card V - TauCeti.orbitCount σ`, and
`(-1 : ℤ) ^ D.grinbergStanleyPhi σ = sign σ`. -/
theorem grinbergStanleyPhi_eq_card_sub_orbitCount_of_isOneFactor_looplessCompl
    [Fintype V] [DecidableEq V] {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : (PaperLib.Digraph.looplessCompl D).IsOneFactor σ) :
    D.grinbergStanleyPhi σ = Fintype.card V - TauCeti.orbitCount σ ∧
      (-1 : ℤ) ^ D.grinbergStanleyPhi σ = (Equiv.Perm.sign σ : ℤ) := by
  classical
  let emb : σ.cycleFactorsFinset ↪ PaperLib.Equiv.Perm.ConcreteCycle V :=
    ⟨fun c ↦ .ofIsCycle c.1 (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1,
      fun _ _ h ↦ Subtype.ext (PaperLib.Equiv.Perm.ConcreteCycle.ofIsCycle.inj h)⟩
  have hconc : PaperLib.Equiv.Perm.concreteCycles σ = σ.cycleFactorsFinset.attach.map emb := by
    ext b; cases b with
    | singleton x => simp [PaperLib.Equiv.Perm.singleton_mem_concreteCycles_iff,
        hσ.ne_self_of_isLoopless (PaperLib.Digraph.isLoopless_looplessCompl D) x, emb]
    | ofIsCycle c hc =>
      simp only [PaperLib.Equiv.Perm.ofIsCycle_mem_concreteCycles_iff, Finset.mem_map,
        Finset.mem_attach, true_and, Subtype.exists, emb]
      exact ⟨fun h ↦ ⟨c, h, rfl⟩, fun ⟨_, hc', hcc'⟩ ↦
        (PaperLib.Equiv.Perm.ConcreteCycle.ofIsCycle.inj hcc') ▸ hc'⟩
  have hsum_card : ∑ c ∈ σ.cycleFactorsFinset, #c.support = Fintype.card V := by
    have h0 := PaperLib.Equiv.Perm.sum_card_support_concreteCycles σ
    rw [hconc, Finset.sum_map] at h0
    rwa [show ∑ x ∈ σ.cycleFactorsFinset.attach, #(emb x).support = ∑ x ∈
        σ.cycleFactorsFinset.attach, #x.1.support from Finset.sum_congr rfl fun _ _ ↦
      congrArg Finset.card (PaperLib.Equiv.Perm.ConcreteCycle.support_ofIsCycle _ _),
      Finset.sum_attach (f := fun c : Equiv.Perm V ↦ #c.support)] at h0
  have hadd : ∑ c ∈ σ.cycleFactorsFinset, (#c.support - 1) + #σ.cycleFactorsFinset =
      ∑ c ∈ σ.cycleFactorsFinset, #c.support := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc ↦ Nat.sub_add_cancel
      (((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support).trans' (by decide))
  have hphi : D.grinbergStanleyPhi σ = Fintype.card V - TauCeti.orbitCount σ := by
    rw [grinbergStanleyPhi_def, Finset.filter_true_of_mem fun c hc x hx ↦ by
        rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]; exact hσ x,
      ← PaperLib.Equiv.Perm.card_concreteCycles, hconc, Finset.card_map, Finset.card_attach,
      ← hsum_card]
    omega
  exact ⟨hphi, by rw [hphi, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount]; norm_cast⟩

/-! #### Inclusion-Exclusion and Path-Forest Contraction Helpers -/

private def consecArcs [DecidableEq V] {n : ℕ} (f : Fin n ≃ V) : Finset (V × V) :=
  (Finset.univ : Finset (Fin (n - 1))).image fun i ↦ (f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩)
private lemma mem_consecArcs_iff [DecidableEq V] {n : ℕ} (f : Fin n ≃ V) {u v : V} :
    (u, v) ∈ consecArcs f ↔
      ∃ (i : ℕ) (hi : i + 1 < n), f ⟨i, Nat.lt_of_succ_lt hi⟩ = u ∧ f ⟨i + 1, hi⟩ = v := by
  simp only [consecArcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i.1, by omega, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ ↦ ⟨⟨i, by omega⟩, h1, h2⟩⟩
private lemma isHamiltonianOrdering_iff_disjoint_consecArcs [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (f : Fin (Fintype.card V) ≃ V) :
    D.IsHamiltonianOrdering f ↔
      Disjoint (consecArcs f)
        (Finset.univ.filter fun p : V × V ↦ (PaperLib.Digraph.looplessCompl D).Adj p.1 p.2) := by
  rw [Finset.disjoint_left]; refine ⟨fun hf ⟨u, v⟩ hp ↦ ?_, fun hdisj i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := (mem_consecArcs_iff f).mp hp; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, PaperLib.Digraph.looplessCompl_adj, not_and, not_not]
    exact fun _ ↦ hf i hi
  · have hnot := hdisj ((mem_consecArcs_iff f).mpr ⟨i, hi, rfl, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PaperLib.Digraph.looplessCompl_adj,
      not_and, not_not] at hnot
    exact hnot fun heq ↦ by have hfin := Fin.mk.inj (f.injective heq); omega
private def IsPathForest {α : Type*} (S : Finset (α × α)) : Prop :=
  (∀ u v₁ v₂ : α, (u, v₁) ∈ S → (u, v₂) ∈ S → v₁ = v₂) ∧
  (∀ u₁ u₂ v : α, (u₁, v) ∈ S → (u₂, v) ∈ S → u₁ = u₂) ∧
  (∀ u : α, ¬ Relation.TransGen (fun x y ↦ (x, y) ∈ S) u u)
private lemma subset_consecArcs_iff_symm [DecidableEq V] {n : ℕ}
    (S : Finset (V × V)) (f : Fin n ≃ V) :
    S ⊆ consecArcs f ↔ ∀ p ∈ S, (f.symm p.2).1 = (f.symm p.1).1 + 1 := by
  refine ⟨fun hS p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨i, hi, hu, hv⟩ := (mem_consecArcs_iff f).mp (hS hp); rw [← hu, ← hv]; simp
  · exact (mem_consecArcs_iff f).mpr ⟨(f.symm p.1).1, by have := h p hp; omega, by simp, by
      have hlt : (f.symm p.1).1 + 1 < n := by have := h p hp; omega
      rw [show (⟨(f.symm p.1).1 + 1, hlt⟩ : Fin n) = f.symm p.2 from Fin.ext (h p hp).symm,
        Equiv.apply_symm_apply]⟩
private lemma card_filter_subset_consecArcs_eq_zero_of_not_isPathForest
    {α : Type*} [Fintype α] [DecidableEq α] {S : Finset (α × α)} (hnot : ¬ IsPathForest S) :
    #{f : Fin (Fintype.card α) ≃ α | S ⊆ consecArcs f} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro f _ hf
  rw [subset_consecArcs_iff_symm] at hf; apply hnot
  refine ⟨fun u v₁ v₂ h₁ h₂ ↦ f.symm.injective (Fin.ext ((hf _ h₁).trans (hf _ h₂).symm)),
    fun u₁ u₂ v h₁ h₂ ↦ f.symm.injective (Fin.ext ?_), fun u hu ↦ ?_⟩
  · have e1 := hf (u₁, v) h₁; have e2 := hf (u₂, v) h₂; dsimp only at e1 e2; omega
  · have hlt : ∀ {x y : α}, Relation.TransGen (fun a b ↦ (a, b) ∈ S) x y →
        (f.symm x).1 < (f.symm y).1 := fun hxy ↦ by induction hxy with
      | single hs => have e := hf (_, _) hs; dsimp only at e; omega
      | tail _ hs ih => have e := hf (_, _) hs; dsimp only at e; omega
    exact Nat.lt_irrefl _ (hlt hu)
private def pfContract {α : Type*} [DecidableEq α] (u v : α) (huv : u ≠ v) (x : α) :
    {z : α // z ≠ v} := if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
private def pfContractSet {α : Type*} [DecidableEq α] (S : Finset (α × α)) (u v : α)
    (huv : u ≠ v) : Finset ({z : α // z ≠ v} × {z : α // z ≠ v}) :=
  (S.erase (u, v)).image fun p ↦ (pfContract u v huv p.1, pfContract u v huv p.2)
private lemma isPathForest_erase_contract {α : Type*} [DecidableEq α] {S : Finset (α × α)}
    (hS : IsPathForest S) {u v : α} (huv_mem : (u, v) ∈ S) (huv : u ≠ v) :
    #(pfContractSet S u v huv) = #S - 1 ∧ IsPathForest (pfContractSet S u v huv) ∧
      ∀ a' b' : {z : α // z ≠ v}, (a', b') ∈ pfContractSet S u v huv ↔
        (a'.1, b'.1) ∈ S.erase (u, v) ∨ (a'.1 = u ∧ (v, b'.1) ∈ S) := by
  have hmem_S' : ∀ a' b' : {z : α // z ≠ v}, (a', b') ∈ pfContractSet S u v huv ↔
      (a'.1, b'.1) ∈ S.erase (u, v) ∨ (a'.1 = u ∧ (v, b'.1) ∈ S) := fun a' b' ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim
      (fun h' ↦ Finset.mem_image.mpr ⟨(a'.1, b'.1), h', by ext <;> simp [pfContract, a'.2, b'.2]⟩)
      (fun ⟨hau, hvb⟩ ↦ Finset.mem_image.mpr ⟨(v, b'.1), Finset.mem_erase.mpr
        ⟨fun heq ↦ huv (Prod.mk.inj heq).1.symm, hvb⟩, by ext <;> simp [pfContract, hau, b'.2]⟩)⟩
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; simp only [Prod.mk.injEq] at heq
    have hy_ne : y ≠ v := fun hy ↦ (Finset.mem_erase.mp hxy).1 <|
      Prod.ext (hS.2.1 x u v (hy ▸ Finset.mem_of_mem_erase hxy) huv_mem) hy
    have hby : b'.1 = y := by simpa [pfContract, hy_ne] using (congrArg Subtype.val heq.2).symm
    subst hby; by_cases hxv : x = v
    · subst hxv; exact .inr ⟨by simpa [pfContract] using (congrArg Subtype.val heq.1).symm,
        Finset.mem_of_mem_erase hxy⟩
    · exact .inl ((by simpa [pfContract, hxv] using (congrArg Subtype.val heq.1).symm :
        a'.1 = x) ▸ hxy)
  have hinj : Set.InjOn (fun p : α × α ↦ (pfContract u v huv p.1, pfContract u v huv p.2))
      (S.erase (u, v)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hy_ne : ∀ p ∈ S.erase (u, v), p.2 ≠ v := fun p hp hy ↦ (Finset.mem_erase.mp hp).1
      (Prod.ext (hS.2.1 p.1 u v (hy ▸ Finset.mem_of_mem_erase hp) huv_mem) hy)
    have h2 : p₁.2 = p₂.2 := by
      simpa [pfContract, hy_ne p₁ hp₁, hy_ne p₂ hp₂] using congrArg (Subtype.val ∘ Prod.snd) heq
    exact Prod.ext (hS.2.1 p₁.1 p₂.1 p₂.2 (h2 ▸ Finset.mem_of_mem_erase hp₁)
      (Finset.mem_of_mem_erase hp₂)) h2
  refine ⟨by rw [pfContractSet, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem huv_mem],
    ⟨fun a' b₁' b₂' h₁ h₂ ↦ ?_, fun a₁' a₂' b' h₁ h₂ ↦ ?_, fun a' ha' ↦ ?_⟩, hmem_S'⟩
  · rcases (hmem_S' _ _).mp h₁ with h₁ | ⟨ha₁, hv₁⟩ <;>
      rcases (hmem_S' _ _).mp h₂ with h₂ | ⟨ha₂, hv₂⟩
    exacts [Subtype.ext (hS.1 _ _ _ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)),
      (b₁'.2 (hS.1 u b₁'.1 v (ha₂ ▸ Finset.mem_of_mem_erase h₁) huv_mem)).elim,
      (b₂'.2 (hS.1 u b₂'.1 v (ha₁ ▸ Finset.mem_of_mem_erase h₂) huv_mem)).elim,
      Subtype.ext (hS.1 v b₁'.1 b₂'.1 hv₁ hv₂)]
  · rcases (hmem_S' _ _).mp h₁ with h₁ | ⟨ha₁, hv₁⟩ <;>
      rcases (hmem_S' _ _).mp h₂ with h₂ | ⟨ha₂, hv₂⟩
    exacts [Subtype.ext (hS.2.1 _ _ _ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)),
      (a₁'.2 (hS.2.1 a₁'.1 v b'.1 (Finset.mem_of_mem_erase h₁) hv₂)).elim,
      (a₂'.2 (hS.2.1 v a₂'.1 b'.1 hv₁ (Finset.mem_of_mem_erase h₂)).symm).elim,
      Subtype.ext (ha₁.trans ha₂.symm)]
  · have hlift : ∀ {x' y' : {z : α // z ≠ v}},
        Relation.TransGen (fun p q ↦ (p, q) ∈ pfContractSet S u v huv) x' y' →
        Relation.TransGen (fun x y ↦ (x, y) ∈ S) x'.1 y'.1 := by
      intro x' y' hxy; induction hxy with
      | single hs => exact ((hmem_S' _ _).mp hs).elim (fun h ↦ .single
          (Finset.mem_of_mem_erase h)) (fun ⟨hx, hvb⟩ ↦ .head (hx ▸ huv_mem) (.single hvb))
      | tail _ hs ih => exact ((hmem_S' _ _).mp hs).elim (fun h ↦ ih.tail
          (Finset.mem_of_mem_erase h)) (fun ⟨hx, hvb⟩ ↦ (ih.tail (hx ▸ huv_mem)).tail hvb)
    exact hS.2.2 a'.1 (hlift ha')
private lemma card_filter_consecArcs_eq_card_symm {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (α × α)) : #{f : Fin (Fintype.card α) ≃ α | S ⊆ consecArcs f} =
      Nat.card {g : α ≃ Fin (Fintype.card α) // ∀ p ∈ S, (g p.2).1 = (g p.1).1 + 1} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr <| Equiv.subtypeEquiv ⟨Equiv.symm, Equiv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    fun f ↦ subset_consecArcs_iff_symm S f
private lemma card_filter_subset_consecArcs_of_isPathForest :
    ∀ (k : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (α × α)),
      #S = k → IsPathForest S →
      #{f : Fin (Fintype.card α) ≃ α | S ⊆ consecArcs f} = Nat.factorial (Fintype.card α - #S) := by
  intro k; induction k with
  | zero => intro α _ _ S hk _; rw [Finset.card_eq_zero.mp hk]; simp [Fintype.card_equiv
      (Fintype.equivFin α).symm]
  | succ k ih =>
    intro α _ _ S hk hS
    obtain ⟨⟨u, v⟩, huv_mem⟩ := Finset.card_pos.mp (by rw [hk]; exact Nat.succ_pos k)
    have huv : u ≠ v := fun heq ↦ hS.2.2 u (.single (heq ▸ huv_mem))
    obtain ⟨hcardS', hS', hmemS'⟩ := isPathForest_erase_contract hS huv_mem huv
    let α' := {z : α // z ≠ v}; let S' := pfContractSet S u v huv
    have hcard_α' : Fintype.card α' = Fintype.card α - 1 := by
      rw [@Fintype.card_subtype_compl α _ (fun z ↦ z = v) _, Fintype.card_subtype_eq]
    have h2le : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    rw [← (show Fintype.card α' - #S' = Fintype.card α - #S by rw [hcard_α', hcardS']; omega),
      ← ih S' (by rw [hcardS', hk]; simp) hS', card_filter_consecArcs_eq_card_symm,
      card_filter_consecArcs_eq_card_symm]
    refine Nat.card_congr
      { toFun := fun g ↦ ?_, invFun := fun g' ↦ ?_, left_inv := ?_, right_inv := ?_ }
    · have hne (x : α') : (g.1 x.1).1 ≠ (g.1 v).1 := fun h ↦ x.2 (g.1.injective (Fin.ext h))
      let fn : α' → Fin (Fintype.card α') := fun x ↦
        ⟨if (g.1 x.1).1 < (g.1 v).1 then (g.1 x.1).1 else (g.1 x.1).1 - 1, by
          have := hne x; have := (g.1 x.1).isLt; have := (g.1 v).isLt; split_ifs <;> omega⟩
      refine ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨fun x₁ x₂ e ↦
        by have := hne x₁; have := hne x₂; have hv := congrArg Fin.val e; dsimp [fn] at hv
           split_ifs at hv <;> exact Subtype.ext (g.1.injective (Fin.ext (by omega))),
        hcard_α' ▸ (Fintype.card_fin _).symm⟩), fun p' hp' ↦ ?_⟩
      have h1 : (g.1 v).1 = (g.1 u).1 + 1 := g.2 (u, v) huv_mem
      change (fn p'.2).1 = (fn p'.1).1 + 1; dsimp [fn]
      rcases (hmemS' p'.1 p'.2).mp hp' with h_er | ⟨hau, hvb⟩
      · have hab := g.2 (p'.1.1, p'.2.1) (Finset.mem_of_mem_erase h_er)
        have := hne p'.1; have := hne p'.2; dsimp at hab; split_ifs <;> omega
      · have hvb' := g.2 (v, p'.2.1) hvb; dsimp at hvb'; rw [hau]; split_ifs <;> omega
    · let k0 : ℕ := (g'.1 ⟨u, huv⟩).1
      have hk0 : k0 < Fintype.card α - 1 := hcard_α' ▸ (g'.1 ⟨u, huv⟩).isLt
      let fn : α → Fin (Fintype.card α) := fun x ↦ if hx : x = v then ⟨k0 + 1, by omega⟩
        else ⟨if (g'.1 ⟨x, hx⟩).1 ≤ k0 then (g'.1 ⟨x, hx⟩).1 else (g'.1 ⟨x, hx⟩).1 + 1, by
          have hgx : (g'.1 ⟨x, hx⟩).1 < Fintype.card α - 1 := hcard_α' ▸ (g'.1 ⟨x, hx⟩).isLt
          split_ifs <;> omega⟩
      refine ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr
        ⟨fun x₁ x₂ heq ↦ by
          have hval := congrArg Fin.val heq; dsimp [fn] at hval
          by_cases hx₁ : x₁ = v <;> by_cases hx₂ : x₂ = v
          · exact hx₁.trans hx₂.symm
          · simp only [hx₁, ↓reduceDIte, hx₂] at hval; split_ifs at hval <;> omega
          · simp only [hx₁, ↓reduceDIte, hx₂] at hval; split_ifs at hval <;> omega
          · simp only [hx₁, ↓reduceDIte, hx₂] at hval; split_ifs at hval
            exacts [Subtype.mk.inj (g'.1.injective (Fin.ext hval)), by omega, by omega,
              Subtype.mk.inj (g'.1.injective (Fin.ext (by omega)))],
        (Fintype.card_fin _).symm⟩), fun ⟨x, y⟩ hxy ↦ ?_⟩
      change (fn y).1 = (fn x).1 + 1; dsimp [fn]
      by_cases heq : (x, y) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [huv, k0]
      · by_cases hxv : x = v
        · have hvy : (v, y) ∈ S := hxv ▸ hxy
          have hy_ne : y ≠ v := fun hy ↦ hS.2.2 v (.single (hy ▸ hvy))
          have hstep := g'.2 (⟨u, huv⟩, ⟨y, hy_ne⟩) ((hmemS' _ _).mpr (.inr ⟨rfl, hvy⟩))
          dsimp at hstep; simp only [hy_ne, hxv, ↓reduceDIte]; split_ifs <;> omega
        · have hy_ne : y ≠ v := fun hy ↦ heq (Prod.ext (hS.2.1 x u v (hy ▸ hxy) huv_mem) hy)
          have hstep := g'.2 (⟨x, hxv⟩, ⟨y, hy_ne⟩)
            ((hmemS' _ _).mpr (.inl (Finset.mem_erase.mpr ⟨heq, hxy⟩)))
          have hxk : (g'.1 ⟨x, hxv⟩).1 ≠ k0 := fun h ↦
            let hxu : x = u := Subtype.mk.inj (g'.1.injective (Fin.ext h))
            heq (Prod.ext hxu (hS.1 u y v (hxu ▸ hxy) huv_mem))
          dsimp at hstep; simp only [hy_ne, hxv, ↓reduceDIte]; split_ifs <;> omega
    · intro g; refine Subtype.ext (Equiv.ext fun x ↦ Fin.ext ?_)
      have huv_g : (g.1 v).1 = (g.1 u).1 + 1 := g.2 (u, v) huv_mem
      by_cases hxv : x = v
      · simp only [Equiv.ofBijective_apply, hxv, ↓reduceDIte]; rw [ite_eq_left (by omega)]; omega
      · have hne : (g.1 x).1 ≠ (g.1 v).1 := fun h ↦ hxv (g.1.injective (Fin.ext h))
        simp only [Equiv.ofBijective_apply, hxv, ↓reduceDIte]; split_ifs <;> omega
    · intro g'; refine Subtype.ext (Equiv.ext fun x' ↦ Fin.ext ?_)
      have hk0 := (g'.1 ⟨u, huv⟩).isLt; have hxlt := (g'.1 x').isLt
      change (ite _ _ _) = (g'.1 x').1
      simp only [Equiv.ofBijective_apply, x'.2, ↓reduceDIte, Subtype.eta]; split_ifs <;> omega

private lemma transGen_image_apply [DecidableEq V] {T : Finset V} {σ : Equiv.Perm V} :
    ∀ {a b : V}, Relation.TransGen (fun x y ↦ (x, y) ∈ T.image (fun v ↦ (v, σ v))) a b →
      ∃ k ≥ 1, (σ ^ k) a = b ∧ ∀ j < k, (σ ^ j) a ∈ T := by
  intro a b hab; induction hab with
  | single hstep =>
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hstep; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨1, le_rfl, by simp, fun j hj ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simpa⟩
  | @tail _ _ _ hstep ih =>
    obtain ⟨k, hk, hka, hT⟩ := ih; obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨k + 1, by omega, by rw [pow_succ', Equiv.Perm.mul_apply, hka], fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [hT j hlt, hka ▸ hv]

private lemma isPathForest_image_perm_iff [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (T : Finset V) (hfix : ∀ v ∈ T, σ v ≠ v) :
    IsPathForest (T.image fun v ↦ (v, σ v)) ↔ ∀ c ∈ σ.cycleFactorsFinset, ¬ c.support ⊆ T := by
  let S := T.image fun v ↦ (v, σ v); refine ⟨fun hS c hc hsub ↦ ?_, fun hnc ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hstep (k : ℕ) : ((c ^ k) x, (c ^ (k + 1)) x) ∈ S := by
      have hmem : (c ^ k) x ∈ c.support := Equiv.Perm.pow_apply_mem_support.mpr hx
      have hσ_eq : σ ((c ^ k) x) = (c ^ (k + 1)) x := by
        rw [pow_succ', Equiv.Perm.mul_apply, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 _ hmem]
      exact hσ_eq ▸ Finset.mem_image.mpr ⟨(c ^ k) x, hsub hmem, rfl⟩
    have htg : ∀ m : ℕ, 1 ≤ m → Relation.TransGen (fun a b ↦ (a, b) ∈ S) x ((c ^ m) x) := by
      intro m hm; induction m with | zero => omega | succ m ih =>
        exact (Nat.eq_zero_or_pos m).elim
          (fun hm0 ↦ by subst hm0; simpa using Relation.TransGen.single (hstep 0))
          (fun hpos ↦ (ih hpos).tail (hstep m))
    have hloop := htg (orderOf c) (orderOf_pos c)
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hloop; exact hS.2.2 x hloop
  · refine ⟨fun u v₁ v₂ h₁ h₂ ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨_, _, e₁⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, e₂⟩ := Finset.mem_image.mp h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁; obtain ⟨ha, rfl⟩ := Prod.mk.inj e₂; rw [ha]
    · obtain ⟨_, _, e₁⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, e₂⟩ := Finset.mem_image.mp h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁; obtain ⟨rfl, hv⟩ := Prod.mk.inj e₂
      exact σ.injective hv.symm
    · obtain ⟨k, hk, hkx, hT_lt⟩ := transGen_image_apply hx
      have hxs : x ∈ σ.support := Equiv.Perm.mem_support.mpr (hfix x (hT_lt 0 hk))
      let c := σ.cycleOf x; have hc_mem := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxs
      apply hnc c hc_mem; intro y hy
      have hx_c : c x ≠ x := by
        change (σ.cycleOf x) x ≠ x; rw [Equiv.Perm.cycleOf_apply_self]
        exact Equiv.Perm.mem_support.mp hxs
      obtain ⟨m, hm⟩ := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1.sameCycle hx_c
        (Equiv.Perm.mem_support.mp hy)).exists_nat_pow_eq
      have hcpow (j : ℕ) : (c ^ j) x = (σ ^ j) x := by
        induction j with | zero => rfl | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          exact Equiv.Perm.SameCycle.cycleOf_apply ⟨j, rfl⟩
      have hq (q : ℕ) : ((σ ^ k) ^ q) x = x := by
        induction q with | zero => rfl | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hkx]
      have hmod : (σ ^ m) x = (σ ^ (m % k)) x := by
        nth_rw 1 [show m = m % k + k * (m / k) by rw [add_comm, Nat.div_add_mod]]
        rw [pow_add, pow_mul, Equiv.Perm.mul_apply, hq]
      exact (show y = (σ ^ (m % k)) x by rw [← hmod, ← hcpow m, hm]) ▸
        hT_lt (m % k) (Nat.mod_lt m hk)
private lemma card_compatPerms_of_isPathForest [Fintype V] [DecidableEq V] {S : Finset (V × V)}
    (hS : IsPathForest S) :
    #{σ : Equiv.Perm V | ∀ p ∈ S, σ p.1 = p.2} = Nat.factorial (Fintype.card V - #S) := by
  classical
  have hcard_t : Fintype.card {v : V // v ∉ S.image Prod.fst} = Fintype.card V - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_iff.mpr fun p₁ hp₁ p₂ hp₂
      (heq : p₁.1 = p₂.1) ↦ Prod.ext heq (hS.1 p₁.1 p₁.2 p₂.2 hp₁ (heq ▸ hp₂))]
  have hcard_h : Fintype.card {v : V // v ∉ S.image Prod.snd} = Fintype.card V - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_iff.mpr fun p₁ hp₁ p₂ hp₂
      (heq : p₁.2 = p₂.2) ↦ Prod.ext (hS.2.1 p₁.1 p₂.1 p₁.2 hp₁ (heq ▸ hp₂)) heq]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hbij : {σ : Equiv.Perm V // ∀ p ∈ S, σ p.1 = p.2} ≃
      ({v : V // v ∉ S.image Prod.fst} ≃ {v : V // v ∉ S.image Prod.snd}) :=
    { toFun := fun σ ↦ Equiv.ofBijective (fun x ↦ ⟨σ.1 x.1, fun hm ↦ by
          obtain ⟨⟨u, v⟩, huv, hv⟩ := Finset.mem_image.mp hm; exact x.2 (Finset.mem_image.mpr
            ⟨(u, v), huv, σ.1.injective ((σ.2 (u, v) huv).trans hv)⟩)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ Subtype.ext (σ.1.injective (Subtype.mk.inj h)), hcard_t.trans hcard_h.symm⟩)
      invFun := fun g ↦ by
        let succMap (v : V) : V :=
          if hv : v ∈ S.image Prod.fst then (Finset.mem_image.mp hv).choose.2 else (g ⟨v, hv⟩).1
        have hmem {v : V} (hv : v ∈ S.image Prod.fst) : (v, succMap v) ∈ S := by
          simp only [succMap, hv, ↓reduceDIte]
          have hp := (Finset.mem_image.mp hv).choose_spec
          exact (show (v, (Finset.mem_image.mp hv).choose.2) = _ from Prod.ext hp.2.symm rfl) ▸ hp.1
        have hinj : Function.Injective succMap := fun v₁ v₂ heq ↦ by
          by_cases hv₁ : v₁ ∈ S.image Prod.fst <;> by_cases hv₂ : v₂ ∈ S.image Prod.fst
          · exact hS.2.1 v₁ v₂ (succMap v₂) (heq ▸ hmem hv₁) (hmem hv₂)
          · exact ((g ⟨v₂, hv₂⟩).2 (by
              have hs2 : succMap v₂ = (g ⟨v₂, hv₂⟩).1 := dite_eq_right fun h ↦ (hv₂ h).elim
              rw [← hs2, ← heq]; exact Finset.mem_image.mpr ⟨_, hmem hv₁, rfl⟩)).elim
          · exact ((g ⟨v₁, hv₁⟩).2 (by
              have hs1 : succMap v₁ = (g ⟨v₁, hv₁⟩).1 := dite_eq_right fun h ↦ (hv₁ h).elim
              rw [← hs1, heq]; exact Finset.mem_image.mpr ⟨_, hmem hv₂, rfl⟩)).elim
          · dsimp [succMap] at heq; split_ifs at heq
            exact congrArg Subtype.val (g.injective (Subtype.ext heq))
        refine ⟨Equiv.ofBijective succMap ((Fintype.bijective_iff_injective_and_card succMap).mpr
          ⟨hinj, rfl⟩), fun ⟨u, v⟩ huv ↦
          hS.1 u _ v (hmem (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩)) huv⟩
      left_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun v ↦ by
        change (if hv : v ∈ S.image Prod.fst then (Finset.mem_image.mp hv).choose.2 else _) = σ.1 v
        split_ifs with hv; exacts [by have hp := (Finset.mem_image.mp hv).choose_spec
                                      rw [← σ.2 _ hp.1, hp.2], rfl]
      right_inv := fun g ↦ Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        change (if hv' : v ∈ S.image Prod.fst then (Finset.mem_image.mp hv').choose.2
          else (g ⟨v, hv'⟩).1) = (g ⟨v, hv⟩).1; split_ifs; rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq (hcard_t.trans hcard_h.symm)), hcard_t]
private lemma sum_powerset_neg_one [DecidableEq V] (B : Finset V) :
    ∑ X ∈ B.powerset, (-1 : ℤ) ^ #X = if B = ∅ then 1 else 0 := by
  rw [show ∑ X ∈ B.powerset, (-1 : ℤ) ^ #X = ∑ X ∈ B.powerset, ∏ _ ∈ X, (-1 : ℤ) from
    Finset.sum_congr rfl fun _ _ ↦ by simp, ← Finset.prod_one_add]
  simp only [add_neg_cancel, Finset.prod_const]; by_cases hB : B = ∅ <;> simp [hB]
private lemma sum_cycleFactors_filter_eq_prod [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (σ : Equiv.Perm V) :
    let Ac : Equiv.Perm V → Finset V :=
      fun c ↦ c.support.filter fun x ↦ (PaperLib.Digraph.looplessCompl D).Adj x (c x)
    ∀ C : Finset (Equiv.Perm V), C ⊆ σ.cycleFactorsFinset →
      ∑ T ∈ (C.biUnion Ac).powerset.filter (fun T ↦ ∀ c ∈ C, ¬ c.support ⊆ T), (-1 : ℤ) ^ #T =
        ∏ c ∈ C, ∑ T ∈ (Ac c).powerset.filter (fun T ↦ ¬ c.support ⊆ T), (-1 : ℤ) ^ #T := by
  intro Ac C hC; induction C using Finset.induction with
  | empty => simp
  | @insert c C hc ih =>
    have hc_mem := hC (Finset.mem_insert_self c C)
    have hC_sub : C ⊆ σ.cycleFactorsFinset := fun d hd ↦ hC (Finset.mem_insert_of_mem hd)
    have hdisj_c (d : Equiv.Perm V) (hd : d ∈ C) : Disjoint c.support d.support :=
      Equiv.Perm.disjoint_iff_disjoint_support.mp <|
        σ.cycleFactorsFinset_pairwise_disjoint hc_mem (hC_sub hd) (fun h ↦ hc (h ▸ hd))
    have hdisj_bi : Disjoint c.support (C.biUnion Equiv.Perm.support) := by
      rw [Finset.disjoint_biUnion_right]; exact hdisj_c
    have hAc_sub (d : Equiv.Perm V) : Ac d ⊆ d.support := Finset.filter_subset _ _
    have hdisj_Ac : Disjoint (Ac c) (C.biUnion Ac) :=
      hdisj_bi.mono (hAc_sub c) (Finset.biUnion_mono fun _ _ ↦ hAc_sub _)
    let S₁ := (Ac c).powerset.filter fun T₁ ↦ ¬ c.support ⊆ T₁
    let S₂ := (C.biUnion Ac).powerset.filter fun T₂ ↦ ∀ d ∈ C, ¬ d.support ⊆ T₂
    have hmul : (∑ T₁ ∈ S₁, (-1 : ℤ) ^ #T₁) * (∑ T₂ ∈ S₂, (-1 : ℤ) ^ #T₂) =
        ∑ p ∈ S₁ ×ˢ S₂, (-1 : ℤ) ^ #(p.1 ∪ p.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']; refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      rw [Finset.card_union_of_disjoint (hdisj_Ac.mono (Finset.mem_powerset.mp
        (Finset.mem_filter.mp hp1).1) (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1)),
        pow_add]
    have hbij : ∑ p ∈ S₁ ×ˢ S₂, (-1 : ℤ) ^ #(p.1 ∪ p.2) =
        ∑ T ∈ ((insert c C).biUnion Ac).powerset.filter
          (fun T ↦ ∀ d ∈ insert c C, ¬ d.support ⊆ T), (-1 : ℤ) ^ #T := by
      refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
        (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hp1_sub, hp1_nc⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_sub, hp2_nc⟩ := Finset.mem_filter.mp hp2
        rw [Finset.mem_powerset] at hp1_sub hp2_sub
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (by rw [Finset.biUnion_insert]; exact Finset.union_subset_union hp1_sub hp2_sub), ?_⟩
        intro d hd hsub; rcases Finset.mem_insert.mp hd with rfl | hdC
        · exact hp1_nc fun x hx ↦ (Finset.mem_union.mp (hsub hx)).elim id fun hx2 ↦
            (Finset.disjoint_left.mp hdisj_bi hx
              (Finset.biUnion_mono (fun _ _ ↦ hAc_sub _) (hp2_sub hx2))).elim
        · exact hp2_nc d hdC fun x hx ↦ (Finset.mem_union.mp (hsub hx)).elim (fun hx1 ↦
            (Finset.disjoint_left.mp (hdisj_c d hdC) (hAc_sub c (hp1_sub hx1)) hx).elim) id
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        have hLR {A B : Finset V} (hA : A ⊆ Ac c) (hB : B ⊆ C.biUnion Ac) :
            (A ∪ B) ∩ Ac c = A ∧ (A ∪ B) ∩ C.biUnion Ac = B := ⟨by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_Ac.symm.mono_left hB), Finset.union_empty],
          by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_Ac.mono_left hA), Finset.empty_union]⟩
        have hp1s := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
        have hp2s := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
        have hq1s := Finset.mem_powerset.mp (Finset.mem_filter.mp hq1).1
        have hq2s := Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1
        exact Prod.ext (by rw [← (hLR hp1s hp2s).1, heq, (hLR hq1s hq2s).1])
          (by rw [← (hLR hp1s hp2s).2, heq, (hLR hq1s hq2s).2])
      · obtain ⟨hT_sub, hT_nc⟩ := Finset.mem_filter.mp hT
        rw [Finset.mem_powerset, Finset.biUnion_insert] at hT_sub
        exact ⟨(T ∩ Ac c, T ∩ C.biUnion Ac), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun h ↦
            hT_nc c (Finset.mem_insert_self c C) (h.trans Finset.inter_subset_left)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun d hd h ↦
            hT_nc d (Finset.mem_insert_of_mem hd) (h.trans Finset.inter_subset_left)⟩⟩,
          by rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hT_sub⟩
    rw [Finset.prod_insert hc, ← ih hC_sub]; exact (hmul.trans hbij).symm
private lemma sum_cycle_factor_weight [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {σ c : Equiv.Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    let Ac := c.support.filter fun x ↦ (PaperLib.Digraph.looplessCompl D).Adj x (c x)
    ∑ T ∈ Ac.powerset.filter (fun T ↦ ¬ c.support ⊆ T), (-1 : ℤ) ^ #T =
      if ∀ x ∈ c.support, D.Adj x (c x) then 1
      else if ∀ x ∈ c.support,
        (PaperLib.Digraph.looplessCompl D).Adj x (c x) then (-1 : ℤ) ^ (#c.support - 1)
      else 0 := by
  intro Ac; have hc_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hne : c.support ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hc_is.nonempty_support
  by_cases hD : ∀ x ∈ c.support, D.Adj x (c x)
  · have hAc : Ac = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ hbad ↦
      ((PaperLib.Digraph.looplessCompl_adj D x (c x)).mp hbad).2 (hD x ‹_›)
    rw [show (Ac.powerset.filter fun T ↦ ¬ c.support ⊆ T) = {∅} by
      rw [hAc, Finset.powerset_empty]; ext T; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hs ↦ hne (Finset.subset_empty.mp (h ▸ hs))⟩⟩,
      Finset.sum_singleton, Finset.card_empty, pow_zero, ite_eq_left hD]
  · by_cases hDc : ∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)
    · rw [show Ac = c.support from Finset.filter_true_of_mem hDc]
      have hsum := Finset.add_sum_erase c.support.powerset (fun T ↦ (-1 : ℤ) ^ #T)
        (Finset.mem_powerset.mpr Finset.Subset.rfl)
      rw [sum_powerset_neg_one, ite_eq_right hne] at hsum
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.one_le_of_lt hc_is.two_le_card_support)
      rw [show (c.support.powerset.filter fun T ↦ ¬ c.support ⊆ T) =
          c.support.powerset.erase c.support by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase, ne_eq]
        exact ⟨fun ⟨hsub, hn⟩ ↦ ⟨fun heq ↦ hn (heq ▸ Finset.Subset.rfl), hsub⟩,
          fun ⟨hne', hsub⟩ ↦ ⟨hsub, fun hsup ↦ hne' (Finset.Subset.antisymm hsub hsup)⟩⟩,
        eq_neg_of_add_eq_zero_right hsum, ite_eq_right hD, ite_eq_left hDc, hm,
        Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, mul_neg_one, neg_neg]
    · have hAc_ne : Ac ≠ ∅ := fun hemp ↦ hD fun x hx ↦ by
        by_contra hn; exact (Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr
          ⟨hx, (PaperLib.Digraph.looplessCompl_adj D x (c x)).mpr
            ⟨(Equiv.Perm.mem_support.mp hx).symm, hn⟩⟩)).elim
      have hfilt : (Ac.powerset.filter fun T ↦ ¬ c.support ⊆ T) = Ac.powerset :=
        Finset.filter_true_of_mem fun T hT hsub ↦ hDc fun x hx ↦
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hT (hsub hx))).2
      rw [hfilt, sum_powerset_neg_one, ite_eq_right hAc_ne, ite_eq_right hD, ite_eq_right hDc]

/-- **Grinberg–Stanley reciprocity theorem** (Grinberg and Stanley, *The Rédei–Berge symmetric
function and Hamiltonian paths in directed graphs*): for every finite digraph `D`,
`(D.hamiltonianPathCount : ℤ)` equals the signed sum
`∑ σ with D.IsGrinbergStanleyPerm σ, (-1 : ℤ) ^ D.grinbergStanleyPhi σ`. -/
theorem hamiltonianPathCount_eq_sum_grinbergStanley [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    (D.hamiltonianPathCount : ℤ) =
      ∑ σ : Equiv.Perm V with D.IsGrinbergStanleyPerm σ, (-1 : ℤ) ^ D.grinbergStanleyPhi σ := by
  classical
  let E' : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ (PaperLib.Digraph.looplessCompl D).Adj p.1 p.2
  have h1 : (D.hamiltonianPathCount : ℤ) = ∑ f : Fin (Fintype.card V) ≃ V,
      ∑ S ∈ E'.powerset, if S ⊆ consecArcs f then (-1 : ℤ) ^ #S else 0 := by
    rw [hamiltonianPathCount_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [show ∑ S ∈ E'.powerset, (if S ⊆ consecArcs f then (-1 : ℤ) ^ #S else 0) =
        ∑ S ∈ (E' ∩ consecArcs f).powerset, (-1 : ℤ) ^ #S by
      rw [← Finset.sum_filter]; congr 1; ext S; simp [Finset.subset_inter_iff],
      sum_powerset_neg_one]
    have hiff := isHamiltonianOrdering_iff_disjoint_consecArcs D f
    rw [Finset.disjoint_iff_inter_eq_empty, inter_comm] at hiff
    change (if D.IsHamiltonianOrdering f then (1 : ℤ) else 0) =
      if E' ∩ consecArcs f = ∅ then 1 else 0; dsimp [E'] at hiff ⊢; simp only [hiff]
  have h3 : (D.hamiltonianPathCount : ℤ) = ∑ S ∈ E'.powerset with IsPathForest S,
      (-1 : ℤ) ^ #S * (#{σ : Equiv.Perm V | ∀ p ∈ S, σ p.1 = p.2} : ℤ) := by
    rw [h1, Finset.sum_comm, show ∑ x ∈ E'.powerset, ∑ y : Fin (Fintype.card V) ≃ V,
        (if x ⊆ consecArcs y then (-1 : ℤ) ^ #x else 0) = ∑ S ∈ E'.powerset,
        (-1 : ℤ) ^ #S * (#{f : Fin (Fintype.card V) ≃ V | S ⊆ consecArcs f} : ℤ) from
      Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite, Finset.sum_const, mul_comm],
      ← Finset.sum_filter_add_sum_filter_not E'.powerset IsPathForest]
    have hzero : ∑ S ∈ E'.powerset with ¬ IsPathForest S, (-1 : ℤ) ^ #S *
        (#{f : Fin (Fintype.card V) ≃ V | S ⊆ consecArcs f} : ℤ) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        rw [card_filter_subset_consecArcs_eq_zero_of_not_isPathForest (Finset.mem_filter.mp hS).2]
        simp
    rw [hzero, add_zero]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hpf := (Finset.mem_filter.mp hS).2
    rw [card_filter_subset_consecArcs_of_isPathForest (#S) S rfl hpf,
      card_compatPerms_of_isPathForest hpf]
  rw [show (D.hamiltonianPathCount : ℤ) = ∑ σ : Equiv.Perm V,
      ∑ S ∈ E'.powerset with IsPathForest S ∧ ∀ p ∈ S, σ p.1 = p.2, (-1 : ℤ) ^ #S by
    rw [h3, show ∑ S ∈ E'.powerset with IsPathForest S, (-1 : ℤ) ^ #S * (#{σ : Equiv.Perm V |
          ∀ p ∈ S, σ p.1 = p.2} : ℤ) = ∑ S ∈ E'.powerset with IsPathForest S,
        ∑ σ : Equiv.Perm V, if ∀ p ∈ S, σ p.1 = p.2 then (-1 : ℤ) ^ #S else 0 from
      Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.sum_filter]; simp [Finset.sum_const, mul_comm],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [← Finset.sum_filter, Finset.filter_filter]]
  have hterm (σ : Equiv.Perm V) :
      (∑ S ∈ E'.powerset with IsPathForest S ∧ ∀ p ∈ S, σ p.1 = p.2, (-1 : ℤ) ^ #S) =
        if D.IsGrinbergStanleyPerm σ then (-1 : ℤ) ^ D.grinbergStanleyPhi σ else 0 := by
    let Pσ :=
      (Finset.univ.filter fun v ↦ (PaperLib.Digraph.looplessCompl D).Adj v (σ v)).powerset.filter
        (fun T ↦ ∀ c ∈ σ.cycleFactorsFinset, ¬ c.support ⊆ T)
    have hS_img {S : Finset (V × V)} (hσS : ∀ p ∈ S, σ p.1 = p.2) :
        (S.image Prod.fst).image (fun v ↦ (v, σ v)) = S := by
      ext ⟨a, b⟩; simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
      refine ⟨fun ⟨_, ⟨_, _, hyz, hy⟩, hx, hb⟩ ↦ ?_, fun hab ↦ ⟨a, ⟨a, b, hab, rfl⟩, rfl,
        hσS (a, b) hab⟩⟩
      subst hx; subst hy; subst hb; simpa [hσS _ hyz] using hyz
    have hbij : (∑ S ∈ E'.powerset with IsPathForest S ∧ ∀ p ∈ S, σ p.1 = p.2, (-1 : ℤ) ^ #S) =
        ∑ T ∈ Pσ, (-1 : ℤ) ^ #T :=
      Finset.sum_bij (fun S _ ↦ S.image Prod.fst) (fun S hS ↦ by
          obtain ⟨hSE, hpf, hσS⟩ := Finset.mem_filter.mp hS; rw [Finset.mem_powerset] at hSE
          have hT_sub : S.image Prod.fst ⊆ Finset.univ.filter
              (fun v ↦ (PaperLib.Digraph.looplessCompl D).Adj v (σ v)) := fun v hv ↦
            let ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hv
            he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσS (a, b) hab ▸
              (Finset.mem_filter.mp (hSE hab)).2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_sub,
            (isPathForest_image_perm_iff σ (S.image Prod.fst) fun v hv heq ↦
              PaperLib.Digraph.isLoopless_looplessCompl D v (by simpa [heq] using
                (Finset.mem_filter.mp (hT_sub hv)).2)).mp (by rw [hS_img hσS]; exact hpf)⟩)
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rw [← hS_img (Finset.mem_filter.mp hS₁).2.2, heq, hS_img (Finset.mem_filter.mp hS₂).2.2])
        (fun T hT ↦ by
          obtain ⟨hT_sub, hT_nc⟩ := Finset.mem_filter.mp hT; rw [Finset.mem_powerset] at hT_sub
          refine ⟨T.image fun v ↦ (v, σ v), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            fun p hp ↦ let ⟨v, hv, he⟩ := Finset.mem_image.mp hp
            he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hT_sub hv)).2⟩,
            (isPathForest_image_perm_iff σ T fun v hv heq ↦
              PaperLib.Digraph.isLoopless_looplessCompl D v
                (by simpa [heq] using (Finset.mem_filter.mp (hT_sub hv)).2)).mpr hT_nc,
            fun p hp ↦ by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp; rfl⟩, by ext v; simp⟩)
        fun S hS ↦ by rw [Finset.card_image_iff.mpr fun p₁ hp₁ p₂ hp₂ (heq : p₁.1 = p₂.1) ↦
          Prod.ext heq ((Finset.mem_filter.mp hS).2.1.1 _ _ _ hp₁ (heq ▸ hp₂))]
    rw [hbij]; let Ac (c : Equiv.Perm V) :=
      c.support.filter fun x ↦ (PaperLib.Digraph.looplessCompl D).Adj x (c x)
    have hbi : σ.cycleFactorsFinset.biUnion Ac =
        Finset.univ.filter (fun v ↦ (PaperLib.Digraph.looplessCompl D).Adj v (σ v)) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Ac]
      refine ⟨fun ⟨c, hc, hvc, hadj⟩ ↦ by
          rwa [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 v hvc], fun hadj ↦ ?_⟩
      obtain ⟨c, hc, hvc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
        (Equiv.Perm.mem_support.mpr
          ((PaperLib.Digraph.isLoopless_looplessCompl D).ne_of_adj hadj).symm)
      exact ⟨c, hc, hvc, by rwa [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 v hvc]⟩
    dsimp only [Pσ]; rw [← hbi, sum_cycleFactors_filter_eq_prod D σ σ.cycleFactorsFinset
      Finset.Subset.rfl, Finset.prod_congr rfl fun c hc ↦ sum_cycle_factor_weight D hc]
    by_cases hGS : D.IsGrinbergStanleyPerm σ
    · simp only [hGS, ↓reduceIte]
      have h1 : ∀ c ∈ σ.cycleFactorsFinset, (if ∀ x ∈ c.support, D.Adj x (c x) then (1 : ℤ)
            else if ∀ x ∈ c.support,
              (PaperLib.Digraph.looplessCompl D).Adj x (c x) then (-1 : ℤ) ^ (#c.support - 1)
            else 0) = if ∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x) then
              (-1 : ℤ) ^ (#c.support - 1) else 1 := fun c hc ↦ by
        obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        rcases hGS c hc with hD | hDc
        · rw [ite_eq_left hD, ite_eq_right fun h ↦
            ((PaperLib.Digraph.looplessCompl_adj D x (c x)).mp (h x hx)).2 (hD x hx)]
        · rw [ite_eq_right fun h ↦
              ((PaperLib.Digraph.looplessCompl_adj D x (c x)).mp (hDc x hx)).2 (h x hx),
            ite_eq_left hDc, ite_eq_left hDc]
      rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_pow_eq_pow_sum, grinbergStanleyPhi_eq_sum_filter]
    · simp only [hGS, ↓reduceIte]
      obtain ⟨c, hc, hD, hDc⟩ : ∃ c ∈ σ.cycleFactorsFinset, ¬ (∀ x ∈ c.support, D.Adj x (c x)) ∧
          ¬ (∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x)) := by
        by_contra hall; apply hGS; intro c hc; by_contra hnone
        exact hall ⟨c, hc, fun h ↦ hnone (.inl h), fun h ↦ hnone (.inr h)⟩
      refine Finset.prod_eq_zero hc ?_; rw [ite_eq_right hD, ite_eq_right hDc]
  simp_rw [hterm]; rw [Finset.sum_filter]

end GrinbergStanley

/-! ### 4. Tournament Specialization, Berge's Parity Theorem, and Transitive Tournaments -/

section TournamentAndCorollaries

variable {V : Type*}

private lemma cycleFactorsFinset_noncommProd_of_pairwiseDisjoint [Fintype V] [DecidableEq V]
    (C : Finset (Equiv.Perm V)) (hcyc : ∀ c ∈ C, c.IsCycle)
    (hdisj : (C : Set (Equiv.Perm V)).PairwiseDisjoint Equiv.Perm.support)
    (hcomm : (C : Set (Equiv.Perm V)).Pairwise Commute := fun _ hc₁ _ hc₂ hne ↦
      (Equiv.Perm.disjoint_iff_disjoint_support.mpr (hdisj hc₁ hc₂ hne)).commute) :
    (C.noncommProd id hcomm).cycleFactorsFinset = C := by
  induction C using Finset.induction with
  | empty => rw [Finset.noncommProd_empty, Equiv.Perm.cycleFactorsFinset_one]
  | @insert c s hc ih =>
    have hcomm_s := hcomm.mono (Finset.subset_insert c s)
    have hdisj_cs : Equiv.Perm.Disjoint c (s.noncommProd id hcomm_s) :=
      Equiv.Perm.disjoint_iff_disjoint_support.mpr <| Finset.disjoint_left.mpr fun x hxc hxs ↦ by
        obtain ⟨d, hds, hxd⟩ := Equiv.Perm.mem_support_of_mem_noncommProd_support hxs
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self c s)
          (Finset.mem_insert_of_mem hds) fun h ↦ hc (h ▸ hds)) hxc hxd
    rw [Finset.noncommProd_insert_of_notMem s c id hcomm hc, id_eq,
      hdisj_cs.cycleFactorsFinset_mul_eq_union, (hcyc c (Finset.mem_insert_self c
        s)).cycleFactorsFinset_eq_singleton, ih (fun d hd ↦ hcyc d (Finset.mem_insert_of_mem hd))
        (hdisj.subset (Finset.subset_insert c s)) hcomm_s, Finset.singleton_union]

private lemma image_pairwiseDisjoint [Fintype V] [DecidableEq V] (C : Finset (Equiv.Perm V))
    (f : Equiv.Perm V → Equiv.Perm V)
    (hdisj : (C : Set (Equiv.Perm V)).PairwiseDisjoint Equiv.Perm.support)
    (hf_supp : ∀ c ∈ C, (f c).support = c.support) : ((C.image f : Finset (Equiv.Perm V)) :
      Set (Equiv.Perm V)).PairwiseDisjoint Equiv.Perm.support := fun _ hd₁ _ hd₂ hne ↦ by
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁; obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
  change Disjoint (f c₁).support (f c₂).support; rw [hf_supp c₁ hc₁, hf_supp c₂ hc₂]
  exact hdisj hc₁ hc₂ fun heq ↦ hne (heq ▸ rfl)

private def mapCycles [Fintype V] [DecidableEq V] (C : Finset (Equiv.Perm V))
    (f : Equiv.Perm V → Equiv.Perm V)
    (hdisj : (C : Set (Equiv.Perm V)).PairwiseDisjoint Equiv.Perm.support)
    (hf_supp : ∀ c ∈ C, (f c).support = c.support) : Equiv.Perm V :=
  (C.image f).noncommProd id fun _ hd₁ _ hd₂ hne ↦ (Equiv.Perm.disjoint_iff_disjoint_support.mpr
    (image_pairwiseDisjoint C f hdisj hf_supp hd₁ hd₂ hne)).commute

private lemma cycleFactorsFinset_mapCycles [Fintype V] [DecidableEq V]
    (C : Finset (Equiv.Perm V)) (f : Equiv.Perm V → Equiv.Perm V)
    (hdisj : (C : Set (Equiv.Perm V)).PairwiseDisjoint Equiv.Perm.support)
    (hf_cyc : ∀ c ∈ C, (f c).IsCycle) (hf_supp : ∀ c ∈ C, (f c).support = c.support) :
    (mapCycles C f hdisj hf_supp).cycleFactorsFinset = C.image f :=
  cycleFactorsFinset_noncommProd_of_pairwiseDisjoint _ (fun _ hd ↦
    let ⟨c, hc, hfc⟩ := Finset.mem_image.mp hd; hfc ▸ hf_cyc c hc)
    (image_pairwiseDisjoint C f hdisj hf_supp)

private lemma odd_orderOf_iff_forall_odd_card_support [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : Odd (orderOf σ) ↔ ∀ c ∈ σ.cycleFactorsFinset, Odd #c.support := by
  refine ⟨fun hord c hc ↦ hord.of_dvd_nat (Equiv.Perm.dvd_of_mem_cycleType
    (Equiv.Perm.cycleType_def σ ▸ Multiset.mem_map.mpr ⟨c, hc, rfl⟩)), fun hall ↦ ?_⟩
  have hlcm : ∀ m : Multiset ℕ, (∀ n ∈ m, Odd n) → Odd m.lcm := fun m ↦ Multiset.induction_on m
    (fun _ ↦ by simp) fun a s ih hm ↦ by
      rw [Multiset.lcm_cons]; exact ((hm a (Multiset.mem_cons_self a s)).mul
        (ih fun n hn ↦ hm n (Multiset.mem_cons_of_mem hn))).of_dvd_nat
        (Nat.lcm_dvd (Nat.dvd_mul_right a s.lcm) (Nat.dvd_mul_left s.lcm a))
  rw [← Equiv.Perm.lcm_cycleType]; refine hlcm _ fun n hn ↦ ?_
  rw [Equiv.Perm.cycleType_def] at hn; obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hn
  exact hall c hc
private lemma forall_inv_adj_iff_rev [Fintype V] [DecidableEq V] (E : Digraph V)
    (c : Equiv.Perm V) : (∀ x ∈ c⁻¹.support, E.Adj x (c⁻¹ x)) ↔
      ∀ x ∈ c.support, E.reverse.Adj x (c x) := by
  simpa [reverse_reverse] using forall_inv_adj_iff E.reverse c
private lemma tournament_cycle_not_both_and_ne_inv [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsTournament) {c : Equiv.Perm V} (hc : c.IsCycle)
    (hgs : (∀ x ∈ c.support, D.Adj x (c x)) ∨ (∀ x ∈ c.support, D.reverse.Adj x (c x))) :
    ¬ ((∀ x ∈ c.support, D.Adj x (c x)) ∧ (∀ x ∈ c.support, D.reverse.Adj x (c x))) ∧
      c ≠ c⁻¹ := by
  obtain ⟨x, hx⟩ := hc.nonempty_support
  refine ⟨fun ⟨h1, h2⟩ ↦ hD.isOriented.not_adj_symm (h1 x hx) (h2 x hx), fun heq ↦ ?_⟩
  have hcx := Equiv.Perm.apply_mem_support.mpr hx
  have hccx : c (c x) = x := by nth_rw 1 [heq]; simp
  rcases hgs with h1 | h2
  · exact hD.isOriented.not_adj_symm (h1 x hx) (by simpa [hccx] using h1 (c x) hcx)
  · exact hD.isOriented.not_adj_symm (h2 (c x) hcx) (by simpa [hccx] using h2 x hx)
private lemma flipCycle_cycleFactorsFinset [Fintype V] [DecidableEq V] {σ c : Equiv.Perm V}
    (hc : c ∈ σ.cycleFactorsFinset) : (c⁻¹ * (σ * c⁻¹)).cycleFactorsFinset =
      insert c⁻¹ (σ.cycleFactorsFinset \ {c}) ∧ c⁻¹ ∉ σ.cycleFactorsFinset \ {c} := by
  have hc_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hdisj_inv : Equiv.Perm.Disjoint c⁻¹ (σ * c⁻¹) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_inv,
      ← Equiv.Perm.disjoint_iff_disjoint_support]
    exact (Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc).symm
  refine ⟨by rw [hdisj_inv.cycleFactorsFinset_mul_eq_union,
      hc_is.inv.cycleFactorsFinset_eq_singleton,
      Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc, Finset.singleton_union], fun hmem ↦ ?_⟩
  rw [← Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc] at hmem
  obtain ⟨x, hx⟩ := hc_is.inv.nonempty_support
  exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj_inv) hx
    (Equiv.Perm.mem_cycleFactorsFinset_support_le hmem hx)
private lemma grinbergStanleyPhi_sdiff_singleton [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {σ c : Equiv.Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    D.grinbergStanleyPhi σ =
      (if ∀ x ∈ c.support, (PaperLib.Digraph.looplessCompl D).Adj x (c x) then #c.support -
        1 else 0) +
        ∑ d ∈ σ.cycleFactorsFinset \ {c},
          if ∀ x ∈ d.support, (PaperLib.Digraph.looplessCompl D).Adj x (d x) then #d.support -
            1 else 0 := by
  classical rw [grinbergStanleyPhi_eq_sum_filter, Finset.sum_filter,
    ← Finset.add_sum_erase σ.cycleFactorsFinset _ hc, Finset.erase_eq]
private def flipSelectedCycles [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (p : Equiv.Perm V → Prop) [DecidablePred p] : Equiv.Perm V :=
  mapCycles σ.cycleFactorsFinset (fun c ↦ if p c then c⁻¹ else c) (fun _ hc₁ _ hc₂ hne ↦
      Equiv.Perm.disjoint_iff_disjoint_support.mp
        (σ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne))
    (fun _ _ ↦ by split_ifs <;> simp [Equiv.Perm.support_inv])
private lemma cycleFactorsFinset_flipSelectedCycles [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (p : Equiv.Perm V → Prop) [DecidablePred p] : (flipSelectedCycles σ p).cycleFactorsFinset =
      σ.cycleFactorsFinset.image fun c ↦ if p c then c⁻¹ else c :=
  cycleFactorsFinset_mapCycles _ _ _ (fun c hc ↦ by
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1; split_ifs; exacts [this.inv, this]) _
private lemma neg_one_pow_grinbergStanley_even_zero [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTournament) :
    ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm V)).filter
        (fun σ ↦ D.IsGrinbergStanleyPerm σ ∧ ¬ Odd (orderOf σ)),
      (-1 : ℤ) ^ D.grinbergStanleyPhi σ = 0 := by
  have hcomp_eq := hD.looplessCompl_eq_reverse; let eV := Fintype.equivFin V
  let evenC (σ : Equiv.Perm V) := σ.cycleFactorsFinset.filter fun c ↦ Even #c.support
  have hU_ne : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)).filter
      (fun σ ↦ D.IsGrinbergStanleyPerm σ ∧ ¬ Odd (orderOf σ)),
      ((evenC σ).biUnion Equiv.Perm.support).Nonempty := fun σ hσ ↦ by
    have hnot := (Finset.mem_filter.mp hσ).2.2; rw [odd_orderOf_iff_forall_odd_card_support] at hnot
    push Not at hnot; obtain ⟨c, hc, hno⟩ := hnot
    obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    exact ⟨x, Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hno⟩,
      hx⟩⟩
  let v0 : ∀ σ hσ, V := fun σ hσ ↦
    eV.symm ((((evenC σ).biUnion Equiv.Perm.support).image eV).min' ((hU_ne σ hσ).image eV))
  have hv0_mem : ∀ σ hσ, v0 σ hσ ∈ (evenC σ).biUnion Equiv.Perm.support := fun σ hσ ↦ by
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (Finset.min'_mem
      (((evenC σ).biUnion Equiv.Perm.support).image eV) ((hU_ne σ hσ).image eV))
    exact (show v0 σ hσ = w by simp [v0, ← hweq]) ▸ hw
  let c0 : ∀ σ hσ, Equiv.Perm V := fun σ hσ ↦ Equiv.Perm.cycleOf σ (v0 σ hσ)
  have hc0_mem : ∀ σ hσ, c0 σ hσ ∈ evenC σ := fun σ hσ ↦ by
    obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp (hv0_mem σ hσ)
    change Equiv.Perm.cycleOf σ (v0 σ hσ) ∈ evenC σ
    rwa [← (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ d
      (Finset.mem_filter.mp hd).1 (v0 σ hσ)).mpr hvd]
  let invMap : ∀ σ hσ, Equiv.Perm V := fun σ hσ ↦ (c0 σ hσ)⁻¹ * (σ * (c0 σ hσ)⁻¹)
  have hinv_props : ∀ σ hσ, let τ := invMap σ hσ
      τ ∈ (Finset.univ : Finset (Equiv.Perm V)).filter
          (fun σ ↦ D.IsGrinbergStanleyPerm σ ∧ ¬ Odd (orderOf σ)) ∧
        (evenC τ).biUnion Equiv.Perm.support = (evenC σ).biUnion Equiv.Perm.support ∧
        (-1 : ℤ) ^ D.grinbergStanleyPhi σ + (-1 : ℤ) ^ D.grinbergStanleyPhi τ = 0 := by
    intro σ hσ τ; obtain ⟨hc0_fac, hc0_even⟩ := Finset.mem_filter.mp (hc0_mem σ hσ)
    have hc0_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc0_fac).1
    have hσ_gs := (Finset.mem_filter.mp hσ).2.1
    obtain ⟨hfac, hnot_in⟩ := flipCycle_cycleFactorsFinset hc0_fac
    have hc0_gs : (∀ x ∈ (c0 σ hσ).support, D.Adj x (c0 σ hσ x)) ∨
        (∀ x ∈ (c0 σ hσ).support, D.reverse.Adj x (c0 σ hσ x)) := by
      simpa [hcomp_eq] using hσ_gs (c0 σ hσ) hc0_fac
    have hnot_both := (tournament_cycle_not_both_and_ne_inv hD hc0_is hc0_gs).1
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd ↦ ?_, fun hodd ↦ ?_⟩, ?_, ?_⟩
    · rw [hfac, Finset.mem_insert, Finset.mem_sdiff] at hd; rcases hd with rfl | ⟨hd_mem, _⟩
      exacts [by rw [hcomp_eq, forall_inv_adj_iff D, forall_inv_adj_iff_rev D]; exact hc0_gs.symm,
        hσ_gs d hd_mem]
    · have := (odd_orderOf_iff_forall_odd_card_support τ).mp hodd (c0 σ hσ)⁻¹
        (hfac ▸ Finset.mem_insert_self _ _); rw [Equiv.Perm.support_inv] at this
      exact (Nat.not_even_iff_odd.mpr this) hc0_even
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, evenC]; refine ⟨?_, ?_⟩
      · rintro ⟨d, ⟨hdτ, hev⟩, hx⟩; rw [hfac, Finset.mem_insert, Finset.mem_sdiff] at hdτ
        exact hdτ.elim (fun h ↦ ⟨c0 σ hσ, ⟨hc0_fac, hc0_even⟩, by simpa [h] using hx⟩)
          fun ⟨hd, _⟩ ↦ ⟨d, ⟨hd, hev⟩, hx⟩
      · rintro ⟨d, ⟨hd, hev⟩, hx⟩; by_cases hdc : d = c0 σ hσ
        exacts [⟨(c0 σ hσ)⁻¹, ⟨hfac ▸ Finset.mem_insert_self _ _, by simpa using hc0_even⟩,
            by simpa [hdc] using hx⟩,
          ⟨d, ⟨hfac ▸ Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hd, by simpa⟩), hev⟩, hx⟩]
    · have h2 := grinbergStanleyPhi_sdiff_singleton D (hfac ▸ Finset.mem_insert_self _ _)
      rw [show τ.cycleFactorsFinset \ {(c0 σ hσ)⁻¹} = σ.cycleFactorsFinset \ {c0 σ hσ} by
        rw [hfac, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hnot_in],
        Equiv.Perm.support_inv] at h2
      have hnat : D.grinbergStanleyPhi σ + D.grinbergStanleyPhi τ = (#(c0 σ hσ).support - 1) +
          2 * ∑ d ∈ σ.cycleFactorsFinset \ {c0 σ hσ},
            if ∀ x ∈ d.support, (PaperLib.Digraph.looplessCompl D).Adj x (d x) then #d.support -
              1 else 0 := by
        rw [grinbergStanleyPhi_sdiff_singleton D hc0_fac, h2]; rcases hc0_gs with hD1 | hRev1
        · have h2y : ∀ x ∈ (c0 σ hσ).support,
          (PaperLib.Digraph.looplessCompl D).Adj x ((c0 σ hσ)⁻¹ x) := by
            have := (forall_inv_adj_iff D (c0 σ hσ)).mpr hD1
            rwa [Equiv.Perm.support_inv, ← hcomp_eq] at this
          rw [ite_eq_right fun h ↦ hnot_both ⟨hD1, hcomp_eq ▸ h⟩, ite_eq_left h2y]; omega
        · have hn2 : ¬ ∀ x ∈ (c0 σ hσ).support,
          (PaperLib.Digraph.looplessCompl D).Adj x ((c0 σ hσ)⁻¹ x) := fun h ↦
            hnot_both ⟨(forall_inv_adj_iff D (c0 σ hσ)).mp (by simpa [hcomp_eq] using h), hRev1⟩
          rw [ite_eq_left (hcomp_eq ▸ hRev1), ite_eq_right hn2]; omega
      have hodd_sub : Odd (#(c0 σ hσ).support - 1) := by
        have := hc0_is.two_le_card_support; obtain ⟨m, hm⟩ := hc0_even; exact ⟨m - 1, by omega⟩
      have hsum_neg : ((-1 : ℤ) ^ D.grinbergStanleyPhi σ) * ((-1 : ℤ) ^ D.grinbergStanleyPhi τ) =
          -1 := by
        rw [← pow_add, hnat]; exact (hodd_sub.add_even (even_two.mul_right _)).neg_one_pow
      rcases neg_one_pow_eq_or ℤ (D.grinbergStanleyPhi σ) with h | h <;>
        rcases neg_one_pow_eq_or ℤ (D.grinbergStanleyPhi τ) with h' | h' <;>
        simp [h, h'] at hsum_neg ⊢
  refine Finset.sum_involution invMap (fun σ hσ ↦ (hinv_props σ hσ).2.2) (fun σ hσ _ heq ↦ ?_)
    (fun σ hσ ↦ (hinv_props σ hσ).1) fun σ hσ ↦ ?_
  · have hc0_fac := (Finset.mem_filter.mp (hc0_mem σ hσ)).1
    have hc0_gs : (∀ x ∈ (c0 σ hσ).support, D.Adj x (c0 σ hσ x)) ∨
        (∀ x ∈ (c0 σ hσ).support, D.reverse.Adj x (c0 σ hσ x)) := by
      simpa [hcomp_eq] using (Finset.mem_filter.mp hσ).2.1 (c0 σ hσ) hc0_fac
    obtain ⟨hfac, hnot_in⟩ := flipCycle_cycleFactorsFinset hc0_fac
    exact hnot_in (Finset.mem_sdiff.mpr ⟨(congrArg Equiv.Perm.cycleFactorsFinset heq) ▸
      (hfac ▸ Finset.mem_insert_self _ _), Finset.notMem_singleton.mpr
      (tournament_cycle_not_both_and_ne_inv hD
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc0_fac).1 hc0_gs).2.symm⟩)
  · let τ := invMap σ hσ; obtain ⟨hτ, hU_eq, _⟩ := hinv_props σ hσ
    have hv0_supp : v0 σ hσ ∈ (c0 σ hσ).support := by
      obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp (hv0_mem σ hσ)
      have hdc := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ d
        (Finset.mem_filter.mp hd).1 (v0 σ hσ)).mpr hvd
      change v0 σ hσ ∈ (Equiv.Perm.cycleOf σ (v0 σ hσ)).support; rwa [← hdc]
    have hc0_τ : c0 τ hτ = (c0 σ hσ)⁻¹ := by
      change Equiv.Perm.cycleOf τ (v0 τ hτ) = (c0 σ hσ)⁻¹
      rw [show v0 τ hτ = v0 σ hσ by dsimp [v0]; congr 2; rw [hU_eq]]
      exact ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff τ (c0 σ hσ)⁻¹
        ((flipCycle_cycleFactorsFinset (Finset.mem_filter.mp (hc0_mem σ hσ)).1).1 ▸
          Finset.mem_insert_self _ _) (v0 σ hσ)).mpr (by simpa using hv0_supp)).symm
    change (c0 τ hτ)⁻¹ * (τ * (c0 τ hτ)⁻¹) = σ; rw [hc0_τ, inv_inv]; dsimp [τ, invMap]; group

/-- **Grinberg–Stanley tournament theorem** (Grinberg and Stanley, *The Rédei–Berge symmetric
function and Hamiltonian paths in directed graphs*): in any finite tournament `D`,
`D.hamiltonianPathCount` equals `∑ w, 2 ^ #w.cycleFactorsFinset` over odd-order permutations
whose nontrivial cycles lie in `D.reverse`. -/
theorem IsTournament.hamiltonianPathCount_eq_sum_oddOrder [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTournament) :
    D.hamiltonianPathCount =
      ∑ w : Equiv.Perm V with orderOf w % 2 = 1 ∧
          (∀ c ∈ w.cycleFactorsFinset, ∀ x ∈ c.support, D.Adj (c x) x),
        2 ^ w.cycleFactorsFinset.card := by
  classical
  have hcomp_eq := hD.looplessCompl_eq_reverse
  let S_src := (Finset.univ : Finset (Equiv.Perm V)).filter
    fun σ ↦ D.IsGrinbergStanleyPerm σ ∧ Odd (orderOf σ)
  let S_tgt := (Finset.univ : Finset (Equiv.Perm V)).filter
    fun w ↦ Odd (orderOf w) ∧ ∀ c ∈ w.cycleFactorsFinset, ∀ x ∈ c.support, D.reverse.Adj x (c x)
  have hgs_nat : D.hamiltonianPathCount = #S_src := by
    have hgs_z : (D.hamiltonianPathCount : ℤ) = ∑ σ ∈ S_src, (-1 : ℤ) ^ D.grinbergStanleyPhi σ := by
      rw [hamiltonianPathCount_eq_sum_grinbergStanley]
      let S := (Finset.univ : Finset (Equiv.Perm V)).filter D.IsGrinbergStanleyPerm
      have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun σ ↦ Odd (orderOf σ))
        (fun σ ↦ (-1 : ℤ) ^ D.grinbergStanleyPhi σ)).symm
      rw [show S.filter (fun σ ↦ Odd (orderOf σ)) = S_src from by ext; simp [S, S_src],
        show S.filter (fun σ ↦ ¬ Odd (orderOf σ)) = (Finset.univ : Finset (Equiv.Perm V)).filter
          (fun σ ↦ D.IsGrinbergStanleyPerm σ ∧ ¬ Odd (orderOf σ)) from by ext; simp [S],
        neg_one_pow_grinbergStanley_even_zero hD, add_zero] at hsplit; exact hsplit
    have hones : ∑ σ ∈ S_src, (-1 : ℤ) ^ D.grinbergStanleyPhi σ = (#S_src : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ Even.neg_one_pow (by
        rw [grinbergStanleyPhi_eq_sum_filter]; refine Finset.even_sum _ fun c hc ↦ ?_
        obtain ⟨m, _⟩ := (odd_orderOf_iff_forall_odd_card_support σ).mp
          (Finset.mem_filter.mp hσ).2.2 c (Finset.mem_filter.mp hc).1
        have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          (Finset.mem_filter.mp hc).1).1.two_le_card_support; exact ⟨m, by omega⟩)
    exact Int.ofNat.inj (hgs_z.trans hones)
  let pFwd (c : Equiv.Perm V) : Prop := ¬ ∀ x ∈ c.support, D.reverse.Adj x (c x)
  let normalizeRev (σ : Equiv.Perm V) : Equiv.Perm V := flipSelectedCycles σ pFwd
  have hnorm_fac (σ : Equiv.Perm V) : (normalizeRev σ).cycleFactorsFinset =
      σ.cycleFactorsFinset.image fun c ↦ if pFwd c then c⁻¹ else c :=
    cycleFactorsFinset_flipSelectedCycles σ pFwd
  have hsum_eq : ∑ w ∈ S_tgt, 2 ^ w.cycleFactorsFinset.card = ∑ w : Equiv.Perm V with
      orderOf w % 2 = 1 ∧ (∀ c ∈ w.cycleFactorsFinset, ∀ x ∈ c.support, D.Adj (c x) x),
        2 ^ w.cycleFactorsFinset.card := by congr 1; ext w; simp [S_tgt, Nat.odd_iff, reverse_adj]
  rw [← hsum_eq, hgs_nat, Finset.card_eq_sum_card_fiberwise (f := normalizeRev) (t := S_tgt)
    fun σ hσ ↦ by
      obtain ⟨hgs, hodd⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [odd_orderOf_iff_forall_odd_card_support] at hodd ⊢
        intro d hd; rw [hnorm_fac] at hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        split_ifs; exacts [by simpa using hodd c hc, hodd c hc]
      · intro d hd; rw [hnorm_fac] at hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        by_cases hrev : ∀ x ∈ c.support, D.reverse.Adj x (c x)
        · rw [ite_eq_right (not_not.mpr hrev)]; exact hrev
        · rw [ite_eq_left hrev, forall_inv_adj_iff D c]
          exact Or.resolve_right (by simpa [hcomp_eq] using hgs c hc) hrev]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨hw_odd, hw_rev⟩ := (Finset.mem_filter.mp hw).2; rw [← Finset.card_powerset]; symm
  let orient (K : Finset (Equiv.Perm V)) : Equiv.Perm V := flipSelectedCycles w (· ∈ K)
  have horient_fac (K : Finset (Equiv.Perm V)) : (orient K).cycleFactorsFinset =
      w.cycleFactorsFinset.image fun c ↦ if c ∈ K then c⁻¹ else c :=
    cycleFactorsFinset_flipSelectedCycles w (· ∈ K)
  have mem_K_iff (K : Finset (Equiv.Perm V)) :
      ∀ c ∈ w.cycleFactorsFinset, c⁻¹ ∈ (orient K).cycleFactorsFinset ↔ c ∈ K := fun c hcW ↦ by
    have hc_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcW).1
    refine ⟨fun hcinv ↦ ?_, fun hcK ↦ horient_fac K ▸ Finset.mem_image.mpr ⟨c, hcW, by simp [hcK]⟩⟩
    rw [horient_fac] at hcinv; obtain ⟨c', hc'W, hc'eq⟩ := Finset.mem_image.mp hcinv
    have hsupp_eq : c'.support = c.support := by
      have h := congrArg Equiv.Perm.support hc'eq; split_ifs at h <;> simpa using h
    have hcc' : c' = c := by_contra fun hne ↦ by
      obtain ⟨x, hx⟩ := hc_is.nonempty_support
      exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp
        (w.cycleFactorsFinset_pairwise_disjoint hc'W hcW hne)) (hsupp_eq ▸ hx) hx
    have hc_ne := (tournament_cycle_not_both_and_ne_inv hD hc_is (.inr (hw_rev c hcW))).2
    subst hcc'; split_ifs at hc'eq with hcK; exacts [hcK, (hc_ne hc'eq).elim]
  refine Finset.card_bij (fun K _ ↦ orient K) (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ heq ↦ ?_)
    fun σ hσ ↦ ?_
  · rw [Finset.mem_powerset] at hK
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd ↦ ?_, ?_⟩, ?_⟩
    · rw [horient_fac] at hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd; split_ifs
      exacts [.inl ((forall_inv_adj_iff_rev D c).mpr (hw_rev c hc)), .inr (hcomp_eq ▸ hw_rev c hc)]
    · rw [odd_orderOf_iff_forall_odd_card_support] at hw_odd ⊢
      intro d hd; rw [horient_fac] at hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      split_ifs; exacts [by simpa using hw_odd c hc, hw_odd c hc]
    · apply Equiv.Perm.cycleFactorsFinset_injective; rw [hnorm_fac, horient_fac, Finset.image_image]
      refine (Finset.image_congr fun c hc ↦ ?_).trans Finset.image_id'
      dsimp [Function.comp_apply]; have hfwd := (forall_inv_adj_iff_rev D c).mpr (hw_rev c hc)
      by_cases hcK : c ∈ K
      · simp [hcK, show pFwd c⁻¹ from fun hrev ↦ (tournament_cycle_not_both_and_ne_inv hD
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.inv (.inl hfwd)).1 ⟨hfwd, hrev⟩]
      · simp only [hcK, ↓reduceIte]; rw [ite_eq_right (not_not.mpr (hw_rev c hc))]
  · rw [Finset.mem_powerset] at hK₁ hK₂; ext c
    exact ⟨fun hcK ↦ (mem_K_iff K₂ c (hK₁ hcK)).mp (heq ▸ (mem_K_iff K₁ c (hK₁ hcK)).mpr hcK),
      fun hcK ↦ (mem_K_iff K₁ c (hK₂ hcK)).mp (heq.symm ▸ (mem_K_iff K₂ c (hK₂ hcK)).mpr hcK)⟩
  · obtain ⟨_, hnorm⟩ := Finset.mem_filter.mp hσ
    let K := w.cycleFactorsFinset.filter fun c ↦ c⁻¹ ∈ σ.cycleFactorsFinset
    refine ⟨K, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    apply Equiv.Perm.cycleFactorsFinset_injective; rw [horient_fac]; ext d
    simp only [Finset.mem_image]; refine ⟨?_, fun hdσ ↦ ?_⟩
    · rintro ⟨c, hcW, rfl⟩; split_ifs with hcinv
      · exact (Finset.mem_filter.mp hcinv).2
      · rw [← hnorm, hnorm_fac] at hcW; obtain ⟨d₀, hd₀, hd₀_eq⟩ := Finset.mem_image.mp hcW
        by_cases hp : pFwd d₀
        · rw [ite_eq_left hp] at hd₀_eq; exact (hcinv (Finset.mem_filter.mpr ⟨by
            rw [← hnorm, hnorm_fac]; exact Finset.mem_image.mpr ⟨d₀, hd₀, by simp [hp, hd₀_eq]⟩,
            by simpa [← hd₀_eq] using hd₀⟩)).elim
        · rw [ite_eq_right hp] at hd₀_eq; exact hd₀_eq ▸ hd₀
    · let c := if pFwd d then d⁻¹ else d
      have hdn : c ∈ w.cycleFactorsFinset := by
        rw [← hnorm, hnorm_fac]; exact Finset.mem_image.mpr ⟨d, hdσ, rfl⟩
      refine ⟨c, hdn, ?_⟩; by_cases hp : pFwd d
      · have hcd : c = d⁻¹ := ite_eq_left hp
        rw [ite_eq_left (Finset.mem_filter.mpr ⟨hdn, by simpa [hcd] using hdσ⟩), hcd, inv_inv]
      · have hcd : c = d := ite_eq_right hp
        have hnot : c ∉ K := fun hmem ↦ by
          have hd_is := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hdσ).1
          obtain ⟨x, hx⟩ := hd_is.nonempty_support
          exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp
            (σ.cycleFactorsFinset_pairwise_disjoint hdσ (hcd ▸ (Finset.mem_filter.mp hmem).2)
              (tournament_cycle_not_both_and_ne_inv hD hd_is (.inr (not_not.mp hp))).2))
            hx (by simpa using hx)
        rw [ite_eq_right hnot, hcd]

/-- **Berge's theorem**: every finite tournament has an odd number of directed Hamiltonian paths. -/
theorem IsTournament.odd_hamiltonianPathCount [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    Odd D.hamiltonianPathCount := by
  classical
  rw [IsTournament.hamiltonianPathCount_eq_sum_oddOrder hD]
  let S := (Finset.univ : Finset (Equiv.Perm V)).filter
    fun w ↦ orderOf w % 2 = 1 ∧ ∀ c ∈ w.cycleFactorsFinset, ∀ x ∈ c.support, D.Adj (c x) x
  have h1 : (1 : Equiv.Perm V) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp, fun _ hc ↦ by simp [Equiv.Perm.cycleFactorsFinset_one] at hc⟩
  rw [← Finset.add_sum_erase S (fun w ↦ 2 ^ w.cycleFactorsFinset.card) h1, show (2 : ℕ) ^
    (1 : Equiv.Perm V).cycleFactorsFinset.card = 1 from by simp [Equiv.Perm.cycleFactorsFinset_one]]
  refine Odd.add_even odd_one (Finset.even_sum _ fun w hw ↦ ?_)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (mt Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp (Finset.mem_erase.mp hw).1)))
  rw [hm, add_comm 1 m, pow_succ']; exact even_two.mul_right _

/-- **Rédei's theorem**: every finite tournament has a Hamiltonian ordering (`0 < count`). -/
theorem IsTournament.hamiltonianPathCount_pos [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    0 < D.hamiltonianPathCount := (IsTournament.odd_hamiltonianPathCount hD).pos

/-- Transitive tournament `Digraph.ofLinearOrder l` on finite `V` has `hamiltonianPathCount = 1`. -/
theorem hamiltonianPathCount_ofLinearOrder [Fintype V] (l : LinearOrder V) :
    (Digraph.ofLinearOrder l).hamiltonianPathCount = 1 := by
  classical
  let iso0 := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl; let e0 := iso0.toEquiv
  have he0 : (Digraph.ofLinearOrder l).IsHamiltonianOrdering e0 := fun i _ ↦ by
    rw [ofLinearOrder_adj]; exact iso0.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  have hstrict {f : Fin (Fintype.card V) ≃ V}
      (hf : (Digraph.ofLinearOrder l).IsHamiltonianOrdering f)
      (a b : Fin (Fintype.card V)) (hab : a < b) : @LT.lt V l.toLT (f a) (f b) := by
    have hstep : ∀ (d k : ℕ) (hk : k < Fintype.card V), k = a.1 + d + 1 →
        @LT.lt V l.toLT (f a) (f ⟨k, hk⟩) := by
      intro d; induction d with
      | zero => intro k hk h; subst h; simpa [ofLinearOrder_adj] using hf a.1 hk
      | succ d ih =>
        intro k hk h; subst h; exact @lt_trans V l.toPreorder _ _ _ (ih (a.1 + d + 1) (by omega)
          rfl) (by simpa [ofLinearOrder_adj, Nat.add_assoc] using hf (a.1 + d + 1) hk)
    obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (show a.1 < b.1 from hab))
    exact hstep d b.1 b.isLt (by omega)
  have huniq : ∀ f : Fin (Fintype.card V) ≃ V,
      (Digraph.ofLinearOrder l).IsHamiltonianOrdering f → f = e0 := fun f hf ↦ by
    let g : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := f.trans iso0.symm.toEquiv
    have hg : StrictMono g := fun i j hij ↦ lt_of_not_ge fun hle ↦
      (by simpa [g] using @not_le_of_gt V l.toPreorder _ _ (hstrict hf i j hij) :
        ¬ @LE.le V l.toLE (iso0 (g j)) (iso0 (g i))) (iso0.map_rel_iff'.mpr hle)
    have hmono_le (h : Fin (Fintype.card V) → Fin (Fintype.card V)) (hh : StrictMono h) :
        ∀ (m : ℕ) (hm : m < Fintype.card V), m ≤ (h ⟨m, hm⟩).1 := fun m ↦ by
      induction m with | zero => intro _; exact Nat.zero_le _ | succ m ih =>
        intro hm; have := hh (a := ⟨m, Nat.lt_of_succ_lt hm⟩) (b := ⟨m + 1, hm⟩)
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)); have := ih (Nat.lt_of_succ_lt hm); omega
    have hgs : StrictMono g.symm := fun i j hij ↦ hg.lt_iff_lt.mp (by simpa using hij)
    exact Equiv.ext fun i ↦ by simpa [g, e0] using congrArg iso0 (Fin.ext (le_antisymm
      (by simpa using hmono_le g.symm hgs (g i).1 (g i).isLt) (hmono_le g hg i.1 i.isLt)))
  have hfilt : (Finset.univ.filter (fun f : Fin (Fintype.card V) ≃ V ↦
      (Digraph.ofLinearOrder l).IsHamiltonianOrdering f)) = {e0} := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq f, fun h ↦ h ▸ he0⟩
  rw [hamiltonianPathCount_eq_card_filter, hfilt, Finset.card_singleton]

end TournamentAndCorollaries

/-! ### 5. Three-Vertex Benchmarks and Non-Vacuity Witnesses (`Fin 3`) -/

section Witnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` (`0 → 1 → 2 → 0`) has `3` directed
Hamiltonian paths. -/
theorem hamiltonianPathCount_cycTournamentFinThree :
    cycTournamentFinThree.hamiltonianPathCount = 3 := by
  have hnext : ∀ a b : Fin 3, cycTournamentFinThree.Adj a b → b = a + 1 := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> revert h <;> decide
  have hadj : ∀ a : Fin 3, cycTournamentFinThree.Adj a (a + 1) := fun a ↦ by fin_cases a <;> decide
  rw [hamiltonianPathCount_def, Nat.card_congr
    (α := {f : Fin (Fintype.card (Fin 3)) ≃ Fin 3 // cycTournamentFinThree.IsHamiltonianOrdering f})
    (β := Fin 3)
    { toFun := fun f ↦ f.1 0
      invFun := fun c ↦ ⟨(finCongr (Fintype.card_fin 3)).trans (Equiv.addRight c), fun i hi ↦ by
        dsimp; rw [show (⟨i + 1, by rw [← Fintype.card_fin 3]; exact hi⟩ : Fin 3) =
            (⟨i, by rw [← Fintype.card_fin 3]; omega⟩ : Fin 3) + 1 from Fin.ext (by
          rw [Fin.val_add, Fin.val_one]; change i + 1 = (i + 1) % 3
          rw [Nat.mod_eq_of_lt]; rw [Fintype.card_fin] at hi; omega), add_right_comm]
        exact hadj _⟩
      left_inv := fun f ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        have h1 : f.1 1 = f.1 0 + 1 := hnext _ _ (f.2 0 (by decide))
        have h2' : f.1 2 = f.1 1 + 1 := hnext _ _ (f.2 1 (by decide))
        have h2 : f.1 2 = f.1 0 + 2 := by rw [h2', h1, add_assoc]; rfl
        dsimp; fin_cases i
        exacts [zero_add _, by change (1 : Fin 3) + f.1 0 = f.1 1; rw [h1, add_comm],
          by change (2 : Fin 3) + f.1 0 = f.1 2; rw [h2, add_comm]]
      right_inv := fun c ↦ zero_add c }, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The standard transitive tournament on `Fin 3` has `hamiltonianPathCount = 1`. -/
theorem hamiltonianPathCount_ofLinearOrder_finThree :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).hamiltonianPathCount = 1 :=
  hamiltonianPathCount_ofLinearOrder _

/-- The empty digraph `(⊥ : Digraph (Fin 3))` has `hamiltonianPathCount = 0`. -/
theorem hamiltonianPathCount_bot_finThree : (⊥ : Digraph (Fin 3)).hamiltonianPathCount = 0 :=
  hamiltonianPathCount_bot_of_two_le (by decide)

/-- Non-tautology and non-vacuity witnesses on `cycTournamentFinThree`: `1` is a Grinberg–Stanley
permutation with `grinbergStanleyPhi` `0`, while `Equiv.swap 0 1` is not Grinberg–Stanley. -/
theorem grinbergStanley_finThree_witnesses :
    cycTournamentFinThree.IsGrinbergStanleyPerm (1 : Equiv.Perm (Fin 3)) ∧
      cycTournamentFinThree.grinbergStanleyPhi (1 : Equiv.Perm (Fin 3)) = 0 ∧
      ¬ cycTournamentFinThree.IsGrinbergStanleyPerm (Equiv.swap (0 : Fin 3) 1) := by
  refine ⟨isGrinbergStanleyPerm_one _, grinbergStanleyPhi_one _, fun h ↦ ?_⟩
  rcases h (Equiv.swap 0 1) ((Equiv.Perm.isCycle_swap (by decide : (0 : Fin 3) ≠
      1)).cycleFactorsFinset_eq_singleton.symm ▸ Finset.mem_singleton_self _) with hD | hDc
  · exact absurd (hD 1 (by simp)) (by decide)
  · exact ((PaperLib.Digraph.looplessCompl_adj cycTournamentFinThree 0 1).mp
      (hDc 0 (by simp))).2 (by decide)

end Witnesses

end Digraph
