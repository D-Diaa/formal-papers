module

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.STNumbering
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Successive Vertex Orderings, Edge Shellings, and Split Degree Sequences

SVOs (`IsSVO`, `IsRootedSVO`, `svoCount`, `rootedSvoCount`), universal-vertex augmentation and its
`STNumbering` bijection (`addUniversalVertex`, `stNumberingAddUniversalVertexEquiv`), edge
shellings and `lineGraph` (`IsShelling`, `IsRootedShelling`, `shellingCount`,
`rootedShellingCount`), the Hammer–Simeone split characterization (`sortedDegrees`, `splitPivot`,
`isSplit_iff_degree_sum`, `isSplit_iff_degree_sum_sortedDegrees`), and finite witnesses.

## Main declarations

`SimpleGraph.IsSVO`, `SimpleGraph.IsRootedSVO`, `SimpleGraph.svoCount`,
`SimpleGraph.rootedSvoCount`, `SimpleGraph.isSVO_iff_forall_connected_induce`,
`SimpleGraph.svoCount_eq_sum_rootedSvoCount`, `SimpleGraph.addUniversalVertex`,
`SimpleGraph.stNumberingEquivSubtype`, `SimpleGraph.stNumberingCount`,
`SimpleGraph.stNumberingAddUniversalVertexEquiv`,
`SimpleGraph.stNumberingCount_addUniversalVertex_eq_rootedSvoCount`,
`SimpleGraph.addUniversalVertex_isSplit`, `SimpleGraph.IsShelling`, `SimpleGraph.IsRootedShelling`,
`SimpleGraph.shellingCount`, `SimpleGraph.rootedShellingCount`,
`SimpleGraph.isShelling_iff_isSVO_lineGraph`, `SimpleGraph.shellingCount_eq_svoCount_lineGraph`,
`SimpleGraph.rootedShellingCount_eq_zero_of_degree_eq_zero`,
`SimpleGraph.exists_equiv_fin_antitone_degree`, `SimpleGraph.sortedDegrees`,
`SimpleGraph.splitPivot`, `SimpleGraph.isSplit_iff_degree_sum`,
`SimpleGraph.isSplit_iff_degree_sum_sortedDegrees`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Successive Vertex Orderings -/

section SuccessiveVertexOrderings

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A bijection `e : Fin n ≃ V` is a *successive vertex ordering* (SVO) of `G` if every vertex
after position `0` is adjacent in `G` to at least one earlier vertex. -/
def IsSVO {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, 0 < i.1 → ∃ j : Fin n, j < i ∧ G.Adj (e j) (e i)

/-- Definitional expansion of `SimpleGraph.IsSVO`. -/
lemma isSVO_def {n : ℕ} (G : SimpleGraph V) (e : Fin n ≃ V) :
    G.IsSVO e = ∀ i : Fin n, 0 < i.1 → ∃ j : Fin n, j < i ∧ G.Adj (e j) (e i) := rfl

/-- Logical characterization of `SimpleGraph.IsSVO`. -/
@[grind =] theorem isSVO_iff {n : ℕ} {e : Fin n ≃ V} :
    G.IsSVO e ↔ ∀ i : Fin n, 0 < i.1 → ∃ j : Fin n, j < i ∧ G.Adj (e j) (e i) := Iff.rfl

/-- Decidability of `SimpleGraph.IsSVO` when `G.Adj` is decidable. -/
instance instDecidableIsSVO {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) : Decidable (G.IsSVO e) :=
  inferInstanceAs (Decidable (∀ i : Fin n, 0 < i.1 → ∃ j : Fin n, j < i ∧ G.Adj (e j) (e i)))

private lemma reachable_prefix_of_isSVO {n : ℕ} {e : Fin n ≃ V} (he : G.IsSVO e)
    {r : Fin n} (hr : r.1 = 0) (i : Fin n) : G.Reachable (e r) (e i) := by
  suffices h : ∀ (k : ℕ) (i : Fin n), k = i.1 → G.Reachable (e r) (e i) from h i.1 i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hki; by_cases hk0 : k = 0
    · obtain rfl : i = r := Fin.ext (hki.symm.trans (hk0.trans hr.symm)); exact Reachable.rfl
    · obtain ⟨j, hji, hadj⟩ := he i (hki ▸ Nat.pos_of_ne_zero hk0)
      exact (ih j.1 (hki.symm ▸ hji) j rfl).trans hadj.reachable

/-- Any nonempty finite graph admitting a successive vertex ordering is connected. -/
theorem IsSVO.connected {n : ℕ} (hn : 0 < n) {e : Fin n ≃ V} (he : G.IsSVO e) : G.Connected :=
  G.connected_iff_exists_forall_reachable.mpr ⟨e ⟨0, hn⟩, fun v ↦ by
    simpa using reachable_prefix_of_isSVO he rfl (e.symm v)⟩

private lemma walk_exists_adj_of_ne {α : Type*} {K : SimpleGraph α} {u v : α} (huv : u ≠ v)
    (w : K.Walk u v) : ∃ z, K.Adj u z := by
  cases w with | nil => exact (huv rfl).elim | cons hadj _ => exact ⟨_, hadj⟩

/-- A vertex ordering `e : Fin n ≃ V` is an SVO iff every prefix `{e k | k ≤ i}` induces a
connected subgraph of `G`. -/
theorem isSVO_iff_forall_connected_induce {n : ℕ} {e : Fin n ≃ V} :
    G.IsSVO e ↔ ∀ i : Fin n, (G.induce {v : V | ∃ k : Fin n, k ≤ i ∧ e k = v}).Connected := by
  constructor
  · intro he i; have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
    let S : Set V := {v : V | ∃ k : Fin n, k ≤ i ∧ e k = v}
    let root : S := ⟨e ⟨0, hpos⟩, ⟨⟨0, hpos⟩, Nat.zero_le _, rfl⟩⟩
    refine (G.induce S).connected_iff_exists_forall_reachable.mpr ⟨root, ?_⟩
    suffices h : ∀ (k : ℕ) (j : Fin n) (hji : j ≤ i), k = j.1 →
        (G.induce S).Reachable root ⟨e j, ⟨j, hji, rfl⟩⟩ by
      rintro ⟨v, k, hki, rfl⟩; exact h k.1 k hki rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hji hkj; by_cases hk0 : k = 0
      · obtain rfl : j = ⟨0, hpos⟩ := Fin.ext (hkj.symm.trans hk0); exact Reachable.rfl
      · obtain ⟨j', hj'j, hadj⟩ := he j (hkj ▸ Nat.pos_of_ne_zero hk0)
        exact (ih j'.1 (hkj.symm ▸ hj'j) j' (hj'j.le.trans hji) rfl).trans
          (show (G.induce S).Adj ⟨e j', _⟩ ⟨e j, _⟩ from hadj).reachable
  · intro hconn i hi; have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
    let S : Set V := {v : V | ∃ k : Fin n, k ≤ i ∧ e k = v}
    have hne : (⟨e i, ⟨i, le_rfl, rfl⟩⟩ : S) ≠ ⟨e ⟨0, hpos⟩, ⟨⟨0, hpos⟩, Nat.zero_le _, rfl⟩⟩ :=
      fun h ↦ by
        have h0 : i.1 = 0 := congrArg Fin.val (e.injective (congrArg Subtype.val h)); omega
    obtain ⟨w⟩ := (hconn i) _ _; obtain ⟨next, hadj⟩ := walk_exists_adj_of_ne hne w
    obtain ⟨j, hji, hje⟩ := next.2
    have hne_ji : j ≠ i := fun h ↦ hadj.ne (Subtype.ext (by change e i = next.1; rw [← hje, h]))
    exact ⟨j, lt_of_le_of_ne hji hne_ji,
      (show G.Adj (e i) (e j) by simpa [induce_adj, hje] using hadj).symm⟩

private def isSVOCongr {n m : ℕ} (hnm : n = m) (G : SimpleGraph V) :
    {e : Fin n ≃ V // G.IsSVO e} ≃ {e' : Fin m ≃ V // G.IsSVO e'} :=
  ⟨fun p ↦ ⟨(finCongr hnm.symm).trans p.1, fun i hi ↦
    let ⟨j, hji, hadj⟩ := p.2 (finCongr hnm.symm i) (by simpa using hi)
    ⟨finCongr hnm j, by simpa [Fin.lt_def] using hji, by simpa using hadj⟩⟩,
   fun q ↦ ⟨(finCongr hnm).trans q.1, fun i hi ↦
    let ⟨j, hji, hadj⟩ := q.2 (finCongr hnm i) (by simpa using hi)
    ⟨finCongr hnm.symm j, by simpa [Fin.lt_def] using hji, by simpa using hadj⟩⟩,
   fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩

/-- Graph isomorphisms transport successive vertex orderings. -/
def Iso.isSVOEquiv {n : ℕ} (φ : G ≃g H) :
    {e : Fin n ≃ V // G.IsSVO e} ≃ {e' : Fin n ≃ W // H.IsSVO e'} :=
  ⟨fun p ↦ ⟨p.1.trans φ.toEquiv, fun i hi ↦
    let ⟨j, hji, hadj⟩ := p.2 i hi; ⟨j, hji, φ.map_adj_iff.mpr hadj⟩⟩,
   fun q ↦ ⟨q.1.trans φ.symm.toEquiv, fun i hi ↦
    let ⟨j, hji, hadj⟩ := q.2 i hi; ⟨j, hji, φ.symm.map_adj_iff.mpr hadj⟩⟩,
   fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩

@[simp] theorem Iso.isSVOEquiv_apply {n : ℕ} (φ : G ≃g H) (p : {e : Fin n ≃ V // G.IsSVO e}) :
    (φ.isSVOEquiv p).1 = p.1.trans φ.toEquiv := rfl

/-- Number of successive vertex orderings of a finite simple graph `G`. -/
noncomputable def svoCount (G : SimpleGraph V) [Fintype V] : ℕ :=
  Nat.card {e : Fin (Fintype.card V) ≃ V // G.IsSVO e}

/-- Definitional expansion of `SimpleGraph.svoCount`. -/
lemma svoCount_def (G : SimpleGraph V) [Fintype V] :
    G.svoCount = Nat.card {e : Fin (Fintype.card V) ≃ V // G.IsSVO e} := rfl

/-- Isomorphic finite graphs have the same number of successive vertex orderings. -/
theorem Iso.svoCount_eq [Fintype V] [Fintype W] (φ : G ≃g H) : G.svoCount = H.svoCount :=
  Nat.card_congr ((isSVOCongr φ.card_eq G).trans φ.isSVOEquiv)

/-- On an empty vertex type, the unique empty ordering is vacuously an SVO, so `svoCount = 1`. -/
theorem svoCount_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) : G.svoCount = 1 := by
  have hempty : IsEmpty (Fin (Fintype.card V)) :=
    ⟨fun i ↦ Fin.elim0 (finCongr Fintype.card_eq_zero i)⟩
  have : Unique {e : Fin (Fintype.card V) ≃ V // G.IsSVO e} :=
    ⟨⟨⟨Equiv.equivOfIsEmpty _ _, fun i ↦ (hempty.false i).elim⟩⟩,
      fun p ↦ Subtype.ext (Equiv.ext fun i ↦ (hempty.false i).elim)⟩
  rw [svoCount_def]; exact Nat.card_unique

/-- Every bijection `Fin n ≃ V` is an SVO of the complete graph `completeGraph V`. -/
theorem isSVO_completeGraph {n : ℕ} (e : Fin n ≃ V) : (completeGraph V).IsSVO e := fun i hi ↦
  ⟨⟨0, Nat.zero_lt_of_lt i.isLt⟩, hi, (top_adj _ _).mpr (e.injective.ne (Fin.ne_of_lt hi))⟩

/-- Every permutation of `V` is an SVO of `completeGraph V`, so its SVO count is `(|V|)!`. -/
theorem svoCount_completeGraph (V : Type*) [Fintype V] :
    (completeGraph V).svoCount = (Fintype.card V).factorial := by
  classical
  rw [svoCount_def]
  have heq : {e : Fin (Fintype.card V) ≃ V // (completeGraph V).IsSVO e} ≃
      Equiv.Perm (Fin (Fintype.card V)) :=
    ⟨fun p ↦ p.1.trans (Fintype.equivFin V),
      fun q ↦ ⟨q.trans (Fintype.equivFin V).symm, isSVO_completeGraph _⟩,
      fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- No bijection on `n ≥ 2` elements is an SVO of the edgeless graph `⊥`. -/
theorem not_isSVO_bot_of_two_le {n : ℕ} (hn : 2 ≤ n) (e : Fin n ≃ V) :
    ¬ (⊥ : SimpleGraph V).IsSVO e := fun h ↦ by
  obtain ⟨_, _, hadj⟩ := h ⟨1, by omega⟩ Nat.zero_lt_one; exact (bot_adj _ _).mp hadj

/-- The edgeless graph `⊥` on at least `2` vertices admits no SVOs (`svoCount = 0`). -/
theorem svoCount_bot_of_two_le (V : Type*) [Fintype V] (h2 : 2 ≤ Fintype.card V) :
    (⊥ : SimpleGraph V).svoCount = 0 := by
  have : IsEmpty {e : Fin (Fintype.card V) ≃ V // (⊥ : SimpleGraph V).IsSVO e} :=
    ⟨fun ⟨e, he⟩ ↦ not_isSVO_bot_of_two_le h2 e he⟩
  rw [svoCount_def]; exact Nat.card_of_isEmpty

/-- A bijection `e : Fin n ≃ V` is a *rooted SVO* at `r : V` if it is an SVO of `G`, `0 < n`,
and `e 0 = r`. -/
def IsRootedSVO {V : Type*} {n : ℕ} (G : SimpleGraph V) (r : V) (e : Fin n ≃ V) : Prop :=
  G.IsSVO e ∧ ∃ h : 0 < n, e ⟨0, h⟩ = r

/-- Definitional expansion of `SimpleGraph.IsRootedSVO`. -/
lemma isRootedSVO_def {n : ℕ} (G : SimpleGraph V) (r : V) (e : Fin n ≃ V) :
    G.IsRootedSVO r e = (G.IsSVO e ∧ ∃ h : 0 < n, e ⟨0, h⟩ = r) := rfl

/-- Logical characterization of `SimpleGraph.IsRootedSVO`. -/
@[grind =] theorem isRootedSVO_iff {n : ℕ} {r : V} {e : Fin n ≃ V} :
    G.IsRootedSVO r e ↔ G.IsSVO e ∧ ∃ h : 0 < n, e ⟨0, h⟩ = r := Iff.rfl

/-- Underlying SVO of a rooted SVO. -/
theorem IsRootedSVO.isSVO {n : ℕ} {r : V} {e : Fin n ≃ V} (h : G.IsRootedSVO r e) :
    G.IsSVO e := h.1

/-- Strict positivity of the vertex count for a rooted SVO. -/
theorem IsRootedSVO.pos {n : ℕ} {r : V} {e : Fin n ≃ V} (h : G.IsRootedSVO r e) : 0 < n := h.2.1

/-- A rooted SVO at `r` maps index `0` to `r`. -/
theorem IsRootedSVO.apply_zero {n : ℕ} {r : V} {e : Fin n ≃ V}
    (h : G.IsRootedSVO r e) (hn : 0 < n) : e ⟨0, hn⟩ = r := h.2.2

/-- Decidability of `SimpleGraph.IsRootedSVO` when equality and `G.Adj` are decidable. -/
instance instDecidableIsRootedSVO {n : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (r : V) (e : Fin n ≃ V) : Decidable (G.IsRootedSVO r e) :=
  decidable_of_iff (G.IsSVO e ∧ if h : 0 < n then e ⟨0, h⟩ = r else False)
    (by rw [isRootedSVO_iff]; by_cases hn : 0 < n <;> simp [hn])

private def isRootedSVOCongr {n m : ℕ} (hnm : n = m) (G : SimpleGraph V) (r : V) :
    {e : Fin n ≃ V // G.IsRootedSVO r e} ≃ {e' : Fin m ≃ V // G.IsRootedSVO r e'} :=
  ⟨fun p ↦ ⟨(isSVOCongr hnm G ⟨p.1, p.2.isSVO⟩).1, ⟨(isSVOCongr hnm G ⟨p.1, p.2.isSVO⟩).2,
    hnm ▸ p.2.pos, by simpa [isSVOCongr] using p.2.apply_zero p.2.pos⟩⟩,
   fun q ↦ ⟨(isSVOCongr hnm.symm G ⟨q.1, q.2.isSVO⟩).1, ⟨(isSVOCongr hnm.symm G ⟨q.1, q.2.isSVO⟩).2,
    hnm.symm ▸ q.2.pos, by simpa [isSVOCongr] using q.2.apply_zero q.2.pos⟩⟩,
   fun _ ↦ by ext _; simp [isSVOCongr], fun _ ↦ by ext _; simp [isSVOCongr]⟩

/-- Graph isomorphisms transport rooted SVOs, mapping root `r` to `φ r`. -/
def Iso.isRootedSVOEquiv {n : ℕ} (φ : G ≃g H) (r : V) :
    {e : Fin n ≃ V // G.IsRootedSVO r e} ≃ {e' : Fin n ≃ W // H.IsRootedSVO (φ r) e'} :=
  ⟨fun p ↦ ⟨(φ.isSVOEquiv ⟨p.1, p.2.isSVO⟩).1, ⟨(φ.isSVOEquiv ⟨p.1, p.2.isSVO⟩).2, p.2.pos, by
    simpa using congrArg φ (p.2.apply_zero p.2.pos)⟩⟩,
   fun q ↦ ⟨(φ.symm.isSVOEquiv ⟨q.1, q.2.isSVO⟩).1, ⟨(φ.symm.isSVOEquiv ⟨q.1, q.2.isSVO⟩).2,
    q.2.pos, by simpa using congrArg φ.symm (q.2.apply_zero q.2.pos)⟩⟩,
   fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩

@[simp] theorem Iso.isRootedSVOEquiv_apply {n : ℕ} (φ : G ≃g H) (r : V)
    (p : {e : Fin n ≃ V // G.IsRootedSVO r e}) :
    (φ.isRootedSVOEquiv r p).1 = p.1.trans φ.toEquiv := rfl

/-- Number of rooted successive vertex orderings of `G` starting at `r`. -/
noncomputable def rootedSvoCount (G : SimpleGraph V) [Fintype V] (r : V) : ℕ :=
  Nat.card {e : Fin (Fintype.card V) ≃ V // G.IsRootedSVO r e}

/-- Definitional expansion of `SimpleGraph.rootedSvoCount`. -/
lemma rootedSvoCount_def (G : SimpleGraph V) [Fintype V] (r : V) :
    G.rootedSvoCount r = Nat.card {e : Fin (Fintype.card V) ≃ V // G.IsRootedSVO r e} := rfl

/-- Graph isomorphisms preserve rooted SVO counts. -/
theorem Iso.rootedSvoCount_eq [Fintype V] [Fintype W] (φ : G ≃g H) (r : V) :
    G.rootedSvoCount r = H.rootedSvoCount (φ r) :=
  Nat.card_congr ((isRootedSVOCongr φ.card_eq G r).trans (φ.isRootedSVOEquiv r))

/-- On any nonempty finite simple graph, `svoCount` equals `∑ r, rootedSvoCount r`. -/
theorem svoCount_eq_sum_rootedSvoCount [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.svoCount = ∑ r : V, G.rootedSvoCount r := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let equivSigma : {e : Fin (Fintype.card V) ≃ V // G.IsSVO e} ≃
      Σ r : V, {e : Fin (Fintype.card V) ≃ V // G.IsRootedSVO r e} :=
    ⟨fun p ↦ ⟨p.1 ⟨0, hpos⟩, ⟨p.1, p.2, hpos, rfl⟩⟩, fun q ↦ ⟨q.2.1, q.2.2.isSVO⟩,
      fun _ ↦ rfl, fun ⟨r, ⟨e, he⟩⟩ ↦ by
        have hr : e ⟨0, hpos⟩ = r := he.apply_zero hpos; subst hr; rfl⟩
  rw [svoCount_def, Nat.card_congr equivSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [rootedSvoCount_def, Nat.card_eq_fintype_card]

/-- On `completeGraph V`, the number of SVOs rooted at any `r : V` is `(|V| - 1)!`. -/
theorem rootedSvoCount_completeGraph [Fintype V] (r : V) :
    (completeGraph V).rootedSvoCount r = (Fintype.card V - 1).factorial := by
  classical
  have hne : Nonempty V := ⟨r⟩; have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hconst : ∀ v : V, (completeGraph V).rootedSvoCount v = (completeGraph V).rootedSvoCount r :=
    fun v ↦ by
      have heq := (Iso.completeGraph (Equiv.swap v r)).rootedSvoCount_eq v
      rwa [show (Iso.completeGraph (Equiv.swap v r)) v = r by simp [Iso.completeGraph]] at heq
  have hsum : (completeGraph V).svoCount = Fintype.card V * (completeGraph V).rootedSvoCount r := by
    rw [svoCount_eq_sum_rootedSvoCount, Finset.sum_congr rfl fun v _ ↦ hconst v,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [svoCount_completeGraph] at hsum
  exact Nat.eq_of_mul_eq_mul_left hpos (hsum.symm.trans (Nat.mul_factorial_pred hpos.ne').symm)

end SuccessiveVertexOrderings

/-! ### 2. Universal Vertex Augmentation and `st`-Numbering Bridge -/

section UniversalVertexAndSTNumbering

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Adjoin a new universal vertex `none` to `G : SimpleGraph V`. -/
def addUniversalVertex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v | some _, none => True
    | none, some _ => True | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Definitional expansion of `SimpleGraph.addUniversalVertex`. -/
lemma addUniversalVertex_def (G : SimpleGraph V) :
    addUniversalVertex G =
      { Adj := fun x y ↦ match x, y with
          | some u, some v => G.Adj u v | some _, none => True
          | none, some _ => True | none, none => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [G.adj_comm]⟩
        loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩ } := rfl

@[simp, grind =] theorem addUniversalVertex_adj_some_some (G : SimpleGraph V) (u v : V) :
    (addUniversalVertex G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem addUniversalVertex_adj_some_none (G : SimpleGraph V) (u : V) :
    (addUniversalVertex G).Adj (some u) none := trivial

@[simp] theorem addUniversalVertex_adj_none_some (G : SimpleGraph V) (u : V) :
    (addUniversalVertex G).Adj none (some u) := trivial

theorem not_addUniversalVertex_adj_none_none (G : SimpleGraph V) :
    ¬ (addUniversalVertex G).Adj none none := id

/-- Adjacency characterization for `addUniversalVertex G`. -/
theorem addUniversalVertex_adj_iff (G : SimpleGraph V) {x y : Option V} :
    (addUniversalVertex G).Adj x y ↔
      (∃ u v : V, x = some u ∧ y = some v ∧ G.Adj u v) ∨
        (x ≠ none ∧ y = none) ∨ (x = none ∧ y ≠ none) := by cases x <;> cases y <;> simp

/-- The adjoined vertex `none` is universal in `addUniversalVertex G`. -/
theorem isUniversal_addUniversalVertex_none (G : SimpleGraph V) :
    (addUniversalVertex G).IsUniversal none := fun x hx ↦ by
  cases x with | none => exact (hx rfl).elim | some u => exact addUniversalVertex_adj_none_some G u

/-- Adjoining a universal vertex always produces a connected graph. -/
theorem connected_addUniversalVertex (G : SimpleGraph V) : (addUniversalVertex G).Connected :=
  Connected.of_isUniversal (isUniversal_addUniversalVertex_none G)

/-- Decidable adjacency for `addUniversalVertex G` when `G.Adj` is decidable. -/
instance instDecidableRelAddUniversalVertexAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (addUniversalVertex G).Adj
  | some u, some v => decidable_of_iff (G.Adj u v) (addUniversalVertex_adj_some_some G u v).symm
  | some u, none => isTrue (addUniversalVertex_adj_some_none G u)
  | none, some u => isTrue (addUniversalVertex_adj_none_some G u)
  | none, none => isFalse (not_addUniversalVertex_adj_none_none G)

/-- Graph isomorphisms extend canonically across `addUniversalVertex`, fixing `none`. -/
def Iso.addUniversalVertex (φ : G ≃g H) : addUniversalVertex G ≃g addUniversalVertex H where
  toEquiv := Equiv.optionCongr φ.toEquiv
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [φ.map_adj_iff]

@[simp] theorem Iso.addUniversalVertex_none (φ : G ≃g H) : φ.addUniversalVertex none = none := rfl

@[simp] theorem Iso.addUniversalVertex_some (φ : G ≃g H) (v : V) :
    φ.addUniversalVertex (some v) = some (φ v) := rfl

@[simp] theorem Iso.addUniversalVertex_symm_none (φ : G ≃g H) :
    φ.addUniversalVertex.symm none = none := rfl

@[simp] theorem Iso.addUniversalVertex_symm_some (φ : G ≃g H) (w : W) :
    φ.addUniversalVertex.symm (some w) = some (φ.symm w) := rfl

/-- Adjoining a universal vertex preserves splitness. -/
theorem addUniversalVertex_isSplit (hG : G.IsSplit) : (addUniversalVertex G).IsSplit := by
  obtain ⟨K, I, hKI⟩ := hG
  refine isSplit_iff.mpr
    ⟨insert none (some '' K), some '' I, isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Set.disjoint_insert_left.mpr ⟨fun ⟨v, _, hv⟩ ↦ Option.some_ne_none v hv,
      Set.disjoint_image_of_injective (Option.some_injective V) hKI.disjoint⟩
  · ext x; cases x with | none => simp | some v => simp [hKI.mem_or_mem v]
  · intro x hx y hy hne; rcases hx with rfl | ⟨u, huK, rfl⟩ <;> rcases hy with rfl | ⟨v, hvK, rfl⟩
    · exact (hne rfl).elim
    · exact addUniversalVertex_adj_none_some G v
    · exact addUniversalVertex_adj_some_none G u
    · exact (addUniversalVertex_adj_some_some G u v).mpr
        (hKI.isClique huK hvK fun huv ↦ hne (congrArg some huv))
  · rintro _ ⟨u, huI, rfl⟩ _ ⟨v, hvI, rfl⟩ hne hadj
    exact hKI.isIndepSet huI hvI (fun huv ↦ hne (congrArg some huv))
      ((addUniversalVertex_adj_some_some G u v).mp hadj)

/-- `addUniversalVertex G` is split if and only if `G` is split. -/
theorem isSplit_addUniversalVertex_iff : (addUniversalVertex G).IsSplit ↔ G.IsSplit :=
  ⟨fun h ↦ Embedding.isSplit ⟨⟨some, Option.some_injective V⟩, by simp⟩ h,
    addUniversalVertex_isSplit⟩

/-- Subtype equivalence for `G.STNumbering s t`. -/
def stNumberingEquivSubtype (G : SimpleGraph V) [Fintype V] (s t : V) :
    G.STNumbering s t ≃
      {e : V ≃ Fin (Fintype.card V) //
        (e s).val = 0 ∧ (e t).val + 1 = Fintype.card V ∧
          (∀ ⦃v⦄, v ≠ s → v ≠ t → ∃ u, G.Adj u v ∧ e u < e v) ∧
          (∀ ⦃v⦄, v ≠ s → v ≠ t → ∃ w, G.Adj v w ∧ e v < e w)} where
  toFun n := ⟨n.numbering, n.source_first, n.sink_last, n.lower_neighbor, n.higher_neighbor⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := STNumbering.ext fun _ ↦ rfl
  right_inv _ := rfl

/-- The type of `st`-numberings of a finite graph is finite. -/
instance instFiniteSTNumbering (G : SimpleGraph V) [Fintype V] (s t : V) :
    Finite (G.STNumbering s t) := Finite.of_equiv _ (stNumberingEquivSubtype G s t).symm

/-- Number of `st`-numberings of a finite graph `G` with source `s` and sink `t`. -/
noncomputable def stNumberingCount (G : SimpleGraph V) [Fintype V] (s t : V) : ℕ :=
  Nat.card (G.STNumbering s t)

/-- Definitional expansion of `SimpleGraph.stNumberingCount`. -/
lemma stNumberingCount_def (G : SimpleGraph V) [Fintype V] (s t : V) :
    G.stNumberingCount s t = Nat.card (G.STNumbering s t) := rfl

/-- Graph isomorphisms preserve `st`-numbering counts. -/
theorem Iso.stNumberingCount_eq [Fintype V] [Fintype W] (φ : G ≃g H) (s t : V) :
    G.stNumberingCount s t = H.stNumberingCount (φ s) (φ t) :=
  Nat.card_congr (φ.stNumberingEquiv s t)

/-- **Universal-vertex `st`-numbering / SVO bijection**: unconditionally for every finite simple
graph `G` and every vertex `r : V`, `STNumbering`s of `addUniversalVertex G` from `some r` to
`none` biject with rooted SVOs of `G` starting at `r`. -/
def stNumberingAddUniversalVertexEquiv (G : SimpleGraph V) [Fintype V] (r : V) :
    (addUniversalVertex G).STNumbering (some r) none ≃
      {e : Fin (Fintype.card V) ≃ V // G.IsRootedSVO r e} where
  toFun n :=
    have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    have hsink : (n.numbering none).val = Fintype.card V := by have := n.sink_last; omega
    have hval_lt (v : V) : (n.numbering (some v)).val < Fintype.card V := by
      have hne := n.numbering.injective.ne (Option.some_ne_none v)
      have hlt := (n.numbering (some v)).isLt
      have : (n.numbering (some v)).val ≠ Fintype.card V :=
        fun h ↦ hne (Fin.ext (h.trans hsink.symm))
      omega
    have hlt (i : Fin (Fintype.card V)) : i.1 < Fintype.card (Option V) := by omega
    have hsome (i : Fin (Fintype.card V)) : (n.numbering.symm ⟨i.1, hlt i⟩).isSome = true := by
      cases h : n.numbering.symm ⟨i.1, hlt i⟩ with
      | some _ => rfl
      | none => have : (n.numbering none).val = i.1 :=
                  congrArg Fin.val (by simpa using (congrArg n.numbering h).symm); omega
    have hget_val (i : Fin (Fintype.card V)) :
        (n.numbering (some ((n.numbering.symm ⟨i.1, hlt i⟩).get (hsome i)))).val = i.1 := by
      have h2 := n.numbering.apply_symm_apply ⟨i.1, hlt i⟩
      rw [← Option.some_get (hsome i)] at h2; exact congrArg Fin.val h2
    let e : Fin (Fintype.card V) ≃ V :=
      { toFun i := (n.numbering.symm ⟨i.1, hlt i⟩).get (hsome i)
        invFun v := ⟨(n.numbering (some v)).val, hval_lt v⟩
        left_inv i := Fin.ext (hget_val i)
        right_inv v := Option.some_injective V <| by
          rw [Option.some_get]; exact n.numbering.symm_apply_apply (some v) }
    ⟨e, by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      have hroot : e ⟨0, hpos⟩ = r := Option.some_injective V <| by
        change some ((n.numbering.symm ⟨0, hlt ⟨0, hpos⟩⟩).get _) = some r
        rw [Option.some_get, show (⟨0, hlt ⟨0, hpos⟩⟩ : Fin (Fintype.card (Option V))) =
          n.numbering (some r) from Fin.ext n.source_first.symm, n.numbering.symm_apply_apply]
      refine ⟨fun i hi ↦ ?_, hpos, hroot⟩
      have hne_r : some (e i) ≠ some r := fun h ↦ by
        have h0 : i.1 = 0 :=
          congrArg Fin.val (e.injective ((Option.some_injective V h).trans hroot.symm))
        omega
      obtain ⟨u', hadj', hlt'⟩ := n.lower_neighbor hne_r (Option.some_ne_none (e i))
      cases u' with
      | none =>
        have : (n.numbering none).val < (n.numbering (some (e i))).val := hlt'
        have := hval_lt (e i); omega
      | some u =>
        let j : Fin (Fintype.card V) := ⟨(n.numbering (some u)).val, hval_lt u⟩
        have hej : e j = u := Option.some_injective V <| by
          change some ((n.numbering.symm ⟨(n.numbering (some u)).val, hlt j⟩).get _) = some u
          rw [Option.some_get, show (⟨(n.numbering (some u)).val, hlt j⟩ :
            Fin (Fintype.card (Option V))) = n.numbering (some u) from Fin.ext rfl,
            n.numbering.symm_apply_apply]
        have hnum_ei : (n.numbering (some (e i))).val = i.1 := hget_val i
        rw [Fin.lt_def, hnum_ei] at hlt'
        exact ⟨j, hlt', by simpa [hej] using (addUniversalVertex_adj_some_some G u (e i)).mp hadj'⟩⟩
  invFun p :=
    let e := p.1
    let num : Option V ≃ Fin (Fintype.card (Option V)) :=
      ((Equiv.optionCongr e.symm).trans finSuccEquivLast.symm).trans
        (finCongr Fintype.card_option.symm)
    have hnum_some (v : V) : (num (some v)).val = (e.symm v).val := by
      change (Fin.cast Fintype.card_option.symm (finSuccEquivLast.symm (some (e.symm v)))).val = _
      rw [finSuccEquivLast_symm_some, Fin.val_cast, Fin.val_castSucc]
    have hnum_none : (num none).val = Fintype.card V := by
      change (Fin.cast Fintype.card_option.symm (finSuccEquivLast.symm none)).val = _
      rw [finSuccEquivLast_symm_none, Fin.val_cast, Fin.val_last]
    { numbering := num
      source_first := by rw [hnum_some r, e.symm_apply_eq.mpr (p.2.apply_zero p.2.pos).symm]
      sink_last := by rw [hnum_none, Fintype.card_option]
      lower_neighbor x hxr hxn := by
        cases x with
        | none => exact (hxn rfl).elim
        | some v =>
          let i := e.symm v
          have hi0 : 0 < i.1 := by
            by_contra h0; exact hxr (congrArg some (((e.apply_symm_apply v).symm.trans
              (congrArg e (Fin.ext (show i.1 = 0 by omega)))).trans (p.2.apply_zero p.2.pos)))
          obtain ⟨j, hji, hadj⟩ := p.2.isSVO i hi0
          exact ⟨some (e j), (addUniversalVertex_adj_some_some G (e j) v).mpr
            ((e.apply_symm_apply v) ▸ hadj), by
            rw [Fin.lt_def, hnum_some (e j), hnum_some v, e.symm_apply_apply]; exact hji⟩
      higher_neighbor x _ hxn := by
        cases x with
        | none => exact (hxn rfl).elim
        | some v => exact ⟨none, addUniversalVertex_adj_some_none G v, by
            rw [Fin.lt_def, hnum_some v, hnum_none]; exact (e.symm v).isLt⟩ }
  left_inv n := STNumbering.ext_val fun x ↦ by
    have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    have hsink : (n.numbering none).val = Fintype.card V := by have := n.sink_last; omega
    cases x with
    | none =>
      change (Fin.cast hcard.symm (finSuccEquivLast.symm none)).val = _
      rw [finSuccEquivLast_symm_none, Fin.val_cast, Fin.val_last, hsink]
    | some v =>
      have hne := n.numbering.injective.ne (Option.some_ne_none v)
      have : (n.numbering (some v)).val < Fintype.card V := by
        have := (n.numbering (some v)).isLt
        have : (n.numbering (some v)).val ≠ Fintype.card V :=
          fun h ↦ hne (Fin.ext (h.trans hsink.symm))
        omega
      change (Fin.cast hcard.symm (finSuccEquivLast.symm
        (some ⟨(n.numbering (some v)).val, this⟩))).val = _
      rw [finSuccEquivLast_symm_some, Fin.val_cast, Fin.val_castSucc]
  right_inv p := Subtype.ext <| Equiv.ext fun i ↦ Option.some_injective V <| by
    have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    erw [Option.some_get, Equiv.symm_apply_eq]; apply Fin.ext
    change i.1 = (Fin.cast hcard.symm (finSuccEquivLast.symm (some (p.1.symm (p.1 i))))).val
    rw [finSuccEquivLast_symm_some, Fin.val_cast, Fin.val_castSucc, p.1.symm_apply_apply]

/-- For every finite simple graph `G` and root `r : V`, the `st`-numbering count of
`addUniversalVertex G` between `some r` and `none` equals `G.rootedSvoCount r`. -/
theorem stNumberingCount_addUniversalVertex_eq_rootedSvoCount (G : SimpleGraph V) [Fintype V]
    (r : V) : (addUniversalVertex G).stNumberingCount (some r) none = G.rootedSvoCount r :=
  Nat.card_congr (stNumberingAddUniversalVertexEquiv G r)

end UniversalVertexAndSTNumbering

/-! ### 3. Edge Shellings and the Line-Graph Bridge -/

section EdgeShellings

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A bijection `e : Fin m ≃ G.edgeSet` is an *edge shelling* of `G` if every edge after position
`0` shares at least one endpoint with an earlier edge. -/
def IsShelling {V : Type*} {m : ℕ} (G : SimpleGraph V) (e : Fin m ≃ G.edgeSet) : Prop :=
  ∀ i : Fin m, 0 < i.1 → ∃ j : Fin m, j < i ∧ ((e j : Sym2 V) ∩ (e i : Sym2 V) : Set V).Nonempty

/-- Definitional expansion of `SimpleGraph.IsShelling`. -/
lemma isShelling_def {m : ℕ} (G : SimpleGraph V) (e : Fin m ≃ G.edgeSet) :
    G.IsShelling e = ∀ i : Fin m, 0 < i.1 →
      ∃ j : Fin m, j < i ∧ ((e j : Sym2 V) ∩ (e i : Sym2 V) : Set V).Nonempty := rfl

/-- Logical characterization of `SimpleGraph.IsShelling`. -/
@[grind =] theorem isShelling_iff {m : ℕ} {e : Fin m ≃ G.edgeSet} :
    G.IsShelling e ↔ ∀ i : Fin m, 0 < i.1 →
      ∃ j : Fin m, j < i ∧ ((e j : Sym2 V) ∩ (e i : Sym2 V) : Set V).Nonempty := Iff.rfl

/-- Explicit vertex-witness characterization of `SimpleGraph.IsShelling`. -/
theorem isShelling_iff_exists {m : ℕ} {e : Fin m ≃ G.edgeSet} :
    G.IsShelling e ↔ ∀ i : Fin m, 0 < i.1 →
      ∃ j : Fin m, j < i ∧ ∃ v : V, v ∈ (e j : Sym2 V) ∧ v ∈ (e i : Sym2 V) := Iff.rfl

/-- An edge bijection `e : Fin m ≃ G.edgeSet` is a shelling of `G` iff it is an SVO of
`G.lineGraph`. -/
theorem isShelling_iff_isSVO_lineGraph {m : ℕ} {e : Fin m ≃ G.edgeSet} :
    G.IsShelling e ↔ G.lineGraph.IsSVO e :=
  ⟨fun he i hi ↦ let ⟨j, hji, v, hvj, hvi⟩ := he i hi
    ⟨j, hji, lineGraph_adj_iff_exists.mpr ⟨e.injective.ne (Fin.ne_of_lt hji), v, hvj, hvi⟩⟩,
   fun he i hi ↦ let ⟨j, hji, hadj⟩ := he i hi; ⟨j, hji, (lineGraph_adj_iff_exists.mp hadj).2⟩⟩

/-- Decidability of `SimpleGraph.IsShelling` when vertex equality is decidable. -/
instance instDecidableIsShelling {m : ℕ} (G : SimpleGraph V) [DecidableEq V]
    (e : Fin m ≃ G.edgeSet) : Decidable (G.IsShelling e) :=
  decidable_of_iff (∀ i : Fin m, 0 < i.1 →
      ∃ j : Fin m, j < i ∧ ((e j : Sym2 V).toFinset ∩ (e i : Sym2 V).toFinset).Nonempty)
    (by rw [isShelling_iff_exists]; simp only [Finset.Nonempty, Finset.mem_inter,
      Sym2.mem_toFinset])

/-- Graph isomorphisms transport edge shellings. -/
def Iso.isShellingEquiv {m : ℕ} (φ : G ≃g H) :
    {e : Fin m ≃ G.edgeSet // G.IsShelling e} ≃ {e' : Fin m ≃ H.edgeSet // H.IsShelling e'} :=
  (Equiv.subtypeEquivRight fun _ ↦ G.isShelling_iff_isSVO_lineGraph).trans
    (φ.lineGraph.isSVOEquiv.trans (Equiv.subtypeEquivRight fun _ ↦
      H.isShelling_iff_isSVO_lineGraph.symm))

@[simp] theorem Iso.isShellingEquiv_apply {m : ℕ} (φ : G ≃g H)
    (p : {e : Fin m ≃ G.edgeSet // G.IsShelling e}) :
    (φ.isShellingEquiv p).1 = p.1.trans φ.lineGraph.toEquiv := rfl

/-- Number of edge shellings of a graph `G` with finite edge set. -/
noncomputable def shellingCount (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  Nat.card {e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet // G.IsShelling e}

/-- Definitional expansion of `SimpleGraph.shellingCount`. -/
lemma shellingCount_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.shellingCount = Nat.card {e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet // G.IsShelling e} :=
  rfl

/-- The shelling count of `G` equals the SVO count of its line graph `G.lineGraph`. -/
theorem shellingCount_eq_svoCount_lineGraph (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.shellingCount = G.lineGraph.svoCount :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ G.isShelling_iff_isSVO_lineGraph)

/-- Isomorphic graphs with finite edge sets have equal shelling counts. -/
theorem Iso.shellingCount_eq [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) :
    G.shellingCount = H.shellingCount := by
  rw [shellingCount_eq_svoCount_lineGraph, shellingCount_eq_svoCount_lineGraph]
  exact φ.lineGraph.svoCount_eq

/-- A bijection `e : Fin m ≃ G.edgeSet` is a *rooted edge shelling* at `r : V` if it is a
shelling of `G`, `0 < m`, and its first edge `e 0` is incident to `r`. -/
def IsRootedShelling {V : Type*} {m : ℕ} (G : SimpleGraph V) (r : V)
    (e : Fin m ≃ G.edgeSet) : Prop :=
  G.IsShelling e ∧ ∃ h : 0 < m, r ∈ ((e ⟨0, h⟩ : G.edgeSet) : Sym2 V)

/-- Definitional expansion of `SimpleGraph.IsRootedShelling`. -/
lemma isRootedShelling_def {m : ℕ} (G : SimpleGraph V) (r : V) (e : Fin m ≃ G.edgeSet) :
    G.IsRootedShelling r e =
      (G.IsShelling e ∧ ∃ h : 0 < m, r ∈ ((e ⟨0, h⟩ : G.edgeSet) : Sym2 V)) := rfl

/-- Logical characterization of `SimpleGraph.IsRootedShelling`. -/
@[grind =] theorem isRootedShelling_iff {m : ℕ} {r : V} {e : Fin m ≃ G.edgeSet} :
    G.IsRootedShelling r e ↔
      G.IsShelling e ∧ ∃ h : 0 < m, r ∈ ((e ⟨0, h⟩ : G.edgeSet) : Sym2 V) := Iff.rfl

/-- Underlying shelling of a rooted shelling. -/
theorem IsRootedShelling.isShelling {m : ℕ} {r : V} {e : Fin m ≃ G.edgeSet}
    (h : G.IsRootedShelling r e) : G.IsShelling e := h.1

/-- Strict positivity of the edge count for a rooted shelling. -/
theorem IsRootedShelling.pos {m : ℕ} {r : V} {e : Fin m ≃ G.edgeSet}
    (h : G.IsRootedShelling r e) : 0 < m := h.2.1

/-- The first edge of a rooted shelling at `r` contains `r`. -/
@[simp] theorem IsRootedShelling.mem_apply_zero {m : ℕ} {r : V} {e : Fin m ≃ G.edgeSet}
    (h : G.IsRootedShelling r e) (hm : 0 < m) : r ∈ ((e ⟨0, hm⟩ : G.edgeSet) : Sym2 V) := h.2.2

/-- Decidability of `SimpleGraph.IsRootedShelling` when vertex equality is decidable. -/
instance instDecidableIsRootedShelling {m : ℕ} (G : SimpleGraph V) [DecidableEq V]
    (r : V) (e : Fin m ≃ G.edgeSet) : Decidable (G.IsRootedShelling r e) :=
  decidable_of_iff
    (G.IsShelling e ∧ if h : 0 < m then r ∈ ((e ⟨0, h⟩ : G.edgeSet) : Sym2 V) else False)
    (by rw [isRootedShelling_iff]; by_cases hm : 0 < m <;> simp [hm])

/-- Graph isomorphisms transport rooted edge shellings, mapping root `r` to `φ r`. -/
def Iso.isRootedShellingEquiv {m : ℕ} (φ : G ≃g H) (r : V) :
    {e : Fin m ≃ G.edgeSet // G.IsRootedShelling r e} ≃
      {e' : Fin m ≃ H.edgeSet // H.IsRootedShelling (φ r) e'} where
  toFun p := ⟨(φ.isShellingEquiv ⟨p.1, p.2.isShelling⟩).1,
    ⟨(φ.isShellingEquiv ⟨p.1, p.2.isShelling⟩).2, p.2.pos,
      Sym2.mem_map.mpr ⟨r, p.2.mem_apply_zero p.2.pos, rfl⟩⟩⟩
  invFun q := ⟨(φ.symm.isShellingEquiv ⟨q.1, q.2.isShelling⟩).1,
    ⟨(φ.symm.isShellingEquiv ⟨q.1, q.2.isShelling⟩).2, q.2.pos,
      Sym2.mem_map.mpr ⟨φ r, q.2.mem_apply_zero q.2.pos, φ.symm_apply_apply r⟩⟩⟩
  left_inv p := Subtype.ext <| Equiv.ext fun i ↦ Subtype.ext <| by
    change Sym2.map φ.symm (Sym2.map φ (p.1 i : Sym2 V)) = _; simp [Sym2.map_map]
  right_inv q := Subtype.ext <| Equiv.ext fun i ↦ Subtype.ext <| by
    change Sym2.map φ (Sym2.map φ.symm (q.1 i : Sym2 W)) = _; simp [Sym2.map_map]

@[simp] theorem Iso.isRootedShellingEquiv_apply {m : ℕ} (φ : G ≃g H) (r : V)
    (p : {e : Fin m ≃ G.edgeSet // G.IsRootedShelling r e}) :
    (φ.isRootedShellingEquiv r p).1 = p.1.trans φ.lineGraph.toEquiv := rfl

/-- Number of rooted edge shellings of `G` whose first edge is incident to `r`. -/
noncomputable def rootedShellingCount (G : SimpleGraph V) [Fintype G.edgeSet] (r : V) : ℕ :=
  Nat.card {e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet // G.IsRootedShelling r e}

/-- Definitional expansion of `SimpleGraph.rootedShellingCount`. -/
lemma rootedShellingCount_def (G : SimpleGraph V) [Fintype G.edgeSet] (r : V) :
    G.rootedShellingCount r =
      Nat.card {e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet // G.IsRootedShelling r e} := rfl

private def isRootedShellingCongr {m₁ m₂ : ℕ} (hm : m₁ = m₂) (G : SimpleGraph V) (r : V) :
    {e : Fin m₁ ≃ G.edgeSet // G.IsRootedShelling r e} ≃
      {e' : Fin m₂ ≃ G.edgeSet // G.IsRootedShelling r e'} :=
  ⟨fun p ↦ ⟨(finCongr hm.symm).trans p.1,
    ⟨fun i hi ↦ let ⟨j, hji, hne⟩ := p.2.isShelling (finCongr hm.symm i) (by simpa using hi)
      ⟨finCongr hm j, by simpa [Fin.lt_def] using hji, by simpa using hne⟩,
      hm ▸ p.2.pos, by simpa using p.2.mem_apply_zero p.2.pos⟩⟩,
   fun q ↦ ⟨(finCongr hm).trans q.1,
    ⟨fun i hi ↦ let ⟨j, hji, hne⟩ := q.2.isShelling (finCongr hm i) (by simpa using hi)
      ⟨finCongr hm.symm j, by simpa [Fin.lt_def] using hji, by simpa using hne⟩,
      hm.symm ▸ q.2.pos, by simpa using q.2.mem_apply_zero q.2.pos⟩⟩,
   fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩

/-- Graph isomorphisms preserve rooted edge-shelling counts. -/
theorem Iso.rootedShellingCount_eq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (φ : G ≃g H) (r : V) : G.rootedShellingCount r = H.rootedShellingCount (φ r) :=
  Nat.card_congr ((isRootedShellingCongr (Fintype.card_congr φ.mapEdgeSet) G r).trans
    (φ.isRootedShellingEquiv r))

/-- An isolated vertex admits no rooted edge shellings (`rootedShellingCount r = 0`). -/
theorem rootedShellingCount_eq_zero_of_isIsolated [Fintype G.edgeSet] {r : V}
    (hr : G.IsIsolated r) : G.rootedShellingCount r = 0 := by
  have : IsEmpty {e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet // G.IsRootedShelling r e} :=
    ⟨fun ⟨e, he⟩ ↦ by
      have hmem := he.mem_apply_zero he.pos; rcases h0 : e ⟨0, he.pos⟩ with ⟨z, hz⟩
      rw [h0] at hmem; induction z using Sym2.ind with | _ u v =>
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> [exact hr v hz; exact hr u hz.symm]⟩
  rw [rootedShellingCount_def]; exact Nat.card_of_isEmpty

/-- A vertex of degree `0` in a finite graph admits no rooted edge shellings. -/
theorem rootedShellingCount_eq_zero_of_degree_eq_zero [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] {r : V} (hr : G.degree r = 0) : G.rootedShellingCount r = 0 :=
  rootedShellingCount_eq_zero_of_isIsolated ((G.degree_eq_zero r).mp hr)

end EdgeShellings

/-! ### 4. Hammer–Simeone Degree-Sequence Characterization of Split Graphs -/

section HammerSimeone

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every finite simple graph admits an ordering `σ : Fin |V| ≃ V` with antitone degrees. -/
theorem exists_equiv_fin_antitone_degree [Fintype V] [DecidableRel G.Adj] :
    ∃ σ : Fin (Fintype.card V) ≃ V, Antitone (fun i ↦ G.degree (σ i)) :=
  let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  ⟨(Tuple.sortDesc (fun i ↦ G.degree (e0 i))).trans e0,
    Tuple.antitone_sortDesc (fun i ↦ G.degree (e0 i))⟩

/-- Canonical non-increasing degree sequence of a finite simple graph `G`. -/
def sortedDegrees (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≥ ·)

/-- Definitional expansion of `SimpleGraph.sortedDegrees`. -/
lemma sortedDegrees_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.sortedDegrees = (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≥ ·) := rfl

/-- Length of `G.sortedDegrees` equals `Fintype.card V`. -/
@[simp] theorem length_sortedDegrees (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.sortedDegrees.length = Fintype.card V := by simp [sortedDegrees_def]

/-- `G.sortedDegrees` is sorted in non-increasing order (`List.SortedGE`). -/
theorem sortedGE_sortedDegrees (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.sortedDegrees.SortedGE := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ (· ≥ ·))

/-- For any antitone degree bijection `σ`, `G.sortedDegrees` equals
`List.ofFn (fun i ↦ G.degree (σ i))`. -/
theorem sortedDegrees_eq_ofFn [Fintype V] [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ G.degree (σ i))) :
    G.sortedDegrees = List.ofFn (fun i ↦ G.degree (σ i)) := by
  have hperm : List.Perm G.sortedDegrees (List.ofFn fun i ↦ G.degree (σ i)) := by
    rw [← Multiset.coe_eq_coe, sortedDegrees_def, Multiset.sort_eq,
      show (↑(List.ofFn fun i ↦ G.degree (σ i)) : Multiset ℕ) =
          (↑(List.ofFn σ) : Multiset V).map fun v ↦ G.degree v by
        rw [Multiset.map_coe, List.map_ofFn]; rfl]
    congr 1
    exact (Multiset.Nodup.ext Finset.univ.nodup
      (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr σ.injective))).mpr
      fun v ↦ by simp [List.mem_ofFn, σ.surjective v]
  exact hperm.eq_of_sortedGE (sortedGE_sortedDegrees G) (List.sortedGE_ofFn_iff.mpr hσ)

/-- Isomorphic finite graphs have identical sorted degree sequences. -/
theorem Iso.sortedDegrees_eq [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : G.sortedDegrees = H.sortedDegrees := by
  rw [sortedDegrees_def, sortedDegrees_def]; congr 1
  have hmap : Finset.univ.val.map φ.toEquiv = (Finset.univ : Finset W).val := by
    have := congrArg Finset.val (Finset.map_univ_equiv φ.toEquiv); rwa [Finset.map_val] at this
  rw [← hmap, Multiset.map_map]; exact Multiset.map_congr rfl fun v _ ↦ by simp [φ.degree_eq v]

/-- Canonical Hammer–Simeone pivot `m = #{i : Fin |V| | i ≤ dᵢ}` defined from `G.sortedDegrees`. -/
def splitPivot (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  #((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ i.1 ≤ G.sortedDegrees.getD i.1 0)

/-- Definitional expansion of `SimpleGraph.splitPivot`. -/
lemma splitPivot_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.splitPivot = #((Finset.univ : Finset (Fin (Fintype.card V))).filter
      fun i ↦ i.1 ≤ G.sortedDegrees.getD i.1 0) := rfl

/-- `G.splitPivot ≤ Fintype.card V`. -/
theorem splitPivot_le_card (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.splitPivot ≤ Fintype.card V := (Finset.card_filter_le _ _).trans (by simp)

/-- For every antitone degree bijection `σ`, `G.splitPivot = #{i | i.1 ≤ G.degree (σ i)}`. -/
theorem splitPivot_eq_card_filter_of_antitone [Fintype V] [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ G.degree (σ i))) :
    G.splitPivot = #{i : Fin (Fintype.card V) | i.1 ≤ G.degree (σ i)} := by
  rw [splitPivot_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sortedDegrees_eq_ofFn hσ]; simp

/-- Isomorphic finite graphs have equal `splitPivot`. -/
theorem Iso.splitPivot_eq [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : G.splitPivot = H.splitPivot := by
  rw [splitPivot_def, splitPivot_def, φ.sortedDegrees_eq]
  exact Finset.card_bij (fun i _ ↦ finCongr φ.card_eq i)
    (fun _ hi ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply,
      Fin.val_cast] using hi)
    (fun _ _ _ _ h ↦ (finCongr φ.card_eq).injective h)
    (fun j hj ↦ ⟨(finCongr φ.card_eq).symm j, by simpa only [Finset.mem_filter, Finset.mem_univ,
      true_and, finCongr_symm, finCongr_apply, Fin.val_cast] using hj, by simp⟩)

private lemma card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < m) = m :=
  (Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range m)

private lemma card_filter_le_fin {n k : ℕ} (hk : k < n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 ≤ k) = k + 1 :=
  (by congr 2; ext; omega : #(Finset.univ.filter fun i : Fin n ↦ i.1 ≤ k) =
      #(Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1)).trans
    (card_filter_lt_fin (Nat.succ_le_of_lt hk))

private lemma filter_le_antitone_eq_lt {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ d i) =
      Finset.univ.filter fun i : Fin n ↦ i.1 < #{i : Fin n | i.1 ≤ d i} := by
  set S := Finset.univ.filter fun i : Fin n ↦ i.1 ≤ d i
  have hdown : ∀ ⦃i j : Fin n⦄, i ∈ S → j ≤ i → j ∈ S := fun _ _ hi hji ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hji (le_trans hi (hd hji))
  ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · intro hi; have := (card_filter_le_fin i.isLt).symm.le.trans (Finset.card_le_card fun _ hj ↦
      hdown (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) (Finset.mem_filter.mp hj).2)
    change i.1 < #S; omega
  · intro hi; by_contra hiS
    have := (Finset.card_le_card (fun _ hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hij; exact hiS (Finset.mem_filter.mp (hdown hj (le_of_not_gt hij))).2 :
        S ⊆ Finset.univ.filter fun j : Fin n ↦ j.1 < i.1)).trans (card_filter_lt_fin i.isLt.le).le
    change i.1 < #S at hi; omega

private lemma degree_eq_split_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : Finset V) (u : V) :
    G.degree u = #(K.filter (G.Adj u)) + #((Finset.univ \ K).filter (G.Adj u)) := by
  have hdisj : Disjoint (K.filter (G.Adj u)) ((Finset.univ \ K).filter (G.Adj u)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    Finset.union_sdiff_of_subset (Finset.subset_univ K),
    ← show G.neighborFinset u = Finset.univ.filter (G.Adj u) by ext; simp [G.mem_neighborFinset],
    G.card_neighborFinset_eq_degree]

private lemma partition_degree_sum_identity [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : Finset V) :
    let I := Finset.univ \ K
    ∑ v ∈ K, G.degree v + ∑ w ∈ I, #(I.filter (G.Adj w)) =
      ∑ v ∈ K, #(K.filter (G.Adj v)) + ∑ w ∈ I, G.degree w := by
  intro I
  have hbip : ∑ v ∈ K, #(I.filter (G.Adj v)) = ∑ w ∈ I, #(K.filter (G.Adj w)) := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]
  have hK : ∑ v ∈ K, G.degree v =
      ∑ v ∈ K, #(K.filter (G.Adj v)) + ∑ v ∈ K, #(I.filter (G.Adj v)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ degree_eq_split_sum K _
  have hI : ∑ w ∈ I, G.degree w =
      ∑ w ∈ I, #(K.filter (G.Adj w)) + ∑ w ∈ I, #(I.filter (G.Adj w)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ degree_eq_split_sum K _
  rw [hK, hI, hbip]; omega

private lemma deg_in_clique_sub {K : Finset V} [DecidableRel G.Adj] [DecidableEq V] {v : V} :
    K.filter (G.Adj v) ⊆ K.erase v := fun _ hw ↦
  let ⟨hwK, hvw⟩ := Finset.mem_filter.mp hw; Finset.mem_erase.mpr ⟨hvw.ne', hwK⟩

private lemma sum_internal_clique_eq_iff [DecidableRel G.Adj] (K : Finset V) :
    ∑ v ∈ K, #(K.filter (G.Adj v)) = #K * (#K - 1) ↔ G.IsClique (K : Set V) := by
  classical
  have hle : ∀ v ∈ K, #(K.filter (G.Adj v)) ≤ #K - 1 := fun v hv ↦
    (Finset.card_le_card deg_in_clique_sub).trans (Finset.card_erase_of_mem hv).le
  rw [← show ∑ _v ∈ K, (#K - 1) = #K * (#K - 1) by simp, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h v hv w hw hne ↦ ?_, fun hcl v hv ↦ ?_⟩
  · have heq := Finset.eq_of_subset_of_card_le deg_in_clique_sub
      (by rw [Finset.card_erase_of_mem hv]; exact (h v hv).ge)
    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, hw⟩)).2
  · rw [show K.filter (G.Adj v) = K.erase v by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.2.ne', h.1⟩, fun h ↦ ⟨h.2, hcl hv h.2 h.1.symm⟩⟩,
      Finset.card_erase_of_mem hv]

private lemma sum_internal_indep_eq_zero_iff [DecidableRel G.Adj] (I : Finset V) :
    ∑ w ∈ I, #(I.filter (G.Adj w)) = 0 ↔ G.IsIndepSet (I : Set V) := by
  rw [Finset.sum_eq_zero_iff]
  exact ⟨fun h u hu v hv _ hadj ↦ Finset.notMem_empty v
      (Finset.card_eq_zero.mp (h u hu) ▸ Finset.mem_filter.mpr ⟨hv, hadj⟩),
    fun hind u hu ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      let ⟨hvI, hadj⟩ := Finset.mem_filter.mp hv; hind hu hvI hadj.ne hadj)⟩

private lemma clique_degree_ge [Fintype V] [DecidableRel G.Adj] {K : Finset V}
    (hK : G.IsClique (K : Set V)) {v : V} (hv : v ∈ K) : #K - 1 ≤ G.degree v := by
  classical
  have hle := Finset.card_le_card (fun w hw ↦ let ⟨hne, hwK⟩ := Finset.mem_erase.mp hw
    (G.mem_neighborFinset v w).mpr (hK hv hwK hne.symm) : K.erase v ⊆ G.neighborFinset v)
  rwa [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree] at hle

private lemma indep_neighborFinset_subset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Finset V} (hI : G.IsIndepSet ((Finset.univ \ K : Finset V) : Set V))
    {w : V} (hw : w ∈ Finset.univ \ K) : G.neighborFinset w ⊆ K := fun v hv ↦ by
  by_contra hvK; have hadj := (G.mem_neighborFinset w v).mp hv
  exact hI hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩) hadj.ne hadj

private lemma sum_partition_eq_prefix_of_antitone [Fintype V] [DecidableEq V] {f : V → ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ f (σ i))) (K : Finset V)
    (hdom : ∀ v ∈ K, ∀ w ∈ Finset.univ \ K, f w ≤ f v) :
    ∑ v ∈ K, f v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < #K), f (σ i) := by
  let Aidx := (Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ i.1 < #K
  let A := Aidx.image σ
  have hcardA : #A = #K := (Finset.card_image_of_injective _ σ.injective).trans
    (card_filter_lt_fin (Finset.card_le_univ K))
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
  change ∑ v ∈ K, f v = ∑ u ∈ A, f u; let K1 := K \ A; let A1 := A \ K
  have hcard_eq : #K1 = #A1 := by
    have hk := Finset.card_sdiff_add_card_inter K A; have ha := Finset.card_sdiff_add_card_inter A K
    rw [Finset.inter_comm A K, hcardA] at ha
    change #K1 + #(K ∩ A) = #K at hk; change #A1 + #(K ∩ A) = #K at ha; omega
  by_cases hne : K1 = ∅
  · rw [Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hne)
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp
        (by rw [← hcard_eq, hne, Finset.card_empty])))]
  · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr ⟨v0, hv0⟩)
    have hconst : ∀ v ∈ K1, ∀ u ∈ A1, f v = f u := fun v hv u hu ↦ by
      obtain ⟨hvK, hvA⟩ := Finset.mem_sdiff.mp hv; obtain ⟨huA, huK⟩ := Finset.mem_sdiff.mp hu
      have hiu : (σ.symm u).1 < #K := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huA
        simpa [Aidx] using (Finset.mem_filter.mp hi).2
      have hiv : #K ≤ (σ.symm v).1 := by
        by_contra hlt; exact hvA (Finset.mem_image.mpr
          ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩,
            σ.apply_symm_apply v⟩)
      exact le_antisymm (by simpa using hσ (Nat.le_of_lt (lt_of_lt_of_le hiu hiv)))
        (hdom v hvK u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huK⟩))
    have hsK : ∑ v ∈ K1, f v + ∑ x ∈ K ∩ A, f x = ∑ v ∈ K, f v := by
      change ∑ v ∈ K \ A, f v + ∑ x ∈ K ∩ A, f x = ∑ v ∈ K, f v
      rw [← Finset.sdiff_inter_self_left K A]
      exact Finset.sum_sdiff (Finset.inter_subset_left : K ∩ A ⊆ K)
    have hsA : ∑ u ∈ A1, f u + ∑ x ∈ K ∩ A, f x = ∑ u ∈ A, f u := by
      change ∑ u ∈ A \ K, f u + ∑ x ∈ K ∩ A, f x = ∑ u ∈ A, f u
      rw [← Finset.sdiff_inter_self_right A K]
      exact Finset.sum_sdiff (Finset.inter_subset_right : K ∩ A ⊆ A)
    have hsumK1 : ∑ v ∈ K1, f v = #K1 * f u0 := (Finset.sum_congr rfl
      fun v hv ↦ hconst v hv u0 hu0).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hsumA1 : ∑ u ∈ A1, f u = #A1 * f v0 := (Finset.sum_congr rfl
      fun u hu ↦ (hconst v0 hv0 u hu).symm).trans (by rw [Finset.sum_const, smul_eq_mul])
    rw [← hsK, ← hsA, hsumK1, hsumA1, hcard_eq, hconst v0 hv0 u0 hu0]

private lemma degree_ge_of_card_filter_ge {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {k c : ℕ} (hk : k < n) (hcard : k + 1 ≤ #{i : Fin n | c ≤ d i}) : c ≤ d ⟨k, hk⟩ := by
  by_contra hlt
  have hsub : (Finset.univ.filter fun i : Fin n ↦ c ≤ d i) ⊆
      Finset.univ.filter fun i : Fin n ↦ i.1 < k := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hik; have := hd (show (⟨k, hk⟩ : Fin n) ≤ i from Nat.le_of_not_gt hik); omega
  have := (Finset.card_le_card hsub).trans (card_filter_lt_fin hk.le).le; omega

private lemma card_filter_deg_equiv [Fintype V] [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (c : ℕ) :
    #{i : Fin (Fintype.card V) | c ≤ G.degree (σ i)} = #{v : V | c ≤ G.degree v} :=
  Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi) (fun _ _ _ _ h ↦ σ.injective h)
    (fun v hv ↦ ⟨σ.symm v, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [σ.apply_symm_apply], σ.apply_symm_apply v⟩)

private lemma sum_split_fin [Fintype V] (f : Fin (Fintype.card V) → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m), f i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ m ≤ i.1), f i =
      ∑ i : Fin (Fintype.card V), f i := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m)
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ m ≤ i.1) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  rw [← Finset.sum_union hdisj, show (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m) ∪
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ m ≤ i.1) = Finset.univ by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.lt_or_ge i.1 m]

private lemma exists_split_partition_card_pivot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ G.degree (σ i))) (hG : G.IsSplit) :
    let m := #{i : Fin (Fintype.card V) | i.1 ≤ G.degree (σ i)}
    ∃ Kstar : Finset V, #Kstar = m ∧
      G.IsClique (Kstar : Set V) ∧ G.IsIndepSet ((Finset.univ \ Kstar : Finset V) : Set V) := by
  classical
  intro m
  set S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ i.1 ≤ G.degree (σ i)
  have hS_eq : S = Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m :=
    filter_le_antitone_eq_lt hσ
  have hm_le : m ≤ Fintype.card V := (Finset.card_le_univ S).trans (by simp)
  obtain ⟨K0, I0, hKI0⟩ := hG
  let Kf : Finset V := Finset.univ.filter fun v ↦ v ∈ K0; let If : Finset V := Finset.univ \ Kf
  have hKf_clq : G.IsClique (Kf : Set V) :=
    (by ext v; simp [Kf] : (Kf : Set V) = K0) ▸ hKI0.isClique
  have hIf_ind : G.IsIndepSet (If : Set V) := (by
    ext v; simp only [If, Kf, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter]; rw [hKI0.eq_compl_right]; rfl : (If : Set V) = I0) ▸ hKI0.isIndepSet
  let k := #Kf
  have hdegI : ∀ w ∈ If, G.degree w ≤ k := fun w hw ↦ by
    have := Finset.card_le_card (indep_neighborFinset_subset hIf_ind hw)
    rwa [G.card_neighborFinset_eq_degree] at this
  have hkm : k ≤ m := by
    by_cases hk0 : k = 0; · omega
    have hk1_lt : k - 1 < Fintype.card V := by have := Finset.card_le_univ Kf; omega
    have hcount : k - 1 + 1 ≤ #{i : Fin (Fintype.card V) | k - 1 ≤ G.degree (σ i)} := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), card_filter_deg_equiv]
      exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, clique_degree_ge hKf_clq hv⟩
    have hmem : (⟨k - 1, hk1_lt⟩ : Fin _) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, degree_ge_of_card_filter_ge hσ hk1_lt hcount⟩
    rw [hS_eq] at hmem; have hlt : k - 1 < m := (Finset.mem_filter.mp hmem).2; omega
  have hmk1 : m ≤ k + 1 := by
    by_contra hgt; have hk1_lt_n : k + 1 < Fintype.card V := by omega
    have hmem : (⟨k + 1, hk1_lt_n⟩ : Fin _) ∈
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k + 1 < m by omega⟩
    rw [← hS_eq] at hmem
    have hdk1 : k + 1 ≤ G.degree (σ ⟨k + 1, hk1_lt_n⟩) := (Finset.mem_filter.mp hmem).2
    have hcard_le : k + 2 ≤ #{v : V | k + 1 ≤ G.degree v} := by
      rw [← card_filter_deg_equiv σ]; exact (card_filter_le_fin hk1_lt_n).symm.le.trans
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans hdk1 (hσ (Finset.mem_filter.mp hi).2)⟩)
    have := Finset.card_le_card (fun v hv ↦ by
      by_contra hvK; have := hdegI v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩)
      have := (Finset.mem_filter.mp hv).2; omega :
        (Finset.univ.filter fun v : V ↦ k + 1 ≤ G.degree v) ⊆ Kf); omega
  rcases eq_or_lt_of_le hkm with hkm_eq | hk_lt
  · exact ⟨Kf, hkm_eq, hKf_clq, hIf_ind⟩
  · have hkn : k < Fintype.card V := lt_of_lt_of_le hk_lt hm_le
    have hmem : (⟨k, hkn⟩ : Fin _) ∈
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩
    rw [← hS_eq] at hmem; have hdk : k ≤ G.degree (σ ⟨k, hkn⟩) := (Finset.mem_filter.mp hmem).2
    have hcard_ge : k + 1 ≤ #{v : V | k ≤ G.degree v} := by
      rw [← card_filter_deg_equiv σ]; exact (card_filter_le_fin hkn).symm.le.trans
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdk.trans (hσ (Finset.mem_filter.mp hi).2)⟩)
    obtain ⟨w0, hw0_deg, hw0_notK⟩ := Finset.not_subset.mp (fun hsub ↦ by
      have := Finset.card_le_card hsub; omega :
        ¬ (Finset.univ.filter fun v : V ↦ k ≤ G.degree v) ⊆ Kf)
    have hw0_I : w0 ∈ If := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w0, hw0_notK⟩
    have hnbr_eq : G.neighborFinset w0 = Kf :=
      Finset.eq_of_subset_of_card_le (indep_neighborFinset_subset hIf_ind hw0_I)
        (by rw [G.card_neighborFinset_eq_degree,
          le_antisymm (hdegI w0 hw0_I) (Finset.mem_filter.mp hw0_deg).2])
    refine ⟨insert w0 Kf, by rw [Finset.card_insert_of_notMem hw0_notK]; omega, ?_, ?_⟩
    · intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxw | hxK <;> rcases hy with hyw | hyK
      · exact (hne (hxw.trans hyw.symm)).elim
      · rw [hxw]; exact (G.mem_neighborFinset w0 y).mp (hnbr_eq ▸ hyK)
      · rw [hyw]; exact ((G.mem_neighborFinset w0 x).mp (hnbr_eq ▸ hxK)).symm
      · exact hKf_clq hxK hyK hne
    · exact hIf_ind.mono fun z hz ↦ by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or] at hz
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz.2⟩)

/-- **Hammer–Simeone characterization of split graphs**: for any finite simple graph `G` and any
antitone vertex ordering `σ : Fin |V| ≃ V`, let `m = #{i | i.1 ≤ G.degree (σ i)}`. Then `G` is
split iff `∑_{i < m} G.degree (σ i) = m * (m - 1) + ∑_{m ≤ i} G.degree (σ i)`. -/
theorem isSplit_iff_degree_sum [Fintype V] [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ G.degree (σ i))) :
    let m := #{i : Fin (Fintype.card V) | i.1 ≤ G.degree (σ i)}
    G.IsSplit ↔
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m), G.degree (σ i) =
        m * (m - 1) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ m ≤ i.1), G.degree (σ i) := by
  classical
  intro m
  set S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ i.1 ≤ G.degree (σ i)
  have hS_eq : S = Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m :=
    filter_le_antitone_eq_lt hσ
  constructor
  · intro hG
    obtain ⟨Kstar, hKstar_card, hKstar_clq, hIstar_ind⟩ := exists_split_partition_card_pivot hσ hG
    have hKm : #Kstar = m := hKstar_card
    let Istar := Finset.univ \ Kstar
    have hdegKstar : ∀ v ∈ Kstar, m - 1 ≤ G.degree v := fun v hv ↦ by
      rw [← hKm]; exact clique_degree_ge hKstar_clq hv
    have hdegIstar : ∀ w ∈ Istar, G.degree w ≤ m - 1 := fun w hw ↦ by
      have hw_le : G.degree w ≤ m := by
        have := Finset.card_le_card (indep_neighborFinset_subset hIstar_ind hw)
        rwa [G.card_neighborFinset_eq_degree, hKm] at this
      by_contra hgt; have hdw : G.degree w = m := le_antisymm hw_le (by omega)
      have hwK : w ∉ Kstar := (Finset.mem_sdiff.mp hw).2
      have hnbr_eq : G.neighborFinset w = Kstar :=
        Finset.eq_of_subset_of_card_le (indep_neighborFinset_subset hIstar_ind hw)
          (by rw [G.card_neighborFinset_eq_degree, hdw, hKm])
      have hdeg_all : ∀ z ∈ insert w Kstar, m ≤ G.degree z := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzK
        · exact hdw.ge
        · have hcard := Finset.card_le_card (fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with hwu | huK
            · rw [hwu]; exact (G.mem_neighborFinset z w).mpr
                ((G.mem_neighborFinset w z).mp (hnbr_eq ▸ hzK)).symm
            · exact (G.mem_neighborFinset z u).mpr
                (hKstar_clq hzK (Finset.mem_erase.mp huK).2 (Finset.mem_erase.mp huK).1.symm) :
            insert w (Kstar.erase z) ⊆ G.neighborFinset z)
          rw [Finset.card_insert_of_notMem (fun h ↦ hwK (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hzK, hKm, G.card_neighborFinset_eq_degree] at hcard
          have hmpos : 0 < m := hKm ▸ Finset.card_pos.mpr ⟨z, hzK⟩; omega
      have hmn : m < Fintype.card V := by
        have := Finset.card_le_univ (insert w Kstar)
        rwa [Finset.card_insert_of_notMem hwK, hKm] at this
      have hcard_ge : m + 1 ≤ #{i : Fin (Fintype.card V) | m ≤ G.degree (σ i)} := by
        rw [card_filter_deg_equiv σ]; have := Finset.card_le_card (fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hdeg_all z hz⟩ : insert w Kstar ⊆ _)
        rwa [Finset.card_insert_of_notMem hwK, hKm] at this
      have hmem : (⟨m, hmn⟩ : Fin _) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, degree_ge_of_card_filter_ge hσ hmn hcard_ge⟩
      rw [hS_eq] at hmem; have hlt : m < m := (Finset.mem_filter.mp hmem).2; omega
    have hsumK : ∑ v ∈ Kstar, G.degree v =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m), G.degree (σ i) := by
      rw [← hKm]; exact sum_partition_eq_prefix_of_antitone hσ Kstar
        (fun v hv w hw ↦ (hdegIstar w hw).trans (hdegKstar v hv))
    have hsumI : ∑ w ∈ Istar, G.degree w =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ m ≤ i.1), G.degree (σ i) := by
      have htot : ∑ v ∈ Kstar, G.degree v + ∑ w ∈ Istar, G.degree w =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m), G.degree (σ i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ m ≤ i.1), G.degree (σ i) := by
        rw [add_comm (∑ v ∈ Kstar, G.degree v)]; dsimp only [Istar]
        rw [Finset.sum_sdiff (f := fun v ↦ G.degree v) (Finset.subset_univ Kstar),
          sum_split_fin (fun i ↦ G.degree (σ i)) m, ← Equiv.sum_comp σ fun v ↦ G.degree v]
      omega
    have hid := partition_degree_sum_identity (G := G) Kstar
    change ∑ v ∈ Kstar, G.degree v + ∑ w ∈ Istar, #(Istar.filter (G.Adj w)) =
        ∑ v ∈ Kstar, #(Kstar.filter (G.Adj v)) + ∑ w ∈ Istar, G.degree w at hid
    rw [(sum_internal_indep_eq_zero_iff (G := G) Istar).mpr hIstar_ind,
      show ∑ v ∈ Kstar, #(Kstar.filter (G.Adj v)) = m * (m - 1) from hKm ▸
        (sum_internal_clique_eq_iff (G := G) Kstar).mpr hKstar_clq, hsumK, hsumI] at hid
    exact hid
  · intro heq
    let Aidx := (Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ i.1 < m
    let Bidx := (Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ m ≤ i.1
    let K := Aidx.image σ; let I := Finset.univ \ K
    have hcardK : #K = m := (Finset.card_image_of_injective _ σ.injective).trans
      (card_filter_lt_fin ((Finset.card_le_univ S).trans (by simp)))
    have hI_eq : I = Bidx.image σ := by
      ext v; simp only [I, Finset.mem_sdiff, Finset.mem_univ, true_and, K, Bidx, Aidx,
        Finset.mem_image, Finset.mem_filter]; constructor
      · intro hv; exact ⟨σ.symm v, by by_contra hlt; exact hv ⟨σ.symm v,
          Nat.lt_of_not_ge hlt, σ.apply_symm_apply v⟩, σ.apply_symm_apply v⟩
      · rintro ⟨i, _, hev⟩ ⟨j, _, hij⟩; subst hev; have := σ.injective hij; subst this; omega
    have hid := partition_degree_sum_identity (G := G) K
    change ∑ v ∈ K, G.degree v + ∑ w ∈ I, #(I.filter (G.Adj w)) =
        ∑ v ∈ K, #(K.filter (G.Adj v)) + ∑ w ∈ I, G.degree w at hid
    have hsumK_eq : ∑ v ∈ K, G.degree v = ∑ i ∈ Aidx, G.degree (σ i) :=
      Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)
    have hsumI_eq : ∑ w ∈ I, G.degree w = ∑ i ∈ Bidx, G.degree (σ i) := by
      rw [hI_eq, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    have hhid : m * (m - 1) + ∑ i ∈ Bidx, G.degree (σ i) + ∑ w ∈ I, #(I.filter (G.Adj w)) =
        ∑ v ∈ K, #(K.filter (G.Adj v)) + ∑ i ∈ Bidx, G.degree (σ i) := by
      rw [hsumK_eq, hsumI_eq] at hid; change ∑ i ∈ Aidx, G.degree (σ i) + _ = _ at hid
      rwa [show ∑ i ∈ Aidx, G.degree (σ i) = m * (m - 1) + ∑ i ∈ Bidx, G.degree (σ i)
        from heq] at hid
    have hclq_le : ∑ v ∈ K, #(K.filter (G.Adj v)) ≤ m * (m - 1) := by
      rw [← hcardK]; exact (Finset.sum_le_sum fun v hv ↦ (Finset.card_le_card
        deg_in_clique_sub).trans (Finset.card_erase_of_mem hv).le).trans (by simp)
    refine isSplit_iff.mpr ⟨(K : Set V), (I : Set V), isSplitPartition_iff.mpr
      ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, ?_,
        (sum_internal_clique_eq_iff (G := G) K).mp (by rw [hcardK]; omega),
        (sum_internal_indep_eq_zero_iff (G := G) I).mp (by omega)⟩⟩
    rw [show (K : Set V) ∪ (I : Set V) = ((K ∪ I : Finset V) : Set V) by simp,
      Finset.union_sdiff_of_subset (Finset.subset_univ K)]; simp

/-- Canonical Hammer–Simeone characterization of split graphs expressed directly via
`G.sortedDegrees` and `G.splitPivot`, requiring no choice of ordering `σ`. -/
theorem isSplit_iff_degree_sum_sortedDegrees [Fintype V] [DecidableRel G.Adj] :
    G.IsSplit ↔
      (G.sortedDegrees.take G.splitPivot).sum =
        G.splitPivot * (G.splitPivot - 1) + (G.sortedDegrees.drop G.splitPivot).sum := by
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_antitone_degree (G := G)
  have hhs := (splitPivot_eq_card_filter_of_antitone hσ) ▸ isSplit_iff_degree_sum hσ
  have hlist := sortedDegrees_eq_ofFn hσ; have hm := splitPivot_le_card G
  have hlhs : (G.sortedDegrees.take G.splitPivot).sum = ∑ i ∈ Finset.univ.filter
      (fun i : Fin (Fintype.card V) ↦ i.1 < G.splitPivot), G.degree (σ i) := by
    rw [hlist, show ((List.ofFn fun i ↦ G.degree (σ i)).take G.splitPivot).sum =
        ∑ k : Fin G.splitPivot, G.degree (σ ⟨k.1, lt_of_lt_of_le k.2 hm⟩) by
      rw [← List.sum_ofFn]; congr 1; refine List.ext_getElem (by simp [hm]) fun _ _ _ ↦ by simp]
    symm; exact Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin G.splitPivot → ℕ) h))
      (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
        Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  have hrhs : (G.sortedDegrees.drop G.splitPivot).sum = ∑ i ∈ Finset.univ.filter
      (fun i : Fin (Fintype.card V) ↦ G.splitPivot ≤ i.1), G.degree (σ i) := by
    have h1 : (G.sortedDegrees.take G.splitPivot).sum + (G.sortedDegrees.drop G.splitPivot).sum =
        ∑ i : Fin (Fintype.card V), G.degree (σ i) := by
      rw [← List.sum_append, List.take_append_drop, hlist, List.sum_ofFn]
    have h2 := sum_split_fin (fun i ↦ G.degree (σ i)) G.splitPivot; omega
  rw [hlhs, hrhs]; exact hhs

end HammerSimeone

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- On `Fin 2`, the edgeless graph `⊥` has `svoCount = 0`. -/
theorem svoCount_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).svoCount = 0 :=
  svoCount_bot_of_two_le (Fin 2) (by decide)

/-- The identity ordering `Equiv.refl (Fin 3)` is a successive vertex ordering of `pathGraph 3`. -/
theorem isSVO_pathGraph_three_refl : (pathGraph 3).IsSVO (Equiv.refl (Fin 3)) := fun i hi ↦ by
  fin_cases i <;> first | exact absurd hi (by decide) |
    exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩

/-- On `pathGraph 3`, there is a unique rooted SVO starting at `0`. -/
theorem rootedSvoCount_pathGraph_three_zero : (pathGraph 3).rootedSvoCount 0 = 1 := by
  rw [rootedSvoCount_def, Fintype.card_fin]
  have heq : {e : Fin 3 ≃ Fin 3 // (pathGraph 3).IsRootedSVO 0 e} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨Equiv.refl (Fin 3), isSVO_pathGraph_three_refl, by decide, rfl⟩,
      fun ⟨e, he⟩ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        have h0 : e 0 = 0 := he.apply_zero (by decide)
        obtain ⟨j, hj, hadj1⟩ := he.isSVO 1 (by decide)
        rw [show j = 0 from Fin.ext (by omega), h0, pathGraph_adj] at hadj1
        have h1 : e 1 = 1 := Fin.ext (by omega)
        have hne20 := h0 ▸ e.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
        have hne21 := h1 ▸ e.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
        obtain ⟨x2, hx2⟩ : ∃ x2, e 2 = x2 := ⟨_, rfl⟩
        have h2 : e 2 = 2 := by fin_cases x2 <;> simp_all
        fin_cases i <;> [exact h0.symm; exact h1.symm; exact h2.symm], fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_unique]

private lemma fin3_eq_of_vals {e e' : Fin 3 ≃ Fin 3}
    (h0 : e 0 = e' 0) (h1 : e 1 = e' 1) (h2 : e 2 = e' 2) : e' = e :=
  Equiv.ext fun i ↦ by fin_cases i <;> [exact h0.symm; exact h1.symm; exact h2.symm]

/-- On `pathGraph 3`, there are exactly `2` rooted SVOs starting at `1`. -/
theorem rootedSvoCount_pathGraph_three_one : (pathGraph 3).rootedSvoCount 1 = 2 := by
  rw [rootedSvoCount_def, Fintype.card_fin]
  have heq : {e : Fin 3 ≃ Fin 3 // (pathGraph 3).IsRootedSVO 1 e} ≃ Bool :=
    ⟨fun p ↦ decide (p.1 1 = 2),
      fun b ↦ if b then
        ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), fun i hi ↦ by
          fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨0, by decide, by decide⟩,
          by decide, by decide⟩
      else ⟨Equiv.swap 0 1, fun i hi ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨0, by decide, by decide⟩,
        by decide, by decide⟩,
      fun ⟨e, he⟩ ↦ Subtype.ext <| by
        have h0 : e 0 = 1 := he.apply_zero (by decide)
        have hne10 : e 1 ≠ 1 := fun h ↦ absurd (e.injective (h.trans h0.symm)) (by decide)
        have hne20 : e 2 ≠ 1 := fun h ↦ absurd (e.injective (h.trans h0.symm)) (by decide)
        have hne21 : e 2 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
        obtain ⟨x1, hx1⟩ : ∃ x1, e 1 = x1 := ⟨_, rfl⟩
        obtain ⟨x2, hx2⟩ : ∃ x2, e 2 = x2 := ⟨_, rfl⟩
        dsimp; rw [hx1]; fin_cases x1
        · have h2 : e 2 = 2 := by fin_cases x2 <;> simp_all
          split_ifs with h
          · exact absurd h (by decide)
          · exact fin3_eq_of_vals (h0.trans (by decide)) (hx1.trans (by decide))
              (h2.trans (by decide))
        · exact absurd hx1 hne10
        · have h2 : e 2 = 0 := by fin_cases x2 <;> simp_all
          split_ifs with h
          · exact fin3_eq_of_vals (h0.trans (by decide)) (hx1.trans (by decide))
              (h2.trans (by decide))
          · exact absurd (by decide : decide ((2 : Fin 3) = 2) = true) h,
      fun b ↦ by cases b <;> decide⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- On `pathGraph 3`, the total SVO count is `4`. -/
theorem svoCount_pathGraph_three : (pathGraph 3).svoCount = 4 := by
  let hrev : pathGraph 3 ≃g pathGraph 3 :=
    ⟨Fin.revPerm, fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have h2 : (pathGraph 3).rootedSvoCount 2 = (pathGraph 3).rootedSvoCount 0 := by
    have heq := hrev.rootedSvoCount_eq 2
    have h20 : hrev 2 = 0 := by change Fin.revPerm (2 : Fin 3) = 0; decide
    rwa [h20] at heq
  rw [svoCount_eq_sum_rootedSvoCount, Fin.sum_univ_three, rootedSvoCount_pathGraph_three_zero,
    rootedSvoCount_pathGraph_three_one, h2, rootedSvoCount_pathGraph_three_zero]

/-- On `addUniversalVertex (pathGraph 3)`, `stNumberingCount (some 1) none = 2`. -/
theorem stNumberingCount_addUniversalVertex_pathGraph_three_one :
    (addUniversalVertex (pathGraph 3)).stNumberingCount (some 1) none = 2 := by
  rw [stNumberingCount_addUniversalVertex_eq_rootedSvoCount, rootedSvoCount_pathGraph_three_one]

/-- On `addUniversalVertex (⊥ : SimpleGraph (Fin 2))`, `stNumberingCount (some 0) none = 0`. -/
theorem stNumberingCount_addUniversalVertex_bot_fin_two :
    (addUniversalVertex (⊥ : SimpleGraph (Fin 2))).stNumberingCount (some 0) none = 0 := by
  rw [stNumberingCount_addUniversalVertex_eq_rootedSvoCount]
  have hle : (⊥ : SimpleGraph (Fin 2)).rootedSvoCount 0 ≤ (⊥ : SimpleGraph (Fin 2)).svoCount := by
    rw [svoCount_eq_sum_rootedSvoCount, Fin.sum_univ_two]; omega
  rw [svoCount_bot_fin_two] at hle; omega

/-- The identity ordering `Equiv.refl (Fin 4)` is an SVO of `diamondGraph`. -/
theorem isSVO_diamondGraph_refl : diamondGraph.IsSVO (Equiv.refl (Fin 4)) := fun i hi ↦ by
  fin_cases i <;> first | exact absurd hi (by decide) |
    exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩

private def c4PermOf : Fin 4 → Fin 4 ≃ Fin 4
  | 0 => Equiv.refl (Fin 4) | 1 => Equiv.swap 2 3
  | 2 => (Equiv.swap 2 3).trans (Equiv.swap 1 3) | 3 => Equiv.swap 1 3

private lemma c4PermOf_isRootedSVO (k : Fin 4) : (cycleGraph 4).IsRootedSVO 0 (c4PermOf k) := by
  fin_cases k <;> refine ⟨fun i hi ↦ ?_, by decide, by decide⟩ <;> fin_cases i <;>
    first | exact absurd hi (by decide) | exact ⟨0, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩

private lemma c4_fin_branch {e : Fin 4 ≃ Fin 4} {k x1 x2 x3 : Fin 4}
    (h0 : e 0 = 0) (hx1 : e 1 = x1) (hx2 : e 2 = x2) (hx3 : e 3 = x3)
    (hc : c4PermOf k 0 = 0 ∧ c4PermOf k 1 = x1 ∧ c4PermOf k 2 = x2 ∧ c4PermOf k 3 = x3) :
    c4PermOf k = e := Equiv.ext fun i ↦ by
  fin_cases i <;> [exact (h0.trans hc.1.symm).symm; exact (hx1.trans hc.2.1.symm).symm;
    exact (hx2.trans hc.2.2.1.symm).symm; exact (hx3.trans hc.2.2.2.symm).symm]

private lemma fin4_fourth {e : Fin 4 ≃ Fin 4} {a b c d : Fin 4}
    (h0 : e 0 = a) (h1 : e 1 = b) (h2 : e 2 = c)
    (hd : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) : e 3 = d := by
  have ha : e 3 ≠ a := fun h ↦ absurd (e.injective (h.trans h0.symm)) (by decide)
  have hb : e 3 ≠ b := fun h ↦ absurd (e.injective (h.trans h1.symm)) (by decide)
  have hc : e 3 ≠ c := fun h ↦ absurd (e.injective (h.trans h2.symm)) (by decide)
  rcases hd (e 3) with h | h | h | h <;>
    (first | exact absurd h ha | exact absurd h hb | exact absurd h hc | exact h)

/-- On `cycleGraph 4`, there are exactly `4` rooted SVOs starting at `0`. -/
theorem rootedSvoCount_cycleGraph_four_zero : (cycleGraph 4).rootedSvoCount 0 = 4 := by
  rw [rootedSvoCount_def, Fintype.card_fin]
  have heq : {e : Fin 4 ≃ Fin 4 // (cycleGraph 4).IsRootedSVO 0 e} ≃ Fin 4 :=
    ⟨fun p ↦ if p.1 1 = 1 then (if p.1 2 = 2 then 0 else 1) else (if p.1 2 = 1 then 2 else 3),
      fun k ↦ ⟨c4PermOf k, c4PermOf_isRootedSVO k⟩, fun ⟨e, he⟩ ↦ Subtype.ext <| by
        have h0 : e 0 = 0 := he.apply_zero (by decide)
        obtain ⟨j1, hj1, hadj1⟩ := he.isSVO 1 (by decide)
        rw [show j1 = 0 from Fin.ext (by omega), h0] at hadj1
        have hne10 : e 1 ≠ 0 := fun h ↦ absurd (e.injective (h.trans h0.symm)) (by decide)
        have hne20 : e 2 ≠ 0 := fun h ↦ absurd (e.injective (h.trans h0.symm)) (by decide)
        have hne21 : e 2 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
        obtain ⟨x1, hx1⟩ : ∃ x1, e 1 = x1 := ⟨_, rfl⟩
        obtain ⟨x2, hx2⟩ : ∃ x2, e 2 = x2 := ⟨_, rfl⟩
        dsimp; rw [hx1, hx2]; fin_cases x1
        · exact absurd hx1 hne10
        · fin_cases x2
          · exact absurd hx2 hne20
          · exact absurd (hx2.trans hx1.symm) hne21
          · have h3 : e 3 = 3 := fin4_fourth h0 hx1 hx2 (by decide)
            split_ifs <;> first | contradiction | exact c4_fin_branch h0 hx1 hx2 h3 (by decide)
          · have h3 : e 3 = 2 := fin4_fourth h0 hx1 hx2 (by decide)
            split_ifs <;> first | contradiction | exact c4_fin_branch h0 hx1 hx2 h3 (by decide)
        · rw [hx1] at hadj1; exact absurd hadj1 (by decide)
        · fin_cases x2
          · exact absurd hx2 hne20
          · have h3 : e 3 = 2 := fin4_fourth h0 hx1 hx2 (by decide)
            split_ifs <;> first | contradiction | exact c4_fin_branch h0 hx1 hx2 h3 (by decide)
          · have h3 : e 3 = 1 := fin4_fourth h0 hx1 hx2 (by decide)
            split_ifs <;> first | contradiction | exact c4_fin_branch h0 hx1 hx2 h3 (by decide)
          · exact absurd (hx2.trans hx1.symm) hne21,
      fun k ↦ by fin_cases k <;> decide⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On `cycleGraph 4`, the total SVO count is `16`. -/
theorem svoCount_cycleGraph_four : (cycleGraph 4).svoCount = 16 := by
  let hshift (c : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 :=
    ⟨Equiv.addRight c, fun {u v} ↦ by
      change (cycleGraph 4).Adj (u + c) (v + c) ↔ _; simp [cycleGraph_adj]⟩
  have hconst (c : Fin 4) : (cycleGraph 4).rootedSvoCount c = (cycleGraph 4).rootedSvoCount 0 := by
    have heq := (hshift c).rootedSvoCount_eq 0
    rw [show (hshift c) 0 = c by change (0 : Fin 4) + c = c; simp] at heq; exact heq.symm
  rw [svoCount_eq_sum_rootedSvoCount, Finset.sum_congr rfl fun c _ ↦ hconst c,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    rootedSvoCount_cycleGraph_four_zero]

private lemma pathGraphThree_edge_mem (e : (pathGraph 3).edgeSet) :
    (e : Sym2 (Fin 3)) = s(0, 1) ∨ (e : Sym2 (Fin 3)) = s(1, 2) := by
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, pathGraph_adj] at hz
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The line graph of `pathGraph 3` is isomorphic to `completeGraph (Fin 2)`. -/
def pathGraphThreeLineGraphIso : (pathGraph 3).lineGraph ≃g completeGraph (Fin 2) where
  toFun e := if 0 ∈ (e : Sym2 (Fin 3)) then 0 else 1
  invFun | 0 => ⟨s(0, 1), by simp [pathGraph_adj]⟩ | 1 => ⟨s(1, 2), by simp [pathGraph_adj]⟩
  left_inv e := by rcases pathGraphThree_edge_mem e with h | h <;> apply Subtype.ext <;> simp [h]
  right_inv i := by fin_cases i <;> simp
  map_rel_iff' {x y} := by
    rw [lineGraph_adj_iff_exists]; rcases pathGraphThree_edge_mem x with hx | hx <;>
      rcases pathGraphThree_edge_mem y with hy | hy <;> simp [Subtype.ext_iff, hx, hy]

/-- On `pathGraph 3`, the edge shelling count is `2`. -/
theorem shellingCount_pathGraph_three : (pathGraph 3).shellingCount = 2 := by
  rw [shellingCount_eq_svoCount_lineGraph, pathGraphThreeLineGraphIso.svoCount_eq,
    svoCount_completeGraph, Fintype.card_fin]; decide

/-- On `pathGraph 3`, there is a unique rooted shelling at `0` (`rootedShellingCount 0 = 1`). -/
theorem rootedShellingCount_pathGraph_three_zero : (pathGraph 3).rootedShellingCount 0 = 1 := by
  rw [rootedShellingCount_def]
  have hcard : Fintype.card (pathGraph 3).edgeSet = 2 :=
    (Fintype.card_congr pathGraphThreeLineGraphIso.toEquiv).trans (Fintype.card_fin 2)
  let ord0 := (finCongr hcard).trans pathGraphThreeLineGraphIso.symm.toEquiv
  have heq : {e : Fin (Fintype.card (pathGraph 3).edgeSet) ≃ (pathGraph 3).edgeSet //
      (pathGraph 3).IsRootedShelling 0 e} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨ord0, ⟨isShelling_iff_isSVO_lineGraph.mpr
      (pathGraphThreeLineGraphIso.symm.isSVOEquiv ⟨finCongr hcard, isSVO_completeGraph _⟩).2,
      by omega, by simp [ord0, pathGraphThreeLineGraphIso]⟩⟩, fun ⟨e, he⟩ ↦ Subtype.ext <|
      Equiv.ext fun i ↦ by
        let σ : Fin 2 ≃ Fin 2 :=
          ((finCongr hcard.symm).trans e).trans pathGraphThreeLineGraphIso.toEquiv
        have h0 : σ 0 = 0 := by simpa [σ, pathGraphThreeLineGraphIso,
          (Fin.ext rfl : finCongr hcard.symm 0 = ⟨0, he.pos⟩)] using he.mem_apply_zero he.pos
        have h1 : σ 1 = 1 := by
          have : σ 1 ≠ 0 := h0 ▸ σ.injective.ne (by decide)
          have := (σ 1).isLt; exact Fin.ext (by omega)
        have hσ : σ = Equiv.refl (Fin 2) :=
          Equiv.ext fun k ↦ by fin_cases k <;> [exact h0; exact h1]
        exact pathGraphThreeLineGraphIso.injective
          (by simpa [σ, ord0] using (congrArg (· (finCongr hcard i)) hσ).symm), fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_unique]

/-- On `pathGraph 3`, both edge shellings are rooted at `1` (`rootedShellingCount 1 = 2`). -/
theorem rootedShellingCount_pathGraph_three_one : (pathGraph 3).rootedShellingCount 1 = 2 := by
  have hpos : 0 < Fintype.card (pathGraph 3).edgeSet := by
    have := Fintype.card_congr pathGraphThreeLineGraphIso.toEquiv; rw [this, Fintype.card_fin]
    decide
  rw [rootedShellingCount_def, Nat.card_congr (⟨fun p ↦ ⟨p.1, p.2.isShelling⟩,
    fun q ↦ ⟨q.1, q.2, hpos, by rcases pathGraphThree_edge_mem (q.1 ⟨0, hpos⟩) with h | h <;>
      simp [h]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {e : Fin (Fintype.card (pathGraph 3).edgeSet) ≃ (pathGraph 3).edgeSet //
        (pathGraph 3).IsRootedShelling 1 e} ≃
        {e : Fin (Fintype.card (pathGraph 3).edgeSet) ≃ (pathGraph 3).edgeSet //
          (pathGraph 3).IsShelling e}), ← shellingCount_def, shellingCount_pathGraph_three]

private lemma cycleGraphFour_edge_mem (e : (cycleGraph 4).edgeSet) :
    (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(1, 2) ∨
      (e : Sym2 (Fin 4)) = s(2, 3) ∨ (e : Sym2 (Fin 4)) = s(3, 0) := by
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> first | exact absurd hz (by decide) | simp [Sym2.eq_swap]

/-- The line graph of `cycleGraph 4` is isomorphic to `cycleGraph 4`. -/
def cycleGraphFourLineGraphIso : (cycleGraph 4).lineGraph ≃g cycleGraph 4 where
  toFun e :=
    if (0 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 0
    else if (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (2 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 1
    else if (2 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (3 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 2 else 3
  invFun
    | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(2, 3), by decide⟩ | 3 => ⟨s(3, 0), by decide⟩
  left_inv e := Subtype.ext <| by
    dsimp only; rcases cycleGraphFour_edge_mem e with h | h | h | h <;> simp only [h] <;> decide
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {x y} := by
    rw [lineGraph_adj_iff_exists, ne_eq, Subtype.ext_iff]
    rcases cycleGraphFour_edge_mem x with hx | hx | hx | hx <;>
      rcases cycleGraphFour_edge_mem y with hy | hy | hy | hy <;>
      simp only [Equiv.coe_fn_mk, hx, hy] <;> decide

/-- On `cycleGraph 4`, the edge shelling count is `16`. -/
theorem shellingCount_cycleGraph_four : (cycleGraph 4).shellingCount = 16 := by
  rw [shellingCount_eq_svoCount_lineGraph, cycleGraphFourLineGraphIso.svoCount_eq,
    svoCount_cycleGraph_four]

/-- On the edgeless graph `(⊥ : SimpleGraph (Fin 2))`, `rootedShellingCount 0 = 0`. -/
theorem rootedShellingCount_bot_fin_two_zero :
    (⊥ : SimpleGraph (Fin 2)).rootedShellingCount 0 = 0 :=
  rootedShellingCount_eq_zero_of_degree_eq_zero (by simp)

private lemma hs_witness_helper (l : List ℕ) (G : SimpleGraph (Fin l.length)) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card (Fin l.length)) ≃ Fin l.length)
    (hv : ∀ i : Fin (Fintype.card (Fin l.length)), G.degree (σ i) = l[i.1]'(by simpa using i.isLt))
    (ha : Antitone fun i : Fin (Fintype.card (Fin l.length)) ↦ l[i.1]'(by simpa using i.isLt))
    (p : ℕ) (hp : #{i : Fin (Fintype.card (Fin l.length)) |
      i.1 ≤ l[i.1]'(by simpa using i.isLt)} = p) : G.sortedDegrees = l ∧ G.splitPivot = p :=
  have hσ : Antitone (fun i ↦ G.degree (σ i)) := fun i j hij ↦ by
    change G.degree (σ j) ≤ G.degree (σ i); rw [hv i, hv j]; exact ha hij
  ⟨(sortedDegrees_eq_ofFn (G := G) hσ).trans <| List.ext_getElem (by simp) fun j hj _ ↦ by
    simpa [List.getElem_ofFn] using hv ⟨j, by simpa using hj⟩,
    (splitPivot_eq_card_filter_of_antitone (G := G) hσ).trans <|
      (by congr 1; ext i; simp [hv i] : _ = _).trans hp⟩

/-- Positive Hammer–Simeone witness on `diamondGraph` (`[3, 3, 2, 2]`, pivot `3`). -/
theorem isSplit_diamondGraph_via_hammer_simeone :
    diamondGraph.sortedDegrees = [3, 3, 2, 2] ∧
      diamondGraph.splitPivot = 3 ∧ diamondGraph.IsSplit := by
  have ⟨hs, hp⟩ := hs_witness_helper [3, 3, 2, 2] diamondGraph
    ((finCongr (Fintype.card_fin 4)).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))
    (fun i ↦ by fin_cases i <;> decide) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide) 3 (by decide)
  exact ⟨hs, hp, by rw [isSplit_iff_degree_sum_sortedDegrees, hs, hp]; decide⟩

/-- Negative Hammer–Simeone witness on `cycleGraph 4` (`[2, 2, 2, 2]`, pivot `3`). -/
theorem not_isSplit_cycleGraph_four_via_hammer_simeone :
    (cycleGraph 4).sortedDegrees = [2, 2, 2, 2] ∧
      (cycleGraph 4).splitPivot = 3 ∧ ¬ (cycleGraph 4).IsSplit := by
  have ⟨hs, hp⟩ := hs_witness_helper [2, 2, 2, 2] (cycleGraph 4) (finCongr (Fintype.card_fin 4))
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide) 3 (by decide)
  exact ⟨hs, hp, by rw [isSplit_iff_degree_sum_sortedDegrees, hs, hp]; decide⟩

/-- Empty-graph (`n = 0`) Hammer–Simeone witness on `Empty`. -/
theorem isSplit_bot_empty_via_hammer_simeone :
    (⊥ : SimpleGraph Empty).sortedDegrees = [] ∧
      (⊥ : SimpleGraph Empty).splitPivot = 0 ∧ (⊥ : SimpleGraph Empty).IsSplit :=
  ⟨by simp [sortedDegrees_def], by simp [splitPivot_def], by
    rw [isSplit_iff_degree_sum_sortedDegrees]; simp [sortedDegrees_def, splitPivot_def]⟩

/-- Edgeless-graph (`k = 0` clique) Hammer–Simeone witness on `Fin 3` (`[0, 0, 0]`, pivot `1`). -/
theorem isSplit_bot_fin_three_via_hammer_simeone :
    (⊥ : SimpleGraph (Fin 3)).sortedDegrees = [0, 0, 0] ∧
      (⊥ : SimpleGraph (Fin 3)).splitPivot = 1 ∧ (⊥ : SimpleGraph (Fin 3)).IsSplit := by
  have ⟨hs, hp⟩ := hs_witness_helper [0, 0, 0] (⊥ : SimpleGraph (Fin 3))
    (finCongr (Fintype.card_fin 3)) (fun i ↦ by fin_cases i <;> decide)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide) 1 (by decide)
  exact ⟨hs, hp, by rw [isSplit_iff_degree_sum_sortedDegrees, hs, hp]; simp⟩

end Witnesses

end SimpleGraph
