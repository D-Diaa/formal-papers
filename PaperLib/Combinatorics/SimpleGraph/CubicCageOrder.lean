module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
public import PaperLib.Combinatorics.SimpleGraph.MooreBound

import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Cubic Graphs of Girth Fourteen, Moore Lower Bounds, and Cage Orders

This module develops reusable extremal graph-theoretic infrastructure for $(r, g)$-graphs (finite
$r$-regular simple graphs of girth $g$), cubic cage orders $n(3, g)$, and the $(3, 14)$-cage
bounds under standard Lean axioms:

1. **Exact-order, threshold, and cage-order predicates**:
   `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder`,
   `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost`, and
   `PaperLib.SimpleGraph.cubicCageOrder`, with `_def`/`_iff` APIs and arbitrary `[Fintype V]`
   equivalences.
2. **Structural equivalences, parity, and disjoint-union closure**:
   equivalence between `G.girth = g` and `G.egirth = g` for `g ≠ 0`, non-acyclicity of nonempty
   finite $r$-regular graphs (`r ≥ 2`), handshaking parity (`Even n` for any $(3, g)$-graph of
   order `n`), monotonicity of `ExistsCubicGirthFourteenAtMost`, and disjoint-union additivity.
3. **Cubic girth-`14` Moore lower bound**: evaluation `mooreBoundEven 3 7 = 254`, universal order
   lower bound `254 ≤ Fintype.card V` for nonempty finite cubic graphs of extended girth at least
   `14`, and impossibility of `ExistsRegularGirthOfOrder 3 14 n` for `n < 254` or odd `n` (and of
   `ExistsCubicGirthFourteenAtMost n` for `n < 254`).
4. **Erdős--Sachs threshold and exact-girth cubic existence**: evaluation
   `erdosSachsBound 3 14 = 32760`, an explicit subdivided-edge pendant-cycle construction
   establishing unconditional existence of finite cubic graphs of exact girth `g` for every
   `g ≥ 3`, and unconditional attainment and parity of `cubicCageOrder g` (giving
   `254 ≤ cubicCageOrder 14` and `ExistsCubicGirthFourteenAtMost n ↔ cubicCageOrder 14 ≤ n`).
5. **Exact small-girth cubic Moore cage benchmarks**: exact evaluations `cubicCageOrder 3 = 4`
   ($K_4$), `cubicCageOrder 4 = 6` ($K_{3,3}$), and `cubicCageOrder 6 = 14` (the $14$-vertex
   Heawood Levi graph of the Fano plane).

## Main definitions

- `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder`: existence of an `r`-regular simple graph of
  exact girth `g` on `Fin n` (`0 < n`).
- `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost`: existence of a `(3, 14)`-graph of order
  at most `n`.
- `PaperLib.SimpleGraph.cubicCageOrder`: minimum order `n(3, g)` of a nonempty `3`-regular simple
  graph of girth `g` (`0` when `g < 3`).

## Main results

- **Existence equivalences, parity, acyclicity, & disjoint-union closure**:
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_iff_locallyFinite`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_iff_fintype`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.of_fintype`,
  `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost.mono`,
  `PaperLib.SimpleGraph.girth_eq_iff_egirth_eq`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.not_isAcyclic`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.three_le_girth`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.even_mul_card`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.even_card_of_odd`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.even_of_odd`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.even_of_three`,
  `PaperLib.SimpleGraph.not_existsRegularGirthOfOrder_three_of_odd`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_add_of_le_egirth`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.add`.
- **Cubic girth-`14` Moore lower bounds**:
  `PaperLib.SimpleGraph.mooreBoundEven_three_seven`,
  `PaperLib.SimpleGraph.card_ge_254_of_cubic_egirth_ge_14`,
  `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder.two_hundred_fifty_four_le`,
  `PaperLib.SimpleGraph.not_existsRegularGirthOfOrder_three_fourteen_of_lt_254`,
  `PaperLib.SimpleGraph.not_existsCubicGirthFourteenAtMost_of_lt_254`,
  `PaperLib.SimpleGraph.not_existsCubicGirthFourteenAtMost_253`.
- **Erdős--Sachs bounds, exact-girth cubic existence, & cage order**:
  `PaperLib.SimpleGraph.erdosSachsBound_three_fourteen`,
  `PaperLib.SimpleGraph.exists_cubic_fourteen_le_egirth`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_three_pendantCycle`,
  `PaperLib.SimpleGraph.exists_existsRegularGirthOfOrder_three`,
  `PaperLib.SimpleGraph.exists_cubicGirthFourteen`,
  `PaperLib.SimpleGraph.cubicCageOrder_eq_zero_of_lt_three`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_cubicCageOrder`,
  `PaperLib.SimpleGraph.cubicCageOrder_le`,
  `PaperLib.SimpleGraph.isLeast_cubicCageOrder`,
  `PaperLib.SimpleGraph.even_cubicCageOrder`,
  `PaperLib.SimpleGraph.two_hundred_fifty_four_le_cubicCageOrder_fourteen`,
  `PaperLib.SimpleGraph.existsCubicGirthFourteenAtMost_iff_cubicCageOrder_le`.
- **Small-girth Moore cage benchmarks**:
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_three_three_four`,
  `PaperLib.SimpleGraph.cubicCageOrder_three`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_three_four_six`,
  `PaperLib.SimpleGraph.cubicCageOrder_four`,
  `PaperLib.SimpleGraph.existsRegularGirthOfOrder_three_six_fourteen`,
  `PaperLib.SimpleGraph.cubicCageOrder_six`.

## References

- W. T. Tutte, *A family of cubical graphs*, Proc. Cambridge Philos. Soc. **43** (1947), 459--474.
- P. Erdős and H. Sachs, *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*,
  Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe **12** (1963), 251--257.
- B. D. McKay, W. Myrvold, and J. Nadon, *Fast backtracking principles applied to find new cages*,
  Proc. 9th Annual ACM--SIAM Symposium on Discrete Algorithms (1998), 188--191.
- G. Exoo and R. Jajcay, *Dynamic cage survey*, Electron. J. Combin. Dynamic Survey #DS16 (2013).
-/

public section

open scoped BigOperators Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Existence Predicates, Parity, and Disjoint-Union Closure -/

section ExistenceAndEquivalences

universe u

private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @_root_.SimpleGraph.degree V G v inst₁ = @_root_.SimpleGraph.degree V G v inst₂ := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

private def isoComapEquiv {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) :
    G.comap e ≃g G :=
  ⟨e, Iff.rfl⟩

private lemma isRegularOfDegree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {r : ℕ}
    (hG : G.IsRegularOfDegree r) : H.IsRegularOfDegree r := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  let eqv : G.neighborSet v ≃ H.neighborSet (e v) :=
    { toFun := fun x ↦ ⟨e x.1, e.map_adj_iff.mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simpa using e.symm.map_adj_iff.mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [← H.card_neighborSet_eq_degree, ← Fintype.card_congr eqv,
    G.card_neighborSet_eq_degree, hG v]

/-- **Exact-order `(r, g)`-graph existence**: `ExistsRegularGirthOfOrder r g n` holds if `0 < n`
and there exists an `r`-regular simple graph on `Fin n` whose girth equals `g`. -/
def ExistsRegularGirthOfOrder (r g n : ℕ) : Prop :=
  0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree r ∧ G.girth = g

/-- Definitional expansion of `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder`. -/
lemma existsRegularGirthOfOrder_def (r g n : ℕ) :
    ExistsRegularGirthOfOrder r g n =
      (0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree r ∧ G.girth = g) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder`. -/
@[grind =]
theorem existsRegularGirthOfOrder_iff {r g n : ℕ} :
    ExistsRegularGirthOfOrder r g n ↔
      0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree r ∧ G.girth = g := by
  rfl

/-- Every witness to `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder r g n` has strictly positive
order `0 < n`. -/
theorem ExistsRegularGirthOfOrder.pos {r g n : ℕ} (h : ExistsRegularGirthOfOrder r g n) :
    0 < n :=
  h.1

/-- No `(r, g)`-graph has order `0`. -/
theorem not_existsRegularGirthOfOrder_zero (r g : ℕ) : ¬ ExistsRegularGirthOfOrder r g 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Equivalence between `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder` with `[DecidableRel G.Adj]`
and with `[G.LocallyFinite]`. -/
theorem existsRegularGirthOfOrder_iff_locallyFinite {r g n : ℕ} :
    ExistsRegularGirthOfOrder r g n ↔
      0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree r ∧ G.girth = g := by
  classical
  refine ⟨fun ⟨hn, G, _, hreg, hg⟩ ↦ ⟨hn, G, inferInstance, hreg, hg⟩,
    fun ⟨hn, G, hlf, hreg, hg⟩ ↦ ⟨hn, G, inferInstance, fun v ↦
      (degree_congr_fintype G v _ (hlf v)).trans (hreg v), hg⟩⟩

/-- Constructor for `PaperLib.SimpleGraph.ExistsRegularGirthOfOrder` from an arbitrary nonempty
finite carrier `V`. -/
theorem ExistsRegularGirthOfOrder.of_fintype {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r g : ℕ}
    (hreg : G.IsRegularOfDegree r) (hg : G.girth = g) :
    ExistsRegularGirthOfOrder r g (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let hdec : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hiso : G' ≃g G := isoComapEquiv G e
  exact ⟨Fintype.card_pos, G', hdec, isRegularOfDegree_of_iso hiso.symm hreg,
    hiso.girth_eq.trans hg⟩

/-- Universe-polymorphic `[Fintype V]` characterization of
`PaperLib.SimpleGraph.ExistsRegularGirthOfOrder`. -/
theorem existsRegularGirthOfOrder_iff_fintype {r g n : ℕ} :
    ExistsRegularGirthOfOrder r g n ↔
      ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = n ∧ G.IsRegularOfDegree r ∧ G.girth = g := by
  refine ⟨fun ⟨hn, G, hdec, hreg, hg⟩ ↦ ?_, fun ⟨V, _, _, G, _, hcard, hreg, hg⟩ ↦ ?_⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
    let hdec' : DecidableRel G'.Adj := fun a b ↦ hdec a.down b.down
    have hiso : G' ≃g G := isoComapEquiv G Equiv.ulift
    exact ⟨ULift.{u} (Fin n), inferInstance, inferInstance, G', hdec',
      by rw [Fintype.card_ulift, Fintype.card_fin],
      isRegularOfDegree_of_iso hiso.symm hreg, hiso.girth_eq.trans hg⟩
  · exact hcard ▸ ExistsRegularGirthOfOrder.of_fintype hreg hg

/-- **Cumulative cubic girth-`14` existence property**: `ExistsCubicGirthFourteenAtMost n` holds if
there exists a nonempty `3`-regular simple graph of girth `14` on `m ≤ n` vertices. -/
def ExistsCubicGirthFourteenAtMost (n : ℕ) : Prop :=
  ∃ m ≤ n, ExistsRegularGirthOfOrder 3 14 m

/-- Definitional expansion of `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost`. -/
lemma existsCubicGirthFourteenAtMost_def (n : ℕ) :
    ExistsCubicGirthFourteenAtMost n = (∃ m ≤ n, ExistsRegularGirthOfOrder 3 14 m) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost`. -/
@[grind =]
theorem existsCubicGirthFourteenAtMost_iff {n : ℕ} :
    ExistsCubicGirthFourteenAtMost n ↔ ∃ m ≤ n, ExistsRegularGirthOfOrder 3 14 m := by
  rfl

/-- Exact-order `(3, 14)`-graph existence at `n` implies `ExistsCubicGirthFourteenAtMost n`. -/
theorem ExistsRegularGirthOfOrder.existsCubicGirthFourteenAtMost {n : ℕ}
    (h : ExistsRegularGirthOfOrder 3 14 n) : ExistsCubicGirthFourteenAtMost n :=
  ⟨n, le_rfl, h⟩

/-- Monotonicity of `PaperLib.SimpleGraph.ExistsCubicGirthFourteenAtMost` in the vertex bound
`n`. -/
theorem ExistsCubicGirthFourteenAtMost.mono {m n : ℕ} (hmn : m ≤ n)
    (hm : ExistsCubicGirthFourteenAtMost m) : ExistsCubicGirthFourteenAtMost n := by
  obtain ⟨k, hkm, hk⟩ := hm
  exact ⟨k, hkm.trans hmn, hk⟩

/-- **Cubic cage order `n(3, g)`**: minimum order `n` of a nonempty `3`-regular simple graph of
girth `g` (`0` when `g < 3` and no such graph exists). -/
noncomputable def cubicCageOrder (g : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsRegularGirthOfOrder 3 g n}

/-- Definitional expansion of `PaperLib.SimpleGraph.cubicCageOrder`. -/
lemma cubicCageOrder_def (g : ℕ) :
    cubicCageOrder g = sInf {n : ℕ | ExistsRegularGirthOfOrder 3 g n} := by
  rfl

/-- For every nonzero `g`, `G.girth = g` holds if and only if `G.egirth = g`. -/
theorem girth_eq_iff_egirth_eq {V : Type*} {G : SimpleGraph V} {g : ℕ} (hg : g ≠ 0) :
    G.girth = g ↔ G.egirth = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [girth, h, ENat.toNat_natCast]⟩
  have hna : ¬ G.IsAcyclic := girth_eq_zero.not.mp (h ▸ hg)
  have htop : G.egirth ≠ ⊤ := egirth_eq_top.not.mpr hna
  rw [← h, girth, ENat.natCast_toNat htop]

/-- Every nonempty finite `r`-regular simple graph with `2 ≤ r` contains a cycle
(`¬ G.IsAcyclic`). -/
theorem IsRegularOfDegree.not_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [hLF : G.LocallyFinite] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) : ¬ G.IsAcyclic := by
  classical
  cases nonempty_fintype V
  intro hacyc
  have hmoore := mooreBoundOdd_le_card (G := G) (d := r) (t := Fintype.card V)
    (fun v ↦ ((degree_congr_fintype G v _ (hLF v)).trans (hreg v)).symm.le)
    (by rw [hacyc.egirth_eq_top]; exact le_top)
  rw [mooreBoundOdd_def] at hmoore
  have hsum : Fintype.card V ≤ ∑ k ∈ Finset.range (Fintype.card V), (r - 1) ^ k := by
    calc Fintype.card V
        = ∑ _ ∈ Finset.range (Fintype.card V), 1 := by simp
      _ ≤ ∑ k ∈ Finset.range (Fintype.card V), (r - 1) ^ k :=
          Finset.sum_le_sum fun k _ ↦ Nat.one_le_pow k (r - 1) (by omega)
  have hmul : 2 * Fintype.card V ≤ r * ∑ k ∈ Finset.range (Fintype.card V), (r - 1) ^ k :=
    Nat.mul_le_mul hr hsum
  omega

/-- Every `(r, g)`-graph with `2 ≤ r` has girth `3 ≤ g`. -/
theorem ExistsRegularGirthOfOrder.three_le_girth {r g n : ℕ}
    (h : ExistsRegularGirthOfOrder r g n) (hr : 2 ≤ r) : 3 ≤ g := by
  obtain ⟨hn, G, _, hreg, rfl⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact _root_.SimpleGraph.three_le_girth (IsRegularOfDegree.not_isAcyclic hr hreg)

/-- Handshaking parity for regular graphs: if `G` is `r`-regular on a finite carrier `V`, then
`r * Fintype.card V` is even. -/
theorem IsRegularOfDegree.even_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [hLF : G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    Even (r * Fintype.card V) := by
  classical
  have hall : ∀ (v : V) (inst : Fintype (G.neighborSet v)),
      @_root_.SimpleGraph.degree V G v inst = r :=
    fun v inst ↦ (degree_congr_fintype G v inst (hLF v)).trans (hreg v)
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hall, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  exact ⟨#G.edgeFinset, by omega⟩

/-- Handshaking parity for odd regularity: if `G` is `r`-regular on a finite carrier `V` and `r` is
odd, then `Fintype.card V` is even. -/
theorem IsRegularOfDegree.even_card_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : Odd r) :
    Even (Fintype.card V) := by
  rcases Nat.even_mul.mp (IsRegularOfDegree.even_mul_card hreg) with hev | hev
  · exact (Nat.not_even_iff_odd.mpr hr hev).elim
  · exact hev

/-- If an `(r, g)`-graph of order `n` exists and `r` is odd, then `n` is even. -/
theorem ExistsRegularGirthOfOrder.even_of_odd {r g n : ℕ}
    (h : ExistsRegularGirthOfOrder r g n) (hr : Odd r) : Even n := by
  obtain ⟨_, G, _, hreg, _⟩ := h
  simpa using IsRegularOfDegree.even_card_of_odd hreg hr

/-- Every `(3, g)`-graph has even order `n`. -/
theorem ExistsRegularGirthOfOrder.even_of_three {g n : ℕ}
    (h : ExistsRegularGirthOfOrder 3 g n) : Even n :=
  h.even_of_odd (by decide)

/-- No `3`-regular graph of girth `g` exists on an odd number of vertices. -/
theorem not_existsRegularGirthOfOrder_three_of_odd {g n : ℕ} (hn : Odd n) :
    ¬ ExistsRegularGirthOfOrder 3 g n :=
  fun h ↦ Nat.not_even_iff_odd.mpr hn h.even_of_three

private lemma length_induce_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (S : Set V) (hsupp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hsupp).length = p.length :=
  ((p.induce S hsupp).length_map (Embedding.induce (G := G) S).toHom).symm.trans
    (congrArg Walk.length (p.map_induce hsupp))

private noncomputable def sumInlRangeIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G ≃g (G ⊕g H).induce (Set.range (Sum.inl : V → V ⊕ W)) where
  toEquiv :=
    { toFun := fun v ↦ ⟨.inl v, v, rfl⟩
      invFun := fun z ↦ z.2.choose
      left_inv := fun v ↦ Sum.inl.inj
        (show (.inl v : V ⊕ W) ∈ Set.range Sum.inl from ⟨v, rfl⟩).choose_spec
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
  map_rel_iff' := by simp

private lemma egirth_le_length_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {c : (G ⊕g H).Walk (.inl a) (.inl a)} (hc : c.IsCycle) :
    G.egirth ≤ c.length := by
  classical
  have hsupp : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : V → V ⊕ W) := by
    rintro (x | y) hz
    · exact ⟨x, rfl⟩
    · exact (not_reachable_sum_inl_inr a y ⟨c.takeUntil (.inr y) hz⟩).elim
  let ci := c.induce (Set.range (Sum.inl : V → V ⊕ W)) hsupp
  have hci : ci.IsCycle :=
    Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rwa [c.map_induce hsupp])
  have hlen : ci.length = c.length := length_induce_eq c _ hsupp
  calc G.egirth
      = ((G ⊕g H).induce (Set.range (Sum.inl : V → V ⊕ W))).egirth :=
          (sumInlRangeIso G H).egirth_eq
    _ ≤ ci.length := hci.egirth_le_length
    _ = c.length := by exact_mod_cast hlen

private lemma egirth_sum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).egirth = min G.egirth H.egirth := by
  refine le_antisymm
    (le_min Embedding.sumInl.isContained.egirth_le Embedding.sumInr.isContained.egirth_le) ?_
  rw [le_egirth]
  rintro (a | b) c hc
  · exact (min_le_left _ _).trans (egirth_le_length_sum_inl hc)
  · let f := (Iso.sumComm (G := G) (H := H)).toHom
    have hc' : (c.map f).IsCycle := hc.map (Iso.sumComm (G := G) (H := H)).injective
    have hle : H.egirth ≤ c.length :=
      calc H.egirth
          ≤ (c.map f).length := egirth_le_length_sum_inl (G := H) (H := G) hc'
        _ = c.length := by exact_mod_cast c.length_map f
    exact (min_le_right _ _).trans hle

private lemma isRegularOfDegree_sum {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree r) :
    (G ⊕g H).IsRegularOfDegree r := by
  rintro (v | w)
  · rw [← card_neighborFinset_eq_degree]
    have heq : (G ⊕g H).neighborFinset (.inl v) =
        (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y) <;> simp [mem_neighborFinset]
    rw [heq, Finset.card_map, card_neighborFinset_eq_degree, hG v]
  · rw [← card_neighborFinset_eq_degree]
    have heq : (G ⊕g H).neighborFinset (.inr w) =
        (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y) <;> simp [mem_neighborFinset]
    rw [heq, Finset.card_map, card_neighborFinset_eq_degree, hH w]

/-- Disjoint union of an `(r, g)`-graph of order `m` (`g ≠ 0`) with an `r`-regular graph of order
`k` and extended girth at least `g` produces an `(r, g)`-graph of order `m + k`. -/
theorem existsRegularGirthOfOrder_add_of_le_egirth {r g m k : ℕ} (hg : g ≠ 0)
    (hm : ExistsRegularGirthOfOrder r g m)
    (hk : ∃ (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree r ∧ (g : ℕ∞) ≤ H.egirth) :
    ExistsRegularGirthOfOrder r g (m + k) := by
  obtain ⟨hm_pos, G, _, hGreg, hGgirth⟩ := hm
  obtain ⟨H, _, hHreg, hHgirth⟩ := hk
  have : Nonempty (Fin m ⊕ Fin k) := ⟨.inl ⟨0, hm_pos⟩⟩
  have hcard : Fintype.card (Fin m ⊕ Fin k) = m + k := by simp
  have hsum_reg : (G ⊕g H).IsRegularOfDegree r := isRegularOfDegree_sum hGreg hHreg
  have hsum_egirth : (G ⊕g H).egirth = g := by
    rw [egirth_sum, (girth_eq_iff_egirth_eq hg).mp hGgirth, min_eq_left hHgirth]
  have hsum_girth : (G ⊕g H).girth = g := (girth_eq_iff_egirth_eq hg).mpr hsum_egirth
  exact hcard ▸ ExistsRegularGirthOfOrder.of_fintype hsum_reg hsum_girth

/-- **Disjoint-union additivity**: for `g ≠ 0`, if `(r, g)`-graphs exist on `m` and on `k`
vertices, then an `(r, g)`-graph exists on `m + k` vertices. -/
theorem ExistsRegularGirthOfOrder.add {r g m k : ℕ} (hg : g ≠ 0)
    (hm : ExistsRegularGirthOfOrder r g m) (hk : ExistsRegularGirthOfOrder r g k) :
    ExistsRegularGirthOfOrder r g (m + k) := by
  obtain ⟨_, H, hdec, hHreg, hHgirth⟩ := hk
  exact existsRegularGirthOfOrder_add_of_le_egirth hg hm
    ⟨H, hdec, hHreg, ((girth_eq_iff_egirth_eq hg).mp hHgirth).symm.le⟩

end ExistenceAndEquivalences

/-! ### 2. Cubic Girth-`14` Moore Lower Bound and Small-Order Impossibility -/

section MooreLowerBound

/-- Concrete evaluation $M_{\mathrm{even}}(3, 7) = 254$ for the cubic girth-`14` Moore bound. -/
@[simp, grind =]
theorem mooreBoundEven_three_seven : mooreBoundEven 3 7 = 254 := by decide

/-- **Cubic girth-`14` Moore lower bound**: every nonempty finite `3`-regular simple graph of
extended girth at least `14` has at least `254` vertices. -/
theorem card_ge_254_of_cubic_egirth_ge_14 {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    (hg : (14 : ℕ∞) ≤ G.egirth) :
    254 ≤ Fintype.card V := by
  have hg' : (2 * (7 : ℕ) : ℕ∞) ≤ G.egirth := by exact_mod_cast hg
  have h := mooreBoundEven_le_card (G := G) (d := 3) (t := 7) (by decide) (by decide)
    (fun v ↦ (hcub v).ge) hg'
  rwa [mooreBoundEven_three_seven] at h

/-- Every `(3, 14)`-graph has order at least `254`. -/
theorem ExistsRegularGirthOfOrder.two_hundred_fifty_four_le {n : ℕ}
    (h : ExistsRegularGirthOfOrder 3 14 n) : 254 ≤ n := by
  obtain ⟨hn, G, _, hreg, hgirth⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have heg : (14 : ℕ∞) ≤ G.egirth :=
    ((girth_eq_iff_egirth_eq (by decide)).mp hgirth).symm.le
  simpa using card_ge_254_of_cubic_egirth_ge_14 hreg heg

/-- No `3`-regular simple graph of girth `14` exists on fewer than `254` vertices. -/
theorem not_existsRegularGirthOfOrder_three_fourteen_of_lt_254 {n : ℕ} (hn : n < 254) :
    ¬ ExistsRegularGirthOfOrder 3 14 n :=
  fun h ↦ hn.not_ge h.two_hundred_fifty_four_le

/-- No `3`-regular simple graph of girth `14` exists on at most `n` vertices when `n < 254`. -/
theorem not_existsCubicGirthFourteenAtMost_of_lt_254 {n : ℕ} (hn : n < 254) :
    ¬ ExistsCubicGirthFourteenAtMost n := by
  rintro ⟨m, hmn, hm⟩
  exact not_existsRegularGirthOfOrder_three_fourteen_of_lt_254 (lt_of_le_of_lt hmn hn) hm

/-- Sharpness of the Moore threshold at `253`: `¬ ExistsCubicGirthFourteenAtMost 253`. -/
theorem not_existsCubicGirthFourteenAtMost_253 : ¬ ExistsCubicGirthFourteenAtMost 253 :=
  not_existsCubicGirthFourteenAtMost_of_lt_254 (by decide)

end MooreLowerBound

/-! ### 3. Erdős--Sachs Upper Bound, Exact-Girth Realization, and Cage Consequences -/

section ErdosSachsAndExactGirth

/-- Concrete evaluation `erdosSachsBound 3 14 = 32760` for cubic graphs of extended girth at least
`14`. -/
@[simp, grind =]
theorem erdosSachsBound_three_fourteen : erdosSachsBound 3 14 = 32760 := by decide

/-- **Erdős--Sachs upper threshold for cubic graphs of extended girth at least `14`**: for every
even `n ≥ 32760`, there exists a `3`-regular simple graph on `Fin n` with `14 ≤ G.egirth`. -/
theorem exists_cubic_fourteen_le_egirth {n : ℕ} (heven : Even n) (hn : 32760 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (14 : ℕ∞) ≤ G.egirth :=
  exists_isRegularOfDegree_and_le_egirth (by decide) (by decide) (heven.mul_left 3)
    (erdosSachsBound_three_fourteen.symm ▸ hn)

@[simps!]
private def pendantGadget {m : ℕ} (H : SimpleGraph (Fin m)) (u v : Fin m) :
    SimpleGraph (Fin m ⊕ Unit) where
  Adj
    | .inl x, .inl y => H.Adj x y ∧ s(x, y) ≠ s(u, v)
    | .inl x, .inr () => x = u ∨ x = v
    | .inr (), .inl x => x = u ∨ x = v
    | .inr (), .inr () => False
  symm.symm
    | .inl _, .inl _, ⟨h, hne⟩ => ⟨h.symm, by rwa [Sym2.eq_swap]⟩
    | .inl _, .inr (), h => h
    | .inr (), .inl _, h => h
    | .inr (), .inr (), h => h
  loopless := ⟨by rintro (x | ⟨⟩) h; exacts [H.loopless.irrefl x h.1, h]⟩

private instance instDecidableRelPendantGadgetAdj {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (u v : Fin m) : DecidableRel (pendantGadget H u v).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (H.Adj x y ∧ s(x, y) ≠ s(u, v)))
  | .inl x, .inr () => inferInstanceAs (Decidable (x = u ∨ x = v))
  | .inr (), .inl x => inferInstanceAs (Decidable (x = u ∨ x = v))
  | .inr (), .inr () => isFalse id

private lemma pendantGadget_swap {m : ℕ} (H : SimpleGraph (Fin m)) (u v : Fin m) :
    pendantGadget H u v = pendantGadget H v u := by
  ext (x | ⟨⟩) (y | ⟨⟩) <;> simp [or_comm, and_comm]

private lemma degree_pendantGadget_inr {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {u v : Fin m} (huv : H.Adj u v) :
    (pendantGadget H u v).degree (.inr ()) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (pendantGadget H u v).neighborFinset (.inr ()) = {.inl u, .inl v} := by
    ext (x | ⟨⟩) <;> simp [mem_neighborFinset]
  rw [heq, Finset.card_pair fun h ↦ huv.ne (Sum.inl.inj h)]

private lemma degree_pendantGadget_inl_left {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {u v : Fin m} (huv : H.Adj u v) (hH : H.IsRegularOfDegree 3) :
    (pendantGadget H u v).degree (.inl u) = 3 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (pendantGadget H u v).neighborFinset (.inl u) =
      insert (.inr ()) (((H.neighborFinset u).erase v).map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (y | ⟨⟩)
    · simp only [mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
        Finset.mem_erase, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
      change (H.Adj u y ∧ s(u, y) ≠ s(u, v)) ↔ y ≠ v ∧ H.Adj u y
      rw [ne_eq, Sym2.eq_iff]
      exact ⟨fun ⟨hadj, hne⟩ ↦ ⟨fun hyv ↦ hne (.inl ⟨rfl, hyv⟩), hadj⟩,
        fun ⟨hyv, hadj⟩ ↦ ⟨hadj, by rintro (⟨_, rfl⟩ | ⟨huv', _⟩); exacts [hyv rfl, huv.ne huv']⟩⟩
    · simp [mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map,
    Finset.card_erase_of_mem ((mem_neighborFinset H u v).mpr huv),
    card_neighborFinset_eq_degree, hH u]

private lemma degree_pendantGadget_inl {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {u v : Fin m} (huv : H.Adj u v) (hH : H.IsRegularOfDegree 3) (x : Fin m) :
    (pendantGadget H u v).degree (.inl x) = 3 := by
  by_cases hxu : x = u
  · subst hxu; exact degree_pendantGadget_inl_left huv hH
  · by_cases hxv : x = v
    · subst hxv
      have hswap := pendantGadget_swap H u x
      have hcongr : (pendantGadget H u x).degree (.inl x) =
          (pendantGadget H x u).degree (.inl x) := by
        simp only [← card_neighborFinset_eq_degree, neighborFinset]
        congr 1; ext z; simp [hswap]
      exact hcongr.trans (degree_pendantGadget_inl_left huv.symm hH)
    · rw [← card_neighborFinset_eq_degree]
      have heq : (pendantGadget H u v).neighborFinset (.inl x) =
          (H.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (y | ⟨⟩)
        · simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
            Sum.inl.injEq, exists_eq_right]
          change (H.Adj x y ∧ s(x, y) ≠ s(u, v)) ↔ H.Adj x y
          rw [ne_eq, Sym2.eq_iff]
          exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj,
            by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exacts [hxu rfl, hxv rfl]⟩⟩
        · simp [mem_neighborFinset, hxu, hxv]
      rw [heq, Finset.card_map, card_neighborFinset_eq_degree, hH x]

private def sumInlUnitEquiv (α : Type*) : α ≃ Set.range (Sum.inl : α → α ⊕ Unit) where
  toFun x := ⟨.inl x, x, rfl⟩
  invFun z := match z.1, z.2 with
    | .inl x, _ => x
    | .inr (), h => False.elim (by rcases h with ⟨_, ⟨⟩⟩)
  left_inv _ := rfl
  right_inv := by rintro ⟨x | ⟨⟩, h⟩; exacts [rfl, False.elim (by rcases h with ⟨_, ⟨⟩⟩)]

private def pendantInlIso {m : ℕ} (H : SimpleGraph (Fin m)) (u v : Fin m) :
    H.deleteEdges {s(u, v)} ≃g
      (pendantGadget H u v).induce (Set.range (Sum.inl : Fin m → Fin m ⊕ Unit)) where
  toEquiv := sumInlUnitEquiv (Fin m)
  map_rel_iff' := by simp [sumInlUnitEquiv, deleteEdges_adj]

private lemma le_egirth_pendantGadget {m ℓ : ℕ} {H : SimpleGraph (Fin m)}
    {u v : Fin m} (huv : H.Adj u v) (hHg : (ℓ : ℕ∞) ≤ H.egirth) :
    (ℓ : ℕ∞) ≤ (pendantGadget H u v).egirth := by
  let P := pendantGadget H u v
  let S : Set (Fin m ⊕ Unit) := Set.range (Sum.inl : Fin m → Fin m ⊕ Unit)
  rw [le_egirth]
  intro w₀ c hc
  by_cases hz : (.inr () : Fin m ⊕ Unit) ∈ c.support
  · have hc₀ : (c.rotate (.inr ()) hz).IsCycle := hc.rotate hz
    have hlen₀ : (c.rotate (.inr ()) hz).length = c.length := c.length_rotate (.inr ()) hz
    generalize c.rotate (.inr ()) hz = c₀ at hc₀ hlen₀
    cases c₀ with
    | nil => exact (hc₀.not_nil Walk.Nil.nil).elim
    | @cons _ w₁ _ h₁ rest =>
      obtain ⟨hrest_path, he₁_not⟩ := (Walk.cons_isCycle_iff rest h₁).mp hc₀
      rcases w₁ with a | ⟨⟩
      · have ha : a = u ∨ a = v := h₁
        have hlen_c : c.length = rest.length + 1 := by
          rw [← hlen₀, Walk.length_cons]
        have hr_path : rest.reverse.IsPath := hrest_path.reverse
        have hr_len : rest.reverse.length = rest.length := rest.length_reverse
        have hr_edges : rest.reverse.edges = rest.edges.reverse := Walk.edges_reverse rest
        generalize rest.reverse = r at hr_path hr_len hr_edges
        cases r with
        | @cons _ w₂ _ h₂ q =>
          obtain ⟨hq_path, hz_not_q⟩ := (Walk.cons_isPath_iff h₂ q).mp hr_path
          rcases w₂ with b | ⟨⟩
          · have hb : b = u ∨ b = v := h₂
            have hab_ne : a ≠ b := fun hab ↦ by
              subst hab
              have hmem_r : s((.inr () : Fin m ⊕ Unit), .inl a) ∈ (Walk.cons h₂ q).edges :=
                List.mem_cons_self
              rw [hr_edges, List.mem_reverse] at hmem_r
              exact he₁_not hmem_r
            have hsym : s(a, b) = s(u, v) := by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hab_ne rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hab_ne rfl).elim
            have habH : H.Adj a b := by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hab_ne rfl).elim
              · exact huv
              · exact huv.symm
              · exact (hab_ne rfl).elim
            have hsupp : ∀ z ∈ q.support, z ∈ S := by
              rintro (x | ⟨⟩) hmem
              · exact ⟨x, rfl⟩
              · exact (hz_not_q hmem).elim
            let qi := q.induce S hsupp
            have hqi_nodup : qi.support.Nodup := by
              have hmap_supp : qi.support.map (Embedding.induce (G := P) S).toHom = q.support :=
                (Walk.support_map (Embedding.induce (G := P) S).toHom qi).symm.trans
                  (congrArg Walk.support (q.map_induce hsupp))
              exact List.Nodup.of_map _ (hmap_supp ▸ hq_path.support_nodup)
            have hqi_path : qi.IsPath := by rw [Walk.isPath_def]; exact hqi_nodup
            let qH : (H.deleteEdges {s(u, v)}).Walk b a :=
              qi.map (pendantInlIso H u v).symm.toHom
            have hqH_path : qH.IsPath :=
              hqi_path.map (f := (pendantInlIso H u v).symm.toHom)
                (pendantInlIso H u v).symm.injective
            let qH' : H.Walk b a := qH.mapLe (deleteEdges_le {s(u, v)})
            have hqH'_path : qH'.IsPath := hqH_path.mapLe _
            have hnot_edge : s(a, b) ∉ qH'.edges := fun hmem ↦ by
              have hmem' : s(a, b) ∈ qH.edges := by simpa [qH', Walk.mapLe] using hmem
              have hsub := qH.edges_subset_edgeSet hmem'
              rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
              exact hsub.2 hsym
            have hcycH : (Walk.cons habH qH').IsCycle :=
              (Walk.cons_isCycle_iff qH' habH).mpr ⟨hqH'_path, hnot_edge⟩
            have hq_len : qH'.length = q.length :=
              (qH.length_map (Hom.ofLE _)).trans
                ((qi.length_map (pendantInlIso H u v).symm.toHom).trans
                  (length_induce_eq q S hsupp))
            have hlen_ge : (Walk.cons habH qH').length ≤ c.length := by
              rw [Walk.length_cons, hq_len, hlen_c, ← hr_len, Walk.length_cons]
              omega
            exact hHg.trans (hcycH.egirth_le_length.trans (by exact_mod_cast hlen_ge))
          · exact (P.loopless.irrefl _ h₂).elim
      · exact (P.loopless.irrefl _ h₁).elim
  · have hsupp : ∀ z ∈ c.support, z ∈ S := by
      rintro (x | ⟨⟩) hmem
      · exact ⟨x, rfl⟩
      · exact (hz hmem).elim
    let ci := c.induce S hsupp
    have hci : ci.IsCycle :=
      Walk.IsCycle.of_map (f := (Embedding.induce (G := P) S).toHom)
        (by rwa [c.map_induce hsupp])
    have hlen : ci.length = c.length := length_induce_eq c S hsupp
    calc (ℓ : ℕ∞)
        ≤ H.egirth := hHg
      _ ≤ (H.deleteEdges {s(u, v)}).egirth := egirth_anti (deleteEdges_le _)
      _ = (P.induce S).egirth := (pendantInlIso H u v).egirth_eq
      _ ≤ ci.length := hci.egirth_le_length
      _ = c.length := by exact_mod_cast hlen

private abbrev PendantCycleVert (g m : ℕ) : Type :=
  Fin g ⊕ (Fin g × (Fin m ⊕ Unit))

@[simps!]
private def pendantCycleGraph (g : ℕ) {m : ℕ} (P : SimpleGraph (Fin m ⊕ Unit)) :
    SimpleGraph (PendantCycleVert g m) where
  Adj
    | .inl i, .inl j => (cycleGraph g).Adj i j
    | .inl i, .inr (j, x) => i = j ∧ x = .inr ()
    | .inr (j, x), .inl i => i = j ∧ x = .inr ()
    | .inr (i, x), .inr (j, y) => i = j ∧ P.Adj x y
  symm.symm
    | .inl _, .inl _, h => (cycleGraph g).adj_symm h
    | .inl _, .inr (_, _), h => h
    | .inr (_, _), .inl _, h => h
    | .inr (_, _), .inr (_, _), ⟨hi, hp⟩ => ⟨hi.symm, P.adj_symm hp⟩
  loopless := ⟨by
    rintro (i | ⟨i, x⟩) h
    exacts [(cycleGraph g).loopless.irrefl i h, P.loopless.irrefl x h.2]⟩

private instance instDecidableRelPendantCycleGraphAdj (g : ℕ) {m : ℕ}
    (P : SimpleGraph (Fin m ⊕ Unit)) [DecidableRel P.Adj] :
    DecidableRel (pendantCycleGraph g P).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph g).Adj i j))
  | .inl i, .inr (j, x) => inferInstanceAs (Decidable (i = j ∧ x = .inr ()))
  | .inr (j, x), .inl i => inferInstanceAs (Decidable (i = j ∧ x = .inr ()))
  | .inr (i, x), .inr (j, y) => inferInstanceAs (Decidable (i = j ∧ P.Adj x y))

private lemma isRegularOfDegree_pendantCycleGraph {g m : ℕ} (hg : 3 ≤ g)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] {u v : Fin m} (huv : H.Adj u v)
    (hH : H.IsRegularOfDegree 3) :
    (pendantCycleGraph g (pendantGadget H u v)).IsRegularOfDegree 3 := by
  let P := pendantGadget H u v
  let C := pendantCycleGraph g P
  rintro (i | ⟨i, x | ⟨⟩⟩)
  · rw [← card_neighborFinset_eq_degree]
    have heq : C.neighborFinset (.inl i) =
        insert (.inr (i, .inr ()))
          (((cycleGraph g).neighborFinset i).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext (j | ⟨j, y⟩) <;> simp [C, mem_neighborFinset, eq_comm]
    have hdeg_cyc : (cycleGraph g).degree i = 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
      exact cycleGraph_degree_three_le
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map,
      card_neighborFinset_eq_degree, hdeg_cyc]
  · rw [← card_neighborFinset_eq_degree]
    have heq : C.neighborFinset (.inr (i, .inl x)) =
        (P.neighborFinset (.inl x)).map
          ⟨fun z ↦ .inr (i, z), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩ := by
      ext (j | ⟨j, y⟩)
      · simp [C, mem_neighborFinset]
      · simp only [mem_neighborFinset, Finset.mem_map]
        change (i = j ∧ P.Adj (.inl x) y) ↔
          ∃ a, P.Adj (.inl x) a ∧ Sum.inr (i, a) = Sum.inr (j, y)
        exact ⟨fun ⟨hij, hadj⟩ ↦ ⟨y, hadj, by rw [hij]⟩,
          fun ⟨z, hadj, hEq⟩ ↦
            have ⟨hij, hzy⟩ := Prod.mk.inj (Sum.inr.inj hEq)
            ⟨hij, hzy ▸ hadj⟩⟩
    rw [heq, Finset.card_map, card_neighborFinset_eq_degree,
      degree_pendantGadget_inl huv hH x]
  · rw [← card_neighborFinset_eq_degree]
    have heq : C.neighborFinset (.inr (i, .inr ())) =
        insert (.inl i) ((P.neighborFinset (.inr ())).map
          ⟨fun z ↦ .inr (i, z), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) := by
      ext (j | ⟨j, y⟩)
      · simp [C, mem_neighborFinset, eq_comm]
      · simp only [mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map]
        change (i = j ∧ P.Adj (.inr ()) y) ↔
          ∃ a, P.Adj (.inr ()) a ∧ Sum.inr (i, a) = Sum.inr (j, y)
        exact ⟨fun ⟨hij, hadj⟩ ↦ ⟨y, hadj, by rw [hij]⟩,
          fun ⟨z, hadj, hEq⟩ ↦
            have ⟨hij, hzy⟩ := Prod.mk.inj (Sum.inr.inj hEq)
            ⟨hij, hzy ▸ hadj⟩⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map,
      card_neighborFinset_eq_degree, degree_pendantGadget_inr huv]

private def pendantFiberSet (g m : ℕ) (i : Fin g) : Set (PendantCycleVert g m) :=
  Set.range fun x : Fin m ⊕ Unit ↦ (.inr (i, x) : PendantCycleVert g m)

private lemma isBridge_pendantCycleGraph {g m : ℕ} (P : SimpleGraph (Fin m ⊕ Unit)) (i : Fin g) :
    (pendantCycleGraph g P).IsBridge s(.inl i, .inr (i, .inr ())) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, _, hd₁, hd₂⟩ := p.exists_boundary_dart (pendantFiberSet g m i)ᶜ
    (by simp [pendantFiberSet]) (by simp [pendantFiberSet])
  rw [Set.mem_compl_iff, Classical.not_not] at hd₂
  obtain ⟨x, hdx⟩ := hd₂
  have hadj := d.adj
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
  obtain ⟨hadjC, hne_e⟩ := hadj
  rw [← hdx] at hadjC hne_e
  rcases hfst : d.fst with j | ⟨j, y⟩
  · rw [hfst] at hadjC hne_e
    obtain ⟨rfl, rfl⟩ := hadjC
    exact hne_e rfl
  · rw [hfst] at hadjC
    obtain ⟨rfl, _⟩ := hadjC
    exact hd₁ ⟨y, hfst.symm⟩

private noncomputable def pendantCycleInlIso (g : ℕ) {m : ℕ} (P : SimpleGraph (Fin m ⊕ Unit)) :
    cycleGraph g ≃g
      (pendantCycleGraph g P).induce (Set.range (Sum.inl : Fin g → PendantCycleVert g m)) where
  toEquiv :=
    { toFun := fun i ↦ ⟨.inl i, i, rfl⟩
      invFun := fun z ↦ z.2.choose
      left_inv := fun i ↦ Sum.inl.inj
        (show (.inl i : PendantCycleVert g m) ∈ Set.range Sum.inl from ⟨i, rfl⟩).choose_spec
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
  map_rel_iff' := by simp

private noncomputable def pendantCycleFiberIso (g : ℕ) {m : ℕ} (P : SimpleGraph (Fin m ⊕ Unit))
    (i : Fin g) : P ≃g (pendantCycleGraph g P).induce (pendantFiberSet g m i) where
  toEquiv :=
    { toFun := fun x ↦ ⟨.inr (i, x), x, rfl⟩
      invFun := fun z ↦ z.2.choose
      left_inv := fun x ↦ (Prod.mk.inj (Sum.inr.inj
        (show (.inr (i, x) : PendantCycleVert g m) ∈ pendantFiberSet g m i from
          ⟨x, rfl⟩).choose_spec)).2
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
  map_rel_iff' := by simp

private lemma egirth_pendantCycleGraph {g m : ℕ} (hg : 3 ≤ g) {P : SimpleGraph (Fin m ⊕ Unit)}
    (hPg : (g : ℕ∞) ≤ P.egirth) :
    (pendantCycleGraph g P).egirth = g := by
  let C := pendantCycleGraph g P
  have embCyc : cycleGraph g ↪g C := ⟨⟨Sum.inl, Sum.inl_injective⟩, by simp [C]⟩
  refine le_antisymm
    (embCyc.isContained.egirth_le.trans_eq (egirth_cycleGraph_of_three_le hg)) ?_
  rw [le_egirth]
  rintro (i₀ | ⟨i₀, x₀⟩) c hc
  · let S : Set (PendantCycleVert g m) := Set.range (Sum.inl : Fin g → PendantCycleVert g m)
    have hsupp : ∀ z ∈ c.support, z ∈ S := by
      rintro (j | ⟨j, y⟩) hz
      · exact ⟨j, rfl⟩
      · obtain ⟨d, hd_mem, ⟨k, hk⟩, hd₂⟩ := (c.takeUntil (.inr (j, y)) hz).exists_boundary_dart
          S ⟨i₀, rfl⟩ (by simp [S])
        have hadj := d.adj
        rcases hsnd : d.snd with l | ⟨l, w⟩
        · exact (hd₂ ⟨l, hsnd.symm⟩).elim
        · rw [← hk, hsnd] at hadj
          obtain ⟨rfl, rfl⟩ := hadj
          have hedge_take : d.edge ∈ (c.takeUntil (.inr (j, y)) hz).edges :=
            List.mem_map_of_mem hd_mem
          have hedge_c : d.edge ∈ c.edges := by
            have happ := congrArg Walk.edges (c.take_spec hz)
            rw [Walk.edges_append] at happ
            exact happ ▸ List.mem_append_left _ hedge_take
          have hdeq : d.edge = s(.inl k, .inr (k, .inr ())) := by
            change s(d.fst, d.snd) = _
            rw [← hk, hsnd]
          exact ((isBridge_pendantCycleGraph P k).notMem_edges_of_isCycle hc
            (hdeq ▸ hedge_c)).elim
    let ci := c.induce S hsupp
    have hci : ci.IsCycle :=
      Walk.IsCycle.of_map (f := (Embedding.induce (G := C) S).toHom)
        (by rwa [c.map_induce hsupp])
    have hlen : ci.length = c.length := length_induce_eq c S hsupp
    calc (g : ℕ∞)
        = (cycleGraph g).egirth := (egirth_cycleGraph_of_three_le hg).symm
      _ = (C.induce S).egirth := (pendantCycleInlIso g P).egirth_eq
      _ ≤ ci.length := hci.egirth_le_length
      _ = c.length := by exact_mod_cast hlen
  · have hsupp : ∀ z ∈ c.support, z ∈ pendantFiberSet g m i₀ := by
      intro z hz
      by_contra hz_not
      obtain ⟨d, hd_mem, ⟨y, hy⟩, hd₂⟩ := (c.takeUntil z hz).exists_boundary_dart
        (pendantFiberSet g m i₀) ⟨x₀, rfl⟩ hz_not
      have hadj := d.adj
      rcases hsnd : d.snd with l | ⟨l, w⟩
      · rw [← hy, hsnd] at hadj
        obtain ⟨rfl, rfl⟩ := hadj
        have hedge_take : d.edge ∈ (c.takeUntil z hz).edges := List.mem_map_of_mem hd_mem
        have hedge_c : d.edge ∈ c.edges := by
          have happ := congrArg Walk.edges (c.take_spec hz)
          rw [Walk.edges_append] at happ
          exact happ ▸ List.mem_append_left _ hedge_take
        have hdeq : d.edge = s(.inl l, .inr (l, .inr ())) := by
          change s(d.fst, d.snd) = _
          rw [← hy, hsnd, Sym2.eq_swap]
        exact (isBridge_pendantCycleGraph P l).notMem_edges_of_isCycle hc (hdeq ▸ hedge_c)
      · rw [← hy, hsnd] at hadj
        exact hd₂ ⟨w, hadj.1 ▸ hsnd.symm⟩
    let ci := c.induce (pendantFiberSet g m i₀) hsupp
    have hci : ci.IsCycle :=
      Walk.IsCycle.of_map (f := (Embedding.induce (G := C) _).toHom)
        (by rwa [c.map_induce hsupp])
    have hlen : ci.length = c.length := length_induce_eq c _ hsupp
    calc (g : ℕ∞)
        ≤ P.egirth := hPg
      _ = (C.induce (pendantFiberSet g m i₀)).egirth := (pendantCycleFiberIso g P i₀).egirth_eq
      _ ≤ ci.length := hci.egirth_le_length
      _ = c.length := by exact_mod_cast hlen

/-- **Subdivided-edge pendant-cycle construction**: for every `g ≥ 3`, there exists a `3`-regular
simple graph of exact girth `g` on `g * (erdosSachsBound 3 (g + 1) + 2)` vertices. -/
theorem existsRegularGirthOfOrder_three_pendantCycle {g : ℕ} (hg : 3 ≤ g) :
    ExistsRegularGirthOfOrder 3 g (g * (erdosSachsBound 3 (g + 1) + 2)) := by
  set m := erdosSachsBound 3 (g + 1)
  have hm_pos : 0 < m := erdosSachsBound_pos (by decide) (by omega)
  obtain ⟨H, _, hHreg, hHgirth⟩ := exists_isRegularOfDegree_and_le_egirth (k := 3) (ℓ := g + 1)
    (n := m) (by decide) (by omega) ((even_erdosSachsBound 3 (g + 1)).mul_left 3) le_rfl
  let u : Fin m := ⟨0, hm_pos⟩
  obtain ⟨v, hv⟩ : (H.neighborFinset u).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hHreg u]; decide)
  have huv : H.Adj u v := (mem_neighborFinset H u v).mp hv
  let C := pendantCycleGraph g (pendantGadget H u v)
  have hCreg : C.IsRegularOfDegree 3 := isRegularOfDegree_pendantCycleGraph hg huv hHreg
  have hPgirth : (g : ℕ∞) ≤ (pendantGadget H u v).egirth :=
    le_trans (by exact_mod_cast (by omega : g ≤ g + 1))
      (le_egirth_pendantGadget huv hHgirth)
  have hCgirth : C.girth = g :=
    (girth_eq_iff_egirth_eq (by omega)).mpr (egirth_pendantCycleGraph hg hPgirth)
  have : Nonempty (PendantCycleVert g m) := ⟨.inl ⟨0, by omega⟩⟩
  have hcard : Fintype.card (PendantCycleVert g m) = g * (m + 2) := by
    simp [PendantCycleVert]; ring
  exact hcard ▸ ExistsRegularGirthOfOrder.of_fintype hCreg hCgirth

/-- **Unconditional exact-girth cubic existence**: for every `g ≥ 3`, there exists `n : ℕ` such
that `ExistsRegularGirthOfOrder 3 g n` holds. -/
theorem exists_existsRegularGirthOfOrder_three {g : ℕ} (hg : 3 ≤ g) :
    ∃ n : ℕ, ExistsRegularGirthOfOrder 3 g n :=
  ⟨_, existsRegularGirthOfOrder_three_pendantCycle hg⟩

/-- Unconditional existence of a finite `3`-regular simple graph of exact girth `14`. -/
theorem exists_cubicGirthFourteen : ∃ n : ℕ, ExistsRegularGirthOfOrder 3 14 n :=
  exists_existsRegularGirthOfOrder_three (by decide)

/-- For `g < 3`, no `(3, g)`-graph exists and `cubicCageOrder g = 0`. -/
theorem cubicCageOrder_eq_zero_of_lt_three {g : ℕ} (hg : g < 3) : cubicCageOrder g = 0 := by
  rw [cubicCageOrder_def]
  have hemp : {n : ℕ | ExistsRegularGirthOfOrder 3 g n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ hg.not_ge (hn.three_le_girth (by decide))
  rw [hemp, Nat.sInf_empty]

/-- **Attainment of the cubic cage order**: for every `g ≥ 3`, a `3`-regular simple graph of girth
`g` exists on `cubicCageOrder g` vertices. -/
theorem existsRegularGirthOfOrder_cubicCageOrder {g : ℕ} (hg : 3 ≤ g) :
    ExistsRegularGirthOfOrder 3 g (cubicCageOrder g) := by
  have hne : {n : ℕ | ExistsRegularGirthOfOrder 3 g n}.Nonempty :=
    exists_existsRegularGirthOfOrder_three hg
  exact Nat.sInf_mem hne

/-- Minimality of `PaperLib.SimpleGraph.cubicCageOrder`: every `(3, g)`-graph has order at least
`cubicCageOrder g`. -/
theorem cubicCageOrder_le {g n : ℕ} (h : ExistsRegularGirthOfOrder 3 g n) :
    cubicCageOrder g ≤ n :=
  Nat.sInf_le h

/-- For `g ≥ 3`, `cubicCageOrder g` is the least element of
`{n : ℕ | ExistsRegularGirthOfOrder 3 g n}`. -/
theorem isLeast_cubicCageOrder {g : ℕ} (hg : 3 ≤ g) :
    IsLeast {n : ℕ | ExistsRegularGirthOfOrder 3 g n} (cubicCageOrder g) :=
  ⟨existsRegularGirthOfOrder_cubicCageOrder hg, fun _ hn ↦ cubicCageOrder_le hn⟩

/-- For every `g ≥ 3`, the cubic cage order `cubicCageOrder g` is even. -/
theorem even_cubicCageOrder {g : ℕ} (hg : 3 ≤ g) : Even (cubicCageOrder g) :=
  (existsRegularGirthOfOrder_cubicCageOrder hg).even_of_three

/-- Unconditional Moore lower bound on the `(3, 14)`-cage order: `254 ≤ cubicCageOrder 14`. -/
theorem two_hundred_fifty_four_le_cubicCageOrder_fourteen : 254 ≤ cubicCageOrder 14 :=
  (existsRegularGirthOfOrder_cubicCageOrder (by decide)).two_hundred_fifty_four_le

/-- Exact threshold characterization: a `(3, 14)`-graph of order at most `n` exists if and only if
`cubicCageOrder 14 ≤ n`. -/
theorem existsCubicGirthFourteenAtMost_iff_cubicCageOrder_le {n : ℕ} :
    ExistsCubicGirthFourteenAtMost n ↔ cubicCageOrder 14 ≤ n :=
  ⟨fun ⟨_, hmn, hm⟩ ↦ (cubicCageOrder_le hm).trans hmn,
    fun h ↦ ⟨cubicCageOrder 14, h, existsRegularGirthOfOrder_cubicCageOrder (by decide)⟩⟩

end ErdosSachsAndExactGirth

/-! ### 4. Exact Small-Girth Cubic Moore Cage Benchmarks -/

section SmallCageBenchmarks

/-- Complete graph $K_4$ witnesses `ExistsRegularGirthOfOrder 3 3 4`. -/
theorem existsRegularGirthOfOrder_three_three_four : ExistsRegularGirthOfOrder 3 3 4 :=
  ⟨by decide, ⊤, inferInstance, degree_top_fin_four,
    (girth_eq_iff_egirth_eq (by decide)).mpr egirth_top_fin_four⟩

/-- Exact `(3, 3)`-cage order: `cubicCageOrder 3 = 4`. -/
@[simp, grind =]
theorem cubicCageOrder_three : cubicCageOrder 3 = 4 := by
  refine le_antisymm (cubicCageOrder_le existsRegularGirthOfOrder_three_three_four) ?_
  obtain ⟨hn, G, _, hreg, hgirth⟩ := existsRegularGirthOfOrder_cubicCageOrder (by decide : 3 ≤ 3)
  have : Nonempty (Fin (cubicCageOrder 3)) := ⟨⟨0, hn⟩⟩
  have heg : (2 * (1 : ℕ) + 1 : ℕ∞) ≤ G.egirth := by
    rw [(girth_eq_iff_egirth_eq (by decide)).mp hgirth]; decide
  have hmoore := mooreBoundOdd_le_card (G := G) (d := 3) (t := 1) (fun v ↦ (hreg v).ge) heg
  simpa [mooreBoundOdd_three_one] using hmoore

/-- Complete bipartite graph $K_{3,3}$ witnesses `ExistsRegularGirthOfOrder 3 4 6`. -/
theorem existsRegularGirthOfOrder_three_four_six : ExistsRegularGirthOfOrder 3 4 6 := by
  classical
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hgirth : (completeBipartiteGraph (Fin 3) (Fin 3)).girth = 4 :=
    (girth_eq_iff_egirth_eq (by decide)).mpr egirth_completeBipartiteGraph_fin_three_three
  exact hcard ▸ ExistsRegularGirthOfOrder.of_fintype
    degree_completeBipartiteGraph_fin_three_three hgirth

/-- Exact `(3, 4)`-cage order: `cubicCageOrder 4 = 6`. -/
@[simp, grind =]
theorem cubicCageOrder_four : cubicCageOrder 4 = 6 := by
  refine le_antisymm (cubicCageOrder_le existsRegularGirthOfOrder_three_four_six) ?_
  obtain ⟨hn, G, _, hreg, hgirth⟩ := existsRegularGirthOfOrder_cubicCageOrder (by decide : 3 ≤ 4)
  have : Nonempty (Fin (cubicCageOrder 4)) := ⟨⟨0, hn⟩⟩
  have heg : (2 * (2 : ℕ) : ℕ∞) ≤ G.egirth := by
    rw [(girth_eq_iff_egirth_eq (by decide)).mp hgirth]; decide
  have hmoore := mooreBoundEven_le_card (G := G) (d := 3) (t := 2) (by decide) (by decide)
    (fun v ↦ (hreg v).ge) heg
  simpa [mooreBoundEven_three_two] using hmoore

/-- The $14$-vertex Heawood Levi graph of the Fano plane witnesses
`ExistsRegularGirthOfOrder 3 6 14`. -/
theorem existsRegularGirthOfOrder_three_six_fourteen : ExistsRegularGirthOfOrder 3 6 14 := by
  obtain ⟨hreg, _, heg, _, hcard, _⟩ := Configuration.heawoodGraph_isRegular_and_mooreBound
  have hgirth : (Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine).girth = 6 :=
    (girth_eq_iff_egirth_eq (by decide)).mpr heg
  exact hcard ▸ ExistsRegularGirthOfOrder.of_fintype hreg hgirth

/-- Exact `(3, 6)`-cage order: `cubicCageOrder 6 = 14`. -/
@[simp, grind =]
theorem cubicCageOrder_six : cubicCageOrder 6 = 14 := by
  refine le_antisymm (cubicCageOrder_le existsRegularGirthOfOrder_three_six_fourteen) ?_
  obtain ⟨hn, G, _, hreg, hgirth⟩ := existsRegularGirthOfOrder_cubicCageOrder (by decide : 3 ≤ 6)
  have : Nonempty (Fin (cubicCageOrder 6)) := ⟨⟨0, hn⟩⟩
  have heg : (2 * (3 : ℕ) : ℕ∞) ≤ G.egirth := by
    rw [(girth_eq_iff_egirth_eq (by decide)).mp hgirth]; decide
  have hmoore := mooreBoundEven_le_card (G := G) (d := 3) (t := 3) (by decide) (by decide)
    (fun v ↦ (hreg v).ge) heg
  simpa [mooreBoundEven_three_three] using hmoore

end SmallCageBenchmarks

end PaperLib.SimpleGraph
