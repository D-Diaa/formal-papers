module

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Red-Blue Dominating Set: Kernelization and Compression Lower Bound

Textbook definition and compression lower bound for **Red-Blue Dominating Set** (`RBDS`)
parameterized by the number of terminals `|T|`, under standard Lean axioms, following Dom,
Lokshtanov, and Saurabh (2014) and Fomin, Lokshtanov, Saurabh, and Zehavi (2019, Theorem 15.18).

An instance `(terminals, sources, edges, k)` of `RBDS` consists of two disjoint finite vertex sets
`T` (terminals) and `S` (sources / nonterminals), a set of bipartite edges between `T` and `S`, and
an integer `k`; it is a yes-instance if there exists `X ⊆ S` with `|X| ≤ k` such that every
`t ∈ T` has at least one neighbor in `X`.

We construct an OR-cross-composition from `ThreeExactCover` (`Cslib.Complexity.ThreeExactCover`,
proved NP-complete in `CslibFrontier.Computability.Complexity.Problems.ThreeExactCover`) into
`RBDS` parameterized by `|T|`:

Given a nonempty list `l = [C_0, …, C_{r-1}]` of `3`-uniform families sharing common universe size
`|U| = 3 * m` (`m ≥ 1`), renumber each family's universe `U_i` onto `{0, …, 3 * m - 1}`, let
`b = ⌊log₂ r⌋ + 1` (so `r < 2 ^ b`), and set budget `k = m`:

* Sources: one source `src(i, j)` for each entry `C_i` (`i < r`) and triple `e_{i,j} ∈ C_i`.
* Terminals (`|T| = 3 * m + (3 * m) ^ 2 * b`):
  1. `3 * m` universe terminals `uTerm(u)` (`u < 3 * m`), adjacent to `src(i, j)` iff
     `u ∈ e_{i,j}`;
  2. `(3 * m) ^ 2 * b` bit-agreement terminals `bTerm(a, c, p)` (`a, c < 3 * m`, `p < b`), adjacent
     to `src(i, j)` iff `(a ∈ e_{i,j} ∧ testBit i p = true) ∨ (c ∈ e_{i,j} ∧ testBit i p = false)`.

Any set `X` of at most `m` sources dominating all `3 * m` universe terminals must have cardinality
`m` and partition `{0, …, 3 * m - 1}` into pairwise disjoint `3`-sets. Hence for any two elements
`a, c < 3 * m`, `bTerm(a, c, p)` and `bTerm(c, a, p)` are touched only by the unique source covering
`a` and the unique source covering `c`, forcing their instance indices to agree on every bit
`p < b`, so all `m` chosen triples belong to a single entry `C_{i*}` and form an exact cover of
`C_{i*}`. By Bodlaender–Jansen–Kratsch (`not_hasPolyCompression_of_orCrossComposes`), `RBDS`
parameterized by `|T|` admits no polynomial compression (and hence no polynomial kernel) unless
`coNP ⊆ NP/poly` (and `PH = Σ₃^p`).

## Main definitions

* `PaperLib.Computability.RBDSInstance`, `PaperLib.Computability.encRBDS`,
  `PaperLib.Computability.RBDS`: Red-Blue Dominating Set instances, encoding, and decision
  language.
* `PaperLib.Computability.RBDSInstance.terminalCard`: the terminal-count parameter `|T|`.
* `PaperLib.Computability.threeExactCoverToRBDS`: the OR-cross-composition from `ThreeExactCover`
  into `RBDS`.

## Main results

* `PaperLib.Computability.orCrossComposes_threeExactCover_rbds`: `ThreeExactCover`
  OR-cross-composes into `(RBDS, terminalCard)`.
* `PaperLib.Computability.not_hasPolyCompression_rbds`,
  `PaperLib.Computability.not_hasPolyKernel_rbds`,
  `PaperLib.Computability.coNP_subset_NPPoly_of_hasPolyCompression_rbds`,
  `PaperLib.Computability.not_hasPolyCompression_rbds_of_PH_ne_SigmaP_three`: `RBDS` parameterized
  by `|T|` admits no polynomial compression or polynomial kernel unless `coNP ⊆ NP/poly` (and
  `PH = Σ₃^p`).

## References

* F. V. Fomin, D. Lokshtanov, S. Saurabh, and M. Zehavi, *Kernelization: Theory of Parameterized
  Preprocessing*, Cambridge University Press, 2019, Chapter 15 (Theorem 15.18),
  doi:10.1017/9781107415157.
* M. Dom, D. Lokshtanov, and S. Saurabh, *Kernelization lower bounds through colors and IDs*, ACM
  Trans. Algorithms 11 (2014), no. 2, Art. 13, doi:10.1145/2650261.
* H. L. Bodlaender, B. M. P. Jansen, and S. Kratsch, *Kernelization lower bounds by
  cross-composition*, SIAM J. Discrete Math. 28 (2014), no. 1, 277–305, doi:10.1137/120880240.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Red-Blue Dominating Set problem and encoding -/

/-- Named abbreviation for lists of binary-encoded vertices in `ℕ`. -/
abbrev encNatVertexList : List ℕ ↪ List Bool := encList encNat

/-- Named abbreviation for lists of binary-encoded edges `(t, s) ∈ ℕ × ℕ`. -/
abbrev encNatEdgeList : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

/-- An instance `(terminals, sources, edges, k)` of **Red-Blue Dominating Set** (`RBDS`),
representing a bipartite graph `G = (T ∪ S, E)` with terminals `T`, sources `S`, bipartite edges
`E ⊆ T × S`, and source budget `k`. -/
@[ext]
structure RBDSInstance where
  /-- Terminal vertices `T` that must each be dominated by at least one chosen source. -/
  terminals : List ℕ
  /-- Source (nonterminal) vertices `S` from which the dominating subset `X ⊆ S` is selected. -/
  sources : List ℕ
  /-- Bipartite edges `(t, s)` between terminals `t ∈ T` and sources `s ∈ S`. -/
  edges : List (ℕ × ℕ)
  /-- Maximum cardinality `k` of the selected source subset `X ⊆ S`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RBDSInstance`: framed lists of terminals, sources, and edges, plus binary
budget `k`. -/
enc_structure encRBDS : RBDSInstance where
  terminals : encNatVertexList,
  sources : encNatVertexList,
  edges : encNatEdgeList,
  k : encNat

attribute [fun_prop] encRBDS_terminals_polyTime encRBDS_sources_polyTime
  encRBDS_edges_polyTime encRBDS_k_polyTime encRBDS_mk_polyTime

/-- The terminal-set cardinality parameter `|T|` of an `RBDSInstance`. -/
@[expose] def RBDSInstance.terminalCard (I : RBDSInstance) : ℕ :=
  I.terminals.toFinset.card

/-- Bipartite adjacency predicate of `I : RBDSInstance`: `t` is a declared terminal, `s` is a
declared source, and `(t, s)` (or `(s, t)`) appears in `I.edges`. -/
def RBDSInstance.Adj (I : RBDSInstance) (t s : ℕ) : Prop :=
  t ∈ I.terminals ∧ s ∈ I.sources ∧ ((t, s) ∈ I.edges ∨ (s, t) ∈ I.edges)

/-- Computable Boolean adjacency test between terminal `t` and source `s` in `I : RBDSInstance`. -/
@[expose] def RBDSInstance.adjBool (I : RBDSInstance) (t s : ℕ) : Bool :=
  decide (t ∈ I.terminals) && decide (s ∈ I.sources) &&
    (decide ((t, s) ∈ I.edges) || decide ((s, t) ∈ I.edges))

/-- Exact equivalence between `RBDSInstance.adjBool` and `RBDSInstance.Adj`. -/
theorem RBDSInstance.adjBool_eq_true_iff (I : RBDSInstance) (t s : ℕ) :
    I.adjBool t s = true ↔ I.Adj t s := by
  simp [RBDSInstance.adjBool, RBDSInstance.Adj, and_assoc]

/-- **Red-Blue Dominating Set** (`RBDS`): bipartite instances `G = (T ∪ S, E)` (with `T` and `S`
disjoint) admitting a subset `X ⊆ S` with `|X| ≤ k` such that every terminal `t ∈ T` is adjacent to
at least one source `s ∈ X`. -/
def RBDS : Set RBDSInstance :=
  { I | Disjoint I.terminals.toFinset I.sources.toFinset ∧
      ∃ X : Finset ℕ, (∀ s ∈ X, s ∈ I.sources) ∧ X.card ≤ I.k ∧
        ∀ t ∈ I.terminals, ∃ s ∈ X, I.Adj t s }

/-- Logical characterization of membership in `RBDS`. -/
theorem mem_rbds_iff {I : RBDSInstance} :
    I ∈ RBDS ↔
      Disjoint I.terminals.toFinset I.sources.toFinset ∧
        ∃ X : Finset ℕ, (∀ s ∈ X, s ∈ I.sources) ∧ X.card ≤ I.k ∧
          ∀ t ∈ I.terminals, ∃ s ∈ X, I.Adj t s :=
  Iff.rfl

/-- Canonical yes-instance of `RBDS` (`T = ∅`, `S = ∅`, `E = ∅`, `k = 0`). -/
def rbdsYesInstance : RBDSInstance := ⟨[], [], [], 0⟩

/-- Canonical no-instance of `RBDS` (`T = {0}`, `S = {1}`, `E = ∅`, `k = 0`). -/
def rbdsNoInstance : RBDSInstance := ⟨[0], [1], [], 0⟩

/-- `rbdsYesInstance` belongs to `RBDS`. -/
theorem rbdsYesInstance_mem : rbdsYesInstance ∈ RBDS :=
  ⟨by decide, ∅, by simp [rbdsYesInstance], by decide, by simp [rbdsYesInstance]⟩

/-- `rbdsNoInstance` does not belong to `RBDS`. -/
theorem rbdsNoInstance_not_mem : rbdsNoInstance ∉ RBDS := by
  rintro ⟨_, X, _, hcard, hdom⟩
  obtain ⟨s, hsX, hadj⟩ := hdom 0 (by simp [rbdsNoInstance])
  simp [rbdsNoInstance, RBDSInstance.Adj] at hadj

/-! ### 2. OR-cross-composition from `ThreeExactCover` into `(RBDS, |T|)` -/

private def isTripleBool (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

private lemma isTripleBool_iff (S : List ℕ) :
    isTripleBool S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [isTripleBool, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

private def allTriples (C : List (List ℕ)) : Bool :=
  C.all isTripleBool

private lemma allTriples_iff (C : List (List ℕ)) :
    allTriples C = true ↔ ∀ S ∈ C, S.length = 3 ∧ S.Nodup := by
  simp [allTriples, isTripleBool_iff]

private def distinctUniverse (C : List (List ℕ)) : List ℕ :=
  C.flatten.eraseDupsBy (· == ·)

private lemma nodup_distinctUniverse (C : List (List ℕ)) : (distinctUniverse C).Nodup := by
  simpa [distinctUniverse, beq_eq_decide] using List.nodup_eraseDupsBy_eq C.flatten

private lemma mem_distinctUniverse {C : List (List ℕ)} {u : ℕ} :
    u ∈ distinctUniverse C ↔ u ∈ C.flatten := by
  simpa [distinctUniverse, beq_eq_decide] using List.mem_eraseDupsBy_eq (l := C.flatten) (a := u)

private lemma length_distinctUniverse_le (C : List (List ℕ)) :
    (distinctUniverse C).length ≤ (encNatSetList C).length := by
  have h1 : (distinctUniverse C).length ≤ C.flatten.length := by
    rw [← List.toFinset_card_of_nodup (nodup_distinctUniverse C)]
    have heq : (distinctUniverse C).toFinset = C.flatten.toFinset := by
      ext u; simp [mem_distinctUniverse]
    rw [heq]
    exact List.toFinset_card_le C.flatten
  have h2 : ∀ L : List (List ℕ), L.flatten.length ≤ (encNatSetList L).length := by
    intro L
    induction L with
    | nil => simp
    | cons S rest ih =>
        rw [List.flatten_cons, List.length_append]
        have hS : S.length ≤ (encList encNat S).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) S
        change S.length + rest.flatten.length ≤ (encList (encList encNat) (S :: rest)).length
        rw [encList_cons, List.length_append, length_frame]
        have hih : rest.flatten.length ≤ (encList (encList encNat) rest).length := ih
        omega
  exact h1.trans (h2 C)

/-- Even-encoded universe terminal `u < U`. -/
private def uTerm (u : ℕ) : ℕ := 4 * u

/-- Even-encoded bit-agreement terminal `(a, c, p)` disjoint from `uTerm`. -/
private def bTerm (a c p : ℕ) : ℕ := 4 * Nat.pair a (Nat.pair c p) + 2

/-- Odd-encoded source vertex for instance `i` and triple index `j`, disjoint from all terminals. -/
private def srcVert (i j : ℕ) : ℕ := 2 * Nat.pair i j + 1

private lemma uTerm_injective : Function.Injective uTerm := fun _ _ h ↦ by dsimp [uTerm] at h; omega

private lemma bTerm_injective {a₁ c₁ p₁ a₂ c₂ p₂ : ℕ}
    (h : bTerm a₁ c₁ p₁ = bTerm a₂ c₂ p₂) : a₁ = a₂ ∧ c₁ = c₂ ∧ p₁ = p₂ := by
  dsimp [bTerm] at h
  have hp : Nat.pair a₁ (Nat.pair c₁ p₁) = Nat.pair a₂ (Nat.pair c₂ p₂) := by omega
  have h1 := Nat.pair_eq_pair.mp hp
  have h2 := Nat.pair_eq_pair.mp h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

private lemma uTerm_ne_bTerm (u a c p : ℕ) : uTerm u ≠ bTerm a c p := by
  dsimp [uTerm, bTerm]; omega

private lemma uTerm_ne_srcVert (u i j : ℕ) : uTerm u ≠ srcVert i j := by
  dsimp [uTerm, srcVert]; omega

private lemma bTerm_ne_srcVert (a c p i j : ℕ) : bTerm a c p ≠ srcVert i j := by
  dsimp [bTerm, srcVert]; omega

private lemma srcVert_injective {i₁ j₁ i₂ j₂ : ℕ} (h : srcVert i₁ j₁ = srcVert i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  dsimp [srcVert] at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Number of bits `b` needed so that every index `i < len` is uniquely determined by its bits
`0, …, b - 1` via repeated halving `(i / 2 ^ p) % 2`. Computed directly by structural bit length
`len.size` (`len < 2 ^ len.size` and `len.size = ⌊log₂ len⌋ + 1` for `len ≥ 1`). -/
private def bitCount (len : ℕ) : ℕ := len.size

private lemma lt_two_pow_bitCount (len : ℕ) : len < 2 ^ bitCount len :=
  Nat.lt_size_self len

private lemma bitCount_le_log_add_one (len : ℕ) :
    bitCount len ≤ Nat.log 2 len + 1 := by
  dsimp [bitCount]
  rw [Nat.size_le]
  exact Nat.lt_pow_succ_log_self (by decide) len

private lemma eq_of_testBit_lt_bitCount {len i₁ i₂ : ℕ} (h1 : i₁ < len) (h2 : i₂ < len)
    (hbits : ∀ p < bitCount len, i₁.testBit p = i₂.testBit p) : i₁ = i₂ := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < bitCount len
  · exact hbits p hp
  · have hpow : 2 ^ bitCount len ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt := lt_two_pow_bitCount len
    rw [Nat.testBit_eq_false_of_lt (by omega : i₁ < 2 ^ p),
      Nat.testBit_eq_false_of_lt (by omega : i₂ < 2 ^ p)]

/-- All bit-agreement triples `(a, c, p)` for `a, c < uSize` and `p < b`. -/
private def bitTriples (uSize b : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range uSize).flatMap fun a ↦
    (List.range uSize).flatMap fun c ↦
      (List.range b).map fun p ↦ ((a, c), p)

private lemma mem_bitTriples {uSize b : ℕ} {q : (ℕ × ℕ) × ℕ} :
    q ∈ bitTriples uSize b ↔ q.1.1 < uSize ∧ q.1.2 < uSize ∧ q.2 < b := by
  rcases q with ⟨⟨a, c⟩, p⟩
  simp only [bitTriples, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, ha, _, hc, _, hp, ⟨rfl, rfl⟩, rfl⟩ ↦ ⟨ha, hc, hp⟩,
    fun ⟨ha, hc, hp⟩ ↦ ⟨a, ha, c, hc, p, hp, ⟨rfl, rfl⟩, rfl⟩⟩

private lemma length_bitTriples (uSize b : ℕ) :
    (bitTriples uSize b).length = uSize * (uSize * b) := by
  simp [bitTriples, List.length_flatMap]

/-- Renumber a triple `S ⊆ C.flatten` onto indices in `0, …, |distinctUniverse C| - 1`. -/
private def renumberTriple (U S : List ℕ) : List ℕ :=
  S.map fun x ↦ U.idxOf x

/-- Edges emitted for a single triple `S` at index `j` of instance `C` (at list index `i`). -/
private def tripleEdges (uSize b i j : ℕ) (U S : List ℕ) : List (ℕ × ℕ) :=
  let e := renumberTriple U S
  let s := srcVert i j
  let uEdges := e.map fun u ↦ (uTerm u, s)
  let bEdges := ((bitTriples uSize b).filter fun q ↦
      (decide (q.1.1 ∈ e) && i.testBit q.2) ||
      (decide (q.1.2 ∈ e) && !i.testBit q.2)).map fun q ↦ (bTerm q.1.1 q.1.2 q.2, s)
  uEdges ++ bEdges

/-- Main RBDS graph constructed for a nonempty list `l` of `3`-uniform instances of common universe
size `uSize = 3 * m` (`m ≥ 1`). -/
private def crossRBDSMain (l : List (List (List ℕ))) : RBDSInstance :=
  let C0 := l.headD []
  let uSize := (distinctUniverse C0).length
  let b := bitCount l.length
  let terms := ((List.range uSize).map uTerm) ++
    ((bitTriples uSize b).map fun q ↦ bTerm q.1.1 q.1.2 q.2)
  let srcs := l.zipIdx.flatMap fun ci ↦
    ci.1.zipIdx.map fun sj ↦ srcVert ci.2 sj.2
  let edgs := l.zipIdx.flatMap fun ci ↦
    let U := distinctUniverse ci.1
    ci.1.zipIdx.flatMap fun sj ↦ tripleEdges uSize b ci.2 sj.2 U sj.1
  ⟨terms, srcs, edgs, uSize / 3⟩

/-- **OR-cross-composition from `ThreeExactCover` into `RBDS` parameterized by `|T|`** (Fomin,
Lokshtanov, Saurabh, and Zehavi 2019, Theorem 15.18). -/
def threeExactCoverToRBDS (l : List (List (List ℕ))) : RBDSInstance :=
  let C0 := l.headD []
  if !allTriples C0 then rbdsNoInstance
  else
    let uSize := (distinctUniverse C0).length
    if uSize == 0 then rbdsYesInstance
    else if uSize % 3 != 0 then rbdsNoInstance
    else crossRBDSMain l

/-- Parameter bound on `threeExactCoverToRBDS`: when every `C ∈ l` (`l ≠ []`) has encoded length at
most `n`, `|T| ≤ 12 * (n + ⌊log₂ |l|⌋ + 1) ^ 3`. -/
theorem threeExactCoverToRBDS_terminalCard_le (n : ℕ) (l : List (List (List ℕ))) (hl : l ≠ [])
    (hlen : ∀ C ∈ l, (encNatSetList C).length ≤ n) :
    (threeExactCoverToRBDS l).terminalCard ≤ 12 * (n + Nat.log 2 l.length + 1) ^ 3 := by
  obtain ⟨C0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  have huLe : (distinctUniverse C0).length ≤ n :=
    (length_distinctUniverse_le C0).trans (hlen C0 List.mem_cons_self)
  have hbLe : bitCount (C0 :: rest).length ≤ Nat.log 2 (C0 :: rest).length + 1 :=
    bitCount_le_log_add_one (C0 :: rest).length
  set M := n + Nat.log 2 (C0 :: rest).length + 1
  have h1M3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
  have h1M : M ≤ M ^ 3 := by
    have h1 : 1 ≤ M * M := Nat.mul_le_mul (by omega : 1 ≤ M) (by omega : 1 ≤ M)
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * (M * M) := Nat.mul_le_mul_left M h1
      _ = M ^ 3 := by ring
  have hno : rbdsNoInstance.terminalCard ≤ 12 * M ^ 3 := by
    change (1 : ℕ) ≤ 12 * M ^ 3; omega
  have hyes : rbdsYesInstance.terminalCard ≤ 12 * M ^ 3 := Nat.zero_le _
  have hmain : (crossRBDSMain (C0 :: rest)).terminalCard ≤ 12 * M ^ 3 := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [crossRBDSMain, List.headD_cons, List.length_append, List.length_map,
      List.length_range, length_bitTriples]
    have huM : (distinctUniverse C0).length ≤ M := by omega
    have hbM : bitCount (C0 :: rest).length ≤ M := by omega
    have hmul : (distinctUniverse C0).length *
        ((distinctUniverse C0).length * bitCount (C0 :: rest).length) ≤ M ^ 3 := by
      calc (distinctUniverse C0).length *
            ((distinctUniverse C0).length * bitCount (C0 :: rest).length)
          ≤ M * (M * M) := Nat.mul_le_mul huM (Nat.mul_le_mul huM hbM)
        _ = M ^ 3 := by ring
    omega
  have hcases : threeExactCoverToRBDS (C0 :: rest) = rbdsNoInstance ∨
      threeExactCoverToRBDS (C0 :: rest) = rbdsYesInstance ∨
      threeExactCoverToRBDS (C0 :: rest) = crossRBDSMain (C0 :: rest) := by
    unfold threeExactCoverToRBDS; rw [List.headD_cons]; dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr rfl)
  rcases hcases with h | h | h <;> rw [h] <;> assumption

/-- Exact correctness of `threeExactCoverToRBDS` on nonempty lists of instances sharing
`3`-uniformity and universe cardinality. -/
theorem threeExactCoverToRBDS_mem_iff {l : List (List (List ℕ))} (hl : l ≠ [])
    (hrel : ∀ A ∈ l, ∀ B ∈ l,
      ((∀ S ∈ A, S.length = 3 ∧ S.Nodup) ↔ (∀ S ∈ B, S.length = 3 ∧ S.Nodup)) ∧
        A.flatten.toFinset.card = B.flatten.toFinset.card) :
    threeExactCoverToRBDS l ∈ RBDS ↔ ∃ C ∈ l, C ∈ ThreeExactCover := by
  classical
  have hlenU (C : List (List ℕ)) : (distinctUniverse C).length = C.flatten.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (nodup_distinctUniverse C)]
    congr 1; ext u; simp only [List.mem_toFinset, mem_distinctUniverse]
  obtain ⟨C0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  set L := C0 :: rest
  by_cases htrip : allTriples C0 = true
  · have htripAll : ∀ C ∈ L, ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun C hC ↦
      (hrel C hC C0 List.mem_cons_self).1.mpr ((allTriples_iff C0).mp htrip)
    set uSize := (distinctUniverse C0).length
    have huAll : ∀ C ∈ L, (distinctUniverse C).length = uSize := fun C hC ↦ by
      rw [hlenU C, (hrel C hC C0 List.mem_cons_self).2, ← hlenU C0]
    by_cases hu0 : uSize = 0
    · have hred : threeExactCoverToRBDS L = rbdsYesInstance := by
        have hlen0 : (distinctUniverse C0).length = 0 := hu0
        simp [threeExactCoverToRBDS, L, htrip, hlen0]
      rw [hred]
      refine ⟨fun _ ↦ ⟨C0, List.mem_cons_self, htripAll C0 List.mem_cons_self, ∅, by simp, ?_⟩,
        fun _ ↦ rbdsYesInstance_mem⟩
      intro u hu
      have hm : u ∈ distinctUniverse C0 := mem_distinctUniverse.mpr hu
      have hpos := List.length_pos_of_mem hm
      omega
    · by_cases hmod : uSize % 3 = 0
      · -- Main nontrivial case: uSize = 3 * m with m ≥ 1!
        set m := uSize / 3
        have hu_eq : uSize = 3 * m := by omega
        have hm_pos : 1 ≤ m := by omega
        have hred : threeExactCoverToRBDS L = crossRBDSMain L := by
          have hne0 : (distinctUniverse C0).length ≠ 0 := hu0
          have hm0 : (distinctUniverse C0).length % 3 = 0 := hmod
          simp [threeExactCoverToRBDS, L, htrip, hne0, hm0]
        rw [hred]
        set I := crossRBDSMain L
        set b := bitCount L.length
        have hmemTerm {t : ℕ} : t ∈ I.terminals ↔
            (∃ u < uSize, t = uTerm u) ∨
              (∃ a < uSize, ∃ c < uSize, ∃ p < b, t = bTerm a c p) := by
          simp only [I, crossRBDSMain, L, List.headD_cons, List.mem_append, List.mem_map,
            List.mem_range, mem_bitTriples]
          constructor
          · rintro (⟨u, hu, rfl⟩ | ⟨⟨⟨a, c⟩, p⟩, ⟨ha, hc, hp⟩, rfl⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr ⟨a, ha, c, hc, p, hp, rfl⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr ⟨((a, c), p), ⟨ha, hc, hp⟩, rfl⟩
        have hmemSrc {s : ℕ} : s ∈ I.sources ↔
            ∃ (C : List (List ℕ)) (i : ℕ) (S : List ℕ) (j : ℕ),
              L[i]? = some C ∧ C[j]? = some S ∧ s = srcVert i j := by
          simp only [I, crossRBDSMain, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
            List.mem_map, Prod.exists]
          constructor
          · rintro ⟨C, i, hi, S, j, hj, rfl⟩; exact ⟨C, i, S, j, hi, hj, rfl⟩
          · rintro ⟨C, i, S, j, hi, hj, rfl⟩; exact ⟨C, i, hi, S, j, hj, rfl⟩
        have hdisjTS : Disjoint I.terminals.toFinset I.sources.toFinset :=
          Finset.disjoint_left.mpr fun x hxT hxS ↦ by
            obtain ⟨C, i, S, j, _, _, rfl⟩ := hmemSrc.mp (List.mem_toFinset.mp hxS)
            rcases hmemTerm.mp (List.mem_toFinset.mp hxT) with
              ⟨u, _, heq⟩ | ⟨a, _, c, _, p, _, heq⟩
            · exact uTerm_ne_srcVert u i j heq.symm
            · exact bTerm_ne_srcVert a c p i j heq.symm
        have hmemEdge {t s : ℕ} : (t, s) ∈ I.edges ↔
            ∃ (C : List (List ℕ)) (i : ℕ) (S : List ℕ) (j : ℕ),
              L[i]? = some C ∧ C[j]? = some S ∧ s = srcVert i j ∧
                ((∃ u ∈ renumberTriple (distinctUniverse C) S, t = uTerm u) ∨
                 (∃ a < uSize, ∃ c < uSize, ∃ p < b, t = bTerm a c p ∧
                   ((a ∈ renumberTriple (distinctUniverse C) S ∧ i.testBit p = true) ∨
                    (c ∈ renumberTriple (distinctUniverse C) S ∧ i.testBit p = false)))) := by
          simp only [I, crossRBDSMain, L, List.headD_cons, List.mem_flatMap,
            List.mem_zipIdx_iff_getElem?, Prod.exists, tripleEdges, List.mem_append,
            List.mem_map, List.mem_filter, mem_bitTriples, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨C, i, hi, S, j, hj, ⟨u, hu, htu, hss⟩ | ⟨a, c, p, ⟨⟨ha, hc, hp⟩, hb'⟩, htb,
              hss⟩⟩
            · exact ⟨C, i, S, j, hi, hj, hss.symm, .inl ⟨u, hu, htu.symm⟩⟩
            · exact ⟨C, i, S, j, hi, hj, hss.symm, .inr ⟨a, ha, c, hc, p, hp, htb.symm, hb'⟩⟩
          · rintro ⟨C, i, S, j, hi, hj, rfl, ⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl, hb'⟩⟩
            · exact ⟨C, i, hi, S, j, hj, .inl ⟨u, hu, rfl, rfl⟩⟩
            · exact ⟨C, i, hi, S, j, hj, .inr ⟨a, c, p, ⟨⟨ha, hc, hp⟩, hb'⟩, rfl, rfl⟩⟩
        have hnotRevEdge {t s : ℕ} (hs : s ∈ I.sources) : (s, t) ∉ I.edges := by
          intro hrev
          obtain ⟨C, i, S, j, _, _, rfl⟩ := hmemSrc.mp hs
          obtain ⟨_, _, _, _, _, _, _, ⟨u, _, heq⟩ | ⟨a, _, c, _, p, _, heq, _⟩⟩ :=
            hmemEdge.mp hrev
          · exact uTerm_ne_srcVert u i j heq.symm
          · exact bTerm_ne_srcVert a c p i j heq.symm
        have hrenum_props {C : List (List ℕ)} (hCL : C ∈ L) {S : List ℕ} (hSC : S ∈ C) :
            let U := distinctUniverse C
            let e := renumberTriple U S
            e.length = 3 ∧ e.Nodup ∧ (∀ u ∈ e, u < uSize) ∧
              (∀ x ∈ S, U.idxOf x ∈ e) := by
          obtain ⟨hlen3, hndS⟩ := htripAll C hCL S hSC
          set U := distinctUniverse C
          have hsub : ∀ x ∈ S, x ∈ U := fun x hx ↦
            mem_distinctUniverse.mpr (List.mem_flatten.mpr ⟨S, hSC, hx⟩)
          have hinjOn : ∀ x ∈ S, ∀ y ∈ S, U.idxOf x = U.idxOf y → x = y := fun x hx y hy heq ↦ by
            have hxlt : U.idxOf x < U.length := List.idxOf_lt_length_of_mem (hsub x hx)
            have hylt : U.idxOf y < U.length := List.idxOf_lt_length_of_mem (hsub y hy)
            have hopt : U[U.idxOf x]? = U[U.idxOf y]? := congrArg (U[·]?) heq
            rwa [List.getElem?_eq_getElem hxlt, List.getElem?_eq_getElem hylt,
              List.getElem_idxOf hxlt, List.getElem_idxOf hylt, Option.some.injEq] at hopt
          refine ⟨by simp [renumberTriple, hlen3], ?_, ?_, fun x hx ↦ List.mem_map_of_mem hx⟩
          · rw [renumberTriple, List.nodup_map_iff_inj_on hndS]; exact hinjOn
          · intro u hu
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
            rw [← huAll C hCL]
            exact List.idxOf_lt_length_of_mem (hsub x hx)
        rw [mem_rbds_iff]
        simp only [hdisjTS, true_and]
        constructor
        · -- Reverse direction: RBDS solution X -> some C ∈ L is in ThreeExactCover
          rintro ⟨X, hXsrc, hXcard, hXdom⟩
          have hXk : X.card ≤ m := hXcard
          -- Decode each s ∈ X to its unique (i, j)
          have hdec (s : ℕ) (hs : s ∈ X) :
              ∃ (C : List (List ℕ)) (i : ℕ) (S : List ℕ) (j : ℕ),
                L[i]? = some C ∧ C[j]? = some S ∧ s = srcVert i j :=
            hmemSrc.mp (hXsrc s hs)
          choose fC fi fS fj hfC hfj hfs using hdec
          let ef (s : {x // x ∈ X}) : Finset ℕ :=
            (renumberTriple (distinctUniverse (fC s.1 s.2)) (fS s.1 s.2)).toFinset
          have hef_card (s : {x // x ∈ X}) : (ef s).card = 3 := by
            have hCL := List.mem_of_getElem? (hfC s.1 s.2)
            have hSC := List.mem_of_getElem? (hfj s.1 s.2)
            obtain ⟨hl3, hnd, _, _⟩ := hrenum_props hCL hSC
            rw [List.toFinset_card_of_nodup hnd, hl3]
          have hef_sub (s : {x // x ∈ X}) : ef s ⊆ Finset.range uSize := fun u hu ↦ by
            have hCL := List.mem_of_getElem? (hfC s.1 s.2)
            have hSC := List.mem_of_getElem? (hfj s.1 s.2)
            obtain ⟨_, _, hlt, _⟩ := hrenum_props hCL hSC
            exact Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
          have hadj_uTerm (u : ℕ) (hu : u < uSize) (s : {x // x ∈ X}) :
              I.Adj (uTerm u) s.1 ↔ u ∈ ef s := by
            simp only [RBDSInstance.Adj, hmemTerm.mpr (.inl ⟨u, hu, rfl⟩), hXsrc s.1 s.2,
              hnotRevEdge (hXsrc s.1 s.2), or_false, true_and, hmemEdge, ef, List.mem_toFinset]
            constructor
            · rintro ⟨C, i, S, j, hCi, hSj, hse, ⟨u', hu', huEq⟩ | ⟨a, _, c, _, p, _, hbEq, _⟩⟩
              · obtain ⟨rfl, rfl⟩ := srcVert_injective ((hfs s.1 s.2).symm.trans hse)
                have hCeq : fC s.1 s.2 = C := Option.some.inj ((hfC s.1 s.2).symm.trans hCi)
                have hSeq : fS s.1 s.2 = S :=
                  Option.some.inj ((hCeq ▸ hfj s.1 s.2).symm.trans hSj)
                obtain rfl := uTerm_injective huEq
                simpa [hCeq, hSeq] using hu'
              · exact (uTerm_ne_bTerm u a c p hbEq).elim
            · intro hum
              exact ⟨fC s.1 s.2, fi s.1 s.2, fS s.1 s.2, fj s.1 s.2,
                hfC s.1 s.2, hfj s.1 s.2, hfs s.1 s.2, .inl ⟨u, hum, rfl⟩⟩
          have hadj_bTerm (a c p : ℕ) (ha : a < uSize) (hc : c < uSize) (hp : p < b)
              (s : {x // x ∈ X}) :
              I.Adj (bTerm a c p) s.1 ↔
                (a ∈ ef s ∧ (fi s.1 s.2).testBit p = true) ∨
                (c ∈ ef s ∧ (fi s.1 s.2).testBit p = false) := by
            simp only [RBDSInstance.Adj, hmemTerm.mpr (.inr ⟨a, ha, c, hc, p, hp, rfl⟩),
              hXsrc s.1 s.2, hnotRevEdge (hXsrc s.1 s.2), or_false, true_and, hmemEdge, ef,
              List.mem_toFinset]
            constructor
            · rintro ⟨C, i, S, j, hCi, hSj, hse,
                ⟨u', _, huEq⟩ | ⟨a', _, c', _, p', _, hbEq, hcond⟩⟩
              · exact (uTerm_ne_bTerm u' a c p huEq.symm).elim
              · obtain ⟨rfl, rfl⟩ := srcVert_injective ((hfs s.1 s.2).symm.trans hse)
                have hCeq : fC s.1 s.2 = C := Option.some.inj ((hfC s.1 s.2).symm.trans hCi)
                have hSeq : fS s.1 s.2 = S :=
                  Option.some.inj ((hCeq ▸ hfj s.1 s.2).symm.trans hSj)
                obtain ⟨rfl, rfl, rfl⟩ := bTerm_injective hbEq
                simpa [hCeq, hSeq] using hcond
            · intro hcond
              exact ⟨fC s.1 s.2, fi s.1 s.2, fS s.1 s.2, fj s.1 s.2,
                hfC s.1 s.2, hfj s.1 s.2, hfs s.1 s.2,
                .inr ⟨a, ha, c, hc, p, hp, rfl, hcond⟩⟩
          -- Every u ∈ range uSize is in at least one ef s
          have hcov : Finset.range uSize = X.attach.biUnion ef := by
            ext u; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_attach, true_and,
              Subtype.exists]
            refine ⟨fun hu ↦ ?_, fun ⟨s, hs, hum⟩ ↦ Finset.mem_range.mp (hef_sub ⟨s, hs⟩ hum)⟩
            obtain ⟨s, hsX, hadj⟩ := hXdom (uTerm u) (hmemTerm.mpr (.inl ⟨u, hu, rfl⟩))
            exact ⟨s, hsX, (hadj_uTerm u hu ⟨s, hsX⟩).mp hadj⟩
          -- Counting forces |X| = m and every u ∈ range uSize lies in a UNIQUE s ∈ X.attach!
          have hsum_ge : 3 * m ≤ ∑ s ∈ X.attach, (ef s).card := by
            have := Finset.card_biUnion_le (s := X.attach) (t := ef)
            rw [← hcov, Finset.card_range, hu_eq] at this
            exact this
          have hsum_eq : ∑ s ∈ X.attach, (ef s).card = 3 * X.card := by
            simp [hef_card, Nat.mul_comm]
          have hXcard_eq : X.card = m := by omega
          have huniq (u : ℕ) (hu : u < uSize) :
              (X.attach.filter fun s ↦ u ∈ ef s).card = 1 := by
            have hsumF : ∑ v ∈ Finset.range uSize, (X.attach.filter fun s ↦ v ∈ ef s).card =
                ∑ s ∈ X.attach, (ef s).card := by
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hef_sub s)]
            have hge1 : ∀ v ∈ Finset.range uSize,
                1 ≤ (X.attach.filter fun s ↦ v ∈ ef s).card := by
              intro v hv
              have hv' := hcov ▸ hv
              obtain ⟨s, _, hsv⟩ := Finset.mem_biUnion.mp hv'
              exact Finset.one_le_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsv⟩⟩
            by_contra hne1
            have hgt : 1 < (X.attach.filter fun s ↦ u ∈ ef s).card := by
              have := hge1 u (Finset.mem_range.mpr hu); omega
            have hlt := Finset.sum_lt_sum hge1 ⟨u, Finset.mem_range.mpr hu, hgt⟩
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsumF,
              hsum_eq, hXcard_eq, hu_eq] at hlt
            omega
          -- Pick base element 0 < uSize and its unique covering source s0
          have h0 : 0 < uSize := by omega
          obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp (huniq 0 h0)
          have hs0_in : s0 ∈ X.attach.filter fun s ↦ 0 ∈ ef s := by
            rw [hs0]; exact Finset.mem_singleton_self s0
          have hs0_mem : 0 ∈ ef s0 := (Finset.mem_filter.mp hs0_in).2
          let iStar := fi s0.1 s0.2
          let CStar := fC s0.1 s0.2
          have hiStar : L[iStar]? = some CStar := hfC s0.1 s0.2
          have hiStar_lt : iStar < L.length := (List.getElem?_eq_some_iff.mp hiStar).1
          -- Every s ∈ X.attach has fi s = iStar!
          have hall_eq (s : {x // x ∈ X}) : fi s.1 s.2 = iStar := by
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hef_card s]; decide)
            have hc_lt : c < uSize := Finset.mem_range.mp (hef_sub s hc)
            obtain ⟨sc, hsc⟩ := Finset.card_eq_one.mp (huniq c hc_lt)
            have hs_eq_sc : s = sc := Finset.mem_singleton.mp
              (hsc ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc⟩)
            have hs_lt : fi s.1 s.2 < L.length := (List.getElem?_eq_some_iff.mp (hfC s.1 s.2)).1
            refine eq_of_testBit_lt_bitCount hs_lt hiStar_lt fun p hp ↦ ?_
            -- Check bTerm 0 c p: forces testBit iStar p = true ∨ testBit (fi s) p = false
            obtain ⟨w1, hw1X, hadj1⟩ :=
              hXdom (bTerm 0 c p) (hmemTerm.mpr (.inr ⟨0, h0, c, hc_lt, p, hp, rfl⟩))
            have h1 : iStar.testBit p = true ∨ (fi s.1 s.2).testBit p = false := by
              rcases (hadj_bTerm 0 c p h0 hc_lt hp ⟨w1, hw1X⟩).mp hadj1 with ⟨h0w, hbt⟩ | ⟨hcw, hbf⟩
              · have hw_eq : (⟨w1, hw1X⟩ : {x // x ∈ X}) = s0 := Finset.mem_singleton.mp
                  (hs0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h0w⟩)
                have : fi w1 hw1X = iStar := congrArg (fun z : {x // x ∈ X} ↦ fi z.1 z.2) hw_eq
                exact .inl (this ▸ hbt)
              · have hw_eq : (⟨w1, hw1X⟩ : {x // x ∈ X}) = s := (Finset.mem_singleton.mp
                  (hsc ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcw⟩)).trans hs_eq_sc.symm
                have : fi w1 hw1X = fi s.1 s.2 := congrArg (fun z : {x // x ∈ X} ↦ fi z.1 z.2) hw_eq
                exact .inr (this ▸ hbf)
            -- Check bTerm c 0 p: forces testBit (fi s) p = true ∨ testBit iStar p = false
            obtain ⟨w2, hw2X, hadj2⟩ :=
              hXdom (bTerm c 0 p) (hmemTerm.mpr (.inr ⟨c, hc_lt, 0, h0, p, hp, rfl⟩))
            have h2 : (fi s.1 s.2).testBit p = true ∨ iStar.testBit p = false := by
              rcases (hadj_bTerm c 0 p hc_lt h0 hp ⟨w2, hw2X⟩).mp hadj2 with ⟨hcw, hbt⟩ | ⟨h0w, hbf⟩
              · have hw_eq : (⟨w2, hw2X⟩ : {x // x ∈ X}) = s := (Finset.mem_singleton.mp
                  (hsc ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcw⟩)).trans hs_eq_sc.symm
                have : fi w2 hw2X = fi s.1 s.2 := congrArg (fun z : {x // x ∈ X} ↦ fi z.1 z.2) hw_eq
                exact .inl (this ▸ hbt)
              · have hw_eq : (⟨w2, hw2X⟩ : {x // x ∈ X}) = s0 := Finset.mem_singleton.mp
                  (hs0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h0w⟩)
                have : fi w2 hw2X = iStar := congrArg (fun z : {x // x ∈ X} ↦ fi z.1 z.2) hw_eq
                exact .inr (this ▸ hbf)
            cases hb1 : (fi s.1 s.2).testBit p <;> cases hb2 : iStar.testBit p
            · rfl
            · rw [hb1, hb2] at h2; simp at h2
            · rw [hb1, hb2] at h1; simp at h1
            · rfl
          have hall_C (s : {x // x ∈ X}) : fC s.1 s.2 = CStar :=
            Option.some.inj (((hall_eq s ▸ hfC s.1 s.2).symm).trans hiStar)
          have hCStar_mem : CStar ∈ L := List.mem_of_getElem? hiStar
          -- Extract D : Finset (List ℕ) = image of fS on X.attach
          let D : Finset (List ℕ) := X.attach.image fun s ↦ fS s.1 s.2
          have hfS_inj : Function.Injective (fun s : {x // x ∈ X} ↦ fS s.1 s.2) := by
            intro s₁ s₂ heq
            change fS s₁.1 s₁.2 = fS s₂.1 s₂.2 at heq
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hef_card s₁]; decide)
            have hc_lt : c < uSize := Finset.mem_range.mp (hef_sub s₁ hc)
            have hc2 : c ∈ ef s₂ := by
              dsimp [ef] at hc ⊢
              rwa [hall_C s₂, ← heq, ← hall_C s₁]
            obtain ⟨sc, hsc⟩ := Finset.card_eq_one.mp (huniq c hc_lt)
            have h1 : s₁ = sc := Finset.mem_singleton.mp
              (hsc ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc⟩)
            have h2 : s₂ = sc := Finset.mem_singleton.mp
              (hsc ▸ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc2⟩)
            exact h1.trans h2.symm
          refine ⟨CStar, hCStar_mem, htripAll CStar hCStar_mem, D, fun S hSD ↦ ?_, fun x hx ↦ ?_⟩
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hSD
            exact hall_C s ▸ List.mem_of_getElem? (hfj s.1 s.2)
          · set U := distinctUniverse CStar
            have hxU : x ∈ U := mem_distinctUniverse.mpr hx
            let u := U.idxOf x
            have hu_lt : u < uSize := huAll CStar hCStar_mem ▸ List.idxOf_lt_length_of_mem hxU
            have hmem_iff (s : {x // x ∈ X}) : x ∈ fS s.1 s.2 ↔ u ∈ ef s := by
              dsimp [ef, renumberTriple]
              rw [hall_C s, List.mem_toFinset, List.mem_map]
              refine ⟨fun hxs ↦ ⟨x, hxs, rfl⟩, fun ⟨y, hys, hyu⟩ ↦ ?_⟩
              have hyU : y ∈ U := mem_distinctUniverse.mpr (List.mem_flatten.mpr
                ⟨fS s.1 s.2, hall_C s ▸ List.mem_of_getElem? (hfj s.1 s.2), hys⟩)
              have hylt := List.idxOf_lt_length_of_mem hyU
              have hxlt := List.idxOf_lt_length_of_mem hxU
              have hyx : y = x := by
                have hopt : U[U.idxOf y]? = U[U.idxOf x]? := congrArg (U[·]?) hyu
                rwa [List.getElem?_eq_getElem hylt, List.getElem?_eq_getElem hxlt,
                  List.getElem_idxOf hylt, List.getElem_idxOf hxlt, Option.some.injEq] at hopt
              exact hyx ▸ hys
            have himg : D.filter (x ∈ ·) =
                (X.attach.filter fun s ↦ u ∈ ef s).image (fun s ↦ fS s.1 s.2) := by
              ext S; simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
              constructor
              · rintro ⟨⟨s, rfl⟩, hxs⟩; exact ⟨s, (hmem_iff s).mp hxs, rfl⟩
              · rintro ⟨s, hus, rfl⟩; exact ⟨⟨s, rfl⟩, (hmem_iff s).mpr hus⟩
            rw [himg, Finset.card_image_of_injective _ hfS_inj]
            exact huniq u hu_lt
        · -- Forward direction: some C ∈ L in ThreeExactCover -> RBDS solution X
          rintro ⟨C, hCL, _, D, hDsub, hDcov⟩
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hCL
          have hj_of (S : {T // T ∈ D}) : ∃ j : ℕ, C[j]? = some S.1 :=
            List.mem_iff_getElem?.mp (hDsub S.1 S.2)
          choose gj hgj using hj_of
          let X : Finset ℕ := D.attach.image fun S ↦ srcVert i (gj S)
          -- Count D.card = m by summing |S| = 3 over S ∈ D
          set U := distinctUniverse C
          have hDcard : D.card = m := by
            have hsum1 : ∑ S ∈ D, S.length = 3 * D.card := by
              rw [Finset.sum_congr rfl fun S hS ↦ (htripAll C hCL S (hDsub S hS)).1]
              simp [Nat.mul_comm]
            have hsum2 : ∑ S ∈ D, S.length = U.toFinset.card := by
              have hSlen : ∀ S ∈ D, S.length = (U.toFinset.filter (· ∈ S)).card := by
                intro S hS
                have hnd := (htripAll C hCL S (hDsub S hS)).2
                have heq : U.toFinset.filter (· ∈ S) = S.toFinset := by
                  ext x; simp only [U, Finset.mem_filter, List.mem_toFinset, mem_distinctUniverse]
                  exact ⟨fun h ↦ h.2,
                    fun hx ↦ ⟨List.mem_flatten.mpr ⟨S, hDsub S hS, hx⟩, hx⟩⟩
                rw [heq, List.toFinset_card_of_nodup hnd]
              rw [Finset.sum_congr rfl hSlen]
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm]
              have h1 : ∀ x ∈ U.toFinset, (∑ S ∈ D, if x ∈ S then 1 else 0) = 1 := fun x hx ↦ by
                rw [← Finset.card_filter]
                exact hDcov x (mem_distinctUniverse.mp (List.mem_toFinset.mp hx))
              rw [Finset.sum_congr rfl h1]; simp
            have hUlen : U.toFinset.card = 3 * m := by
              rw [List.toFinset_card_of_nodup (nodup_distinctUniverse C), huAll C hCL, hu_eq]
            omega
          have hcov_idx (u : ℕ) (hu : u < uSize) :
              ∃ S : {T // T ∈ D}, u ∈ renumberTriple U S.1 := by
            have hu' : u < U.length := (huAll C hCL).symm ▸ hu
            let x := U[u]'hu'
            have hxF : x ∈ C.flatten := mem_distinctUniverse.mp (List.getElem_mem hu')
            obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hDcov x hxF]; decide)
            obtain ⟨hSD, hxS⟩ := Finset.mem_filter.mp hS
            refine ⟨⟨S, hSD⟩, List.mem_map.mpr ⟨x, hxS, ?_⟩⟩
            exact List.Nodup.idxOf_getElem (nodup_distinctUniverse C) u hu'
          have hXle : X.card ≤ I.k := by
            have hc1 : X.card ≤ m := Finset.card_image_le.trans (by rw [Finset.card_attach, hDcard])
            change X.card ≤ (distinctUniverse C0).length / 3
            exact hc1
          refine ⟨X, fun s hs ↦ ?_, hXle, fun t ht ↦ ?_⟩
          · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hs
            exact hmemSrc.mpr ⟨C, i, S.1, gj S, hi, hgj S, rfl⟩
          · rcases hmemTerm.mp ht with ⟨u, hu, rfl⟩ | ⟨a, ha, c, hc, p, hp, rfl⟩
            · obtain ⟨S, huS⟩ := hcov_idx u hu
              refine ⟨srcVert i (gj S), Finset.mem_image.mpr ⟨S, Finset.mem_attach _ _, rfl⟩,
                ht, hmemSrc.mpr ⟨C, i, S.1, gj S, hi, hgj S, rfl⟩,
                .inl (hmemEdge.mpr ⟨C, i, S.1, gj S, hi, hgj S, rfl, .inl ⟨u, huS, rfl⟩⟩)⟩
            · cases hbp : i.testBit p
              · obtain ⟨Sc, hcS⟩ := hcov_idx c hc
                refine ⟨srcVert i (gj Sc), Finset.mem_image.mpr ⟨Sc, Finset.mem_attach _ _, rfl⟩,
                  ht, hmemSrc.mpr ⟨C, i, Sc.1, gj Sc, hi, hgj Sc, rfl⟩,
                  .inl (hmemEdge.mpr ⟨C, i, Sc.1, gj Sc, hi, hgj Sc, rfl,
                    .inr ⟨a, ha, c, hc, p, hp, rfl, .inr ⟨hcS, hbp⟩⟩⟩)⟩
              · obtain ⟨Sa, haS⟩ := hcov_idx a ha
                refine ⟨srcVert i (gj Sa), Finset.mem_image.mpr ⟨Sa, Finset.mem_attach _ _, rfl⟩,
                  ht, hmemSrc.mpr ⟨C, i, Sa.1, gj Sa, hi, hgj Sa, rfl⟩,
                  .inl (hmemEdge.mpr ⟨C, i, Sa.1, gj Sa, hi, hgj Sa, rfl,
                    .inr ⟨a, ha, c, hc, p, hp, rfl, .inl ⟨haS, hbp⟩⟩⟩)⟩
      · have hred : threeExactCoverToRBDS L = rbdsNoInstance := by
          have hne0 : (distinctUniverse C0).length ≠ 0 := hu0
          have hnm0 : (distinctUniverse C0).length % 3 ≠ 0 := hmod
          simp [threeExactCoverToRBDS, L, htrip, hne0, hnm0]
        rw [hred]
        refine ⟨fun h ↦ (rbdsNoInstance_not_mem h).elim, ?_⟩
        rintro ⟨C, hCL, _, D, hDsub, hDcov⟩
        set U := distinctUniverse C
        have hsum1 : ∑ S ∈ D, S.length = 3 * D.card := by
          rw [Finset.sum_congr rfl fun S hS ↦ (htripAll C hCL S (hDsub S hS)).1]
          simp [Nat.mul_comm]
        have hsum2 : ∑ S ∈ D, S.length = U.toFinset.card := by
          have hSlen : ∀ S ∈ D, S.length = (U.toFinset.filter (· ∈ S)).card := fun S hS ↦ by
            have hnd := (htripAll C hCL S (hDsub S hS)).2
            have heq : U.toFinset.filter (· ∈ S) = S.toFinset := by
              ext x; simp only [U, Finset.mem_filter, List.mem_toFinset, mem_distinctUniverse]
              exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_flatten.mpr ⟨S, hDsub S hS, hx⟩, hx⟩⟩
            rw [heq, List.toFinset_card_of_nodup hnd]
          rw [Finset.sum_congr rfl hSlen]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          have h1 : ∀ x ∈ U.toFinset, (∑ S ∈ D, if x ∈ S then 1 else 0) = 1 := fun x hx ↦ by
            rw [← Finset.card_filter]
            exact hDcov x (mem_distinctUniverse.mp (List.mem_toFinset.mp hx))
          rw [Finset.sum_congr rfl h1]; simp
        rw [List.toFinset_card_of_nodup (nodup_distinctUniverse C), huAll C hCL] at hsum2
        omega
  · have hfalse : allTriples C0 = false := Bool.eq_false_iff.mpr htrip
    have hred : threeExactCoverToRBDS L = rbdsNoInstance := by
      simp [threeExactCoverToRBDS, L, hfalse]
    rw [hred]
    refine ⟨fun h ↦ (rbdsNoInstance_not_mem h).elim, ?_⟩
    rintro ⟨C, hCL, hCtrip, _⟩
    have hc0 := (hrel C hCL C0 List.mem_cons_self).1.mp hCtrip
    have ht0 : allTriples C0 = true := (allTriples_iff C0).mpr hc0
    rw [hfalse] at ht0
    exact Bool.noConfusion ht0

/-! ### 3. Polynomial-time certificate and compression lower bounds -/

private lemma computableInPolyTime_isTripleBool :
    ComputableInPolyTime isTripleBool (encList encNat) encBool := by
  unfold isTripleBool; fun_prop

private lemma computableInPolyTime_allTriples :
    ComputableInPolyTime allTriples encNatSetList encBool :=
  allWithInput id' (show ComputableInPolyTime
    (fun p : List (List ℕ) × List ℕ ↦ isTripleBool p.2)
    (encPair encNatSetList (encList encNat)) encBool from
    computableInPolyTime_isTripleBool.comp (snd _ _))

private lemma computableInPolyTime_distinctUniverse :
    ComputableInPolyTime distinctUniverse encNatSetList (encList encNat) := by
  have hfl : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.flatten)
      encNatSetList (encList encNat) :=
    (show (fun C : List (List ℕ) ↦ C.flatMap fun S ↦ S) = List.flatten from
      funext fun C ↦ by simp) ▸ flatMapWithInput id' (snd _ _)
  have heq : distinctUniverse = fun C : List (List ℕ) ↦
      C.flatten.eraseDupsBy fun a b ↦ decide (a = b) := by
    funext C; simp [distinctUniverse, beq_eq_decide]
  rw [heq]
  exact eraseDupsByWithInput hfl (decide_eq' ((fst _ _).snd') (snd _ _))

private lemma computableInPolyTime_bitCount :
    ComputableInPolyTime bitCount encUnary encUnary :=
  binary_size.comp unary_to_binary

private lemma computableInPolyTime_testBit_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1.testBit p.2) (encPair encUnary encUnary) encBool := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    snd _ _
  fun_prop

private lemma computableInPolyTime_bitTriples :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ bitTriples p.1 p.2) (encPair encUnary encUnary)
      (encList (encPair (encPair encUnary encUnary) encUnary)) := by
  unfold bitTriples; fun_prop

private lemma computableInPolyTime_uTerm :
    ComputableInPolyTime uTerm encUnary encNat :=
  (show ComputableInPolyTime (fun n : ℕ ↦ 4 * n) encNat encNat by fun_prop).comp unary_to_binary

private lemma computableInPolyTime_bTerm :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ bTerm q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  unfold bTerm
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  fun_prop

private lemma computableInPolyTime_srcVert :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ srcVert p.1 p.2) (encPair encUnary encUnary) encNat := by
  unfold srcVert
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  fun_prop

private lemma computableInPolyTime_idxOf_nat :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2)
      (encPair (encList encNat) encNat) encUnary := by
  have heq : (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2) = fun p : List ℕ × ℕ ↦
      ((p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2)).map Prod.snd).headD p.1.length := by
    funext ⟨U, x⟩
    induction U with
    | nil => simp
    | cons a tl ih =>
        rw [List.idxOf_cons, List.zipIdx_cons]
        by_cases hax : a = x
        · subst hax; simp
        · have hne : decide (a = x) = false := decide_eq_false hax
          have hshift : ∀ (l : List ℕ) (k : ℕ),
              ((l.zipIdx k).filter fun q ↦ decide (q.1 = x)).map Prod.snd =
                (((l.zipIdx 0).filter fun q ↦ decide (q.1 = x)).map Prod.snd).map (· + k) := by
            intro l; induction l with
            | nil => simp
            | cons c cs ihc =>
                intro k; rw [List.zipIdx_cons, List.zipIdx_cons]
                by_cases hcx : c = x
                · simp [hcx, ihc (k + 1), ihc 1, List.map_map, Function.comp_def, Nat.add_assoc,
                    Nat.add_comm 1 k]
                · simp [hcx, ihc (k + 1), ihc 1, List.map_map, Function.comp_def, Nat.add_assoc,
                    Nat.add_comm 1 k]
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, hshift tl 1,
            beq_eq_false_iff_ne.mpr hax, ih]
          cases ((tl.zipIdx 0).filter fun q ↦ decide (q.1 = x)).map Prod.snd <;> simp
  rw [heq]
  have hz : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (fst _ _)
  have hf : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2))
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    filterWithInput hz <| decide_eq'
      (show ComputableInPolyTime (fun x : (List ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.1) _ encNat by fun_prop)
      (show ComputableInPolyTime (fun x : (List ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.2) _ encNat by fun_prop)
  have hm : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ (p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2)).map Prod.snd)
      (encPair (encList encNat) encNat) (encList encUnary) :=
    mapWithInput hf (show ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × (ℕ × ℕ) ↦ x.2.2) _ encUnary by fun_prop)
  have hlen : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.length)
      (encPair (encList encNat) encNat) encUnary := (length_list encNat).comp (fst _ _)
  have hhd : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        if ((p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2)).map Prod.snd).isEmpty then p.1.length
        else ((p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2)).map Prod.snd).headD 0)
      (encPair (encList encNat) encNat) encUnary :=
    ite' (by fun_prop) hlen ((headD 0).comp hm)
  convert hhd using 1
  funext p
  cases ((p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2)).map Prod.snd) <;> simp

private lemma computableInPolyTime_renumberTriple :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ renumberTriple p.1 p.2)
      (encPair encNatVertexList encNatVertexList) (encList encUnary) :=
  mapWithInput (snd _ _) <| computableInPolyTime_idxOf_nat.comp
    (show ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ ↦ (x.1.1, x.2))
      (encPair (encPair encNatVertexList encNatVertexList) encNat)
      (encPair (encList encNat) encNat) by fun_prop)

private lemma computableInPolyTime_tripleEdges :
    ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦
        tripleEdges r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        encNatVertexList) encNatVertexList)
      encNatEdgeList := by
  let encR := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    encNatVertexList) encNatVertexList
  have he : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦ renumberTriple r.1.2 r.2)
      encR (encList encUnary) :=
    computableInPolyTime_renumberTriple.comp (show ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦ (r.1.2, r.2))
      encR (encPair encNatVertexList encNatVertexList) by fun_prop)
  have hs : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦ srcVert r.1.1.2.1 r.1.1.2.2)
      encR encNat :=
    computableInPolyTime_srcVert.comp (by fun_prop)
  have hbt : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦ bitTriples r.1.1.1.1 r.1.1.1.2)
      encR (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    computableInPolyTime_bitTriples.comp
      (show ComputableInPolyTime (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦ r.1.1.1)
        encR (encPair encUnary encUnary) by fun_prop)
  have huE : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦
        (renumberTriple r.1.2 r.2).map fun u ↦ (uTerm u, srcVert r.1.1.2.1 r.1.1.2.2))
      encR encNatEdgeList :=
    mapWithInput he <|
      (show ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ uTerm x.2)
        (encPair encR encUnary) encNat from computableInPolyTime_uTerm.comp (snd _ _)).prod
      (show ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦
          srcVert x.1.1.1.2.1 x.1.1.1.2.2)
        (encPair encR encUnary) encNat from hs.comp (fst _ _))
  let encT := encPair (encPair encUnary encUnary) encUnary
  have hflt : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦
        (bitTriples r.1.1.1.1 r.1.1.1.2).filter fun q ↦
          (decide (q.1.1 ∈ renumberTriple r.1.2 r.2) && r.1.1.2.1.testBit q.2) ||
          (decide (q.1.2 ∈ renumberTriple r.1.2 r.2) && !r.1.1.2.1.testBit q.2))
      encR (encList encT) := filterWithInput hbt <| by
    let encQ := encPair encR encT
    have hbit : ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
          x.1.1.1.2.1.testBit x.2.2) encQ encBool :=
      computableInPolyTime_testBit_unary.comp (show ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
          (x.1.1.1.2.1, x.2.2)) encQ (encPair encUnary encUnary) by fun_prop)
    have hre : ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
          renumberTriple x.1.1.2 x.1.2) encQ (encList encUnary) :=
      he.comp (fst encR encT)
    fun_prop
  have hbE : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ ↦
        ((bitTriples r.1.1.1.1 r.1.1.1.2).filter fun q ↦
          (decide (q.1.1 ∈ renumberTriple r.1.2 r.2) && r.1.1.2.1.testBit q.2) ||
          (decide (q.1.2 ∈ renumberTriple r.1.2 r.2) && !r.1.1.2.1.testBit q.2)).map
          fun q ↦ (bTerm q.1.1 q.1.2 q.2, srcVert r.1.1.2.1 r.1.1.2.2))
      encR encNatEdgeList :=
    mapWithInput hflt <|
      (show ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
          bTerm x.2.1.1 x.2.1.2 x.2.2)
        (encPair encR encT) encNat from computableInPolyTime_bTerm.comp (snd _ _)).prod
      (show ComputableInPolyTime
        (fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
          srcVert x.1.1.1.2.1 x.1.1.1.2.2)
        (encPair encR encT) encNat from hs.comp (fst _ _))
  exact listAppend' huE hbE

private lemma computableInPolyTime_crossRBDSMain :
    ComputableInPolyTime crossRBDSMain (encList encNatSetList) encRBDS := by
  let encL := encList encNatSetList
  have hC0 : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ l.headD []) encL encNatSetList :=
    headD []
  have huSize : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length) encL encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctUniverse.comp hC0)
  have hb : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ bitCount l.length)
      encL encUnary := computableInPolyTime_bitCount.comp (length_list encNatSetList)
  have hrange : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ List.range (distinctUniverse (l.headD [])).length)
      encL (encList encUnary) := range.comp huSize
  have hterms1 : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦
        (List.range (distinctUniverse (l.headD [])).length).map uTerm)
      encL encNatVertexList :=
    mapWithInput hrange (computableInPolyTime_uTerm.comp (snd _ _))
  have hbt : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦
        bitTriples (distinctUniverse (l.headD [])).length (bitCount l.length))
      encL (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    computableInPolyTime_bitTriples.comp (huSize.prod hb)
  have hterms2 : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦
        (bitTriples (distinctUniverse (l.headD [])).length (bitCount l.length)).map
          fun q ↦ bTerm q.1.1 q.1.2 q.2)
      encL encNatVertexList :=
    mapWithInput hbt (computableInPolyTime_bTerm.comp (snd _ _))
  have hterms := listAppend' hterms1 hterms2
  have hzL : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ l.zipIdx)
      encL (encList (encPair encNatSetList encUnary)) :=
    ComputableInPolyTime.zipIdx encNatSetList
  let encCI := encPair encNatSetList encUnary
  let encSJ := encPair encNatVertexList encUnary
  have hzCI : ComputableInPolyTime
      (fun p : List (List (List ℕ)) × (List (List ℕ) × ℕ) ↦ p.2.1.zipIdx)
      (encPair encL encCI) (encList encSJ) :=
    (ComputableInPolyTime.zipIdx encNatVertexList).comp ((fst _ _).comp (snd _ _))
  have hsrcs : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ l.zipIdx.flatMap fun ci ↦
        ci.1.zipIdx.map fun sj ↦ srcVert ci.2 sj.2)
      encL encNatVertexList :=
    flatMapWithInput hzL <| mapWithInput hzCI <|
      computableInPolyTime_srcVert.comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod ((snd _ _).comp (snd _ _)))
  have hedgs : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ l.zipIdx.flatMap fun ci ↦
        ci.1.zipIdx.flatMap fun sj ↦
          tripleEdges (distinctUniverse (l.headD [])).length (bitCount l.length)
            ci.2 sj.2 (distinctUniverse ci.1) sj.1)
      encL encNatEdgeList :=
    flatMapWithInput hzL <| flatMapWithInput hzCI <|
      computableInPolyTime_tripleEdges.comp <|
        ((((huSize.comp ((fst _ _).comp (fst _ _))).prod
          (hb.comp ((fst _ _).comp (fst _ _)))).prod
          (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod
            ((snd _ _).comp (snd _ _)))).prod
          (computableInPolyTime_distinctUniverse.comp
            ((fst _ _).comp ((snd _ _).comp (fst _ _))))).prod
        ((fst _ _).comp (snd _ _))
  have hdiv : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length / 3) encL encUnary :=
    unary_div.comp (huSize.prod (const 3))
  have hk : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length / 3) encL encNat :=
    unary_to_binary.comp hdiv
  exact encRBDS_mk_polyTime hterms hsrcs hedgs hk

/-- `threeExactCoverToRBDS` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_threeExactCoverToRBDS :
    ComputableInPolyTime threeExactCoverToRBDS (encList encNatSetList) encRBDS := by
  have hC0 : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ l.headD [])
      (encList encNatSetList) encNatSetList := headD []
  have hat : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ allTriples (l.headD []))
      (encList encNatSetList) encBool := computableInPolyTime_allTriples.comp hC0
  have huSize : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length)
      (encList encNatSetList) encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctUniverse.comp hC0)
  have hmod : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length % 3)
      (encList encNatSetList) encUnary :=
    unary_mod.comp (huSize.prod (const 3))
  have hc1 : ComputableInPolyTime (fun l : List (List (List ℕ)) ↦ !allTriples (l.headD []))
      (encList encNatSetList) encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length == 0)
      (encList encNatSetList) encBool := unary_beq huSize (const 0)
  have hc3 : ComputableInPolyTime
      (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length % 3 != 0)
      (encList encNatSetList) encBool := by
    have heq0 : ComputableInPolyTime
        (fun l : List (List (List ℕ)) ↦ (distinctUniverse (l.headD [])).length % 3 == 0)
        (encList encNatSetList) encBool := unary_beq hmod (const 0)
    have hnot : ComputableInPolyTime
        (fun l : List (List (List ℕ)) ↦ !((distinctUniverse (l.headD [])).length % 3 == 0))
        (encList encNatSetList) encBool := by fun_prop
    exact hnot
  exact ite' hc1 (const rbdsNoInstance) <|
    ite' hc2 (const rbdsYesInstance) <|
    ite' hc3 (const rbdsNoInstance) computableInPolyTime_crossRBDSMain

private def rbdsCrossKey (C : List (List ℕ)) : ℕ :=
  2 * (distinctUniverse C).length + if allTriples C then 1 else 0

private lemma computableInPolyTime_rbdsCrossKey :
    ComputableInPolyTime rbdsCrossKey encNatSetList encUnary :=
  unary_add'
    (unary_mul' (const 2) ((length_list encNat).comp computableInPolyTime_distinctUniverse))
    (ite' computableInPolyTime_allTriples (const 1) (const 0))

/-- `ThreeExactCover` OR-cross-composes into `RBDS` parameterized by `|T|`. -/
theorem orCrossComposes_threeExactCover_rbds :
    ORCrossComposes encNatSetList ThreeExactCover encRBDS RBDSInstance.terminalCard RBDS := by
  have hlenU (C : List (List ℕ)) : (distinctUniverse C).length = C.flatten.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (nodup_distinctUniverse C)]
    congr 1; ext u; simp only [List.mem_toFinset, mem_distinctUniverse]
  refine ⟨fun p ↦ decide (rbdsCrossKey p.1 = rbdsCrossKey p.2),
    threeExactCoverToRBDS, fun m ↦ 12 * (m + 1) ^ 3,
    IsPolyEquivalence.of_key computableInPolyTime_rbdsCrossKey, by fun_prop,
    computableInPolyTime_threeExactCoverToRBDS,
    fun l hl hrel ↦ threeExactCoverToRBDS_mem_iff hl fun A hA B hB ↦ ?_,
    fun n l hl _ hlen ↦ threeExactCoverToRBDS_terminalCard_le n l hl hlen⟩
  have heq : 2 * (distinctUniverse A).length + (if allTriples A then 1 else 0) =
      2 * (distinctUniverse B).length + (if allTriples B then 1 else 0) :=
    of_decide_eq_true (hrel A hA B hB)
  have h1 : allTriples A = allTriples B := by
    cases hA' : allTriples A <;> cases hB' : allTriples B <;> simp [hA', hB'] at heq <;>
      first | rfl | omega
  have h2 : (distinctUniverse A).length = (distinctUniverse B).length := by
    cases hA' : allTriples A <;> simp [h1 ▸ hA', hA'] at heq <;> omega
  exact ⟨by rw [← allTriples_iff, ← allTriples_iff, h1], by rw [← hlenU, ← hlenU, h2]⟩

/-- **Red-Blue Dominating Set compression lower bound** (Fomin, Lokshtanov, Saurabh, and Zehavi
2019, Theorem 15.18): `RBDS` parameterized by `|T|` does not admit a polynomial compression unless
`coNP ⊆ NP/poly`. -/
theorem not_hasPolyCompression_rbds {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS :=
  not_hasPolyCompression_of_orCrossComposes ThreeExactCover_npHard
    orCrossComposes_threeExactCover_rbds hcoNP

/-- `RBDS` parameterized by `|T|` does not admit a polynomial kernel unless `coNP ⊆ NP/poly`. -/
theorem not_hasPolyKernel_rbds {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyKernel encRBDS RBDSInstance.terminalCard RBDS :=
  not_hasPolyKernel_of_orCrossComposes ThreeExactCover_npHard
    orCrossComposes_threeExactCover_rbds hcoNP

/-- A polynomial compression for `RBDS` parameterized by `|T|` implies `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_hasPolyCompression_rbds
    (h : HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS) {δ : Type}
    (encC : δ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_orCrossComposes ThreeExactCover_npHard
    orCrossComposes_threeExactCover_rbds h encC

/-- `RBDS` parameterized by `|T|` does not admit a polynomial compression unless `PH = Σ₃^p`. -/
theorem not_hasPolyCompression_rbds_of_PH_ne_SigmaP_three {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyCompression encRBDS RBDSInstance.terminalCard RBDS :=
  not_hasPolyCompression_of_orCrossComposes_of_PH_ne_SigmaP_three ThreeExactCover_npHard
    orCrossComposes_threeExactCover_rbds hPH

end PaperLib.Computability
