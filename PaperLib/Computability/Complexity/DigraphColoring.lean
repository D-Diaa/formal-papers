module

public import PaperLib.Combinatorics.Digraph.Dichromatic
public import PaperLib.Computability.Complexity.DirectedClique.Basic
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Digraph $k$-Acyclic Colorability: $\mathrm{NP}$-Membership and $\mathrm{NP}$-Completeness

Formalizes canonical Digraph $k$-Acyclic Colorability (`Computability.kAcyclicColorableLanguage`)
for every palette size $k \in \mathbb{N}$ over `Digraph.FinDigraph` and `Digraph.encodeFinDigraph`
under standard Lean axioms:

1. **Language, monotonicity, clique witnesses, and tractable small palettes ($k = 0, 1$)**:
   proves the topological-rank characterizations `Digraph.isAcyclic_iff_exists_rank` and
   `Digraph.isAcyclicColoring_iff_exists_rank`, defines `Computability.kAcyclicColorableLanguage`,
   constructs bidirected complete-digraph separation witnesses
   `Computability.symmetricCliqueFinDigraph`, and establishes polynomial-time tractability (`InP`)
   at $k = 0$ and $k = 1$.
2. **Uniform $\mathrm{NP}$-membership for all $k \in \mathbb{N}$**:
   proves `Computability.kAcyclicColorableLanguage_inNP` via a polynomial-time certificate
   combining one-hot vertex palette bits with unary vertex topological ranks of total length
   $(k + n) \cdot n \le (k + 1) \cdot n^2$.
3. **Karp reduction for $k = 2$, clique join, and $\mathrm{NP}$-completeness ($2 \le k$)**:
   constructs the polynomial-time reduction `Computability.threeSATToTwoAcyclicColorable` from
   canonical 3-SAT (`Computability.threeSATLanguage`) to Digraph $2$-Acyclic Colorability via
   directed-triangle clause gadgets, constructs the symmetric-clique join
   `Computability.joinSymmetricCliqueFinDigraph` preserving $(c + m)$-acyclic colorability, and
   deduces unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the
   $\mathrm{P} = \mathrm{NP}$ collapse criterion for every $k \ge 2$ (Bokal–Fijavž–Juvan–Kayll–Mohar
   2004).

## Main declarations

- **Topological rank & language witnesses**:
  `Digraph.isAcyclic_iff_exists_rank`, `Digraph.isAcyclicColoring_iff_exists_rank`,
  `Computability.kAcyclicColorableLanguage`, `Computability.kAcyclicColorableLanguage_def`,
  `Computability.mem_kAcyclicColorableLanguage_iff`, `Computability.kAcyclicColorableLanguage_mono`,
  `Computability.symmetricCliqueFinDigraph`, `Computability.symmetricCliqueFinDigraph_mem`,
  `Computability.symmetricCliqueFinDigraph_succ_not_mem`,
  `Computability.exists_mem_and_not_mem_kAcyclicColorableLanguage`.
- **Small palettes ($k = 0, 1$) & general $\mathrm{NP}$-membership**:
  `Computability.mem_kAcyclicColorableLanguage_zero_iff`,
  `Computability.kAcyclicColorableLanguage_zero_inP`,
  `Computability.mem_kAcyclicColorableLanguage_one_iff`,
  `Computability.kAcyclicColorableLanguage_one_inP`,
  `Computability.kAcyclicColorableLanguage_inNP`.
- **3-SAT to $2$-dicoloring & symmetric-clique join ($2 \le k$)**:
  `Computability.threeSATToTwoAcyclicColorable`,
  `Computability.isLoopless_threeSATToTwoAcyclicColorable`,
  `Computability.threeSATToTwoAcyclicColorable_mem_iff`,
  `Computability.computableInPolyTime_threeSATToTwoAcyclicColorable`,
  `Computability.polyTimeManyOneReducible_threeSAT_twoAcyclicColorable`,
  `Computability.joinSymmetricCliqueFinDigraph`,
  `Computability.acyclicColorable_joinSymmetricCliqueFinDigraph_iff`,
  `Computability.computableInPolyTime_joinSymmetricCliqueFinDigraph`,
  `Computability.polyTimeManyOneReducible_kAcyclicColorable_of_le`,
  `Computability.kAcyclicColorableLanguage_isNPHard`,
  `Computability.kAcyclicColorableLanguage_isNPComplete`,
  `Computability.inP_kAcyclicColorableLanguage_iff_eq`.
-/

public section

open Finset Function Relation

namespace Digraph
section TopologicalRank
variable {V : Type*}

/-- Any vertex ranking strictly increasing along arcs certifies acyclicity of `D`. -/
theorem isAcyclic_of_rank {D : Digraph V} (rk : V → ℕ)
    (hrk : ∀ ⦃u v : V⦄, D.Adj u v → rk u < rk v) : D.IsAcyclic := by
  intro u huu
  have hlt : ∀ {x y : V}, TransGen D.Adj x y → rk x < rk y := by
    intro x y htr
    induction htr with
    | single h => exact hrk h
    | tail _ h ih => exact ih.trans (hrk h)
  exact Nat.lt_irrefl _ (hlt huu)

/-- Any vertex ranking strictly increasing along monochromatic arcs certifies that `c` is an
acyclic coloring of `D`. -/
theorem isAcyclicColoring_of_rank {D : Digraph V} {α : Type*} (c : V → α) (rk : V → ℕ)
    (hrk : ∀ ⦃u v : V⦄, D.Adj u v → c u = c v → rk u < rk v) : D.IsAcyclicColoring c := by
  rw [Digraph.isAcyclicColoring_iff]
  intro a
  exact isAcyclic_of_rank (fun x : c ⁻¹' {a} ↦ rk x.1) fun x y hadj ↦
    hrk (induce_adj.mp hadj) (x.2.trans y.2.symm)

/-- A finite digraph `D` is acyclic if and only if it admits a vertex ranking `rk : V → ℕ` bounded
by `Fintype.card V` that strictly increases along every arc. -/
theorem isAcyclic_iff_exists_rank [Fintype V] (D : Digraph V) :
    D.IsAcyclic ↔ ∃ rk : V → ℕ, (∀ v : V, rk v < Fintype.card V) ∧
      ∀ ⦃u v : V⦄, D.Adj u v → rk u < rk v := by
  classical
  refine ⟨fun hacyc ↦ ?_, fun ⟨rk, _, hrk⟩ ↦ isAcyclic_of_rank rk hrk⟩
  let anc : V → Finset V := fun u ↦ Finset.univ.filter fun z ↦ TransGen D.Adj z u
  refine ⟨fun u ↦ (anc u).card, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · have hnot : v ∉ anc v := by simp [anc, hacyc v]
    calc (anc v).card ≤ (Finset.univ.erase v).card :=
          Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
            ⟨fun hzv ↦ hnot (hzv ▸ hz), Finset.mem_univ z⟩
      _ < Finset.univ.card := Finset.card_erase_lt_of_mem (Finset.mem_univ v)
      _ = Fintype.card V := Finset.card_univ
  · have hnot : u ∉ anc u := by simp [anc, hacyc u]
    have hsub : insert u (anc u) ⊆ anc v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single huv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .tail (Finset.mem_filter.mp hz').2 huv⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot, Nat.succ_le_iff] at hcard

/-- A coloring `c : V → α` of a finite digraph `D` is acyclic if and only if there exists a rank
map `rk : V → ℕ` bounded by `Fintype.card V` that strictly increases along every monochromatic
arc. -/
theorem isAcyclicColoring_iff_exists_rank [Fintype V] (D : Digraph V) {α : Type*} (c : V → α) :
    D.IsAcyclicColoring c ↔ ∃ rk : V → ℕ, (∀ v : V, rk v < Fintype.card V) ∧
      ∀ ⦃u v : V⦄, D.Adj u v → c u = c v → rk u < rk v := by
  let H : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ c u = c v⟩
  suffices D.IsAcyclicColoring c ↔ H.IsAcyclic by
    rw [this, H.isAcyclic_iff_exists_rank]
    exact ⟨fun ⟨rk, hbd, hrk⟩ ↦ ⟨rk, hbd, fun _ _ hadj heq ↦ hrk ⟨hadj, heq⟩⟩,
      fun ⟨rk, hbd, hrk⟩ ↦ ⟨rk, hbd, fun _ _ ⟨hadj, heq⟩ ↦ hrk hadj heq⟩⟩
  rw [Digraph.isAcyclicColoring_iff]
  constructor
  · intro hc u huu
    have hlift : ∀ {y : V}, TransGen H.Adj u y →
        ∃ hy : c y = c u, TransGen (D.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨y, hy⟩ := by
      intro y htr
      induction htr with
      | single h => exact ⟨h.2.symm, .single (induce_adj.mpr h.1)⟩
      | tail _ h ih =>
        obtain ⟨hb, htb⟩ := ih
        exact ⟨h.2.symm.trans hb, .tail htb (induce_adj.mpr h.1)⟩
    obtain ⟨_, htr⟩ := hlift huu
    exact hc (c u) ⟨u, rfl⟩ htr
  · intro hH a x hxx
    have hproj : ∀ {p q : c ⁻¹' {a}}, TransGen (D.induce (c ⁻¹' {a})).Adj p q →
        TransGen H.Adj p.1 q.1 := by
      intro p q htr
      induction htr with
      | @single b h => exact .single ⟨induce_adj.mp h, p.2.trans b.2.symm⟩
      | @tail b d _ h ih => exact .tail ih ⟨induce_adj.mp h, b.2.trans d.2.symm⟩
    exact hH x.1 (hproj hxx)

end TopologicalRank
end Digraph

namespace Computability

/-! ### Section 1: Digraph $k$-Acyclic Colorability Language, Witnesses, and Small Palettes -/

/-- Canonical Digraph $k$-Acyclic Colorability (dicolourability) decision language over
`Digraph.FinDigraph`: loopless finite digraphs `I = ⟨n, D⟩` admitting an acyclic `Fin k`-coloring
(`D.AcyclicColorable k`). -/
def kAcyclicColorableLanguage (k : ℕ) : Set Digraph.FinDigraph :=
  {I | I.2.IsLoopless ∧ I.2.AcyclicColorable k}

lemma kAcyclicColorableLanguage_def (k : ℕ) :
    kAcyclicColorableLanguage k =
      {I : Digraph.FinDigraph | I.2.IsLoopless ∧ I.2.AcyclicColorable k} := by rfl

@[simp, grind =]
lemma mem_kAcyclicColorableLanguage_iff {k : ℕ} {I : Digraph.FinDigraph} :
    I ∈ kAcyclicColorableLanguage k ↔ I.2.IsLoopless ∧ I.2.AcyclicColorable k := Iff.rfl

/-- Monotonicity of Digraph $k$-Acyclic Colorability in the palette size. -/
theorem kAcyclicColorableLanguage_mono {k l : ℕ} (hkl : k ≤ l) :
    kAcyclicColorableLanguage k ⊆ kAcyclicColorableLanguage l :=
  fun _ ⟨hloop, hcol⟩ ↦ ⟨hloop, hcol.mono hkl⟩

/-- The bidirected complete finite digraph $\overleftrightarrow{K}_k$ on `Fin k`. -/
@[expose] def symmetricCliqueFinDigraph (k : ℕ) : Digraph.FinDigraph :=
  ⟨k, (⊤ : SimpleGraph (Fin k)).toDigraph⟩

lemma symmetricCliqueFinDigraph_def (k : ℕ) :
    symmetricCliqueFinDigraph k = ⟨k, (⊤ : SimpleGraph (Fin k)).toDigraph⟩ := rfl

@[simp, grind =]
lemma symmetricCliqueFinDigraph_fst (k : ℕ) : (symmetricCliqueFinDigraph k).1 = k := rfl

@[simp, grind =]
lemma symmetricCliqueFinDigraph_snd (k : ℕ) :
    (symmetricCliqueFinDigraph k).2 = (⊤ : SimpleGraph (Fin k)).toDigraph := rfl

/-- For every $k \in \mathbb{N}$, $\overleftrightarrow{K}_k$ belongs to
`kAcyclicColorableLanguage k`. -/
theorem symmetricCliqueFinDigraph_mem (k : ℕ) :
    symmetricCliqueFinDigraph k ∈ kAcyclicColorableLanguage k :=
  ⟨(⊤ : SimpleGraph (Fin k)).isLoopless_toDigraph,
    ((⊤ : SimpleGraph (Fin k)).acyclicColorable_toDigraph_iff k).mpr ⟨SimpleGraph.selfColoring ⊤⟩⟩

/-- For every $k \in \mathbb{N}$, $\overleftrightarrow{K}_{k + 1}$ does not belong to
`kAcyclicColorableLanguage k`. -/
theorem symmetricCliqueFinDigraph_succ_not_mem (k : ℕ) :
    symmetricCliqueFinDigraph (k + 1) ∉ kAcyclicColorableLanguage k := by
  rintro ⟨_, hcol⟩
  have hcol' : (⊤ : SimpleGraph (Fin (k + 1))).Colorable k :=
    ((⊤ : SimpleGraph (Fin (k + 1))).acyclicColorable_toDigraph_iff k).mp hcol
  have hk := hcol'.card_le_of_pairwise_adj (id : Fin (k + 1) → Fin (k + 1)) fun _ _ hij ↦ hij
  simp at hk

/-- Non-vacuity and non-tautology for every $k \in \mathbb{N}$. -/
theorem exists_mem_and_not_mem_kAcyclicColorableLanguage (k : ℕ) :
    ∃ I₁ I₂ : Digraph.FinDigraph,
      I₁ ∈ kAcyclicColorableLanguage k ∧ I₂ ∉ kAcyclicColorableLanguage k :=
  ⟨symmetricCliqueFinDigraph k, symmetricCliqueFinDigraph (k + 1),
    symmetricCliqueFinDigraph_mem k, symmetricCliqueFinDigraph_succ_not_mem k⟩

/-! ### Section 2: Local `ArrayMachine` Combinators and Encoding Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getD_encodeFinDigraph_eq (I : Digraph.FinDigraph) {idx : ℕ}
    (hidx : idx < I.1 * I.1) :
    (Digraph.encodeFinDigraph I).getD idx false = true ↔
      I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
        ⟨idx % I.1, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)⟩ := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
  let i : Fin I.1 := ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
  let j : Fin I.1 := ⟨idx % I.1, Nat.mod_lt idx hpos⟩
  have hmul : i.1 * I.1 + j.1 = idx := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1
  have h := Digraph.encodeFinDigraph_getD_eq_true_iff I i j
  rwa [hmul] at h

private lemma getD_flatMap_const (n k : ℕ) (g : ℕ → List Bool) (hg : ∀ u, (g u).length = k)
    {u r : ℕ} (hu : u < n) (hr : r < k) :
    ((List.range n).flatMap g).getD (k * u + r) false = (g u).getD r false := by
  induction n with
  | zero => exact (Nat.not_lt_zero u hu).elim
  | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = k * n := by
      rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg a), List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hun : u < n
    · have hlt : k * u + r < ((List.range n).flatMap g).length := by rw [hlen]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      exact ih hun
    · obtain rfl : u = n := by omega
      have hge : ((List.range u).flatMap g).length ≤ k * u + r := by rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen,
        show k * u + r - k * u = r by omega, ← List.getD_eq_getElem?_getD]

private lemma length_filter_lt_range : ∀ {n m : ℕ}, m ≤ n →
    ((List.range n).filter fun q ↦ decide (q < m)).length = m
  | 0, m, hm => by simp [Nat.eq_zero_of_le_zero hm]
  | n + 1, m, hm => by
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hmn : m ≤ n
    · have hn : decide (n < m) = false := decide_eq_false (by omega)
      simp [hn, length_filter_lt_range hmn]
    · obtain rfl : m = n + 1 := by omega
      have hlt : ∀ q ∈ List.range n, decide (q < n + 1) = true := fun q hq ↦
        decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hq))
      rw [List.filter_eq_self.mpr hlt, List.length_range]
      simp

/-! ### Section 3: Small Palettes ($k = 0, 1$) and General $\mathrm{NP}$-Membership -/

/-- A finite digraph belongs to `kAcyclicColorableLanguage 0` if and only if `I.1 = 0`. -/
theorem mem_kAcyclicColorableLanguage_zero_iff {I : Digraph.FinDigraph} :
    I ∈ kAcyclicColorableLanguage 0 ↔ I.1 = 0 := by
  rw [mem_kAcyclicColorableLanguage_iff, Digraph.acyclicColorable_zero_iff]
  constructor
  · rintro ⟨_, hemp⟩
    by_contra hne
    exact hemp.false ⟨0, Nat.pos_of_ne_zero hne⟩
  · intro h0
    refine ⟨fun u _ ↦ (h0 ▸ u).elim0, ⟨fun u ↦ (h0 ▸ u).elim0⟩⟩

/-- Digraph $0$-Acyclic Colorability belongs to `InP Digraph.encodeFinDigraph`. -/
theorem kAcyclicColorableLanguage_zero_inP :
    InP Digraph.encodeFinDigraph (kAcyclicColorableLanguage 0) := by
  have hd : ComputableInPolyTime Digraph.encodeFinDigraph encodeBool
      (fun I ↦ decide ((Digraph.encodeFinDigraph I).length = 0)) :=
    peq (computableInPolyTime_length Digraph.encodeFinDigraph) (pconst 0)
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hd⟩
  rw [mem_kAcyclicColorableLanguage_zero_iff, Digraph.length_encodeFinDigraph, decide_eq_true_eq,
    Nat.mul_eq_zero, or_self]

/-- A finite digraph belongs to `kAcyclicColorableLanguage 1` if and only if it is loopless and
acyclic. -/
theorem mem_kAcyclicColorableLanguage_one_iff {I : Digraph.FinDigraph} :
    I ∈ kAcyclicColorableLanguage 1 ↔ I.2.IsLoopless ∧ I.2.IsAcyclic := by
  rw [mem_kAcyclicColorableLanguage_iff, Digraph.acyclicColorable_one_iff]

/-- Digraph $1$-Acyclic Colorability belongs to `InP Digraph.encodeFinDigraph`. -/
theorem kAcyclicColorableLanguage_one_inP :
    InP Digraph.encodeFinDigraph (kAcyclicColorableLanguage 1) := by
  have heq : kAcyclicColorableLanguage 1 = fixedDirectedCliqueLanguage 1 := by
    ext I
    rw [mem_kAcyclicColorableLanguage_one_iff, mem_fixedDirectedCliqueLanguage_iff]
    exact ⟨fun ⟨hl, ha⟩ ↦ ⟨hl, Nat.zero_lt_one, (Digraph.directedCliqueNum_le_one_iff hl).mpr ha⟩,
      fun ⟨hl, _, hle⟩ ↦ ⟨hl, (Digraph.directedCliqueNum_le_one_iff hl).mp hle⟩⟩
  rw [heq]
  exact fixedDirectedCliqueLanguage_one_inP

/-- For every palette size $k \in \mathbb{N}$, Digraph $k$-Acyclic Colorability
(`kAcyclicColorableLanguage k`) belongs unconditionally to `InNP Digraph.encodeFinDigraph`. -/
theorem kAcyclicColorableLanguage_inNP (k : ℕ) :
    InNP Digraph.encodeFinDigraph (kAcyclicColorableLanguage k) := by
  let enc := encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUU := encodeProdList encU unaryUnit
  have hD : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : Digraph.FinDigraph × List Bool ↦ Digraph.encodeFinDigraph p.1) :=
    pfst.comp computableInPolyTime_finDigraph_bits
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : Digraph.FinDigraph × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : Digraph.FinDigraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finDigraph
  have hloop : ComputableInPolyTime enc encodeBool
      (fun p : Digraph.FinDigraph × List Bool ↦ isLooplessBits id p.1) :=
    pfst.comp (computableInPolyTime_isLooplessBits
      (computableInPolyTime_id Digraph.encodeFinDigraph))
  have hwUU : ComputableInPolyTime encUU (id : List Bool → List Bool)
      (fun q : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp hw)
  have huUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hrUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hnUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    pfst.comp (pfst.comp hN)
  have hhasColor := hN.forall_lt
    ((pconst k).exists_lt (pgetD hwUU (padd (pmul (pconst k) huUU) hrUU)))
  have hrkOf : ComputableInPolyTime encU unaryUnit
      (fun q : (Digraph.FinDigraph × List Bool) × ℕ ↦
        ((List.range q.1.1.1).filter fun s ↦
          q.1.2.getD (k * q.1.1.1 + q.1.1.1 * q.2 + s) false).length) :=
    (pfst.comp hN).count_lt
      (pgetD hwUU (padd (padd (pmul (pconst k) hnUU) (pmul hnUU huUU)) hrUU))
  have hadjBit := pgetD (pfst.comp hD) psnd
  have huIdxU := pdiv psnd (pfst.comp hN)
  have hvIdxU := pmod psnd (pfst.comp hN)
  have huIdxUU := pdiv huUU hnUU
  have hvIdxUU := pmod huUU hnUU
  have hbitU := pgetD hwUU (padd (pmul (pconst k) huIdxUU) hrUU)
  have hbitV := pgetD hwUU (padd (pmul (pconst k) hvIdxUU) hrUU)
  have hnoSameCol := (pconst k).forall_lt (hbitU.and hbitV).not
  have hrkU := (pfst.prodMk huIdxU).comp hrkOf
  have hrkV := (pfst.prodMk hvIdxU).comp hrkOf
  have hadjCheck := (pfst.comp (computableInPolyTime_length Digraph.encodeFinDigraph)).forall_lt
    (hadjBit.not.or (hnoSameCol.or (plt hrkU hrkV)))
  refine inNP_iff.mpr
    ⟨Polynomial.C (k + 1) * Polynomial.X, _, (hloop.and hhasColor).and hadjCheck, fun I ↦ ?_⟩
  simp only [mem_kAcyclicColorableLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Digraph.length_encodeFinDigraph, Bool.and_eq_true,
    isLooplessBits_eq_true_iff, id_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨hloopI, ⟨c, hc⟩⟩
    obtain ⟨rk, hrk_lt, hrk_mono⟩ := (I.2.isAcyclicColoring_iff_exists_rank c).mp hc
    let gCol : ℕ → List Bool := fun u ↦
      (List.range k).map fun r ↦ if h : u < I.1 then decide ((c ⟨u, h⟩).1 = r) else false
    let gRk : ℕ → List Bool := fun u ↦
      (List.range I.1).map fun q ↦ if h : u < I.1 then decide (q < rk ⟨u, h⟩) else false
    have hgCol : ∀ u, (gCol u).length = k := fun _ ↦ by simp [gCol]
    have hgRk : ∀ u, (gRk u).length = I.1 := fun _ ↦ by simp [gRk]
    let wCol := (List.range I.1).flatMap gCol
    let wRk := (List.range I.1).flatMap gRk
    let w := wCol ++ wRk
    have hwColLen : wCol.length = k * I.1 := by
      simp only [wCol, List.length_flatMap, List.map_congr_left (fun u _ ↦ hgCol u),
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    have hwRkLen : wRk.length = I.1 * I.1 := by
      simp only [wRk, List.length_flatMap, List.map_congr_left (fun u _ ↦ hgRk u),
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    have hwColGet : ∀ {u r : ℕ} (hu : u < I.1) (hr : r < k),
        w.getD (k * u + r) false = decide ((c ⟨u, hu⟩).1 = r) := fun {u r} hu hr ↦ by
      have hlt : k * u + r < wCol.length := by rw [hwColLen]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
        getD_flatMap_const I.1 k gCol hgCol hu hr]
      have hrg : r < (gCol u).length := by rw [hgCol]; exact hr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrg, Option.getD_some]
      simp [gCol, hu]
    have hwRkGet : ∀ {u q : ℕ} (hu : u < I.1) (hq : q < I.1),
        w.getD (k * I.1 + I.1 * u + q) false = decide (q < rk ⟨u, hu⟩) := fun {u q} hu hq ↦ by
      have hge : wCol.length ≤ k * I.1 + I.1 * u + q := by rw [hwColLen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hwColLen,
        show k * I.1 + I.1 * u + q - k * I.1 = I.1 * u + q by omega,
        ← List.getD_eq_getElem?_getD, getD_flatMap_const I.1 I.1 gRk hgRk hu hq]
      have hqg : q < (gRk u).length := by rw [hgRk]; exact hq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqg, Option.getD_some]
      simp [gRk, hu]
    have hwRkCount : ∀ {u : ℕ} (hu : u < I.1),
        ((List.range I.1).filter fun q ↦ w.getD (k * I.1 + I.1 * u + q) false).length =
          rk ⟨u, hu⟩ := fun {u} hu ↦ by
      have hcongr : ((List.range I.1).filter fun q ↦ w.getD (k * I.1 + I.1 * u + q) false) =
          (List.range I.1).filter fun q ↦ decide (q < rk ⟨u, hu⟩) :=
        List.filter_congr fun q hq ↦ hwRkGet hu (List.mem_range.mp hq)
      rw [hcongr]
      have hrk_le : rk ⟨u, hu⟩ ≤ I.1 := by simpa [Fintype.card_fin] using (hrk_lt ⟨u, hu⟩).le
      exact length_filter_lt_range hrk_le
    refine ⟨w, ?_, ⟨⟨hloopI, fun u hu ↦ ?_⟩, fun idx hidx ↦ ?_⟩⟩
    · rw [List.length_append, hwColLen, hwRkLen, Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.le_mul_self I.1)) _
    · refine ⟨(c ⟨u, hu⟩).1, (c ⟨u, hu⟩).2, ?_⟩
      rw [hwColGet hu (c ⟨u, hu⟩).2, decide_eq_true_eq]
    · by_cases hbit : (Digraph.encodeFinDigraph I).getD idx false = true
      · right
        have hadj := (getD_encodeFinDigraph_eq I hidx).mp hbit
        have hu_lt : idx / I.1 < I.1 := Nat.div_lt_of_lt_mul hidx
        have hv_lt : idx % I.1 < I.1 :=
          Nat.mod_lt idx (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)
        by_cases hsame : c ⟨idx / I.1, hu_lt⟩ = c ⟨idx % I.1, hv_lt⟩
        · right
          rw [hwRkCount hu_lt, hwRkCount hv_lt]
          exact hrk_mono hadj hsame
        · left
          intro r hr
          rw [hwColGet hu_lt hr, hwColGet hv_lt hr]
          by_contra hboth
          push Not at hboth
          have hcu : (c ⟨idx / I.1, hu_lt⟩).1 = r :=
            of_decide_eq_true (Bool.eq_true_of_ne_false hboth.1)
          have hcv : (c ⟨idx % I.1, hv_lt⟩).1 = r :=
            of_decide_eq_true (Bool.eq_true_of_ne_false hboth.2)
          exact hsame (Fin.ext (hcu.trans hcv.symm))
      · left; exact Bool.eq_false_iff.mpr hbit
  · rintro ⟨w, _, ⟨hloopI, hhas⟩, hadj⟩
    refine ⟨hloopI, ?_⟩
    let col (u : Fin I.1) : Fin k :=
      ⟨Classical.choose (hhas u.1 u.2), (Classical.choose_spec (hhas u.1 u.2)).1⟩
    let rk (u : Fin I.1) : ℕ :=
      ((List.range I.1).filter fun q ↦ w.getD (k * I.1 + I.1 * u.1 + q) false).length
    refine ⟨col, Digraph.isAcyclicColoring_of_rank col rk fun u v huv heq ↦ ?_⟩
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
    let idx := u.1 * I.1 + v.1
    have hidx : idx < I.1 * I.1 := by dsimp only [idx]; nlinarith [u.2, v.2]
    have hdiv : idx / I.1 = u.1 := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero]
    have hmod : idx % I.1 = v.1 := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
    have htrue : (Digraph.encodeFinDigraph I).getD idx false = true := by
      dsimp only [idx]
      exact (Digraph.encodeFinDigraph_getD_eq_true_iff I u v).mpr huv
    rcases hadj idx hidx with hno | hdiff | hlt
    · rw [hno] at htrue; exact Bool.noConfusion htrue
    · exfalso
      let r := (col u).1
      have hr_lt : r < k := (col u).2
      have hru : w.getD (k * u.1 + r) false = true := (Classical.choose_spec (hhas u.1 u.2)).2
      have hrv : w.getD (k * v.1 + r) false = true := by
        have hr_eq : r = (col v).1 := congrArg Fin.val heq
        rw [hr_eq]; exact (Classical.choose_spec (hhas v.1 v.2)).2
      have hconf := hdiff r hr_lt
      rw [hdiv, hmod, hru, hrv] at hconf
      rcases hconf with h | h <;> exact Bool.noConfusion h
    · simpa only [rk, hdiv, hmod] using hlt

/-! ### Section 4: Karp Reduction from 3-SAT to $2$-Dicoloring & Symmetric-Clique Joins -/

private def twoDicolArc (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let off := 1 + 2 * n
  let N := off + 3 * m
  let fromFalse := decide (u = 0) && decide (off ≤ v) && decide (v < N)
  let partner := if (u - 1) % 2 = 0 then u + 1 else u - 1
  let fromLit := decide (1 ≤ u) && decide (u < off) &&
    (decide (v = 0) || decide (v = partner))
  let j := (u - off) / 3
  let r := (u - off) % 3
  let nextCyc := off + 3 * j + (r + 1) % 3
  let l1 := 1 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
  let l2 := 1 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
  let l3 := 1 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
  let tgt := if r = 0 then l1 else if r = 1 then l2 else l3
  let fromCl := decide (off ≤ u) && decide (u < N) &&
    (decide (v = nextCyc) || decide (v = tgt))
  fromFalse || fromLit || fromCl

/-- Polynomial-time reduction from canonical 3-SAT (`ThreeSATInstance`) to Digraph $2$-Acyclic
Colorability on `N = 1 + 2 * Φ.numVars + 3 * Φ.clauses.length` vertices: a reference vertex `0`
representing `false`, literal digons `{1 + 2*i, 1 + 2*i + 1}` with arcs into `0`, and directed
$3$-cycle clause gadgets `{off + 3*j + r}` (`r ∈ {0, 1, 2}`) receiving arcs from `0` and sending
arcs to their three target literal vertices. -/
def threeSATToTwoAcyclicColorable (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  ⟨1 + 2 * Φ.numVars + 3 * Φ.clauses.length,
    { Adj := fun u v ↦ twoDicolArc Φ u.1 v.1 = true }⟩

@[simp]
lemma threeSATToTwoAcyclicColorable_fst (Φ : ThreeSATInstance) :
    (threeSATToTwoAcyclicColorable Φ).1 = 1 + 2 * Φ.numVars + 3 * Φ.clauses.length := by rfl

private lemma threeSATToTwoAcyclicColorable_adj (Φ : ThreeSATInstance)
    (u v : Fin (threeSATToTwoAcyclicColorable Φ).1) :
    (threeSATToTwoAcyclicColorable Φ).2.Adj u v ↔ twoDicolArc Φ u.1 v.1 = true := Iff.rfl

private lemma clauseLit_lt_two_off (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    1 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 < 1 + 2 * Φ.numVars ∧
    1 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 < 1 + 2 * Φ.numVars ∧
    1 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1 < 1 + 2 * Φ.numVars := by
  simp only [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
    clauseLit1Pol_of_lt hj, clauseLit2Pol_of_lt hj, clauseLit3Pol_of_lt hj]
  have h1 := (Φ.clauses[j]'hj).1.1.2
  have h2 := (Φ.clauses[j]'hj).2.1.1.2
  have h3 := (Φ.clauses[j]'hj).2.2.1.2
  refine ⟨?_, ?_, ?_⟩
  · cases (Φ.clauses[j]'hj).1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · cases (Φ.clauses[j]'hj).2.1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · cases (Φ.clauses[j]'hj).2.2.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Every output digraph of `threeSATToTwoAcyclicColorable` is loopless. -/
theorem isLoopless_threeSATToTwoAcyclicColorable (Φ : ThreeSATInstance) :
    (threeSATToTwoAcyclicColorable Φ).2.IsLoopless := by
  intro u hu
  change twoDicolArc Φ u.1 u.1 = true at hu
  simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with (⟨⟨hu0, hoff⟩, _⟩ | ⟨⟨hu1, _⟩, h0 | hpart⟩) | ⟨⟨huoff, huN⟩, hcyc | htgt⟩
  · omega
  · omega
  · split_ifs at hpart <;> omega
  · have hr : (u.1 - (1 + 2 * Φ.numVars)) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hdiv : u.1 = (1 + 2 * Φ.numVars) + 3 * ((u.1 - (1 + 2 * Φ.numVars)) / 3) +
        (u.1 - (1 + 2 * Φ.numVars)) % 3 := by omega
    rcases (show (u.1 - (1 + 2 * Φ.numVars)) % 3 = 0 ∨
        (u.1 - (1 + 2 * Φ.numVars)) % 3 = 1 ∨
        (u.1 - (1 + 2 * Φ.numVars)) % 3 = 2 by omega) with h | h | h <;> omega
  · have hj : (u.1 - (1 + 2 * Φ.numVars)) / 3 < Φ.clauses.length := by omega
    have hlt := clauseLit_lt_two_off Φ hj
    split_ifs at htgt <;> omega

private lemma isAcyclicColoring_perm_comp {V : Type*} {D : Digraph V} {n : ℕ}
    {c : V → Fin n} (hc : D.IsAcyclicColoring c) (σ : Equiv.Perm (Fin n)) :
    D.IsAcyclicColoring (σ ∘ c) := by
  rw [Digraph.isAcyclicColoring_iff] at hc ⊢
  intro a
  have hpre : (σ ∘ c) ⁻¹' {a} = c ⁻¹' {σ.symm a} := by
    ext x; simp [Equiv.eq_symm_apply]
  rw [hpre]
  exact hc (σ.symm a)

private lemma not_mono_triangle {V : Type*} {D : Digraph V} {n : ℕ} {c : V → Fin n}
    (hc : D.IsAcyclicColoring c) {x y z : V} (hxy : D.Adj x y) (hyz : D.Adj y z)
    (hzx : D.Adj z x) (hcy : c y = c x) (hcz : c z = c x) : False := by
  rw [Digraph.isAcyclicColoring_iff] at hc
  have h1 : (D.induce (c ⁻¹' {c x})).Adj ⟨x, rfl⟩ ⟨y, hcy⟩ := Digraph.induce_adj.mpr hxy
  have h2 : (D.induce (c ⁻¹' {c x})).Adj ⟨y, hcy⟩ ⟨z, hcz⟩ := Digraph.induce_adj.mpr hyz
  have h3 : (D.induce (c ⁻¹' {c x})).Adj ⟨z, hcz⟩ ⟨x, rfl⟩ := Digraph.induce_adj.mpr hzx
  exact hc (c x) ⟨x, rfl⟩ (.tail (.tail (.single h1) h2) h3)

private lemma not_mono_digon {V : Type*} {D : Digraph V} {n : ℕ} {c : V → Fin n}
    (hc : D.IsAcyclicColoring c) {x y : V} (hxy : D.Adj x y) (hyx : D.Adj y x) : c x ≠ c y := by
  intro heq
  rw [Digraph.isAcyclicColoring_iff] at hc
  have h1 : (D.induce (c ⁻¹' {c x})).Adj ⟨x, rfl⟩ ⟨y, heq.symm⟩ := Digraph.induce_adj.mpr hxy
  have h2 : (D.induce (c ⁻¹' {c x})).Adj ⟨y, heq.symm⟩ ⟨x, rfl⟩ := Digraph.induce_adj.mpr hyx
  exact hc (c x) ⟨x, rfl⟩ (.tail (.single h1) h2)

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma threeSATToTwoAcyclicColorable_sound (Φ : ThreeSATInstance)
    (h : threeSATToTwoAcyclicColorable Φ ∈ kAcyclicColorableLanguage 2) :
    Φ ∈ threeSATLanguage := by
  obtain ⟨_, ⟨c₀, hc₀⟩⟩ := h
  let N := (threeSATToTwoAcyclicColorable Φ).1
  have hN : N = 1 + 2 * Φ.numVars + 3 * Φ.clauses.length := rfl
  let v0 : Fin N := ⟨0, by omega⟩
  obtain ⟨C, hC, hC0⟩ : ∃ C : Fin N → Fin 2,
      (threeSATToTwoAcyclicColorable Φ).2.IsAcyclicColoring C ∧ C v0 = 1 := by
    rcases fin2_eq_zero_or_one (c₀ v0) with h0 | h1
    · exact ⟨Equiv.swap 0 1 ∘ c₀, isAcyclicColoring_perm_comp hc₀ (Equiv.swap 0 1),
        by simp [h0]⟩
    · exact ⟨c₀, hc₀, h1⟩
  have hvar_ne : ∀ i : Fin Φ.numVars,
      C ⟨1 + 2 * i.1, by omega⟩ ≠ C ⟨1 + 2 * i.1 + 1, by omega⟩ := by
    intro i
    apply not_mono_digon hC
    · change twoDicolArc Φ (1 + 2 * i.1) (1 + 2 * i.1 + 1) = true
      simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; right
      refine ⟨⟨by omega, by omega⟩, .inr ?_⟩
      split_ifs with hm <;> omega
    · change twoDicolArc Φ (1 + 2 * i.1 + 1) (1 + 2 * i.1) = true
      simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; right
      refine ⟨⟨by omega, by omega⟩, .inr ?_⟩
      split_ifs with hm <;> omega
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (C ⟨1 + 2 * i.1, by omega⟩ = 0)
  have hlit_sat : ∀ (v : Fin Φ.numVars) (pol : Bool) (hv : 1 + 2 * v.1 + cond pol 0 1 < N),
      C ⟨1 + 2 * v.1 + cond pol 0 1, hv⟩ = 0 → τ v = pol := by
    intro v pol _ hcol0
    have hdiff := hvar_ne v
    cases pol
    · simp only [Bool.cond_false] at hcol0
      have hp0 : C ⟨1 + 2 * v.1, by omega⟩ ≠ 0 := fun h ↦ hdiff (h.trans hcol0.symm)
      simp [τ, hp0]
    · simp only [Bool.cond_true, add_zero] at hcol0
      simp [τ, hcol0]
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  let off := 1 + 2 * Φ.numVars
  have hlt := clauseLit_lt_two_off Φ hj
  let a0 : Fin N := ⟨off + 3 * j + 0, by omega⟩
  let a1 : Fin N := ⟨off + 3 * j + 1, by omega⟩
  let a2 : Fin N := ⟨off + 3 * j + 2, by omega⟩
  let u0 : Fin N := ⟨1 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1, by omega⟩
  let u1 : Fin N := ⟨1 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1, by omega⟩
  let u2 : Fin N := ⟨1 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1, by omega⟩
  have hd (r : ℕ) (hr : r < 3) :
      (off + 3 * j + r - off) / 3 = j ∧ (off + 3 * j + r - off) % 3 = r := by
    dsimp only [off]; omega
  have hadj_v0 (a : Fin N) (ha : off ≤ a.1) :
      (threeSATToTwoAcyclicColorable Φ).2.Adj v0 a := by
    change twoDicolArc Φ 0 a.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inl (.inl ⟨⟨trivial, ha⟩, a.2⟩)
  have hadj_lit_v0 (u : Fin N) (hu1 : 1 ≤ u.1) (hu2 : u.1 < off) :
      (threeSATToTwoAcyclicColorable Φ).2.Adj u v0 := by
    change twoDicolArc Φ u.1 0 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inl (.inr ⟨⟨hu1, hu2⟩, .inl trivial⟩)
  have hadj_a01 : (threeSATToTwoAcyclicColorable Φ).2.Adj a0 a1 := by
    change twoDicolArc Φ a0.1 a1.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2]
    exact ⟨⟨by dsimp [a0, off]; omega, a0.2⟩, .inl (by dsimp [a1, off])⟩
  have hadj_a12 : (threeSATToTwoAcyclicColorable Φ).2.Adj a1 a2 := by
    change twoDicolArc Φ a1.1 a2.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2]
    exact ⟨⟨by dsimp [a1, off]; omega, a1.2⟩, .inl (by dsimp [a2, off])⟩
  have hadj_a20 : (threeSATToTwoAcyclicColorable Φ).2.Adj a2 a0 := by
    change twoDicolArc Φ a2.1 a0.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 2 (by omega)).1, (hd 2 (by omega)).2]
    exact ⟨⟨by dsimp [a2, off]; omega, a2.2⟩, .inl (by dsimp [a0, off])⟩
  have hadj_au0 : (threeSATToTwoAcyclicColorable Φ).2.Adj a0 u0 := by
    change twoDicolArc Φ a0.1 u0.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2]
    exact ⟨⟨by dsimp [a0, off]; omega, a0.2⟩, .inr rfl⟩
  have hadj_au1 : (threeSATToTwoAcyclicColorable Φ).2.Adj a1 u1 := by
    change twoDicolArc Φ a1.1 u1.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2]
    exact ⟨⟨by dsimp [a1, off]; omega, a1.2⟩, .inr rfl⟩
  have hadj_au2 : (threeSATToTwoAcyclicColorable Φ).2.Adj a2 u2 := by
    change twoDicolArc Φ a2.1 u2.1 = true
    simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [(hd 2 (by omega)).1, (hd 2 (by omega)).2]
    exact ⟨⟨by dsimp [a2, off]; omega, a2.2⟩, .inr rfl⟩
  have hor0 : C u0 = 0 ∨ C u1 = 0 ∨ C u2 = 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hu0_ne, hu1_ne, hu2_ne⟩
    have hu0_1 : C u0 = 1 := (fin2_eq_zero_or_one (C u0)).resolve_left hu0_ne
    have hu1_1 : C u1 = 1 := (fin2_eq_zero_or_one (C u1)).resolve_left hu1_ne
    have hu2_1 : C u2 = 1 := (fin2_eq_zero_or_one (C u2)).resolve_left hu2_ne
    have ha0_0 : C a0 = 0 := (fin2_eq_zero_or_one (C a0)).resolve_right fun ha0_1 ↦
      not_mono_triangle hC (hadj_v0 a0 (by dsimp [a0, off]; omega)) hadj_au0
        (hadj_lit_v0 u0 (by dsimp [u0]; omega) hlt.1) (ha0_1.trans hC0.symm)
        (hu0_1.trans hC0.symm)
    have ha1_0 : C a1 = 0 := (fin2_eq_zero_or_one (C a1)).resolve_right fun ha1_1 ↦
      not_mono_triangle hC (hadj_v0 a1 (by dsimp [a1, off]; omega)) hadj_au1
        (hadj_lit_v0 u1 (by dsimp [u1]; omega) hlt.2.1) (ha1_1.trans hC0.symm)
        (hu1_1.trans hC0.symm)
    have ha2_0 : C a2 = 0 := (fin2_eq_zero_or_one (C a2)).resolve_right fun ha2_1 ↦
      not_mono_triangle hC (hadj_v0 a2 (by dsimp [a2, off]; omega)) hadj_au2
        (hadj_lit_v0 u2 (by dsimp [u2]; omega) hlt.2.2) (ha2_1.trans hC0.symm)
        (hu2_1.trans hC0.symm)
    exact not_mono_triangle hC hadj_a01 hadj_a12 hadj_a20
      (ha1_0.trans ha0_0.symm) (ha2_0.trans ha0_0.symm)
  rw [ThreeSATClause.satisfies_iff]
  have hu0_lt : 1 + 2 * (Φ.clauses[j]'hj).1.1.1 + cond (Φ.clauses[j]'hj).1.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).1.1.2
    cases (Φ.clauses[j]'hj).1.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN] <;> omega
  have hu1_lt : 1 + 2 * (Φ.clauses[j]'hj).2.1.1.1 + cond (Φ.clauses[j]'hj).2.1.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).2.1.1.2
    cases (Φ.clauses[j]'hj).2.1.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN] <;> omega
  have hu2_lt : 1 + 2 * (Φ.clauses[j]'hj).2.2.1.1 + cond (Φ.clauses[j]'hj).2.2.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).2.2.1.2
    cases (Φ.clauses[j]'hj).2.2.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN] <;> omega
  have hu0_eq : u0 = ⟨1 + 2 * (Φ.clauses[j]'hj).1.1.1 + cond (Φ.clauses[j]'hj).1.2 0 1,
      hu0_lt⟩ := Fin.ext (by simp [u0, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj])
  have hu1_eq : u1 = ⟨1 + 2 * (Φ.clauses[j]'hj).2.1.1.1 + cond (Φ.clauses[j]'hj).2.1.2 0 1,
      hu1_lt⟩ := Fin.ext (by simp [u1, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj])
  have hu2_eq : u2 = ⟨1 + 2 * (Φ.clauses[j]'hj).2.2.1.1 + cond (Φ.clauses[j]'hj).2.2.2 0 1,
      hu2_lt⟩ := Fin.ext (by simp [u2, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj])
  rcases hor0 with h0 | h1 | h2
  · exact .inl (hlit_sat _ _ hu0_lt (hu0_eq ▸ h0))
  · exact .inr (.inl (hlit_sat _ _ hu1_lt (hu1_eq ▸ h1)))
  · exact .inr (.inr (hlit_sat _ _ hu2_lt (hu2_eq ▸ h2)))

private def twoDicolChosenSlot (b1 b2 : Bool) : ℕ :=
  if b1 then 0 else if b2 then 1 else 2

private lemma twoDicolChosenSlot_zero {b1 b2 : Bool} (h : twoDicolChosenSlot b1 b2 = 0) :
    b1 = true := by
  cases b1 <;> cases b2 <;> simp [twoDicolChosenSlot] at h ⊢

private lemma twoDicolChosenSlot_one {b1 b2 : Bool} (h : twoDicolChosenSlot b1 b2 = 1) :
    b2 = true := by
  cases b1 <;> cases b2 <;> simp [twoDicolChosenSlot] at h ⊢

private lemma twoDicolChosenSlot_two {b1 b2 : Bool} (h : twoDicolChosenSlot b1 b2 = 2) :
    b1 = false ∧ b2 = false := by
  cases b1 <;> cases b2 <;> simp [twoDicolChosenSlot] at h ⊢

private lemma threeSATToTwoAcyclicColorable_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) :
    threeSATToTwoAcyclicColorable Φ ∈ kAcyclicColorableLanguage 2 := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨isLoopless_threeSATToTwoAcyclicColorable Φ, ?_⟩
  let n := Φ.numVars
  let m := Φ.clauses.length
  let off := 1 + 2 * n
  let N := (threeSATToTwoAcyclicColorable Φ).1
  have hN : N = off + 3 * m := rfl
  let col (u : Fin N) : Fin 2 :=
    if hu0 : u.1 = 0 then 1
    else if huoff : u.1 < off then
      let i : Fin n := ⟨(u.1 - 1) / 2, by dsimp only [off, n] at huoff ⊢; omega⟩
      let bit := if (u.1 - 1) % 2 = 0 then τ i else !τ i
      if bit then 0 else 1
    else
      let j := (u.1 - off) / 3
      let r := (u.1 - off) % 3
      have hj : j < m := by have hu2 := u.2; dsimp only [j, off, m] at huoff ⊢; omega
      let c := Φ.clauses[j]'hj
      if r = twoDicolChosenSlot (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2) then 1 else 0
  let rk (u : Fin N) : ℕ :=
    if u.1 = 0 then 1
    else if huoff : u.1 < off then
      if col u = 0 then 3 else 0
    else
      if col u = 1 then 2
      else
        let j := (u.1 - off) / 3
        let r := (u.1 - off) % 3
        have hj : j < m := by have hu2 := u.2; dsimp only [j, off, m] at huoff ⊢; omega
        let c := Φ.clauses[j]'hj
        let s := twoDicolChosenSlot (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2)
        if r = (s + 1) % 3 then 1 else 2
  have hcol_lit : ∀ (v : Fin n) (pol : Bool) (hv : 1 + 2 * v.1 + cond pol 0 1 < N),
      col ⟨1 + 2 * v.1 + cond pol 0 1, hv⟩ = if τ v == pol then 0 else 1 := by
    intro v pol hv
    have hne0 : 1 + 2 * v.1 + cond pol 0 1 ≠ 0 := by omega
    have hlt_off : 1 + 2 * v.1 + cond pol 0 1 < off := by
      have hv2 := v.2
      cases pol <;> simp only [Bool.cond_false, Bool.cond_true, off] <;> omega
    dsimp only [col]
    simp only [hne0, hlt_off, ↓reduceDIte]
    cases pol
    · have hdiv : (1 + 2 * v.1 + cond false 0 1 - 1) / 2 = v.1 := by
        change (1 + 2 * v.1 + 1 - 1) / 2 = v.1; omega
      have hmod : (1 + 2 * v.1 + cond false 0 1 - 1) % 2 = 1 := by
        change (1 + 2 * v.1 + 1 - 1) % 2 = 1; omega
      have hfin : (⟨(1 + 2 * v.1 + cond false 0 1 - 1) / 2, by omega⟩ : Fin n) = v :=
        Fin.ext hdiv
      simp only [hmod, one_ne_zero, ↓reduceIte, hfin]
      cases τ v <;> rfl
    · have hdiv : (1 + 2 * v.1 + cond true 0 1 - 1) / 2 = v.1 := by
        change (1 + 2 * v.1 + 0 - 1) / 2 = v.1; omega
      have hmod : (1 + 2 * v.1 + cond true 0 1 - 1) % 2 = 0 := by
        change (1 + 2 * v.1 + 0 - 1) % 2 = 0; omega
      have hfin : (⟨(1 + 2 * v.1 + cond true 0 1 - 1) / 2, by omega⟩ : Fin n) = v :=
        Fin.ext hdiv
      simp only [hmod, ↓reduceIte, hfin]
      cases τ v <;> rfl
  refine ⟨col, Digraph.isAcyclicColoring_of_rank col rk fun u v hadj hsame ↦ ?_⟩
  change twoDicolArc Φ u.1 v.1 = true at hadj
  simp only [twoDicolArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
  rcases hadj with (⟨⟨hu0, hvoff⟩, hvN⟩ | ⟨⟨hu1, huoff⟩, hv0 | hvpart⟩) |
    ⟨⟨huoff, huN⟩, hvcyc | hvtgt⟩
  · have hcu : col u = 1 := by dsimp [col]; simp [hu0]
    have hcv : col v = 1 := hsame.symm.trans hcu
    have hvne0 : v.1 ≠ 0 := by omega
    have hvnlt : ¬ v.1 < off := by dsimp only [off, n]; omega
    have hrku : rk u = 1 := by dsimp [rk]; simp [hu0]
    have hrkv : rk v = 2 := by dsimp [rk]; simp [hvne0, hvnlt, hcv]
    omega
  · have hcv : col v = 1 := by dsimp [col]; simp [hv0]
    have hcu : col u = 1 := hsame.trans hcv
    have hune0 : u.1 ≠ 0 := by omega
    have huoff' : u.1 < off := huoff
    have hrku : rk u = 0 := by dsimp [rk]; simp [hune0, huoff', hcu]
    have hrkv : rk v = 1 := by dsimp [rk]; simp [hv0]
    omega
  · exfalso
    have hune0 : u.1 ≠ 0 := by omega
    have huoff' : u.1 < off := huoff
    by_cases hmod : (u.1 - 1) % 2 = 0
    · simp only [hmod, ↓reduceIte] at hvpart
      have hvne0 : v.1 ≠ 0 := by omega
      have hvoff : v.1 < off := by dsimp only [off, n]; omega
      have hdiv : (v.1 - 1) / 2 = (u.1 - 1) / 2 := by omega
      have hmodv : (v.1 - 1) % 2 = 1 := by omega
      let idxU : Fin n := ⟨(u.1 - 1) / 2, by dsimp only [off, n] at huoff' ⊢; omega⟩
      have hfin : (⟨(v.1 - 1) / 2, by dsimp only [off, n] at hvoff ⊢; omega⟩ : Fin n) = idxU :=
        Fin.ext hdiv
      dsimp only [col] at hsame
      simp only [hune0, hvne0, huoff', hvoff, ↓reduceDIte, hmod, hmodv,
        one_ne_zero, ↓reduceIte, hfin] at hsame
      change (if τ idxU = true then (0 : Fin 2) else 1) =
        (if (!τ idxU) = true then 0 else 1) at hsame
      cases hval : τ idxU <;> simp [hval] at hsame
    · have hmodu : (u.1 - 1) % 2 = 1 := by omega
      simp only [hmodu, one_ne_zero, ↓reduceIte] at hvpart
      have hvne0 : v.1 ≠ 0 := by omega
      have hvoff : v.1 < off := by dsimp only [off, n]; omega
      have hdiv : (v.1 - 1) / 2 = (u.1 - 1) / 2 := by omega
      have hmodv : (v.1 - 1) % 2 = 0 := by omega
      let idxU : Fin n := ⟨(u.1 - 1) / 2, by dsimp only [off, n] at huoff' ⊢; omega⟩
      have hfin : (⟨(v.1 - 1) / 2, by dsimp only [off, n] at hvoff ⊢; omega⟩ : Fin n) = idxU :=
        Fin.ext hdiv
      dsimp only [col] at hsame
      simp only [hune0, hvne0, huoff', hvoff, ↓reduceDIte, hmodu, hmodv,
        one_ne_zero, ↓reduceIte, hfin] at hsame
      change (if (!τ idxU) = true then (0 : Fin 2) else 1) =
        (if τ idxU = true then 0 else 1) at hsame
      cases hval : τ idxU <;> simp [hval] at hsame
  · set j := (u.1 - off) / 3
    set r := (u.1 - off) % 3
    have hj : j < m := by dsimp only [j, off, m, n]; omega
    have hr : r < 3 := Nat.mod_lt _ (by omega)
    have hune0 : u.1 ≠ 0 := by omega
    have hunlt : ¬ u.1 < off := by dsimp only [off, n]; omega
    have hvne0 : v.1 ≠ 0 := by omega
    have hvnlt : ¬ v.1 < off := by dsimp only [off, n]; omega
    have hvj : (v.1 - off) / 3 = j := by
      have : v.1 - off = 3 * j + (r + 1) % 3 := by dsimp only [j, r, off, n]; omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
    have hvr : (v.1 - off) % 3 = (r + 1) % 3 := by
      have : v.1 - off = 3 * j + (r + 1) % 3 := by dsimp only [j, r, off, n]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    set c := Φ.clauses[j]'hj
    set s := twoDicolChosenSlot (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2)
    have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by
      dsimp [s, twoDicolChosenSlot]; split_ifs <;> simp
    have hcu : col u = (if r = s then 1 else 0) := by
      dsimp only [col, s, c]; simp only [hune0, hunlt, ↓reduceDIte]; rfl
    have hcv : col v = (if (r + 1) % 3 = s then 1 else 0) := by
      dsimp only [col]; simp only [hvne0, hvnlt, ↓reduceDIte, hvj, hvr]; rfl
    have hrs : r ≠ s := by
      intro heq_rs
      simp only [hcu, hcv, heq_rs, ↓reduceIte] at hsame
      rcases hs3 with hs | hs | hs <;> simp [hs] at hsame
    have hvr_s : (r + 1) % 3 ≠ s := by
      intro heq_vs
      simp only [hcu, hcv, hrs, heq_vs, ↓reduceIte] at hsame
      simp at hsame
    have hcu0 : col u = 0 := by simp [hcu, hrs]
    have hcv0 : col v = 0 := by simp [hcv, hvr_s]
    have hrku : rk u = (if r = (s + 1) % 3 then 1 else 2) := by
      dsimp only [rk, s, c]; simp only [hune0, ↓reduceIte, hunlt, ↓reduceDIte, hcu0]; rfl
    have hrkv : rk v = (if (r + 1) % 3 = (s + 1) % 3 then 1 else 2) := by
      dsimp only [rk]; simp only [hvne0, ↓reduceIte, hvnlt, ↓reduceDIte, hcv0, hvj, hvr]; rfl
    rw [hrku, hrkv]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
    · rcases hs3 with hs0 | hs1 | hs2
      · exact absurd (hr0.trans hs0.symm) hrs
      · exact absurd (by omega : (r + 1) % 3 = s) hvr_s
      · simp [hr0, hs2]
    · rcases hs3 with hs0 | hs1 | hs2
      · simp [hr1, hs0]
      · exact absurd (hr1.trans hs1.symm) hrs
      · exact absurd (by omega : (r + 1) % 3 = s) hvr_s
    · rcases hs3 with hs0 | hs1 | hs2
      · exact absurd (by omega : (r + 1) % 3 = s) hvr_s
      · simp [hr2, hs1]
      · exact absurd (hr2.trans hs2.symm) hrs
  · set j := (u.1 - off) / 3
    set r := (u.1 - off) % 3
    have hj : j < m := by dsimp only [j, off, m, n]; omega
    have hr : r < 3 := Nat.mod_lt _ (by omega)
    have hune0 : u.1 ≠ 0 := by omega
    have hunlt : ¬ u.1 < off := by dsimp only [off, n]; omega
    set c := Φ.clauses[j]'hj
    have hsat_c : τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 :=
      ThreeSATClause.satisfies_iff.mp (hτ c (List.getElem_mem hj))
    set b1 := (τ c.1.1 == c.1.2)
    set b2 := (τ c.2.1.1 == c.2.1.2)
    set s := twoDicolChosenSlot b1 b2
    have hcu : col u = (if r = s then 1 else 0) := by
      dsimp only [col, s, b1, b2, c]; simp only [hune0, hunlt, ↓reduceDIte]; rfl
    have hlt := clauseLit_lt_two_off Φ hj
    have hcv_if_chosen : r = s → col v = 0 := by
      intro hrs
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
      · simp only [hr0, ↓reduceIte] at hvtgt
        have hb1 : (τ c.1.1 == c.1.2) = true := twoDicolChosenSlot_zero (hr0 ▸ hrs.symm)
        have hv_eq : v = ⟨1 + 2 * c.1.1.1 + cond c.1.2 0 1, by
            have := c.1.1.2
            cases c.1.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN, off, n] <;> omega⟩ :=
          Fin.ext (by rw [hvtgt, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj])
        rw [hv_eq, hcol_lit, hb1]; rfl
      · simp only [hr1, one_ne_zero, ↓reduceIte] at hvtgt
        have hb2 : (τ c.2.1.1 == c.2.1.2) = true := twoDicolChosenSlot_one (hr1 ▸ hrs.symm)
        have hv_eq : v = ⟨1 + 2 * c.2.1.1.1 + cond c.2.1.2 0 1, by
            have := c.2.1.1.2
            cases c.2.1.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN, off, n] <;> omega⟩ :=
          Fin.ext (by rw [hvtgt, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj])
        rw [hv_eq, hcol_lit, hb2]; rfl
      · simp only [hr2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte] at hvtgt
        have hb12 := twoDicolChosenSlot_two (hr2 ▸ hrs.symm)
        have hb3 : (τ c.2.2.1 == c.2.2.2) = true := by
          have h1not : τ c.1.1 ≠ c.1.2 := beq_eq_false_iff_ne.mp hb12.1
          have h2not : τ c.2.1.1 ≠ c.2.1.2 := beq_eq_false_iff_ne.mp hb12.2
          exact beq_iff_eq.mpr ((hsat_c.resolve_left h1not).resolve_left h2not)
        have hv_eq : v = ⟨1 + 2 * c.2.2.1.1 + cond c.2.2.2 0 1, by
            have := c.2.2.1.2
            cases c.2.2.2 <;> simp only [Bool.cond_false, Bool.cond_true, hN, off, n] <;> omega⟩ :=
          Fin.ext (by rw [hvtgt, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj])
        rw [hv_eq, hcol_lit, hb3]; rfl
    have hrs : r ≠ s := by
      intro heq_rs
      have hcu1 : col u = 1 := by simp [hcu, heq_rs]
      have hcv0 : col v = 0 := hcv_if_chosen heq_rs
      have h10 : (1 : Fin 2) = 0 := hcu1.symm.trans (hsame.trans hcv0)
      simp at h10
    have hcu0 : col u = 0 := by simp [hcu, hrs]
    have hcv0 : col v = 0 := hsame.symm.trans hcu0
    have hvlt_off : v.1 < off := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
      · simp only [hr0, ↓reduceIte] at hvtgt; exact hvtgt ▸ hlt.1
      · simp only [hr1, one_ne_zero, ↓reduceIte] at hvtgt; exact hvtgt ▸ hlt.2.1
      · simp only [hr2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte] at hvtgt; exact hvtgt ▸ hlt.2.2
    have hvne0 : v.1 ≠ 0 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
      · simp only [hr0, ↓reduceIte] at hvtgt; omega
      · simp only [hr1, one_ne_zero, ↓reduceIte] at hvtgt; omega
      · simp only [hr2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte] at hvtgt; omega
    have hrkv : rk v = 3 := by dsimp [rk]; simp [hvne0, hvlt_off, hcv0]
    have hrku_le : rk u ≤ 2 := by
      dsimp [rk]; simp only [hune0, hunlt, hcu0, ↓reduceIte, ↓reduceDIte]; split_ifs <;> omega
    omega

/-- Exact equisatisfiability for `threeSATToTwoAcyclicColorable`. -/
theorem threeSATToTwoAcyclicColorable_mem_iff (Φ : ThreeSATInstance) :
    threeSATToTwoAcyclicColorable Φ ∈ kAcyclicColorableLanguage 2 ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToTwoAcyclicColorable_sound Φ, threeSATToTwoAcyclicColorable_complete Φ⟩

/-- Polynomial-time computability of `threeSATToTwoAcyclicColorable`. -/
theorem computableInPolyTime_threeSATToTwoAcyclicColorable :
    ComputableInPolyTime encodeThreeSAT Digraph.encodeFinDigraph
      threeSATToTwoAcyclicColorable := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hn0 := computableInPolyTime_numVars_threeSAT
  have hm0 := computableInPolyTime_numClauses_threeSAT
  have hoff0 := padd (pconst 1) (pmul (pconst 2) hn0)
  have hN0 := padd hoff0 (pmul (pconst 3) hm0)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hoff := hΦ.comp hoff0
  have hN := hΦ.comp hN0
  have hu := pdiv hk hN
  have hv := pmod hk hN
  have hfromFalse := ((peq hu (pconst 0)).and (ple hoff hv)).and (plt hv hN)
  have hpart := ComputableInPolyTime.ite (peq (pmod (psub hu (pconst 1)) (pconst 2)) (pconst 0))
    (padd hu (pconst 1)) (psub hu (pconst 1))
  have hfromLit := ((ple (pconst 1) hu).and (plt hu hoff)).and
    ((peq hv (pconst 0)).or (peq hv hpart))
  have hj := pdiv (psub hu hoff) (pconst 3)
  have hr := pmod (psub hu hoff) (pconst 3)
  have hnextCyc := padd (padd hoff (pmul (pconst 3) hj)) (pmod (padd hr (pconst 1)) (pconst 3))
  have hΦj := hΦ.prodMk hj
  have hl1 := padd (padd (pconst 1) (pmul (pconst 2) (hΦj.comp computableInPolyTime_clauseLit1Var)))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit1Pol) (pconst 0) (pconst 1))
  have hl2 := padd (padd (pconst 1) (pmul (pconst 2) (hΦj.comp computableInPolyTime_clauseLit2Var)))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit2Pol) (pconst 0) (pconst 1))
  have hl3 := padd (padd (pconst 1) (pmul (pconst 2) (hΦj.comp computableInPolyTime_clauseLit3Var)))
    (ComputableInPolyTime.ite (hΦj.comp computableInPolyTime_clauseLit3Pol) (pconst 0) (pconst 1))
  have htgt := ComputableInPolyTime.ite (peq hr (pconst 0)) hl1
    (ComputableInPolyTime.ite (peq hr (pconst 1)) hl2 hl3)
  have hfromCl := ((ple hoff hu).and (plt hu hN)).and
    ((peq hv hnextCyc).or (peq hv htgt))
  have hentry := (hfromFalse.or hfromLit).or hfromCl
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
  let J := threeSATToTwoAcyclicColorable Φ
  have hJ1 : J.1 = 1 + 2 * Φ.numVars + 3 * Φ.clauses.length := rfl
  have hpos : 0 < J.1 := by rw [hJ1]; omega
  refine List.ext_getElem
      (by simp only [Digraph.length_encodeFinDigraph, List.length_map, List.length_range]; rfl)
      fun idx hidx1 _ ↦ ?_
  rw [Digraph.length_encodeFinDigraph] at hidx1
  let u : Fin J.1 := ⟨idx / J.1, Nat.div_lt_of_lt_mul hidx1⟩
  let v : Fin J.1 := ⟨idx % J.1, Nat.mod_lt idx hpos⟩
  have hmul : u.1 * J.1 + v.1 = idx := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx J.1
  have hget := Digraph.encodeFinDigraph_getElem J u v
  simp only [hmul] at hget
  rw [hget, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  have hdec : (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) = true ↔ J.2.Adj u v := by
    simp
  rw [hdec, threeSATToTwoAcyclicColorable_adj Φ u v]
  simp only [twoDicolArc, Function.comp_apply, Bool.cond_eq_ite, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- Polynomial-time many-one reduction from canonical 3-SAT to Digraph $2$-Acyclic Colorability. -/
theorem polyTimeManyOneReducible_threeSAT_twoAcyclicColorable :
    PolyTimeManyOneReducible encodeThreeSAT Digraph.encodeFinDigraph
      threeSATLanguage (kAcyclicColorableLanguage 2) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToTwoAcyclicColorable, computableInPolyTime_threeSATToTwoAcyclicColorable,
      fun Φ ↦ (threeSATToTwoAcyclicColorable_mem_iff Φ).symm⟩

/-- Symmetric-clique join $D \bowtie \overleftrightarrow{K}_m$ of a finite digraph
$I = \langle n, D \rangle$ with $m$ fresh vertices forming a bidirected clique with digons to all
original vertices. -/
@[expose] def joinSymmetricCliqueFinDigraph (m : ℕ) (I : Digraph.FinDigraph) :
    Digraph.FinDigraph :=
  ⟨I.1 + m,
    { Adj := fun u v ↦
        if h : u.1 < I.1 ∧ v.1 < I.1 then I.2.Adj ⟨u.1, h.1⟩ ⟨v.1, h.2⟩ else u ≠ v }⟩

lemma joinSymmetricCliqueFinDigraph_def (m : ℕ) (I : Digraph.FinDigraph) :
    (joinSymmetricCliqueFinDigraph m I).1 = I.1 + m ∧
      ∀ u v : Fin (I.1 + m), (joinSymmetricCliqueFinDigraph m I).2.Adj u v ↔
        if h : u.1 < I.1 ∧ v.1 < I.1 then I.2.Adj ⟨u.1, h.1⟩ ⟨v.1, h.2⟩ else u ≠ v :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- `joinSymmetricCliqueFinDigraph m I` is loopless if and only if `I.2` is loopless. -/
theorem isLoopless_joinSymmetricCliqueFinDigraph_iff (m : ℕ) (I : Digraph.FinDigraph) :
    (joinSymmetricCliqueFinDigraph m I).2.IsLoopless ↔ I.2.IsLoopless := by
  constructor
  · intro hloop u hu
    refine hloop (Fin.castAdd m u) ?_
    dsimp [joinSymmetricCliqueFinDigraph]
    have hcond : (Fin.castAdd m u).1 < I.1 ∧ (Fin.castAdd m u).1 < I.1 := ⟨u.2, u.2⟩
    simpa [hcond] using hu
  · intro hloop u hu
    dsimp [joinSymmetricCliqueFinDigraph] at hu
    split_ifs at hu with h
    · exact hloop ⟨u.1, h.1⟩ hu
    · exact hu rfl

/-- Exact $(c + m)$-acyclic colorability preservation under `joinSymmetricCliqueFinDigraph m`. -/
theorem acyclicColorable_joinSymmetricCliqueFinDigraph_iff (c m : ℕ) (I : Digraph.FinDigraph) :
    (joinSymmetricCliqueFinDigraph m I).2.AcyclicColorable (c + m) ↔ I.2.AcyclicColorable c := by
  classical
  constructor
  · rintro ⟨col, hcol⟩
    let f : Fin m → Fin (c + m) := fun j ↦ col (Fin.natAdd I.1 j)
    have hf_inj : Injective f := by
      intro i j hij
      by_contra hne
      have h1 : (joinSymmetricCliqueFinDigraph m I).2.Adj
          (Fin.natAdd I.1 i) (Fin.natAdd I.1 j) := by
        rw [(joinSymmetricCliqueFinDigraph_def m I).2]
        have hnot : ¬ ((Fin.natAdd I.1 i).1 < I.1 ∧ (Fin.natAdd I.1 j).1 < I.1) := by
          simp only [Fin.val_natAdd]; omega
        simp only [hnot, ↓reduceDIte]
        exact fun heq ↦ hne (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val heq))
      have h2 : (joinSymmetricCliqueFinDigraph m I).2.Adj
          (Fin.natAdd I.1 j) (Fin.natAdd I.1 i) := by
        rw [(joinSymmetricCliqueFinDigraph_def m I).2]
        have hnot : ¬ ((Fin.natAdd I.1 j).1 < I.1 ∧ (Fin.natAdd I.1 i).1 < I.1) := by
          simp only [Fin.val_natAdd]; omega
        simp only [hnot, ↓reduceDIte]
        exact fun heq ↦ hne (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val heq.symm))
      exact not_mono_digon hcol h1 h2 hij
    let S : Finset (Fin (c + m)) := Finset.univ.image f
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let T : Finset (Fin (c + m)) := Finset.univ \ S
    have hTcard : Fintype.card T = c := by
      rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hScard]
      omega
    let e : T ≃ Fin c := Fintype.equivFinOfCardEq hTcard
    have hu_mem : ∀ u : Fin I.1, col (Fin.castAdd m u) ∈ T := by
      intro u
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      have h1 : (joinSymmetricCliqueFinDigraph m I).2.Adj
          (Fin.castAdd m u) (Fin.natAdd I.1 j) := by
        rw [(joinSymmetricCliqueFinDigraph_def m I).2]
        have hnot : ¬ ((Fin.castAdd m u).1 < I.1 ∧ (Fin.natAdd I.1 j).1 < I.1) := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        simp only [hnot, ↓reduceDIte]
        intro heq; have := congrArg Fin.val heq; simp at this; have := u.2; omega
      have h2 : (joinSymmetricCliqueFinDigraph m I).2.Adj
          (Fin.natAdd I.1 j) (Fin.castAdd m u) := by
        rw [(joinSymmetricCliqueFinDigraph_def m I).2]
        have hnot : ¬ ((Fin.natAdd I.1 j).1 < I.1 ∧ (Fin.castAdd m u).1 < I.1) := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        simp only [hnot, ↓reduceDIte]
        intro heq; have := congrArg Fin.val heq; simp at this; have := u.2; omega
      exact not_mono_digon hcol h1 h2 hj.symm
    obtain ⟨rk, _, hrk⟩ :=
      ((joinSymmetricCliqueFinDigraph m I).2.isAcyclicColoring_iff_exists_rank col).mp hcol
    let col₀ : Fin I.1 → Fin c := fun u ↦ e ⟨col (Fin.castAdd m u), hu_mem u⟩
    refine ⟨col₀, Digraph.isAcyclicColoring_of_rank col₀
      (fun u ↦ rk (Fin.castAdd m u)) fun u v huv heq ↦ ?_⟩
    have hcol_eq : col (Fin.castAdd m u) = col (Fin.castAdd m v) :=
      congrArg Subtype.val (e.injective heq)
    have hadj' : (joinSymmetricCliqueFinDigraph m I).2.Adj
        (Fin.castAdd m u) (Fin.castAdd m v) := by
      rw [(joinSymmetricCliqueFinDigraph_def m I).2]
      have hcond : (Fin.castAdd m u).1 < I.1 ∧ (Fin.castAdd m v).1 < I.1 := ⟨u.2, v.2⟩
      simpa [hcond] using huv
    exact hrk hadj' hcol_eq
  · rintro ⟨col₀, hcol₀⟩
    obtain ⟨rk₀, _, hrk₀⟩ := (I.2.isAcyclicColoring_iff_exists_rank col₀).mp hcol₀
    let col : Fin (I.1 + m) → Fin (c + m) := fun u ↦
      if hu : u.1 < I.1 then Fin.castAdd m (col₀ ⟨u.1, hu⟩)
      else Fin.natAdd c ⟨u.1 - I.1, by omega⟩
    let rk : Fin (I.1 + m) → ℕ := fun u ↦
      if hu : u.1 < I.1 then rk₀ ⟨u.1, hu⟩ else 0
    refine ⟨col, Digraph.isAcyclicColoring_of_rank col rk fun u v hadj heq ↦ ?_⟩
    rw [(joinSymmetricCliqueFinDigraph_def m I).2] at hadj
    by_cases hu : u.1 < I.1 <;> by_cases hv : v.1 < I.1
    · have hboth : u.1 < I.1 ∧ v.1 < I.1 := ⟨hu, hv⟩
      simp only [hboth] at hadj
      dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd] at heq
      dsimp only [rk]; simp only [hu, hv, ↓reduceDIte]
      exact hrk₀ hadj (Fin.ext heq)
    · exfalso
      dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := (col₀ ⟨u.1, hu⟩).2; omega
    · exfalso
      dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := (col₀ ⟨v.1, hv⟩).2; omega
    · have hnot : ¬ (u.1 < I.1 ∧ v.1 < I.1) := by omega
      simp only [hnot] at hadj
      exfalso
      dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_natAdd] at heq
      exact hadj (Fin.ext (by omega))

/-- Language membership equivalence for `joinSymmetricCliqueFinDigraph m`. -/
theorem joinSymmetricCliqueFinDigraph_mem_iff (c m : ℕ) (I : Digraph.FinDigraph) :
    joinSymmetricCliqueFinDigraph m I ∈ kAcyclicColorableLanguage (c + m) ↔
      I ∈ kAcyclicColorableLanguage c := by
  rw [mem_kAcyclicColorableLanguage_iff, mem_kAcyclicColorableLanguage_iff,
    isLoopless_joinSymmetricCliqueFinDigraph_iff,
    acyclicColorable_joinSymmetricCliqueFinDigraph_iff]

/-- Polynomial-time computability of `joinSymmetricCliqueFinDigraph m`. -/
theorem computableInPolyTime_joinSymmetricCliqueFinDigraph (m : ℕ) :
    ComputableInPolyTime Digraph.encodeFinDigraph Digraph.encodeFinDigraph
      (joinSymmetricCliqueFinDigraph m) := by
  let enc := encodeProdList Digraph.encodeFinDigraph unaryUnit
  have hD0 := computableInPolyTime_finDigraph_bits
  have hn0 := computableInPolyTime_numVertices_finDigraph
  have hM0 := padd hn0 (pconst m)
  have hD : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : Digraph.FinDigraph × ℕ ↦ Digraph.encodeFinDigraph q.1) := pfst.comp hD0
  have hn : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.1.1) :=
    pfst.comp hn0
  have hM : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.1.1 + m) :=
    pfst.comp hM0
  have hk : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.2) := psnd
  have hu := pdiv hk hM
  have hv := pmod hk hM
  have hentry := ComputableInPolyTime.ite ((plt hu hn).and (plt hv hn))
    (pgetD hD (padd (pmul hu hn) hv)) (peq hu hv).not
  refine ((pmul hM0 hM0).build_bool_list hentry).of_encode_eq fun I ↦ ?_
  let J := joinSymmetricCliqueFinDigraph m I
  have hJ1 : J.1 = I.1 + m := rfl
  refine List.ext_getElem
      (by simp only [Digraph.length_encodeFinDigraph, List.length_map, List.length_range]; rfl)
      fun idx hidx1 _ ↦ ?_
  rw [Digraph.length_encodeFinDigraph] at hidx1
  change idx < J.1 * J.1 at hidx1
  have hpos : 0 < J.1 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hidx1; exact Nat.not_lt_zero _ hidx1
  let u : Fin J.1 := ⟨idx / J.1, Nat.div_lt_of_lt_mul hidx1⟩
  let v : Fin J.1 := ⟨idx % J.1, Nat.mod_lt idx hpos⟩
  have hmul : u.1 * J.1 + v.1 = idx := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx J.1
  have hget := Digraph.encodeFinDigraph_getElem J u v
  simp only [hmul] at hget
  rw [hget, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  have hdec : (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) = true ↔ J.2.Adj u v := by
    simp
  rw [hdec, (joinSymmetricCliqueFinDigraph_def m I).2 u v]
  change (if h : u.1 < I.1 ∧ v.1 < I.1 then I.2.Adj ⟨u.1, h.1⟩ ⟨v.1, h.2⟩ else u ≠ v) ↔
    (if (decide (u.1 < I.1) && decide (v.1 < I.1)) = true then
      (Digraph.encodeFinDigraph I).getD (u.1 * I.1 + v.1) false
     else !decide (u.1 = v.1)) = true
  by_cases hboth : u.1 < I.1 ∧ v.1 < I.1
  · have htrue : I.2.Adj ⟨u.1, hboth.1⟩ ⟨v.1, hboth.2⟩ ↔
        (Digraph.encodeFinDigraph I).getD (u.1 * I.1 + v.1) false = true :=
      (Digraph.encodeFinDigraph_getD_eq_true_iff I ⟨u.1, hboth.1⟩ ⟨v.1, hboth.2⟩).symm
    simpa [hboth] using htrue
  · simp [hboth, Fin.ext_iff]

/-- Polynomial-time many-one reduction from `kAcyclicColorableLanguage c` to
`kAcyclicColorableLanguage k` whenever $c \le k$. -/
theorem polyTimeManyOneReducible_kAcyclicColorable_of_le {c k : ℕ} (hck : c ≤ k) :
    PolyTimeManyOneReducible Digraph.encodeFinDigraph Digraph.encodeFinDigraph
      (kAcyclicColorableLanguage c) (kAcyclicColorableLanguage k) := by
  rw [show k = c + (k - c) by omega]
  exact polyTimeManyOneReducible_iff.mpr
    ⟨joinSymmetricCliqueFinDigraph (k - c),
      computableInPolyTime_joinSymmetricCliqueFinDigraph (k - c),
      fun I ↦ (joinSymmetricCliqueFinDigraph_mem_iff c (k - c) I).symm⟩

/-- **Bokal–Fijavž–Juvan–Kayll–Mohar Theorem (2004)**: for every palette size $k \ge 2$, Digraph
$k$-Acyclic Colorability (`kAcyclicColorableLanguage k`) is unconditionally $\mathrm{NP}$-hard
under `Digraph.encodeFinDigraph`. -/
theorem kAcyclicColorableLanguage_isNPHard {k : ℕ} (hk : 2 ≤ k) :
    IsNPHard Digraph.encodeFinDigraph (kAcyclicColorableLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_twoAcyclicColorable.trans
      (polyTimeManyOneReducible_kAcyclicColorable_of_le hk))

/-- **Bokal–Fijavž–Juvan–Kayll–Mohar Theorem (2004)**: for every palette size $k \ge 2$, Digraph
$k$-Acyclic Colorability (`kAcyclicColorableLanguage k`) is unconditionally $\mathrm{NP}$-complete
under `Digraph.encodeFinDigraph`. -/
theorem kAcyclicColorableLanguage_isNPComplete {k : ℕ} (hk : 2 ≤ k) :
    IsNPComplete Digraph.encodeFinDigraph (kAcyclicColorableLanguage k) :=
  isNPComplete_iff.mpr ⟨kAcyclicColorableLanguage_inNP k, kAcyclicColorableLanguage_isNPHard hk⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Digraph $k$-Acyclic Colorability ($k \ge 2$).
-/
theorem inP_kAcyclicColorableLanguage_iff_eq {k : ℕ} (hk : 2 ≤ k) :
    InP Digraph.encodeFinDigraph (kAcyclicColorableLanguage k) ↔
      {S : Set Digraph.FinDigraph | InP Digraph.encodeFinDigraph S} =
        {S : Set Digraph.FinDigraph | InNP Digraph.encodeFinDigraph S} :=
  (kAcyclicColorableLanguage_isNPComplete hk).inP_iff_eq

end Computability
