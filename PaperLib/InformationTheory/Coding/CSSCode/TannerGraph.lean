module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Hamming

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Parity-Check Tanner Graphs, Regularity, and Short-Cycle Girth Bounds

This module extends the canonical bipartite **Tanner graph** `Matrix.tannerGraph H` (on vertex set
`κ ⊕ ρ`, with variable vertices `Sum.inl c` and check vertices `Sum.inr r`, defined in
`PaperLib.InformationTheory.Coding.CSSCode.Basic`) with its transpose isomorphism, canonical
`2`-coloring, `(J, L)`-regularity API (`Matrix.IsRegularParityCheck`), characterizations of
`4`-cycles and `6`-cycles via nonzero matrix subconfigurations (`Matrix.HasFourCycle` and
`Matrix.IsSixCycleTuple`), short-cycle girth bounds `6 ≤ H.tannerGraph.egirth` and
`8 ≤ H.tannerGraph.egirth` (along with their finite `SimpleGraph.girth` counterparts and
Moore-type column-count bound), and concrete binary witnesses (`K_{2, 2}` and `C_6`) over
`ZMod 2`.

## Main declarations

- `Matrix.tannerGraph_adj`, `Matrix.tannerGraphTransposeIso`,
  `Matrix.tannerGraphTransposeIso_toEquiv`, `Matrix.tannerGraphTransposeIso_inl`,
  `Matrix.tannerGraphTransposeIso_inr`, `Matrix.tannerGraph_le_completeBipartiteGraph`,
  `Matrix.tannerGraphColoring`, `Matrix.tannerGraphColoring_def`,
  `Matrix.tannerGraphColoring_inl`, `Matrix.tannerGraphColoring_inr`,
  `Matrix.even_length_tannerGraph_walk`, `Matrix.even_length_tannerGraph_walk_iff`,
  `Matrix.four_le_length_of_isCycle_tannerGraph`, `Matrix.four_le_egirth_tannerGraph`:
  general adjacency characterization, transpose isomorphism, canonical `2`-coloring, even
  closed-walk parity, and lower bound `4 ≤ egirth`.
- `Matrix.IsRegularParityCheck`, `Matrix.isRegularParityCheck_def`,
  `Matrix.isRegularParityCheck_iff`, `Matrix.IsRegularParityCheck.hammingNorm_col`,
  `Matrix.IsRegularParityCheck.hammingNorm_row`, `Matrix.IsRegularParityCheck.degree_inl`,
  `Matrix.IsRegularParityCheck.degree_inr`, `Matrix.isRegularParityCheck_iff_degree`,
  `Matrix.IsRegularParityCheck.transpose`, `Matrix.IsRegularParityCheck.card_mul_eq`,
  `Matrix.IsRegularParityCheck.isRegularOfDegree`: `(J, L)`-regular parity-check matrices and
  double-counting edge identity.
- `Matrix.HasFourCycle`, `Matrix.hasFourCycle_def`, `Matrix.hasFourCycle_iff`,
  `Matrix.hasFourCycle_transpose_iff`, `Matrix.not_hasFourCycle_iff_col_overlap_le_one`,
  `Matrix.not_hasFourCycle_iff_row_overlap_le_one`, `Matrix.tannerGraph_four_cycle_iff`,
  `Matrix.six_le_egirth_tannerGraph_iff`,
  `Matrix.six_le_girth_tannerGraph_of_not_hasFourCycle`,
  `Matrix.egirth_tannerGraph_eq_four_of_hasFourCycle`,
  `Matrix.IsRegularParityCheck.one_add_mul_sub_one_le_card`: characterization of `4`-cycles,
  equivalence with `6 ≤ egirth`, and Moore-type column bound.
- `Matrix.IsSixCycleTuple`, `Matrix.isSixCycleTuple_def`, `Matrix.isSixCycleTuple_iff`,
  `Matrix.tannerGraph_six_cycle_iff`, `Matrix.eight_le_egirth_tannerGraph_iff`,
  `Matrix.eight_le_girth_tannerGraph`,
  `Matrix.egirth_tannerGraph_eq_six_of_not_hasFourCycle_of_isSixCycleTuple`:
  characterization of `6`-cycles and equivalence with `8 ≤ egirth`.
- `Matrix.k22ParityCheck`, `Matrix.k22ParityCheck_def`, `Matrix.k22ParityCheck_isRegular`,
  `Matrix.k22ParityCheck_hasFourCycle`, `Matrix.egirth_tannerGraph_k22ParityCheck`,
  `Matrix.girth_tannerGraph_k22ParityCheck`, `Matrix.c6ParityCheck`, `Matrix.c6ParityCheck_def`,
  `Matrix.c6ParityCheck_isRegular`, `Matrix.c6ParityCheck_not_hasFourCycle`,
  `Matrix.c6ParityCheck_isSixCycleTuple`, `Matrix.egirth_tannerGraph_c6ParityCheck`,
  `Matrix.girth_tannerGraph_c6ParityCheck`: concrete binary witnesses over `ZMod 2`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Matrix

/-! ### Tanner graph adjacency, transpose isomorphism, and coloring -/

section TannerGraph

variable {ρ κ R : Type*} [Zero R]

/-- General adjacency characterization for `H.tannerGraph`. -/
theorem tannerGraph_adj (H : Matrix ρ κ R) (u v : κ ⊕ ρ) :
    H.tannerGraph.Adj u v ↔
      match u, v with
      | .inl c, .inr r => H r c ≠ 0
      | .inr r, .inl c => H r c ≠ 0
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by
  rcases u with c | r <;> rcases v with c' | r' <;> simp

/-- Transposing `H` swaps variable and check vertices via `Equiv.sumComm`, inducing a graph
isomorphism `Hᵀ.tannerGraph ≃g H.tannerGraph`. -/
def tannerGraphTransposeIso (H : Matrix ρ κ R) :
    Hᵀ.tannerGraph ≃g H.tannerGraph where
  toEquiv := Equiv.sumComm ρ κ
  map_rel_iff' := by
    rintro (r₀ | c₀) (r₁ | c₁) <;> simp

/-- The underlying equivalence of `tannerGraphTransposeIso H` is `Equiv.sumComm ρ κ`. -/
theorem tannerGraphTransposeIso_toEquiv (H : Matrix ρ κ R) :
    (tannerGraphTransposeIso H).toEquiv = Equiv.sumComm ρ κ := rfl

/-- `tannerGraphTransposeIso H` sends a left vertex `Sum.inl r` of `Hᵀ.tannerGraph` to
`Sum.inr r`. -/
@[simp, grind =]
theorem tannerGraphTransposeIso_inl (H : Matrix ρ κ R) (r : ρ) :
    tannerGraphTransposeIso H (Sum.inl r) = Sum.inr r := rfl

/-- `tannerGraphTransposeIso H` sends a right vertex `Sum.inr c` of `Hᵀ.tannerGraph` to
`Sum.inl c`. -/
@[simp, grind =]
theorem tannerGraphTransposeIso_inr (H : Matrix ρ κ R) (c : κ) :
    tannerGraphTransposeIso H (Sum.inr c) = Sum.inl c := rfl

/-- Every Tanner graph is a spanning subgraph of `completeBipartiteGraph κ ρ`. -/
theorem tannerGraph_le_completeBipartiteGraph (H : Matrix ρ κ R) :
    H.tannerGraph ≤ completeBipartiteGraph κ ρ := by
  rintro (c | r) (c' | r') h <;> simp at h ⊢

/-- Canonical `2`-coloring of `H.tannerGraph` assigning `false` to variable vertices `Sum.inl c`
and `true` to check vertices `Sum.inr r`. -/
def tannerGraphColoring (H : Matrix ρ κ R) : H.tannerGraph.Coloring Bool :=
  SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) <| by
    rintro (c | r) (c' | r') h <;> simp at h ⊢

/-- Definitional unfolding of `Matrix.tannerGraphColoring`. -/
theorem tannerGraphColoring_def (H : Matrix ρ κ R) :
    tannerGraphColoring H =
      SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (by
        rintro (c | r) (c' | r') h <;> simp at h ⊢) := rfl

/-- Variable vertices receive color `false` under `tannerGraphColoring`. -/
@[simp, grind =]
theorem tannerGraphColoring_inl (H : Matrix ρ κ R) (c : κ) :
    tannerGraphColoring H (Sum.inl c) = false := rfl

/-- Check vertices receive color `true` under `tannerGraphColoring`. -/
@[simp, grind =]
theorem tannerGraphColoring_inr (H : Matrix ρ κ R) (r : ρ) :
    tannerGraphColoring H (Sum.inr r) = true := rfl

/-- Every closed walk in `H.tannerGraph` has even length. -/
theorem even_length_tannerGraph_walk {H : Matrix ρ κ R} {v : κ ⊕ ρ}
    (w : H.tannerGraph.Walk v v) :
    Even w.length :=
  ((tannerGraphColoring H).even_length_iff_congr w).mpr Iff.rfl

/-- A walk in `H.tannerGraph` has even length if and only if its endpoints lie in the same
bipartition class. -/
theorem even_length_tannerGraph_walk_iff {H : Matrix ρ κ R} {u v : κ ⊕ ρ}
    (w : H.tannerGraph.Walk u v) :
    Even w.length ↔ (u.isLeft ↔ v.isLeft) := by
  rw [(tannerGraphColoring H).even_length_iff_congr w]
  rcases u with c | r <;> rcases v with c' | r' <;> simp

/-- Every cycle in `H.tannerGraph` has length at least `4`. -/
theorem four_le_length_of_isCycle_tannerGraph {H : Matrix ρ κ R} {v : κ ⊕ ρ}
    {w : H.tannerGraph.Walk v v} (hw : w.IsCycle) :
    4 ≤ w.length := by
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hmod : w.length % 2 = 0 := Nat.even_iff.mp (even_length_tannerGraph_walk w)
  omega

/-- The extended girth of `H.tannerGraph` is always at least `4`. -/
theorem four_le_egirth_tannerGraph (H : Matrix ρ κ R) :
    4 ≤ H.tannerGraph.egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hw ↦
    Nat.cast_le.mpr (four_le_length_of_isCycle_tannerGraph hw)

end TannerGraph

/-! ### Regular parity-check matrices -/

section Regularity

variable {ρ κ R : Type*} [Fintype ρ] [Fintype κ] [Zero R] [DecidableEq R]

/-- A matrix `H : Matrix ρ κ R` is a *(J, L)-regular parity-check matrix* when every column of `H`
has Hamming weight `J` and every row of `H` has Hamming weight `L`. -/
def IsRegularParityCheck (H : Matrix ρ κ R) (J L : ℕ) : Prop :=
  (∀ c, hammingNorm (H.col c) = J) ∧ (∀ r, hammingNorm (H.row r) = L)

/-- Definitional unfolding of `Matrix.IsRegularParityCheck`. -/
theorem isRegularParityCheck_def (H : Matrix ρ κ R) (J L : ℕ) :
    H.IsRegularParityCheck J L =
      ((∀ c, hammingNorm (H.col c) = J) ∧ (∀ r, hammingNorm (H.row r) = L)) := rfl

/-- Characterization of `Matrix.IsRegularParityCheck`. -/
@[simp, grind =]
theorem isRegularParityCheck_iff {H : Matrix ρ κ R} {J L : ℕ} :
    H.IsRegularParityCheck J L ↔
      (∀ c, hammingNorm (H.col c) = J) ∧ (∀ r, hammingNorm (H.row r) = L) := Iff.rfl

/-- Every column of a `(J, L)`-regular parity-check matrix has Hamming weight `J`. -/
theorem IsRegularParityCheck.hammingNorm_col {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) (c : κ) :
    hammingNorm (H.col c) = J := h.1 c

/-- Every row of a `(J, L)`-regular parity-check matrix has Hamming weight `L`. -/
theorem IsRegularParityCheck.hammingNorm_row {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) (r : ρ) :
    hammingNorm (H.row r) = L := h.2 r

/-- Every variable vertex of a `(J, L)`-regular parity-check matrix has degree `J`. -/
theorem IsRegularParityCheck.degree_inl {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) (c : κ) :
    H.tannerGraph.degree (Sum.inl c) = J := by
  rw [tannerGraph_degree_inl, h.1 c]

/-- Every check vertex of a `(J, L)`-regular parity-check matrix has degree `L`. -/
theorem IsRegularParityCheck.degree_inr {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) (r : ρ) :
    H.tannerGraph.degree (Sum.inr r) = L := by
  rw [tannerGraph_degree_inr, h.2 r]

/-- `(J, L)`-regularity of `H` expressed in terms of Tanner graph vertex degrees. -/
theorem isRegularParityCheck_iff_degree {H : Matrix ρ κ R} {J L : ℕ} :
    H.IsRegularParityCheck J L ↔
      (∀ c, H.tannerGraph.degree (Sum.inl c) = J) ∧
        (∀ r, H.tannerGraph.degree (Sum.inr r) = L) := by
  simp only [isRegularParityCheck_iff, tannerGraph_degree_inl, tannerGraph_degree_inr]

/-- Transposing a `(J, L)`-regular parity-check matrix yields an `(L, J)`-regular matrix. -/
theorem IsRegularParityCheck.transpose {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) :
    Hᵀ.IsRegularParityCheck L J :=
  ⟨fun r ↦ by simpa using h.2 r, fun c ↦ by simpa using h.1 c⟩

/-- Double-counting edges in the Tanner graph of a `(J, L)`-regular parity-check matrix yields
`Fintype.card ρ * L = Fintype.card κ * J`. -/
theorem IsRegularParityCheck.card_mul_eq {H : Matrix ρ κ R} {J L : ℕ}
    (h : H.IsRegularParityCheck J L) :
    Fintype.card ρ * L = Fintype.card κ * J := by
  let s : Finset (κ ⊕ ρ) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (κ ⊕ ρ) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hs : (s : Set (κ ⊕ ρ)) = Set.range Sum.inl := by
    ext x; simp [s]
  have ht : (t : Set (κ ⊕ ρ)) = Set.range Sum.inr := by
    ext x; simp [t]
  have hbip : H.tannerGraph.IsBipartiteWith (s : Set (κ ⊕ ρ)) (t : Set (κ ⊕ ρ)) := by
    rw [hs, ht]
    exact tannerGraph_isBipartiteWith H
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
  simp only [s, t, Finset.sum_map, Function.Embedding.coeFn_mk, h.degree_inl, h.degree_inr,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum.symm

/-- When `J = L`, the Tanner graph of a `(J, J)`-regular parity-check matrix is `J`-regular. -/
theorem IsRegularParityCheck.isRegularOfDegree {H : Matrix ρ κ R} {J : ℕ}
    (h : H.IsRegularParityCheck J J) :
    H.tannerGraph.IsRegularOfDegree J := by
  rintro (c | r)
  · exact h.degree_inl c
  · exact h.degree_inr r

end Regularity

/-! ### Four-cycles and girth at least 6 -/

section FourCycles

/-- A matrix `H : Matrix ρ κ R` has a **`4`-cycle** (`HasFourCycle`) when there exist two
distinct rows `r₀ ≠ r₁` and two distinct columns `c₀ ≠ c₁` whose `2 × 2` submatrix has all four
entries nonzero. -/
def HasFourCycle {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) : Prop :=
  ∃ (r₀ r₁ : ρ) (c₀ c₁ : κ),
    r₀ ≠ r₁ ∧ c₀ ≠ c₁ ∧ H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₀ c₁ ≠ 0

/-- Definitional unfolding of `Matrix.HasFourCycle`. -/
theorem hasFourCycle_def {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) :
    H.HasFourCycle =
      (∃ (r₀ r₁ : ρ) (c₀ c₁ : κ),
        r₀ ≠ r₁ ∧ c₀ ≠ c₁ ∧ H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₀ c₁ ≠ 0) := rfl

/-- Characterization of `Matrix.HasFourCycle`. -/
@[simp, grind =]
theorem hasFourCycle_iff {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R} :
    H.HasFourCycle ↔
      ∃ (r₀ r₁ : ρ) (c₀ c₁ : κ),
        r₀ ≠ r₁ ∧ c₀ ≠ c₁ ∧ H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₀ c₁ ≠ 0 := Iff.rfl

/-- Transposing `H` preserves `HasFourCycle`. -/
theorem hasFourCycle_transpose_iff {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R) :
    Hᵀ.HasFourCycle ↔ H.HasFourCycle := by
  constructor
  · rintro ⟨c₀, c₁, r₀, r₁, hc, hr, h00, h10, h11, h01⟩
    exact ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h01, h11, h10⟩
  · rintro ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h10, h11, h01⟩
    exact ⟨c₀, c₁, r₀, r₁, hc, hr, h00, h01, h11, h10⟩

/-- `H` has no `4`-cycle if and only if every pair of distinct columns shares at most one common
nonzero row index. -/
theorem not_hasFourCycle_iff_col_overlap_le_one {ρ κ R : Type*} [Fintype ρ] [Zero R]
    [DecidableEq R] (H : Matrix ρ κ R) :
    ¬ H.HasFourCycle ↔
      ∀ c₀ c₁ : κ, c₀ ≠ c₁ → #(Finset.univ.filter fun r ↦ H r c₀ ≠ 0 ∧ H r c₁ ≠ 0) ≤ 1 := by
  simp_rw [Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h4 c₀ c₁ hc r₀ hr₀ r₁ hr₁
    by_contra hne
    exact h4 ⟨r₀, r₁, c₀, c₁, hne, hc, hr₀.1, hr₁.1, hr₁.2, hr₀.2⟩
  · rintro h ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h10, h11, h01⟩
    exact hr (h c₀ c₁ hc r₀ ⟨h00, h01⟩ r₁ ⟨h10, h11⟩)

/-- `H` has no `4`-cycle if and only if every pair of distinct rows shares at most one common
nonzero column index. -/
theorem not_hasFourCycle_iff_row_overlap_le_one {ρ κ R : Type*} [Fintype κ] [Zero R]
    [DecidableEq R] (H : Matrix ρ κ R) :
    ¬ H.HasFourCycle ↔
      ∀ r₀ r₁ : ρ, r₀ ≠ r₁ → #(Finset.univ.filter fun c ↦ H r₀ c ≠ 0 ∧ H r₁ c ≠ 0) ≤ 1 := by
  rw [← hasFourCycle_transpose_iff, not_hasFourCycle_iff_col_overlap_le_one]
  rfl

private lemma exists_cycle_inr_of_cycle {ρ κ R : Type*} [Zero R]
    {H : Matrix ρ κ R} {v : κ ⊕ ρ} (w : H.tannerGraph.Walk v v) (hw : w.IsCycle) :
    ∃ (r : ρ) (w' : H.tannerGraph.Walk (Sum.inr r) (Sum.inr r)),
      w'.IsCycle ∧ w'.length = w.length := by
  classical
  rcases v with c | r
  · cases w with
    | nil => exact (hw.ne_nil rfl).elim
    | @cons _ v₂ _ hadj p =>
      rcases v₂ with c₂ | r₀
      · simp at hadj
      · have hmem : Sum.inr r₀ ∈ (SimpleGraph.Walk.cons hadj p).support :=
          List.mem_cons_of_mem _ p.start_mem_support
        exact ⟨r₀, (SimpleGraph.Walk.cons hadj p).rotate (.inr r₀) hmem,
          hw.rotate hmem, SimpleGraph.Walk.length_rotate _ _ _⟩
  · exact ⟨r, w, hw, rfl⟩

private lemma decompose_walk_inr_two {ρ κ R : Type*} [Zero R]
    {H : Matrix ρ κ R} {r₀ : ρ} {v : κ ⊕ ρ} (p : H.tannerGraph.Walk (Sum.inr r₀) v)
    (hp : 2 ≤ p.length) :
    ∃ (c₀ : κ) (r₁ : ρ) (q : H.tannerGraph.Walk (Sum.inr r₁) v),
      H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧
      p.support = Sum.inr r₀ :: Sum.inl c₀ :: q.support ∧
      q.length + 2 = p.length := by
  cases p with
  | nil => simp at hp
  | @cons _ v₁ _ h0 p₁ =>
    rcases v₁ with c₀ | r₁'
    · cases p₁ with
      | nil => simp at hp
      | @cons _ v₂ _ h1 q =>
        rcases v₂ with c₁' | r₁
        · simp at h1
        · exact ⟨c₀, r₁, q, (tannerGraph_adj_inr_inl H r₀ c₀).mp h0,
            (tannerGraph_adj_inl_inr H c₀ r₁).mp h1, rfl, by simp⟩
    · simp at h0

private lemma walk_eq_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.length = 0) :
    u = v ∧ q.support = [v] := by
  cases q with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => simp at hq

/-- `H.tannerGraph` contains a cycle of length `4` if and only if `H.HasFourCycle`. -/
theorem tannerGraph_four_cycle_iff {ρ κ R : Type*} [Zero R]
    (H : Matrix ρ κ R) :
    (∃ v, ∃ w : H.tannerGraph.Walk v v, w.IsCycle ∧ w.length = 4) ↔ H.HasFourCycle := by
  constructor
  · rintro ⟨v, w, hw, hlen⟩
    obtain ⟨r₀, w', hw', hlen'⟩ := exists_cycle_inr_of_cycle w hw
    have h4 : w'.length = 4 := hlen'.trans hlen
    obtain ⟨c₀, r₁, q₁, h00, h10, hsupp₁, hlen₁⟩ :=
      decompose_walk_inr_two w' (by omega)
    obtain ⟨c₁, r₂, q₂, h11, h21, hsupp₂, hlen₂⟩ :=
      decompose_walk_inr_two q₁ (by omega)
    obtain ⟨hr2, hsupp₃⟩ := walk_eq_of_length_zero q₂ (by omega)
    have hr2_eq : r₂ = r₀ := Sum.inr.inj hr2
    subst r₂
    have hnodup :
        ([Sum.inl c₀, Sum.inr r₁, Sum.inl c₁, Sum.inr r₀] : List (κ ⊕ ρ)).Nodup := by
      simpa [hsupp₁, hsupp₂, hsupp₃] using hw'.support_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, List.nodup_nil,
      and_true] at hnodup
    exact ⟨r₀, r₁, c₀, c₁, Ne.symm hnodup.2, hnodup.1, h00, h10, h11, h21⟩
  · rintro ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h10, h11, h01⟩
    let p : H.tannerGraph.Walk (Sum.inl c₀) (Sum.inr r₀) :=
      .cons ((tannerGraph_adj_inl_inr H c₀ r₁).mpr h10)
        (.cons ((tannerGraph_adj_inr_inl H r₁ c₁).mpr h11)
          (.cons ((tannerGraph_adj_inl_inr H c₁ r₀).mpr h01) .nil))
    let w : H.tannerGraph.Walk (Sum.inr r₀) (Sum.inr r₀) :=
      .cons ((tannerGraph_adj_inr_inl H r₀ c₀).mpr h00) p
    refine ⟨Sum.inr r₀, w, ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [w, p]⟩
    have hsupp : w.tail.support = [Sum.inl c₀, Sum.inr r₁, Sum.inl c₁, Sum.inr r₀] := rfl
    rw [hsupp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, List.nodup_nil,
      and_true]
    exact ⟨hc, hr.symm⟩

/-- The extended girth of `H.tannerGraph` is at least `6` iff `H` has no `4`-cycle. -/
theorem six_le_egirth_tannerGraph_iff {ρ κ R : Type*} [Zero R]
    (H : Matrix ρ κ R) :
    6 ≤ H.tannerGraph.egirth ↔ ¬ H.HasFourCycle := by
  rw [← tannerGraph_four_cycle_iff, SimpleGraph.le_egirth]
  constructor
  · intro h h4
    obtain ⟨v, w, hw, hlen⟩ := h4
    have h6 : (6 : ℕ∞) ≤ w.length := h v w hw
    norm_cast at h6
    omega
  · intro h v w hw
    have h4 : 4 ≤ w.length := four_le_length_of_isCycle_tannerGraph hw
    have hmod : w.length % 2 = 0 := Nat.even_iff.mp (even_length_tannerGraph_walk w)
    have hne4 : w.length ≠ 4 := fun hlen ↦ h ⟨v, w, hw, hlen⟩
    have h6 : 6 ≤ w.length := by omega
    exact Nat.cast_le.mpr h6

/-- If `H` has no `4`-cycle and `H.tannerGraph` is not acyclic, then its finite girth is at
least `6`. -/
theorem six_le_girth_tannerGraph_of_not_hasFourCycle {ρ κ R : Type*} [Zero R]
    {H : Matrix ρ κ R} (h4 : ¬ H.HasFourCycle) (hcyc : ¬ H.tannerGraph.IsAcyclic) :
    6 ≤ H.tannerGraph.girth :=
  ENat.toNat_le_toNat ((six_le_egirth_tannerGraph_iff H).mpr h4)
    (SimpleGraph.egirth_eq_top.not.mpr hcyc)

/-- Whenever `H` has a `4`-cycle, the extended girth of `H.tannerGraph` equals `4`. -/
theorem egirth_tannerGraph_eq_four_of_hasFourCycle {ρ κ R : Type*} [Zero R]
    {H : Matrix ρ κ R} (h4 : H.HasFourCycle) :
    H.tannerGraph.egirth = 4 := by
  refine le_antisymm ?_ (four_le_egirth_tannerGraph H)
  obtain ⟨v, w, hw, hlen⟩ := (tannerGraph_four_cycle_iff H).mpr h4
  exact hw.egirth_le_length.trans (by simp [hlen])

/-- **Moore-type column lower bound for girth `≥ 6`**: if `H : Matrix ρ κ R` is a
`(J, L)`-regular parity-check matrix on a nonempty variable set `κ` with no `4`-cycles, then
`1 + J * (L - 1) ≤ Fintype.card κ`. -/
theorem IsRegularParityCheck.one_add_mul_sub_one_le_card {ρ κ R : Type*}
    [Fintype ρ] [Fintype κ] [Zero R] [DecidableEq R]
    {H : Matrix ρ κ R} {J L : ℕ} (hreg : H.IsRegularParityCheck J L)
    (h4 : ¬ H.HasFourCycle) (c₀ : κ) :
    1 + J * (L - 1) ≤ Fintype.card κ := by
  classical
  let rows : Finset ρ := Finset.univ.filter fun r ↦ H r c₀ ≠ 0
  let cols : ρ → Finset κ := fun r ↦ (Finset.univ.filter fun c ↦ H r c ≠ 0).erase c₀
  have hrows_card : #rows = J := by
    have h1 := hreg.1 c₀
    rw [hammingNorm] at h1
    exact h1
  have hcols_card : ∀ r ∈ rows, #(cols r) = L - 1 := by
    intro r hr
    have hmem : c₀ ∈ Finset.univ.filter fun c ↦ H r c ≠ 0 := by
      simpa [rows] using hr
    rw [Finset.card_erase_of_mem hmem]
    have hrow : #(Finset.univ.filter fun c ↦ H r c ≠ 0) = L := by
      have h2 := hreg.2 r
      rw [hammingNorm] at h2
      exact h2
    omega
  have hdisj : Set.PairwiseDisjoint (rows : Set ρ) cols := by
    intro r₀ hr₀ r₁ hr₁ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc₀ hc₁
    simp only [cols, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hc₁
    simp only [Finset.mem_coe, rows, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ hr₁
    exact h4 ⟨r₀, r₁, c₀, c, hne, hc₀.1.symm, hr₀, hr₁, hc₁.2, hc₀.2⟩
  have hsub : rows.biUnion cols ⊆ Finset.univ.erase c₀ := by
    intro c hc
    obtain ⟨r, _, hcr⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcr).1, Finset.mem_univ c⟩
  have hcard_le : #(rows.biUnion cols) ≤ Fintype.card κ - 1 := by
    calc #(rows.biUnion cols) ≤ #(Finset.univ.erase c₀) := Finset.card_le_card hsub
      _ = Fintype.card κ - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c₀),
          Finset.card_univ]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcols_card, Finset.sum_const,
    hrows_card, smul_eq_mul] at hcard_le
  have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c₀⟩
  omega

end FourCycles

/-! ### Six-cycles and girth at least 8 -/

section SixCycles

/-- Six-tuple `(r₀, r₁, r₂, c₀, c₁, c₂)` of three pairwise distinct rows and three pairwise
distinct columns witnessing a `6`-cycle `r₀ — c₀ — r₁ — c₁ — r₂ — c₂ — r₀` in `H`. -/
def IsSixCycleTuple {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R)
    (r₀ r₁ r₂ : ρ) (c₀ c₁ c₂ : κ) : Prop :=
  r₀ ≠ r₁ ∧ r₁ ≠ r₂ ∧ r₀ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂ ∧
    H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₂ c₁ ≠ 0 ∧ H r₂ c₂ ≠ 0 ∧ H r₀ c₂ ≠ 0

/-- Definitional unfolding of `Matrix.IsSixCycleTuple`. -/
theorem isSixCycleTuple_def {ρ κ R : Type*} [Zero R] (H : Matrix ρ κ R)
    (r₀ r₁ r₂ : ρ) (c₀ c₁ c₂ : κ) :
    H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ =
      (r₀ ≠ r₁ ∧ r₁ ≠ r₂ ∧ r₀ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂ ∧
        H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₂ c₁ ≠ 0 ∧ H r₂ c₂ ≠ 0 ∧ H r₀ c₂ ≠ 0) :=
  rfl

/-- Characterization of `Matrix.IsSixCycleTuple`. -/
@[simp, grind =]
theorem isSixCycleTuple_iff {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    {r₀ r₁ r₂ : ρ} {c₀ c₁ c₂ : κ} :
    H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ ↔
      r₀ ≠ r₁ ∧ r₁ ≠ r₂ ∧ r₀ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂ ∧
        H r₀ c₀ ≠ 0 ∧ H r₁ c₀ ≠ 0 ∧ H r₁ c₁ ≠ 0 ∧ H r₂ c₁ ≠ 0 ∧ H r₂ c₂ ≠ 0 ∧ H r₀ c₂ ≠ 0 :=
  Iff.rfl

/-- `H.tannerGraph` contains a cycle of length `6` if and only if there exist three distinct
rows and three distinct columns forming an `IsSixCycleTuple`. -/
theorem tannerGraph_six_cycle_iff {ρ κ R : Type*} [Zero R]
    (H : Matrix ρ κ R) :
    (∃ v, ∃ w : H.tannerGraph.Walk v v, w.IsCycle ∧ w.length = 6) ↔
      ∃ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ := by
  constructor
  · rintro ⟨v, w, hw, hlen⟩
    obtain ⟨r₀, w', hw', hlen'⟩ := exists_cycle_inr_of_cycle w hw
    have h6 : w'.length = 6 := hlen'.trans hlen
    obtain ⟨c₀, r₁, q₁, h00, h10, hsupp₁, hlen₁⟩ :=
      decompose_walk_inr_two w' (by omega)
    obtain ⟨c₁, r₂, q₂, h11, h21, hsupp₂, hlen₂⟩ :=
      decompose_walk_inr_two q₁ (by omega)
    obtain ⟨c₂, r₃, q₃, h22, h02, hsupp₃, hlen₃⟩ :=
      decompose_walk_inr_two q₂ (by omega)
    obtain ⟨hr3, hsupp₄⟩ := walk_eq_of_length_zero q₃ (by omega)
    have hr3_eq : r₃ = r₀ := Sum.inr.inj hr3
    subst r₃
    have hnodup :
        ([Sum.inl c₀, Sum.inr r₁, Sum.inl c₁, Sum.inr r₂, Sum.inl c₂, Sum.inr r₀] :
          List (κ ⊕ ρ)).Nodup := by
      simpa [hsupp₁, hsupp₂, hsupp₃, hsupp₄] using hw'.support_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, List.nodup_nil,
      and_true] at hnodup
    rcases hnodup with ⟨⟨hc01, hc02⟩, ⟨hr12, hr10⟩, hc12, hr20⟩
    exact ⟨r₀, r₁, r₂, c₀, c₁, c₂, Ne.symm hr10, hr12, Ne.symm hr20,
      hc01, hc12, hc02, h00, h10, h11, h21, h22, h02⟩
  · rintro ⟨r₀, r₁, r₂, c₀, c₁, c₂, hr01, hr12, hr02, hc01, hc12, hc02,
      h00, h10, h11, h21, h22, h02⟩
    let p : H.tannerGraph.Walk (Sum.inl c₀) (Sum.inr r₀) :=
      .cons ((tannerGraph_adj_inl_inr H c₀ r₁).mpr h10)
        (.cons ((tannerGraph_adj_inr_inl H r₁ c₁).mpr h11)
          (.cons ((tannerGraph_adj_inl_inr H c₁ r₂).mpr h21)
            (.cons ((tannerGraph_adj_inr_inl H r₂ c₂).mpr h22)
              (.cons ((tannerGraph_adj_inl_inr H c₂ r₀).mpr h02) .nil))))
    let w : H.tannerGraph.Walk (Sum.inr r₀) (Sum.inr r₀) :=
      .cons ((tannerGraph_adj_inr_inl H r₀ c₀).mpr h00) p
    refine ⟨Sum.inr r₀, w, ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [w, p]⟩
    have hsupp :
        w.tail.support =
          [Sum.inl c₀, Sum.inr r₁, Sum.inl c₁, Sum.inr r₂, Sum.inl c₂, Sum.inr r₀] :=
      rfl
    rw [hsupp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, List.nodup_nil,
      and_true]
    exact ⟨⟨hc01, hc02⟩, ⟨hr12, hr01.symm⟩, hc12, hr02.symm⟩

/-- The extended girth of `H.tannerGraph` is at least `8` if and only if `H` has neither a
`4`-cycle nor a `6`-cycle tuple. -/
theorem eight_le_egirth_tannerGraph_iff {ρ κ R : Type*} [Zero R]
    (H : Matrix ρ κ R) :
    8 ≤ H.tannerGraph.egirth ↔
      ¬ H.HasFourCycle ∧ ¬ ∃ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂ := by
  rw [← tannerGraph_four_cycle_iff, ← tannerGraph_six_cycle_iff, SimpleGraph.le_egirth]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨v, w, hw, hlen⟩
      have h8 : (8 : ℕ∞) ≤ w.length := h v w hw
      norm_cast at h8
      omega
    · rintro ⟨v, w, hw, hlen⟩
      have h8 : (8 : ℕ∞) ≤ w.length := h v w hw
      norm_cast at h8
      omega
  · rintro ⟨h4, h6⟩ v w hw
    have hge4 : 4 ≤ w.length := four_le_length_of_isCycle_tannerGraph hw
    have hmod : w.length % 2 = 0 := Nat.even_iff.mp (even_length_tannerGraph_walk w)
    have hne4 : w.length ≠ 4 := fun hlen ↦ h4 ⟨v, w, hw, hlen⟩
    have hne6 : w.length ≠ 6 := fun hlen ↦ h6 ⟨v, w, hw, hlen⟩
    have h8 : 8 ≤ w.length := by omega
    exact Nat.cast_le.mpr h8

/-- If `H` has neither a `4`-cycle nor a `6`-cycle tuple and `H.tannerGraph` is not acyclic,
then its finite girth is at least `8`. -/
theorem eight_le_girth_tannerGraph {ρ κ R : Type*} [Zero R]
    {H : Matrix ρ κ R} :
    ¬ H.HasFourCycle →
      (¬ ∃ r₀ r₁ r₂ c₀ c₁ c₂, H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂) →
      ¬ H.tannerGraph.IsAcyclic →
      8 ≤ H.tannerGraph.girth :=
  fun h4 h6 hcyc ↦
    ENat.toNat_le_toNat ((eight_le_egirth_tannerGraph_iff H).mpr ⟨h4, h6⟩)
      (SimpleGraph.egirth_eq_top.not.mpr hcyc)

/-- Whenever `H` has no `4`-cycle and admits a `6`-cycle tuple, the extended girth of
`H.tannerGraph` equals `6`. -/
theorem egirth_tannerGraph_eq_six_of_not_hasFourCycle_of_isSixCycleTuple
    {ρ κ R : Type*} [Zero R] {H : Matrix ρ κ R}
    (h4 : ¬ H.HasFourCycle) {r₀ r₁ r₂ : ρ} {c₀ c₁ c₂ : κ}
    (h6 : H.IsSixCycleTuple r₀ r₁ r₂ c₀ c₁ c₂) :
    H.tannerGraph.egirth = 6 := by
  refine le_antisymm ?_ ((six_le_egirth_tannerGraph_iff H).mpr h4)
  obtain ⟨v, w, hw, hlen⟩ := (tannerGraph_six_cycle_iff H).mpr ⟨r₀, r₁, r₂, c₀, c₁, c₂, h6⟩
  exact hw.egirth_le_length.trans (by simp [hlen])

end SixCycles

/-! ### Concrete Tanner graph witnesses over ZMod 2 -/

section BinaryWitnesses

/-- The all-ones `2 × 2` parity-check matrix over `ZMod 2`, whose Tanner graph is `K_{2, 2}`. -/
def k22ParityCheck : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.k22ParityCheck`. -/
theorem k22ParityCheck_def :
    k22ParityCheck = Matrix.of fun (_ _ : Fin 2) ↦ (1 : ZMod 2) := rfl

/-- `k22ParityCheck` is `(2, 2)`-regular. -/
theorem k22ParityCheck_isRegular : k22ParityCheck.IsRegularParityCheck 2 2 := by
  rw [isRegularParityCheck_iff]
  decide

/-- `k22ParityCheck` contains a `4`-cycle. -/
theorem k22ParityCheck_hasFourCycle : k22ParityCheck.HasFourCycle := by
  refine ⟨0, 1, 0, 1, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The Tanner graph of `k22ParityCheck` (`K_{2, 2}`) has extended girth `4`. -/
theorem egirth_tannerGraph_k22ParityCheck :
    k22ParityCheck.tannerGraph.egirth = 4 :=
  egirth_tannerGraph_eq_four_of_hasFourCycle k22ParityCheck_hasFourCycle

/-- The Tanner graph of `k22ParityCheck` (`K_{2, 2}`) has finite girth `4`. -/
theorem girth_tannerGraph_k22ParityCheck :
    k22ParityCheck.tannerGraph.girth = 4 := by
  simp [SimpleGraph.girth, egirth_tannerGraph_k22ParityCheck]

/-- The `3 × 3` circulant parity-check matrix `I + P` over `ZMod 2` of column and row weight `2`,
whose Tanner graph is the `6`-cycle `C_6`. -/
def c6ParityCheck : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Definitional unfolding of `Matrix.c6ParityCheck`. -/
theorem c6ParityCheck_def :
    c6ParityCheck =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 :=
  rfl

/-- `c6ParityCheck` is `(2, 2)`-regular. -/
theorem c6ParityCheck_isRegular : c6ParityCheck.IsRegularParityCheck 2 2 := by
  rw [isRegularParityCheck_iff]
  decide

/-- `c6ParityCheck` has no `4`-cycle. -/
theorem c6ParityCheck_not_hasFourCycle : ¬ c6ParityCheck.HasFourCycle := by
  rintro ⟨r₀, r₁, c₀, c₁, hr, hc, h00, h10, h11, h01⟩
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases c₀ <;> fin_cases c₁ <;>
    simp_all [c6ParityCheck]

/-- `(0, 2, 1; 0, 2, 1)` forms a `6`-cycle in `c6ParityCheck`. -/
theorem c6ParityCheck_isSixCycleTuple : c6ParityCheck.IsSixCycleTuple 0 2 1 0 2 1 := by
  rw [isSixCycleTuple_iff]
  decide

/-- The Tanner graph of `c6ParityCheck` (`C_6`) has extended girth `6`. -/
theorem egirth_tannerGraph_c6ParityCheck :
    c6ParityCheck.tannerGraph.egirth = 6 :=
  egirth_tannerGraph_eq_six_of_not_hasFourCycle_of_isSixCycleTuple
    c6ParityCheck_not_hasFourCycle c6ParityCheck_isSixCycleTuple

/-- The Tanner graph of `c6ParityCheck` (`C_6`) has finite girth `6`. -/
theorem girth_tannerGraph_c6ParityCheck :
    c6ParityCheck.tannerGraph.girth = 6 := by
  simp [SimpleGraph.girth, egirth_tannerGraph_c6ParityCheck]

end BinaryWitnesses

end Matrix
