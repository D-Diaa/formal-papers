module

public import PaperLib.Combinatorics.SetFamily.SchreierFamily.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Unions of Schreier Sets, Greedy Initial-Segment Decompositions, and Right-Extension Capacity

This module develops the $k$-fold Schreier union hierarchy $k\mathcal{S}$, maximal $k$-Schreier
sets, the canonical left-to-right greedy initial-segment decomposition $E_i(F)$ and remainders
$R_k(F)$, the single-step greedy exchange lemma, computable membership and maximality tests, the
dyadic threshold $[1, 2^k - 1] \in k\mathcal{S}$ versus $[1, 2^k] \notin k\mathcal{S}$, and the
right-extension capacity (defect) invariant $d_k(F) \in \mathbb{N} \cup \{\infty\}$. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

## Main definitions

- `PaperLib.Finset.IsKSchreier`, `PaperLib.Finset.IsMaxKSchreier`,
  `PaperLib.Finset.kSchreierMaxFinset`: unions of at most $k$ Schreier sets, unions of $k$
  successive maximal Schreier blocks, and maximum-element slices $(k\mathcal{S})^n$.
- `PaperLib.Finset.IsInitialSegment`, `PaperLib.Finset.initialSchreierBlock`,
  `PaperLib.Finset.schreierRemainder`, `PaperLib.Finset.schreierBlock`: initial segments and the
  computable left-to-right greedy Schreier blocks $E_i(F)$ and remainders $R_k(F)$.
- `PaperLib.Finset.schreierDefect`: right-extension capacity (defect)
  $d_k(F) \in \mathbb{N} \cup \{\infty\}$.

## Main results

- `PaperLib.Finset.isMaxKSchreier_succ_iff`, `PaperLib.Finset.IsKSchreier.mono`,
  `PaperLib.Finset.IsKSchreier.union`: structural closure and right-peeling for $k\mathcal{S}$ and
  maximal $k$-Schreier sets.
- `PaperLib.Finset.schreierRemainder_mono`,
  `PaperLib.Finset.schreierRemainder_union_of_isMaxKSchreier`,
  `PaperLib.Finset.IsKSchreier.sdiff_initialSchreierBlock`: remainder monotonicity, iterated suffix
  stability, and the single-step greedy exchange lemma.
- `PaperLib.Finset.isKSchreier_iff`, `PaperLib.Finset.isMaxKSchreier_iff_schreierBlock`,
  `PaperLib.Finset.IsMaxKSchreier.not_isMaxKSchreier_of_ssubset`,
  `PaperLib.Finset.isMaxKSchreier_Icc_two_pow_sub_one`,
  `PaperLib.Finset.not_isKSchreier_Icc_two_pow`: computable greedy characterizations, proper-subset
  minimality, and the dyadic threshold.
- `PaperLib.Finset.schreierDefect_lt_top_iff`, `PaperLib.Finset.schreierDefect_eq_of_nonempty`,
  `PaperLib.Finset.schreierDefect_eq_zero_iff`,
  `PaperLib.Finset.schreierDefect_union_of_isMaxKSchreier`,
  `PaperLib.Finset.exists_unique_isMaxKSchreier_union_of_nonempty_schreierBlock`: finiteness
  criterion, exact formula $d_k(F) = \min E_k(F) - |E_k(F)|$, zero-defect maximality, and
  canonical $(H, E)$ decomposition.

## References

- S. A. Argyros, S. Mercourakis, and A. Tsarpalias (1998), *Convex unconditionality and summability
  of weakly null sequences*, Israel Journal of Mathematics **107**, 157–193,
  `doi:10.1007/bf02764008`.
- R. Judd (1999), *A dichotomy on Schreier sets*, Studia Mathematica **132** (3), 245–256,
  `doi:10.4064/sm-132-3-245-256`.
- S. A. Argyros and S. Todorcevic (2005), *Ramsey Methods in Analysis*, Birkhäuser,
  `doi:10.1007/3-7643-7360-1`.
- V. Farmaki and S. Negrepontis (2007), *Schreier sets in Ramsey theory*, Transactions of the
  American Mathematical Society, `doi:10.1090/s0002-9947-07-04323-1`.
- R. P. Stanley (1997), *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  `doi:10.1017/cbo9780511805967`.

## Tags

combinatorics, set families, Schreier family, greedy decomposition, right-extension capacity
-/

public section

open _root_.Finset
open scoped Function

namespace PaperLib.Finset

private lemma biUnion_fin_succ {k : ℕ} (f : Fin (k + 1) → Finset ℕ) :
    univ.biUnion f = (univ.biUnion fun i : Fin k ↦ f i.castSucc) ∪ f (Fin.last k) := by
  ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) fun hl ↦ ⟨Fin.last k, hl⟩⟩
  rintro ⟨j, hj⟩
  by_cases hjk : (j : ℕ) < k
  · exact Or.inl ⟨⟨j, hjk⟩, hj⟩
  · exact Or.inr ((show j = Fin.last k from Fin.ext (by simp; omega)) ▸ hj)

private lemma biUnion_fin_eq_biUnion_Icc (k : ℕ) (g : ℕ → Finset ℕ) :
    (univ.biUnion fun j : Fin k ↦ g ((j : ℕ) + 1)) = (Icc 1 k).biUnion g := by
  ext x; simp only [mem_biUnion, mem_univ, mem_Icc, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨(j : ℕ) + 1, ⟨by omega, by omega⟩, hj⟩,
    fun ⟨i, ⟨hi1, hik⟩, hi⟩ ↦ ⟨⟨i - 1, by omega⟩, ?_⟩⟩
  simpa [show i - 1 + 1 = i by omega] using hi

/-! ### 1. `k`-Schreier sets and maximal `k`-Schreier sets -/

section KSchreierDefs

/-- A finite subset `F : Finset ℕ` is a `k`-Schreier set (`F ∈ k𝒮`) if it is a union of at most
`k` Schreier sets. -/
def IsKSchreier (k : ℕ) (F : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Finset ℕ),
    m ≤ k ∧ (∀ j, IsSchreier (S j)) ∧ Finset.univ.biUnion S = F

/-- Definitional unfolding of `PaperLib.Finset.IsKSchreier`. -/
theorem isKSchreier_def {k : ℕ} {F : Finset ℕ} :
    IsKSchreier k F ↔ ∃ (m : ℕ) (S : Fin m → Finset ℕ),
      m ≤ k ∧ (∀ j, IsSchreier (S j)) ∧ Finset.univ.biUnion S = F := Iff.rfl

/-- At `k = 0`, the unique `0`-Schreier set is `∅`. -/
@[simp, grind =]
theorem isKSchreier_zero_iff {F : Finset ℕ} : IsKSchreier 0 F ↔ F = ∅ := by
  refine ⟨fun ⟨m, _, hm, _, hU⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, Fin.elim0, le_rfl, fun j ↦ j.elim0, by simp⟩⟩
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simpa using hU.symm

/-- The empty finset belongs to `k𝒮` for every `k : ℕ`. -/
@[simp, grind ←]
theorem isKSchreier_empty (k : ℕ) : IsKSchreier k ∅ :=
  ⟨0, Fin.elim0, Nat.zero_le k, fun j ↦ j.elim0, by simp⟩

/-- Every Schreier set belongs to `k𝒮` whenever `1 ≤ k`. -/
theorem IsSchreier.isKSchreier {k : ℕ} {F : Finset ℕ} (hk : 1 ≤ k) (hF : IsSchreier F) :
    IsKSchreier k F :=
  ⟨1, fun _ ↦ F, hk, fun _ ↦ hF, by ext; simp⟩

/-- At `k = 1`, `F ∈ 1𝒮` iff `F = ∅` or `F` is a Schreier set. -/
theorem isKSchreier_one_iff {F : Finset ℕ} : IsKSchreier 1 F ↔ F = ∅ ∨ IsSchreier F := by
  refine ⟨fun ⟨m, S, hm, hS, hU⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ isKSchreier_empty 1)
    fun hF ↦ hF.isKSchreier le_rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact Or.inl (by simpa using hU.symm)
  · rw [← hU, show univ.biUnion S = S 0 by ext; simp]; exact Or.inr (hS 0)

/-- Upward monotonicity of `IsKSchreier` in `k`. -/
theorem IsKSchreier.mono {k k' : ℕ} {F : Finset ℕ} (hkk' : k ≤ k') (hF : IsKSchreier k F) :
    IsKSchreier k' F :=
  let ⟨m, S, hm, hS, hU⟩ := hF; ⟨m, S, hm.trans hkk', hS, hU⟩

/-- Union subadditivity: if `F₁ ∈ k₁𝒮` and `F₂ ∈ k₂𝒮`, then `F₁ ∪ F₂ ∈ (k₁ + k₂)𝒮`. -/
theorem IsKSchreier.union {k₁ k₂ : ℕ} {F₁ F₂ : Finset ℕ} (h₁ : IsKSchreier k₁ F₁)
    (h₂ : IsKSchreier k₂ F₂) : IsKSchreier (k₁ + k₂) (F₁ ∪ F₂) := by
  obtain ⟨m₁, S₁, hm₁, hS₁, rfl⟩ := h₁
  obtain ⟨m₂, S₂, hm₂, hS₂, rfl⟩ := h₂
  let S : Fin (m₁ + m₂) → Finset ℕ := fun j ↦
    if hj : (j : ℕ) < m₁ then S₁ ⟨j, hj⟩ else S₂ ⟨(j : ℕ) - m₁, by omega⟩
  refine ⟨m₁ + m₂, S, Nat.add_le_add hm₁ hm₂, fun j ↦ ?_, ?_⟩
  · dsimp only [S]; split_ifs with hj
    · exact hS₁ ⟨j, hj⟩
    · exact hS₂ ⟨(j : ℕ) - m₁, by omega⟩
  · ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union, S]
    refine ⟨fun ⟨j, hjx⟩ ↦ ?_, ?_⟩
    · by_cases hj : (j : ℕ) < m₁
      · exact Or.inl ⟨⟨j, hj⟩, by simpa [hj] using hjx⟩
      · exact Or.inr ⟨⟨(j : ℕ) - m₁, by omega⟩, by simpa [hj] using hjx⟩
    · rintro (⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩)
      · exact ⟨⟨i₁, by omega⟩, by simp [i₁.isLt, hi₁]⟩
      · exact ⟨⟨m₁ + i₂, by omega⟩, by simpa [show ¬ m₁ + (i₂ : ℕ) < m₁ by omega] using hi₂⟩

/-- Every element of a `k`-Schreier set is at least `1`. -/
theorem IsKSchreier.one_le_of_mem {k : ℕ} {F : Finset ℕ} (hF : IsKSchreier k F) {x : ℕ}
    (hx : x ∈ F) : 1 ≤ x := by
  obtain ⟨_, S, _, hS, rfl⟩ := hF
  obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
  exact (hS j).one_le_of_mem hxj

/-- Every element of a `k`-Schreier set is strictly positive. -/
theorem IsKSchreier.pos_of_mem {k : ℕ} {F : Finset ℕ} (hF : IsKSchreier k F) {x : ℕ}
    (hx : x ∈ F) : 0 < x := hF.one_le_of_mem hx

/-- Zero never belongs to a `k`-Schreier set. -/
theorem IsKSchreier.zero_notMem {k : ℕ} {F : Finset ℕ} (hF : IsKSchreier k F) : 0 ∉ F :=
  fun h0 ↦ Nat.not_lt_zero 0 (hF.pos_of_mem h0)

/-- For `1 ≤ k`, a singleton `{n}` belongs to `k𝒮` iff `1 ≤ n`. -/
theorem isKSchreier_singleton_iff {k n : ℕ} (hk : 1 ≤ k) : IsKSchreier k {n} ↔ 1 ≤ n :=
  ⟨fun h ↦ h.one_le_of_mem (mem_singleton_self n),
    fun hn ↦ (isSchreier_singleton_iff.mpr hn).isKSchreier hk⟩

private lemma isKSchreier_biUnion_of_card_le {α : Type*} {s : Finset α} {g : α → Finset ℕ}
    {k : ℕ} (hcard : s.card ≤ k) (hg : ∀ a ∈ s, (g a).Nonempty → IsSchreier (g a)) :
    IsKSchreier k (s.biUnion g) := by
  classical
  let I := s.filter fun a ↦ (g a).Nonempty
  obtain ⟨emb, hemb⟩ :=
    Function.Embedding.exists_of_card_eq_finset (s := I) (Fintype.card_fin I.card)
  refine ⟨I.card, fun j ↦ g (emb j), (card_filter_le s _).trans hcard, fun j ↦ ?_, ?_⟩
  · have hmem : emb j ∈ I := (Finset.ext_iff.mp hemb _).mp (mem_map_of_mem emb (mem_univ j))
    exact hg (emb j) (mem_filter.mp hmem).1 (mem_filter.mp hmem).2
  · ext x; simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨j, hxj⟩ ↦ ?_, fun ⟨a, has, hxa⟩ ↦ ?_⟩
    · have hmem : emb j ∈ I := (Finset.ext_iff.mp hemb _).mp (mem_map_of_mem emb (mem_univ j))
      exact ⟨emb j, (mem_filter.mp hmem).1, hxj⟩
    · have haI : a ∈ univ.map emb := by rw [hemb]; exact mem_filter.mpr ⟨has, ⟨x, hxa⟩⟩
      obtain ⟨j, _, rfl⟩ := mem_map.mp haI
      exact ⟨j, hxa⟩

/-- A finite subset `F : Finset ℕ` is a maximal `k`-Schreier set if `F` is the union of `k`
successive maximal Schreier sets `M 0 < M 1 < ⋯ < M (k - 1)`. -/
def IsMaxKSchreier (k : ℕ) (F : Finset ℕ) : Prop :=
  ∃ M : Fin k → Finset ℕ,
    IsSuccessiveFamily k M ∧ (∀ i, IsMaxSchreier (M i)) ∧ Finset.univ.biUnion M = F

/-- Definitional unfolding of `PaperLib.Finset.IsMaxKSchreier`. -/
theorem isMaxKSchreier_def {k : ℕ} {F : Finset ℕ} :
    IsMaxKSchreier k F ↔ ∃ M : Fin k → Finset ℕ,
      IsSuccessiveFamily k M ∧ (∀ i, IsMaxSchreier (M i)) ∧ Finset.univ.biUnion M = F := Iff.rfl

/-- At `k = 0`, the unique maximal `0`-Schreier set is `∅`. -/
@[simp, grind =]
theorem isMaxKSchreier_zero_iff {F : Finset ℕ} : IsMaxKSchreier 0 F ↔ F = ∅ :=
  ⟨fun ⟨_, _, _, hU⟩ ↦ by simpa using hU.symm,
    fun h ↦ h ▸ ⟨Fin.elim0, isSuccessiveFamily_iff.mpr fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩⟩

/-- At `k = 1`, `IsMaxKSchreier 1 F` coincides with `IsMaxSchreier F`. -/
@[simp, grind =]
theorem isMaxKSchreier_one_iff {F : Finset ℕ} : IsMaxKSchreier 1 F ↔ IsMaxSchreier F := by
  refine ⟨fun ⟨M, _, hM, hU⟩ ↦ ?_, fun hF ↦ ⟨fun _ ↦ F, isSuccessiveFamily_iff.mpr fun i j hij ↦
    absurd (Subsingleton.elim i j) hij.ne, fun _ ↦ hF, by ext; simp⟩⟩
  rw [← hU, show univ.biUnion M = M 0 by ext; simp]; exact hM 0

/-- Every maximal `k`-Schreier set belongs to `k𝒮`. -/
theorem IsMaxKSchreier.isKSchreier {k : ℕ} {F : Finset ℕ} (hF : IsMaxKSchreier k F) :
    IsKSchreier k F :=
  let ⟨M, _, hM, hU⟩ := hF; ⟨k, M, le_rfl, fun i ↦ (hM i).isSchreier, hU⟩

/-- For `1 ≤ k`, every maximal `k`-Schreier set is non-empty. -/
theorem IsMaxKSchreier.nonempty {k : ℕ} {F : Finset ℕ} (hk : 1 ≤ k) (hF : IsMaxKSchreier k F) :
    F.Nonempty := by
  obtain ⟨M, _, hM, rfl⟩ := hF
  obtain ⟨x, hx⟩ := (hM ⟨0, hk⟩).nonempty
  exact ⟨x, mem_biUnion.mpr ⟨⟨0, hk⟩, mem_univ _, hx⟩⟩

/-- Every element of a maximal `k`-Schreier set is at least `1`. -/
theorem IsMaxKSchreier.one_le_of_mem {k : ℕ} {F : Finset ℕ} (hF : IsMaxKSchreier k F) {x : ℕ}
    (hx : x ∈ F) : 1 ≤ x := hF.isKSchreier.one_le_of_mem hx

/-- Every element of a maximal `k`-Schreier set is strictly positive. -/
theorem IsMaxKSchreier.pos_of_mem {k : ℕ} {F : Finset ℕ} (hF : IsMaxKSchreier k F) {x : ℕ}
    (hx : x ∈ F) : 0 < x := hF.isKSchreier.pos_of_mem hx

/-- Zero never belongs to a maximal `k`-Schreier set. -/
theorem IsMaxKSchreier.zero_notMem {k : ℕ} {F : Finset ℕ} (hF : IsMaxKSchreier k F) : 0 ∉ F :=
  hF.isKSchreier.zero_notMem

/-- For `1 ≤ k`, the empty set is not a maximal `k`-Schreier set. -/
theorem not_isMaxKSchreier_empty_of_pos {k : ℕ} (hk : 1 ≤ k) : ¬ IsMaxKSchreier k ∅ :=
  fun h ↦ not_nonempty_empty (h.nonempty hk)

/-- Right-peeling characterization of `IsMaxKSchreier (k + 1) F` as a successive union `H ∪ M` of a
maximal `k`-Schreier set `H` and a maximal Schreier set `M`. -/
theorem isMaxKSchreier_succ_iff {k : ℕ} {F : Finset ℕ} :
    IsMaxKSchreier (k + 1) F ↔
      ∃ H M : Finset ℕ,
        IsMaxKSchreier k H ∧ IsMaxSchreier M ∧ IsSuccessivePair H M ∧ H ∪ M = F := by
  constructor
  · rintro ⟨M', hsucc', hM', rfl⟩
    refine ⟨univ.biUnion fun i : Fin k ↦ M' i.castSucc, M' (Fin.last k),
      ⟨fun i ↦ M' i.castSucc, isSuccessiveFamily_iff.mpr fun _ _ hij ↦
        isSuccessiveFamily_iff.mp hsucc' (Fin.castSucc_lt_castSucc_iff.mpr hij),
        fun i ↦ hM' i.castSucc, rfl⟩, hM' (Fin.last k), ?_, (biUnion_fin_succ M').symm⟩
    refine isSuccessivePair_def.mpr fun x hx y hy ↦ ?_
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    exact isSuccessivePair_def.mp
      (isSuccessiveFamily_iff.mp hsucc' (Fin.castSucc_lt_last i)) x hxi y hy
  · rintro ⟨_, M, ⟨M₀, hsucc₀, hM₀, rfl⟩, hM, hHM, rfl⟩
    let M' : Fin (k + 1) → Finset ℕ := fun i ↦ if hi : (i : ℕ) < k then M₀ ⟨i, hi⟩ else M
    refine ⟨M', isSuccessiveFamily_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
    · have hij_nat : (i : ℕ) < (j : ℕ) := hij
      have hi : (i : ℕ) < k := by omega
      dsimp only [M']; simp only [hi, ↓reduceDIte]
      split_ifs with hj
      · exact isSuccessiveFamily_iff.mp hsucc₀ (Fin.mk_lt_mk.mpr hij_nat)
      · exact hHM.mono_left (subset_biUnion_of_mem M₀ (mem_univ (⟨i, hi⟩ : Fin k)))
    · dsimp only [M']; split_ifs with hi
      · exact hM₀ ⟨i, hi⟩
      · exact hM
    · rw [biUnion_fin_succ]; congr 1
      · refine biUnion_congr rfl fun i _ ↦ ?_; simp [M', i.isLt]
      · simp [M']

end KSchreierDefs

/-! ### 2. Initial segments and greedy Schreier decomposition -/

section GreedyDecomposition

/-- A subset `I ⊆ F` is an initial segment of `F : Finset ℕ` if `I < F \ I`. -/
@[expose]
def IsInitialSegment (I F : Finset ℕ) : Prop :=
  I ⊆ F ∧ IsSuccessivePair I (F \ I)

/-- Computable decidability of `PaperLib.Finset.IsInitialSegment`. -/
instance instDecidableIsInitialSegment (I F : Finset ℕ) : Decidable (IsInitialSegment I F) := by
  unfold IsInitialSegment; infer_instance

/-- Definitional unfolding of `PaperLib.Finset.IsInitialSegment`. -/
theorem isInitialSegment_def {I F : Finset ℕ} :
    IsInitialSegment I F ↔ I ⊆ F ∧ IsSuccessivePair I (F \ I) := Iff.rfl

/-- The empty finset is an initial segment of every `F : Finset ℕ`. -/
@[simp, grind ←]
theorem isInitialSegment_empty (F : Finset ℕ) : IsInitialSegment ∅ F :=
  ⟨empty_subset F, isSuccessivePair_empty_left _⟩

/-- Every `F : Finset ℕ` is an initial segment of itself. -/
@[simp, grind ←]
theorem isInitialSegment_self (F : Finset ℕ) : IsInitialSegment F F :=
  ⟨Subset.rfl, by simp⟩

/-- Order-ideal characterization: `IsInitialSegment I F` holds iff `I ⊆ F` and `I` is downward
closed inside `F`. -/
theorem isInitialSegment_iff_forall {I F : Finset ℕ} :
    IsInitialSegment I F ↔ I ⊆ F ∧ ∀ x ∈ I, ∀ y ∈ F, y < x → y ∈ I := by
  refine ⟨fun ⟨hsub, hsucc⟩ ↦ ⟨hsub, fun x hx y hy hlt ↦ by_contra fun hyI ↦
    lt_asymm hlt (isSuccessivePair_def.mp hsucc x hx y (mem_sdiff.mpr ⟨hy, hyI⟩))⟩,
    fun ⟨hsub, hdown⟩ ↦ ⟨hsub, isSuccessivePair_def.mpr fun x hx y hy ↦ ?_⟩⟩
  obtain ⟨hyF, hyI⟩ := mem_sdiff.mp hy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exact absurd hx hyI
  · exact absurd (hdown x hx y hyF hgt) hyI

/-- Every non-empty initial segment `I` of `F` shares the same minimum element as `F`. -/
theorem IsInitialSegment.min'_eq {I F : Finset ℕ} (hIF : IsInitialSegment I F) (hI : I.Nonempty) :
    I.min' hI = F.min' (hI.mono hIF.1) := by
  refine le_antisymm ?_ (min'_le F _ (hIF.1 (min'_mem I hI)))
  have hmF : F.min' (hI.mono hIF.1) ∈ F := min'_mem F (hI.mono hIF.1)
  by_contra hlt
  have hm_not : F.min' (hI.mono hIF.1) ∉ I := fun hmI ↦ hlt (min'_le I _ hmI)
  have hgt := isSuccessivePair_def.mp hIF.2 _ (min'_mem I hI) _ (mem_sdiff.mpr ⟨hmF, hm_not⟩)
  exact lt_irrefl _ ((min'_le F _ (hIF.1 (min'_mem I hI))).trans_lt hgt)

/-- Two initial segments of `F` having equal cardinality are equal. -/
theorem IsInitialSegment.eq_of_card_eq {I J F : Finset ℕ} (hI : IsInitialSegment I F)
    (hJ : IsInitialSegment J F) (hcard : I.card = J.card) : I = J := by
  by_contra hne
  obtain ⟨x, hxI, hxJ⟩ := not_subset.mp fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.ge)
  obtain ⟨y, hyJ, hyI⟩ :=
    not_subset.mp fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.le).symm
  exact lt_asymm (isSuccessivePair_def.mp hI.2 x hxI y (mem_sdiff.mpr ⟨hJ.1 hyJ, hyI⟩))
    (isSuccessivePair_def.mp hJ.2 y hyJ x (mem_sdiff.mpr ⟨hI.1 hxI, hxJ⟩))

/-- A finset `F` admits at most one initial segment that is a maximal Schreier set. -/
theorem IsInitialSegment.eq_of_isMaxSchreier {I J F : Finset ℕ} (hI : IsInitialSegment I F)
    (hIM : IsMaxSchreier I) (hJ : IsInitialSegment J F) (hJM : IsMaxSchreier J) : I = J := by
  refine hI.eq_of_card_eq hJ ?_
  rw [hIM.card_eq_min', hJM.card_eq_min', hI.min'_eq hIM.nonempty, hJ.min'_eq hJM.nonempty]

private lemma strictMonoOn_card_filter_lt (F : Finset ℕ) :
    ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ F → x < y →
      (F.filter (· < x)).card < (F.filter (· < y)).card := fun x hx _ _ hxy ↦
  card_lt_card ⟨fun _ hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩,
    fun hsub ↦ lt_irrefl x (mem_filter.mp (hsub (mem_filter.mpr ⟨hx, hxy⟩))).2⟩

private lemma injOn_card_filter_lt (F : Finset ℕ) :
    Set.InjOn (fun x ↦ (F.filter (· < x)).card) F := fun x hx y hy hxy ↦ by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (strictMonoOn_card_filter_lt F (mem_coe.mp hx) (mem_coe.mp hy) hlt).ne
  · rfl
  · exact absurd hxy.symm (strictMonoOn_card_filter_lt F (mem_coe.mp hy) (mem_coe.mp hx) hgt).ne

private lemma isInitialSegment_filter_card_lt (F : Finset ℕ) (k : ℕ) :
    IsInitialSegment (F.filter fun x ↦ (F.filter (· < x)).card < k) F := by
  refine ⟨filter_subset _ F, isSuccessivePair_def.mpr fun x hx y hy ↦ ?_⟩
  obtain ⟨hxF, hxk⟩ := mem_filter.mp hx
  obtain ⟨hyF, hy_not⟩ := mem_sdiff.mp hy
  have hyk : ¬ (F.filter (· < y)).card < k := fun h ↦ hy_not (mem_filter.mpr ⟨hyF, h⟩)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exact absurd hxk hyk
  · exact absurd ((strictMonoOn_card_filter_lt F hyF hxF hgt).trans hxk) hyk

private lemma card_filter_card_lt_of_le {F : Finset ℕ} {k : ℕ} (hk : k ≤ F.card) :
    (F.filter fun x ↦ (F.filter (· < x)).card < k).card = k := by
  let rk : ℕ → ℕ := fun x ↦ (F.filter (· < x)).card
  have himg_all : F.image rk = range F.card := by
    refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · obtain ⟨x, hxF, rfl⟩ := mem_image.mp hz
      have hle := card_le_card (show F.filter (· < x) ⊆ F.erase x from fun w hw ↦
        mem_erase.mpr ⟨(mem_filter.mp hw).2.ne, (mem_filter.mp hw).1⟩)
      rw [card_erase_of_mem hxF] at hle
      have hpos : 1 ≤ F.card := Nonempty.card_pos ⟨x, hxF⟩
      exact mem_range.mpr (by dsimp only [rk]; omega)
    · rw [card_range, card_image_of_injOn (injOn_card_filter_lt F)]
  let P := F.filter fun x ↦ rk x < k
  have himg : P.image rk = range k := by
    ext z; simp only [mem_image, mem_filter, mem_range, P]
    refine ⟨fun ⟨_, ⟨_, hxk⟩, h⟩ ↦ h ▸ hxk, fun hzk ↦ ?_⟩
    have hz_mem : z ∈ F.image rk := himg_all ▸ mem_range.mpr (hzk.trans_le hk)
    obtain ⟨x, hxF, rfl⟩ := mem_image.mp hz_mem
    exact ⟨x, ⟨hxF, hzk⟩, rfl⟩
  rw [← card_image_of_injOn ((injOn_card_filter_lt F).mono (filter_subset _ F)), himg, card_range]

/-- The first greedy Schreier block `E_1(F)`: if `F` has a positive minimum `a = min F` with
`a ≤ |F|`, returns the `a` smallest elements of `F` (the unique maximal-Schreier initial segment of
`F`), and returns `F` otherwise. -/
@[expose]
def initialSchreierBlock (F : Finset ℕ) : Finset ℕ :=
  if hF : F.Nonempty then
    if 1 ≤ F.min' hF ∧ F.min' hF ≤ F.card then
      F.filter fun x ↦ (F.filter (· < x)).card < F.min' hF
    else F
  else ∅

/-- Definitional unfolding of `PaperLib.Finset.initialSchreierBlock`. -/
theorem initialSchreierBlock_def (F : Finset ℕ) :
    initialSchreierBlock F =
      if hF : F.Nonempty then
        if 1 ≤ F.min' hF ∧ F.min' hF ≤ F.card then
          F.filter fun x ↦ (F.filter (· < x)).card < F.min' hF
        else F
      else ∅ := rfl

/-- At `F = ∅`, `initialSchreierBlock ∅ = ∅`. -/
@[simp, grind =]
theorem initialSchreierBlock_empty : initialSchreierBlock ∅ = ∅ := by simp [initialSchreierBlock]

/-- `initialSchreierBlock F` is always an initial segment of `F`. -/
theorem isInitialSegment_initialSchreierBlock (F : Finset ℕ) :
    IsInitialSegment (initialSchreierBlock F) F := by
  unfold initialSchreierBlock; split_ifs with hF
  · exact isInitialSegment_filter_card_lt F (F.min' hF)
  · exact isInitialSegment_self F
  · rw [not_nonempty_iff_eq_empty.mp hF]; exact isInitialSegment_empty ∅

/-- `initialSchreierBlock F` is always a subset of `F`. -/
theorem initialSchreierBlock_subset (F : Finset ℕ) : initialSchreierBlock F ⊆ F :=
  (isInitialSegment_initialSchreierBlock F).1

/-- `initialSchreierBlock F` precedes its complement `F \ initialSchreierBlock F`. -/
theorem isSuccessivePair_initialSchreierBlock_sdiff (F : Finset ℕ) :
    IsSuccessivePair (initialSchreierBlock F) (F \ initialSchreierBlock F) :=
  (isInitialSegment_initialSchreierBlock F).2

/-- When `1 ≤ F.min' hF` and `F.min' hF ≤ F.card`, `initialSchreierBlock F` is a maximal Schreier
set of cardinality `F.min' hF`. -/
theorem isMaxSchreier_initialSchreierBlock_of_min'_le_card {F : Finset ℕ} (hF : F.Nonempty)
    (hpos : 1 ≤ F.min' hF) (hle : F.min' hF ≤ F.card) :
    IsMaxSchreier (initialSchreierBlock F) ∧ (initialSchreierBlock F).card = F.min' hF := by
  have hcard : (initialSchreierBlock F).card = F.min' hF := by
    simp only [initialSchreierBlock, hF, hpos, hle, and_self, ↓reduceDIte, ↓reduceIte]
    exact card_filter_card_lt_of_le hle
  have hne : (initialSchreierBlock F).Nonempty := card_pos.mp (by omega)
  have hmin : (initialSchreierBlock F).min' hne = F.min' hF :=
    (isInitialSegment_initialSchreierBlock F).min'_eq hne
  exact ⟨(isMaxSchreier_iff_card_eq_min' hne).mpr (hcard.trans hmin.symm), hcard⟩

/-- When `F.card < F.min' hF`, `initialSchreierBlock F = F`. -/
theorem initialSchreierBlock_eq_self_of_card_lt_min' {F : Finset ℕ} (hF : F.Nonempty)
    (hlt : F.card < F.min' hF) : initialSchreierBlock F = F := by
  have hnot : ¬ (1 ≤ F.min' hF ∧ F.min' hF ≤ F.card) := by omega
  simp only [initialSchreierBlock, hF, hnot, ↓reduceDIte, ↓reduceIte]

/-- `initialSchreierBlock F = ∅` if and only if `F = ∅`. -/
@[simp, grind =]
theorem initialSchreierBlock_eq_empty_iff {F : Finset ℕ} : initialSchreierBlock F = ∅ ↔ F = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ initialSchreierBlock_empty⟩
  by_contra hne
  have hF : F.Nonempty := nonempty_iff_ne_empty.mpr hne
  by_cases hcond : 1 ≤ F.min' hF ∧ F.min' hF ≤ F.card
  · exact
      (isMaxSchreier_initialSchreierBlock_of_min'_le_card hF hcond.1 hcond.2).1.nonempty.ne_empty h
  · simp only [initialSchreierBlock, hF, hcond, ↓reduceDIte, ↓reduceIte] at h; exact hne h

/-- If `I` is an initial segment of `F` that is a maximal Schreier set, then
`initialSchreierBlock F = I`. -/
theorem initialSchreierBlock_eq_of_isInitialSegment_of_isMaxSchreier {I F : Finset ℕ}
    (hIF : IsInitialSegment I F) (hIM : IsMaxSchreier I) : initialSchreierBlock F = I := by
  have hF : F.Nonempty := hIM.nonempty.mono hIF.1
  have hmin : F.min' hF = I.min' hIM.nonempty := (hIF.min'_eq hIM.nonempty).symm
  have hpos : 1 ≤ F.min' hF := hmin ▸ hIM.isSchreier.one_le_of_mem (min'_mem I hIM.nonempty)
  have hle : F.min' hF ≤ F.card :=
    hmin.trans_le (hIM.card_eq_min'.symm.trans_le (card_le_card hIF.1))
  exact (isInitialSegment_initialSchreierBlock F).eq_of_isMaxSchreier
    (isMaxSchreier_initialSchreierBlock_of_min'_le_card hF hpos hle).1 hIF hIM

/-- If no initial segment of `F` is a maximal Schreier set, then `initialSchreierBlock F = F`. -/
theorem initialSchreierBlock_eq_self_of_forall_not_isMaxSchreier {F : Finset ℕ}
    (hno : ∀ I, IsInitialSegment I F → ¬ IsMaxSchreier I) : initialSchreierBlock F = F := by
  by_cases hF : F.Nonempty
  · by_cases hcond : 1 ≤ F.min' hF ∧ F.min' hF ≤ F.card
    · exact False.elim <| hno (initialSchreierBlock F) (isInitialSegment_initialSchreierBlock F)
        (isMaxSchreier_initialSchreierBlock_of_min'_le_card hF hcond.1 hcond.2).1
    · simp only [initialSchreierBlock, hF, hcond, ↓reduceDIte, ↓reduceIte]
  · rw [not_nonempty_iff_eq_empty.mp hF, initialSchreierBlock_empty]

/-- For every Schreier set `F`, `initialSchreierBlock F = F`. -/
theorem initialSchreierBlock_eq_self_of_isSchreier {F : Finset ℕ} (hF : IsSchreier F) :
    initialSchreierBlock F = F := by
  rcases lt_or_eq_of_le hF.card_le_min' with hlt | heq
  · exact initialSchreierBlock_eq_self_of_card_lt_min' hF.nonempty hlt
  · exact initialSchreierBlock_eq_of_isInitialSegment_of_isMaxSchreier (isInitialSegment_self F)
      ((isMaxSchreier_iff_card_eq_min' hF.nonempty).mpr heq)

private lemma isMaxSchreier_initialSchreierBlock_of_ne_self {F : Finset ℕ}
    (hne : initialSchreierBlock F ≠ F) : IsMaxSchreier (initialSchreierBlock F) := by
  by_contra hnot; apply hne
  exact initialSchreierBlock_eq_self_of_forall_not_isMaxSchreier fun I hIF hIM ↦
    hnot ((initialSchreierBlock_eq_of_isInitialSegment_of_isMaxSchreier hIF hIM).symm ▸ hIM)

/-- Iterated greedy remainder `R_k(F)`: peels off `initialSchreierBlock` `k` times. -/
@[expose]
def schreierRemainder : ℕ → Finset ℕ → Finset ℕ
  | 0, F => F
  | k + 1, F => schreierRemainder k F \ initialSchreierBlock (schreierRemainder k F)

/-- Base remainder `R_0(F) = F`. -/
@[simp, grind =]
theorem schreierRemainder_zero (F : Finset ℕ) : schreierRemainder 0 F = F := rfl

/-- Step equation `R_{k+1}(F) = R_k(F) \ E_1(R_k(F))`. -/
theorem schreierRemainder_succ (k : ℕ) (F : Finset ℕ) :
    schreierRemainder (k + 1) F =
      schreierRemainder k F \ initialSchreierBlock (schreierRemainder k F) := rfl

/-- Greedy remainder of `∅` is `∅` for all `k`. -/
@[simp, grind =]
theorem schreierRemainder_empty (k : ℕ) : schreierRemainder k ∅ = ∅ := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [schreierRemainder_succ, ih]

/-- The `1`-indexed greedy Schreier block `E_i(F)` (`E_0(F) = ∅`, `E_{k+1}(F) = E_1(R_k(F))`). -/
@[expose]
def schreierBlock : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | k + 1, F => initialSchreierBlock (schreierRemainder k F)

/-- Convention `E_0(F) = ∅`. -/
@[simp, grind =]
theorem schreierBlock_zero (F : Finset ℕ) : schreierBlock 0 F = ∅ := rfl

/-- First block `E_1(F) = initialSchreierBlock F`. -/
theorem schreierBlock_one (F : Finset ℕ) : schreierBlock 1 F = initialSchreierBlock F := rfl

/-- Greedy block of `∅` is `∅` for all `i`. -/
@[simp, grind =]
theorem schreierBlock_empty (i : ℕ) : schreierBlock i ∅ = ∅ := by cases i <;> simp [schreierBlock]

/-- `schreierRemainder` is antitone in the step index. -/
theorem schreierRemainder_anti {i j : ℕ} (hij : i ≤ j) (F : Finset ℕ) :
    schreierRemainder j F ⊆ schreierRemainder i F := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact sdiff_subset.trans ih

/-- Every remainder `R_k(F)` is a subset of `F`. -/
theorem schreierRemainder_subset (k : ℕ) (F : Finset ℕ) : schreierRemainder k F ⊆ F :=
  schreierRemainder_anti (Nat.zero_le k) F

/-- Every greedy block `E_i(F)` is a subset of `F`. -/
theorem schreierBlock_subset (i : ℕ) (F : Finset ℕ) : schreierBlock i F ⊆ F := by
  cases i with
  | zero => exact empty_subset F
  | succ k => exact (initialSchreierBlock_subset _).trans (schreierRemainder_subset k F)

/-- Semigroup identity `R_{a + b}(F) = R_b(R_a(F))`. -/
theorem schreierRemainder_add (a b : ℕ) (F : Finset ℕ) :
    schreierRemainder (a + b) F = schreierRemainder b (schreierRemainder a F) := by
  induction b with
  | zero => rfl
  | succ _ ih => simp only [Nat.add_succ, schreierRemainder_succ, ih]

/-- Shift identity `E_{a + i}(F) = E_i(R_a(F))` for `1 ≤ i`. -/
theorem schreierBlock_add {i : ℕ} (hi : 1 ≤ i) (a : ℕ) (F : Finset ℕ) :
    schreierBlock (a + i) F = schreierBlock i (schreierRemainder a F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show a + (k + 1) = (a + k) + 1 by omega]
  simp only [schreierBlock, schreierRemainder_add]

/-- `E_{k+1}(F) = ∅` if and only if `R_k(F) = ∅`. -/
@[simp, grind =]
theorem schreierBlock_succ_eq_empty_iff (k : ℕ) (F : Finset ℕ) :
    schreierBlock (k + 1) F = ∅ ↔ schreierRemainder k F = ∅ :=
  initialSchreierBlock_eq_empty_iff

private lemma isSuccessivePair_schreierBlock_schreierRemainder {i : ℕ} (hi : 1 ≤ i)
    (F : Finset ℕ) : IsSuccessivePair (schreierBlock i F) (schreierRemainder i F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact isSuccessivePair_initialSchreierBlock_sdiff (schreierRemainder k F)

private lemma isSuccessivePair_schreierBlock_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (F : Finset ℕ) : IsSuccessivePair (schreierBlock i F) (schreierBlock j F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hij)
  exact (isSuccessivePair_schreierBlock_schreierRemainder hi F).mono_right
    ((initialSchreierBlock_subset _).trans (schreierRemainder_anti (by omega) F))

/-- The tuple `(E_1(F), ..., E_k(F))` is always a successive family. -/
theorem isSuccessiveFamily_schreierBlock (k : ℕ) (F : Finset ℕ) :
    IsSuccessiveFamily k (fun j : Fin k ↦ schreierBlock ((j : ℕ) + 1) F) :=
  isSuccessiveFamily_iff.mpr fun _ _ hij ↦
    isSuccessivePair_schreierBlock_of_lt (by omega) (Nat.add_lt_add_right hij 1) F

/-- `⋃_{i=1}^k E_i(F)` and `R_k(F)` are disjoint. -/
theorem disjoint_biUnion_schreierBlock_remainder (k : ℕ) (F : Finset ℕ) :
    Disjoint ((Icc 1 k).biUnion fun i ↦ schreierBlock i F) (schreierRemainder k F) :=
  disjoint_left.mpr fun _ hxU hxR ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    exact disjoint_left.mp (((isSuccessivePair_schreierBlock_schreierRemainder hi1 F).mono_right
      (schreierRemainder_anti hik F)).disjoint) hxi hxR

/-- Partition `F = (⋃_{i=1}^k E_i(F)) ∪ R_k(F)`. -/
theorem biUnion_schreierBlock_union_schreierRemainder (k : ℕ) (F : Finset ℕ) :
    ((Icc 1 k).biUnion fun i ↦ schreierBlock i F) ∪ schreierRemainder k F = F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hpart : schreierBlock (k + 1) F ∪ schreierRemainder (k + 1) F = schreierRemainder k F :=
      union_sdiff_of_subset (initialSchreierBlock_subset _)
    rw [hIcc, biUnion_insert, union_comm (schreierBlock (k + 1) F), union_assoc, hpart, ih]

/-- Expresses `R_k(F)` as `F \ ⋃_{i=1}^k E_i(F)`. -/
theorem schreierRemainder_eq_sdiff_biUnion (k : ℕ) (F : Finset ℕ) :
    schreierRemainder k F = F \ (Icc 1 k).biUnion fun i ↦ schreierBlock i F := by
  have hunion := biUnion_schreierBlock_union_schreierRemainder k F
  have hdisj := disjoint_biUnion_schreierBlock_remainder k F
  ext x; simp only [mem_sdiff]
  refine ⟨fun hxR ↦ ⟨by rw [← hunion]; exact mem_union_right _ hxR, disjoint_right.mp hdisj hxR⟩,
    fun ⟨hxF, hxnot⟩ ↦ ?_⟩
  rw [← hunion] at hxF; exact (mem_union.mp hxF).resolve_left hxnot

/-- Recursive formula `E_{k+1}(F) = E_1(F \ ⋃_{i=1}^k E_i(F))`. -/
theorem schreierBlock_succ (k : ℕ) (F : Finset ℕ) :
    schreierBlock (k + 1) F =
      initialSchreierBlock (F \ (Icc 1 k).biUnion fun i ↦ schreierBlock i F) := by
  rw [← schreierRemainder_eq_sdiff_biUnion]; rfl

/-- For `F ⊆ ℕ⁺`, every non-empty greedy block `E_i(F)` is a Schreier set. -/
theorem isSchreier_schreierBlock_of_nonempty {i : ℕ} {F : Finset ℕ} (hpos : ∀ x ∈ F, 1 ≤ x)
    (hne : (schreierBlock i F).Nonempty) : IsSchreier (schreierBlock i F) := by
  rcases i with _ | k
  · exact absurd hne not_nonempty_empty
  · let R := schreierRemainder k F
    have hR : R.Nonempty := nonempty_iff_ne_empty.mpr fun hR0 ↦
      hne.ne_empty ((schreierBlock_succ_eq_empty_iff k F).mpr hR0)
    have hRpos : 1 ≤ R.min' hR := hpos _ (schreierRemainder_subset k F (min'_mem R hR))
    rcases le_or_gt (R.min' hR) R.card with hle | hlt
    · exact (isMaxSchreier_initialSchreierBlock_of_min'_le_card hR hRpos hle).1.isSchreier
    · change IsSchreier (initialSchreierBlock R)
      rw [initialSchreierBlock_eq_self_of_card_lt_min' hR hlt]
      exact (isSchreier_iff_card_le_min' hR).mpr hlt.le

/-- Whenever `E_k(F)` is non-empty, every preceding block `E_i(F)` (`1 ≤ i ≤ k - 1`) is a maximal
Schreier set. -/
theorem isMaxSchreier_schreierBlock_of_nonempty {k : ℕ} {F : Finset ℕ}
    (hne : (schreierBlock k F).Nonempty) {i : ℕ} (hi : i ∈ Icc 1 (k - 1)) :
    IsMaxSchreier (schreierBlock i F) := by
  obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hrem_ne : (schreierRemainder (m + 1) F).Nonempty :=
    hne.mono ((initialSchreierBlock_subset _).trans (schreierRemainder_anti (by omega) F))
  refine isMaxSchreier_initialSchreierBlock_of_ne_self fun heq ↦ hrem_ne.ne_empty ?_
  rw [schreierRemainder_succ, heq, sdiff_self, bot_eq_empty]

/-- Remainder monotonicity: for `A ⊆ B ⊆ ℕ⁺`, `R_k(A) ⊆ R_k(B)` for every `k : ℕ`. -/
theorem schreierRemainder_mono {A B : Finset ℕ} (hBpos : ∀ x ∈ B, 1 ≤ x) (hAB : A ⊆ B) (k : ℕ) :
    schreierRemainder k A ⊆ schreierRemainder k B := by
  have step1 : ∀ {X Y : Finset ℕ}, (∀ x ∈ Y, 1 ≤ x) → X ⊆ Y →
      schreierRemainder 1 X ⊆ schreierRemainder 1 Y := by
    intro X Y hYpos hXY y hy
    change y ∈ X \ initialSchreierBlock X at hy
    obtain ⟨hyX, hy_not⟩ := mem_sdiff.mp hy
    have hMX := isMaxSchreier_initialSchreierBlock_of_ne_self fun heq ↦ hy_not (heq ▸ hyX)
    have hX : X.Nonempty := ⟨y, hyX⟩
    have hY : Y.Nonempty := hX.mono hXY
    have hYmin_pos : 1 ≤ Y.min' hY := hYpos _ (min'_mem Y hY)
    have hcard_EX : (initialSchreierBlock X).card = X.min' hX :=
      hMX.card_eq_min'.trans ((isInitialSegment_initialSchreierBlock X).min'_eq hMX.nonempty)
    have hmin_le : Y.min' hY ≤ X.min' hX := min'_le Y _ (hXY (min'_mem X hX))
    have hY_le_card : Y.min' hY ≤ Y.card :=
      hmin_le.trans (hcard_EX ▸ card_le_card ((initialSchreierBlock_subset X).trans hXY))
    have hge : Y.min' hY ≤ (Y.filter (· < y)).card :=
      hmin_le.trans <| hcard_EX ▸ card_le_card fun z hz ↦
        mem_filter.mpr ⟨hXY (initialSchreierBlock_subset X hz),
          isSuccessivePair_def.mp (isSuccessivePair_initialSchreierBlock_sdiff X) z hz y hy⟩
    change y ∈ Y \ initialSchreierBlock Y
    refine mem_sdiff.mpr ⟨hXY hyX, ?_⟩
    simp only [initialSchreierBlock, hY, hYmin_pos, hY_le_card, and_self, ↓reduceDIte, ↓reduceIte,
      mem_filter]
    exact fun h ↦ absurd h.2 (not_lt.mpr hge)
  induction k with
  | zero => exact hAB
  | succ k ih =>
    rw [schreierRemainder_add k 1 A, schreierRemainder_add k 1 B]
    exact step1 (fun x hx ↦ hBpos x (schreierRemainder_subset k B hx)) ih

/-- Single-step suffix stability of `initialSchreierBlock` when `A ⊆ ℕ⁺` has `min A ≤ |A|` and
`A < G`. -/
theorem initialSchreierBlock_union_of_isSuccessivePair {A G : Finset ℕ} (hApos : ∀ x ∈ A, 1 ≤ x)
    (hA : A.Nonempty) (hle : A.min' hA ≤ A.card) (hAG : IsSuccessivePair A G) :
    initialSchreierBlock (A ∪ G) = initialSchreierBlock A := by
  refine initialSchreierBlock_eq_of_isInitialSegment_of_isMaxSchreier
    ⟨(initialSchreierBlock_subset A).trans subset_union_left, ?_⟩
    (isMaxSchreier_initialSchreierBlock_of_min'_le_card hA (hApos _ (min'_mem A hA)) hle).1
  rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint
    (hAG.mono_left (initialSchreierBlock_subset A)).disjoint.symm, isSuccessivePair_union_right]
  exact ⟨isSuccessivePair_initialSchreierBlock_sdiff A,
    hAG.mono_left (initialSchreierBlock_subset A)⟩

/-- Single-step suffix stability of `schreierRemainder 1` when `A ⊆ ℕ⁺` has `min A ≤ |A|` and
`A < G`. -/
theorem schreierRemainder_one_union_of_isSuccessivePair {A G : Finset ℕ} (hApos : ∀ x ∈ A, 1 ≤ x)
    (hA : A.Nonempty) (hle : A.min' hA ≤ A.card) (hAG : IsSuccessivePair A G) :
    schreierRemainder 1 (A ∪ G) = schreierRemainder 1 A ∪ G := by
  change (A ∪ G) \ initialSchreierBlock (A ∪ G) = (A \ initialSchreierBlock A) ∪ G
  rw [initialSchreierBlock_union_of_isSuccessivePair hApos hA hle hAG, union_sdiff_distrib,
    sdiff_eq_self_of_disjoint (hAG.mono_left (initialSchreierBlock_subset A)).disjoint.symm]

private lemma greedy_of_isSuccessiveFamily_of_isMaxSchreier {k : ℕ} {M : Fin k → Finset ℕ}
    {H G : Finset ℕ} (hsucc : IsSuccessiveFamily k M) (hmax : ∀ i, IsMaxSchreier (M i))
    (hU : univ.biUnion M = H) (hHG : IsSuccessivePair H G) :
    (∀ i : Fin k, schreierBlock ((i : ℕ) + 1) (H ∪ G) = M i) ∧
      schreierRemainder k (H ∪ G) = G := by
  induction k generalizing H with
  | zero =>
    obtain rfl : H = ∅ := by simpa using hU.symm
    exact ⟨fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    let M' : Fin k → Finset ℕ := fun j ↦ M j.succ
    let H' := univ.biUnion M'
    have hH_split : H = M 0 ∪ H' := by
      rw [← hU]; ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union, M', H']
      refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
      rintro ⟨⟨_ | j, hi⟩, hxi⟩
      · exact Or.inl hxi
      · exact Or.inr ⟨⟨j, by omega⟩, hxi⟩
    have hM0_H' : IsSuccessivePair (M 0) H' := isSuccessivePair_def.mpr fun x hx y hy ↦ by
      obtain ⟨j, _, hyj⟩ := mem_biUnion.mp hy
      exact isSuccessivePair_def.mp (isSuccessiveFamily_iff.mp hsucc (Fin.succ_pos j)) x hx y hyj
    have hM0_G : IsSuccessivePair (M 0) G :=
      hHG.mono_left (by rw [hH_split]; exact subset_union_left)
    have hH'_G : IsSuccessivePair H' G :=
      hHG.mono_left (by rw [hH_split]; exact subset_union_right)
    have hM0_rest : IsSuccessivePair (M 0) (H' ∪ G) :=
      isSuccessivePair_union_right.mpr ⟨hM0_H', hM0_G⟩
    have hunion_eq : H ∪ G = M 0 ∪ (H' ∪ G) := by rw [hH_split, union_assoc]
    have hsdiff_M0 : (H ∪ G) \ M 0 = H' ∪ G := by
      rw [hunion_eq, union_sdiff_distrib, sdiff_self, bot_eq_empty, empty_union,
        sdiff_eq_self_of_disjoint hM0_rest.disjoint.symm]
    have hE1 : initialSchreierBlock (H ∪ G) = M 0 :=
      initialSchreierBlock_eq_of_isInitialSegment_of_isMaxSchreier
        ⟨by rw [hunion_eq]; exact subset_union_left, by rw [hsdiff_M0]; exact hM0_rest⟩ (hmax 0)
    have hR1 : schreierRemainder 1 (H ∪ G) = H' ∪ G := by
      change (H ∪ G) \ initialSchreierBlock (H ∪ G) = H' ∪ G; rw [hE1, hsdiff_M0]
    have hsucc' : IsSuccessiveFamily k M' := isSuccessiveFamily_iff.mpr fun _ _ hij ↦
      isSuccessiveFamily_iff.mp hsucc (Fin.succ_lt_succ_iff.mpr hij)
    obtain ⟨hblocks, hrem⟩ := ih hsucc' (fun j ↦ hmax j.succ) rfl hH'_G
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, hi⟩
      · exact hE1
      · rw [show j + 1 + 1 = 1 + (j + 1) by omega, schreierBlock_add (by omega) 1 (H ∪ G), hR1]
        exact hblocks ⟨j, by omega⟩
    · rw [show k + 1 = 1 + k by omega, schreierRemainder_add 1 k (H ∪ G), hR1, hrem]

/-- Iterated suffix stability: if `H` is a maximal `k`-Schreier set and `H < G`, then
`R_k(H ∪ G) = G`. -/
theorem schreierRemainder_union_of_isMaxKSchreier {k : ℕ} {H G : Finset ℕ}
    (hH : IsMaxKSchreier k H) (hHG : IsSuccessivePair H G) :
    schreierRemainder k (H ∪ G) = G := by
  obtain ⟨M, hsucc, hmax, hU⟩ := hH
  exact (greedy_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU hHG).2

/-- Iterated suffix stability for blocks: if `H` is a maximal `k`-Schreier set and `H < G`, then
`E_i(H ∪ G) = E_i(H)` for every `1 ≤ i ≤ k`. -/
theorem schreierBlock_union_of_isMaxKSchreier_le {i k : ℕ} {H G : Finset ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) (hH : IsMaxKSchreier k H) (hHG : IsSuccessivePair H G) :
    schreierBlock i (H ∪ G) = schreierBlock i H := by
  obtain ⟨M, hsucc, hmax, hU⟩ := hH
  let idx : Fin k := ⟨i - 1, by omega⟩
  have h1 := (greedy_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU hHG).1 idx
  have h2 := (greedy_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU
    (isSuccessivePair_empty_right H)).1 idx
  rw [union_empty] at h2
  rw [← (show (idx : ℕ) + 1 = i by dsimp [idx]; omega), h1, h2]

end GreedyDecomposition

/-! ### 3. Greedy exchange, computable characterization, and dyadic threshold -/

section ExchangeAndCharacterization

/-- **Greedy Single-Step Exchange Lemma**: if `F ∈ (m + 1)𝒮`, then `F \ E_1(F) ∈ m𝒮`. -/
theorem IsKSchreier.sdiff_initialSchreierBlock {m : ℕ} {F : Finset ℕ}
    (hF : IsKSchreier (m + 1) F) : IsKSchreier m (F \ initialSchreierBlock F) := by
  have hposF : ∀ x ∈ F, 1 ≤ x := fun _ hx ↦ hF.one_le_of_mem hx
  by_cases hFne : F.Nonempty
  · rcases lt_or_ge F.card (F.min' hFne) with hlt | hle
    · rw [initialSchreierBlock_eq_self_of_card_lt_min' hFne hlt, sdiff_self, bot_eq_empty]
      exact isKSchreier_empty m
    · obtain ⟨r, S, hrm, hS, hU⟩ := hF
      have hmin_mem : F.min' hFne ∈ univ.biUnion S := by rw [hU]; exact min'_mem F hFne
      obtain ⟨j₀, _, hj₀_mem⟩ := mem_biUnion.mp hmin_mem
      rcases r with _ | p
      · exact j₀.elim0
      · let σ : Fin (p + 1) ≃ Fin (p + 1) := Equiv.swap j₀ (Fin.last p)
        let A : Fin p → Finset ℕ := fun j ↦ S (σ j.castSucc)
        let B : Finset ℕ := S (σ (Fin.last p))
        have hB_eq : B = S j₀ := by simp [B, σ]
        have hA_S : ∀ j, IsSchreier (A j) := fun _ ↦ hS _
        have hF_union : univ.biUnion A ∪ B = F := by
          rw [← biUnion_fin_succ (fun i ↦ S (σ i)), ← hU]
          ext x; simp only [mem_biUnion, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨k', hk'⟩ ↦ ⟨σ.symm k', by simpa using hk'⟩⟩
        let E₁ := initialSchreierBlock F
        have hE₁ : IsMaxSchreier E₁ ∧ E₁.card = F.min' hFne :=
          isMaxSchreier_initialSchreierBlock_of_min'_le_card hFne (hposF _ (min'_mem F hFne)) hle
        have hB_card : B.card ≤ E₁.card := by
          rw [hE₁.2, hB_eq]; exact (hS j₀).card_le_of_mem hj₀_mem
        have hdef : (B \ E₁).card ≤ (E₁ \ B).card := by
          have h1 := card_sdiff_add_card_inter B E₁
          have h2 := card_sdiff_add_card_inter E₁ B; rw [inter_comm] at h2; omega
        obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
          (show Fintype.card ↥(B \ E₁) ≤ Fintype.card ↥(E₁ \ B) by
            simpa only [Fintype.card_coe] using hdef)
        have hEB_mem : ∀ z : ↥(E₁ \ B), ∃ j : Fin p, (z : ℕ) ∈ A j := fun z ↦ by
          obtain ⟨hzE, hzB⟩ := mem_sdiff.mp z.2
          have hzF : (z : ℕ) ∈ univ.biUnion A ∪ B := by
            rw [hF_union]; exact initialSchreierBlock_subset F hzE
          simpa [mem_biUnion] using (mem_union.mp hzF).resolve_right hzB
        let τ : ↥(E₁ \ B) → Fin p := fun z ↦ Classical.choose (hEB_mem z)
        have hτ : ∀ z : ↥(E₁ \ B), (z : ℕ) ∈ A (τ z) := fun z ↦ Classical.choose_spec (hEB_mem z)
        let U : Fin p → Finset ℕ := fun j ↦
          ((B \ E₁).attach.filter fun u ↦ τ (ι u) = j).image Subtype.val
        let S' : Fin p → Finset ℕ := fun j ↦ (A j \ E₁) ∪ U j
        have hU_card : ∀ j : Fin p, (U j).card ≤ (A j ∩ E₁).card := fun j ↦ by
          rw [show (U j).card = ((B \ E₁).attach.filter fun u ↦ τ (ι u) = j).card from
            card_image_of_injOn fun _ _ _ _ h ↦ Subtype.ext h]
          refine card_le_card_of_injOn (fun u ↦ (ι u : ℕ)) (fun u hu ↦ ?_)
            fun _ _ _ _ h ↦ ι.injective (Subtype.ext h)
          exact mem_coe.mpr (mem_inter.mpr ⟨(mem_filter.mp hu).2 ▸ hτ (ι u),
            (mem_sdiff.mp (ι u).2).1⟩)
        have hS'_union : univ.biUnion S' = F \ E₁ := by
          have hU_all : univ.biUnion U = B \ E₁ := by
            ext x; simp only [mem_biUnion, mem_univ, true_and, U, mem_image, mem_filter]
            exact ⟨fun ⟨_, ⟨u, _, hux⟩⟩ ↦ hux ▸ u.2,
              fun hx ↦ ⟨τ (ι ⟨x, hx⟩), ⟨⟨x, hx⟩, ⟨mem_attach _ _, rfl⟩, rfl⟩⟩⟩
          ext x; simp only [S', mem_biUnion, mem_univ, true_and, mem_union]
          rw [exists_or, show (∃ i, x ∈ U i) ↔ x ∈ B \ E₁ by
            simpa [mem_biUnion] using Finset.ext_iff.mp hU_all x, ← hF_union]
          simp [mem_sdiff, mem_union, mem_biUnion, or_and_right, exists_and_right]
        rw [← hS'_union]
        refine isKSchreier_biUnion_of_card_le (by simp; omega) fun j _ hj_ne ↦ ?_
        have hcard_j : (S' j).card ≤ (A j).min' (hA_S j).nonempty := by
          have h1 : (S' j).card ≤ (A j \ E₁).card + (U j).card := card_union_le (A j \ E₁) (U j)
          have h2 := hU_card j; have h3 := card_sdiff_add_card_inter (A j) E₁
          have h4 := (hA_S j).card_le_min'; omega
        refine isSchreier_iff_forall.mpr ⟨hj_ne, fun y hy ↦ ?_⟩
        by_cases hinter : (A j ∩ E₁).Nonempty
        · obtain ⟨z, hz⟩ := hinter
          obtain ⟨hzA, hzE⟩ := mem_inter.mp hz
          have hyR : y ∈ F \ E₁ := by rw [← hS'_union]; exact mem_biUnion.mpr ⟨j, mem_univ j, hy⟩
          have hzy :=
            isSuccessivePair_def.mp (isSuccessivePair_initialSchreierBlock_sdiff F) z hzE y hyR
          exact hcard_j.trans ((min'_le (A j) z hzA).trans hzy.le)
        · have hU0 : (U j).card = 0 := by
            have := hU_card j; rw [not_nonempty_iff_eq_empty.mp hinter, card_empty] at this; omega
          have hyA : y ∈ A j := (mem_union.mp hy).elim (fun h ↦ (mem_sdiff.mp h).1) fun h ↦ by
            rw [card_eq_zero.mp hU0] at h; exact absurd h (notMem_empty y)
          exact hcard_j.trans (min'_le (A j) y hyA)
  · rw [not_nonempty_iff_eq_empty.mp hFne, initialSchreierBlock_empty, sdiff_empty]
    exact isKSchreier_empty m

/-- For `F ⊆ ℕ⁺`, `F ∈ k𝒮` if and only if `R_k(F) = ∅`. -/
theorem isKSchreier_iff_schreierRemainder_eq_empty {k : ℕ} {F : Finset ℕ}
    (hpos : ∀ x ∈ F, 1 ≤ x) : IsKSchreier k F ↔ schreierRemainder k F = ∅ := by
  constructor
  · intro hF
    induction k generalizing F with
    | zero => rw [isKSchreier_zero_iff.mp hF]; rfl
    | succ k ih =>
      rw [show k + 1 = 1 + k by omega, schreierRemainder_add 1 k F]
      exact ih (fun x hx ↦ hpos x (schreierRemainder_subset 1 F hx)) hF.sdiff_initialSchreierBlock
  · intro hrem
    have hpart := biUnion_schreierBlock_union_schreierRemainder k F
    rw [hrem, union_empty] at hpart; rw [← hpart]
    exact isKSchreier_biUnion_of_card_le (by rw [Nat.card_Icc]; omega) fun _ _ hne ↦
      isSchreier_schreierBlock_of_nonempty hpos hne

/-- For `F ⊆ ℕ⁺`, `F ∈ k𝒮` if and only if `E_{k+1}(F) = ∅`. -/
theorem isKSchreier_iff_schreierBlock_succ_eq_empty {k : ℕ} {F : Finset ℕ}
    (hpos : ∀ x ∈ F, 1 ≤ x) : IsKSchreier k F ↔ schreierBlock (k + 1) F = ∅ := by
  rw [schreierBlock_succ_eq_empty_iff, isKSchreier_iff_schreierRemainder_eq_empty hpos]

/-- Unconditional greedy characterization of `IsKSchreier k F` on arbitrary `F : Finset ℕ`. -/
theorem isKSchreier_iff {k : ℕ} {F : Finset ℕ} :
    IsKSchreier k F ↔ (∀ x ∈ F, 1 ≤ x) ∧ schreierRemainder k F = ∅ :=
  ⟨fun hF ↦ ⟨fun _ hx ↦ hF.one_le_of_mem hx,
    (isKSchreier_iff_schreierRemainder_eq_empty fun _ hx ↦ hF.one_le_of_mem hx).mp hF⟩,
    fun ⟨hpos, hrem⟩ ↦ (isKSchreier_iff_schreierRemainder_eq_empty hpos).mpr hrem⟩

/-- Computable decidability of `PaperLib.Finset.IsKSchreier k`. -/
instance instDecidablePredIsKSchreier (k : ℕ) : DecidablePred (IsKSchreier k) := fun F ↦
  decidable_of_iff ((∀ x ∈ F, 1 ≤ x) ∧ schreierRemainder k F = ∅) isKSchreier_iff.symm

/-- The maximum-element slice `(k𝒮)^n` of all `k`-Schreier sets with maximum element `n`. -/
def kSchreierMaxFinset (k n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun F ↦ IsKSchreier k F ∧ ∃ hF : F.Nonempty, F.max' hF = n

/-- Definitional unfolding of `PaperLib.Finset.kSchreierMaxFinset`. -/
theorem kSchreierMaxFinset_def (k n : ℕ) :
    kSchreierMaxFinset k n =
      (Icc 1 n).powerset.filter fun F ↦ IsKSchreier k F ∧ ∃ hF : F.Nonempty, F.max' hF = n := by
  rw [kSchreierMaxFinset]

/-- Membership characterization for `PaperLib.Finset.kSchreierMaxFinset`. -/
@[grind =]
theorem mem_kSchreierMaxFinset_iff {k n : ℕ} {F : Finset ℕ} :
    F ∈ kSchreierMaxFinset k n ↔ IsKSchreier k F ∧ ∃ hF : F.Nonempty, F.max' hF = n := by
  rw [kSchreierMaxFinset, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨hK, hF, hmax⟩ ↦
    ⟨fun x hx ↦ mem_Icc.mpr ⟨hK.one_le_of_mem hx, hmax ▸ le_max' F x hx⟩, hK, hF, hmax⟩⟩

/-- At `k = 0`, `(0𝒮)^n = ∅`. -/
@[simp]
theorem kSchreierMaxFinset_zero_left (n : ℕ) : kSchreierMaxFinset 0 n = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ h ↦ by
    obtain ⟨hK, hne, _⟩ := mem_kSchreierMaxFinset_iff.mp h
    exact hne.ne_empty (isKSchreier_zero_iff.mp hK)

/-- At `n = 0`, `(k𝒮)^0 = ∅`. -/
@[simp]
theorem kSchreierMaxFinset_zero_right (k : ℕ) : kSchreierMaxFinset k 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun F h ↦ by
    obtain ⟨hK, hne, hmax⟩ := mem_kSchreierMaxFinset_iff.mp h
    exact hK.zero_notMem (hmax ▸ max'_mem F hne)

/-- At `k = 1`, `(1𝒮)^n` coincides with `𝒮^n` (`schreierMaxFinset n`). -/
@[simp]
theorem kSchreierMaxFinset_one_left (n : ℕ) : kSchreierMaxFinset 1 n = schreierMaxFinset n := by
  ext F; simp only [mem_kSchreierMaxFinset_iff, mem_schreierMaxFinset_iff, isKSchreier_one_iff]
  exact ⟨fun ⟨h, hne, hmax⟩ ↦ ⟨h.resolve_left hne.ne_empty, hne, hmax⟩,
    fun ⟨hS, hne, hmax⟩ ↦ ⟨Or.inr hS, hne, hmax⟩⟩

/-- Hereditary property of `k𝒮`: every subset of a `k`-Schreier set is a `k`-Schreier set. -/
theorem IsKSchreier.subset {k : ℕ} {E F : Finset ℕ} (hF : IsKSchreier k F) (hEF : E ⊆ F) :
    IsKSchreier k E := by
  obtain ⟨hposF, hremF⟩ := isKSchreier_iff.mp hF
  refine isKSchreier_iff.mpr ⟨fun x hx ↦ hposF x (hEF hx), eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have hsub := schreierRemainder_mono hposF hEF k hx
  rw [hremF] at hsub; exact notMem_empty x hsub

/-- Spreading property of `k𝒮`: upward-shifting injections on `F` preserve `IsKSchreier k`. -/
theorem IsKSchreier.image_of_injOn_of_le {k : ℕ} {F : Finset ℕ} (hF : IsKSchreier k F)
    {f : ℕ → ℕ} (hinj : Set.InjOn f F) (hle : ∀ x ∈ F, x ≤ f x) :
    IsKSchreier k (F.image f) := by
  obtain ⟨m, S, hm, hS, rfl⟩ := hF
  refine ⟨m, fun j ↦ (S j).image f, hm, fun j ↦ ?_, ?_⟩
  · have hsub : S j ⊆ univ.biUnion S := subset_biUnion_of_mem S (mem_univ j)
    exact (hS j).image_of_injOn_of_le (hinj.mono hsub) fun x hx ↦ hle x (hsub hx)
  · ext y; simp only [mem_image, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, x, hx, hfy⟩ ↦ ⟨x, ⟨j, hx⟩, hfy⟩, fun ⟨x, ⟨j, hx⟩, hfy⟩ ↦ ⟨j, x, hx, hfy⟩⟩

/-- Uniqueness of successive maximal-Schreier decomposition: if `F = ⋃ᵢ M i` with `M` successive
and each `M i` maximal Schreier, then `M i = E_{i+1}(F)` for every `i : Fin k`. -/
theorem eq_schreierBlock_of_isSuccessiveFamily_of_isMaxSchreier {k : ℕ} {M : Fin k → Finset ℕ}
    {F : Finset ℕ} (hsucc : IsSuccessiveFamily k M) (hmax : ∀ i, IsMaxSchreier (M i))
    (hU : univ.biUnion M = F) (i : Fin k) :
    M i = schreierBlock ((i : ℕ) + 1) F := by
  have h := (greedy_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU
    (isSuccessivePair_empty_right F)).1 i
  simpa using h.symm

/-- Uniqueness in successive prefix-suffix decompositions `H₁ ∪ M₁ = H₂ ∪ M₂` when `H₁` and `H₂`
are maximal `k`-Schreier sets preceding `M₁` and `M₂`. -/
theorem isMaxKSchreier_union_unique {k : ℕ} {H₁ M₁ H₂ M₂ : Finset ℕ}
    (hH₁ : IsMaxKSchreier k H₁) (hsucc₁ : IsSuccessivePair H₁ M₁)
    (hH₂ : IsMaxKSchreier k H₂) (hsucc₂ : IsSuccessivePair H₂ M₂)
    (heq : H₁ ∪ M₁ = H₂ ∪ M₂) : H₁ = H₂ ∧ M₁ = M₂ := by
  have hM_eq : M₁ = M₂ := by
    rw [← schreierRemainder_union_of_isMaxKSchreier hH₁ hsucc₁, heq,
      schreierRemainder_union_of_isMaxKSchreier hH₂ hsucc₂]
  refine ⟨?_, hM_eq⟩
  rw [← union_sdiff_cancel_right hsucc₁.disjoint, heq, hM_eq,
    union_sdiff_cancel_right hsucc₂.disjoint]

private lemma biUnion_fin_schreierBlock_eq_of_succ_empty {k : ℕ} {X : Finset ℕ}
    (hX : schreierBlock (k + 1) X = ∅) :
    (univ.biUnion fun j : Fin k ↦ schreierBlock ((j : ℕ) + 1) X) = X := by
  rw [biUnion_fin_eq_biUnion_Icc k (fun i ↦ schreierBlock i X)]
  have hpart := biUnion_schreierBlock_union_schreierRemainder k X
  rwa [(schreierBlock_succ_eq_empty_iff k X).mp hX, union_empty] at hpart

/-- Greedy characterization of maximal `k`-Schreier sets: `IsMaxKSchreier k F` holds iff
`E_1(F), ..., E_k(F)` are maximal Schreier sets and `E_{k+1}(F) = ∅`. -/
theorem isMaxKSchreier_iff_schreierBlock {k : ℕ} {F : Finset ℕ} :
    IsMaxKSchreier k F ↔
      (∀ i ∈ Icc 1 k, IsMaxSchreier (schreierBlock i F)) ∧ schreierBlock (k + 1) F = ∅ := by
  constructor
  · rintro ⟨M, hsucc, hmax, hU⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
      let idx : Fin k := ⟨i - 1, by omega⟩
      rw [← (show (idx : ℕ) + 1 = i by dsimp [idx]; omega),
        ← eq_schreierBlock_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU idx]
      exact hmax idx
    · rw [schreierBlock_succ_eq_empty_iff]
      simpa using (greedy_of_isSuccessiveFamily_of_isMaxSchreier hsucc hmax hU
        (isSuccessivePair_empty_right F)).2
  · rintro ⟨hall, hlast⟩
    exact ⟨fun j ↦ schreierBlock ((j : ℕ) + 1) F, isSuccessiveFamily_schreierBlock k F,
      fun j ↦ hall ((j : ℕ) + 1) (mem_Icc.mpr ⟨by omega, by omega⟩),
      biUnion_fin_schreierBlock_eq_of_succ_empty hlast⟩

/-- Computable decidability of `PaperLib.Finset.IsMaxKSchreier k`. -/
instance instDecidablePredIsMaxKSchreier (k : ℕ) : DecidablePred (IsMaxKSchreier k) := fun F ↦
  decidable_of_iff
    ((∀ i ∈ Icc 1 k, IsMaxSchreier (schreierBlock i F)) ∧ schreierBlock (k + 1) F = ∅)
    isMaxKSchreier_iff_schreierBlock.symm

/-- Proper-subset minimality: no proper subset `E ⊂ F` of a maximal `k`-Schreier set `F` is a
maximal `k`-Schreier set. -/
theorem IsMaxKSchreier.not_isMaxKSchreier_of_ssubset {k : ℕ} {E F : Finset ℕ}
    (hF : IsMaxKSchreier k F) (hEF : E ⊂ F) : ¬ IsMaxKSchreier k E := fun hE ↦ by
  obtain ⟨hallF, hlastF⟩ := isMaxKSchreier_iff_schreierBlock.mp hF
  obtain ⟨hallE, hlastE⟩ := isMaxKSchreier_iff_schreierBlock.mp hE
  have hle_block : ∀ j : Fin k,
      (schreierBlock ((j : ℕ) + 1) F).card ≤ (schreierBlock ((j : ℕ) + 1) E).card := fun j ↦ by
    have hj_mem : (j : ℕ) + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
    have hME := hallE _ hj_mem; have hMF := hallF _ hj_mem
    have hRE_ne := hME.nonempty.mono (initialSchreierBlock_subset _)
    have hRF_ne := hMF.nonempty.mono (initialSchreierBlock_subset _)
    have hsub_R := schreierRemainder_mono (fun _ hx ↦ hF.one_le_of_mem hx) hEF.subset j
    rw [hME.card_eq_min'.trans ((isInitialSegment_initialSchreierBlock _).min'_eq hME.nonempty),
      hMF.card_eq_min'.trans ((isInitialSegment_initialSchreierBlock _).min'_eq hMF.nonempty)]
    exact min'_le _ _ (hsub_R (min'_mem _ hRE_ne))
  have hcard : ∀ X : Finset ℕ, schreierBlock (k + 1) X = ∅ →
      X.card = ∑ j : Fin k, (schreierBlock ((j : ℕ) + 1) X).card := fun X hX ↦ by
    have hc := card_biUnion_of_isSuccessiveFamily (isSuccessiveFamily_schreierBlock k X) univ
    rwa [biUnion_fin_schreierBlock_eq_of_succ_empty hX] at hc
  have hsum_le : ∀ s : Finset (Fin k),
      ∑ j ∈ s, (schreierBlock ((j : ℕ) + 1) F).card ≤
        ∑ j ∈ s, (schreierBlock ((j : ℕ) + 1) E).card := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [sum_cons, sum_cons]; exact Nat.add_le_add (hle_block a) ih
  have hF_le_E : F.card ≤ E.card := by
    rw [hcard F hlastF, hcard E hlastE]; exact hsum_le univ
  exact not_lt_of_ge hF_le_E (card_lt_card hEF)

private lemma isMaxSchreier_dyadic (j : ℕ) : IsMaxSchreier (Icc (2 ^ j) (2 ^ (j + 1) - 1)) := by
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have hle : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by rw [Nat.pow_succ]; omega
  have hne : (Icc (2 ^ j) (2 ^ (j + 1) - 1)).Nonempty := nonempty_Icc.mpr hle
  refine (isMaxSchreier_iff_card_eq_min' hne).mpr ?_
  have hmin : (Icc (2 ^ j) (2 ^ (j + 1) - 1)).min' hne = 2 ^ j :=
    le_antisymm (min'_le _ _ (mem_Icc.mpr ⟨le_rfl, hle⟩))
      (le_min' _ _ _ fun _ hx ↦ (mem_Icc.mp hx).1)
  rw [hmin, Nat.card_Icc, Nat.pow_succ]; omega

private lemma dyadic_biUnion_eq (k : ℕ) :
    (univ.biUnion fun j : Fin k ↦ Icc (2 ^ (j : ℕ)) (2 ^ ((j : ℕ) + 1) - 1)) =
      Icc 1 (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [biUnion_fin_succ, Fin.val_last]
    have hcongr : (univ.biUnion fun i : Fin k ↦
        Icc (2 ^ ((i.castSucc : Fin (k + 1)) : ℕ))
          (2 ^ (((i.castSucc : Fin (k + 1)) : ℕ) + 1) - 1)) = Icc 1 (2 ^ k - 1) := ih
    rw [hcongr]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    ext x; simp only [mem_union, mem_Icc]; omega

private lemma isSuccessiveFamily_dyadic (k : ℕ) :
    IsSuccessiveFamily k fun j : Fin k ↦ Icc (2 ^ (j : ℕ)) (2 ^ ((j : ℕ) + 1) - 1) :=
  isSuccessiveFamily_iff.mpr fun i j hij ↦ isSuccessivePair_def.mpr fun x hx y hy ↦ by
    have hx_hi := (mem_Icc.mp hx).2; have hy_lo := (mem_Icc.mp hy).1
    have hpow_le : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hij)
    have hpos : 1 ≤ 2 ^ ((i : ℕ) + 1) := Nat.one_le_pow _ 2 (by omega)
    omega

/-- The dyadic interval `Icc 1 (2 ^ k - 1)` is a maximal `k`-Schreier set. -/
theorem isMaxKSchreier_Icc_two_pow_sub_one (k : ℕ) : IsMaxKSchreier k (Icc 1 (2 ^ k - 1)) :=
  ⟨fun j ↦ Icc (2 ^ (j : ℕ)) (2 ^ ((j : ℕ) + 1) - 1),
    isSuccessiveFamily_dyadic k, fun j ↦ isMaxSchreier_dyadic j, dyadic_biUnion_eq k⟩

/-- The dyadic interval `Icc 1 (2 ^ k - 1)` belongs to `k𝒮`. -/
theorem isKSchreier_Icc_two_pow_sub_one (k : ℕ) : IsKSchreier k (Icc 1 (2 ^ k - 1)) :=
  (isMaxKSchreier_Icc_two_pow_sub_one k).isKSchreier

/-- Explicit evaluation of the `i`-th greedy block (`1 ≤ i ≤ k`) of `Icc 1 (2 ^ k - 1)`. -/
theorem schreierBlock_Icc_two_pow_sub_one {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    schreierBlock i (Icc 1 (2 ^ k - 1)) = Icc (2 ^ (i - 1)) (2 ^ i - 1) := by
  let idx : Fin k := ⟨i - 1, by omega⟩
  have h := eq_schreierBlock_of_isSuccessiveFamily_of_isMaxSchreier
    (isSuccessiveFamily_dyadic k) (fun j ↦ isMaxSchreier_dyadic j) (dyadic_biUnion_eq k) idx
  simpa [idx, show i - 1 + 1 = i by omega] using h.symm

/-- Dyadic upper obstruction: the interval `Icc 1 (2 ^ k)` does not belong to `k𝒮`. -/
theorem not_isKSchreier_Icc_two_pow (k : ℕ) : ¬ IsKSchreier k (Icc 1 (2 ^ k)) := fun hK ↦ by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hunion : Icc 1 (2 ^ k) = Icc 1 (2 ^ k - 1) ∪ {2 ^ k} := by
    ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
  have hsucc : IsSuccessivePair (Icc 1 (2 ^ k - 1)) {2 ^ k} :=
    isSuccessivePair_singleton_right.mpr fun _ hx ↦ by have := (mem_Icc.mp hx).2; omega
  have hrem :=
    schreierRemainder_union_of_isMaxKSchreier (isMaxKSchreier_Icc_two_pow_sub_one k) hsucc
  rw [← hunion, (isKSchreier_iff.mp hK).2] at hrem
  exact singleton_ne_empty (2 ^ k) hrem.symm

end ExchangeAndCharacterization

/-! ### 4. Right-extension capacity (`schreierDefect`) and `(H, E)` decomposition -/

section DefectAndDecomposition

/-- If `H` is a maximal `(k - 1)`-Schreier set (`1 ≤ k`), `E` is a Schreier set, and `H < E`, then
`H ∪ E ∈ k𝒮`. -/
theorem isKSchreier_union_of_isMaxKSchreier {k : ℕ} (hk : 1 ≤ k) {H E : Finset ℕ}
    (hH : IsMaxKSchreier (k - 1) H) (hE : IsSchreier E) : IsKSchreier k (H ∪ E) :=
  (show k - 1 + 1 = k by omega) ▸ hH.isKSchreier.union (hE.isKSchreier le_rfl)

/-- Under `1 ≤ k`, `IsMaxKSchreier (k - 1) H`, `IsSchreier E`, and `H < E`, the `k`-th greedy block
of `H ∪ E` is `E`. -/
theorem schreierBlock_last_union_of_isMaxKSchreier {k : ℕ} (hk : 1 ≤ k) {H E : Finset ℕ}
    (hH : IsMaxKSchreier (k - 1) H) (hE : IsSchreier E) (hHE : IsSuccessivePair H E) :
    schreierBlock k (H ∪ E) = E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel] at hH
  change initialSchreierBlock (schreierRemainder m (H ∪ E)) = E
  rw [schreierRemainder_union_of_isMaxKSchreier hH hHE]
  exact initialSchreierBlock_eq_self_of_isSchreier hE

/-- Under `IsMaxKSchreier (k - 1) H` and `H < E`, the union of the first `k - 1` greedy blocks of
`H ∪ E` recovers `H`. -/
theorem biUnion_schreierBlock_union_of_isMaxKSchreier {k : ℕ} {H E : Finset ℕ}
    (hH : IsMaxKSchreier (k - 1) H) (hHE : IsSuccessivePair H E) :
    ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i (H ∪ E)) = H := by
  rw [show ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i (H ∪ E)) =
      (Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i H from
    biUnion_congr rfl fun i hi ↦
      schreierBlock_union_of_isMaxKSchreier_le (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hH hHE]
  simpa [(isKSchreier_iff.mp hH.isKSchreier).2] using
    biUnion_schreierBlock_union_schreierRemainder (k - 1) H

/-- Canonical `(H, E)` decomposition of any `F ∈ k𝒮` (`1 ≤ k`) having `E_k(F) ≠ ∅`: `F` splits
uniquely as `H ∪ E` with `IsMaxKSchreier (k - 1) H`, `IsSchreier E`, and `H < E`, given by
`H = ⋃_{i=1}^{k-1} E_i(F)` and `E = E_k(F)`. -/
theorem exists_unique_isMaxKSchreier_union_of_nonempty_schreierBlock {k : ℕ} (hk : 1 ≤ k)
    {F : Finset ℕ} (hF : IsKSchreier k F) (hne : (schreierBlock k F).Nonempty) :
    (IsMaxKSchreier (k - 1) ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F) ∧
      IsSchreier (schreierBlock k F) ∧
      IsSuccessivePair ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F) (schreierBlock k F) ∧
      ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F) ∪ schreierBlock k F = F) ∧
      ∀ H' E' : Finset ℕ,
        IsMaxKSchreier (k - 1) H' → IsSchreier E' → IsSuccessivePair H' E' → H' ∪ E' = F →
          H' = ((Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F) ∧ E' = schreierBlock k F := by
  let H := (Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F
  let E := schreierBlock k F
  have hH_max : IsMaxKSchreier (k - 1) H :=
    ⟨fun j ↦ schreierBlock ((j : ℕ) + 1) F, isSuccessiveFamily_schreierBlock (k - 1) F,
      fun _ ↦ isMaxSchreier_schreierBlock_of_nonempty hne (mem_Icc.mpr ⟨by omega, by omega⟩),
      biUnion_fin_eq_biUnion_Icc (k - 1) (fun i ↦ schreierBlock i F)⟩
  have hE_S : IsSchreier E :=
    isSchreier_schreierBlock_of_nonempty (fun _ hx ↦ hF.one_le_of_mem hx) hne
  have hHE : IsSuccessivePair H E := isSuccessivePair_def.mpr fun x hx y hy ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    exact isSuccessivePair_def.mp
      (isSuccessivePair_schreierBlock_of_lt hi1 (by omega) F) x hxi y hy
  have hU : H ∪ E = F := by
    have hpart := biUnion_schreierBlock_union_schreierRemainder k F
    rw [(isKSchreier_iff.mp hF).2, union_empty, show Icc 1 k = insert k (Icc 1 (k - 1)) by
      ext x; simp only [mem_Icc, mem_insert]; omega, biUnion_insert, union_comm] at hpart
    exact hpart
  refine ⟨⟨hH_max, hE_S, hHE, hU⟩, fun H' E' hH' hE' hHE' heq ↦ ⟨?_, ?_⟩⟩
  · rw [← biUnion_schreierBlock_union_of_isMaxKSchreier hH' hHE', heq]
  · rw [← schreierBlock_last_union_of_isMaxKSchreier hk hH' hE' hHE', heq]

/-- For `F ∈ k𝒮`, whenever `E_k(F)` is non-empty, `|E_k(F)| ≤ min E_k(F)`. -/
theorem card_schreierBlock_le_min' {k : ℕ} {F : Finset ℕ} (hF : IsKSchreier k F)
    (hne : (schreierBlock k F).Nonempty) :
    (schreierBlock k F).card ≤ (schreierBlock k F).min' hne :=
  (isSchreier_schreierBlock_of_nonempty (fun _ hx ↦ hF.one_le_of_mem hx) hne).card_le_min'

/-- The right-extension capacity (`k`-Schreier defect) `d_k(F) ∈ ℕ∞`: the supremum in `ℕ∞` of all
cardinalities `|G|` of finite sets `G ⊆ ℕ⁺` satisfying `F < G` and `F ∪ G ∈ k𝒮`. -/
noncomputable def schreierDefect (k : ℕ) (F : Finset ℕ) : ℕ∞ :=
  sSup { (d : ℕ∞) | ∃ G : Finset ℕ,
    (∀ y ∈ G, 1 ≤ y) ∧ IsSuccessivePair F G ∧ G.card = d ∧ IsKSchreier k (F ∪ G) }

/-- Definitional unfolding of `PaperLib.Finset.schreierDefect`. -/
theorem schreierDefect_def (k : ℕ) (F : Finset ℕ) :
    schreierDefect k F =
      sSup { (d : ℕ∞) | ∃ G : Finset ℕ,
        (∀ y ∈ G, 1 ≤ y) ∧ IsSuccessivePair F G ∧ G.card = d ∧ IsKSchreier k (F ∪ G) } := by
  rw [schreierDefect]

private lemma schreierDefect_eq_top_of_block_eq_empty {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ}
    (hF : IsKSchreier k F) (hemp : schreierBlock k F = ∅) : schreierDefect k F = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hFm : IsKSchreier m F :=
    (isKSchreier_iff_schreierBlock_succ_eq_empty fun _ hx ↦ hF.one_le_of_mem hx).mpr hemp
  rw [schreierDefect, sSup_eq_top]; intro b hb
  cases b with
  | top => exact absurd le_rfl hb.not_ge
  | coe d =>
    let M : ℕ := if hne : F.Nonempty then F.max' hne + 1 else 1
    have hM_pos : 1 ≤ M := by dsimp [M]; split_ifs <;> omega
    let G := Icc (M + (d + 1)) (M + 2 * (d + 1) - 1)
    have hG_card : G.card = d + 1 := by rw [Nat.card_Icc]; omega
    have hG_pos : ∀ y ∈ G, 1 ≤ y := fun y hy ↦ by have := (mem_Icc.mp hy).1; omega
    have hFG : IsSuccessivePair F G := isSuccessivePair_def.mpr fun x hx y hy ↦ by
      have hy_lo := (mem_Icc.mp hy).1; have hne : F.Nonempty := ⟨x, hx⟩
      have hle := le_max' F x hx; have hM_eq : M = F.max' hne + 1 := by simp [M, hne]
      omega
    have hG_S : IsSchreier G := isSchreier_iff_forall.mpr ⟨card_pos.mp (by omega), fun y hy ↦ by
      have hy_lo := (mem_Icc.mp hy).1; omega⟩
    exact ⟨((d + 1 : ℕ) : ℕ∞),
      ⟨G, hG_pos, hFG, congrArg Nat.cast hG_card, hFm.union (hG_S.isKSchreier le_rfl)⟩,
      Nat.cast_lt.mpr (Nat.lt_succ_self d)⟩

/-- Exact greedy formula for `schreierDefect k F` when `1 ≤ k`, `F ∈ k𝒮`, and `E_k(F) ≠ ∅`. -/
theorem schreierDefect_eq_of_nonempty {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ}
    (hF : IsKSchreier k F) (hne : (schreierBlock k F).Nonempty) :
    schreierDefect k F = (((schreierBlock k F).min' hne - (schreierBlock k F).card : ℕ) : ℕ∞) := by
  obtain ⟨⟨hH_max, hE_S, hHE, hU⟩, _⟩ :=
    exists_unique_isMaxKSchreier_union_of_nonempty_schreierBlock hk hF hne
  let H := (Icc 1 (k - 1)).biUnion fun i ↦ schreierBlock i F
  let E := schreierBlock k F
  let d₀ : ℕ := E.min' hne - E.card
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro _ ⟨G, hG_pos, hFG, rfl, hFUG⟩
    have hEG : IsSuccessivePair E G := hFG.mono_left (by rw [← hU]; exact subset_union_right)
    have hH_EG : IsSuccessivePair H (E ∪ G) :=
      isSuccessivePair_union_right.mpr ⟨hHE, hFG.mono_left (by rw [← hU]; exact subset_union_left)⟩
    have hrem : schreierRemainder (k - 1) (F ∪ G) = E ∪ G := by
      rw [← hU, union_assoc]; exact schreierRemainder_union_of_isMaxKSchreier hH_max hH_EG
    have hR1 : schreierRemainder 1 (E ∪ G) = ∅ := by
      rw [← hrem, ← schreierRemainder_add (k - 1) 1 (F ∪ G), show k - 1 + 1 = k by omega]
      exact (isKSchreier_iff.mp hFUG).2
    have hEUG_K1 : IsKSchreier 1 (E ∪ G) := (isKSchreier_iff_schreierRemainder_eq_empty
      fun x hx ↦ (mem_union.mp hx).elim (fun h ↦ hE_S.one_le_of_mem h) (hG_pos x)).mpr hR1
    have hEUG_S : IsSchreier (E ∪ G) :=
      (isKSchreier_one_iff.mp hEUG_K1).resolve_left (hne.mono subset_union_left).ne_empty
    have hcard_le : E.card + G.card ≤ E.min' hne := by
      rw [← card_union_of_disjoint hEG.disjoint]
      exact hEUG_S.card_le_of_mem (mem_union_left G (min'_mem E hne))
    exact Nat.cast_le.mpr (by dsimp only [E] at hcard_le; omega)
  · have hFne : F.Nonempty := hne.mono (schreierBlock_subset k F)
    let G₀ := Icc (F.max' hFne + 1) (F.max' hFne + d₀)
    have hG₀_pos : ∀ y ∈ G₀, 1 ≤ y := fun y hy ↦ by have := (mem_Icc.mp hy).1; omega
    have hFG₀ : IsSuccessivePair F G₀ := isSuccessivePair_def.mpr fun x hx y hy ↦ by
      have := le_max' F x hx; have := (mem_Icc.mp hy).1; omega
    have hG₀_card : G₀.card = d₀ := by rw [Nat.card_Icc]; omega
    have hEG₀ : IsSuccessivePair E G₀ := hFG₀.mono_left (schreierBlock_subset k F)
    have hEUG₀_S : IsSchreier (E ∪ G₀) := by
      refine isSchreier_iff_forall.mpr ⟨hne.mono subset_union_left, fun x hx ↦ ?_⟩
      have hcard_eq : (E ∪ G₀).card = E.min' hne := by
        rw [card_union_of_disjoint hEG₀.disjoint, hG₀_card]
        have := hE_S.card_le_min'; dsimp only [d₀, E] at *; omega
      rw [hcard_eq]
      rcases mem_union.mp hx with hxE | hxG
      · exact min'_le E x hxE
      · have := le_max' F _ (schreierBlock_subset k F (min'_mem E hne))
        have := (mem_Icc.mp hxG).1; omega
    exact ⟨G₀, hG₀_pos, hFG₀, congrArg Nat.cast hG₀_card, by
      rw [← hU, union_assoc]; exact isKSchreier_union_of_isMaxKSchreier hk hH_max hEUG₀_S⟩

/-- Finiteness criterion for `schreierDefect`: for `1 ≤ k` and `F ∈ k𝒮`, `d_k(F) < ⊤` iff
`E_k(F) ≠ ∅`. -/
theorem schreierDefect_lt_top_iff {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ} (hF : IsKSchreier k F) :
    schreierDefect k F < ⊤ ↔ (schreierBlock k F).Nonempty := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦
    hlt.ne (schreierDefect_eq_top_of_block_eq_empty hk hF (not_nonempty_iff_eq_empty.mp hnot)),
    fun hne ↦ ?_⟩
  rw [schreierDefect_eq_of_nonempty hk hF hne]; exact ENat.natCast_lt_top _

/-- Infinite-defect criterion: for `1 ≤ k` and `F ∈ k𝒮`, `d_k(F) = ⊤` iff `E_k(F) = ∅`. -/
theorem schreierDefect_eq_top_iff {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ} (hF : IsKSchreier k F) :
    schreierDefect k F = ⊤ ↔ schreierBlock k F = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← schreierDefect_lt_top_iff hk hF, lt_top_iff_ne_top, not_not]

/-- Membership criterion for infinite defect: for `1 ≤ k` and `F ∈ k𝒮`, `d_k(F) = ⊤` iff
`F ∈ (k - 1)𝒮`. -/
theorem schreierDefect_eq_top_iff_isKSchreier_pred {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ}
    (hF : IsKSchreier k F) : schreierDefect k F = ⊤ ↔ IsKSchreier (k - 1) F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [schreierDefect_eq_top_iff hk hF, Nat.add_sub_cancel,
    isKSchreier_iff_schreierBlock_succ_eq_empty fun _ hx ↦ hF.one_le_of_mem hx]

/-- Finite-value characterization: for `1 ≤ k`, `F ∈ k𝒮`, and `d : ℕ`, `d_k(F) = d` iff
`E_k(F) ≠ ∅` and `min E_k(F) - |E_k(F)| = d`. -/
theorem schreierDefect_eq_coe_iff {k d : ℕ} (hk : 1 ≤ k) {F : Finset ℕ} (hF : IsKSchreier k F) :
    schreierDefect k F = (d : ℕ∞) ↔
      ∃ hne : (schreierBlock k F).Nonempty,
        (schreierBlock k F).min' hne - (schreierBlock k F).card = d := by
  refine ⟨fun heq ↦ ?_, fun ⟨hne, hd⟩ ↦ by rw [schreierDefect_eq_of_nonempty hk hF hne, hd]⟩
  have hne := (schreierDefect_lt_top_iff hk hF).mp (heq ▸ ENat.natCast_lt_top d)
  rw [schreierDefect_eq_of_nonempty hk hF hne] at heq
  exact ⟨hne, Nat.cast_inj.mp heq⟩

/-- Zero-defect characterization of maximal `k`-Schreier sets (`1 ≤ k`, `F ∈ k𝒮`):
`d_k(F) = 0` iff `F` is a maximal `k`-Schreier set. -/
theorem schreierDefect_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {F : Finset ℕ} (hF : IsKSchreier k F) :
    schreierDefect k F = 0 ↔ IsMaxKSchreier k F := by
  change schreierDefect k F = ((0 : ℕ) : ℕ∞) ↔ IsMaxKSchreier k F
  rw [schreierDefect_eq_coe_iff hk hF, isMaxKSchreier_iff_schreierBlock]
  constructor
  · rintro ⟨hne, hsub⟩
    have hle := card_schreierBlock_le_min' hF hne
    have hEM := (isMaxSchreier_iff_card_eq_min' hne).mpr (by omega)
    refine ⟨fun i hi ↦ ?_, (schreierBlock_succ_eq_empty_iff k F).mpr (isKSchreier_iff.mp hF).2⟩
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    rcases lt_or_eq_of_le hik with hlt | rfl
    · exact isMaxSchreier_schreierBlock_of_nonempty hne (mem_Icc.mpr ⟨hi1, by omega⟩)
    · exact hEM
  · rintro ⟨hall, _⟩
    have hEM : IsMaxSchreier (schreierBlock k F) := hall k (mem_Icc.mpr ⟨hk, le_rfl⟩)
    exact ⟨hEM.nonempty, by have := hEM.card_eq_min'; omega⟩

/-- Explicit defect of a canonical `(H, E)` union (`1 ≤ k`, `IsMaxKSchreier (k - 1) H`,
`IsSchreier E`, `H < E`): `d_k(H ∪ E) = min E - |E|`. -/
theorem schreierDefect_union_of_isMaxKSchreier {k : ℕ} (hk : 1 ≤ k) {H E : Finset ℕ}
    (hH : IsMaxKSchreier (k - 1) H) (hE : IsSchreier E) (hHE : IsSuccessivePair H E) :
    schreierDefect k (H ∪ E) = ((E.min' hE.nonempty - E.card : ℕ) : ℕ∞) := by
  have hK : IsKSchreier k (H ∪ E) := isKSchreier_union_of_isMaxKSchreier hk hH hE
  have hlast : schreierBlock k (H ∪ E) = E :=
    schreierBlock_last_union_of_isMaxKSchreier hk hH hE hHE
  have hne : (schreierBlock k (H ∪ E)).Nonempty := by rw [hlast]; exact hE.nonempty
  rw [schreierDefect_eq_of_nonempty hk hK hne]; congr 1
  have hmin : (schreierBlock k (H ∪ E)).min' hne = E.min' hE.nonempty := by congr 1
  rw [hmin, hlast]

end DefectAndDecomposition

end PaperLib.Finset
