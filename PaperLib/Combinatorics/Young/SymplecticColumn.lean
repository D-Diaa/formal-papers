module

public import PaperLib.Combinatorics.Young.CorePartition
public import Mathlib.Algebra.Group.Int.Even
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Data.Fintype.Card

/-!
# Symplectic Young Tableaux, Column Correspondence, and Parity-Swapping Involution

This module develops King's symplectic Young tableaux on `{1, …, 2n}` (encoded in 0-based
`TauCeti.BoundedSSYT (2 * n) μ` over `{0, …, 2n - 1}`), the canonical 1-based column
correspondence for `YoungDiagram.vertical l`, King–Watanabe column existence and sublist
invariance properties, the parity-swapping involution `paritySwap` on `ℤ` and `ℕ`, and concrete
witnesses at `n = 2`.

## Main declarations

- **Symplectic predicate and type**: `TauCeti.BoundedSSYT.IsKingSymplectic`,
  `Young.SymplecticTableau` (`instFintype`, `instUniqueBot`).
- **1-based column correspondence**: `TauCeti.BoundedSSYT.colList`, `Young.IsStrictBoundedColumn`,
  `Young.ofColList`, `Young.boundedSSYTColEquiv`, `Young.IsSymplecticCol`,
  `TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol`,
  `Young.SymplecticTableau.colEquiv`.
- **King–Watanabe column and shape properties**:
  `Young.SymplecticTableau.colLen_zero_le_of_nonempty`,
  `Young.IsSymplecticCol.le_last_add_one_div_two`, `Young.IsStrictBoundedColumn.sublist`,
  `Young.IsSymplecticCol.sublist`, `Young.SymplecticTableau.oddCol`,
  `Young.SymplecticTableau.evenCol`, `Young.SymplecticTableau.nonempty_vertical_iff`,
  `Young.SymplecticTableau.canonical`, `Young.SymplecticTableau.nonempty_iff_colLen_zero_le`,
  `Young.SymplecticTableau.of_colList_sublist`, `Young.SymplecticTableau.exists_of_colList_sublist`.
- **Parity-swapping involution**: `Int.paritySwap`, `Int.paritySwap_involutive`, `Nat.paritySwap`,
  `Nat.paritySwap_involutive_of_pos`, and min/max parity lemmas.
- **Concrete witnesses at `n = 2`**: `Young.SymplecticTableau.witnessOneThree`,
  `Young.SymplecticTableau.instNontrivialTwoVerticalTwo`,
  `Young.not_isSymplectic_ofColList_one_two`.

Literature correspondence with King (1976) and Watanabe (2025, *J. Comb. Algebra*,
DOI 10.4171/JCA/113); textbook exposition
(`\label{sec:young-symplectic-tableau}`):
- `\label{def:young-symplectic-tableau}`: `TauCeti.BoundedSSYT.IsKingSymplectic`,
  `TauCeti.BoundedSSYT.isKingSymplectic_def`, `TauCeti.BoundedSSYT.isKingSymplectic_iff`,
  `TauCeti.BoundedSSYT.le_entry_of_isKingSymplectic`,
  `TauCeti.BoundedSSYT.one_based_le_of_isKingSymplectic`,
  `TauCeti.BoundedSSYT.instDecidablePredIsKingSymplectic`, `Young.SymplecticTableau`,
  `Young.SymplecticTableau.instFintype`, `Young.SymplecticTableau.instUniqueBot`,
  `Young.SymplecticTableau.default_bot_val`, `Young.SymplecticTableau.eq_default_bot`,
  `Young.SymplecticTableau.isSymplectic`, `Young.SymplecticTableau.le_entry`,
  `Young.SymplecticTableau.one_based_le`, `Young.SymplecticTableau.witnessOneThree`,
  `Young.SymplecticTableau.colList_witnessOneThree`,
  `Young.SymplecticTableau.instNontrivialTwoVerticalTwo`.
- `\label{prop:young-symplectic-column-equiv}`: `TauCeti.BoundedSSYT.colList`,
  `TauCeti.BoundedSSYT.colList_def`, `TauCeti.BoundedSSYT.length_colList`,
  `TauCeti.BoundedSSYT.getElem_colList`, `TauCeti.BoundedSSYT.pairwise_lt_colList`,
  `TauCeti.BoundedSSYT.mem_colList_bounds`, `Young.IsStrictBoundedColumn`,
  `Young.isStrictBoundedColumn_def`, `Young.isStrictBoundedColumn_iff`,
  `Young.instDecidablePredIsStrictBoundedColumn`,
  `TauCeti.BoundedSSYT.isStrictBoundedColumn_colList`, `Young.ofColList`,
  `Young.colList_ofColList`, `Young.ofColList_colList`, `Young.boundedSSYTColEquiv`,
  `Young.boundedSSYTColEquiv_apply`, `Young.boundedSSYTColEquiv_symm_apply`,
  `Young.IsSymplecticCol`, `Young.isSymplecticCol_def`, `Young.isSymplecticCol_iff`,
  `Young.instDecidablePredIsSymplecticCol`,
  `TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol`,
  `Young.SymplecticTableau.colEquiv`, `Young.SymplecticTableau.colEquiv_apply`,
  `Young.SymplecticTableau.colEquiv_symm_apply`, `Young.not_isSymplectic_ofColList_one_two`.
- `\label{prop:young-symplectic-nonempty}`: `Young.SymplecticTableau.colLen_zero_le_of_nonempty`,
  `Young.IsSymplecticCol.le_last_add_one_div_two`, `Young.IsStrictBoundedColumn.sublist`,
  `Young.IsSymplecticCol.sublist`, `Young.SymplecticTableau.oddCol_mem`,
  `Young.SymplecticTableau.oddCol`, `Young.SymplecticTableau.colList_oddCol`,
  `Young.SymplecticTableau.evenCol_mem`, `Young.SymplecticTableau.evenCol`,
  `Young.SymplecticTableau.colList_evenCol`, `Young.SymplecticTableau.nonempty_vertical_iff`,
  `Young.SymplecticTableau.canonical`, `Young.SymplecticTableau.canonical_apply`,
  `Young.SymplecticTableau.nonempty_iff_colLen_zero_le`,
  `Young.SymplecticTableau.of_colList_sublist`, `Young.SymplecticTableau.exists_of_colList_sublist`.
- `\label{def:young-parity-swap}`: `Int.paritySwap`, `Int.paritySwap_def`, `Nat.paritySwap`,
  `Nat.paritySwap_def`.
- `\label{lem:young-parity-swap}`: `Int.paritySwap_apply_even`, `Int.paritySwap_apply_odd`,
  `Int.even_paritySwap_iff`, `Int.paritySwap_paritySwap`, `Int.paritySwap_involutive`,
  `Nat.paritySwap_apply_even`, `Nat.paritySwap_apply_odd`, `Nat.paritySwap_pos`,
  `Nat.paritySwap_le_two_mul`, `Nat.paritySwap_ne_self_of_pos`, `Nat.paritySwap_cast`,
  `Nat.paritySwap_involutive_of_pos`, `Nat.not_even_min_paritySwap`,
  `Nat.even_min_paritySwap_sub_one`, `Nat.even_max_paritySwap`,
  `Nat.not_even_max_paritySwap_add_one`.
-/

@[expose] public section

/-! ### 1. Symplectic predicate and 1-based column extraction on `TauCeti.BoundedSSYT` -/

namespace TauCeti.BoundedSSYT

/-- A bounded semistandard Young tableau `T : BoundedSSYT (2 * n) μ` is **King symplectic** if
every entry in its first column satisfies King's condition `2 * k ≤ T.1 k 0` for
`k < μ.colLen 0`. -/
def IsKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) : Prop :=
  ∀ k : ℕ, k < μ.colLen 0 → 2 * k ≤ T.1 k 0

/-- Definitional characterization of `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
theorem isKingSymplectic_def {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    T.IsKingSymplectic ↔ ∀ k : ℕ, k < μ.colLen 0 → 2 * k ≤ T.1 k 0 := Iff.rfl

/-- Characterization of `TauCeti.BoundedSSYT.IsKingSymplectic` via first-column entries. -/
@[simp, grind =]
theorem isKingSymplectic_iff {n : ℕ} {μ : YoungDiagram} {T : BoundedSSYT (2 * n) μ} :
    T.IsKingSymplectic ↔ ∀ k : ℕ, k < μ.colLen 0 → 2 * k ≤ T.1 k 0 := Iff.rfl

/-- 0-based first-column lower bound extracted from `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
theorem le_entry_of_isKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hT : T.IsKingSymplectic) {k : ℕ} (hk : k < μ.colLen 0) : 2 * k ≤ T.1 k 0 := hT k hk

/-- 1-based King lower bound: for `1 ≤ k ≤ μ.colLen 0`, `2 * k - 1 ≤ T.1 (k - 1) 0 + 1`. -/
theorem one_based_le_of_isKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hT : T.IsKingSymplectic) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ μ.colLen 0) :
    2 * k - 1 ≤ T.1 (k - 1) 0 + 1 := by
  have hle := hT (k - 1) (by omega); omega

/-- Decidability of `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
instance instDecidablePredIsKingSymplectic (n : ℕ) (μ : YoungDiagram) :
    DecidablePred (IsKingSymplectic (n := n) (μ := μ)) :=
  fun T ↦ Nat.decidableBallLT (μ.colLen 0) fun k _ ↦ 2 * k ≤ T.1 k 0

/-- The 1-based list of entries of a single-column tableau `T : BoundedSSYT (2 * n) (vertical l)`
of height `l`. -/
def colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) : List ℕ :=
  List.ofFn fun i : Fin l ↦ T.1 i 0 + 1

/-- Definitional formula for `TauCeti.BoundedSSYT.colList`. -/
theorem colList_def {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList = List.ofFn fun i : Fin l ↦ T.1 i 0 + 1 := rfl

/-- The list `T.colList` has length `l`. -/
@[simp, grind =]
theorem length_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList.length = l := by simp [colList_def]

/-- The `i`-th entry of `T.colList` is `T.1 i 0 + 1`. -/
@[simp]
theorem getElem_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l))
    (i : ℕ) (hi : i < T.colList.length) : T.colList[i] = T.1 i 0 + 1 := by simp [colList_def]

/-- The 1-based column list `T.colList` is strictly increasing. -/
theorem pairwise_lt_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList.Pairwise (· < ·) := by
  rw [colList_def, List.pairwise_ofFn]
  intro i j hij
  exact Nat.succ_lt_succ
    (T.1.col_strict (Fin.lt_def.mp hij) (YoungDiagram.mem_vertical.mpr ⟨j.isLt, rfl⟩))

/-- Every entry of `T.colList` lies in `[1, 2n]`. -/
theorem mem_colList_bounds {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    ∀ x ∈ T.colList, 1 ≤ x ∧ x ≤ 2 * n := by
  intro x hx
  rw [colList_def, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have hlt : T.1 i 0 < 2 * n := T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨i.isLt, rfl⟩)
  omega

end TauCeti.BoundedSSYT

/-! ### 2. Symplectic tableaux and column predicates in `Young` -/

namespace Young

open TauCeti

/-- **King symplectic Young tableaux** of shape `μ` on `{0, …, 2n - 1}` (1-based `{1, …, 2n}`):
bounded semistandard tableaux `T : TauCeti.BoundedSSYT (2 * n) μ` satisfying
`T.IsKingSymplectic`. -/
abbrev SymplecticTableau (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : TauCeti.BoundedSSYT (2 * n) μ // T.IsKingSymplectic}

namespace SymplecticTableau

/-- Finiteness of `Young.SymplecticTableau n μ`. -/
noncomputable instance instFintype (n : ℕ) (μ : YoungDiagram) :
    Fintype (SymplecticTableau n μ) := Subtype.fintype _

/-- The empty shape `⊥` has a unique symplectic tableau. -/
instance instUniqueBot (n : ℕ) : Unique (SymplecticTableau n (⊥ : YoungDiagram)) where
  default := ⟨default, fun k hk ↦ absurd hk (by simp)⟩
  uniq G := Subtype.ext (Unique.uniq _ G.1)

/-- The underlying tableau of the default symplectic tableau on `⊥` is `default`. -/
@[simp]
theorem default_bot_val (n : ℕ) :
    (default : SymplecticTableau n (⊥ : YoungDiagram)).1 = default := rfl

/-- Every symplectic tableau on `⊥` equals `default`. -/
theorem eq_default_bot {n : ℕ} (G : SymplecticTableau n (⊥ : YoungDiagram)) : G = default :=
  Unique.eq_default G

/-- The underlying `BoundedSSYT` of a symplectic tableau satisfies `IsKingSymplectic`. -/
theorem isSymplectic {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) :
    G.1.IsKingSymplectic := G.2

/-- 0-based first-column lower bound for a symplectic tableau. -/
theorem le_entry {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) {k : ℕ}
    (hk : k < μ.colLen 0) : 2 * k ≤ G.1.1 k 0 := G.2 k hk

/-- 1-based King lower bound for a symplectic tableau. -/
theorem one_based_le {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ μ.colLen 0) : 2 * k - 1 ≤ G.1.1 (k - 1) 0 + 1 :=
  G.1.one_based_le_of_isKingSymplectic G.2 hk1 hk

end SymplecticTableau

/-- A list `a : List ℕ` is a **strict bounded column** of length `l` in `{1, …, 2n}` if it has
length `l`, is strictly increasing, and has every entry in `[1, 2n]`. -/
def IsStrictBoundedColumn (n l : ℕ) (a : List ℕ) : Prop :=
  a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n

/-- Definitional characterization of `Young.IsStrictBoundedColumn`. -/
theorem isStrictBoundedColumn_def (n l : ℕ) (a : List ℕ) :
    IsStrictBoundedColumn n l a ↔
      a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n := Iff.rfl

/-- Characterization of `Young.IsStrictBoundedColumn`. -/
@[simp, grind =]
theorem isStrictBoundedColumn_iff {n l : ℕ} {a : List ℕ} :
    IsStrictBoundedColumn n l a ↔
      a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n := Iff.rfl

/-- Decidability of `Young.IsStrictBoundedColumn`. -/
instance instDecidablePredIsStrictBoundedColumn (n l : ℕ) :
    DecidablePred (IsStrictBoundedColumn n l) :=
  fun a ↦ inferInstanceAs
    (Decidable (a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n))

/-- Any sublist of a strict bounded column in `{1, …, 2n}` is a strict bounded column of its
own length in `{1, …, 2n}`. -/
theorem IsStrictBoundedColumn.sublist {n l : ℕ} {a b : List ℕ} (hsub : a.Sublist b)
    (hb : IsStrictBoundedColumn n l b) : IsStrictBoundedColumn n a.length a :=
  ⟨rfl, hb.2.1.sublist hsub, fun x hx ↦ hb.2.2 x (hsub.subset hx)⟩

/-- A 1-based column list `a : List ℕ` satisfies the **King symplectic column condition**
(`IsSymplecticCol`) if `2 * k + 1 ≤ a[k]` for every `k < a.length`. -/
def IsSymplecticCol (a : List ℕ) : Prop :=
  ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k]

/-- Definitional characterization of `Young.IsSymplecticCol`. -/
theorem isSymplecticCol_def (a : List ℕ) :
    IsSymplecticCol a ↔ ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k] := Iff.rfl

/-- Characterization of `Young.IsSymplecticCol`. -/
@[simp, grind =]
theorem isSymplecticCol_iff {a : List ℕ} :
    IsSymplecticCol a ↔ ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k] := Iff.rfl

/-- Decidability of `Young.IsSymplecticCol`. -/
instance instDecidablePredIsSymplecticCol : DecidablePred IsSymplecticCol :=
  fun a ↦ Nat.decidableBallLT a.length fun k hk ↦ 2 * k + 1 ≤ a[k]

/-- For a nonempty symplectic column `a`, `a.length ≤ (a[a.length - 1] + 1) / 2`. -/
theorem IsSymplecticCol.le_last_add_one_div_two {a : List ℕ} (ha : IsSymplecticCol a)
    (hlen : 0 < a.length) :
    a.length ≤ (a[a.length - 1]'(Nat.sub_lt hlen Nat.one_pos) + 1) / 2 := by
  have hlast := ha (a.length - 1) (Nat.sub_lt hlen Nat.one_pos); omega

private theorem isSymplecticCol_shift_of_sublist {a b : List ℕ} (hsub : a.Sublist b) :
    ∀ m : ℕ, (∀ k : ℕ, (hk : k < b.length) → 2 * (m + k) + 1 ≤ b[k]) →
      ∀ k : ℕ, (hk : k < a.length) → 2 * (m + k) + 1 ≤ a[k] := by
  induction hsub with
  | slnil => intro _ _ k hk; simp at hk
  | @cons a b x _ ih =>
    intro m hb k hk
    have hb' : ∀ k' : ℕ, (hk' : k' < b.length) → 2 * (m + 1 + k') + 1 ≤ b[k'] := fun k' hk' ↦ by
      have h' := hb (k' + 1) (by simpa using Nat.succ_lt_succ hk')
      change 2 * (m + (k' + 1)) + 1 ≤ b[k'] at h'; omega
    have hres := ih (m + 1) hb' k hk; omega
  | @cons_cons a b x _ ih =>
    intro m hb k hk
    rcases k with _ | k
    · have h0 := hb 0 (by simp); simpa using h0
    · have hb' : ∀ k' : ℕ, (hk' : k' < b.length) → 2 * (m + 1 + k') + 1 ≤ b[k'] :=
        fun k' hk' ↦ by
          have h' := hb (k' + 1) (by simpa using Nat.succ_lt_succ hk')
          change 2 * (m + (k' + 1)) + 1 ≤ b[k'] at h'; omega
      have hk' : k < a.length := by simpa using hk
      have hres := ih (m + 1) hb' k hk'
      change 2 * (m + (k + 1)) + 1 ≤ a[k]'hk'; omega

/-- Any sublist of a list satisfying `IsSymplecticCol` also satisfies `IsSymplecticCol`. -/
theorem IsSymplecticCol.sublist {a b : List ℕ} (hsub : a.Sublist b) (hb : IsSymplecticCol b) :
    IsSymplecticCol a := fun k hk ↦ by
  have hb' : ∀ j : ℕ, (hj : j < b.length) → 2 * (0 + j) + 1 ≤ b[j] := by simpa using hb
  simpa using isSymplecticCol_shift_of_sublist hsub 0 hb' k hk

end Young

/-! ### 3. Column correspondence bridges on `TauCeti.BoundedSSYT` -/

namespace TauCeti.BoundedSSYT

open Young

/-- `T.colList` is a strict bounded column of length `l` in `{1, …, 2n}`. -/
theorem isStrictBoundedColumn_colList {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    IsStrictBoundedColumn n l T.colList :=
  ⟨T.length_colList, T.pairwise_lt_colList, T.mem_colList_bounds⟩

/-- A single-column tableau `T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)` is symplectic
if and only if its 1-based column list `T.colList` satisfies `IsSymplecticCol`. -/
theorem isKingSymplectic_iff_isSymplecticCol {n l : ℕ}
    {T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)} :
    T.IsKingSymplectic ↔ IsSymplecticCol T.colList := by
  rw [isKingSymplectic_iff, isSymplecticCol_iff, YoungDiagram.colLen_vertical_zero]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have h' := h k (T.length_colList ▸ hk); rw [T.getElem_colList k hk]; omega
  · have h' := h k (T.length_colList.symm ▸ hk)
    rw [T.getElem_colList k (T.length_colList.symm ▸ hk)] at h'; omega

end TauCeti.BoundedSSYT

/-! ### 4. Column equivalence, King–Watanabe existence, and sublist invariance -/

namespace Young

open TauCeti

/-- Construct a single-column `BoundedSSYT (2 * n) (YoungDiagram.vertical l)` from a strict
bounded column list `a` in `{1, …, 2n}`. -/
def ofColList {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) where
  val :=
    { entry := fun i j ↦
        if h : (i, j) ∈ YoungDiagram.vertical l then
          a[i]'(ha.1.symm ▸ (YoungDiagram.mem_vertical.mp h).1) - 1
        else 0
      row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
        exfalso; have hcol := (YoungDiagram.mem_vertical.mp h₂).2; omega
      col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
        have h₂' := YoungDiagram.mem_vertical.mp h₂
        have h₁ : (i₁, j) ∈ YoungDiagram.vertical l :=
          YoungDiagram.mem_vertical.mpr ⟨hi.trans h₂'.1, h₂'.2⟩
        simp only [h₁, h₂, ↓reduceDIte]
        have hi₁_len : i₁ < a.length := ha.1.symm ▸ (hi.trans h₂'.1)
        have hi₂_len : i₂ < a.length := ha.1.symm ▸ h₂'.1
        have hlt : a[i₁] < a[i₂] :=
          (List.pairwise_iff_getElem.mp ha.2.1) i₁ i₂ hi₁_len hi₂_len hi
        have hpos : 1 ≤ a[i₁] := (ha.2.2 _ (List.getElem_mem hi₁_len)).1
        omega
      zeros' := fun {i j} h ↦ by simp only [h, ↓reduceDIte] }
  property := fun i j h ↦ by
    have hi_len : i < a.length := ha.1.symm ▸ (YoungDiagram.mem_vertical.mp h).1
    have hbounds := ha.2.2 _ (List.getElem_mem hi_len)
    change (if hmem : (i, j) ∈ YoungDiagram.vertical l then
      a[i]'(ha.1.symm ▸ (YoungDiagram.mem_vertical.mp hmem).1) - 1 else 0) < 2 * n
    simp only [h, ↓reduceDIte]; omega

/-- Reading the 1-based column entries of `ofColList ha` recovers `a`. -/
@[simp, grind =]
theorem colList_ofColList {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    (ofColList ha).colList = a := by
  refine List.ext_getElem (by simp [ha.1]) fun i hi₁ hi₂ ↦ ?_
  rw [BoundedSSYT.getElem_colList]
  have hmem : (i, 0) ∈ YoungDiagram.vertical l :=
    YoungDiagram.mem_vertical.mpr ⟨by simpa [ha.1] using hi₂, rfl⟩
  have hpos : 1 ≤ a[i] := (ha.2.2 _ (List.getElem_mem hi₂)).1
  change (if h : (i, 0) ∈ YoungDiagram.vertical l then
    a[i]'(ha.1.symm ▸ (YoungDiagram.mem_vertical.mp h).1) - 1 else 0) + 1 = a[i]
  simp only [hmem, ↓reduceDIte]; omega

/-- Reconstructing from `T.colList` recovers `T`. -/
@[simp, grind =]
theorem ofColList_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    ofColList T.isStrictBoundedColumn_colList = T := by
  refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ ?_)
  by_cases hij : (i, j) ∈ YoungDiagram.vertical l
  · obtain ⟨hi, rfl⟩ := YoungDiagram.mem_vertical.mp hij
    change (if h : (i, 0) ∈ YoungDiagram.vertical l then
      T.colList[i]'(by simp [hi]) - 1 else 0) = T.1 i 0
    simp only [hij, ↓reduceDIte, BoundedSSYT.getElem_colList]; omega
  · change (if h : (i, j) ∈ YoungDiagram.vertical l then _ else 0) = T.1 i j
    simp only [hij, ↓reduceDIte, T.1.zeros hij]

/-- Canonical equivalence between single-column bounded semistandard tableaux of height `l` in
`{0, …, 2n - 1}` and strict bounded columns of length `l` in `{1, …, 2n}`. -/
def boundedSSYTColEquiv (n l : ℕ) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) ≃
      {a : List ℕ // IsStrictBoundedColumn n l a} where
  toFun T := ⟨T.colList, T.isStrictBoundedColumn_colList⟩
  invFun a := ofColList a.2
  left_inv T := ofColList_colList T
  right_inv a := Subtype.ext (colList_ofColList a.2)

/-- Forward evaluation of `Young.boundedSSYTColEquiv`. -/
@[simp]
theorem boundedSSYTColEquiv_apply (n l : ℕ)
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    (boundedSSYTColEquiv n l T : List ℕ) = T.colList := rfl

/-- Inverse evaluation of `Young.boundedSSYTColEquiv`. -/
@[simp]
theorem boundedSSYTColEquiv_symm_apply (n l : ℕ)
    (a : {a : List ℕ // IsStrictBoundedColumn n l a}) :
    (boundedSSYTColEquiv n l).symm a = ofColList a.2 := rfl

namespace SymplecticTableau

/-- Canonical equivalence between single-column symplectic tableaux of height `l` in `{1, …, 2n}`
and strict bounded symplectic column lists of length `l`. -/
def colEquiv (n l : ℕ) :
    SymplecticTableau n (YoungDiagram.vertical l) ≃
      {a : List ℕ // IsStrictBoundedColumn n l a ∧ IsSymplecticCol a} where
  toFun G :=
    ⟨G.1.colList, G.1.isStrictBoundedColumn_colList,
      BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2⟩
  invFun a :=
    ⟨ofColList a.2.1,
      BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
        ((colList_ofColList a.2.1).symm ▸ a.2.2)⟩
  left_inv G := Subtype.ext (ofColList_colList G.1)
  right_inv a := Subtype.ext (colList_ofColList a.2.1)

/-- Forward evaluation of `Young.SymplecticTableau.colEquiv`. -/
@[simp]
theorem colEquiv_apply (n l : ℕ) (G : SymplecticTableau n (YoungDiagram.vertical l)) :
    (colEquiv n l G : List ℕ) = G.1.colList := rfl

/-- Inverse evaluation of `Young.SymplecticTableau.colEquiv`. -/
@[simp]
theorem colEquiv_symm_apply (n l : ℕ)
    (a : {a : List ℕ // IsStrictBoundedColumn n l a ∧ IsSymplecticCol a}) :
    ((colEquiv n l).symm a).1 = ofColList a.2.1 := rfl

/-- If `SymplecticTableau n μ` is nonempty, then `μ` has at most `n` rows. -/
theorem colLen_zero_le_of_nonempty {n : ℕ} {μ : YoungDiagram}
    (h : Nonempty (SymplecticTableau n μ)) : μ.colLen 0 ≤ n := by
  obtain ⟨G⟩ := h
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · rw [h0]; exact Nat.zero_le n
  · have hmem : (μ.colLen 0 - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hlt := G.1.entry_lt hmem
    have hsym := G.le_entry (k := μ.colLen 0 - 1) (by omega)
    omega

private theorem stepTwoCol_mem {n t c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.1 + c) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.1 + c) := by
  refine ⟨⟨List.length_ofFn, List.pairwise_ofFn.mpr fun i j hij ↦ ?_, fun x hx ↦ ?_⟩,
    fun k hk ↦ ?_⟩
  · have hij' : i.1 < j.1 := Fin.lt_def.mp hij; omega
  · rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; have hi := i.isLt; omega
  · simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]; omega

/-- For `t ≤ n`, the odd column `(1, 3, …, 2t - 1)` is a valid strict bounded symplectic column
of length `t` in `{1, …, 2n}`. -/
theorem oddCol_mem {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.1 + 1) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.1 + 1) :=
  stepTwoCol_mem le_rfl (by decide) ht

/-- The odd symplectic column `(1, 3, …, 2t - 1)` in `SymplecticTableau n (vertical t)` for
`t ≤ n`. -/
def oddCol {n t : ℕ} (ht : t ≤ n) : SymplecticTableau n (YoungDiagram.vertical t) :=
  (colEquiv n t).symm ⟨_, oddCol_mem ht⟩

/-- The 1-based column entries of `Young.SymplecticTableau.oddCol`. -/
@[simp]
theorem colList_oddCol {n t : ℕ} (ht : t ≤ n) :
    (oddCol ht).1.colList = List.ofFn fun i : Fin t ↦ 2 * i.1 + 1 := by simp [oddCol]

/-- For `t ≤ n`, the even column `(2, 4, …, 2t)` is a valid strict bounded symplectic column
of length `t` in `{1, …, 2n}`. -/
theorem evenCol_mem {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.1 + 2) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.1 + 2) :=
  stepTwoCol_mem (by decide) le_rfl ht

/-- The even symplectic column `(2, 4, …, 2t)` in `SymplecticTableau n (vertical t)` for
`t ≤ n`. -/
def evenCol {n t : ℕ} (ht : t ≤ n) : SymplecticTableau n (YoungDiagram.vertical t) :=
  (colEquiv n t).symm ⟨_, evenCol_mem ht⟩

/-- The 1-based column entries of `Young.SymplecticTableau.evenCol`. -/
@[simp]
theorem colList_evenCol {n t : ℕ} (ht : t ≤ n) :
    (evenCol ht).1.colList = List.ofFn fun i : Fin t ↦ 2 * i.1 + 2 := by simp [evenCol]

/-- A single-column symplectic tableau type `SymplecticTableau n (YoungDiagram.vertical t)` is
nonempty if and only if `t ≤ n`. -/
theorem nonempty_vertical_iff {n t : ℕ} :
    Nonempty (SymplecticTableau n (YoungDiagram.vertical t)) ↔ t ≤ n :=
  ⟨fun h ↦ by simpa using colLen_zero_le_of_nonempty h, fun ht ↦ ⟨oddCol ht⟩⟩

/-- Explicit canonical symplectic tableau of shape `μ` whenever `μ.colLen 0 ≤ n`, filling row `k`
with `2 * k` (1-based `2 * k + 1`). -/
def canonical {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) : SymplecticTableau n μ where
  val :=
    ⟨{ entry := fun i j ↦ if (i, j) ∈ μ then 2 * i else 0
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
         have h₁ := μ.up_left_mem le_rfl hj.le h₂
         simp only [h₁, h₂, ↓reduceIte, le_rfl]
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         have h₁ := μ.up_left_mem hi.le le_rfl h₂
         simp only [h₁, h₂, ↓reduceIte]; omega
       zeros' := fun {i j} hij ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hij },
     fun i j hij ↦ by
       have hi := (μ.lt_colLen_zero_of_mem hij).trans_le h
       change (if (i, j) ∈ μ then 2 * i else 0) < 2 * n
       rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hij hnot]; omega⟩
  property := fun k hk ↦ by
    have hmem : (k, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hk
    change 2 * k ≤ if (k, 0) ∈ μ then 2 * k else 0
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]

/-- Entry evaluation of `Young.SymplecticTableau.canonical`. -/
@[simp]
theorem canonical_apply {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) (i j : ℕ) :
    (canonical h).1.1 i j = if (i, j) ∈ μ then 2 * i else 0 := rfl

/-- `SymplecticTableau n μ` is nonempty if and only if `μ.colLen 0 ≤ n`. -/
theorem nonempty_iff_colLen_zero_le {n : ℕ} {μ : YoungDiagram} :
    Nonempty (SymplecticTableau n μ) ↔ μ.colLen 0 ≤ n :=
  ⟨colLen_zero_le_of_nonempty, fun h ↦ ⟨canonical h⟩⟩

/-- Any single-column bounded semistandard tableau whose 1-based column entries form a sublist of
the 1-based column entries of a symplectic tableau `G` is itself symplectic. -/
theorem of_colList_sublist {n t t' : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    {T' : BoundedSSYT (2 * n) (YoungDiagram.vertical t')}
    (hsub : T'.colList.Sublist G.1.colList) : T'.IsKingSymplectic :=
  BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
    ((BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2).sublist hsub)

/-- Any sublist `a` of the 1-based column entries of a single-column symplectic tableau `G`
realizes a symplectic tableau of shape `YoungDiagram.vertical a.length`. -/
theorem exists_of_colList_sublist {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    {a : List ℕ} (ha : a.Sublist G.1.colList) :
    ∃ G' : SymplecticTableau n (YoungDiagram.vertical a.length), G'.1.colList = a := by
  have hcol : IsStrictBoundedColumn n a.length a := G.1.isStrictBoundedColumn_colList.sublist ha
  have hsym : IsSymplecticCol a :=
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2).sublist ha
  exact ⟨(colEquiv n a.length).symm ⟨a, hcol, hsym⟩, by simp⟩

/-! ### 5. Concrete nontrivial and negative witnesses at `n = 2` -/

/-- Witness `(1, 3)` as a symplectic tableau of shape `YoungDiagram.vertical 2` on `{1, …, 4}`. -/
def witnessOneThree : SymplecticTableau 2 (YoungDiagram.vertical 2) :=
  (colEquiv 2 2).symm ⟨[1, 3], by decide, by decide⟩

/-- The 1-based column entries of `witnessOneThree` are `[1, 3]`. -/
@[simp]
theorem colList_witnessOneThree : witnessOneThree.1.colList = [1, 3] := by simp [witnessOneThree]

/-- `SymplecticTableau 2 (YoungDiagram.vertical 2)` is nontrivial, witnessed by `(1, 3)` and
`(2, 4)`. -/
instance instNontrivialTwoVerticalTwo :
    Nontrivial (SymplecticTableau 2 (YoungDiagram.vertical 2)) := by
  refine ⟨⟨witnessOneThree, evenCol (le_refl 2), fun h ↦ ?_⟩⟩
  have hcol := congrArg (fun G : SymplecticTableau 2 (YoungDiagram.vertical 2) ↦ G.1.colList) h
  simp [List.ofFn_succ] at hcol

end SymplecticTableau

/-- The bounded semistandard tableau `(1, 2)` of shape `YoungDiagram.vertical 2` on
`{1, 2, 3, 4}` is not symplectic (`2 < 2 * 2 - 1`). -/
theorem not_isSymplectic_ofColList_one_two :
    ¬ (ofColList (n := 2) (l := 2) (a := [1, 2]) (by decide)).IsKingSymplectic := by
  intro h
  have hcol := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp h
  have h1 := hcol 1 (by simp)
  simp at h1

end Young

/-! ### 6. Parity-swapping involution on `ℤ` and `ℕ` -/

namespace Int

/-- The **parity-swapping involution** `s : ℤ → ℤ`, sending even `x` to `x - 1` and odd `x` to
`x + 1`. -/
def paritySwap (x : ℤ) : ℤ := if Even x then x - 1 else x + 1

/-- Definitional formula for `Int.paritySwap`. -/
theorem paritySwap_def (x : ℤ) : paritySwap x = if Even x then x - 1 else x + 1 := rfl

/-- Evaluation of `Int.paritySwap` on even integers. -/
@[simp]
theorem paritySwap_apply_even {x : ℤ} (hx : Even x) : paritySwap x = x - 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

/-- Evaluation of `Int.paritySwap` on odd integers. -/
@[simp]
theorem paritySwap_apply_odd {x : ℤ} (hx : ¬ Even x) : paritySwap x = x + 1 :=
  ite_eq_right_iff.mpr fun he ↦ absurd he hx

/-- `Int.paritySwap` reverses parity. -/
@[simp]
theorem even_paritySwap_iff {x : ℤ} : Even (paritySwap x) ↔ ¬ Even x := by
  by_cases hx : Even x
  · rw [paritySwap_apply_even hx, Int.even_sub_one]
  · rw [paritySwap_apply_odd hx, Int.even_add_one]

/-- `Int.paritySwap` is self-inverse. -/
@[simp]
theorem paritySwap_paritySwap (x : ℤ) : paritySwap (paritySwap x) = x := by
  by_cases hx : Even x
  · rw [paritySwap_apply_odd (by simp [hx]), paritySwap_apply_even hx]; omega
  · rw [paritySwap_apply_even (even_paritySwap_iff.mpr hx), paritySwap_apply_odd hx]; omega

/-- `Int.paritySwap` is an involution on `ℤ`. -/
theorem paritySwap_involutive : Function.Involutive paritySwap := paritySwap_paritySwap

end Int

namespace Nat

/-- The **parity-swapping involution** on `ℕ`, sending even `x` to `x - 1` and odd `x` to `x + 1`
(agreeing with `Int.paritySwap` for `1 ≤ x`, and returning `0` at `x = 0`). -/
def paritySwap (x : ℕ) : ℕ := if Even x then x - 1 else x + 1

/-- Definitional formula for `Nat.paritySwap`. -/
theorem paritySwap_def (x : ℕ) : paritySwap x = if Even x then x - 1 else x + 1 := rfl

/-- Evaluation of `Nat.paritySwap` on even natural numbers. -/
@[simp]
theorem paritySwap_apply_even {x : ℕ} (hx : Even x) : paritySwap x = x - 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

/-- Evaluation of `Nat.paritySwap` on odd natural numbers. -/
@[simp]
theorem paritySwap_apply_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x + 1 :=
  ite_eq_right_iff.mpr fun he ↦ absurd he hx

/-- `Nat.paritySwap` preserves positivity: `0 < x → 0 < paritySwap x`. -/
theorem paritySwap_pos {x : ℕ} (hx : 0 < x) : 0 < paritySwap x := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he]; rcases he with ⟨m, hm⟩; omega
  · rw [paritySwap_apply_odd he]; omega

/-- `Nat.paritySwap` preserves upper bounds of the form `≤ 2 * n`. -/
theorem paritySwap_le_two_mul {n x : ℕ} (hx : x ≤ 2 * n) : paritySwap x ≤ 2 * n := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he]; omega
  · rw [paritySwap_apply_odd he]
    have hne : x ≠ 2 * n := fun heq ↦ he (heq ▸ even_two_mul n)
    omega

/-- On positive natural numbers, `Nat.paritySwap` never fixes its input. -/
theorem paritySwap_ne_self_of_pos {x : ℕ} (hx : 0 < x) : paritySwap x ≠ x := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he]; omega
  · rw [paritySwap_apply_odd he]; omega

/-- On positive natural numbers, `Nat.paritySwap` agrees with `Int.paritySwap` under `ℕ → ℤ`. -/
theorem paritySwap_cast {x : ℕ} (hx : 0 < x) : (paritySwap x : ℤ) = Int.paritySwap x := by
  by_cases he : Even x
  · have heZ : Even (x : ℤ) := (Int.even_natCast x).mpr he
    rw [paritySwap_apply_even he, Int.paritySwap_apply_even heZ, Nat.cast_sub hx, Nat.cast_one]
  · have hoZ : ¬ Even (x : ℤ) := mt (Int.even_natCast x).mp he
    rw [paritySwap_apply_odd he, Int.paritySwap_apply_odd hoZ, Nat.cast_add, Nat.cast_one]

/-- On positive natural numbers, `Nat.paritySwap` is an involution. -/
theorem paritySwap_involutive_of_pos {x : ℕ} (hx : 0 < x) : paritySwap (paritySwap x) = x :=
  Nat.cast_injective <| by
    rw [paritySwap_cast (paritySwap_pos hx), paritySwap_cast hx, Int.paritySwap_paritySwap]

/-- For `1 ≤ x`, `min x (Nat.paritySwap x)` is odd. -/
theorem not_even_min_paritySwap {x : ℕ} (hx : 1 ≤ x) : ¬ Even (min x (paritySwap x)) := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he, min_eq_right (by omega), Nat.even_iff]
    rw [Nat.even_iff] at he; omega
  · rw [paritySwap_apply_odd he, min_eq_left (by omega)]; exact he

/-- For `1 ≤ x`, `min x (Nat.paritySwap x) - 1` is even. -/
theorem even_min_paritySwap_sub_one {x : ℕ} (hx : 1 ≤ x) :
    Even (min x (paritySwap x) - 1) := by
  have hodd := not_even_min_paritySwap hx; rw [Nat.even_iff] at hodd ⊢; omega

/-- For `1 ≤ x`, `max x (Nat.paritySwap x)` is even. -/
theorem even_max_paritySwap {x : ℕ} (hx : 1 ≤ x) : Even (max x (paritySwap x)) := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he, max_eq_left (by omega)]; exact he
  · rw [paritySwap_apply_odd he, max_eq_right (by omega), Nat.even_add_one]; exact he

/-- For `1 ≤ x`, `max x (Nat.paritySwap x) + 1` is odd. -/
theorem not_even_max_paritySwap_add_one {x : ℕ} (hx : 1 ≤ x) :
    ¬ Even (max x (paritySwap x) + 1) := by
  rw [Nat.even_add_one, not_not]; exact even_max_paritySwap hx

end Nat
