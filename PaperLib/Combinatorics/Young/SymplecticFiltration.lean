module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.SemistandardTableau

import PaperLib.Combinatorics.Young.RowLens

/-!
# Even Young Diagrams, Nested Interlacing Chains, and Symplectic Tableaux

This module develops three reusable combinatorial foundations on Mathlib's `YoungDiagram` and
`TauCeti.BoundedSSYT`, proved unconditionally under standard Lean axioms:

1. **Even Young diagrams** (`PaperLib.YoungDiagram.IsEven`): diagrams whose rows come in equal
   adjacent pairs (`γ.rowLen (2 * i) = γ.rowLen (2 * i + 1)`), characterized equivalently by
   evenness of every column length (`PaperLib.YoungDiagram.isEven_iff_forall_even_colLen`), with
   decidability and concrete witnesses.
2. **Nested horizontal-strip chains** (`PaperLib.BoundedSSYT.prefixShape` and
   `PaperLib.BoundedSSYT.ofNestedInterlaced`): the subdiagram filtration of a bounded semistandard
   tableau `T : BoundedSSYT k γ` by entries `< m`, the interlacing (horizontal-strip) step
   property, the exact first-column jump correspondence, and choice-free reconstruction from any
   interlacing chain with exact content recovery.
3. **Symplectic (King) tableaux** (`PaperLib.BoundedSSYT.IsSymplectic`): King's first-column
   condition `2 * r ≤ G.1 r 0` on `BoundedSSYT (2 * n) γ` (`0`-indexed), its subdiagram-length
   reformulation, the row-length bound `γ.colLen 0 ≤ n`, Watanabe's unique minimal symplectic
   violation characterization (`G.1 (r - 1) 0 = 2 * (r - 1)` and `G.1 r 0 = 2 * r - 1`), the
   unique maximal violation row, and concrete symplectic and non-symplectic witnesses.

## Main definitions

* `PaperLib.YoungDiagram.IsEven`, `PaperLib.YoungDiagram.instDecidablePredIsEven`: even Young
  diagrams and decidability via bounded row-length checks.
* `PaperLib.BoundedSSYT.prefixShape`, `PaperLib.BoundedSSYT.ofNestedInterlaced`: prefix
  subdiagram filtration and choice-free reconstruction from nested interlacing chains.
* `PaperLib.BoundedSSYT.IsSymplectic`, `PaperLib.BoundedSSYT.instDecidablePredIsSymplectic`: King
  symplectic tableaux and decidability.

## Main results

* `PaperLib.YoungDiagram.isEven_iff`, `PaperLib.YoungDiagram.IsEven.rowLen_two_mul`,
  `PaperLib.YoungDiagram.isEven_bot`, `PaperLib.YoungDiagram.isEven_iff_forall_even_colLen`,
  `PaperLib.YoungDiagram.IsEven.even_colLen`, `PaperLib.YoungDiagram.IsEven.even_colLen_zero`,
  `PaperLib.YoungDiagram.isEven_twoTwo`,
  `PaperLib.YoungDiagram.not_isEven_staircaseFourThreeTwoOne`:
  evenness API, column-parity equivalence, and concrete witnesses.
* `PaperLib.BoundedSSYT.mem_prefixShape`, `PaperLib.BoundedSSYT.prefixShape_zero`,
  `PaperLib.BoundedSSYT.prefixShape_eq_self`, `PaperLib.BoundedSSYT.prefixShape_mono`,
  `PaperLib.BoundedSSYT.prefixShape_le`, `PaperLib.BoundedSSYT.interlacedBy_prefixShape`,
  `PaperLib.BoundedSSYT.colLen_zero_prefixShape_succ_le`,
  `PaperLib.BoundedSSYT.lt_colLen_zero_prefixShape_iff`,
  `PaperLib.BoundedSSYT.apply_zero_eq_iff_colLen_zero_prefixShape`,
  `PaperLib.BoundedSSYT.firstCol_jump_iff_colLen_zero_prefixShape`,
  `PaperLib.BoundedSSYT.ofNestedInterlaced_apply`,
  `PaperLib.BoundedSSYT.ofNestedInterlaced_apply_lt_iff`,
  `PaperLib.BoundedSSYT.prefixShape_ofNestedInterlaced`,
  `PaperLib.BoundedSSYT.ofNestedInterlaced_prefixShape`,
  `PaperLib.BoundedSSYT.content_ofNestedInterlaced`: nested horizontal-strip filtration,
  first-column jump characterizations, and exact content reconstruction.
* `PaperLib.BoundedSSYT.isSymplectic_iff`,
  `PaperLib.BoundedSSYT.isSymplectic_iff_colLen_zero_prefixShape`,
  `PaperLib.BoundedSSYT.IsSymplectic.colLen_zero_le`,
  `PaperLib.BoundedSSYT.existsUnique_min_not_isSymplectic`,
  `PaperLib.BoundedSSYT.existsUnique_max_not_isSymplectic`,
  `PaperLib.BoundedSSYT.isSymplectic_staircaseWitness`,
  `PaperLib.BoundedSSYT.not_isSymplectic_twoTwoWitness`: prefix characterization, row bound,
  Watanabe minimal and maximal violation characterizations, and concrete witnesses.

## References

* C. De Concini, *Symplectic standard tableaux*, Adv. Math. **34** (1979), no. 1, 1–27,
  doi:10.1016/0001-8708(79)90061-6.
* W. Fulton, *Young Tableaux*, Cambridge Univ. Press, Cambridge (1997),
  doi:10.1017/cbo9780511626241.
* S. Ariki, *Representations of Quantum Algebras and Combinatorics of Young Tableaux*,
  Amer. Math. Soc., Providence, RI (2002), doi:10.1090/ulect/026.
* H. Watanabe, *Crystal bases of modified quantum affine algebras of type $C_n$*, J. Comb. Algebra
  (2025), doi:10.4171/JCA/113.

## Tags

Young diagram, even partition, interlacing, horizontal strip, semistandard tableau,
symplectic tableau, King tableau
-/

public section

namespace PaperLib.YoungDiagram

/-! ### Even Young diagrams -/

/-- A Young diagram `γ` is **even** if its rows come in equal adjacent pairs:
`γ.rowLen (2 * i) = γ.rowLen (2 * i + 1)` for all `i : ℕ` (`0`-indexed). -/
def IsEven (γ : YoungDiagram) : Prop :=
  ∀ i : ℕ, γ.rowLen (2 * i) = γ.rowLen (2 * i + 1)

/-- Defining equivalence for `PaperLib.YoungDiagram.IsEven`. -/
theorem isEven_iff {γ : YoungDiagram} :
    IsEven γ ↔ ∀ i : ℕ, γ.rowLen (2 * i) = γ.rowLen (2 * i + 1) := by
  rw [IsEven]

/-- An even Young diagram has equal row lengths at `2 * i` and `2 * i + 1`. -/
theorem IsEven.rowLen_two_mul {γ : YoungDiagram} (h : IsEven γ) (i : ℕ) :
    γ.rowLen (2 * i) = γ.rowLen (2 * i + 1) :=
  isEven_iff.mp h i

/-- The empty Young diagram is even. -/
theorem isEven_bot : IsEven (⊥ : YoungDiagram) :=
  isEven_iff.mpr fun _ => by simp

private theorem even_iff_forall_two_mul_lt_iff (c : ℕ) :
    Even c ↔ ∀ i : ℕ, 2 * i < c ↔ 2 * i + 1 < c := by
  constructor
  · rintro ⟨k, hk⟩ i
    omega
  · intro h
    rcases Nat.even_or_odd c with hev | ⟨k, rfl⟩
    · exact hev
    · exfalso
      have hi := (h k).mp (by omega)
      omega

/-- **Column-parity characterization of even Young diagrams**: `γ` is even if and only if every
column length `γ.colLen j` is even. -/
theorem isEven_iff_forall_even_colLen {γ : YoungDiagram} :
    IsEven γ ↔ ∀ j : ℕ, Even (γ.colLen j) := by
  simp_rw [isEven_iff, even_iff_forall_two_mul_lt_iff]
  constructor
  · intro h j i
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h i]
  · intro h i
    refine le_antisymm ?_ (γ.rowLen_anti (2 * i) (2 * i + 1) (Nat.le_succ _))
    refine YoungDiagram.le_rowLen_of_forall_mem fun j hj => ?_
    exact YoungDiagram.mem_iff_lt_colLen.mpr
      ((h j i).mp (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)))

/-- An even Young diagram has even column length in every column. -/
theorem IsEven.even_colLen {γ : YoungDiagram} (h : IsEven γ) (j : ℕ) : Even (γ.colLen j) :=
  isEven_iff_forall_even_colLen.mp h j

/-- An even Young diagram has an even number of nonempty rows (`γ.colLen 0`). -/
theorem IsEven.even_colLen_zero {γ : YoungDiagram} (h : IsEven γ) : Even (γ.colLen 0) :=
  h.even_colLen 0

/-- Decidability of `PaperLib.YoungDiagram.IsEven` via bounded row-length checks up to
`γ.colLen 0`. -/
instance instDecidablePredIsEven : DecidablePred IsEven := fun γ =>
  decidable_of_iff (∀ i < γ.colLen 0, γ.rowLen (2 * i) = γ.rowLen (2 * i + 1)) <| by
    rw [isEven_iff]
    refine ⟨fun h i => ?_, fun h i _ => h i⟩
    by_cases hi : i < γ.colLen 0
    · exact h i hi
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- Concrete even-diagram witness: `(2, 2)` is an even Young diagram. -/
theorem isEven_twoTwo :
    IsEven (YoungDiagram.ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))) := by
  rw [isEven_iff]
  intro i
  rcases Nat.lt_or_ge i 1 with hi | hi
  · have hi0 : i = 0 := by omega
    subst hi0
    have h0 := YoungDiagram.rowLen_ofRowLensFin ![2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨0, by decide⟩
    have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨1, by decide⟩
    simpa using h0.trans h1.symm
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

/-- Concrete non-even-diagram witness: `(4, 3, 2, 1)` is not an even Young diagram. -/
theorem not_isEven_staircaseFourThreeTwoOne :
    ¬ IsEven (YoungDiagram.ofRowLensFin ![4, 3, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))) := by
  rw [isEven_iff]
  intro h
  have h0 := h 0
  simp only [mul_zero, zero_add] at h0
  have hL := YoungDiagram.rowLen_ofRowLensFin ![4, 3, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨0, by decide⟩
  have hR := YoungDiagram.rowLen_ofRowLensFin ![4, 3, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨1, by decide⟩
  have hL4 : ![4, 3, 2, 1] (⟨0, by decide⟩ : Fin 4) = 4 := rfl
  have hR3 : ![4, 3, 2, 1] (⟨1, by decide⟩ : Fin 4) = 3 := rfl
  change (YoungDiagram.ofRowLensFin ![4, 3, 2, 1] _).rowLen 0 = _ at hL
  change (YoungDiagram.ofRowLensFin ![4, 3, 2, 1] _).rowLen 1 = _ at hR
  omega

end PaperLib.YoungDiagram

namespace PaperLib.BoundedSSYT

open Finset
open TauCeti (BoundedSSYT)

/-! ### Nested horizontal-strip chains of bounded semistandard tableaux -/

section PrefixShape

variable {k : ℕ} {γ : YoungDiagram}

/-- The **prefix subdiagram** of a bounded semistandard tableau `T : BoundedSSYT k γ` at cutoff
`m : ℕ`: the cells `(i, j) ∈ γ` with `T.1 i j < m`. -/
def prefixShape (T : BoundedSSYT k γ) (m : ℕ) : YoungDiagram where
  cells := γ.cells.filter fun c => T.1 c.1 c.2 < m
  isLowerSet := by
    rintro c d hdc hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
    exact ⟨γ.isLowerSet hdc hc.1,
      lt_of_le_of_lt (SemistandardYoungTableau.entry_le_of_le T.1 hdc.1 hdc.2 hc.1) hc.2⟩

/-- Unfolds `PaperLib.BoundedSSYT.prefixShape` at cell membership. -/
@[simp, grind =]
theorem mem_prefixShape {T : BoundedSSYT k γ} {m i j : ℕ} :
    ((i, j) : ℕ × ℕ) ∈ prefixShape T m ↔ ((i, j) : ℕ × ℕ) ∈ γ ∧ T.1 i j < m := by
  rw [prefixShape]
  exact Finset.mem_filter

/-- The prefix subdiagram at cutoff `0` is empty. -/
@[simp]
theorem prefixShape_zero (T : BoundedSSYT k γ) : prefixShape T 0 = ⊥ := by
  ext ⟨i, j⟩
  simp [YoungDiagram.mem_cells]

/-- Above the alphabet bound `k ≤ m`, the prefix subdiagram equals the whole shape `γ`. -/
theorem prefixShape_eq_self {T : BoundedSSYT k γ} {m : ℕ} (hm : k ≤ m) :
    prefixShape T m = γ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_prefixShape, and_iff_left_iff_imp]
  intro h
  exact (T.entry_lt h).trans_le hm

/-- Prefix subdiagrams are monotone in the cutoff `m`. -/
theorem prefixShape_mono (T : BoundedSSYT k γ) : Monotone (prefixShape T) := by
  intro m₁ m₂ hm ⟨i, j⟩ h
  simp only [mem_prefixShape] at h ⊢
  exact ⟨h.1, h.2.trans_le hm⟩

/-- The prefix subdiagram `prefixShape T m` is contained in `γ`. -/
theorem prefixShape_le (T : BoundedSSYT k γ) (m : ℕ) : prefixShape T m ≤ γ := fun _ h =>
  (mem_prefixShape.mp h).1

/-- Consecutive prefix subdiagrams interlace: `(prefixShape T (m + 1)) / (prefixShape T m)` is a
horizontal strip. -/
theorem interlacedBy_prefixShape (T : BoundedSSYT k γ) (m : ℕ) :
    (prefixShape T (m + 1)).InterlacedBy (prefixShape T m) := by
  refine YoungDiagram.interlacedBy_iff.mpr fun i => ⟨?_, ?_⟩
  · refine YoungDiagram.le_rowLen_of_forall_mem fun j hj => ?_
    obtain ⟨hmem, hlt⟩ := mem_prefixShape.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
    have hup := γ.up_left_mem (Nat.le_succ i) le_rfl hmem
    exact mem_prefixShape.mpr ⟨hup, Nat.lt_of_lt_of_le (T.1.col_strict (Nat.lt_succ_self i) hmem)
      (Nat.lt_succ_iff.mp hlt)⟩
  · exact YoungDiagram.rowLen_le_of_le (prefixShape_mono T (Nat.le_succ m)) i

/-- At each step `m → m + 1`, the number of nonempty rows grows by at most `1`. -/
theorem colLen_zero_prefixShape_succ_le (T : BoundedSSYT k γ) (m : ℕ) :
    (prefixShape T (m + 1)).colLen 0 ≤ (prefixShape T m).colLen 0 + 1 := by
  by_contra h
  have hmem : ((prefixShape T m).colLen 0 + 1, 0) ∈ prefixShape T (m + 1) :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hprev := (interlacedBy_prefixShape T m).mem_of_lt (Nat.lt_succ_self _) hmem
  exact absurd (YoungDiagram.mem_iff_lt_colLen.mp hprev) (lt_irrefl _)

/-- **First-column threshold**: for any row `r < γ.colLen 0`, `r < (prefixShape T m).colLen 0` if
and only if the first-column entry `T.1 r 0` is strictly below `m`. -/
theorem lt_colLen_zero_prefixShape_iff {T : BoundedSSYT k γ} {r m : ℕ}
    (hr : r < γ.colLen 0) :
    r < (prefixShape T m).colLen 0 ↔ T.1 r 0 < m := by
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_prefixShape,
    and_iff_right (YoungDiagram.mem_iff_lt_colLen.mpr hr)]

/-- **First-column entry characterization via prefix lengths**: for `r < γ.colLen 0`, `T.1 r 0 = b`
if and only if `b < k`, `(prefixShape T (b + 1)).colLen 0 = r + 1`, and
`(prefixShape T b).colLen 0 = r`. -/
theorem apply_zero_eq_iff_colLen_zero_prefixShape {T : BoundedSSYT k γ} {r b : ℕ}
    (hr : r < γ.colLen 0) :
    T.1 r 0 = b ↔ b < k ∧ (prefixShape T (b + 1)).colLen 0 = r + 1 ∧
      (prefixShape T b).colLen 0 = r := by
  constructor
  · intro h
    have hb : b < k := h ▸ T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr hr)
    refine ⟨hb, ?_, ?_⟩
    · have h1 : r < (prefixShape T (b + 1)).colLen 0 :=
        (lt_colLen_zero_prefixShape_iff hr).mpr (by omega)
      have h2 : ¬ (r + 1 < (prefixShape T (b + 1)).colLen 0) := by
        intro hgt
        have hr1 : r + 1 < γ.colLen 0 :=
          hgt.trans_le (YoungDiagram.colLen_le_of_le (prefixShape_le T _) 0)
        have hlt := (lt_colLen_zero_prefixShape_iff hr1).mp hgt
        have hstrict := T.1.col_strict (Nat.lt_succ_self r) (YoungDiagram.mem_iff_lt_colLen.mpr hr1)
        rw [Nat.succ_eq_add_one] at hstrict
        omega
      omega
    · have h1 : ¬ (r < (prefixShape T b).colLen 0) := by
        rw [lt_colLen_zero_prefixShape_iff hr]
        omega
      have h2 : ∀ r' < r, r' < (prefixShape T b).colLen 0 := fun r' hr' => by
        rw [lt_colLen_zero_prefixShape_iff (hr'.trans hr)]
        exact (T.1.col_strict hr' (YoungDiagram.mem_iff_lt_colLen.mpr hr)).trans_eq h
      cases r with
      | zero => omega
      | succ r0 =>
        have := h2 r0 (Nat.lt_succ_self r0)
        omega
  · rintro ⟨_, hsucc, hcur⟩
    have hlt : T.1 r 0 < b + 1 := (lt_colLen_zero_prefixShape_iff hr).mp (by omega)
    have hge : ¬ (T.1 r 0 < b) := (lt_colLen_zero_prefixShape_iff hr).not.mp (by omega)
    omega

/-- **Adjacent first-column jump characterization**: for `1 ≤ r` and `r < γ.colLen 0`,
`T.1 (r - 1) 0 = a ∧ T.1 r 0 = b` if and only if `a < b < k`, `(prefixShape T a).colLen 0 = r - 1`,
`(prefixShape T (a + 1)).colLen 0 = r`, `(prefixShape T (b + 1)).colLen 0 = r + 1`, and the prefix
length remains `r` for `a ≤ x < b`. -/
theorem firstCol_jump_iff_colLen_zero_prefixShape {T : BoundedSSYT k γ} {r a b : ℕ}
    (hr1 : 1 ≤ r) (hr : r < γ.colLen 0) :
    (T.1 (r - 1) 0 = a ∧ T.1 r 0 = b) ↔
      a < b ∧ b < k ∧ (prefixShape T a).colLen 0 = r - 1 ∧
        (prefixShape T (a + 1)).colLen 0 = r ∧ (prefixShape T (b + 1)).colLen 0 = r + 1 ∧
        ∀ x, a ≤ x → x < b → (prefixShape T (x + 1)).colLen 0 = r := by
  have hrp : r - 1 < γ.colLen 0 := by omega
  constructor
  · rintro ⟨ha, hb⟩
    have hstrict := T.1.col_strict (show r - 1 < r by omega) (YoungDiagram.mem_iff_lt_colLen.mpr hr)
    have hba := (apply_zero_eq_iff_colLen_zero_prefixShape hrp).mp ha
    have hbb := (apply_zero_eq_iff_colLen_zero_prefixShape hr).mp hb
    rw [show r - 1 + 1 = r by omega] at hba
    refine ⟨by omega, hbb.1, hba.2.2, hba.2.1, hbb.2.1, fun x hax hxb => ?_⟩
    have hmono₁ : (prefixShape T (a + 1)).colLen 0 ≤ (prefixShape T (x + 1)).colLen 0 :=
      YoungDiagram.colLen_le_of_le (prefixShape_mono T (by omega)) 0
    have hmono₂ : (prefixShape T (x + 1)).colLen 0 ≤ (prefixShape T b).colLen 0 :=
      YoungDiagram.colLen_le_of_le (prefixShape_mono T (by omega)) 0
    omega
  · rintro ⟨hab, hbk, ha0, ha1, hb1, hflat⟩
    have hxb : (prefixShape T b).colLen 0 = r := by
      have := hflat (b - 1) (by omega) (by omega)
      rwa [show b - 1 + 1 = b by omega] at this
    have ha_eq := (apply_zero_eq_iff_colLen_zero_prefixShape hrp).mpr
      ⟨hab.trans hbk, by simpa [show r - 1 + 1 = r by omega] using ha1, ha0⟩
    have hb_eq := (apply_zero_eq_iff_colLen_zero_prefixShape hr).mpr ⟨hbk, hb1, hxb⟩
    exact ⟨ha_eq, hb_eq⟩

/-! #### Reconstruction from a nested interlacing chain -/

private theorem nested_le_of_le {k : ℕ} {d : ℕ → YoungDiagram}
    (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m)) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂)
    (h2k : m₂ ≤ k) : d m₁ ≤ d m₂ := by
  induction m₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    exact (ih (Nat.le_of_succ_le h2k)).trans (hstep m (Nat.lt_of_succ_le h2k)).le

private theorem card_filter_notMem_lt_iff {k : ℕ} {d : ℕ → YoungDiagram}
    (h0 : d 0 = ⊥) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m))
    {m i j : ℕ} (hm : m ≤ k) :
    #{m' ∈ range k | (i, j) ∉ d (m' + 1)} < m ↔ (i, j) ∈ d m := by
  cases m with
  | zero =>
    simp [h0]
  | succ m0 =>
    constructor
    · intro hcard
      by_contra hnot
      have hsub : range (m0 + 1) ⊆ {m' ∈ range k | (i, j) ∉ d (m' + 1)} := by
        intro m' hm'
        rw [mem_range] at hm'
        refine mem_filter.mpr ⟨mem_range.mpr (hm'.trans_le hm), fun hmem => hnot ?_⟩
        exact nested_le_of_le hstep (Nat.succ_le_of_lt hm') hm hmem
      have := card_le_card hsub
      rw [card_range] at this
      omega
    · intro hmem
      have hsub : {m' ∈ range k | (i, j) ∉ d (m' + 1)} ⊆ range m0 := by
        intro m' hm'
        rw [mem_filter, mem_range] at hm'
        refine mem_range.mpr (Nat.lt_of_not_le fun hle => hm'.2 ?_)
        exact nested_le_of_le hstep (Nat.succ_le_succ hle) (Nat.succ_le_of_lt hm'.1) hmem
      have := (card_le_card hsub).trans_eq (card_range m0)
      omega

/-- **Choice-free reconstruction of a bounded semistandard tableau from an interlacing chain**:
given `d : ℕ → YoungDiagram` with `d 0 = ⊥`, `d k = γ`, and `(d (m + 1)).InterlacedBy (d m)` for
every `m < k`, the entry at `(i, j) ∈ γ` counts how many steps `m < k` have `(i, j) ∉ d (m + 1)`
(equivalently, the unique `m < k` with `(i, j) ∈ d (m + 1) \ d m`). -/
def ofNestedInterlaced (k : ℕ) (γ : YoungDiagram) (d : ℕ → YoungDiagram)
    (h0 : d 0 = ⊥) (hk : d k = γ) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m)) :
    BoundedSSYT k γ :=
  ⟨{
    entry := fun i j => if (i, j) ∈ γ then #{m ∈ range k | (i, j) ∉ d (m + 1)} else 0
    row_weak' := fun {i j₁ j₂} hj hcell => by
      have h1 : (i, j₁) ∈ γ := γ.up_left_mem le_rfl hj.le hcell
      rw [ite_eq_left h1, ite_eq_left hcell]
      refine card_le_card fun m hm => ?_
      rw [mem_filter] at hm ⊢
      exact ⟨hm.1, fun hmem => hm.2 ((d (m + 1)).up_left_mem le_rfl hj.le hmem)⟩
    col_strict' := fun {i₁ i₂ j} hi hcell => by
      have h1 : (i₁, j) ∈ γ := γ.up_left_mem hi.le le_rfl hcell
      rw [ite_eq_left h1, ite_eq_left hcell]
      by_contra hle
      rw [not_lt] at hle
      set v := #{m ∈ range k | (i₁, j) ∉ d (m + 1)}
      have hv_lt : v < k := (card_filter_notMem_lt_iff h0 hstep le_rfl).mpr (hk ▸ h1)
      have hv_not : (i₁, j) ∉ d v := (card_filter_notMem_lt_iff h0 hstep hv_lt.le).not.mp
        (lt_irrefl v)
      have hv_mem : (i₂, j) ∈ d (v + 1) :=
        (card_filter_notMem_lt_iff h0 hstep hv_lt).mp (by omega)
      exact hv_not ((hstep v hv_lt).mem_of_lt hi hv_mem)
    zeros' := fun {_ _} h => ite_eq_right h
  }, fun i j h => by
    change (if (i, j) ∈ γ then #{m ∈ range k | (i, j) ∉ d (m + 1)} else 0) < k
    rw [ite_eq_left h]
    exact (card_filter_notMem_lt_iff h0 hstep le_rfl).mpr (hk ▸ h)⟩

/-- Unfolds `PaperLib.BoundedSSYT.ofNestedInterlaced` on cells of `γ`. -/
theorem ofNestedInterlaced_apply {k : ℕ} {γ : YoungDiagram} {d : ℕ → YoungDiagram}
    (h0 : d 0 = ⊥) (hk : d k = γ) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m))
    (i j : ℕ) :
    (ofNestedInterlaced k γ d h0 hk hstep).1 i j =
      if (i, j) ∈ γ then #{m ∈ range k | (i, j) ∉ d (m + 1)} else 0 := by
  rw [ofNestedInterlaced]
  rfl

/-- Threshold characterization of `ofNestedInterlaced`: for `m ≤ k` and `(i, j) ∈ γ`, the entry
is below `m` if and only if `(i, j) ∈ d m`. -/
theorem ofNestedInterlaced_apply_lt_iff {k : ℕ} {γ : YoungDiagram} {d : ℕ → YoungDiagram}
    (h0 : d 0 = ⊥) (hk : d k = γ) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m))
    {m i j : ℕ} (hm : m ≤ k) (hcell : (i, j) ∈ γ) :
    (ofNestedInterlaced k γ d h0 hk hstep).1 i j < m ↔ (i, j) ∈ d m := by
  rw [ofNestedInterlaced_apply, ite_eq_left hcell]
  exact card_filter_notMem_lt_iff h0 hstep hm

/-- The prefix subdiagrams of `ofNestedInterlaced k γ d` recover `d m` for every `m ≤ k`. -/
@[simp]
theorem prefixShape_ofNestedInterlaced {k : ℕ} {γ : YoungDiagram} {d : ℕ → YoungDiagram}
    (h0 : d 0 = ⊥) (hk : d k = γ) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m))
    {m : ℕ} (hm : m ≤ k) :
    prefixShape (ofNestedInterlaced k γ d h0 hk hstep) m = d m := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_prefixShape]
  constructor
  · rintro ⟨hγ, hlt⟩
    exact (ofNestedInterlaced_apply_lt_iff h0 hk hstep hm hγ).mp hlt
  · intro hdm
    have hγ : (i, j) ∈ γ := hk ▸ nested_le_of_le hstep hm le_rfl hdm
    exact ⟨hγ, (ofNestedInterlaced_apply_lt_iff h0 hk hstep hm hγ).mpr hdm⟩

/-- Reconstructing a tableau from its own prefix subdiagrams returns the original tableau. -/
@[simp]
theorem ofNestedInterlaced_prefixShape (T : BoundedSSYT k γ) :
    ofNestedInterlaced k γ (prefixShape T) (prefixShape_zero T) (prefixShape_eq_self le_rfl)
      (fun m _ => interlacedBy_prefixShape T m) = T := by
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  by_cases hij : (i, j) ∈ γ
  · have hlt : ∀ m ≤ k, ((ofNestedInterlaced k γ (prefixShape T) (prefixShape_zero T)
        (prefixShape_eq_self le_rfl) (fun m _ => interlacedBy_prefixShape T m)).1 i j < m ↔
        T.1 i j < m) := fun m hm => by
      rw [ofNestedInterlaced_apply_lt_iff _ _ _ hm hij, mem_prefixShape, and_iff_right hij]
    have h1 := T.entry_lt hij
    have h2 := (ofNestedInterlaced k γ (prefixShape T) (prefixShape_zero T)
      (prefixShape_eq_self le_rfl) (fun m _ => interlacedBy_prefixShape T m)).entry_lt hij
    set a := (ofNestedInterlaced k γ (prefixShape T) (prefixShape_zero T)
      (prefixShape_eq_self le_rfl) (fun m _ => interlacedBy_prefixShape T m)).1 i j
    have ha := (hlt a h2.le).not.mp (lt_irrefl a)
    have hb := (hlt (T.1 i j) h1.le).not.mpr (lt_irrefl (T.1 i j))
    omega
  · rw [ofNestedInterlaced_apply, ite_eq_right hij, T.1.zeros hij]

/-- **Content of a reconstructed tableau**: for every `m < k`, the multiplicity of letter `m` in
`ofNestedInterlaced k γ d` equals `(d (m + 1)).card - (d m).card`. -/
theorem content_ofNestedInterlaced {k : ℕ} {γ : YoungDiagram} {d : ℕ → YoungDiagram}
    (h0 : d 0 = ⊥) (hk : d k = γ) (hstep : ∀ m < k, (d (m + 1)).InterlacedBy (d m))
    {m : ℕ} (hm : m < k) :
    SemistandardYoungTableau.content (ofNestedInterlaced k γ d h0 hk hstep).1 m =
      (d (m + 1)).card - (d m).card := by
  rw [SemistandardYoungTableau.content_apply,
    ← Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (hstep m hm).le)]
  congr 1
  ext ⟨i, j⟩
  simp only [mem_filter, YoungDiagram.mem_cells, mem_sdiff]
  constructor
  · rintro ⟨hγ, hval⟩
    refine ⟨(ofNestedInterlaced_apply_lt_iff h0 hk hstep hm hγ).mp (by omega), ?_⟩
    exact (ofNestedInterlaced_apply_lt_iff h0 hk hstep hm.le hγ).not.mp (by omega)
  · rintro ⟨hm1, hm0⟩
    have hγ : (i, j) ∈ γ := hk ▸ nested_le_of_le hstep hm le_rfl hm1
    have hlt := (ofNestedInterlaced_apply_lt_iff h0 hk hstep hm hγ).mpr hm1
    have hge := (ofNestedInterlaced_apply_lt_iff h0 hk hstep hm.le hγ).not.mpr hm0
    exact ⟨hγ, by omega⟩

end PrefixShape

/-! ### Symplectic (King) tableaux -/

section Symplectic

variable {n : ℕ} {γ : YoungDiagram}

/-- A bounded semistandard tableau `G : BoundedSSYT (2 * n) γ` is **symplectic** (King tableau in
`{0, …, 2n - 1}`) if `2 * r ≤ G.1 r 0` for every row `r < γ.colLen 0` (`0`-indexed, corresponding
to `G(k, 1) ≥ 2k - 1` in `1`-indexed notation). -/
def IsSymplectic (G : BoundedSSYT (2 * n) γ) : Prop :=
  ∀ r : ℕ, r < γ.colLen 0 → 2 * r ≤ G.1 r 0

/-- Defining equivalence for `PaperLib.BoundedSSYT.IsSymplectic`. -/
theorem isSymplectic_iff {G : BoundedSSYT (2 * n) γ} :
    IsSymplectic G ↔ ∀ r : ℕ, r < γ.colLen 0 → 2 * r ≤ G.1 r 0 := by
  rw [IsSymplectic]

/-- Decidability of `PaperLib.BoundedSSYT.IsSymplectic` via bounded row checks. -/
instance instDecidablePredIsSymplectic :
    DecidablePred (IsSymplectic (n := n) (γ := γ)) := fun G =>
  decidable_of_iff (∀ r : Fin (γ.colLen 0), 2 * (r : ℕ) ≤ G.1 r 0) <| by
    rw [isSymplectic_iff]
    exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r r.isLt⟩

/-- **Subdiagram-length characterization of symplectic tableaux**: `G` is symplectic if and only if
`(prefixShape G (2 * r)).colLen 0 ≤ r` for every `r < γ.colLen 0`. -/
theorem isSymplectic_iff_colLen_zero_prefixShape (G : BoundedSSYT (2 * n) γ) :
    IsSymplectic G ↔ ∀ r : ℕ, r < γ.colLen 0 → (prefixShape G (2 * r)).colLen 0 ≤ r := by
  rw [isSymplectic_iff]
  refine forall₂_congr fun r hr => ?_
  rw [← not_lt, ← lt_colLen_zero_prefixShape_iff hr, not_lt]

/-- Every symplectic tableau in `BoundedSSYT (2 * n) γ` has at most `n` nonempty rows. -/
theorem IsSymplectic.colLen_zero_le {G : BoundedSSYT (2 * n) γ} (hG : IsSymplectic G) :
    γ.colLen 0 ≤ n := by
  rcases Nat.eq_zero_or_pos (γ.colLen 0) with h0 | hpos
  · omega
  · have hmem : (γ.colLen 0 - 1, 0) ∈ γ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hlt := G.entry_lt hmem
    have hsym := (isSymplectic_iff.mp hG) (γ.colLen 0 - 1) (by omega)
    omega

/-- **Watanabe's minimal symplectic violation**: if `G : BoundedSSYT (2 * n) γ` is not symplectic,
then there exists a unique minimal row index `r < γ.colLen 0` where `G.1 r 0 < 2 * r` (with
`2 * k ≤ G.1 k 0` for all `k < r`). Moreover `1 ≤ r`, `r < 2 * n`, `G.1 (r - 1) 0 = 2 * (r - 1)`,
and `G.1 r 0 = 2 * r - 1`. -/
theorem existsUnique_min_not_isSymplectic {G : BoundedSSYT (2 * n) γ} (hG : ¬ IsSymplectic G) :
    ∃! r : ℕ, r < γ.colLen 0 ∧ G.1 r 0 < 2 * r ∧ (∀ k < r, 2 * k ≤ G.1 k 0) ∧
      1 ≤ r ∧ r < 2 * n ∧ G.1 (r - 1) 0 = 2 * (r - 1) ∧ G.1 r 0 = 2 * r - 1 := by
  classical
  have hex : ∃ r : ℕ, r < γ.colLen 0 ∧ G.1 r 0 < 2 * r := by
    simpa [isSymplectic_iff] using hG
  let r := Nat.find hex
  have hr_spec : r < γ.colLen 0 ∧ G.1 r 0 < 2 * r := Nat.find_spec hex
  have hr_min : ∀ k < r, 2 * k ≤ G.1 k 0 := fun k hk => by
    have := Nat.find_min hex hk
    push Not at this
    exact this (hk.trans hr_spec.1)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have := hr_spec.2
    omega
  have hr_lt_2n : r < 2 * n := by
    have hle := SemistandardYoungTableau.le_entry G.1
      (YoungDiagram.mem_iff_lt_colLen.mpr hr_spec.1)
    have hlt := G.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr hr_spec.1)
    omega
  have hprev := hr_min (r - 1) (by omega)
  have hstrict := G.1.col_strict (show r - 1 < r by omega)
    (YoungDiagram.mem_iff_lt_colLen.mpr hr_spec.1)
  have heq_prev : G.1 (r - 1) 0 = 2 * (r - 1) := by omega
  have heq_cur : G.1 r 0 = 2 * r - 1 := by omega
  refine ⟨r, ⟨hr_spec.1, hr_spec.2, hr_min, hr_pos, hr_lt_2n, heq_prev, heq_cur⟩, ?_⟩
  rintro r' ⟨_, hlt', hmin', -⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hlt' (not_lt.mpr (hr_min r' hlt))
  · exact absurd hr_spec.2 (not_lt.mpr (hmin' r hlt))

/-- **Maximal symplectic violation row**: if `G : BoundedSSYT (2 * n) γ` is not symplectic, then
there exists a unique maximal row index `r < γ.colLen 0` where `G.1 r 0 < 2 * r`, satisfying
`1 ≤ r`. -/
theorem existsUnique_max_not_isSymplectic {G : BoundedSSYT (2 * n) γ} (hG : ¬ IsSymplectic G) :
    ∃! r : ℕ, r < γ.colLen 0 ∧ G.1 r 0 < 2 * r ∧
      (∀ k, r < k → k < γ.colLen 0 → 2 * k ≤ G.1 k 0) ∧ 1 ≤ r := by
  classical
  have hex : ∃ r : ℕ, r < γ.colLen 0 ∧ G.1 r 0 < 2 * r := by
    simpa [isSymplectic_iff] using hG
  obtain ⟨r₀, hr₀, hlt₀⟩ := hex
  let r := Nat.findGreatest (fun k => k < γ.colLen 0 ∧ G.1 k 0 < 2 * k) (γ.colLen 0)
  have hr_spec : r < γ.colLen 0 ∧ G.1 r 0 < 2 * r :=
    Nat.findGreatest_spec (P := fun k => k < γ.colLen 0 ∧ G.1 k 0 < 2 * k) hr₀.le ⟨hr₀, hlt₀⟩
  have hr_max : ∀ k, r < k → k < γ.colLen 0 → 2 * k ≤ G.1 k 0 := fun k hk hkc => by
    by_contra hlt
    rw [not_le] at hlt
    exact Nat.findGreatest_is_greatest
      (P := fun k => k < γ.colLen 0 ∧ G.1 k 0 < 2 * k) hk hkc.le ⟨hkc, hlt⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have := hr_spec.2
    omega
  refine ⟨r, ⟨hr_spec.1, hr_spec.2, hr_max, hr_pos⟩, ?_⟩
  rintro r' ⟨hr', hlt', hmax', -⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hr_spec.2 (not_lt.mpr (hmax' r hlt hr_spec.1))
  · exact absurd hlt' (not_lt.mpr (hr_max r' hlt hr'))

end Symplectic

/-! ### Concrete witnesses -/

section Witnesses

private def twoTwoShape : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))

private def staircaseShape : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![4, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

private def staircaseEntries : ℕ → ℕ → ℕ
  | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 5
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 6
  | 2, 0 => 5 | 2, 1 => 7
  | 3, 0 => 7
  | _, _ => 0

private def staircaseWitness : BoundedSSYT (2 * 4) staircaseShape :=
  ⟨{
    entry := staircaseEntries
    row_weak' := by
      intro i j₁ j₂ hj h2
      rw [staircaseShape, YoungDiagram.mem_ofRowLensFin_iff] at h2
      obtain ⟨hi, hj2⟩ := h2
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · have hlen : j₂ < 4 := by simpa using hj2
        rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) with rfl | rfl | rfl <;>
          rcases (by omega : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl <;> decide
      · have hlen : j₂ < 3 := by simpa using hj2
        rcases (by omega : j₁ = 0 ∨ j₁ = 1) with rfl | rfl <;>
          rcases (by omega : j₂ = 1 ∨ j₂ = 2) with rfl | rfl <;> decide
      · have hlen : j₂ < 2 := by simpa using hj2
        have hj1 : j₁ = 0 := by omega
        have hj2' : j₂ = 1 := by omega
        subst hj1; subst hj2'; decide
      · have hlen : j₂ < 1 := by simpa using hj2
        omega
    col_strict' := by
      intro i₁ i₂ j hi h2
      rw [staircaseShape, YoungDiagram.mem_ofRowLensFin_iff] at h2
      obtain ⟨hi2, hj2⟩ := h2
      rcases (by omega : i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3) with rfl | rfl | rfl
      · have hlen : j < 3 := by simpa using hj2
        have hi1 : i₁ = 0 := by omega
        subst hi1
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
      · have hlen : j < 2 := by simpa using hj2
        rcases (by omega : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
      · have hlen : j < 1 := by simpa using hj2
        have hj0 : j = 0 := by omega
        subst hj0
        rcases (by omega : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2) with rfl | rfl | rfl <;> decide
    zeros' := by
      intro i j h
      rw [staircaseShape, YoungDiagram.mem_ofRowLensFin_iff] at h
      push Not at h
      by_cases hi : i < 4
      · have hj := h hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · have h4 : 4 ≤ j := by simpa using hj
          rcases j with _ | _ | _ | _ | j <;> simp_all [staircaseEntries]
        · have h3 : 3 ≤ j := by simpa using hj
          rcases j with _ | _ | _ | j <;> simp_all [staircaseEntries]
        · have h2 : 2 ≤ j := by simpa using hj
          rcases j with _ | _ | j <;> simp_all [staircaseEntries]
        · have h1 : 1 ≤ j := by simpa using hj
          rcases j with _ | j <;> simp_all [staircaseEntries]
      · rcases i with _ | _ | _ | _ | i <;> first | omega | simp [staircaseEntries]
  }, by
    intro i j h
    rw [staircaseShape, YoungDiagram.mem_ofRowLensFin_iff] at h
    obtain ⟨hi, hj⟩ := h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · have h4 : j < 4 := by simpa using hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
    · have h3 : j < 3 := by simpa using hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
    · have h2 : j < 2 := by simpa using hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    · have h1 : j < 1 := by simpa using hj
      have hj0 : j = 0 := by omega
      subst hj0; decide⟩

private def twoTwoEntries : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 2
  | _, _ => 0

private def twoTwoWitness : BoundedSSYT (2 * 2) twoTwoShape :=
  ⟨{
    entry := twoTwoEntries
    row_weak' := by
      intro i j₁ j₂ hj h2
      rw [twoTwoShape, YoungDiagram.mem_ofRowLensFin_iff] at h2
      obtain ⟨hi, hj2⟩ := h2
      have hlen : j₂ < 2 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simpa using hj2
      have hj1 : j₁ = 0 := by omega
      have hj2' : j₂ = 1 := by omega
      subst hj1; subst hj2'
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
    col_strict' := by
      intro i₁ i₂ j hi h2
      rw [twoTwoShape, YoungDiagram.mem_ofRowLensFin_iff] at h2
      obtain ⟨hi2, hj2⟩ := h2
      have hi1 : i₁ = 0 := by omega
      have hi2' : i₂ = 1 := by omega
      have hlen : j < 2 := by subst hi2'; simpa using hj2
      subst hi1; subst hi2'
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    zeros' := by
      intro i j h
      rw [twoTwoShape, YoungDiagram.mem_ofRowLensFin_iff] at h
      push Not at h
      by_cases hi : i < 2
      · have hj := h hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          · have h2 : 2 ≤ j := by simpa using hj
            rcases j with _ | _ | j <;> simp_all [twoTwoEntries]
      · rcases i with _ | _ | i <;> first | omega | simp [twoTwoEntries]
  }, by
    intro i j h
    rw [twoTwoShape, YoungDiagram.mem_ofRowLensFin_iff] at h
    obtain ⟨hi, hj⟩ := h
    have hlen : j < 2 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simpa using hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide⟩

/-- Concrete symplectic-tableau witness on `(4, 3, 2, 1)` with alphabet `{0, …, 7}` (`1`-indexed
first column `3, 4, 6, 8`). -/
theorem isSymplectic_staircaseWitness :
    ∃ G : BoundedSSYT (2 * 4) (YoungDiagram.ofRowLensFin ![4, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))),
      IsSymplectic G ∧ G.1 0 0 = 2 ∧ G.1 1 0 = 3 ∧ G.1 2 0 = 5 ∧ G.1 3 0 = 7 := by
  refine ⟨staircaseWitness, isSymplectic_iff.mpr fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  have hcol : staircaseShape.colLen 0 ≤ 4 := YoungDiagram.colLen_ofRowLensFin_le _ _ 0
  have hr4 : r < 4 := hr.trans_le hcol
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Concrete non-symplectic-tableau witness on `(2, 2)` with alphabet `{0, …, 3}`
(`G(1, 0) = 1 < 2`). -/
theorem not_isSymplectic_twoTwoWitness :
    ∃ G : BoundedSSYT (2 * 2) (YoungDiagram.ofRowLensFin ![2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))),
      ¬ IsSymplectic G ∧ G.1 0 0 = 0 ∧ G.1 1 0 = 1 := by
  refine ⟨twoTwoWitness, fun h => ?_, rfl, rfl⟩
  have hcol : 1 < twoTwoShape.colLen 0 :=
    (YoungDiagram.lt_colLen_ofRowLensFin_iff _ _ (i := ⟨1, by decide⟩)).mpr (by decide)
  have h1 := (isSymplectic_iff.mp h) 1 hcol
  have hv : twoTwoWitness.1 1 0 = 1 := rfl
  omega

end Witnesses

end PaperLib.BoundedSSYT
