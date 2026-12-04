module

public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import PaperLib.Optimization.LinearProgramming.PivotDictionary
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Non-Strict Finite-Subset Lexicographic Order and the Criss-Cross Pivot Rule

This module develops two general combinatorial and linear-programming components for pivot-based
optimization and reverse search:

1. **Non-strict lexicographic order and sorted-list / minimum API on finite subsets
   (`Finset.lexLe`, `Finset.lexLt_iff_exists_forall_lt`, `Finset.lexLt_iff_sorted_list_lex`,
   `Finset.existsUnique_lexMin_of_nonempty`)**: building on `Finset.lexLt` from
   `PaperLib.Combinatorics.SetFamily.LexInitialSegment`, establishes the set-difference bound
   characterization `Finset.lexLt_iff_exists_forall_lt`, the reflexive closure `Finset.lexLe` with
   its total-order laws, equivalence of `Finset.lexLt` with `List.Lex (· < ·)` on sorted lists of
   equal-cardinality finite sets, and existence and uniqueness of the `Finset.lexLe`-minimum element
   in any nonempty finite family.
2. **The classical Terlaky–Wang Criss-Cross pivot-selection rule
   (`LinearProgramming.ccInfeasibleSet`, `LinearProgramming.crissCrossSelect`)**: deterministic
   minimum-index primal/dual pivot selection on `LinearProgramming.ObjectiveDictionary`, its exact
   primal/dual selection characterization, pivotability of selected pairs, termination at optimal
   dictionaries, and concrete `Fin 3` primal and dual selection witnesses over `ℚ`.

## Main declarations

- `Finset.lexLt_iff_exists_forall_lt`, `Finset.lexLe`, `Finset.lexLe_def`, `Finset.lexLe_iff`,
  `Finset.lexLe_refl`, `Finset.lexLe_antisymm`, `Finset.lexLe_trans`, `Finset.lexLe_total`,
  `Finset.lexLt_iff_sorted_list_lex`, `Finset.existsUnique_lexMin_of_nonempty`: set-difference bound
  and sorted-list characterizations of `Finset.lexLt`, reflexive closure `Finset.lexLe`, and unique
  minimum existence.
- `LinearProgramming.ccInfeasibleSet`, `LinearProgramming.mem_ccInfeasibleSet`,
  `LinearProgramming.ccInfeasibleSet_eq_empty_iff`: infeasible variable index set and optimality
  characterization.
- `LinearProgramming.crissCrossSelect`, `LinearProgramming.crissCrossSelect_eq_some_iff`,
  `LinearProgramming.isPivotable_of_crissCrossSelect_eq_some`,
  `LinearProgramming.crissCrossSelect_eq_none_of_isOptimalDict`,
  `LinearProgramming.exists_crissCrossSelect_primal_fin3`,
  `LinearProgramming.exists_crissCrossSelect_dual_fin3`: the Criss-Cross selection rule, its
  selection equivalence, and concrete `Fin 3` rational witnesses.
-/

public section

open scoped symmDiff

/-! ### 1. Non-strict lexicographic order and sorted-list / minimum API on finite subsets -/

namespace Finset

section LexOrder

variable {ι : Type*} [LinearOrder ι]

/-- Set-difference lower-bound characterization of `Finset.lexLt`: `A.lexLt B` holds if and only if
some `k ∈ A \ B` is strictly smaller than every element of `B \ A`. -/
theorem lexLt_iff_exists_forall_lt {A B : Finset ι} :
    A.lexLt B ↔ ∃ k ∈ A, k ∉ B ∧ ∀ x ∈ B, x ∉ A → k < x := by
  rw [lexLt_iff]
  constructor
  · rintro ⟨hne, hmA⟩
    set m := (A ∆ B).min' hne
    have hmB : m ∉ B := by
      rcases Finset.mem_symmDiff.mp (Finset.min'_mem (A ∆ B) hne) with ⟨_, hmB⟩ | ⟨_, hmA'⟩
      · exact hmB
      · exact (hmA' hmA).elim
    refine ⟨m, hmA, hmB, fun x hxB hxA ↦ ?_⟩
    have hx_mem : x ∈ A ∆ B := Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)
    exact (Finset.min'_le (A ∆ B) x hx_mem).lt_of_ne (fun hEq ↦ hxA (hEq ▸ hmA))
  · rintro ⟨k, hkA, hkB, hlt⟩
    have hne : (A ∆ B).Nonempty := ⟨k, Finset.mem_symmDiff.mpr (Or.inl ⟨hkA, hkB⟩)⟩
    refine ⟨hne, ?_⟩
    set m := (A ∆ B).min' hne
    have hm_le : m ≤ k := Finset.min'_le _ k (Finset.mem_symmDiff.mpr (Or.inl ⟨hkA, hkB⟩))
    rcases Finset.mem_symmDiff.mp (Finset.min'_mem (A ∆ B) hne) with ⟨hmA, _⟩ | ⟨hmB, hmA⟩
    · exact hmA
    · exact absurd (hm_le.trans_lt (hlt m hmB hmA)) (lt_irrefl _)

/-- Non-strict lexicographic order on finite subsets of a linearly ordered type. -/
def lexLe (A B : Finset ι) : Prop :=
  A = B ∨ A.lexLt B

theorem lexLe_def (A B : Finset ι) :
    A.lexLe B = (A = B ∨ A.lexLt B) := by rfl

@[grind =]
theorem lexLe_iff {A B : Finset ι} :
    A.lexLe B ↔ A = B ∨ A.lexLt B := Iff.rfl

/-- `Finset.lexLe` is reflexive. -/
theorem lexLe_refl (A : Finset ι) : A.lexLe A := Or.inl rfl

/-- `Finset.lexLe` is antisymmetric. -/
theorem lexLe_antisymm {A B : Finset ι} (hAB : A.lexLe B) (hBA : B.lexLe A) : A = B := by
  rcases hAB with rfl | hltAB
  · rfl
  · rcases hBA with rfl | hltBA
    · rfl
    · exact (lexLt_asymm hltAB hltBA).elim

/-- `Finset.lexLe` is transitive. -/
theorem lexLe_trans {A B C : Finset ι} (hAB : A.lexLe B) (hBC : B.lexLe C) : A.lexLe C := by
  rcases hAB with rfl | hltAB
  · exact hBC
  · rcases hBC with rfl | hltBC
    · exact Or.inr hltAB
    · exact Or.inr (lexLt_trans hltAB hltBC)

/-- `Finset.lexLe` is total. -/
theorem lexLe_total (A B : Finset ι) : A.lexLe B ∨ B.lexLe A := by
  rcases lexLt_trichotomous A B with hlt | hEq | hgt
  · exact Or.inl (Or.inr hlt)
  · exact Or.inl (Or.inl hEq)
  · exact Or.inr (Or.inr hgt)

private lemma list_lex_iff_exists {l₁ l₂ : List ι}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·)) (hlen : l₁.length = l₂.length) :
    List.Lex (· < ·) l₁ l₂ ↔ ∃ k ∈ l₁, k ∉ l₂ ∧ ∀ x ∈ l₂, x ∉ l₁ → k < x := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hp₁ hp₂
      rcases lt_trichotomy a b with hab | rfl | hba
      · have ha_not : a ∉ b :: t₂ := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hab.false
          · exact (hab.trans (hp₂.1 _ hm')).false
        refine ⟨fun _ ↦ ⟨a, List.mem_cons_self, ha_not, fun x hx _ ↦ ?_⟩,
          fun _ ↦ List.Lex.rel hab⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact hab.trans (hp₂.1 x hx')
      · rw [List.lex_cons_iff, ih hp₁.2 hp₂.2 hlen]
        constructor
        · rintro ⟨k, hk1, hk2, hlt⟩
          refine ⟨k, List.mem_cons_of_mem a hk1, fun hm ↦ ?_, fun x hx hx1 ↦ ?_⟩
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact (hp₁.1 k hk1).false
            · exact hk2 hm'
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd List.mem_cons_self hx1
            · exact hlt x hx' (fun hm ↦ hx1 (List.mem_cons_of_mem a hm))
        · rintro ⟨k, hk1, hk2, hlt⟩
          rcases List.mem_cons.mp hk1 with rfl | hk1'
          · exact absurd List.mem_cons_self hk2
          · refine ⟨k, hk1', fun hm ↦ hk2 (List.mem_cons_of_mem a hm), fun x hx hx1 ↦ ?_⟩
            exact hlt x (List.mem_cons_of_mem a hx) (fun hm ↦ by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact (hp₂.1 x hx).false
              · exact hx1 hm')
      · have hb_not : b ∉ a :: t₁ := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hba.false
          · exact (hba.trans (hp₁.1 _ hm')).false
        refine ⟨fun hlex ↦ ?_, fun ⟨k, hk1, _, hlt⟩ ↦ ?_⟩
        · cases hlex with
          | rel hab => exact absurd hba (not_lt_of_gt hab)
          | cons _ => exact absurd rfl hba.ne
        · have hbk : b < k := by
            rcases List.mem_cons.mp hk1 with rfl | hk1'
            · exact hba
            · exact hba.trans (hp₁.1 k hk1')
          exact absurd (hlt b List.mem_cons_self hb_not) (not_lt_of_gt hbk)

/-- Sorted-list characterization of `Finset.lexLt`: for finite sets `A` and `B` of equal
cardinality, `A.lexLt B` holds if and only if their sorted increasing lists satisfy
`List.Lex (· < ·)`. -/
theorem lexLt_iff_sorted_list_lex {A B : Finset ι} (hcard : A.card = B.card) :
    A.lexLt B ↔ List.Lex (· < ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) := by
  have hlen : (A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have hp₁ : (A.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort A).pairwise
  have hp₂ : (B.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort B).pairwise
  rw [list_lex_iff_exists hp₁ hp₂ hlen, lexLt_iff_exists_forall_lt]
  simp only [Finset.mem_sort]

/-- Every nonempty finite family of finite subsets of `ι` has a unique `lexLe`-minimum element. -/
theorem existsUnique_lexMin_of_nonempty (S : Finset (Finset ι)) (hS : S.Nonempty) :
    ∃! M, M ∈ S ∧ ∀ N ∈ S, M.lexLe N := by
  have hex : ∀ S : Finset (Finset ι), S.Nonempty → ∃ M ∈ S, ∀ N ∈ S, M.lexLe N := by
    refine Finset.cons_induction (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
    intro A T hAT ih _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · refine ⟨A, Finset.mem_cons_self A ∅, fun N hN ↦ ?_⟩
      rcases Finset.mem_cons.mp hN with rfl | hN0
      · exact lexLe_refl _
      · exact (Finset.notMem_empty N hN0).elim
    · obtain ⟨M, hMT, hminT⟩ := ih hT
      rcases lexLe_total A M with hAM | hMA
      · refine ⟨A, Finset.mem_cons_self A T, fun N hN ↦ ?_⟩
        rcases Finset.mem_cons.mp hN with rfl | hNT
        · exact lexLe_refl _
        · exact lexLe_trans hAM (hminT N hNT)
      · refine ⟨M, Finset.mem_cons_of_mem hMT, fun N hN ↦ ?_⟩
        rcases Finset.mem_cons.mp hN with rfl | hNT
        · exact hMA
        · exact hminT N hNT
  obtain ⟨M, hMS, hmin⟩ := hex S hS
  exact ⟨M, ⟨hMS, hmin⟩, fun M' ⟨hM'S, hmin'⟩ ↦ lexLe_antisymm (hmin' M hMS) (hmin M' hM'S)⟩

end LexOrder

end Finset

/-! ### 2. The classical Criss-Cross pivot-selection rule -/

namespace LinearProgramming

section CrissCrossInfeasible

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Zero K] [LinearOrder K]

/-- The infeasible index set of an objective dictionary `D`, consisting of basic indices with
negative constant-column entry and cobasic indices with positive objective-row entry. -/
def ccInfeasibleSet (D : ObjectiveDictionary ι K) : Finset ι :=
  Finset.univ.filter fun k ↦
    (k ∈ D.basis ∧ D.constCol k < 0) ∨ (k ∈ D.cobasis ∧ 0 < D.objRow k)

theorem ccInfeasibleSet_def (D : ObjectiveDictionary ι K) :
    ccInfeasibleSet D =
      Finset.univ.filter fun k ↦
        (k ∈ D.basis ∧ D.constCol k < 0) ∨ (k ∈ D.cobasis ∧ 0 < D.objRow k) := by rfl

@[simp, grind =]
theorem mem_ccInfeasibleSet {D : ObjectiveDictionary ι K} {k : ι} :
    k ∈ ccInfeasibleSet D ↔
      (k ∈ D.basis ∧ D.constCol k < 0) ∨ (k ∈ D.cobasis ∧ 0 < D.objRow k) := by
  simp [ccInfeasibleSet_def]

/-- An objective dictionary is optimal if and only if its Criss-Cross infeasible set is empty. -/
theorem ccInfeasibleSet_eq_empty_iff {D : ObjectiveDictionary ι K} :
    ccInfeasibleSet D = ∅ ↔ IsOptimalDict D := by
  rw [Finset.eq_empty_iff_forall_notMem, isOptimalDict_iff, isPrimalFeasibleDict_iff,
    isDualFeasibleDict_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
  · by_contra hlt; push Not at hlt
    exact h i (mem_ccInfeasibleSet.mpr (Or.inl ⟨hi, hlt⟩))
  · by_contra hlt; push Not at hlt
    exact h j (mem_ccInfeasibleSet.mpr (Or.inr ⟨hj, hlt⟩))
  · rintro ⟨hp, hd⟩ k hk
    rcases mem_ccInfeasibleSet.mp hk with ⟨hkb, hneg⟩ | ⟨hkc, hpos⟩
    · exact not_lt_of_ge (hp k hkb) hneg
    · exact not_lt_of_ge (hd k hkc) hpos

end CrissCrossInfeasible

section CrissCrossSelect

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Zero K] [LinearOrder K]

/-- The deterministic Terlaky–Wang Criss-Cross pivot-selection rule for an objective dictionary
`D`: picks the minimum index `k` in `ccInfeasibleSet D`; if `k ∈ D.basis`, selects `(k, min cols)`
for cobasic indices with `0 < D.coeff k j`; otherwise (`k ∈ D.cobasis`), selects `(min rows, k)`
for basic indices with `D.coeff i k < 0`; returns `none` when optimal or inconsistent. -/
def crissCrossSelect (D : ObjectiveDictionary ι K) : Option (ι × ι) :=
  if hk : (ccInfeasibleSet D).Nonempty then
    let k := (ccInfeasibleSet D).min' hk
    if k ∈ D.basis then
      let cols := D.cobasis.filter (fun j ↦ 0 < D.coeff k j)
      if hcols : cols.Nonempty then some (k, cols.min' hcols) else none
    else
      let rows := D.basis.filter (fun i ↦ D.coeff i k < 0)
      if hrows : rows.Nonempty then some (rows.min' hrows, k) else none
  else
    none

theorem crissCrossSelect_def (D : ObjectiveDictionary ι K) :
    crissCrossSelect D =
      if hk : (ccInfeasibleSet D).Nonempty then
        let k := (ccInfeasibleSet D).min' hk
        if k ∈ D.basis then
          let cols := D.cobasis.filter (fun j ↦ 0 < D.coeff k j)
          if hcols : cols.Nonempty then some (k, cols.min' hcols) else none
        else
          let rows := D.basis.filter (fun i ↦ D.coeff i k < 0)
          if hrows : rows.Nonempty then some (rows.min' hrows, k) else none
      else
        none := by rfl

/-- Characterization of when `crissCrossSelect D` returns `some (r, s)`, splitting into dual
pivots on a primal-infeasible row (`r ∈ D.basis`, `D.constCol r < 0`, `0 < D.coeff r s`) and
primal pivots on a dual-infeasible column (`s ∈ D.cobasis`, `0 < D.objRow s`,
`D.coeff r s < 0`). -/
theorem crissCrossSelect_eq_some_iff {D : ObjectiveDictionary ι K} {r s : ι} :
    crissCrossSelect D = some (r, s) ↔
      (r ∈ D.basis ∧ D.constCol r < 0 ∧ s ∈ D.cobasis ∧ 0 < D.coeff r s ∧
        (∀ k ∈ ccInfeasibleSet D, r ≤ k) ∧ (∀ j ∈ D.cobasis, 0 < D.coeff r j → s ≤ j)) ∨
      (s ∈ D.cobasis ∧ 0 < D.objRow s ∧ r ∈ D.basis ∧ D.coeff r s < 0 ∧
        (∀ k ∈ ccInfeasibleSet D, s ≤ k) ∧ (∀ i ∈ D.basis, D.coeff i s < 0 → r ≤ i)) := by
  constructor
  · intro h
    rw [crissCrossSelect_def] at h
    by_cases hk : (ccInfeasibleSet D).Nonempty
    · rw [dite_eq_left hk] at h
      set k := (ccInfeasibleSet D).min' hk
      by_cases hb : k ∈ D.basis
      · rw [ite_eq_left hb] at h
        by_cases hcols : (D.cobasis.filter (fun j ↦ 0 < D.coeff k j)).Nonempty
        · rw [dite_eq_left hcols] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hk_mem := mem_ccInfeasibleSet.mp (Finset.min'_mem _ hk)
          have hs_mem := Finset.mem_filter.mp (Finset.min'_mem _ hcols)
          have hconst : D.constCol k < 0 := hk_mem.elim And.right fun hc ↦
            absurd hc.1 (D.toDictionary.mem_basis_iff.mp hb)
          exact Or.inl ⟨hb, hconst, hs_mem.1, hs_mem.2, fun x hx ↦ Finset.min'_le _ x hx,
            fun j hj hp ↦ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, hp⟩)⟩
        · rw [dite_eq_right hcols] at h; cases h
      · rw [ite_eq_right hb] at h
        by_cases hrows : (D.basis.filter (fun i ↦ D.coeff i k < 0)).Nonempty
        · rw [dite_eq_left hrows] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hk_mem := mem_ccInfeasibleSet.mp (Finset.min'_mem _ hk)
          have hr_mem := Finset.mem_filter.mp (Finset.min'_mem _ hrows)
          have hcob : k ∈ D.cobasis ∧ 0 < D.objRow k := hk_mem.elim (fun h' ↦ absurd h'.1 hb) id
          exact Or.inr ⟨hcob.1, hcob.2, hr_mem.1, hr_mem.2, fun x hx ↦ Finset.min'_le _ x hx,
            fun i hi hn ↦ Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, hn⟩)⟩
        · rw [dite_eq_right hrows] at h; cases h
    · rw [dite_eq_right hk] at h; cases h
  · rintro (⟨hrb, hrc, hsc, hrs, hrmin, hsmin⟩ | ⟨hsc, hso, hrb, hrs, hsmin, hrmin⟩)
    · have hk : (ccInfeasibleSet D).Nonempty := ⟨r, mem_ccInfeasibleSet.mpr (Or.inl ⟨hrb, hrc⟩)⟩
      have hk_eq : (ccInfeasibleSet D).min' hk = r := le_antisymm
        (Finset.min'_le _ r (mem_ccInfeasibleSet.mpr (Or.inl ⟨hrb, hrc⟩)))
        (Finset.le_min' _ _ _ hrmin)
      have hcols : (D.cobasis.filter (fun j ↦ 0 < D.coeff r j)).Nonempty :=
        ⟨s, Finset.mem_filter.mpr ⟨hsc, hrs⟩⟩
      have hcols_eq : (D.cobasis.filter (fun j ↦ 0 < D.coeff r j)).min' hcols = s := le_antisymm
        (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hsc, hrs⟩))
        (Finset.le_min' _ _ _ fun j hj ↦
          hsmin j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
      rw [crissCrossSelect_def, dite_eq_left hk]
      simp only [hk_eq, hrb, ↓reduceIte, dite_eq_left hcols, hcols_eq]
    · have hk : (ccInfeasibleSet D).Nonempty := ⟨s, mem_ccInfeasibleSet.mpr (Or.inr ⟨hsc, hso⟩)⟩
      have hk_eq : (ccInfeasibleSet D).min' hk = s := le_antisymm
        (Finset.min'_le _ s (mem_ccInfeasibleSet.mpr (Or.inr ⟨hsc, hso⟩)))
        (Finset.le_min' _ _ _ hsmin)
      have hnotb : s ∉ D.basis := fun hb ↦ D.toDictionary.mem_basis_iff.mp hb hsc
      have hrows : (D.basis.filter (fun i ↦ D.coeff i s < 0)).Nonempty :=
        ⟨r, Finset.mem_filter.mpr ⟨hrb, hrs⟩⟩
      have hrows_eq : (D.basis.filter (fun i ↦ D.coeff i s < 0)).min' hrows = r := le_antisymm
        (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hrb, hrs⟩))
        (Finset.le_min' _ _ _ fun i hi ↦
          hrmin i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      rw [crissCrossSelect_def, dite_eq_left hk]
      simp only [hk_eq, hnotb, ↓reduceIte, dite_eq_left hrows, hrows_eq]

/-- Any pair `(r, s)` selected by the Criss-Cross rule on `D` is pivotable in `D.toDictionary`. -/
theorem isPivotable_of_crissCrossSelect_eq_some {D : ObjectiveDictionary ι K} {r s : ι}
    (h : crissCrossSelect D = some (r, s)) : IsPivotable D.toDictionary r s := by
  rw [crissCrossSelect_eq_some_iff] at h
  rcases h with ⟨hrb, _, hsc, hrs, _, _⟩ | ⟨hsc, _, hrb, hrs, _, _⟩
  · exact isPivotable_iff.mpr ⟨hrb, hsc, hrs.ne'⟩
  · exact isPivotable_iff.mpr ⟨hrb, hsc, hrs.ne⟩

/-- The Criss-Cross rule returns `none` on every optimal objective dictionary. -/
theorem crissCrossSelect_eq_none_of_isOptimalDict {D : ObjectiveDictionary ι K}
    (h : IsOptimalDict D) : crissCrossSelect D = none := by
  rw [crissCrossSelect_def]
  simp [ccInfeasibleSet_eq_empty_iff.mpr h]

end CrissCrossSelect

section Witnesses

/-- Concrete `Fin 3` rational witness where `crissCrossSelect` chooses a dual pivot `(0, 1)` on
a primal-infeasible basic row. -/
theorem exists_crissCrossSelect_primal_fin3 :
    ∃ D : ObjectiveDictionary (Fin 3) ℚ,
      crissCrossSelect D = some (0, 1) ∧ IsOptimalDict (D.pivot 0 1) := by
  let D : ObjectiveDictionary (Fin 3) ℚ :=
    ObjectiveDictionary.mk' {1, 2}
      (fun i ↦ if i = 0 then -2 else 0)
      (fun i j ↦ if i = 0 then (if j = 1 then 1 else if j = 2 then 1 else 0) else 0)
      0 (fun _ ↦ -1)
  have hcob : D.cobasis = {1, 2} := by simp [D]
  have hbas : D.toDictionary.basis = {0} := by rw [Dictionary.basis_def, hcob]; decide
  have hsel : crissCrossSelect D = some (0, 1) := by
    refine crissCrossSelect_eq_some_iff.mpr (Or.inl ⟨by rw [hbas]; decide, by simp [D],
      by rw [hcob]; decide, by simp [D], fun k _ ↦ Fin.zero_le k, fun j hj _ ↦ ?_⟩)
    rcases (by simpa [hcob] using hj : j = 1 ∨ j = 2) with rfl | rfl <;> decide
  have hp : IsPivotable D.toDictionary 0 1 := isPivotable_of_crissCrossSelect_eq_some hsel
  refine ⟨D, hsel, isOptimalDict_iff.mpr
    ⟨isPrimalFeasibleDict_iff.mpr fun i hi ↦ ?_, isDualFeasibleDict_iff.mpr fun j hj ↦ ?_⟩⟩
  · have hbas' : (D.pivot 0 1).basis = {1} := by
      rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_basis hp, hbas]; decide
    have hi1 : i = 1 := Finset.mem_singleton.mp (hbas' ▸ hi)
    subst hi1
    rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_constCol_entering hp]
    simp [D]
  · have hcob' : (D.pivot 0 1).cobasis = {0, 2} := by
      rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_cobasis hp, hcob]; decide
    rw [hcob'] at hj
    rcases (by simpa using hj : j = 0 ∨ j = 2) with rfl | rfl
    · rw [ObjectiveDictionary.pivot_objRow_entering hp]; simp [D]
    · rw [ObjectiveDictionary.pivot_objRow_other hp (by rw [hcob]; decide) (by decide)]
      simp [D]

/-- Concrete `Fin 3` rational witness where `crissCrossSelect` chooses a primal pivot `(2, 0)`
on a dual-infeasible cobasic column. -/
theorem exists_crissCrossSelect_dual_fin3 :
    ∃ D : ObjectiveDictionary (Fin 3) ℚ,
      crissCrossSelect D = some (2, 0) ∧ IsOptimalDict (D.pivot 2 0) := by
  let D : ObjectiveDictionary (Fin 3) ℚ :=
    ObjectiveDictionary.mk' {0, 1}
      (fun i ↦ if i = 2 then 2 else 0)
      (fun i j ↦ if i = 2 then (if j = 0 then -1 else 0) else 0)
      0 (fun j ↦ if j = 0 then 1 else -1)
  have hcob : D.cobasis = {0, 1} := by simp [D]
  have hbas : D.toDictionary.basis = {2} := by rw [Dictionary.basis_def, hcob]; decide
  have hsel : crissCrossSelect D = some (2, 0) := by
    refine crissCrossSelect_eq_some_iff.mpr (Or.inr ⟨by rw [hcob]; decide, by simp [D],
      by rw [hbas]; decide, by simp [D], fun k _ ↦ Fin.zero_le k, fun i hi _ ↦ ?_⟩)
    have hi2 : i = 2 := Finset.mem_singleton.mp (hbas ▸ hi)
    exact hi2.symm.le
  have hp : IsPivotable D.toDictionary 2 0 := isPivotable_of_crissCrossSelect_eq_some hsel
  refine ⟨D, hsel, isOptimalDict_iff.mpr
    ⟨isPrimalFeasibleDict_iff.mpr fun i hi ↦ ?_, isDualFeasibleDict_iff.mpr fun j hj ↦ ?_⟩⟩
  · have hbas' : (D.pivot 2 0).basis = {0} := by
      rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_basis hp, hbas]; decide
    have hi0 : i = 0 := Finset.mem_singleton.mp (hbas' ▸ hi)
    subst hi0
    rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_constCol_entering hp]
    simp [D]
  · have hcob' : (D.pivot 2 0).cobasis = {2, 1} := by
      rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_cobasis hp, hcob]; decide
    rw [hcob'] at hj
    rcases (by simpa using hj : j = 2 ∨ j = 1) with rfl | rfl
    · rw [ObjectiveDictionary.pivot_objRow_entering hp]; simp [D]
    · rw [ObjectiveDictionary.pivot_objRow_other hp (by rw [hcob]; decide) (by decide)]
      simp [D]

end Witnesses

end LinearProgramming
