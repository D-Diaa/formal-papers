module

public import PaperLib.Combinatorics.Matroid.Shelling.FlatInterval
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologyFacets.Basic
public import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Provan–Billera Lexicographic Shellability of the Matroid Independence Complex

This module establishes the Provan–Billera / Björner lexicographic shelling of the independence
complex `M.independenceComplex` of any finite matroid `M : Matroid α` on a linearly ordered ground
type `α`, identifies its restriction sets with internal non-activity, and deduces that the bases of
internal activity zero form a homology facet family realizing the sphere-bouquet homotopy type
`⋁_{T_M(0, 1)} S^{r - 1}`:

1. **Symmetric-difference / lexicographic basis order**: `Matroid.basisLt`, its strict total order
   properties (`Matroid.instIsStrictTotalOrderBasisLt`), and equivalence with `List.Lex` on sorted
   bases of equal cardinality (`Matroid.basisLt_iff_sort_lt`).
2. **Canonical Provan–Billera shelling order**: `Matroid.basisFinsets`, `Matroid.indepShellingCard`,
   and `Matroid.indepShellingOrder`, together with the shelling theorem
   `Matroid.isShellingOrder_indepShellingOrder` (via `Matroid.IsBase.symmetric_exchange`) and
   shellability `Matroid.isShellable_independenceComplex`.
3. **Restriction sets, internal activity, and homology facets**:
   `Matroid.mem_restrictionSet_indepShellingOrder_iff`,
   `Matroid.restrictionSet_indepShellingOrder_eq_self_iff`,
   `Matroid.natCard_spanningFacets_indepShellingOrder`, `Matroid.isHomologyFacets_indepComplex`,
   `Matroid.nonempty_homotopyEquiv_indepComplex_sphereBouquet`, and restriction conveniences for
   bundled flats `M ↾ (F : Set α)`.
4. **Concrete witnesses**: `Matroid.unif_two_three_indepShelling_witness` and
   `Matroid.unif_one_one_indepShelling_witness`.

## Main declarations

- `Matroid.basisLt`, `Matroid.basisLt_def`, `Matroid.basisLt_iff`, `Matroid.basisLt_irrefl`,
  `Matroid.basisLt_asymm`, `Matroid.basisLt_trans`, `Matroid.basisLt_trichotomy`,
  `Matroid.instIrreflBasisLt`, `Matroid.instAsymmBasisLt`, `Matroid.instIsTransBasisLt`,
  `Matroid.instTrichotomousBasisLt`, `Matroid.instIsStrictTotalOrderBasisLt`,
  `Matroid.basisLt_iff_sort_lt`, `Matroid.basisLt_insert_erase_of_lt`.
- `Matroid.basisFinsets`, `Matroid.basisFinsets_def`, `Matroid.mem_basisFinsets`,
  `Matroid.basisFinsets_nonempty`, `Matroid.indepShellingCard`, `Matroid.indepShellingCard_def`,
  `Matroid.indepShellingCard_pos`, `Matroid.instNeZeroIndepShellingCard`,
  `Matroid.indepShellingOrder`, `Matroid.indepShellingOrder_def`,
  `Matroid.indepShellingOrder_strictMono`, `Matroid.indepShellingOrder_lt_iff`,
  `Matroid.indepShellingOrder_injective`, `Matroid.indepShellingOrder_mem`,
  `Matroid.isBase_indepShellingOrder`, `Matroid.exists_indepShellingOrder_eq`,
  `Matroid.indepShellingOrder_card_eq_rank`, `Matroid.ofFacets_indepShellingOrder`,
  `Matroid.isShellingOrder_indepShellingOrder`, `Matroid.isShellable_independenceComplex`.
- `Matroid.mem_restrictionSet_indepShellingOrder_iff`,
  `Matroid.restrictionSet_indepShellingOrder_eq_self_iff`,
  `Matroid.natCard_spanningFacets_indepShellingOrder`, `Matroid.isHomologyFacets_indepComplex`,
  `Matroid.nonempty_homotopyEquiv_indepComplex_sphereBouquet`,
  `Matroid.contractibleSpace_indepComplex_of_eval_zero_one_eq_zero`.
- `Matroid.isShellingOrder_indepShellingOrder_restrict`,
  `Matroid.isShellable_indepComplex_restrict`, `Matroid.isHomologyFacets_indepComplex_restrict`,
  `Matroid.nonempty_homotopyEquiv_indepComplex_restrict_sphereBouquet`.
- `Matroid.unif_two_three_indepShelling_witness`, `Matroid.unif_one_one_indepShelling_witness`.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace Matroid

/-! ### 1. Symmetric-Difference / Lexicographic Basis Order -/

section BasisOrder

variable {α : Type*} [LinearOrder α]

/-- Strict lexicographic order on finite sets in a linear order, defined via the minimum element
of the symmetric difference `symmDiff B₁ B₂`: `basisLt B₁ B₂` holds when the smallest element
where `B₁` and `B₂` differ belongs to `B₁`. -/
def basisLt (B₁ B₂ : Finset α) : Prop :=
  ∃ a ∈ symmDiff B₁ B₂, a ∈ B₁ ∧ ∀ b ∈ symmDiff B₁ B₂, a ≤ b

/-- Definitional unfolding of `Matroid.basisLt`. -/
theorem basisLt_def (B₁ B₂ : Finset α) :
    basisLt B₁ B₂ ↔ ∃ a ∈ symmDiff B₁ B₂, a ∈ B₁ ∧ ∀ b ∈ symmDiff B₁ B₂, a ≤ b := Iff.rfl

/-- Set-difference characterization of `Matroid.basisLt`. -/
theorem basisLt_iff {B₁ B₂ : Finset α} :
    basisLt B₁ B₂ ↔ ∃ a ∈ B₁ \ B₂, ∀ b ∈ symmDiff B₁ B₂, a ≤ b := by
  rw [basisLt_def]
  constructor
  · rintro ⟨a, ha, ha₁, hle⟩
    have ha₂ : a ∉ B₂ := by
      rcases Finset.mem_symmDiff.mp ha with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h ha₁).elim
    exact ⟨a, Finset.mem_sdiff.mpr ⟨ha₁, ha₂⟩, hle⟩
  · rintro ⟨a, ha, hle⟩
    exact ⟨a, Finset.symmDiff_subset_sdiff ha, (Finset.mem_sdiff.mp ha).1, hle⟩

/-- Irreflexivity of `Matroid.basisLt`. -/
theorem basisLt_irrefl (B : Finset α) : ¬ basisLt B B := by
  rintro ⟨a, ha, -⟩
  simp at ha

/-- `Std.Irrefl` instance for `Matroid.basisLt`. -/
instance instIrreflBasisLt : Std.Irrefl (basisLt : Finset α → Finset α → Prop) :=
  ⟨basisLt_irrefl⟩

/-- Asymmetry of `Matroid.basisLt`. -/
theorem basisLt_asymm {B₁ B₂ : Finset α} (h₁₂ : basisLt B₁ B₂) : ¬ basisLt B₂ B₁ := by
  rintro h₂₁
  obtain ⟨a₁, ha₁, hle₁⟩ := basisLt_iff.mp h₁₂
  obtain ⟨a₂, ha₂, hle₂⟩ := basisLt_iff.mp h₂₁
  have hle₁₂ : a₁ ≤ a₂ := hle₁ a₂ (Finset.symmDiff_subset_sdiff' ha₂)
  have hle₂₁ : a₂ ≤ a₁ := hle₂ a₁ (Finset.symmDiff_subset_sdiff' ha₁)
  have heq : a₁ = a₂ := le_antisymm hle₁₂ hle₂₁
  exact (Finset.mem_sdiff.mp ha₁).2 (heq ▸ (Finset.mem_sdiff.mp ha₂).1)

/-- `Std.Asymm` instance for `Matroid.basisLt`. -/
instance instAsymmBasisLt : Std.Asymm (basisLt : Finset α → Finset α → Prop) :=
  ⟨fun _ _ ↦ basisLt_asymm⟩

/-- Transitivity of `Matroid.basisLt`. -/
theorem basisLt_trans {B₁ B₂ B₃ : Finset α}
    (h₁₂ : basisLt B₁ B₂) (h₂₃ : basisLt B₂ B₃) : basisLt B₁ B₃ := by
  obtain ⟨a₁, ha₁, hle₁⟩ := basisLt_iff.mp h₁₂
  obtain ⟨a₂, ha₂, hle₂⟩ := basisLt_iff.mp h₂₃
  have ha₁_sdiff : a₁ ∈ B₁ ∧ a₁ ∉ B₂ := Finset.mem_sdiff.mp ha₁
  have ha₂_sdiff : a₂ ∈ B₂ ∧ a₂ ∉ B₃ := Finset.mem_sdiff.mp ha₂
  have hne : a₁ ≠ a₂ := fun h ↦ ha₁_sdiff.2 (h ▸ ha₂_sdiff.1)
  have hsymm_iff : ∀ x : α,
      x ∈ symmDiff B₁ B₃ ↔
        (x ∈ symmDiff B₁ B₂ ∧ x ∉ symmDiff B₂ B₃) ∨
        (x ∉ symmDiff B₁ B₂ ∧ x ∈ symmDiff B₂ B₃) := fun x ↦ by
    simp only [Finset.mem_symmDiff]
    tauto
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have ha₁_not23 : a₁ ∉ symmDiff B₂ B₃ := fun h ↦ hlt.not_ge (hle₂ a₁ h)
    have ha₁_13 : a₁ ∈ symmDiff B₁ B₃ :=
      (hsymm_iff a₁).mpr (Or.inl ⟨Finset.symmDiff_subset_sdiff ha₁, ha₁_not23⟩)
    refine ⟨a₁, ha₁_13, ha₁_sdiff.1, fun b hb ↦ ?_⟩
    rcases (hsymm_iff b).mp hb with ⟨hb₁₂, _⟩ | ⟨_, hb₂₃⟩
    · exact hle₁ b hb₁₂
    · exact hlt.le.trans (hle₂ b hb₂₃)
  · have ha₂_not12 : a₂ ∉ symmDiff B₁ B₂ := fun h ↦ hlt.not_ge (hle₁ a₂ h)
    have ha₂_13 : a₂ ∈ symmDiff B₁ B₃ :=
      (hsymm_iff a₂).mpr (Or.inr ⟨ha₂_not12, Finset.symmDiff_subset_sdiff ha₂⟩)
    have ha₂_B₁ : a₂ ∈ B₁ := by
      rw [Finset.mem_symmDiff] at ha₂_not12
      tauto
    refine ⟨a₂, ha₂_13, ha₂_B₁, fun b hb ↦ ?_⟩
    rcases (hsymm_iff b).mp hb with ⟨hb₁₂, _⟩ | ⟨_, hb₂₃⟩
    · exact hlt.le.trans (hle₁ b hb₁₂)
    · exact hle₂ b hb₂₃

/-- `IsTrans` instance for `Matroid.basisLt`. -/
instance instIsTransBasisLt : IsTrans (Finset α) basisLt :=
  ⟨fun _ _ _ ↦ basisLt_trans⟩

/-- Trichotomy of `Matroid.basisLt`. -/
theorem basisLt_trichotomy (B₁ B₂ : Finset α) :
    basisLt B₁ B₂ ∨ B₁ = B₂ ∨ basisLt B₂ B₁ := by
  by_cases hEq : B₁ = B₂
  · exact Or.inr (Or.inl hEq)
  · have hne : (symmDiff B₁ B₂).Nonempty := Finset.symmDiff_nonempty.mpr hEq
    set a := (symmDiff B₁ B₂).min' hne
    have ha_mem : a ∈ symmDiff B₁ B₂ := Finset.min'_mem _ hne
    rcases Finset.mem_symmDiff.mp ha_mem with ⟨ha₁, _⟩ | ⟨ha₂, _⟩
    · exact Or.inl ⟨a, ha_mem, ha₁, fun b hb ↦ Finset.min'_le _ b hb⟩
    · refine Or.inr (Or.inr ⟨a, ?_, ha₂, fun b hb ↦ ?_⟩)
      · rwa [symmDiff_comm]
      · exact Finset.min'_le _ b (symmDiff_comm B₂ B₁ ▸ hb)

/-- `Std.Trichotomous` instance for `Matroid.basisLt`. -/
instance instTrichotomousBasisLt : Std.Trichotomous (basisLt : Finset α → Finset α → Prop) where
  trichotomous B₁ B₂ h₁₂ h₂₁ :=
    (basisLt_trichotomy B₁ B₂).elim (fun h ↦ (h₁₂ h).elim)
      (fun h ↦ h.elim id fun h' ↦ (h₂₁ h').elim)

/-- `Matroid.basisLt` is a strict total order on `Finset α`. -/
instance instIsStrictTotalOrderBasisLt : IsStrictTotalOrder (Finset α) basisLt where

/-- Swapping an element `b` for a strictly smaller element `a ∉ B` produces a strictly
`basisLt`-smaller finset `insert a (B.erase b)`. -/
theorem basisLt_insert_erase_of_lt {B : Finset α} {a b : α}
    (ha : a ∉ B) (hab : a < b) :
    basisLt (insert a (B.erase b)) B := by
  refine basisLt_iff.mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self a _, ha⟩, fun x hx ↦ ?_⟩
  rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase] at hx
  rcases hx with ⟨rfl | ⟨_, hxB⟩, hxnot⟩ | ⟨hxB, hxnot⟩
  · exact le_rfl
  · exact (hxnot hxB).elim
  · by_cases hxb : x = b
    · exact hxb ▸ hab.le
    · exact (hxnot (Or.inr ⟨hxb, hxB⟩)).elim

private lemma basisLt_toFinset_iff_lex_of_sortedLT :
    ∀ {l₁ l₂ : List α}, l₁.SortedLT → l₂.SortedLT → l₁.length = l₂.length →
      (basisLt l₁.toFinset l₂.toFinset ↔ List.Lex (· < ·) l₁ l₂)
  | [], [], _, _, _ => by
    simp only [List.toFinset_nil]
    exact ⟨fun h ↦ (basisLt_irrefl ∅ h).elim, fun h ↦ by cases h⟩
  | _ :: _, [], _, _, hlen => by simp at hlen
  | [], _ :: _, _, _, hlen => by simp at hlen
  | a₁ :: t₁, a₂ :: t₂, hs₁, hs₂, hlen => by
    have h₁ := List.sortedLT_cons.mp hs₁
    have h₂ := List.sortedLT_cons.mp hs₂
    have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
    have ha₁_not : a₁ ∉ t₁.toFinset := by
      simp only [List.mem_toFinset]
      exact fun ha ↦ (h₁.1 a₁ ha).ne rfl
    have ha₂_not : a₂ ∉ t₂.toFinset := by
      simp only [List.mem_toFinset]
      exact fun ha ↦ (h₂.1 a₂ ha).ne rfl
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have ha₁_not2 : a₁ ∉ (a₂ :: t₂).toFinset := by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        rintro (rfl | ha)
        · exact hlt.ne rfl
        · exact hlt.not_ge (h₂.1 a₁ ha).le
      have hLHS : basisLt (a₁ :: t₁).toFinset (a₂ :: t₂).toFinset := by
        refine basisLt_iff.mpr ⟨a₁, Finset.mem_sdiff.mpr ⟨by simp, ha₁_not2⟩, fun b hb ↦ ?_⟩
        rw [Finset.mem_symmDiff] at hb
        rcases hb with ⟨hb₁, _⟩ | ⟨hb₂, _⟩
        · simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hb₁
          rcases hb₁ with rfl | hb₁
          · exact le_rfl
          · exact (h₁.1 b hb₁).le
        · simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hb₂
          rcases hb₂ with rfl | hb₂
          · exact hlt.le
          · exact (hlt.trans (h₂.1 b hb₂)).le
      exact ⟨fun _ ↦ List.Lex.rel hlt, fun _ ↦ hLHS⟩
    · have hLHS_iff :
          basisLt (a₁ :: t₁).toFinset (a₁ :: t₂).toFinset ↔
            basisLt t₁.toFinset t₂.toFinset := by
        have hsymm_eq :
            symmDiff (a₁ :: t₁).toFinset (a₁ :: t₂).toFinset =
              symmDiff t₁.toFinset t₂.toFinset := by
          ext x
          simp only [List.toFinset_cons, Finset.mem_symmDiff, Finset.mem_insert]
          by_cases hxa : x = a₁
          · subst hxa; simp [ha₁_not, ha₂_not]
          · simp [hxa]
        rw [basisLt_def, basisLt_def, hsymm_eq]
        refine exists_congr fun b ↦ and_congr_right fun hb ↦ and_congr_left fun _ ↦ ?_
        have hba : b ≠ a₁ := by
          rintro rfl
          rw [Finset.mem_symmDiff] at hb
          rcases hb with ⟨h, _⟩ | ⟨h, _⟩
          · exact ha₁_not h
          · exact ha₂_not h
        simp [hba]
      rw [hLHS_iff, List.lex_cons_iff]
      exact basisLt_toFinset_iff_lex_of_sortedLT h₁.2 h₂.2 hlen'
    · have ha₂_not1 : a₂ ∉ (a₁ :: t₁).toFinset := by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        rintro (rfl | ha)
        · exact hgt.ne rfl
        · exact hgt.not_ge (h₁.1 a₂ ha).le
      have hrev : basisLt (a₂ :: t₂).toFinset (a₁ :: t₁).toFinset := by
        refine basisLt_iff.mpr ⟨a₂, Finset.mem_sdiff.mpr ⟨by simp, ha₂_not1⟩, fun b hb ↦ ?_⟩
        rw [Finset.mem_symmDiff] at hb
        rcases hb with ⟨hb₂, _⟩ | ⟨hb₁, _⟩
        · simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hb₂
          rcases hb₂ with rfl | hb₂
          · exact le_rfl
          · exact (h₂.1 b hb₂).le
        · simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hb₁
          rcases hb₁ with rfl | hb₁
          · exact hgt.le
          · exact (hgt.trans (h₁.1 b hb₁)).le
      have hnotLHS : ¬ basisLt (a₁ :: t₁).toFinset (a₂ :: t₂).toFinset :=
        fun h ↦ basisLt_asymm h hrev
      have hnotRHS : ¬ List.Lex (· < ·) (a₁ :: t₁) (a₂ :: t₂) := by
        intro h
        cases h with
        | rel hlt => exact hgt.not_gt hlt
        | cons _ => exact hgt.ne rfl
      exact ⟨fun h ↦ (hnotLHS h).elim, fun h ↦ (hnotRHS h).elim⟩

/-- On finsets of equal cardinality, `Matroid.basisLt B₁ B₂` coincides with standard lexicographic
comparison of the sorted lists `B₁.sort (· ≤ ·)` and `B₂.sort (· ≤ ·)`. -/
theorem basisLt_iff_sort_lt {B₁ B₂ : Finset α} (hcard : B₁.card = B₂.card) :
    basisLt B₁ B₂ ↔ List.Lex (· < ·) (B₁.sort (· ≤ ·)) (B₂.sort (· ≤ ·)) := by
  have h := basisLt_toFinset_iff_lex_of_sortedLT B₁.sortedLT_sort B₂.sortedLT_sort
    (by simp [hcard])
  simpa only [Finset.sort_toFinset] using h

end BasisOrder

/-! ### 2. Canonical Provan–Billera Shelling Order on `M.independenceComplex` -/

section IndepShellingOrder

variable {α : Type*}

/-- The finset of all finite bases of a finite matroid `M`. -/
noncomputable def basisFinsets (M : Matroid α) [M.Finite] : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun B ↦ M.IsBase (B : Set α)) (Classical.decPred _)
    M.ground_finite.toFinset.powerset

/-- Definitional formula for `Matroid.basisFinsets`. -/
theorem basisFinsets_def (M : Matroid α) [M.Finite] :
    M.basisFinsets = @Finset.filter (Finset α) (fun B ↦ M.IsBase (B : Set α))
      (Classical.decPred _) M.ground_finite.toFinset.powerset := rfl

/-- Membership in `M.basisFinsets` reduces to `M.IsBase (B : Set α)`. -/
@[simp, grind =]
theorem mem_basisFinsets {M : Matroid α} [M.Finite] {B : Finset α} :
    B ∈ M.basisFinsets ↔ M.IsBase (B : Set α) := by
  rw [basisFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  refine ⟨And.right, fun hB ↦ ⟨?_, hB⟩⟩
  rw [← Finset.coe_subset, M.ground_finite.coe_toFinset]
  exact hB.subset_ground

/-- Every finite matroid has a nonempty finset of bases. -/
theorem basisFinsets_nonempty (M : Matroid α) [M.Finite] : M.basisFinsets.Nonempty := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  refine ⟨hB.finite.toFinset, mem_basisFinsets.mpr ?_⟩
  rwa [hB.finite.coe_toFinset]

/-- The number of bases of a finite matroid `M`. -/
noncomputable def indepShellingCard (M : Matroid α) [M.Finite] : ℕ :=
  M.basisFinsets.card

/-- Definitional formula for `Matroid.indepShellingCard`. -/
theorem indepShellingCard_def (M : Matroid α) [M.Finite] :
    M.indepShellingCard = M.basisFinsets.card := rfl

/-- Every finite matroid has at least one base (`0 < M.indepShellingCard`). -/
theorem indepShellingCard_pos (M : Matroid α) [M.Finite] : 0 < M.indepShellingCard :=
  Finset.card_pos.mpr M.basisFinsets_nonempty

/-- `NeZero` instance for `M.indepShellingCard`. -/
instance instNeZeroIndepShellingCard (M : Matroid α) [M.Finite] :
    NeZero M.indepShellingCard :=
  ⟨M.indepShellingCard_pos.ne'⟩

/-- The canonical Provan–Billera shelling order enumerating all bases of a finite matroid `M` on
a linearly ordered ground type in strictly increasing `Matroid.basisLt` order. -/
noncomputable def indepShellingOrder [LinearOrder α] (M : Matroid α) [M.Finite] :
    Fin M.indepShellingCard → Finset α :=
  @Finset.orderEmbOfFin (Finset α)
    (@linearOrderOfSTO (Finset α) basisLt _ (Classical.decRel _))
    M.basisFinsets M.indepShellingCard rfl

/-- Definitional formula for `Matroid.indepShellingOrder`. -/
theorem indepShellingOrder_def [LinearOrder α] (M : Matroid α) [M.Finite] :
    M.indepShellingOrder =
      @Finset.orderEmbOfFin (Finset α)
        (@linearOrderOfSTO (Finset α) basisLt _ (Classical.decRel _))
        M.basisFinsets M.indepShellingCard rfl := rfl

/-- Order equivalence characterizing `basisLt` along `M.indepShellingOrder`. -/
theorem indepShellingOrder_lt_iff [LinearOrder α] {M : Matroid α} [M.Finite]
    {i j : Fin M.indepShellingCard} :
    basisLt (M.indepShellingOrder i) (M.indepShellingOrder j) ↔ i < j := by
  let _ : DecidableRel (basisLt (α := α)) := Classical.decRel _
  let ord : LinearOrder (Finset α) := linearOrderOfSTO basisLt
  exact @OrderEmbedding.lt_iff_lt (Fin M.indepShellingCard) (Finset α) _ ord.toPreorder
    (@Finset.orderEmbOfFin (Finset α) ord M.basisFinsets M.indepShellingCard rfl) i j

/-- `M.indepShellingOrder` is strictly increasing with respect to `Matroid.basisLt`. -/
theorem indepShellingOrder_strictMono [LinearOrder α] {M : Matroid α} [M.Finite]
    ⦃i j : Fin M.indepShellingCard⦄ (hij : i < j) :
    basisLt (M.indepShellingOrder i) (M.indepShellingOrder j) :=
  indepShellingOrder_lt_iff.mpr hij

/-- `M.indepShellingOrder` is injective. -/
theorem indepShellingOrder_injective [LinearOrder α] (M : Matroid α) [M.Finite] :
    Function.Injective M.indepShellingOrder := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ indepShellingOrder_strictMono hlt) (basisLt_irrefl _)
  · rfl
  · exact absurd (hij ▸ indepShellingOrder_strictMono hgt) (basisLt_irrefl _)

/-- Every term of `M.indepShellingOrder` lies in `M.basisFinsets`. -/
theorem indepShellingOrder_mem [LinearOrder α] (M : Matroid α) [M.Finite]
    (j : Fin M.indepShellingCard) : M.indepShellingOrder j ∈ M.basisFinsets := by
  let _ : DecidableRel (basisLt (α := α)) := Classical.decRel _
  let ord : LinearOrder (Finset α) := linearOrderOfSTO basisLt
  exact @Finset.orderEmbOfFin_mem (Finset α) ord M.basisFinsets M.indepShellingCard rfl j

/-- Every term of `M.indepShellingOrder` is a base of `M`. -/
theorem isBase_indepShellingOrder [LinearOrder α] (M : Matroid α) [M.Finite]
    (j : Fin M.indepShellingCard) : M.IsBase (M.indepShellingOrder j : Set α) :=
  mem_basisFinsets.mp (M.indepShellingOrder_mem j)

/-- Every finite base of `M` occurs at some index in `M.indepShellingOrder`. -/
theorem exists_indepShellingOrder_eq [LinearOrder α] {M : Matroid α} [M.Finite]
    {B : Finset α} (hB : M.IsBase (B : Set α)) :
    ∃ j : Fin M.indepShellingCard, M.indepShellingOrder j = B := by
  let _ : DecidableRel (basisLt (α := α)) := Classical.decRel _
  let ord : LinearOrder (Finset α) := linearOrderOfSTO basisLt
  have hBmem : B ∈ M.basisFinsets := mem_basisFinsets.mpr hB
  have hrange : (B : Finset α) ∈
      Set.range (@Finset.orderEmbOfFin (Finset α) ord M.basisFinsets M.indepShellingCard rfl) := by
    rw [@Finset.range_orderEmbOfFin (Finset α) ord M.basisFinsets M.indepShellingCard rfl]
    exact hBmem
  exact hrange

/-- Every term of `M.indepShellingOrder` has cardinality equal to `M.rank`. -/
theorem indepShellingOrder_card_eq_rank [LinearOrder α] (M : Matroid α) [M.Finite]
    (j : Fin M.indepShellingCard) : (M.indepShellingOrder j).card = M.rank := by
  rw [← Set.ncard_coe_finset, (M.isBase_indepShellingOrder j).ncard_eq_rank]

/-- The facet-generated precomplex of `M.indepShellingOrder` coincides with
`M.independenceComplex`. -/
theorem ofFacets_indepShellingOrder [LinearOrder α] (M : Matroid α) [M.Finite] :
    ofFacets M.indepShellingOrder = M.independenceComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacets_iff, mem_independenceComplex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hσ ↦ ?_⟩
  · rintro ⟨j, hσj⟩
    exact (M.isBase_indepShellingOrder j).indep.subset (Finset.coe_subset.mpr hσj)
  · obtain ⟨B, hB, hσB⟩ := hσ.exists_isBase_superset
    let Bf : Finset α := hB.finite.toFinset
    have hBf_coe : (Bf : Set α) = B := hB.finite.coe_toFinset
    obtain ⟨j, hj⟩ := exists_indepShellingOrder_eq (M := M) (hBf_coe.symm ▸ hB)
    refine ⟨j, Finset.coe_subset.mp ?_⟩
    rw [hj, hBf_coe]
    exact hσB

/-- **Provan–Billera / Björner shelling theorem**: for any finite matroid `M` of rank `≥ 1` on a
linearly ordered ground type, `M.indepShellingOrder` is a shelling order of dimension `M.rank - 1`
for `M.independenceComplex`. -/
theorem isShellingOrder_indepShellingOrder [LinearOrder α] (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) :
    IsShellingOrder (M.rank - 1) M.indepShellingOrder := by
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [M.indepShellingOrder_card_eq_rank j]
    omega
  · have hlt : basisLt (M.indepShellingOrder i) (M.indepShellingOrder j) :=
      indepShellingOrder_strictMono hij
    obtain ⟨a, ha_sdiff, ha_min⟩ := basisLt_iff.mp hlt
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.mp ha_sdiff
    have hB₁ : M.IsBase (M.indepShellingOrder i : Set α) := M.isBase_indepShellingOrder i
    have hB₂ : M.IsBase (M.indepShellingOrder j : Set α) := M.isBase_indepShellingOrder j
    obtain ⟨b, ⟨hb₂, hb₁⟩, _, hB₃⟩ := hB₁.symmetric_exchange hB₂ ⟨ha₁, ha₂⟩
    let B₃ : Finset α := insert a ((M.indepShellingOrder j).erase b)
    have hB₃_coe : (B₃ : Set α) = insert a ((M.indepShellingOrder j : Set α) \ {b}) := by
      rw [Finset.coe_insert, Finset.coe_erase]
    have hB₃_base : M.IsBase (B₃ : Set α) := hB₃_coe ▸ hB₃
    obtain ⟨k, hk⟩ := exists_indepShellingOrder_eq hB₃_base
    have hab_ne : a ≠ b := fun h ↦ ha₂ (h ▸ hb₂)
    have ha_le_b : a ≤ b :=
      ha_min b (Finset.symmDiff_subset_sdiff' (Finset.mem_sdiff.mpr ⟨hb₂, hb₁⟩))
    have hlt_ab : a < b := lt_of_le_of_ne ha_le_b hab_ne
    have hlt_kj : basisLt B₃ (M.indepShellingOrder j) :=
      basisLt_insert_erase_of_lt ha₂ hlt_ab
    have hkj : k < j := indepShellingOrder_lt_iff.mp (hk.symm ▸ hlt_kj)
    have hker : M.indepShellingOrder k ∩ M.indepShellingOrder j =
        (M.indepShellingOrder j).erase b := by
      rw [hk]
      ext x
      simp only [B₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hx, hxj⟩ ↦ ⟨fun hxb ↦ (hx.elim (fun hxa ↦ ha₂ (hxa ▸ hxj))
        (fun h ↦ h.1 hxb)), hxj⟩,
        fun ⟨hxb, hxj⟩ ↦ ⟨Or.inr ⟨hxb, hxj⟩, hxj⟩⟩
    have hsub : M.indepShellingOrder i ∩ M.indepShellingOrder j ⊆
        M.indepShellingOrder k ∩ M.indepShellingOrder j := by
      rw [hker]
      intro x hx
      obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun hxb ↦ hb₁ (hxb ▸ hxi), hxj⟩
    exact ⟨k, b, hkj, hb₂, hsub, hker⟩

/-- For any finite matroid `M` of rank `≥ 1`, its independence complex `M.independenceComplex` is
shellable of dimension `M.rank - 1`. -/
theorem isShellable_independenceComplex (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    M.independenceComplex.IsShellable (M.rank - 1) := by
  classical
  let ord : LinearOrder α := linearOrderOfSTO WellOrderingRel
  exact isShellable_iff.mpr ⟨@indepShellingCard α M _, @indepShellingOrder α ord M _,
    @isShellingOrder_indepShellingOrder α ord M _ hr,
    (@ofFacets_indepShellingOrder α ord M _).symm⟩

end IndepShellingOrder

/-! ### 3. Restriction Sets, Internal Activity, Homology Facets, and Sphere Bouquets -/

section HomologyFacetsAndTutte

variable {α : Type*}

/-- **Restriction set equals internal non-activity**: in the Provan–Billera shelling order of `M`,
an element `e` belongs to `restrictionSet M.indepShellingOrder j` iff `e ∈ M.indepShellingOrder j`
and `e` is not internally active in `M.indepShellingOrder j`. -/
theorem mem_restrictionSet_indepShellingOrder_iff [LinearOrder α] (M : Matroid α) [M.Finite]
    (j : Fin M.indepShellingCard) (e : α) :
    e ∈ restrictionSet M.indepShellingOrder j ↔
      e ∈ M.indepShellingOrder j ∧
        ¬ M.IsInternallyActive (M.indepShellingOrder j : Set α) e := by
  rw [mem_restrictionSet_iff_erase_subset]
  refine and_congr_right fun hej ↦ ?_
  have hB : M.IsBase (M.indepShellingOrder j : Set α) := M.isBase_indepShellingOrder j
  rw [isInternallyActive_iff]
  push Not
  have hmem_coe : e ∈ (M.indepShellingOrder j : Set α) := hej
  have hrank_pos : 0 < M.rank := by
    rw [← M.indepShellingOrder_card_eq_rank j]
    exact Finset.card_pos.mpr ⟨e, hej⟩
  simp only [hmem_coe, true_imp_iff]
  constructor
  · rintro ⟨i, hij, hsub⟩
    have hlt : basisLt (M.indepShellingOrder i) (M.indepShellingOrder j) :=
      indepShellingOrder_strictMono hij
    have hBi : M.IsBase (M.indepShellingOrder i : Set α) := M.isBase_indepShellingOrder i
    have he_not : e ∉ M.indepShellingOrder i := by
      intro hei
      have hsub_full : M.indepShellingOrder j ⊆ M.indepShellingOrder i := by
        rw [← Finset.insert_erase hej]
        exact Finset.insert_subset hei hsub
      have heq : M.indepShellingOrder j = M.indepShellingOrder i :=
        Finset.coe_injective (hB.eq_of_subset_isBase hBi (Finset.coe_subset.mpr hsub_full))
      exact hij.ne (M.indepShellingOrder_injective heq.symm)
    have hcard_i : (M.indepShellingOrder i).card = M.rank :=
      M.indepShellingOrder_card_eq_rank i
    have hcard_j : (M.indepShellingOrder j).card = M.rank :=
      M.indepShellingOrder_card_eq_rank j
    have hcard_sdiff : (M.indepShellingOrder i \ (M.indepShellingOrder j).erase e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hej, hcard_i, hcard_j]
      omega
    obtain ⟨f, hsf⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hf_mem : f ∈ M.indepShellingOrder i \ (M.indepShellingOrder j).erase e := by
      rw [hsf]; exact Finset.mem_singleton_self f
    obtain ⟨hfi, hf_not_er⟩ := Finset.mem_sdiff.mp hf_mem
    have hfe : f ≠ e := fun h ↦ he_not (h ▸ hfi)
    have hfj : f ∉ M.indepShellingOrder j := fun hfj ↦
      hf_not_er (Finset.mem_erase.mpr ⟨hfe, hfj⟩)
    obtain ⟨a, ha_sdiff, ha_min⟩ := basisLt_iff.mp hlt
    obtain ⟨hai, haj⟩ := Finset.mem_sdiff.mp ha_sdiff
    have ha_er : a ∉ (M.indepShellingOrder j).erase e := fun h ↦
      haj (Finset.erase_subset e _ h)
    have ha_eq : a = f := Finset.mem_singleton.mp
      (hsf ▸ Finset.mem_sdiff.mpr ⟨hai, ha_er⟩)
    have he_sdiff : e ∈ symmDiff (M.indepShellingOrder i) (M.indepShellingOrder j) :=
      Finset.symmDiff_subset_sdiff' (Finset.mem_sdiff.mpr ⟨hej, he_not⟩)
    have hfe_lt : f < e := lt_of_le_of_ne (ha_eq ▸ ha_min e he_sdiff) hfe
    refine ⟨f, hBi.subset_ground hfi, hfe_lt, ?_⟩
    have hset_eq : insert f ((M.indepShellingOrder j : Set α) \ {e}) =
        (M.indepShellingOrder i : Set α) := by
      rw [← Finset.coe_erase, ← Finset.coe_insert, Finset.coe_inj]
      refine Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hfi hsub) ?_
      rw [Finset.card_insert_of_notMem hf_not_er, Finset.card_erase_of_mem hej, hcard_i, hcard_j]
      omega
    rwa [hset_eq]
  · rintro ⟨f, _, hfe, hBf⟩
    have hfj : f ∉ M.indepShellingOrder j := by
      intro hfj
      have hsub : insert f ((M.indepShellingOrder j : Set α) \ {e}) ⊂
          (M.indepShellingOrder j : Set α) := by
        refine ssubset_iff_subset_ne.mpr ⟨insert_subset hfj sdiff_subset, fun heq ↦ ?_⟩
        have he_in : e ∈ insert f ((M.indepShellingOrder j : Set α) \ {e}) :=
          heq.symm ▸ hmem_coe
        rcases he_in with h | ⟨_, hne⟩
        · exact hfe.ne h.symm
        · exact hne rfl
      exact hB.not_isBase_of_ssubset hsub hBf
    let B' : Finset α := insert f ((M.indepShellingOrder j).erase e)
    have hB'_coe : (B' : Set α) = insert f ((M.indepShellingOrder j : Set α) \ {e}) := by
      rw [Finset.coe_insert, Finset.coe_erase]
    have hB'_base : M.IsBase (B' : Set α) := hB'_coe ▸ hBf
    obtain ⟨i, hi⟩ := exists_indepShellingOrder_eq hB'_base
    have hlt_ij : basisLt B' (M.indepShellingOrder j) :=
      basisLt_insert_erase_of_lt hfj hfe
    have hij : i < j := indepShellingOrder_lt_iff.mp (hi.symm ▸ hlt_ij)
    exact ⟨i, hij, hi ▸ Finset.subset_insert f _⟩

/-- A facet `M.indepShellingOrder j` is spanning (`restrictionSet M.indepShellingOrder j =
M.indepShellingOrder j`) iff its internal activity in `M` is `0`. -/
theorem restrictionSet_indepShellingOrder_eq_self_iff [LinearOrder α] (M : Matroid α) [M.Finite]
    (j : Fin M.indepShellingCard) :
    restrictionSet M.indepShellingOrder j = M.indepShellingOrder j ↔
      M.internalActivity (M.indepShellingOrder j : Set α) = 0 := by
  have hfin : {e : α | M.IsInternallyActive (M.indepShellingOrder j : Set α) e}.Finite :=
    (M.indepShellingOrder j).finite_toSet.subset fun _ he ↦ he.1
  rw [internalActivity_def, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro heq e he_act
    have hej : e ∈ M.indepShellingOrder j := he_act.1
    have heR : e ∈ restrictionSet M.indepShellingOrder j := heq ▸ hej
    exact ((M.mem_restrictionSet_indepShellingOrder_iff j e).mp heR).2 he_act
  · intro hnone
    refine Finset.Subset.antisymm (restrictionSet_subset _ _) fun e hej ↦ ?_
    exact (M.mem_restrictionSet_indepShellingOrder_iff j e).mpr ⟨hej, hnone e⟩

/-- The number of spanning facets in the Provan–Billera shelling order equals `T_M(0, 1)`. -/
theorem natCard_spanningFacets_indepShellingOrder [LinearOrder α] (M : Matroid α) [M.Finite] :
    (Nat.card {j : Fin M.indepShellingCard //
        restrictionSet M.indepShellingOrder j = M.indepShellingOrder j} : ℤ) =
      MvPolynomial.eval ![0, 1] M.tuttePoly := by
  rw [eval_zero_one_tuttePoly_eq_ncard_internalActivity]
  let S := {j : Fin M.indepShellingCard //
    restrictionSet M.indepShellingOrder j = M.indepShellingOrder j}
  let T := {B : Set α | M.IsBase B ∧ M.internalActivity B = 0}
  let e : S ≃ T := Equiv.ofBijective
    (fun j ↦ ⟨(M.indepShellingOrder j.1 : Set α),
      M.isBase_indepShellingOrder j.1,
      (M.restrictionSet_indepShellingOrder_eq_self_iff j.1).mp j.2⟩)
    ⟨fun j₁ j₂ h ↦ Subtype.ext (M.indepShellingOrder_injective
      (Finset.coe_injective (congrArg Subtype.val h))),
     fun ⟨B, hB, hIA⟩ ↦ by
      let Bf : Finset α := hB.finite.toFinset
      have hBf_coe : (Bf : Set α) = B := hB.finite.coe_toFinset
      obtain ⟨j, hj⟩ := exists_indepShellingOrder_eq (M := M) (hBf_coe.symm ▸ hB)
      have hj_coe : (M.indepShellingOrder j : Set α) = B := hj.symm ▸ hBf_coe
      refine ⟨⟨j, (M.restrictionSet_indepShellingOrder_eq_self_iff j).mpr (hj_coe ▸ hIA)⟩,
        Subtype.ext hj_coe⟩⟩
  rw [Nat.card_congr e, Nat.card_coe_set_eq]

/-- For a finite matroid `M` of rank `≥ 1` on a linearly ordered ground type, the finite bases of
internal activity zero form a homology facet family of `M.independenceComplex`. -/
theorem isHomologyFacets_indepComplex [LinearOrder α] (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) :
    M.independenceComplex.IsHomologyFacets
      {B : Finset α | M.IsBase (B : Set α) ∧ M.internalActivity (B : Set α) = 0} := by
  have hB_eq :
      {σ : Finset α | ∃ j : Fin M.indepShellingCard,
          restrictionSet M.indepShellingOrder j = M.indepShellingOrder j ∧
            M.indepShellingOrder j = σ} =
        {B : Finset α | M.IsBase (B : Set α) ∧ M.internalActivity (B : Set α) = 0} := by
    ext B
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hjR, rfl⟩
      exact ⟨M.isBase_indepShellingOrder j,
        (M.restrictionSet_indepShellingOrder_eq_self_iff j).mp hjR⟩
    · rintro ⟨hB, hIA⟩
      obtain ⟨j, hj⟩ := exists_indepShellingOrder_eq hB
      exact ⟨j, (M.restrictionSet_indepShellingOrder_eq_self_iff j).mpr (hj ▸ hIA), hj⟩
  rw [← M.ofFacets_indepShellingOrder, ← hB_eq]
  exact (M.isShellingOrder_indepShellingOrder hr).isHomologyFacets_ofFacets
    M.indepShellingCard_pos

/-- **Björner's homotopy-type theorem for matroid independence complexes**: for any finite matroid
`M` of rank `≥ 1` (over `[DecidableEq α]`), the geometric realization of `M.independenceComplex` is
homotopy equivalent to a bouquet of `T_M(0, 1)` spheres of dimension `M.rank - 1`. -/
theorem nonempty_homotopyEquiv_indepComplex_sphereBouquet [DecidableEq α] (M : Matroid α)
    [M.Finite] (hr : 1 ≤ M.rank) :
    Nonempty (AbstractSimplicialComplex.Realization M.independenceComplex.vertexComplex ≃ₕ
      TopCat.sphereBouquet (MvPolynomial.eval ![0, 1] M.tuttePoly).toNat (M.rank - 1)) := by
  classical
  let ord : LinearOrder α := linearOrderOfSTO WellOrderingRel
  have hof := @ofFacets_indepShellingOrder α ord M _
  have hshell := @isShellingOrder_indepShellingOrder α ord M _ hr
  have heq_card :
      Nat.card {j : Fin (@indepShellingCard α M _) //
        restrictionSet (@indepShellingOrder α ord M _) j =
          @indepShellingOrder α ord M _ j} =
        (MvPolynomial.eval ![0, 1] M.tuttePoly).toNat := by
    rw [← @natCard_spanningFacets_indepShellingOrder α ord M _, Int.toNat_natCast]
  have hres := hshell.nonempty_homotopyEquiv_sphereBouquet_ofFacets M.indepShellingCard_pos
  rwa [hof, heq_card] at hres

/-- Whenever a finite matroid `M` of rank `≥ 1` satisfies `T_M(0, 1) = 0`, its independence
complex has a contractible geometric realization. -/
theorem contractibleSpace_indepComplex_of_eval_zero_one_eq_zero [DecidableEq α] (M : Matroid α)
    [M.Finite] (hr : 1 ≤ M.rank) (heval : MvPolynomial.eval ![0, 1] M.tuttePoly = 0) :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization M.independenceComplex.vertexComplex) := by
  classical
  let ord : LinearOrder α := linearOrderOfSTO WellOrderingRel
  have hof := @ofFacets_indepShellingOrder α ord M _
  have hshell := @isShellingOrder_indepShellingOrder α ord M _ hr
  have hHF := hshell.isHomologyFacets_ofFacets M.indepShellingCard_pos
  have hcard_zero :
      Nat.card {j : Fin (@indepShellingCard α M _) //
        restrictionSet (@indepShellingOrder α ord M _) j =
          @indepShellingOrder α ord M _ j} = 0 := by
    have hnat := @natCard_spanningFacets_indepShellingOrder α ord M _
    rw [heval] at hnat
    exact Nat.cast_eq_zero.mp hnat
  have hno_span : ∀ j : Fin (@indepShellingCard α M _),
      restrictionSet (@indepShellingOrder α ord M _) j ≠ @indepShellingOrder α ord M _ j := by
    intro j hj
    have hpos : 0 < Nat.card {j : Fin (@indepShellingCard α M _) //
        restrictionSet (@indepShellingOrder α ord M _) j =
          @indepShellingOrder α ord M _ j} :=
      @Nat.card_pos _ ⟨j, hj⟩ (Finite.of_fintype _)
    omega
  have hempty :
      {σ : Finset α | ∃ j : Fin (@indepShellingCard α M _),
          restrictionSet (@indepShellingOrder α ord M _) j = @indepShellingOrder α ord M _ j ∧
            @indepShellingOrder α ord M _ j = σ} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, _⟩
    exact hno_span j hj
  rw [hof, hempty] at hHF
  have hc := hHF.contractibleSpace
  have huniv :
      {x : AbstractSimplicialComplex.Realization M.independenceComplex.vertexComplex |
          x.1.support.image Subtype.val ∈ M.independenceComplex.faces \ ∅} = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ⟨?_, Set.notMem_empty _⟩
    exact mem_vertexComplex.mp (AbstractSimplicialComplex.support_mem _ x)
  have he :
      {x : AbstractSimplicialComplex.Realization M.independenceComplex.vertexComplex //
          x.1.support.image Subtype.val ∈ M.independenceComplex.faces \ ∅} ≃ₜ
        AbstractSimplicialComplex.Realization M.independenceComplex.vertexComplex :=
    (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)
  exact he.contractibleSpace_iff.mp hc

/-! #### Convenience Lemmas for Restrictions to Flats -/

/-- Restriction of the Provan–Billera shelling order to a flat `F : M.Flat` of rank `≥ 1` shells
`(M ↾ (F : Set α)).independenceComplex` in dimension `M.rk (F : Set α) - 1`. -/
theorem isShellingOrder_indepShellingOrder_restrict [LinearOrder α] (M : Matroid α) [M.Finite]
    (F : M.Flat) (hF : 1 ≤ M.rk (F : Set α)) :
    IsShellingOrder (M.rk (F : Set α) - 1) (M ↾ (F : Set α)).indepShellingOrder := by
  rw [← Flat.restrict_rank F]
  exact (M ↾ (F : Set α)).isShellingOrder_indepShellingOrder (by rwa [Flat.restrict_rank F])

/-- For any flat `F : M.Flat` with `1 ≤ M.rk (F : Set α)`, `(M ↾ (F : Set α)).independenceComplex`
is shellable of dimension `M.rk (F : Set α) - 1`. -/
theorem isShellable_indepComplex_restrict (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : 1 ≤ M.rk (F : Set α)) :
    (M ↾ (F : Set α)).independenceComplex.IsShellable (M.rk (F : Set α) - 1) := by
  rw [← Flat.restrict_rank F]
  exact (M ↾ (F : Set α)).isShellable_independenceComplex (by rwa [Flat.restrict_rank F])

/-- For any flat `F : M.Flat` with `1 ≤ M.rk (F : Set α)` on a linearly ordered ground type, the
bases of `F` with zero `(M ↾ F)`-internal activity form a homology facet family of
`(M ↾ (F : Set α)).independenceComplex`. -/
theorem isHomologyFacets_indepComplex_restrict [LinearOrder α] (M : Matroid α) [M.Finite]
    (F : M.Flat) (hF : 1 ≤ M.rk (F : Set α)) :
    (M ↾ (F : Set α)).independenceComplex.IsHomologyFacets
      {B : Finset α | M.IsBasis (B : Set α) (F : Set α) ∧
        (M ↾ (F : Set α)).internalActivity (B : Set α) = 0} := by
  have heq :
      {B : Finset α | (M ↾ (F : Set α)).IsBase (B : Set α) ∧
          (M ↾ (F : Set α)).internalActivity (B : Set α) = 0} =
        {B : Finset α | M.IsBasis (B : Set α) (F : Set α) ∧
          (M ↾ (F : Set α)).internalActivity (B : Set α) = 0} := by
    ext B
    simp [isBase_restrict_iff F.subset_ground]
  rw [← heq]
  exact (M ↾ (F : Set α)).isHomologyFacets_indepComplex (by rwa [Flat.restrict_rank F])

/-- For any flat `F : M.Flat` with `1 ≤ M.rk (F : Set α)`, the geometric realization of
`(M ↾ (F : Set α)).independenceComplex` is homotopy equivalent to a bouquet of
`T_{M ↾ F}(0, 1)` spheres of dimension `M.rk (F : Set α) - 1`. -/
theorem nonempty_homotopyEquiv_indepComplex_restrict_sphereBouquet [DecidableEq α] (M : Matroid α)
    [M.Finite] (F : M.Flat) (hF : 1 ≤ M.rk (F : Set α)) :
    Nonempty (AbstractSimplicialComplex.Realization
        (M ↾ (F : Set α)).independenceComplex.vertexComplex ≃ₕ
      TopCat.sphereBouquet (MvPolynomial.eval ![0, 1] (M ↾ (F : Set α)).tuttePoly).toNat
        (M.rk (F : Set α) - 1)) := by
  rw [← Flat.restrict_rank F]
  exact (M ↾ (F : Set α)).nonempty_homotopyEquiv_indepComplex_sphereBouquet
    (by rwa [Flat.restrict_rank F])

end HomologyFacetsAndTutte

/-! ### 4. Concrete Witnesses (`unif 2 3` and `unif 1 1`) -/

section Witnesses

/-- Concrete Provan–Billera shelling witness on `Matroid.unif 2 3`: the 3 bases are ordered as
`{0, 1} < {0, 2} < {1, 2}` under `basisLt`, forming a `1`-dimensional shelling order with unique
homology facet `{1, 2}` of internal activity `0` and realization homotopy equivalent to
`TopCat.sphereBouquet 1 1`. -/
theorem unif_two_three_indepShelling_witness :
    (unif 2 3).indepShellingCard = 3 ∧
      basisLt ({0, 1} : Finset (Fin 3)) {0, 2} ∧
      basisLt ({0, 2} : Finset (Fin 3)) {1, 2} ∧
      (unif 2 3).indepShellingOrder 0 = {0, 1} ∧
      (unif 2 3).indepShellingOrder 1 = {0, 2} ∧
      (unif 2 3).indepShellingOrder 2 = {1, 2} ∧
      IsShellingOrder 1 (unif 2 3).indepShellingOrder ∧
      (unif 2 3).internalActivity ({1, 2} : Set (Fin 3)) = 0 ∧
      (unif 2 3).independenceComplex.IsHomologyFacets {({1, 2} : Finset (Fin 3))} ∧
      Nonempty (AbstractSimplicialComplex.Realization
        (unif 2 3).independenceComplex.vertexComplex ≃ₕ TopCat.sphereBouquet 1 1) := by
  have hr : (unif 2 3).rank = 2 := by simp [unif_rank_eq]
  have hB01 : (unif 2 3).IsBase ({0, 1} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hB02 : (unif 2 3).IsBase ({0, 2} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hB12 : (unif 2 3).IsBase ({1, 2} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hbf : (unif 2 3).basisFinsets = ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
    ext B
    rw [mem_basisFinsets, unif_isBase_iff (by omega), encard_coe_eq_coe_finsetCard]
    have hcard_eq : ((B.card : ℕ∞) = (2 : ℕ)) ↔ B.card = 2 := Nat.cast_inj
    rw [hcard_eq]
    revert B
    decide
  have hcard : (unif 2 3).indepShellingCard = 3 := by
    rw [indepShellingCard_def, hbf]
    decide
  have hlt01_02 : basisLt ({0, 1} : Finset (Fin 3)) {0, 2} :=
    basisLt_iff.mpr ⟨1, by decide, fun b hb ↦ by revert b hb; decide⟩
  have hlt02_12 : basisLt ({0, 2} : Finset (Fin 3)) {1, 2} :=
    basisLt_iff.mpr ⟨0, by decide, fun b hb ↦ by revert b hb; decide⟩
  have hlt01_12 : basisLt ({0, 1} : Finset (Fin 3)) {1, 2} :=
    basisLt_trans hlt01_02 hlt02_12
  have hlt_01 : basisLt ((unif 2 3).indepShellingOrder 0) ((unif 2 3).indepShellingOrder 1) :=
    indepShellingOrder_strictMono (Fin.mk_lt_mk.mpr (by simp [hcard]))
  have hlt_12 : basisLt ((unif 2 3).indepShellingOrder 1) ((unif 2 3).indepShellingOrder 2) :=
    indepShellingOrder_strictMono (Fin.mk_lt_mk.mpr (by simp [hcard]))
  have hmem_cases : ∀ j : Fin (unif 2 3).indepShellingCard,
      (unif 2 3).indepShellingOrder j = {0, 1} ∨
      (unif 2 3).indepShellingOrder j = {0, 2} ∨
      (unif 2 3).indepShellingOrder j = {1, 2} := fun j ↦ by
    have hm := (unif 2 3).indepShellingOrder_mem j
    rw [hbf] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have h012 : (unif 2 3).indepShellingOrder 0 = {0, 1} ∧
      (unif 2 3).indepShellingOrder 1 = {0, 2} ∧
      (unif 2 3).indepShellingOrder 2 = {1, 2} := by
    rcases hmem_cases 0 with h0 | h0 | h0 <;>
    rcases hmem_cases 1 with h1 | h1 | h1 <;>
    rcases hmem_cases 2 with h2 | h2 | h2
    all_goals first
      | exact ⟨h0, h1, h2⟩
      | (rw [h0, h1] at hlt_01; exact absurd hlt_01 (basisLt_irrefl _))
      | (rw [h1, h2] at hlt_12; exact absurd hlt_12 (basisLt_irrefl _))
      | (rw [h0, h1] at hlt_01; exact absurd hlt_01 (basisLt_asymm hlt01_02))
      | (rw [h0, h1] at hlt_01; exact absurd hlt_01 (basisLt_asymm hlt01_12))
      | (rw [h0, h1] at hlt_01; exact absurd hlt_01 (basisLt_asymm hlt02_12))
      | (rw [h1, h2] at hlt_12; exact absurd hlt_12 (basisLt_asymm hlt01_02))
      | (rw [h1, h2] at hlt_12; exact absurd hlt_12 (basisLt_asymm hlt01_12))
      | (rw [h1, h2] at hlt_12; exact absurd hlt_12 (basisLt_asymm hlt02_12))
  obtain ⟨h0, h1, h2⟩ := h012
  have hshell : IsShellingOrder 1 (unif 2 3).indepShellingOrder := by
    simpa [hr] using (unif 2 3).isShellingOrder_indepShellingOrder (by omega)
  have hIA12 : (unif 2 3).internalActivity ({1, 2} : Set (Fin 3)) = 0 := by
    rw [internalActivity_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro e he
    rcases he.1 with rfl | he2
    · exact he.2 0 (mem_univ 0) (by decide) (by simpa [Set.sdiff_self] using hB02)
    · rw [mem_singleton_iff.mp he2] at he
      exact he.2 0 (mem_univ 0) (by decide)
        (by convert hB01 using 1; ext x; fin_cases x <;> decide)
  have hIA01 : (unif 2 3).internalActivity ({0, 1} : Set (Fin 3)) ≠ 0 := by
    have hact : (unif 2 3).IsInternallyActive {0, 1} 0 :=
      ⟨mem_insert 0 _, fun f _ hf _ ↦ Fin.not_lt_zero f hf⟩
    rw [internalActivity_def]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hact⟩).ne'
  have hIA02 : (unif 2 3).internalActivity ({0, 2} : Set (Fin 3)) ≠ 0 := by
    have hact : (unif 2 3).IsInternallyActive {0, 2} 0 :=
      ⟨mem_insert 0 _, fun f _ hf _ ↦ Fin.not_lt_zero f hf⟩
    rw [internalActivity_def]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hact⟩).ne'
  have hHF : (unif 2 3).independenceComplex.IsHomologyFacets {({1, 2} : Finset (Fin 3))} := by
    have heq_set :
        {B : Finset (Fin 3) | (unif 2 3).IsBase (B : Set (Fin 3)) ∧
            (unif 2 3).internalActivity (B : Set (Fin 3)) = 0} =
          {({1, 2} : Finset (Fin 3))} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hB, h0⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨by simpa using hB12, by simpa using hIA12⟩⟩
      have hB_in : B ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
        rw [← hbf, mem_basisFinsets]; exact hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in
      rcases hB_in with rfl | rfl | rfl
      · exact (hIA01 (by simpa using h0)).elim
      · exact (hIA02 (by simpa using h0)).elim
      · rfl
    rw [← heq_set]
    exact (unif 2 3).isHomologyFacets_indepComplex (by omega)
  have hbouquet :
      Nonempty (AbstractSimplicialComplex.Realization
        (unif 2 3).independenceComplex.vertexComplex ≃ₕ TopCat.sphereBouquet 1 1) := by
    have h := (unif 2 3).nonempty_homotopyEquiv_indepComplex_sphereBouquet (by omega)
    rwa [unif_two_three_tutte_activity_witness.1, hr] at h
  exact ⟨hcard, hlt01_02, hlt02_12, h0, h1, h2, hshell, hIA12, hHF, hbouquet⟩

/-- Concrete coloop / contractible witness on `Matroid.unif 1 1`: `rank = 1`, the unique base
`{0}` has `internalActivity {0} = 1 ≠ 0`, `T_{U_{1,1}}(0, 1) = 0` (`0` spanning facets), and
the geometric realization of `(unif 1 1).independenceComplex` is contractible. -/
theorem unif_one_one_indepShelling_witness :
    (unif 1 1).rank = 1 ∧
      (unif 1 1).indepShellingCard = 1 ∧
      (unif 1 1).indepShellingOrder 0 = {0} ∧
      (unif 1 1).internalActivity ({0} : Set (Fin 1)) = 1 ∧
      (unif 1 1).internalActivity ({0} : Set (Fin 1)) ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (unif 1 1).tuttePoly = 0 ∧
      (∀ j : Fin (unif 1 1).indepShellingCard,
        restrictionSet (unif 1 1).indepShellingOrder j ≠ (unif 1 1).indepShellingOrder j) ∧
      (unif 1 1).independenceComplex.IsHomologyFacets (∅ : Set (Finset (Fin 1))) ∧
      ContractibleSpace
        (AbstractSimplicialComplex.Realization (unif 1 1).independenceComplex.vertexComplex) := by
  have hr : (unif 1 1).rank = 1 := by simp [unif_rank_eq]
  have hbf : (unif 1 1).basisFinsets = ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))) := by
    ext B
    rw [mem_basisFinsets, unif_isBase_iff (by omega), encard_coe_eq_coe_finsetCard]
    have hcard_eq : ((B.card : ℕ∞) = (1 : ℕ)) ↔ B.card = 1 := Nat.cast_inj
    rw [hcard_eq]
    revert B
    decide
  have hcard : (unif 1 1).indepShellingCard = 1 := by
    rw [indepShellingCard_def, hbf]; decide
  have h0 : (unif 1 1).indepShellingOrder 0 = {0} := by
    have hmem := (unif 1 1).indepShellingOrder_mem 0
    rw [hbf, Finset.mem_singleton] at hmem
    exact hmem
  have hact0 : (unif 1 1).IsInternallyActive ({0} : Set (Fin 1)) 0 :=
    ⟨mem_singleton 0, fun f _ hf _ ↦ Fin.not_lt_zero f hf⟩
  have hIA : (unif 1 1).internalActivity ({0} : Set (Fin 1)) = 1 := by
    rw [internalActivity_def]
    have heq : {e : Fin 1 | (unif 1 1).IsInternallyActive ({0} : Set (Fin 1)) e} = {0} := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.eq_zero e]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hact0⟩
    rw [heq, Set.ncard_singleton]
  have heval : MvPolynomial.eval ![0, 1] (unif 1 1).tuttePoly = 0 := by
    rw [eval_zero_one_tuttePoly_eq_ncard_internalActivity]
    have heq_empty :
        {B : Set (Fin 1) | (unif 1 1).IsBase B ∧ (unif 1 1).internalActivity B = 0} = ∅ := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hB, h0_act⟩
      have hB_eq : B = {0} := by
        ext x
        rw [Fin.eq_zero x, Set.mem_singleton_iff]
        refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        rw [unif_isBase_iff (by omega)] at hB
        have hne : B.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [hB]; decide)
        obtain ⟨y, hy⟩ := hne
        rwa [Fin.eq_zero y] at hy
      rw [hB_eq, hIA] at h0_act
      exact Nat.one_ne_zero h0_act
    rw [heq_empty, Set.ncard_empty, Nat.cast_zero]
  have hno_span : ∀ j : Fin (unif 1 1).indepShellingCard,
      restrictionSet (unif 1 1).indepShellingOrder j ≠ (unif 1 1).indepShellingOrder j := by
    intro j hjR
    have hj0 : j = 0 := Fin.ext (by
      have hjlt : j.val < 1 := by simpa [hcard] using j.isLt
      have h0v : (0 : Fin (unif 1 1).indepShellingCard).val = 0 := by simp [hcard]
      omega)
    subst hj0
    rw [restrictionSet_indepShellingOrder_eq_self_iff, h0] at hjR
    simp [hIA] at hjR
  have hHF : (unif 1 1).independenceComplex.IsHomologyFacets (∅ : Set (Finset (Fin 1))) := by
    have heq_empty :
        {B : Finset (Fin 1) | (unif 1 1).IsBase (B : Set (Fin 1)) ∧
            (unif 1 1).internalActivity (B : Set (Fin 1)) = 0} = ∅ := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hB, h0_act⟩
      have hB_in : B ∈ ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))) := by
        rw [← hbf, mem_basisFinsets]; exact hB
      rw [Finset.mem_singleton] at hB_in
      subst hB_in
      simp [hIA] at h0_act
    rw [← heq_empty]
    exact (unif 1 1).isHomologyFacets_indepComplex (by omega)
  have hcontr :
      ContractibleSpace
        (AbstractSimplicialComplex.Realization (unif 1 1).independenceComplex.vertexComplex) :=
    (unif 1 1).contractibleSpace_indepComplex_of_eval_zero_one_eq_zero (by omega) heval
  exact ⟨hr, hcard, h0, hIA, by omega, heval, hno_span, hHF, hcontr⟩

end Witnesses

end Matroid
