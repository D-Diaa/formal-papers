module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Semimatroids, Minors, Flats, and Rank Properties

Introduces finite semimatroids `(E, C, rk)` following Ardila (2007) and Kawahara (2004): a finite
ground set `E : Finset α`, a nonempty downward-closed collection `C : Finset (Finset α)` of
central sets contained in `E`, and a rank function `rk : Finset α → ℕ` satisfying the five
semimatroid axioms (SR1)–(SR5) and normalized to `0` off `C`.

## Main declarations

- `Matroid.Semimatroid`: finite semimatroid structure `(E, C, rk)` with axioms (SR1)–(SR5).
- `Matroid.Semimatroid.ext`: extensionality on ground set, central sets, and rank on central sets.
- `Matroid.Semimatroid.totalRank`: common rank of all maximal central sets (`r(C)`).
- `Matroid.Semimatroid.IsIndep`, `Matroid.Semimatroid.IsDep`, `Matroid.Semimatroid.IsBase`,
  `Matroid.Semimatroid.bases`, `Matroid.Semimatroid.IsCircuit`, `Matroid.Semimatroid.IsLoop`,
  `Matroid.Semimatroid.IsIsthmus`: independence, bases, circuits, loops, and isthmuses.
- `Matroid.Semimatroid.closure`, `Matroid.Semimatroid.IsFlat`, `Matroid.Semimatroid.flats`,
  `Matroid.Semimatroid.IsCyclicFlat`, `Matroid.Semimatroid.cyclicFlats`: closure operator, flats,
  and cyclic flats.
- `Matroid.Semimatroid.restrict`, `Matroid.Semimatroid.delete`, `Matroid.Semimatroid.deleteElem`,
  `Matroid.Semimatroid.contract`, `Matroid.Semimatroid.contractElem`: restriction, deletion, and
  contraction minors.
- `Matroid.Semimatroid.totalRank_contract_add`:
  `S.rk X + (S.contract X hX).totalRank = S.totalRank`.
- `Matroid.Semimatroid.isFlat_iff_contract_loopless`: a central set `X` is a flat iff
  `S.contract X hX` has no loops.
- `Matroid.Semimatroid.ofMatroid`: canonical embedding of a finite `Matroid α` as a
  `Matroid.Semimatroid α`.
- `Matroid.Semimatroid.affineLineExample`: a concrete non-matroid semimatroid on `Fin 3` arising
  from two parallel affine lines and one transverse line.
-/

public section

open Finset

namespace Matroid

/-- A finite semimatroid `(E, C, rk)` on ambient type `α`: a finite ground set `E : Finset α`,
a nonempty downward-closed collection `C : Finset (Finset α)` of central subsets of `E`, and a
rank function `rk : Finset α → ℕ` satisfying Ardila's axioms (SR1)–(SR5) and normalized to `0`
outside `C`. -/
structure Semimatroid (α : Type*) [DecidableEq α] where
  /-- The finite ground set `E`. -/
  E : Finset α
  /-- The collection `C` of central sets. -/
  C : Finset (Finset α)
  /-- The rank function `rk : Finset α → ℕ` (normalized to `0` off `C`). -/
  rk : Finset α → ℕ
  /-- The collection of central sets is nonempty. -/
  nonempty_C : C.Nonempty
  /-- Every central set is a subset of the ground set `E`. -/
  subset_ground' : ∀ ⦃X⦄, X ∈ C → X ⊆ E
  /-- `C` is downward closed (forms an abstract simplicial complex). -/
  lower_C : ∀ ⦃X Y⦄, Y ∈ C → X ⊆ Y → X ∈ C
  /-- Normalization: `rk X = 0` for non-central sets `X ∉ C`. -/
  rk_eq_zero_of_notMem : ∀ ⦃X⦄, X ∉ C → rk X = 0
  /-- (SR1) For every `X ∈ C`, `rk X ≤ X.card`. -/
  rk_le_card' : ∀ ⦃X⦄, X ∈ C → rk X ≤ X.card
  /-- (SR2) Monotonicity: if `X ⊆ Y` with `X, Y ∈ C`, then `rk X ≤ rk Y`. -/
  rk_mono' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ⊆ Y → rk X ≤ rk Y
  /-- (SR3) Submodularity: if `X, Y, X ∪ Y ∈ C`, then `rk(X ∩ Y) + rk(X ∪ Y) ≤ rk X + rk Y`. -/
  rk_submod' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ∪ Y ∈ C → rk (X ∩ Y) + rk (X ∪ Y) ≤ rk X + rk Y
  /-- (SR4) Closure under union when rank is preserved on the intersection:
  if `X, Y ∈ C` and `rk X = rk (X ∩ Y)`, then `X ∪ Y ∈ C`. -/
  union_mem_of_rk_eq' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → rk X = rk (X ∩ Y) → X ∪ Y ∈ C
  /-- (SR5) Augmentation: if `X, Y ∈ C` and `rk X < rk Y`, then `insert e X ∈ C` for some
  `e ∈ Y \ X`. -/
  exists_insert_mem_of_rk_lt' :
    ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → rk X < rk Y → ∃ e ∈ Y \ X, insert e X ∈ C

namespace Semimatroid

section Basic

variable {α : Type*} [DecidableEq α] {S T : Semimatroid α} {X Y Z I B K : Finset α} {e : α}

/-- Extensionality for semimatroids: equal ground sets, equal central-set collections, and equal
rank functions on central sets. -/
@[ext]
theorem ext {S T : Semimatroid α} (hE : S.E = T.E) (hC : S.C = T.C)
    (hrk : ∀ X ∈ S.C, S.rk X = T.rk X) : S = T := by
  cases S with
  | mk E₁ C₁ rk₁ _ _ _ h0S _ _ _ _ _ =>
    cases T with
    | mk E₂ C₂ rk₂ _ _ _ h0T _ _ _ _ _ =>
      dsimp only at hE hC hrk
      subst hE hC
      congr
      funext X
      by_cases hX : X ∈ C₁
      · exact hrk X hX
      · rw [h0S hX, h0T hX]

/-- Every central set is a subset of `S.E`. -/
lemma subset_ground (hX : X ∈ S.C) : X ⊆ S.E := S.subset_ground' hX

/-- The empty set is always central. -/
@[simp]
lemma empty_mem (S : Semimatroid α) : ∅ ∈ S.C := by
  obtain ⟨Y, hY⟩ := S.nonempty_C
  exact S.lower_C hY (empty_subset Y)

/-- The rank of the empty set is `0`. -/
@[simp]
lemma rk_empty (S : Semimatroid α) : S.rk ∅ = 0 := by
  have h := S.rk_le_card' S.empty_mem
  simpa using h

/-- (SR1) `S.rk X ≤ X.card` for every `X : Finset α`. -/
lemma rk_le_card (S : Semimatroid α) (X : Finset α) : S.rk X ≤ X.card := by
  by_cases hX : X ∈ S.C
  · exact S.rk_le_card' hX
  · rw [S.rk_eq_zero_of_notMem hX]; exact Nat.zero_le _

/-- (SR2) Monotonicity of rank on central sets. -/
lemma rk_mono (hX : X ∈ S.C) (hY : Y ∈ S.C) (hXY : X ⊆ Y) : S.rk X ≤ S.rk Y :=
  S.rk_mono' hX hY hXY

/-- (SR3) Submodularity of rank on central sets whose union is central. -/
lemma rk_submod (hX : X ∈ S.C) (hY : Y ∈ S.C) (hXY : X ∪ Y ∈ S.C) :
    S.rk (X ∩ Y) + S.rk (X ∪ Y) ≤ S.rk X + S.rk Y :=
  S.rk_submod' hX hY hXY

/-- (SR4) If `X, Y ∈ S.C` and `S.rk X = S.rk (X ∩ Y)`, then `X ∪ Y ∈ S.C`. -/
lemma union_mem_of_rk_eq (hX : X ∈ S.C) (hY : Y ∈ S.C) (hr : S.rk X = S.rk (X ∩ Y)) :
    X ∪ Y ∈ S.C :=
  S.union_mem_of_rk_eq' hX hY hr

/-- (SR5) If `X, Y ∈ S.C` and `S.rk X < S.rk Y`, then `insert e X ∈ S.C` for some `e ∈ Y \ X`. -/
lemma exists_insert_mem_of_rk_lt (hX : X ∈ S.C) (hY : Y ∈ S.C) (hr : S.rk X < S.rk Y) :
    ∃ e ∈ Y \ X, insert e X ∈ S.C :=
  S.exists_insert_mem_of_rk_lt' hX hY hr

/-- Adding a single element increases rank by at most `1`. -/
lemma rk_insert_le (hX : X ∈ S.C) (heX : insert e X ∈ S.C) : S.rk (insert e X) ≤ S.rk X + 1 := by
  have he : {e} ∈ S.C := S.lower_C heX (singleton_subset_iff.mpr (mem_insert_self e X))
  have hu : {e} ∪ X ∈ S.C := by simpa [union_comm] using heX
  have hsub := S.rk_submod he hX hu
  have h1 : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  have hu' : {e} ∪ X = insert e X := by ext x; simp
  rw [hu'] at hsub
  omega

/-- Adding a single element does not decrease rank. -/
lemma rk_le_rk_insert (hX : X ∈ S.C) (heX : insert e X ∈ S.C) : S.rk X ≤ S.rk (insert e X) :=
  S.rk_mono hX heX (subset_insert e X)

/-- Stronger augmentation (Ardila, Proposition 2.2): if `X, Y ∈ S.C` and `S.rk X < S.rk Y`, then
there exists `e ∈ Y \ X` such that `insert e X ∈ S.C` and `S.rk (insert e X) = S.rk X + 1`. -/
lemma exists_insert_rk_eq_add_one (hX : X ∈ S.C) (hY : Y ∈ S.C) (hr : S.rk X < S.rk Y) :
    ∃ e ∈ Y \ X, insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X + 1 := by
  -- Induction on `(Y \ X).card` by replacing `X` with `X ∪ Z` via maximal subset `Z ⊆ Y \ X`
  -- of same rank as `X`? Simpler: strong induction on `|Y \ X|`, or maximize `A ⊆ Y` with
  -- `X ⊆ A`? No, `X ∪ Y` may not be in `C`!
  -- Standard Ardila proof: induct on `|Y \ X|`? If `e ∈ Y \ X` has `insert e X ∈ C` and
  -- `rk(insert e X) = rk X`, then `rk(insert e X) = rk X < rk Y` and `|Y \ insert e X| < |Y \ X|`,
  -- so by IH there is `f ∈ Y \ insert e X` with `insert f (insert e X) ∈ C` and
  -- `rk(insert f (insert e X)) = rk X + 1`. Then `insert f X ⊆ insert f (insert e X) ∈ C`, so
  -- `insert f X ∈ C`, and by submodularity on `insert e X` and `insert f X`:
  -- `rk X + (rk X + 1) ≤ rk X + rk(insert f X)`, hence `rk(insert f X) = rk X + 1`!
  suffices ∀ n (A : Finset α), A ∈ S.C → S.rk A < S.rk Y → (Y \ A).card = n →
      ∃ e ∈ Y \ A, insert e A ∈ S.C ∧ S.rk (insert e A) = S.rk A + 1 by
    exact this (Y \ X).card X hX hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA hrA hcard
    obtain ⟨e, he, heA⟩ := S.exists_insert_mem_of_rk_lt hA hY hrA
    have hle := S.rk_insert_le hA heA
    have hge := S.rk_le_rk_insert hA heA
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hcard' : (Y \ insert e A).card < n := by
        rw [← hcard]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff Subset.rfl
          (subset_insert e A), ?_⟩)
        intro h_eq
        have he_mem : e ∈ Y \ insert e A := h_eq ▸ he
        simp at he_mem
      have hr' : S.rk (insert e A) < S.rk Y := by omega
      obtain ⟨f, hf, hf_mem, hf_rk⟩ := ih _ hcard' (insert e A) heA hr' rfl
      have hfYA : f ∈ Y \ A := by
        simp only [mem_sdiff, mem_insert, not_or] at hf ⊢
        exact ⟨hf.1, hf.2.2⟩
      have hfe : f ≠ e := by
        simp only [mem_sdiff, mem_insert, not_or] at hf
        exact hf.2.1
      have hfA : insert f A ∈ S.C :=
        S.lower_C hf_mem (insert_subset_insert f (subset_insert e A))
      have hunion : insert e A ∪ insert f A = insert f (insert e A) := by
        ext x; simp [or_left_comm]
      have hinter : insert e A ∩ insert f A = A := by
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hxA, rfl | hxA'⟩
          · exact (hfe rfl).elim
          · exact hxA'
          · exact hxA
          · exact hxA
        · intro hxA; exact ⟨Or.inr hxA, Or.inr hxA⟩
      have hsub := S.rk_submod heA hfA (hunion ▸ hf_mem)
      rw [hinter, hunion, hf_rk, ← heq] at hsub
      have hf_le := S.rk_insert_le hA hfA
      exact ⟨f, hfYA, hfA, by omega⟩
    · exact ⟨e, he, heA, by omega⟩

/-- If `X, Y ∈ S.C` and `X ⊆ Y` with `S.rk X = S.rk Y`, and `Z ∈ S.C` has `X ⊆ Z`, then
`Y ∪ Z ∈ S.C` and `S.rk (Y ∪ Z) = S.rk Z`. -/
lemma union_mem_and_rk_eq_of_rk_eq (hX : X ∈ S.C) (hY : Y ∈ S.C) (hZ : Z ∈ S.C)
    (hXY : X ⊆ Y) (hXZ : X ⊆ Z) (hr : S.rk X = S.rk Y) :
    Y ∪ Z ∈ S.C ∧ S.rk (Y ∪ Z) = S.rk Z := by
  have hXsub : X ⊆ Y ∩ Z := subset_inter hXY hXZ
  have hintC : Y ∩ Z ∈ S.C := S.lower_C hY inter_subset_left
  have h1 : S.rk X ≤ S.rk (Y ∩ Z) := S.rk_mono hX hintC hXsub
  have h2 : S.rk (Y ∩ Z) ≤ S.rk Y := S.rk_mono hintC hY inter_subset_left
  have hreq : S.rk Y = S.rk (Y ∩ Z) := by omega
  have huC : Y ∪ Z ∈ S.C := S.union_mem_of_rk_eq hY hZ hreq
  have hsub := S.rk_submod hY hZ huC
  have hmono := S.rk_mono hZ huC subset_union_right
  exact ⟨huC, by omega⟩

/-! ### Total Rank, Independence, Bases, Circuits, Loops, and Isthmuses -/

/-- The rank `r(C)` of the semimatroid `S`: maximum rank over all central sets. -/
def totalRank (S : Semimatroid α) : ℕ :=
  S.C.sup S.rk

/-- Unfolded definition of `Semimatroid.totalRank`. -/
lemma totalRank_def (S : Semimatroid α) : S.totalRank = S.C.sup S.rk := by
  rfl

/-- Every set has rank at most `S.totalRank`. -/
lemma rk_le_totalRank (S : Semimatroid α) (X : Finset α) : S.rk X ≤ S.totalRank := by
  by_cases hX : X ∈ S.C
  · exact le_sup (f := S.rk) hX
  · rw [S.rk_eq_zero_of_notMem hX]; exact Nat.zero_le _

/-- There exists a central set achieving `S.totalRank`. -/
lemma exists_central_rk_eq_totalRank (S : Semimatroid α) :
    ∃ X ∈ S.C, S.rk X = S.totalRank := by
  obtain ⟨X, hX, hmax⟩ := exists_max_image S.C S.rk S.nonempty_C
  refine ⟨X, hX, le_antisymm (S.rk_le_totalRank X) ?_⟩
  exact Finset.sup_le fun Y hY ↦ hmax Y hY

/-- Every maximal central set has rank equal to `S.totalRank`. -/
theorem rk_eq_totalRank_of_maximal (hX : X ∈ S.C)
    (hmax : ∀ Y ∈ S.C, X ⊆ Y → Y = X) : S.rk X = S.totalRank := by
  refine le_antisymm (S.rk_le_totalRank X) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨Y, hY, hrY⟩ := S.exists_central_rk_eq_totalRank
  obtain ⟨e, he, heX⟩ := S.exists_insert_mem_of_rk_lt hX hY (by omega)
  have heq := hmax (insert e X) heX (subset_insert e X)
  have he_in : e ∈ X := heq ▸ mem_insert_self e X
  exact (mem_sdiff.mp he).2 he_in

/-- A set `X` is *independent* in `S` if `X ∈ S.C` and `S.rk X = X.card`. -/
def IsIndep (S : Semimatroid α) (X : Finset α) : Prop :=
  X ∈ S.C ∧ S.rk X = X.card

/-- Definitional unfolding of `Semimatroid.IsIndep`. -/
lemma isIndep_def (S : Semimatroid α) (X : Finset α) :
    S.IsIndep X ↔ X ∈ S.C ∧ S.rk X = X.card := Iff.rfl

lemma IsIndep.mem_C (hX : S.IsIndep X) : X ∈ S.C := hX.1

lemma IsIndep.rk_eq_card (hX : S.IsIndep X) : S.rk X = X.card := hX.2

@[simp]
lemma isIndep_empty (S : Semimatroid α) : S.IsIndep ∅ :=
  ⟨S.empty_mem, by simp⟩

/-- Every subset of an independent set is independent. -/
lemma IsIndep.subset (hY : S.IsIndep Y) (hXY : X ⊆ Y) : S.IsIndep X := by
  have hX : X ∈ S.C := S.lower_C hY.1 hXY
  refine ⟨hX, le_antisymm (S.rk_le_card X) ?_⟩
  -- Induct on `(Y \ X).card` using `rk_insert_le`
  suffices ∀ n (A : Finset α), A ⊆ Y → (Y \ A).card = n → A.card ≤ S.rk A by
    exact this (Y \ X).card X hXY rfl
  intro n
  induction n with
  | zero =>
    intro A hAY h0
    have hdiff : Y \ A = ∅ := card_eq_zero.mp h0
    have hYA : Y ⊆ A := sdiff_eq_empty_iff_subset.mp hdiff
    have heq : A = Y := Subset.antisymm hAY hYA
    rw [heq, hY.2]
  | succ n ih =>
    intro A hAY hcard
    have hne : (Y \ A).Nonempty := card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have heY : e ∈ Y := (mem_sdiff.mp he).1
    have heA : e ∉ A := (mem_sdiff.mp he).2
    have hsub' : insert e A ⊆ Y := insert_subset heY hAY
    have hcard' : (Y \ insert e A).card = n := by
      have h1 : Y \ A = insert e (Y \ insert e A) := by
        ext x; simp only [mem_sdiff, mem_insert]; by_cases hxe : x = e
        · subst hxe; simp [heY, heA]
        · simp [hxe]
      have henot : e ∉ Y \ insert e A := by simp
      rw [h1, card_insert_of_notMem henot] at hcard
      omega
    have hih := ih (insert e A) hsub' hcard'
    have hA_C : A ∈ S.C := S.lower_C hY.1 hAY
    have heA_C : insert e A ∈ S.C := S.lower_C hY.1 hsub'
    have hstep := S.rk_insert_le hA_C heA_C
    rw [card_insert_of_notMem heA] at hih
    omega

/-- A set `X` is *dependent* in `S` if `X ∈ S.C` and `¬ S.IsIndep X`
(equivalently `S.rk X < X.card`). -/
def IsDep (S : Semimatroid α) (X : Finset α) : Prop :=
  X ∈ S.C ∧ S.rk X < X.card

/-- Definitional unfolding of `Semimatroid.IsDep`. -/
lemma isDep_def (S : Semimatroid α) (X : Finset α) :
    S.IsDep X ↔ X ∈ S.C ∧ S.rk X < X.card := Iff.rfl

lemma IsDep.mem_C (hX : S.IsDep X) : X ∈ S.C := hX.1

lemma IsDep.rk_lt_card (hX : S.IsDep X) : S.rk X < X.card := hX.2

lemma isDep_iff_not_isIndep (hX : X ∈ S.C) : S.IsDep X ↔ ¬ S.IsIndep X := by
  have hle := S.rk_le_card X
  rw [isDep_def, isIndep_def]
  constructor
  · rintro ⟨_, hlt⟩ ⟨_, heq⟩; omega
  · intro h; exact ⟨hX, lt_of_le_of_ne hle fun heq ↦ h ⟨hX, heq⟩⟩

/-- Every central set `X` contains an independent subset `I ⊆ X` with `I.card = S.rk X`. -/
lemma exists_isIndep_subset_card_eq_rk (hX : X ∈ S.C) :
    ∃ I ⊆ X, S.IsIndep I ∧ I.card = S.rk X := by
  suffices ∀ k ≤ S.rk X, ∃ I ⊆ X, S.IsIndep I ∧ I.card = k from this (S.rk X) le_rfl
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨∅, empty_subset X, S.isIndep_empty, card_empty⟩
  | succ k ih =>
    intro hk
    obtain ⟨I, hIX, hI, hIcard⟩ := ih (Nat.le_of_succ_le hk)
    have hrlt : S.rk I < S.rk X := by rw [hI.2, hIcard]; omega
    obtain ⟨e, he, heI, hr_eq⟩ := S.exists_insert_rk_eq_add_one hI.1 hX hrlt
    have heX : e ∈ X := (mem_sdiff.mp he).1
    have henI : e ∉ I := (mem_sdiff.mp he).2
    refine ⟨insert e I, insert_subset heX hIX, ⟨heI, ?_⟩, ?_⟩
    · rw [hr_eq, hI.2, card_insert_of_notMem henI]
    · rw [card_insert_of_notMem henI, hIcard]

/-- Every independent set `I` extends to a maximal independent set of size `S.totalRank`. -/
lemma exists_isIndep_superset_card_eq_totalRank (hI : S.IsIndep I) :
    ∃ B, I ⊆ B ∧ S.IsIndep B ∧ B.card = S.totalRank := by
  suffices ∀ d, S.totalRank - I.card = d →
      ∃ B, I ⊆ B ∧ S.IsIndep B ∧ B.card = S.totalRank by
    exact this (S.totalRank - I.card) rfl
  intro d
  induction d generalizing I with
  | zero =>
    intro hd
    have hle : I.card ≤ S.totalRank := hI.2 ▸ S.rk_le_totalRank I
    exact ⟨I, Subset.rfl, hI, by omega⟩
  | succ d ih =>
    intro hd
    have hlt : S.rk I < S.totalRank := by rw [hI.2]; omega
    obtain ⟨Y, hY, hrY⟩ := S.exists_central_rk_eq_totalRank
    obtain ⟨e, he, heI, hr_eq⟩ := S.exists_insert_rk_eq_add_one hI.1 hY (by omega)
    have henI : e ∉ I := (mem_sdiff.mp he).2
    have hI' : S.IsIndep (insert e I) :=
      ⟨heI, by rw [hr_eq, hI.2, card_insert_of_notMem henI]⟩
    have hd' : S.totalRank - (insert e I).card = d := by
      rw [card_insert_of_notMem henI]; omega
    obtain ⟨B, hIB, hB, hBcard⟩ := ih hI' hd'
    exact ⟨B, (subset_insert e I).trans hIB, hB, hBcard⟩

/-- A *basis* of `S` is a maximal independent set of `S`. -/
def IsBase (S : Semimatroid α) (B : Finset α) : Prop :=
  S.IsIndep B ∧ ∀ Y, S.IsIndep Y → B ⊆ Y → Y = B

/-- Definitional unfolding of `Semimatroid.IsBase`. -/
lemma isBase_def (S : Semimatroid α) (B : Finset α) :
    S.IsBase B ↔ S.IsIndep B ∧ ∀ Y, S.IsIndep Y → B ⊆ Y → Y = B := Iff.rfl

/-- Characterization of bases: `B` is a basis iff `B` is independent and `B.card = S.totalRank`. -/
theorem isBase_iff_isIndep_card_eq_totalRank :
    S.IsBase B ↔ S.IsIndep B ∧ B.card = S.totalRank := by
  constructor
  · rintro ⟨hB, hmax⟩
    obtain ⟨B', hBB', hB', hcard⟩ := S.exists_isIndep_superset_card_eq_totalRank hB
    have heq := hmax B' hB' hBB'
    exact ⟨hB, heq ▸ hcard⟩
  · rintro ⟨hB, hcard⟩
    refine ⟨hB, fun Y hY hBY ↦ ?_⟩
    have hYle : Y.card ≤ S.totalRank := hY.2 ▸ S.rk_le_totalRank Y
    exact (eq_of_subset_of_card_le hBY (by omega)).symm

lemma IsBase.isIndep (hB : S.IsBase B) : S.IsIndep B := hB.1

lemma IsBase.mem_C (hB : S.IsBase B) : B ∈ S.C := hB.1.1

lemma IsBase.card_eq_totalRank (hB : S.IsBase B) : B.card = S.totalRank :=
  (isBase_iff_isIndep_card_eq_totalRank.mp hB).2

lemma IsBase.rk_eq_totalRank (hB : S.IsBase B) : S.rk B = S.totalRank := by
  rw [hB.1.2, hB.card_eq_totalRank]

lemma IsBase.eq_of_isIndep_subset (hB : S.IsBase B) (hY : S.IsIndep Y) (hBY : B ⊆ Y) :
    Y = B := hB.2 Y hY hBY

/-- Every independent set is contained in a basis. -/
lemma exists_isBase_superset_of_isIndep (hI : S.IsIndep I) :
    ∃ B, I ⊆ B ∧ S.IsBase B := by
  obtain ⟨B, hIB, hB, hcard⟩ := S.exists_isIndep_superset_card_eq_totalRank hI
  exact ⟨B, hIB, isBase_iff_isIndep_card_eq_totalRank.mpr ⟨hB, hcard⟩⟩

/-- Every semimatroid has at least one basis. -/
lemma exists_isBase (S : Semimatroid α) : ∃ B, S.IsBase B := by
  obtain ⟨B, _, hB⟩ := S.exists_isBase_superset_of_isIndep S.isIndep_empty
  exact ⟨B, hB⟩

/-- Basis exchange axiom for semimatroids (Ardila, Theorem 3.3). -/
lemma IsBase.exchange {B₁ B₂ : Finset α} (hB₁ : S.IsBase B₁) (hB₂ : S.IsBase B₂)
    (he : e ∈ B₁ \ B₂) : ∃ f ∈ B₂ \ B₁, S.IsBase (insert f (B₁.erase e)) := by
  have heB₁ : e ∈ B₁ := (mem_sdiff.mp he).1
  have hsub : B₁.erase e ⊆ B₁ := erase_subset e B₁
  have hI : S.IsIndep (B₁.erase e) := hB₁.isIndep.subset hsub
  have hpos : 0 < B₁.card := card_pos.mpr ⟨e, heB₁⟩
  have hrlt : S.rk (B₁.erase e) < S.rk B₂ := by
    rw [hI.2, card_erase_of_mem heB₁, hB₂.rk_eq_totalRank, ← hB₁.card_eq_totalRank]
    omega
  obtain ⟨f, hf, hf_mem, hf_rk⟩ := S.exists_insert_rk_eq_add_one hI.1 hB₂.mem_C hrlt
  have hfB₂ : f ∈ B₂ := (mem_sdiff.mp hf).1
  have hfn : f ∉ B₁.erase e := (mem_sdiff.mp hf).2
  have hfe : f ≠ e := fun h ↦ (mem_sdiff.mp he).2 (h ▸ hfB₂)
  have hfnotB₁ : f ∉ B₁ := fun h ↦ hfn (mem_erase.mpr ⟨hfe, h⟩)
  refine ⟨f, mem_sdiff.mpr ⟨hfB₂, hfnotB₁⟩,
    isBase_iff_isIndep_card_eq_totalRank.mpr ⟨⟨hf_mem, ?_⟩, ?_⟩⟩
  · rw [hf_rk, hI.2, card_insert_of_notMem hfn]
  · rw [card_insert_of_notMem hfn, card_erase_of_mem heB₁, ← hB₁.card_eq_totalRank]
    omega

/-- The finite collection `B(C)` of all bases of `S`. -/
def bases (S : Semimatroid α) : Finset (Finset α) :=
  S.C.filter fun B ↦ S.rk B = B.card ∧ B.card = S.totalRank

/-- Membership in `S.bases` is equivalent to `S.IsBase`. -/
@[simp]
lemma mem_bases_iff {B : Finset α} : B ∈ S.bases ↔ S.IsBase B := by
  rw [bases, mem_filter, isBase_iff_isIndep_card_eq_totalRank, isIndep_def, and_assoc]

/-- The finset of bases is always nonempty. -/
lemma bases_nonempty (S : Semimatroid α) : S.bases.Nonempty := by
  obtain ⟨B, hB⟩ := S.exists_isBase
  exact ⟨B, mem_bases_iff.mpr hB⟩

/-- A *circuit* of `S` is a minimal dependent set. -/
def IsCircuit (S : Semimatroid α) (K : Finset α) : Prop :=
  S.IsDep K ∧ ∀ Y, S.IsDep Y → Y ⊆ K → Y = K

/-- Definitional unfolding of `Semimatroid.IsCircuit`. -/
lemma isCircuit_def (S : Semimatroid α) (K : Finset α) :
    S.IsCircuit K ↔ S.IsDep K ∧ ∀ Y, S.IsDep Y → Y ⊆ K → Y = K := Iff.rfl

lemma IsCircuit.isDep (hK : S.IsCircuit K) : S.IsDep K := hK.1

lemma IsCircuit.mem_C (hK : S.IsCircuit K) : K ∈ S.C := hK.1.1

lemma IsCircuit.eq_of_isDep_subset (hK : S.IsCircuit K) (hY : S.IsDep Y) (hYK : Y ⊆ K) :
    Y = K := hK.2 Y hY hYK

/-- Every dependent set contains a circuit. -/
lemma exists_isCircuit_subset (hX : S.IsDep X) : ∃ K ⊆ X, S.IsCircuit K := by
  suffices ∀ n (A : Finset α), S.IsDep A → A.card = n → ∃ K ⊆ A, S.IsCircuit K from
    this X.card X hX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA hcard
    by_cases hmin : ∀ Y, S.IsDep Y → Y ⊆ A → Y = A
    · exact ⟨A, Subset.rfl, hA, hmin⟩
    · push Not at hmin
      obtain ⟨Y, hY, hYA, hne⟩ := hmin
      have hlt : Y.card < n := by
        rw [← hcard]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYA, hne⟩)
      obtain ⟨K, hKY, hK⟩ := ih Y.card hlt Y hY rfl
      exact ⟨K, hKY.trans hYA, hK⟩

/-- Every proper subset of a circuit is independent. -/
lemma IsCircuit.isIndep_of_ssubset (hK : S.IsCircuit K) (hYK : Y ⊂ K) : S.IsIndep Y := by
  have hYC : Y ∈ S.C := S.lower_C hK.1.1 hYK.subset
  by_contra hnot
  have hdep : S.IsDep Y := (isDep_iff_not_isIndep hYC).mpr hnot
  exact hYK.ne (hK.2 Y hdep hYK.subset)

/-- A circuit `K` has rank `K.card - 1` and is nonempty. -/
lemma IsCircuit.nonempty (hK : S.IsCircuit K) : K.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  subst h
  have := hK.1.2
  simp at this

lemma IsCircuit.rk_eq (hK : S.IsCircuit K) : S.rk K = K.card - 1 := by
  obtain ⟨e, heK⟩ := hK.nonempty
  have hI : S.IsIndep (K.erase e) := hK.isIndep_of_ssubset (erase_ssubset heK)
  have hge : S.rk (K.erase e) ≤ S.rk K := S.rk_mono hI.1 hK.1.1 (erase_subset e K)
  have hlt : S.rk K < K.card := hK.1.2
  rw [hI.2, card_erase_of_mem heK] at hge
  omega

/-- An element `e` is a *loop* of `S` if `{e}` is a circuit (equivalently `{e} ∈ S.C` and
`S.rk {e} = 0`). -/
def IsLoop (S : Semimatroid α) (e : α) : Prop :=
  S.IsCircuit {e}

/-- Definitional unfolding of `Semimatroid.IsLoop`. -/
lemma isLoop_def (S : Semimatroid α) (e : α) : S.IsLoop e ↔ S.IsCircuit {e} := Iff.rfl

/-- `e` is a loop iff `{e} ∈ S.C` and `S.rk {e} = 0`. -/
theorem isLoop_iff : S.IsLoop e ↔ {e} ∈ S.C ∧ S.rk {e} = 0 := by
  rw [isLoop_def, isCircuit_def, isDep_def, card_singleton]
  constructor
  · rintro ⟨⟨hC, hlt⟩, _⟩; exact ⟨hC, by omega⟩
  · rintro ⟨hC, hr0⟩
    refine ⟨⟨hC, by omega⟩, fun Y hY hYs ↦ ?_⟩
    rcases subset_singleton_iff.mp hYs with rfl | rfl
    · have := hY.2; simp at this
    · rfl

lemma IsLoop.mem_C (he : S.IsLoop e) : {e} ∈ S.C := (isLoop_iff.mp he).1

lemma IsLoop.rk_eq_zero (he : S.IsLoop e) : S.rk {e} = 0 := (isLoop_iff.mp he).2

lemma IsLoop.mem_ground (he : S.IsLoop e) : e ∈ S.E :=
  singleton_subset_iff.mp (S.subset_ground he.mem_C)

/-- A loop can be inserted into any central set without leaving `S.C` or changing rank. -/
lemma IsLoop.insert_mem_and_rk_eq (he : S.IsLoop e) (hX : X ∈ S.C) :
    insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X := by
  have h := S.union_mem_and_rk_eq_of_rk_eq S.empty_mem he.mem_C hX (empty_subset _)
    (empty_subset _) (by simp [he.rk_eq_zero])
  simpa using h

/-- An element `e` is an *isthmus* of `S` if `{e} ∈ S.C` and `e` belongs to every basis of `S`. -/
def IsIsthmus (S : Semimatroid α) (e : α) : Prop :=
  {e} ∈ S.C ∧ ∀ B, S.IsBase B → e ∈ B

/-- Definitional unfolding of `Semimatroid.IsIsthmus`. -/
lemma isIsthmus_def (S : Semimatroid α) (e : α) :
    S.IsIsthmus e ↔ {e} ∈ S.C ∧ ∀ B, S.IsBase B → e ∈ B := Iff.rfl

lemma IsIsthmus.mem_C (he : S.IsIsthmus e) : {e} ∈ S.C := he.1

lemma IsIsthmus.mem_ground (he : S.IsIsthmus e) : e ∈ S.E :=
  singleton_subset_iff.mp (S.subset_ground he.mem_C)

lemma IsIsthmus.not_isLoop (he : S.IsIsthmus e) : ¬ S.IsLoop e := by
  intro hl
  obtain ⟨B, hB⟩ := S.exists_isBase
  have heB := he.2 B hB
  have hsub := hB.isIndep.subset (singleton_subset_iff.mpr heB)
  have h1 := hsub.2
  rw [hl.rk_eq_zero, card_singleton] at h1
  omega

lemma IsIsthmus.rk_singleton (he : S.IsIsthmus e) : S.rk {e} = 1 := by
  have hle : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  have hne : S.rk {e} ≠ 0 := fun h0 ↦ he.not_isLoop (isLoop_iff.mpr ⟨he.mem_C, h0⟩)
  omega

/-- An isthmus can be inserted into any central set `X`, and if `e ∉ X` then
`S.rk (insert e X) = S.rk X + 1`. -/
lemma IsIsthmus.insert_mem_and_rk_eq (he : S.IsIsthmus e) (hX : X ∈ S.C) (heX : e ∉ X) :
    insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X + 1 := by
  obtain ⟨I, hIX, hI, hIcard⟩ := S.exists_isIndep_subset_card_eq_rk hX
  obtain ⟨B, hIB, hB⟩ := S.exists_isBase_superset_of_isIndep hI
  have heB : e ∈ B := he.2 B hB
  have hI_ins : insert e I ⊆ B := insert_subset heB hIB
  have hI_ins_ind : S.IsIndep (insert e I) := hB.isIndep.subset hI_ins
  have heI : e ∉ I := fun h ↦ heX (hIX h)
  have h_res := S.union_mem_and_rk_eq_of_rk_eq hI.1 hX hI_ins_ind.1 hIX (subset_insert e I)
    (by rw [hI.2, hIcard])
  have hu : X ∪ insert e I = insert e X := by
    ext x
    simp only [mem_union, mem_insert]
    constructor
    · rintro (hx | rfl | hxI)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr (hIX hxI)
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hx
  rw [hu, hI_ins_ind.2, card_insert_of_notMem heI, hIcard] at h_res
  exact h_res

/-- An element `e ∈ S.E` with `{e} ∈ S.C` is an isthmus iff `e` is not contained in any central
set of rank `S.totalRank` missing `e` (equivalently, every central set `X` with `e ∉ X` has
`S.rk X < S.totalRank`). -/
lemma isIsthmus_iff_forall_notMem_rk_lt (he : {e} ∈ S.C) :
    S.IsIsthmus e ↔ ∀ X ∈ S.C, e ∉ X → S.rk X < S.totalRank := by
  constructor
  · intro his X hX heX
    have h := his.insert_mem_and_rk_eq hX heX
    have hle := S.rk_le_totalRank (insert e X)
    omega
  · intro h
    refine ⟨he, fun B hB ↦ ?_⟩
    by_contra heB
    have hlt := h B hB.mem_C heB
    rw [hB.rk_eq_totalRank] at hlt
    omega

/-! ### Closure, Flats, and Cyclic Flats -/

/-- The closure `cl_C(X)` of a set `X` in `S`: all `e ∈ S.E` with `insert e X ∈ S.C` and
`S.rk (insert e X) = S.rk X`. -/
def closure (S : Semimatroid α) (X : Finset α) : Finset α :=
  S.E.filter fun e ↦ insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X

/-- Membership characterization for `Semimatroid.closure`. -/
@[simp]
lemma mem_closure_iff {X : Finset α} {e : α} :
    e ∈ S.closure X ↔ e ∈ S.E ∧ insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X := by
  rw [closure, mem_filter]

/-- Every central set is contained in its closure. -/
lemma subset_closure (hX : X ∈ S.C) : X ⊆ S.closure X := by
  intro e he
  rw [mem_closure_iff, insert_eq_of_mem he]
  exact ⟨S.subset_ground hX he, hX, rfl⟩

/-- The closure of a central set is central and has the same rank (Ardila, Proposition 2.4). -/
theorem closure_mem_and_rk_eq (hX : X ∈ S.C) :
    S.closure X ∈ S.C ∧ S.rk (S.closure X) = S.rk X := by
  suffices ∀ A ⊆ S.closure X, X ⊆ A → A ∈ S.C ∧ S.rk A = S.rk X from
    this (S.closure X) Subset.rfl (S.subset_closure hX)
  intro A hA hXA
  suffices ∀ n (B : Finset α), B ⊆ S.closure X → X ⊆ B → (B \ X).card = n →
      B ∈ S.C ∧ S.rk B = S.rk X from this (A \ X).card A hA hXA rfl
  intro n
  induction n with
  | zero =>
    intro B _ hXB h0
    have hBX : B ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
    have heq : B = X := Subset.antisymm hBX hXB
    subst heq; exact ⟨hX, rfl⟩
  | succ n ih =>
    intro B hB hXB hcard
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (B \ X).card)
    have heB : e ∈ B := (mem_sdiff.mp he).1
    have heX : e ∉ X := (mem_sdiff.mp he).2
    have hBerase_sub : B.erase e ⊆ S.closure X := (erase_subset e B).trans hB
    have hX_sub : X ⊆ B.erase e := subset_erase.mpr ⟨hXB, heX⟩
    have hcard' : (B.erase e \ X).card = n := by
      have h1 : B \ X = insert e (B.erase e \ X) := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]
        by_cases hxe : x = e
        · subst hxe; simp [heB, heX]
        · simp [hxe]
      have hnot : e ∉ B.erase e \ X := by simp
      rw [h1, card_insert_of_notMem hnot] at hcard
      omega
    obtain ⟨hBeC, hBe_rk⟩ := ih (B.erase e) hBerase_sub hX_sub hcard'
    have he_cl := mem_closure_iff.mp (hB heB)
    have hres := S.union_mem_and_rk_eq_of_rk_eq hX he_cl.2.1 hBeC (subset_insert e X) hX_sub
      he_cl.2.2.symm
    have hu : insert e X ∪ B.erase e = B := by
      ext x
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hxe : x = e
      · subst hxe; simp [heB]
      · simp only [hxe, false_or, ne_eq, not_false_eq_true, true_and]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hXB hx) id, fun hx ↦ Or.inr hx⟩
    rw [hu, hBe_rk] at hres
    exact hres

lemma closure_mem (hX : X ∈ S.C) : S.closure X ∈ S.C := (S.closure_mem_and_rk_eq hX).1

lemma rk_closure (hX : X ∈ S.C) : S.rk (S.closure X) = S.rk X := (S.closure_mem_and_rk_eq hX).2

/-- A central set `X` is a *flat* of `S` if `S.closure X = X`. -/
def IsFlat (S : Semimatroid α) (X : Finset α) : Prop :=
  X ∈ S.C ∧ S.closure X = X

/-- Definitional unfolding of `Semimatroid.IsFlat`. -/
lemma isFlat_def (S : Semimatroid α) (X : Finset α) :
    S.IsFlat X ↔ X ∈ S.C ∧ S.closure X = X := Iff.rfl

lemma IsFlat.mem_C (hX : S.IsFlat X) : X ∈ S.C := hX.1

lemma IsFlat.closure_eq (hX : S.IsFlat X) : S.closure X = X := hX.2

/-- The finite collection `L(C)` of all flats of `S`. -/
def flats (S : Semimatroid α) : Finset (Finset α) :=
  S.C.filter fun X ↦ S.closure X = X

/-- Membership in `S.flats` is equivalent to `S.IsFlat`. -/
@[simp]
lemma mem_flats_iff {X : Finset α} : X ∈ S.flats ↔ S.IsFlat X := by
  rw [flats, mem_filter, isFlat_def]

/-! ### Restriction, Deletion, and Contraction Minors -/

/-- The restriction `S | X` of `S` to a subset `X ⊆ S.E` (in particular for `X ∈ S.C`, matching
equation (2.1)–(2.2) of Fu 2025 and Ardila 2007). For any `X : Finset α`, the ground set is
`X ∩ S.E` (which equals `X` whenever `X ⊆ S.E`). -/
def restrict (S : Semimatroid α) (X : Finset α) : Semimatroid α where
  E := X ∩ S.E
  C := S.C.filter fun Y ↦ Y ⊆ X
  rk Y := if Y ⊆ X then S.rk Y else 0
  nonempty_C := ⟨∅, mem_filter.mpr ⟨S.empty_mem, empty_subset X⟩⟩
  subset_ground' Y hY := by
    rw [mem_filter] at hY
    exact subset_inter hY.2 (S.subset_ground hY.1)
  lower_C A B hB hAB := by
    rw [mem_filter] at hB ⊢
    exact ⟨S.lower_C hB.1 hAB, hAB.trans hB.2⟩
  rk_eq_zero_of_notMem Y hY := by
    by_cases hYX : Y ⊆ X
    · have hnot : Y ∉ S.C := fun h ↦ hY (mem_filter.mpr ⟨h, hYX⟩)
      simp [hYX, S.rk_eq_zero_of_notMem hnot]
    · simp [hYX]
  rk_le_card' Y hY := by
    rw [mem_filter] at hY
    simp [hY.2, S.rk_le_card Y]
  rk_mono' A B hA hB hAB := by
    rw [mem_filter] at hA hB
    simp [hA.2, hB.2, S.rk_mono hA.1 hB.1 hAB]
  rk_submod' A B hA hB hAB := by
    rw [mem_filter] at hA hB hAB
    have hinter : A ∩ B ⊆ X := inter_subset_left.trans hA.2
    simp [hA.2, hB.2, hAB.2, hinter, S.rk_submod hA.1 hB.1 hAB.1]
  union_mem_of_rk_eq' A B hA hB hr := by
    rw [mem_filter] at hA hB ⊢
    have hinter : A ∩ B ⊆ X := inter_subset_left.trans hA.2
    simp only [hA.2, hinter, ↓reduceIte] at hr
    exact ⟨S.union_mem_of_rk_eq hA.1 hB.1 hr, union_subset hA.2 hB.2⟩
  exists_insert_mem_of_rk_lt' A B hA hB hr := by
    rw [mem_filter] at hA hB
    simp only [hA.2, hB.2, ↓reduceIte] at hr
    obtain ⟨e, he, heA⟩ := S.exists_insert_mem_of_rk_lt hA.1 hB.1 hr
    exact ⟨e, he, mem_filter.mpr ⟨heA, insert_subset (hB.2 (mem_sdiff.mp he).1) hA.2⟩⟩

@[simp]
lemma restrict_E (S : Semimatroid α) (X : Finset α) : (S.restrict X).E = X ∩ S.E := by
  rfl

lemma restrict_E_of_subset (hX : X ⊆ S.E) : (S.restrict X).E = X := by
  rw [restrict_E, inter_eq_left.mpr hX]

@[simp]
lemma mem_restrict_C_iff : Y ∈ (S.restrict X).C ↔ Y ∈ S.C ∧ Y ⊆ X := by
  simp [restrict]

lemma restrict_rk_of_subset (hYX : Y ⊆ X) : (S.restrict X).rk Y = S.rk Y := by
  simp [restrict, hYX]

lemma restrict_C_eq_powerset (hX : X ∈ S.C) : (S.restrict X).C = X.powerset := by
  ext Y
  simp only [mem_restrict_C_iff, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.lower_C hX h, h⟩⟩

lemma restrict_totalRank_of_mem (hX : X ∈ S.C) : (S.restrict X).totalRank = S.rk X := by
  refine le_antisymm ?_ ?_
  · rw [totalRank_def]
    refine Finset.sup_le fun Y hY ↦ ?_
    rw [mem_restrict_C_iff] at hY
    rw [restrict_rk_of_subset hY.2]
    exact S.rk_mono hY.1 hX hY.2
  · calc S.rk X = (S.restrict X).rk X := (restrict_rk_of_subset Subset.rfl).symm
      _ ≤ (S.restrict X).totalRank := (S.restrict X).rk_le_totalRank X

/-- A flat `T` of `S` is a *cyclic flat* if `S.restrict T` has no isthmuses. -/
def IsCyclicFlat (S : Semimatroid α) (T : Finset α) : Prop :=
  S.IsFlat T ∧ ∀ e, ¬ (S.restrict T).IsIsthmus e

/-- Definitional unfolding of `Semimatroid.IsCyclicFlat`. -/
lemma isCyclicFlat_def (S : Semimatroid α) (T : Finset α) :
    S.IsCyclicFlat T ↔ S.IsFlat T ∧ ∀ e, ¬ (S.restrict T).IsIsthmus e := Iff.rfl

lemma IsCyclicFlat.isFlat (hX : S.IsCyclicFlat X) : S.IsFlat X := hX.1

lemma IsCyclicFlat.mem_C (hX : S.IsCyclicFlat X) : X ∈ S.C := hX.1.1

/-- The finite collection of all cyclic flats of `S`. -/
noncomputable def cyclicFlats (S : Semimatroid α) : Finset (Finset α) :=
  @Finset.filter _ (fun T ↦ ∀ e, ¬ (S.restrict T).IsIsthmus e) (Classical.decPred _) S.flats

@[simp]
lemma mem_cyclicFlats_iff {T : Finset α} : T ∈ S.cyclicFlats ↔ S.IsCyclicFlat T := by
  classical
  simp [cyclicFlats, isCyclicFlat_def]

/-- The deletion `S \ D` of a subset `D` from `S`, defined as `S.restrict (S.E \ D)`. -/
def delete (S : Semimatroid α) (D : Finset α) : Semimatroid α :=
  S.restrict (S.E \ D)

/-- Single-element deletion `S \ e`. -/
def deleteElem (S : Semimatroid α) (e : α) : Semimatroid α :=
  S.delete {e}

@[simp]
lemma delete_E (S : Semimatroid α) (D : Finset α) : (S.delete D).E = S.E \ D :=
  S.restrict_E_of_subset sdiff_subset

@[simp]
lemma deleteElem_E (S : Semimatroid α) (e : α) : (S.deleteElem e).E = S.E.erase e := by
  rw [deleteElem, delete_E, sdiff_singleton_eq_erase]

@[simp]
lemma mem_deleteElem_C_iff : Y ∈ (S.deleteElem e).C ↔ Y ∈ S.C ∧ e ∉ Y := by
  rw [deleteElem, delete, mem_restrict_C_iff]
  constructor
  · rintro ⟨hY, hsub⟩
    exact ⟨hY, fun heY ↦ (mem_sdiff.mp (hsub heY)).2 (mem_singleton_self e)⟩
  · rintro ⟨hY, heY⟩
    refine ⟨hY, fun x hx ↦ mem_sdiff.mpr ⟨S.subset_ground hY hx, ?_⟩⟩
    rw [mem_singleton]
    rintro rfl
    exact heY hx

lemma deleteElem_rk_of_notMem (heY : e ∉ Y) (hY : Y ∈ S.C) :
    (S.deleteElem e).rk Y = S.rk Y := by
  apply restrict_rk_of_subset
  intro x hx
  refine mem_sdiff.mpr ⟨S.subset_ground hY hx, ?_⟩
  rw [mem_singleton]; rintro rfl; exact heY hx

/-- The contraction `S / X` of a central set `X ∈ S.C` from `S`. -/
def contract (S : Semimatroid α) (X : Finset α) (hX : X ∈ S.C) : Semimatroid α where
  E := S.E \ X
  C := (S.E \ X).powerset.filter fun Y ↦ Y ∪ X ∈ S.C
  rk Y := if Y ⊆ S.E \ X ∧ Y ∪ X ∈ S.C then S.rk (Y ∪ X) - S.rk X else 0
  nonempty_C := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using hX⟩⟩
  subset_ground' Y hY := by
    rw [mem_filter, mem_powerset] at hY
    exact hY.1
  lower_C A B hB hAB := by
    rw [mem_filter, mem_powerset] at hB ⊢
    exact ⟨hAB.trans hB.1, S.lower_C hB.2 (union_subset_union_left hAB)⟩
  rk_eq_zero_of_notMem Y hY := by
    rw [mem_filter, mem_powerset] at hY
    simp [hY]
  rk_le_card' Y hY := by
    rw [mem_filter, mem_powerset] at hY
    simp only [hY.1, hY.2, and_self, ↓reduceIte]
    suffices ∀ n (A : Finset α), A ∪ X ∈ S.C → A.card = n → S.rk (A ∪ X) ≤ S.rk X + A.card by
      have h := this Y.card Y hY.2 rfl; omega
    intro n
    induction n with
    | zero =>
      intro A _ h0
      rw [card_eq_zero.mp h0, empty_union, card_empty, add_zero]
    | succ n ih =>
      intro A hAX hcard
      obtain ⟨e, heA⟩ := card_pos.mp (by omega : 0 < A.card)
      have hsub : A.erase e ∪ X ∈ S.C :=
        S.lower_C hAX (union_subset_union_left (erase_subset e A))
      have hcard' : (A.erase e).card = n := by rw [card_erase_of_mem heA]; omega
      have hih := ih (A.erase e) hsub hcard'
      have hu : insert e (A.erase e ∪ X) = A ∪ X := by
        rw [← insert_union, insert_erase heA]
      have hstep := S.rk_insert_le hsub (hu ▸ hAX)
      rw [hu] at hstep
      omega
  rk_mono' A B hA hB hAB := by
    rw [mem_filter, mem_powerset] at hA hB
    simp only [hA.1, hA.2, hB.1, hB.2, and_self, ↓reduceIte]
    exact Nat.sub_le_sub_right (S.rk_mono hA.2 hB.2 (union_subset_union_left hAB)) _
  rk_submod' A B hA hB hAB := by
    rw [mem_filter, mem_powerset] at hA hB hAB
    have hint1 : A ∩ B ⊆ S.E \ X := inter_subset_left.trans hA.1
    have hint2 : (A ∩ B) ∪ X ∈ S.C :=
      S.lower_C hA.2 (union_subset_union_left inter_subset_left)
    simp only [hA.1, hA.2, hB.1, hB.2, hAB.1, hAB.2, hint1, hint2, and_self, ↓reduceIte]
    have heq_inter : (A ∪ X) ∩ (B ∪ X) = (A ∩ B) ∪ X := by
      ext x; simp only [mem_inter, mem_union]; tauto
    have heq_union : (A ∪ X) ∪ (B ∪ X) = (A ∪ B) ∪ X := by
      ext x; simp only [mem_union]; tauto
    have hsub := S.rk_submod hA.2 hB.2 (heq_union ▸ hAB.2)
    rw [heq_inter, heq_union] at hsub
    have h1 : S.rk X ≤ S.rk (A ∪ X) := S.rk_mono hX hA.2 subset_union_right
    have h2 : S.rk X ≤ S.rk (B ∪ X) := S.rk_mono hX hB.2 subset_union_right
    have h3 : S.rk X ≤ S.rk ((A ∩ B) ∪ X) := S.rk_mono hX hint2 subset_union_right
    have h4 : S.rk X ≤ S.rk ((A ∪ B) ∪ X) := S.rk_mono hX hAB.2 subset_union_right
    omega
  union_mem_of_rk_eq' A B hA hB hr := by
    rw [mem_filter, mem_powerset] at hA hB ⊢
    have hint1 : A ∩ B ⊆ S.E \ X := inter_subset_left.trans hA.1
    have hint2 : (A ∩ B) ∪ X ∈ S.C :=
      S.lower_C hA.2 (union_subset_union_left inter_subset_left)
    simp only [hA.1, hA.2, hint1, hint2, and_self, ↓reduceIte] at hr
    have h1 : S.rk X ≤ S.rk (A ∪ X) := S.rk_mono hX hA.2 subset_union_right
    have h3 : S.rk X ≤ S.rk ((A ∩ B) ∪ X) := S.rk_mono hX hint2 subset_union_right
    have heq_inter : (A ∪ X) ∩ (B ∪ X) = (A ∩ B) ∪ X := by
      ext x; simp only [mem_inter, mem_union]; tauto
    have heq_union : (A ∪ X) ∪ (B ∪ X) = (A ∪ B) ∪ X := by
      ext x; simp only [mem_union]; tauto
    have hreq : S.rk (A ∪ X) = S.rk ((A ∪ X) ∩ (B ∪ X)) := by rw [heq_inter]; omega
    exact ⟨union_subset hA.1 hB.1, heq_union ▸ S.union_mem_of_rk_eq hA.2 hB.2 hreq⟩
  exists_insert_mem_of_rk_lt' A B hA hB hr := by
    rw [mem_filter, mem_powerset] at hA hB
    simp only [hA.1, hA.2, hB.1, hB.2, and_self, ↓reduceIte] at hr
    have hrlt : S.rk (A ∪ X) < S.rk (B ∪ X) := by omega
    obtain ⟨e, he, he_mem⟩ := S.exists_insert_mem_of_rk_lt hA.2 hB.2 hrlt
    have heBX : e ∈ B ∪ X := (mem_sdiff.mp he).1
    have henAX : e ∉ A ∪ X := (mem_sdiff.mp he).2
    have heB : e ∈ B := by
      rcases mem_union.mp heBX with h | h
      · exact h
      · exact (henAX (mem_union_right A h)).elim
    have henA : e ∉ A := fun h ↦ henAX (mem_union_left X h)
    have hsub : insert e A ⊆ S.E \ X := insert_subset (hB.1 heB) hA.1
    have hu : insert e A ∪ X = insert e (A ∪ X) := insert_union e A X
    exact ⟨e, mem_sdiff.mpr ⟨heB, henA⟩, mem_filter.mpr ⟨mem_powerset.mpr hsub, hu ▸ he_mem⟩⟩

/-- Single-element contraction `S / e` for `{e} ∈ S.C`. -/
def contractElem (S : Semimatroid α) (e : α) (he : {e} ∈ S.C) : Semimatroid α :=
  S.contract {e} he

@[simp]
lemma contract_E (S : Semimatroid α) (X : Finset α) (hX : X ∈ S.C) :
    (S.contract X hX).E = S.E \ X := by
  rfl

@[simp]
lemma mem_contract_C_iff {hX : X ∈ S.C} :
    Y ∈ (S.contract X hX).C ↔ Disjoint Y X ∧ Y ∪ X ∈ S.C := by
  simp only [contract, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hsub, hYX⟩
    refine ⟨disjoint_left.mpr fun a haY haX ↦ (mem_sdiff.mp (hsub haY)).2 haX, hYX⟩
  · rintro ⟨hdisj, hYX⟩
    refine ⟨fun a haY ↦ mem_sdiff.mpr ⟨S.subset_ground hYX (mem_union_left X haY),
      disjoint_left.mp hdisj haY⟩, hYX⟩

lemma contract_rk_of_mem {hX : X ∈ S.C} (hY : Y ∈ (S.contract X hX).C) :
    (S.contract X hX).rk Y = S.rk (Y ∪ X) - S.rk X := by
  have h1 : Y ⊆ S.E \ X := (S.contract X hX).subset_ground hY
  have h2 : Y ∪ X ∈ S.C := (mem_contract_C_iff.mp hY).2
  simp [contract, h1, h2]

@[simp]
lemma mem_contractElem_C_iff {he : {e} ∈ S.C} :
    Y ∈ (S.contractElem e he).C ↔ e ∉ Y ∧ insert e Y ∈ S.C := by
  rw [contractElem, mem_contract_C_iff, disjoint_singleton_right, union_singleton]

lemma contractElem_rk_of_mem {he : {e} ∈ S.C} (hY : Y ∈ (S.contractElem e he).C) :
    (S.contractElem e he).rk Y = S.rk (insert e Y) - S.rk {e} := by
  rw [contractElem, contract_rk_of_mem hY, union_singleton]

/-- Rank additivity under contraction: `S.rk X + (S.contract X hX).totalRank = S.totalRank`. -/
theorem totalRank_contract_add (hX : X ∈ S.C) :
    S.rk X + (S.contract X hX).totalRank = S.totalRank := by
  obtain ⟨Y, hY, hrY⟩ := (S.contract X hX).exists_central_rk_eq_totalRank
  have hY' := mem_contract_C_iff.mp hY
  have hle1 : S.rk X + (S.contract X hX).totalRank ≤ S.totalRank := by
    rw [← hrY, contract_rk_of_mem hY]
    have hm := S.rk_mono hX hY'.2 subset_union_right
    have htop := S.rk_le_totalRank (Y ∪ X)
    omega
  refine le_antisymm hle1 ?_
  obtain ⟨I, hIX, hI, hIcard⟩ := S.exists_isIndep_subset_card_eq_rk hX
  obtain ⟨B, hIB, hB⟩ := S.exists_isBase_superset_of_isIndep hI
  have hu := S.union_mem_and_rk_eq_of_rk_eq hI.1 hX hB.mem_C hIX hIB (by rw [hI.2, hIcard])
  have hBX_mem : B \ X ∈ (S.contract X hX).C := by
    rw [mem_contract_C_iff]
    refine ⟨sdiff_disjoint, ?_⟩
    have heq : (B \ X) ∪ X = X ∪ B := by ext a; simp only [mem_union, mem_sdiff]; tauto
    rw [heq]; exact hu.1
  have hle2 := (S.contract X hX).rk_le_totalRank (B \ X)
  rw [contract_rk_of_mem hBX_mem] at hle2
  have heq : (B \ X) ∪ X = X ∪ B := by ext a; simp only [mem_union, mem_sdiff]; tauto
  rw [heq, hu.2, hB.rk_eq_totalRank] at hle2
  have hXle := S.rk_le_totalRank X
  omega

/-- Loops in a contraction `S / X` correspond precisely to elements of `S.closure X \ X`. -/
theorem isLoop_contract_iff (hX : X ∈ S.C) :
    (S.contract X hX).IsLoop e ↔ e ∈ S.closure X \ X := by
  rw [isLoop_iff, mem_contract_C_iff, disjoint_singleton_left, singleton_union]
  constructor
  · rintro ⟨⟨heX, heXC⟩, hr0⟩
    have hY : {e} ∈ (S.contract X hX).C :=
      mem_contract_C_iff.mpr ⟨disjoint_singleton_left.mpr heX, by simpa using heXC⟩
    rw [contract_rk_of_mem hY, singleton_union] at hr0
    have hge := S.rk_le_rk_insert hX heXC
    have heE : e ∈ S.E := S.subset_ground heXC (mem_insert_self e X)
    exact mem_sdiff.mpr ⟨mem_closure_iff.mpr ⟨heE, heXC, by omega⟩, heX⟩
  · intro he
    rw [mem_sdiff, mem_closure_iff] at he
    obtain ⟨⟨_, heXC, hr_eq⟩, heX⟩ := he
    have hY : {e} ∈ (S.contract X hX).C :=
      mem_contract_C_iff.mpr ⟨disjoint_singleton_left.mpr heX, by simpa using heXC⟩
    refine ⟨⟨heX, heXC⟩, ?_⟩
    rw [contract_rk_of_mem hY, singleton_union, hr_eq, Nat.sub_self]

/-- A central set `X ∈ S.C` is a flat iff `S.contract X hX` has no loops (Fu 2025, Lemma 3.6). -/
theorem isFlat_iff_contract_loopless (hX : X ∈ S.C) :
    S.IsFlat X ↔ ∀ e, ¬ (S.contract X hX).IsLoop e := by
  rw [isFlat_def, and_iff_right hX]
  constructor
  · intro hcl e hloop
    have he := (S.isLoop_contract_iff hX).mp hloop
    rw [hcl, sdiff_self] at he
    exact notMem_empty e he
  · intro hno
    refine Subset.antisymm (fun e he ↦ ?_) (S.subset_closure hX)
    by_contra heX
    exact hno e ((S.isLoop_contract_iff hX).mpr (mem_sdiff.mpr ⟨he, heX⟩))

/-- Rank behavior of single-element deletion `S \ e`:
if `e` is an isthmus, `(S.deleteElem e).totalRank + 1 = S.totalRank`. -/
lemma totalRank_deleteElem_of_isIsthmus (he : S.IsIsthmus e) :
    (S.deleteElem e).totalRank + 1 = S.totalRank := by
  obtain ⟨B, hB⟩ := S.exists_isBase
  have heB : e ∈ B := he.2 B hB
  have hBe_ind : S.IsIndep (B.erase e) := hB.isIndep.subset (erase_subset e B)
  have hge : S.totalRank - 1 ≤ (S.deleteElem e).totalRank := by
    have h1 := (S.deleteElem e).rk_le_totalRank (B.erase e)
    rw [deleteElem_rk_of_notMem (notMem_erase e B) hBe_ind.1, hBe_ind.2,
      card_erase_of_mem heB, hB.card_eq_totalRank] at h1
    exact h1
  have hle : (S.deleteElem e).totalRank < S.totalRank := by
    obtain ⟨Y, hY, hrY⟩ := (S.deleteElem e).exists_central_rk_eq_totalRank
    rw [mem_deleteElem_C_iff] at hY
    rw [← hrY, deleteElem_rk_of_notMem hY.2 hY.1]
    exact (S.isIsthmus_iff_forall_notMem_rk_lt he.mem_C).mp he Y hY.1 hY.2
  omega

/-- If `e` is not an isthmus, `(S.deleteElem e).totalRank = S.totalRank`. -/
lemma totalRank_deleteElem_of_not_isIsthmus (he : ¬ S.IsIsthmus e) :
    (S.deleteElem e).totalRank = S.totalRank := by
  refine le_antisymm ?_ ?_
  · rw [totalRank_def]
    refine Finset.sup_le fun Y hY ↦ ?_
    rw [mem_deleteElem_C_iff] at hY
    rw [deleteElem_rk_of_notMem hY.2 hY.1]
    exact S.rk_le_totalRank Y
  · by_cases heC : {e} ∈ S.C
    · rw [isIsthmus_def, not_and_or] at he
      have hnot := he.resolve_left (not_not.mpr heC)
      push Not at hnot
      obtain ⟨B, hB, heB⟩ := hnot
      have hle := (S.deleteElem e).rk_le_totalRank B
      rw [deleteElem_rk_of_notMem heB hB.mem_C, hB.rk_eq_totalRank] at hle
      exact hle
    · obtain ⟨B, hB⟩ := S.exists_isBase
      have heB : e ∉ B := fun h ↦ heC (S.lower_C hB.mem_C (singleton_subset_iff.mpr h))
      have hle := (S.deleteElem e).rk_le_totalRank B
      rw [deleteElem_rk_of_notMem heB hB.mem_C, hB.rk_eq_totalRank] at hle
      exact hle

/-- If `{e} ∈ S.C` and `e` is not a loop, then `S.rk {e} = 1`. -/
lemma rk_singleton_of_not_isLoop (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) : S.rk {e} = 1 := by
  have hle : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  have hne : S.rk {e} ≠ 0 := fun h0 ↦ hnl (isLoop_iff.mpr ⟨he, h0⟩)
  omega

/-- If `{e} ∈ S.C` and `e` is not a loop, then
`(S.contractElem e he).totalRank + 1 = S.totalRank`. -/
lemma totalRank_contractElem_of_not_isLoop (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) :
    (S.contractElem e he).totalRank + 1 = S.totalRank := by
  have h := S.totalRank_contract_add he
  rw [S.rk_singleton_of_not_isLoop he hnl] at h
  rw [contractElem]
  omega

/-! ### Canonical Bridge from Finite Matroids and Non-Matroid Example -/

/-- Canonical embedding of a finite `Matroid α` as a `Semimatroid α`, where every subset of
`M.E` is central and `rk X = M.rk (X : Set α)`. -/
noncomputable def ofMatroid (M : Matroid α) [M.Finite] : Semimatroid α where
  E := M.ground_finite.toFinset
  C := M.ground_finite.toFinset.powerset
  rk X := if X ⊆ M.ground_finite.toFinset then M.rk (X : Set α) else 0
  nonempty_C := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  subset_ground' _ hX := mem_powerset.mp hX
  lower_C _ _ hY hXY := mem_powerset.mpr (hXY.trans (mem_powerset.mp hY))
  rk_eq_zero_of_notMem _ hX := by
    rw [mem_powerset] at hX; simp [hX]
  rk_le_card' X hX := by
    rw [mem_powerset] at hX
    simp only [hX, ↓reduceIte]
    have h := M.rk_le_ncard (Finset.finite_toSet X)
    rwa [Set.ncard_coe_finset] at h
  rk_mono' X Y hX hY hXY := by
    rw [mem_powerset] at hX hY
    simp only [hX, hY, ↓reduceIte]
    exact M.rk_mono (Finset.coe_subset.mpr hXY)
  rk_submod' X Y hX hY hXY := by
    rw [mem_powerset] at hX hY hXY
    have hint : X ∩ Y ⊆ M.ground_finite.toFinset := inter_subset_left.trans hX
    simp only [hX, hY, hXY, hint, ↓reduceIte, coe_inter, coe_union]
    exact M.rk_submod (X : Set α) (Y : Set α)
  union_mem_of_rk_eq' X Y hX hY _ :=
    mem_powerset.mpr (union_subset (mem_powerset.mp hX) (mem_powerset.mp hY))
  exists_insert_mem_of_rk_lt' X Y hX hY hr := by
    rw [mem_powerset] at hX hY
    simp only [hX, hY, ↓reduceIte] at hr
    have hnot : ¬ Y ⊆ X := fun hYX ↦ by
      have hm := M.rk_mono (Finset.coe_subset.mpr hYX); omega
    obtain ⟨e, heY, heX⟩ := Finset.not_subset.mp hnot
    exact ⟨e, mem_sdiff.mpr ⟨heY, heX⟩, mem_powerset.mpr (insert_subset (hY heY) hX)⟩

@[simp]
lemma ofMatroid_E (M : Matroid α) [M.Finite] :
    (ofMatroid M).E = M.ground_finite.toFinset := by
  rfl

@[simp]
lemma mem_ofMatroid_C_iff (M : Matroid α) [M.Finite] {X : Finset α} :
    X ∈ (ofMatroid M).C ↔ (X : Set α) ⊆ M.E := by
  simp [ofMatroid, Finset.subset_iff, Set.subset_def]

lemma ofMatroid_rk (M : Matroid α) [M.Finite] {X : Finset α} (hX : (X : Set α) ⊆ M.E) :
    (ofMatroid M).rk X = M.rk (X : Set α) := by
  have hsub : X ⊆ M.ground_finite.toFinset := by
    intro a ha; exact (Set.Finite.mem_toFinset _).mpr (hX ha)
  simp [ofMatroid, hsub]

/-- A concrete non-matroid semimatroid on `Fin 3` corresponding to two parallel affine lines
`0, 1` and one transverse line `2`: central sets are all subsets of `Fin 3` not containing
`{0, 1}`, and `rk X = X.card` on central sets (rank `2`). -/
def affineLineExample : Semimatroid (Fin 3) where
  E := Finset.univ
  C := Finset.univ.powerset.filter fun X ↦ ¬ ({0, 1} ⊆ X)
  rk X := if ¬ ({0, 1} ⊆ X) then X.card else 0
  nonempty_C := ⟨∅, by decide⟩
  subset_ground' _ _ := subset_univ _
  lower_C X Y hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hY ⊢
    exact fun h ↦ hY (h.trans hXY)
  rk_eq_zero_of_notMem X hX := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and, not_not] at hX
    simp [hX]
  rk_le_card' X hX := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX
    simp [hX]
  rk_mono' X Y hX hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY
    rw [ite_eq_left hX, ite_eq_left hY]
    exact card_le_card hXY
  rk_submod' X Y hX hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY hXY
    have hint : ¬ ({0, 1} ⊆ X ∩ Y) := fun h ↦ hX (h.trans inter_subset_left)
    rw [ite_eq_left hX, ite_eq_left hY, ite_eq_left hXY, ite_eq_left hint]
    have h := card_union_add_card_inter X Y
    omega
  union_mem_of_rk_eq' X Y hX hY hr := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY ⊢
    have hint : ¬ ({0, 1} ⊆ X ∩ Y) := fun h ↦ hX (h.trans inter_subset_left)
    rw [ite_eq_left hX, ite_eq_left hint] at hr
    have hsub : X ⊆ Y := by
      have heq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    rwa [union_eq_right.mpr hsub]
  exists_insert_mem_of_rk_lt' X Y hX hY hr := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY ⊢
    rw [ite_eq_left hX, ite_eq_left hY] at hr
    revert X Y hX hY hr
    decide

/-- `affineLineExample` has ground set `Finset.univ`. -/
@[simp]
lemma affineLineExample_E : affineLineExample.E = Finset.univ := by rfl

/-- The central sets of `affineLineExample` are all subsets of `Fin 3` not containing `{0, 1}`. -/
@[simp]
lemma affineLineExample_C :
    affineLineExample.C = Finset.univ.powerset.filter fun X ↦ ¬ ({0, 1} ⊆ X) := by rfl

/-- The rank function of `affineLineExample`. -/
@[simp]
lemma affineLineExample_rk (X : Finset (Fin 3)) :
    affineLineExample.rk X = if ¬ ({0, 1} ⊆ X) then X.card else 0 := by rfl

/-- `affineLineExample` is genuinely not a matroid: its ground set `Finset.univ` is not central. -/
theorem affineLineExample_ground_notMem : affineLineExample.E ∉ affineLineExample.C := by
  decide

/-- `affineLineExample` has total rank `2`. -/
theorem affineLineExample_totalRank : affineLineExample.totalRank = 2 := by
  decide

end Basic

end Semimatroid

end Matroid
