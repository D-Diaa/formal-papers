module

public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Two-Sided Stable Matchings, Gale–Shapley Deferred Acceptance, and Rural Hospitals

This module develops classical two-sided one-to-one stable matching theory directly on canonical
`Mathlib` partial bijections `U ≃. A` (`PEquiv U A`) and family-of-linear-orders rankings
`(Fu : U → LinearOrder A)` and `(Fa : A → LinearOrder U)` (`a < b` meaning `b` is strictly
preferred over `a`):

1. **Blocking pairs and stability**: `GameTheory.userStrictlyPrefers`,
   `GameTheory.armStrictlyPrefers`, `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`,
   and `GameTheory.stableMatchings`, together with `PEquiv.symm` duality exchanging `(Fu, Fa)` with
   `(Fa, Fu)`.
2. **Gale–Shapley deferred acceptance**: `GameTheory.userOptimalMatching` and
   `GameTheory.armOptimalMatching`, proving existence of stable matchings on finite markets
   (`GameTheory.isStableMatching_userOptimalMatching`, `GameTheory.nonempty_stableMatchings`),
   user-optimality and arm-pessimality of `userOptimalMatching`, and user-pessimality and
   arm-optimality of `armOptimalMatching`.
3. **Rural Hospitals / Lone Wolf invariance**: `GameTheory.isSome_eq_of_isStableMatching` and
   `GameTheory.symm_isSome_eq_of_isStableMatching` prove that the set of matched users and matched
   arms is invariant across all stable matchings; `GameTheory.isSome_of_isStableMatching_of_card_le`
   proves that every user is matched whenever `Fintype.card U ≤ Fintype.card A`.
4. **Multiplicity benchmark**: `GameTheory.exists_fin_two_userOptimal_ne_armOptimal` exhibits a
   strict ranking on `Fin 2` where `userOptimalMatching` and `armOptimalMatching` are distinct.

## Main declarations

- `GameTheory.userStrictlyPrefers`, `GameTheory.armStrictlyPrefers`,
  `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`, `GameTheory.stableMatchings`.
- `GameTheory.userOptimalMatching`, `GameTheory.armOptimalMatching`,
  `GameTheory.isStableMatching_userOptimalMatching`,
  `GameTheory.isStableMatching_armOptimalMatching`, `GameTheory.nonempty_stableMatchings`.
- `GameTheory.userOptimalMatching_optimal`, `GameTheory.userOptimalMatching_armPessimal`,
  `GameTheory.armOptimalMatching_userPessimal`, `GameTheory.armOptimalMatching_optimal`.
- `GameTheory.isSome_eq_of_isStableMatching`, `GameTheory.symm_isSome_eq_of_isStableMatching`,
  `GameTheory.isSome_of_isStableMatching_of_card_le`,
  `GameTheory.exists_fin_two_userOptimal_ne_armOptimal`.
-/

public section

namespace GameTheory

section Definitions

variable {U A : Type*}

private theorem pequiv_symm_eq_some_iff {M : U ≃. A} {i : U} {j : A} :
    M.symm j = some i ↔ M i = some j := by
  simpa [Option.mem_def] using (M.mem_iff_mem (a := i) (b := j))

/-- User `i` strictly prefers arm `j` over her current partner `M i` under strict user rankings
`Fu : U → LinearOrder A` (with any arm preferred over being unmatched `none`). -/
def userStrictlyPrefers (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) : Prop :=
  match M i with
  | none => True
  | some j₀ => @LT.lt A (Fu i).toLT j₀ j

theorem userStrictlyPrefers_def (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) :
    userStrictlyPrefers Fu M i j =
      match M i with
      | none => True
      | some j₀ => @LT.lt A (Fu i).toLT j₀ j := by rfl

@[simp]
theorem userStrictlyPrefers_iff {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    userStrictlyPrefers Fu M i j ↔
      ∀ j₀ : A, M i = some j₀ → @LT.lt A (Fu i).toLT j₀ j := by
  cases h : M i <;> simp [userStrictlyPrefers, h]

/-- Arm `j` strictly prefers user `i` over its current partner `M.symm j` under strict arm rankings
`Fa : A → LinearOrder U` (with any user preferred over being unmatched `none`). -/
def armStrictlyPrefers (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) : Prop :=
  match M.symm j with
  | none => True
  | some i₀ => @LT.lt U (Fa j).toLT i₀ i

theorem armStrictlyPrefers_def (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) :
    armStrictlyPrefers Fa M j i =
      match M.symm j with
      | none => True
      | some i₀ => @LT.lt U (Fa j).toLT i₀ i := by rfl

@[simp]
theorem armStrictlyPrefers_iff {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    armStrictlyPrefers Fa M j i ↔
      ∀ i₀ : U, M.symm j = some i₀ → @LT.lt U (Fa j).toLT i₀ i := by
  cases h : M.symm j <;> simp [armStrictlyPrefers, h]

theorem userStrictlyPrefers_symm {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    userStrictlyPrefers Fa M.symm j i ↔ armStrictlyPrefers Fa M j i := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rfl

theorem armStrictlyPrefers_symm {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    armStrictlyPrefers Fu M.symm i j ↔ userStrictlyPrefers Fu M i j := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rw [PEquiv.symm_symm]

/-- Pair `(i, j)` blocks matching `M` under `(Fu, Fa)` if `i` strictly prefers `j` to `M i` and `j`
strictly prefers `i` to `M.symm j`. -/
def IsBlockingPair (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) : Prop :=
  userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i

theorem isBlockingPair_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) :
    IsBlockingPair Fu Fa M i j =
      (userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i) := by rfl

@[simp, grind =]
theorem isBlockingPair_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} :
    IsBlockingPair Fu Fa M i j ↔
      userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i := by rfl

theorem IsBlockingPair.ne_some {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} (h : IsBlockingPair Fu Fa M i j) : M i ≠ some j := by
  intro hM
  let _ := Fu i
  exact lt_irrefl j (userStrictlyPrefers_iff.mp h.1 j hM)

theorem isBlockingPair_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {j : A} {i : U} :
    IsBlockingPair Fa Fu M.symm j i ↔ IsBlockingPair Fu Fa M i j := by
  rw [isBlockingPair_iff, isBlockingPair_iff, userStrictlyPrefers_symm, armStrictlyPrefers_symm,
    and_comm]

/-- A matching `M : U ≃. A` is stable under `(Fu, Fa)` if it admits no blocking pair. -/
def IsStableMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) : Prop :=
  ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j

theorem isStableMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) :
    IsStableMatching Fu Fa M = ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

@[simp, grind =]
theorem isStableMatching_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fu Fa M ↔ ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

/-- The set of all stable matchings under strict rankings `(Fu, Fa)`. -/
def stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) : Set (U ≃. A) :=
  {M | IsStableMatching Fu Fa M}

theorem stableMatchings_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    stableMatchings Fu Fa = {M | IsStableMatching Fu Fa M} := by rfl

@[simp]
theorem mem_stableMatchings_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    M ∈ stableMatchings Fu Fa ↔ IsStableMatching Fu Fa M := by rfl

theorem isStableMatching_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fa Fu M.symm ↔ IsStableMatching Fu Fa M := by
  simp only [isStableMatching_iff, isBlockingPair_symm]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

end Definitions

section GaleShapleyHelpers

private def gsProposes {U A : Type*} (Fu : U → LinearOrder A) (R : U → Finset A)
    (i : U) (j : A) : Prop :=
  ∃ hne : (R i).Nonempty, @Finset.max' A (Fu i) (R i) hne = j

private theorem gsProposes_mem {U A : Type*} {Fu : U → LinearOrder A}
    {R : U → Finset A} {i : U} {j : A} (h : gsProposes Fu R i j) : j ∈ R i := by
  rcases h with ⟨hne, rfl⟩
  let _ := Fu i
  exact Finset.max'_mem (R i) hne

private noncomputable def gsProposers {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (R : U → Finset A) (j : A) : Finset U := by
  classical
  exact Finset.univ.filter fun i ↦ gsProposes Fu R i j

private theorem mem_gsProposers_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {R : U → Finset A} {j : A} {i : U} : i ∈ gsProposers Fu R j ↔ gsProposes Fu R i j := by
  classical
  simp [gsProposers]

private noncomputable def gsHeld {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (j : A) : Option U := by
  classical
  exact if h : (gsProposers Fu R j).Nonempty then
    some (@Finset.max' U (Fa j) (gsProposers Fu R j) h)
  else none

private theorem gsHeld_eq_some_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {j : A} {i : U} :
    gsHeld Fu Fa R j = some i ↔
      ∃ h : (gsProposers Fu R j).Nonempty,
        @Finset.max' U (Fa j) (gsProposers Fu R j) h = i := by
  classical
  unfold gsHeld
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem gsProposes_of_gsHeld_eq_some {U A : Type*} [Fintype U]
    {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {R : U → Finset A} {j : A} {i : U}
    (h : gsHeld Fu Fa R j = some i) : gsProposes Fu R i j := by
  obtain ⟨hne, rfl⟩ := gsHeld_eq_some_iff.mp h
  let _ := Fa j
  exact mem_gsProposers_iff.mp (Finset.max'_mem (gsProposers Fu R j) hne)

private theorem le_gsHeld_of_gsProposes {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {i : U} {j : A} (hp : gsProposes Fu R i j) :
    ∃ i' : U, gsHeld Fu Fa R j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hmem : i ∈ gsProposers Fu R j := mem_gsProposers_iff.mpr hp
  have hne : (gsProposers Fu R j).Nonempty := ⟨i, hmem⟩
  let l := Fa j
  refine ⟨@Finset.max' U l (gsProposers Fu R j) hne, gsHeld_eq_some_iff.mpr ⟨hne, rfl⟩, ?_⟩
  exact @Finset.le_max' U l (gsProposers Fu R j) i hmem

private noncomputable def gsStep {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (i : U) : Finset A := by
  classical
  exact (R i).filter fun j ↦ gsProposes Fu R i j → gsHeld Fu Fa R j = some i

private theorem mem_gsStep_iff {U A : Type*} [Fintype U] {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {R : U → Finset A} {i : U} {j : A} :
    j ∈ gsStep Fu Fa R i ↔ j ∈ R i ∧ (gsProposes Fu R i j → gsHeld Fu Fa R j = some i) := by
  classical
  simp [gsStep]

private theorem gsStep_subset {U A : Type*} [Fintype U] (Fu : U → LinearOrder A)
    (Fa : A → LinearOrder U) (R : U → Finset A) (i : U) : gsStep Fu Fa R i ⊆ R i :=
  fun _ hj ↦ (mem_gsStep_iff.mp hj).1

end GaleShapleyHelpers

section GaleShapley

variable {U A : Type*} [Fintype U] [Fintype A]

private noncomputable def gsIter (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ) :
    U → Finset A :=
  (gsStep Fu Fa)^[n] fun _ ↦ Finset.univ

private theorem gsIter_succ (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ) :
    gsIter Fu Fa (n + 1) = gsStep Fu Fa (gsIter Fu Fa n) :=
  Function.iterate_succ_apply' (gsStep Fu Fa) n _

private theorem gsIter_antitone (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    Antitone (gsIter Fu Fa) := by
  refine antitone_nat_of_succ_le fun n i ↦ ?_
  rw [gsIter_succ]
  exact gsStep_subset Fu Fa (gsIter Fu Fa n) i

private theorem gsHeld_mono_succ (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (n : ℕ)
    {j : A} {i : U} (h : gsHeld Fu Fa (gsIter Fu Fa n) j = some i) :
    ∃ i' : U, gsHeld Fu Fa (gsIter Fu Fa (n + 1)) j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hp : gsProposes Fu (gsIter Fu Fa n) i j := gsProposes_of_gsHeld_eq_some h
  have hj_next : j ∈ gsIter Fu Fa (n + 1) i := by
    rw [gsIter_succ, mem_gsStep_iff]
    exact ⟨gsProposes_mem hp, fun _ ↦ h⟩
  have hp_next : gsProposes Fu (gsIter Fu Fa (n + 1)) i j := by
    refine ⟨⟨j, hj_next⟩, ?_⟩
    let l := Fu i
    rcases hp with ⟨hne, hmax⟩
    refine le_antisymm ?_ (@Finset.le_max' A l (gsIter Fu Fa (n + 1) i) j hj_next)
    have hmem_old : @Finset.max' A l (gsIter Fu Fa (n + 1) i) ⟨j, hj_next⟩ ∈ gsIter Fu Fa n i :=
      gsIter_antitone Fu Fa (Nat.le_succ n) i
        (@Finset.max'_mem A l (gsIter Fu Fa (n + 1) i) ⟨j, hj_next⟩)
    simpa [hmax] using @Finset.le_max' A l (gsIter Fu Fa n i) _ hmem_old
  exact le_gsHeld_of_gsProposes hp_next

private theorem gsHeld_mono_le (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) {m n : ℕ}
    (hmn : m ≤ n) {j : A} {i : U} (h : gsHeld Fu Fa (gsIter Fu Fa m) j = some i) :
    ∃ i' : U, gsHeld Fu Fa (gsIter Fu Fa n) j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  induction n, hmn using Nat.le_induction with
  | base =>
    let _ := Fa j
    exact ⟨i, h, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨i₁, hi₁, hle₁⟩ := ih
    obtain ⟨i₂, hi₂, hle₂⟩ := gsHeld_mono_succ Fu Fa k hi₁
    let _ := Fa j
    exact ⟨i₂, hi₂, le_trans hle₁ hle₂⟩

private theorem gsStep_fixed_at_bound (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    gsStep Fu Fa (gsIter Fu Fa (Fintype.card U * Fintype.card A)) =
      gsIter Fu Fa (Fintype.card U * Fintype.card A) := by
  classical
  let totalCard : (U → Finset A) → ℕ := fun R ↦ ∑ i : U, (R i).card
  have h0 : totalCard (gsIter Fu Fa 0) = Fintype.card U * Fintype.card A := by
    simp [totalCard, gsIter]
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card U * Fintype.card A,
      totalCard (gsIter Fu Fa (k + 1)) < totalCard (gsIter Fu Fa k) := by
    intro k hk
    have hk_ne : gsStep Fu Fa (gsIter Fu Fa k) ≠ gsIter Fu Fa k := by
      intro heq
      apply hne
      have hconst : ∀ d : ℕ, gsIter Fu Fa (k + d) = gsIter Fu Fa k := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih => rw [← Nat.add_assoc, gsIter_succ, ih, heq]
      have hN := hconst (Fintype.card U * Fintype.card A - k)
      rw [Nat.add_sub_of_le hk] at hN
      rw [hN, heq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, gsIter Fu Fa (k + 1) i₀ ≠ gsIter Fu Fa k i₀ := by
      simpa [funext_iff, gsIter_succ] using hk_ne
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (gsIter_antitone Fu Fa k.le_succ i)) ?_
    exact ⟨i₀, Finset.mem_univ i₀,
      Finset.card_lt_card ((gsIter_antitone Fu Fa k.le_succ i₀).ssubset_of_ne hi₀)⟩
  have hbound : ∀ k ≤ Fintype.card U * Fintype.card A + 1,
      totalCard (gsIter Fu Fa k) + k ≤ Fintype.card U * Fintype.card A := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk' : k ≤ Fintype.card U * Fintype.card A := Nat.le_of_succ_le_succ hk
      have ih' := ih (Nat.le_succ_of_le hk')
      have hlt := hstrict k hk'
      omega
  have := hbound (Fintype.card U * Fintype.card A + 1) le_rfl
  omega

private noncomputable def gsFinal (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U → Finset A :=
  gsIter Fu Fa (Fintype.card U * Fintype.card A)

private theorem gsFinal_fixed (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    gsStep Fu Fa (gsFinal Fu Fa) = gsFinal Fu Fa :=
  gsStep_fixed_at_bound Fu Fa

private theorem gsHeld_gsFinal_of_gsProposes {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {i : U} {j : A} (hp : gsProposes Fu (gsFinal Fu Fa) i j) :
    gsHeld Fu Fa (gsFinal Fu Fa) j = some i := by
  have hj : j ∈ gsStep Fu Fa (gsFinal Fu Fa) i := by
    rw [gsFinal_fixed]
    exact gsProposes_mem hp
  exact (mem_gsStep_iff.mp hj).2 hp

/-- The user-optimal (and arm-pessimal) stable matching produced by user-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A := by
  classical
  exact
    { toFun := fun i ↦
        if h : (gsFinal Fu Fa i).Nonempty then
          some (@Finset.max' A (Fu i) (gsFinal Fu Fa i) h)
        else none
      invFun := fun j ↦ gsHeld Fu Fa (gsFinal Fu Fa) j
      inv := fun i j ↦ by
        constructor
        · intro hj
          obtain ⟨h, hmax⟩ := gsProposes_of_gsHeld_eq_some hj
          split_ifs
          exact congrArg some hmax
        · intro hi
          split_ifs at hi with h
          exact gsHeld_gsFinal_of_gsProposes ⟨h, Option.some.inj hi⟩ }

private theorem userOptimalMatching_apply_eq_some_iff {Fu : U → LinearOrder A}
    {Fa : A → LinearOrder U} {i : U} {j : A} :
    userOptimalMatching Fu Fa i = some j ↔ gsProposes Fu (gsFinal Fu Fa) i j := by
  classical
  unfold userOptimalMatching gsProposes
  dsimp
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The arm-optimal (and user-pessimal) stable matching produced by arm-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A :=
  (userOptimalMatching Fa Fu).symm

theorem armOptimalMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    armOptimalMatching Fu Fa = (userOptimalMatching Fa Fu).symm := by rfl

@[simp]
theorem armOptimalMatching_symm (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (armOptimalMatching Fu Fa).symm = userOptimalMatching Fa Fu := by
  simp [armOptimalMatching]

/-- User-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (userOptimalMatching Fu Fa) := by
  intro i j ⟨hu, ha⟩
  have hj_not_final : j ∉ gsFinal Fu Fa i := by
    intro hj_mem
    have hne : (gsFinal Fu Fa i).Nonempty := ⟨j, hj_mem⟩
    let l := Fu i
    have hm : userOptimalMatching Fu Fa i = some (@Finset.max' A l (gsFinal Fu Fa i) hne) :=
      userOptimalMatching_apply_eq_some_iff.mpr ⟨hne, rfl⟩
    have hlt : @LT.lt A l.toLT (@Finset.max' A l (gsFinal Fu Fa i) hne) j :=
      userStrictlyPrefers_iff.mp hu _ hm
    exact not_lt_of_ge (@Finset.le_max' A l (gsFinal Fu Fa i) j hj_mem) hlt
  have hex : ∃ k < Fintype.card U * Fintype.card A,
      j ∈ gsIter Fu Fa k i ∧ j ∉ gsIter Fu Fa (k + 1) i := by
    by_contra! hall
    have hmem : ∀ k ≤ Fintype.card U * Fintype.card A, j ∈ gsIter Fu Fa k i := by
      intro k hk
      induction k with
      | zero => simp [gsIter]
      | succ k ih => exact hall k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
    exact hj_not_final (hmem _ le_rfl)
  obtain ⟨k, hk_lt, hj_k, hj_k1⟩ := hex
  rw [gsIter_succ, mem_gsStep_iff, not_and] at hj_k1
  have hnot_imp := hj_k1 hj_k
  push Not at hnot_imp
  rcases hnot_imp with ⟨hp_k, hheld_ne⟩
  obtain ⟨i₁, hi₁, hle₁⟩ := le_gsHeld_of_gsProposes hp_k
  let la := Fa j
  have hlt₁ : @LT.lt U la.toLT i i₁ := lt_of_le_of_ne hle₁ fun heq ↦ hheld_ne (heq ▸ hi₁)
  obtain ⟨i₂, hi₂, hle₂⟩ := gsHeld_mono_le Fu Fa (Nat.le_of_lt hk_lt) hi₁
  have hsymm : (userOptimalMatching Fu Fa).symm j = some i₂ := hi₂
  have hlt₂ : @LT.lt U la.toLT i₂ i := armStrictlyPrefers_iff.mp ha i₂ hsymm
  exact lt_asymm hlt₁ (lt_of_le_of_lt hle₂ hlt₂)

/-- Arm-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  rw [← isStableMatching_symm, armOptimalMatching_symm]
  exact isStableMatching_userOptimalMatching Fa Fu

private theorem mem_gsIter_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) (n : ℕ) {i : U} {j : A} (hij : M i = some j) :
    j ∈ gsIter Fu Fa n i := by
  induction n generalizing i j with
  | zero => simp [gsIter]
  | succ n ih =>
    rw [gsIter_succ, mem_gsStep_iff]
    refine ⟨ih hij, fun hp ↦ ?_⟩
    by_contra hne
    obtain ⟨i', hi', hle⟩ := le_gsHeld_of_gsProposes hp
    let la := Fa j
    have hlt_arm : @LT.lt U la.toLT i i' := lt_of_le_of_ne hle fun heq ↦ hne (heq ▸ hi')
    have hp' : gsProposes Fu (gsIter Fu Fa n) i' j := gsProposes_of_gsHeld_eq_some hi'
    have hsymm_j : M.symm j = some i := pequiv_symm_eq_some_iff.mpr hij
    have ha_pref : armStrictlyPrefers Fa M j i' := by
      rw [armStrictlyPrefers_iff]
      intro i₀ hi₀
      rw [hsymm_j, Option.some.injEq] at hi₀
      subst hi₀
      exact hlt_arm
    have hu_pref : userStrictlyPrefers Fu M i' j := by
      rw [userStrictlyPrefers_iff]
      intro j' hj'
      have hj'_mem : j' ∈ gsIter Fu Fa n i' := ih hj'
      let lu := Fu i'
      rcases hp' with ⟨hne', hmax'⟩
      have hle' : @LE.le A lu.toLE j' j := by
        simpa [hmax'] using @Finset.le_max' A lu (gsIter Fu Fa n i') j' hj'_mem
      refine lt_of_le_of_ne hle' fun heq ↦ ?_
      subst heq
      have hs' : M.symm j' = some i' := pequiv_symm_eq_some_iff.mpr hj'
      have hi'_eq : i' = i := Option.some.inj (hs'.symm.trans hsymm_j)
      exact (ne_of_lt hlt_arm) hi'_eq.symm
    exact hM i' j ⟨hu_pref, ha_pref⟩

/-- **User-optimality of user-proposing Gale–Shapley**: for every stable matching `M` and every
user `i` matched to `j` in `M`, `userOptimalMatching Fu Fa` matches `i` to an arm at least as
preferred as `j`. -/
theorem userOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {i : U} {j : A} (hij : M i = some j) :
    ∃ j' : A, userOptimalMatching Fu Fa i = some j' ∧ @LE.le A (Fu i).toLE j j' := by
  have hj_mem : j ∈ gsFinal Fu Fa i := mem_gsIter_of_isStableMatching hM _ hij
  have hne : (gsFinal Fu Fa i).Nonempty := ⟨j, hj_mem⟩
  let lu := Fu i
  exact ⟨@Finset.max' A lu (gsFinal Fu Fa i) hne,
    userOptimalMatching_apply_eq_some_iff.mpr ⟨hne, rfl⟩,
    @Finset.le_max' A lu (gsFinal Fu Fa i) j hj_mem⟩

private theorem ruralHospitals_compare_userOptimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) :
    (∀ i : U, (M i).isSome = (userOptimalMatching Fu Fa i).isSome) ∧
      (∀ j : A, (M.symm j).isSome = ((userOptimalMatching Fu Fa).symm j).isSome) ∧
      (∀ (j : A) (i₀ i : U), (userOptimalMatching Fu Fa).symm j = some i₀ → M.symm j = some i →
        @LE.le U (Fa j).toLE i₀ i) := by
  classical
  let M₀ := userOptimalMatching Fu Fa
  let S : Finset U := Finset.univ.filter fun i ↦ M₀ i ≠ M i
  have hS_some : ∀ i ∈ S, ∃ j₁ : A, M₀ i = some j₁ ∧ userStrictlyPrefers Fu M i j₁ := by
    intro i hi
    have hne : M₀ i ≠ M i := (Finset.mem_filter.mp hi).2
    cases h₀ : M₀ i with
    | none =>
      cases hm : M i with
      | none => exact absurd (h₀.trans hm.symm) hne
      | some j =>
        obtain ⟨j', hj', -⟩ := userOptimalMatching_optimal hM hm
        change M₀ i = some j' at hj'
        rw [h₀] at hj'
        cases hj'
    | some j₁ =>
      refine ⟨j₁, rfl, userStrictlyPrefers_iff.mpr fun j₂ hm ↦ ?_⟩
      obtain ⟨j', hj', hle⟩ := userOptimalMatching_optimal hM hm
      change M₀ i = some j' at hj'
      rw [h₀, Option.some.injEq] at hj'
      subst hj'
      let _ := Fu i
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      subst heq
      exact hne (h₀.trans hm.symm)
  have hS_step : ∀ i ∈ S, ∀ j₁ : A, M₀ i = some j₁ →
      ∃ u ∈ S, M.symm j₁ = some u ∧ @LT.lt U (Fa j₁).toLT i u := by
    intro i hi j₁ hj₁
    obtain ⟨j₁', hj₁', hu_pref⟩ := hS_some i hi
    rw [hj₁, Option.some.injEq] at hj₁'
    subst hj₁'
    have hnot_arm : ¬ armStrictlyPrefers Fa M j₁ i := fun ha ↦ hM i j₁ ⟨hu_pref, ha⟩
    rw [armStrictlyPrefers_iff] at hnot_arm
    push Not at hnot_arm
    obtain ⟨u, hu_symm, hle_iu⟩ := hnot_arm
    let la := Fa j₁
    have hu_ne : u ≠ i := by
      intro heq_u
      subst heq_u
      have hMu : M u = some j₁ := pequiv_symm_eq_some_iff.mp hu_symm
      exact (Finset.mem_filter.mp hi).2 (hj₁.trans hMu.symm)
    have hlt : @LT.lt U la.toLT i u := lt_of_le_of_ne hle_iu hu_ne.symm
    have hu_S : u ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun heq ↦ hu_ne ?_⟩
      have hM₀u : M₀ u = some j₁ := heq.trans (pequiv_symm_eq_some_iff.mp hu_symm)
      have hs1 := pequiv_symm_eq_some_iff.mpr hM₀u
      have hs2 := pequiv_symm_eq_some_iff.mpr hj₁
      exact Option.some.inj (hs1.symm.trans hs2)
    exact ⟨u, hu_S, hu_symm, hlt⟩
  let f : S → A := fun i ↦ (hS_some i.1 i.2).choose
  have hf_spec : ∀ i : S, M₀ i.1 = some (f i) := fun i ↦ (hS_some i.1 i.2).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    ext
    have h1 := hf_spec i₁
    have h2 : M₀ i₂.1 = some (f i₁) := heq ▸ hf_spec i₂
    have hs1 := pequiv_symm_eq_some_iff.mpr h1
    have hs2 := pequiv_symm_eq_some_iff.mpr h2
    exact Option.some.inj (hs1.symm.trans hs2)
  let g : S → S := fun i ↦
    ⟨(hS_step i.1 i.2 (f i) (hf_spec i)).choose,
      (hS_step i.1 i.2 (f i) (hf_spec i)).choose_spec.1⟩
  have hg_spec : ∀ i : S, M.symm (f i) = some (g i).1 :=
    fun i ↦ (hS_step i.1 i.2 (f i) (hf_spec i)).choose_spec.2.1
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    apply hf_inj
    have h1 : M (g i₁).1 = some (f i₁) := pequiv_symm_eq_some_iff.mp (hg_spec i₁)
    have h2 : M (g i₂).1 = some (f i₂) := pequiv_symm_eq_some_iff.mp (hg_spec i₂)
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · obtain ⟨j₁, hj₁, -⟩ := hS_some i hi
      obtain ⟨i₀, hi₀⟩ := hg_surj ⟨i, hi⟩
      have hMi : M i = some (f i₀) := by
        have := pequiv_symm_eq_some_iff.mp (hg_spec i₀)
        simpa [hi₀] using this
      simp [M₀, hj₁, hMi]
    · have heq : M₀ i = M i := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [M₀, heq]
  · intro j
    cases h₀ : M₀.symm j with
    | none =>
      cases hm : M.symm j with
      | none => rfl
      | some u =>
        have hMu : M u = some j := pequiv_symm_eq_some_iff.mp hm
        have hu_S : u ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, fun heq ↦ ?_⟩
          have hM₀u : M₀.symm j = some u := pequiv_symm_eq_some_iff.mpr (heq.trans hMu)
          rw [h₀] at hM₀u
          cases hM₀u
        obtain ⟨i₀, hi₀⟩ := hg_surj ⟨u, hu_S⟩
        have hMu' : M u = some (f i₀) := by
          have := pequiv_symm_eq_some_iff.mp (hg_spec i₀)
          simpa [hi₀] using this
        have hfj : f i₀ = j := Option.some.inj (hMu'.symm.trans hMu)
        have hM₀j : M₀.symm j = some i₀.1 :=
          pequiv_symm_eq_some_iff.mpr (hfj ▸ hf_spec i₀)
        rw [h₀] at hM₀j
        cases hM₀j
    | some i =>
      have hM₀i : M₀ i = some j := pequiv_symm_eq_some_iff.mp h₀
      by_cases hi : i ∈ S
      · obtain ⟨u, _, hu_symm, -⟩ := hS_step i hi j hM₀i
        simp [hu_symm]
      · have heq : M₀ i = M i := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hMj : M.symm j = some i := pequiv_symm_eq_some_iff.mpr (heq.symm.trans hM₀i)
        simp [hMj]
  · intro j i₀ i h₀ hm
    have hM₀i₀ : M₀ i₀ = some j := pequiv_symm_eq_some_iff.mp h₀
    let la := Fa j
    by_cases hi₀ : i₀ ∈ S
    · obtain ⟨u, _, hu_symm, hlt⟩ := hS_step i₀ hi₀ j hM₀i₀
      rw [hm, Option.some.injEq] at hu_symm
      subst hu_symm
      exact le_of_lt hlt
    · have heq : M₀ i₀ = M i₀ := by
        by_contra hne
        exact hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩)
      have hMj : M.symm j = some i₀ := pequiv_symm_eq_some_iff.mpr (heq.symm.trans hM₀i₀)
      rw [hm, Option.some.injEq] at hMj
      subst hMj
      exact le_rfl

/-- **Arm-pessimality of user-proposing Gale–Shapley**: every stable matching `M` matches each
matched arm `j` to a user at least as preferred by `j` as `(userOptimalMatching Fu Fa).symm j`. -/
theorem userOptimalMatching_armPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {j : A} {i₀ : U}
    (hj : (userOptimalMatching Fu Fa).symm j = some i₀) :
    ∃ i : U, M.symm j = some i ∧ @LE.le U (Fa j).toLE i₀ i := by
  have hcomp := ruralHospitals_compare_userOptimal hM
  have his : (M.symm j).isSome := by
    rw [hcomp.2.1 j, hj]
    rfl
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
  exact ⟨i, hi, hcomp.2.2 j i₀ i hj hi⟩

/-- **User-pessimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
matched user `i`, `armOptimalMatching Fu Fa` matches `i` to an arm no more preferred by `i` than
`M i`. -/
theorem armOptimalMatching_userPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {i : U} {j₀ : A}
    (hi : armOptimalMatching Fu Fa i = some j₀) :
    ∃ j : A, M i = some j ∧ @LE.le A (Fu i).toLE j₀ j := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  have hi' : (userOptimalMatching Fa Fu).symm i = some j₀ := hi
  obtain ⟨j, hj, hle⟩ := userOptimalMatching_armPessimal hM' hi'
  exact ⟨j, by simpa using hj, hle⟩

/-- **Arm-optimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
arm `j` matched to `i` in `M`, `(armOptimalMatching Fu Fa).symm` matches `j` to a user at least as
preferred by `j` as `i`. -/
theorem armOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {j : A} {i : U} (hji : M.symm j = some i) :
    ∃ i' : U, (armOptimalMatching Fu Fa).symm j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  obtain ⟨i', hi', hle⟩ := userOptimalMatching_optimal hM' hji
  exact ⟨i', by simpa using hi', hle⟩

/-- When `Fintype.card U ≤ Fintype.card A`, every user `i : U` is matched in every stable matching
under `(Fu, Fa)`. -/
theorem isSome_of_isStableMatching_of_card_le {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) (hcard : Fintype.card U ≤ Fintype.card A)
    (i : U) : (M i).isSome := by
  classical
  by_contra hnone
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
  let U_m : Finset U := Finset.univ.filter fun u ↦ (M u).isSome
  have hU_lt : U_m.card < Fintype.card U :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hall ↦ by
      have : i ∈ U_m := hall ▸ Finset.mem_univ i
      simp [U_m, hnone] at this)
  have his : ∀ u : U_m, (M u.1).isSome := fun u ↦ (Finset.mem_filter.mp u.2).2
  let φ : U_m → A := fun u ↦ (M u.1).get (his u)
  have hφ_spec : ∀ u : U_m, M u.1 = some (φ u) := fun u ↦ (Option.some_get (his u)).symm
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    ext
    have h1 := hφ_spec u₁
    have h2 : M u₂.1 = some (φ u₁) := heq ▸ hφ_spec u₂
    have hs1 := pequiv_symm_eq_some_iff.mpr h1
    have hs2 := pequiv_symm_eq_some_iff.mpr h2
    exact Option.some.inj (hs1.symm.trans hs2)
  have himg_lt : (U_m.attach.image φ).card < Fintype.card A := by
    calc
      (U_m.attach.image φ).card = U_m.attach.card := Finset.card_image_of_injective _ hφ_inj
      _ = U_m.card := Finset.card_attach
      _ < Fintype.card U := hU_lt
      _ ≤ Fintype.card A := hcard
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := U_m.attach.image φ) (t := Finset.univ) (by simpa using himg_lt)
  have hj_none : M.symm j = none := by
    cases hs : M.symm j with
    | none => rfl
    | some u =>
      exfalso
      have hMu : M u = some j := pequiv_symm_eq_some_iff.mp hs
      have hu_mem : u ∈ U_m := by simp [U_m, hMu]
      apply hj_not
      refine Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, ?_⟩
      exact Option.some.inj ((hφ_spec ⟨u, hu_mem⟩).symm.trans hMu)
  exact hM i j ⟨by simp [userStrictlyPrefers, hnone], by simp [armStrictlyPrefers, hj_none]⟩

end GaleShapley

section FiniteInvariance

variable {U A : Type*} [Finite U] [Finite A]

/-- Every finite two-sided market with strict rankings admits at least one stable matching. -/
theorem nonempty_stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (stableMatchings Fu Fa).Nonempty := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ⟨userOptimalMatching Fu Fa, isStableMatching_userOptimalMatching Fu Fa⟩

/-- **Lone Wolf / Rural Hospitals theorem (users)**: the set of matched users is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (i : U) :
    (M₁ i).isSome = (M₂ i).isSome := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ((ruralHospitals_compare_userOptimal h₁).1 i).trans
    ((ruralHospitals_compare_userOptimal h₂).1 i).symm

/-- **Lone Wolf / Rural Hospitals theorem (arms)**: the set of matched arms is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem symm_isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (j : A) :
    (M₁.symm j).isSome = (M₂.symm j).isSome := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ((ruralHospitals_compare_userOptimal h₁).2.1 j).trans
    ((ruralHospitals_compare_userOptimal h₂).2.1 j).symm

end FiniteInvariance

section Benchmark

/-- On `Fin 2`, there exist strict rankings `(Fu, Fa)` whose user-optimal and arm-optimal stable
matchings are distinct (witnessing non-uniqueness of stable matchings). -/
theorem exists_fin_two_userOptimal_ne_armOptimal :
    ∃ (Fu : Fin 2 → LinearOrder (Fin 2)) (Fa : Fin 2 → LinearOrder (Fin 2)),
      userOptimalMatching Fu Fa ≠ armOptimalMatching Fu Fa ∧
        IsStableMatching Fu Fa (userOptimalMatching Fu Fa) ∧
        IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  let stdOrder : LinearOrder (Fin 2) := inferInstance
  let revOrder : LinearOrder (Fin 2) := LinearOrder.lift' (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _)
  have hrev_lt : ∀ a b : Fin 2, @LT.lt (Fin 2) revOrder.toLT a b ↔
      Equiv.swap (0 : Fin 2) 1 a < Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  have hrev_le : ∀ a b : Fin 2, @LE.le (Fin 2) revOrder.toLE a b ↔
      Equiv.swap (0 : Fin 2) 1 a ≤ Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  let Fu : Fin 2 → LinearOrder (Fin 2) := fun i ↦ if i = 0 then revOrder else stdOrder
  let Fa : Fin 2 → LinearOrder (Fin 2) := fun j ↦ if j = 0 then stdOrder else revOrder
  have hu0 : Fu 0 = revOrder := rfl
  have hu1 : Fu 1 = stdOrder := rfl
  have ha0 : Fa 0 = stdOrder := rfl
  have ha1 : Fa 1 = revOrder := rfl
  refine ⟨Fu, Fa, ?_, isStableMatching_userOptimalMatching Fu Fa,
    isStableMatching_armOptimalMatching Fu Fa⟩
  let M₁ : Fin 2 ≃. Fin 2 := (Equiv.refl (Fin 2)).toPEquiv
  let M₂ : Fin 2 ≃. Fin 2 := (Equiv.swap (0 : Fin 2) 1).toPEquiv
  have hM₁ : IsStableMatching Fu Fa M₁ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 0 (by decide)
      change @LT.lt (Fin 2) (Fu 0).toLT 0 1 at hlt
      rw [hu0, hrev_lt] at hlt
      exact absurd hlt (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 1 (by decide)
      change @LT.lt (Fin 2) (Fu 1).toLT 1 0 at hlt
      rw [hu1] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
  have hM₂ : IsStableMatching Fu Fa M₂ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · have hlt := armStrictlyPrefers_iff.mp ha 1 (by decide)
      change @LT.lt (Fin 2) (Fa 0).toLT 1 0 at hlt
      rw [ha0] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := armStrictlyPrefers_iff.mp ha 0 (by decide)
      change @LT.lt (Fin 2) (Fa 1).toLT 0 1 at hlt
      rw [ha1, hrev_lt] at hlt
      exact absurd hlt (by decide)
  intro heq
  obtain ⟨j₁, hj₁, hle₁⟩ := userOptimalMatching_optimal hM₁ (i := 0) (j := 0) (by decide)
  obtain ⟨j₂, hj₂, hle₂⟩ := armOptimalMatching_userPessimal hM₂ (i := 0) (j₀ := j₁) (heq ▸ hj₁)
  have hj₂_eq : j₂ = 1 := Option.some.inj (hj₂.symm.trans (by decide : M₂ 0 = some 1))
  subst hj₂_eq
  have h01 : @LE.le (Fin 2) (Fu 0).toLE 0 1 :=
    @le_trans _ (Fu 0).toPreorder _ _ _ hle₁ hle₂
  rw [hu0, hrev_le] at h01
  exact absurd h01 (by decide)

end Benchmark

end GameTheory
