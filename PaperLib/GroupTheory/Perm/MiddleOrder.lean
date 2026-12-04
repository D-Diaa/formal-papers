module

public import PaperLib.GroupTheory.Perm.LehmerCode
public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Inversion Codes and Left/Right Middle Orders on Permutations

This module develops the inversion code (also called the right inversion table) and the left and
right middle orders on finite symmetric groups `Equiv.Perm (Fin n)`, extending
`PaperLib.GroupTheory.Perm.LehmerCode` and `PaperLib.GroupTheory.Perm.LehmerSpectrum`:

1. **Inversion code**: for $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ and $i \in \mathrm{Fin}\,n$,
   `Equiv.Perm.invCode σ i` counts
   $|\{j \in \mathrm{Fin}\,n \mid j < i \wedge \sigma^{-1}(i) < \sigma^{-1}(j)\}|$.
   Each entry satisfies `σ.invCode i ≤ i.val`, the entries sum to the total inversion count
   `(Finset.univ.inversions σ).card`, and `Equiv.Perm.invCodeEquiv` gives the canonical bijection
   between `Equiv.Perm (Fin n)` and `{ c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val }`.
2. **Left and right middle order predicates**: `Equiv.Perm.LeftMiddleLE` compares permutations
   componentwise by their Lehmer codes (`Equiv.Perm.lehmerCode`), while
   `Equiv.Perm.RightMiddleLE` compares them componentwise by their inversion codes
   (`Equiv.Perm.invCode`). Both are decidable partial orders on `Equiv.Perm (Fin n)` with least
   element `1`, greatest element `Fin.revPerm`, and monotone inversion count.
3. **Bundled distributive lattices and cover relations**: `Equiv.Perm.LeftMiddle n` and
   `Equiv.Perm.RightMiddle n` wrap `Equiv.Perm (Fin n)` with their respective middle orders.
   Via the order isomorphisms `Equiv.Perm.LeftMiddle.lehmerCodeOrderIso` and
   `Equiv.Perm.RightMiddle.invCodeOrderIso` onto bounded coordinate boxes in `Fin n → ℕ`, both
   carriers form bounded distributive lattices whose cover relations `x ⋖ y` hold precisely when
   the corresponding code increases by `1` in a single coordinate and agrees in all others.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Equiv.Perm.invCode`, `Equiv.Perm.invCode_def`, `Equiv.Perm.invCode_le`,
  `Equiv.Perm.invCode_lt`, `Equiv.Perm.invCode_zero`, `Equiv.Perm.invCode_one`,
  `Equiv.Perm.invCode_revPerm`,
  `Equiv.Perm.sum_invCode_eq_card_inversions`, `Equiv.Perm.invCode_injective`,
  `Equiv.Perm.invCode_eq_iff`, `Equiv.Perm.invCode_eq_zero_iff`, `Equiv.Perm.invCodeEquiv`,
  `Equiv.Perm.invCodeEquiv_apply`, `Equiv.Perm.invCode_invCodeEquiv_symm`:
  inversion code API and bijection onto bounded inversion-code vectors.
- `Equiv.Perm.LeftMiddleLE`, `Equiv.Perm.RightMiddleLE`, `Equiv.Perm.leftMiddleLE_def`,
  `Equiv.Perm.rightMiddleLE_def`, `Equiv.Perm.leftMiddleLE_iff`, `Equiv.Perm.rightMiddleLE_iff`,
  `Equiv.Perm.instDecidableRelLeftMiddleLE`, `Equiv.Perm.instDecidableRelRightMiddleLE`,
  `Equiv.Perm.leftMiddleLE_refl`, `Equiv.Perm.LeftMiddleLE.trans`,
  `Equiv.Perm.LeftMiddleLE.antisymm`, `Equiv.Perm.one_leftMiddleLE`,
  `Equiv.Perm.leftMiddleLE_revPerm`, `Equiv.Perm.LeftMiddleLE.card_inversions_le`,
  `Equiv.Perm.rightMiddleLE_refl`, `Equiv.Perm.RightMiddleLE.trans`,
  `Equiv.Perm.RightMiddleLE.antisymm`, `Equiv.Perm.one_rightMiddleLE`,
  `Equiv.Perm.rightMiddleLE_revPerm`, `Equiv.Perm.RightMiddleLE.card_inversions_le`:
  predicate-level left and right middle orders on `Equiv.Perm (Fin n)`.
- `Equiv.Perm.LeftMiddle`, `Equiv.Perm.RightMiddle`, `Equiv.Perm.LeftMiddle.equiv`,
  `Equiv.Perm.RightMiddle.equiv`, `Equiv.Perm.LeftMiddle.instPartialOrder`,
  `Equiv.Perm.RightMiddle.instPartialOrder`, `Equiv.Perm.LeftMiddle.lehmerCodeOrderIso`,
  `Equiv.Perm.RightMiddle.invCodeOrderIso`, `Equiv.Perm.LeftMiddle.instDistribLattice`,
  `Equiv.Perm.RightMiddle.instDistribLattice`, `Equiv.Perm.LeftMiddle.instOrderBot`,
  `Equiv.Perm.RightMiddle.instOrderBot`, `Equiv.Perm.LeftMiddle.instOrderTop`,
  `Equiv.Perm.RightMiddle.instOrderTop`, `Equiv.Perm.LeftMiddle.covBy_iff`,
  `Equiv.Perm.RightMiddle.covBy_iff`: bundled bounded distributive lattices, order isomorphisms,
  and cover-relation characterizations.
- `Equiv.Perm.middleOrder_witness_three`: concrete positive and negative witnesses on `Fin 3`.
-/

public section

namespace Equiv.Perm

section InversionCode

variable {n : ℕ}

/-- The inversion code entry of `σ : Perm (Fin n)` at `i : Fin n`, counting
`#{j : Fin n | j < i ∧ σ⁻¹ i < σ⁻¹ j}`. -/
def invCode (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card

/-- Definitional unfolding of `Equiv.Perm.invCode`. -/
theorem invCode_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.invCode i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card := by rfl

/-- Each inversion code entry `σ.invCode i` is bounded above by `i.val`. -/
theorem invCode_le (σ : Perm (Fin n)) (i : Fin n) : σ.invCode i ≤ i.val := by
  rw [invCode_def]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j) ⊆
      Finset.univ.filter fun j : Fin n ↦ j.val < i.val := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢
    exact hj.1
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val).card = i.val := by
    let e : Fin i.val ↪ Fin n := Fin.castLEEmb i.isLt.le
    have hEq : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val) = Finset.univ.map e := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans hcard.le

/-- Strict-bound form `σ.invCode i < i.val + 1` of `Equiv.Perm.invCode_le`. -/
theorem invCode_lt (σ : Perm (Fin n)) (i : Fin n) : σ.invCode i < i.val + 1 :=
  Nat.lt_succ_of_le (σ.invCode_le i)

/-- The inversion code entry at index `0` is always zero. -/
@[simp, grind =]
theorem invCode_zero (σ : Perm (Fin n)) (h : 0 < n) : σ.invCode ⟨0, h⟩ = 0 := by
  have hle := σ.invCode_le ⟨0, h⟩
  exact Nat.eq_zero_of_le_zero hle

/-- Every inversion code entry of the identity permutation is zero. -/
@[simp, grind =]
theorem invCode_one (i : Fin n) : (1 : Perm (Fin n)).invCode i = 0 := by
  rw [invCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  exact (lt_asymm h.1 h.2).elim

private theorem lehmerCode_revPerm (i : Fin n) :
    (Fin.revPerm : Perm (Fin n)).lehmerCode i = n - 1 - i.val := by
  rw [lehmerCode_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      i < j ∧ (Fin.revPerm : Perm (Fin n)) j < (Fin.revPerm : Perm (Fin n)) i) =
      Finset.univ.filter fun j : Fin n ↦ i.val + 1 ≤ j.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.lt_def,
      Fin.val_rev]
    omega
  rw [hfilt]
  have hcard := (1 : Perm (Fin n)).card_remainingVals (show i.val + 1 ≤ n by omega)
  have hrem : (1 : Perm (Fin n)).remainingVals (i.val + 1) =
      Finset.univ.filter fun j : Fin n ↦ i.val + 1 ≤ j.val := by
    ext j
    simp only [mem_remainingVals_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [← hrem, hcard]
  omega

/-- The inversion code entry of the reversal permutation `Fin.revPerm` at `i` is `i.val`. -/
@[simp, grind =]
theorem invCode_revPerm (i : Fin n) : (Fin.revPerm : Perm (Fin n)).invCode i = i.val := by
  rw [invCode_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      j < i ∧ (Fin.revPerm : Perm (Fin n)).symm i < (Fin.revPerm : Perm (Fin n)).symm j) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.lt_def, Fin.val_rev]
    omega
  rw [hfilt]
  let e : Fin i.val ↪ Fin n := Fin.castLEEmb i.isLt.le
  have hEq : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val) = Finset.univ.map e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
      Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Summing the inversion code entries over all indices yields the total inversion count
`(Finset.univ.inversions σ).card`. -/
theorem sum_invCode_eq_card_inversions (σ : Perm (Fin n)) :
    ∑ i : Fin n, σ.invCode i = (Finset.univ.inversions σ).card := by
  have hsum : ∑ i : Fin n, σ.invCode i =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ σ.symm p.1 < σ.symm p.2).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [invCode_def, Finset.card_filter]
  rw [hsum, Finset.inversions_univ]
  refine Finset.card_bij (fun p _ ↦ (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ.symm.injective h.1) (σ.symm.injective h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ q.1, σ q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, symm_apply_apply]
    exact ⟨hq.2, hq.1⟩

private lemma eq_of_card_filter_gt_eq {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter (a < ·)).card = (S.filter (b < ·)).card) : a = b := by
  have hlt_ne : ∀ {x y : α}, y ∈ S → x < y →
      (S.filter (y < ·)).card < (S.filter (x < ·)).card := fun {x y} hy hxy ↦
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun z hz ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_trans hxy (Finset.mem_filter.mp hz).2⟩).mpr
      ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, by simp⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h.symm (hlt_ne hb hab).ne
  · rfl
  · exact absurd h (hlt_ne ha hba).ne

private lemma invCode_eq_card_gt_prefixInv (σ : Perm (Fin n)) (i : Fin n) :
    σ.invCode i = ((Finset.univ.filter fun x : Fin n ↦ σ x ≤ i).filter (σ.symm i < ·)).card := by
  rw [invCode_def, ← Finset.card_image_of_injective _ σ.symm.injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hji, hlt⟩, rfl⟩
    exact ⟨by simpa using hji.le, hlt⟩
  · rintro ⟨hle, hlt⟩
    refine ⟨σ x, ⟨?_, by simpa using hlt⟩, σ.symm_apply_apply x⟩
    have hne : σ x ≠ i := fun h ↦ by
      have : x = σ.symm i := by rw [← h, σ.symm_apply_apply]
      exact (this ▸ hlt).false
    exact lt_of_le_of_ne hle hne

/-- A permutation of `Fin n` is uniquely determined by its inversion code. -/
theorem invCode_injective : Function.Injective (invCode (n := n)) := by
  intro σ τ h
  suffices hsymm : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → σ.symm i = τ.symm i by
    have hinv : σ.symm = τ.symm := Equiv.ext fun i ↦ hsymm (n - 1 - i.val) i rfl
    exact Equiv.symm_bijective.injective hinv
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd
    have hgt : ∀ j : Fin n, i < j → σ.symm j = τ.symm j := fun j hij ↦
      ih (n - 1 - j.val) (by omega) j rfl
    have hpref : (Finset.univ.filter fun x : Fin n ↦ σ x ≤ i) =
        (Finset.univ.filter fun x : Fin n ↦ τ x ≤ i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgt_iff : ∀ ρ : Perm (Fin n), i < ρ x ↔ ∃ j : Fin n, i < j ∧ ρ.symm j = x := fun ρ ↦
        ⟨fun hlt ↦ ⟨ρ x, hlt, ρ.symm_apply_apply x⟩,
          fun ⟨j, hj, hjeq⟩ ↦ by simpa [← hjeq] using hj⟩
      have hiff : i < σ x ↔ i < τ x := by
        rw [hgt_iff σ, hgt_iff τ]
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hgt j hj]
      exact ⟨fun hle ↦ not_lt.mp (fun hlt ↦ (not_lt.mpr hle) (hiff.mpr hlt)),
        fun hle ↦ not_lt.mp (fun hlt ↦ (not_lt.mpr hle) (hiff.mp hlt))⟩
    have hcard : ((Finset.univ.filter fun x : Fin n ↦ σ x ≤ i).filter (σ.symm i < ·)).card =
        ((Finset.univ.filter fun x : Fin n ↦ σ x ≤ i).filter (τ.symm i < ·)).card := by
      rw [← invCode_eq_card_gt_prefixInv σ i, hpref, ← invCode_eq_card_gt_prefixInv τ i]
      exact congrFun h i
    have hσmem : σ.symm i ∈ Finset.univ.filter fun x : Fin n ↦ σ x ≤ i := by
      simp
    have hτmem : τ.symm i ∈ Finset.univ.filter fun x : Fin n ↦ σ x ≤ i := by
      rw [hpref]; simp
    exact eq_of_card_filter_gt_eq hσmem hτmem hcard

/-- Two permutations are equal if and only if they have the same inversion code. -/
theorem invCode_eq_iff {σ τ : Perm (Fin n)} : σ.invCode = τ.invCode ↔ σ = τ :=
  invCode_injective.eq_iff

/-- A permutation has identically zero inversion code if and only if it is the identity. -/
theorem invCode_eq_zero_iff {σ : Perm (Fin n)} : (∀ i : Fin n, σ.invCode i = 0) ↔ σ = 1 := by
  rw [← invCode_eq_iff]
  exact ⟨fun h ↦ funext fun i ↦ by rw [h i, invCode_one], fun h i ↦ by rw [h, invCode_one]⟩

private lemma prod_succ_fin (n : ℕ) : (∏ i : Fin n, (i.val + 1)) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

/-- Canonical bijection between `Equiv.Perm (Fin n)` and bounded inversion-code vectors
`{ c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val }`. -/
noncomputable def invCodeEquiv (n : ℕ) :
    Perm (Fin n) ≃ { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } :=
  Equiv.ofBijective (fun σ ↦ ⟨σ.invCode, σ.invCode_le⟩) <| by
    let e : { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } ≃ ∀ i : Fin n, Fin (i.val + 1) :=
      { toFun := fun c i ↦ ⟨c.1 i, Nat.lt_succ_of_le (c.2 i)⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ Nat.lt_succ_iff.mp (f i).isLt⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ Fin.ext rfl }
    have : Finite { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } := Finite.of_equiv _ e.symm
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h ↦ invCode_injective (congrArg Subtype.val h), ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, prod_succ_fin]

/-- Evaluation of `Equiv.Perm.invCodeEquiv` returns the inversion code `σ.invCode`. -/
@[simp, grind =]
theorem invCodeEquiv_apply (n : ℕ) (σ : Perm (Fin n)) :
    (invCodeEquiv n σ).1 = σ.invCode := by rfl

/-- Evaluating `invCode` on `(invCodeEquiv n).symm c` recovers the underlying code vector `c.1`. -/
@[simp, grind =]
theorem invCode_invCodeEquiv_symm (n : ℕ)
    (c : { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val }) :
    ((invCodeEquiv n).symm c).invCode = c.1 :=
  congrArg Subtype.val ((invCodeEquiv n).apply_symm_apply c)

end InversionCode

section MiddleOrderPredicates

variable {n : ℕ}

/-- The left middle order on `Equiv.Perm (Fin n)`: componentwise comparison of Lehmer codes. -/
def LeftMiddleLE (σ τ : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ.lehmerCode i ≤ τ.lehmerCode i

/-- The right middle order on `Equiv.Perm (Fin n)`: componentwise comparison of inversion codes. -/
def RightMiddleLE (σ τ : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ.invCode i ≤ τ.invCode i

/-- Definitional unfolding of `Equiv.Perm.LeftMiddleLE`. -/
theorem leftMiddleLE_def (σ τ : Perm (Fin n)) :
    LeftMiddleLE σ τ = (∀ i : Fin n, σ.lehmerCode i ≤ τ.lehmerCode i) := by rfl

/-- Definitional unfolding of `Equiv.Perm.RightMiddleLE`. -/
theorem rightMiddleLE_def (σ τ : Perm (Fin n)) :
    RightMiddleLE σ τ = (∀ i : Fin n, σ.invCode i ≤ τ.invCode i) := by rfl

/-- Characterization of `Equiv.Perm.LeftMiddleLE` via componentwise Lehmer code inequalities. -/
@[simp, grind =]
theorem leftMiddleLE_iff {σ τ : Perm (Fin n)} :
    LeftMiddleLE σ τ ↔ ∀ i : Fin n, σ.lehmerCode i ≤ τ.lehmerCode i := Iff.rfl

/-- Characterization of `Equiv.Perm.RightMiddleLE` via componentwise inversion code inequalities. -/
@[simp, grind =]
theorem rightMiddleLE_iff {σ τ : Perm (Fin n)} :
    RightMiddleLE σ τ ↔ ∀ i : Fin n, σ.invCode i ≤ τ.invCode i := Iff.rfl

/-- Decidability of `Equiv.Perm.LeftMiddleLE`. -/
instance instDecidableRelLeftMiddleLE (n : ℕ) : DecidableRel (LeftMiddleLE (n := n)) :=
  fun σ τ ↦ decidable_of_iff (∀ i : Fin n, σ.lehmerCode i ≤ τ.lehmerCode i) leftMiddleLE_iff.symm

/-- Decidability of `Equiv.Perm.RightMiddleLE`. -/
instance instDecidableRelRightMiddleLE (n : ℕ) : DecidableRel (RightMiddleLE (n := n)) :=
  fun σ τ ↦ decidable_of_iff (∀ i : Fin n, σ.invCode i ≤ τ.invCode i) rightMiddleLE_iff.symm

/-- Reflexivity of `Equiv.Perm.LeftMiddleLE`. -/
@[refl]
theorem leftMiddleLE_refl (σ : Perm (Fin n)) : LeftMiddleLE σ σ :=
  fun _ ↦ le_rfl

/-- Reflexivity of `Equiv.Perm.RightMiddleLE`. -/
@[refl]
theorem rightMiddleLE_refl (σ : Perm (Fin n)) : RightMiddleLE σ σ :=
  fun _ ↦ le_rfl

/-- Transitivity of `Equiv.Perm.LeftMiddleLE`. -/
theorem LeftMiddleLE.trans {σ τ ρ : Perm (Fin n)}
    (h₁ : LeftMiddleLE σ τ) (h₂ : LeftMiddleLE τ ρ) : LeftMiddleLE σ ρ :=
  fun i ↦ (h₁ i).trans (h₂ i)

/-- Transitivity of `Equiv.Perm.RightMiddleLE`. -/
theorem RightMiddleLE.trans {σ τ ρ : Perm (Fin n)}
    (h₁ : RightMiddleLE σ τ) (h₂ : RightMiddleLE τ ρ) : RightMiddleLE σ ρ :=
  fun i ↦ (h₁ i).trans (h₂ i)

/-- Antisymmetry of `Equiv.Perm.LeftMiddleLE`. -/
theorem LeftMiddleLE.antisymm {σ τ : Perm (Fin n)}
    (h₁ : LeftMiddleLE σ τ) (h₂ : LeftMiddleLE τ σ) : σ = τ :=
  lehmerCode_injective <| funext fun i ↦ le_antisymm (h₁ i) (h₂ i)

/-- Antisymmetry of `Equiv.Perm.RightMiddleLE`. -/
theorem RightMiddleLE.antisymm {σ τ : Perm (Fin n)}
    (h₁ : RightMiddleLE σ τ) (h₂ : RightMiddleLE τ σ) : σ = τ :=
  invCode_injective <| funext fun i ↦ le_antisymm (h₁ i) (h₂ i)

/-- The identity permutation `1` is least in `Equiv.Perm.LeftMiddleLE`. -/
theorem one_leftMiddleLE (σ : Perm (Fin n)) : LeftMiddleLE 1 σ :=
  fun i ↦ by rw [lehmerCode_one]; exact Nat.zero_le _

/-- The identity permutation `1` is least in `Equiv.Perm.RightMiddleLE`. -/
theorem one_rightMiddleLE (σ : Perm (Fin n)) : RightMiddleLE 1 σ :=
  fun i ↦ by rw [invCode_one]; exact Nat.zero_le _

/-- Only the identity permutation lies below `1` in `Equiv.Perm.LeftMiddleLE`. -/
theorem leftMiddleLE_one_iff {σ : Perm (Fin n)} : LeftMiddleLE σ 1 ↔ σ = 1 :=
  ⟨fun h ↦ h.antisymm (one_leftMiddleLE σ), fun h ↦ h ▸ leftMiddleLE_refl 1⟩

/-- Only the identity permutation lies below `1` in `Equiv.Perm.RightMiddleLE`. -/
theorem rightMiddleLE_one_iff {σ : Perm (Fin n)} : RightMiddleLE σ 1 ↔ σ = 1 :=
  ⟨fun h ↦ h.antisymm (one_rightMiddleLE σ), fun h ↦ h ▸ rightMiddleLE_refl 1⟩

/-- The reversal permutation `Fin.revPerm` is greatest in `Equiv.Perm.LeftMiddleLE`. -/
theorem leftMiddleLE_revPerm (σ : Perm (Fin n)) : LeftMiddleLE σ Fin.revPerm := fun i ↦ by
  rw [lehmerCode_revPerm]
  have hlt := σ.lehmerCode_lt i
  omega

/-- The reversal permutation `Fin.revPerm` is greatest in `Equiv.Perm.RightMiddleLE`. -/
theorem rightMiddleLE_revPerm (σ : Perm (Fin n)) : RightMiddleLE σ Fin.revPerm := fun i ↦ by
  rw [invCode_revPerm]
  exact σ.invCode_le i

/-- Inversion count is monotone along `Equiv.Perm.LeftMiddleLE`. -/
theorem LeftMiddleLE.card_inversions_le {σ τ : Perm (Fin n)} (h : LeftMiddleLE σ τ) :
    (Finset.univ.inversions σ).card ≤ (Finset.univ.inversions τ).card := by
  rw [← sum_lehmerCode_eq_card_inversions σ, ← sum_lehmerCode_eq_card_inversions τ]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- Inversion count is monotone along `Equiv.Perm.RightMiddleLE`. -/
theorem RightMiddleLE.card_inversions_le {σ τ : Perm (Fin n)} (h : RightMiddleLE σ τ) :
    (Finset.univ.inversions σ).card ≤ (Finset.univ.inversions τ).card := by
  rw [← sum_invCode_eq_card_inversions σ, ← sum_invCode_eq_card_inversions τ]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- Inversion count strictly increases along strict `Equiv.Perm.LeftMiddleLE` comparisons. -/
theorem LeftMiddleLE.card_inversions_lt_of_ne {σ τ : Perm (Fin n)}
    (h : LeftMiddleLE σ τ) (hne : σ ≠ τ) :
    (Finset.univ.inversions σ).card < (Finset.univ.inversions τ).card := by
  rw [← sum_lehmerCode_eq_card_inversions σ, ← sum_lehmerCode_eq_card_inversions τ]
  have hex : ∃ i : Fin n, σ.lehmerCode i < τ.lehmerCode i := by
    by_contra hall
    push Not at hall
    exact hne (h.antisymm hall)
  rcases hex with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ ↦ h j) ⟨i, Finset.mem_univ i, hi⟩

/-- Inversion count strictly increases along strict `Equiv.Perm.RightMiddleLE` comparisons. -/
theorem RightMiddleLE.card_inversions_lt_of_ne {σ τ : Perm (Fin n)}
    (h : RightMiddleLE σ τ) (hne : σ ≠ τ) :
    (Finset.univ.inversions σ).card < (Finset.univ.inversions τ).card := by
  rw [← sum_invCode_eq_card_inversions σ, ← sum_invCode_eq_card_inversions τ]
  have hex : ∃ i : Fin n, σ.invCode i < τ.invCode i := by
    by_contra hall
    push Not at hall
    exact hne (h.antisymm hall)
  rcases hex with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ ↦ h j) ⟨i, Finset.mem_univ i, hi⟩

end MiddleOrderPredicates

section BundledMiddleOrders

/-- Bundled type wrapper equipping `Equiv.Perm (Fin n)` with the left middle order. -/
@[ext]
structure LeftMiddle (n : ℕ) where
  /-- The underlying permutation in `Equiv.Perm (Fin n)`. -/
  elem : Perm (Fin n)

/-- Bundled type wrapper equipping `Equiv.Perm (Fin n)` with the right middle order. -/
@[ext]
structure RightMiddle (n : ℕ) where
  /-- The underlying permutation in `Equiv.Perm (Fin n)`. -/
  elem : Perm (Fin n)

private lemma subtype_covBy_iff_of_convex {n : ℕ} {P : (Fin n → ℕ) → Prop}
    (hconv : ∀ ⦃a b c : Fin n → ℕ⦄, P a → P c → a ≤ b → b ≤ c → P b)
    {a b : Subtype P} :
    a ⋖ b ↔ ∃ k : Fin n, b.1 k = a.1 k + 1 ∧ ∀ i : Fin n, i ≠ k → b.1 i = a.1 i := by
  classical
  constructor
  · intro hab
    have hle : a.1 ≤ b.1 := hab.le
    have hne : a.1 ≠ b.1 := fun h ↦ hab.ne (Subtype.ext h)
    have hex : ∃ k : Fin n, a.1 k < b.1 k := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
    rcases hex with ⟨k, hk⟩
    let c : Fin n → ℕ := Function.update a.1 k (a.1 k + 1)
    have hac : a.1 ≤ c := fun i ↦ by
      by_cases hi : i = k
      · subst hi; simp [c]
      · simp [c, hi]
    have hcb : c ≤ b.1 := fun i ↦ by
      by_cases hi : i = k
      · subst hi; simpa [c] using Nat.succ_le_of_lt hk
      · simpa [c, hi] using hle i
    let z : Subtype P := ⟨c, hconv a.2 b.2 hac hcb⟩
    have haz : a < z := lt_of_le_of_ne hac fun h ↦ by
      have hk' : a.1 k = c k := congrFun (congrArg Subtype.val h) k
      simp [c] at hk'
    have hzb : z = b := by
      by_contra hne
      exact hab.2 haz (lt_of_le_of_ne hcb hne)
    refine ⟨k, ?_, ?_⟩
    · have : z.1 k = b.1 k := congrFun (congrArg Subtype.val hzb) k
      simpa [z, c] using this.symm
    · intro i hi
      have : z.1 i = b.1 i := congrFun (congrArg Subtype.val hzb) i
      simpa [z, c, hi] using this.symm
  · rintro ⟨k, hk, hne⟩
    have hle : a ≤ b := fun i ↦ by
      by_cases hi : i = k
      · subst hi; rw [hk]; exact Nat.le_succ _
      · exact (hne i hi).ge
    have hlt : a < b := lt_of_le_of_ne hle fun h ↦ by
      have := congrFun (congrArg Subtype.val h) k
      omega
    refine ⟨hlt, fun z haz hzb ↦ ?_⟩
    have hz_eq : ∀ i : Fin n, i ≠ k → z.1 i = a.1 i := fun i hi ↦
      le_antisymm ((hzb.le i).trans (hne i hi).le) (haz.le i)
    have hzk : a.1 k ≤ z.1 k ∧ z.1 k ≤ a.1 k + 1 := ⟨haz.le k, hk ▸ hzb.le k⟩
    have hzk_cases : z.1 k = a.1 k ∨ z.1 k = a.1 k + 1 := by omega
    rcases hzk_cases with h | h
    · exact haz.ne (Subtype.ext <| funext fun i ↦ by
        by_cases hi : i = k
        · subst hi; omega
        · exact (hz_eq i hi).symm)
    · exact hzb.ne (Subtype.ext <| funext fun i ↦ by
        by_cases hi : i = k
        · subst hi; omega
        · rw [hz_eq i hi, hne i hi])

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {x y : α} :
    e x ⋖ e y ↔ x ⋖ y :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun z hxz hzy ↦
      h.2 (e.lt_iff_lt.mpr hxz) (e.lt_iff_lt.mpr hzy)⟩,
    fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun z hxz hzy ↦
      h.2 (e.lt_iff_lt.mp (show e x < e (e.symm z) by simpa using hxz))
        (e.lt_iff_lt.mp (show e (e.symm z) < e y by simpa using hzy))⟩⟩

namespace LeftMiddle

variable {n : ℕ}

/-- Canonical equivalence between `LeftMiddle n` and `Equiv.Perm (Fin n)`. -/
def equiv (n : ℕ) : LeftMiddle n ≃ Perm (Fin n) where
  toFun := elem
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `LeftMiddle.equiv` returns the underlying permutation. -/
@[simp, grind =]
theorem equiv_apply (x : LeftMiddle n) : equiv n x = x.elem := by rfl

/-- Evaluation of `(LeftMiddle.equiv n).symm` wraps a permutation in `LeftMiddle n`. -/
@[simp, grind =]
theorem equiv_symm_apply (σ : Perm (Fin n)) : (equiv n).symm σ = ⟨σ⟩ := by rfl

/-- Decidable equality on `LeftMiddle n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (LeftMiddle n) :=
  fun x y ↦ decidable_of_iff (x.elem = y.elem) LeftMiddle.ext_iff.symm

/-- Finiteness instance on `LeftMiddle n`. -/
instance instFintype (n : ℕ) : Fintype (LeftMiddle n) :=
  Fintype.ofEquiv (Perm (Fin n)) (equiv n).symm

/-- Partial order instance on `LeftMiddle n` induced by `Equiv.Perm.LeftMiddleLE`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (LeftMiddle n) where
  le x y := LeftMiddleLE x.elem y.elem
  le_refl x := leftMiddleLE_refl x.elem
  le_trans _ _ _ := LeftMiddleLE.trans
  le_antisymm _ _ h₁ h₂ := LeftMiddle.ext (h₁.antisymm h₂)

/-- Decidability of `≤` on `LeftMiddle n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (LeftMiddle n) :=
  fun x y ↦ instDecidableRelLeftMiddleLE n x.elem y.elem

/-- Comparison `x ≤ y` in `LeftMiddle n` is equivalent to `LeftMiddleLE x.elem y.elem`. -/
@[simp, grind =]
theorem le_iff {x y : LeftMiddle n} : x ≤ y ↔ LeftMiddleLE x.elem y.elem := Iff.rfl

/-- Strict comparison `x < y` in `LeftMiddle n`. -/
@[simp]
theorem lt_iff {x y : LeftMiddle n} :
    x < y ↔ LeftMiddleLE x.elem y.elem ∧ x.elem ≠ y.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, LeftMiddle.ext_iff]

/-- Order isomorphism from `LeftMiddle n` to the bounded Lehmer-code box
`{ c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val }`. -/
noncomputable def lehmerCodeOrderIso (n : ℕ) :
    LeftMiddle n ≃o { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } where
  toEquiv := (equiv n).trans (lehmerCodeEquiv n)
  map_rel_iff' := Iff.rfl

/-- Evaluation of `LeftMiddle.lehmerCodeOrderIso` returns the Lehmer code of `x.elem`. -/
@[simp, grind =]
theorem lehmerCodeOrderIso_apply (x : LeftMiddle n) :
    (lehmerCodeOrderIso n x).1 = x.elem.lehmerCode := by rfl

/-- Evaluating the Lehmer code of `(lehmerCodeOrderIso n).symm c` recovers `c.1`. -/
@[simp, grind =]
theorem lehmerCode_lehmerCodeOrderIso_symm
    (c : { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val }) :
    ((lehmerCodeOrderIso n).symm c).elem.lehmerCode = c.1 :=
  lehmerCode_lehmerCodeEquiv_symm c

/-- Distributive lattice structure on `LeftMiddle n`, pulled back along
`LeftMiddle.lehmerCodeOrderIso` from the bounded box sublattice of `Fin n → ℕ`. -/
noncomputable instance instDistribLattice (n : ℕ) : DistribLattice (LeftMiddle n) := by
  let _ : DistribLattice { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } :=
    Subtype.distribLattice
      (fun _ _ hs ht i ↦ max_lt (hs i) (ht i))
      (fun _ _ hs _ i ↦ lt_of_le_of_lt (min_le_left _ _) (hs i))
  let supFn : LeftMiddle n → LeftMiddle n → LeftMiddle n := fun x y ↦
    (lehmerCodeOrderIso n).symm (lehmerCodeOrderIso n x ⊔ lehmerCodeOrderIso n y)
  let infFn : LeftMiddle n → LeftMiddle n → LeftMiddle n := fun x y ↦
    (lehmerCodeOrderIso n).symm (lehmerCodeOrderIso n x ⊓ lehmerCodeOrderIso n y)
  exact
    { toPartialOrder := instPartialOrder n
      sup := supFn
      inf := infFn
      le_sup_left := fun x y ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le]
        simp only [supFn, OrderIso.apply_symm_apply]
        exact le_sup_left
      le_sup_right := fun x y ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le]
        simp only [supFn, OrderIso.apply_symm_apply]
        exact le_sup_right
      sup_le := fun x y z hxz hyz ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le] at hxz hyz ⊢
        simp only [supFn, OrderIso.apply_symm_apply]
        exact sup_le hxz hyz
      inf_le_left := fun x y ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le]
        simp only [infFn, OrderIso.apply_symm_apply]
        exact inf_le_left
      inf_le_right := fun x y ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le]
        simp only [infFn, OrderIso.apply_symm_apply]
        exact inf_le_right
      le_inf := fun x y z hxy hxz ↦ by
        rw [← (lehmerCodeOrderIso n).le_iff_le] at hxy hxz ⊢
        simp only [infFn, OrderIso.apply_symm_apply]
        exact le_inf hxy hxz
      le_sup_inf := fun x y z ↦ by
        change infFn (supFn x y) (supFn x z) ≤ supFn x (infFn y z)
        rw [← (lehmerCodeOrderIso n).le_iff_le]
        simp only [supFn, infFn, OrderIso.apply_symm_apply]
        exact le_sup_inf }

/-- Join in `LeftMiddle n` takes the coordinatewise maximum of Lehmer codes. -/
@[simp, grind =]
theorem lehmerCode_sup (x y : LeftMiddle n) (i : Fin n) :
    (x ⊔ y).elem.lehmerCode i = max (x.elem.lehmerCode i) (y.elem.lehmerCode i) := by
  let _ : Lattice { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } :=
    Subtype.lattice
      (fun _ _ hs ht i ↦ max_lt (hs i) (ht i))
      (fun _ _ hs _ i ↦ lt_of_le_of_lt (min_le_left _ _) (hs i))
  have h := congrFun (congrArg Subtype.val ((lehmerCodeOrderIso n).map_sup x y)) i
  rw [lehmerCodeOrderIso_apply] at h
  exact h

/-- Meet in `LeftMiddle n` takes the coordinatewise minimum of Lehmer codes. -/
@[simp, grind =]
theorem lehmerCode_inf (x y : LeftMiddle n) (i : Fin n) :
    (x ⊓ y).elem.lehmerCode i = min (x.elem.lehmerCode i) (y.elem.lehmerCode i) := by
  let _ : Lattice { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } :=
    Subtype.lattice
      (fun _ _ hs ht i ↦ max_lt (hs i) (ht i))
      (fun _ _ hs _ i ↦ lt_of_le_of_lt (min_le_left _ _) (hs i))
  have h := congrFun (congrArg Subtype.val ((lehmerCodeOrderIso n).map_inf x y)) i
  rw [lehmerCodeOrderIso_apply] at h
  exact h

/-- Least element instance on `LeftMiddle n`, given by the identity permutation `1`. -/
instance instOrderBot (n : ℕ) : OrderBot (LeftMiddle n) where
  bot := ⟨1⟩
  bot_le x := one_leftMiddleLE x.elem

/-- The underlying permutation of `⊥ : LeftMiddle n` is `1`. -/
@[simp, grind =]
theorem bot_elem : (⊥ : LeftMiddle n).elem = 1 := rfl

/-- Greatest element instance on `LeftMiddle n`, given by `Fin.revPerm`. -/
instance instOrderTop (n : ℕ) : OrderTop (LeftMiddle n) where
  top := ⟨Fin.revPerm⟩
  le_top x := leftMiddleLE_revPerm x.elem

/-- The underlying permutation of `⊤ : LeftMiddle n` is `Fin.revPerm`. -/
@[simp, grind =]
theorem top_elem : (⊤ : LeftMiddle n).elem = Fin.revPerm := rfl

/-- Cover relation characterization in `LeftMiddle n`: `x ⋖ y` holds if and only if the Lehmer
code of `y.elem` exceeds that of `x.elem` by `1` in a single coordinate and agrees everywhere
else. -/
theorem covBy_iff {x y : LeftMiddle n} :
    x ⋖ y ↔ ∃ k : Fin n, y.elem.lehmerCode k = x.elem.lehmerCode k + 1 ∧
      ∀ i : Fin n, i ≠ k → y.elem.lehmerCode i = x.elem.lehmerCode i := by
  rw [← orderIso_covBy_iff (lehmerCodeOrderIso n)]
  simpa [lehmerCodeOrderIso_apply] using
    subtype_covBy_iff_of_convex (P := fun c : Fin n → ℕ ↦ ∀ i : Fin n, c i < n - i.val)
      (fun _ _ _ _ hc _ hbc i ↦ lt_of_le_of_lt (hbc i) (hc i))
      (a := lehmerCodeOrderIso n x) (b := lehmerCodeOrderIso n y)

end LeftMiddle

namespace RightMiddle

variable {n : ℕ}

/-- Canonical equivalence between `RightMiddle n` and `Equiv.Perm (Fin n)`. -/
def equiv (n : ℕ) : RightMiddle n ≃ Perm (Fin n) where
  toFun := elem
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `RightMiddle.equiv` returns the underlying permutation. -/
@[simp, grind =]
theorem equiv_apply (x : RightMiddle n) : equiv n x = x.elem := by rfl

/-- Evaluation of `(RightMiddle.equiv n).symm` wraps a permutation in `RightMiddle n`. -/
@[simp, grind =]
theorem equiv_symm_apply (σ : Perm (Fin n)) : (equiv n).symm σ = ⟨σ⟩ := by rfl

/-- Decidable equality on `RightMiddle n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (RightMiddle n) :=
  fun x y ↦ decidable_of_iff (x.elem = y.elem) RightMiddle.ext_iff.symm

/-- Finiteness instance on `RightMiddle n`. -/
instance instFintype (n : ℕ) : Fintype (RightMiddle n) :=
  Fintype.ofEquiv (Perm (Fin n)) (equiv n).symm

/-- Partial order instance on `RightMiddle n` induced by `Equiv.Perm.RightMiddleLE`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (RightMiddle n) where
  le x y := RightMiddleLE x.elem y.elem
  le_refl x := rightMiddleLE_refl x.elem
  le_trans _ _ _ := RightMiddleLE.trans
  le_antisymm _ _ h₁ h₂ := RightMiddle.ext (h₁.antisymm h₂)

/-- Decidability of `≤` on `RightMiddle n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (RightMiddle n) :=
  fun x y ↦ instDecidableRelRightMiddleLE n x.elem y.elem

/-- Comparison `x ≤ y` in `RightMiddle n` is equivalent to `RightMiddleLE x.elem y.elem`. -/
@[simp, grind =]
theorem le_iff {x y : RightMiddle n} : x ≤ y ↔ RightMiddleLE x.elem y.elem := Iff.rfl

/-- Strict comparison `x < y` in `RightMiddle n`. -/
@[simp]
theorem lt_iff {x y : RightMiddle n} :
    x < y ↔ RightMiddleLE x.elem y.elem ∧ x.elem ≠ y.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, RightMiddle.ext_iff]

/-- Order isomorphism from `RightMiddle n` to the bounded inversion-code box
`{ c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val }`. -/
noncomputable def invCodeOrderIso (n : ℕ) :
    RightMiddle n ≃o { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } where
  toEquiv := (equiv n).trans (invCodeEquiv n)
  map_rel_iff' := Iff.rfl

/-- Evaluation of `RightMiddle.invCodeOrderIso` returns the inversion code of `x.elem`. -/
@[simp, grind =]
theorem invCodeOrderIso_apply (x : RightMiddle n) :
    (invCodeOrderIso n x).1 = x.elem.invCode := by rfl

/-- Evaluating the inversion code of `(invCodeOrderIso n).symm c` recovers `c.1`. -/
@[simp, grind =]
theorem invCode_invCodeOrderIso_symm
    (c : { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val }) :
    ((invCodeOrderIso n).symm c).elem.invCode = c.1 :=
  invCode_invCodeEquiv_symm n c

/-- Distributive lattice structure on `RightMiddle n`, pulled back along
`RightMiddle.invCodeOrderIso` from the bounded box sublattice of `Fin n → ℕ`. -/
noncomputable instance instDistribLattice (n : ℕ) : DistribLattice (RightMiddle n) := by
  let _ : DistribLattice { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } :=
    Subtype.distribLattice
      (fun _ _ hs ht i ↦ max_le (hs i) (ht i))
      (fun _ _ hs _ i ↦ (min_le_left _ _).trans (hs i))
  let supFn : RightMiddle n → RightMiddle n → RightMiddle n := fun x y ↦
    (invCodeOrderIso n).symm (invCodeOrderIso n x ⊔ invCodeOrderIso n y)
  let infFn : RightMiddle n → RightMiddle n → RightMiddle n := fun x y ↦
    (invCodeOrderIso n).symm (invCodeOrderIso n x ⊓ invCodeOrderIso n y)
  exact
    { toPartialOrder := instPartialOrder n
      sup := supFn
      inf := infFn
      le_sup_left := fun x y ↦ by
        rw [← (invCodeOrderIso n).le_iff_le]
        simp only [supFn, OrderIso.apply_symm_apply]
        exact le_sup_left
      le_sup_right := fun x y ↦ by
        rw [← (invCodeOrderIso n).le_iff_le]
        simp only [supFn, OrderIso.apply_symm_apply]
        exact le_sup_right
      sup_le := fun x y z hxz hyz ↦ by
        rw [← (invCodeOrderIso n).le_iff_le] at hxz hyz ⊢
        simp only [supFn, OrderIso.apply_symm_apply]
        exact sup_le hxz hyz
      inf_le_left := fun x y ↦ by
        rw [← (invCodeOrderIso n).le_iff_le]
        simp only [infFn, OrderIso.apply_symm_apply]
        exact inf_le_left
      inf_le_right := fun x y ↦ by
        rw [← (invCodeOrderIso n).le_iff_le]
        simp only [infFn, OrderIso.apply_symm_apply]
        exact inf_le_right
      le_inf := fun x y z hxy hxz ↦ by
        rw [← (invCodeOrderIso n).le_iff_le] at hxy hxz ⊢
        simp only [infFn, OrderIso.apply_symm_apply]
        exact le_inf hxy hxz
      le_sup_inf := fun x y z ↦ by
        change infFn (supFn x y) (supFn x z) ≤ supFn x (infFn y z)
        rw [← (invCodeOrderIso n).le_iff_le]
        simp only [supFn, infFn, OrderIso.apply_symm_apply]
        exact le_sup_inf }

/-- Join in `RightMiddle n` takes the coordinatewise maximum of inversion codes. -/
@[simp, grind =]
theorem invCode_sup (x y : RightMiddle n) (i : Fin n) :
    (x ⊔ y).elem.invCode i = max (x.elem.invCode i) (y.elem.invCode i) := by
  let _ : Lattice { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } :=
    Subtype.lattice
      (fun _ _ hs ht i ↦ max_le (hs i) (ht i))
      (fun _ _ hs _ i ↦ (min_le_left _ _).trans (hs i))
  have h := congrFun (congrArg Subtype.val ((invCodeOrderIso n).map_sup x y)) i
  rw [invCodeOrderIso_apply] at h
  exact h

/-- Meet in `RightMiddle n` takes the coordinatewise minimum of inversion codes. -/
@[simp, grind =]
theorem invCode_inf (x y : RightMiddle n) (i : Fin n) :
    (x ⊓ y).elem.invCode i = min (x.elem.invCode i) (y.elem.invCode i) := by
  let _ : Lattice { c : Fin n → ℕ // ∀ i : Fin n, c i ≤ i.val } :=
    Subtype.lattice
      (fun _ _ hs ht i ↦ max_le (hs i) (ht i))
      (fun _ _ hs _ i ↦ (min_le_left _ _).trans (hs i))
  have h := congrFun (congrArg Subtype.val ((invCodeOrderIso n).map_inf x y)) i
  rw [invCodeOrderIso_apply] at h
  exact h

/-- Least element instance on `RightMiddle n`, given by the identity permutation `1`. -/
instance instOrderBot (n : ℕ) : OrderBot (RightMiddle n) where
  bot := ⟨1⟩
  bot_le x := one_rightMiddleLE x.elem

/-- The underlying permutation of `⊥ : RightMiddle n` is `1`. -/
@[simp, grind =]
theorem bot_elem : (⊥ : RightMiddle n).elem = 1 := rfl

/-- Greatest element instance on `RightMiddle n`, given by `Fin.revPerm`. -/
instance instOrderTop (n : ℕ) : OrderTop (RightMiddle n) where
  top := ⟨Fin.revPerm⟩
  le_top x := rightMiddleLE_revPerm x.elem

/-- The underlying permutation of `⊤ : RightMiddle n` is `Fin.revPerm`. -/
@[simp, grind =]
theorem top_elem : (⊤ : RightMiddle n).elem = Fin.revPerm := rfl

/-- Cover relation characterization in `RightMiddle n`: `x ⋖ y` holds if and only if the
inversion code of `y.elem` exceeds that of `x.elem` by `1` in a single coordinate and agrees
everywhere else. -/
theorem covBy_iff {x y : RightMiddle n} :
    x ⋖ y ↔ ∃ k : Fin n, y.elem.invCode k = x.elem.invCode k + 1 ∧
      ∀ i : Fin n, i ≠ k → y.elem.invCode i = x.elem.invCode i := by
  rw [← orderIso_covBy_iff (invCodeOrderIso n)]
  simpa [invCodeOrderIso_apply] using
    subtype_covBy_iff_of_convex (P := fun c : Fin n → ℕ ↦ ∀ i : Fin n, c i ≤ i.val)
      (fun _ _ _ _ hc _ hbc i ↦ (hbc i).trans (hc i))
      (a := invCodeOrderIso n x) (b := invCodeOrderIso n y)

end RightMiddle

end BundledMiddleOrders

section Witnesses

/-- Concrete positive and negative witnesses for `LeftMiddleLE`, `RightMiddleLE`, and their cover
relations on `Equiv.Perm (Fin 3)`. -/
theorem middleOrder_witness_three :
    let s₀ : Perm (Fin 3) := Equiv.swap 0 1
    let s₁ : Perm (Fin 3) := Equiv.swap 1 2
    let c : Perm (Fin 3) := s₀ * s₁
    let c' : Perm (Fin 3) := s₁ * s₀
    LeftMiddleLE s₀ c ∧ ¬ LeftMiddleLE s₁ c' ∧
    RightMiddleLE s₀ c ∧ ¬ RightMiddleLE s₀ c' ∧
    (⟨s₀⟩ : LeftMiddle 3) ⋖ ⟨c⟩ ∧ ¬ ((⟨1⟩ : LeftMiddle 3) ⋖ ⟨c⟩) ∧
    (⟨s₀⟩ : RightMiddle 3) ⋖ ⟨c⟩ ∧ ¬ ((⟨1⟩ : RightMiddle 3) ⋖ ⟨c'⟩) := by
  intro s₀ s₁ c c'
  have h1 : LeftMiddleLE s₀ c := by decide
  have h2 : ¬ LeftMiddleLE s₁ c' := by decide
  have h3 : RightMiddleLE s₀ c := by decide
  have h4 : ¬ RightMiddleLE s₀ c' := by decide
  have h5 : (⟨s₀⟩ : LeftMiddle 3) ⋖ ⟨c⟩ := by
    rw [LeftMiddle.covBy_iff]
    exact ⟨1, by decide, by decide⟩
  have h6 : ¬ ((⟨1⟩ : LeftMiddle 3) ⋖ ⟨c⟩) := by
    rw [LeftMiddle.covBy_iff]
    rintro ⟨k, hk, hall⟩
    fin_cases k
    · exact absurd (hall 1 (by decide)) (by decide)
    · exact absurd (hall 0 (by decide)) (by decide)
    · exact absurd hk (by decide)
  have h7 : (⟨s₀⟩ : RightMiddle 3) ⋖ ⟨c⟩ := by
    rw [RightMiddle.covBy_iff]
    exact ⟨2, by decide, by decide⟩
  have h8 : ¬ ((⟨1⟩ : RightMiddle 3) ⋖ ⟨c'⟩) := by
    rw [RightMiddle.covBy_iff]
    rintro ⟨k, hk, _⟩
    fin_cases k <;> exact absurd hk (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Witnesses

end Equiv.Perm
