module

public import PaperLib.Combinatorics.PermutationPattern.LevenshteinCode
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import PaperLib.Combinatorics.SetFamily.KleitmanSpencer
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.PiLex

/-!
# Scrambling Permutation Families, First-Element Covering, and Spencer's Bounds

This module develops the extremal theory of value-scrambling and first-element covering
permutation families under standard Lean axioms, combining Levenshtein's exact construction at
`n = k + 1` with Spencer's (1971) probabilistic and explicit binary-lexicographic bounds.

## Main declarations

- `Equiv.Perm.IsScramblingFamily`, `Equiv.Perm.isScramblingFamily_def`,
  `Equiv.Perm.isScramblingFamily_iff`, `Equiv.Perm.scramblingNumber`,
  `Equiv.Perm.scramblingNumber_def`: value-scrambling families (`k`-scrambling) in `Perm (Fin n)`
  and the minimal cardinality `f_k(n) = scramblingNumber k n`.
- `Equiv.Perm.IsScramblingFamily.mono`, `Equiv.Perm.IsScramblingFamily.of_le_of_le`,
  `Equiv.Perm.isScramblingFamily_univ`, `Equiv.Perm.IsScramblingFamily.card_ge_factorial`,
  `Equiv.Perm.exists_isScramblingFamily_card_eq_scramblingNumber`,
  `Equiv.Perm.IsScramblingFamily.scramblingNumber_le`, `Equiv.Perm.scramblingNumber_mono_right`,
  `Equiv.Perm.scramblingNumber_mono_left`, `Equiv.Perm.factorial_le_scramblingNumber`,
  `Equiv.Perm.scramblingNumber_eq_zero_iff`, `Equiv.Perm.scramblingNumber_zero_left`,
  `Equiv.Perm.scramblingNumber_one_left`, `Equiv.Perm.scramblingNumber_self`,
  `Equiv.Perm.scramblingNumber_succ`: basic API, monotonicity, factorial lower bound, and exact
  small-parameter evaluations (`scramblingNumber k k = k!`, `scramblingNumber k (k + 1) = k!`).
- `Equiv.Perm.card_univ_filter_valueSubperm_eq`, `Equiv.Perm.exists_isScramblingFamily_of_prob_lt`,
  `Equiv.Perm.scramblingNumber_le_explicit`, `Equiv.Perm.scramblingNumber_le_mul_logb`,
  `Equiv.Perm.scramblingNumber_bigO`: uniform fiber cardinality `n! / |X|!`, union-bound counting
  criterion, and Spencer's `O_k(log n)` upper bound on `scramblingNumber k n`.
- `Equiv.Perm.IsFirstCoveringFamily`, `Equiv.Perm.isFirstCoveringFamily_def`,
  `Equiv.Perm.isFirstCoveringFamily_iff`, `Equiv.Perm.firstCoveringMin`,
  `Equiv.Perm.firstCoveringMin_def`: families in which every element of every `k`-subset appears
  first among the subset in at least one permutation, and their minimum size `firstCoveringMin`.
- `Equiv.Perm.IsFirstCoveringFamily.mono`, `Equiv.Perm.IsFirstCoveringFamily.of_le_of_le`,
  `Equiv.Perm.isFirstCoveringFamily_univ`, `Equiv.Perm.IsFirstCoveringFamily.card_ge`,
  `Equiv.Perm.IsScramblingFamily.isFirstCoveringFamily`,
  `Equiv.Perm.IsFirstCoveringFamily.firstCoveringMin_le`,
  `Equiv.Perm.exists_isFirstCoveringFamily_card_eq`,
  `Equiv.Perm.firstCoveringMin_le_scramblingNumber`, `Equiv.Perm.le_firstCoveringMin`,
  `Equiv.Perm.firstCoveringMin_mono_right`, `Equiv.Perm.firstCoveringMin_eq_zero_iff`,
  `Equiv.Perm.firstCoveringMin_zero_left`, `Equiv.Perm.firstCoveringMin_one_left`,
  `Equiv.Perm.firstCoveringMin_two_left`: basic API, comparison with `scramblingNumber`, and
  exact small-`k` evaluations (`firstCoveringMin 2 n = 2`).
- `Equiv.Perm.exists_isFirstCoveringFamily_card_le`, `Equiv.Perm.firstCoveringMin_le_explicit`,
  `Equiv.Perm.firstCoveringMin_le_mul_logb_logb`, `Equiv.Perm.firstCoveringMin_bigO`:
  Spencer's binary-digit `(k - 1)`-shattering construction yielding the `O_k(log log n)` bound on
  `firstCoveringMin k n`.
- `Equiv.Perm.exists_isScramblingFamily_nontrivial`,
  `Equiv.Perm.exists_not_isScramblingFamily_nontrivial`,
  `Equiv.Perm.exists_not_isFirstCoveringFamily_nontrivial`: concrete separating witnesses on
  `Fin 4`.
-/

public section

namespace Equiv.Perm

private theorem exists_superset_univ_card_eq {α : Type*} [Fintype α]
    {X : Finset α} {k : ℕ} (hXk : X.card ≤ k) (hkn : k ≤ Fintype.card α) :
    ∃ Y : Finset α, X ⊆ Y ∧ Y.card = k := by
  classical
  have hsd : k - X.card ≤ (Finset.univ \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
    omega
  obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hsd
  have hdisj : _root_.Disjoint X u :=
    Finset.disjoint_of_subset_right hus _root_.disjoint_sdiff_self_right
  refine ⟨X ∪ u, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hucard]
  omega

private theorem enumFinset_map_castLEEmb {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i : Fin n₁) :
    let X₀ : Finset (Fin n₂) := Finset.univ.map (Fin.castLEEmb hn)
    have hX₀ : X₀.card = n₁ := by simp [X₀]
    PatternPerm.enumFinset X₀ (i.cast hX₀.symm) = Fin.castLE hn i := by
  intro X₀ hX₀
  have hmem : ∀ j : Fin n₁, Fin.castLE hn j ∈ X₀ := fun j ↦
    Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let g : Fin n₁ → Fin n₁ := fun j ↦
    ((X₀.orderIsoOfFin rfl).symm ⟨Fin.castLE hn j, hmem j⟩).cast hX₀
  have hg : StrictMono g := fun j₁ j₂ hj ↦ by
    change (((X₀.orderIsoOfFin rfl).symm ⟨Fin.castLE hn j₁, hmem j₁⟩).val) <
      (((X₀.orderIsoOfFin rfl).symm ⟨Fin.castLE hn j₂, hmem j₂⟩).val)
    exact (X₀.orderIsoOfFin rfl).symm.strictMono
      (show (⟨Fin.castLE hn j₁, hmem j₁⟩ : X₀) < ⟨Fin.castLE hn j₂, hmem j₂⟩ from hj)
  have hgi : g i = i := congrFun hg.eq_id i
  have hiso : (X₀.orderIsoOfFin rfl).symm ⟨Fin.castLE hn i, hmem i⟩ = i.cast hX₀.symm :=
    Fin.ext (by simpa [g] using congrArg Fin.val hgi)
  have hval := congrArg (fun x : X₀ ↦ (x : Fin n₂))
    (congrArg (X₀.orderIsoOfFin rfl) hiso)
  rw [OrderIso.apply_symm_apply] at hval
  rw [PatternPerm.enumFinset_eq_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]
  exact hval.symm

private def restrictPerm {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (P : Perm (Fin n₂)) : Perm (Fin n₁) :=
  let X₀ : Finset (Fin n₂) := Finset.univ.map (Fin.castLEEmb hn)
  have hX₀ : X₀.card = n₁ := by simp [X₀]
  Equiv.permCongr (finCongr hX₀) (P.valueSubperm X₀)

private theorem restrictPerm_symm_lt_iff {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (P : Perm (Fin n₂))
    (y z : Fin n₁) :
    (restrictPerm hn P).symm y < (restrictPerm hn P).symm z ↔
      P.symm (Fin.castLE hn y) < P.symm (Fin.castLE hn z) := by
  let X₀ : Finset (Fin n₂) := Finset.univ.map (Fin.castLEEmb hn)
  have hX₀ : X₀.card = n₁ := by simp [X₀]
  change (finCongr hX₀ ((P.valueSubperm X₀).symm ((finCongr hX₀).symm y))) <
      (finCongr hX₀ ((P.valueSubperm X₀).symm ((finCongr hX₀).symm z))) ↔
    P.symm (Fin.castLE hn y) < P.symm (Fin.castLE hn z)
  have hcast_lt : ∀ a b : Fin X₀.card, finCongr hX₀ a < finCongr hX₀ b ↔ a < b := fun _ _ ↦
    Iff.rfl
  rw [hcast_lt]
  have hy : (finCongr hX₀).symm y = y.cast hX₀.symm := rfl
  have hz : (finCongr hX₀).symm z = z.cast hX₀.symm := rfl
  rw [hy, hz, isOrderIsomorphic_valueSubperm_symm P X₀]
  dsimp only
  rw [enumFinset_map_castLEEmb hn y, enumFinset_map_castLEEmb hn z]

section ScramblingNumber

/-- A permutation family `𝒮` in `Perm (Fin n)` is `k`-scrambling if it shatters every
`k`-element value subset `X ⊆ Fin n`. -/
def IsScramblingFamily {n : ℕ} (k : ℕ) (𝒮 : Finset (Perm (Fin n))) : Prop :=
  ∀ X : Finset (Fin n), X.card = k → ShattersValues 𝒮 X

/-- Definitional equality for `Equiv.Perm.IsScramblingFamily`. -/
theorem isScramblingFamily_def {n : ℕ} (k : ℕ) (𝒮 : Finset (Perm (Fin n))) :
    IsScramblingFamily k 𝒮 = (∀ X : Finset (Fin n), X.card = k → ShattersValues 𝒮 X) := by
  rfl

/-- Explicit universal characterization of `Equiv.Perm.IsScramblingFamily`. -/
theorem isScramblingFamily_iff {n k : ℕ} {𝒮 : Finset (Perm (Fin n))} :
    IsScramblingFamily k 𝒮 ↔ ∀ X : Finset (Fin n), X.card = k → ShattersValues 𝒮 X := by
  rfl

/-- Enlarging a `k`-scrambling family preserves the `k`-scrambling property. -/
theorem IsScramblingFamily.mono {n k : ℕ} {𝒮 𝒯 : Finset (Perm (Fin n))} (hsub : 𝒮 ⊆ 𝒯)
    (h𝒮 : IsScramblingFamily k 𝒮) : IsScramblingFamily k 𝒯 :=
  fun X hX ↦ (h𝒮 X hX).mono hsub

/-- Downward monotonicity in `k`: if `k₁ ≤ k₂ ≤ n` and `𝒮` is `k₂`-scrambling, then `𝒮` is
`k₁`-scrambling. -/
theorem IsScramblingFamily.of_le_of_le {n k₁ k₂ : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (hk : k₁ ≤ k₂) (hkn : k₂ ≤ n) (h𝒮 : IsScramblingFamily k₂ 𝒮) :
    IsScramblingFamily k₁ 𝒮 := by
  intro X hX
  have hk' : X.card ≤ k₂ := hX ▸ hk
  have hn' : k₂ ≤ Fintype.card (Fin n) := by simpa using hkn
  obtain ⟨Y, hXY, hY⟩ := exists_superset_univ_card_eq hk' hn'
  exact (h𝒮 Y hY).subset hXY

/-- The full symmetric group `Finset.univ : Finset (Perm (Fin n))` is `k`-scrambling for all
`k`. -/
@[simp]
theorem isScramblingFamily_univ (k n : ℕ) :
    IsScramblingFamily k (Finset.univ : Finset (Perm (Fin n))) :=
  fun X _ ↦ univ_shattersValues X

/-- If `k ≤ n`, every `k`-scrambling family in `Perm (Fin n)` has cardinality at least `k!`. -/
theorem IsScramblingFamily.card_ge_factorial {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (hkn : k ≤ n) (h𝒮 : IsScramblingFamily k 𝒮) : k.factorial ≤ 𝒮.card := by
  obtain ⟨X, _, hX⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
  simpa [hX] using card_ge_factorial_of_shattersValues (h𝒮 X hX)

/-- The `k`-scrambling number `f_k(n)`: the minimum cardinality of a `k`-scrambling family in
`Perm (Fin n)`. -/
noncomputable def scramblingNumber (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsScramblingFamily k 𝒮}

/-- Definitional unfolding of `Equiv.Perm.scramblingNumber`. -/
theorem scramblingNumber_def (k n : ℕ) :
    scramblingNumber k n =
      sInf {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsScramblingFamily k 𝒮} := by
  rfl

private theorem scramblingNumber_set_nonempty (k n : ℕ) :
    {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsScramblingFamily k 𝒮}.Nonempty :=
  ⟨_, Finset.univ, rfl, isScramblingFamily_univ k n⟩

/-- There exists a `k`-scrambling family in `Perm (Fin n)` attaining cardinality
`scramblingNumber k n`. -/
theorem exists_isScramblingFamily_card_eq_scramblingNumber (k n : ℕ) :
    ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = scramblingNumber k n ∧ IsScramblingFamily k 𝒮 :=
  Nat.sInf_mem (scramblingNumber_set_nonempty k n)

/-- Every `k`-scrambling family `𝒮` in `Perm (Fin n)` satisfies `scramblingNumber k n ≤ 𝒮.card`.
-/
theorem IsScramblingFamily.scramblingNumber_le {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (h𝒮 : IsScramblingFamily k 𝒮) : scramblingNumber k n ≤ 𝒮.card :=
  Nat.sInf_le ⟨𝒮, rfl, h𝒮⟩

/-- Monotonicity of `scramblingNumber k n` in the ground size `n`. -/
theorem scramblingNumber_mono_right {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    scramblingNumber k n₁ ≤ scramblingNumber k n₂ := by
  obtain ⟨𝒮₂, hcard, h𝒮₂⟩ := exists_isScramblingFamily_card_eq_scramblingNumber k n₂
  let 𝒮₁ : Finset (Perm (Fin n₁)) := 𝒮₂.image (restrictPerm hn)
  have h𝒮₁ : IsScramblingFamily k 𝒮₁ := by
    intro X hX
    rw [shattersValues_iff_forall_strictMono hX]
    intro f hf himg
    let g : Fin k → Fin n₂ := fun i ↦ Fin.castLE hn (f i)
    have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
      hf (Fin.ext (by simpa [g] using congrArg Fin.val h))
    let Y : Finset (Fin n₂) := X.map (Fin.castLEEmb hn)
    have hY_card : Y.card = k := by simp [Y, hX]
    have hg_img : Finset.univ.image g = Y := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Y, g]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f i, himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ Finset.univ.image f := himg.symm ▸ hx
        rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
    obtain ⟨P, hP, hsm⟩ := (shattersValues_iff_forall_strictMono hY_card).mp (h𝒮₂ Y hY_card)
      g hg_inj hg_img
    refine ⟨restrictPerm hn P, Finset.mem_image.mpr ⟨P, hP, rfl⟩, fun i₁ i₂ hi ↦ ?_⟩
    change (restrictPerm hn P).symm (f i₁) < (restrictPerm hn P).symm (f i₂)
    rw [restrictPerm_symm_lt_iff hn P]
    exact hsm hi
  exact h𝒮₁.scramblingNumber_le.trans (Finset.card_image_le.trans hcard.le)

/-- Monotonicity of `scramblingNumber k n` in `k` across `k₁ ≤ k₂ ≤ n`. -/
theorem scramblingNumber_mono_left {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (hkn : k₂ ≤ n) :
    scramblingNumber k₁ n ≤ scramblingNumber k₂ n := by
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isScramblingFamily_card_eq_scramblingNumber k₂ n
  exact (h𝒮.of_le_of_le hk hkn).scramblingNumber_le.trans hcard.le

/-- Whenever `k ≤ n`, `k! ≤ scramblingNumber k n`. -/
theorem factorial_le_scramblingNumber {k n : ℕ} (hkn : k ≤ n) :
    k.factorial ≤ scramblingNumber k n := by
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isScramblingFamily_card_eq_scramblingNumber k n
  exact hcard ▸ h𝒮.card_ge_factorial hkn

/-- `scramblingNumber k n = 0` holds if and only if `n < k`. -/
@[simp]
theorem scramblingNumber_eq_zero_iff {k n : ℕ} : scramblingNumber k n = 0 ↔ n < k := by
  refine ⟨fun h0 ↦ ?_, fun hlt ↦ Nat.eq_zero_of_le_zero ?_⟩
  · by_contra hle
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    have hfact := factorial_le_scramblingNumber (Nat.not_lt.mp hle)
    omega
  · refine (IsScramblingFamily.scramblingNumber_le (𝒮 := ∅) fun X hX ↦ ?_).trans (by simp)
    have hle : X.card ≤ n := (Finset.card_le_univ X).trans_eq (Fintype.card_fin n)
    omega

/-- `0`-scrambling requires only nonemptiness, so `scramblingNumber 0 n = 1` for all `n`. -/
@[simp]
theorem scramblingNumber_zero_left (n : ℕ) : scramblingNumber 0 n = 1 := by
  refine le_antisymm ?_ (by simpa using factorial_le_scramblingNumber (Nat.zero_le n))
  refine (IsScramblingFamily.scramblingNumber_le (𝒮 := {1}) fun X hX ↦ ?_).trans (by simp)
  rw [Finset.card_eq_zero.mp hX, shattersValues_empty]
  exact Finset.singleton_nonempty 1

/-- For `1 ≤ n`, every singleton family in `Perm (Fin n)` is `1`-scrambling, so
`scramblingNumber 1 n = 1`. -/
theorem scramblingNumber_one_left {n : ℕ} (hn : 1 ≤ n) : scramblingNumber 1 n = 1 := by
  refine le_antisymm ?_ (by simpa using factorial_le_scramblingNumber hn)
  refine (IsScramblingFamily.scramblingNumber_le (𝒮 := {1}) fun X hX ↦ ?_).trans (by simp)
  rw [shattersValues_iff_forall]
  intro π
  have hsub : Subsingleton (Perm (Fin X.card)) := by rw [hX]; infer_instance
  exact ⟨1, Finset.mem_singleton_self 1, Subsingleton.elim _ _⟩

/-- For every `k : ℕ`, `scramblingNumber k k = k!`. -/
@[simp]
theorem scramblingNumber_self (k : ℕ) : scramblingNumber k k = k.factorial := by
  refine le_antisymm ?_ (factorial_le_scramblingNumber le_rfl)
  exact (isScramblingFamily_univ k k).scramblingNumber_le.trans
    (by simp [Fintype.card_perm])

/-- **Levenshtein's Exact Scrambling Number at `n = k + 1`**: `scramblingNumber k (k + 1) = k!`
for every `k : ℕ`. -/
theorem scramblingNumber_succ (k : ℕ) : scramblingNumber k (k + 1) = k.factorial := by
  refine le_antisymm ?_ (factorial_le_scramblingNumber (Nat.le_succ k))
  obtain ⟨𝒬, hcard, h𝒬⟩ := exists_perfect_scrambling_succ k
  have hscr : IsScramblingFamily k 𝒬 := fun _ hX ↦ h𝒬 _ hX
  exact hscr.scramblingNumber_le.trans hcard.le

end ScramblingNumber

section SpencerLogUpperBound

private def liftSubsetPerm {n : ℕ} (X : Finset (Fin n)) (σ : Perm (Fin X.card)) : Perm (Fin n) :=
  σ.extendDomain (X.orderIsoOfFin rfl).toEquiv

private theorem liftSubsetPerm_symm_enumFinset {n : ℕ} (X : Finset (Fin n))
    (σ : Perm (Fin X.card)) (r : Fin X.card) :
    (liftSubsetPerm X σ).symm (PatternPerm.enumFinset X r) =
      PatternPerm.enumFinset X (σ.symm r) := by
  have heq : PatternPerm.enumFinset X r = ((X.orderIsoOfFin rfl).toEquiv r : Fin n) := by
    rw [PatternPerm.enumFinset_eq_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]
    rfl
  have heq' : PatternPerm.enumFinset X (σ.symm r) =
      ((X.orderIsoOfFin rfl).toEquiv (σ.symm r) : Fin n) := by
    rw [PatternPerm.enumFinset_eq_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]
    rfl
  rw [heq, heq']
  change (liftSubsetPerm X σ)⁻¹ ((X.orderIsoOfFin rfl).toEquiv r : Fin n) = _
  rw [liftSubsetPerm, extendDomain_inv]
  exact Equiv.Perm.extendDomain_apply_image _ _ r

private theorem valueSubperm_liftSubsetPerm_mul {n : ℕ} (X : Finset (Fin n))
    (σ : Perm (Fin X.card)) (P : Perm (Fin n)) :
    (liftSubsetPerm X σ * P).valueSubperm X = σ * P.valueSubperm X := by
  refine Equiv.symm_bijective.injective (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm ?_)
  intro r₁ r₂
  rw [isOrderIsomorphic_valueSubperm_symm]
  dsimp only
  change P.symm ((liftSubsetPerm X σ).symm (PatternPerm.enumFinset X r₁)) <
      P.symm ((liftSubsetPerm X σ).symm (PatternPerm.enumFinset X r₂)) ↔
    (P.valueSubperm X).symm (σ.symm r₁) < (P.valueSubperm X).symm (σ.symm r₂)
  rw [liftSubsetPerm_symm_enumFinset, liftSubsetPerm_symm_enumFinset]
  exact (isOrderIsomorphic_valueSubperm_symm P X (σ.symm r₁) (σ.symm r₂)).symm

/-- For every subset `X ⊆ Fin n` and every `π : Perm (Fin X.card)`, each fiber
`{P ∈ Perm (Fin n) | P.valueSubperm X = π}` has exact cardinality `n! / X.card!`. -/
theorem card_univ_filter_valueSubperm_eq {n : ℕ} (X : Finset (Fin n))
    (π : Perm (Fin X.card)) :
    (Finset.univ.filter (fun P : Perm (Fin n) ↦ P.valueSubperm X = π)).card =
      n.factorial / X.card.factorial := by
  let F : Perm (Fin X.card) → Finset (Perm (Fin n)) := fun ρ ↦
    Finset.univ.filter fun P : Perm (Fin n) ↦ P.valueSubperm X = ρ
  have hcard_eq : ∀ π₁ π₂ : Perm (Fin X.card), (F π₁).card = (F π₂).card := by
    have hle : ∀ π₁ π₂ : Perm (Fin X.card), (F π₁).card ≤ (F π₂).card := by
      intro π₁ π₂
      let τ : Perm (Fin X.card) := π₂ * π₁⁻¹
      let φ : Perm (Fin n) → Perm (Fin n) := fun P ↦ liftSubsetPerm X τ * P
      have hinj : Set.InjOn φ (F π₁) := fun P₁ _ P₂ _ hP ↦ mul_left_cancel hP
      have himg : (F π₁).image φ ⊆ F π₂ := by
        intro Q hQ
        rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        dsimp only [φ]
        rw [valueSubperm_liftSubsetPerm_mul, hP]
        simp [τ]
      exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg)
    intro π₁ π₂
    exact le_antisymm (hle π₁ π₂) (hle π₂ π₁)
  have hsum : (Finset.univ : Finset (Perm (Fin n))).card =
      ∑ ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))), (F ρ).card := by
    simpa [F] using Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Perm (Fin n))))
      (t := (Finset.univ : Finset (Perm (Fin X.card))))
      (f := fun P : Perm (Fin n) ↦ P.valueSubperm X)
      (fun _ _ ↦ Finset.mem_univ _)
  have hmul : (F π).card * X.card.factorial = n.factorial := by
    calc
      (F π).card * X.card.factorial
        = ∑ _ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))), (F π).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, mul_comm]
      _ = ∑ ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))), (F ρ).card :=
          Finset.sum_congr rfl fun ρ _ ↦ hcard_eq π ρ
      _ = (Finset.univ : Finset (Perm (Fin n))).card := hsum.symm
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_pos X.card).ne' hmul

private theorem card_univ_filter_valueSubperm_ne {n : ℕ} (X : Finset (Fin n))
    (π : Perm (Fin X.card)) :
    (Finset.univ.filter (fun P : Perm (Fin n) ↦ P.valueSubperm X ≠ π)).card =
      n.factorial - n.factorial / X.card.factorial := by
  simp only [ne_eq]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Perm (Fin n)))) (p := fun P ↦ P.valueSubperm X = π)
  rw [card_univ_filter_valueSubperm_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    at hpart
  omega

/-- **Spencer's Probabilistic Scrambling Criterion (1971)**: if `k ≤ n` and
`(n.choose k : ℝ) * k! * (1 - (k!)⁻¹) ^ N < 1`, then there exists a `k`-scrambling family in
`Perm (Fin n)` of cardinality at most `N`. -/
theorem exists_isScramblingFamily_of_prob_lt {k n N : ℕ} (hkn : k ≤ n)
    (hprob : (n.choose k : ℝ) * (k.factorial : ℝ) * (1 - (k.factorial : ℝ)⁻¹) ^ N < 1) :
    ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card ≤ N ∧ IsScramblingFamily k 𝒮 := by
  let P : Finset (Σ X : Finset (Fin n), Perm (Fin X.card)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).sigma fun _ ↦ Finset.univ
  let G : (Σ X : Finset (Fin n), Perm (Fin X.card)) → Finset (Perm (Fin n)) := fun p ↦
    Finset.univ.filter fun Q : Perm (Fin n) ↦ Q.valueSubperm p.1 ≠ p.2
  let Bad : (Σ X : Finset (Fin n), Perm (Fin X.card)) → Finset (Fin N → Perm (Fin n)) :=
    fun p ↦ Fintype.piFinset fun _ : Fin N ↦ G p
  let AllBad : Finset (Fin N → Perm (Fin n)) := P.biUnion Bad
  have hPcard : P.card = n.choose k * k.factorial := by
    rw [Finset.card_sigma]
    have hcongr :
        ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Finset.univ : Finset (Perm (Fin X.card))).card =
          ∑ _X ∈ (Finset.univ : Finset (Fin n)).powersetCard k, k.factorial := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hX).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hBad_card : ∀ p ∈ P, (Bad p).card = (n.factorial - n.factorial / k.factorial) ^ N := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    rw [Fintype.card_piFinset_const, card_univ_filter_valueSubperm_ne, hp.1.2]
  have hAllBad_le : AllBad.card ≤ n.choose k * k.factorial *
      (n.factorial - n.factorial / k.factorial) ^ N := by
    calc
      AllBad.card ≤ ∑ p ∈ P, (Bad p).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ P, (n.factorial - n.factorial / k.factorial) ^ N := Finset.sum_congr rfl hBad_card
      _ = n.choose k * k.factorial * (n.factorial - n.factorial / k.factorial) ^ N := by
          rw [Finset.sum_const, hPcard, smul_eq_mul]
  have hdvd : k.factorial ∣ n.factorial := by
    obtain ⟨X, _, hX⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
    have hpart : (Finset.univ : Finset (Perm (Fin n))).card =
        ∑ ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))),
          (Finset.univ.filter fun Q : Perm (Fin n) ↦ Q.valueSubperm X = ρ).card := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Perm (Fin n))))
        (t := (Finset.univ : Finset (Perm (Fin X.card))))
        (f := fun Q : Perm (Fin n) ↦ Q.valueSubperm X)
        (fun _ _ ↦ Finset.mem_univ _)
    have hconst : ∑ ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))),
        (Finset.univ.filter fun Q : Perm (Fin n) ↦ Q.valueSubperm X = ρ).card =
          k.factorial * (n.factorial / k.factorial) := by
      calc
        ∑ ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))),
            (Finset.univ.filter fun Q : Perm (Fin n) ↦ Q.valueSubperm X = ρ).card
          = ∑ _ρ ∈ (Finset.univ : Finset (Perm (Fin X.card))),
              (n.factorial / k.factorial) :=
            Finset.sum_congr rfl fun ρ _ ↦ by
              rw [card_univ_filter_valueSubperm_eq X ρ, hX]
        _ = k.factorial * (n.factorial / k.factorial) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hX,
              smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hconst] at hpart
    exact ⟨n.factorial / k.factorial, hpart⟩
  have hdiff_real :
      ((n.factorial - n.factorial / k.factorial : ℕ) : ℝ) =
        (1 - (k.factorial : ℝ)⁻¹) * (n.factorial : ℝ) := by
    have hle_div : n.factorial / k.factorial ≤ n.factorial := Nat.div_le_self _ _
    rw [Nat.cast_sub hle_div]
    obtain ⟨q, hq⟩ := hdvd
    have hdiv_nat : n.factorial / k.factorial = q := by
      rw [hq, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
    rw [hdiv_nat, hq, Nat.cast_mul]
    have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp [hkf]
  have htot_card : (Finset.univ : Finset (Fin N → Perm (Fin n))).card = (n.factorial) ^ N := by
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_perm, Fintype.card_fin]
  have hlt_card : AllBad.card < (Finset.univ : Finset (Fin N → Perm (Fin n))).card := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) ^ N := by
      have : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      positivity
    calc
      (AllBad.card : ℝ)
        ≤ ((n.choose k * k.factorial * (n.factorial - n.factorial / k.factorial) ^ N : ℕ) : ℝ) :=
          by exact_mod_cast hAllBad_le
      _ = (n.choose k : ℝ) * (k.factorial : ℝ) *
            (((n.factorial - n.factorial / k.factorial : ℕ) : ℝ) ^ N) := by
          push_cast; ring
      _ = (n.choose k : ℝ) * (k.factorial : ℝ) * (1 - (k.factorial : ℝ)⁻¹) ^ N *
            (n.factorial : ℝ) ^ N := by
          rw [hdiff_real, mul_pow]; ring
      _ < 1 * (n.factorial : ℝ) ^ N := mul_lt_mul_of_pos_right hprob hfact_pos
      _ = ((Finset.univ : Finset (Fin N → Perm (Fin n))).card : ℝ) := by
          rw [one_mul, htot_card]; push_cast; rfl
  have hsdiff_pos : 0 < ((Finset.univ : Finset (Fin N → Perm (Fin n))) \ AllBad).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ AllBad)]; omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hsdiff_pos
  have hf_not_bad : f ∉ AllBad := (Finset.mem_sdiff.mp hf).2
  refine ⟨(Finset.univ : Finset (Fin N)).image f, Finset.card_image_le.trans (by simp), ?_⟩
  intro X hX
  rw [shattersValues_iff_forall]
  intro π
  have hpP : (⟨X, π⟩ : Σ Y : Finset (Fin n), Perm (Fin Y.card)) ∈ P :=
    Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hX⟩, Finset.mem_univ π⟩
  have hf_not_p : f ∉ Bad ⟨X, π⟩ := fun hmem ↦
    hf_not_bad (Finset.mem_biUnion.mpr ⟨⟨X, π⟩, hpP, hmem⟩)
  rw [Fintype.mem_piFinset] at hf_not_p
  push Not at hf_not_p
  obtain ⟨i, hi⟩ := hf_not_p
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hi
  exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- **Spencer's Explicit Logarithmic Upper Bound (1971)**: for all `1 ≤ k ≤ n`,
`scramblingNumber k n ≤ ⌈k * k! * Real.log n⌉₊ + 1`. -/
theorem scramblingNumber_le_explicit {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    scramblingNumber k n ≤ Nat.ceil ((k : ℝ) * (k.factorial : ℝ) * Real.log (n : ℝ)) + 1 := by
  set L : ℝ := (k : ℝ) * (k.factorial : ℝ) * Real.log (n : ℝ)
  set N : ℕ := Nat.ceil L + 1
  have hn1 : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdesc_eq : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc_le : n.choose k * k.factorial ≤ n ^ k :=
    hdesc_eq ▸ Nat.descFactorial_le_pow n k
  have hterm1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
    calc
      (n.choose k : ℝ) * (k.factorial : ℝ)
        ≤ (n : ℝ) ^ k := by exact_mod_cast hdesc_le
      _ = (Real.exp (Real.log (n : ℝ))) ^ k := by rw [Real.exp_log hn_pos]
      _ = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul (Real.log (n : ℝ)) k).symm
  have hkf_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hx_nonneg : 0 ≤ 1 - (k.factorial : ℝ)⁻¹ := by
    have hinv_le : (k.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkf_ge
    linarith
  have hterm2 : (1 - (k.factorial : ℝ)⁻¹) ^ N ≤ Real.exp (-((N : ℝ) / (k.factorial : ℝ))) := by
    have hexp1 : 1 - (k.factorial : ℝ)⁻¹ ≤ Real.exp (-((k.factorial : ℝ)⁻¹)) := by
      have h := Real.add_one_le_exp (-((k.factorial : ℝ)⁻¹))
      linarith
    calc
      (1 - (k.factorial : ℝ)⁻¹) ^ N
        ≤ (Real.exp (-((k.factorial : ℝ)⁻¹))) ^ N := pow_le_pow_left₀ hx_nonneg hexp1 N
      _ = Real.exp ((N : ℝ) * -((k.factorial : ℝ)⁻¹)) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-((N : ℝ) / (k.factorial : ℝ))) := by congr 1; ring
  have hLN : L < (N : ℝ) := by
    have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hN : (N : ℝ) = (Nat.ceil L : ℝ) + 1 := by push_cast [N]; ring
    linarith
  have hexp_neg : (k : ℝ) * Real.log (n : ℝ) - (N : ℝ) / (k.factorial : ℝ) < 0 := by
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [sub_lt_zero, lt_div_iff₀ hkf_pos]
    simpa [L, mul_assoc, mul_left_comm, mul_comm] using hLN
  have hprob : (n.choose k : ℝ) * (k.factorial : ℝ) * (1 - (k.factorial : ℝ)⁻¹) ^ N < 1 := by
    calc
      (n.choose k : ℝ) * (k.factorial : ℝ) * (1 - (k.factorial : ℝ)⁻¹) ^ N
        ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) * Real.exp (-((N : ℝ) / (k.factorial : ℝ))) :=
          mul_le_mul hterm1 hterm2 (pow_nonneg hx_nonneg N) (by positivity)
      _ = Real.exp ((k : ℝ) * Real.log (n : ℝ) - (N : ℝ) / (k.factorial : ℝ)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ < 1 := Real.exp_lt_one_iff.mpr hexp_neg
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isScramblingFamily_of_prob_lt hkn hprob
  exact h𝒮.scramblingNumber_le.trans hcard

/-- Explicit non-asymptotic logarithmic upper bound for `n ≥ 2` and `1 ≤ k ≤ n`:
`scramblingNumber k n ≤ (k * k! * Real.log 2 + 2) * Real.logb 2 n`. -/
theorem scramblingNumber_le_mul_logb {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 ≤ n) :
    (scramblingNumber k n : ℝ) ≤
      ((k : ℝ) * (k.factorial : ℝ) * Real.log 2 + 2) * Real.logb 2 n := by
  have hexp := scramblingNumber_le_explicit hk hkn
  set L : ℝ := (k : ℝ) * (k.factorial : ℝ) * Real.log (n : ℝ)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hL_nonneg : 0 ≤ L := by positivity
  have hceil_le : (Nat.ceil L : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_nonneg).le
  have hscr_le : (scramblingNumber k n : ℝ) ≤ L + 2 := by
    have hcast : (scramblingNumber k n : ℝ) ≤ (Nat.ceil L : ℝ) + 1 := by exact_mod_cast hexp
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hlogb_ge : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_real
  have hL_eq : L = (k : ℝ) * (k.factorial : ℝ) * Real.log 2 * Real.logb 2 (n : ℝ) := by
    dsimp only [L]; rw [hlog_eq]; ring
  nlinarith

/-- **Spencer's `O_k(log n)` Scrambling Bound (1971)**: for every fixed `k ≥ 1`, there exists
`C > 0` such that `scramblingNumber k n ≤ C * Real.logb 2 n` for all sufficiently large `n`. -/
theorem scramblingNumber_bigO {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (scramblingNumber k n : ℝ) ≤ C * Real.logb 2 n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(k : ℝ) * (k.factorial : ℝ) * Real.log 2 + 2, by positivity, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨max 2 k, fun n hn ↦ ?_⟩
  exact scramblingNumber_le_mul_logb hk (le_of_max_le_right hn) (le_of_max_le_left hn)

end SpencerLogUpperBound

section FirstCovering

/-- A permutation family `𝒮` in `Perm (Fin n)` is `k`-first-covering if for every `k`-element
value subset `X ⊆ Fin n` and every `x ∈ X`, there exists `P ∈ 𝒮` placing `x` strictly before
all other elements of `X`. -/
def IsFirstCoveringFamily {n : ℕ} (k : ℕ) (𝒮 : Finset (Perm (Fin n))) : Prop :=
  ∀ X : Finset (Fin n), X.card = k → ∀ x ∈ X, ∃ P ∈ 𝒮, ∀ y ∈ X, y ≠ x → P.symm x < P.symm y

/-- Definitional equality for `Equiv.Perm.IsFirstCoveringFamily`. -/
theorem isFirstCoveringFamily_def {n : ℕ} (k : ℕ) (𝒮 : Finset (Perm (Fin n))) :
    IsFirstCoveringFamily k 𝒮 =
      (∀ X : Finset (Fin n), X.card = k → ∀ x ∈ X,
        ∃ P ∈ 𝒮, ∀ y ∈ X, y ≠ x → P.symm x < P.symm y) := by
  rfl

/-- Explicit universal characterization of `Equiv.Perm.IsFirstCoveringFamily`. -/
theorem isFirstCoveringFamily_iff {n k : ℕ} {𝒮 : Finset (Perm (Fin n))} :
    IsFirstCoveringFamily k 𝒮 ↔
      ∀ X : Finset (Fin n), X.card = k → ∀ x ∈ X,
        ∃ P ∈ 𝒮, ∀ y ∈ X, y ≠ x → P.symm x < P.symm y := by
  rfl

/-- Enlarging a `k`-first-covering family preserves the `k`-first-covering property. -/
theorem IsFirstCoveringFamily.mono {n k : ℕ} {𝒮 𝒯 : Finset (Perm (Fin n))} (hsub : 𝒮 ⊆ 𝒯)
    (h𝒮 : IsFirstCoveringFamily k 𝒮) : IsFirstCoveringFamily k 𝒯 := by
  intro X hX x hx
  obtain ⟨P, hP, hlt⟩ := h𝒮 X hX x hx
  exact ⟨P, hsub hP, hlt⟩

/-- Downward monotonicity in `k`: if `k₁ ≤ k₂ ≤ n` and `𝒮` is `k₂`-first-covering, then `𝒮` is
`k₁`-first-covering. -/
theorem IsFirstCoveringFamily.of_le_of_le {n k₁ k₂ : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (hk : k₁ ≤ k₂) (hkn : k₂ ≤ n) (h𝒮 : IsFirstCoveringFamily k₂ 𝒮) :
    IsFirstCoveringFamily k₁ 𝒮 := by
  intro X hX x hx
  have hk' : X.card ≤ k₂ := hX ▸ hk
  have hn' : k₂ ≤ Fintype.card (Fin n) := by simpa using hkn
  obtain ⟨Y, hXY, hY⟩ := exists_superset_univ_card_eq hk' hn'
  obtain ⟨P, hP, hlt⟩ := h𝒮 Y hY x (hXY hx)
  exact ⟨P, hP, fun y hy hyx ↦ hlt y (hXY hy) hyx⟩

/-- The full symmetric group `Finset.univ : Finset (Perm (Fin n))` is `k`-first-covering for all
`k`. -/
@[simp]
theorem isFirstCoveringFamily_univ (k n : ℕ) :
    IsFirstCoveringFamily k (Finset.univ : Finset (Perm (Fin n))) := by
  intro X _ x _
  let z0 : Fin n := ⟨0, x.isLt.trans_le' (Nat.zero_le _)⟩
  refine ⟨Equiv.swap z0 x, Finset.mem_univ _, fun y _ hyx ↦ ?_⟩
  have hsymm : (Equiv.swap z0 x).symm x = z0 := by simp [Equiv.swap_apply_right]
  have hne : (Equiv.swap z0 x).symm y ≠ z0 := by
    intro heq
    exact hyx ((Equiv.swap z0 x).symm.injective (heq.trans hsymm.symm))
  change ((Equiv.swap z0 x).symm x).val < ((Equiv.swap z0 x).symm y).val
  rw [hsymm]
  have hne_val : ((Equiv.swap z0 x).symm y).val ≠ 0 := fun h ↦ hne (Fin.ext h)
  have hz0 : z0.val = 0 := rfl
  rw [hz0]
  exact Nat.pos_of_ne_zero hne_val

/-- If `k ≤ n`, every `k`-first-covering family in `Perm (Fin n)` has cardinality at least `k`. -/
theorem IsFirstCoveringFamily.card_ge {n k : ℕ} {𝒮 : Finset (Perm (Fin n))} (hkn : k ≤ n)
    (h𝒮 : IsFirstCoveringFamily k 𝒮) : k ≤ 𝒮.card := by
  classical
  obtain ⟨X, _, hX⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
  have hex : ∀ x : X, ∃ P ∈ 𝒮, ∀ y ∈ X, y ≠ x.1 → P.symm x.1 < P.symm y := fun x ↦
    h𝒮 X hX x.1 x.2
  choose f hf𝒮 hflt using hex
  have hinj : Function.Injective (fun x : X ↦ (⟨f x, hf𝒮 x⟩ : 𝒮)) := by
    intro x₁ x₂ heq
    have hf_eq : f x₁ = f x₂ := congrArg Subtype.val heq
    by_contra hne
    have hx_ne : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 := hflt x₁ x₂.1 x₂.2 hx_ne.symm
    have h2 := hflt x₂ x₁.1 x₁.2 hx_ne
    rw [hf_eq] at h1
    exact lt_asymm h1 h2
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [hX] using hle

/-- Every `k`-scrambling family is in particular `k`-first-covering. -/
theorem IsScramblingFamily.isFirstCoveringFamily {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (h𝒮 : IsScramblingFamily k 𝒮) : IsFirstCoveringFamily k 𝒮 := by
  intro X hX x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.card_eq_zero.mp hX] at hx; exact False.elim (Finset.notMem_empty _ hx)
  · let Y := X.erase x
    have hY : Y.card = k - 1 := by rw [Finset.card_erase_of_mem hx, hX]
    let f : Fin k → Fin n := fun i ↦
      if hi : i.val = 0 then x
      else PatternPerm.enumFinset Y ⟨i.val - 1, by omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      dsimp only [f] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (h1.trans h2.symm)
      · have hm : x ∈ Y := h ▸ PatternPerm.enumFinset_mem Y _
        exact absurd hm (Finset.notMem_erase x X)
      · have hm : x ∈ Y := h.symm ▸ PatternPerm.enumFinset_mem Y _
        exact absurd hm (Finset.notMem_erase x X)
      · have hval := congrArg Fin.val ((PatternPerm.enumFinset Y).injective h)
        dsimp at hval
        exact Fin.ext (by omega)
    have hf_img : Finset.univ.image f = X := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        dsimp only [f]; split_ifs with hi
        · exact hx
        · exact Finset.erase_subset x X (PatternPerm.enumFinset_mem Y _)
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hX]
    obtain ⟨P, hP, hsm⟩ := (shattersValues_iff_forall_strictMono hX).mp (h𝒮 X hX) f hf_inj hf_img
    refine ⟨P, hP, fun y hy hyx ↦ ?_⟩
    have hy' : y ∈ Finset.univ.image f := hf_img.symm ▸ hy
    rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩
    have hi0 : i.val ≠ 0 := by
      intro h0
      have hi_eq : i = ⟨0, hk⟩ := Fin.ext h0
      rw [hi_eq] at hyx
      exact hyx (dite_eq_left_of_eq_true (eq_true rfl))
    have hf0 : f ⟨0, hk⟩ = x := dite_eq_left_of_eq_true (eq_true rfl)
    have hlt0 : (⟨0, hk⟩ : Fin k) < i := Nat.pos_of_ne_zero hi0
    simpa [hf0] using hsm hlt0

/-- The minimum cardinality `g_k(n)` of a `k`-first-covering family in `Perm (Fin n)`. -/
noncomputable def firstCoveringMin (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsFirstCoveringFamily k 𝒮}

/-- Definitional unfolding of `Equiv.Perm.firstCoveringMin`. -/
theorem firstCoveringMin_def (k n : ℕ) :
    firstCoveringMin k n =
      sInf {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsFirstCoveringFamily k 𝒮} := by
  rfl

private theorem firstCoveringMin_set_nonempty (k n : ℕ) :
    {m : ℕ | ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = m ∧ IsFirstCoveringFamily k 𝒮}.Nonempty :=
  ⟨_, Finset.univ, rfl, isFirstCoveringFamily_univ k n⟩

/-- Every `k`-first-covering family `𝒮` in `Perm (Fin n)` satisfies
`firstCoveringMin k n ≤ 𝒮.card`. -/
theorem IsFirstCoveringFamily.firstCoveringMin_le {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    (h𝒮 : IsFirstCoveringFamily k 𝒮) : firstCoveringMin k n ≤ 𝒮.card :=
  Nat.sInf_le ⟨𝒮, rfl, h𝒮⟩

/-- There exists a `k`-first-covering family in `Perm (Fin n)` attaining cardinality
`firstCoveringMin k n`. -/
theorem exists_isFirstCoveringFamily_card_eq (k n : ℕ) :
    ∃ 𝒮 : Finset (Perm (Fin n)), 𝒮.card = firstCoveringMin k n ∧ IsFirstCoveringFamily k 𝒮 :=
  Nat.sInf_mem (firstCoveringMin_set_nonempty k n)

/-- `firstCoveringMin k n ≤ scramblingNumber k n` for all `k, n`. -/
theorem firstCoveringMin_le_scramblingNumber (k n : ℕ) :
    firstCoveringMin k n ≤ scramblingNumber k n := by
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isScramblingFamily_card_eq_scramblingNumber k n
  exact h𝒮.isFirstCoveringFamily.firstCoveringMin_le.trans hcard.le

/-- Whenever `k ≤ n`, `k ≤ firstCoveringMin k n`. -/
theorem le_firstCoveringMin {k n : ℕ} (hkn : k ≤ n) : k ≤ firstCoveringMin k n := by
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isFirstCoveringFamily_card_eq k n
  exact hcard ▸ h𝒮.card_ge hkn

/-- Monotonicity of `firstCoveringMin k n` in the ground size `n`. -/
theorem firstCoveringMin_mono_right {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    firstCoveringMin k n₁ ≤ firstCoveringMin k n₂ := by
  obtain ⟨𝒮₂, hcard, h𝒮₂⟩ := exists_isFirstCoveringFamily_card_eq k n₂
  let 𝒮₁ : Finset (Perm (Fin n₁)) := 𝒮₂.image (restrictPerm hn)
  have h𝒮₁ : IsFirstCoveringFamily k 𝒮₁ := by
    intro X hX x hx
    let Y : Finset (Fin n₂) := X.map (Fin.castLEEmb hn)
    have hY : Y.card = k := by simp [Y, hX]
    have hxY : Fin.castLE hn x ∈ Y := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨P, hP, hlt⟩ := h𝒮₂ Y hY (Fin.castLE hn x) hxY
    refine ⟨restrictPerm hn P, Finset.mem_image.mpr ⟨P, hP, rfl⟩, fun y hy hyx ↦ ?_⟩
    rw [restrictPerm_symm_lt_iff hn P]
    have hyY : Fin.castLE hn y ∈ Y := Finset.mem_map.mpr ⟨y, hy, rfl⟩
    have hne : Fin.castLE hn y ≠ Fin.castLE hn x := fun h ↦
      hyx (Fin.ext (by simpa using congrArg Fin.val h))
    exact hlt (Fin.castLE hn y) hyY hne
  exact h𝒮₁.firstCoveringMin_le.trans (Finset.card_image_le.trans hcard.le)

/-- `firstCoveringMin k n = 0` holds if and only if `k = 0` or `n < k`. -/
@[simp]
theorem firstCoveringMin_eq_zero_iff {k n : ℕ} : firstCoveringMin k n = 0 ↔ k = 0 ∨ n < k := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ Nat.eq_zero_of_le_zero ?_⟩
  · by_contra hnot
    push Not at hnot
    have hk : 1 ≤ k := Nat.pos_of_ne_zero hnot.1
    have hle := le_firstCoveringMin hnot.2
    omega
  · refine (IsFirstCoveringFamily.firstCoveringMin_le (𝒮 := ∅) fun X hX x hx ↦ ?_).trans
      (by simp)
    rcases h with rfl | hlt
    · rw [Finset.card_eq_zero.mp hX] at hx; exact False.elim (Finset.notMem_empty _ hx)
    · have hle : X.card ≤ n := (Finset.card_le_univ X).trans_eq (Fintype.card_fin n)
      omega

/-- `0`-first-covering is vacuous, so `firstCoveringMin 0 n = 0` for all `n`. -/
@[simp]
theorem firstCoveringMin_zero_left (n : ℕ) : firstCoveringMin 0 n = 0 := by
  simp

/-- For `1 ≤ n`, `{1}` is `1`-first-covering, so `firstCoveringMin 1 n = 1`. -/
theorem firstCoveringMin_one_left {n : ℕ} (hn : 1 ≤ n) : firstCoveringMin 1 n = 1 := by
  refine le_antisymm ?_ (le_firstCoveringMin hn)
  refine (IsFirstCoveringFamily.firstCoveringMin_le (𝒮 := {1}) fun X hX x hx ↦ ?_).trans
    (by simp)
  refine ⟨1, Finset.mem_singleton_self 1, fun y hy hyx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hX
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hy.trans hx.symm) hyx

private theorem isFirstCoveringFamily_two_id_revPerm (n : ℕ) :
    IsFirstCoveringFamily 2 ({(1 : Perm (Fin n)), Fin.revPerm} : Finset (Perm (Fin n))) := by
  intro X hX x hx
  have hcard : (X.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hX]
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard
  have hy_eq : ∀ y ∈ X, y ≠ x → y = y₀ := fun y hy hyx ↦
    Finset.mem_singleton.mp (hy₀ ▸ Finset.mem_erase.mpr ⟨hyx, hy⟩)
  have hy₀_ne : y₀ ≠ x :=
    (Finset.mem_erase.mp (hy₀ ▸ Finset.mem_singleton_self y₀)).1
  rcases lt_or_gt_of_ne hy₀_ne with hlt | hgt
  · refine ⟨Fin.revPerm, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      fun y hy hyx ↦ ?_⟩
    rw [hy_eq y hy hyx, Fin.revPerm_symm]
    change x.rev < y₀.rev
    rwa [Fin.rev_lt_rev]
  · refine ⟨1, Finset.mem_insert_self _ _, fun y hy hyx ↦ ?_⟩
    rw [hy_eq y hy hyx]
    exact hgt

/-- For `2 ≤ n`, `{1, Fin.revPerm}` is `2`-first-covering, so `firstCoveringMin 2 n = 2`. -/
theorem firstCoveringMin_two_left {n : ℕ} (hn : 2 ≤ n) : firstCoveringMin 2 n = 2 := by
  refine le_antisymm ?_ (le_firstCoveringMin hn)
  exact (isFirstCoveringFamily_two_id_revPerm n).firstCoveringMin_le.trans
    (Finset.card_insert_le _ _)

private theorem eq_of_testBit_lt_two_pow {r a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (hbit : ∀ j : Fin r, a.testBit j.val = b.testBit j.val) : a = b := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < r
  · exact hbit ⟨i, hi⟩
  · have hri : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hri),
      Nat.testBit_eq_false_of_lt (hb.trans_le hri)]

private def bitShiftLex {n r : ℕ} (B : Finset (Fin r)) (u : Fin n) : Lex (Fin r → Bool) :=
  toLex fun j : Fin r ↦ xor (u.val.testBit j.val) (decide (j ∈ B))

private theorem bitShiftLex_injective {n r : ℕ} (hr : n ≤ 2 ^ r) (B : Finset (Fin r)) :
    Function.Injective (bitShiftLex (n := n) B) := by
  intro u v huv
  have hfun : (fun j : Fin r ↦ xor (u.val.testBit j.val) (decide (j ∈ B))) =
      fun j : Fin r ↦ xor (v.val.testBit j.val) (decide (j ∈ B)) := congrArg ofLex huv
  refine Fin.ext (eq_of_testBit_lt_two_pow (u.isLt.trans_le hr) (v.isLt.trans_le hr) fun j ↦ ?_)
  have hj := congrFun hfun j
  cases hu : u.val.testBit j.val <;> cases hv : v.val.testBit j.val <;>
    cases hb : decide (j ∈ B) <;> simp_all

private noncomputable def bitShiftPerm {n r : ℕ} (hn : 0 < n) (hr : n ≤ 2 ^ r)
    (B : Finset (Fin r)) : Perm (Fin n) :=
  (PatternPerm.ofTuple hn (bitShiftLex B) (bitShiftLex_injective hr B)).perm.symm

private theorem bitShiftPerm_symm_lt_iff {n r : ℕ} (hn : 0 < n) (hr : n ≤ 2 ^ r)
    (B : Finset (Fin r)) (u v : Fin n) :
    (bitShiftPerm hn hr B).symm u < (bitShiftPerm hn hr B).symm v ↔
      bitShiftLex B u < bitShiftLex B v :=
  PatternPerm.isOrderIsomorphic_ofTuple hn (bitShiftLex B) (bitShiftLex_injective hr B) u v

private def bitDiffSet {n : ℕ} (r : ℕ) (x y : Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ x.val.testBit j.val ≠ y.val.testBit j.val

private theorem bitDiffSet_nonempty {n r : ℕ} (hr : n ≤ 2 ^ r) (x y : Fin n) (hxy : x ≠ y) :
    (bitDiffSet r x y).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hxy
  refine Fin.ext (eq_of_testBit_lt_two_pow (x.isLt.trans_le hr) (y.isLt.trans_le hr) fun j ↦ ?_)
  by_contra hdiff
  have hj : j ∈ bitDiffSet r x y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩
  rw [hemp] at hj
  exact Finset.notMem_empty j hj

private def firstBitDiff {n r : ℕ} (hr : n ≤ 2 ^ r) (x y : Fin n) (hxy : x ≠ y) : Fin r :=
  (bitDiffSet r x y).min' (bitDiffSet_nonempty hr x y hxy)

private theorem testBit_firstBitDiff_ne {n r : ℕ} (hr : n ≤ 2 ^ r) (x y : Fin n) (hxy : x ≠ y) :
    x.val.testBit (firstBitDiff hr x y hxy).val ≠
      y.val.testBit (firstBitDiff hr x y hxy).val :=
  (Finset.mem_filter.mp (Finset.min'_mem (bitDiffSet r x y) (bitDiffSet_nonempty hr x y hxy))).2

private theorem testBit_eq_of_lt_firstBitDiff {n r : ℕ} (hr : n ≤ 2 ^ r) (x y : Fin n)
    (hxy : x ≠ y) {i : Fin r} (hi : i < firstBitDiff hr x y hxy) :
    x.val.testBit i.val = y.val.testBit i.val := by
  by_contra hdiff
  have himem : i ∈ bitDiffSet r x y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiff⟩
  exact absurd hi (not_lt_of_ge (Finset.min'_le (bitDiffSet r x y) i himem))

/-- **Spencer's Explicit `O_k(log log n)` First-Covering Construction (1971)**: for all `1 ≤ k`
and `1 ≤ n`, there exists a `k`-first-covering family `𝒮` in `Perm (Fin n)` of cardinality at most
`⌈(k - 1) * 2 ^ (k - 1) * (Real.log (Nat.clog 2 n + k) + Real.log 2)⌉₊ + 1`. -/
theorem exists_isFirstCoveringFamily_card_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ 𝒮 : Finset (Perm (Fin n)),
      𝒮.card ≤ Nat.ceil (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
        (Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2)) + 1 ∧
      IsFirstCoveringFamily k 𝒮 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨{1}, ?_, fun X hX x hx ↦ ?_⟩
    · simp
    · refine ⟨1, Finset.mem_singleton_self 1, fun y hy hyx ↦ ?_⟩
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hX
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hy.trans hx.symm) hyx
  · let r : ℕ := max (k - 1) (Nat.clog 2 n)
    have hk1 : 1 ≤ k - 1 := by omega
    have hkr : k - 1 ≤ r := le_max_left _ _
    have hclog_le : Nat.clog 2 n ≤ r := le_max_right _ _
    have hn_pow : n ≤ 2 ^ r :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans (Nat.pow_le_pow_right (by norm_num) hclog_le)
    obtain ⟨ℬ, hℬ_card, hℬ⟩ := Finset.exists_isSetShatteringFamily_card_le hk1 hkr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (hk1.trans hkr)
    have hr_le : (r : ℝ) ≤ (Nat.clog 2 n + k : ℝ) := by
      have hnat : r ≤ Nat.clog 2 n + k := by dsimp [r]; omega
      exact_mod_cast hnat
    have hlog_le : Real.log (r : ℝ) ≤ Real.log (Nat.clog 2 n + k : ℝ) :=
      Real.log_le_log hr_pos hr_le
    have hℬ_bound : ℬ.card ≤ Nat.ceil (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
        (Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2)) + 1 := by
      refine hℬ_card.trans (Nat.add_le_add_right (Nat.ceil_mono ?_) 1)
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    let 𝒮 : Finset (Perm (Fin n)) := ℬ.image (bitShiftPerm hn hn_pow)
    refine ⟨𝒮, Finset.card_image_le.trans hℬ_bound, ?_⟩
    intro X hX x hx
    let J : Finset (Fin r) :=
      (X.erase x).attach.image fun y ↦
        firstBitDiff hn_pow x y.1 (Finset.mem_erase.mp y.2).1.symm
    have hJ_card : J.card ≤ k - 1 := by
      have hcard_erase : (X.erase x).card = k - 1 := by rw [Finset.card_erase_of_mem hx, hX]
      calc
        J.card ≤ (X.erase x).attach.card := Finset.card_image_le
        _ = (X.erase x).card := Finset.card_attach
        _ = k - 1 := hcard_erase
    have hkr_card : k - 1 ≤ Fintype.card (Fin r) := by simpa using hkr
    obtain ⟨J', hJJ', hJ'_card⟩ := exists_superset_univ_card_eq hJ_card hkr_card
    let U : Finset (Fin r) := J'.filter fun j : Fin r ↦ x.val.testBit j.val = true
    have hU_sub : U ⊆ J' := Finset.filter_subset _ _
    rw [Finset.isSetShatteringFamily_iff] at hℬ
    obtain ⟨B, hBℬ, hJB⟩ := hℬ J' (Finset.subset_univ J') hJ'_card hU_sub
    refine ⟨bitShiftPerm hn hn_pow B, Finset.mem_image.mpr ⟨B, hBℬ, rfl⟩, fun y hy hyx ↦ ?_⟩
    rw [bitShiftPerm_symm_lt_iff hn hn_pow B]
    change Pi.Lex (· < ·) (· < ·)
      (fun j : Fin r ↦ xor (x.val.testBit j.val) (decide (j ∈ B)))
      (fun j : Fin r ↦ xor (y.val.testBit j.val) (decide (j ∈ B)))
    let d : Fin r := firstBitDiff hn_pow x y hyx.symm
    have hd_mem_J : d ∈ J := by
      refine Finset.mem_image.mpr ⟨⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩, Finset.mem_attach _ _, ?_⟩
      rfl
    have hd_mem_J' : d ∈ J' := hJJ' hd_mem_J
    have hd_iff : d ∈ B ↔ x.val.testBit d.val = true := by
      have h1 : d ∈ J' ∩ B ↔ d ∈ U := by rw [hJB]
      simpa [U, hd_mem_J'] using h1
    have hdec : decide (d ∈ B) = x.val.testBit d.val := by
      cases hxbit : x.val.testBit d.val
      · simp [hd_iff, hxbit]
      · simp [hd_iff, hxbit]
    have hdiff_bits : x.val.testBit d.val ≠ y.val.testBit d.val :=
      testBit_firstBitDiff_ne hn_pow x y hyx.symm
    refine ⟨d, fun i hi ↦ ?_, ?_⟩
    · dsimp only
      rw [testBit_eq_of_lt_firstBitDiff hn_pow x y hyx.symm hi]
    · dsimp only
      rw [hdec]
      cases hxbit : x.val.testBit d.val <;> cases hybit : y.val.testBit d.val
      · exact absurd (hxbit.trans hybit.symm) hdiff_bits
      · decide
      · decide
      · exact absurd (hxbit.trans hybit.symm) hdiff_bits

/-- **Spencer's Explicit `O_k(log log n)` First-Covering Upper Bound (1971)**: for all `1 ≤ k`
and `1 ≤ n`,
`firstCoveringMin k n ≤ ⌈(k - 1) * 2 ^ (k - 1) * (Real.log (Nat.clog 2 n + k) + Real.log 2)⌉₊ + 1`.
-/
theorem firstCoveringMin_le_explicit {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    firstCoveringMin k n ≤
      Nat.ceil (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
        (Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2)) + 1 := by
  obtain ⟨𝒮, hcard, h𝒮⟩ := exists_isFirstCoveringFamily_card_le hk hn
  exact h𝒮.firstCoveringMin_le.trans hcard

/-- Quantitative non-asymptotic doubly-logarithmic bound: for `1 ≤ k` and `max 16 (2 ^ k) ≤ n`,
`firstCoveringMin k n ≤ ((k - 1) * 2 ^ (k - 1) * (Real.log 6 + Real.log 2) + 2) * log₂ (log₂ n)`.
-/
theorem firstCoveringMin_le_mul_logb_logb {k n : ℕ} (hk : 1 ≤ k) (hn : max 16 (2 ^ k) ≤ n) :
    (firstCoveringMin k n : ℝ) ≤
      (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) * (Real.log 6 + Real.log 2) + 2) *
        Real.logb 2 (Real.logb 2 n) := by
  have hn16 : 16 ≤ n := le_of_max_le_left hn
  have hnk : 2 ^ k ≤ n := le_of_max_le_right hn
  have hn1 : 1 ≤ n := by omega
  have hexp := firstCoveringMin_le_explicit hk hn1
  set L : ℝ := ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
    (Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2)
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have h2 : 2 ^ 0 < n := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr h2
  have hlog_arg_ge : (1 : ℝ) ≤ (Nat.clog 2 n + k : ℝ) := by
    have : 1 ≤ Nat.clog 2 n + k := by omega
    exact_mod_cast this
  have hlog_nonneg : 0 ≤ Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2 := by
    have h1 := Real.log_nonneg hlog_arg_ge
    have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hL_nonneg : 0 ≤ L := by positivity
  have hceil_le : (Nat.ceil L : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_nonneg).le
  have hmin_le : (firstCoveringMin k n : ℝ) ≤ L + 2 := by
    have hcast : (firstCoveringMin k n : ℝ) ≤ (Nat.ceil L : ℝ) + 1 := by exact_mod_cast hexp
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogb_ge_4 : 4 ≤ Real.logb 2 (n : ℝ) := by
    have h16_pow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have hle : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
      rw [← h16_pow]; exact_mod_cast hn16
    exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr hle
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hloglog_ge_2 : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h4_pow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hle : (2 : ℝ) ^ (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by linarith
    exact (Real.le_logb_iff_rpow_le (by norm_num) hlogb_pos).mpr hle
  have hclog_lt_logb : (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
    have hpow := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    have hpow_real : (2 : ℝ) ^ (((Nat.clog 2 n).pred : ℕ) : ℝ) < (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    have hlt := (Real.lt_logb_iff_rpow_lt (by norm_num) hn_pos).mpr hpow_real
    have hpred : (Nat.clog 2 n : ℝ) = (((Nat.clog 2 n).pred : ℕ) : ℝ) + 1 := by
      have hpos : 0 < Nat.clog 2 n := hclog_pos
      have heq : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
      conv_lhs => rw [heq, Nat.cast_add, Nat.cast_one]
    linarith
  have hk_le_logb : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle : (2 : ℝ) ^ (k : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnk
    exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr hle
  have hsum_le : (Nat.clog 2 n + k : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by linarith
  have hlog_sum_le : Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2 ≤
      (Real.log 6 + Real.log 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have hsum_pos : (0 : ℝ) < (Nat.clog 2 n + k : ℝ) := by linarith
    have hlog_mono : Real.log (Nat.clog 2 n + k : ℝ) ≤ Real.log (3 * Real.logb 2 (n : ℝ)) :=
      Real.log_le_log hsum_pos hsum_le
    have hlog_3 : Real.log (3 * Real.logb 2 (n : ℝ)) =
        Real.log 3 + Real.log (Real.logb 2 (n : ℝ)) :=
      Real.log_mul (by norm_num) hlogb_pos.ne'
    have hlog_6 : Real.log 3 + Real.log 2 = Real.log 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog_logb : Real.log (Real.logb 2 (n : ℝ)) =
        Real.log 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      conv_rhs => rw [Real.logb]
      rw [mul_div_cancel₀ _ hlog2_pos.ne']
    nlinarith
  have hL_le : L ≤ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) * (Real.log 6 + Real.log 2) *
      Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    calc
      L = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
            (Real.log (Nat.clog 2 n + k : ℝ) + Real.log 2) := rfl
      _ ≤ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) *
            ((Real.log 6 + Real.log 2) * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_sum_le (by positivity)
      _ = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) * (Real.log 6 + Real.log 2) *
            Real.logb 2 (Real.logb 2 (n : ℝ)) := by ring
  nlinarith

/-- **Spencer's `O_k(log log n)` First-Covering Bound (1971)**: for every fixed `k ≥ 1`, there
exists `C > 0` such that `firstCoveringMin k n ≤ C * Real.logb 2 (Real.logb 2 n)` for all
sufficiently large `n`. -/
theorem firstCoveringMin_bigO {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (firstCoveringMin k n : ℝ) ≤ C * Real.logb 2 (Real.logb 2 n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  refine ⟨((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) * (Real.log 6 + Real.log 2) + 2,
    by positivity, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨max 16 (2 ^ k), fun n hn ↦ ?_⟩
  exact firstCoveringMin_le_mul_logb_logb hk hn

end FirstCovering

section SmallWitnesses

/-- Non-triviality witness: Levenshtein's VT ascent code `vtAscentCode 4 0` in `Perm (Fin 4)` is
a proper subfamily of cardinality `6` that is `3`-scrambling. -/
theorem exists_isScramblingFamily_nontrivial :
    ∃ 𝒮 : Finset (Perm (Fin 4)), 𝒮.card = 6 ∧ 𝒮 ≠ Finset.univ ∧ IsScramblingFamily 3 𝒮 := by
  refine ⟨vtAscentCode 4 0, card_vtAscentCode_four_zero, ?_, ?_⟩
  · intro h
    have hcard := congrArg Finset.card h
    rw [card_vtAscentCode_four_zero, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      at hcard
    exact absurd hcard (by decide)
  · intro X hX
    exact vtAscentCode_shatters 3 0 hX

/-- Separation witness: `vtAscentCode 4 0` in `Perm (Fin 4)` is `3`-scrambling yet fails to be
`4`-scrambling. -/
theorem exists_not_isScramblingFamily_nontrivial :
    ∃ 𝒮 : Finset (Perm (Fin 4)),
      𝒮.card = 6 ∧ IsScramblingFamily 3 𝒮 ∧ ¬ IsScramblingFamily 4 𝒮 := by
  refine ⟨vtAscentCode 4 0, card_vtAscentCode_four_zero,
    fun X hX ↦ vtAscentCode_shatters 3 0 hX, fun h4 ↦ ?_⟩
  have hge := h4.card_ge_factorial le_rfl
  rw [card_vtAscentCode_four_zero] at hge
  exact absurd hge (by decide)

/-- Separation witness for first-covering families: `{1, Fin.revPerm}` in `Perm (Fin 4)` has
cardinality `2`, is `2`-first-covering, and fails to be `3`-first-covering. -/
theorem exists_not_isFirstCoveringFamily_nontrivial :
    ∃ 𝒮 : Finset (Perm (Fin 4)),
      𝒮.card = 2 ∧ IsFirstCoveringFamily 2 𝒮 ∧ ¬ IsFirstCoveringFamily 3 𝒮 := by
  refine ⟨{1, Fin.revPerm}, by decide, isFirstCoveringFamily_two_id_revPerm 4, fun h3 ↦ ?_⟩
  have hge := h3.card_ge (by decide : 3 ≤ 4)
  have hc : ({(1 : Perm (Fin 4)), Fin.revPerm} : Finset (Perm (Fin 4))).card = 2 := by decide
  rw [hc] at hge
  exact absurd hge (by decide)

end SmallWitnesses

end Equiv.Perm

end
