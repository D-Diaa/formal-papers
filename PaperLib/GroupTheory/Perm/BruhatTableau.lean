module

public import PaperLib.GroupTheory.Perm.BruhatTableau.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Type-`A` Gale Dominance, Ehresmann–Björner–Brenti Tableau Criterion, and Bruhat Intervals

This module builds on `PaperLib.GroupTheory.Perm.BruhatTableau.Basic` to establish the
order-theoretic and interval-combinatorial theorems for the strong Bruhat order
`(TauCeti.permCoxeterSystem n).BruhatLE` on `Equiv.Perm (Fin n)`:

1. **Gale dominance and the Ehresmann–Björner–Brenti tableau criterion**: `Finset.GaleLE`
   compares equicardinal finite subsets of any linearly ordered type via `Finset.orderEmbOfFin`
   and is equivalent to upper and lower threshold-count inequalities. Applying this to prefix
   images defines `Equiv.Perm.PrefixTableauLE`, yielding the four-way `List.TFAE` equivalence
   `Equiv.Perm.bruhatLE_tfae` and a computable `DecidableRel` instance
   `Equiv.Perm.decidableRelBruhatLE` for `(TauCeti.permCoxeterSystem n).BruhatLE`.
2. **Length-two open Bruhat interval diamond theorem**: every open strong Bruhat interval
   $(u, v)$ with $\ell(v) = \ell(u) + 2$ has cardinality at most $2$, and exactly $2$ whenever
   $u \le v$.
3. **Closed Bruhat interval alternating-sign vanishing**: for $u < v$ in strong Bruhat order,
   $\sum_{z \in [u, v]} (-1)^{\ell(z)} = 0$, so $[u, v]$ contains equally many even- and
   odd-length permutations.

## Main declarations

- Re-exported from `PaperLib.GroupTheory.Perm.BruhatTableau.Basic`: reflections, longest
  element `Fin.revPerm`, `Equiv.Perm.normalizedCoxeterLength`, `Equiv.Perm.leftBetweennessSet`,
  `Equiv.Perm.rightBetweennessSet`, exact transposition length shifts, Bruhat step
  characterizations, and the transposition covering criterion.
- `Finset.GaleLE`, `Finset.galeLE_def`, `Finset.galeLE_iff_orderEmbOfFin`,
  `Finset.galeLE_refl`, `Finset.GaleLE.card_eq`, `Finset.GaleLE.trans`,
  `Finset.GaleLE.antisymm`, `Finset.galeLE_iff_forall_card_filter_ge`,
  `Finset.galeLE_iff_forall_card_filter_le`.
- `Equiv.Perm.PrefixTableauLE`, `Equiv.Perm.prefixTableauLE_def`,
  `Equiv.Perm.prefixTableauLE_iff_forall_card_Iic_filter_ge`,
  `Equiv.Perm.prefixTableauLE_iff_forall_card_Iic_filter_le`,
  `Equiv.Perm.bruhatLE_iff_forall_card_Iic_filter_ge`,
  `Equiv.Perm.bruhatLE_iff_prefixTableauLE`,
  `Equiv.Perm.bruhatLE_iff_forall_card_Iic_filter_le`,
  `Equiv.Perm.bruhatLE_tfae`, `Equiv.Perm.decidableRelBruhatLE`.
- `Equiv.Perm.card_openBruhatInterval_eq_two`, `Equiv.Perm.card_openBruhatInterval_le_two`.
- `Equiv.Perm.sum_neg_one_pow_length_closedBruhatInterval_eq_zero`,
  `Equiv.Perm.card_even_length_closedBruhatInterval_eq_card_odd`,
  `Equiv.Perm.sum_neg_one_pow_length_closedBruhatInterval`.
- Concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`:
  `Equiv.Perm.isReflection_swap_zero_two_fin_three`,
  `Equiv.Perm.not_isReflection_finRotate_three`,
  `Equiv.Perm.normalizedCoxeterLength_finRotate_three`,
  `Equiv.Perm.bruhatLE_swap_zero_one_finRotate_three`,
  `Equiv.Perm.not_bruhatLE_swap_zero_one_swap_one_two_fin_three`,
  `Equiv.Perm.card_openBruhatInterval_one_finRotate_three`,
  `Finset.galeLE_witness_fin_four`, `Finset.not_galeLE_witness_fin_four`.
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup

/-! ### Gale Dominance on Equicardinal Finite Subsets -/

section GaleOrder

namespace Finset

variable {Ω : Type*} [LinearOrder Ω]

/-- **Gale dominance** on finite subsets of a linearly ordered set of equal cardinality:
`A.GaleLE B` holds when `#A = #B` and the `r`-th smallest element of `A` is at most the `r`-th
smallest element of `B` for every `r : Fin #A`. -/
def GaleLE (A B : Finset Ω) : Prop :=
  ∃ h : A.card = B.card,
    ∀ r : Fin A.card, A.orderEmbOfFin rfl r ≤ B.orderEmbOfFin h.symm r

theorem galeLE_def (A B : Finset Ω) :
    A.GaleLE B ↔
      ∃ h : A.card = B.card,
        ∀ r : Fin A.card, A.orderEmbOfFin rfl r ≤ B.orderEmbOfFin h.symm r :=
  Iff.rfl

private theorem orderEmbOfFin_congr_card (S : Finset Ω) {k₁ k₂ : ℕ}
    (h₁ : S.card = k₁) (h₂ : S.card = k₂) (r : Fin k₁) :
    S.orderEmbOfFin h₁ r = S.orderEmbOfFin h₂ ⟨r.val, by omega⟩ := by
  subst k₁; subst k₂; rfl

theorem galeLE_iff_orderEmbOfFin {A B : Finset Ω} {k : ℕ} (hA : A.card = k) (hB : B.card = k) :
    A.GaleLE B ↔ ∀ r : Fin k, A.orderEmbOfFin hA r ≤ B.orderEmbOfFin hB r := by
  subst hA
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hB.symm, h⟩⟩

@[refl]
theorem galeLE_refl (A : Finset Ω) : A.GaleLE A :=
  ⟨rfl, fun _ ↦ le_rfl⟩

theorem GaleLE.card_eq {A B : Finset Ω} (h : A.GaleLE B) : A.card = B.card :=
  h.1

@[trans]
theorem GaleLE.trans {A B C : Finset Ω} (hAB : A.GaleLE B) (hBC : B.GaleLE C) : A.GaleLE C := by
  obtain ⟨h1, hAB⟩ := hAB
  obtain ⟨h2, hBC⟩ := hBC
  refine ⟨h1.trans h2, fun r ↦ ?_⟩
  have h1' := orderEmbOfFin_congr_card B h1.symm rfl r
  have h2' := orderEmbOfFin_congr_card C (h1.trans h2).symm h2.symm r
  rw [h2']
  exact (hAB r).trans (h1' ▸ hBC ⟨r.val, by omega⟩)

theorem GaleLE.antisymm {A B : Finset Ω} (hAB : A.GaleLE B) (hBA : B.GaleLE A) : A = B := by
  obtain ⟨h1, hAB⟩ := hAB
  obtain ⟨_, hBA⟩ := hBA
  have heq : A.orderEmbOfFin rfl = B.orderEmbOfFin h1.symm := by
    ext r
    have hB := orderEmbOfFin_congr_card B h1.symm rfl r
    have hA := orderEmbOfFin_congr_card A rfl h1 r
    exact le_antisymm (hAB r) (hB ▸ hA ▸ hBA ⟨r.val, by omega⟩)
  rw [← Finset.map_orderEmbOfFin_univ A rfl, ← Finset.map_orderEmbOfFin_univ B h1.symm, heq]

private theorem le_orderEmbOfFin_iff_sub_le_card_filter_ge (S : Finset Ω) {k : ℕ}
    (hS : S.card = k) (r : Fin k) (m : Ω) :
    m ≤ S.orderEmbOfFin hS r ↔ k - r.val ≤ (S.filter (m ≤ ·)).card := by
  have hcard : (S.filter (m ≤ ·)).card =
      (Finset.univ.filter fun j : Fin k ↦ m ≤ S.orderEmbOfFin hS j).card := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S hS]
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard]
  constructor
  · intro hm
    have hsub : Finset.Ici r ⊆ Finset.univ.filter fun j : Fin k ↦ m ≤ S.orderEmbOfFin hS j := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hm.trans ((S.orderEmbOfFin hS).monotone (Finset.mem_Ici.mp hj))⟩
    calc k - r.val = (Finset.Ici r).card := by rw [Fin.card_Ici]
      _ ≤ _ := Finset.card_le_card hsub
  · intro hge
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin k ↦ m ≤ S.orderEmbOfFin hS j) ⊆ Finset.Ioi r := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ioi]
      exact (S.orderEmbOfFin hS).lt_iff_lt.mp (lt_of_lt_of_le hlt hj.2)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hle
    omega

private theorem orderEmbOfFin_le_iff_le_card_filter_le (S : Finset Ω) {k : ℕ}
    (hS : S.card = k) (r : Fin k) (m : Ω) :
    S.orderEmbOfFin hS r ≤ m ↔ r.val + 1 ≤ (S.filter (· ≤ m)).card := by
  have hcard : (S.filter (· ≤ m)).card =
      (Finset.univ.filter fun j : Fin k ↦ S.orderEmbOfFin hS j ≤ m).card := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S hS]
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard]
  constructor
  · intro hm
    have hsub : Finset.Iic r ⊆ Finset.univ.filter fun j : Fin k ↦ S.orderEmbOfFin hS j ≤ m := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ((S.orderEmbOfFin hS).monotone (Finset.mem_Iic.mp hj)).trans hm⟩
    calc r.val + 1 = (Finset.Iic r).card := by rw [Fin.card_Iic]
      _ ≤ _ := Finset.card_le_card hsub
  · intro hge
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin k ↦ S.orderEmbOfFin hS j ≤ m) ⊆ Finset.Iio r := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      exact (S.orderEmbOfFin hS).lt_iff_lt.mp (lt_of_le_of_lt hj.2 hlt)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

/-- Gale dominance on equicardinal finite subsets is equivalent to the upper threshold-count
inequality `∀ m, (A.filter (m ≤ ·)).card ≤ (B.filter (m ≤ ·)).card`. -/
theorem galeLE_iff_forall_card_filter_ge {A B : Finset Ω} (hcard : A.card = B.card) :
    A.GaleLE B ↔ ∀ m : Ω, (A.filter (m ≤ ·)).card ≤ (B.filter (m ≤ ·)).card := by
  rw [galeLE_iff_orderEmbOfFin rfl hcard.symm]
  constructor
  · intro h m
    set c := (A.filter (m ≤ ·)).card
    rcases Nat.eq_zero_or_pos c with hc | hc
    · omega
    · have hcle : c ≤ A.card := Finset.card_filter_le _ _
      let r : Fin A.card := ⟨A.card - c, by omega⟩
      have hAr : m ≤ A.orderEmbOfFin rfl r :=
        (le_orderEmbOfFin_iff_sub_le_card_filter_ge A rfl r m).mpr (by dsimp [r]; omega)
      have hBr : m ≤ B.orderEmbOfFin hcard.symm r := hAr.trans (h r)
      have hge := (le_orderEmbOfFin_iff_sub_le_card_filter_ge B hcard.symm r m).mp hBr
      dsimp [r] at hge
      omega
  · intro h r
    have hAr :=
      (le_orderEmbOfFin_iff_sub_le_card_filter_ge A rfl r (A.orderEmbOfFin rfl r)).mp le_rfl
    exact (le_orderEmbOfFin_iff_sub_le_card_filter_ge B hcard.symm r _).mpr (hAr.trans (h _))

/-- Gale dominance on equicardinal finite subsets is equivalent to the lower threshold-count
inequality `∀ m, (B.filter (· ≤ m)).card ≤ (A.filter (· ≤ m)).card`. -/
theorem galeLE_iff_forall_card_filter_le {A B : Finset Ω} (hcard : A.card = B.card) :
    A.GaleLE B ↔ ∀ m : Ω, (B.filter (· ≤ m)).card ≤ (A.filter (· ≤ m)).card := by
  rw [galeLE_iff_orderEmbOfFin rfl hcard.symm]
  constructor
  · intro h m
    set c := (B.filter (· ≤ m)).card
    rcases Nat.eq_zero_or_pos c with hc | hc
    · omega
    · have hcle : c ≤ A.card := hcard ▸ Finset.card_filter_le _ _
      let r : Fin A.card := ⟨c - 1, by omega⟩
      have hBr : B.orderEmbOfFin hcard.symm r ≤ m :=
        (orderEmbOfFin_le_iff_le_card_filter_le B hcard.symm r m).mpr (by dsimp [r]; omega)
      have hAr : A.orderEmbOfFin rfl r ≤ m := (h r).trans hBr
      have hge := (orderEmbOfFin_le_iff_le_card_filter_le A rfl r m).mp hAr
      dsimp [r] at hge
      omega
  · intro h r
    have hBr :=
      (orderEmbOfFin_le_iff_le_card_filter_le B hcard.symm r (B.orderEmbOfFin hcard.symm r)).mp
        le_rfl
    exact (orderEmbOfFin_le_iff_le_card_filter_le A rfl r _).mpr (hBr.trans (h _))

end Finset

end GaleOrder

/-! ### Ehresmann–Björner–Brenti Tableau Criterion -/

section TableauCriterion

namespace Equiv.Perm

variable {n : ℕ}

/-- The prefix-tableau relation on `Equiv.Perm (Fin n)`: for every `k : Fin n`, the image of
`{0, …, k}` under `u` lies below its image under `v` in Gale order. -/
def PrefixTableauLE (u v : Perm (Fin n)) : Prop :=
  ∀ k : Fin n, ((Finset.Iic k).image u).GaleLE ((Finset.Iic k).image v)

theorem prefixTableauLE_def (u v : Perm (Fin n)) :
    PrefixTableauLE u v ↔ ∀ k : Fin n, ((Finset.Iic k).image u).GaleLE ((Finset.Iic k).image v) :=
  Iff.rfl

private theorem card_image_Iic_filter (w : Perm (Fin n)) (k : Fin n) (p : Fin n → Prop)
    [DecidablePred p] :
    (((Finset.Iic k).image w).filter p).card = ((Finset.Iic k).filter fun i ↦ p (w i)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ w.injective]

/-- Prefix-tableau dominance is equivalent to the upper threshold-count condition on prefixes. -/
theorem prefixTableauLE_iff_forall_card_Iic_filter_ge (u v : Perm (Fin n)) :
    PrefixTableauLE u v ↔
      ∀ k m : Fin n,
        ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
          ((Finset.Iic k).filter fun i ↦ m ≤ v i).card := by
  simp only [prefixTableauLE_def]
  refine forall_congr' fun k ↦ ?_
  have hcard : ((Finset.Iic k).image u).card = ((Finset.Iic k).image v).card := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_image_of_injective _ v.injective]
  rw [Finset.galeLE_iff_forall_card_filter_ge hcard]
  refine forall_congr' fun m ↦ ?_
  rw [card_image_Iic_filter u k (m ≤ ·), card_image_Iic_filter v k (m ≤ ·)]

/-- Prefix-tableau dominance is equivalent to the lower threshold-count condition on prefixes. -/
theorem prefixTableauLE_iff_forall_card_Iic_filter_le (u v : Perm (Fin n)) :
    PrefixTableauLE u v ↔
      ∀ k m : Fin n,
        ((Finset.Iic k).filter fun i ↦ v i ≤ m).card ≤
          ((Finset.Iic k).filter fun i ↦ u i ≤ m).card := by
  simp only [prefixTableauLE_def]
  refine forall_congr' fun k ↦ ?_
  have hcard : ((Finset.Iic k).image u).card = ((Finset.Iic k).image v).card := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_image_of_injective _ v.injective]
  rw [Finset.galeLE_iff_forall_card_filter_le hcard]
  refine forall_congr' fun m ↦ ?_
  rw [card_image_Iic_filter u k (· ≤ m), card_image_Iic_filter v k (· ≤ m)]

private theorem card_Iic_filter_ge_le_of_bruhatStep {u v : Perm (Fin n)}
    (h : (TauCeti.permCoxeterSystem n).BruhatStep u v) (k m : Fin n) :
    ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
      ((Finset.Iic k).filter fun i ↦ m ≤ v i).card := by
  obtain ⟨a, b, hab, hu, rfl⟩ := bruhatStep_iff_exists_mul_swap.mp h
  by_cases hka : k < a
  · refine le_of_eq (congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_))
    have hia : i ≠ a := (lt_of_le_of_lt (Finset.mem_Iic.mp hi) hka).ne
    have hib : i ≠ b := (lt_of_le_of_lt (Finset.mem_Iic.mp hi) (hka.trans hab)).ne
    simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  · by_cases hbk : b ≤ k
    · refine le_of_eq ?_
      rw [← card_image_Iic_filter, ← card_image_Iic_filter]
      congr 2
      ext x
      simp only [Finset.mem_image, Finset.mem_Iic, mul_apply]
      constructor
      · rintro ⟨i, hik, rfl⟩
        refine ⟨Equiv.swap a b i, ?_, by simp⟩
        rw [Equiv.swap_apply_def]
        split_ifs <;> [exact hbk; exact hab.le.trans hbk; exact hik]
      · rintro ⟨i, hik, rfl⟩
        refine ⟨Equiv.swap a b i, ?_, rfl⟩
        rw [Equiv.swap_apply_def]
        split_ifs <;> [exact hbk; exact hab.le.trans hbk; exact hik]
    · have hkb : k < b := not_le.mp hbk
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      by_cases hia : i = a
      · subst hia
        simpa using hi.2.trans hu.le
      · have hib : i ≠ b := (lt_of_le_of_lt (Finset.mem_Iic.mp hi.1) hkb).ne
        simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi.2

private theorem card_Iic_filter_ge_mul_transposition_of_ne (w : Perm (Fin n))
    (j : Fin (n - 1)) {k : Fin n} (hk : k ≠ strand j) (m : Fin n) :
    ((Finset.Iic k).filter fun i ↦ m ≤ (w * transposition j) i).card =
      ((Finset.Iic k).filter fun i ↦ m ≤ w i).card := by
  rw [← card_image_Iic_filter, ← card_image_Iic_filter]
  congr 2
  ext x
  simp only [Finset.mem_image, Finset.mem_Iic, mul_apply]
  have hmem : ∀ i : Fin n, transposition j i ≤ k ↔ i ≤ k := fun i ↦ by
    rw [Fin.le_def, Fin.le_def, val_transposition_apply]
    have hkj : (k : ℕ) ≠ j.val := fun h ↦ hk (Fin.ext (by simpa using h))
    split_ifs <;> omega
  have hinv : ∀ i : Fin n, transposition j (transposition j i) = i := fun i ↦ by
    rw [transposition_eq_swap, Equiv.swap_apply_self]
  constructor
  · rintro ⟨i, hik, rfl⟩
    exact ⟨transposition j i, (hmem i).mpr hik, rfl⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨transposition j i, (hmem i).mpr hik, by rw [hinv]⟩

private theorem card_Iic_filter_eq_Iio_add (w : Perm (Fin n)) (a m : Fin n) :
    ((Finset.Iic a).filter fun i ↦ m ≤ w i).card =
      ((Finset.Iio a).filter fun i ↦ m ≤ w i).card + if m ≤ w a then 1 else 0 := by
  have hIic : Finset.Iic a = insert a (Finset.Iio a) := by
    ext x; simp [le_iff_eq_or_lt]
  rw [hIic, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

private theorem card_Iic_strandSucc_filter_eq (w : Perm (Fin n)) (j : Fin (n - 1)) (m : Fin n) :
    ((Finset.Iic (strandSucc j)).filter fun i ↦ m ≤ w i).card =
      ((Finset.Iio (strand j)).filter fun i ↦ m ≤ w i).card +
        (if m ≤ w (strand j) then 1 else 0) + (if m ≤ w (strandSucc j) then 1 else 0) := by
  have hIic : Finset.Iic (strandSucc j) = insert (strandSucc j) (Finset.Iic (strand j)) := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, val_strand,
      val_strandSucc]
    omega
  rw [hIic, Finset.filter_insert, ← card_Iic_filter_eq_Iio_add]
  have hnotmem : strandSucc j ∉ (Finset.Iic (strand j)).filter fun i ↦ m ≤ w i := by
    simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, val_strand, val_strandSucc, not_and]
    intro h; omega
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnotmem]
  · rw [add_zero]

private theorem bruhatLE_of_forall_card_Iic_filter_ge :
    ∀ d : ℕ, ∀ u v : Perm (Fin n),
      (TauCeti.permCoxeterSystem n).length v = d →
      (∀ k m : Fin n,
        ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
          ((Finset.Iic k).filter fun i ↦ m ≤ v i).card) →
      (TauCeti.permCoxeterSystem n).BruhatLE u v := by
  intro d
  induction d with
  | zero =>
    intro u v hv hle
    obtain rfl : v = 1 := (TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp hv
    have hui : ∀ i : Fin n, u i ≤ i := by
      intro i
      by_contra hgt
      push Not at hgt
      have h1 := hle i (u i)
      have hpos : 0 < ((Finset.Iic i).filter fun x ↦ u i ≤ u x).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, le_rfl⟩⟩
      have hzero : ((Finset.Iic i).filter fun x ↦ u i ≤ (1 : Perm (Fin n)) x).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        exact not_le.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hgt)
      omega
    have hsum : ∑ i : Fin n, (u i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
      Fintype.sum_equiv u _ _ fun _ ↦ rfl
    have heq : ∀ i : Fin n, u i = i := fun i ↦ by
      have hle' : ∀ x ∈ (Finset.univ : Finset (Fin n)), (u x : ℕ) ≤ (x : ℕ) := fun x _ ↦ hui x
      exact Fin.ext ((Finset.sum_eq_sum_iff_of_le hle').mp hsum i (Finset.mem_univ i))
    have hu1 : u = 1 := Equiv.ext heq
    rw [hu1]
  | succ d ih =>
    intro u v hv hle
    have hv1 : v ≠ 1 := fun h ↦ by simp [h] at hv
    obtain ⟨j, hj⟩ := (TauCeti.permCoxeterSystem n).exists_rightDescent_of_ne_one hv1
    have hlen_vs : (TauCeti.permCoxeterSystem n).length (v * transposition j) = d := by
      have h1 := (TauCeti.permCoxeterSystem n).isRightDescent_iff.mp hj
      rw [permCoxeterSystem_simple] at h1
      omega
    have hstep_v : (TauCeti.permCoxeterSystem n).BruhatStep (v * transposition j) v := by
      simpa only [permCoxeterSystem_simple] using
        (TauCeti.permCoxeterSystem n).bruhatStep_mul_simple_of_isRightDescent j hj
    have hIio : ∀ m : Fin n,
        ((Finset.Iio (strand j)).filter fun i ↦ m ≤ u i).card ≤
          ((Finset.Iio (strand j)).filter fun i ↦ m ≤ v i).card := by
      intro m
      by_cases hj0 : j.val = 0
      · have hemp : Finset.Iio (strand j) = ∅ := by
          ext x
          simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def,
            val_strand]
          omega
        simp [hemp]
      · let a' : Fin n := ⟨j.val - 1, by omega⟩
        have hIio_eq : Finset.Iio (strand j) = Finset.Iic a' := by
          ext x
          simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, val_strand, a']
          omega
        rw [hIio_eq]
        exact hle a' m
    have hIio_eq_swap : ∀ w : Perm (Fin n), ∀ m : Fin n,
        ((Finset.Iio (strand j)).filter fun i ↦ m ≤ (w * transposition j) i).card =
          ((Finset.Iio (strand j)).filter fun i ↦ m ≤ w i).card := by
      intro w m
      refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
      have h1 : i ≠ strand j := (Finset.mem_Iio.mp hi).ne
      have h2 : i ≠ strandSucc j := by
        have hlt := Finset.mem_Iio.mp hi
        rw [Fin.lt_def, val_strand] at hlt
        exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rcases (u.injective.ne (strand_ne_strandSucc j)).lt_or_gt with hu_asc | hu_desc
    · have hle' : ∀ k m : Fin n,
          ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
            ((Finset.Iic k).filter fun i ↦ m ≤ (v * transposition j) i).card := by
        intro k m
        by_cases hk : k = strand j
        · subst hk
          rw [card_Iic_filter_eq_Iio_add u, card_Iic_filter_eq_Iio_add (v * transposition j),
            hIio_eq_swap v m, mul_apply, transposition_apply_strand]
          have h1 := hIio m
          have h3 := hle (strandSucc j) m
          rw [card_Iic_strandSucc_filter_eq u j m, card_Iic_strandSucc_filter_eq v j m] at h3
          split_ifs at h3 ⊢ <;> omega
        · rw [card_Iic_filter_ge_mul_transposition_of_ne v j hk m]
          exact hle k m
      exact (ih u (v * transposition j) hlen_vs hle').tail hstep_v
    · have hle' : ∀ k m : Fin n,
          ((Finset.Iic k).filter fun i ↦ m ≤ (u * transposition j) i).card ≤
            ((Finset.Iic k).filter fun i ↦ m ≤ (v * transposition j) i).card := by
        intro k m
        by_cases hk : k = strand j
        · subst hk
          rw [card_Iic_filter_eq_Iio_add (u * transposition j),
            card_Iic_filter_eq_Iio_add (v * transposition j),
            hIio_eq_swap u m, hIio_eq_swap v m, mul_apply, mul_apply, transposition_apply_strand]
          have h1 := hIio m
          have h3 := hle (strandSucc j) m
          rw [card_Iic_strandSucc_filter_eq u j m, card_Iic_strandSucc_filter_eq v j m] at h3
          split_ifs at h3 ⊢ <;> omega
        · rw [card_Iic_filter_ge_mul_transposition_of_ne u j hk m,
            card_Iic_filter_ge_mul_transposition_of_ne v j hk m]
          exact hle k m
      have hih := ih (u * transposition j) (v * transposition j) hlen_vs hle'
      have hnot_desc : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent (v * transposition j) j := by
        simpa only [permCoxeterSystem_simple] using
          (TauCeti.permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hlift := hih.mul_simple_of_not_isRightDescent j hnot_desc
      simpa only [permCoxeterSystem_simple, mul_transposition_mul_self] using hlift

/-- **Ehresmann–Björner–Brenti tableau criterion (upper threshold-count form)**: `u ≤ v` in strong
Bruhat order if and only if for all `k, m : Fin n`, `|{i ≤ k | m ≤ u i}| ≤ |{i ≤ k | m ≤ v i}|`. -/
theorem bruhatLE_iff_forall_card_Iic_filter_ge (u v : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE u v ↔
      ∀ k m : Fin n,
        ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
          ((Finset.Iic k).filter fun i ↦ m ≤ v i).card := by
  constructor
  · intro huv
    rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at huv
    induction huv with
    | refl => intro k m; exact le_rfl
    | tail _ hstep ih =>
      intro k m
      exact (ih k m).trans (card_Iic_filter_ge_le_of_bruhatStep hstep k m)
  · exact bruhatLE_of_forall_card_Iic_filter_ge _ u v rfl

/-- **Ehresmann–Björner–Brenti tableau criterion (prefix-tableau form)**: `u ≤ v` in strong Bruhat
order if and only if `PrefixTableauLE u v`. -/
theorem bruhatLE_iff_prefixTableauLE (u v : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE u v ↔ PrefixTableauLE u v := by
  rw [bruhatLE_iff_forall_card_Iic_filter_ge, prefixTableauLE_iff_forall_card_Iic_filter_ge]

/-- **Ehresmann–Björner–Brenti tableau criterion (lower threshold-count form)**: `u ≤ v` in strong
Bruhat order if and only if for all `k, m : Fin n`, `|{i ≤ k | v i ≤ m}| ≤ |{i ≤ k | u i ≤ m}|`. -/
theorem bruhatLE_iff_forall_card_Iic_filter_le (u v : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).BruhatLE u v ↔
      ∀ k m : Fin n,
        ((Finset.Iic k).filter fun i ↦ v i ≤ m).card ≤
          ((Finset.Iic k).filter fun i ↦ u i ≤ m).card := by
  rw [bruhatLE_iff_prefixTableauLE, prefixTableauLE_iff_forall_card_Iic_filter_le]

/-- **Ehresmann–Björner–Brenti tableau criterion (`List.TFAE` form)**: the four characterizations
of strong Bruhat order on `Equiv.Perm (Fin n)` are pairwise equivalent. -/
theorem bruhatLE_tfae (u v : Perm (Fin n)) :
    List.TFAE
      [ (TauCeti.permCoxeterSystem n).BruhatLE u v,
        PrefixTableauLE u v,
        ∀ k m : Fin n,
          ((Finset.Iic k).filter fun i ↦ m ≤ u i).card ≤
            ((Finset.Iic k).filter fun i ↦ m ≤ v i).card,
        ∀ k m : Fin n,
          ((Finset.Iic k).filter fun i ↦ v i ≤ m).card ≤
            ((Finset.Iic k).filter fun i ↦ u i ≤ m).card ] := by
  tfae_have 1 ↔ 2 := bruhatLE_iff_prefixTableauLE u v
  tfae_have 1 ↔ 3 := bruhatLE_iff_forall_card_Iic_filter_ge u v
  tfae_have 1 ↔ 4 := bruhatLE_iff_forall_card_Iic_filter_le u v
  tfae_finish

/-- Computable decidability of the strong Bruhat order on `Equiv.Perm (Fin n)` via the
Ehresmann–Björner–Brenti tableau criterion. -/
instance decidableRelBruhatLE (n : ℕ) :
    DecidableRel (TauCeti.permCoxeterSystem n).BruhatLE :=
  fun u v ↦ decidable_of_iff _ (bruhatLE_iff_forall_card_Iic_filter_ge u v).symm

end Equiv.Perm

end TableauCriterion

/-! ### Length-Two Open Bruhat Interval Diamond Theorem -/

section BruhatDiamond

namespace Equiv.Perm

private theorem simple_mul_bruhatLE_of_isLeftDescent
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {x : W} {i : B}
    (hx : cs.IsLeftDescent x i) : cs.BruhatLE (cs.simple i * x) x := by
  have hlen := cs.isLeftDescent_iff.mp hx
  simpa only [cs.simple_mul_simple_cancel_left] using
    (cs.bruhatStep_simple_mul i (w := cs.simple i * x) (by
      rw [cs.simple_mul_simple_cancel_left]; omega)).bruhatLE

private theorem card_openBruhatInterval_eq_two_aux
    {B W : Type*} [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [DecidableRel cs.BruhatLE] :
    ∀ k : ℕ, ∀ u v : W,
      cs.length v = k → cs.BruhatLE u v → cs.length v = cs.length u + 2 →
      (Finset.univ.filter fun z ↦
        cs.BruhatLE u z ∧ u ≠ z ∧ cs.BruhatLE z v ∧ z ≠ v).card = 2 := by
  let I : W → W → Finset W := fun a b ↦
    Finset.univ.filter fun z ↦ cs.BruhatLE a z ∧ a ≠ z ∧ cs.BruhatLE z b ∧ z ≠ b
  intro k
  induction k with
  | zero => intro u v hv _ hlen; omega
  | succ k ih =>
    intro u v hv huv hlen
    change (I u v).card = 2
    have hv1 : v ≠ 1 := fun h ↦ by simp [h] at hv
    obtain ⟨i, hvi⟩ := cs.exists_leftDescent_of_ne_one hv1
    have hsv_len : cs.length (cs.simple i * v) = k := by
      have := cs.isLeftDescent_iff.mp hvi; omega
    have hsv_not_desc : ¬ cs.IsLeftDescent (cs.simple i * v) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hvi
    have hsv_le := simple_mul_bruhatLE_of_isLeftDescent cs hvi
    have hmem_len : ∀ {a b z : W},
        cs.length b = cs.length a + 2 → z ∈ I a b → cs.length z = cs.length a + 1 := by
      intro a b z hab hz
      rw [Finset.mem_filter] at hz
      have h1 := hz.2.1.length_lt_of_ne hz.2.2.1
      have h2 := hz.2.2.2.1.length_lt_of_ne hz.2.2.2.2
      omega
    have hdesc_of_ne : ∀ {z : W}, z ∈ I u v → z ≠ cs.simple i * v → cs.IsLeftDescent z i := by
      intro z hz hne
      by_contra hnot
      have hzl := hmem_len hlen hz
      rw [Finset.mem_filter] at hz
      have hlt := (hz.2.2.2.1.bruhatLE_simple_mul hnot).length_lt_of_ne hne
      omega
    by_cases hui : cs.IsLeftDescent u i
    · have hsu_len : cs.length (cs.simple i * u) + 1 = cs.length u := cs.isLeftDescent_iff.mp hui
      have hsu_not_desc : ¬ cs.IsLeftDescent (cs.simple i * u) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hui
      have hsu_le_u := simple_mul_bruhatLE_of_isLeftDescent cs hui
      have hsu_sv := huv.simple_mul_simple_mul_of_isLeftDescent hui
      have hlen_s : cs.length (cs.simple i * v) = cs.length (cs.simple i * u) + 2 := by omega
      have hih : (I (cs.simple i * u) (cs.simple i * v)).card = 2 :=
        ih (cs.simple i * u) (cs.simple i * v) hsv_len hsu_sv hlen_s
      have hfwd : ∀ w ∈ I (cs.simple i * u) (cs.simple i * v), w ≠ u → cs.simple i * w ∈ I u v := by
        intro w hw hwu
        have hwl := hmem_len hlen_s hw
        rw [Finset.mem_filter] at hw
        have hwnot : ¬ cs.IsLeftDescent w i := by
          intro hwd
          have hswl := cs.isLeftDescent_iff.mp hwd
          have hle := hw.2.1.bruhatLE_simple_mul hsu_not_desc
          have hne : cs.simple i * u ≠ cs.simple i * w := fun heq ↦ hwu (mul_left_cancel heq).symm
          have hlt := hle.length_lt_of_ne hne
          omega
        have hswl := cs.not_isLeftDescent_iff.mp hwnot
        have hu_sw : cs.BruhatLE u (cs.simple i * w) := by
          simpa only [cs.simple_mul_simple_cancel_left] using
            hw.2.1.simple_mul_of_not_isLeftDescent i hwnot
        have hsw_v : cs.BruhatLE (cs.simple i * w) v := by
          simpa only [cs.simple_mul_simple_cancel_left] using
            hw.2.2.2.1.simple_mul_of_not_isLeftDescent i hsv_not_desc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sw,
          fun h ↦ by rw [← h] at hswl; omega, hsw_v, fun h ↦ by rw [h] at hswl; omega⟩
      have hbwd : ∀ z ∈ I u v, z ≠ cs.simple i * v →
          cs.simple i * z ∈ I (cs.simple i * u) (cs.simple i * v) ∧ cs.simple i * z ≠ u := by
        intro z hz hzv
        have hzd := hdesc_of_ne hz hzv
        have hzl := hmem_len hlen hz
        have hszl := cs.isLeftDescent_iff.mp hzd
        rw [Finset.mem_filter] at hz
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hz.2.1.simple_mul_simple_mul_of_isLeftDescent hui,
          fun h ↦ by rw [← h] at hszl; omega,
          hz.2.2.2.1.simple_mul_simple_mul_of_isLeftDescent hzd,
          fun h ↦ by rw [h] at hszl; omega⟩, fun h ↦ ?_⟩
        have : z = cs.simple i * u := by
          simpa only [cs.simple_mul_simple_cancel_left] using congrArg (cs.simple i * ·) h
        rw [this] at hzl; omega
      by_cases hu_sv : cs.BruhatLE u (cs.simple i * v)
      · have hu_mem : u ∈ I (cs.simple i * u) (cs.simple i * v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu_le_u,
            fun h ↦ by rw [h] at hsu_len; omega, hu_sv, fun h ↦ by rw [← h] at hsv_len; omega⟩
        have hsv_mem : cs.simple i * v ∈ I u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sv,
            fun h ↦ by rw [← h] at hsv_len; omega, hsv_le, fun h ↦ by rw [h] at hsv_len; omega⟩
        have himg : (I u v).erase (cs.simple i * v) =
            ((I (cs.simple i * u) (cs.simple i * v)).erase u).image (cs.simple i * ·) := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hne, hz⟩
            obtain ⟨hsz, hszu⟩ := hbwd z hz hne
            exact ⟨cs.simple i * z, ⟨hszu, hsz⟩, cs.simple_mul_simple_cancel_left i⟩
          · rintro ⟨w, ⟨hwu, hw⟩, rfl⟩
            refine ⟨fun h ↦ ?_, hfwd w hw hwu⟩
            have hwl := hmem_len hlen_s hw
            rw [mul_left_cancel h] at hwl; omega
        have hcard_erase : ((I u v).erase (cs.simple i * v)).card = 1 := by
          rw [himg, Finset.card_image_of_injective _ (mul_right_injective (cs.simple i)),
            Finset.card_erase_of_mem hu_mem, hih]
        rw [← Finset.card_erase_add_one hsv_mem, hcard_erase]
      · have himg : I u v = (I (cs.simple i * u) (cs.simple i * v)).image (cs.simple i * ·) := by
          ext z
          simp only [Finset.mem_image]
          constructor
          · intro hz
            have hne : z ≠ cs.simple i * v := fun h ↦ hu_sv (h ▸ (Finset.mem_filter.mp hz).2.1)
            exact ⟨cs.simple i * z, (hbwd z hz hne).1, cs.simple_mul_simple_cancel_left i⟩
          · rintro ⟨w, hw, rfl⟩
            have hwu : w ≠ u := fun h ↦ hu_sv (h ▸ (Finset.mem_filter.mp hw).2.2.2.1)
            exact hfwd w hw hwu
        rw [himg, Finset.card_image_of_injective _ (mul_right_injective (cs.simple i)), hih]
    · have hsu_len : cs.length (cs.simple i * u) = cs.length u + 1 :=
        cs.not_isLeftDescent_iff.mp hui
      have hset : I u v = {cs.simple i * u, cs.simple i * v} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzv : z = cs.simple i * v
          · exact Or.inr hzv
          · left
            have hzd := hdesc_of_ne hz hzv
            have hzl := hmem_len hlen hz
            have hszl : cs.length (cs.simple i * z) + 1 = cs.length z := cs.isLeftDescent_iff.mp hzd
            have hle := (Finset.mem_filter.mp hz).2.1.bruhatLE_simple_mul hui
            have heq : u = cs.simple i * z := by
              by_contra hne
              have := hle.length_lt_of_ne hne
              omega
            have := congrArg (cs.simple i * ·) heq
            simpa only [cs.simple_mul_simple_cancel_left] using this.symm
        · rintro (rfl | rfl)
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _,
              (cs.bruhatStep_simple_mul i (by omega)).bruhatLE,
              fun h ↦ by rw [← h] at hsu_len; omega,
              huv.simple_mul_of_isLeftDescent i hvi,
              fun h ↦ by rw [h] at hsu_len; omega⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _,
              huv.bruhatLE_simple_mul hui,
              fun h ↦ by rw [← h] at hsv_len; omega,
              hsv_le,
              fun h ↦ by rw [h] at hsv_len; omega⟩
      have hne : cs.simple i * u ≠ cs.simple i * v := fun h ↦ by
        have : u = v := mul_left_cancel h
        rw [this] at hlen
        omega
      rw [hset, Finset.card_pair hne]

variable {n : ℕ}

/-- **Length-two open Bruhat interval diamond theorem**: if `u ≤ v` and `ℓ(v) = ℓ(u) + 2`, then
the open strong Bruhat interval `{z | u < z < v}` has cardinality `2`. -/
theorem card_openBruhatInterval_eq_two {u v : Perm (Fin n)}
    (huv : (TauCeti.permCoxeterSystem n).BruhatLE u v)
    (hlen : (TauCeti.permCoxeterSystem n).length v = (TauCeti.permCoxeterSystem n).length u + 2) :
    (Finset.univ.filter fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧ u ≠ z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v ∧ z ≠ v).card = 2 :=
  card_openBruhatInterval_eq_two_aux (TauCeti.permCoxeterSystem n) _ u v rfl huv hlen

/-- For any `u, v : Equiv.Perm (Fin n)` with `ℓ(v) = ℓ(u) + 2`, the open strong Bruhat interval
`{z | u < z < v}` has cardinality at most `2`. -/
theorem card_openBruhatInterval_le_two {u v : Perm (Fin n)}
    (hlen : (TauCeti.permCoxeterSystem n).length v = (TauCeti.permCoxeterSystem n).length u + 2) :
    (Finset.univ.filter fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧ u ≠ z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v ∧ z ≠ v).card ≤ 2 := by
  by_cases huv : (TauCeti.permCoxeterSystem n).BruhatLE u v
  · exact (card_openBruhatInterval_eq_two huv hlen).le
  · have hemp : (Finset.univ.filter fun z ↦
        (TauCeti.permCoxeterSystem n).BruhatLE u z ∧ u ≠ z ∧
        (TauCeti.permCoxeterSystem n).BruhatLE z v ∧ z ≠ v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ h
      exact huv (h.1.trans h.2.2.1)
    simp [hemp]

end Equiv.Perm

end BruhatDiamond

/-! ### Closed Bruhat Interval Alternating-Sign Vanishing -/

section AlternatingSignVanishing

namespace Equiv.Perm

private theorem sum_neg_one_pow_length_closedBruhatInterval_aux
    {B W : Type*} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [DecidableRel cs.BruhatLE] :
    ∀ k : ℕ, ∀ u v : W,
      cs.length v = k → cs.BruhatLE u v → u ≠ v →
      ∑ z ∈ Finset.univ.filter (fun z ↦ cs.BruhatLE u z ∧ cs.BruhatLE z v),
        (-1 : ℤ) ^ cs.length z = 0 := by
  classical
  let Icc : W → W → Finset W := fun a b ↦
    Finset.univ.filter fun z ↦ cs.BruhatLE a z ∧ cs.BruhatLE z b
  have hcase1 : ∀ {a b : W} {i : B},
      cs.IsLeftDescent b i → ¬ cs.IsLeftDescent a i →
      ∑ z ∈ Icc a b, (-1 : ℤ) ^ cs.length z = 0 := by
    intro a b i hbi hai
    have hclosed : ∀ z ∈ Icc a b, cs.simple i * z ∈ Icc a b := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hzi : cs.IsLeftDescent z i
      · exact ⟨hz.2.1.bruhatLE_simple_mul hai,
          (simple_mul_bruhatLE_of_isLeftDescent cs hzi).trans hz.2.2⟩
      · have hszl := cs.not_isLeftDescent_iff.mp hzi
        exact ⟨hz.2.1.trans (cs.bruhatStep_simple_mul i (by omega)).bruhatLE,
          hz.2.2.simple_mul_of_isLeftDescent i hbi⟩
    have hflip : ∀ z : W, (-1 : ℤ) ^ cs.length (cs.simple i * z) = -((-1 : ℤ) ^ cs.length z) := by
      intro z
      rcases cs.length_simple_mul z i with h | h
      · rw [h, pow_succ]; ring
      · rw [← h, pow_succ]; ring
    have hS : (∑ z ∈ Icc a b, (-1 : ℤ) ^ cs.length z) =
        -(∑ z ∈ Icc a b, (-1 : ℤ) ^ cs.length z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun z _ ↦ cs.simple i * z) (fun z hz ↦ hclosed z hz)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun z hz ↦ ⟨cs.simple i * z, hclosed z hz, cs.simple_mul_simple_cancel_left i⟩)
        (fun z _ ↦ by rw [hflip z, neg_neg])
    omega
  intro k
  induction k with
  | zero =>
    intro u v hv huv hne
    obtain rfl : v = 1 := cs.length_eq_zero_iff.mp hv
    exact absurd (cs.bruhatLE_one_iff.mp huv) hne
  | succ k ih =>
    intro u v hv huv hne
    change ∑ z ∈ Icc u v, (-1 : ℤ) ^ cs.length z = 0
    have hv1 : v ≠ 1 := fun h ↦ by simp [h] at hv
    obtain ⟨i, hvi⟩ := cs.exists_leftDescent_of_ne_one hv1
    by_cases hui : cs.IsLeftDescent u i
    · have hsv_len : cs.length (cs.simple i * v) = k := by
        have := cs.isLeftDescent_iff.mp hvi; omega
      have hsu_len := cs.isLeftDescent_iff.mp hui
      have hsu_not_desc := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hui
      have hsu_le_u := simple_mul_bruhatLE_of_isLeftDescent cs hui
      have hsv_le_v := simple_mul_bruhatLE_of_isLeftDescent cs hvi
      have hsub1 : Icc u v ⊆ Icc (cs.simple i * u) v := fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, hsu_le_u.trans hz.2.1, hz.2.2⟩
      have hsub2 : Icc u (cs.simple i * v) ⊆ Icc (cs.simple i * u) (cs.simple i * v) := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, hsu_le_u.trans hz.2.1, hz.2.2⟩
      have hsdiff : Icc (cs.simple i * u) v \ Icc u v =
          Icc (cs.simple i * u) (cs.simple i * v) \ Icc u (cs.simple i * v) := by
        ext z
        simp only [Icc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        constructor
        · rintro ⟨⟨hsu_z, hz_v⟩, hnot⟩
          have hnot_u : ¬ cs.BruhatLE u z := fun hu_z ↦ hnot hu_z hz_v
          have hz_not_desc : ¬ cs.IsLeftDescent z i := fun hzi ↦
            hnot_u (by
              simpa only [cs.simple_mul_simple_cancel_left] using
                hsu_z.simple_mul_of_isLeftDescent i hzi)
          exact ⟨⟨hsu_z, hz_v.bruhatLE_simple_mul hz_not_desc⟩, fun hu_z _ ↦ hnot_u hu_z⟩
        · rintro ⟨⟨hsu_z, hz_sv⟩, hnot⟩
          exact ⟨⟨hsu_z, hz_sv.trans hsv_le_v⟩, fun hu_z _ ↦ hnot hu_z hz_sv⟩
      let f : W → ℤ := fun z ↦ (-1 : ℤ) ^ cs.length z
      have hB : ∑ z ∈ Icc (cs.simple i * u) v, f z = 0 := hcase1 hvi hsu_not_desc
      have hD : ∑ z ∈ Icc (cs.simple i * u) (cs.simple i * v), f z = 0 :=
        ih (cs.simple i * u) (cs.simple i * v) hsv_len
          (huv.simple_mul_simple_mul_of_isLeftDescent hui) (fun h ↦ hne (mul_left_cancel h))
      have hC : ∑ z ∈ Icc u (cs.simple i * v), f z = 0 := by
        by_cases hu_sv : cs.BruhatLE u (cs.simple i * v)
        · have hne' : u ≠ cs.simple i * v := fun h ↦ by
            have hvu : v = cs.simple i * u := by
              simpa only [cs.simple_mul_simple_cancel_left] using
                (congrArg (cs.simple i * ·) h).symm
            have hle := huv.length_le; rw [hvu] at hle; omega
          exact ih u (cs.simple i * v) hsv_len hu_sv hne'
        · have hemp : Icc u (cs.simple i * v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro z _ h
            exact hu_sv (h.1.trans h.2)
          simp [hemp]
      have h1 := Finset.sum_sdiff hsub1 (f := f)
      have h2 := Finset.sum_sdiff hsub2 (f := f)
      rw [hsdiff] at h1
      linarith
    · exact hcase1 hvi hui

variable {n : ℕ}

/-- **Closed Bruhat interval alternating-sign vanishing**: for `u < v` in strong Bruhat order,
the alternating sum `∑ z ∈ [u, v], (-1) ^ ℓ(z)` vanishes. -/
theorem sum_neg_one_pow_length_closedBruhatInterval_eq_zero {u v : Perm (Fin n)}
    (huv : (TauCeti.permCoxeterSystem n).BruhatLE u v) (hne : u ≠ v) :
    ∑ z ∈ Finset.univ.filter (fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v),
      (-1 : ℤ) ^ (TauCeti.permCoxeterSystem n).length z = 0 :=
  sum_neg_one_pow_length_closedBruhatInterval_aux (TauCeti.permCoxeterSystem n) _ u v rfl huv hne

/-- Every nontrivial closed strong Bruhat interval `[u, v]` (`u < v`) contains equally many
even-length and odd-length permutations. -/
theorem card_even_length_closedBruhatInterval_eq_card_odd {u v : Perm (Fin n)}
    (huv : (TauCeti.permCoxeterSystem n).BruhatLE u v) (hne : u ≠ v) :
    ((Finset.univ.filter fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v).filter
        fun z ↦ Even ((TauCeti.permCoxeterSystem n).length z)).card =
    ((Finset.univ.filter fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v).filter
        fun z ↦ ¬ Even ((TauCeti.permCoxeterSystem n).length z)).card := by
  set I := Finset.univ.filter fun z ↦
    (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
    (TauCeti.permCoxeterSystem n).BruhatLE z v
  have hsum := sum_neg_one_pow_length_closedBruhatInterval_eq_zero huv hne
  have hrew : ∑ z ∈ I, (-1 : ℤ) ^ (TauCeti.permCoxeterSystem n).length z =
      ∑ z ∈ I, if Even ((TauCeti.permCoxeterSystem n).length z) then (1 : ℤ) else -1 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with he
    · exact he.neg_one_pow
    · exact (Nat.not_even_iff_odd.mp he).neg_one_pow
  rw [hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_neg_one] at hsum
  omega

/-- For any `u ≤ v` in strong Bruhat order, the alternating sum over `[u, v]` equals
`(-1) ^ ℓ(u)` when `u = v` and `0` when `u ≠ v`. -/
theorem sum_neg_one_pow_length_closedBruhatInterval {u v : Perm (Fin n)}
    (huv : (TauCeti.permCoxeterSystem n).BruhatLE u v) :
    ∑ z ∈ Finset.univ.filter (fun z ↦
      (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
      (TauCeti.permCoxeterSystem n).BruhatLE z v),
      (-1 : ℤ) ^ (TauCeti.permCoxeterSystem n).length z =
      if u = v then (-1 : ℤ) ^ (TauCeti.permCoxeterSystem n).length u else 0 := by
  split_ifs with h
  · subst h
    have hsing : (Finset.univ.filter fun z ↦
        (TauCeti.permCoxeterSystem n).BruhatLE u z ∧
        (TauCeti.permCoxeterSystem n).BruhatLE z u) = {u} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.antisymm h1, fun hz ↦ hz ▸ ⟨by rfl, by rfl⟩⟩
    rw [hsing, Finset.sum_singleton]
  · exact sum_neg_one_pow_length_closedBruhatInterval_eq_zero huv h

end Equiv.Perm

end AlternatingSignVanishing

/-! ### Concrete `[Nontrivial]` Witnesses on `Fin 3` and `Fin 4` -/

section ConcreteWitnesses

namespace Equiv.Perm

/-- The transposition `(0 2)` in `Equiv.Perm (Fin 3)` is a Coxeter reflection. -/
theorem isReflection_swap_zero_two_fin_three :
    (TauCeti.permCoxeterSystem 3).IsReflection (Equiv.swap (0 : Fin 3) 2) :=
  isReflection_permCoxeterSystem_swap (by decide)

/-- The `3`-cycle `finRotate 3` is not a Coxeter reflection (non-tautology witness). -/
theorem not_isReflection_finRotate_three :
    ¬ (TauCeti.permCoxeterSystem 3).IsReflection (finRotate 3) := by
  rw [isReflection_permCoxeterSystem_iff]
  rintro ⟨i, j, _, heq⟩
  have hsq : finRotate 3 * finRotate 3 = Equiv.swap i j * Equiv.swap i j := by rw [heq]
  rw [Equiv.swap_mul_self] at hsq
  exact absurd (congrArg (fun f : Perm (Fin 3) ↦ f 0) hsq) (by decide)

/-- The `3`-cycle `finRotate 3` has normalized Coxeter length `2 / 3`. -/
theorem normalizedCoxeterLength_finRotate_three :
    normalizedCoxeterLength (finRotate 3) = 2 / 3 := by
  simpa using normalizedCoxeterLength_finRotate (n := 3) (by omega)

/-- In `Equiv.Perm (Fin 3)`, `(0 1)` lies below `finRotate 3` in strong Bruhat order. -/
theorem bruhatLE_swap_zero_one_finRotate_three :
    (TauCeti.permCoxeterSystem 3).BruhatLE (Equiv.swap (0 : Fin 3) 1) (finRotate 3) := by
  decide

/-- In `Equiv.Perm (Fin 3)`, `(0 1)` and `(1 2)` are incomparable in strong Bruhat order. -/
theorem not_bruhatLE_swap_zero_one_swap_one_two_fin_three :
    ¬ (TauCeti.permCoxeterSystem 3).BruhatLE
        (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) := by
  decide

/-- Active witness of the diamond theorem on `Fin 3`: the open Bruhat interval `(1, finRotate 3)`
has cardinality `2`. -/
theorem card_openBruhatInterval_one_finRotate_three :
    (Finset.univ.filter fun z : Perm (Fin 3) ↦
      (TauCeti.permCoxeterSystem 3).BruhatLE 1 z ∧ (1 : Perm (Fin 3)) ≠ z ∧
      (TauCeti.permCoxeterSystem 3).BruhatLE z (finRotate 3) ∧ z ≠ finRotate 3).card = 2 :=
  card_openBruhatInterval_eq_two ((TauCeti.permCoxeterSystem 3).one_bruhatLE _)
    (by rw [permCoxeterSystem_length_finRotate, CoxeterSystem.length_one])

end Equiv.Perm

namespace Finset

/-- Non-vacuity witness for Gale dominance on `Fin 4`: `{0, 2} ≤_Gale {1, 3}`. -/
theorem galeLE_witness_fin_four :
    ({(0 : Fin 4), 2} : Finset (Fin 4)).GaleLE ({(1 : Fin 4), 3} : Finset (Fin 4)) := by
  rw [galeLE_iff_forall_card_filter_ge (by decide)]
  decide

/-- Non-totality witness for Gale dominance on `Fin 4`: `{0, 3}` is not below `{1, 2}`. -/
theorem not_galeLE_witness_fin_four :
    ¬ ({(0 : Fin 4), 3} : Finset (Fin 4)).GaleLE ({(1 : Fin 4), 2} : Finset (Fin 4)) := by
  rw [galeLE_iff_forall_card_filter_ge (by decide)]
  decide

end Finset

end ConcreteWitnesses
