/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.Sidon

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import PaperLib.Combinatorics.Additive.Bohr

/-!
# Fourier Moment Bounds for Sidon Sets and Modular Sum Bases

This module applies discrete Fourier analysis on finite abelian groups (via
`PaperLib.Combinatorics.Additive.Bohr` and `PaperLib.Combinatorics.Additive.Sidon`) to derive
the second- and fourth-moment Cauchy–Schwarz inequality for finite Sidon sets and deduce the
non-existence of perfect modular sum bases modulo `n * (n + 1) / 2` for `n > 2`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Fourier second/fourth-moment inequality for Sidon sets**: separating the trivial character in
   Parseval's identity and the fourth-moment energy identity from
   `PaperLib.Combinatorics.Additive.Bohr`, applying Cauchy–Schwarz over the `|G| - 1` nontrivial
   characters yields
   `(|G| * |A| - |A| ^ 2) ^ 2 ≤ (|G| - 1) * ((2 * |A| ^ 2 - |A|) * |G| - |A| ^ 4)`,
   which factors algebraically to recover Singer's bound `|A| * (|A| - 1) + 1 ≤ |G|`.
2. **Modular sum bases**: if `n` residues modulo `m` have all `n * (n + 1) / 2` unordered pairwise
   sums `f i + f j` (`i ≤ j`) pairwise distinct, then `f` is injective and its image is an additive
   Sidon set in `ZMod m`. For `m = n * (n + 1) / 2`, the Fourier moment inequality forces
   `(n - 1) * (n - 2) ≤ 0`, so no such family exists for `n > 2`, while explicit witnesses exist
   for `n = 1` and `n = 2`.

## Main results

* `PaperLib.AddChar.sq_sub_card_sq_le_mul_of_isAddSidon`: Cauchy–Schwarz inequality between the
  nontrivial second and fourth Fourier moments of an additive Sidon subset `A` of a finite abelian
  group `G`.
* `PaperLib.AddChar.card_mul_pred_add_one_le_card_of_isAddSidon_fourier`: Fourier-analytic
  derivation of `#A * (#A - 1) + 1 ≤ Fintype.card G` from the second/fourth-moment inequality.
* `PaperLib.ZMod.injective_of_pairwise_sums_distinct`,
  `PaperLib.ZMod.isAddSidon_image_of_pairwise_sums_distinct`: distinctness of unordered pairwise
  sums forces injectivity and the Sidon property.
* `PaperLib.ZMod.not_exists_distinct_pairwise_sums`,
  `PaperLib.ZMod.exists_distinct_pairwise_sums_two`,
  `PaperLib.ZMod.exists_distinct_pairwise_sums_iff`: non-existence of perfect modular sum bases
  modulo `n * (n + 1) / 2` for `2 < n`, witness at `n = 2`, and sharp `n = 2` characterization for
  `1 < n`.
* `PaperLib.Int.not_exists_distinct_remainder_sums`,
  `PaperLib.Int.exists_distinct_remainder_sums_iff`: integer congruence formulation modulo
  `n * (n + 1) / 2`.

## References

* P. Erdős and P. Turán, *On a Problem of Sidon in Additive Number Theory, and on some Related
  Problems*, Journal of the London Mathematical Society **16** (1941), 212–215,
  `doi:10.1112/jlms/s1-16.4.212`.
* L. Babai and V. T. Sós, *Sidon Sets in Groups and Induced Subgraphs of Cayley Graphs*, European
  Journal of Combinatorics **6** (1985), 101–114, `doi:10.1016/s0195-6698(85)80001-9`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
* A. Terras, *Fourier Analysis on Finite Groups and Applications*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511626265`.

## Tags

additive combinatorics, Sidon sets, modular sum bases, discrete Fourier analysis, Singer bound
-/

public section

open Finset
open scoped BigOperators Combinatorics.Additive

namespace PaperLib.AddChar

open _root_.AddChar

section FourierSidon

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Fourier second/fourth-moment inequality for Sidon sets**: for any additive Sidon subset `A`
of a finite abelian group `G`, applying Cauchy–Schwarz to `‖ψ.charSum A‖ ^ 2` over the nontrivial
characters `ψ ≠ 0` yields
`(|G| * |A| - |A| ^ 2) ^ 2 ≤ (|G| - 1) * ((2 * |A| ^ 2 - |A|) * |G| - |A| ^ 4)`. -/
theorem sq_sub_card_sq_le_mul_of_isAddSidon {A : Finset G} (hS : Set.IsAddSidon (A : Set G)) :
    ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) ^ 2 ≤
      ((Fintype.card G : ℝ) - 1) *
        ((2 * (#A : ℝ) ^ 2 - #A) * Fintype.card G - (#A : ℝ) ^ 4) := by
  classical
  let S : Finset (_root_.AddChar G ℂ) := univ.erase 0
  have hS_card : (#S : ℝ) = (Fintype.card G : ℝ) - 1 := by
    have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
    have hcard_S : #S = Fintype.card G - 1 := by
      simp [S, card_erase_of_mem, _root_.AddChar.card_eq]
    rw [hcard_S, Nat.cast_sub h1, Nat.cast_one]
  -- Step 1: Isolate the nontrivial second moment via Parseval's identity.
  have h2 : ∑ ψ ∈ S, ‖ψ.charSum A‖ ^ 2 = (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
    have htot := sum_norm_charSum_sq A
    rw [← sum_erase_add _ _ (mem_univ (0 : _root_.AddChar G ℂ)), zero_charSum,
      Complex.norm_natCast] at htot
    linarith
  -- Step 2: Isolate the nontrivial fourth moment using the Sidon energy identity.
  have hE_nat : E[A] + #A = 2 * #A ^ 2 :=
    Finset.addEnergy_add_card_eq_two_mul_card_sq_iff_isAddSidon.mpr hS
  have hE : (E[A] : ℝ) = 2 * (#A : ℝ) ^ 2 - #A := by
    have hcast : (E[A] : ℝ) + #A = 2 * (#A : ℝ) ^ 2 := by exact_mod_cast hE_nat
    linarith
  have h4 : ∑ ψ ∈ S, (‖ψ.charSum A‖ ^ 2) ^ 2 =
      (2 * (#A : ℝ) ^ 2 - #A) * Fintype.card G - (#A : ℝ) ^ 4 := by
    have htot := sum_norm_charSum_pow_four A
    rw [← sum_erase_add _ _ (mem_univ (0 : _root_.AddChar G ℂ)), zero_charSum,
      Complex.norm_natCast, hE] at htot
    have hpow : ∑ ψ ∈ S, (‖ψ.charSum A‖ ^ 2) ^ 2 = ∑ ψ ∈ S, ‖ψ.charSum A‖ ^ 4 :=
      sum_congr rfl fun ψ _ ↦ by ring
    rw [hpow]
    linarith
  -- Step 3: Apply Cauchy–Schwarz over the `|G| - 1` nontrivial characters.
  have hcs :=
    sq_sum_le_card_mul_sum_sq (s := S) (f := fun ψ : _root_.AddChar G ℂ ↦ ‖ψ.charSum A‖ ^ 2)
  rw [h2, hS_card, h4] at hcs
  exact hcs

/-- **Fourier-analytic Singer bound**: the Fourier second/fourth-moment inequality directly implies
`#A * (#A - 1) + 1 ≤ Fintype.card G` for every additive Sidon subset `A` of a finite abelian
group `G`. -/
theorem card_mul_pred_add_one_le_card_of_isAddSidon_fourier {A : Finset G}
    (hS : Set.IsAddSidon (A : Set G)) :
    #A * (#A - 1) + 1 ≤ Fintype.card G := by
  rcases lt_or_ge #A 2 with hlt | hge
  · have hsub : #A - 1 = 0 := by omega
    rw [hsub, mul_zero, zero_add]
    exact Fintype.card_pos
  · have hcs := sq_sub_card_sq_le_mul_of_isAddSidon hS
    have hfact :
        ((Fintype.card G : ℝ) - 1) *
            ((2 * (#A : ℝ) ^ 2 - #A) * Fintype.card G - (#A : ℝ) ^ 4) -
          ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) ^ 2 =
        (Fintype.card G : ℝ) * #A * ((#A : ℝ) - 1) *
          ((Fintype.card G : ℝ) - ((#A : ℝ) ^ 2 - #A + 1)) := by
      ring
    have hnonneg :
        0 ≤ (Fintype.card G : ℝ) * #A * ((#A : ℝ) - 1) *
          ((Fintype.card G : ℝ) - ((#A : ℝ) ^ 2 - #A + 1)) := by
      linarith [hcs, hfact]
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hApos : (0 : ℝ) < #A := by exact_mod_cast (show 0 < #A by omega)
    have hA1pos : (0 : ℝ) < (#A : ℝ) - 1 := by
      have : (2 : ℝ) ≤ #A := by exact_mod_cast hge
      linarith
    have hprod_pos : 0 < (Fintype.card G : ℝ) * #A * ((#A : ℝ) - 1) :=
      mul_pos (mul_pos hGpos hApos) hA1pos
    have hreal : (#A : ℝ) ^ 2 - #A + 1 ≤ Fintype.card G := by
      have : 0 ≤ (Fintype.card G : ℝ) - ((#A : ℝ) ^ 2 - #A + 1) :=
        nonneg_of_mul_nonneg_right hnonneg hprod_pos
      linarith
    have hcast : ((#A * (#A - 1) + 1 : ℕ) : ℝ) ≤ Fintype.card G := by
      have hsub : ((#A - 1 : ℕ) : ℝ) = (#A : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ #A by omega), Nat.cast_one]
      push_cast [hsub]
      linarith
    exact_mod_cast hcast

end FourierSidon

end PaperLib.AddChar

namespace PaperLib.ZMod

private lemma add_min_max_eq {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (f : α → M) (i j : α) : f (min i j) + f (max i j) = f i + f j := by
  rcases le_total i j with hij | hji
  · simp [min_eq_left hij, max_eq_right hij]
  · simp [min_eq_right hji, max_eq_left hji, add_comm]

/-- If `f : Fin n → ZMod m` has distinct unordered pairwise sums `f i + f j` (`i ≤ j`), then `f`
is injective. -/
theorem injective_of_pairwise_sums_distinct {n m : ℕ} {f : Fin n → ZMod m}
    (h : ∀ i j k l : Fin n, i ≤ j → k ≤ l → f i + f j = f k + f l → i = k ∧ j = l) :
    Function.Injective f := by
  intro i j hij
  rcases le_total i j with hle | hle
  · exact (h i i i j le_rfl hle (by rw [hij])).2
  · exact (h j i j j hle le_rfl (by rw [hij])).2

/-- If `f : Fin n → ZMod m` has distinct unordered pairwise sums `f i + f j` (`i ≤ j`), then its
image is an additive Sidon subset of `ZMod m`. -/
theorem isAddSidon_image_of_pairwise_sums_distinct {n m : ℕ} {f : Fin n → ZMod m}
    (h : ∀ i j k l : Fin n, i ≤ j → k ≤ l → f i + f j = f k + f l → i = k ∧ j = l) :
    Set.IsAddSidon ((Finset.univ.image f : Finset (ZMod m)) : Set (ZMod m)) := by
  intro a ha b hb c hc d hd habcd
  simp only [mem_coe, mem_image, mem_univ, true_and] at ha hb hc hd
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  rcases hc with ⟨k, rfl⟩
  rcases hd with ⟨l, rfl⟩
  have hsum_ord : f (min i j) + f (max i j) = f (min k l) + f (max k l) := by
    rw [add_min_max_eq f i j, add_min_max_eq f k l, habcd]
  obtain ⟨hmin, hmax⟩ := h (min i j) (max i j) (min k l) (max k l) min_le_max min_le_max hsum_ord
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · simp only [min_eq_left hij, max_eq_right hij, min_eq_left hkl, max_eq_right hkl] at hmin hmax
    exact Or.inl ⟨by rw [hmin], by rw [hmax]⟩
  · simp only [min_eq_left hij, max_eq_right hij, min_eq_right hlk, max_eq_left hlk] at hmin hmax
    exact Or.inr ⟨by rw [hmin], by rw [hmax]⟩
  · simp only [min_eq_right hji, max_eq_left hji, min_eq_left hkl, max_eq_right hkl] at hmin hmax
    exact Or.inr ⟨by rw [hmax], by rw [hmin]⟩
  · simp only [min_eq_right hji, max_eq_left hji, min_eq_right hlk, max_eq_left hlk] at hmin hmax
    exact Or.inl ⟨by rw [hmax], by rw [hmin]⟩

/-- **Non-existence of perfect modular sum bases**: for every `n > 2`, there is no family of `n`
residues modulo `n * (n + 1) / 2` whose `n * (n + 1) / 2` unordered pairwise sums `f i + f j`
(`i ≤ j`) are pairwise distinct. -/
theorem not_exists_distinct_pairwise_sums {n : ℕ} (hn : 2 < n) :
    ¬ ∃ f : Fin n → ZMod (n * (n + 1) / 2),
      ∀ i j k l : Fin n, i ≤ j → k ≤ l → f i + f j = f k + f l → i = k ∧ j = l := by
  rintro ⟨f, hf⟩
  have hm_pos : 0 < n * (n + 1) / 2 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    exact Nat.div_pos this (by decide)
  have : NeZero (n * (n + 1) / 2) := ⟨Nat.ne_of_gt hm_pos⟩
  have hinj : Function.Injective f := injective_of_pairwise_sums_distinct hf
  have hS : Set.IsAddSidon ((Finset.univ.image f : Finset (ZMod (n * (n + 1) / 2))) :
      Set (ZMod (n * (n + 1) / 2))) :=
    isAddSidon_image_of_pairwise_sums_distinct hf
  have hcard : #(Finset.univ.image f) = n := by
    rw [card_image_of_injective _ hinj, card_fin]
  have hsinger := PaperLib.AddChar.card_mul_pred_add_one_le_card_of_isAddSidon_fourier hS
  rw [hcard, _root_.ZMod.card] at hsinger
  have hdiv : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := Nat.mul_div_le (n * (n + 1)) 2
  have hmul : 2 * (n * (n - 1) + 1) ≤ n * (n + 1) :=
    (Nat.mul_le_mul_left 2 hsinger).trans hdiv
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hmul
    nlinarith

/-- Witness at `n = 2`: the pair `![0, 1]` modulo `3` has all three unordered pairwise sums
`0, 1, 2` distinct in `ZMod 3`. -/
theorem exists_distinct_pairwise_sums_two :
    ∃ f : Fin 2 → ZMod (2 * (2 + 1) / 2),
      ∀ i j k l : Fin 2, i ≤ j → k ≤ l → f i + f j = f k + f l → i = k ∧ j = l := by
  refine ⟨![(0 : ZMod 3), (1 : ZMod 3)], ?_⟩
  decide

/-- Sharp classification of perfect modular sum bases for `n > 1`: there exists a family of `n`
residues modulo `n * (n + 1) / 2` with distinct unordered pairwise sums if and only if `n = 2`. -/
theorem exists_distinct_pairwise_sums_iff {n : ℕ} (hn : 1 < n) :
    (∃ f : Fin n → ZMod (n * (n + 1) / 2),
      ∀ i j k l : Fin n, i ≤ j → k ≤ l → f i + f j = f k + f l → i = k ∧ j = l) ↔
      n = 2 := by
  constructor
  · intro hex
    by_contra hne
    exact not_exists_distinct_pairwise_sums (by omega) hex
  · rintro rfl
    exact exists_distinct_pairwise_sums_two

end PaperLib.ZMod

namespace PaperLib.Int

/-- **Non-existence of perfect integer modular sum bases**: for `n > 2`, there are no `n` integers
whose `n * (n + 1) / 2` unordered pairwise sums `a i + a j` (`i ≤ j`) occupy distinct residue
classes modulo `n * (n + 1) / 2`. -/
theorem not_exists_distinct_remainder_sums {n : ℕ} (hn : 2 < n) :
    ¬ ∃ a : Fin n → ℤ,
      ∀ i j k l : Fin n, i ≤ j → k ≤ l →
        a i + a j ≡ a k + a l [ZMOD (n * (n + 1) / 2 : ℕ)] → i = k ∧ j = l := by
  rintro ⟨a, ha⟩
  apply PaperLib.ZMod.not_exists_distinct_pairwise_sums hn
  refine ⟨fun i ↦ (a i : ZMod (n * (n + 1) / 2)), fun i j k l hij hkl hsum ↦ ?_⟩
  apply ha i j k l hij hkl
  rw [← _root_.ZMod.intCast_eq_intCast_iff]
  simpa [Int.cast_add] using hsum

/-- Sharp classification of integer modular sum bases for `n > 1`: `n` integers have pairwise
distinct unordered sums modulo `n * (n + 1) / 2` if and only if `n = 2`. -/
theorem exists_distinct_remainder_sums_iff {n : ℕ} (hn : 1 < n) :
    (∃ a : Fin n → ℤ,
      ∀ i j k l : Fin n, i ≤ j → k ≤ l →
        a i + a j ≡ a k + a l [ZMOD (n * (n + 1) / 2 : ℕ)] → i = k ∧ j = l) ↔
      n = 2 := by
  constructor
  · intro hex
    by_contra hne
    exact not_exists_distinct_remainder_sums (by omega) hex
  · rintro rfl
    refine ⟨![(0 : ℤ), 1], ?_⟩
    decide

end PaperLib.Int
