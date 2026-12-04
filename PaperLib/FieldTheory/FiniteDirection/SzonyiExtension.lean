module

public import PaperLib.FieldTheory.FiniteDirection.Defs
public import PaperLib.FieldTheory.FiniteDirection.PartialCurvePlaces
public import PaperLib.FieldTheory.FiniteDirection.PartialExtension
public import PaperLib.FieldTheory.FiniteDirection.PartialRedei
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel
import PaperLib.NumberTheory.MulChar.WeilPolynomialBound
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Szőnyi's Partial Function Extension Theorems and Concrete Witnesses

This module proves Szőnyi's (1996) partial function extension theorems over finite fields under
standard Lean axioms and provides boundary, non-affine Frobenius, and sharpness witnesses:

1. **Szőnyi's partial extension theorem for `≤ q / 2` directions
   (`FiniteField.existsUnique_extension_directionSet_eq_of_ncard_le_half`)**: any function `g`
   defined on a subset `S ⊆ F` with `|D_{S, g}| ≤ ⌊|F| / 2⌋` and `|F| - √|F| / 2 ≤ |S|`
   admits a unique total extension `g' : F → F` satisfying `Set.EqOn g' g S` and
   `directionSet g' = partialDirectionSet S g`.
2. **Negated-square refinement
   (`FiniteField.existsUnique_extension_directionSet_eq_of_subset_neg_sq`)**:
   in odd characteristic (`ringChar F ≠ 2`), if `partialDirectionSet S g ⊆ {d : F | IsSquare (-d)}`
   and `|F| - √|F| / 2 + 1 / 2 < |S|`, then the unique extension still exists, proved by ruling out
   genus-zero quadratic quotient factors via exact quadratic character sums and Weil's cubic
   character sum bound.
3. **Witnesses**: boundary witness on `GaloisField 2 2`, negated-square partial extension witness
   on `ZMod 11`, non-affine Frobenius witness on `GaloisField 3 2`, and simultaneous sharpness
   counterexample on `ZMod 7`.

## Main declarations

* `FiniteField.existsUnique_extension_directionSet_eq_of_ncard_le_half`
* `FiniteField.existsUnique_extension_directionSet_eq_of_subset_neg_sq`
* `FiniteField.witness_partialExtension_galoisField_two_two`
* `FiniteField.witness_partialExtension_neg_sq_zmod_eleven`
* `FiniteField.witness_neg_sq_frobenius_galoisField_three_two`
* `FiniteField.witness_partialExtension_sharpness_zmod_seven`
-/

@[expose] public section

open scoped Polynomial Polynomial.Bivariate BigOperators
open Polynomial

namespace FiniteField

/-! ### 1. Szőnyi's Partial Extension Theorems -/

section SzonyiExtension

private lemma exists_unique_extension_of_S_univ {F : Type*} [Field F] [Fintype F]
    {S : Set F} (hS : S.ncard = Fintype.card F) (g : F → F) :
    ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g := by
  classical
  let Sfin : Finset F := S.toFinite.toFinset
  have hSfin_eq : Sfin = Finset.univ := Finset.eq_univ_of_card Sfin <| by
    rw [← Set.ncard_coe_finset Sfin]
    simpa [Sfin] using hS
  have hS_univ : S = Set.univ := by
    rw [← Set.Finite.coe_toFinset S.toFinite]
    change (Sfin : Set F) = Set.univ
    rw [hSfin_eq, Finset.coe_univ]
  subst hS_univ
  refine ⟨g, ⟨fun _ _ ↦ rfl, (partialDirectionSet_univ g).symm⟩, fun g₁ ⟨hg₁, _⟩ ↦ ?_⟩
  ext x
  exact hg₁ (Set.mem_univ x)

/-- **Szőnyi's Partial Extension Theorem for `≤ q / 2` Directions**:
let `F` be a finite field of cardinality `q`, let `S ⊆ F`, and let `g : F → F` satisfy
`(partialDirectionSet S g).ncard ≤ q / 2` and `(q : ℝ) - √q / 2 ≤ S.ncard`.
Then there exists a unique function `g' : F → F` such that `g' x = g x` for all `x ∈ S` and
`directionSet g' = partialDirectionSet S g`. -/
theorem existsUnique_extension_directionSet_eq_of_ncard_le_half
    {F : Type*} [Field F] [Fintype F] {S : Set F} {g : F → F}
    (hD : (partialDirectionSet S g).ncard ≤ Fintype.card F / 2)
    (hS : (Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 ≤ S.ncard) :
    ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g := by
  classical
  set q := Fintype.card F
  let Sfin : Finset F := S.toFinite.toFinset
  have hS_coe : (Sfin : Set F) = S := S.toFinite.coe_toFinset
  have hS_card : Sfin.card = S.ncard := by
    rw [← Set.ncard_coe_finset Sfin, hS_coe]
  set k := q - Sfin.card
  have hS_le_q : Sfin.card ≤ q := Finset.card_le_univ Sfin
  by_cases hk0 : k = 0
  · exact exists_unique_extension_of_S_univ (by rw [← hS_card]; omega) g
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hS_lt_q : Sfin.card < q := by omega
    have hk_real : (k : ℝ) ≤ Real.sqrt q / 2 := by
      rw [show (k : ℝ) = (q : ℝ) - (Sfin.card : ℝ) by
        rw [Nat.cast_sub hS_le_q]]
      linarith [show (Sfin.card : ℝ) = (S.ncard : ℝ) by exact_mod_cast hS_card]
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt q := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      linarith
    have hq_ge4 : 4 ≤ q := by
      have hsq : (4 : ℝ) ≤ q := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.sqrt q) ^ 2 := pow_le_pow_left₀ (by norm_num) hsqrt_ge2 2
          _ = q := Real.sq_sqrt (Nat.cast_nonneg q)
      exact_mod_cast hsq
    have hS_ge3 : 3 ≤ Sfin.card := by
      have hq_pos : (0 : ℝ) < Real.sqrt q := by positivity
      have hlt : (2 : ℝ) < (q : ℝ) - Real.sqrt q / 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
      have hS_gt2 : (2 : ℝ) < Sfin.card := by
        have hS' : (q : ℝ) - Real.sqrt q / 2 ≤ Sfin.card := by
          simpa [hS_card] using hS
        linarith
      have hS_gt2' : 2 < Sfin.card := by exact_mod_cast hS_gt2
      omega
    have hS2 : 2 ≤ Sfin.card := by omega
    let D0fin : Finset F := (Finset.univ.filter fun d : F ↦ d ∈ partialDirectionSet S g)
    have hD0_card : D0fin.card = (partialDirectionSet S g).ncard := by
      rw [← Set.ncard_coe_finset D0fin]
      congr 1
      ext d
      simp [D0fin]
    let compD : Finset F := Finset.univ \ D0fin
    have hcompD_card : compD.card = q - D0fin.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hcompD_ge_half : q / 2 ≤ compD.card := by omega
    have hcompD_gt_k : k < compD.card := by
      have hhalf_gt_k : (k : ℝ) < q / 2 := by
        have hsqrt_le : Real.sqrt q / 2 < (q : ℝ) / 2 := by
          have : (2 : ℝ) ≤ Real.sqrt q := hsqrt_ge2
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
        linarith
      have hq_half_le : ((q : ℝ) / 2 - 1 / 2) ≤ (q / 2 : ℕ) := by
        rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hq2 : q / 2 = m := by omega
          rw [hq2, hm]; push_cast; linarith
        · have hq2 : q / 2 = m := by omega
          rw [hq2, hm]; push_cast; linarith
      have hk_lt_real : (k : ℝ) < (compD.card : ℝ) := by
        have hcomp_real : ((q / 2 : ℕ) : ℝ) ≤ (compD.card : ℝ) := by exact_mod_cast hcompD_ge_half
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
      exact_mod_cast hk_lt_real
    have hcompD_ncard : k < ((Set.univ : Set F) \ partialDirectionSet (Sfin : Set F) g).ncard := by
      have hset_eq : (compD : Set F) =
          (Set.univ : Set F) \ partialDirectionSet (Sfin : Set F) g := by
        ext m
        simp [compD, D0fin, hS_coe]
      rwa [← hset_eq, Set.ncard_coe_finset]
    refine (hS_coe ▸ partialRedei_extension_of_linear_factors hS2 hS_lt_q g ?_ hcompD_ncard)
    intro F₀ hF₀_mon hF₀_irr hF₀_dvd
    by_contra hdeg_ne1
    have hF₀_deg : 2 ≤ F₀.natDegree := by
      have hne0 : F₀.natDegree ≠ 0 := fun h0 ↦
        hF₀_irr.not_isUnit ((hF₀_mon.natDegree_eq_zero.mp h0) ▸ isUnit_one)
      omega
    set d := F₀.natDegree
    have hd_le_k : d ≤ k := by
      have hQ_aux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt_q g
      have hQ_ne : ((X ^ q - X) /ₘ partialRedeiH Sfin g) ≠ 0 := hQ_aux.1.ne_zero
      exact (Polynomial.natDegree_le_of_dvd hF₀_dvd hQ_ne).trans hQ_aux.2.1.le
    have hcompD_nonempty : ∃ m : F, m ∉ partialDirectionSet (Sfin : Set F) g := by
      have hpos : 0 < compD.card := by omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
      refine ⟨m, ?_⟩
      simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and] at hm
      rwa [hS_coe]
    obtain ⟨K, _, _, _, _, hK_ff, hK_ex, _, _, _, _, hHW, hinf, hfin, _, _⟩ :=
      partialRedei_curve_places hS2 hS_lt_q g hF₀_mon hF₀_irr hF₀_deg hF₀_dvd hcompD_nonempty
    have hsum_le := card_places_infty_add_sum_le hK_ff compD
    have hlower : d + d * compD.card ≤ Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
      have hsum_ge : d * compD.card ≤ ∑ m ∈ compD, Nat.card {P : TauCeti.Place F K //
          P.degree = 1 ∧ P.restrict F (RatFunc F) =
            TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} := by
        have hterm : ∀ m ∈ compD, d ≤ Nat.card {P : TauCeti.Place F K //
            P.degree = 1 ∧ P.restrict F (RatFunc F) =
              TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} := fun m hm ↦ by
          apply hfin m
          simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
            true_and] at hm
          rwa [hS_coe]
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hterm
      omega
    have hcomb : ((d + d * compD.card : ℕ) : ℝ) ≤
        q + 1 + ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q :=
      le_trans (by exact_mod_cast hlower) hHW
    have hcompD_real : (q : ℝ) / 2 ≤ compD.card := by
      have hD_real : (D0fin.card : ℝ) ≤ q / 2 := by
        rw [hD0_card]
        have hq2 : (partialDirectionSet S g).ncard ≤ q / 2 := hD
        have h1 : ((partialDirectionSet S g).ncard : ℝ) ≤ (q / 2 : ℕ) := by exact_mod_cast hq2
        have h2 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
          rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hq2' : q / 2 = m := by omega
            rw [hq2', hm]; push_cast; linarith
          · have hq2' : q / 2 = m := by omega
            rw [hq2', hm]; push_cast; linarith
        linarith
      have hcomp_eq : (compD.card : ℝ) = q - D0fin.card := by
        rw [hcompD_card, Nat.cast_sub (Finset.card_le_univ D0fin)]
      linarith
    have hd_real_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hF₀_deg
    have hd_real_le_k : (d : ℝ) ≤ Real.sqrt q / 2 := le_trans (by exact_mod_cast hd_le_k) hk_real
    push_cast at hcomb
    have hmain_ineq : ((d : ℝ) - 2) * (q / 2) + ((d : ℝ) - 1) ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q := by
      have hmul : (d : ℝ) * (q / 2) ≤ (d : ℝ) * compD.card :=
        mul_le_mul_of_nonneg_left hcompD_real (by linarith)
      linarith
    rcases eq_or_lt_of_le hF₀_deg with hd2 | hd3
    · have hd2' : (d : ℝ) = 2 := by exact_mod_cast hd2.symm
      rw [hd2'] at hmain_ineq
      norm_num at hmain_ineq
    · have hd_sub2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have h1 : (q : ℝ) / 2 < (q : ℝ) / 2 + ((d : ℝ) - 1) / ((d : ℝ) - 2) := by
        have hnum : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        have : (0 : ℝ) < ((d : ℝ) - 1) / ((d : ℝ) - 2) := div_pos hnum hd_sub2_pos
        linarith
      have h2 : (q : ℝ) / 2 + ((d : ℝ) - 1) / ((d : ℝ) - 2) ≤ ((d : ℝ) - 1) * Real.sqrt q := by
        have hdiv := div_le_div_of_nonneg_right hmain_ineq hd_sub2_pos.le
        field_simp at hdiv ⊢
        linarith
      have h3 : ((d : ℝ) - 1) * Real.sqrt q ≤ (Real.sqrt q / 2 - 1) * Real.sqrt q :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg q)
      have h4 : (Real.sqrt q / 2 - 1) * Real.sqrt q = (q : ℝ) / 2 - Real.sqrt q := by
        have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
        linarith
      have hsqrt_pos : 0 < Real.sqrt q := by positivity
      linarith

/-- **Szőnyi's Partial Extension Theorem for Negated-Square Directions**:
over a finite field `F` of odd characteristic (`ringChar F ≠ 2`) and cardinality `q`, if
`partialDirectionSet S g ⊆ {d : F | IsSquare (-d)}` and `(q : ℝ) - √q / 2 + 1 / 2 < S.ncard`,
then there exists a unique function `g' : F → F` such that `g' x = g x` for all `x ∈ S` and
`directionSet g' = partialDirectionSet S g`. -/
theorem existsUnique_extension_directionSet_eq_of_subset_neg_sq
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {S : Set F} {g : F → F}
    (hD : partialDirectionSet S g ⊆ {d : F | IsSquare (-d)})
    (hS : (Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 + 1 / 2 < S.ncard) :
    ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g := by
  classical
  set q := Fintype.card F
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hodd : Odd q := by
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    rw [show q = Fintype.card F from rfl, hcard]
    exact (hp.eq_two_or_odd'.resolve_left hchar).pow
  let Sfin : Finset F := S.toFinite.toFinset
  have hS_coe : (Sfin : Set F) = S := S.toFinite.coe_toFinset
  have hS_card : Sfin.card = S.ncard := by
    rw [← Set.ncard_coe_finset Sfin, hS_coe]
  set k := q - Sfin.card
  have hS_le_q : Sfin.card ≤ q := Finset.card_le_univ Sfin
  by_cases hk0 : k = 0
  · exact exists_unique_extension_of_S_univ (by rw [← hS_card]; omega) g
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hS_lt_q : Sfin.card < q := by omega
    have hk_real : (k : ℝ) < Real.sqrt q / 2 - 1 / 2 := by
      rw [show (k : ℝ) = (q : ℝ) - (Sfin.card : ℝ) by
        rw [Nat.cast_sub hS_le_q]]
      linarith [show (Sfin.card : ℝ) = (S.ncard : ℝ) by exact_mod_cast hS_card]
    have hsqrt_gt3 : (3 : ℝ) < Real.sqrt q := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      linarith
    have hq_gt9 : 9 < q := by
      have hsq : (9 : ℝ) < q := by
        calc (9 : ℝ) = 3 ^ 2 := by norm_num
          _ < (Real.sqrt q) ^ 2 := pow_lt_pow_left₀ hsqrt_gt3 (by norm_num) (by decide)
          _ = q := Real.sq_sqrt (Nat.cast_nonneg q)
      exact_mod_cast hsq
    have hq_ge11 : 11 ≤ q := by
      rcases hodd with ⟨m, hm⟩
      omega
    have hS_ge2 : 2 ≤ Sfin.card := by
      have h1 : (q : ℝ) - Real.sqrt q / 2 + 1 / 2 > 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
      have h2 : (2 : ℝ) < Sfin.card := by
        have hS' : (q : ℝ) - Real.sqrt q / 2 + 1 / 2 < Sfin.card := by
          simpa [hS_card] using hS
        linarith
      exact_mod_cast (le_of_lt h2)
    let negSqFin : Finset F := Finset.univ.filter fun d : F ↦ IsSquare (-d)
    have hnegSq_card : negSqFin.card = (q + 1) / 2 := by
      have heq : (negSqFin : Set F) = {d : F | IsSquare (-d)} := by
        ext d; simp [negSqFin]
      have h1 := Set.ncard_coe_finset negSqFin
      rw [heq] at h1
      have hset_eq : {d : F | IsSquare (-d)} = insert (0 : F) (Neg.neg '' powSet F 2) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, mem_powSet]
        constructor
        · rintro ⟨r, hr⟩
          by_cases hd : d = 0
          · exact Or.inl hd
          · right
            have hr0 : r ≠ 0 := by rintro rfl; apply hd; linear_combination -hr
            exact ⟨-d, ⟨r, hr0, by rw [sq]; exact hr.symm⟩, neg_neg d⟩
        · rintro (rfl | ⟨y, ⟨r, _, rfl⟩, rfl⟩)
          · exact ⟨0, by simp⟩
          · exact ⟨r, by ring⟩
      have h0_not : (0 : F) ∉ Neg.neg '' powSet F 2 := by
        rintro ⟨y, hy, hy0⟩
        exact zero_notMem_powSet ((neg_eq_zero.mp hy0) ▸ hy)
      have hdvd : 2 ∣ Nat.card F - 1 := by
        rw [Nat.card_eq_fintype_card]; rcases hodd with ⟨m, hm⟩; omega
      rw [hset_eq, Set.ncard_insert_of_notMem h0_not (Set.toFinite _),
        Set.ncard_image_of_injective _ neg_injective, ncard_powSet zero_lt_two hdvd,
        Nat.card_eq_fintype_card] at h1
      rcases hodd with ⟨m, hm⟩
      omega
    let D0fin : Finset F := Finset.univ.filter fun d : F ↦ d ∈ partialDirectionSet S g
    have hD0_sub : D0fin ⊆ negSqFin := fun d hd ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hD (Finset.mem_filter.mp hd).2⟩
    have hD0_le : D0fin.card ≤ (q + 1) / 2 :=
      (Finset.card_le_card hD0_sub).trans hnegSq_card.le
    let compD : Finset F := Finset.univ \ D0fin
    have hcompD_card : compD.card = q - D0fin.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hcompD_ge : (q - 1) / 2 ≤ compD.card := by
      rcases hodd with ⟨m, hm⟩; omega
    have hcompD_gt_k : k < compD.card := by
      have hk_le_real : (k : ℝ) < ((q - 1) / 2 : ℕ) := by
        have h1 : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
          rcases hodd with ⟨m, hm⟩
          have hdiv : (q - 1) / 2 = m := by omega
          rw [hdiv, hm]; push_cast; ring
        rw [h1]
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
      have h2 : ((q - 1) / 2 : ℕ) ≤ compD.card := hcompD_ge
      have h3 : (k : ℝ) < compD.card := lt_of_lt_of_le hk_le_real (by exact_mod_cast h2)
      exact_mod_cast h3
    have hcompD_ncard : k < ((Set.univ : Set F) \ partialDirectionSet (Sfin : Set F) g).ncard := by
      have hset_eq : (compD : Set F) =
          (Set.univ : Set F) \ partialDirectionSet (Sfin : Set F) g := by
        ext m
        simp [compD, D0fin, hS_coe]
      rwa [← hset_eq, Set.ncard_coe_finset]
    refine (hS_coe ▸ partialRedei_extension_of_linear_factors hS_ge2 hS_lt_q g ?_ hcompD_ncard)
    intro F₀ hF₀_mon hF₀_irr hF₀_dvd
    by_contra hdeg_ne1
    have hF₀_deg : 2 ≤ F₀.natDegree := by
      have hne0 : F₀.natDegree ≠ 0 := fun h0 ↦
        hF₀_irr.not_isUnit ((hF₀_mon.natDegree_eq_zero.mp h0) ▸ isUnit_one)
      omega
    set d := F₀.natDegree
    have hd_le_k : d ≤ k := by
      have hQ_aux := coeff_partialRedeiQ_deg_and_top hS_ge2 hS_lt_q g
      have hQ_ne : ((X ^ q - X) /ₘ partialRedeiH Sfin g) ≠ 0 := hQ_aux.1.ne_zero
      exact (Polynomial.natDegree_le_of_dvd hF₀_dvd hQ_ne).trans hQ_aux.2.1.le
    have hcompD_nonempty : ∃ m : F, m ∉ partialDirectionSet (Sfin : Set F) g := by
      have hpos : 0 < compD.card := by omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
      refine ⟨m, ?_⟩
      simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and] at hm
      rwa [hS_coe]
    obtain ⟨K, _, _, _, _, hK_ff, hK_ex, _, _, _, _, hHW, hinf, hfin, hd2_tot, hd2_quad⟩ :=
      partialRedei_curve_places hS_ge2 hS_lt_q g hF₀_mon hF₀_irr hF₀_deg hF₀_dvd hcompD_nonempty
    rcases eq_or_lt_of_le hF₀_deg with hd2 | hd3
    · -- Genus-zero quadratic case `d = 2`: `|F \ D₀| = (q - 1) / 2` and Weil's cubic bound.
      have hk2 : 2 ≤ k := hd2 ▸ hd_le_k
      have hsqrt_gt5 : (5 : ℝ) < Real.sqrt q := by
        have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hq_ge27 : 27 ≤ q := by
        have hsq : (25 : ℝ) < q := by
          calc (25 : ℝ) = 5 ^ 2 := by norm_num
            _ < (Real.sqrt q) ^ 2 := pow_lt_pow_left₀ hsqrt_gt5 (by norm_num) (by decide)
            _ = q := Real.sq_sqrt (Nat.cast_nonneg q)
        have hgt25 : 25 < q := by exact_mod_cast hsq
        rcases hodd with ⟨m, hm⟩
        omega
      have htot_places : Nat.card {P : TauCeti.Place F K | P.degree = 1} = q + 1 :=
        hd2_tot hd2.symm
      have hsum_univ := card_places_infty_add_sum_univ_eq hK_ff
      rw [htot_places] at hsum_univ
      let n : F → ℕ := fun m ↦ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)}
      have hn_comp : ∀ m ∈ compD, 2 ≤ n m := fun m hm ↦ by
        have hm' : m ∉ partialDirectionSet (Sfin : Set F) g := by
          simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
            true_and] at hm
          rwa [hS_coe]
        simpa [n, d, ← hd2] using hfin m hm'
      have hinf2 : 2 ≤ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.infty F} := by
        simpa [d, ← hd2] using hinf
      have hsplit_sum : ∑ m : F, n m = ∑ m ∈ compD, n m + ∑ m ∈ D0fin, n m := by
        have hunion : compD ∪ D0fin = Finset.univ := by
          ext m; simp [compD]
        rw [← Finset.sum_union disjoint_sdiff_self_left, hunion]
      have hcomp_sum_ge : 2 * compD.card ≤ ∑ m ∈ compD, n m := by
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hn_comp
      have hcomp_eq_half : compD.card = (q - 1) / 2 := by
        change Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.infty F} + ∑ m : F, n m = q + 1 at hsum_univ
        rw [hsplit_sum] at hsum_univ
        rcases hodd with ⟨m, hm⟩
        omega
      have hD0_eq_half : D0fin.card = (q + 1) / 2 := by omega
      have hD0_eq_negSq : D0fin = negSqFin :=
        Finset.eq_of_subset_of_card_le hD0_sub (by omega)
      have hn_D0_zero : ∀ m ∈ D0fin, n m = 0 := by
        have hsum_D0_zero : ∑ m ∈ D0fin, n m = 0 := by
          change Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
            P.restrict F (RatFunc F) = TauCeti.Place.infty F} + ∑ m : F, n m = q + 1 at hsum_univ
          rw [hsplit_sum] at hsum_univ
          rcases hodd with ⟨m, hm⟩
          omega
        intro m hm
        exact Finset.sum_eq_zero_iff.mp hsum_D0_zero m hm
      have hn_comp_eq : ∀ m ∈ compD, n m = 2 := by
        have hsum_comp_eq : ∑ m ∈ compD, n m = 2 * compD.card := by
          change Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
            P.restrict F (RatFunc F) = TauCeti.Place.infty F} + ∑ m : F, n m = q + 1 at hsum_univ
          rw [hsplit_sum] at hsum_univ
          rcases hodd with ⟨m, hm⟩
          omega
        intro m hm
        have hge := hn_comp m hm
        have hle : n m ≤ 2 := by
          by_contra hgt
          have h3 : 3 ≤ n m := by omega
          have hsum_gt : 2 * compD.card < ∑ x ∈ compD, n x := by
            rw [← Finset.add_sum_erase compD n hm]
            have herase : 2 * (compD.card - 1) ≤ ∑ x ∈ compD.erase m, n x := by
              have hs : ∑ _x ∈ compD.erase m, 2 ≤ ∑ x ∈ compD.erase m, n x :=
                Finset.sum_le_sum fun x hx ↦ hn_comp x (Finset.mem_of_mem_erase hx)
              simpa [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hm] using hs
            have hc1 : 1 ≤ compD.card := Finset.card_pos.mpr ⟨m, hm⟩
            omega
          omega
        omega
      -- Analyze discriminant `Δ = B₁^2 - 4 B₀`.
      set B₁ := F₀.coeff 1
      set B₀ := F₀.coeff 0
      set Δ := B₁ ^ 2 - 4 * B₀
      obtain ⟨a₂, ha2_ne, ha2_sq, hΔ_deg, hΔ_lc, hΔ_split⟩ := hd2_quad hd2.symm h2F
      have hΔ_comp : ∀ m ∈ compD, quadraticChar F (Δ.eval m) = 1 := by
        intro m hm
        have hm' : m ∉ partialDirectionSet (Sfin : Set F) g := by
          simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
            true_and] at hm
          rwa [hS_coe]
        have hF₀m_dvd : F₀.map (evalRingHom m) ∣ X ^ q - X := by
          have hspec := (coeff_partialRedeiQ_deg_and_top hS_ge2 hS_lt_q g).2.2.1 m hm'
          refine dvd_trans (map_dvd (evalRingHom m) hF₀_dvd) ?_
          exact ⟨(partialRedeiH Sfin g).map (evalRingHom m), by rw [mul_comm, ← hspec.2]⟩
        have hXq_F : (X ^ q - X : F[X]) = ∏ c : F, (X - C c) := by
          rw [prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
        have hXq_sep : (X ^ q - X : F[X]).Separable := by
          rw [hXq_F]
          exact separable_prod' (fun a _ b _ hab ↦ isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) fun _ _ ↦ separable_X_sub_C
        have hm_sep : (F₀.map (evalRingHom m)).Separable := hXq_sep.of_dvd hF₀m_dvd
        have hsplits_Xq : (X ^ q - X : F[X]).Splits := by
          rw [hXq_F]; exact Splits.prod fun c _ ↦ Splits.X_sub_C c
        have hXq_ne : (X ^ q - X : F[X]) ≠ 0 := by
          rw [hXq_F]; exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ X_sub_C_ne_zero c
        have hsplits : (F₀.map (evalRingHom m)).Splits := hsplits_Xq.of_dvd hXq_ne hF₀m_dvd
        have hroots_card : (F₀.map (evalRingHom m)).roots.card = 2 := by
          rw [← hsplits.natDegree_eq_card_roots, hF₀_mon.natDegree_map]
          exact hd2.symm
        obtain ⟨r₁, r₂, hr_mem⟩ : ∃ r₁ r₂ : F,
            (F₀.map (evalRingHom m)).roots = {r₁, r₂} := by
          rw [Multiset.card_eq_two] at hroots_card
          exact hroots_card
        have hr_ne : r₁ ≠ r₂ := by
          have hnodup := Polynomial.nodup_roots hm_sep
          rw [hr_mem] at hnodup
          simpa using hnodup
        have hF₀m_eq : F₀.map (evalRingHom m) = (X - C r₁) * (X - C r₂) := by
          have hmon : (F₀.map (evalRingHom m)).Monic := hF₀_mon.map _
          have h1 := hsplits.eq_prod_roots_of_monic hmon
          rw [hr_mem] at h1
          simpa [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
            Multiset.prod_singleton] using h1
        have hB1m : B₁.eval m = -(r₁ + r₂) := by
          have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) hF₀m_eq
          simp only [coeff_map, coe_evalRingHom] at hc1
          rw [hc1, show (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
            simp only [map_add, map_mul]; ring]
          simp [coeff_X_pow]
        have hB0m : B₀.eval m = r₁ * r₂ := by
          have hc0 := congrArg (fun p : F[X] ↦ p.coeff 0) hF₀m_eq
          simp only [coeff_map, coe_evalRingHom] at hc0
          rw [hc0, show (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
            simp only [map_add, map_mul]; ring]
          simp [coeff_X_pow]
        have hΔm : Δ.eval m = (r₁ - r₂) ^ 2 := by
          dsimp only [Δ]
          rw [eval_sub, eval_pow, eval_mul, eval_ofNat, hB1m, hB0m]
          ring
        rw [hΔm, show (r₁ - r₂) ^ 2 = (r₁ - r₂) ^ 2 from rfl]
        exact (quadraticChar_one_iff_isSquare (pow_ne_zero 2 (sub_ne_zero.mpr hr_ne))).mpr
          ⟨r₁ - r₂, sq _⟩
      have hΔ_D0 : ∀ m ∈ D0fin, Δ.eval m = 0 ∨ quadraticChar F (Δ.eval m) = -1 := by
        intro m hm
        by_cases h0 : Δ.eval m = 0
        · exact Or.inl h0
        · right
          rcases (quadraticChar_dichotomy (a := Δ.eval m) h0) with h1 | hm1
          · exact False.elim (by
              have hsq : IsSquare (Δ.eval m) :=
                (quadraticChar_one_iff_isSquare h0).mp h1
              have hn2 : n m = 2 := hΔ_split m h0 hsq
              have hn0 : n m = 0 := hn_D0_zero m hm
              omega)
          · exact hm1
      let Zfin : Finset F := D0fin.filter fun m : F ↦ Δ.eval m = 0
      have hZ_le2 : Zfin.card ≤ 2 := by
        have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
          change (B₁ ^ 2 - 4 * B₀).natDegree = 2 at hΔ_deg
          rw [show (B₁ ^ 2 - 4 * B₀) = Δ from rfl, h0, natDegree_zero] at hΔ_deg
          omega
        have hsub : Zfin.val ⊆ Δ.roots := fun m hm ↦
          (mem_roots hΔ_ne).mpr (Finset.mem_filter.mp (Finset.mem_val.mp hm)).2
        have hcard_roots : Zfin.card ≤ Δ.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
        exact hcard_roots.trans ((Polynomial.card_roots' Δ).trans hΔ_deg.le)
      have hsum_Δ : ∑ m : F, quadraticChar F (Δ.eval m) = (Zfin.card : ℤ) - 1 := by
        have hsplit : ∑ m : F, quadraticChar F (Δ.eval m) =
            ∑ m ∈ compD, quadraticChar F (Δ.eval m) +
              (∑ m ∈ Zfin, quadraticChar F (Δ.eval m) +
                ∑ m ∈ D0fin \ Zfin, quadraticChar F (Δ.eval m)) := by
          have hunion1 : compD ∪ D0fin = Finset.univ := by ext m; simp [compD]
          have hunion2 : Zfin ∪ (D0fin \ Zfin) = D0fin :=
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
          have h1 : ∑ m : F, quadraticChar F (Δ.eval m) =
              ∑ m ∈ compD ∪ D0fin, quadraticChar F (Δ.eval m) := by rw [hunion1]
          have h2 : ∑ m ∈ D0fin, quadraticChar F (Δ.eval m) =
              ∑ m ∈ Zfin ∪ (D0fin \ Zfin), quadraticChar F (Δ.eval m) := by rw [hunion2]
          rw [h1, Finset.sum_union disjoint_sdiff_self_left, h2,
            Finset.sum_union disjoint_sdiff_self_right]
        have hsum1 : ∑ m ∈ compD, quadraticChar F (Δ.eval m) = (compD.card : ℤ) := by
          rw [Finset.sum_congr rfl fun m hm ↦ hΔ_comp m hm]
          simp
        have hsum2 : ∑ m ∈ Zfin, quadraticChar F (Δ.eval m) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [(Finset.mem_filter.mp hm).2, quadraticChar_zero]
        have hsum3 : ∑ m ∈ D0fin \ Zfin, quadraticChar F (Δ.eval m) =
            -((D0fin \ Zfin).card : ℤ) := by
          have hterm : ∀ m ∈ D0fin \ Zfin, quadraticChar F (Δ.eval m) = -1 := fun m hm ↦ by
            have hmD := (Finset.mem_sdiff.mp hm).1
            have hmZ : Δ.eval m ≠ 0 := fun h0 ↦
              (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hmD, h0⟩)
            exact (hΔ_D0 m hmD).resolve_left hmZ
          rw [Finset.sum_congr rfl hterm]
          simp
        have hsdiff_card : (D0fin \ Zfin).card = D0fin.card - Zfin.card := by
          rw [Finset.card_sdiff, Finset.inter_comm,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        have hZ_le_D0 : Zfin.card ≤ D0fin.card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [hsplit, hsum1, hsum2, hsum3, zero_add, hcompD_card, hsdiff_card]
        omega
      -- Evaluate `∑ m, η(Δ(m))` via `MulChar.sum_quadraticChar_quadratic`.
      have hΔ_eval_quad : ∀ m : F,
          Δ.eval m = a₂ * m ^ 2 + Δ.coeff 1 * m + Δ.coeff 0 := fun m ↦ by
        have h_eq : Δ = C a₂ * X ^ 2 + C (Δ.coeff 1) * X + C (Δ.coeff 0) := by
          ext j
          rcases lt_trichotomy j 2 with hj2 | rfl | hj2
          · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [coeff_X_pow]
          · have h2_eq : (2 : ℕ) = Δ.natDegree := hΔ_deg.symm
            rw [h2_eq, ← leadingCoeff]
            have hlc' : Δ.leadingCoeff = a₂ := hΔ_lc
            rw [hlc', ← h2_eq]
            simp [coeff_X_pow]
          · rw [coeff_eq_zero_of_natDegree_lt (hΔ_deg ▸ hj2)]
            rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega : j ≠ 2),
              coeff_C_mul_X, ite_eq_right (by omega : j ≠ 1), coeff_C,
              ite_eq_right (by omega : j ≠ 0), add_zero, add_zero]
        conv_lhs => rw [h_eq]
        simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      have hsum_Δ_exact := MulChar.sum_quadraticChar_quadratic hchar ha2_ne (Δ.coeff 1) (Δ.coeff 0)
      have hsum_Δ_eq : ∑ m : F, quadraticChar F (Δ.eval m) =
          ∑ m : F, quadraticChar F (a₂ * m ^ 2 + Δ.coeff 1 * m + Δ.coeff 0) :=
        Finset.sum_congr rfl fun m _ ↦ congrArg (quadraticChar F) (hΔ_eval_quad m)
      rw [hsum_Δ_eq] at hsum_Δ
      have ha2_eta : quadraticChar F a₂ = 1 :=
        (quadraticChar_one_iff_isSquare ha2_ne).mpr ha2_sq
      have hdiscr_ne : Δ.coeff 1 ^ 2 - 4 * a₂ * Δ.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, ite_eq_left rfl, ha2_eta, mul_one] at hsum_Δ_exact
        omega
      rw [ite_eq_right hdiscr_ne, ha2_eta] at hsum_Δ_exact
      have hZ_empty : Zfin.card = 0 := by omega
      have hΔ_all_ne0 : ∀ m : F, Δ.eval m ≠ 0 := fun m h0 ↦ by
        have hm_Z : m ∈ Zfin := by
          refine Finset.mem_filter.mpr ⟨?_, h0⟩
          rw [hD0_eq_negSq]
          by_contra hm_nneg
          have hm_comp : m ∈ compD := by
            rw [← hD0_eq_negSq] at hm_nneg
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_nneg⟩
          have h1 := hΔ_comp m hm_comp
          rw [h0, quadraticChar_zero] at h1
          exact (by decide : (0 : ℤ) ≠ 1) h1
        have hpos : 0 < Zfin.card := Finset.card_pos.mpr ⟨m, hm_Z⟩
        omega
      have hΔ_D0_neg1 : ∀ m ∈ D0fin, quadraticChar F (Δ.eval m) = -1 := fun m hm ↦
        (hΔ_D0 m hm).resolve_left (hΔ_all_ne0 m)
      -- Now consider `P(Y) = a₂⁻¹ * Y * Δ(Y)` (a monic cubic over `F`) and apply Weil's bound.
      let P : F[X] := C a₂⁻¹ * X * Δ
      have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
        change (B₁ ^ 2 - 4 * B₀).natDegree = 2 at hΔ_deg
        rw [show (B₁ ^ 2 - 4 * B₀) = Δ from rfl, h0, natDegree_zero] at hΔ_deg
        omega
      have hP_mon : P.Monic := by
        have hdegP : P.natDegree = 3 := by
          have hXΔ_deg : (X * Δ).natDegree = 3 := by
            rw [natDegree_X_mul hΔ_ne, hΔ_deg]
          rw [show P = C a₂⁻¹ * (X * Δ) by dsimp only [P]; ring,
            natDegree_C_mul (inv_ne_zero ha2_ne), hXΔ_deg]
        rw [Monic, leadingCoeff, hdegP]
        dsimp only [P]
        rw [show C a₂⁻¹ * X * Δ = X * (C a₂⁻¹ * Δ) by ring, coeff_X_mul,
          coeff_C_mul, ← hΔ_deg, ← leadingCoeff, hΔ_lc, inv_mul_cancel₀ ha2_ne]
      have hP_deg : P.natDegree = 3 := by
        have hXΔ_deg : (X * Δ).natDegree = 3 := by
          rw [natDegree_X_mul hΔ_ne, hΔ_deg]
        rw [show P = C a₂⁻¹ * (X * Δ) by dsimp only [P]; ring,
          natDegree_C_mul (inv_ne_zero ha2_ne), hXΔ_deg]
      have hP_nsq : ¬ ∃ gP : F[X], P = gP ^ 2 := by
        rintro ⟨gP, hgP⟩
        have hgP_ne : gP ≠ 0 := by
          rintro rfl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hgP
          rw [hgP, natDegree_zero] at hP_deg
          omega
        have h3 : 3 = 2 * gP.natDegree := by
          rw [← hP_deg, hgP, sq, natDegree_mul hgP_ne hgP_ne]
          omega
        omega
      have hsum_P_eval : ∑ m : F, quadraticChar F (-a₂ * P.eval m) = -((q : ℤ) - 1) := by
        have hterm : ∀ m : F, quadraticChar F (-a₂ * P.eval m) =
            if m = 0 then 0 else -1 := fun m ↦ by
          have hPeval : -a₂ * P.eval m = -m * Δ.eval m := by
            dsimp only [P]
            simp only [eval_mul, eval_C, eval_X]
            field_simp [ha2_ne]
          rw [hPeval]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [ite_eq_right hm0]
            have hm_neg_ne0 : -m ≠ 0 := neg_ne_zero.mpr hm0
            by_cases hm_D0 : m ∈ D0fin
            · have hm_negSq : m ∈ negSqFin := hD0_sub hm_D0
              have hm_sq : IsSquare (-m) := (Finset.mem_filter.mp hm_negSq).2
              have h1 : quadraticChar F (-m) = 1 :=
                (quadraticChar_one_iff_isSquare hm_neg_ne0).mpr hm_sq
              have h2 : quadraticChar F (Δ.eval m) = -1 := hΔ_D0_neg1 m hm_D0
              rw [map_mul, h1, h2]; norm_num
            · have hm_comp : m ∈ compD := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_D0⟩
              have hm_nsq : ¬ IsSquare (-m) := by
                intro hsq
                rw [hD0_eq_negSq] at hm_D0
                exact hm_D0 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsq⟩)
              have h1 : quadraticChar F (-m) = -1 := by
                rcases (quadraticChar_dichotomy (a := -m) hm_neg_ne0) with hpos | hm1
                · exact False.elim (hm_nsq ((quadraticChar_one_iff_isSquare hm_neg_ne0).mp hpos))
                · exact hm1
              have h2 : quadraticChar F (Δ.eval m) = 1 := hΔ_comp m hm_comp
              rw [map_mul, h1, h2]; norm_num
        rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
        have hsum_ite : ∑ m : F, (if m = 0 then (0 : ℤ) else -1) =
            ∑ m ∈ Finset.univ.erase (0 : F), (-1 : ℤ) := by
          rw [← Finset.add_sum_erase Finset.univ (fun m : F ↦ if m = 0 then (0 : ℤ) else -1)
            (Finset.mem_univ 0), ite_eq_left rfl, zero_add]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hm)]
        rw [hsum_ite, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, nsmul_eq_mul]
        have hq1 : 1 ≤ q := by omega
        rw [show (Fintype.card F : ℤ) = q from rfl, Int.ofNat_sub hq1]
        ring
      have hweil := MulChar.abs_sum_quadraticChar_eval_le_of_not_isSquare hchar hP_mon
        (by omega : 0 < P.natDegree) hP_nsq (-a₂)
      have hcard_roots_le :
          (P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card ≤ 3 := by
        have h1 : (P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card ≤
            (P.map (algebraMap F (AlgebraicClosure F))).roots.card :=
          Multiset.toFinset_card_le _
        have h2 : (P.map (algebraMap F (AlgebraicClosure F))).roots.card ≤
            (P.map (algebraMap F (AlgebraicClosure F))).natDegree :=
          Polynomial.card_roots' _
        have h3 : (P.map (algebraMap F (AlgebraicClosure F))).natDegree = 3 := by
          rw [hP_mon.natDegree_map, hP_deg]
        omega
      have hsum_cast : (∑ c : F, (quadraticChar F (-a₂ * P.eval c) : ℝ)) = -((q : ℝ) - 1) := by
        have := congrArg (Int.cast (R := ℝ)) hsum_P_eval
        push_cast at this
        exact this
      rw [hsum_cast, abs_neg, abs_of_nonneg (by
        have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        linarith)] at hweil
      have hbound2 : ((q : ℝ) - 1) ≤ 2 * Real.sqrt q := by
        have hc :
            ((P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card - 1 : ℕ) ≤ 2 := by
          omega
        have hc_real : (((P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card - 1 : ℕ) :
            ℝ) ≤ 2 := by exact_mod_cast hc
        exact hweil.trans (mul_le_mul_of_nonneg_right hc_real (Real.sqrt_nonneg q))
      have hq_lt : (q : ℝ) - 1 > 2 * Real.sqrt q := by
        have hq27 : (27 : ℝ) ≤ q := by exact_mod_cast hq_ge27
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
      linarith
    · -- Cubic and higher degree case `d ≥ 3`.
      have hsum_le := card_places_infty_add_sum_le hK_ff compD
      have hlower : d + d * compD.card ≤ Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
        have hsum_ge : d * compD.card ≤ ∑ m ∈ compD, Nat.card {P : TauCeti.Place F K //
            P.degree = 1 ∧ P.restrict F (RatFunc F) =
              TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} := by
          have hterm : ∀ m ∈ compD, d ≤ Nat.card {P : TauCeti.Place F K //
              P.degree = 1 ∧ P.restrict F (RatFunc F) =
                TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} := fun m hm ↦ by
            apply hfin m
            simp only [compD, D0fin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
              true_and] at hm
            rwa [hS_coe]
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hterm
        omega
      have hcomb : ((d + d * compD.card : ℕ) : ℝ) ≤
          q + 1 + ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q :=
        le_trans (by exact_mod_cast hlower) hHW
      have hcompD_real : ((q : ℝ) - 1) / 2 ≤ compD.card := by
        have h1 : (((q - 1) / 2 : ℕ) : ℝ) ≤ compD.card := by exact_mod_cast hcompD_ge
        have h2 : ((q : ℝ) - 1) / 2 = (((q - 1) / 2 : ℕ) : ℝ) := by
          rcases hodd with ⟨m, hm⟩
          have hdiv : (q - 1) / 2 = m := by omega
          rw [hdiv, hm]; push_cast; ring
        linarith
      have hd_sub2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      push_cast at hcomb
      have hmain_ineq : ((d : ℝ) - 2) * ((q + 1) / 2) ≤
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q := by
        have hmul : (d : ℝ) * (((q : ℝ) - 1) / 2) ≤ (d : ℝ) * compD.card :=
          mul_le_mul_of_nonneg_left hcompD_real (by linarith)
        linarith
      have h1 : ((q : ℝ) + 1) / 2 ≤ ((d : ℝ) - 1) * Real.sqrt q := by
        have hdiv := div_le_div_of_nonneg_right hmain_ineq hd_sub2_pos.le
        field_simp at hdiv ⊢
        linarith
      have hd_real_le : (d : ℝ) - 1 < Real.sqrt q / 2 - 3 / 2 := by
        have hdk : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_le_k
        linarith
      have h2 : ((d : ℝ) - 1) * Real.sqrt q < (Real.sqrt q / 2 - 3 / 2) * Real.sqrt q :=
        mul_lt_mul_of_pos_right hd_real_le (by positivity)
      have h3 : (Real.sqrt q / 2 - 3 / 2) * Real.sqrt q = (q : ℝ) / 2 - 3 / 2 * Real.sqrt q := by
        have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
        linarith
      have hsqrt_pos : 0 < Real.sqrt q := by positivity
      linarith

end SzonyiExtension

/-! ### 2. Boundary, Frobenius Non-Affine, and Sharpness Witnesses -/

section Witnesses

/-- **Boundary Witness on `GaloisField 2 2` ($\mathbb{F}_4$)**:
for $F = \mathbb{F}_4$ ($q = 4$, $q - \sqrt{q}/2 = 3$), taking $S = \mathbb{F}_4 \setminus \{0\}$
($|S| = 3$) and $g(0) = 1$, $g(x) = x$ for $x \in S$ gives $|D_{S, g}| = 1 \le \lfloor 4/2 \rfloor$,
and `existsUnique_extension_directionSet_eq_of_ncard_le_half` recovers $g'(x) = x$ on
$\mathbb{F}_4$. -/
theorem witness_partialExtension_galoisField_two_two :
    let F := GaloisField 2 2
    let _ : Fintype F := Fintype.ofFinite F
    let S : Set F := {x : F | x ≠ 0}
    let g : F → F := by classical exact fun x ↦ if x = 0 then 1 else x
    (partialDirectionSet S g).ncard = 1 ∧
      (partialDirectionSet S g).ncard ≤ Fintype.card F / 2 ∧
      ((Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 ≤ S.ncard) ∧
      ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g ∧
        (∀ x : F, g' x = x) := by
  classical
  intro F _ S g
  have hcard4 : Fintype.card F = 4 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 2 2 (by decide)
  have hS_ncard : S.ncard = 3 := by
    have hcomp : S = (Set.univ : Set F) \ {0} := by ext x; simp [S]
    rw [hcomp, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ 0))
      (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card, hcard4, Set.ncard_singleton]
  have hg_val : ∀ {x : F}, x ≠ 0 → g x = x := fun hx ↦ by
    dsimp only [g]
    exact ite_eq_right hx
  have hD_eq : partialDirectionSet S g = {1} := by
    ext d
    rw [mem_partialDirectionSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rw [hg_val hx, hg_val hy]
      exact div_self (sub_ne_zero.mpr hxy)
    · rintro rfl
      have hcard_er : 1 < (Finset.univ.erase (0 : F)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard4]
        decide
      obtain ⟨a, ha, ha1⟩ := Finset.exists_mem_ne hcard_er (1 : F)
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      refine ⟨a, ha0, 1, one_ne_zero, ha1, ?_⟩
      rw [hg_val ha0, hg_val one_ne_zero]
      exact div_self (sub_ne_zero.mpr ha1)
  have hD_ncard : (partialDirectionSet S g).ncard = 1 := by
    rw [hD_eq, Set.ncard_singleton]
  have hD_half : (partialDirectionSet S g).ncard ≤ Fintype.card F / 2 := by
    rw [hD_ncard, hcard4]; decide
  have hS_bound : (Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 ≤ S.ncard := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcard4, hS_ncard]
    norm_num [hsqrt4]
  obtain ⟨g', ⟨hg'_eq, hg'_dir⟩, hg'_uniq⟩ :=
    existsUnique_extension_directionSet_eq_of_ncard_le_half hD_half hS_bound
  have hid_eqOn : Set.EqOn (fun x : F ↦ x) g S := fun x hx ↦ (hg_val hx).symm
  have hid_dir : directionSet (fun x : F ↦ x) = partialDirectionSet S g := by
    rw [hD_eq]
    ext d
    rw [mem_directionSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩; exact div_self (sub_ne_zero.mpr hxy)
    · rintro rfl; exact ⟨1, 0, one_ne_zero, by simp⟩
  refine ⟨hD_ncard, hD_half, hS_bound, id, ⟨hid_eqOn, hid_dir, fun _ ↦ rfl⟩,
    fun g₁ ⟨hg₁_eq, hg₁_dir, _⟩ ↦
      (hg'_uniq g₁ ⟨hg₁_eq, hg₁_dir⟩).trans (hg'_uniq id ⟨hid_eqOn, hid_dir⟩).symm⟩

/-- **Negated-Square Partial Extension Witness on `ZMod 11`**:
over $\mathbb{Z}/11\mathbb{Z}$ ($q = 11$, $11 - \sqrt{11}/2 + 1/2 < 10$), taking
$S = (\mathbb{Z}/11\mathbb{Z}) \setminus \{0\}$ ($|S| = 10$) and $g(0) = 2$, $g(x) = -x + 3$ for
$x \in S$ yields $D_{S, g} = \{-1\} \subseteq \{-z^2 : z \in \mathbb{Z}/11\mathbb{Z}\}$, and
`existsUnique_extension_directionSet_eq_of_subset_neg_sq` uniquely produces $g'(x) = -x + 3$. -/
theorem witness_partialExtension_neg_sq_zmod_eleven :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let F := ZMod 11
    let S : Set F := {x : F | x ≠ 0}
    let g : F → F := fun x ↦ if x = 0 then 2 else -x + 3
    ringChar F ≠ 2 ∧
      partialDirectionSet S g ⊆ {d : F | IsSquare (-d)} ∧
      ((Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 + 1 / 2 < S.ncard) ∧
      ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g ∧
        (∀ x : F, g' x = -x + 3) := by
  classical
  intro _ F S g
  have hchar : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard11 : Fintype.card F = 11 := ZMod.card 11
  have hS_ncard : S.ncard = 10 := by
    have hcomp : S = (Set.univ : Set F) \ {0} := by ext x; simp [S]
    rw [hcomp, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ 0))
      (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card, hcard11, Set.ncard_singleton]
  have hD_eq : partialDirectionSet S g = {-1} := by
    ext d
    rw [mem_partialDirectionSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      have hx0 : x ≠ 0 := hx
      have hy0 : y ≠ 0 := hy
      simp only [g, ite_eq_right hx0, ite_eq_right hy0]
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      rw [div_eq_iff hne]
      ring
    · rintro rfl
      refine ⟨1, by decide, 2, by decide, by decide, ?_⟩
      have h10 : (1 : F) ≠ 0 := by decide
      have h20 : (2 : F) ≠ 0 := by decide
      simp only [g, ite_eq_right h10, ite_eq_right h20]
      rw [div_eq_iff (by decide : (1 : F) - 2 ≠ 0)]
      ring
  have hD_sub : partialDirectionSet S g ⊆ {d : F | IsSquare (-d)} := by
    rw [hD_eq]
    rintro d rfl
    exact ⟨1, by decide⟩
  have hS_bound : (Fintype.card F : ℝ) - Real.sqrt (Fintype.card F) / 2 + 1 / 2 < S.ncard := by
    rw [hcard11, hS_ncard]
    have hsqrt : (3 : ℝ) < Real.sqrt 11 := by
      have h9 : (3 : ℝ) ^ 2 < 11 := by norm_num
      exact Real.lt_sqrt_of_sq_lt h9
    linarith
  obtain ⟨g', ⟨hg'_eq, hg'_dir⟩, hg'_uniq⟩ :=
    existsUnique_extension_directionSet_eq_of_subset_neg_sq hchar hD_sub hS_bound
  have hext_eqOn : Set.EqOn (fun x : F ↦ -x + 3) g S := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx
    simp [g, hx0]
  have hext_dir : directionSet (fun x : F ↦ -x + 3) = partialDirectionSet S g := by
    rw [hD_eq]
    ext d
    rw [mem_directionSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      rw [div_eq_iff hne]; ring
    · rintro rfl; exact ⟨1, 0, one_ne_zero, by simp⟩
  refine ⟨hchar, hD_sub, hS_bound, fun x ↦ -x + 3, ⟨hext_eqOn, hext_dir, fun _ ↦ rfl⟩,
    fun g₁ ⟨hg₁_eq, hg₁_dir, _⟩ ↦
      (hg'_uniq g₁ ⟨hg₁_eq, hg₁_dir⟩).trans
        (hg'_uniq (fun x ↦ -x + 3) ⟨hext_eqOn, hext_dir⟩).symm⟩

/-- **Non-Affine Frobenius Witness on `GaloisField 3 2` ($\mathbb{F}_9$)**:
for $f(x) = -x^3 + 1$ over $\mathbb{F}_9$ ($p = 3$, $q = 9$), every slope $(f(x) - f(y))/(x - y)$
with $x \neq y$ equals $-(x - y)^2 \in \{-z^2 : z \in \mathbb{F}_9\}$, realizing
`exists_mul_pow_char_add_const_of_directionSet_subset_neg_sq` with $s = -1$, $t = 1$, and
$h = 1 < 2$, while $f$ is genuinely non-affine (`¬ ∃ a b : F, ∀ x : F, f x = a * x + b`). -/
theorem witness_neg_sq_frobenius_galoisField_three_two :
    let F := GaloisField 3 2
    let _ : Fintype F := Fintype.ofFinite F
    let f : F → F := fun x ↦ -(x ^ 3) + 1
    ringChar F = 3 ∧
      Fintype.card F = 9 ∧
      directionSet f ⊆ {d : F | IsSquare (-d)} ∧
      (¬ ∃ a b : F, ∀ x : F, f x = a * x + b) ∧
      ∃ (s t : F) (h : ℕ), s = -1 ∧ t = 1 ∧ h = 1 ∧ ringChar F ^ h < Fintype.card F ∧
        IsSquare (-s) ∧ ∀ x : F, f x = s * x ^ (ringChar F ^ h) + t := by
  classical
  intro F _ f
  have hchar : ringChar F = 3 := ringChar.eq F 3
  have hcard9 : Fintype.card F = 9 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 3 2 (by decide)
  have hD_sub : directionSet f ⊆ {d : F | IsSquare (-d)} := by
    rintro d hd
    obtain ⟨x, y, hxy, rfl⟩ := mem_directionSet.mp hd
    have hcube : (-(x ^ 3) + 1) - (-(y ^ 3) + 1) = -(x - y) ^ 3 := by
      have : CharP F 3 := ringChar.of_eq hchar
      have hsub : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
        rw [sub_eq_add_neg, add_pow_char, neg_pow, show (-1 : F) ^ 3 = -1 by ring]
        ring
      rw [hsub]; ring
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdiv : (-(x ^ 3) + 1 - (-(y ^ 3) + 1)) / (x - y) = -(x - y) ^ 2 := by
      rw [hcube, div_eq_iff hne]; ring
    rw [hdiv]
    exact ⟨x - y, by rw [neg_neg, sq]⟩
  have hnot_aff : ¬ ∃ a b : F, ∀ x : F, f x = a * x + b := by
    rintro ⟨a, b, hab⟩
    have h0 := hab 0
    have h1 := hab 1
    have hb : b = 1 := by simpa [f] using h0.symm
    have ha : a = -1 := by
      have : (0 : F) = a + b := by simpa [f] using h1
      rw [hb] at this
      linear_combination -this
    have hroots : ∀ x : F, x ^ 3 = x := fun x ↦ by
      have hx := hab x
      rw [ha, hb] at hx
      dsimp only [f] at hx
      linear_combination -hx
    have hpoly_roots :
        (Finset.univ : Finset F).card ≤ ((Polynomial.X ^ 3 - Polynomial.X : F[X]).roots).card := by
      have hne0 : (Polynomial.X ^ 3 - Polynomial.X : F[X]) ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun p : F[X] ↦ p.coeff 3) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc
      have hsub : (Finset.univ : Finset F).val ⊆
          (Polynomial.X ^ 3 - Polynomial.X : F[X]).roots := fun x _ ↦
        (Polynomial.mem_roots hne0).mpr (by simp [Polynomial.IsRoot.def, hroots x])
      exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.nodup)).mpr hsub)
    have hdeg3 : (Polynomial.X ^ 3 - Polynomial.X : F[X]).roots.card ≤ 3 :=
      (Polynomial.card_roots' _).trans
        ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; decide)))
    rw [Finset.card_univ, hcard9] at hpoly_roots
    omega
  refine ⟨hchar, hcard9, hD_sub, hnot_aff, -1, 1, 1, rfl, rfl, rfl,
    by rw [hchar, hcard9]; decide, ⟨1, by ring⟩, fun x ↦ by rw [hchar]; ring⟩

/-- **Simultaneous Sharpness Counterexample on `ZMod 7`**:
over $\mathbb{Z}/7\mathbb{Z}$ ($q = 7$), taking $S = \{0, 1, 2\}$ ($|S| = 3 < 7 - \sqrt{7}/2$) and
$g(0) = g(1) = 0$, $g(2) = 6 = -1$ gives $D_{S, g} = \{0, 6, 3\}$, which simultaneously satisfies
$|D_{S, g}| = 3 \le \lfloor 7/2 \rfloor$ and
$D_{S, g} \subseteq \{-z^2 : z \in \mathbb{Z}/7\mathbb{Z}\}$, yet admits **no** total extension
$g' : \mathbb{Z}/7\mathbb{Z} \to \mathbb{Z}/7\mathbb{Z}$ with $D_{g'} = D_{S, g}$. -/
theorem witness_partialExtension_sharpness_zmod_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let F := ZMod 7
    let S : Set F := {0, 1, 2}
    let g : F → F := fun x ↦ if x = 2 then 6 else 0
    (partialDirectionSet S g).ncard ≤ Fintype.card F / 2 ∧
      partialDirectionSet S g ⊆ {d : F | IsSquare (-d)} ∧
      (S.ncard : ℝ) < Fintype.card F - Real.sqrt (Fintype.card F) / 2 ∧
      ¬ ∃ g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet S g := by
  classical
  intro _ F S g
  have hcard7 : Fintype.card F = 7 := ZMod.card 7
  have hS_fin : S = (({0, 1, 2} : Finset F) : Set F) := by
    ext x; simp [S]
  have hS_ncard : S.ncard = 3 := by
    rw [hS_fin, Set.ncard_coe_finset]
    decide
  have hg0 : g 0 = 0 := by dsimp only [g]; exact ite_eq_right (by decide : (0 : F) ≠ 2)
  have hg1 : g 1 = 0 := by dsimp only [g]; exact ite_eq_right (by decide : (1 : F) ≠ 2)
  have hg2 : g 2 = 6 := by dsimp only [g]; exact ite_eq_left rfl
  have hD_eq : partialDirectionSet S g = {0, 6, 3} := by
    ext d
    rw [mem_partialDirectionSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; rw [hg0, hg1, sub_self, zero_div]
      · right; right; rw [hg0, hg2, div_eq_iff (by decide : (0 : F) - 2 ≠ 0)]; decide
      · left; rw [hg1, hg0, sub_self, zero_div]
      · exact absurd rfl hxy
      · right; left; rw [hg1, hg2, div_eq_iff (by decide : (1 : F) - 2 ≠ 0)]; decide
      · right; right; rw [hg2, hg0, div_eq_iff (by decide : (2 : F) - 0 ≠ 0)]; decide
      · right; left; rw [hg2, hg1, div_eq_iff (by decide : (2 : F) - 1 ≠ 0)]; decide
      · exact absurd rfl hxy
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [S], 1, by simp [S], by decide, by rw [hg0, hg1, sub_self, zero_div]⟩
      · exact ⟨1, by simp [S], 2, by simp [S], by decide, by
          rw [hg1, hg2, div_eq_iff (by decide : (1 : F) - 2 ≠ 0)]; decide⟩
      · exact ⟨0, by simp [S], 2, by simp [S], by decide, by
          rw [hg0, hg2, div_eq_iff (by decide : (0 : F) - 2 ≠ 0)]; decide⟩
  have hD_ncard : (partialDirectionSet S g).ncard = 3 := by
    have heq : ({0, 6, 3} : Set F) = (({0, 6, 3} : Finset F) : Set F) := by
      ext x; simp
    rw [hD_eq, heq, Set.ncard_coe_finset]
    decide
  have hD_half : (partialDirectionSet S g).ncard ≤ Fintype.card F / 2 := by
    rw [hD_ncard, hcard7]
  have hD_sub : partialDirectionSet S g ⊆ {d : F | IsSquare (-d)} := by
    rw [hD_eq]
    rintro d (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hS_lt : (S.ncard : ℝ) < Fintype.card F - Real.sqrt (Fintype.card F) / 2 := by
    rw [hS_ncard, hcard7]
    have hsqrt_lt3 : Real.sqrt 7 < 3 := by
      have hlt : (7 : ℝ) < 3 ^ 2 := by norm_num
      exact Real.sqrt_lt' (by norm_num) |>.mpr hlt
    linarith
  refine ⟨hD_half, hD_sub, hS_lt, ?_⟩
  rintro ⟨g', hg'_eq, hg'_dir⟩
  have hD'_le : (directionSet g').ncard ≤ (Nat.card F + 1) / 2 := by
    rw [hg'_dir, hD_ncard, Nat.card_eq_fintype_card, hcard7]
    norm_num
  obtain ⟨L, t, hg'_aff⟩ := exists_addMonoidHom_add_const_of_ncard_directionSet_le_div hD'_le
  have hg'_0 : g' 0 = t := by rw [hg'_aff 0, map_zero, zero_add]
  have hg'_1 : g' 1 = L 1 + t := by rw [hg'_aff 1]
  have hg'_2 : g' 2 = 2 • L 1 + t := by
    rw [hg'_aff 2, show (2 : F) = (2 : ℕ) • (1 : F) by simp, map_nsmul]
  have heq0 : g' 0 = 0 := (hg'_eq (by simp [S])).trans hg0
  have heq1 : g' 1 = 0 := (hg'_eq (by simp [S])).trans hg1
  have heq2 : g' 2 = 6 := (hg'_eq (by simp [S])).trans hg2
  have ht0 : t = 0 := heq0 ▸ hg'_0.symm
  have hL1 : L 1 = 0 := by
    have h := hg'_1 ▸ heq1
    rw [ht0, add_zero] at h
    exact h
  rw [ht0, hL1, nsmul_zero, add_zero] at hg'_2
  rw [hg'_2] at heq2
  exact (by decide : (0 : F) ≠ 6) heq2

end Witnesses

end FiniteField

