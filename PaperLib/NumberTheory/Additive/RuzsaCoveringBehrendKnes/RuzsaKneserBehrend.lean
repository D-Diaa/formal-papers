/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.RuzsaDistance
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import PaperLib.NumberTheory.Additive.PetridisPlunneckeCauchy.PetridisPlunneckeCovering
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# Ruzsa Distance Extensions, Petridis Minimal Subset, Kneser Coset Divisibility, and Behrend Bounds

This module develops additive-combinatorial results under standard Lean axioms extending `Mathlib`
(`Finset.ruzsa_covering_add`, `Finset.pluennecke_ruzsa_inequality_*`, `Behrend.sphere`,
`Behrend.map`, `ThreeAPFree`, `rothNumberNat`) and `PaperLib` (`Finset.addRuzsaDist`,
`Finset.addStabilizer`, `Finset.kneser_add`,
`PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_*`):

1. **Difference-set covering and Ruzsa distance extensions**: difference-set form of Ruzsa's
   covering lemma (`PaperLib.Finset.ruzsa_covering_sub_mul_const`), geometric-mean cardinality
   bound (`PaperLib.Finset.sqrt_card_mul_le_card_sub`), and negation/singleton properties of
   canonical Ruzsa distance (`PaperLib.Finset.addRuzsaDist_neg_neg`,
   `PaperLib.Finset.addRuzsaDist_singleton_self`).
2. **Petridis minimal subset and Ruzsa-distance doubling bounds**: cleared-denominator Petridis
   minimal-ratio subsets (`PaperLib.Finset.exists_petridis_minimal_subset`), difference-hypothesis
   Plünnecke–Ruzsa bound (`PaperLib.Finset.pluennecke_ruzsa_sub_nsmul_sub_nsmul`), Ruzsa-distance
   doubling bounds (`PaperLib.Finset.addRuzsaDist_self_le_two_mul_log`,
   `PaperLib.Finset.addRuzsaDist_nsmul_le`), and iterated sumset covering
   (`PaperLib.Finset.ruzsa_covering_iterated_sumset`).
3. **Kneser stabilizer coset structure and Cauchy–Davenport**: coset-sum invariance and stabilizer
   divisibility (`PaperLib.Finset.addStabilizer_sumset_coset_sum`,
   `PaperLib.Finset.addStabilizer_dvd_sumset_coset_left`,
   `PaperLib.Finset.addStabilizer_dvd_sumset_coset_right`), and a deduction of Cauchy–Davenport
   from Kneser's theorem via Lagrange's theorem (`PaperLib.ZMod.cauchy_davenport_of_kneser`).
4. **Behrend's lattice-sphere 3-AP-free construction and small Roth numbers**: base-`(2d - 1)`
   sphere encoding bounds (`PaperLib.Behrend.card_image_sphere`,
   `PaperLib.Behrend.image_sphere_subset_range`,
   `PaperLib.Behrend.pigeonhole_sphere_threeAPFree_subset`), density lower bound
   (`PaperLib.Behrend.threeAPFree_density_lower`), and small Roth-number evaluations
   (`PaperLib.Nat.rothNumberNat_five_ge_four`, `PaperLib.Nat.not_threeAPFree_zero_one_two`,
   `PaperLib.Nat.rothNumberNat_three_eq_two`).

## Main results

* `PaperLib.Finset.ruzsa_covering_sub_mul_const`, `PaperLib.Finset.sqrt_card_mul_le_card_sub`,
  `PaperLib.Finset.addRuzsaDist_neg_neg`, `PaperLib.Finset.addRuzsaDist_singleton_self`:
  difference-set Ruzsa covering and Ruzsa distance properties.
* `PaperLib.Finset.exists_petridis_minimal_subset`,
  `PaperLib.Finset.pluennecke_ruzsa_sub_nsmul_sub_nsmul`,
  `PaperLib.Finset.addRuzsaDist_self_le_two_mul_log`, `PaperLib.Finset.addRuzsaDist_nsmul_le`,
  `PaperLib.Finset.ruzsa_covering_iterated_sumset`: Petridis minimal-ratio lemma,
  difference-hypothesis Plünnecke–Ruzsa bound, and Ruzsa-distance doubling bounds.
* `PaperLib.Finset.addStabilizer_sumset_coset_sum`,
  `PaperLib.Finset.addStabilizer_dvd_sumset_coset_left`,
  `PaperLib.Finset.addStabilizer_dvd_sumset_coset_right`,
  `PaperLib.ZMod.cauchy_davenport_of_kneser`:
  Kneser stabilizer coset divisibility and Cauchy–Davenport deduction.
* `PaperLib.Behrend.card_image_sphere`, `PaperLib.Behrend.image_sphere_subset_range`,
  `PaperLib.Behrend.pigeonhole_sphere_threeAPFree_subset`,
  `PaperLib.Behrend.threeAPFree_density_lower`, `PaperLib.Nat.rothNumberNat_five_ge_four`,
  `PaperLib.Nat.not_threeAPFree_zero_one_two`, `PaperLib.Nat.rothNumberNat_three_eq_two`:
  Behrend's lattice-sphere 3-AP-free construction and exact small Roth-number evaluations.

## References

* [T. Tao and V. H. Vu, *Additive combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Ch. 2, 5, and 10 (Sections 2.3--2.4, 5.1, 5.3, 10.1), ISBN 0-521-85386-9,
  Zbl 1127.11002.
* [G. Petridis, *The Plünnecke-Ruzsa inequality: an overview*][petridis2014] (2014), Combinatorial
  and Additive Number Theory, 229--241, Section 2, doi:10.1007/978-1-4939-1601-6_16, ISBN
  978-1-4939-1600-9, Zbl 1371.11029.
* M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Mathematische Zeitschrift
  **58** (1953), 459--484.
* F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*,
  Proceedings of the National Academy of Sciences **32** (1946), 331--332.

## Tags

additive combinatorics, Ruzsa covering lemma, Plünnecke-Ruzsa, Kneser theorem,
Behrend construction, Roth number
-/

public section

open scoped Pointwise Finset

/-! ### Section 1: Difference-Set Covering and Ruzsa Distance Extensions -/

section Ruzsa

open Finset

namespace PaperLib.Finset

/-- Geometric-mean lower bound on difference-set cardinality in an arbitrary group:
`√(#A * #B) ≤ #(A - B)` for nonempty `A, B`. -/
theorem sqrt_card_mul_le_card_sub {G : Type*} [AddGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤ (#(A - B) : ℝ) := by
  have h1 : (#A : ℝ) ≤ (#(A - B) : ℝ) := by exact_mod_cast card_le_card_sub_right hB
  have h2 : (#B : ℝ) ≤ (#(A - B) : ℝ) := by exact_mod_cast card_le_card_sub_left hA
  have hmul : (#A : ℝ) * (#B : ℝ) ≤ (#(A - B) : ℝ) * (#(A - B) : ℝ) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    Real.sqrt ((#A : ℝ) * (#B : ℝ))
        ≤ Real.sqrt ((#(A - B) : ℝ) * (#(A - B) : ℝ)) := Real.sqrt_le_sqrt hmul
    _ = (#(A - B) : ℝ) := Real.sqrt_mul_self (by positivity)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Difference-set form of Ruzsa's covering lemma: if `#(B - A) ≤ K * #A` with `A` nonempty,
then `B` is covered by `F + (A - A)` for some `F ⊆ B` of size at most `K`. -/
theorem ruzsa_covering_sub_mul_const {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(B - A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ F ⊆ B, (#F : ℝ) ≤ K ∧ B ⊆ F + (A - A) := by
  have hnegA : (-A).Nonempty := hA.neg
  have hK' : (#(B + (-A)) : ℝ) ≤ K * (#(-A) : ℝ) := by
    simpa [sub_eq_add_neg, card_neg] using hK
  obtain ⟨F, hFB, hFK, hcov⟩ := ruzsa_covering_add hnegA hK'
  refine ⟨F, hFB, hFK, ?_⟩
  have hdiff : (-A) - (-A) = A - A := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rwa [hdiff] at hcov

/-- Negation invariance of canonical Ruzsa distance: `addRuzsaDist (-A) (-B) = addRuzsaDist A B`. -/
theorem addRuzsaDist_neg_neg (A B : Finset G) :
    addRuzsaDist (-A) (-B) = addRuzsaDist A B := by
  rw [addRuzsaDist_def, addRuzsaDist_def]
  have hsub : (-A) - (-B) = -(A - B) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, neg_sub]
  rw [hsub, card_neg, card_neg, card_neg]

/-- Canonical Ruzsa distance from any singleton to itself vanishes. -/
theorem addRuzsaDist_singleton_self (a : G) :
    addRuzsaDist ({a} : Finset G) ({a} : Finset G) = 0 := by
  rw [addRuzsaDist_def, singleton_sub_singleton, sub_self]
  simp

example :
    let A : Finset ℤ := {0, 1}
    let B : Finset ℤ := {0, 2}
    addRuzsaDist A B = Real.log 2 ∧ 0 < addRuzsaDist A B ∧
      addRuzsaDist A A = Real.log (3 / 2) := by
  intro A B
  have hA : #A = 2 := by decide
  have hB : #B = 2 := by decide
  have hAB : #(A - B) = 4 := by decide
  have hAA : #(A - A) = 3 := by decide
  have hsqrt : Real.sqrt ((2 : ℝ) * (2 : ℝ)) = 2 := Real.sqrt_mul_self (by norm_num)
  have hdAB : addRuzsaDist A B = Real.log 2 := by
    rw [addRuzsaDist_def, hA, hB, hAB]
    push_cast
    rw [hsqrt]
    norm_num
  have hdAA : addRuzsaDist A A = Real.log (3 / 2) := by
    rw [addRuzsaDist_def, hA, hAA]
    push_cast
    rw [hsqrt]
  refine ⟨hdAB, ?_, hdAA⟩
  rw [hdAB]
  exact Real.log_pos (by norm_num)

end PaperLib.Finset

end Ruzsa

/-! ### Section 2: Petridis Minimal Subset and Ruzsa-Distance Doubling Bounds -/

section PluenneckeRuzsa

open Finset

namespace PaperLib.Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Existence of a Petridis minimal-ratio nonempty subset: for any nonempty `A` and any `B`,
there exists a nonempty `X ⊆ A` minimizing `#(X' + B) / #X'` over all `X' ⊆ X` (and in
particular satisfying `#(X + B) * #A ≤ #(A + B) * #X`). -/
theorem exists_petridis_minimal_subset {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧
      #(X + B) * #A ≤ #(A + B) * #X ∧
      ∀ X' ⊆ X, #(X + B) * #X' ≤ #(X' + B) * #X := by
  let S : Finset (Finset G) := A.powerset.erase ∅
  have hAmem : A ∈ S := mem_erase_of_ne_of_mem hA.ne_empty (mem_powerset_self A)
  obtain ⟨X, hXS, hXmin⟩ :=
    exists_min_image S (fun U : Finset G ↦ (#(U + B) : ℚ) / (#U : ℚ)) ⟨A, hAmem⟩
  rw [mem_erase, mem_powerset, nonempty_iff_ne_empty.symm] at hXS
  obtain ⟨hXne, hXA⟩ := hXS
  have hXpos : (0 : ℚ) < (#X : ℚ) := by exact_mod_cast hXne.card_pos
  have clear_denoms : ∀ {Y : Finset G}, Y.Nonempty → Y ∈ S →
      #(X + B) * #Y ≤ #(Y + B) * #X := fun {Y} hYne hYS ↦ by
    have hYpos : (0 : ℚ) < (#Y : ℚ) := by exact_mod_cast hYne.card_pos
    have hle : (#(X + B) : ℚ) / (#X : ℚ) ≤ (#(Y + B) : ℚ) / (#Y : ℚ) := hXmin Y hYS
    have hq : (#(X + B) : ℚ) * (#Y : ℚ) ≤ (#(Y + B) : ℚ) * (#X : ℚ) := by
      rwa [div_le_div_iff₀ hXpos hYpos] at hle
    exact_mod_cast hq
  refine ⟨X, hXA, hXne, clear_denoms hA hAmem, fun X' hX'X ↦ ?_⟩
  rcases X'.eq_empty_or_nonempty with rfl | hX'ne
  · simp
  · exact clear_denoms hX'ne (mem_erase_of_ne_of_mem hX'ne.ne_empty
      (mem_powerset.mpr (hX'X.trans hXA)))

/-- Difference-hypothesis form of the Plünnecke–Ruzsa inequality: if `A` is nonempty and
`#(A - B) ≤ K * #A`, then `#(k • B - ℓ • B) ≤ K ^ (k + ℓ) * #A` for all `k, ℓ : ℕ`. -/
theorem pluennecke_ruzsa_sub_nsmul_sub_nsmul {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A - B) : ℝ) ≤ K * (#A : ℝ)) (k ℓ : ℕ) :
    (#(k • B - ℓ • B) : ℝ) ≤ K ^ (k + ℓ) * (#A : ℝ) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hq : (#(k • B - ℓ • B) : ℚ≥0) ≤
      ((#(A - B) : ℚ≥0) / (#A : ℚ≥0)) ^ (k + ℓ) * (#A : ℚ≥0) :=
    pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA B k ℓ
  have hpr : (#(k • B - ℓ • B) : ℝ) ≤ ((#(A - B) : ℝ) / (#A : ℝ)) ^ (k + ℓ) * (#A : ℝ) := by
    simpa using (NNRat.cast_le (K := ℝ)).2 hq
  have hratio : (#(A - B) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hK
  exact hpr.trans (by gcongr)

/-- Canonical Ruzsa self-distance upper bound from small doubling: if `A` is nonempty and
`#(A + A) ≤ K * #A`, then `addRuzsaDist A A ≤ 2 * Real.log K`. -/
theorem addRuzsaDist_self_le_two_mul_log {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    addRuzsaDist A A ≤ 2 * Real.log K := by
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hdiff : (#(A - A) : ℝ) ≤ K ^ 2 * (#A : ℝ) :=
    PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_diffSelf_le hA hK
  have hdiff_pos : (0 : ℝ) < (#(A - A) : ℝ) := by exact_mod_cast (hA.sub hA).card_pos
  rw [addRuzsaDist_def, Real.sqrt_mul_self hApos.le]
  have hdiv : (#(A - A) : ℝ) / (#A : ℝ) ≤ K ^ 2 := (div_le_iff₀ hApos).mpr hdiff
  calc
    Real.log ((#(A - A) : ℝ) / (#A : ℝ))
        ≤ Real.log (K ^ 2) := Real.log_le_log (div_pos hdiff_pos hApos) hdiv
    _ = 2 * Real.log K := by rw [Real.log_pow]; norm_num

/-- Canonical Ruzsa distance bound for iterated sumsets under small doubling: if `A` is nonempty,
`#(A + A) ≤ K * #A`, and `1 ≤ k`, `1 ≤ ℓ`, then
`addRuzsaDist (k • A) (ℓ • A) ≤ (k + ℓ) * log K`. -/
theorem addRuzsaDist_nsmul_le {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    addRuzsaDist (k • A) (ℓ • A) ≤ ((k + ℓ : ℕ) : ℝ) * Real.log K := by
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hk_ne_zero : k ≠ 0 := by omega
  have hℓ_ne_zero : ℓ ≠ 0 := by omega
  have hk_card : (#A : ℝ) ≤ (#(k • A) : ℝ) := by
    exact_mod_cast card_le_card_nsmul hk_ne_zero
  have hℓ_card : (#A : ℝ) ≤ (#(ℓ • A) : ℝ) := by
    exact_mod_cast card_le_card_nsmul hℓ_ne_zero
  have hk_ne : (k • A).Nonempty := card_pos.mp (Nat.lt_of_lt_of_le hA.card_pos
    (card_le_card_nsmul hk_ne_zero))
  have hℓ_ne : (ℓ • A).Nonempty := card_pos.mp (Nat.lt_of_lt_of_le hA.card_pos
    (card_le_card_nsmul hℓ_ne_zero))
  have hsqrt_ge : (#A : ℝ) ≤ Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ)) := by
    have hmul : (#A : ℝ) * (#A : ℝ) ≤ (#(k • A) : ℝ) * (#(ℓ • A) : ℝ) :=
      mul_le_mul hk_card hℓ_card hApos.le (by positivity)
    calc
      (#A : ℝ) = Real.sqrt ((#A : ℝ) * (#A : ℝ)) := (Real.sqrt_mul_self hApos.le).symm
      _ ≤ Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ)) := Real.sqrt_le_sqrt hmul
  have hdiff_pos : (0 : ℝ) < (#(k • A - ℓ • A) : ℝ) := by
    exact_mod_cast (hk_ne.sub hℓ_ne).card_pos
  have hsqrt_pos : 0 < Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ)) :=
    lt_of_lt_of_le hApos hsqrt_ge
  have hpr : (#(k • A - ℓ • A) : ℝ) ≤ K ^ (k + ℓ) * (#A : ℝ) :=
    PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_iteratedSumset hA hK k ℓ
  have hdiv :
      (#(k • A - ℓ • A) : ℝ) / Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ)) ≤ K ^ (k + ℓ) := by
    calc
      (#(k • A - ℓ • A) : ℝ) / Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ))
          ≤ (#(k • A - ℓ • A) : ℝ) / (#A : ℝ) :=
        div_le_div_of_nonneg_left hdiff_pos.le hApos hsqrt_ge
      _ ≤ K ^ (k + ℓ) := (div_le_iff₀ hApos).mpr hpr
  rw [addRuzsaDist_def]
  calc
    Real.log ((#(k • A - ℓ • A) : ℝ) / Real.sqrt ((#(k • A) : ℝ) * (#(ℓ • A) : ℝ)))
        ≤ Real.log (K ^ (k + ℓ)) := Real.log_le_log (div_pos hdiff_pos hsqrt_pos) hdiv
    _ = ((k + ℓ : ℕ) : ℝ) * Real.log K := by rw [Real.log_pow]

/-- Iterated sumset covering under small doubling: if `A` is nonempty and `#(A + A) ≤ K * #A`,
then for every `k : ℕ` there exists `F ⊆ k • A` with `#F ≤ K ^ (k + 1)` and
`k • A ⊆ F + (A - A)`. -/
theorem ruzsa_covering_iterated_sumset {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (k : ℕ) :
    ∃ F ⊆ k • A, (#F : ℝ) ≤ K ^ (k + 1) ∧ k • A ⊆ F + (A - A) := by
  have hbound : (#(k • A + A) : ℝ) ≤ K ^ (k + 1) * (#A : ℝ) := by
    rw [← succ_nsmul]
    exact PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_sumset_le hA hK (k + 1)
  exact ruzsa_covering_add hA hbound

example :
    let A : Finset ℤ := {0, 1, 2}
    A.Nonempty ∧ #A = 3 ∧ #(A + A) = 5 ∧ #(A - A) = 5 ∧
      (#(2 • A - A) : ℝ) = 7 ∧ (#(2 • A - A) : ℝ) ≤ (5 / 3 : ℝ) ^ (2 + 1) * (#A : ℝ) := by
  intro A
  have hAne : A.Nonempty := by decide
  have hA : #A = 3 := by decide
  have hAA : #(A + A) = 5 := by decide
  have hAsub : #(A - A) = 5 := by decide
  have h21 : #(2 • A - A) = 7 := by decide
  refine ⟨hAne, hA, hAA, hAsub, by exact_mod_cast h21, ?_⟩
  rw [h21, hA]
  norm_num

end PaperLib.Finset

end PluenneckeRuzsa

/-! ### Section 3: Kneser Stabilizer Coset Structure and Cauchy–Davenport -/

section Kneser

open Finset

namespace PaperLib.Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Adding the stabilizer `H = (A + B).addStabilizer` to both summands preserves the sumset:
`(A + H) + (B + H) = A + B`. -/
theorem addStabilizer_sumset_coset_sum {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + (A + B).addStabilizer) + (B + (A + B).addStabilizer) = A + B := by
  have hAB : (A + B).Nonempty := hA.add hB
  calc
    (A + (A + B).addStabilizer) + (B + (A + B).addStabilizer)
        = (A + B) + ((A + B).addStabilizer + (A + B).addStabilizer) := by abel
    _ = (A + B) + (A + B).addStabilizer := by rw [addStabilizer_add_self hAB]
    _ = A + B := add_addStabilizer_eq_self hAB

/-- The stabilizer order `#H` of `A + B` divides `#(A + H)`. -/
theorem addStabilizer_dvd_sumset_coset_left {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A + B).addStabilizer ∣ #(A + (A + B).addStabilizer) := by
  have hAB : (A + B).Nonempty := hA.add hB
  have hHne : (A + B).addStabilizer.Nonempty := addStabilizer_nonempty hAB
  have hAH : (A + (A + B).addStabilizer).Nonempty := hA.add hHne
  have hle : AddAction.stabilizer G (A + B) ≤
      AddAction.stabilizer G (A + (A + B).addStabilizer) := by
    intro g hg
    rw [AddAction.mem_stabilizer_iff]
    have hg_mem : g ∈ (A + B).addStabilizer :=
      (mem_addStabilizer_iff_mem_stabilizer hAB).mpr hg
    have hgH : g +ᵥ (A + B).addStabilizer = (A + B).addStabilizer := by
      ext x
      simp only [mem_vadd_finset]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact add_mem_addStabilizer hAB hg_mem hh
      · intro hx
        refine ⟨-g + x, add_mem_addStabilizer hAB
          (neg_mem_addStabilizer hAB hg_mem) hx, ?_⟩
        exact add_neg_cancel_left g x
    calc
      g +ᵥ (A + (A + B).addStabilizer) = g +ᵥ ((A + B).addStabilizer + A) := by rw [add_comm]
      _ = (g +ᵥ (A + B).addStabilizer) + A := (vadd_add_assoc g _ A).symm
      _ = (A + B).addStabilizer + A := by rw [hgH]
      _ = A + (A + B).addStabilizer := add_comm _ _
  have hdvd1 : #(A + B).addStabilizer ∣ #(A + (A + B).addStabilizer).addStabilizer := by
    rw [card_addStabilizer_eq_natCard hAB, card_addStabilizer_eq_natCard hAH]
    exact AddSubgroup.card_dvd_of_injective (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle)
  exact hdvd1.trans (card_addStabilizer_dvd_card hAH)

/-- The stabilizer order `#H` of `A + B` divides `#(B + H)`. -/
theorem addStabilizer_dvd_sumset_coset_right {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A + B).addStabilizer ∣ #(B + (A + B).addStabilizer) := by
  simpa [add_comm B A] using addStabilizer_dvd_sumset_coset_left hB hA

example :
    let A : Finset (ZMod 6) := {0, 1, 3, 4}
    let B : Finset (ZMod 6) := {0, 3}
    let H := (A + B).addStabilizer
    A.Nonempty ∧ B.Nonempty ∧ #H = 2 ∧ #(A + B) < #A + #B - 1 ∧
      #(A + H) + #(B + H) - #H = #(A + B) := by
  decide

example :
    let A : Finset (ZMod 5) := {0, 1}
    let B : Finset (ZMod 5) := {0, 1, 2}
    let H := (A + B).addStabilizer
    A.Nonempty ∧ B.Nonempty ∧ #H = 1 ∧ #A + #B - 1 = #(A + B) := by
  decide

end PaperLib.Finset

namespace PaperLib.ZMod

/-- Cauchy–Davenport inequality in `ZMod p` for prime `p`, deduced directly from Kneser's
exact abelian sumset theorem via Lagrange's theorem on the stabilizer subgroup. -/
theorem cauchy_davenport_of_kneser {p : ℕ} [Fact (Nat.Prime p)]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (#A + #B - 1) ≤ #(A + B) := by
  have hAB : (A + B).Nonempty := hA.add hB
  let Hsub : AddSubgroup (ZMod p) := AddAction.stabilizer (ZMod p) (A + B)
  have hcardH : #(A + B).addStabilizer = Nat.card Hsub :=
    Finset.card_addStabilizer_eq_natCard hAB
  have hdvd_p : #(A + B).addStabilizer ∣ p := by
    rw [hcardH]
    have hlag : Nat.card Hsub ∣ Nat.card (ZMod p) :=
      AddSubgroup.card_addSubgroup_dvd_card Hsub
    have hcard_zmod : Nat.card (ZMod p) = p := by
      rw [Nat.card_eq_fintype_card, ZMod.card p]
    rwa [hcard_zmod] at hlag
  rcases (Nat.dvd_prime Fact.out).mp hdvd_p with h1 | hp
  · have hk := Finset.card_add_card_le_card_add_add_card_stabilizer hA hB
    rw [h1] at hk
    exact le_trans (min_le_right _ _) (by omega)
  · have hle : p ≤ #(A + B) := by
      calc
        p = #(A + B).addStabilizer := hp.symm
        _ ≤ #(A + B) := Nat.le_of_dvd hAB.card_pos (Finset.card_addStabilizer_dvd_card hAB)
    exact le_trans (min_le_left _ _) hle

end PaperLib.ZMod

end Kneser

/-! ### Section 4: Behrend's Lattice-Sphere 3-AP-Free Construction -/

section BehrendThreeAP

open Behrend

namespace PaperLib.Behrend

/-- The base-`(2d - 1)` encoding `Behrend.map (2 * d - 1)` preserves cardinality on every
lattice sphere `Behrend.sphere n d k`. -/
theorem card_image_sphere (n d k : ℕ) :
    #((sphere n d k).image (map (2 * d - 1))) = #(sphere n d k) := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' : ∀ i : Fin n, x i < 2 * d - 1 := by
    intro i
    have hlt : x i < d := (mem_box.mp (sphere_subset_box hx)) i
    omega
  have hy' : ∀ i : Fin n, y i < 2 * d - 1 := by
    intro i
    have hlt : y i < d := (mem_box.mp (sphere_subset_box hy)) i
    omega
  exact map_injOn hx' hy' hxy

/-- The encoded lattice sphere `(Behrend.sphere n d k).image (Behrend.map (2 * d - 1))` lies
inside `Finset.range ((2 * d - 1) ^ n)`. -/
theorem image_sphere_subset_range (n d k : ℕ) :
    (sphere n d k).image (map (2 * d - 1)) ⊆ Finset.range ((2 * d - 1) ^ n) := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
  rw [Finset.mem_range]
  rcases d with _ | d'
  · rcases n with _ | n'
    · simp
    · simp [sphere_zero_right] at hx
  · have hbox : x ∈ box n (d' + 1) := sphere_subset_box hx
    have hle : map (2 * (d' + 1) - 1) x ≤
        ∑ i : Fin n, ((d' + 1) - 1) * (2 * (d' + 1) - 1) ^ (i : ℕ) :=
      map_le_of_mem_box hbox
    have hlt : (∑ i : Fin n, d' * (2 * d' + 1) ^ (i : ℕ)) < (2 * d' + 1) ^ n :=
      sum_lt
    have hsimp : 2 * (d' + 1) - 1 = 2 * d' + 1 := by omega
    rw [hsimp] at hle ⊢
    exact lt_of_le_of_lt (by simpa using hle) hlt

/-- Explicit Behrend lattice-sphere construction of a 3-AP-free subset of
`Finset.range ((2 * d - 1) ^ n)` of size at least `d ^ n / (n * (d - 1) ^ 2 + 1)`. -/
theorem pigeonhole_sphere_threeAPFree_subset (n d : ℕ) :
    ∃ k ∈ Finset.range (n * (d - 1) ^ 2 + 1),
      (sphere n d k).image (map (2 * d - 1)) ⊆ Finset.range ((2 * d - 1) ^ n) ∧
        ThreeAPFree (((sphere n d k).image (map (2 * d - 1)) : Finset ℕ) : Set ℕ) ∧
        ((d ^ n : ℕ) : ℝ) / ((n * (d - 1) ^ 2 : ℕ) + 1 : ℝ) ≤
          (#((sphere n d k).image (map (2 * d - 1))) : ℝ) := by
  obtain ⟨k, hk, hcard⟩ := exists_large_sphere_aux n d
  refine ⟨k, hk, image_sphere_subset_range n d k, threeAPFree_image_sphere, ?_⟩
  rwa [card_image_sphere]

/-- Density form of Behrend's 3-AP-free lower bound: for every `1 ≤ N`, there exists a
3-AP-free subset `S ⊆ Finset.range N` of density at least `exp (-4 * √(log N))`. -/
theorem threeAPFree_density_lower {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ ThreeAPFree (S : Set ℕ) ∧
      Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (#S : ℝ) / (N : ℝ) := by
  obtain ⟨S, hSN, hScard, hSfree⟩ := rothNumberNat_spec N
  have hcard : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (#S : ℝ) := by
    rw [hScard]
    exact roth_lower_bound
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine ⟨S, hSN, hSfree, (le_div_iff₀ hNpos).mpr ?_⟩
  rwa [mul_comm]

end PaperLib.Behrend

namespace PaperLib.Nat

example :
    let S : Finset ℕ := {0, 1, 3, 4}
    S ⊆ Finset.range 5 ∧ ThreeAPFree (S : Set ℕ) ∧ #S = 4 := by
  decide

/-- The Roth number of `5` is at least `4`, witnessed by `{0, 1, 3, 4}`. -/
theorem rothNumberNat_five_ge_four : 4 ≤ rothNumberNat 5 := by
  have hfree : ThreeAPFree (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) := by decide
  exact ThreeAPFree.le_rothNumberNat ({0, 1, 3, 4} : Finset ℕ) hfree (by decide) (by decide)

/-- Negative witness: `{0, 1, 2}` contains the nontrivial three-term arithmetic progression
`0 + 2 = 1 + 1` and is therefore not 3-AP-free. -/
theorem not_threeAPFree_zero_one_two :
    ¬ ThreeAPFree (({0, 1, 2} : Finset ℕ) : Set ℕ) := by
  intro hfree
  have h0 : (0 : ℕ) ∈ (({0, 1, 2} : Finset ℕ) : Set ℕ) := by simp
  have h1 : (1 : ℕ) ∈ (({0, 1, 2} : Finset ℕ) : Set ℕ) := by simp
  have h2 : (2 : ℕ) ∈ (({0, 1, 2} : Finset ℕ) : Set ℕ) := by simp
  have h01 : (0 : ℕ) = 1 := hfree h0 h1 h2 (by norm_num)
  exact zero_ne_one h01

/-- Exact evaluation `rothNumberNat 3 = 2`, combining the 3-AP-free witness `{0, 1}` with the
obstruction `¬ ThreeAPFree {0, 1, 2}`. -/
theorem rothNumberNat_three_eq_two : rothNumberNat 3 = 2 := by
  apply le_antisymm
  · have hlt : rothNumberNat 3 < 3 := by
      rw [rothNumberNat_def]
      apply addRothNumber_lt_of_forall_not_threeAPFree
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      have heq : t = Finset.range 3 :=
        Finset.eq_of_subset_of_card_le ht.1 (by simpa using ht.2.ge)
      subst heq
      have hrange : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
      rw [hrange]
      exact not_threeAPFree_zero_one_two
    omega
  · have h01 : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by decide
    exact ThreeAPFree.le_rothNumberNat ({0, 1} : Finset ℕ) h01 (by decide) (by decide)

end PaperLib.Nat

end BehrendThreeAP
