/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.SpherePacking

import TauCeti.InformationTheory.Hamming

/-!
# Covering Radius, Deep Holes, Supercode Lemma, and Syndrome Column Criterion

This module develops the theory of deep holes and parity-check syndrome criteria for the covering
radius of linear codes over finite fields, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Deep holes (`CodingTheory.IsDeepHole`)**: words `u : ι → α` attaining the maximum distance
   `hammingDistInf u C = coveringRadius C` to a code `C`, basic characterizations, and existence
   of deep holes for every nonempty code (`exists_isDeepHole`).
2. **Supercode Lemma (`CodingTheory.coveringRadius_ge_hammingMinDist_of_lt`)**: any proper
   supercode `C < D` of linear codes satisfies `d_H(D) ≤ ρ(C)`.
3. **Parity-check syndrome criteria**:
   - `CodingTheory.isDeepHole_iff_not_mem_span_col_of_isParityCheckMatrix`: a word `u` is a deep
     hole of `C` if and only if its syndrome `H *ᵥ u` is not an `F`-linear combination of strictly
     fewer than `ρ(C)` columns of a parity-check matrix `H`.
   - `CodingTheory.isParityCheckMatrix_coveringRadius_le_iff`: `ρ(C) ≤ r` if and only if every
     syndrome `H *ᵥ u` lies in the `F`-span of at most `r` columns of `H`.
4. **Concrete witnesses on `repetitionCode (ZMod 2) (Fin 3)`**: exact covering radius `1`,
   positive deep-hole witness `Pi.single 0 1`, and negative witness `0`.

## Main definitions

* `CodingTheory.IsDeepHole`: predicate asserting `hammingDistInf u C = coveringRadius C`.

## Main results

* `CodingTheory.isDeepHole_def`, `CodingTheory.isDeepHole_iff`,
  `CodingTheory.IsDeepHole.hammingDistInf_eq`, `CodingTheory.IsDeepHole.le_hammingDist`,
  `CodingTheory.exists_isDeepHole`.
* `CodingTheory.coveringRadius_ge_hammingMinDist_of_lt`.
* `CodingTheory.isDeepHole_iff_not_mem_span_col_of_isParityCheckMatrix`,
  `CodingTheory.isParityCheckMatrix_coveringRadius_le_iff`.
* `CodingTheory.coveringRadius_repetitionCode_fin_three_zmod_two`,
  `CodingTheory.isDeepHole_repetitionCode_fin_three_zmod_two`,
  `CodingTheory.not_isDeepHole_zero_repetitionCode_fin_three_zmod_two`.

## References

* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland, 1997,
  `doi:10.1016/s0924-6509(97)x8001-8`.
* G. Cohen, M. G. Karpovsky, H. F. Mattson, and J. R. Schatz, *Covering radius—Survey and recent
  results*, IEEE Transactions on Information Theory, 1985, `doi:10.1109/tit.1985.1057043`.
* R. L. Graham and N. J. A. Sloane, *On the covering radius of codes*, IEEE Transactions on
  Information Theory, 1985, `doi:10.1109/tit.1985.1057039`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, `doi:10.1017/cbo9780511807077`, `ISBN 0-521-78280-5`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `ISBN 0-444-85193-3`.
-/

public section

open Finset Function Matrix Set TauCeti

namespace CodingTheory

/-! ### Deep holes of a code -/

section DeepHoles

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- A word `u : ι → α` is a **deep hole** of a code `C ⊆ ι → α` if its Hamming distance to `C`
attains the covering radius of `C`, i.e., `hammingDistInf u C = coveringRadius C`. -/
def IsDeepHole (C : Set (ι → α)) (u : ι → α) : Prop :=
  hammingDistInf u C = coveringRadius C

/-- Definitional characterization of `CodingTheory.IsDeepHole`. -/
theorem isDeepHole_def (C : Set (ι → α)) (u : ι → α) :
    IsDeepHole C u ↔ hammingDistInf u C = coveringRadius C :=
  Iff.rfl

/-- Equivalence characterization of `CodingTheory.IsDeepHole`. -/
@[simp, grind =]
theorem isDeepHole_iff {C : Set (ι → α)} {u : ι → α} :
    IsDeepHole C u ↔ hammingDistInf u C = coveringRadius C :=
  Iff.rfl

/-- A deep hole `u` of `C` has point-to-code distance equal to `coveringRadius C`. -/
theorem IsDeepHole.hammingDistInf_eq {C : Set (ι → α)} {u : ι → α} (h : IsDeepHole C u) :
    hammingDistInf u C = coveringRadius C :=
  h

/-- Every codeword `c ∈ C` is at Hamming distance at least `coveringRadius C` from any deep hole
`u` of `C`. -/
theorem IsDeepHole.le_hammingDist {C : Set (ι → α)} {u c : ι → α}
    (h : IsDeepHole C u) (hc : c ∈ C) :
    coveringRadius C ≤ hammingDist u c :=
  h ▸ hammingDistInf_le hc

/-- Every nonempty code `C ⊆ ι → α` over a finite alphabet possesses at least one deep hole. -/
theorem exists_isDeepHole {C : Set (ι → α)} (hC : C.Nonempty) :
    ∃ u : ι → α, IsDeepHole C u := by
  classical
  have : Nonempty (ι → α) := ⟨hC.some⟩
  have huniv : (Finset.univ : Finset (ι → α)).Nonempty := ⟨hC.some, Finset.mem_univ _⟩
  obtain ⟨u, -, hu⟩ :=
    Finset.exists_max_image Finset.univ (fun y : ι → α ↦ hammingDistInf y C) huniv
  refine ⟨u, le_antisymm (hammingDistInf_le_coveringRadius hC u) ?_⟩
  rw [coveringRadius_def, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ hu y (Finset.mem_univ y)

end DeepHoles

/-! ### Supercode lemma and parity-check syndrome criteria -/

section LinearCodes

private lemma mulVec_eq_sum_col_smul
    {F ι ρ : Type*} [CommSemiring F] [Fintype ι]
    (H : Matrix ρ ι F) {v : ι → F} {s : Finset ι} (hs : ∀ i, i ∉ s → v i = 0) :
    H *ᵥ v = ∑ i ∈ s, v i • H.col i := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
    smul_eq_mul, mul_comm (H k _)]
  symm
  exact Finset.sum_subset (Finset.subset_univ s) (f := fun i ↦ v i * H k i)
    fun i _ his ↦ by simp [hs i his]

private lemma exists_mem_hammingDist_lt_iff_exists_mem_span_col
    {F ι ρ : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (u : ι → F) (r : ℕ) :
    (∃ c ∈ C, hammingDist u c < r) ↔
      ∃ s : Finset ι, s.card < r ∧ H *ᵥ u ∈ Submodule.span F (H.col '' (s : Set ι)) := by
  classical
  constructor
  · rintro ⟨c, hc, hdist⟩
    let v : ι → F := u - c
    let s : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
    have hcard : s.card < r := by
      simpa [s, v, hammingDist_eq_hammingNorm_sub, hammingNorm] using hdist
    refine ⟨s, hcard, ?_⟩
    have hHv : H *ᵥ v = H *ᵥ u := by
      have hsub : v - u ∈ C := by
        simpa [v] using C.neg_mem hc
      exact (hH.sub_mem_iff_mulVec_eq v u).mp hsub
    rw [← hHv, Submodule.mem_span_image_iff_exists_fun]
    refine ⟨s, Set.Subset.rfl, fun i ↦ v i.1, ?_⟩
    rw [Finset.sum_coe_sort s fun i ↦ v i • H.col i, ← mulVec_eq_sum_col_smul H]
    intro i his
    simpa [s] using his
  · rintro ⟨s, hs_card, hspan⟩
    rw [Submodule.mem_span_image_iff_exists_fun] at hspan
    obtain ⟨t, ht_sub, a, ha⟩ := hspan
    let v : ι → F := fun i ↦ if hi : i ∈ t then a ⟨i, hi⟩ else 0
    have hha : ∑ x ∈ t, v x • H.col x = H *ᵥ u := by
      rw [← ha, ← Finset.sum_coe_sort t fun x ↦ v x • H.col x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, i.2]
    have hHv : H *ᵥ v = H *ᵥ u := by
      rw [← hha]
      exact mulVec_eq_sum_col_smul H fun i hit ↦ by simp [v, hit]
    let c : ι → F := u - v
    have hc_mem : c ∈ C := by
      rw [hH.sub_mem_iff_mulVec_eq]
      exact hHv.symm
    have hwt : hammingNorm v ≤ s.card := by
      have hsupp : (Finset.univ.filter fun i ↦ v i ≠ 0) ⊆ s := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v] at hi
        by_cases hit : i ∈ t
        · exact ht_sub hit
        · simp [hit] at hi
      exact Finset.card_le_card hsupp
    refine ⟨c, hc_mem, ?_⟩
    have huc : u - c = v := sub_sub_cancel u v
    rw [hammingDist_eq_hammingNorm_sub, huc]
    exact hwt.trans_lt hs_card

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- **Supercode Lemma**: if `C < D` is a strict inclusion of linear codes over a finite field `F`,
then the minimum Hamming distance of `D` is at most the covering radius of `C`. -/
theorem coveringRadius_ge_hammingMinDist_of_lt {C D : LinearCode F ι} (hCD : C < D) :
    (D : Set (ι → F)).hammingMinDist ≤ coveringRadius (C : Set (ι → F)) := by
  obtain ⟨y, hyD, hyC⟩ := IsConcreteLE.exists_of_lt hCD
  have hC_ne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  obtain ⟨c, hcC, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC_ne
  have hyc_mem : y - c ∈ D := D.sub_mem hyD (hCD.le hcC)
  have hyc_ne : y - c ≠ 0 := fun h0 ↦ hyC (sub_eq_zero.mp h0 ▸ hcC)
  have hmin_le : (D : Set (ι → F)).hammingMinDist ≤ hammingDist y c := by
    rw [hammingDist_eq_hammingNorm_sub]
    exact Set.hammingMinDist_le_hammingNorm D.zero_mem hyc_mem hyc_ne
  exact hmin_le.trans (hdist.trans_le (hammingDistInf_le_coveringRadius hC_ne y))

/-- **Parity-check syndrome characterization of deep holes**: for a linear code `C` with
parity-check matrix `H`, a word `u : ι → F` is a deep hole of `C` if and only if its syndrome
`H *ᵥ u` does not belong to the `F`-span of any subset of strictly fewer than `coveringRadius C`
columns of `H`. -/
theorem isDeepHole_iff_not_mem_span_col_of_isParityCheckMatrix
    {ρ : Type*} {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (u : ι → F) :
    IsDeepHole (C : Set (ι → F)) u ↔
      ∀ s : Finset ι, s.card < coveringRadius (C : Set (ι → F)) →
        H *ᵥ u ∉ Submodule.span F (H.col '' (s : Set ι)) := by
  have hC_ne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  rw [isDeepHole_iff]
  have h1 : hammingDistInf u (C : Set (ι → F)) = coveringRadius (C : Set (ι → F)) ↔
      coveringRadius (C : Set (ι → F)) ≤ hammingDistInf u (C : Set (ι → F)) :=
    ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hammingDistInf_le_coveringRadius hC_ne u) h⟩
  have h2 : coveringRadius (C : Set (ι → F)) ≤ hammingDistInf u (C : Set (ι → F)) ↔
      ¬ ∃ c ∈ C, hammingDist u c < coveringRadius (C : Set (ι → F)) := by
    constructor
    · rintro hle ⟨c, hc, hlt⟩
      exact not_lt_of_ge (hle.trans (hammingDistInf_le hc)) hlt
    · intro hnot
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf u hC_ne
      rw [← hdist]
      by_contra hlt
      exact hnot ⟨c, hc, not_le.mp hlt⟩
  rw [h1, h2, exists_mem_hammingDist_lt_iff_exists_mem_span_col hH u]
  push Not
  rfl

/-- **Syndrome-span characterization of covering radius**: for a linear code `C` with parity-check
matrix `H` and any `r : ℕ`, `coveringRadius C ≤ r` holds if and only if every syndrome `H *ᵥ u`
belongs to the `F`-span of at most `r` columns of `H`. -/
theorem isParityCheckMatrix_coveringRadius_le_iff
    {ρ : Type*} {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (r : ℕ) :
    coveringRadius (C : Set (ι → F)) ≤ r ↔
      ∀ u : ι → F, ∃ s : Finset ι,
        s.card ≤ r ∧ H *ᵥ u ∈ Submodule.span F (H.col '' (s : Set ι)) := by
  have hC_ne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  rw [coveringRadius_le_iff hC_ne]
  refine forall_congr' fun u ↦ ?_
  have h := exists_mem_hammingDist_lt_iff_exists_mem_span_col hH u (r + 1)
  simpa only [Nat.lt_succ_iff, mem_hammingBall, hammingDist_comm u, SetLike.mem_coe] using h

end LinearCodes

/-! ### Concrete witnesses on the binary triple-repetition code -/

section Witnesses

/-- The binary triple-repetition code `repetitionCode (ZMod 2) (Fin 3)` has covering radius `1`. -/
theorem coveringRadius_repetitionCode_fin_three_zmod_two :
    coveringRadius (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 1 := by
  have hnt : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nontrivial := by
    refine ⟨0, (repetitionCode (ZMod 2) (Fin 3)).zero_mem, Function.const (Fin 3) (1 : ZMod 2),
      (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩, fun h ↦ ?_⟩
    exact one_ne_zero (congrFun h 0).symm
  exact isPerfectCode_repetitionCode_fin_three_zmod_two.coveringRadius_eq hnt (by simp)

/-- **Non-vacuity witness**: the standard basis vector `Pi.single 0 1` in `Fin 3 → ZMod 2` is a deep
hole of `repetitionCode (ZMod 2) (Fin 3)`. -/
theorem isDeepHole_repetitionCode_fin_three_zmod_two :
    IsDeepHole (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
      (Pi.single (0 : Fin 3) (1 : ZMod 2)) := by
  rw [isDeepHole_iff, coveringRadius_repetitionCode_fin_three_zmod_two]
  have hC_ne : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode (ZMod 2) (Fin 3)).zero_mem⟩
  refine le_antisymm
    (coveringRadius_repetitionCode_fin_three_zmod_two ▸ hammingDistInf_le_coveringRadius hC_ne _) ?_
  rw [hammingDistInf_def]
  refine le_csInf (hC_ne.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 3)).mp hc
  fin_cases a
  · change 1 ≤ hammingDist (Pi.single (0 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) 0
    decide
  · change 1 ≤ hammingDist (Pi.single (0 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2)
        (fun _ : Fin 3 ↦ (1 : ZMod 2))
    decide

/-- **Negative witness**: the zero codeword `0` in `Fin 3 → ZMod 2` is not a deep hole of
`repetitionCode (ZMod 2) (Fin 3)`. -/
theorem not_isDeepHole_zero_repetitionCode_fin_three_zmod_two :
    ¬ IsDeepHole (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 0 := by
  rw [isDeepHole_iff, coveringRadius_repetitionCode_fin_three_zmod_two,
    hammingDistInf_eq_zero_of_mem (repetitionCode (ZMod 2) (Fin 3)).zero_mem]
  decide

end Witnesses

end CodingTheory
