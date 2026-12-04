module

public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Placement Delivery Arrays and Centralized Coded Caching

This module develops the combinatorial theory of Placement Delivery Arrays (PDAs) and centralized
coded caching systems over arbitrary packet alphabets and finite fields:

1. **Placement Delivery Arrays (`PaperLib.InformationTheory.IsPDA`)**: $(K, F, Z, S)$ arrays over
   `Option (Fin S)` encoding both uncoded cache placement (`none` / $\ast$) and multicast delivery
   schedules (`some s`), with positivity, column star-count, row/column injectivity of slots,
   strict inequality $Z < F$, non-star counts, decidability (`instDecidableIsPDA`), and
   equivalence reindexing (`IsPDA.reindex`).
2. **Useless Stars (`PaperLib.InformationTheory.IsUselessStar`)**: stars that participate in no
   $2 \times 2$ C3 subarray, characterized via `IsPDA.isUselessStar_iff_not_in_c3_subarray`.
3. **Centralized Coded Caching Schemes (`PaperLib.InformationTheory.CodedCachingScheme`,
   `PaperLib.InformationTheory.IsDecodable`)**: formal model of $F_{\mathrm{div}}$-division
   $(K, M, N)$ centralized coded caching schemes with cache placement maps, delivery broadcast maps,
   normalized memory ratio `memoryRatio`, normalized transmission rate `transmissionRate`, and the
   confusion-free characterization `isDecodable_iff_confusionFree`.
4. **PDA Realization (`IsPDA.toCodedCachingScheme`, `IsPDA.isDecodable_toCodedCachingScheme`)**:
   explicit realization of any $(K, F, Z, S)$ PDA as an $F$-division coded caching scheme over
   any additive commutative group alphabet with memory ratio $Z / F$ and transmission rate $S / F$.
5. **MDS Coded Placement (`IsPDA.toCodedPlacementScheme`,
   `IsPDA.isDecodable_toCodedPlacementScheme`)**: deleting $Z'$ useless stars per column and
   pre-encoding each $(F - Z')$-packet file via an $[F, F - Z']$ Reed--Solomon MDS code over
   $\mathbb{F}_{2^F}$ (`TauCeti.grsEvalLinearMap`, `TauCeti.isMDS_reedSolomonCode`, and
   `Set.injective_restrict_of_ncard_compl_lt_hammingMinDist`) to realize an $(F - Z')$-division
   scheme with memory ratio $(Z - Z') / (F - Z')$ and transmission rate $S / (F - Z')$, together
   with strict improvement `IsPDA.codedPlacement_improvement`.
6. **Cut-Set Lower Bound (`PaperLib.InformationTheory.cutSet_rate_lower_bound`)**:
   information-theoretic counting lower bound $s F_{\mathrm{div}} \le s Z_{\mathrm{cache}} + S$
   and $s - s (Z_{\mathrm{cache}} / F_{\mathrm{div}}) \le S / F_{\mathrm{div}}$ for any decodable
   scheme over a finite nontrivial packet alphabet and any $s \le \min(K, N)$.
7. **Concrete Witnesses (`PaperLib.InformationTheory.examplePDAFourFourTwoFour`,
   `PaperLib.InformationTheory.isPDA_examplePDAFourFourTwoFour`)**: explicit $(4, 4, 2, 4)$ PDA
   witness realizing a $4$-division $(4, 2, 4)$ coded caching scheme with $M / N = 1 / 2$ and
   $R = 1$, together with a concrete useless-star coded-placement witness.

## Main definitions

- `PaperLib.InformationTheory.IsPDA`, `PaperLib.InformationTheory.IsUselessStar`
- `PaperLib.InformationTheory.CodedCachingScheme`, `PaperLib.InformationTheory.memoryRatio`,
  `PaperLib.InformationTheory.transmissionRate`, `PaperLib.InformationTheory.IsDecodable`
- `PaperLib.InformationTheory.IsPDA.toCodedCachingScheme`,
  `PaperLib.InformationTheory.galoisFieldEvalPoints`, `PaperLib.InformationTheory.mdsPacketEncode`,
  `PaperLib.InformationTheory.IsPDA.toCodedPlacementScheme`
- `PaperLib.InformationTheory.examplePDAFourFourTwoFour`,
  `PaperLib.InformationTheory.exampleSchemeFourTwoFour`,
  `PaperLib.InformationTheory.examplePDAUselessStar`,
  `PaperLib.InformationTheory.exampleUselessStarEmbedding`,
  `PaperLib.InformationTheory.exampleCodedPlacementScheme`

## Main results

- `PaperLib.InformationTheory.isPDA_def`, `PaperLib.InformationTheory.isPDA_iff`,
  `PaperLib.InformationTheory.instDecidableIsPDA`, `PaperLib.InformationTheory.IsPDA.pos_users`,
  `PaperLib.InformationTheory.IsPDA.pos_rows`, `PaperLib.InformationTheory.IsPDA.pos_stars`,
  `PaperLib.InformationTheory.IsPDA.pos_syms`, `PaperLib.InformationTheory.IsPDA.star_count`,
  `PaperLib.InformationTheory.IsPDA.sym_surj`, `PaperLib.InformationTheory.IsPDA.pda_cond`,
  `PaperLib.InformationTheory.IsPDA.star_lt_rows`,
  `PaperLib.InformationTheory.IsPDA.col_injective_of_some`,
  `PaperLib.InformationTheory.IsPDA.row_injective_of_some`,
  `PaperLib.InformationTheory.IsPDA.nonStar_count`, `PaperLib.InformationTheory.IsPDA.reindex`
- `PaperLib.InformationTheory.isUselessStar_def`, `PaperLib.InformationTheory.isUselessStar_iff`,
  `PaperLib.InformationTheory.instDecidableIsUselessStar`,
  `PaperLib.InformationTheory.IsPDA.isUselessStar_iff_not_in_c3_subarray`
- `PaperLib.InformationTheory.memoryRatio_def`, `PaperLib.InformationTheory.memoryRatio_zero_right`,
  `PaperLib.InformationTheory.memoryRatio_mul_left`,
  `PaperLib.InformationTheory.transmissionRate_def`,
  `PaperLib.InformationTheory.transmissionRate_zero`,
  `PaperLib.InformationTheory.transmissionRate_self`,
  `PaperLib.InformationTheory.isDecodable_def`, `PaperLib.InformationTheory.isDecodable_iff`,
  `PaperLib.InformationTheory.IsDecodable.eq_of_cacheMap_eq_of_deliver_eq`,
  `PaperLib.InformationTheory.isDecodable_iff_confusionFree`
- `PaperLib.InformationTheory.IsPDA.isDecodable_toCodedCachingScheme`,
  `PaperLib.InformationTheory.IsPDA.le_of_uselessStar_embedding`,
  `PaperLib.InformationTheory.IsPDA.isDecodable_toCodedPlacementScheme`,
  `PaperLib.InformationTheory.IsPDA.codedPlacement_improvement`
- `PaperLib.InformationTheory.cutSet_rate_lower_bound`
- `PaperLib.InformationTheory.isPDA_examplePDAFourFourTwoFour`,
  `PaperLib.InformationTheory.isDecodable_exampleSchemeFourTwoFour`,
  `PaperLib.InformationTheory.memoryRatio_and_rate_exampleSchemeFourTwoFour`,
  `PaperLib.InformationTheory.isPDA_examplePDAUselessStar`,
  `PaperLib.InformationTheory.isUselessStar_examplePDAUselessStar`,
  `PaperLib.InformationTheory.isDecodable_exampleCodedPlacementScheme`

## References

- Q. Yan, M. Cheng, X. Tang, and Q. Chen, "On the Placement Delivery Array Design for Centralized
  Coded Caching Scheme," *IEEE Transactions on Information Theory*, 2017
  (DOI: 10.1109/tit.2017.2725272).
- M. A. Maddah-Ali and U. Niesen, "Fundamental Limits of Caching," *IEEE Transactions on
  Information Theory*, 2014 (DOI: 10.1109/TIT.2014.2306938).
- M. Cheng, J. Wang, X. Zhong, and Q. Wang, "A Framework of Constructing Placement Delivery Arrays
  for Centralized Coded Caching," *IEEE Transactions on Information Theory*, 2021
  (DOI: 10.1109/tit.2021.3112492).
- X. Wu, M. Cheng, C. Li, and L. Chen, "Design of Placement Delivery Arrays for Coded Caching With
  Small Subpacketizations and Flexible Memory Sizes," *IEEE Transactions on Communications*, 2022
  (DOI: 10.1109/tcomm.2022.3207838).
- R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006
  (DOI: 10.1017/CBO9780511808968, ISBN: 978-0-521-84504-5).
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003 (ISBN: 978-0-521-78280-7).
-/

public section

open Finset Function

namespace PaperLib.InformationTheory

/-! ### 1. Placement Delivery Arrays -/

section PlacementDeliveryArray

/-- A `(K, F, Z, S)` **placement delivery array** (PDA) is an `F × K` array `P` with entries
in `Option (Fin S)` (where `none` represents `*` and `some s` represents multicast slot `s`) such
that `K, F, Z, S > 0`, every column contains exactly `Z` stars (`none`), every slot `s : Fin S`
appears at least once, and any two distinct occurrences `(i₁, j₁) ≠ (i₂, j₂)` of the same slot
`s` satisfy `i₁ ≠ i₂`, `j₁ ≠ j₂`, `P i₁ j₂ = none`, and `P i₂ j₁ = none`. -/
def IsPDA {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (Z : ℕ) : Prop :=
  (0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S) ∧
  (∀ j : Fin K, (Finset.univ.filter fun i : Fin F ↦ P i j = none).card = Z) ∧
  (∀ s : Fin S, ∃ i : Fin F, ∃ j : Fin K, P i j = some s) ∧
  (∀ {i₁ i₂ : Fin F} {j₁ j₂ : Fin K} {s : Fin S},
    (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
      i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ P i₁ j₂ = none ∧ P i₂ j₁ = none)

/-- Definitional unfolding of `PaperLib.InformationTheory.IsPDA`. -/
lemma isPDA_def {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (Z : ℕ) :
    IsPDA P Z ↔
      (0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S) ∧
      (∀ j : Fin K, (Finset.univ.filter fun i : Fin F ↦ P i j = none).card = Z) ∧
      (∀ s : Fin S, ∃ i : Fin F, ∃ j : Fin K, P i j = some s) ∧
      (∀ {i₁ i₂ : Fin F} {j₁ j₂ : Fin K} {s : Fin S},
        (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
          i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ P i₁ j₂ = none ∧ P i₂ j₁ = none) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.InformationTheory.IsPDA`. -/
@[grind =]
theorem isPDA_iff {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (Z : ℕ) :
    IsPDA P Z ↔
      (0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S) ∧
      (∀ j : Fin K, (Finset.univ.filter fun i : Fin F ↦ P i j = none).card = Z) ∧
      (∀ s : Fin S, ∃ i : Fin F, ∃ j : Fin K, P i j = some s) ∧
      (∀ {i₁ i₂ : Fin F} {j₁ j₂ : Fin K} {s : Fin S},
        (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
          i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ P i₁ j₂ = none ∧ P i₂ j₁ = none) :=
  Iff.rfl

/-- Decidability of `IsPDA P Z` for concrete finite arrays. -/
instance instDecidableIsPDA {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (Z : ℕ) :
    Decidable (IsPDA P Z) :=
  decidable_of_iff
    ((0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S) ∧
     (∀ j : Fin K, (Finset.univ.filter fun i : Fin F ↦ P i j = none).card = Z) ∧
     (∀ s : Fin S, ∃ i : Fin F, ∃ j : Fin K, P i j = some s) ∧
     (∀ (i₁ i₂ : Fin F) (j₁ j₂ : Fin K) (s : Fin S),
       (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
         i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ P i₁ j₂ = none ∧ P i₂ j₁ = none))
    (isPDA_iff P Z).symm

/-- A `(K, F, Z, S)` PDA has positive user count `0 < K`. -/
theorem IsPDA.pos_users {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) : 0 < K :=
  hP.1.1

/-- A `(K, F, Z, S)` PDA has positive row (subpacketization) count `0 < F`. -/
theorem IsPDA.pos_rows {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) : 0 < F :=
  hP.1.2.1

/-- A `(K, F, Z, S)` PDA has positive column star count `0 < Z`. -/
theorem IsPDA.pos_stars {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) : 0 < Z :=
  hP.1.2.2.1

/-- A `(K, F, Z, S)` PDA has positive broadcast slot count `0 < S`. -/
theorem IsPDA.pos_syms {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) : 0 < S :=
  hP.1.2.2.2

/-- Every column `j : Fin K` of a `(K, F, Z, S)` PDA contains exactly `Z` stars (`none`). -/
theorem IsPDA.star_count {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) (j : Fin K) :
    (Finset.univ.filter fun i : Fin F ↦ P i j = none).card = Z :=
  hP.2.1 j

/-- Every multicast slot `s : Fin S` appears at least once in a `(K, F, Z, S)` PDA. -/
theorem IsPDA.sym_surj {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) (s : Fin S) :
    ∃ i : Fin F, ∃ j : Fin K, P i j = some s :=
  hP.2.2.1 s

/-- The PDA C3 condition: distinct occurrences `(i₁, j₁) ≠ (i₂, j₂)` of the same slot `s` lie
in distinct rows and columns and have stars (`none`) at both off-diagonal positions. -/
theorem IsPDA.pda_cond {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) {i₁ i₂ : Fin F} {j₁ j₂ : Fin K} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ P i₁ j₂ = none ∧ P i₂ j₁ = none :=
  hP.2.2.2 hne h₁ h₂

/-- In any `(K, F, Z, S)` PDA, the column star count `Z` is strictly less than `F`. -/
theorem IsPDA.star_lt_rows {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) : Z < F := by
  obtain ⟨i₀, j₀, hij⟩ := hP.sym_surj ⟨0, hP.pos_syms⟩
  have hi₀ : i₀ ∉ Finset.univ.filter fun i : Fin F ↦ P i j₀ = none := by
    simp [hij]
  have hss : (Finset.univ.filter fun i : Fin F ↦ P i j₀ = none) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hlt := Finset.card_lt_card hss
  rw [hP.star_count j₀, Finset.card_univ, Fintype.card_fin] at hlt
  exact hlt

/-- Every slot `s : Fin S` appears at most once in each column of a PDA. -/
theorem IsPDA.col_injective_of_some {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) {i₁ i₂ : Fin F} {j : Fin K} {s : Fin S}
    (h₁ : P i₁ j = some s) (h₂ : P i₂ j = some s) : i₁ = i₂ := by
  by_contra hne
  have hpair : (i₁, j) ≠ (i₂, j) := fun h ↦ hne (Prod.ext_iff.mp h).1
  exact (hP.pda_cond hpair h₁ h₂).2.1 rfl

/-- Every slot `s : Fin S` appears at most once in each row of a PDA. -/
theorem IsPDA.row_injective_of_some {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) {i : Fin F} {j₁ j₂ : Fin K} {s : Fin S}
    (h₁ : P i j₁ = some s) (h₂ : P i j₂ = some s) : j₁ = j₂ := by
  by_contra hne
  have hpair : (i, j₁) ≠ (i, j₂) := fun h ↦ hne (Prod.ext_iff.mp h).2
  exact (hP.pda_cond hpair h₁ h₂).1 rfl

/-- Every column `j : Fin K` of a `(K, F, Z, S)` PDA contains `F - Z` non-star entries. -/
theorem IsPDA.nonStar_count {K F S Z : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) (j : Fin K) :
    (Finset.univ.filter fun i : Fin F ↦ P i j ≠ none).card = F - Z := by
  have hcongr : (Finset.univ.filter fun i : Fin F ↦ P i j ≠ none) =
      Finset.univ.filter (fun i : Fin F ↦ ¬ P i j = none) :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hcongr]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin F))) (fun i ↦ P i j = none)
  rw [hP.star_count j, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- Reindexing rows, columns, and multicast symbols along equivalences preserves `IsPDA`. -/
theorem IsPDA.reindex {K K' F F' S S' Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (eRow : Fin F' ≃ Fin F) (eCol : Fin K' ≃ Fin K) (eSym : Fin S ≃ Fin S') :
    IsPDA (fun i j ↦ (P (eRow i) (eCol j)).map eSym) Z := by
  refine ⟨⟨?_, ?_, hP.pos_stars, ?_⟩, fun j' ↦ ?_, fun s' ↦ ?_,
      @fun i₁ i₂ j₁ j₂ s' hne h₁ h₂ ↦ ?_⟩
  · exact Fin.pos_iff_nonempty.mpr ⟨eCol.symm ⟨0, hP.pos_users⟩⟩
  · exact Fin.pos_iff_nonempty.mpr ⟨eRow.symm ⟨0, hP.pos_rows⟩⟩
  · exact Fin.pos_iff_nonempty.mpr ⟨eSym ⟨0, hP.pos_syms⟩⟩
  · have hcard : (Finset.univ.filter fun i' : Fin F' ↦
        (P (eRow i') (eCol j')).map eSym = none).card =
        (Finset.univ.filter fun i : Fin F ↦ P i (eCol j') = none).card := by
      refine Finset.card_nbij' (fun i' ↦ eRow i') (fun i ↦ eRow.symm i) ?_ ?_ ?_ ?_
      · intro i' hi'
        rw [Finset.mem_coe, Finset.mem_filter] at hi' ⊢
        exact ⟨Finset.mem_univ _, Option.map_eq_none_iff.mp hi'.2⟩
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, Option.map_eq_none_iff.mpr (by simpa using hi.2)⟩
      · intro i' _
        exact Equiv.symm_apply_apply eRow i'
      · intro i _
        exact Equiv.apply_symm_apply eRow i
    rw [hcard, hP.star_count (eCol j')]
  · obtain ⟨i, j, hij⟩ := hP.sym_surj (eSym.symm s')
    exact ⟨eRow.symm i, eCol.symm j, by simp [hij]⟩
  · simp only [Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨s₁, hs₁, rfl⟩ := h₁
    obtain ⟨s₂, hs₂, hs_eq⟩ := h₂
    obtain rfl : s₂ = s₁ := eSym.injective hs_eq
    have hpair : (eRow i₁, eCol j₁) ≠ (eRow i₂, eCol j₂) := by
      intro h
      apply hne
      ext1
      · exact eRow.injective (Prod.ext_iff.mp h).1
      · exact eCol.injective (Prod.ext_iff.mp h).2
    obtain ⟨hr, hc, h12, h21⟩ := hP.pda_cond hpair hs₁ hs₂
    exact ⟨fun h ↦ hr (congrArg eRow h), fun h ↦ hc (congrArg eCol h),
      by simp [h12], by simp [h21]⟩

end PlacementDeliveryArray

/-! ### 2. Useless Stars -/

section UselessStars

/-- A star entry `P i j = none` is **useless** if there are no row `i'` and column `j'` such that
`P i j'` and `P i' j` hold the same multicast slot `s`. -/
def IsUselessStar {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (i : Fin F) (j : Fin K) :
    Prop :=
  P i j = none ∧ ¬ ∃ (i' : Fin F) (j' : Fin K) (s : Fin S), P i j' = some s ∧ P i' j = some s

/-- Definitional unfolding of `PaperLib.InformationTheory.IsUselessStar`. -/
lemma isUselessStar_def {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (i : Fin F)
    (j : Fin K) :
    IsUselessStar P i j ↔
      P i j = none ∧
        ¬ ∃ (i' : Fin F) (j' : Fin K) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- Logical characterization of `PaperLib.InformationTheory.IsUselessStar`. -/
@[grind =]
theorem isUselessStar_iff {K F S : ℕ} (P : Fin F → Fin K → Option (Fin S)) (i : Fin F)
    (j : Fin K) :
    IsUselessStar P i j ↔
      P i j = none ∧
        ¬ ∃ (i' : Fin F) (j' : Fin K) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- Decidability of `IsUselessStar P i j` for concrete finite arrays. -/
instance instDecidableIsUselessStar {K F S : ℕ}
    (P : Fin F → Fin K → Option (Fin S)) (i : Fin F) (j : Fin K) :
    Decidable (IsUselessStar P i j) :=
  decidable_of_iff
    (P i j = none ∧
      ¬ ∃ (i' : Fin F) (j' : Fin K) (s : Fin S), P i j' = some s ∧ P i' j = some s)
    (isUselessStar_iff P i j).symm

/-- In a PDA, a star `(i, j)` is useless if and only if it is not contained in any `2 × 2` C3
subarray formed with another row `i' ≠ i` and column `j' ≠ j`. -/
theorem IsPDA.isUselessStar_iff_not_in_c3_subarray {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z) (i : Fin F) (j : Fin K) :
    IsUselessStar P i j ↔
      P i j = none ∧
        ¬ ∃ (i' : Fin F) (j' : Fin K) (s : Fin S),
          i ≠ i' ∧ j ≠ j' ∧ P i j' = some s ∧ P i' j = some s ∧ P i' j' = none := by
  rw [isUselessStar_iff]
  refine and_congr_right fun hij ↦ ⟨fun h ⟨i', j', s, _, _, h1, h2, _⟩ ↦ h ⟨i', j', s, h1, h2⟩,
    fun h ⟨i', j', s, h1, h2⟩ ↦ ?_⟩
  have hii' : i ≠ i' := by
    rintro rfl
    rw [hij] at h2
    cases h2
  have hjj' : j ≠ j' := by
    rintro rfl
    rw [hij] at h1
    cases h1
  have hpair : (i, j') ≠ (i', j) := fun hp ↦ hii' (Prod.ext_iff.mp hp).1
  obtain ⟨_, _, _, hi'j'⟩ := hP.pda_cond hpair h1 h2
  exact h ⟨i', j', s, hii', hjj', h1, h2, hi'j'⟩

end UselessStars

/-! ### 3. Centralized Coded Caching Schemes -/

section CodedCachingScheme

/-- An `F_div`-division centralized coded caching scheme for `K` users and `N` files over packet
alphabet `α`, with per-user cache capacity `Z_cache` packets and broadcast length `S` packets. -/
@[ext]
structure CodedCachingScheme (K N F_div Z_cache S : ℕ) (α : Type*) where
  /-- Cache placement map producing user `k`'s `Z_cache` cached packets from the `N` files. -/
  cacheMap : Fin K → (Fin N → Fin F_div → α) → (Fin Z_cache → α)
  /-- Delivery broadcast map producing `S` transmitted packets from demands `d` and files. -/
  deliver : (Fin K → Fin N) → (Fin N → Fin F_div → α) → (Fin S → α)

/-- Normalized cache memory ratio `M / N = Z_cache / (N * F_div)` of a coded caching scheme. -/
def memoryRatio (N F_div Z_cache : ℕ) : ℚ :=
  (Z_cache : ℚ) / (N * F_div)

/-- Definitional unfolding of `PaperLib.InformationTheory.memoryRatio`. -/
lemma memoryRatio_def (N F_div Z_cache : ℕ) :
    memoryRatio N F_div Z_cache = (Z_cache : ℚ) / (N * F_div) := by
  rfl

/-- Zero cache capacity yields memory ratio `0`. -/
@[simp]
theorem memoryRatio_zero_right (N F_div : ℕ) :
    memoryRatio N F_div 0 = 0 := by
  simp [memoryRatio_def]

/-- Cancellation of the file count `N` in `memoryRatio N F_div (N * Z)` when `N ≠ 0`. -/
@[simp]
theorem memoryRatio_mul_left {N : ℕ} (hN : N ≠ 0) (F_div Z : ℕ) :
    memoryRatio N F_div (N * Z) = (Z : ℚ) / F_div := by
  rw [memoryRatio_def]
  push_cast
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

/-- Normalized broadcast transmission rate `R = S / F_div` of a coded caching scheme. -/
def transmissionRate (F_div S : ℕ) : ℚ :=
  (S : ℚ) / F_div

/-- Definitional unfolding of `PaperLib.InformationTheory.transmissionRate`. -/
lemma transmissionRate_def (F_div S : ℕ) :
    transmissionRate F_div S = (S : ℚ) / F_div := by
  rfl

/-- Zero broadcast length yields transmission rate `0`. -/
@[simp]
theorem transmissionRate_zero (F_div : ℕ) :
    transmissionRate F_div 0 = 0 := by
  simp [transmissionRate_def]

/-- Broadcasting `F_div` packets when `F_div ≠ 0` yields transmission rate `1`. -/
@[simp]
theorem transmissionRate_self {F_div : ℕ} (hF : F_div ≠ 0) :
    transmissionRate F_div F_div = 1 := by
  rw [transmissionRate_def]
  exact div_self (Nat.cast_ne_zero.mpr hF)

/-- A coded caching scheme `scheme` is **decodable** if every user `k : Fin K` under every demand
vector `d : Fin K → Fin N` admits a decoder recovering its requested file `W (d k)` from
`scheme.cacheMap k W` and `scheme.deliver d W` for every file library `W`. -/
def IsDecodable {K N F_div Z_cache S : ℕ} {α : Type*}
    (scheme : CodedCachingScheme K N F_div Z_cache S α) : Prop :=
  ∀ (k : Fin K) (d : Fin K → Fin N),
    ∃ decode : (Fin Z_cache → α) → (Fin S → α) → (Fin F_div → α),
      ∀ W : Fin N → Fin F_div → α, decode (scheme.cacheMap k W) (scheme.deliver d W) = W (d k)

/-- Definitional unfolding of `PaperLib.InformationTheory.IsDecodable`. -/
lemma isDecodable_def {K N F_div Z_cache S : ℕ} {α : Type*}
    (scheme : CodedCachingScheme K N F_div Z_cache S α) :
    IsDecodable scheme ↔
      ∀ (k : Fin K) (d : Fin K → Fin N),
        ∃ decode : (Fin Z_cache → α) → (Fin S → α) → (Fin F_div → α),
          ∀ W : Fin N → Fin F_div → α,
            decode (scheme.cacheMap k W) (scheme.deliver d W) = W (d k) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.InformationTheory.IsDecodable`. -/
@[grind =]
theorem isDecodable_iff {K N F_div Z_cache S : ℕ} {α : Type*}
    (scheme : CodedCachingScheme K N F_div Z_cache S α) :
    IsDecodable scheme ↔
      ∀ (k : Fin K) (d : Fin K → Fin N),
        ∃ decode : (Fin Z_cache → α) → (Fin S → α) → (Fin F_div → α),
          ∀ W : Fin N → Fin F_div → α,
            decode (scheme.cacheMap k W) (scheme.deliver d W) = W (d k) :=
  Iff.rfl

/-- Agreement of cache contents and broadcast symbols forces equality of the requested files in any
decodable coded caching scheme. -/
theorem IsDecodable.eq_of_cacheMap_eq_of_deliver_eq {K N F_div Z_cache S : ℕ} {α : Type*}
    {scheme : CodedCachingScheme K N F_div Z_cache S α} (h : IsDecodable scheme)
    {k : Fin K} {d : Fin K → Fin N} {W₁ W₂ : Fin N → Fin F_div → α}
    (hcache : scheme.cacheMap k W₁ = scheme.cacheMap k W₂)
    (hdeliv : scheme.deliver d W₁ = scheme.deliver d W₂) :
    W₁ (d k) = W₂ (d k) := by
  obtain ⟨decode, hdecode⟩ := h k d
  rw [← hdecode W₁, ← hdecode W₂, hcache, hdeliv]

/-- **Confusion-free characterization** for nonempty alphabets: a coded caching scheme is decodable
if and only if equal user caches and equal server broadcasts force equal requested files. -/
theorem isDecodable_iff_confusionFree {K N F_div Z_cache S : ℕ} {α : Type*} [Nonempty α]
    (scheme : CodedCachingScheme K N F_div Z_cache S α) :
    IsDecodable scheme ↔
      ∀ (k : Fin K) (d : Fin K → Fin N) (W₁ W₂ : Fin N → Fin F_div → α),
        scheme.cacheMap k W₁ = scheme.cacheMap k W₂ →
        scheme.deliver d W₁ = scheme.deliver d W₂ →
        W₁ (d k) = W₂ (d k) := by
  classical
  refine ⟨fun h _ _ _ _ hcache hdeliv ↦ h.eq_of_cacheMap_eq_of_deliver_eq hcache hdeliv,
    fun h k d ↦ ?_⟩
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun z y ↦
    if hex : ∃ W : Fin N → Fin F_div → α, scheme.cacheMap k W = z ∧ scheme.deliver d W = y
    then (Classical.choose hex) (d k)
    else fun _ ↦ a₀, fun W ↦ ?_⟩
  have hex : ∃ W' : Fin N → Fin F_div → α,
      scheme.cacheMap k W' = scheme.cacheMap k W ∧ scheme.deliver d W' = scheme.deliver d W :=
    ⟨W, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨hcache, hdeliv⟩ := Classical.choose_spec hex
  exact h k d (Classical.choose hex) W hcache hdeliv

end CodedCachingScheme

/-! ### 4. PDA Realization (Uncoded Placement) -/

section PDAScheme

/-- The `F`-division `(K, M, N)` coded caching scheme realized by a `(K, F, Z, S)` PDA `P` over an
additive commutative group alphabet `α`: user `k` caches packet `j` of every file whenever
`P j k = none`, and in slot `s` the server broadcasts the sum of `W (d k') j'` over all `(j', k')`
with `P j' k' = some s`. -/
noncomputable def IsPDA.toCodedCachingScheme {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (N : ℕ) (α : Type*) [AddCommGroup α] :
    CodedCachingScheme K N F (N * Z) S α where
  cacheMap k W idx :=
    let nr := finProdFinEquiv.symm idx
    let stars := Finset.univ.filter fun j : Fin F ↦ P j k = none
    let j := (stars.equivFin.symm (finCongr (hP.star_count k).symm nr.2)).1
    W nr.1 j
  deliver d W s :=
    ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s }, W (d p.1.2) p.1.1

private lemma toCodedCachingScheme_cacheMap_star {K F S Z N : ℕ} (α : Type*) [AddCommGroup α]
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (k : Fin K) (n : Fin N) {j : Fin F} (hj : P j k = none) :
    ∃ idx : Fin (N * Z), ∀ W : Fin N → Fin F → α,
      (hP.toCodedCachingScheme N α).cacheMap k W idx = W n j := by
  let stars := Finset.univ.filter fun i : Fin F ↦ P i k = none
  have hj_mem : j ∈ stars := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  let r : Fin Z := finCongr (hP.star_count k) (stars.equivFin ⟨j, hj_mem⟩)
  refine ⟨finProdFinEquiv (n, r), fun W ↦ ?_⟩
  dsimp only [IsPDA.toCodedCachingScheme]
  rw [Equiv.symm_apply_apply]
  have hr : finCongr (hP.star_count k).symm r = stars.equivFin ⟨j, hj_mem⟩ := by
    ext
    simp [r]
  rw [hr, Equiv.symm_apply_apply]

/-- Every `(K, F, Z, S)` PDA realizes a decodable `F`-division coded caching scheme. -/
theorem IsPDA.isDecodable_toCodedCachingScheme {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (N : ℕ) (α : Type*) [AddCommGroup α] :
    IsDecodable (hP.toCodedCachingScheme N α) := by
  classical
  rw [isDecodable_iff_confusionFree]
  intro k d W₁ W₂ hcache hdeliv
  ext j
  cases hjk : P j k with
  | none =>
    obtain ⟨idx, hidx⟩ := toCodedCachingScheme_cacheMap_star α hP k (d k) hjk
    rw [← hidx W₁, ← hidx W₂, hcache]
  | some s =>
    have hs_eq : ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s }, W₁ (d p.1.2) p.1.1 =
        ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s }, W₂ (d p.1.2) p.1.1 :=
      congrFun hdeliv s
    let p₀ : { p : Fin F × Fin K // P p.1 p.2 = some s } := ⟨(j, k), hjk⟩
    have hp₀ : p₀ ∈ (Finset.univ : Finset { p : Fin F × Fin K // P p.1 p.2 = some s }) :=
      Finset.mem_univ p₀
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ W₁ (d p.1.2) p.1.1) hp₀,
      ← Finset.add_sum_erase Finset.univ (fun p ↦ W₂ (d p.1.2) p.1.1) hp₀] at hs_eq
    have herase : ∑ p ∈ Finset.univ.erase p₀, W₁ (d p.1.2) p.1.1 =
        ∑ p ∈ Finset.univ.erase p₀, W₂ (d p.1.2) p.1.1 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have hpair : (p.1.1, p.1.2) ≠ (j, k) := fun h ↦ hne (Subtype.ext (Prod.ext_iff.mp h |>
        fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2))
      have hp_star : P p.1.1 k = none := (hP.pda_cond hpair p.2 hjk).2.2.1
      obtain ⟨idx, hidx⟩ := toCodedCachingScheme_cacheMap_star α hP k (d p.1.2) hp_star
      rw [← hidx W₁, ← hidx W₂, hcache]
    rw [herase] at hs_eq
    exact add_right_cancel hs_eq

end PDAScheme

/-! ### 5. MDS Coded Placement -/

section CodedPlacement

/-- If each column of a `(K, F, Z, S)` PDA has `Z'` embedded useless stars, then `Z' ≤ Z`. -/
theorem IsPDA.le_of_uselessStar_embedding {K F S Z Z' : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (del : Fin K → Fin Z' ↪ Fin F) (hdel : ∀ k u, IsUselessStar P (del k u) k) :
    Z' ≤ Z := by
  let k₀ : Fin K := ⟨0, hP.pos_users⟩
  have hsub : Finset.univ.map (del k₀) ⊆ Finset.univ.filter fun j : Fin F ↦ P j k₀ = none := by
    intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdel k₀ u).1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hP.star_count k₀] at hcard
  exact hcard

/-- Canonical injective evaluation locus `Fin F ↪ GaloisField 2 F` for any `0 < F`. -/
noncomputable def galoisFieldEvalPoints (F : ℕ) (hF : 0 < F) :
    Fin F ↪ GaloisField 2 F := by
  have := Fintype.ofFinite (GaloisField 2 F)
  have hcard : Fintype.card (Fin F) ≤ Fintype.card (GaloisField 2 F) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 F hF.ne']
    exact Nat.lt_two_pow_self.le
  exact Classical.choice (Function.Embedding.nonempty_of_card_le hcard)

/-- Reed--Solomon MDS packet encoder mapping an `(F - Z')`-packet file over `GaloisField 2 F` to
an `F`-packet codeword via `TauCeti.grsEvalLinearMap`. -/
noncomputable def mdsPacketEncode (F : ℕ) (hF : 0 < F) (Z' : ℕ)
    (w : Fin (F - Z') → GaloisField 2 F) : Fin F → GaloisField 2 F :=
  TauCeti.grsEvalLinearMap (galoisFieldEvalPoints F hF) 1 (F - Z')
    ((Polynomial.degreeLTEquiv (GaloisField 2 F) (F - Z')).symm w)

private lemma mdsPacketEncode_eq_of_eq_on {F Z' : ℕ} (hF : 0 < F) (hZ' : Z' < F)
    {s : Set (Fin F)} (hs : sᶜ.ncard ≤ Z')
    {w₁ w₂ : Fin (F - Z') → GaloisField 2 F}
    (heq : ∀ j ∈ s, mdsPacketEncode F hF Z' w₁ j = mdsPacketEncode F hF Z' w₂ j) :
    w₁ = w₂ := by
  classical
  let α := galoisFieldEvalPoints F hF
  let C := TauCeti.reedSolomonCode α (F - Z')
  have hmds : TauCeti.IsMDS C :=
    TauCeti.isMDS_reedSolomonCode α.injective (by omega) (by simp)
  have hdist : (C : Set (Fin F → GaloisField 2 F)).hammingMinDist = Z' + 1 := by
    rw [hmds.hammingMinDist_eq, TauCeti.finrank_reedSolomonCode α.injective (by simp),
      Fintype.card_fin]
    omega
  have hsc : sᶜ.ncard < (C : Set (Fin F → GaloisField 2 F)).hammingMinDist := by
    omega
  have hinj_res := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  have hmem₁ : mdsPacketEncode F hF Z' w₁ ∈ C := by
    dsimp only [C]
    rw [mdsPacketEncode, TauCeti.reedSolomonCode_def, TauCeti.grsCode_def]
    exact LinearMap.mem_range_self _ _
  have hmem₂ : mdsPacketEncode F hF Z' w₂ ∈ C := by
    dsimp only [C]
    rw [mdsPacketEncode, TauCeti.reedSolomonCode_def, TauCeti.grsCode_def]
    exact LinearMap.mem_range_self _ _
  have hres_eq : (fun j : s ↦ (⟨mdsPacketEncode F hF Z' w₁, hmem₁⟩ : C).1 j) =
      (fun j : s ↦ (⟨mdsPacketEncode F hF Z' w₂, hmem₂⟩ : C).1 j) := by
    ext ⟨j, hj⟩
    exact heq j hj
  have hcode_eq : mdsPacketEncode F hF Z' w₁ = mdsPacketEncode F hF Z' w₂ :=
    congrArg Subtype.val (hinj_res hres_eq)
  have hinj_enc := TauCeti.injective_grsEvalLinearMap α.injective 1
    (by simp : F - Z' ≤ Fintype.card (Fin F))
  exact (Polynomial.degreeLTEquiv (GaloisField 2 F) (F - Z')).symm.injective (hinj_enc hcode_eq)

private lemma keptStarFinset_card {K F S Z Z' : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsPDA P Z) (del : Fin K → Fin Z' ↪ Fin F)
    (hdel : ∀ k u, IsUselessStar P (del k u) k) (k : Fin K) :
    ((Finset.univ.filter fun j : Fin F ↦ P j k = none) \ Finset.univ.map (del k)).card =
      Z - Z' := by
  have hsub : Finset.univ.map (del k) ⊆ Finset.univ.filter fun j : Fin F ↦ P j k = none := by
    intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdel k u).1⟩
  rw [Finset.card_sdiff_of_subset hsub, hP.star_count k,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The `(F - Z')`-division coded caching scheme over `GaloisField 2 F` obtained by deleting
`Z'` useless stars per column from a `(K, F, Z, S)` PDA `P` and encoding each `(F - Z')`-packet
file via an `[F, F - Z']` Reed--Solomon MDS code. -/
noncomputable def IsPDA.toCodedPlacementScheme {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (Z' : ℕ) (del : Fin K → Fin Z' ↪ Fin F)
    (hdel : ∀ k u, IsUselessStar P (del k u) k) (N : ℕ) :
    CodedCachingScheme K N (F - Z') (N * (Z - Z')) S (GaloisField 2 F) where
  cacheMap k W idx :=
    let nr := finProdFinEquiv.symm idx
    let kept := (Finset.univ.filter fun j : Fin F ↦ P j k = none) \ Finset.univ.map (del k)
    let hcard : kept.card = Z - Z' := by
      have hsub : Finset.univ.map (del k) ⊆
          Finset.univ.filter fun j : Fin F ↦ P j k = none := by
        intro j hj
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdel k u).1⟩
      rw [Finset.card_sdiff_of_subset hsub, hP.star_count k,
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let j := (kept.equivFin.symm (finCongr hcard.symm nr.2)).1
    mdsPacketEncode F hP.pos_rows Z' (W nr.1) j
  deliver d W s :=
    ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s },
      mdsPacketEncode F hP.pos_rows Z' (W (d p.1.2)) p.1.1

private lemma toCodedPlacementScheme_cacheMap_kept {K F S Z Z' N : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (del : Fin K → Fin Z' ↪ Fin F) (hdel : ∀ k u, IsUselessStar P (del k u) k)
    (k : Fin K) (n : Fin N) {j : Fin F} (hj : P j k = none)
    (hj_not_del : j ∉ Finset.univ.map (del k)) :
    ∃ idx : Fin (N * (Z - Z')), ∀ W : Fin N → Fin (F - Z') → GaloisField 2 F,
      (hP.toCodedPlacementScheme Z' del hdel N).cacheMap k W idx =
        mdsPacketEncode F hP.pos_rows Z' (W n) j := by
  let kept := (Finset.univ.filter fun i : Fin F ↦ P i k = none) \ Finset.univ.map (del k)
  have hj_mem : j ∈ kept :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hj_not_del⟩
  let hcard := keptStarFinset_card hP del hdel k
  let r : Fin (Z - Z') := finCongr hcard (kept.equivFin ⟨j, hj_mem⟩)
  refine ⟨finProdFinEquiv (n, r), fun W ↦ ?_⟩
  dsimp only [IsPDA.toCodedPlacementScheme]
  rw [Equiv.symm_apply_apply]
  have hr : finCongr hcard.symm r = kept.equivFin ⟨j, hj_mem⟩ := by
    ext
    simp [r]
  rw [hr, Equiv.symm_apply_apply]

/-- Deleting `Z'` useless stars per column from a `(K, F, Z, S)` PDA and pre-encoding files with
an `[F, F - Z']` Reed--Solomon MDS code yields a decodable `(F - Z')`-division coded caching
scheme. -/
theorem IsPDA.isDecodable_toCodedPlacementScheme {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    (Z' : ℕ) (del : Fin K → Fin Z' ↪ Fin F)
    (hdel : ∀ k u, IsUselessStar P (del k u) k) (N : ℕ) :
    IsDecodable (hP.toCodedPlacementScheme Z' del hdel N) := by
  classical
  rw [isDecodable_iff_confusionFree]
  intro k d W₁ W₂ hcache hdeliv
  have hZ'lt : Z' < F := (hP.le_of_uselessStar_embedding del hdel).trans_lt hP.star_lt_rows
  let s_keep : Set (Fin F) := { j : Fin F | j ∉ Finset.univ.map (del k) }
  have hsc : s_keepᶜ.ncard ≤ Z' := by
    have hcompl : s_keepᶜ = ((Finset.univ.map (del k) : Finset (Fin F)) : Set (Fin F)) := by
      ext j
      simp [s_keep]
    rw [hcompl, Set.ncard_coe_finset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine mdsPacketEncode_eq_of_eq_on hP.pos_rows hZ'lt hsc fun j hj_keep ↦ ?_
  have hj_not_del : j ∉ Finset.univ.map (del k) := hj_keep
  cases hjk : P j k with
  | none =>
    obtain ⟨idx, hidx⟩ := toCodedPlacementScheme_cacheMap_kept hP del hdel k (d k) hjk hj_not_del
    rw [← hidx W₁, ← hidx W₂, hcache]
  | some s =>
    have hs_eq :
        ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s },
          mdsPacketEncode F hP.pos_rows Z' (W₁ (d p.1.2)) p.1.1 =
        ∑ p : { p : Fin F × Fin K // P p.1 p.2 = some s },
          mdsPacketEncode F hP.pos_rows Z' (W₂ (d p.1.2)) p.1.1 :=
      congrFun hdeliv s
    let p₀ : { p : Fin F × Fin K // P p.1 p.2 = some s } := ⟨(j, k), hjk⟩
    have hp₀ : p₀ ∈ (Finset.univ : Finset { p : Fin F × Fin K // P p.1 p.2 = some s }) :=
      Finset.mem_univ p₀
    rw [← Finset.add_sum_erase Finset.univ
        (fun p ↦ mdsPacketEncode F hP.pos_rows Z' (W₁ (d p.1.2)) p.1.1) hp₀,
      ← Finset.add_sum_erase Finset.univ
        (fun p ↦ mdsPacketEncode F hP.pos_rows Z' (W₂ (d p.1.2)) p.1.1) hp₀] at hs_eq
    have herase :
        ∑ p ∈ Finset.univ.erase p₀,
          mdsPacketEncode F hP.pos_rows Z' (W₁ (d p.1.2)) p.1.1 =
        ∑ p ∈ Finset.univ.erase p₀,
          mdsPacketEncode F hP.pos_rows Z' (W₂ (d p.1.2)) p.1.1 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have hpair : (p.1.1, p.1.2) ≠ (j, k) := fun h ↦ hne (Subtype.ext (Prod.ext_iff.mp h |>
        fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2))
      have hp_star : P p.1.1 k = none := (hP.pda_cond hpair p.2 hjk).2.2.1
      have hp_not_del : p.1.1 ∉ Finset.univ.map (del k) := by
        intro hmem
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
        have hus : IsUselessStar P p.1.1 k := hu ▸ hdel k u
        exact hus.2 ⟨j, p.1.2, s, p.2, hjk⟩
      obtain ⟨idx, hidx⟩ :=
        toCodedPlacementScheme_cacheMap_kept hP del hdel k (d p.1.2) hp_star hp_not_del
      rw [← hidx W₁, ← hidx W₂, hcache]
    rw [herase] at hs_eq
    exact add_right_cancel hs_eq

/-- Deleting `Z' > 0` useless stars per column from a `(K, F, Z, S)` PDA strictly reduces both
the memory ratio `(Z - Z') / (F - Z') < Z / F` and the subpacketization level `F - Z' < F`. -/
theorem IsPDA.codedPlacement_improvement {K F S Z : ℕ}
    {P : Fin F → Fin K → Option (Fin S)} (hP : IsPDA P Z)
    {Z' : ℕ} (hZ'pos : 0 < Z') (hZ'le : Z' ≤ Z) :
    ((Z - Z' : ℕ) : ℚ) / (F - Z' : ℕ) < (Z : ℚ) / F ∧ F - Z' < F := by
  have hZF : Z < F := hP.star_lt_rows
  have hZ'F : Z' < F := hZ'le.trans_lt hZF
  refine ⟨?_, by omega⟩
  rw [Nat.cast_sub hZ'le, Nat.cast_sub hZ'F.le]
  have hF_pos : (0 : ℚ) < F := Nat.cast_pos.mpr hP.pos_rows
  have hsub_pos : (0 : ℚ) < (F : ℚ) - Z' := sub_pos.mpr (Nat.cast_lt.mpr hZ'F)
  rw [div_lt_div_iff₀ hsub_pos hF_pos]
  have hZ'q : (0 : ℚ) < Z' := Nat.cast_pos.mpr hZ'pos
  have hZFq : (Z : ℚ) < F := Nat.cast_lt.mpr hZF
  nlinarith

end CodedPlacement

/-! ### 6. Cut-Set Lower Bound -/

section CutSetBound

/-- **Cut-set lower bound** for centralized coded caching: for any decodable `F_div`-division
scheme over a finite nontrivial packet alphabet `α` (`|α| ≥ 2`) with `0 < F_div` and any
`s ≤ min K N`, one has `s * F_div ≤ s * Z_cache + S` and
`(s : ℚ) - s * ((Z_cache : ℚ) / F_div) ≤ (S : ℚ) / F_div`. -/
theorem cutSet_rate_lower_bound {K N F_div Z_cache S s : ℕ} {α : Type*}
    [Finite α] [Nontrivial α]
    {scheme : CodedCachingScheme K N F_div Z_cache S α}
    (hscheme : IsDecodable scheme) (hF : 0 < F_div) (hs : s ≤ min K N) :
    s * F_div ≤ s * Z_cache + S ∧
      (s : ℚ) - s * ((Z_cache : ℚ) / F_div) ≤ (S : ℚ) / F_div := by
  have hpkt : s * F_div ≤ s * Z_cache + S := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hsK : s ≤ K := le_trans hs (min_le_left K N)
      have hsN : s ≤ N := le_trans hs (min_le_right K N)
      have hN_pos : 0 < N := by omega
      let a₀ : α := Classical.arbitrary α
      let n₀ : Fin N := ⟨0, hN_pos⟩
      let d : Fin K → Fin N := fun k ↦ if hk : k.1 < s then ⟨k.1, by omega⟩ else n₀
      let ext : (Fin s → Fin F_div → α) → (Fin N → Fin F_div → α) :=
        fun u n ↦ if hn : n.1 < s then u ⟨n.1, hn⟩ else fun _ ↦ a₀
      let enc : (Fin s → Fin F_div → α) → (Fin s → Fin Z_cache → α) × (Fin S → α) :=
        fun u ↦ (fun j : Fin s ↦ scheme.cacheMap ⟨j.1, by omega⟩ (ext u),
          scheme.deliver d (ext u))
      have hinj : Injective enc := by
        intro u₁ u₂ henc
        have hcache_all : ∀ j : Fin s,
            scheme.cacheMap ⟨j.1, by omega⟩ (ext u₁) =
              scheme.cacheMap ⟨j.1, by omega⟩ (ext u₂) :=
          congrFun (Prod.ext_iff.mp henc).1
        have hdeliv_eq : scheme.deliver d (ext u₁) = scheme.deliver d (ext u₂) :=
          (Prod.ext_iff.mp henc).2
        ext j p
        let kj : Fin K := ⟨j.1, by omega⟩
        have hfile : ext u₁ (d kj) = ext u₂ (d kj) :=
          hscheme.eq_of_cacheMap_eq_of_deliver_eq (hcache_all j) hdeliv_eq
        have hdkj : d kj = ⟨j.1, by omega⟩ := dite_eq_left j.isLt
        rw [hdkj] at hfile
        have hext₁ : ext u₁ ⟨j.1, by omega⟩ = u₁ j := dite_eq_left j.isLt
        have hext₂ : ext u₂ ⟨j.1, by omega⟩ = u₂ j := dite_eq_left j.isLt
        rw [hext₁, hext₂] at hfile
        exact congrFun hfile p
      have := Fintype.ofFinite α
      have hcard := Fintype.card_le_of_injective enc hinj
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
      have hcard' : Fintype.card α ^ (s * F_div) ≤ Fintype.card α ^ (s * Z_cache + S) := by
        calc Fintype.card α ^ (s * F_div)
            = (Fintype.card α ^ F_div) ^ s := by rw [← pow_mul, mul_comm]
          _ ≤ (Fintype.card α ^ Z_cache) ^ s * Fintype.card α ^ S := hcard
          _ = Fintype.card α ^ (s * Z_cache + S) := by rw [← pow_mul, mul_comm Z_cache s, pow_add]
      exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard'
  refine ⟨hpkt, ?_⟩
  have hF_pos : (0 : ℚ) < F_div := Nat.cast_pos.mpr hF
  have hpkt_q : (s : ℚ) * F_div ≤ (s : ℚ) * Z_cache + S := by exact_mod_cast hpkt
  have hdiv : ((s : ℚ) * F_div) / F_div ≤ ((s : ℚ) * Z_cache + S) / F_div :=
    div_le_div_of_nonneg_right hpkt_q hF_pos.le
  rw [mul_div_cancel_right₀ _ hF_pos.ne', add_div, mul_div_assoc] at hdiv
  linarith

end CutSetBound

/-! ### 7. Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete `(4, 4, 2, 4)` placement delivery array realizing a `4`-division `(4, 2, 4)` coded
caching scheme. -/
def examplePDAFourFourTwoFour : Fin 4 → Fin 4 → Option (Fin 4)
  | ⟨0, _⟩, ⟨0, _⟩ => some 0
  | ⟨0, _⟩, ⟨1, _⟩ => none
  | ⟨0, _⟩, ⟨2, _⟩ => some 2
  | ⟨0, _⟩, ⟨3, _⟩ => none
  | ⟨1, _⟩, ⟨0, _⟩ => none
  | ⟨1, _⟩, ⟨1, _⟩ => some 0
  | ⟨1, _⟩, ⟨2, _⟩ => none
  | ⟨1, _⟩, ⟨3, _⟩ => some 2
  | ⟨2, _⟩, ⟨0, _⟩ => none
  | ⟨2, _⟩, ⟨1, _⟩ => some 1
  | ⟨2, _⟩, ⟨2, _⟩ => none
  | ⟨2, _⟩, ⟨3, _⟩ => some 3
  | ⟨3, _⟩, ⟨0, _⟩ => some 1
  | ⟨3, _⟩, ⟨1, _⟩ => none
  | ⟨3, _⟩, ⟨2, _⟩ => some 3
  | ⟨3, _⟩, ⟨3, _⟩ => none

/-- Verification that `examplePDAFourFourTwoFour` is a `(4, 4, 2, 4)` PDA. -/
theorem isPDA_examplePDAFourFourTwoFour :
    IsPDA examplePDAFourFourTwoFour 2 := by
  decide

/-- The `4`-division `(4, 2, 4)` coded caching scheme realized by `examplePDAFourFourTwoFour`.
-/
noncomputable def exampleSchemeFourTwoFour (α : Type*) [AddCommGroup α] :
    CodedCachingScheme 4 4 4 8 4 α :=
  isPDA_examplePDAFourFourTwoFour.toCodedCachingScheme 4 α

/-- Decodability of `exampleSchemeFourTwoFour`. -/
theorem isDecodable_exampleSchemeFourTwoFour (α : Type*) [AddCommGroup α] :
    IsDecodable (exampleSchemeFourTwoFour α) :=
  isPDA_examplePDAFourFourTwoFour.isDecodable_toCodedCachingScheme 4 α

/-- Exact memory ratio `M / N = 1 / 2` and transmission rate `R = 1` for
`exampleSchemeFourTwoFour`. -/
theorem memoryRatio_and_rate_exampleSchemeFourTwoFour :
    memoryRatio 4 4 8 = 1 / 2 ∧ transmissionRate 4 4 = 1 := by
  norm_num [memoryRatio_def, transmissionRate_def]

/-- Concrete `(2, 3, 2, 2)` PDA with an all-star bottom row of useless stars. -/
def examplePDAUselessStar : Fin 3 → Fin 2 → Option (Fin 2)
  | ⟨0, _⟩, ⟨0, _⟩ => some 0
  | ⟨0, _⟩, ⟨1, _⟩ => none
  | ⟨1, _⟩, ⟨0, _⟩ => none
  | ⟨1, _⟩, ⟨1, _⟩ => some 1
  | ⟨2, _⟩, ⟨0, _⟩ => none
  | ⟨2, _⟩, ⟨1, _⟩ => none

/-- Verification that `examplePDAUselessStar` is a `(2, 3, 2, 2)` PDA. -/
theorem isPDA_examplePDAUselessStar :
    IsPDA examplePDAUselessStar 2 := by
  decide

/-- Every entry in row `2` of `examplePDAUselessStar` is a useless star. -/
theorem isUselessStar_examplePDAUselessStar (k : Fin 2) :
    IsUselessStar examplePDAUselessStar 2 k := by
  fin_cases k <;> decide

/-- Embedding selecting row `2` as the single useless star in each column of
`examplePDAUselessStar`. -/
def exampleUselessStarEmbedding : Fin 2 → Fin 1 ↪ Fin 3 :=
  fun _ ↦ ⟨fun _ ↦ 2, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Concrete `2`-division coded caching scheme obtained by deleting one useless star per column
from `examplePDAUselessStar`. -/
noncomputable def exampleCodedPlacementScheme (N : ℕ) :
    CodedCachingScheme 2 N (3 - 1) (N * (2 - 1)) 2 (GaloisField 2 3) :=
  isPDA_examplePDAUselessStar.toCodedPlacementScheme 1
    exampleUselessStarEmbedding (fun k _ ↦ isUselessStar_examplePDAUselessStar k) N

/-- Decodability of `exampleCodedPlacementScheme`. -/
theorem isDecodable_exampleCodedPlacementScheme (N : ℕ) :
    IsDecodable (exampleCodedPlacementScheme N) :=
  isPDA_examplePDAUselessStar.isDecodable_toCodedPlacementScheme 1
    exampleUselessStarEmbedding (fun k _ ↦ isUselessStar_examplePDAUselessStar k) N

end ConcreteWitnesses

end PaperLib.InformationTheory
