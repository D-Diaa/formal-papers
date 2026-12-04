module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Nat
import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.InformationTheory.Coding.ReedSolomon
import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Coded Caching Foundations: Subfile Partitions, General Row Position, and Zero-Forcing Precoders

This module develops the foundational combinatorial and linear-algebraic infrastructure for
wireless coded caching with uncoded cache placement and zero-forcing linear precoding under
standard Lean axioms:

1. **Subfile index partitions** (`PaperLib.InformationTheory.CodedCaching.subfileIndex`,
   `PaperLib.InformationTheory.CodedCaching.userMissingPositions`): partitions the `F` subfile
   positions of each file `n : Fin N` across cache-membership subsets `S : Finset (Fin K)`, proves
   pairwise disjointness and exact cardinality sum `F`, and decomposes the positions missing from
   user `r`'s cache by the subset size `α ∈ Finset.Icc 1 K` of users who together hold or request
   each subfile.
2. **General row position (`PaperLib.InformationTheory.CodedCaching.IsGeneralRowPosition`) and
   zero-forcing precoder existence**: defines full rank for every row subset of size at most
   `min K L`, proves existence of zero-forcing vectors annihilating `(T \ U)` while staying
   nonzero on `U` both over arbitrary fields when `α + L - 1 ≤ K`
   (`IsGeneralRowPosition.exists_zf_vector_of_le`) and over finite fields when
   `α + L - 1 ≤ K ∨ α < Fintype.card 𝔽` (`IsGeneralRowPosition.exists_zf_vector`).
3. **Deterministic and probabilistic constructions of general-row-position matrices**: constructs
   explicit general-row-position matrices when `K ≤ L` (coordinate embedding) and when
   `L ≤ K ≤ Fintype.card 𝔽` (transpose Reed–Solomon Vandermonde matrices via MDS generator-column
   independence), and bounds the fraction of matrices over `𝔽` failing `IsGeneralRowPosition`
   above by `Nat.choose K (min K L) * min K L / Fintype.card 𝔽`.
4. **Concrete finite-field witnesses over `ZMod 5`**: exhibits explicit `3 × 2` matrices over
   `ZMod 5` both satisfying and failing `IsGeneralRowPosition`
   (`exists_isGeneralRowPosition_zmod_five`, `exists_not_isGeneralRowPosition_zmod_five`).

## Main definitions

* `PaperLib.InformationTheory.CodedCaching.subfileIndex`
* `PaperLib.InformationTheory.CodedCaching.userMissingPositions`
* `PaperLib.InformationTheory.CodedCaching.IsGeneralRowPosition`

## Main results

* `PaperLib.InformationTheory.CodedCaching.subfileIndex_def`,
  `PaperLib.InformationTheory.CodedCaching.mem_subfileIndex_iff`,
  `PaperLib.InformationTheory.CodedCaching.subfileIndex_subset_of_mem`,
  `PaperLib.InformationTheory.CodedCaching.subfileIndex_disjoint_of_ne`,
  `PaperLib.InformationTheory.CodedCaching.biUnion_subfileIndex_eq_univ`,
  `PaperLib.InformationTheory.CodedCaching.sum_card_subfileIndex`
* `PaperLib.InformationTheory.CodedCaching.userMissingPositions_def`,
  `PaperLib.InformationTheory.CodedCaching.mem_userMissingPositions_iff`,
  `PaperLib.InformationTheory.CodedCaching.userMissingPositions_eq_biUnion`,
  `PaperLib.InformationTheory.CodedCaching.card_userMissingPositions_eq_sum`
* `PaperLib.InformationTheory.CodedCaching.isGeneralRowPosition_def`,
  `PaperLib.InformationTheory.CodedCaching.isGeneralRowPosition_iff`,
  `PaperLib.InformationTheory.CodedCaching.IsGeneralRowPosition.linearIndependent_sub`,
  `PaperLib.InformationTheory.CodedCaching.IsGeneralRowPosition.exists_zf_vector_of_le`,
  `PaperLib.InformationTheory.CodedCaching.IsGeneralRowPosition.exists_zf_vector`
* `PaperLib.InformationTheory.CodedCaching.exists_isGeneralRowPosition_of_le`,
  `PaperLib.InformationTheory.CodedCaching.exists_isGeneralRowPosition_of_card_le`,
  `PaperLib.InformationTheory.CodedCaching.exists_isGeneralRowPosition`
* `PaperLib.InformationTheory.CodedCaching.card_not_linearIndependent_row_le`,
  `PaperLib.InformationTheory.CodedCaching.card_not_isGeneralRowPosition_le`
* `PaperLib.InformationTheory.CodedCaching.exists_isGeneralRowPosition_zmod_five`,
  `PaperLib.InformationTheory.CodedCaching.exists_not_isGeneralRowPosition_zmod_five`

## References

* Mohammad Ali Maddah-Ali and Urs Niesen, *Fundamental Limits of Caching*, IEEE Transactions on
  Information Theory (2014), DOI `10.1109/TIT.2014.2306938`, Zbl `1360.94027`.
* Seyed Pooya Shariatpanahi, Seyed Abolfazl Motahari, and Babak Hossein Khalaj, *Multi-Server
  Coded Caching*, IEEE Transactions on Information Theory (2016), DOI `10.1109/tit.2016.2614722`,
  `arXiv:1503.00265`.
* Antti Tolli, Seyed Pooya Shariatpanahi, Jarkko Kaleva, and Babak Hossein Khalaj, *Multi-Antenna
  Interference Management for Coded Caching*, IEEE Transactions on Wireless Communications (2020),
  DOI `10.1109/twc.2019.2962686`, `arXiv:1711.03364`.
* Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press (2006),
  ISBN `978-0-521-84504-5`, Zbl `1092.94001`.
* Abbas El Gamal and Young-Han Kim, *Network Information Theory*, Cambridge University Press (2011),
  ISBN `978-1-107-00873-1`, Zbl `1238.94001`.
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory.CodedCaching

/-! ### Subfile index partitions for uncoded cache placement -/

section SubfilePartition

variable {K N F : ℕ}

/-- The set of subfile indices `b : Fin F` of file `n : Fin N` stored in the caches of exactly
those users `k ∈ S` under an uncoded cache placement `Z : Fin K → Fin N → Finset (Fin F)`. -/
@[expose]
def subfileIndex (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) (S : Finset (Fin K)) :
    Finset (Fin F) :=
  Finset.univ.filter fun b ↦ ∀ k : Fin K, k ∈ S ↔ b ∈ Z k n

/-- Defining filter formula for `subfileIndex`. -/
theorem subfileIndex_def (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) (S : Finset (Fin K)) :
    subfileIndex Z n S = Finset.univ.filter fun b ↦ ∀ k : Fin K, k ∈ S ↔ b ∈ Z k n :=
  rfl

/-- A subfile index `b` belongs to `subfileIndex Z n S` if and only if `S` is the exact set of
users whose caches contain `(n, b)`. -/
@[grind =]
theorem mem_subfileIndex_iff {Z : Fin K → Fin N → Finset (Fin F)} {n : Fin N}
    {S : Finset (Fin K)} {b : Fin F} :
    b ∈ subfileIndex Z n S ↔ ∀ k : Fin K, k ∈ S ↔ b ∈ Z k n := by
  simp [subfileIndex_def]

/-- If `k ∈ S`, then every subfile index in `subfileIndex Z n S` lies in `Z k n`. -/
theorem subfileIndex_subset_of_mem {Z : Fin K → Fin N → Finset (Fin F)} {n : Fin N}
    {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S) :
    subfileIndex Z n S ⊆ Z k n :=
  fun _ hb ↦ ((mem_subfileIndex_iff.mp hb) k).mp hk

/-- Distinct user subsets `S₁ ≠ S₂` induce disjoint subfile index sets `subfileIndex Z n S₁` and
`subfileIndex Z n S₂`. -/
theorem subfileIndex_disjoint_of_ne (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N)
    {S₁ S₂ : Finset (Fin K)} (hne : S₁ ≠ S₂) :
    Disjoint (subfileIndex Z n S₁) (subfileIndex Z n S₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne (Finset.ext fun k ↦
      ((mem_subfileIndex_iff.mp h1) k).trans ((mem_subfileIndex_iff.mp h2) k).symm)

/-- The subfile index sets `subfileIndex Z n S` cover all `Fin F` as `S` ranges over all subsets
of `Fin K`. -/
theorem biUnion_subfileIndex_eq_univ (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) :
    (Finset.univ : Finset (Finset (Fin K))).biUnion (subfileIndex Z n) = Finset.univ := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subfileIndex_iff, iff_true]
  exact ⟨Finset.univ.filter (fun k ↦ b ∈ Z k n), fun k ↦ by simp⟩

/-- The cardinalities of `subfileIndex Z n S` summed over all subsets `S ⊆ Fin K` equal `F`. -/
theorem sum_card_subfileIndex (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) :
    ∑ S : Finset (Fin K), (subfileIndex Z n S).card = F := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ subfileIndex_disjoint_of_ne Z n hne),
    biUnion_subfileIndex_eq_univ, Finset.card_univ, Fintype.card_fin]

/-- The set of subfile positions `b : Fin F` of file `n : Fin N` missing from user `r`'s cache
`Z r n`. -/
@[expose]
def userMissingPositions (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) (r : Fin K) :
    Finset (Fin F) :=
  Finset.univ \ Z r n

/-- Defining complement formula for `userMissingPositions`. -/
theorem userMissingPositions_def (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N) (r : Fin K) :
    userMissingPositions Z n r = Finset.univ \ Z r n :=
  rfl

/-- A subfile index `b` belongs to `userMissingPositions Z n r` if and only if `b ∉ Z r n`. -/
@[simp, grind =]
theorem mem_userMissingPositions_iff {Z : Fin K → Fin N → Finset (Fin F)} {n : Fin N}
    {r : Fin K} {b : Fin F} :
    b ∈ userMissingPositions Z n r ↔ b ∉ Z r n := by
  simp [userMissingPositions_def]

/-- Partition of `userMissingPositions Z n r` indexed by the size `α ∈ Finset.Icc 1 K` and the
user subset `U` of size `α` containing `r`, via `subfileIndex Z n (U.erase r)`. -/
theorem userMissingPositions_eq_biUnion (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N)
    (r : Fin K) :
    userMissingPositions Z n r =
      (Finset.Icc 1 K).biUnion fun α ↦
        ((Finset.univ.powersetCard α).filter (r ∈ ·)).biUnion fun U ↦
          subfileIndex Z n (U.erase r) := by
  ext b
  rw [mem_userMissingPositions_iff, Finset.mem_biUnion]
  constructor
  · intro hb
    let S : Finset (Fin K) := Finset.univ.filter fun k ↦ b ∈ Z k n
    let U : Finset (Fin K) := insert r S
    have hrS : r ∉ S := by simp [S, hb]
    have hU_card : 1 ≤ U.card := Finset.card_pos.mpr ⟨r, Finset.mem_insert_self r S⟩
    have hU_le : U.card ≤ K := by
      simpa only [Fintype.card_fin] using U.card_le_univ
    refine ⟨U.card, Finset.mem_Icc.mpr ⟨hU_card, hU_le⟩, Finset.mem_biUnion.mpr ⟨U, ?_, ?_⟩⟩
    · simp [U]
    · rw [Finset.erase_insert hrS, mem_subfileIndex_iff]
      intro k
      simp [S]
  · rintro ⟨α, _, hU⟩
    rw [Finset.mem_biUnion] at hU
    obtain ⟨U, _, hbU⟩ := hU
    have hr_not : r ∉ U.erase r := Finset.notMem_erase r U
    exact ((mem_subfileIndex_iff.mp hbU) r).not.mp hr_not

/-- Exact disjoint cardinality sum for `userMissingPositions Z n r` over subset sizes
`α ∈ Finset.Icc 1 K` and subsets `U` of size `α` containing `r`. -/
theorem card_userMissingPositions_eq_sum (Z : Fin K → Fin N → Finset (Fin F)) (n : Fin N)
    (r : Fin K) :
    (userMissingPositions Z n r).card =
      ∑ α ∈ Finset.Icc 1 K,
        ∑ U ∈ (Finset.univ.powersetCard α).filter (r ∈ ·),
          (subfileIndex Z n (U.erase r)).card := by
  have hdisj_inner : ∀ α : ℕ,
      Set.PairwiseDisjoint (↑((Finset.univ.powersetCard α).filter (r ∈ ·)) : Set (Finset (Fin K)))
        fun U ↦ subfileIndex Z n (U.erase r) := by
    intro α U₁ hU₁ U₂ hU₂ hne
    have hr₁ : r ∈ U₁ := (Finset.mem_filter.mp hU₁).2
    have hr₂ : r ∈ U₂ := (Finset.mem_filter.mp hU₂).2
    refine subfileIndex_disjoint_of_ne Z n fun heq ↦ hne ?_
    rw [← Finset.insert_erase hr₁, ← Finset.insert_erase hr₂, heq]
  rw [userMissingPositions_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun α _ ↦ Finset.card_biUnion (hdisj_inner α)
  · intro α₁ _ α₂ _ hα
    dsimp only [Function.onFun]
    rw [Finset.disjoint_biUnion_left]
    intro U₁ hU₁
    rw [Finset.disjoint_biUnion_right]
    intro U₂ hU₂
    have hr₁ : r ∈ U₁ := (Finset.mem_filter.mp hU₁).2
    have hr₂ : r ∈ U₂ := (Finset.mem_filter.mp hU₂).2
    have hc₁ : U₁.card = α₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₁).1).2
    have hc₂ : U₂.card = α₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₂).1).2
    refine subfileIndex_disjoint_of_ne Z n fun heq ↦ hα ?_
    have hUeq : U₁ = U₂ := by
      rw [← Finset.insert_erase hr₁, ← Finset.insert_erase hr₂, heq]
    rw [← hc₁, ← hc₂, hUeq]

end SubfilePartition

/-! ### General row position and zero-forcing precoder existence -/

section GeneralRowPosition

/-- A matrix `H : Matrix (Fin K) (Fin L) 𝔽` is in **general row position** (`IsGeneralRowPosition`)
when every subset of at most `min K L` rows of `H` is linearly independent over `𝔽`. -/
@[expose]
def IsGeneralRowPosition {K L : ℕ} {𝔽 : Type*} [Field 𝔽]
    (H : Matrix (Fin K) (Fin L) 𝔽) : Prop :=
  ∀ S : Finset (Fin K), S.card ≤ min K L → LinearIndependent 𝔽 (fun i : S ↦ H.row i)

/-- Defining equation for `IsGeneralRowPosition`. -/
theorem isGeneralRowPosition_def {K L : ℕ} {𝔽 : Type*} [Field 𝔽]
    (H : Matrix (Fin K) (Fin L) 𝔽) :
    IsGeneralRowPosition H =
      ∀ S : Finset (Fin K), S.card ≤ min K L → LinearIndependent 𝔽 (fun i : S ↦ H.row i) :=
  rfl

/-- Equivalence characterization of `IsGeneralRowPosition` for rewriting and simplification. -/
@[grind =]
theorem isGeneralRowPosition_iff {K L : ℕ} {𝔽 : Type*} [Field 𝔽]
    (H : Matrix (Fin K) (Fin L) 𝔽) :
    IsGeneralRowPosition H ↔
      ∀ S : Finset (Fin K), S.card ≤ min K L → LinearIndependent 𝔽 (fun i : S ↦ H.row i) :=
  Iff.rfl

/-- Any row subset `S` of size at most `min K L` of a matrix in general row position is linearly
independent over `𝔽`. -/
theorem IsGeneralRowPosition.linearIndependent_sub {K L : ℕ} {𝔽 : Type*} [Field 𝔽]
    {H : Matrix (Fin K) (Fin L) 𝔽} (hH : IsGeneralRowPosition H)
    {S : Finset (Fin K)} (hS : S.card ≤ min K L) :
    LinearIndependent 𝔽 (fun i : S ↦ H.row i) :=
  hH S hS

/-- **Zero-forcing vector existence (`α + L - 1 ≤ K`, arbitrary field)**: if `H` is in general row
position, `1 ≤ α ≤ K`, `1 ≤ L`, `α + L - 1 ≤ K`, `T.card = α + L - 1`, and `U ⊆ T` has `U.card = α`,
then there exists `ψ : Fin L → 𝔽` orthogonal to all rows in `T \ U` and non-orthogonal to every
row in `U`. -/
theorem IsGeneralRowPosition.exists_zf_vector_of_le {K L : ℕ} {𝔽 : Type*} [Field 𝔽]
    {H : Matrix (Fin K) (Fin L) 𝔽} (hH : IsGeneralRowPosition H)
    {α : ℕ} (hα1 : 1 ≤ α) (_hαK : α ≤ K) (hL : 1 ≤ L) (hsum : α + L - 1 ≤ K)
    {T U : Finset (Fin K)} (hT : T.card = α + L - 1) (hUT : U ⊆ T) (hU : U.card = α) :
    ∃ ψ : Fin L → 𝔽, (∀ i ∈ T \ U, H.row i ⬝ᵥ ψ = 0) ∧ (∀ r ∈ U, H.row r ⬝ᵥ ψ ≠ 0) := by
  classical
  let S₀ : Finset (Fin K) := T \ U
  have hS₀_card : S₀.card = L - 1 := by
    rw [Finset.card_sdiff_of_subset hUT, hT, hU]
    omega
  let M : Matrix S₀ (Fin L) 𝔽 := Matrix.of fun i : S₀ ↦ H.row i.1
  have hM_li : LinearIndependent 𝔽 M.row :=
    hH S₀ (by rw [hS₀_card]; omega)
  have hM_surj : M.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM_li.rank_matrix
  have hM_range : LinearMap.range M.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hM_surj
  have hM_rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hM_range, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS₀_card, Fintype.card_fin] at hM_rk
  have hker_pos : 0 < Module.finrank 𝔽 (LinearMap.ker M.mulVecLin) := by omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hψ_S₀ : ∀ i ∈ S₀, H.row i ⬝ᵥ ψ = 0 := by
    intro i hi
    have h0 := congrFun ((LinearMap.mem_ker.mp hψ_mem)) ⟨i, hi⟩
    simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using h0
  refine ⟨ψ, hψ_S₀, fun r hrU hr0 ↦ hψ_ne ?_⟩
  let S₁ : Finset (Fin K) := insert r S₀
  have hr_not : r ∉ S₀ := by simp [S₀, hrU]
  have hS₁_card : S₁.card = L := by
    rw [Finset.card_insert_of_notMem hr_not, hS₀_card]
    omega
  let M₁ : Matrix S₁ (Fin L) 𝔽 := Matrix.of fun i : S₁ ↦ H.row i.1
  have hM₁_li : LinearIndependent 𝔽 M₁.row :=
    hH S₁ (by rw [hS₁_card]; omega)
  have hM₁_surj : M₁.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM₁_li.rank_matrix
  have hM₁_range : LinearMap.range M₁.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hM₁_surj
  have hM₁_rk := M₁.mulVecLin.finrank_range_add_finrank_ker
  rw [hM₁_range, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS₁_card, Fintype.card_fin] at hM₁_rk
  have hM₁_ker_bot : LinearMap.ker M₁.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hψ_M₁ : ψ ∈ LinearMap.ker M₁.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS₀
    · simpa [M₁, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using hr0
    · simpa [M₁, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using hψ_S₀ i hiS₀
  rw [hM₁_ker_bot, Submodule.mem_bot] at hψ_M₁
  exact hψ_M₁

/-- **Zero-forcing vector existence (general finite-field regime)**: if `H` is in general row
position over a finite field `𝔽`, `1 ≤ α ≤ K`, `1 ≤ L`, `T.card = min (α + L - 1) K`, `U ⊆ T` has
`U.card = α`, and either `α + L - 1 ≤ K` or `α < Fintype.card 𝔽`, then there exists `ψ : Fin L → 𝔽`
orthogonal to all rows in `T \ U` and non-orthogonal to every row in `U`. -/
theorem IsGeneralRowPosition.exists_zf_vector {K L : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {H : Matrix (Fin K) (Fin L) 𝔽} (hH : IsGeneralRowPosition H)
    {α : ℕ} (hα1 : 1 ≤ α) (hαK : α ≤ K) (hL : 1 ≤ L)
    {T U : Finset (Fin K)} (hT : T.card = min (α + L - 1) K) (hUT : U ⊆ T) (hU : U.card = α)
    (hcond : α + L - 1 ≤ K ∨ α < Fintype.card 𝔽) :
    ∃ ψ : Fin L → 𝔽, (∀ i ∈ T \ U, H.row i ⬝ᵥ ψ = 0) ∧ (∀ r ∈ U, H.row r ⬝ᵥ ψ ≠ 0) := by
  by_cases hle : α + L - 1 ≤ K
  · rw [min_eq_left hle] at hT
    exact hH.exists_zf_vector_of_le hα1 hαK hL hle hT hUT hU
  · have hαq : α < Fintype.card 𝔽 := hcond.resolve_left hle
    have hTK : T.card = K := by rw [hT, min_eq_right]; omega
    classical
    let S₀ : Finset (Fin K) := T \ U
    have hS₀_card : S₀.card = K - α := by
      rw [Finset.card_sdiff_of_subset hUT, hTK, hU]
    let M : Matrix S₀ (Fin L) 𝔽 := Matrix.of fun i : S₀ ↦ H.row i.1
    let V : Submodule 𝔽 (Fin L → 𝔽) := LinearMap.ker M.mulVecLin
    let _ : Fintype V := Subtype.fintype (· ∈ V)
    have hM_range_le : Module.finrank 𝔽 (LinearMap.range M.mulVecLin) ≤ S₀.card := by
      calc Module.finrank 𝔽 (LinearMap.range M.mulVecLin)
          ≤ Module.finrank 𝔽 (S₀ → 𝔽) := Submodule.finrank_le _
        _ = S₀.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hV_dim : L - S₀.card ≤ Module.finrank 𝔽 V := by
      have hM_rk := M.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hM_rk
      change Module.finrank 𝔽 (LinearMap.range M.mulVecLin) + Module.finrank 𝔽 V = L at hM_rk
      omega
    have hd_ge : 2 ≤ Module.finrank 𝔽 V := by omega
    let f : Fin K → V →ₗ[𝔽] 𝔽 := fun r ↦
      { toFun := fun ψ ↦ H.row r ⬝ᵥ ψ.1
        map_add' := fun ψ₁ ψ₂ ↦ dotProduct_add _ _ _
        map_smul' := fun c ψ ↦ by simp [dotProduct_smul, smul_eq_mul] }
    let bad : Fin K → Finset V := fun r ↦ Finset.univ.filter fun ψ : V ↦ H.row r ⬝ᵥ ψ.1 = 0
    have hbad_card : ∀ r ∈ U, (bad r).card = Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - 1) := by
      intro r hrU
      let S₁ : Finset (Fin K) := insert r S₀
      have hr_not : r ∉ S₀ := by simp [S₀, hrU]
      have hS₁_card : S₁.card = S₀.card + 1 := Finset.card_insert_of_notMem hr_not
      let M₁ : Matrix S₁ (Fin L) 𝔽 := Matrix.of fun i : S₁ ↦ H.row i.1
      have hM₁_li : LinearIndependent 𝔽 M₁.row :=
        hH S₁ (by rw [hS₁_card, hS₀_card]; omega)
      have hM₁_surj : M₁.mulVec.Surjective :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM₁_li.rank_matrix
      have hM₁_range : LinearMap.range M₁.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hM₁_surj
      have hM₁_dim : Module.finrank 𝔽 (LinearMap.ker M₁.mulVecLin) = L - (S₀.card + 1) := by
        have hM₁_rk := M₁.mulVecLin.finrank_range_add_finrank_ker
        rw [hM₁_range, finrank_top, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS₁_card,
          Fintype.card_fin] at hM₁_rk
        omega
      have hker_le : LinearMap.ker M₁.mulVecLin ≤ V := by
        intro ψ hψ
        rw [LinearMap.mem_ker] at hψ ⊢
        ext ⟨i, hi⟩
        have h0 := congrFun hψ ⟨i, Finset.mem_insert_of_mem hi⟩
        simpa [M, M₁, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using h0
      have hker_lt : LinearMap.ker M₁.mulVecLin < V := by
        refine lt_of_le_of_ne hker_le fun heq ↦ ?_
        have hfeq := congrArg (fun W : Submodule 𝔽 (Fin L → 𝔽) ↦ Module.finrank 𝔽 W) heq
        change Module.finrank 𝔽 (LinearMap.ker M₁.mulVecLin) = Module.finrank 𝔽 V at hfeq
        omega
      obtain ⟨ψ₀, hψ₀V, hψ₀_not⟩ := IsConcreteLE.exists_of_lt hker_lt
      have hfr_ne : LinearMap.range (f r) ≠ ⊥ := by
        intro hbot
        apply hψ₀_not
        rw [LinearMap.mem_ker]
        ext ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with hir | hiS₀
        · have hmem : f r ⟨ψ₀, hψ₀V⟩ ∈ LinearMap.range (f r) := ⟨⟨ψ₀, hψ₀V⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          simpa [M₁, f, hir, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using hmem
        · have h0 := congrFun (LinearMap.mem_ker.mp hψ₀V) ⟨i, hiS₀⟩
          simpa [M, M₁, Matrix.mulVecLin_apply, Matrix.mulVec_apply] using h0
      have hfr_nt : Nontrivial (LinearMap.range (f r)) :=
        Submodule.nontrivial_iff_ne_bot.mpr hfr_ne
      have hfr_pos : 0 < Module.finrank 𝔽 (LinearMap.range (f r)) :=
        Module.finrank_pos
      have hfr_le : Module.finrank 𝔽 (LinearMap.range (f r)) ≤ 1 := by
        calc Module.finrank 𝔽 (LinearMap.range (f r))
            ≤ Module.finrank 𝔽 𝔽 := Submodule.finrank_le _
          _ = 1 := Module.finrank_self 𝔽
      have hfr_eq : Module.finrank 𝔽 (LinearMap.range (f r)) = 1 := by omega
      have hfr_rk := (f r).finrank_range_add_finrank_ker
      rw [hfr_eq] at hfr_rk
      have hker_dim : Module.finrank 𝔽 (LinearMap.ker (f r)) = Module.finrank 𝔽 V - 1 := by omega
      let _ : Fintype (LinearMap.ker (f r)) := Subtype.fintype (· ∈ LinearMap.ker (f r))
      have hcard_eq : (bad r).card = Fintype.card (LinearMap.ker (f r)) := by
        rw [Fintype.card_subtype]
        congr!
      rw [hcard_eq, Module.card_eq_pow_finrank (K := 𝔽) (V := LinearMap.ker (f r)), hker_dim]
    have hunion_lt : (U.biUnion bad).card < (Finset.univ : Finset V).card := by
      have hpow_pos : 0 < Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - 1) :=
        pow_pos Fintype.card_pos _
      calc (U.biUnion bad).card
          ≤ ∑ r ∈ U, (bad r).card := Finset.card_biUnion_le
        _ = ∑ _r ∈ U, Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - 1) :=
            Finset.sum_congr rfl hbad_card
        _ = α * Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - 1) := by
            rw [Finset.sum_const, hU, smul_eq_mul]
        _ < Fintype.card 𝔽 * Fintype.card 𝔽 ^ (Module.finrank 𝔽 V - 1) :=
            Nat.mul_lt_mul_of_pos_right hαq hpow_pos
        _ = Fintype.card 𝔽 ^ Module.finrank 𝔽 V := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        _ = (Finset.univ : Finset V).card := by
            rw [Finset.card_univ, Module.card_eq_pow_finrank (K := 𝔽) (V := V)]
    have hne : ((Finset.univ : Finset V) \ U.biUnion bad).Nonempty :=
      Finset.card_pos.mp (by
        have hsub : U.biUnion bad ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub]
        omega)
    obtain ⟨ψ, hψ⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hψ
    push Not at hψ
    refine ⟨ψ.1, ?_, fun r hrU ↦ ?_⟩
    · intro i hi
      have h0 := congrFun (LinearMap.mem_ker.mp ψ.2) ⟨i, hi⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply, Pi.zero_apply] at h0
      exact h0
    · have hnr := hψ r hrU
      simpa [bad] using hnr

/-! ### Deterministic constructions of general-row-position matrices -/

/-- When `K ≤ L`, the `K × L` coordinate-embedding matrix over any field `𝔽` is in general row
position. -/
theorem exists_isGeneralRowPosition_of_le {K L : ℕ} {𝔽 : Type*} [Field 𝔽] (hKL : K ≤ L) :
    ∃ H : Matrix (Fin K) (Fin L) 𝔽, IsGeneralRowPosition H := by
  let H : Matrix (Fin K) (Fin L) 𝔽 :=
    Matrix.of fun i : Fin K ↦ fun j : Fin L ↦ if (i : ℕ) = j then 1 else 0
  refine ⟨H, fun S _ ↦ Fintype.linearIndependent_iff.mpr fun c hc i₀ ↦ ?_⟩
  have heval := congrFun hc (Fin.castLE hKL i₀.1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∀ i ∈ Finset.univ,
      c i * H.row i.1 (Fin.castLE hKL i₀.1) = if i = i₀ then c i₀ else 0 := by
    intro i _
    split_ifs with hii₀
    · subst hii₀
      simp [H]
    · have hne : (i.1 : ℕ) ≠ (i₀.1 : ℕ) := fun h ↦
        hii₀ (Subtype.ext (Fin.ext h))
      simp [H, hne]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at heval
  simpa using heval

/-- When `L ≤ K` and `K ≤ Fintype.card 𝔽` over a finite field `𝔽`, transpose Reed–Solomon
Vandermonde matrices provide explicit `K × L` matrices in general row position. -/
theorem exists_isGeneralRowPosition_of_card_le {K L : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (hLK : L ≤ K) (hKq : K ≤ Fintype.card 𝔽) :
    ∃ H : Matrix (Fin K) (Fin L) 𝔽, IsGeneralRowPosition H := by
  by_cases hL : L = 0
  · subst hL
    refine ⟨0, fun S hS ↦ ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    exact linearIndependent_empty_type
  · classical
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have hcard_le : Fintype.card (Fin K) ≤ Fintype.card 𝔽 := by simpa using hKq
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let α : Fin K → 𝔽 := emb
    have hα : Function.Injective α := emb.injective
    let G : Matrix (Fin L) (Fin K) 𝔽 := TauCeti.grsVandermonde α 1 L
    let C := TauCeti.reedSolomonCode α L
    have hLK' : L ≤ Fintype.card (Fin K) := by simpa using hLK
    have hG : C.IsGeneratorMatrix G := TauCeti.isGeneratorMatrix_reedSolomonCode α L
    have hli : LinearIndependent 𝔽 G.row :=
      TauCeti.linearIndependent_row_grsVandermonde hα 1 hLK'
    have hfin : Module.finrank 𝔽 C = L := TauCeti.finrank_reedSolomonCode hα hLK'
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfin
      omega
    have hMDS : TauCeti.IsMDS C := TauCeti.isMDS_reedSolomonCode hα hL1 hLK'
    have hcols :=
      (TauCeti.isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col hC_ne).mp
        hMDS (Fin L) G hG hli
    refine ⟨Gᵀ, fun S hS ↦ ?_⟩
    have hSL : S.card ≤ L := hS.trans (min_le_right K L)
    obtain ⟨T, hST, hTL⟩ := Finset.exists_superset_card_eq hSL hLK'
    have hT_ncard : (T : Set (Fin K)).ncard = Module.finrank 𝔽 C := by
      rw [Set.ncard_coe_finset, hTL, hfin]
    have hT_li : LinearIndependent 𝔽 (fun i : T ↦ G.col i.1) := hcols (T : Set (Fin K)) hT_ncard
    have hinj : Function.Injective (fun i : S ↦ (⟨i.1, hST i.2⟩ : T)) :=
      fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h ↦ Subtype.ext (by simpa using h)
    exact hT_li.comp _ hinj

/-- Deterministic existence of a `K × L` matrix in general row position over a finite field `𝔽`
whenever `K ≤ L` or `K ≤ Fintype.card 𝔽`. -/
theorem exists_isGeneralRowPosition {K L : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (h : K ≤ L ∨ K ≤ Fintype.card 𝔽) :
    ∃ H : Matrix (Fin K) (Fin L) 𝔽, IsGeneralRowPosition H := by
  rcases h with hKL | hKq
  · exact exists_isGeneralRowPosition_of_le hKL
  · by_cases hKL : K ≤ L
    · exact exists_isGeneralRowPosition_of_le hKL
    · exact exists_isGeneralRowPosition_of_card_le (by omega) hKq

/-! ### Probabilistic upper bound for random matrices over finite fields -/

/-- Exact fraction and union-style upper bound for random `m × L` matrices over a finite field `𝔽`
having linearly dependent rows when `m ≤ L`. -/
theorem card_not_linearIndependent_row_le {m L : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (hmL : m ≤ L) :
    (Nat.card { M : Matrix (Fin m) (Fin L) 𝔽 // ¬ LinearIndependent 𝔽 M.row } : ℝ) /
        (Fintype.card (Matrix (Fin m) (Fin L) 𝔽) : ℝ) ≤
      (m : ℝ) / (Fintype.card 𝔽 : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let q : ℕ := Fintype.card 𝔽
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL_pos : (0 : ℝ) < (q : ℝ) ^ L := pow_pos hq_pos L
  have htot_eq : Fintype.card (Matrix (Fin m) (Fin L) 𝔽) = (q ^ L) ^ m := by
    change Fintype.card (Fin m → Fin L → 𝔽) = (q ^ L) ^ m
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have htot_pos : (0 : ℝ) < (Fintype.card (Matrix (Fin m) (Fin L) 𝔽) : ℝ) := by
    rw [htot_eq]
    positivity
  have hli_card :
      Nat.card { M : Fin m → Fin L → 𝔽 // LinearIndependent 𝔽 M } =
        ∏ j : Fin m, (q ^ L - q ^ (j : ℕ)) := by
    simpa [q, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (card_linearIndependent (K := 𝔽) (V := Fin L → 𝔽) (k := m) (by
        simpa [Module.finrank_fintype_fun_eq_card] using hmL))
  have hgood_eq :
      ((Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
        LinearIndependent 𝔽 M.row).card : ℝ) =
        ∏ j : Fin m, ((q : ℝ) ^ L - (q : ℝ) ^ (j : ℕ)) := by
    have hcard_sub :
        (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
          LinearIndependent 𝔽 M.row).card =
          Nat.card { M : Fin m → Fin L → 𝔽 // LinearIndependent 𝔽 M } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hcard_sub, hli_card, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hjL : q ^ (j : ℕ) ≤ q ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hjL, Nat.cast_pow, Nat.cast_pow]
  have hpart :
      ((Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
        ¬ LinearIndependent 𝔽 M.row).card : ℝ) +
        ((Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
          LinearIndependent 𝔽 M.row).card : ℝ) =
        (Fintype.card (Matrix (Fin m) (Fin L) 𝔽) : ℝ) := by
    have hnat :
        (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
          ¬ LinearIndependent 𝔽 M.row).card +
          (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
            LinearIndependent 𝔽 M.row).card =
          Fintype.card (Matrix (Fin m) (Fin L) 𝔽) := by
      rw [← Finset.card_univ]
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Matrix (Fin m) (Fin L) 𝔽)))
        (fun M ↦ LinearIndependent 𝔽 M.row)
      simpa [add_comm] using h
    exact_mod_cast hnat
  have hdiv :
      (((Finset.univ : Finset (Matrix (Fin m) (Fin L) 𝔽)).filter
        fun M ↦ ¬ LinearIndependent 𝔽 M.row).card : ℝ) /
          (Fintype.card (Matrix (Fin m) (Fin L) 𝔽) : ℝ) =
        1 - ∏ j : Fin m, (1 - (q : ℝ) ^ (j : ℕ) / (q : ℝ) ^ L) := by
    have hnot :
        (((Finset.univ : Finset (Matrix (Fin m) (Fin L) 𝔽)).filter
          fun M ↦ ¬ LinearIndependent 𝔽 M.row).card : ℝ) =
          (Fintype.card (Matrix (Fin m) (Fin L) 𝔽) : ℝ) -
            ((Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
              LinearIndependent 𝔽 M.row).card : ℝ) := by
      linarith
    have hcongr :
        ((Finset.univ : Finset (Matrix (Fin m) (Fin L) 𝔽)).filter
          fun M ↦ ¬ LinearIndependent 𝔽 M.row).card =
          (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
            ¬ LinearIndependent 𝔽 M.row).card := by
      congr!
    rw [hcongr, hnot, sub_div, div_self htot_pos.ne', hgood_eq, htot_eq, Nat.cast_pow, Nat.cast_pow]
    congr 1
    have hpow_prod : (((q : ℝ) ^ L) ^ m) = ∏ _j : Fin m, (q : ℝ) ^ L := by
      simp
    rw [hpow_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_div, div_self hqL_pos.ne']
  rw [hdiv]
  let f : Fin m → ℝ := fun j ↦ (q : ℝ) ^ (j : ℕ) / (q : ℝ) ^ L
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1.le
  have hf0 : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ f j := fun j _ ↦ by positivity
  have hf1 : ∀ j ∈ (Finset.univ : Finset (Fin m)), f j ≤ 1 := by
    intro j _
    rw [div_le_one hqL_pos]
    exact pow_le_pow_right₀ hq_ge (by omega)
  have hbern := Finset.one_sub_sum_le_prod_one_sub (s := (Finset.univ : Finset (Fin m))) hf0 hf1
  have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin m)), f j ≤ 1 / (q : ℝ) := by
    intro j _
    rw [div_le_div_iff₀ hqL_pos hq_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hq_ge (by omega)
  have hsum_le : ∑ j : Fin m, f j ≤ (m : ℝ) / (q : ℝ) := by
    calc ∑ j : Fin m, f j
        ≤ ∑ _j : Fin m, (1 / (q : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (m : ℝ) / (q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div]
  linarith

/-- Union bound over `min K L`-subsets of rows: the fraction of `K × L` matrices over a finite
field `𝔽` failing `IsGeneralRowPosition` is at most
`(K.choose (min K L) : ℝ) * (min K L : ℝ) / (Fintype.card 𝔽 : ℝ)`. -/
theorem card_not_isGeneralRowPosition_le {K L : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] :
    (Nat.card { H : Matrix (Fin K) (Fin L) 𝔽 // ¬ IsGeneralRowPosition H } : ℝ) /
        (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ) ≤
      (K.choose (min K L) : ℝ) * (min K L : ℝ) / (Fintype.card 𝔽 : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let m : ℕ := min K L
  have hmK : m ≤ K := min_le_left K L
  have hmL : m ≤ L := min_le_right K L
  have hmK_card : m ≤ Fintype.card (Fin K) := by simpa using hmK
  let badSubset : Finset (Fin K) → Finset (Matrix (Fin K) (Fin L) 𝔽) := fun T ↦
    Finset.univ.filter fun H : Matrix (Fin K) (Fin L) 𝔽 ↦
      ¬ LinearIndependent 𝔽 (fun i : T ↦ H.row i)
  let subsets : Finset (Finset (Fin K)) := Finset.univ.powersetCard m
  have hcov :
      (Finset.univ.filter fun H : Matrix (Fin K) (Fin L) 𝔽 ↦ ¬ IsGeneralRowPosition H) ⊆
        subsets.biUnion badSubset := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGeneralRowPosition_iff] at hH
    push Not at hH
    obtain ⟨S, hSm, hS_dep⟩ := hH
    obtain ⟨T, hST, hTm⟩ := Finset.exists_superset_card_eq hSm hmK_card
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTm⟩, ?_⟩
    simp only [badSubset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hT_li
    have hinj : Function.Injective (fun i : S ↦ (⟨i.1, hST i.2⟩ : T)) :=
      fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h ↦ Subtype.ext (by simpa using h)
    exact hS_dep (hT_li.comp _ hinj)
  have htot_pos : (0 : ℝ) < (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hbad_bound : ∀ T ∈ subsets,
      ((badSubset T).card : ℝ) / (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ) ≤
        (m : ℝ) / (Fintype.card 𝔽 : ℝ) := by
    intro T hT
    have hTm : T.card = m := (Finset.mem_powersetCard.mp hT).2
    let eT : Fin m ≃ T := (T.orderIsoOfFin hTm).toEquiv
    let φ : Matrix (Fin K) (Fin L) 𝔽 ≃
        Matrix (Fin m) (Fin L) 𝔽 × ({i : Fin K // i ∉ T} → Fin L → 𝔽) :=
      { toFun := fun H ↦ (Matrix.of fun j ↦ H.row (eT j), fun i ↦ H.row i.1)
        invFun := fun p ↦ Matrix.of fun i ↦
          if hi : i ∈ T then p.1 (eT.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
        left_inv := fun H ↦ by
          ext i j
          by_cases hi : i ∈ T
          · simp [hi]
          · simp [hi]
        right_inv := fun ⟨M, R⟩ ↦ by
          ext j l
          · simp
          · simp [j.2] }
    have hφ_dep : ∀ H : Matrix (Fin K) (Fin L) 𝔽,
        (¬ LinearIndependent 𝔽 (fun i : T ↦ H.row i)) ↔
          ¬ LinearIndependent 𝔽 (φ H).1.row := by
      intro H
      refine not_congr ?_
      have hcomp : (φ H).1.row = (fun i : T ↦ H.row i) ∘ eT := rfl
      rw [hcomp]
      exact (linearIndependent_equiv eT).symm
    have hcard_bad :
        (badSubset T).card =
          (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
            ¬ LinearIndependent 𝔽 M.row).card *
            Fintype.card ({i : Fin K // i ∉ T} → Fin L → 𝔽) := by
      have h1 : (badSubset T).card =
          Fintype.card { H : Matrix (Fin K) (Fin L) 𝔽 //
            ¬ LinearIndependent 𝔽 (fun i : T ↦ H.row i) } := by
        rw [Fintype.card_subtype]
      have h2 :
          (Finset.univ.filter fun M : Matrix (Fin m) (Fin L) 𝔽 ↦
            ¬ LinearIndependent 𝔽 M.row).card =
            Fintype.card { M : Matrix (Fin m) (Fin L) 𝔽 //
              ¬ LinearIndependent 𝔽 M.row } := by
        rw [Fintype.card_subtype]
      rw [h1, h2, ← Fintype.card_prod]
      refine Fintype.card_congr
        { toFun := fun H ↦ (⟨(φ H.1).1, (hφ_dep H.1).mp H.2⟩, (φ H.1).2)
          invFun := fun p ↦
            ⟨φ.symm (p.1.1, p.2), (hφ_dep (φ.symm (p.1.1, p.2))).mpr (by simpa using p.1.2)⟩
          left_inv := fun H ↦ Subtype.ext (φ.left_inv H.1)
          right_inv := fun p ↦ by
            ext
            · simp
            · simp }
    have hcard_tot :
        Fintype.card (Matrix (Fin K) (Fin L) 𝔽) =
          Fintype.card (Matrix (Fin m) (Fin L) 𝔽) *
            Fintype.card ({i : Fin K // i ∉ T} → Fin L → 𝔽) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr φ
    have hrest_pos : (0 : ℝ) < (Fintype.card ({i : Fin K // i ∉ T} → Fin L → 𝔽) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hcard_bad, hcard_tot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hrest_pos.ne']
    convert card_not_linearIndependent_row_le (𝔽 := 𝔽) hmL
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcongr_lhs :
      ((Finset.univ.filter fun H : Matrix (Fin K) (Fin L) 𝔽 ↦ ¬ IsGeneralRowPosition H).card : ℝ) ≤
        ∑ T ∈ subsets, ((badSubset T).card : ℝ) := by
    have hnat :
        (Finset.univ.filter fun H : Matrix (Fin K) (Fin L) 𝔽 ↦
          ¬ IsGeneralRowPosition H).card ≤
          (subsets.biUnion badSubset).card :=
      Finset.card_le_card (by convert hcov)
    have hbi := Finset.card_biUnion_le (s := subsets) (t := badSubset)
    exact_mod_cast hnat.trans hbi
  calc (((Finset.univ : Finset (Matrix (Fin K) (Fin L) 𝔽)).filter
        fun H ↦ ¬ IsGeneralRowPosition H).card : ℝ) /
          (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ)
      ≤ (∑ T ∈ subsets, ((badSubset T).card : ℝ)) /
          (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ) :=
        div_le_div_of_nonneg_right hcongr_lhs htot_pos.le
    _ = ∑ T ∈ subsets,
          ((badSubset T).card : ℝ) / (Fintype.card (Matrix (Fin K) (Fin L) 𝔽) : ℝ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ _T ∈ subsets, (m : ℝ) / (Fintype.card 𝔽 : ℝ) := Finset.sum_le_sum hbad_bound
    _ = (subsets.card : ℝ) * ((m : ℝ) / (Fintype.card 𝔽 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (K.choose (min K L) : ℝ) * (min K L : ℝ) / (Fintype.card 𝔽 : ℝ) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
        simp only [m, Nat.cast_min]

/-! ### Concrete finite-field witnesses over `ZMod 5` -/

/-- Local primality fact for `5` used to instantiate `Field (ZMod 5)` in concrete general-position
witnesses without leaking a global `Fact` instance. -/
local instance instFactPrimeFive_ccDefs : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: there exists a `3 × 2` matrix over `ZMod 5` in general row position. -/
theorem exists_isGeneralRowPosition_zmod_five :
    ∃ H : Matrix (Fin 3) (Fin 2) (ZMod 5), IsGeneralRowPosition H := by
  let H : Matrix (Fin 3) (Fin 2) (ZMod 5) := !![1, 0; 0, 1; 1, 1]
  refine ⟨H, fun S hS ↦ Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  let c' : Fin 3 → ZMod 5 := fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0
  have hsum_eq : ∑ i : S, c i • H.row i.1 = ∑ k : Fin 3, c' k • H.row k := by
    calc ∑ i : S, c i • H.row i.1
        = ∑ i : S, c' i.1 • H.row i.1 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [c', i.2]
      _ = ∑ k ∈ S, c' k • H.row k :=
          Finset.sum_coe_sort S (fun k ↦ c' k • H.row k)
      _ = ∑ k : Fin 3, c' k • H.row k :=
          Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by simp [c', hk]
  rw [hsum_eq] at hc
  have h02 : c' 0 + c' 2 = 0 := by
    simpa [H, Fin.sum_univ_three] using congrFun hc 0
  have h12 : c' 1 + c' 2 = 0 := by
    simpa [H, Fin.sum_univ_three] using congrFun hc 1
  have hnot : ∃ k : Fin 3, k ∉ S := by
    by_contra hall
    push Not at hall
    have hcard : S.card = 3 := by
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin]
    omega
  have hc'0 : ∀ k : Fin 3, c' k = 0 := by
    obtain ⟨k, hk⟩ := hnot
    fin_cases k
    · have hk0 : (0 : Fin 3) ∉ S := hk
      have hc0 : c' 0 = 0 := by simp [c', hk0]
      have hc2 : c' 2 = 0 := by simpa [hc0] using h02
      have hc1 : c' 1 = 0 := by simpa [hc2] using h12
      intro j; fin_cases j <;> assumption
    · have hk1 : (1 : Fin 3) ∉ S := hk
      have hc1 : c' 1 = 0 := by simp [c', hk1]
      have hc2 : c' 2 = 0 := by simpa [hc1] using h12
      have hc0 : c' 0 = 0 := by simpa [hc2] using h02
      intro j; fin_cases j <;> assumption
    · have hk2 : (2 : Fin 3) ∉ S := hk
      have hc2 : c' 2 = 0 := by simp [c', hk2]
      have hc0 : c' 0 = 0 := by simpa [hc2] using h02
      have hc1 : c' 1 = 0 := by simpa [hc2] using h12
      intro j; fin_cases j <;> assumption
  intro i
  have := hc'0 i.1
  simpa [c', i.2] using this

/-- Non-tautology witness: there exists a nonzero `3 × 2` matrix over `ZMod 5` with proportional
rows that fails `IsGeneralRowPosition`. -/
theorem exists_not_isGeneralRowPosition_zmod_five :
    ∃ H : Matrix (Fin 3) (Fin 2) (ZMod 5), H ≠ 0 ∧ ¬ IsGeneralRowPosition H := by
  let H : Matrix (Fin 3) (Fin 2) (ZMod 5) := !![1, 2; 2, 4; 0, 1]
  refine ⟨H, ?_, ?_⟩
  · intro h0
    have h00 : H 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [H] at h00
  · intro hgp
    let S : Finset (Fin 3) := {0, 1}
    have hli := hgp S (by decide)
    have hsum : ∑ i : S, (if i.1 = 0 then (3 : ZMod 5) else 1) • H.row i.1 = 0 := by
      rw [Finset.sum_coe_sort S (fun k ↦ (if k = 0 then (3 : ZMod 5) else 1) • H.row k)]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      fin_cases j
      · dsimp only [H, S]; decide
      · dsimp only [H, S]; decide
    have h0 := Fintype.linearIndependent_iff.mp hli _ hsum ⟨0, by decide⟩
    simp only [↓reduceIte] at h0
    exact absurd h0 (by decide)

end GeneralRowPosition

end PaperLib.InformationTheory.CodedCaching
