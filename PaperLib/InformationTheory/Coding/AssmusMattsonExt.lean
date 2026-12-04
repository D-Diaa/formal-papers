module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.PlessMoments
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Assmus–Mattson Theorem for Linear Codes

This module formalizes the Assmus–Mattson theorem for linear codes over finite fields: the
coordinate supports of fixed-weight codewords in a linear code $C \le F^\iota$ form combinatorial
$t$-designs (`Finset.IsTDesign`) when the number of nonzero weights of $C$ not exceeding
$|\iota| - t$ is at most $d(C^\perp) - t$.

## Main declarations

- `TauCeti.LinearCode.supportDesign`, `TauCeti.LinearCode.supportDesign_def`,
  `TauCeti.LinearCode.mem_supportDesign_iff`, `TauCeti.LinearCode.card_of_mem_supportDesign`,
  `TauCeti.LinearCode.supportDesign_nonempty_iff`,
  `TauCeti.LinearCode.supportDesign_eq_singleton_univ`: support design at weight `w`.
- `TauCeti.LinearCode.exists_smul_eq_of_wordSupport_eq`,
  `TauCeti.LinearCode.natCard_wordSupport_eq`,
  `TauCeti.LinearCode.card_sub_one_mul_card_filter_disjoint_supportDesign`: scalar-multiple
  uniqueness and $(q - 1)$-to-$1$ counting below $(q - 2) w < (q - 1) d$.
- `TauCeti.LinearCode.finrank_shorten_compl_eq`,
  `TauCeti.LinearCode.weightDistribution_puncture_compl_eq_zero`,
  `TauCeti.LinearCode.weightDistribution_shorten_compl_eq`,
  `TauCeti.LinearCode.weightDistribution_puncture_compl_eq`: Pless moment and
  Vandermonde–Pochhammer invariance of shortened and punctured weight distributions.
- `TauCeti.LinearCode.assmusMattson_isTDesign`,
  `TauCeti.LinearCode.assmusMattson_isTDesign_card`,
  `TauCeti.LinearCode.assmusMattson_euclideanDual_isTDesign`,
  `TauCeti.LinearCode.assmusMattson_isTDesign_of_dual_weights_le`,
  `TauCeti.LinearCode.assmusMattson_isOneDesign_of_card_weights_le_two`,
  `TauCeti.LinearCode.assmusMattson_isOneDesign_of_subset_pair`: primal, dual, full-weight,
  and $1$-design forms of the Assmus–Mattson theorem.
- `TauCeti.LinearCode.isBIBD_supportDesign_singleParityCheckCode_fin_four`,
  `TauCeti.LinearCode.isTDesign_supportDesign_tetracode`,
  `TauCeti.LinearCode.not_isTDesign_supportDesign_sharpness`: positive `[Nontrivial]` witnesses
  and sharpness counterexample.
-/

public section

namespace TauCeti.LinearCode

open Finset PaperLib.InformationTheory.Coding TauCeti

/-! ### 1. Support Design of a Linear Code -/

section SupportDesign

variable {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The support design `supportDesign C w` of a linear code `C` at weight `w`: the finite family
of coordinate supports `wordSupport c` of codewords `c ∈ C` with `hammingNorm c = w`. -/
@[expose] noncomputable def supportDesign (C : LinearCode F ι) (w : ℕ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ hammingNorm c = w).image wordSupport

/-- Definitional expansion of `TauCeti.LinearCode.supportDesign`. -/
theorem supportDesign_def (C : LinearCode F ι) (w : ℕ) :
    supportDesign C w =
      (by classical exact
        (Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ hammingNorm c = w).image wordSupport) :=
  rfl

/-- Membership characterization for `TauCeti.LinearCode.supportDesign`. -/
@[simp]
theorem mem_supportDesign_iff {C : LinearCode F ι} {w : ℕ} {B : Finset ι} :
    B ∈ supportDesign C w ↔ ∃ c ∈ C, hammingNorm c = w ∧ wordSupport c = B := by
  classical
  rw [supportDesign_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- Every block in `supportDesign C w` has cardinality `w`. -/
theorem card_of_mem_supportDesign {C : LinearCode F ι} {w : ℕ} {B : Finset ι}
    (hB : B ∈ supportDesign C w) : B.card = w := by
  obtain ⟨c, -, hwt, rfl⟩ := mem_supportDesign_iff.mp hB; rw [card_wordSupport, hwt]

/-- `supportDesign C w` is nonempty iff `C` has at least one codeword of weight `w`. -/
theorem supportDesign_nonempty_iff {C : LinearCode F ι} {w : ℕ} :
    (supportDesign C w).Nonempty ↔ (C : Set (ι → F)).weightDistribution w ≠ 0 := by
  rw [Set.weightDistribution_ne_zero_iff (Set.toFinite _)]; simp [Finset.Nonempty]

/-- If `C` contains a codeword of full weight `Fintype.card ι`, its full-weight support design
is `{Finset.univ}`. -/
theorem supportDesign_eq_singleton_univ {C : LinearCode F ι}
    (hne : (C : Set (ι → F)).weightDistribution (Fintype.card ι) ≠ 0) :
    supportDesign C (Fintype.card ι) = {Finset.univ} := by
  obtain ⟨B₀, hB₀⟩ := supportDesign_nonempty_iff.mpr hne
  have hB₀_univ : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (card_of_mem_supportDesign hB₀)
  ext B; rw [Finset.mem_singleton]
  exact ⟨fun hB ↦ Finset.eq_univ_of_card B (card_of_mem_supportDesign hB),
    fun h ↦ h ▸ hB₀_univ ▸ hB₀⟩

end SupportDesign

/-! ### 2. Scalar-Multiple Uniqueness and Codeword-to-Support Counting -/

section ScalarUniqueness

/-- If two nonzero codewords `c₁, c₂ ∈ C` have the same coordinate support and
`(q - 2) * wt(c₁) < (q - 1) * d`, then `c₂ = a • c₁` for some nonzero scalar `a : F`. -/
theorem exists_smul_eq_of_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (_hc₁0 : c₁ ≠ 0) (hsupp : wordSupport c₁ = wordSupport c₂)
    (hbound : (Fintype.card F - 2) * hammingNorm c₁ < (Fintype.card F - 1) * d) :
    ∃ a : F, a ≠ 0 ∧ c₂ = a • c₁ := by
  classical
  let S : Finset ι := wordSupport c₁
  let U : Finset F := Finset.univ.erase 0
  have hU_ne : U.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩⟩
  have hU_card : U.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hmaps : ∀ i ∈ S, c₂ i / c₁ i ∈ U := fun i hi ↦
    Finset.mem_erase.mpr ⟨div_ne_zero (mem_wordSupport.mp (hsupp ▸ hi)) (mem_wordSupport.mp hi),
      Finset.mem_univ _⟩
  obtain ⟨a, haU, ha_max⟩ :=
    Finset.exists_max_image U (fun a ↦ (S.filter fun i ↦ c₂ i / c₁ i = a).card) hU_ne
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp haU).1
  let m : ℕ := (S.filter fun i ↦ c₂ i / c₁ i = a).card
  have hm_le : m ≤ hammingNorm c₁ := (Finset.card_filter_le S _).trans_eq (card_wordSupport c₁)
  have hmul_m : hammingNorm c₁ ≤ (Fintype.card F - 1) * m := by
    calc hammingNorm c₁ = S.card := (card_wordSupport c₁).symm
      _ = ∑ b ∈ U, (S.filter fun i ↦ c₂ i / c₁ i = b).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _b ∈ U, m := Finset.sum_le_sum fun b hb ↦ ha_max b hb
      _ = (Fintype.card F - 1) * m := by rw [Finset.sum_const, smul_eq_mul, hU_card]
  by_cases hzero : c₂ - a • c₁ = 0
  · exact ⟨a, ha0, sub_eq_zero.mp hzero⟩
  · have hd_le : d ≤ hammingNorm (c₂ - a • c₁) :=
      hd (c₂ - a • c₁) (C.sub_mem hc₂ (C.smul_mem a hc₁)) hzero
    have hsub_supp : wordSupport (c₂ - a • c₁) ⊆ S \ (S.filter fun i ↦ c₂ i / c₁ i = a) := by
      intro i hi; rw [mem_wordSupport, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_ne_zero] at hi
      have hiS : i ∈ S := by
        by_contra hiS
        have hc1 : c₁ i = 0 := not_not.mp (mt mem_wordSupport.mpr hiS)
        have hc2 : c₂ i = 0 := not_not.mp (mt mem_wordSupport.mpr (hsupp ▸ hiS))
        exact hi (by simp [hc1, hc2])
      exact Finset.mem_sdiff.mpr ⟨hiS, fun hfil ↦
        hi ((div_eq_iff (mem_wordSupport.mp hiS)).mp (Finset.mem_filter.mp hfil).2)⟩
    have hnorm_le : hammingNorm (c₂ - a • c₁) ≤ hammingNorm c₁ - m := by
      calc hammingNorm (c₂ - a • c₁) = (wordSupport (c₂ - a • c₁)).card :=
          (card_wordSupport _).symm
        _ ≤ (S \ (S.filter fun i ↦ c₂ i / c₁ i = a)).card := Finset.card_le_card hsub_supp
        _ = S.card - m := Finset.card_sdiff_of_subset (Finset.filter_subset _ S)
        _ = hammingNorm c₁ - m := by rw [card_wordSupport]
    have h1 : (Fintype.card F - 1) * d ≤ (Fintype.card F - 1) * (hammingNorm c₁ - m) :=
      Nat.mul_le_mul_left _ (hd_le.trans hnorm_le)
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    zify [hm_le, hq1, hq2] at h1 hmul_m hbound; linarith

/-- Below `(q - 2) * w < (q - 1) * d` (`0 < w`), each support `B ∈ supportDesign C w` arises
from `Fintype.card F - 1` codewords of `C`. -/
theorem natCard_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι} {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw0 : 0 < w) {B : Finset ι}
    (hB : B ∈ supportDesign C w)
    (hbound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) :
    Nat.card {c : ι → F // c ∈ C ∧ wordSupport c = B} = Fintype.card F - 1 := by
  classical
  obtain ⟨c₀, hc₀C, hc₀wt, rfl⟩ := mem_supportDesign_iff.mp hB
  have hc₀0 : c₀ ≠ 0 := hammingNorm_pos_iff.mp (hc₀wt ▸ hw0)
  let φ : Fˣ → {c : ι → F // c ∈ C ∧ wordSupport c = wordSupport c₀} := fun a ↦
    ⟨a.1 • c₀, C.smul_mem a.1 hc₀C, by ext i; simp [mem_wordSupport, a.ne_zero]⟩
  have hinj : Function.Injective φ := fun a₁ a₂ h ↦ by
    have hsub : (a₁.1 - a₂.1) • c₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
    exact (smul_eq_zero.mp hsub).elim (fun ha ↦ Units.ext (sub_eq_zero.mp ha))
      (fun hc ↦ absurd hc hc₀0)
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hcC, hcsupp⟩
    obtain ⟨a, ha0, rfl⟩ := exists_smul_eq_of_wordSupport_eq hd hc₀C hcC hc₀0 hcsupp.symm
      (hc₀wt ▸ hbound)
    exact ⟨Units.mk0 a ha0, rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm).trans
    (@Fintype.card_units F _ _ _)

private lemma card_filter_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (D : LinearCode F ι) [Fintype D] {d_D u : ℕ}
    (hd_D : ∀ y ∈ D, y ≠ 0 → d_D ≤ hammingNorm y) (hu0 : 0 < u)
    (hub : (Fintype.card F - 2) * u < (Fintype.card F - 1) * d_D)
    (P : Finset ι → Prop) [DecidablePred P] :
    (Finset.univ.filter fun y : D ↦ hammingNorm y.1 = u ∧ P (wordSupport y.1)).card =
      ((supportDesign D u).filter P).card * (Fintype.card F - 1) := by
  classical
  let S₀ : Finset D := Finset.univ.filter fun y : D ↦
    hammingNorm y.1 = u ∧ P (wordSupport y.1)
  have hmaps : ∀ y ∈ S₀, wordSupport y.1 ∈ (supportDesign D u).filter P := fun y hy ↦ by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Finset.mem_filter.mpr ⟨mem_supportDesign_iff.mpr ⟨y.1, y.2, hy.1, rfl⟩, hy.2⟩
  change S₀.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hconst : ∀ β ∈ (supportDesign D u).filter P,
      (S₀.filter fun y ↦ wordSupport y.1 = β).card = Fintype.card F - 1 := fun β hβ ↦ by
    rw [Finset.mem_filter] at hβ
    have hcard_eq : (S₀.filter fun y ↦ wordSupport y.1 = β).card =
        Nat.card {c : ι → F // c ∈ D ∧ wordSupport c = β} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (S₀.filter fun y ↦ wordSupport y.1 = β)]
      exact Fintype.card_congr
        ⟨fun y ↦ ⟨y.1.1, y.1.2, (Finset.mem_filter.mp y.2).2⟩,
         fun c ↦ ⟨⟨c.1, c.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
           ⟨Finset.mem_univ _, by rw [← card_wordSupport, c.2.2, card_of_mem_supportDesign hβ.1],
            (by rw [c.2.2]; exact hβ.2 : P (wordSupport c.1))⟩, c.2.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_eq, natCard_wordSupport_eq hd_D hu0 hβ.1 hub]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma sum_filter_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (D : LinearCode F ι) [Fintype D] {d_D u : ℕ}
    (hd_D : ∀ y ∈ D, y ≠ 0 → d_D ≤ hammingNorm y) (hu0 : 0 < u)
    (hub : (Fintype.card F - 2) * u < (Fintype.card F - 1) * d_D)
    (P : Finset ι → Prop) [DecidablePred P] :
    (∑ y : D with hammingNorm y.1 = u, if P (wordSupport y.1) then (1 : ℤ) else 0) =
      (((supportDesign D u).filter P).card : ℤ) * ((Fintype.card F - 1 : ℕ) : ℤ) := by
  have h1 : (∑ y : D with hammingNorm y.1 = u, if P (wordSupport y.1) then (1 : ℤ) else 0) =
      (((Finset.univ.filter fun y : D ↦
        hammingNorm y.1 = u ∧ P (wordSupport y.1)).card : ℕ) : ℤ) := by
    rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h1 : hammingNorm y.1 = u <;> by_cases h2 : P (wordSupport y.1) <;> simp [h1, h2]
  rw [h1, card_filter_wordSupport_eq D hd_D hu0 hub P, Nat.cast_mul]

private lemma wordSupport_eq_map_shorten {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] {T : Finset ι} {c : ι → F} {z : ↥(T : Set ι)ᶜ → F}
    (hc0 : ∀ i ∉ (T : Set ι)ᶜ, c i = 0) (hcz : ∀ j, c j.1 = z j) :
    wordSupport c = (wordSupport z).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext i; simp only [mem_wordSupport, Finset.mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, Set.mem_compl_iff, Finset.mem_coe, exists_and_right, exists_eq_right]
  refine ⟨fun hci ↦ ?_, fun ⟨hiT, hzi⟩ ↦ (hcz ⟨i, hiT⟩).trans_ne hzi⟩
  have hiT : i ∉ T := fun hiT ↦ hci (hc0 i (by simpa using hiT))
  exact ⟨hiT, (hcz ⟨i, hiT⟩).symm.trans_ne hci⟩

/-- For `0 < w` with `(q - 2) * w < (q - 1) * d` and `T : Finset ι`, `(q - 1)` times the number
of blocks in `supportDesign C w` disjoint from `T` equals
`(shorten C (T : Set ι)ᶜ).weightDistribution w`. -/
theorem card_sub_one_mul_card_filter_disjoint_supportDesign {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw0 : 0 < w)
    (hbound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) (T : Finset ι) :
    (Fintype.card F - 1) * ((supportDesign C w).filter (Disjoint T ·)).card =
      (shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w := by
  classical
  let _instC : Fintype C := Fintype.ofFinite C
  rw [mul_comm, ← card_filter_wordSupport_eq C hd hw0 hbound (Disjoint T ·),
    Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  refine Finset.card_bij (fun y _ (j : ↥(T : Set ι)ᶜ) ↦ y.1 j.1) ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy0 : ∀ i ∉ (T : Set ι)ᶜ, y.1 i = 0 := fun i hi ↦
      not_not.mp (mt mem_wordSupport.mpr (Finset.disjoint_left.mp hy.2 (by simpa using hi)))
    have hwt : hammingNorm (fun j : ↥(T : Set ι)ᶜ ↦ y.1 j.1) = w := by
      rw [← card_wordSupport, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
        ← wordSupport_eq_map_shorten hy0 (fun _ ↦ rfl), card_wordSupport, hy.1]
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      (TauCeti.mem_shorten.mpr ⟨y.1, y.2, hy0, fun _ ↦ rfl⟩), hwt⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂; ext i
    by_cases hi : i ∈ T
    · exact (not_not.mp (mt mem_wordSupport.mpr (Finset.disjoint_left.mp hy₁.2 hi))).trans
        (not_not.mp (mt mem_wordSupport.mpr (Finset.disjoint_left.mp hy₂.2 hi))).symm
    · exact congrFun heq ⟨i, by simpa using hi⟩
  · intro z hz; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    obtain ⟨c, hcC, hc0, hcz⟩ := TauCeti.mem_shorten.mp hz.1
    have hdisj : Disjoint T (wordSupport c) :=
      Finset.disjoint_left.mpr fun i hi hci ↦ mem_wordSupport.mp hci (hc0 i (by simpa using hi))
    have hwt : hammingNorm c = w := by
      rw [← card_wordSupport, wordSupport_eq_map_shorten hc0 hcz, Finset.card_map,
        card_wordSupport, hz.2]
    exact ⟨⟨c, hcC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, hdisj⟩, funext hcz⟩

end ScalarUniqueness

/-! ### 3. Weight-Distribution Invariance of Shortened and Punctured Codes -/

section ShortenInvariance

private lemma card_compl_set_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    Fintype.card ↥(T : Set ι)ᶜ = Fintype.card ι - T.card := by
  rw [Fintype.card_subtype, ← Finset.card_compl]; congr 1; ext x; simp

/-- Shortening `C` outside `T` reduces `finrank` by `T.card` whenever `T.card < d(C⊥)`. -/
theorem finrank_shorten_compl_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι)
    (hT : ∀ y ∈ C.euclideanDual, y ≠ 0 → T.card < hammingNorm y) :
    Module.finrank F (shorten C (T : Set ι)ᶜ) = Module.finrank F C - T.card := by
  classical
  have hshort_bot : shorten C.euclideanDual (T : Set ι) = ⊥ := by
    rw [eq_bot_iff]; intro z hz; obtain ⟨y, hy, hy0, hyz⟩ := TauCeti.mem_shorten.mp hz
    have hsupp : wordSupport y ⊆ T := fun i hi ↦ by
      by_contra hiT; exact mem_wordSupport.mp hi (hy0 i hiT)
    have hwt : hammingNorm y ≤ T.card :=
      (card_wordSupport y).symm.trans_le (Finset.card_le_card hsupp)
    have hy_zero : y = 0 := by by_contra hy_ne; exact absurd (hT y hy hy_ne) (not_lt.mpr hwt)
    ext j; simp [← hyz j, hy_zero]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (puncture C (T : Set ι))
  rw [TauCeti.euclideanDual_puncture, hshort_bot, finrank_bot, add_zero] at hdual_dim
  have hTcard : Fintype.card ↥(T : Set ι) = T.card := Fintype.card_coe T
  have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl C (T : Set ι)
  omega

/-- Puncturing `C.euclideanDual` outside `T` has zero weight distribution in positive degrees
strictly below `d(C⊥) - T.card`. -/
theorem weightDistribution_puncture_compl_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι] (C : LinearCode F ι) {d' r : ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (T : Finset ι)
    (hr0 : 0 < r) (hr : r < d' - T.card) :
    (puncture C.euclideanDual (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution r =
      0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]; refine .inl ⟨fun ⟨z, hz, hzr⟩ ↦ ?_⟩
  have hz0 : z ≠ 0 := hammingNorm_pos_iff.mp (hzr ▸ hr0)
  obtain ⟨y, hy, hyz⟩ := TauCeti.mem_puncture.mp hz
  have hy0 : y ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz0; exact Function.ne_iff.mpr ⟨j.1, (hyz j).trans_ne hj⟩
  have hsupp : wordSupport y ⊆
      (wordSupport z).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ T := by
    intro i hi; by_cases hiT : i ∈ T
    · exact Finset.mem_union_right _ hiT
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨i, by simpa using hiT⟩, ?_, rfl⟩)
      rw [mem_wordSupport, ← hyz]; exact mem_wordSupport.mp hi
  have hwt : hammingNorm y ≤ r + T.card := by
    calc hammingNorm y = (wordSupport y).card := (card_wordSupport y).symm
      _ ≤ ((wordSupport z).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ T).card :=
        Finset.card_le_card hsupp
      _ ≤ ((wordSupport z).map ⟨Subtype.val, Subtype.val_injective⟩).card + T.card :=
        Finset.card_union_le _ _
      _ = r + T.card := by rw [Finset.card_map, card_wordSupport, hzr]
  have hd_le := hd' y hy hy0; omega

private lemma weightDistribution_shorten_compl_eq_zero_of_notMem {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq F] [DecidableEq ι] (C : LinearCode F ι) {t w : ℕ}
    {W : Finset ℕ}
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (T : Finset ι) (hT : T.card = t) (hw0 : w ≠ 0) (hwW : w ∉ W) :
    (shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]; refine .inl ⟨fun ⟨z, hz, hzw⟩ ↦ ?_⟩
  have hz0 : z ≠ 0 := hammingNorm_pos_iff.mp (hzw ▸ Nat.pos_of_ne_zero hw0)
  obtain ⟨c, hc, hc0, hcz⟩ := TauCeti.mem_shorten.mp hz
  have hc_ne : c ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz0; exact Function.ne_iff.mpr ⟨j.1, (hcz j).trans_ne hj⟩
  have hwt : hammingNorm c = w := by
    rw [← card_wordSupport, wordSupport_eq_map_shorten hc0 hcz, Finset.card_map,
      card_wordSupport, hzw]
  have hle : hammingNorm c ≤ Fintype.card ι - t := by
    rw [hwt, ← hzw, ← hT, ← card_compl_set_coe T]; exact hammingNorm_le_card_fintype
  exact hwW (hwt ▸ hW_cover c hc hc_ne hle)

private lemma det_choose_matrix_ne_zero {m : ℕ} (u : Fin m → ℕ) (hu : Function.Injective u) :
    (Matrix.of fun i j : Fin m ↦ ((u i).choose (j : ℕ) : ℤ)).det ≠ 0 := by
  let v : Fin m → ℤ := fun i ↦ (u i : ℤ)
  have hvd : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hu)
  have hpoly : (Matrix.vandermonde v).det =
      (Matrix.of fun i j : Fin m ↦ (descPochhammer ℤ (j : ℕ)).eval (v i)).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
      (fun j ↦ descPochhammer ℤ (j : ℕ)) (fun j ↦ descPochhammer_natDegree ℤ (j : ℕ))
      (fun j ↦ monic_descPochhammer ℤ (j : ℕ))
  have hmat : (Matrix.of fun i j : Fin m ↦ (descPochhammer ℤ (j : ℕ)).eval (v i)) =
      Matrix.of fun i j : Fin m ↦ ((j : ℕ).factorial : ℤ) * ((u i).choose (j : ℕ) : ℤ) := by
    ext i j; dsimp [v]
    simp only [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hdet_mul : (Matrix.vandermonde v).det =
      (∏ j : Fin m, ((j : ℕ).factorial : ℤ)) *
        (Matrix.of fun i j : Fin m ↦ ((u i).choose (j : ℕ) : ℤ)).det := by
    rw [hpoly, hmat]
    simpa [mul_comm] using (Matrix.det_mul_row (fun j : Fin m ↦ ((j : ℕ).factorial : ℤ))
      (Matrix.of fun i j : Fin m ↦ ((u i).choose (j : ℕ) : ℤ)))
  intro hzero; rw [hzero, mul_zero] at hdet_mul; exact hvd hdet_mul

/-- **Assmus–Mattson weight-distribution invariance of shortened codes**: if `t < d(C⊥)` and
the nonzero weights of `C` not exceeding `Fintype.card ι - t` lie in `W` with `W.card ≤ d(C⊥) - t`,
then `(shorten C (T : Set ι)ᶜ).weightDistribution w` is independent of `T` (`T.card = t`). -/
theorem weightDistribution_shorten_compl_eq {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t)
    {T₁ T₂ : Finset ι} (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (w : ℕ) :
    (shorten C (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w =
      (shorten C (T₂ : Set ι)ᶜ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution w := by
  let D₁ := shorten C (T₁ : Set ι)ᶜ
  let D₂ := shorten C (T₂ : Set ι)ᶜ
  have hn₁ : Fintype.card ↥(T₁ : Set ι)ᶜ = Fintype.card ι - t :=
    (card_compl_set_coe T₁).trans (by rw [hT₁])
  have hn₂ : Fintype.card ↥(T₂ : Set ι)ᶜ = Fintype.card ι - t :=
    (card_compl_set_coe T₂).trans (by rw [hT₂])
  have hk₁ : Module.finrank F D₁ = Module.finrank F C - t := by
    simpa [D₁, hT₁] using
      finrank_shorten_compl_eq C T₁ (fun y hy hy0 ↦ hT₁ ▸ ht.trans_le (hd' y hy hy0))
  have hk₂ : Module.finrank F D₂ = Module.finrank F C - t := by
    simpa [D₂, hT₂] using
      finrank_shorten_compl_eq C T₂ (fun y hy hy0 ↦ hT₂ ▸ ht.trans_le (hd' y hy hy0))
  have hsum_eq : ∀ r : ℕ, r < d' - t →
      ∑ j ∈ Finset.range (Fintype.card ↥(T₁ : Set ι)ᶜ + 1),
          ((D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) =
        ∑ j ∈ Finset.range (Fintype.card ↥(T₂ : Set ι)ᶜ + 1),
          ((D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) := by
    intro r hr
    have hp₁ := pow_mul_sum_choose_weightDistribution_eq D₁ r
    have hp₂ := pow_mul_sum_choose_weightDistribution_eq D₂ r
    have hrhs_fn : ∀ (T : Finset ι) (hT : T.card = t)
        (hn : Fintype.card ↥(T : Set ι)ᶜ = Fintype.card ι - t),
        ∑ u ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ u *
            (((shorten C (T : Set ι)ᶜ).euclideanDual :
              Set (↥(T : Set ι)ᶜ → F)).weightDistribution u : ℤ) *
            ((Fintype.card ↥(T : Set ι)ᶜ - u).choose (r - u) : ℤ) *
            ((Nat.card F : ℤ) - 1) ^ (r - u) =
          (((Fintype.card ι - t).choose r : ℤ)) * ((Nat.card F : ℤ) - 1) ^ r := by
      intro T hT hn; rw [Finset.sum_eq_single 0]
      · rw [Set.weightDistribution_zero (shorten C (T : Set ι)ᶜ).euclideanDual.zero_mem]
        simp [hn]
      · intro u hu hu0
        have hu_lt : u < d' - T.card := by rw [hT]; exact (Finset.mem_range.mp hu).trans_le hr
        have hzero : ((shorten C (T : Set ι)ᶜ).euclideanDual :
            Set (↥(T : Set ι)ᶜ → F)).weightDistribution u = 0 := by
          rw [TauCeti.euclideanDual_shorten]
          exact weightDistribution_puncture_compl_eq_zero C hd' T (Nat.pos_of_ne_zero hu0) hu_lt
        rw [hzero]; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0
    rw [hrhs_fn T₁ hT₁ hn₁, hk₁] at hp₁; rw [hrhs_fn T₂ hT₂ hn₂, hk₂] at hp₂
    exact mul_left_cancel₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (hp₁.trans hp₂.symm)
  have hrewrite : ∀ (T : Finset ι) (hT : T.card = t) (r : ℕ),
      ∑ j ∈ Finset.range (Fintype.card ↥(T : Set ι)ᶜ + 1),
          ((shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution j : ℤ) *
            (j.choose r : ℤ) =
        ∑ j ∈ insert 0 W,
          ((shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution j : ℤ) *
            (j.choose r : ℤ) := by
    intro T hT r
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ (fun _ _ _ ↦ rfl)
    · intro j _ hj0; by_cases hjz : j = 0
      · subst hjz; exact Finset.mem_insert_self 0 W
      · refine Finset.mem_insert_of_mem ?_; by_contra hjW
        exact hj0 (by
          simp [weightDistribution_shorten_compl_eq_zero_of_notMem C hW_cover T hT hjz hjW])
    · intro j _ hj0; refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hj0, rfl⟩
      by_contra hlt; push Not at hlt
      exact hj0 (by simp [Set.weightDistribution_eq_zero_of_card_lt hlt])
  have hW_sum : ∀ r : ℕ, r < d' - t →
      ∑ u ∈ W, (((D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution u : ℤ) -
          ((D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution u : ℤ)) *
          (u.choose r : ℤ) = 0 := by
    intro r hr; have h12 := hsum_eq r hr
    rw [hrewrite T₁ hT₁ r, hrewrite T₂ hT₂ r] at h12
    have h0W : (0 : ℕ) ∉ W := fun h0 ↦ (hW_pos 0 h0).false
    rw [Finset.sum_insert h0W, Finset.sum_insert h0W,
      Set.weightDistribution_zero D₁.zero_mem, Set.weightDistribution_zero D₂.zero_mem] at h12
    have hsub : ∑ u ∈ W, ((D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution u : ℤ) *
          (u.choose r : ℤ) -
        ∑ u ∈ W, ((D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution u : ℤ) *
          (u.choose r : ℤ) = 0 := sub_eq_zero.mpr (add_left_cancel h12)
    rw [← Finset.sum_sub_distrib] at hsub; simpa [sub_mul] using hsub
  let m : ℕ := W.card
  let e : Fin m ≃ W := W.equivFin.symm
  let u : Fin m → ℕ := fun i ↦ (e i).1
  let v : Fin m → ℤ := fun i ↦
    ((D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution (u i) : ℤ) -
      ((D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution (u i) : ℤ)
  have hvM :
      Matrix.vecMul v (Matrix.of (fun i j : Fin m ↦ ((u i).choose (j : ℕ) : ℤ))) = 0 := by
    ext j; have hsum_j := hW_sum (j : ℕ) (lt_of_lt_of_le j.isLt hW_card)
    rw [← Finset.sum_coe_sort W, ← e.sum_comp] at hsum_j
    simpa [Matrix.vecMul_eq_sum, v, u] using hsum_j
  have hv0 : v = 0 := Matrix.eq_zero_of_vecMul_eq_zero
    (det_choose_matrix_ne_zero u (Subtype.val_injective.comp e.injective)) hvM
  by_cases hw0 : w = 0
  · subst hw0; rw [Set.weightDistribution_zero D₁.zero_mem, Set.weightDistribution_zero D₂.zero_mem]
  · by_cases hwW : w ∈ W
    · have hvi := congrFun hv0 (e.symm ⟨w, hwW⟩); dsimp [v, u] at hvi
      rw [e.apply_symm_apply] at hvi
      exact Nat.cast_injective (sub_eq_zero.mp hvi)
    · rw [weightDistribution_shorten_compl_eq_zero_of_notMem C hW_cover T₁ hT₁ hw0 hwW,
        weightDistribution_shorten_compl_eq_zero_of_notMem C hW_cover T₂ hT₂ hw0 hwW]

/-- Under the Assmus–Mattson hypotheses,
`(puncture C.euclideanDual (T : Set ι)ᶜ).weightDistribution w` is independent of `T`
(`T.card = t`). -/
theorem weightDistribution_puncture_compl_eq {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t)
    {T₁ T₂ : Finset ι} (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (w : ℕ) :
    (puncture C.euclideanDual (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w =
      (puncture C.euclideanDual (T₂ : Set ι)ᶜ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution
        w := by
  let D₁ := shorten C (T₁ : Set ι)ᶜ
  let D₂ := shorten C (T₂ : Set ι)ᶜ
  have hn₁ : Fintype.card ↥(T₁ : Set ι)ᶜ = Fintype.card ι - t :=
    (card_compl_set_coe T₁).trans (by rw [hT₁])
  have hn₂ : Fintype.card ↥(T₂ : Set ι)ᶜ = Fintype.card ι - t :=
    (card_compl_set_coe T₂).trans (by rw [hT₂])
  by_cases hwn : Fintype.card ι - t < w
  · rw [Set.weightDistribution_eq_zero_of_card_lt (hn₁ ▸ hwn),
      Set.weightDistribution_eq_zero_of_card_lt (hn₂ ▸ hwn)]
  · have hwle : w ≤ Fintype.card ι - t := not_lt.mp hwn
    have henum : (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator =
        (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := by
      rw [Set.weightEnumerator_def, Set.weightEnumerator_def, hn₁, hn₂]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [weightDistribution_shorten_compl_eq C hd' ht hW_pos hW_cover hW_card hT₁ hT₂ u]
    have hk₁ : Module.finrank F D₁ = Module.finrank F C - t := by
      simpa [D₁, hT₁] using
        finrank_shorten_compl_eq C T₁ (fun y hy hy0 ↦ hT₁ ▸ ht.trans_le (hd' y hy hy0))
    have hk₂ : Module.finrank F D₂ = Module.finrank F C - t := by
      simpa [D₂, hT₂] using
        finrank_shorten_compl_eq C T₂ (fun y hy hy0 ↦ hT₂ ▸ ht.trans_le (hd' y hy hy0))
    have hcard_eq : Nat.card D₁ = Nat.card D₂ := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := D₁),
        Module.natCard_eq_pow_finrank (K := F) (V := D₂), hk₁, hk₂]
    have hmw₁ := Submodule.natCard_mul_weightEnumerator_euclideanDual D₁
    have hmw₂ := Submodule.natCard_mul_weightEnumerator_euclideanDual D₂
    have hcard_ne : (Nat.card D₂ : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hdual_enum : (D₁.euclideanDual : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator =
        (D₂.euclideanDual : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := by
      apply mul_left_cancel₀ hcard_ne
      calc (Nat.card D₂ : MvPolynomial (Fin 2) ℤ) *
            (D₁.euclideanDual : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator
          = (Nat.card D₁ : MvPolynomial (Fin 2) ℤ) *
              (D₁.euclideanDual : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator := by rw [hcard_eq]
        _ = MvPolynomial.aeval
              ![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
                MvPolynomial.X 0 - MvPolynomial.X 1]
              (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator := hmw₁
        _ = MvPolynomial.aeval
              ![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
                MvPolynomial.X 0 - MvPolynomial.X 1]
              (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := by rw [henum]
        _ = (Nat.card D₂ : MvPolynomial (Fin 2) ℤ) *
              (D₂.euclideanDual : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := hmw₂.symm
    let deg : Fin 2 →₀ ℕ := Finsupp.single 0 (Fintype.card ι - t - w) + Finsupp.single 1 w
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff deg) hdual_enum
    have hd0 : deg 0 = Fintype.card ι - t - w := by simp [deg]
    have hd1 : deg 1 = w := by simp [deg]
    have hsum1 : deg 0 + deg 1 = Fintype.card ↥(T₁ : Set ι)ᶜ := by rw [hd0, hd1, hn₁]; omega
    have hsum2 : deg 0 + deg 1 = Fintype.card ↥(T₂ : Set ι)ᶜ := by rw [hd0, hd1, hn₂]; omega
    rw [Set.coeff_weightEnumerator, Set.coeff_weightEnumerator,
      ite_eq_left_iff.mpr (fun h ↦ absurd hsum1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hsum2 h), hd1] at hcoeff
    dsimp [D₁, D₂] at hcoeff
    rw [TauCeti.euclideanDual_shorten, TauCeti.euclideanDual_shorten] at hcoeff
    exact Nat.cast_injective hcoeff

end ShortenInvariance

/-! ### 4. Main Assmus–Mattson Theorems and Concrete Witnesses -/

section MainTheorems

private lemma card_filter_disjoint_eq_sum_powerset_subset {ι : Type*} [DecidableEq ι]
    (B : Finset (Finset ι)) (U : Finset ι) :
    ((B.filter (Disjoint U ·)).card : ℤ) =
      ∑ R ∈ U.powerset, (-1 : ℤ) ^ R.card * ((B.filter (R ⊆ ·)).card : ℤ) := by
  symm
  calc ∑ R ∈ U.powerset, (-1 : ℤ) ^ R.card * ((B.filter (R ⊆ ·)).card : ℤ)
      = ∑ R ∈ U.powerset, ∑ β ∈ B, if R ⊆ β then (-1 : ℤ) ^ R.card else 0 :=
        Finset.sum_congr rfl fun R _ ↦ by
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
    _ = ∑ β ∈ B, ∑ R ∈ U.powerset, if R ⊆ β then (-1 : ℤ) ^ R.card else 0 := Finset.sum_comm
    _ = ∑ β ∈ B, ∑ R ∈ (U ∩ β).powerset, (-1 : ℤ) ^ R.card :=
        Finset.sum_congr rfl fun β _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext R; simp [Finset.subset_inter_iff]) fun _ _ ↦ rfl
    _ = ∑ β ∈ B, if U ∩ β = ∅ then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_powerset_neg_one_pow_card
    _ = ((B.filter (Disjoint U ·)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp_rw [← Finset.disjoint_iff_inter_eq_empty]
        exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp

private lemma card_filter_subset_eq_sum_powerset_disjoint {ι : Type*} [DecidableEq ι]
    (B : Finset (Finset ι)) (T : Finset ι) :
    ((B.filter (T ⊆ ·)).card : ℤ) =
      ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card * ((B.filter (Disjoint S ·)).card : ℤ) := by
  symm
  calc ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card * ((B.filter (Disjoint S ·)).card : ℤ)
      = ∑ S ∈ T.powerset, ∑ β ∈ B, if Disjoint S β then (-1 : ℤ) ^ S.card else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
    _ = ∑ β ∈ B, ∑ S ∈ T.powerset, if Disjoint S β then (-1 : ℤ) ^ S.card else 0 :=
        Finset.sum_comm
    _ = ∑ β ∈ B, ∑ S ∈ (T \ β).powerset, (-1 : ℤ) ^ S.card :=
        Finset.sum_congr rfl fun β _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by
            ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
              disjoint_comm]) fun _ _ ↦ rfl
    _ = ∑ β ∈ B, if T \ β = ∅ then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_powerset_neg_one_pow_card
    _ = ((B.filter (T ⊆ ·)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp_rw [Finset.sdiff_eq_empty_iff_subset]
        exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp

private lemma isTDesign_of_card_filter_disjoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Finset ι)} (hB : B.Nonempty) {t w : ℕ} (htw : t ≤ w)
    (hw_hi : w ≤ Fintype.card ι - t) (hw : ∀ β ∈ B, β.card = w)
    (hdisj : ∀ T₁ T₂ : Finset ι, T₁.card = t → T₂.card = t →
      (B.filter (Disjoint T₁ ·)).card = (B.filter (Disjoint T₂ ·)).card) :
    B.IsTDesign t (Fintype.card ι) w (B.card * w.choose t / (Fintype.card ι).choose t) := by
  let Bc : Finset (Finset ι) := B.image (·ᶜ)
  have hBc_ne : Bc.Nonempty := hB.image _
  have hBc_card : ∀ γ ∈ Bc, γ.card = Fintype.card ι - w := by
    rintro γ hγ; obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ; rw [Finset.card_compl, hw β hβ]
  have hBc_filter : ∀ S : Finset ι,
      (Bc.filter (S ⊆ ·)).card = (B.filter (Disjoint S ·)).card := fun S ↦ by
    refine Finset.card_bij (fun γ _ ↦ γᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_
    · intro γ hγ; rw [Finset.mem_filter, Finset.mem_image] at hγ
      rcases hγ with ⟨⟨β, hβ, rfl⟩, hsub⟩; rw [compl_compl]
      exact Finset.mem_filter.mpr ⟨hβ, Finset.subset_compl_iff_disjoint_right.mp hsub⟩
    · intro β hβ; rw [Finset.mem_filter] at hβ
      exact ⟨βᶜ, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hβ.1, Finset.subset_compl_iff_disjoint_right.mpr hβ.2⟩,
        compl_compl β⟩
  have ht_compl : t ≤ Fintype.card ι - w := by omega
  have hBc_design := Finset.isTDesign_of_card_filter_subset_eq rfl hBc_ne ht_compl hBc_card
    (fun T₁ T₂ hT₁ hT₂ ↦ by rw [hBc_filter, hBc_filter, hdisj T₁ T₂ hT₁ hT₂])
  have hsub_disj : ∀ S₁ S₂ : Finset ι, S₁.card ≤ t → S₁.card = S₂.card →
      (B.filter (Disjoint S₁ ·)).card = (B.filter (Disjoint S₂ ·)).card := by
    intro S₁ S₂ hS₁ hS₁₂
    have h1 := hBc_design.card_filter_subset_mul_choose_card_eq hS₁
    have h2 := hBc_design.card_filter_subset_mul_choose_card_eq (hS₁₂ ▸ hS₁)
    rw [hBc_filter] at h1; rw [hBc_filter, ← hS₁₂] at h2
    exact Nat.mul_right_cancel (Nat.choose_pos (by omega)) (h1.trans h2.symm)
  refine Finset.isTDesign_of_card_filter_subset_eq rfl hB htw hw fun T₁ T₂ hT₁ hT₂ ↦ ?_
  suffices h : ((B.filter (T₁ ⊆ ·)).card : ℤ) = ((B.filter (T₂ ⊆ ·)).card : ℤ) by exact_mod_cast h
  let g : ℕ → ℤ := fun k ↦
    if h : ∃ S : Finset ι, S.card = k then ((B.filter (Disjoint h.choose ·)).card : ℤ) else 0
  have hsum_T : ∀ T : Finset ι, T.card = t →
      ((B.filter (T ⊆ ·)).card : ℤ) =
        ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℤ) * (-1 : ℤ) ^ k * g k := by
    intro T hT; rw [card_filter_subset_eq_sum_powerset_disjoint]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (t + 1))
      (fun S hS ↦ Finset.mem_range_succ_iff.mpr
        (hT ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ t := Finset.mem_range_succ_iff.mp hk
    have hsum_k : ∑ S ∈ T.powerset with S.card = k,
        (-1 : ℤ) ^ S.card * ((B.filter (Disjoint S ·)).card : ℤ) =
        ∑ _S ∈ T.powersetCard k, (-1 : ℤ) ^ k * g k := by
      rw [← Finset.powersetCard_eq_filter]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨_, hSk⟩ := Finset.mem_powersetCard.mp hS
      have hex : ∃ S' : Finset ι, S'.card = k := ⟨S, hSk⟩
      have hg : g k = ((B.filter (Disjoint hex.choose ·)).card : ℤ) := by
        dsimp [g]; split_ifs; rfl
      rw [hSk, hg, hsub_disj S hex.choose (hSk ▸ hk_le) (hSk.trans hex.choose_spec.symm)]
    rw [hsum_k, Finset.sum_const, Finset.card_powersetCard, hT, nsmul_eq_mul]; ring
  rw [hsum_T T₁ hT₁, hsum_T T₂ hT₂]

/-- **Assmus–Mattson Theorem (primal code)**: let `C` be a linear code over a finite field `F` of
minimum distance at least `d` and dual minimum distance at least `d'`. Suppose `t < d'` and the
nonzero weights of `C` not exceeding `Fintype.card ι - t` lie in `W` with `W.card ≤ d' - t`. Then
for every weight `w` of `C` with `t ≤ w ≤ Fintype.card ι - t` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`, `supportDesign C w` is a `t`-design. -/
theorem assmusMattson_isTDesign {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {t d d' w : ℕ} {W : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t) (hw_lo : t ≤ w) (hw_hi : w ≤ Fintype.card ι - t)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign t (Fintype.card ι) w
      ((supportDesign C w).card * w.choose t / (Fintype.card ι).choose t) := by
  have hB : (supportDesign C w).Nonempty := supportDesign_nonempty_iff.mpr hw_ne
  have hw_card : ∀ β ∈ supportDesign C w, β.card = w := fun _ hβ ↦ card_of_mem_supportDesign hβ
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · refine Finset.isTDesign_of_card_filter_subset_eq rfl hB hw_lo hw_card fun T₁ T₂ hT₁ hT₂ ↦ ?_
    rw [Finset.card_eq_zero.mp hT₁, Finset.card_eq_zero.mp hT₂]
  · have hw0 : 0 < w := lt_of_lt_of_le ht_pos hw_lo
    have hq_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    refine isTDesign_of_card_filter_disjoint_eq hB hw_lo hw_hi hw_card fun T₁ T₂ hT₁ hT₂ ↦ ?_
    have h1 := card_sub_one_mul_card_filter_disjoint_supportDesign hd hw0 hw_bound T₁
    have h2 := card_sub_one_mul_card_filter_disjoint_supportDesign hd hw0 hw_bound T₂
    have hwd := weightDistribution_shorten_compl_eq C hd' ht hW_pos hW_cover hW_card hT₁ hT₂ w
    exact Nat.mul_left_cancel hq_pos (h1.trans (hwd.trans h2.symm))

/-- Full-weight case of the Assmus–Mattson theorem: if `C` contains a codeword of weight
`Fintype.card ι`, its full-weight support design `{Finset.univ}` is a `t`-design for all
`t ≤ Fintype.card ι`. -/
theorem assmusMattson_isTDesign_card {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {t : ℕ} (ht : t ≤ Fintype.card ι)
    (hne : (C : Set (ι → F)).weightDistribution (Fintype.card ι) ≠ 0) :
    (supportDesign C (Fintype.card ι)).IsTDesign t (Fintype.card ι) (Fintype.card ι) 1 := by
  rw [supportDesign_eq_singleton_univ hne]
  have hcard1 : ({Finset.univ} : Finset (Finset ι)).card *
      (Fintype.card ι).choose t / (Fintype.card ι).choose t = 1 := by
    rw [Finset.card_singleton, one_mul, Nat.div_self (Nat.choose_pos ht)]
  rw [← hcard1]
  refine Finset.isTDesign_of_card_filter_subset_eq rfl
    (Finset.singleton_nonempty (Finset.univ : Finset ι)) ht
    (fun β hβ ↦ by rw [Finset.mem_singleton.mp hβ, Finset.card_univ])
    fun _ _ _ _ ↦ by simp only [Finset.filter_singleton, Finset.subset_univ, ↓reduceIte]

private lemma sum_powersetCard_filter_inter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Finset ι)} {t u l : ℕ} (hB : B.IsTDesign t (Fintype.card ι) u l)
    {T : Finset ι} (hT : T.card = t) (s : ℕ) :
    ∑ S ∈ T.powersetCard s, ((B.filter fun β ↦ β ∩ T = S).card : ℤ) =
      ((t.choose s : ℕ) : ℤ) *
        ∑ R ∈ Finset.range (t - s + 1), (-1 : ℤ) ^ R * (((t - s).choose R : ℕ) : ℤ) *
          ((l * (Fintype.card ι - (s + R)).choose (t - (s + R)) /
            (u - (s + R)).choose (t - (s + R)) : ℕ) : ℤ) := by
  have hinter : ∀ S ∈ T.powersetCard s, ((B.filter fun β ↦ β ∩ T = S).card : ℤ) =
      ∑ R ∈ Finset.range (t - s + 1), (-1 : ℤ) ^ R * (((t - s).choose R : ℕ) : ℤ) *
        ((l * (Fintype.card ι - (s + R)).choose (t - (s + R)) /
          (u - (s + R)).choose (t - (s + R)) : ℕ) : ℤ) := by
    intro S hS; obtain ⟨hST, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hfilter_eq : B.filter (fun β ↦ β ∩ T = S) =
        (B.filter (S ⊆ ·)).filter (Disjoint (T \ S) ·) := by
      ext β; simp only [Finset.mem_filter, Finset.disjoint_left, Finset.mem_sdiff]
      refine ⟨?_, fun ⟨⟨hβ, hSβ⟩, hdisj⟩ ↦ ⟨hβ, Finset.Subset.antisymm (fun x hx ↦ ?_)
        (Finset.subset_inter hSβ hST)⟩⟩
      · rintro ⟨hβ, rfl⟩
        exact ⟨⟨hβ, Finset.inter_subset_left⟩, fun x ⟨hxT, hxS⟩ hxβ ↦
          hxS (Finset.mem_inter.mpr ⟨hxβ, hxT⟩)⟩
      · rcases Finset.mem_inter.mp hx with ⟨hxβ, hxT⟩
        by_contra hxS; exact hdisj ⟨hxT, hxS⟩ hxβ
    rw [hfilter_eq, card_filter_disjoint_eq_sum_powerset_subset]
    have hts_card : (T \ S).card = t - s := by
      rw [Finset.card_sdiff_of_subset hST, hT, hScard]
    have hterm : ∀ R ∈ (T \ S).powerset,
        (-1 : ℤ) ^ R.card * (((B.filter (S ⊆ ·)).filter (R ⊆ ·)).card : ℤ) =
          (-1 : ℤ) ^ R.card * ((l * (Fintype.card ι - (s + R.card)).choose (t - (s + R.card)) /
            (u - (s + R.card)).choose (t - (s + R.card)) : ℕ) : ℤ) := by
      intro R hR
      have hRS : Disjoint S R :=
        Disjoint.mono_right (Finset.mem_powerset.mp hR) disjoint_sdiff_self_right
      have hcard_le : (S ∪ R).card ≤ t := hT ▸ Finset.card_le_card (Finset.union_subset hST
        ((Finset.mem_powerset.mp hR).trans Finset.sdiff_subset))
      have hfilter_union : (B.filter (S ⊆ ·)).filter (R ⊆ ·) = B.filter (S ∪ R ⊆ ·) := by
        ext β; simp only [Finset.mem_filter, Finset.union_subset_iff]; tauto
      rw [hfilter_union]
      have hmul := hB.card_filter_subset_mul_choose_card_eq hcard_le
      rw [Finset.card_union_of_disjoint hRS, hScard] at hmul
      have htu : t ≤ u := (hB.le_of_isTDesign (hB.card_ground ▸ hT ▸ Finset.card_le_univ T)).1
      rw [← hmul, Nat.mul_div_cancel _ (Nat.choose_pos (by omega))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (t - s + 1)) (fun R hR ↦ Finset.mem_range_succ_iff.mpr
        (hts_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hR)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_j : ∑ R ∈ (T \ S).powerset with R.card = j,
        (-1 : ℤ) ^ R.card * ((l * (Fintype.card ι - (s + R.card)).choose (t - (s + R.card)) /
          (u - (s + R.card)).choose (t - (s + R.card)) : ℕ) : ℤ) =
        ∑ _R ∈ (T \ S).powersetCard j,
          (-1 : ℤ) ^ j * ((l * (Fintype.card ι - (s + j)).choose (t - (s + j)) /
            (u - (s + j)).choose (t - (s + j)) : ℕ) : ℤ) := by
      rw [← Finset.powersetCard_eq_filter]
      exact Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_powersetCard.mp hR).2]
    rw [hsum_j, Finset.sum_const, Finset.card_powersetCard, hts_card, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hinter, Finset.sum_const, Finset.card_powersetCard, hT, nsmul_eq_mul]

private lemma exists_equiv_puncture_compl {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] (D : LinearCode F ι) {t d_D : ℕ}
    (hd_D : ∀ y ∈ D, y ≠ 0 → d_D ≤ hammingNorm y) (ht : t < d_D) {T : Finset ι}
    (hT : T.card = t) :
    ∃ e : D ≃ puncture D (T : Set ι)ᶜ,
      (∀ y, (e y).1 = fun j ↦ y.1 j.1) ∧
      (∀ y, hammingNorm y.1 = (wordSupport y.1 ∩ T).card + hammingNorm (e y).1) := by
  let f : D → puncture D (T : Set ι)ᶜ :=
    fun y ↦ ⟨fun j ↦ y.1 j.1, TauCeti.mem_puncture.mpr ⟨y.1, y.2, fun _ ↦ rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ heq ↦ Subtype.ext (sub_eq_zero.mp ?_), ?_⟩
    · by_contra hsub0
      have hsupp_sub : wordSupport (y₁.1 - y₂.1) ⊆ T := fun i hi ↦ by
        by_contra hiT
        have h0 : (f y₁).1 ⟨i, by simpa using hiT⟩ - (f y₂).1 ⟨i, by simpa using hiT⟩ = 0 :=
          sub_eq_zero.mpr (congrFun (congrArg Subtype.val heq) _)
        exact mem_wordSupport.mp hi h0
      have hnorm_le : hammingNorm (y₁.1 - y₂.1) ≤ t :=
        (card_wordSupport _).symm.trans_le ((Finset.card_le_card hsupp_sub).trans_eq hT)
      have := hd_D (y₁.1 - y₂.1) (D.sub_mem y₁.2 y₂.2) hsub0; omega
    · rintro ⟨z, hz⟩; obtain ⟨y, hyD, hyz⟩ := TauCeti.mem_puncture.mp hz
      exact ⟨⟨y, hyD⟩, Subtype.ext (funext hyz)⟩
  refine ⟨Equiv.ofBijective f hbij, fun _ ↦ rfl, fun y ↦ ?_⟩
  have hunion : wordSupport y.1 = wordSupport y.1 ∩ T ∪
      (wordSupport (f y).1).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, mem_wordSupport, Finset.mem_map,
      Function.Embedding.coeFn_mk, Subtype.exists, Set.mem_compl_iff, Finset.mem_coe,
      exists_and_right, exists_eq_right, f]; tauto
  have hdisj : Disjoint (wordSupport y.1 ∩ T)
      ((wordSupport (f y).1).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]; intro i hi hmap
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmap
    have hjT : j.1 ∉ T := j.2; exact hjT (Finset.mem_inter.mp hi).2
  calc hammingNorm y.1 = (wordSupport y.1).card := (card_wordSupport y.1).symm
    _ = (wordSupport y.1 ∩ T ∪
          (wordSupport (f y).1).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        congrArg Finset.card hunion
    _ = (wordSupport y.1 ∩ T).card + hammingNorm (f y).1 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, card_wordSupport]

private lemma sum_range_add_one_split (g : ℕ → ℤ) {w n : ℕ} (hw : w ≤ n)
    (htail : ∀ k, g (w + (k + 1)) = 0) :
    ∑ u ∈ Finset.range (n + 1), g u = g w + ∑ u ∈ Finset.range w, g u := by
  have hdecomp : n + 1 = w + (n - w + 1) := by omega
  rw [hdecomp, Finset.sum_range_add, Finset.sum_range_succ', add_zero, add_comm]
  simp [htail]

private lemma isTDesign_of_weightDistribution_puncture_compl_eq {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] (D : LinearCode F ι)
    {t d_D w : ℕ} (hd_D : ∀ y ∈ D, y ≠ 0 → d_D ≤ hammingNorm y) (ht : t < d_D)
    (hpunc : ∀ T₁ T₂ : Finset ι, T₁.card = t → T₂.card = t → ∀ u : ℕ,
      (puncture D (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution u =
        (puncture D (T₂ : Set ι)ᶜ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution u)
    (hw_lo : t ≤ w) (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d_D)
    (hw_ne : (D : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign D w).IsTDesign t (Fintype.card ι) w
      ((supportDesign D w).card * w.choose t / (Fintype.card ι).choose t) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hB : (supportDesign D w).Nonempty := supportDesign_nonempty_iff.mpr hw_ne
    have hw_card : ∀ β ∈ supportDesign D w, β.card = w := fun _ hβ ↦ card_of_mem_supportDesign hβ
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine Finset.isTDesign_of_card_filter_subset_eq rfl hB hw_lo hw_card fun T₁ T₂ hT₁ hT₂ ↦ ?_
      rw [Finset.card_eq_zero.mp hT₁, Finset.card_eq_zero.mp hT₂]
    · have hw0 : 0 < w := lt_of_lt_of_le ht_pos hw_lo
      obtain ⟨y₀, hy₀D, hy₀w⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hw_ne
      have hd_le_w : d_D ≤ w := hy₀w ▸ hd_D y₀ hy₀D (hammingNorm_pos_iff.mp (hy₀w ▸ hw0))
      have hq_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      let f : ℕ → ℤ := fun u ↦
        if _hu : w ≤ u + t ∧ t ≤ u ∧ u < w ∧ (D : Set (ι → F)).weightDistribution u ≠ 0 then
          let l_u := (supportDesign D u).card * u.choose t / (Fintype.card ι).choose t
          let s := u + t - w
          ((Fintype.card F - 1 : ℕ) : ℤ) * ((t.choose s : ℕ) : ℤ) *
            ∑ R ∈ Finset.range (t - s + 1), (-1 : ℤ) ^ R * (((t - s).choose R : ℕ) : ℤ) *
              ((l_u * (Fintype.card ι - (s + R)).choose (t - (s + R)) /
                (u - (s + R)).choose (t - (s + R)) : ℕ) : ℤ)
        else 0
      have hcount_T : ∀ T : Finset ι, T.card = t →
          (((supportDesign D w).filter (T ⊆ ·)).card : ℤ) * ((Fintype.card F - 1 : ℕ) : ℤ) =
            ((puncture D (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution
              (w - t) : ℤ) - ∑ u ∈ Finset.range w, f u := by
        intro T hT; classical
        let _instD : Fintype D := Fintype.ofFinite D
        obtain ⟨e, -, hnorm_split⟩ := exists_equiv_puncture_compl D hd_D ht hT
        have hpunc_sum :
            ((puncture D (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution
              (w - t) : ℤ) =
              ∑ y : D, if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0 := by
          rw [Set.weightDistribution_def, Nat.card_eq_fintype_card]
          have hcard : Fintype.card {z : ↥(T : Set ι)ᶜ → F //
              z ∈ (puncture D (T : Set ι)ᶜ : Set _) ∧ hammingNorm z = w - t} =
              (Finset.univ.filter fun z : puncture D (T : Set ι)ᶜ ↦
                hammingNorm z.1 = w - t).card := by
            rw [← Fintype.card_subtype]
            exact Fintype.card_congr
              ⟨fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun z ↦ ⟨z.1.1, z.1.2, z.2⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [hcard, Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact (e.sum_comp (fun z : puncture D (T : Set ι)ᶜ ↦
            if hammingNorm z.1 = w - t then (1 : ℤ) else 0)).symm
        have hsplit_w :
            (∑ y : D, if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) =
              (∑ y : D with hammingNorm y.1 = w,
                if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) +
              ∑ u ∈ Finset.range w,
                ∑ y : D with hammingNorm y.1 = u,
                  if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : D ↦ hammingNorm y.1)
            (t := Finset.range (Fintype.card ι + 1))
            fun y _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
          refine sum_range_add_one_split _ (hy₀w ▸ hammingNorm_le_card_fintype) fun k ↦ ?_
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          rw [Finset.mem_filter] at hy; have hns := hnorm_split y
          have hinter_le : (wordSupport y.1 ∩ T).card ≤ t :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq hT
          exact ite_eq_right (fun h ↦ by omega)
        have hw_term :
            (∑ y : D with hammingNorm y.1 = w,
              if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) =
              (((supportDesign D w).filter (T ⊆ ·)).card : ℤ) *
                ((Fintype.card F - 1 : ℕ) : ℤ) := by
          rw [← sum_filter_wordSupport_eq D hd_D hw0 hw_bound (T ⊆ ·)]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Finset.mem_filter] at hy; have hns := hnorm_split y
          have hinter_le : (wordSupport y.1 ∩ T).card ≤ t :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq hT
          have hiff : hammingNorm (e y).1 = w - t ↔ T ⊆ wordSupport y.1 := by
            have h1 : hammingNorm (e y).1 = w - t ↔ (wordSupport y.1 ∩ T).card = t := by omega
            rw [h1]
            exact ⟨fun hcard ↦ (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (hT ▸ hcard.ge)) ▸ Finset.inter_subset_left,
              fun hsub ↦ by rw [Finset.inter_eq_right.mpr hsub, hT]⟩
          simp [hiff]
        have hu_term : ∀ u ∈ Finset.range w,
            (∑ y : D with hammingNorm y.1 = u,
              if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) = f u := by
          intro u hu; rw [Finset.mem_range] at hu
          by_cases hcond : w ≤ u + t ∧ t ≤ u ∧ u < w ∧ (D : Set (ι → F)).weightDistribution u ≠ 0
          · rcases hcond with ⟨hwut, htu, huw, hu_ne⟩
            have hu_pos : 0 < u := lt_of_lt_of_le ht_pos htu
            have hu_bound : (Fintype.card F - 2) * u < (Fintype.card F - 1) * d_D :=
              (Nat.mul_le_mul_left _ huw.le).trans_lt hw_bound
            have hBu := ih u huw htu hu_bound hu_ne
            let s : ℕ := u + t - w
            have hf_eq : f u = ((Fintype.card F - 1 : ℕ) : ℤ) * ((t.choose s : ℕ) : ℤ) *
                ∑ R ∈ Finset.range (t - s + 1), (-1 : ℤ) ^ R * (((t - s).choose R : ℕ) : ℤ) *
                  (((supportDesign D u).card * u.choose t / (Fintype.card ι).choose t *
                    (Fintype.card ι - (s + R)).choose (t - (s + R)) /
                    (u - (s + R)).choose (t - (s + R)) : ℕ) : ℤ) := by
              dsimp [f]; split_ifs with h
              · rfl
              · exact absurd ⟨hwut, htu, huw, hu_ne⟩ h
            rw [hf_eq]
            have hiff_u : ∀ y : D, hammingNorm y.1 = u →
                (hammingNorm (e y).1 = w - t ↔ wordSupport y.1 ∩ T ∈ T.powersetCard s) := by
              intro y hyu; have hns := hnorm_split y; rw [hyu] at hns
              have hinter_le : (wordSupport y.1 ∩ T).card ≤ t :=
                (Finset.card_le_card Finset.inter_subset_right).trans_eq hT
              rw [Finset.mem_powersetCard, and_iff_right Finset.inter_subset_right]; omega
            have hsum_s :
                (∑ y : D with hammingNorm y.1 = u,
                  if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) =
                  ∑ S ∈ T.powersetCard s,
                    (((supportDesign D u).filter (· ∩ T = S)).card : ℤ) *
                      ((Fintype.card F - 1 : ℕ) : ℤ) := by
              have h1 :
                  (∑ y : D with hammingNorm y.1 = u,
                    if hammingNorm (e y).1 = w - t then (1 : ℤ) else 0) =
                    ∑ y : D with hammingNorm y.1 = u,
                      ∑ S ∈ T.powersetCard s, if wordSupport y.1 ∩ T = S then (1 : ℤ) else 0 := by
                refine Finset.sum_congr rfl fun y hy ↦ ?_
                simp only [hiff_u y (Finset.mem_filter.mp hy).2]
                by_cases hmem : wordSupport y.1 ∩ T ∈ T.powersetCard s
                · simp only [hmem, ↓reduceIte]
                  rw [Finset.sum_eq_single (wordSupport y.1 ∩ T)]
                  · simp
                  · intro S _ hne; exact ite_eq_right (fun h ↦ hne h.symm)
                  · intro hnm; exact absurd hmem hnm
                · simp only [hmem, ↓reduceIte]
                  exact (Finset.sum_eq_zero fun S hS ↦
                    ite_eq_right (fun heq : wordSupport y.1 ∩ T = S ↦ hmem (heq ▸ hS))).symm
              rw [h1, Finset.sum_comm]
              exact Finset.sum_congr rfl fun S _ ↦
                sum_filter_wordSupport_eq D hd_D hu_pos hu_bound (· ∩ T = S)
            rw [hsum_s, ← Finset.sum_mul, sum_powersetCard_filter_inter_eq hBu hT s]; ring
          · have hf_eq : f u = 0 := by
              dsimp [f]; split_ifs with h
              · exact absurd h hcond
              · rfl
            rw [hf_eq]
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            rw [Finset.mem_filter] at hy
            by_cases hwut : w ≤ u + t
            · have htu : t ≤ u := by
                by_contra hlt; have hlt' : u < t := not_le.mp hlt
                rcases Nat.eq_zero_or_pos u with rfl | hu_pos
                · omega
                · have := hd_D y.1 y.2 (hammingNorm_pos_iff.mp (hy.2 ▸ hu_pos)); omega
              have hu_ne : (D : Set (ι → F)).weightDistribution u ≠ 0 :=
                (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨y.1, y.2, hy.2⟩
              exact absurd ⟨hwut, htu, hu, hu_ne⟩ hcond
            · have hns := hnorm_split y
              exact ite_eq_right (fun h ↦ by omega)
        rw [hpunc_sum, hsplit_w, hw_term, Finset.sum_congr rfl hu_term]; ring
      refine Finset.isTDesign_of_card_filter_subset_eq rfl hB hw_lo hw_card fun T₁ T₂ hT₁ hT₂ ↦ ?_
      have h1 := hcount_T T₁ hT₁; have h2 := hcount_T T₂ hT₂
      rw [hpunc T₁ T₂ hT₁ hT₂ (w - t)] at h1
      have hq_ne : ((Fintype.card F - 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      exact_mod_cast mul_right_cancel₀ hq_ne (h1.trans h2.symm)

/-- **Assmus–Mattson Theorem (dual code)**: under the hypotheses of `assmusMattson_isTDesign`,
for every weight `w'` of `C.euclideanDual` with `t ≤ w'` and
`(Fintype.card F - 2) * w' < (Fintype.card F - 1) * d'`, `supportDesign C.euclideanDual w'` is a
`t`-design. -/
theorem assmusMattson_euclideanDual_isTDesign {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' w' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t) (hw_lo : t ≤ w')
    (hw_bound : (Fintype.card F - 2) * w' < (Fintype.card F - 1) * d')
    (hw_ne : (C.euclideanDual : Set (ι → F)).weightDistribution w' ≠ 0) :
    (supportDesign C.euclideanDual w').IsTDesign t (Fintype.card ι) w'
      ((supportDesign C.euclideanDual w').card * w'.choose t / (Fintype.card ι).choose t) :=
  isTDesign_of_weightDistribution_puncture_compl_eq C.euclideanDual hd' ht
    (fun _T₁ _T₂ hT₁ hT₂ u ↦
      weightDistribution_puncture_compl_eq C hd' ht hW_pos hW_cover hW_card hT₁ hT₂ u)
    hw_lo hw_bound hw_ne

/-- **Assmus–Mattson Theorem (primal code via dual weights)**: if `t < d` and the nonzero
weights of `C.euclideanDual` not exceeding `Fintype.card ι - t` lie in `W'` with `W'.card ≤ d - t`,
then for every weight `w` of `C` with `t ≤ w` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`, `supportDesign C w` is a `t`-design. -/
theorem assmusMattson_isTDesign_of_dual_weights_le {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d w : ℕ} {W' : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (ht : t < d) (hW'_pos : ∀ u ∈ W', 0 < u)
    (hW'_cover : ∀ y ∈ C.euclideanDual, y ≠ 0 →
      hammingNorm y ≤ Fintype.card ι - t → hammingNorm y ∈ W')
    (hW'_card : W'.card ≤ d - t) (hw_lo : t ≤ w)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign t (Fintype.card ι) w
      ((supportDesign C w).card * w.choose t / (Fintype.card ι).choose t) := by
  have hdual := assmusMattson_euclideanDual_isTDesign C.euclideanDual
    (d' := d) (w' := w) (W := W')
    (fun x hx hx0 ↦ hd x ((Submodule.euclideanDual_euclideanDual C).symm ▸ hx) hx0)
    ht hW'_pos hW'_cover hW'_card hw_lo hw_bound
    (by simpa [Submodule.euclideanDual_euclideanDual] using hw_ne)
  simpa [Submodule.euclideanDual_euclideanDual] using hdual

/-- **Assmus–Mattson `1`-design corollary**: if `C` has dual minimum distance at least `3` and
at most `2` nonzero weights not exceeding `Fintype.card ι - 1`, then `supportDesign C w` is a
`1`-design for every weight `w` with `1 ≤ w ≤ Fintype.card ι - 1` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`. -/
theorem assmusMattson_isOneDesign_of_card_weights_le_two {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {d w : ℕ} {W : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y) (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - 1 → hammingNorm c ∈ W)
    (hW_card : W.card ≤ 2) (hw_lo : 1 ≤ w) (hw_hi : w ≤ Fintype.card ι - 1)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign 1 (Fintype.card ι) w
      ((supportDesign C w).card * w / Fintype.card ι) := by
  have h := assmusMattson_isTDesign C (t := 1) (d := d) (d' := 3) (w := w) (W := W)
    hd hd' (by decide) hW_pos hW_cover (by omega) hw_lo hw_hi hw_bound hw_ne
  simpa using h

/-- **Assmus–Mattson `1`-design corollary for two-weight codes**: if `C` has dual minimum distance
at least `3` and every nonzero codeword of weight at most `Fintype.card ι - 1` has weight `w₁` or
`w₂`, then `supportDesign C w` is a `1`-design for every weight `w` with
`1 ≤ w ≤ Fintype.card ι - 1` and `(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`. -/
theorem assmusMattson_isOneDesign_of_subset_pair {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {d w₁ w₂ w : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y)
    (hcover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - 1 →
      hammingNorm c = w₁ ∨ hammingNorm c = w₂)
    (hw_lo : 1 ≤ w) (hw_hi : w ≤ Fintype.card ι - 1)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign 1 (Fintype.card ι) w
      ((supportDesign C w).card * w / Fintype.card ι) := by
  refine assmusMattson_isOneDesign_of_card_weights_le_two C (W := {w₁, w₂}) hd hd' ?_ ?_
    Finset.card_le_two hw_lo hw_hi hw_bound hw_ne
  · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hw₁
    · exact (Finset.mem_singleton.mp hu') ▸ hw₂
  · intro c hc hc0 hcle; rcases hcover c hc hc0 hcle with h1 | h2
    · exact Finset.mem_insert.mpr (.inl h1)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h2))

/-- Positive `[Nontrivial]` witness: the weight-`2` support design of the binary `[4, 3, 2]_2`
single-parity-check code is a `(4, 2, 1)`-BIBD (`2`-design). -/
theorem isBIBD_supportDesign_singleParityCheckCode_fin_four :
    (supportDesign (singleParityCheckCode (ZMod 2) (Fin 4)) 2).IsBIBD 4 2 1 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 4)
  have hd : ∀ x ∈ C, x ≠ 0 → 2 ≤ hammingNorm x := by
    intro x hx hx0; rw [mem_singleParityCheckCode] at hx; revert x hx hx0; decide
  have hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 4 ≤ hammingNorm y := by
    intro y hy hy0; rw [euclideanDual_singleParityCheckCode, mem_repetitionCode] at hy
    obtain ⟨a, rfl⟩ := hy; have ha0 : a ≠ 0 := fun ha ↦ hy0 (by simp [ha])
    rw [hammingNorm_const, ite_eq_right (fun ha ↦ absurd ha ha0), Fintype.card_fin]
  have hne : (C : Set (Fin 4 → ZMod 2)).weightDistribution 2 ≠ 0 := by
    refine (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨![1, 1, 0, 0], ?_, ?_⟩
    · change ![1, 1, 0, 0] ∈ singleParityCheckCode (ZMod 2) (Fin 4)
      rw [mem_singleParityCheckCode]; decide
    · decide
  have hdes := assmusMattson_isTDesign C (t := 2) (d := 2) (d' := 4) (w := 2) (W := {2})
    hd hd' (by decide) (by simp)
    (fun c hc hc0 hcle ↦ by
      have h2 := hd c hc hc0; rw [Fintype.card_fin] at hcle
      exact Finset.mem_singleton.mpr (by omega))
    (by simp) (by decide) (by rw [Fintype.card_fin]) (by simp) hne
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hcard : (supportDesign C 2).card = 6 := by
    have hmul := hdes.card_mul_choose_eq; rw [Fintype.card_fin, hc2, hc4] at hmul
    have hle : (supportDesign C 2).card ≤ 6 :=
      (Finset.card_le_card fun B hB ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ B, card_of_mem_supportDesign hB⟩).trans (by decide)
    have hpos : 0 < (supportDesign C 2).card :=
      Finset.card_pos.mpr (supportDesign_nonempty_iff.mpr hne)
    have hdiv : 6 ∣ (supportDesign C 2).card := ⟨(supportDesign C 2).card * 1 / 6, by omega⟩
    exact le_antisymm hle (Nat.le_of_dvd hpos hdiv)
  rw [Finset.isBIBD_def]; simpa [C, hcard, hc2, hc4] using hdes

/-- Positive `[Nontrivial]` witness: the weight-`3` support design of the ternary `[4, 2, 3]_3`
tetracode is a `1`-`(4, 3, 3)`-design. -/
theorem isTDesign_supportDesign_tetracode :
    (supportDesign tetracode 3).IsTDesign 1 4 3 3 := by
  have hd : ∀ x ∈ tetracode, x ≠ 0 → 3 ≤ hammingNorm x := fun x hx hx0 ↦
    (hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hx hx0).ge
  have hd' : ∀ y ∈ tetracode.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y := by
    rw [euclideanDual_tetracode]; exact hd
  have hne : (tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 3 ≠ 0 := by
    rw [weightDistribution_tetracode]; decide
  have hdes := assmusMattson_isOneDesign_of_subset_pair tetracode (d := 3) (w₁ := 3) (w₂ := 3)
    (w := 3) (by decide) (by decide) hd hd'
    (fun c hc hc0 _ ↦ .inl (hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hc hc0))
    (by decide) (by rw [Fintype.card_fin]) (by simp) hne
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc3 : Nat.choose 3 1 = 3 := by decide
  have hcard : (supportDesign tetracode 3).card = 4 := by
    have hle : (supportDesign tetracode 3).card ≤ 4 :=
      (Finset.card_le_card fun B hB ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ B, card_of_mem_supportDesign hB⟩).trans (by decide)
    have hmul := hdes.card_mul_choose_eq; rw [Fintype.card_fin, hc1, hc3] at hmul
    have hpos : 0 < (supportDesign tetracode 3).card :=
      Finset.card_pos.mpr (supportDesign_nonempty_iff.mpr hne)
    have hdiv : 4 ∣ (supportDesign tetracode 3).card * 3 :=
      ⟨(supportDesign tetracode 3).card * 3 / 4, by omega⟩
    have hdiv' : 4 ∣ (supportDesign tetracode 3).card :=
      (by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_right hdiv
    exact le_antisymm hle (Nat.le_of_dvd hpos hdiv')
  simpa [hcard] using hdes

/-- Sharpness witness: for the `[4, 2, 2]_2` code spanned by `![1, 1, 0, 0]` and
`![0, 0, 1, 1]` (`d = 2, d' = 2`), the unique nonzero weight `≤ 4 - 2` is `w = 2`
(`W.card = 1 > d' - 2 = 0`), and its weight-`2` support design `{{0, 1}, {2, 3}}` fails to form
a `2`-design. -/
theorem not_isTDesign_supportDesign_sharpness :
    ∃ (C : LinearCode (ZMod 2) (Fin 4)),
      (∀ x ∈ C, x ≠ 0 → 2 ≤ hammingNorm x) ∧
      (∀ y ∈ C.euclideanDual, y ≠ 0 → 2 ≤ hammingNorm y) ∧
      ∀ l : ℕ, ¬ (supportDesign C 2).IsTDesign 2 4 2 l := by
  let C : LinearCode (ZMod 2) (Fin 4) :=
    Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}
  refine ⟨C, ?_, ?_, fun l hl ↦ ?_⟩
  · intro x hx hx0; rw [Submodule.mem_span_pair] at hx; obtain ⟨a, b, rfl⟩ := hx
    revert a b hx0; decide
  · intro y hy hy0; rw [Submodule.mem_euclideanDual] at hy
    have hy' : ∀ x ∈ ({![1, 1, 0, 0], ![0, 0, 1, 1]} : Set (Fin 4 → ZMod 2)), x ⬝ᵥ y = 0 :=
      fun x hx ↦ hy x (Submodule.subset_span hx)
    clear hy; revert y hy' hy0; decide
  · have hmem : ({0, 1} : Finset (Fin 4)) ∈ supportDesign C 2 :=
      mem_supportDesign_iff.mpr ⟨![1, 1, 0, 0],
        Submodule.subset_span (Set.mem_insert _ _), by decide, by decide⟩
    have h01 := hl.card_filter_subset_eq (T := {0, 1}) (by decide)
    have h02 := hl.card_filter_subset_eq (T := {0, 2}) (by decide)
    have hpos : 0 < ((supportDesign C 2).filter ({0, 1} ⊆ ·)).card :=
      Finset.card_pos.mpr ⟨{0, 1}, Finset.mem_filter.mpr ⟨hmem, Finset.Subset.rfl⟩⟩
    have h0 : ((supportDesign C 2).filter ({0, 2} ⊆ ·)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB hsub; obtain ⟨c, hcC, hcwt, rfl⟩ := mem_supportDesign_iff.mp hB
      rw [Submodule.mem_span_pair] at hcC; obtain ⟨a, b, rfl⟩ := hcC
      clear hB h01 h02 hpos hl; revert a b hcwt hsub; decide
    omega

end MainTheorems

end TauCeti.LinearCode
