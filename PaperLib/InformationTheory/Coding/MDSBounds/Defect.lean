module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Singleton Defect, Elementary Length Bounds, and Bush's Bound

This module defines the Singleton defect `singletonDefect` of a linear code and proves, under
standard Lean axioms, the elementary Singleton-defect length bound
`k + δ ≤ n ≤ (δ + 1)(q + 1) + k - 2`, Bush's bound `n ≤ k + 1` for MDS codes with `q ≤ k`, and
the complete classification of binary MDS codes.

## Main declarations

* `InformationTheory.Coding.singletonDefect`, `InformationTheory.Coding.singletonDefect_def`,
  `InformationTheory.Coding.finrank_add_hammingMinDist_add_singletonDefect_eq`,
  `InformationTheory.Coding.singletonDefect_eq_zero_iff`,
  `InformationTheory.Coding.singletonDefect_eq_zero_of_isMDS`,
  `InformationTheory.Coding.singletonDefect_eq_of_isMonomialEquivalent`,
  `InformationTheory.Coding.singletonDefect_shortenAt_le`:
  the Singleton defect $\delta(C) = n - k + 1 - d$ and its monotonicity under shortening.
* `InformationTheory.Coding.card_add_singletonDefect_le`,
  `InformationTheory.Coding.card_le_add_one_mul_add_finrank_sub_two`,
  `InformationTheory.Coding.card_le_add_one_mul_add_finrank_sub_two_of_singletonDefect_le`,
  `InformationTheory.Coding.card_le_card_field_add_one_of_isMDS_of_finrank_eq_two`:
  the Singleton-defect length bound and its `k = 2` MDS specialization.
* `InformationTheory.Coding.card_le_finrank_add_one_of_isMDS_of_card_le`,
  `InformationTheory.Coding.binary_mds_cases`:
  Bush's bound and the binary MDS classification.
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

open TauCeti

/-! ### Singleton defect -/

section SingletonDefect

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- The **Singleton defect** of a linear code `C ≤ ι → F`:
`δ(C) = Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist`.
By the linear Singleton bound, nonzero codes satisfy `δ(C) ≥ 0` with `δ(C) = 0` iff `IsMDS C`. -/
noncomputable def singletonDefect (C : LinearCode F ι) : ℕ :=
  Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist

/-- Definitional formula for `singletonDefect`. -/
theorem singletonDefect_def (C : LinearCode F ι) :
    singletonDefect C =
      Fintype.card ι - Module.finrank F C + 1 - (C : Set (ι → F)).hammingMinDist := (rfl)

/-- For a nonzero linear code `C`, its dimension, minimum Hamming distance, and Singleton defect
sum to `Fintype.card ι + 1`. -/
theorem finrank_add_hammingMinDist_add_singletonDefect_eq
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist + singletonDefect C =
      Fintype.card ι + 1 := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  rw [singletonDefect_def]
  omega

/-- A nonzero linear code is MDS if and only if its Singleton defect is zero. -/
@[simp, grind =]
theorem singletonDefect_eq_zero_iff {C : LinearCode F ι} (hC : C ≠ ⊥) :
    singletonDefect C = 0 ↔ IsMDS C := by
  rw [isMDS_iff_of_ne_bot hC]
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  omega

/-- Every MDS code has Singleton defect zero. -/
theorem singletonDefect_eq_zero_of_isMDS {C : LinearCode F ι} (hC : IsMDS C) :
    singletonDefect C = 0 :=
  (singletonDefect_eq_zero_iff hC.ne_bot).mpr hC

/-- The zero code has Singleton defect `Fintype.card ι + 1`. -/
@[simp]
theorem singletonDefect_bot :
    singletonDefect (⊥ : LinearCode F ι) = Fintype.card ι + 1 := by
  rw [singletonDefect_def, finrank_bot, Submodule.bot_coe, Set.hammingMinDist_singleton]
  omega

/-- Monomial equivalence preserves the Singleton defect. -/
theorem singletonDefect_eq_of_isMonomialEquivalent {κ : Type*} [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    singletonDefect C = singletonDefect D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  rw [singletonDefect_def, singletonDefect_def, hcard, h.finrank_eq, h.hammingMinDist_eq]

/-- Reindexing coordinates preserves the Singleton defect. -/
@[simp]
theorem singletonDefect_reindex {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    singletonDefect (reindex C e) = singletonDefect C :=
  singletonDefect_eq_of_isMonomialEquivalent
    (isPermutationEquivalent_reindex C e).isMonomialEquivalent

/-- Shortening at one coordinate cannot increase the Singleton defect when the shortened code is
nonzero. -/
theorem singletonDefect_shortenAt_le [DecidableEq ι] {C : LinearCode F ι} {i₀ : ι}
    (hS : shortenAt C i₀ ≠ ⊥) :
    singletonDefect (shortenAt C i₀) ≤ singletonDefect C := by
  have hC : C ≠ ⊥ := by
    intro h
    apply hS
    rw [h, shortenAt_def, shorten_bot]
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  have hsum' := finrank_add_hammingMinDist_add_singletonDefect_eq hS
  have hd : (C : Set (ι → F)).hammingMinDist ≤
      (shortenAt C i₀ : Set (({i₀}ᶜ : Set ι) → F)).hammingMinDist :=
    hammingMinDist_le_hammingMinDist_shortenAt C i₀ hS
  have hk : Module.finrank F C ≤ Module.finrank F (shortenAt C i₀) + 1 := by
    by_cases hex : ∃ x ∈ C, x i₀ ≠ 0
    · exact (finrank_shortenAt_add_one_of_exists_ne_zero C hex).ge
    · push Not at hex
      rw [finrank_shortenAt_of_forall_eq_zero C hex]
      exact Nat.le_succ _
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) + 1 = Fintype.card ι := by
    rw [Fintype.card_compl_set, Fintype.card_unique (α := ({i₀} : Set ι)),
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩)]
  omega

end SingletonDefect

/-! ### Singleton-defect length bound -/

section DefectLengthBound

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Lower bound in the Singleton-defect length theorem: any code of dimension at least `2`
satisfies `Module.finrank F C + singletonDefect C ≤ Fintype.card ι`. -/
theorem card_add_singletonDefect_le {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) :
    Module.finrank F C + singletonDefect C ≤ Fintype.card ι := by
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  have hnt : (C : Set (ι → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC)
  have hd : 0 < (C : Set (ι → F)).hammingMinDist := Set.hammingMinDist_pos_iff.mpr hnt
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  omega

private lemma card_le_add_one_mul_of_finrank_eq_two [Fintype F]
    {C : LinearCode F ι} (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ (singletonDefect C + 1) * (Fintype.card F + 1) := by
  classical
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hk
    omega
  have hsum := finrank_add_hammingMinDist_add_singletonDefect_eq hC
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  let e : Fin 2 ≃ Fin (Module.finrank F C) := finCongr hk.symm
  let G2 : Matrix (Fin 2) ι F := G.submatrix e id
  have hG2 : C.IsGeneratorMatrix G2 := by
    rw [LinearCode.isGeneratorMatrix_def] at hG ⊢
    ext x
    rw [Matrix.mem_generatedBy_iff, ← hG, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, ?_⟩
      ext i
      simp only [G2, Matrix.vecMul_apply, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, ?_⟩
      ext i
      simp only [G2, Matrix.vecMul_apply, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
  have hli2 : LinearIndependent F G2.row := hli.comp e e.injective
  have henc : Function.Injective (fun a : Fin 2 → F ↦ a ᵥ* G2) := by
    intro a b hab
    have hmap : (hG2.encodingEquiv hli2) a = (hG2.encodingEquiv hli2) b := by
      apply Subtype.ext
      simpa only [LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply] using hab
    exact (hG2.encodingEquiv hli2).injective hmap
  have horth_card : ∀ a : Fin 2 → F, a ≠ 0 →
      (Finset.univ.filter fun i : ι ↦ a ⬝ᵥ G2.col i = 0).card ≤ singletonDefect C + 1 := by
    intro a ha
    let x : ι → F := a ᵥ* G2
    have hxC : x ∈ C := (LinearCode.isGeneratorMatrix_iff_forall.mp hG2).2 a
    have hx0 : x ≠ 0 := by
      intro h0
      apply ha
      apply henc
      simpa only [x, Matrix.zero_vecMul] using h0
    have hd_le : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ a ⬝ᵥ G2.col i = 0)
    have hwt : (Finset.univ.filter fun i : ι ↦ ¬ a ⬝ᵥ G2.col i = 0).card = hammingNorm x := by
      rw [hammingNorm]
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      simp [x, Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
    rw [Finset.card_univ, hwt] at hpart
    omega
  let aInf : Fin 2 → F := ![1, 0]
  let aSlope : F → Fin 2 → F := fun b ↦ ![-b, 1]
  have haInf_ne : aInf ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have haSlope_ne : ∀ b : F, aSlope b ≠ 0 := fun b h ↦ one_ne_zero (congrFun h 1)
  have hcov : (Finset.univ : Finset ι) ⊆
      (Finset.univ.filter fun i : ι ↦ aInf ⬝ᵥ G2.col i = 0) ∪
        Finset.univ.biUnion (fun b : F ↦ Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0)
      := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    by_cases h0 : G2.col i 0 = 0
    · left
      refine ⟨Finset.mem_univ i, ?_⟩
      simpa [aInf, dotProduct, Fin.sum_univ_two, Matrix.col_apply] using h0
    · right
      refine ⟨G2.col i 1 * (G2.col i 0)⁻¹, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, ?_⟩⟩
      simp only [aSlope, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_mul, one_mul]
      rw [mul_assoc, inv_mul_cancel₀ h0, mul_one, neg_add_cancel]
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.filter fun i : ι ↦ aInf ⬝ᵥ G2.col i = 0).card +
          (Finset.univ.biUnion fun b : F ↦
            Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0).card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    _ ≤ (singletonDefect C + 1) +
          ∑ b : F, (Finset.univ.filter fun i : ι ↦ aSlope b ⬝ᵥ G2.col i = 0).card :=
        Nat.add_le_add (horth_card aInf haInf_ne) Finset.card_biUnion_le
    _ ≤ (singletonDefect C + 1) + ∑ _b : F, (singletonDefect C + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun b _ ↦ horth_card (aSlope b) (haSlope_ne b)) _
    _ = (singletonDefect C + 1) * (Fintype.card F + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

/-- **Singleton-defect length bound**: over a finite field `F`, any linear code `C ≤ ι → F` of
dimension `k ≥ 2` satisfies
`Fintype.card ι ≤ (singletonDefect C + 1) * (Fintype.card F + 1) + k - 2`. -/
theorem card_le_add_one_mul_add_finrank_sub_two [Fintype F]
    {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) :
    Fintype.card ι ≤
      (singletonDefect C + 1) * (Fintype.card F + 1) + Module.finrank F C - 2 := by
  suffices h : ∀ k : ℕ, 2 ≤ k →
      ∀ {κ : Type _} [Fintype κ] (D : LinearCode F κ), Module.finrank F D = k →
        Fintype.card κ ≤ (singletonDefect D + 1) * (Fintype.card F + 1) + k - 2 from
    h (Module.finrank F C) hdim C rfl
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro κ _ D hDk
    by_cases hk2 : k + 1 = 2
    · rw [hk2]
      have h2 := card_le_add_one_mul_of_finrank_eq_two (hDk.trans hk2)
      omega
    · have hk_ge : 2 ≤ k := by omega
      have hD : D ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hDk
        omega
      obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
      classical
      let D' := shortenAt D i₀
      have hD'_dim : Module.finrank F D' + 1 = Module.finrank F D :=
        finrank_shortenAt_add_one_of_exists_ne_zero D ⟨x, hxD, hi₀⟩
      have hD'k : Module.finrank F D' = k := by omega
      have hD'ne : D' ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hD'k
        omega
      have ihD' := ih hk_ge D' hD'k
      have hdef : singletonDefect D' ≤ singletonDefect D := singletonDefect_shortenAt_le hD'ne
      have hmul : (singletonDefect D' + 1) * (Fintype.card F + 1) ≤
          (singletonDefect D + 1) * (Fintype.card F + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hdef 1)
      have hcard : Fintype.card ({i₀}ᶜ : Set κ) + 1 = Fintype.card κ := by
        rw [Fintype.card_compl_set, Fintype.card_unique (α := ({i₀} : Set κ)),
          Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩)]
      omega

/-- Specialization of the Singleton-defect length bound to `A^s`-MDS codes
(`singletonDefect C ≤ s`). -/
theorem card_le_add_one_mul_add_finrank_sub_two_of_singletonDefect_le [Fintype F]
    {C : LinearCode F ι} (hdim : 2 ≤ Module.finrank F C) {s : ℕ}
    (hs : singletonDefect C ≤ s) :
    Fintype.card ι ≤ (s + 1) * (Fintype.card F + 1) + Module.finrank F C - 2 := by
  have h := card_le_add_one_mul_add_finrank_sub_two hdim
  have hmul : (singletonDefect C + 1) * (Fintype.card F + 1) ≤
      (s + 1) * (Fintype.card F + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 1)
  omega

/-- Every `2`-dimensional MDS code over a finite field `F` has length at most `Fintype.card F + 1`.
-/
theorem card_le_card_field_add_one_of_isMDS_of_finrank_eq_two [Fintype F]
    {C : LinearCode F ι} (hC : IsMDS C) (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  have h := card_le_add_one_mul_add_finrank_sub_two (C := C) (by omega)
  rw [singletonDefect_eq_zero_of_isMDS hC, hk] at h
  omega

end DefectLengthBound

/-! ### Bush's bound and binary MDS classification -/

section BushAndBinaryMDS

/-- **Bush's bound (1952)**: over a finite field `F`, any MDS code `C ≤ ι → F` with
`Fintype.card F ≤ Module.finrank F C` has block length at most `Module.finrank F C + 1`. -/
theorem card_le_finrank_add_one_of_isMDS_of_card_le {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : IsMDS C) (hqk : Fintype.card F ≤ Module.finrank F C) :
    Fintype.card ι ≤ Module.finrank F C + 1 := by
  by_contra hlt
  have hlen : Module.finrank F C + 2 ≤ Fintype.card ι := by omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 : 2 ≤ Module.finrank F C := hq2.trans hqk
  obtain ⟨J, -, hJcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa only [Finset.card_univ] using hlen)
  classical
  let s : Set ι := (J : Set ι)
  let _ := Fintype.ofFinite s
  have hscard : Fintype.card s = Module.finrank F C + 2 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, hJcard]
  have hdim_p : Module.finrank F (puncture C s) = Module.finrank F C := by
    refine finrank_puncture_eq C s fun x hx hxz ↦ ?_
    by_contra hx0
    have hgt := (isMDS_iff_forall_ncard_support_gt hC.ne_bot).mp hC x hx hx0
    have hsupp : Function.support x ⊆ sᶜ := fun i hi his ↦ hi (hxz ⟨i, his⟩)
    have hcompl : sᶜ.ncard = Fintype.card ι - (Module.finrank F C + 2) := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, hscard] at hsum
      omega
    have hle := (Set.ncard_le_ncard hsupp).trans_eq hcompl
    omega
  have hp_ne_bot : puncture C s ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim_p
    omega
  have hp_ne_top : puncture C s ≠ ⊤ := by
    intro h
    have htop : Module.finrank F (puncture C s) = Fintype.card s := by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
    omega
  have hp_mds : IsMDS (puncture C s) := by
    rw [isMDS_iff_forall_ncard_support_gt hp_ne_bot]
    intro y hy hy0
    obtain ⟨x, hxC, hxy⟩ := mem_puncture.mp hy
    have hx0 : x ≠ 0 := by
      intro h0
      apply hy0
      ext j
      simpa only [h0, Pi.zero_apply] using (hxy j).symm
    have hgt := (isMDS_iff_forall_ncard_support_gt hC.ne_bot).mp hC x hxC hx0
    have hsupp : Function.support x ⊆ (Subtype.val '' Function.support y) ∪ sᶜ := by
      intro i hi
      by_cases his : i ∈ s
      · left
        refine ⟨⟨i, his⟩, ?_, rfl⟩
        rw [Function.mem_support] at hi ⊢
        simpa only [← hxy ⟨i, his⟩] using hi
      · right
        exact his
    have hcompl : sᶜ.ncard = Fintype.card ι - (Module.finrank F C + 2) := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, hscard] at hsum
      omega
    have hnc : (Function.support x).ncard ≤ (Function.support y).ncard + sᶜ.ncard := by
      refine (Set.ncard_le_ncard hsupp).trans ((Set.ncard_union_le _ _).trans ?_)
      exact Nat.add_le_add_right Set.ncard_image_le _
    rw [hcompl] at hnc
    rw [hscard, hdim_p]
    omega
  have hdual_mds : IsMDS (puncture C s).euclideanDual := hp_mds.euclideanDual hp_ne_top
  have hdual_dim : Module.finrank F (puncture C s).euclideanDual = 2 := by
    have hd := Submodule.finrank_add_finrank_euclideanDual (puncture C s)
    rw [hdim_p, hscard] at hd
    omega
  have hbound := card_le_card_field_add_one_of_isMDS_of_finrank_eq_two hdual_mds hdual_dim
  omega

/-- **Complete classification of binary MDS codes**: every MDS linear code over `ZMod 2` has
either dimension `1` (repetition code), full dimension `n`, or dimension `n - 1`
(single-parity-check regime). -/
theorem binary_mds_cases {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : IsMDS C) :
    Module.finrank (ZMod 2) C = 1 ∨
      Fintype.card ι = Module.finrank (ZMod 2) C ∨
        Fintype.card ι = Module.finrank (ZMod 2) C + 1 := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC.ne_bot
  have hpos : 0 < Module.finrank (ZMod 2) C := Module.finrank_pos
  have hle : Module.finrank (ZMod 2) C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  by_cases h1 : Module.finrank (ZMod 2) C = 1
  · exact Or.inl h1
  · have h2 : Fintype.card (ZMod 2) ≤ Module.finrank (ZMod 2) C := by
      rw [ZMod.card 2]
      omega
    have hub := card_le_finrank_add_one_of_isMDS_of_card_le hC h2
    omega

end BushAndBinaryMDS

end InformationTheory.Coding
