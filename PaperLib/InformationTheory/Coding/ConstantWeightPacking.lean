module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Weight Packings and Subset Families with Bounded Pairwise Overlap

This module develops combinatorial existence theorems for finite subset families and binary
constant-weight packings with bounded pairwise overlap, following Ahlswede–Dueck (1989) and
Graham–Sloane (1980):

1. **Binary constant-weight vectors (`InformationTheory.constWeightBoolVectors`)**: the finset
   of Boolean configurations `x : ι → Bool` whose finite support `BooleanFunction.boolSupport x`
   has exact cardinality `S`, together with its definitional unfolding, membership equivalence,
   boundary evaluations, emptiness outside `S ≤ Fintype.card ι`, and binomial cardinality
   `(Fintype.card ι).choose S`.
2. **Ahlswede–Dueck subset packing (`InformationTheory.exists_maximal_subset_family`)**: for any
   finite ground type `Z` with `6 < Fintype.card Z` and parameters `lam ∈ (0, 1 / 2)`,
   `eps ∈ (0, 1 / 6)` with `1 ≤ eps * Fintype.card Z`, sets `M' := ⌈eps * Fintype.card Z⌉₊` and
   `k := ⌈lam * M'⌉₊`, establishes the parameter bounds
   (`InformationTheory.subsetPackingParams_bounds`), and proves the existence of an `M'`-uniform
   family `A : Fin N → Finset Z` with pairwise intersections `< lam * M'` and cardinality
   `(M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k ≤ N`.
3. **Constant-weight Gilbert packing and overlap bound
   (`InformationTheory.exists_constWeight_packing_card_ge`,
   `InformationTheory.exists_constWeight_overlap_family`)**: maximal-packing lower bound on the
   size of binary constant-weight codes of weight `S` and maximum pairwise overlap `≤ S - d`, and
   its logarithmic specialization for pairwise overlap at most `α * S` (`α ∈ (0, 1]`,
   `2 * S ≤ Fintype.card ι`).
4. **Concrete witnesses**: non-degenerate `Fin 7` subset-family and `Fin 4` weight-`2` overlap
   witnesses under standard Lean axioms.

## Main declarations

* `InformationTheory.constWeightBoolVectors`, `InformationTheory.constWeightBoolVectors_def`,
  `InformationTheory.mem_constWeightBoolVectors`,
  `InformationTheory.constWeightBoolVectors_eq_empty_of_lt`,
  `InformationTheory.card_constWeightBoolVectors`, `InformationTheory.constWeightBoolVectors_zero`,
  `InformationTheory.constWeightBoolVectors_card`,
  `InformationTheory.constWeightBoolVectors_nonempty_iff`.
* `InformationTheory.subsetPackingParams_bounds`, `InformationTheory.exists_maximal_subset_family`.
* `InformationTheory.exists_constWeight_packing_card_ge`,
  `InformationTheory.exists_constWeight_overlap_family`.
* `InformationTheory.maximal_subset_family_fin_seven_witness`,
  `InformationTheory.constWeight_packing_fin_four_witness`,
  `InformationTheory.constWeight_overlap_family_fin_four_witness`.
-/

public section

namespace InformationTheory

/-! ### Constant-weight binary vectors -/

section ConstWeightBoolVectors

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The finite set of constant-weight Boolean vectors `x : ι → Bool` whose finite support
`BooleanFunction.boolSupport x` has cardinality `S`. -/
def constWeightBoolVectors (S : ℕ) : Finset (ι → Bool) :=
  Finset.univ.filter fun x ↦ (BooleanFunction.boolSupport x).card = S

/-- Definitional unfolding of `InformationTheory.constWeightBoolVectors`. -/
lemma constWeightBoolVectors_def (S : ℕ) :
    constWeightBoolVectors ι S =
      Finset.univ.filter fun x ↦ (BooleanFunction.boolSupport x).card = S := by
  rfl

variable {ι}

/-- Membership characterization for `InformationTheory.constWeightBoolVectors`. -/
@[simp, grind =]
lemma mem_constWeightBoolVectors {S : ℕ} {x : ι → Bool} :
    x ∈ constWeightBoolVectors ι S ↔ (BooleanFunction.boolSupport x).card = S := by
  simp only [constWeightBoolVectors_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Constant-weight Boolean vectors of weight strictly exceeding `Fintype.card ι` form the empty
set. -/
lemma constWeightBoolVectors_eq_empty_of_lt {S : ℕ} (hS : Fintype.card ι < S) :
    constWeightBoolVectors ι S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_constWeightBoolVectors] at hx
  have hle : (BooleanFunction.boolSupport x).card ≤ Fintype.card ι :=
    (BooleanFunction.boolSupport x).card_le_univ
  omega

/-- The cardinality of `constWeightBoolVectors ι S` equals `(Fintype.card ι).choose S`. -/
@[simp]
lemma card_constWeightBoolVectors (S : ℕ) :
    (constWeightBoolVectors ι S).card = (Fintype.card ι).choose S := by
  let e := (BooleanFunction.boolSupportOrderIso ι).toEquiv
  have himg : (constWeightBoolVectors ι S).map e.toEmbedding =
      (Finset.univ : Finset ι).powersetCard S := by
    ext A
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      BooleanFunction.boolSupportOrderIso_apply, mem_constWeightBoolVectors,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, e]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hA
      refine ⟨(BooleanFunction.boolSupportOrderIso ι).symm A, ?_,
        (BooleanFunction.boolSupportOrderIso ι).apply_symm_apply A⟩
      have hcard :
          BooleanFunction.boolSupport ((BooleanFunction.boolSupportOrderIso ι).symm A) = A := by
        simpa only [BooleanFunction.boolSupportOrderIso_apply] using
          (BooleanFunction.boolSupportOrderIso ι).apply_symm_apply A
      rw [hcard]
      exact hA
  have hcard_map : ((constWeightBoolVectors ι S).map e.toEmbedding).card =
      (constWeightBoolVectors ι S).card :=
    Finset.card_map _
  rw [← hcard_map, himg, Finset.card_powersetCard, Finset.card_univ]

/-- The only Boolean vector of weight `0` is the all-`false` vector. -/
@[simp]
lemma constWeightBoolVectors_zero :
    constWeightBoolVectors ι 0 = {fun _ : ι ↦ false} := by
  ext x
  simp only [mem_constWeightBoolVectors, Finset.card_eq_zero, Finset.mem_singleton]
  rw [← BooleanFunction.boolSupport_const_false (ι := ι), BooleanFunction.boolSupport_inj]

/-- The only Boolean vector of weight `Fintype.card ι` is the all-`true` vector. -/
@[simp]
lemma constWeightBoolVectors_card :
    constWeightBoolVectors ι (Fintype.card ι) = {fun _ : ι ↦ true} := by
  ext x
  simp only [mem_constWeightBoolVectors, Finset.mem_singleton]
  rw [← BooleanFunction.boolSupport_inj, BooleanFunction.boolSupport_const_true]
  constructor
  · intro hx
    exact Finset.eq_univ_of_card _ (by simpa only [Finset.card_univ] using hx)
  · intro hx
    rw [hx, Finset.card_univ]

/-- `constWeightBoolVectors ι S` is nonempty if and only if `S ≤ Fintype.card ι`. -/
lemma constWeightBoolVectors_nonempty_iff {S : ℕ} :
    (constWeightBoolVectors ι S).Nonempty ↔ S ≤ Fintype.card ι := by
  rw [← Finset.card_pos, card_constWeightBoolVectors]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at h
    omega
  · exact Nat.choose_pos

end ConstWeightBoolVectors

/-! ### Shared combinatorial counting helper for difference-constrained subsets -/

section FiberCounting

private lemma card_powersetCard_filter_sdiff_card {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {S i : ℕ} (hA : A.card = S) (hiS : i ≤ S) :
    ((Finset.univ.powersetCard S).filter fun B ↦ (A \ B).card = i).card =
      S.choose i * (Fintype.card α - S).choose i := by
  let fiber := (Finset.univ.powersetCard S).filter fun B ↦ (A \ B).card = i
  let pairs := A.powersetCard i ×ˢ (Finset.univ \ A).powersetCard i
  let e : {B : Finset α // B ∈ fiber} ≃ {p : Finset α × Finset α // p ∈ pairs} :=
    { toFun := fun ⟨B, hB⟩ ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hB
        refine ⟨(A \ B, B \ A), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hB.2⟩
        · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
            exact hz.2
          · have h1 := Finset.card_inter_add_card_sdiff A B
            have h2 := Finset.card_inter_add_card_sdiff B A
            rw [hA, hB.2] at h1
            rw [Finset.inter_comm, hB.1] at h2
            dsimp only
            omega
      invFun := fun ⟨⟨C, D⟩, hp⟩ ↦ by
        simp only [pairs, Finset.mem_product, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hCA, hCc⟩, ⟨hDA, hDc⟩⟩
        let B := (A \ C) ∪ D
        have hdisj : Disjoint (A \ C) D := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
          (Finset.mem_sdiff.mp (hDA hz2)).2 (Finset.mem_sdiff.mp hz1).1
        have hAc_card : (A \ C).card = S - i := by
          rw [Finset.card_sdiff_of_subset hCA, hA, hCc]
        have hAB_eq : A \ B = C := by
          ext z
          simp only [B, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzA, hnot⟩
            by_contra hzC
            exact hnot (Or.inl ⟨hzA, hzC⟩)
          · intro hzC
            refine ⟨hCA hzC, ?_⟩
            rintro (⟨_, hzC'⟩ | hzD)
            · exact hzC' hzC
            · exact (Finset.mem_sdiff.mp (hDA hzD)).2 (hCA hzC)
        refine ⟨B, ?_⟩
        simp only [fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAc_card, hDc]
          omega
        · rw [hAB_eq, hCc]
      left_inv := fun ⟨B, _⟩ ↦ by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      right_inv := fun ⟨⟨C, D⟩, hp⟩ ↦ by
        simp only [pairs, Finset.mem_product, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hCA, _⟩, ⟨hDA, _⟩⟩
        ext z
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzA, hnot⟩
            by_contra hzC
            exact hnot (Or.inl ⟨hzA, hzC⟩)
          · intro hzC
            refine ⟨hCA hzC, ?_⟩
            rintro (⟨_, hzC'⟩ | hzD)
            · exact hzC' hzC
            · exact (Finset.mem_sdiff.mp (hDA hzD)).2 (hCA hzC)
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨⟨hzA, _⟩ | hzD, hnotA⟩
            · exact False.elim (hnotA hzA)
            · exact hzD
          · intro hzD
            exact ⟨Or.inr hzD, (Finset.mem_sdiff.mp (hDA hzD)).2⟩ }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, pairs, Finset.card_product, Finset.card_powersetCard, hA,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ] at hcard
  exact hcard

end FiberCounting

/-! ### Ahlswede–Dueck Subset Packing with Bounded Pairwise Overlap -/

section AhlswedeDueckPacking

private lemma descFactorial_add_eq (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]
    ring

private lemma descFactorial_eq_prod_sub (n k : ℕ) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (Nat.le_of_succ_le hk), Finset.prod_range_succ,
      Nat.cast_sub (Nat.le_of_succ_le hk)]
    ring

private lemma pow_div_le_choose_real (M k : ℕ) (hk : k ≤ M) :
    ((M : ℝ) / (k : ℝ)) ^ k ≤ (M.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hkpos' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc_nat : M.choose k * Nat.factorial k = M.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hdesc : (M.choose k : ℝ) * (Nat.factorial k : ℝ) = (M.descFactorial k : ℝ) := by
      exact_mod_cast hdesc_nat
    have hnum : (M.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((M : ℝ) - (j : ℝ)) :=
      descFactorial_eq_prod_sub M k hk
    have hden : (Nat.factorial k : ℝ) = ∏ j ∈ Finset.range k, ((k : ℝ) - (j : ℝ)) := by
      rw [← Nat.descFactorial_self k]
      exact descFactorial_eq_prod_sub k k le_rfl
    have hchoose_prod : (M.choose k : ℝ) =
        ∏ j ∈ Finset.range k, (((M : ℝ) - (j : ℝ)) / ((k : ℝ) - (j : ℝ))) := by
      rw [Finset.prod_div_distrib, ← hnum, ← hden, ← hdesc, mul_div_cancel_right₀ _ hfac_pos.ne']
    have hpow_prod : ((M : ℝ) / (k : ℝ)) ^ k = ∏ _j ∈ Finset.range k, ((M : ℝ) / (k : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hchoose_prod, hpow_prod]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hsub_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
      linarith
    rw [div_le_div_iff₀ hkpos' hsub_pos]
    have hjM : (j : ℝ) * (k : ℝ) ≤ (j : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg j)
    linarith

private lemma choose_ratio_ge_rpow {n M' k : ℕ} {eps : ℝ} (hk1 : 1 ≤ k) (hkM : k ≤ M')
    (hMn : M' ≤ n) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hupper : (M' : ℝ) < 2 * eps * (n : ℝ))
    (hlower : (M' : ℝ) - 1 < eps * (n : ℝ)) :
    ((1 - eps) / (2 * eps)) ^ k ≤ (n.choose M' : ℝ) / (n.choose (M' - k) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans (hkM.trans hMn))
  have hcho_pos : (0 : ℝ) < (n.choose (M' - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le M' k).trans hMn))
  have hMdesc_pos : (0 : ℝ) < (M'.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkM)
  have hnat_id : n.choose M' * M'.descFactorial k =
      (n - (M' - k)).descFactorial k * n.choose (M' - k) := by
    have hfac_pos : 0 < Nat.factorial (M' - k) := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc
      n.choose M' * M'.descFactorial k * Nat.factorial (M' - k)
        = n.choose M' * (M'.descFactorial k * Nat.factorial (M' - k)) := by ring
      _ = n.choose M' * Nat.factorial M' := by
          rw [← Nat.descFactorial_self (M' - k), ← descFactorial_add_eq,
            Nat.add_sub_cancel' hkM, Nat.descFactorial_self]
      _ = n.descFactorial M' := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ = n.descFactorial (M' - k) * (n - (M' - k)).descFactorial k := by
          rw [← descFactorial_add_eq, Nat.sub_add_cancel hkM]
      _ = (n.choose (M' - k) * Nat.factorial (M' - k)) * (n - (M' - k)).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ = (n - (M' - k)).descFactorial k * n.choose (M' - k) * Nat.factorial (M' - k) := by ring
  have hreal_id : (n.choose M' : ℝ) / (n.choose (M' - k) : ℝ) =
      ((n - (M' - k)).descFactorial k : ℝ) / (M'.descFactorial k : ℝ) := by
    rw [div_eq_div_iff hcho_pos.ne' hMdesc_pos.ne']
    exact_mod_cast hnat_id
  have hk_sub : k ≤ n - (M' - k) := by omega
  have hnum_prod : ((n - (M' - k)).descFactorial k : ℝ) =
      ∏ j ∈ Finset.range k, (((n - (M' - k) : ℕ) : ℝ) - (j : ℝ)) :=
    descFactorial_eq_prod_sub (n - (M' - k)) k hk_sub
  have hden_prod : (M'.descFactorial k : ℝ) =
      ∏ j ∈ Finset.range k, ((M' : ℝ) - (j : ℝ)) :=
    descFactorial_eq_prod_sub M' k hkM
  have hpow_prod : ((1 - eps) / (2 * eps)) ^ k =
      ∏ _j ∈ Finset.range k, ((1 - eps) / (2 * eps)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hreal_id, hnum_prod, hden_prod, ← Finset.prod_div_distrib, hpow_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hMsub_pos : (0 : ℝ) < (M' : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (M' : ℝ) := Nat.cast_lt.mpr (hjk.trans_le hkM)
    linarith
  have hMsub_le : (M' : ℝ) - (j : ℝ) ≤ (M' : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnsub_ge : (1 - eps) * (n : ℝ) ≤ ((n - (M' - k) : ℕ) : ℝ) - (j : ℝ) := by
    have hcast : ((n - (M' - k) : ℕ) : ℝ) = (n : ℝ) - ((M' : ℝ) - (k : ℝ)) := by
      rw [Nat.cast_sub ((Nat.sub_le M' k).trans hMn), Nat.cast_sub hkM]
    have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
      have : j + 1 ≤ k := hjk
      have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    linarith
  have h1 : (1 - eps) / (2 * eps) = ((1 - eps) * (n : ℝ)) / (2 * eps * (n : ℝ)) := by
    field_simp [heps0.ne', hn_pos.ne']
  rw [h1]
  exact div_le_div₀ ((mul_nonneg (sub_pos.mpr heps1).le hn_pos.le).trans hnsub_ge)
    hnsub_ge hMsub_pos (hMsub_le.trans hupper.le)

private lemma badTerm_succ_le_of_sq_le {n M' i : ℕ} (h2M : 2 * M' ≤ n) (hiM : i < M')
    (hsq : (M' - i) ^ 2 ≤ (i + 1) * (n - 2 * M' + i + 1)) :
    (n - M').choose (M' - (i + 1)) * M'.choose (i + 1) ≤
      (n - M').choose (M' - i) * M'.choose i := by
  set m := M' - i - 1
  have hm_succ : M' - i = m + 1 := by omega
  have hm_eq : M' - (i + 1) = m := by omega
  have hden_pos : 0 < (i + 1) * (n - 2 * M' + i + 1) := by
    have : 1 ≤ n - 2 * M' + i + 1 := by omega
    positivity
  have hsub_eq : n - M' - m = n - 2 * M' + i + 1 := by omega
  have hchoose1 : M'.choose (i + 1) * (i + 1) = M'.choose i * (M' - i) :=
    Nat.choose_succ_right_eq M' i
  have hchoose2 : (n - M').choose (m + 1) * (m + 1) = (n - M').choose m * (n - M' - m) :=
    Nat.choose_succ_right_eq (n - M') m
  rw [hm_eq, hm_succ]
  apply Nat.le_of_mul_le_mul_left _ hden_pos
  calc
    (i + 1) * (n - 2 * M' + i + 1) * ((n - M').choose m * M'.choose (i + 1))
      = ((n - M').choose m * (n - M' - m)) * (M'.choose (i + 1) * (i + 1)) := by
        rw [hsub_eq]; ring
    _ = ((n - M').choose (m + 1) * (m + 1)) * (M'.choose i * (M' - i)) := by
        rw [hchoose2, hchoose1]
    _ = (M' - i) ^ 2 * ((n - M').choose (m + 1) * M'.choose i) := by
        rw [← hm_succ]; ring
    _ ≤ (i + 1) * (n - 2 * M' + i + 1) * ((n - M').choose (m + 1) * M'.choose i) :=
        Nat.mul_le_mul_right _ hsq

private lemma badTerm_le_of_antitone {n M' k i : ℕ} (hki : k ≤ i) (hiM : i ≤ M')
    (hstep : ∀ j, k ≤ j → j < M' →
      (n - M').choose (M' - (j + 1)) * M'.choose (j + 1) ≤
        (n - M').choose (M' - j) * M'.choose j) :
    (n - M').choose (M' - i) * M'.choose i ≤
      (n - M').choose (M' - k) * M'.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
  clear hki
  revert hiM
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hiM
    have hkd : k + d < M' := by omega
    have h1 := hstep (k + d) (Nat.le_add_right k d) hkd
    have h2 := ih (by omega)
    rw [← add_assoc]
    exact h1.trans h2

private lemma card_badSet_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Finset Z) {M' k : ℕ} (hS : S.card = M') (hk1 : 1 ≤ k) (hkM : k ≤ M')
    (hstep : ∀ i, k ≤ i → i < M' →
      (Fintype.card Z - M').choose (M' - (i + 1)) * M'.choose (i + 1) ≤
        (Fintype.card Z - M').choose (M' - i) * M'.choose i) :
    ((Finset.univ.powersetCard M').filter fun B ↦ k ≤ (S ∩ B).card).card ≤
      M' * (Fintype.card Z).choose (M' - k) * M'.choose k := by
  let bad := (Finset.univ.powersetCard M').filter fun B ↦ k ≤ (S ∩ B).card
  let fiber : ℕ → Finset (Finset Z) := fun i ↦
    (Finset.univ.powersetCard M').filter fun B ↦ (S ∩ B).card = i
  have hsub : bad ⊆ (Finset.Icc k M').biUnion fiber := by
    intro B hB
    simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB
    rw [Finset.mem_biUnion]
    refine ⟨(S ∩ B).card, Finset.mem_Icc.mpr ⟨hB.2, ?_⟩, ?_⟩
    · exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB.1⟩, rfl⟩
  have hcard_fiber : ∀ i ≤ M',
      (fiber i).card = (Fintype.card Z - M').choose (M' - i) * M'.choose i := by
    intro i hiM
    have hfiber_eq :
        fiber i = (Finset.univ.powersetCard M').filter fun B ↦ (S \ B).card = M' - i := by
      ext B
      simp only [fiber, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hpart := Finset.card_inter_add_card_sdiff S B
      rw [hS] at hpart
      omega
    rw [hfiber_eq, card_powersetCard_filter_sdiff_card S hS (Nat.sub_le M' i),
      ← Nat.choose_symm hiM, mul_comm]
  have hle_sum : bad.card ≤ ∑ i ∈ Finset.Icc k M', (fiber i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ i ∈ Finset.Icc k M',
      (fiber i).card ≤ (Fintype.card Z - M').choose (M' - k) * M'.choose k := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hki, hiM⟩
    rw [hcard_fiber i hiM]
    exact badTerm_le_of_antitone hki hiM hstep
  have hcard_icc : (Finset.Icc k M').card ≤ M' := by
    rw [Nat.card_Icc]
    omega
  calc
    bad.card ≤ ∑ i ∈ Finset.Icc k M', (fiber i).card := hle_sum
    _ ≤ ∑ _i ∈ Finset.Icc k M',
          (Fintype.card Z - M').choose (M' - k) * M'.choose k := Finset.sum_le_sum hterm
    _ = (Finset.Icc k M').card * ((Fintype.card Z - M').choose (M' - k) * M'.choose k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M' * ((Fintype.card Z - M').choose (M' - k) * M'.choose k) :=
        Nat.mul_le_mul_right _ hcard_icc
    _ ≤ M' * ((Fintype.card Z).choose (M' - k) * M'.choose k) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
        exact Nat.choose_le_choose _ (Nat.sub_le _ _)
    _ = M' * (Fintype.card Z).choose (M' - k) * M'.choose k := by ring

private lemma exists_maximal_subset_family_core {Z : Type*} [Fintype Z] [DecidableEq Z]
    {M' k : ℕ} {lam eps : ℝ} (hZ : 6 < Fintype.card Z) (hM2 : 2 ≤ M') (hMZ : M' ≤ Fintype.card Z)
    (hk1 : 1 ≤ k) (hkM : k ≤ M') (hk_ceil : k = ⌈lam * (M' : ℝ)⌉₊)
    (hlam1 : lam < 1 / 2) (heps0 : 0 < eps) (heps1 : eps < 1 / 6)
    (hM_upper : (M' : ℝ) < 2 * eps * (Fintype.card Z : ℝ))
    (hM_lower : (M' : ℝ) - 1 < eps * (Fintype.card Z : ℝ))
    (hRHS : 1 < (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k) :
    ∃ (N : ℕ) (A : Fin N → Finset Z),
      (∀ i, (A i).card = M') ∧
      (∀ i j, i ≠ j → ((A i ∩ A j).card : ℝ) < lam * M') ∧
      (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k ≤ (N : ℝ) := by
  have hk_step : ∀ i, k ≤ i → i < M' →
      (Fintype.card Z - M').choose (M' - (i + 1)) * M'.choose (i + 1) ≤
        (Fintype.card Z - M').choose (M' - i) * M'.choose i := by
    intro i hki hiM
    rcases eq_or_lt_of_le hM2 with hM_two | hM3
    · have hlam_mul : lam * (M' : ℝ) < 1 := by
        rw [← hM_two, Nat.cast_ofNat]
        linarith
      have hk_one : k = 1 := by
        have : k ≤ 1 := hk_ceil ▸ Nat.ceil_le.mpr (by simpa using hlam_mul.le)
        omega
      have hi_one : i = 1 := by omega
      have hRHS_eq : (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k =
          (1 - eps) / (8 * eps) := by
        rw [← hM_two, hk_one]
        norm_num
        ring
      have heps9 : eps < 1 / 9 := by
        rw [hRHS_eq, one_lt_div (by positivity)] at hRHS
        linarith
      have hn10 : 10 ≤ Fintype.card Z := by
        by_contra hn_lt
        push Not at hn_lt
        have hn9 : (Fintype.card Z : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hn_lt
        have hn_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr (by omega)
        have : eps * (Fintype.card Z : ℝ) < (1 / 9 : ℝ) * 9 :=
          mul_lt_mul heps9 hn9 hn_pos (by norm_num)
        have hM_ge_one : (1 : ℝ) ≤ (M' : ℝ) - 1 := by
          rw [← hM_two, Nat.cast_ofNat]
          norm_num
        linarith
      have h2M : 2 * M' ≤ Fintype.card Z := by omega
      have hsq : (M' - i) ^ 2 ≤ (i + 1) * (Fintype.card Z - 2 * M' + i + 1) := by
        rw [← hM_two, hi_one]
        omega
      exact badTerm_succ_le_of_sq_le h2M hiM hsq
    · have h4M_lt_n : 4 * M' < Fintype.card Z := by
        have hM3' : (3 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM3
        have h23 : (2 / 3 : ℝ) * (M' : ℝ) ≤ (M' : ℝ) - 1 := by linarith
        have hn_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr (by omega)
        have hepsn : eps * (Fintype.card Z : ℝ) < (1 / 6 : ℝ) * (Fintype.card Z : ℝ) :=
          mul_lt_mul_of_pos_right heps1 hn_pos
        have hreal : 4 * (M' : ℝ) < (Fintype.card Z : ℝ) := by linarith
        exact_mod_cast hreal
      have h2M : 2 * M' ≤ Fintype.card Z := by omega
      have hM_ge_one_real : (1 : ℝ) ≤ (M' : ℝ) := by
        have : 1 ≤ M' := by omega
        exact_mod_cast this
      have hchoose_pos : (0 : ℝ) < (M'.choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hkM)
      have hpow_lt : ((M' : ℝ) / (k : ℝ)) ^ k < ((1 - eps) / (2 * eps)) ^ k := by
        have h1 : (M' : ℝ) * (M'.choose k : ℝ) < ((1 - eps) / (2 * eps)) ^ k := by
          have hpos : (0 : ℝ) < (M' : ℝ) * (M'.choose k : ℝ) :=
            mul_pos (by linarith) hchoose_pos
          have hmul := mul_lt_mul_of_pos_left hRHS hpos
          have hcancel :
              (M' : ℝ) * (M'.choose k : ℝ) *
                ((M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k) =
                ((1 - eps) / (2 * eps)) ^ k := by
            field_simp [hchoose_pos.ne', (by linarith : (M' : ℝ) ≠ 0)]
          linarith
        have h2 : ((M' : ℝ) / (k : ℝ)) ^ k ≤ (M' : ℝ) * (M'.choose k : ℝ) := by
          calc
            ((M' : ℝ) / (k : ℝ)) ^ k ≤ (M'.choose k : ℝ) := pow_div_le_choose_real M' k hkM
            _ = 1 * (M'.choose k : ℝ) := (one_mul _).symm
            _ ≤ (M' : ℝ) * (M'.choose k : ℝ) :=
                mul_le_mul_of_nonneg_right hM_ge_one_real hchoose_pos.le
        exact h2.trans_lt h1
      have hratio_lt : (M' : ℝ) / (k : ℝ) < (1 - eps) / (2 * eps) := by
        by_contra hle
        push Not at hle
        have h1e_nonneg : 0 ≤ (1 - eps) / (2 * eps) := by
          have : 0 < 1 - eps := by linarith
          positivity
        have := pow_le_pow_left₀ h1e_nonneg hle k
        linarith
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have h_lin_k : 2 * eps * (M' : ℝ) < (1 - eps) * (k : ℝ) := by
        rw [div_lt_div_iff₀ hk_pos_real (by positivity)] at hratio_lt
        linarith
      have hM1_pos : (0 : ℝ) < (M' : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM3
        linarith
      have h_prod :
          (2 * eps * (M' : ℝ)) * ((M' : ℝ) - 1) <
            ((1 - eps) * (k : ℝ)) * (eps * (Fintype.card Z : ℝ)) := by
        calc
          (2 * eps * (M' : ℝ)) * ((M' : ℝ) - 1)
            < ((1 - eps) * (k : ℝ)) * ((M' : ℝ) - 1) := mul_lt_mul_of_pos_right h_lin_k hM1_pos
          _ < ((1 - eps) * (k : ℝ)) * (eps * (Fintype.card Z : ℝ)) :=
              mul_lt_mul_of_pos_left hM_lower (mul_pos (by linarith) hk_pos_real)
      have h_kn_gt : ((M' : ℝ) - 1) ^ 2 < (k : ℝ) * ((Fintype.card Z : ℝ) / 2) := by
        have hdiv : 2 * (M' : ℝ) * ((M' : ℝ) - 1) <
            (1 - eps) * (k : ℝ) * (Fintype.card Z : ℝ) := by
          have : eps * (2 * (M' : ℝ) * ((M' : ℝ) - 1)) <
              eps * ((1 - eps) * (k : ℝ) * (Fintype.card Z : ℝ)) := by
            linarith
          exact lt_of_mul_lt_mul_left this heps0.le
        have hkn_pos : 0 < (k : ℝ) * ((Fintype.card Z : ℝ) / 2) := by
          have : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have h1e : (1 - eps) * (k : ℝ) * ((Fintype.card Z : ℝ) / 2) <
            (k : ℝ) * ((Fintype.card Z : ℝ) / 2) := by
          nlinarith
        have hMsq : ((M' : ℝ) - 1) ^ 2 ≤ (M' : ℝ) * ((M' : ℝ) - 1) := by nlinarith
        linarith
      have hsq_real : (((M' - i : ℕ) : ℝ) ^ 2) <
          ((i + 1 : ℕ) : ℝ) * ((Fintype.card Z - 2 * M' + i + 1 : ℕ) : ℝ) := by
        have hMi : ((M' - i : ℕ) : ℝ) ≤ (M' : ℝ) - 1 := by
          rw [Nat.cast_sub hiM.le]
          have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hk1.trans hki
          linarith
        have hMi_sq : ((M' - i : ℕ) : ℝ) ^ 2 ≤ ((M' : ℝ) - 1) ^ 2 := by
          have : 0 ≤ ((M' - i : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hi1_gt : (k : ℝ) < ((i + 1 : ℕ) : ℝ) := by
          have : k < i + 1 := by omega
          exact_mod_cast this
        have hn2M_lt : (Fintype.card Z : ℝ) / 2 <
            ((Fintype.card Z - 2 * M' + i + 1 : ℕ) : ℝ) := by
          have h4 : (Fintype.card Z : ℝ) / 2 < (Fintype.card Z : ℝ) - 2 * (M' : ℝ) := by
            have : 4 * (M' : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast h4M_lt_n
            linarith
          have hcast : ((Fintype.card Z - 2 * M' + i + 1 : ℕ) : ℝ) =
              (Fintype.card Z : ℝ) - 2 * (M' : ℝ) + (i : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one]
          rw [hcast]
          linarith [Nat.cast_nonneg (α := ℝ) i]
        have hn_pos : (0 : ℝ) < (Fintype.card Z : ℝ) / 2 := by
          have : 0 < Fintype.card Z := by omega
          positivity
        have h_mul_gt : (k : ℝ) * ((Fintype.card Z : ℝ) / 2) <
            ((i + 1 : ℕ) : ℝ) * ((Fintype.card Z - 2 * M' + i + 1 : ℕ) : ℝ) := by
          calc
            (k : ℝ) * ((Fintype.card Z : ℝ) / 2)
              < ((i + 1 : ℕ) : ℝ) * ((Fintype.card Z : ℝ) / 2) :=
                  mul_lt_mul_of_pos_right hi1_gt hn_pos
            _ < ((i + 1 : ℕ) : ℝ) * ((Fintype.card Z - 2 * M' + i + 1 : ℕ) : ℝ) :=
                mul_lt_mul_of_pos_left hn2M_lt (by positivity)
        exact hMi_sq.trans_lt (h_kn_gt.trans h_mul_gt)
      have hsq : (M' - i) ^ 2 ≤ (i + 1) * (Fintype.card Z - 2 * M' + i + 1) := by
        exact_mod_cast hsq_real.le
      exact badTerm_succ_le_of_sq_le h2M hiM hsq
  let U : Finset (Finset Z) := Finset.univ.powersetCard M'
  let F : Finset (Finset (Finset Z)) :=
    U.powerset.filter fun G ↦ ∀ S₁ ∈ G, ∀ S₂ ∈ G, S₁ ≠ S₂ → (S₁ ∩ S₂).card < k
  have hF_empty : ∅ ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self]
  obtain ⟨G, hGF, hGmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF_empty⟩
  have hGF' := Finset.mem_filter.mp hGF
  have hGU : G ⊆ U := Finset.mem_powerset.mp hGF'.1
  have hGsep : ∀ S₁ ∈ G, ∀ S₂ ∈ G, S₁ ≠ S₂ → (S₁ ∩ S₂).card < k := hGF'.2
  let badSet : Finset Z → Finset (Finset Z) := fun S ↦ U.filter fun B ↦ k ≤ (S ∩ B).card
  have hcov : U ⊆ G.biUnion badSet := by
    intro B hBU
    by_cases hBG : B ∈ G
    · rw [Finset.mem_biUnion]
      refine ⟨B, hBG, Finset.mem_filter.mpr ⟨hBU, ?_⟩⟩
      have hBcard : B.card = M' := (Finset.mem_powersetCard.mp hBU).2
      simpa only [Finset.inter_self, hBcard] using hkM
    · have hins_not : insert B G ∉ F := fun hins ↦ by
        have hle := hGmax (insert B G) hins
        rw [Finset.card_insert_of_notMem hBG] at hle
        omega
      have hins_sub : insert B G ∈ U.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hBU, hGU⟩)
      simp only [F, Finset.mem_filter, hins_sub, true_and, not_forall, not_lt] at hins_not
      rcases hins_not with ⟨S₁, hS₁, S₂, hS₂, hne, hk_le⟩
      rcases Finset.mem_insert.mp hS₁ with rfl | hS₁G
      · rcases Finset.mem_insert.mp hS₂ with rfl | hS₂G
        · exact False.elim (hne rfl)
        · rw [Finset.mem_biUnion]
          refine ⟨S₂, hS₂G, Finset.mem_filter.mpr ⟨hBU, ?_⟩⟩
          rwa [Finset.inter_comm]
      · rcases Finset.mem_insert.mp hS₂ with rfl | hS₂G
        · rw [Finset.mem_biUnion]
          exact ⟨S₁, hS₁G, Finset.mem_filter.mpr ⟨hBU, hk_le⟩⟩
        · exact False.elim (by have := hGsep S₁ hS₁G S₂ hS₂G hne; omega)
  set T : ℕ := M' * (Fintype.card Z).choose (M' - k) * M'.choose k
  have hT_pos : 0 < T := by
    have h1 : 0 < (Fintype.card Z).choose (M' - k) := Nat.choose_pos (by omega)
    have h2 : 0 < M'.choose k := Nat.choose_pos hkM
    positivity
  have hcard_U : (Fintype.card Z).choose M' ≤ G.card * T := by
    have hU_eq : U.card = (Fintype.card Z).choose M' := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    calc
      (Fintype.card Z).choose M' = U.card := hU_eq.symm
      _ ≤ (G.biUnion badSet).card := Finset.card_le_card hcov
      _ ≤ ∑ S ∈ G, (badSet S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ G, T := by
          refine Finset.sum_le_sum fun S hSG ↦ ?_
          have hScard : S.card = M' := (Finset.mem_powersetCard.mp (hGU hSG)).2
          exact card_badSet_le S hScard hk1 hkM hk_step
      _ = G.card * T := by rw [Finset.sum_const, smul_eq_mul]
  let eG := G.equivFin
  refine ⟨G.card, fun i ↦ (eG.symm i).1, ?_, ?_, ?_⟩
  · intro i
    exact (Finset.mem_powersetCard.mp (hGU (eG.symm i).2)).2
  · intro i j hij
    have hne : (eG.symm i).1 ≠ (eG.symm j).1 := fun h ↦
      hij (eG.symm.injective (Subtype.ext h))
    have hlt : ((eG.symm i).1 ∩ (eG.symm j).1).card < k :=
      hGsep _ (eG.symm i).2 _ (eG.symm j).2 hne
    rw [hk_ceil] at hlt
    exact Nat.lt_ceil.mp hlt
  · have hpow_le := choose_ratio_ge_rpow hk1 hkM hMZ heps0 (by linarith) hM_upper hM_lower
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hdiv_le_G : ((Fintype.card Z).choose M' : ℝ) / (T : ℝ) ≤ (G.card : ℝ) := by
      rw [div_le_iff₀ hT_pos_real]
      exact_mod_cast hcard_U
    have hM_pos_real : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMk_pos : (0 : ℝ) < (M'.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkM)
    have hT_cast : (T : ℝ) =
        (M' : ℝ) * ((Fintype.card Z).choose (M' - k) : ℝ) * (M'.choose k : ℝ) := by
      push_cast [T]
      ring
    have hRHS_eq : (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k ≤
        ((Fintype.card Z).choose M' : ℝ) / (T : ℝ) := by
      rw [hT_cast]
      calc
        (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k
          ≤ (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ *
              (((Fintype.card Z).choose M' : ℝ) / ((Fintype.card Z).choose (M' - k) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((Fintype.card Z).choose M' : ℝ) /
              ((M' : ℝ) * ((Fintype.card Z).choose (M' - k) : ℝ) * (M'.choose k : ℝ)) := by
            field_simp [hM_pos_real.ne', hMk_pos.ne']
    exact hRHS_eq.trans hdiv_le_G

/-- Parameter bounds for the Ahlswede–Dueck subset packing: when `6 < Fintype.card Z`,
`0 < lam < 1 / 2`, `eps < 1 / 6`, and `1 ≤ eps * Fintype.card Z`, the rounded subset size
`M' := ⌈eps * Fintype.card Z⌉₊` and overlap threshold `k := ⌈lam * M'⌉₊` satisfy
`1 ≤ M'`, `M' ≤ Fintype.card Z`, `1 ≤ k`, and `k ≤ M'`. -/
theorem subsetPackingParams_bounds {Z : Type*} [Fintype Z] (hZ : 6 < Fintype.card Z)
    {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (heps1 : eps < 1 / 6) (hepsZ : 1 ≤ eps * Fintype.card Z) :
    let M' := ⌈eps * (Fintype.card Z : ℝ)⌉₊
    let k := ⌈lam * (M' : ℝ)⌉₊
    1 ≤ M' ∧ M' ≤ Fintype.card Z ∧ 1 ≤ k ∧ k ≤ M' := by
  intro M' k
  have hn_real : (7 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast hZ
  have hM1 : 1 ≤ M' := Nat.ceil_pos.mpr (by linarith)
  have hM_lt_add : (M' : ℝ) < eps * (Fintype.card Z : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hMZ_real : (M' : ℝ) < (Fintype.card Z : ℝ) := by
    have : eps * (Fintype.card Z : ℝ) < (1 / 6 : ℝ) * (Fintype.card Z : ℝ) :=
      mul_lt_mul_of_pos_right heps1 (by linarith)
    linarith
  have hMZ : M' ≤ Fintype.card Z := Nat.le_of_lt (Nat.cast_lt.mp hMZ_real)
  have hM_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM1
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos hlam0 hM_pos)
  have hkM : k ≤ M' := by
    apply Nat.ceil_le.mpr
    have : lam * (M' : ℝ) < (1 / 2 : ℝ) * (M' : ℝ) := mul_lt_mul_of_pos_right hlam1 hM_pos
    linarith
  exact ⟨hM1, hMZ, hk1, hkM⟩

/-- **Ahlswede–Dueck subset packing with bounded pairwise overlap**: for a finite ground type `Z`
with `6 < Fintype.card Z` and parameters `0 < lam < 1 / 2`, `0 < eps < 1 / 6` satisfying
`1 ≤ eps * Fintype.card Z`, setting `M' := ⌈eps * Fintype.card Z⌉₊` and `k := ⌈lam * M'⌉₊`,
there exists a family `A : Fin N → Finset Z` of `M'`-element subsets with pairwise intersections
strictly less than `lam * M'` and cardinality at least
`(M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k`. -/
theorem exists_maximal_subset_family {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hZ : 6 < Fintype.card Z) {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 6) (hepsZ : 1 ≤ eps * Fintype.card Z) :
    let M' := ⌈eps * (Fintype.card Z : ℝ)⌉₊
    let k := ⌈lam * (M' : ℝ)⌉₊
    ∃ (N : ℕ) (A : Fin N → Finset Z),
      (∀ i, (A i).card = M') ∧
      (∀ i j, i ≠ j → ((A i ∩ A j).card : ℝ) < lam * M') ∧
      (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k ≤ (N : ℝ) := by
  intro M' k
  obtain ⟨hM1, hMZ, hk1, hkM⟩ := subsetPackingParams_bounds hZ hlam0 hlam1 heps1 hepsZ
  change 1 ≤ M' at hM1
  change M' ≤ Fintype.card Z at hMZ
  change 1 ≤ k at hk1
  change k ≤ M' at hkM
  set RHS : ℝ := (M'.choose k : ℝ)⁻¹ * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k
  by_cases hRHS : RHS ≤ 1
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Z)) hMZ
    refine ⟨1, fun _ ↦ S, fun _ ↦ hScard,
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), ?_⟩
    simpa only [Nat.cast_one] using hRHS
  · push Not at hRHS
    by_cases hM_one : M' = 1
    · have hk_one : k = 1 := by omega
      have hRHS_eq : RHS = (1 - eps) / (2 * eps) := by
        simp only [RHS, hM_one, hk_one, Nat.choose_self, Nat.cast_one, inv_one, one_mul, pow_one]
      have hn_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hRHS_lt_n : RHS < (Fintype.card Z : ℝ) := by
        rw [hRHS_eq]
        have h1 : (1 - eps) / (2 * eps) < 1 / (2 * eps) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have h2 : 1 / (2 * eps) ≤ (Fintype.card Z : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      let e : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
      refine ⟨Fintype.card Z, fun i ↦ {e i}, fun i ↦ by simp only [Finset.card_singleton, hM_one],
        ?_, hRHS_lt_n.le⟩
      intro i j hij
      have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
      have hinter : ({e i} : Finset Z) ∩ {e j} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr heij)
      rw [hinter, Finset.card_empty, Nat.cast_zero, hM_one, Nat.cast_one, mul_one]
      exact hlam0
    · have hM2 : 2 ≤ M' := by omega
      have hM_upper : (M' : ℝ) < 2 * eps * (Fintype.card Z : ℝ) := by
        have := Nat.ceil_lt_add_one (a := eps * (Fintype.card Z : ℝ)) (by linarith)
        linarith
      have hM_lower : (M' : ℝ) - 1 < eps * (Fintype.card Z : ℝ) := by
        linarith [Nat.ceil_lt_add_one (a := eps * (Fintype.card Z : ℝ)) (by linarith)]
      exact exists_maximal_subset_family_core hZ hM2 hMZ hk1 hkM rfl hlam1 heps0 heps1
        hM_upper hM_lower hRHS

end AhlswedeDueckPacking

/-! ### Gilbert Bound for Constant-Weight Binary Sequences -/

section ConstantWeightGilbert

private lemma card_constWeightOverlapBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S d : ℕ} (hdS : d ≤ S) {x : ι → Bool} (hx : x ∈ constWeightBoolVectors ι S) :
    ((constWeightBoolVectors ι S).filter
      fun y ↦ S - d < (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card).card =
      ∑ i ∈ Finset.range d, S.choose i * (Fintype.card ι - S).choose i := by
  let A := BooleanFunction.boolSupport x
  have hAx : A.card = S := mem_constWeightBoolVectors.mp hx
  let ball := (constWeightBoolVectors ι S).filter
    fun y ↦ S - d < (A ∩ BooleanFunction.boolSupport y).card
  let fiber : ℕ → Finset (ι → Bool) := fun i ↦
    (constWeightBoolVectors ι S).filter fun y ↦ (A \ BooleanFunction.boolSupport y).card = i
  have hball_eq : ball = (Finset.range d).biUnion fiber := by
    ext y
    simp only [ball, fiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      mem_constWeightBoolVectors]
    constructor
    · rintro ⟨hy, hgt⟩
      have hpart := Finset.card_inter_add_card_sdiff A (BooleanFunction.boolSupport y)
      rw [hAx] at hpart
      refine ⟨(A \ BooleanFunction.boolSupport y).card, by omega, hy, rfl⟩
    · rintro ⟨i, hi, hy, heq⟩
      have hpart := Finset.card_inter_add_card_sdiff A (BooleanFunction.boolSupport y)
      rw [hAx, heq] at hpart
      exact ⟨hy, by omega⟩
  have hdisj : ((Finset.range d : Finset ℕ) : Set ℕ).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    change Disjoint (fiber i) (fiber j)
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [fiber, Finset.mem_filter] at hyi hyj
    exact hij (hyi.2.symm.trans hyj.2)
  have hcard_fiber : ∀ i ∈ Finset.range d,
      (fiber i).card = S.choose i * (Fintype.card ι - S).choose i := by
    intro i hi
    have hiS : i ≤ S := (Finset.mem_range.mp hi).le.trans hdS
    let eIso := (BooleanFunction.boolSupportOrderIso ι).toEquiv
    let target := (Finset.univ.powersetCard S).filter fun B ↦ (A \ B).card = i
    have himg : (fiber i).map eIso.toEmbedding = target := by
      ext B
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
        BooleanFunction.boolSupportOrderIso_apply, fiber, target, Finset.mem_filter,
        mem_constWeightBoolVectors, Finset.mem_powersetCard, Finset.subset_univ, true_and, eIso]
      constructor
      · rintro ⟨y, ⟨hyS, hyi⟩, rfl⟩
        exact ⟨hyS, hyi⟩
      · rintro ⟨hBS, hAB⟩
        refine ⟨(BooleanFunction.boolSupportOrderIso ι).symm B, ?_,
          (BooleanFunction.boolSupportOrderIso ι).apply_symm_apply B⟩
        have hsupp :
            BooleanFunction.boolSupport ((BooleanFunction.boolSupportOrderIso ι).symm B) = B := by
          simpa only [BooleanFunction.boolSupportOrderIso_apply] using
            (BooleanFunction.boolSupportOrderIso ι).apply_symm_apply B
        rw [hsupp]
        exact ⟨hBS, hAB⟩
    have hmap_card : ((fiber i).map eIso.toEmbedding).card = (fiber i).card := Finset.card_map _
    rw [← hmap_card, himg]
    exact card_powersetCard_filter_sdiff_card A hAx hiS
  change ball.card = _
  rw [hball_eq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl hcard_fiber

/-- **Gilbert bound for constant-weight binary sequences**: for any finite index type `ι` and
integers `1 ≤ d ≤ S ≤ Fintype.card ι`, there exists a constant-weight family
`G : Finset (ι → Bool)` of weight-`S` vectors with pairwise support intersection at most `S - d`
satisfying `(Fintype.card ι).choose S ≤
G.card * ∑ i ∈ Finset.range d, S.choose i * (Fintype.card ι - S).choose i`. -/
theorem exists_constWeight_packing_card_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {S d : ℕ}
    (_hS : S ≤ Fintype.card ι) (hd1 : 1 ≤ d) (hdS : d ≤ S) :
    ∃ G : Finset (ι → Bool),
      (∀ x ∈ G, (BooleanFunction.boolSupport x).card = S) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y →
        (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ S - d) ∧
      (Fintype.card ι).choose S ≤
        G.card * ∑ i ∈ Finset.range d, S.choose i * (Fintype.card ι - S).choose i := by
  let U := constWeightBoolVectors ι S
  let F : Finset (Finset (ι → Bool)) :=
    U.powerset.filter fun G ↦ ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ S - d
  have hF_empty : ∅ ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self]
  obtain ⟨G, hGF, hGmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF_empty⟩
  have hGF' := Finset.mem_filter.mp hGF
  have hGU : G ⊆ U := Finset.mem_powerset.mp hGF'.1
  have hGsep : ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ S - d := hGF'.2
  let overlapBall : (ι → Bool) → Finset (ι → Bool) := fun x ↦
    U.filter fun y ↦ S - d < (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card
  have hcov : U ⊆ G.biUnion overlapBall := by
    intro y hyU
    by_cases hyG : y ∈ G
    · rw [Finset.mem_biUnion]
      refine ⟨y, hyG, Finset.mem_filter.mpr ⟨hyU, ?_⟩⟩
      have hyS : (BooleanFunction.boolSupport y).card = S := mem_constWeightBoolVectors.mp hyU
      rw [Finset.inter_self, hyS]
      omega
    · have hins_not : insert y G ∉ F := fun hins ↦ by
        have hle := hGmax (insert y G) hins
        rw [Finset.card_insert_of_notMem hyG] at hle
        omega
      have hins_sub : insert y G ∈ U.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hyU, hGU⟩)
      simp only [F, Finset.mem_filter, hins_sub, true_and, not_forall, not_le] at hins_not
      rcases hins_not with ⟨a, ha, b, hb, hne, hgt⟩
      rcases Finset.mem_insert.mp ha with rfl | haG
      · rcases Finset.mem_insert.mp hb with rfl | hbG
        · exact False.elim (hne rfl)
        · rw [Finset.mem_biUnion]
          refine ⟨b, hbG, Finset.mem_filter.mpr ⟨hyU, ?_⟩⟩
          rwa [Finset.inter_comm]
      · rcases Finset.mem_insert.mp hb with rfl | hbG
        · rw [Finset.mem_biUnion]
          exact ⟨a, haG, Finset.mem_filter.mpr ⟨hyU, hgt⟩⟩
        · exact False.elim (by have := hGsep a haG b hbG hne; omega)
  refine ⟨G, fun x hx ↦ mem_constWeightBoolVectors.mp (hGU hx), hGsep, ?_⟩
  calc
    (Fintype.card ι).choose S = U.card := (card_constWeightBoolVectors S).symm
    _ ≤ (G.biUnion overlapBall).card := Finset.card_le_card hcov
    _ ≤ ∑ x ∈ G, (overlapBall x).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ G, ∑ i ∈ Finset.range d, S.choose i * (Fintype.card ι - S).choose i := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact card_constWeightOverlapBall hdS (hGU hx)
    _ = G.card * ∑ i ∈ Finset.range d, S.choose i * (Fintype.card ι - S).choose i := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma choose_mono_le_half {T i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ T) :
    T.choose i ≤ T.choose j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  revert hj
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hj
    have hstep_pos : 0 < i + k + 1 := Nat.succ_pos _
    have hle : i + k + 1 ≤ T - (i + k) := by omega
    have hchoose := Nat.choose_succ_right_eq T (i + k)
    have hmul : (i + k + 1) * T.choose (i + k) ≤ (i + k + 1) * T.choose (i + k + 1) := by
      calc
        (i + k + 1) * T.choose (i + k) ≤ (T - (i + k)) * T.choose (i + k) :=
          Nat.mul_le_mul_right _ hle
        _ = (i + k + 1) * T.choose (i + k + 1) := by rw [mul_comm, ← hchoose, mul_comm]
    have h1 : T.choose (i + k) ≤ T.choose (i + k + 1) := Nat.le_of_mul_le_mul_left hmul hstep_pos
    have h2 : T.choose i ≤ T.choose (i + k) := ih (by omega)
    rw [← add_assoc]
    exact h2.trans h1

/-- **Graham–Sloane / Zhu–Frey constant-weight overlap family bound**: for any finite index type
`ι`, weight `1 ≤ S` with `2 * S ≤ Fintype.card ι`, and overlap fraction `α ∈ (0, 1]`, there exists
a weight-`S` family `G : Finset (ι → Bool)` whose distinct codewords have support intersection at
most `α * S` and whose cardinality satisfies
`logb 2 ((Fintype.card ι).choose S) - logb 2 ((Fintype.card ι).choose (⌈(1 - α) * S⌉₊ - 1)) - S`
`≤ logb 2 G.card`. -/
theorem exists_constWeight_overlap_family {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℕ}
    (hS : 1 ≤ S) (h2S : 2 * S ≤ Fintype.card ι) {α : ℝ} (_hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Finset (ι → Bool),
      (∀ x ∈ G, (BooleanFunction.boolSupport x).card = S) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y →
        ((BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card : ℝ) ≤ α * S) ∧
      Real.logb 2 ((Fintype.card ι).choose S) -
          Real.logb 2 ((Fintype.card ι).choose (⌈(1 - α) * S⌉₊ - 1)) - (S : ℝ) ≤
        Real.logb 2 G.card := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · refine ⟨constWeightBoolVectors ι S, fun x hx ↦ mem_constWeightBoolVectors.mp hx, ?_, ?_⟩
    · intro x hx y _ _
      have hxS : (BooleanFunction.boolSupport x).card = S := mem_constWeightBoolVectors.mp hx
      have hinter : (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ S :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hxS
      simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hinter
    · simp only [sub_self, zero_mul, Nat.ceil_zero, Nat.zero_sub, Nat.choose_zero_right,
        Nat.cast_one, Real.logb_one, sub_zero, card_constWeightBoolVectors]
      linarith [Nat.cast_nonneg (α := ℝ) S]
  · set T := Fintype.card ι
    change 2 * S ≤ T at h2S
    set d := ⌈(1 - α) * (S : ℝ)⌉₊
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hd1 : 1 ≤ d := Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hα_lt) hS_pos)
    have hdS : d ≤ S := by
      apply Nat.ceil_le.mpr
      have : (1 - α) * (S : ℝ) < 1 * (S : ℝ) := mul_lt_mul_of_pos_right (by linarith) hS_pos
      linarith
    have hST : S ≤ T := by omega
    obtain ⟨G, hGwt, hGsep, hGcard⟩ := exists_constWeight_packing_card_ge hST hd1 hdS
    refine ⟨G, hGwt, ?_, ?_⟩
    · intro x hx y hy hne
      have hsep_nat :
          (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ S - d :=
        hGsep x hx y hy hne
      have hceil : (1 - α) * (S : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
      have hcast : ((S - d : ℕ) : ℝ) = (S : ℝ) - (d : ℝ) := Nat.cast_sub hdS
      have hle_real : ((BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card : ℝ) ≤
          ((S - d : ℕ) : ℝ) := Nat.cast_le.mpr hsep_nat
      linarith
    · have hsum_bound :
          ∑ i ∈ Finset.range d, S.choose i * (T - S).choose i ≤
            2 ^ S * T.choose (d - 1) := by
        have hterm : ∀ i ∈ Finset.range d,
            S.choose i * (T - S).choose i ≤ S.choose i * T.choose (d - 1) := by
          intro i hi
          have hid : i < d := Finset.mem_range.mp hi
          have h1 : (T - S).choose i ≤ T.choose i := Nat.choose_le_choose _ (Nat.sub_le T S)
          have h2 : T.choose i ≤ T.choose (d - 1) :=
            choose_mono_le_half (Nat.le_pred_of_lt hid) (by omega)
          exact Nat.mul_le_mul_left _ (h1.trans h2)
        have hsum_choose : ∑ i ∈ Finset.range d, S.choose i ≤ 2 ^ S := by
          calc
            ∑ i ∈ Finset.range d, S.choose i ≤ ∑ i ∈ Finset.range (S + 1), S.choose i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ_of_le hdS))
            _ = 2 ^ S := Nat.sum_range_choose S
        calc
          ∑ i ∈ Finset.range d, S.choose i * (T - S).choose i
            ≤ ∑ i ∈ Finset.range d, S.choose i * T.choose (d - 1) := Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range d, S.choose i) * T.choose (d - 1) := by rw [Finset.sum_mul]
          _ ≤ 2 ^ S * T.choose (d - 1) := Nat.mul_le_mul_right _ hsum_choose
      have hnat_bound : T.choose S ≤ G.card * (2 ^ S * T.choose (d - 1)) :=
        hGcard.trans (Nat.mul_le_mul_left _ hsum_bound)
      have hT_choose_S_pos : 0 < T.choose S := Nat.choose_pos hST
      have hd_pred_le : d - 1 ≤ T := (Nat.sub_le d 1).trans (hdS.trans hST)
      have hT_choose_d_pos : 0 < T.choose (d - 1) := Nat.choose_pos hd_pred_le
      have hG_pos : 0 < G.card := by
        by_contra hG0
        have hGzero : G.card = 0 := by omega
        rw [hGzero, zero_mul] at hnat_bound
        omega
      have hreal_bound : ((T.choose S : ℕ) : ℝ) ≤
          (G.card : ℝ) * ((2 : ℝ) ^ S * ((T.choose (d - 1) : ℕ) : ℝ)) := by
        exact_mod_cast hnat_bound
      have hlog : Real.logb 2 (T.choose S) ≤
          Real.logb 2 ((G.card : ℝ) * ((2 : ℝ) ^ S * (T.choose (d - 1) : ℝ))) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal_bound
      have hG_real_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_pos
      have hTd_real_pos : (0 : ℝ) < (T.choose (d - 1) : ℝ) := Nat.cast_pos.mpr hT_choose_d_pos
      rw [Real.logb_mul hG_real_pos.ne' (by positivity),
        Real.logb_mul (by positivity) hTd_real_pos.ne',
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      linarith

end ConstantWeightGilbert

/-! ### Concrete Non-Vacuous Witnesses -/

section Witnesses

/-- Concrete `Fin 7` witness for `exists_maximal_subset_family` at `lam = 1 / 3` and `eps = 1 / 7`,
producing at least `3` singleton subsets of `Fin 7` with zero pairwise intersection. -/
theorem maximal_subset_family_fin_seven_witness :
    ∃ (N : ℕ) (A : Fin N → Finset (Fin 7)),
      3 ≤ N ∧
      (∀ i, (A i).card = 1) ∧
      (∀ i j, i ≠ j → ((A i ∩ A j).card : ℝ) < (1 / 3 : ℝ) * 1) := by
  have hZ : 6 < Fintype.card (Fin 7) := by decide
  have hepsZ : 1 ≤ (1 / 7 : ℝ) * Fintype.card (Fin 7) := by
    rw [Fintype.card_fin]
    norm_num
  have hM : ⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ = 1 := by
    rw [Fintype.card_fin]
    norm_num
  have hk : ⌈(1 / 3 : ℝ) * (⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ : ℝ)⌉₊ = 1 := by
    rw [hM, Nat.cast_one, mul_one]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨N, A, hcard, hinter, hN⟩ :=
    exists_maximal_subset_family hZ (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 7)
      (by norm_num : (1 / 7 : ℝ) < 1 / 6) hepsZ
  change ∀ i, (A i).card = ⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ at hcard
  change ∀ i j, i ≠ j →
    ((A i ∩ A j).card : ℝ) < (1 / 3 : ℝ) * ⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ at hinter
  rw [hM] at hcard hinter
  change (⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊.choose
      ⌈(1 / 3 : ℝ) * (⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ : ℝ)⌉₊ : ℝ)⁻¹ *
      (⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ : ℝ)⁻¹ *
      ((1 - (1 / 7 : ℝ)) / (2 * (1 / 7 : ℝ))) ^
        ⌈(1 / 3 : ℝ) * (⌈(1 / 7 : ℝ) * (Fintype.card (Fin 7) : ℝ)⌉₊ : ℝ)⌉₊ ≤ (N : ℝ) at hN
  rw [hk, hM] at hN
  norm_num at hN
  refine ⟨N, A, by exact_mod_cast hN, hcard, ?_⟩
  simpa only [Nat.cast_one] using hinter

/-- Concrete `Fin 4` weight-`2` witness for `exists_constWeight_packing_card_ge` with `S = 2` and
`d = 2`, exhibiting an explicit disjoint pair and verifying the Gilbert lower bound `2 ≤ G.card`. -/
theorem constWeight_packing_fin_four_witness :
    let v₁ : Fin 4 → Bool := ![true, true, false, false]
    let v₂ : Fin 4 → Bool := ![false, false, true, true]
    let G : Finset (Fin 4 → Bool) := {v₁, v₂}
    (G ⊆ constWeightBoolVectors (Fin 4) 2) ∧
      G.card = 2 ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y →
        (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ 0) ∧
      (∃ H : Finset (Fin 4 → Bool),
        (∀ x ∈ H, (BooleanFunction.boolSupport x).card = 2) ∧
        (∀ x ∈ H, ∀ y ∈ H, x ≠ y →
          (BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card ≤ 0) ∧
        2 ≤ H.card) := by
  have hv₁ :
      (BooleanFunction.boolSupport (![true, true, false, false] : Fin 4 → Bool)).card = 2 := by
    decide
  have hv₂ :
      (BooleanFunction.boolSupport (![false, false, true, true] : Fin 4 → Bool)).card = 2 := by
    decide
  have hne : (![true, true, false, false] : Fin 4 → Bool) ≠ ![false, false, true, true] := by
    decide
  have hdisj : (BooleanFunction.boolSupport (![true, true, false, false] : Fin 4 → Bool) ∩
      BooleanFunction.boolSupport (![false, false, true, true] : Fin 4 → Bool)).card = 0 := by
    decide
  obtain ⟨H, hHwt, hHsep, hHcard⟩ :=
    exists_constWeight_packing_card_ge (ι := Fin 4) (S := 2) (d := 2)
      (by decide) (by decide) (by decide)
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  have h5 : ∑ i ∈ Finset.range 2, (2 : ℕ).choose i * (4 - 2).choose i = 5 := by decide
  rw [Fintype.card_fin, h42, h5] at hHcard
  have hH2 : 2 ≤ H.card := by omega
  refine ⟨?_, ?_, ?_, ⟨H, hHwt, hHsep, hH2⟩⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [mem_constWeightBoolVectors, hv₁, hv₂]
  · exact Finset.card_pair hne
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hdisj.le
    · rw [Finset.inter_comm, hdisj]
    · exact False.elim (hxy rfl)

/-- Concrete `Fin 4` weight-`2` witness for `exists_constWeight_overlap_family` at `α = 1 / 2`,
showing joint satisfiability and forcing `2 ≤ G.card` directly from the positive logarithmic
lower bound `Real.logb 2 6 - 2 > 0`. -/
theorem constWeight_overlap_family_fin_four_witness :
    ∃ G : Finset (Fin 4 → Bool),
      (∀ x ∈ G, (BooleanFunction.boolSupport x).card = 2) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y →
        ((BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y).card : ℝ) ≤
          (1 / 2 : ℝ) * 2) ∧
      2 ≤ G.card ∧
      Real.logb 2 6 - 2 ≤ Real.logb 2 G.card := by
  obtain ⟨G, hGwt, hGsep, hGlog⟩ :=
    exists_constWeight_overlap_family (ι := Fin 4) (S := 2)
      (by decide) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hceil : ⌈(1 - (1 / 2 : ℝ)) * (2 : ℕ)⌉₊ - 1 = 0 := by norm_num
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  rw [Fintype.card_fin, h42, hceil, Nat.choose_zero_right] at hGlog
  norm_num [Real.logb_one, Nat.cast_ofNat] at hGlog
  have hlog4_lt_log6 : 2 < Real.logb 2 6 := by
    have h4 : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    have hlt : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) < Real.logb 2 6 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hG2 : 2 ≤ G.card := by
    by_contra hlt
    push Not at hlt
    have hle1 : G.card = 0 ∨ G.card = 1 := by omega
    rcases hle1 with h0 | h1
    · rw [h0, Nat.cast_zero, Real.logb_zero] at hGlog
      linarith
    · rw [h1, Nat.cast_one, Real.logb_one] at hGlog
      linarith
  exact ⟨G, hGwt, hGsep, hG2, by linarith⟩

end Witnesses

end InformationTheory
