module

public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.BinaryInstanceDecoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.BoundedCardinality
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.DynamicProgramming
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Equal-Weight Sorting Algorithm and Multi-Item DP/Enumeration/Sorting Witness

Exact sorting-based polynomial-time algorithms (`Optimization.equalWeightPackSol`,
`Optimization.equalWeightCoverSol`) for minimum-cost maximal packing and maximum-profit minimal
cover on equal-weight instances, together with a concrete multi-item benchmark witness verifying
exact DP, bounded-cardinality enumeration, and equal-weight solvers simultaneously.

## Main declarations

- **Equal-weight solvers**: `Optimization.equalWeightPackSol`,
  `Optimization.equalWeightPackSol_def`, `Optimization.equalWeightCoverSol`,
  `Optimization.equalWeightCoverSol_def`.
- **Correctness & exact optimality**: `Optimization.isMaximalPacking_equalWeightPackSol`,
  `Optimization.totalValue_equalWeightPackSol_eq`,
  `Optimization.isMinimalCover_equalWeightCoverSol`,
  `Optimization.totalValue_equalWeightCoverSol_eq`.
- **Polynomial-time computability**: `Optimization.computableInPolyTime_equalWeightPackSol`,
  `Optimization.computableInPolyTime_equalWeightCoverSol`.
- **Concrete multi-item benchmark**: `Optimization.dynamicProgramming_witness`.
-/

public section

namespace Optimization

open Computability PaperLib.Computability.Complexity.MaxKCover

section PolyTimeHelpers
private abbrev idB : List Bool → List Bool := id

private abbrev PackInst := ExtremalKnapsackInstance

private abbrev encPack : PackInst → List Bool := encodeExtremalKnapsackTuple

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pbinAdd {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinSub {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binSub (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binSub

private lemma pbinDiv {f g : α → List Bool} (hf : ComputableInPolyTime ea idB f)
    (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binDiv (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binDiv
end PolyTimeHelpers

/-! ### Section 1: Equal-Weight Sorting Algorithm -/

section EqualWeight

/-- Exact sorting-based witness for minimum-cost maximal packing with equal weights: selects the
`min n (c / w₀)` lowest-value items (or all `n` items if `w₀ = 0`). -/
def equalWeightPackSol (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) : Finset (Fin n) :=
  let k := if h : 0 < n then let w₀ := w ⟨0, h⟩; if w₀ = 0 then n else min n (c / w₀) else 0
  (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image (itemAtRank v)

/-- Definitional unfolding lemma for `Optimization.equalWeightPackSol`. -/
lemma equalWeightPackSol_def (n : ℕ) (w v : Fin n → ℕ) (c : ℕ) :
    equalWeightPackSol n w v c =
      let k := if h : 0 < n then let w₀ := w ⟨0, h⟩; if w₀ = 0 then n else min n (c / w₀) else 0
      (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image (itemAtRank v) := by
  unfold equalWeightPackSol; rfl

/-- Exact sorting-based witness for maximum-profit minimal cover with equal weights: selects the
`min n ⌈d / w₀⌉` highest-value items (`∅` when `d = 0` or `w₀ = 0`). -/
def equalWeightCoverSol (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) : Finset (Fin n) :=
  let m := if d = 0 then 0 else if h : 0 < n then
    let w₀ := w ⟨0, h⟩; if w₀ = 0 then 0 else min n ((d + w₀ - 1) / w₀) else 0
  (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image (itemAtRank v)

/-- Definitional unfolding lemma for `Optimization.equalWeightCoverSol`. -/
lemma equalWeightCoverSol_def (n : ℕ) (w v : Fin n → ℕ) (d : ℕ) :
    equalWeightCoverSol n w v d =
      let m := if d = 0 then 0 else if h : 0 < n then
        let w₀ := w ⟨0, h⟩; if w₀ = 0 then 0 else min n ((d + w₀ - 1) / w₀) else 0
      (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).image (itemAtRank v) := by
  unfold equalWeightCoverSol; rfl

private lemma equalWeight_totalWeight {n : ℕ} (w : Fin n → ℕ) (w₀ : ℕ) (hw₀ : ∀ i, w i = w₀)
    (S : Finset (Fin n)) : totalWeight w S = S.card * w₀ := by
  rw [totalWeight_def, Finset.sum_congr rfl fun i _ ↦ hw₀ i, Finset.sum_const, smul_eq_mul]

private lemma card_suffix_fin {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1).card = m := by
  have hcomp : (Finset.univ.filter fun r : Fin n ↦ n - m ≤ r.1) =
      (Finset.univ.filter fun r : Fin n ↦ r.1 < n - m)ᶜ := by ext r; simp
  rw [hcomp, Finset.card_compl, Fintype.card_fin, card_fin_lt (n - m) (by omega)]; omega

private lemma sum_monotone_exchange {n : ℕ} (f : Fin n → ℕ) (hf : Monotone f)
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (piv : Fin n)
    (hA : ∀ r ∈ A \ B, r ≤ piv) (hB : ∀ r ∈ B \ A, piv ≤ r) :
    ∑ r ∈ A, f r ≤ ∑ r ∈ B, f r := by
  have hsdiff : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2; omega
  have h1 : ∑ r ∈ A \ B, f r ≤ (A \ B).card * f piv :=
    (Finset.sum_le_sum fun r hr ↦ hf (hA r hr)).trans (by simp)
  have h2 : (B \ A).card * f piv ≤ ∑ r ∈ B \ A, f r := by
    simpa [Finset.sum_const] using Finset.sum_le_sum fun r hr ↦ hf (hB r hr)
  have hAs : ∑ r ∈ A \ B, f r + ∑ r ∈ A ∩ B, f r = ∑ r ∈ A, f r := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hBs : ∑ r ∈ B \ A, f r + ∑ r ∈ A ∩ B, f r = ∑ r ∈ B, f r := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hsdiff] at h1; linarith

private lemma equalWeightPackSol_eq_image {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) (hn : 0 < n)
    (hw₀_pos : 0 < w ⟨0, hn⟩) :
    equalWeightPackSol n w v c =
      (Finset.univ.filter fun r : Fin n ↦ r.1 < min n (c / w ⟨0, hn⟩)).image (Tuple.sort v) := by
  rw [equalWeightPackSol_def, itemAtRank_eq_sort v]; simp [hn, Nat.ne_of_gt hw₀_pos]

private lemma equalWeightCoverSol_eq_image {n : ℕ} (w v : Fin n → ℕ) (d : ℕ) (hd0 : d ≠ 0)
    (hn : 0 < n) (hw₀_pos : 0 < w ⟨0, hn⟩) (hm_le : (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ ≤ n) :
    equalWeightCoverSol n w v d =
      (Finset.univ.filter fun r : Fin n ↦
        n - (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ ≤ r.1).image (Tuple.sort v) := by
  rw [equalWeightCoverSol_def, itemAtRank_eq_sort v]
  simp [hd0, hn, Nat.ne_of_gt hw₀_pos, min_eq_right hm_le]

/-- When all items have equal positive weight, `equalWeightPackSol n w v c` returns a maximal
packing. -/
theorem isMaximalPacking_equalWeightPackSol (n : ℕ) (w v : Fin n → ℕ)
    (heq : ∀ i j, w i = w j) (hw : ∀ i, 0 < w i) (c : ℕ) :
    IsMaximalPacking w c (equalWeightPackSol n w v c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [equalWeightPackSol_def, isMaximalPacking_iff]
  · have hw₀ : ∀ i, w i = w ⟨0, hn⟩ := fun i ↦ heq i ⟨0, hn⟩
    have hw₀_pos : 0 < w ⟨0, hn⟩ := hw ⟨0, hn⟩; set σ := Tuple.sort v
    have hsol := equalWeightPackSol_eq_image w v c hn hw₀_pos
    have hcard : (equalWeightPackSol n w v c).card = min n (c / w ⟨0, hn⟩) := by
      rw [hsol, Finset.card_image_of_injective _ σ.injective, card_fin_lt _ (min_le_left _ _)]
    have hkw_le : min n (c / w ⟨0, hn⟩) * w ⟨0, hn⟩ ≤ c :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self c _)
    refine ⟨by rw [equalWeight_totalWeight w _ hw₀, hcard]; exact hkw_le, fun j hj ↦ ?_⟩
    rw [equalWeight_totalWeight w _ hw₀, hcard, hw₀ j]
    by_cases hkn : c / w ⟨0, hn⟩ < n
    · rw [min_eq_right (le_of_lt hkn)]; have := Nat.lt_mul_div_succ c hw₀_pos; linarith
    · exact absurd (hsol ▸ Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [min_eq_left (by omega)]; exact (σ.symm j).2⟩,
        σ.apply_symm_apply j⟩) hj

/-- When all items have equal positive weight, `equalWeightPackSol n w v c` attains
`optMinMaxPackNat w v c`. -/
theorem totalValue_equalWeightPackSol_eq (n : ℕ) (w v : Fin n → ℕ)
    (heq : ∀ i j, w i = w j) (hw : ∀ i, 0 < w i) (c : ℕ) :
    totalValue v (equalWeightPackSol n w v c) = optMinMaxPackNat w v c := by
  have hmax := isMaximalPacking_equalWeightPackSol n w v heq hw c
  obtain ⟨Popt, hPopt, hvopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  refine le_antisymm ?_ (hvopt ▸ optMinMaxPackNat_le_of_isMaximalPacking w v c hmax)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [equalWeightPackSol_def]
  · have hw₀ : ∀ i, w i = w ⟨0, hn⟩ := fun i ↦ heq i ⟨0, hn⟩
    have hw₀_pos : 0 < w ⟨0, hn⟩ := hw ⟨0, hn⟩; set σ := Tuple.sort v
    have hsol := equalWeightPackSol_eq_image w v c hn hw₀_pos
    have hcard_opt : Popt.card = min n (c / w ⟨0, hn⟩) := by
      have h1 := hPopt.1; rw [equalWeight_totalWeight w _ hw₀] at h1
      have hle_k : Popt.card ≤ min n (c / w ⟨0, hn⟩) :=
        le_min (by simpa using Popt.card_le_univ) ((Nat.le_div_iff_mul_le hw₀_pos).mpr h1)
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Popt) (t := Finset.univ)
        (by simpa using (lt_of_le_of_ne hle_k hne).trans_le (min_le_left _ _))
      have h2 := hPopt.2 j hj.2; rw [equalWeight_totalWeight w _ hw₀, hw₀ j] at h2
      have h3 : (Popt.card + 1) * w ⟨0, hn⟩ ≤ min n (c / w ⟨0, hn⟩) * w ⟨0, hn⟩ :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : min n (c / w ⟨0, hn⟩) * w ⟨0, hn⟩ ≤ c :=
        (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self c _)
      linarith
    rw [hsol, totalValue_def, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, ← hvopt,
      totalValue_def]
    have hB_eq : Popt = (Popt.image σ.symm).image σ := by ext x; simp
    conv_rhs => rw [hB_eq, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
    rcases eq_or_ne (min n (c / w ⟨0, hn⟩)) n with hkn | hkn
    · have hU1 : (Finset.univ.filter fun r : Fin n ↦ r.1 < min n (c / w ⟨0, hn⟩)) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun r ↦ by simp [hkn]
      have hU2 : Popt.image σ.symm = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injective _ σ.symm.injective, Fintype.card_fin]; omega)
      rw [hU1, hU2]
    · refine sum_monotone_exchange (v ∘ σ) (Tuple.monotone_sort v)
        (by
          rw [card_fin_lt _ (min_le_left _ _),
            Finset.card_image_of_injective _ σ.symm.injective, hcard_opt])
        ⟨min n (c / w ⟨0, hn⟩), lt_of_le_of_ne (min_le_left _ _) hkn⟩
        (fun r hr ↦ Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2))
        fun r hr ↦ by
          have hrA := (Finset.mem_sdiff.mp hr).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrA
          exact Fin.le_def.mpr hrA

private lemma equalWeight_cover_card {n d w₀ : ℕ} (hd0 : d ≠ 0) (hw₀_pos : 0 < w₀)
    (hdn : d ≤ n * w₀) :
    let m := (d + w₀ - 1) / w₀
    m ≤ n ∧ 1 ≤ m ∧ d ≤ m * w₀ ∧ ∀ c' < m, c' * w₀ < d := by
  have hm_le : (d + w₀ - 1) / w₀ ≤ n :=
    (Nat.div_le_iff_le_mul_add_pred hw₀_pos).mpr (by rw [mul_comm]; omega)
  have hm_pos : 1 ≤ (d + w₀ - 1) / w₀ := (Nat.le_div_iff_mul_le hw₀_pos).mpr (by omega)
  have hmod := Nat.mod_lt (d + w₀ - 1) hw₀_pos; have hdm := Nat.div_add_mod (d + w₀ - 1) w₀
  refine ⟨hm_le, hm_pos, by rw [mul_comm w₀] at hdm; omega, fun c' hc' ↦ ?_⟩
  have hmul : (c' + 1) * w₀ ≤ ((d + w₀ - 1) / w₀) * w₀ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hmul; rw [mul_comm w₀] at hdm; omega

/-- When all items have equal positive weight and `d ≤ totalWeight w Finset.univ`,
`equalWeightCoverSol n w v d` returns a minimal cover. -/
theorem isMinimalCover_equalWeightCoverSol (n : ℕ) (w v : Fin n → ℕ)
    (heq : ∀ i j, w i = w j) (hw : ∀ i, 0 < w i) (d : ℕ)
    (hd : d ≤ totalWeight w Finset.univ) :
    IsMinimalCover w d (equalWeightCoverSol n w v d) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [equalWeightCoverSol_def, isMinimalCover_iff]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hd; omega
    · have hw₀ : ∀ i, w i = w ⟨0, hn⟩ := fun i ↦ heq i ⟨0, hn⟩
      have hw₀_pos : 0 < w ⟨0, hn⟩ := hw ⟨0, hn⟩
      have hdn : d ≤ n * w ⟨0, hn⟩ := by simpa [equalWeight_totalWeight w _ hw₀] using hd
      obtain ⟨hm_le, _, hmw_ge, hlt_w⟩ := equalWeight_cover_card hd0 hw₀_pos hdn
      set σ := Tuple.sort v; have hsol := equalWeightCoverSol_eq_image w v d hd0 hn hw₀_pos hm_le
      have hcard : (equalWeightCoverSol n w v d).card = (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ := by
        rw [hsol, Finset.card_image_of_injective _ σ.injective, card_suffix_fin _ hm_le]
      refine ⟨by rw [equalWeight_totalWeight w _ hw₀, hcard]; exact hmw_ge, fun j hj ↦ ?_⟩
      rw [totalWeight_erase w hj, equalWeight_totalWeight w _ hw₀, hcard, hw₀ j]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ ≠ 0)
        with ⟨m', hm'⟩
      rw [hm', Nat.succ_mul, Nat.add_sub_cancel]; exact hlt_w m' (by omega)

/-- When all items have equal positive weight and `d ≤ totalWeight w Finset.univ`,
`equalWeightCoverSol n w v d` attains `optMaxMinCoverNat w v d`. -/
theorem totalValue_equalWeightCoverSol_eq (n : ℕ) (w v : Fin n → ℕ)
    (heq : ∀ i j, w i = w j) (hw : ∀ i, 0 < w i) (d : ℕ)
    (hd : d ≤ totalWeight w Finset.univ) :
    totalValue v (equalWeightCoverSol n w v d) = optMaxMinCoverNat w v d := by
  have hmin := isMinimalCover_equalWeightCoverSol n w v heq hw d hd
  obtain ⟨Copt, hCopt, hvopt⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hd
  refine le_antisymm (hvopt ▸ le_optMaxMinCoverNat_of_isMinimalCover w v d hmin) ?_
  by_cases hd0 : d = 0
  · subst hd0
    have hCopt_e : Copt = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := hCopt.2 j hj; omega
    subst hCopt_e; rw [← hvopt]; exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hd; omega
    · have hw₀ : ∀ i, w i = w ⟨0, hn⟩ := fun i ↦ heq i ⟨0, hn⟩
      have hw₀_pos : 0 < w ⟨0, hn⟩ := hw ⟨0, hn⟩
      have hdn : d ≤ n * w ⟨0, hn⟩ := by simpa [equalWeight_totalWeight w _ hw₀] using hd
      obtain ⟨hm_le, _, hmw_ge, _⟩ := equalWeight_cover_card hd0 hw₀_pos hdn
      set σ := Tuple.sort v; have hsol := equalWeightCoverSol_eq_image w v d hd0 hn hw₀_pos hm_le
      have hcard_opt : Copt.card = (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ := by
        have h1 := hCopt.1; rw [equalWeight_totalWeight w _ hw₀] at h1
        have hge_m : (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ ≤ Copt.card :=
          (Nat.div_le_iff_le_mul_add_pred hw₀_pos).mpr (by rw [mul_comm]; omega)
        have hC_ne : Copt.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          have := hCopt.1; rw [hemp, totalWeight_empty] at this; omega
        obtain ⟨j, hj⟩ := hC_ne; have h2 := hCopt.2 j hj
        rw [totalWeight_erase w hj, equalWeight_totalWeight w _ hw₀, hw₀ j] at h2
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : Copt.card ≠ 0) with ⟨c', hc'⟩
        rw [hc', Nat.succ_mul, Nat.add_sub_cancel] at h2
        have hlt_m : c' < (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩ := by
          by_contra hge
          have := Nat.mul_le_mul_right (w ⟨0, hn⟩) (Nat.le_of_not_lt hge); omega
        omega
      rw [hsol, totalValue_def, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, ← hvopt,
        totalValue_def]
      have hB_eq : Copt = (Copt.image σ.symm).image σ := by ext x; simp
      conv_lhs => rw [hB_eq, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
      exact sum_monotone_exchange (v ∘ σ) (Tuple.monotone_sort v)
        (by rw [Finset.card_image_of_injective _ σ.symm.injective, card_suffix_fin _ hm_le,
          hcard_opt])
        ⟨n - (d + w ⟨0, hn⟩ - 1) / w ⟨0, hn⟩, by omega⟩
        (fun r hr ↦ by
          have hrA := (Finset.mem_sdiff.mp hr).2; simp at hrA
          exact Fin.le_def.mpr (by dsimp only; omega))
        fun r hr ↦ Fin.le_def.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2

end EqualWeight

/-! ### Section 2: Polynomial-Time Equal-Weight Solvers and Benchmark Witness -/

section EqualWeightComplexityAndWitness

private lemma mem_image_itemAtRank_lt_iff {n : ℕ} (v : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    i ∈ (Finset.univ.filter fun r : Fin n ↦ r.1 < k).image (itemAtRank v) ↔
      stableRank v i < k := by
  rw [itemAtRank_eq_sort v, stableRank_eq_sort_symm v i, Finset.mem_image]
  exact ⟨fun ⟨r, hr, hri⟩ ↦ by subst hri; simpa using (Finset.mem_filter.mp hr).2,
    fun hp ↦ ⟨(Tuple.sort v).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Equiv.apply_symm_apply _ _⟩⟩

private lemma mem_image_itemAtRank_le_iff {n : ℕ} (v : Fin n → ℕ) (m : ℕ) (i : Fin n) :
    i ∈ (Finset.univ.filter fun r : Fin n ↦ m ≤ r.1).image (itemAtRank v) ↔
      m ≤ stableRank v i := by
  rw [itemAtRank_eq_sort v, stableRank_eq_sort_symm v i, Finset.mem_image]
  exact ⟨fun ⟨r, hr, hri⟩ ↦ by subst hri; simpa using (Finset.mem_filter.mp hr).2,
    fun hp ↦ ⟨(Tuple.sort v).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Equiv.apply_symm_apply _ _⟩⟩

/-- Sorting-based equal-weight solver `equalWeightPackSol` is computable in polynomial time on
binary-encoded instances. -/
theorem computableInPolyTime_equalWeightPackSol :
    ComputableInPolyTime encodeExtremalKnapsackTuple encodeFinsetNat
      (fun x : ExtremalKnapsackInstance ↦
        (equalWeightPackSol x.1 x.2.1 x.2.2.1 x.2.2.2).map Fin.valEmbedding) := by
  let e1 := encodeProdList encPack unaryUnit
  have hL0 : ComputableInPolyTime encPack idB encPack :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime encPack unaryUnit (fun x ↦ x.1) := computableInPolyTime_n
  have hx1 : ComputableInPolyTime e1 encPack (fun p ↦ p.1) := pfst
  have hL1 : ComputableInPolyTime e1 idB (fun p ↦ encPack p.1) := pfst.comp hL0
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1) := pfst.comp hn0
  have hc1 := (hL1.prodMk (pconst 1)).comp computableInPolyTime_decodeTok
  have hw0_1 := (hL1.prodMk (pconst 2)).comp computableInPolyTime_decodeTok
  have hrk1 : ComputableInPolyTime e1 unaryUnit
      (fun p : PackInst × ℕ ↦ rankBits (encPack p.1) p.1.1 (2 + p.1.1) p.2) :=
    (((hx1.prodMk (padd (pconst 2) hn1)).prodMk psnd).comp computableInPolyTime_rankBits_gen)
  have hbit1 : ComputableInPolyTime e1 encodeBool _ :=
    ComputableInPolyTime.ite (plt (pconst 0) hn1)
      (ComputableInPolyTime.ite (pbinLe hw0_1 ((pconst 0).comp computableInPolyTime_binOfUnary))
        (pconst true)
        ((pbinLe (pbinDiv hc1 hw0_1) (hrk1.comp computableInPolyTime_binOfUnary)).not))
      (pconst false)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    (hn0.build_bool_list hbit1) fun x ↦ ?_
  ext i; rw [mem_decodeBoolListToFinsetNat_iff]
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  by_cases hi : i < x.1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
      List.getElem_map, List.getElem_range, Option.getD_some]
    have hrk : rankBits (encPack x) x.1 (2 + x.1) i = stableRank x.2.2.1 ⟨i, hi⟩ :=
      (rankBits_eq_stableRank x ⟨i, hi⟩).2
    have hmem_iff : (∃ a ∈ equalWeightPackSol x.1 x.2.1 x.2.2.1 x.2.2.2, a.1 = i) ↔
        (⟨i, hi⟩ : Fin x.1) ∈ equalWeightPackSol x.1 x.2.1 x.2.2.1 x.2.2.2 :=
      ⟨fun ⟨a, ha, hai⟩ ↦ (show a = ⟨i, hi⟩ from Fin.ext hai) ▸ ha, fun h ↦ ⟨⟨i, hi⟩, h, rfl⟩⟩
    rw [hmem_iff, equalWeightPackSol_def]; dsimp only; rw [mem_image_itemAtRank_lt_iff]
    have hn_pos : 0 < x.1 := by omega
    have hw0_tok : decodeTok (encPack x) 2 = encodeBinaryNat (x.2.1 ⟨0, hn_pos⟩) := by
      simpa using (decodeTok_encPack x).2.2.1 ⟨0, hn_pos⟩
    have hc_tok := (decodeTok_encPack x).2.1
    simp only [Function.comp_apply, hn_pos, ↓reduceDIte, decide_true, ↓reduceIte, hw0_tok, hc_tok,
      hrk, binLe_eq_decide, binVal_encodeBinaryNat, binVal_binOfUnary]
    by_cases hw0z : x.2.1 ⟨0, hn_pos⟩ = 0
    · simp [hw0z,
        (stableRank_eq_sort_symm x.2.2.1 ⟨i, hi⟩) ▸ ((Tuple.sort x.2.2.1).symm ⟨i, hi⟩).2]
    · simp only [hw0z, ↓reduceIte, not_le_of_gt (Nat.pos_of_ne_zero hw0z), decide_false,
        Bool.false_eq_true, binVal_binDiv, binVal_encodeBinaryNat, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le, lt_min_iff]
      have hst_lt : stableRank x.2.2.1 ⟨i, hi⟩ < x.1 := by
        rw [stableRank_eq_sort_symm]; exact ((Tuple.sort x.2.2.1).symm ⟨i, hi⟩).2
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hst_lt, h⟩⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]; intro a _ hai; omega

/-- Sorting-based equal-weight solver `equalWeightCoverSol` is computable in polynomial time on
binary-encoded instances. -/
theorem computableInPolyTime_equalWeightCoverSol :
    ComputableInPolyTime encodeExtremalKnapsackTuple encodeFinsetNat
      (fun x : ExtremalKnapsackInstance ↦
        (equalWeightCoverSol x.1 x.2.1 x.2.2.1 x.2.2.2).map Fin.valEmbedding) := by
  let e1 := encodeProdList encPack unaryUnit
  have hL0 : ComputableInPolyTime encPack idB encPack :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime encPack unaryUnit (fun x ↦ x.1) := computableInPolyTime_n
  have hx1 : ComputableInPolyTime e1 encPack (fun p ↦ p.1) := pfst
  have hL1 : ComputableInPolyTime e1 idB (fun p ↦ encPack p.1) := pfst.comp hL0
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.1.1) := pfst.comp hn0
  have hnBits1 := (hL1.prodMk (pconst 0)).comp computableInPolyTime_decodeTok
  have hd1 := (hL1.prodMk (pconst 1)).comp computableInPolyTime_decodeTok
  have hw0_1 := (hL1.prodMk (pconst 2)).comp computableInPolyTime_decodeTok
  have hrk1 : ComputableInPolyTime e1 unaryUnit
      (fun p : PackInst × ℕ ↦ rankBits (encPack p.1) p.1.1 (2 + p.1.1) p.2) :=
    (((hx1.prodMk (padd (pconst 2) hn1)).prodMk psnd).comp computableInPolyTime_rankBits_gen)
  have hq1 := pbinDiv
    (pbinSub (pbinAdd hd1 hw0_1) ((pconst 1).comp computableInPolyTime_binOfUnary)) hw0_1
  have hbit1 : ComputableInPolyTime e1 encodeBool _ :=
    ComputableInPolyTime.ite
      ((pbinLe hd1 ((pconst 0).comp computableInPolyTime_binOfUnary)).not.and
        ((plt (pconst 0) hn1).and
          (pbinLe hw0_1 ((pconst 0).comp computableInPolyTime_binOfUnary)).not))
      (ComputableInPolyTime.ite (pbinLe hnBits1 hq1) (pconst true)
        (pbinLe hnBits1 (pbinAdd (hrk1.comp computableInPolyTime_binOfUnary) hq1)))
      (pconst false)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    (hn0.build_bool_list hbit1) fun x ↦ ?_
  ext i; rw [mem_decodeBoolListToFinsetNat_iff]
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  by_cases hi : i < x.1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
      List.getElem_map, List.getElem_range, Option.getD_some]
    have hrk : rankBits (encPack x) x.1 (2 + x.1) i = stableRank x.2.2.1 ⟨i, hi⟩ :=
      (rankBits_eq_stableRank x ⟨i, hi⟩).2
    have hmem_iff : (∃ a ∈ equalWeightCoverSol x.1 x.2.1 x.2.2.1 x.2.2.2, a.1 = i) ↔
        (⟨i, hi⟩ : Fin x.1) ∈ equalWeightCoverSol x.1 x.2.1 x.2.2.1 x.2.2.2 :=
      ⟨fun ⟨a, ha, hai⟩ ↦ (show a = ⟨i, hi⟩ from Fin.ext hai) ▸ ha, fun h ↦ ⟨⟨i, hi⟩, h, rfl⟩⟩
    rw [hmem_iff, equalWeightCoverSol_def]; dsimp only; rw [mem_image_itemAtRank_le_iff]
    have hn_pos : 0 < x.1 := by omega
    have hw0_tok : decodeTok (encPack x) 2 = encodeBinaryNat (x.2.1 ⟨0, hn_pos⟩) := by
      simpa using (decodeTok_encPack x).2.2.1 ⟨0, hn_pos⟩
    have hd_tok := (decodeTok_encPack x).2.1
    have hn_tok := (decodeTok_encPack x).1
    have hst_lt : stableRank x.2.2.1 ⟨i, hi⟩ < x.1 := by
      rw [stableRank_eq_sort_symm]; exact ((Tuple.sort x.2.2.1).symm ⟨i, hi⟩).2
    by_cases hd0 : x.2.2.2 = 0
    · simp [hd0, hd_tok, binLe_eq_decide, binVal_binOfUnary, not_le_of_gt hst_lt]
    · by_cases hw0z : x.2.1 ⟨0, hn_pos⟩ = 0
      · simp [hd0, hn_pos, hw0z, hw0_tok, hd_tok, binLe_eq_decide, binVal_binOfUnary,
          not_le_of_gt hst_lt]
      · simp only [Function.comp_apply, hd0, ↓reduceIte, hn_pos, ↓reduceDIte, hw0z, hd_tok,
          hw0_tok, hn_tok, hrk, binLe_eq_decide, binVal_binDiv, binVal_binSub, binVal_binAdd,
          binVal_encodeBinaryNat, binVal_binOfUnary, not_le_of_gt (Nat.pos_of_ne_zero hd0),
          not_le_of_gt (Nat.pos_of_ne_zero hw0z), decide_false, Bool.not_false, decide_true,
          Bool.and_self]
        by_cases hq_ge : x.1 ≤ (x.2.2.2 + x.2.1 ⟨0, hn_pos⟩ - 1) / x.2.1 ⟨0, hn_pos⟩
        · simp [hq_ge]
        · simp only [min_eq_right (le_of_not_ge hq_ge), decide_eq_false_iff_not.mpr hq_ge,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]; intro a _ hai; omega

/-- Concrete multi-item non-vacuity benchmark verifying exact DP, bounded-cardinality, and
equal-weight solvers for minimum-cost maximal packing and maximum-profit minimal cover. -/
theorem dynamicProgramming_witness :
    let w : Fin 3 → ℕ := ![2, 3, 4]
    let v : Fin 3 → ℕ := ![5, 4, 3]
    let wEq : Fin 3 → ℕ := ![3, 3, 3]
    IsMaximalPacking w 5 (exactPackDPSol 3 w v 5) ∧
      exactPackDP 3 w v 5 = 3 ∧
      optMinMaxPackNat w v 5 = 3 ∧
      exactPackDPSol 3 w v 5 = {2} ∧
      boundedCardPackSol 1 3 w v 5 = {2} ∧
      IsMinimalCover w 5 (exactCoverDPSol 3 w v 5) ∧
      exactCoverDP 3 w v 5 = 9 ∧
      optMaxMinCoverNat w v 5 = 9 ∧
      exactCoverDPSol 3 w v 5 = {0, 1} ∧
      boundedCardCoverSol 2 3 w v 5 = {0, 1} ∧
      totalValue v (equalWeightPackSol 3 wEq v 7) = 7 ∧
      totalValue v (equalWeightCoverSol 3 wEq v 5) = 9 := by
  intro w v wEq
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hwEq : ∀ i j, wEq i = wEq j := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hwEq_pos : ∀ i, 0 < wEq i := fun i ↦ by fin_cases i <;> decide
  have hd : 5 ≤ totalWeight w Finset.univ := by simp [totalWeight_def, Fin.sum_univ_three, w]
  have hdEq : 5 ≤ totalWeight wEq Finset.univ := by
    simp [totalWeight_def, Fin.sum_univ_three, wEq]
  have hmax2 : IsMaximalPacking w 5 {2} := ⟨by simp [totalWeight_def, w], fun j hj ↦ by
    fin_cases j <;> simp_all [totalWeight_def, w]⟩
  have hpack_cases : ∀ P, IsMaximalPacking w 5 P → P = {2} ∨ P = {0, 1} := fun P ⟨hwt, hmx⟩ ↦ by
    by_cases h2 : (2 : Fin 3) ∈ P
    · refine Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun j hj ↦ ?_⟩)
      fin_cases j
      · have h02 : ({0, 2} : Finset (Fin 3)) ⊆ P :=
          Finset.insert_subset hj (Finset.singleton_subset_iff.mpr h2)
        have := Finset.sum_le_sum_of_subset h02 (f := w)
        simp [totalWeight_def, w] at hwt this; omega
      · have h12 : ({1, 2} : Finset (Fin 3)) ⊆ P :=
          Finset.insert_subset hj (Finset.singleton_subset_iff.mpr h2)
        have := Finset.sum_le_sum_of_subset h12 (f := w)
        simp [totalWeight_def, w] at hwt this; omega
      · rfl
    · refine Or.inr ?_; ext j; fin_cases j
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, true_or, iff_true]
        by_contra h0; have hmx0 := hmx 0 h0
        have hsub : P ⊆ {1} := fun k hk ↦ by fin_cases k <;> simp_all
        have hle := Finset.sum_le_sum_of_subset hsub (f := w)
        simp [totalWeight_def, w] at hmx0 hle; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk_one, Fin.reduceEq, or_true,
          iff_true]
        by_contra h1; have hmx1 := hmx 1 h1
        have hsub : P ⊆ {0} := fun k hk ↦ by fin_cases k <;> simp_all
        have hle := Finset.sum_le_sum_of_subset hsub (f := w)
        simp [totalWeight_def, w] at hmx1 hle; omega
      · simp [h2]
  have hopt_p : optMinMaxPackNat w v 5 = 3 := by
    apply le_antisymm
    · exact (optMinMaxPackNat_le_of_isMaximalPacking w v 5 hmax2).trans
        (by simp [totalValue_def, v])
    · obtain ⟨P, hP, hv⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw 5
      rw [← hv]; rcases hpack_cases P hP with rfl | rfl <;> simp [totalValue_def, v]
  have hdp_p : IsMaximalPacking w 5 (exactPackDPSol 3 w v 5) :=
    isMaximalPacking_exactPackDPSol 3 w v hw 5
  have htv_dp := totalValue_exactPackDPSol_eq 3 w v hw 5
  have hpDP : exactPackDP 3 w v 5 = 3 := by rw [htv_dp.2, hopt_p]
  have hpSol : exactPackDPSol 3 w v 5 = {2} := by
    rcases hpack_cases _ hdp_p with h | h
    · exact h
    · have := htv_dp.1; rw [h, hopt_p] at this; simp [totalValue_def, v] at this
  have hnot_max : ∀ S : Finset (Fin 3),
      S = ∅ ∨ S = {0} ∨ S = {1} → ¬IsMaximalPacking w 5 S := by
    rintro S (rfl | rfl | rfl) hS
    · have := hS.2 0 (by simp); simp [totalWeight_def, w] at this
    · have := hS.2 1 (by simp); simp [totalWeight_def, w] at this
    · have := hS.2 0 (by simp); simp [totalWeight_def, w] at this
  have hbPack : boundedCardPackSol 1 3 w v 5 = {2} := by
    have hdec0 : decodeBoundedSubset 1 3 0 = ({0} : Finset (Fin 3)) := by
      ext k; rw [decodeBoundedSubset_def]; fin_cases k <;> simp
    have hdec1 : decodeBoundedSubset 1 3 1 = ({1} : Finset (Fin 3)) := by
      ext k; rw [decodeBoundedSubset_def]; fin_cases k <;> simp
    have hdec2 : decodeBoundedSubset 1 3 2 = ({2} : Finset (Fin 3)) := by
      ext k; rw [decodeBoundedSubset_def]; fin_cases k <;> simp
    have hdec3 : decodeBoundedSubset 1 3 3 = (∅ : Finset (Fin 3)) := by
      ext k; rw [decodeBoundedSubset_def]; fin_cases k <;> simp
    rw [boundedCardPackSol_def]
    have hlist : (List.range ((3 + 1) ^ 1)).map (fun t ↦
        let S := decodeBoundedSubset 1 3 t
        if IsMaximalPacking w 5 S then some (totalValue v S, S) else none) =
        [none, none, some (totalValue v {2}, ({2} : Finset (Fin 3))), none] := by
      rw [show (3 + 1) ^ 1 = 4 by norm_num, List.range_succ, List.range_succ, List.range_succ,
        List.range_succ, List.range_zero]
      simp [hdec0, hdec1, hdec2, hdec3, hmax2,
        hnot_max _ (Or.inr (Or.inl rfl)), hnot_max _ (Or.inr (Or.inr rfl)),
        hnot_max _ (Or.inl rfl)]
    rw [hlist]; dsimp only
    rw [pickBestOpt_cons, pickBestOpt_cons, pickBestOpt_cons, pickBestOpt_cons,
      pickBestOpt_nil, betterOpt_def, betterOpt_def, betterOpt_def, betterOpt_def]
  have hmin01 : IsMinimalCover w 5 {0, 1} := ⟨by simp [totalWeight_def, w], fun j hj ↦ by
    fin_cases j
    · simp only [totalWeight_def, w]; decide
    · simp only [totalWeight_def, w]; decide
    · simp at hj⟩
  have hcov_le : ∀ C, IsMinimalCover w 5 C → C = {0, 1} ∨ totalValue v C ≤ 8 :=
    fun C ⟨_, hmn⟩ ↦ by
    by_cases h01 : ({0, 1} : Finset (Fin 3)) ⊆ C
    · refine Or.inl ?_
      have h2n : (2 : Fin 3) ∉ C := fun h2 ↦ by
        have hmn2 := hmn 2 h2
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ C.erase 2 := fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨by decide, h01 (by simp)⟩
          · exact Finset.mem_erase.mpr ⟨by decide, h01 (by simp)⟩
        have hle := Finset.sum_le_sum_of_subset hsub (f := w)
        simp [totalWeight_def, w] at hmn2 hle; omega
      ext k; fin_cases k
      · simp [h01 (by simp : (0 : Fin 3) ∈ _)]
      · simp [h01 (by simp : (1 : Fin 3) ∈ _)]
      · simp [h2n]
    · refine Or.inr ?_; have hsub : C ⊆ {0, 2} ∨ C ⊆ {1, 2} := by
        have : ¬ ((0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C) := fun ⟨h0, h1⟩ ↦
          h01 fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
        by_cases h0 : (0 : Fin 3) ∈ C
        · exact Or.inl fun k hk ↦ by fin_cases k <;> simp_all
        · exact Or.inr fun k hk ↦ by fin_cases k <;> simp_all
      rcases hsub with hs | hs <;> have := Finset.sum_le_sum_of_subset hs (f := v) <;>
        simp [totalValue_def, v] at this ⊢ <;> omega
  have hcov_card : ∀ C, IsMinimalCover w 5 C → C.card ≤ 2 := fun C ⟨_, hmn⟩ ↦ by
    by_contra hgt
    have hcard : C.card ≤ 3 := by simpa using C.card_le_univ
    have hfull : C = Finset.univ := Finset.eq_univ_of_card C (by simp; omega)
    have hmn2 := hmn 2 (by simp [hfull]); rw [hfull, totalWeight_def] at hmn2
    exact absurd (show ∑ i ∈ Finset.univ.erase (2 : Fin 3), (![2, 3, 4] : Fin 3 → ℕ) i < 5 from
      hmn2) (by decide)
  have hopt_c : optMaxMinCoverNat w v 5 = 9 := by
    apply le_antisymm
    · obtain ⟨C, hC, hv⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v 5 hd
      rw [← hv]; rcases hcov_le C hC with rfl | hle
      · simp [totalValue_def, v]
      · exact hle.trans (by omega)
    · exact (by simp [totalValue_def, v] : 9 ≤ totalValue v {0, 1}).trans
        (le_optMaxMinCoverNat_of_isMinimalCover w v 5 hmin01)
  have hdc_c := isMinimalCover_exactCoverDPSol 3 w v hw 5 hd
  have htv_dc := totalValue_exactCoverDPSol_eq 3 w v hw 5 hd
  have hcDP : exactCoverDP 3 w v 5 = 9 := by rw [htv_dc.2, hopt_c]
  have hcSol : exactCoverDPSol 3 w v 5 = {0, 1} := by
    rcases hcov_le _ hdc_c with h | h
    · exact h
    · have := htv_dc.1; rw [hopt_c] at this; omega
  have hbc_c := isMinimalCover_boundedCardCoverSol 2 3 w v hw 5 hd hcov_card
  have htv_bcc := totalValue_boundedCardCoverSol_eq 2 3 w v hw 5 hd hcov_card
  have hbCov : boundedCardCoverSol 2 3 w v 5 = {0, 1} := by
    rcases hcov_le _ hbc_c with h | h
    · exact h
    · rw [hopt_c] at htv_bcc; omega
  have heqP : totalValue v (equalWeightPackSol 3 wEq v 7) = 7 := by
    rw [totalValue_equalWeightPackSol_eq 3 wEq v hwEq hwEq_pos 7]
    have hmax12 : IsMaximalPacking wEq 7 {1, 2} := ⟨by simp [totalWeight_def, wEq], fun j hj ↦ by
      fin_cases j <;> simp_all [totalWeight_def, wEq]⟩
    apply le_antisymm
    · exact (optMinMaxPackNat_le_of_isMaximalPacking wEq v 7 hmax12).trans
        (by simp [totalValue_def, v])
    · obtain ⟨P, ⟨_, hmx⟩, hv⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat wEq v hwEq_pos 7
      rw [← hv]
      have hcard2 : 2 ≤ P.card := by
        by_contra hlt; have hsub : P.card ≤ 1 := by omega
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ∉ P := by
          by_contra hall; push Not at hall
          have hP_univ : P = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          have hcard3 : P.card = 3 := by simp [hP_univ]
          omega
        have hmxj := hmx j hj
        have hsum : totalWeight wEq P = 3 * P.card := by
          rw [totalWeight_def,
            Finset.sum_congr rfl fun k _ ↦ show wEq k = 3 by fin_cases k <;> rfl]
          simp [mul_comm]
        rw [hsum] at hmxj
        have hwj : wEq j = 3 := by fin_cases j <;> rfl
        omega
      have hcases : P = {0, 1} ∨ P = {0, 2} ∨ P = {1, 2} ∨ P = {0, 1, 2} := by
        by_cases h0 : (0 : Fin 3) ∈ P <;> by_cases h1 : (1 : Fin 3) ∈ P <;>
          by_cases h2 : (2 : Fin 3) ∈ P
        · exact Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> simp [h0, h1, h2])))
        · exact Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])
        · exact Or.inr (Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2]))
        · have : P = {0} := by ext k; fin_cases k <;> simp [h0, h1, h2]
          subst this; simp at hcard2
        · exact Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])))
        · have : P = {1} := by ext k; fin_cases k <;> simp [h0, h1, h2]
          subst this; simp at hcard2
        · have : P = {2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
          subst this; simp at hcard2
        · have : P = ∅ := by ext k; fin_cases k <;> simp [h0, h1, h2]
          subst this; simp at hcard2
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [totalValue_def, v]
  have heqC : totalValue v (equalWeightCoverSol 3 wEq v 5) = 9 := by
    rw [totalValue_equalWeightCoverSol_eq 3 wEq v hwEq hwEq_pos 5 hdEq]
    have hminEq : IsMinimalCover wEq 5 {0, 1} := ⟨by simp [totalWeight_def, wEq], fun j hj ↦ by
      fin_cases j
      · simp only [totalWeight_def, wEq]; decide
      · simp only [totalWeight_def, wEq]; decide
      · simp at hj⟩
    apply le_antisymm
    · obtain ⟨C, ⟨_, hmn⟩, hv⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat wEq v 5 hdEq
      rw [← hv]
      have h02 : C ⊆ {0, 1} ∨ totalValue v C ≤ 8 := by
        by_cases h2 : (2 : Fin 3) ∈ C
        · by_cases h01 : (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C
          · exfalso; have := hmn 2 h2
            have hsub : ({0, 1} : Finset (Fin 3)) ⊆ C.erase 2 := fun k hk ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [h01.1, h01.2]
            have hle := Finset.sum_le_sum_of_subset hsub (f := wEq)
            simp [totalWeight_def, wEq] at this hle; omega
          · refine Or.inr ?_; have : C ⊆ {0, 2} ∨ C ⊆ {1, 2} := by
              by_cases h0 : (0 : Fin 3) ∈ C
              · exact Or.inl fun k hk ↦ by fin_cases k <;> simp_all
              · exact Or.inr fun k hk ↦ by fin_cases k <;> simp_all
            rcases this with hs | hs <;> have := Finset.sum_le_sum_of_subset hs (f := v) <;>
              simp [totalValue_def, v] at this ⊢ <;> omega
        · exact Or.inl fun k hk ↦ by fin_cases k <;> simp_all
      rcases h02 with hs | hle
      · exact (Finset.sum_le_sum_of_subset hs (f := v)).trans (by simp [v])
      · exact hle.trans (by omega)
    · exact (by simp [totalValue_def, v] : 9 ≤ totalValue v {0, 1}).trans
        (le_optMaxMinCoverNat_of_isMinimalCover wEq v 5 hminEq)
  exact ⟨hdp_p, hpDP, hopt_p, hpSol, hbPack, hdc_c, hcDP, hopt_c, hcSol, hbCov, heqP, heqC⟩

end EqualWeightComplexityAndWitness

end Optimization
