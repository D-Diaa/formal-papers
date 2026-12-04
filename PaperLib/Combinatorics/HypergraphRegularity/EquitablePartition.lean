module

public import PaperLib.Combinatorics.HypergraphRegularity.EquitableComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equitable Polyadic Partition Refinement, Polyad Slicing, and Slicing-Within-Cells

Publicly re-exports `PaperLib.Combinatorics.HypergraphRegularity.EquitableComplex` (equitable
and exact-equitable partition families, complex-regularity equivalence, density partitions, and
simplex-counting bijections) and develops weighted and cell-aligned polyad slicing, top-level
extension (`PartitePartitionFamily.extendTop`), the exact-equitable partition refinement lemma,
and nontrivial equitable witnesses.

## Main declarations

* Polyad slicing: `isPolyadRegular_biUnion_sum`, `exists_polyad_weighted_slicing`,
  `exists_polyad_aligned_slicing`.
* Extension, bounds & refinement: `PartitePartitionFamily.extendVec`,
  `PartitePartitionFamily.revector`, `PartitePartitionFamily.extendTop`,
  `PartitePartitionFamily.exists_polyad_card_bounds`,
  `PartitePartitionFamily.exists_exactEquitable_refinement`.
* Witnesses: `PartitePartitionFamily.exists_equitable_witnesses`.
-/

public section

open Finset

namespace TauCeti

/-! ### Weighted polyad slicing and cell-aligned slicing -/

section PolyadSlicingHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_union_le_ep {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  linarith [sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    sum_nonneg (s := s ∩ t) fun x _ ↦ hf x]

private lemma sum_biUnion_le_ep {α β : Type*} [DecidableEq α] {s : Finset β}
    {t : β → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_ep hf).trans (add_le_add le_rfl ih)

/-- Finite disjoint union of `(δ i, d i, 1)`-polyad-regular hypergraphs is
`(∑ i ∈ s, δ i, ∑ i ∈ s, d i, 1)`-polyad-regular. -/
theorem isPolyadRegular_biUnion_sum {ι : Type*} {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {s : Finset ι} {δ d : ι → ℝ} {H : ι → Finset (Finset V)} {G : Finset (Finset V)}
    (hdisj : (s : Set ι).PairwiseDisjoint H) (hδ : ∀ i ∈ s, 0 ≤ δ i)
    (hreg : ∀ i ∈ s, IsPolyadRegular P₁ j (δ i) (d i) 1 (H i) G) :
    IsPolyadRegular P₁ j (∑ i ∈ s, δ i) (∑ i ∈ s, d i) 1 (s.biUnion H) G := by
  rw [isPolyadRegular_one_iff]; intro Q hQ hpos hge
  set KQ := polyadSupportedCliques P₁ j Q
  have hbi : s.biUnion H ∩ KQ = s.biUnion fun i ↦ H i ∩ KQ := by
    ext e; simp only [mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, h⟩, hq⟩ ↦ ⟨a, ha, h, hq⟩, fun ⟨a, ha, h, hq⟩ ↦ ⟨⟨a, ha, h⟩, hq⟩⟩
  have hdisj' : (s : Set ι).PairwiseDisjoint fun i ↦ H i ∩ KQ :=
    fun _ h1 _ h2 hne ↦ (hdisj h1 h2 hne).mono inter_subset_left inter_subset_left
  rw [hbi, card_biUnion hdisj', Nat.cast_sum, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ s).trans (sum_le_sum fun i hi ↦ ?_)
  exact isPolyadRegular_one_iff.mp (hreg i hi) Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (single_le_sum hδ hi) (Nat.cast_nonneg _)).trans hge

/-- **Weighted Polyad Slicing Lemma** (uniform for all `j ≥ 2`): if `H` is `(ε, d, 1)`-polyad-
regular on `G` (`0 < ε ≤ 1`), weights `w : Fin m → ℝ` satisfy `0 ≤ w i` and `∑ i, w i = 1`, and
`1 + m + #G < (3 / 2) * ε ^ 3 * #(polyadSupportedCliques P₁ j G)`, then `H ∩ K_j(G)` partitions
into `m` pairwise-disjoint `(3 * ε, w i * d, 1)`-regular pieces with `w i = 0 → part i = ∅`. -/
theorem exists_polyad_weighted_slicing {P₁ : Finpartition (univ : Finset V)} {j m : ℕ}
    {ε d : ℝ} {H G : Finset (Finset V)} {w : Fin m → ℝ}
    (hreg : IsPolyadRegular P₁ j ε d 1 H G) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : (∑ i : Fin m, w i) = 1)
    (hcard : (1 : ℝ) + (m : ℝ) + (#G : ℝ) <
      (3 / 2 : ℝ) * ε ^ 3 * (#(polyadSupportedCliques P₁ j G) : ℝ)) :
    ∃ part : Fin m → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (part a) (part b)) ∧
      univ.biUnion part = H ∩ polyadSupportedCliques P₁ j G ∧
      (∀ i : Fin m, IsPolyadRegular P₁ j (3 * ε) (w i * d) 1 (part i) G) ∧
      (∀ i : Fin m, w i = 0 → part i = ∅) := by
  classical
  set K := polyadSupportedCliques P₁ j G
  have hw1_le : ∀ c : Fin m, w c ≤ 1 := fun c ↦
    (single_le_sum (fun x _ ↦ hw0 x) (mem_univ c)).trans_eq hw1
  let μ : K → Fin (m + 1) → ℝ := fun e ↦
    Fin.lastCases (if e.1 ∈ H then 0 else 1) (fun c ↦ if e.1 ∈ H then w c else 0)
  have hμ_last : ∀ e : K, μ e (Fin.last m) = if e.1 ∈ H then 0 else 1 := fun _ ↦ Fin.lastCases_last
  have hμ_cast : ∀ (e : K) (c : Fin m), μ e c.castSucc = if e.1 ∈ H then w c else 0 :=
    fun _ c ↦ Fin.lastCases_castSucc c
  have hμ0 : ∀ e a, 0 ≤ μ e a := fun e ↦ Fin.lastCases
    (by rw [hμ_last]; split_ifs <;> norm_num)
    (fun c ↦ by rw [hμ_cast]; split_ifs <;> [exact hw0 c; exact le_rfl])
  have hμ1 : ∀ e : K, (∑ a : Fin (m + 1), μ e a) = 1 := fun e ↦ by
    rw [Fin.sum_univ_castSucc, hμ_last]; simp_rw [hμ_cast]; by_cases he : e.1 ∈ H <;> simp [he, hw1]
  let W : (K → Fin (m + 1)) → ℝ := fun ψ ↦ ∏ e : K, μ e (ψ e)
  have hW_sum : (∑ ψ : K → Fin (m + 1), W ψ) = 1 := by
    rw [← Fintype.prod_sum]; exact prod_eq_one fun e _ ↦ hμ1 e
  have hW0 : ∀ ψ, 0 ≤ W ψ := fun ψ ↦ prod_nonneg fun e _ ↦ hμ0 e (ψ e)
  let badQ (c : Fin m) (Q : Finset (Finset V)) : Finset (K → Fin (m + 1)) :=
    let SQ : Finset K := univ.filter fun e ↦ e.1 ∈ polyadSupportedCliques P₁ j Q
    if 3 * ε * (#K : ℝ) ≤ (#SQ : ℝ) then
      univ.filter fun ψ ↦ ε * (#SQ : ℝ) ≤
        |∑ e ∈ SQ, ((if ψ e = c.castSucc then (1 : ℝ) else 0) - (if e.1 ∈ H then w c else 0))|
    else ∅
  let allBad : Finset (K → Fin (m + 1)) :=
    (univ.filter fun ψ ↦ W ψ = 0) ∪ (univ.biUnion fun c ↦ G.powerset.biUnion (badQ c))
  have hbad_lt : (∑ ψ ∈ allBad, W ψ) < 1 := by
    have hzero : (∑ ψ ∈ univ.filter fun ψ ↦ W ψ = 0, W ψ) = 0 :=
      sum_eq_zero fun ψ hψ ↦ (mem_filter.mp hψ).2
    have hterm : ∀ c Q, (∑ ψ ∈ badQ c Q, W ψ) ≤ 2 * Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) :=
      fun c Q ↦ by
        simp only [badQ]
        set SQ : Finset K := univ.filter fun e ↦ e.1 ∈ polyadSupportedCliques P₁ j Q
        split_ifs with hbig
        · have htail := prod_hoeffding_tail μ hμ0 hμ1 (fun _ a ↦ a = c.castSucc) SQ hε0 hε1
          dsimp only at htail
          simp_rw [show ∀ e : K, (∑ a ∈ univ.filter (fun a : Fin (m + 1) ↦ a = c.castSucc), μ e a) =
              if e.1 ∈ H then w c else 0 from fun e ↦ by simp [filter_eq', hμ_cast]] at htail
          refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          have := mul_le_mul_of_nonneg_left hbig (sq_nonneg ε); linarith
        · rw [sum_empty]; positivity
    calc (∑ ψ ∈ allBad, W ψ)
        ≤ (∑ ψ ∈ univ.filter fun ψ ↦ W ψ = 0, W ψ) +
            ∑ ψ ∈ univ.biUnion (fun c ↦ G.powerset.biUnion (badQ c)), W ψ := sum_union_le_ep hW0
      _ ≤ 0 + ∑ c : Fin m, ∑ Q ∈ G.powerset, ∑ ψ ∈ badQ c Q, W ψ := by
          rw [hzero]; gcongr
          exact (sum_biUnion_le_ep hW0).trans (sum_le_sum fun _ _ ↦ sum_biUnion_le_ep hW0)
      _ ≤ ∑ _c : Fin m, ∑ _Q ∈ G.powerset, 2 * Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) := by
          rw [zero_add]; exact sum_le_sum fun c _ ↦ sum_le_sum fun Q _ ↦ hterm c Q
      _ = (2 : ℝ) * (m : ℝ) * (2 : ℝ) ^ #G * Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) := by
          simp only [sum_const, card_univ, Fintype.card_fin, card_powerset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]; ring
      _ < 1 := union_bound_lt_one hcard
  have ⟨ψ, hψ⟩ : ∃ ψ : K → Fin (m + 1), ψ ∉ allBad := by
    by_contra hall; push Not at hall
    rw [eq_univ_iff_forall.mpr hall, hW_sum] at hbad_lt; exact lt_irrefl 1 hbad_lt
  have hμ_pos : ∀ e : K, 0 < μ e (ψ e) := fun e ↦ by
    have hWpos : 0 < W ψ := lt_of_le_of_ne (hW0 ψ) (Ne.symm fun h0 ↦
      hψ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)))
    by_contra hle; push Not at hle
    exact hWpos.ne' (prod_eq_zero (mem_univ e) (le_antisymm hle (hμ0 e (ψ e))))
  have hsupp : ∀ e : K, e.1 ∈ H ↔ ψ e ≠ Fin.last m := fun e ↦
    ⟨fun heH hlast ↦ by have hp := hμ_pos e; rw [hlast, hμ_last] at hp; simp [heH] at hp,
     fun hne ↦ by_contra fun hnotH ↦ by
      obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.mpr hne
      have hp := hμ_pos e; rw [← hc, hμ_cast] at hp; simp [hnotH] at hp⟩
  let part : Fin m → Finset (Finset V) := fun c ↦
    K.filter fun e ↦ ∃ he : e ∈ K, ψ ⟨e, he⟩ = c.castSucc
  refine ⟨part, fun a b hab ↦ Finset.disjoint_left.mpr fun e ha hb ↦ by
      rcases (mem_filter.mp ha).2 with ⟨_, hpa⟩; rcases (mem_filter.mp hb).2 with ⟨_, hpb⟩
      exact hab (Fin.castSucc_injective _ (hpa.symm.trans hpb)), ?_, fun c ↦ ?_, fun c hwc ↦ ?_⟩
  · ext e; simp only [mem_biUnion, mem_univ, true_and, mem_inter, part, mem_filter]
    refine ⟨fun ⟨c, heK, _, hψc⟩ ↦ ⟨(hsupp ⟨e, heK⟩).mpr (hψc ▸ Fin.castSucc_ne_last c), heK⟩,
      fun ⟨heH, heK⟩ ↦ let ⟨c, hc⟩ := Fin.exists_castSucc_eq.mpr ((hsupp ⟨e, heK⟩).mp heH)
        ⟨c, heK, heK, hc.symm⟩⟩
  · rw [isPolyadRegular_one_iff]; intro Q hQ hpos hbig
    set KQ := polyadSupportedCliques P₁ j Q; set SQ : Finset K := univ.filter fun e ↦ e.1 ∈ KQ
    have hKQ_sub : KQ ⊆ K := polyadSupportedCliques_mono hQ
    have hcardSQ : #SQ = #KQ := card_bij (fun e _ ↦ e.1) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun e he ↦ ⟨⟨e, hKQ_sub he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    have hnot_bad : ψ ∉ badQ c Q := fun h ↦ hψ (mem_union_right _
      (mem_biUnion.mpr ⟨c, mem_univ c, mem_biUnion.mpr ⟨Q, mem_powerset.mpr hQ, h⟩⟩))
    have hbigSQ : 3 * ε * (#K : ℝ) ≤ (#SQ : ℝ) := by rwa [hcardSQ]
    dsimp only [badQ] at hnot_bad
    rw [show (univ.filter fun e : K ↦ e.1 ∈ KQ) = SQ from rfl] at hnot_bad
    simp only [hbigSQ, ite_true, mem_filter, mem_univ, true_and, not_le] at hnot_bad
    have hcount_p : (∑ e ∈ SQ, if ψ e = c.castSucc then (1 : ℝ) else 0) = (#(part c ∩ KQ) : ℝ) := by
      rw [sum_boole]; congr 1
      exact card_bij (fun e _ ↦ e.1)
        (fun e he ↦ mem_inter.mpr ⟨mem_filter.mpr ⟨e.2, e.2, (mem_filter.mp he).2⟩,
          (mem_filter.mp (mem_filter.mp he).1).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun e he ↦ let ⟨h1, h2⟩ := mem_inter.mp he
          ⟨⟨e, hKQ_sub h2⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2⟩,
            (mem_filter.mp h1).2.choose_spec⟩, rfl⟩
    have hcount_H : (∑ e ∈ SQ, if e.1 ∈ H then w c else 0) = w c * (#(H ∩ KQ) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; congr 2
      exact card_bij (fun e _ ↦ e.1)
        (fun e he ↦ mem_inter.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ let ⟨h1, h2⟩ := mem_inter.mp he
          ⟨⟨e, hKQ_sub h2⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2⟩, h1⟩, rfl⟩
    rw [sum_sub_distrib, hcount_p, hcount_H, hcardSQ] at hnot_bad
    have hposR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hpos
    have hdev_p : |(#(part c ∩ KQ) : ℝ) / (#KQ : ℝ) - w c * ((#(H ∩ KQ) : ℝ) / (#KQ : ℝ))| ≤ ε := by
      rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hposR, div_le_iff₀ hposR]
      exact hnot_bad.le
    have hdev_H : |(#(H ∩ KQ) : ℝ) / (#KQ : ℝ) - d| ≤ ε :=
      isPolyadRegular_one_iff.mp hreg Q hQ hpos <|
        (mul_le_mul_of_nonneg_right (by linarith : ε ≤ 3 * ε) (Nat.cast_nonneg _)).trans hbig
    have hmul : |w c * ((#(H ∩ KQ) : ℝ) / (#KQ : ℝ)) - w c * d| ≤ ε := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 c)]
      nlinarith [hw1_le c, abs_nonneg ((#(H ∩ KQ) : ℝ) / (#KQ : ℝ) - d)]
    linarith [abs_sub_le ((#(part c ∩ KQ) : ℝ) / (#KQ : ℝ))
      (w c * ((#(H ∩ KQ) : ℝ) / (#KQ : ℝ))) (w c * d)]
  · exact eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases (mem_filter.mp he).2 with ⟨heK, hψc⟩
      have hp := hμ_pos ⟨e, heK⟩; rw [hψc, hμ_cast] at hp; simp [hwc] at hp

private lemma exists_capped_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B : ℕ) :
    ∃ g : ι → ℕ, (∀ i ∈ s, g i ≤ f i) ∧ (∑ i ∈ s, g i) = min (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g', hg', hsum⟩ := ih (B - min (f a) B)
    refine ⟨Function.update g' a (min (f a) B), fun i hi ↦ ?_, ?_⟩
    · rcases mem_insert.mp hi with rfl | his
      · simp
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha)]; exact hg' i his
    · rw [sum_insert ha, Function.update_self, sum_insert ha,
        sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _, hsum]
      omega

/-- **Cell-Aligned Regular Slicing Helper**: given `H` which is `(ε_H, d_H, 1)`-regular on `G`
(`0 < d_H`), partitioned inside `K = polyadSupportedCliques P₁ j G` by pairwise-disjoint
`(ε_Z, d_Z r, 1)`-regular graphs `Z r` (`r ∈ B`), slices `H ∩ K` into `L ≥ 1` pairwise-disjoint
`(3 * (ε_H + 4 * #B * ε_Z), d_H / L, 1)`-regular pieces such that every piece is either a subset
of a single `Z r` (`r ∈ B`) or belongs to the leftover pool of total size at most
`((#B + 1) * (d_H / L) + 2 * (ε_H + 4 * #B * ε_Z)) * #K`. -/
theorem exists_polyad_aligned_slicing {P₁ : Finpartition (univ : Finset V)} {j s' L : ℕ}
    (hs' : 1 ≤ s') (hL : 1 ≤ L) {ε_H ε_Z d_H : ℝ} {d_Z : Fin s' → ℝ}
    {H G : Finset (Finset V)} {B : Finset (Fin s')} {Z : Fin s' → Finset (Finset V)}
    (hεH0 : 0 < ε_H) (hεZ0 : 0 < ε_Z) (hε_tot : ε_H + 4 * (#B : ℝ) * ε_Z ≤ 1)
    (hdH : 0 < d_H) (hdZ : ∀ r ∈ B, 0 ≤ d_Z r)
    (hregH : IsPolyadRegular P₁ j ε_H d_H 1 H G)
    (hdisjZ : (B : Set (Fin s')).PairwiseDisjoint Z)
    (hcovZ : B.biUnion (fun r ↦ Z r ∩ polyadSupportedCliques P₁ j G) =
      H ∩ polyadSupportedCliques P₁ j G)
    (hregZ : ∀ r ∈ B, IsPolyadRegular P₁ j ε_Z (d_Z r) 1 (Z r) G)
    (hcardZ : (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#G : ℝ) <
      (3 / 2 : ℝ) * (min ε_Z (ε_H + 4 * (#B : ℝ) * ε_Z)) ^ 3 *
        (#(polyadSupportedCliques P₁ j G) : ℝ)) :
    ∃ (part : Fin L → Finset (Finset V)) (lbl : Fin L → Fin s'),
      (Pairwise fun a b ↦ Disjoint (part a) (part b)) ∧
      univ.biUnion part = H ∩ polyadSupportedCliques P₁ j G ∧
      (∀ i : Fin L, IsPolyadRegular P₁ j (3 * (ε_H + 4 * (#B : ℝ) * ε_Z)) (d_H / (L : ℝ)) 1
        (part i) G) ∧
      (#((univ : Finset (Fin L)).biUnion fun i ↦ part i \ Z (lbl i)) : ℝ) ≤
        (((#B : ℝ) + 1) * (d_H / (L : ℝ)) + 2 * (ε_H + 4 * (#B : ℝ) * ε_Z)) *
          (#(polyadSupportedCliques P₁ j G) : ℝ) := by
  classical
  set K := polyadSupportedCliques P₁ j G; set ε_rem : ℝ := ε_H + 4 * (#B : ℝ) * ε_Z
  have hε_rem0 : 0 < ε_rem := by positivity
  have hKpos : 0 < #K := by
    by_contra h0; push Not at h0; rw [show #K = 0 by omega] at hcardZ
    have : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) + (#G : ℝ) := by positivity
    norm_num at hcardZ; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set q : ℝ := d_H / (L : ℝ); have hqpos : 0 < q := div_pos hdH hLpos
  let m_raw : Fin s' → ℕ := fun r ↦ Nat.floor (d_Z r / q)
  obtain ⟨m, hm_le, hm_sum⟩ := exists_capped_sum B m_raw (L - 1)
  have hm_sum_le : (∑ r ∈ B, m r) ≤ L - 1 := hm_sum ▸ Nat.min_le_right _ _
  have hm_mul_le : ∀ r ∈ B, (m r : ℝ) * q ≤ d_Z r := fun r hr ↦
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hm_le r hr)).trans
      (Nat.floor_le (div_nonneg (hdZ r hr) hqpos.le))) hqpos.le).trans_eq
      (div_mul_cancel₀ _ hqpos.ne')
  have hcard_mono : ∀ {n : ℕ} {e : ℝ}, n ≤ L + 1 → min ε_Z ε_rem ≤ e →
      (1 : ℝ) + (n : ℝ) + (#G : ℝ) < (3 / 2 : ℝ) * e ^ 3 * (#K : ℝ) := fun {n e} hn he ↦ by
    have h1 : (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have h2 : (min ε_Z ε_rem) ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ (le_min hεZ0.le hε_rem0.le) he 3
    have h3 : (3 / 2 : ℝ) * (min ε_Z ε_rem) ^ 3 * (#K : ℝ) ≤ (3 / 2 : ℝ) * e ^ 3 * (#K : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (Nat.cast_nonneg _)
    linarith
  have hslice_r : ∀ r ∈ B, ∃ (pure : Fin (m r) → Finset (Finset V)) (remR : Finset (Finset V)),
      (Pairwise fun a b ↦ Disjoint (pure a) (pure b)) ∧ (∀ a, Disjoint (pure a) remR) ∧
      (univ.biUnion pure) ∪ remR = Z r ∩ K ∧ (∀ a, IsPolyadRegular P₁ j (3 * ε_Z) q 1 (pure a) G) ∧
      IsPolyadRegular P₁ j (3 * ε_Z) (d_Z r - (m r : ℝ) * q) 1 remR G := fun r hr ↦ by
    have hm0_of : d_Z r = 0 → m r = 0 := fun h0 ↦ by
      by_contra hne; have := hm_mul_le r hr; rw [h0] at this
      have : 0 < (m r : ℝ) * q :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hqpos
      linarith
    let w : Fin (m r + 1) → ℝ := Fin.lastCases
      (if d_Z r = 0 then 1 else 1 - (m r : ℝ) * q / d_Z r)
      (fun _ ↦ if d_Z r = 0 then 0 else q / d_Z r)
    have hw0 : ∀ i, 0 ≤ w i := Fin.lastCases
      (by simp only [w, Fin.lastCases_last]; split_ifs with h0
          · norm_num
          · rw [sub_nonneg, div_le_one (lt_of_le_of_ne (hdZ r hr) (Ne.symm h0))]
            exact hm_mul_le r hr)
      (fun _ ↦ by
        simp only [w, Fin.lastCases_castSucc]
        split_ifs <;> [exact le_rfl; exact div_nonneg hqpos.le (hdZ r hr)])
    have hw1 : (∑ i : Fin (m r + 1), w i) = 1 := by
      rw [Fin.sum_univ_castSucc]; simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc]
      split_ifs <;> simp [sum_const, nsmul_eq_mul, mul_div_assoc]
    have hB1 : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast card_pos.mpr ⟨r, hr⟩
    have hεZ1 : ε_Z ≤ 1 := by simp only [ε_rem] at hε_tot; nlinarith
    obtain ⟨sp, hsp_disj, hsp_cov, hsp_reg, _⟩ := exists_polyad_weighted_slicing (hregZ r hr) hεZ0
      hεZ1 hw0 hw1
      (hcard_mono (by have := single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) hr; omega)
        (min_le_left _ _))
    refine ⟨fun a ↦ sp a.castSucc, sp (Fin.last (m r)),
      fun _ _ h ↦ hsp_disj (Fin.castSucc_injective _ |>.ne h),
      fun a ↦ hsp_disj (Fin.castSucc_ne_last a), ?_, fun a ↦ ?_, ?_⟩
    · rw [← hsp_cov]; ext e; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨a.castSucc, ha⟩) (fun h ↦ ⟨Fin.last (m r), h⟩),
        fun ⟨i, hi⟩ ↦ ?_⟩
      by_cases hlast : i = Fin.last (m r)
      · exact Or.inr (hlast ▸ hi)
      · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast; exact Or.inl ⟨a, hi⟩
    · have hr' := hsp_reg a.castSucc; by_cases h0 : d_Z r = 0
      · exact Fin.elim0 ((hm0_of h0) ▸ a)
      · rwa [show w a.castSucc * d_Z r = q by simp [w, h0, div_mul_cancel₀ _ h0]] at hr'
    · have hr' := hsp_reg (Fin.last (m r)); by_cases h0 : d_Z r = 0
      · rwa [show w (Fin.last (m r)) * d_Z r = d_Z r - (m r : ℝ) * q by
          simp [w, h0, hm0_of h0]] at hr'
      · rwa [show w (Fin.last (m r)) * d_Z r = d_Z r - (m r : ℝ) * q by
          simp [w, h0, sub_mul, div_mul_cancel₀ _ h0]] at hr'
  let pure_of (r : Fin s') : Fin (m r) → Finset (Finset V) :=
    if h : r ∈ B then (hslice_r r h).choose else fun _ ↦ ∅
  let rem_of (r : Fin s') : Finset (Finset V) :=
    if h : r ∈ B then (hslice_r r h).choose_spec.choose else ∅
  have hspec_r : ∀ r (hr : r ∈ B),
      (Pairwise fun a b ↦ Disjoint (pure_of r a) (pure_of r b)) ∧
      (∀ a, Disjoint (pure_of r a) (rem_of r)) ∧ (univ.biUnion (pure_of r)) ∪ rem_of r = Z r ∩ K ∧
      (∀ a, IsPolyadRegular P₁ j (3 * ε_Z) q 1 (pure_of r a) G) ∧
      IsPolyadRegular P₁ j (3 * ε_Z) (d_Z r - (m r : ℝ) * q) 1 (rem_of r) G := fun r hr ↦ by
    simpa only [pure_of, rem_of, hr, ↓reduceDIte] using (hslice_r r hr).choose_spec.choose_spec
  set R_pool : Finset (Finset V) := B.biUnion rem_of
  have hrem_sub : ∀ r ∈ B, rem_of r ⊆ Z r ∩ K := fun r hr ↦
    subset_union_right.trans (hspec_r r hr).2.2.1.subset
  have hpure_sub : ∀ r (hr : r ∈ B) (a : Fin (m r)), pure_of r a ⊆ Z r := fun r hr a ↦
    (subset_biUnion_of_mem _ (mem_univ a)).trans
      (subset_union_left.trans ((hspec_r r hr).2.2.1.subset.trans inter_subset_left))
  have hdisj_rem : (B : Set (Fin s')).PairwiseDisjoint rem_of := fun r₁ h₁ r₂ h₂ hne ↦
    (hdisjZ h₁ h₂ hne).mono ((hrem_sub r₁ h₁).trans inter_subset_left)
      ((hrem_sub r₂ h₂).trans inter_subset_left)
  have hsum_dZ_close : |(∑ r ∈ B, d_Z r) - d_H| ≤ ε_H + (#B : ℝ) * ε_Z := by
    have hKne : K.Nonempty := card_pos.mp hKpos
    have hεH1 : ε_H ≤ 1 := by
      simp only [ε_rem] at hε_tot; nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    have hdenH := hregH.abs_density_sub_le hKne hεH1
    have hcov_card : (#(H ∩ K) : ℝ) / (#K : ℝ) = ∑ r ∈ B, (#(Z r ∩ K) : ℝ) / (#K : ℝ) := by
      rw [← hcovZ, card_biUnion (fun r₁ h₁ r₂ h₂ hne ↦ (hdisjZ h₁ h₂ hne).mono
        inter_subset_left inter_subset_left), Nat.cast_sum, sum_div]
    have hsumZ : |(∑ r ∈ B, (#(Z r ∩ K) : ℝ) / (#K : ℝ)) - ∑ r ∈ B, d_Z r| ≤ (#B : ℝ) * ε_Z := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ B).trans ((sum_le_sum fun r hr ↦ (hregZ r hr).abs_density_sub_le
        hKne (by have : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast card_pos.mpr ⟨r, hr⟩
                 simp only [ε_rem] at hε_tot; nlinarith)).trans ?_)
      rw [sum_const, nsmul_eq_mul]
    rw [hcov_card] at hdenH
    linarith [abs_sub_le (∑ r ∈ B, d_Z r) (∑ r ∈ B, (#(Z r ∩ K) : ℝ) / (#K : ℝ)) d_H,
      abs_sub_comm (∑ r ∈ B, d_Z r) (∑ r ∈ B, (#(Z r ∩ K) : ℝ) / (#K : ℝ))]
  set rem_cnt : ℕ := L - ∑ r ∈ B, m r
  have hrem_pos : 1 ≤ rem_cnt := by omega
  have hrem_d : (rem_cnt : ℝ) * q = d_H - (∑ r ∈ B, (m r : ℝ) * q) := by
    rw [Nat.cast_sub (by omega : (∑ r ∈ B, m r) ≤ L), sub_mul, ← sum_mul, ← Nat.cast_sum]
    simp [q, mul_div_cancel₀ _ hLpos.ne']
  have hreg_R : IsPolyadRegular P₁ j ε_rem ((rem_cnt : ℝ) * q) 1 R_pool G := by
    have hbi := isPolyadRegular_biUnion_sum hdisj_rem (fun _ _ ↦ by positivity)
      (fun r hr ↦ (hspec_r r hr).2.2.2.2)
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib] at hbi
    have hshift := hbi.density_shift (d' := (rem_cnt : ℝ) * q)
      (by positivity : 0 ≤ ε_H + (#B : ℝ) * ε_Z)
      (by rwa [hrem_d, show (∑ r ∈ B, d_Z r) - (∑ r ∈ B, (m r : ℝ) * q) -
          (d_H - ∑ r ∈ B, (m r : ℝ) * q) = (∑ r ∈ B, d_Z r) - d_H by ring])
    exact hshift.mono_delta (by simp only [ε_rem]; ring_nf; exact le_rfl)
  have hrem_posR : (0 : ℝ) < (rem_cnt : ℝ) := Nat.cast_pos.mpr hrem_pos
  obtain ⟨rpart, hrpart_disj, hrpart_cov, hrpart_reg, _⟩ := exists_polyad_weighted_slicing hreg_R
    hε_rem0 hε_tot (w := fun _ : Fin rem_cnt ↦ 1 / (rem_cnt : ℝ)) (fun _ ↦ by positivity)
    (by simp [mul_inv_cancel₀ hrem_posR.ne'])
    (hcard_mono (by omega : rem_cnt ≤ L + 1) (min_le_right _ _))
  have hR_sub_K : R_pool ⊆ K :=
    biUnion_subset.mpr fun r hr ↦ (hrem_sub r hr).trans inter_subset_right
  have hrpart_cov' : univ.biUnion rpart = R_pool := hrpart_cov.trans (inter_eq_left.mpr hR_sub_K)
  have hsig_card : Fintype.card (((r : B) × Fin (m r.1)) ⊕ Fin rem_cnt) = L := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin, sum_coe_sort]; omega
  let eL : (((r : B) × Fin (m r.1)) ⊕ Fin rem_cnt) ≃ Fin L := Fintype.equivFinOfCardEq hsig_card
  let part_sum : (((r : B) × Fin (m r.1)) ⊕ Fin rem_cnt) → Finset (Finset V) :=
    Sum.elim (fun p ↦ pure_of p.1.1 p.2) rpart
  let lbl_sum : (((r : B) × Fin (m r.1)) ⊕ Fin rem_cnt) → Fin s' :=
    Sum.elim (fun p ↦ p.1.1) (fun _ ↦ ⟨0, hs'⟩)
  refine ⟨fun i ↦ part_sum (eL.symm i), fun i ↦ lbl_sum (eL.symm i), ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    have hne' : eL.symm i₁ ≠ eL.symm i₂ := eL.symm.injective.ne hne
    have hdisj_pR : ∀ r (hr : r ∈ B) (a : Fin (m r)) (c : Fin rem_cnt),
        Disjoint (pure_of r a) (rpart c) := fun r hr a c ↦
      Finset.disjoint_left.mpr fun e he1 he2 ↦ by
        rcases mem_biUnion.mp (hrpart_cov' ▸ mem_biUnion.mpr ⟨c, mem_univ c, he2⟩) with
          ⟨r', hr', he'⟩
        by_cases hrr : r = r'
        · subst hrr; exact Finset.disjoint_left.mp ((hspec_r r hr).2.1 a) he1 he'
        · exact Finset.disjoint_left.mp (hdisjZ hr hr' hrr) (hpure_sub r hr a he1)
            ((mem_inter.mp (hrem_sub r' hr' he')).1)
    dsimp only
    rcases hx1 : eL.symm i₁ with ⟨⟨r₁, hr₁⟩, a₁⟩ | c₁ <;>
      rcases hx2 : eL.symm i₂ with ⟨⟨r₂, hr₂⟩, a₂⟩ | c₂
    · simp only [part_sum, Sum.elim_inl]
      by_cases hrr : r₁ = r₂
      · subst hrr; exact (hspec_r r₁ hr₁).1 fun h ↦ hne' (by rw [hx1, hx2, h])
      · exact (hdisjZ hr₁ hr₂ hrr).mono (hpure_sub r₁ hr₁ a₁) (hpure_sub r₂ hr₂ a₂)
    · simp only [part_sum, Sum.elim_inl, Sum.elim_inr]
      exact hdisj_pR r₁ hr₁ a₁ c₂
    · simp only [part_sum, Sum.elim_inl, Sum.elim_inr]
      exact (hdisj_pR r₂ hr₂ a₂ c₁).symm
    · simp only [part_sum, Sum.elim_inr]
      exact hrpart_disj fun h ↦ hne' (by rw [hx1, hx2, h])
  · rw [← hcovZ]; ext e; simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨i, he⟩ ↦ ?_, fun ⟨r, hr, he⟩ ↦ ?_⟩
    · rcases hx : eL.symm i with ⟨⟨r, hr⟩, a⟩ | c <;> rw [hx] at he
      · exact ⟨r, hr, (hspec_r r hr).2.2.1 ▸ mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _, he⟩)⟩
      · rcases mem_biUnion.mp (hrpart_cov' ▸ mem_biUnion.mpr ⟨c, mem_univ _, he⟩) with ⟨r, hr, her⟩
        exact ⟨r, hr, hrem_sub r hr her⟩
    · rcases mem_union.mp ((hspec_r r hr).2.2.1.symm ▸ he) with hep | her
      · rcases mem_biUnion.mp hep with ⟨a, _, hea⟩
        exact ⟨eL (Sum.inl ⟨⟨r, hr⟩, a⟩), by simpa [part_sum] using hea⟩
      · have heR : e ∈ R_pool := mem_biUnion.mpr ⟨r, hr, her⟩
        rcases mem_biUnion.mp (hrpart_cov'.symm ▸ heR) with ⟨c, _, hec⟩
        exact ⟨eL (Sum.inr c), by simpa [part_sum] using hec⟩
  · intro i; dsimp only; rcases eL.symm i with ⟨⟨r, hr⟩, a⟩ | c
    · simp only [part_sum, Sum.elim_inl]
      have hB1 : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast card_pos.mpr ⟨r, hr⟩
      exact ((hspec_r r hr).2.2.2.1 a).mono_delta (by simp only [ε_rem]; nlinarith)
    · simp only [part_sum, Sum.elim_inr]; have hr' := hrpart_reg c
      rwa [show 1 / (rem_cnt : ℝ) * ((rem_cnt : ℝ) * q) = q by field_simp [hrem_posR.ne']] at hr'
  · have hsub_R : ((univ : Finset (Fin L)).biUnion fun i ↦
        part_sum (eL.symm i) \ Z (lbl_sum (eL.symm i))) ⊆ R_pool := biUnion_subset.mpr fun i _ ↦ by
      rcases eL.symm i with ⟨⟨r, hr⟩, a⟩ | c
      · simp only [part_sum, lbl_sum, Sum.elim_inl]
        rw [sdiff_eq_empty_iff_subset.mpr (hpure_sub r hr a)]; exact empty_subset _
      · simp only [part_sum, Sum.elim_inr]
        exact sdiff_subset.trans (hrpart_cov' ▸ subset_biUnion_of_mem rpart (mem_univ c))
    have hR_le : (#R_pool : ℝ) ≤ ((rem_cnt : ℝ) * q + ε_rem) * (#K : ℝ) := by
      have habs := hreg_R.abs_density_sub_le (card_pos.mp hKpos) hε_tot
      rw [inter_eq_left.mpr hR_sub_K] at habs
      have hKposR : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hKpos
      have hhi := (abs_le.mp habs).2; rw [sub_le_iff_le_add, div_le_iff₀ hKposR] at hhi; linarith
    have hrem_q : (rem_cnt : ℝ) * q ≤ ((#B : ℝ) + 1) * q + ε_rem := by
      by_cases hcap : (∑ r ∈ B, m_raw r) ≤ L - 1
      · have hmeq : ∀ r ∈ B, m r = m_raw r := fun r hr ↦ by_contra fun hne ↦ by
          have hsum_lt := sum_lt_sum (fun x hx ↦ hm_le x hx)
            ⟨r, hr, lt_of_le_of_ne (hm_le r hr) hne⟩
          rw [hm_sum, min_eq_left hcap] at hsum_lt; omega
        have hdiff_lt : ∑ r ∈ B, (d_Z r - (m r : ℝ) * q) ≤ (#B : ℝ) * q := by
          calc ∑ r ∈ B, (d_Z r - (m r : ℝ) * q) ≤ ∑ _r ∈ B, q := sum_le_sum fun r hr ↦ by
                have := (div_lt_iff₀ hqpos).mp (Nat.lt_floor_add_one (d_Z r / q))
                rw [hmeq r hr]; linarith
            _ = (#B : ℝ) * q := by rw [sum_const, nsmul_eq_mul]
        rw [hrem_d]; have := (abs_le.mp hsum_dZ_close).1; rw [sum_sub_distrib] at hdiff_lt
        simp only [ε_rem]; nlinarith
      · have hsum_eq : (∑ r ∈ B, m r) = L - 1 := by rw [hm_sum, min_eq_right (by omega)]
        rw [show rem_cnt = 1 by omega, Nat.cast_one, one_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    exact ((Nat.cast_le.mpr (card_le_card hsub_R)).trans hR_le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end PolyadSlicingHelpers

/-! ### Top-level extension, exact-equitable refinement, aligned extension, and witnesses -/

namespace PartitePartitionFamily

section ExtensionAndRefinement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Updates the `m`-th entry of a parameter vector `a` to `M` while keeping `a 1` definitionally
unchanged (`extendVec a m M 1 = a 1` by `rfl`). -/
@[expose] def extendVec (a : ℕ → ℕ) (m M : ℕ) : ℕ → ℕ
  | 1 => a 1
  | i => if i = m then M else a i

@[simp] lemma extendVec_one (a : ℕ → ℕ) (m M : ℕ) : extendVec a m M 1 = a 1 := rfl

lemma extendVec_self (a : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) (M : ℕ) :
    extendVec a m M m = M := by
  cases m with | zero => omega | succ n => cases n with | zero => omega | succ r => simp [extendVec]

lemma extendVec_of_ne (a : ℕ → ℕ) {m i : ℕ} (hi : i ≠ m) (M : ℕ) :
    extendVec a m M i = a i := by
  cases i with
  | zero => simp [extendVec, hi]
  | succ n => cases n with | zero => rfl | succ r => simp [extendVec, hi]

/-- Re-indexes a `PartitePartitionFamily m a V` to parameter vector `extendVec a m M` without
changing any cluster, part, or polyad. -/
def revector {m : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily m a V) (M : ℕ) :
    PartitePartitionFamily m (extendVec a m M) V where
  two_le_k := P.two_le_k
  k_le_a1 := P.k_le_a1
  cluster := P.cluster
  cluster_disjoint := P.cluster_disjoint
  cluster_nonempty := P.cluster_nonempty
  cluster_cover := P.cluster_cover
  parts := P.parts
  parts_nonempty := P.parts_nonempty
  parts_disjoint := P.parts_disjoint
  parts_cover := P.parts_cover
  parts_refines := P.parts_refines
  parts_card_in_polyad j hj Phat hPhat :=
    (P.parts_card_in_polyad j hj Phat hPhat).trans
      (extendVec_of_ne a (by have := P.two_le_k; have := (mem_Icc.mp hj).2; omega) M).symm

/-- Extends a `PartitePartitionFamily m b V` (with all lower addresses nonempty) by one level to
`PartitePartitionFamily (m + 1) b V` using prescribed nonempty cells `topCell x c` partitioning
each top-level polyad `φ.topPolyad x`. -/
theorem extendTop {m : ℕ} {b : ℕ → ℕ} (P : PartitePartitionFamily m b V) (φ : P.Labelling)
    (hm1 : m + 1 ≤ b 1)
    (hne : ∀ j (hj : j ∈ Icc 1 (m - 1)), φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ)
    (topCell : AddressSpace b m (m - 1) → Fin (b m) → Finset (Finset V))
    (htop_ne : ∀ x c, (topCell x c).Nonempty)
    (htop_disj : ∀ x, Pairwise fun c₁ c₂ ↦ Disjoint (topCell x c₁) (topCell x c₂))
    (htop_cov : ∀ x, univ.biUnion (topCell x) =
      crossCliquesOf P.cluster (m - 1) m (φ.topPolyad x)) :
    ∃ Q : PartitePartitionFamily (m + 1) b V,
      Q.cluster = P.cluster ∧
      (∀ j ∈ Icc 2 (m - 1), Q.parts j = P.parts j) ∧
      (∀ j ∈ Icc 1 (m - 1), Q.polyads j = P.polyads j) ∧
      (∀ C ∈ Q.parts m, ∃ (x : AddressSpace b m (m - 1)) (c : Fin (b m)), C = topCell x c) ∧
      (∀ (x : AddressSpace b m (m - 1)) (c : Fin (b m)), topCell x c ∈ Q.parts m) ∧
      (∀ Phat ∈ Q.polyads (m - 1), ∀ C ∈ Q.parts m,
        C ⊆ crossCliquesOf Q.cluster (m - 1) m Phat →
        ∃ (x : AddressSpace b m (m - 1)) (c : Fin (b m)),
          Phat = φ.topPolyad x ∧ C = topCell x c) := by
  classical
  have hm2 : 2 ≤ m := P.two_le_k; have hmsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  let P' : (j : ℕ) → AddressSpace b (j + 1) j → ℕ → Finset (Finset V) := fun j x c ↦
    if h1 : j + 1 ≤ m - 1 then φ.cellOfAddress j x c
    else if h2 : j = m - 1 then
      if hc : c < b m then topCell ((h2 ▸ x).castEll hmsub) ⟨c, hc⟩ else ∅
    else ∅
  let Phat' : (j : ℕ) → AddressSpace b (j + 1) j → Finset (Finset V) := fun j x ↦
    if h1 : j ≤ m - 1 then φ.polyadOfAddress j x
    else if h2 : j = m then
      (univ.filter fun y : AddressSpace b m (m - 1) ↦
        y.IsSubAddress (h2 ▸ x : AddressSpace b (m + 1) m)).biUnion
          fun y ↦ P' (m - 1) (y.castEll hmsub.symm) (x.label m y.clusters)
    else ∅
  have hP'_lt : ∀ j (hj : j + 1 ≤ m - 1) x c, P' j x c = φ.cellOfAddress j x c :=
    fun j hj _ _ ↦ by simp only [P', hj, ↓reduceDIte]
  have hP'_top : ∀ x c (hc : c < b m), P' (m - 1) x c = topCell (x.castEll hmsub) ⟨c, hc⟩ :=
    fun x c hc ↦ by simp only [P', show ¬ (m - 1 + 1 ≤ m - 1) by omega, ↓reduceDIte, hc]
  have hPhat'_le : ∀ j (hj : j ≤ m - 1) x, Phat' j x = φ.polyadOfAddress j x :=
    fun j hj _ ↦ by simp only [Phat', hj, ↓reduceDIte]
  obtain ⟨Q, ψ, hQcl, hQcell, hQpoly⟩ := ofAddressIndexed (k := m + 1) (a := b) (by omega) hm1
    P.cluster P.cluster_disjoint P.cluster_nonempty P.cluster_cover P' Phat'
    (fun j hj1 hjm x c hc ↦ by
      by_cases hlt : j + 1 ≤ m - 1
      · rw [hP'_lt j hlt]
        exact P.parts_nonempty (j + 1) (mem_Icc.mpr ⟨by omega, hlt⟩) _
          (mem_coe.mp ((φ.cellOfAddress_bijOn hj1 hlt).mapsTo
            (Set.mk_mem_prod (mem_coe.mpr (hne j (mem_Icc.mpr ⟨hj1, by omega⟩) ▸ mem_univ x))
              (mem_coe.mpr (mem_range.mpr hc)))))
      · obtain rfl : j = m - 1 := by omega
        have hcm : c < b m := by rwa [hmsub] at hc
        rw [hP'_top x c hcm]; exact htop_ne _ _)
    (fun j hj1 hjm x ↦ by
      by_cases hlt : j + 1 ≤ m - 1
      · rw [hPhat'_le j (by omega)]
        refine ⟨fun c₁ hc₁ c₂ hc₂ hne_c ↦ ?_, ?_⟩
        · rw [hP'_lt j hlt, hP'_lt j hlt]
          have hbij := φ.cellOfAddress_bijOn hj1 hlt
          have hx_m : x ∈ φ.nonemptyAddresses j (by omega) :=
            hne j (mem_Icc.mpr ⟨hj1, by omega⟩) ▸ mem_univ x
          have h1 := mem_coe.mp (hbij.mapsTo
            (Set.mk_mem_prod (mem_coe.mpr hx_m) (mem_coe.mpr (mem_range.mpr hc₁))))
          have h2 := mem_coe.mp (hbij.mapsTo
            (Set.mk_mem_prod (mem_coe.mpr hx_m) (mem_coe.mpr (mem_range.mpr hc₂))))
          exact P.parts_disjoint (j + 1) (mem_Icc.mpr ⟨by omega, hlt⟩) h1 h2 fun heq ↦
            hne_c <| congrArg Prod.snd (hbij.injOn
              (Set.mk_mem_prod (mem_coe.mpr hx_m) (mem_coe.mpr (mem_range.mpr hc₁)))
              (Set.mk_mem_prod (mem_coe.mpr hx_m) (mem_coe.mpr (mem_range.mpr hc₂))) heq)
        · rw [biUnion_congr rfl fun c _ ↦ hP'_lt j hlt x c]
          exact φ.cellOfAddress_refines_polyadOfAddress hj1 hlt x
      · obtain rfl : j = m - 1 := by omega
        rw [hPhat'_le (m - 1) le_rfl]
        refine ⟨fun c₁ hc₁ c₂ hc₂ hne_c ↦ ?_, ?_⟩
        · have h1 : c₁ < b m := by rwa [hmsub] at hc₁
          have h2 : c₂ < b m := by rwa [hmsub] at hc₂
          rw [hP'_top x c₁ h1, hP'_top x c₂ h2]; exact htop_disj _ (by simp [hne_c])
        · have hcov := htop_cov (x.castEll hmsub)
          have htop_eq : φ.topPolyad (x.castEll hmsub) = φ.polyadOfAddress (m - 1) x := by
            simp [Labelling.topPolyad_def, AddressSpace.castEll_castEll]
          rw [htop_eq] at hcov
          have hcl_eq : crossCliquesOf P.cluster (m - 1) (m - 1 + 1) (φ.polyadOfAddress (m - 1) x) =
              crossCliquesOf P.cluster (m - 1) m (φ.polyadOfAddress (m - 1) x) := by rw [hmsub]
          have hbm' : b (m - 1 + 1) = b m := congrArg b hmsub
          rw [hcl_eq, ← hcov, hbm']; ext e
          simp only [mem_biUnion, mem_range, mem_univ, true_and]
          exact ⟨fun ⟨c, hc, he⟩ ↦ ⟨⟨c, hc⟩, by rwa [hP'_top x c hc] at he⟩,
            fun ⟨c, he⟩ ↦ ⟨c.1, c.2, by rwa [hP'_top x c.1 c.2]⟩⟩)
    (fun x ↦ by rw [hPhat'_le 1 (by omega), Labelling.polyadOfAddress_one])
    (fun j hj1 hjm x ↦ by
      by_cases hlt : j + 1 ≤ m - 1
      · rw [hPhat'_le (j + 1) hlt, φ.polyadOfAddress_eq_biUnion_cellOfAddress hj1]
        exact biUnion_congr rfl fun y _ ↦ (hP'_lt j hlt y _).symm
      · obtain rfl : j = m - 1 := by omega
        have hPhat_top : Phat' (m - 1 + 1) x =
            (univ.filter fun y : AddressSpace b m (m - 1) ↦
              y.IsSubAddress (hmsub ▸ x : AddressSpace b (m + 1) m)).biUnion
              fun y ↦ P' (m - 1) (y.castEll hmsub.symm) (x.label m y.clusters) := by
          dsimp only [Phat']
          rw [dite_eq_right (fun h ↦ absurd h (by omega)), dite_eq_left hmsub]
        have hrec : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂) (z : AddressSpace b (j₁ + 1) j₁),
            (h ▸ z : AddressSpace b (j₂ + 1) j₂).clusters = z.clusters ∧
            ∀ i Λ, (h ▸ z : AddressSpace b (j₂ + 1) j₂).label i Λ = z.label i Λ := by
          rintro j _ rfl z; exact ⟨rfl, fun _ _ ↦ rfl⟩
        obtain ⟨hcl_rec, hlbl_rec⟩ := hrec hmsub x
        rw [hPhat_top]
        ext e; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨y, hy, he⟩ ↦ ⟨y.castEll hmsub.symm, ?_, ?_⟩,
          fun ⟨y, hy, he⟩ ↦ ⟨y.castEll hmsub, ?_, ?_⟩⟩
        · simpa [AddressSpace.isSubAddress_iff, hcl_rec, hlbl_rec] using hy
        · simpa [AddressSpace.castEll_clusters, hmsub] using he
        · simpa [AddressSpace.isSubAddress_iff, hcl_rec, hlbl_rec] using hy
        · simpa [AddressSpace.castEll_clusters, AddressSpace.castEll_castEll, hmsub] using he)
  have hQne : ∀ j (hj : j ∈ Icc 1 (m - 1)),
      ψ.nonemptyAddresses j (by have := (mem_Icc.mp hj).2; omega) = univ :=
    fun j hj ↦ eq_univ_iff_forall.mpr fun x ↦ by
      have hj' : j ∈ Icc 1 (m + 1 - 1) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
      rw [ψ.mem_nonemptyAddresses_iff_crossCliques_nonempty hj',
        hQcl, hQpoly j hj' x, hPhat'_le j (mem_Icc.mp hj).2 x]
      exact (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hj).mp (hne j hj ▸ mem_univ x)
  have hQpoly_eq : ∀ j ∈ Icc 1 (m - 1), Q.polyads j = P.polyads j := fun j hj ↦ by
    have hj' : j ∈ Icc 1 (m + 1 - 1) :=
      mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
    ext Phat; constructor <;> intro hP
    · obtain ⟨x, _, rfl⟩ := (ψ.polyadOfAddress_bijOn hj').surjOn (mem_coe.mpr hP)
      rw [hQpoly j hj' x, hPhat'_le j (mem_Icc.mp hj).2 x]
      exact mem_coe.mp ((φ.polyadOfAddress_bijOn hj).mapsTo
        (mem_coe.mpr (hne j hj ▸ mem_univ x)))
    · obtain ⟨x, _, rfl⟩ := (φ.polyadOfAddress_bijOn hj).surjOn (mem_coe.mpr hP)
      rw [← hPhat'_le j (mem_Icc.mp hj).2 x, ← hQpoly j hj' x]
      exact mem_coe.mp ((ψ.polyadOfAddress_bijOn hj').mapsTo
        (mem_coe.mpr (hQne j hj ▸ mem_univ x)))
  have hQparts_eq : ∀ j ∈ Icc 2 (m - 1), Q.parts j = P.parts j := fun j hj ↦ by
    have hj1 : 1 ≤ j - 1 := by have := (mem_Icc.mp hj).1; omega
    have hjm : j - 1 + 1 ≤ m - 1 := by
      have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
    have hj_eq : j - 1 + 1 = j := by have := (mem_Icc.mp hj).1; omega
    ext C; constructor <;> intro hC
    · obtain ⟨⟨x, c⟩, hmem, hCeq⟩ := (ψ.cellOfAddress_bijOn hj1 (by omega)).surjOn
        (hj_eq.symm ▸ mem_coe.mpr hC)
      dsimp only at hCeq; subst hCeq
      rw [(hQcell (j - 1) hj1 (by omega) x c (mem_range.mp hmem.2)).2, hP'_lt (j - 1) hjm x c]
      have hmP := mem_coe.mp ((φ.cellOfAddress_bijOn hj1 hjm).mapsTo (Set.mk_mem_prod
        (mem_coe.mpr (hne (j - 1) (mem_Icc.mpr ⟨hj1, by omega⟩) ▸ mem_univ x)) hmem.2))
      dsimp only at hmP; rwa [hj_eq] at hmP
    · obtain ⟨⟨x, c⟩, hmem, hCeq⟩ := (φ.cellOfAddress_bijOn hj1 hjm).surjOn
        (hj_eq.symm ▸ mem_coe.mpr hC)
      dsimp only at hCeq; subst hCeq
      rw [← hP'_lt (j - 1) hjm x c,
        ← (hQcell (j - 1) hj1 (by omega) x c (mem_range.mp hmem.2)).2]
      have hmQ := mem_coe.mp ((ψ.cellOfAddress_bijOn hj1 (by omega)).mapsTo (Set.mk_mem_prod
        (mem_coe.mpr (hQne (j - 1) (mem_Icc.mpr ⟨hj1, by omega⟩) ▸ mem_univ x)) hmem.2))
      dsimp only at hmQ; rwa [hj_eq] at hmQ
  have hQtop_mem : ∀ C ∈ Q.parts m, ∃ (x : AddressSpace b m (m - 1)) (c : Fin (b m)),
      C = topCell x c := fun C hC ↦ by
    have hC' : C ∈ Q.parts (m - 1 + 1) := by rwa [hmsub]
    obtain ⟨⟨x, c⟩, hmem, hCeq⟩ := (ψ.cellOfAddress_bijOn (j := m - 1) (by omega) (by omega)).surjOn
      (mem_coe.mpr hC')
    dsimp only at hCeq
    have hcm : c < b m := hmsub ▸ mem_range.mp hmem.2
    exact ⟨x.castEll hmsub, ⟨c, hcm⟩, by
      rw [← hCeq, (hQcell (m - 1) (by omega) (by omega) x c (mem_range.mp hmem.2)).2,
        hP'_top x c hcm]⟩
  have htop_in_Q : ∀ (x : AddressSpace b m (m - 1)) (c : Fin (b m)), topCell x c ∈ Q.parts m :=
    fun x c ↦ by
      have h1 : ψ.cellOfAddress (m - 1) (x.castEll hmsub.symm) c.1 ∈ Q.parts (m - 1 + 1) :=
        mem_coe.mp ((ψ.cellOfAddress_bijOn (j := m - 1) (by omega) (by omega)).mapsTo
          (Set.mk_mem_prod
            (mem_coe.mpr (hQne (m - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩) ▸ mem_univ _))
            (mem_coe.mpr (mem_range.mpr (by rw [hmsub]; exact c.2)))))
      rw [(hQcell (m - 1) (by omega) (by omega) (x.castEll hmsub.symm) c.1
        (by rw [hmsub]; exact c.2)).2, hP'_top _ c.1 c.2] at h1
      have hx_id : (x.castEll hmsub.symm).castEll hmsub = x := by
        ext <;> simp
      have h2 : topCell x c ∈ Q.parts (m - 1 + 1) := by rwa [hx_id] at h1
      rwa [hmsub] at h2
  refine ⟨Q, hQcl, hQparts_eq, hQpoly_eq, hQtop_mem, htop_in_Q,
    fun Phat hPhat C hC hCsub ↦ ?_⟩
  obtain ⟨x, c, rfl⟩ := hQtop_mem C hC
  rw [hQpoly_eq (m - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)] at hPhat
  obtain ⟨y, _, rfl⟩ := (φ.polyadOfAddress_bijOn (mem_Icc.mpr ⟨by omega, le_rfl⟩)).surjOn
    (mem_coe.mpr hPhat)
  obtain ⟨e, he⟩ := htop_ne x c
  have he1 : e ∈ crossCliquesOf P.cluster (m - 1) (m - 1 + 1) (φ.polyadOfAddress (m - 1) y) := by
    rw [hmsub]; exact hQcl ▸ hCsub he
  have he2 : e ∈ crossCliquesOf P.cluster (m - 1) (m - 1 + 1)
      (φ.polyadOfAddress (m - 1) (x.castEll hmsub.symm)) := by
    rw [← φ.topPolyad_def x, hmsub]
    exact htop_cov x ▸ mem_biUnion.mpr ⟨c, mem_univ c, he⟩
  have hyx : y = x.castEll hmsub.symm := by_contra fun hne_yx ↦
    Finset.disjoint_left.mp ((φ.polyadOfAddress_crossCliques_partition
      (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2 hne_yx) he1 he2
  exact ⟨x, c, by rw [hyx, φ.topPolyad_def x], rfl⟩

/-- Helper splitting a Finset `S` of size in `[L * q, L * (q + 1)]` into `L ≥ 1` pairwise-disjoint
subsets each of size `q` or `q + 1`. -/
private lemma exists_finset_equipartition {α : Type*} [DecidableEq α] {S : Finset α} {L q : ℕ}
    (hL : 1 ≤ L) (hlo : L * q ≤ #S) (hhi : #S ≤ L * (q + 1)) :
    ∃ f : Fin L → Finset α, (Pairwise fun a b ↦ Disjoint (f a) (f b)) ∧
      univ.biUnion f = S ∧ (∀ i, #(f i) = q ∨ #(f i) = q + 1) := by
  induction L generalizing S with
  | zero => omega
  | succ L' ih =>
    cases L' with
    | zero =>
      refine ⟨fun _ ↦ S, fun a b h ↦ absurd (Fin.eq_zero a ▸ Fin.eq_zero b ▸ rfl) h, by simp,
        fun _ ↦ by dsimp only; omega⟩
    | succ r =>
      have hlo' : (r + 1) * q + q ≤ #S := by linarith
      have hhi' : #S ≤ (r + 1) * (q + 1) + (q + 1) := by linarith
      let sz := if (r + 1) * q + q + 1 ≤ #S then q + 1 else q
      have hsz_le : sz ≤ #S := by dsimp only [sz]; split_ifs <;> omega
      obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hsz_le
      have hrem_lo : (r + 1) * q ≤ #(S \ T) := by
        rw [card_sdiff_of_subset hTS, hTc]; dsimp only [sz]; split_ifs <;> omega
      have hrem_hi : #(S \ T) ≤ (r + 1) * (q + 1) := by
        have hle_mul : (r + 1) * q ≤ (r + 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [card_sdiff_of_subset hTS, hTc]; dsimp only [sz]; split_ifs <;> omega
      obtain ⟨g, hg_disj, hg_cov, hg_card⟩ := ih (by omega) hrem_lo hrem_hi
      refine ⟨Fin.cons T g, fun a b hab ↦ ?_, ?_, fun i ↦ ?_⟩
      · revert hab
        refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun b' ↦ ?_) b) a
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun b' _ ↦ ?_) b
          exact disjoint_sdiff_self_right.mono_right
            (hg_cov ▸ subset_biUnion_of_mem g (mem_univ b'))
        · intro _; exact (disjoint_sdiff_self_right.mono_right
            (hg_cov ▸ subset_biUnion_of_mem g (mem_univ a'))).symm
        · intro h; exact hg_disj (fun heq ↦ h (congrArg Fin.succ heq))
      · ext v; simp only [mem_biUnion, mem_univ, true_and]
        refine ⟨fun ⟨i, hv⟩ ↦ Fin.cases (fun h ↦ hTS h)
            (fun j h ↦ sdiff_subset (hg_cov ▸ mem_biUnion.mpr ⟨j, mem_univ j, h⟩)) i hv,
          fun hv ↦ ?_⟩
        by_cases hvT : v ∈ T
        · exact ⟨0, hvT⟩
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hg_cov.symm ▸ mem_sdiff.mpr ⟨hv, hvT⟩)
          exact ⟨j.succ, hj⟩
      · refine Fin.cases ?_ (fun j ↦ hg_card j) i
        simp only [Fin.cons_zero, hTc, sz]; split_ifs <;> simp

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma prod_le_one_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg hf h1

/-- Quantitative lower bound on every polyad's cross-clique count (and all-nonempty addresses)
for exact-equitable `t`-bounded families, via `exists_eps_all_nonemptyAddresses` (`γ = 1 / 2`). -/
theorem exists_polyad_card_bounds.{u} {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] {a : ℕ → ℕ}
        (P : PartitePartitionFamily k a V) (φ : P.Labelling) {η ε : ℝ},
        0 ≤ ε → ε ≤ ε₀ → 4 * t ≤ Fintype.card V → P.IsBounded t →
        P.IsExactEquitable η ε →
        (∀ j (hj : j ∈ Icc 1 (k - 1)), φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ) ∧
        (∀ j ∈ Icc 1 (k - 1), ∀ x : AddressSpace a (j + 1) j,
          (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (j + 1) *
              (1 / (t : ℝ)) ^ (2 ^ (j + 1)) ≤
            (#(crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) : ℝ) ∧
          (#(crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) : ℝ) ≤
            (3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) ^ (j + 1)) := by
  obtain ⟨ε₀, hε0, hε1, hcnt⟩ := exists_eps_all_nonemptyAddresses.{u} (k := k) (t := t)
    hk hkt (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨ε₀, hε0, hε1, fun V _ _ a P φ η ε hε hε_le hn ht hex ↦ ?_⟩
  have ha1_pos : 1 ≤ a 1 := by have := P.k_le_a1; omega
  have ha1_le : a 1 ≤ t := P.isBounded_iff.mp ht 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have heq : P.IsEquitable (1 / (a 1 : ℝ)) ε (1 / 2) :=
    (hex.inv_a1).isEquitable (lam := 1 / 2) (by
      have h2a : (2 : ℝ) * (a 1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 2 * a 1 ≤ Fintype.card V)
      linarith)
  have heq' := P.isEquitable_iff.mp heq
  obtain ⟨hcount, hne, _, _⟩ := hcnt V P φ hε hε_le ht heq
  refine ⟨hne, fun j hj x ↦ ?_⟩
  set E := (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) *
    (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i))
  have habs := abs_le.mp (hcount j hj x).1
  have hcl_lo : ∀ s : Fin (a 1),
      (Fintype.card V : ℝ) / (2 * (t : ℝ)) ≤ (#(P.cluster s) : ℝ) := fun s ↦ by
    have h1 := (heq'.2.1 s).1
    have hdiv : (Fintype.card V : ℝ) / (2 * (t : ℝ)) ≤
        (1 - 1 / 2) * (Fintype.card V : ℝ) / (a 1 : ℝ) := by
      rw [show (1 - 1 / 2 : ℝ) * (Fintype.card V : ℝ) / (a 1 : ℝ) =
          (Fintype.card V : ℝ) / (2 * (a 1 : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by have hle : (a 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha1_le
            linarith)
    linarith
  have hcl_hi : ∀ s : Fin (a 1),
      (#(P.cluster s) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (a 1 : ℝ) := fun s ↦ by
    have h2 := (heq'.2.1 s).2
    have : (1 + 1 / 2 : ℝ) * (Fintype.card V : ℝ) / (a 1 : ℝ) ≤
        2 * (Fintype.card V : ℝ) / (a 1 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
        (Nat.cast_nonneg _)
    linarith
  have hprod_lo : ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (j + 1) ≤
      ∏ s ∈ x.clusters, (#(P.cluster s) : ℝ) := by
    calc ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (j + 1)
        = ∏ _s ∈ x.clusters, ((Fintype.card V : ℝ) / (2 * (t : ℝ))) := by
          rw [prod_const, x.card_clusters]
      _ ≤ ∏ s ∈ x.clusters, (#(P.cluster s) : ℝ) :=
          prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun s _ ↦ hcl_lo s
  have hprod_hi : (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) ≤
      (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) ^ (j + 1) := by
    calc (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ))
        ≤ ∏ _s ∈ x.clusters, (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) :=
          prod_le_prod_nonneg (fun _ _ ↦ Nat.cast_nonneg _) fun s _ ↦ hcl_hi s
      _ = (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) ^ (j + 1) := by
          rw [prod_const, x.card_clusters]
  have hden_lo : (1 / (t : ℝ)) ^ (2 ^ (j + 1)) ≤
      ∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hsum_ch : (∑ i ∈ Icc 2 j, (j + 1).choose i) ≤ 2 ^ (j + 1) := by
      calc (∑ i ∈ Icc 2 j, (j + 1).choose i)
          ≤ ∑ i ∈ range (j + 2), (j + 1).choose i := sum_le_sum_of_subset fun i hi ↦
            mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
        _ = 2 ^ (j + 1) := Nat.sum_range_choose (j + 1)
    have hpow_le : (1 / (t : ℝ)) ^ (2 ^ (j + 1)) ≤
        (1 / (t : ℝ)) ^ (∑ i ∈ Icc 2 j, (j + 1).choose i) :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ ht1 (by positivity)) hsum_ch
    refine hpow_le.trans ?_
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun i hi ↦
      pow_le_pow_left₀ (by positivity) ?_ _
    have hai_le : a i ≤ t := P.isBounded_iff.mp ht i (mem_Icc.mpr
      ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩)
    by_cases hai0 : a i = 0
    · exfalso
      have hi2 : i ∈ Icc 2 (k - 1) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩
      obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a 1)))) (n := i)
        (by rw [card_univ, Fintype.card_fin]; have := (mem_Icc.mp hi2).2; have := P.k_le_a1; omega)
      obtain ⟨e, he, _⟩ := P.exists_crossEdge_clusterSetOf S
      rw [hSc, ← P.parts_cover i hi2] at he; rcases mem_biUnion.mp he with ⟨C, hC, _⟩
      rcases P.parts_refines i hi2 C hC with ⟨Phat, hPhat, hCPhat⟩
      have hpos : 0 < #((P.parts i).filter (fun D ↦ D ⊆ crossCliquesOf P.cluster (i - 1) i Phat)) :=
        card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, hCPhat⟩⟩
      rw [P.parts_card_in_polyad i hi2 Phat hPhat] at hpos; omega
    · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hai0))
        (by exact_mod_cast hai_le)
  have hden_hi : (∏ i ∈ Icc 2 j, (1 / (a i : ℝ)) ^ ((j + 1).choose i)) ≤ 1 :=
    prod_le_one_nonneg (fun _ _ ↦ by positivity) fun i _ ↦ pow_le_one₀ (by positivity) (by
      by_cases h0 : a i = 0; · simp [h0]
      · exact div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0) (Nat.cast_nonneg _))
  refine ⟨?_, ?_⟩
  · have hE_lo : ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (j + 1) *
        (1 / (t : ℝ)) ^ (2 ^ (j + 1)) ≤ E :=
      mul_le_mul hprod_lo hden_lo (by positivity) (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    linarith
  · have hE_hi : E ≤ (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) ^ (j + 1) := by
      calc E ≤ (∏ s ∈ x.clusters, (#(P.cluster s) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hden_hi (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ ≤ (2 * (Fintype.card V : ℝ) / (a 1 : ℝ)) ^ (j + 1) := by
            rw [mul_one]; exact hprod_hi
    linarith

/-- **Exact-Equitable Partition Refinement Lemma**:
for `2 ≤ k ≤ t`, there exists `ε₀ > 0` such that for any `0 < ε ≤ ε₀`, there exists `n₀` such
that every `(η, ε)`-exact-equitable `P : PartitePartitionFamily k a V` (`|V| ≥ n₀`) and target
vector `b` with `b i ∈ Icc 1 t` and `a i ∣ b i` (`1 ≤ i ≤ k - 1`) admits an
`(η, ε ^ (1 / 3 : ℝ))`-exact-equitable refinement `Q : PartitePartitionFamily k b V`. -/
theorem exists_exactEquitable_refinement.{u} {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] {a b : ℕ → ℕ}
          (P : PartitePartitionFamily k a V) {η : ℝ},
          n₀ ≤ Fintype.card V → P.IsExactEquitable η ε →
          (∀ i ∈ Icc 1 (k - 1), b i ∈ Icc 1 t ∧ a i ∣ b i) →
          ∃ Q : PartitePartitionFamily k b V,
            Q.IsExactEquitable η (ε ^ (1 / 3 : ℝ)) ∧ Q.Refines P := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        refine ⟨1, one_pos, le_rfl, fun {ε} _ _ ↦
          ⟨t, fun V _ _ a b P η hn hex hb ↦ ?_⟩⟩
        have hex' := P.isExactEquitable_iff.mp hex
        have hb1 := hb 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
        obtain ⟨L, hL_eq⟩ := hb1.2
        have hL_pos : 1 ≤ L := by
          have := (mem_Icc.mp hb1.1).1; by_contra h; push Not at h
          rw [show L = 0 by omega, mul_zero] at hL_eq; omega
        have hb1_ge2 : 2 ≤ b 1 := by have := P.k_le_a1; nlinarith
        set q := Fintype.card V / b 1
        have hq_pos : 1 ≤ q := Nat.div_pos ((mem_Icc.mp hb1.1).2.trans hn) (by omega)
        have hsplit : ∀ s : Fin (a 1), ∃ f : Fin L → Finset V,
            (Pairwise fun u v ↦ Disjoint (f u) (f v)) ∧ univ.biUnion f = P.cluster s ∧
            (∀ u, #(f u) = q ∨ #(f u) = q + 1) := fun s ↦ by
          have hlo : L * q ≤ #(P.cluster s) := by
            have h1 : a 1 * (L * q) ≤ Fintype.card V := by
              rw [← mul_assoc, ← hL_eq]; exact Nat.mul_div_le _ _
            have h2 : L * q ≤ Fintype.card V / a 1 :=
              (Nat.le_div_iff_mul_le (by have := P.k_le_a1; omega)).mpr (by rw [mul_comm]; exact h1)
            rcases hex'.2.1 s with hs | hs <;> omega
          have hhi : #(P.cluster s) ≤ L * (q + 1) := by
            have hlt : Fintype.card V < a 1 * (L * (q + 1)) := by
              rw [← mul_assoc, ← hL_eq]; exact Nat.lt_mul_div_succ _ (by omega)
            have h2 : Fintype.card V / a 1 < L * (q + 1) :=
              (Nat.div_lt_iff_lt_mul (by have := P.k_le_a1; omega)).mpr
                (by rw [mul_comm]; exact hlt)
            rcases hex'.2.1 s with hs | hs <;> omega
          exact exists_finset_equipartition hL_pos hlo hhi
        let f_of (s : Fin (a 1)) : Fin L → Finset V := (hsplit s).choose
        have hf_spec (s : Fin (a 1)) := (hsplit s).choose_spec
        let e : Fin (a 1) × Fin L ≃ Fin (b 1) :=
          finProdFinEquiv.trans (finCongr hL_eq.symm)
        let cl : Fin (b 1) → Finset V := fun i ↦ f_of (e.symm i).1 (e.symm i).2
        have hcl_ne : ∀ i, (cl i).Nonempty := fun i ↦ card_pos.mp <| by
          dsimp only [cl]
          rcases (hf_spec (e.symm i).1).2.2 (e.symm i).2 with h | h <;> rw [h] <;> omega
        have hcl_disj : Pairwise fun i j ↦ Disjoint (cl i) (cl j) := fun i j hij ↦ by
          dsimp only [cl]
          have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
          by_cases hs : (e.symm i).1 = (e.symm j).1
          · rw [hs]; exact (hf_spec (e.symm j).1).1 fun hu ↦ hne (Prod.ext hs hu)
          · exact (P.cluster_disjoint hs).mono
              ((hf_spec _).2.1 ▸ subset_biUnion_of_mem _ (mem_univ _))
              ((hf_spec _).2.1 ▸ subset_biUnion_of_mem _ (mem_univ _))
        have hcl_cov : univ.biUnion cl = univ := by
          ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]
          obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
          obtain ⟨u, _, hvu⟩ := mem_biUnion.mp ((hf_spec s).2.1.symm ▸ hvs)
          exact ⟨e (s, u), by simpa [cl] using hvu⟩
        let Q : PartitePartitionFamily 2 b V :=
          { two_le_k := le_rfl, k_le_a1 := hb1_ge2, cluster := cl, cluster_disjoint := hcl_disj,
            cluster_nonempty := hcl_ne, cluster_cover := hcl_cov, parts := fun _ ↦ ∅,
            parts_nonempty := fun _ h ↦ by simp at h, parts_disjoint := fun _ h ↦ by simp at h,
            parts_cover := fun _ h ↦ by simp at h, parts_refines := fun _ h ↦ by simp at h,
            parts_card_in_polyad := fun _ h ↦ by simp at h }
        refine ⟨Q, Q.isExactEquitable_iff.mpr
            ⟨?_, fun i ↦ (hf_spec (e.symm i).1).2.2 (e.symm i).2, fun _ h ↦ by simp at h⟩,
          Q.refines_iff.mpr ⟨fun C hC ↦ ?_, fun _ h ↦ by simp at h⟩⟩
        · have hη0 : 0 ≤ η := by
            have := hex'.1; have ha1p : (0 : ℝ) < (a 1 : ℝ) := by
              have := P.k_le_a1; positivity
            nlinarith
          have ha_le : (a 1 : ℝ) ≤ (b 1 : ℝ) := by exact_mod_cast (by nlinarith : a 1 ≤ b 1)
          exact hex'.1.trans (mul_le_mul_of_nonneg_left ha_le hη0)
        · rcases mem_image.mp hC with ⟨i, _, rfl⟩
          dsimp only [Q, cl]
          exact Or.inl ⟨P.cluster (e.symm i).1, mem_image_of_mem _ (mem_univ _),
            (hf_spec _).2.1 ▸ subset_biUnion_of_mem _ (mem_univ _)⟩
      | succ d =>
        set k' : ℕ := d + 2
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        obtain ⟨ε_ih, hε_ih0, hε_ih1, h_ih⟩ := ih (by omega) (by omega)
        obtain ⟨ε_c, hε_c0, hε_c1, h_cnt⟩ := exists_polyad_card_bounds.{u} (k := k') (t := t)
          (by omega) (by omega)
        set α₀ : ℝ := (1 / 3 : ℝ) * (1 / (4 * (t : ℝ))) ^ k' * (1 / (t : ℝ)) ^ (2 ^ k')
        have hα₀_pos : 0 < α₀ := by positivity
        have hα₀_le1 : α₀ ≤ 1 := by
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
          have h1 : (1 / (4 * (t : ℝ))) ^ k' ≤ 1 := pow_le_one₀ (by positivity)
            (div_le_one_of_le₀ (by linarith) (by positivity))
          have h2 : (1 / (t : ℝ)) ^ (2 ^ k') ≤ 1 := pow_le_one₀ (by positivity)
            (div_le_one_of_le₀ ht1 (by positivity))
          have h12 : (1 / (4 * (t : ℝ))) ^ k' * (1 / (t : ℝ)) ^ (2 ^ k') ≤ 1 :=
            (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (mul_one 1)
          simp only [α₀]; linarith
        let ε₀ : ℝ := min ε_ih
          (min (ε_c ^ 3) (min ((α₀ / 3) ^ 3) ((1 / (2 * (t : ℝ))) ^ 3)))
        have hε₀_pos : 0 < ε₀ := by positivity
        have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans hε_ih1
        refine ⟨ε₀, hε₀_pos, hε₀_le1, fun {ε} hε0 hε_le ↦ ?_⟩
        obtain ⟨n_ih, hn_ih⟩ := h_ih hε0 (hε_le.trans (min_le_left _ _))
        set ε_sl : ℝ := ε / α₀
        have hε_sl0 : 0 < ε_sl := div_pos hε0 hα₀_pos
        have hε_c_bd : ε ^ (1 / 3 : ℝ) ≤ ε_c := by
          have hle : ε ≤ ε_c ^ 3 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          calc ε ^ (1 / 3 : ℝ) ≤ (ε_c ^ 3) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow hε0.le hle (by norm_num)
            _ = ε_c := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hε_c0.le]; norm_num
        have h3_le : 3 * ε_sl ≤ ε ^ (1 / 3 : ℝ) := by
          have hle : ε ≤ (α₀ / 3) ^ 3 :=
            hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have h1 : ε ^ (1 / 3 : ℝ) ≤ α₀ / 3 := by
            calc ε ^ (1 / 3 : ℝ) ≤ ((α₀ / 3) ^ 3) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow hε0.le hle (by norm_num)
              _ = α₀ / 3 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have h2 : ε ^ (2 / 3 : ℝ) ≤ ε ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε0 (hε_le.trans hε₀_le1) (by norm_num)
          have h3 : ε = ε ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hε0]; norm_num
          have h4 : 3 * ε ≤ α₀ * ε ^ (1 / 3 : ℝ) := by
            calc 3 * ε = 3 * (ε ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ)) := congrArg (3 * ·) h3
              _ ≤ 3 * ((α₀ / 3) * ε ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg hε0.le _))
                    (by norm_num)
              _ = α₀ * ε ^ (1 / 3 : ℝ) := by ring
          exact (mul_div_assoc 3 ε α₀).symm ▸ (div_le_iff₀ hα₀_pos).mpr (by linarith)
        have hε_sl1 : ε_sl ≤ 1 := by
          have h1 : ε ^ (1 / 3 : ℝ) ≤ 1 :=
            Real.rpow_le_one hε0.le (hε_le.trans hε₀_le1) (by norm_num)
          linarith
        have hε13_lt : ε ^ (1 / 3 : ℝ) < 1 / (t : ℝ) := by
          have hle : ε ≤ (1 / (2 * (t : ℝ))) ^ 3 :=
            hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have h1 : ε ^ (1 / 3 : ℝ) ≤ 1 / (2 * (t : ℝ)) := by
            calc ε ^ (1 / 3 : ℝ) ≤ ((1 / (2 * (t : ℝ))) ^ 3) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow hε0.le hle (by norm_num)
              _ = 1 / (2 * (t : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have : 1 / (2 * (t : ℝ)) < 1 / (t : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) ht_pos]; linarith
          exact h1.trans_lt this
        set c_lo : ℝ := (1 / 2 : ℝ) * (1 / (2 * (t : ℝ))) ^ k' * (1 / (t : ℝ)) ^ (2 ^ k')
        have hc_lo_pos : 0 < c_lo := by positivity
        let M_n : ℕ := Nat.ceil ((2 + (t : ℝ)) / ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo)) + 1
        refine ⟨max n_ih (max (4 * t) M_n), fun V _ _ a b P η hn hex hb ↦ ?_⟩
        have hex' := P.isExactEquitable_iff.mp hex
        have hn_ih' : n_ih ≤ Fintype.card V := (le_max_left _ _).trans hn
        have hn_4t : 4 * t ≤ Fintype.card V :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hn_M : M_n ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hn_pos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ Fintype.card V)
        set P_tr := P.truncate (by omega : 2 ≤ k')
        obtain ⟨Q_prev, hQ_ex, hQ_ref⟩ := hn_ih V P_tr hn_ih' (hex.truncate (by omega))
          (fun i hi ↦ hb i (mem_Icc.mpr
            ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩))
        have hQ_ex' := Q_prev.isExactEquitable_iff.mp hQ_ex
        have hQ_ref' := Q_prev.refines_iff.mp hQ_ref
        let φQ := Q_prev.exists_labelling.some
        have hQ_bd : Q_prev.IsBounded t := Q_prev.isBounded_iff.mpr fun i hi ↦
          (mem_Icc.mp (hb i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
            by have := (mem_Icc.mp hi).2; omega⟩)).1).2
        have hP_bd : P_tr.IsBounded t := P_tr.isBounded_iff.mpr fun i hi ↦ by
          have hbi := hb i (mem_Icc.mpr
            ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)
          exact (Nat.le_of_dvd (mem_Icc.mp hbi.1).1 hbi.2).trans (mem_Icc.mp hbi.1).2
        obtain ⟨hQ_ne, hQ_cnt⟩ := h_cnt V Q_prev φQ (Real.rpow_nonneg hε0.le _) hε_c_bd hn_4t
          hQ_bd hQ_ex
        let φP := P_tr.exists_labelling.some
        have hε_le_c : ε ≤ ε_c := by
          have h1 := Real.rpow_le_rpow_of_exponent_ge hε0 (hε_le.trans hε₀_le1)
            (by norm_num : (1 / 3 : ℝ) ≤ 1)
          rw [Real.rpow_one] at h1; exact h1.trans hε_c_bd
        obtain ⟨_, hP_cnt⟩ := h_cnt V P_tr φP hε0.le hε_le_c hn_4t hP_bd
          (hex.truncate (by omega))
        have hb_top := hb k' (mem_Icc.mpr ⟨by omega, by omega⟩)
        obtain ⟨L, hL_eq⟩ := hb_top.2
        have ha_top_pos : 1 ≤ a k' := by
          by_contra h0; push Not at h0; rw [show a k' = 0 by omega, zero_mul] at hL_eq
          have := (mem_Icc.mp hb_top.1).1; omega
        have hL_pos : 1 ≤ L := by
          by_contra h0; push Not at h0; rw [show L = 0 by omega, mul_zero] at hL_eq
          have := (mem_Icc.mp hb_top.1).1; omega
        have hsub : k' - 1 + 1 = k' := Nat.sub_add_cancel (by omega)
        have hcard_sl : ∀ x : AddressSpace b k' (k' - 1),
            (1 : ℝ) + (b k' : ℝ) + (#(φQ.topPolyad x) : ℝ) <
              (3 / 2 : ℝ) * ε_sl ^ 3 *
                (#(polyadSupportedCliques Q_prev.finpartition k' (φQ.topPolyad x)) : ℝ) :=
          fun x ↦ by
            rw [Q_prev.polyadSupportedCliques_finpartition]
            have hK_lo : c_lo * (Fintype.card V : ℝ) ^ k' ≤
                (#(crossCliquesOf Q_prev.cluster (k' - 1) k' (φQ.topPolyad x)) : ℝ) := by
              have h1 := (hQ_cnt (k' - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
                (x.castEll hsub.symm)).1
              rw [← φQ.topPolyad_def x, hsub, div_pow] at h1
              calc c_lo * (Fintype.card V : ℝ) ^ k'
                  = (1 / 2 : ℝ) * ((Fintype.card V : ℝ) ^ k' / (2 * (t : ℝ)) ^ k') *
                      (1 / (t : ℝ)) ^ (2 ^ k') := by simp only [c_lo, div_pow, one_pow]; ring
                _ ≤ _ := h1
            have hG_hi : (#(φQ.topPolyad x) : ℝ) ≤ (Fintype.card V : ℝ) ^ (k' - 1) := by
              have hsub_p : φQ.topPolyad x ⊆ (univ : Finset V).powersetCard (k' - 1) := by
                have hPmem : φQ.topPolyad x ∈ Q_prev.polyads (k' - 1) := by
                  rw [φQ.topPolyad_def x]
                  have hk1 : k' - 1 ∈ Icc 1 (k' - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
                  exact mem_coe.mp ((φQ.polyadOfAddress_bijOn hk1).mapsTo
                    (mem_coe.mpr (hQ_ne (k' - 1) hk1 ▸ mem_univ _)))
                intro f hf
                obtain ⟨_, _, hΛ⟩ :=
                  Q_prev.polyads_partite (mem_Icc.mpr ⟨by omega, le_rfl⟩) hPmem
                exact mem_powersetCard.mpr ⟨subset_univ _, (hΛ f hf).1⟩
              have hnat_le : #(φQ.topPolyad x) ≤ (Fintype.card V) ^ (k' - 1) := by
                calc #(φQ.topPolyad x) ≤ #((univ : Finset V).powersetCard (k' - 1)) :=
                      card_le_card hsub_p
                  _ = (Fintype.card V).choose (k' - 1) := by rw [card_powersetCard, card_univ]
                  _ ≤ (Fintype.card V).descFactorial (k' - 1) := Nat.choose_le_descFactorial _ _
                  _ ≤ (Fintype.card V) ^ (k' - 1) := Nat.descFactorial_le_pow _ _
              exact_mod_cast hnat_le
            have h1_le : (1 : ℝ) + (b k' : ℝ) + (#(φQ.topPolyad x) : ℝ) ≤
                (2 + (t : ℝ)) * (Fintype.card V : ℝ) ^ (k' - 1) := by
              have hb_le : (b k' : ℝ) ≤ (t : ℝ) := by exact_mod_cast (mem_Icc.mp hb_top.1).2
              have hpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (k' - 1) := one_le_pow₀ hn_pos
              nlinarith
            have hMn_lt : (2 + (t : ℝ)) / ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo) <
                (Fintype.card V : ℝ) := by
              have h1 : (2 + (t : ℝ)) / ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo) ≤
                  (Nat.ceil ((2 + (t : ℝ)) / ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo)) : ℝ) :=
                Nat.le_ceil _
              have h2 : (M_n : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_M
              have h3 : (M_n : ℝ) =
                  (Nat.ceil ((2 + (t : ℝ)) / ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo)) : ℝ) + 1 := by
                simp only [M_n, Nat.cast_add, Nat.cast_one]
              linarith
            have hlt_n : (2 + (t : ℝ)) <
                (3 / 2 : ℝ) * ε_sl ^ 3 * c_lo * (Fintype.card V : ℝ) := by
              have hpos : (0 : ℝ) < (3 / 2 : ℝ) * ε_sl ^ 3 * c_lo := by positivity
              have := (div_lt_iff₀ hpos).mp hMn_lt; linarith
            have hpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ (k' - 1) := by positivity
            have hpow_eq : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (k' - 1) =
                (Fintype.card V : ℝ) ^ k' := by
              rw [← pow_succ', hsub]
            calc (1 : ℝ) + (b k' : ℝ) + (#(φQ.topPolyad x) : ℝ)
                ≤ (2 + (t : ℝ)) * (Fintype.card V : ℝ) ^ (k' - 1) := h1_le
              _ < ((3 / 2 : ℝ) * ε_sl ^ 3 * c_lo * (Fintype.card V : ℝ)) *
                    (Fintype.card V : ℝ) ^ (k' - 1) := mul_lt_mul_of_pos_right hlt_n hpow_pos
              _ = (3 / 2 : ℝ) * ε_sl ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ k') := by
                    rw [mul_assoc, hpow_eq]; ring
              _ ≤ (3 / 2 : ℝ) * ε_sl ^ 3 *
                    (#(crossCliquesOf Q_prev.cluster (k' - 1) k' (φQ.topPolyad x)) : ℝ) :=
                    mul_le_mul_of_nonneg_left hK_lo (by positivity)
        have htop_ex : ∀ x : AddressSpace b k' (k' - 1),
            ∃ cell : Fin (b k') → Finset (Finset V),
              (∀ c, (cell c).Nonempty) ∧
              (Pairwise fun c₁ c₂ ↦ Disjoint (cell c₁) (cell c₂)) ∧
              univ.biUnion cell =
                crossCliquesOf Q_prev.cluster (k' - 1) k' (φQ.topPolyad x) ∧
              (∀ c, IsPolyadRegular Q_prev.finpartition k' (ε ^ (1 / 3 : ℝ)) (1 / (b k' : ℝ)) 1
                (cell c) (φQ.topPolyad x)) ∧
              (∀ c, (∃ D ∈ P.parts k', cell c ⊆ D) ∨
                cell c ⊆ crossEdgesOf Q_prev.cluster k' \ crossEdgesOf P.cluster k') := fun x ↦ by
          set Qhat := φQ.topPolyad x
          set KQ := crossCliquesOf Q_prev.cluster (k' - 1) k' Qhat
          have hk'1 : k' - 1 ∈ Icc 1 (k' - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
          have hQhat_mem : Qhat ∈ Q_prev.polyads (k' - 1) := by
            simp only [Qhat, φQ.topPolyad_def x]
            exact mem_coe.mp ((φQ.polyadOfAddress_bijOn hk'1).mapsTo
              (mem_coe.mpr (hQ_ne (k' - 1) hk'1 ▸ mem_univ _)))
          have hKQ_ne : KQ.Nonempty := by
            have hne' := (φQ.mem_nonemptyAddresses_iff_crossCliques_nonempty hk'1).mp
              (hQ_ne (k' - 1) hk'1 ▸ mem_univ (x.castEll hsub.symm))
            rwa [← φQ.topPolyad_def x, hsub] at hne'
          have hKQ_img : KQ ∈ (univ : Finset (AddressSpace b (k' - 1 + 1) (k' - 1))).image
              (fun z ↦ crossCliquesOf Q_prev.cluster (k' - 1) (k' - 1 + 1)
                (φQ.polyadOfAddress (k' - 1) z)) :=
            mem_image.mpr ⟨x.castEll hsub.symm, mem_univ _, by
              simp only [KQ, Qhat, φQ.topPolyad_def x, hsub]⟩
          have htr_cl : P_tr.cluster = P.cluster := P.truncate_cluster (by omega)
          have href_cl := PartitePartitionFamily.Refines.polyad_crossCliques_refines
            Q_prev hQ_ref φQ φP hk'1 KQ hKQ_img
          rcases href_cl with ⟨KP, hKP_img, hKQ_sub_KP⟩ | hKQ_noncross
          · rcases mem_image.mp hKP_img with ⟨y, _, rfl⟩
            set Phat := φP.polyadOfAddress (k' - 1) y
            have hPhat_tr : Phat ∈ P_tr.polyads (k' - 1) := by
              have hy_ne : y ∈ φP.nonemptyAddresses (k' - 1) le_rfl :=
                (φP.mem_nonemptyAddresses_iff_crossCliques_nonempty hk'1).mpr
                  (hKQ_ne.mono hKQ_sub_KP)
              exact mem_coe.mp ((φP.polyadOfAddress_bijOn hk'1).mapsTo (mem_coe.mpr hy_ne))
            have hPhat_P : Phat ∈ P.polyads (k' - 1) :=
              P.truncate_polyads (by omega : 2 ≤ k') hk'1 ▸ hPhat_tr
            have hKQ_sub_KP' : KQ ⊆ crossCliquesOf P_tr.cluster (k' - 1) k' Phat := by
              rwa [hsub] at hKQ_sub_KP
            have hQsubP : Qhat ⊆ Phat :=
              hQ_ref.polyad_subset_of_crossCliques_subset hk'1 hQhat_mem hPhat_tr hKQ_sub_KP'
            have hα_ratio : α₀ * (#(polyadSupportedCliques P.finpartition k' Phat) : ℝ) ≤
                (#(polyadSupportedCliques Q_prev.finpartition k' Qhat) : ℝ) := by
              rw [P.polyadSupportedCliques_finpartition, Q_prev.polyadSupportedCliques_finpartition]
              have hP_hi := (hP_cnt (k' - 1) hk'1 y).2
              have hQ_lo := (hQ_cnt (k' - 1) hk'1 (x.castEll hsub.symm)).1
              rw [← φQ.topPolyad_def x, hsub] at hQ_lo
              rw [hsub, htr_cl] at hP_hi
              have ha1_ge1 : (1 : ℝ) ≤ (a 1 : ℝ) := by
                have := P.k_le_a1; exact_mod_cast (by omega : 1 ≤ a 1)
              have hdiv_le : 2 * (Fintype.card V : ℝ) / (a 1 : ℝ) ≤
                  2 * (Fintype.card V : ℝ) := div_le_self (by positivity) ha1_ge1
              have hP_hi2 : (#(crossCliquesOf P.cluster (k' - 1) k' Phat) : ℝ) ≤
                  (3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ)) ^ k' :=
                hP_hi.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hdiv_le _) (by norm_num))
              calc α₀ * (#(crossCliquesOf P.cluster (k' - 1) k' Phat) : ℝ)
                  ≤ α₀ * ((3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ)) ^ k') :=
                    mul_le_mul_of_nonneg_left hP_hi2 hα₀_pos.le
                _ = (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ k' *
                      (1 / (t : ℝ)) ^ (2 ^ k') := by
                    have h4 : (4 : ℝ) ^ k' = (2 : ℝ) ^ k' * (2 : ℝ) ^ k' := by
                      rw [← mul_pow]; norm_num
                    simp only [α₀, div_pow, mul_pow, one_pow, h4]; field_simp
                _ ≤ _ := hQ_lo
            let ψP := P.exists_labelling.some
            have hk'1P : k' - 1 ∈ Icc 1 (k' + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
            obtain ⟨zP, hzP_ne, hzP_eq⟩ := (ψP.polyadOfAddress_bijOn hk'1P).surjOn
              (mem_coe.mpr hPhat_P)
            let D_of : Fin (a k') → Finset (Finset V) :=
              fun u ↦ ψP.cellOfAddress (k' - 1) zP u.1
            have hD_bij := ψP.cellOfAddress_bijOn (j := k' - 1) (by omega) (by omega)
            have hD_mem : ∀ u : Fin (a k'), D_of u ∈ P.parts k' := fun u ↦ by
              have hm := mem_coe.mp (hD_bij.mapsTo (Set.mk_mem_prod hzP_ne
                (mem_coe.mpr (mem_range.mpr (by rw [hsub]; exact u.2)))))
              dsimp only at hm; rwa [hsub] at hm
            have hD_cov : univ.biUnion D_of = crossCliquesOf P.cluster (k' - 1) k' Phat := by
              have hcov := ψP.cellOfAddress_refines_polyadOfAddress (j := k' - 1)
                (by omega) (by omega) zP
              rw [hzP_eq] at hcov
              have hcl : crossCliquesOf P.cluster (k' - 1) (k' - 1 + 1) Phat =
                  crossCliquesOf P.cluster (k' - 1) k' Phat := by rw [hsub]
              have ha' : a (k' - 1 + 1) = a k' := congrArg a hsub
              rw [hcl, ha'] at hcov; rw [← hcov]; ext e
              simp only [mem_biUnion, mem_univ, mem_range, true_and]
              exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, hu⟩, fun ⟨c, hc, hce⟩ ↦ ⟨⟨c, hc⟩, hce⟩⟩
            have hD_sub : ∀ u : Fin (a k'),
                D_of u ⊆ crossCliquesOf P.cluster (k' - 1) k' Phat := fun u ↦
              hD_cov ▸ subset_biUnion_of_mem D_of (mem_univ u)
            have hD_inj : Function.Injective D_of := fun u₁ u₂ heq ↦ Fin.ext <|
              congrArg Prod.snd (hD_bij.injOn
                (Set.mk_mem_prod hzP_ne (mem_coe.mpr (mem_range.mpr (by rw [hsub]; exact u₁.2))))
                (Set.mk_mem_prod hzP_ne (mem_coe.mpr (mem_range.mpr (by rw [hsub]; exact u₂.2))))
                heq)
            have hslice_D : ∀ u : Fin (a k'), ∃ sp : Fin L → Finset (Finset V),
                (Pairwise fun i j ↦ Disjoint (sp i) (sp j)) ∧
                univ.biUnion sp = D_of u ∩ KQ ∧
                (∀ i, IsPolyadRegular Q_prev.finpartition k' (ε ^ (1 / 3 : ℝ))
                  (1 / (b k' : ℝ)) 1 (sp i) Qhat) := fun u ↦ by
              have hregP : IsPolyadRegular P.finpartition k' ε (1 / (a k' : ℝ)) 1
                  (D_of u) Phat := hex'.2.2 k' (mem_Icc.mpr ⟨by omega, le_rfl⟩) Phat hPhat_P
                    (D_of u) (hD_mem u) (hD_sub u)
              have hregQ_base : IsPolyadRegular Q_prev.finpartition k' ε_sl (1 / (a k' : ℝ)) 1
                  (D_of u) Qhat := by
                have hK_eq_sub : ∀ Q' ⊆ Qhat,
                    polyadSupportedCliques Q_prev.finpartition k' Q' =
                      polyadSupportedCliques P.finpartition k' Q' := fun Q' hQ' ↦ by
                  rw [Q_prev.polyadSupportedCliques_finpartition,
                    P.polyadSupportedCliques_finpartition]
                  ext e; simp only [mem_crossCliquesOf]
                  refine ⟨fun ⟨he, hsub'⟩ ↦ ⟨?_, hsub'⟩, fun ⟨he, hsub'⟩ ↦ ⟨?_, hsub'⟩⟩
                  · have heKQ : e ∈ KQ := mem_crossCliquesOf.mpr ⟨he, hsub'.trans hQ'⟩
                    exact (mem_crossCliquesOf.mp (htr_cl ▸ hKQ_sub_KP' heKQ)).1
                  · exact hQ_ref.crossEdgesOf_subset k' (htr_cl.symm ▸ he)
                have hsl := hregP.slice_one hε0.le hα₀_pos hα₀_le1 hQsubP
                  (hK_eq_sub Qhat Subset.rfl ▸ hα_ratio)
                rw [isPolyadRegular_one_iff] at hsl ⊢
                intro Q' hQ' hpos hge
                rw [hK_eq_sub Q' hQ'] at hpos hge ⊢
                rw [hK_eq_sub Qhat Subset.rfl] at hge
                exact hsl Q' hQ' hpos hge
              have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
              have hcard_L : (1 : ℝ) + (L : ℝ) + (#Qhat : ℝ) <
                  (3 / 2 : ℝ) * ε_sl ^ 3 *
                    (#(polyadSupportedCliques Q_prev.finpartition k' Qhat) : ℝ) := by
                have hLb : (L : ℝ) ≤ (b k' : ℝ) := by
                  exact_mod_cast (by nlinarith : L ≤ b k')
                linarith [hcard_sl x]
              obtain ⟨sp, hsp_disj, hsp_cov, hsp_reg, _⟩ := exists_polyad_weighted_slicing
                hregQ_base hε_sl0 hε_sl1 (w := fun _ : Fin L ↦ 1 / (L : ℝ))
                (fun _ ↦ by positivity) (by simp [mul_inv_cancel₀ hLposR.ne']) hcard_L
              refine ⟨sp, hsp_disj,
                by rwa [Q_prev.polyadSupportedCliques_finpartition] at hsp_cov, fun i ↦ ?_⟩
              have hdens : 1 / (L : ℝ) * (1 / (a k' : ℝ)) = 1 / (b k' : ℝ) := by
                rw [hL_eq, Nat.cast_mul]; ring
              exact (hdens ▸ hsp_reg i).mono_delta h3_le
            let e_bk : Fin (a k') × Fin L ≃ Fin (b k') :=
              finProdFinEquiv.trans (finCongr hL_eq.symm)
            let cell : Fin (b k') → Finset (Finset V) :=
              fun c ↦ (hslice_D (e_bk.symm c).1).choose (e_bk.symm c).2
            have hcell_reg : ∀ c, IsPolyadRegular Q_prev.finpartition k' (ε ^ (1 / 3 : ℝ))
                (1 / (b k' : ℝ)) 1 (cell c) Qhat := fun c ↦
              (hslice_D (e_bk.symm c).1).choose_spec.2.2 (e_bk.symm c).2
            have hcell_sub : ∀ c, cell c ⊆ D_of (e_bk.symm c).1 ∩ KQ := fun c ↦ by
              have hcov := (hslice_D (e_bk.symm c).1).choose_spec.2.1
              rw [← hcov]
              exact subset_biUnion_of_mem _ (mem_univ (e_bk.symm c).2)
            refine ⟨cell, fun c ↦ ?_, fun c₁ c₂ hne_c ↦ ?_, ?_, hcell_reg, fun c ↦
              Or.inl ⟨D_of (e_bk.symm c).1, hD_mem _, (hcell_sub c).trans inter_subset_left⟩⟩
            · have habs := (hcell_reg c).abs_density_sub_le
                (by rwa [Q_prev.polyadSupportedCliques_finpartition])
                (Real.rpow_le_one hε0.le (hε_le.trans hε₀_le1) (by norm_num))
              have hinv : 1 / (t : ℝ) ≤ 1 / (b k' : ℝ) := one_div_le_one_div_of_le
                (Nat.cast_pos.mpr (mem_Icc.mp hb_top.1).1)
                (by exact_mod_cast (mem_Icc.mp hb_top.1).2)
              set KQ' := polyadSupportedCliques Q_prev.finpartition k' Qhat
              have hpos : (0 : ℝ) < (#(cell c ∩ KQ') : ℝ) / (#KQ' : ℝ) := by
                linarith [(abs_le.mp habs).1]
              have hcard_pos : 0 < #(cell c ∩ KQ') := by
                by_contra h0; push Not at h0
                rw [show #(cell c ∩ KQ') = 0 by omega, Nat.cast_zero, zero_div] at hpos
                exact lt_irrefl 0 hpos
              exact (card_pos.mp hcard_pos).mono inter_subset_left
            · dsimp only [cell]
              have hne' := e_bk.symm.injective.ne hne_c
              by_cases hu : (e_bk.symm c₁).1 = (e_bk.symm c₂).1
              · rw [hu]
                exact (hslice_D (e_bk.symm c₂).1).choose_spec.1 fun hi ↦ hne' (Prod.ext hu hi)
              · exact (P.parts_disjoint k' (mem_Icc.mpr ⟨by omega, le_rfl⟩)
                  (hD_mem _) (hD_mem _) (fun h ↦ hu (hD_inj h))).mono
                  ((hcell_sub c₁).trans inter_subset_left)
                  ((hcell_sub c₂).trans inter_subset_left)
            · ext e; simp only [mem_biUnion, mem_univ, true_and]
              refine ⟨fun ⟨c, he⟩ ↦ (mem_inter.mp (hcell_sub c he)).2, fun heKQ ↦ ?_⟩
              have heKP : e ∈ crossCliquesOf P.cluster (k' - 1) k' Phat :=
                htr_cl ▸ hKQ_sub_KP' heKQ
              obtain ⟨u, _, heuD⟩ := mem_biUnion.mp (hD_cov.symm ▸ heKP)
              have heu : e ∈ D_of u ∩ KQ := mem_inter.mpr ⟨heuD, heKQ⟩
              obtain ⟨i, _, hei⟩ := mem_biUnion.mp ((hslice_D u).choose_spec.2.1.symm ▸ heu)
              exact ⟨e_bk (u, i), by dsimp only [cell]; rw [e_bk.symm_apply_apply]; exact hei⟩
          · rw [hsub] at hKQ_noncross
            have hreg_full : IsPolyadRegular Q_prev.finpartition k' ε_sl 1 1
                ((univ : Finset V).powersetCard k') Qhat := by
              rw [isPolyadRegular_one_iff]; intro Q' _ hpos _
              have hsub' : polyadSupportedCliques Q_prev.finpartition k' Q' ⊆
                  (univ : Finset V).powersetCard k' := fun e he ↦ by
                rw [Q_prev.polyadSupportedCliques_finpartition] at he
                exact mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp
                  (mem_crossCliquesOf.mp he).1).1⟩
              rw [inter_eq_right.mpr hsub', div_self (Nat.cast_pos.mpr hpos).ne',
                sub_self, abs_zero]
              exact hε_sl0.le
            have hbk_pos : (0 : ℝ) < (b k' : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hb_top.1).1
            obtain ⟨cell, hdisj, hcov, hreg, _⟩ := exists_polyad_weighted_slicing hreg_full
              hε_sl0 hε_sl1 (w := fun _ : Fin (b k') ↦ 1 / (b k' : ℝ))
              (fun _ ↦ by positivity) (by simp [mul_inv_cancel₀ hbk_pos.ne']) (hcard_sl x)
            have hKQ_sub_pow : KQ ⊆ (univ : Finset V).powersetCard k' := fun e he ↦
              mem_powersetCard.mpr
                ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
            have hcov' : univ.biUnion cell = KQ := by
              rw [Q_prev.polyadSupportedCliques_finpartition] at hcov
              exact hcov.trans (inter_eq_right.mpr hKQ_sub_pow)
            have hreg' : ∀ c, IsPolyadRegular Q_prev.finpartition k' (ε ^ (1 / 3 : ℝ))
                (1 / (b k' : ℝ)) 1 (cell c) Qhat := fun c ↦ by
              have h1 := (hreg c).mono_delta h3_le
              rwa [mul_one] at h1
            refine ⟨cell, fun c ↦ ?_, hdisj, hcov', hreg', fun c ↦
              Or.inr ((hcov' ▸ subset_biUnion_of_mem cell (mem_univ c)).trans
                (htr_cl ▸ hKQ_noncross))⟩
            have habs := (hreg' c).abs_density_sub_le
              (by rwa [Q_prev.polyadSupportedCliques_finpartition])
              (Real.rpow_le_one hε0.le (hε_le.trans hε₀_le1) (by norm_num))
            have hinv : 1 / (t : ℝ) ≤ 1 / (b k' : ℝ) := one_div_le_one_div_of_le
              (Nat.cast_pos.mpr (mem_Icc.mp hb_top.1).1) (by exact_mod_cast (mem_Icc.mp hb_top.1).2)
            set KQ' := polyadSupportedCliques Q_prev.finpartition k' Qhat
            have hpos : (0 : ℝ) < (#(cell c ∩ KQ') : ℝ) / (#KQ' : ℝ) := by
              linarith [(abs_le.mp habs).1]
            have hcard_pos : 0 < #(cell c ∩ KQ') := by
              by_contra h0; push Not at h0
              rw [show #(cell c ∩ KQ') = 0 by omega, Nat.cast_zero, zero_div] at hpos
              exact lt_irrefl 0 hpos
            exact (card_pos.mp hcard_pos).mono inter_subset_left
        have hka1_b : k' + 1 ≤ b 1 := by
          have hb1 := hb 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
          exact P.k_le_a1.trans (Nat.le_of_dvd (mem_Icc.mp hb1.1).1 hb1.2)
        obtain ⟨Q, hQcl, hQparts, hQpoly, hQtop_mem, _, hQpair⟩ := Q_prev.extendTop φQ hka1_b
          hQ_ne (fun x ↦ (htop_ex x).choose) (fun x ↦ (htop_ex x).choose_spec.1)
          (fun x ↦ (htop_ex x).choose_spec.2.1) (fun x ↦ (htop_ex x).choose_spec.2.2.1)
        have hQfin : Q.finpartition = Q_prev.finpartition :=
          Finpartition.ext (by simp [finpartition_parts, hQcl])
        have htr_cl : P_tr.cluster = P.cluster := P.truncate_cluster (by omega)
        refine ⟨Q, Q.isExactEquitable_iff.mpr
            ⟨hQ_ex'.1, fun s ↦ hQcl ▸ hQ_ex'.2.1 s, fun j hj Phat hPhat C hC hCsub ↦ ?_⟩,
          Q.refines_iff.mpr ⟨hQcl ▸ htr_cl ▸ hQ_ref'.1, fun j hj C hC ↦ ?_⟩⟩
        · by_cases hjm : j ≤ k' - 1
          · rw [hQparts j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩)] at hC
            rw [hQpoly (j - 1) (mem_Icc.mpr
              ⟨by have := (mem_Icc.mp hj).1; omega, by omega⟩)] at hPhat
            rw [hQfin]
            exact hQ_ex'.2.2 j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩) Phat hPhat C hC
              (hQcl ▸ hCsub)
          · obtain rfl : j = k' := by have := (mem_Icc.mp hj).2; omega
            obtain ⟨x, c, rfl, rfl⟩ := hQpair Phat hPhat C hC hCsub
            rw [hQfin]; exact (htop_ex x).choose_spec.2.2.2.1 c
        · by_cases hjm : j ≤ k' - 1
          · have hj' : j ∈ Icc 2 (k' - 1) := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩
            rw [hQcl]; rw [hQparts j hj'] at hC
            have htr_p : P_tr.parts j = P.parts j :=
              congrFun (P.truncate_parts (by omega : 2 ≤ k')) j
            exact htr_cl ▸ htr_p ▸ hQ_ref'.2 j hj' C hC
          · obtain rfl : j = k' := by have := (mem_Icc.mp hj).2; omega
            obtain ⟨x, c, rfl⟩ := hQtop_mem C hC
            rw [hQcl]; exact (htop_ex x).choose_spec.2.2.2.2 c

/-- Nontrivial positive and negative witnesses for `IsEquitable`, `IsExactEquitable`,
`IsPerfectlyRegular`, and `IsDensityPartition`. -/
theorem exists_equitable_witnesses :
    (∃ (a : ℕ → ℕ) (P : PartitePartitionFamily 2 a (Fin 2)) (φ : P.Labelling),
      P.IsExactEquitable (1 / 2) 0 ∧ P.IsEquitable (1 / 2) 0 0 ∧
      P.IsPerfectlyRegular 0 (univ.powersetCard 2) ∧
      P.IsDensityPartition φ 0 (fun _ ↦ 1) (univ.powersetCard 2)) ∧
    (∃ (a : ℕ → ℕ) (P : PartitePartitionFamily 2 a (Fin 4)),
      ¬ P.IsExactEquitable (1 / 2) 0 ∧ ¬ P.IsEquitable (1 / 2) 0 0) := by
  let a2 : ℕ → ℕ := fun _ ↦ 2
  let P2 : PartitePartitionFamily 2 a2 (Fin 2) :=
    { two_le_k := le_rfl, k_le_a1 := le_rfl, cluster := fun i ↦ {i},
      cluster_disjoint := fun i j h ↦ disjoint_singleton.mpr h,
      cluster_nonempty := fun i ↦ singleton_nonempty i,
      cluster_cover := by ext x; simp, parts := fun _ ↦ ∅,
      parts_nonempty := fun _ h ↦ by simp at h, parts_disjoint := fun _ h ↦ by simp at h,
      parts_cover := fun _ h ↦ by simp at h, parts_refines := fun _ h ↦ by simp at h,
      parts_card_in_polyad := fun _ h ↦ by simp at h }
  let φ2 : P2.Labelling := ⟨fun _ _ ↦ 0, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hfull : ∀ G : Finset (Finset (Fin 2)),
      IsPolyadRegular P2.finpartition 2 0 1 1 (univ.powersetCard 2) G := fun G ↦ by
    rw [isPolyadRegular_one_iff]; intro Q _ hpos _
    have hsub : polyadSupportedCliques P2.finpartition 2 Q ⊆ univ.powersetCard 2 :=
      fun e he ↦ by
        rw [P2.polyadSupportedCliques_finpartition] at he
        exact mem_powersetCard.mpr
          ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
    rw [inter_eq_right.mpr hsub, div_self (Nat.cast_pos.mpr hpos).ne', sub_self, abs_zero]
  let P4 : PartitePartitionFamily 2 a2 (Fin 4) :=
    { two_le_k := le_rfl, k_le_a1 := le_rfl,
      cluster := fun i ↦ if i = 0 then {0} else {1, 2, 3},
      cluster_disjoint := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢,
      cluster_nonempty := fun i ↦ by fin_cases i <;> simp,
      cluster_cover := by decide, parts := fun _ ↦ ∅,
      parts_nonempty := fun _ h ↦ by simp at h, parts_disjoint := fun _ h ↦ by simp at h,
      parts_cover := fun _ h ↦ by simp at h, parts_refines := fun _ h ↦ by simp at h,
      parts_card_in_polyad := fun _ h ↦ by simp at h }
  refine ⟨⟨a2, P2, φ2,
      P2.isExactEquitable_iff.mpr
        ⟨by norm_num [a2], fun i ↦ Or.inl (by simp [P2, a2]), fun _ h ↦ by simp at h⟩,
      P2.isEquitable_iff.mpr
        ⟨by norm_num [a2], fun i ↦ by simp [P2, a2], fun _ h ↦ by simp at h⟩,
      P2.isPerfectlyRegular_iff.mpr fun Phat _ ↦ ⟨1, ⟨by norm_num, le_rfl⟩, hfull Phat⟩,
      P2.isDensityPartition_iff.mpr fun x ↦ hfull _⟩,
    ⟨a2, P4, fun h ↦ by have := (P4.isExactEquitable_iff.mp h).2.1 0; simp [P4, a2] at this,
      fun h ↦ by have := ((P4.isEquitable_iff.mp h).2.1 0).1; norm_num [P4, a2] at this⟩⟩

end ExtensionAndRefinement

end PartitePartitionFamily

end TauCeti
