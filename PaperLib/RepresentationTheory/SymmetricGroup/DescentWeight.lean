/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.MurnaghanNakayama
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.Combinatorics.Young.SkewRibbonTableau
import PaperLib.RepresentationTheory.SymmetricGroup.BorderStripWeight
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Fixed-Point Peeling and Standard-Tableau Descent-Weight Character Formulas

This module develops fixed-point peeling expansions for symmetric-group characters via skew
standard Young tableaux and Roichman's standard-tableau descent-weight formulas for
transpositions and $3$-cycles. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.roichmanThreeCycleWeight`: Roichman's unimodal
  standard-tableau descent-set weight for $3$-cycles.

## Main results

* `PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_eq_sum_skewStandardCount_mul_spechtChar`,
  `PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_swap_eq_sub_skewStandardCount`,
  `PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_threeCycle_eq_skewStandardCount`,
`PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_threeCycle_eq_sum_roichmanThreeCycleWeight`
  fixed-point peeling and standard-tableau descent-weight expansions.

## References

* Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485. DOI: `10.1007/s002220050083`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, New York, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

open scoped BigOperators
open PaperLib.YoungDiagram (SkewRibbonTableau)
open TauCeti (StandardYoungTableau SkewStandardYoungTableau spechtChar spechtCharValue
  standardCount)
open TauCeti.Nat.Partition (ones singletonSecondRow)
open YoungDiagram (ofPartition)

namespace PaperLib.RepresentationTheory.SymmetricGroup

private lemma ofPartition_cast {a b : ℕ} (h : a = b) (ν : a.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) ν) = ofPartition ν := by subst h; rfl

/-! ### Fixed-Point Peeling and Standard-Tableau Descent-Weight Formulas -/

private theorem isCycle_swap_of_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Equiv.swap u v).IsCycle :=
  ⟨u, by rw [Equiv.swap_apply_left]; exact huv.symm, fun y hy ↦ by
    by_cases hyu : y = u
    · exact ⟨0, by simp [hyu]⟩
    · by_cases hyv : y = v
      · exact ⟨1, by simp [hyv]⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv] at hy⟩

private theorem isCycle_finRotate_three : (finRotate 3).IsCycle :=
  ⟨0, by decide, fun y _ ↦ ⟨y.val, by fin_cases y <;> decide⟩⟩

private theorem cycleType_finRotate_three : (finRotate 3).cycleType = {3} := by
  have hsupp : (finRotate 3).support = Finset.univ := by ext y; fin_cases y <;> decide
  rw [isCycle_finRotate_three.cycleType, hsupp]; decide

private theorem spechtChar_eq_spechtCharValue_of_parts_eq {n : ℕ} (lam ρ : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = ρ.parts) :
    spechtChar lam σ = spechtCharValue lam ρ := by
  refine (TauCeti.spechtCharValue_eq_spechtChar lam ρ ?_).symm
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]; apply Nat.Partition.ext
  rw [TauCeti.partitionEquivConjClasses_symm_mk]
  change (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition).parts = ρ.parts
  rw [TauCeti.parts_equivCast (Fintype.card_fin n)]; exact hσ

private theorem sum_sign_skewRibbonTableau_ones {k : ℕ} (inner outer : YoungDiagram)
    (hk : outer.card - inner.card = k) :
    (∑ T : {T : SkewRibbonTableau inner outer k // T.stepLen = fun _ : Fin k ↦ 1}, T.1.sign) =
      (Fintype.card (SkewStandardYoungTableau inner outer) : ℤ) := by
  by_cases hle : inner ≤ outer
  · let τ : (outer.card - inner.card).Partition :=
      Equiv.cast (congrArg Nat.Partition hk.symm) (ones k)
    have hτ : τ = ones (outer.card - inner.card) := by
      apply Nat.Partition.ext
      change (Equiv.cast (congrArg Nat.Partition hk.symm) (ones k)).parts = _
      rw [TauCeti.parts_equivCast hk.symm, TauCeti.Nat.Partition.ones_parts,
        TauCeti.Nat.Partition.ones_parts, hk]
    have hα : Multiset.ofList (List.ofFn (fun _ : Fin k ↦ 1)) = τ.parts := by
      rw [hτ, TauCeti.Nat.Partition.ones_parts, hk, List.ofFn_const, Multiset.coe_replicate]
    rw [← skewSpechtCharValue_eq_sum_skewRibbonTableau inner outer τ _ hα, hτ,
      YoungDiagram.skewSpechtCharValue_ones, YoungDiagram.skewSpechtChar_one]
  · have : IsEmpty {T : SkewRibbonTableau inner outer k // T.stepLen = fun _ : Fin k ↦ 1} :=
      ⟨fun T ↦ (SkewRibbonTableau.isEmpty_of_not_le hle).false T.1⟩
    have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T ↦ hle T.le⟩; simp

private theorem spechtChar_eq_sum_skewStandardCount_mul_aux {s k n : ℕ} (hn : s + k = n)
    (lam : n.Partition) (σ : Equiv.Perm (Fin n)) (hs : σ.support.card = s) :
    spechtChar lam σ = ∑ gamma : s.Partition,
      (Fintype.card (SkewStandardYoungTableau (ofPartition gamma) (ofPartition lam)) : ℤ) *
        spechtCharValue gamma (Equiv.cast (congrArg Nat.Partition hs) (supportPartition σ)) := by
  subst hn; let ρ : s.Partition := Equiv.cast (congrArg Nat.Partition hs) (supportPartition σ)
  have hρ_parts : ρ.parts = σ.cycleType := by
    dsimp only [ρ]; rw [TauCeti.parts_equivCast hs, supportPartition_parts]
  have hpart : σ.partition.parts = (PaperLib.Nat.Partition.add ρ (ones k)).parts := by
    rw [Equiv.Perm.parts_partition, PaperLib.Nat.Partition.add_parts,
      TauCeti.Nat.Partition.ones_parts, hρ_parts, Fintype.card_fin, hs, Nat.add_sub_cancel_left]
  have hα : Multiset.ofList (List.ofFn (fun _ : Fin k ↦ 1)) = (ones k).parts := by
    rw [TauCeti.Nat.Partition.ones_parts, List.ofFn_const, Multiset.coe_replicate]
  rw [spechtChar_eq_spechtCharValue_of_parts_eq lam _ hpart,
    spechtCharValue_add_eq_sum_skewRibbonTableau lam ρ (ones k) _ hα]
  refine Finset.sum_congr rfl fun gamma _ ↦ ?_
  rw [sum_sign_skewRibbonTableau_ones _ _ (by simp only [YoungDiagram.card_ofPartition]; omega)]

/-- **Fixed-point peeling character expansion**: separating the `n - |supp(σ)|` fixed points of
`σ` yields `χ^λ(σ) = ∑_{γ ⊢ |supp(σ)|} |SYT(λ / γ)| · χ^γ_{suppPart(σ)}`. -/
theorem spechtChar_eq_sum_skewStandardCount_mul_spechtChar {n : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    spechtChar lam σ = ∑ gamma : σ.support.card.Partition,
      (Fintype.card (SkewStandardYoungTableau (ofPartition gamma) (ofPartition lam)) : ℤ) *
        spechtCharValue gamma (supportPartition σ) :=
  spechtChar_eq_sum_skewStandardCount_mul_aux (Nat.add_sub_of_le
    (by simpa [Fintype.card_fin] using Finset.card_le_univ σ.support)) lam σ rfl

private lemma multiset_eq_zero_of_pos_sum_zero (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x)
    (hs : s.sum = 0) : s = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have := hp x hx; have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx; omega

private theorem partition_two_cases (mu : (2 : ℕ).Partition) :
    mu = Nat.Partition.indiscrete 2 ∨ mu = ones 2 := by
  by_cases h2 : (2 : ℕ) ∈ mu.parts
  · left; apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
    rw [mu.parts_sum, Multiset.sum_cons] at hs
    have h0 := multiset_eq_zero_of_pos_sum_zero (mu.parts.erase 2)
      (fun x hx ↦ mu.parts_pos (Multiset.mem_of_mem_erase hx)) (by omega)
    simpa [h0] using (Multiset.cons_erase h2).symm
  · right; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
    have hrep : mu.parts = Multiset.replicate mu.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun a ha ↦ by
        have := mu.parts_pos ha; have := mu.le_of_mem_parts ha
        have : a ≠ 2 := fun he ↦ h2 (he ▸ ha); omega
    have hc := congrArg Multiset.sum hrep
    rw [mu.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hc
    exact hrep.trans (congrArg (fun k ↦ Multiset.replicate k 1) hc.symm)

private theorem partition_three_cases (mu : (3 : ℕ).Partition) :
    mu = Nat.Partition.indiscrete 3 ∨ mu = singletonSecondRow 1 ∨ mu = ones 3 := by
  by_cases h3 : 3 ∈ mu.parts
  · left; apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h3)
    rw [Multiset.sum_cons, mu.parts_sum] at hs
    have h0 := multiset_eq_zero_of_pos_sum_zero (mu.parts.erase 3)
      (fun x hx ↦ mu.parts_pos (Multiset.mem_of_mem_erase hx)) (by omega)
    simpa [h0] using (Multiset.cons_erase h3).symm
  · by_cases h2 : 2 ∈ mu.parts
    · right; left; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, mu.parts_sum] at hs
      have h1 : 1 ∈ mu.parts.erase 2 := by
        rcases Multiset.empty_or_exists_mem (mu.parts.erase 2) with h0 | ⟨a, ha⟩
        · rw [h0, Multiset.sum_zero] at hs; omega
        · have := mu.parts_pos (Multiset.mem_of_mem_erase ha)
          have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a ha
          exact (show a = 1 by omega) ▸ ha
      have hs1 := congrArg Multiset.sum (Multiset.cons_erase h1); rw [Multiset.sum_cons] at hs1
      have h0 := multiset_eq_zero_of_pos_sum_zero ((mu.parts.erase 2).erase 1) (fun x hx ↦
        mu.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))) (by omega)
      have hsub : mu.parts.erase 2 = {1} := by
        have h1e := (Multiset.cons_erase h1).symm; rw [h0, Multiset.cons_zero] at h1e; exact h1e
      have h2e := (Multiset.cons_erase h2).symm; rw [hsub] at h2e; exact h2e
    · right; right; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
      have hrep : mu.parts = Multiset.replicate mu.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun a ha ↦ by
          have := mu.parts_pos ha; have := mu.le_of_mem_parts ha
          have : a ≠ 2 := fun h ↦ h2 (h ▸ ha); have : a ≠ 3 := fun h ↦ h3 (h ▸ ha); omega
      have hc := congrArg Multiset.sum hrep
      rw [mu.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hc
      exact hrep.trans (congrArg (fun k ↦ Multiset.replicate k 1) hc.symm)

private theorem spechtChar_one_singletonSecondRow_one :
    spechtChar (singletonSecondRow 1) 1 = 2 := by
  let lam := singletonSecondRow 1; let D := ofPartition lam
  have hD_card : D.card = 3 := YoungDiagram.card_ofPartition lam
  have hrow0 : D.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hrow1 : D.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hcol0 : D.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have hcol1 : D.colLen 1 = 1 := le_antisymm (by
    by_contra hgt; have := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < D.colLen 1)); omega)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
  have hcells : D.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hj ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega⟩
    have hi : i < 2 := hcol0 ▸ YoungDiagram.mem_iff_lt_colLen.mp
      (D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩)
        (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
  have hhl : ∏ c ∈ D.cells, D.hookLength c = 3 := by
    rw [hcells, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow0, hrow1, hcol0, hcol1]; norm_num
  have hfrt := TauCeti.standardCount_mul_prod_hookLength D
  rw [hhl, hD_card, show Nat.factorial 3 = 6 from rfl] at hfrt
  have hcnt : standardCount D = 2 := by omega
  rw [spechtChar_one_eq_standardCount, show ofPartition lam = D from rfl, hcnt]; rfl

private theorem spechtChar_finRotate_three_singletonSecondRow :
    spechtChar (singletonSecondRow 1) (finRotate 3) = -1 := by
  let lam := singletonSecondRow 1; let D := ofPartition lam
  have hD_card : D.card = 3 := YoungDiagram.card_ofPartition lam
  have hcol0 : D.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have hrow1 : D.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hx0 : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hrem : D.removeRimHook (0, 0) = ⊥ := by
    refine YoungDiagram.ext_iff.mpr (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_removeRimHook hx0, YoungDiagram.removeRimHookRowLen_def, hcol0]
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false, not_lt]
    split_ifs with h1 h2 h3
    · omega
    · have hi0 : i = 0 := by omega
      subst hi0; rw [show (0 + 1 : ℕ) = 1 from rfl, hrow1]; omega
    · omega
    · have hri : D.rowLen i = 0 := Nat.eq_zero_of_not_pos fun hp ↦ by
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp); omega
      omega
  have hrim : D.IsRimHook ⊥ := hrem ▸ YoungDiagram.isRimHook_removeRimHook hx0
  have hht : D.rimHookHeight ⊥ = 1 := by
    rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hx0, YoungDiagram.legLength_def, hcol0]
    norm_num
  have hS : (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + 3 = D.card) = {⊥} := by
    ext ν; simp only [Finset.mem_filter, YoungDiagram.mem_rimHookSubdiagrams, Finset.mem_singleton]
    refine ⟨fun ⟨_, hc⟩ ↦ YoungDiagram.ext_iff.mpr (Finset.ext fun c ↦ ?_),
      fun h ↦ h ▸ ⟨hrim, by simp [hD_card]⟩⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hm; have := Finset.card_pos.mpr ⟨c, hm⟩; change 0 < ν.card at this; omega
  have hR := rimHookSignedRatioSum_eq_spechtChar_div_one lam cycleType_finRotate_three
  rw [rimHookSignedRatioSum_def] at hR
  change ∑ ν ∈ D.rimHookSubdiagrams.filter (fun ν ↦ ν.card + 3 = D.card), _ = _ at hR
  rw [hS, Finset.sum_singleton, hht, rimHookDegreeRatio_def] at hR
  have hbot1 : standardCount ⊥ = 1 := by
    have := YoungDiagram.skewSpechtChar_bot_one ⊥; rw [YoungDiagram.skewSpechtChar_self] at this
    exact_mod_cast this.symm
  have hdeg2 : spechtChar lam 1 = 2 := spechtChar_one_singletonSecondRow_one
  have hD2 : standardCount D = 2 := by
    have h1 := spechtChar_one_eq_standardCount lam
    change spechtChar lam 1 = (standardCount D : ℤ) at h1; omega
  rw [hbot1, hD2] at hR
  have hreal : (spechtChar lam (finRotate 3) : ℝ) = -1 := by
    have hdp : (spechtChar lam 1 : ℝ) = 2 := by exact_mod_cast hdeg2
    rw [hdp] at hR; linarith
  exact_mod_cast hreal

private lemma spechtChar_cast_one {a b : ℕ} (h : a = b) (ν : a.Partition) :
    spechtChar (Equiv.cast (congrArg Nat.Partition h) ν) 1 = spechtChar ν 1 := by subst h; rfl

/-- **Transposition skew-tableau formula**: for `lam : n.Partition` and distinct `u ≠ v` in
`Fin n`, `χ^λ((u v)) = |SYT(λ / (2))| - |SYT(λ / (1, 1))| = χ^λ(1) - 2 |SYT(λ / (1, 1))|`. -/
theorem spechtChar_swap_eq_sub_skewStandardCount {n : ℕ} (lam : n.Partition) {u v : Fin n}
    (huv : u ≠ v) :
    spechtChar lam (Equiv.swap u v) =
        (Fintype.card (SkewStandardYoungTableau (ofPartition (Nat.Partition.indiscrete 2))
          (ofPartition lam)) : ℤ) -
        (Fintype.card (SkewStandardYoungTableau (ofPartition (ones 2)) (ofPartition lam)) : ℤ) ∧
      spechtChar lam (Equiv.swap u v) =
        spechtChar lam 1 -
          2 * (Fintype.card (SkewStandardYoungTableau (ofPartition (ones 2))
            (ofPartition lam)) : ℤ) := by
  have hsupp : (Equiv.swap u v).support.card = 2 := by
    rw [Equiv.Perm.support_swap huv, Finset.card_pair huv]
  have hcyc : (Equiv.swap u v).cycleType = {2} := by
    rw [(isCycle_swap_of_ne huv).cycleType, hsupp]
  have hn2 : 2 ≤ n := by have := u.isLt; have := v.isLt; have := Fin.val_ne_of_ne huv; omega
  have hne : Nat.Partition.indiscrete 2 ≠ ones 2 := fun h ↦ by
    have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hsum2 : ∀ f : (2 : ℕ).Partition → ℤ,
      ∑ mu : (2 : ℕ).Partition, f mu = f (Nat.Partition.indiscrete 2) + f (ones 2) := fun f ↦ by
    have huniv : (Finset.univ : Finset (2 : ℕ).Partition) =
        {Nat.Partition.indiscrete 2, ones 2} := by ext mu; simp [partition_two_cases mu]
    rw [huniv, Finset.sum_pair hne]
  have hpeel := spechtChar_eq_sum_skewStandardCount_mul_aux
    (Nat.add_sub_of_le hn2) lam (Equiv.swap u v) hsupp
  rw [hsum2] at hpeel
  have hρ : Equiv.cast (congrArg Nat.Partition hsupp) (supportPartition (Equiv.swap u v)) =
      Nat.Partition.indiscrete 2 := by
    apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast hsupp, supportPartition_parts, hcyc,
      Nat.Partition.indiscrete_parts (by decide)]
  have hsw : (Equiv.swap (0 : Fin 2) 1).partition.parts = (Nat.Partition.indiscrete 2).parts := by
    have hs : (Equiv.swap (0 : Fin 2) 1).support.card = 2 := by
      rw [Equiv.Perm.support_swap (by decide), Finset.card_pair (by decide)]
    rw [Equiv.Perm.parts_partition, (isCycle_swap_of_ne (by decide : (0 : Fin 2) ≠ 1)).cycleType,
      hs, Fintype.card_fin, Nat.Partition.indiscrete_parts (by decide)]; simp
  have hc1 : spechtCharValue (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2) = 1 := by
    rw [← spechtChar_eq_spechtCharValue_of_parts_eq _ _ hsw]; simp
  have hc2 : spechtCharValue (ones 2) (Nat.Partition.indiscrete 2) = -1 := by
    rw [← spechtChar_eq_spechtCharValue_of_parts_eq _ _ hsw]; simp
  rw [hρ, hc1, hc2, mul_one, mul_neg_one, ← sub_eq_add_neg] at hpeel
  have hdeg := spechtChar_one_eq_sum_skewStandardCount_mul
    (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_of_le hn2).symm) lam)
  rw [hsum2] at hdeg
  have hd1 : spechtChar (Nat.Partition.indiscrete 2) 1 = 1 := by simp
  have hd2 : spechtChar (ones 2) 1 = 1 := by simp
  rw [ofPartition_cast (Nat.add_sub_of_le hn2).symm lam,
    spechtChar_cast_one (Nat.add_sub_of_le hn2).symm lam, hd1, hd2, mul_one, mul_one] at hdeg
  exact ⟨hpeel, by omega⟩

/-- **$3$-cycle skew-tableau formula**: for `lam : n.Partition` and any $3$-cycle
`c : Equiv.Perm (Fin n)` (`c.cycleType = {3}`),
`χ^λ(c) = |SYT(λ / (3))| + |SYT(λ / (1, 1, 1))| - |SYT(λ / (2, 1))|` and
`χ^λ(c) = χ^λ(1) - 3 |SYT(λ / (2, 1))|`. -/
theorem spechtChar_threeCycle_eq_skewStandardCount {n : ℕ} (lam : n.Partition)
    {c : Equiv.Perm (Fin n)} (hc : c.cycleType = {3}) :
    spechtChar lam c =
        (Fintype.card (SkewStandardYoungTableau (ofPartition (Nat.Partition.indiscrete 3))
          (ofPartition lam)) : ℤ) +
        (Fintype.card (SkewStandardYoungTableau (ofPartition (ones 3)) (ofPartition lam)) : ℤ) -
        (Fintype.card (SkewStandardYoungTableau (ofPartition (singletonSecondRow 1))
          (ofPartition lam)) : ℤ) ∧
      spechtChar lam c =
        spechtChar lam 1 -
          3 * (Fintype.card (SkewStandardYoungTableau (ofPartition (singletonSecondRow 1))
            (ofPartition lam)) : ℤ) := by
  have hsupp : c.support.card = 3 := by
    rw [← Equiv.Perm.sum_cycleType c, hc, Multiset.sum_singleton]
  have hn3 : 3 ≤ n := by
    have := Finset.card_le_univ c.support; simp only [Fintype.card_fin, hsupp] at this; exact this
  have hne12 : Nat.Partition.indiscrete 3 ≠ singletonSecondRow 1 := fun h ↦ by
    have hc := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide),
      TauCeti.Nat.Partition.singletonSecondRow_parts] at hc; simp at hc
  have hne13 : Nat.Partition.indiscrete 3 ≠ ones 3 := fun h ↦ by
    have hc := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hne23 : singletonSecondRow 1 ≠ ones 3 := fun h ↦ by
    have hc := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hsum3 : ∀ f : (3 : ℕ).Partition → ℤ, ∑ mu : (3 : ℕ).Partition, f mu =
      f (Nat.Partition.indiscrete 3) + (f (singletonSecondRow 1) + f (ones 3)) := fun f ↦ by
    have huniv : (Finset.univ : Finset (3 : ℕ).Partition) =
        insert (Nat.Partition.indiscrete 3) {singletonSecondRow 1, ones 3} := by
      ext mu; simp [partition_three_cases mu]
    rw [huniv, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
  have hpeel := spechtChar_eq_sum_skewStandardCount_mul_aux (Nat.add_sub_of_le hn3) lam c hsupp
  rw [hsum3] at hpeel
  have hρ : Equiv.cast (congrArg Nat.Partition hsupp) (supportPartition c) =
      Nat.Partition.indiscrete 3 := by
    apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast hsupp, supportPartition_parts, hc,
      Nat.Partition.indiscrete_parts (by decide)]
  have hr3 : (finRotate 3).partition.parts = (Nat.Partition.indiscrete 3).parts := by
    have hs : (finRotate 3).support.card = 3 := by
      have : (finRotate 3).support = Finset.univ := by ext y; fin_cases y <;> simp
      rw [this, Finset.card_fin]
    rw [Equiv.Perm.parts_partition, cycleType_finRotate_three, hs, Fintype.card_fin,
      Nat.Partition.indiscrete_parts (by decide)]; simp
  have hc1 : spechtCharValue (Nat.Partition.indiscrete 3) (Nat.Partition.indiscrete 3) = 1 := by
    rw [← spechtChar_eq_spechtCharValue_of_parts_eq _ _ hr3]; simp
  have hc2 : spechtCharValue (singletonSecondRow 1) (Nat.Partition.indiscrete 3) = -1 := by
    rw [← spechtChar_eq_spechtCharValue_of_parts_eq _ _ hr3]
    exact spechtChar_finRotate_three_singletonSecondRow
  have hc3 : spechtCharValue (ones 3) (Nat.Partition.indiscrete 3) = 1 := by
    rw [← spechtChar_eq_spechtCharValue_of_parts_eq _ _ hr3, TauCeti.spechtChar_ones]
    have hsign : Equiv.Perm.sign (finRotate 3) = 1 := by simp
    simp [hsign]
  rw [hρ, hc1, hc2, hc3] at hpeel
  have hdeg := spechtChar_one_eq_sum_skewStandardCount_mul
    (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_of_le hn3).symm) lam)
  rw [hsum3] at hdeg
  have hd1 : spechtChar (Nat.Partition.indiscrete 3) 1 = 1 := by simp
  have hd3 : spechtChar (ones 3) 1 = 1 := by simp
  have hd2 : spechtChar (singletonSecondRow 1) 1 = 2 := spechtChar_one_singletonSecondRow_one
  rw [ofPartition_cast (Nat.add_sub_of_le hn3).symm lam,
    spechtChar_cast_one (Nat.add_sub_of_le hn3).symm lam, hd1, hd2, hd3] at hdeg
  exact ⟨by linarith, by linarith⟩

/-- **Roichman's $3$-cycle descent weight** `w_3(T) ∈ {0, 1, -1}` on a standard Young tableau
`T : TauCeti.StandardYoungTableau D`: equals `0` if `0 ∉ D(T)` and `1 ∈ D(T)`, and
`(-1) ^ |D(T) ∩ {0, 1}|` otherwise (where `i ∈ D(T)` iff entry `i + 1` lies in a strictly lower
row than entry `i`; totalized to `0` when `D.card < 3`). -/
noncomputable def roichmanThreeCycleWeight {D : YoungDiagram} (T : StandardYoungTableau D) : ℤ :=
  if h : 3 ≤ D.card then
    let r0 := (T.toTableau.symm ⟨0, by omega⟩).1.1
    let r1 := (T.toTableau.symm ⟨1, by omega⟩).1.1
    let r2 := (T.toTableau.symm ⟨2, by omega⟩).1.1
    if ¬ r0 < r1 ∧ r1 < r2 then 0
    else if r0 < r1 then (if r1 < r2 then 1 else -1) else 1
  else 0

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.roichmanThreeCycleWeight`.
-/
theorem roichmanThreeCycleWeight_def {D : YoungDiagram} (T : StandardYoungTableau D) :
    roichmanThreeCycleWeight T =
      if h : 3 ≤ D.card then
        let r0 := (T.toTableau.symm ⟨0, by omega⟩).1.1
        let r1 := (T.toTableau.symm ⟨1, by omega⟩).1.1
        let r2 := (T.toTableau.symm ⟨2, by omega⟩).1.1
        if ¬ r0 < r1 ∧ r1 < r2 then 0
        else if r0 < r1 then (if r1 < r2 then 1 else -1) else 1
      else 0 := (rfl)

private lemma syt_mono {D : YoungDiagram} (T : StandardYoungTableau D)
    {a b : ↥D.cells} (hab : a.1 ≤ b.1) : T.toTableau a ≤ T.toTableau b := by
  rcases a with ⟨⟨i₁, j₁⟩, ha⟩; rcases b with ⟨⟨i₂, j₂⟩, hb⟩
  have hb' : (i₂, j₂) ∈ D := (YoungDiagram.mem_cells _).mp hb
  have hmid : (i₁, j₂) ∈ D := D.isLowerSet (Prod.le_def.mpr ⟨hab.1, le_rfl⟩) hb'
  have hrow : T.toTableau ⟨(i₁, j₁), ha⟩ ≤
      T.toTableau ⟨(i₁, j₂), (YoungDiagram.mem_cells _).mpr hmid⟩ := by
    rcases Nat.lt_or_eq_of_le hab.2 with hj | rfl
    · exact (T.row_strict' hj hmid).le
    · rfl
  have hcol : T.toTableau ⟨(i₁, j₂), (YoungDiagram.mem_cells _).mpr hmid⟩ ≤
      T.toTableau ⟨(i₂, j₂), hb⟩ := by
    rcases Nat.lt_or_eq_of_le hab.1 with hi | rfl
    · exact (T.col_strict' hi hb').le
    · rfl
  exact hrow.trans hcol

private lemma syt_symm_zero {D : YoungDiagram} (hpos : 0 < D.card) (T : StandardYoungTableau D) :
    (T.toTableau.symm ⟨0, hpos⟩).1 = (0, 0) := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have h0D : (0, 0) ∈ D.cells := (YoungDiagram.mem_cells _).mpr
    (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)
      ((YoungDiagram.mem_cells _).mp hc))
  have hle := syt_mono T (a := ⟨(0, 0), h0D⟩) (b := T.toTableau.symm ⟨0, hpos⟩)
    (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)
  rw [Equiv.apply_symm_apply] at hle
  have h00 : T.toTableau ⟨(0, 0), h0D⟩ = ⟨0, hpos⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle))
  exact congrArg Subtype.val (T.toTableau.symm_apply_eq.mpr h00.symm)

private lemma syt_symm_lt_three {D : YoungDiagram} {k : ℕ} (hk : k < D.card)
    (T : StandardYoungTableau D) {c : ↥D.cells} (hle : c.1 ≤ (T.toTableau.symm ⟨k, hk⟩).1) :
    (T.toTableau c).val ≤ k := by
  have hm := syt_mono T hle; rw [Equiv.apply_symm_apply] at hm; exact Fin.le_def.mp hm

private lemma syt_val_ne_of_symm {D : YoungDiagram} (T : StandardYoungTableau D) {k : Fin D.card}
    {q : ℕ × ℕ} (hk : (T.toTableau.symm k).1 = q) {c : ↥D.cells} (hc : c.1 ≠ q) :
    (T.toTableau c).val ≠ k.val := fun h ↦ hc <| by
  have h' := congrArg (fun x : ↥D.cells ↦ x.1)
    (T.toTableau.symm_apply_eq.mpr (Fin.ext h : T.toTableau c = k).symm)
  rw [hk] at h'; exact h'.symm

private lemma syt_symm_one_cases {D : YoungDiagram} (h2 : 2 ≤ D.card) (T : StandardYoungTableau D) :
    (T.toTableau.symm ⟨1, by omega⟩).1 = (0, 1) ∨
      (T.toTableau.symm ⟨1, by omega⟩).1 = (1, 0) := by
  set p1 := T.toTableau.symm ⟨1, by omega⟩; have h0 := syt_symm_zero (by omega : 0 < D.card) T
  have hne0 : p1.1 ≠ (0, 0) := fun h ↦ by
    have := congrArg Fin.val (T.toTableau.symm.injective (Subtype.ext (h.trans h0.symm)))
    dsimp at this; omega
  have hcell : ∀ {q : ℕ × ℕ}, q ≤ p1.1 → q ≠ (0, 0) → q = p1.1 := fun {q} hq hq0 ↦ by
    have hqD : q ∈ D.cells := (YoungDiagram.mem_cells q).mpr
      (D.isLowerSet (a := p1.1) (b := q) hq ((YoungDiagram.mem_cells p1.1).mp p1.2))
    have hle := syt_symm_lt_three (by omega : 1 < D.card) T (c := ⟨q, hqD⟩)
      (by dsimp only [p1] at hq; exact hq)
    have hne := syt_val_ne_of_symm T h0 hq0 (c := ⟨q, hqD⟩)
    have h1v : (T.toTableau ⟨q, hqD⟩).val = 1 := by dsimp only at hne; omega
    exact congrArg (fun x : ↥D.cells ↦ x.1)
      (T.toTableau.symm_apply_eq.mpr (Fin.ext h1v : T.toTableau _ = ⟨1, by omega⟩).symm).symm
  by_cases hi : p1.1.1 = 0
  · left; have hj : 1 ≤ p1.1.2 := by by_contra hlt; exact hne0 (Prod.ext hi (by omega))
    exact (hcell (q := (0, 1)) (Prod.le_def.mpr ⟨by omega, hj⟩) (by decide)).symm
  · right; exact (hcell (q := (1, 0)) (Prod.le_def.mpr ⟨by omega, Nat.zero_le _⟩) (by decide)).symm

private lemma syt_symm_two_cases {D : YoungDiagram} (h3 : 3 ≤ D.card) (T : StandardYoungTableau D) :
    ((T.toTableau.symm ⟨1, by omega⟩).1 = (0, 1) ∧
        ((T.toTableau.symm ⟨2, by omega⟩).1 = (0, 2) ∨
          (T.toTableau.symm ⟨2, by omega⟩).1 = (1, 0))) ∨
      ((T.toTableau.symm ⟨1, by omega⟩).1 = (1, 0) ∧
        ((T.toTableau.symm ⟨2, by omega⟩).1 = (0, 1) ∨
          (T.toTableau.symm ⟨2, by omega⟩).1 = (2, 0))) := by
  set p1 := T.toTableau.symm ⟨1, by omega⟩; set p2 := T.toTableau.symm ⟨2, by omega⟩
  have h0 := syt_symm_zero (by omega : 0 < D.card) T
  have hne20 : p2.1 ≠ (0, 0) := fun h ↦ by
    have := congrArg Fin.val (T.toTableau.symm.injective (Subtype.ext (h.trans h0.symm)))
    dsimp at this; omega
  have hne21 : p2.1 ≠ p1.1 := fun h ↦ by
    have := congrArg Fin.val (T.toTableau.symm.injective (Subtype.ext h)); dsimp at this; omega
  have hcell : ∀ {q : ℕ × ℕ}, q ≤ p2.1 → q ≠ (0, 0) → q ≠ p1.1 → q = p2.1 :=
    fun {q} hq hq0 hq1 ↦ by
      have hqD : q ∈ D.cells := (YoungDiagram.mem_cells q).mpr
        (D.isLowerSet (a := p2.1) (b := q) hq ((YoungDiagram.mem_cells p2.1).mp p2.2))
      have hle := syt_symm_lt_three (by omega : 2 < D.card) T (c := ⟨q, hqD⟩)
        (by dsimp only [p2] at hq; exact hq)
      have hn0 := syt_val_ne_of_symm T h0 hq0 (c := ⟨q, hqD⟩)
      have hn1 := syt_val_ne_of_symm T rfl hq1 (c := ⟨q, hqD⟩)
      have h2v : (T.toTableau ⟨q, hqD⟩).val = 2 := by dsimp only at hn0 hn1; omega
      exact congrArg (fun x : ↥D.cells ↦ x.1)
        (T.toTableau.symm_apply_eq.mpr (Fin.ext h2v : T.toTableau _ = ⟨2, by omega⟩).symm).symm
  rcases syt_symm_one_cases (by omega) T with h101 | h110
  · left; refine ⟨h101, ?_⟩
    by_cases hi : p2.1.1 = 0
    · left; have hj : 2 ≤ p2.1.2 := by
        by_contra hlt; rcases (show p2.1.2 = 0 ∨ p2.1.2 = 1 by omega) with hj0 | hj1
        · exact hne20 (Prod.ext hi hj0)
        · exact hne21 (h101 ▸ Prod.ext hi hj1)
      exact (hcell (q := (0, 2)) (Prod.le_def.mpr ⟨by omega, hj⟩)
        (by decide) (by rw [h101]; decide)).symm
    · right; exact (hcell (q := (1, 0)) (Prod.le_def.mpr ⟨by omega, Nat.zero_le _⟩)
        (by decide) (by rw [h101]; decide)).symm
  · right; refine ⟨h110, ?_⟩
    by_cases hj : p2.1.2 = 0
    · right; have hi : 2 ≤ p2.1.1 := by
        by_contra hlt; rcases (show p2.1.1 = 0 ∨ p2.1.1 = 1 by omega) with hi0 | hi1
        · exact hne20 (Prod.ext hi0 hj)
        · exact hne21 (h110 ▸ Prod.ext hi1 hj)
      exact (hcell (q := (2, 0)) (Prod.le_def.mpr ⟨hi, by omega⟩)
        (by decide) (by rw [h110]; decide)).symm
    · left; exact (hcell (q := (0, 1)) (Prod.le_def.mpr ⟨Nat.zero_le _, by omega⟩)
        (by decide) (by rw [h110]; decide)).symm

private lemma cells_eq_three {mu : YoungDiagram} (hm3 : mu.card = 3) {q1 q2 : ℕ × ℕ}
    (hq_mem : (0, 0) ∈ mu ∧ q1 ∈ mu ∧ q2 ∈ mu) (hq_ne : (0, 0) ≠ q1 ∧ (0, 0) ≠ q2 ∧ q1 ≠ q2) :
    mu.cells = {(0, 0), q1, q2} := by
  have hsub3 : {(0, 0), q1, q2} ⊆ mu.cells := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (YoungDiagram.mem_cells _).mpr (by tauto)
  refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (Finset.card_le_card hsub3)
  by_contra hnot
  have h4 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hc, hsub3⟩)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem (by simp [hq_ne]),
    Finset.card_pair hq_ne.2.2, ← YoungDiagram.card, hm3] at h4; omega

private lemma syt_val_ge_three {D : YoungDiagram} (h3 : 3 ≤ D.card)
    {T : StandardYoungTableau D} {q1 q2 : ℕ × ℕ}
    (h1 : (T.toTableau.symm ⟨1, by omega⟩).1 = q1)
    (h2 : (T.toTableau.symm ⟨2, by omega⟩).1 = q2)
    {c : ↥D.cells} (hnot : c.1 ∉ ({(0, 0), q1, q2} : Finset (ℕ × ℕ))) :
    3 ≤ (T.toTableau c).val := by
  have h0 := syt_symm_zero (by omega) T
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have hn0 := syt_val_ne_of_symm T h0 hnot.1
  have hn1 := syt_val_ne_of_symm T h1 hnot.2.1
  have hn2 := syt_val_ne_of_symm T h2 hnot.2.2
  dsimp only at hn0 hn1 hn2; omega

private noncomputable def sytPrefixEquiv (D : YoungDiagram) (h3 : 3 ≤ D.card)
    (mu : YoungDiagram) (hm3 : mu.card = 3) (q1 q2 : ℕ × ℕ)
    (hq_mem : (0, 0) ∈ mu ∧ q1 ∈ mu ∧ q2 ∈ mu) (hq_ne : (0, 0) ≠ q1 ∧ (0, 0) ≠ q2 ∧ q1 ≠ q2)
    (S : SkewStandardYoungTableau mu D) : ↥D.cells ≃ Fin D.card :=
  let hmu := cells_eq_three hm3 hq_mem hq_ne
  { toFun := fun c ↦ if hc : c.1 ∈ mu.cells then
        if c.1 = (0, 0) then ⟨0, by omega⟩ else if c.1 = q1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      else ⟨(S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 3, by
        have := (S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).isLt; omega⟩
    invFun := fun k ↦
      if hk0 : k.val = 0 then ⟨(0, 0), (YoungDiagram.mem_cells _).mpr (S.le hq_mem.1)⟩
      else if hk1 : k.val = 1 then ⟨q1, (YoungDiagram.mem_cells _).mpr (S.le hq_mem.2.1)⟩
      else if hk2 : k.val = 2 then ⟨q2, (YoungDiagram.mem_cells _).mpr (S.le hq_mem.2.2)⟩
      else let c := S.labeling.symm ⟨k.val - 3, by omega⟩; ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
    left_inv := fun c ↦ Subtype.ext <| by
      dsimp only; by_cases hc : c.1 ∈ mu.cells
      · simp only [hc, ↓reduceDIte]; by_cases h0 : c.1 = (0, 0)
        · simp [h0]
        · by_cases h1 : c.1 = q1
          · simp [h1, hq_ne.1.symm]
          · have hc' : c.1 ∈ ({(0, 0), q1, q2} : Finset (ℕ × ℕ)) := hmu ▸ hc
            have h2 : c.1 = q2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton, h0, h1, false_or] at hc'
              exact hc'
            simp [h2, hq_ne.2.1.symm, hq_ne.2.2.symm]
      · have hs := (S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).isLt
        have hn0 : (S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 3 ≠ 0 := by omega
        have hn1 : (S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 3 ≠ 1 := by omega
        have hn2 : (S.labeling ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩).val + 3 ≠ 2 := by omega
        simp only [hc, hn0, hn1, hn2, ↓reduceDIte, Fin.val_mk, Nat.add_sub_cancel, Fin.eta,
          Equiv.symm_apply_apply]
    right_inv := fun k ↦ Fin.ext <| by
      dsimp only; rcases eq_or_ne k.val 0 with hk0 | hk0
      · simp [hk0, (YoungDiagram.mem_cells _).mpr hq_mem.1]
      · rcases eq_or_ne k.val 1 with hk1 | hk1
        · simp [hk1, (YoungDiagram.mem_cells _).mpr hq_mem.2.1, hq_ne.1.symm]
        · rcases eq_or_ne k.val 2 with hk2 | hk2
          · simp [hk2, (YoungDiagram.mem_cells _).mpr hq_mem.2.2, hq_ne.2.1.symm, hq_ne.2.2.symm]
          · have hmem : ¬ (S.labeling.symm ⟨k.val - 3, by omega⟩).1 ∈ mu.cells :=
              (Finset.mem_sdiff.mp (S.labeling.symm _).2).2
            simp only [hk0, hk1, hk2, hmem, ↓reduceDIte, Subtype.eta, Equiv.apply_symm_apply]
            omega }

private noncomputable def sytPrefixEquivSkew (D : YoungDiagram) (h3 : 3 ≤ D.card)
    (mu : YoungDiagram) (hm3 : mu.card = 3) (q1 q2 : ℕ × ℕ)
    (hq_mem : (0, 0) ∈ mu ∧ q1 ∈ mu ∧ q2 ∈ mu) (hq_ne : (0, 0) ≠ q1 ∧ (0, 0) ≠ q2 ∧ q1 ≠ q2)
    (hq_row : ∀ {i j₁ j₂}, j₁ < j₂ → (i, j₂) ∈ mu →
      ((i, j₁) = (0, 0) ∧ (i, j₂) = q1) ∨ ((i, j₁) = (0, 0) ∧ (i, j₂) = q2) ∨
        ((i, j₁) = q1 ∧ (i, j₂) = q2))
    (hq_col : ∀ {i₁ i₂ j}, i₁ < i₂ → (i₂, j) ∈ mu →
      ((i₁, j) = (0, 0) ∧ (i₂, j) = q1) ∨ ((i₁, j) = (0, 0) ∧ (i₂, j) = q2) ∨
        ((i₁, j) = q1 ∧ (i₂, j) = q2)) :
    {T : StandardYoungTableau D // (T.toTableau.symm ⟨1, by omega⟩).1 = q1 ∧
      (T.toTableau.symm ⟨2, by omega⟩).1 = q2} ≃ SkewStandardYoungTableau mu D where
  toFun T :=
    have h0 : (T.1.toTableau.symm ⟨0, by omega⟩).1 = (0, 0) := syt_symm_zero (by omega) T.1
    have hmu := cells_eq_three hm3 hq_mem hq_ne
    have hle : mu ≤ D := by
      rw [← YoungDiagram.cells_subset_iff, hmu]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0 ▸ (T.1.toTableau.symm ⟨0, by omega⟩).2
      · exact T.2.1 ▸ (T.1.toTableau.symm ⟨1, by omega⟩).2
      · exact T.2.2 ▸ (T.1.toTableau.symm ⟨2, by omega⟩).2
    let lift (c : ↥(D.cells \ mu.cells)) : ↥D.cells := ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
    have hge3 (c : ↥(D.cells \ mu.cells)) : 3 ≤ (T.1.toTableau (lift c)).val :=
      syt_val_ge_three h3 T.2.1 T.2.2 (hmu ▸ (Finset.mem_sdiff.mp c.2).2)
    { le := hle
      labeling :=
        { toFun := fun c ↦ ⟨(T.1.toTableau (lift c)).val - 3, by
            have := (T.1.toTableau (lift c)).isLt; have := hge3 c; omega⟩
          invFun := fun k ↦
            let x := T.1.toTableau.symm ⟨k.val + 3, by have := k.isLt; omega⟩
            ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
              rw [hmu]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
              · have h := congrArg (fun z ↦ (T.1.toTableau z).val)
                  (Subtype.ext (hx0.trans h0.symm) : x = T.1.toTableau.symm ⟨0, by omega⟩)
                simp only [x, Equiv.apply_symm_apply] at h; omega
              · have h := congrArg (fun z ↦ (T.1.toTableau z).val)
                  (Subtype.ext (hx1.trans T.2.1.symm) : x = T.1.toTableau.symm ⟨1, by omega⟩)
                simp only [x, Equiv.apply_symm_apply] at h; omega
              · have h := congrArg (fun z ↦ (T.1.toTableau z).val)
                  (Subtype.ext (hx2.trans T.2.2.symm) : x = T.1.toTableau.symm ⟨2, by omega⟩)
                simp only [x, Equiv.apply_symm_apply] at h; omega⟩⟩
          left_inv := fun c ↦ Subtype.ext <| by
            dsimp only
            have heq : (⟨(T.1.toTableau (lift c)).val - 3 + 3, by
                have := hge3 c; have := (T.1.toTableau (lift c)).isLt; omega⟩ : Fin D.card) =
                T.1.toTableau (lift c) := Fin.ext (Nat.sub_add_cancel (hge3 c))
            rw [heq, Equiv.symm_apply_apply]
          right_inv := fun k ↦ Fin.ext <| by dsimp only; rw [Equiv.apply_symm_apply]; simp }
      row_strict' := fun a b hrow hcol ↦ by
        rcases a with ⟨⟨i, j₁⟩, ha⟩; rcases b with ⟨⟨i', j₂⟩, hb⟩; dsimp at hrow hcol; subst hrow
        have hlt := T.1.row_strict' hcol ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hb).1)
        have hg := hge3 ⟨(i, j₁), ha⟩
        exact Nat.sub_lt_sub_right hg (Fin.lt_def.mp hlt)
      col_strict' := fun a b hcol hrow ↦ by
        rcases a with ⟨⟨i₁, j⟩, ha⟩; rcases b with ⟨⟨i₂, j'⟩, hb⟩; dsimp at hcol hrow; subst hcol
        have hlt := T.1.col_strict' hrow ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hb).1)
        have hg := hge3 ⟨(i₁, j), ha⟩
        exact Nat.sub_lt_sub_right hg (Fin.lt_def.mp hlt) }
  invFun S :=
    ⟨{ toTableau := sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S
       row_strict' := fun {i j₁ j₂} hj hcell ↦ by
         have hc1 : (i, j₁) ∈ D.cells := (YoungDiagram.mem_cells _).mpr
           (D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩) hcell)
         have hc2 : (i, j₂) ∈ D.cells := (YoungDiagram.mem_cells _).mpr hcell
         change (sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S ⟨(i, j₁), hc1⟩).val <
           (sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S ⟨(i, j₂), hc2⟩).val
         dsimp only [sytPrefixEquiv, Equiv.coe_fn_mk]; by_cases hm2 : (i, j₂) ∈ mu.cells
         · have hm1 : (i, j₁) ∈ mu.cells := (YoungDiagram.mem_cells _).mpr
             (mu.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩) ((YoungDiagram.mem_cells _).mp hm2))
           simp only [hm1, hm2, ↓reduceDIte]
           rcases hq_row hj ((YoungDiagram.mem_cells _).mp hm2) with
             ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
             (split_ifs <;> simp_all [hq_ne.1.symm, hq_ne.2.1.symm, hq_ne.2.2.symm])
         · by_cases hm1 : (i, j₁) ∈ mu.cells
           · simp only [hm1, hm2, ↓reduceDIte]; split_ifs <;> (dsimp only; omega)
           · simp only [hm1, hm2, ↓reduceDIte]
             have := S.row_strict' ⟨(i, j₁), Finset.mem_sdiff.mpr ⟨hc1, hm1⟩⟩
               ⟨(i, j₂), Finset.mem_sdiff.mpr ⟨hc2, hm2⟩⟩ rfl hj; omega
       col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
         have hc1 : (i₁, j) ∈ D.cells := (YoungDiagram.mem_cells _).mpr
           (D.isLowerSet (Prod.mk_le_mk.mpr ⟨hi.le, le_rfl⟩) hcell)
         have hc2 : (i₂, j) ∈ D.cells := (YoungDiagram.mem_cells _).mpr hcell
         change (sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S ⟨(i₁, j), hc1⟩).val <
           (sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S ⟨(i₂, j), hc2⟩).val
         dsimp only [sytPrefixEquiv, Equiv.coe_fn_mk]; by_cases hm2 : (i₂, j) ∈ mu.cells
         · have hm1 : (i₁, j) ∈ mu.cells := (YoungDiagram.mem_cells _).mpr
             (mu.isLowerSet (Prod.mk_le_mk.mpr ⟨hi.le, le_rfl⟩) ((YoungDiagram.mem_cells _).mp hm2))
           simp only [hm1, hm2, ↓reduceDIte]
           rcases hq_col hi ((YoungDiagram.mem_cells _).mp hm2) with
             ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
             (split_ifs <;> simp_all [hq_ne.1.symm, hq_ne.2.1.symm, hq_ne.2.2.symm])
         · by_cases hm1 : (i₁, j) ∈ mu.cells
           · simp only [hm1, hm2, ↓reduceDIte]; split_ifs <;> (dsimp only; omega)
           · simp only [hm1, hm2, ↓reduceDIte]
             have := S.col_strict' ⟨(i₁, j), Finset.mem_sdiff.mpr ⟨hc1, hm1⟩⟩
               ⟨(i₂, j), Finset.mem_sdiff.mpr ⟨hc2, hm2⟩⟩ rfl hi; omega },
     by dsimp [sytPrefixEquiv], by dsimp [sytPrefixEquiv]⟩
  left_inv T := Subtype.ext <| StandardYoungTableau.ext fun c ↦ Fin.ext <| by
    have h0 := syt_symm_zero (by omega) T.1; have hmu := cells_eq_three hm3 hq_mem hq_ne
    change (sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne _ c).val = (T.1.toTableau c).val
    dsimp only [sytPrefixEquiv, Equiv.coe_fn_mk]; by_cases hc : c.1 ∈ mu.cells
    · simp only [hc, ↓reduceDIte]; rw [hmu] at hc
      rcases Finset.mem_insert.mp hc with h0' | hc'
      · simp [h0', (T.1.toTableau.symm_apply_eq.mp (Subtype.ext (h0.trans h0'.symm))).symm]
      · rcases Finset.mem_insert.mp hc' with h1' | h2'
        · simp [h1', hq_ne.1.symm,
            (T.1.toTableau.symm_apply_eq.mp (Subtype.ext (T.2.1.trans h1'.symm))).symm]
        · have h2'' : c.1 = q2 := Finset.mem_singleton.mp h2'
          simp [h2'', hq_ne.2.1.symm, hq_ne.2.2.symm,
            (T.1.toTableau.symm_apply_eq.mp (Subtype.ext (T.2.2.trans h2''.symm))).symm]
    · simp only [hc, ↓reduceDIte, Fin.val_mk]
      have hge3 := syt_val_ge_three h3 T.2.1 T.2.2 (hmu ▸ hc)
      change ((T.1.toTableau c).val - 3) + 3 = (T.1.toTableau c).val; omega
  right_inv S := by
    ext c; dsimp only [Fin.val_mk]
    have hnot : ¬ c.1 ∈ mu.cells := (Finset.mem_sdiff.mp c.2).2
    change ((sytPrefixEquiv D h3 mu hm3 q1 q2 hq_mem hq_ne S ⟨c.1, _⟩).val - 3) = _
    dsimp only [sytPrefixEquiv, Equiv.coe_fn_mk]; simp only [hnot, ↓reduceDIte, Fin.val_mk]
    change (S.labeling c).val + 3 - 3 = (S.labeling c).val; omega

/-- **Roichman's $3$-cycle descent-weight formula**: for every `lam : n.Partition` and any
$3$-cycle `c : Equiv.Perm (Fin n)` (`c.cycleType = {3}`),
`χ^λ(c) = ∑_{T ∈ SYT(λ)} w_3(T)`. -/
theorem spechtChar_threeCycle_eq_sum_roichmanThreeCycleWeight {n : ℕ} (lam : n.Partition)
    {c : Equiv.Perm (Fin n)} (hc : c.cycleType = {3}) :
    spechtChar lam c =
      ∑ T : StandardYoungTableau (ofPartition lam), roichmanThreeCycleWeight T := by
  let D := ofPartition lam
  have hsupp : c.support.card = 3 := by
    rw [← Equiv.Perm.sum_cycleType c, hc, Multiset.sum_singleton]
  have hn3 : 3 ≤ D.card := by
    rw [YoungDiagram.card_ofPartition, ← hsupp]
    simpa [Fintype.card_fin] using Finset.card_le_univ c.support
  rw [(spechtChar_threeCycle_eq_skewStandardCount lam hc).1]
  let pA (T : StandardYoungTableau D) : Prop :=
    (T.toTableau.symm ⟨1, by omega⟩).1 = (0, 1) ∧ (T.toTableau.symm ⟨2, by omega⟩).1 = (0, 2)
  let pB (T : StandardYoungTableau D) : Prop :=
    (T.toTableau.symm ⟨1, by omega⟩).1 = (1, 0) ∧ (T.toTableau.symm ⟨2, by omega⟩).1 = (2, 0)
  let pC (T : StandardYoungTableau D) : Prop :=
    (T.toTableau.symm ⟨1, by omega⟩).1 = (1, 0) ∧ (T.toTableau.symm ⟨2, by omega⟩).1 = (0, 1)
  have hsplit : ∑ T : StandardYoungTableau D, roichmanThreeCycleWeight T =
      (Finset.univ.filter pA).card + (Finset.univ.filter pB).card -
        (Finset.univ.filter pC).card := by
    have hs : ∑ T : StandardYoungTableau D, roichmanThreeCycleWeight T =
        ∑ T : StandardYoungTableau D,
        ((if pA T then (1 : ℤ) else 0) + (if pB T then 1 else 0) - (if pC T then 1 else 0)) := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_; have h0 := syt_symm_zero (by omega) T
      rcases syt_symm_two_cases hn3 T with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hA : pA T := ⟨h1, h2⟩
        simp [roichmanThreeCycleWeight_def, hn3, h0, h1, h2, hA,
          show ¬ pB T from fun x ↦ by simp [pB, h1] at x,
          show ¬ pC T from fun x ↦ by simp [pC, h1] at x]
      · simp [roichmanThreeCycleWeight_def, hn3, h0, h1, h2,
          show ¬ pA T from fun x ↦ by simp [pA, h2] at x,
          show ¬ pB T from fun x ↦ by simp [pB, h1] at x,
          show ¬ pC T from fun x ↦ by simp [pC, h1] at x]
      · have hC : pC T := ⟨h1, h2⟩
        simp [roichmanThreeCycleWeight_def, hn3, h0, h1, h2, hC,
          show ¬ pA T from fun x ↦ by simp [pA, h1] at x,
          show ¬ pB T from fun x ↦ by simp [pB, h2] at x]
      · have hB : pB T := ⟨h1, h2⟩
        simp [roichmanThreeCycleWeight_def, hn3, h0, h1, h2, hB,
          show ¬ pA T from fun x ↦ by simp [pA, h1] at x,
          show ¬ pC T from fun x ↦ by simp [pC, h2] at x]
    rw [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp only [Finset.sum_boole]
  rw [hsplit]
  have hmem3 : ∀ {i j : ℕ}, (i, j) ∈ ofPartition (Nat.Partition.indiscrete 3) ↔
      i = 0 ∧ j < 3 := by
    intro i j; rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
      Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
    rcases i with _ | _ <;> simp
  have hmem111 : ∀ {i j : ℕ}, (i, j) ∈ ofPartition (ones 3) ↔ i < 3 ∧ j = 0 := fun {i j} ↦ by
    have hcol0 : (ofPartition (ones 3)).colLen 0 = 3 := by
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
    refine ⟨fun hm ↦ ?_, fun ⟨hi, hj⟩ ↦ hj ▸ YoungDiagram.mem_iff_lt_colLen.mpr (hcol0.symm ▸ hi)⟩
    have := YoungDiagram.mem_iff_lt_rowLen.mp hm
    have := YoungDiagram.rowLen_ofPartition_ones_le_one 3 i
    have hj0 : j = 0 := by omega
    subst hj0; exact ⟨hcol0 ▸ YoungDiagram.mem_iff_lt_colLen.mp hm, rfl⟩
  have hmem21 : ∀ {i j : ℕ}, (i, j) ∈ ofPartition (singletonSecondRow 1) ↔
      (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0) := fun {i j} ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rcases i with _ | _ | _ <;> simp
  have eA : {T : StandardYoungTableau D // pA T} ≃
      SkewStandardYoungTableau (ofPartition (Nat.Partition.indiscrete 3)) D :=
    sytPrefixEquivSkew D hn3 _ (YoungDiagram.card_ofPartition _) (0, 1) (0, 2)
      ⟨hmem3.mpr ⟨rfl, by decide⟩, hmem3.mpr ⟨rfl, by decide⟩, hmem3.mpr ⟨rfl, by decide⟩⟩
      (by decide) (fun {i j₁ j₂} hj hmem ↦ by
        obtain ⟨rfl, hj2⟩ := hmem3.mp hmem
        rcases (show (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 0 ∧ j₂ = 2) ∨ (j₁ = 1 ∧ j₂ = 2) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun {i₁ i₂ j} hi hmem ↦ by obtain ⟨rfl, _⟩ := hmem3.mp hmem; omega)
  have eB : {T : StandardYoungTableau D // pB T} ≃
      SkewStandardYoungTableau (ofPartition (ones 3)) D :=
    sytPrefixEquivSkew D hn3 _ (YoungDiagram.card_ofPartition _) (1, 0) (2, 0)
      ⟨hmem111.mpr ⟨by decide, rfl⟩, hmem111.mpr ⟨by decide, rfl⟩, hmem111.mpr ⟨by decide, rfl⟩⟩
      (by decide) (fun {i j₁ j₂} hj hmem ↦ by obtain ⟨_, rfl⟩ := hmem111.mp hmem; omega)
      (fun {i₁ i₂ j} hi hmem ↦ by
        obtain ⟨hi2, rfl⟩ := hmem111.mp hmem
        rcases (show (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 0 ∧ i₂ = 2) ∨ (i₁ = 1 ∧ i₂ = 2) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  have eC : {T : StandardYoungTableau D // pC T} ≃
      SkewStandardYoungTableau (ofPartition (singletonSecondRow 1)) D :=
    sytPrefixEquivSkew D hn3 _ (YoungDiagram.card_ofPartition _) (1, 0) (0, 1)
      ⟨hmem21.mpr (Or.inl ⟨rfl, by decide⟩), hmem21.mpr (Or.inr ⟨rfl, rfl⟩),
        hmem21.mpr (Or.inl ⟨rfl, by decide⟩)⟩ (by decide)
      (fun {i j₁ j₂} hj hmem ↦ by
        rcases hmem21.mp hmem with ⟨rfl, hj2⟩ | ⟨rfl, rfl⟩
        · have : j₁ = 0 := by omega
          have : j₂ = 1 := by omega
          subst_vars; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · omega)
      (fun {i₁ i₂ j} hi hmem ↦ by
        rcases hmem21.mp hmem with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · omega
        · have : i₁ = 0 := by omega
          subst_vars; exact Or.inl ⟨rfl, rfl⟩)
  rw [← Fintype.card_coe (Finset.univ.filter pA), ← Fintype.card_coe (Finset.univ.filter pB),
    ← Fintype.card_coe (Finset.univ.filter pC)]
  have fA : {T // T ∈ Finset.univ.filter pA} ≃ {T // pA T} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have fB : {T // T ∈ Finset.univ.filter pB} ≃ {T // pB T} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have fC : {T // T ∈ Finset.univ.filter pC} ≃ {T // pC T} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Fintype.card_congr (fA.trans eA), Fintype.card_congr (fB.trans eB),
    Fintype.card_congr (fC.trans eC)]


/-- Non-degenerate concrete `S_3` witness: `spechtChar_threeCycle_eq_sum_roichmanThreeCycleWeight`
matches `finRotate 3` on `(2, 1) ⊢ 3`. -/
example :
    spechtChar (singletonSecondRow 1) (finRotate 3) = -1 ∧
      ∑ T : StandardYoungTableau (ofPartition (singletonSecondRow 1)),
        roichmanThreeCycleWeight T = -1 := by
  have h1 := spechtChar_finRotate_three_singletonSecondRow
  have h2 := spechtChar_threeCycle_eq_sum_roichmanThreeCycleWeight
    (singletonSecondRow 1) cycleType_finRotate_three
  exact ⟨h1, h2.symm.trans h1⟩

end PaperLib.RepresentationTheory.SymmetricGroup


