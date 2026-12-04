/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BasePolytope
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Sym.Card

/-!
# Matroid Base Polytope Circuit–Hyperplane Relaxation Lattice Points

This module develops Ferroni's circuit–hyperplane relaxation lattice-point excess formula and
associated generating function identity on top of `PaperLib.Combinatorics.Matroid.BasePolytope`.

## Main declarations

* **Ferroni circuit–hyperplane relaxation lattice points**: `Matroid.relaxExcessSet`,
  `Matroid.relaxExcessSet_def`, `Matroid.mem_relaxExcessSet_iff`, `Matroid.relaxExcessSet_zero`,
  `Matroid.finite_relaxExcessSet`, `Matroid.sum_le_rank_sub_one_of_isCircuitHyperplane`,
  `Matroid.notMem_smul_basePolytope_of_mem_relaxExcessSet`,
  `Matroid.mem_smul_relax_basePolytope_of_mem_relaxExcessSet`,
  `Matroid.relaxExcessSet_subset_smul_sdiff`,
  `Matroid.exists_base_swap_of_isCircuitHyperplane`,
  `Matroid.exists_sum_bases_of_sum_bases_relax`,
  `Matroid.mem_smul_basePolytope_of_sum_bases_relax`, `Matroid.ncard_relaxExcessSet`.
* **Generating function identities**: `Matroid.choose_mul_choose_eq_sum`,
  `Matroid.one_sub_X_pow_mul_relaxExcess_series`,
  `Matroid.one_sub_X_pow_mul_ncard_relaxExcessSet_series`.
* **Witness**: `Matroid.relaxExcessSet_witnesses`.
-/

@[expose] public section

open Set Function
open scoped Pointwise

namespace Matroid

/-! ### 1. Ferroni Circuit–Hyperplane Relaxation Lattice-Point Formula -/

section FerroniRelaxation

variable {α : Type*} {M : Matroid α} {B H : Set α}

private def relaxFinsetSumLM (S : Finset α) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ e ∈ S, y e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a y := by simp [Finset.mul_sum]

/-- The Ferroni half-open excess lattice-point set `relaxExcessSet H q` at dilation `q : ℕ`
associated to a subset `H : Set α` on a finite type `α`. -/
noncomputable def relaxExcessSet [Fintype α] (H : Set α) (q : ℕ) : Set (α → ℤ) :=
  {y : α → ℤ | (∀ e, 0 ≤ y e ∧ y e ≤ q) ∧
    (∑ e : α, y e = (q : ℤ) * H.ncard) ∧
    ((q : ℤ) * ((H.ncard : ℤ) - 1) < ∑ e ∈ (Set.toFinite H).toFinset, y e)}

/-- Unfolded definition of `Matroid.relaxExcessSet`. -/
lemma relaxExcessSet_def [Fintype α] (H : Set α) (q : ℕ) :
    relaxExcessSet H q =
      {y : α → ℤ | (∀ e, 0 ≤ y e ∧ y e ≤ q) ∧
        (∑ e : α, y e = (q : ℤ) * H.ncard) ∧
        ((q : ℤ) * ((H.ncard : ℤ) - 1) < ∑ e ∈ (Set.toFinite H).toFinset, y e)} := rfl

/-- Membership characterization for `Matroid.relaxExcessSet`. -/
@[simp] lemma mem_relaxExcessSet_iff [Fintype α] {H : Set α} {q : ℕ} {y : α → ℤ} :
    y ∈ relaxExcessSet H q ↔
      (∀ e, 0 ≤ y e ∧ y e ≤ q) ∧
      (∑ e : α, y e = (q : ℤ) * H.ncard) ∧
      ((q : ℤ) * ((H.ncard : ℤ) - 1) < ∑ e ∈ (Set.toFinite H).toFinset, y e) := Iff.rfl

/-- At dilation `q = 0`, the Ferroni excess set is empty. -/
@[simp] lemma relaxExcessSet_zero [Fintype α] (H : Set α) : relaxExcessSet H 0 = ∅ := by
  ext y
  simp only [mem_relaxExcessSet_iff, Nat.cast_zero, zero_mul, Set.mem_empty_iff_false, iff_false,
    not_and, not_lt]
  intro hbounds _; simp [fun e ↦ le_antisymm (hbounds e).2 (hbounds e).1]

/-- `relaxExcessSet H q` is always finite. -/
lemma finite_relaxExcessSet [Fintype α] (H : Set α) (q : ℕ) : (relaxExcessSet H q).Finite :=
  (Set.Finite.pi fun _ : α ↦ Set.finite_Icc (0 : ℤ) (q : ℤ)).subset fun _ hy e _ ↦
    (mem_relaxExcessSet_iff.mp hy).1 e

/-- Every point `x ∈ M.basePolytope` satisfies `∑ e ∈ H, x e ≤ M.rank - 1` for every
circuit–hyperplane `H` of `M`. -/
theorem sum_le_rank_sub_one_of_isCircuitHyperplane [Finite α]
    (hH : M.IsCircuitHyperplane H) {x : α → ℝ} (hx : x ∈ M.basePolytope) :
    ∑ e ∈ (Set.toFinite H).toFinset, x e ≤ (M.rank : ℝ) - 1 :=
  basePolytope_linear_le (relaxFinsetSumLM (Set.toFinite H).toFinset) ((M.rank : ℝ) - 1)
    (fun B hB ↦ by
      change ∑ e ∈ (Set.toFinite H).toFinset, Set.indicator B (1 : α → ℝ) e ≤ (M.rank : ℝ) - 1
      rw [sum_indicator_eq_ncard_inter, Set.Finite.coe_toFinset]
      have hss : B ∩ H ⊂ H := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,
        fun hEq ↦ hH.1.not_indep (hB.indep.subset (hEq ▸ Set.inter_subset_left))⟩
      have hle : ((B ∩ H).ncard : ℝ) + 1 ≤ (M.rank : ℝ) := by
        exact_mod_cast (hH.ncard_eq_rank ▸ Set.ncard_lt_ncard hss (Set.toFinite H) :
          (B ∩ H).ncard < M.rank)
      linarith) hx

/-- No point of `relaxExcessSet H q` lies in the `q`-th dilation of `M.basePolytope`. -/
lemma notMem_smul_basePolytope_of_mem_relaxExcessSet [Fintype α]
    (hH : M.IsCircuitHyperplane H) {q : ℕ} {y : α → ℤ} (hy : y ∈ relaxExcessSet H q) :
    (fun e ↦ (y e : ℝ)) ∉ (q : ℝ) • M.basePolytope := by
  rintro ⟨x, hx, hxy⟩
  have hle := sum_le_rank_sub_one_of_isCircuitHyperplane hH hx
  have hgt : ((q : ℝ) * ((M.rank : ℝ) - 1)) < ∑ e ∈ (Set.toFinite H).toFinset, (y e : ℝ) := by
    have h1 := (mem_relaxExcessSet_iff.mp hy).2.2; rw [hH.ncard_eq_rank] at h1; exact_mod_cast h1
  rw [show ∑ e ∈ (Set.toFinite H).toFinset, (y e : ℝ) =
      (q : ℝ) * ∑ e ∈ (Set.toFinite H).toFinset, x e by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hxy e).symm] at hgt
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

private lemma exists_bases_of_paired_counts [Fintype α] (hE : M.E = Set.univ)
    (hH : M.IsCircuitHyperplane H) (m : ℕ) :
    ∀ (a b : α → ℕ), (∀ e, a e ≠ 0 → e ∈ H) → (∀ e, b e ≠ 0 → e ∉ H) →
      (∑ e : α, a e = m) → (∑ e : α, b e = m) →
      ∃ B : Fin m → Set α, (∀ k, M.IsBase (B k)) ∧
        ∀ e, ∑ k : Fin m, Set.indicator (B k) (1 : α → ℤ) e =
          Set.indicator H (fun x ↦ (m : ℤ) - (a x : ℤ)) e +
            Set.indicator Hᶜ (fun x ↦ (b x : ℤ)) e := by
  classical
  induction m with
  | zero =>
    intro a b _ _ ha hb
    have h0 : ∀ f : α → ℕ, ∑ e : α, f e = 0 → ∀ e, f e = 0 := fun f hf e ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ e)).trans_eq hf)
    exact ⟨Fin.elim0, fun k ↦ k.elim0, fun e ↦ by
      by_cases heH : e ∈ H <;> simp [Set.indicator, heH, h0 a ha e, h0 b hb e]⟩
  | succ m ih =>
    intro a b haH hbH ha_sum hb_sum
    have hex : ∀ f : α → ℕ, ∑ e : α, f e = m + 1 → ∃ e, f e ≠ 0 := fun f hf ↦ by
      by_contra hall; push Not at hall; simp [hall] at hf
    obtain ⟨h, hah⟩ := hex a ha_sum; obtain ⟨f, hbf⟩ := hex b hb_sum
    have hhH : h ∈ H := haH h hah; have hfH : f ∉ H := hbH f hbf
    let a' := Function.update a h (a h - 1); let b' := Function.update b f (b f - 1)
    have hdec : ∀ (g : α → ℕ) (x : α), g x ≠ 0 → ∑ e : α, g e = m + 1 →
        ∑ e : α, Function.update g x (g x - 1) e = m := fun g x hgx hgs ↦ by
      have h1 := Finset.add_sum_erase Finset.univ
        (Function.update g x (g x - 1)) (Finset.mem_univ x)
      have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)
      rw [Function.update_self, Finset.sum_congr rfl fun e he ↦
        Function.update_of_ne (Finset.mem_erase.mp he).1 _ _] at h1; omega
    obtain ⟨B', hB', hsum'⟩ := ih a' b'
      (fun e he ↦ if heh : e = h then heh ▸ hhH else haH e (by simpa [a', heh] using he))
      (fun e he ↦ if hef : e = f then hef ▸ hfH else hbH e (by simpa [b', hef] using he))
      (hdec a h hah ha_sum) (hdec b f hbf hb_sum)
    let Bnew : Set α := insert f (H \ {h})
    have hBnew : M.IsBase Bnew := hH.isBase_insert_sdiff hhH ⟨hE.symm ▸ trivial, hfH⟩
    refine ⟨Fin.snoc B' Bnew, fun k ↦ Fin.lastCases (by simpa using hBnew) (by simpa using hB') k,
      fun e ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum' e]
    by_cases heH : e ∈ H
    · have hef : e ≠ f := fun hEq ↦ hfH (hEq ▸ heH)
      by_cases heh : e = h
      · subst heh; simp only [Set.indicator, heH, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte,
          show e ∉ Bnew by simp [Bnew, hef], add_zero, a', Function.update_self]; omega
      · simp only [Set.indicator, heH, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte,
          show e ∈ Bnew from Or.inr ⟨heH, heh⟩, Pi.one_apply, add_zero, a',
          Function.update_of_ne heh]; omega
    · by_cases hef : e = f
      · subst hef; simp only [Set.indicator, heH, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte,
          show e ∈ Bnew from Or.inl rfl, Pi.one_apply, zero_add, b', Function.update_self]; omega
      · simp only [Set.indicator, heH, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte,
          show e ∉ Bnew by simp [Bnew, hef, heH], zero_add, add_zero, b', Function.update_of_ne hef]

private lemma relaxExcessSet_decomp [Fintype α] [DecidableEq α] {H : Set α} {q : ℕ} {y : α → ℤ}
    (hy : y ∈ relaxExcessSet H q) :
    let Hf := (Set.toFinite H).toFinset
    ∃ m < q, (m : ℤ) = ∑ e ∈ Hfᶜ, y e ∧
      ∑ e ∈ Hf, ((q : ℤ) - y e).toNat = m ∧ ∑ e ∈ Hfᶜ, (y e).toNat = m := by
  obtain ⟨hbounds, htot, hgt⟩ := mem_relaxExcessSet_iff.mp hy
  let Hf : Finset α := (Set.toFinite H).toFinset
  change (q : ℤ) * ((H.ncard : ℤ) - 1) < ∑ e ∈ Hf, y e at hgt
  have hcomp : ∑ e ∈ Hfᶜ, y e = (q : ℤ) * H.ncard - ∑ e ∈ Hf, y e := by
    have := Finset.sum_add_sum_compl Hf y; omega
  let m : ℕ := (∑ e ∈ Hfᶜ, y e).toNat
  have hm : (m : ℤ) = ∑ e ∈ Hfᶜ, y e :=
    Int.toNat_of_nonneg (Finset.sum_nonneg fun e _ ↦ (hbounds e).1)
  have hmq : m < q := by
    have : (q : ℤ) * ((H.ncard : ℤ) - 1) = (q : ℤ) * H.ncard - q := by ring
    omega
  refine ⟨m, hmq, hm, ?_, ?_⟩
  · zify; rw [show ∑ e ∈ Hf, (((q : ℤ) - y e).toNat : ℤ) = ∑ e ∈ Hf, ((q : ℤ) - y e) from
        Finset.sum_congr rfl fun e _ ↦ Int.toNat_of_nonneg (by linarith [(hbounds e).2]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      (Set.ncard_eq_toFinset_card H (Set.toFinite H)).symm, hm, hcomp]; ring
  · zify; rw [show ∑ e ∈ Hfᶜ, ((y e).toNat : ℤ) = ∑ e ∈ Hfᶜ, y e from
        Finset.sum_congr rfl fun e _ ↦ Int.toNat_of_nonneg (hbounds e).1, hm]

/-- Every point of `relaxExcessSet H q` lies in the `q`-th dilation of
`(M.relax H).basePolytope`. -/
lemma mem_smul_relax_basePolytope_of_mem_relaxExcessSet [Fintype α]
    (hE : M.E = Set.univ) (hH : M.IsCircuitHyperplane H) {q : ℕ} {y : α → ℤ}
    (hy : y ∈ relaxExcessSet H q) :
    (fun e ↦ (y e : ℝ)) ∈ (q : ℝ) • (M.relax H).basePolytope := by
  classical
  have hbounds := (mem_relaxExcessSet_iff.mp hy).1
  let Hf : Finset α := (Set.toFinite H).toFinset
  have hmemHf : ∀ e, e ∈ Hf ↔ e ∈ H := fun e ↦ (Set.toFinite H).mem_toFinset
  obtain ⟨m, hmq, _, haH_sum, hbH_sum⟩ := relaxExcessSet_decomp hy
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : α → ℕ := fun e ↦ if e ∈ H then ((q : ℤ) - y e).toNat else 0
  let b : α → ℕ := fun e ↦ if e ∈ H then 0 else (y e).toNat
  obtain ⟨B, hB, hBsum⟩ := exists_bases_of_paired_counts hE hH m a b
    (fun e he ↦ by by_contra h; simp [a, h] at he)
    (fun e he ↦ by by_contra h; simp [b, h] at he)
    (by rw [← Finset.sum_subset (Finset.subset_univ Hf)
          (fun e _ heHf ↦ by simp [a, (hmemHf e).not.mp heHf]),
        show ∑ e ∈ Hf, a e = ∑ e ∈ Hf, ((q : ℤ) - y e).toNat from
          Finset.sum_congr rfl fun e he ↦ by simp [a, (hmemHf e).mp he], haH_sum])
    (by rw [← Finset.sum_subset (Finset.subset_univ Hfᶜ)
          (fun e _ heHf ↦ by simp [b, (hmemHf e).mp (by simpa using heHf)]),
        show ∑ e ∈ Hfᶜ, b e = ∑ e ∈ Hfᶜ, (y e).toNat from
          Finset.sum_congr rfl fun e he ↦ by simp [b, (hmemHf e).not.mp (Finset.mem_compl.mp he)],
        hbH_sum])
  refine ⟨fun e ↦ (y e : ℝ) / (q : ℝ), ?_,
    by ext e; simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq_ne]⟩
  rw [basePolytope_def, mem_convexHull_iff_exists_fintype]
  let w : Option (Fin m) → ℝ | none => ((q - m : ℕ) : ℝ) / (q : ℝ) | some _ => 1 / (q : ℝ)
  let pts : Option (Fin m) → (α → ℝ)
    | none => Set.indicator H (1 : α → ℝ) | some k => Set.indicator (B k) (1 : α → ℝ)
  refine ⟨Option (Fin m), inferInstance, w, pts, fun o ↦ by cases o <;> positivity,
    (by rw [Fintype.sum_option]; simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (le_of_lt hmq)]; field_simp [hq_ne]; ring),
    fun o ↦ by cases o with
      | none => exact ⟨H, hH.relax_isBase, rfl⟩
      | some k => exact ⟨B k, hH.relax_isBase_of_isBase (hB k), rfl⟩,
    by ext e; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option, w, pts]
       have hsumR : ∑ k : Fin m, Set.indicator (B k) (1 : α → ℝ) e =
           if e ∈ H then (m : ℝ) - (a e : ℝ) else (b e : ℝ) := by
         rw [show ∑ k : Fin m, Set.indicator (B k) (1 : α → ℝ) e =
             ((∑ k : Fin m, Set.indicator (B k) (1 : α → ℤ) e : ℤ) : ℝ) by
           push_cast; exact Finset.sum_congr rfl fun k _ ↦ by
             by_cases hk : e ∈ B k <;> simp [Set.indicator, hk], hBsum e]
         by_cases heH : e ∈ H <;> simp [Set.indicator, heH]
       rw [← Finset.mul_sum, hsumR, Nat.cast_sub (le_of_lt hmq)]
       by_cases heH : e ∈ H
       · have haZ : (a e : ℤ) = (q : ℤ) - y e := by
           simp only [a, heH, ↓reduceIte]; exact Int.toNat_of_nonneg (by linarith [(hbounds e).2])
         have haR : (a e : ℝ) = (q : ℝ) - (y e : ℝ) := by exact_mod_cast haZ
         simp only [Set.indicator, heH, ↓reduceIte, Pi.one_apply, haR]; field_simp [hq_ne]; ring
       · have hbZ : (b e : ℤ) = y e := by
           simp only [b, heH, ↓reduceIte]; exact Int.toNat_of_nonneg (hbounds e).1
         have hbR : (b e : ℝ) = (y e : ℝ) := by exact_mod_cast hbZ
         simp only [Set.indicator, heH, ↓reduceIte, mul_zero, zero_add, hbR]; field_simp [hq_ne]⟩

/-- **Ferroni Excess Inclusion**: every lattice point in `relaxExcessSet H q` lies in
`(q : ℝ) • (M.relax H).basePolytope \ (q : ℝ) • M.basePolytope`. -/
theorem relaxExcessSet_subset_smul_sdiff [Fintype α]
    (hE : M.E = Set.univ) (hH : M.IsCircuitHyperplane H) (q : ℕ) :
    (fun y : α → ℤ ↦ (fun e ↦ (y e : ℝ))) '' relaxExcessSet H q ⊆
      ((q : ℝ) • (M.relax H).basePolytope) \ ((q : ℝ) • M.basePolytope) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨mem_smul_relax_basePolytope_of_mem_relaxExcessSet hE hH hy,
    notMem_smul_basePolytope_of_mem_relaxExcessSet hH hy⟩

/-- **Single-Pair Base Swap**: for any circuit–hyperplane `H` and base `B` of a finite-rank
matroid `M` with `|B ∩ H| + 2 ≤ M.rank`, there exist `h ∈ H \ B` and `f ∈ B \ H` such that both
`insert h (B \ {f})` and `insert f (H \ {h})` are bases of `M`. -/
theorem exists_base_swap_of_isCircuitHyperplane [RankFinite M]
    (hH : M.IsCircuitHyperplane H) (hB : M.IsBase B)
    (hcard : (B ∩ H).ncard + 2 ≤ M.rank) :
    ∃ h ∈ H \ B, ∃ f ∈ B \ H,
      M.IsBase (insert h (B \ {f})) ∧ M.IsBase (insert f (H \ {h})) := by
  have hHcard : H.ncard = M.rank := hH.ncard_eq_rank
  have hHfin : H.Finite := let ⟨y, hy⟩ := hH.nonempty
    ((hH.1.sdiff_singleton_indep hy).finite.insert y).subset (by simp [Set.insert_sdiff_singleton])
  obtain ⟨h, hhH, hhB⟩ := Set.not_subset.mp fun hsub ↦ hH.1.not_indep (hB.indep.subset hsub)
  have hhE : h ∈ M.E := hH.subset_ground hhH
  have hC : M.IsCircuit (M.fundCircuit h B) := hB.fundCircuit_isCircuit hhE hhB
  obtain ⟨f, hfC, hfH⟩ := Set.not_subset.mp (fun hCH ↦ by
    have hEq : M.fundCircuit h B = H := hC.eq_of_subset_isCircuit hH.1 hCH
    have hle := Set.ncard_le_ncard (show H \ {h} ⊆ B ∩ H from fun x ⟨hxH, hxh⟩ ↦
      ⟨(Set.mem_insert_iff.mp (M.fundCircuit_subset_insert h B (hEq.symm ▸ hxH))).resolve_left hxh,
        hxH⟩) (hHfin.subset Set.inter_subset_right)
    have hcardH := Set.ncard_sdiff_singleton_add_one hhH hHfin; omega : ¬ M.fundCircuit h B ⊆ H)
  have hfh : f ≠ h := fun hEq ↦ hfH (hEq ▸ hhH)
  have hfB : f ∈ B := (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert h B hfC)).resolve_left hfh
  have hB1 : M.IsBase (insert h (B \ {f})) := by
    have heq : insert h (B \ {f}) = insert h B \ {f} := Set.insert_sdiff_singleton_comm hfh.symm B
    have hsubG : insert h (B \ {f}) ⊆ M.E :=
      Set.insert_subset hhE (Set.sdiff_subset.trans hB.subset_ground)
    refine (by
      rw [heq]; exact (hB.indep.mem_fundCircuit_iff (hB.closure_eq.symm ▸ hhE) hhB).mp hfC :
      M.Indep (insert h (B \ {f}))).isBase_of_spanning ?_
    rw [spanning_iff_closure_eq hsubG]
    refine Set.Subset.antisymm (M.closure_subset_ground _) ?_; rw [← hB.closure_eq]
    refine M.closure_subset_closure_of_subset_closure fun x hxB ↦ ?_
    by_cases hxf : x = f
    · subst hxf; refine M.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem hfC)
      rw [heq]; exact Set.sdiff_subset_sdiff_left (M.fundCircuit_subset_insert h B)
    · exact M.subset_closure _ hsubG (Or.inr ⟨hxB, hxf⟩)
  exact ⟨h, ⟨hhH, hhB⟩, f, ⟨hfB, hfH⟩, hB1, hH.isBase_insert_sdiff hhH ⟨hB.subset_ground hfB, hfH⟩⟩

/-- **General Relaxation Sum Swap**: if `B : Fin q → Set α` is a family of bases of `M.relax H`
whose total intersection count with `H` is at most `q * (M.rank - 1)`, then there exists a family
`B' : Fin q → Set α` of bases of `M` having the exact same pointwise indicator sum. -/
theorem exists_sum_bases_of_sum_bases_relax [Finite α]
    (hH : M.IsCircuitHyperplane H) {q : ℕ} (B : Fin q → Set α)
    (hB : ∀ k, (M.relax H).IsBase (B k))
    (hsum : ∑ k : Fin q, ∑ e ∈ (Set.toFinite H).toFinset, Set.indicator (B k) (1 : α → ℤ) e ≤
      (q : ℤ) * ((M.rank : ℤ) - 1)) :
    ∃ B' : Fin q → Set α, (∀ k, M.IsBase (B' k)) ∧
      ∀ e, ∑ k : Fin q, Set.indicator (B' k) (1 : α → ℤ) e =
        ∑ k : Fin q, Set.indicator (B k) (1 : α → ℤ) e := by
  classical
  let Hf : Finset α := (Set.toFinite H).toFinset
  have hcard_inter : ∀ S : Set α, ∑ e ∈ Hf, Set.indicator S (1 : α → ℤ) e = ((S ∩ H).ncard : ℤ) :=
    fun S ↦ by rw [sum_indicator_eq_ncard_inter, Set.Finite.coe_toFinset]
  suffices hmain : ∀ c : ℕ, ∀ B : Fin q → Set α,
      (Finset.univ.filter (fun k : Fin q ↦ B k = H)).card = c →
      (∀ k, (M.relax H).IsBase (B k)) →
      (∑ k : Fin q, ∑ e ∈ Hf, Set.indicator (B k) (1 : α → ℤ) e ≤
        (q : ℤ) * ((M.rank : ℤ) - 1)) →
      ∃ B' : Fin q → Set α, (∀ k, M.IsBase (B' k)) ∧
        ∀ e, ∑ k : Fin q, Set.indicator (B' k) (1 : α → ℤ) e =
          ∑ k : Fin q, Set.indicator (B k) (1 : α → ℤ) e from hmain _ B rfl hB hsum
  intro c; induction c with
  | zero =>
    intro B hc hB _
    refine ⟨B, fun k ↦ (hH.relax_isBase_iff.mp (hB k)).resolve_right fun hEq ↦ ?_, fun _ ↦ rfl⟩
    have := Finset.card_pos.mpr ⟨k,
      show k ∈ Finset.univ.filter (fun k : Fin q ↦ B k = H) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq⟩⟩; omega
  | succ c ih =>
    intro B hc hB hsum
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter (fun k : Fin q ↦ B k = H)).card)
    have hBk₀ : B k₀ = H := (Finset.mem_filter.mp hk₀).2
    obtain ⟨k₁, hk₁_card⟩ : ∃ k₁ : Fin q, (B k₁ ∩ H).ncard + 2 ≤ M.rank := by
      by_contra hall; push Not at hall
      have hk₀_eq : ∑ e ∈ Hf, Set.indicator (B k₀) (1 : α → ℤ) e = (M.rank : ℤ) := by
        rw [hBk₀, hcard_inter, Set.inter_self, hH.ncard_eq_rank]
      have herase : ((Finset.univ.erase k₀).card : ℤ) * ((M.rank : ℤ) - 1) ≤
          ∑ k ∈ Finset.univ.erase k₀, ∑ e ∈ Hf, Set.indicator (B k) (1 : α → ℤ) e := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun k _ ↦ by rw [hcard_inter]; have := hall k; omega
      have hcard_er : (Finset.univ.erase k₀).card + 1 = q := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
        have : 0 < q := by simpa [Fintype.card_fin] using Fintype.card_pos_iff.mpr ⟨k₀⟩
        omega
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k ↦ ∑ e ∈ Hf, Set.indicator (B k) (1 : α → ℤ) e) (Finset.mem_univ k₀)
      have : ((Finset.univ.erase k₀).card : ℤ) * ((M.rank : ℤ) - 1) + (M.rank : ℤ) =
          (q : ℤ) * ((M.rank : ℤ) - 1) + 1 := by
        rw [show ((Finset.univ.erase k₀).card : ℤ) = (q : ℤ) - 1 by omega]; ring
      linarith
    have hk₁_ne_H : B k₁ ≠ H := fun hEq ↦ by
      rw [hEq, Set.inter_self, hH.ncard_eq_rank] at hk₁_card; omega
    have hk₁_ne_k₀ : k₁ ≠ k₀ := fun hEq ↦ hk₁_ne_H (hEq ▸ hBk₀)
    obtain ⟨h, ⟨hhH, hhB₁⟩, f, ⟨hfB₁, hfH⟩, hBnew₁, hBnew₀⟩ :=
      exists_base_swap_of_isCircuitHyperplane
        hH ((hH.relax_isBase_iff.mp (hB k₁)).resolve_right hk₁_ne_H) hk₁_card
    let B₁ : Fin q → Set α :=
      Function.update (Function.update B k₀ (insert f (H \ {h}))) k₁ (insert h (B k₁ \ {f}))
    have hB₁_sum : ∀ e, ∑ k : Fin q, Set.indicator (B₁ k) (1 : α → ℤ) e =
        ∑ k : Fin q, Set.indicator (B k) (1 : α → ℤ) e := fun e ↦ by
      have hpair : Set.indicator (insert h (B k₁ \ {f})) (1 : α → ℤ) e +
          Set.indicator (insert f (H \ {h})) (1 : α → ℤ) e =
          Set.indicator (B k₁) (1 : α → ℤ) e + Set.indicator H (1 : α → ℤ) e := by
        by_cases heh : e = h
        · subst heh; simp [Set.indicator, hhH, hhB₁, show e ≠ f from fun hEq ↦ hfH (hEq ▸ hhH)]
        · by_cases hef : e = f
          · subst hef; simp [Set.indicator, hfB₁, hfH, heh]
          · by_cases heB : e ∈ B k₁ <;> by_cases heH : e ∈ H <;>
              simp [Set.indicator, heh, hef, heB, heH]
      have hk0_mem : k₀ ∈ Finset.univ.erase k₁ :=
        Finset.mem_erase.mpr ⟨hk₁_ne_k₀.symm, Finset.mem_univ k₀⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), ← Finset.add_sum_erase _ _ hk0_mem,
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun k ↦ Set.indicator (B k) (1 : α → ℤ) e)
          (Finset.mem_univ k₁),
        ← Finset.add_sum_erase (s := Finset.univ.erase k₁)
          (f := fun k ↦ Set.indicator (B k) (1 : α → ℤ) e) hk0_mem,
        show ∑ k ∈ (Finset.univ.erase k₁).erase k₀, Set.indicator (B₁ k) (1 : α → ℤ) e =
            ∑ k ∈ (Finset.univ.erase k₁).erase k₀, Set.indicator (B k) (1 : α → ℤ) e from
          Finset.sum_congr rfl fun k hk ↦ by
            simp [B₁, (Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
      simp only [B₁, Function.update_self, Function.update_of_ne hk₁_ne_k₀.symm, hBk₀]; linarith
    obtain ⟨B', hB', hB'sum⟩ := ih B₁ (by
      rw [show (Finset.univ.filter (fun k : Fin q ↦ B₁ k = H)) =
            (Finset.univ.filter (fun k : Fin q ↦ B k = H)).erase k₀ by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hk1 : k = k₁
          · subst hk1; simp [B₁, show insert h (B k \ {f}) ≠ H from
              fun hEq ↦ hH.1.not_indep (hEq ▸ hBnew₁.indep), hk₁_ne_H]
          · by_cases hk0 : k = k₀
            · subst hk0; simp [B₁, hk1,
                show insert f (H \ {h}) ≠ H from fun hEq ↦ hfH (hEq ▸ Set.mem_insert f _)]
            · simp [B₁, hk1, hk0],
        Finset.card_erase_of_mem hk₀, hc]; omega)
      (fun k ↦ by
        by_cases hk1 : k = k₁
        · subst hk1; simp [B₁, hH.relax_isBase_of_isBase hBnew₁]
        · by_cases hk0 : k = k₀
          · subst hk0; simp [B₁, hk1, hH.relax_isBase_of_isBase hBnew₀]
          · simp [B₁, hk1, hk0, hB k])
      (by rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ ↦ hB₁_sum e, Finset.sum_comm]
          exact hsum)
    exact ⟨B', hB', fun e ↦ (hB'sum e).trans (hB₁_sum e)⟩

/-- **Relaxation Base-Sum Membership**: if a sum of `q` base indicators of `M.relax H` has total
weight at most `q * (M.rank - 1)` on `H`, then it already lies in `(q : ℝ) • M.basePolytope`. -/
theorem mem_smul_basePolytope_of_sum_bases_relax [Finite α]
    (hH : M.IsCircuitHyperplane H) {q : ℕ} (B : Fin q → Set α)
    (hB : ∀ k, (M.relax H).IsBase (B k))
    (hsum : ∑ k : Fin q, ∑ e ∈ (Set.toFinite H).toFinset, Set.indicator (B k) (1 : α → ℤ) e ≤
      (q : ℤ) * ((M.rank : ℤ) - 1)) :
    (fun e ↦ ∑ k : Fin q, Set.indicator (B k) (1 : α → ℝ) e) ∈ (q : ℝ) • M.basePolytope := by
  classical
  cases q with
  | zero => obtain ⟨x, hx⟩ := basePolytope_nonempty M; exact ⟨x, hx, by ext e; simp⟩
  | succ q =>
    obtain ⟨B', hB', hB'sum⟩ := exists_sum_bases_of_sum_bases_relax hH B hB hsum
    have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    refine ⟨fun e ↦ (∑ k : Fin (q + 1), Set.indicator (B' k) (1 : α → ℝ) e) / ((q + 1 : ℕ) : ℝ),
      ?_, ?_⟩
    · rw [basePolytope_def, mem_convexHull_iff_exists_fintype]
      refine ⟨Fin (q + 1), inferInstance, fun _ ↦ 1 / ((q + 1 : ℕ) : ℝ),
        fun k ↦ Set.indicator (B' k) (1 : α → ℝ), fun _ ↦ by positivity,
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
            exact mul_inv_cancel₀ hq_ne),
        fun k ↦ ⟨B' k, hB' k, rfl⟩, by
          ext e; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_div]
          ring⟩
    · ext e; simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq_ne]
      have hconv : ∀ f : Fin (q + 1) → Set α,
          ∑ k : Fin (q + 1), Set.indicator (f k) (1 : α → ℝ) e =
            ((∑ k : Fin (q + 1), Set.indicator (f k) (1 : α → ℤ) e : ℤ) : ℝ) := fun f ↦ by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : e ∈ f k <;> simp [Set.indicator, hk]
      rw [hconv B', hconv B, hB'sum e]

private lemma ncard_setOf_sum_eq_choose (S : Finset α) (hS : S.Nonempty) (m : ℕ) :
    ({f : S → ℕ | ∑ x : S, f x = m} : Set (S → ℕ)).ncard =
      Nat.choose (m + S.card - 1) (S.card - 1) := by
  classical
  have hsum_count : ∀ t : Multiset S, ∑ x : S, t.count x = t.card := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let e : Sym S m ≃ {f : S → ℕ | ∑ x : S, f x = m} :=
    { toFun := fun s ↦ ⟨fun x ↦ s.val.count x, show ∑ x : S, s.val.count x = m by
        rw [hsum_count, s.prop]⟩
      invFun := fun f ↦ ⟨∑ x : S, Multiset.replicate (f.1 x) x, by
        simpa [Multiset.card_sum] using f.2⟩
      left_inv := fun s ↦ Subtype.ext <| Multiset.ext.mpr fun a ↦ by
        simp [Multiset.count_sum', Multiset.count_replicate]
      right_inv := fun f ↦ Subtype.ext <| funext fun a ↦ by
        simp [Multiset.count_sum', Multiset.count_replicate] }
  let _ : Fintype {f : S → ℕ | ∑ x : S, f x = m} :=
    (Set.finite_coe_iff.mp (Finite.of_equiv (Sym S m) e)).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.multichoose_eq]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
  rw [show S.card + m - 1 = m + S.card - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- **Cardinality of the Ferroni Excess Set**: for any nonempty proper subset `H` of a finite
type `α` and any `q : ℕ`,
`(relaxExcessSet H q).ncard = ∑ m < q, C(m + |H| - 1, |H| - 1) * C(m + |Hᶜ| - 1, |Hᶜ| - 1)`. -/
theorem ncard_relaxExcessSet [Fintype α] {H : Set α} (hH : H.Nonempty) (hHc : Hᶜ.Nonempty)
    (q : ℕ) :
    (relaxExcessSet H q).ncard =
      ∑ m ∈ Finset.range q,
        Nat.choose (m + H.ncard - 1) (H.ncard - 1) *
          Nat.choose (m + Hᶜ.ncard - 1) (Hᶜ.ncard - 1) := by
  classical
  let Hf : Finset α := (Set.toFinite H).toFinset
  let Hcf : Finset α := Hfᶜ
  have hmemHf : ∀ e, e ∈ Hf ↔ e ∈ H := fun e ↦ (Set.toFinite H).mem_toFinset
  have hHf_ne : Hf.Nonempty := let ⟨e, he⟩ := hH; ⟨e, (hmemHf e).mpr he⟩
  have hHcf_ne : Hcf.Nonempty :=
    let ⟨e, he⟩ := hHc; ⟨e, Finset.mem_compl.mpr ((hmemHf e).not.mpr he)⟩
  have hHf_card : Hf.card = H.ncard := (Set.ncard_eq_toFinset_card H (Set.toFinite H)).symm
  have hHcf_card : Hcf.card = Hᶜ.ncard := by
    rw [Set.ncard_eq_toFinset_card Hᶜ (Set.toFinite Hᶜ)]; congr 1; ext e; simp [Hcf, hmemHf]
  let φ : (Σ m : Fin q, {a : Hf → ℕ | ∑ x, a x = m.1} × {b : Hcf → ℕ | ∑ x, b x = m.1}) →
      (α → ℤ) := fun ⟨_, ⟨a, _⟩, ⟨b, _⟩⟩ e ↦
    if he : e ∈ Hf then (q : ℤ) - (a ⟨e, he⟩ : ℤ) else (b ⟨e, Finset.mem_compl.mpr he⟩ : ℤ)
  have hφ_range : Set.range φ = relaxExcessSet H q := by
    ext y; constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩; rw [mem_relaxExcessSet_iff]
      have hsumH : ∑ e ∈ Hf, φ ⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ e = (q : ℤ) * H.ncard - (m : ℤ) := by
        rw [← Finset.sum_coe_sort Hf,
          show ∑ x : Hf, φ ⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ x.1 = ∑ x : Hf, ((q : ℤ) - (a x : ℤ)) from
            Finset.sum_congr rfl fun x _ ↦ by simp [φ, x.2],
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, hHf_card, show (∑ x : Hf, (a x : ℤ)) = (m : ℤ) by exact_mod_cast ha]; ring
      have hsumHc : ∑ e ∈ Hcf, φ ⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ e = (m : ℤ) := by
        rw [← Finset.sum_coe_sort Hcf,
          show ∑ x : Hcf, φ ⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ x.1 = ∑ x : Hcf, (b x : ℤ) from
            Finset.sum_congr rfl fun x _ ↦ by simp [φ, Finset.mem_compl.mp x.2]]; exact_mod_cast hb
      refine ⟨fun e ↦ ?_,
        (by rw [← Finset.sum_add_sum_compl Hf, show Hfᶜ = Hcf from rfl, hsumH, hsumHc]; ring), ?_⟩
      · by_cases he : e ∈ Hf
        · simp only [φ, he, ↓reduceDIte]
          have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨e, he⟩ : Hf))).trans_eq ha; omega
        · simp only [φ, he, ↓reduceDIte]
          have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨e, Finset.mem_compl.mpr he⟩ : Hcf))).trans_eq hb; omega
      · change (q : ℤ) * ((H.ncard : ℤ) - 1) < ∑ e ∈ Hf, _; rw [hsumH]
        have : (q : ℤ) * ((H.ncard : ℤ) - 1) = (q : ℤ) * H.ncard - q := by ring
        linarith [show (m : ℤ) < (q : ℤ) by exact_mod_cast hm]
    · intro hy; have hbounds := (mem_relaxExcessSet_iff.mp hy).1
      obtain ⟨m, hmq, _, ha_sum, hb_sum⟩ := relaxExcessSet_decomp hy
      refine ⟨⟨⟨m, hmq⟩, ⟨fun x ↦ ((q : ℤ) - y x.1).toNat, by
          change ∑ x : Hf, ((q : ℤ) - y x.1).toNat = m
          rw [Finset.sum_coe_sort Hf (fun e ↦ ((q : ℤ) - y e).toNat)]; exact ha_sum⟩,
        ⟨fun x ↦ (y x.1).toNat, by
          change ∑ x : Hcf, (y x.1).toNat = m
          rw [Finset.sum_coe_sort Hcf (fun e ↦ (y e).toNat)]; exact hb_sum⟩⟩, ?_⟩
      ext e; by_cases he : e ∈ Hf
      · simp only [φ, he, ↓reduceDIte]
        have := Int.toNat_of_nonneg (show 0 ≤ (q : ℤ) - y e by linarith [(hbounds e).2]); omega
      · simp only [φ, he, ↓reduceDIte]; exact Int.toNat_of_nonneg (hbounds e).1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨m₁, _⟩, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨m₂, _⟩, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hEq
    have ha_eq : a₁ = a₂ := funext fun x ↦ by
      have h := congr_fun hEq x.1; simp only [φ, x.2, ↓reduceDIte] at h
      exact_mod_cast (by linarith : (a₁ x : ℤ) = (a₂ x : ℤ))
    have hb_eq : b₁ = b₂ := funext fun x ↦ by
      have h := congr_fun hEq x.1; simp only [φ, Finset.mem_compl.mp x.2, ↓reduceDIte] at h
      exact_mod_cast h
    have hm_eq : m₁ = m₂ := by
      have h1 : ∑ x, a₁ x = m₁ := ha₁; have h2 : ∑ x, a₂ x = m₂ := ha₂; rw [← h1, ← h2, ha_eq]
    subst hm_eq
    rw [show (⟨a₁, ha₁⟩ : {a : Hf → ℕ | ∑ x, a x = m₁}) = ⟨a₂, ha₂⟩ from Subtype.ext ha_eq,
      show (⟨b₁, hb₁⟩ : {b : Hcf → ℕ | ∑ x, b x = m₁}) = ⟨b₂, hb₂⟩ from Subtype.ext hb_eq]
  have hfin_set : ∀ (S : Finset α) (m : ℕ), ({f : S → ℕ | ∑ x, f x = m} : Set (S → ℕ)).Finite :=
    fun S m ↦ (Set.Finite.pi fun _ : S ↦ Set.finite_Iic m).subset fun f hf x _ ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq hf
  let instA : ∀ m : ℕ, Fintype {a : Hf → ℕ | ∑ x, a x = m} := fun m ↦ (hfin_set Hf m).fintype
  let instB : ∀ m : ℕ, Fintype {b : Hcf → ℕ | ∑ x, b x = m} := fun m ↦ (hfin_set Hcf m).fintype
  rw [← hφ_range, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Fin.sum_univ_eq_sum_range
      (fun m ↦ @Fintype.card ({a : Hf → ℕ | ∑ x, a x = m} × {b : Hcf → ℕ | ∑ x, b x = m})
        (@instFintypeProd _ _ (instA m) (instB m)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_setOf_sum_eq_choose Hf hHf_ne m,
    ncard_setOf_sum_eq_choose Hcf hHcf_ne m, hHf_card, hHcf_card]

/-! ### 2. Combinatorial Convolution and Generating Function Identity -/

private lemma choose_mul_choose_sub_eq (b i k : ℕ) (hib : i ≤ b) (hkb : k ≤ b) :
    Nat.choose b i * Nat.choose (b - i) (b - k) = Nat.choose b k * Nat.choose k i := by
  by_cases hik : i ≤ k
  · have h1 := Nat.choose_mul (n := b) (k := k) (s := i) hik
    rw [Nat.choose_symm_of_eq_add (by omega : b - i = (b - k) + (k - i))]; linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : b - i < b - k),
      Nat.choose_eq_zero_of_lt (by omega : k < i), mul_zero, mul_zero]

private lemma choose_add_mul_choose_eq (m a k : ℕ) :
    Nat.choose (m + a) (a + k) * Nat.choose (a + k) k = Nat.choose (m + a) a * Nat.choose m k := by
  by_cases hkm : k ≤ m
  · have h1 := Nat.choose_mul (n := m + a) (k := a + k) (s := a) (by omega)
    rw [show m + a - a = m by omega, show a + k - a = k by omega] at h1
    rw [Nat.choose_symm_of_eq_add (by omega : a + k = k + a)]; exact h1
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + a < a + k),
      Nat.choose_eq_zero_of_lt (by omega : m < k), zero_mul, mul_zero]

/-- **Combinatorial Convolution Identity**: for all `m, a, b : ℕ`,
`C(m + a, a) * C(m + b, b) = ∑ i ≤ m, C(a, i) * C(b, i) * C(m - i + a + b, a + b)`. -/
theorem choose_mul_choose_eq_sum (m a b : ℕ) :
    Nat.choose (m + a) a * Nat.choose (m + b) b =
      ∑ i ∈ Finset.range (m + 1),
        Nat.choose a i * Nat.choose b i * Nat.choose (m - i + a + b) (a + b) := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : min m b + 1 ≤ m + 1)) (fun i hi hnot ↦ by
    simp only [Finset.mem_range] at hi hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : b < i), mul_zero, zero_mul])]
  have hvand : ∀ i ∈ Finset.range (min m b + 1),
      Nat.choose (m - i + a + b) (a + b) =
        ∑ k ∈ Finset.range (b + 1), Nat.choose (m + a) (a + k) * Nat.choose (b - i) (b - k) := by
    intro i hi; simp only [Finset.mem_range] at hi
    rw [show m - i + a + b = (m + a) + (b - i) by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ Nat.choose (m + a) x * Nat.choose (b - i) y),
      show (a + b).succ = a + (b + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun x hx ↦ by
        have := Finset.mem_range.mp hx
        rw [Nat.choose_eq_zero_of_lt (by omega : b - i < a + b - x), mul_zero]), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
  calc
    Nat.choose (m + a) a * Nat.choose (m + b) b
      = ∑ k ∈ Finset.range (b + 1),
          Nat.choose (m + a) (a + k) * Nat.choose b k * Nat.choose (a + k) k := by
        rw [Nat.add_choose_eq m b, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ Nat.choose m x * Nat.choose b y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
          show Nat.choose (m + a) a * (Nat.choose m k * Nat.choose b k) =
            Nat.choose b k * (Nat.choose (m + a) a * Nat.choose m k) by ring,
          ← choose_add_mul_choose_eq]; ring
    _ = ∑ k ∈ Finset.range (b + 1),
          Nat.choose (m + a) (a + k) * ∑ i ∈ Finset.range (min m b + 1),
            Nat.choose a i * (Nat.choose b k * Nat.choose k i) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkm : k ≤ m
        · rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ min m b + 1))
            (fun i _ hnot ↦ by
              rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hnot; omega : k < i),
                mul_zero, mul_zero]),
            show ∑ i ∈ Finset.range (k + 1), Nat.choose a i * (Nat.choose b k * Nat.choose k i) =
              Nat.choose b k * ∑ i ∈ Finset.range (k + 1), Nat.choose a i * Nat.choose k (k - i) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring,
            ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y ↦ Nat.choose a x * Nat.choose k y), ← Nat.add_choose_eq]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + a < a + k)]; simp
    _ = ∑ i ∈ Finset.range (min m b + 1), ∑ k ∈ Finset.range (b + 1),
          Nat.choose a i * Nat.choose b i *
            (Nat.choose (m + a) (a + k) * Nat.choose (b - i) (b - k)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← choose_mul_choose_sub_eq b i k (by simp only [Finset.mem_range] at hi; omega)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    _ = ∑ i ∈ Finset.range (min m b + 1),
          Nat.choose a i * Nat.choose b i * Nat.choose (m - i + a + b) (a + b) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.mul_sum, hvand i hi]

private lemma one_sub_X_pow_mul_choose_series (n : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℝ)) ^ (n + 1) *
      PowerSeries.mk (fun j ↦ (Nat.choose (j + n) n : ℝ)) = 1 := by
  induction n with
  | zero => ext k; cases k <;> simp [sub_mul, PowerSeries.coeff_succ_X_mul]
  | succ n ih =>
    rw [pow_succ, mul_assoc, show (1 - (PowerSeries.X : PowerSeries ℝ)) *
        PowerSeries.mk (fun j ↦ (Nat.choose (j + (n + 1)) (n + 1) : ℝ)) =
        PowerSeries.mk (fun j ↦ (Nat.choose (j + n) n : ℝ)) by
      ext k; cases k with
      | zero => simp [sub_mul]
      | succ k =>
        simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        rw [show k + 1 + (n + 1) = (k + (n + 1)) + 1 by omega, Nat.choose_succ_succ,
          show k + 1 + n = k + (n + 1) by omega]; push_cast; ring]; exact ih

/-- **Ferroni Generating Function Identity**: for all `a, b : ℕ`,
`(1 - X)^(a + b + 2) * ∑_q (∑_{m < q} C(m + a, a) C(m + b, b)) X^q`
equals `X * ∑_{i = 0}^{min a b} C(a, i) C(b, i) X^i`. -/
theorem one_sub_X_pow_mul_relaxExcess_series (a b : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℝ)) ^ (a + b + 2) *
      PowerSeries.mk (fun q ↦
        (∑ m ∈ Finset.range q, Nat.choose (m + a) a * Nat.choose (m + b) b : ℝ)) =
    ((Polynomial.X * ∑ i ∈ Finset.range (min a b + 1),
      Polynomial.C ((Nat.choose a i * Nat.choose b i : ℕ) : ℝ) * Polynomial.X ^ i :
        Polynomial ℝ) : PowerSeries ℝ) := by
  let F : PowerSeries ℝ := PowerSeries.mk fun q ↦
    (∑ m ∈ Finset.range q, Nat.choose (m + a) a * Nat.choose (m + b) b : ℝ)
  let G : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ((Nat.choose (m + a) a * Nat.choose (m + b) b : ℕ) : ℝ)
  let S : PowerSeries ℝ := PowerSeries.mk fun j ↦ (Nat.choose (j + (a + b)) (a + b) : ℝ)
  let Qpoly : Polynomial ℝ := ∑ i ∈ Finset.range (min a b + 1),
    Polynomial.C ((Nat.choose a i * Nat.choose b i : ℕ) : ℝ) * Polynomial.X ^ i
  let Q : PowerSeries ℝ := (Qpoly : PowerSeries ℝ)
  have hQcoeff : ∀ i : ℕ, PowerSeries.coeff i Q =
      ((Nat.choose a i * Nat.choose b i : ℕ) : ℝ) := fun i ↦ by
    rw [Polynomial.coeff_coe, show Qpoly.coeff i = ∑ j ∈ Finset.range (min a b + 1),
      (Polynomial.C ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) * Polynomial.X ^ j).coeff i by
        simp [Qpoly]]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rfl
    · rcases (by omega : a < i ∨ b < i) with ha | hb
      · simp [Nat.choose_eq_zero_of_lt ha]
      · simp [Nat.choose_eq_zero_of_lt hb]
  have h1 : (1 - (PowerSeries.X : PowerSeries ℝ)) * F = PowerSeries.X * G := by
    ext k; cases k with
    | zero => simp [F, G, sub_mul]
    | succ k =>
      simp only [F, G, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, Finset.sum_range_succ, Nat.cast_mul]; ring
  have h2 : G = S * Q := by
    ext m; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [G, S, PowerSeries.coeff_mk, hQcoeff]
    rw [← Finset.sum_range_reflect (fun p ↦ (Nat.choose (p + (a + b)) (a + b) : ℝ) *
      ((Nat.choose a (m - p) * Nat.choose b (m - p) : ℕ) : ℝ)) (m + 1)]
    simp only [Nat.add_sub_cancel]
    rw [show ∑ i ∈ Finset.range (m + 1), (Nat.choose (m - i + (a + b)) (a + b) : ℝ) *
          ((Nat.choose a (m - (m - i)) * Nat.choose b (m - (m - i)) : ℕ) : ℝ) =
        ((∑ i ∈ Finset.range (m + 1),
          Nat.choose a i * Nat.choose b i * Nat.choose (m - i + a + b) (a + b) : ℕ) : ℝ) by
        push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          show m - i + (a + b) = m - i + a + b by omega]; ring,
      ← choose_mul_choose_eq_sum]
  change (1 - (PowerSeries.X : PowerSeries ℝ)) ^ (a + b + 2) * F =
    ((Polynomial.X * Qpoly : Polynomial ℝ) : PowerSeries ℝ)
  rw [show (1 - (PowerSeries.X : PowerSeries ℝ)) ^ (a + b + 2) * F =
      PowerSeries.X * (((1 - (PowerSeries.X : PowerSeries ℝ)) ^ (a + b + 1) * S) * Q) by
        rw [show a + b + 2 = (a + b + 1) + 1 by omega, pow_succ, mul_assoc, h1, h2]; ring,
    one_sub_X_pow_mul_choose_series (a + b), one_mul]
  simp [Q, Polynomial.coe_mul, Polynomial.coe_X]

/-- **Ferroni Generating Function for `relaxExcessSet`**: for any nonempty proper subset `H` of a
finite type `α`, multiplying `∑_q |relaxExcessSet H q| X^q` by `(1 - X)^{|α|}` yields the exact
polynomial `X * ∑_{i=0}^{min(|H|-1, |Hᶜ|-1)} C(|H|-1, i) C(|Hᶜ|-1, i) X^i`. -/
theorem one_sub_X_pow_mul_ncard_relaxExcessSet_series [Fintype α] {H : Set α}
    (hH : H.Nonempty) (hHc : Hᶜ.Nonempty) :
    (1 - (PowerSeries.X : PowerSeries ℝ)) ^ (Fintype.card α) *
      PowerSeries.mk (fun q ↦ ((relaxExcessSet H q).ncard : ℝ)) =
    ((Polynomial.X * ∑ i ∈ Finset.range (min (H.ncard - 1) (Hᶜ.ncard - 1) + 1),
      Polynomial.C ((Nat.choose (H.ncard - 1) i * Nat.choose (Hᶜ.ncard - 1) i : ℕ) : ℝ) *
        Polynomial.X ^ i : Polynomial ℝ) : PowerSeries ℝ) := by
  have hpos1 : 1 ≤ H.ncard :=
    Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite H)).mpr hH).ne'
  have hpos2 : 1 ≤ Hᶜ.ncard :=
    Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite Hᶜ)).mpr hHc).ne'
  have hsum : H.ncard + Hᶜ.ncard = Fintype.card α := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite H) (Set.toFinite Hᶜ),
      Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [show Fintype.card α = (H.ncard - 1) + (Hᶜ.ncard - 1) + 2 by omega]
  convert one_sub_X_pow_mul_relaxExcess_series (H.ncard - 1) (Hᶜ.ncard - 1) using 3
  ext q; rw [ncard_relaxExcessSet hH hHc q]; push_cast
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show m + H.ncard - 1 = m + (H.ncard - 1) by omega,
      show m + Hᶜ.ncard - 1 = m + (Hᶜ.ncard - 1) by omega]

end FerroniRelaxation

/-! ### 3. Non-Vacuity and Non-Tautology Witness -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `Matroid.relaxExcessSet` on the nontrivial carrier
`Fin 2` with `H = {0}` and `q = 1`: the indicator of `{0}` belongs to `relaxExcessSet {0} 1`,
while `0` does not. -/
theorem relaxExcessSet_witnesses :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0) ∈
      relaxExcessSet ({(0 : Fin 2)} : Set (Fin 2)) 1 ∧
    (0 : Fin 2 → ℤ) ∉ relaxExcessSet ({(0 : Fin 2)} : Set (Fin 2)) 1 := by
  classical
  have hfin : (Set.toFinite ({(0 : Fin 2)} : Set (Fin 2))).toFinset = {0} := by ext i; simp
  constructor
  · rw [mem_relaxExcessSet_iff, hfin]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp, by simp⟩
  · rw [mem_relaxExcessSet_iff, hfin]; intro h; have := h.2.2; simp at this

end Witnesses

end Matroid
