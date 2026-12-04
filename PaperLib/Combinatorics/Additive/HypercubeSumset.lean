/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.HypercubeSumset.RealVar
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hypercube Sumsets and the BKMP Inequality

This module formalizes the Brown–Keane–Moran–Pearce (BKMP) discrete hypercube sumset lower bound
on top of the real-variable inequality `Real.bkmp_ineq`, together with base-`d` digit evaluation
and its application to iterated sumsets of binary hypercube images.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Finset.baseEval`: base-`d` evaluation `∑ i : Fin m, v i * d ^ i.val` of a digit vector
  `v : Fin m → ℕ`.

## Main results

* `Finset.card_sum_hypercube_ge`, `Finset.card_sum_hypercube_density_ge`,
  `Finset.card_sum_hypercube_bool_ge`: BKMP hypercube sumset lower bounds for subsets of
  `{0, 1}^n ⊆ (Fin n → ℕ)` and `Fin n → Bool`.
* `Finset.baseEval_zero`, `Finset.baseEval_add`, `Finset.baseEval_sum`, `Finset.baseEval_lt`,
  `Finset.baseEval_injOn`: additivity, range bound, and injectivity of base-`d` digit evaluation.
* `Finset.card_nsmul_image_baseEval_ge`, `Finset.card_nsmul_image_baseEval_int_ge`: lower bounds
  for `(d - 1)`-fold sumsets of (optionally integer-shifted) base-`d` binary hypercube images.

## References

* G. Brown, M. S. Keane, W. Moran, and C. E. M. Pearce, *An inequality, with applications to
  Cantor measures and normal numbers*, Mathematika **35** (1988), no. 1, 87–94,
  doi:10.1112/S0025579300006306.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics **105**,
  Cambridge University Press (2006), doi:10.1017/CBO9780511755149.
* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer
  (2011), doi:10.1007/978-3-642-17364-6.

## Tags

additive combinatorics, hypercube sumset, BKMP inequality, base-d digit evaluation
-/

public section

open scoped Pointwise

namespace Finset

private lemma sum_mem_sum_finset {ι α : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (F : ι → Finset α) {f : ι → α} (hf : ∀ i ∈ s, f i ∈ F i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Finset.add_mem_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma mem_sum_finset {ι α : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (F : ι → Finset α) {w : α} (hw : w ∈ ∑ i ∈ s, F i) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ F i) ∧ ∑ i ∈ s, f i = w := by
  classical
  induction s using Finset.induction generalizing w with
  | empty =>
    rw [Finset.sum_empty] at hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), Finset.sum_empty⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨f, hf, hsum⟩ := ih hy
    refine ⟨fun i ↦ if i = a then x else f i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hx]
      · simp [ne_of_mem_of_not_mem his ha, hf i his]
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcongr : (∑ i ∈ s, if i = a then x else f i) = ∑ i ∈ s, f i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) ha
      rw [hcongr, hsum]

private lemma sum_ite_lt_zero_one {r : ℕ} (j : Fin (r + 1)) :
    (∑ i : Fin r, if i.val < j.val then (0 : ℕ) else 1) = r - j.val := by
  have h1 : (∑ i : Fin r, if i.val < j.val then (0 : ℕ) else 1) =
      (Finset.univ.filter (fun i : Fin r ↦ ¬ i.val < j.val)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [h1]
  refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨j.val + k, by omega⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨i.val - j.val, by omega, by ext; simp; omega⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · intro a b ha hb h
    have := congrArg Fin.val h
    simp only at this
    omega

private lemma card_image_tail_filter_const {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (c : ℕ) :
    ((S.filter fun v ↦ v 0 = c).image fun v (k : Fin n) ↦ v k.succ).card =
      (S.filter fun v ↦ v 0 = c).card := by
  refine Finset.card_image_of_injOn fun u hu v hv huv ↦ ?_
  rw [Finset.mem_coe] at hu hv
  have hu0 : u 0 = c := (Finset.mem_filter.mp hu).2
  have hv0 : v 0 = c := (Finset.mem_filter.mp hv).2
  ext k
  exact Fin.cases (hu0.trans hv0.symm) (fun k' ↦ congrFun huv k') k

private lemma card_sum_hypercube_ge_of_not_nonempty {r n : ℕ} {γ : ℝ} (hγ_pos : 0 < γ)
    {A : Fin r → Finset (Fin n → ℕ)} (hne : ¬ ∀ i, (A i).Nonempty) :
    (∏ i : Fin r, ((A i).card : ℝ)) ^ γ ≤ ((∑ i : Fin r, A i).card : ℝ) := by
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hprod0 : (∏ i : Fin r, ((A i).card : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hprod0, Real.zero_rpow hγ_pos.ne']
  exact Nat.cast_nonneg _

private lemma boolIndicator_injective (n : ℕ) :
    Function.Injective (fun (v : Fin n → Bool) k ↦ if v k then (1 : ℕ) else 0) := by
  intro u v h
  ext k
  have hk := congrFun h k
  cases h1 : u k <;> cases h2 : v k <;> simp_all

/-- The Brown–Keane–Moran–Pearce (BKMP) hypercube sumset lower bound: for `1 ≤ r` and finite
subsets `A₀, ..., A_{r-1} ⊆ {0, 1}^n ⊆ (Fin n → ℕ)`,
`(∏ i, #(A i)) ^ (log (r + 1) / (r * log 2)) ≤ #(∑ i, A i)`. -/
theorem card_sum_hypercube_ge (r n : ℕ) (hr : 1 ≤ r)
    (A : Fin r → Finset (Fin n → ℕ)) (hA : ∀ i x, x ∈ A i → ∀ k, x k ≤ 1) :
    (∏ i : Fin r, ((A i).card : ℝ)) ^ (Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)) ≤
      ((∑ i : Fin r, A i).card : ℝ) := by
  set γ : ℝ := Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)
  have hγ_pos : 0 < γ := Real.bkmpExp_pos r hr
  induction n with
  | zero =>
    by_cases hne : ∀ i, (A i).Nonempty
    · have hcard1 : ∀ i, (A i).card = 1 := fun i ↦ by
        obtain ⟨x, hx⟩ := hne i
        refine Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩⟩
        intro y _
        ext k
        exact Fin.elim0 k
      have hprod1 : (∏ i : Fin r, ((A i).card : ℝ)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [hcard1 i]
      have hsum_ne : (∑ i : Fin r, A i).Nonempty := by
        choose f hf using hne
        exact ⟨∑ i : Fin r, f i, sum_mem_sum_finset Finset.univ A fun i _ ↦ hf i⟩
      rw [hprod1, Real.one_rpow]
      exact_mod_cast Finset.one_le_card.mpr hsum_ne
    · exact card_sum_hypercube_ge_of_not_nonempty hγ_pos hne
  | @succ n ih =>
    by_cases hne : ∀ i, (A i).Nonempty
    · -- Step 1: Partition each `A i` along coordinate `0` and sort the `0`-slice densities.
      let A0 : Fin r → Finset (Fin (n + 1) → ℕ) := fun i ↦ (A i).filter fun v ↦ v 0 = 0
      let A1 : Fin r → Finset (Fin (n + 1) → ℕ) := fun i ↦ (A i).filter fun v ↦ v 0 = 1
      have hdisj : ∀ i, Disjoint (A0 i) (A1 i) := fun i ↦
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hunion : ∀ i, A0 i ∪ A1 i = A i := fun i ↦ by
        ext v
        simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hA i v hv 0) with h0 | h1
          · exact Or.inl ⟨hv, h0⟩
          · exact Or.inr ⟨hv, h1⟩
      have hsplit_card : ∀ i, (A0 i).card + (A1 i).card = (A i).card := fun i ↦ by
        rw [← Finset.card_union_of_disjoint (hdisj i), hunion i]
      let x : Fin r → ℝ := fun i ↦ ((A0 i).card : ℝ) / ((A i).card : ℝ)
      let σ : Equiv.Perm (Fin r) := Tuple.sortDesc x
      let A' : Fin r → Finset (Fin (n + 1) → ℕ) := A ∘ σ
      let A0' : Fin r → Finset (Fin (n + 1) → ℕ) := A0 ∘ σ
      let A1' : Fin r → Finset (Fin (n + 1) → ℕ) := A1 ∘ σ
      let x' : Fin r → ℝ := x ∘ σ
      have hx'_anti : Antitone x' := Tuple.antitone_sortDesc x
      have hx'_mem : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
        have hpos : (0 : ℝ) ≤ (A0' i).card := Nat.cast_nonneg _
        have hApos : (0 : ℝ) < (A' i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne (σ i)))
        have hle : ((A0' i).card : ℝ) ≤ (A' i).card := by
          dsimp only [A0', A']
          exact_mod_cast (show (A0 (σ i)).card ≤ (A (σ i)).card by linarith [hsplit_card (σ i)])
        exact ⟨div_nonneg hpos hApos.le, (div_le_one hApos).mpr hle⟩
      have h1_sub_x' : ∀ i, 1 - x' i = ((A1' i).card : ℝ) / ((A' i).card : ℝ) := fun i ↦ by
        have hApos : ((A (σ i)).card : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne (σ i)))).ne'
        have hsc : ((A0 (σ i)).card : ℝ) + ((A1 (σ i)).card : ℝ) = ((A (σ i)).card : ℝ) := by
          exact_mod_cast hsplit_card (σ i)
        dsimp only [x', Function.comp_apply, A0', A1', A', x]
        rw [one_sub_div hApos, ← hsc]
        ring
      -- Step 2: Project slices to `{0, 1}^n` and apply the induction hypothesis to each fiber.
      let tail : (Fin (n + 1) → ℕ) → (Fin n → ℕ) := fun v k ↦ v k.succ
      let B0 : Fin r → Finset (Fin n → ℕ) := fun i ↦ (A0' i).image tail
      let B1 : Fin r → Finset (Fin n → ℕ) := fun i ↦ (A1' i).image tail
      have hB0_card : ∀ i, (B0 i).card = (A0' i).card := fun i ↦
        card_image_tail_filter_const (A (σ i)) 0
      have hB1_card : ∀ i, (B1 i).card = (A1' i).card := fun i ↦
        card_image_tail_filter_const (A (σ i)) 1
      let S : Fin (r + 1) → Finset (Fin n → ℕ) :=
        fun j ↦ ∑ i : Fin r, (if i.val < j.val then B0 i else B1 i)
      let lift : Fin (r + 1) → (Fin n → ℕ) → (Fin (n + 1) → ℕ) :=
        fun j w ↦ Fin.cons (r - j.val) w
      have hS_ih : ∀ j : Fin (r + 1),
          (∏ i : Fin r, ((A' i).card : ℝ)) ^ γ *
            (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) ^ γ ≤ ((S j).card : ℝ) := by
        intro j
        have hC_cube : ∀ i y, y ∈ (if i.val < j.val then B0 i else B1 i) → ∀ k, y k ≤ 1 := by
          intro i y hy k
          split_ifs at hy with hij
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            exact hA (σ i) v (Finset.mem_filter.mp hv).1 k.succ
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            exact hA (σ i) v (Finset.mem_filter.mp hv).1 k.succ
        have hih := ih (fun i ↦ if i.val < j.val then B0 i else B1 i) hC_cube
        have hprod_eq :
            (∏ i : Fin r, (((if i.val < j.val then B0 i else B1 i).card : ℝ))) =
              (∏ i : Fin r, ((A' i).card : ℝ)) *
                (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hApos : ((A (σ i)).card : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne (σ i)))).ne'
          split_ifs with hij
          · rw [hB0_card i]
            dsimp only [x', Function.comp_apply, A0', A', x]
            rw [mul_div_cancel₀ _ hApos]
          · rw [hB1_card i, h1_sub_x' i]
            dsimp only [A1', A', Function.comp_apply]
            rw [mul_div_cancel₀ _ hApos]
        have hnn1 : 0 ≤ ∏ i : Fin r, ((A' i).card : ℝ) :=
          Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
        have hnn2 : 0 ≤ ∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i :=
          Finset.prod_nonneg fun i _ ↦ by
            split_ifs
            · exact (hx'_mem i).1
            · exact sub_nonneg.mpr (hx'_mem i).2
        rw [hprod_eq, Real.mul_rpow hnn1 hnn2] at hih
        exact hih
      -- Step 3: Embed the `r + 1` fibers disjointly into `∑ i, A' i`.
      have h_lift_mem : ∀ j : Fin (r + 1), (S j).image (lift j) ⊆ ∑ i : Fin r, A' i := by
        intro j y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨g, hg, hsum_g⟩ := mem_sum_finset Finset.univ
          (fun i ↦ if i.val < j.val then B0 i else B1 i) hw
        have hf_ex : ∀ i : Fin r, ∃ v ∈ A' i,
            v 0 = (if i.val < j.val then 0 else 1) ∧ tail v = g i := fun i ↦ by
          have hgi := hg i (Finset.mem_univ i)
          by_cases hij : i.val < j.val
          · simp only [hij, ↓reduceIte] at hgi
            obtain ⟨v, hv, htv⟩ := Finset.mem_image.mp hgi
            obtain ⟨hvA, hv0⟩ := Finset.mem_filter.mp hv
            exact ⟨v, hvA, by simp [hij, hv0], htv⟩
          · simp only [hij, ↓reduceIte] at hgi
            obtain ⟨v, hv, htv⟩ := Finset.mem_image.mp hgi
            obtain ⟨hvA, hv0⟩ := Finset.mem_filter.mp hv
            exact ⟨v, hvA, by simp [hij, hv0], htv⟩
        choose f hfA hf0 hftail using hf_ex
        have heq : lift j w = ∑ i : Fin r, f i := by
          ext k
          refine Fin.cases ?_ ?_ k
          · simp only [lift, Fin.cons_zero, Finset.sum_apply]
            have h0 : (∑ i : Fin r, f i 0) =
                ∑ i : Fin r, if i.val < j.val then (0 : ℕ) else 1 :=
              Finset.sum_congr rfl fun i _ ↦ hf0 i
            rw [h0, sum_ite_lt_zero_one j]
          · intro k'
            simp only [lift, Fin.cons_succ, Finset.sum_apply, ← hsum_g]
            exact Finset.sum_congr rfl fun i _ ↦ (congrFun (hftail i) k').symm
        rw [heq]
        exact sum_mem_sum_finset Finset.univ A' fun i _ ↦ hfA i
      have h_lift_inj : ∀ j : Fin (r + 1), Function.Injective (lift j) := fun j w₁ w₂ h ↦ by
        ext k
        have := congrFun h k.succ
        simpa [lift] using this
      have h_lift_disj :
          Pairwise fun j₁ j₂ : Fin (r + 1) ↦
            Disjoint ((S j₁).image (lift j₁)) ((S j₂).image (lift j₂)) := by
        intro j₁ j₂ hne_j
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨w₂, _, h_eq⟩ := Finset.mem_image.mp hy₂
        have h0 := congrFun h_eq 0
        simp only [lift, Fin.cons_zero] at h0
        exact hne_j (Fin.ext (by omega))
      have h_sum_cards : ∑ j : Fin (r + 1), (S j).card ≤ (∑ i : Fin r, A' i).card := by
        calc
          ∑ j : Fin (r + 1), (S j).card
              = ∑ j : Fin (r + 1), ((S j).image (lift j)).card :=
                Finset.sum_congr rfl fun j _ ↦
                  (Finset.card_image_of_injective _ (h_lift_inj j)).symm
          _ = (Finset.univ.biUnion fun j : Fin (r + 1) ↦ (S j).image (lift j)).card :=
                (Finset.card_biUnion fun j₁ _ j₂ _ h ↦ h_lift_disj h).symm
          _ ≤ (∑ i : Fin r, A' i).card :=
                Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦ h_lift_mem j)
      -- Step 4: Conclude via the real-variable BKMP inequality and permutation invariance.
      have h_bkmp := Real.bkmp_ineq r hr x' hx'_anti hx'_mem
      have hA_prod_eq : (∏ i : Fin r, ((A' i).card : ℝ)) = ∏ i : Fin r, ((A i).card : ℝ) :=
        Equiv.prod_comp σ fun i ↦ ((A i).card : ℝ)
      have hA_sum_eq : (∑ i : Fin r, A' i) = ∑ i : Fin r, A i := Equiv.sum_comp σ A
      have hnn_prod : 0 ≤ (∏ i : Fin r, ((A i).card : ℝ)) ^ γ :=
        Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) γ
      calc
        (∏ i : Fin r, ((A i).card : ℝ)) ^ γ
            ≤ (∏ i : Fin r, ((A i).card : ℝ)) ^ γ *
                ∑ j : Fin (r + 1), (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) ^ γ :=
              le_mul_of_one_le_right hnn_prod h_bkmp
        _ = ∑ j : Fin (r + 1), (∏ i : Fin r, ((A' i).card : ℝ)) ^ γ *
                (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) ^ γ := by
              rw [hA_prod_eq, Finset.mul_sum]
        _ ≤ ∑ j : Fin (r + 1), ((S j).card : ℝ) := Finset.sum_le_sum fun j _ ↦ hS_ih j
        _ ≤ ((∑ i : Fin r, A' i).card : ℝ) := by exact_mod_cast h_sum_cards
        _ = ((∑ i : Fin r, A i).card : ℝ) := by rw [hA_sum_eq]
    · exact card_sum_hypercube_ge_of_not_nonempty hγ_pos hne

/-- Density form of the BKMP hypercube sumset lower bound: if `1 ≤ r`, `A₀, ..., A_{r-1}` are
subsets of `{0, 1}^n` with `#(A i) ≥ α i * 2^n` (`0 ≤ α i`), then
`((∏ i, α i) ^ (log (r + 1) / (r * log 2))) * (r + 1)^n ≤ #(∑ i, A i)`. -/
theorem card_sum_hypercube_density_ge (r n : ℕ) (hr : 1 ≤ r)
    (A : Fin r → Finset (Fin n → ℕ)) (α : Fin r → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hA : ∀ i x, x ∈ A i → ∀ k, x k ≤ 1)
    (hcard : ∀ i, α i * (2 : ℝ) ^ n ≤ ((A i).card : ℝ)) :
    (∏ i : Fin r, α i) ^ (Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)) *
        ((r : ℝ) + 1) ^ n ≤
      ((∑ i : Fin r, A i).card : ℝ) := by
  set γ : ℝ := Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)
  have hγ_nn : 0 ≤ γ := (Real.bkmpExp_pos r hr).le
  have hpow_r : (2 : ℝ) ^ ((r : ℝ) * γ) = (r : ℝ) + 1 := by
    have hrγ : (r : ℝ) * γ = (r : ℝ) / Real.pExp r := by
      dsimp only [γ]
      rw [← Real.bkmpExp_def, Real.bkmpExp_eq_inv_pExp, div_eq_mul_inv]
    rw [hrγ, Real.two_pow_div_pExp hr]
  have h2pow : (((2 : ℝ) ^ n) ^ r) ^ γ = ((r : ℝ) + 1) ^ n := by
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (n * r),
      ← Real.rpow_mul (by positivity), Nat.cast_mul,
      show (n : ℝ) * (r : ℝ) * γ = ((r : ℝ) * γ) * (n : ℝ) by ring,
      Real.rpow_mul (by positivity), hpow_r, Real.rpow_natCast]
  have hprod_le : (∏ i : Fin r, α i * (2 : ℝ) ^ n) ≤ ∏ i : Fin r, ((A i).card : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hα i) (by positivity)) fun i _ ↦ hcard i
  have hprod_eq : (∏ i : Fin r, α i * (2 : ℝ) ^ n) =
      (∏ i : Fin r, α i) * ((2 : ℝ) ^ n) ^ r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn_α : 0 ≤ ∏ i : Fin r, α i := Finset.prod_nonneg fun i _ ↦ hα i
  calc
    (∏ i : Fin r, α i) ^ γ * ((r : ℝ) + 1) ^ n
        = (∏ i : Fin r, α i) ^ γ * (((2 : ℝ) ^ n) ^ r) ^ γ := by rw [h2pow]
    _ = (∏ i : Fin r, α i * (2 : ℝ) ^ n) ^ γ := by
        rw [← Real.mul_rpow hnn_α (by positivity), hprod_eq]
    _ ≤ (∏ i : Fin r, ((A i).card : ℝ)) ^ γ :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hα i) (by positivity))
          hprod_le hγ_nn
    _ ≤ ((∑ i : Fin r, A i).card : ℝ) := card_sum_hypercube_ge r n hr A hA

/-- Specialization of `Finset.card_sum_hypercube_ge` for subsets `A₀, ..., A_{r-1}` of the Boolean
hypercube `Fin n → Bool`, embedded into `Fin n → ℕ` via indicator coordinates. -/
theorem card_sum_hypercube_bool_ge (r n : ℕ) (hr : 1 ≤ r)
    (A : Fin r → Finset (Fin n → Bool)) :
    (∏ i : Fin r, ((A i).card : ℝ)) ^ (Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)) ≤
      ((∑ i : Fin r, (A i).image (fun v k ↦ if v k then (1 : ℕ) else 0)).card : ℝ) := by
  let toNat : (Fin n → Bool) → (Fin n → ℕ) := fun v k ↦ if v k then 1 else 0
  have hcard_eq : ∀ i, ((A i).image toNat).card = (A i).card :=
    fun i ↦ Finset.card_image_of_injective (A i) (boolIndicator_injective n)
  have hcube : ∀ i x, x ∈ (A i).image toNat → ∀ k, x k ≤ 1 := by
    intro i x hx k
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [toNat]
    split_ifs <;> omega
  simpa only [hcard_eq] using card_sum_hypercube_ge r n hr (fun i ↦ (A i).image toNat) hcube

section BaseEval

/-- Evaluation of a length-`m` digit vector `v : Fin m → ℕ` in base `d`:
`baseEval d m v = ∑ i : Fin m, v i * d ^ i.val`. -/
@[expose] def baseEval (d m : ℕ) (v : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, v i * d ^ i.val

/-- Definitional unfolding of `Finset.baseEval`. -/
theorem baseEval_def (d m : ℕ) (v : Fin m → ℕ) :
    baseEval d m v = ∑ i : Fin m, v i * d ^ i.val :=
  rfl

/-- `Finset.baseEval` vanishes on the zero vector. -/
@[simp]
theorem baseEval_zero (d m : ℕ) : baseEval d m 0 = 0 := by
  simp [baseEval_def]

/-- `Finset.baseEval` is additive in the digit vector. -/
@[simp]
theorem baseEval_add (d m : ℕ) (u v : Fin m → ℕ) :
    baseEval d m (u + v) = baseEval d m u + baseEval d m v := by
  simp [baseEval_def, add_mul, Finset.sum_add_distrib]

/-- `Finset.baseEval` commutes with finite sums of digit vectors. -/
@[simp]
theorem baseEval_sum {ι : Type*} (d m : ℕ) (s : Finset ι) (f : ι → Fin m → ℕ) :
    baseEval d m (∑ i ∈ s, f i) = ∑ i ∈ s, baseEval d m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, baseEval_add, ih]

private lemma baseEval_succ (d m : ℕ) (v : Fin (m + 1) → ℕ) :
    baseEval d (m + 1) v = v 0 + d * baseEval d m (fun i ↦ v i.succ) := by
  rw [baseEval_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', baseEval_def,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Range bound for `Finset.baseEval`: if every digit is `< d`, then `baseEval d m v < d ^ m`. -/
theorem baseEval_lt (d m : ℕ) {v : Fin m → ℕ} (hv : ∀ i, v i < d) :
    baseEval d m v < d ^ m := by
  induction m with
  | zero => simp [baseEval_def]
  | @succ m ih =>
    have htail : baseEval d m (fun i ↦ v i.succ) < d ^ m := ih (fun i ↦ hv i.succ)
    have h0 : v 0 < d := hv 0
    have hpow : 1 ≤ d ^ m := Nat.one_le_pow m d (Nat.lt_of_le_of_lt (Nat.zero_le _) h0)
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h0)
    have hle : v 0 + d * baseEval d m (fun i ↦ v i.succ) ≤ (d - 1) + d * (d ^ m - 1) :=
      Nat.add_le_add (Nat.le_pred_of_lt h0) (Nat.mul_le_mul_left d (Nat.le_pred_of_lt htail))
    calc
      baseEval d (m + 1) v = v 0 + d * baseEval d m (fun i ↦ v i.succ) := baseEval_succ d m v
      _ ≤ (d - 1) + d * (d ^ m - 1) := hle
      _ < d ^ (m + 1) := by
        rw [pow_succ']
        zify [hd1, hpow]
        nlinarith

/-- Injectivity of `Finset.baseEval d m` on digit vectors with coordinates strictly below `d`. -/
theorem baseEval_injOn (d m : ℕ) :
    Set.InjOn (baseEval d m) {v : Fin m → ℕ | ∀ i, v i < d} := by
  induction m with
  | zero =>
    intro u _ v _ _
    ext i
    exact Fin.elim0 i
  | @succ m ih =>
    intro u hu v hv heq
    rw [baseEval_succ d m u, baseEval_succ d m v] at heq
    have hu0 : u 0 < d := hu 0
    have hv0 : v 0 < d := hv 0
    have hmod := congrArg (· % d) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] at hmod
    have hdiv : baseEval d m (fun i ↦ u i.succ) = baseEval d m (fun i ↦ v i.succ) := by
      have h0 : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hu0
      rw [hmod] at heq
      exact Nat.mul_left_cancel h0 (Nat.add_left_cancel heq)
    have htail := ih (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) hdiv
    ext i
    exact Fin.cases hmod (fun j ↦ congrFun htail j) i

end BaseEval

private lemma sum_const_finset_eq_nsmul {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (k : ℕ) (S : Finset α) : (∑ _ : Fin k, S) = k • S := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma image_add_shift_subset_nsmul {S : Finset ℕ} (t : ℤ) (k : ℕ) :
    ((k • S).image fun n : ℕ ↦ (n : ℤ) + (k : ℤ) * t) ⊆
      k • (S.image fun n : ℕ ↦ (n : ℤ) + t) := by
  induction k with
  | zero => simp
  | @succ k ih =>
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    rw [succ_nsmul'] at hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
    have h1 : (a : ℤ) + t ∈ S.image (fun n : ℕ ↦ (n : ℤ) + t) :=
      Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have h2 : (b : ℤ) + (k : ℤ) * t ∈ k • (S.image fun n : ℕ ↦ (n : ℤ) + t) :=
      ih (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    have hsum : ((a + b : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) * t =
        ((a : ℤ) + t) + ((b : ℤ) + (k : ℤ) * t) := by
      push_cast; ring
    rw [succ_nsmul', hsum]
    exact Finset.add_mem_add h1 h2

/-- Lower bound on the `(d - 1)`-fold sumset of the base-`d` evaluation of a binary hypercube
subset `A ⊆ Fin m → Bool` with `#A ≥ α * 2^m`. -/
theorem card_nsmul_image_baseEval_ge (d m : ℕ) (hd : 2 ≤ d)
    (A : Finset (Fin m → Bool)) (α : ℝ) (hα : 0 ≤ α)
    (hcard : α * (2 : ℝ) ^ m ≤ (A.card : ℝ)) :
    α ^ (Real.log (d : ℝ) / Real.log 2) * (d : ℝ) ^ m ≤
      (((d - 1) • A.image fun x ↦ baseEval d m (fun i ↦ if x i then 1 else 0)).card : ℝ) := by
  set r : ℕ := d - 1
  have hr : 1 ≤ r := by omega
  have hrd : (r : ℝ) + 1 = (d : ℝ) := by
    have : r + 1 = d := by omega
    exact_mod_cast this
  let toNat : (Fin m → Bool) → (Fin m → ℕ) := fun v k ↦ if v k then 1 else 0
  let B : Finset (Fin m → ℕ) := A.image toNat
  have hB_card : (B.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injective A (boolIndicator_injective m)
  have hB_cube : ∀ (_ : Fin r) x, x ∈ B → ∀ k, x k ≤ 1 := by
    intro _ x hx k
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [toNat]
    split_ifs <;> omega
  have hbkmp := card_sum_hypercube_density_ge r m hr (fun _ ↦ B) (fun _ ↦ α)
    (fun _ ↦ hα) hB_cube (fun _ ↦ by rw [hB_card]; exact hcard)
  rw [hrd] at hbkmp
  have hpow_exp :
      (∏ _ : Fin r, α) ^ (Real.log (d : ℝ) / ((r : ℝ) * Real.log 2)) =
        α ^ (Real.log (d : ℝ) / Real.log 2) := by
    have hrpos : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast α r, ← Real.rpow_mul hα,
      show (r : ℝ) * (Real.log (d : ℝ) / ((r : ℝ) * Real.log 2)) =
        Real.log (d : ℝ) / Real.log 2 by field_simp [hrpos]]
  rw [hpow_exp] at hbkmp
  have himage_sub : (∑ _ : Fin r, B).image (baseEval d m) ⊆
      r • A.image (fun x ↦ baseEval d m (toNat x)) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f, hf, hsum_f⟩ := mem_sum_finset Finset.univ (fun _ ↦ B) hw
    have heval_mem : ∀ i : Fin r, baseEval d m (f i) ∈
        A.image (fun x ↦ baseEval d m (toNat x)) := fun i ↦ by
      obtain ⟨x, hxA, hx_eq⟩ := Finset.mem_image.mp (hf i (Finset.mem_univ i))
      exact Finset.mem_image.mpr ⟨x, hxA, by rw [hx_eq]⟩
    rw [← hsum_f, baseEval_sum, ← sum_const_finset_eq_nsmul]
    exact sum_mem_sum_finset Finset.univ _ fun i _ ↦ heval_mem i
  have hsum_inj :
      Set.InjOn (baseEval d m) ((∑ _ : Fin r, B : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) := by
    refine (baseEval_injOn d m).mono ?_
    intro w hw k
    rw [Finset.mem_coe] at hw
    obtain ⟨f, hf, hsum_f⟩ := mem_sum_finset Finset.univ (fun _ ↦ B) hw
    have hf_le : ∀ i : Fin r, f i k ≤ 1 := fun i ↦
      hB_cube i (f i) (hf i (Finset.mem_univ i)) k
    calc
      w k = (∑ i : Fin r, f i) k := by rw [hsum_f]
      _ = ∑ i : Fin r, f i k := Finset.sum_apply _ _ _
      _ ≤ ∑ _ : Fin r, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ hf_le i
      _ = r := by simp
      _ < d := by omega
  have hcard_le : (∑ _ : Fin r, B).card ≤
      (r • A.image (fun x ↦ baseEval d m (toNat x))).card := by
    calc
      (∑ _ : Fin r, B).card
          = ((∑ _ : Fin r, B).image (baseEval d m)).card :=
            (Finset.card_image_of_injOn hsum_inj).symm
      _ ≤ (r • A.image (fun x ↦ baseEval d m (toNat x))).card :=
            Finset.card_le_card himage_sub
  exact hbkmp.trans (by exact_mod_cast hcard_le)

/-- Integer-shifted version of `Finset.card_nsmul_image_baseEval_ge`: for `2 ≤ d`,
`A ⊆ Fin m → Bool` with `#A ≥ α * 2^m` (`0 ≤ α`), and any integer shift `t : ℤ`,
`α ^ (log d / log 2) * d^m ≤ #((d - 1) • A.image (fun x ↦ (baseEval d m (toNat x) : ℤ) + t))`. -/
theorem card_nsmul_image_baseEval_int_ge (d m : ℕ) (hd : 2 ≤ d)
    (A : Finset (Fin m → Bool)) (α : ℝ) (hα : 0 ≤ α)
    (hcard : α * (2 : ℝ) ^ m ≤ (A.card : ℝ)) (t : ℤ) :
    α ^ (Real.log (d : ℝ) / Real.log 2) * (d : ℝ) ^ m ≤
      (((d - 1) • A.image fun x ↦
        (baseEval d m (fun i ↦ if x i then 1 else 0) : ℤ) + t).card : ℝ) := by
  let S : Finset ℕ := A.image fun x ↦ baseEval d m (fun i ↦ if x i then 1 else 0)
  have hS_img : A.image (fun x ↦ (baseEval d m (fun i ↦ if x i then 1 else 0) : ℤ) + t) =
      S.image (fun n : ℕ ↦ (n : ℤ) + t) := by
    ext z
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [hS_img]
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) + ((d - 1 : ℕ) : ℤ) * t) :=
    fun a b h ↦ Int.ofNat.inj (add_right_cancel h)
  have hcard_le : ((d - 1) • S).card ≤
      ((d - 1) • S.image fun n : ℕ ↦ (n : ℤ) + t).card := by
    calc
      ((d - 1) • S).card
          = (((d - 1) • S).image fun n : ℕ ↦ (n : ℤ) + ((d - 1 : ℕ) : ℤ) * t).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((d - 1) • S.image fun n : ℕ ↦ (n : ℤ) + t).card :=
            Finset.card_le_card (image_add_shift_subset_nsmul t (d - 1))
  exact (card_nsmul_image_baseEval_ge d m hd A α hα hcard).trans (by exact_mod_cast hcard_le)

end Finset
