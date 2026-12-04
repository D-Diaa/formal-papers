/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.PolynomialRank.CubeSelfCorrection

import Mathlib.FieldTheory.Finite.Basic

/-!
# Weighted-Degree Polynomial Characterization via Boolean Cubes

This module proves that any function `G' : (Fin M → ZMod p) → ZMod p` whose alternating sum
vanishes on every degree-bounded `(d_val + 1)`-cube (with positive coordinate degrees `d j ≥ 1`)
is represented by a reduced multivariate polynomial `P_G ∈ MvPolynomial (Fin M) (ZMod p)`
(`P_G.degreeOf j < p`) supported solely on monomials of weighted degree
`∑ j, α j * d j ≤ d_val`.

## Main results

* `PaperLib.Combinatorics.PolynomialRank.exists_weightedDeg_mvPolynomial_of_degCube_zero`: exact
  vanishing of alternating `(d_val + 1)`-cube sums on all `d`-degree-bounded cubes forces a
  reduced polynomial representation of weighted degree at most `d_val`.

## References

* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*, Proc. 49th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175,
  doi:10.1109/FOCS.2008.17.
* A. Bhowmick and S. Lovett, *Bias vs structure of polynomials in large fields, and applications
  in effective algebraic geometry and coding theory*, IEEE Trans. Inform. Theory 68(2) (2022),
  963–977, doi:10.1109/TIT.2021.3126259.

## Tags

weighted degree, Combinatorial Nullstellensatz, Boolean cube, ZMod
-/

public section

open Finset MvPolynomial

namespace PaperLib.Combinatorics.PolynomialRank

private lemma finsupp_sum_apply {ι σ M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → σ →₀ M) (x : σ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private noncomputable def lagrangePoly {p M : ℕ} [NeZero p] (G : (Fin M → ZMod p) → ZMod p) :
    MvPolynomial (Fin M) (ZMod p) :=
  ∑ a : Fin M → ZMod p, C (G a) * ∏ j : Fin M, (1 - (X j - C (a j)) ^ (p - 1))

private lemma eval_lagrangePoly {p M : ℕ} [Fact p.Prime] (G : (Fin M → ZMod p) → ZMod p)
    (x : Fin M → ZMod p) :
    eval x (lagrangePoly G) = G x := by
  classical
  simp only [lagrangePoly, map_sum, map_mul, eval_C, map_prod, map_sub, map_one, map_pow, eval_X]
  rw [Finset.sum_eq_single x]
  · have hprod : ∏ j : Fin M, ((1 : ZMod p) - (x j - x j) ^ (p - 1)) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      simp [zero_pow hp1]
    rw [hprod, mul_one]
  · intro a _ hax
    have hex : ∃ j : Fin M, x j ≠ a j := by
      by_contra h; push Not at h; exact hax (funext h).symm
    obtain ⟨j, hj⟩ := hex
    have h0 : (1 : ZMod p) - (x j - a j) ^ (p - 1) = 0 := by
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hj), sub_self]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma degreeOf_lagrangePoly_lt {p M : ℕ} [Fact p.Prime]
    (G : (Fin M → ZMod p) → ZMod p) (j : Fin M) :
    (lagrangePoly G).degreeOf j < p := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine (degreeOf_sum_le j Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by exact_mod_cast hp_pos : (⊥ : ℕ) < p)]
  intro a _
  refine (degreeOf_mul_le j _ _).trans_lt ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le j _ _).trans_lt ?_
  have hterm (k : Fin M) :
      (1 - (X k - C (a k)) ^ (p - 1) : MvPolynomial (Fin M) (ZMod p)).degreeOf j ≤
        if k = j then p - 1 else 0 := by
    refine (degreeOf_sub_le j _ _).trans (max_le (by simp) ?_)
    refine (degreeOf_pow_le j _ _).trans ?_
    have hlin : (X k - C (a k) : MvPolynomial (Fin M) (ZMod p)).degreeOf j ≤
        if k = j then 1 else 0 := by
      refine (degreeOf_sub_le j _ _).trans (max_le ?_ (by simp))
      rw [degreeOf_X]
      split_ifs with h1 h2 <;> simp_all
    calc (p - 1) * (X k - C (a k) : MvPolynomial (Fin M) (ZMod p)).degreeOf j
        ≤ (p - 1) * (if k = j then 1 else 0) := Nat.mul_le_mul_left _ hlin
      _ = if k = j then p - 1 else 0 := by split_ifs <;> simp
  calc ∑ k : Fin M, (1 - (X k - C (a k)) ^ (p - 1) : MvPolynomial (Fin M) (ZMod p)).degreeOf j
      ≤ ∑ k : Fin M, if k = j then p - 1 else 0 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = p - 1 := by simp
    _ < p := Nat.sub_lt hp_pos zero_lt_one

private lemma coeff_le_degreeOf {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : P.coeff m ≠ 0) (v : σ) :
    m v ≤ P.degreeOf v := by
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (mem_support_iff.mpr hm)

private lemma exists_weighted_partition {M K : ℕ} {d : Fin M → ℕ} {α : Fin M →₀ ℕ}
    (hK : K ≤ ∑ j : Fin M, α j * d j) :
    ∃ (k : Fin M → ℕ) (B : (j : Fin M) → Fin (k j) → Finset (Fin K)),
      (∀ j, k j ≤ α j) ∧
      (∀ j r, 1 ≤ #(B j r) ∧ #(B j r) ≤ d j) ∧
      (∀ I : Finset (Fin K), (∀ j r, B j r ⊆ I) ↔ I = Finset.univ) := by
  classical
  let Slots := Σ j : Fin M, Fin (α j) × Fin (d j)
  have hcard_slots : Fintype.card Slots = ∑ j : Fin M, α j * d j := by
    simp [Slots, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have hle : Fintype.card (Fin K) ≤ Fintype.card Slots := by
    rw [Fintype.card_fin, hcard_slots]; exact hK
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  let proj (i : Fin K) : Σ j : Fin M, Fin (α j) := ⟨(emb i).1, (emb i).2.1⟩
  let fiber (j : Fin M) (r : Fin (α j)) : Finset (Fin K) :=
    Finset.univ.filter fun i : Fin K ↦ proj i = ⟨j, r⟩
  have hfiber_le (j : Fin M) (r : Fin (α j)) : #(fiber j r) ≤ d j := by
    by_cases hd0 : d j = 0
    · have hemp : fiber j r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hp : (emb i).1 = j := congrArg Sigma.fst (Finset.mem_filter.mp hi).2
        have hlt : (emb i).2.2.1 < d j := hp ▸ (emb i).2.2.2
        omega
      simp [hemp]
    · have hdpos : 0 < d j := Nat.pos_of_ne_zero hd0
      have hcard_sub : #(fiber j r) ≤ Fintype.card (Fin (d j)) := by
        refine Finset.card_le_card_of_injOn
          (fun i ↦ if h : (emb i).1 = j then
            ⟨(emb i).2.2.1, h ▸ (emb i).2.2.2⟩ else ⟨0, hdpos⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_
        intro i₁ hi₁ i₂ hi₂ heq
        have hp₁ : proj i₁ = ⟨j, r⟩ := (Finset.mem_filter.mp hi₁).2
        have hp₂ : proj i₂ = ⟨j, r⟩ := (Finset.mem_filter.mp hi₂).2
        have hj₁ : (emb i₁).1 = j := congrArg Sigma.fst hp₁
        have hj₂ : (emb i₂).1 = j := congrArg Sigma.fst hp₂
        have heq_val : (emb i₁).2.2.1 = (emb i₂).2.2.1 := by
          have := congrArg Fin.val heq
          simpa [hj₁, hj₂] using this
        dsimp only [proj] at hp₁ hp₂
        apply emb.injective
        generalize h1 : emb i₁ = e₁ at hp₁ hj₁ heq_val ⊢
        generalize h2 : emb i₂ = e₂ at hp₂ hj₂ heq_val ⊢
        rcases e₁ with ⟨j₁, r₁, t₁⟩
        rcases e₂ with ⟨j₂, r₂, t₂⟩
        dsimp only at hp₁ hp₂ hj₁ hj₂ heq_val
        subst hj₁; subst hj₂
        have hr₁ : r₁ = r := eq_of_heq (Sigma.mk.inj_iff.mp hp₁).2
        have hr₂ : r₂ = r := eq_of_heq (Sigma.mk.inj_iff.mp hp₂).2
        subst hr₁; subst hr₂
        have ht : t₁ = t₂ := Fin.ext heq_val
        subst ht; rfl
      simpa [Fintype.card_fin] using hcard_sub
  let active (j : Fin M) : Finset (Fin (α j)) :=
    Finset.univ.filter fun r : Fin (α j) ↦ (fiber j r).Nonempty
  let k (j : Fin M) : ℕ := #(active j)
  let eqv (j : Fin M) : Fin (k j) ≃ active j := (active j).equivFin.symm
  let B (j : Fin M) (r : Fin (k j)) : Finset (Fin K) := fiber j (eqv j r).1
  refine ⟨k, B, fun j ↦ ?_, fun j r ↦ ?_, fun I ↦ ?_⟩
  · exact (Finset.card_le_univ (active j)).trans_eq (Fintype.card_fin (α j))
  · refine ⟨Finset.one_le_card.mpr (Finset.mem_filter.mp (eqv j r).2).2,
      hfiber_le j (eqv j r).1⟩
  · constructor
    · intro hsub
      ext i
      simp only [Finset.mem_univ, iff_true]
      let j := (proj i).1
      let r0 := (proj i).2
      have hi_mem : i ∈ fiber j r0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hr0_act : r0 ∈ active j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r0, ⟨i, hi_mem⟩⟩
      let idx : Fin (k j) := (eqv j).symm ⟨r0, hr0_act⟩
      have hB_eq : B j idx = fiber j r0 := by simp [B, idx]
      exact hsub j idx (hB_eq ▸ hi_mem)
    · intro hI j r; subst hI; exact Finset.subset_univ _

private lemma descFactorial_cast_ne_zero {p a : ℕ} [Fact p.Prime] (hap : a < p) :
    ∀ {k : ℕ}, k ≤ a → (a.descFactorial k : ZMod p) ≠ 0
  | 0, _ => by simp
  | k + 1, hka => by
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (descFactorial_cast_ne_zero hap (by omega))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle : p ≤ a - k := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma coeff_sum_X_pow_special {R : Type*} [CommRing R] {k a : ℕ}
    (hk : 1 ≤ k) (hka : k ≤ a) :
    ((∑ r : Fin k, (X r : MvPolynomial (Fin k) R)) ^ a).coeff
      (Finsupp.single ⟨0, hk⟩ (a - k) + ∑ r : Fin k, Finsupp.single r 1) =
    (a.descFactorial (k - 1) : R) := by
  classical
  have hexp : (∑ r : Fin k, (X r : MvPolynomial (Fin k) R)) ^ a =
      ∑ f : Fin a → Fin k, monomial (∑ i : Fin a, Finsupp.single (f i) 1) (1 : R) := by
    calc (∑ r : Fin k, (X r : MvPolynomial (Fin k) R)) ^ a
        = ∏ _i : Fin a, ∑ r : Fin k, (X r : MvPolynomial (Fin k) R) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ f : Fin a → Fin k, ∏ i : Fin a, (X (f i) : MvPolynomial (Fin k) R) :=
          Fintype.prod_sum _
      _ = ∑ f : Fin a → Fin k, monomial (∑ i : Fin a, Finsupp.single (f i) 1) (1 : R) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hprod : ∀ s : Finset (Fin a),
              ∏ i ∈ s, (X (f i) : MvPolynomial (Fin k) R) =
                monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : R) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp [monomial_zero']
            | insert i s hi ih =>
              rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X, monomial_mul_monomial,
                one_mul]
          exact hprod Finset.univ
  rw [hexp, coeff_sum]
  let target : Fin k →₀ ℕ :=
    Finsupp.single ⟨0, hk⟩ (a - k) + ∑ r : Fin k, Finsupp.single r 1
  simp_rw [coeff_monomial]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let shiftIdx (idx : Fin (k - 1)) : Fin k := ⟨idx.1 + 1, Nat.add_lt_of_lt_sub idx.2⟩
  have hfiber1 (f : Fin a → Fin k) (hf : ∑ i : Fin a, Finsupp.single (f i) 1 = target)
      (idx : Fin (k - 1)) :
      #{i : Fin a | f i = shiftIdx idx} = 1 := by
    have hval := congrArg (fun m : Fin k →₀ ℕ ↦ m (shiftIdx idx)) hf
    simp only [finsupp_sum_apply, Finsupp.single_apply, target,
      Finsupp.add_apply] at hval
    have h0ne : (⟨0, hk⟩ : Fin k) ≠ shiftIdx idx := by
      intro h; have h1 := congrArg Fin.val h; dsimp [shiftIdx] at h1; omega
    have hrhs : (if (⟨0, hk⟩ : Fin k) = shiftIdx idx then a - k else 0) +
        ∑ r : Fin k, (if r = shiftIdx idx then 1 else 0) = 1 := by simp [h0ne]
    rw [hrhs] at hval
    rw [Finset.card_filter]; exact hval
  have hcount :
      #{f : Fin a → Fin k | ∑ i : Fin a, Finsupp.single (f i) 1 = target} =
        Fintype.card (Fin (k - 1) ↪ Fin a) := by
    refine Finset.card_bij
      (fun f hf ↦
        ⟨fun idx : Fin (k - 1) ↦
            (Finset.card_eq_one.mp (hfiber1 f (Finset.mem_filter.mp hf).2 idx)).choose,
          fun idx₁ idx₂ hchoose ↦ by
            dsimp only at hchoose
            have hmem (idx : Fin (k - 1)) :
                f (Finset.card_eq_one.mp (hfiber1 f (Finset.mem_filter.mp hf).2 idx)).choose =
                  shiftIdx idx := by
              have hspec :=
                (Finset.card_eq_one.mp (hfiber1 f (Finset.mem_filter.mp hf).2 idx)).choose_spec
              have hmem' := (Finset.ext_iff.mp hspec _).mpr (Finset.mem_singleton_self _)
              exact (Finset.mem_filter.mp hmem').2
            have heq_f : shiftIdx idx₁ = shiftIdx idx₂ := by
              rw [← hmem idx₁, ← hmem idx₂, hchoose]
            exact Fin.ext (by have h1 := congrArg Fin.val heq_f; dsimp [shiftIdx] at h1; omega)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ hemb ↦ by
        funext i
        have hmem_pos (f : Fin a → Fin k) (hf : ∑ i : Fin a, Finsupp.single (f i) 1 = target)
            (idx : Fin (k - 1)) (x : Fin a) :
            f x = shiftIdx idx ↔
              x = (Finset.card_eq_one.mp (hfiber1 f hf idx)).choose := by
          have hspec := (Finset.card_eq_one.mp (hfiber1 f hf idx)).choose_spec
          constructor
          · intro hfx
            have hmem' : x ∈ Finset.univ.filter (fun i : Fin a ↦ f i = shiftIdx idx) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩
            rw [hspec, Finset.mem_singleton] at hmem'; exact hmem'
          · intro hx
            subst hx
            have hmem' := (Finset.ext_iff.mp hspec _).mpr (Finset.mem_singleton_self _)
            exact (Finset.mem_filter.mp hmem').2
        by_cases h1 : (f₁ i).1 = 0
        · by_cases h2 : (f₂ i).1 = 0
          · exact Fin.ext (h1.trans h2.symm)
          · let idx : Fin (k - 1) := ⟨(f₂ i).1 - 1, by omega⟩
            have hf2i : f₂ i = shiftIdx idx := Fin.ext (by dsimp [idx, shiftIdx]; omega)
            have hi2 := (hmem_pos f₂ (Finset.mem_filter.mp hf₂).2 idx i).mp hf2i
            have hcho : _ = _ := congrArg (fun e : Fin (k - 1) ↪ Fin a ↦ e idx) hemb
            have hi1 :=
              (hmem_pos f₁ (Finset.mem_filter.mp hf₁).2 idx i).mpr (hi2.trans hcho.symm)
            have hval := congrArg Fin.val hi1
            dsimp [shiftIdx] at hval
            omega
        · let idx : Fin (k - 1) := ⟨(f₁ i).1 - 1, by omega⟩
          have hf1i : f₁ i = shiftIdx idx := Fin.ext (by dsimp [idx, shiftIdx]; omega)
          have hi1 := (hmem_pos f₁ (Finset.mem_filter.mp hf₁).2 idx i).mp hf1i
          have hcho : _ = _ := congrArg (fun e : Fin (k - 1) ↪ Fin a ↦ e idx) hemb
          have hf2i := (hmem_pos f₂ (Finset.mem_filter.mp hf₂).2 idx i).mpr (hi1.trans hcho)
          exact hf1i.trans hf2i.symm)
      (fun e _ ↦ by
        let f : Fin a → Fin k := fun i ↦
          if h : ∃ idx : Fin (k - 1), e idx = i then shiftIdx h.choose else ⟨0, hk⟩
        have hf_e (idx : Fin (k - 1)) : f (e idx) = shiftIdx idx := by
          have hex : ∃ idx' : Fin (k - 1), e idx' = e idx := ⟨idx, rfl⟩
          have hch : hex.choose = idx := e.injective hex.choose_spec
          simp only [f, hex, ↓reduceDIte, hch]
        have hf_eq (idx : Fin (k - 1)) (i : Fin a) :
            f i = shiftIdx idx ↔ i = e idx := by
          constructor
          · intro hfi
            by_cases hex : ∃ idx' : Fin (k - 1), e idx' = i
            · simp only [f, hex, ↓reduceDIte] at hfi
              have hval : hex.choose = idx :=
                Fin.ext (by have h1 := congrArg Fin.val hfi; dsimp [shiftIdx] at h1; omega)
              exact (hval ▸ hex.choose_spec).symm
            · simp only [f, hex, ↓reduceDIte] at hfi
              have h1 := congrArg Fin.val hfi; dsimp [shiftIdx] at h1; omega
          · intro hi; subst hi; exact hf_e idx
        have hf_mem : f ∈ Finset.univ.filter
            (fun f : Fin a → Fin k ↦ ∑ i : Fin a, Finsupp.single (f i) 1 = target) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext r
          simp only [finsupp_sum_apply, Finsupp.single_apply, target,
            Finsupp.add_apply]
          by_cases hr : r.1 = 0
          · have hr0 : r = ⟨0, hk⟩ := Fin.ext hr
            subst hr0
            have h0 : ∑ i : Fin a, (if f i = ⟨0, hk⟩ then 1 else 0) = a - k + 1 := by
              have hcomp :
                  #{i : Fin a | f i = ⟨0, hk⟩} + #{i : Fin a | f i ≠ ⟨0, hk⟩} = a := by
                rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
                have h1 : ∀ i : Fin a,
                    (if f i = ⟨0, hk⟩ then 1 else 0) +
                      (if f i ≠ ⟨0, hk⟩ then 1 else 0) = 1 :=
                  fun i ↦ by by_cases h : f i = ⟨0, hk⟩ <;> simp [h]
                simp_rw [h1]
                simp
              have hne_card : #{i : Fin a | f i ≠ ⟨0, hk⟩} = k - 1 := by
                have hset : Finset.univ.filter (fun i : Fin a ↦ f i ≠ ⟨0, hk⟩) =
                    Finset.univ.image e := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                  constructor
                  · intro hne
                    by_cases hex : ∃ idx : Fin (k - 1), e idx = i
                    · exact hex
                    · exfalso; apply hne; simp [f, hex]
                  · rintro ⟨idx, rfl⟩
                    rw [hf_e idx]
                    intro h; have h1 := congrArg Fin.val h; dsimp [shiftIdx] at h1; omega
                rw [hset, Finset.card_image_of_injective _ e.injective, Finset.card_univ,
                  Fintype.card_fin]
              rw [← Finset.card_filter]; omega
            have hrhs :
                (a - k) + ∑ x : Fin k, (if x = ⟨0, hk⟩ then 1 else 0) = a - k + 1 := by
              simp
            simpa [hrhs] using h0
          · let idx : Fin (k - 1) := ⟨r.1 - 1, by omega⟩
            have hr_eq : r = shiftIdx idx := Fin.ext (by dsimp [idx, shiftIdx]; omega)
            have h0ne : (⟨0, hk⟩ : Fin k) ≠ r := fun h ↦ hr (congrArg Fin.val h).symm
            have hsum1 : ∑ i : Fin a, (if f i = r then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single (e idx)]
              · simp [hr_eq, hf_e idx]
              · intro i _ hi
                have hne : f i ≠ r := fun h ↦ hi ((hf_eq idx i).mp (hr_eq ▸ h))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [h0ne, hsum1]
        refine ⟨f, hf_mem, ?_⟩
        ext idx
        have hspec :=
          (Finset.card_eq_one.mp (hfiber1 f (Finset.mem_filter.mp hf_mem).2 idx)).choose_spec
        have hmem' : e idx ∈ Finset.univ.filter (fun i : Fin a ↦ f i = shiftIdx idx) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_e idx⟩
        rw [hspec, Finset.mem_singleton] at hmem'
        exact congrArg Fin.val hmem'.symm)
  rw [hcount, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Block-product coefficient extraction for polynomials in disjoint blocks `Σ j, τ j`. -/
private lemma coeff_prod_disjoint_blocks {R : Type*} [CommRing R] {M : ℕ} {τ : Fin M → Type*}
    (P : (j : Fin M) → MvPolynomial (Σ j : Fin M, τ j) R)
    (hP : ∀ j u, u ∈ (P j).support → ∀ v ∈ u.support, v.1 = j)
    (m : (j : Fin M) → (Σ j : Fin M, τ j) →₀ ℕ)
    (hm : ∀ j v, v ∈ (m j).support → v.1 = j) :
    (∏ j : Fin M, P j).coeff (∑ j : Fin M, m j) = ∏ j : Fin M, (P j).coeff (m j) := by
  classical
  have hprod_supp : ∀ (s : Finset (Fin M)) (u : (Σ j : Fin M, τ j) →₀ ℕ),
      u ∈ (∏ j ∈ s, P j).support → ∀ v ∈ u.support, v.1 ∈ s := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      rw [Finset.prod_empty, mem_support_iff, coeff_one] at hu
      have hu0 : u = 0 := by
        by_contra hne
        exact hu (by simp [Ne.symm hne])
      subst hu0; simp
    | insert a s ha ih =>
      intro u hu
      rw [Finset.prod_insert ha, mem_support_iff, coeff_mul] at hu
      have hex : ∃ x ∈ (P a).support ×ˢ (∏ j ∈ s, P j).support, x.1 + x.2 = u := by
        by_contra h; push Not at h; apply hu
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_cases h1 : x.1 ∈ (P a).support
        · have h2 : x.2 ∉ (∏ j ∈ s, P j).support := fun h2 ↦
            h x (Finset.mem_product.mpr ⟨h1, h2⟩) (Finset.mem_antidiagonal.mp hx)
          simp [notMem_support_iff.mp h2]
        · simp [notMem_support_iff.mp h1]
      obtain ⟨⟨u₁, u₂⟩, hmem, rfl⟩ := hex
      rw [Finset.mem_product] at hmem
      intro v hv
      have hv' := Finsupp.support_add hv
      rw [Finset.mem_union] at hv'
      rcases hv' with h | h
      · rw [hP a u₁ hmem.1 v h]; exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (ih u₂ hmem.2 v h)
  have hfinset : ∀ s : Finset (Fin M),
      (∏ j ∈ s, P j).coeff (∑ j ∈ s, m j) = ∏ j ∈ s, (P j).coeff (m j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, coeff_mul]
      rw [Finset.sum_eq_single (m a, ∑ j ∈ s, m j)]
      · rw [ih]
      · intro x hx hne
        by_cases h1 : x.1 ∈ (P a).support
        · by_cases h2 : x.2 ∈ (∏ j ∈ s, P j).support
          · exfalso
            have hsum_eq : x.1 + x.2 = m a + ∑ j ∈ s, m j := Finset.mem_antidiagonal.mp hx
            have hx1_eq : x.1 = m a := by
              ext v
              have hv := congrArg (fun u : (Σ j : Fin M, τ j) →₀ ℕ ↦ u v) hsum_eq
              simp only [Finsupp.add_apply, finsupp_sum_apply] at hv
              by_cases hva : v.1 = a
              · have hx20 : x.2 v = 0 := by
                  by_contra h0
                  exact ha (hva ▸ hprod_supp s x.2 h2 v (Finsupp.mem_support_iff.mpr h0))
                have hms0 : ∑ j ∈ s, m j v = 0 := by
                  refine Finset.sum_eq_zero fun j hj ↦ ?_
                  by_contra h0
                  exact ha (hva ▸ hm j v (Finsupp.mem_support_iff.mpr h0) ▸ hj)
                omega
              · have hx10 : x.1 v = 0 := by
                  by_contra h0; exact hva (hP a x.1 h1 v (Finsupp.mem_support_iff.mpr h0))
                have hma0 : m a v = 0 := by
                  by_contra h0; exact hva (hm a v (Finsupp.mem_support_iff.mpr h0))
                omega
            have hx2_eq : x.2 = ∑ j ∈ s, m j := add_left_cancel (hx1_eq ▸ hsum_eq)
            exact hne (Prod.ext hx1_eq hx2_eq)
          · simp [notMem_support_iff.mp h2]
        · simp [notMem_support_iff.mp h1]
      · intro h
        rw [Finset.mem_antidiagonal] at h
        exact absurd rfl h
  exact hfinset Finset.univ

private lemma finsupp_degree_add {σ : Type*} (u₁ u₂ : σ →₀ ℕ) :
    (u₁ + u₂).degree = u₁.degree + u₂.degree := by
  change (u₁ + u₂).sum (fun _ n ↦ n) = u₁.sum (fun _ n ↦ n) + u₂.sum (fun _ n ↦ n)
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Exact vanishing of alternating `(d_val + 1)`-cube sums on all degree-`d` cubes forces `G'`
to be represented by a reduced multivariate polynomial `P_G` (individual degrees `< p`) whose
support lies in weighted degree `≤ d_val`. -/
theorem exists_weightedDeg_mvPolynomial_of_degCube_zero {p M d_val : ℕ} [Fact p.Prime]
    {d : Fin M → ℕ}
    (G' : (Fin M → ZMod p) → ZMod p)
    (hG' : ∀ y : Finset (Fin (d_val + 1)) → Fin M → ZMod p, IsDegCube d y →
      ∑ I : Finset (Fin (d_val + 1)), (-1 : ZMod p) ^ #I * G' (y I) = 0) :
    ∃ P_G : MvPolynomial (Fin M) (ZMod p),
      (∀ a, eval a P_G = G' a) ∧
      (∀ j, P_G.degreeOf j < p) ∧
      (∀ α ∈ P_G.support, ∑ j : Fin M, α j * d j ≤ d_val) := by
  classical
  refine ⟨lagrangePoly G', eval_lagrangePoly G', degreeOf_lagrangePoly_lt G', ?_⟩
  intro α hα
  by_contra hgt
  push Not at hgt
  have hα_lt (j : Fin M) : α j < p :=
    (coeff_le_degreeOf (mem_support_iff.mp hα) j).trans_lt (degreeOf_lagrangePoly_lt G' j)
  obtain ⟨k, B, hk_le, hB_card, hB_cover⟩ := exists_weighted_partition hgt
  let ι := Σ j : Fin M, Fin (max 1 (k j))
  let yPoly (I : Finset (Fin (d_val + 1))) (j : Fin M) : MvPolynomial ι (ZMod p) :=
    if hk : k j = 0 then X ⟨j, ⟨0, by omega⟩⟩
    else ∑ r : Fin (k j), if B j r ⊆ I then X ⟨j, ⟨r.1, by omega⟩⟩ else 0
  let F : MvPolynomial ι (ZMod p) :=
    ∑ I : Finset (Fin (d_val + 1)), C ((-1 : ZMod p) ^ #I) * aeval (yPoly I) (lagrangePoly G')
  -- Step 1: F vanishes on all of ι → ZMod p.
  have hF_van : VanishesOnPi (Finset.univ : Finset (ZMod p)) F := by
    intro t _
    have hev : eval t F =
        ∑ I : Finset (Fin (d_val + 1)),
          (-1 : ZMod p) ^ #I * G' (fun j ↦ eval t (yPoly I j)) := by
      simp only [F, map_sum, map_mul, eval_C]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      congr 1
      rw [← aeval_eq_eval, comp_aeval_apply]
      simp only [aeval_eq_eval, eval_lagrangePoly]
    rw [hev]
    refine hG' (fun I j ↦ eval t (yPoly I j)) ?_
    let c : DegCubeCoeff p M (d_val + 1) d := fun j J ↦
      if hk : k j = 0 then
        if J.1 = ∅ then t ⟨j, ⟨0, by omega⟩⟩ else 0
      else
        ∑ r : Fin (k j), if B j r = J.1 then t ⟨j, ⟨r.1, by omega⟩⟩ else 0
    have hcube : (fun I j ↦ eval t (yPoly I j)) = cubeOfCoeff c := by
      funext I j
      rw [cubeOfCoeff_apply]
      simp only [yPoly, c]
      by_cases hk : k j = 0
      · simp only [hk, ↓reduceDIte, eval_X]
        rw [Finset.sum_eq_single
          (⟨∅, by simp⟩ : { J : Finset (Fin (d_val + 1)) // #J ≤ d j })]
        · simp
        · intro J _ hJ
          have hne : J.1 ≠ ∅ := fun h ↦ hJ (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk, ↓reduceDIte, map_sum]
        have hlhs :
            (∑ r : Fin (k j), eval t (if B j r ⊆ I then
              (X ⟨j, ⟨r.1, by omega⟩⟩ : MvPolynomial ι (ZMod p)) else 0)) =
            ∑ r : Fin (k j), if B j r ⊆ I then t ⟨j, ⟨r.1, by omega⟩⟩ else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
        rw [hlhs]
        have hrhs :
            (∑ J : { J : Finset (Fin (d_val + 1)) // #J ≤ d j },
              if J.1 ⊆ I then ∑ r : Fin (k j),
                if B j r = J.1 then t ⟨j, ⟨r.1, by omega⟩⟩ else 0
              else 0) =
            ∑ r : Fin (k j),
              ∑ J : { J : Finset (Fin (d_val + 1)) // #J ≤ d j },
                if J.1 ⊆ I ∧ B j r = J.1 then t ⟨j, ⟨r.1, by omega⟩⟩ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ ↦ by by_cases hJI : J.1 ⊆ I <;> simp [hJI]
        rw [hrhs]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single (⟨B j r, (hB_card j r).2⟩ :
            { J : Finset (Fin (d_val + 1)) // #J ≤ d j })]
        · simp
        · intro J _ hJ
          have hne : B j r ≠ J.1 := fun h ↦ hJ (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcube]
    exact isDegCube_cubeOfCoeff c
  -- Step 2: F.degreeOf v < p for every variable v : ι.
  have hF_deg (v : ι) : F.degreeOf v < #(Finset.univ : Finset (ZMod p)) := by
    rw [Finset.card_univ, ZMod.card]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    refine (degreeOf_sum_le v Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact_mod_cast hp_pos : (⊥ : ℕ) < p)]
    intro I _
    refine (degreeOf_mul_le v _ _).trans_lt ?_
    rw [degreeOf_C, zero_add, (lagrangePoly G').as_sum, map_sum]
    refine (degreeOf_sum_le v _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact_mod_cast hp_pos : (⊥ : ℕ) < p)]
    intro β hβ
    rw [aeval_monomial, algebraMap_eq]
    refine (degreeOf_mul_le v _ _).trans_lt ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    refine (degreeOf_prod_le v _ _).trans_lt ?_
    have hy_deg (j : Fin M) : (yPoly I j).degreeOf v ≤ if j = v.1 then 1 else 0 := by
      by_cases hk : k j = 0
      · simp only [yPoly, hk, ↓reduceDIte, degreeOf_X]
        by_cases hj : j = v.1
        · simp only [hj, ↓reduceIte]; split_ifs <;> omega
        · have hne : (⟨j, ⟨0, by omega⟩⟩ : ι) ≠ v := fun h ↦ hj (congrArg Sigma.fst h)
          simp [hj, Ne.symm hne]
      · simp only [yPoly, hk, ↓reduceDIte]
        refine (degreeOf_sum_le v Finset.univ _).trans (Finset.sup_le fun r _ ↦ ?_)
        by_cases hsub : B j r ⊆ I
        · simp only [hsub, ↓reduceIte, degreeOf_X]
          by_cases hj : j = v.1
          · simp only [hj, ↓reduceIte]; split_ifs <;> omega
          · have hne : (⟨j, ⟨r.1, by omega⟩⟩ : ι) ≠ v :=
              fun h ↦ hj (congrArg Sigma.fst h)
            simp [hj, Ne.symm hne]
        · simp [hsub]
    have hβ_lt : β v.1 < p :=
      (coeff_le_degreeOf (mem_support_iff.mp hβ) v.1).trans_lt (degreeOf_lagrangePoly_lt G' v.1)
    calc ∑ j ∈ β.support, ((yPoly I j) ^ β j).degreeOf v
        ≤ ∑ j ∈ β.support, β j * (yPoly I j).degreeOf v :=
          Finset.sum_le_sum fun j _ ↦ degreeOf_pow_le v _ _
      _ ≤ ∑ j ∈ β.support, β j * (if j = v.1 then 1 else 0) :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hy_deg j)
      _ ≤ ∑ j : Fin M, β j * (if j = v.1 then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = β v.1 := by simp
      _ < p := hβ_lt
  -- Step 3: F = 0 by Combinatorial Nullstellensatz.
  have hF_zero : F = 0 := eq_zero_of_vanishesOnPi_finset hF_deg hF_van
  -- Step 4: Extract the coefficient of the target monomial m_α in F.
  let m_j (j : Fin M) : ι →₀ ℕ :=
    if hk : k j = 0 then Finsupp.single ⟨j, ⟨0, by omega⟩⟩ (α j)
    else Finsupp.single ⟨j, ⟨0, by omega⟩⟩ (α j - k j) +
      ∑ r : Fin (k j), Finsupp.single ⟨j, ⟨r.1, by omega⟩⟩ 1
  let m_α : ι →₀ ℕ := ∑ j : Fin M, m_j j
  have hm_supp (j : Fin M) (v : ι) (hv : v ∈ (m_j j).support) : v.1 = j := by
    simp only [m_j] at hv
    split_ifs at hv with hk
    · have hsub := Finsupp.support_single_subset hv
      rw [Finset.mem_singleton] at hsub; rw [hsub]
    · have hsub := Finsupp.support_add hv
      rw [Finset.mem_union] at hsub
      rcases hsub with h | h
      · have hs := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at hs; rw [hs]
      · have hne0 : (∑ r : Fin (k j),
            Finsupp.single (⟨j, ⟨r.1, by omega⟩⟩ : ι) 1) v ≠ 0 :=
          Finsupp.mem_support_iff.mp h
        simp only [finsupp_sum_apply, Finsupp.single_apply] at hne0
        have hex : ∃ r : Fin (k j), (⟨j, ⟨r.1, by omega⟩⟩ : ι) = v := by
          by_contra hall; push Not at hall
          exact hne0 (Finset.sum_eq_zero fun r _ ↦ by simp [hall r])
        obtain ⟨r, hr⟩ := hex
        rw [← hr]
  have hsupp_y (I : Finset (Fin (d_val + 1))) (j : Fin M) (e : ℕ) (u : ι →₀ ℕ)
      (hu : u ∈ ((yPoly I j) ^ e).support) :
      (∀ v ∈ u.support, v.1 = j) ∧ u.degree = e := by
    induction e generalizing u with
    | zero =>
      rw [pow_zero, mem_support_iff, coeff_one] at hu
      have hu0 : u = 0 := by
        by_contra hne
        exact hu (by simp [Ne.symm hne])
      subst hu0; simp
    | succ n ih =>
      rw [pow_succ, mem_support_iff, coeff_mul] at hu
      have hex : ∃ x ∈ ((yPoly I j) ^ n).support ×ˢ (yPoly I j).support, x.1 + x.2 = u := by
        by_contra h; push Not at h; apply hu
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_cases h1 : x.1 ∈ ((yPoly I j) ^ n).support
        · have h2 : x.2 ∉ (yPoly I j).support := fun h2 ↦
            h x (Finset.mem_product.mpr ⟨h1, h2⟩) (Finset.mem_antidiagonal.mp hx)
          simp [notMem_support_iff.mp h2]
        · simp [notMem_support_iff.mp h1]
      obtain ⟨⟨u₁, u₂⟩, hmem, rfl⟩ := hex
      rw [Finset.mem_product] at hmem
      obtain ⟨h1v, h1d⟩ := ih u₁ hmem.1
      have h2 : (∀ v ∈ u₂.support, v.1 = j) ∧ u₂.degree = 1 := by
        have hu2 := hmem.2
        simp only [yPoly] at hu2
        split_ifs at hu2 with hk
        · have hsingle : u₂ = Finsupp.single ⟨j, ⟨0, by omega⟩⟩ 1 := by
            rw [mem_support_iff, coeff_X] at hu2
            by_contra hne; exact hu2 (by simp [Ne.symm hne])
          subst hsingle
          refine ⟨fun v hv ↦ ?_, by simp⟩
          have hsub := Finsupp.support_single_subset hv
          rw [Finset.mem_singleton] at hsub; rw [hsub]
        · rw [mem_support_iff, coeff_sum] at hu2
          have hex2 : ∃ r : Fin (k j),
              (if B j r ⊆ I then (X ⟨j, ⟨r.1, by omega⟩⟩ : MvPolynomial ι (ZMod p))
                else 0).coeff u₂ ≠ 0 := by
            by_contra h; push Not at h
            exact hu2 (Finset.sum_eq_zero fun r _ ↦ h r)
          obtain ⟨r, hr⟩ := hex2
          split_ifs at hr with hsubI
          · have hsingle : u₂ = Finsupp.single ⟨j, ⟨r.1, by omega⟩⟩ 1 := by
              rw [coeff_X] at hr
              by_contra hne; exact hr (by simp [Ne.symm hne])
            subst hsingle
            refine ⟨fun v hv ↦ ?_, by simp⟩
            have hsub := Finsupp.support_single_subset hv
            rw [Finset.mem_singleton] at hsub; rw [hsub]
          · simp at hr
      refine ⟨fun v hv ↦ ?_, by rw [finsupp_degree_add, h1d, h2.2]⟩
      have hv' := Finsupp.support_add hv
      rw [Finset.mem_union] at hv'
      rcases hv' with h | h
      · exact h1v v h
      · exact h2.1 v h
  have hdeg_mj (j : Fin M) : (m_j j).degree = α j := by
    simp only [m_j]
    split_ifs with hk
    · simp
    · rw [finsupp_degree_add, Finsupp.degree_single]
      have hsum_deg : (∑ r : Fin (k j),
          Finsupp.single (⟨j, ⟨r.1, by omega⟩⟩ : ι) 1).degree = k j := by
        have haux : ∀ s : Finset (Fin (k j)),
            (∑ r ∈ s,
              Finsupp.single (⟨j, ⟨r.1, by omega⟩⟩ : ι) 1).degree = #s := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert r s hr ih =>
            rw [Finset.sum_insert hr, finsupp_degree_add, Finsupp.degree_single, ih,
              Finset.card_insert_of_notMem hr]; omega
        simp [haux Finset.univ, Fintype.card_fin]
      rw [hsum_deg]
      have hle := hk_le j
      omega
  have hcoeff_prod (I : Finset (Fin (d_val + 1))) (β : Fin M →₀ ℕ) :
      (∏ j : Fin M, (yPoly I j) ^ (β j)).coeff m_α =
        if β = α then
          if ∀ j r, B j r ⊆ I then
            ∏ j : Fin M, if 1 ≤ k j then ((α j).descFactorial (k j - 1) : ZMod p) else 1
          else 0
        else 0 := by
    rw [show m_α = ∑ j : Fin M, m_j j from rfl,
      coeff_prod_disjoint_blocks (fun j ↦ (yPoly I j) ^ (β j))
        (fun j u hu ↦ (hsupp_y I j (β j) u hu).1) m_j hm_supp]
    by_cases hβα : β = α
    · subst hβα
      simp only [↓reduceIte]
      by_cases hall : ∀ j r, B j r ⊆ I
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hk : k j = 0
        · simp only [yPoly, hk, ↓reduceDIte, m_j]
          rw [X_pow_eq_monomial, coeff_monomial]
          simp
        · have hk1 : 1 ≤ k j := by omega
          simp only [hk1, ↓reduceIte, yPoly, hk, ↓reduceDIte, m_j]
          have hsum_I :
              (∑ r : Fin (k j), if B j r ⊆ I then
                (X ⟨j, ⟨r.1, by omega⟩⟩ : MvPolynomial ι (ZMod p)) else 0) =
              ∑ r : Fin (k j), X ⟨j, ⟨r.1, by omega⟩⟩ :=
            Finset.sum_congr rfl fun r _ ↦ by simp [hall j r]
          rw [hsum_I]
          let emb_j : Fin (k j) → ι := fun r ↦ ⟨j, ⟨r.1, by omega⟩⟩
          have hemb_inj : Function.Injective emb_j := fun r₁ r₂ h ↦ by
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            exact Fin.ext (by simpa using congrArg Fin.val h2)
          let P0 : MvPolynomial (Fin (k j)) (ZMod p) :=
            (∑ r : Fin (k j), (X r : MvPolynomial (Fin (k j)) (ZMod p))) ^ (β j)
          have hren : (∑ r : Fin (k j), (X (emb_j r) : MvPolynomial ι (ZMod p))) ^ (β j) =
              rename emb_j P0 := by simp [P0, map_pow, map_sum, rename_X]
          have hmap_sum : ∀ (s : Finset (Fin (k j))),
              Finsupp.mapDomain emb_j (∑ r ∈ s, Finsupp.single r (1 : ℕ)) =
                ∑ r ∈ s, Finsupp.single (emb_j r) 1 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add,
                Finsupp.mapDomain_single, ih]
          have htarget :
              Finsupp.single (emb_j ⟨0, hk1⟩) (β j - k j) +
                ∑ r : Fin (k j), Finsupp.single (emb_j r) 1 =
              Finsupp.mapDomain emb_j
                (Finsupp.single ⟨0, hk1⟩ (β j - k j) +
                  ∑ r : Fin (k j), Finsupp.single r 1) := by
            rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hmap_sum]
          change ((∑ r : Fin (k j), X (emb_j r)) ^ (β j)).coeff
            (Finsupp.single (emb_j ⟨0, hk1⟩) (β j - k j) +
              ∑ r : Fin (k j), Finsupp.single (emb_j r) 1) = _
          rw [hren, htarget, coeff_rename_mapDomain _ hemb_inj]
          exact coeff_sum_X_pow_special hk1 (hk_le j)
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨j₀, r₀, hr₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hk0 : k j₀ ≠ 0 := by have := r₀.2; omega
        by_contra hne
        let v₀ : ι := ⟨j₀, ⟨r₀.1, by omega⟩⟩
        have hpos_m : 0 < m_j j₀ v₀ := by
          simp only [m_j, hk0, ↓reduceDIte, Finsupp.add_apply, finsupp_sum_apply,
            Finsupp.single_apply]
          have hle : 1 ≤ ∑ r : Fin (k j₀),
              if (⟨j₀, ⟨r.1, by omega⟩⟩ : ι) = v₀ then 1 else 0 := by
            calc 1 = (if (⟨j₀, ⟨r₀.1, by omega⟩⟩ : ι) = v₀ then 1 else 0) := by
                  simp [v₀]
              _ ≤ ∑ r : Fin (k j₀),
                    if (⟨j₀, ⟨r.1, by omega⟩⟩ : ι) = v₀ then 1 else 0 :=
                  Finset.single_le_sum (f := fun r : Fin (k j₀) ↦
                    if (⟨j₀, ⟨r.1, by omega⟩⟩ : ι) = v₀ then 1 else 0)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
          omega
        have hdeg0 : ((yPoly I j₀) ^ (β j₀)).degreeOf v₀ = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
          have hy0 : (yPoly I j₀).degreeOf v₀ = 0 := by
            simp only [yPoly, hk0, ↓reduceDIte]
            refine Nat.eq_zero_of_le_zero
              ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ ↦ ?_))
            by_cases hr : B j₀ r ⊆ I
            · simp only [hr, ↓reduceIte, degreeOf_X]
              have hne_r : (⟨j₀, ⟨r.1, by omega⟩⟩ : ι) ≠ v₀ := by
                intro h
                have hr_eq : r = r₀ := by
                  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
                  exact Fin.ext (by simpa [v₀] using congrArg Fin.val h2)
                exact hr₀ (hr_eq ▸ hr)
              simp [Ne.symm hne_r]
            · simp [hr]
          simp [hy0]
        have hle := coeff_le_degreeOf hne v₀
        omega
    · simp only [hβα, ↓reduceIte]
      have hex : ∃ j : Fin M, β j ≠ α j := by
        by_contra h; push Not at h; exact hβα (Finsupp.ext h)
      obtain ⟨j₀, hj₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      by_contra hne
      have hd_eq := (hsupp_y I j₀ (β j₀) (m_j j₀) (mem_support_iff.mpr hne)).2
      rw [hdeg_mj j₀] at hd_eq
      exact hj₀ hd_eq.symm
  have hF_coeff :
      F.coeff m_α =
        (-1 : ZMod p) ^ (d_val + 1) * (lagrangePoly G').coeff α *
          ∏ j : Fin M, if 1 ≤ k j then ((α j).descFactorial (k j - 1) : ZMod p) else 1 := by
    have hcoeff_aeval (I : Finset (Fin (d_val + 1))) :
        (aeval (yPoly I) (lagrangePoly G')).coeff m_α =
          if ∀ j r, B j r ⊆ I then
            (lagrangePoly G').coeff α *
              ∏ j : Fin M, if 1 ≤ k j then ((α j).descFactorial (k j - 1) : ZMod p) else 1
          else 0 := by
      conv_lhs => rw [(lagrangePoly G').as_sum]
      rw [map_sum (aeval (yPoly I)), coeff_sum]
      have hterm (β : Fin M →₀ ℕ) :
          (aeval (yPoly I) (monomial β ((lagrangePoly G').coeff β))).coeff m_α =
            if β = α then
              if ∀ j r, B j r ⊆ I then
                (lagrangePoly G').coeff α *
                  ∏ j : Fin M, if 1 ≤ k j then ((α j).descFactorial (k j - 1) : ZMod p) else 1
              else 0
            else 0 := by
        rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
        have hprod_eq :
            (β.prod fun j e ↦ yPoly I j ^ e) = ∏ j : Fin M, yPoly I j ^ (β j) := by
          rw [Finsupp.prod]
          exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
            rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        rw [hprod_eq, hcoeff_prod I β]
        split_ifs with h1 h2
        · subst h1; rfl
        · simp
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' (lagrangePoly G').support α]
      simp [hα]
    have hF_c : F.coeff m_α =
        ∑ I : Finset (Fin (d_val + 1)),
          (-1 : ZMod p) ^ #I * (aeval (yPoly I) (lagrangePoly G')).coeff m_α := by
      simp only [F, coeff_sum, coeff_C_mul]
    rw [hF_c]
    simp_rw [hcoeff_aeval, hB_cover]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [Fintype.card_fin, mul_assoc]
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hF_zero] at hF_coeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hF_coeff
  have hsign_ne : (-1 : ZMod p) ^ (d_val + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hprod_ne :
      (∏ j : Fin M,
        if 1 ≤ k j then ((α j).descFactorial (k j - 1) : ZMod p) else 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    split_ifs with hk
    · exact descFactorial_cast_ne_zero (hα_lt j) (by have := hk_le j; omega)
    · exact one_ne_zero
  have hcoeff_ne : (lagrangePoly G').coeff α ≠ 0 := mem_support_iff.mp hα
  exact mul_ne_zero (mul_ne_zero hsign_ne hcoeff_ne) hprod_ne hF_coeff.symm

end PaperLib.Combinatorics.PolynomialRank
