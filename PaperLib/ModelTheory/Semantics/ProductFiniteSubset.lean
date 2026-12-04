/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.ModelTheory.UniversalAlgebra.Product

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Feferman–Vaught Finite-Subset Preservation for Direct Products

This module strengthens the Feferman–Vaught determining-sequence analysis to a
cardinality-truncated form (`PaperLib.FirstOrder.Language.BoundedFormula.exists_fvCardDetermining`)
and derives **Feferman–Vaught Theorem 6.6** on finite-subset stability for direct products over an
arbitrary first-order language `L` (without assuming `[∀ i, Nonempty (M i)]`), proved
unconditionally under standard Lean axioms inside `namespace PaperLib.FirstOrder.Language`:

1. **Cardinality-truncated Feferman–Vaught determination**: for every bounded `L`-formula
   `φ : L.BoundedFormula α k`, there exist a finite length `m : ℕ`, a cutoff `K ≥ 1`, and
   determining formulas `θ : Fin m → L.BoundedFormula α k` such that satisfaction of `φ` in
   `∀ i : ι, M i` depends only on the truncated cardinalities
   `min (ENat.card {i | ∀ j, (θ j).Realize v_i xs_i ↔ s j = true}) K : ℕ∞` across Boolean truth
   patterns `s : Fin m → Bool`.
2. **Feferman–Vaught finite-subset theorem**: for every bounded formula `φ` (or formula, or
   sentence), there is a uniform bound `n : ℕ` such that whenever `φ` holds in `∀ i : ι, M i` at
   `(v, xs)`, there exists a finite subset `J : Finset ι` with `J.card ≤ n` such that `φ` holds in
   every intermediate subproduct `∀ i : J', M i.1` with `(J : Set ι) ⊆ J'` (and in particular every
   finite extension `J ⊆ J'` of `Finset ι`), together with a non-vacuity and sharpness witness on
   `ZMod 2`.

## Main results

* `PaperLib.FirstOrder.Language.BoundedFormula.exists_fvCardDetermining`,
  `PaperLib.FirstOrder.Language.Formula.exists_fvCardDetermining`,
  `PaperLib.FirstOrder.Language.Sentence.exists_fvCardDetermining`: Feferman–Vaught determination up
  to bounded Boolean-atom multiplicities.
* `PaperLib.FirstOrder.Language.BoundedFormula.exists_fefermanVaught_finiteSubset`,
  `PaperLib.FirstOrder.Language.Formula.exists_fefermanVaught_finiteSubset`,
  `PaperLib.FirstOrder.Language.Sentence.exists_fefermanVaught_finiteSubset`,
  `PaperLib.FirstOrder.Language.Sentence.exists_fefermanVaught_finiteSubset_finset`: uniform
  finite-subset persistence for direct products (Feferman–Vaught Theorem 6.6).
* `PaperLib.FirstOrder.Language.exists_fefermanVaught_finiteSubset_zmodTwo`: non-vacuity and
  sharpness witness on nontrivial products of `ZMod 2`.

## References

* S. Feferman and R. L. Vaught, *The first order properties of products of algebraic systems*,
  Fundamenta Mathematicae **47** (1959), no. 1, 57–103, doi:10.4064/fm-47-1-57-103.
* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and Its Applications 42, Cambridge
  University Press, 1993, ISBN 978-0-521-30442-9, doi:10.1017/cbo9780511551574.
* C. C. Chang and H. J. Keisler, *Model Theory*, Studies in Logic and the Foundations of
  Mathematics 73, North-Holland, 1990, doi:10.1016/s0049-237x(08)x7004-1.

## Tags

model theory, first-order logic, direct product, Feferman-Vaught theorem
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace PaperLib.FirstOrder.Language

section CardinalityHelpers

private lemma enatCard_sigma_fin : ∀ {m : ℕ} (F : Fin m → Type*),
    ENat.card (Σ i : Fin m, F i) = ∑ i : Fin m, ENat.card (F i)
  | 0, _ => by simp [ENat.card_eq_zero_iff_empty]
  | m + 1, F => by
      let e : (Σ i : Fin (m + 1), F i) ≃ F 0 ⊕ (Σ i : Fin m, F i.succ) :=
        { toFun := fun ⟨i, x⟩ ↦ Fin.cases Sum.inl (fun j y ↦ Sum.inr ⟨j, y⟩) i x
          invFun := fun s ↦ s.elim (fun y ↦ ⟨0, y⟩) (fun ⟨j, y⟩ ↦ ⟨j.succ, y⟩)
          left_inv := fun ⟨i, _⟩ ↦ by
            cases i using Fin.cases with
            | zero => rfl
            | succ _ => rfl
          right_inv := fun s ↦ by rcases s with y | ⟨j, y⟩ <;> rfl }
      rw [ENat.card_congr e, ENat.card_sum, enatCard_sigma_fin (fun i ↦ F i.succ),
        Fin.sum_univ_succ]

private lemma enatCard_sigma_fintype {S : Type*} [Fintype S] (F : S → Type*) :
    ENat.card (Σ s : S, F s) = ∑ s : S, ENat.card (F s) := by
  let e := (Fintype.equivFin S).symm
  rw [ENat.card_congr (Equiv.sigmaCongrLeft e).symm, enatCard_sigma_fin,
    Fintype.sum_equiv e _ (fun s ↦ ENat.card (F s)) fun _ ↦ rfl]

private lemma enatCard_union_partition {S : Type*} [Fintype S] {ι : Type*}
    (P : Set ι) (f : P → S) :
    ENat.card P = ∑ s : S, ENat.card {x : P // f x = s} := by
  let e : P ≃ Σ s : S, {x : P // f x = s} :=
    { toFun := fun x ↦ ⟨f x, x, rfl⟩
      invFun := fun ⟨_, x, _⟩ ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
  rw [ENat.card_congr e, enatCard_sigma_fintype]

private lemma min_enatCard_sum_eq {S : Type*} [Fintype S] {A B : S → Type*} {K : ℕ}
    (h : ∀ s : S, min (ENat.card (A s)) (K : ℕ∞) = min (ENat.card (B s)) (K : ℕ∞)) :
    min (∑ s : S, ENat.card (A s)) (K : ℕ∞) = min (∑ s : S, ENat.card (B s)) (K : ℕ∞) := by
  by_cases hex : ∃ s : S, (K : ℕ∞) ≤ ENat.card (A s)
  · obtain ⟨s, hs⟩ := hex
    have hsB : (K : ℕ∞) ≤ ENat.card (B s) := by
      have hm := h s
      rw [min_eq_right hs] at hm
      exact hm ▸ min_le_left _ _
    have hA : (K : ℕ∞) ≤ ∑ t : S, ENat.card (A t) :=
      hs.trans (Finset.single_le_sum (f := fun t ↦ ENat.card (A t))
        (fun _ _ ↦ bot_le) (Finset.mem_univ s))
    have hB : (K : ℕ∞) ≤ ∑ t : S, ENat.card (B t) :=
      hsB.trans (Finset.single_le_sum (f := fun t ↦ ENat.card (B t))
        (fun _ _ ↦ bot_le) (Finset.mem_univ s))
    rw [min_eq_right hA, min_eq_right hB]
  · push Not at hex
    have hall : ∀ s : S, ENat.card (A s) = ENat.card (B s) := fun s ↦ by
      have hm := h s
      have hltA := hex s
      rw [min_eq_left hltA.le] at hm
      rcases min_choice (ENat.card (B s)) (K : ℕ∞) with hB | hK_eq
      · rw [hm, hB]
      · exfalso; rw [← hK_eq, ← hm] at hltA; exact lt_irrefl _ hltA
    simp_rw [hall]

private lemma min_min_eq_of_le {x : ℕ∞} {K₁ K : ℕ} (h : K₁ ≤ K) :
    min (min x (K : ℕ∞)) (K₁ : ℕ∞) = min x (K₁ : ℕ∞) := by
  rw [min_assoc, min_eq_right (Nat.cast_le.mpr h)]

private lemma exists_inj_fin_of_le_enatCard {α : Type*} {n : ℕ} (h : (n : ℕ∞) ≤ ENat.card α) :
    ∃ f : Fin n → α, Function.Injective f := by
  classical
  rcases finite_or_infinite α with hfin | hinf
  · let _ := Fintype.ofFinite α
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
    let e := Fintype.equivFin α
    exact ⟨fun i ↦ e.symm (Fin.castLE h i), e.symm.injective.comp (Fin.castLE_injective h)⟩
  · let e := Infinite.natEmbedding α
    exact ⟨fun i ↦ e i.val, e.injective.comp Fin.val_injective⟩

private lemma min_card_trunc_nat {K : ℕ} (A : Type*) :
    (if (K : ℕ∞) ≤ ENat.card A then K else (ENat.card A).toNat) ≤ K ∧
      ((if (K : ℕ∞) ≤ ENat.card A then K else (ENat.card A).toNat : ℕ) : ℕ∞) =
        min (ENat.card A) (K : ℕ∞) ∧
      ((if (K : ℕ∞) ≤ ENat.card A then K else (ENat.card A).toNat : ℕ) : ℕ∞) ≤ ENat.card A := by
  by_cases h : (K : ℕ∞) ≤ ENat.card A
  · simp [h]
  · have hlt : ENat.card A < K := lt_of_not_ge h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_lt (hlt.trans (ENat.natCast_lt_top K)))
    have hmK : m ≤ K := Nat.cast_le.mp (hm ▸ hlt.le)
    rw [min_eq_left hlt.le, ite_eq_right_iff.mpr (fun hk ↦ absurd hk h), ← hm, ENat.toNat_natCast]
    exact ⟨hmK, rfl, le_rfl⟩

private lemma exists_map_preserving_fibers_lt {S ι₁ ι₂ : Type*}
    {P₁ : Set ι₁} {P₂ : Set ι₂} (g₂ : P₂ → S) {K K' : ℕ}
    (hlt : ENat.card P₂ < K')
    (hcard : min (ENat.card P₁) (K' : ℕ∞) = min (ENat.card P₂) (K' : ℕ∞)) :
    ∃ g₁ : P₁ → S, ∀ s : S,
      min (ENat.card {x : P₁ // g₁ x = s}) (K : ℕ∞) =
        min (ENat.card {y : P₂ // g₂ y = s}) (K : ℕ∞) := by
  classical
  have hlt₁ : ENat.card P₁ = ENat.card P₂ := by
    have h1 := hcard
    rw [min_eq_left hlt.le] at h1
    rcases min_choice (ENat.card P₁) (K' : ℕ∞) with hP₁ | hK₁
    · rwa [hP₁] at h1
    · exfalso; rw [hK₁] at h1; exact hlt.ne h1.symm
  have hfin₂ : Finite P₂ := ENat.card_lt_top.mp (hlt.trans (ENat.natCast_lt_top K'))
  have hfin₁ : Finite P₁ := ENat.card_lt_top.mp (hlt₁ ▸ ENat.card_lt_top.mpr hfin₂)
  let _ := Fintype.ofFinite P₁
  let _ := Fintype.ofFinite P₂
  have hc : Fintype.card P₁ = Fintype.card P₂ := by
    rw [← Nat.cast_inj (R := ℕ∞), ← ENat.card_eq_coe_fintype_card,
      ← ENat.card_eq_coe_fintype_card, hlt₁]
  let e : P₁ ≃ P₂ := Fintype.equivOfCardEq hc
  refine ⟨g₂ ∘ e, fun s ↦ ?_⟩
  have e_fib : {x : P₁ // g₂ (e x) = s} ≃ {y : P₂ // g₂ y = s} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  change min (ENat.card {x : P₁ // g₂ (e x) = s}) _ = _
  rw [ENat.card_congr e_fib]

private lemma exists_map_preserving_fibers_ge {S ι₁ ι₂ : Type*} [Fintype S] [Nonempty S]
    {P₁ : Set ι₁} {P₂ : Set ι₂} (g₂ : P₂ → S) {K K' : ℕ} (hK : 1 ≤ K)
    (hK' : K' = Fintype.card S * K) (hle₂ : (K' : ℕ∞) ≤ ENat.card P₂)
    (hcard : min (ENat.card P₁) (K' : ℕ∞) = min (ENat.card P₂) (K' : ℕ∞)) :
    ∃ g₁ : P₁ → S, ∀ s : S,
      min (ENat.card {x : P₁ // g₁ x = s}) (K : ℕ∞) =
        min (ENat.card {y : P₂ // g₂ y = s}) (K : ℕ∞) := by
  classical
  -- Step 1: deduce `|P₁| ≥ K'` and find a heavy pattern `sStar` with `|g₂⁻¹(sStar)| ≥ K`.
  have hle₁ : (K' : ℕ∞) ≤ ENat.card P₁ := by
    have h1 := hcard
    rw [min_eq_right hle₂] at h1
    exact h1 ▸ min_le_left _ _
  have hsum₂ : (K' : ℕ∞) ≤ ∑ s : S, ENat.card {y : P₂ // g₂ y = s} := by
    rwa [← enatCard_union_partition P₂ g₂]
  have hex_large : ∃ sStar : S, (K : ℕ∞) ≤ ENat.card {y : P₂ // g₂ y = sStar} := by
    by_contra hnone
    push Not at hnone
    have hle_sum : ∑ s : S, ENat.card {y : P₂ // g₂ y = s} ≤ Fintype.card S * (K - 1 : ℕ) := by
      calc ∑ s : S, ENat.card {y : P₂ // g₂ y = s}
          ≤ ∑ _s : S, ((K - 1 : ℕ) : ℕ∞) := Finset.sum_le_sum fun s _ ↦ by
              have hs : ENat.card {y : P₂ // g₂ y = s} < K := hnone s
              obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
                (ne_top_of_lt (hs.trans (ENat.natCast_lt_top K)))
              rw [← hm] at hs ⊢
              exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hs))
        _ = Fintype.card S * (K - 1 : ℕ) := by simp
    have hK_lt : Fintype.card S * (K - 1 : ℕ) < K' := by
      rw [hK']
      exact mul_lt_mul_of_pos_left (Nat.sub_lt hK Nat.one_pos) Fintype.card_pos
    exact lt_irrefl (K' : ℕ∞) (lt_of_le_of_lt (hsum₂.trans hle_sum) (by exact_mod_cast hK_lt))
  obtain ⟨sStar, hsStar⟩ := hex_large
  -- Step 2: embed disjoint blocks of size `q s = min |g₂⁻¹(s)| K` into `P₁` and send excess to
  -- `sStar`.
  let q : S → ℕ := fun s ↦
    if (K : ℕ∞) ≤ ENat.card {y : P₂ // g₂ y = s} then K
    else (ENat.card {y : P₂ // g₂ y = s}).toNat
  have hq_le : ∀ s, q s ≤ K := fun s ↦ (min_card_trunc_nat (K := K) {y : P₂ // g₂ y = s}).1
  have hq_eq : ∀ s, (q s : ℕ∞) = min (ENat.card {y : P₂ // g₂ y = s}) (K : ℕ∞) := fun s ↦
    (min_card_trunc_nat (K := K) {y : P₂ // g₂ y = s}).2.1
  have hQ_le : ∑ s : S, q s ≤ K' := by
    rw [hK']
    calc ∑ s : S, q s ≤ ∑ _s : S, K := Finset.sum_le_sum fun s _ ↦ hq_le s
      _ = Fintype.card S * K := by simp
  let Q := Σ s : S, Fin (q s)
  have hQ_card : Fintype.card Q = ∑ s : S, q s := by
    simp [Q]
  have hQ_le₁ : (Fintype.card Q : ℕ∞) ≤ ENat.card P₁ := by
    rw [hQ_card]
    exact (Nat.cast_le.mpr hQ_le).trans hle₁
  obtain ⟨inj_fin, hinj_fin⟩ := exists_inj_fin_of_le_enatCard hQ_le₁
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let inj : Q → P₁ := inj_fin ∘ eQ
  have hinj : Function.Injective inj := hinj_fin.comp eQ.injective
  let g₁ : P₁ → S := fun x ↦
    if hx : x ∈ Set.range inj then (Classical.choose hx).1 else sStar
  -- Step 3: verify truncated fiber cardinalities match `g₂` for every `s : S`.
  refine ⟨g₁, fun s ↦ ?_⟩
  by_cases hs : (K : ℕ∞) ≤ ENat.card {y : P₂ // g₂ y = s}
  · rw [min_eq_right hs]
    have hq_s : q s = K := by
      have := hq_eq s
      rw [min_eq_right hs] at this
      exact Nat.cast_inj.mp this
    let hinj_fib : Fin (q s) → {x : P₁ // g₁ x = s} := fun r ↦
      ⟨inj ⟨s, r⟩, by
        have hx : inj ⟨s, r⟩ ∈ Set.range inj := ⟨⟨s, r⟩, rfl⟩
        have hchoose : Classical.choose hx = ⟨s, r⟩ := hinj (Classical.choose_spec hx)
        simp only [g₁, hx, ↓reduceDIte, hchoose]⟩
    have hinj_fib_inj : Function.Injective hinj_fib := fun r₁ r₂ h ↦ by
      have hinj_eq := hinj (Subtype.mk.inj h)
      exact eq_of_heq (Sigma.ext_iff.mp hinj_eq).2
    have hle_fib : (K : ℕ∞) ≤ ENat.card {x : P₁ // g₁ x = s} := by
      calc (K : ℕ∞) = (Fintype.card (Fin (q s)) : ℕ∞) := by rw [Fintype.card_fin, hq_s]
        _ = ENat.card (Fin (q s)) := ENat.card_eq_coe_fintype_card.symm
        _ ≤ ENat.card {x : P₁ // g₁ x = s} := ENat.card_le_card_of_injective hinj_fib_inj
    exact min_eq_right hle_fib
  · have hlt_s : ENat.card {y : P₂ // g₂ y = s} < K := lt_of_not_ge hs
    have hne : s ≠ sStar := fun h ↦ hs (h ▸ hsStar)
    have hfib_eq : {x : P₁ // g₁ x = s} ≃ Fin (q s) :=
      { toFun := fun ⟨x, hx⟩ ↦
          if hrx : x ∈ Set.range inj then
            have hfst : (Classical.choose hrx).1 = s := by
              simpa only [g₁, hrx, ↓reduceDIte] using hx
            ⟨(Classical.choose hrx).2.1, hfst ▸ (Classical.choose hrx).2.2⟩
          else
            False.elim (hne (by simpa only [g₁, hrx, ↓reduceDIte] using hx.symm))
        invFun := fun r ↦
          ⟨inj ⟨s, r⟩, by
            have hx : inj ⟨s, r⟩ ∈ Set.range inj := ⟨⟨s, r⟩, rfl⟩
            have hchoose : Classical.choose hx = ⟨s, r⟩ := hinj (Classical.choose_spec hx)
            simp only [g₁, hx, ↓reduceDIte, hchoose]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hrx : x ∈ Set.range inj
          · have hfst : (Classical.choose hrx).1 = s := by
              simpa only [g₁, hrx, ↓reduceDIte] using hx
            have hsig : (⟨s, ⟨(Classical.choose hrx).2.1,
                hfst ▸ (Classical.choose hrx).2.2⟩⟩ : Q) = Classical.choose hrx :=
              Sigma.ext hfst.symm ((Fin.heq_ext_iff (congrArg q hfst.symm)).mpr rfl)
            exact Subtype.ext (by
              simp only [hrx, ↓reduceDIte]
              exact (congrArg inj hsig).trans (Classical.choose_spec hrx))
          · exact False.elim (hne (by simpa only [g₁, hrx, ↓reduceDIte] using hx.symm))
        right_inv := fun r ↦ by
          have hx : inj ⟨s, r⟩ ∈ Set.range inj := ⟨⟨s, r⟩, rfl⟩
          have hchoose : Classical.choose hx = ⟨s, r⟩ := hinj (Classical.choose_spec hx)
          simp only [hx, ↓reduceDIte]
          exact Fin.ext (congrArg (fun p : Q ↦ p.2.1) hchoose) }
    have hcard₁ : ENat.card {x : P₁ // g₁ x = s} = (q s : ℕ∞) := by
      rw [ENat.card_congr hfib_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [hcard₁, hq_eq, min_eq_left (min_le_right _ _), min_eq_left hlt_s.le]

private lemma exists_map_preserving_fibers {S ι₁ ι₂ : Type*} [Fintype S] [Nonempty S]
    {P₁ : Set ι₁} {P₂ : Set ι₂} (g₂ : P₂ → S) {K K' : ℕ} (hK : 1 ≤ K)
    (hK' : K' = Fintype.card S * K)
    (hcard : min (ENat.card P₁) (K' : ℕ∞) = min (ENat.card P₂) (K' : ℕ∞)) :
    ∃ g₁ : P₁ → S, ∀ s : S,
      min (ENat.card {x : P₁ // g₁ x = s}) (K : ℕ∞) =
        min (ENat.card {y : P₂ // g₂ y = s}) (K : ℕ∞) := by
  by_cases hlt : ENat.card P₂ < K'
  · exact exists_map_preserving_fibers_lt g₂ hlt hcard
  · exact exists_map_preserving_fibers_ge g₂ hK hK' (le_of_not_gt hlt) hcard

end CardinalityHelpers

section FefermanVaughtCard

namespace BoundedFormula

private noncomputable def atomFormula.{u, v, u'} {L : Language.{u, v}} {α : Type u'} {m k : ℕ}
    (θ : Fin m → L.BoundedFormula α k) (s : Fin m → Bool) : L.BoundedFormula α k :=
  _root_.FirstOrder.Language.BoundedFormula.iInf
    fun j : Fin m ↦ if s j then θ j else (θ j).not

private lemma realize_atomFormula.{u, v, w, u'} {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u'} {m k : ℕ} (θ : Fin m → L.BoundedFormula α k) (s : Fin m → Bool)
    (v : α → M) (xs : Fin k → M) :
    (atomFormula θ s).Realize v xs ↔ ∀ j : Fin m, (θ j).Realize v xs ↔ s j = true := by
  simp only [atomFormula, _root_.FirstOrder.Language.BoundedFormula.realize_iInf]
  refine forall_congr' fun j ↦ ?_
  cases s j <;> simp

private lemma snoc_eval_coord {ι : Type*} {M : ι → Type*} {k : ℕ} (xs : Fin k → ∀ i, M i)
    (a : ∀ i, M i) (i : ι) :
    (fun r ↦ (Fin.snoc xs a : Fin (k + 1) → ∀ j, M j) r i) = Fin.snoc (fun r ↦ xs r i) (a i) :=
  funext (Fin.lastCases (by simp) fun r ↦ by simp)

private lemma fvCard_all_step.{u, v, uα, uι₁, uι₂, w₁, w₂}
    {L : Language.{u, v}} {α : Type uα} {k m K : ℕ}
    (hK : 1 ≤ K)
    {ψ : L.BoundedFormula α (k + 1)} {θ : Fin m → L.BoundedFormula α (k + 1)}
    (hψ : ∀ {ι₁ : Type uι₁} {ι₂ : Type uι₂} {M₁ : ι₁ → Type w₁} {M₂ : ι₂ → Type w₂}
      [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
      (v₁ : α → ∀ i, M₁ i) (xs₁ : Fin (k + 1) → ∀ i, M₁ i)
      (v₂ : α → ∀ i, M₂ i) (xs₂ : Fin (k + 1) → ∀ i, M₂ i),
      (∀ s : Fin m → Bool,
        min (ENat.card {i : ι₁ | ∀ j : Fin m,
          (θ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i) ↔ s j = true}) (K : ℕ∞) =
        min (ENat.card {i : ι₂ | ∀ j : Fin m,
          (θ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i) ↔ s j = true}) (K : ℕ∞)) →
      (ψ.Realize v₁ xs₁ ↔ ψ.Realize v₂ xs₂))
    (e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool))
    {ι₁ : Type uι₁} {ι₂ : Type uι₂} {N₁ : ι₁ → Type w₁} {N₂ : ι₂ → Type w₂}
    [∀ i, L.Structure (N₁ i)] [∀ i, L.Structure (N₂ i)]
    (w₁ : α → ∀ i, N₁ i) (ys₁ : Fin k → ∀ i, N₁ i)
    (w₂ : α → ∀ i, N₂ i) (ys₂ : Fin k → ∀ i, N₂ i)
    (heq : ∀ T : Fin (Fintype.card (Fin m → Bool)) → Bool,
      min (ENat.card {i : ι₁ | ∀ t : Fin (Fintype.card (Fin m → Bool)),
        (atomFormula θ (e t)).ex.Realize (fun a ↦ w₁ a i) (fun r ↦ ys₁ r i) ↔ T t = true})
        ((Fintype.card (Fin m → Bool) * K : ℕ) : ℕ∞) =
      min (ENat.card {i : ι₂ | ∀ t : Fin (Fintype.card (Fin m → Bool)),
        (atomFormula θ (e t)).ex.Realize (fun a ↦ w₂ a i) (fun r ↦ ys₂ r i) ↔ T t = true})
        ((Fintype.card (Fin m → Bool) * K : ℕ) : ℕ∞))
    (h1 : ψ.all.Realize w₁ ys₁) : ψ.all.Realize w₂ ys₂ := by
  classical
  -- Step 1: fix `a₂` and match existential-profile fibers `P₁(T)` and `P₂(T)` via `g₁`.
  let S := Fin m → Bool
  let K' := Fintype.card S * K
  rw [_root_.FirstOrder.Language.BoundedFormula.realize_all] at h1 ⊢
  intro a₂
  let s₂ : ι₂ → S := fun i₂ j ↦
    decide ((θ j).Realize (fun a ↦ w₂ a i₂) (Fin.snoc (fun r ↦ ys₂ r i₂) (a₂ i₂)))
  let T₂ : ι₂ → (Fin (Fintype.card S) → Bool) := fun i₂ t ↦
    decide ((atomFormula θ (e t)).ex.Realize (fun a ↦ w₂ a i₂) (fun r ↦ ys₂ r i₂))
  let T₁ : ι₁ → (Fin (Fintype.card S) → Bool) := fun i₁ t ↦
    decide ((atomFormula θ (e t)).ex.Realize (fun a ↦ w₁ a i₁) (fun r ↦ ys₁ r i₁))
  let P₁ (T : Fin (Fintype.card S) → Bool) : Set ι₁ := {i₁ | T₁ i₁ = T}
  let P₂ (T : Fin (Fintype.card S) → Bool) : Set ι₂ := {i₂ | T₂ i₂ = T}
  have hP_card : ∀ T, min (ENat.card (P₁ T)) (K' : ℕ∞) = min (ENat.card (P₂ T)) (K' : ℕ∞) := by
    intro T
    have hdec : ∀ (P : Prop) [Decidable P] (b : Bool), (decide P = b) ↔ (P ↔ b = true) :=
      fun _ _ b ↦ by cases b <;> simp
    simpa only [P₁, P₂, T₁, T₂, funext_iff, hdec] using heq T
  have hex_map : ∀ T, ∃ g₁ : P₁ T → S, ∀ s : S,
      min (ENat.card {x : P₁ T // g₁ x = s}) (K : ℕ∞) =
        min (ENat.card {y : P₂ T // s₂ y.1 = s}) (K : ℕ∞) := fun T ↦
    exists_map_preserving_fibers (fun y : P₂ T ↦ s₂ y.1) hK rfl (hP_card T)
  choose g₁ hg₁ using hex_map
  -- Step 2: realize each assigned target pattern `pat₁ i₁ = g₁ (T₁ i₁) i₁` by a witness `a₁ i₁`.
  let pat₁ (i₁ : ι₁) : S := g₁ (T₁ i₁) ⟨i₁, rfl⟩
  have hpat₁_valid : ∀ i₁ : ι₁,
      ∃ b : N₁ i₁, ∀ j : Fin m,
        (θ j).Realize (fun a ↦ w₁ a i₁) (Fin.snoc (fun r ↦ ys₁ r i₁) b) ↔ pat₁ i₁ j = true := by
    intro i₁
    by_cases hne₂ : Nonempty {y : P₂ (T₁ i₁) // s₂ y.1 = pat₁ i₁}
    · obtain ⟨y, hy⟩ := hne₂
      have hreal : (atomFormula θ (pat₁ i₁)).ex.Realize
          (fun a ↦ w₂ a y.1) (fun r ↦ ys₂ r y.1) := by
        rw [_root_.FirstOrder.Language.BoundedFormula.realize_ex]
        refine ⟨a₂ y.1, (realize_atomFormula θ (pat₁ i₁) _ _).mpr fun j ↦ ?_⟩
        rw [← hy]; simp [s₂]
      have hT : T₁ i₁ (e.symm (pat₁ i₁)) = true := by
        have hTy := y.2
        change T₂ y.1 = T₁ i₁ at hTy
        rw [← hTy]
        simpa [T₂, e.apply_symm_apply] using hreal
      have hreal₁ : (atomFormula θ (pat₁ i₁)).ex.Realize
          (fun a ↦ w₁ a i₁) (fun r ↦ ys₁ r i₁) := by
        simpa [T₁, e.apply_symm_apply] using hT
      rw [_root_.FirstOrder.Language.BoundedFormula.realize_ex] at hreal₁
      obtain ⟨b, hb⟩ := hreal₁
      exact ⟨b, (realize_atomFormula θ (pat₁ i₁) _ _).mp hb⟩
    · have hempty₂ : IsEmpty {y : P₂ (T₁ i₁) // s₂ y.1 = pat₁ i₁} := not_nonempty_iff.mp hne₂
      have h0 : min (ENat.card {x : P₁ (T₁ i₁) // g₁ (T₁ i₁) x = pat₁ i₁}) (K : ℕ∞) = 0 := by
        rw [hg₁ (T₁ i₁) (pat₁ i₁), (ENat.card_eq_zero_iff_empty _).mpr hempty₂, zero_min]
      have hzero : ENat.card {x : P₁ (T₁ i₁) // g₁ (T₁ i₁) x = pat₁ i₁} = 0 := by
        rcases min_choice (ENat.card {x : P₁ (T₁ i₁) // g₁ (T₁ i₁) x = pat₁ i₁}) (K : ℕ∞) with
            hmin | hmin
        · rwa [← hmin]
        · exfalso
          rw [hmin] at h0
          exact absurd (Nat.cast_eq_zero.mp h0) (Nat.ne_of_gt hK)
      have hempty₁ : IsEmpty {x : P₁ (T₁ i₁) // g₁ (T₁ i₁) x = pat₁ i₁} :=
        (ENat.card_eq_zero_iff_empty _).mp hzero
      exact False.elim (hempty₁.false ⟨⟨i₁, rfl⟩, rfl⟩)
  choose a₁ ha₁ using hpat₁_valid
  -- Step 3: aggregate pattern counts across all profiles `T` and invoke `hψ`.
  have hsets : ∀ s : S,
      min (ENat.card {i₁ : ι₁ | ∀ j : Fin m,
        (θ j).Realize (fun a ↦ w₁ a i₁)
          (fun r ↦ (Fin.snoc ys₁ a₁ : Fin (k + 1) → ∀ i, N₁ i) r i₁) ↔ s j = true})
        (K : ℕ∞) =
      min (ENat.card {i₂ : ι₂ | ∀ j : Fin m,
        (θ j).Realize (fun a ↦ w₂ a i₂)
          (fun r ↦ (Fin.snoc ys₂ a₂ : Fin (k + 1) → ∀ i, N₂ i) r i₂) ↔ s j = true})
        (K : ℕ∞) := by
    intro s
    let A₁ (T : Fin (Fintype.card S) → Bool) := {x : P₁ T // g₁ T x = s}
    let A₂ (T : Fin (Fintype.card S) → Bool) := {y : P₂ T // s₂ y.1 = s}
    have hbool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := fun a b h ↦ by
      cases a <;> cases b <;> simp_all
    let e₁ : {i₁ : ι₁ | ∀ j : Fin m,
        (θ j).Realize (fun a ↦ w₁ a i₁)
          (fun r ↦ (Fin.snoc ys₁ a₁ : Fin (k + 1) → ∀ i, N₁ i) r i₁) ↔ s j = true} ≃
        Σ T, A₁ T :=
      { toFun := fun ⟨i₁, hi₁⟩ ↦ ⟨T₁ i₁, ⟨⟨i₁, rfl⟩, funext fun j ↦
          hbool _ _ ((ha₁ i₁ j).symm.trans (by
            simpa only [snoc_eval_coord] using hi₁ j))⟩⟩
        invFun := fun ⟨T, ⟨⟨i₁, hTi⟩, hgi⟩⟩ ↦ ⟨i₁, fun j ↦ by
          rw [snoc_eval_coord, ha₁ i₁ j]
          have hpat : pat₁ i₁ = s := by
            have hg : g₁ (T₁ i₁) ⟨i₁, rfl⟩ = g₁ T ⟨i₁, hTi⟩ := by subst hTi; rfl
            exact hg.trans hgi
          rw [hpat]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨T, ⟨⟨i₁, hTi⟩, _⟩⟩ ↦ by subst hTi; rfl }
    let e₂ : {i₂ : ι₂ | ∀ j : Fin m,
        (θ j).Realize (fun a ↦ w₂ a i₂)
          (fun r ↦ (Fin.snoc ys₂ a₂ : Fin (k + 1) → ∀ i, N₂ i) r i₂) ↔ s j = true} ≃
        Σ T, A₂ T :=
      { toFun := fun ⟨i₂, hi₂⟩ ↦ ⟨T₂ i₂, ⟨⟨i₂, rfl⟩, funext fun j ↦
          hbool _ _ (by simpa only [s₂, snoc_eval_coord, decide_eq_true_eq] using hi₂ j)⟩⟩
        invFun := fun ⟨T, ⟨⟨i₂, hTi⟩, hsi⟩⟩ ↦ ⟨i₂, fun j ↦ by
          rw [snoc_eval_coord, ← hsi]
          simp [s₂]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨T, ⟨⟨i₂, hTi⟩, _⟩⟩ ↦ by subst hTi; rfl }
    rw [ENat.card_congr e₁, ENat.card_congr e₂, enatCard_sigma_fintype, enatCard_sigma_fintype]
    exact min_enatCard_sum_eq fun T ↦ hg₁ T s
  exact (hψ w₁ (Fin.snoc ys₁ a₁) w₂ (Fin.snoc ys₂ a₂) hsets).mp (h1 a₁)

private lemma min_one_eq_zero_iff {a : ℕ∞} : min a (1 : ℕ∞) = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases min_choice a 1 with hmin | hmin
    · rwa [← hmin]
    · rw [hmin] at h
      exact absurd h one_ne_zero
  · intro h
    simp [h]

private lemma atomic_fvCardDetermining.{u, v, u', uι₁, uι₂, w₁, w₂}
    {L : Language.{u, v}} {α : Type u'} {k : ℕ}
    {ψ : L.BoundedFormula α k} (hψ : ψ.IsAtomic)
    {ι₁ : Type uι₁} {ι₂ : Type uι₂} {M₁ : ι₁ → Type w₁} {M₂ : ι₂ → Type w₂}
    [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
    (v₁ : α → ∀ i, M₁ i) (xs₁ : Fin k → ∀ i, M₁ i)
    (v₂ : α → ∀ i, M₂ i) (xs₂ : Fin k → ∀ i, M₂ i)
    (h : ∀ s : Fin 1 → Bool,
      min (ENat.card {i : ι₁ | ∀ j : Fin 1,
        (![ψ] j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i) ↔ s j = true}) (1 : ℕ∞) =
      min (ENat.card {i : ι₂ | ∀ j : Fin 1,
        (![ψ] j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i) ↔ s j = true}) (1 : ℕ∞)) :
    ψ.Realize v₁ xs₁ ↔ ψ.Realize v₂ xs₂ := by
  have hfalse :
      min (ENat.card {i : ι₁ | ¬ ψ.Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)}) (1 : ℕ∞) =
      min (ENat.card {i : ι₂ | ¬ ψ.Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)}) (1 : ℕ∞) := by
    simpa [Unique.forall_iff] using h (fun _ ↦ false)
  have hzero :
      ENat.card {i : ι₁ | ¬ ψ.Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i)} = 0 ↔
      ENat.card {i : ι₂ | ¬ ψ.Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i)} = 0 := by
    rw [← min_one_eq_zero_iff, hfalse, min_one_eq_zero_iff]
  rw [ENat.card_eq_zero_iff_empty, ENat.card_eq_zero_iff_empty,
    isEmpty_subtype, isEmpty_subtype] at hzero
  simp only [Set.mem_ofPred_eq, not_not] at hzero
  rwa [hψ.realize_pi, hψ.realize_pi]

private lemma enatCard_append_left.{u, v, uα, uι, w} {L : Language.{u, v}} {α : Type uα}
    {k m₁ m₂ : ℕ} (θ₁ : Fin m₁ → L.BoundedFormula α k) (θ₂ : Fin m₂ → L.BoundedFormula α k)
    {ι : Type uι} {M : ι → Type w} [∀ i, L.Structure (M i)]
    (v : α → ∀ i, M i) (xs : Fin k → ∀ i, M i) (s₁ : Fin m₁ → Bool) :
    ENat.card {i : ι | ∀ j : Fin m₁,
        (θ₁ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔ s₁ j = true} =
      ∑ s₂ : Fin m₂ → Bool, ENat.card {i : ι | ∀ j : Fin (m₁ + m₂),
        (Fin.append θ₁ θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔
          Fin.append s₁ s₂ j = true} := by
  classical
  let e : {i : ι | ∀ j : Fin m₁,
      (θ₁ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔ s₁ j = true} ≃
      Σ s₂ : Fin m₂ → Bool, {i : ι | ∀ j : Fin (m₁ + m₂),
        (Fin.append θ₁ θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔
          Fin.append s₁ s₂ j = true} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨fun j ↦ decide ((θ₂ j).Realize (fun a ↦ v a i)
        (fun r ↦ xs r i)), ⟨i, fun j ↦ Fin.addCases (fun a ↦ by simpa using hi a)
          (fun b ↦ by simp) j⟩⟩
      invFun := fun ⟨_, ⟨i, hi⟩⟩ ↦ ⟨i, fun a ↦ by simpa using hi (Fin.castAdd m₂ a)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨s₂, ⟨i, hi⟩⟩ ↦ by
        have hs_eq : (fun j ↦ decide ((θ₂ j).Realize (fun a ↦ v a i)
            (fun r ↦ xs r i))) = s₂ := funext fun b ↦ by
          have hb := hi (Fin.natAdd m₁ b)
          simp only [Fin.append_right] at hb
          simp [hb]
        exact Sigma.ext hs_eq ((Subtype.heq_iff_coe_eq fun x ↦ by simp [hs_eq]).mpr rfl) }
  rw [ENat.card_congr e, enatCard_sigma_fintype]

private lemma enatCard_append_right.{u, v, uα, uι, w} {L : Language.{u, v}} {α : Type uα}
    {k m₁ m₂ : ℕ} (θ₁ : Fin m₁ → L.BoundedFormula α k) (θ₂ : Fin m₂ → L.BoundedFormula α k)
    {ι : Type uι} {M : ι → Type w} [∀ i, L.Structure (M i)]
    (v : α → ∀ i, M i) (xs : Fin k → ∀ i, M i) (s₂ : Fin m₂ → Bool) :
    ENat.card {i : ι | ∀ j : Fin m₂,
        (θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔ s₂ j = true} =
      ∑ s₁ : Fin m₁ → Bool, ENat.card {i : ι | ∀ j : Fin (m₁ + m₂),
        (Fin.append θ₁ θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔
          Fin.append s₁ s₂ j = true} := by
  classical
  let e : {i : ι | ∀ j : Fin m₂,
      (θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔ s₂ j = true} ≃
      Σ s₁ : Fin m₁ → Bool, {i : ι | ∀ j : Fin (m₁ + m₂),
        (Fin.append θ₁ θ₂ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔
          Fin.append s₁ s₂ j = true} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨fun j ↦ decide ((θ₁ j).Realize (fun a ↦ v a i)
        (fun r ↦ xs r i)), ⟨i, fun j ↦ Fin.addCases (fun a ↦ by simp)
          (fun b ↦ by simpa using hi b) j⟩⟩
      invFun := fun ⟨_, ⟨i, hi⟩⟩ ↦ ⟨i, fun b ↦ by simpa using hi (Fin.natAdd m₁ b)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨s₁, ⟨i, hi⟩⟩ ↦ by
        have hs_eq : (fun j ↦ decide ((θ₁ j).Realize (fun a ↦ v a i)
            (fun r ↦ xs r i))) = s₁ := funext fun a ↦ by
          have ha := hi (Fin.castAdd m₂ a)
          simp only [Fin.append_left] at ha
          simp [ha]
        exact Sigma.ext hs_eq ((Subtype.heq_iff_coe_eq fun x ↦ by simp [hs_eq]).mpr rfl) }
  rw [ENat.card_congr e, enatCard_sigma_fintype]

/-- **Cardinality-truncated Feferman–Vaught theorem for direct products**: for every bounded
`L`-formula `φ : L.BoundedFormula α k`, there exist a finite length `m : ℕ`, a cutoff `K ≥ 1`, and
determining bounded formulas `θ : Fin m → L.BoundedFormula α k` such that realization of `φ` in
`∀ i, M i` is uniquely determined by the truncated cardinalities
`min (ENat.card {i | ∀ j, (θ j).Realize v_i xs_i ↔ s j = true}) K` for Boolean patterns
`s : Fin m → Bool`. -/
theorem exists_fvCardDetermining.{u, v, uα, uι₁, uι₂, w₁, w₂} {L : Language.{u, v}}
    {α : Type uα} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      ∃ (m K : ℕ) (θ : Fin m → L.BoundedFormula α k), 1 ≤ K ∧
        ∀ {ι₁ : Type uι₁} {ι₂ : Type uι₂} {M₁ : ι₁ → Type w₁} {M₂ : ι₂ → Type w₂}
          [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
          (v₁ : α → ∀ i, M₁ i) (xs₁ : Fin k → ∀ i, M₁ i)
          (v₂ : α → ∀ i, M₂ i) (xs₂ : Fin k → ∀ i, M₂ i),
          (∀ s : Fin m → Bool,
            min (ENat.card {i : ι₁ | ∀ j : Fin m,
              (θ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i) ↔ s j = true}) (K : ℕ∞) =
            min (ENat.card {i : ι₂ | ∀ j : Fin m,
              (θ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i) ↔ s j = true}) (K : ℕ∞)) →
          (φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂)
  | _, .falsum => ⟨0, 1, Fin.elim0, le_rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | _, .equal t₁ t₂ =>
      ⟨1, 1, ![t₁.bdEqual t₂], le_rfl, fun v₁ xs₁ v₂ xs₂ h ↦
        atomic_fvCardDetermining (_root_.FirstOrder.Language.BoundedFormula.IsAtomic.equal t₁ t₂)
          v₁ xs₁ v₂ xs₂ h⟩
  | _, .rel R ts =>
      ⟨1, 1, ![_root_.FirstOrder.Language.BoundedFormula.rel R ts], le_rfl, fun v₁ xs₁ v₂ xs₂ h ↦
        atomic_fvCardDetermining (_root_.FirstOrder.Language.BoundedFormula.IsAtomic.rel R ts)
          v₁ xs₁ v₂ xs₂ h⟩
  | _, .imp φ₁ φ₂ => by
      classical
      obtain ⟨m₁, K₁, θ₁, hK₁, h₁⟩ := exists_fvCardDetermining φ₁
      obtain ⟨m₂, K₂, θ₂, _, h₂⟩ := exists_fvCardDetermining φ₂
      refine ⟨m₁ + m₂, max K₁ K₂, Fin.append θ₁ θ₂, le_trans hK₁ (le_max_left _ _),
        fun {ι₁ ι₂ M₁ M₂} _ _ v₁ xs₁ v₂ xs₂ h ↦ ?_⟩
      have hθ₁ : ∀ s₁ : Fin m₁ → Bool,
          min (ENat.card {i : ι₁ | ∀ j : Fin m₁,
            (θ₁ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i) ↔ s₁ j = true}) (K₁ : ℕ∞) =
          min (ENat.card {i : ι₂ | ∀ j : Fin m₁,
            (θ₁ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i) ↔ s₁ j = true}) (K₁ : ℕ∞) :=
        fun s₁ ↦ by
          have hsum := min_enatCard_sum_eq fun s₂ : Fin m₂ → Bool ↦ h (Fin.append s₁ s₂)
          rw [← enatCard_append_left θ₁ θ₂ v₁ xs₁ s₁,
            ← enatCard_append_left θ₁ θ₂ v₂ xs₂ s₁] at hsum
          rw [← min_min_eq_of_le (le_max_left K₁ K₂), hsum, min_min_eq_of_le (le_max_left K₁ K₂)]
      have hθ₂ : ∀ s₂ : Fin m₂ → Bool,
          min (ENat.card {i : ι₁ | ∀ j : Fin m₂,
            (θ₂ j).Realize (fun a ↦ v₁ a i) (fun r ↦ xs₁ r i) ↔ s₂ j = true}) (K₂ : ℕ∞) =
          min (ENat.card {i : ι₂ | ∀ j : Fin m₂,
            (θ₂ j).Realize (fun a ↦ v₂ a i) (fun r ↦ xs₂ r i) ↔ s₂ j = true}) (K₂ : ℕ∞) :=
        fun s₂ ↦ by
          have hsum := min_enatCard_sum_eq fun s₁ : Fin m₁ → Bool ↦ h (Fin.append s₁ s₂)
          rw [← enatCard_append_right θ₁ θ₂ v₁ xs₁ s₂,
            ← enatCard_append_right θ₁ θ₂ v₂ xs₂ s₂] at hsum
          rw [← min_min_eq_of_le (le_max_right K₁ K₂), hsum, min_min_eq_of_le (le_max_right K₁ K₂)]
      rw [_root_.FirstOrder.Language.BoundedFormula.realize_imp,
        _root_.FirstOrder.Language.BoundedFormula.realize_imp]
      exact imp_congr (h₁ v₁ xs₁ v₂ xs₂ hθ₁) (h₂ v₁ xs₁ v₂ xs₂ hθ₂)
  | _, .all ψ => by
      obtain ⟨m, K, θ, hK, hψ⟩ := exists_fvCardDetermining ψ
      let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
      let K' := Fintype.card (Fin m → Bool) * K
      have hK' : 1 ≤ K' := Nat.mul_pos Fintype.card_pos hK
      refine ⟨Fintype.card (Fin m → Bool), K', fun k ↦ (atomFormula θ (e k)).ex, hK',
        fun {ι₁ ι₂ M₁ M₂} _ _ w₁ ys₁ w₂ ys₂ h ↦ ?_⟩
      exact ⟨fvCard_all_step hK hψ e w₁ ys₁ w₂ ys₂ h,
        fvCard_all_step hK
          (fun v₂' xs₂' v₁' xs₁' hs ↦ (hψ v₁' xs₁' v₂' xs₂' fun s ↦ (hs s).symm).symm)
          e w₂ ys₂ w₁ ys₁ fun T ↦ (h T).symm⟩

/-- **Feferman–Vaught finite-subset theorem (Theorem 6.6) for bounded formulas**: for every
bounded `L`-formula `φ : L.BoundedFormula α k`, there exists `n : ℕ` (depending only on `φ`) such
that whenever `φ` holds in an indexed product `∀ i : ι, M i` at `(v, xs)`, there exists a finite
subset `J : Finset ι` with `J.card ≤ n` such that `φ` holds in every intermediate subproduct
`∀ i : J', M i.1` with `(J : Set ι) ⊆ J'`. -/
theorem exists_fefermanVaught_finiteSubset.{u, v, uα, uι, w} {L : Language.{u, v}}
    {α : Type uα} {k : ℕ} (φ : L.BoundedFormula α k) :
    ∃ n : ℕ, ∀ {ι : Type uι} {M : ι → Type w} [∀ i, L.Structure (M i)]
      (v : α → ∀ i, M i) (xs : Fin k → ∀ i, M i),
      φ.Realize v xs →
      ∃ J : Finset ι, J.card ≤ n ∧
        ∀ J' : Set ι, (J : Set ι) ⊆ J' →
          φ.Realize (fun a (i : J') ↦ v a i.1) (fun r (i : J') ↦ xs r i.1) := by
  classical
  -- Step 1: extract determining formulas `(θ, K)` and witness subsets `Js s ⊆ A s` of size
  -- `min |A s| K`.
  obtain ⟨m, K, θ, _, hdet⟩ := exists_fvCardDetermining.{u, v, uα, uι, uι, w, w} φ
  refine ⟨Fintype.card (Fin m → Bool) * K, fun {ι M} _ v xs hφ ↦ ?_⟩
  let A (s : Fin m → Bool) : Set ι :=
    {i : ι | ∀ j : Fin m, (θ j).Realize (fun a ↦ v a i) (fun r ↦ xs r i) ↔ s j = true}
  have hex_fin : ∀ s : Fin m → Bool, ∃ Js : Finset ι,
      (Js : Set ι) ⊆ A s ∧ Js.card ≤ K ∧ (Js.card : ℕ∞) = min (ENat.card (A s)) (K : ℕ∞) := by
    intro s
    let q : ℕ := if (K : ℕ∞) ≤ ENat.card (A s) then K else (ENat.card (A s)).toNat
    have ⟨hqK, hqmin, hqle⟩ := min_card_trunc_nat (K := K) (A s : Type _)
    obtain ⟨f, hf⟩ := exists_inj_fin_of_le_enatCard hqle
    let Js : Finset ι := Finset.univ.image fun r : Fin q ↦ (f r).1
    have hinj : Function.Injective (fun r : Fin q ↦ (f r).1) :=
      Subtype.val_injective.comp hf
    refine ⟨Js, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Js, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨r, rfl⟩ := hx
      exact (f r).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact hqK
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact hqmin
  choose Js hJs_sub hJs_le hJs_min using hex_fin
  -- Step 2: take `J = ⋃ s, Js s` and transfer truth to every intermediate subproduct `J' ⊇ J`.
  let J : Finset ι := Finset.univ.biUnion Js
  refine ⟨J, ?_, fun J' hJJ' ↦ ?_⟩
  · calc J.card ≤ ∑ s : Fin m → Bool, (Js s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin m → Bool, K := Finset.sum_le_sum fun s _ ↦ hJs_le s
      _ = Fintype.card (Fin m → Bool) * K := by simp
  · refine (hdet (ι₁ := ι) (ι₂ := J') v xs
        (fun a (i : J') ↦ v a i.1) (fun r (i : J') ↦ xs r i.1) fun s ↦ ?_).mp hφ
    let B : Set J' := {i : J' | ∀ j : Fin m,
      (θ j).Realize (fun a ↦ v a i.1) (fun r ↦ xs r i.1) ↔ s j = true}
    have hle_AB : ENat.card B ≤ ENat.card (A s) := by
      refine ENat.card_le_card_of_injective (f := fun i : B ↦ ⟨i.1.1, i.2⟩) ?_
      intro ⟨i₁, _⟩ ⟨i₂, _⟩ h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    let hinj_JB : Js s → B := fun ⟨x, hx⟩ ↦
      ⟨⟨x, hJJ' (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hx⟩))⟩,
        hJs_sub s hx⟩
    have hinj_JB_inj : Function.Injective hinj_JB := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (fun b : B ↦ b.1.1) h)
    have hle_JB : ((Js s).card : ℕ∞) ≤ ENat.card B := by
      rw [← Fintype.card_coe (Js s), ← ENat.card_eq_coe_fintype_card]
      exact ENat.card_le_card_of_injective hinj_JB_inj
    have hmin_ge : min (ENat.card (A s)) (K : ℕ∞) ≤ min (ENat.card B) (K : ℕ∞) := by
      rw [← hJs_min s]
      exact le_min hle_JB ((Nat.cast_le.mpr (hJs_le s)).trans (le_refl (K : ℕ∞)))
    have hmin_le : min (ENat.card B) (K : ℕ∞) ≤ min (ENat.card (A s)) (K : ℕ∞) :=
      min_le_min_right (K : ℕ∞) hle_AB
    change min (ENat.card (A s)) (K : ℕ∞) = min (ENat.card B) (K : ℕ∞)
    exact (le_antisymm hmin_le hmin_ge).symm

end BoundedFormula

namespace Formula

/-- **Cardinality-truncated Feferman–Vaught theorem** for first-order formulas. -/
theorem exists_fvCardDetermining.{u, v, uα, uι₁, uι₂, w₁, w₂}
    {L : Language.{u, v}} {α : Type uα} (φ : L.Formula α) :
    ∃ (m K : ℕ) (θ : Fin m → L.Formula α), 1 ≤ K ∧
      ∀ {ι₁ : Type uι₁} {ι₂ : Type uι₂} {M₁ : ι₁ → Type w₁} {M₂ : ι₂ → Type w₂}
        [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)]
        (v₁ : α → ∀ i, M₁ i) (v₂ : α → ∀ i, M₂ i),
        (∀ s : Fin m → Bool,
          min (ENat.card {i : ι₁ | ∀ j : Fin m,
            (θ j).Realize (fun a ↦ v₁ a i) ↔ s j = true}) (K : ℕ∞) =
          min (ENat.card {i : ι₂ | ∀ j : Fin m,
            (θ j).Realize (fun a ↦ v₂ a i) ↔ s j = true}) (K : ℕ∞)) →
        (φ.Realize v₁ ↔ φ.Realize v₂) := by
  obtain ⟨m, K, θ, hK, hdet⟩ := BoundedFormula.exists_fvCardDetermining φ
  refine ⟨m, K, θ, hK, fun {ι₁ ι₂ M₁ M₂} _ _ v₁ v₂ h ↦ ?_⟩
  simp only [_root_.FirstOrder.Language.Formula.Realize] at h ⊢
  refine hdet v₁ default v₂ default fun s ↦ ?_
  have h1 : ∀ i : ι₁, (fun r : Fin 0 ↦ (default : Fin 0 → ∀ k, M₁ k) r i) = default := fun _ ↦
    Unique.eq_default _
  have h2 : ∀ i : ι₂, (fun r : Fin 0 ↦ (default : Fin 0 → ∀ k, M₂ k) r i) = default := fun _ ↦
    Unique.eq_default _
  simpa only [h1, h2] using h s

/-- **Feferman–Vaught finite-subset theorem (Theorem 6.6) for first-order formulas**: for every
formula `φ : L.Formula α`, there exists `n : ℕ` such that whenever `φ` holds in `∀ i : ι, M i` at
`v`, there exists `J : Finset ι` with `J.card ≤ n` such that `φ` holds in `∀ i : J', M i.1` for
every subset `J' : Set ι` with `(J : Set ι) ⊆ J'`. -/
theorem exists_fefermanVaught_finiteSubset.{u, v, uα, uι, w}
    {L : Language.{u, v}} {α : Type uα} (φ : L.Formula α) :
    ∃ n : ℕ, ∀ {ι : Type uι} {M : ι → Type w} [∀ i, L.Structure (M i)] (v : α → ∀ i, M i),
      φ.Realize v →
      ∃ J : Finset ι, J.card ≤ n ∧
        ∀ J' : Set ι, (J : Set ι) ⊆ J' → φ.Realize (fun a (i : J') ↦ v a i.1) := by
  obtain ⟨n, hn⟩ := BoundedFormula.exists_fefermanVaught_finiteSubset φ
  refine ⟨n, fun {ι M} _ v hv ↦ ?_⟩
  obtain ⟨J, hJ, hsub⟩ := hn v default hv
  refine ⟨J, hJ, fun J' hJJ' ↦ ?_⟩
  have hdef : (default : Fin 0 → ∀ i : J', M i.1) =
      fun r (i : J') ↦ (default : Fin 0 → ∀ i, M i) r i.1 :=
    (Unique.eq_default _).symm
  simpa only [_root_.FirstOrder.Language.Formula.Realize, hdef] using hsub J' hJJ'

end Formula

namespace Sentence

/-- **Cardinality-truncated Feferman–Vaught theorem** for first-order sentences. -/
theorem exists_fvCardDetermining.{u, v, uι₁, uι₂, w₁, w₂}
    {L : Language.{u, v}} (φ : L.Sentence) :
    ∃ (m K : ℕ) (θ : Fin m → L.Sentence), 1 ≤ K ∧
      ∀ {ι₁ : Type uι₁} {ι₂ : Type uι₂} {M₁ : ι₁ → Type w₁} {M₂ : ι₂ → Type w₂}
        [∀ i, L.Structure (M₁ i)] [∀ i, L.Structure (M₂ i)],
        (∀ s : Fin m → Bool,
          min (ENat.card {i : ι₁ | ∀ j : Fin m, M₁ i ⊨ θ j ↔ s j = true}) (K : ℕ∞) =
          min (ENat.card {i : ι₂ | ∀ j : Fin m, M₂ i ⊨ θ j ↔ s j = true}) (K : ℕ∞)) →
        ((∀ i, M₁ i) ⊨ φ ↔ (∀ i, M₂ i) ⊨ φ) := by
  obtain ⟨m, K, θ, hK, hdet⟩ := Formula.exists_fvCardDetermining φ
  refine ⟨m, K, θ, hK, fun {ι₁ ι₂ M₁ M₂} _ _ h ↦ ?_⟩
  simp only [_root_.FirstOrder.Language.Sentence.Realize] at h ⊢
  refine hdet default default fun s ↦ ?_
  have h1 : ∀ i : ι₁, (fun a : Empty ↦ (default : Empty → ∀ k, M₁ k) a i) = default := fun _ ↦
    Unique.eq_default _
  have h2 : ∀ i : ι₂, (fun a : Empty ↦ (default : Empty → ∀ k, M₂ k) a i) = default := fun _ ↦
    Unique.eq_default _
  simpa only [h1, h2] using h s

/-- **Feferman–Vaught finite-subset theorem (Theorem 6.6) for first-order sentences**: for every
sentence `φ : L.Sentence`, there exists `n : ℕ` such that whenever `(∀ i : ι, M i) ⊨ φ`, there
exists a finite subset `J : Finset ι` with `J.card ≤ n` such that `(∀ i : J', M i.1) ⊨ φ` for
every subset `J' : Set ι` with `(J : Set ι) ⊆ J'`. -/
theorem exists_fefermanVaught_finiteSubset.{u, v, uι, w}
    {L : Language.{u, v}} (φ : L.Sentence) :
    ∃ n : ℕ, ∀ {ι : Type uι} (M : ι → Type w) [∀ i, L.Structure (M i)],
      (∀ i, M i) ⊨ φ →
      ∃ J : Finset ι, J.card ≤ n ∧
        ∀ J' : Set ι, (J : Set ι) ⊆ J' → (∀ i : J', M i.1) ⊨ φ := by
  obtain ⟨n, hn⟩ := Formula.exists_fefermanVaught_finiteSubset φ
  refine ⟨n, fun {ι} M _ hφ ↦ ?_⟩
  obtain ⟨J, hJ, hsub⟩ := hn (default : Empty → ∀ i, M i) hφ
  refine ⟨J, hJ, fun J' hJJ' ↦ ?_⟩
  have hdef : (default : Empty → ∀ i : J', M i.1) =
      fun a (i : J') ↦ (default : Empty → ∀ i, M i) a i.1 :=
    (Unique.eq_default _).symm
  simpa only [_root_.FirstOrder.Language.Sentence.Realize, hdef] using hsub J' hJJ'

/-- **Finset specialization of Feferman–Vaught Theorem 6.6** for first-order sentences: whenever
`(∀ i : ι, M i) ⊨ φ`, there exists `J : Finset ι` with `J.card ≤ n` such that
`(∀ i : J', M i.1) ⊨ φ` for every finite superset `J' : Finset ι` containing `J`. -/
theorem exists_fefermanVaught_finiteSubset_finset.{u, v, uι, w}
    {L : Language.{u, v}} (φ : L.Sentence) :
    ∃ n : ℕ, ∀ {ι : Type uι} (M : ι → Type w) [∀ i, L.Structure (M i)],
      (∀ i, M i) ⊨ φ →
      ∃ J : Finset ι, J.card ≤ n ∧
        ∀ J' : Finset ι, J ⊆ J' → (∀ i : J', M i.1) ⊨ φ := by
  obtain ⟨n, hn⟩ := exists_fefermanVaught_finiteSubset φ
  exact ⟨n, fun {ι} M _ hφ ↦
    let ⟨J, hJ, hsub⟩ := hn M hφ
    ⟨J, hJ, fun J' hJJ' ↦ hsub (J' : Set ι) (Finset.coe_subset.mpr hJJ')⟩⟩

end Sentence

end FefermanVaughtCard

section SharpnessWitness

/-- Non-vacuity and sharpness witness on the nontrivial ring `ZMod 2`: the sentence
`∃ x, x ≠ 0` holds in the infinite product `ℕ → ZMod 2`, persists on `{0}` and every superset
`J' ⊇ {0}`, yet fails on the empty subproduct `J' = ∅`, showing that `J` cannot in general be taken
empty. -/
theorem exists_fefermanVaught_finiteSubset_zmodTwo :
    let φ : Language.ring.Sentence := (∼((&0).bdEqual 0)).ex
    Nontrivial (ZMod 2) ∧
      @Sentence.Realize Language.ring (∀ _ : ℕ, ZMod 2)
        (@piStructure Language.ring ℕ (fun _ ↦ ZMod 2)
          fun _ ↦ (Ring.compatibleRingOfRing (ZMod 2)).toStructure) φ ∧
      (∀ J' : Set ℕ, ({0} : Set ℕ) ⊆ J' →
        @Sentence.Realize Language.ring (∀ _ : J', ZMod 2)
          (@piStructure Language.ring J' (fun _ ↦ ZMod 2)
            fun _ ↦ (Ring.compatibleRingOfRing (ZMod 2)).toStructure) φ) ∧
      ¬ @Sentence.Realize Language.ring (∀ _ : (∅ : Set ℕ), ZMod 2)
          (@piStructure Language.ring (∅ : Set ℕ) (fun _ ↦ ZMod 2)
            fun _ ↦ (Ring.compatibleRingOfRing (ZMod 2)).toStructure) φ := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  let φ : Language.ring.Sentence := (∼((&0).bdEqual 0)).ex
  have hiff : ∀ {ι : Type},
      (@Sentence.Realize Language.ring (∀ _ : ι, ZMod 2)
        (@piStructure Language.ring ι (fun _ ↦ ZMod 2)
          fun _ ↦ (Ring.compatibleRingOfRing (ZMod 2)).toStructure) φ) ↔
      ∃ x : ∀ _ : ι, ZMod 2, x ≠ 0 := by
    intro ι
    let _ : Language.ring.Structure (∀ _ : ι, ZMod 2) :=
      @piStructure Language.ring ι (fun _ ↦ ZMod 2)
        fun _ ↦ (Ring.compatibleRingOfRing (ZMod 2)).toStructure
    simp only [φ, _root_.FirstOrder.Language.Sentence.Realize,
      _root_.FirstOrder.Language.Formula.Realize,
      _root_.FirstOrder.Language.BoundedFormula.realize_ex,
      _root_.FirstOrder.Language.BoundedFormula.realize_not,
      _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual]
    refine exists_congr fun x ↦ ?_
    have hz : ∀ v : Empty ⊕ Fin 1 → ∀ _ : ι, ZMod 2,
        Term.realize v (0 : Language.ring.Term (Empty ⊕ Fin 1)) = 0 := fun v ↦ by
      rw [Ring.zero_def, Term.realize_constants]
      funext _i
      exact (Ring.compatibleRingOfRing (ZMod 2)).funMap_zero ![]
    dsimp only [Function.comp_apply]
    rw [Term.realize_var, Sum.elim_inr, hz]
    change ¬ (Fin.snoc default x : Fin 1 → ∀ _ : ι, ZMod 2) (Fin.last 0) =
      (0 : ∀ _ : ι, ZMod 2) ↔ x ≠ 0
    rw [Fin.snoc_last]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [hiff]
    exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0)⟩
  · intro J' h0J'
    rw [hiff]
    exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, h0J' rfl⟩)⟩
  · rw [hiff]
    rintro ⟨x, hx⟩
    exact hx (funext fun ⟨_, hi⟩ ↦ False.elim hi)

end SharpnessWitness

end PaperLib.FirstOrder.Language
