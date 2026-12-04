/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.JuntaDegree

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Difference-Basis Junta Polynomials and Low-Degree Coordinate Interpolation

This module develops shifted difference-basis representations for junta-degree-`d` functions
`(ι → ZMod s) → G` into arbitrary additive abelian groups `G` and proves the low-degree coordinate
interpolation theorem across star and matching coordinate identifications, strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Coding.diffJuntaMonomial`, `PaperLib.Coding.evalDiffJuntaPoly`: shifted difference-basis
  junta monomials `∏_{i ∈ L, a_i ≠ 0} (δ_{a_i}(x_i) - δ_{a_i}(x_{τ(i)})) · ∏_{i ∉ L, a_i ≠ 0}
  δ_{a_i}(x_i)` and their evaluation into `G`.

## Main results

- `PaperLib.Coding.hasJuntaDegreeLE_evalDiffJuntaPoly`,
  `PaperLib.Coding.hasJuntaDegreeLE_iff_exists_diffJuntaPoly`,
  `PaperLib.Coding.evalDiffJuntaPoly_eq_iff`: existence and uniqueness of the shifted
  difference-basis representation when `τ` maps `L` outside `L`.
- `PaperLib.Coding.diffJuntaMonomial_update_eq`, `PaperLib.Coding.evalDiffJuntaPoly_update`:
  projection of shifted difference-basis polynomials onto `{a | a h = 0}` under coordinate
  identification `x_h ← x_{τ(h)}`.
- `PaperLib.Coding.exists_hasJuntaDegreeLE_interpolating`: compatible junta-degree-`d` functions on
  `|L| > d` coordinate identifications `x_h = x_{τ(h)}` glue to a single junta-degree-`d` function.

## References

- E. Blais, J. Brody, and K. Matulef, *Property testing lower bounds via communication complexity*,
  Computational Complexity **21** (2012), no. 2, 311–358, doi:10.1007/s00037-012-0040-x.
- A. Bhattacharyya, S. Kopparty, G. Schoenebeck, M. Sudan, and D. Zuckerman, *Optimal testing of
  Reed–Muller codes*, 2010 IEEE 51st Annual Symposium on Foundations of Computer Science (FOCS),
  488–497, doi:10.1109/FOCS.2010.54.

## Tags

junta degree, difference basis, low-degree interpolation, property testing
-/

public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace PaperLib.Coding

universe u w

/-- Shifted difference-basis junta monomial associated with a subset `L_set : Finset ι` and target
map `τ : ι → ι`:
`∏_{i ∈ L_set, a_i ≠ 0} (δ_{a_i}(x_i) - δ_{a_i}(x_{τ(i)})) · ∏_{i ∉ L_set, a_i ≠ 0} δ_{a_i}(x_i)`.
-/
def diffJuntaMonomial {ι : Type u} {s : ℕ} [Fintype ι] [DecidableEq ι]
    (L_set : Finset ι) (τ : ι → ι) (a x : ι → ZMod s) : ℤ :=
  (∏ i ∈ L_set.filter (fun i ↦ a i ≠ 0),
    (kroneckerZMod (a i) (x i) - kroneckerZMod (a i) (x (τ i)))) *
  (∏ i ∈ (Finset.univ \ L_set).filter (fun i ↦ a i ≠ 0),
    kroneckerZMod (a i) (x i))

/-- Evaluate a degree-`≤ d` shifted difference-basis junta polynomial at `x`. -/
def evalDiffJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (L_set : Finset ι) (τ : ι → ι) (d : ℕ) (coeff : (ι → ZMod s) → G) (x : ι → ZMod s) : G :=
  ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
    diffJuntaMonomial L_set τ a x • coeff a

/-- Sum expansion of `evalDiffJuntaPoly L_set τ d coeff x` over `{a | zmodWeight a ≤ d}`. -/
theorem evalDiffJuntaPoly_eq_sum {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (L_set : Finset ι) (τ : ι → ι) (d : ℕ) (coeff : (ι → ZMod s) → G) (x : ι → ZMod s) :
    evalDiffJuntaPoly L_set τ d coeff x =
      ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
        diffJuntaMonomial L_set τ a x • coeff a := by
  unfold evalDiffJuntaPoly; rfl

/-- Coordinate weight inside `L_set`: `|{i ∈ L_set | a i ≠ 0}|`. -/
private def leftWeight {ι : Type u} {s : ℕ}
    (L_set : Finset ι) (a : ι → ZMod s) : ℕ :=
  (L_set.filter fun i ↦ a i ≠ 0).card

/-- Unitriangular expansion of `diffJuntaMonomial` in terms of `juntaMonomial` when `τ` maps
`L_set` outside `L_set`: for every `a` with `zmodWeight a ≤ d`, `diffJuntaMonomial L_set τ a`
equals `juntaMonomial a` plus an integer linear combination of `juntaMonomial b` with
`zmodWeight b ≤ d` and `leftWeight L_set b < leftWeight L_set a`. -/
private lemma diffJuntaMonomial_unitriangular {ι : Type u} {s : ℕ}
    [Fintype ι] [DecidableEq ι] [NeZero s]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    {d : ℕ} {a : ι → ZMod s} (had : zmodWeight a ≤ d) :
    ∃ c : (ι → ZMod s) → ℤ,
      ∀ x : ι → ZMod s,
        diffJuntaMonomial L_set τ a x =
          juntaMonomial a x +
            ∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦
              zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a),
              c b * juntaMonomial b x := by
  let A_L : Finset ι := L_set.filter fun i ↦ a i ≠ 0
  let A_R : Finset ι := (Finset.univ \ L_set).filter fun i ↦ a i ≠ 0
  have hA_card : A_L.card + A_R.card = zmodWeight a := by
    rw [zmodWeight_eq_card_filter]
    dsimp [A_L, A_R]
    have hunion : L_set.filter (fun i ↦ a i ≠ 0) ∪
        (Finset.univ \ L_set).filter (fun i ↦ a i ≠ 0) =
        Finset.univ.filter (fun i ↦ a i ≠ 0) := by
      ext i
      by_cases hi : i ∈ L_set <;> simp [hi]
    have hdisj : Disjoint (L_set.filter fun i ↦ a i ≠ 0)
        ((Finset.univ \ L_set).filter fun i ↦ a i ≠ 0) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let consistent (S : Finset ι) : Prop :=
    (∀ i ∈ A_L \ S, ∀ j ∈ A_R, τ i = j → a i = a j) ∧
    (∀ i₁ ∈ A_L \ S, ∀ i₂ ∈ A_L \ S, τ i₁ = τ i₂ → a i₁ = a i₂)
  classical
  let bOf (S : Finset ι) : ι → ZMod s := fun k ↦
    if k ∈ S then a k
    else if k ∈ A_R then a k
    else if hk : ∃ i ∈ A_L \ S, τ i = k then a hk.choose
    else 0
  have hterm_S : ∀ S ∈ A_L.powerset,
      ∀ x : ι → ZMod s,
        (∏ i ∈ S, kroneckerZMod (a i) (x i)) *
          (∏ i ∈ A_L \ S, (-kroneckerZMod (a i) (x (τ i)))) *
          (∏ j ∈ A_R, kroneckerZMod (a j) (x j)) =
        if consistent S then ((-1 : ℤ) ^ (A_L \ S).card) * juntaMonomial (bOf S) x else 0 := by
    intro S hS x
    have hSA : S ⊆ A_L := Finset.mem_powerset.mp hS
    have hneg_prod : (∏ i ∈ A_L \ S, (-kroneckerZMod (a i) (x (τ i)))) =
        ((-1 : ℤ) ^ (A_L \ S).card) * ∏ i ∈ A_L \ S, kroneckerZMod (a i) (x (τ i)) := by
      conv_lhs =>
        arg 2; ext i
        rw [show -kroneckerZMod (a i) (x (τ i)) = (-1 : ℤ) * kroneckerZMod (a i) (x (τ i)) by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg_prod]
    have hprod_cond :
        (∏ i ∈ S, kroneckerZMod (a i) (x i)) *
          (∏ i ∈ A_L \ S, kroneckerZMod (a i) (x (τ i))) *
          (∏ j ∈ A_R, kroneckerZMod (a j) (x j)) =
        if (∀ i ∈ S, x i = a i) ∧ (∀ i ∈ A_L \ S, x (τ i) = a i) ∧ (∀ j ∈ A_R, x j = a j)
        then 1 else 0 := by
      have hp1 : (∏ i ∈ S, kroneckerZMod (a i) (x i)) = if ∀ i ∈ S, x i = a i then 1 else 0 := by
        by_cases h1 : ∀ i ∈ S, x i = a i
        · simp only [eq_true h1, ↓reduceIte]
          exact Finset.prod_eq_one fun i hi ↦ kroneckerZMod_eq_one_of_eq (h1 i hi)
        · simp only [eq_false h1, ↓reduceIte]; push Not at h1; obtain ⟨i, hi, hne⟩ := h1
          exact Finset.prod_eq_zero hi (kroneckerZMod_eq_zero_of_ne hne)
      have hp2 : (∏ i ∈ A_L \ S, kroneckerZMod (a i) (x (τ i))) =
          if ∀ i ∈ A_L \ S, x (τ i) = a i then 1 else 0 := by
        by_cases h2 : ∀ i ∈ A_L \ S, x (τ i) = a i
        · simp only [eq_true h2, ↓reduceIte]
          exact Finset.prod_eq_one fun i hi ↦ kroneckerZMod_eq_one_of_eq (h2 i hi)
        · simp only [eq_false h2, ↓reduceIte]; push Not at h2; obtain ⟨i, hi, hne⟩ := h2
          exact Finset.prod_eq_zero hi (kroneckerZMod_eq_zero_of_ne hne)
      have hp3 : (∏ j ∈ A_R, kroneckerZMod (a j) (x j)) =
          if ∀ j ∈ A_R, x j = a j then 1 else 0 := by
        by_cases h3 : ∀ j ∈ A_R, x j = a j
        · simp only [eq_true h3, ↓reduceIte]
          exact Finset.prod_eq_one fun j hj ↦ kroneckerZMod_eq_one_of_eq (h3 j hj)
        · simp only [eq_false h3, ↓reduceIte]; push Not at h3; obtain ⟨j, hj, hne⟩ := h3
          exact Finset.prod_eq_zero hj (kroneckerZMod_eq_zero_of_ne hne)
      rw [hp1, hp2, hp3]
      have hmul_ite : ∀ (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃],
          (if P₁ then (1 : ℤ) else 0) * (if P₂ then 1 else 0) * (if P₃ then 1 else 0) =
            if P₁ ∧ P₂ ∧ P₃ then 1 else 0 := by
        intro P₁ P₂ P₃ _ _ _
        by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp [h1, h2, h3]
      exact hmul_ite _ _ _
    have harrange : (∏ i ∈ S, kroneckerZMod (a i) (x i)) *
          (((-1 : ℤ) ^ (A_L \ S).card) * ∏ i ∈ A_L \ S, kroneckerZMod (a i) (x (τ i))) *
          (∏ j ∈ A_R, kroneckerZMod (a j) (x j)) =
        ((-1 : ℤ) ^ (A_L \ S).card) *
          ((∏ i ∈ S, kroneckerZMod (a i) (x i)) *
            (∏ i ∈ A_L \ S, kroneckerZMod (a i) (x (τ i))) *
            (∏ j ∈ A_R, kroneckerZMod (a j) (x j))) := by ring
    rw [harrange, hprod_cond]
    by_cases hcons : consistent S
    · simp only [hcons, ↓reduceIte, juntaMonomial_eq_ite]
      congr 1
      have hiff : ((∀ i ∈ S, x i = a i) ∧ (∀ i ∈ A_L \ S, x (τ i) = a i) ∧
            (∀ j ∈ A_R, x j = a j)) ↔
          (∀ k, bOf S k ≠ 0 → x k = bOf S k) := by
        constructor
        · rintro ⟨h1, h2, h3⟩ k hbk
          dsimp [bOf] at hbk ⊢
          split_ifs at hbk ⊢ with hkS hkR hkτ
          · exact h1 k hkS
          · exact h3 k hkR
          · obtain ⟨hi_mem, hτi⟩ := hkτ.choose_spec
            have hx_eq := h2 hkτ.choose hi_mem
            rwa [hτi] at hx_eq
          · exact False.elim (hbk rfl)
        · intro hall
          refine ⟨fun i hiS ↦ ?_, fun i hi_diff ↦ ?_, fun j hjR ↦ ?_⟩
          · have hai : a i ≠ 0 := (Finset.mem_filter.mp (hSA hiS)).2
            have hb : bOf S i = a i := by simp [bOf, hiS]
            simpa [hb] using hall i (hb.symm ▸ hai)
          · have hiL : i ∈ L_set := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi_diff).1).1
            have hτ_not_L : τ i ∉ L_set := hτ i hiL
            have hτ_not_S : τ i ∉ S := fun h ↦ hτ_not_L (Finset.mem_filter.mp (hSA h)).1
            have hai : a i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi_diff).1).2
            by_cases hτR : τ i ∈ A_R
            · have ha_eq : a i = a (τ i) := hcons.1 i hi_diff (τ i) hτR rfl
              have hb : bOf S (τ i) = a (τ i) := by simp [bOf, hτ_not_S, hτR]
              rw [ha_eq]
              simpa [hb] using hall (τ i) (hb.symm ▸ ha_eq ▸ hai)
            · have hex : ∃ i' ∈ A_L \ S, τ i' = τ i := ⟨i, hi_diff, rfl⟩
              have ha_eq : a hex.choose = a i :=
                hcons.2 hex.choose hex.choose_spec.1 i hi_diff hex.choose_spec.2
              have hb : bOf S (τ i) = a i := by
                dsimp only [bOf]
                simp only [hτ_not_S, hτR, hex, ↓reduceIte, ↓reduceDIte, ha_eq]
              simpa [hb] using hall (τ i) (hb.symm ▸ hai)
          · have hj_not_L : j ∉ L_set :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hjR).1).2
            have hj_not_S : j ∉ S := fun h ↦ hj_not_L (Finset.mem_filter.mp (hSA h)).1
            have haj : a j ≠ 0 := (Finset.mem_filter.mp hjR).2
            have hb : bOf S j = a j := by simp [bOf, hj_not_S, hjR]
            simpa [hb] using hall j (hb.symm ▸ haj)
      by_cases hc : (∀ i ∈ S, x i = a i) ∧ (∀ i ∈ A_L \ S, x (τ i) = a i) ∧
          (∀ j ∈ A_R, x j = a j)
      · simp only [eq_true hc, eq_true (hiff.mp hc), ↓reduceIte]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ↓reduceIte]
    · have hnot_c : ¬ ((∀ i ∈ S, x i = a i) ∧ (∀ i ∈ A_L \ S, x (τ i) = a i) ∧
          (∀ j ∈ A_R, x j = a j)) := by
        rintro ⟨_, h2, h3⟩
        apply hcons
        refine ⟨fun i hi j hj hτij ↦ ?_, fun i₁ hi₁ i₂ hi₂ hτ12 ↦ ?_⟩
        · rw [← h2 i hi, ← h3 j hj, hτij]
        · rw [← h2 i₁ hi₁, ← h2 i₂ hi₂, hτ12]
      simp only [eq_false hcons, eq_false hnot_c, ↓reduceIte, mul_zero]
  have hbOf_props : ∀ S ∈ A_L.powerset, S ≠ A_L →
      zmodWeight (bOf S) ≤ d ∧ leftWeight L_set (bOf S) < leftWeight L_set a := by
    intro S hS hne
    have hSA : S ⊆ A_L := Finset.mem_powerset.mp hS
    have hssub : S ⊂ A_L := Finset.ssubset_iff_subset_ne.mpr ⟨hSA, hne⟩
    have hleft : L_set.filter (fun k ↦ bOf S k ≠ 0) = S := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hkL, hbk⟩
        by_contra hkS
        have hkR : k ∉ A_R := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hkL
        have hkτ : ¬ ∃ i ∈ A_L \ S, τ i = k := by
          rintro ⟨i, hi, rfl⟩
          exact hτ i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1 hkL
        dsimp only [bOf] at hbk
        simp only [hkS, hkR, hkτ, ↓reduceIte, ↓reduceDIte] at hbk
        exact hbk rfl
      · intro hkS
        have hkA := hSA hkS
        refine ⟨(Finset.mem_filter.mp hkA).1, ?_⟩
        simp [bOf, hkS, (Finset.mem_filter.mp hkA).2]
    have hsupp_sub :
        Finset.univ.filter (fun k : ι ↦ bOf S k ≠ 0) ⊆ S ∪ A_R ∪ (A_L \ S).image τ := by
      intro k hk
      have hbk : bOf S k ≠ 0 := (Finset.mem_filter.mp hk).2
      dsimp [bOf] at hbk
      split_ifs at hbk with hkS hkR hkτ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hkS)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hkR)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨hkτ.choose, hkτ.choose_spec.1, hkτ.choose_spec.2⟩)
      · exact False.elim (hbk rfl)
    have hwt_le : zmodWeight (bOf S) ≤ d := by
      rw [zmodWeight_eq_card_filter]
      calc (Finset.univ.filter fun k : ι ↦ bOf S k ≠ 0).card
        _ ≤ (S ∪ A_R ∪ (A_L \ S).image τ).card := Finset.card_le_card hsupp_sub
        _ ≤ (S ∪ A_R).card + ((A_L \ S).image τ).card := Finset.card_union_le _ _
        _ ≤ S.card + A_R.card + (A_L \ S).card := by
            have h1 := Finset.card_union_le S A_R
            have h2 := Finset.card_image_le (f := τ) (s := A_L \ S)
            omega
        _ = A_L.card + A_R.card := by
            have := Finset.card_sdiff_add_card_eq_card hSA
            omega
        _ = zmodWeight a := hA_card
        _ ≤ d := had
    refine ⟨hwt_le, ?_⟩
    unfold leftWeight
    rw [hleft]
    exact Finset.card_lt_card hssub
  have hbOf_top : bOf A_L = a := by
    ext k
    dsimp [bOf]
    by_cases hkL : k ∈ L_set
    · by_cases hak : a k ≠ 0
      · have hkAL : k ∈ A_L := Finset.mem_filter.mpr ⟨hkL, hak⟩
        simp [hkAL]
      · push Not at hak
        have hkAL : k ∉ A_L := fun h ↦ (Finset.mem_filter.mp h).2 hak
        have hkAR : k ∉ A_R := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hkL
        simp [hkAL, hkAR, hak]
    · have hkAL : k ∉ A_L := fun h ↦ hkL (Finset.mem_filter.mp h).1
      by_cases hak : a k ≠ 0
      · have hkAR : k ∈ A_R :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkL⟩, hak⟩
        simp [hkAL, hkAR]
      · push Not at hak
        have hkAR : k ∉ A_R := fun h ↦ (Finset.mem_filter.mp h).2 hak
        simp [hkAL, hkAR, hak]
  let P_proper := A_L.powerset.erase A_L
  refine ⟨fun b ↦ ∑ S ∈ P_proper.filter (fun S ↦ consistent S ∧ bOf S = b),
      (-1 : ℤ) ^ (A_L \ S).card, fun x ↦ ?_⟩
  have hprod_expand :
      (∏ i ∈ A_L, (kroneckerZMod (a i) (x i) - kroneckerZMod (a i) (x (τ i)))) =
      ∑ S ∈ A_L.powerset,
        (∏ i ∈ S, kroneckerZMod (a i) (x i)) *
        (∏ i ∈ A_L \ S, (-kroneckerZMod (a i) (x (τ i)))) := by
    conv_lhs =>
      arg 2; ext i
      rw [sub_eq_add_neg]
    exact Finset.prod_add (fun i ↦ kroneckerZMod (a i) (x i))
      (fun i ↦ -kroneckerZMod (a i) (x (τ i))) A_L
  unfold diffJuntaMonomial
  change (∏ i ∈ A_L, (kroneckerZMod (a i) (x i) - kroneckerZMod (a i) (x (τ i)))) *
      (∏ j ∈ A_R, kroneckerZMod (a j) (x j)) = _
  rw [hprod_expand, Finset.sum_mul]
  have hAL_mem : A_L ∈ A_L.powerset := Finset.mem_powerset.mpr Subset.rfl
  rw [← Finset.add_sum_erase _ _ hAL_mem]
  congr 1
  · have hcons_top : consistent A_L :=
      ⟨fun i hi ↦ False.elim ((Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi).1),
       fun i₁ hi₁ ↦ False.elim ((Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₁).1)⟩
    rw [hterm_S A_L hAL_mem x]
    simp [hcons_top, hbOf_top]
  · trans (∑ S ∈ P_proper.filter consistent,
        ((-1 : ℤ) ^ (A_L \ S).card) * juntaMonomial (bOf S) x)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      exact hterm_S S (Finset.mem_of_mem_erase hS) x
    · symm
      let B_low := Finset.univ.filter fun b : ι → ZMod s ↦
        zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a
      have hmaps : ∀ S ∈ P_proper.filter consistent, bOf S ∈ B_low := by
        intro S hS
        have hS_er : S ∈ P_proper := (Finset.mem_filter.mp hS).1
        have hprops := hbOf_props S (Finset.mem_of_mem_erase hS_er) (Finset.ne_of_mem_erase hS_er)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprops⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      have hfilt_eq : (P_proper.filter consistent).filter (fun S ↦ bOf S = b) =
          P_proper.filter (fun S ↦ consistent S ∧ bOf S = b) := by
        ext S; simp [Finset.mem_filter, and_assoc]
      rw [← hfilt_eq]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_filter.mp hS).2]

/-- Every shifted difference-basis junta polynomial of degree at most `d` (with `τ` mapping `L_set`
outside `L_set`) has `HasJuntaDegreeLE d`. -/
theorem hasJuntaDegreeLE_evalDiffJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    (d : ℕ) (coeff : (ι → ZMod s) → G) :
    HasJuntaDegreeLE d (evalDiffJuntaPoly L_set τ d coeff) := by
  have hfun : evalDiffJuntaPoly L_set τ d coeff =
      ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
        fun x ↦ diffJuntaMonomial L_set τ a x • coeff a := by
    ext x; simp [evalDiffJuntaPoly]
  rw [hfun]
  refine HasJuntaDegreeLE.sum _ _ fun a ha ↦ ?_
  obtain ⟨c, hc⟩ := diffJuntaMonomial_unitriangular hτ (Finset.mem_filter.mp ha).2
  have hterm_eq : (fun x ↦ diffJuntaMonomial L_set τ a x • coeff a) =
      (fun x ↦ juntaMonomial a x • coeff a) +
      ∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦
          zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a),
        fun x ↦ juntaMonomial b x • (c b • coeff a) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, hc x, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (c b), ← mul_smul]
  rw [hterm_eq]
  have hmon_junta : ∀ (b : ι → ZMod s) (hb : zmodWeight b ≤ d) (g : G),
      HasJuntaDegreeLE d (fun x ↦ juntaMonomial b x • g) := by
    intro b hb g
    have heq : (fun x ↦ juntaMonomial b x • g) =
        evalJuntaPoly d (fun u ↦ if u = b then g else 0) := by
      ext x
      rw [evalJuntaPoly_eq_sum, Finset.sum_eq_single b]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩))
    rw [heq]
    exact hasJuntaDegreeLE_evalJuntaPoly d _
  refine (hmon_junta a (Finset.mem_filter.mp ha).2 (coeff a)).add ?_
  exact HasJuntaDegreeLE.sum _ _ fun b hb ↦
    hmon_junta b (Finset.mem_filter.mp hb).2.1 (c b • coeff a)

/-- Existence of shifted difference-basis representation: when `τ` maps `L_set` outside `L_set`,
`HasJuntaDegreeLE d f` holds iff `f = evalDiffJuntaPoly L_set τ d coeff` for some `coeff`. -/
theorem hasJuntaDegreeLE_iff_exists_diffJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    (d : ℕ) (f : (ι → ZMod s) → G) :
    HasJuntaDegreeLE d f ↔ ∃ coeff : (ι → ZMod s) → G, evalDiffJuntaPoly L_set τ d coeff = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨coeff, hcoeff⟩ ↦ hcoeff ▸ hasJuntaDegreeLE_evalDiffJuntaPoly hτ d coeff⟩
  have hsingle : ∀ (m : ℕ) (a : ι → ZMod s),
      zmodWeight a ≤ d → leftWeight L_set a = m → ∀ g : G,
      ∃ coeff : (ι → ZMod s) → G,
        evalDiffJuntaPoly L_set τ d coeff = fun x ↦ juntaMonomial a x • g := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro a had hm g
        obtain ⟨c, hc⟩ := diffJuntaMonomial_unitriangular hτ had
        let B_low := Finset.univ.filter fun b : ι → ZMod s ↦
          zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a
        have hih_b : ∀ b ∈ B_low,
            ∃ cb : (ι → ZMod s) → G,
              evalDiffJuntaPoly L_set τ d cb = fun x ↦ juntaMonomial b x • (c b • g) := by
          intro b hb
          rcases (Finset.mem_filter.mp hb).2 with ⟨hbd, hlt⟩
          exact ih (leftWeight L_set b) (hm ▸ hlt) b hbd rfl (c b • g)
        choose cb hcb using hih_b
        let coeff_top : (ι → ZMod s) → G := fun u ↦ if u = a then g else 0
        let coeff_res : (ι → ZMod s) → G := fun u ↦
          coeff_top u - ∑ b ∈ B_low.attach, cb b.1 b.2 u
        refine ⟨coeff_res, ?_⟩
        ext x
        have heval_top : evalDiffJuntaPoly L_set τ d coeff_top x =
            diffJuntaMonomial L_set τ a x • g := by
          unfold evalDiffJuntaPoly
          rw [Finset.sum_eq_single a]
          · simp [coeff_top]
          · intro u _ hne; simp [coeff_top, hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, had⟩))
        have heval_lin : evalDiffJuntaPoly L_set τ d coeff_res x =
            evalDiffJuntaPoly L_set τ d coeff_top x -
              ∑ b ∈ B_low.attach, evalDiffJuntaPoly L_set τ d (cb b.1 b.2) x := by
          unfold evalDiffJuntaPoly
          simp only [coeff_res, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
          congr 1
          exact Finset.sum_comm
        rw [heval_lin, heval_top]
        have hsum_att : (∑ b ∈ B_low.attach, evalDiffJuntaPoly L_set τ d (cb b.1 b.2) x) =
            ∑ b ∈ B_low, juntaMonomial b x • (c b • g) := by
          conv_lhs =>
            arg 2; ext b
            rw [hcb b.1 b.2]
          exact Finset.sum_attach B_low (fun b ↦ juntaMonomial b x • (c b • g))
        rw [hsum_att, hc x, add_smul, Finset.sum_smul]
        have hrew : (∑ b ∈ B_low, (c b * juntaMonomial b x) • g) =
            ∑ b ∈ B_low, juntaMonomial b x • (c b • g) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_comm (c b), mul_smul]
        rw [hrew, add_sub_cancel_right]
  rw [← evalJuntaPoly_juntaPolyCoeff hf]
  let V_d := Finset.univ.filter fun a : ι → ZMod s ↦ zmodWeight a ≤ d
  have hall : ∀ a ∈ V_d, ∃ ca : (ι → ZMod s) → G,
      evalDiffJuntaPoly L_set τ d ca = fun x ↦ juntaMonomial a x • juntaPolyCoeff f a :=
    fun a ha ↦ hsingle (leftWeight L_set a) a (Finset.mem_filter.mp ha).2 rfl (juntaPolyCoeff f a)
  choose ca hca using hall
  refine ⟨fun u ↦ ∑ a ∈ V_d.attach, ca a.1 a.2 u, ?_⟩
  ext x
  rw [evalDiffJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    change evalDiffJuntaPoly L_set τ d (ca a.1 a.2) x
    rw [hca a.1 a.2]
  exact Finset.sum_attach V_d (fun a ↦ juntaMonomial a x • juntaPolyCoeff f a)

/-- Uniqueness of shifted difference-basis representation: when `τ` maps `L_set` outside `L_set`,
two degree-`≤ d` shifted difference-basis polynomials agree iff their coefficients agree on all `a`
with `zmodWeight a ≤ d`. -/
theorem evalDiffJuntaPoly_eq_iff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    (d : ℕ) (c₁ c₂ : (ι → ZMod s) → G) :
    evalDiffJuntaPoly L_set τ d c₁ = evalDiffJuntaPoly L_set τ d c₂ ↔
      ∀ a : ι → ZMod s, zmodWeight a ≤ d → c₁ a = c₂ a := by
  classical
  constructor
  · intro hEq
    let g : (ι → ZMod s) → G := fun a ↦ c₁ a - c₂ a
    have hg0 : evalDiffJuntaPoly L_set τ d g = 0 := by
      ext x
      have hx := congrFun hEq x
      unfold evalDiffJuntaPoly at hx ⊢
      simp only [g, smul_sub, Finset.sum_sub_distrib, hx, sub_self, Pi.zero_apply]
    suffices hzero : ∀ a : ι → ZMod s, zmodWeight a ≤ d → g a = 0 by
      intro a ha
      exact sub_eq_zero.mp (hzero a ha)
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀_wt, ha₀_ne⟩ := hnot
    let S_nz := Finset.univ.filter fun a : ι → ZMod s ↦ zmodWeight a ≤ d ∧ g a ≠ 0
    have hS_ne : S_nz.Nonempty :=
      ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_wt, ha₀_ne⟩⟩
    obtain ⟨a_star, ha_star_mem, ha_star_max⟩ :=
      Finset.exists_max_image S_nz (leftWeight L_set) hS_ne
    rcases (Finset.mem_filter.mp ha_star_mem).2 with ⟨ha_star_wt, ha_star_ne⟩
    let V_d := Finset.univ.filter fun a : ι → ZMod s ↦ zmodWeight a ≤ d
    have hexp : ∀ a ∈ V_d, ∃ c : (ι → ZMod s) → ℤ,
        ∀ x : ι → ZMod s,
          diffJuntaMonomial L_set τ a x =
            juntaMonomial a x +
              ∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦
                zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a),
                c b * juntaMonomial b x :=
      fun a ha ↦ diffJuntaMonomial_unitriangular hτ (Finset.mem_filter.mp ha).2
    choose c_mat hc_mat using hexp
    let h_coeff : (ι → ZMod s) → G := fun u ↦
      g u + ∑ a ∈ V_d.attach.filter (fun a ↦ leftWeight L_set u < leftWeight L_set a.1),
        c_mat a.1 a.2 u • g a.1
    have heq_std : evalDiffJuntaPoly L_set τ d g = evalJuntaPoly d h_coeff := by
      ext x
      rw [evalDiffJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
      change ∑ a ∈ V_d, diffJuntaMonomial L_set τ a x • g a =
        ∑ u ∈ V_d, juntaMonomial u x • h_coeff u
      rw [← Finset.sum_attach V_d (fun a ↦ diffJuntaMonomial L_set τ a x • g a)]
      conv_lhs =>
        arg 2; ext a
        rw [hc_mat a.1 a.2 x, add_smul, Finset.sum_smul]
      rw [Finset.sum_add_distrib, Finset.sum_attach V_d (fun a ↦ juntaMonomial a x • g a)]
      dsimp [h_coeff]
      simp only [smul_add, Finset.sum_add_distrib]
      congr 1
      trans (∑ a ∈ V_d.attach, ∑ u ∈ V_d.filter (fun u ↦ leftWeight L_set u < leftWeight L_set a.1),
          juntaMonomial u x • (c_mat a.1 a.2 u • g a.1))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hf_eq : Finset.univ.filter (fun b : ι → ZMod s ↦
            zmodWeight b ≤ d ∧ leftWeight L_set b < leftWeight L_set a.1) =
            V_d.filter (fun u ↦ leftWeight L_set u < leftWeight L_set a.1) := by
          ext b; simp [V_d, Finset.mem_filter]
        rw [hf_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_comm (c_mat a.1 a.2 u), mul_smul]
      · simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> simp
    rw [heq_std] at hg0
    have hcoeff_zero : h_coeff a_star = 0 :=
      (evalJuntaPoly_eq_iff d h_coeff (fun _ ↦ 0)).mp
        (by rw [hg0, evalJuntaPoly_zero_coeff]) a_star ha_star_wt
    have hsum_zero : (∑ a ∈ V_d.attach.filter
        (fun a ↦ leftWeight L_set a_star < leftWeight L_set a.1),
        c_mat a.1 a.2 a_star • g a.1) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hlt : leftWeight L_set a_star < leftWeight L_set a.1 := (Finset.mem_filter.mp ha).2
      have hga0 : g a.1 = 0 := by
        by_contra hne_a
        have hmem_S : a.1 ∈ S_nz :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.2).2, hne_a⟩
        exact not_le_of_gt hlt (ha_star_max a.1 hmem_S)
      rw [hga0, smul_zero]
    dsimp [h_coeff] at hcoeff_zero
    rw [hsum_zero, add_zero] at hcoeff_zero
    exact ha_star_ne hcoeff_zero
  · intro hEq
    ext x
    unfold evalDiffJuntaPoly
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hEq a (Finset.mem_filter.mp ha).2]

/-- Behavior of `diffJuntaMonomial` under setting coordinate `h ∈ L_set` equal to `x (τ h)`:
if `a h = 0`, it is unchanged; if `a h ≠ 0`, it vanishes. -/
theorem diffJuntaMonomial_update_eq {ι : Type u} {s : ℕ}
    [Fintype ι] [DecidableEq ι]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    {h : ι} (hh : h ∈ L_set) (a x : ι → ZMod s) :
    diffJuntaMonomial L_set τ a (Function.update x h (x (τ h))) =
      if a h = 0 then diffJuntaMonomial L_set τ a x else 0 := by
  unfold diffJuntaMonomial
  have hy_out : ∀ j ∉ L_set, Function.update x h (x (τ h)) j = x j := fun j hj ↦
    Function.update_of_ne (fun heq : j = h ↦ hj (by rw [heq]; exact hh)) _ _
  have hprod_R : (∏ i ∈ (Finset.univ \ L_set).filter (fun i ↦ a i ≠ 0),
      kroneckerZMod (a i) (Function.update x h (x (τ h)) i)) =
      ∏ i ∈ (Finset.univ \ L_set).filter (fun i ↦ a i ≠ 0), kroneckerZMod (a i) (x i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ L_set := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
    rw [hy_out i hi_not]
  rw [hprod_R]
  by_cases hah : a h = 0
  · simp only [hah, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hiL, hai_ne⟩
    have hih : i ≠ h := fun heq ↦ hai_ne (heq ▸ hah)
    have hyi : Function.update x h (x (τ h)) i = x i := Function.update_of_ne hih _ _
    have hyτ : Function.update x h (x (τ h)) (τ i) = x (τ i) := hy_out (τ i) (hτ i hiL)
    rw [hyi, hyτ]
  · simp only [hah, ↓reduceIte]
    have hmem : h ∈ L_set.filter (fun i ↦ a i ≠ 0) := Finset.mem_filter.mpr ⟨hh, hah⟩
    have hzero : kroneckerZMod (a h) (Function.update x h (x (τ h)) h) -
        kroneckerZMod (a h) (Function.update x h (x (τ h)) (τ h)) = 0 := by
      have hyh : Function.update x h (x (τ h)) h = x (τ h) := Function.update_self h (x (τ h)) x
      have hyτh : Function.update x h (x (τ h)) (τ h) = x (τ h) := hy_out (τ h) (hτ h hh)
      rw [hyh, hyτh, sub_self]
    rw [Finset.prod_eq_zero hmem hzero, zero_mul]

/-- Evaluating `evalDiffJuntaPoly L_set τ d coeff` at `Function.update x h (x (τ h))` (`h ∈ L_set`)
projects onto coefficients with `a h = 0`. -/
theorem evalDiffJuntaPoly_update {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    {h : ι} (hh : h ∈ L_set) (d : ℕ) (coeff : (ι → ZMod s) → G) (x : ι → ZMod s) :
    evalDiffJuntaPoly L_set τ d coeff (Function.update x h (x (τ h))) =
      evalDiffJuntaPoly L_set τ d (fun a ↦ if a h = 0 then coeff a else 0) x := by
  unfold evalDiffJuntaPoly
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diffJuntaMonomial_update_eq hτ hh a x]
  by_cases hah : a h = 0 <;> simp [hah]

/-- **Unified low-degree junta interpolation theorem**: let `L_set : Finset ι` have cardinality
`d < L_set.card`, and let `τ : ι → ι` satisfy `∀ i ∈ L_set, τ i ∉ L_set`. Suppose for each
`h ∈ L_set` we have a function `P_h h : (ι → ZMod s) → G` of junta-degree at most `d` that does not
depend on coordinate `h` (`DependsOn (P_h h) ({h}ᶜ)`) and satisfies pairwise restriction
compatibility `P_h h (Function.update x h' (x (τ h'))) = P_h h' (Function.update x h (x (τ h)))` for
all `h, h' ∈ L_set` (`h ≠ h'`) and `x`. Then there exists `P : (ι → ZMod s) → G` of junta-degree at
most `d` such that `P (Function.update x h (x (τ h))) = P_h h x` for every `h ∈ L_set` and `x`. -/
theorem exists_hasJuntaDegreeLE_interpolating {ι : Type u} {s : ℕ} {G : Type w}
    [Finite ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {L_set : Finset ι} {τ : ι → ι} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    {d : ℕ} (hd : d < L_set.card)
    (P_h : ι → (ι → ZMod s) → G)
    (hdeg : ∀ h ∈ L_set, HasJuntaDegreeLE d (P_h h))
    (hindep : ∀ h ∈ L_set, DependsOn (P_h h) ({h}ᶜ : Set ι))
    (hcompat : ∀ h ∈ L_set, ∀ h' ∈ L_set, h ≠ h' → ∀ x : ι → ZMod s,
      P_h h (Function.update x h' (x (τ h'))) =
        P_h h' (Function.update x h (x (τ h)))) :
    ∃ P : (ι → ZMod s) → G,
      HasJuntaDegreeLE d P ∧
      ∀ h ∈ L_set, ∀ x : ι → ZMod s,
        P (Function.update x h (x (τ h))) = P_h h x := by
  cases nonempty_fintype ι
  have hex_c : ∀ h ∈ L_set, ∃ c : (ι → ZMod s) → G, evalDiffJuntaPoly L_set τ d c = P_h h :=
    fun h hh ↦ (hasJuntaDegreeLE_iff_exists_diffJuntaPoly hτ d (P_h h)).mp (hdeg h hh)
  choose g_h hg_h using hex_c
  have hg_vanish : ∀ (h : ι) (hh : h ∈ L_set) (a : ι → ZMod s),
      zmodWeight a ≤ d → a h ≠ 0 → g_h h hh a = 0 := by
    intro h hh a had hah
    have hinv : evalDiffJuntaPoly L_set τ d (g_h h hh) =
        evalDiffJuntaPoly L_set τ d (fun b ↦ if b h = 0 then g_h h hh b else 0) := by
      ext x
      rw [← evalDiffJuntaPoly_update hτ hh d (g_h h hh) x, hg_h h hh]
      symm
      exact hindep h hh fun i hi ↦ by
        have hih : i ≠ h := Set.mem_compl_singleton_iff.mp hi
        exact Function.update_of_ne hih (x (τ h)) x
    have hcoeff := (evalDiffJuntaPoly_eq_iff hτ d _ _).mp hinv a had
    simpa [hah] using hcoeff
  have hg_consist : ∀ (h : ι) (hh : h ∈ L_set) (h' : ι) (hh' : h' ∈ L_set) (a : ι → ZMod s),
      zmodWeight a ≤ d → a h = 0 → a h' = 0 → g_h h hh a = g_h h' hh' a := by
    intro h hh h' hh' a had hah hah'
    by_cases heq : h = h'
    · subst heq; rfl
    · have hfunc_eq :
          evalDiffJuntaPoly L_set τ d (fun b ↦ if b h' = 0 then g_h h hh b else 0) =
          evalDiffJuntaPoly L_set τ d (fun b ↦ if b h = 0 then g_h h' hh' b else 0) := by
        ext x
        rw [← evalDiffJuntaPoly_update hτ hh' d (g_h h hh) x,
          ← evalDiffJuntaPoly_update hτ hh d (g_h h' hh') x,
          hg_h h hh, hg_h h' hh']
        exact hcompat h hh h' hh' heq x
      have hcoeff := (evalDiffJuntaPoly_eq_iff hτ d _ _).mp hfunc_eq a had
      simpa [hah, hah'] using hcoeff
  have hex_zero : ∀ a : ι → ZMod s, zmodWeight a ≤ d → ∃ h₀ ∈ L_set, a h₀ = 0 := by
    intro a had
    by_contra hall_nz
    push Not at hall_nz
    have hsub : L_set ⊆ Finset.univ.filter (fun i : ι ↦ a i ≠ 0) :=
      fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ h, hall_nz h hh⟩
    have hcard : L_set.card ≤ zmodWeight a := by
      rw [zmodWeight_eq_card_filter]
      exact Finset.card_le_card hsub
    omega
  let g_global : (ι → ZMod s) → G := fun a ↦
    if had : zmodWeight a ≤ d then
      let h₀ := (hex_zero a had).choose
      let hh₀ := (hex_zero a had).choose_spec.1
      g_h h₀ hh₀ a
    else 0
  refine ⟨evalDiffJuntaPoly L_set τ d g_global,
    hasJuntaDegreeLE_evalDiffJuntaPoly hτ d g_global, fun h hh x ↦ ?_⟩
  rw [evalDiffJuntaPoly_update hτ hh d g_global x, ← hg_h h hh]
  refine congrFun ((evalDiffJuntaPoly_eq_iff hτ d _ _).mpr ?_) x
  intro a had
  by_cases hah : a h = 0
  · simp only [hah, ↓reduceIte, g_global, had, ↓reduceDIte]
    exact hg_consist _ _ h hh a had (hex_zero a had).choose_spec.2 hah
  · simp only [hah, ↓reduceIte]
    exact (hg_vanish h hh a had hah).symm

-- Sanity witness: a degree-1 difference-basis polynomial on `(Fin 3 → ZMod 3) → ℤ` has
-- `HasJuntaDegreeLE 1`.
example :
    HasJuntaDegreeLE 1
      (evalDiffJuntaPoly ({0, 1} : Finset (Fin 3)) (fun _ ↦ 2) 1
        (fun a : Fin 3 → ZMod 3 ↦
          if a = (fun i : Fin 3 ↦ if i = 0 then 1 else 0) then (1 : ℤ) else 0)) :=
  hasJuntaDegreeLE_evalDiffJuntaPoly (by decide) 1 _

end PaperLib.Coding
