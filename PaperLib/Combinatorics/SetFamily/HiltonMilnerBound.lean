/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SetFamily.GrassmannExtremal
import PaperLib.Combinatorics.SetFamily.SubspaceCoveringBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector-Space Hilton–Milner Cardinality Bound for Rank at Least Three

This module proves the non-star Hilton–Milner cardinality bound of Blokhuis, Brouwer, Chowdhury,
Frankl, Mussche, Patkós, and Szőnyi (2010) for families of $k$-dimensional subspaces ($k \ge 3$)
in a finite-dimensional left vector space $V$ of dimension $v \ge 2k + 1$ over a finite division
ring $F$ of cardinality $q = \mathrm{Nat.card}\,F \ge 3$, unconditionally under standard Lean
axioms:

- **Covering number $\tau = 2$**: Quotienting by a blocking $2$-subspace $L$ reduces the family
  to cross-intersecting families of $(k - 1)$-subspaces in $V / L$, bounded via case analysis for
  $k = 3$ and via the Frankl–Wilson cross-intersecting inequality plus a one-step intersection
  decomposition for $k \ge 4$.
- **Covering number $\tau \ge 3$**: For $k = 3$, degree bounds in $v \ge 8$ and a hyperplane
  dichotomy in $v = 7$ settle the bound; for $k \ge 4$, downward covering induction handles
  $v \ge 2k + 2$ and $\tau \ge 5$, while two- and three-subspace quotient-projection degree bounds
  close the remaining case $v = 2k + 1$, $\tau \in \{3, 4\}$.

## Main results

- `PaperLib.Combinatorics.SetFamily.natCard_le_hiltonMilner_of_three_le`

## References

- A. Blokhuis, A. E. Brouwer, A. Chowdhury, P. Frankl, T. Mussche, B. Patkós, and T. Szőnyi,
  *A Hilton–Milner Theorem for Vector Spaces*, Electron. J. Combin. 17 (2010), no. 1, Research
  Paper 71, Theorem 1.2, doi:10.37236/343.
-/

public section

namespace PaperLib.Combinatorics.SetFamily

section HiltonMilnerBound

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-! ### 1. Covering Number $\tau = 2$ Case ($k \ge 3$) -/

private theorem cross_two_subspaces_bound {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hw : 5 ≤ Module.finrank F W)
    {𝒜₀ 𝒜₁ : Set (Submodule F W)}
    (h₀ : ∀ A ∈ 𝒜₀, Module.finrank F A = 2) (h₁ : ∀ B ∈ 𝒜₁, Module.finrank F B = 2)
    (hCross : ∀ A ∈ 𝒜₀, ∀ B ∈ 𝒜₁, ¬ Disjoint A B)
    (hle : Nat.card 𝒜₁ ≤ Nat.card 𝒜₀) (h2 : 2 ≤ Nat.card 𝒜₁) :
    Nat.card 𝒜₀ + Nat.card F * Nat.card 𝒜₁ ≤
      (Nat.card F + 1) * qBinom (Nat.card F) (Module.finrank F W - 1) 1 := by
  have _ : Finite (Submodule F W) := hm_finite_submodule
  set q := Nat.card F
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hqb4 : q ^ 3 + q ^ 2 + q + 1 ≤ qBinom q (Module.finrank F W - 1) 1 := by
    rw [← hm_qBinom_four_one]
    exact hm_qBinom_mono_left q (by omega)
  have hdisj_case : ∀ B₁ ∈ 𝒜₁, ∀ B₂ ∈ 𝒜₁, Disjoint B₁ B₂ →
      Nat.card 𝒜₀ + q * Nat.card 𝒜₁ ≤ (q + 1) * qBinom q (Module.finrank F W - 1) 1 := by
    intro B₁ hB₁ B₂ hB₂ hB₁₂
    have hA₀le : Nat.card 𝒜₀ ≤ (q + 1) ^ 2 := by
      have hbound := hm_natCard_subtype_le_mul_of_exists
        (p := fun A : Submodule F W ↦ A ∈ 𝒜₀)
        (r := fun P : Submodule F W × Submodule F W ↦
          (P.1 ≤ B₁ ∧ Module.finrank F P.1 = 1) ∧ (P.2 ≤ B₂ ∧ Module.finrank F P.2 = 1))
        (s := fun A P ↦ A = P.1 ⊔ P.2)
        (C := 1)
        (fun A hA ↦ by
          obtain ⟨R₁, hR₁1, hR₁A, hR₁B₁⟩ :=
            hm_exists_point_le_of_not_disjoint (hCross A hA B₁ hB₁)
          obtain ⟨R₂, hR₂1, hR₂A, hR₂B₂⟩ :=
            hm_exists_point_le_of_not_disjoint (hCross A hA B₂ hB₂)
          have hR₁₂ : Disjoint R₁ R₂ := (hB₁₂.mono_left hR₁B₁).mono_right hR₂B₂
          have hsup_dim : Module.finrank F ↥(R₁ ⊔ R₂) = 2 := by
            have hg := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
            rw [hR₁₂.eq_bot, finrank_bot, hR₁1, hR₂1] at hg
            omega
          have hEq : R₁ ⊔ R₂ = A :=
            Submodule.eq_of_le_of_finrank_eq (sup_le hR₁A hR₂A) (by rw [h₀ A hA, hsup_dim])
          exact ⟨(R₁, R₂), ⟨⟨hR₁B₁, hR₁1⟩, ⟨hR₂B₂, hR₂1⟩⟩, hEq.symm⟩)
        (fun P _ ↦ by
          by_cases hne : Nonempty {A : Submodule F W // A ∈ 𝒜₀ ∧ A = P.1 ⊔ P.2}
          · obtain ⟨x₀⟩ := hne
            let _ : Unique {A : Submodule F W // A ∈ 𝒜₀ ∧ A = P.1 ⊔ P.2} :=
              { default := x₀
                uniq := fun x ↦ Subtype.ext (x.2.2.trans x₀.2.2.symm) }
            rw [Nat.card_unique]
          · have : IsEmpty {A : Submodule F W // A ∈ 𝒜₀ ∧ A = P.1 ⊔ P.2} :=
              not_nonempty_iff.mp hne
            simp)
      have hprod : Nat.card {P : Submodule F W × Submodule F W //
          (P.1 ≤ B₁ ∧ Module.finrank F P.1 = 1) ∧ (P.2 ≤ B₂ ∧ Module.finrank F P.2 = 1)} =
          (q + 1) ^ 2 := by
        let e : {P : Submodule F W × Submodule F W //
            (P.1 ≤ B₁ ∧ Module.finrank F P.1 = 1) ∧ (P.2 ≤ B₂ ∧ Module.finrank F P.2 = 1)} ≃
            {R₁ : Submodule F W // R₁ ≤ B₁ ∧ Module.finrank F R₁ = 1} ×
            {R₂ : Submodule F W // R₂ ≤ B₂ ∧ Module.finrank F R₂ = 1} :=
          { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
            invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, Nat.card_prod, Submodule.natCard_le_and_finrank_eq B₁ 1,
          Submodule.natCard_le_and_finrank_eq B₂ 1, h₁ B₁ hB₁, h₁ B₂ hB₂, hm_qBinom_two_one, sq]
      rw [hprod, mul_one] at hbound
      exact hbound
    have hsq : (q + 1) ^ 2 ≤ q ^ 3 + q ^ 2 + q + 1 := by nlinarith
    have hsum : Nat.card 𝒜₀ + q * Nat.card 𝒜₁ ≤ (q + 1) * Nat.card 𝒜₀ := by
      have : q * Nat.card 𝒜₁ ≤ q * Nat.card 𝒜₀ := Nat.mul_le_mul_left q hle
      linarith
    exact hsum.trans (Nat.mul_le_mul_left (q + 1) (hA₀le.trans (hsq.trans hqb4)))
  have hne₁ : Nonempty 𝒜₁ := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨B₁, hB₁⟩⟩ := hne₁
  have hexB₂ : ∃ B₂ ∈ 𝒜₁, B₂ ≠ B₁ := by
    by_contra hall
    push Not at hall
    have hle1 : Nat.card 𝒜₁ ≤ 1 := by
      let _ : Unique 𝒜₁ :=
        { default := ⟨B₁, hB₁⟩
          uniq := fun y ↦ Subtype.ext (hall y.1 y.2) }
      rw [Nat.card_unique]
    omega
  obtain ⟨B₂, hB₂, hB₂ne⟩ := hexB₂
  by_cases hB₁₂ : Disjoint B₁ B₂
  · exact hdisj_case B₁ hB₁ B₂ hB₂ hB₁₂
  · let R : Submodule F W := B₁ ⊓ B₂
    let S : Submodule F W := B₁ ⊔ B₂
    have hRdim : Module.finrank F R = 1 := by
      have hpos := hm_finrank_pos_of_not_disjoint hB₁₂
      have hle2 := Submodule.finrank_mono (inf_le_left : B₁ ⊓ B₂ ≤ B₁)
      rw [h₁ B₁ hB₁] at hle2
      have hne2 : Module.finrank F R ≠ 2 := fun h2 ↦ by
        have e1 : R = B₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h₁ B₁ hB₁, h2])
        have e2 : R = B₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h₁ B₂ hB₂, h2])
        exact hB₂ne (e2.symm.trans e1)
      change 0 < Module.finrank F R at hpos
      change Module.finrank F R ≤ 2 at hle2
      omega
    have hSdim : Module.finrank F S = 3 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
      rw [h₁ B₁ hB₁, h₁ B₂ hB₂] at hg
      change Module.finrank F S + Module.finrank F R = 2 + 2 at hg
      omega
    have hA_in_S : ∀ A : Submodule F W, Module.finrank F A = 2 →
        ¬ Disjoint A B₁ → ¬ Disjoint A B₂ → ¬ R ≤ A → A ≤ S := by
      intro A hAd hAB₁ hAB₂ hnRA
      obtain ⟨R₁, hR₁1, hR₁A, hR₁B₁⟩ := hm_exists_point_le_of_not_disjoint hAB₁
      obtain ⟨R₂, hR₂1, hR₂A, hR₂B₂⟩ := hm_exists_point_le_of_not_disjoint hAB₂
      have hR₁₂ : Disjoint R₁ R₂ := by
        by_contra hnd
        have heq : R₁ ⊓ R₂ = R₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
          have h1 := hm_finrank_pos_of_not_disjoint hnd
          have h2 := Submodule.finrank_mono (inf_le_left : R₁ ⊓ R₂ ≤ R₁)
          omega)
        have hR₁R : R₁ ≤ R := le_inf hR₁B₁ ((heq ▸ inf_le_right).trans hR₂B₂)
        have hR₁eqR : R₁ = R := Submodule.eq_of_le_of_finrank_eq hR₁R (by omega)
        exact hnRA (hR₁eqR ▸ hR₁A)
      have hsup_dim : Module.finrank F ↥(R₁ ⊔ R₂) = 2 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
        rw [hR₁₂.eq_bot, finrank_bot, hR₁1, hR₂1] at hg
        omega
      have hEq : R₁ ⊔ R₂ = A :=
        Submodule.eq_of_le_of_finrank_eq (sup_le hR₁A hR₂A) (by omega)
      rw [← hEq]
      exact sup_le (hR₁B₁.trans le_sup_left) (hR₂B₂.trans le_sup_right)
    by_cases hall₁ : ∀ B ∈ 𝒜₁, R ≤ B
    · by_cases hall₀ : ∀ A ∈ 𝒜₀, R ≤ A
      · have hle0 : Nat.card 𝒜₀ ≤ qBinom q (Module.finrank F W - 1) 1 := by
          have h : Nat.card 𝒜₀ ≤ Nat.card {A : Submodule F W // R ≤ A ∧ Module.finrank F A = 2} :=
            hm_natCard_subtype_le_of_imp fun A hA ↦ ⟨hall₀ A hA, h₀ A hA⟩
          exact h.trans (by rw [hm_natCard_contains_eq hRdim (by omega)])
        have hle1 : Nat.card 𝒜₁ ≤ qBinom q (Module.finrank F W - 1) 1 := by
          have h : Nat.card 𝒜₁ ≤ Nat.card {B : Submodule F W // R ≤ B ∧ Module.finrank F B = 2} :=
            hm_natCard_subtype_le_of_imp fun B hB ↦ ⟨hall₁ B hB, h₁ B hB⟩
          exact h.trans (by rw [hm_natCard_contains_eq hRdim (by omega)])
        have : q * Nat.card 𝒜₁ ≤ q * qBinom q (Module.finrank F W - 1) 1 :=
          Nat.mul_le_mul_left q hle1
        linarith
      · push Not at hall₀
        obtain ⟨A₀, hA₀, hnRA₀⟩ := hall₀
        have hA₀S : A₀ ≤ S := hA_in_S A₀ (h₀ A₀ hA₀) (hCross A₀ hA₀ B₁ hB₁)
          (hCross A₀ hA₀ B₂ hB₂) hnRA₀
        have hB_le_S : ∀ B ∈ 𝒜₁, B ≤ S := fun B hB ↦ by
          obtain ⟨Q, hQ1, hQA₀, hQB⟩ := hm_exists_point_le_of_not_disjoint (hCross A₀ hA₀ B hB)
          have hRQ : Disjoint R Q := by
            by_contra hnd
            have heq : R ⊓ Q = R := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
              have h1 := hm_finrank_pos_of_not_disjoint hnd
              have h2 := Submodule.finrank_mono (inf_le_left : R ⊓ Q ≤ R)
              omega)
            exact hnRA₀ ((heq ▸ inf_le_right).trans hQA₀)
          have hsup_dim : Module.finrank F ↥(R ⊔ Q) = 2 := by
            have hg := Submodule.finrank_sup_add_finrank_inf_eq R Q
            rw [hRQ.eq_bot, finrank_bot, hRdim, hQ1] at hg
            omega
          have hEq : R ⊔ Q = B :=
            Submodule.eq_of_le_of_finrank_eq (sup_le (hall₁ B hB) hQB) (by rw [h₁ B hB, hsup_dim])
          rw [← hEq]
          exact sup_le (inf_le_left.trans le_sup_left) (hQA₀.trans hA₀S)
        have hle1 : Nat.card 𝒜₁ ≤ q + 1 := by
          have hcnt := Submodule.natCard_le_and_le_and_finrank_eq (u := R) (a := S)
            (inf_le_left.trans le_sup_left) 1
          rw [hRdim, hSdim, show 3 - 1 = 2 by omega, hm_qBinom_two_one] at hcnt
          rw [← hcnt]
          exact hm_natCard_subtype_le_of_imp fun B hB ↦ ⟨hall₁ B hB, hB_le_S B hB, h₁ B hB⟩
        have hle0 : Nat.card 𝒜₀ ≤ qBinom q (Module.finrank F W - 1) 1 + (q ^ 2 + q + 1) := by
          rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒜₀) (fun A ↦ R ≤ A)]
          refine Nat.add_le_add ?_ ?_
          · have h : Nat.card {A : Submodule F W // A ∈ 𝒜₀ ∧ R ≤ A} ≤
                Nat.card {A : Submodule F W // R ≤ A ∧ Module.finrank F A = 2} :=
              hm_natCard_subtype_le_of_imp fun A ⟨hA, hRA⟩ ↦ ⟨hRA, h₀ A hA⟩
            exact h.trans (by rw [hm_natCard_contains_eq hRdim (by omega)])
          · have h : Nat.card {A : Submodule F W // A ∈ 𝒜₀ ∧ ¬ R ≤ A} ≤
                Nat.card {A : Submodule F W // A ≤ S ∧ Module.finrank F A = 2} :=
              hm_natCard_subtype_le_of_imp fun A ⟨hA, hnRA⟩ ↦
                ⟨hA_in_S A (h₀ A hA) (hCross A hA B₁ hB₁) (hCross A hA B₂ hB₂) hnRA, h₀ A hA⟩
            exact h.trans (by rw [Submodule.natCard_le_and_finrank_eq S 2, hSdim,
              hm_qBinom_three_two])
        have hqmul : q * (q + 1) + (q ^ 2 + q + 1) ≤ q * (q ^ 3 + q ^ 2 + q + 1) := by nlinarith
        have hqmul' : q * (q ^ 3 + q ^ 2 + q + 1) ≤ q * qBinom q (Module.finrank F W - 1) 1 :=
          Nat.mul_le_mul_left q hqb4
        have h1' : q * Nat.card 𝒜₁ ≤ q * (q + 1) := Nat.mul_le_mul_left q hle1
        linarith
    · push Not at hall₁
      obtain ⟨B₃, hB₃, hnRB₃⟩ := hall₁
      by_cases h13 : Disjoint B₁ B₃
      · exact hdisj_case B₁ hB₁ B₃ hB₃ h13
      · by_cases h23 : Disjoint B₂ B₃
        · exact hdisj_case B₂ hB₂ B₃ hB₃ h23
        · have hB₃S : B₃ ≤ S :=
            hA_in_S B₃ (h₁ B₃ hB₃) (fun h ↦ h13 h.symm) (fun h ↦ h23 h.symm) hnRB₃
          have hallA_S : ∀ A ∈ 𝒜₀, A ≤ S := fun A hA ↦ by
            by_cases hRA : R ≤ A
            · obtain ⟨Q, hQ1, hQA, hQB₃⟩ :=
                hm_exists_point_le_of_not_disjoint (hCross A hA B₃ hB₃)
              have hRQ : Disjoint R Q := by
                by_contra hnd
                have heq : R ⊓ Q = R := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
                  have h1 := hm_finrank_pos_of_not_disjoint hnd
                  have h2 := Submodule.finrank_mono (inf_le_left : R ⊓ Q ≤ R)
                  omega)
                exact hnRB₃ ((heq ▸ inf_le_right).trans hQB₃)
              have hsup_dim : Module.finrank F ↥(R ⊔ Q) = 2 := by
                have hg := Submodule.finrank_sup_add_finrank_inf_eq R Q
                rw [hRQ.eq_bot, finrank_bot, hRdim, hQ1] at hg
                omega
              have hEq : R ⊔ Q = A :=
                Submodule.eq_of_le_of_finrank_eq (sup_le hRA hQA) (by rw [h₀ A hA, hsup_dim])
              rw [← hEq]
              exact sup_le (inf_le_left.trans le_sup_left) (hQB₃.trans hB₃S)
            · exact hA_in_S A (h₀ A hA) (hCross A hA B₁ hB₁) (hCross A hA B₂ hB₂) hRA
          have hle0 : Nat.card 𝒜₀ ≤ q ^ 2 + q + 1 := by
            have h : Nat.card 𝒜₀ ≤ Nat.card {A : Submodule F W // A ≤ S ∧ Module.finrank F A = 2} :=
              hm_natCard_subtype_le_of_imp fun A hA ↦ ⟨hallA_S A hA, h₀ A hA⟩
            exact h.trans (by rw [Submodule.natCard_le_and_finrank_eq S 2, hSdim,
              hm_qBinom_three_two])
          have hsum : Nat.card 𝒜₀ + q * Nat.card 𝒜₁ ≤ (q + 1) * Nat.card 𝒜₀ := by
            have : q * Nat.card 𝒜₁ ≤ q * Nat.card 𝒜₀ := Nat.mul_le_mul_left q hle
            linarith
          have hsq : q ^ 2 + q + 1 ≤ q ^ 3 + q ^ 2 + q + 1 := by nlinarith
          exact hsum.trans (Nat.mul_le_mul_left (q + 1) (hle0.trans (hsq.trans hqb4)))

private theorem cross_high_rank_bound {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {r : ℕ} (hr : 3 ≤ r) (hw : 2 * r + 1 ≤ Module.finrank F W)
    (hq : 3 ≤ Nat.card F) {𝒜₀ 𝒜₁ : Set (Submodule F W)}
    (h₀ : ∀ A ∈ 𝒜₀, Module.finrank F A = r) (h₁ : ∀ B ∈ 𝒜₁, Module.finrank F B = r)
    (hCross : ∀ A ∈ 𝒜₀, ∀ B ∈ 𝒜₁, ¬ Disjoint A B)
    (hle : Nat.card 𝒜₁ ≤ Nat.card 𝒜₀) (h2 : 2 ≤ Nat.card 𝒜₁) :
    Nat.card 𝒜₀ + Nat.card F * Nat.card 𝒜₁ ≤
      qBinom (Nat.card F) (Module.finrank F W) r -
        Nat.card F ^ (r * r) * qBinom (Nat.card F) (Module.finrank F W - r) r + Nat.card F := by
  have _ : Finite (Submodule F W) := hm_finite_submodule
  set q := Nat.card F
  set w := Module.finrank F W
  have hfw := Submodule.natCard_mul_natCard_le_sq_qBinom_of_cross_not_disjoint
    (k := r) (by omega) (by omega) h₀ h₁ hCross
  have h𝒜₁_le : Nat.card 𝒜₁ ≤ qBinom q (w - 1) (r - 1) := by
    have hsq : Nat.card 𝒜₁ * Nat.card 𝒜₁ ≤ qBinom q (w - 1) (r - 1) * qBinom q (w - 1) (r - 1) :=
      (Nat.mul_le_mul_right _ hle).trans (by rwa [sq] at hfw)
    by_contra hgt
    push Not at hgt
    have : qBinom q (w - 1) (r - 1) * qBinom q (w - 1) (r - 1) < Nat.card 𝒜₁ * Nat.card 𝒜₁ :=
      Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega
  have hne₁ : Nonempty 𝒜₁ := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨B₁, hB₁⟩⟩ := hne₁
  have hexB₂ : ∃ B₂ ∈ 𝒜₁, B₂ ≠ B₁ := by
    by_contra hall
    push Not at hall
    have hle1 : Nat.card 𝒜₁ ≤ 1 := by
      let _ : Unique 𝒜₁ :=
        { default := ⟨B₁, hB₁⟩
          uniq := fun y ↦ Subtype.ext (hall y.1 y.2) }
      rw [Nat.card_unique]
    omega
  obtain ⟨B₂, hB₂, hB₂ne⟩ := hexB₂
  have hinf_lt : Module.finrank F ↥(B₁ ⊓ B₂) ≤ r - 1 := by
    by_contra hge
    have e1 : B₁ ⊓ B₂ = B₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
      have := Submodule.finrank_mono (inf_le_left : B₁ ⊓ B₂ ≤ B₁); rw [h₁ B₁ hB₁] at *; omega)
    have e2 : B₁ ⊓ B₂ = B₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by
      have := Submodule.finrank_mono (inf_le_right : B₁ ⊓ B₂ ≤ B₂); rw [h₁ B₂ hB₂] at *; omega)
    exact hB₂ne (e2.symm.trans e1)
  obtain ⟨I', hinfI', hI'B₁, hI'dim⟩ :=
    hm_exists_le_and_le_and_finrank_eq (inf_le_left : B₁ ⊓ B₂ ≤ B₁) (r - 1) hinf_lt
      (by rw [h₁ B₁ hB₁]; omega)
  have h𝒜₀_le : Nat.card 𝒜₀ ≤
      (qBinom q w r - q ^ ((r - 1) * r) * qBinom q (w - (r - 1)) r) +
        q ^ (r - 1) * qBinom q r 1 * qBinom q (w - 2) (r - 2) := by
    rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒜₀) (fun A ↦ ¬ Disjoint A I')]
    refine Nat.add_le_add ?_ ?_
    · have h : Nat.card {A : Submodule F W // A ∈ 𝒜₀ ∧ ¬ Disjoint A I'} ≤
          Nat.card {A : Submodule F W // Module.finrank F A = r ∧ ¬ Disjoint A I'} :=
        hm_natCard_subtype_le_of_imp fun A ⟨hA, hAI'⟩ ↦ ⟨h₀ A hA, hAI'⟩
      exact h.trans (by rw [hm_natCard_not_disjoint_eq hI'dim])
    · have h : Nat.card {A : Submodule F W // A ∈ 𝒜₀ ∧ ¬ ¬ Disjoint A I'} ≤
          Nat.card {A : Submodule F W // A ∈ 𝒜₀ ∧ ¬ Disjoint A B₁ ∧ Disjoint A I'} :=
        hm_natCard_subtype_le_of_imp fun A ⟨hA, hnn⟩ ↦
          ⟨hA, hCross A hA B₁ hB₁, not_not.mp hnn⟩
      exact h.trans (hm_natCard_avoid_subspace_le (by omega) h₀ hI'B₁ hI'dim
        (by rw [h₁ B₁ hB₁]; omega) (h₁ B₂ hB₂) hinfI' (fun A hA ↦ hCross A hA B₂ hB₂))
  have harith := hm_tau2_case1c_arith hq hr hw
  have hpas : qBinom q (w - (r - 1)) r =
      q ^ r * qBinom q (w - r) r + qBinom q (w - r) (r - 1) := by
    have h := qBinom_succ_succ q (w - r) (r - 1)
    rwa [show w - r + 1 = w - (r - 1) by omega, show r - 1 + 1 = r by omega] at h
  have hle_sub : q ^ ((r - 1) * r) * qBinom q (w - (r - 1)) r ≤ qBinom q w r := by
    have hcnt := hm_natCard_disjoint_eq (U := I') (k := r) hI'dim
    have hle' : Nat.card {A : Submodule F W // Module.finrank F A = r ∧ Disjoint A I'} ≤
        Nat.card {A : Submodule F W // Module.finrank F A = r} :=
      hm_natCard_subtype_le_of_imp fun _ h ↦ h.1
    rw [hcnt, Submodule.natCard_finrank_eq r] at hle'
    exact hle'
  have hpow : q ^ ((r - 1) * r) * q ^ r = q ^ (r * r) := by
    rw [← pow_add]
    congr 1
    zify [(by omega : 1 ≤ r)]
    ring
  have hdiff : q ^ ((r - 1) * r) * qBinom q (w - (r - 1)) r =
      q ^ (r * r) * qBinom q (w - r) r + q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1) := by
    rw [hpas, mul_add, ← mul_assoc, hpow, show (r - 1) * r = r * (r - 1) by ring]
  have hqmul : q * Nat.card 𝒜₁ ≤ q * qBinom q (w - 1) (r - 1) := Nat.mul_le_mul_left q h𝒜₁_le
  omega

private theorem natCard_le_hiltonMilner_of_tau_two {k : ℕ} (hk : 3 ≤ k)
    (hkv : 2 * k + 1 ≤ Module.finrank F V) (hq : 3 ≤ Nat.card F)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoStar : ¬ ∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    {L : Submodule F V} (hL : Module.finrank F L = 2)
    (hLcov : ∀ A ∈ 𝒞, ¬ Disjoint A L) :
    Nat.card 𝒞 ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) -
        Nat.card F ^ (k * (k - 1)) *
          qBinom (Nat.card F) (Module.finrank F V - k - 1) (k - 1) +
        Nat.card F ^ k := by
  classical
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have _ : Finite (Submodule F (V ⧸ L)) := hm_finite_submodule
  set q := Nat.card F
  set v := Module.finrank F V
  set r := k - 1
  have hWdim : Module.finrank F (V ⧸ L) = v - 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank L
    omega
  rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒞) (fun A ↦ L ≤ A)]
  have hCL : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} ≤ qBinom q (v - 2) (k - 2) := by
    have h : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} ≤
        Nat.card {A : Submodule F V // L ≤ A ∧ Module.finrank F A = k} :=
      hm_natCard_subtype_le_of_imp fun A ⟨hA, hLA⟩ ↦ ⟨hLA, hdim A hA⟩
    exact h.trans (by rw [hm_natCard_contains_eq hL (by omega)])
  let Pts := {P : Submodule F V // P ≤ L ∧ Module.finrank F P = 1}
  let _ : Fintype Pts := Fintype.ofFinite Pts
  have hPts_card : Fintype.card Pts = q + 1 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq L 1, hL, hm_qBinom_two_one]
  let 𝒜 : Pts → Set (Submodule F (V ⧸ L)) :=
    fun P ↦ {X | ∃ A ∈ 𝒞, A ⊓ L = P.1 ∧ A.map L.mkQ = X}
  have h𝒜_dim : ∀ P : Pts, ∀ X ∈ 𝒜 P, Module.finrank F X = r := by
    rintro P X ⟨A, hA, hAL, rfl⟩
    have h := hm_finrank_map_mkQ_eq L A
    rw [hAL, P.2.2, hdim A hA] at h
    omega
  have h𝒜_cross : ∀ P Q : Pts, P ≠ Q → ∀ X ∈ 𝒜 P, ∀ Y ∈ 𝒜 Q, ¬ Disjoint X Y := by
    rintro P Q hPQ X ⟨A, hA, hAL, rfl⟩ Y ⟨B, hB, hBL, rfl⟩ hdisj
    apply hinter A hA B hB
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨A.zero_mem, B.zero_mem⟩⟩
    have hq0 : L.mkQ x = 0 := by
      have hmem : L.mkQ x ∈ A.map L.mkQ ⊓ B.map L.mkQ := ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    have hxL : x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hq0
    have hxP : x ∈ P.1 := hAL ▸ ⟨hxA, hxL⟩
    have hxQ : x ∈ Q.1 := hBL ▸ ⟨hxB, hxL⟩
    have hPQ_disj : Disjoint P.1 Q.1 := by
      by_contra hnd
      have e1 : P.1 ⊓ Q.1 = P.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
        have h1 := hm_finrank_pos_of_not_disjoint hnd
        have h2 := Submodule.finrank_mono (inf_le_left : P.1 ⊓ Q.1 ≤ P.1)
        omega)
      have e2 : P.1 ⊓ Q.1 = Q.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by
        have h1 := hm_finrank_pos_of_not_disjoint hnd
        have h2 := Submodule.finrank_mono (inf_le_right : P.1 ⊓ Q.1 ≤ Q.1)
        omega)
      exact hPQ (Subtype.ext (e1.symm.trans e2))
    have hxPQ : x ∈ P.1 ⊓ Q.1 := ⟨hxP, hxQ⟩
    rwa [hPQ_disj.eq_bot, Submodule.mem_bot] at hxPQ
  have hnotL_le : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ L ≤ A} ≤
      q ^ r * ∑ P : Pts, Nat.card (𝒜 P) := by
    let f : {A : Submodule F V // A ∈ 𝒞 ∧ ¬ L ≤ A} → Pts := fun x ↦
      ⟨x.1 ⊓ L, inf_le_right, by
        have hpos := hm_finrank_pos_of_not_disjoint (hLcov x.1 x.2.1)
        have hle2 := Submodule.finrank_mono (inf_le_right : x.1 ⊓ L ≤ L)
        rw [hL] at hle2
        have hne2 : Module.finrank F ↥(x.1 ⊓ L) ≠ 2 := fun h2 ↦ by
          have heq : x.1 ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
          exact x.2.2 (heq.symm.le.trans inf_le_left)
        omega⟩
    rw [hm_natCard_eq_sum_fibers f, Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    let g : {a : {A : Submodule F V // A ∈ 𝒞 ∧ ¬ L ≤ A} // f a = P} → 𝒜 P := fun x ↦
      ⟨x.1.1.map L.mkQ, x.1.1, x.1.2.1, congr_arg Subtype.val x.2, rfl⟩
    rw [mul_comm]
    refine hm_natCard_le_mul_of_fibers g (q ^ r) fun X ↦ ?_
    have hfib := hm_quotient_fiber_card_le (U := L) (P := P.1) P.2.1 hL P.2.2 X.1
      (h𝒜_dim P X.1 X.2)
    rw [show 2 - 1 = 1 by omega, one_mul, show 1 + r = k by omega] at hfib
    refine (Nat.card_le_card_of_injective
      (fun x : {a : {a : {A : Submodule F V // A ∈ 𝒞 ∧ ¬ L ≤ A} // f a = P} // g a = X} ↦
        (⟨x.1.1.1, hdim x.1.1.1 x.1.1.2.1, congr_arg Subtype.val x.1.2,
          congr_arg Subtype.val x.2⟩ :
          {A : Submodule F V // Module.finrank F A = k ∧ A ⊓ L = P.1 ∧ A.map L.mkQ = X.1}))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))).trans hfib
  have hPts_ne : (Finset.univ : Finset Pts).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hPts_card]; omega)
  obtain ⟨P₀, _, hP₀max⟩ := Finset.exists_max_image (Finset.univ : Finset Pts)
    (fun P ↦ Nat.card (𝒜 P)) hPts_ne
  have hrest_ne : (Finset.univ.erase P₀ : Finset Pts).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ,
      hPts_card]
    omega
  obtain ⟨P₁, hP₁mem, hP₁max⟩ := Finset.exists_max_image (Finset.univ.erase P₀)
    (fun P ↦ Nat.card (𝒜 P)) hrest_ne
  have hP₁ne : P₁ ≠ P₀ := (Finset.mem_erase.mp hP₁mem).1
  have hle01 : Nat.card (𝒜 P₁) ≤ Nat.card (𝒜 P₀) := hP₀max P₁ (Finset.mem_univ P₁)
  have h1le : 1 ≤ Nat.card (𝒜 P₁) := by
    by_contra h0
    have hzero : ∀ P : Pts, P ≠ P₀ → Nat.card (𝒜 P) = 0 := fun P hPne ↦ by
      have hle' := hP₁max P (Finset.mem_erase.mpr ⟨hPne, Finset.mem_univ P⟩)
      omega
    apply hnoStar
    refine ⟨P₀.1, P₀.2.2, fun A hA ↦ ?_⟩
    by_cases hLA : L ≤ A
    · exact P₀.2.1.trans hLA
    · let Q : Pts := ⟨A ⊓ L, inf_le_right, by
        have hpos := hm_finrank_pos_of_not_disjoint (hLcov A hA)
        have hle2 := Submodule.finrank_mono (inf_le_right : A ⊓ L ≤ L)
        rw [hL] at hle2
        have hne2 : Module.finrank F ↥(A ⊓ L) ≠ 2 := fun h2 ↦ by
          have heq : A ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
          exact hLA (heq ▸ inf_le_left)
        omega⟩
      have hQP₀ : Q = P₀ := by
        by_contra hne
        have hpos : 0 < Nat.card (𝒜 Q) :=
          Nat.card_pos_iff.mpr ⟨⟨⟨A.map L.mkQ, A, hA, rfl, rfl⟩⟩, inferInstance⟩
        have := hzero Q hne
        omega
      have heq : A ⊓ L = P₀.1 := congr_arg Subtype.val hQP₀
      exact heq ▸ inf_le_left
  have hsum_le : ∑ P : Pts, Nat.card (𝒜 P) ≤ Nat.card (𝒜 P₀) + q * Nat.card (𝒜 P₁) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
    refine Nat.add_le_add_left ?_ _
    calc
      ∑ P ∈ Finset.univ.erase P₀, Nat.card (𝒜 P)
        ≤ ∑ _P ∈ Finset.univ.erase P₀, Nat.card (𝒜 P₁) :=
          Finset.sum_le_sum fun P hP ↦ hP₁max P hP
      _ = (Finset.univ.erase P₀).card * Nat.card (𝒜 P₁) := by simp
      _ = q * Nat.card (𝒜 P₁) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ, hPts_card]
          simp
  have hmain_quot : Nat.card (𝒜 P₀) + q * Nat.card (𝒜 P₁) ≤
      qBinom q (v - 2) r - q ^ (r * r) * qBinom q (v - k - 1) r + q := by
    by_cases h1 : Nat.card (𝒜 P₁) = 1
    · obtain ⟨⟨B₀, hB₀⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (𝒜 P₁))).1
      have h𝒜₀_le : Nat.card (𝒜 P₀) ≤
          qBinom q (v - 2) r - q ^ (r * r) * qBinom q (v - k - 1) r := by
        have h : Nat.card (𝒜 P₀) ≤
            Nat.card {X : Submodule F (V ⧸ L) // Module.finrank F X = r ∧ ¬ Disjoint X B₀} :=
          hm_natCard_subtype_le_of_imp fun X hX ↦
            ⟨h𝒜_dim P₀ X hX, h𝒜_cross P₀ P₁ hP₁ne.symm X hX B₀ hB₀⟩
        exact h.trans (by rw [hm_natCard_not_disjoint_eq (h𝒜_dim P₁ B₀ hB₀), hWdim,
          show v - 2 - r = v - k - 1 by omega])
      rw [h1, mul_one]
      exact Nat.add_le_add_right h𝒜₀_le q
    · have h2 : 2 ≤ Nat.card (𝒜 P₁) := by omega
      by_cases hr2 : r = 2
      · have hb := cross_two_subspaces_bound (W := V ⧸ L) (by omega)
          (fun X hX ↦ (h𝒜_dim P₀ X hX).trans hr2) (fun Y hY ↦ (h𝒜_dim P₁ Y hY).trans hr2)
          (h𝒜_cross P₀ P₁ hP₁ne.symm) hle01 h2
        rw [hWdim, ← hm_qBinom_two_diff_add_q q (by omega)] at hb
        simpa [hr2, show v - 2 - 2 = v - k - 1 by omega] using hb
      · have hr3 : 3 ≤ r := by omega
        have hb := cross_high_rank_bound (W := V ⧸ L) hr3 (by omega) hq
          (h𝒜_dim P₀) (h𝒜_dim P₁) (h𝒜_cross P₀ P₁ hP₁ne.symm) hle01 h2
        simpa [hWdim, show v - 2 - r = v - k - 1 by omega] using hb
  calc
    Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} +
        Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ L ≤ A}
      ≤ qBinom q (v - 2) (k - 2) + q ^ r * ∑ P : Pts, Nat.card (𝒜 P) :=
        Nat.add_le_add hCL hnotL_le
    _ ≤ qBinom q (v - 2) (k - 2) +
          q ^ r * (qBinom q (v - 2) r - q ^ (r * r) * qBinom q (v - k - 1) r + q) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (hsum_le.trans hmain_quot)) _
    _ = qBinom q (v - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) + q ^ k :=
        hm_tau2_step_eq q (by omega) hkv

/-! ### 2. Covering Number $\tau \ge 3$ Case ($k = 3$ and $k \ge 4$) -/

private theorem natCard_le_hiltonMilner_k3_tau3 (hv : 7 ≤ Module.finrank F V)
    (hq : 3 ≤ Nat.card F) {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hno2 : ¬ ∃ L : Submodule F V, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L) :
    Nat.card 𝒞 ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) 2 -
        Nat.card F ^ 6 * qBinom (Nat.card F) (Module.finrank F V - 4) 2 + Nat.card F ^ 3 := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  set q := Nat.card F
  set v := Module.finrank F V
  have hno_lt3 : ∀ W : Submodule F V, Module.finrank F W < 3 → ∃ B ∈ 𝒞, Disjoint B W := by
    intro W hW
    obtain ⟨L, hWL, _, hLdim⟩ :=
      hm_exists_le_and_le_and_finrank_eq (le_top : W ≤ ⊤) 2 (by omega) (by rw [finrank_top]; omega)
    have hex : ∃ B ∈ 𝒞, Disjoint B L := by
      by_contra hall; push Not at hall; exact hno2 ⟨L, hLdim, hall⟩
    obtain ⟨B, hB, hBL⟩ := hex
    exact ⟨B, hB, hBL.mono_right hWL⟩
  have htop3 : ∀ W : Submodule F V, Module.finrank F W = 3 →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ W ≤ A} ≤ 1 := by
    intro W hW
    have h : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ W ≤ A} ≤
        Nat.card {A : Submodule F V // W ≤ A ∧ Module.finrank F A = 3} :=
      hm_natCard_subtype_le_of_imp fun A ⟨hA, hWA⟩ ↦ ⟨hWA, hdim A hA⟩
    exact h.trans (by rw [hm_natCard_contains_eq hW le_rfl, Nat.sub_self, qBinom_zero_right])
  have hdeg1 : ∀ P : Submodule F V, Module.finrank F P = 1 →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤ (q ^ 2 + q + 1) ^ 2 := by
    intro P hP
    have h := hm_covering_degree_bound (k := 3) (t := 3) (M := 1) hdim hinter hno_lt3 htop3
      2 (by omega) P (by omega)
    simpa [hm_qBinom_three_one] using h
  have htot : Nat.card 𝒞 ≤ (q ^ 2 + q + 1) ^ 3 := by
    have h := hm_covering_degree_bound (k := 3) (t := 3) (M := 1) hdim hinter hno_lt3 htop3
      3 le_rfl (⊥ : Submodule F V) (by simp)
    rw [hm_qBinom_three_one, mul_one] at h
    have h' : Nat.card 𝒞 ≤ Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ (⊥ : Submodule F V) ≤ A} :=
      hm_natCard_subtype_le_of_imp fun A hA ↦ ⟨hA, bot_le⟩
    exact h'.trans h
  by_cases hv8 : 8 ≤ v
  · have hmono := hm_hiltonMilner_mono_v q (v₁ := 8) (v₂ := v) (k := 3) (by omega) (by omega) hv8
    rw [hm_k3_v8_eq] at hmono
    have halg : (q ^ 2 + q + 1) ^ 3 ≤
        q ^ 7 + 2 * q ^ 6 + 3 * q ^ 5 + 3 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
      have hq3 : 27 ≤ q ^ 3 := by nlinarith
      nlinarith [pow_two q, pow_three q]
    have hmono' :
        q ^ 7 + 2 * q ^ 6 + 3 * q ^ 5 + 3 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 ≤
          qBinom q (v - 1) 2 - q ^ 6 * qBinom q (v - 4) 2 + q ^ 3 := by
      simpa [show 3 * (3 - 1) = 6 by omega, show v - 3 - 1 = v - 4 by omega] using hmono
    exact htot.trans (halg.trans hmono')
  · have hv7 : v = 7 := by omega
    rw [hv7, show 7 - 1 = 6 by omega, show 7 - 4 = 3 by omega, hm_k3_v7_eq]
    by_cases hsmall : ∀ L : Submodule F V, Module.finrank F L = 2 →
        Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} ≤ q ^ 2
    · have htot2 := hm_covering_degree_bound (k := 3) (t := 2) (M := q ^ 2) hdim hinter
        (fun W hW ↦ hno_lt3 W (by omega)) hsmall 2 le_rfl (⊥ : Submodule F V) (by simp)
      rw [hm_qBinom_three_one] at htot2
      have h' : Nat.card 𝒞 ≤ Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ (⊥ : Submodule F V) ≤ A} :=
        hm_natCard_subtype_le_of_imp fun A hA ↦ ⟨hA, bot_le⟩
      have hle : Nat.card 𝒞 ≤ (q ^ 2 + q + 1) ^ 2 * q ^ 2 := h'.trans htot2
      nlinarith
    · push Not at hsmall
      obtain ⟨L, hL, hLgt⟩ := hsmall
      obtain ⟨B₀, hB₀, hB₀L⟩ := hno_lt3 L (by omega)
      let H : Submodule F V := L ⊔ B₀
      have hHdim : Module.finrank F H = 5 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq L B₀
        rw [hB₀L.symm.eq_bot, finrank_bot, hL, hdim B₀ hB₀] at hg
        omega
      have hsup_eq : ∀ A ∈ 𝒞, L ≤ A → ∀ B ∈ 𝒞, Disjoint B L → L ⊔ (A ⊓ B) = A := by
        intro A hA hLA B hB hBL
        have hpos := hm_finrank_pos_of_not_disjoint (hinter A hA B hB)
        have hdisj : Disjoint L (A ⊓ B) := hBL.symm.mono_right inf_le_right
        have hg := Submodule.finrank_sup_add_finrank_inf_eq L (A ⊓ B)
        rw [hdisj.eq_bot, finrank_bot, hL] at hg
        have hle3 : Module.finrank F ↥(L ⊔ (A ⊓ B)) ≤ 3 :=
          (hdim A hA) ▸ Submodule.finrank_mono (sup_le hLA inf_le_left)
        exact Submodule.eq_of_le_of_finrank_eq (sup_le hLA inf_le_left)
          (by rw [hdim A hA]; omega)
      have hL_in_H : ∀ A ∈ 𝒞, L ≤ A → A ≤ H := fun A hA hLA ↦ by
        rw [← hsup_eq A hA hLA B₀ hB₀ hB₀L]
        exact sup_le le_sup_left (inf_le_right.trans le_sup_right)
      have hdisj_in_H : ∀ B ∈ 𝒞, Disjoint B L → B ≤ H := by
        intro B hB hBL
        by_contra hnBH
        have hinf_le2 : Module.finrank F ↥(B ⊓ H) ≤ 2 := by
          by_contra hge
          have heq : B ⊓ H = B := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
            have := Submodule.finrank_mono (inf_le_left : B ⊓ H ≤ B)
            rw [hdim B hB] at *; omega)
          exact hnBH (heq ▸ inf_le_right)
        have hCL_le : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} ≤ q + 1 := by
          have hbound := hm_natCard_subtype_le_mul_of_exists
            (p := fun A : Submodule F V ↦ A ∈ 𝒞 ∧ L ≤ A)
            (r := fun P : Submodule F V ↦ P ≤ B ⊓ H ∧ Module.finrank F P = 1)
            (s := fun A P ↦ A = L ⊔ P)
            (C := 1)
            (fun A ⟨hA, hLA⟩ ↦ by
              obtain ⟨P, hP1, hPA, hPB⟩ := hm_exists_point_le_of_not_disjoint (hinter A hA B hB)
              have hPH : P ≤ H := hPA.trans (hL_in_H A hA hLA)
              have hLP : Disjoint L P := hBL.symm.mono_right hPB
              have hsup_dim : Module.finrank F ↥(L ⊔ P) = 3 := by
                have hg := Submodule.finrank_sup_add_finrank_inf_eq L P
                rw [hLP.eq_bot, finrank_bot, hL, hP1] at hg
                omega
              have hEq : L ⊔ P = A :=
                Submodule.eq_of_le_of_finrank_eq (sup_le hLA hPA) (by rw [hdim A hA, hsup_dim])
              exact ⟨P, ⟨le_inf hPB hPH, hP1⟩, hEq.symm⟩)
            (fun P _ ↦ by
              by_cases hne : Nonempty {A : Submodule F V // (A ∈ 𝒞 ∧ L ≤ A) ∧ A = L ⊔ P}
              · obtain ⟨x₀⟩ := hne
                let _ : Unique {A : Submodule F V // (A ∈ 𝒞 ∧ L ≤ A) ∧ A = L ⊔ P} :=
                  { default := x₀
                    uniq := fun x ↦ Subtype.ext (x.2.2.trans x₀.2.2.symm) }
                rw [Nat.card_unique]
              · have : IsEmpty {A : Submodule F V // (A ∈ 𝒞 ∧ L ≤ A) ∧ A = L ⊔ P} :=
                  not_nonempty_iff.mp hne
                simp)
          rw [Submodule.natCard_le_and_finrank_eq (B ⊓ H) 1, mul_one] at hbound
          exact hbound.trans ((hm_qBinom_mono_left q hinf_le2).trans (by rw [hm_qBinom_two_one]))
        nlinarith
      by_cases hallH : ∀ A ∈ 𝒞, A ≤ H
      · have hle : Nat.card 𝒞 ≤ qBinom q 5 3 := by
          have h : Nat.card 𝒞 ≤ Nat.card {A : Submodule F V // A ≤ H ∧ Module.finrank F A = 3} :=
            hm_natCard_subtype_le_of_imp fun A hA ↦ ⟨hallH A hA, hdim A hA⟩
          exact h.trans (by rw [Submodule.natCard_le_and_finrank_eq H 3, hHdim])
        rw [hm_qBinom_five_three] at hle
        nlinarith
      · push Not at hallH
        obtain ⟨A₁, hA₁, hnA₁H⟩ := hallH
        have hA₁L : ¬ Disjoint A₁ L := fun h ↦ hnA₁H (hdisj_in_H A₁ hA₁ h)
        have hnLA₁ : ¬ L ≤ A₁ := fun h ↦ hnA₁H (hL_in_H A₁ hA₁ h)
        let M₁ : Submodule F V := A₁ ⊓ H
        have hM₁_le2 : Module.finrank F M₁ ≤ 2 := by
          by_contra hge
          change ¬ Module.finrank F ↥(A₁ ⊓ H) ≤ 2 at hge
          have heq : A₁ ⊓ H = A₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
            have := Submodule.finrank_mono (inf_le_left : A₁ ⊓ H ≤ A₁)
            rw [hdim A₁ hA₁] at *; omega)
          exact hnA₁H (heq ▸ inf_le_right)
        have hM₁L_dim : Module.finrank F ↥(M₁ ⊓ L) = 1 := by
          have heq : M₁ ⊓ L = A₁ ⊓ L := by
            rw [inf_assoc, inf_eq_right.mpr (le_sup_left : L ≤ H)]
          rw [heq]
          have hpos := hm_finrank_pos_of_not_disjoint hA₁L
          have hle2 := Submodule.finrank_mono (inf_le_right : A₁ ⊓ L ≤ L)
          rw [hL] at hle2
          have hne2 : Module.finrank F ↥(A₁ ⊓ L) ≠ 2 := fun h2 ↦ by
            have e : A₁ ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
            exact hnLA₁ (e ▸ inf_le_left)
          omega
        have hM₁dim : Module.finrank F M₁ = 2 := by
          obtain ⟨Q₀, hQ₀1, hQ₀A₁, hQ₀B₀⟩ :=
            hm_exists_point_le_of_not_disjoint (hinter A₁ hA₁ B₀ hB₀)
          have hQ₀M₁ : Q₀ ≤ M₁ := le_inf hQ₀A₁ (hQ₀B₀.trans le_sup_right)
          have hdisj : Disjoint (M₁ ⊓ L) Q₀ := (hB₀L.symm.mono_left inf_le_right).mono_right hQ₀B₀
          have hg := Submodule.finrank_sup_add_finrank_inf_eq (M₁ ⊓ L) Q₀
          rw [hdisj.eq_bot, finrank_bot, hM₁L_dim, hQ₀1] at hg
          have hleM₁ := Submodule.finrank_mono (sup_le inf_le_left hQ₀M₁ : (M₁ ⊓ L) ⊔ Q₀ ≤ M₁)
          omega
        rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒞) (fun A ↦ ¬ Disjoint A L)]
        have hmeetL : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A L} ≤
            (q + 1) * (q ^ 2 + q + 1) ^ 2 := by
          have h := hm_natCard_meet_subspace_le hL hdeg1
          rwa [hm_qBinom_two_one] at h
        have hdisjL : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ ¬ Disjoint A L} ≤ q ^ 5 := by
          have hbound := hm_natCard_subtype_le_mul_of_exists
            (p := fun B : Submodule F V ↦ B ∈ 𝒞 ∧ ¬ ¬ Disjoint B L)
            (r := fun Q : Submodule F V ↦ Q ≤ M₁ ∧ Module.finrank F Q = 1 ∧ Disjoint Q L)
            (s := fun B Q ↦ Q ≤ B)
            (C := q ^ 4)
            (fun B ⟨hB, hnn⟩ ↦ by
              have hBL : Disjoint B L := not_not.mp hnn
              have hBH : B ≤ H := hdisj_in_H B hB hBL
              obtain ⟨Q, hQ1, hQB, hQA₁⟩ :=
                hm_exists_point_le_of_not_disjoint (hinter B hB A₁ hA₁)
              exact ⟨Q, ⟨le_inf hQA₁ (hQB.trans hBH), hQ1, hBL.mono_left hQB⟩, hQB⟩)
            (fun Q ⟨hQM₁, hQ1, hQL⟩ ↦ by
              have hQH : Q ≤ H := hQM₁.trans inf_le_right
              let L' : Submodule F V := L ⊔ Q
              have hL'H : L' ≤ H := sup_le le_sup_left hQH
              have hL'dim : Module.finrank F L' = 3 := by
                have hg := Submodule.finrank_sup_add_finrank_inf_eq L Q
                rw [hQL.symm.eq_bot, finrank_bot, hL, hQ1] at hg
                omega
              have hcnt := hm_natCard_le_and_inf_eq (P := Q) (L := L') (H := H) le_sup_right hL'H 2
              simp only [hHdim, hL'dim, hQ1, qBinom_self, one_mul] at hcnt
              change Nat.card {A : Submodule F V // A ≤ H ∧ Module.finrank F A = 3 ∧ A ⊓ L' = Q} =
                q ^ 4 at hcnt
              rw [← hcnt]
              refine hm_natCard_subtype_le_of_imp fun B ⟨⟨hB, hnn⟩, hQB⟩ ↦ ?_
              have hBL : Disjoint B L := not_not.mp hnn
              refine ⟨hdisj_in_H B hB hBL, by rw [hdim B hB], ?_⟩
              have hmod : B ⊓ (L ⊔ Q) = (B ⊓ L) ⊔ Q := by
                rw [sup_comm, inf_sup_assoc_of_le L hQB, sup_comm]
              rw [hmod, hBL.eq_bot, bot_sup_eq])
          have hQcnt : Nat.card {Q : Submodule F V //
              Q ≤ M₁ ∧ Module.finrank F Q = 1 ∧ Disjoint Q L} = q := by
            have hcnt := hm_natCard_le_and_inf_eq (P := (⊥ : Submodule F V)) (L := M₁ ⊓ L)
              (H := M₁) bot_le inf_le_left 1
            simp only [finrank_bot, zero_add, hM₁dim, hM₁L_dim, Nat.sub_zero, mul_one,
              qBinom_self, one_mul, pow_one] at hcnt
            change Nat.card {A : Submodule F V //
              A ≤ M₁ ∧ Module.finrank F A = 1 ∧ A ⊓ (M₁ ⊓ L) = ⊥} = q at hcnt
            rw [← hcnt]
            exact Nat.card_congr
              { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by
                  rw [← inf_assoc, inf_eq_left.mpr x.2.1, disjoint_iff.mp x.2.2.2]⟩
                invFun := fun y ↦ ⟨y.1, y.2.1, y.2.2.1, disjoint_iff.mpr (by
                  have := y.2.2.2
                  rwa [← inf_assoc, inf_eq_left.mpr y.2.1] at this)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [hQcnt] at hbound
          simpa [pow_succ'] using hbound
        have hq3 : 27 ≤ q ^ 3 := by nlinarith
        nlinarith [pow_two q, pow_three q]

private theorem natCard_le_hiltonMilner_k4_tau3_odd {k t : ℕ} (hk : 4 ≤ k)
    (hv : Module.finrank F V = 2 * k + 1) (hq : 3 ≤ Nat.card F) (ht : t = 3 ∨ t = 4)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hno : ∀ W : Submodule F V, Module.finrank F W < t → ∃ B ∈ 𝒞, Disjoint B W)
    {T : Submodule F V} (hT : Module.finrank F T = t)
    (hTcov : ∀ A ∈ 𝒞, ¬ Disjoint A T) :
    Nat.card 𝒞 ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) -
        Nat.card F ^ (k * (k - 1)) *
          qBinom (Nat.card F) (Module.finrank F V - k - 1) (k - 1) +
        Nat.card F ^ k := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  set q := Nat.card F
  set HM := qBinom q (Module.finrank F V - 1) (k - 1) -
    q ^ (k * (k - 1)) * qBinom q (Module.finrank F V - k - 1) (k - 1) + q ^ k
  set X := qBinom q (2 * k - 1) (k - 2)
  have h17 : 17 * (qBinom q k 1 * X) ≤ 18 * HM := by
    have h := hm_seventeen_mul_qBinom_le_eighteen_hm (q := q) (v := Module.finrank F V) (k := k)
      hq (by omega) (by omega)
    simpa [X, HM, hv, show 2 * k + 1 - 2 = 2 * k - 1 by omega] using h
  have hstep1 : q ^ (k + 1) * qBinom q (2 * k - 2) (k - 3) ≤ X := by
    have hs := hm_pow_mul_qBinom_sub_sub_le (q := q) (m := 2 * k - 1) (r := k - 2) (s := 1)
      (by omega) (by omega) (by omega)
    simpa [X, show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega,
      show k - 2 - 1 = k - 3 by omega] using hs
  have hstep2 : q ^ (2 * (k + 1)) * qBinom q (2 * k - 3) (k - 4) ≤ X := by
    have hs := hm_pow_mul_qBinom_sub_sub_le (q := q) (m := 2 * k - 1) (r := k - 2) (s := 2)
      (by omega) (by omega) (by omega)
    simpa [X, show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - 2 = 2 * k - 3 by omega,
      show k - 2 - 2 = k - 4 by omega] using hs
  have hXpow : q ^ ((k - 2) * (k + 1)) ≤ X := by
    have hp := hm_pow_le_qBinom (q := q) (m := 2 * k - 1) (r := k - 2) (by omega) (by omega)
    simpa [X, show 2 * k - 1 - (k - 2) = k + 1 by omega] using hp
  by_contra hgt
  push Not at hgt
  have hpt_triv : ∀ P : Submodule F V, Module.finrank F P = 1 →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤
        qBinom q k 1 ^ 2 * qBinom q (2 * k - 2) (k - 3) := by
    intro P hP
    exact hm_covering_degree_bound (k := k) (t := 3) (M := qBinom q (2 * k - 2) (k - 3))
      hdim hinter (fun W hW ↦ hno W (by omega))
      (fun W hW ↦ by
        have h : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ W ≤ A} ≤
            Nat.card {A : Submodule F V // W ≤ A ∧ Module.finrank F A = k} :=
          hm_natCard_subtype_le_of_imp fun A ⟨hA, hWA⟩ ↦ ⟨hWA, hdim A hA⟩
        exact h.trans (by rw [hm_natCard_contains_eq hW (by omega), hv,
          show 2 * k + 1 - 3 = 2 * k - 2 by omega]))
      2 (by omega) P (by omega)
  set d2 : ℕ := qBinom q (k - 2) 1 * qBinom q (2 * k - 2) (k - 3) +
    (q ^ (k - 1) + q ^ (k - 2)) * qBinom q k 1 * qBinom q (2 * k - 3) (k - 4)
  have hdeg2_imp : ∀ L : Submodule F V, Module.finrank F L = 2 →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ L ≤ A} ≤ d2 := by
    intro L hL
    have hmeetL : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A L} ≤
        (q + 1) * (qBinom q k 1 ^ 2 * qBinom q (2 * k - 2) (k - 3)) := by
      have h := hm_natCard_meet_subspace_le hL hpt_triv
      rwa [hm_qBinom_two_one] at h
    have hmeetL_3 : 3 * Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A L} ≤
        2 * (qBinom q k 1 * X) := by
      have hsub : 3 * ((q + 1) * qBinom q k 1 * qBinom q (2 * k - 2) (k - 3)) ≤ 2 * X := by
        have hpos : 0 < (q - 1) * q ^ (k + 1) := Nat.mul_pos (by omega) (by positivity)
        apply Nat.le_of_mul_le_mul_left _ hpos
        have hq3 : 3 * (q + 1) ≤ 2 * (q - 1) * q := by zify [(by omega : 1 ≤ q)]; nlinarith
        calc
          (q - 1) * q ^ (k + 1) * (3 * ((q + 1) * qBinom q k 1 * qBinom q (2 * k - 2) (k - 3)))
            = 3 * (q + 1) * (qBinom q k 1 * (q - 1)) *
                (q ^ (k + 1) * qBinom q (2 * k - 2) (k - 3)) := by ring
          _ ≤ 3 * (q + 1) * q ^ k * X :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (hm_qBinom_one_right_mul_sub_one_le q k))
                hstep1
          _ ≤ (2 * (q - 1) * q) * q ^ k * X :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq3)
          _ = (q - 1) * q ^ (k + 1) * (2 * X) := by rw [pow_succ]; ring
      calc
        3 * Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A L}
          ≤ 3 * ((q + 1) * (qBinom q k 1 ^ 2 * qBinom q (2 * k - 2) (k - 3))) :=
            Nat.mul_le_mul_left 3 hmeetL
        _ = qBinom q k 1 * (3 * ((q + 1) * qBinom q k 1 * qBinom q (2 * k - 2) (k - 3))) := by
            ring
        _ ≤ qBinom q k 1 * (2 * X) := Nat.mul_le_mul_left _ hsub
        _ = 2 * (qBinom q k 1 * X) := by ring
    have h9 : 9 * (q ^ (2 * k) * qBinom q k 1) ≤ qBinom q k 1 * X := by
      have h9X : 9 * q ^ (2 * k) ≤ X := by
        have hexp : 2 * k + 2 ≤ (k - 2) * (k + 1) := by
          have hk4 : 4 ≤ k := hk
          have : (k - 4) * (k + 1) + (2 * k + 2) = (k - 2) * (k + 1) := by
            zify [hk4, (by omega : 2 ≤ k)]; ring
          omega
        calc
          9 * q ^ (2 * k) = 3 ^ 2 * q ^ (2 * k) := by norm_num
          _ ≤ q ^ 2 * q ^ (2 * k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
          _ = q ^ (2 * k + 2) := by rw [← pow_add, add_comm]
          _ ≤ q ^ ((k - 2) * (k + 1)) := Nat.pow_le_pow_right (by omega) hexp
          _ ≤ X := hXpow
      calc
        9 * (q ^ (2 * k) * qBinom q k 1) = qBinom q k 1 * (9 * q ^ (2 * k)) := by ring
        _ ≤ qBinom q k 1 * X := Nat.mul_le_mul_left _ h9X
    have hsp := hm_natCard_subtype_split (fun A ↦ A ∈ 𝒞) (fun A ↦ ¬ Disjoint A L)
    have hdisj_eq : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ ¬ Disjoint A L} =
        Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B L} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1, x.2.1, not_not.mp x.2.2⟩
          invFun := fun y ↦ ⟨y.1, y.2.1, not_not.mpr y.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hdisj_gt : q ^ (2 * k) * qBinom q k 1 <
        Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B L} := by
      have hqk_pos : 0 < q ^ k := pow_pos (by omega) k
      have hlt : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A L} +
          q ^ (2 * k) * qBinom q k 1 < HM := by omega
      have hC_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞} := rfl
      omega
    obtain ⟨𝒜, ℬ, h𝒜d, hℬd, hCr, h𝒜eq, hℬle⟩ :=
      hm_quotient_cross_projection (d := 2) (by omega) hdim hinter hL
    have hWdim : Module.finrank F (V ⧸ L) = 2 * k - 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      omega
    have hℬgt : qBinom q (Module.finrank F (V ⧸ L) - (k - 1)) 1 < Nat.card ℬ := by
      rw [hWdim, show 2 * k - 1 - (k - 1) = k by omega]
      change Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B L} ≤ q ^ (2 * k) * Nat.card ℬ
        at hℬle
      by_contra hle'
      push Not at hle'
      have := Nat.mul_le_mul_left (q ^ (2 * k)) hle'
      omega
    rw [h𝒜eq]
    have hcr3 := hm_natCard_le_of_cross_three (a := k - 2) (b := k) (by omega) (by omega)
      (by omega) h𝒜d hℬd hCr hℬgt
    simpa [d2, hWdim, show 2 * k - 1 - 1 = 2 * k - 2 by omega,
      show 2 * k - 1 - 2 = 2 * k - 3 by omega, show k - 2 - 1 = k - 3 by omega,
      show k - 2 - 2 = k - 4 by omega] using hcr3
  have hmeet3 : ∀ S : Submodule F V, Module.finrank F S = 3 →
      34 * Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A S} ≤ 21 * HM := by
    intro S hS
    have hpt_imp : ∀ P : Submodule F V, Module.finrank F P = 1 →
        Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤ qBinom q k 1 * d2 := by
      intro P hP
      have h := hm_covering_degree_bound (k := k) (t := 2) (M := d2) hdim hinter
        (fun W hW ↦ hno W (by omega)) hdeg2_imp 1 (by omega) P (by omega)
      simpa using h
    have hmeetS := hm_natCard_meet_subspace_le hS hpt_imp
    have hp1 : 4 * (qBinom q 3 1 * (qBinom q (k - 2) 1 * qBinom q (2 * k - 2) (k - 3))) ≤ X := by
      have hpos : 0 < (q - 1) ^ 2 * q ^ (k + 1) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hq4 : 4 ≤ (q - 1) ^ 2 := by zify [(by omega : 1 ≤ q)]; nlinarith
      calc
        (q - 1) ^ 2 * q ^ (k + 1) *
            (4 * (qBinom q 3 1 * (qBinom q (k - 2) 1 * qBinom q (2 * k - 2) (k - 3))))
          = 4 * (qBinom q 3 1 * (q - 1)) * (qBinom q (k - 2) 1 * (q - 1)) *
              (q ^ (k + 1) * qBinom q (2 * k - 2) (k - 3)) := by ring
        _ ≤ 4 * q ^ 3 * q ^ (k - 2) * X :=
            Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left 4 (hm_qBinom_one_right_mul_sub_one_le q 3))
              (hm_qBinom_one_right_mul_sub_one_le q (k - 2))) hstep1
        _ = 4 * q ^ (k + 1) * X := by
            rw [mul_assoc 4, ← pow_add, show 3 + (k - 2) = k + 1 by omega]
        _ ≤ (q - 1) ^ 2 * q ^ (k + 1) * X :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq4)
    have hp2 : 3 * (qBinom q 3 1 *
        ((q ^ (k - 1) + q ^ (k - 2)) * qBinom q k 1 * qBinom q (2 * k - 3) (k - 4))) ≤ X := by
      have hpos : 0 < (q - 1) ^ 2 * q ^ (2 * (k + 1)) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hq3 : 3 * (q + 1) ≤ (q - 1) ^ 2 * q := by zify [(by omega : 1 ≤ q)]; nlinarith
      have hsum_pow : q ^ (k - 1) + q ^ (k - 2) = (q + 1) * q ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; ring
      calc
        (q - 1) ^ 2 * q ^ (2 * (k + 1)) *
            (3 * (qBinom q 3 1 *
              ((q ^ (k - 1) + q ^ (k - 2)) * qBinom q k 1 * qBinom q (2 * k - 3) (k - 4))))
          = 3 * (q + 1) * q ^ (k - 2) * (qBinom q 3 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) *
              (q ^ (2 * (k + 1)) * qBinom q (2 * k - 3) (k - 4)) := by rw [hsum_pow]; ring
        _ ≤ 3 * (q + 1) * q ^ (k - 2) * q ^ 3 * q ^ k * X :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
              (hm_qBinom_one_right_mul_sub_one_le q 3))
              (hm_qBinom_one_right_mul_sub_one_le q k)) hstep2
        _ = (3 * (q + 1)) * q ^ (2 * k + 1) * X := by
            have : q ^ (k - 2) * q ^ 3 * q ^ k = q ^ (2 * k + 1) := by
              rw [← pow_add, ← pow_add, show k - 2 + 3 + k = 2 * k + 1 by omega]
            linear_combination X * (3 * (q + 1)) * this
        _ ≤ ((q - 1) ^ 2 * q) * q ^ (2 * k + 1) * X :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq3)
        _ = (q - 1) ^ 2 * q ^ (2 * (k + 1)) * X := by
            rw [mul_assoc ((q - 1) ^ 2), ← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have hd2_12 : 12 * (qBinom q 3 1 * d2) ≤ 7 * X := by
      have : qBinom q 3 1 * d2 =
          qBinom q 3 1 * (qBinom q (k - 2) 1 * qBinom q (2 * k - 2) (k - 3)) +
          qBinom q 3 1 *
            ((q ^ (k - 1) + q ^ (k - 2)) * qBinom q k 1 * qBinom q (2 * k - 3) (k - 4)) := by
        simp only [d2]; ring
      omega
    have h12 : 12 * Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A S} ≤
        7 * (qBinom q k 1 * X) := by
      calc
        12 * Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A S}
          ≤ 12 * (qBinom q 3 1 * (qBinom q k 1 * d2)) := Nat.mul_le_mul_left 12 hmeetS
        _ = qBinom q k 1 * (12 * (qBinom q 3 1 * d2)) := by ring
        _ ≤ qBinom q k 1 * (7 * X) := Nat.mul_le_mul_left _ hd2_12
        _ = 7 * (qBinom q k 1 * X) := by ring
    omega
  rcases ht with rfl | rfl
  · have hcov_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A T} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1, x.2, hTcov x.1 x.2⟩
          invFun := fun y ↦ ⟨y.1, y.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have := hmeet3 T hT
    omega
  · have h34_q3k : 34 * q ^ (3 * k) ≤ 13 * HM := by
      have hexp : 3 * k + 1 ≤ (k - 1) + (k - 2) * (k + 1) := by
        have hk4 : 4 ≤ k := hk
        have : (k - 4) * (k + 1) + (3 * k + 1) = (k - 1) + (k - 2) * (k + 1) := by
          zify [hk4, (by omega : 2 ≤ k), (by omega : 1 ≤ k)]; ring
        omega
      have h51 : 51 * q ^ (3 * k) ≤ 18 * HM := by
        calc
          51 * q ^ (3 * k) = 17 * (3 * q ^ (3 * k)) := by ring
          _ ≤ 17 * (q * q ^ (3 * k)) :=
              Nat.mul_le_mul_left 17 (Nat.mul_le_mul_right _ hq)
          _ = 17 * q ^ (3 * k + 1) := by rw [← pow_succ']
          _ ≤ 17 * q ^ ((k - 1) + (k - 2) * (k + 1)) :=
              Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (by omega) hexp)
          _ = 17 * (q ^ (k - 1) * q ^ ((k - 2) * (k + 1))) := by rw [pow_add]
          _ ≤ 17 * (qBinom q k 1 * X) :=
              Nat.mul_le_mul_left 17
                (Nat.mul_le_mul (hm_pow_pred_le_qBinom_one_right q (by omega)) hXpow)
          _ ≤ 18 * HM := h17
      omega
    have hdisj3_gt : ∀ S : Submodule F V, Module.finrank F S = 3 →
        q ^ (3 * k) < Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B S} := by
      intro S hS
      have hm := hmeet3 S hS
      have hsp := hm_natCard_subtype_split (fun A ↦ A ∈ 𝒞) (fun A ↦ ¬ Disjoint A S)
      have hdisj_eq : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ ¬ Disjoint A S} =
          Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B S} :=
        Nat.card_congr
          { toFun := fun x ↦ ⟨x.1, x.2.1, not_not.mp x.2.2⟩
            invFun := fun y ↦ ⟨y.1, y.2.1, not_not.mpr y.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hC_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞} := rfl
      omega
    have hq8 : 8 * q ≤ 3 * (q - 1) ^ 3 := by
      zify [(by omega : 1 ≤ q)]
      have hfac : 3 * ((q : ℤ) - 1) ^ 3 - 8 * (q : ℤ) = ((q : ℤ) - 3) * (3 * (q : ℤ) ^ 2 + 1) := by
        ring
      have hnn : 0 ≤ ((q : ℤ) - 3) * (3 * (q : ℤ) ^ 2 + 1) := by nlinarith
      linarith
    by_cases hk4 : k = 4
    · subst hk4
      have hdeg3 : ∀ S : Submodule F V, Module.finrank F S = 3 →
          Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ S ≤ A} ≤ qBinom q 3 1 := by
        intro S hS
        obtain ⟨𝒜, ℬ, h𝒜d, hℬd, hCr, h𝒜eq, hℬle⟩ :=
          hm_quotient_cross_projection (d := 3) (by omega) hdim hinter hS
        change Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B S} ≤ q ^ (3 * 4) * Nat.card ℬ
          at hℬle
        have hℬ2 : 2 ≤ Nat.card ℬ := by
          have hgt' := hdisj3_gt S hS
          by_contra hle1
          push Not at hle1
          have : q ^ (3 * 4) * Nat.card ℬ ≤ q ^ (3 * 4) * 1 := Nat.mul_le_mul_left _ (by omega)
          omega
        have hneℬ : Nonempty ℬ := (Nat.card_pos_iff.mp (by omega)).1
        obtain ⟨⟨Y₀, hY₀⟩⟩ := hneℬ
        have hexY₁ : ∃ Y₁ ∈ ℬ, Y₁ ≠ Y₀ := by
          by_contra hall
          push Not at hall
          have hle1 : Nat.card ℬ ≤ 1 := by
            let _ : Unique ℬ := { default := ⟨Y₀, hY₀⟩, uniq := fun y ↦ Subtype.ext (hall y.1 y.2) }
            rw [Nat.card_unique]
          omega
        obtain ⟨Y₁, hY₁, hY₁ne⟩ := hexY₁
        rw [h𝒜eq]
        exact hm_natCard_rank_one_le_of_cross_two (by omega) h𝒜d (hℬd Y₀ hY₀) (hℬd Y₁ hY₁)
          hY₁ne.symm (fun A hA ↦ hCr A hA Y₀ hY₀) (fun A hA ↦ hCr A hA Y₁ hY₁)
      have hpt4 : ∀ P : Submodule F V, Module.finrank F P = 1 →
          Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤ qBinom q 4 1 ^ 2 * qBinom q 3 1 := by
        intro P hP
        exact hm_covering_degree_bound (k := 4) (t := 3) (M := qBinom q 3 1) hdim hinter
          (fun W hW ↦ hno W (by omega)) hdeg3 2 (by omega) P (by omega)
      have htot4 : Nat.card 𝒞 ≤ qBinom q 4 1 * (qBinom q 4 1 ^ 2 * qBinom q 3 1) := by
        have hcov_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A T} :=
          Nat.card_congr
            { toFun := fun x ↦ ⟨x.1, x.2, hTcov x.1 x.2⟩
              invFun := fun y ↦ ⟨y.1, y.2.1⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcov_eq]
        exact hm_natCard_meet_subspace_le hT hpt4
      have hsub : 8 * (qBinom q 4 1 ^ 2 * qBinom q 3 1) ≤ 3 * X := by
        have hpos : 0 < (q - 1) ^ 3 := Nat.pow_pos (by omega)
        apply Nat.le_of_mul_le_mul_left _ hpos
        have hX10 : q ^ 10 ≤ X := by simpa using hXpow
        calc
          (q - 1) ^ 3 * (8 * (qBinom q 4 1 ^ 2 * qBinom q 3 1))
            = 8 * (qBinom q 4 1 * (q - 1)) ^ 2 * (qBinom q 3 1 * (q - 1)) := by ring
          _ ≤ 8 * (q ^ 4) ^ 2 * q ^ 3 :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_left 8
                  (Nat.pow_le_pow_left (hm_qBinom_one_right_mul_sub_one_le q 4) 2))
                (hm_qBinom_one_right_mul_sub_one_le q 3)
          _ = (8 * q) * q ^ 10 := by ring
          _ ≤ (3 * (q - 1) ^ 3) * X := Nat.mul_le_mul hq8 hX10
          _ = (q - 1) ^ 3 * (3 * X) := by ring
      have h8C : 8 * Nat.card 𝒞 ≤ 3 * (qBinom q 4 1 * X) := by
        calc
          8 * Nat.card 𝒞 ≤ 8 * (qBinom q 4 1 * (qBinom q 4 1 ^ 2 * qBinom q 3 1)) :=
            Nat.mul_le_mul_left 8 htot4
          _ = qBinom q 4 1 * (8 * (qBinom q 4 1 ^ 2 * qBinom q 3 1)) := by ring
          _ ≤ qBinom q 4 1 * (3 * X) := Nat.mul_le_mul_left _ hsub
          _ = 3 * (qBinom q 4 1 * X) := by ring
      omega
    · have hk5 : 5 ≤ k := by omega
      have hstep3 : q ^ (3 * (k + 1)) * qBinom q (2 * k - 4) (k - 5) ≤ X := by
        have hs := hm_pow_mul_qBinom_sub_sub_le (q := q) (m := 2 * k - 1) (r := k - 2) (s := 3)
          (by omega) (by omega) (by omega)
        simpa [X, show 2 * k - 1 - (k - 2) = k + 1 by omega,
          show 2 * k - 1 - 3 = 2 * k - 4 by omega,
          show k - 2 - 3 = k - 5 by omega] using hs
      set d3 : ℕ := qBinom q (k - 1) 1 * qBinom q (2 * k - 3) (k - 4) +
        q ^ (k - 1) * qBinom q k 1 * qBinom q (2 * k - 4) (k - 5)
      have hdeg3 : ∀ S : Submodule F V, Module.finrank F S = 3 →
          Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ S ≤ A} ≤ d3 := by
        intro S hS
        obtain ⟨𝒜, ℬ, h𝒜d, hℬd, hCr, h𝒜eq, hℬle⟩ :=
          hm_quotient_cross_projection (d := 3) (by omega) hdim hinter hS
        change Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B S} ≤ q ^ (3 * k) * Nat.card ℬ
          at hℬle
        have hWdim : Module.finrank F (V ⧸ S) = 2 * k - 2 := by
          have hadd := Submodule.finrank_quotient_add_finrank S
          omega
        have hℬ2 : 2 ≤ Nat.card ℬ := by
          have hgt' := hdisj3_gt S hS
          by_contra hle1
          push Not at hle1
          have : q ^ (3 * k) * Nat.card ℬ ≤ q ^ (3 * k) * 1 := Nat.mul_le_mul_left _ (by omega)
          omega
        have hneℬ : Nonempty ℬ := (Nat.card_pos_iff.mp (by omega)).1
        obtain ⟨⟨Y₀, hY₀⟩⟩ := hneℬ
        have hexY₁ : ∃ Y₁ ∈ ℬ, Y₁ ≠ Y₀ := by
          by_contra hall
          push Not at hall
          have hle1 : Nat.card ℬ ≤ 1 := by
            let _ : Unique ℬ := { default := ⟨Y₀, hY₀⟩, uniq := fun y ↦ Subtype.ext (hall y.1 y.2) }
            rw [Nat.card_unique]
          omega
        obtain ⟨Y₁, hY₁, hY₁ne⟩ := hexY₁
        rw [h𝒜eq]
        have hb := hm_natCard_le_of_cross_two (a := k - 3) (b := k) (by omega) (by omega) h𝒜d
          (hℬd Y₀ hY₀) (hℬd Y₁ hY₁) hY₁ne.symm
          (fun A hA ↦ hCr A hA Y₀ hY₀) (fun A hA ↦ hCr A hA Y₁ hY₁)
        simpa [d3, hWdim, show 2 * k - 2 - 1 = 2 * k - 3 by omega,
          show 2 * k - 2 - 2 = 2 * k - 4 by omega, show k - 3 - 1 = k - 4 by omega,
          show k - 3 - 2 = k - 5 by omega] using hb
      have hpt5 : ∀ P : Submodule F V, Module.finrank F P = 1 →
          Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤ qBinom q k 1 ^ 2 * d3 := by
        intro P hP
        exact hm_covering_degree_bound (k := k) (t := 3) (M := d3) hdim hinter
          (fun W hW ↦ hno W (by omega)) hdeg3 2 (by omega) P (by omega)
      have htot5 : Nat.card 𝒞 ≤ qBinom q 4 1 * (qBinom q k 1 ^ 2 * d3) := by
        have hcov_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A T} :=
          Nat.card_congr
            { toFun := fun x ↦ ⟨x.1, x.2, hTcov x.1 x.2⟩
              invFun := fun y ↦ ⟨y.1, y.2.1⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcov_eq]
        exact hm_natCard_meet_subspace_le hT hpt5
      have hp1 : 8 * (qBinom q 4 1 * qBinom q k 1 *
          (qBinom q (k - 1) 1 * qBinom q (2 * k - 3) (k - 4))) ≤ 3 * X := by
        have hpos : 0 < (q - 1) ^ 3 * q ^ (2 * (k + 1)) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
        apply Nat.le_of_mul_le_mul_left _ hpos
        calc
          (q - 1) ^ 3 * q ^ (2 * (k + 1)) *
              (8 * (qBinom q 4 1 * qBinom q k 1 *
                (qBinom q (k - 1) 1 * qBinom q (2 * k - 3) (k - 4))))
            = 8 * (qBinom q 4 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) *
                (qBinom q (k - 1) 1 * (q - 1)) *
                (q ^ (2 * (k + 1)) * qBinom q (2 * k - 3) (k - 4)) := by ring
          _ ≤ 8 * q ^ 4 * q ^ k * q ^ (k - 1) * X :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left 8 (hm_qBinom_one_right_mul_sub_one_le q 4))
                (hm_qBinom_one_right_mul_sub_one_le q k))
                (hm_qBinom_one_right_mul_sub_one_le q (k - 1))) hstep2
          _ = (8 * q) * q ^ (2 * (k + 1)) * X := by
              have : q ^ 4 * q ^ k * q ^ (k - 1) = q * q ^ (2 * (k + 1)) := by
                rw [← pow_add, ← pow_add, ← pow_succ',
                  show 4 + k + (k - 1) = 2 * (k + 1) + 1 by omega]
              linear_combination X * 8 * this
          _ ≤ (3 * (q - 1) ^ 3) * q ^ (2 * (k + 1)) * X :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq8)
          _ = (q - 1) ^ 3 * q ^ (2 * (k + 1)) * (3 * X) := by ring
      have hp2 : 8 * (qBinom q 4 1 * qBinom q k 1 *
          (q ^ (k - 1) * qBinom q k 1 * qBinom q (2 * k - 4) (k - 5))) ≤ X := by
        have hpos : 0 < (q - 1) ^ 3 * q ^ (3 * (k + 1)) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
        apply Nat.le_of_mul_le_mul_left _ hpos
        have h8q : 8 ≤ (q - 1) ^ 3 :=
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ (q - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        calc
          (q - 1) ^ 3 * q ^ (3 * (k + 1)) *
              (8 * (qBinom q 4 1 * qBinom q k 1 *
                (q ^ (k - 1) * qBinom q k 1 * qBinom q (2 * k - 4) (k - 5))))
            = 8 * q ^ (k - 1) * (qBinom q 4 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) ^ 2 *
                (q ^ (3 * (k + 1)) * qBinom q (2 * k - 4) (k - 5)) := by ring
          _ ≤ 8 * q ^ (k - 1) * q ^ 4 * (q ^ k) ^ 2 * X :=
              Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left _ (hm_qBinom_one_right_mul_sub_one_le q 4))
                (Nat.pow_le_pow_left (hm_qBinom_one_right_mul_sub_one_le q k) 2)) hstep3
          _ = 8 * q ^ (3 * (k + 1)) * X := by
              have : q ^ (k - 1) * q ^ 4 * (q ^ k) ^ 2 = q ^ (3 * (k + 1)) := by
                rw [← pow_mul, ← pow_add, ← pow_add, show k - 1 + 4 + k * 2 = 3 * (k + 1) by omega]
              linear_combination X * 8 * this
          _ ≤ (q - 1) ^ 3 * q ^ (3 * (k + 1)) * X :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8q)
      have h8C : 8 * Nat.card 𝒞 ≤ 4 * (qBinom q k 1 * X) := by
        have hsum : 8 * (qBinom q 4 1 * qBinom q k 1 * d3) ≤ 4 * X := by
          have : qBinom q 4 1 * qBinom q k 1 * d3 =
              qBinom q 4 1 * qBinom q k 1 *
                (qBinom q (k - 1) 1 * qBinom q (2 * k - 3) (k - 4)) +
              qBinom q 4 1 * qBinom q k 1 *
                (q ^ (k - 1) * qBinom q k 1 * qBinom q (2 * k - 4) (k - 5)) := by
            simp only [d3]; ring
          omega
        calc
          8 * Nat.card 𝒞 ≤ 8 * (qBinom q 4 1 * (qBinom q k 1 ^ 2 * d3)) :=
            Nat.mul_le_mul_left 8 htot5
          _ = qBinom q k 1 * (8 * (qBinom q 4 1 * qBinom q k 1 * d3)) := by ring
          _ ≤ qBinom q k 1 * (4 * X) := Nat.mul_le_mul_left _ hsum
          _ = 4 * (qBinom q k 1 * X) := by ring
      omega

end HiltonMilnerBound

/-- **Non-star Vector-Space Hilton–Milner Cardinality Bound ($k \ge 3$)**: over any finite
division ring $F$ of order $q = \mathrm{Nat.card}\,F \ge 3$ and any finite-dimensional left
$F$-vector space $V$ of dimension $v \ge 2k + 1$ ($k \ge 3$), every pairwise non-disjoint family
$\mathcal{C}$ of $k$-dimensional subspaces of $V$ having no common $1$-dimensional subspace
satisfies
$|\mathcal{C}| \le \binom{v - 1}{k - 1}_q - q^{k(k - 1)} \binom{v - k - 1}{k - 1}_q + q^k$. -/
theorem natCard_le_hiltonMilner_of_three_le
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : 3 ≤ k) (hkv : 2 * k + 1 ≤ Module.finrank F V)
    (hq : 3 ≤ Nat.card F) {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoStar : ¬ ∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) :
    Nat.card 𝒞 ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) -
        Nat.card F ^ (k * (k - 1)) *
          qBinom (Nat.card F) (Module.finrank F V - k - 1) (k - 1) +
        Nat.card F ^ k := by
  classical
  have _ : Finite (Submodule F V) := hm_finite_submodule
  by_cases hne : 𝒞.Nonempty
  · by_cases htau2 : ∃ L : Submodule F V, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L
    · obtain ⟨L, hL, hLcov⟩ := htau2
      exact natCard_le_hiltonMilner_of_tau_two hk hkv hq hdim hinter hnoStar hL hLcov
    · by_cases hk3 : k = 3
      · subst hk3
        exact natCard_le_hiltonMilner_k3_tau3 (by omega) hq hdim hinter htau2
      · have hk4 : 4 ≤ k := by omega
        let Pcov : ℕ → Prop := fun d ↦
          ∃ T : Submodule F V, Module.finrank F T = d ∧ ∀ A ∈ 𝒞, ¬ Disjoint A T
        have hexk : ∃ d, Pcov d := by
          obtain ⟨A₀, hA₀⟩ := hne
          exact ⟨k, A₀, hdim A₀ hA₀, fun A hA ↦ hinter A hA A₀ hA₀⟩
        let t := Nat.find hexk
        obtain ⟨T, hT, hTcov⟩ := Nat.find_spec hexk
        have htk : t ≤ k := by
          obtain ⟨A₀, hA₀⟩ := hne
          exact Nat.find_min' hexk ⟨A₀, hdim A₀ hA₀, fun A hA ↦ hinter A hA A₀ hA₀⟩
        have hno : ∀ W : Submodule F V, Module.finrank F W < t → ∃ B ∈ 𝒞, Disjoint B W := by
          intro W hW
          by_contra hall
          push Not at hall
          exact Nat.find_min hexk hW ⟨W, rfl, hall⟩
        have ht3 : 3 ≤ t := by
          by_contra hlt3
          have htle2 : t ≤ 2 := by omega
          obtain ⟨L, hTL, _, hLdim⟩ := hm_exists_le_and_le_and_finrank_eq (le_top : T ≤ ⊤) 2
            (by omega) (by rw [finrank_top]; omega)
          exact htau2 ⟨L, hLdim, fun A hA hdisj ↦ hTcov A hA (hdisj.mono_right hTL)⟩
        by_cases hcase : 2 * k + 2 ≤ Module.finrank F V ∨ 5 ≤ t
        · have hpt : ∀ P : Submodule F V, Module.finrank F P = 1 →
              Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤
                qBinom (Nat.card F) k 1 ^ (t - 1) *
                  qBinom (Nat.card F) (Module.finrank F V - t) (k - t) := by
            intro P hP
            exact hm_covering_degree_bound (k := k) (t := t)
              (M := qBinom (Nat.card F) (Module.finrank F V - t) (k - t)) hdim hinter hno
              (fun W hW ↦ by
                have h : Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ W ≤ A} ≤
                    Nat.card {A : Submodule F V // W ≤ A ∧ Module.finrank F A = k} :=
                  hm_natCard_subtype_le_of_imp fun A ⟨hA, hWA⟩ ↦ ⟨hWA, hdim A hA⟩
                exact h.trans (by rw [hm_natCard_contains_eq hW htk]))
              (t - 1) (by omega) P (by omega)
          have hcov_eq : Nat.card 𝒞 = Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A T} :=
            Nat.card_congr
              { toFun := fun x ↦ ⟨x.1, x.2, hTcov x.1 x.2⟩
                invFun := fun y ↦ ⟨y.1, y.2.1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have htot := hm_natCard_meet_subspace_le hT hpt
          rw [← hcov_eq, ← mul_assoc] at htot
          exact htot.trans (hm_covering_bound_le_of_large hq hk4 ht3 htk hkv hcase)
        · have hv_eq : Module.finrank F V = 2 * k + 1 := by omega
          have ht34 : t = 3 ∨ t = 4 := by omega
          exact natCard_le_hiltonMilner_k4_tau3_odd hk4 hv_eq hq ht34 hdim hinter hno hT hTcov
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

end PaperLib.Combinatorics.SetFamily

end
