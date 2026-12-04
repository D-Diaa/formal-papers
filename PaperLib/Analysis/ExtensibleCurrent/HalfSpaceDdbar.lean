/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.BigradedCoord
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpaceDolbeault

import PaperLib.Analysis.ExtensibleCurrent.DeRhamCohomology

/-!
# Bigraded Current Projections, Staircase Reduction, and Half-Space `∂∂̄`-Resolution

This module develops bigraded projection identities for complex currents—including dimensional
vanishing above the ambient complex dimension and commutation with `∂`, `∂̄`, and `d`—and applies
them together with the half-space extensible de Rham and Dolbeault resolutions to prove the
staircase bidegree reduction and the extensible `∂∂̄`-lemma on the complex upper half-space
`ℍ_n = Complex.complexUpperHalfSpace n hn`, accompanied by a sharpness counterexample showing that
off-diagonal components of an arbitrary `d`-primitive need not be `d`-closed.

## Main declarations

* **Bigraded current projection & vanishing**:
  `Distribution.currentBidegreeProjCLM_eq_zero_of_lt`,
  `Distribution.IsCurrentBidim.add`,
  `Distribution.IsCurrentBidim.neg`,
  `Distribution.IsCurrentBidim.sub`,
  `Distribution.IsCurrentBidim.smul`,
  `Distribution.IsCurrentBidim.currentBidegreeProjCLM_eq_zero_of_ne`,
  `Distribution.currentDelCLM_currentBidegreeProjCLM_zero_left`,
  `Distribution.currentDbarCLM_currentBidegreeProjCLM_zero_right`,
  `Distribution.currentBidegreeProjCLM_currentDelCLM`,
  `Distribution.currentBidegreeProjCLM_currentDbarCLM`,
  `Distribution.currentBidegreeProjCLM_currentExtDerivCLM`.
* **Half-space staircase reduction & `∂∂̄`-resolution**:
  `Distribution.exists_extensible_bidegree_staircase_halfSpace`,
  `Distribution.exists_extensible_currentDel_currentDbar_eq_halfSpace`.
* **Off-diagonal non-closedness counterexample**:
  `Distribution.exists_extensible_primitive_offDiag_not_closed_halfSpace`.
-/

public section

noncomputable section

open Complex Filter Finset Metric Set TopologicalSpace
open scoped Distributions Topology

namespace Distribution

/-! ### 1. Bigraded Current Projection and Vanishing Lemmas -/

section BigradedProjections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- On an open subset `Ω ⊆ ℂ^n`, the bidimension `(a, b)` projection vanishes whenever `n < a` or
`n < b`. -/
theorem currentBidegreeProjCLM_eq_zero_of_lt {n : ℕ}
    (Ω : Opens (EuclideanSpace ℂ (Fin n))) {r a b : ℕ} (h : n < a ∨ n < b) :
    currentBidegreeProjCLM Ω r a b = 0 := by
  by_cases hab : a + b = r
  · subst hab
    ext T ω
    rw [← currentOfBidegreeCoords_currentBidegreeCoordCLM Ω T, currentOfBidegreeCoords_apply,
      zero_apply, zero_apply]
    rcases h with ha | hb
    · have : IsEmpty (Fin a ↪o Fin n) := ⟨fun I ↦ by
        have hle := Fintype.card_le_of_injective I I.injective
        simp only [Fintype.card_fin] at hle
        omega⟩
      simp
    · have : IsEmpty (Fin b ↪o Fin n) := ⟨fun J ↦ by
        have hle := Fintype.card_le_of_injective J J.injective
        simp only [Fintype.card_fin] at hle
        omega⟩
      simp
  · exact currentBidegreeProjCLM_eq_zero_of_add_ne Ω hab

/-- Sum of two pure bidimension `(a, b)` currents has pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.add {Ω : Opens V} {r a b : ℕ} {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsCurrentBidim Ω r a b T₁) (h₂ : IsCurrentBidim Ω r a b T₂) :
    IsCurrentBidim Ω r a b (T₁ + T₂) := by
  rw [isCurrentBidim_iff, map_add, (isCurrentBidim_iff Ω r a b T₁).mp h₁,
    (isCurrentBidim_iff Ω r a b T₂).mp h₂]

/-- Negation of a pure bidimension `(a, b)` current has pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.neg {Ω : Opens V} {r a b : ℕ} {T : CurrentDim Ω r}
    (h : IsCurrentBidim Ω r a b T) :
    IsCurrentBidim Ω r a b (-T) := by
  rw [isCurrentBidim_iff, map_neg, (isCurrentBidim_iff Ω r a b T).mp h]

/-- Difference of two pure bidimension `(a, b)` currents has pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.sub {Ω : Opens V} {r a b : ℕ} {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsCurrentBidim Ω r a b T₁) (h₂ : IsCurrentBidim Ω r a b T₂) :
    IsCurrentBidim Ω r a b (T₁ - T₂) := by
  rw [isCurrentBidim_iff, map_sub, (isCurrentBidim_iff Ω r a b T₁).mp h₁,
    (isCurrentBidim_iff Ω r a b T₂).mp h₂]

/-- Complex scalar multiple of a pure bidimension `(a, b)` current has pure bidimension `(a, b)`. -/
theorem IsCurrentBidim.smul {Ω : Opens V} {r a b : ℕ} (c : ℂ) {T : CurrentDim Ω r}
    (h : IsCurrentBidim Ω r a b T) :
    IsCurrentBidim Ω r a b (c • T) := by
  rw [isCurrentBidim_iff, map_smul, (isCurrentBidim_iff Ω r a b T).mp h]

/-- Projecting a pure bidimension `(a, b)` current onto any distinct bidimension `(a', b')` yields
zero. -/
theorem IsCurrentBidim.currentBidegreeProjCLM_eq_zero_of_ne {Ω : Opens V} {r a b a' b' : ℕ}
    {T : CurrentDim Ω r} (hT : IsCurrentBidim Ω r a b T) (hne : a' ≠ a ∨ b' ≠ b) :
    currentBidegreeProjCLM Ω r a' b' T = 0 := by
  rw [← (isCurrentBidim_iff Ω r a b T).mp hT, currentBidegreeProjCLM_currentBidegreeProjCLM]
  have h : ¬ (a' = a ∧ b' = b) := fun ⟨h1, h2⟩ ↦ hne.elim (fun ha ↦ ha h1) (fun hb ↦ hb h2)
  simp [h]

/-- Boundary vanishing for `∂`: applying `currentDelCLM` to a pure bidimension `(0, r + 1)` current
gives zero. -/
theorem currentDelCLM_currentBidegreeProjCLM_zero_left (Ω : Opens V) (r : ℕ)
    (T : CurrentDim Ω (r + 1)) :
    currentDelCLM Ω r (currentBidegreeProjCLM Ω (r + 1) 0 (r + 1) T) = 0 := by
  ext ω
  simp only [currentDelCLM_apply, currentBidegreeProjCLM_apply, zero_apply]
  have h0 : Complex.testFormBidegreeProjCLM Ω (r + 1) 0 (r + 1)
      (Complex.testFormDelCLM Ω r ω) = 0 := by
    rw [Complex.testFormDelCLM_def, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    change Complex.testFormBidegreeProjCLM Ω (r + 1) 0 (r + 1)
      (Complex.testFormBidegreeProjCLM Ω (r + 1) (p + 1) (r - p) _) = 0
    simp [Complex.testFormBidegreeProjCLM_testFormBidegreeProjCLM]
  rw [h0, map_zero, mul_zero]

/-- Boundary vanishing for `∂̄`: applying `currentDbarCLM` to a pure bidimension `(r + 1, 0)`
current gives zero. -/
theorem currentDbarCLM_currentBidegreeProjCLM_zero_right (Ω : Opens V) (r : ℕ)
    (T : CurrentDim Ω (r + 1)) :
    currentDbarCLM Ω r (currentBidegreeProjCLM Ω (r + 1) (r + 1) 0 T) = 0 := by
  have h := currentDelCLM_currentBidegreeProjCLM_zero_left Ω r (currentConjMap Ω (r + 1) T)
  rw [← currentConjMap_currentBidegreeProjCLM, ← currentConjMap_currentDbarCLM] at h
  have h' := congrArg (currentConjMap Ω r) h
  rw [currentConjMap_currentConjMap] at h'
  rw [h']
  ext ω; simp

private lemma isCurrentBidim_currentDelCLM_of_eq {Ω : Opens V} {r a b : ℕ} (hab : a + b = r)
    {T : CurrentDim Ω (r + 1)} (hT : IsCurrentBidim Ω (r + 1) (a + 1) b T) :
    IsCurrentBidim Ω r a b (currentDelCLM Ω r T) := by
  subst hab
  exact hT.currentDelCLM

/-- Commutation of bidimension projection with `currentDelCLM`: the `(a, b)`-component of `∂T` is
`∂` applied to the `(a + 1, b)`-component of `T`. -/
theorem currentBidegreeProjCLM_currentDelCLM (Ω : Opens V) {r : ℕ} (a b : ℕ)
    (T : CurrentDim Ω (r + 1)) :
    currentBidegreeProjCLM Ω r a b (currentDelCLM Ω r T) =
      currentDelCLM Ω r (currentBidegreeProjCLM Ω (r + 1) (a + 1) b T) := by
  by_cases hab : a + b = r
  · conv_lhs => rw [← sum_currentBidegreeProjCLM Ω T]
    rw [map_sum, map_sum, Finset.sum_eq_single (a + 1)]
    · have hsub : r + 1 - (a + 1) = b := by omega
      rw [hsub]
      have hbi : IsCurrentBidim Ω r a b
          (currentDelCLM Ω r (currentBidegreeProjCLM Ω (r + 1) (a + 1) b T)) :=
        isCurrentBidim_currentDelCLM_of_eq hab (isCurrentBidim_currentBidegreeProjCLM Ω _ _ _ T)
      exact (isCurrentBidim_iff Ω r a b _).mp hbi
    · intro k hk hkne
      have hkle : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      cases k with
      | zero =>
        simp [currentDelCLM_currentBidegreeProjCLM_zero_left]
      | succ k' =>
        have hsum : k' + (r + 1 - (k' + 1)) = r := by omega
        have hbi : IsCurrentBidim Ω r k' (r + 1 - (k' + 1))
            (currentDelCLM Ω r (currentBidegreeProjCLM Ω (r + 1) (k' + 1) (r + 1 - (k' + 1)) T)) :=
          isCurrentBidim_currentDelCLM_of_eq hsum (isCurrentBidim_currentBidegreeProjCLM Ω _ _ _ T)
        exact hbi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [currentBidegreeProjCLM_eq_zero_of_add_ne Ω hab,
      currentBidegreeProjCLM_eq_zero_of_add_ne Ω (by omega : a + 1 + b ≠ r + 1),
      zero_apply, zero_apply, map_zero]

/-- Commutation of bidimension projection with `currentDbarCLM`: the `(a, b)`-component of `∂̄T` is
`∂̄` applied to the `(a, b + 1)`-component of `T`. -/
theorem currentBidegreeProjCLM_currentDbarCLM (Ω : Opens V) {r : ℕ} (a b : ℕ)
    (T : CurrentDim Ω (r + 1)) :
    currentBidegreeProjCLM Ω r a b (currentDbarCLM Ω r T) =
      currentDbarCLM Ω r (currentBidegreeProjCLM Ω (r + 1) a (b + 1) T) := by
  have h := currentBidegreeProjCLM_currentDelCLM Ω b a (currentConjMap Ω (r + 1) T)
  rw [← currentConjMap_currentDbarCLM, ← currentConjMap_currentBidegreeProjCLM,
    ← currentConjMap_currentBidegreeProjCLM, ← currentConjMap_currentDbarCLM] at h
  have h' := congrArg (currentConjMap Ω r) h
  simpa only [currentConjMap_currentConjMap] using h'

/-- Commutation of bidimension projection with `currentExtDerivCLM`: the `(a, b)`-component of `dT`
equals `∂` of the `(a + 1, b)`-component plus `∂̄` of the `(a, b + 1)`-component of `T`. -/
theorem currentBidegreeProjCLM_currentExtDerivCLM (Ω : Opens V) {r : ℕ} (a b : ℕ)
    (T : CurrentDim Ω (r + 1)) :
    currentBidegreeProjCLM Ω r a b (currentExtDerivCLM Ω r T) =
      currentDelCLM Ω r (currentBidegreeProjCLM Ω (r + 1) (a + 1) b T) +
        currentDbarCLM Ω r (currentBidegreeProjCLM Ω (r + 1) a (b + 1) T) := by
  rw [← currentDelCLM_add_currentDbarCLM, map_add,
    currentBidegreeProjCLM_currentDelCLM, currentBidegreeProjCLM_currentDbarCLM]

end BigradedProjections

/-! ### 2. Staircase Bidegree Reduction and `∂∂̄`-Resolution on `complexUpperHalfSpace` -/

section HalfSpaceDdbarResolution

private lemma exists_extensible_dbar_bidim_halfSpace {n r a b : ℕ} (hn : 1 ≤ n)
    (ha : a ≤ n) (hb : b + 1 ≤ n) (hab : a + b = r)
    {T : CurrentDim (Complex.complexUpperHalfSpace n hn) r}
    (hExt : IsExtensibleCurrent T)
    (hBi : IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r a b T)
    (hCl : IsDbarClosedCurrentDim T) :
    ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (r + 1) a (b + 1) S ∧
      currentDbarCLM (Complex.complexUpperHalfSpace n hn) r S = T := by
  have hgen : ∀ (r' : ℕ) (hr : 2 * n - ((n - a) + (n - b)) = r')
      (T : CurrentDim (Complex.complexUpperHalfSpace n hn) r'),
      IsExtensibleCurrent T →
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r' a b T →
      IsDbarClosedCurrentDim T →
      ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (r' + 1),
        IsExtensibleCurrent S ∧
        IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (r' + 1) a (b + 1) S ∧
        currentDbarCLM (Complex.complexUpperHalfSpace n hn) r' S = T := by
    intro r' hr T hE hB hC
    subst hr
    have hna : n - (n - a) = a := by omega
    have hnb : n - (n - b) = b := by omega
    have hBi' : IsCurrentBidegree (n - a) (n - b) T := by
      rw [isCurrentBidegree_iff, hna, hnb]; exact hB
    obtain ⟨S, hSE, hSB, hSeq⟩ :=
      exists_extensible_currentDbarCLM_eq_halfSpace hn (by omega) (by omega) (by omega)
        T hE hBi' hC
    rw [hna, hnb] at hSB
    exact ⟨S, hSE, hSB, hSeq⟩
  exact hgen r (by omega) T hExt hBi hCl

private lemma exists_extensible_del_bidim_halfSpace {n r a b : ℕ} (hn : 1 ≤ n)
    (ha : a + 1 ≤ n) (hb : b ≤ n) (hab : a + b = r)
    {T : CurrentDim (Complex.complexUpperHalfSpace n hn) r}
    (hExt : IsExtensibleCurrent T)
    (hBi : IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r a b T)
    (hCl : IsDelClosedCurrentDim T) :
    ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (r + 1) (a + 1) b S ∧
      currentDelCLM (Complex.complexUpperHalfSpace n hn) r S = T := by
  have hgen : ∀ (r' : ℕ) (hr : 2 * n - ((n - a) + (n - b)) = r')
      (T : CurrentDim (Complex.complexUpperHalfSpace n hn) r'),
      IsExtensibleCurrent T →
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r' a b T →
      IsDelClosedCurrentDim T →
      ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (r' + 1),
        IsExtensibleCurrent S ∧
        IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (r' + 1) (a + 1) b S ∧
        currentDelCLM (Complex.complexUpperHalfSpace n hn) r' S = T := by
    intro r' hr T hE hB hC
    subst hr
    have hna : n - (n - a) = a := by omega
    have hnb : n - (n - b) = b := by omega
    have hBi' : IsCurrentBidegree (n - a) (n - b) T := by
      rw [isCurrentBidegree_iff, hna, hnb]; exact hB
    obtain ⟨S, hSE, hSB, hSeq⟩ :=
      exists_extensible_currentDelCLM_eq_halfSpace hn (by omega) (by omega) (by omega)
        T hE hBi' hC
    rw [hna, hnb] at hSB
    exact ⟨S, hSE, hSB, hSeq⟩
  exact hgen r (by omega) T hExt hBi hCl

private lemma exists_upper_eliminated_halfSpace {n r a₀ b₀ : ℕ} (hn : 1 ≤ n)
    (hb₀ : b₀ + 1 ≤ n) (hab : a₀ + b₀ = r)
    {T : CurrentDim (Complex.complexUpperHalfSpace n hn) r}
    (hT_bi : IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r a₀ b₀ T)
    {μ₀ : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1)}
    (hμ₀_ext : IsExtensibleCurrent μ₀)
    (hμ₀_eq : currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) r μ₀ = T) :
    ∀ d : ℕ, d ≤ n →
      ∃ μ : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1),
        IsExtensibleCurrent μ ∧
        currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) r μ = T ∧
        ∀ k, a₀ + 1 + (n - d) < k →
          currentBidegreeProjCLM (Complex.complexUpperHalfSpace n hn) (r + 1) k (r + 1 - k) μ =
            0 := by
  let Ω := Complex.complexUpperHalfSpace n hn
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨μ₀, hμ₀_ext, hμ₀_eq, fun k hk ↦ ?_⟩
    rw [currentBidegreeProjCLM_eq_zero_of_lt Ω (Or.inl (by omega)), zero_apply]
  | succ d ih =>
    intro hd
    obtain ⟨μ, hμ_ext, hμ_eq, hμ_van⟩ := ih (by omega)
    let k₁ : ℕ := a₀ + 1 + (n - d)
    by_cases hbound : n < k₁ ∨ r + 1 < k₁
    · refine ⟨μ, hμ_ext, hμ_eq, fun k hk ↦ ?_⟩
      by_cases hkeq : k = k₁
      · subst hkeq
        rcases hbound with hkn | hkr
        · rw [currentBidegreeProjCLM_eq_zero_of_lt Ω (Or.inl hkn), zero_apply]
        · rw [currentBidegreeProjCLM_eq_zero_of_add_ne Ω (by omega), zero_apply]
      · exact hμ_van k (by omega)
    · push Not at hbound
      rcases hbound with ⟨hk₁n, hk₁r⟩
      let l₁ : ℕ := r + 1 - k₁
      let c₁ : CurrentDim Ω (r + 1) := currentBidegreeProjCLM Ω (r + 1) k₁ l₁ μ
      have hc₁_cl : IsDbarClosedCurrentDim c₁ := by
        rw [isDbarClosedCurrentDim_succ]
        cases hl₁ : l₁ with
        | zero =>
          have hk₁eq : k₁ = r + 1 := by omega
          dsimp only [c₁]
          rw [hl₁, hk₁eq]
          exact currentDbarCLM_currentBidegreeProjCLM_zero_right Ω r μ
        | succ l' =>
          have hproj0 : currentBidegreeProjCLM Ω r k₁ l' (currentExtDerivCLM Ω r μ) = 0 := by
            rw [hμ_eq]
            exact hT_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
          rw [currentBidegreeProjCLM_currentExtDerivCLM] at hproj0
          have hnext : currentBidegreeProjCLM Ω (r + 1) (k₁ + 1) l' μ = 0 := by
            have hsub : r + 1 - (k₁ + 1) = l' := by omega
            rw [← hsub]
            exact hμ_van (k₁ + 1) (by omega)
          rw [hnext, map_zero, zero_add] at hproj0
          dsimp only [c₁]
          rw [hl₁]
          exact hproj0
      obtain ⟨α, hα_ext, hα_bi, hα_eq⟩ :=
        exists_extensible_dbar_bidim_halfSpace hn hk₁n (by omega : l₁ + 1 ≤ n)
          (by omega : k₁ + l₁ = r + 1) (hμ_ext.currentBidegreeProjCLM k₁ l₁)
          (isCurrentBidim_currentBidegreeProjCLM Ω (r + 1) k₁ l₁ μ) hc₁_cl
      refine ⟨μ - currentExtDerivCLM Ω (r + 1) α, hμ_ext.sub hα_ext.currentExtDerivCLM,
        by rw [map_sub, currentExtDerivCLM_currentExtDerivCLM, sub_zero, hμ_eq], fun k hk ↦ ?_⟩
      rw [map_sub, currentBidegreeProjCLM_currentExtDerivCLM]
      have hdel0 : currentBidegreeProjCLM Ω (r + 2) (k + 1) (r + 1 - k) α = 0 :=
        hα_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
      rw [hdel0, map_zero, zero_add]
      by_cases hkeq : k = k₁
      · subst hkeq
        have hsub : r + 1 - k₁ = l₁ := rfl
        rw [hsub, (isCurrentBidim_iff Ω (r + 2) k₁ (l₁ + 1) α).mp hα_bi, hα_eq, sub_self]
      · have hdbar0 : currentBidegreeProjCLM Ω (r + 2) k (r + 1 - k + 1) α = 0 :=
          hα_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl hkeq)
        rw [hμ_van k (by omega), hdbar0, map_zero, sub_zero]

private lemma exists_lower_eliminated_halfSpace {n r a₀ b₀ : ℕ} (hn : 1 ≤ n)
    (ha₀ : a₀ + 1 ≤ n) (hab : a₀ + b₀ = r)
    {T : CurrentDim (Complex.complexUpperHalfSpace n hn) r}
    (hT_bi : IsCurrentBidim (Complex.complexUpperHalfSpace n hn) r a₀ b₀ T)
    {μ_up : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1)}
    (hμ_up_ext : IsExtensibleCurrent μ_up)
    (hμ_up_eq : currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) r μ_up = T)
    (hμ_up_hi : ∀ k, a₀ + 1 < k →
      currentBidegreeProjCLM (Complex.complexUpperHalfSpace n hn) (r + 1) k (r + 1 - k) μ_up = 0) :
    ∀ m : ℕ, m ≤ a₀ →
      ∃ μ : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1),
        IsExtensibleCurrent μ ∧
        currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) r μ = T ∧
        (∀ k, a₀ + 1 < k →
          currentBidegreeProjCLM (Complex.complexUpperHalfSpace n hn) (r + 1) k (r + 1 - k) μ =
            0) ∧
        (∀ k, k < m →
          currentBidegreeProjCLM (Complex.complexUpperHalfSpace n hn) (r + 1) k (r + 1 - k) μ =
            0) := by
  let Ω := Complex.complexUpperHalfSpace n hn
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨μ_up, hμ_up_ext, hμ_up_eq, hμ_up_hi, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    intro hm
    obtain ⟨μ, hμ_ext, hμ_eq, hμ_hi, hμ_lo⟩ := ih (by omega)
    let l₁ : ℕ := r + 1 - m
    by_cases hln : n < l₁
    · refine ⟨μ, hμ_ext, hμ_eq, hμ_hi, fun k hk ↦ ?_⟩
      by_cases hkeq : k = m
      · subst hkeq
        rw [currentBidegreeProjCLM_eq_zero_of_lt Ω (Or.inr hln), zero_apply]
      · exact hμ_lo k (by omega)
    · push Not at hln
      let c₁ : CurrentDim Ω (r + 1) := currentBidegreeProjCLM Ω (r + 1) m l₁ μ
      have hc₁_cl : IsDelClosedCurrentDim c₁ := by
        rw [isDelClosedCurrentDim_succ]
        cases hm0 : m with
        | zero =>
          have hl₁eq : l₁ = r + 1 := by omega
          dsimp only [c₁]
          rw [hm0, hl₁eq]
          exact currentDelCLM_currentBidegreeProjCLM_zero_left Ω r μ
        | succ m' =>
          have hproj0 : currentBidegreeProjCLM Ω r m' l₁ (currentExtDerivCLM Ω r μ) = 0 := by
            rw [hμ_eq]
            exact hT_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
          rw [currentBidegreeProjCLM_currentExtDerivCLM] at hproj0
          have hprev : currentBidegreeProjCLM Ω (r + 1) m' (l₁ + 1) μ = 0 := by
            have hsub : r + 1 - m' = l₁ + 1 := by omega
            rw [← hsub]
            exact hμ_lo m' (by omega)
          rw [hprev, map_zero, add_zero] at hproj0
          dsimp only [c₁]
          rw [hm0]
          exact hproj0
      obtain ⟨β, hβ_ext, hβ_bi, hβ_eq⟩ :=
        exists_extensible_del_bidim_halfSpace hn (by omega : m + 1 ≤ n) hln
          (by omega : m + l₁ = r + 1) (hμ_ext.currentBidegreeProjCLM m l₁)
          (isCurrentBidim_currentBidegreeProjCLM Ω (r + 1) m l₁ μ) hc₁_cl
      refine ⟨μ - currentExtDerivCLM Ω (r + 1) β, hμ_ext.sub hβ_ext.currentExtDerivCLM,
        by rw [map_sub, currentExtDerivCLM_currentExtDerivCLM, sub_zero, hμ_eq],
        fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [map_sub, currentBidegreeProjCLM_currentExtDerivCLM,
          hβ_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega)),
          hβ_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega)),
          map_zero, map_zero, add_zero, hμ_hi k hk, sub_zero]
      · rw [map_sub, currentBidegreeProjCLM_currentExtDerivCLM]
        have hdbar0 : currentBidegreeProjCLM Ω (r + 2) k (r + 1 - k + 1) β = 0 :=
          hβ_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
        rw [hdbar0, map_zero, add_zero]
        by_cases hkeq : k = m
        · rw [hkeq]
          have hsub : r + 1 - m = l₁ := rfl
          rw [hsub, (isCurrentBidim_iff Ω (r + 2) (m + 1) l₁ β).mp hβ_bi, hβ_eq, sub_self]
        · have hdel0 : currentBidegreeProjCLM Ω (r + 2) (k + 1) (r + 1 - k) β = 0 :=
            hβ_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
          rw [hμ_lo k (by omega), hdel0, map_zero, sub_zero]

/-- **Staircase bidegree reduction on `complexUpperHalfSpace`**: every `d`-closed extensible
`(p, q)`-current `T` on `ℍ_n` (`1 ≤ p, q ≤ n`) admits an extensible `d`-primitive `μ₁ + μ₂` with
`μ₁` of pure bidimension `(n - p + 1, n - q)` (bidegree `(p - 1, q)`) and `∂̄`-closed, `μ₂` of pure
bidimension `(n - p, n - q + 1)` (bidegree `(p, q - 1)`) and `∂`-closed, satisfying
`d(μ₁ + μ₂) = T` and `∂μ₁ + ∂̄μ₂ = T`. -/
theorem exists_extensible_bidegree_staircase_halfSpace {n p q : ℕ} (hn : 1 ≤ n)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (T : CurrentDim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q)))
    (hExt : IsExtensibleCurrent T) (hBi : IsCurrentBidegree p q T)
    (hClosed : IsClosedCurrentDim T) :
    ∃ μ₁ μ₂ : CurrentDim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 1),
      IsExtensibleCurrent μ₁ ∧
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 1)
        (n - p + 1) (n - q) μ₁ ∧
      IsDbarClosedCurrentDim μ₁ ∧
      IsExtensibleCurrent μ₂ ∧
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 1)
        (n - p) (n - q + 1) μ₂ ∧
      IsDelClosedCurrentDim μ₂ ∧
      currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q)) (μ₁ + μ₂) = T ∧
      currentDelCLM (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q)) μ₁ +
        currentDbarCLM (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q)) μ₂ = T := by
  let Ω := Complex.complexUpperHalfSpace n hn
  let r : ℕ := 2 * n - (p + q)
  let a₀ : ℕ := n - p
  let b₀ : ℕ := n - q
  have hT_bi : IsCurrentBidim Ω r a₀ b₀ T := (isCurrentBidegree_iff p q T).mp hBi
  have hab : a₀ + b₀ = r := by omega
  obtain ⟨μ₀, hμ₀_ext, hμ₀_eq⟩ :=
    exists_extensible_currentExtDerivCLM_eq_complexUpperHalfSpace hn (by omega : r < 2 * n)
      hExt hClosed
  obtain ⟨μ_up, hμ_up_ext, hμ_up_eq, hμ_up_van⟩ :=
    exists_upper_eliminated_halfSpace hn (by omega : b₀ + 1 ≤ n) hab
      hT_bi hμ₀_ext hμ₀_eq n le_rfl
  have hμ_up_hi : ∀ k, a₀ + 1 < k →
      currentBidegreeProjCLM Ω (r + 1) k (r + 1 - k) μ_up = 0 :=
    fun k hk ↦ hμ_up_van k (by omega)
  obtain ⟨μ, hμ_ext, hμ_eq, hμ_hi, hμ_lo⟩ :=
    exists_lower_eliminated_halfSpace hn (by omega : a₀ + 1 ≤ n) hab hT_bi
      hμ_up_ext hμ_up_eq hμ_up_hi a₀ le_rfl
  let μ₁ : CurrentDim Ω (r + 1) := currentBidegreeProjCLM Ω (r + 1) (a₀ + 1) b₀ μ
  let μ₂ : CurrentDim Ω (r + 1) := currentBidegreeProjCLM Ω (r + 1) a₀ (b₀ + 1) μ
  have hμ_split : μ₁ + μ₂ = μ := by
    rw [← sum_currentBidegreeProjCLM Ω μ]
    have hsub1 : r + 1 - (a₀ + 1) = b₀ := by omega
    have hsub2 : r + 1 - a₀ = b₀ + 1 := by omega
    have hsubset : ({a₀, a₀ + 1} : Finset ℕ) ⊆ Finset.range (r + 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      rcases hk with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsubset]
    · rw [Finset.sum_pair (by omega : a₀ ≠ a₀ + 1), hsub2, hsub1]
      exact add_comm μ₁ μ₂
    · intro k _ hk_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
      by_cases hlt : k < a₀
      · exact hμ_lo k hlt
      · exact hμ_hi k (by omega)
  have hμ₁_cl : IsDbarClosedCurrentDim μ₁ := by
    rw [isDbarClosedCurrentDim_succ]
    cases hb₀ : b₀ with
    | zero =>
      have haeq : a₀ + 1 = r + 1 := by omega
      dsimp only [μ₁]
      rw [hb₀, haeq]
      exact currentDbarCLM_currentBidegreeProjCLM_zero_right Ω r μ
    | succ b' =>
      have hproj0 : currentBidegreeProjCLM Ω r (a₀ + 1) b' (currentExtDerivCLM Ω r μ) = 0 := by
        rw [hμ_eq]
        exact hT_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
      rw [currentBidegreeProjCLM_currentExtDerivCLM] at hproj0
      have hhi : currentBidegreeProjCLM Ω (r + 1) (a₀ + 2) b' μ = 0 := by
        have hsub : r + 1 - (a₀ + 2) = b' := by omega
        rw [← hsub]
        exact hμ_hi (a₀ + 2) (by omega)
      rw [hhi, map_zero, zero_add] at hproj0
      dsimp only [μ₁]
      rw [hb₀]
      exact hproj0
  have hμ₂_cl : IsDelClosedCurrentDim μ₂ := by
    rw [isDelClosedCurrentDim_succ]
    cases ha₀ : a₀ with
    | zero =>
      have hbeq : b₀ + 1 = r + 1 := by omega
      dsimp only [μ₂]
      rw [ha₀, hbeq]
      exact currentDelCLM_currentBidegreeProjCLM_zero_left Ω r μ
    | succ a' =>
      have hproj0 : currentBidegreeProjCLM Ω r a' (b₀ + 1) (currentExtDerivCLM Ω r μ) = 0 := by
        rw [hμ_eq]
        exact hT_bi.currentBidegreeProjCLM_eq_zero_of_ne (Or.inl (by omega))
      rw [currentBidegreeProjCLM_currentExtDerivCLM] at hproj0
      have hlo : currentBidegreeProjCLM Ω (r + 1) a' (b₀ + 2) μ = 0 := by
        have hsub : r + 1 - a' = b₀ + 2 := by omega
        rw [← hsub]
        exact hμ_lo a' (by omega)
      rw [hlo, map_zero, add_zero] at hproj0
      dsimp only [μ₂]
      rw [ha₀]
      exact hproj0
  have hExtEq : currentExtDerivCLM Ω r (μ₁ + μ₂) = T := by rw [hμ_split, hμ_eq]
  have hSplitEq : currentDelCLM Ω r μ₁ + currentDbarCLM Ω r μ₂ = T := by
    rw [← hExtEq, ← currentDelCLM_add_currentDbarCLM, map_add, map_add,
      (isDelClosedCurrentDim_succ μ₂).mp hμ₂_cl,
      (isDbarClosedCurrentDim_succ μ₁).mp hμ₁_cl, add_zero, zero_add]
  exact ⟨μ₁, μ₂, hμ_ext.currentBidegreeProjCLM _ _,
    isCurrentBidim_currentBidegreeProjCLM Ω (r + 1) (a₀ + 1) b₀ μ, hμ₁_cl,
    hμ_ext.currentBidegreeProjCLM _ _,
    isCurrentBidim_currentBidegreeProjCLM Ω (r + 1) a₀ (b₀ + 1) μ, hμ₂_cl,
    hExtEq, hSplitEq⟩

/-- **Extensible `∂∂̄`-resolution on `complexUpperHalfSpace`**: for every `1 ≤ n`, `1 ≤ p ≤ n`,
`1 ≤ q ≤ n`, and every `d`-closed extensible `(p, q)`-current `T` on `ℍ_n`, there exists an
extensible current `S` of pure bidimension `(n - p + 1, n - q + 1)` (bidegree `(p - 1, q - 1)`) on
`ℍ_n` such that `∂(∂̄ S) = T`. -/
theorem exists_extensible_currentDel_currentDbar_eq_halfSpace {n p q : ℕ} (hn : 1 ≤ n)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (T : CurrentDim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q)))
    (hExt : IsExtensibleCurrent T) (hBi : IsCurrentBidegree p q T)
    (hClosed : IsClosedCurrentDim T) :
    ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 2),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 2)
        (n - p + 1) (n - q + 1) S ∧
      currentDelCLM (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q))
        (currentDbarCLM (Complex.complexUpperHalfSpace n hn) (2 * n - (p + q) + 1) S) = T := by
  let Ω := Complex.complexUpperHalfSpace n hn
  let r : ℕ := 2 * n - (p + q)
  obtain ⟨μ₁, μ₂, hμ₁_ext, hμ₁_bi, hμ₁_cl, hμ₂_ext, hμ₂_bi, hμ₂_cl, _, hsum⟩ :=
    exists_extensible_bidegree_staircase_halfSpace hn hp1 hpn hq1 hqn T hExt hBi hClosed
  obtain ⟨v₁, hv₁_ext, hv₁_bi, hv₁_eq⟩ :=
    exists_extensible_dbar_bidim_halfSpace hn (by omega : n - p + 1 ≤ n)
      (by omega : n - q + 1 ≤ n) (by omega : (n - p + 1) + (n - q) = r + 1)
      hμ₁_ext hμ₁_bi hμ₁_cl
  obtain ⟨v₂, hv₂_ext, hv₂_bi, hv₂_eq⟩ :=
    exists_extensible_del_bidim_halfSpace hn (by omega : n - p + 1 ≤ n)
      (by omega : n - q + 1 ≤ n) (by omega : (n - p) + (n - q + 1) = r + 1)
      hμ₂_ext hμ₂_bi hμ₂_cl
  refine ⟨v₁ - v₂, hv₁_ext.sub hv₂_ext, hv₁_bi.sub hv₂_bi, ?_⟩
  rw [map_sub, map_sub, hv₁_eq]
  have hanti := currentDelCLM_dbar_add_dbar_del Ω r v₂
  have hneg : -(currentDelCLM Ω r (currentDbarCLM Ω (r + 1) v₂)) =
      currentDbarCLM Ω r (currentDelCLM Ω (r + 1) v₂) :=
    (eq_neg_of_add_eq_zero_right hanti).symm
  rw [sub_eq_add_neg, hneg, hv₂_eq, hsum]

end HalfSpaceDdbarResolution

/-! ### 3. Off-Diagonal Non-Closedness Counterexample -/

section OffDiagCounterexample

private lemma removeOrderEmb_injective_right {n b : ℕ} (K : Fin (b + 1) ↪o Fin n)
    {s₁ s₂ : Fin (b + 1)} (h : Complex.removeOrderEmb K s₁ = Complex.removeOrderEmb K s₂) :
    s₁ = s₂ := by
  by_contra hne
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne
  have hEq : Complex.removeOrderEmb K s₁ t = Complex.removeOrderEmb K s₂ t :=
    congrArg (fun f : Fin b ↪o Fin n ↦ f t) h
  simp only [Complex.removeOrderEmb_apply, ht] at hEq
  exact Fin.succAbove_ne s₁ t (K.injective hEq)

private lemma cast_alternating_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (α : E [⋀^Fin k₁]→L[ℝ] ℂ) (v : Fin k₂ → E) :
    (h ▸ α : E [⋀^Fin k₂]→L[ℝ] ℂ) v = α (v ∘ finCongr h) := by
  subst h; rfl

private lemma cast_testForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} {k₁ k₂ : ℕ} (h : k₁ = k₂) (ξ : 𝓓(Ω, E [⋀^Fin k₁]→L[ℝ] ℂ)) (z : E) :
    (h ▸ ξ : 𝓓(Ω, E [⋀^Fin k₂]→L[ℝ] ℂ)) z = h ▸ (ξ z) := by
  subst h; rfl

private lemma cast_testFormDbarCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Opens V} {k₁ k₂ : ℕ} (h : k₁ = k₂) (ξ : 𝓓(Ω, V [⋀^Fin k₁]→L[ℝ] ℂ)) :
    Complex.testFormDbarCLM Ω k₂ (h ▸ ξ) =
      (congrArg (· + 1) h) ▸ Complex.testFormDbarCLM Ω k₁ ξ := by
  subst h; rfl

private lemma exists_sign_conjFormCLM_bidegreeBasisForm {n p q : ℕ}
    (I : Fin p ↪o Fin n) (J : Fin q ↪o Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧
      Complex.conjFormCLM (EuclideanSpace ℂ (Fin n)) (q + p) (Complex.bidegreeBasisForm J I) =
        c • ((add_comm p q) ▸ Complex.bidegreeBasisForm I J) := by
  let e : Fin (q + p) ≃ Fin (p + q) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv)
  let τ : Equiv.Perm (Fin (q + p)) := e.trans (finCongr (add_comm p q))
  refine ⟨((Equiv.Perm.sign τ : ℤ) : ℂ), Int.cast_ne_zero.mpr (Units.ne_zero _), ?_⟩
  ext v
  rw [Complex.conjFormCLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    cast_alternating_apply, Complex.bidegreeBasisForm_def, Complex.bidegreeBasisForm_def]
  change (starRingEnd ℂ) (Matrix.det _) = _
  rw [(starRingEnd ℂ).map_det]
  let M : Matrix (Fin (q + p)) (Fin (q + p)) ℂ :=
    Matrix.of fun s r ↦
      (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
        (fun a ↦ Complex.dzCLM n (I a)) (fun b ↦ Complex.dbarzCLM n (J b))
        (finCongr (add_comm q p) r)) (v s)
  have hM_perm :
      ((Matrix.of fun s r ↦
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
          (fun b ↦ Complex.dzCLM n (J b)) (fun a ↦ Complex.dbarzCLM n (I a)) r) (v s)).map
          (starRingEnd ℂ)) =
        M.submatrix id τ := by
    ext s r
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
    have hτ : finCongr (add_comm q p) (τ r) = e r := by
      simp [τ]
    rw [hτ]
    refine Fin.addCases (fun b ↦ ?_) (fun a ↦ ?_) r
    · have he : e (Fin.castAdd p b) = Fin.natAdd p b := by simp [e]
      rw [Fin.addCases_left, he, Fin.addCases_right, Complex.dzCLM_apply, Complex.dbarzCLM_apply]
    · have he : e (Fin.natAdd q a) = Fin.castAdd q a := by simp [e]
      rw [Fin.addCases_right, he, Fin.addCases_left, Complex.dbarzCLM_apply, Complex.dzCLM_apply,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hM_det :
      M.det =
        (Matrix.of fun s r ↦
          (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ)
            (fun a ↦ Complex.dzCLM n (I a)) (fun b ↦ Complex.dbarzCLM n (J b)) r)
            ((v ∘ finCongr (add_comm p q)) s)).det := by
    rw [← Matrix.det_reindex_self (finCongr (add_comm q p)) M]
    congr 1
  rw [RingHom.mapMatrix_apply, hM_perm, Matrix.det_permute' τ M, hM_det]

private lemma exists_offDiag_not_closed_succ_succ (m : ℕ) :
    ∃ μ : CurrentDim (Complex.complexUpperHalfSpace (m + 2) (by omega)) ((m + 2) + m),
      IsExtensibleCurrent μ ∧
      IsClosedCurrentDim μ ∧
      ¬ IsClosedCurrentDim
        (currentBidegreeProjCLM (Complex.complexUpperHalfSpace (m + 2) (by omega))
          ((m + 2) + m) (m + 2) m μ) := by
  classical
  let n : ℕ := m + 2
  have hn : 1 ≤ n := by omega
  let E := EuclideanSpace ℂ (Fin n)
  let Ω : Opens E := Complex.complexUpperHalfSpace n hn
  let k₀ : Fin n := Fin.last (m + 1)
  let z₀ : E := EuclideanSpace.single k₀ Complex.I
  have hball_sub : Metric.closedBall z₀ (1 / 2) ⊆ (Ω : Set E) := by
    intro z hz
    change z ∈ Complex.complexUpperHalfSpace n hn
    rw [Complex.mem_complexUpperHalfSpace_iff hn]
    have hdist : ‖z - z₀‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hcoord : ‖(z - z₀).ofLp k₀‖ ≤ 1 / 2 := (PiLp.norm_apply_le (z - z₀) k₀).trans hdist
    have him : |(z.ofLp k₀).im - 1| ≤ 1 / 2 := by
      have h1 : ((z - z₀).ofLp k₀).im = (z.ofLp k₀).im - 1 := by
        rw [PiLp.sub_apply]
        simp [z₀, k₀]
      rw [← h1]
      exact (Complex.abs_im_le_norm _).trans hcoord
    have hk₀_eq : (⟨n - 1, by omega⟩ : Fin n) = k₀ := Fin.ext (by simp [k₀, n])
    rw [hk₀_eq]
    linarith [(abs_le.mp him).1]
  let I_all : Fin n ↪o Fin n := RelEmbedding.refl (· ≤ ·)
  have hI_uniq : ∀ I : Fin n ↪o Fin n, I = I_all := fun I ↦ by
    have hle : ∀ x : Fin n, x.val ≤ (I x).val := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : I ⟨k, by omega⟩ < I ⟨k + 1, hk⟩ := I.strictMono (by simp [Fin.lt_def])
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    have hbij : Function.Bijective I :=
      (Fintype.bijective_iff_injective_and_card I).mpr ⟨I.injective, rfl⟩
    have hsum : ∑ x : Fin n, (I x).val = ∑ x : Fin n, x.val :=
      Fintype.sum_bijective I hbij _ _ fun _ ↦ rfl
    have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hle x)).mp hsum.symm
    ext x
    exact (heq x (Finset.mem_univ x)).symm
  let J₁ : Fin (m + 1) ↪o Fin n := Complex.removeOrderEmb I_all 0
  let J₂ : Fin m ↪o Fin n := Complex.removeOrderEmb J₁ (Fin.last m)
  let I₁ : Fin (m + 1) ↪o Fin n := Complex.removeOrderEmb I_all k₀
  have hJ₁_last : J₁ (Fin.last m) = k₀ := by
    change ((0 : Fin n).succAbove (Fin.last m)) = k₀
    exact Fin.ext (by simp [Fin.succAbove, k₀, n])
  let δ : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ z₀).comp
      (TestFunction.toBoundedContinuousFunctionCLM ℂ)
  let α_glob : CurrentDim (⊤ : Opens E) (n + (m + 1)) :=
    currentOfBidegreeCoords ⊤ (fun _ J ↦ if J = J₁ then δ else 0)
  let α : CurrentDim Ω (n + (m + 1)) := currentRestrictCLM α_glob
  have hα_ext : IsExtensibleCurrent α := (isExtensibleCurrent_iff α).mpr ⟨α_glob, rfl⟩
  have hα_bi : IsCurrentBidim Ω (n + (m + 1)) n (m + 1) α := by
    rw [isCurrentBidim_iff, ← currentRestrictCLM_currentBidegreeProjCLM,
      (isCurrentBidim_iff _ _ _ _ α_glob).mp (isCurrentBidim_currentOfBidegreeCoords ⊤ _)]
  let μ : CurrentDim Ω (n + m) := currentExtDerivCLM Ω (n + m) α
  have hμ_proj : currentBidegreeProjCLM Ω (n + m) n m μ = currentDbarCLM Ω (n + m) α := by
    dsimp only [μ]
    rw [currentBidegreeProjCLM_currentExtDerivCLM,
      currentBidegreeProjCLM_eq_zero_of_lt Ω (Or.inl (by omega : n < n + 1)),
      zero_apply, map_zero, zero_add]
    have hfix : currentBidegreeProjCLM Ω (n + m + 1) n (m + 1) α = α :=
      (isCurrentBidim_iff Ω (n + (m + 1)) n (m + 1) α).mp hα_bi
    rw [hfix]
  refine ⟨μ, hα_ext.currentExtDerivCLM, isClosedCurrentDim_currentExtDerivCLM α, fun hCl ↦ ?_⟩
  -- Construct the test form `ω` on `Ω` detecting `∂(∂̄ α) ≠ 0`.
  rw [hμ_proj] at hCl
  let ρ : ContDiffBump z₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let coord : E →L[ℝ] ℂ := (EuclideanSpace.proj k₀).restrictScalars ℝ
  let conjCoord : E →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp coord
  have hφ_supp : tsupport (fun z ↦ (ρ z : ℂ) * (coord z * conjCoord z)) ⊆ (Ω : Set E) := by
    have h1 : tsupport (fun z ↦ (ρ z : ℂ) * (coord z * conjCoord z)) ⊆
        tsupport (fun z ↦ (ρ z : ℂ)) :=
      tsupport_mul_subset_left (f := fun z ↦ (ρ z : ℂ)) (g := fun z ↦ coord z * conjCoord z)
    have h2 : tsupport (fun z ↦ (ρ z : ℂ)) ⊆ tsupport (ρ : E → ℝ) :=
      tsupport_comp_subset Complex.ofReal_zero _
    exact h1.trans (h2.trans (by rw [ρ.tsupport_eq]; exact hball_sub))
  let φ : 𝓓(Ω, ℂ) :=
    ⟨fun z ↦ (ρ z : ℂ) * (coord z * conjCoord z),
      (Complex.ofRealCLM.contDiff.comp ρ.contDiff).mul (coord.contDiff.mul conjCoord.contDiff),
      (ρ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right,
      hφ_supp⟩
  have hcoord_1 : coord (EuclideanSpace.single k₀ (1 : ℂ)) = 1 := by
    change (EuclideanSpace.single k₀ (1 : ℂ) : E).ofLp k₀ = 1; simp
  have hcoord_I : coord (Complex.I • EuclideanSpace.single k₀ (1 : ℂ)) = Complex.I := by
    have hsmul : Complex.I • (EuclideanSpace.single k₀ (1 : ℂ) : E) =
        EuclideanSpace.single k₀ Complex.I := by
      ext i; by_cases hi : i = k₀ <;> simp [hi]
    rw [hsmul]
    change (EuclideanSpace.single k₀ Complex.I : E).ofLp k₀ = Complex.I; simp
  have hconj_1 : conjCoord (EuclideanSpace.single k₀ (1 : ℂ)) = 1 := by
    change starRingEnd ℂ (coord (EuclideanSpace.single k₀ (1 : ℂ))) = 1
    rw [hcoord_1, map_one]
  have hconj_I : conjCoord (Complex.I • EuclideanSpace.single k₀ (1 : ℂ)) = -Complex.I := by
    change starRingEnd ℂ (coord (Complex.I • EuclideanSpace.single k₀ (1 : ℂ))) = -Complex.I
    rw [hcoord_I, Complex.conj_I]
  have hφ_ev : ∀ z ∈ Metric.ball z₀ (1 / 4),
      (φ : E → ℂ) =ᶠ[𝓝 z] fun w ↦ coord w * conjCoord w := fun z hz ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have h1 : ρ w = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    change (ρ w : ℂ) * (coord w * conjCoord w) = coord w * conjCoord w
    rw [h1, Complex.ofReal_one, one_mul]
  have hdbar_φ : ∀ z ∈ Metric.ball z₀ (1 / 4),
      TauCeti.conjWirtingerDeriv (φ : E → ℂ) z (EuclideanSpace.single k₀ 1) = coord z :=
    fun z hz ↦ by
      rw [(hφ_ev z hz).conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]
      have hfd : fderiv ℝ (fun w ↦ coord w * conjCoord w) z =
          coord z • conjCoord + conjCoord z • coord := by
        have hfun : (fun w ↦ coord w * conjCoord w) = (coord : E → ℂ) * (conjCoord : E → ℂ) := rfl
        rw [hfun]
        have hmul := (coord.hasFDerivAt (x := z)).mul (conjCoord.hasFDerivAt (x := z))
        simpa only [add_comm] using hmul.fderiv
      rw [hfd, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        hcoord_1, hcoord_I, hconj_1, hconj_I, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
  let η : 𝓓(Ω, E [⋀^Fin (m + (m + 1))]→L[ℝ] ℂ) :=
    TestFunction.postcompCLMℂ (Complex.smulBidegreeBasisFormCLM J₂ I₁) φ
  let ω : 𝓓(Ω, E [⋀^Fin (m + (m + 1))]→L[ℝ] ℂ) := Complex.testFormConjCLM Ω (m + (m + 1)) η
  have hdel_ω : Complex.testFormDelCLM Ω (m + (m + 1)) ω =
      Complex.testFormConjCLM Ω (m + n) (Complex.testFormDbarCLM Ω (m + (m + 1)) η) :=
    (Complex.testFormConjCLM_testFormDbarCLM (Ω := Ω) (k := m + (m + 1)) η).symm
  obtain ⟨c, hc_ne, hconj_basis⟩ := exists_sign_conjFormCLM_bidegreeBasisForm I_all J₂
  have hdbar_zero : ∀ (z v : E), TauCeti.conjWirtingerDeriv (fun _ : E ↦ (0 : ℂ)) z v = 0 :=
    fun z v ↦ by rw [TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
  have hη_dbar : ∀ z : E,
      Complex.testFormDbarCLM Ω (m + (m + 1)) η z =
        ((-1 : ℂ) ^ (m + (m + 1)) *
          TauCeti.conjWirtingerDeriv (φ : E → ℂ) z (EuclideanSpace.single k₀ 1)) •
            Complex.bidegreeBasisForm J₂ I_all := fun z ↦ by
    have hpure : Complex.IsPureBidegreeForm m n
        (Complex.testFormDbarCLM Ω (m + (m + 1)) η z) := by
      have hη_pure : Complex.testFormBidegreeProjCLM Ω (m + (m + 1)) m (m + 1) η = η := by
        ext w : 1; simp only [η, Complex.testFormBidegreeProjCLM_apply,
          TestFunction.postcompCLMℂ_apply, Complex.smulBidegreeBasisFormCLM_apply, map_smul]
        dsimp only [E]
        rw [Complex.bidegreeProjCLM_bidegreeBasisForm]
      have h := Complex.testFormDbarCLM_of_isPure (p := m) (q := m + 1) rfl hη_pure
      have h' := congrArg (fun f : 𝓓(Ω, E [⋀^Fin (m + n)]→L[ℝ] ℂ) ↦ f z) h
      rw [h', Complex.testFormBidegreeProjCLM_apply]
      exact Complex.isPureBidegreeForm_bidegreeProjCLM m n _
    rw [← Complex.sum_bidegreeCoord_smul_bidegreeBasisForm hpure,
      Finset.sum_eq_single J₂]
    · rw [Finset.sum_eq_single I_all]
      · congr 1
        rw [Complex.bidegreeCoord_testFormDbarCLM, Complex.dbar_apply,
          Finset.sum_eq_single k₀]
        · have hcoord_eq : (fun w ↦ Complex.bidegreeCoord J₂
              (Complex.removeOrderEmb I_all k₀) (η w)) = (φ : E → ℂ) := by
            funext w; simp [η, I₁]
          have hI_k₀ : I_all k₀ = k₀ := rfl
          rw [Complex.dbarCoord_def, hcoord_eq, hI_k₀]
          simp only [k₀, Fin.val_last, pow_add, mul_assoc]
        · intro s _ hsk
          have hne : Complex.removeOrderEmb I_all s ≠ I₁ :=
            fun heq ↦ hsk (removeOrderEmb_injective_right I_all heq)
          have h0 : (fun w ↦ Complex.bidegreeCoord J₂ (Complex.removeOrderEmb I_all s) (η w)) =
              fun _ ↦ (0 : ℂ) := by
            funext w; simp [η, hne]
          rw [Complex.dbarCoord_def, h0, hdbar_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      · intro I _ hI; exact absurd (hI_uniq I) hI
      · intro hnot; exact absurd (Finset.mem_univ I_all) hnot
    · intro J _ hJ
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      rw [Complex.bidegreeCoord_testFormDbarCLM, Complex.dbar_apply]
      have hzero : ∀ s : Fin n,
          (-1 : ℂ) ^ (s : ℕ) *
            Complex.dbarCoord (fun w ↦ Complex.bidegreeCoord J (Complex.removeOrderEmb I s) (η w))
              (I s) z = 0 := fun s ↦ by
        have h0 : (fun w ↦ Complex.bidegreeCoord J (Complex.removeOrderEmb I s) (η w)) =
            fun _ ↦ (0 : ℂ) := by
          funext w; simp [η, hJ]
        rw [Complex.dbarCoord_def, h0, hdbar_zero, mul_zero]
      simp [hzero]
    · intro hnot; exact absurd (Finset.mem_univ J₂) hnot
  -- Evaluate `∂(∂̄ α) = 0` on `ω`, using `add_comm m n : m + n = n + m`.
  have hcomm : m + n = n + m := add_comm m n
  have hdel_dbar0 : currentDelCLM Ω (m + (m + 1))
      (hcomm.symm ▸ currentDbarCLM Ω (n + m) α) = 0 := by
    have hclosed : ∀ (k r : ℕ) (hk : k + 1 = r) (T : CurrentDim Ω r),
        IsClosedCurrentDim T → currentExtDerivCLM Ω k (hk.symm ▸ T) = 0 := by
      intro k r hk T hT; subst hk; exact (isClosedCurrentDim_succ T).mp hT
    have hd0 : currentExtDerivCLM Ω (m + (m + 1))
        (hcomm.symm ▸ currentDbarCLM Ω (n + m) α) = 0 :=
      hclosed (m + (m + 1)) (n + m) hcomm (currentDbarCLM Ω (n + m) α) hCl
    have hdbar0 : currentDbarCLM Ω (m + (m + 1))
        (hcomm.symm ▸ currentDbarCLM Ω (n + m) α) = 0 := by
      have haux : ∀ (k r : ℕ) (hk : k + 1 = r) (T : CurrentDim Ω (r + 1)),
          currentDbarCLM Ω k (hk.symm ▸ currentDbarCLM Ω r T) = 0 := by
        intro k r hk T; subst hk; exact currentDbarCLM_currentDbarCLM Ω k T
      exact haux (m + (m + 1)) (n + m) hcomm α
    rw [← currentDelCLM_add_currentDbarCLM, hdbar0, add_zero] at hd0
    exact hd0
  have heval0 : α (congrArg (· + 1) hcomm ▸
      Complex.testFormDbarCLM Ω (m + n) (Complex.testFormDelCLM Ω (m + (m + 1)) ω)) = 0 := by
    have h0 : currentDelCLM Ω (m + (m + 1))
        (hcomm.symm ▸ currentDbarCLM Ω (n + m) α) ω = 0 := by
      rw [hdel_dbar0, zero_apply]
    rw [currentDelCLM_apply] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hcast_app : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (T : CurrentDim Ω (k₂ + 1))
        (ξ : 𝓓(Ω, E [⋀^Fin k₁]→L[ℝ] ℂ)),
        (hk.symm ▸ currentDbarCLM Ω k₂ T) ξ =
          (-1 : ℂ) ^ (Module.finrank ℝ E - k₂) *
            T (congrArg (· + 1) hk ▸ Complex.testFormDbarCLM Ω k₁ ξ) := by
      intro k₁ k₂ hk T ξ; subst hk; exact currentDbarCLM_apply Ω k₁ T ξ
    rw [hcast_app (m + n) (n + m) hcomm α _] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Compute `α (...)` explicitly at `z₀` and reach a contradiction with `c ≠ 0`.
  let ξ : 𝓓(Ω, E [⋀^Fin (n + m)]→L[ℝ] ℂ) := hcomm ▸ Complex.testFormDelCLM Ω (m + (m + 1)) ω
  have hξ_dbar : congrArg (· + 1) hcomm ▸
      Complex.testFormDbarCLM Ω (m + n) (Complex.testFormDelCLM Ω (m + (m + 1)) ω) =
      Complex.testFormDbarCLM Ω (n + m) ξ :=
    (cast_testFormDbarCLM hcomm (Complex.testFormDelCLM Ω (m + (m + 1)) ω)).symm
  rw [hξ_dbar] at heval0
  have hα_eval : ∀ ζ : 𝓓(Ω, E [⋀^Fin (n + (m + 1))]→L[ℝ] ℂ),
      α ζ = Complex.bidegreeCoord I_all J₁ (ζ z₀) := fun ζ ↦ by
    dsimp only [α]
    rw [currentRestrictCLM_apply]
    dsimp only [α_glob]
    rw [currentOfBidegreeCoords_apply, Finset.sum_eq_single I_all]
    · rw [Finset.sum_eq_single J₁]
      · simp only [↓reduceIte]
        change (TestFunction.postcompCLMℂ (Complex.bidegreeCoord I_all J₁)
          (TestFunction.monoCLMℂ ζ) : 𝓓((⊤ : Opens E), ℂ)) z₀ = _
        rw [TestFunction.postcompCLMℂ_apply, TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤)]
      · intro J _ hJ; simp [hJ]
      · intro hnot; exact absurd (Finset.mem_univ J₁) hnot
    · intro I _ hI; exact absurd (hI_uniq I) hI
    · intro hnot; exact absurd (Finset.mem_univ I_all) hnot
  rw [hα_eval, Complex.bidegreeCoord_testFormDbarCLM, Complex.dbar_apply] at heval0
  have hξ_eq : ∀ z : E, ξ z =
      ((-1 : ℂ) ^ (m + (m + 1)) *
        star (TauCeti.conjWirtingerDeriv (φ : E → ℂ) z (EuclideanSpace.single k₀ 1)) * c) •
          Complex.bidegreeBasisForm I_all J₂ := fun z ↦ by
    dsimp only [ξ]
    rw [cast_testForm_apply, hdel_ω, Complex.testFormConjCLM_apply, hη_dbar z,
      Complex.conjFormCLM_smul, hconj_basis, smul_smul]
    have hcast_cancel : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α₀ : E [⋀^Fin k₂]→L[ℝ] ℂ),
        hk ▸ (hk.symm ▸ α₀) = α₀ := by
      intro k₁ k₂ hk α₀; subst hk; rfl
    have hsmul_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : ℂ) (α₀ : E [⋀^Fin k₁]→L[ℝ] ℂ),
        hk ▸ (a • α₀) = a • (hk ▸ α₀) := by
      intro k₁ k₂ hk a α₀; subst hk; rfl
    rw [hsmul_cast, hcast_cancel]
    congr 1
    simp only [star_mul', star_pow, star_neg, star_one]
  have hsum0 := (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [Finset.sum_eq_single (Fin.last m)] at hsum0
  · simp only [Complex.dbarCoord_def, hJ₁_last] at hsum0
    have hdbar_val :
        TauCeti.conjWirtingerDeriv
          (fun w ↦ Complex.bidegreeCoord I_all (Complex.removeOrderEmb J₁ (Fin.last m)) (ξ w))
          z₀ (EuclideanSpace.single k₀ 1) =
        (-1 : ℂ) ^ (m + (m + 1)) * c := by
      have hev : (fun w ↦ Complex.bidegreeCoord I_all
            (Complex.removeOrderEmb J₁ (Fin.last m)) (ξ w)) =ᶠ[𝓝 z₀]
          fun w ↦ ((-1 : ℂ) ^ (m + (m + 1)) * c) * conjCoord w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
        rw [hξ_eq w, map_smul, smul_eq_mul]
        have hJ2eq : Complex.removeOrderEmb J₁ (Fin.last m) = J₂ := rfl
        rw [hJ2eq, Complex.bidegreeCoord_bidegreeBasisForm, hdbar_φ w hw]
        simp only [and_self, ↓reduceIte, mul_one]
        change (-1 : ℂ) ^ (m + (m + 1)) * conjCoord w * c = _
        ring
      rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]
      have hfd : fderiv ℝ (fun w ↦ ((-1 : ℂ) ^ (m + (m + 1)) * c) * conjCoord w) z₀ =
          ((-1 : ℂ) ^ (m + (m + 1)) * c) • conjCoord :=
        ((((-1 : ℂ) ^ (m + (m + 1)) * c) • conjCoord).fderiv (x := z₀))
      rw [hfd, smul_apply, smul_apply, hconj_1, hconj_I, smul_eq_mul, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hdbar_val] at hsum0
    have hne0 : (-1 : ℂ) ^ ((Fin.last m : Fin (m + 1)) : ℕ) *
        ((-1 : ℂ) ^ (m + (m + 1)) * c) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc_ne)
    exact hne0 hsum0
  · intro s _ hs
    have hne : Complex.removeOrderEmb J₁ s ≠ J₂ :=
      fun heq ↦ hs (removeOrderEmb_injective_right J₁ heq)
    have h0 : (fun w ↦ Complex.bidegreeCoord I_all (Complex.removeOrderEmb J₁ s) (ξ w)) =
        fun _ ↦ (0 : ℂ) := by
      funext w
      rw [hξ_eq w, map_smul, Complex.bidegreeCoord_bidegreeBasisForm]
      simp [hne]
    rw [Complex.dbarCoord_def, h0, hdbar_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ (Fin.last m)) hnot

/-- **Off-diagonal non-closedness counterexample on `complexUpperHalfSpace`**: for every `2 ≤ n`,
there exists a `d`-closed extensible `(2n - 2)`-current `μ` on `ℍ_n` whose off-diagonal
`(n, n - 2)`-bidimension projection (i.e. `(0, 2)`-bidegree component) is not `d`-closed. -/
theorem exists_extensible_primitive_offDiag_not_closed_halfSpace {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ : CurrentDim (Complex.complexUpperHalfSpace n (by omega)) (2 * n - 2),
      IsExtensibleCurrent μ ∧
      IsClosedCurrentDim μ ∧
      ¬ IsClosedCurrentDim
        (currentBidegreeProjCLM (Complex.complexUpperHalfSpace n (by omega)) (2 * n - 2)
          n (n - 2) μ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hgen : ∀ (r : ℕ) (hr : (m + 2) + m = r),
      ∃ μ : CurrentDim (Complex.complexUpperHalfSpace (m + 2) (by omega)) r,
        IsExtensibleCurrent μ ∧
        IsClosedCurrentDim μ ∧
        ¬ IsClosedCurrentDim
          (currentBidegreeProjCLM (Complex.complexUpperHalfSpace (m + 2) (by omega)) r
            (m + 2) m μ) := by
    intro r hr; subst hr
    exact exists_offDiag_not_closed_succ_succ m
  simpa using hgen (2 * (m + 2) - 2) (by omega)

end OffDiagCounterexample

end Distribution

end
