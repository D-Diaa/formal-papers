/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MeromorphicDifference.CartanSplitting
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Algebraic-Analytic Reduction Steps for Birkhoff Factorization

This module provides the three reduction and continuation stages used in the proof of
Birkhoff–Grothendieck factorization on an annulus:

* `exists_zero_free_factorization_on_annulus`: clears finitely many determinant zeros of the
  outer factor `M` in `{w | t₁ < ‖w‖}` via `dslope` column division.
* `exists_grothendieck_reduction_at_zero`: performs Grothendieck column reduction at `ζ = 0`
  (infinity) to extract integer Birkhoff indices `k : Fin m → ℤ`.
* `extend_birkhoff_factorization_on_annulus`: analytically continues a Birkhoff factorization
  from a subannulus `{t₁ < ‖w‖ < t₂}` to the full annulus `{r₁ < ‖w‖ < r₂}`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology Polynomial
open Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Shared determinant, inversion, and diagonal-power helpers -/

private lemma det_one_updateCol {m : ℕ} (j₀ : Fin m) (v : Fin m → ℂ) :
    ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v).det = v j₀ := by
  classical
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 →
      Equiv.Perm.sign σ •
        ∏ i : Fin m, ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ i) i = 0 := by
    intro σ hσ
    have hex : ∃ i : Fin m, i ≠ j₀ ∧ σ i ≠ i := by
      by_contra h
      push Not at h
      apply hσ
      refine Equiv.ext fun k ↦ ?_
      change σ k = k
      by_cases hk : k = j₀
      · subst hk
        by_contra hne
        have hfix := h (σ k) hne
        exact hne (σ.injective hfix)
      · exact h k hk
    obtain ⟨i, hij, hσi⟩ := hex
    have hzero : ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ i) i = 0 := by
      rw [Matrix.updateCol_ne hij, Matrix.one_apply_ne hσi]
    have hprod :
        ∏ k : Fin m, ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m)) (fun σ _ hσ ↦ hterm σ hσ)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single j₀]
  · simp [Matrix.updateCol_self]
  · intro i _ hi
    simp [Matrix.updateCol_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma differentiableOn_finset_sum_aux {ι : Type*} {s : Set ℂ} {t : Finset ι}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun w ↦ ∑ i ∈ t, f i w) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_finset_prod_aux {ι : Type*} {s : Set ℂ} {t : Finset ι}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ t, f i w) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w :=
      funext fun w ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a holomorphic matrix function is holomorphic. -/
theorem differentiableOn_matrix_det {m : ℕ} {s : Set ℂ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun w ↦ (F w).det) s := by
  have hentry := differentiableOn_matrix_iff.mp hF
  have heq : (fun w ↦ (F w).det) = fun w ↦ ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F w (σ i) i :=
    funext fun w ↦ by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact differentiableOn_finset_sum_aux fun σ _ ↦
    (differentiableOn_const _).mul (differentiableOn_finset_prod_aux fun i _ ↦ hentry (σ i) i)

/-- Precomposition of a holomorphic matrix function with `ζ ↦ ζ⁻¹` is holomorphic
away from `0`. -/
theorem differentiableOn_matrix_comp_inv {m : ℕ} {s t : Set ℂ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF : DifferentiableOn ℂ F t)
    (hs0 : ∀ ζ ∈ s, ζ ≠ 0) (hmaps : MapsTo Inv.inv s t) :
    DifferentiableOn ℂ (fun ζ ↦ F ζ⁻¹) s := by
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  exact (differentiableOn_matrix_iff.mp hF i j).comp
    (differentiableOn_inv.mono fun ζ hζ ↦ hs0 ζ hζ) hmaps

/-- The diagonal integer-power matrix `w ↦ diagonal (fun j ↦ w ^ k j)` is holomorphic away from
`0`. -/
theorem differentiableOn_diagonal_zpow {m : ℕ} (k : Fin m → ℤ) {s : Set ℂ}
    (hs0 : ∀ w ∈ s, w ≠ 0) :
    DifferentiableOn ℂ (fun w : ℂ ↦ Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))) s := by
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have heq : (fun w : ℂ ↦ Matrix.diagonal (fun r : Fin m ↦ w ^ (k r)) i i) =
        fun w : ℂ ↦ w ^ (k i) := funext fun w ↦ by simp
    rw [heq]
    intro w hw
    exact (differentiableAt_id.zpow (Or.inl (hs0 w hw))).differentiableWithinAt
  · have heq : (fun w : ℂ ↦ Matrix.diagonal (fun r : Fin m ↦ w ^ (k r)) i j) = fun _ ↦ 0 :=
      funext fun w ↦ by simp [hij]
    rw [heq]
    exact differentiableOn_const 0

/-- The diagonal integer-power matrix is invertible away from `0`. -/
theorem isUnit_diagonal_zpow {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    IsUnit (Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero (k j) hw

theorem diagonal_zpow_mul_neg {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    Matrix.diagonal (fun j : Fin m ↦ w ^ (k j)) *
      Matrix.diagonal (fun j : Fin m ↦ w ^ (-k j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← zpow_add₀ hw, add_neg_cancel, zpow_zero]
  · simp [hij]

theorem diagonal_zpow_neg_mul {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    Matrix.diagonal (fun j : Fin m ↦ w ^ (-k j)) *
      Matrix.diagonal (fun j : Fin m ↦ w ^ (k j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← zpow_add₀ hw, neg_add_cancel, zpow_zero]
  · simp [hij]

private lemma eq_of_continuousAt_of_eventuallyEq_nhdsNE {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hev : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-! ### Step B: Zero-clearing induction on `q.natDegree` -/

/-- Clears all zeros of `(M w).det` in `{w | t₁ < ‖w‖}` by induction on `q.natDegree`, preserving
the analytic extension `M_inf` at infinity. -/
theorem exists_zero_free_factorization_on_annulus {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (_ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_unit : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, IsUnit (G w))
    (d : ℕ) :
    ∀ n : ℕ, ∀ (q : ℂ[X]) (_hq : q ≠ 0) (_hdeg : q.natDegree ≤ n)
      (M N M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ) (u : ℂ → ℂ),
      DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖} →
      DifferentiableOn ℂ N (ball (0 : ℂ) t₂) →
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w)) →
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w) →
      ContinuousOn u {w : ℂ | t₁ < ‖w‖} →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, u w ≠ 0) →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, (M w).det = u w * q.eval w) →
      DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d • M ζ⁻¹) →
      ∃ (M' N' M_inf' : ℂ → Matrix (Fin m) (Fin m) ℂ),
        DifferentiableOn ℂ M' {w : ℂ | t₁ < ‖w‖} ∧
        (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M' w)) ∧
        DifferentiableOn ℂ N' (ball (0 : ℂ) t₂) ∧
        (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N' w)) ∧
        (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M' w * N' w) ∧
        DifferentiableOn ℂ M_inf' (ball (0 : ℂ) t₁⁻¹) ∧
        (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf' ζ = ζ ^ d • M' ζ⁻¹) := by
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  intro n
  induction n with
  | zero =>
    intro q hq hdeg M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet hMinf_d hMinf_eq
    have hq_const : ∀ w : ℂ, q.eval w ≠ 0 := fun w ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), Polynomial.eval_C]
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), h0, map_zero]
    refine ⟨M, N, M_inf, hM_d, fun w hw ↦ ?_, hN_d, hN_u, hfac, hMinf_d, hMinf_eq⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet w hw]
    exact mul_ne_zero (hu_ne w hw) (hq_const w)
  | succ n ih =>
    intro q hq hdeg M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet hMinf_d hMinf_eq
    by_cases hall : ∀ w ∈ U₂, IsUnit (M w)
    · exact ⟨M, N, M_inf, hM_d, hall, hN_d, hN_u, hfac, hMinf_d, hMinf_eq⟩
    · push Not at hall
      obtain ⟨a, haU₂, ha_nu⟩ := hall
      have ha_ne0 : a ≠ 0 := norm_pos_iff.mp (ht₁.trans haU₂)
      have ha_notU₁ : a ∉ U₁ := fun haU₁ ↦ by
        have hGu : IsUnit (G a) := hG_unit a ⟨haU₁, haU₂⟩
        rw [hfac a ⟨haU₁, haU₂⟩] at hGu
        have hdetG : (M a * N a).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).mp hGu).ne_zero
        rw [Matrix.det_mul] at hdetG
        exact ha_nu ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdetG)))
      have hdet_a : (M a).det = 0 := by
        by_contra hne
        exact ha_nu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hqa : q.eval a = 0 := by
        have h0 := hdet a haU₂
        rw [hdet_a] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (hu_ne a haU₂)
      obtain ⟨q', hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
      have hq'_ne : q' ≠ 0 := fun h0 ↦ hq (by rw [hq_eq, h0, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have h1 : q.natDegree = (Polynomial.X - Polynomial.C a).natDegree + q'.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq'_ne]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_a
      have hexj : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨j₀, hvj₀⟩ := hexj
      let C : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v
      have hC_det : C.det = v j₀ := det_one_updateCol j₀ v
      have hC_u : IsUnit C :=
        (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr (hC_det ▸ hvj₀))
      have hC_det_u : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_u
      let M₁ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ M w * C
      have hM₁_d : DifferentiableOn ℂ M₁ U₂ := hM_d.mul (differentiableOn_const C)
      have hM₁_a : ∀ i : Fin m, M₁ a i j₀ = 0 := fun i ↦ by
        change (M a * C) i j₀ = 0
        rw [Matrix.mul_apply]
        have heq : ∑ k : Fin m, M a i k * C k j₀ = (M a *ᵥ v) i := by
          simp [C, Matrix.mulVec, dotProduct]
        rw [heq, hMv]; rfl
      let M' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Matrix.of fun i j ↦
        if j = j₀ then dslope (fun z ↦ M₁ z i j₀) a w else M₁ w i j
      have hM'_d : DifferentiableOn ℂ M' U₂ := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun w ↦ M' w i j) = dslope (fun z ↦ M₁ z i j) a :=
            funext fun w ↦ by simp [M']
          rw [heq]
          exact (Complex.differentiableOn_dslope (hU₂.mem_nhds haU₂)).mpr
            (differentiableOn_matrix_iff.mp hM₁_d i j)
        · have heq : (fun w ↦ M' w i j) = fun w ↦ M₁ w i j :=
            funext fun w ↦ by simp [M', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hM₁_d i j
      let Da : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
        Matrix.diagonal (Function.update (fun _ : Fin m ↦ (1 : ℂ)) j₀ (w - a))
      have hM'_mul : ∀ w : ℂ, M' w * Da w = M w * C := fun w ↦ by
        ext i j
        rw [Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [M', Matrix.of_apply, ↓reduceIte, Function.update_self]
          have hds := sub_smul_dslope (fun z ↦ M₁ z i j) a w
          rw [smul_eq_mul, hM₁_a i, sub_zero, mul_comm] at hds
          exact hds
        · simp [M', M₁, hj]
      have hDa_det : ∀ w : ℂ, (Da w).det = w - a := fun w ↦ by
        rw [Matrix.det_diagonal, Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hDa_d : DifferentiableOn ℂ Da U₁ := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          by_cases hj : i = j₀
          · subst hj
            have heq : (fun w ↦ Da w i i) = fun w ↦ w - a := funext fun w ↦ by simp [Da]
            rw [heq]; exact differentiableOn_id.sub (differentiableOn_const a)
          · have heq : (fun w ↦ Da w i i) = fun _ ↦ 1 := funext fun w ↦ by simp [Da, hj]
            rw [heq]; exact differentiableOn_const 1
        · have heq : (fun w ↦ Da w i j) = fun _ ↦ 0 := funext fun w ↦ by simp [Da, hij]
          rw [heq]; exact differentiableOn_const 0
      let N' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Da w * C⁻¹ * N w
      have hN'_d : DifferentiableOn ℂ N' U₁ :=
        (hDa_d.mul (differentiableOn_const C⁻¹)).mul hN_d
      have hN'_u : ∀ w ∈ U₁, IsUnit (N' w) := fun w hw ↦ by
        have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_notU₁ (h ▸ hw)
        have hDau : IsUnit (Da w) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hDa_det w ▸ hwa))
        have hCiu : IsUnit C⁻¹ := Units.isUnit
          ⟨C⁻¹, C, Matrix.nonsing_inv_mul C hC_det_u, Matrix.mul_nonsing_inv C hC_det_u⟩
        exact (hDau.mul hCiu).mul (hN_u w hw)
      have hfac' : ∀ w ∈ U₁ ∩ U₂, G w = M' w * N' w := fun w hw ↦ by
        dsimp only [N']
        calc G w = M w * N w := hfac w hw
          _ = M w * (C * C⁻¹) * N w := by
              rw [Matrix.mul_nonsing_inv C hC_det_u, Matrix.mul_one]
          _ = (M w * C) * C⁻¹ * N w := by simp only [Matrix.mul_assoc]
          _ = (M' w * Da w) * C⁻¹ * N w := by rw [hM'_mul w]
          _ = M' w * (Da w * C⁻¹ * N w) := by simp only [Matrix.mul_assoc]
      let u' : ℂ → ℂ := fun w ↦ C.det * u w
      have hu'_c : ContinuousOn u' U₂ := continuousOn_const.mul hu_c
      have hu'_ne : ∀ w ∈ U₂, u' w ≠ 0 :=
        fun w hw ↦ mul_ne_zero (hC_det ▸ hvj₀) (hu_ne w hw)
      have hdet' : ∀ w ∈ U₂, (M' w).det = u' w * q'.eval w := fun w hw ↦ by
        have hne_eq : ∀ z ∈ U₂, z ≠ a → (M' z).det = u' z * q'.eval z :=
          fun z hz hza ↦ by
          have hmul : (M' z).det * (z - a) = (u' z * q'.eval z) * (z - a) := by
            calc (M' z).det * (z - a) = (M' z).det * (Da z).det := by rw [hDa_det]
              _ = (M' z * Da z).det := (Matrix.det_mul _ _).symm
              _ = (M z * C).det := by rw [hM'_mul]
              _ = (M z).det * C.det := Matrix.det_mul _ _
              _ = (u z * q.eval z) * C.det := by rw [hdet z hz]
              _ = (u z * ((z - a) * q'.eval z)) * C.det := by
                  rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C]
              _ = (u' z * q'.eval z) * (z - a) := by dsimp only [u']; ring
          exact mul_right_cancel₀ (sub_ne_zero.mpr hza) hmul
        by_cases hwa : w = a
        · rw [hwa]
          have hf1 : ContinuousAt (fun z ↦ (M' z).det) a :=
            (differentiableOn_matrix_det hM'_d).continuousOn.continuousAt (hU₂.mem_nhds haU₂)
          have hf2 : ContinuousAt (fun z ↦ u' z * q'.eval z) a :=
            (hu'_c.mul q'.differentiable.continuous.continuousOn).continuousAt
              (hU₂.mem_nhds haU₂)
          refine eq_of_continuousAt_of_eventuallyEq_nhdsNE hf1 hf2 ?_
          filter_upwards [nhdsWithin_le_nhds (hU₂.mem_nhds haU₂), self_mem_nhdsWithin] with
            z hz hza
          exact hne_eq z hz hza
        · exact hne_eq w hw hwa
      have hainv_mem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_strictAnti₀ ht₁ haU₂
      let M_inf1 : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ M_inf ζ * C
      have hMinf1_d : DifferentiableOn ℂ M_inf1 (ball (0 : ℂ) t₁⁻¹) :=
        hMinf_d.mul (differentiableOn_const C)
      have hMinf1_a : ∀ i : Fin m, M_inf1 a⁻¹ i j₀ = 0 := fun i ↦ by
        have hmem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} := ⟨hainv_mem, inv_ne_zero ha_ne0⟩
        have heq : M_inf1 a⁻¹ = (a⁻¹) ^ d • M₁ a := by
          dsimp only [M_inf1, M₁]
          rw [hMinf_eq a⁻¹ hmem, inv_inv, Matrix.smul_mul]
        rw [heq, Matrix.smul_apply, hM₁_a i, smul_zero]
      let M_inf' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ Matrix.of fun i j ↦
        if j = j₀ then (-a⁻¹ * ζ) * dslope (fun z ↦ M_inf1 z i j₀) a⁻¹ ζ
        else M_inf1 ζ i j
      have hMinf'_d : DifferentiableOn ℂ M_inf' (ball (0 : ℂ) t₁⁻¹) := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun ζ ↦ M_inf' ζ i j) =
              fun ζ ↦ (-a⁻¹ * ζ) * dslope (fun z ↦ M_inf1 z i j) a⁻¹ ζ :=
            funext fun ζ ↦ by simp [M_inf']
          rw [heq]
          exact ((differentiableOn_const (-a⁻¹)).mul differentiableOn_id).mul
            ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hainv_mem)).mpr
              (differentiableOn_matrix_iff.mp hMinf1_d i j))
        · have heq : (fun ζ ↦ M_inf' ζ i j) = fun ζ ↦ M_inf1 ζ i j :=
            funext fun ζ ↦ by simp [M_inf', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hMinf1_d i j
      have hMinf'_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          M_inf' ζ = ζ ^ d • M' ζ⁻¹ := by
        have hne_eq :
            ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, ζ ≠ a⁻¹ →
              M_inf' ζ = ζ ^ d • M' ζ⁻¹ := by
          intro ζ hζ hζa
          have hζ0 : ζ ≠ 0 := hζ.2
          have hζinv_ne : ζ⁻¹ ≠ a := fun h ↦ hζa (by rw [← h, inv_inv])
          ext i j
          by_cases hj : j = j₀
          · subst hj
            simp only [M_inf', M', Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
            rw [dslope_of_ne _ hζa, dslope_of_ne _ hζinv_ne, slope_def_field, slope_def_field,
              hMinf1_a i, hM₁_a i, sub_zero, sub_zero]
            have hrel : M_inf1 ζ i j = ζ ^ d * M₁ ζ⁻¹ i j := by
              have hmat : M_inf1 ζ = ζ ^ d • M₁ ζ⁻¹ := by
                dsimp only [M_inf1, M₁]
                rw [hMinf_eq ζ hζ, Matrix.smul_mul]
              rw [hmat]; rfl
            rw [hrel]
            have h1 : ζ - a⁻¹ ≠ 0 := sub_ne_zero.mpr hζa
            have h2 : ζ⁻¹ - a ≠ 0 := sub_ne_zero.mpr hζinv_ne
            have h3 : ζ * a - 1 ≠ 0 := by
              intro h0
              apply h1
              have hza : ζ * a = 1 := sub_eq_zero.mp h0
              have : ζ = a⁻¹ := eq_inv_of_mul_eq_one_left hza
              exact sub_eq_zero.mpr this
            have h1eq : ζ - a⁻¹ = (ζ * a - 1) / a := by field_simp [ha_ne0]
            have h2eq : ζ⁻¹ - a = -(ζ * a - 1) / ζ := by field_simp [hζ0]; ring
            rw [h1eq, h2eq]
            field_simp [ha_ne0, hζ0, h3]
          · simp only [M_inf', M', Matrix.of_apply, hj, ↓reduceIte,
              Matrix.smul_apply, smul_eq_mul]
            have hmat : M_inf1 ζ = ζ ^ d • M₁ ζ⁻¹ := by
              dsimp only [M_inf1, M₁]
              rw [hMinf_eq ζ hζ, Matrix.smul_mul]
            rw [hmat]; rfl
        intro ζ hζ
        by_cases hζa : ζ = a⁻¹
        · rw [hζa]
          have hopen : IsOpen (ball (0 : ℂ) t₁⁻¹ \ {0}) :=
            isOpen_ball.sdiff isClosed_singleton
          have hmem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
            ⟨hainv_mem, inv_ne_zero ha_ne0⟩
          have hf1 : ContinuousAt M_inf' a⁻¹ :=
            hMinf'_d.continuousOn.continuousAt (isOpen_ball.mem_nhds hainv_mem)
          have hmaps : MapsTo Inv.inv (ball (0 : ℂ) t₁⁻¹ \ {0}) U₂ := fun z hz ↦ by
            have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
            have hzlt : ‖z‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hz.1
            change t₁ < ‖z⁻¹‖
            rw [norm_inv]
            simpa [inv_inv] using inv_strictAnti₀ hz0 hzlt
          have hcomp_d : DifferentiableOn ℂ (fun z ↦ z ^ d • M' z⁻¹)
              (ball (0 : ℂ) t₁⁻¹ \ {0}) :=
            (differentiableOn_id.pow d).smul
              (differentiableOn_matrix_comp_inv hM'_d
                (fun z (hz : z ∈ ball (0 : ℂ) t₁⁻¹ \ {0}) ↦ hz.2) hmaps)
          have hf2 : ContinuousAt (fun z ↦ z ^ d • M' z⁻¹) a⁻¹ :=
            hcomp_d.continuousOn.continuousAt (hopen.mem_nhds hmem)
          refine eq_of_continuousAt_of_eventuallyEq_nhdsNE hf1 hf2 ?_
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with
            z hz hza
          exact hne_eq z hz hza
        · exact hne_eq ζ hζ hζa
      exact ih q' hq'_ne hq'_deg M' N' M_inf' u' hM'_d hN'_d hN'_u hfac' hu'_c hu'_ne hdet'
        hMinf'_d hMinf'_eq

/-! ### Step C: Grothendieck column reduction at `ζ = 0` -/

private lemma birkhoff_finish_of_isUnit_zero {m : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    {G L M N : ℂ → Matrix (Fin m) (Fin m) ℂ} {d : ℕ} {ν : Fin m → ℕ}
    (hL_d : DifferentiableOn ℂ L (ball (0 : ℂ) t₁⁻¹))
    (hL_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L ζ))
    (hL0_u : IsUnit (L 0))
    (hN_d : DifferentiableOn ℂ N (ball (0 : ℂ) t₂))
    (hN_u : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w))
    (hfac : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w)
    (hL_rel : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
      L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) = ζ ^ d • M ζ⁻¹) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  refine ⟨fun j ↦ (d : ℤ) - (ν j : ℤ), N, L, hN_d, hN_u, hL_d, fun ζ hζ ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases h0 : ζ = 0
    · exact h0 ▸ hL0_u
    · exact hL_u ζ ⟨hζ, h0⟩
  · have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁.trans hw.2)
    have hwinv_mem : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
      ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁ hw.2, inv_ne_zero hw0⟩
    have hrel := hL_rel w⁻¹ hwinv_mem
    rw [inv_inv] at hrel
    have hM_eq :
        M w = L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ w ^ ((d : ℤ) - (ν j : ℤ))) := by
      calc M w = (w ^ d) • ((w⁻¹) ^ d • M w) := by
            rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, one_smul]
        _ = (w ^ d) • (L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ (w⁻¹) ^ (ν j))) := by rw [hrel]
        _ = L w⁻¹ * ((w ^ d) • Matrix.diagonal (fun j : Fin m ↦ (w⁻¹) ^ (ν j))) := by
            rw [Matrix.mul_smul]
        _ = L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ w ^ ((d : ℤ) - (ν j : ℤ))) := by
            congr 1
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
                zpow_sub₀ hw0, zpow_natCast, inv_pow, div_eq_mul_inv]
            · simp [hij]
    rw [hfac w hw, hM_eq]

private lemma exists_grothendieck_reduction_step {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (_ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (d K : ℕ) {g : ℂ → ℂ} (hg_cont : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    {M_inf0 : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hdet0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf0 ζ).det = ζ ^ K * g ζ) :
    ∀ s : ℕ, ∀ (ν : Fin m → ℕ) (L M N : ℂ → Matrix (Fin m) (Fin m) ℂ),
      ∑ j : Fin m, ν j ≤ K →
      K - ∑ j : Fin m, ν j ≤ s →
      DifferentiableOn ℂ L (ball (0 : ℂ) t₁⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L ζ)) →
      DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖} →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M w)) →
      DifferentiableOn ℂ N (ball (0 : ℂ) t₂) →
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w)) →
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
        L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) = ζ ^ d • M ζ⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
        (L ζ).det * ζ ^ (∑ j : Fin m, ν j) = (M_inf0 ζ).det) →
      ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
        DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
        (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
        DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
        (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
        (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
          G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  classical
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁)
  intro s
  induction s with
  | zero =>
    intro ν L M N hsum_le hs_le hL_d hL_u _hM_d _hM_u hN_d hN_u hfac hL_rel hL_det
    have hsum_eq : ∑ j : Fin m, ν j = K := by omega
    have hL0_u : IsUnit (L 0) := by
      by_contra hnu
      have hdetL0 : (L 0).det = 0 := by
        by_contra hne
        exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hev : (fun ζ ↦ (L ζ).det) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem),
          nhdsWithin_le_nhds hdet0, self_mem_nhdsWithin] with ζ hζb hζd hζ0
        have h1 : (L ζ).det * ζ ^ K = g ζ * ζ ^ K := by
          rw [← hsum_eq, hL_det ζ ⟨hζb, hζ0⟩, hζd, hsum_eq, mul_comm]
        exact mul_right_cancel₀ (pow_ne_zero K hζ0) h1
      have hLdet_cont : ContinuousAt (fun ζ ↦ (L ζ).det) 0 :=
        (differentiableOn_matrix_det hL_d).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
      exact hg0
        ((eq_of_continuousAt_of_eventuallyEq_nhdsNE hLdet_cont hg_cont hev).symm.trans hdetL0)
    exact birkhoff_finish_of_isUnit_zero ht₁ hL_d hL_u hL0_u hN_d hN_u hfac hL_rel
  | succ s ih =>
    intro ν L M N hsum_le hs_le hL_d hL_u hM_d hM_u hN_d hN_u hfac hL_rel hL_det
    by_cases hL0_u : IsUnit (L 0)
    · exact birkhoff_finish_of_isUnit_zero ht₁ hL_d hL_u hL0_u hN_d hN_u hfac hL_rel
    · have hdetL0 : (L 0).det = 0 := by
        by_contra hne
        exact hL0_u ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hv_ne, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetL0
      let S : Finset (Fin m) := Finset.univ.filter fun j ↦ v j ≠ 0
      have hS_ne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hv_ne
        ext j
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty j this
      obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S ν hS_ne
      have hvj₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      let Umat : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
        ∑ r ∈ S.erase j₀,
          ((v r / v j₀) * w ^ (ν r - ν j₀)) • Matrix.single r j₀ (1 : ℂ)
      let E : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ 1 + Umat w
      let Einv : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ 1 - Umat w
      have hUmat_sq : ∀ w : ℂ, Umat w * Umat w = 0 := fun w ↦ by
        dsimp only [Umat]
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
        have hr₂_ne : j₀ ≠ r₂ := (Finset.ne_of_mem_erase hr₂).symm
        have hsingle : Matrix.single r₁ j₀ (1 : ℂ) * Matrix.single r₂ j₀ (1 : ℂ) = 0 := by
          ext i k
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j = j₀
          · subst hj; simp [Matrix.single_apply, hr₂_ne.symm]
          · simp [Matrix.single_apply, Ne.symm hj]
        rw [Matrix.smul_mul, Matrix.mul_smul, hsingle, smul_zero, smul_zero]
      have hE_mul_inv : ∀ w : ℂ, E w * Einv w = 1 := fun w ↦ by
        dsimp only [E, Einv]
        calc (1 + Umat w) * (1 - Umat w) = 1 - Umat w * Umat w := by noncomm_ring
          _ = 1 := by rw [hUmat_sq w, sub_zero]
      have hEinv_mul : ∀ w : ℂ, Einv w * E w = 1 := fun w ↦ by
        dsimp only [E, Einv]
        calc (1 - Umat w) * (1 + Umat w) = 1 - Umat w * Umat w := by noncomm_ring
          _ = 1 := by rw [hUmat_sq w, sub_zero]
      have hE_u : ∀ w : ℂ, IsUnit (E w) := fun w ↦
        Units.isUnit ⟨E w, Einv w, hE_mul_inv w, hEinv_mul w⟩
      have hEinv_u : ∀ w : ℂ, IsUnit (Einv w) := fun w ↦
        Units.isUnit ⟨Einv w, E w, hEinv_mul w, hE_mul_inv w⟩
      have hUmat_d : ∀ t : Set ℂ, DifferentiableOn ℂ Umat t := fun t ↦ by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        have heq : (fun w ↦ Umat w i j) = fun w ↦
            ∑ r ∈ S.erase j₀,
              ((v r / v j₀) * w ^ (ν r - ν j₀)) * Matrix.single r j₀ (1 : ℂ) i j :=
          funext fun w ↦ by
            simp only [Umat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [heq]
        refine differentiableOn_finset_sum_aux fun r _ ↦ ?_
        exact ((differentiableOn_const _).mul
          (differentiableOn_id.pow (ν r - ν j₀))).mul (differentiableOn_const _)
      have hE_d : DifferentiableOn ℂ E U₂ := (differentiableOn_const 1).add (hUmat_d U₂)
      have hEinv_d : DifferentiableOn ℂ Einv U₁ := (differentiableOn_const 1).sub (hUmat_d U₁)
      let Cv : Matrix (Fin m) (Fin m) ℂ :=
        (1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ (fun r ↦ v r / v j₀)
      have hCv_det : Cv.det = 1 := by rw [det_one_updateCol, div_self hvj₀]
      have hdiag_E : ∀ ζ : ℂ, ζ ≠ 0 →
          Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) * E ζ⁻¹ =
            Cv * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) := fun ζ hζ ↦ by
        ext r j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [Cv, Matrix.updateCol_self, E, Umat, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hrj : r = j
          · subst hrj
            have hsum0 : ∑ x ∈ S.erase r,
                (v x / v r) * (ζ⁻¹) ^ (ν x - ν r) * Matrix.single x r (1 : ℂ) r r = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hne : x ≠ r := Finset.ne_of_mem_erase hx
                rw [Matrix.single_apply, ite_eq_right (by simp [hne]), mul_zero]
            rw [hsum0, Matrix.one_apply_eq, add_zero, mul_one, div_self hvj₀, one_mul]
          · rw [Matrix.one_apply_ne hrj, zero_add]
            by_cases hrS : r ∈ S
            · have hr_er : r ∈ S.erase j := Finset.mem_erase.mpr ⟨hrj, hrS⟩
              rw [Finset.sum_eq_single r]
              · have h1 : Matrix.single r j (1 : ℂ) r j = 1 := by simp
                rw [h1, mul_one]
                have hle : ν j ≤ ν r := hj₀_min r hrS
                have hpow : ζ ^ (ν r) * (ζ⁻¹) ^ (ν r - ν j) = ζ ^ (ν j) := by
                  have hsplit : ζ ^ (ν r) = ζ ^ (ν j) * ζ ^ (ν r - ν j) := by
                    rw [← pow_add, Nat.add_sub_cancel' hle]
                  rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, mul_one]
                calc ζ ^ (ν r) * ((v r / v j) * (ζ⁻¹) ^ (ν r - ν j))
                    = (v r / v j) * (ζ ^ (ν r) * (ζ⁻¹) ^ (ν r - ν j)) := by ring
                  _ = (v r / v j) * ζ ^ (ν j) := by rw [hpow]
              · intro x _ hxr
                rw [Matrix.single_apply, ite_eq_right (by simp [hxr]), mul_zero]
              · intro h; exact absurd hr_er h
            · have hvr0 : v r = 0 := by
                by_contra hne
                exact hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
              have hsum0 : ∑ x ∈ S.erase j,
                  (v x / v j) * (ζ⁻¹) ^ (ν x - ν j) * Matrix.single x j (1 : ℂ) r j = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  have hxr : x ≠ r := fun h ↦ hrS (h ▸ Finset.mem_of_mem_erase hx)
                  rw [Matrix.single_apply, ite_eq_right (by simp [hxr]), mul_zero]
              rw [hsum0, hvr0, zero_div, zero_mul, mul_zero]
        · simp only [Cv, Matrix.updateCol_ne hj, E, Umat, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          have hsum0 : ∑ x ∈ S.erase j₀,
              ((v x / v j₀) * (ζ⁻¹) ^ (ν x - ν j₀)) *
                Matrix.single x j₀ (1 : ℂ) r j = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              rw [Matrix.single_apply, ite_eq_right (by simp [Ne.symm hj]), mul_zero]
          rw [hsum0, add_zero]
          by_cases hrj : r = j
          · subst hrj; simp
          · simp [hrj]
      let L₁ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ L ζ * Cv
      have hL₁_d : DifferentiableOn ℂ L₁ (ball (0 : ℂ) t₁⁻¹) :=
        hL_d.mul (differentiableOn_const Cv)
      have hL₁_0 : ∀ i : Fin m, L₁ 0 i j₀ = 0 := fun i ↦ by
        change (L 0 * Cv) i j₀ = 0
        rw [Matrix.mul_apply]
        have heq : ∑ r : Fin m, L 0 i r * Cv r j₀ = (v j₀)⁻¹ * (L 0 *ᵥ v) i := by
          simp only [Cv, Matrix.updateCol_self, Matrix.mulVec, dotProduct, Finset.mul_sum,
            div_eq_mul_inv]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [heq, hLv]; simp
      let L' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ Matrix.of fun i j ↦
        if j = j₀ then dslope (fun z ↦ L₁ z i j₀) 0 ζ else L₁ ζ i j
      have hL'_d : DifferentiableOn ℂ L' (ball (0 : ℂ) t₁⁻¹) := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun ζ ↦ L' ζ i j) = dslope (fun z ↦ L₁ z i j) 0 :=
            funext fun ζ ↦ by simp [L']
          rw [heq]
          exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
            (differentiableOn_matrix_iff.mp hL₁_d i j)
        · have heq : (fun ζ ↦ L' ζ i j) = fun ζ ↦ L₁ ζ i j :=
            funext fun ζ ↦ by simp [L', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hL₁_d i j
      let D0 : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
        Matrix.diagonal (Function.update (fun _ : Fin m ↦ (1 : ℂ)) j₀ ζ)
      have hL'_mul : ∀ ζ : ℂ, L' ζ * D0 ζ = L ζ * Cv := fun ζ ↦ by
        ext i j
        rw [Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [L', Matrix.of_apply, ↓reduceIte, Function.update_self]
          have hds := sub_smul_dslope (fun z ↦ L₁ z i j) 0 ζ
          rw [sub_zero, smul_eq_mul, hL₁_0 i, sub_zero, mul_comm] at hds
          exact hds
        · simp [L', L₁, hj]
      have hD0_det : ∀ ζ : ℂ, (D0 ζ).det = ζ := fun ζ ↦ by
        rw [Matrix.det_diagonal, Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      let ν' : Fin m → ℕ := Function.update ν j₀ (ν j₀ + 1)
      have hsum_ν' : ∑ j : Fin m, ν' j = (∑ j : Fin m, ν j) + 1 := by
        dsimp only [ν']
        rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
        have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ j₀)
        omega
      have hD0_diag : ∀ ζ : ℂ,
          D0 ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) =
            Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j)) := fun ζ ↦ by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [ν', pow_succ']
        · simp [ν', hj]
      let M' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ M w * E w
      let N' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Einv w * N w
      have hL'_rel : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          L' ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j)) = ζ ^ d • M' ζ⁻¹ :=
        fun ζ hζ ↦ by
        calc L' ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j))
            = L' ζ * (D0 ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) := by rw [hD0_diag]
          _ = (L' ζ * D0 ζ) * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) := by
              simp only [Matrix.mul_assoc]
          _ = L ζ * (Cv * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) := by
              rw [hL'_mul, Matrix.mul_assoc]
          _ = L ζ * (Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) * E ζ⁻¹) := by
              rw [hdiag_E ζ hζ.2]
          _ = (L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) * E ζ⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = (ζ ^ d • M ζ⁻¹) * E ζ⁻¹ := by rw [hL_rel ζ hζ]
          _ = ζ ^ d • M' ζ⁻¹ := by dsimp only [M']; rw [Matrix.smul_mul]
      have hL'_det : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j) = (M_inf0 ζ).det := fun ζ hζ ↦ by
        calc (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j)
            = ((L' ζ).det * ζ) * ζ ^ (∑ j : Fin m, ν j) := by
                rw [hsum_ν', pow_succ]; ring
          _ = (L' ζ * D0 ζ).det * ζ ^ (∑ j : Fin m, ν j) := by
                rw [Matrix.det_mul, hD0_det]
          _ = (L ζ * Cv).det * ζ ^ (∑ j : Fin m, ν j) := by rw [hL'_mul]
          _ = (L ζ).det * ζ ^ (∑ j : Fin m, ν j) := by
                rw [Matrix.det_mul, hCv_det, mul_one]
          _ = (M_inf0 ζ).det := hL_det ζ hζ
      have hL'_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L' ζ) := fun ζ hζ ↦ by
        have hLu := hL_u ζ hζ
        have hdet_ne : (L' ζ).det * ζ ≠ 0 := by
          have h1 : (L' ζ).det * ζ = (L' ζ * D0 ζ).det := by rw [Matrix.det_mul, hD0_det]
          rw [h1, hL'_mul, Matrix.det_mul, hCv_det, mul_one]
          exact ((Matrix.isUnit_iff_isUnit_det _).mp hLu).ne_zero
        exact (Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne))
      have hsum'_le : ∑ j : Fin m, ν' j ≤ K := by
        by_contra hgt
        push Not at hgt
        let r : ℕ := (∑ j : Fin m, ν' j) - K
        have hr_pos : 0 < r := Nat.sub_pos_of_lt hgt
        have hpow_split : ∑ j : Fin m, ν' j = K + r := by omega
        have hev : (fun ζ ↦ (L' ζ).det * ζ ^ r) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem),
            nhdsWithin_le_nhds hdet0, self_mem_nhdsWithin] with ζ hζb hζd hζ0
          have h1 : (L' ζ).det * ζ ^ r * ζ ^ K = g ζ * ζ ^ K := by
            calc (L' ζ).det * ζ ^ r * ζ ^ K
                = (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j) := by rw [hpow_split, pow_add]; ring
              _ = (M_inf0 ζ).det := hL'_det ζ ⟨hζb, hζ0⟩
              _ = g ζ * ζ ^ K := by rw [hζd]; ring
          exact mul_right_cancel₀ (pow_ne_zero K hζ0) h1
        have hcont : ContinuousAt (fun ζ ↦ (L' ζ).det * ζ ^ r) 0 :=
          ((differentiableOn_matrix_det hL'_d).continuousOn.continuousAt
            (isOpen_ball.mem_nhds h0_mem)).mul (continuous_pow r).continuousAt
        have heq0 := eq_of_continuousAt_of_eventuallyEq_nhdsNE hcont hg_cont hev
        rw [zero_pow (Nat.ne_of_gt hr_pos), mul_zero] at heq0
        exact hg0 heq0.symm
      have hs'_le : K - ∑ j : Fin m, ν' j ≤ s := by omega
      have hfac' : ∀ w ∈ U₁ ∩ U₂, G w = M' w * N' w := fun w hw ↦ by
        dsimp only [M', N']
        calc G w = M w * N w := hfac w hw
          _ = M w * (E w * Einv w) * N w := by rw [hE_mul_inv, Matrix.mul_one]
          _ = (M w * E w) * (Einv w * N w) := by simp only [Matrix.mul_assoc]
      exact ih ν' L' M' N' hsum'_le hs'_le hL'_d hL'_u (hM_d.mul hE_d)
        (fun w hw ↦ (hM_u w hw).mul (hE_u w)) (hEinv_d.mul hN_d)
        (fun w hw ↦ (hEinv_u w).mul (hN_u w hw)) hfac' hL'_rel hL'_det

/-- Grothendieck column reduction at `ζ = 0`, converting a zero-free outer factor `M` with
meromorphic behavior at infinity into a Birkhoff factorization on `{t₁ < ‖w‖ < t₂}`. -/
theorem exists_grothendieck_reduction_at_zero {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {d : ℕ} {M N M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hM_diff : DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖})
    (hM_unit : ∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M w))
    (hN_diff : DifferentiableOn ℂ N (ball (0 : ℂ) t₂))
    (hN_unit : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w))
    (hfac : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w)
    (hMinf_diff : DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹))
    (hMinf_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d • M ζ⁻¹) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁)
  have hMinf_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (M_inf ζ) := fun ζ hζ ↦ by
    rw [hMinf_eq ζ hζ, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    have hζ0 : ζ ≠ 0 := hζ.2
    have hinv_mem : ζ⁻¹ ∈ {w : ℂ | t₁ < ‖w‖} := by
      change t₁ < ‖ζ⁻¹‖
      rw [norm_inv]
      have hlt : ‖ζ‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hζ.1
      simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hlt
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero d hζ0))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit ζ⁻¹ hinv_mem)).ne_zero
  have hf_an : AnalyticAt ℂ (fun ζ ↦ (M_inf ζ).det) 0 :=
    (differentiableOn_matrix_det hMinf_diff).analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hf_nzero : ∃ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det ≠ 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := min (ρ / 2) (t₁⁻¹ / 2)
    have hr : 0 < r := lt_min (half_pos hρ) (half_pos (inv_pos.mpr ht₁))
    refine ⟨(r : ℂ), hball ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    · have hmem : (r : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]
            exact (min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr ht₁)),
          Complex.ofReal_ne_zero.mpr hr.ne'⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (hMinf_u (r : ℂ) hmem)).ne_zero
  have hf_not_ev : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det = 0 := fun h ↦
    (hf_nzero.and_eventually h).exists.elim fun _ h' ↦ h'.1 h'.2
  obtain ⟨K, g, hg_an, hg0, hdet0⟩ :=
    hf_an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hf_not_ev
  have hdet0' : ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det = ζ ^ K * g ζ := by
    filter_upwards [hdet0] with ζ hζ
    simpa [sub_zero, smul_eq_mul] using hζ
  exact exists_grothendieck_reduction_step ht₁ ht d K hg_an.continuousAt hg0 hdet0' K
    (fun _ ↦ 0) M_inf M N (by simp) (by simp) hMinf_diff hMinf_u hM_diff hM_unit hN_diff hN_unit
    hfac (fun ζ hζ ↦ by simp [hMinf_eq ζ hζ]) (fun ζ _ ↦ by simp)

/-! ### Step D: Analytic continuation to the full annulus -/

/-- Analytically continues a Birkhoff factorization from a subannulus `{t₁ < ‖w‖ < t₂}` to the
full annulus `{r₁ < ‖w‖ < r₂}`. -/
theorem extend_birkhoff_factorization_on_annulus {m : ℕ} {r₁ t₁ t₂ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hrt₁ : r₁ < t₁) (ht₁₂ : t₁ < t₂) (ht₂r : t₂ < r₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hG_unit : ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ → IsUnit (G w))
    {k : Fin m → ℤ} {Gp₀ Gm₀ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hGp₀_d : DifferentiableOn ℂ Gp₀ (ball (0 : ℂ) t₂))
    (hGp₀_u : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp₀ w))
    (hGm₀_d : DifferentiableOn ℂ Gm₀ (ball (0 : ℂ) t₁⁻¹))
    (hGm₀_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm₀ ζ))
    (hfac₀ : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
      G w = Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w) :
    ∃ (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) ∧
      (∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ →
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  have ht₁_pos : 0 < t₁ := hr₁.trans hrt₁
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
  let A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  let Gp : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
    if ‖w‖ < t₂ then Gp₀ w
    else Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w
  let Gm : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
    if ‖ζ‖ < t₁⁻¹ then Gm₀ ζ
    else G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j))
  have hGp_eq_outer : ∀ w : ℂ, t₁ < ‖w‖ → ‖w‖ < r₂ →
      Gp w = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w :=
    fun w hw1 hw2 ↦ by
    dsimp only [Gp]
    split_ifs with hlt
    · have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans hw1)
      have hwinv : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hw1
      have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp (hGm₀_u w⁻¹ hwinv)
      have hf := hfac₀ w ⟨by simpa [mem_ball_zero_iff] using hlt, hw1⟩
      calc Gp₀ w = 1 * Gp₀ w := (Matrix.one_mul _).symm
        _ = (Matrix.diagonal (fun j ↦ w ^ (-k j)) * Matrix.diagonal (fun j ↦ w ^ (k j))) *
              Gp₀ w := by rw [diagonal_zpow_neg_mul k hw0]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * ((Gm₀ w⁻¹)⁻¹ * Gm₀ w⁻¹) *
              Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w := by
            rw [Matrix.nonsing_inv_mul _ hGmu, Matrix.mul_one]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ *
              (Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w := by rw [← hf]
    · rfl
  have hGm_eq_outer : ∀ ζ : ℂ, t₂⁻¹ < ‖ζ‖ → ‖ζ‖ < r₁⁻¹ →
      Gm ζ = G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) :=
    fun ζ hζ1 hζ2 ↦ by
    dsimp only [Gm]
    split_ifs with hlt
    · have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hζ1)
      have hw0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
      have hlt2 : ‖ζ⁻¹‖ < t₂ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hζ1
      have hgt1 : t₁ < ‖ζ⁻¹‖ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hlt
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u ζ⁻¹ (by simpa [mem_ball_zero_iff] using hlt2))
      have hf := hfac₀ ζ⁻¹ ⟨by simpa [mem_ball_zero_iff] using hlt2, hgt1⟩
      rw [inv_inv] at hf
      have hdiag : Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
          Matrix.diagonal (fun j ↦ ζ ^ (k j)) = 1 := by
        have hrew : (fun j : Fin m ↦ ζ ^ (k j)) = fun j : Fin m ↦ (ζ⁻¹) ^ (-k j) :=
          funext fun j ↦ by rw [zpow_neg, inv_zpow, inv_inv]
        rw [hrew]
        exact diagonal_zpow_mul_neg k hw0
      calc Gm₀ ζ = Gm₀ ζ * 1 := (Matrix.mul_one _).symm
        _ = Gm₀ ζ * (Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
              Matrix.diagonal (fun j ↦ ζ ^ (k j))) := by rw [hdiag]
        _ = Gm₀ ζ * Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
              (Gp₀ ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹) * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by
            rw [Matrix.mul_nonsing_inv _ hGpu, Matrix.mul_one, Matrix.mul_assoc]
        _ = (Gm₀ ζ * Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) * Gp₀ ζ⁻¹) *
              (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by
            simp only [Matrix.mul_assoc]
        _ = G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by rw [← hf]
    · rfl
  have hGp_d : DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    by_cases hlt : ‖w‖ < t₂
    · have h1 : DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) :=
        hGp₀_d.congr fun z hz ↦ by
          have hzlt : ‖z‖ < t₂ := by simpa [mem_ball_zero_iff] using hz
          simp [Gp, hzlt]
      exact (h1.differentiableAt (isOpen_ball.mem_nhds
        (by simpa [mem_ball_zero_iff] using hlt))).differentiableWithinAt
    · have hgt : t₁ < ‖w‖ := ht₁₂.trans_le (not_lt.mp hlt)
      let V : Set ℂ := {z : ℂ | t₁ < ‖z‖ ∧ ‖z‖ < r₂}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hmaps : MapsTo Inv.inv V (ball (0 : ℂ) t₁⁻¹) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hz.1
      have hGmc : DifferentiableOn ℂ (fun z ↦ (Gm₀ z⁻¹)⁻¹) V :=
        differentiableOn_matrix_inv
          (differentiableOn_matrix_comp_inv hGm₀_d
            (fun z hz ↦ norm_pos_iff.mp (ht₁_pos.trans hz.1)) hmaps)
          (fun z hz ↦ hGm₀_u z⁻¹ (hmaps hz))
      have hV_d : DifferentiableOn ℂ Gp V :=
        (((differentiableOn_diagonal_zpow (fun j ↦ -k j)
          (fun z (hz : z ∈ V) ↦ norm_pos_iff.mp (ht₁_pos.trans hz.1))).mul hGmc).mul
          (hG_diff.mono fun z hz ↦ ⟨hrt₁.trans hz.1, hz.2⟩)).congr
          fun z hz ↦ hGp_eq_outer z hz.1 hz.2
      exact (hV_d.differentiableAt (hV_open.mem_nhds ⟨hgt, hw⟩)).differentiableWithinAt
  have hGp_u : ∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    by_cases hlt : ‖w‖ < t₂
    · simpa [Gp, hlt] using hGp₀_u w (by simpa [mem_ball_zero_iff] using hlt)
    · have hgt : t₁ < ‖w‖ := ht₁₂.trans_le (not_lt.mp hlt)
      rw [hGp_eq_outer w hgt hw]
      have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans hgt)
      have hwinv : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt
      have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp (hGm₀_u w⁻¹ hwinv)
      have hGmiu : IsUnit (Gm₀ w⁻¹)⁻¹ :=
        Units.isUnit ⟨(Gm₀ w⁻¹)⁻¹, Gm₀ w⁻¹, Matrix.nonsing_inv_mul _ hGmu,
          Matrix.mul_nonsing_inv _ hGmu⟩
      exact ((isUnit_diagonal_zpow (fun j ↦ -k j) hw0).mul hGmiu).mul
        (hG_unit w (hrt₁.trans hgt) hw)
  have hGm_d : DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    by_cases hlt : ‖ζ‖ < t₁⁻¹
    · have h1 : DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) :=
        hGm₀_d.congr fun z hz ↦ by
          have hzlt : ‖z‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hz
          simp [Gm, hzlt]
      exact (h1.differentiableAt (isOpen_ball.mem_nhds
        (by simpa [mem_ball_zero_iff] using hlt))).differentiableWithinAt
    · have hgt : t₂⁻¹ < ‖ζ‖ :=
        (inv_strictAnti₀ ht₁_pos ht₁₂).trans_le (not_lt.mp hlt)
      let W : Set ℂ := {z : ℂ | t₂⁻¹ < ‖z‖ ∧ ‖z‖ < r₁⁻¹}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hmapsA : MapsTo Inv.inv W A := fun z hz ↦ by
        have hz0 : 0 < ‖z‖ := (inv_pos.mpr ht₂_pos).trans hz.1
        refine ⟨?_, ?_⟩
        · rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ hz0 hz.2
        · rw [norm_inv]
          have hlt2 : ‖z‖⁻¹ < t₂ := by
            simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hz.1
          exact hlt2.trans ht₂r
      have hmapsU1 : MapsTo Inv.inv W (ball (0 : ℂ) t₂) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_inv]
        simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hz.1
      have hGpc : DifferentiableOn ℂ (fun z ↦ (Gp₀ z⁻¹)⁻¹) W :=
        differentiableOn_matrix_inv
          (differentiableOn_matrix_comp_inv hGp₀_d
            (fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)) hmapsU1)
          (fun z hz ↦ hGp₀_u z⁻¹ (hmapsU1 hz))
      have hGc : DifferentiableOn ℂ (fun z ↦ G z⁻¹) W :=
        differentiableOn_matrix_comp_inv hG_diff
          (fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)) hmapsA
      have hW_d : DifferentiableOn ℂ Gm W :=
        ((hGc.mul hGpc).mul (differentiableOn_diagonal_zpow k
          (fun z (hz : z ∈ W) ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)))).congr
          fun z hz ↦ hGm_eq_outer z hz.1 hz.2
      exact (hW_d.differentiableAt (hW_open.mem_nhds ⟨hgt, hζ⟩)).differentiableWithinAt
  have hGm_u : ∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    by_cases hlt : ‖ζ‖ < t₁⁻¹
    · simpa [Gm, hlt] using hGm₀_u ζ (by simpa [mem_ball_zero_iff] using hlt)
    · have hgt : t₂⁻¹ < ‖ζ‖ :=
        (inv_strictAnti₀ ht₁_pos ht₁₂).trans_le (not_lt.mp hlt)
      rw [hGm_eq_outer ζ hgt hζ]
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hgt)
      have hlt2 : ‖ζ⁻¹‖ < t₂ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hgt
      have hgt1 : r₁ < ‖ζ⁻¹‖ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hζ
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u ζ⁻¹ (by simpa [mem_ball_zero_iff] using hlt2))
      have hGpiu : IsUnit (Gp₀ ζ⁻¹)⁻¹ :=
        Units.isUnit ⟨(Gp₀ ζ⁻¹)⁻¹, Gp₀ ζ⁻¹, Matrix.nonsing_inv_mul _ hGpu,
          Matrix.mul_nonsing_inv _ hGpu⟩
      exact ((hG_unit ζ⁻¹ hgt1 (hlt2.trans ht₂r)).mul hGpiu).mul
        (isUnit_diagonal_zpow k hζ0)
  refine ⟨Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, fun w hw1 hw2 ↦ ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hr₁.trans hw1)
  by_cases hlt2 : ‖w‖ < t₂
  · by_cases hgt1 : t₁ < ‖w‖
    · have hwinv_lt : ‖w⁻¹‖ < t₁⁻¹ := by
        rw [norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt1
      dsimp only [Gp, Gm]
      rw [ite_eq_left hlt2, ite_eq_left hwinv_lt]
      exact hfac₀ w ⟨by simpa [mem_ball_zero_iff] using hlt2, hgt1⟩
    · have hle1 : ‖w‖ ≤ t₁ := not_lt.mp hgt1
      have hwinv_ge : t₁⁻¹ ≤ ‖w⁻¹‖ := by
        rw [norm_inv]; exact inv_anti₀ (hr₁.trans hw1) hle1
      have hGpeq : Gp w = Gp₀ w := by simp [Gp, hlt2]
      have hGmeq :
          Gm w⁻¹ = G w * (Gp₀ w)⁻¹ * Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) := by
        have hnot : ¬ ‖w⁻¹‖ < t₁⁻¹ := not_lt.mpr hwinv_ge
        dsimp only [Gm]
        rw [ite_eq_right hnot, inv_inv]
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u w (by simpa [mem_ball_zero_iff] using hlt2))
      have hdiag : Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
          Matrix.diagonal (fun j ↦ w ^ (k j)) = 1 := by
        have hrew : (fun j : Fin m ↦ (w⁻¹) ^ (k j)) = fun j : Fin m ↦ w ^ (-k j) :=
          funext fun j ↦ by rw [inv_zpow, zpow_neg]
        rw [hrew]
        exact diagonal_zpow_neg_mul k hw0
      rw [hGpeq, hGmeq]
      calc G w = G w * ((Gp₀ w)⁻¹ * Gp₀ w) := by
            rw [Matrix.nonsing_inv_mul _ hGpu, Matrix.mul_one]
        _ = G w * (Gp₀ w)⁻¹ *
              (Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
                Matrix.diagonal (fun j ↦ w ^ (k j))) * Gp₀ w := by
            rw [hdiag, Matrix.mul_one, Matrix.mul_assoc]
        _ = G w * (Gp₀ w)⁻¹ * Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
              Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w := by
            simp only [Matrix.mul_assoc]
  · have hge2 : t₂ ≤ ‖w‖ := not_lt.mp hlt2
    have hgt1 : t₁ < ‖w‖ := ht₁₂.trans_le hge2
    have hwinv_lt : ‖w⁻¹‖ < t₁⁻¹ := by
      rw [norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt1
    have hGmeq : Gm w⁻¹ = Gm₀ w⁻¹ := by dsimp only [Gm]; rw [ite_eq_left hwinv_lt]
    have hGpeq : Gp w = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w :=
      hGp_eq_outer w hgt1 hw2
    have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hGm₀_u w⁻¹ (by simpa [mem_ball_zero_iff] using hwinv_lt))
    rw [hGmeq, hGpeq]
    calc G w = (Gm₀ w⁻¹ * (Gm₀ w⁻¹)⁻¹) * G w := by
          rw [Matrix.mul_nonsing_inv _ hGmu, Matrix.one_mul]
      _ = Gm₀ w⁻¹ *
            (Matrix.diagonal (fun j ↦ w ^ (k j)) * Matrix.diagonal (fun j ↦ w ^ (-k j))) *
            (Gm₀ w⁻¹)⁻¹ * G w := by rw [diagonal_zpow_mul_neg k hw0, Matrix.mul_one]
      _ = Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) *
            (Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w) := by
          simp only [Matrix.mul_assoc]

end TauCeti.RiemannSurface.MeromorphicFunction
