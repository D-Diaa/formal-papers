/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryTangent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Positive Tangential Lower Bound for Monge–Ampère Solutions

This module proves the Caffarelli–Nirenberg–Spruck (1984) uniform positive tangential second
derivative lower bound `c_* ≤ D²ũ(0)(e₁, e₁)` (`n ≥ 2`) at a normalized boundary point
`0 ∈ frontier Ω̃` via an explicit global quadratic upper barrier and
`mongeAmpere_comparison_strict`.
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix RealInnerProductSpace

section CNSBarrier

/-- Exact Monge–Ampère determinant of the CNS global quadratic barrier
`w(y) = -β y₀ + (1/2) (B₁ y₀² + 2 γ y₀ y₁ + C₁ y₁² + A₁ ∑_{k ≥ 2} y_k²)` in dimension `n ≥ 2`. -/
theorem mongeAmpereDet_cns_quadratic {n : ℕ} (hn : 2 ≤ n) (β B₁ C₁ γ A₁ : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, hn⟩
    let S : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      -β * y i₀ + (1 / 2) * (B₁ * (y i₀) ^ 2 + 2 * γ * y i₀ * y i₁ + C₁ * (y i₁) ^ 2 +
        A₁ * ∑ k ∈ S, (y k) ^ 2)
    ContDiff ℝ 2 w ∧
      ∀ x : EuclideanSpace ℝ (Fin n), mongeAmpereDet w x = (B₁ * C₁ - γ ^ 2) * A₁ ^ (n - 2) := by
  intro i₀ i₁ S w
  have hi01 : i₀ ≠ i₁ := by intro h; have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hp_cd : ∀ k : Fin n, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hw_cd : ContDiff ℝ 2 w := by
    dsimp [w]
    refine (contDiff_const.mul (hp_cd i₀)).add (contDiff_const.mul ?_)
    refine (((contDiff_const.mul ((hp_cd i₀).pow 2)).add
      ((contDiff_const.mul (hp_cd i₀)).mul (hp_cd i₁))).add
      (contDiff_const.mul ((hp_cd i₁).pow 2))).add (contDiff_const.mul ?_)
    exact ContDiff.sum fun k _ ↦ (hp_cd k).pow 2
  refine ⟨hw_cd, fun x ↦ ?_⟩
  let p : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  have hp_fd : ∀ (k : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) (p k) z :=
    fun k z ↦ (p k).hasFDerivAt
  have hp_sq_fd : ∀ (k : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y k) ^ 2) ((2 * z k) • p k) z :=
    fun k z ↦ by
      have h := (hp_fd k z).pow 2
      refine h.congr_fderiv ?_
      ext v; simp [p]
  have hprod_fd : ∀ z : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₀ * y i₁)
        (z i₁ • p i₀ + z i₀ • p i₁) z := fun z ↦ by
    have h := (hp_fd i₀ z).mul (hp_fd i₁ z)
    refine h.congr_fderiv ?_
    ext v; simp [p]; ring
  have hD1 : ∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ w z =
      (-β + B₁ * z i₀ + γ * z i₁) • p i₀ + (γ * z i₀ + C₁ * z i₁) • p i₁ +
        ∑ k ∈ S, (A₁ * z k) • p k := fun z ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -β * y i₀)
        ((-β) • p i₀) z := (hp_fd i₀ z).const_mul (-β)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ B₁ * (y i₀) ^ 2)
        (B₁ • ((2 * z i₀) • p i₀)) z := (hp_sq_fd i₀ z).const_mul B₁
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * γ * y i₀ * y i₁)
        ((2 * γ) • (z i₁ • p i₀ + z i₀ • p i₁)) z := by
      simpa only [mul_assoc] using (hprod_fd z).const_mul (2 * γ)
    have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ C₁ * (y i₁) ^ 2)
        (C₁ • ((2 * z i₁) • p i₁)) z := (hp_sq_fd i₁ z).const_mul C₁
    have h5 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ A₁ * ∑ k ∈ S, (y k) ^ 2)
        (A₁ • ∑ k ∈ S, (2 * z k) • p k) z :=
      (HasFDerivAt.fun_sum fun k _ ↦ hp_sq_fd k z).const_mul A₁
    have htot := h1.fun_add ((((h2.fun_add h3).fun_add h4).fun_add h5).const_mul (1 / 2))
    rw [htot.fderiv]
    ext v
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    have hS1 : ∑ k ∈ S, A₁ * z k * (p k) v = A₁ * ∑ k ∈ S, z k * (p k) v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hS2 : ∑ k ∈ S, 2 * z k * (p k) v = 2 * ∑ k ∈ S, z k * (p k) v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hS1, hS2]; ring
  have hD2 : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ w) x v₁ v₂ =
      (B₁ * v₁ i₀ + γ * v₁ i₁) * v₂ i₀ + (γ * v₁ i₀ + C₁ * v₁ i₁) * v₂ i₁ +
        ∑ k ∈ S, (A₁ * v₁ k) * v₂ k := fun v₁ v₂ ↦ by
    have hfd_eq : fderiv ℝ w = fun z ↦
        (-β + B₁ * z i₀ + γ * z i₁) • p i₀ + (γ * z i₀ + C₁ * z i₁) • p i₁ +
          ∑ k ∈ S, (A₁ * z k) • p k := funext hD1
    rw [hfd_eq]
    have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -β + B₁ * z i₀ + γ * z i₁)
        (B₁ • p i₀ + γ • p i₁) x := by
      have h := ((hasFDerivAt_const (-β) x).fun_add ((hp_fd i₀ x).const_mul B₁)).fun_add
        ((hp_fd i₁ x).const_mul γ)
      simpa only [zero_add] using h
    have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ γ * z i₀ + C₁ * z i₁)
        (γ • p i₀ + C₁ • p i₁) x :=
      ((hp_fd i₀ x).const_mul γ).fun_add ((hp_fd i₁ x).const_mul C₁)
    have hterm1 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (-β + B₁ * z i₀ + γ * z i₁) • p i₀)
        ((B₁ • p i₀ + γ • p i₁).smulRight (p i₀)) x := ha.smul_const (p i₀)
    have hterm2 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (γ * z i₀ + C₁ * z i₁) • p i₁)
        ((γ • p i₀ + C₁ • p i₁).smulRight (p i₁)) x := hb.smul_const (p i₁)
    have hterm3 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ S, (A₁ * z k) • p k)
        (∑ k ∈ S, (A₁ • p k).smulRight (p k)) x :=
      HasFDerivAt.fun_sum fun k _ ↦ ((hp_fd k x).const_mul A₁).smul_const (p k)
    have htot := (hterm1.fun_add hterm2).fun_add hterm3
    rw [htot.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, p]
    rfl
  let H : Matrix (Fin n) (Fin n) ℝ := mongeAmpereHessian w x
  have hH_apply : ∀ i j : Fin n, H i j =
      (if i = i₀ ∧ j = i₀ then B₁ else 0) + (if i = i₀ ∧ j = i₁ then γ else 0) +
      (if i = i₁ ∧ j = i₀ then γ else 0) + (if i = i₁ ∧ j = i₁ then C₁ else 0) +
      (if i ∈ S ∧ i = j then A₁ else 0) := fun i j ↦ by
    dsimp [H]
    rw [mongeAmpereHessian_apply, hD2]
    have hsum : ∑ k ∈ S, A₁ * (EuclideanSpace.single i (1 : ℝ)) k *
        (EuclideanSpace.single j (1 : ℝ)) k = if i ∈ S ∧ i = j then A₁ else 0 := by
      by_cases hiS : i ∈ S
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hiS]
          · simp [hiS, hij]
        · intro k _ hki; simp [hki]
        · intro hni; exact absurd hiS hni
      · simp only [hiS, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := fun h ↦ hiS (h ▸ hk)
        simp [hki]
    rw [hsum]
    by_cases h1 : i = i₀ <;> by_cases h2 : j = i₀ <;>
      by_cases h3 : i = i₁ <;> by_cases h4 : j = i₁ <;>
      simp [h1, h2, h3, h4, hi01, hi01.symm]
  have hH_00 : H i₀ i₀ = B₁ := by rw [hH_apply]; simp [S, hi01]
  have hH_01 : H i₀ i₁ = γ := by rw [hH_apply]; simp [S, hi01, hi01.symm]
  have hH_10 : H i₁ i₀ = γ := by rw [hH_apply]; simp [S, hi01, hi01.symm]
  have hH_11 : H i₁ i₁ = C₁ := by rw [hH_apply]; simp [S, hi01.symm]
  have hH_S : ∀ k ∈ S, H k k = A₁ := fun k hk ↦ by
    have hk0 : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hk1 : k ≠ i₁ := Finset.ne_of_mem_erase hk
    rw [hH_apply]; simp [hk, hk0, hk1]
  have hH_col_S : ∀ i j : Fin n, j ∈ S → i ≠ j → H i j = 0 := fun i j hj hij ↦ by
    have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase hj
    rw [hH_apply]; simp [hj0, hj1, hij]
  have hS_card : S.card = n - 2 := by
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← det_mongeAmpereHessian]
  change H.det = (B₁ * C₁ - γ ^ 2) * A₁ ^ (n - 2)
  rw [Matrix.det_apply']
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hσ_ne : (1 : Equiv.Perm (Fin n)) ≠ σ₁ := by
    intro h
    have := Equiv.congr_fun h i₀
    simp only [Equiv.Perm.coe_one, id_eq, σ₁, Equiv.swap_apply_left] at this
    exact hi01 this
  have hsupp : ∀ σ : Equiv.Perm (Fin n),
      σ ∉ ({1, σ₁} : Finset (Equiv.Perm (Fin n))) →
      (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, H (σ j) j = 0 := by
    intro σ hσ
    suffices hprod : ∏ j : Fin n, H (σ j) j = 0 by rw [hprod, mul_zero]
    by_contra hne
    have hall : ∀ j : Fin n, H (σ j) j ≠ 0 := fun j hj ↦
      hne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hfixS : ∀ j ∈ S, σ j = j := fun j hj ↦ by
      by_contra hneq
      exact hall j (hH_col_S (σ j) j hj hneq)
    have hmap0 : σ i₀ = i₀ ∨ σ i₀ = i₁ := by
      by_contra hnot
      push Not at hnot
      have hmemS : σ i₀ ∈ S :=
        Finset.mem_erase.2 ⟨hnot.2, Finset.mem_erase.2 ⟨hnot.1, Finset.mem_univ _⟩⟩
      exact hnot.1 (σ.injective (hfixS (σ i₀) hmemS))
    have hmap1 : σ i₁ = i₀ ∨ σ i₁ = i₁ := by
      by_contra hnot
      push Not at hnot
      have hmemS : σ i₁ ∈ S :=
        Finset.mem_erase.2 ⟨hnot.2, Finset.mem_erase.2 ⟨hnot.1, Finset.mem_univ _⟩⟩
      exact hnot.2 (σ.injective (hfixS (σ i₁) hmemS))
    rcases hmap0 with h0 | h0
    · have h1 : σ i₁ = i₁ := hmap1.resolve_left fun h10 ↦ hi01 (σ.injective (h0.trans h10.symm))
      have hσ1 : σ = 1 := by
        refine Equiv.ext fun j ↦ ?_
        change σ j = j
        by_cases hj0 : j = i₀
        · subst hj0; exact h0
        · by_cases hj1 : j = i₁
          · subst hj1; exact h1
          · exact hfixS j (Finset.mem_erase.2 ⟨hj1, Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩⟩)
      exact hσ (by simp [hσ1])
    · have h1 : σ i₁ = i₀ := hmap1.resolve_right fun h11 ↦ hi01 (σ.injective (h0.trans h11.symm))
      have hσs : σ = σ₁ := by
        refine Equiv.ext fun j ↦ ?_
        by_cases hj0 : j = i₀
        · subst hj0; simp [σ₁, h0]
        · by_cases hj1 : j = i₁
          · subst hj1; simp [σ₁, h1]
          · have hfj := hfixS j
              (Finset.mem_erase.2 ⟨hj1, Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩⟩)
            simp [σ₁, Equiv.swap_apply_of_ne_of_ne hj0 hj1, hfj]
      exact hσ (by simp [hσs])
  rw [← Finset.sum_subset (Finset.subset_univ ({1, σ₁} : Finset (Equiv.Perm (Fin n))))
    (fun σ _ hσ ↦ hsupp σ hσ)]
  rw [Finset.sum_pair hσ_ne]
  have huniv : (Finset.univ : Finset (Fin n)) = insert i₀ (insert i₁ S) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, S, true_iff, and_true]
    tauto
  have hi0_nmem : i₀ ∉ insert i₁ S := by simp [S, hi01]
  have hi1_nmem : i₁ ∉ S := by simp [S]
  have hprod1 : ∏ j : Fin n, H ((1 : Equiv.Perm (Fin n)) j) j = B₁ * C₁ * A₁ ^ (n - 2) := by
    rw [huniv, Finset.prod_insert hi0_nmem, Finset.prod_insert hi1_nmem]
    simp only [Equiv.Perm.coe_one, id_eq, hH_00, hH_11]
    rw [Finset.prod_congr rfl fun k hk ↦ hH_S k hk, Finset.prod_const, hS_card]
    ring
  have hprod_swap : ∏ j : Fin n, H (σ₁ j) j = γ ^ 2 * A₁ ^ (n - 2) := by
    rw [huniv, Finset.prod_insert hi0_nmem, Finset.prod_insert hi1_nmem]
    have hS_prod : ∏ k ∈ S, H (σ₁ k) k = A₁ ^ (n - 2) := by
      rw [Finset.prod_congr rfl fun k hk ↦ ?_, Finset.prod_const, hS_card]
      have hk0 : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hk1 : k ≠ i₁ := Finset.ne_of_mem_erase hk
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne hk0 hk1, hH_S k hk]
    rw [hS_prod]
    simp only [σ₁, Equiv.swap_apply_left, Equiv.swap_apply_right, hH_10, hH_01]
    ring
  have hsign_swap : (Equiv.Perm.sign σ₁ : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap hi01]; norm_num
  rw [map_one, Units.val_one, Int.cast_one, one_mul, hsign_swap, hprod1, hprod_swap]
  ring

/-- Trilinear expansion remainder bound:
`|T(a+b, a+b, a+b) - T(a, a, a)| ≤ M (3 ‖a‖² ‖b‖ + 3 ‖a‖ ‖b‖² + ‖b‖³)`. -/
theorem trilinear_cubic_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) {M : ℝ} (hT : ‖T‖ ≤ M) (a b : E) :
    |T (fun _ ↦ a + b) - T (fun _ ↦ a)| ≤
      M * (3 * ‖a‖ ^ 2 * ‖b‖ + 3 * ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) := by
  have hvec : ∀ u : E, (fun _ : Fin 3 ↦ u) = ![u, u, u] := fun u ↦ by
    ext i; fin_cases i <;> rfl
  have hs0 : ∀ x y z w : E, T ![x + y, z, w] = T ![x, z, w] + T ![y, z, w] := fun x y z w ↦ by
    have h := T.map_update_add ![x, z, w] 0 x y
    have h0 : Function.update ![x, z, w] 0 (x + y) = ![x + y, z, w] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, z, w] 0 x = ![x, z, w] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, z, w] 0 y = ![y, z, w] := by ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  have hs1 : ∀ x y z w : E, T ![x, y + z, w] = T ![x, y, w] + T ![x, z, w] := fun x y z w ↦ by
    have h := T.map_update_add ![x, y, w] 1 y z
    have h0 : Function.update ![x, y, w] 1 (y + z) = ![x, y + z, w] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, w] 1 y = ![x, y, w] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y, w] 1 z = ![x, z, w] := by ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  have hs2 : ∀ x y z w : E, T ![x, y, z + w] = T ![x, y, z] + T ![x, y, w] := fun x y z w ↦ by
    have h := T.map_update_add ![x, y, z] 2 z w
    have h0 : Function.update ![x, y, z] 2 (z + w) = ![x, y, z + w] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, z] 2 z = ![x, y, z] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y, z] 2 w = ![x, y, w] := by ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  have hexp : T (fun _ ↦ a + b) - T (fun _ ↦ a) =
      T ![a, a, b] + T ![a, b, a] + T ![a, b, b] + T ![b, a, a] +
        T ![b, a, b] + T ![b, b, a] + T ![b, b, b] := by
    rw [hvec (a + b), hvec a, hs0, hs1, hs1, hs2, hs2, hs2, hs2]
    ring
  have hbd : ∀ x y z : E, |T ![x, y, z]| ≤ M * (‖x‖ * ‖y‖ * ‖z‖) := fun x y z ↦ by
    calc |T ![x, y, z]| = ‖T ![x, y, z]‖ := rfl
      _ ≤ ‖T‖ * ∏ i : Fin 3, ‖![x, y, z] i‖ := T.le_opNorm _
      _ = ‖T‖ * (‖x‖ * ‖y‖ * ‖z‖) := by simp [Fin.prod_univ_three, mul_assoc]
      _ ≤ M * (‖x‖ * ‖y‖ * ‖z‖) := mul_le_mul_of_nonneg_right hT (by positivity)
  rw [hexp]
  have h1 := hbd a a b
  have h2 := hbd a b a
  have h3 := hbd a b b
  have h4 := hbd b a a
  have h5 := hbd b a b
  have h6 := hbd b b a
  have h7 := hbd b b b
  have htri : |T ![a, a, b] + T ![a, b, a] + T ![a, b, b] + T ![b, a, a] +
      T ![b, a, b] + T ![b, b, a] + T ![b, b, b]| ≤
      |T ![a, a, b]| + |T ![a, b, a]| + |T ![a, b, b]| + |T ![b, a, a]| +
      |T ![b, a, b]| + |T ![b, b, a]| + |T ![b, b, b]| := by
    linarith [abs_add_le (T ![a, a, b] + T ![a, b, a] + T ![a, b, b] + T ![b, a, a] +
      T ![b, a, b] + T ![b, b, a]) (T ![b, b, b]),
      abs_add_le (T ![a, a, b] + T ![a, b, a] + T ![a, b, b] + T ![b, a, a] +
        T ![b, a, b]) (T ![b, b, a]),
      abs_add_le (T ![a, a, b] + T ![a, b, a] + T ![a, b, b] + T ![b, a, a]) (T ![b, a, b]),
      abs_add_le (T ![a, a, b] + T ![a, b, a] + T ![a, b, b]) (T ![b, a, a]),
      abs_add_le (T ![a, a, b] + T ![a, b, a]) (T ![a, b, b]),
      abs_add_le (T ![a, a, b]) (T ![a, b, a])]
  linarith

/-- Two maps continuous on `closure Ω` that agree on `Ω` agree on `closure Ω`. -/
private lemma eq_on_closure_of_eq_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [FirstCountableTopology X] {Ω : Set X} {f g : X → Y}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (heq : ∀ x ∈ Ω, f x = g x) : ∀ x ∈ closure Ω, f x = g x := fun x hx ↦ by
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have hf_l : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (f x)) :=
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩)
  have hg_l : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩)
  exact tendsto_nhds_unique hf_l (hg_l.congr fun k ↦ (heq (seq k) (hseq k)).symm)

/-- Symmetry and PSD of a continuous Hessian extension on `closure Ω`. -/
private lemma symm_and_psd_on_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D2 : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hΩ_open : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hD2_c : ContinuousOn D2 (closure Ω)) (hD2_eq : ∀ x ∈ Ω, D2 x = fderiv ℝ (fderiv ℝ u) x)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Ω) :
    (∀ a b, D2 x a b = D2 x b a) ∧
    (ConvexOn ℝ Ω u → ∀ a, 0 ≤ D2 x a a) := by
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have hD2_l : Tendsto (fun k ↦ D2 (seq k)) atTop (𝓝 (D2 x)) :=
    (hD2_c x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩)
  have heval : ∀ a b, Tendsto (fun k ↦ D2 (seq k) a b) atTop (𝓝 (D2 x a b)) := fun a b ↦ by
    have h1 := ((ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) a).continuous.tendsto (D2 x)).comp hD2_l
    exact ((ContinuousLinearMap.apply ℝ ℝ b).continuous.tendsto (D2 x a)).comp h1
  refine ⟨fun a b ↦ ?_, fun hu_conv a ↦ ?_⟩
  · refine tendsto_nhds_unique (heval a b) ((heval b a).congr fun k ↦ ?_)
    rw [hD2_eq (seq k) (hseq k)]
    exact ((hu_cd.contDiffAt (hΩ_open.mem_nhds (hseq k))).isSymmSndFDerivAt
      (by norm_num)).eq b a
  · refine ge_of_tendsto (heval a a) (Eventually.of_forall fun k ↦ ?_)
    rw [hD2_eq (seq k) (hseq k), ← dotProduct_mongeAmpereHessian_mulVec]
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd (hseq k)
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 (WithLp.ofLp a)

/-- Convexity nonnegativity `0 ≤ u y - u 0 - D1u 0 y` on `closure Ω` via second-order Taylor. -/
private lemma cns_v_nonneg {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closure Ω) :
    0 ≤ u y - u 0 - D1u 0 y := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u z - u 0 - D1u 0 z
  let D1v : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ D1u x - D1u 0
  have hv_cd : ContDiffOn ℝ 2 v Ω :=
    (hu_cd.sub contDiffOn_const).sub (D1u 0).contDiff.contDiffOn
  have hD1v_eq : ∀ x ∈ Ω, D1v x = fderiv ℝ v x := fun x hx ↦ by
    have h1 := ((hu_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt v (fderiv ℝ u x - 0 - D1u 0) x :=
      (h1.fun_sub (hasFDerivAt_const (u 0) x)).fun_sub (D1u 0).hasFDerivAt
    rw [h2.fderiv, sub_zero]
    dsimp [D1v]
    rw [hD1u_eq x hx]
  have hD2v_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ v) x := fun x hx ↦ by
    have hev : fderiv ℝ v =ᶠ[𝓝 x] fun z ↦ fderiv ℝ u z - D1u 0 := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz
      rw [← hD1v_eq z hz]; dsimp [D1v]; rw [hD1u_eq z hz]
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
    have hsub : HasFDerivAt (fun z ↦ fderiv ℝ u z - D1u 0)
        (fderiv ℝ (fderiv ℝ u) x - 0) x :=
      ((hu1.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
        (hasFDerivAt_const (D1u 0) x)
    rw [hsub.fderiv, sub_zero, hD2u_eq x hx]
  obtain ⟨θ, hθ, htay⟩ := closure_taylor_two hΩ_open hΩ_conv
    ((hu_cont.sub continuousOn_const).sub (D1u 0).continuous.continuousOn) hv_cd
    (hD1u_c.sub continuousOn_const) hD1v_eq hD2u_c hD2v_eq h0_cl hy
  have hz_cl : (1 - θ) • (0 : EuclideanSpace ℝ (Fin n)) + θ • y ∈ closure Ω :=
    hΩ_conv.closure h0_cl hy (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  change v y = v 0 + D1v 0 (y - 0) +
    (1 / 2) * D2u ((1 - θ) • 0 + θ • y) (y - 0) (y - 0) at htay
  have hv0 : v 0 = 0 := by simp [v]
  have hD1v0 : D1v 0 = 0 := by simp [D1v]
  rw [hv0, hD1v0, zero_apply, sub_zero, zero_add, zero_add] at htay
  change 0 ≤ v y
  rw [htay]
  have hpsd_z := (symm_and_psd_on_closure hΩ_open hu_cd hD2u_c hD2u_eq _ hz_cl).2 hu_conv y
  linarith only [hpsd_z]

/-- Pointwise quadratic upper bound on `v y` along `frontier Ω` from 4th-order Taylor expansion of
`ψ = φ - μ * ρ` and 3rd-order Taylor absorption of the cubic `y₁³` term. -/
private lemma cns_boundary_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {c_ρ M_ρ Mψ ε : ℝ} (hc_ρ : 0 < c_ρ) (hM_ρ_pos : 0 < M_ρ) (hMψ_nn : 0 ≤ Mψ)
    (D2u0 D2ψ0 D2ρ0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (D3ψ0 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (hD2ψ0_norm : ‖D2ψ0‖ ≤ Mψ) (hD3ψ0_norm : ‖D3ψ0‖ ≤ Mψ) (hD2ρ0_norm : ‖D2ρ0‖ ≤ M_ρ)
    (hD2u_symm : ∀ a b, D2u0 a b = D2u0 b a) (hD2u_psd : ∀ a, 0 ≤ D2u0 a a)
    (hD2ψ0_symm : ∀ a b, D2ψ0 a b = D2ψ0 b a) (hD2ρ_symm : ∀ a b, D2ρ0 a b = D2ρ0 b a)
    (hε_eq : ε = D2u0 (EuclideanSpace.single ⟨1, hn⟩ 1) (EuclideanSpace.single ⟨1, hn⟩ 1))
    (hρ₁₁_ge : c_ρ ≤ D2ρ0 (EuclideanSpace.single ⟨1, hn⟩ 1) (EuclideanSpace.single ⟨1, hn⟩ 1))
    (htan : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, by omega⟩ = 0 → D2u0 w w = D2ψ0 w w)
    {y : EuclideanSpace ℝ (Fin n)} {vy : ℝ}
    (hy0_lo_val : (c_ρ / 2) * ‖y‖ ^ 2 ≤ y ⟨0, by omega⟩)
    (hψ_rem4 : |vy - (1 / 2) * D2ψ0 y y - (1 / 6) * D3ψ0 (fun _ ↦ y)| ≤ (Mψ / 24) * ‖y‖ ^ 4)
    (hρ3' : |y ⟨0, by omega⟩ - (1 / 2) * D2ρ0 y y| ≤ (M_ρ / 6) * ‖y‖ ^ 3) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, hn⟩
    let S : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
    let Γ : ℝ := Mψ / (3 * c_ρ)
    let A₀ : ℝ := 3 * Mψ + 11 * Mψ / (3 * c_ρ) + 4 * Γ * M_ρ / c_ρ + 1
    let B₀ : ℝ := 2 * Mψ + 14 * Mψ / (3 * c_ρ) +
      2 * Γ * (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) + Mψ / (3 * c_ρ ^ 2) + 1
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
    let γ : ℝ := D2ψ0 e₀ e₁ + (1 / 3) * D3ψ0 (fun _ ↦ e₁) / D2ρ0 e₁ e₁
    vy ≤ ε * (y i₁) ^ 2 + γ * (y i₀) * (y i₁) +
      (A₀ / 2) * ∑ k ∈ S, (y k) ^ 2 + (B₀ / 2) * (y i₀) ^ 2 := by
  intro i₀ i₁ S Γ A₀ B₀ e₀ e₁ γ
  have hi01 : i₀ ≠ i₁ := by intro h; have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hΓ_nn : 0 ≤ Γ := by positivity
  let ρ₁₁ : ℝ := D2ρ0 e₁ e₁
  have hρ₁₁_pos : 0 < ρ₁₁ := lt_of_lt_of_le hc_ρ hρ₁₁_ge
  let γ₁ : ℝ := D2ψ0 e₀ e₁
  let γ₂ : ℝ := (1 / 3) * D3ψ0 (fun _ ↦ e₁) / ρ₁₁
  have hγ₂_abs : |γ₂| ≤ Γ := by
    have hnum : |D3ψ0 (fun _ ↦ e₁)| ≤ Mψ :=
      calc |D3ψ0 (fun _ ↦ e₁)| = ‖D3ψ0 (fun _ ↦ e₁)‖ := rfl
        _ ≤ ‖D3ψ0‖ * ∏ _i : Fin 3, ‖e₁‖ := D3ψ0.le_opNorm _
        _ = ‖D3ψ0‖ := by simp [he1_norm]
        _ ≤ Mψ := hD3ψ0_norm
    dsimp [γ₂, Γ]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_of_pos hρ₁₁_pos]
    calc (1 / 3) * |D3ψ0 (fun _ ↦ e₁)| / ρ₁₁ ≤ (1 / 3) * Mψ / ρ₁₁ := by gcongr
      _ ≤ (1 / 3) * Mψ / c_ρ := by gcongr
      _ = Mψ / (3 * c_ρ) := by ring
  let y₀ : ℝ := y i₀
  let y₁ : ℝ := y i₁
  let y'' : EuclideanSpace ℝ (Fin n) := y - y₀ • e₀ - y₁ • e₁
  let yτ : EuclideanSpace ℝ (Fin n) := y₁ • e₁ + y''
  let z : EuclideanSpace ℝ (Fin n) := y₀ • e₀ + y''
  have huniv : (Finset.univ : Finset (Fin n)) = insert i₀ (insert i₁ S) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, S, true_iff,
      and_true]; tauto
  have h0nm : i₀ ∉ insert i₁ S := by simp [S, hi01]
  have h1nm : i₁ ∉ S := by simp [S]
  have hy''_coord : ∀ k : Fin n, y'' k = if k = i₀ ∨ k = i₁ then 0 else y k := fun k ↦ by
    dsimp [y'', e₀, e₁]
    by_cases hk0 : k = i₀
    · subst hk0; simp [hi01, y₀]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [hi01.symm, y₁]
      · simp [hk0, hk1]
  have hy''_sq : ‖y''‖ ^ 2 = ∑ k ∈ S, (y k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_insert h0nm, Finset.sum_insert h1nm]
    simp only [Real.norm_eq_abs, sq_abs, hy''_coord i₀, hy''_coord i₁, true_or, or_true,
      ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hk1 : k ≠ i₁ := Finset.ne_of_mem_erase hk
    simp [hy''_coord k, hk0, hk1]
  have hy_decomp_sq : ‖y‖ ^ 2 = y₀ ^ 2 + y₁ ^ 2 + ‖y''‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_insert h0nm, Finset.sum_insert h1nm, hy''_sq]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hz_sq : ‖z‖ ^ 2 = y₀ ^ 2 + ‖y''‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_insert h0nm, Finset.sum_insert h1nm]
    have hz0 : z i₀ = y₀ := by simp [z, y'', e₀, e₁, hi01, hy''_coord i₀]
    have hz1 : z i₁ = 0 := by simp [z, y'', e₀, e₁, hi01.symm, hy''_coord i₁]
    simp only [Real.norm_eq_abs, sq_abs, hz0, hz1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [hy''_sq]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hk1 : k ≠ i₁ := Finset.ne_of_mem_erase hk
    have hzk : z k = y k := by simp [z, e₀, hk0, hy''_coord k, hk1]
    rw [hzk]
  have hy0_nn : 0 ≤ y₀ := le_trans (by positivity) hy0_lo_val
  have hy0_le_norm : y₀ ≤ ‖y‖ := by
    have hsq : y₀ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hy_decomp_sq]; linarith only [sq_nonneg y₁, sq_nonneg ‖y''‖]
    exact le_of_sq_le_sq hsq (norm_nonneg y)
  have hy_norm_le : ‖y‖ ≤ 2 / c_ρ := by
    have hsq : c_ρ * ‖y‖ ^ 2 ≤ 2 * ‖y‖ := by linarith only [hy0_lo_val, hy0_le_norm]
    by_cases hyz : ‖y‖ = 0
    · rw [hyz]; positivity
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hyz)
      rw [le_div_iff₀ hc_ρ]
      exact le_of_mul_le_mul_right (by linarith only [hsq] : ‖y‖ * c_ρ * ‖y‖ ≤ 2 * ‖y‖) hy_pos
  have hy_sq_le : ‖y‖ ^ 2 ≤ (2 / c_ρ) * y₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_ρ]
    linarith only [hy0_lo_val]
  have hy_fourth_le : ‖y‖ ^ 4 ≤ (4 / c_ρ ^ 2) * y₀ ^ 2 :=
    calc ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ ((2 / c_ρ) * y₀) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hy_sq_le 2
      _ = (4 / c_ρ ^ 2) * y₀ ^ 2 := by ring
  have hy1_le_y : |y₁| ≤ ‖y‖ := by
    have hsq : |y₁| ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [sq_abs, hy_decomp_sq]; linarith only [sq_nonneg y₀, sq_nonneg ‖y''‖]
    exact le_of_sq_le_sq hsq (norm_nonneg y)
  have hy1_abs_le : |y₁| ≤ 2 / c_ρ := hy1_le_y.trans hy_norm_le
  have hz_norm_le : ‖z‖ ≤ 2 / c_ρ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hz_sq, hy_decomp_sq]; linarith only [sq_nonneg y₁]
    exact (le_of_sq_le_sq hsq (norm_nonneg y)).trans hy_norm_le
  have hy1sq_z : y₁ ^ 2 * ‖z‖ ≤ (2 / c_ρ) * y₀ ^ 2 + (1 / c_ρ) * ‖y''‖ ^ 2 := by
    have hy1_sq_le : y₁ ^ 2 ≤ (2 / c_ρ) * y₀ := by
      have : y₁ ^ 2 ≤ ‖y‖ ^ 2 := by rw [hy_decomp_sq]; linarith only [sq_nonneg y₀, sq_nonneg ‖y''‖]
      linarith only [this, hy_sq_le]
    have h2 : 2 * y₀ * ‖z‖ ≤ y₀ ^ 2 + ‖z‖ ^ 2 := by nlinarith only [sq_nonneg (y₀ - ‖z‖)]
    calc y₁ ^ 2 * ‖z‖ ≤ (2 / c_ρ) * y₀ * ‖z‖ := mul_le_mul_of_nonneg_right hy1_sq_le (norm_nonneg z)
      _ = (1 / c_ρ) * (2 * y₀ * ‖z‖) := by ring
      _ ≤ (1 / c_ρ) * (y₀ ^ 2 + ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / c_ρ) * (y₀ ^ 2 + (y₀ ^ 2 + ‖y''‖ ^ 2)) := by rw [hz_sq]
      _ = (2 / c_ρ) * y₀ ^ 2 + (1 / c_ρ) * ‖y''‖ ^ 2 := by ring
  -- Term Q: `(1 / 2) * D2ψ0 y y`.
  have hD2ψ_bd : ∀ a b : EuclideanSpace ℝ (Fin n), |D2ψ0 a b| ≤ Mψ * ‖a‖ * ‖b‖ := fun a b ↦
    calc |D2ψ0 a b| = ‖D2ψ0 a b‖ := rfl
      _ ≤ ‖D2ψ0 a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2ψ0‖ * ‖a‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (Mψ * ‖a‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hD2ψ0_norm (norm_nonneg _)) (norm_nonneg _)
      _ = Mψ * ‖a‖ * ‖b‖ := by ring
  have hQ : (1 / 2) * D2ψ0 y y ≤
      ε * y₁ ^ 2 + γ₁ * y₀ * y₁ + (3 / 2) * Mψ * ‖y''‖ ^ 2 + Mψ * y₀ ^ 2 := by
    have hy_eq1 : y = y₀ • e₀ + yτ := by dsimp [yτ, y'']; abel
    have hyτ0 : yτ i₀ = 0 := by dsimp [yτ]; simp [e₁, hi01.symm, hy''_coord i₀]
    have hy''0 : y'' i₀ = 0 := by simp [hy''_coord i₀]
    have h1 : D2ψ0 yτ yτ = D2u0 yτ yτ := (htan yτ hyτ0).symm
    have h2 : D2u0 y'' y'' = D2ψ0 y'' y'' := htan y'' hy''0
    have hpsd_diff : 0 ≤ D2u0 (y₁ • e₁ - y'') (y₁ • e₁ - y'') := hD2u_psd _
    have hexp_minus : D2u0 (y₁ • e₁ - y'') (y₁ • e₁ - y'') =
        ε * y₁ ^ 2 - 2 * y₁ * D2u0 e₁ y'' + D2u0 y'' y'' := by
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hD2u_symm y'' e₁]
      rw [hε_eq]; ring
    have hexp_plus : D2u0 yτ yτ = ε * y₁ ^ 2 + 2 * y₁ * D2u0 e₁ y'' + D2u0 y'' y'' := by
      dsimp [yτ]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        hD2u_symm y'' e₁]
      rw [hε_eq]; ring
    have h''_le : D2u0 y'' y'' ≤ Mψ * ‖y''‖ ^ 2 := by
      rw [h2]
      calc D2ψ0 y'' y'' ≤ |D2ψ0 y'' y''| := le_abs_self _
        _ ≤ Mψ * ‖y''‖ * ‖y''‖ := hD2ψ_bd y'' y''
        _ = Mψ * ‖y''‖ ^ 2 := by ring
    have htau_le : D2u0 yτ yτ ≤ 2 * ε * y₁ ^ 2 + 2 * Mψ * ‖y''‖ ^ 2 := by
      linarith only [hpsd_diff, hexp_minus, hexp_plus, h''_le]
    have hD2_exp : D2ψ0 y y = D2ψ0 yτ yτ + 2 * y₀ * y₁ * γ₁ +
        2 * y₀ * D2ψ0 e₀ y'' + y₀ ^ 2 * D2ψ0 e₀ e₀ := by
      conv_lhs => rw [hy_eq1]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        hD2ψ0_symm yτ e₀]
      dsimp [yτ, γ₁]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hcross : y₀ * D2ψ0 e₀ y'' ≤ (Mψ / 2) * (y₀ ^ 2 + ‖y''‖ ^ 2) := by
      have hbd1 : |D2ψ0 e₀ y''| ≤ Mψ * ‖y''‖ := by simpa [he0_norm] using hD2ψ_bd e₀ y''
      have ham : 2 * y₀ * ‖y''‖ ≤ y₀ ^ 2 + ‖y''‖ ^ 2 := by nlinarith only [sq_nonneg (y₀ - ‖y''‖)]
      calc y₀ * D2ψ0 e₀ y'' ≤ |y₀ * D2ψ0 e₀ y''| := le_abs_self _
        _ = y₀ * |D2ψ0 e₀ y''| := by rw [abs_mul, abs_of_nonneg hy0_nn]
        _ ≤ y₀ * (Mψ * ‖y''‖) := mul_le_mul_of_nonneg_left hbd1 hy0_nn
        _ = (Mψ / 2) * (2 * y₀ * ‖y''‖) := by ring
        _ ≤ (Mψ / 2) * (y₀ ^ 2 + ‖y''‖ ^ 2) := mul_le_mul_of_nonneg_left ham (by positivity)
    have h00 : y₀ ^ 2 * D2ψ0 e₀ e₀ ≤ Mψ * y₀ ^ 2 := by
      have hb : D2ψ0 e₀ e₀ ≤ Mψ :=
        calc D2ψ0 e₀ e₀ ≤ |D2ψ0 e₀ e₀| := le_abs_self _
          _ ≤ Mψ * ‖e₀‖ * ‖e₀‖ := hD2ψ_bd e₀ e₀
          _ = Mψ := by simp [he0_norm]
      have := mul_le_mul_of_nonneg_left hb (sq_nonneg y₀)
      linarith only [this]
    rw [hD2_exp, h1]
    linarith only [htau_le, hcross, h00]
  -- Term C1: cubic remainder `(1/6) (D3ψ0 y - y₁³ D3ψ0 e₁)`.
  have hC1 : (1 / 6) * (D3ψ0 (fun _ ↦ y) - y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)) ≤
      (Mψ / 6) * ((14 / c_ρ) * y₀ ^ 2 + (11 / c_ρ) * ‖y''‖ ^ 2) := by
    have hy_eq2 : y = y₁ • e₁ + z := by dsimp [z, y'']; abel
    have hhom : D3ψ0 (fun _ ↦ y₁ • e₁) = y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁) := by
      have h := D3ψ0.map_smul_univ (fun _ : Fin 3 ↦ y₁) (fun _ : Fin 3 ↦ e₁)
      simpa [Finset.prod_const, smul_eq_mul] using h
    have hsub := trilinear_cubic_sub_bound D3ψ0 hD3ψ0_norm (y₁ • e₁) z
    rw [← hy_eq2, hhom] at hsub
    have ha_norm : ‖y₁ • e₁‖ = |y₁| := by rw [norm_smul, Real.norm_eq_abs, he1_norm, mul_one]
    rw [ha_norm, sq_abs] at hsub
    have ht1 : 3 * y₁ ^ 2 * ‖z‖ ≤ (6 / c_ρ) * y₀ ^ 2 + (3 / c_ρ) * ‖y''‖ ^ 2 :=
      calc 3 * y₁ ^ 2 * ‖z‖ = 3 * (y₁ ^ 2 * ‖z‖) := by ring
        _ ≤ 3 * ((2 / c_ρ) * y₀ ^ 2 + (1 / c_ρ) * ‖y''‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy1sq_z (by norm_num)
        _ = (6 / c_ρ) * y₀ ^ 2 + (3 / c_ρ) * ‖y''‖ ^ 2 := by ring
    have ht2 : 3 * |y₁| * ‖z‖ ^ 2 ≤ (6 / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) := by
      rw [← hz_sq]
      calc 3 * |y₁| * ‖z‖ ^ 2 ≤ 3 * (2 / c_ρ) * ‖z‖ ^ 2 := by gcongr
        _ = (6 / c_ρ) * ‖z‖ ^ 2 := by ring
    have ht3 : ‖z‖ ^ 3 ≤ (2 / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) := by
      rw [← hz_sq]
      calc ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 := by ring
        _ ≤ (2 / c_ρ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hz_norm_le (sq_nonneg _)
    have hsum : 3 * y₁ ^ 2 * ‖z‖ + 3 * |y₁| * ‖z‖ ^ 2 + ‖z‖ ^ 3 ≤
        (14 / c_ρ) * y₀ ^ 2 + (11 / c_ρ) * ‖y''‖ ^ 2 := by
      calc 3 * y₁ ^ 2 * ‖z‖ + 3 * |y₁| * ‖z‖ ^ 2 + ‖z‖ ^ 3
          ≤ ((6 / c_ρ) * y₀ ^ 2 + (3 / c_ρ) * ‖y''‖ ^ 2) +
              (6 / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) + (2 / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) := by
            linarith only [ht1, ht2, ht3]
        _ = (14 / c_ρ) * y₀ ^ 2 + (11 / c_ρ) * ‖y''‖ ^ 2 := by ring
    have hle : D3ψ0 (fun _ ↦ y) - y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁) ≤
        Mψ * ((14 / c_ρ) * y₀ ^ 2 + (11 / c_ρ) * ‖y''‖ ^ 2) :=
      calc D3ψ0 (fun _ ↦ y) - y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)
          ≤ |D3ψ0 (fun _ ↦ y) - y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)| := le_abs_self _
        _ ≤ Mψ * (3 * y₁ ^ 2 * ‖z‖ + 3 * |y₁| * ‖z‖ ^ 2 + ‖z‖ ^ 3) := hsub
        _ ≤ Mψ * ((14 / c_ρ) * y₀ ^ 2 + (11 / c_ρ) * ‖y''‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum hMψ_nn
    linarith only [hle]
  -- Term C2: pure `y₁³` term absorbed via `ρ`'s 3rd-order Taylor expansion into `γ₂ * y₀ * y₁`.
  have hC2 : (1 / 6) * (y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)) ≤ γ₂ * y₀ * y₁ +
      Γ * ((2 * M_ρ / c_ρ) * ‖y''‖ ^ 2 +
        (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2) := by
    have hid : (1 / 6) * (y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)) =
        γ₂ * y₀ * y₁ - γ₂ * (y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3) := by
      dsimp [γ₂]; field_simp [hρ₁₁_pos.ne']; ring
    have hy_eq2 : y = y₁ • e₁ + z := by dsimp [z, y'']; abel
    have hD2ρ_exp : D2ρ0 y y = ρ₁₁ * y₁ ^ 2 + 2 * y₁ * D2ρ0 e₁ z + D2ρ0 z z := by
      conv_lhs => rw [hy_eq2]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        hD2ρ_symm z e₁]
      dsimp [ρ₁₁]; ring
    have hD2ρ_bd : ∀ a b : EuclideanSpace ℝ (Fin n), |D2ρ0 a b| ≤ M_ρ * ‖a‖ * ‖b‖ := fun a b ↦
      calc |D2ρ0 a b| = ‖D2ρ0 a b‖ := rfl
        _ ≤ ‖D2ρ0 a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D2ρ0‖ * ‖a‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_ρ * ‖a‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hD2ρ0_norm (norm_nonneg _)) (norm_nonneg _)
        _ = M_ρ * ‖a‖ * ‖b‖ := by ring
    have hdiff0 : |y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 2| ≤
        M_ρ * |y₁| * ‖z‖ + (M_ρ / 2) * ‖z‖ ^ 2 + (M_ρ / 6) * ‖y‖ ^ 3 := by
      have hrew : y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 2 =
          (y₀ - (1 / 2) * D2ρ0 y y) + (y₁ * D2ρ0 e₁ z + (1 / 2) * D2ρ0 z z) := by
        rw [hD2ρ_exp]; ring
      rw [hrew]
      have ha1 : |y₁ * D2ρ0 e₁ z| ≤ M_ρ * |y₁| * ‖z‖ := by
        rw [abs_mul]
        calc |y₁| * |D2ρ0 e₁ z| ≤ |y₁| * (M_ρ * ‖e₁‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (hD2ρ_bd e₁ z) (abs_nonneg _)
          _ = M_ρ * |y₁| * ‖z‖ := by rw [he1_norm]; ring
      have ha2 : |(1 / 2) * D2ρ0 z z| ≤ (M_ρ / 2) * ‖z‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2) * |D2ρ0 z z| ≤ (1 / 2) * (M_ρ * ‖z‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (hD2ρ_bd z z) (by positivity)
          _ = (M_ρ / 2) * ‖z‖ ^ 2 := by ring
      calc |(y₀ - (1 / 2) * D2ρ0 y y) + (y₁ * D2ρ0 e₁ z + (1 / 2) * D2ρ0 z z)|
          ≤ |y₀ - (1 / 2) * D2ρ0 y y| + |y₁ * D2ρ0 e₁ z + (1 / 2) * D2ρ0 z z| :=
            abs_add_le _ _
        _ ≤ |y₀ - (1 / 2) * D2ρ0 y y| + (|y₁ * D2ρ0 e₁ z| + |(1 / 2) * D2ρ0 z z|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ ≤ (M_ρ / 6) * ‖y‖ ^ 3 + (M_ρ * |y₁| * ‖z‖ + (M_ρ / 2) * ‖z‖ ^ 2) :=
            add_le_add hρ3' (add_le_add ha1 ha2)
        _ = M_ρ * |y₁| * ‖z‖ + (M_ρ / 2) * ‖z‖ ^ 2 + (M_ρ / 6) * ‖y‖ ^ 3 := by ring
    have hdiff1 : |y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3| ≤
        (2 * M_ρ / c_ρ) * ‖y''‖ ^ 2 + (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2 := by
      have hfac : y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3 = y₁ * (y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 2) := by
        ring
      rw [hfac, abs_mul]
      have hm1 : |y₁| * (M_ρ * |y₁| * ‖z‖) = M_ρ * (y₁ ^ 2 * ‖z‖) := by
        rw [show |y₁| * (M_ρ * |y₁| * ‖z‖) = M_ρ * (|y₁| ^ 2 * ‖z‖) by ring, sq_abs]
      have hb1 : M_ρ * (y₁ ^ 2 * ‖z‖) ≤ M_ρ * ((2 / c_ρ) * y₀ ^ 2 + (1 / c_ρ) * ‖y''‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hy1sq_z hM_ρ_pos.le
      have hb2 : |y₁| * ((M_ρ / 2) * ‖z‖ ^ 2) ≤ (M_ρ / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) := by
        rw [← hz_sq]
        calc |y₁| * ((M_ρ / 2) * ‖z‖ ^ 2) ≤ (2 / c_ρ) * ((M_ρ / 2) * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hy1_abs_le (by positivity)
          _ = (M_ρ / c_ρ) * ‖z‖ ^ 2 := by ring
      have hb3 : |y₁| * ((M_ρ / 6) * ‖y‖ ^ 3) ≤ (2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2 :=
        calc |y₁| * ((M_ρ / 6) * ‖y‖ ^ 3) ≤ ‖y‖ * ((M_ρ / 6) * ‖y‖ ^ 3) :=
              mul_le_mul_of_nonneg_right hy1_le_y (by positivity)
          _ = (M_ρ / 6) * ‖y‖ ^ 4 := by ring
          _ ≤ (M_ρ / 6) * ((4 / c_ρ ^ 2) * y₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hy_fourth_le (by positivity)
          _ = (2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2 := by ring
      calc |y₁| * |y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 2|
          ≤ |y₁| * (M_ρ * |y₁| * ‖z‖ + (M_ρ / 2) * ‖z‖ ^ 2 + (M_ρ / 6) * ‖y‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hdiff0 (abs_nonneg _)
        _ = |y₁| * (M_ρ * |y₁| * ‖z‖) + |y₁| * ((M_ρ / 2) * ‖z‖ ^ 2) +
            |y₁| * ((M_ρ / 6) * ‖y‖ ^ 3) := by ring
        _ ≤ M_ρ * ((2 / c_ρ) * y₀ ^ 2 + (1 / c_ρ) * ‖y''‖ ^ 2) +
            (M_ρ / c_ρ) * (y₀ ^ 2 + ‖y''‖ ^ 2) + (2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2 := by
            linarith only [hm1, hb1, hb2, hb3]
        _ = (2 * M_ρ / c_ρ) * ‖y''‖ ^ 2 +
            (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2 := by ring
    rw [hid]
    have hneg : -γ₂ * (y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3) ≤
        |γ₂| * |y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3| :=
      calc -γ₂ * (y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3)
          ≤ |-γ₂ * (y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3)| := le_abs_self _
        _ = |γ₂| * |y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3| := by rw [abs_mul, abs_neg]
    have hmul : |γ₂| * |y₁ * y₀ - (1 / 2) * ρ₁₁ * y₁ ^ 3| ≤
        Γ * ((2 * M_ρ / c_ρ) * ‖y''‖ ^ 2 +
          (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2) :=
      mul_le_mul hγ₂_abs hdiff1 (abs_nonneg _) hΓ_nn
    linarith only [hneg, hmul]
  -- Combine Q + C1 + C2 + R4.
  have hR4 : (Mψ / 24) * ‖y‖ ^ 4 ≤ (Mψ / (6 * c_ρ ^ 2)) * y₀ ^ 2 :=
    calc (Mψ / 24) * ‖y‖ ^ 4 ≤ (Mψ / 24) * ((4 / c_ρ ^ 2) * y₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hy_fourth_le (by positivity)
      _ = (Mψ / (6 * c_ρ ^ 2)) * y₀ ^ 2 := by ring
  have hv_split : vy ≤ (1 / 2) * D2ψ0 y y + (1 / 6) * D3ψ0 (fun _ ↦ y) + (Mψ / 24) * ‖y‖ ^ 4 := by
    linarith only [(abs_le.1 hψ_rem4).2]
  have hsum_coeff : (3 / 2) * Mψ * ‖y''‖ ^ 2 + (Mψ / 6) * ((11 / c_ρ) * ‖y''‖ ^ 2) +
      Γ * ((2 * M_ρ / c_ρ) * ‖y''‖ ^ 2) ≤ (A₀ / 2) * ‖y''‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y''‖ ^ 2 := by positivity
    calc (3 / 2) * Mψ * ‖y''‖ ^ 2 + (Mψ / 6) * ((11 / c_ρ) * ‖y''‖ ^ 2) +
          Γ * ((2 * M_ρ / c_ρ) * ‖y''‖ ^ 2)
        = ((3 / 2) * Mψ + (Mψ / 6) * (11 / c_ρ) + Γ * (2 * M_ρ / c_ρ)) * ‖y''‖ ^ 2 := by ring
      _ ≤ (A₀ / 2) * ‖y''‖ ^ 2 := by
          have : (A₀ / 2) * ‖y''‖ ^ 2 -
              ((3 / 2) * Mψ + (Mψ / 6) * (11 / c_ρ) + Γ * (2 * M_ρ / c_ρ)) * ‖y''‖ ^ 2 =
              (1 / 2) * ‖y''‖ ^ 2 := by dsimp [A₀]; ring
          linarith only [this, hnn]
  have hsum_y0 : Mψ * y₀ ^ 2 + (Mψ / 6) * ((14 / c_ρ) * y₀ ^ 2) +
      Γ * ((3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2) +
      (Mψ / (6 * c_ρ ^ 2)) * y₀ ^ 2 ≤ (B₀ / 2) * y₀ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * y₀ ^ 2 := by positivity
    have hd : (B₀ / 2) * y₀ ^ 2 -
        (Mψ * y₀ ^ 2 + (Mψ / 6) * ((14 / c_ρ) * y₀ ^ 2) +
          Γ * ((3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) * y₀ ^ 2) +
          (Mψ / (6 * c_ρ ^ 2)) * y₀ ^ 2) = (1 / 2) * y₀ ^ 2 := by
      dsimp [B₀]; ring
    linarith only [hd, hnn]
  rw [← hy''_sq]
  change vy ≤ ε * y₁ ^ 2 + γ * y₀ * y₁ + (A₀ / 2) * ‖y''‖ ^ 2 + (B₀ / 2) * y₀ ^ 2
  have hγ_split : γ * y₀ * y₁ = γ₁ * y₀ * y₁ + γ₂ * y₀ * y₁ := by dsimp [γ, γ₁, γ₂, ρ₁₁]; ring
  have hcub : (1 / 6) * D3ψ0 (fun _ ↦ y) =
      (1 / 6) * (D3ψ0 (fun _ ↦ y) - y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)) +
      (1 / 6) * (y₁ ^ 3 * D3ψ0 (fun _ ↦ e₁)) := by ring
  linarith only [hv_split, hQ, hC1, hC2, hR4, hsum_coeff, hsum_y0, hγ_split, hcub]

/-- CNS quadratic barrier comparison contradiction when `ε < c_star`. -/
private lemma cns_barrier_contradiction {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D1u0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {M_ρ c_g A₀ B₀ ε γ : ℝ}
    (hM_ρ_pos : 0 < M_ρ) (hc_g : 0 < c_g) (hA₀_pos : 0 < A₀) (hB₀_pos : 0 < B₀) (hε_nn : 0 ≤ ε)
    (hε_lt : ε < c_g / (4 * (B₀ + M_ρ) * (A₀ + M_ρ) ^ (n - 2)))
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd2 : ContDiffOn ℝ 2 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω)
    (hgrad0 : ∀ v, fderiv ℝ ρ 0 v = -v ⟨0, by omega⟩)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet_ge : ∀ x ∈ Ω, c_g ≤ mongeAmpereDet u x)
    (hy0_le : ∀ y ∈ frontier Ω, y ⟨0, by omega⟩ ≤ (M_ρ / 2) * ‖y‖ ^ 2)
    (hv_nonneg : ∀ y ∈ closure Ω, 0 ≤ u y - u 0 - D1u0 y)
    (hv_fr_le : ∀ y ∈ frontier Ω,
      u y - u 0 - D1u0 y ≤ ε * (y ⟨1, hn⟩) ^ 2 + γ * (y ⟨0, by omega⟩) * (y ⟨1, hn⟩) +
        (A₀ / 2) * ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, hn⟩, (y k) ^ 2 +
        (B₀ / 2) * (y ⟨0, by omega⟩) ^ 2) : False := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let S : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
  let Amax : ℝ := A₀ + M_ρ
  let Bmax : ℝ := B₀ + M_ρ
  have hAmax_pos : 0 < Amax := by positivity
  have hBmax_pos : 0 < Bmax := by positivity
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - u 0 - D1u0 y
  let β : ℝ := min 1 (c_g / (4 * M_ρ * Bmax * Amax ^ (n - 2)))
  have hβ_pos : 0 < β := lt_min zero_lt_one (by positivity)
  have hβ_le1 : β ≤ 1 := min_le_left _ _
  let B₁ : ℝ := B₀ + β * M_ρ
  let C₁ : ℝ := 2 * ε + β * M_ρ
  let A₁ : ℝ := A₀ + β * M_ρ
  have hB₁_pos : 0 < B₁ := by positivity
  have hA₁_pos : 0 < A₁ := by positivity
  have hB₁_le : B₁ ≤ Bmax := by dsimp [B₁, Bmax]; nlinarith only [hβ_le1, hM_ρ_pos]
  have hA₁_le : A₁ ≤ Amax := by dsimp [A₁, Amax]; nlinarith only [hβ_le1, hM_ρ_pos]
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    -β * y i₀ + (1 / 2) * (B₁ * (y i₀) ^ 2 + 2 * γ * y i₀ * y i₁ + C₁ * (y i₁) ^ 2 +
      A₁ * ∑ k ∈ S, (y k) ^ 2)
  obtain ⟨hw_cd, hw_det⟩ := mongeAmpereDet_cns_quadratic hn β B₁ C₁ γ A₁
  have hvw_bdry : ∀ y ∈ frontier Ω, v y ≤ w y := fun y hy ↦ by
    have h1 := hv_fr_le y hy
    have h2 := hy0_le y hy
    have hsum_sq : ‖y‖ ^ 2 = (y i₀) ^ 2 + (y i₁) ^ 2 + ∑ k ∈ S, (y k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have huniv : (Finset.univ : Finset (Fin n)) = insert i₀ (insert i₁ S) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, S, true_iff,
          and_true]; tauto
      rw [huniv, Finset.sum_insert (by simp [S, hi01]), Finset.sum_insert (by simp [S])]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hβ_add : 0 ≤ β * ((M_ρ / 2) * ((y i₀) ^ 2 + (y i₁) ^ 2 + ∑ k ∈ S, (y k) ^ 2) - y i₀) := by
      rw [← hsum_sq]; exact mul_nonneg hβ_pos.le (sub_nonneg.2 h2)
    have hdiff : w y - (ε * (y i₁) ^ 2 + γ * (y i₀) * (y i₁) +
        (A₀ / 2) * ∑ k ∈ S, (y k) ^ 2 + (B₀ / 2) * (y i₀) ^ 2) =
        β * ((M_ρ / 2) * ((y i₀) ^ 2 + (y i₁) ^ 2 + ∑ k ∈ S, (y k) ^ 2) - y i₀) := by
      dsimp [w, B₁, C₁, A₁]; ring
    linarith only [h1, hβ_add, hdiff]
  have hdet_lt : ∀ x ∈ Ω, mongeAmpereDet w x < mongeAmpereDet v x := fun x hx ↦ by
    have hv_det : mongeAmpereDet v x = mongeAmpereDet u x := by
      rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
      congr 1; ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
      have hev : fderiv ℝ v =ᶠ[𝓝 x] fun z ↦ fderiv ℝ u z - D1u0 := by
        filter_upwards [hΩ_open.mem_nhds hx] with z hz
        have h1 := ((hu_cd.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt
          two_ne_zero).hasFDerivAt
        have h2 : HasFDerivAt v (fderiv ℝ u z - 0 - D1u0) z :=
          (h1.fun_sub (hasFDerivAt_const (u 0) z)).fun_sub D1u0.hasFDerivAt
        rw [h2.fderiv, sub_zero]
      rw [hev.fderiv_eq (𝕜 := ℝ)]
      have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
      have hsub : HasFDerivAt (fun z ↦ fderiv ℝ u z - D1u0) (fderiv ℝ (fderiv ℝ u) x - 0) x :=
        ((hu1.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
          (hasFDerivAt_const D1u0 x)
      rw [hsub.fderiv, sub_zero]
    rw [hw_det x, hv_det]
    have hβM : β * M_ρ ≤ c_g / (4 * Bmax * Amax ^ (n - 2)) := by
      have hle : β ≤ c_g / (4 * M_ρ * Bmax * Amax ^ (n - 2)) := min_le_right _ _
      calc β * M_ρ ≤ (c_g / (4 * M_ρ * Bmax * Amax ^ (n - 2))) * M_ρ :=
            mul_le_mul_of_nonneg_right hle hM_ρ_pos.le
        _ = c_g / (4 * Bmax * Amax ^ (n - 2)) := by field_simp [hM_ρ_pos.ne']
    have hC₁_lt : C₁ < (3 / 4) * c_g / (Bmax * Amax ^ (n - 2)) := by
      have hd : Bmax * Amax ^ (n - 2) ≠ 0 := by positivity
      calc C₁ = 2 * ε + β * M_ρ := rfl
        _ < 2 * (c_g / (4 * Bmax * Amax ^ (n - 2))) +
              c_g / (4 * Bmax * Amax ^ (n - 2)) := by linarith only [hε_lt, hβM]
        _ = (3 / 4) * c_g / (Bmax * Amax ^ (n - 2)) := by
            field_simp [hd]; ring
    have hpow_le : A₁ ^ (n - 2) ≤ Amax ^ (n - 2) := pow_le_pow_left₀ hA₁_pos.le hA₁_le (n - 2)
    have hdet_bound : (B₁ * C₁ - γ ^ 2) * A₁ ^ (n - 2) ≤ Bmax * C₁ * Amax ^ (n - 2) := by
      have h1 : B₁ * C₁ - γ ^ 2 ≤ B₁ * C₁ := by linarith only [sq_nonneg γ]
      have hC₁_nn : 0 ≤ C₁ := by positivity
      calc (B₁ * C₁ - γ ^ 2) * A₁ ^ (n - 2)
          ≤ (B₁ * C₁) * A₁ ^ (n - 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (Bmax * C₁) * Amax ^ (n - 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hB₁_le hC₁_nn) hpow_le (by positivity)
              (by positivity)
    have hdenom_pos : 0 < Bmax * Amax ^ (n - 2) := by positivity
    have hprod_lt : Bmax * C₁ * Amax ^ (n - 2) < (3 / 4) * c_g :=
      calc Bmax * C₁ * Amax ^ (n - 2) = C₁ * (Bmax * Amax ^ (n - 2)) := by ring
        _ < ((3 / 4) * c_g / (Bmax * Amax ^ (n - 2))) * (Bmax * Amax ^ (n - 2)) :=
            mul_lt_mul_of_pos_right hC₁_lt hdenom_pos
        _ = (3 / 4) * c_g := div_mul_cancel₀ _ hdenom_pos.ne'
    have hcg := hdet_ge x hx
    linarith only [hdet_bound, hprod_lt, hcg, hc_g]
  have hv_conv : ConvexOn ℝ Ω v := by
    refine ⟨hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hu_in := hu_conv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hu_in
    dsimp [v]
    simp only [map_add, map_smul, smul_eq_mul]
    have hlin : a * u 0 + b * u 0 = u 0 := by
      calc a * u 0 + b * u 0 = (a + b) * u 0 := by ring
        _ = u 0 := by rw [hab, one_mul]
    linarith only [hu_in, hlin]
  have hv_le_w : ∀ y ∈ closure Ω, v y ≤ w y :=
    mongeAmpere_comparison_strict hΩ_open hΩ_bdd
      ((hu_cont.sub continuousOn_const).sub D1u0.continuous.continuousOn)
      hw_cd.continuous.continuousOn
      ((hu_cd.sub contDiffOn_const).sub D1u0.contDiff.contDiffOn)
      hw_cd.contDiffOn hv_conv hvw_bdry hdet_lt
  obtain ⟨δ, hδ_pos, hray⟩ :=
    normalized_inner_ray_mem hn0 hW_open hW_cl hρ_cd2 hΩ_eq hfr_ρ h0_fr hgrad0
  let t : ℝ := min (δ / 2) (β / B₁)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_ray : t • e₀ ∈ Ω := hray t ⟨ht_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hv_ge0 : 0 ≤ v (t • e₀) := hv_nonneg _ (subset_closure ht_ray)
  have hv_le_wt : v (t • e₀) ≤ w (t • e₀) := hv_le_w _ (subset_closure ht_ray)
  have hwt : w (t • e₀) = -β * t + (1 / 2) * B₁ * t ^ 2 := by
    have h0 : e₀ i₀ = 1 := by simp [e₀]
    have h1 : e₀ i₁ = 0 := by simp [e₀, hi01.symm]
    have hS : ∑ k ∈ S, (t * e₀ k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [e₀, hk0]
    dsimp [w]
    rw [h0, h1, hS]
    ring
  have ht_le : t ≤ β / B₁ := min_le_right _ _
  have hBt : B₁ * t ≤ β := by rwa [le_div_iff₀' hB₁_pos] at ht_le
  have hwt_neg : w (t • e₀) < 0 := by
    rw [hwt]
    have h1 : B₁ * t ^ 2 ≤ β * t := by
      calc B₁ * t ^ 2 = (B₁ * t) * t := by ring
        _ ≤ β * t := mul_le_mul_of_nonneg_right hBt ht_pos.le
    have h2 : 0 < β * t := mul_pos hβ_pos ht_pos
    linarith only [h1, h2]
  linarith only [hv_ge0, hv_le_wt, hwt_neg]

/-- **Caffarelli–Nirenberg–Spruck (1984) positive tangential lower bound**: in dimension `n ≥ 2`,
at a normalized boundary point `0 ∈ frontier Ω` of a uniformly convex `C⁴` domain, every classical
convex `C²` solution `u` of `det D²u ≥ c_g > 0` with `u = φ` on `frontier Ω` and `‖D1u 0‖ ≤ M₁`
satisfies a uniform positive tangential lower bound `c_* ≤ D2u 0 e₁ e₁`, where `c_* > 0` depends
only on `(n, c_ρ, M_ρ, c_g, M₁, Mφ)`. -/
theorem exists_mongeAmpere_boundary_tangential_lower
    {n : ℕ} (hn : 2 ≤ n) {c_ρ M_ρ c_g M₁ Mφ : ℝ}
    (hc_ρ : 0 < c_ρ) (hM_ρ : c_ρ ≤ M_ρ) (hc_g : 0 < c_g) (hM₁ : 0 ≤ M₁) (hMφ : 0 ≤ Mφ) :
    ∃ c_star > 0, ∀ {Ω W : Set (EuclideanSpace ℝ (Fin n))}
      {ρ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
      {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
      {D2u : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
      IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      IsOpen W → closure Ω ⊆ W → ContDiffOn ℝ 4 ρ W →
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) →
      (∀ x ∈ frontier Ω, ρ x = 0) →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω →
      (∀ v, fderiv ℝ ρ 0 v = -v ⟨0, by omega⟩) →
      (∀ x ∈ closure Ω, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v) →
      (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
      ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
      ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
      ‖D1u 0‖ ≤ M₁ →
      (∀ x ∈ Ω, c_g ≤ mongeAmpereDet u x) →
      ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
      (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
      EqOn u φ (frontier Ω) →
      c_star ≤ D2u 0 (EuclideanSpace.single ⟨1, hn⟩ 1) (EuclideanSpace.single ⟨1, hn⟩ 1) := by
  have hn0 : 0 < n := by omega
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le hc_ρ hM_ρ
  let i₀ : Fin n := ⟨0, hn0⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  let Mψ : ℝ := Mφ + (M₁ + Mφ) * M_ρ
  have hMψ_nn : 0 ≤ Mψ := by positivity
  let Γ : ℝ := Mψ / (3 * c_ρ)
  let A₀ : ℝ := 3 * Mψ + 11 * Mψ / (3 * c_ρ) + 4 * Γ * M_ρ / c_ρ + 1
  let B₀ : ℝ := 2 * Mψ + 14 * Mψ / (3 * c_ρ) +
    2 * Γ * (3 * M_ρ / c_ρ + 2 * M_ρ / (3 * c_ρ ^ 2)) + Mψ / (3 * c_ρ ^ 2) + 1
  have hA₀_pos : 0 < A₀ := by positivity
  have hB₀_pos : 0 < B₀ := by positivity
  let c_star : ℝ := c_g / (4 * (B₀ + M_ρ) * (A₀ + M_ρ) ^ (n - 2))
  refine ⟨c_star, by positivity, ?_⟩
  intro Ω W ρ u φ D1u D2u hΩ_open hΩ_bdd hΩ_conv hW_open hW_cl hρ_cd hΩ_eq hfr_ρ h0_fr
    hgrad0 hρ_lo hρ_bdd hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u0 hdet_ge
    hφ_cont hφ_cd hφ_bdd hbdry
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω := frontier_subset_closure h0_fr
  have hρ_cd2 : ContDiffOn ℝ 2 ρ W := hρ_cd.of_le (by norm_num)
  have hφ_cd2 : ContDiffOn ℝ 2 φ Ω := hφ_cd.of_le (by norm_num)
  obtain ⟨D1φ, D2φ, D3φ, hD1φ_c, hD1φ_eq, hD1φ_bdd, hD2φ_c, hD2φ_eq, hD2φ_bdd,
    _, _, hD3φ_bdd, _, hφ_tay4⟩ :=
    exists_closure_taylor_four_of_contDiffOn hΩ_open hΩ_conv hφ_cont hφ_cd hφ_bdd
  obtain ⟨D1ρ, D2ρ, D3ρ, hD1ρ_c, hD1ρ_eq, _, hD2ρ_c, hD2ρ_eq, hD2ρ_bdd,
    _, _, hD3ρ_bdd, hρ_tay3, hρ_tay4⟩ :=
    exists_closure_taylor_four_of_contDiffOn hΩ_open hΩ_conv
      (hρ_cd.continuousOn.mono hW_cl) (hρ_cd.mono (subset_closure.trans hW_cl)) hρ_bdd
  have hρ_d1_c : ContinuousOn (fderiv ℝ ρ) (closure Ω) :=
    (hρ_cd2.fderiv_of_isOpen (m := 1) hW_open le_rfl).continuousOn.mono hW_cl
  have hρ_d2_c : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) (closure Ω) :=
    ((hρ_cd2.fderiv_of_isOpen (m := 1) hW_open le_rfl).fderiv_of_isOpen
      (m := 0) hW_open (by norm_num)).continuousOn.mono hW_cl
  have hD1ρ_cl : ∀ x ∈ closure Ω, D1ρ x = fderiv ℝ ρ x :=
    eq_on_closure_of_eq_on hD1ρ_c hρ_d1_c hD1ρ_eq
  have hD2ρ_cl : ∀ x ∈ closure Ω, D2ρ x = fderiv ℝ (fderiv ℝ ρ) x :=
    eq_on_closure_of_eq_on hD2ρ_c hρ_d2_c hD2ρ_eq
  have hρ_hi : ∀ x ∈ closure Ω, ∀ w, fderiv ℝ (fderiv ℝ ρ) x w w ≤ M_ρ * ‖w‖ ^ 2 := fun x hx w ↦ by
    rw [← hD2ρ_cl x hx]
    calc D2ρ x w w ≤ |D2ρ x w w| := le_abs_self _
      _ = ‖D2ρ x w w‖ := rfl
      _ ≤ ‖D2ρ x w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2ρ x‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖D2ρ x‖ * ‖w‖ ^ 2 := by ring
      _ ≤ M_ρ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (hD2ρ_bdd x hx) (sq_nonneg _)
  have hy0_ge : ∀ y ∈ closure Ω, (c_ρ / 2) * ‖y‖ ^ 2 ≤ y i₀ :=
    normalized_closure_y0_ge hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2 hΩ_eq hfr_ρ h0_fr hgrad0
      hρ_lo
  have hy0_le : ∀ y ∈ frontier Ω, y i₀ ≤ (M_ρ / 2) * ‖y‖ ^ 2 :=
    normalized_frontier_y0_le hn0 hΩ_open hΩ_conv hW_open hW_cl hρ_cd2 hfr_ρ h0_fr hgrad0 hρ_hi
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  let μ : ℝ := D1u 0 e₀ - D1φ 0 e₀
  have hμ_abs : |μ| ≤ M₁ + Mφ := by
    have h1 : |D1u 0 e₀| ≤ M₁ :=
      calc |D1u 0 e₀| = ‖D1u 0 e₀‖ := rfl
        _ ≤ ‖D1u 0‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖D1u 0‖ := by rw [he0_norm, mul_one]
        _ ≤ M₁ := hD1u0
    have h2 : |D1φ 0 e₀| ≤ Mφ :=
      calc |D1φ 0 e₀| = ‖D1φ 0 e₀‖ := rfl
        _ ≤ ‖D1φ 0‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖D1φ 0‖ := by rw [he0_norm, mul_one]
        _ ≤ Mφ := hD1φ_bdd 0 h0_cl
    calc |μ| = |D1u 0 e₀ + (-D1φ 0 e₀)| := by dsimp [μ]; ring_nf
      _ ≤ |D1u 0 e₀| + |-D1φ 0 e₀| := abs_add_le _ _
      _ = |D1u 0 e₀| + |D1φ 0 e₀| := by rw [abs_neg]
      _ ≤ M₁ + Mφ := add_le_add h1 h2
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - μ * ρ y
  let D1ψ0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := D1φ 0 - μ • D1ρ 0
  let D2ψ0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    D2φ 0 - μ • D2ρ 0
  let D3ψ0 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    D3φ 0 - μ • D3ρ 0
  have hD2ψ0_norm : ‖D2ψ0‖ ≤ Mψ :=
    calc ‖D2ψ0‖ ≤ ‖D2φ 0‖ + ‖μ • D2ρ 0‖ := norm_sub_le _ _
      _ = ‖D2φ 0‖ + |μ| * ‖D2ρ 0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Mφ + (M₁ + Mφ) * M_ρ := add_le_add (hD2φ_bdd 0 h0_cl)
          (mul_le_mul hμ_abs (hD2ρ_bdd 0 h0_cl) (norm_nonneg _) (by positivity))
  have hD3ψ0_norm : ‖D3ψ0‖ ≤ Mψ :=
    calc ‖D3ψ0‖ ≤ ‖D3φ 0‖ + ‖μ • D3ρ 0‖ := norm_sub_le _ _
      _ = ‖D3φ 0‖ + |μ| * ‖D3ρ 0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Mφ + (M₁ + Mφ) * M_ρ := add_le_add (hD3φ_bdd 0 h0_cl)
          (mul_le_mul hμ_abs (hD3ρ_bdd 0 h0_cl) (norm_nonneg _) (by positivity))
  obtain ⟨hD2u_symm, hD2u_psd'⟩ :=
    symm_and_psd_on_closure hΩ_open hu_cd hD2u_c hD2u_eq 0 h0_cl
  have hD2u_psd : ∀ a, 0 ≤ D2u 0 a a := hD2u_psd' hu_conv
  have hD2φ_symm : ∀ a b, D2φ 0 a b = D2φ 0 b a :=
    (symm_and_psd_on_closure hΩ_open hφ_cd2 hD2φ_c hD2φ_eq 0 h0_cl).1
  have hD2ρ_symm : ∀ a b, D2ρ 0 a b = D2ρ 0 b a :=
    (symm_and_psd_on_closure hΩ_open (hρ_cd2.mono (subset_closure.trans hW_cl)) hD2ρ_c hD2ρ_eq
      0 h0_cl).1
  have hD2ψ0_symm : ∀ a b, D2ψ0 a b = D2ψ0 b a := fun a b ↦ by
    dsimp [D2ψ0]
    rw [sub_apply, sub_apply, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hD2φ_symm a b, hD2ρ_symm a b]
  have htan : ∀ w : EuclideanSpace ℝ (Fin n), w i₀ = 0 →
      D1u 0 w = D1φ 0 w ∧ D2u 0 w w = D2ψ0 w w := fun w hw0 ↦ by
    obtain ⟨h1, h2⟩ := boundary_tangential_grad_and_hessian hn0 hΩ_open hΩ_conv hW_open hW_cl
      hρ_cd2 hc_ρ hΩ_eq hfr_ρ h0_fr hgrad0 (hρ_lo 0 h0_cl)
      hu_cont hu_cd hD1u_c hD1u_eq hD2u_c hD2u_eq
      hφ_cont hφ_cd2 hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hbdry hw0
    refine ⟨h1, ?_⟩
    rw [h2]
    dsimp [D2ψ0, μ, e₀, i₀]
    rw [sub_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul, hD2ρ_cl 0 h0_cl]
  have hD1ψ0_eq : ∀ y : EuclideanSpace ℝ (Fin n), D1ψ0 y = D1u 0 y := fun y ↦ by
    let yτ : EuclideanSpace ℝ (Fin n) := y - y i₀ • e₀
    have hyτ0 : yτ i₀ = 0 := by simp [yτ, e₀]
    have hy_eq : y = y i₀ • e₀ + yτ := by dsimp [yτ]; abel
    have h1 := (htan yτ hyτ0).1
    have hρy : D1ρ 0 y = -y i₀ := by rw [hD1ρ_cl 0 h0_cl, hgrad0]
    have hφy : D1φ 0 y = y i₀ * D1φ 0 e₀ + D1φ 0 yτ := by
      conv_lhs => rw [hy_eq]
      simp only [map_add, map_smul, smul_eq_mul]
    have huy : D1u 0 y = y i₀ * D1u 0 e₀ + D1u 0 yτ := by
      conv_lhs => rw [hy_eq]
      simp only [map_add, map_smul, smul_eq_mul]
    dsimp [D1ψ0]
    rw [sub_apply, smul_apply, smul_eq_mul, hρy, hφy, huy, h1]
    dsimp [μ]; ring
  have hv_nonneg : ∀ y ∈ closure Ω, 0 ≤ u y - u 0 - D1u 0 y := fun y hy ↦
    cns_v_nonneg hΩ_open hΩ_conv h0_cl hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hy
  let ε : ℝ := D2u 0 e₁ e₁
  have hε_nn : 0 ≤ ε := hD2u_psd e₁
  by_contra hlt
  push Not at hlt
  have hρ₁₁_ge : c_ρ ≤ D2ρ 0 e₁ e₁ := by
    have := hρ_lo 0 h0_cl e₁
    rw [he1_norm, one_pow, mul_one, ← hD2ρ_cl 0 h0_cl] at this
    exact this
  let γ : ℝ := D2ψ0 e₀ e₁ + (1 / 3) * D3ψ0 (fun _ ↦ e₁) / D2ρ 0 e₁ e₁
  have hv_fr_le : ∀ y ∈ frontier Ω,
      u y - u 0 - D1u 0 y ≤ ε * (y i₁) ^ 2 + γ * (y i₀) * (y i₁) +
        (A₀ / 2) * ∑ k ∈ (Finset.univ.erase i₀).erase i₁, (y k) ^ 2 +
        (B₀ / 2) * (y i₀) ^ 2 := fun y hy ↦ by
    have hy_cl : y ∈ closure Ω := frontier_subset_closure hy
    have hv_eq_ψ : u y - u 0 - D1u 0 y = ψ y - ψ 0 - D1ψ0 y := by
      simp only [ψ, hfr_ρ y hy, hfr_ρ 0 h0_fr, mul_zero, sub_zero,
        hbdry hy, hbdry h0_fr, hD1ψ0_eq y]
    have hψ_rem4 : |(u y - u 0 - D1u 0 y) - (1 / 2) * D2ψ0 y y -
        (1 / 6) * D3ψ0 (fun _ ↦ y)| ≤ (Mψ / 24) * ‖y‖ ^ 4 := by
      have hφ4 := hφ_tay4 0 h0_cl y hy_cl
      have hρ4 := hρ_tay4 0 h0_cl y hy_cl
      rw [sub_zero] at hφ4 hρ4
      rw [hv_eq_ψ]
      have hsplit : ψ y - ψ 0 - D1ψ0 y - (1 / 2) * D2ψ0 y y - (1 / 6) * D3ψ0 (fun _ ↦ y) =
          (φ y - φ 0 - D1φ 0 y - (1 / 2) * D2φ 0 y y - (1 / 6) * D3φ 0 (fun _ ↦ y)) -
          μ * (ρ y - ρ 0 - D1ρ 0 y - (1 / 2) * D2ρ 0 y y - (1 / 6) * D3ρ 0 (fun _ ↦ y)) := by
        dsimp [ψ, D1ψ0, D2ψ0, D3ψ0]
        simp only [sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [hsplit]
      calc |(φ y - φ 0 - D1φ 0 y - (1 / 2) * D2φ 0 y y - (1 / 6) * D3φ 0 (fun _ ↦ y)) -
              μ * (ρ y - ρ 0 - D1ρ 0 y - (1 / 2) * D2ρ 0 y y - (1 / 6) * D3ρ 0 (fun _ ↦ y))|
          ≤ |φ y - φ 0 - D1φ 0 y - (1 / 2) * D2φ 0 y y - (1 / 6) * D3φ 0 (fun _ ↦ y)| +
            |μ * (ρ y - ρ 0 - D1ρ 0 y - (1 / 2) * D2ρ 0 y y - (1 / 6) * D3ρ 0 (fun _ ↦ y))| :=
            abs_sub _ _
        _ = |φ y - φ 0 - D1φ 0 y - (1 / 2) * D2φ 0 y y - (1 / 6) * D3φ 0 (fun _ ↦ y)| +
            |μ| * |ρ y - ρ 0 - D1ρ 0 y - (1 / 2) * D2ρ 0 y y - (1 / 6) * D3ρ 0 (fun _ ↦ y)| := by
            rw [abs_mul]
        _ ≤ (Mφ / 24) * ‖y‖ ^ 4 + (M₁ + Mφ) * ((M_ρ / 24) * ‖y‖ ^ 4) :=
            add_le_add hφ4 (mul_le_mul hμ_abs hρ4 (abs_nonneg _) (by positivity))
        _ = (Mψ / 24) * ‖y‖ ^ 4 := by dsimp [Mψ]; ring
    have hρ3' : |y i₀ - (1 / 2) * D2ρ 0 y y| ≤ (M_ρ / 6) * ‖y‖ ^ 3 := by
      have hρ3 := hρ_tay3 0 h0_cl y hy_cl
      rw [sub_zero, hfr_ρ y hy, hfr_ρ 0 h0_fr, sub_self, hD1ρ_cl 0 h0_cl, hgrad0] at hρ3
      have : 0 - (-y i₀) - (1 / 2) * D2ρ 0 y y = y i₀ - (1 / 2) * D2ρ 0 y y := by ring
      rwa [this] at hρ3
    exact cns_boundary_upper_bound hn hc_ρ hM_ρ_pos hMψ_nn (D2u 0) D2ψ0 (D2ρ 0) D3ψ0
      hD2ψ0_norm hD3ψ0_norm (hD2ρ_bdd 0 h0_cl) hD2u_symm hD2u_psd hD2ψ0_symm hD2ρ_symm
      rfl hρ₁₁_ge (fun w hw ↦ (htan w hw).2) (hy0_ge y hy_cl) hψ_rem4 hρ3'
  exact cns_barrier_contradiction hn hM_ρ_pos hc_g hA₀_pos hB₀_pos hε_nn hlt
    hΩ_open hΩ_bdd hΩ_conv hW_open hW_cl hρ_cd2 hΩ_eq hfr_ρ h0_fr hgrad0
    hu_cont hu_cd hu_conv hdet_ge hy0_le hv_nonneg hv_fr_le

end CNSBarrier

end TauCeti.PDE

end
