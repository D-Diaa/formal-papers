/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.SegreLevi

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# Nondegenerate Hermitian Hyperquadrics and Fractional-Linear Normal Form

This module establishes the normal-form classification of Levi-nondegenerate bilinear Hermitian
hyperquadrics in `(Fin n → ℂ) × ℂ`:

1. **Sylvester–Lagrange congruence diagonalization of nondegenerate Hermitian matrices** into the
   canonical Heisenberg signature signs `TauCeti.heisenbergSign k` (`k ≤ n`).
2. **Fractional-linear normal form of bilinear Hermitian hyperquadrics**, mapping any local real
   hypersurface through `0` cut out by
   `W * star (D (Z, W)) - star W * D (Z, W) = 2 * I * ∑ j, ∑ m, H j m * Z j * star (Z m)`
   (with `D (Z, W) = 1 + ∑ j, c j * Z j - (γ / 2) * W`, `star γ = -γ`, `H` Hermitian invertible)
   locally biholomorphically onto `TauCeti.heisenbergPseudosphere n k` at `0`.

## Main definitions

* `PaperLib.Geometry.Complex.CRHypersurface.hermitianSesqForm`: the sesquilinear form
  `∑ i, ∑ j, H i j * u i * star (v j)` associated to an `n × n` complex matrix `H`.

## Main results

* `PaperLib.Geometry.Complex.CRHypersurface.hermitianSesqForm_eq_zero_of_isUnit`: triviality of
  the right
  radical of `hermitianSesqForm H` when `IsUnit H`.
* `PaperLib.Geometry.Complex.CRHypersurface.exists_heisenbergSign_congr_of_hermitian`: congruence
  diagonalization of any nondegenerate Hermitian matrix on `Fin n → ℂ` into
  `TauCeti.heisenbergSign k` (`k ≤ n`).
* `PaperLib.Geometry.Complex.CRHypersurface.isSomePseudoSphericalAt_of_bilinear_hermitian`: local
  pseudosphericity at `0` of any subset agreeing near `0` with a nondegenerate bilinear Hermitian
  hyperquadric.

## References

* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219–271.
-/

public section

open Complex Filter Function Matrix Metric Set Topology

namespace PaperLib.Geometry.Complex.CRHypersurface

/-! ### Part 1: Sylvester–Lagrange Congruence Diagonalization of Hermitian Forms -/

section HermitianCongruence

/-- Sesquilinear form `∑ i, ∑ j, H i j * u i * star (v j)` on `Fin n → ℂ` associated to `H`. -/
def hermitianSesqForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, H i j * u i * star (v j)

/-- Explicit double-sum expansion of `hermitianSesqForm`. -/
theorem hermitianSesqForm_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hermitianSesqForm H u v = ∑ i : Fin n, ∑ j : Fin n, H i j * u i * star (v j) := by rfl

private lemma hermitianSesqForm_zero_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hermitianSesqForm H 0 v = 0 := by
  simp [hermitianSesqForm]

private lemma hermitianSesqForm_zero_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    hermitianSesqForm H u 0 = 0 := by
  simp [hermitianSesqForm]

private lemma hermitianSesqForm_add_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (u₁ u₂ v : Fin n → ℂ) :
    hermitianSesqForm H (u₁ + u₂) v = hermitianSesqForm H u₁ v + hermitianSesqForm H u₂ v := by
  simp only [hermitianSesqForm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermitianSesqForm_sub_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (u₁ u₂ v : Fin n → ℂ) :
    hermitianSesqForm H (u₁ - u₂) v = hermitianSesqForm H u₁ v - hermitianSesqForm H u₂ v := by
  simp only [hermitianSesqForm, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermitianSesqForm_smul_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u v : Fin n → ℂ) :
    hermitianSesqForm H (c • u) v = c * hermitianSesqForm H u v := by
  simp only [hermitianSesqForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermitianSesqForm_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (H : Matrix (Fin n) (Fin n) ℂ) (f : ι → Fin n → ℂ) (v : Fin n → ℂ) :
    hermitianSesqForm H (∑ a ∈ s, f a) v = ∑ a ∈ s, hermitianSesqForm H (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianSesqForm_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hermitianSesqForm_add_left, ih, Finset.sum_insert ha]

private lemma star_hermitianSesqForm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ i j, H j i = star (H i j)) (u v : Fin n → ℂ) :
    star (hermitianSesqForm H u v) = hermitianSesqForm H v u := by
  simp only [hermitianSesqForm, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hH j i]; ring

private lemma hermitianSesqForm_add_right {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ i j, H j i = star (H i j)) (u v₁ v₂ : Fin n → ℂ) :
    hermitianSesqForm H u (v₁ + v₂) = hermitianSesqForm H u v₁ + hermitianSesqForm H u v₂ := by
  apply star_injective
  rw [star_hermitianSesqForm hH, star_add, star_hermitianSesqForm hH, star_hermitianSesqForm hH,
    hermitianSesqForm_add_left]

private lemma hermitianSesqForm_smul_right {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ i j, H j i = star (H i j)) (c : ℂ) (u v : Fin n → ℂ) :
    hermitianSesqForm H u (c • v) = star c * hermitianSesqForm H u v := by
  apply star_injective
  rw [star_hermitianSesqForm hH, star_mul', star_star, star_hermitianSesqForm hH,
    hermitianSesqForm_smul_left]

private lemma hermitianSesqForm_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j, H j i = star (H i j))
    (u : Fin n → ℂ) (f : ι → Fin n → ℂ) :
    hermitianSesqForm H u (∑ a ∈ s, f a) = ∑ a ∈ s, hermitianSesqForm H u (f a) := by
  apply star_injective
  rw [star_hermitianSesqForm hH, star_sum, hermitianSesqForm_sum_left]
  exact Finset.sum_congr rfl fun a _ ↦ (star_hermitianSesqForm hH _ _).symm

private lemma mul_four_hermitianSesqForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin n → ℂ) :
    4 * hermitianSesqForm H u v =
      hermitianSesqForm H (u + v) (u + v) - hermitianSesqForm H (u - v) (u - v) +
        Complex.I * hermitianSesqForm H (u + Complex.I • v) (u + Complex.I • v) -
        Complex.I * hermitianSesqForm H (u - Complex.I • v) (u - Complex.I • v) := by
  simp only [hermitianSesqForm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub,
    star_mul', Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Nondegeneracy of `hermitianSesqForm H` whenever `H` is invertible (`IsUnit H`). -/
theorem hermitianSesqForm_eq_zero_of_isUnit {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsUnit H) {v : Fin n → ℂ}
    (hv : ∀ u : Fin n → ℂ, hermitianSesqForm H u v = 0) : v = 0 := by
  have hmv : H.mulVec (star v) = 0 := by
    ext i
    have hi := hv (Pi.single i 1)
    rw [hermitianSesqForm, Finset.sum_eq_single i
      (fun k _ hki ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hki])
      (fun hi' ↦ False.elim (hi' (Finset.mem_univ i)))] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  have h0 : star v = 0 :=
    Matrix.mulVec_injective_of_isUnit hH (hmv.trans (Matrix.mulVec_zero H).symm)
  exact star_injective (by simpa using h0)

private noncomputable def pivotSplitEquiv {n : ℕ} {w₀ : Fin (n + 1) → ℂ} {i₀ : Fin (n + 1)}
    (hw₀ : w₀ i₀ ≠ 0) :
    (ℂ × (Fin n → ℂ)) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦
        p.1 • w₀ + ∑ m : Fin n, p.2 m • Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1
      map_add' := fun p q ↦ by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
          Finset.sum_apply, smul_eq_mul, add_mul]
        rw [Finset.sum_add_distrib]
        ring
      map_smul' := fun c p ↦ by
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Finset.sum_apply, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum]
        exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      invFun := fun z ↦
        (z i₀ / w₀ i₀, fun m ↦ z (i₀.succAbove m) - (z i₀ / w₀ i₀) * w₀ (i₀.succAbove m))
      left_inv := fun p ↦ by
        dsimp only
        have hi₀ :
            (p.1 • w₀ + ∑ m : Fin n,
              p.2 m • Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1) i₀ =
            p.1 * w₀ i₀ := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.single_eq_of_ne (Fin.succAbove_ne i₀ _).symm, mul_zero, Finset.sum_const_zero,
            add_zero]
        refine Prod.ext ?_ (funext fun m₀ ↦ ?_)
        · rw [hi₀, mul_div_cancel_right₀ _ hw₀]
        · rw [hi₀, mul_div_cancel_right₀ _ hw₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          rw [Finset.sum_eq_single m₀
            (fun m _ hmm₀ ↦ by
              simp [Pi.single_eq_of_ne (Fin.succAbove_right_injective.ne hmm₀).symm])
            (fun hm₀ ↦ False.elim (hm₀ (Finset.mem_univ m₀)))]
          simp
      right_inv := fun z ↦ by
        ext idx
        by_cases hidx : idx = i₀
        · subst hidx
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.single_eq_of_ne (Fin.succAbove_ne idx _).symm, mul_zero, Finset.sum_const_zero,
            add_zero, div_mul_cancel₀ _ hw₀]
        · obtain ⟨m₀, rfl⟩ := Fin.exists_succAbove_eq hidx
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          rw [Finset.sum_eq_single m₀
            (fun m _ hmm₀ ↦ by
              simp [Pi.single_eq_of_ne (Fin.succAbove_right_injective.ne hmm₀).symm])
            (fun hm₀ ↦ False.elim (hm₀ (Finset.mem_univ m₀)))]
          simp }

private noncomputable def orthogonalShearEquiv {n : ℕ} (ε₀ : ℂ) (ℓ : Fin n → ℂ) :
    (ℂ × (Fin n → ℂ)) ≃L[ℂ] (ℂ × (Fin n → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1 + ε₀ * ∑ m : Fin n, ℓ m * p.2 m, p.2)
      map_add' := fun p q ↦ Prod.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have hs : (∑ m : Fin n, ℓ m * (p.2 m + q.2 m)) =
            (∑ m : Fin n, ℓ m * p.2 m) + ∑ m : Fin n, ℓ m * q.2 m := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring) rfl
      map_smul' := fun c p ↦ Prod.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hs : (∑ m : Fin n, ℓ m * (c * p.2 m)) = c * ∑ m : Fin n, ℓ m * p.2 m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring) rfl
      invFun := fun q ↦ (q.1 - ε₀ * ∑ m : Fin n, ℓ m * q.2 m, q.2)
      left_inv := fun p ↦ Prod.ext (by ring) rfl
      right_inv := fun q ↦ Prod.ext (by ring) rfl }

private noncomputable def consLinearEquivCn (n : ℕ) :
    (ℂ × (Fin n → ℂ)) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Fin.cons p.1 p.2
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      invFun := fun z ↦ (z 0, Fin.tail z)
      left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }

@[simp]
private lemma consLinearEquivCn_zero (n : ℕ) (p : ℂ × (Fin n → ℂ)) :
    consLinearEquivCn n p 0 = p.1 := rfl

@[simp]
private lemma consLinearEquivCn_succ (n : ℕ) (p : ℂ × (Fin n → ℂ)) (m : Fin n) :
    consLinearEquivCn n p m.succ = p.2 m := rfl

private noncomputable def snocLinearEquivComplex (n : ℕ) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      invFun := fun z ↦ (fun j ↦ z (Fin.castSucc j), z (Fin.last n))
      left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
      right_inv := fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }

@[simp]
private lemma snocLinearEquivComplex_castSucc (n : ℕ) (p : (Fin n → ℂ) × ℂ) (m : Fin n) :
    snocLinearEquivComplex n p (Fin.castSucc m) = p.1 m := by
  simp [snocLinearEquivComplex]

@[simp]
private lemma snocLinearEquivComplex_last (n : ℕ) (p : (Fin n → ℂ) × ℂ) :
    snocLinearEquivComplex n p (Fin.last n) = p.2 := by
  simp [snocLinearEquivComplex]

/-- **Sylvester–Lagrange Hermitian congruence diagonalization.** Every nondegenerate Hermitian
matrix `H : Matrix (Fin n) (Fin n) ℂ` (`H j i = star (H i j)`) is congruent via a continuous
`ℂ`-linear automorphism `C` of `Fin n → ℂ` to `diag(heisenbergSign k 0, …, heisenbergSign k (n-1))`
for some signature index `k ≤ n`. -/
theorem exists_heisenbergSign_congr_of_hermitian {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ i j, H j i = star (H i j))
    (hnd : ∀ v : Fin n → ℂ, (∀ u : Fin n → ℂ, hermitianSesqForm H u v = 0) → v = 0) :
    ∃ (k : ℕ) (_ : k ≤ n) (C : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)),
      ∀ z : Fin n → ℂ,
        hermitianSesqForm H z z =
          ∑ m : Fin n, TauCeti.heisenbergSign k m * C z m * star (C z m) := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, ContinuousLinearEquiv.refl ℂ _, fun _ ↦ by simp [hermitianSesqForm]⟩
  | succ n ih =>
    -- Step 1: Find a vector `v₀` with `hermitianSesqForm H v₀ v₀ ≠ 0` via polarization.
    have hex_v : ∃ v₀ : Fin (n + 1) → ℂ, hermitianSesqForm H v₀ v₀ ≠ 0 := by
      by_contra! hall
      let e0 : Fin (n + 1) → ℂ := Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1)) 1
      have h0 : e0 = 0 := hnd e0 fun u ↦ by
        have hp := mul_four_hermitianSesqForm H u e0
        simp only [hall, sub_self, mul_zero, add_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left (by norm_num)
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congr_fun h0 (0 : Fin (n + 1)))
    obtain ⟨v₀, hv₀⟩ := hex_v
    -- Step 2: Rescale `v₀` to `w₀` with `hermitianSesqForm H w₀ w₀ = ε₀ ∈ {-1, 1}`.
    have him0 : (hermitianSesqForm H v₀ v₀).im = 0 := by
      have hst := congr_arg Complex.im (star_hermitianSesqForm hH v₀ v₀)
      simp only [Complex.star_def, Complex.conj_im] at hst
      linarith
    have hre_eq : hermitianSesqForm H v₀ v₀ = ((hermitianSesqForm H v₀ v₀).re : ℂ) :=
      Complex.ext rfl (by simp [him0])
    set r : ℝ := (hermitianSesqForm H v₀ v₀).re
    have hr_ne : r ≠ 0 := fun hr0 ↦ hv₀ (by rw [hre_eq, hr0]; simp)
    set s : ℝ := Real.sqrt |r|
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hr_ne)
    have hs_sq : s ^ 2 = |r| := Real.sq_sqrt (abs_nonneg r)
    let w₀ : Fin (n + 1) → ℂ := (s : ℂ)⁻¹ • v₀
    let ε₀ : ℂ := if r < 0 then -1 else 1
    have hε₀_sq : ε₀ * ε₀ = 1 := by dsimp [ε₀]; split_ifs <;> ring
    have hw₀_val : hermitianSesqForm H w₀ w₀ = ε₀ := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      rw [hermitianSesqForm_smul_left, hermitianSesqForm_smul_right hH, hre_eq,
        star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hcalc : (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * (r : ℂ)) = (((r / s ^ 2 : ℝ)) : ℂ) := by
        push_cast; field_simp [hsC]
      rw [hcalc, hs_sq]
      dsimp [ε₀]
      split_ifs with hlt
      · rw [abs_of_neg hlt, div_neg_eq_neg_div, div_self hr_ne]; simp
      · rw [abs_of_pos (lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm), div_self hr_ne]; simp
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hermitianSesqForm_zero_left] at hw₀_val
      dsimp [ε₀] at hw₀_val; split_ifs at hw₀_val <;> norm_num at hw₀_val
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw₀_ne
    -- Step 3: Split off `span(w₀)` orthogonally.
    let ℓ : Fin n → ℂ := fun m ↦
      hermitianSesqForm H (Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1) w₀
    let E₁ := pivotSplitEquiv hi₀
    let S := orthogonalShearEquiv ε₀ ℓ
    let Ψ : (Fin (n + 1) → ℂ) ≃L[ℂ] (ℂ × (Fin n → ℂ)) := E₁.symm.trans S
    let e' : Fin n → Fin (n + 1) → ℂ := fun m ↦
      Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1 - (ε₀ * ℓ m) • w₀
    have hΨ_symm : ∀ u : ℂ, ∀ y : Fin n → ℂ,
        Ψ.symm (u, y) = u • w₀ + ∑ m : Fin n, y m • e' m := by
      intro u y
      change E₁ (S.symm (u, y)) = _
      dsimp [E₁, pivotSplitEquiv, S, orthogonalShearEquiv, e']
      ext idx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hrhs : (∑ m : Fin n,
          y m * (Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1 idx -
          ε₀ * ℓ m * w₀ idx)) =
          (∑ m : Fin n,
            y m * Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) (i₀.succAbove m) 1 idx) -
            ε₀ * (∑ m : Fin n, ℓ m * y m) * w₀ idx := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrhs]; ring
    have he'_orth : ∀ m : Fin n, hermitianSesqForm H (e' m) w₀ = 0 := fun m ↦ by
      dsimp [e']
      rw [hermitianSesqForm_sub_left, hermitianSesqForm_smul_left, hw₀_val]
      change ℓ m - (ε₀ * ℓ m) * ε₀ = 0
      linear_combination -(ℓ m * hε₀_sq)
    have hw₀_orth : ∀ m : Fin n, hermitianSesqForm H w₀ (e' m) = 0 := fun m ↦ by
      rw [← star_hermitianSesqForm hH, he'_orth, star_zero]
    let H' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ hermitianSesqForm H (e' a) (e' b)
    have hH'_symm : ∀ a b : Fin n, H' b a = star (H' a b) := fun a b ↦
      (star_hermitianSesqForm hH (e' a) (e' b)).symm
    have hB_decomp : ∀ (u₁ u₂ : ℂ) (y₁ y₂ : Fin n → ℂ),
        hermitianSesqForm H (Ψ.symm (u₁, y₁)) (Ψ.symm (u₂, y₂)) =
          ε₀ * u₁ * star u₂ + hermitianSesqForm H' y₁ y₂ := by
      intro u₁ u₂ y₁ y₂
      rw [hΨ_symm, hΨ_symm, hermitianSesqForm_add_left,
        hermitianSesqForm_add_right hH, hermitianSesqForm_add_right hH,
        hermitianSesqForm_smul_left, hermitianSesqForm_smul_right hH, hw₀_val,
        hermitianSesqForm_smul_left, hermitianSesqForm_sum_right Finset.univ hH,
        Finset.sum_eq_zero (fun m _ ↦ by
          rw [hermitianSesqForm_smul_right hH, hw₀_orth, mul_zero]),
        mul_zero, add_zero,
        hermitianSesqForm_sum_left Finset.univ,
        Finset.sum_eq_zero (fun m _ ↦ by
          rw [hermitianSesqForm_smul_left, hermitianSesqForm_smul_right hH, he'_orth, mul_zero,
            mul_zero]),
        zero_add, hermitianSesqForm_sum_left Finset.univ]
      congr 1
      · ring
      · rw [hermitianSesqForm_def]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hermitianSesqForm_smul_left, hermitianSesqForm_sum_right Finset.univ hH, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hermitianSesqForm_smul_right hH]
        dsimp [H']; ring
    have hH'_nd : ∀ y : Fin n → ℂ,
        (∀ x : Fin n → ℂ, hermitianSesqForm H' x y = 0) → y = 0 := by
      intro y hy
      have hv0 : Ψ.symm (0, y) = 0 := hnd _ fun z ↦ by
        have hz : z = Ψ.symm ((Ψ z).1, (Ψ z).2) := by simp
        rw [hz, hB_decomp, star_zero, mul_zero, hy, add_zero]
      exact (Prod.mk_eq_zero.mp (Ψ.symm.map_eq_zero_iff.mp hv0)).2
    -- Step 4: Apply the induction hypothesis to `H'` and assemble into `heisenbergSign`.
    obtain ⟨k', hk', C', hC'⟩ := ih hH'_symm hH'_nd
    by_cases hlt : r < 0
    · have hε_neg : ε₀ = -1 := by simp [ε₀, hlt]
      let C : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
        (Ψ.trans ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr C')).trans (consLinearEquivCn n)
      refine ⟨k' + 1, Nat.succ_le_succ hk', C, fun z ↦ ?_⟩
      have hz : z = Ψ.symm ((Ψ z).1, (Ψ z).2) := by simp
      conv_lhs => rw [hz]
      rw [hB_decomp, hC', hε_neg, Fin.sum_univ_succ]
      have h0 : TauCeti.heisenbergSign (n := n + 1) (k' + 1) 0 = -1 :=
        TauCeti.heisenbergSign_of_lt (Nat.zero_lt_succ k')
      have hsucc : ∀ m : Fin n,
          TauCeti.heisenbergSign (n := n + 1) (k' + 1) m.succ = TauCeti.heisenbergSign k' m := by
        intro m
        by_cases hm : (m : ℕ) < k'
        · rw [TauCeti.heisenbergSign_of_lt (Nat.succ_lt_succ hm), TauCeti.heisenbergSign_of_lt hm]
        · rw [TauCeti.heisenbergSign_of_le (Nat.succ_le_succ (not_lt.mp hm)),
            TauCeti.heisenbergSign_of_le (not_lt.mp hm)]
      simp only [C, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply, consLinearEquivCn_zero, consLinearEquivCn_succ,
        h0, hsucc]
    · have hε_pos : ε₀ = 1 := by simp [ε₀, hlt]
      let swapProd : (ℂ × (Fin n → ℂ)) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
        ContinuousLinearEquiv.prodComm ℂ ℂ (Fin n → ℂ)
      let C : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
        ((Ψ.trans ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr C')).trans swapProd).trans
          (snocLinearEquivComplex n)
      refine ⟨k', Nat.le_succ_of_le hk', C, fun z ↦ ?_⟩
      have hz : z = Ψ.symm ((Ψ z).1, (Ψ z).2) := by simp
      conv_lhs => rw [hz]
      rw [hB_decomp, hC', hε_pos, Fin.sum_univ_castSucc]
      have hlast : TauCeti.heisenbergSign (n := n + 1) k' (Fin.last n) = 1 :=
        TauCeti.heisenbergSign_of_le (by simp [hk'])
      have hcast : ∀ m : Fin n,
          TauCeti.heisenbergSign (n := n + 1) k' (Fin.castSucc m) =
            TauCeti.heisenbergSign k' m := fun m ↦ by
        by_cases hm : (m : ℕ) < k'
        · rw [TauCeti.heisenbergSign_of_lt (by simpa using hm), TauCeti.heisenbergSign_of_lt hm]
        · rw [TauCeti.heisenbergSign_of_le (by simpa using not_lt.mp hm),
            TauCeti.heisenbergSign_of_le (not_lt.mp hm)]
      simp only [C, swapProd, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
        snocLinearEquivComplex_castSucc, snocLinearEquivComplex_last, hlast, hcast, one_mul]
      ring

end HermitianCongruence

/-! ### Part 2: Fractional-Linear Normal Form of Bilinear Hermitian Hyperquadrics -/

section BilinearHermitianNormalForm

private noncomputable def projDenom {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) (p : (Fin n → ℂ) × ℂ) : ℂ :=
  1 + (∑ j : Fin n, c j * p.1 j) - (γ / 2) * p.2

private noncomputable def projDenomInv {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) (q : (Fin n → ℂ) × ℂ) : ℂ :=
  1 - (∑ j : Fin n, c j * q.1 j) + (γ / 2) * q.2

private lemma analyticAt_projDenom {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) (p : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (projDenom c γ) p := by
  unfold projDenom
  refine (analyticAt_const.add ?_).sub (analyticAt_const.mul analyticAt_snd)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt p.1).comp
    analyticAt_fst

private lemma analyticAt_projDenomInv {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) (q : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (projDenomInv c γ) q := by
  unfold projDenomInv
  refine (analyticAt_const.sub ?_).add (analyticAt_const.mul analyticAt_snd)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt q.1).comp
    analyticAt_fst

private lemma projDenomInv_toFun {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) {p : (Fin n → ℂ) × ℂ}
    (hp : projDenom c γ p ≠ 0) :
    projDenomInv c γ ((projDenom c γ p)⁻¹ • p.1, p.2 / projDenom c γ p) =
      (projDenom c γ p)⁻¹ := by
  set d := projDenom c γ p
  have hd_def : d = 1 + (∑ j : Fin n, c j * p.1 j) - (γ / 2) * p.2 := rfl
  have hs : (∑ j : Fin n, c j * ((d⁻¹ • p.1) j)) = d⁻¹ * ∑ j : Fin n, c j * p.1 j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp]
  change d * (1 - (∑ j : Fin n, c j * ((d⁻¹ • p.1) j)) + (γ / 2) * (p.2 / d)) = 1
  rw [hs, mul_add, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hp, one_mul,
    show d * ((γ / 2) * (p.2 / d)) = (γ / 2) * (d * (p.2 / d)) by ring,
    mul_div_cancel₀ _ hp]
  linear_combination hd_def

private lemma projDenom_invFun {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) {q : (Fin n → ℂ) × ℂ}
    (hq : projDenomInv c γ q ≠ 0) :
    projDenom c γ ((projDenomInv c γ q)⁻¹ • q.1, q.2 / projDenomInv c γ q) =
      (projDenomInv c γ q)⁻¹ := by
  set d := projDenomInv c γ q
  have hd_def : d = 1 - (∑ j : Fin n, c j * q.1 j) + (γ / 2) * q.2 := rfl
  have hs : (∑ j : Fin n, c j * ((d⁻¹ • q.1) j)) = d⁻¹ * ∑ j : Fin n, c j * q.1 j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply mul_left_cancel₀ hq
  rw [mul_inv_cancel₀ hq]
  change d * (1 + (∑ j : Fin n, c j * ((d⁻¹ • q.1) j)) - (γ / 2) * (q.2 / d)) = 1
  rw [hs, mul_sub, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    show d * ((γ / 2) * (q.2 / d)) = (γ / 2) * (d * (q.2 / d)) by ring,
    mul_div_cancel₀ _ hq]
  linear_combination hd_def

private noncomputable def fractionalLinearHomeomorph {n : ℕ} (c : Fin n → ℂ) (γ : ℂ) :
    OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ) where
  toFun p := ((projDenom c γ p)⁻¹ • p.1, p.2 / projDenom c γ p)
  invFun q := ((projDenomInv c γ q)⁻¹ • q.1, q.2 / projDenomInv c γ q)
  source := {p | projDenom c γ p ≠ 0}
  target := {q | projDenomInv c γ q ≠ 0}
  map_source' p hp := by
    change projDenomInv c γ ((projDenom c γ p)⁻¹ • p.1, p.2 / projDenom c γ p) ≠ 0
    rw [projDenomInv_toFun c γ hp]
    exact inv_ne_zero hp
  map_target' q hq := by
    change projDenom c γ ((projDenomInv c γ q)⁻¹ • q.1, q.2 / projDenomInv c γ q) ≠ 0
    rw [projDenom_invFun c γ hq]
    exact inv_ne_zero hq
  left_inv' p hp := by
    dsimp only
    rw [projDenomInv_toFun c γ hp, inv_inv, smul_smul, mul_inv_cancel₀ hp, one_smul]
    exact Prod.ext rfl (by rw [div_inv_eq_mul, div_mul_cancel₀ _ hp])
  right_inv' q hq := by
    dsimp only
    rw [projDenom_invFun c γ hq, inv_inv, smul_smul, mul_inv_cancel₀ hq, one_smul]
    exact Prod.ext rfl (by rw [div_inv_eq_mul, div_mul_cancel₀ _ hq])
  open_source := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun p ↦ (analyticAt_projDenom c γ p).continuousAt)
  open_target := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun q ↦ (analyticAt_projDenomInv c γ q).continuousAt)
  continuousOn_toFun := by
    intro p hp
    have hd := analyticAt_projDenom c γ p
    have han : AnalyticAt ℂ (fun x : (Fin n → ℂ) × ℂ ↦
        ((projDenom c γ x)⁻¹ • x.1, x.2 / projDenom c γ x)) p :=
      ((hd.inv hp).smul analyticAt_fst).prod (analyticAt_snd.div hd hp)
    exact han.continuousAt.continuousWithinAt
  continuousOn_invFun := by
    intro q hq
    have hd := analyticAt_projDenomInv c γ q
    have han : AnalyticAt ℂ (fun y : (Fin n → ℂ) × ℂ ↦
        ((projDenomInv c γ y)⁻¹ • y.1, y.2 / projDenomInv c γ y)) q :=
      ((hd.inv hq).smul analyticAt_fst).prod (analyticAt_snd.div hd hq)
    exact han.continuousAt.continuousWithinAt

/-- **Fractional-linear normal form for bilinear Hermitian hyperquadrics.** Suppose a subset
`M ⊆ (Fin n → ℂ) × ℂ` contains `0` and agrees on a neighborhood of `0` with the locus
`p.2 * (1 + ∑ k, star (c k) * star (p.1 k) + (γ / 2) * star p.2) -
  star p.2 * (1 + ∑ j, c j * p.1 j - (γ / 2) * p.2) =
  2 * I * hermitianSesqForm H p.1 p.1`,
where `star γ = -γ` and `H` is a nondegenerate Hermitian matrix (`IsUnit H`,
`∀ i j, H j i = star (H i j)`). Then `M` is locally pseudospherical at `0`
(`TauCeti.IsSomePseudoSphericalAt n M 0`). -/
theorem isSomePseudoSphericalAt_of_bilinear_hermitian {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (h0M : (0 : (Fin n → ℂ) × ℂ) ∈ M)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j, H j i = star (H i j)) (hH_unit : IsUnit H)
    {c : Fin n → ℂ} {γ : ℂ} (hγ : star γ = -γ)
    (hloc : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0,
      p ∈ M ↔
        p.2 * (1 + (∑ m : Fin n, star (c m) * star (p.1 m)) + (γ / 2) * star p.2) -
          star p.2 * (1 + (∑ j : Fin n, c j * p.1 j) - (γ / 2) * p.2) =
            2 * Complex.I * hermitianSesqForm H p.1 p.1) :
    TauCeti.IsSomePseudoSphericalAt n M 0 := by
  obtain ⟨k, hk, C, hC⟩ := exists_heisenbergSign_congr_of_hermitian hH fun v hv ↦
    hermitianSesqForm_eq_zero_of_isUnit hH_unit hv
  obtain ⟨V, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hloc
  let φ₀ := fractionalLinearHomeomorph c γ
  have h0_src : (0 : (Fin n → ℂ) × ℂ) ∈ φ₀.source := by
    change projDenom c γ 0 ≠ 0
    simp [projDenom]
  have hφ₀_zero : φ₀ 0 = 0 := by
    ext j <;> simp [φ₀, fractionalLinearHomeomorph, projDenom]
  let L_C : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
    C.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)
  let φ₁ := φ₀.restrOpen V hV_open
  let φ := φ₁.trans L_C.toHomeomorph.toOpenPartialHomeomorph
  have h0_φ : (0 : (Fin n → ℂ) × ℂ) ∈ φ.source := ⟨⟨h0_src, h0V⟩, trivial⟩
  have hφ_pt : φ 0 = 0 := by
    change L_C (φ₀ 0) = 0
    rw [hφ₀_zero, map_zero]
  have han_to : AnalyticOnNhd ℂ φ φ.source := by
    intro p hp
    have hd := analyticAt_projDenom c γ p
    have hp0 : projDenom c γ p ≠ 0 := hp.1.1
    have hbase : AnalyticAt ℂ φ₀ p :=
      ((hd.inv hp0).smul analyticAt_fst).prod (analyticAt_snd.div hd hp0)
    exact (L_C.analyticAt _).comp hbase
  have han_inv : AnalyticOnNhd ℂ φ.symm φ.target := by
    intro y hy
    let q := L_C.symm y
    have hsymm_src : φ.symm y ∈ φ.source := φ.map_target hy
    have hφ₀_eq : φ₀ (φ.symm y) = q :=
      L_C.injective (by simpa [φ, φ₁, q] using φ.right_inv hy)
    have hq0 : projDenomInv c γ q ≠ 0 := hφ₀_eq ▸ φ₀.map_source hsymm_src.1.1
    have hd := analyticAt_projDenomInv c γ q
    have hbase : AnalyticAt ℂ φ₀.symm q :=
      ((hd.inv hq0).smul analyticAt_fst).prod (analyticAt_snd.div hd hq0)
    exact hbase.comp_of_eq (L_C.symm.analyticAt y) rfl
  have hmaps : ∀ p ∈ φ.source, p ∈ M ↔ φ p ∈ TauCeti.heisenbergPseudosphere n k := by
    intro p hp
    have hpD : projDenom c γ p ≠ 0 := hp.1.1
    have hpV : p ∈ V := hp.1.2
    have hstarD : star (projDenom c γ p) =
        1 + (∑ m : Fin n, star (c m) * star (p.1 m)) + (γ / 2) * star p.2 := by
      rw [show projDenom c γ p = 1 + (∑ j : Fin n, c j * p.1 j) - (γ / 2) * p.2 from rfl,
        star_sub, star_add, star_one, star_sum, star_mul', star_div₀, hγ, star_ofNat]
      have hs : (∑ x : Fin n, star (c x * p.1 x)) = ∑ m : Fin n, star (c m) * star (p.1 m) :=
        Finset.sum_congr rfl fun _ _ ↦ star_mul' _ _
      rw [hs]
      ring
    have hstarD_ne : star (projDenom c γ p) ≠ 0 := star_ne_zero.mpr hpD
    have hp_iff : p ∈ M ↔ _ := hV_sub hpV
    rw [hp_iff, ← hstarD, TauCeti.mem_heisenbergPseudosphere_iff]
    change (p.2 * star (projDenom c γ p) - star p.2 * projDenom c γ p =
        2 * Complex.I * hermitianSesqForm H p.1 p.1) ↔
      p.2 / projDenom c γ p = star (p.2 / projDenom c γ p) +
        2 * Complex.I * ∑ j : Fin n,
          TauCeti.heisenbergSign k j * C ((projDenom c γ p)⁻¹ • p.1) j *
            star (C ((projDenom c γ p)⁻¹ • p.1) j)
    have hC_smul : (∑ j : Fin n,
        TauCeti.heisenbergSign k j * C ((projDenom c γ p)⁻¹ • p.1) j *
          star (C ((projDenom c γ p)⁻¹ • p.1) j)) =
        (projDenom c γ p)⁻¹ * (star (projDenom c γ p))⁻¹ * hermitianSesqForm H p.1 p.1 := by
      rw [hC p.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀]; ring
    rw [hC_smul, star_div₀]
    constructor
    · intro heq
      field_simp [hpD, hstarD_ne]
      linear_combination heq
    · intro heq
      have hclear : p.2 * star (projDenom c γ p) - star p.2 * projDenom c γ p =
          2 * Complex.I * hermitianSesqForm H p.1 p.1 := by
        field_simp [hpD, hstarD_ne] at heq
        linear_combination heq
      exact hclear
  let bihol : PaperLib.LocalBiholomorphismAt ((Fin n → ℂ) × ℂ)
      M (TauCeti.heisenbergPseudosphere n k) 0 0 :=
    { toOpenPartialHomeomorph := φ
      mem_source := h0_φ
      map_pt := hφ_pt
      analyticOnNhd_toFun := han_to
      analyticOnNhd_invFun := han_inv
      maps_hypersurface := hmaps }
  exact TauCeti.isSomePseudoSphericalAt_iff_exists_le.mpr ⟨k, hk, ⟨h0M, ⟨bihol⟩⟩⟩

end BilinearHermitianNormalForm


end PaperLib.Geometry.Complex.CRHypersurface
