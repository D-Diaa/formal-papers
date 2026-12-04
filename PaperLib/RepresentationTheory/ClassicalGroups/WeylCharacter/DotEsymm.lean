/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.EvenOrthogonal
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.OddOrthogonal
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Symplectic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import TauCeti.Data.Fin.StrictAnti
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Self-Dual `dotEsymm`, `O(2n)` Characters, and Weyl Denominator Product Forms

Self-dual elementary symmetric evaluations `dotEsymm` ($\dot{e}_r(X) = e_r(X, X^{-1})$),
generating polynomials, palindromic symmetry, and type `Bₙ` / `Cₙ` / `Dₙ` annihilation
identities, together with the even-orthogonal `O(2n)` character `oEvenCharPoly` / `oEvenCharacter`
and Weyl denominator factorizations in `(1 - x_i x_j)(x_i - x_j)` format over every commutative
ring `R`.

## Main declarations

* **Self-dual elementary symmetric functions**: `WeylCharacter.dotEsymm`,
  `WeylCharacter.dotEsymm_def`, `WeylCharacter.dotEsymm_of_neg`, `WeylCharacter.dotEsymm_of_gt`,
  `WeylCharacter.dotEsymm_zero`, `WeylCharacter.dotEsymm_two_mul`, `WeylCharacter.map_dotEsymm`,
  `WeylCharacter.dotEsymm_comp_perm`, `WeylCharacter.dotEsymm_inv_coord`,
  `WeylCharacter.dotEsymm_inv`, `WeylCharacter.prod_one_add_mul_inv_eq_sum_dotEsymm`,
  `WeylCharacter.prod_one_sub_mul_inv_eq_sum_dotEsymm`, `WeylCharacter.dotEsymm_symm`,
  `WeylCharacter.dotEsymm_center_symm`, `WeylCharacter.dotEsymm_annihilate_C`,
  `WeylCharacter.dotEsymm_annihilate_B`, `WeylCharacter.dotEsymm_annihilate_D`.
* **Even-orthogonal `O(2n)` character**: `WeylCharacter.oEvenCharPoly`,
  `WeylCharacter.oEvenCharPoly_def`, `WeylCharacter.isSymmetric_oEvenCharPoly`,
  `WeylCharacter.oEvenCharacter`, `WeylCharacter.oEvenCharacter_def`,
  `WeylCharacter.map_oEvenCharacter`, `WeylCharacter.map_soOddCharacter`,
  `WeylCharacter.oEvenCharacter_zero_weight`, `WeylCharacter.oEvenCharacter_comp_perm`,
  `WeylCharacter.oEvenCharacter_inv_coord`, `WeylCharacter.oEvenCharacter_inv`,
  `WeylCharacter.oEvenCharacter_eq_soEvenSumPoly_of_last_pos`,
  `WeylCharacter.two_mul_oEvenCharacter_eq_soEvenSumPoly_of_last_zero`,
  `WeylCharacter.oEvenCharacter_mul_soEvenWeylDenom`,
  `WeylCharacter.oEvenCharacter_eq_soEvenCharacter_of_last_zero`,
  `WeylCharacter.oEvenCharacter_eq_soEvenCharacter_add_neg_last`,
  `WeylCharacter.oEvenCharacter_eq_div`.
* **Weyl denominator factorizations**: `WeylCharacter.soOddWeylDenom_eq_prod_sub_one_sub`,
  `WeylCharacter.spWeylDenom_eq_prod_sub_one_sub`,
  `WeylCharacter.soEvenWeylDenom_eq_prod_sub_one_sub`,
  `WeylCharacter.det_soEvenSumMatrix_asc_eq_prod`.
-/

@[expose] public section

namespace WeylCharacter

open Finset TauCeti PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter

/-! ## Section 1: Self-Dual Elementary Symmetric Evaluations (`dotEsymm`) -/

section DotEsymm

/-- Self-dual elementary symmetric evaluation `ė_r(x) = e_r(x, x⁻¹)` in `2n` variables
`x₀, …, xₙ₋₁, x₀⁻¹, …, xₙ₋₁⁻¹` over any commutative ring `R`, vanishing for `r < 0` or `r > 2n`. -/
noncomputable def dotEsymm (n : ℕ) (R : Type*) [CommRing R] (r : ℤ) (x : Fin n → Rˣ) : R :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ (x i : R)) (fun i ↦ (((x i)⁻¹ : Rˣ) : R)))
    (esymmInt (Fin n ⊕ Fin n) R r)

theorem dotEsymm_def (n : ℕ) (R : Type*) [CommRing R] (r : ℤ) (x : Fin n → Rˣ) :
    dotEsymm n R r x =
      MvPolynomial.aeval (Sum.elim (fun i ↦ (x i : R)) (fun i ↦ (((x i)⁻¹ : Rˣ) : R)))
        (esymmInt (Fin n ⊕ Fin n) R r) := rfl

section Basic
variable {R : Type*} [CommRing R]

/-- `dotEsymm n R r x = 0` whenever `r < 0`. -/
@[simp, grind =]
theorem dotEsymm_of_neg {n : ℕ} {r : ℤ} (hr : r < 0) (x : Fin n → Rˣ) :
    dotEsymm n R r x = 0 := by rw [dotEsymm_def, esymmInt_of_neg hr, map_zero]

/-- `dotEsymm n R r x = 0` whenever `2 * n < r`. -/
theorem dotEsymm_of_gt {n : ℕ} {r : ℤ} (hr : (2 * n : ℤ) < r) (x : Fin n → Rˣ) :
    dotEsymm n R r x = 0 := by
  rw [dotEsymm_def, esymmInt_of_nonneg (by omega), MvPolynomial.esymm,
    Finset.powersetCard_eq_empty.mpr (by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega),
    Finset.sum_empty, map_zero]

/-- `dotEsymm n R 0 x = 1`. -/
@[simp, grind =]
theorem dotEsymm_zero (n : ℕ) (x : Fin n → Rˣ) : dotEsymm n R 0 x = 1 := by
  rw [dotEsymm_def, esymmInt_zero, map_one]

/-- `dotEsymm n R (2 * n) x = 1` because `∏ i, x_i * x_i⁻¹ = 1`. -/
@[simp, grind =]
theorem dotEsymm_two_mul (n : ℕ) (x : Fin n → Rˣ) : dotEsymm n R (2 * n) x = 1 := by
  rw [dotEsymm_def, esymmInt_of_nonneg (by omega),
    show (2 * (n : ℤ)).toNat = Fintype.card (Fin n ⊕ Fin n) by
      rw [Fintype.card_sum, Fintype.card_fin]; omega,
    MvPolynomial.esymm, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton,
    map_prod, Fintype.prod_sum_type]
  simp only [MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ Units.mul_inv (x i)

/-- Functoriality of `dotEsymm` along any ring homomorphism `φ : R →+* S`. -/
theorem map_dotEsymm {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) :
    φ (dotEsymm n R r x) = dotEsymm n S r (fun i ↦ Units.map φ.toMonoidHom (x i)) := by
  rw [dotEsymm_def, dotEsymm_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂, show φ.comp (algebraMap R R) = (algebraMap S S).comp φ from by
      ext; simp, ← MvPolynomial.eval₂_map, map_esymmInt]
  refine congrArg (MvPolynomial.eval₂ (algebraMap S S) · _) (funext fun s ↦ ?_)
  cases s with
  | inl i => rfl
  | inr i => simp only [Sum.elim_inr]; rw [← map_inv (Units.map φ.toMonoidHom)]; rfl

/-- `dotEsymm` is invariant under permuting torus coordinates. -/
theorem dotEsymm_comp_perm (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)) :
    dotEsymm n R r (x ∘ σ) = dotEsymm n R r x := by
  rw [dotEsymm_def, dotEsymm_def]
  have h := congrArg (MvPolynomial.aeval (Sum.elim (fun i ↦ (x i : R))
    (fun i ↦ (((x i)⁻¹ : Rˣ) : R)))) (rename_esymmInt (R := R) r (Equiv.sumCongr σ σ))
  rw [MvPolynomial.aeval_rename] at h; refine Eq.trans ?_ h; congr 2; funext s; cases s <;> rfl

/-- `dotEsymm` is invariant under inverting a single torus coordinate `x k ↦ (x k)⁻¹`. -/
theorem dotEsymm_inv_coord (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) (k : Fin n) :
    dotEsymm n R r (Function.update x k (x k)⁻¹) = dotEsymm n R r x := by
  classical rw [dotEsymm_def, dotEsymm_def]
  let e : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) := Equiv.swap (Sum.inl k) (Sum.inr k)
  have h := congrArg (MvPolynomial.aeval (Sum.elim (fun i ↦ (x i : R))
    (fun i ↦ (((x i)⁻¹ : Rˣ) : R)))) (rename_esymmInt (R := R) r e)
  rw [MvPolynomial.aeval_rename] at h; refine Eq.trans ?_ h; congr 2; funext s
  cases s with
  | inl i =>
    by_cases hik : i = k
    · subst hik; simp [e]
    · simp only [Function.comp_apply, Sum.elim_inl, e]
      rw [Function.update_of_ne hik, Equiv.swap_apply_of_ne_of_ne (by simp [hik]) (by simp)]; rfl
  | inr i =>
    by_cases hik : i = k
    · subst hik; simp [e]
    · simp only [Function.comp_apply, Sum.elim_inr, e]
      rw [Function.update_of_ne hik, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hik])]; rfl

/-- `dotEsymm` is invariant under inverting all torus coordinates `x ↦ x⁻¹`. -/
theorem dotEsymm_inv (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) :
    dotEsymm n R r (fun i ↦ (x i)⁻¹) = dotEsymm n R r x := by
  rw [dotEsymm_def, dotEsymm_def]
  have h := congrArg (MvPolynomial.aeval (Sum.elim (fun i ↦ (x i : R))
    (fun i ↦ (((x i)⁻¹ : Rˣ) : R)))) (rename_esymmInt (R := R) r (Equiv.sumComm (Fin n) (Fin n)))
  rw [MvPolynomial.aeval_rename] at h; refine Eq.trans ?_ h; congr 2; funext s; cases s <;> simp

/-- Unsigned generating polynomial for `dotEsymm`:
`∏ i, (1 + x_i X)(1 + x_i⁻¹ X) = ∑_{r=0}^{2n} ė_r(x) X^r`. -/
theorem prod_one_add_mul_inv_eq_sum_dotEsymm (n : ℕ) (x : Fin n → Rˣ) :
    ∏ i : Fin n,
        (1 + Polynomial.C (x i : R) * Polynomial.X) *
          (1 + Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X) =
      ∑ r ∈ Finset.range (2 * n + 1), Polynomial.C (dotEsymm n R r x) * Polynomial.X ^ r := by
  let f : Fin n ⊕ Fin n → R := Sum.elim (fun i ↦ (x i : R)) (fun i ↦ (((x i)⁻¹ : Rˣ) : R))
  rw [show (∏ i : Fin n, (1 + Polynomial.C (x i : R) * Polynomial.X) *
        (1 + Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X)) =
      ∏ s : Fin n ⊕ Fin n, (1 + Polynomial.C (f s) * Polynomial.X) by
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type]; rfl]
  ext m; rw [Polynomial.finsetSum_coeff]
  have hps : (∏ s : Fin n ⊕ Fin n, (1 + Polynomial.C (f s) * Polynomial.X)).coeff m =
      (∏ s : Fin n ⊕ Fin n, (1 + PowerSeries.C (f s) * PowerSeries.X)).coeff m := by
    rw [← Polynomial.coeff_coe]
    change (PowerSeries.coeff m) (Polynomial.coeToPowerSeries.ringHom
      (∏ s : Fin n ⊕ Fin n, (1 + Polynomial.C (f s) * Polynomial.X))) = _
    rw [map_prod]; congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp
  have hgf := congrArg (fun p : PowerSeries (MvPolynomial (Fin n ⊕ Fin n) R) ↦
    (PowerSeries.map (MvPolynomial.aeval f).toRingHom p).coeff m)
      (mk_esymm_eq_prod_one_add_X (σ := Fin n ⊕ Fin n) R)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_prod,
    show (∏ s : Fin n ⊕ Fin n, PowerSeries.map (MvPolynomial.aeval f).toRingHom
      (1 + PowerSeries.C (MvPolynomial.X s : MvPolynomial (Fin n ⊕ Fin n) R) * PowerSeries.X)) =
      ∏ s : Fin n ⊕ Fin n, (1 + PowerSeries.C (f s) * PowerSeries.X) from
      Finset.prod_congr rfl fun s _ ↦ by simp] at hgf
  rw [hps, ← hgf]
  by_cases hm : m < 2 * n + 1
  · rw [Finset.sum_eq_single m (fun b _ hbm ↦ by simp [hbm.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, dotEsymm_def, esymmInt_natCast]; rfl
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by have := Finset.mem_range.mp hb; omega)],
      show (MvPolynomial.aeval f).toRingHom (MvPolynomial.esymm (Fin n ⊕ Fin n) R m) =
        dotEsymm n R (m : ℤ) x by rw [dotEsymm_def, esymmInt_natCast]; rfl,
      dotEsymm_of_gt (by omega)]

/-- Signed generating polynomial for `dotEsymm`:
`∏ i, (1 - x_i X)(1 - x_i⁻¹ X) = ∑_{r=0}^{2n} (-1)^r ė_r(x) X^r`. -/
theorem prod_one_sub_mul_inv_eq_sum_dotEsymm (n : ℕ) (x : Fin n → Rˣ) :
    ∏ i : Fin n,
        (1 - Polynomial.C (x i : R) * Polynomial.X) *
          (1 - Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X) =
      ∑ r ∈ Finset.range (2 * n + 1),
        Polynomial.C ((-1 : R) ^ r * dotEsymm n R r x) * Polynomial.X ^ r := by
  have h := congrArg (Polynomial.comp · (-Polynomial.X))
    (prod_one_add_mul_inv_eq_sum_dotEsymm n x)
  rw [Polynomial.prod_comp, Polynomial.sum_comp] at h
  have hlhs : ∏ i : Fin n, (((1 + Polynomial.C (x i : R) * Polynomial.X) *
        (1 + Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X)).comp (-Polynomial.X)) =
      ∏ i : Fin n, (1 - Polynomial.C (x i : R) * Polynomial.X) *
        (1 - Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.C_comp,
        Polynomial.X_comp]; ring
  rw [← hlhs, h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
    map_mul, map_pow, map_neg, map_one, ← mul_assoc, mul_comm (Polynomial.C (dotEsymm n R r x))]

/-- Palindromic symmetry of `dotEsymm`: `ė_{2n - r}(x) = ė_r(x)` for all `r : ℤ`. -/
theorem dotEsymm_symm (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) :
    dotEsymm n R (2 * n - r) x = dotEsymm n R r x := by
  by_cases hr0 : r < 0
  · rw [dotEsymm_of_neg hr0, dotEsymm_of_gt (by omega)]
  by_cases hr2 : (2 * n : ℤ) < r
  · rw [dotEsymm_of_gt hr2, dotEsymm_of_neg (by omega)]
  set k : ℕ := r.toNat
  have hk : (k : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hkle : k ≤ 2 * n := by omega
  rw [show 2 * (n : ℤ) - r = ((2 * n - k : ℕ) : ℤ) by omega, ← hk]
  let Q : Fin n → Polynomial R := fun i ↦
    (1 + Polynomial.C (x i : R) * Polynomial.X) *
      (1 + Polynomial.C (((x i)⁻¹ : Rˣ) : R) * Polynomial.X)
  have hpair : ∀ i : Fin n, Q i =
      1 + Polynomial.C ((x i : R) + (((x i)⁻¹ : Rˣ) : R)) * Polynomial.X + Polynomial.X ^ 2 :=
    fun i ↦ by
      have hm : Polynomial.C (x i : R) * Polynomial.C (((x i)⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      dsimp only [Q]; rw [map_add]; linear_combination Polynomial.X ^ 2 * hm
  have hdeg2 : ∀ i : Fin n, (Q i).natDegree ≤ 2 := fun i ↦ by
    rw [hpair i]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_X_pow_le 2))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le.trans (by norm_num))
  have hfactor : ∀ (s : Finset (Fin n)),
      Polynomial.reflect (2 * s.card) (∏ i ∈ s, Q i) = ∏ i ∈ s, Q i := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hdeg_s : (∏ i ∈ s, Q i).natDegree ≤ 2 * s.card :=
        (Polynomial.natDegree_prod_le _ _).trans <| by
          calc ∑ i ∈ s, (Q i).natDegree ≤ ∑ _i ∈ s, 2 := Finset.sum_le_sum fun i _ ↦ hdeg2 i
            _ = 2 * s.card := by simp [mul_comm]
      rw [Finset.card_cons, Finset.prod_cons, show 2 * (s.card + 1) = 2 + 2 * s.card by omega,
        Polynomial.reflect_mul _ _ (hdeg2 a) hdeg_s, ih]
      congr 1; rw [hpair a]; ext m; rw [Polynomial.coeff_reflect]
      rcases m with _ | _ | _ | m
      · rw [Polynomial.revAt_le (by omega : 0 ≤ 2)]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      · rw [Polynomial.revAt_le (by omega : 1 ≤ 2)]
      · rw [Polynomial.revAt_le (by omega : 2 ≤ 2)]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega : 2 < m + 3)]
  have hP := hfactor Finset.univ
  simp only [Q, Finset.card_univ, Fintype.card_fin, prod_one_add_mul_inv_eq_sum_dotEsymm] at hP
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff k) hP
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le hkle,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hc
  have hsum_eval : ∀ m ≤ 2 * n,
      (∑ b ∈ Finset.range (2 * n + 1),
        (Polynomial.C (dotEsymm n R b x) * Polynomial.X ^ b).coeff m) = dotEsymm n R m x :=
    fun m hm ↦ by
      rw [Finset.sum_eq_single m (fun b _ hbm ↦ by simp [hbm.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  rw [hsum_eval (2 * n - k) (by omega), hsum_eval k hkle] at hc; exact hc

/-- Center-symmetry of `dotEsymm`: `ė_{n + r}(x) = ė_{n - r}(x)` for all `r : ℤ`. -/
theorem dotEsymm_center_symm (n : ℕ) (r : ℤ) (x : Fin n → Rˣ) :
    dotEsymm n R (n + r) x = dotEsymm n R (n - r) x := by
  have h := dotEsymm_symm n ((n : ℤ) - r) x
  rwa [show 2 * (n : ℤ) - ((n : ℤ) - r) = (n : ℤ) + r by omega] at h

private theorem sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero {n : ℕ} (x : Fin n → Rˣ) (a : Fin n)
    (u : Rˣ) (hu : u = x a ∨ u = (x a)⁻¹) (m : ℤ) :
    ∑ r ∈ Finset.range (2 * n + 1),
      (-1 : R) ^ r * dotEsymm n R r x * ((u ^ (m - r) : Rˣ) : R) = 0 := by
  have heval := congrArg (Polynomial.eval ((u⁻¹ : Rˣ) : R))
    (prod_one_sub_mul_inv_eq_sum_dotEsymm n x)
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ a) (by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X]
    rcases hu with rfl | rfl
    · rw [Units.mul_inv, sub_self, zero_mul]
    · rw [inv_inv, Units.inv_mul, sub_self, mul_zero]), Polynomial.eval_finsetSum] at heval
  have hmul := congrArg (((u ^ m : Rˣ) : R) * ·) heval.symm
  rw [mul_zero, Finset.mul_sum] at hmul
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg,
    show ((u ^ m : Rˣ) : R) * (((-1 : R) ^ r * dotEsymm n R r x) * ((u ^ (-(r : ℤ)) : Rˣ) : R)) =
      (-1 : R) ^ r * dotEsymm n R r x * (((u ^ m : Rˣ) : R) * ((u ^ (-(r : ℤ)) : Rˣ) : R)) by ring,
    ← Units.val_mul, ← zpow_add, sub_eq_add_neg]

private theorem sum_dotEsymm_fold {n N M : ℕ} (x : Fin n → Rˣ) (g : ℤ → R)
    (hM : M ≤ N) (h2n : 2 * n ≤ M + N + 1)
    (hvan : ∑ r ∈ Finset.range (2 * n + 1), (-1 : R) ^ r * dotEsymm n R r x * g r = 0) :
    ∑ s ∈ Finset.range (N + 1), (-1 : R) ^ s *
      (dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s) -
        dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1)) = 0 := by
  have hz : ∀ (r : ℕ) (k : ℤ),
      (-1 : R) ^ r * (((-1 : Rˣ) ^ k : Rˣ) : R) = (((-1 : Rˣ) ^ ((r : ℤ) + k) : Rˣ) : R) :=
    fun r k ↦ by
      rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one]
  have hsign : (((-1 : Rˣ) ^ (M : ℤ) : Rˣ) : R) *
      (∑ s ∈ Finset.range (N + 1), (-1 : R) ^ s *
        (dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s) -
          dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1))) = 0 := by
    rw [Finset.mul_sum]
    let F : ℕ → R := fun r ↦ (-1 : R) ^ r * dotEsymm n R r x * g r
    have hsplit : (∑ s ∈ Finset.range (N + 1), (((-1 : Rˣ) ^ (M : ℤ) : Rˣ) : R) *
        ((-1 : R) ^ s * (dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s) -
          dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1)))) =
      (∑ s ∈ Finset.range (N + 1),
        (((-1 : Rˣ) ^ ((M : ℤ) - s) : Rˣ) : R) * dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s)) +
      (∑ s ∈ Finset.range (N + 1), (((-1 : Rˣ) ^ ((M : ℤ) + s + 1) : Rˣ) : R) *
          dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs1 : (((-1 : Rˣ) ^ (M : ℤ) : Rˣ) : R) * (-1 : R) ^ s =
          (((-1 : Rˣ) ^ ((M : ℤ) - s) : Rˣ) : R) := by
        rw [mul_comm, hz]; congr 1
        rw [show (s : ℤ) + M = ((M : ℤ) - s) + 2 * s by ring, zpow_add, zpow_mul]; simp
      have hs2 : (((-1 : Rˣ) ^ (M : ℤ) : Rˣ) : R) * (-1 : R) ^ s =
          -(((-1 : Rˣ) ^ ((M : ℤ) + s + 1) : Rˣ) : R) := by
        rw [mul_comm, hz, show (s : ℤ) + M = ((M : ℤ) + s + 1) + (-1) by ring, zpow_add]; simp
      linear_combination (dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s)) * hs1 -
        (dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1)) * hs2
    rw [hsplit]
    have hsum1 : (∑ s ∈ Finset.range (N + 1),
        (((-1 : Rˣ) ^ ((M : ℤ) - s) : Rˣ) : R) * dotEsymm n R ((M : ℤ) - s) x * g ((M : ℤ) - s)) =
        ∑ r ∈ Finset.range (M + 1), F r := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1))
        (fun s _ hs ↦ by rw [Finset.mem_range] at hs; rw [dotEsymm_of_neg (by omega), mul_zero,
          zero_mul])]
      refine Finset.sum_nbij' (fun s ↦ M - s) (fun r ↦ M - r)
        (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega))
        (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega))
        (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
        (fun r hr ↦ by rw [Finset.mem_range] at hr; omega) (fun s hs ↦ ?_)
      rw [Finset.mem_range] at hs; have hc : ((M - s : ℕ) : ℤ) = (M : ℤ) - s := by omega
      simp only [F, hc]
      rw [show (((-1 : Rˣ) ^ ((M : ℤ) - s) : Rˣ) : R) = (-1 : R) ^ (M - s) by
        rw [← hc, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]]
    have hsum2 : (∑ s ∈ Finset.range (N + 1), (((-1 : Rˣ) ^ ((M : ℤ) + s + 1) : Rˣ) : R) *
          dotEsymm n R ((M : ℤ) + s + 1) x * g ((M : ℤ) + s + 1)) =
        ∑ r ∈ Finset.Ico (M + 1) (M + N + 2), F r := by
      refine Finset.sum_nbij' (fun s ↦ M + s + 1) (fun r ↦ r - (M + 1))
        (fun s hs ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hs; omega))
        (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
        (fun s _ ↦ by omega) (fun r hr ↦ by rw [Finset.mem_Ico] at hr; omega) (fun s _ ↦ ?_)
      have hc : ((M + s + 1 : ℕ) : ℤ) = (M : ℤ) + s + 1 := by push_cast; ring
      simp only [F, hc]
      rw [show (((-1 : Rˣ) ^ ((M : ℤ) + s + 1) : Rˣ) : R) = (-1 : R) ^ (M + s + 1) by
        rw [← hc, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]]
    rw [hsum1, hsum2, Finset.sum_range_add_sum_Ico _ (by omega),
      ← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ M + N + 2)) (fun r _ hr ↦ by
        have hr' : (2 * n : ℤ) < r := by rw [Finset.mem_range] at hr; omega
        simp only [F, dotEsymm_of_gt hr', mul_zero, zero_mul])]
    exact hvan
  have hunit := congrArg ((((-1 : Rˣ) ^ (-(M : ℤ)) : Rˣ) : R) * ·) hsign
  rw [mul_zero, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_mul] at hunit; exact hunit

/-- Type `Cₙ` annihilation identity (`n + t ≤ N`):
`∑_{s=0}^N (-1)^s (ė_{n+t-s} - ė_{n+t+s+2}) (x_a^{s+1} - x_a^{-(s+1)}) = 0`. -/
theorem dotEsymm_annihilate_C {n N : ℕ} (x : Fin n → Rˣ) (a : Fin n) {t : ℕ}
    (ht : n + t ≤ N) :
    ∑ s ∈ Finset.range (N + 1),
      (-1 : R) ^ s *
        (dotEsymm n R ((n : ℤ) + t - s) x - dotEsymm n R ((n : ℤ) + t + s + 2) x) *
        (((x a ^ ((s + 1 : ℕ) : ℤ) : Rˣ) : R) - ((x a ^ (-((s + 1 : ℕ) : ℤ)) : Rˣ) : R)) = 0 := by
  have h1 := sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a) (Or.inl rfl) ((n : ℤ) + t + 1)
  have h2 := sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a)⁻¹ (Or.inr rfl) ((n : ℤ) + t + 1)
  let g : ℤ → R := fun r ↦
    ((x a ^ ((n : ℤ) + t + 1 - r) : Rˣ) : R) - ((x a ^ (-((n : ℤ) + t + 1 - r)) : Rˣ) : R)
  have hvan : ∑ r ∈ Finset.range (2 * n + 1), (-1 : R) ^ r * dotEsymm n R r x * g r = 0 := by
    have hsub := congrArg₂ (· - ·) h1 h2; rw [sub_zero, ← Finset.sum_sub_distrib] at hsub
    exact (Finset.sum_congr rfl fun r _ ↦ by simp only [g, inv_zpow', mul_sub]).trans hsub
  have hshift := sum_dotEsymm_fold (N := N + 1) (M := n + t) x g (by omega) (by omega) hvan
  simp only [mul_sub, Finset.sum_sub_distrib] at hshift
  have hleft : (∑ s ∈ Finset.range (N + 1 + 1),
      (-1 : R) ^ s * (dotEsymm n R (((n + t : ℕ) : ℤ) - s) x * g (((n + t : ℕ) : ℤ) - s))) =
      ∑ s ∈ Finset.range (N + 1), (-1 : R) ^ s * dotEsymm n R ((n : ℤ) + t - s) x *
        (((x a ^ ((s + 1 : ℕ) : ℤ) : Rˣ) : R) - ((x a ^ (-((s + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
    rw [Finset.sum_range_succ,
      dotEsymm_of_neg (by omega : ((n + t : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) < 0),
      zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one, mul_assoc]
    rw [show (n : ℤ) + t + 1 - ((n : ℤ) + t - s) = (s : ℤ) + 1 by ring]
  have hright : (∑ s ∈ Finset.range (N + 1 + 1),
      (-1 : R) ^ s * (dotEsymm n R (((n + t : ℕ) : ℤ) + s + 1) x *
        g (((n + t : ℕ) : ℤ) + s + 1))) =
      ∑ s ∈ Finset.range (N + 1), (-1 : R) ^ s * dotEsymm n R ((n : ℤ) + t + s + 2) x *
        (((x a ^ ((s + 1 : ℕ) : ℤ) : Rˣ) : R) - ((x a ^ (-((s + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
    rw [Finset.sum_range_succ', show g (((n + t : ℕ) : ℤ) + (0 : ℕ) + 1) = 0 by
      simp only [g, Nat.cast_add, Nat.cast_zero, add_zero, sub_self, neg_zero],
      mul_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℤ) + t + ((s : ℤ) + 1) + 1 = (n : ℤ) + t + s + 2 by ring,
      show (n : ℤ) + t + 1 - ((n : ℤ) + t + s + 2) = -((s : ℤ) + 1) by ring,
      neg_neg, pow_succ]; ring
  rw [hleft, hright, ← Finset.sum_sub_distrib] at hshift
  exact (Finset.sum_congr rfl fun s _ ↦ by ring).trans hshift

/-- Type `Bₙ` annihilation identity (`n + t ≤ N`):
`∑_{s=0}^N (-1)^s (ė_{n+t-s}(u²) + ė_{n+t+s+1}(u²)) (u_a^{2s+1} - u_a^{-(2s+1)}) = 0`. -/
theorem dotEsymm_annihilate_B {n N : ℕ} (u : Fin n → Rˣ) (a : Fin n) {t : ℕ}
    (ht : n + t ≤ N) :
    ∑ s ∈ Finset.range (N + 1),
      (-1 : R) ^ s *
        (dotEsymm n R ((n : ℤ) + t - s) (fun j ↦ u j ^ 2) +
          dotEsymm n R ((n : ℤ) + t + s + 1) (fun j ↦ u j ^ 2)) *
        (((u a ^ ((2 * s + 1 : ℕ) : ℤ) : Rˣ) : R) -
          ((u a ^ (-((2 * s + 1 : ℕ) : ℤ)) : Rˣ) : R)) = 0 := by
  let x : Fin n → Rˣ := fun j ↦ u j ^ 2
  have h1 := congrArg ((u a : R) * ·)
    (sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a) (Or.inl rfl) ((n : ℤ) + t))
  have h2 := congrArg ((((u a)⁻¹ : Rˣ) : R) * ·)
    (sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a)⁻¹ (Or.inr rfl) ((n : ℤ) + t))
  rw [mul_zero, Finset.mul_sum] at h1 h2
  let g : ℤ → R := fun r ↦
    ((u a ^ (2 * ((n : ℤ) + t - r) + 1) : Rˣ) : R) -
      ((u a ^ (-(2 * ((n : ℤ) + t - r) + 1)) : Rˣ) : R)
  have hvan : ∑ r ∈ Finset.range (2 * n + 1), (-1 : R) ^ r * dotEsymm n R r x * g r = 0 := by
    have hsub := congrArg₂ (· - ·) h1 h2; rw [sub_zero, ← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hsub
    have hp1 : ((u a : R) * ((x a ^ ((n : ℤ) + t - r) : Rˣ) : R)) =
        ((u a ^ (2 * ((n : ℤ) + t - r) + 1) : Rˣ) : R) := by
      simp only [x, ← Units.val_mul]; congr 1
      rw [← zpow_natCast (u a) 2, ← zpow_mul, ← zpow_one_add]; congr 1; push_cast; ring
    have hp2 : ((((u a)⁻¹ : Rˣ) : R) * (((x a)⁻¹ ^ ((n : ℤ) + t - r) : Rˣ) : R)) =
        ((u a ^ (-(2 * ((n : ℤ) + t - r) + 1)) : Rˣ) : R) := by
      simp only [x, ← Units.val_mul]; congr 1
      rw [inv_zpow', ← zpow_natCast (u a) 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add]
      congr 1; push_cast; ring
    simp only [g]; rw [← hp1, ← hp2]; ring
  have hfold := sum_dotEsymm_fold (N := N) (M := n + t) x g ht (by omega) hvan
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hfold
  have h2s : ((2 * s + 1 : ℕ) : ℤ) = 2 * (s : ℤ) + 1 := by push_cast; ring
  simp only [g, Nat.cast_add, h2s, x]
  rw [show 2 * ((n : ℤ) + t - ((n : ℤ) + t - s)) + 1 = 2 * (s : ℤ) + 1 by ring,
    show 2 * ((n : ℤ) + t - ((n : ℤ) + t + s + 1)) + 1 = -(2 * (s : ℤ) + 1) by ring, neg_neg]
  ring

/-- Type `Dₙ` annihilation identity (`n + t ≤ N`):
`∑_{s=0}^N (-1)^s (if s = 0 then ė_{n+t} else ė_{n+t-s} + ė_{n+t+s}) (x_a^s + x_a^{-s}) = 0`. -/
theorem dotEsymm_annihilate_D {n N : ℕ} (x : Fin n → Rˣ) (a : Fin n) {t : ℕ}
    (ht : n + t ≤ N) :
    ∑ s ∈ Finset.range (N + 1),
      (-1 : R) ^ s *
        (if s = 0 then dotEsymm n R ((n : ℤ) + t) x
          else dotEsymm n R ((n : ℤ) + t - s) x + dotEsymm n R ((n : ℤ) + t + s) x) *
        (((x a ^ (s : ℤ) : Rˣ) : R) + ((x a ^ (-(s : ℤ)) : Rˣ) : R)) = 0 := by
  have h1 := sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a) (Or.inl rfl) ((n : ℤ) + t)
  have h2 := sum_neg_one_pow_mul_dotEsymm_zpow_eq_zero x a (x a)⁻¹ (Or.inr rfl) ((n : ℤ) + t)
  let g : ℤ → R := fun r ↦
    ((x a ^ ((n : ℤ) + t - r) : Rˣ) : R) + ((x a ^ (-((n : ℤ) + t - r)) : Rˣ) : R)
  have hvan : ∑ r ∈ Finset.range (2 * n + 1), (-1 : R) ^ r * dotEsymm n R r x * g r = 0 := by
    have hadd := congrArg₂ (· + ·) h1 h2; rw [add_zero, ← Finset.sum_add_distrib] at hadd
    exact (Finset.sum_congr rfl fun r _ ↦ by simp only [g, inv_zpow', mul_add]).trans hadd
  have hfold := sum_dotEsymm_fold (N := N) (M := n + t) x g ht (by omega) hvan
  simp only [mul_sub, Finset.sum_sub_distrib] at hfold
  rw [Finset.sum_range_succ' (f := fun s ↦ (-1 : R) ^ s *
      (dotEsymm n R (((n + t : ℕ) : ℤ) - s) x * g (((n + t : ℕ) : ℤ) - s))),
    Finset.sum_range_succ (f := fun s ↦ (-1 : R) ^ s *
      (dotEsymm n R (((n + t : ℕ) : ℤ) + s + 1) x * g (((n + t : ℕ) : ℤ) + s + 1))),
    dotEsymm_of_gt (by omega : (2 * n : ℤ) < ((n + t : ℕ) : ℤ) + N + 1),
    zero_mul, mul_zero, add_zero] at hfold
  rw [Finset.sum_range_succ',
    show (-1 : R) ^ 0 * (if (0 : ℕ) = 0 then dotEsymm n R ((n : ℤ) + t) x
        else dotEsymm n R ((n : ℤ) + t - (0 : ℕ)) x +
          dotEsymm n R ((n : ℤ) + t + (0 : ℕ)) x) *
      (((x a ^ ((0 : ℕ) : ℤ) : Rˣ) : R) + ((x a ^ (-((0 : ℕ) : ℤ)) : Rˣ) : R)) =
      (-1 : R) ^ 0 * (dotEsymm n R (((n + t : ℕ) : ℤ) - (0 : ℕ)) x *
        g (((n + t : ℕ) : ℤ) - (0 : ℕ))) by simp [g],
    show (∑ s ∈ Finset.range N, (-1 : R) ^ (s + 1) *
        (if s + 1 = 0 then dotEsymm n R ((n : ℤ) + t) x
          else dotEsymm n R ((n : ℤ) + t - (s + 1 : ℕ)) x +
            dotEsymm n R ((n : ℤ) + t + (s + 1 : ℕ)) x) *
        (((x a ^ ((s + 1 : ℕ) : ℤ) : Rˣ) : R) + ((x a ^ (-((s + 1 : ℕ) : ℤ)) : Rˣ) : R))) =
      (∑ s ∈ Finset.range N, (-1 : R) ^ (s + 1) *
        (dotEsymm n R (((n + t : ℕ) : ℤ) - (s + 1 : ℕ)) x *
          g (((n + t : ℕ) : ℤ) - (s + 1 : ℕ)))) -
      (∑ s ∈ Finset.range N, (-1 : R) ^ s *
        (dotEsymm n R (((n + t : ℕ) : ℤ) + s + 1) x * g (((n + t : ℕ) : ℤ) + s + 1))) by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, g, Nat.cast_add, Nat.cast_one, pow_succ]
      rw [show (n : ℤ) + t - ((n : ℤ) + t - ((s : ℤ) + 1)) = (s : ℤ) + 1 by ring,
        show (n : ℤ) + t - ((n : ℤ) + t + s + 1) = -((s : ℤ) + 1) by ring, neg_neg,
        show (n : ℤ) + t + ((s : ℤ) + 1) = (n : ℤ) + t + s + 1 by ring]; ring]
  linear_combination hfold

end Basic
end DotEsymm

/-! ## Section 2: Even-Orthogonal `O(2n)` Character (`oEvenCharPoly` and `oEvenCharacter`) -/

section OEvenCharacter

/-- Integral symmetric polynomial for the even-orthogonal `O(2n)` character in `y_j = x_j + x_j⁻¹`:
`bialternantQuotient (fun i ↦ if λ_i + ρ_i = 0 then 1 else chebyshevC |λ_i + ρ_i|)`.
Canonical on `IsSpDominantWeight n lam` (equivalently `λ₀ ≥ ⋯ ≥ λₙ₋₁ ≥ 0`). -/
noncomputable def oEvenCharPoly (n : ℕ) (lam : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient fun i : Fin n ↦
    if lam i + soEvenRho n i = 0 then 1 else chebyshevC (lam i + soEvenRho n i).natAbs

theorem oEvenCharPoly_def (n : ℕ) (lam : Fin n → ℤ) :
    oEvenCharPoly n lam = bialternantQuotient fun i : Fin n ↦
      if lam i + soEvenRho n i = 0 then 1 else chebyshevC (lam i + soEvenRho n i).natAbs := rfl

/-- `WeylCharacter.oEvenCharPoly n lam` is a symmetric multivariate polynomial over `ℤ`. -/
theorem isSymmetric_oEvenCharPoly (n : ℕ) (lam : Fin n → ℤ) :
    (oEvenCharPoly n lam).IsSymmetric := isSymmetric_bialternantQuotient _

/-- The division-free even-orthogonal `O(2n)` character evaluated on torus coordinates
`x : Fin n → Rˣ` over any commutative ring `R`. -/
noncomputable def oEvenCharacter {R : Type*} [CommRing R] (n : ℕ) (lam : Fin n → ℤ)
    (x : Fin n → Rˣ) : R :=
  MvPolynomial.aeval (fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R)) (oEvenCharPoly n lam)

theorem oEvenCharacter_def {R : Type*} [CommRing R] (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ) :
    oEvenCharacter n lam x =
      MvPolynomial.aeval (fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R)) (oEvenCharPoly n lam) := rfl

section OEvenBasic
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Functoriality of `oEvenCharacter` along any ring homomorphism `φ : R →+* S`. -/
theorem map_oEvenCharacter (φ : R →+* S) (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ) :
    φ (oEvenCharacter n lam x) =
      oEvenCharacter n lam (fun j ↦ Units.map φ.toMonoidHom (x j)) := by
  rw [oEvenCharacter_def, oEvenCharacter_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂]
  refine congrArg₂ (fun f g ↦ MvPolynomial.eval₂ f g (oEvenCharPoly n lam)) (by ext; simp)
    (funext fun j ↦ (map_add φ _ _).trans (congrArg (φ (x j : R) + ·) ?_))
  rw [← map_inv (Units.map φ.toMonoidHom)]; rfl

/-- Functoriality of `soOddCharacter` along any ring homomorphism `φ : R →+* S`. -/
theorem map_soOddCharacter (φ : R →+* S) (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ) :
    φ (soOddCharacter n lam x) =
      soOddCharacter n lam (fun j ↦ Units.map φ.toMonoidHom (x j)) := by
  rw [soOddCharacter_def, soOddCharacter_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂]
  refine congrArg₂ (fun f g ↦ MvPolynomial.eval₂ f g (soOddCharPoly n lam)) (by ext; simp)
    (funext fun j ↦ (map_add φ _ _).trans (congrArg (φ (x j : R) + ·) ?_))
  rw [← map_inv (Units.map φ.toMonoidHom)]; rfl

private theorem bialternantQuotient_scale_row {n : ℕ} (f : Fin n → Polynomial ℤ) (k : Fin n)
    (c : ℤ) :
    bialternantQuotient (Function.update f k (Polynomial.C c * f k)) =
      MvPolynomial.C c * bialternantQuotient f := by
  classical refine bialternantQuotient_unique ?_
  rw [← det_bialternantMatrix_eq_mul_alternant, mul_assoc,
    ← det_bialternantMatrix_eq_mul_alternant,
    show bialternantMatrix (Function.update f k (Polynomial.C c * f k)) =
      Matrix.of fun i j ↦ (if i = k then MvPolynomial.C c else 1) * bialternantMatrix f i j by
      ext i j; simp only [bialternantMatrix_apply, Matrix.of_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik], Matrix.det_mul_column, Finset.prod_ite_eq' Finset.univ k]; simp

/-- When `λₙ₋₁ > 0` (`IsSpDominantWeight n lam`), `oEvenCharacter` equals the `soEvenSumPoly`
evaluation. -/
theorem oEvenCharacter_eq_soEvenSumPoly_of_last_pos {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) (hpos : 0 < lam ⟨n - 1, by omega⟩) (x : Fin n → Rˣ) :
    oEvenCharacter n lam x =
      MvPolynomial.aeval (fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R)) (soEvenSumPoly n lam) := by
  rw [oEvenCharacter_def, oEvenCharPoly_def, soEvenSumPoly_def]; congr 2; funext i
  have := hlam.1 (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨n - 1, by omega⟩)
  have := soEvenRho_nonneg n i; rw [ite_eq_right (by omega)]

/-- When `λₙ₋₁ = 0` (`IsSpDominantWeight n lam`), `2 * oEvenCharacter` equals the `soEvenSumPoly`
evaluation. -/
theorem two_mul_oEvenCharacter_eq_soEvenSumPoly_of_last_zero {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) (hzero : lam ⟨n - 1, by omega⟩ = 0) (x : Fin n → Rˣ) :
    2 * oEvenCharacter n lam x =
      MvPolynomial.aeval (fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R)) (soEvenSumPoly n lam) := by
  let k : Fin n := ⟨n - 1, by omega⟩
  let f : Fin n → Polynomial ℤ := fun i ↦
    if lam i + soEvenRho n i = 0 then 1 else chebyshevC (lam i + soEvenRho n i).natAbs
  have hupd : (fun i : Fin n ↦ chebyshevC (lam i + soEvenRho n i).natAbs) =
      Function.update f k (Polynomial.C 2 * f k) := by
    funext i; by_cases hik : i = k
    · subst hik
      have hk0 : lam k + soEvenRho n k = 0 := by simp only [k, hzero, soEvenRho_apply]; omega
      rw [Function.update_self]; dsimp only [f]; rw [ite_eq_left hk0, hk0]; simp
    · have : (i : ℕ) < n - 1 := by
        have := i.isLt; have : (i : ℕ) ≠ n - 1 := fun h ↦ hik (Fin.ext h); omega
      have hne : lam i + soEvenRho n i ≠ 0 := by
        have := hlam.2 i; simp only [soEvenRho_apply]; omega
      rw [Function.update_of_ne hik]; dsimp only [f]; rw [ite_eq_right hne]
  have hpoly : soEvenSumPoly n lam = MvPolynomial.C 2 * oEvenCharPoly n lam := by
    rw [soEvenSumPoly_def, hupd, bialternantQuotient_scale_row, ← oEvenCharPoly_def]
  rw [hpoly, map_mul, MvPolynomial.aeval_C, ← oEvenCharacter_def]; norm_num

/-- At the zero weight, `oEvenCharacter n 0 x = 1`. -/
@[simp]
theorem oEvenCharacter_zero_weight (n : ℕ) (x : Fin n → Rˣ) : oEvenCharacter n 0 x = 1 := by
  have h1 : oEvenCharPoly n 0 = 1 := by
    rw [oEvenCharPoly_def]
    let f : Fin n → Polynomial ℤ := fun i ↦
      if (0 : Fin n → ℤ) i + soEvenRho n i = 0 then 1
      else chebyshevC ((0 : Fin n → ℤ) i + soEvenRho n i).natAbs
    let δ : Fin n → ℕ := fun i ↦ n - 1 - (i : ℕ)
    have hmon : ∀ i : Fin n, (f i).Monic := fun i ↦ by
      simp only [f, Pi.zero_apply, zero_add]; split_ifs with h0
      · exact Polynomial.monic_one
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_pos.mpr h0).ne'
        rw [hk]; exact monic_chebyshevC_succ k
    have hdeg : ∀ i : Fin n, (f i).natDegree = δ i := fun i ↦ by
      simp only [f, δ, Pi.zero_apply, zero_add]; split_ifs with h0
      · rw [Polynomial.natDegree_one]; simp only [soEvenRho_apply] at h0; omega
      · rw [natDegree_chebyshevC]; simp only [soEvenRho_apply]; omega
    have hδ : δ ∈ Fintype.piFinset (fun i : Fin n ↦ (f i).support) :=
      Fintype.mem_piFinset.mpr fun i ↦ by
        rw [Polynomial.mem_support_iff, show δ i = (f i).natDegree from (hdeg i).symm,
          ← Polynomial.leadingCoeff, (hmon i).leadingCoeff]; exact one_ne_zero
    rw [bialternantQuotient_def, Finset.sum_eq_single δ]
    · rw [Finset.prod_eq_one fun i _ ↦ (show δ i = (f i).natDegree from (hdeg i).symm) ▸
        (hmon i).leadingCoeff, one_smul]
      exact bialternantQuotient_unique (by rw [alternantQuotientTerm_mul_alternant, one_mul])
    · intro k hk hne
      by_cases hinj : Function.Injective k
      · exfalso; apply hne; funext i
        have hle (j : Fin n) : k j ≤ δ j :=
          (Polynomial.le_natDegree_of_mem_supp _ ((Fintype.mem_piFinset.mp hk) j)).trans_eq (hdeg j)
        have hge : ∑ j : Fin n, δ j ≤ ∑ j : Fin n, k j :=
          (Finset.sum_le_sum fun j _ ↦ by
            have h := (strictAnti_comp_sort hinj).add_sub_le_nat
              (Fin.le_def.mpr (by dsimp; omega) : j ≤ ⟨n - 1, by have := j.isLt; omega⟩)
            dsimp [δ] at h ⊢; omega).trans_eq
              (Equiv.sum_comp (Tuple.sort fun j ↦ OrderDual.toDual (k j)) k)
        exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp
          (le_antisymm (Finset.sum_le_sum fun j _ ↦ hle j) hge) i (Finset.mem_univ i)
      · rw [alternantQuotientTerm_eq_zero_of_not_injective hinj, smul_zero]
    · exact fun hnot ↦ absurd hδ hnot
  rw [oEvenCharacter_def, h1, map_one]

/-- `oEvenCharacter` is invariant under permuting torus coordinates. -/
theorem oEvenCharacter_comp_perm (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ)
    (σ : Equiv.Perm (Fin n)) : oEvenCharacter n lam (x ∘ σ) = oEvenCharacter n lam x := by
  rw [oEvenCharacter_def, oEvenCharacter_def]
  have hsym := congrArg (MvPolynomial.aeval (fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R)))
    (isSymmetric_oEvenCharPoly n lam σ)
  rw [MvPolynomial.aeval_rename] at hsym; simpa only [Function.comp_def] using hsym

/-- `oEvenCharacter` is invariant under inverting a single torus coordinate `x k ↦ (x k)⁻¹`. -/
theorem oEvenCharacter_inv_coord (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ) (k : Fin n) :
    oEvenCharacter n lam (Function.update x k (x k)⁻¹) = oEvenCharacter n lam x := by
  classical rw [oEvenCharacter_def, oEvenCharacter_def,
    show (fun j : Fin n ↦ ((Function.update x k (x k)⁻¹ j : R) +
      (((Function.update x k (x k)⁻¹ j)⁻¹ : Rˣ) : R))) =
    fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R) from funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [add_comm]
      · simp [Function.update_of_ne hjk]]

/-- `oEvenCharacter` is invariant under inverting all torus coordinates `x ↦ x⁻¹`. -/
theorem oEvenCharacter_inv (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Rˣ) :
    oEvenCharacter n lam (fun j ↦ (x j)⁻¹) = oEvenCharacter n lam x := by
  rw [oEvenCharacter_def, oEvenCharacter_def,
    show (fun j : Fin n ↦ (((x j)⁻¹ : Rˣ) : R) + ((((x j)⁻¹)⁻¹ : Rˣ) : R)) =
      fun j ↦ (x j : R) + (((x j)⁻¹ : Rˣ) : R) from funext fun j ↦ by simp [add_comm]]

/-- **Division-free Weyl character formula for `O(2n)`**: over any commutative ring `R`, for `1 ≤ n`
and `IsSpDominantWeight n lam`,
`(1 + if lam ⟨n - 1, _⟩ = 0 then 1 else 0) * oEvenCharacter n lam x * soEvenWeylDenom n x =
  2 * (soEvenSumMatrix n (lam + soEvenRho n) x).det`. -/
theorem oEvenCharacter_mul_soEvenWeylDenom {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) (x : Fin n → Rˣ) :
    (1 + if lam ⟨n - 1, by omega⟩ = 0 then (1 : R) else 0) * oEvenCharacter n lam x *
        soEvenWeylDenom n x =
      2 * (soEvenSumMatrix n (lam + soEvenRho n) x).det := by
  rw [det_soEvenSumMatrix_eq_aeval_mul_prod, soEvenWeylDenom_eq_prod hn]
  rcases eq_or_lt_of_le (hlam.2 ⟨n - 1, by omega⟩) with h0 | hpos
  · have hz : lam ⟨n - 1, by omega⟩ = 0 := h0.symm
    rw [ite_eq_left hz, show ((1 : R) + 1) * oEvenCharacter n lam x = 2 * oEvenCharacter n lam x by
        ring, two_mul_oEvenCharacter_eq_soEvenSumPoly_of_last_zero hn hlam hz x]; ring
  · rw [ite_eq_right hpos.ne', add_zero, one_mul,
      oEvenCharacter_eq_soEvenSumPoly_of_last_pos hn hlam hpos x]; ring

end OEvenBasic

section OEvenField
variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- When `λₙ₋₁ = 0`, `oEvenCharacter n lam x = soEvenCharacter n lam x`. -/
theorem oEvenCharacter_eq_soEvenCharacter_of_last_zero {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) (hzero : lam ⟨n - 1, by omega⟩ = 0) (x : Fin n → Kˣ) :
    oEvenCharacter n lam x = soEvenCharacter n lam x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hsign : (∏ i : Fin n, (lam i + soEvenRho n i).sign) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨n - 1, by omega⟩) (by
      rw [hzero, zero_add, soEvenRho_apply, show (n : ℤ) - 1 - ((n - 1 : ℕ) : ℤ) = 0 by omega]; rfl)
  rw [soEvenCharacter_def, hsign, Int.cast_zero, zero_mul, zero_mul, add_zero,
    ← two_mul_oEvenCharacter_eq_soEvenSumPoly_of_last_zero hn hlam hzero x]; field_simp

/-- When `λₙ₋₁ > 0` (`n = m + 1`), `oEvenCharacter` is the sum of the two chiral `SO(2n)`
characters at `lam` and `Function.update lam (Fin.last m) (-lam (Fin.last m))`. -/
theorem oEvenCharacter_eq_soEvenCharacter_add_neg_last {m : ℕ} {lam : Fin (m + 1) → ℤ}
    (hlam : IsSpDominantWeight (m + 1) lam) (hpos : 0 < lam (Fin.last m)) (x : Fin (m + 1) → Kˣ) :
    oEvenCharacter (m + 1) lam x =
      soEvenCharacter (m + 1) lam x +
        soEvenCharacter (m + 1) (Function.update lam (Fin.last m) (-lam (Fin.last m))) x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [oEvenCharacter_eq_soEvenSumPoly_of_last_pos (Nat.succ_pos m) hlam hpos x,
    soEvenCharacter_def, soEvenCharacter_def]
  have habs (i : Fin (m + 1)) : (Function.update lam (Fin.last m) (-lam (Fin.last m)) i +
      soEvenRho (m + 1) i).natAbs = (lam i + soEvenRho (m + 1) i).natAbs := by
    by_cases hi : i = Fin.last m <;> simp_all
  have hsign : (∏ i : Fin (m + 1), (Function.update lam (Fin.last m) (-lam (Fin.last m)) i +
      soEvenRho (m + 1) i).sign) = -(∏ i : Fin (m + 1), (lam i + soEvenRho (m + 1) i).sign) := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    simp only [Function.update_self, soEvenRho_apply, Fin.val_last, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, sub_self, add_zero, Int.sign_neg, neg_mul]
  rw [show soEvenSumPoly (m + 1) (Function.update lam (Fin.last m) (-lam (Fin.last m))) =
        soEvenSumPoly (m + 1) lam by simp only [soEvenSumPoly_def, habs],
    show soEvenDiffPoly (m + 1) (Function.update lam (Fin.last m) (-lam (Fin.last m))) =
        soEvenDiffPoly (m + 1) lam by simp only [soEvenDiffPoly_def, habs],
    hsign, Int.cast_neg]; field_simp; ring

/-- Quotient form of the `O(2n)` character formula on `IsSOEvenRegularTorus n x`. -/
theorem oEvenCharacter_eq_div {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) {x : Fin n → Kˣ} (hx : IsSOEvenRegularTorus n x) :
    oEvenCharacter n lam x =
      (if lam ⟨n - 1, by omega⟩ = 0 then (1 : K) else 2) *
        (soEvenSumMatrix n (lam + soEvenRho n) x).det / soEvenWeylDenom n x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hmul := oEvenCharacter_mul_soEvenWeylDenom hn hlam x
  rw [eq_div_iff ((soEvenWeylDenom_ne_zero_iff n x).mpr hx)]
  by_cases hz : lam ⟨n - 1, by omega⟩ = 0
  · simp only [hz, ↓reduceIte, one_mul] at hmul ⊢
    exact mul_left_cancel₀ h2 (by linear_combination hmul)
  · simp only [hz, ↓reduceIte, add_zero, one_mul] at hmul ⊢; exact hmul

end OEvenField
end OEvenCharacter

/-! ## Section 3: Weyl Denominator Product Forms in `(1 - x_i x_j)(x_i - x_j)` Format -/

section WeylDenomProducts
variable {R : Type*} [CommRing R]

private theorem add_inv_sub_add_inv_eq (a b : Rˣ) :
    ((a : R) + ((a⁻¹ : Rˣ) : R)) - ((b : R) + ((b⁻¹ : Rˣ) : R)) =
      -(((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R)) * ((1 - (a : R) * (b : R)) * ((a : R) - (b : R))) := by
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  have hb : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv b
  have h1 : (a : R) * (b : R) * (((a : R) + ((a⁻¹ : Rˣ) : R)) - ((b : R) + ((b⁻¹ : Rˣ) : R))) =
      -((1 - (a : R) * (b : R)) * ((a : R) - (b : R))) := by
    linear_combination (b : R) * ha - (a : R) * hb
  have h2 := congrArg ((((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R)) * ·) h1
  have hab : (((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R)) * ((a : R) * (b : R)) = 1 := by
    linear_combination ((b⁻¹ : Rˣ) : R) * (b : R) * ha + hb
  rw [← mul_assoc, hab, one_mul, mul_neg, ← neg_mul] at h2; exact h2

private theorem prod_Ioi_mul_inv_eq (n : ℕ) (x : Fin n → Rˣ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((x i)⁻¹ : Rˣ) : R) * (((x j)⁻¹ : Rˣ) : R)) =
      ∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((x j)⁻¹ : Rˣ) : R)) =
      ∏ j : Fin n, (((x j)⁻¹ : Rˣ) : R) ^ (Finset.Iio j).card := by
    have hl : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((x j)⁻¹ : Rˣ) : R)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (((x p.2)⁻¹ : Rˣ) : R) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← Finset.prod_filter]; congr 1; ext j; simp
    have hr : (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, (((x j)⁻¹ : Rˣ) : R)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (((x p.2)⁻¹ : Rˣ) : R) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type_right]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hl, ← hr]; refine Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_const]
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← pow_add]; congr 1
  have hc1 : (Finset.Ioi i).card = n - 1 - (i : ℕ) := by
    have h := Finset.card_map (s := Finset.Ioi i) (f := Fin.valEmbedding)
    rw [Fin.map_valEmbedding_Ioi, ← Finset.Ico_add_one_left_eq_Ioo, Nat.card_Ico] at h; omega
  have hc2 : (Finset.Iio i).card = (i : ℕ) := by
    have h := Finset.card_map (s := Finset.Iio i) (f := Fin.valEmbedding)
    rw [Fin.map_valEmbedding_Iio, Nat.card_Iio] at h; exact h.symm
  have := i.isLt; omega

private theorem sum_card_Ioi_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  have hc (i : Fin n) : (Finset.Ioi i).card = n - 1 - (i : ℕ) := by
    have h := Finset.card_map (s := Finset.Ioi i) (f := Fin.valEmbedding)
    rw [Fin.map_valEmbedding_Ioi, ← Finset.Ico_add_one_left_eq_Ioo, Nat.card_Ico] at h; omega
  simp_rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n, Finset.sum_range_reflect (fun k ↦ k) n,
    Finset.sum_range_id, Nat.choose_two_right]

private theorem prod_add_inv_sub_eq_neg_one_pow (n : ℕ) (x : Fin n → Rˣ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (((x i : R) + (((x i)⁻¹ : Rˣ) : R)) - ((x j : R) + (((x j)⁻¹ : Rˣ) : R)))) =
      (-1 : R) ^ n.choose 2 * (∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := by
  have h1 : ∀ i : Fin n, (∏ j ∈ Finset.Ioi i,
      (((x i : R) + (((x i)⁻¹ : Rˣ) : R)) - ((x j : R) + (((x j)⁻¹ : Rˣ) : R)))) =
      (-1 : R) ^ (Finset.Ioi i).card *
        (∏ j ∈ Finset.Ioi i, (((x i)⁻¹ : Rˣ) : R) * (((x j)⁻¹ : Rˣ) : R)) *
        ∏ j ∈ Finset.Ioi i, (1 - (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := fun i ↦ by
    have hent : ∀ j ∈ Finset.Ioi i,
        (((x i : R) + (((x i)⁻¹ : Rˣ) : R)) - ((x j : R) + (((x j)⁻¹ : Rˣ) : R))) =
        (-1 : R) * ((((x i)⁻¹ : Rˣ) : R) * (((x j)⁻¹ : Rˣ) : R)) *
          ((1 - (x i : R) * (x j : R)) * ((x i : R) - (x j : R))) := fun j _ ↦ by
      rw [add_inv_sub_add_inv_eq]; ring
    rw [Finset.prod_congr rfl hent, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_card_Ioi_eq_choose_two, prod_Ioi_mul_inv_eq]

/-- Odd-orthogonal (`Bₙ`) Weyl denominator product form in `(1 - u_i² u_j²)(u_i² - u_j²)` format. -/
theorem soOddWeylDenom_eq_prod_sub_one_sub (n : ℕ) (u : Fin n → Rˣ) :
    soOddWeylDenom n u =
      (-1 : R) ^ n.choose 2 *
        (∏ i : Fin n, ((u i : R) - (((u i)⁻¹ : Rˣ) : R)) * (((u i)⁻¹ : Rˣ) : R) ^ (2 * (n - 1))) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - ((u i ^ 2 : Rˣ) : R) * ((u j ^ 2 : Rˣ) : R)) *
            (((u i ^ 2 : Rˣ) : R) - ((u j ^ 2 : Rˣ) : R)) := by
  rw [soOddWeylDenom_eq_prod]
  simp_rw [show ∀ i : Fin n, (((u i)⁻¹ ^ 2 : Rˣ) : R) = (((u i ^ 2)⁻¹ : Rˣ) : R) from
    fun i ↦ by rw [inv_pow]]
  rw [prod_add_inv_sub_eq_neg_one_pow n (fun i ↦ u i ^ 2),
    show (∏ i : Fin n, ((((u i ^ 2)⁻¹ : Rˣ) : R) ^ (n - 1))) =
      ∏ i : Fin n, (((u i)⁻¹ : Rˣ) : R) ^ (2 * (n - 1)) from
      Finset.prod_congr rfl fun i _ ↦ by rw [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul],
    Finset.prod_mul_distrib]; ring

/-- Symplectic (`Cₙ`) Weyl denominator product form in `(1 - x_i x_j)(x_i - x_j)` format. -/
theorem spWeylDenom_eq_prod_sub_one_sub (n : ℕ) (x : Fin n → Rˣ) :
    spWeylDenom n x =
      (-1 : R) ^ n.choose 2 *
        (∏ i : Fin n, ((x i : R) - (((x i)⁻¹ : Rˣ) : R)) * (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := by
  rw [spWeylDenom_eq_prod, prod_add_inv_sub_eq_neg_one_pow, Finset.prod_mul_distrib]; ring

/-- Even-orthogonal (`Dₙ`) Weyl denominator product form in `(1 - x_i x_j)(x_i - x_j)` format. -/
theorem soEvenWeylDenom_eq_prod_sub_one_sub {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Rˣ) :
    soEvenWeylDenom n x =
      2 * (-1 : R) ^ n.choose 2 * (∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := by
  rw [soEvenWeylDenom_eq_prod hn, prod_add_inv_sub_eq_neg_one_pow]; ring

/-- Ascending-column symmetric Vandermonde determinant with scaling `q : Rˣ`:
`det ((x_i q)^j + (x_i q)^{-j}) = 2 q^{-C(n,2)} (∏ x_i^{-(n-1)}) ∏_{i<j}(1-q² x_i x_j)(x_i-x_j)`. -/
theorem det_soEvenSumMatrix_asc_eq_prod {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Rˣ) (q : Rˣ) :
    (Matrix.of fun i j : Fin n ↦
        (((x i * q) ^ (j : ℕ) : Rˣ) : R) + ((((x i * q)⁻¹) ^ (j : ℕ) : Rˣ) : R)).det =
      2 * ((q ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) *
        (∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - ((q ^ 2 : Rˣ) : R) * (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := by
  have hmat : (Matrix.of fun i j : Fin n ↦
      (((x i * q) ^ (j : ℕ) : Rˣ) : R) + ((((x i * q)⁻¹) ^ (j : ℕ) : Rˣ) : R)) =
      ((soEvenSumMatrix n (soEvenRho n) (fun i ↦ x i * q)).submatrix Fin.revPerm id).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      soEvenSumMatrix_apply, Fin.revPerm_apply, id_eq, soEvenRho_apply, Fin.val_rev]
    rw [show ((n : ℤ) - 1 - ((n - ((j : ℕ) + 1) : ℕ) : ℤ)) = ((j : ℕ) : ℤ) by
      have := j.isLt; omega, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
  rw [hmat, Matrix.det_transpose, Matrix.det_permute, Fin.sign_revPerm, ← soEvenWeylDenom_def,
    soEvenWeylDenom_eq_prod_sub_one_sub hn (fun i ↦ x i * q),
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsign : (((-1 : ℤ) ^ n.choose 2 : ℤ) : R) * (-1 : R) ^ n.choose 2 = 1 := by
    push_cast; rw [← mul_pow]; norm_num
  have hprod1 : (∏ i : Fin n, ((((x i * q)⁻¹ : Rˣ) : R) ^ (n - 1))) =
      (((q⁻¹ : Rˣ) : R) ^ (n * (n - 1))) * ∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1) := by
    simp_rw [mul_inv, Units.val_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (n - 1) n]; rw [mul_comm]
  have hprod2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (1 - ((x i * q : Rˣ) : R) * ((x j * q : Rˣ) : R)) *
        (((x i * q : Rˣ) : R) - ((x j * q : Rˣ) : R))) =
      ((q : R) ^ n.choose 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((q ^ 2 : Rˣ) : R) * (x i : R) * (x j : R)) * ((x i : R) - (x j : R)) := by
    simp_rw [show ∀ i j : Fin n, (1 - ((x i * q : Rˣ) : R) * ((x j * q : Rˣ) : R)) *
        (((x i * q : Rˣ) : R) - ((x j * q : Rˣ) : R)) =
        (q : R) * ((1 - ((q ^ 2 : Rˣ) : R) * (x i : R) * (x j : R)) * ((x i : R) - (x j : R))) from
      fun i j ↦ by simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
      sum_card_Ioi_eq_choose_two]
  have hq : (((q⁻¹ : Rˣ) : R) ^ (n * (n - 1))) * ((q : R) ^ n.choose 2) =
      ((q ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add]
    congr 2
    have : n * (n - 1) = 2 * n.choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    omega
  rw [hprod1, hprod2]
  linear_combination
    (2 * (((q⁻¹ : Rˣ) : R) ^ (n * (n - 1))) * ((q : R) ^ n.choose 2) *
      (∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((q ^ 2 : Rˣ) : R) * (x i : R) * (x j : R)) * ((x i : R) - (x j : R))) * hsign +
    (2 * (∏ i : Fin n, (((x i)⁻¹ : Rˣ) : R) ^ (n - 1)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((q ^ 2 : Rˣ) : R) * (x i : R) * (x j : R)) * ((x i : R) - (x j : R))) * hq

end WeylDenomProducts

end WeylCharacter
