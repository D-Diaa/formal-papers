/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelUnit
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.RingTheory.Cyclotomic.Basic

/-!
# Distribution Identities for Smoothed Siegel Functions

This module proves the horizontal, vertical, and full `l²`-torsion distribution identities for
Siegel functions and smoothed Siegel functions `{}_c g_r(τ)` with exact parity signs.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberTheory.ModularForms.prod_siegelFunction_div_add_natCast`: horizontal
  distribution relation for `TauCeti.ModularForm.siegelFunction`.
* `PaperLib.NumberTheory.ModularForms.prod_smoothedSiegelFunction_horizontal`: horizontal
  `l`-division distribution identity for
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction` with exact sign
  `(-1)^(c(c-1)(l-1)/2)`.
* `PaperLib.NumberTheory.ModularForms.prod_smoothedSiegelFunction_vertical`: vertical
  `l`-division distribution identity for
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction` when `IsCoprime c 6`.
* `PaperLib.NumberTheory.ModularForms.prod_smoothedSiegelFunction_torsion`: full `l²`-torsion
  distribution identity for `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public section

noncomputable section

open Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti.RiemannSurface
open scoped MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.ModularForms

/-! ### Cyclotomic Product and Horizontal Distribution for Siegel Functions -/

private theorem prod_range_one_sub_primitiveRoot_pow_mul {l : ℕ} (hl : 0 < l)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (w : ℂ) :
    ∏ j ∈ Finset.range l, (1 - ζ ^ j * w) = 1 - w ^ l := by
  by_cases hw : w = 0
  · subst hw
    simp [hl.ne']
  · have hnth : Polynomial.nthRootsFinset l (1 : ℂ) = (Finset.range l).image (ζ ^ ·) := by
      ext μ
      rw [Polynomial.mem_nthRootsFinset hl 1, Finset.mem_image]
      constructor
      · intro hμ
        have : NeZero l := ⟨hl.ne'⟩
        obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
        exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · rintro ⟨j, _, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hpoly := congrArg (Polynomial.eval w⁻¹) (Polynomial.X_pow_sub_one_eq_prod hl hζ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C, hnth,
      Finset.prod_image (fun _ hi _ hj e ↦ hζ.injOn_pow hi hj e)] at hpoly
    have hmul : ∏ j ∈ Finset.range l, (1 - ζ ^ j * w) =
        w ^ l * ∏ j ∈ Finset.range l, (w⁻¹ - ζ ^ j) := by
      calc ∏ j ∈ Finset.range l, (1 - ζ ^ j * w)
          = ∏ j ∈ Finset.range l, w * (w⁻¹ - ζ ^ j) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              field_simp [hw]
        _ = (∏ _ ∈ Finset.range l, w) * ∏ j ∈ Finset.range l, (w⁻¹ - ζ ^ j) :=
              Finset.prod_mul_distrib
        _ = w ^ l * ∏ j ∈ Finset.range l, (w⁻¹ - ζ ^ j) := by
              simp [Finset.prod_const, Finset.card_range]
    rw [hmul, ← hpoly, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hw, one_pow]

/-- **Horizontal distribution identity for Siegel functions**: for `l > 0`, `r ∈ ℝ²`, and `τ ∈ ℍ`,
`∏_{j=0}^{l-1} g_{(r₀, (r₁ + j)/l)}(τ) = (-1)^(l-1) exp(π i (l-1)/2 · (r₀ - 1)) g_r(l τ)`. -/
theorem prod_siegelFunction_div_add_natCast (l : ℕ) (hl : 0 < l) (r : Fin 2 → ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ j ∈ Finset.range l, TauCeti.ModularForm.siegelFunction ![r 0, (r 1 + (j : ℝ)) / l] τ =
      (-1 : ℂ) ^ (l - 1) * cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) *
        TauCeti.ModularForm.siegelFunction r ((l : ℂ) * τ) := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hlτ : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl) hτ
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 :=
    TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff.mpr hτ
  have : NeZero l := ⟨hl.ne'⟩
  let ζ : ℂ := TauCeti.Cyclotomic.complexRoot l
  have hζ : IsPrimitiveRoot ζ l := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot
  let q : ℂ := cexp (2 * π * I * τ)
  let W : ℂ := cexp (2 * π * I * (r 0 * τ + (r 1 : ℂ) / l))
  have hw_pos (j : ℕ) :
      cexp (2 * π * I * (r 0 * τ + ((r 1 + (j : ℝ)) / l : ℝ))) = ζ ^ j * W := by
    dsimp [ζ, W]
    rw [TauCeti.Cyclotomic.complexRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw_neg (j : ℕ) :
      cexp (-(2 * π * I * (r 0 * τ + ((r 1 + (j : ℝ)) / l : ℝ)))) = ζ⁻¹ ^ j * W⁻¹ := by
    dsimp [ζ, W]
    rw [TauCeti.Cyclotomic.complexRoot_def, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hWl : W ^ l = cexp (2 * π * I * (r 0 * ((l : ℂ) * τ) + r 1)) := by
    dsimp [W]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp [hl0]
  have hql : q ^ l = cexp (2 * π * I * ((l : ℂ) * τ)) := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ hτ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have h1 : (∏ _ ∈ Finset.range l, -cexp (π * I * bernoulliFun 2 (r 0) * τ)) =
      (-1 : ℂ) ^ (l - 1) * (-cexp (π * I * bernoulliFun 2 (r 0) * ((l : ℂ) * τ))) := by
    rw [Finset.prod_const, Finset.card_range, neg_pow, ← Complex.exp_nat_mul]
    have hsgn : (-1 : ℂ) ^ l = (-1 : ℂ) ^ (l - 1) * (-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
    rw [hsgn]
    have hexp_arg : (l : ℂ) * (π * I * bernoulliFun 2 (r 0) * τ) =
        π * I * bernoulliFun 2 (r 0) * ((l : ℂ) * τ) := by ring
    rw [hexp_arg]
    ring
  have h2 : (∏ j ∈ Finset.range l,
        cexp (π * I * (((r 1 + (j : ℝ)) / l : ℝ) : ℂ) * (r 0 - 1))) =
      cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) *
        cexp (π * I * r 1 * (r 0 - 1)) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hsum_nat : (∑ j ∈ Finset.range l, j) * 2 = l * (l - 1) :=
      Finset.sum_range_id_mul_two l
    have hsum_c : (∑ j ∈ Finset.range l, (j : ℂ)) * 2 = (l : ℂ) * ((l - 1 : ℕ) : ℂ) := by
      have hc : ((∑ j ∈ Finset.range l, j : ℕ) : ℂ) * 2 = ((l * (l - 1) : ℕ) : ℂ) := by
        exact_mod_cast hsum_nat
      simpa [Nat.cast_sum, Nat.cast_mul] using hc
    have hsum_div : (∑ j ∈ Finset.range l, ((r 1 : ℂ) + j) / l) =
        (r 1 : ℂ) + ((l - 1 : ℕ) : ℂ) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hl0]
      linear_combination hsum_c
    calc ∑ j ∈ Finset.range l, π * I * (((r 1 + (j : ℝ)) / l : ℝ) : ℂ) * (r 0 - 1)
        = π * I * (r 0 - 1) * ∑ j ∈ Finset.range l, ((r 1 : ℂ) + j) / l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            push_cast
            ring
      _ = π * I * (r 0 - 1) * ((r 1 : ℂ) + ((l - 1 : ℕ) : ℂ) / 2) := by rw [hsum_div]
      _ = π * I * (((l - 1 : ℕ) : ℂ) / 2) * (r 0 - 1) + π * I * r 1 * (r 0 - 1) := by ring
  have h3 : (∏ j ∈ Finset.range l,
        (1 - cexp (2 * π * I * (r 0 * τ + ((r 1 + (j : ℝ)) / l : ℝ))))) =
      1 - cexp (2 * π * I * (r 0 * ((l : ℂ) * τ) + r 1)) := by
    simp_rw [hw_pos]
    rw [prod_range_one_sub_primitiveRoot_pow_mul hl hζ W, hWl]
  have h4 : (∏ j ∈ Finset.range l, ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
        cexp (2 * π * I * (r 0 * τ + ((r 1 + (j : ℝ)) / l : ℝ))))) =
      ∏' n : ℕ, (1 - cexp (2 * π * I * ((l : ℂ) * τ)) ^ (n + 1) *
        cexp (2 * π * I * (r 0 * ((l : ℂ) * τ) + r 1))) := by
    simp_rw [hw_pos]
    rw [← Multipliable.tprod_finsetProd (fun j _ ↦ TauCeti.multipliable_one_sub_pow_mul hq _)]
    refine tprod_congr fun n ↦ ?_
    have hprod : (∏ j ∈ Finset.range l, (1 - q ^ (n + 1) * (ζ ^ j * W))) =
        1 - (q ^ (n + 1) * W) ^ l := by
      simpa only [mul_assoc, mul_left_comm] using
        prod_range_one_sub_primitiveRoot_pow_mul hl hζ (q ^ (n + 1) * W)
    rw [show q = cexp (2 * π * I * τ) from rfl] at hprod
    rw [hprod, mul_pow, ← pow_mul, mul_comm (n + 1) l, pow_mul, hql, hWl]
  have h5 : (∏ j ∈ Finset.range l, ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
        cexp (-(2 * π * I * (r 0 * τ + ((r 1 + (j : ℝ)) / l : ℝ)))))) =
      ∏' n : ℕ, (1 - cexp (2 * π * I * ((l : ℂ) * τ)) ^ (n + 1) *
        cexp (-(2 * π * I * (r 0 * ((l : ℂ) * τ) + r 1)))) := by
    simp_rw [hw_neg]
    rw [← Multipliable.tprod_finsetProd (fun j _ ↦ TauCeti.multipliable_one_sub_pow_mul hq _)]
    refine tprod_congr fun n ↦ ?_
    have hprod : (∏ j ∈ Finset.range l, (1 - q ^ (n + 1) * (ζ⁻¹ ^ j * W⁻¹))) =
        1 - (q ^ (n + 1) * W⁻¹) ^ l := by
      simpa only [mul_assoc, mul_left_comm] using
        prod_range_one_sub_primitiveRoot_pow_mul hl hζ.inv (q ^ (n + 1) * W⁻¹)
    rw [show q = cexp (2 * π * I * τ) from rfl] at hprod
    rw [hprod, mul_pow, ← pow_mul, mul_comm (n + 1) l, pow_mul, hql, inv_pow, hWl,
      ← Complex.exp_neg]
  rw [h1, h2, h3, h4, h5, TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod r hlτ]
  ring

/-! ### Smoothed Siegel Distribution Laws -/

private theorem not_exists_intCast_smul_vert {c : ℤ} {l : ℕ} (hl : 0 < l)
    {r : Fin 2 → ℝ} (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (k : ℕ) (s : Fin 2 → ℤ) :
    c • ![(r 0 + (k : ℝ)) / l, r 1] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have h0 : (c : ℝ) * ((r 0 + (k : ℝ)) / l) = (s 0 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 0
  have h1 : (c : ℝ) * r 1 = (s 1 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1
  have h0' : (c : ℝ) * r 0 = ((s 0 * (l : ℤ) - c * (k : ℤ) : ℤ) : ℝ) := by
    have hmul := congrArg (· * (l : ℝ)) h0
    rw [mul_assoc, div_mul_cancel₀ _ hl0] at hmul
    push_cast
    linarith
  refine hcr ![s 0 * (l : ℤ) - c * (k : ℤ), s 1] ?_
  ext i
  fin_cases i
  · simpa [Pi.smul_apply, zsmul_eq_mul] using h0'
  · simpa [Pi.smul_apply, zsmul_eq_mul] using h1

private theorem not_exists_intCast_smul_neg_swap {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (s : Fin 2 → ℤ) :
    c • ![r 1, -r 0] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  refine hcr ![-s 1, s 0] ?_
  ext i
  fin_cases i
  · have h1 := congrFun hs 1
    dsimp at h1 ⊢
    rw [zsmul_eq_mul] at h1 ⊢
    push_cast
    linarith
  · have h0 := congrFun hs 0
    dsimp at h0 ⊢
    rw [zsmul_eq_mul] at h0 ⊢
    exact h0

private theorem not_exists_intCast_smul_horiz {c : ℤ} {l : ℕ} (hl : 0 < l)
    {r : Fin 2 → ℝ} (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (j : ℕ) (s : Fin 2 → ℤ) :
    c • ![r 0, (r 1 + (j : ℝ)) / l] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have h0 : (c : ℝ) * r 0 = (s 0 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 0
  have h1 : (c : ℝ) * ((r 1 + (j : ℝ)) / l) = (s 1 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1
  have h1' : (c : ℝ) * r 1 = ((s 1 * (l : ℤ) - c * (j : ℤ) : ℤ) : ℝ) := by
    have hmul := congrArg (· * (l : ℝ)) h1
    rw [mul_assoc, div_mul_cancel₀ _ hl0] at hmul
    push_cast
    linarith
  refine hcr ![s 0, s 1 * (l : ℤ) - c * (j : ℤ)] ?_
  ext i
  fin_cases i
  · simpa [Pi.smul_apply, zsmul_eq_mul] using h0
  · simpa [Pi.smul_apply, zsmul_eq_mul] using h1'

private theorem smoothedSiegelFunction_neg {c : ℤ} (hc6 : IsCoprime c 6) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    smoothedSiegelFunction c (-r) τ = smoothedSiegelFunction c r τ := by
  let z : ℍ := ⟨τ, hτ⟩
  have hcr_neg : ∀ s : Fin 2 → ℤ, c • (-r) ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hcr (-s) (by
      ext i
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrArg Neg.neg (congrFun hs i))
  have hsmul := smoothedSiegelFunction_smul hc6 (-r) hcr_neg (-1 : SL(2, ℤ)) z
  have hact : ((-1 : SL(2, ℤ)) • z : ℍ) = z := by
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, sl2zToPSL2R_neg, map_one, one_smul]
  have hvec : (-r) ᵥ* ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = r := by
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hact, hvec] at hsmul
  exact hsmul

private theorem prod_neg_one_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (-1 : ℂ) ^ f i = (-1 : ℂ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private theorem mod_bijOn_range {c : ℤ} {l : ℕ} (hl : 0 < l) (hcl : Nat.Coprime c.natAbs l) :
    let φ : ℕ → ℕ := fun j ↦ (c * (j : ℤ) % l).toNat
    (Finset.range l).image φ = Finset.range l ∧
      Set.InjOn φ (Finset.range l) := by
  intro φ
  have hlZ : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr hl
  have hlt (j : ℕ) : φ j < l := by
    dsimp [φ]
    have hnonneg : 0 ≤ c * (j : ℤ) % l := Int.emod_nonneg _ hlZ.ne'
    have hltZ : c * (j : ℤ) % l < l := Int.emod_lt_of_pos _ hlZ
    omega
  have hinj : Set.InjOn φ (Finset.range l) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    have hnonneg₁ : 0 ≤ c * (j₁ : ℤ) % l := Int.emod_nonneg _ hlZ.ne'
    have hnonneg₂ : 0 ≤ c * (j₂ : ℤ) % l := Int.emod_nonneg _ hlZ.ne'
    have heqZ : c * (j₁ : ℤ) % l = c * (j₂ : ℤ) % l := by
      have h := congrArg Int.ofNat hEq
      dsimp [φ] at h
      omega
    have hdvd_mul : (l : ℤ) ∣ c * ((j₁ : ℤ) - j₂) := by
      have h1 := Int.emod_add_mul_ediv (c * (j₁ : ℤ)) l
      have h2 := Int.emod_add_mul_ediv (c * (j₂ : ℤ)) l
      refine ⟨c * (j₁ : ℤ) / l - c * (j₂ : ℤ) / l, ?_⟩
      linarith
    have hcopZ : IsCoprime (l : ℤ) c := Int.isCoprime_iff_nat_coprime.mpr hcl.symm
    obtain ⟨t, ht⟩ := hcopZ.dvd_of_dvd_mul_left hdvd_mul
    have ht0 : t = 0 := by nlinarith
    subst ht0
    omega
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦
    Finset.mem_range.mpr (hlt j)) (by rw [Finset.card_image_of_injOn hinj]), hinj⟩

/-- **Horizontal distribution identity for smoothed Siegel functions**: for `c : ℤ`, `l > 0`
coprime to `c`, `r ∈ ℝ²` with `c r ∉ ℤ²`, and `τ ∈ ℍ`,
`∏_{j=0}^{l-1} {}_c g_{(r₀, (r₁ + j)/l)}(τ) = (-1)^(c(c-1)(l-1)/2) · {}_c g_r(l τ)`. -/
theorem prod_smoothedSiegelFunction_horizontal (c : ℤ) (l : ℕ) (hl : 0 < l)
    (hcl : Nat.Coprime c.natAbs l) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ j ∈ Finset.range l, smoothedSiegelFunction c ![r 0, (r 1 + (j : ℝ)) / l] τ =
      (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c r ((l : ℂ) * τ) := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hlZ : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hl.ne'
  have hlτ : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl) hτ
  let φ : ℕ → ℕ := fun j ↦ (c * (j : ℤ) % l).toNat
  let q : ℕ → ℤ := fun j ↦ c * (j : ℤ) / l
  obtain ⟨himg, hinj⟩ := mod_bijOn_range hl hcl
  have hφ_eq (j : ℕ) : (φ j : ℤ) = c * (j : ℤ) % l :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hlZ)
  have hdiv_eq (j : ℕ) : (l : ℤ) * q j + φ j = c * (j : ℤ) := by
    rw [hφ_eq, add_comm]
    exact Int.emod_add_mul_ediv (c * (j : ℤ)) l
  have hsum_q : 2 * ∑ j ∈ Finset.range l, q j = (c - 1) * ((l : ℤ) - 1) := by
    have hsum_φ : ∑ j ∈ Finset.range l, (φ j : ℤ) = ∑ j ∈ Finset.range l, (j : ℤ) := by
      have h := Finset.sum_image (f := fun j : ℕ ↦ (j : ℤ)) (g := φ) (s := Finset.range l)
        fun x hx y hy hxy ↦ hinj hx hy hxy
      rw [himg] at h
      exact h.symm
    have hsum_mul : (l : ℤ) * ∑ j ∈ Finset.range l, q j =
        (c - 1) * ∑ j ∈ Finset.range l, (j : ℤ) := by
      have hcomb : ∑ j ∈ Finset.range l, ((l : ℤ) * q j + φ j) =
          ∑ j ∈ Finset.range l, c * (j : ℤ) :=
        Finset.sum_congr rfl fun j _ ↦ hdiv_eq j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_φ] at hcomb
      linarith
    have hsum_nat : (∑ j ∈ Finset.range l, j) * 2 = l * (l - 1) :=
      Finset.sum_range_id_mul_two l
    have hsum_Z : (∑ j ∈ Finset.range l, (j : ℤ)) * 2 = (l : ℤ) * ((l : ℤ) - 1) := by
      have hZ : ((∑ j ∈ Finset.range l, j : ℕ) : ℤ) * 2 = ((l * (l - 1) : ℕ) : ℤ) := by
        exact_mod_cast hsum_nat
      simpa [Nat.cast_sum, Nat.cast_mul, Int.ofNat_sub hl] using hZ
    have h2l : (l : ℤ) * (2 * ∑ j ∈ Finset.range l, q j) =
        (l : ℤ) * ((c - 1) * ((l : ℤ) - 1)) := by
      calc (l : ℤ) * (2 * ∑ j ∈ Finset.range l, q j)
          = 2 * ((l : ℤ) * ∑ j ∈ Finset.range l, q j) := by ring
        _ = 2 * ((c - 1) * ∑ j ∈ Finset.range l, (j : ℤ)) := by rw [hsum_mul]
        _ = (c - 1) * ((∑ j ∈ Finset.range l, (j : ℤ)) * 2) := by ring
        _ = (c - 1) * ((l : ℤ) * ((l : ℤ) - 1)) := by rw [hsum_Z]
        _ = (l : ℤ) * ((c - 1) * ((l : ℤ) - 1)) := by ring
    exact mul_left_cancel₀ hlZ h2l
  have hden_factor (j : ℕ) :
      TauCeti.ModularForm.siegelFunction (c • ![r 0, (r 1 + (j : ℝ)) / l]) τ =
        (-1 : ℂ) ^ q j * cexp (π * I * (q j : ℂ) * c * r 0) *
          TauCeti.ModularForm.siegelFunction ![(c • r) 0, ((c • r) 1 + (φ j : ℝ)) / l] τ := by
    have hvec : c • ![r 0, (r 1 + (j : ℝ)) / l] =
        ![(c • r) 0, ((c • r) 1 + (φ j : ℝ)) / l] + fun i ↦ ((![0, q j] i : ℤ) : ℝ) := by
      ext i
      fin_cases i
      · simp [Pi.smul_apply, zsmul_eq_mul]
      · dsimp
        rw [zsmul_eq_mul, zsmul_eq_mul]
        have hd : (c : ℝ) * (j : ℝ) = (l : ℝ) * (q j : ℝ) + (φ j : ℝ) := by
          exact_mod_cast (hdiv_eq j).symm
        field_simp [hlR]
        linarith
    rw [hvec, TauCeti.ModularForm.siegelFunction_add_intCast _ ![0, q j] hτ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add, Pi.smul_apply, zsmul_eq_mul]
    refine congrArg (· * _) (congrArg _ (congrArg cexp ?_))
    push_cast
    ring
  have hden_prod :
      (∏ j ∈ Finset.range l,
          TauCeti.ModularForm.siegelFunction (c • ![r 0, (r 1 + (j : ℝ)) / l]) τ) =
        (-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) *
          cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) *
          ((-1 : ℂ) ^ (l - 1) *
            cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)) *
            TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ)) := by
    simp_rw [hden_factor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hsgn : (∏ j ∈ Finset.range l, (-1 : ℂ) ^ q j) =
        (-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) :=
      prod_neg_one_zpow (Finset.range l) q
    have hexp : (∏ j ∈ Finset.range l, cexp (π * I * (q j : ℂ) * c * r 0)) =
        cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    have hsiegel : (∏ j ∈ Finset.range l,
          TauCeti.ModularForm.siegelFunction ![(c • r) 0, ((c • r) 1 + (φ j : ℝ)) / l] τ) =
        (-1 : ℂ) ^ (l - 1) * cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)) *
          TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ) := by
      have hreidx := Finset.prod_image
        (f := fun k : ℕ ↦ TauCeti.ModularForm.siegelFunction ![(c • r) 0, ((c • r) 1 + k) / l] τ)
        (g := φ) (s := Finset.range l) fun x hx y hy hxy ↦ hinj hx hy hxy
      rw [himg] at hreidx
      rw [← hreidx]
      exact prod_siegelFunction_div_add_natCast l hl (c • r) hτ
    rw [hsgn, hexp, hsiegel]
  conv_lhs => simp only [smoothedSiegelFunction_def]
  rw [Finset.prod_div_distrib, Finset.prod_pow,
    prod_siegelFunction_div_add_natCast l hl r hτ, hden_prod]
  have hdvd_diff : (2 : ℤ) ∣ ((l : ℤ) - 1) * (1 - c ^ 2) := by
    rcases Int.even_or_odd c with hc_even | hc_odd
    · have hc2 : 2 ∣ c.natAbs := by
        obtain ⟨k, hk⟩ := hc_even
        exact ⟨k.natAbs, by omega⟩
      have hl_odd : l % 2 = 1 := by
        by_contra h
        have hl2 : 2 ∣ l := by omega
        have := Nat.dvd_gcd hc2 hl2
        rw [hcl] at this
        omega
      refine dvd_mul_of_dvd_left ⟨((l / 2 : ℕ) : ℤ), by omega⟩ _
    · obtain ⟨k, hk⟩ := hc_odd
      refine dvd_mul_of_dvd_right ⟨-2 * k * (k + 1), ?_⟩ _
      rw [hk]
      ring
  obtain ⟨d, hd⟩ := hdvd_diff
  have hexp_diff :
      cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) ^ (c.natAbs ^ 2) /
        (cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) *
          cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1))) =
        (-1 : ℂ) ^ d := by
    have hq_c : ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) =
        ((c : ℂ) - 1) * ((l : ℂ) - 1) / 2 := by
      have hq' : (2 : ℂ) * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) =
          ((c : ℂ) - 1) * ((l : ℂ) - 1) := by
        exact_mod_cast hsum_q
      linear_combination hq' / 2
    have hl1_c : ((l - 1 : ℕ) : ℂ) = (l : ℂ) - 1 := by
      rw [Nat.cast_sub hl, Nat.cast_one]
    have hc2_c : (c.natAbs : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    have hd_c : (d : ℂ) = ((l : ℂ) - 1) / 2 * (1 - (c : ℂ) ^ 2) := by
      have hd' : (2 : ℂ) * (d : ℂ) = ((l : ℂ) - 1) * (1 - (c : ℂ) ^ 2) := by
        exact_mod_cast hd.symm
      linear_combination hd' / 2
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
    have harg : ((c.natAbs ^ 2 : ℕ) : ℂ) * (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) -
        (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0 +
          π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)) =
        (d : ℂ) * (π * I) := by
      simp only [Pi.smul_apply, zsmul_eq_mul]
      push_cast
      rw [hc2_c, ← Int.cast_sum, hq_c, hl1_c, hd_c]
      ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hsgn_tot :
      (((-1 : ℂ) ^ (l - 1)) ^ (c.natAbs ^ 2) * (-1 : ℂ) ^ d) /
        ((-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) * (-1 : ℂ) ^ (l - 1)) =
        (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) := by
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    have hc2_Z : ((c.natAbs ^ 2 : ℕ) : ℤ) = c ^ 2 := by exact_mod_cast Int.natAbs_sq c
    simp_rw [← zpow_natCast (-1 : ℂ)]
    rw [← zpow_natCast ((-1 : ℂ) ^ ((l - 1 : ℕ) : ℤ)), ← _root_.zpow_mul, hc2_Z,
      ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_sub₀ hne]
    congr 1
    have htot2 : 2 * (((l - 1 : ℕ) : ℤ) * c ^ 2 + d -
        (∑ j ∈ Finset.range l, q j + ((l - 1 : ℕ) : ℤ))) = c * (c - 1) * ((l : ℤ) - 1) := by
      have hl1_Z : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := Int.ofNat_sub hl
      have hd2 : 2 * d = ((l : ℤ) - 1) * (1 - c ^ 2) := hd.symm
      rw [hl1_Z]
      linear_combination hd2 - hsum_q
    have hdiv := congrArg (· / 2) htot2
    rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hdiv
    exact hdiv
  have hsgn1 : (-1 : ℂ) ^ (l - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsgnq : (-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hexp1 : cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) ≠ 0 :=
    Complex.exp_ne_zero _
  have hexp2 : cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hG2 : TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ) ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hcr hlτ
  calc (((-1 : ℂ) ^ (l - 1) * cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) *
          TauCeti.ModularForm.siegelFunction r ((l : ℂ) * τ)) ^ (c.natAbs ^ 2)) /
        ((-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) *
          cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) *
          ((-1 : ℂ) ^ (l - 1) *
            cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)) *
            TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ)))
      = (((-1 : ℂ) ^ (l - 1)) ^ (c.natAbs ^ 2) /
          ((-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) * (-1 : ℂ) ^ (l - 1))) *
          (cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * ((r 0 : ℂ) - 1)) ^ (c.natAbs ^ 2) /
            (cexp (π * I * ((∑ j ∈ Finset.range l, q j : ℤ) : ℂ) * c * r 0) *
              cexp (π * I * (((l - 1 : ℕ) : ℂ) / 2) * (((c • r) 0 : ℂ) - 1)))) *
          (TauCeti.ModularForm.siegelFunction r ((l : ℂ) * τ) ^ (c.natAbs ^ 2) /
            TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ)) := by
          rw [mul_pow, mul_pow]
          field_simp [hsgn1, hsgnq, hexp1, hexp2, hG2]
    _ = ((((-1 : ℂ) ^ (l - 1)) ^ (c.natAbs ^ 2) * (-1 : ℂ) ^ d) /
          ((-1 : ℂ) ^ (∑ j ∈ Finset.range l, q j) * (-1 : ℂ) ^ (l - 1))) *
          (TauCeti.ModularForm.siegelFunction r ((l : ℂ) * τ) ^ (c.natAbs ^ 2) /
            TauCeti.ModularForm.siegelFunction (c • r) ((l : ℂ) * τ)) := by
          rw [hexp_diff]; ring
    _ = (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction c r ((l : ℂ) * τ) := by
          rw [hsgn_tot, ← smoothedSiegelFunction_def]

/-- **Vertical distribution identity for smoothed Siegel functions**: for `c : ℤ` coprime to `6`,
`l > 0` coprime to `c`, `r ∈ ℝ²` with `c r ∉ ℤ²`, and `τ ∈ ℍ`,
`∏_{k=0}^{l-1} {}_c g_{((r₀ + k)/l, r₁)}(τ) = (-1)^(c(c-1)(l-1)/2) · {}_c g_r(τ / l)`. -/
theorem prod_smoothedSiegelFunction_vertical {c : ℤ} (hc6 : IsCoprime c 6)
    {l : ℕ} (hl : 0 < l) (hcl : Nat.Coprime c.natAbs l) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ k ∈ Finset.range l, smoothedSiegelFunction c ![(r 0 + (k : ℝ)) / l, r 1] τ =
      (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c r (τ / l) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  let τ' : ℂ := -1 / τ
  have hτ' : 0 < τ'.im := by
    dsimp [τ']
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ0)
  have hτ_eq : τ = -1 / τ' := by
    dsimp [τ']
    field_simp [hτ0]
  let ψ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else l - k
  have hψ_lt (k : ℕ) (hk : k ∈ Finset.range l) : ψ k ∈ Finset.range l := by
    rw [Finset.mem_range] at hk ⊢
    dsimp [ψ]
    split_ifs <;> omega
  have hψ_inv (k : ℕ) (hk : k ∈ Finset.range l) : ψ (ψ k) = k := by
    rw [Finset.mem_range] at hk
    dsimp [ψ]
    split_ifs <;> omega
  have hterm (k : ℕ) (hk : k ∈ Finset.range l) :
      smoothedSiegelFunction c ![(r 0 + (k : ℝ)) / l, r 1] τ =
        smoothedSiegelFunction c ![r 1, (-r 0 + (ψ k : ℝ)) / l] τ' := by
    rw [hτ_eq, smoothedSiegelFunction_apply_neg_one_div hc6 _
      (not_exists_intCast_smul_vert hl hcr k) hτ']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [ψ, neg_div]
    · have hvec : ![r 1, -((r 0 + (k : ℝ)) / l)] =
          ![r 1, (-r 0 + ((ψ k : ℕ) : ℝ)) / l] + fun i ↦ ((![0, -1] i : ℤ) : ℝ) := by
        ext i
        fin_cases i
        · simp
        · dsimp [ψ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Nat.cast_sub hk.le]
          push_cast
          field_simp [hlR]
          ring
      have hcr_hor : ∀ s : Fin 2 → ℤ,
          c • ![r 1, (-r 0 + ((ψ k : ℕ) : ℝ)) / l] ≠ fun i ↦ (s i : ℝ) := by
        simpa using not_exists_intCast_smul_horiz hl (not_exists_intCast_smul_neg_swap hcr) (ψ k)
      rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ hcr_hor hτ']
  rw [Finset.prod_congr rfl hterm]
  have hreidx : (∏ k ∈ Finset.range l,
        smoothedSiegelFunction c ![r 1, (-r 0 + (ψ k : ℝ)) / l] τ') =
      ∏ j ∈ Finset.range l, smoothedSiegelFunction c ![r 1, (-r 0 + (j : ℝ)) / l] τ' :=
    Finset.prod_nbij' (fun k ↦ ψ k) (fun j ↦ ψ j) hψ_lt hψ_lt hψ_inv hψ_inv fun _ _ ↦ rfl
  have hhor := prod_smoothedSiegelFunction_horizontal c l hl hcl ![r 1, -r 0]
    (not_exists_intCast_smul_neg_swap hcr) hτ'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hhor
  rw [hreidx, hhor]
  have hτ_div : 0 < (τ / (l : ℂ)).im := by
    simpa [Complex.div_natCast_im] using div_pos hτ (Nat.cast_pos.mpr hl)
  have hdiv_eq : (l : ℂ) * τ' = -1 / (τ / l) := by
    dsimp [τ']
    field_simp [hl0, hτ0]
  rw [hdiv_eq, smoothedSiegelFunction_apply_neg_one_div hc6 _
    (not_exists_intCast_smul_neg_swap hcr) hτ_div]
  have hneg_vec : ![![r 1, -r 0] 1, -![r 1, -r 0] 0] = -r := by
    ext i
    fin_cases i <;> simp
  rw [hneg_vec, smoothedSiegelFunction_neg hc6 r hcr hτ_div]

/-- **Full `l²`-torsion distribution identity for smoothed Siegel functions**: for `c : ℤ`
coprime to `6`, `l > 0` coprime to `c`, `r ∈ ℝ²` with `c r ∉ ℤ²`, and `τ ∈ ℍ`,
`∏_{k=0}^{l-1} ∏_{j=0}^{l-1} {}_c g_{((r₀ + k)/l, (r₁ + j)/l)}(τ) =
  (-1)^(c(c-1)(l-1)/2) · {}_c g_r(τ)`. -/
theorem prod_smoothedSiegelFunction_torsion {c : ℤ} (hc6 : IsCoprime c 6)
    {l : ℕ} (hl : 0 < l) (hcl : Nat.Coprime c.natAbs l) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ k ∈ Finset.range l, ∏ j ∈ Finset.range l,
        smoothedSiegelFunction c ![(r 0 + (k : ℝ)) / l, (r 1 + (j : ℝ)) / l] τ =
      (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c r τ := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hinner (k : ℕ) (_ : k ∈ Finset.range l) :
      (∏ j ∈ Finset.range l,
          smoothedSiegelFunction c ![(r 0 + (k : ℝ)) / l, (r 1 + (j : ℝ)) / l] τ) =
        (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction c ![(r 0 + (k : ℝ)) / l, r 1] ((l : ℂ) * τ) := by
    simpa using prod_smoothedSiegelFunction_horizontal c l hl hcl ![(r 0 + (k : ℝ)) / l, r 1]
      (not_exists_intCast_smul_vert hl hcr k) hτ
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  have hlτ : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl) hτ
  rw [prod_smoothedSiegelFunction_vertical hc6 hl hcl r hcr hlτ, mul_div_cancel_left₀ _ hl0]
  set E : ℤ := c * (c - 1) * ((l : ℤ) - 1) / 2
  have heven_mul : Even (E * (l : ℤ)) := by
    rcases Nat.even_or_odd l with hl_even | hl_odd
    · exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (by
        obtain ⟨m, hm⟩ := hl_even
        exact ⟨m, by omega⟩) E)
    · obtain ⟨m, hm⟩ := hl_odd
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self c
      have h4 : 2 * (2 * (k * m)) = c * (c - 1) * ((l : ℤ) - 1) := by
        have hmZ : ((l : ℤ) - 1) = 2 * m := by omega
        rw [hmZ, hk]
        ring
      have hE_eq : E = 2 * (k * m) := by
        dsimp [E]
        have h := congrArg (· / 2) h4
        rw [Int.mul_ediv_cancel_left _ (by norm_num)] at h
        exact h.symm
      rw [hE_eq]
      exact ⟨k * m * l, by ring⟩
  have hpow_one : ((-1 : ℂ) ^ E) ^ l = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    exact heven_mul.neg_one_zpow
  rw [hpow_one, one_mul]

/-! ### Non-Degenerate Sign and Non-Constant Unit Witnesses -/

/-- Concrete sign witness at `c = 7`, `l = 2`: the distribution sign exponent `7·6·1/2 = 21` is
odd, giving `-1 ≠ 1`. -/
private theorem smoothedSiegel_levelTwo_sign_witness :
    (-1 : ℂ) ^ ((7 : ℤ) * (7 - 1) * ((2 : ℤ) - 1) / 2) = -1 ∧ (-1 : ℂ) ≠ 1 := by
  norm_num

/-- Non-constant witness for `smoothedSiegelUnit`: at level `Γ(2)` with `c = 5` and
`r = ![1 / 2, 0]`, the resulting modular unit has vanishing order `-2 ≠ 0` at the cusp `∞`, hence
is non-constant on `X(2)`. -/
private theorem smoothedSiegelUnit_nonconstant_witness :
    ∃ (hr : ∀ s : Fin 2 → ℤ, ![(1 / 2 : ℝ), 0] ≠ fun i ↦ (s i : ℝ))
      (hcr : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 / 2 : ℝ), 0] ≠ fun i ↦ (s i : ℝ))
      (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ,
        smoothedSiegelFunction 5 ![(1 / 2 : ℝ), 0] ↑(γ • τ) =
          smoothedSiegelFunction 5 ![(1 / 2 : ℝ), 0] τ),
      let u := smoothedSiegelUnit hr hcr hinv
      let X := ((CongruenceSubgroup.Gamma 2).map sl2zToPSL2R).CompactifiedQuotient
      MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp
          (TauCeti.cuspDatumInftyGamma 2).cuspOrbit) (u : MeromorphicFunction X) =
        ((-2 : ℤ) : WithTop ℤ) ∧
        (∀ a : ℂ, (u : MeromorphicFunction X) ≠ algebraMap ℂ (MeromorphicFunction X) a) ∧
        ∃ x y : X, (u : MeromorphicFunction X) x ≠ (u : MeromorphicFunction X) y := by
  have hr : ∀ s : Fin 2 → ℤ, ![(1 / 2 : ℝ), 0] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (1 / 2 : ℝ) = (s 0 : ℝ) := congrFun hs 0
    have h0Z : (1 : ℤ) = 2 * s 0 := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 0 : ℝ))
    omega
  have hcr : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 / 2 : ℝ), 0] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (5 : ℝ) * (1 / 2 : ℝ) = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 0
    have h0Z : (5 : ℤ) = 2 * s 0 := by exact_mod_cast (by linarith : (5 : ℝ) = 2 * (s 0 : ℝ))
    omega
  have hinv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ,
      smoothedSiegelFunction 5 ![(1 / 2 : ℝ), 0] ↑(γ • τ) =
        smoothedSiegelFunction 5 ![(1 / 2 : ℝ), 0] τ := by
    intro γ hγ τ
    have hvec : ![(1 / 2 : ℝ), 0] = fun i ↦ ((![1, 0] i : ℤ) : ℝ) / (2 : ℕ) := by
      ext i
      fin_cases i <;> norm_num
    rw [hvec]
    exact smoothedSiegelFunction_smul_of_mem_Gamma (by decide : IsCoprime (5 : ℤ) 6)
      ![1, 0] (by rintro ⟨⟨k₀, hk₀⟩, -⟩; norm_num at hk₀; omega) hγ τ
  refine ⟨hr, hcr, hinv, ?_⟩
  let u := smoothedSiegelUnit hr hcr hinv
  let X := ((CongruenceSubgroup.Gamma 2).map sl2zToPSL2R).CompactifiedQuotient
  let D := TauCeti.cuspDatumInftyGamma 2
  obtain ⟨k, hk_ord, hk_real⟩ :=
    order_ofCusp_smoothedSiegelUnit hr hcr hinv 1 D (by simp [D])
  have hk_val : k = -2 := by
    have h1 : Int.fract (((![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = 1 / 2 := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
      simp only [Matrix.cons_val_zero]
      rw [Int.fract_eq_self.mpr (by norm_num)]
    have h2 : Int.fract ((((5 : ℤ) • ![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = 1 / 2 := by
      have hvec : (((5 : ℤ) • ![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) ᵥ*
          ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
          1 / 2 + ((2 : ℤ) : ℝ) := by
        simp [zsmul_eq_mul]
        norm_num
      rw [hvec, Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num)]
    rw [h1, h2, bernoulliFun_two] at hk_real
    have hW : D.width = 2 := by simp [D]
    rw [hW] at hk_real
    have hkR : (k : ℝ) = (-2 : ℤ) := by
      push_cast
      linarith [hk_real]
    exact Int.cast_injective hkR
  have hord : MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
      (u : MeromorphicFunction X) = ((-2 : ℤ) : WithTop ℤ) := by
    rw [hk_ord, hk_val]
  refine ⟨hord, ?_, ?_⟩
  · intro a ha
    by_cases ha0 : a = 0
    · rw [ha0, map_zero] at ha
      exact Units.ne_zero u ha
    · have h0 := MeromorphicFunction.order_algebraMap
        (x := Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) ha0
      rw [← ha, hord] at h0
      exact absurd (WithTop.coe_injective h0) (by decide)
  · refine ⟨Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit,
        Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ UpperHalfPlane.I), ?_⟩
    have hpole : (u : MeromorphicFunction X)
        (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) = ∞ := by
      rw [← MeromorphicFunction.order_neg_iff, hord]
      exact WithTop.coe_lt_zero.mpr (by norm_num)
    have hfin : (u : MeromorphicFunction X)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ UpperHalfPlane.I)) =
        ((smoothedSiegelFunction 5 ![(1 / 2 : ℝ), 0] UpperHalfPlane.I : ℂ) : OnePoint ℂ) :=
      coe_smoothedSiegelUnit hr hcr hinv UpperHalfPlane.I
    rw [hpole, hfin]
    exact (OnePoint.coe_ne_infty _).symm

end PaperLib.NumberTheory.ModularForms
