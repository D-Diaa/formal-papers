/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.Predual
public import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import PaperLib.Analysis.VonNeumannAlgebra.FactorType
import PaperLib.Analysis.VonNeumannAlgebra.NormalState
import PaperLib.Analysis.VonNeumannAlgebra.ProperlyInfiniteHalving

/-!
# Polar Decomposition and Vector Representations of Normal Functionals

This module establishes (under standard Lean axioms) three structural representation theorems for
ultraweakly ($\sigma$-weakly) continuous linear functionals on a concrete von Neumann algebra
`M : VonNeumannAlgebra H`:

1. **Sakai's polar decomposition** (`PaperLib.VonNeumannAlgebra.exists_polar_decomposition`): every
   `φ : VonNeumannAlgebra.Predual M` factors as `φ.toStrongDual T = ψ (T * v)` for a
   `VonNeumannAlgebra.NormalPositiveFunctional M` `ψ` with `ψ 1 = (‖φ‖ : ℂ)` and an element
   `v : M` with `‖v‖ ≤ 1`.
2. **Positive `ℓ²`-vector-series representation**
   (`PaperLib.VonNeumannAlgebra.exists_positive_vectorSeries_of_normalPositiveFunctional`): every
   `ψ : VonNeumannAlgebra.NormalPositiveFunctional M` is represented by a single square-summable
   sequence `ξ : lp (fun _ : ℕ ↦ H) 2` via `ψ T = ∑' n, ⟪ξ n, (T : H →L[ℂ] H) (ξ n)⟫_ℂ` with
   `‖ξ‖ ^ 2 = (ψ 1).re`.
3. **Single-vector realization for properly infinite commutants**
   (`PaperLib.VonNeumannAlgebra.exists_vector_eq_of_isProperlyInfinite_commutant`): when
   `M.commutant.IsProperlyInfinite`, every `ψ : VonNeumannAlgebra.NormalPositiveFunctional M` is a
   single vector functional `ψ T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ`.

## Main results

* `PaperLib.VonNeumannAlgebra.exists_polar_decomposition`
* `PaperLib.VonNeumannAlgebra.exists_positive_vectorSeries_of_normalPositiveFunctional`
* `PaperLib.VonNeumannAlgebra.exists_vector_eq_of_isProperlyInfinite_commutant`

## References

* S. Sakai, *$C^*$-Algebras and $W^*$-Algebras*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Vol. 60, Springer, 1971/1998, Theorem 1.14.4, DOI `10.1007/978-3-642-61993-9`.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapters II–III and V,
  DOI `10.1007/978-1-4612-6188-9`.
* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
  Academic Press / AMS, 1986/1997, Section 7.2, DOI `10.1090/gsm/016`.
* Ş.-V. Strătilă and L. Zsidó, *Lectures on von Neumann Algebras*, Cambridge University Press,
  2019, DOI `10.1017/9781108654975`.
-/

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace InnerProduct lp NNReal

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

universe u

section PolarHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_of_nonneg_vna {M : VonNeumannAlgebra H} {x : M} (hx : 0 ≤ x) :
    IsSelfAdjoint x :=
  Subtype.ext (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Subtype.coe_le_coe.mpr hx)).isSelfAdjoint.star_eq

private lemma norm_one_le_one_vna (M : VonNeumannAlgebra H) : ‖(1 : M)‖ ≤ 1 := by
  change ‖(ContinuousLinearMap.id ℂ H)‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp

private lemma isPositive_of_opNorm_le_one_of_map_one {M : VonNeumannAlgebra H}
    (f : StrongDual ℂ M) (hfn : ‖f‖ ≤ 1) (hf1 : f 1 = 1) {x : M} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hx_sa : IsSelfAdjoint x := isSelfAdjoint_of_nonneg_vna hx
  set a : ℝ := (f x).re
  set b : ℝ := (f x).im
  have h1norm : ‖(1 : M)‖ ≤ 1 := norm_one_le_one_vna M
  have him : b = 0 := by
    by_contra hb
    set s : ℝ := (‖x‖ ^ 2 + 1) / (2 * b)
    let y : M := x + ((s : ℂ) * Complex.I) • 1
    have hst : star y * y = x * x + ((s ^ 2 : ℝ) : ℂ) • 1 := by
      let c : ℂ := (s : ℂ) * Complex.I
      have hc : star c = -c := by simp [c, Complex.conj_ofReal]
      have hcc : star c * c = ((s ^ 2 : ℝ) : ℂ) := by
        rw [hc]
        calc -((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
            = -((s : ℂ) ^ 2 * (Complex.I * Complex.I)) := by ring
          _ = -((s : ℂ) ^ 2 * (-1)) := by rw [Complex.I_mul_I]
          _ = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hy_star : star y = x + star c • 1 := by
        dsimp [y, c]; rw [star_add, star_smul, hx_sa.star_eq, star_one]; rfl
      calc star y * y
          = (x + star c • 1) * (x + c • 1) := by dsimp [y, c]; rw [hy_star]; rfl
        _ = x * x + x * (c • 1) + (star c • 1) * x + (star c • 1) * (c • 1) := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = x * x + c • x + star c • x + (star c * c) • 1 := by
            rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm,
              one_mul, smul_smul]
        _ = x * x + ((c + star c) • x + (star c * c) • 1) := by
            rw [add_smul]; abel
        _ = x * x + ((s ^ 2 : ℝ) : ℂ) • 1 := by
            rw [hcc, hc, add_neg_cancel, zero_smul, zero_add]
    have hynorm : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + s ^ 2 := by
      have hstar : ‖y‖ * ‖y‖ = ‖star y * y‖ := (CStarRing.norm_star_mul_self (x := y)).symm
      rw [sq, hstar, hst]
      calc ‖x * x + ((s ^ 2 : ℝ) : ℂ) • (1 : M)‖
          ≤ ‖x * x‖ + ‖((s ^ 2 : ℝ) : ℂ) • (1 : M)‖ := norm_add_le _ _
        _ ≤ ‖x‖ * ‖x‖ + ‖((s ^ 2 : ℝ) : ℂ)‖ * ‖(1 : M)‖ :=
            add_le_add (norm_mul_le x x) (norm_smul_le _ _)
        _ ≤ ‖x‖ ^ 2 + s ^ 2 * 1 := by
            rw [← sq ‖x‖, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1norm (sq_nonneg s))
        _ = ‖x‖ ^ 2 + s ^ 2 := by ring
    have hfy : f y = (a : ℂ) + ((b + s : ℝ) : ℂ) * Complex.I := by
      dsimp [y]
      rw [map_add, map_smul, hf1, smul_eq_mul, mul_one]
      apply Complex.ext <;> simp [a, b]
    have hfy_sq : ‖f y‖ ^ 2 = a ^ 2 + (b + s) ^ 2 := by
      rw [hfy, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hfy_le : ‖f y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hle : ‖f y‖ ≤ 1 * ‖y‖ :=
        (f.le_opNorm y).trans (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))
      rw [one_mul] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have hquad : a ^ 2 + b ^ 2 + 2 * b * s + s ^ 2 ≤ ‖x‖ ^ 2 + s ^ 2 := by
      have h1 : a ^ 2 + (b + s) ^ 2 ≤ ‖x‖ ^ 2 + s ^ 2 := (hfy_sq.symm.trans_le hfy_le).trans hynorm
      linarith
    have hbs : 2 * b * s = ‖x‖ ^ 2 + 1 := by
      dsimp [s]
      field_simp [hb]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hre : 0 ≤ a := by
    set t : ℝ := (‖x‖ + 1)⁻¹
    have ht_pos : 0 < t := by positivity
    have htx_nonneg : (0 : H →L[ℂ] H) ≤ (t : ℂ) • (x : H →L[ℂ] H) := by
      have hx0 : (0 : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) := Subtype.coe_le_coe.mpr hx
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hx0).smul_of_nonneg
          (Complex.zero_le_real.mpr ht_pos.le))
    have htx_norm : ‖(t : ℂ) • (x : H →L[ℂ] H)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      change t * ‖x‖ ≤ 1
      dsimp [t]
      rw [inv_mul_le_one₀ (by positivity)]
      linarith
    have htx_le_one : (t : ℂ) • (x : H →L[ℂ] H) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ htx_nonneg).mp htx_norm
    have hsub_nonneg : (0 : H →L[ℂ] H) ≤ 1 - (t : ℂ) • (x : H →L[ℂ] H) := sub_nonneg.mpr htx_le_one
    have hsub_le_one : 1 - (t : ℂ) • (x : H →L[ℂ] H) ≤ 1 := sub_le_self 1 htx_nonneg
    have hsub_norm : ‖(1 : M) - (t : ℂ) • x‖ ≤ 1 := by
      change ‖(1 : H →L[ℂ] H) - (t : ℂ) • (x : H →L[ℂ] H)‖ ≤ 1
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hsub_nonneg).mpr hsub_le_one
    have hfsub : f ((1 : M) - (t : ℂ) • x) = ((1 - t * a : ℝ) : ℂ) := by
      rw [map_sub, hf1, map_smul, smul_eq_mul]
      apply Complex.ext <;> simp [a, b, him]
    have hle1 : |1 - t * a| ≤ 1 := by
      have h := (f.le_opNorm ((1 : M) - (t : ℂ) • x)).trans
        (mul_le_mul hfn hsub_norm (norm_nonneg _) zero_le_one)
      rw [hfsub, Complex.norm_real, Real.norm_eq_abs, one_mul] at h
      exact h
    have hta : 0 ≤ t * a := by linarith [(abs_le.mp hle1).2]
    exact nonneg_of_mul_nonneg_right hta ht_pos
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

private lemma exists_norm_one_unitBall_apply_eq_one {M : VonNeumannAlgebra H}
    (φ₁ : _root_.VonNeumannAlgebra.Predual M) (hφ₁ : ‖φ₁‖ = 1) :
    ∃ w : M, ‖w‖ ≤ 1 ∧ φ₁.toStrongDual w = 1 := by
  let K : Set (Ultraweak M) := {x : Ultraweak M | ‖x.toElem‖ ≤ 1}
  have himg : Ultraweak.toUltraweakCLM M '' K =
      TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) := by
    ext A
    simp only [Set.mem_image, K, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      exact ⟨x.toElem.1, ⟨x.toElem.2, hx1⟩, rfl⟩
    · rintro ⟨T, ⟨hTM, hT1⟩, rfl⟩
      exact ⟨Ultraweak.ofElem ⟨T, hTM⟩, hT1, rfl⟩
  have hK_cpt : IsCompact K := by
    rw [Ultraweak.isInducing_toUltraweakCLM.isCompact_iff, himg]
    exact M.isCompact_image_ultraweakOfCLM_inter_closedBall 0 1
  have hK_ne : K.Nonempty := ⟨Ultraweak.ofElem 0, by simp [K]⟩
  have hcont : ContinuousOn (fun x : Ultraweak M ↦ ‖φ₁.toStrongDual x.toElem‖) K :=
    (continuous_norm.comp φ₁.isUltraweakContinuous).continuousOn
  obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
  have hw₀_le : ‖φ₁.toStrongDual w₀.toElem‖ ≤ 1 := by
    have h := (φ₁.toStrongDual.le_opNorm w₀.toElem).trans
      (mul_le_mul (le_of_eq hφ₁) hw₀K (norm_nonneg _) zero_le_one)
    simpa using h
  have hw₀_ge : 1 ≤ ‖φ₁.toStrongDual w₀.toElem‖ := by
    by_contra hlt
    push Not at hlt
    have hbound : ‖φ₁‖ ≤ ‖φ₁.toStrongDual w₀.toElem‖ := by
      refine φ₁.toStrongDual.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : M := (‖x‖⁻¹ : ℂ) • x
        have hx₁K : Ultraweak.ofElem x₁ ∈ K := by
          simp only [K, Set.mem_ofPred_eq, x₁]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxn.le,
            inv_mul_cancel₀ hxn.ne']
        have hmax := isMaxOn_iff.mp hw₀_max (Ultraweak.ofElem x₁) hx₁K
        change ‖φ₁.toStrongDual x₁‖ ≤ ‖φ₁.toStrongDual w₀.toElem‖ at hmax
        have hx₁_val : ‖φ₁.toStrongDual x₁‖ = ‖x‖⁻¹ * ‖φ₁.toStrongDual x‖ := by
          dsimp [x₁]
          rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real]
          congr 1
          exact congrArg Inv.inv (Real.norm_of_nonneg hxn.le)
        rw [hx₁_val, inv_mul_le_iff₀ hxn, mul_comm ‖x‖ _] at hmax
        exact hmax
    linarith
  have hw₀_norm : ‖φ₁.toStrongDual w₀.toElem‖ = 1 := le_antisymm hw₀_le hw₀_ge
  let c : ℂ := star (φ₁.toStrongDual w₀.toElem)
  refine ⟨c • w₀.toElem, ?_, ?_⟩
  · dsimp [c]
    rw [norm_smul, Complex.norm_conj, hw₀_norm, one_mul]
    exact hw₀K
  · rw [map_smul, smul_eq_mul]
    dsimp [c]
    rw [Complex.conj_mul', hw₀_norm, Complex.ofReal_one, one_pow]

private lemma norm_modulus_add_unit_mul_one_sub_le_one {M : VonNeumannAlgebra H}
    {A : M} (hA0 : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖A + z • (1 - A)‖ ≤ 1 := by
  have hA0' : (0 : H →L[ℂ] H) ≤ (A : H →L[ℂ] H) := Subtype.coe_le_coe.mpr hA0
  have hA1' : ‖(A : H →L[ℂ] H)‖ ≤ 1 := hA1
  have hAA : (A : H →L[ℂ] H) * (A : H →L[ℂ] H) ≤ (A : H →L[ℂ] H) :=
    CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hA0' hA1'
  have hdiff0 : (0 : H →L[ℂ] H) ≤ (A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H) :=
    sub_nonneg.mpr hAA
  have hzre : 0 ≤ 2 - 2 * z.re := by linarith [Complex.re_le_norm z]
  have hsmul0 : (0 : H →L[ℂ] H) ≤ ((2 - 2 * z.re : ℝ) : ℂ) •
      ((A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hdiff0).smul_of_nonneg
        (Complex.zero_le_real.mpr hzre))
  have hAz_eq : star ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) *
      ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) +
      ((2 - 2 * z.re : ℝ) : ℂ) • ((A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H)) = 1 := by
    have hAsa : star (A : H →L[ℂ] H) = (A : H →L[ℂ] H) :=
      congrArg Subtype.val (isSelfAdjoint_of_nonneg_vna hA0).star_eq
    have h1sa : star (1 : H →L[ℂ] H) = 1 := star_one _
    have hzz : star z * z = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
    have hzadd : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    let B : H →L[ℂ] H := 1 - (A : H →L[ℂ] H)
    have hAB : (A : H →L[ℂ] H) * B = (A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by
      dsimp [B]; rw [mul_sub, mul_one]
    have hBA : B * (A : H →L[ℂ] H) = (A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by
      dsimp [B]; rw [sub_mul, one_mul]
    have hBsa : star B = B := by dsimp [B]; rw [star_sub, h1sa, hAsa]
    have hLHS : star ((A : H →L[ℂ] H) + z • B) * ((A : H →L[ℂ] H) + z • B) =
        (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + (z + star z) • ((A : H →L[ℂ] H) * B) + B * B := by
      calc star ((A : H →L[ℂ] H) + z • B) * ((A : H →L[ℂ] H) + z • B)
          = ((A : H →L[ℂ] H) + star z • B) * ((A : H →L[ℂ] H) + z • B) := by
            rw [star_add, star_smul, hAsa, hBsa]
        _ = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + (A : H →L[ℂ] H) * (z • B) +
              (star z • B) * (A : H →L[ℂ] H) + (star z • B) * (z • B) := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + z • ((A : H →L[ℂ] H) * B) +
              star z • (B * (A : H →L[ℂ] H)) + (star z * z) • (B * B) := by
            rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + (z + star z) • ((A : H →L[ℂ] H) * B) +
              B * B := by
            rw [hzz, one_smul, hBA, ← hAB, add_assoc ((A : H →L[ℂ] H) * (A : H →L[ℂ] H)),
              ← add_smul]
    have hsum1 : (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + (2 : ℂ) • ((A : H →L[ℂ] H) * B) +
        B * B = 1 := by
      simp only [B, two_smul, mul_sub, sub_mul, mul_one, one_mul]; abel
    calc star ((A : H →L[ℂ] H) + z • B) * ((A : H →L[ℂ] H) + z • B) +
          ((2 - 2 * z.re : ℝ) : ℂ) • ((A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H))
        = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) +
            ((z + star z) • ((A : H →L[ℂ] H) * B) +
              ((2 - 2 * z.re : ℝ) : ℂ) • ((A : H →L[ℂ] H) * B)) + B * B := by
          rw [hLHS, ← hAB]; abel
      _ = (A : H →L[ℂ] H) * (A : H →L[ℂ] H) + (2 : ℂ) • ((A : H →L[ℂ] H) * B) + B * B := by
          rw [← add_smul, hzadd, show ((2 * z.re : ℝ) : ℂ) + ((2 - 2 * z.re : ℝ) : ℂ) = 2 by
            push_cast; ring]
      _ = 1 := hsum1
  have hle1 : star ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) *
      ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) ≤ 1 := by
    calc star ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) *
          ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H)))
        ≤ star ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) *
            ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))) +
            ((2 - 2 * z.re : ℝ) : ℂ) • ((A : H →L[ℂ] H) - (A : H →L[ℂ] H) * (A : H →L[ℂ] H)) :=
          le_add_of_nonneg_right hsmul0
      _ = 1 := hAz_eq
  have hnorm_sq : ‖(A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hle1
  change ‖(A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H))‖ ≤ 1
  nlinarith [norm_nonneg ((A : H →L[ℂ] H) + z • (1 - (A : H →L[ℂ] H)))]

private lemma norm_le_one_of_mul_star_mul_eq_self {M : VonNeumannAlgebra H} {u : M}
    (hu : u * star u * u = u) : ‖u‖ ≤ 1 := by
  let e : M := star u * u
  have he_star : star e = e := by simp [e]
  have he_idem : e * e = e := by
    calc e * e = star u * (u * star u * u) := by simp only [e, mul_assoc]
      _ = star u * u := by rw [hu]
  have he_norm : ‖e‖ ≤ 1 := by
    have hsq : ‖e‖ * ‖e‖ = ‖e‖ := by
      calc ‖e‖ * ‖e‖ = ‖star e * e‖ := (CStarRing.norm_star_mul_self (x := e)).symm
        _ = ‖e * e‖ := by rw [he_star]
        _ = ‖e‖ := by rw [he_idem]
    nlinarith [norm_nonneg e]
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self]
    exact he_norm
  nlinarith [norm_nonneg u]

private lemma apply_left_orth_part_eq_zero {M : VonNeumannAlgebra H}
    (φ₁ : _root_.VonNeumannAlgebra.Predual M) (hφ₁ : ‖φ₁‖ = 1)
    {u : M} (hu : u * star u * u = u) (hφu : φ₁.toStrongDual u = 1) (y : M) :
    φ₁.toStrongDual ((1 - u * star u) * y * (1 - star u * u)) = 0 := by
  let e : M := star u * u
  let f : M := u * star u
  let z : M := (1 - f) * y * (1 - e)
  change φ₁.toStrongDual z = 0
  have he_idem : e * e = e := by
    calc e * e = star u * (u * star u * u) := by simp only [e, mul_assoc]
      _ = e := by rw [hu]
  have he_sa : star e = e := by simp [e]
  have hfu : f * u = u := hu
  have huf_star : star u * (1 - f) = 0 := by
    have h1 : star u * f = star u := by
      have h := congrArg star hu
      simpa [star_mul, mul_assoc, f] using h
    rw [mul_sub, mul_one, h1, sub_self]
  have huz : star u * z = 0 := by
    dsimp [z]
    rw [← mul_assoc, ← mul_assoc, huf_star, zero_mul, zero_mul]
  have hz_idem : z * (1 - e) = z := by
    have h1e : (1 - e) * (1 - e) = 1 - e := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, he_idem]
      abel
    dsimp [z]
    rw [mul_assoc, h1e]
  have hnorm_le : ∀ t : ℂ, ‖t‖ * ‖z‖ ≤ 1 → ‖u + t • z‖ ≤ 1 := fun t ht ↦ by
    change ‖(u : H →L[ℂ] H) + t • (z : H →L[ℂ] H)‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    have horth : ⟪(u : H →L[ℂ] H) ξ, t • (z : H →L[ℂ] H) ξ⟫_ℂ = 0 := by
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp]
      change t * ⟪ξ, ((star u * z : M) : H →L[ℂ] H) ξ⟫_ℂ = 0
      rw [huz, ZeroMemClass.coe_zero, zero_apply, inner_zero_right, mul_zero]
    have hu_sq : ‖(u : H →L[ℂ] H) ξ‖ ^ 2 = ‖(e : H →L[ℂ] H) ξ‖ ^ 2 := by
      apply Complex.ofReal_injective
      simp_rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      have hee : star (e : H →L[ℂ] H) * (e : H →L[ℂ] H) = (e : H →L[ℂ] H) :=
        congrArg Subtype.val (show star e * e = e by rw [he_sa, he_idem])
      calc ⟪ξ, (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) ξ⟫_ℂ
          = ⟪ξ, (e : H →L[ℂ] H) ξ⟫_ℂ := rfl
        _ = ⟪ξ, (star (e : H →L[ℂ] H) * (e : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hee]
        _ = ⟪(e : H →L[ℂ] H) ξ, (e : H →L[ℂ] H) ξ⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
    have hz_eq : (z : H →L[ℂ] H) ξ = (z : H →L[ℂ] H) (((1 - e : M) : H →L[ℂ] H) ξ) := by
      rw [← mul_apply_eq_comp]
      exact congrArg (fun a : M ↦ (a : H →L[ℂ] H) ξ) hz_idem.symm
    have htz_sq : ‖t • (z : H →L[ℂ] H) ξ‖ ^ 2 ≤ ‖((1 - e : M) : H →L[ℂ] H) ξ‖ ^ 2 := by
      rw [norm_smul, hz_eq]
      have h1 : ‖t‖ * ‖(z : H →L[ℂ] H) (((1 - e : M) : H →L[ℂ] H) ξ)‖ ≤
          ‖((1 - e : M) : H →L[ℂ] H) ξ‖ := by
        calc ‖t‖ * ‖(z : H →L[ℂ] H) (((1 - e : M) : H →L[ℂ] H) ξ)‖
            ≤ ‖t‖ * (‖z‖ * ‖((1 - e : M) : H →L[ℂ] H) ξ‖) := by
              gcongr; exact (z : H →L[ℂ] H).le_opNorm _
          _ = (‖t‖ * ‖z‖) * ‖((1 - e : M) : H →L[ℂ] H) ξ‖ := by ring
          _ ≤ 1 * ‖((1 - e : M) : H →L[ℂ] H) ξ‖ := by gcongr
          _ = ‖((1 - e : M) : H →L[ℂ] H) ξ‖ := one_mul _
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h1
    have he_orth : ⟪(e : H →L[ℂ] H) ξ, ((1 - e : M) : H →L[ℂ] H) ξ⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      have h0 : star e * (1 - e) = 0 := by rw [he_sa, mul_sub, mul_one, he_idem, sub_self]
      change ⟪ξ, ((star e * (1 - e) : M) : H →L[ℂ] H) ξ⟫_ℂ = 0
      rw [h0, ZeroMemClass.coe_zero, zero_apply, inner_zero_right]
    have hsum_sq : ‖(e : H →L[ℂ] H) ξ‖ ^ 2 + ‖((1 - e : M) : H →L[ℂ] H) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      have hsplit : (e : H →L[ℂ] H) ξ + ((1 - e : M) : H →L[ℂ] H) ξ = ξ := by
        change (e : H →L[ℂ] H) ξ + (ξ - (e : H →L[ℂ] H) ξ) = ξ
        abel
      simp_rw [sq]
      rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ he_orth, hsplit]
    have hadd_sq : ‖((u : H →L[ℂ] H) + t • (z : H →L[ℂ] H)) ξ‖ ^ 2 =
        ‖(u : H →L[ℂ] H) ξ‖ ^ 2 + ‖t • (z : H →L[ℂ] H) ξ‖ ^ 2 := by
      rw [add_apply, smul_apply]
      simp_rw [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
    nlinarith [norm_nonneg (((u : H →L[ℂ] H) + t • (z : H →L[ℂ] H)) ξ), norm_nonneg ξ]
  by_contra hc
  let s : ℝ := (‖z‖ + 1)⁻¹
  have hs_pos : 0 < s := by positivity
  let phase : ℂ := star (φ₁.toStrongDual z) / (‖φ₁.toStrongDual z‖ : ℂ)
  let t : ℂ := (s : ℂ) * phase
  have hphase_norm : ‖phase‖ = 1 := by
    simp [phase, norm_ne_zero_iff.mpr hc]
  have ht_norm : ‖t‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hphase_norm, mul_one]
  have htz : ‖t‖ * ‖z‖ ≤ 1 := by
    rw [ht_norm]
    dsimp [s]
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have hle1 : ‖φ₁.toStrongDual (u + t • z)‖ ≤ 1 := by
    have h1 := (φ₁.toStrongDual.le_opNorm (u + t • z)).trans
      (mul_le_mul_of_nonneg_right (le_of_eq hφ₁) (norm_nonneg _))
    change ‖φ₁.toStrongDual (u + t • z)‖ ≤ 1 * ‖u + t • z‖ at h1
    rw [one_mul] at h1
    exact h1.trans (hnorm_le t htz)
  have hval : φ₁.toStrongDual (u + t • z) = ((1 + s * ‖φ₁.toStrongDual z‖ : ℝ) : ℂ) := by
    rw [map_add, map_smul, hφu, smul_eq_mul]
    dsimp [t, phase]
    rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle1
  have hpos : 0 < s * ‖φ₁.toStrongDual z‖ := mul_pos hs_pos (norm_pos_iff.mpr hc)
  linarith

private lemma apply_right_range_orth_eq_zero {M : VonNeumannAlgebra H}
    (φ₁ : _root_.VonNeumannAlgebra.Predual M) (hφ₁ : ‖φ₁‖ = 1)
    {u : M} (hu : u * star u * u = u) (hφu : φ₁.toStrongDual u = 1) (y : M) :
    φ₁.toStrongDual ((u * star u) * y * (1 - star u * u)) = 0 := by
  let e : M := star u * u
  let b : M := star u * y * (1 - e)
  have hub : u * b = (u * star u) * y * (1 - e) := by
    dsimp [b]; simp only [mul_assoc]
  rw [← hub]
  have he_idem : e * e = e := by
    calc e * e = star u * (u * star u * u) := by simp only [e, mul_assoc]
      _ = e := by rw [hu]
  have he_sa : star e = e := by simp [e]
  have hue : u * e = u := by
    have h := congrArg (fun a : M ↦ star a) hu
    have hsu : star u * u * star u = star u := by
      simpa [star_mul, mul_assoc] using h
    have h2 : u * (star u * u) = u := by
      have h' := congrArg star hsu
      simpa [star_mul, mul_assoc] using h'
    exact h2
  have hbe : b * e = 0 := by
    have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem, sub_self]
    dsimp [b]; rw [mul_assoc (star u * y), h1e, mul_zero]
  have he_starb : e * star b = 0 := by
    have h := congrArg star hbe
    simpa [star_mul, he_sa] using h
  have hu_norm : ‖u‖ ≤ 1 := norm_le_one_of_mul_star_mul_eq_self hu
  have he_norm : ‖e‖ ≤ 1 := by
    have hsq : ‖e‖ * ‖e‖ = ‖e‖ := by
      calc ‖e‖ * ‖e‖ = ‖star e * e‖ := (CStarRing.norm_star_mul_self (x := e)).symm
        _ = ‖e * e‖ := by rw [he_sa]
        _ = ‖e‖ := by rw [he_idem]
    nlinarith [norm_nonneg e]
  by_contra hc
  let ε : ℝ := ‖φ₁.toStrongDual (u * b)‖ / (‖b‖ ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos (norm_pos_iff.mpr hc) (by positivity)
  let t : ℂ := (ε : ℂ) * (star (φ₁.toStrongDual (u * b)) / (‖φ₁.toStrongDual (u * b)‖ : ℂ))
  have ht_norm : ‖t‖ = ε := by
    simp [t, norm_ne_zero_iff.mpr hc, abs_of_pos hε_pos]
  have hprod : (e + t • b) * star (e + t • b) = e + ((ε ^ 2 : ℝ) : ℂ) • (b * star b) := by
    have htt : t * star t = ((ε ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ht_norm]; push_cast; ring
    rw [star_add, star_smul, he_sa, add_mul, mul_add, mul_add, he_idem, smul_mul_assoc, hbe,
      smul_zero, mul_smul_comm, he_starb, smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul,
      htt]
    abel
  have h_etb_sq : ‖e + t • b‖ ^ 2 ≤ 1 + ε ^ 2 * ‖b‖ ^ 2 := by
    have hnorm : ‖e + t • b‖ * ‖e + t • b‖ = ‖(e + t • b) * star (e + t • b)‖ := by
      calc ‖e + t • b‖ * ‖e + t • b‖
          = ‖star (e + t • b)‖ * ‖star (e + t • b)‖ := by rw [norm_star]
        _ = ‖star (star (e + t • b)) * star (e + t • b)‖ :=
            (CStarRing.norm_star_mul_self (x := star (e + t • b))).symm
        _ = ‖(e + t • b) * star (e + t • b)‖ := by rw [star_star]
    rw [sq, hnorm, hprod]
    calc ‖e + ((ε ^ 2 : ℝ) : ℂ) • (b * star b)‖
        ≤ ‖e‖ + ‖((ε ^ 2 : ℝ) : ℂ) • (b * star b)‖ := norm_add_le _ _
      _ ≤ 1 + ε ^ 2 * (‖b‖ * ‖b‖) := by
          refine add_le_add he_norm ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε)]
          gcongr
          exact (norm_mul_le b (star b)).trans_eq (by rw [norm_star])
      _ = 1 + ε ^ 2 * ‖b‖ ^ 2 := by ring
  have h_utb_sq : ‖u + t • (u * b)‖ ^ 2 ≤ 1 + ε ^ 2 * ‖b‖ ^ 2 := by
    have heq : u + t • (u * b) = u * (e + t • b) := by
      rw [mul_add, hue, mul_smul_comm]
    have hle : ‖u + t • (u * b)‖ ≤ ‖e + t • b‖ := by
      rw [heq]
      exact (norm_mul_le u _).trans (mul_le_of_le_one_left (norm_nonneg _) hu_norm)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle).trans h_etb_sq
  have hval : φ₁.toStrongDual (u + t • (u * b)) =
      ((1 + ε * ‖φ₁.toStrongDual (u * b)‖ : ℝ) : ℂ) := by
    rw [map_add, map_smul, hφu, smul_eq_mul]
    dsimp [t]
    rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    push_cast; ring
  have h_lhs : (1 + ε * ‖φ₁.toStrongDual (u * b)‖) ^ 2 ≤ ‖u + t • (u * b)‖ ^ 2 := by
    have hle := (φ₁.toStrongDual.le_opNorm (u + t • (u * b))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (le_of_eq hφ₁))
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hle
  have h_ineq : (1 + ε * ‖φ₁.toStrongDual (u * b)‖) ^ 2 ≤ 1 + ε ^ 2 * ‖b‖ ^ 2 :=
    h_lhs.trans h_utb_sq
  have h2 : 2 * ‖φ₁.toStrongDual (u * b)‖ ≤ ε * ‖b‖ ^ 2 := by
    have h3 : 2 * ε * ‖φ₁.toStrongDual (u * b)‖ ≤ ε * (ε * ‖b‖ ^ 2) := by
      nlinarith [sq_nonneg (ε * ‖φ₁.toStrongDual (u * b)‖)]
    exact le_of_mul_le_mul_left (by linarith) hε_pos
  have hlt : ε * ‖b‖ ^ 2 < ‖φ₁.toStrongDual (u * b)‖ := by
    change (‖φ₁.toStrongDual (u * b)‖ / (‖b‖ ^ 2 + 1)) * ‖b‖ ^ 2 < ‖φ₁.toStrongDual (u * b)‖
    have hden : (0 : ℝ) < ‖b‖ ^ 2 + 1 := by positivity
    have hnum : 0 < ‖φ₁.toStrongDual (u * b)‖ := norm_pos_iff.mpr hc
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  linarith [norm_nonneg (φ₁.toStrongDual (u * b))]

end PolarHelpers

section MainTheorems

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Sakai's polar decomposition** for normal linear functionals on a concrete von Neumann
algebra: every `φ : Predual M` admits a normal positive functional `ψ : NormalPositiveFunctional M`
and an element `v : M` with `‖v‖ ≤ 1`, `ψ 1 = (‖φ‖ : ℂ)`, and `φ.toStrongDual T = ψ (T * v)` for
all `T : M`. -/
theorem exists_polar_decomposition {M : VonNeumannAlgebra H}
    (φ : _root_.VonNeumannAlgebra.Predual M) :
    ∃ (ψ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M) (v : M),
      ‖v‖ ≤ 1 ∧ ψ 1 = (‖φ‖ : ℂ) ∧ ∀ T : M, φ.toStrongDual T = ψ (T * v) := by
  by_cases hφ0 : φ = 0
  · refine ⟨0, 0, by simp, ?_, fun T ↦ by simp [hφ0]⟩
    simp [hφ0]
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  let φ₁ : _root_.VonNeumannAlgebra.Predual M := (‖φ‖⁻¹ : ℂ) • φ
  have hφ₁_norm : ‖φ₁‖ = 1 := by
    dsimp [φ₁]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
      inv_mul_cancel₀ hφ_pos.ne']
  obtain ⟨w, hw1, hφw⟩ := exists_norm_one_unitBall_apply_eq_one φ₁ hφ₁_norm
  let u : M := ⟨(w : H →L[ℂ] H).polarFactor, M.polarFactor_mem w.2⟩
  let absW : M := ⟨(w : H →L[ℂ] H).modulus, M.modulus_mem w.2⟩
  have hu_pi : u * star u * u = u := by
    apply Subtype.ext
    change (w : H →L[ℂ] H).polarFactor ∘SL
      ContinuousLinearMap.adjoint (w : H →L[ℂ] H).polarFactor ∘SL (w : H →L[ℂ] H).polarFactor =
      (w : H →L[ℂ] H).polarFactor
    exact ContinuousLinearMap.isPartialIsometry_iff.mp
      (ContinuousLinearMap.isPartialIsometry_polarFactor (w : H →L[ℂ] H))
  have hu_norm : ‖u‖ ≤ 1 := norm_le_one_of_mul_star_mul_eq_self hu_pi
  have hu_absW : u * absW = w := Subtype.ext (w : H →L[ℂ] H).polarFactor_comp_modulus
  have habsW_nonneg : 0 ≤ absW := Subtype.coe_le_coe.mp (w : H →L[ℂ] H).modulus_nonneg
  have habsW_norm : ‖absW‖ ≤ 1 := by
    change ‖(w : H →L[ℂ] H).modulus‖ ≤ 1
    rw [ContinuousLinearMap.norm_modulus]
    exact hw1
  have hφu1m : φ₁.toStrongDual (u * (1 - absW)) = 0 := by
    by_contra hc
    let a : ℂ := φ₁.toStrongDual (u * (1 - absW))
    have ha0 : a ≠ 0 := hc
    let z : ℂ := star a / (‖a‖ : ℂ)
    have hz_norm : ‖z‖ = 1 := by simp [z, norm_ne_zero_iff.mpr ha0]
    have h_uAz : ‖u * (absW + z • (1 - absW))‖ ≤ 1 :=
      (norm_mul_le _ _).trans
        ((mul_le_mul hu_norm
          (norm_modulus_add_unit_mul_one_sub_le_one habsW_nonneg habsW_norm hz_norm)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hle1 : ‖φ₁.toStrongDual (u * (absW + z • (1 - absW)))‖ ≤ 1 := by
      have h1 := (φ₁.toStrongDual.le_opNorm (u * (absW + z • (1 - absW)))).trans
        (mul_le_mul_of_nonneg_right (le_of_eq hφ₁_norm) (norm_nonneg _))
      change ‖φ₁.toStrongDual (u * (absW + z • (1 - absW)))‖ ≤
        1 * ‖u * (absW + z • (1 - absW))‖ at h1
      rw [one_mul] at h1
      exact h1.trans h_uAz
    have hval : φ₁.toStrongDual (u * (absW + z • (1 - absW))) = ((1 + ‖a‖ : ℝ) : ℂ) := by
      rw [mul_add, mul_smul_comm, map_add, map_smul, hu_absW, hφw, smul_eq_mul]
      change 1 + z * a = ((1 + ‖a‖ : ℝ) : ℂ)
      dsimp [z]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))]
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle1
    linarith [norm_pos_iff.mpr ha0]
  have hφu : φ₁.toStrongDual u = 1 := by
    have hsplit : u = u * absW + u * (1 - absW) := by rw [← mul_add, add_sub_cancel, mul_one]
    rw [hsplit, map_add, hu_absW, hφw, hφu1m, add_zero]
  let ψ₁_lin : M →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ φ₁.toStrongDual (x * u)
      map_add' := fun x y ↦ by rw [add_mul, map_add]
      map_smul' := fun c x ↦ by simp }
  let ψ₁_clm : StrongDual ℂ M := ψ₁_lin.mkContinuous 1 fun x ↦ by
    change ‖φ₁.toStrongDual (x * u)‖ ≤ 1 * ‖x‖
    rw [one_mul]
    calc ‖φ₁.toStrongDual (x * u)‖ ≤ ‖φ₁.toStrongDual‖ * ‖x * u‖ := φ₁.toStrongDual.le_opNorm _
      _ ≤ 1 * (‖x‖ * ‖u‖) :=
          mul_le_mul (le_of_eq hφ₁_norm) (norm_mul_le x u) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖x‖ * 1) := by gcongr
      _ = ‖x‖ := by ring
  have hψ₁_norm : ‖ψ₁_clm‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hψ₁_one : ψ₁_clm 1 = 1 := by change φ₁.toStrongDual (1 * u) = 1; rw [one_mul, hφu]
  let ψ₁ : NormalPositiveFunctional M :=
    { toPositiveLinearMap := PositiveLinearMap.mk₀ ψ₁_lin fun x hx ↦
        isPositive_of_opNorm_le_one_of_map_one ψ₁_clm hψ₁_norm hψ₁_one hx
      isUltraweakContinuous' :=
        (φ₁.isUltraweakContinuous.comp (continuous_mul_const (Ultraweak.ofElem u))).congr
          fun x ↦ by change φ₁.toStrongDual (x * Ultraweak.ofElem u).toElem = _; rfl }
  have hvanish : ∀ y : M, φ₁.toStrongDual (y * (1 - star u * u)) = 0 := fun y ↦ by
    have hsplit : y * (1 - star u * u) =
        (u * star u) * y * (1 - star u * u) + (1 - u * star u) * y * (1 - star u * u) := by
      rw [← add_mul, ← add_mul, add_sub_cancel, one_mul]
    rw [hsplit, map_add, apply_right_range_orth_eq_zero φ₁ hφ₁_norm hu_pi hφu y,
      apply_left_orth_part_eq_zero φ₁ hφ₁_norm hu_pi hφu y, add_zero]
  let r : ℝ≥0 := ⟨‖φ‖, norm_nonneg φ⟩
  refine ⟨r • ψ₁, star u, ?_, ?_, fun T ↦ ?_⟩
  · rw [norm_star]; exact hu_norm
  · change (r : ℂ) * ψ₁ 1 = (‖φ‖ : ℂ)
    rw [show ψ₁ 1 = 1 from hψ₁_one, mul_one]; rfl
  · have hT_split : T = T * (star u * u) + T * (1 - star u * u) := by
      rw [← mul_add, add_sub_cancel, mul_one]
    have hφ₁T : φ₁.toStrongDual T = ψ₁ (T * star u) := by
      conv_lhs => rw [hT_split]
      rw [map_add, hvanish T, add_zero, ← mul_assoc]
      rfl
    change φ.toStrongDual T = (r : ℂ) * ψ₁ (T * star u)
    rw [← hφ₁T]
    change φ.toStrongDual T = (‖φ‖ : ℂ) * ((‖φ‖⁻¹ : ℂ) * φ.toStrongDual T)
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hφ_pos.ne', Complex.ofReal_one, one_mul]

/-- **Positive `ℓ²`-vector-series representation**: every normal positive linear functional
`ψ : NormalPositiveFunctional M` admits a single square-summable sequence
`ξ : lp (fun _ : ℕ ↦ H) 2` such that `ψ T = ∑' n : ℕ, ⟪ξ n, (T : H →L[ℂ] H) (ξ n)⟫_ℂ` for all
`T : M` and `‖ξ‖ ^ 2 = (ψ 1).re`. -/
theorem exists_positive_vectorSeries_of_normalPositiveFunctional {M : VonNeumannAlgebra H}
    (ψ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M) :
    ∃ ξ : lp (fun _ : ℕ ↦ H) 2,
      (∀ T : M, ψ T = ∑' n : ℕ, ⟪ξ n, (T : H →L[ℂ] H) (ξ n)⟫_ℂ) ∧
      ‖ξ‖ ^ 2 = (ψ 1).re := by
  let τ : M →ₚ[ℂ] ℂ := ψ.toPositiveLinearMap
  obtain ⟨V, hV⟩ := VonNeumannAlgebra.exists_ampliation_intertwining τ ψ.isUltraweakContinuous
    τ.gnsStarAlgHom τ.gnsVector
    τ.inner_gnsStarAlgHom_gnsVector τ.denseRange_gnsStarAlgHom_gnsVector
  refine ⟨V τ.gnsVector, fun T ↦ ?_, ?_⟩
  · have h1 : τ.gnsVector = τ.gnsStarAlgHom 1 τ.gnsVector := by
      rw [map_one, one_apply_eq_self]
    rw [← lp.inner_ampliation_apply, hV T τ.gnsVector, V.inner_map_map]
    conv_rhs => lhs; rw [h1]
    rw [τ.inner_gnsStarAlgHom_gnsVector 1 T, star_one, one_mul]
    rfl
  · rw [V.norm_map]
    have hsq := congrArg Complex.re (PositiveLinearMap.norm_gnsVector_sq τ)
    change ‖τ.gnsVector‖ ^ 2 = (τ 1).re
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hsq

/-- **Single-vector realization for properly infinite commutants**: if `M.commutant` is properly
infinite, every normal positive linear functional `ψ : NormalPositiveFunctional M` is a single
vector functional `ψ T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ` for some `ξ : H`. -/
theorem exists_vector_eq_of_isProperlyInfinite_commutant {M : VonNeumannAlgebra H}
    (hinf : M.commutant.IsProperlyInfinite)
    (ψ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M) :
    ∃ ξ : H, ∀ T : M, ψ T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := by
  obtain ⟨ζ, hζ_rep, _⟩ := exists_positive_vectorSeries_of_normalPositiveFunctional ψ
  obtain ⟨f, hf_proj, hf_orth, _, hf_equiv⟩ :=
    exists_countable_orthog_equiv_one_of_isProperlyInfinite hinf
  have h1_proj : IsStarProjection (1 : M.commutant) :=
    ⟨by change (1 : M.commutant) * 1 = 1; exact one_mul 1,
     by change star (1 : M.commutant) = 1; exact star_one _⟩
  let V : ℕ → M.commutant := fun n ↦ (hf_equiv n).symm.normalizedWitness
  have hV_src : ∀ n : ℕ, star (V n) * V n = 1 := fun n ↦
    (hf_equiv n).symm.star_normalizedWitness_mul_self h1_proj (hf_proj n)
  have hV_left : ∀ n : ℕ, f n * V n = V n := fun n ↦
    (hf_equiv n).symm.left_mul_normalizedWitness (hf_proj n)
  have hV_star_mul_eq : ∀ m n : ℕ, m ≠ n → star (V m) * V n = 0 := fun m n hmn ↦ by
    have hfm : star (f m) = f m := (hf_proj m).isSelfAdjoint.star_eq
    calc star (V m) * V n = star (f m * V m) * (f n * V n) := by rw [hV_left m, hV_left n]
      _ = star (V m) * (f m * f n) * V n := by rw [star_mul, hfm]; simp only [mul_assoc]
      _ = 0 := by rw [hf_orth m n hmn, mul_zero, zero_mul]
  let Vop : ℕ → (H →L[ℂ] H) := fun n ↦ ((V n : M.commutant) : H →L[ℂ] H)
  have hVop_inner : ∀ n (u v : H), ⟪Vop n u, Vop n v⟫_ℂ = ⟪u, v⟫_ℂ := fun n u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp]
    change ⟪u, ((star (V n) * V n : M.commutant) : H →L[ℂ] H) v⟫_ℂ = ⟪u, v⟫_ℂ
    rw [hV_src n, OneMemClass.coe_one, one_apply_eq_self]
  have hVop_orth : ∀ m n, m ≠ n → ∀ u v : H, ⟪Vop m u, Vop n v⟫_ℂ = 0 := fun m n hmn u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp]
    change ⟪u, ((star (V m) * V n : M.commutant) : H →L[ℂ] H) v⟫_ℂ = 0
    rw [hV_star_mul_eq m n hmn, ZeroMemClass.coe_zero, zero_apply, inner_zero_right]
  let w : ℕ → H := fun n ↦ Vop n (ζ n)
  have hw_orth : ∀ m n, m ≠ n → ⟪w m, w n⟫_ℂ = 0 := fun m n hmn ↦ hVop_orth m n hmn _ _
  have hw_norm_sq : ∀ n : ℕ, ‖w n‖ ^ 2 = ‖ζ n‖ ^ 2 := fun n ↦ by
    apply Complex.ofReal_injective
    simp_rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K]
    exact hVop_inner n (ζ n) (ζ n)
  have hζ_sum : Summable fun n : ℕ ↦ ‖ζ n‖ ^ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2] using (lp.memℓp ζ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  let S : ℕ → H := fun N ↦ ∑ n ∈ Finset.range N, w n
  have hnorm_sq_Ico : ∀ m n : ℕ, ‖∑ k ∈ Finset.Ico m n, w k‖ ^ 2 =
      ∑ k ∈ Finset.Ico m n, ‖ζ k‖ ^ 2 := fun m n ↦ by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K, sum_inner]
    simp_rw [inner_sum]
    have h1 : ∀ k ∈ Finset.Ico m n,
        ∑ l ∈ Finset.Ico m n, ⟪w k, w l⟫_ℂ = ((‖ζ k‖ ^ 2 : ℝ) : ℂ) := fun k hk ↦ by
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ hw_orth k l hlk.symm) (fun h ↦ (h hk).elim)]
      simp_rw [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        hw_norm_sq k]
    rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum, Complex.coe_algebraMap]
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htsum := hζ_sum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at htsum
    obtain ⟨N, hN⟩ := htsum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : S n - S m = ∑ k ∈ Finset.Ico m n, w k := by
      dsimp [S]; rw [← Finset.sum_range_add_sum_Ico w hmn, add_sub_cancel_left]
    rw [dist_eq_norm, ← norm_neg, neg_sub, hdiff]
    have hdist_sq : ∑ k ∈ Finset.Ico m n, ‖ζ k‖ ^ 2 =
        dist (∑ k ∈ Finset.range n, ‖ζ k‖ ^ 2) (∑ k ∈ Finset.range m, ‖ζ k‖ ^ 2) := by
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖ζ k‖ ^ 2) hmn,
        add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlt : ‖∑ k ∈ Finset.Ico m n, w k‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq_Ico m n, hdist_sq]; exact hN n hn m hm
    nlinarith [norm_nonneg (∑ k ∈ Finset.Ico m n, w k)]
  obtain ⟨ξ, hξ_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨ξ, fun T ↦ ?_⟩
  have hTS : ∀ N : ℕ, (T : H →L[ℂ] H) (S N) = ∑ n ∈ Finset.range N, Vop n ((T : H →L[ℂ] H) (ζ n)) :=
    fun N ↦ by
      dsimp [S]; rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcomm : (T : H →L[ℂ] H) * Vop n = Vop n * (T : H →L[ℂ] H) := by
        dsimp [Vop]
        exact VonNeumannAlgebra.mem_commutant_iff.mp (V n).2 (T : H →L[ℂ] H) T.2
      exact congrArg (fun A : H →L[ℂ] H ↦ A (ζ n)) hcomm
  have hinner_S : ∀ N : ℕ,
      ⟪S N, (T : H →L[ℂ] H) (S N)⟫_ℂ = ∑ n ∈ Finset.range N, ⟪ζ n, (T : H →L[ℂ] H) (ζ n)⟫_ℂ :=
    fun N ↦ by
      rw [hTS N]
      dsimp [S]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [inner_sum, Finset.sum_eq_single n
        (fun k _ hkn ↦ hVop_orth n k hkn.symm (ζ n) ((T : H →L[ℂ] H) (ζ k)))
        (fun h ↦ (h hn).elim)]
      exact hVop_inner n (ζ n) ((T : H →L[ℂ] H) (ζ n))
  have hlim1 : Tendsto (fun N : ℕ ↦ ⟪S N, (T : H →L[ℂ] H) (S N)⟫_ℂ) atTop
      (𝓝 ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ) :=
    hξ_lim.inner ((T : H →L[ℂ] H).continuous.tendsto ξ |>.comp hξ_lim)
  have hsumm : Summable fun n : ℕ ↦ ⟪ζ n, (T : H →L[ℂ] H) (ζ n)⟫_ℂ := by
    simpa [lp.ampliation_apply_apply] using
      lp.summable_inner (𝕜 := ℂ) ζ (lp.ampliation ℕ 2 (T : H →L[ℂ] H) ζ)
  have hlim2 : Tendsto (fun N : ℕ ↦ ⟪S N, (T : H →L[ℂ] H) (S N)⟫_ℂ) atTop (𝓝 (ψ T)) := by
    simp_rw [hinner_S]
    rw [hζ_rep T]
    exact hsumm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim2 hlim1

end MainTheorems

section NonVacuityWitness

example :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let φ : _root_.VonNeumannAlgebra.Predual M :=
      _root_.VonNeumannAlgebra.Predual.vector M
        (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ))
    φ ≠ 0 ∧
      ∃ (ψ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M) (v : M),
        ‖v‖ ≤ 1 ∧ ψ 1 = (‖φ‖ : ℂ) ∧ ∀ T : M, φ.toStrongDual T = ψ (T * v) := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let φ : _root_.VonNeumannAlgebra.Predual M :=
    _root_.VonNeumannAlgebra.Predual.vector M
      (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ))
  refine ⟨?_, exists_polar_decomposition φ⟩
  intro h0
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℂ))).smulRight (EuclideanSpace.single 1 (1 : ℂ))
  have hval := congrArg (fun f : _root_.VonNeumannAlgebra.Predual M ↦
    f.toStrongDual ⟨S, mem_top⟩) h0
  simp [S] at hval

example :
    let M : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2) := ⊥
    M.commutant.IsProperlyInfinite ∧
      ∀ ψ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M,
        ∃ ξ : lp (fun _ : ℕ ↦ ℂ) 2, ∀ T : M, ψ T = ⟪ξ, (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _) ξ⟫_ℂ := by
  let M : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2) := ⊥
  have hinf : M.commutant.IsProperlyInfinite := by
    rw [show M.commutant = ⊤ from VonNeumannAlgebra.commutant_bot]
    rw [isProperlyInfinite_iff]
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨⟨lp.single 2 (0 : ℕ) (1 : ℂ), 0, fun h ↦ by
        have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h
        simp at h0⟩⟩
    have hcent := ContinuousLinearMap.isProjectionCentral (H := lp (fun _ : ℕ ↦ ℂ) 2)
    refine ⟨nontrivial_iff.mpr ⟨1, 0, fun h ↦ hcent.one_ne_zero (congrArg Subtype.val h)⟩,
      fun z hz hz0 ↦ ?_⟩
    have hz_cent : StarProjection.IsCentralStarProjection
        (z : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨isStarProjection_coe hz.isStarProjection,
        fun x ↦ congrArg Subtype.val (hz.mul_comm ⟨x, mem_top⟩)⟩
    rcases hcent.eq_zero_or_eq_one hz_cent with h0 | h1
    · exact absurd (Subtype.ext h0) hz0
    · have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, StarProjection.isInfiniteProjection_iff_exists]
      obtain ⟨_, q, hq, _, heq, hne⟩ := StarProjection.isInfiniteProjection_iff_exists.mp
        ContinuousLinearMap.isInfiniteProjection_one_lp_two
      obtain ⟨v, hv1, hv2⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
      exact ⟨.one _, ⟨q, mem_top⟩,
        ⟨Subtype.ext hq.isIdempotentElem.eq, Subtype.ext hq.isSelfAdjoint.star_eq⟩,
        by rw [StarProjection.projLe_iff, mul_one],
        StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨⟨v, mem_top⟩, Subtype.ext hv1,
          Subtype.ext hv2⟩,
        fun h ↦ hne (congrArg Subtype.val h)⟩
  exact ⟨hinf, fun ψ ↦ exists_vector_eq_of_isProperlyInfinite_commutant hinf ψ⟩

end NonVacuityWitness

end

end PaperLib.VonNeumannAlgebra
