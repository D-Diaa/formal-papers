/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.EigenspaceRiemannRoch
public import PaperLib.NumberTheory.VectorValuedModular.SpectralAlpha

import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Local Monodromy Congruences and Scalar Spectral Phase Identities

For finite-index subgroups `Γ ≤ H ≤ SL(2, ℤ)` with `Γ.Normal`, `Γ ≤ Γ(3)`, and `-1 ∈ H`, a
weight `k ≥ 0`, and a character `χ : H →* ℂˣ`, this module:

1. Defines the scalar spectral phase `scalarAlpha ζ = LinearMap.spectralAlpha (ζ • 1)` and relates
   Euclidean floor division `⌊d / e⌋` and `⌊(d - 1) / e⌋` to `scalarAlpha`.
2. Constructs well-defined elliptic and cusp character values (`ellipticTwoChar`,
   `ellipticThreeChar`, `cuspChar`) and proves the cusp-width characterization
   `conj_T_pow_mem_iff_cuspWidth_dvd`.
3. Proves the local monodromy congruences for the twisted divisor `D_u = D_e - div(u)` at order-2
   elliptic points (`ellipticTwo_monodromy`), order-3 elliptic points (`ellipticThree_monodromy`),
   and cusps (`cusp_monodromy`).

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §3.5 and §7.5.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.6.
- N.-P. Skoruppa, *Über den Zusammenhang zwischen Jacobiformen und Modulformen halbganzen
  Gewichts*, Bonner Mathematische Schriften 159, 1985.
-/

public noncomputable section

open ModularForm

namespace PaperLib.VectorValuedModular

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup
open Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian AlgebraicGeometry
open Filter Topology Complex
open scoped MatrixGroups ModularForm Manifold Pointwise

private instance compactSpace_compactifiedQuotient_localMonodromy
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    CompactSpace (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  Γ.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ### 1. Scalar Spectral Phase and Floor Division Identities -/

/-- The scalar spectral phase invariant `α(ζ) ∈ [0, 1) ⊂ ℂ` for a root of unity `ζ ∈ ℂ`. -/
def scalarAlpha (ζ : ℂ) : ℂ :=
  LinearMap.spectralAlpha (ζ • (1 : Module.End ℂ ℂ))

theorem scalarAlpha_def (ζ : ℂ) :
    scalarAlpha ζ = LinearMap.spectralAlpha (ζ • (1 : Module.End ℂ ℂ)) := by rfl

theorem scalarAlpha_exp_nat_div {e r : ℕ} (hr : r < e) :
    scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (e : ℂ))) =
      (r : ℂ) / (e : ℂ) := by
  rw [scalarAlpha_def, LinearMap.spectralAlpha_exp_smul_one hr, Module.finrank_self,
    Nat.cast_one, mul_one]

theorem scalarAlpha_exp_int_div {e : ℕ} (he : 0 < e) (d : ℤ) :
    scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ))) =
      ((d % (e : ℤ) : ℤ) : ℂ) / (e : ℂ) := by
  have heZ : (0 : ℤ) < (e : ℤ) := Int.natCast_pos.mpr he
  have hmod_nn : 0 ≤ d % (e : ℤ) := Int.emod_nonneg d heZ.ne'
  have hmod_lt : d % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos d heZ
  let r : ℕ := (d % (e : ℤ)).toNat
  have hr_cast : (r : ℤ) = d % (e : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hr_lt : r < e := by omega
  have hdiv_eq : d = (e : ℤ) * (d / (e : ℤ)) + (r : ℤ) := by
    rw [hr_cast, Int.mul_ediv_add_emod]
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (e : ℂ)) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (e : ℂ) =
        ((d / (e : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (r : ℂ) / (e : ℂ) := by
      have hdC : (d : ℂ) = (e : ℂ) * ((d / (e : ℤ) : ℤ) : ℂ) + (r : ℂ) := by
        exact_mod_cast hdiv_eq
      rw [hdC]; field_simp [heC]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp, scalarAlpha_exp_nat_div hr_lt]
  have hrC : ((d % (e : ℤ) : ℤ) : ℂ) = (r : ℂ) := by exact_mod_cast hr_cast.symm
  rw [hrC]

theorem int_ediv_eq_sub_scalarAlpha {e : ℕ} (he : 0 < e) (d : ℤ) {ζ : ℂ}
    (hζ : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) = ζ) :
    ((d / (e : ℤ) : ℤ) : ℂ) = (d : ℂ) / (e : ℂ) - scalarAlpha ζ := by
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [← hζ, scalarAlpha_exp_int_div he d]
  have hdiv : (d : ℂ) = (e : ℂ) * ((d / (e : ℤ) : ℤ) : ℂ) + ((d % (e : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod d (e : ℤ)).symm
  field_simp [heC]
  linear_combination -hdiv

theorem exp_int_div_eq_one_iff_emod_eq_zero {e : ℕ} (he : 0 < e) (d : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) = 1 ↔
      d % (e : ℤ) = 0 := by
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (e : ℂ) := by
      rw [← hn]; field_simp [heC]
    have hdC : (d : ℂ) = ((e : ℤ) * n : ℤ) := by
      push_cast
      have h0 : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) - (e : ℂ) * (n : ℂ)) = 0 := by
        linear_combination hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2pi)
    have hd : d = (e : ℤ) * n := Int.cast_injective hdC
    rw [hd, Int.mul_emod_right]
  · intro h0
    have hdvd : (e : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h0
    obtain ⟨n, rfl⟩ := hdvd
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((e : ℤ) * n : ℤ) : ℂ) / (e : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [heC]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]

theorem int_sub_one_ediv_eq {e : ℕ} (he : 0 < e) (d : ℤ) {ζ : ℂ}
    (hζ : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (e : ℂ)) = ζ) :
    (((d - 1) / (e : ℤ) : ℤ) : ℂ) =
      ((d / (e : ℤ) : ℤ) : ℂ) - if ζ = 1 then (1 : ℂ) else 0 := by
  have heZ : (0 : ℤ) < (e : ℤ) := Int.natCast_pos.mpr he
  have hmod_nn : 0 ≤ d % (e : ℤ) := Int.emod_nonneg d heZ.ne'
  have hmod_lt : d % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos d heZ
  have hdiv : d = (e : ℤ) * (d / (e : ℤ)) + d % (e : ℤ) :=
    (Int.mul_ediv_add_emod d (e : ℤ)).symm
  by_cases h1 : ζ = 1
  · have hmod0 : d % (e : ℤ) = 0 :=
      (exp_int_div_eq_one_iff_emod_eq_zero he d).mp (hζ.trans h1)
    have hsub : d - 1 = ((e : ℤ) - 1) + (e : ℤ) * (d / (e : ℤ) - 1) := by
      rw [hmod0] at hdiv; linarith
    have hed : (d - 1) / (e : ℤ) = d / (e : ℤ) - 1 := by
      have h1' : (d - 1) / (e : ℤ) =
          ((e : ℤ) - 1) / (e : ℤ) + (d / (e : ℤ) - 1) := by
        rw [hsub, Int.add_mul_ediv_left _ _ heZ.ne']
      have h0' : ((e : ℤ) - 1) / (e : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    simp only [h1, ↓reduceIte, hed, Int.cast_sub, Int.cast_one]
  · have hmod_ne : d % (e : ℤ) ≠ 0 := fun h0 ↦
      h1 (hζ.symm.trans ((exp_int_div_eq_one_iff_emod_eq_zero he d).mpr h0))
    have hsub : d - 1 = (d % (e : ℤ) - 1) + (e : ℤ) * (d / (e : ℤ)) := by linarith
    have hed : (d - 1) / (e : ℤ) = d / (e : ℤ) := by
      have h1' : (d - 1) / (e : ℤ) =
          (d % (e : ℤ) - 1) / (e : ℤ) + d / (e : ℤ) := by
        rw [hsub, Int.add_mul_ediv_left _ _ heZ.ne']
      have h0' : (d % (e : ℤ) - 1) / (e : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    simp only [h1, ↓reduceIte, sub_zero, hed]

theorem scalarAlpha_bound_orderTwo {e : ℕ} (he : e = 2) (d : ℤ) :
    ((d % (e : ℤ) : ℤ) : ℂ) = 0 ∨ ((d % (e : ℤ) : ℤ) : ℂ) = 1 := by
  subst he
  have h1 : 0 ≤ d % 2 := Int.emod_nonneg d (by norm_num)
  have h2 : d % 2 < 2 := Int.emod_lt_of_pos d (by norm_num)
  have hcase : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hcase with h | h <;> simp [h]

/-! ### 2. Cusp Generators and Well-Defined Elliptic/Cusp Character Values -/

private lemma sl2z_eq_or_neg_eq_of_smul_eq {M₁ M₂ : SL(2, ℤ)}
    (h : ∀ z : ℍ, M₁ • z = M₂ • z) : M₁ = M₂ ∨ M₁ = -M₂ := by
  set M : SL(2, ℤ) := M₁ * M₂⁻¹
  have hact : ∀ z : ℍ, M • z = z := fun z ↦ by
    dsimp only [M]; rw [mul_smul, h (M₂⁻¹ • z), smul_inv_smul]
  have hM_eq : ∀ z : ℍ, ((M 0 0 : ℤ) : ℂ) * z + ((M 0 1 : ℤ) : ℂ) =
      (z : ℂ) * (((M 1 0 : ℤ) : ℂ) * z + ((M 1 1 : ℤ) : ℂ)) := fun z ↦ by
    have hz := congrArg UpperHalfPlane.coe (hact z)
    rw [UpperHalfPlane.specialLinearGroup_apply] at hz
    have hden : ((M 1 0 : ℤ) : ℂ) * (z : ℂ) + ((M 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z
    have hmul := (div_eq_iff hden).mp hz
    simpa [UpperHalfPlane.num, UpperHalfPlane.denom, mul_comm] using hmul
  have h1 := hM_eq ⟨Complex.I, by simp⟩
  have h2 := hM_eq ⟨2 * Complex.I, by simp⟩
  have h1re := congrArg Complex.re h1
  have h1im := congrArg Complex.im h1
  have h2re := congrArg Complex.re h2
  have h2im := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_add,
    Complex.re_ofNat, Complex.im_ofNat] at h1re h1im h2re h2im
  have hc0 : M 1 0 = 0 := by exact_mod_cast (by linarith : (M 1 0 : ℝ) = 0)
  have hb0 : M 0 1 = 0 := by exact_mod_cast (by linarith : (M 0 1 : ℝ) = 0)
  have had : M 0 0 = M 1 1 := by exact_mod_cast (by linarith : (M 0 0 : ℝ) = (M 1 1 : ℝ))
  have hdet : M 0 0 * M 1 1 = 1 := by
    have hd := M.prop
    rw [Matrix.det_fin_two, hb0, hc0] at hd; linarith
  rw [← had] at hdet
  rcases mul_self_eq_one_iff.mp hdet with ha1 | haneg
  · left
    have hM1 : M = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, had.symm.trans ha1, hb0, hc0]
    exact mul_inv_eq_one.mp hM1
  · right
    have hMneg : M = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [haneg, had.symm.trans haneg, hb0, hc0]
    have := congrArg (· * M₂) hMneg
    simpa [M, mul_assoc] using this

/-- When `-1 ∈ H` and `[H.FiniteIndex]`, the parabolic element `g * T ^ w_H * g⁻¹` lies in `H`,
where `w_H = cuspWidth H (H.cuspOrbitOfSL2Z g)`. -/
theorem conj_T_pow_cuspWidth_mem {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (g : SL(2, ℤ)) :
    g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹ ∈ H := by
  obtain ⟨D, hDcusp, hDscal⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty g).exists_cuspDatum
    (σ := (sl2zToPSL2R g)⁻¹) (by rw [inv_smul_smul])
  have hDwidth : D.width = (cuspWidth H (H.cuspOrbitOfSL2Z g) : ℝ) := by
    let Γ₀ : Subgroup SL(2, ℤ) := H ⊓ CongruenceSubgroup.Gamma 3
    have hle1 : Γ₀ ≤ CongruenceSubgroup.Gamma 3 := inf_le_right
    have hle2 : Γ₀ ≤ H := inf_le_left
    obtain ⟨D₀, -, hD₀scal, hD₀orb, hD₀w, -⟩ := exists_cuspDatum_of_sl2z hle1 g
    have hσ : D₀.scaling = D.scaling := hD₀scal.trans hDscal.symm
    have hle' : Γ₀.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle2
    have hidx := localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex hle' D₀ D hσ
    have hmul := Subgroup.CuspDatum.width_eq_widthIndex_mul hle' D₀ D hσ
    have hcw := cuspWidth_eq_mul_localMultiplicity hle2 g
    rw [hD₀orb] at hidx
    rw [hD₀w, ← hidx] at hmul
    have hpos : (0 : ℝ) < (localMultiplicity
        (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle2))
        (ofCusp (Γ₀.cuspOrbitOfSL2Z g)) : ℝ) :=
      Nat.cast_pos.mpr (localMultiplicity_compactifiedQuotientMap_pos hle2 _)
    have hcwR : (cuspWidth Γ₀ (Γ₀.cuspOrbitOfSL2Z g) : ℝ) =
        (cuspWidth H (H.cuspOrbitOfSL2Z g) : ℝ) *
          (localMultiplicity
            (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle2))
            (ofCusp (Γ₀.cuspOrbitOfSL2Z g)) : ℝ) := by exact_mod_cast hcw
    rw [hcwR] at hmul
    exact mul_right_cancel₀ hpos.ne' (by linarith)
  rcases D.generator.2 with ⟨γ, hγH, hγ_eq⟩
  let w := cuspWidth H (H.cuspOrbitOfSL2Z g)
  have hconj_act : ∀ z : ℍ, (g⁻¹ * γ * g) • z = (ModularGroup.T ^ w) • z := fun z ↦ by
    have h1 : (sl2zToPSL2R g)⁻¹ * sl2zToPSL2R γ * sl2zToPSL2R g = upperRightHom (w : ℝ) := by
      have hc := D.scaling_mul_generator_mul_inv
      rw [hDscal, inv_inv, hDwidth, ← hγ_eq] at hc
      exact hc
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, map_mul, map_mul, map_inv, h1,
      TauCeti.UpperHalfPlane.upperRightHom_smul]
    apply UpperHalfPlane.ext
    simpa [UpperHalfPlane.coe_vadd, add_comm] using
      (ModularGroup.coe_T_zpow_smul_eq z (n := (w : ℤ))).symm
  rcases sl2z_eq_or_neg_eq_of_smul_eq hconj_act with h1 | hneg1
  · have hEq : g * ModularGroup.T ^ w * g⁻¹ = γ := by rw [← h1]; group
    exact hEq ▸ hγH
  · have hEq : g * ModularGroup.T ^ w * g⁻¹ = (-1 : SL(2, ℤ)) * γ := by
      have hneg' : ModularGroup.T ^ w = (-1 : SL(2, ℤ)) * (g⁻¹ * γ * g) := by
        rw [hneg1]; simp
      rw [hneg']; simp [mul_assoc]
    exact hEq ▸ H.mul_mem hneg hγH

/-- For `-1 ∈ H`, `g * T ^ r * g⁻¹ ∈ H` iff `cuspWidth H (H.cuspOrbitOfSL2Z g) ∣ r`. -/
theorem conj_T_pow_mem_iff_cuspWidth_dvd {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (g : SL(2, ℤ)) (r : ℕ) :
    g * ModularGroup.T ^ r * g⁻¹ ∈ H ↔ cuspWidth H (H.cuspOrbitOfSL2Z g) ∣ r := by
  let w := cuspWidth H (H.cuspOrbitOfSL2Z g)
  have hconj_pow : ∀ n : ℕ,
      (g * ModularGroup.T ^ w * g⁻¹) ^ n = g * ModularGroup.T ^ (w * n) * g⁻¹ :=
    fun n ↦ by rw [conj_pow, ← pow_mul]
  constructor
  · intro hr
    have hw_pos : 0 < w := cuspWidth_pos H _
    let m := r % w
    have hm_lt : m < w := Nat.mod_lt r hw_pos
    have hq_mem : g * ModularGroup.T ^ (w * (r / w)) * g⁻¹ ∈ H := by
      rw [← hconj_pow]
      exact H.pow_mem (conj_T_pow_cuspWidth_mem hneg g) _
    have hm_mem : g * ModularGroup.T ^ m * g⁻¹ ∈ H := by
      have hEq : g * ModularGroup.T ^ m * g⁻¹ =
          (g * ModularGroup.T ^ (w * (r / w)) * g⁻¹)⁻¹ * (g * ModularGroup.T ^ r * g⁻¹) := by
        have hpow : ModularGroup.T ^ r =
            ModularGroup.T ^ (w * (r / w)) * ModularGroup.T ^ m := by
          rw [← pow_add, Nat.div_add_mod r w]
        rw [hpow]; group
      exact hEq ▸ H.mul_mem (H.inv_mem hq_mem) hr
    by_contra hndvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    obtain ⟨D, hDcusp, hDscal⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty g).exists_cuspDatum
      (σ := (sl2zToPSL2R g)⁻¹) (by rw [inv_smul_smul])
    have hDwidth : D.width = (w : ℝ) := by
      let Γ₀ : Subgroup SL(2, ℤ) := H ⊓ CongruenceSubgroup.Gamma 3
      obtain ⟨D₀, -, hD₀scal, hD₀orb, hD₀w, -⟩ :=
        exists_cuspDatum_of_sl2z (inf_le_right : Γ₀ ≤ CongruenceSubgroup.Gamma 3) g
      have hσ : D₀.scaling = D.scaling := hD₀scal.trans hDscal.symm
      have hle' : Γ₀.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono inf_le_left
      have hidx := localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex hle' D₀ D hσ
      have hmul := Subgroup.CuspDatum.width_eq_widthIndex_mul hle' D₀ D hσ
      have hcw := cuspWidth_eq_mul_localMultiplicity (inf_le_left : Γ₀ ≤ H) g
      rw [hD₀orb] at hidx
      rw [hD₀w, ← hidx] at hmul
      have hpos : (0 : ℝ) < (localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) (inf_le_left : Γ₀ ≤ H)))
          (ofCusp (Γ₀.cuspOrbitOfSL2Z g)) : ℝ) :=
        Nat.cast_pos.mpr (localMultiplicity_compactifiedQuotientMap_pos inf_le_left _)
      have hcwR : (cuspWidth Γ₀ (Γ₀.cuspOrbitOfSL2Z g) : ℝ) =
          (w : ℝ) * (localMultiplicity
            (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) (inf_le_left : Γ₀ ≤ H)))
            (ofCusp (Γ₀.cuspOrbitOfSL2Z g)) : ℝ) := by exact_mod_cast hcw
      rw [hcwR] at hmul
      exact mul_right_cancel₀ hpos.ne' (by linarith)
    let γH : H.map sl2zToPSL2R := ⟨sl2zToPSL2R (g * ModularGroup.T ^ m * g⁻¹), _, hm_mem, rfl⟩
    have hstab : γH ∈ MulAction.stabilizer (H.map sl2zToPSL2R) D.cusp := by
      rw [MulAction.mem_stabilizer_iff, hDcusp]
      change sl2zToPSL2R (g * ModularGroup.T ^ m * g⁻¹) •
          (sl2zToPSL2R g • (OnePoint.infty : OnePoint ℝ)) =
        sl2zToPSL2R g • (OnePoint.infty : OnePoint ℝ)
      rw [← mul_smul, ← map_mul, show g * ModularGroup.T ^ m * g⁻¹ * g = g * ModularGroup.T ^ m by
        group, map_mul, mul_smul]
      congr 1
      rw [TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff]
      simpa [zpow_natCast] using congrFun (congrFun (ModularGroup.coe_T_zpow (m : ℤ)) 1) 0
    obtain ⟨n, hn⟩ := D.mem_stabilizer_iff_conj.mp hstab
    rw [hDscal, inv_inv, hDwidth] at hn
    have hconj_l : (sl2zToPSL2R g)⁻¹ * (γH : PSL(2, ℝ)) * sl2zToPSL2R g =
        sl2zToPSL2R (ModularGroup.T ^ m) := by
      change (sl2zToPSL2R g)⁻¹ * sl2zToPSL2R (g * ModularGroup.T ^ m * g⁻¹) * sl2zToPSL2R g = _
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; group
    rw [hconj_l] at hn
    have hI := congrArg (fun M : PSL(2, ℝ) ↦ ((M • UpperHalfPlane.I : ℍ) : ℂ).re) hn
    simp only [UpperHalfPlane.sl2zToPSL2R_smul, TauCeti.UpperHalfPlane.upperRightHom_smul,
      UpperHalfPlane.coe_vadd] at hI
    have hTm : (((ModularGroup.T ^ m : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ) =
        (UpperHalfPlane.I : ℂ) + (m : ℂ) := by
      simpa [zpow_natCast] using ModularGroup.coe_T_zpow_smul_eq UpperHalfPlane.I (n := (m : ℤ))
    rw [hTm] at hI
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, UpperHalfPlane.coe_I,
      Complex.I_re, zero_add, add_zero] at hI
    have hint : (m : ℤ) = n * (w : ℤ) := by exact_mod_cast hI
    have : (w : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
    have hwdvd : w ∣ m := Int.natCast_dvd_natCast.mp this
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hm_pos hwdvd) hm_lt
  · rintro ⟨q, rfl⟩
    rw [← hconj_pow]
    exact H.pow_mem (conj_T_pow_cuspWidth_mem hneg g) q

/-- Well-defined value `χ(g⁻¹ * S * g)` for an order-2 elliptic coset `c = g H`. -/
def ellipticTwoChar {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (χ : H →* ℂˣ)
    (c : SL(2, ℤ) ⧸ H) (_hc : c ∈ ellipticTwoCosets H) : ℂˣ := by
  classical
  exact Quotient.liftOn' c
    (fun g ↦ if h : g⁻¹ * ModularGroup.S * g ∈ H then χ ⟨_, h⟩ else 1)
    fun g₁ g₂ hrel ↦ by
      have hh : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have hiff : g₁⁻¹ * ModularGroup.S * g₁ ∈ H ↔ g₂⁻¹ * ModularGroup.S * g₂ ∈ H := by
        have h1 : g₂⁻¹ * ModularGroup.S * g₂ =
            (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * ModularGroup.S * g₁) * (g₁⁻¹ * g₂) := by group
        rw [h1]
        exact ⟨fun h ↦ H.mul_mem (H.mul_mem (H.inv_mem hh) h) hh,
          fun h ↦ by
            have : g₁⁻¹ * ModularGroup.S * g₁ =
                (g₁⁻¹ * g₂) * ((g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * ModularGroup.S * g₁) * (g₁⁻¹ * g₂)) *
                  (g₁⁻¹ * g₂)⁻¹ := by group
            exact this ▸ H.mul_mem (H.mul_mem hh h) (H.inv_mem hh)⟩
      by_cases h1 : g₁⁻¹ * ModularGroup.S * g₁ ∈ H
      · have h2 : g₂⁻¹ * ModularGroup.S * g₂ ∈ H := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        have hconj : (⟨g₂⁻¹ * ModularGroup.S * g₂, h2⟩ : H) =
            (⟨g₁⁻¹ * g₂, hh⟩ : H)⁻¹ * ⟨g₁⁻¹ * ModularGroup.S * g₁, h1⟩ * ⟨g₁⁻¹ * g₂, hh⟩ := by
          apply Subtype.ext; simp [mul_assoc]
        have hres : (χ ⟨g₁⁻¹ * g₂, hh⟩)⁻¹ * χ ⟨g₁⁻¹ * ModularGroup.S * g₁, h1⟩ *
            χ ⟨g₁⁻¹ * g₂, hh⟩ = χ ⟨g₁⁻¹ * ModularGroup.S * g₁, h1⟩ := by
          rw [mul_comm (χ ⟨g₁⁻¹ * g₂, hh⟩)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        rw [hconj, map_mul, map_mul, map_inv, hres]
      · have h2 : ¬ g₂⁻¹ * ModularGroup.S * g₂ ∈ H := mt hiff.mpr h1
        simp only [h1, h2, ↓reduceDIte]

@[simp]
theorem ellipticTwoChar_mk {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (χ : H →* ℂˣ)
    (g : SL(2, ℤ)) (hc : (g : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H) :
    ellipticTwoChar χ (g : SL(2, ℤ) ⧸ H) hc =
      χ ⟨g⁻¹ * ModularGroup.S * g, mem_ellipticTwoCosets_iff.mp hc⟩ := by
  classical
  have hmem : g⁻¹ * ModularGroup.S * g ∈ H := mem_ellipticTwoCosets_iff.mp hc
  unfold ellipticTwoChar
  simp only [Quotient.liftOn'_mk'', hmem, ↓reduceDIte]

/-- Well-defined value `χ(g⁻¹ * (S * T)⁻¹ * g)` for an order-3 elliptic coset `c = g H`. -/
def ellipticThreeChar {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (χ : H →* ℂˣ)
    (c : SL(2, ℤ) ⧸ H) (_hc : c ∈ ellipticThreeCosets H) : ℂˣ := by
  classical
  exact Quotient.liftOn' c
    (fun g ↦ if h : g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ H then χ ⟨_, h⟩ else 1)
    fun g₁ g₂ hrel ↦ by
      have hh : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have hiff : g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁ ∈ H ↔
          g₂⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₂ ∈ H := by
        have h1 : g₂⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₂ =
            (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁) * (g₁⁻¹ * g₂) := by
          group
        rw [h1]
        exact ⟨fun h ↦ H.mul_mem (H.mul_mem (H.inv_mem hh) h) hh,
          fun h ↦ by
            have : g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁ =
                (g₁⁻¹ * g₂) *
                  ((g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁) *
                    (g₁⁻¹ * g₂)) * (g₁⁻¹ * g₂)⁻¹ := by group
            exact this ▸ H.mul_mem (H.mul_mem hh h) (H.inv_mem hh)⟩
      by_cases h1 : g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁ ∈ H
      · have h2 : g₂⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₂ ∈ H := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        have hconj : (⟨g₂⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₂, h2⟩ : H) =
            (⟨g₁⁻¹ * g₂, hh⟩ : H)⁻¹ *
              ⟨g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁, h1⟩ * ⟨g₁⁻¹ * g₂, hh⟩ := by
          apply Subtype.ext; simp [mul_assoc]
        have hres : (χ ⟨g₁⁻¹ * g₂, hh⟩)⁻¹ *
              χ ⟨g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁, h1⟩ * χ ⟨g₁⁻¹ * g₂, hh⟩ =
            χ ⟨g₁⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₁, h1⟩ := by
          rw [mul_comm (χ ⟨g₁⁻¹ * g₂, hh⟩)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        rw [hconj, map_mul, map_mul, map_inv, hres]
      · have h2 : ¬ g₂⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g₂ ∈ H := mt hiff.mpr h1
        simp only [h1, h2, ↓reduceDIte]

theorem ellipticThreeChar_mk {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (χ : H →* ℂˣ)
    (g : SL(2, ℤ)) (hc : (g : SL(2, ℤ) ⧸ H) ∈ ellipticThreeCosets H) :
    ellipticThreeChar χ (g : SL(2, ℤ) ⧸ H) hc =
      χ ⟨g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g, mem_ellipticThreeCosets_iff.mp hc⟩ := by
  classical
  have hmem : g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ H :=
    mem_ellipticThreeCosets_iff.mp hc
  unfold ellipticThreeChar
  simp only [Quotient.liftOn'_mk'', hmem, ↓reduceDIte]

/-- Well-defined value `χ(g * T ^ w_H * g⁻¹)` for a cusp orbit `C = H.cuspOrbitOfSL2Z g`. -/
def cuspChar (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (χ : H →* ℂˣ) (C : (H.map sl2zToPSL2R).CuspOrbit) : ℂˣ :=
  let g := Classical.choose (H.cuspOrbitOfSL2Z_surjective C)
  χ ⟨g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹,
    conj_T_pow_cuspWidth_mem hneg g⟩

private lemma comm_T_pow_of_lower_zero {M : SL(2, ℤ)} (hlow : M 1 0 = 0) (w : ℕ) :
    M * ModularGroup.T ^ w = ModularGroup.T ^ w * M := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    have hd := M.prop; rw [Matrix.det_fin_two, hlow] at hd; linarith
  have had : M 0 0 = M 1 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hT : (ModularGroup.T ^ w : SL(2, ℤ)) =
      ⟨!![1, (w : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩ := by
    ext i j
    have h1 := congrFun (congrFun (ModularGroup.coe_T_zpow (w : ℤ)) i) j
    simpa [zpow_natCast] using h1
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hlow, had]; ring

theorem cuspChar_ofSL2Z {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (χ : H →* ℂˣ) (g : SL(2, ℤ)) :
    cuspChar H hneg χ (H.cuspOrbitOfSL2Z g) =
      χ ⟨g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹,
        conj_T_pow_cuspWidth_mem hneg g⟩ := by
  let g₀ := Classical.choose (H.cuspOrbitOfSL2Z_surjective (H.cuspOrbitOfSL2Z g))
  have hg₀ : H.cuspOrbitOfSL2Z g₀ = H.cuspOrbitOfSL2Z g :=
    Classical.choose_spec (H.cuspOrbitOfSL2Z_surjective (H.cuspOrbitOfSL2Z g))
  obtain ⟨h, hhH, hlow⟩ := (H.cuspOrbitOfSL2Z_eq_iff g₀ g).mp hg₀
  let M : SL(2, ℤ) := g₀⁻¹ * h * g
  have hM_comm : ∀ w : ℕ, M * ModularGroup.T ^ w = ModularGroup.T ^ w * M :=
    comm_T_pow_of_lower_zero hlow
  have hEq : g₀ * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g₀)) * g₀⁻¹ =
      h * (g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹) * h⁻¹ := by
    rw [hg₀]
    have h1 : g₀ * M = h * g := by dsimp only [M]; group
    calc g₀ * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g₀⁻¹
        = g₀ * (ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * M) * (M⁻¹ * g₀⁻¹) := by
            group
      _ = g₀ * (M * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g))) * (M⁻¹ * g₀⁻¹) := by
            rw [← hM_comm]
      _ = (g₀ * M) * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * (g₀ * M)⁻¹ := by
            group
      _ = (h * g) * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * (h * g)⁻¹ := by
            rw [h1]
      _ = h * (g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹) * h⁻¹ := by
            group
  have hsub : (⟨g₀ * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g₀)) * g₀⁻¹,
        conj_T_pow_cuspWidth_mem hneg g₀⟩ : H) =
      ⟨h, hhH⟩ * ⟨g * ModularGroup.T ^ (cuspWidth H (H.cuspOrbitOfSL2Z g)) * g⁻¹,
        conj_T_pow_cuspWidth_mem hneg g⟩ * (⟨h, hhH⟩ : H)⁻¹ :=
    Subtype.ext hEq
  change χ _ = _
  rw [hsub, map_mul, map_mul, map_inv, mul_comm (χ ⟨h, hhH⟩), mul_assoc, mul_inv_cancel, mul_one]

/-! ### 3. Local Monodromy Congruences for `twistedDivisor` -/

private lemma denom_mapGL_eq (M : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (mapGL ℝ M) z = ((M 1 0 : ℤ) : ℂ) * (z : ℂ) + ((M 1 1 : ℤ) : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma mobius_sub_eq_div_denom {M : SL(2, ℤ)} (w z : ℍ) :
    ((M • w : ℍ) : ℂ) - ((M • z : ℍ) : ℂ) =
      ((w : ℂ) - (z : ℂ)) /
        (UpperHalfPlane.denom (mapGL ℝ M) w * UpperHalfPlane.denom (mapGL ℝ M) z) := by
  have hw := UpperHalfPlane.denom_ne_zero (mapGL ℝ M) w
  have hz := UpperHalfPlane.denom_ne_zero (mapGL ℝ M) z
  have hdet : ((M 0 0 : ℤ) : ℂ) * ((M 1 1 : ℤ) : ℂ) - ((M 0 1 : ℤ) : ℂ) * ((M 1 0 : ℤ) : ℂ) =
      1 := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact M.prop
    exact_mod_cast hd
  have hMw : ((M • w : ℍ) : ℂ) =
      (((M 0 0 : ℤ) : ℂ) * (w : ℂ) + ((M 0 1 : ℤ) : ℂ)) /
        (((M 1 0 : ℤ) : ℂ) * (w : ℂ) + ((M 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]; rfl
  have hMz : ((M • z : ℍ) : ℂ) =
      (((M 0 0 : ℤ) : ℂ) * (z : ℂ) + ((M 0 1 : ℤ) : ℂ)) /
        (((M 1 0 : ℤ) : ℂ) * (z : ℂ) + ((M 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]; rfl
  rw [denom_mapGL_eq] at hw hz ⊢
  rw [hMw, hMz, div_sub_div _ _ hw hz]
  congr 1
  linear_combination ((w : ℂ) - (z : ℂ)) * hdet

private lemma denom_mul_sl2z (M₁ M₂ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (mapGL ℝ (M₁ * M₂)) z =
      UpperHalfPlane.denom (mapGL ℝ M₁) (M₂ • z : ℍ) * UpperHalfPlane.denom (mapGL ℝ M₂) z := by
  have hz : UpperHalfPlane.denom (mapGL ℝ M₂) z ≠ 0 := UpperHalfPlane.denom_ne_zero (mapGL ℝ M₂) z
  have hM₂z : ((M₂ • z : ℍ) : ℂ) =
      (((M₂ 0 0 : ℤ) : ℂ) * (z : ℂ) + ((M₂ 0 1 : ℤ) : ℂ)) /
        (((M₂ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((M₂ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]; rfl
  rw [denom_mapGL_eq, denom_mapGL_eq, denom_mapGL_eq]
  rw [denom_mapGL_eq] at hz
  rw [hM₂z]
  have h10 : (((M₁ * M₂ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) =
      ((M₁ 1 0 : ℤ) : ℂ) * ((M₂ 0 0 : ℤ) : ℂ) + ((M₁ 1 1 : ℤ) : ℂ) * ((M₂ 1 0 : ℤ) : ℂ) := by
    have : (M₁ * M₂ : SL(2, ℤ)) 1 0 = M₁ 1 0 * M₂ 0 0 + M₁ 1 1 * M₂ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have h11 : (((M₁ * M₂ : SL(2, ℤ)) 1 1 : ℤ) : ℂ) =
      ((M₁ 1 0 : ℤ) : ℂ) * ((M₂ 0 1 : ℤ) : ℂ) + ((M₁ 1 1 : ℤ) : ℂ) * ((M₂ 1 1 : ℤ) : ℂ) := by
    have : (M₁ * M₂ : SL(2, ℤ)) 1 1 = M₁ 1 0 * M₂ 0 1 + M₁ 1 1 * M₂ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  rw [h10, h11]
  conv_rhs => rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hz]
  ring

private lemma denom_conj_fixed {g A : SL(2, ℤ)} {z₀ : ℍ} (hfix : A • z₀ = z₀) :
    UpperHalfPlane.denom (mapGL ℝ (g⁻¹ * A * g)) (g⁻¹ • z₀ : ℍ) =
      UpperHalfPlane.denom (mapGL ℝ A) z₀ := by
  have h1 := denom_mul_sl2z (g⁻¹ * A) g (g⁻¹ • z₀)
  have h2 := denom_mul_sl2z g⁻¹ A (g • (g⁻¹ • z₀))
  have h3 := denom_mul_sl2z g⁻¹ g (g⁻¹ • z₀)
  rw [smul_inv_smul] at h1 h2 h3
  rw [hfix] at h2
  rw [inv_mul_cancel] at h3
  have hden1 : UpperHalfPlane.denom (mapGL ℝ (1 : SL(2, ℤ))) (g⁻¹ • z₀ : ℍ) = 1 := by
    simp [UpperHalfPlane.denom]
  rw [hden1] at h3
  rw [h1, h2]
  calc UpperHalfPlane.denom (mapGL ℝ g⁻¹) z₀ * UpperHalfPlane.denom (mapGL ℝ A) z₀ *
          UpperHalfPlane.denom (mapGL ℝ g) (g⁻¹ • z₀ : ℍ)
      = (UpperHalfPlane.denom (mapGL ℝ g⁻¹) z₀ *
            UpperHalfPlane.denom (mapGL ℝ g) (g⁻¹ • z₀ : ℍ)) *
          UpperHalfPlane.denom (mapGL ℝ A) z₀ := by ring
    _ = 1 * UpperHalfPlane.denom (mapGL ℝ A) z₀ := by rw [← h3]
    _ = UpperHalfPlane.denom (mapGL ℝ A) z₀ := one_mul _

private lemma finitePart_smul_eventuallyEq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    (c : ℂ) (F : MeromorphicFunction X) (x : X) :
    (c • F).finitePart =ᶠ[𝓝[≠] x] fun y ↦ c * F.finitePart y := by
  rw [Algebra.smul_def]
  filter_upwards [MeromorphicFunction.finitePart_mul_eventuallyEq
    (algebraMap ℂ (MeromorphicFunction X) c) F x] with y hy
  simpa [MeromorphicFunction.finitePart_algebraMap] using hy

private lemma tendsto_ofComplex (z : ℍ) : Tendsto ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
  exact tendsto_id.congr' (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).symm

/-- Universal interior local monodromy identity at a point `z ∈ ℍ` fixed by `h⁻¹` (`h ∈ H`). -/
theorem interior_monodromy_of_fixed {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (h : H) (z : ℍ) (hfix : h.1⁻¹ • z = z) :
    (UpperHalfPlane.denom (mapGL ℝ h.1⁻¹) z) ^
        (-2 * (twistedDivisor hΓ hk e he u hu).coeff
          (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z)))) =
      (χ h : ℂ)⁻¹ * (UpperHalfPlane.denom (mapGL ℝ h.1⁻¹) z) ^ k := by
  set M : SL(2, ℤ) := h.1⁻¹
  set d : ℤ := (twistedDivisor hΓ hk e he u hu).coeff
    (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z)))
  let U : ℂ → ℂ := fun w ↦ u.finitePart (ofQuotient (Quotient.mk _ (ofComplex w)))
  let E : ℂ → ℂ := (e : ℍ → ℂ) ∘ ofComplex
  let Φ : ℂ → ℂ := fun w ↦ E w / U w
  -- 1. Compute `meromorphicOrderAt Φ z = d`.
  have hE_ana : AnalyticAt ℂ E (z : ℂ) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp e.holo').analyticOnNhd isOpen_upperHalfPlaneSet)
      (z : ℂ) z.im_pos
  have hE_ord : _root_.meromorphicOrderAt E (z : ℂ) =
      (TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z : WithTop ℤ) := by
    have hne_top : analyticOrderAt E (z : ℂ) ≠ ⊤ := by
      intro htop
      have hev := (analyticOrderAt_eq_top (f := E) (z₀ := (z : ℂ))).mp htop
      have hEq := ((UpperHalfPlane.mdifferentiable_iff.mp e.holo').analyticOnNhd
        isOpen_upperHalfPlaneSet).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (Convex.isPreconnected (convex_halfSpace_im_gt 0)) z.im_pos hev
      exact he (DFunLike.ext' (funext fun w ↦ by
        simpa [E, Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos] using hEq w.im_pos))
    rw [hE_ana.meromorphicOrderAt_eq, TauCeti.orderOfVanishingAt_def]
    cases hord : analyticOrderAt E (z : ℂ) with
    | top => exact (hne_top hord).elim
    | coe n =>
      rw [hE_ana.meromorphicOrderAt_eq, hord]
      rfl
  let F₀ : ℍ → ℂ :=
    u.finitePart ∘ ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)
  have hU_mero_rs : RiemannSurface.MeromorphicAt F₀ z :=
    (Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff
      (F := u.finitePart) (z := z)).mp (u.meromorphicAt_finitePart _)
  have hU_chart : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝[≠] (z : ℂ)] U := by
    have hnhds : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝 (z : ℂ)] U := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _
      rfl
    exact hnhds.filter_mono nhdsWithin_le_nhds
  have hU_mero : _root_.MeromorphicAt U (z : ℂ) :=
    (_root_.MeromorphicAt.meromorphicAt_congr hU_chart).mp
      ((RiemannSurface.meromorphicAt_def (f := F₀) (x := z)).mp hU_mero_rs)
  have hU_ord : _root_.meromorphicOrderAt U (z : ℂ) =
      ((pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord u : WithTop ℤ) := by
    have h1 := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk u.finitePart z
    rw [natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z, Nat.cast_one, one_mul] at h1
    rw [pointPlaceEquiv_ord Γ _ hu, MeromorphicFunction.order_apply, ← h1,
      RiemannSurface.meromorphicOrderAt_def]
    exact (_root_.meromorphicOrderAt_congr hU_chart).symm
  have hΦ_mero : _root_.MeromorphicAt Φ (z : ℂ) := hE_ana.meromorphicAt.div hU_mero
  have hΦ_ord : _root_.meromorphicOrderAt Φ (z : ℂ) = (d : WithTop ℤ) := by
    change _root_.meromorphicOrderAt (E / U) (z : ℂ) = _
    rw [meromorphicOrderAt_div hE_ana.meromorphicAt hU_mero, hE_ord, hU_ord]
    have hd_eq : d = (TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z : ℤ) -
        (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord u := by
      dsimp only [d]
      rw [twistedDivisor_def, WeilDivisor.coeff_sub,
        coeff_divisorOfModularForm_ofQuotient hΓ hk e he z,
        Divisor.coeff_principal, Units.val_mk0]
    rw [hd_eq]; rfl
  obtain ⟨G, hG_ana, hGz_ne, hΦ_eq⟩ := (meromorphicOrderAt_eq_int_iff hΦ_mero).mp hΦ_ord
  -- 2. Establish `Φ (M • w) = (χ h)⁻¹ * denom M w ^ k * Φ w` eventually on `𝓝[≠] z`.
  let μ : ℂ → ℂ := fun w ↦ ((M 0 0 : ℂ) * w + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * w + (M 1 1 : ℂ))
  have hμ_coe : ∀ w : ℍ, μ (w : ℂ) = ((M • w : ℍ) : ℂ) := fun w ↦ by
    rw [UpperHalfPlane.specialLinearGroup_apply]; rfl
  have hμ_z : μ (z : ℂ) = (z : ℂ) := by rw [hμ_coe, hfix]
  have hden_z : ((M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ)) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z
  have hμ_cont : ContinuousAt μ (z : ℂ) :=
    (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden_z)
  have hμ_tendsto : Tendsto μ (𝓝[≠] (z : ℂ)) (𝓝[≠] (z : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hμ_cont.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by rw [hμ_z]), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
      self_mem_nhdsWithin] with w hw hne
    change μ w ≠ (z : ℂ)
    have hμw : μ w = ((M • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := hμ_coe ⟨w, hw⟩
    rw [hμw]
    intro heq
    have hsm : M • (⟨w, hw⟩ : ℍ) = z := UpperHalfPlane.ext heq
    rw [← hfix] at hsm
    have : (⟨w, hw⟩ : ℍ) = z := (MulAction.injective M) hsm
    exact hne (congrArg UpperHalfPlane.coe this)
  -- Functional equation on `𝓝[≠] z` from `hu_coc h`.
  have hcoc_ev : ∀ᶠ w in 𝓝[≠] (z : ℂ),
      Φ (μ w) = (χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M (ofComplex w)) ^ k * Φ w := by
    classical
    let q : (Γ.map sl2zToPSL2R).CompactifiedQuotient → ℂ :=
      (quotMeromorphic hΓ (modularFormSlash M e) e).finitePart
    have hmap_tendsto : Tendsto (fun w : ℂ ↦ ofQuotient (Γ := Γ.map sl2zToPSL2R)
        (Quotient.mk _ (ofComplex w))) (𝓝[≠] (z : ℂ))
        (𝓝[≠] (ofQuotient (Quotient.mk _ z))) := by
      have h1 : Continuous (ofQuotient (Γ := Γ.map sl2zToPSL2R) ∘
          Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) :=
        (continuous_ofQuotient (Γ := Γ.map sl2zToPSL2R)).comp continuous_quotient_mk'
      have hcont_t : Tendsto (fun w : ℂ ↦ ofQuotient (Γ := Γ.map sl2zToPSL2R)
          (Quotient.mk _ (ofComplex w))) (𝓝 (z : ℂ))
          (𝓝 (ofQuotient (Quotient.mk _ z))) :=
        (h1.continuousAt.tendsto).comp (tendsto_ofComplex z)
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcont_t.mono_left nhdsWithin_le_nhds, ?_⟩
      -- Local injectivity of `ofQuotient ∘ mk` at `z` via `ProperlyDiscontinuousSMul` + `stab = 1`.
      have hdisc : ∀ᶠ w : ℍ in 𝓝 z,
          ofQuotient (Γ := Γ.map sl2zToPSL2R) (Quotient.mk _ w) =
            ofQuotient (Quotient.mk _ z) → w = z := by
        have hcomp : IsCompact (Metric.closedBall z 1) := isCompact_closedBall z 1
        have hfin : {γ : Γ.map sl2zToPSL2R |
            (γ • Metric.closedBall z 1 ∩ ({z} : Set ℍ)).Nonempty}.Finite :=
          ProperlyDiscontinuousSMul.finite_disjoint_inter_image hcomp isCompact_singleton
        let S : Finset (Γ.map sl2zToPSL2R) := hfin.toFinset.filter (· ≠ 1)
        have hstab1 : ∀ γ : Γ.map sl2zToPSL2R, γ • z = z → γ = 1 := fun γ hγ ↦ by
          have hcard := natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z
          have hsub : Subsingleton (MulAction.stabilizer (Γ.map sl2zToPSL2R) z) :=
            Finite.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨γ, hγ⟩ 1)
        have hopen_each : ∀ γ ∈ S, ∀ᶠ w : ℍ in 𝓝 z, γ • w ≠ z := fun γ hγ ↦ by
          have hγne : γ ≠ 1 := (Finset.mem_filter.mp hγ).2
          have hne_z : γ • z ≠ z := fun h0 ↦ hγne (hstab1 γ h0)
          exact (isOpen_ne.preimage (continuous_const_smul γ)).mem_nhds hne_z
        have hall : ∀ᶠ w : ℍ in 𝓝 z, ∀ γ ∈ S, γ • w ≠ z := by
          revert hopen_each
          induction S using Finset.induction_on with
          | empty => intro _; exact Filter.Eventually.of_forall (by simp)
          | @insert a s _ ih =>
            intro hopen
            have ha := hopen a (Finset.mem_insert_self a s)
            have hs := ih (fun γ hγ ↦ hopen γ (Finset.mem_insert_of_mem hγ))
            filter_upwards [ha, hs] with w hwa hws γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγs
            · exact hwa
            · exact hws γ hγs
        filter_upwards [Metric.ball_mem_nhds z one_pos, hall] with w hw hne_all heq
        have hq : Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) w =
            Quotient.mk _ z := ofQuotient_injective heq
        obtain ⟨γ, hγ⟩ := Quotient.exact hq
        change γ • z = w at hγ
        have hγinv : γ⁻¹ • w = z := by rw [← hγ, inv_smul_smul]
        have hmem_fin : γ⁻¹ ∈ hfin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨z, ⟨⟨w, Metric.ball_subset_closedBall hw, hγinv⟩, Set.mem_singleton z⟩⟩
        by_cases h1 : γ⁻¹ = 1
        · rw [h1, one_smul] at hγinv; exact hγinv
        · exact ((hne_all γ⁻¹ (Finset.mem_filter.mpr ⟨hmem_fin, h1⟩)) hγinv).elim
      filter_upwards [nhdsWithin_le_nhds ((tendsto_ofComplex z).eventually hdisc),
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
        self_mem_nhdsWithin] with w hdis hw hne
      intro heq
      have := hdis heq
      rw [ofComplex_apply_of_im_pos hw] at this
      exact hne (congrArg UpperHalfPlane.coe this)
    have hmul_ev := hmap_tendsto.eventually
      (MeromorphicFunction.finitePart_mul_eventuallyEq (characterCocycle hΓ χ e h) u
        (ofQuotient (Quotient.mk _ z)))
    have hsmul_ev := hmap_tendsto.eventually
      (finitePart_smul_eventuallyEq (χ h : ℂ)
        (quotMeromorphic hΓ (modularFormSlash M e) e) (ofQuotient (Quotient.mk _ z)))
    have hE_ne_ev : ∀ᶠ w in 𝓝[≠] (z : ℂ), E w ≠ 0 := by
      have : _root_.meromorphicOrderAt E (z : ℂ) ≠ ⊤ := by rw [hE_ord]; exact WithTop.coe_ne_top
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hE_ana.meromorphicAt).mp this
    have hU_ne_ev : ∀ᶠ w in 𝓝[≠] (z : ℂ), U w ≠ 0 := by
      have : _root_.meromorphicOrderAt U (z : ℂ) ≠ ⊤ := by rw [hU_ord]; exact WithTop.coe_ne_top
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hU_mero).mp this
    have hUμ_ne_ev : ∀ᶠ w in 𝓝[≠] (z : ℂ), U (μ w) ≠ 0 := hμ_tendsto.eventually hU_ne_ev
    have hEM_ne_ev : ∀ᶠ w in 𝓝[≠] (z : ℂ), E (μ w) ≠ 0 := hμ_tendsto.eventually hE_ne_ev
    filter_upwards [hmul_ev, hsmul_ev, hE_ne_ev, hU_ne_ev, hUμ_ne_ev, hEM_ne_ev,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)]
      with w hmul hsmul hEw hUw hUμw _ hw
    have hcoc_w := congrFun (congrArg MeromorphicFunction.finitePart (hu_coc h))
      (ofQuotient (Quotient.mk _ (ofComplex w)))
    have hgal_fp : (galoisAut Γ h.1 u).finitePart (ofQuotient (Quotient.mk _ (ofComplex w))) =
        U (μ w) := by
      rw [MeromorphicFunction.finitePart_def, galoisAut_apply, ← MeromorphicFunction.finitePart_def,
        galoisConj_ofQuotient]
      dsimp only [U]
      have hw' : ofComplex w = ⟨w, hw⟩ := ofComplex_apply_of_im_pos hw
      have hμ' : ofComplex (μ w) = M • (⟨w, hw⟩ : ℍ) := by
        rw [hμ_coe ⟨w, hw⟩]; exact ofComplex_apply_of_im_pos (M • (⟨w, hw⟩ : ℍ)).im_pos
      rw [hw', hμ']
    have hq_val : q (ofQuotient (Quotient.mk _ (ofComplex w))) =
        (modularFormSlash M e) (ofComplex w) / e (ofComplex w) :=
      MeromorphicFunction.finitePart_of_eq_coe
        (quotMeromorphic_ofQuotient_of_ne_zero hΓ (modularFormSlash M e) e
          (show e (ofComplex w) ≠ 0 from hEw))
    dsimp only [q] at hq_val
    rw [hgal_fp, hmul, Pi.mul_apply, characterCocycle_def, hsmul, hq_val] at hcoc_w
    have hslash_w : (modularFormSlash M e) (ofComplex w) =
        E (μ w) * (UpperHalfPlane.denom M (ofComplex w)) ^ (-k) := by
      rw [modularFormSlash_coe, ModularForm.SL_slash_apply]
      have hw' : ofComplex w = ⟨w, hw⟩ := ofComplex_apply_of_im_pos hw
      have hμ' : ofComplex (μ w) = M • (⟨w, hw⟩ : ℍ) := by
        rw [hμ_coe ⟨w, hw⟩]; exact ofComplex_apply_of_im_pos (M • (⟨w, hw⟩ : ℍ)).im_pos
      simp only [E, Function.comp_apply, hw', hμ']
    rw [hslash_w] at hcoc_w
    have hden_ne : (UpperHalfPlane.denom M (ofComplex w)) ^ k ≠ 0 :=
      zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero M (ofComplex w))
    have hχ_ne : (χ h : ℂ) ≠ 0 := Units.ne_zero (χ h)
    dsimp only [Φ]
    have hzpow : (UpperHalfPlane.denom M (ofComplex w)) ^ (-k) =
        ((UpperHalfPlane.denom M (ofComplex w)) ^ k)⁻¹ := _root_.zpow_neg _ _
    rw [hzpow] at hcoc_w
    change U (μ w) = (χ h : ℂ) * (E (μ w) * ((UpperHalfPlane.denom M (ofComplex w)) ^ k)⁻¹ / E w) *
      U w at hcoc_w
    field_simp [hUw, hUμw, hEw, hden_ne, hχ_ne] at hcoc_w ⊢
    linear_combination -hcoc_w
  -- 3. Substitute `Φ w = (w - z)^d * G w` and take the limit `w → z`.
  have hlim_eq : ∀ᶠ w in 𝓝[≠] (z : ℂ),
      ((UpperHalfPlane.denom M (ofComplex w) * UpperHalfPlane.denom M z)⁻¹) ^ d * G (μ w) =
        (χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M (ofComplex w)) ^ k * G w := by
    filter_upwards [hΦ_eq, hμ_tendsto.eventually hΦ_eq, hcoc_ev,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
      self_mem_nhdsWithin] with w hΦw hΦμw hcoc hw hne
    have hsub : w - (z : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hmob : μ w - (z : ℂ) =
        (w - (z : ℂ)) / (UpperHalfPlane.denom M (ofComplex w) * UpperHalfPlane.denom M z) := by
      have hw' : ofComplex w = ⟨w, hw⟩ := ofComplex_apply_of_im_pos hw
      rw [hw', hμ_coe ⟨w, hw⟩]
      conv_lhs => rw [← hfix]
      exact mobius_sub_eq_div_denom (M := M) ⟨w, hw⟩ z
    simp only [smul_eq_mul] at hΦw hΦμw
    rw [hΦμw, hΦw, hmob, div_eq_mul_inv, mul_zpow] at hcoc
    have hpow_ne : (w - (z : ℂ)) ^ d ≠ 0 := zpow_ne_zero d hsub
    have h1 : (w - (z : ℂ)) ^ d *
        (((UpperHalfPlane.denom M (ofComplex w) * UpperHalfPlane.denom M z)⁻¹) ^ d * G (μ w)) =
        (w - (z : ℂ)) ^ d *
          ((χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M (ofComplex w)) ^ k * G w) := by
      linear_combination hcoc
    exact mul_left_cancel₀ hpow_ne h1
  have hden_tendsto : Tendsto (fun w : ℂ ↦ UpperHalfPlane.denom M (ofComplex w))
      (𝓝[≠] (z : ℂ)) (𝓝 (UpperHalfPlane.denom M z)) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ ((M 1 0 : ℂ) * w + (M 1 1 : ℂ))) (z : ℂ) :=
      (continuousAt_const.mul continuousAt_id).add continuousAt_const
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw
    simp [UpperHalfPlane.denom, ofComplex_apply_of_im_pos hw]
  have hden_z_ne : UpperHalfPlane.denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
  have hlhs_tendsto : Tendsto (fun w : ℂ ↦
      ((UpperHalfPlane.denom M (ofComplex w) * UpperHalfPlane.denom M z)⁻¹) ^ d * G (μ w))
      (𝓝[≠] (z : ℂ))
      (𝓝 (((UpperHalfPlane.denom M z * UpperHalfPlane.denom M z)⁻¹) ^ d * G (z : ℂ))) := by
    refine ((hden_tendsto.mul_const _).inv₀ (mul_ne_zero hden_z_ne hden_z_ne) |>.zpow₀ d
      (Or.inl (inv_ne_zero (mul_ne_zero hden_z_ne hden_z_ne)))).mul ?_
    exact (hG_ana.continuousAt.tendsto.comp (hμ_tendsto.mono_right nhdsWithin_le_nhds))
  have hrhs_tendsto : Tendsto (fun w : ℂ ↦
      (χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M (ofComplex w)) ^ k * G w)
      (𝓝[≠] (z : ℂ))
      (𝓝 ((χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M z) ^ k * G (z : ℂ))) := by
    refine ((tendsto_const_nhds.mul (hden_tendsto.zpow₀ k (Or.inl hden_z_ne)))).mul
      (hG_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim := tendsto_nhds_unique (hlhs_tendsto.congr' hlim_eq) hrhs_tendsto
  have hcancel := mul_right_cancel₀ hGz_ne hlim
  have hpow_eq : ((UpperHalfPlane.denom M z * UpperHalfPlane.denom M z)⁻¹) ^ d =
      (UpperHalfPlane.denom M z) ^ (-2 * d) := by
    rw [← sq, ← zpow_natCast (UpperHalfPlane.denom M z) 2, ← _root_.zpow_neg, ← _root_.zpow_mul]
    rfl
  change (UpperHalfPlane.denom M z) ^ (-2 * d) = (χ h : ℂ)⁻¹ * (UpperHalfPlane.denom M z) ^ k
  rw [← hpow_eq]
  exact hcancel

/-- Order-2 elliptic local monodromy congruence at `g⁻¹ • I`. -/
theorem ellipticTwo_monodromy {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (g : SL(2, ℤ)) (hc : (g : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((twistedDivisor hΓ hk e he u hu).coeff
          (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)))) : ℂ) / 2) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
        (ellipticTwoChar χ (g : SL(2, ℤ) ⧸ H) hc : ℂ) := by
  have hs : g⁻¹ * ModularGroup.S * g ∈ H := mem_ellipticTwoCosets_iff.mp hc
  let sH : H := ⟨g⁻¹ * ModularGroup.S * g, hs⟩
  have hSinv_fix : (ModularGroup.S⁻¹ : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    have hS : (ModularGroup.S : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul]
      simp [UpperHalfPlane.coe_I]
    rw [inv_smul_eq_iff]; exact hS.symm
  have hs_inv : sH.1⁻¹ = g⁻¹ * ModularGroup.S⁻¹ * g := by dsimp only [sH]; group
  have hfix : sH.1⁻¹ • (g⁻¹ • UpperHalfPlane.I) = g⁻¹ • UpperHalfPlane.I := by
    rw [hs_inv, mul_smul, mul_smul, smul_inv_smul, hSinv_fix]
  have hmon := interior_monodromy_of_fixed hΓ hk χ he hu hu_coc sH (g⁻¹ • UpperHalfPlane.I) hfix
  have hden : UpperHalfPlane.denom (mapGL ℝ sH.1⁻¹) (g⁻¹ • UpperHalfPlane.I : ℍ) = -Complex.I := by
    rw [hs_inv, denom_conj_fixed hSinv_fix]
    have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hSinv, denom_mapGL_eq]
    simp [ModularGroup.S, UpperHalfPlane.coe_I]
  set d : ℤ := (twistedDivisor hΓ hk e he u hu).coeff
    (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))))
  rw [hden] at hmon
  have hlhs : (-Complex.I) ^ (-2 * d) = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2) := by
    have hnegI2 : (-Complex.I) ^ (-2 : ℤ) = (-1 : ℂ) := by
      rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, neg_sq,
        Complex.I_sq, inv_neg, inv_one]
    rw [_root_.zpow_mul, hnegI2]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / 2 = (d : ℂ) * (Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hrhs_pow : (-Complex.I) ^ k = (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4))⁻¹ := by
    have hI : Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I / 4 = Real.pi / 2 * Complex.I := by ring
      rw [harg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4 =
        (k : ℂ) * (2 * Real.pi * Complex.I / 4) := by ring
    rw [harg, Complex.exp_int_mul, hI, ← _root_.inv_zpow, inv_I]
  rw [hlhs, hrhs_pow] at hmon
  have hsq1 : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2) *
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / 2 +
        2 * Real.pi * Complex.I * (d : ℂ) / 2 = (d : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [ellipticTwoChar_mk]
  have hinv := congrArg Inv.inv hmon
  simp only [mul_inv, inv_inv] at hinv
  have hself_inv : (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2))⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 2) :=
    inv_eq_of_mul_eq_one_right hsq1
  rw [hself_inv] at hinv
  rw [hinv, mul_comm]

/-- Order-3 elliptic local monodromy congruence at `g⁻¹ • ρ`. -/
theorem ellipticThree_monodromy {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (g : SL(2, ℤ)) (hc : (g : SL(2, ℤ) ⧸ H) ∈ ellipticThreeCosets H) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((twistedDivisor hΓ hk e he u hu).coeff
          (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)))) : ℂ) / 3) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
        (ellipticThreeChar χ (g : SL(2, ℤ) ⧸ H) hc : ℂ) := by
  have hr : g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ H := mem_ellipticThreeCosets_iff.mp hc
  let rH : H := ⟨g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g, hr⟩
  have hST : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) =
      ⟨!![0, -1; 1, 1], by decide⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hρ : (UpperHalfPlane.ρ : ℂ) = -1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [UpperHalfPlane.ρ]
  have hST_fix : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) • UpperHalfPlane.ρ =
      UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext
    have hval : (((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) • UpperHalfPlane.ρ : ℍ) : ℂ) =
        (-1 : ℂ) / ((UpperHalfPlane.ρ : ℂ) + 1) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      change (((((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 0 0 : ℤ) : ℝ) : ℂ) *
            (UpperHalfPlane.ρ : ℂ) +
          ((((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 0 1 : ℤ) : ℝ) : ℂ)) /
        (((((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 0 : ℤ) : ℝ) : ℂ) *
            (UpperHalfPlane.ρ : ℂ) +
          ((((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 1 : ℤ) : ℝ) : ℂ)) = _
      simp [hST]
    rw [hval]
    have hden_ne : (UpperHalfPlane.ρ : ℂ) + 1 ≠ 0 := by
      rw [hρ]; intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
    rw [div_eq_iff hden_ne, hρ]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ring_nf; rw [Complex.I_sq, hsq3]; ring
  have hr_inv : rH.1⁻¹ = g⁻¹ * (ModularGroup.S * ModularGroup.T) * g := by dsimp only [rH]; group
  have hfix : rH.1⁻¹ • (g⁻¹ • UpperHalfPlane.ρ) = g⁻¹ • UpperHalfPlane.ρ := by
    rw [hr_inv, mul_smul, mul_smul, smul_inv_smul, hST_fix]
  have hmon := interior_monodromy_of_fixed hΓ hk χ he hu hu_coc rH (g⁻¹ • UpperHalfPlane.ρ) hfix
  have hden : UpperHalfPlane.denom (mapGL ℝ rH.1⁻¹) (g⁻¹ • UpperHalfPlane.ρ : ℍ) =
      Complex.exp (2 * Real.pi * Complex.I / 6) := by
    rw [hr_inv, denom_conj_fixed hST_fix]
    have hden0 : UpperHalfPlane.denom (mapGL ℝ (ModularGroup.S * ModularGroup.T : SL(2, ℤ)))
        UpperHalfPlane.ρ = (UpperHalfPlane.ρ : ℂ) + 1 := by
      rw [denom_mapGL_eq]; simp [hST]
    rw [hden0]
    have harg : 2 * (Real.pi : ℂ) * Complex.I / 6 = (Real.pi / 3 : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I,
      show (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext
    · simp [UpperHalfPlane.ρ]; norm_num
    · simp [UpperHalfPlane.ρ]
  set d : ℤ := (twistedDivisor hΓ hk e he u hu).coeff
    (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))))
  rw [hden] at hmon
  have hlhs : (Complex.exp (2 * Real.pi * Complex.I / 6)) ^ (-2 * d) =
      (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / 3))⁻¹ := by
    rw [← Complex.exp_int_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hrhs_pow : (Complex.exp (2 * Real.pi * Complex.I / 6)) ^ k =
      (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6))⁻¹ := by
    rw [← Complex.exp_int_mul, ← Complex.exp_neg]
    congr 1; ring
  rw [hlhs, hrhs_pow] at hmon
  have hinv := congrArg Inv.inv hmon
  simp only [mul_inv, inv_inv] at hinv
  rw [ellipticThreeChar_mk, hinv, mul_comm]

/-- Cusp local monodromy congruence at `g • ∞`. -/
theorem cusp_monodromy {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    (hneg : (-1 : SL(2, ℤ)) ∈ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (g : SL(2, ℤ)) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((twistedDivisor hΓ hk e he u hu).coeff
          (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))) : ℂ) /
        (localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          (ofCusp (Γ.cuspOrbitOfSL2Z g)) : ℂ)) =
      (cuspChar H hneg χ (H.cuspOrbitOfSL2Z g) : ℂ) := by
  let wΓ := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
  let wH := cuspWidth H (H.cuspOrbitOfSL2Z g)
  let ep := localMultiplicity
    (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
    (ofCusp (Γ.cuspOrbitOfSL2Z g))
  have hw_eq : wΓ = wH * ep := cuspWidth_eq_mul_localMultiplicity hle g
  have hwΓ_pos : 0 < wΓ := cuspWidth_pos Γ _
  have hwH_pos : 0 < wH := cuspWidth_pos H _
  have hep_pos : 0 < ep := localMultiplicity_compactifiedQuotientMap_pos hle _
  let hH : H := ⟨g * ModularGroup.T ^ wH * g⁻¹, conj_T_pow_cuspWidth_mem hneg g⟩
  obtain ⟨D, -, hDscal, hDorb, hDw, -⟩ := exists_cuspDatum_of_sl2z hΓ g
  let E_cusp : ℂ → ℂ := UpperHalfPlane.cuspFunction (wΓ : ℝ) ((e : ℍ → ℂ) ∣[k] g)
  let U_cusp : ℂ → ℂ := TauCeti.Subgroup.CuspDatum.cuspExtension D
    (fun z : ℍ ↦ u.finitePart (ofQuotient (Quotient.mk _ z)))
  let Ψ : ℂ → ℂ := fun q ↦ E_cusp q / U_cusp q
  set d : ℤ := (twistedDivisor hΓ hk e he u hu).coeff
    (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)))
  -- 1. `meromorphicOrderAt Ψ 0 = d`.
  have hE_ana : AnalyticAt ℂ E_cusp 0 := analyticAt_cuspFunction_slash hΓ e g
  have hE_ord : _root_.meromorphicOrderAt E_cusp 0 =
      ((TauCeti.qExpansionOrderAtCusp (wΓ : ℝ) ((e : ℍ → ℂ) ∣[k] g) : ℤ) : WithTop ℤ) := by
    rw [hE_ana.meromorphicOrderAt_eq, TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hE_ana]
    have hntop := analyticOrderAt_cuspFunction_slash_ne_top hΓ he g
    cases hord : analyticOrderAt E_cusp 0 with
    | top => exact (hntop hord).elim
    | coe n => rfl
  have hU_mero : _root_.MeromorphicAt U_cusp 0 := by
    have hm := u.meromorphicAt_finitePart (ofCusp (Γ.cuspOrbitOfSL2Z g))
    rw [← hDorb, Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D (fun _ ↦ rfl)] at hm
    exact hm
  have hU_ord : _root_.meromorphicOrderAt U_cusp 0 =
      ((pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord u : WithTop ℤ) := by
    have h1 := pointPlaceEquiv_ord Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)) hu
    rw [MeromorphicFunction.order_apply, ← hDorb,
      Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D (fun _ ↦ rfl)] at h1
    rw [← hDorb]
    exact h1.symm
  have hΨ_mero : _root_.MeromorphicAt Ψ 0 := hE_ana.meromorphicAt.div hU_mero
  have hΨ_ord : _root_.meromorphicOrderAt Ψ 0 = (d : WithTop ℤ) := by
    change _root_.meromorphicOrderAt (E_cusp / U_cusp) 0 = _
    rw [meromorphicOrderAt_div hE_ana.meromorphicAt hU_mero, hE_ord, hU_ord]
    have hd_eq : d = (TauCeti.qExpansionOrderAtCusp (wΓ : ℝ) ((e : ℍ → ℂ) ∣[k] g) : ℤ) -
        (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord u := by
      dsimp only [d]
      rw [twistedDivisor_def, WeilDivisor.coeff_sub,
        coeff_divisorOfModularForm_ofCusp hΓ hk e he g, Divisor.coeff_principal, Units.val_mk0]
    rw [hd_eq]; rfl
  obtain ⟨G, hG_ana, hG0_ne, hΨ_eq⟩ := (meromorphicOrderAt_eq_int_iff hΨ_mero).mp hΨ_ord
  -- 2. Evaluate along `τ_n = (n + 1) * I` and `q_n = exp(2πi τ_n / wΓ)`.
  let τ : ℕ → ℍ := fun n ↦
    ⟨((n + 1 : ℕ) : ℂ) * Complex.I, by
      simp only [Nat.cast_add, Nat.cast_one, Complex.mul_im, Complex.add_re, Complex.natCast_re,
        Complex.one_re, Complex.I_im, mul_one, Complex.add_im, Complex.natCast_im, Complex.one_im,
        add_zero, Complex.I_re, mul_zero]; positivity⟩
  let q : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (τ n : ℂ) / (wΓ : ℂ))
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (ep : ℂ))
  have hq_ne : ∀ n, q n ≠ 0 := fun n ↦ Complex.exp_ne_zero _
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hq_tendsto : Tendsto q atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hq_ne⟩
    have hnorm : Tendsto (fun n : ℕ ↦ ‖q n‖) atTop (𝓝 0) := by
      have hre : ∀ n : ℕ, ‖q n‖ = Real.exp (-(2 * Real.pi / (wΓ : ℝ)) * ((n : ℝ) + 1)) := fun n ↦ by
        rw [Complex.norm_exp]
        congr 1
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (τ n : ℂ) / (wΓ : ℂ) =
            ((-(2 * Real.pi / (wΓ : ℝ)) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
          change 2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℂ) * Complex.I) / (wΓ : ℂ) = _
          push_cast
          linear_combination (2 * (Real.pi : ℂ) * ((n : ℂ) + 1) / (wΓ : ℂ)) * Complex.I_sq
        rw [harg, Complex.ofReal_re]
      simp_rw [hre]
      have hc : 0 < 2 * Real.pi / (wΓ : ℝ) := by positivity
      exact Real.tendsto_exp_atBot.comp <|
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hζq_tendsto : Tendsto (fun n ↦ ζ * q n) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hq_tendsto.mono_right nhdsWithin_le_nhds).const_mul ζ,
      Filter.Eventually.of_forall fun n ↦ mul_ne_zero hζ_ne (hq_ne n)⟩
  -- Pointwise evaluation `E_cusp (q n) = (e ∣[k] g) (τ n)` and `U_cusp (q n) = u.fp ([g • τ n])`.
  have hU_per : Function.Periodic ((fun z : ℍ ↦ u.finitePart (ofQuotient (Quotient.mk _ (g • z))))
      ∘ ofComplex) (wΓ : ℝ) := by
    have hDper := TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D
      (fun z : ℍ ↦ u.finitePart (ofQuotient (Quotient.mk _ z))) (fun γ z ↦ by
        congr 1; apply congrArg ofQuotient; apply Quotient.sound
        exact ⟨γ, rfl⟩)
    rw [hDw] at hDper
    have hscal : ∀ z : ℍ, D.scaling⁻¹ • z = g • z := fun z ↦ by
      rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    simpa [Function.comp_def, hscal] using hDper
  have hU_cusp_eq : ∀ z : ℍ, U_cusp (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (wΓ : ℂ))) =
      u.finitePart (ofQuotient (Quotient.mk _ (g • z))) := fun z ↦ by
    have hscal : ∀ w : ℍ, D.scaling⁻¹ • w = g • w := fun w ↦ by
      rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    dsimp only [U_cusp]
    rw [TauCeti.Subgroup.CuspDatum.cuspExtension_def, hDw]
    simpa [hscal, Function.Periodic.qParam] using
      UpperHalfPlane.eq_cuspFunction z (Nat.cast_pos.mpr hwΓ_pos).ne' hU_per
  have hE_cusp_eq : ∀ z : ℍ, E_cusp (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (wΓ : ℂ))) =
      ((e : ℍ → ℂ) ∣[k] g) z := fun z ↦
    UpperHalfPlane.eq_cuspFunction z (Nat.cast_pos.mpr hwΓ_pos).ne'
      (periodic_slash_cuspWidth hΓ e g)
  let τ' : ℕ → ℍ := fun n ↦ (-(wH : ℝ)) +ᵥ τ n
  have hζq_exp : ∀ n, ζ * q n =
      Complex.exp (2 * Real.pi * Complex.I * (τ' n : ℂ) / (wΓ : ℂ)) := fun n ↦ by
    dsimp only [ζ, q, τ']
    rw [← Complex.exp_add]
    congr 1
    have hcoe : ((τ' n : ℍ) : ℂ) = (τ n : ℂ) - (wH : ℂ) := by
      simp [τ', UpperHalfPlane.coe_vadd]; ring
    rw [hcoe, hw_eq]; push_cast
    have hwH_ne : (wH : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwH_pos.ne'
    have hep_ne : (ep : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hep_pos.ne'
    field_simp [hwH_ne, hep_ne]; ring
  -- `g • (τ' n) = hH.1⁻¹ • (g • τ n)`.
  have hshift_smul : ∀ n, g • (τ' n) = hH.1⁻¹ • (g • τ n) := fun n ↦ by
    have hT : (ModularGroup.T ^ (-(wH : ℤ))) • τ n = τ' n := by
      apply UpperHalfPlane.ext
      rw [ModularGroup.coe_T_zpow_smul_eq]
      simp [τ', UpperHalfPlane.coe_vadd]; ring
    have hinv : hH.1⁻¹ = g * ModularGroup.T ^ (-(wH : ℤ)) * g⁻¹ := by
      dsimp only [hH]; rw [_root_.zpow_neg, zpow_natCast]; group
    rw [hinv, mul_smul, mul_smul, inv_smul_smul, hT]
  -- Pull back `hu_coc hH` along `n ↦ ofQuotient ⟦g • τ n⟧ → ofCusp (Γ.cuspOrbitOfSL2Z g)`.
  have hx_tendsto : Tendsto (fun n ↦ ofQuotient (Γ := Γ.map sl2zToPSL2R)
      (Quotient.mk _ (g • τ n))) atTop (𝓝[≠] (ofCusp (Γ.cuspOrbitOfSL2Z g))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ fun h ↦ by cases h⟩
    have him : Tendsto (fun n : ℕ ↦ (D.scaling • (g • τ n)).im) atTop atTop := by
      have hsc : ∀ n : ℕ, (D.scaling • (g • τ n)).im = (n : ℝ) + 1 := fun n ↦ by
        rw [hDscal, ← UpperHalfPlane.sl2zToPSL2R_smul, inv_smul_smul]
        change ((((n + 1 : ℕ) : ℂ) * Complex.I)).im = (n : ℝ) + 1
        simp
      simp_rw [hsc]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlim := (Subgroup.CompactifiedQuotient.tendsto_ofQuotient_quotientMk_nhds_ofCusp D).comp
      (Filter.tendsto_comap_iff.mpr him)
    rwa [hDorb] at hlim
  have hmul_ev := hx_tendsto.eventually
    (MeromorphicFunction.finitePart_mul_eventuallyEq (characterCocycle hΓ χ e hH) u
      (ofCusp (Γ.cuspOrbitOfSL2Z g)))
  have hsmul_ev := hx_tendsto.eventually
    (finitePart_smul_eventuallyEq (χ hH : ℂ)
      (quotMeromorphic hΓ (modularFormSlash hH.1⁻¹ e) e) (ofCusp (Γ.cuspOrbitOfSL2Z g)))
  have hE_ne_ev : ∀ᶠ n in atTop, E_cusp (q n) ≠ 0 := by
    have : _root_.meromorphicOrderAt E_cusp 0 ≠ ⊤ := by rw [hE_ord]; exact WithTop.coe_ne_top
    exact hq_tendsto.eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hE_ana.meromorphicAt).mp this)
  have hU_ne_ev : ∀ᶠ n in atTop, U_cusp (q n) ≠ 0 := by
    have : _root_.meromorphicOrderAt U_cusp 0 ≠ ⊤ := by rw [hU_ord]; exact WithTop.coe_ne_top
    exact hq_tendsto.eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hU_mero).mp this)
  have hUζ_ne_ev : ∀ᶠ n in atTop, U_cusp (ζ * q n) ≠ 0 := by
    have : _root_.meromorphicOrderAt U_cusp 0 ≠ ⊤ := by rw [hU_ord]; exact WithTop.coe_ne_top
    exact hζq_tendsto.eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hU_mero).mp this)
  -- Derive `ζ ^ d * G (ζ * q n) = (χ hH)⁻¹ * G (q n)` eventually.
  have hG_ev : ∀ᶠ n in atTop, ζ ^ d * G (ζ * q n) = (χ hH : ℂ)⁻¹ * G (q n) := by
    filter_upwards [hq_tendsto.eventually hΨ_eq, hζq_tendsto.eventually hΨ_eq,
      hmul_ev, hsmul_ev, hE_ne_ev, hU_ne_ev, hUζ_ne_ev]
      with n hΨn hΨζn hmul hsmul hEn hUn hUζn
    have hEg_ne : e (g • τ n) ≠ 0 := by
      have h1 := hE_cusp_eq (τ n)
      rw [h1, ModularForm.SL_slash_apply] at hEn
      exact left_ne_zero_of_mul hEn
    have hcoc_n := congrFun (congrArg MeromorphicFunction.finitePart (hu_coc hH))
      (ofQuotient (Quotient.mk _ (g • τ n)))
    have hgal_fp : (galoisAut Γ hH.1 u).finitePart (ofQuotient (Quotient.mk _ (g • τ n))) =
        U_cusp (ζ * q n) := by
      rw [MeromorphicFunction.finitePart_def, galoisAut_apply, ← MeromorphicFunction.finitePart_def,
        galoisConj_ofQuotient, ← hshift_smul n, ← hU_cusp_eq (τ' n), ← hζq_exp n]
    have hq_val : (quotMeromorphic hΓ (modularFormSlash hH.1⁻¹ e) e).finitePart
        (ofQuotient (Quotient.mk _ (g • τ n))) =
        (modularFormSlash hH.1⁻¹ e) (g • τ n) / e (g • τ n) :=
      MeromorphicFunction.finitePart_of_eq_coe
        (quotMeromorphic_ofQuotient_of_ne_zero hΓ _ _ hEg_ne)
    rw [hgal_fp, hmul, Pi.mul_apply, characterCocycle_def, hsmul, hq_val, ← hU_cusp_eq (τ n)]
      at hcoc_n
    have hrat_E : (modularFormSlash hH.1⁻¹ e) (g • τ n) / e (g • τ n) =
        E_cusp (ζ * q n) / E_cusp (q n) := by
      rw [hζq_exp n, hE_cusp_eq (τ' n), hE_cusp_eq (τ n), modularFormSlash_coe]
      have hden_g : (UpperHalfPlane.denom g (τ n)) ^ (-k) ≠ 0 :=
        zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero g (τ n))
      have h1 : (((e : ℍ → ℂ) ∣[k] hH.1⁻¹) (g • τ n)) * (UpperHalfPlane.denom g (τ n)) ^ (-k) =
          (((e : ℍ → ℂ) ∣[k] hH.1⁻¹) ∣[k] g) (τ n) := (ModularForm.SL_slash_apply _ g (τ n)).symm
      have h2 : (((e : ℍ → ℂ) ∣[k] hH.1⁻¹) ∣[k] g) (τ n) = ((e : ℍ → ℂ) ∣[k] g) (τ' n) := by
        rw [← SlashAction.slash_mul]
        have hmul_g : hH.1⁻¹ * g = g * ModularGroup.T ^ (-(wH : ℤ)) := by
          dsimp only [hH]; rw [_root_.zpow_neg, zpow_natCast]; group
        rw [hmul_g, SlashAction.slash_mul, ModularForm.SL_slash_apply]
        have hT : (ModularGroup.T ^ (-(wH : ℤ))) • τ n = τ' n := by
          apply UpperHalfPlane.ext
          rw [ModularGroup.coe_T_zpow_smul_eq]; simp [τ', UpperHalfPlane.coe_vadd]; ring
        have hdenT : UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ (-(wH : ℤ)))) (τ n) = 1 := by
          have h10 := congrFun (congrFun (ModularGroup.coe_T_zpow (-(wH : ℤ))) 1) 0
          have h11 := congrFun (congrFun (ModularGroup.coe_T_zpow (-(wH : ℤ))) 1) 1
          rw [denom_mapGL_eq, h10, h11]
          simp
        change ((e : ℍ → ℂ) ∣[k] g) ((ModularGroup.T ^ (-(wH : ℤ))) • τ n) *
            (UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ (-(wH : ℤ)))) (τ n)) ^ (-k) = _
        rw [hT, hdenT, _root_.one_zpow, mul_one]
      rw [← mul_div_mul_right _ _ hden_g, h1, h2, ← ModularForm.SL_slash_apply]
    rw [hrat_E] at hcoc_n
    have hΨ_rel : Ψ (ζ * q n) = (χ hH : ℂ)⁻¹ * Ψ (q n) := by
      dsimp only [Ψ]
      have hχ_ne : (χ hH : ℂ) ≠ 0 := Units.ne_zero _
      change U_cusp (ζ * q n) = (χ hH : ℂ) * (E_cusp (ζ * q n) / E_cusp (q n)) * U_cusp (q n)
        at hcoc_n
      field_simp [hUn, hUζn, hEn, hχ_ne] at hcoc_n ⊢
      linear_combination -hcoc_n
    simp only [sub_zero, smul_eq_mul] at hΨn hΨζn
    rw [hΨζn, hΨn, mul_zpow] at hΨ_rel
    have hqpow : (q n) ^ d ≠ 0 := zpow_ne_zero d (hq_ne n)
    have hcancel : (q n) ^ d * (ζ ^ d * G (ζ * q n)) = (q n) ^ d * ((χ hH : ℂ)⁻¹ * G (q n)) := by
      linear_combination hΨ_rel
    exact mul_left_cancel₀ hqpow hcancel
  have hlhs_t : Tendsto (fun n ↦ ζ ^ d * G (ζ * q n)) atTop (𝓝 (ζ ^ d * G 0)) :=
    (hG_ana.continuousAt.tendsto.comp (hζq_tendsto.mono_right nhdsWithin_le_nhds)).const_mul _
  have hrhs_t : Tendsto (fun n ↦ (χ hH : ℂ)⁻¹ * G (q n)) atTop (𝓝 ((χ hH : ℂ)⁻¹ * G 0)) :=
    (hG_ana.continuousAt.tendsto.comp (hq_tendsto.mono_right nhdsWithin_le_nhds)).const_mul _
  have hlim := mul_right_cancel₀ hG0_ne (tendsto_nhds_unique (hlhs_t.congr' hG_ev) hrhs_t)
  have hζd : ζ ^ d = (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (ep : ℂ)))⁻¹ := by
    dsimp only [ζ]
    rw [← Complex.exp_int_mul, ← Complex.exp_neg]
    congr 1; ring
  rw [hζd] at hlim
  have hinv := congrArg Inv.inv hlim
  simp only [inv_inv] at hinv
  rw [cuspChar_ofSL2Z]
  exact hinv


end PaperLib.VectorValuedModular

end
