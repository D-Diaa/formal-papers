/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteCZOperators
public import Mathlib.Analysis.Fourier.AddCircleMulti

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Calderón–Zygmund Continuity on `H^p(ℤ^n)`: Non-Convolution and Convolution Operators

Continuity of regular discrete Calderón–Zygmund operators on discrete atomic Hardy spaces
`H^{p, q, s}_{at}(ℤ^n)` (`1 ≤ n`, `0 < p ≤ 1`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZAdjointCancel`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteConvCZOperator`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.exists_scale_rescaled_isDiscreteCubeMolecule_of_cz`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_operator_le_mul_of_atoms`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_cz_p_eq_one`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_cz`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZOperator.hardy_bound_of_adjointCancel`,
  `PaperLib.BozaCarroDiscreteHardy.summable_one_add_norm_pow_mul_conv_cz_atom`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_multiPow_mul_conv_cz_atom_eq_zero`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_conv_cz`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteConvCZOperator.hardy_bound`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteConvCZOperator.lp_bound`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

private noncomputable abbrev torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle

private lemma mFourier_coe_apply {d : Type*} [Fintype d] (k : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier k (fun i ↦ (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  change (∏ i : d, fourier (k i) (x i : AddCircle (1 : ℝ))) = _
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_mFourier_apply {n : ℕ} (j : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier j x‖ = 1 := by
  simp [UnitAddTorus.mFourier, norm_prod, fourier_apply]

private lemma hardyEPow_atom_le_of_molecule_bound {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞}
    {s : ℕ} {g : (Fin n → ℤ) → ℂ} {C_mol C_dec : ℝ} (hC_mol : 0 < C_mol)
    (hbd : discreteAtomicHardyEPow n p q s ((C_mol⁻¹ : ℂ) • g) ≤ ENNReal.ofReal C_dec) :
    discreteAtomicHardyEPow n p q s g ≤ ENNReal.ofReal (C_mol ^ p * C_dec) := by
  rw [discreteAtomicHardyEPow_smul hp₀, ← ofReal_norm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hC_mol.le, ENNReal.ofReal_inv_of_pos hC_mol, ENNReal.inv_rpow,
    ENNReal.ofReal_rpow_of_nonneg hC_mol.le hp₀.le] at hbd
  have hCne0 : ENNReal.ofReal (C_mol ^ p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hC_mol p)).ne'
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (C_mol ^ p))) hbd
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hCne0 ENNReal.ofReal_ne_top, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_mol.le p)] at hmul

private lemma hardy_bound_of_epow_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} {s : ℕ}
    {f g : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) {C : ℝ} (hC : 0 < C)
    (hpow : discreteAtomicHardyEPow n p q s g ≤
      ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f) :
    MemDiscreteAtomicHardy n p q s g ∧
      discreteAtomicHardyNorm n p q s g ≤ C ^ (1 / p) * discreteAtomicHardyNorm n p q s f := by
  refine ⟨hpow.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf), ?_⟩
  have hen := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp₀.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
    ENNReal.ofReal_rpow_of_nonneg hC.le (one_div_nonneg.mpr hp₀.le),
    ← discreteAtomicHardyENorm_def, ← discreteAtomicHardyENorm_def] at hen
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hf.ne)) hen
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hC.le _)] at htr

/-- Every `(p, ∞, s_at)`-atom (`s_ker ≤ s_at`) whose Calderón–Zygmund image satisfies vanishing
moments up to `discreteHardyOrder n p` maps, up to uniform constant rescaling, into an
explicit-scale `(p, 2, discreteHardyOrder n p, ε)` cube molecule whenever
`n (p⁻¹ - 1) < s_ker + δ` and `n * ε < s_ker + δ - n (p⁻¹ - 1)`. -/
theorem exists_scale_rescaled_isDiscreteCubeMolecule_of_cz {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (_hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {eps : ℝ} (heps : 0 < eps)
    (heps_ker : (n : ℝ) * eps < (s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1)) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L →
      ∀ {s_at : ℕ}, s_ker ≤ s_at → ∀ (a : (Fin n → ℤ) → ℂ)
        (ha : IsDiscretePQAtom p ∞ s_at (discreteCube k₀ L) a),
        (∀ β : Fin n → ℕ, (∑ l, β l) ≤ discreteHardyOrder n p →
          ∑' j : Fin n → ℤ, multiPow j β * T (atomToLp2 ha) j = 0) →
        IsDiscreteCubeMolecule n p 2 (discreteHardyOrder n p) eps k₀ (L : ℝ)
          ((C⁻¹ : ℂ) • ⇑(T (atomToLp2 ha))) := by
  obtain ⟨C_out, hC_out, h_outer⟩ :=
    exists_norm_cz_atom_outer_le hn hT hp₀ hp₁ le_top (s := s_ker) le_rfl
  let s₀ : ℕ := discreteHardyOrder n p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hord_le : (s₀ : ℝ) / (n : ℝ) ≤ 1 / p - 1 := by
    rw [div_le_iff₀ hn_pos, one_div]; linarith [discreteHardyOrder_le (n := n) hp₀ hp₁]
  have hmol_exp : moleculeExponent n p 2 s₀ eps = 1 / p - 1 / 2 + eps := by
    rw [moleculeExponent_def, max_eq_left (by linarith)]; norm_num
  let α_mol : ℝ := (n : ℝ) * moleculeExponent n p 2 s₀ eps
  have hα_mol_eq : α_mol = (n : ℝ) / p - (n : ℝ) / 2 + (n : ℝ) * eps := by
    dsimp only [α_mol]; rw [hmol_exp]; ring
  let γ : ℝ := (s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1) - (n : ℝ) * eps
  have hγ : 0 < γ := sub_pos.mpr heps_ker
  let C_sh2 : ℝ := (5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(2 * γ)))⁻¹
  have hC_sh2_pos : 0 < C_sh2 := by
    have : (2 : ℝ) ^ (-(2 * γ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith [show 0 < (9 : ℝ) ^ n * (1 -
      (2 : ℝ) ^ (-(2 * γ)))⁻¹ by positivity, pow_pos (by norm_num : (0 : ℝ) < 5) n]
  let C_in : ℝ := (1 + 2 * (n : ℝ) + √(n : ℝ)) ^ α_mol * ‖T‖
  let C_ext : ℝ := C_out * (2 : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ) * √C_sh2
  let C : ℝ := max 1 (C_in + C_ext)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun k₀ L hL s_at hs_at a ha hmom ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let ha' : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a := ha.mono le_top le_top hs_at
  have ha_eq : atomToLp2 ha = atomToLp2 ha' := lp.ext rfl
  let w : (Fin n → ℤ) → ℝ := fun j ↦ (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ α_mol
  let R_B : ℕ := Nat.ceil (2 * √(n : ℝ) * (L : ℝ))
  let S_B : Finset (Fin n → ℤ) := MeasureTheory.discreteSymmCube k₀ R_B
  have hSB_cover : ∀ j ∉ S_B, 2 * √(n : ℝ) * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) :=
    fun j hj ↦ discreteLatticeNorm_ge_of_notMem_symmCube k₀ _ hj
  have hw_in : ∀ j ∈ S_B, w j ≤ (1 + 2 * (n : ℝ) + √(n : ℝ)) ^ α_mol := fun j hj ↦ by
    have hj_abs := MeasureTheory.mem_discreteSymmCube_iff_abs.mp hj
    have hRB_lt : (R_B : ℝ) < (2 * √(n : ℝ) + 1) * (L : ℝ) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * √(n : ℝ) * (L : ℝ)); nlinarith
    have hnorm := discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le (j := j - k₀)
        (M := (2 * √(n : ℝ) + 1) * (L : ℝ)) (by positivity) fun l ↦ by
      have hl : ((|j l - k₀ l| : ℤ) : ℝ) ≤ (R_B : ℝ) := by exact_mod_cast hj_abs l
      rw [Int.cast_abs, Int.cast_sub] at hl; simpa [Pi.sub_apply] using hl.trans hRB_lt.le
    have hmul_sq : √(n : ℝ) * ((2 * √(n : ℝ) + 1) * (L : ℝ)) =
        (2 * (n : ℝ) + √(n : ℝ)) * (L : ℝ) := by nlinarith [Real.mul_self_sqrt hn_pos.le]
    have h1d : 1 + discreteLatticeNorm (j - k₀) / (L : ℝ) ≤ 1 + 2 * (n : ℝ) + √(n : ℝ) := by
      have := (div_le_div_of_nonneg_right (hnorm.trans_eq hmul_sq) hL_pos.le).trans_eq
        (mul_div_cancel_right₀ _ hL_pos.ne')
      linarith
    have hα_nn : 0 ≤ α_mol := by
      rw [hα_mol_eq, div_eq_mul_inv, div_eq_mul_inv]
      nlinarith [(one_le_inv₀ hp₀).mpr hp₁, mul_pos hn_pos heps]
    exact Real.rpow_le_rpow (add_nonneg zero_le_one (div_nonneg (discreteLatticeNorm_nonneg _)
      hL_pos.le)) h1d hα_nn
  have hT_l2 : ‖T (atomToLp2 ha)‖ ≤ ‖T‖ * (L : ℝ) ^ ((n : ℝ) * (2⁻¹ - p⁻¹)) := by
    have ha_l2 := norm_atomToLp2_le (by norm_num : (2 : ℝ≥0∞) ≤ ∞) ha
    rw [card_discreteCube, Nat.cast_pow, ← Real.rpow_natCast (L : ℝ) n,
      ← Real.rpow_mul hL_pos.le] at ha_l2
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha_l2 (norm_nonneg _))
  have hsum_in : ∑ j ∈ S_B, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) ≤
      C_in ^ 2 * (L : ℝ) ^ (2 * ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
    have hsumm : Summable fun j : Fin n → ℤ ↦ ‖T (atomToLp2 ha) j‖ ^ (2 : ℝ) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (T (atomToLp2 ha)))
    have hterm : ∀ j ∈ S_B, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) ≤
        ((1 + 2 * (n : ℝ) + √(n : ℝ)) ^ α_mol) ^ 2 * ‖T (atomToLp2 ha) j‖ ^ (2 : ℝ) :=
      fun j hj ↦ by
        have hwj : 0 ≤ w j := Real.rpow_nonneg
          (add_nonneg zero_le_one (div_nonneg (discreteLatticeNorm_nonneg _) hL_pos.le)) _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwj, Real.mul_rpow hwj (norm_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow hwj (hw_in j hj) (by norm_num)
    have hsum_lp2 := (hsumm.sum_le_tsum S_B fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans_eq
      (lp2_norm_sq_eq (T (atomToLp2 ha)))
    have hT_sq : ‖T (atomToLp2 ha)‖ ^ 2 ≤
        ‖T‖ ^ 2 * (L : ℝ) ^ (2 * ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hT_l2 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ _) 2,
        ← Real.rpow_mul hL_pos.le]; congr 2; simp; ring
    exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
      ((mul_le_mul_of_nonneg_left (hsum_lp2.trans hT_sq) (sq_nonneg _)).trans_eq
        (by dsimp only [C_in]; ring)))
  obtain ⟨hsh_sum, hsh_tsum⟩ :=
    latticeShell_summable_and_tsum_le k₀ hL_ge1 (show 0 < 2 * γ by linarith)
  let c_out : ℝ := C_out * (2 : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ)
  let g_ext : (Fin n → ℤ) → ℝ := fun j ↦ if j ∈ S_B then 0 else c_out ^ 2 *
    (L : ℝ) ^ (-2 * (n : ℝ) / p) * (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) - 2 * γ)
  have hg_bd_nn : ∀ j, 0 ≤ c_out ^ 2 * (L : ℝ) ^ (-2 * (n : ℝ) / p) *
      (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) - 2 * γ) := fun j ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _)) (Real.rpow_nonneg
      (add_nonneg zero_le_one (div_nonneg (discreteLatticeNorm_nonneg _) hL_pos.le)) _)
  have hg_ext_sum : Summable g_ext := Summable.of_nonneg_of_le
    (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact le_rfl; exact hg_bd_nn j])
    (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact hg_bd_nn j; exact le_rfl])
      (hsh_sum.mul_left _)
  have h_out_pt : ∀ j ∉ S_B, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) ≤ g_ext j :=
    fun j hj ↦ by
    dsimp only [g_ext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have h1d_pos : 0 < 1 + discreteLatticeNorm (j - k₀) / (L : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (discreteLatticeNorm_nonneg _) hL_pos.le)
    have hnorm_ge : (L : ℝ) / 2 * (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ≤
        1 + discreteLatticeNorm (j - k₀) := by
      have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      have h2L : 2 * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) :=
        (by nlinarith : 2 * (L : ℝ) ≤ 2 * √(n : ℝ) * (L : ℝ)).trans (hSB_cover j hj)
      rw [mul_add, mul_one, show (L : ℝ) / 2 * (discreteLatticeNorm (j - k₀) / (L : ℝ)) =
        discreteLatticeNorm (j - k₀) / 2 by field_simp [hL_pos.ne']]; linarith
    have hL2_inv : ((L : ℝ) / 2) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) =
        ((L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ))⁻¹ * (2 : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num),
        show -(n : ℝ) - (s_ker : ℝ) - δ = -((n : ℝ) + (s_ker : ℝ) + δ) by ring,
        Real.rpow_neg hL_pos.le, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
    have hrp_base := Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hL_pos) h1d_pos) hnorm_ge
      (by linarith [hT.delta_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤
        n), (Nat.cast_nonneg s_ker : (0 : ℝ) ≤ s_ker)] :
        -(n : ℝ) - (s_ker : ℝ) - δ ≤ 0)
    rw [Real.mul_rpow (div_nonneg hL_pos.le (by norm_num)) h1d_pos.le, hL2_inv] at hrp_base
    have hT_pt := ha_eq ▸ h_outer k₀ L hL a ha' j (hSB_cover j hj)
    have hpt1 : ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ≤ c_out * (L : ℝ) ^ (-(n : ℝ) / p) *
        (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) / 2 - γ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1d_pos.le _)]
      refine (mul_le_mul_of_nonneg_left (hT_pt.trans (mul_le_mul_of_nonneg_left hrp_base
        (by positivity))) (Real.rpow_nonneg h1d_pos.le _)).trans_eq ?_
      have hL_pow : (L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ - (n : ℝ) / p) *
          ((L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ))⁻¹ = (L : ℝ) ^ (-(n : ℝ) / p) := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]; congr 1; ring
      have hb_pow : (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ α_mol *
          (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) =
          (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) / 2 - γ) := by
        rw [← Real.rpow_add h1d_pos]; congr 1; dsimp only [γ]; rw [hα_mol_eq]; ring
      dsimp only [w, c_out]; rw [← hL_pow, ← hb_pow]; ring
    refine (Real.rpow_le_rpow (norm_nonneg _) hpt1 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h1d_pos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _), Real.rpow_two,
      ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul h1d_pos.le,
      show (-(n : ℝ) / p) * 2 = -2 * (n : ℝ) / p by ring,
      show (-(n : ℝ) / 2 - γ) * 2 = -(n : ℝ) - 2 * γ by ring, mul_assoc]
  have h_in_sum : Summable fun j : Fin n → ℤ ↦
      if j ∈ S_B then ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := S_B) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have h_tot_pt : ∀ j, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) ≤
      (if j ∈ S_B then ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) else 0) + g_ext j := fun j ↦ by
    by_cases hj : j ∈ S_B
    · simp [hj, show 0 ≤ g_ext j by dsimp only [g_ext]; simp [hj]]
    · simp only [hj, ↓reduceIte, zero_add]; exact h_out_pt j hj
  have h_summ : Summable fun j ↦ ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h_tot_pt
      (h_in_sum.add hg_ext_sum)
  have h_ext_tsum : ∑' j, g_ext j ≤
      C_ext ^ 2 * (L : ℝ) ^ (2 * ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
    have hts1 := hg_ext_sum.tsum_le_tsum
      (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact hg_bd_nn j; exact le_rfl])
      (hsh_sum.mul_left _)
    rw [tsum_mul_left] at hts1
    refine hts1.trans ((mul_le_mul_of_nonneg_left hsh_tsum
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _))).trans_eq ?_)
    have hL_pw : (L : ℝ) ^ (-2 * (n : ℝ) / p) * (L : ℝ) ^ n =
        (L : ℝ) ^ (2 * ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
      rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_add hL_pos]; congr 1; simp; ring
    dsimp only [C_ext]
    rw [← hL_pw, mul_pow, mul_pow, Real.sq_sqrt hC_sh2_pos.le]; dsimp only [c_out, C_sh2]; ring
  have h_tot_tsum : ∑' j, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ) ≤
      C ^ 2 * (L : ℝ) ^ (2 * ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
    have hts := h_summ.tsum_le_tsum h_tot_pt (h_in_sum.add hg_ext_sum)
    rw [Summable.tsum_add h_in_sum hg_ext_sum,
      tsum_eq_sum (s := S_B) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h] at hts
    have hsq_le : C_in ^ 2 + C_ext ^ 2 ≤ C ^ 2 :=
      (by nlinarith [show 0 ≤ C_in by positivity, show 0 ≤ C_ext by positivity] :
        C_in ^ 2 + C_ext ^ 2 ≤ (C_in + C_ext) ^ 2).trans
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2)
    exact hts.trans ((add_le_add hsum_in h_ext_tsum).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hL_pos.le _)))
  have heLp_unscaled : eLpNorm (fun j ↦ (w j : ℂ) * T (atomToLp2 ha) j) 2 Measure.count ≤
      ENNReal.ofReal (C * (L : ℝ) ^ ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
    rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    have hts_en : (∑' j : Fin n → ℤ, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∑' j, ‖(w j : ℂ) * T (atomToLp2 ha) j‖ ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h_summ]
      exact tsum_congr fun j ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hts_en]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h_tot_tsum) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.mul_rpow (sq_nonneg C) (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_natCast C 2,
      ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hL_pos.le,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, ENNReal.toReal_ofNat,
      show (2 * ((n : ℝ) * ((2 : ℝ)⁻¹ - p⁻¹))) * (1 / 2) = (n : ℝ) * ((2 : ℝ)⁻¹ - p⁻¹) by ring]
  have heLp_scaled : eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^
        ((n : ℝ) * moleculeExponent n p 2 s₀ eps) : ℝ) : ℂ) *
        ((C⁻¹ : ℂ) • ⇑(T (atomToLp2 ha))) j) 2 Measure.count ≤
      ENNReal.ofReal ((L : ℝ) ^ ((n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p⁻¹))) := by
    change eLpNorm (fun j ↦ (w j : ℂ) * ((C⁻¹ : ℂ) • ⇑(T (atomToLp2 ha))) j) 2 Measure.count ≤ _
    rw [show (fun j ↦ (w j : ℂ) * ((C⁻¹ : ℂ) • ⇑(T (atomToLp2 ha))) j) =
        ((C⁻¹ : ℂ) • fun j ↦ (w j : ℂ) * T (atomToLp2 ha) j) by
      ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring, eLpNorm_const_smul, ← ofReal_norm,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
    refine (mul_le_mul_of_nonneg_left heLp_unscaled bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le), ← mul_assoc, inv_mul_cancel₀ hC_pos.ne',
      one_mul]
  refine ⟨hL_ge1, heps, heLp_scaled, fun β hβ ↦
    summable_moment_of_weighted_eLpNorm hn hp₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) heps hL_ge1
      (heLp_scaled.trans_lt ENNReal.ofReal_lt_top) hβ, fun β hβ ↦ ?_⟩
  rw [show (fun j ↦ multiPow j β * ((C⁻¹ : ℂ) • ⇑(T (atomToLp2 ha))) j) =
      fun j ↦ (C⁻¹ : ℂ) * (multiPow j β * T (atomToLp2 ha) j) by
    ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring, tsum_mul_left, hmom β hβ, mul_zero]

/-- Propagate a uniform `H^{p, q, s}_{at}(ℤ^n)` energy bound on `(p, ∞, s_at)`-atoms
(`discreteHardyOrder n p ≤ s_at`) to all functions in `H^{p, q, s}_{at}(ℤ^n) ∩ ℓ²(ℤ^n)` for any
bounded linear operator `T : ℓ²(ℤ^n) →L[ℂ] ℓ²(ℤ^n)`. -/
theorem discreteAtomicHardyEPow_operator_le_mul_of_atoms {n s_at : ℕ} (hn : 1 ≤ n)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) (hs_at : discreteHardyOrder n p ≤ s_at)
    {C_at : ℝ} (hC_at : 0 < C_at)
    (h_at : ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p ∞ s_at (discreteCube k₀ L) a),
      discreteAtomicHardyEPow n p q s (⇑(T (atomToLp2 ha))) ≤ ENNReal.ofReal C_at) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  obtain ⟨C_eqv, hC_eqv, _, _, heqv⟩ := discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁
    le_top (by simp) hq hpq hs_at hs
  refine ⟨C_at * C_eqv, mul_pos hC_at hC_eqv, fun f hf₂ ↦ ?_⟩
  by_cases hf : MemDiscreteAtomicHardy n p q s f
  · let _ : Fact (0 < p) := ⟨hp₀⟩
    let _ : Fact (p ≤ 1) := ⟨hp₁⟩
    let _ : Fact (1 ≤ q) := ⟨hq⟩
    have h_decomp_le : ∀ lam Q a, IsDiscreteAtomicDecomp p ∞ s_at f lam Q a →
        discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
          ENNReal.ofReal C_at * ∑' k : ℕ, ‖lam k‖ₑ ^ p := fun lam Q a hdec ↦ by
      have hu_mem : ∀ k : ℕ, MemDiscreteAtomicHardy n p q s (⇑(T (atomToLp2 (hdec.atom k)))) :=
        fun k ↦ by
        obtain ⟨k₀, L, hL, hQ_eq⟩ := (isDiscreteCube_def _).mp (hdec.atom k).isDiscreteCube
        let ha' : IsDiscretePQAtom p ∞ s_at (discreteCube k₀ L) (a k) := hQ_eq ▸ hdec.atom k
        exact (show atomToLp2 (hdec.atom k) = atomToLp2 ha' from lp.ext rfl) ▸
          (h_at k₀ L hL (a k) ha').trans_lt ENNReal.ofReal_lt_top
      let u : ℕ → DiscreteAtomicHardySpace n p q s :=
        fun k ↦ ⟨⇑(T (atomToLp2 (hdec.atom k))), hu_mem k⟩
      let S : ℕ → DiscreteAtomicHardySpace n p q s := fun N ↦ ∑ k ∈ Finset.range N, lam k • u k
      have hS_toFun : ∀ N j, (S N).toFun j =
          ∑ k ∈ Finset.range N, lam k * T (atomToLp2 (hdec.atom k)) j := fun N j ↦ by
        induction N with
        | zero => simp [S, DiscreteAtomicHardySpace.zero_toFun]
        | succ N ih => simp only [S, Finset.sum_range_succ, DiscreteAtomicHardySpace.add_toFun,
            DiscreteAtomicHardySpace.smul_toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]; rfl
      have hdist_term : ∀ k : ℕ, dist (lam k • u k) 0 ≤ C_at * ‖lam k‖ ^ p := fun k ↦ by
        rw [DiscreteAtomicHardySpace.dist_def, DiscreteAtomicHardySpace.zero_toFun, sub_zero,
          DiscreteAtomicHardySpace.smul_toFun, discreteAtomicHardyEPow_smul hp₀]
        obtain ⟨k₀, L, hL, hQ_eq⟩ := (isDiscreteCube_def _).mp (hdec.atom k).isDiscreteCube
        let ha' : IsDiscretePQAtom p ∞ s_at (discreteCube k₀ L) (a k) := hQ_eq ▸ hdec.atom k
        have hku : discreteAtomicHardyEPow n p q s (u k).toFun ≤ ENNReal.ofReal C_at := by
          change discreteAtomicHardyEPow n p q s (⇑(T (atomToLp2 (hdec.atom k)))) ≤ _
          exact (show atomToLp2 (hdec.atom k) = atomToLp2 ha' from lp.ext rfl) ▸ h_at k₀ L hL _ ha'
        have hle := mul_le_mul_of_nonneg_left hku (bot_le : (0 : ℝ≥0∞) ≤ ‖lam k‖ₑ ^ p)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le] at hle ⊢
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)] at hle
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
          (by rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            hC_at.le), mul_comm])
      have hdist_sum_le : ∀ M N : ℕ, M ≤ N →
          dist (S N) (S M) ≤ ∑ k ∈ Finset.Ico M N, C_at * ‖lam k‖ ^ p := fun M N hMN ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
        clear hMN; induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, show S (M + d + 1) = S (M + d) + lam (M + d) • u (M + d) by
            simp [S, Finset.sum_range_succ], Finset.sum_Ico_succ_top (Nat.le_add_right M d),
            add_comm (∑ k ∈ Finset.Ico M (M + d), C_at * ‖lam k‖ ^ p)]
          refine (dist_triangle _ (S (M + d)) _).trans (add_le_add ?_ ih)
          rw [add_comm (S (M + d))]
          simpa only [DiscreteAtomicHardySpace.dist_def, DiscreteAtomicHardySpace.add_toFun,
            DiscreteAtomicHardySpace.zero_toFun, add_sub_cancel_right, sub_zero]
            using hdist_term (M + d)
      have hsum_lam_p : Summable fun k : ℕ ↦ C_at * ‖lam k‖ ^ p :=
        hdec.summable_rpow.mul_left C_at
      have hS_cauchy : CauchySeq S := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum_lam_p.hasSum.tendsto_sum_nat.cauchySeq ε hε
        have hico : ∀ a b, a ≤ b → N ≤ a → N ≤ b →
            ∑ k ∈ Finset.Ico a b, C_at * ‖lam k‖ ^ p < ε := fun a b hab ha hb ↦ by
          have h1 := hN b hb a ha
          rwa [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hab,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h1
        refine ⟨N, fun m hm r hr ↦ ?_⟩
        rcases le_total m r with hmr | hrm
        · rw [dist_comm]; exact (hdist_sum_le m r hmr).trans_lt (hico m r hmr hm hr)
        · exact (hdist_sum_le r m hrm).trans_lt (hico r m hrm hr hm)
      obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hS_cauchy
      have hU_eq : U.toFun = ⇑(T (discreteToLp2 hf₂)) := by
        ext j
        have h_lim1 : Tendsto (fun N ↦ (S N).toFun j) atTop (𝓝 (U.toFun j)) := by
          have hdist_tend : Tendsto (fun N ↦ (dist (S N) U) ^ (1 / p)) atTop (𝓝 0) := by
            simpa [Real.zero_rpow (inv_ne_zero hp₀.ne'), one_div, Function.comp_def] using
              ((Real.continuous_rpow_const (one_div_nonneg.mpr hp₀.le)).tendsto 0).comp
                (tendsto_iff_dist_tendsto_zero.mp hU)
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun N ↦ ?_) hdist_tend)
          simpa [DiscreteAtomicHardySpace.sub_toFun, discreteAtomicHardyNorm_def,
            discreteAtomicHardyENorm_def, DiscreteAtomicHardySpace.dist_def,
            ENNReal.toReal_rpow] using norm_apply_le_discreteAtomicHardyNorm hp₀ hp₁ hq
              ((S N).mem.sub hp₀ U.mem) j
        exact tendsto_nhds_unique (h_lim1.congr fun N ↦ hS_toFun N j)
          (hasSum_cz_decomp_coord hp₀ hp₁ T hf₂ hdec le_top j).tendsto_sum_nat
      have hdist_U0 : dist U 0 ≤ ∑' k : ℕ, C_at * ‖lam k‖ ^ p :=
        le_of_tendsto ((continuous_id.dist continuous_const).tendsto _ |>.comp hU)
          (Eventually.of_forall fun N ↦ (show dist (S N) 0 ≤ _ by
            have hS0 : S 0 = 0 := by simp [S]
            refine (hS0 ▸ hdist_sum_le 0 N (Nat.zero_le N)).trans ?_
            rw [Nat.Ico_zero_eq_range]
            exact hsum_lam_p.sum_le_tsum _ fun _ _ ↦
              mul_nonneg hC_at.le (Real.rpow_nonneg (norm_nonneg _) _)))
      rw [DiscreteAtomicHardySpace.dist_def, DiscreteAtomicHardySpace.zero_toFun, sub_zero, hU_eq,
        tsum_mul_left] at hdist_U0
      have h_en := ENNReal.ofReal_le_ofReal hdist_U0
      rw [ENNReal.ofReal_toReal (hU_eq ▸ U.mem).ne, ENNReal.ofReal_mul hC_at.le,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hdec.summable_rpow] at h_en
      exact h_en.trans_eq (congrArg _ (tsum_congr fun k ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]))
    have h_epow' : discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C_at * discreteAtomicHardyEPow n p ∞ s_at f := by
      have hC_ne0 : ENNReal.ofReal C_at ≠ 0 := (ENNReal.ofReal_pos.mpr hC_at).ne'
      have h2 : ENNReal.ofReal C_at * ((ENNReal.ofReal C_at)⁻¹ *
          discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂)))) ≤
          ENNReal.ofReal C_at * discreteAtomicHardyEPow n p ∞ s_at f :=
        mul_le_mul' (le_refl _) (le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦
          le_iInf fun hdec ↦ by
            have h1 := mul_le_mul' (le_refl (ENNReal.ofReal C_at)⁻¹) (h_decomp_le lam Q a hdec)
            rwa [← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at h1)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at h2
    exact h_epow'.trans ((mul_le_mul_of_nonneg_left (heqv f).1 bot_le).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_at.le]))
  · have htop : discreteAtomicHardyEPow n p q s f = ⊤ := by
      by_contra hlt; exact hf (lt_top_iff_ne_top.mpr hlt)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC_at hC_eqv)).ne']; exact le_top

private lemma exists_discreteAtomicHardyEPow_le_of_cz_atom_moment {n s_ker : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    (hmom_at : ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a),
      ∀ β : Fin n → ℕ, (∑ l, β l) ≤ discreteHardyOrder n p →
        ∑' j : Fin n → ℤ, multiPow j β * T (atomToLp2 ha) j = 0) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  have hs_ker : discreteHardyOrder n p ≤ s_ker := Nat.lt_succ_iff.mp (by
    exact_mod_cast (by linarith [discreteHardyOrder_le (n := n) hp₀ hp₁, hT.delta_le_one] :
      (discreteHardyOrder n p : ℝ) < (s_ker : ℝ) + 1))
  let eps : ℝ := ((s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1)) / (2 * (n : ℝ))
  have heps : 0 < eps := div_pos (sub_pos.mpr hp_ker) (by positivity)
  have heps_ker : (n : ℝ) * eps < (s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1) := by
    rw [show (n : ℝ) * eps = ((s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1)) / 2 by
      dsimp only [eps]; field_simp]
    linarith [sub_pos.mpr hp_ker]
  obtain ⟨C_mol, hC_mol, hmol⟩ := exists_scale_rescaled_isDiscreteCubeMolecule_of_cz hn hT hp₀ hp₁
    hp_ker heps heps_ker
  have hp_lt2 : ENNReal.ofReal p < (2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  obtain ⟨C_dec, hC_dec, hdec_bd⟩ := exists_discreteAtomicHardyEPow_admissible_le_of_cubeMolecule
    hn hp₀ hp₁ (q := 2) (by norm_num) hp_lt2 hq hpq le_rfl hs heps
  have h_at : ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a),
      discreteAtomicHardyEPow n p q s (⇑(T (atomToLp2 ha))) ≤
        ENNReal.ofReal (C_mol ^ p * C_dec) := fun k₀ L hL a ha ↦ by
    have hbd := hdec_bd k₀ (L : ℝ) ((C_mol⁻¹ : ℂ) • ⇑(T (atomToLp2 ha)))
      (hmol k₀ L hL le_rfl a ha (hmom_at k₀ L hL a ha))
    exact hardyEPow_atom_le_of_molecule_bound hp₀ hC_mol hbd
  exact discreteAtomicHardyEPow_operator_le_mul_of_atoms hn T hp₀ hp₁ hq hpq hs hs_ker
    (mul_pos (Real.rpow_pos_of_pos hC_mol p) hC_dec) h_at

/-- Non-convolution `H^1(ℤ^n) → H^1(ℤ^n)` continuity under the genuine discrete Calderón–Zygmund
kernel cancellation condition `∀ k, ∑' j, (K j k - K j 0) = 0`. -/
theorem exists_discreteAtomicHardyEPow_le_of_cz_p_eq_one {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n 0 δ T K)
    (hcancel : ∀ k : Fin n → ℤ, ∑' j : Fin n → ℤ, (K j k - K j 0) = 0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : (1 : ℝ≥0∞) < q) {s : ℕ} :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n 1 q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n 1 q s f := by
  refine exists_discreteAtomicHardyEPow_le_of_cz_atom_moment hn hT zero_lt_one le_rfl
    (by simp [hT.delta_pos]) hq (by simpa using hpq) (by simp [discreteHardyOrder_one])
    fun k₀ L _ a ha β hβ ↦ ?_
  rw [discreteHardyOrder_one, Nat.le_zero] at hβ
  have hβ0 : β = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ.le)
  subst hβ0; simp only [multiPow_zero_exp, one_mul]
  have hsumm_ker : ∀ k : Fin n → ℤ, Summable fun j : Fin n → ℤ ↦ K j k - K j 0 := fun k ↦ by
    obtain ⟨hsh_sum, _⟩ := latticeShell_summable_and_tsum_le (0 : Fin n → ℤ) (R := 1) le_rfl
      hT.delta_pos
    let S_k : Finset (Fin n → ℤ) := MeasureTheory.discreteSymmCube 0
      (Nat.ceil (2 * discreteLatticeNorm k))
    have h_in : Summable fun j : Fin n → ℤ ↦ if j ∈ S_k then ‖K j k - K j 0‖ else 0 :=
      summable_of_ne_finset_zero (s := S_k) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
    refine Summable.of_norm_bounded
      (h_in.add (hsh_sum.mul_left (hT.boundConst * discreteLatticeNorm k ^ δ))) fun j ↦ ?_
    by_cases hj : j ∈ S_k
    · simp only [hj, ↓reduceIte, div_one]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hT.bound_const_pos.le
        (Real.rpow_nonneg (discreteLatticeNorm_nonneg k) _))
        (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - 0)]) _))
    · have hreg := hT.reg_le 0 Finset.sum_const_zero j k 0 (by
        simpa using discreteLatticeNorm_ge_of_notMem_symmCube 0 (2 * discreteLatticeNorm k) hj)
      simp only [discreteFwdDiff_zero, sub_zero, Nat.cast_zero] at hreg
      refine hreg.trans ?_; simp only [hj, ↓reduceIte, zero_add, div_one, sub_zero]; rfl
  have hT_eq : ∀ j : Fin n → ℤ,
      T (atomToLp2 ha) j = ∑ k ∈ discreteCube k₀ L, (K j k - K j 0) * a k := fun j ↦ by
    have hsum_k : T (atomToLp2 ha) j = ∑ k ∈ discreteCube k₀ L, K j k * a k := by
      rw [← (hT.kernel_rep (atomToLp2 ha) j).tsum_eq]
      exact tsum_eq_sum fun k hk ↦ by simp [ha.eq_zero_of_notMem k hk]
    rw [hsum_k]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.sum_eq_zero, mul_zero, sub_zero]
  simp_rw [hT_eq]
  rw [Summable.tsum_finsetSum fun k _ ↦ (hsumm_ker k).mul_right (a k)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [tsum_mul_right, hcancel k, zero_mul]

/-- Adjoint polynomial-annihilation condition `T^*(P_s) ⊆ P_s` for non-convolution discrete
Calderón–Zygmund operators: every finitely supported sequence orthogonal to polynomials of degree
`≤ s` has image orthogonal to `multiPow j β` for all `|β| ≤ s`. -/
def IsDiscreteCZAdjointCancel (n : ℕ)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (s : ℕ) : Prop :=
  ∀ (a : (Fin n → ℤ) → ℂ) (ha : (Function.support a).Finite),
    (∀ P ∈ polySubmodule n s, ∑' k : Fin n → ℤ, P k * a k = 0) →
    ∀ β : Fin n → ℕ, (∑ l, β l) ≤ s → ∑' j : Fin n → ℤ, multiPow j β * T (finSuppToLp2 ha) j = 0

/-- Definitional characterization of `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZAdjointCancel`. -/
theorem isDiscreteCZAdjointCancel_def (n : ℕ)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (s : ℕ) :
    IsDiscreteCZAdjointCancel n T s ↔
      ∀ (a : (Fin n → ℤ) → ℂ) (ha : (Function.support a).Finite),
        (∀ P ∈ polySubmodule n s, ∑' k : Fin n → ℤ, P k * a k = 0) →
        ∀ β : Fin n → ℕ, (∑ l, β l) ≤ s →
          ∑' j : Fin n → ℤ, multiPow j β * T (finSuppToLp2 ha) j = 0 := Iff.rfl

/-- The zero operator satisfies `IsDiscreteCZAdjointCancel` at every order `s`. -/
@[simp] theorem isDiscreteCZAdjointCancel_zero (n s : ℕ) :
    IsDiscreteCZAdjointCancel n 0 s := fun _ _ _ _ _ ↦ by simp

/-- Negation invariance of `IsDiscreteCZAdjointCancel`. -/
@[simp] theorem isDiscreteCZAdjointCancel_neg_iff (n : ℕ)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (s : ℕ) :
    IsDiscreteCZAdjointCancel n (-T) s ↔ IsDiscreteCZAdjointCancel n T s := by
  have hstep : ∀ U : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2,
      IsDiscreteCZAdjointCancel n U s → IsDiscreteCZAdjointCancel n (-U) s :=
    fun U hU a ha hP β hβ ↦ by
      simp_rw [neg_apply, lp.coeFn_neg, Pi.neg_apply, mul_neg, tsum_neg,
        hU a ha hP β hβ, neg_zero]
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩

/-- General non-convolution `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` continuity
(`discreteAtomicHardyEPow` version) for all `1 ≤ n`, `0 < p ≤ 1` with `n (p⁻¹ - 1) < s_ker + δ`,
assuming `IsDiscreteCZAdjointCancel n T s_ker`. -/
theorem exists_discreteAtomicHardyEPow_le_of_cz {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    (hcancel : IsDiscreteCZAdjointCancel n T s_ker)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  have hs_ker : discreteHardyOrder n p ≤ s_ker := Nat.lt_succ_iff.mp (by
    exact_mod_cast (by linarith [discreteHardyOrder_le (n := n) hp₀ hp₁, hT.delta_le_one] :
      (discreteHardyOrder n p : ℝ) < (s_ker : ℝ) + 1))
  refine exists_discreteAtomicHardyEPow_le_of_cz_atom_moment hn hT hp₀ hp₁ hp_ker hq hpq hs
    fun k₀ L _ a ha β hβ ↦ ?_
  have hfin : (Function.support a).Finite := (discreteCube k₀ L).finite_toSet.subset fun j hj ↦
    Finset.mem_coe.mpr (by by_contra hQ; exact hj (ha.eq_zero_of_notMem j hQ))
  have hP0 : ∀ P ∈ polySubmodule n s_ker, ∑' k : Fin n → ℤ, P k * a k = 0 := fun P hP ↦ by
    rw [tsum_eq_sum (s := discreteCube k₀ L) fun k hk ↦ by simp [ha.eq_zero_of_notMem k hk]]
    exact ha.sum_of_isPolyOfDeg_eq_zero le_rfl ((isPolyOfDeg_def s_ker P).mpr hP)
  simpa [show atomToLp2 ha = finSuppToLp2 hfin from lp.ext rfl] using
    hcancel a hfin hP0 β (hβ.trans hs_ker)

/-- Dot-notation `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` continuity theorem for
non-convolution Calderón–Zygmund operators satisfying `IsDiscreteCZAdjointCancel`. -/
theorem IsDiscreteCZOperator.hardy_bound_of_adjointCancel {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    (hcancel : IsDiscreteCZAdjointCancel n T s_ker)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      MemDiscreteAtomicHardy n p q s (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) ∧
        discreteAtomicHardyNorm n p q s (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) ≤
          C * discreteAtomicHardyNorm n p q s f := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_discreteAtomicHardyEPow_le_of_cz hn hT hcancel hp₀ hp₁ hp_ker hq hpq hs
  exact ⟨C ^ (1 / p), Real.rpow_pos_of_pos hC _, fun f hf ↦ hardy_bound_of_epow_le hp₀ hf hC
    (by rw [hardyToLp2_eq_discreteToLp2]; exact hbd f (hardy_eLpNorm_two_lt_top hp₀ hp₁ hq hf))⟩

/-- A bounded linear operator `T : ℓ²(ℤ^n) →L[ℂ] ℓ²(ℤ^n)` is a `(s_ker, δ)`-regular convolution
Calderón–Zygmund operator with kernel `κ` and Fourier multiplier symbol `m : 𝕋^n → ℂ` if
`IsDiscreteCZOperator n s_ker δ T (fun j k ↦ κ (j - k))`, `m` is measurable and uniformly bounded,
and `T a j = (m · â)̂(j)`. -/
structure IsDiscreteConvCZOperator (n s_ker : ℕ) (δ : ℝ)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    (κ : (Fin n → ℤ) → ℂ) (m : UnitAddTorus (Fin n) → ℂ) : Prop where
  /-- Underlying `(s_ker, δ)`-regular discrete Calderón–Zygmund operator structure. -/
  toIsDiscreteCZOperator : IsDiscreteCZOperator n s_ker δ T (fun j k ↦ κ (j - k))
  /-- Measurability of the Fourier multiplier symbol `m`. -/
  measurable_symbol : Measurable m
  /-- Existence of a positive uniform bound on `‖m x‖`. -/
  exists_symbol_bound : ∃ M > (0 : ℝ), ∀ x : UnitAddTorus (Fin n), ‖m x‖ ≤ M
  /-- Fourier multiplier representation `T a j = (m · â)̂(j)` on `ℓ²(ℤ^n)`. -/
  symbol_rep : ∀ (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ),
    T a j = UnitAddTorus.mFourierCoeff (fun x ↦
      m x * (UnitAddTorus.mFourierBasis.repr.symm a : UnitAddTorus (Fin n) → ℂ) x) j

/-- Positive uniform bound on the Fourier multiplier symbol extracted from
`IsDiscreteConvCZOperator`. -/
noncomputable def IsDiscreteConvCZOperator.symbolBound {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) : ℝ :=
  Classical.choose hT.exists_symbol_bound

/-- Positivity of `IsDiscreteConvCZOperator.symbolBound`. -/
theorem IsDiscreteConvCZOperator.symbol_bound_pos {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) : 0 < hT.symbolBound :=
  (Classical.choose_spec hT.exists_symbol_bound).1

/-- Pointwise uniform bound on the Fourier multiplier symbol `m` by `hT.symbolBound`. -/
theorem IsDiscreteConvCZOperator.norm_symbol_le {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) (x : UnitAddTorus (Fin n)) :
    ‖m x‖ ≤ hT.symbolBound :=
  (Classical.choose_spec hT.exists_symbol_bound).2 x

/-- Definitional characterization of `PaperLib.BozaCarroDiscreteHardy.IsDiscreteConvCZOperator`. -/
theorem isDiscreteConvCZOperator_def {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ} :
    IsDiscreteConvCZOperator n s_ker δ T κ m ↔
      IsDiscreteCZOperator n s_ker δ T (fun j k ↦ κ (j - k)) ∧ Measurable m ∧
      (∃ M > (0 : ℝ), ∀ x : UnitAddTorus (Fin n), ‖m x‖ ≤ M) ∧
      (∀ (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ),
        T a j = UnitAddTorus.mFourierCoeff (fun x ↦ m x *
          (UnitAddTorus.mFourierBasis.repr.symm a : UnitAddTorus (Fin n) → ℂ) x) j) :=
  ⟨fun h ↦ ⟨h.toIsDiscreteCZOperator, h.measurable_symbol, h.exists_symbol_bound, h.symbol_rep⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma norm_cexp_I_mul_sub_sum_le : ∀ (k : ℕ) (θ : ℝ),
    ‖Complex.exp (Complex.I * (θ : ℂ)) -
      ∑ r ∈ Finset.range k, (Complex.I * (θ : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
      |θ| ^ k / (Nat.factorial k : ℝ) := by
  have hnonneg : ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖Complex.exp (Complex.I * (t : ℂ)) -
        ∑ r ∈ Finset.range k, (Complex.I * (t : ℂ)) ^ r / (Nat.factorial r : ℂ)‖ ≤
        t ^ k / (Nat.factorial k : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      intro t _
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_comm Complex.I]
      exact (Complex.norm_exp_ofReal_mul_I t).le
    | succ k ih =>
      intro t ht
      let F : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (u : ℂ)) -
        ∑ r ∈ Finset.range (k + 1), (Complex.I * (u : ℂ)) ^ r / (Nat.factorial r : ℂ)
      let f' : ℝ → ℂ := fun u ↦ Complex.I * (Complex.exp (Complex.I * (u : ℂ)) -
        ∑ r ∈ Finset.range k, (Complex.I * (u : ℂ)) ^ r / (Nat.factorial r : ℂ))
      have hderiv : ∀ u : ℝ, HasDerivAt F (f' u) u := fun u ↦ by
        have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
          simpa [Function.comp_def,
            mul_comm] using (Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).comp
            u (((hasDerivAt_id u).ofReal_comp).const_mul Complex.I)
        have hsum_fn : (fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
            (Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ)) = fun x : ℝ ↦ (1 : ℂ) +
              ∑ r ∈ Finset.range k, (Complex.I * (x : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) :=
          funext fun x ↦ by rw [Finset.sum_range_succ']; simp [add_comm]
        have hterms : HasDerivAt (fun x : ℝ ↦ ∑ r ∈ Finset.range k,
            (Complex.I * (x : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ))
            (∑ r ∈ Finset.range k, Complex.I * ((Complex.I * (u : ℂ)) ^ r / (Nat.factorial r : ℂ)))
            u := HasDerivAt.fun_sum fun r _ ↦ by
          have hp := ((hasDerivAt_pow (r + 1) (Complex.I * (u : ℂ))).comp u
            ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I)).div_const
              (Nat.factorial (r + 1) : ℂ)
          refine hp.congr_deriv ?_
          have hfac : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          rw [Nat.factorial_succ]; push_cast; field_simp [hfac]
        have hsum_d : HasDerivAt (fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
            (Complex.I * (x : ℂ)) ^ r / (Nat.factorial r : ℂ))
            (Complex.I * ∑ r ∈ Finset.range k, (Complex.I * (u : ℂ)) ^ r / (Nat.factorial r : ℂ))
            u := by rw [hsum_fn]; simpa [Finset.mul_sum] using HasDerivAt.const_add (1 : ℂ) hterms
        exact (hexp.sub hsum_d).congr_deriv (by dsimp only [f']; ring)
      have hcont_f' : Continuous f' := by fun_prop
      have hint : ∫ u in (0 : ℝ)..t, f' u = F t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
          (hcont_f'.intervalIntegrable 0 t), show F 0 = 0 by simp [F, Finset.sum_range_succ'],
          sub_zero]
      change ‖F t‖ ≤ _; rw [← hint]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
        (hcont_f'.norm.intervalIntegrable 0 t)
        (((continuous_pow k).div_const (Nat.factorial k : ℝ)).intervalIntegrable 0 t) fun u hu ↦ by
        dsimp only [f']; rw [norm_mul, Complex.norm_I, one_mul]; exact ih u hu.1
      refine (intervalIntegral.norm_integral_le_integral_norm ht).trans (hmono.trans_eq ?_)
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
        div_div, Nat.factorial_succ]; push_cast; ring
  intro k θ
  rcases le_total 0 θ with hθ | hθ
  · simpa [abs_of_nonneg hθ] using hnonneg k θ hθ
  · have hconj : Complex.exp (Complex.I * (θ : ℂ)) -
        ∑ r ∈ Finset.range k, (Complex.I * (θ : ℂ)) ^ r / (Nat.factorial r : ℂ) =
        star (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) -
          ∑ r ∈ Finset.range k, (Complex.I * ((-θ : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
      simp only [Complex.star_def, map_sub, map_sum, map_div₀, map_pow, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj]
      congr 1
      · congr 1; simp [mul_comm]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; push_cast; ring
    rw [hconj, norm_star, ← abs_neg θ]
    simpa [abs_of_nonneg (neg_nonneg.mpr hθ)] using hnonneg k (-θ) (neg_nonneg.mpr hθ)

/-- Weighted `ℓ^1` decay `(1 + |j|)^s_ker * ‖T a j‖` for a `(p, ∞, s_ker)`-atom under any
`(s_ker, δ)`-regular convolution Calderón–Zygmund operator. -/
theorem summable_one_add_norm_pow_mul_conv_cz_atom {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : Fin n → ℤ} {L : ℕ} (hL : 1 ≤ L) {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a) :
    Summable fun j : Fin n → ℤ ↦
      (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) * ‖T (atomToLp2 ha) j‖ := by
  obtain ⟨C_out, hC_out, h_outer⟩ :=
    exists_norm_cz_atom_outer_le hn hT.toIsDiscreteCZOperator hp₀ hp₁ le_top le_rfl
  obtain ⟨hsh_sum, _⟩ := latticeShell_summable_and_tsum_le k₀ (R := 1) le_rfl
    hT.toIsDiscreteCZOperator.delta_pos
  let R_B : ℕ := Nat.ceil (2 * √(n : ℝ) * (L : ℝ))
  let S_B : Finset (Fin n → ℤ) := MeasureTheory.discreteSymmCube k₀ R_B
  have hSB_cover : ∀ j ∉ S_B, 2 * √(n : ℝ) * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) :=
    fun j hj ↦ discreteLatticeNorm_ge_of_notMem_symmCube k₀ _ hj
  let C₀ : ℝ := (1 + discreteLatticeNorm k₀) ^ s_ker *
    (C_out * (L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ - (n : ℝ) / p))
  have h_in : Summable fun j : Fin n → ℤ ↦
      if j ∈ S_B then (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) * ‖T (atomToLp2 ha) j‖ else 0 :=
    summable_of_ne_finset_zero (s := S_B) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (by
    linarith [discreteLatticeNorm_nonneg j]) _) (norm_nonneg _)) (fun j ↦ ?_)
    (h_in.add (hsh_sum.mul_left C₀))
  have h1j_nn : 0 ≤ 1 + discreteLatticeNorm j := by linarith [discreteLatticeNorm_nonneg j]
  have h1jk_nn : 0 ≤ 1 + discreteLatticeNorm (j - k₀) := by
    linarith [discreteLatticeNorm_nonneg (j - k₀)]
  by_cases hj : j ∈ S_B
  · have hC₀_nn : 0 ≤ C₀ := mul_nonneg (pow_nonneg (by linarith [discreteLatticeNorm_nonneg k₀]) _)
      (mul_nonneg hC_out.le (Real.rpow_nonneg (Nat.cast_nonneg L) _))
    simp only [hj, ↓reduceIte, div_one]
    exact le_add_of_nonneg_right (mul_nonneg hC₀_nn (Real.rpow_nonneg h1jk_nn _))
  · simp only [hj, ↓reduceIte, zero_add, div_one]
    have htri : 1 + discreteLatticeNorm j ≤
        (1 + discreteLatticeNorm k₀) * (1 + discreteLatticeNorm (j - k₀)) := by
      have h1 : discreteLatticeNorm j ≤ discreteLatticeNorm (j - k₀) + discreteLatticeNorm k₀ := by
        simpa using discreteLatticeNorm_add_le (j - k₀) k₀
      nlinarith [discreteLatticeNorm_nonneg k₀, discreteLatticeNorm_nonneg (j - k₀)]
    have hpow_le : (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) ≤
        (1 + discreteLatticeNorm k₀) ^ s_ker * (1 +
          discreteLatticeNorm (j - k₀)) ^ (s_ker : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ h1j_nn htri s_ker
    have hpt := mul_le_mul hpow_le (h_outer k₀ L hL a ha j (hSB_cover j hj)) (norm_nonneg _)
      (mul_nonneg (pow_nonneg (by linarith [discreteLatticeNorm_nonneg k₀]) _)
        (Real.rpow_nonneg h1jk_nn _))
    refine hpt.trans_eq ?_
    have hexp : (1 + discreteLatticeNorm (j - k₀)) ^ (s_ker : ℝ) *
        (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) =
        (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - δ) := by
      rw [← Real.rpow_add (by linarith [discreteLatticeNorm_nonneg (j - k₀)])]; congr 1; ring
    dsimp only [C₀]; rw [← hexp]; ring

private lemma exists_nat_fun_card_eq {n k : ℕ} (β : Fin n → ℕ) (hβ : ∑ l, β l = k) :
    ∃ p : Fin k → Fin n, ∀ l : Fin n, (Finset.univ.filter fun i ↦ p i = l).card = β l := by
  induction k generalizing β with
  | zero =>
    refine ⟨Fin.elim0, fun l ↦ ?_⟩
    have : β l = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hβ.le)
    simp [this]
  | succ k ih =>
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin n, 0 < β l₀ := by
      by_contra h; push Not at h
      have : ∑ l, β l = 0 := Finset.sum_eq_zero fun l _ ↦ Nat.eq_zero_of_le_zero (h l); omega
    let β' : Fin n → ℕ := fun l ↦ if l = l₀ then β l - 1 else β l
    have hβ_eq : β = β' + Pi.single l₀ 1 := funext fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; simp only [β', ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
      · simp [β', hl]
    have hs1 : ∑ l : Fin n, (Pi.single l₀ 1 : Fin n → ℕ) l = 1 := by
      rw [Finset.sum_eq_single l₀] <;> simp +contextual
    have hsum' : ∑ l, β' l = k := by
      have := congrArg (fun f : Fin n → ℕ ↦ ∑ l, f l) hβ_eq
      simp only [Pi.add_apply, Finset.sum_add_distrib, hs1] at this; omega
    obtain ⟨p', hp'⟩ := ih β' hsum'
    let q : Fin (k + 1) → Fin n := Fin.cons l₀ p'
    refine ⟨q, fun l ↦ ?_⟩
    have hcard : (Finset.univ.filter fun i : Fin (k + 1) ↦ q i = l).card =
        (if l₀ = l then 1 else 0) + (Finset.univ.filter fun i : Fin k ↦ p' i = l).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ, q, Fin.cons_zero, Fin.cons_succ]
    rw [hcard, hp', hβ_eq, Pi.add_apply]; by_cases hl : l₀ = l <;> simp [hl, eq_comm]; omega

private lemma poly_coeff_eq_zero_of_real_eval_eq_zero :
    ∀ (n k : ℕ) (Q : (Fin n → ℕ) → ℂ),
      (∀ w : Fin n → ℝ, ∑ β ∈ polyIdxFinset n k, Q β * ∏ l, (w l : ℂ) ^ β l = 0) →
      ∀ β ∈ polyIdxFinset n k, Q β = 0
  | 0, k, Q, hQ, β, _ => by
    have h0 := hQ Fin.elim0
    have hidx : polyIdxFinset 0 k = {0} := by
      ext γ; simp [mem_polyIdxFinset, Subsingleton.elim γ 0]
    rw [hidx, Finset.sum_singleton] at h0
    have hβ0 : β = 0 := Subsingleton.elim β 0
    subst hβ0; simpa using h0
  | n + 1, k, Q, hQ, β, hβ => by
    let coeffR : ℕ → (Fin n → ℕ) → ℂ := fun r β' ↦ Q (Fin.cons r β')
    have hsplit_sum : ∀ (t : ℝ) (w' : Fin n → ℝ),
        ∑ γ ∈ polyIdxFinset (n + 1) k,
          Q γ * ∏ l, ((Fin.cons t w' : Fin (n + 1) → ℝ) l : ℂ) ^ γ l =
        ∑ r ∈ Finset.range (k + 1), (t : ℂ) ^ r *
          ∑ β' ∈ polyIdxFinset n k,
            (if r + ∑ l, β' l ≤ k then coeffR r β' else 0) * ∏ l, (w' l : ℂ) ^ β' l := by
      intro t w'
      let F : (Σ _ : ℕ, Fin n → ℕ) → ℂ :=
        fun p ↦ coeffR p.1 p.2 * ((t : ℂ) ^ p.1 * ∏ l, (w' l : ℂ) ^ p.2 l)
      have hbij : (polyIdxFinset (n + 1) k).sum (fun γ ↦
            Q γ * ∏ l, ((Fin.cons t w' : Fin (n + 1) → ℝ) l : ℂ) ^ γ l) =
          ∑ p ∈ (Finset.range (k + 1)).sigma (fun r ↦
            (polyIdxFinset n k).filter (fun β' ↦ r + ∑ l, β' l ≤ k)), F p := by
        refine Finset.sum_bij (fun γ _ ↦ ⟨γ 0, Fin.tail γ⟩)
          (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun γ _ ↦ ?_)
        · have hle := mem_polyIdxFinset.mp hγ
          rw [Fin.sum_univ_succ] at hle
          have hle' : γ 0 + ∑ l, Fin.tail γ l ≤ k := by simpa [Fin.tail] using hle
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_polyIdxFinset]
          exact ⟨by omega, by omega, hle'⟩
        · ext i; refine Fin.cases (congrArg Sigma.fst h) (fun l ↦ ?_) i
          simpa [Fin.tail] using congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) l
        · refine ⟨Fin.cons p.1 p.2, mem_polyIdxFinset.mpr ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
              mem_polyIdxFinset] at hp
            rw [Fin.sum_univ_succ, Fin.cons_zero]; simpa using hp.2.2
          · exact Sigma.ext (by simp) (heq_of_eq (funext fun l ↦ by simp [Fin.tail]))
        · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          dsimp only [F, coeffR]
          rw [show Fin.cons (γ 0) (Fin.tail γ) = γ from funext (Fin.cases rfl fun _ ↦ rfl)]; rfl
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; simp_rw [ite_mul, zero_mul, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun β' _ ↦ by dsimp only [F]; ring
    have hcoeff_zero : ∀ r ∈ Finset.range (k + 1), ∀ w' : Fin n → ℝ,
        ∑ β' ∈ polyIdxFinset n k,
          (if r + ∑ l, β' l ≤ k then coeffR r β' else 0) * ∏ l, (w' l : ℂ) ^ β' l = 0 := by
      intro r hr w'
      let P : Polynomial ℂ := ∑ r' ∈ Finset.range (k + 1),
        Polynomial.C (∑ β' ∈ polyIdxFinset n k,
          (if r' + ∑ l, β' l ≤ k then coeffR r' β' else 0) * ∏ l, (w' l : ℂ) ^ β' l) *
          Polynomial.X ^ r'
      have hPeval : ∀ t : ℝ, P.eval (t : ℂ) = 0 := fun t ↦ by
        dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact (Finset.sum_congr rfl fun r' _ ↦ mul_comm _ ((t : ℂ) ^ r')).trans
          ((hsplit_sum t w').symm.trans (hQ (Fin.cons t w')))
      have hP0 : P = 0 := by
        by_contra hne
        have hinf : (Set.range (Int.cast : ℤ → ℂ)).Infinite :=
          Set.infinite_range_of_injective Int.cast_injective
        obtain ⟨z, ⟨m, rfl⟩, hz⟩ := hinf.exists_notMem_finset P.roots.toFinset
        exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
          simpa using hPeval (m : ℝ))))
      have hcoeffP := congrArg (fun p : Polynomial ℂ ↦ p.coeff r) hP0
      dsimp only [P] at hcoeffP
      rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hcoeffP
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero] at hcoeffP
      simpa [Finset.mem_range.mp hr] using hcoeffP
    have hβ_sum := mem_polyIdxFinset.mp hβ
    rw [Fin.sum_univ_succ] at hβ_sum
    have hres := poly_coeff_eq_zero_of_real_eval_eq_zero n k
      (fun β' ↦ if β 0 + ∑ l, β' l ≤ k then coeffR (β 0) β' else 0)
      (hcoeff_zero (β 0) (Finset.mem_range.mpr (by omega)))
      (Fin.tail β) (mem_polyIdxFinset.mpr (by simp [Fin.tail]; omega))
    have hcons : Fin.cons (β 0) (Fin.tail β) = β := funext (Fin.cases rfl fun _ ↦ rfl)
    have hle : β 0 + ∑ l, Fin.tail β l ≤ k := by simpa [Fin.tail] using hβ_sum
    simpa [coeffR, hle, hcons] using hres

private lemma iteratedDeriv_const_mul_cexp (a c : ℂ) : ∀ (m : ℕ) (t : ℝ),
    iteratedDeriv m (fun x : ℝ ↦ a * Complex.exp (c * (x : ℂ))) t =
      a * c ^ m * Complex.exp (c * (t : ℂ))
  | 0, t => by simp [iteratedDeriv_zero]
  | m + 1, t => by
    have hfun : iteratedDeriv m (fun x : ℝ ↦ a * Complex.exp (c * (x : ℂ))) =
        fun x : ℝ ↦ a * c ^ m * Complex.exp (c * (x : ℂ)) :=
      funext (iteratedDeriv_const_mul_cexp a c m)
    rw [iteratedDeriv_succ, hfun]
    have hd : HasDerivAt (fun x : ℝ ↦ a * c ^ m * Complex.exp (c * (x : ℂ)))
        (a * c ^ (m + 1) * Complex.exp (c * (t : ℂ))) t := by
      have hexp := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t
        ((hasDerivAt_id t).ofReal_comp.const_mul c)
      refine (hexp.const_mul (a * c ^ m)).congr_deriv ?_
      simp [pow_succ]; ring
    exact hd.deriv

private lemma tsum_mFourier_eq_ae_mul_symbol {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) {p : ℝ}
    {k₀ : Fin n → ℤ} {L : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a)
    (hM_summ : Summable fun j : Fin n → ℤ ↦ ‖T (atomToLp2 ha) j‖) :
    (fun x : UnitAddTorus (Fin n) ↦
      ∑' j : Fin n → ℤ, T (atomToLp2 ha) j * UnitAddTorus.mFourier j x) =ᵐ[torusMeasure n]
      fun x ↦ m x * ∑ k ∈ discreteCube k₀ L, a k * UnitAddTorus.mFourier k x := by
  let M : (Fin n → ℤ) → ℂ := ⇑(T (atomToLp2 ha))
  let G_torus : UnitAddTorus (Fin n) → ℂ :=
    fun x ↦ ∑' j : Fin n → ℤ, M j * UnitAddTorus.mFourier j x
  let F_a : UnitAddTorus (Fin n) → ℂ :=
    fun x ↦ ∑ k ∈ discreteCube k₀ L, a k * UnitAddTorus.mFourier k x
  have hG_cont : Continuous G_torus := continuous_tsum
    (fun j ↦ continuous_const.mul (UnitAddTorus.mFourier j).continuous) hM_summ
    fun j x ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hF_cont : Continuous F_a := by dsimp only [F_a]; fun_prop
  have hm_fa : MemLp (fun x ↦ m x * F_a x) 2 (torusMeasure n) := by
    have hFa_lp : MemLp F_a 2 (torusMeasure n) :=
      hF_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (hFa_lp.const_smul hT.symbolBound).mono
      (hT.measurable_symbol.aestronglyMeasurable.mul hFa_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hT.symbol_bound_pos.le]
        exact mul_le_mul_of_nonneg_right (hT.norm_symbol_le x) (norm_nonneg _))
  have hG_lp : MemLp G_torus 2 (torusMeasure n) :=
    hG_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrepr_a : (UnitAddTorus.mFourierBasis.repr.symm (atomToLp2 ha) :
      UnitAddTorus (Fin n) → ℂ) =ᵐ[torusMeasure n] F_a := by
    have ha_eq : atomToLp2 ha = ∑ k ∈ discreteCube k₀ L, a k • lp.single 2 k (1 : ℂ) := by
      ext j; simp only [atomToLp2_apply, lp.coeFn_sum, lp.coeFn_smul, lp.single_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hj : j ∈ discreteCube k₀ L <;> simp [hj, ha.eq_zero_of_notMem]
    rw [ha_eq, map_sum]; simp_rw [map_smul, HilbertBasis.repr_symm_single,
      UnitAddTorus.coe_mFourierBasis]
    have hsum_lp : (∑ k ∈ discreteCube k₀ L, a k • UnitAddTorus.mFourierLp (d := Fin n) 2 k :
        Lp ℂ 2 (torusMeasure n)) =ᵐ[torusMeasure n] fun x ↦ ∑ k ∈ discreteCube k₀ L,
          a k * (UnitAddTorus.mFourierLp (d := Fin n) 2 k : UnitAddTorus (Fin n) → ℂ) x := by
      induction (discreteCube k₀ L) using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasure n)] with x hx
                 simp only [Finset.sum_empty, hx, Pi.zero_apply]
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        filter_upwards [Lp.coeFn_add (a k • UnitAddTorus.mFourierLp (d := Fin n) 2 k)
          (∑ i ∈ s, a i • UnitAddTorus.mFourierLp (d := Fin n) 2 i),
          Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin n) 2 k), ih] with x hadd hsm his
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm; rw [hadd, hsm, his]
    filter_upwards [hsum_lp, ae_all_iff.mpr fun k : Fin n → ℤ ↦
      UnitAddTorus.coeFn_mFourierLp (d := Fin n) 2 k] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hx2 k])
  have hcoeff_eq : ∀ j : Fin n → ℤ,
      UnitAddTorus.mFourierBasis.repr (hG_lp.toLp G_torus) j =
      UnitAddTorus.mFourierBasis.repr (hm_fa.toLp (fun x ↦ m x * F_a x)) j := fun j ↦ by
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
    have h1 : UnitAddTorus.mFourierCoeff (hG_lp.toLp G_torus) j = M j := by
      rw [show UnitAddTorus.mFourierCoeff (hG_lp.toLp G_torus) j =
          UnitAddTorus.mFourierCoeff G_torus j from integral_congr_ae
            (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hG_lp.coeFn_toLp)]
      have h_int : ∀ i, Integrable (fun x : UnitAddTorus (Fin n) ↦
          UnitAddTorus.mFourier (-j) x * (M i * UnitAddTorus.mFourier i x)) (torusMeasure n) :=
        fun i ↦ ((UnitAddTorus.mFourier (-j)).continuous.mul (continuous_const.mul
          (UnitAddTorus.mFourier i).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_sum_int : Summable fun i ↦ ∫ x, ‖UnitAddTorus.mFourier (-j) x *
          (M i * UnitAddTorus.mFourier i x)‖ ∂torusMeasure n := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
          hM_summ
        simp [norm_mFourier_apply]; rfl
      change ∫ x, UnitAddTorus.mFourier (-j) x * (∑' i, M i * UnitAddTorus.mFourier i x)
        ∂torusMeasure n = M j
      rw [show (fun x ↦ UnitAddTorus.mFourier (-j) x * ∑' i, M i * UnitAddTorus.mFourier i x) =
          fun x ↦ ∑' i, UnitAddTorus.mFourier (-j) x * (M i * UnitAddTorus.mFourier i x) from
          funext fun x ↦ tsum_mul_left.symm,
        ← MeasureTheory.integral_tsum_of_summable_integral_norm h_int h_sum_int]
      have h_orth : ∀ i : Fin n → ℤ, ∫ x, UnitAddTorus.mFourier (-j) x *
          (M i * UnitAddTorus.mFourier i x) ∂torusMeasure n = if i = j then M j else 0 := fun i ↦ by
        have hint1 : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier i) j =
            if i = j then 1 else 0 := by
          rw [← UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier i) j]
          change UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 i) j = _
          rw [← UnitAddTorus.coe_mFourierBasis, ← UnitAddTorus.mFourierBasis_repr,
            HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
          simp [eq_comm]
        have h2 : ∫ x, UnitAddTorus.mFourier (-j) x * (M i * UnitAddTorus.mFourier i x)
            ∂torusMeasure n = M i * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier i) j := by
          rw [show (fun x ↦ UnitAddTorus.mFourier (-j) x * (M i * UnitAddTorus.mFourier i x)) =
              fun x ↦ M i * (UnitAddTorus.mFourier (-j) x * UnitAddTorus.mFourier i x) by
            ext x; ring, integral_const_mul]; rfl
        rw [h2, hint1]; split_ifs with hij <;> simp [hij]
      simp_rw [h_orth]; simp
    have h2 : UnitAddTorus.mFourierCoeff (hm_fa.toLp (fun x ↦ m x * F_a x)) j = M j := by
      have hae : (fun x ↦ UnitAddTorus.mFourier (-j) x • (hm_fa.toLp (fun x ↦ m x * F_a x) :
          UnitAddTorus (Fin n) → ℂ) x) =ᵐ[torusMeasure n] fun x ↦ UnitAddTorus.mFourier (-j) x •
          (m x * (UnitAddTorus.mFourierBasis.repr.symm (atomToLp2 ha) :
            UnitAddTorus (Fin n) → ℂ) x) := by
        filter_upwards [hm_fa.coeFn_toLp, hrepr_a] with x hx1 hx2; rw [hx1, hx2]
      exact (integral_congr_ae hae).trans (hT.symbol_rep (atomToLp2 ha) j).symm
    rw [h1, h2]
  have hLp_eq := UnitAddTorus.mFourierBasis.repr.injective (lp.ext (funext hcoeff_eq))
  exact hG_lp.coeFn_toLp.symm.trans (hLp_eq ▸ hm_fa.coeFn_toLp)

private lemma norm_torus_poly_atom_le {n s_ker : ℕ} {p : ℝ} {k₀ : Fin n → ℤ} {L : ℕ}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a)
    (y : Fin n → ℝ) :
    ‖∑ k ∈ discreteCube k₀ L, a k * UnitAddTorus.mFourier k (fun i ↦ (y i : UnitAddCircle))‖ ≤
      (∑ k ∈ discreteCube k₀ L, ‖a k‖ *
        ((2 * Real.pi * ∑ i, |(k i : ℝ)|) ^ (s_ker + 1) / (Nat.factorial (s_ker + 1) : ℝ))) *
      ‖y‖ ^ (s_ker + 1) := by
  let θ : (Fin n → ℤ) → ℝ := fun k ↦ 2 * Real.pi * ∑ i, (k i : ℝ) * y i
  have h_zero : ∑ k ∈ discreteCube k₀ L, a k * ∑ r ∈ Finset.range (s_ker + 1),
      (Complex.I * (θ k : ℂ)) ^ r / (Nat.factorial r : ℂ) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrs : r ≤ s_ker := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    let P : (Fin n → ℤ) → ℂ := fun k ↦
      ((Complex.I * (2 * Real.pi : ℂ)) ^ r / (Nat.factorial r : ℂ)) *
        (∑ i, (y i : ℂ) * (k i : ℂ)) ^ r
    have hP_mem : P ∈ polySubmodule n s_ker := by
      have hlin : (fun k : Fin n → ℤ ↦ ∑ i, (y i : ℂ) * (k i : ℂ)) ∈ polySubmodule n 1 := by
        rw [show (fun k : Fin n → ℤ ↦ ∑ i, (y i : ℂ) * (k i : ℂ)) =
            ∑ i : Fin n, (y i : ℂ) • fun k : Fin n → ℤ ↦ (k i : ℂ) by ext k; simp]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (coord_mem_polySubmodule i le_rfl)
      have hpow : ∀ d : ℕ, (fun k : Fin n → ℤ ↦ (∑ i, (y i : ℂ) * (k i : ℂ)) ^ d) ∈
          polySubmodule n d := fun d ↦ by
        induction d with
        | zero => simpa using const_mem_polySubmodule (n := n) (d := 0) (1 : ℂ)
        | succ d ih =>
          rw [show (fun k : Fin n → ℤ ↦ (∑ i, (y i : ℂ) * (k i : ℂ)) ^ (d + 1)) =
              (fun k ↦ (∑ i, (y i : ℂ) * (k i : ℂ)) ^ d) * (fun k ↦ ∑ i, (y i : ℂ) * (k i : ℂ))
            by ext k; simp only [Pi.mul_apply]; ring]
          exact mul_mem_polySubmodule le_rfl ih hlin
      exact Submodule.smul_mem _ _ (polySubmodule_mono hrs (hpow r))
    have hsum_eq : ∑ k ∈ discreteCube k₀ L, a k *
        ((Complex.I * (θ k : ℂ)) ^ r / (Nat.factorial r : ℂ)) =
        ∑ k ∈ discreteCube k₀ L, P k * a k := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [P, θ]; push_cast; rw [mul_pow, mul_pow, mul_div_assoc', mul_comm (a k)]
      rw [show (∑ x, (k x : ℂ) * (y x : ℂ)) = ∑ i, (y i : ℂ) * (k i : ℂ) from
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]; ring
    rw [hsum_eq]; exact ha.sum_of_isPolyOfDeg_eq_zero le_rfl ((isPolyOfDeg_def s_ker P).mpr hP_mem)
  have hFa_eq : ∑ k ∈ discreteCube k₀ L,
    a k * UnitAddTorus.mFourier k (fun i ↦ (y i : UnitAddCircle)) =
      ∑ k ∈ discreteCube k₀ L, a k * (Complex.exp (Complex.I * (θ k : ℂ)) -
        ∑ r ∈ Finset.range (s_ker + 1), (Complex.I * (θ k : ℂ)) ^ r / (Nat.factorial r : ℂ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, h_zero, sub_zero, mFourier_coe_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [θ]; push_cast; congr 2; ring
  rw [hFa_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  rw [norm_mul]
  have hs : ∑ i : Fin n, |(k i : ℝ) * y i| ≤ ∑ i : Fin n, |(k i : ℝ)| * ‖y‖ :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)
  have hθ_bd : |θ k| ≤ (2 * Real.pi * ∑ i, |(k i : ℝ)|) * ‖y‖ := by
    dsimp only [θ]; rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) Real.two_pi_pos.le).trans ?_
    rw [← Finset.sum_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs Real.two_pi_pos.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left ((norm_cexp_I_mul_sub_sum_le (s_ker + 1) (θ k)).trans
    (div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hθ_bd (s_ker + 1)).trans_eq
      (mul_pow _ _ _)) (Nat.cast_nonneg _))) (norm_nonneg _)).trans_eq ?_; ring

private lemma norm_fourier_series_box_le {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) {G_torus F_a : UnitAddTorus (Fin n) → ℂ}
    (hG_cont : Continuous G_torus) (hG_ae : G_torus =ᵐ[torusMeasure n] fun x ↦ m x * F_a x)
    {C_a : ℝ} (hFa_bd : ∀ y : Fin n →
      ℝ, ‖F_a (fun i ↦ (y i : UnitAddCircle))‖ ≤ C_a * ‖y‖ ^ (s_ker + 1)) :
    ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
      ‖G_torus (fun i ↦ (y i : UnitAddCircle))‖ ≤ hT.symbolBound * C_a * ‖y‖ ^ (s_ker + 1) := by
  let G : (Fin n → ℝ) → ℂ := fun y ↦ G_torus (fun i ↦ (y i : UnitAddCircle))
  have hG_c : Continuous G := hG_cont.comp (continuous_pi fun i ↦
    (AddCircle.continuous_mk' 1).comp (continuous_apply i))
  intro y hy; by_contra hlt; push Not at hlt
  let V : Set (Fin n → ℝ) := (Set.univ.pi fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∩
    {z | 0 < ‖G z‖ - hT.symbolBound * C_a * ‖z‖ ^ (s_ker + 1)}
  have hV_open : IsOpen V := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).inter
    (isOpen_lt continuous_const (hG_c.norm.sub (continuous_const.mul (continuous_norm.pow _))))
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨y, hy, sub_pos.mpr hlt⟩
  let S_ioc : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  let bad : UnitAddTorus (Fin n) → ℝ≥0∞ :=
    Set.indicator {x : UnitAddTorus (Fin n) | ¬ ‖G_torus x‖ ≤ hT.symbolBound * ‖F_a x‖} 1
  have hbad_ae : bad =ᵐ[torusMeasure n] 0 := by
    filter_upwards [hG_ae] with x hx
    have hx_le : ‖G_torus x‖ ≤ hT.symbolBound * ‖F_a x‖ := by
      rw [hx, norm_mul]; exact mul_le_mul_of_nonneg_right (hT.norm_symbol_le x) (norm_nonneg _)
    simp [bad, hx_le]
  have hS_ioc_int : ∫⁻ (x : Fin n → ℝ) in S_ioc, bad (fun i ↦ (x i : UnitAddCircle)) = 0 := by
    dsimp only [S_ioc]; rw [← UnitAddTorus.lintegral_preimage bad (fun _ ↦ (-1 / 2 : ℝ))]
    change ∫⁻ x : UnitAddTorus (Fin n), bad x ∂torusMeasure n = 0
    rw [lintegral_congr_ae hbad_ae]; simp
  have hV_le : volume V ≤ ∫⁻ (x : Fin n → ℝ) in S_ioc, bad (fun i ↦ (x i : UnitAddCircle)) := by
    rw [← setLIntegral_one V]
    refine (setLIntegral_congr_fun hV_open.measurableSet fun x hx ↦ ?_).symm.le.trans
      (lintegral_mono_set fun x hx i ↦
        ⟨(hx.1 i (Set.mem_univ i)).1, (hx.1 i (Set.mem_univ i)).2.le.trans (by norm_num)⟩)
    have hnot : ¬ ‖G_torus (fun i ↦ (x i : UnitAddCircle))‖ ≤
        hT.symbolBound * ‖F_a (fun i ↦ (x i : UnitAddCircle))‖ := not_le.mpr
      (((mul_le_mul_of_nonneg_left (hFa_bd x) hT.symbol_bound_pos.le).trans_eq
        (mul_assoc _ _ _).symm).trans_lt (sub_pos.mp hx.2))
    dsimp only [bad]; rw [Set.indicator_of_mem hnot]; rfl
  rw [hS_ioc_int] at hV_le; exact hV_pos.not_ge hV_le

private lemma tsum_dot_pow_mul_eq_zero_of_box_le {n s_ker : ℕ} {M : (Fin n → ℤ) → ℂ}
    (hM_summ_s : Summable fun j : Fin n → ℤ ↦ (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) * ‖M j‖)
    {C_b : ℝ} (hG_box : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
      ‖∑' j : Fin n → ℤ, M j * UnitAddTorus.mFourier j (fun i ↦ (y i : UnitAddCircle))‖ ≤
        C_b * ‖y‖ ^ (s_ker + 1))
    (v : Fin n → ℝ) {k : ℕ} (hk : k ≤ s_ker) :
    ∑' j : Fin n → ℤ, (∑ l, (j l : ℝ) * v l : ℂ) ^ k * M j = 0 := by
  let ω : (Fin n → ℤ) → ℝ := fun j ↦ 2 * Real.pi * ∑ l, (j l : ℝ) * v l
  let f_term : (Fin n → ℤ) → ℝ → ℂ :=
    fun j t ↦ M j * Complex.exp ((Complex.I * (ω j : ℂ)) * (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ ∑' j : Fin n → ℤ, M j *
    UnitAddTorus.mFourier j (fun i ↦ ((t • v) i : UnitAddCircle))
  have hg_eq : ∀ t : ℝ, g t = ∑' j : Fin n → ℤ, f_term j t := fun t ↦ tsum_congr fun j ↦ by
    have hsum_t : (∑ i, (j i : ℂ) * (((t • v) i : ℝ) : ℂ)) =
        (t : ℂ) * ∑ l, (j l : ℂ) * (v l : ℂ) := by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [f_term]; rw [mFourier_coe_apply, hsum_t]; congr 2; dsimp only [ω]; push_cast; ring
  let C_v : ℝ := 2 * Real.pi * ∑ l, |v l|
  let u : ℕ → (Fin n → ℤ) → ℝ :=
    fun m j ↦ C_v ^ m * ((1 + discreteLatticeNorm j) ^ (s_ker : ℝ) * ‖M j‖)
  have hu_summ : ∀ m : ℕ, Summable (u m) := fun m ↦ hM_summ_s.mul_left (C_v ^ m)
  have hω_bd : ∀ j : Fin n → ℤ, |ω j| ≤ C_v * (1 + discreteLatticeNorm j) := fun j ↦ by
    dsimp only [ω, C_v]; rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have hsum_le : |∑ l, (j l : ℝ) * v l| ≤ (∑ l, |v l|) * (1 + discreteLatticeNorm j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_; rw [abs_mul, mul_comm |(j l : ℝ)|]
      exact mul_le_mul_of_nonneg_left
        ((abs_coord_le_discreteLatticeNorm j l).trans (le_add_of_nonneg_left zero_le_one))
        (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum_le Real.two_pi_pos.le).trans_eq (by ring)
  have hf_iter : ∀ (m : ℕ) (j : Fin n → ℤ) (t : ℝ), iteratedDeriv m (f_term j) t =
      M j * (Complex.I * (ω j : ℂ)) ^ m * Complex.exp ((Complex.I * (ω j : ℂ)) * (t : ℂ)) :=
    fun m j t ↦ iteratedDeriv_const_mul_cexp (M j) (Complex.I * (ω j : ℂ)) m t
  have hf_bd : ∀ (m : ℕ), m ≤ s_ker → ∀ (j : Fin n → ℤ) (t : ℝ),
      ‖iteratedFDeriv ℝ m (f_term j) t‖ ≤ u m j := fun m hm j t ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf_iter m j t, norm_mul, norm_mul,
      norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_norm : ‖Complex.exp ((Complex.I * (ω j : ℂ)) * (t : ℂ))‖ = 1 := by
      rw [show (Complex.I * (ω j : ℂ)) * (t : ℂ) =
        ((ω j * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp_norm, mul_one]
    have h1j : 1 ≤ 1 + discreteLatticeNorm j := by linarith [discreteLatticeNorm_nonneg j]
    have hpow_le : |ω j| ^ m ≤ C_v ^ m * (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) := by
      have hCv_nn : 0 ≤ C_v :=
        mul_nonneg Real.two_pi_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1j hm) (pow_nonneg hCv_nn m)
      rw [← mul_pow] at h2
      rw [Real.rpow_natCast]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hω_bd j) m).trans h2
    exact (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)).trans_eq (by dsimp only [u]; ring)
  have hf_contDiff : ∀ j : Fin n → ℤ, ContDiff ℝ (s_ker : ℕ∞) (f_term j) := fun j ↦
    ((contDiff_const (c := M j)).mul
      (((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp
        ((contDiff_const (c := Complex.I * (ω j : ℂ))).mul Complex.ofRealCLM.contDiff))).of_le
      le_top
  have hg_contDiff : ContDiff ℝ (s_ker : ℕ∞) g := by
    rw [show g = fun t ↦ ∑' j : Fin n → ℤ, f_term j t from funext hg_eq]
    exact contDiff_tsum hf_contDiff (fun m _ ↦ hu_summ m)
      (fun m j t hm ↦ hf_bd m (Nat.cast_le.mp hm) j t)
  have hg_iter : ∀ m : ℕ, m ≤ s_ker → ∀ t : ℝ, iteratedDeriv m g t =
      ∑' j : Fin n → ℤ, M j * (Complex.I * (ω j : ℂ)) ^ m *
        Complex.exp ((Complex.I * (ω j : ℂ)) * (t : ℂ)) := by
    intro m hm; induction m with
    | zero => intro t; simpa [iteratedDeriv_zero, f_term] using hg_eq t
    | succ m ih =>
      intro t; have hm' : m ≤ s_ker := Nat.le_of_succ_le hm
      rw [iteratedDeriv_succ, show iteratedDeriv m g = fun y : ℝ ↦ ∑' j : Fin n → ℤ,
          M j * (Complex.I * (ω j : ℂ)) ^ m * Complex.exp ((Complex.I * (ω j : ℂ)) * (y : ℂ))
        from funext (ih hm')]
      have hts := hasDerivAt_tsum
        (g := fun (j : Fin n → ℤ) (y : ℝ) ↦ M j * (Complex.I * (ω j : ℂ)) ^ m *
          Complex.exp ((Complex.I * (ω j : ℂ)) * (y : ℂ)))
        (g' := fun (j : Fin n → ℤ) (y : ℝ) ↦ M j * (Complex.I * (ω j : ℂ)) ^ (m + 1) *
          Complex.exp ((Complex.I * (ω j : ℂ)) * (y : ℂ)))
        (y₀ := (0 : ℝ)) (hu_summ (m + 1))
        (fun j y ↦ (((Complex.hasDerivAt_exp ((Complex.I * (ω j : ℂ)) * (y : ℂ))).comp y
          ((hasDerivAt_id y).ofReal_comp.const_mul (Complex.I * (ω j : ℂ)))).const_mul
          (M j * (Complex.I * (ω j : ℂ)) ^ m)).congr_deriv (by simp [pow_succ]; ring))
        (fun j y ↦ by
          have hnorm := hf_bd (m + 1) hm j y
          rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf_iter (m + 1) j y] at hnorm)
        (Summable.of_norm_bounded (hu_summ m) fun j ↦ by
          have hnorm := hf_bd m hm' j 0
          rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf_iter m j 0] at hnorm)
      exact (hts t).deriv
  have hiter_zero : ∀ r : ℕ, r ≤ s_ker → iteratedDeriv r g 0 = 0 := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr; rcases eq_or_ne r 0 with rfl | hr0
      · have h0_le := hG_box 0 fun i _ ↦ by simp only [Pi.zero_apply, Set.mem_Ioo]; norm_num
        simp only [norm_zero, zero_pow (Nat.succ_ne_zero s_ker), mul_zero] at h0_le
        rw [iteratedDeriv_zero]; simpa [g] using norm_le_zero_iff.mp h0_le
      · have h_tay : (fun t ↦ g t - taylorWithinEval g r Set.univ 0 t) =o[𝓝 0] fun t ↦ t ^ r := by
          simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ))
            (hg_contDiff.of_le (Nat.cast_le.mpr hr))
        have h_tay_eq : ∀ t : ℝ, taylorWithinEval g r Set.univ 0 t =
            ((Nat.factorial r : ℝ)⁻¹ * t ^ r) • iteratedDeriv r g 0 := fun t ↦ by
          rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ ?_,
            zero_add, sub_zero, iteratedDerivWithin_univ]
          rw [iteratedDerivWithin_univ,
            ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hr), smul_zero]
        have hg_littleO : g =o[𝓝 0] fun t : ℝ ↦ t ^ r := by
          let C₁ : ℝ := C_b * ‖v‖ ^ (s_ker + 1)
          have hg_bigO : g =O[𝓝 0] fun t : ℝ ↦ t ^ (s_ker + 1) := by
            refine Asymptotics.IsBigO.of_bound C₁ (Metric.eventually_nhds_iff.mpr
              ⟨(2 * (‖v‖ + 1))⁻¹, by positivity, fun t ht ↦ ?_⟩)
            rw [Real.dist_eq, sub_zero] at ht
            have htv_box : t • v ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
              fun i _ ↦ by
                have h1 : |(t • v) i| ≤ |t| * ‖v‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using norm_le_pi_norm (t • v) i
                have h2 : |t| * (‖v‖ + 1) < 1 / 2 :=
                  (mul_lt_mul_of_pos_right ht (by positivity : 0 < ‖v‖ + 1)).trans_eq
                    (by field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity])
                have hlt := abs_lt.mp (h1.trans_lt
                  ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans_lt h2))
                exact ⟨by linarith, by linarith⟩
            have hb := hG_box (t • v) htv_box
            change ‖g t‖ ≤ _ at hb; rw [norm_smul, Real.norm_eq_abs, mul_pow] at hb
            refine hb.trans_eq ?_; rw [Real.norm_eq_abs, abs_pow]; dsimp only [C₁]; ring
          exact hg_bigO.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by omega : r < s_ker + 1))
        have h_term_o : (fun t : ℝ ↦ ((Nat.factorial r : ℝ)⁻¹ * t ^ r) •
            iteratedDeriv r g 0) =o[𝓝 0] fun t : ℝ ↦ t ^ r := by
          simpa [h_tay_eq] using hg_littleO.sub h_tay
        refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
          (h_term_o.bound (show 0 < ε / (Nat.factorial r : ℝ) by positivity))
        have ht_pos : 0 < (δ₁ / 2) ^ r := pow_pos (half_pos hδ₁_pos) r
        have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
        have hhalf := hδ₁ (y := δ₁ / 2)
          (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hfac_pos) ht_pos),
          Real.norm_eq_abs, abs_of_pos ht_pos, mul_assoc, mul_comm ((δ₁ / 2) ^ r),
          ← mul_assoc] at hhalf
        have hmul := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hhalf ht_pos) hfac_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul,
          mul_div_cancel₀ _ hfac_pos.ne'] at hmul
  have h0 := hiter_zero k hk; rw [hg_iter k hk 0] at h0
  have h_eq : ∑' j : Fin n → ℤ, M j * (Complex.I * (ω j : ℂ)) ^ k *
      Complex.exp ((Complex.I * (ω j : ℂ)) * ((0 : ℝ) : ℂ)) =
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) ^ k *
        ∑' j : Fin n → ℤ, (∑ l, (j l : ℝ) * v l : ℂ) ^ k * M j := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ω]
    push_cast; simp only [mul_pow]; ring
  rw [h_eq, mul_eq_zero] at h0
  exact h0.resolve_left (pow_ne_zero k
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')))

/-- Unconditional moment annihilation up to order `s_ker` for images of `(p, ∞, s_ker)`-atoms
under any `(s_ker, δ)`-regular convolution Calderón–Zygmund operator. -/
theorem tsum_multiPow_mul_conv_cz_atom_eq_zero {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : Fin n → ℤ} {L : ℕ} (hL : 1 ≤ L) {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) a) :
    ∀ β : Fin n → ℕ, (∑ l, β l) ≤ s_ker →
      ∑' j : Fin n → ℤ, multiPow j β * T (atomToLp2 ha) j = 0 := by
  let M : (Fin n → ℤ) → ℂ := ⇑(T (atomToLp2 ha))
  have hM_summ_s := summable_one_add_norm_pow_mul_conv_cz_atom hn hT hp₀ hp₁ hL ha
  have hM_summ : Summable fun j : Fin n → ℤ ↦ ‖M j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      have h1 : (1 : ℝ) ≤ (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) :=
        Real.one_le_rpow (by linarith [discreteLatticeNorm_nonneg j]) (Nat.cast_nonneg _)
      simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (M j))) hM_summ_s
  let G_torus : UnitAddTorus (Fin n) → ℂ :=
    fun x ↦ ∑' j : Fin n → ℤ, M j * UnitAddTorus.mFourier j x
  have hG_cont : Continuous G_torus := continuous_tsum
    (fun j ↦ continuous_const.mul (UnitAddTorus.mFourier j).continuous) hM_summ
    fun j x ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hG_box := norm_fourier_series_box_le hT hG_cont
    (tsum_mFourier_eq_ae_mul_symbol hT ha hM_summ) (norm_torus_poly_atom_le ha)
  intro β hβ
  let k : ℕ := ∑ l, β l
  let count : (Fin k → Fin n) → (Fin n → ℕ) :=
    fun p l ↦ (Finset.univ.filter fun i : Fin k ↦ p i = l).card
  have hcount_sum : ∀ p : Fin k → Fin n, ∑ l : Fin n, count p l = k := fun p ↦
    (Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm.trans (by simp)
  let c_mult : (Fin n → ℕ) → ℕ :=
    fun γ ↦ (Finset.univ.filter fun p : Fin k → Fin n ↦ count p = γ).card
  have hpow_exp : ∀ (j : Fin n → ℤ) (v : Fin n → ℝ),
      (∑ l : Fin n, (j l : ℝ) * v l : ℂ) ^ k * M j =
        ∑ γ ∈ polyIdxFinset n k, (c_mult γ : ℂ) * (multiPow j γ * M j) * ∏ l, (v l : ℂ) ^ γ l := by
    intro j v
    rw [show (∑ l : Fin n, (j l : ℝ) * v l : ℂ) = ∑ l : Fin n, (j l : ℂ) * (v l : ℂ) by
      push_cast; rfl, Fintype.sum_pow]
    have hprod : ∀ p : Fin k → Fin n,
        (∏ i : Fin k, (j (p i) : ℂ) * (v (p i) : ℂ)) =
          multiPow j (count p) * ∏ l : Fin n, (v l : ℂ) ^ count p l := fun p ↦ by
      have hp1 : ∏ i : Fin k, (j (p i) : ℂ) * (v (p i) : ℂ) =
          ∏ l : Fin n, ((j l : ℂ) * (v l : ℂ)) ^ count p l := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := p) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hp1, multiPow_def]; simp_rw [mul_pow, Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := count) (s := Finset.univ)
      (t := polyIdxFinset n k) (fun p _ ↦ mem_polyIdxFinset.mpr (hcount_sum p).le)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hconst : ∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin n ↦ count p = γ),
        multiPow j (count p) * (∏ l, (v l : ℂ) ^ count p l) * M j =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin k → Fin n ↦ count p = γ),
          multiPow j γ * M j * ∏ l, (v l : ℂ) ^ γ l :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; ring
    rw [hconst, Finset.sum_const, nsmul_eq_mul]; dsimp only [c_mult]; ring
  have h_summ_γ : ∀ γ ∈ polyIdxFinset n k, Summable fun j : Fin n → ℤ ↦ multiPow j γ * M j :=
    fun γ hγ ↦ Summable.of_norm_bounded hM_summ_s fun j ↦ by
      have h1j : (1 : ℝ) ≤ 1 + discreteLatticeNorm j := by linarith [discreteLatticeNorm_nonneg j]
      have hmp : ‖multiPow j γ‖ ≤ (1 + discreteLatticeNorm j) ^ (s_ker : ℝ) := by
        rw [multiPow_def, norm_prod]
        have hprod_le : ∏ l : Fin n, ‖(j l : ℂ) ^ γ l‖ ≤
            ∏ l : Fin n, (1 + discreteLatticeNorm j) ^ γ l := by
          gcongr with l; rw [norm_pow, Complex.norm_intCast]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_coord_le_discreteLatticeNorm j l).trans (le_add_of_nonneg_left zero_le_one)) _
        refine hprod_le.trans ?_; rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1j
          (by exact_mod_cast (mem_polyIdxFinset.mp hγ).trans hβ)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hmp (norm_nonneg _)
  have hpoly_zero : ∀ v : Fin n → ℝ,
      ∑ γ ∈ polyIdxFinset n k,
        ((c_mult γ : ℂ) * ∑' j : Fin n → ℤ, multiPow j γ * M j) * ∏ l, (v l : ℂ) ^ γ l = 0 :=
    fun v ↦ by
    have h_tsum_eq : ∑ γ ∈ polyIdxFinset n k,
          ((c_mult γ : ℂ) * ∑' j : Fin n → ℤ, multiPow j γ * M j) * ∏ l, (v l : ℂ) ^ γ l =
        ∑' j : Fin n → ℤ, (∑ l, (j l : ℝ) * v l : ℂ) ^ k * M j := by
      simp_rw [hpow_exp, Summable.tsum_finsetSum fun γ hγ ↦
        ((h_summ_γ γ hγ).mul_left (c_mult γ : ℂ)).mul_right _]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [tsum_mul_right, tsum_mul_left]
    rw [h_tsum_eq]; exact tsum_dot_pow_mul_eq_zero_of_box_le hM_summ_s hG_box v hβ
  have hβ_coeff := poly_coeff_eq_zero_of_real_eval_eq_zero n k
    (fun γ ↦ (c_mult γ : ℂ) * ∑' j : Fin n → ℤ, multiPow j γ * M j) hpoly_zero
    β (mem_polyIdxFinset.mpr le_rfl)
  obtain ⟨p_wit, hp_wit⟩ := exists_nat_fun_card_eq β rfl
  have hc_pos : 0 < c_mult β := Finset.card_pos.mpr ⟨p_wit, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, funext hp_wit⟩⟩
  exact (mul_eq_zero.mp hβ_coeff).resolve_left (Nat.cast_ne_zero.mpr hc_pos.ne')

/-- Unconditional convolution `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` continuity
(`discreteAtomicHardyEPow` version) for any `(s_ker, δ)`-regular convolution Calderón–Zygmund
operator, all `1 ≤ n`, `0 < p ≤ 1` with `n (p⁻¹ - 1) < s_ker + δ`, and all admissible `(q, s)`. -/
theorem exists_discreteAtomicHardyEPow_le_of_conv_cz {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n p q s (⇑(T (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  have hs_ker : discreteHardyOrder n p ≤ s_ker := Nat.lt_succ_iff.mp (by
    exact_mod_cast (by linarith [discreteHardyOrder_le (n := n) hp₀ hp₁,
      hT.toIsDiscreteCZOperator.delta_le_one] : (discreteHardyOrder n p : ℝ) < (s_ker : ℝ) + 1))
  exact exists_discreteAtomicHardyEPow_le_of_cz_atom_moment hn hT.toIsDiscreteCZOperator
    hp₀ hp₁ hp_ker hq hpq hs fun _ _ hL _ ha β hβ ↦
      tsum_multiPow_mul_conv_cz_atom_eq_zero hn hT hp₀ hp₁ hL ha β (hβ.trans hs_ker)

/-- Unconditional `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` continuity theorem for
any `(s_ker, δ)`-regular convolution discrete Calderón–Zygmund operator. -/
theorem IsDiscreteConvCZOperator.hardy_bound {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      MemDiscreteAtomicHardy n p q s (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) ∧
        discreteAtomicHardyNorm n p q s (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) ≤
          C * discreteAtomicHardyNorm n p q s f := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_discreteAtomicHardyEPow_le_of_conv_cz hn hT hp₀ hp₁ hp_ker hq hpq hs
  exact ⟨C ^ (1 / p), Real.rpow_pos_of_pos hC _, fun f hf ↦ hardy_bound_of_epow_le hp₀ hf hC
    (by rw [hardyToLp2_eq_discreteToLp2]; exact hbd f (hardy_eLpNorm_two_lt_top hp₀ hp₁ hq hf))⟩

/-- Unconditional `H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` continuity theorem for any
`(s_ker, δ)`-regular convolution discrete Calderón–Zygmund operator. -/
theorem IsDiscreteConvCZOperator.lp_bound {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {κ : (Fin n → ℤ) → ℂ} {m : UnitAddTorus (Fin n) → ℂ}
    (hT : IsDiscreteConvCZOperator n s_ker δ T κ m)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      Summable (fun j : Fin n → ℤ ↦ ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ∧
        (∑' j : Fin n → ℤ, ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ^ (1 / p) ≤
          C * discreteAtomicHardyNorm n p q s f :=
  hT.toIsDiscreteCZOperator.lp_bound_of_memDiscreteAtomicHardy hn hp₀ hp₁ hp_ker hq hpq hs

example : IsDiscreteConvCZOperator 1 0 1
    (ContinuousLinearMap.id ℂ (lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2))
    (Pi.single 0 1) (fun _ ↦ 1) := by
  refine ⟨⟨zero_lt_one, le_rfl, fun a j ↦ ?_, 1, zero_lt_one, fun j k ↦ ?_,
    fun α hα j k k₀ hdist ↦ ?_⟩, measurable_const, ⟨1, zero_lt_one, fun _ ↦ by simp⟩,
    fun a j ↦ ?_⟩
  · exact (hasSum_ite_eq j (a j)).congr_fun fun k ↦ by
      by_cases h : j = k <;> simp [h, sub_eq_zero, eq_comm]
  · by_cases hjk : j = k
    · subst hjk; simp [discreteLatticeNorm_zero]
    · simp only [Pi.single_apply, sub_eq_zero.not.mpr hjk, ↓reduceIte, norm_zero, one_mul]
      exact Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - k)]) _
  · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα.le)
    subst hα0; simp only [discreteFwdDiff_zero]
    by_cases hkk₀ : k = k₀
    · subst hkk₀; simp [discreteLatticeNorm_zero]
    · have hpos : 0 < discreteLatticeNorm (k - k₀) :=
        discreteLatticeNorm_pos_iff.mpr (sub_ne_zero.mpr hkk₀)
      have hjk : j ≠ k := fun h ↦ by subst h; linarith
      have hjk₀ : j ≠ k₀ := fun h ↦ by
        subst h; simp only [sub_self, discreteLatticeNorm_zero] at hdist; linarith
      simp only [Pi.single_apply, sub_eq_zero.not.mpr hjk, sub_eq_zero.not.mpr hjk₀,
        ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _))
        (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - k₀)]) _)
  · have hrepr := congrArg (fun f ↦ f j) (UnitAddTorus.mFourierBasis.repr.apply_symm_apply a)
    rw [UnitAddTorus.mFourierBasis_repr] at hrepr; simpa [one_mul] using hrepr.symm

example : IsDiscreteCZAdjointCancel 1
    (ContinuousLinearMap.id ℂ (lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)) 0 := by
  intro a _ hP β hβ
  have hβ0 : β = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ)
  subst hβ0; simpa using hP (fun _ ↦ 1) (const_mem_polySubmodule 1)

example : ∃ T0 : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2,
    ¬ IsDiscreteCZAdjointCancel 1 T0 0 := by
  let S0 : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 := lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 0 1
  let T0 : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ a 0 • S0
        map_add' := fun x y ↦ by ext j; simp [add_smul]
        map_smul' := fun c x ↦ by ext j; simp [smul_smul] } 1 fun a ↦ by
      change ‖a 0 • S0‖ ≤ 1 * ‖a‖
      rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, one_mul]
      exact lp.norm_apply_le_norm (by norm_num) a 0
  refine ⟨T0, fun h ↦ ?_⟩
  let e1 : Fin 1 → ℤ := fun _ ↦ 1
  let a : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then 1 else if k = e1 then -1 else 0
  have h01 : (0 : Fin 1 → ℤ) ≠ e1 := fun h0 ↦ by simpa [e1] using congrFun h0 0
  have ha : (Function.support a).Finite := ({0, e1} : Finset _).finite_toSet.subset fun k hk ↦ by
    by_contra hk2; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hk2; exact hk (by simp [a, hk2.1, hk2.2])
  have hP0 : ∀ P ∈ polySubmodule 1 0, ∑' k : Fin 1 → ℤ, P k * a k = 0 := fun P hP ↦ by
    obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def 0 P).mp hP)
    have hidx : polyIdxFinset 1 0 = {0} := by
      ext γ; rw [mem_polyIdxFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; simpa using h, fun h ↦ by simp [h]⟩
    simp_rw [hidx, Finset.sum_singleton, multiPow_zero_exp, mul_one]
    rw [tsum_eq_sum (s := ({0, e1} : Finset _)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [a, hk.1, hk.2],
      Finset.sum_pair h01]
    simp [a, h01.symm]
  have hm0 := h a ha hP0 0 (by simp)
  have hT0a : ∀ j, multiPow j 0 * T0 (finSuppToLp2 ha) j = if j = 0 then (1 : ℂ) else 0 :=
    fun j ↦ by
      change multiPow j 0 * (finSuppToLp2 ha 0 • S0) j = _
      rw [multiPow_zero_exp, one_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        finSuppToLp2_apply, lp.single_apply]
      by_cases hj : j = 0 <;> simp [a, hj]
  simp_rw [hT0a, tsum_ite_eq] at hm0; exact one_ne_zero hm0

end PaperLib.BozaCarroDiscreteHardy
