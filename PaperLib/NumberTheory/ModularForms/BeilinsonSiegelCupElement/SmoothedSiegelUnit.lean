/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order

import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence

/-!
# Smoothed Siegel Units and Cusp Vanishing Orders

This module descends invariant smoothed Siegel functions `smoothedSiegelFunction` to modular units
`smoothedSiegelUnit` on compactified modular curves `X_H`, constructs the horizontal and vertical
`GammaMN` units, and proves the explicit cusp vanishing-order formula
`order_ofCusp_smoothedSiegelUnit` in terms of `bernoulliFun 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.smoothedSiegelUnit`: canonical modular unit on `X_H`
  attached to an `H`-invariant smoothed Siegel function.

## Main results

* `PaperLib.NumberTheory.ModularForms.exists_meromorphicFunction_unit_smoothedSiegel`: modular-unit
  descent to compactified modular curves `X_H`.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelUnit_GammaMN_left`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelUnit_GammaMN_right`: horizontal and vertical
  modular units on `X(M, N)`.
* `PaperLib.NumberTheory.ModularForms.order_ofCusp_smoothedSiegelUnit`: explicit cusp vanishing
  orders in terms of `bernoulliFun 2`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti.RiemannSurface
open scoped MatrixGroups ModularForm Real Manifold Pointwise

namespace PaperLib.NumberTheory.ModularForms

/-! ### Descent to Modular Units and Cusp Orders -/

private theorem not_exists_intCast_vecMul_add_floor {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) (k : Fin 2 → ℤ) :
    ![Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0),
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1] ≠
      fun i ↦ (k i : ℝ) := by
  intro h
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  set v := r ᵥ* M
  have hv_int : v = fun i ↦ (↑(![k 0 + ⌊v 0⌋, k 1] i) : ℝ) := by
    ext i
    fin_cases i
    · have h0 := congrFun h 0
      dsimp at h0
      calc v 0 = Int.fract (v 0) + (⌊v 0⌋ : ℝ) := (Int.fract_add_floor (v 0)).symm
        _ = ((![k 0 + ⌊v 0⌋, k 1] 0 : ℤ) : ℝ) := by rw [h0]; simp
    · exact congrFun h 1
  let γ_inv := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have hM_mul : M * γ_inv.map (Int.castRingHom ℝ) = 1 := by
    have hmul : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * γ_inv) = 1 := by
      change ((γ * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1
      rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmap := congrArg (Matrix.map · (Int.castRingHom ℝ)) hmul
    rw [Matrix.map_mul (f := Int.castRingHom ℝ),
      Matrix.map_one _ (map_zero _) (map_one _)] at hmap
    exact hmap
  refine hr (fun j ↦ ∑ i, ![k 0 + ⌊v 0⌋, k 1] i * γ_inv i j) ?_
  calc r = r ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) := (Matrix.vecMul_one r).symm
    _ = r ᵥ* (M * γ_inv.map (Int.castRingHom ℝ)) := by rw [hM_mul]
    _ = v ᵥ* γ_inv.map (Int.castRingHom ℝ) := (Matrix.vecMul_vecMul r M _).symm
    _ = fun j ↦ ∑ i, (↑(![k 0 + ⌊v 0⌋, k 1] i) : ℝ) * ((γ_inv i j : ℤ) : ℝ) := by
      ext j
      rw [Matrix.vecMul_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hv_int]
    _ = fun j ↦ ((∑ i, ![k 0 + ⌊v 0⌋, k 1] i * γ_inv i j : ℤ) : ℝ) := by
      ext j; push_cast; rfl

private theorem tendsto_norm_smoothedSiegelFunction_div_rpow (c : ℤ) {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (γ : SL(2, ℤ)) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun τ : ℍ ↦
        ‖smoothedSiegelFunction c r ↑(γ • τ)‖ /
          ‖cexp (2 * π * I * (τ : ℂ))‖ ^
            ((1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
              bernoulliFun 2 (Int.fract
                ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
              bernoulliFun 2 (Int.fract
                (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))))
      atImInfty (𝓝 L) := by
  let M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let r' : Fin 2 → ℝ := ![Int.fract ((r ᵥ* M) 0), (r ᵥ* M) 1]
  let cr' : Fin 2 → ℝ := ![Int.fract (((c • r) ᵥ* M) 0), ((c • r) ᵥ* M) 1]
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε_norm : ‖ε‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (n := 12) (by norm_num)).mp
      (by rw [← norm_pow, hε12, norm_one])
  have hnorm (w : Fin 2 → ℝ) (w' : Fin 2 → ℝ) (hw' : w' = ![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1])
      (τ : ℍ) :
      ‖TauCeti.ModularForm.siegelFunction w ↑(γ • τ)‖ =
        ‖TauCeti.ModularForm.siegelFunction w' τ‖ := by
    have hshift : w ᵥ* M = w' + fun j ↦ ((![⌊(w ᵥ* M) 0⌋, 0] : Fin 2 → ℤ) j : ℝ) := by
      ext j; fin_cases j <;> simp [hw', Int.fract_add_floor]
    rw [hε w τ, norm_mul, hε_norm, one_mul, hshift,
      TauCeti.ModularForm.siegelFunction_add_intCast _ _ τ.im_pos, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, Complex.norm_exp]
    simp [Complex.I_re, Complex.I_im]
  have hlim_pos (w : Fin 2 → ℝ) (hw : ∀ s : Fin 2 → ℤ, w ≠ fun i ↦ (s i : ℝ)) :
      ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun τ : ℍ ↦
          ‖TauCeti.ModularForm.siegelFunction ![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1] τ‖ /
            ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (bernoulliFun 2 (Int.fract ((w ᵥ* M) 0)) / 2))
        atImInfty (𝓝 L) := by
    refine ⟨_, ?_, TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow
      (Int.fract_nonneg _) (Int.fract_lt_one _)⟩
    split_ifs with h0
    · refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      rw [eq_comm, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h1 : (w ᵥ* M) 1 = (k : ℝ) := by
        have him := congrArg (· / (2 * π * I)) hk
        have : (((w ᵥ* M) 1 : ℝ) : ℂ) = (k : ℂ) := by
          calc (((w ᵥ* M) 1 : ℝ) : ℂ)
              = (2 * ↑π * I * ↑((w ᵥ* M) 1)) / (2 * ↑π * I) := by
                  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
            _ = (↑k * (2 * ↑π * I)) / (2 * ↑π * I) := by
                  simpa [mul_comm, mul_assoc, mul_left_comm] using him
            _ = (k : ℂ) := by field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
        exact_mod_cast this
      exact not_exists_intCast_vecMul_add_floor hw γ ![0, k] <| by
        ext j; fin_cases j <;> dsimp
        · simpa [M] using h0
        · simpa [M] using h1
    · exact one_ne_zero
  obtain ⟨L1, hL1, ht1⟩ := hlim_pos r hr
  obtain ⟨L2, hL2, ht2⟩ := hlim_pos (c • r) hcr
  refine ⟨L1 ^ (c.natAbs ^ 2) / L2, div_ne_zero (pow_ne_zero _ hL1) hL2, ?_⟩
  have ht := (ht1.pow (c.natAbs ^ 2)).div ht2 hL2
  refine ht.congr fun τ ↦ ?_
  simp only [Pi.div_apply]
  let qnorm := ‖cexp (2 * π * I * (τ : ℂ))‖
  have hqpos : 0 < qnorm := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hn1 : ‖TauCeti.ModularForm.siegelFunction r ↑(γ • τ)‖ =
      ‖TauCeti.ModularForm.siegelFunction r' τ‖ := hnorm r r' rfl τ
  have hn2 : ‖TauCeti.ModularForm.siegelFunction (c • r) ↑(γ • τ)‖ =
      ‖TauCeti.ModularForm.siegelFunction cr' τ‖ := hnorm (c • r) cr' rfl τ
  rw [smoothedSiegelFunction_def, norm_div, norm_pow, hn1, hn2]
  have hpow1 : (qnorm ^ (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) ^ (c.natAbs ^ 2) =
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    congr 1; push_cast; ring
  have hpow2 : qnorm ^ ((1 / 2 : ℝ) * (((c.natAbs : ℝ) ^ 2) *
      bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) -
      bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)))) =
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) /
        qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2) := by
    rw [← Real.rpow_sub hqpos]
    congr 1; ring
  have hqden : qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hqpos _).ne'
  have hqnum : qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) ≠
      0 :=
    (Real.rpow_pos_of_pos hqpos _).ne'
  rw [div_pow, hpow1]
  change (‖TauCeti.ModularForm.siegelFunction r' ↑τ‖ ^ (c.natAbs ^ 2) /
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2))) /
      (‖TauCeti.ModularForm.siegelFunction cr' ↑τ‖ /
        qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2)) =
    (‖TauCeti.ModularForm.siegelFunction r' ↑τ‖ ^ (c.natAbs ^ 2) /
        ‖TauCeti.ModularForm.siegelFunction cr' ↑τ‖) /
      qnorm ^ ((1 / 2 : ℝ) * (((c.natAbs : ℝ) ^ 2) *
        bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) -
        bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0))))
  rw [hpow2]
  field_simp [hqden, hqnum]

/-- **Modular-unit descent of smoothed Siegel functions** onto `X_H`. -/
theorem exists_meromorphicFunction_unit_smoothedSiegel {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) :
    ∃ u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ,
      ∀ z : ℍ,
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
          (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
          ((smoothedSiegelFunction c r z : ℂ) : OnePoint ℂ) := by
  let f : ℍ → ℂ := fun τ ↦ smoothedSiegelFunction c r τ
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := mdifferentiable_smoothedSiegelFunction c hcr
  have hinvP : ∀ (g : (H.map sl2zToPSL2R)) (z : ℍ), f (g • z) = f z := by
    rintro ⟨p, γ, hγ, rfl⟩ z
    change f (sl2zToPSL2R γ • z) = f z
    rw [UpperHalfPlane.sl2zToPSL2R_smul]
    exact hinv γ hγ z
  have hgrowth : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
      ∃ (D : (H.map sl2zToPSL2R).CuspDatum) (k : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * π * k * z.im / D.width) := by
    intro C
    obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hDc, hDσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul (sl2zToPSL2R γ) ∞)
    obtain ⟨L, -, htend⟩ := tendsto_norm_smoothedSiegelFunction_div_rpow c hr hcr γ
    let α : ℝ := (1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
      bernoulliFun 2 (Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
      bernoulliFun 2 (Int.fract
        (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))
    let K : ℤ := ⌈-(D.width * α)⌉
    refine ⟨D, K, Subtype.ext (by simp [hDc]), .of_forall fun _ ↦ hdiff _,
      IsBigO.of_bound (|L| + 1) ?_⟩
    have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
      rw [hDσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    have htend' : Tendsto (fun τ : ℍ ↦
        ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ α) atImInfty (𝓝 L) := by
      simpa only [f, hsmul] using htend
    filter_upwards [htend'.eventually (Metric.ball_mem_nhds L zero_lt_one)] with τ hτ
    have h1 : ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ α ≤ |L| + 1 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hτ)).2, le_abs_self L]
    have hmul : ‖f (D.scaling⁻¹ • τ)‖ ≤ (|L| + 1) * ‖cexp (2 * π * I * (τ : ℂ))‖ ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _)).mp h1
    have hexp_le : ‖cexp (2 * π * I * (τ : ℂ))‖ ^ α ≤
        Real.exp (2 * π * (K : ℝ) * τ.im / D.width) := by
      rw [TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul, Real.exp_le_exp]
      have hdiv : -α ≤ (K : ℝ) / D.width :=
        (le_div_iff₀ D.width_pos).mpr (by linarith [Int.le_ceil (-(D.width * α))])
      have hmul_im := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 2 * π * τ.im)
      simp only [coe_im]; ring_nf at hmul_im ⊢; linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  obtain ⟨F, hFmero, hFpull⟩ := TauCeti.Fuchsian.exists_meromorphicAt_comp_ofQuotient hinvP
    (fun z ↦ TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
      (.of_forall fun y ↦ hdiff y))
    hgrowth
  let G : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    MeromorphicFunction.ofMeromorphic hFmero
  have hFcont (z : ℍ) :
      ContinuousAt F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) := by
    rw [continuousAt_def]
    intro s hs
    obtain ⟨U, hUs, hUopen, hFU⟩ := mem_nhds_iff.mp hs
    let A : Set (MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) :=
      (F ∘ Subgroup.CompactifiedQuotient.ofQuotient) ⁻¹' U
    have hAopen : IsOpen A := by
      rw [isOpen_coinduced]
      change IsOpen ((Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)) ⁻¹' A)
      have hpre : (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)) ⁻¹' A =
          f ⁻¹' U := by
        ext w
        have hFw : F (Subgroup.CompactifiedQuotient.ofQuotient
            (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) w)) = f w :=
          congrFun hFpull w
        simp only [Set.mem_preimage, Function.comp_apply, A, hFw]
      rw [hpre]
      exact hUopen.preimage hdiff.continuous
    refine mem_nhds_iff.mpr ⟨Subgroup.CompactifiedQuotient.ofQuotient '' A, ?_,
      Subgroup.CompactifiedQuotient.isOpenMap_ofQuotient _ hAopen, ⟨Quotient.mk _ z, hFU, rfl⟩⟩
    rintro y ⟨p, hp, rfl⟩
    exact hUs hp
  have hGpull (z : ℍ) :
      G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
        ((f z : ℂ) : OnePoint ℂ) := by
    rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hFmero (hFcont z)]
    have hFz : F (Subgroup.CompactifiedQuotient.ofQuotient
        (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) z)) = f z :=
      congrFun hFpull z
    exact congrArg (fun x : ℂ ↦ (x : OnePoint ℂ)) hFz
  have hG0 : G ≠ 0 := by
    intro h0
    have hval := hGpull ⟨Complex.I, by simp⟩
    rw [h0] at hval
    have hne : f ⟨Complex.I, by simp⟩ ≠ 0 :=
      smoothedSiegelFunction_ne_zero hr hcr (by simp)
    exact hne (OnePoint.coe_injective (by simpa using hval.symm))
  exact ⟨Units.mk0 G hG0, hGpull⟩

/-- Canonical modular unit in `(MeromorphicFunction X_H)ˣ` attached to an `H`-invariant smoothed
Siegel function `{}_c g_r`. -/
def smoothedSiegelUnit {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) :
    (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
  (exists_meromorphicFunction_unit_smoothedSiegel hr hcr hinv).choose

/-- Interior evaluation of `smoothedSiegelUnit` at points `ofQuotient ⟦z⟧` (`z : ℍ`). -/
theorem coe_smoothedSiegelUnit {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) (z : ℍ) :
    (smoothedSiegelUnit hr hcr hinv :
        MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
      ((smoothedSiegelFunction c r z : ℂ) : OnePoint ℂ) :=
  (exists_meromorphicFunction_unit_smoothedSiegel hr hcr hinv).choose_spec z

/-- `finitePart` evaluation of `smoothedSiegelUnit` at interior points `ofQuotient ⟦z⟧`. -/
@[simp]
theorem finitePart_smoothedSiegelUnit {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {c : ℤ}
    {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) (z : ℍ) :
    (smoothedSiegelUnit hr hcr hinv :
        MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
      smoothedSiegelFunction c r z :=
  MeromorphicFunction.finitePart_of_eq_coe (coe_smoothedSiegelUnit hr hcr hinv z)

/-- Existence of the horizontal modular unit `{}_c g_{(a₀/M, 0)}` on `X(M, N)` when `M ∤ a₀` and
`M ∤ c * a₀`. -/
theorem smoothedSiegelUnit_GammaMN_left {M N : ℕ} [NeZero M] [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ)
    (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) :
    ∃ u : (MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ,
      ∀ z : ℍ,
        (u : MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
          (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
          ((smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] z : ℂ) : OnePoint ℂ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine exists_meromorphicFunction_unit_smoothedSiegel (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    fun γ hγ τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_left hc6 a₀ hca hγ τ
  · have h0 := congrFun hs 0
    have hdiv : (M : ℤ) ∣ a₀ := ⟨s 0, by
      exact_mod_cast (by simpa [div_eq_iff hM0] using h0 : (a₀ : ℝ) = (s 0 : ℝ) * M) |>.trans
        (mul_comm _ _)⟩
    exact ha hdiv
  · have h0 := congrFun hs 0
    have hdiv : (M : ℤ) ∣ c * a₀ := ⟨s 0, by
      have h0' : ((c * a₀ : ℤ) : ℝ) / M = (s 0 : ℝ) := by
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h0
      exact_mod_cast (by simpa [div_eq_iff hM0] using h0' :
        ((c * a₀ : ℤ) : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)⟩
    exact hca hdiv

/-- Existence of the vertical modular unit `{}_c g_{(0, a₁/N)}` on `X(M, N)` when `N ∤ a₁` and
`N ∤ c * a₁`. -/
theorem smoothedSiegelUnit_GammaMN_right {M N : ℕ} [NeZero M] [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₁ : ℤ)
    (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) :
    ∃ u : (MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ,
      ∀ z : ℍ,
        (u : MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
          (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) =
          ((smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] z : ℂ) : OnePoint ℂ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine exists_meromorphicFunction_unit_smoothedSiegel (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    fun γ hγ τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_right hc6 a₁ hca hγ τ
  · have h1 := congrFun hs 1
    have hdiv : (N : ℤ) ∣ a₁ := ⟨s 1, by
      exact_mod_cast (by simpa [div_eq_iff hN0] using h1 : (a₁ : ℝ) = (s 1 : ℝ) * N) |>.trans
        (mul_comm _ _)⟩
    exact ha hdiv
  · have h1 := congrFun hs 1
    have hdiv : (N : ℤ) ∣ c * a₁ := ⟨s 1, by
      have h1' : ((c * a₁ : ℤ) : ℝ) / N = (s 1 : ℝ) := by
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h1
      exact_mod_cast (by simpa [div_eq_iff hN0] using h1' :
        ((c * a₁ : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)⟩
    exact hca hdiv

/-- **Cusp vanishing-order formula** for smoothed Siegel units at any cusp datum `D` with
scaling `(sl2zToPSL2R γ)⁻¹`. -/
theorem order_ofCusp_smoothedSiegelUnit {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ)
    (γ : SL(2, ℤ)) (D : (H.map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    ∃ k : ℤ,
      MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
        (smoothedSiegelUnit hr hcr hinv :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) = (k : WithTop ℤ) ∧
      (k : ℝ) = (D.width / 2) * ((c.natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (Int.fract
          ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
        bernoulliFun 2 (Int.fract
          (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) := by
  let G : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    smoothedSiegelUnit hr hcr hinv
  have hG : G ≠ 0 := Units.ne_zero _
  let α : ℝ := (1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
    bernoulliFun 2 (Int.fract
      ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
    bernoulliFun 2 (Int.fract
      (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))
  obtain ⟨L, hL, htend⟩ := tendsto_norm_smoothedSiegelFunction_div_rpow c hr hcr γ
  have hsmul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
    rw [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have htend' : Tendsto (fun τ : ℍ ↦
      ‖smoothedSiegelFunction c r ↑(D.scaling⁻¹ • τ)‖ /
        ‖cexp (2 * π * I * (τ : ℂ))‖ ^ α) atImInfty (𝓝 L) := by
    simpa only [hsmul] using htend
  let fG : ℍ → ℂ :=
    fun z ↦ G.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z))
  have hfG_eq (z : ℍ) : fG z = smoothedSiegelFunction c r ↑z :=
    finitePart_smoothedSiegelUnit hr hcr hinv z
  have hinv_fG : ∀ (g : MulAction.stabilizer (H.map sl2zToPSL2R) D.cusp) (z : ℍ),
      fG (g • z) = fG z := fun g z ↦ by
    dsimp [fG]
    have hq : (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) (g • z)) =
        Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) z :=
      Quotient.sound ⟨g.1, rfl⟩
    rw [hq]
  have hF_fin (z : ℍ) : G.finitePart (Subgroup.CompactifiedQuotient.ofQuotient ⟦z⟧) = fG z := rfl
  have hord_cusp : MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) G =
      _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D fG) 0 := by
    rw [MeromorphicFunction.order_apply]
    exact Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D hF_fin
  have hmero_ext : _root_.MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D fG) 0 := by
    rw [← Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D hF_fin]
    exact G.meromorphicAt_finitePart _
  have hord_ne_top :
      _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D fG) 0 ≠ ⊤ := by
    rw [← hord_cusp, ← Subgroup.CompactifiedQuotient.orderTop_laurentQExpansion D G]
    intro htop
    have hl0 : Subgroup.CompactifiedQuotient.laurentQExpansion D G = 0 :=
      HahnSeries.orderTop_eq_top.mp htop
    exact hG (Subgroup.CompactifiedQuotient.laurentQExpansion_injective D
      (by simpa only [map_zero] using hl0))
  obtain ⟨g, hg_an, hg0, hfg⟩ := (meromorphicOrderAt_ne_top_iff hmero_ext).mp hord_ne_top
  set k : ℤ :=
    (_root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D fG) 0).untop₀
  have hord_k : _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D fG) 0 =
      (k : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top hord_ne_top).symm
  refine ⟨k, hord_cusp.trans hord_k, ?_⟩
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := Filter.tendsto_comap
  have hq_tend : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam D.width (τ : ℂ))
      atImInfty (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hneg : (-2 * π / D.width) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) D.width_pos
    have hexp_bot : Tendsto (fun τ : ℍ ↦ (-2 * π / D.width) * τ.im) atImInfty atBot :=
      him.const_mul_atTop_of_neg hneg
    refine (Real.tendsto_exp_atBot.comp hexp_bot).congr fun τ ↦ ?_
    dsimp only [Function.comp_apply]
    unfold Function.Periodic.qParam
    rw [mul_div_assoc (2 * ↑π * I), TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul,
      Complex.div_ofReal_im]
    exact congrArg Real.exp (by change (-2 * π / D.width) * (τ : ℂ).im =
      -(2 * π * ((τ : ℂ).im / D.width)); ring)
  have hfg_tau : ∀ᶠ τ : ℍ in atImInfty,
      smoothedSiegelFunction c r ↑(D.scaling⁻¹ • τ) =
        Function.Periodic.qParam D.width (τ : ℂ) ^ k *
          g (Function.Periodic.qParam D.width (τ : ℂ)) := by
    filter_upwards [hq_tend.eventually hfg] with τ hτ
    have hcoord := TauCeti.Subgroup.CuspDatum.cuspExtension_coordinate D fG hinv_fG
      (D.scaling⁻¹ • τ)
    rw [TauCeti.Subgroup.CuspDatum.coordinate_inv_smul] at hcoord
    rw [← hfG_eq (D.scaling⁻¹ • τ), ← hcoord]
    simpa [sub_zero, smul_eq_mul] using hτ
  have hg_lim : Tendsto (fun τ : ℍ ↦ ‖g (Function.Periodic.qParam D.width (τ : ℂ))‖)
      atImInfty (𝓝 ‖g 0‖) :=
    ((hg_an.continuousAt.norm).tendsto).comp (hq_tend.mono_right nhdsWithin_le_nhds)
  have hg_ne : ∀ᶠ τ : ℍ in atImInfty, ‖g (Function.Periodic.qParam D.width (τ : ℂ))‖ ≠ 0 := by
    filter_upwards [hg_lim.eventually (isOpen_ne.mem_nhds (norm_ne_zero_iff.mpr hg0))] with τ hτ
    exact hτ
  let e : ℝ := (k : ℝ) / D.width - α
  have he_lim : Tendsto (fun τ : ℍ ↦ ‖cexp (2 * π * I * (τ : ℂ))‖ ^ e)
      atImInfty (𝓝 (L / ‖g 0‖)) := by
    have hdiv := (htend'.congr' (by
      filter_upwards [hfg_tau] with τ hτ
      have hqnorm : ‖Function.Periodic.qParam D.width (τ : ℂ)‖ =
          ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (1 / D.width) := by
        unfold Function.Periodic.qParam
        rw [mul_div_assoc (2 * ↑π * I), TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul,
          Complex.div_ofReal_im, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul]
        exact congrArg Real.exp (by ring)
      have hqpos : 0 < ‖cexp (2 * π * I * (τ : ℂ))‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      rw [hτ, norm_mul, norm_zpow, hqnorm, ← Real.rpow_intCast, ← Real.rpow_mul hqpos.le,
        one_div_mul_eq_div, mul_div_right_comm, ← Real.rpow_sub hqpos])).div hg_lim
      (norm_ne_zero_iff.mpr hg0)
    refine hdiv.congr' ?_
    filter_upwards [hg_ne] with τ hτ
    simp only [Pi.div_apply]
    rw [mul_div_cancel_right₀ _ hτ]
  have he0 : e = 0 := by
    by_contra he_ne
    rcases lt_or_gt_of_ne he_ne with he_lt | he_gt
    · have hexp_top : Tendsto (fun τ : ℍ ↦ ‖cexp (2 * π * I * (τ : ℂ))‖ ^ e)
          atImInfty atTop := by
        have hpos : 0 < -2 * π * e := by nlinarith [Real.pi_pos, he_lt]
        have hexp : Tendsto (fun τ : ℍ ↦ (-2 * π * e) * τ.im) atImInfty atTop :=
          him.const_mul_atTop hpos
        refine (Real.tendsto_exp_atTop.comp hexp).congr fun τ ↦ ?_
        rw [TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul]
        exact congrArg Real.exp (by change (-2 * π * e) * (τ : ℂ).im =
          -(2 * π * (τ : ℂ).im) * e; ring)
      exact not_tendsto_atTop_of_tendsto_nhds he_lim hexp_top
    · have hexp_bot : Tendsto (fun τ : ℍ ↦ ‖cexp (2 * π * I * (τ : ℂ))‖ ^ e)
          atImInfty (𝓝 0) := by
        have hneg : -2 * π * e < 0 := by nlinarith [Real.pi_pos, he_gt]
        have hexp : Tendsto (fun τ : ℍ ↦ (-2 * π * e) * τ.im) atImInfty atBot :=
          him.const_mul_atTop_of_neg hneg
        refine (Real.tendsto_exp_atBot.comp hexp).congr fun τ ↦ ?_
        rw [TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul]
        exact congrArg Real.exp (by change (-2 * π * e) * (τ : ℂ).im =
          -(2 * π * (τ : ℂ).im) * e; ring)
      exact div_ne_zero hL (norm_ne_zero_iff.mpr hg0) (tendsto_nhds_unique he_lim hexp_bot)
  have hk_eq : (k : ℝ) = D.width * α := by
    have hdiv : (k : ℝ) / D.width = α := sub_eq_zero.mp he0
    rw [div_eq_iff D.width_pos.ne'] at hdiv
    exact hdiv.trans (mul_comm _ _)
  rw [hk_eq]
  dsimp only [α]
  ring

end PaperLib.NumberTheory.ModularForms
