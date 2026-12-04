/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ElementaryLCA.WeylCCR
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemModel

import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Continuous Embedding and Density of Configuration Schwartz Space in $L^2(M)$

This module constructs the canonical continuous linear embedding
`toLpCLM p q c : ConfigSchwartz p q c →L[ℂ] ConfigL2 p q c` from the Schwartz–Bruhat space
$\mathscr{S}(M)$ on $M = \mathbb{R}^p \times \mathbb{Z}^q \times F_c$ into the Hilbert space
$L^2(M, \mu_M)$, proves its injectivity and dense range, and establishes its intertwining and
formal-adjoint relations with translation, modulation, and Weyl displacement operators.

## Main declarations

- `ElementaryLCA.ConfigSchwartz.memLp`, `ElementaryLCA.toLpCLM`, `ElementaryLCA.toLpCLM_apply`,
  `ElementaryLCA.toLpCLM_coe_ae`, `ElementaryLCA.toLpCLM_injective`: $L^2$-membership and
  continuous injective embedding of $\mathscr{S}(M)$ into $L^2(M)$.
- `ElementaryLCA.ofEuclideanSchwartz`, `ElementaryLCA.ofEuclideanSchwartz_apply`,
  `ElementaryLCA.denseRange_toLpCLM`: fiberwise Euclidean Schwartz embeddings and density of
  $\mathscr{S}(M)$ in $L^2(M)$.
- `ElementaryLCA.toLpCLM_configShiftCLM`, `ElementaryLCA.toLpCLM_configModulateCLM`,
  `ElementaryLCA.toLpCLM_weylDispCLM`, `ElementaryLCA.toLpCLM_weylDispAdjCLM`: intertwining of
  shift, modulation, Weyl displacement, and formal adjoint operators with their unitary $L^2(M)$
  counterparts.
- `ElementaryLCA.inner_toLpCLM_eq_integral`, `ElementaryLCA.inner_toLpCLM_weylDispCLM`,
  `ElementaryLCA.inner_toLpCLM_weylDispAdjCLM`: $L^2$ inner-product and formal-adjoint identities.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Real SchwartzMap

namespace ElementaryLCA

/-! ### $L^2$ membership and continuous injective embedding of $\mathscr{S}(M)$ -/

section Embedding

private lemma decayWeight_integrable (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Integrable (fun r : ConfigGroup p q c ↦
      ((1 + ‖r.1‖) ^ (-(p + 1 : ℝ))) *
        ((1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1))⁻¹) (configHaarMeasure p q c) := by
  have hRn : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (1 + ‖x‖) ^ (-(p + 1 : ℝ))) volume :=
    integrable_one_add_norm (r := (p + 1 : ℝ)) (by simp)
  have hT0 : Integrable (fun _ : UnitAddTorus (Fin 0) ↦ (1 : ℝ)) volume := integrable_const 1
  have hZq : Integrable (fun z : Fin q → ℤ ↦ ((1 + ∑ i : Fin q, |(z i : ℝ)|) ^ (q + 1))⁻¹)
      Measure.count :=
    integrable_count_iff.2
      ((SchwartzBruhat.summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self q)).norm)
  have hF : Integrable (fun _ : FiniteCyclicProd c ↦ (1 : ℝ)) Measure.count :=
    integrable_count_iff.2 Summable.of_finite
  have hprod : Integrable (fun r : ConfigGroup p q c ↦
      ((1 + ‖r.1‖) ^ (-(p + 1 : ℝ))) *
        ((1 : ℝ) * (((1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1))⁻¹ * (1 : ℝ))))
      (configHaarMeasure p q c) := by
    rw [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def]
    exact hRn.mul_prod (hT0.mul_prod (hZq.mul_prod hF))
  simpa only [one_mul, mul_one] using hprod

private lemma norm_le_seminorm_mul_decayWeight {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (φ : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    ‖φ r‖ ≤ φ.cSeminorm (p + q + 2) 0 *
      (((1 + ‖r.1‖) ^ (-(p + 1 : ℝ))) *
        ((1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1))⁻¹) := by
  have hle := φ.norm_apply_le_seminorm (p + q + 2) r
  have hsum0 : 0 ≤ ∑ i : Fin q, |(r.2.2.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx_le : 1 + ‖r.1‖ ≤ SchwartzBruhat.elemWeight r.1 r.2.2.1 := by
    rw [SchwartzBruhat.elemWeight_def]
    linarith
  have hz_le : 1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)| ≤ SchwartzBruhat.elemWeight r.1 r.2.2.1 := by
    rw [SchwartzBruhat.elemWeight_def]
    linarith [norm_nonneg r.1]
  have hw0 : 0 ≤ SchwartzBruhat.elemWeight r.1 r.2.2.1 :=
    SchwartzBruhat.elemWeight_nonneg r.1 r.2.2.1
  have h1 : (1 + ‖r.1‖) ^ (p + 1) ≤ SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (p + 1) :=
    pow_le_pow_left₀ (by linarith [norm_nonneg r.1]) hx_le _
  have h2 : (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1) ≤
      SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (q + 1) :=
    pow_le_pow_left₀ (by linarith) hz_le _
  have hpow : (1 + ‖r.1‖) ^ (p + 1) * (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1) ≤
      SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (p + q + 2) := by
    calc (1 + ‖r.1‖) ^ (p + 1) * (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1)
        ≤ SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (p + 1) *
            SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (q + 1) :=
          mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg hw0 _)
      _ = SchwartzBruhat.elemWeight r.1 r.2.2.1 ^ (p + q + 2) := by
          rw [← pow_add]; congr 1; omega
  have hmul : (1 + ‖r.1‖) ^ (p + 1) * (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1) * ‖φ r‖ ≤
      φ.cSeminorm (p + q + 2) 0 :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hle
  have hpos1 : 0 < (1 + ‖r.1‖) ^ (p + 1) := pow_pos (by linarith [norm_nonneg r.1]) _
  have hpos2 : 0 < (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1) := pow_pos (by linarith) _
  have hrpow : (1 + ‖r.1‖) ^ (-(p + 1 : ℝ)) = ((1 + ‖r.1‖) ^ (p + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith [norm_nonneg r.1]), ← Real.rpow_natCast]; norm_cast
  rw [hrpow, show φ.cSeminorm (p + q + 2) 0 *
        (((1 + ‖r.1‖) ^ (p + 1))⁻¹ * ((1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1))⁻¹) =
      φ.cSeminorm (p + q + 2) 0 / ((1 + ‖r.1‖) ^ (p + 1) *
        (1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1)) by field_simp]
  rw [le_div_iff₀ (mul_pos hpos1 hpos2), mul_comm]
  exact hmul

/-- Every configuration Schwartz function is square-integrable against `configHaarMeasure p q c`. -/
theorem ConfigSchwartz.memLp {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (φ : ConfigSchwartz p q c) :
    MemLp (φ : ConfigGroup p q c → ℂ) 2 (configHaarMeasure p q c) := by
  have hmeas : AEStronglyMeasurable (φ : ConfigGroup p q c → ℂ) (configHaarMeasure p q c) :=
    φ.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint : Integrable (fun r : ConfigGroup p q c ↦ φ r) (configHaarMeasure p q c) := by
    rw [configHaarMeasure_def]
    exact φ.integrable
  refine (hint.norm.const_mul (φ.cSeminorm 0 0)).mono' (hmeas.norm.pow 2) (.of_forall fun r ↦ ?_)
  have h0 : ‖φ r‖ ≤ φ.cSeminorm 0 0 := by
    simpa using φ.norm_apply_le_seminorm 0 r
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)

/-- Canonical continuous `ℂ`-linear embedding of `ConfigSchwartz p q c` into `ConfigL2 p q c`. -/
def toLpCLM (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    ConfigSchwartz p q c →L[ℂ] ConfigL2 p q c :=
  let toLM : ConfigSchwartz p q c →ₗ[ℂ] ConfigL2 p q c :=
    { toFun := fun φ ↦ (ConfigSchwartz.memLp φ).toLp φ
      map_add' := fun φ ψ ↦ by
        apply Lp.ext
        filter_upwards [(ConfigSchwartz.memLp (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((ConfigSchwartz.memLp φ).toLp φ) ((ConfigSchwartz.memLp ψ).toLp ψ),
          (ConfigSchwartz.memLp φ).coeFn_toLp, (ConfigSchwartz.memLp ψ).coeFn_toLp]
          with r hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        rfl
      map_smul' := fun a φ ↦ by
        apply Lp.ext
        filter_upwards [(ConfigSchwartz.memLp (a • φ)).coeFn_toLp,
          Lp.coeFn_smul a ((ConfigSchwartz.memLp φ).toLp φ),
          (ConfigSchwartz.memLp φ).coeFn_toLp] with r haf hsm hf
        rw [haf, RingHom.id_apply, hsm, Pi.smul_apply, hf]
        rfl }
  let w : ConfigGroup p q c → ℝ := fun r ↦
    ((1 + ‖r.1‖) ^ (-(p + 1 : ℝ))) * ((1 + ∑ i : Fin q, |(r.2.2.1 i : ℝ)|) ^ (q + 1))⁻¹
  let I : ℝ := ∫ r, w r ∂configHaarMeasure p q c
  have hw_int : Integrable w (configHaarMeasure p q c) := decayWeight_integrable p q c
  have hw_nonneg : ∀ r, 0 ≤ w r := fun r ↦ by
    dsimp only [w]
    have h1 : 0 ≤ (1 + ‖r.1‖) ^ (-(p + 1 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg r.1]) _
    have h2 : 0 ≤ ∑ i : Fin q, |(r.2.2.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact mul_nonneg h1 (inv_nonneg.2 (pow_nonneg (by linarith) _))
  have hI_nonneg : 0 ≤ I := integral_nonneg hw_nonneg
  let C : ℝ≥0 := ⟨Real.sqrt I, Real.sqrt_nonneg I⟩
  let s : Finset (ℕ × ℕ) := {(0, 0), (p + q + 2, 0)}
  { toLM with
    cont := WithSeminorms.continuous_of_isBounded
      (SchwartzBruhat.elemSchwartz_withSeminorms (n := p) (m := 0) (r := q)
        (F := FiniteCyclicProd c))
      (norm_withSeminorms ℂ (ConfigL2 p q c)) toLM fun _ ↦ by
        refine ⟨s, C, fun φ ↦ ?_⟩
        change ‖toLM φ‖ ≤ (C : ℝ) * (s.sup (SchwartzBruhat.elemSchwartzSeminorm p 0 q
          (FiniteCyclicProd c))) φ
        set S : ℝ := (s.sup (SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c))) φ
        have hS0 : φ.cSeminorm 0 0 ≤ S := by
          have hmem : (0, 0) ∈ s := by simp [s]
          simpa [SchwartzBruhat.elemSchwartzSeminorm_apply] using
            Finset.le_sup (f := SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c))
              hmem φ
        have hS1 : φ.cSeminorm (p + q + 2) 0 ≤ S := by
          have hmem : (p + q + 2, 0) ∈ s := by simp [s]
          simpa [SchwartzBruhat.elemSchwartzSeminorm_apply] using
            Finset.le_sup (f := SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c))
              hmem φ
        have hS_nonneg : 0 ≤ S := le_trans (apply_nonneg _ _) hS0
        have hpt : ∀ r, ‖φ r‖ ^ 2 ≤ S ^ 2 * w r := fun r ↦ by
          have h0 : ‖φ r‖ ≤ S := (by simpa using φ.norm_apply_le_seminorm 0 r : ‖φ r‖ ≤
            φ.cSeminorm 0 0).trans hS0
          have h1 : ‖φ r‖ ≤ S * w r :=
            (norm_le_seminorm_mul_decayWeight φ r).trans
              (mul_le_mul_of_nonneg_right hS1 (hw_nonneg r))
          calc ‖φ r‖ ^ 2 = ‖φ r‖ * ‖φ r‖ := sq _
            _ ≤ S * (S * w r) := mul_le_mul h0 h1 (norm_nonneg _) hS_nonneg
            _ = S ^ 2 * w r := by ring
        have hsq_int : Integrable (fun r ↦ ‖φ r‖ ^ 2) (configHaarMeasure p q c) :=
          (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).1
            (ConfigSchwartz.memLp φ)
        have hnorm_sq : ‖toLM φ‖ ^ 2 = ∫ r, ‖φ r‖ ^ 2 ∂configHaarMeasure p q c := by
          have hre := norm_sq_eq_re_inner (𝕜 := ℂ) (toLM φ)
          have hin : ⟪toLM φ, toLM φ⟫_ℂ =
              ((∫ r, ‖φ r‖ ^ 2 ∂configHaarMeasure p q c : ℝ) : ℂ) := by
            rw [L2.inner_def, ← integral_complex_ofReal]
            refine integral_congr_ae ?_
            filter_upwards [(ConfigSchwartz.memLp φ).coeFn_toLp] with r hr
            have hr' : (toLM φ) r = φ r := hr
            change inner ℂ ((toLM φ) r) ((toLM φ) r) = ((‖φ r‖ ^ 2 : ℝ) : ℂ)
            rw [hr', inner_self_eq_norm_sq_to_K]
            norm_cast
          rw [hre, hin]
          simp
        have hint_le : ‖toLM φ‖ ^ 2 ≤ S ^ 2 * I := by
          rw [hnorm_sq, show S ^ 2 * I = ∫ r, S ^ 2 * w r ∂configHaarMeasure p q c by
            rw [integral_const_mul]]
          exact integral_mono hsq_int (hw_int.const_mul (S ^ 2)) hpt
        calc ‖toLM φ‖ = Real.sqrt (‖toLM φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (S ^ 2 * I) := Real.sqrt_le_sqrt hint_le
          _ = Real.sqrt I * S := by
              rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS_nonneg, mul_comm] }

/-- Definitional evaluation of `toLpCLM p q c φ`. -/
theorem toLpCLM_apply (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (φ : ConfigSchwartz p q c) :
    toLpCLM p q c φ = (ConfigSchwartz.memLp φ).toLp φ := by rfl

/-- Almost-everywhere representative of `toLpCLM p q c φ` is `φ` itself. -/
theorem toLpCLM_coe_ae {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (φ : ConfigSchwartz p q c) :
    (toLpCLM p q c φ : ConfigGroup p q c → ℂ) =ᵐ[configHaarMeasure p q c] φ :=
  (ConfigSchwartz.memLp φ).coeFn_toLp

/-- The embedding `toLpCLM p q c : ConfigSchwartz p q c →L[ℂ] ConfigL2 p q c` is injective. -/
theorem toLpCLM_injective {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Function.Injective (toLpCLM p q c) := by
  intro φ ψ h
  have hae : (φ : ConfigGroup p q c → ℂ) =ᵐ[configHaarMeasure p q c] ψ := by
    have hcoe : (toLpCLM p q c φ : ConfigGroup p q c → ℂ) =ᵐ[configHaarMeasure p q c]
        (toLpCLM p q c ψ : ConfigGroup p q c → ℂ) := by
      rw [h]
    exact (toLpCLM_coe_ae φ).symm.trans (hcoe.trans (toLpCLM_coe_ae ψ))
  have hfun : (φ : ConfigGroup p q c → ℂ) = ψ :=
    (Continuous.ae_eq_iff_eq (configHaarMeasure p q c) φ.continuous ψ.continuous).mp hae
  exact DFunLike.coe_injective hfun

end Embedding

/-! ### Fiberwise Euclidean Schwartz embeddings and density in $L^2(M)$ -/

section Density

private lemma iteratedFDeriv_zero_const_contPart {p m : ℕ} (q0 : SchwartzBruhat.ContPart p 0) :
    iteratedFDeriv ℝ m (fun _ : SchwartzBruhat.ContPart p 0 ↦ (0 : ℂ)) q0 = 0 := by
  cases m with
  | zero => ext; simp
  | succ m' =>
    have h := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := SchwartzBruhat.ContPart p 0)
      (Nat.succ_ne_zero m') (0 : ℂ)
    exact congrFun h q0

/-- Embed a Euclidean Schwartz function `ψ` on $\mathbb{R}^p$ into `ConfigSchwartz p q c`
supported on the single discrete fiber `(z, a) ∈ ℤ^q × F_c`. -/
def ofEuclideanSchwartz {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : Fin q → ℤ) (a : FiniteCyclicProd c)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin p), ℂ)) : ConfigSchwartz p q c where
  toFun r := if r.2.2.1 = z ∧ r.2.2.2 = a then ψ r.1 else 0
  smooth' z' a' := by
    by_cases h : z' = z ∧ a' = a
    · have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          if (SchwartzBruhat.toContElem q0 z' a').2.2.1 = z ∧
              (SchwartzBruhat.toContElem q0 z' a').2.2.2 = a then
            ψ (SchwartzBruhat.toContElem q0 z' a').1 else 0) =
          fun q0 : SchwartzBruhat.ContPart p 0 ↦ ψ q0.1 := by
        funext q0
        simp [SchwartzBruhat.toContElem_def, h.1, h.2]
      rw [heq]
      exact (ψ.smooth ⊤).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p))
        (EuclideanSpace ℝ (Fin 0))).contDiff
    · have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          if (SchwartzBruhat.toContElem q0 z' a').2.2.1 = z ∧
              (SchwartzBruhat.toContElem q0 z' a').2.2.2 = a then
            ψ (SchwartzBruhat.toContElem q0 z' a').1 else 0) =
          fun _ ↦ 0 := by
        funext q0
        simp [SchwartzBruhat.toContElem_def, h]
      rw [heq]
      exact contDiff_const
  decay' k0 p0 := by
    let M : ℝ := 1 + ∑ i : Fin q, |(z i : ℝ)|
    have hM0 : 0 ≤ M := by
      dsimp only [M]
      have hsum : 0 ≤ ∑ i : Fin q, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let C : ℝ := M ^ k0 *
      (2 ^ k0 * (Finset.Iic (k0, p0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ)
    have hC0 : 0 ≤ C := by
      refine mul_nonneg (pow_nonneg hM0 _) (mul_nonneg (by positivity) ?_)
      exact apply_nonneg _ _
    refine ⟨C, fun x θ z' a' ↦ ?_⟩
    by_cases h : z' = z ∧ a' = a
    · have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          if (SchwartzBruhat.toContElem q0 z' a').2.2.1 = z ∧
              (SchwartzBruhat.toContElem q0 z' a').2.2.2 = a then
            ψ (SchwartzBruhat.toContElem q0 z' a').1 else 0) =
          (ψ ∘ Prod.fst) := by
        funext q0
        simp [SchwartzBruhat.toContElem_def, h.1, h.2]
      rw [heq]
      have hderiv : ‖iteratedFDeriv ℝ p0 (ψ ∘ Prod.fst) (x, θ)‖ ≤
          ‖iteratedFDeriv ℝ p0 ψ x‖ :=
        TauCeti.norm_iteratedFDeriv_comp_fst_le (x, θ)
      have hweight : SchwartzBruhat.elemWeight x z' ≤ M * (1 + ‖x‖) := by
        rw [SchwartzBruhat.elemWeight_def, h.1]
        dsimp only [M]
        have hsum : 0 ≤ ∑ i : Fin q, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [norm_nonneg x]
      have hwpow : SchwartzBruhat.elemWeight x z' ^ k0 ≤ M ^ k0 * (1 + ‖x‖) ^ k0 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (SchwartzBruhat.elemWeight_nonneg _ _) hweight k0
      have hψ := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k0, p0))
        (le_refl k0) (le_refl p0) ψ x
      calc SchwartzBruhat.elemWeight x z' ^ k0 * ‖iteratedFDeriv ℝ p0 (ψ ∘ Prod.fst) (x, θ)‖
          ≤ (M ^ k0 * (1 + ‖x‖) ^ k0) * ‖iteratedFDeriv ℝ p0 ψ x‖ :=
            mul_le_mul hwpow hderiv (norm_nonneg _) (mul_nonneg (pow_nonneg hM0 _)
              (pow_nonneg (by linarith [norm_nonneg x]) _))
        _ = M ^ k0 * ((1 + ‖x‖) ^ k0 * ‖iteratedFDeriv ℝ p0 ψ x‖) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_left hψ (pow_nonneg hM0 _)
    · have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          if (SchwartzBruhat.toContElem q0 z' a').2.2.1 = z ∧
              (SchwartzBruhat.toContElem q0 z' a').2.2.2 = a then
            ψ (SchwartzBruhat.toContElem q0 z' a').1 else 0) =
          fun _ ↦ 0 := by
        funext q0
        simp [SchwartzBruhat.toContElem_def, h]
      rw [heq, iteratedFDeriv_zero_const_contPart]
      simpa using hC0

/-- Pointwise evaluation of `ofEuclideanSchwartz z a ψ`. -/
@[simp]
theorem ofEuclideanSchwartz_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : Fin q → ℤ) (a : FiniteCyclicProd c)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin p), ℂ)) (r : ConfigGroup p q c) :
    ofEuclideanSchwartz z a ψ r = if r.2.2.1 = z ∧ r.2.2.2 = a then ψ r.1 else 0 := by rfl

private lemma unitAddTorus_zero_measure_univ :
    (volume : Measure (UnitAddTorus (Fin 0))) Set.univ = 1 := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact measure_univ

private lemma discreteTail_singleton_ne_zero {q k : ℕ} (c : Fin k → ℕ)
    (b : UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :
    ((volume : Measure (UnitAddTorus (Fin 0))).prod
      ((Measure.count : Measure (Fin q → ℤ)).prod (Measure.count : Measure (FiniteCyclicProd c))))
      {b} ≠ 0 := by
  rcases b with ⟨t, z, a⟩
  have hsing : ({(t, z, a)} : Set (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c)) =
      ({t} : Set (UnitAddTorus (Fin 0))) ×ˢ (({z} : Set (Fin q → ℤ)) ×ˢ {a}) := by
    ext ⟨t', z', a'⟩
    simp [Prod.ext_iff]
  have ht_univ : ({t} : Set (UnitAddTorus (Fin 0))) = Set.univ := by
    ext t'
    simp [Subsingleton.elim t' t]
  rw [hsing, Measure.prod_prod, Measure.prod_prod, ht_univ, unitAddTorus_zero_measure_univ,
    Measure.count_singleton', Measure.count_singleton', one_mul, one_mul]
  · exact one_ne_zero
  · exact MeasurableSet.singleton a
  · exact MeasurableSet.singleton z

private lemma forall_of_ae_discreteTail {q k : ℕ} {c : Fin k → ℕ}
    {P : UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c → Prop}
    (h : ∀ᵐ b ∂((volume : Measure (UnitAddTorus (Fin 0))).prod
      ((Measure.count : Measure (Fin q → ℤ)).prod (Measure.count : Measure (FiniteCyclicProd c)))),
      P b) (b : UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) : P b := by
  by_contra hP
  have hsub : {b} ⊆ {b' | ¬ P b'} := Set.singleton_subset_iff.2 hP
  exact discreteTail_singleton_ne_zero c b (measure_mono_null hsub (ae_iff.1 h))

private lemma ae_slice_of_ae {p q k : ℕ} {c : Fin k → ℕ}
    {P : ConfigGroup p q c → Prop}
    (h : ∀ᵐ r ∂configHaarMeasure p q c, P r)
    (z : Fin q → ℤ) (a : FiniteCyclicProd c) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin p) ∂volume, P (x, 0, z, a) := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin p)) := volume
  let ν : Measure (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :=
    (volume : Measure (UnitAddTorus (Fin 0))).prod
      ((Measure.count : Measure (Fin q → ℤ)).prod (Measure.count : Measure (FiniteCyclicProd c)))
  have hmp : MeasurePreserving Prod.swap (ν.prod μ₁) (μ₁.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h1 : ∀ᵐ r ∂(μ₁.prod ν), P r := by
    simpa only [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def] using h
  have h2 : ∀ᵐ q' ∂(ν.prod μ₁), P (Prod.swap q') := hmp.quasiMeasurePreserving.ae h1
  exact forall_of_ae_discreteTail (Measure.ae_ae_of_ae_prod h2) (0, z, a)

private lemma integrable_slice_of_integrable {p q k : ℕ} {c : Fin k → ℕ}
    {h : ConfigGroup p q c → ℝ} (hh : Integrable h (configHaarMeasure p q c))
    (z : Fin q → ℤ) (a : FiniteCyclicProd c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ h (x, 0, z, a)) volume := by
  rw [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def] at hh
  exact forall_of_ae_discreteTail hh.prod_left_ae (0, z, a)

private lemma summable_integral_slice {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {h : ConfigGroup p q c → ℝ} (hh : Integrable h (configHaarMeasure p q c)) :
    Summable (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
      ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, p'.2) ∂volume) := by
  let ν : Measure (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :=
    (volume : Measure (UnitAddTorus (Fin 0))).prod
      ((Measure.count : Measure (Fin q → ℤ)).prod (Measure.count : Measure (FiniteCyclicProd c)))
  have hh' : Integrable h ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod ν) := by
    simpa only [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def] using hh
  have hν : Integrable (fun b ↦ ∫ x : EuclideanSpace ℝ (Fin p), h (x, b) ∂volume) ν :=
    hh'.integral_prod_right
  have hza_ae : ∀ᵐ t : UnitAddTorus (Fin 0) ∂volume,
      Integrable (fun za : (Fin q → ℤ) × FiniteCyclicProd c ↦
        ∫ x : EuclideanSpace ℝ (Fin p), h (x, t, za.1, za.2) ∂volume)
        ((Measure.count : Measure (Fin q → ℤ)).prod
          (Measure.count : Measure (FiniteCyclicProd c))) :=
    hν.prod_right_ae
  have hza : Integrable (fun za : (Fin q → ℤ) × FiniteCyclicProd c ↦
      ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, za.1, za.2) ∂volume)
      ((Measure.count : Measure (Fin q → ℤ)).prod
        (Measure.count : Measure (FiniteCyclicProd c))) := by
    by_contra hnot
    have hsub : {(0 : UnitAddTorus (Fin 0))} ⊆ {t | ¬ Integrable (fun za : (Fin q → ℤ) ×
        FiniteCyclicProd c ↦ ∫ x : EuclideanSpace ℝ (Fin p), h (x, t, za.1, za.2) ∂volume)
        ((Measure.count : Measure (Fin q → ℤ)).prod
          (Measure.count : Measure (FiniteCyclicProd c)))} :=
      Set.singleton_subset_iff.2 hnot
    have ht_univ : ({(0 : UnitAddTorus (Fin 0))} : Set (UnitAddTorus (Fin 0))) = Set.univ := by
      ext t; simp [Subsingleton.elim t 0]
    have h0 := measure_mono_null hsub (ae_iff.1 hza_ae)
    rw [ht_univ, unitAddTorus_zero_measure_univ] at h0
    exact one_ne_zero h0
  have hz : Integrable (fun z : Fin q → ℤ ↦
      ∫ a : FiniteCyclicProd c, ‖∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, z, a) ∂volume‖
        ∂Measure.count) Measure.count :=
    hza.norm.integral_prod_left
  have hsum_z : Summable fun z : Fin q → ℤ ↦
      ∑ a : FiniteCyclicProd c, ‖∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, z, a) ∂volume‖ := by
    have hz' : Integrable (fun z : Fin q → ℤ ↦
        ∑ a : FiniteCyclicProd c, ‖∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, z, a) ∂volume‖)
        Measure.count := by
      simpa only [integral_count] using hz
    exact (integrable_count_iff.1 hz').of_abs
  have hsum_a : ∀ a : FiniteCyclicProd c,
      Summable (fun z : Fin q → ℤ ↦ ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, z, a) ∂volume) := by
    intro a
    refine (hsum_z.of_nonneg_of_le (fun z ↦ norm_nonneg _) fun z ↦ ?_).of_norm
    exact Finset.single_le_sum (f := fun a' : FiniteCyclicProd c ↦
      ‖∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, z, a') ∂volume‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
  have hpiece : ∀ a : FiniteCyclicProd c,
      Summable (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
        if p'.2 = a then ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, a) ∂volume else 0) := by
    intro a
    have hinj : Function.Injective (fun z : Fin q → ℤ ↦ (z, a)) :=
      fun z₁ z₂ h ↦ (Prod.ext_iff.1 h).1
    refine (hinj.summable_iff (f := fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
        if p'.2 = a then ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, a) ∂volume else 0)
      ?_).1 ?_
    · rintro ⟨z, a'⟩ hnot
      have hne : a' ≠ a := fun ha ↦ hnot ⟨z, by simp [ha]⟩
      simp [hne]
    · simpa [Function.comp_def] using hsum_a a
  have hsum_eq : (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
      ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, p'.2) ∂volume) =
      fun p' ↦ ∑ a : FiniteCyclicProd c,
        if p'.2 = a then ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, a) ∂volume else 0 := by
    funext p'
    simp
  rw [hsum_eq]
  exact summable_sum fun a _ ↦ hpiece a

private lemma integral_configHaarMeasure_eq_tsum {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {h : ConfigGroup p q c → ℝ} (hh : Integrable h (configHaarMeasure p q c)) :
    ∫ r, h r ∂configHaarMeasure p q c =
      ∑' p' : (Fin q → ℤ) × FiniteCyclicProd c,
        ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, p'.1, p'.2) ∂volume := by
  let ν : Measure (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :=
    (volume : Measure (UnitAddTorus (Fin 0))).prod
      ((Measure.count : Measure (Fin q → ℤ)).prod (Measure.count : Measure (FiniteCyclicProd c)))
  have hh' : Integrable h ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod ν) := by
    simpa only [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def] using hh
  rw [configHaarMeasure_def, SchwartzBruhat.elemHaarMeasure_def]
  rw [integral_prod_symm _ hh']
  have hν : Integrable (fun b ↦ ∫ x : EuclideanSpace ℝ (Fin p), h (x, b) ∂volume) ν :=
    hh'.integral_prod_right
  rw [integral_prod _ hν]
  have hza_int : Integrable (fun za : (Fin q → ℤ) × FiniteCyclicProd c ↦
      ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, za.1, za.2) ∂volume)
      ((Measure.count : Measure (Fin q → ℤ)).prod
        (Measure.count : Measure (FiniteCyclicProd c))) := by
    have hza_ae := hν.prod_right_ae
    by_contra hnot
    have hsub : {(0 : UnitAddTorus (Fin 0))} ⊆ {t | ¬ Integrable (fun za : (Fin q → ℤ) ×
        FiniteCyclicProd c ↦ ∫ x : EuclideanSpace ℝ (Fin p), h (x, t, za.1, za.2) ∂volume)
        ((Measure.count : Measure (Fin q → ℤ)).prod
          (Measure.count : Measure (FiniteCyclicProd c)))} :=
      Set.singleton_subset_iff.2 hnot
    have ht_univ : ({(0 : UnitAddTorus (Fin 0))} : Set (UnitAddTorus (Fin 0))) = Set.univ := by
      ext t; simp [Subsingleton.elim t 0]
    have h0 := measure_mono_null hsub (ae_iff.1 hza_ae)
    rw [ht_univ, unitAddTorus_zero_measure_univ] at h0
    exact one_ne_zero h0
  have hcongr_t : (fun t : UnitAddTorus (Fin 0) ↦
      ∫ za : (Fin q → ℤ) × FiniteCyclicProd c,
        ∫ x : EuclideanSpace ℝ (Fin p), h (x, t, za.1, za.2) ∂volume
        ∂((Measure.count : Measure (Fin q → ℤ)).prod
          (Measure.count : Measure (FiniteCyclicProd c)))) =
      fun _ ↦ ∫ za : (Fin q → ℤ) × FiniteCyclicProd c,
        ∫ x : EuclideanSpace ℝ (Fin p), h (x, 0, za.1, za.2) ∂volume
        ∂((Measure.count : Measure (Fin q → ℤ)).prod
          (Measure.count : Measure (FiniteCyclicProd c))) := by
    funext t
    rw [Subsingleton.elim t 0]
  rw [hcongr_t, integral_const, smul_eq_mul,
    show (volume : Measure (UnitAddTorus (Fin 0))).real Set.univ = 1 by
      simp [Measure.real],
    one_mul]
  rw [integral_prod _ hza_int, integral_countable hza_int.integral_prod_left]
  rw [(summable_integral_slice hh).tsum_prod' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun z ↦ ?_
  rw [integral_count, tsum_fintype]
  simp

private lemma memLp_configSlice {p q k : ℕ} {c : Fin k → ℕ}
    (f : ConfigL2 p q c) (z : Fin q → ℤ) (a : FiniteCyclicProd c) :
    MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ f (x, 0, z, a)) 2 volume := by
  let F₀ := (Lp.aestronglyMeasurable f).mk f
  have hF₀_sm : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin p) ↦ F₀ (x, 0, z, a) :=
    (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable
      (measurable_id.prodMk measurable_const)
  have hslice_ae : (fun x : EuclideanSpace ℝ (Fin p) ↦ f (x, 0, z, a)) =ᵐ[volume]
      fun x ↦ F₀ (x, 0, z, a) :=
    ae_slice_of_ae (Lp.aestronglyMeasurable f).ae_eq_mk z a
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦ f (x, 0, z, a)) volume :=
    hF₀_sm.aestronglyMeasurable.congr hslice_ae.symm
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hh : Integrable (fun r : ConfigGroup p q c ↦ ‖f r‖ ^ 2) (configHaarMeasure p q c) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  exact integrable_slice_of_integrable hh z a

/-- The Schwartz–Bruhat space `ConfigSchwartz p q c` embeds with dense range in `ConfigL2 p q c`. -/
theorem denseRange_toLpCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    DenseRange (toLpCLM p q c) := by
  intro f
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hh : Integrable (fun r : ConfigGroup p q c ↦ ‖f r‖ ^ 2) (configHaarMeasure p q c) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  let g : (Fin q → ℤ) × FiniteCyclicProd c → ℝ := fun p' ↦
    ∫ x : EuclideanSpace ℝ (Fin p), ‖f (x, 0, p'.1, p'.2)‖ ^ 2 ∂volume
  have hg_sum : Summable g := summable_integral_slice hh
  have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
  obtain ⟨S, hS⟩ : ∃ S : Finset ((Fin q → ℤ) × FiniteCyclicProd c),
      (∑' p', g p') - ∑ p' ∈ S, g p' < (ε / 2) ^ 2 := by
    have hmem : Ioi ((∑' p', g p') - (ε / 2) ^ 2) ∈ 𝓝 (∑' p', g p') :=
      Ioi_mem_nhds (sub_lt_self _ hε2)
    obtain ⟨S, hS'⟩ := (hg_sum.hasSum.eventually hmem).exists
    exact ⟨S, by linarith [Set.mem_Ioi.1 hS']⟩
  let δ : ℝ := ε / (2 * ((S.card : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have happrox : ∀ p' : (Fin q → ℤ) × FiniteCyclicProd c,
      ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin p), ℂ),
        ‖(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
          ψ.toLp 2 volume‖ < δ := by
    intro p'
    have hd := SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin p)) (F := ℂ)
      (p := 2) (μ := volume) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      ((memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)))
    obtain ⟨y, ⟨ψ, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hd δ hδ
    exact ⟨ψ, by simpa [dist_eq_norm, SchwartzMap.toLpCLM_apply] using hy⟩
  choose ψ hψ using happrox
  let φ : ConfigSchwartz p q c := ∑ p' ∈ S, ofEuclideanSchwartz p'.1 p'.2 (ψ p')
  let fS : ConfigGroup p q c → ℂ := fun r ↦ if r.2.2 ∈ S then f r else 0
  have hfS_memLp : MemLp fS 2 (configHaarMeasure p q c) := by
    let T : Set (ConfigGroup p q c) := {r | r.2.2 ∈ S}
    have hT : MeasurableSet T :=
      S.measurableSet.preimage (measurable_snd.comp measurable_snd)
    have hfS_ind : fS = T.indicator f := by
      funext r
      by_cases hr : r.2.2 ∈ S <;> simp [fS, T, Set.indicator, hr]
    have hmeas : AEStronglyMeasurable fS (configHaarMeasure p q c) := by
      rw [hfS_ind]
      exact (Lp.aestronglyMeasurable f).indicator hT
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hh.mono' (hmeas.norm.pow 2) (.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hr : r.2.2 ∈ S <;> simp [fS, hr]
  let fS_Lp : ConfigL2 p q c := hfS_memLp.toLp fS
  have hnorm_tail : ‖f - fS_Lp‖ < ε / 2 := by
    have hdiff_int : Integrable (fun r ↦ ‖f r - fS r‖ ^ 2) (configHaarMeasure p q c) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).sub
        hfS_memLp.aestronglyMeasurable)).1 ((Lp.memLp f).sub hfS_memLp)
    have hsq : ‖f - fS_Lp‖ ^ 2 = ∫ r, ‖f r - fS r‖ ^ 2 ∂configHaarMeasure p q c := by
      have hre := norm_sq_eq_re_inner (𝕜 := ℂ) (f - fS_Lp)
      have hin : ⟪f - fS_Lp, f - fS_Lp⟫_ℂ =
          ((∫ r, ‖f r - fS r‖ ^ 2 ∂configHaarMeasure p q c : ℝ) : ℂ) := by
        rw [L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f fS_Lp, hfS_memLp.coeFn_toLp] with r hsub hfS
        change inner ℂ ((f - fS_Lp) r) ((f - fS_Lp) r) = ((‖f r - fS r‖ ^ 2 : ℝ) : ℂ)
        rw [hsub, Pi.sub_apply, hfS, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre, hin]
      simp
    have htsum : ∫ r, ‖f r - fS r‖ ^ 2 ∂configHaarMeasure p q c =
        (∑' p', g p') - ∑ p' ∈ S, g p' := by
      rw [integral_configHaarMeasure_eq_tsum hdiff_int]
      have hslice_eq : (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
          ∫ x : EuclideanSpace ℝ (Fin p), ‖f (x, 0, p'.1, p'.2) - fS (x, 0, p'.1, p'.2)‖ ^ 2
            ∂volume) =
          fun p' ↦ g p' - (if p' ∈ S then g p' else 0) := by
        funext p'
        by_cases hp' : p' ∈ S
        · simp [fS, hp']
        · simp [fS, g, hp']
      have hfin_sum : Summable (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
          if p' ∈ S then g p' else 0) :=
        summable_of_ne_finset_zero (s := S) fun p' hp' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp'
      rw [hslice_eq, hg_sum.tsum_sub hfin_sum,
        tsum_eq_sum (s := S) fun p' hp' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp']
      simp
    have hlt : ‖f - fS_Lp‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [hsq, htsum]
      exact hS
    calc ‖f - fS_Lp‖ = Real.sqrt (‖f - fS_Lp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
  have hnorm_head : ‖fS_Lp - toLpCLM p q c φ‖ < ε / 2 := by
    have hdiff_int : Integrable (fun r ↦ ‖fS r - φ r‖ ^ 2) (configHaarMeasure p q c) :=
      (memLp_two_iff_integrable_sq_norm (hfS_memLp.aestronglyMeasurable.sub
        φ.continuous.aestronglyMeasurable)).1 (hfS_memLp.sub (ConfigSchwartz.memLp φ))
    have hsq : ‖fS_Lp - toLpCLM p q c φ‖ ^ 2 =
        ∫ r, ‖fS r - φ r‖ ^ 2 ∂configHaarMeasure p q c := by
      have hre := norm_sq_eq_re_inner (𝕜 := ℂ) (fS_Lp - toLpCLM p q c φ)
      have hin : ⟪fS_Lp - toLpCLM p q c φ, fS_Lp - toLpCLM p q c φ⟫_ℂ =
          ((∫ r, ‖fS r - φ r‖ ^ 2 ∂configHaarMeasure p q c : ℝ) : ℂ) := by
        rw [L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub fS_Lp (toLpCLM p q c φ), hfS_memLp.coeFn_toLp,
          toLpCLM_coe_ae φ] with r hsub hfS hφ
        change inner ℂ ((fS_Lp - toLpCLM p q c φ) r) ((fS_Lp - toLpCLM p q c φ) r) =
          ((‖fS r - φ r‖ ^ 2 : ℝ) : ℂ)
        rw [hsub, Pi.sub_apply, hfS, hφ, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre, hin]
      simp
    have hφ_eval_gen : ∀ (T : Finset ((Fin q → ℤ) × FiniteCyclicProd c)) (r : ConfigGroup p q c),
        (∑ p' ∈ T, ofEuclideanSchwartz p'.1 p'.2 (ψ p')) r =
          ∑ p' ∈ T, (if r.2.2 = p' then ψ p' r.1 else 0) := by
      intro T r
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, SchwartzBruhat.ElemLieSchwartz.add_apply, ih,
          ofEuclideanSchwartz_apply]
        simp only [Prod.ext_iff]
    have hφ_eval : ∀ r : ConfigGroup p q c,
        φ r = ∑ p' ∈ S, (if r.2.2 = p' then ψ p' r.1 else 0) :=
      hφ_eval_gen S
    have hsum_int : ∫ r, ‖fS r - φ r‖ ^ 2 ∂configHaarMeasure p q c =
        ∑ p' ∈ S, ‖(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
          (ψ p').toLp 2 volume‖ ^ 2 := by
      rw [integral_configHaarMeasure_eq_tsum hdiff_int]
      have hslice_eq : (fun p' : (Fin q → ℤ) × FiniteCyclicProd c ↦
          ∫ x : EuclideanSpace ℝ (Fin p), ‖fS (x, 0, p'.1, p'.2) - φ (x, 0, p'.1, p'.2)‖ ^ 2
            ∂volume) =
          fun p' ↦ if p' ∈ S then
            ‖(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
              (ψ p').toLp 2 volume‖ ^ 2
          else 0 := by
        funext p'
        by_cases hp' : p' ∈ S
        · have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦
              fS (x, 0, p'.1, p'.2) - φ (x, 0, p'.1, p'.2)) =
              fun x ↦ f (x, 0, p'.1, p'.2) - ψ p' x := by
            funext x
            rw [hφ_eval (x, 0, p'.1, p'.2)]
            simp only [fS, hp', ↓reduceIte]
            rw [Finset.sum_ite_eq S (p'.1, p'.2) (fun q' ↦ ψ q' x)]
            simp [hp']
          simp only [hp', ↓reduceIte]
          rw [funext fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (congrFun hfun x)]
          have hslice_lp : ‖(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
              (ψ p').toLp 2 volume‖ ^ 2 =
              ∫ x : EuclideanSpace ℝ (Fin p), ‖f (x, 0, p'.1, p'.2) - ψ p' x‖ ^ 2 ∂volume := by
            have hre := norm_sq_eq_re_inner (𝕜 := ℂ)
              ((memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
                (ψ p').toLp 2 volume)
            have hin : ⟪(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
                (ψ p').toLp 2 volume,
                (memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
                (ψ p').toLp 2 volume⟫_ℂ =
                ((∫ x : EuclideanSpace ℝ (Fin p), ‖f (x, 0, p'.1, p'.2) - ψ p' x‖ ^ 2 ∂volume :
                  ℝ) : ℂ) := by
              rw [L2.inner_def, ← integral_complex_ofReal]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub
                  ((memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)))
                  ((ψ p').toLp 2 volume),
                (memLp_configSlice f p'.1 p'.2).coeFn_toLp,
                (ψ p').coeFn_toLp 2 volume] with x hsub hf1 hf2
              rw [hsub, Pi.sub_apply, hf1, hf2, inner_self_eq_norm_sq_to_K]
              norm_cast
            rw [hre, hin]
            simp
          exact hslice_lp.symm
        · have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦
              fS (x, 0, p'.1, p'.2) - φ (x, 0, p'.1, p'.2)) = fun _ ↦ 0 := by
            funext x
            rw [hφ_eval (x, 0, p'.1, p'.2)]
            simp only [fS, hp', ↓reduceIte]
            rw [Finset.sum_ite_eq S (p'.1, p'.2) (fun q' ↦ ψ q' x)]
            simp [hp']
          have hzero : ∀ x : EuclideanSpace ℝ (Fin p),
              ‖fS (x, 0, p'.1, p'.2) - φ (x, 0, p'.1, p'.2)‖ ^ 2 = 0 := fun x ↦ by
            rw [congrFun hfun x]
            simp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp', show (fun x : EuclideanSpace ℝ (Fin p) ↦
            ‖fS (x, 0, p'.1, p'.2) - φ (x, 0, p'.1, p'.2)‖ ^ 2) = fun _ ↦ 0 from funext hzero,
            integral_zero]
      rw [hslice_eq, tsum_eq_sum (s := S) fun p' hp' ↦ by simp [hp']]
      exact Finset.sum_congr rfl fun p' hp' ↦ by simp [hp']
    have hlt : ‖fS_Lp - toLpCLM p q c φ‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [hsq, hsum_int]
      by_cases hS_empty : S = ∅
      · simp [hS_empty, hε2]
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS_empty
        have hsum_lt : ∑ p' ∈ S,
            ‖(memLp_configSlice f p'.1 p'.2).toLp (fun x ↦ f (x, 0, p'.1, p'.2)) -
              (ψ p').toLp 2 volume‖ ^ 2 <
            ∑ _p' ∈ S, δ ^ 2 := by
          refine Finset.sum_lt_sum (fun p' _ ↦ ?_) ⟨hne.choose, hne.choose_spec, ?_⟩
          · exact (sq_lt_sq' (by linarith [norm_nonneg ((memLp_configSlice f p'.1 p'.2).toLp
              (fun x ↦ f (x, 0, p'.1, p'.2)) - (ψ p').toLp 2 volume)]) (hψ p')).le
          · exact sq_lt_sq' (by linarith [norm_nonneg ((memLp_configSlice f hne.choose.1
              hne.choose.2).toLp (fun x ↦ f (x, 0, hne.choose.1, hne.choose.2)) -
              (ψ hne.choose).toLp 2 volume)]) (hψ hne.choose)
        have hbound : ∑ _p' ∈ S, δ ^ 2 ≤ (ε / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
          have hcard_le : (S.card : ℝ) ≤ ((S.card : ℝ) + 1) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
          calc (S.card : ℝ) * δ ^ 2
              ≤ ((S.card : ℝ) + 1) ^ 2 * δ ^ 2 :=
                mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
            _ = (ε / 2) ^ 2 := by
                dsimp only [δ]
                field_simp [hpos.ne']
        exact hsum_lt.trans_le hbound
    calc ‖fS_Lp - toLpCLM p q c φ‖ = Real.sqrt (‖fS_Lp - toLpCLM p q c φ‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
  refine ⟨toLpCLM p q c φ, ⟨φ, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖f - toLpCLM p q c φ‖
      = ‖(f - fS_Lp) + (fS_Lp - toLpCLM p q c φ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f - fS_Lp‖ + ‖fS_Lp - toLpCLM p q c φ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_tail hnorm_head
    _ = ε := add_halves ε

end Density

/-! ### Intertwining and $L^2$ inner-product identities -/

section Intertwining

private lemma measurableAdd_configGroup_bridge (p q k : ℕ) (c : Fin k → ℕ) :
    MeasurableAdd (ConfigGroup p q c) := by
  have : MeasurableAdd (EuclideanSpace ℝ (Fin p)) := ContinuousAdd.measurableAdd
  have : MeasurableAdd (Fin q → ℤ) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd (FiniteCyclicProd c) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd ((Fin q → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  have : MeasurableAdd (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  exact ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩

private lemma measurePreserving_add_config_bridge {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)] (m : ConfigGroup p q c) :
    MeasurePreserving (fun r : ConfigGroup p q c ↦ r + m)
      (configHaarMeasure p q c) (configHaarMeasure p q c) := by
  let : MeasurableAdd (ConfigGroup p q c) := measurableAdd_configGroup_bridge p q k c
  have h1 : (fun r : ConfigGroup p q c ↦ r + m) = (fun r ↦ m + r) := by
    funext r; exact add_comm r m
  rw [h1]
  exact measurePreserving_add_left (configHaarMeasure p q c) m

/-- `toLpCLM` intertwines Schwartz translation `configShiftCLM m` with unitary `shiftUnit m`. -/
theorem toLpCLM_configShiftCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (φ : ConfigSchwartz p q c) :
    toLpCLM p q c (configShiftCLM m φ) = shiftUnit m (toLpCLM p q c φ) := by
  apply Lp.ext
  filter_upwards [toLpCLM_coe_ae (configShiftCLM m φ), shiftUnit_coe_ae m (toLpCLM p q c φ),
    (measurePreserving_add_config_bridge m).quasiMeasurePreserving.ae (toLpCLM_coe_ae φ)]
    with r h1 h2 h3
  rw [h1, h2, configShiftCLM_apply, configShiftFun_apply, h3]

/-- `toLpCLM` intertwines Schwartz modulation `configModulateCLM s` with unitary
`modulateUnit s`. -/
theorem toLpCLM_configModulateCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (φ : ConfigSchwartz p q c) :
    toLpCLM p q c (configModulateCLM s φ) = modulateUnit s (toLpCLM p q c φ) := by
  apply Lp.ext
  filter_upwards [toLpCLM_coe_ae (configModulateCLM s φ), modulateUnit_coe_ae s (toLpCLM p q c φ),
    toLpCLM_coe_ae φ] with r h1 h2 h3
  rw [h1, h2, configModulateCLM_apply, configModulateFun_apply, h3]

/-- `toLpCLM` intertwines Schwartz Weyl displacement `weylDispCLM z` with unitary
`weylDispUnit z`. -/
theorem toLpCLM_weylDispCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (φ : ConfigSchwartz p q c) :
    toLpCLM p q c (weylDispCLM z φ) = weylDispUnit z (toLpCLM p q c φ) := by
  rw [weylDispCLM_def, ContinuousLinearMap.comp_apply, toLpCLM_configModulateCLM,
    toLpCLM_configShiftCLM, weylDispUnit_apply]

/-- `toLpCLM` intertwines the formal adjoint `weylDispAdjCLM z` with `(weylDispUnit z).symm`. -/
theorem toLpCLM_weylDispAdjCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (φ : ConfigSchwartz p q c) :
    toLpCLM p q c (weylDispAdjCLM z φ) = (weylDispUnit z).symm (toLpCLM p q c φ) := by
  rw [weylDispAdjCLM_def, smul_apply, map_smul, toLpCLM_weylDispCLM, weylDispUnit_symm]

/-- The $L^2$ inner product of embedded Schwartz functions equals the Haar integral of
`star (φ r) * ψ r`. -/
theorem inner_toLpCLM_eq_integral {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (φ ψ : ConfigSchwartz p q c) :
    inner ℂ (toLpCLM p q c φ) (toLpCLM p q c ψ) =
      ∫ r, star (φ r) * ψ r ∂configHaarMeasure p q c := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpCLM_coe_ae φ, toLpCLM_coe_ae ψ] with r hφ hψ
  change inner ℂ ((toLpCLM p q c φ) r) ((toLpCLM p q c ψ) r) = star (φ r) * ψ r
  rw [hφ, hψ, RCLike.inner_apply', Complex.star_def]

/-- Formal adjointness of `weylDispAdjCLM z` and `weylDispCLM z` in the $L^2$ inner product. -/
theorem inner_toLpCLM_weylDispCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (φ ψ : ConfigSchwartz p q c) :
    inner ℂ (toLpCLM p q c (weylDispAdjCLM z φ)) (toLpCLM p q c ψ) =
      inner ℂ (toLpCLM p q c φ) (toLpCLM p q c (weylDispCLM z ψ)) := by
  rw [toLpCLM_weylDispAdjCLM, toLpCLM_weylDispCLM,
    ← (weylDispUnit z).inner_map_map ((weylDispUnit z).symm (toLpCLM p q c φ)) (toLpCLM p q c ψ),
    LinearIsometryEquiv.apply_symm_apply]

/-- Symmetric formal adjointness of `weylDispCLM z` and `weylDispAdjCLM z` in the $L^2$ inner
product. -/
theorem inner_toLpCLM_weylDispAdjCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (φ ψ : ConfigSchwartz p q c) :
    inner ℂ (toLpCLM p q c (weylDispCLM z φ)) (toLpCLM p q c ψ) =
      inner ℂ (toLpCLM p q c φ) (toLpCLM p q c (weylDispAdjCLM z ψ)) := by
  rw [toLpCLM_weylDispCLM, toLpCLM_weylDispAdjCLM,
    ← (weylDispUnit z).inner_map_map (toLpCLM p q c φ) ((weylDispUnit z).symm (toLpCLM p q c ψ)),
    LinearIsometryEquiv.apply_symm_apply]

end Intertwining

end ElementaryLCA
