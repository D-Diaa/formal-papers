/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.GeneralizedOrlicz.GrowthCondition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Generalized Orlicz Modulars and Luxemburg Quasi-Norms

This module develops the modular functional and Luxemburg quasi-norm for any weak
$\Phi$-function $\varphi \in \Phi_w(\Omega)$ (`IsWeakPhiFunctionOnWith Ω L φ`):
1. Modular functionals `phiExtModular` and `phiModular`, and Luxemburg quasi-norms `ePhiNormExt`,
   `ePhiNorm`, and `phiNorm`, together with congruence, monotonicity, scaling, and a.e. finiteness.
2. Exact norm-modular equivalence for convex $\Phi$-functions
   (`ePhiNormExt_le_coe_iff_of_convex`), nullity (`ePhiNormExt_eq_zero_iff`), Fatou and countable
   triangle inequalities via convex surrogates (`ePhiNormExt_tsum_le`, `ePhiNormExt_tsum_le_pow`,
   `ePhiNormExt_sum_le`, `ePhiNormExt_add_le`, `ePhiNormExt_liminf_le`).

## Main definitions

* `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExtModular`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.phiModular`: modular functionals on extended profiles
  and normed-group-valued functions.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNorm`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.phiNorm`: extended and real-valued Luxemburg
  quasi-norms.

## Main results

* `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_const_mul` and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNorm_const_smul`: positive homogeneity of the
  Luxemburg quasi-norm.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_le_coe_iff_of_convex`: exact norm-modular
  equivalence for convex left-continuous $\Phi$-functions.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_eq_zero_iff`: nullity characterization.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_tsum_le`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_tsum_le_pow`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_add_le`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNorm_add_le`, and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_liminf_le`: countable and finite
  quasi-triangle inequalities and Fatou's lemma for weak $\Phi$-functions.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, doi:10.1007/978-3-030-15100-3.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, doi:10.1007/bfb0072210.
* P. A. Hästö, *The maximal operator on generalized Orlicz spaces*, J. Funct. Anal. 269 (2015),
  4038–4048, doi:10.1016/j.jfa.2015.10.002.
* L. Diening, *Maximal function on Musielak–Orlicz spaces and generalized Lebesgue spaces*,
  Bull. Sci. Math. 129 (2005), 657–700, doi:10.1016/j.bulsci.2003.10.003.
* X. Fan and C.-X. Guan, *Uniform convexity of Musielak–Orlicz–Sobolev spaces and applications*,
  Nonlinear Anal. 73 (2010), 163–175, doi:10.1016/j.na.2010.03.009.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.GeneralizedOrlicz

section ModularAndNorm

variable {α : Type*} [MeasurableSpace α]

/-- Generalized Orlicz modular of an extended-nonnegative profile `u : α → ℝ≥0∞` on `Ω`
with respect to measure `μ` and generalized $\Phi$-function `φ`:
`ρ_φ(u) = ∫⁻ x in Ω, phiExt φ x (u x) ∂μ`. -/
def phiExtModular (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (u : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ω, phiExt φ x (u x) ∂μ

/-- Generalized Orlicz modular of a vector-valued function `f : α → E` on `Ω`:
`ρ_φ(f) = ∫⁻ x in Ω, phiExt φ x ‖f x‖ₑ ∂μ`. -/
def phiModular {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) : ℝ≥0∞ :=
  phiExtModular μ Ω φ (fun x ↦ ‖f x‖ₑ)

/-- Extended Luxemburg quasi-norm of a profile `u : α → ℝ≥0∞` on `Ω`:
`‖u‖_φ = inf { λ > 0 : ρ_φ(u / λ) ≤ 1 }`. -/
def ePhiNormExt (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (u : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : phiExtModular μ Ω φ (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ 1), (lam : ℝ≥0∞)

/-- Extended Luxemburg quasi-norm of a function `f : α → E` on `Ω`. -/
def ePhiNorm {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) : ℝ≥0∞ :=
  ePhiNormExt μ Ω φ (fun x ↦ ‖f x‖ₑ)

/-- Real-valued Luxemburg quasi-norm of a function `f : α → E` on `Ω`. -/
def phiNorm {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) : ℝ :=
  (ePhiNorm μ Ω φ f).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExtModular`. -/
theorem phiExtModular_def (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (u : α → ℝ≥0∞) :
    phiExtModular μ Ω φ u = ∫⁻ x in Ω, phiExt φ x (u x) ∂μ := by
  unfold phiExtModular; rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.phiModular`. -/
theorem phiModular_def {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) :
    phiModular μ Ω φ f = phiExtModular μ Ω φ (fun x ↦ ‖f x‖ₑ) := by
  unfold phiModular; rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt`. -/
theorem ePhiNormExt_def (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ u = ⨅ (lam : ℝ≥0) (_ : 0 < lam)
      (_ : phiExtModular μ Ω φ (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ 1), (lam : ℝ≥0∞) := by
  unfold ePhiNormExt; rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNorm`. -/
theorem ePhiNorm_def {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) :
    ePhiNorm μ Ω φ f = ePhiNormExt μ Ω φ (fun x ↦ ‖f x‖ₑ) := by
  unfold ePhiNorm; rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.phiNorm`. -/
theorem phiNorm_def {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) :
    phiNorm μ Ω φ f = (ePhiNorm μ Ω φ f).toReal := by
  unfold phiNorm; rfl

/-- Measurability of `x ↦ phiExt φ x (u x)` on `(Ω, μ.restrict Ω)` for any weak
$\Phi$-function `φ` on `Ω` and a.e. measurable `u`. -/
theorem aemeasurable_phiExt_comp {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) :
    AEMeasurable (fun x ↦ phiExt φ x (u x)) (μ.restrict Ω) := by
  have hm : AEMeasurable (fun x ↦ phiExt φ x (hu.mk u x)) (μ.restrict Ω) :=
    aemeasurable_restrict_of_measurable_subtype hΩ (hφ.measurable_phiExt hu.measurable_mk)
  exact hm.congr (hu.ae_eq_mk.symm.mono fun x hx ↦ congrArg (phiExt φ x) hx)

/-- `phiExtModular` respects `μ.restrict Ω`-a.e. equality. -/
theorem phiExtModular_congr_ae {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : u =ᵐ[μ.restrict Ω] v) :
    phiExtModular μ Ω φ u = phiExtModular μ Ω φ v :=
  lintegral_congr_ae (huv.mono fun x hx ↦ congrArg (phiExt φ x) hx)

/-- `ePhiNormExt` respects `μ.restrict Ω`-a.e. equality. -/
theorem ePhiNormExt_congr_ae {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : u =ᵐ[μ.restrict Ω] v) :
    ePhiNormExt μ Ω φ u = ePhiNormExt μ Ω φ v := by
  refine iInf_congr fun lam ↦ iInf_congr fun _ ↦ ?_
  rw [phiExtModular_congr_ae (huv.mono fun _ hx ↦ congrArg (· / (lam : ℝ≥0∞)) hx)]

/-- `ePhiNorm` depends only on the `μ.restrict Ω`-a.e. equivalence class of `x ↦ ‖f x‖ₑ`. -/
theorem ePhiNorm_congr_ae {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E} {g : α → F}
    (hfg : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ.restrict Ω] fun x ↦ ‖g x‖ₑ) :
    ePhiNorm μ Ω φ f = ePhiNorm μ Ω φ g :=
  ePhiNormExt_congr_ae hfg

/-- Monotonicity of `phiExtModular` under `u ≤ᵐ[μ.restrict Ω] v`. -/
theorem phiExtModular_mono_ae {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : u ≤ᵐ[μ.restrict Ω] v) :
    phiExtModular μ Ω φ u ≤ phiExtModular μ Ω φ v :=
  lintegral_mono_ae (huv.mono fun x hle ↦ phiExt_mono φ x hle)

/-- Pointwise monotonicity of `phiExtModular`. -/
theorem phiExtModular_mono {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : ∀ x, u x ≤ v x) :
    phiExtModular μ Ω φ u ≤ phiExtModular μ Ω φ v :=
  lintegral_mono fun x ↦ phiExt_mono φ x (huv x)

/-- Monotonicity of `ePhiNormExt` under `u ≤ᵐ[μ.restrict Ω] v`. -/
theorem ePhiNormExt_mono_ae {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : u ≤ᵐ[μ.restrict Ω] v) :
    ePhiNormExt μ Ω φ u ≤ ePhiNormExt μ Ω φ v := by
  refine le_iInf₂ fun lam hlam ↦ le_iInf fun hv ↦ iInf₂_le_of_le lam hlam (iInf_le _ ?_)
  refine (lintegral_mono_ae (huv.mono fun x hle ↦ ?_)).trans hv
  exact phiExt_mono φ x (ENNReal.div_le_div_right hle _)

/-- Pointwise monotonicity of `ePhiNormExt`. -/
theorem ePhiNormExt_mono {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (huv : ∀ x, u x ≤ v x) :
    ePhiNormExt μ Ω φ u ≤ ePhiNormExt μ Ω φ v :=
  ePhiNormExt_mono_ae (Eventually.of_forall huv)

/-- Subset monotonicity of `phiExtModular` (`Ω₁ ⊆ Ω₂`). -/
theorem phiExtModular_mono_set {μ : Measure α} {Ω₁ Ω₂ : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : Ω₁ ⊆ Ω₂) (u : α → ℝ≥0∞) :
    phiExtModular μ Ω₁ φ u ≤ phiExtModular μ Ω₂ φ u :=
  lintegral_mono_set h

/-- Subset monotonicity of `ePhiNormExt` (`Ω₁ ⊆ Ω₂`). -/
theorem ePhiNormExt_mono_set {μ : Measure α} {Ω₁ Ω₂ : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : Ω₁ ⊆ Ω₂) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω₁ φ u ≤ ePhiNormExt μ Ω₂ φ u :=
  le_iInf₂ fun lam hlam ↦ le_iInf fun hu ↦
    iInf₂_le_of_le lam hlam (iInf_le _ ((phiExtModular_mono_set h _).trans hu))

/-- The modular of `0` vanishes (`\varrho_\varphi(0) = 0`). -/
theorem phiExtModular_zero {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) :
    phiExtModular μ Ω φ 0 = 0 := by
  have hae : (fun x ↦ phiExt φ x 0) =ᵐ[μ.restrict Ω] 0 :=
    (ae_restrict_mem hΩ).mono fun x hx ↦ by simp [hφ.map_zero hx]
  exact (lintegral_congr_ae hae).trans lintegral_zero

/-- The Luxemburg semi-norm of `0` vanishes (`\Vert 0 \Vert_\varphi = 0`). -/
theorem ePhiNormExt_zero {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) :
    ePhiNormExt μ Ω φ 0 = 0 := by
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  refine iInf₂_le_of_le ε hε (iInf_le _ ?_)
  have hzero : (fun x : α ↦ (0 : α → ℝ≥0∞) x / (ε : ℝ≥0∞)) = 0 := funext fun _ ↦ ENNReal.zero_div
  rw [hzero, phiExtModular_zero hφ hΩ]
  exact zero_le_one

/-- The Luxemburg semi-norm of the zero function vanishes (`\Vert 0 \Vert_\varphi = 0`). -/
theorem ePhiNorm_zero {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) :
    ePhiNorm μ Ω φ (0 : α → E) = 0 := by
  have hz : (fun x ↦ ‖(0 : α → E) x‖ₑ) = 0 := funext fun _ ↦ eNorm_zero
  rw [ePhiNorm_def, hz, ePhiNormExt_zero hφ hΩ]

/-- The extended Luxemburg quasi-norm is invariant under negation. -/
@[simp] theorem ePhiNorm_neg {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} (f : α → E) :
    ePhiNorm μ Ω φ (-f) = ePhiNorm μ Ω φ f := by
  simp [ePhiNorm_def]

/-- Positive homogeneity of `ePhiNormExt` under scaling by `c : ℝ≥0`. -/
theorem ePhiNormExt_const_mul {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) (c : ℝ≥0) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ (fun x ↦ (c : ℝ≥0∞) * u x) = (c : ℝ≥0∞) * ePhiNormExt μ Ω φ u := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have hz : (fun x ↦ ((0 : ℝ≥0) : ℝ≥0∞) * u x) = 0 := funext fun _ ↦ zero_mul _
    rw [hz, ePhiNormExt_zero hφ hΩ, ENNReal.coe_zero, zero_mul]
  have hc_pos : 0 < c := pos_iff_ne_zero.2 hc0
  have hce0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc0
  have hscale : ∀ (c' : ℝ≥0) (_ : 0 < c') (v : α → ℝ≥0∞),
      ePhiNormExt μ Ω φ (fun x ↦ (c' : ℝ≥0∞) * v x) ≤ (c' : ℝ≥0∞) * ePhiNormExt μ Ω φ v := by
    intro c' hc' v
    have hc'0 : (c' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc'.ne'
    rw [← ENNReal.inv_mul_le_iff hc'0 ENNReal.coe_ne_top, ePhiNormExt_def, ePhiNormExt_def]
    refine le_iInf₂ fun lam hlam ↦ le_iInf fun hmod ↦ ?_
    have hmod' :
        phiExtModular μ Ω φ (fun x ↦ ((c' : ℝ≥0∞) * v x) / ((c' * lam : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
      have heq : (fun x ↦ ((c' : ℝ≥0∞) * v x) / ((c' * lam : ℝ≥0) : ℝ≥0∞)) =
          fun x ↦ v x / (lam : ℝ≥0∞) := by
        funext x
        calc ((c' : ℝ≥0∞) * v x) / ((c' * lam : ℝ≥0) : ℝ≥0∞)
            = ((c' : ℝ≥0∞) * v x) / ((c' : ℝ≥0∞) * (lam : ℝ≥0∞)) := by rw [ENNReal.coe_mul]
          _ = v x / (lam : ℝ≥0∞) := by
              rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc'0) (Or.inl ENNReal.coe_ne_top),
                mul_assoc, mul_left_comm (v x), ← mul_assoc (c' : ℝ≥0∞),
                ENNReal.mul_inv_cancel hc'0 ENNReal.coe_ne_top, one_mul, div_eq_mul_inv]
      rwa [heq]
    exact (mul_le_mul_of_nonneg_left (iInf₂_le_of_le (c' * lam) (mul_pos hc' hlam)
      (iInf_le _ hmod')) zero_le).trans_eq (by
        rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc'0 ENNReal.coe_ne_top, one_mul])
  refine le_antisymm (hscale c hc_pos u) ?_
  have hinv := hscale c⁻¹ (inv_pos.2 hc_pos) (fun x ↦ (c : ℝ≥0∞) * u x)
  have hid : (fun x ↦ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((c : ℝ≥0∞) * u x)) = u := by
    funext x
    rw [← mul_assoc, ENNReal.coe_inv hc0, ENNReal.inv_mul_cancel hce0 ENNReal.coe_ne_top, one_mul]
  rw [hid, ENNReal.coe_inv hc0] at hinv
  exact (mul_le_mul_of_nonneg_left hinv zero_le).trans_eq
    (by rw [← mul_assoc, ENNReal.mul_inv_cancel hce0 ENNReal.coe_ne_top, one_mul])

/-- Positive homogeneity of `ePhiNorm` under scalar multiplication in a normed vector space. -/
theorem ePhiNorm_const_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) (k : 𝕜) (f : α → E) :
    ePhiNorm μ Ω φ (k • f) = ‖k‖ₑ * ePhiNorm μ Ω φ f := by
  have heq : (fun x ↦ ‖(k • f) x‖ₑ) = fun x ↦ (‖k‖₊ : ℝ≥0∞) * ‖f x‖ₑ := by
    funext x; rw [Pi.smul_apply, eNorm_eq_nnNorm, nnNorm_smul, ENNReal.coe_mul, eNorm_eq_nnNorm]
  rw [ePhiNorm_def, heq, ePhiNormExt_const_mul hφ hΩ ‖k‖₊ _, eNorm_eq_nnNorm, ePhiNorm_def]

/-- Finite modular implies a.e. finiteness of `u` on `Ω`. -/
theorem ae_lt_top_of_phiExtModular_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict Ω))
    (hfin : phiExtModular μ Ω φ u < ⊤) :
    ∀ᵐ x ∂(μ.restrict Ω), u x < ⊤ := by
  have hm : AEMeasurable (fun x ↦ phiExt φ x (u x)) (μ.restrict Ω) :=
    aemeasurable_phiExt_comp hφ hΩ hu
  filter_upwards [ae_lt_top' hm hfin.ne, ae_restrict_mem hΩ] with x hx_top hxΩ
  by_contra! htop
  rw [top_le_iff] at htop
  rw [htop, hφ.phiExt_top hxΩ] at hx_top
  exact lt_irrefl ⊤ hx_top

/-- Finite Luxemburg quasi-norm implies a.e. finiteness of `u` on `Ω`. -/
theorem ae_lt_top_of_ePhiNormExt_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict Ω))
    (hfin : ePhiNormExt μ Ω φ u < ⊤) :
    ∀ᵐ x ∂(μ.restrict Ω), u x < ⊤ := by
  simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hfin
  obtain ⟨lam, hlam0, hmod, _⟩ := hfin
  have hae := ae_lt_top_of_phiExtModular_lt_top hφ hΩ (hu.div_const _)
    (hmod.trans_lt ENNReal.one_lt_top)
  filter_upwards [hae] with x hx
  have heq : u x = (lam : ℝ≥0∞) * (u x / (lam : ℝ≥0∞)) :=
    (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hlam0.ne') ENNReal.coe_ne_top).symm
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx

end ModularAndNorm

section ConvexAndSurrogateProperties

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise lower semicontinuity of `phiExt ψ x` for convex left-continuous `ψ ∈ Φ_c(Ω)`. -/
private lemma phiExt_le_liminf_of_convex {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) {x : α} (hx : x ∈ Ω) (g : ℕ → ℝ≥0∞) :
    phiExt ψ x (liminf g atTop) ≤ liminf (fun n ↦ phiExt ψ x (g n)) atTop := by
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have hwitness : ∃ v < liminf g atTop, ∀ w, v < w → b' ≤ phiExt ψ x w := by
    cases hlim : liminf g atTop with
    | top =>
      rw [hlim, hψ.isWeakPhiFunctionOnWith.phiExt_top hx] at hb'
      obtain ⟨r, hr⟩ := ((hψ.isWeakPhiFunctionOnWith.tendsto_top hx).eventually
        (Ioi_mem_nhds hb')).exists
      refine ⟨(r : ℝ≥0∞), ENNReal.coe_lt_top, fun w hw ↦ ?_⟩
      exact hr.le.trans (hψ.isWeakPhiFunctionOnWith.phiExt_coe hx r ▸ phiExt_mono ψ x hw.le)
    | coe t =>
      have ht0 : 0 < t := pos_iff_ne_zero.2 fun h ↦ by
        rw [hlim, h, ENNReal.coe_zero, phiExt_zero, hψ.1.map_zero hx] at hb'
        exact (not_lt_zero hb').elim
      have hb'' : b' < ψ x t := by
        simpa only [hlim, hψ.isWeakPhiFunctionOnWith.phiExt_coe hx t] using hb'
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
        (hψ.continuousWithinAt_Iic hx t (Ioi_mem_nhds hb''))
      let s : ℝ≥0 := t - ⟨ε / 2, by positivity⟩
      have hst : s < t := tsub_lt_self ht0 (half_pos hε)
      have hs_mem : s ∈ Metric.ball t ε ∩ Iic t := by
        refine ⟨Metric.mem_ball.2 ?_, hst.le⟩
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hst.le)), neg_sub]
        have hsub : (t : ℝ) - ε / 2 ≤ (s : ℝ) := by
          have h1 : t ≤ s + ⟨ε / 2, by positivity⟩ := le_tsub_add
          have h1' : (t : ℝ) ≤ (s : ℝ) + ε / 2 := by exact_mod_cast h1
          exact sub_le_iff_le_add.2 h1'
        linarith
      have hbs : b' < ψ x s := hball hs_mem
      refine ⟨(s : ℝ≥0∞), ENNReal.coe_lt_coe.2 hst, fun w hw ↦ ?_⟩
      exact hbs.le.trans (hψ.isWeakPhiFunctionOnWith.phiExt_coe hx s ▸ phiExt_mono ψ x hw.le)
  obtain ⟨v, hv_lt, hv_prop⟩ := hwitness
  have hev : ∀ᶠ n in atTop, v < g n :=
    eventually_lt_of_lt_liminf hv_lt (by isBoundedDefault)
  exact hbb'.trans_le (le_liminf_of_le (by isBoundedDefault)
    (hev.mono fun n hn ↦ hv_prop (g n) hn))

/-- For a convex left-continuous $\Phi$-function `ψ ∈ Φ_c(Ω)`, the norm bound
`‖u‖_ψ ≤ c` (`0 < c`) is equivalent to `ρ_ψ(u / c) ≤ 1`. -/
theorem ePhiNormExt_le_coe_iff_of_convex {μ : Measure α} {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) (hΩ : MeasurableSet Ω) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) {c : ℝ≥0} (hc : 0 < c) :
    ePhiNormExt μ Ω ψ u ≤ (c : ℝ≥0∞) ↔
      phiExtModular μ Ω ψ (fun x ↦ u x / (c : ℝ≥0∞)) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ hint)⟩
  let cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n : ℕ, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hcSeq_anti : Antitone cSeq := fun m n hmn ↦ mul_le_mul_of_nonneg_left
    (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
    bot_le
  have hseq_le : ∀ n : ℕ, phiExtModular μ Ω ψ (fun x ↦ u x / (cSeq n : ℝ≥0∞)) ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, _, hd_int, hdc⟩ := hlt
    refine (phiExtModular_mono_ae (Eventually.of_forall fun x ↦ ?_)).trans hd_int
    exact ENNReal.div_le_div_left hdc.le (u x)
  have hm : ∀ n : ℕ, AEMeasurable (fun x ↦ phiExt ψ x (u x / (cSeq n : ℝ≥0∞))) (μ.restrict Ω) :=
    fun n ↦ aemeasurable_phiExt_comp hψ.1 hΩ (hu.div_const _)
  have hmono : ∀ᵐ x ∂(μ.restrict Ω),
      Monotone (fun n ↦ phiExt ψ x (u x / (cSeq n : ℝ≥0∞))) := by
    filter_upwards [ae_restrict_mem hΩ] with x _ m n hmn
    exact phiExt_mono ψ x (ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 (hcSeq_anti hmn)) (u x))
  have hcSeq_lim : Tendsto cSeq atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [cSeq, one_div] using h1
  have hsup : ∀ᵐ x ∂(μ.restrict Ω),
      (⨆ n : ℕ, phiExt ψ x (u x / (cSeq n : ℝ≥0∞))) = phiExt ψ x (u x / (c : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    cases hux : u x with
    | top =>
      simp only [ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, hψ.1.phiExt_top hx, ciSup_const]
    | coe r =>
      have hdiv_tend : Tendsto (fun n ↦ r / cSeq n) atTop (𝓝[≤] (r / c)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div hcSeq_lim hc.ne')
          (Eventually.of_forall fun n ↦
            div_le_div_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ r) hc (hc_lt n).le)
      have hphi_tend : Tendsto (fun n ↦ ψ x (r / cSeq n)) atTop (𝓝 (ψ x (r / c))) :=
        (hψ.continuousWithinAt_Iic hx (r / c)).tendsto.comp hdiv_tend
      have hmono_r : Monotone (fun n ↦ ψ x (r / cSeq n)) := fun m n hmn ↦
        hψ.1.monotone hx
          (div_le_div_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ r)
            (hc.trans (hc_lt n)) (hcSeq_anti hmn))
      have hsup_nn : (⨆ n : ℕ, ψ x (r / cSeq n)) = ψ x (r / c) :=
        tendsto_nhds_unique (tendsto_atTop_ciSup hmono_r ⟨ψ x (r / c), by
          rintro _ ⟨n, rfl⟩
          exact hψ.1.monotone hx
            (div_le_div_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ r) hc (hc_lt n).le)⟩)
          hphi_tend
      have hcongr_n : (fun n ↦ phiExt ψ x ((r : ℝ≥0∞) / (cSeq n : ℝ≥0∞))) =
          fun n ↦ ψ x (r / cSeq n) := by
        funext n
        rw [← ENNReal.coe_div (hc.trans (hc_lt n)).ne', hψ.1.phiExt_coe hx]
      rw [hcongr_n, hsup_nn, ← ENNReal.coe_div hc.ne', hψ.1.phiExt_coe hx]
  have hmct := lintegral_iSup' hm hmono
  calc phiExtModular μ Ω ψ (fun x ↦ u x / (c : ℝ≥0∞))
      = ∫⁻ x in Ω, ⨆ n : ℕ, phiExt ψ x (u x / (cSeq n : ℝ≥0∞)) ∂μ :=
        (lintegral_congr_ae hsup).symm
    _ = ⨆ n : ℕ, phiExtModular μ Ω ψ (fun x ↦ u x / (cSeq n : ℝ≥0∞)) := hmct
    _ ≤ 1 := iSup_le hseq_le

/-- Unit-ball modular characterization `‖u‖_ψ ≤ 1 ↔ ρ_ψ(u) ≤ 1` for `ψ ∈ Φ_c(Ω)`. -/
theorem ePhiNormExt_le_one_iff_of_convex {μ : Measure α} {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) (hΩ : MeasurableSet Ω) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) :
    ePhiNormExt μ Ω ψ u ≤ 1 ↔ phiExtModular μ Ω ψ u ≤ 1 := by
  simpa [phiExtModular_def] using ePhiNormExt_le_coe_iff_of_convex hψ hΩ hu zero_lt_one

/-- **Nullity characterization (`(P1)`)** for any weak $\Phi$-function `φ ∈ Φ_w(Ω)`:
`ePhiNormExt μ Ω φ u = 0 ↔ u =ᵐ[μ.restrict Ω] 0`. -/
theorem ePhiNormExt_eq_zero_iff {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ u = 0 ↔ u =ᵐ[μ.restrict Ω] 0 := by
  constructor
  · intro h0
    have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
    have hmod_le : ∀ c : ℝ≥0, 0 < c →
        phiExtModular μ Ω φ (fun x ↦ u x / (c : ℝ≥0∞)) ≤ 1 := by
      intro c hc
      have hlt : ePhiNormExt μ Ω φ u < (c : ℝ≥0∞) := h0 ▸ ENNReal.coe_pos.2 hc
      simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hlt
      obtain ⟨lam, _, hmod, hlc⟩ := hlt
      refine (phiExtModular_mono_ae (Eventually.of_forall fun x ↦ ?_)).trans hmod
      exact ENNReal.div_le_div_left hlc.le (u x)
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → (μ.restrict Ω) {x | (ε : ℝ≥0∞) ≤ u x} = 0 := by
      intro ε hε
      let Ak : ℕ → Set α := fun k ↦ Ω ∩ {x | (ε : ℝ≥0∞) ≤ u x ∧ 1 ≤ φ x (k : ℝ≥0)}
      have hcov : Ω ∩ {x | (ε : ℝ≥0∞) ≤ u x} ⊆ ⋃ k : ℕ, Ak k := by
        intro x ⟨hxΩ, hxu⟩
        obtain ⟨M, hM⟩ := ((hφ.tendsto_top hxΩ).eventually
          (Ioi_mem_nhds (show (1 : ℝ≥0∞) < ⊤ from ENNReal.one_lt_top))).exists
        obtain ⟨K, hK⟩ := exists_nat_ge M
        exact mem_iUnion.2 ⟨K, hxΩ, hxu,
          hM.le.trans (hφ.monotone hxΩ (by exact_mod_cast hK : M ≤ (K : ℝ≥0)))⟩
      have hAk_zero : ∀ k : ℕ, (μ.restrict Ω) (Ak k) = 0 := by
        intro k
        rcases eq_or_ne k 0 with rfl | hk0
        · have hsub : Ak 0 ⊆ ∅ := fun x ⟨hxΩ, _, hk1⟩ ↦ by
            simp only [Nat.cast_zero, hφ.map_zero hxΩ] at hk1
            exact (zero_lt_one.not_ge hk1).elim
          exact measure_mono_null hsub (by simp)
        · let k' : ℝ≥0 := k
          have hk_pos : 0 < k' := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
          have hM_bound : ∀ M : ℕ, 1 ≤ M →
              ((M : ℝ≥0∞) / (L : ℝ≥0∞)) * (μ.restrict Ω) (Ak k) ≤ 1 := by
            intro M hM1
            let M' : ℝ≥0 := M
            have hM_pos : 0 < M' := Nat.cast_pos.2 (zero_lt_one.trans_le hM1)
            let c : ℝ≥0 := ε / (M' * k')
            have hc0 : 0 < c := div_pos hε (mul_pos hM_pos hk_pos)
            have hmod := hmod_le c hc0
            have hsub : Ak k ⊆
                {x | ((M : ℝ≥0∞) / (L : ℝ≥0∞)) ≤ phiExt φ x (u x / (c : ℝ≥0∞))} := by
              intro x ⟨hxΩ, hxu, hx1⟩
              have hMk_le : ((M' * k' : ℝ≥0) : ℝ≥0∞) ≤ u x / (c : ℝ≥0∞) := by
                have hdiv : ε / c = M' * k' := by
                  dsimp [c]; field_simp [hM_pos.ne', hk_pos.ne']
                calc ((M' * k' : ℝ≥0) : ℝ≥0∞)
                    = (ε : ℝ≥0∞) / (c : ℝ≥0∞) := by rw [← ENNReal.coe_div hc0.ne', hdiv]
                  _ ≤ u x / (c : ℝ≥0∞) := ENNReal.div_le_div_right hxu _
              have hinc := hφ.aInc_one hxΩ hk_pos (le_mul_of_one_le_left hk_pos.le
                (Nat.one_le_cast.2 hM1 : (1 : ℝ≥0) ≤ M'))
              have hk0' : (k' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hk_pos.ne'
              have hMk0' : ((M' * k' : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
                ENNReal.coe_ne_zero.2 (mul_pos hM_pos hk_pos).ne'
              have hL0' : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hL0.ne'
              have hdiv1 : (k' : ℝ≥0∞)⁻¹ ≤ φ x k' / (k' : ℝ≥0∞) := by
                simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hx1 zero_le
              have hchain := hdiv1.trans hinc
              have hval : ((M : ℝ≥0∞) / (L : ℝ≥0∞)) ≤ φ x (M' * k') := by
                rw [ENNReal.div_le_iff hL0' ENNReal.coe_ne_top]
                calc (M : ℝ≥0∞) = (M' : ℝ≥0∞) := rfl
                  _ = ((M' : ℝ≥0∞) * (k' : ℝ≥0∞)) * (k' : ℝ≥0∞)⁻¹ := by
                      rw [mul_assoc, ENNReal.mul_inv_cancel hk0' ENNReal.coe_ne_top, mul_one]
                  _ ≤ ((M' : ℝ≥0∞) * (k' : ℝ≥0∞)) *
                        ((L : ℝ≥0∞) * (φ x (M' * k') / ((M' * k' : ℝ≥0) : ℝ≥0∞))) :=
                      mul_le_mul_of_nonneg_left hchain zero_le
                  _ = (φ x (M' * k') *
                        (((M' * k' : ℝ≥0) : ℝ≥0∞)⁻¹ * ((M' * k' : ℝ≥0) : ℝ≥0∞))) *
                        (L : ℝ≥0∞) := by
                      rw [ENNReal.coe_mul, div_eq_mul_inv]; ring
                  _ = φ x (M' * k') * (L : ℝ≥0∞) := by
                      rw [ENNReal.inv_mul_cancel hMk0' ENNReal.coe_ne_top, mul_one]
              refine hval.trans ?_
              rw [← hφ.phiExt_coe hxΩ (M' * k')]
              exact phiExt_mono φ x hMk_le
            have hm_phi : AEMeasurable (fun x ↦ phiExt φ x (u x / (c : ℝ≥0∞))) (μ.restrict Ω) :=
              aemeasurable_phiExt_comp hφ hΩ (hu.div_const _)
            exact ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
              (mul_meas_ge_le_lintegral₀ hm_phi _)).trans hmod
          by_contra hpos
          obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧
              1 < ((M : ℝ≥0∞) / (L : ℝ≥0∞)) * (μ.restrict Ω) (Ak k) := by
            rcases eq_or_ne ((μ.restrict Ω) (Ak k)) ⊤ with htop | hfin
            · exact ⟨1, le_rfl, by
                rw [htop, ENNReal.mul_top (ENNReal.div_pos (by simp) ENNReal.coe_ne_top).ne']
                exact ENNReal.one_lt_top⟩
            · lift (μ.restrict Ω) (Ak k) to ℝ≥0 using hfin with m
              have hm0 : 0 < m := pos_iff_ne_zero.2 (by exact_mod_cast hpos)
              obtain ⟨M, hM⟩ := exists_nat_gt (2 * L / m : ℝ)
              refine ⟨max 1 M, le_max_left _ _, ?_⟩
              have hM_nn : 2 * L / m < ((max 1 M : ℕ) : ℝ≥0) := by
                rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
                  NNReal.coe_natCast]
                exact hM.trans_le (Nat.cast_le.2 (le_max_right 1 M))
              have hcalc : (1 : ℝ≥0∞) < (((max 1 M : ℕ) : ℝ≥0) / L * m : ℝ≥0) := by
                rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
                calc (1 : ℝ≥0) < 2 := by norm_num
                  _ = ((2 * L / m : ℝ≥0) / L) * m := by field_simp [hL0.ne', hm0.ne']
                  _ < (((max 1 M : ℕ) : ℝ≥0) / L) * m :=
                      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hM_nn hL0) hm0
              refine hcalc.trans_eq ?_
              rw [ENNReal.coe_mul, ENNReal.coe_div hL0.ne', ENNReal.coe_natCast]
          exact hM.2.not_ge (hM_bound M hM.1)
      have hres_eq : (μ.restrict Ω) {x | (ε : ℝ≥0∞) ≤ u x} =
          (μ.restrict Ω) (Ω ∩ {x | (ε : ℝ≥0∞) ≤ u x}) := by
        rw [Measure.restrict_apply' hΩ, Measure.restrict_apply' hΩ, Set.inter_comm Ω,
          Set.inter_assoc, Set.inter_self]
      rw [hres_eq]
      exact measure_mono_null hcov (measure_iUnion_null hAk_zero)
    have hae : ∀ᵐ x ∂(μ.restrict Ω), ∀ n : ℕ, u x < (1 / ((n : ℝ≥0) + 1) : ℝ≥0) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    exact le_antisymm
      (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
        (ENNReal.tendsto_coe.2 tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ (hx n).le)
      zero_le
  · intro hae
    have heq : ePhiNormExt μ Ω φ u = ePhiNormExt μ Ω φ 0 := ePhiNormExt_congr_ae hae
    rw [heq, ePhiNormExt_zero hφ hΩ]

/-- Nullity characterization of `ePhiNorm`: `ePhiNorm μ Ω φ f = 0 ↔ ∀ᵐ x, ‖f x‖ = 0`. -/
theorem ePhiNorm_eq_zero_iff {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f : α → E} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    ePhiNorm μ Ω φ f = 0 ↔ ∀ᵐ x ∂(μ.restrict Ω), ‖f x‖ = 0 := by
  rw [ePhiNorm_def, ePhiNormExt_eq_zero_iff hφ hΩ hf.eNorm]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  change ‖f x‖ₑ = 0 ↔ ‖f x‖ = 0
  rw [← ofReal_norm, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ le_antisymm h (norm_nonneg _), fun h ↦ h.le⟩

/-- Nullity characterization of `ePhiNorm` in a normed group:
`ePhiNorm μ Ω φ f = 0 ↔ f =ᵐ[μ.restrict Ω] 0`. -/
theorem ePhiNorm_eq_zero_iff_ae_eq_zero {E : Type*} [NormedAddCommGroup E] {μ : Measure α}
    {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f : α → E} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    ePhiNorm μ Ω φ f = 0 ↔ f =ᵐ[μ.restrict Ω] 0 := by
  rw [ePhiNorm_eq_zero_iff hφ hΩ hf]
  simp only [norm_eq_zero, Filter.EventuallyEq, Pi.zero_apply]

/-- Exact triangle inequality for `ePhiNormExt` when `ψ ∈ Φ_c(Ω)` is convex left-continuous. -/
theorem ePhiNormExt_add_le_of_convex {μ : Measure α} {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) (hΩ : MeasurableSet Ω) {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) (hv : AEMeasurable v (μ.restrict Ω)) :
    ePhiNormExt μ Ω ψ (u + v) ≤ ePhiNormExt μ Ω ψ u + ePhiNormExt μ Ω ψ v := by
  rcases eq_or_ne (ePhiNormExt μ Ω ψ u) ⊤ with hutop | hufin
  · simp [hutop]
  rcases eq_or_ne (ePhiNormExt μ Ω ψ v) ⊤ with hvtop | hvfin
  · simp [hvtop]
  rcases eq_or_ne (ePhiNormExt μ Ω ψ u) 0 with hu0 | hu0
  · have hae : u =ᵐ[μ.restrict Ω] 0 := (ePhiNormExt_eq_zero_iff hψ.1 hΩ hu).1 hu0
    have huv : u + v =ᵐ[μ.restrict Ω] v := hae.mono fun x hx ↦ by simp [hx]
    rw [ePhiNormExt_congr_ae huv, hu0, zero_add]
  rcases eq_or_ne (ePhiNormExt μ Ω ψ v) 0 with hv0 | hv0
  · have hae : v =ᵐ[μ.restrict Ω] 0 := (ePhiNormExt_eq_zero_iff hψ.1 hΩ hv).1 hv0
    have huv : u + v =ᵐ[μ.restrict Ω] u := hae.mono fun x hx ↦ by simp [hx]
    rw [ePhiNormExt_congr_ae huv, hv0, add_zero]
  lift ePhiNormExt μ Ω ψ u to ℝ≥0 using hufin with a ha
  lift ePhiNormExt μ Ω ψ v to ℝ≥0 using hvfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hu0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hv0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, ePhiNormExt_le_coe_iff_of_convex hψ hΩ (hu.add hv) hab0]
  have hint_u : phiExtModular μ Ω ψ (fun x ↦ u x / (a : ℝ≥0∞)) ≤ 1 :=
    (ePhiNormExt_le_coe_iff_of_convex hψ hΩ hu ha0).1 ha.symm.le
  have hint_v : phiExtModular μ Ω ψ (fun x ↦ v x / (b : ℝ≥0∞)) ≤ 1 :=
    (ePhiNormExt_le_coe_iff_of_convex hψ hΩ hv hb0).1 hb.symm.le
  have hu_lt : ∀ᵐ x ∂(μ.restrict Ω), u x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hψ.1 hΩ hu (ha ▸ ENNReal.coe_lt_top)
  have hv_lt : ∀ᵐ x ∂(μ.restrict Ω), v x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hψ.1 hΩ hv (hb ▸ ENNReal.coe_lt_top)
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab0.ne']
  have hpt : (fun x ↦ phiExt ψ x ((u + v) x / ((a + b : ℝ≥0) : ℝ≥0∞))) ≤ᵐ[μ.restrict Ω]
      fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * phiExt ψ x (u x / (a : ℝ≥0∞)) +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * phiExt ψ x (v x / (b : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem hΩ, hu_lt, hv_lt] with x hx hux hvx
    lift u x to ℝ≥0 using hux.ne with u₀ hu₀
    lift v x to ℝ≥0 using hvx.ne with v₀ hv₀
    have hsum : (u + v) x / ((a + b : ℝ≥0) : ℝ≥0∞) =
        (((a / (a + b)) * (u₀ / a) + (b / (a + b)) * (v₀ / b) : ℝ≥0) : ℝ≥0∞) := by
      rw [Pi.add_apply, ← hu₀, ← hv₀, ← ENNReal.coe_add, ← ENNReal.coe_div hab0.ne']
      congr 1; field_simp [ha0.ne', hb0.ne', hab0.ne']
    rw [hsum, ← ENNReal.coe_div ha0.ne', ← ENNReal.coe_div hb0.ne',
      hψ.1.phiExt_coe hx, hψ.1.phiExt_coe hx, hψ.1.phiExt_coe hx]
    exact hψ.convex_le hx ht
  have hm_u : AEMeasurable
      (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * phiExt ψ x (u x / (a : ℝ≥0∞)))
      (μ.restrict Ω) :=
    (aemeasurable_phiExt_comp hψ.1 hΩ (hu.div_const _)).const_mul _
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hm_u, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (add_le_add (mul_le_mul_of_nonneg_left hint_u zero_le)
    (mul_le_mul_of_nonneg_left hint_v zero_le)).trans_eq
    (by rw [mul_one, mul_one, ← ENNReal.coe_add, ht, ENNReal.coe_one])

/-- Fatou's lemma for `ePhiNormExt` with respect to a convex left-continuous $\Phi$-function
`ψ ∈ Φ_c(Ω)`. -/
theorem ePhiNormExt_liminf_le_of_convex {μ : Measure α} {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) (hΩ : MeasurableSet Ω) {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) (μ.restrict Ω)) :
    ePhiNormExt μ Ω ψ (fun x ↦ liminf (fun n ↦ f n x) atTop) ≤
      liminf (fun n ↦ ePhiNormExt μ Ω ψ (f n)) atTop := by
  let M : ℝ≥0∞ := liminf (fun n ↦ ePhiNormExt μ Ω ψ (f n)) atTop
  change ePhiNormExt μ Ω ψ _ ≤ M
  rcases eq_or_ne M ⊤ with hM | hM
  · simp [hM]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let c : ℝ≥0 := M.toNNReal + ε
  have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le hε
  have hMc : M < (c : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hM, ENNReal.coe_add, ENNReal.coe_toNNReal hM]
    exact ENNReal.lt_add_right hM (ENNReal.coe_ne_zero.2 hε.ne')
  have hfreq : ∃ᶠ n in atTop, ePhiNormExt μ Ω ψ (f n) < (c : ℝ≥0∞) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hMc
  obtain ⟨σ, hσ_mono, hσ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hmod_sub : ∀ k : ℕ, phiExtModular μ Ω ψ (fun x ↦ f (σ k) x / (c : ℝ≥0∞)) ≤ 1 := fun k ↦
    (ePhiNormExt_le_coe_iff_of_convex hψ hΩ (hf (σ k)) hc).1 (hσ_lt k).le
  have hpt : (fun x ↦ phiExt ψ x ((liminf (fun n ↦ f n x) atTop) / (c : ℝ≥0∞))) ≤ᵐ[μ.restrict Ω]
      fun x ↦ liminf (fun k ↦ phiExt ψ x (f (σ k) x / (c : ℝ≥0∞))) atTop := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    have h1 : liminf (fun n ↦ f n x) atTop ≤ liminf (fun k ↦ f (σ k) x) atTop :=
      hσ_mono.tendsto_atTop.liminf_le_liminf_comp
    have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
    have h2 : (liminf (fun k ↦ f (σ k) x) atTop) / (c : ℝ≥0∞) ≤
        liminf (fun k ↦ f (σ k) x / (c : ℝ≥0∞)) atTop := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
      refine le_of_forall_lt fun u hu ↦ ?_
      obtain ⟨v, huv, hv_lim⟩ := exists_between hu
      have hev_v : ∀ᶠ k in atTop, v < f (σ k) x :=
        eventually_lt_of_lt_liminf hv_lim (by isBoundedDefault)
      have hdiv_le_v : v / (c : ℝ≥0∞) ≤ liminf (fun k ↦ f (σ k) x / (c : ℝ≥0∞)) atTop :=
        le_liminf_of_le (by isBoundedDefault)
          (hev_v.mono fun k hk ↦ ENNReal.div_le_div_right hk.le _)
      exact huv.trans_le ((ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)).1
        hdiv_le_v)
    exact (phiExt_mono ψ x ((ENNReal.div_le_div_right h1 _).trans h2)).trans
      (phiExt_le_liminf_of_convex hψ hx _)
  have hm_sub : ∀ k : ℕ, AEMeasurable (fun x ↦ phiExt ψ x (f (σ k) x / (c : ℝ≥0∞)))
      (μ.restrict Ω) := fun k ↦ aemeasurable_phiExt_comp hψ.1 hΩ ((hf (σ k)).div_const _)
  have hmod_lim :
      phiExtModular μ Ω ψ (fun x ↦ (liminf (fun n ↦ f n x) atTop) / (c : ℝ≥0∞)) ≤ 1 :=
    calc phiExtModular μ Ω ψ (fun x ↦ (liminf (fun n ↦ f n x) atTop) / (c : ℝ≥0∞))
        ≤ ∫⁻ x in Ω, liminf (fun k ↦ phiExt ψ x (f (σ k) x / (c : ℝ≥0∞))) atTop ∂μ :=
          lintegral_mono_ae hpt
      _ ≤ liminf (fun k ↦ phiExtModular μ Ω ψ (fun x ↦ f (σ k) x / (c : ℝ≥0∞))) atTop :=
          lintegral_liminf_le' hm_sub
      _ ≤ 1 := liminf_le_of_frequently_le' (Frequently.of_forall hmod_sub)
  have hlim_meas : AEMeasurable (fun x ↦ liminf (fun n ↦ f n x) atTop) (μ.restrict Ω) :=
    AEMeasurable.liminf hf
  exact ((ePhiNormExt_le_coe_iff_of_convex hψ hΩ hlim_meas hc).2 hmod_lim).trans_eq
    (by rw [ENNReal.coe_add, ENNReal.coe_toNNReal hM])

/-- Countable subadditivity of `ePhiNormExt` for a convex left-continuous $\Phi$-function
`ψ ∈ Φ_c(Ω)`. -/
theorem ePhiNormExt_tsum_le_of_convex {μ : Measure α} {Ω : Set α} {ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : IsConvexPhiFunctionOn Ω ψ) (hΩ : MeasurableSet Ω) {u : ℕ → α → ℝ≥0∞}
    (hu : ∀ i : ℕ, AEMeasurable (u i) (μ.restrict Ω)) :
    ePhiNormExt μ Ω ψ (fun x ↦ ∑' i : ℕ, u i x) ≤ ∑' i : ℕ, ePhiNormExt μ Ω ψ (u i) := by
  let S : ℕ → α → ℝ≥0∞ := fun n x ↦ ∑ i ∈ Finset.range n, u i x
  have hS_meas : ∀ n : ℕ, AEMeasurable (S n) (μ.restrict Ω) := fun n ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hu i
  have hS_norm : ∀ n : ℕ,
      ePhiNormExt μ Ω ψ (S n) ≤ ∑ i ∈ Finset.range n, ePhiNormExt μ Ω ψ (u i) := by
    intro n
    induction n with
    | zero =>
      have hz : S 0 = 0 := funext fun _ ↦ Finset.sum_empty
      rw [hz, ePhiNormExt_zero hψ.1 hΩ, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      have hsplit : S (n + 1) = S n + u n := by
        funext x; simp [S, Finset.sum_range_succ]
      rw [hsplit, Finset.sum_range_succ]
      exact (ePhiNormExt_add_le_of_convex hψ hΩ (hS_meas n) (hu n)).trans (add_le_add ih le_rfl)
  have hlim_eq : (fun x ↦ ∑' i : ℕ, u i x) = fun x ↦ liminf (fun n ↦ S n x) atTop := by
    funext x
    exact (ENNReal.tendsto_nat_tsum (fun i ↦ u i x)).liminf_eq.symm
  rw [hlim_eq]
  refine (ePhiNormExt_liminf_le_of_convex hψ hΩ hS_meas).trans ?_
  calc liminf (fun n ↦ ePhiNormExt μ Ω ψ (S n)) atTop
      ≤ liminf (fun n ↦ ∑ i ∈ Finset.range n, ePhiNormExt μ Ω ψ (u i)) atTop :=
        liminf_le_liminf (Eventually.of_forall hS_norm) (by isBoundedDefault) (by isBoundedDefault)
    _ = ∑' i : ℕ, ePhiNormExt μ Ω ψ (u i) :=
        (ENNReal.tendsto_nat_tsum (fun i ↦ ePhiNormExt μ Ω ψ (u i))).liminf_eq

private lemma ePhiNormExt_le_mul_of_phiExt_div_le {μ : Measure α} {Ω : Set α}
    {φ ψ : α → ℝ≥0 → ℝ≥0∞} (hΩ : MeasurableSet Ω) {c : ℝ≥0} (hc : 0 < c)
    (hpt : ∀ x ∈ Ω, ∀ v : ℝ≥0∞, phiExt φ x (v / (c : ℝ≥0∞)) ≤ phiExt ψ x v)
    (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ u ≤ (c : ℝ≥0∞) * ePhiNormExt μ Ω ψ u := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
  rw [← ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top, ePhiNormExt_def, ePhiNormExt_def]
  refine le_iInf₂ fun lam hlam ↦ le_iInf fun hmod ↦ ?_
  have hmod' : phiExtModular μ Ω φ (fun x ↦ u x / ((c * lam : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
    have heq : (fun x ↦ u x / ((c * lam : ℝ≥0) : ℝ≥0∞)) =
        fun x ↦ (u x / (lam : ℝ≥0∞)) / (c : ℝ≥0∞) := by
      funext x
      rw [ENNReal.coe_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
      ring
    rw [heq]
    refine (lintegral_mono_ae ?_).trans hmod
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hpt x hx _
  exact (mul_le_mul_of_nonneg_left (iInf₂_le_of_le (c * lam) (mul_pos hc hlam)
    (iInf_le _ hmod')) zero_le).trans_eq (by
      rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul])

/-- Lower norm comparison between equivalent generalized $\Phi$-functions (`PhiEquivOn Ω φ ψ`)
vanishing at `0`. -/
theorem PhiEquivOn.ePhiNormExt_le {μ : Measure α} {Ω : Set α} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (heq : PhiEquivOn Ω φ ψ) (hΩ : MeasurableSet Ω) (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    (u : α → ℝ≥0∞) :
    ∃ M : ℝ≥0, 1 ≤ M ∧ ePhiNormExt μ Ω φ u ≤ (M : ℝ≥0∞) * ePhiNormExt μ Ω ψ u := by
  obtain ⟨M, hM1, hbound⟩ := heq
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hM0' : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hM0.ne'
  refine ⟨M, hM1, ePhiNormExt_le_mul_of_phiExt_div_le hΩ hM0 (fun x hx v ↦ ?_) u⟩
  rw [phiExt_apply, phiExt_apply]
  refine iSup₂_le fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [hzero x hx]; exact bot_le
  · have hMr : ((M * r : ℝ≥0) : ℝ≥0∞) ≤ v := by
      rw [ENNReal.coe_mul, mul_comm]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hM0') (Or.inl ENNReal.coe_ne_top)).1 hr
    exact (hbound x hx r (pos_iff_ne_zero.2 hr0)).2.trans (le_iSup₂_of_le (M * r) hMr le_rfl)

/-- Comparison with the canonical convex surrogate (`‖u‖_φ ≤ 2 * ‖u‖_ψ`). -/
theorem ePhiNormExt_le_two_mul_convexSurrogate {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ u ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) u := by
  simpa using ePhiNormExt_le_mul_of_phiExt_div_le hΩ two_pos (fun x hx v ↦ by
    rw [phiExt_apply, phiExt_apply]
    refine iSup₂_le fun r hr ↦ ?_
    have h2r : ((2 * r : ℝ≥0) : ℝ≥0∞) ≤ v := by
      rw [ENNReal.coe_mul, mul_comm]
      exact (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).1 hr
    have hle : φ x r ≤ convexSurrogatePhi φ x (2 * r) := by
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ≥0) ≠ 0)] using
        le_convexSurrogatePhi hφ hx (2 * r)
    exact hle.trans (le_iSup₂_of_le (2 * r) h2r le_rfl)) u

/-- Upper comparison with the canonical convex surrogate (`‖u‖_ψ ≤ L * ‖u‖_φ`). -/
theorem ePhiNormExt_convexSurrogate_le {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω (convexSurrogatePhi φ) u ≤ (L : ℝ≥0∞) * ePhiNormExt μ Ω φ u := by
  have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
  have hL0' : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hL0.ne'
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  refine ePhiNormExt_le_mul_of_phiExt_div_le hΩ hL0 (fun x hx v ↦ ?_) u
  rw [phiExt_apply, phiExt_apply]
  refine iSup₂_le fun r hr ↦ ?_
  have hLr : ((L * r : ℝ≥0) : ℝ≥0∞) ≤ v := by
    rw [ENNReal.coe_mul, mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hL0') (Or.inl ENNReal.coe_ne_top)).1 hr
  have hsc : convexSurrogatePhi φ x r ≤
      ((L⁻¹ : ℝ≥0) : ℝ≥0∞) * convexSurrogatePhi φ x (L * r) := by
    have hconv_pt := hconv.convex_le hx (a := L * r) (b := 0)
      (add_tsub_cancel_of_le (inv_le_one_of_one_le₀ hφ.one_le))
    simpa [convexSurrogatePhi_zero, inv_mul_cancel_left₀ hL0.ne'] using hconv_pt
  have hle : convexSurrogatePhi φ x r ≤ φ x (L * r) := calc
    convexSurrogatePhi φ x r ≤ ((L⁻¹ : ℝ≥0) : ℝ≥0∞) * convexSurrogatePhi φ x (L * r) := hsc
    _ = (L : ℝ≥0∞)⁻¹ * convexSurrogatePhi φ x (L * r) := by rw [ENNReal.coe_inv hL0.ne']
    _ ≤ (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * φ x (L * r)) :=
        mul_le_mul_of_nonneg_left (convexSurrogatePhi_le hφ hx (L * r)) bot_le
    _ = φ x (L * r) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL0' ENNReal.coe_ne_top, one_mul]
  exact hle.trans (le_iSup₂_of_le (L * r) hLr le_rfl)

/-- **Countable quasi-triangle inequality** (Harjulehto–Hästö 2019, Corollary 3.2.5) for any weak
$\Phi$-function `φ ∈ Φ_w(Ω)`: `‖∑' i, u i‖_φ ≤ (2 * L) * ∑' i, ‖u i‖_φ`. -/
theorem ePhiNormExt_tsum_le {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {u : ℕ → α → ℝ≥0∞}
    (hu : ∀ i : ℕ, AEMeasurable (u i) (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ (fun x ↦ ∑' i : ℕ, u i x) ≤
      ((2 * L : ℝ≥0) : ℝ≥0∞) * ∑' i : ℕ, ePhiNormExt μ Ω φ (u i) := by
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  calc ePhiNormExt μ Ω φ (fun x ↦ ∑' i : ℕ, u i x)
      ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) (fun x ↦ ∑' i : ℕ, u i x) :=
        ePhiNormExt_le_two_mul_convexSurrogate hφ hΩ _
    _ ≤ 2 * ∑' i : ℕ, ePhiNormExt μ Ω (convexSurrogatePhi φ) (u i) :=
        mul_le_mul_of_nonneg_left (ePhiNormExt_tsum_le_of_convex hconv hΩ hu) bot_le
    _ ≤ 2 * ∑' i : ℕ, (L : ℝ≥0∞) * ePhiNormExt μ Ω φ (u i) :=
        mul_le_mul_of_nonneg_left
          (tsum_le_tsum (fun i ↦ ePhiNormExt_convexSurrogate_le hφ hΩ (u i))) bot_le
    _ = ((2 * L : ℝ≥0) : ℝ≥0∞) * ∑' i : ℕ, ePhiNormExt μ Ω φ (u i) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_ofNat]

/-- Lukáš `(RF)` countable weighted subadditivity bound:
`‖∑' i, u i‖_φ ≤ ∑' i, (2 * L) ^ (i + 1) * ‖u i‖_φ`. -/
theorem ePhiNormExt_tsum_le_pow {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {u : ℕ → α → ℝ≥0∞}
    (hu : ∀ i : ℕ, AEMeasurable (u i) (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ (fun x ↦ ∑' i : ℕ, u i x) ≤
      ∑' i : ℕ, ((2 * L : ℝ≥0) : ℝ≥0∞) ^ (i + 1) * ePhiNormExt μ Ω φ (u i) := by
  refine (ePhiNormExt_tsum_le hφ hΩ hu).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ mul_le_mul_of_nonneg_right ?_ bot_le
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * L : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (one_le_mul one_le_two hφ.one_le)
  calc ((2 * L : ℝ≥0) : ℝ≥0∞) = ((2 * L : ℝ≥0) : ℝ≥0∞) ^ (0 + 1) := by simp
    _ ≤ ((2 * L : ℝ≥0) : ℝ≥0∞) ^ (i + 1) := pow_le_pow_right₀ h1 (Nat.le_add_left 1 i)

/-- Finite-sum quasi-triangle inequality (Harjulehto–Hästö 2019, Corollary 3.2.5). -/
theorem ePhiNormExt_sum_le {ι : Type*} (s : Finset ι) {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : ι → α → ℝ≥0∞} (hu : ∀ i ∈ s, AEMeasurable (u i) (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ (fun x ↦ ∑ i ∈ s, u i x) ≤
      ((2 * L : ℝ≥0) : ℝ≥0∞) * ∑ i ∈ s, ePhiNormExt μ Ω φ (u i) := by
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  have hsum_conv : ePhiNormExt μ Ω (convexSurrogatePhi φ) (fun x ↦ ∑ i ∈ s, u i x) ≤
      ∑ i ∈ s, ePhiNormExt μ Ω (convexSurrogatePhi φ) (u i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun x ↦ ∑ i ∈ (∅ : Finset ι), u i x) = 0 := funext fun _ ↦ Finset.sum_empty
      rw [hz, ePhiNormExt_zero hconv.1 hΩ, Finset.sum_empty]
    | insert a t ha ih =>
      have ha_m : AEMeasurable (u a) (μ.restrict Ω) := hu a (Finset.mem_insert_self a t)
      have ht_m : ∀ i ∈ t, AEMeasurable (u i) (μ.restrict Ω) :=
        fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have hsplit : (fun x ↦ ∑ i ∈ insert a t, u i x) = u a + fun x ↦ ∑ i ∈ t, u i x := by
        funext x; simp [Finset.sum_insert ha]
      rw [hsplit, Finset.sum_insert ha]
      exact (ePhiNormExt_add_le_of_convex hconv hΩ ha_m
        (Finset.aemeasurable_fun_sum t ht_m)).trans (add_le_add le_rfl (ih ht_m))
  calc ePhiNormExt μ Ω φ (fun x ↦ ∑ i ∈ s, u i x)
      ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) (fun x ↦ ∑ i ∈ s, u i x) :=
        ePhiNormExt_le_two_mul_convexSurrogate hφ hΩ _
    _ ≤ 2 * ∑ i ∈ s, ePhiNormExt μ Ω (convexSurrogatePhi φ) (u i) :=
        mul_le_mul_of_nonneg_left hsum_conv bot_le
    _ ≤ 2 * ∑ i ∈ s, (L : ℝ≥0∞) * ePhiNormExt μ Ω φ (u i) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ ePhiNormExt_convexSurrogate_le hφ hΩ (u i)) bot_le
    _ = ((2 * L : ℝ≥0) : ℝ≥0∞) * ∑ i ∈ s, ePhiNormExt μ Ω φ (u i) := by
        rw [← Finset.mul_sum, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_ofNat]

/-- Quasi-triangle inequality for `ePhiNormExt` under any weak $\Phi$-function `φ ∈ Φ_w(Ω)`. -/
theorem ePhiNormExt_add_le {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict Ω)) (hv : AEMeasurable v (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ (u + v) ≤
      ((2 * L : ℝ≥0) : ℝ≥0∞) * (ePhiNormExt μ Ω φ u + ePhiNormExt μ Ω φ v) := by
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  calc ePhiNormExt μ Ω φ (u + v)
      ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) (u + v) :=
        ePhiNormExt_le_two_mul_convexSurrogate hφ hΩ _
    _ ≤ 2 * (ePhiNormExt μ Ω (convexSurrogatePhi φ) u +
          ePhiNormExt μ Ω (convexSurrogatePhi φ) v) :=
        mul_le_mul_of_nonneg_left (ePhiNormExt_add_le_of_convex hconv hΩ hu hv) bot_le
    _ ≤ 2 * ((L : ℝ≥0∞) * ePhiNormExt μ Ω φ u + (L : ℝ≥0∞) * ePhiNormExt μ Ω φ v) :=
        mul_le_mul_of_nonneg_left (add_le_add (ePhiNormExt_convexSurrogate_le hφ hΩ u)
          (ePhiNormExt_convexSurrogate_le hφ hΩ v)) bot_le
    _ = ((2 * L : ℝ≥0) : ℝ≥0∞) * (ePhiNormExt μ Ω φ u + ePhiNormExt μ Ω φ v) := by
        rw [← mul_add, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_ofNat]

/-- Quasi-triangle inequality for `ePhiNorm` on normed-group-valued functions. -/
theorem ePhiNorm_add_le {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f g : α → E} (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    ePhiNorm μ Ω φ (f + g) ≤
      ((2 * L : ℝ≥0) : ℝ≥0∞) * (ePhiNorm μ Ω φ f + ePhiNorm μ Ω φ g) := by
  refine (ePhiNormExt_mono fun x ↦ eNorm_add_le (f x) (g x)).trans ?_
  exact ePhiNormExt_add_le hφ hΩ hf.eNorm hg.eNorm

/-- Fatou's lemma for `ePhiNormExt` under any weak $\Phi$-function `φ ∈ Φ_w(Ω)`. -/
theorem ePhiNormExt_liminf_le {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) (μ.restrict Ω)) :
    ePhiNormExt μ Ω φ (fun x ↦ liminf (fun n ↦ f n x) atTop) ≤
      ((2 * L : ℝ≥0) : ℝ≥0∞) * liminf (fun n ↦ ePhiNormExt μ Ω φ (f n)) atTop := by
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  have hle : liminf (fun n ↦ ePhiNormExt μ Ω (convexSurrogatePhi φ) (f n)) atTop ≤
      (L : ℝ≥0∞) * liminf (fun n ↦ ePhiNormExt μ Ω φ (f n)) atTop := by
    have hpt : (fun n ↦ ePhiNormExt μ Ω (convexSurrogatePhi φ) (f n)) ≤
        fun n ↦ (L : ℝ≥0∞) * ePhiNormExt μ Ω φ (f n) :=
      fun n ↦ ePhiNormExt_convexSurrogate_le hφ hΩ (f n)
    refine (liminf_le_liminf (Eventually.of_forall hpt) (by isBoundedDefault)
      (by isBoundedDefault)).trans ?_
    exact (ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top).le
  calc ePhiNormExt μ Ω φ (fun x ↦ liminf (fun n ↦ f n x) atTop)
      ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) (fun x ↦ liminf (fun n ↦ f n x) atTop) :=
        ePhiNormExt_le_two_mul_convexSurrogate hφ hΩ _
    _ ≤ 2 * liminf (fun n ↦ ePhiNormExt μ Ω (convexSurrogatePhi φ) (f n)) atTop :=
        mul_le_mul_of_nonneg_left (ePhiNormExt_liminf_le_of_convex hconv hΩ hf) bot_le
    _ ≤ 2 * ((L : ℝ≥0∞) * liminf (fun n ↦ ePhiNormExt μ Ω φ (f n)) atTop) :=
        mul_le_mul_of_nonneg_left hle bot_le
    _ = ((2 * L : ℝ≥0) : ℝ≥0∞) * liminf (fun n ↦ ePhiNormExt μ Ω φ (f n)) atTop := by
        rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_ofNat]

end ConvexAndSurrogateProperties

end PaperLib.MeasureTheory.GeneralizedOrlicz
