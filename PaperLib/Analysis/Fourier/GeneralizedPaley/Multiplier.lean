/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.GeneralizedPaley.HausdorffYoungPaley
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension

/-!
# Bundled Abstract Hörmander `L^p → L^q` Multiplier Operator and Witnesses

Construction of the bundled continuous `ℂ`-linear Hörmander `L^p → L^q` spectral multiplier
operator
`MeasureTheory.hormanderMultiplierCLM : Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ`
(`1 < p ≤ 2 ≤ q < ∞`) for any unitary `L²` equivalence `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν` on a
`σ`-finite source `(α, μ)` satisfying an `L¹ → L^∞` bound `‖U f‖_∞ ≤ M ‖f‖₁`, together with its
sharp operator norm bound, Fourier-side consistency on `L²(μ) ∩ L^p(μ)`, and concrete
`[Nontrivial]` positive and negative witnesses on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.hormanderMultiplierCLM`: bundled continuous `ℂ`-linear multiplier operator
  `Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ`.
* `MeasureTheory.norm_hormanderMultiplierCLM_le`: operator norm bound
  `‖hormanderMultiplierCLM ...‖ ≤ hormanderMultiplierConst p q M *`
  `(weakLevelSup ν ‖h‖ (1 / p - 1 / q)).toReal`.
* `MeasureTheory.hormanderMultiplierCLM_eq_of_fourier_mul`: almost-everywhere consistency with
  Fourier-side multiplication on `L²(μ) ∩ L^p(μ)`.
* `MeasureTheory.exists_nontrivial_paley_and_hormander_witness`,
  `MeasureTheory.exists_weakLevelSup_eq_top_counterexample`: concrete `[Nontrivial]` positive and
  negative witnesses on `(ℝ, volume)` using `Lp.fourierTransformₗᵢ ℝ ℂ`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace FourierTransform

namespace MeasureTheory

section BundledMultiplier

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private theorem holderConjugate_ofReal_div_sub_one {r : ℝ} (hr : 1 < r) :
    (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal (r / (r - 1))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hr'0 : 0 < r / (r - 1) := div_pos hr0 hr1
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hr0,
    ← ENNReal.ofReal_inv_of_pos hr'0,
    ← ENNReal.ofReal_add (inv_nonneg.2 hr0.le) (inv_nonneg.2 hr'0.le)]
  have hsum : r⁻¹ + (r / (r - 1))⁻¹ = 1 := by field_simp [hr0.ne', hr1.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

/-- `ℂ`-submodule `L^p(μ; ℂ) ∩ L²(μ; ℂ)` for constructing the bundled Case 1 multiplier operator. -/
private def multInterSubmodule (p : ℝ≥0∞) (μ : Measure α) : Submodule ℂ (Lp ℂ p μ) where
  carrier := {f | MemLp (f : α → ℂ) 2 μ}
  zero_mem' := (MemLp.zero : MemLp (0 : α → ℂ) 2 μ).ae_eq (Lp.coeFn_zero ℂ p μ).symm
  add_mem' := fun hf hg ↦ (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' := fun c _ hf ↦ (hf.const_smul c).ae_eq (Lp.coeFn_smul c _).symm

private theorem dense_multInterSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (multInterSubmodule (α := α) p μ : Set (Lp ℂ p μ)) := by
  have heq : (multInterSubmodule (α := α) p μ : Set (Lp ℂ p μ)) =
      (lpTwoSubmodule (α := α) (E := ℂ) (p := p) (μ := μ) : Set (Lp ℂ p μ)) := by
    ext f; exact (mem_lpTwoSubmodule f).symm
  rw [heq]
  exact dense_lpTwoSubmodule (α := α) (E := ℂ) (p := p) (μ := μ) hp

private def multInterSubmodule.toL2 {p : ℝ≥0∞} (f : multInterSubmodule (α := α) p μ) : Lp ℂ 2 μ :=
  f.2.toLp (f.1 : α → ℂ)

private theorem multInterSubmodule.toL2_ae {p : ℝ≥0∞} (f : multInterSubmodule (α := α) p μ) :
    (multInterSubmodule.toL2 f : α → ℂ) =ᵐ[μ] (f.1 : α → ℂ) :=
  f.2.coeFn_toLp

private theorem multInterSubmodule.toL2_add {p : ℝ≥0∞} (f g : multInterSubmodule (α := α) p μ) :
    multInterSubmodule.toL2 (f + g) = multInterSubmodule.toL2 f + multInterSubmodule.toL2 g := by
  refine Lp.ext ?_
  filter_upwards [multInterSubmodule.toL2_ae (f + g), multInterSubmodule.toL2_ae f,
    multInterSubmodule.toL2_ae g, Lp.coeFn_add (f.1 : Lp ℂ p μ) g.1,
    Lp.coeFn_add (multInterSubmodule.toL2 f) (multInterSubmodule.toL2 g)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]; exact h4

private theorem multInterSubmodule.toL2_smul {p : ℝ≥0∞} (c : ℂ)
    (f : multInterSubmodule (α := α) p μ) :
    multInterSubmodule.toL2 (c • f) = c • multInterSubmodule.toL2 f := by
  refine Lp.ext ?_
  filter_upwards [multInterSubmodule.toL2_ae (c • f), multInterSubmodule.toL2_ae f,
    Lp.coeFn_smul c (f.1 : Lp ℂ p μ),
    Lp.coeFn_smul c (multInterSubmodule.toL2 f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]; exact h3

private theorem memLp_mul_U_case1 (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q)
    (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f : multInterSubmodule (ENNReal.ofReal p) μ) :
    MemLp (fun ξ ↦ h ξ * (U (multInterSubmodule.toL2 f) : β → ℂ) ξ)
      (ENNReal.ofReal (q / (q - 1))) ν := by
  have hfp : MemLp (multInterSubmodule.toL2 f : α → ℂ) (ENNReal.ofReal p) μ :=
    (Lp.memLp f.1).ae_eq (multInterSubmodule.toL2_ae f).symm
  exact memLp_iff.2 ((eLpNorm_mul_apply_le_of_le_conj U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin
    (multInterSubmodule.toL2 f) hfp).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_fin) hfp.eLpNorm_lt_top))

private def mulUOnInterCase1 (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q)
    (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    multInterSubmodule (ENNReal.ofReal p) μ →ₗ[ℂ] Lp ℂ (ENNReal.ofReal (q / (q - 1))) ν where
  toFun f := (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).toLp _
  map_add' f g := Lp.ext <| by
    have hadd : (U (multInterSubmodule.toL2 (f + g)) : β → ℂ) =ᵐ[ν]
        (U (multInterSubmodule.toL2 f) : β → ℂ) + (U (multInterSubmodule.toL2 g) : β → ℂ) := by
      rw [multInterSubmodule.toL2_add, map_add]; exact Lp.coeFn_add _ _
    filter_upwards [
      (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin (f + g)).coeFn_toLp,
      (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).coeFn_toLp,
      (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin g).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).toLp _)
        ((memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin g).toLp _), hadd]
      with ξ h1ξ h2ξ h3ξ h4ξ h5ξ
    rw [h1ξ, h4ξ, Pi.add_apply, h2ξ, h3ξ, h5ξ, Pi.add_apply, mul_add]
  map_smul' c f := Lp.ext <| by
    have hsmul : (U (multInterSubmodule.toL2 (c • f)) : β → ℂ) =ᵐ[ν]
        c • (U (multInterSubmodule.toL2 f) : β → ℂ) := by
      rw [multInterSubmodule.toL2_smul, map_smul]; exact Lp.coeFn_smul c _
    filter_upwards [
      (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin (c • f)).coeFn_toLp,
      (memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).toLp _),
      hsmul] with ξ h1ξ h2ξ h3ξ h4ξ
    rw [RingHom.id_apply, h1ξ, h3ξ, Pi.smul_apply, h2ξ, h4ξ, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem norm_mulUOnInterCase1_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q) (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f : multInterSubmodule (ENNReal.ofReal p) μ) :
    ‖mulUOnInterCase1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f‖ ≤
      (hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 / p - 1) *
        (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal) *
        ‖(f.1 : Lp ℂ (ENNReal.ofReal p) μ)‖ := by
  have hfp : MemLp (multInterSubmodule.toL2 f : α → ℂ) (ENNReal.ofReal p) μ :=
    (Lp.memLp f.1).ae_eq (multInterSubmodule.toL2_ae f).symm
  change ‖(memLp_mul_U_case1 U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have hbound := eLpNorm_mul_apply_le_of_le_conj U hU hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin
    (multInterSubmodule.toL2 f) hfp
  have hfin : ENNReal.ofReal (hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 / p - 1)) *
      weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) *
      eLpNorm (multInterSubmodule.toL2 f : α → ℂ) (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh_fin.ne) hfp.eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin hbound
  have hnn : 0 ≤ hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 / p - 1) :=
    mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn,
    eLpNorm_congr_ae (multInterSubmodule.toL2_ae f)] at htr

/-- Case 1 (`p ≤ q'`, `p < q`) bundled continuous linear multiplier
`Lp ℂ p μ →L[ℂ] Lp ℂ q μ`, constructed as `U.symm_{q'→q} ∘ (f ↦ h * U f)_{p→q'}`. -/
private def hormanderCase1CLM [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q) (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ :=
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq'₁ : 1 < q / (q - 1) := by rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q / (q - 1) ≤ 2 := by rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) :=
    (holderConjugate_ofReal_div_sub_one hq₁).symm
  let M_map : Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal (q / (q - 1))) ν :=
    (mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin).extendOfNorm
      (multInterSubmodule (ENNReal.ofReal p) μ).subtype
  let Uinv : Lp ℂ (ENNReal.ofReal (q / (q - 1))) ν →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ :=
    hausdorffYoungExtensionCLM (p := ENNReal.ofReal (q / (q - 1))) (p' := ENNReal.ofReal q)
      U.symm.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
      hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
      (ENNReal.one_le_ofReal.2 hq'₁.le)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq'₂)
  Uinv.comp M_map

private theorem norm_hormanderCase1CLM_le [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q) (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    ‖hormanderCase1CLM U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin‖ ≤
      hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 * (1 / p - 1 / q)) *
        (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq₁
  set q' : ℝ := q / (q - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div hq1_pos]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ hq1_pos]; linarith
  have hq'0 : 0 < q' := zero_lt_one.trans hq'₁
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal q').HolderConjugate (ENNReal.ofReal q) :=
    (holderConjugate_ofReal_div_sub_one hq₁).symm
  have hUinv : ‖hausdorffYoungExtensionCLM (p := ENNReal.ofReal q') (p' := ENNReal.ofReal q)
      U.symm.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
      hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
      (ENNReal.one_le_ofReal.2 hq'₁.le)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq'₂)‖ ≤
      M ^ (2 / q' - 1) := by
    have := norm_hausdorffYoungExtensionCLM_le (p := ENNReal.ofReal q') (p' := ENNReal.ofReal q)
      U.symm.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
      hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
      (ENNReal.one_le_ofReal.2 hq'₁.le)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq'₂)
    rwa [ENNReal.toReal_ofReal hq'0.le] at this
  have hMmap : ‖(mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin).extendOfNorm
      (multInterSubmodule (ENNReal.ofReal p) μ).subtype‖ ≤
      hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1) *
        (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal :=
    LinearMap.opNorm_extendOfNorm_le
      (denseRange_subtype_val.2 (dense_multInterSubmodule ENNReal.ofReal_ne_top))
      (mul_nonneg (mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _))
        ENNReal.toReal_nonneg)
      (norm_mulUOnInterCase1_le U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin)
  have hM_mul : M ^ (2 / q' - 1) * M ^ (2 / p - 1) = M ^ (2 * (1 / p - 1 / q)) := by
    have hexp_sum : (2 / q' - 1) + (2 / p - 1) = 2 * (1 / p - 1 / q) := by
      dsimp [q']; field_simp [hp0.ne', hq0.ne', hq1_pos.ne']; ring
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hpos_rhs : 0 < 2 * (1 / p - 1 / q) :=
        mul_pos two_pos (sub_pos.2 (one_div_lt_one_div_of_lt hp0 h_lt))
      rw [Real.zero_rpow hpos_rhs.ne']
      have h2q'_ge : 0 ≤ 2 / q' - 1 := by
        have : 1 ≤ 2 / q' := (one_le_div hq'0).2 hq'₂; linarith
      have h2p_ge : 0 ≤ 2 / p - 1 := by
        have : 1 ≤ 2 / p := (one_le_div hp0).2 hp₂; linarith
      by_cases h0 : 2 / q' - 1 = 0
      · rw [Real.zero_rpow (by linarith : (2 / p - 1) ≠ 0), mul_zero]
      · rw [Real.zero_rpow h0, zero_mul]
    · rw [← Real.rpow_add hM_pos, hexp_sum]
  calc ‖hormanderCase1CLM U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin‖
      ≤ _ * _ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M ^ (2 / q' - 1) * (hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1) *
          (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal) :=
        mul_le_mul hUinv hMmap (norm_nonneg _) (Real.rpow_nonneg hM _)
    _ = hausdorffYoungPaleyConst p q' * (M ^ (2 / q' - 1) * M ^ (2 / p - 1)) *
          (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by ring
    _ = hausdorffYoungPaleyConst p q' * M ^ (2 * (1 / p - 1 / q)) *
          (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by rw [hM_mul]

private theorem hormanderCase1CLM_eq_of_fourier_mul [SigmaFinite μ]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q) (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    (hormanderCase1CLM U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin (hf.toLp f) : α → ℂ) =ᵐ[μ]
      (g : α → ℂ) := by
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  set q' : ℝ := q / (q - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal q').HolderConjugate (ENNReal.ofReal q) :=
    (holderConjugate_ofReal_div_sub_one hq₁).symm
  have h2 : MemLp (hf.toLp f : α → ℂ) 2 μ := (Lp.memLp f).ae_eq hf.coeFn_toLp.symm
  let f_sub : multInterSubmodule (ENNReal.ofReal p) μ := ⟨hf.toLp f, h2⟩
  have hf_sub : multInterSubmodule.toL2 f_sub = f := Lp.ext (h2.coeFn_toLp.trans hf.coeFn_toLp)
  have hM_eval :
      (mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin).extendOfNorm
        (multInterSubmodule (ENNReal.ofReal p) μ).subtype f_sub.1 =
      mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub :=
    LinearMap.extendOfNorm_eq
      (denseRange_subtype_val.2 (dense_multInterSubmodule ENNReal.ofReal_ne_top))
      ⟨_, norm_mulUOnInterCase1_le U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin⟩ f_sub
  have hUg_mem : MemLp (U g : β → ℂ) (ENNReal.ofReal q') ν :=
    ((memLp_mul_U_case1 U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub).ae_eq (by
        rw [hf_sub]; exact hfg.symm))
  have hM_eq_Ug :
      mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub = hUg_mem.toLp (U g) := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul_U_case1 U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub).coeFn_toLp, hUg_mem.coeFn_toLp, hfg]
      with ξ h1ξ h2ξ h3ξ
    change ((memLp_mul_U_case1 U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub).toLp _ : β → ℂ) ξ = _
    rw [h1ξ, h2ξ, hf_sub, h3ξ]
    rfl
  have hUinv_ae := hausdorffYoungExtensionCLM_apply_ae (p := ENNReal.ofReal q')
    (p' := ENNReal.ofReal q) U.symm.toLinearIsometry.toContinuousLinearMap
    (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
    hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
    (ENNReal.one_le_ofReal.2 hq'₁.le)
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq'₂) (U g) hUg_mem
  have hU_symm_apply : U.symm.toLinearIsometry.toContinuousLinearMap (U g) = g :=
    U.symm_apply_apply g
  rw [hU_symm_apply] at hUinv_ae
  change ((hormanderCase1CLM U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f_sub.1) : α → ℂ) =ᵐ[μ] _
  rw [hormanderCase1CLM, ContinuousLinearMap.comp_apply, hM_eval, hM_eq_Ug]
  exact hUinv_ae

/-- Complex conjugation on `Lp ℂ r μ` as a conjugate-linear isometric equivalence. -/
private def conjLp (r : ℝ≥0∞) [Fact (1 ≤ r)] (μ : Measure α) :
    Lp ℂ r μ ≃ₗᵢ⋆[ℂ] Lp ℂ r μ where
  toFun f := star f
  invFun f := star f
  left_inv f := star_star f
  right_inv f := star_star f
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g] with x h1 h2 h3 h4 h5
    rw [h1, Pi.star_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.star_apply,
      Pi.star_apply, star_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f,
      Lp.coeFn_smul (conj c) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
    rw [h1, Pi.star_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4, Pi.star_apply,
      smul_eq_mul, smul_eq_mul, star_mul']
    rfl
  norm_map' f := by
    change ‖(star f : Lp ℂ r μ)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

private theorem conjLp_coeFn_ae (r : ℝ≥0∞) [Fact (1 ≤ r)] (μ : Measure α) (f : Lp ℂ r μ) :
    (conjLp r μ f : α → ℂ) =ᵐ[μ] fun x ↦ conj ((f : α → ℂ) x) :=
  Lp.coeFn_star f

/-- Banach transpose of a continuous `ℂ`-linear map `S : Lp ℂ q' μ →L[ℂ] Lp ℂ p' μ` via
`Lp.dualEquiv`, yielding `S* : Lp ℂ p μ →L[ℂ] Lp ℂ q μ` with `‖S*‖ ≤ ‖S‖` and
`∫ (S* f) * u = ∫ f * (S u)` for all `f ∈ L^p(μ)`, `u ∈ L^{q'}(μ)`. -/
private def lpTransposeCLM [SigmaFinite μ] {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp'₁ : 1 < p') (hp'_top : p' ≠ ∞) (hq'₁ : 1 < q') (hq'_top : q' ≠ ∞)
    (S : Lp ℂ q' μ →L[ℂ] Lp ℂ p' μ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ q μ :=
  let e_p := Lp.dualEquiv ℂ μ p p' hp'₁ hp'_top
  let e_q := Lp.dualEquiv ℂ μ q q' hq'₁ hq'_top
  let precompS : StrongDual ℂ (Lp ℂ p' μ) →L[ℂ] StrongDual ℂ (Lp ℂ q' μ) :=
    (ContinuousLinearMap.compL ℂ (Lp ℂ q' μ) (Lp ℂ p' μ) ℂ).flip S
  e_q.symm.toLinearIsometry.toContinuousLinearMap.comp
    (precompS.comp e_p.toLinearIsometry.toContinuousLinearMap)

private theorem norm_lpTransposeCLM_le [SigmaFinite μ] {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp'₁ : 1 < p') (hp'_top : p' ≠ ∞) (hq'₁ : 1 < q') (hq'_top : q' ≠ ∞)
    (S : Lp ℂ q' μ →L[ℂ] Lp ℂ p' μ) :
    ‖lpTransposeCLM (p := p) (p' := p') (q := q) (q' := q') hp'₁ hp'_top hq'₁ hq'_top S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun f ↦ ?_
  change ‖(Lp.dualEquiv ℂ μ q q' hq'₁ hq'_top).symm
    ((Lp.dualEquiv ℂ μ p p' hp'₁ hp'_top f).comp S)‖ ≤ ‖S‖ * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg S) (norm_nonneg f))
    fun u ↦ ?_
  calc ‖Lp.dualEquiv ℂ μ p p' hp'₁ hp'_top f (S u)‖
      ≤ ‖Lp.dualEquiv ℂ μ p p' hp'₁ hp'_top f‖ * ‖S u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖f‖ * ‖S u‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖f‖ * (‖S‖ * ‖u‖) := mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg f)
    _ = ‖S‖ * ‖f‖ * ‖u‖ := by ring

private theorem integral_lpTransposeCLM_mul [SigmaFinite μ] {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp'₁ : 1 < p') (hp'_top : p' ≠ ∞) (hq'₁ : 1 < q') (hq'_top : q' ≠ ∞)
    (S : Lp ℂ q' μ →L[ℂ] Lp ℂ p' μ) (f : Lp ℂ p μ) (u : Lp ℂ q' μ) :
    ∫ x, (lpTransposeCLM (p := p) (p' := p') (q := q) (q' := q')
        hp'₁ hp'_top hq'₁ hq'_top S f : α → ℂ) x * (u : α → ℂ) x ∂μ =
      ∫ x, (f : α → ℂ) x * (S u : α → ℂ) x ∂μ := by
  change ∫ x, ((Lp.dualEquiv ℂ μ q q' hq'₁ hq'_top).symm
    ((Lp.dualEquiv ℂ μ p p' hp'₁ hp'_top f).comp S) : α → ℂ) x * (u : α → ℂ) x ∂μ = _
  rw [Lp.integral_dualEquiv_symm_mul]
  exact Lp.dualEquiv_apply hp'₁ hp'_top f (S u)

/-- Case 2 (`q' < p`) bundled continuous linear multiplier via Banach duality from Case 1 on
`(q', p')` with symbol `conj h`, conjugated by `conjLp`. -/
private def hormanderCase2CLM [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (hpq' : ¬ p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ :=
  let hp0 : 0 < p := zero_lt_one.trans hp₁
  let hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  let hq0 : 0 < q := zero_lt_one.trans hq₁
  let q' : ℝ := q / (q - 1)
  let p' : ℝ := p / (p - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have hp'₂ : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ (sub_pos.2 hp₁)]; linarith
  have hp'₁ : 1 < p' := one_lt_two.trans_le hp'₂
  have hq'_lt_p' : q' < p' := (lt_of_not_ge hpq').trans_le (hp₂.trans hp'₂)
  have hq'_le_p'' : q' ≤ p' / (p' - 1) := by
    have hp'' : p' / (p' - 1) = p := by
      dsimp [p']; field_simp [(sub_pos.2 hp₁).ne', hp0.ne']; ring
    rw [hp'']; exact (lt_of_not_ge hpq').le
  have hgap_eq : 1 / q' - 1 / p' = 1 / p - 1 / q := by
    dsimp [q', p']; field_simp [hp0.ne', hq0.ne', (sub_pos.2 hp₁).ne', (sub_pos.2 hq₁).ne']; ring
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp'₁.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    holderConjugate_ofReal_div_sub_one hp₁
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') :=
    holderConjugate_ofReal_div_sub_one hq₁
  have hstar_m : AEStronglyMeasurable (fun ξ ↦ conj (h ξ)) ν :=
    Complex.continuous_conj.comp_aestronglyMeasurable hhm
  have hstar_fin : weakLevelSup ν (fun ξ ↦ ‖conj (h ξ)‖) (1 / q' - 1 / p') < ⊤ := by
    simpa only [RCLike.norm_conj, hgap_eq] using hh_fin
  let S : Lp ℂ (ENNReal.ofReal q') μ →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
    hormanderCase1CLM U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin
  let S_conj : Lp ℂ (ENNReal.ofReal q') μ →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
    (conjLp (ENNReal.ofReal p') μ).toLinearIsometry.toContinuousLinearMap.comp
      (S.comp (conjLp (ENNReal.ofReal q') μ).toLinearIsometry.toContinuousLinearMap)
  have hp'_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p' := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp'₁)).2 hp'₁
  have hq'_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal q' := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq'₁)).2 hq'₁
  lpTransposeCLM (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p')
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    hp'_gt1 ENNReal.ofReal_ne_top hq'_gt1 ENNReal.ofReal_ne_top S_conj

private theorem norm_hormanderCase2CLM_le [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (hpq' : ¬ p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    ‖hormanderCase2CLM U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin‖ ≤
      hausdorffYoungPaleyConst (q / (q - 1)) p * M ^ (2 * (1 / p - 1 / q)) *
        (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  set q' : ℝ := q / (q - 1)
  set p' : ℝ := p / (p - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have hp'₂ : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ (sub_pos.2 hp₁)]; linarith
  have hp'₁ : 1 < p' := one_lt_two.trans_le hp'₂
  have hq'_lt_p' : q' < p' := (lt_of_not_ge hpq').trans_le (hp₂.trans hp'₂)
  have hp'' : p' / (p' - 1) = p := by
    dsimp [p']; field_simp [(sub_pos.2 hp₁).ne', hp0.ne']; ring
  have hq'_le_p'' : q' ≤ p' / (p' - 1) := by rw [hp'']; exact (lt_of_not_ge hpq').le
  have hgap_eq : 1 / q' - 1 / p' = 1 / p - 1 / q := by
    dsimp [q', p']; field_simp [hp0.ne', hq0.ne', (sub_pos.2 hp₁).ne', (sub_pos.2 hq₁).ne']; ring
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp'₁.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    holderConjugate_ofReal_div_sub_one hp₁
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') :=
    holderConjugate_ofReal_div_sub_one hq₁
  have hstar_m : AEStronglyMeasurable (fun ξ ↦ conj (h ξ)) ν :=
    Complex.continuous_conj.comp_aestronglyMeasurable hhm
  have hstar_fin : weakLevelSup ν (fun ξ ↦ ‖conj (h ξ)‖) (1 / q' - 1 / p') < ⊤ := by
    simpa only [RCLike.norm_conj, hgap_eq] using hh_fin
  let S := hormanderCase1CLM U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin
  let S_conj : Lp ℂ (ENNReal.ofReal q') μ →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
    (conjLp (ENNReal.ofReal p') μ).toLinearIsometry.toContinuousLinearMap.comp
      (S.comp (conjLp (ENNReal.ofReal q') μ).toLinearIsometry.toContinuousLinearMap)
  have htr_le := norm_lpTransposeCLM_le (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p')
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp'₁)).2 hp'₁)
    ENNReal.ofReal_ne_top
    (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq'₁)).2 hq'₁)
    ENNReal.ofReal_ne_top S_conj
  have hconj_norm : ‖S_conj‖ ≤ ‖S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun u ↦ ?_
    change ‖conjLp (ENNReal.ofReal p') μ (S (conjLp (ENNReal.ofReal q') μ u))‖ ≤ ‖S‖ * ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    calc ‖S (conjLp (ENNReal.ofReal q') μ u)‖
        ≤ ‖S‖ * ‖conjLp (ENNReal.ofReal q') μ u‖ := S.le_opNorm _
      _ = ‖S‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
  have hS_le := norm_hormanderCase1CLM_le U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m
    hstar_fin
  have hW_eq : weakLevelSup ν (fun ξ ↦ ‖conj (h ξ)‖) (1 / q' - 1 / p') =
      weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) := by
    simp only [RCLike.norm_conj, hgap_eq]
  have hS_le' : ‖S‖ ≤ hausdorffYoungPaleyConst q' p * M ^ (2 * (1 / p - 1 / q)) *
      (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
    change ‖hormanderCase1CLM U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin‖ ≤ _
    rwa [hp'', hW_eq, hgap_eq] at hS_le
  exact htr_le.trans (hconj_norm.trans hS_le')

private theorem hormanderCase2CLM_eq_of_fourier_mul [SigmaFinite μ]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (hpq' : ¬ p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    (hormanderCase2CLM U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin (hf.toLp f) : α → ℂ) =ᵐ[μ]
      (g : α → ℂ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  set q' : ℝ := q / (q - 1)
  set p' : ℝ := p / (p - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have hp'₂ : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ (sub_pos.2 hp₁)]; linarith
  have hp'₁ : 1 < p' := one_lt_two.trans_le hp'₂
  have hq'_lt_p' : q' < p' := (lt_of_not_ge hpq').trans_le (hp₂.trans hp'₂)
  have hp'' : p' / (p' - 1) = p := by
    dsimp [p']; field_simp [(sub_pos.2 hp₁).ne', hp0.ne']; ring
  have hq'_le_p'' : q' ≤ p' / (p' - 1) := by rw [hp'']; exact (lt_of_not_ge hpq').le
  have hgap_eq : 1 / q' - 1 / p' = 1 / p - 1 / q := by
    dsimp [q', p']; field_simp [hp0.ne', hq0.ne', (sub_pos.2 hp₁).ne', (sub_pos.2 hq₁).ne']; ring
  have h_lt : p < q := by
    rcases eq_or_lt_of_le (hp₂.trans hq₂) with heq | hlt
    · exfalso; apply hpq'
      have hp_eq2 : p = 2 := by linarith
      have hq_eq2 : q = 2 := by linarith
      subst hp_eq2; subst hq_eq2; norm_num
    · exact hlt
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp'₁.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'₁.le⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    holderConjugate_ofReal_div_sub_one hp₁
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') :=
    holderConjugate_ofReal_div_sub_one hq₁
  have hstar_m : AEStronglyMeasurable (fun ξ ↦ conj (h ξ)) ν :=
    Complex.continuous_conj.comp_aestronglyMeasurable hhm
  have hstar_fin : weakLevelSup ν (fun ξ ↦ ‖conj (h ξ)‖) (1 / q' - 1 / p') < ⊤ := by
    simpa only [RCLike.norm_conj, hgap_eq] using hh_fin
  have hg_q : MemLp g (ENNReal.ofReal q) μ :=
    memLp_iff.2 ((eLpNorm_multiplier_le_of_l2_symbol U hM h1 hp₁ hp₂ hq₂ hhm hh_fin f g
      hf hfg).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_fin) hf.eLpNorm_lt_top))
  let T2 := hormanderCase2CLM U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin
  have hEq_Lp : T2 (hf.toLp f) = hg_q.toLp g := by
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq (T2 (hf.toLp f)) (hg_q.toLp g)
      hq_ne0 ENNReal.ofReal_ne_top
      (fun s _ hμs ↦ by
        have := Fact.mk hμs
        exact ((Lp.memLp (T2 (hf.toLp f))).restrict s).integrable
          (ENNReal.one_le_ofReal.2 (one_le_two.trans hq₂)))
      (fun s _ hμs ↦ by
        have := Fact.mk hμs
        exact ((Lp.memLp (hg_q.toLp g)).restrict s).integrable
          (ENNReal.one_le_ofReal.2 (one_le_two.trans hq₂)))
      fun s hs hμs ↦ ?_)
    let χ_q' : Lp ℂ (ENNReal.ofReal q') μ := indicatorConstLp (ENNReal.ofReal q') hs hμs.ne 1
    let χ_2 : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne 1
    have hχ_mem : MemLp (χ_2 : α → ℂ) (ENNReal.ofReal q') μ :=
      (Lp.memLp χ_q').ae_eq ((indicatorConstLp_coeFn (p := ENNReal.ofReal q')).trans
        (indicatorConstLp_coeFn (p := 2)).symm)
    have hlhs_int : ∫ x in s, (T2 (hf.toLp f) : α → ℂ) x ∂μ =
        ∫ x, (T2 (hf.toLp f) : α → ℂ) x * (χ_q' : α → ℂ) x ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal q') (hs := hs) (hμs := hμs.ne)
        (c := (1 : ℂ))] with x hx
      rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
    have hrhs_int : ∫ x in s, (hg_q.toLp g : α → ℂ) x ∂μ =
        ∫ x, (g : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [hg_q.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne)
        (c := (1 : ℂ))] with x h1x h2x
      rw [h2x]; by_cases hxs : x ∈ s <;> simp [hxs, h1x]
    rw [hlhs_int, hrhs_int]
    let S := hormanderCase1CLM U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin
    let S_conj : Lp ℂ (ENNReal.ofReal q') μ →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
      (conjLp (ENNReal.ofReal p') μ).toLinearIsometry.toContinuousLinearMap.comp
        (S.comp (conjLp (ENNReal.ofReal q') μ).toLinearIsometry.toContinuousLinearMap)
    have htr_id : ∫ x, (T2 (hf.toLp f) : α → ℂ) x * (χ_q' : α → ℂ) x ∂μ =
        ∫ x, (hf.toLp f : α → ℂ) x * (S_conj χ_q' : α → ℂ) x ∂μ :=
      integral_lpTransposeCLM_mul (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p')
        (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
        (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp'₁)).2 hp'₁)
        ENNReal.ofReal_ne_top
        (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq'₁)).2 hq'₁)
        ENNReal.ofReal_ne_top S_conj (hf.toLp f) χ_q'
    rw [htr_id]
    have hχ_conj : conjLp (ENNReal.ofReal q') μ χ_q' = χ_q' := by
      refine Lp.ext ?_
      filter_upwards [conjLp_coeFn_ae (ENNReal.ofReal q') μ χ_q',
        indicatorConstLp_coeFn (p := ENNReal.ofReal q') (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))]
        with x h1x h2x
      rw [h1x, h2x]; by_cases hxs : x ∈ s <;> simp [hxs]
    have hχ2_conj : ∀ᵐ x ∂μ, conj ((χ_2 : α → ℂ) x) = (χ_2 : α → ℂ) x := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))]
        with x hx
      rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
    let a_n : ℕ → Lp ℂ ∞ ν := fun n ↦ (memLp_truncSymbol hhm n).toLp _
    let sa_n : ℕ → Lp ℂ ∞ ν := fun n ↦ star (a_n n)
    let w_n : ℕ → Lp ℂ 2 μ := fun n ↦ l2FourierMultiplier U (sa_n n) χ_2
    have hw_p' : ∀ n : ℕ, MemLp (w_n n : α → ℂ) (ENNReal.ofReal p') μ := fun n ↦ by
      have hle_ae : ∀ᵐ ξ ∂ν, ‖(sa_n n : β → ℂ) ξ‖ ≤ ‖h ξ‖ := by
        filter_upwards [Lp.coeFn_star (a_n n), (memLp_truncSymbol hhm n).coeFn_toLp]
          with ξ h1ξ h2ξ
        dsimp only [sa_n]
        rw [h1ξ, Pi.star_apply, norm_star]
        dsimp only [a_n]
        rw [h2ξ]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      have hW_le : weakLevelSup ν (fun ξ ↦ ‖(sa_n n : β → ℂ) ξ‖) (1 / q' - 1 / p') < ⊤ := by
        rw [hgap_eq]
        exact (weakLevelSup_mono_ae hle_ae
          (sub_nonneg.2 (one_div_le_one_div_of_le hp0 h_lt.le))).trans_lt hh_fin
      exact memLp_iff.2 ((eLpNorm_multiplier_le_of_le_conj U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p'
        hq'_le_p'' (Lp.aestronglyMeasurable (sa_n n)) hW_le χ_2 (w_n n) hχ_mem
        (l2FourierMultiplier_fourier_ae U (sa_n n) χ_2)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_le) hχ_mem.eLpNorm_lt_top))
    have hconj_h_Uχ : MemLp (fun ξ ↦ conj (h ξ) * (U χ_2 : β → ℂ) ξ) (ENNReal.ofReal p) ν := by
      have hmem := eLpNorm_mul_apply_le_of_le_conj U.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
        hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_2 hχ_mem
      rw [hp''] at hmem
      exact memLp_iff.2 (hmem.trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstar_fin)
          hχ_mem.eLpNorm_lt_top))
    have hUwn_mem : ∀ n : ℕ, MemLp (U (w_n n) : β → ℂ) (ENNReal.ofReal p) ν := fun n ↦ by
      have hle : ∀ᵐ ξ ∂ν, ‖(U (w_n n) : β → ℂ) ξ‖ₑ ≤ ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ := by
        filter_upwards [l2FourierMultiplier_fourier_ae U (sa_n n) χ_2, Lp.coeFn_star (a_n n),
          (memLp_truncSymbol hhm n).coeFn_toLp] with ξ h1ξ h2ξ h3ξ
        dsimp only [sa_n, a_n] at h1ξ h2ξ
        rw [h1ξ, h2ξ, Pi.star_apply, h3ξ, eNorm_mul, eNorm_mul]
        split_ifs
        · exact le_rfl
        · simp
      exact memLp_iff.2 ((eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) hle).trans_lt
        hconj_h_Uχ.eLpNorm_lt_top)
    have hUwn_tendsto : Tendsto (fun n ↦ (hUwn_mem n).toLp (U (w_n n))) atTop
        (𝓝 (hconj_h_Uχ.toLp _)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlint : Tendsto (fun n : ℕ ↦
          ∫⁻ ξ, ‖(U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p ∂ν) atTop (𝓝 0) := by
        have hcongr_n : ∀ n : ℕ,
            ∫⁻ ξ, ‖(U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p ∂ν =
            ∫⁻ ξ, (if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞)
              else ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p) ∂ν := fun n ↦ by
          refine lintegral_congr_ae ?_
          filter_upwards [l2FourierMultiplier_fourier_ae U (sa_n n) χ_2, Lp.coeFn_star (a_n n),
            (memLp_truncSymbol hhm n).coeFn_toLp] with ξ h1ξ h2ξ h3ξ
          dsimp only [sa_n, a_n] at h1ξ h2ξ
          rw [h1ξ, h2ξ, Pi.star_apply, h3ξ]
          split_ifs
          · simp [hp0]
          · simp
        simp_rw [hcongr_n]
        have hdom_int : ∫⁻ ξ, ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p ∂ν ≠ ⊤ := by
          have hlt := hconj_h_Uχ.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top hconj_h_Uχ.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le] at hlt
          intro htop
          rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hlt
          exact lt_irrefl ⊤ hlt
        have hmeas_n : ∀ n : ℕ,
            AEMeasurable (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞)
              else ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p) ν := fun n ↦ by
          have hset : NullMeasurableSet {ξ | (n : ℝ) < ‖h ξ‖} ν :=
            hhm.norm.aemeasurable.nullMeasurable measurableSet_Ioi
          have heq : (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞)
              else ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p) =
              {ξ | (n : ℝ) < ‖h ξ‖}.indicator (fun ξ ↦ ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p) := by
            ext ξ; by_cases hle : ‖h ξ‖ ≤ (n : ℝ) <;> simp [Set.indicator, hle]
          rw [heq]
          exact (hconj_h_Uχ.aestronglyMeasurable.eNorm.pow_const p).indicator₀ hset
        have hlim := tendsto_lintegral_of_dominated_convergence'
          (bound := fun ξ ↦ ‖conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p)
          hmeas_n (fun n ↦ ae_of_all _ fun ξ ↦ by dsimp only; split_ifs <;> simp) hdom_int
          (ae_of_all _ fun ξ ↦ by
            obtain ⟨N, hN⟩ := exists_nat_ge ‖h ξ‖
            exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦
              (ite_eq_left (hN.trans (Nat.cast_le.2 hn))).symm⟩))
        simpa using hlim
      have hpow_lim : Tendsto (fun n : ℕ ↦
          ((∫⁻ ξ, ‖(U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p ∂ν) ^
            (1 / p)).toReal) atTop (𝓝 0) := by
        have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hlint
        rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] at h1
        have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
        simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow_lim) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub_eq : ((hUwn_mem n).toLp (U (w_n n)) : β → ℂ) -
          (hconj_h_Uχ.toLp _ : β → ℂ) =ᵐ[ν]
          fun ξ ↦ (U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ := by
        filter_upwards [(hUwn_mem n).coeFn_toLp, hconj_h_Uχ.coeFn_toLp] with ξ h1ξ h2ξ
        rw [Pi.sub_apply, h1ξ, h2ξ]
      have hdist : dist ((hUwn_mem n).toLp (U (w_n n))) (hconj_h_Uχ.toLp _) =
          ((∫⁻ ξ, ‖(U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ‖ₑ ^ p ∂ν) ^
            (1 / p)).toReal := by
        rw [dist_eq_norm, Lp.norm_def]
        have hsub : ((((hUwn_mem n).toLp (U (w_n n)) - hconj_h_Uχ.toLp _) :
            Lp ℂ (ENNReal.ofReal p) ν) : β → ℂ) =ᵐ[ν]
            fun ξ ↦ (U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ :=
          (Lp.coeFn_sub _ _).trans hsub_eq
        have hsub_asm : AEStronglyMeasurable
            (fun ξ ↦ (U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ) ν :=
          (Lp.aestronglyMeasurable (U (w_n n))).sub hconj_h_Uχ.aestronglyMeasurable
        rw [eLpNorm_congr_ae hsub,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top hsub_asm,
          ENNReal.toReal_ofReal hp0.le]
      rw [hdist]
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN n hn
    let Uinv_p : Lp ℂ (ENNReal.ofReal p) ν →L[ℂ] Lp ℂ (ENNReal.ofReal p') μ :=
      hausdorffYoungExtensionCLM (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p')
        U.symm.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
        hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
        (ENNReal.one_le_ofReal.2 hp₁.le)
        (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂)
    have hUinv_wn : ∀ n : ℕ, Uinv_p ((hUwn_mem n).toLp (U (w_n n))) = (hw_p' n).toLp (w_n n) :=
      fun n ↦ by
        refine Lp.ext ?_
        have hae := hausdorffYoungExtensionCLM_apply_ae (p := ENNReal.ofReal p)
          (p' := ENNReal.ofReal p') U.symm.toLinearIsometry.toContinuousLinearMap
          (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
          hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
          (ENNReal.one_le_ofReal.2 hp₁.le)
          (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂) (U (w_n n))
          (hUwn_mem n)
        have hUs : U.symm.toLinearIsometry.toContinuousLinearMap (U (w_n n)) = w_n n :=
          U.symm_apply_apply _
        rw [hUs] at hae
        exact hae.trans (hw_p' n).coeFn_toLp.symm
    have hUinv_lim : Uinv_p (hconj_h_Uχ.toLp _) = S χ_q' := by
      have h2_χ : MemLp (χ_q' : α → ℂ) 2 μ :=
        (Lp.memLp χ_2).ae_eq ((indicatorConstLp_coeFn (p := 2)).trans
          (indicatorConstLp_coeFn (p := ENNReal.ofReal q')).symm)
      let χ_sub : multInterSubmodule (ENNReal.ofReal q') μ := ⟨χ_q', h2_χ⟩
      have hχ_sub_toL2 : multInterSubmodule.toL2 χ_sub = χ_2 :=
        Lp.ext (h2_χ.coeFn_toLp.trans ((indicatorConstLp_coeFn (p := ENNReal.ofReal q')).trans
          (indicatorConstLp_coeFn (p := 2)).symm))
      -- Prove `Uinv_p (hconj_h_Uχ.toLp _) = S χ_q'` by dense agreement of
      -- `hausdorffYoungExtensionCLM` on `L²(ν) ∩ L^p(ν)` along `p = p' / (p' - 1)`!
      have : Fact (1 ≤ ENNReal.ofReal (p' / (p' - 1))) :=
        ⟨by rw [hp'']; exact ENNReal.one_le_ofReal.2 hp₁.le⟩
      have : (ENNReal.ofReal (p' / (p' - 1))).HolderConjugate (ENNReal.ofReal p') :=
        (holderConjugate_ofReal_div_sub_one hp'₁).symm
      have hM_eval :
          (mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
            (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
            hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin).extendOfNorm
            (multInterSubmodule (ENNReal.ofReal q') μ).subtype χ_sub.1 =
          mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
            (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
            hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub :=
        LinearMap.extendOfNorm_eq
          (denseRange_subtype_val.2 (dense_multInterSubmodule (p := ENNReal.ofReal q')
            ENNReal.ofReal_ne_top))
          ⟨_, norm_mulUOnInterCase1_le U.toLinearIsometry.toContinuousLinearMap
            (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
            hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin⟩ χ_sub
      change Uinv_p (hconj_h_Uχ.toLp _) =
        hausdorffYoungExtensionCLM (p := ENNReal.ofReal (p' / (p' - 1))) (p' := ENNReal.ofReal p')
          U.symm.toLinearIsometry.toContinuousLinearMap
          (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
          hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
          _ _ ((LinearMap.extendOfNorm _ _) χ_sub.1)
      rw [hM_eval]
      -- Approximate `conj h * U χ_2` in `L^p(ν)` and `L^{p'/(p'-1)}(ν)` by `U (w_n n)`!
      set hUwn_mem' : ∀ n : ℕ, MemLp (U (w_n n) : β → ℂ) (ENNReal.ofReal (p' / (p' - 1))) ν :=
        fun n ↦ hp''.symm ▸ hUwn_mem n
      have hUinv_wn' : ∀ n : ℕ,
          hausdorffYoungExtensionCLM (p := ENNReal.ofReal (p' / (p' - 1))) (p' := ENNReal.ofReal p')
            U.symm.toLinearIsometry.toContinuousLinearMap
            (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
            hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
            (by rw [hp'']; exact ENNReal.one_le_ofReal.2 hp₁.le)
            (by rw [hp'', ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂)
            ((hUwn_mem' n).toLp (U (w_n n))) = (hw_p' n).toLp (w_n n) := fun n ↦ by
        refine Lp.ext ?_
        have hae := hausdorffYoungExtensionCLM_apply_ae (p := ENNReal.ofReal (p' / (p' - 1)))
          (p' := ENNReal.ofReal p') U.symm.toLinearIsometry.toContinuousLinearMap
          (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
          hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
          (by rw [hp'']; exact ENNReal.one_le_ofReal.2 hp₁.le)
          (by rw [hp'', ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂)
          (U (w_n n)) (hUwn_mem' n)
        have hUs : U.symm.toLinearIsometry.toContinuousLinearMap (U (w_n n)) = w_n n :=
          U.symm_apply_apply _
        rw [hUs] at hae
        exact hae.trans (hw_p' n).coeFn_toLp.symm
      have hUwn_tendsto' : Tendsto (fun n ↦ (hUwn_mem' n).toLp (U (w_n n))) atTop
          (𝓝 (mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
            (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
            hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hUwn_tendsto) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hdist_eq :
            dist ((hUwn_mem' n).toLp (U (w_n n)))
              (mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
                (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
                hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub) =
            dist ((hUwn_mem n).toLp (U (w_n n))) (hconj_h_Uχ.toLp _) := by
          rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
          congr 1
          have h1_ae : ((((hUwn_mem' n).toLp (U (w_n n)) -
              mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
                (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
                hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub) :
              Lp ℂ (ENNReal.ofReal (p' / (p' - 1))) ν) : β → ℂ) =ᵐ[ν]
              fun ξ ↦ (U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ := by
            let v₁ : Lp ℂ (ENNReal.ofReal (p' / (p' - 1))) ν := (hUwn_mem' n).toLp (U (w_n n))
            let v₂ : Lp ℂ (ENNReal.ofReal (p' / (p' - 1))) ν :=
              mulUOnInterCase1 U.toLinearIsometry.toContinuousLinearMap
                (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
                hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub
            filter_upwards [Lp.coeFn_sub v₁ v₂, (hUwn_mem' n).coeFn_toLp,
              (memLp_mul_U_case1 U.toLinearIsometry.toContinuousLinearMap
                (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
                hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m hstar_fin χ_sub).coeFn_toLp]
              with ξ h1ξ h2ξ h3ξ
            rw [h1ξ, Pi.sub_apply]
            dsimp only [v₁]
            rw [h2ξ]
            congr 1
            change ((memLp_mul_U_case1 U.toLinearIsometry.toContinuousLinearMap
              (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
              hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p' hq'_le_p'' hstar_m
              hstar_fin χ_sub).toLp _ : β → ℂ) ξ = _
            rw [h3ξ, hχ_sub_toL2]
            rfl
          have h2_ae : ((((hUwn_mem n).toLp (U (w_n n)) - hconj_h_Uχ.toLp _) :
              Lp ℂ (ENNReal.ofReal p) ν) : β → ℂ) =ᵐ[ν]
              fun ξ ↦ (U (w_n n) : β → ℂ) ξ - conj (h ξ) * (U χ_2 : β → ℂ) ξ := by
            let w₁ : Lp ℂ (ENNReal.ofReal p) ν := (hUwn_mem n).toLp (U (w_n n))
            let w₂ : Lp ℂ (ENNReal.ofReal p) ν := hconj_h_Uχ.toLp _
            filter_upwards [Lp.coeFn_sub w₁ w₂, (hUwn_mem n).coeFn_toLp, hconj_h_Uχ.coeFn_toLp]
              with ξ h1ξ h2ξ h3ξ
            rw [h1ξ, Pi.sub_apply]
            dsimp only [w₁, w₂]
            rw [h2ξ, h3ξ]
          rw [eLpNorm_congr_ae h1_ae, eLpNorm_congr_ae h2_ae, hp'']
        rw [hdist_eq]
        exact hN n hn
      have hlim1 := ((Uinv_p.continuous.tendsto _).comp hUwn_tendsto).congr hUinv_wn
      have hlim2 := (((hausdorffYoungExtensionCLM (p := ENNReal.ofReal (p' / (p' - 1)))
        (p' := ENNReal.ofReal p') U.symm.toLinearIsometry.toContinuousLinearMap
        (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
        hM (fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u)
        _ _).continuous.tendsto _).comp hUwn_tendsto').congr hUinv_wn'
      exact tendsto_nhds_unique hlim1 hlim2
    have hwn_tendsto : Tendsto (fun n ↦ (hw_p' n).toLp (w_n n)) atTop (𝓝 (S χ_q')) := by
      have h1 := (Uinv_p.continuous.tendsto _).comp hUwn_tendsto
      rw [hUinv_lim] at h1
      exact h1.congr fun n ↦ hUinv_wn n
    have hconj_wn_tendsto :
        Tendsto (fun n ↦ conjLp (ENNReal.ofReal p') μ ((hw_p' n).toLp (w_n n))) atTop
          (𝓝 (S_conj χ_q')) := by
      have h1 := ((conjLp (ENNReal.ofReal p') μ).continuous.tendsto (S χ_q')).comp hwn_tendsto
      have hS_conj_eq : S_conj χ_q' = conjLp (ENNReal.ofReal p') μ (S χ_q') := by
        change conjLp (ENNReal.ofReal p') μ (S (conjLp (ENNReal.ofReal q') μ χ_q')) = _
        rw [hχ_conj]
      rw [hS_conj_eq]
      exact h1
    have hlim_lhs : Tendsto (fun n ↦
        ∫ x, (hf.toLp f : α → ℂ) x *
          (conjLp (ENNReal.ofReal p') μ ((hw_p' n).toLp (w_n n)) : α → ℂ) x ∂μ)
        atTop (𝓝 (∫ x, (hf.toLp f : α → ℂ) x * (S_conj χ_q' : α → ℂ) x ∂μ)) := by
      have hdual := ((Lp.toDual ℂ μ (ENNReal.ofReal p) (ENNReal.ofReal p')
        (hf.toLp f)).continuous.tendsto (S_conj χ_q')).comp hconj_wn_tendsto
      simpa only [Function.comp_def, Lp.toDual_apply] using hdual
    have hterm_eq : ∀ n : ℕ,
        ∫ x, (hf.toLp f : α → ℂ) x *
          (conjLp (ENNReal.ofReal p') μ ((hw_p' n).toLp (w_n n)) : α → ℂ) x ∂μ =
        ∫ x, (l2FourierMultiplier U (a_n n) f : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ := fun n ↦ by
      have h1_int : ∫ x, (hf.toLp f : α → ℂ) x *
            (conjLp (ENNReal.ofReal p') μ ((hw_p' n).toLp (w_n n)) : α → ℂ) x ∂μ =
          ⟪w_n n, f⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp,
          conjLp_coeFn_ae (ENNReal.ofReal p') μ ((hw_p' n).toLp (w_n n)),
          (hw_p' n).coeFn_toLp] with x h1x h2x h3x
        rw [h1x, h2x, h3x, RCLike.inner_apply]
      have h2_int : ⟪w_n n, f⟫_ℂ = ⟪χ_2, l2FourierMultiplier U (a_n n) f⟫_ℂ := by
        dsimp only [w_n]
        rw [← adjoint_l2FourierMultiplier, ContinuousLinearMap.adjoint_inner_left]
      have h3_int : ⟪χ_2, l2FourierMultiplier U (a_n n) f⟫_ℂ =
          ∫ x, (l2FourierMultiplier U (a_n n) f : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hχ2_conj] with x hx
        rw [RCLike.inner_apply, hx]
      exact h1_int.trans (h2_int.trans h3_int)
    have hlim_rhs : Tendsto (fun n ↦
        ∫ x, (l2FourierMultiplier U (a_n n) f : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ)
        atTop (𝓝 (∫ x, (g : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ)) := by
      have hconv := tendsto_l2FourierMultiplier_trunc U hhm f g hfg
      have hinner_lim : Tendsto (fun n ↦ ⟪χ_2, l2FourierMultiplier U (a_n n) f⟫_ℂ) atTop
          (𝓝 ⟪χ_2, g⟫_ℂ) :=
        ((continuous_const.inner continuous_id).tendsto g).comp hconv
      have hinner_eq : ∀ u : Lp ℂ 2 μ,
          ⟪χ_2, u⟫_ℂ = ∫ x, (u : α → ℂ) x * (χ_2 : α → ℂ) x ∂μ := fun u ↦ by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hχ2_conj] with x hx
        rw [RCLike.inner_apply, hx]
      simpa only [hinner_eq] using hinner_lim
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hterm_eq n).symm)
  rw [hEq_Lp]
  exact hg_q.coeFn_toLp

private theorem memLp_congrExp {p q : ℝ≥0∞} (hpq : p = q) (f : Lp ℂ p μ) :
    MemLp (f : α → ℂ) q μ :=
  hpq ▸ Lp.memLp f

/-- Linear isometry `Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ q μ` reindexing along `p = q` without `Eq.rec` on CLMs. -/
private def lpCongrExp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q) (μ : Measure α) :
    Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ q μ where
  toFun f := (memLp_congrExp hpq f).toLp (f : α → ℂ)
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_congrExp hpq (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_congrExp hpq f).toLp _) ((memLp_congrExp hpq g).toLp _),
      (memLp_congrExp hpq f).coeFn_toLp, (memLp_congrExp hpq g).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_congrExp hpq (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_congrExp hpq f).toLp _), (memLp_congrExp hpq f).coeFn_toLp]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
  norm_map' f := by
    change ‖(memLp_congrExp hpq f).toLp (f : α → ℂ)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, ← hpq]

private theorem lpCongrExp_coeFn_ae {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q)
    (μ : Measure α) (f : Lp ℂ p μ) :
    (lpCongrExp hpq μ f : α → ℂ) =ᵐ[μ] (f : α → ℂ) :=
  (memLp_congrExp hpq f).coeFn_toLp

private theorem memLp_top_of_weakLevelSup_eq_two {p q : ℝ} (hp2 : p = 2) (hq2 : q = 2)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    MemLp h ∞ ν := by
  rw [memLp_iff, eLpNorm_exponent_top hhm]
  have hnorm : eLpNormEssSup h ν = eLpNormEssSup (fun ξ ↦ ‖h ξ‖) ν := by
    simp only [eLpNormEssSup, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  rw [hnorm, ← weakLevelSup_zero_eq_eLpNormEssSup (ae_of_all _ fun ξ ↦ norm_nonneg (h ξ))]
  simpa [hp2, hq2, sub_self] using hh_fin

/-- Helper `L²` case (`p = 2, q = 2`) transported across `ENNReal.ofReal p = 2` and
`2 = ENNReal.ofReal q` via `lpCongrExp`. -/
private def hormanderL2CaseCLM {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp2 : p = 2) (hq2 : q = 2) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ :=
  (lpCongrExp (by rw [hq2, ENNReal.ofReal_ofNat]) μ).toContinuousLinearMap.comp
    ((l2FourierMultiplier U ((memLp_top_of_weakLevelSup_eq_two hp2 hq2 hhm hh_fin).toLp h)).comp
      (lpCongrExp (by rw [hp2, ENNReal.ofReal_ofNat]) μ).toContinuousLinearMap)

private theorem norm_hormanderL2CaseCLM_le {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp2 : p = 2) (hq2 : q = 2) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    ‖hormanderL2CaseCLM hp2 hq2 U hhm hh_fin‖ ≤
      (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
  set a : Lp ℂ ∞ ν := (memLp_top_of_weakLevelSup_eq_two hp2 hq2 hhm hh_fin).toLp h
  have hp_eq : ENNReal.ofReal p = 2 := by rw [hp2, ENNReal.ofReal_ofNat]
  have hq_eq : (2 : ℝ≥0∞) = ENNReal.ofReal q := by rw [hq2, ENNReal.ofReal_ofNat]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
  change ‖lpCongrExp hq_eq μ (l2FourierMultiplier U a (lpCongrExp hp_eq μ f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  have hmul_le : ‖l2FourierMultiplier U a (lpCongrExp hp_eq μ f)‖ ≤ ‖a‖ * ‖f‖ :=
    (norm_l2FourierMultiplier_apply_le U a _).trans_eq (by rw [LinearIsometry.norm_map])
  refine hmul_le.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  dsimp only [a]
  rw [Lp.norm_toLp, eLpNorm_exponent_top hhm, hp2, hq2, sub_self,
    weakLevelSup_zero_eq_eLpNormEssSup (ae_of_all _ fun ξ ↦ norm_nonneg (h ξ))]
  have hnorm : eLpNormEssSup h ν = eLpNormEssSup (fun ξ ↦ ‖h ξ‖) ν := by
    simp only [eLpNormEssSup, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  rw [hnorm]

private theorem hormanderL2CaseCLM_eq_of_fourier_mul {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp2 : p = 2) (hq2 : q = 2) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    (hormanderL2CaseCLM hp2 hq2 U hhm hh_fin (hf.toLp f) : α → ℂ) =ᵐ[μ] (g : α → ℂ) := by
  set a : Lp ℂ ∞ ν := (memLp_top_of_weakLevelSup_eq_two hp2 hq2 hhm hh_fin).toLp h
  have hp_eq : ENNReal.ofReal p = 2 := by rw [hp2, ENNReal.ofReal_ofNat]
  have hq_eq : (2 : ℝ≥0∞) = ENNReal.ofReal q := by rw [hq2, ENNReal.ofReal_ofNat]
  change (lpCongrExp hq_eq μ (l2FourierMultiplier U a (lpCongrExp hp_eq μ (hf.toLp f))) : α → ℂ)
    =ᵐ[μ] (g : α → ℂ)
  refine (lpCongrExp_coeFn_ae hq_eq μ _).trans ?_
  have h_in : lpCongrExp hp_eq μ (hf.toLp f) = f :=
    Lp.ext ((lpCongrExp_coeFn_ae hp_eq μ _).trans hf.coeFn_toLp)
  rw [h_in]
  have hg_eq : l2FourierMultiplier U a f = g := by
    refine U.injective (Lp.ext ?_)
    filter_upwards [l2FourierMultiplier_fourier_ae U a f,
      (memLp_top_of_weakLevelSup_eq_two hp2 hq2 hhm hh_fin).coeFn_toLp, hfg]
      with ξ h1ξ h2ξ h3ξ
    rw [h1ξ, h2ξ, h3ξ]
  rw [hg_eq]

/-- **Bundled abstract Hörmander `L^p → L^q` multiplier operator**
`Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ` for `1 < p ≤ 2 ≤ q < ∞`, a unitary
`L²` equivalence `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν` on `σ`-finite `(α, μ)` satisfying an `L¹ → L^∞`
bound `‖U f‖_∞ ≤ M ‖f‖₁`, and any `AEStronglyMeasurable` symbol `h : β → ℂ` with
`weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤`. -/
def hormanderMultiplierCLM [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ := by
  classical
  by_cases h22 : p = 2 ∧ q = 2
  · exact hormanderL2CaseCLM h22.1 h22.2 U hhm hh_fin
  · have h_lt : p < q := by
      rcases eq_or_lt_of_le (hp₂.trans hq₂) with heq | hlt
      · exact absurd ⟨by linarith, by linarith⟩ h22
      · exact hlt
    by_cases hpq' : p ≤ q / (q - 1)
    · exact hormanderCase1CLM U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin
    · exact hormanderCase2CLM U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin

/-- Operator norm bound for `hormanderMultiplierCLM`:
`‖hormanderMultiplierCLM ...‖` is bounded by
`hormanderMultiplierConst p q M * (weakLevelSup ν ‖h‖ (1 / p - 1 / q)).toReal`. -/
theorem norm_hormanderMultiplierCLM_le [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤) :
    ‖hormanderMultiplierCLM U hM h1 hp₁ hp₂ hq₂ hhm hh_fin‖ ≤
      hormanderMultiplierConst p q M *
        (weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
  classical
  unfold hormanderMultiplierCLM
  by_cases h22 : p = 2 ∧ q = 2
  · rw [dite_eq_left h22, hormanderMultiplierConst_def, ite_eq_left h22, one_mul]
    exact norm_hormanderL2CaseCLM_le h22.1 h22.2 U hhm hh_fin
  · rw [dite_eq_right h22, hormanderMultiplierConst_def, ite_eq_right h22]
    by_cases hpq' : p ≤ q / (q - 1)
    · rw [dite_eq_left hpq', ite_eq_left hpq']
      exact norm_hormanderCase1CLM_le U hM h1 hp₁ hp₂ hq₂ _ hpq' hhm hh_fin
    · rw [dite_eq_right hpq', ite_eq_right hpq']
      exact norm_hormanderCase2CLM_le U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin

/-- Consistency of `hormanderMultiplierCLM` with Fourier multiplication on `L²(μ) ∩ L^p(μ)`:
whenever `f, g ∈ L²(μ)` with `f ∈ L^p(μ)` and `U g = h * U f` `ν`-a.e.,
`hormanderMultiplierCLM ... (hf.toLp f) =ᵐ[μ] g`. -/
theorem hormanderMultiplierCLM_eq_of_fourier_mul [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    (hormanderMultiplierCLM U hM h1 hp₁ hp₂ hq₂ hhm hh_fin (hf.toLp f) : α → ℂ) =ᵐ[μ]
      (g : α → ℂ) := by
  classical
  unfold hormanderMultiplierCLM
  by_cases h22 : p = 2 ∧ q = 2
  · rw [dite_eq_left h22]
    exact hormanderL2CaseCLM_eq_of_fourier_mul h22.1 h22.2 U hhm hh_fin f g hf hfg
  · rw [dite_eq_right h22]
    by_cases hpq' : p ≤ q / (q - 1)
    · rw [dite_eq_left hpq']
      exact hormanderCase1CLM_eq_of_fourier_mul U hM h1 hp₁ hp₂ hq₂ _ hpq' hhm hh_fin f g hf hfg
    · rw [dite_eq_right hpq']
      exact hormanderCase2CLM_eq_of_fourier_mul U hM h1 hp₁ hp₂ hq₂ hpq' hhm hh_fin f g hf hfg

end BundledMultiplier

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on the `[Nontrivial]` Lebesgue space `(ℝ, volume)` with the unitary Euclidean
Fourier transform `U = Lp.fourierTransformₗᵢ ℝ ℂ` (`M = 1`), `p = 3 / 2`, `q = 3`, and the
indicator multiplier `h = 1_{[-1, 1]}`: `weakLevelSup volume ‖h‖ (1 / 3) < ⊤`, and the bundled
Hörmander multiplier operator `hormanderMultiplierCLM` is nontrivial (`T ≠ 0`) with its explicit
operator norm bound. -/
theorem exists_nontrivial_paley_and_hormander_witness :
    let p : ℝ := 3 / 2
    let q : ℝ := 3
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    let h : ℝ → ℂ := (Icc (-1 : ℝ) 1).indicator 1
    let U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      Lp.fourierTransformₗᵢ ℝ ℂ
    (∀ f : Lp ℂ 2 (volume : Measure ℝ), Integrable f volume →
      eLpNorm (U f) ∞ volume ≤ ENNReal.ofReal 1 * eLpNorm f 1 volume) ∧
    weakLevelSup (volume : Measure ℝ) (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤ ∧
    ∃ (T : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) →L[ℂ]
        Lp ℂ (ENNReal.ofReal q) (volume : Measure ℝ)),
      T ≠ 0 ∧ ‖T‖ ≤ hormanderMultiplierConst p q 1 *
        (weakLevelSup (volume : Measure ℝ) (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)).toReal := by
  intro p q _ _ h U
  have hp : p = 3 / 2 := rfl
  have hq : q = 3 := rfl
  have hp₁ : 1 < p := by rw [hp]; norm_num
  have hp₂ : p ≤ 2 := by rw [hp]; norm_num
  have hq₂ : 2 ≤ q := by rw [hq]; norm_num
  have h1 : ∀ f : Lp ℂ 2 (volume : Measure ℝ), Integrable f volume →
      eLpNorm (U f) ∞ volume ≤ ENNReal.ofReal 1 * eLpNorm f 1 volume := fun f hf ↦ by
    rw [ENNReal.ofReal_one, one_mul]
    have hft : (U f : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
      have hft0 := hf.coeFn_fourier_toLp (Lp.memLp f)
      rwa [Lp.toLp_coeFn f (Lp.memLp f)] at hft0
    rw [eLpNorm_congr_ae hft]
    exact TauCeti.eLpNorm_fourier_top_le (f : ℝ → ℂ)
  have hhm : AEStronglyMeasurable h volume :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hgap : (0 : ℝ) < 1 / p - 1 / q := by rw [hp, hq]; norm_num
  have hh_fin : weakLevelSup (volume : Measure ℝ) (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤ := by
    rw [weakLevelSup_eq_iSup_of_pos _ _ hgap]
    have hle : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t *
        (volume {ξ : ℝ | t ≤ ‖h ξ‖}) ^ (1 / p - 1 / q)) ≤
        ENNReal.ofReal 1 * (2 : ℝ≥0∞) ^ (1 / p - 1 / q) := by
      refine iSup₂_le fun t ht ↦ ?_
      by_cases ht1 : t ≤ 1
      · have hsub : {ξ : ℝ | t ≤ ‖h ξ‖} ⊆ Icc (-1 : ℝ) 1 := fun ξ hξ ↦ by
          by_contra hnot
          have h0 : ‖h ξ‖ = 0 := by simp [h, Set.indicator_of_notMem hnot]
          linarith [mem_Ioi.1 ht, show t ≤ ‖h ξ‖ from hξ]
        have hvol : volume {ξ : ℝ | t ≤ ‖h ξ‖} ≤ 2 :=
          (measure_mono hsub).trans (by rw [Real.volume_Icc]; norm_num)
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht1) (ENNReal.rpow_le_rpow hvol hgap.le)
      · have hempty : {ξ : ℝ | t ≤ ‖h ξ‖} = ∅ := by
          ext ξ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          have hle1 : ‖h ξ‖ ≤ 1 := by
            by_cases hξ : ξ ∈ Icc (-1 : ℝ) 1 <;> simp [h, hξ]
          linarith
        rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos hgap, mul_zero]
        exact zero_le
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hgap.le ENNReal.ofNat_ne_top))
  let T := hormanderMultiplierCLM U zero_le_one h1 hp₁ hp₂ hq₂ hhm hh_fin
  refine ⟨h1, hh_fin, T, ?_, norm_hormanderMultiplierCLM_le U zero_le_one h1 hp₁ hp₂ hq₂ hhm hh_fin⟩
  intro hT0
  have hS_meas : MeasurableSet (Icc (-(1 / 4 : ℝ)) (1 / 4)) := measurableSet_Icc
  have hS_fin : volume (Icc (-(1 / 4 : ℝ)) (1 / 4)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hS_meas hS_fin 1
  have hf_p : MemLp (f : ℝ → ℂ) (ENNReal.ofReal p) volume :=
    (memLp_indicator_const (ENNReal.ofReal p) hS_meas.nullMeasurableSet
      (1 : ℂ) (Or.inr hS_fin)).ae_eq (indicatorConstLp_coeFn (p := 2)).symm
  have hf_int : Integrable (f : ℝ → ℂ) volume :=
    ((integrable_indicator_iff hS_meas).2
      (integrableOn_const (hs := hS_fin) (hC := eNorm_ne_top))).congr
      (indicatorConstLp_coeFn (p := 2)).symm
  have hh_top : MemLp h ∞ volume := memLp_top_of_bound hhm 1 (ae_of_all _ fun ξ ↦ by
    by_cases hξ : ξ ∈ Icc (-1 : ℝ) 1 <;> simp [h, hξ])
  let g : Lp ℂ 2 (volume : Measure ℝ) := l2FourierMultiplier U (hh_top.toLp h) f
  have hfg : (U g : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ h ξ * (U f : ℝ → ℂ) ξ := by
    filter_upwards [l2FourierMultiplier_fourier_ae U (hh_top.toLp h) f, hh_top.coeFn_toLp]
      with ξ h1ξ h2ξ
    rw [h1ξ, h2ξ]
  have hTf_eq := hormanderMultiplierCLM_eq_of_fourier_mul U zero_le_one h1 hp₁ hp₂ hq₂ hhm hh_fin
    f g hf_p hfg
  have hTf_zero : (T (hf_p.toLp f) : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hT0, zero_apply]; exact Lp.coeFn_zero _ _ _
  have hg_zero : g = 0 :=
    Lp.ext ((hTf_eq.symm.trans hTf_zero).trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have hUg_zero : (U g : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hg_zero, map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  have hfourier_f : (U f : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
    have hft := hf_int.coeFn_fourier_toLp (Lp.memLp f)
    rwa [Lp.toLp_coeFn f (Lp.memLp f)] at hft
  have hprod_zero : ∀ᵐ ξ ∂(volume : Measure ℝ), h ξ * 𝓕 (f : ℝ → ℂ) ξ = 0 := by
    filter_upwards [hUg_zero, hfg, hfourier_f] with ξ h1ξ h2ξ h3ξ
    rw [← h3ξ, ← h2ξ]; exact h1ξ
  have hF0 : 𝓕 (f : ℝ → ℂ) 0 = (1 / 2 : ℂ) := by
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    have hcongr : ∫ x : ℝ, (f : ℝ → ℂ) x =
        ∫ x : ℝ, (Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) x :=
      integral_congr_ae (indicatorConstLp_coeFn (p := 2))
    rw [hcongr, integral_indicator hS_meas, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def, Real.volume_Icc]
    norm_num
  have hcont : Continuous (𝓕 (f : ℝ → ℂ)) := hf_int.continuous_fourier
  have hopen : IsOpen {ξ : ℝ | 𝓕 (f : ℝ → ℂ) ξ ≠ 0} := isOpen_ne.preimage hcont
  have h0_mem : (0 : ℝ) ∈ {ξ : ℝ | 𝓕 (f : ℝ → ℂ) ξ ≠ 0} ∩ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [mem_ofPred_eq, hF0]; norm_num, by norm_num⟩
  have hpos_vol : 0 < volume ({ξ : ℝ | 𝓕 (f : ℝ → ℂ) ξ ≠ 0} ∩ Ioo (-1 : ℝ) 1) :=
    (hopen.inter isOpen_Ioo).measure_pos volume ⟨0, h0_mem⟩
  have hnull : volume ({ξ : ℝ | 𝓕 (f : ℝ → ℂ) ξ ≠ 0} ∩ Ioo (-1 : ℝ) 1) = 0 :=
    measure_mono_null (t := {ξ : ℝ | h ξ * 𝓕 (f : ℝ → ℂ) ξ ≠ 0})
      (fun ξ ⟨hFne, hIoo⟩ ↦ by
        simp only [mem_ofPred_eq]
        have hIcc : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hIoo.1.le, hIoo.2.le⟩
        have hh1 : h ξ = 1 := by simp [h, hIcc]
        rw [hh1, one_mul]; exact hFne)
      (ae_iff.1 hprod_zero)
  exact hpos_vol.ne' hnull

/-- Negative witness (sharpness of the weak-type condition): on `(ℝ, volume)`, the constant
nonzero symbol `h ≡ 1` violates the weak-type finiteness condition
`weakLevelSup volume (fun ξ ↦ ‖h ξ‖) θ = ⊤` for every `θ > 0` (in particular for `θ = 1 / p - 1 / q`
whenever `p < q`). -/
theorem exists_weakLevelSup_eq_top_counterexample {θ : ℝ} (hθ : 0 < θ) :
    weakLevelSup (volume : Measure ℝ) (fun _ : ℝ ↦ ‖(1 : ℂ)‖) θ = ⊤ := by
  rw [weakLevelSup_eq_iSup_of_pos _ _ hθ]
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞)
      = ENNReal.ofReal 1 * (volume {ξ : ℝ | (1 : ℝ) ≤ ‖(1 : ℂ)‖}) ^ θ := by
        have huniv : {ξ : ℝ | (1 : ℝ) ≤ ‖(1 : ℂ)‖} = univ := by ext ξ; simp
        rw [huniv, Real.volume_univ, ENNReal.top_rpow_of_pos hθ, ENNReal.ofReal_one, one_mul]
    _ ≤ ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * (volume {ξ : ℝ | t ≤ ‖(1 : ℂ)‖}) ^ θ :=
        le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal t * (volume {ξ : ℝ | t ≤ ‖(1 : ℂ)‖}) ^ θ) 1 one_pos

end Witnesses

end MeasureTheory
