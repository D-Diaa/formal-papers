module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripReconstruction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Translation
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Converse Zero-Wall-Trace Characterization on the Channel Strip

This module builds on `FourierStripReconstruction` to prove the converse zero-wall-trace
criterion on `channelStrip`:

* `mem_wkp0Strip_of_h1Zero_fourier`: if `u ∈ W^{1,2}(S)` has an `H₀¹(-1, 1; ℂ)`
  representative for almost every horizontal Fourier mode `stripRealFourierLI (Wkp.value 1 u) ξ`,
  then `u ∈ W₀^{1,2}(S)`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv
  NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

/-! ### Section 1: Converse Zero-Wall-Trace Characterization on `channelStrip` -/

section ZeroWallConverse

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma basisFun_fin2_zero :
    EuclideanSpace.basisFun (Fin 2) ℝ 0 = eX := by
  ext i; fin_cases i <;> simp [eX_def, pt2D_def]

private lemma basisFun_fin2_one :
    EuclideanSpace.basisFun (Fin 2) ℝ 1 = eY := by
  ext i; fin_cases i <;> simp [eY_def, pt2D_def]

private lemma contDiff_coord1 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hB t ht).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have h0 : deriv Real.smoothTransition t = 0 := by
      rcases ht with hlt | hgt
      · have heq : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
            Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        simpa using heq.deriv_eq
      · have heq : Real.smoothTransition =ᶠ[𝓝 t] 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
            Real.smoothTransition.one_of_one_le (le_of_lt hs)
        simpa using heq.deriv_eq
    rw [h0, abs_zero]
    exact le_max_right _ _

private lemma testFunctionLp_top_ae
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 φ : _ → ℝ) =ᵐ[volume]
      (φ : _ → ℝ) := by
  have h : (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 φ : _ → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)] (φ : _ → ℝ) :=
    testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 φ
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma restrictL_ofTestFunction_value_ae
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    (Wkp.value 1 (Wkp.restrictL (p := 2) (U := channelStrip) le_top 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)) : _ → ℝ) =ᵐ[μStrip] (φ : _ → ℝ) := by
  have h1 := Wkp.value_restrictL_ae (mu := volume) (p := 2) (U := channelStrip) le_top 1
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)
  have h2 : (Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ) : _ → ℝ) =ᵐ[μStrip]
      (φ : _ → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae (testFunctionLp_top_ae φ)
  exact h1.trans h2

private lemma restrictL_ofTestFunction_part_ae
    (v : EuclideanSpace ℝ (Fin 2)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    (Wkp.value 0 (wkpLineDerivL v 0 (Wkp.restrictL (p := 2) (U := channelStrip) le_top 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ))) : _ → ℝ) =ᵐ[μStrip]
      fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p v := by
  let dφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  rw [← restrictL_wkpLineDerivL (U := channelStrip) le_top v 0, wkpLineDerivL_ofTestFunctionₗ]
  have h1 := Wkp.value_restrictL_ae (mu := volume) (p := 2) (U := channelStrip) le_top 0
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 dφ)
  have h2 : (Wkp.value 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 dφ) : _ → ℝ) =ᵐ[μStrip]
      fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p v := by
    have h3 : (dφ : _ → ℝ) = fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p v :=
      funext fun p ↦ congrFun (TestFunction.coe_lineDerivCLM φ v) p
    rw [Wkp.value_ofTestFunctionₗ, ← h3]
    exact ae_restrict_of_ae (s := (channelStrip : Set _)) (testFunctionLp_top_ae dφ)
  exact h1.trans h2

private lemma extend_u_eX (u : Wkp volume channelStrip 2 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        lineDeriv ℝ (φ : _ → ℝ) p eX • (Wkp.value 1 u : _ → ℝ) p =
      -∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : _ → ℝ) p • (partXL 0 u : _ → ℝ) p := by
  let uφ := Wkp.restrictL (p := 2) (U := channelStrip) le_top 1
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)
  have hL : ((∫ p in (channelStrip : Set _),
        lineDeriv ℝ (φ : _ → ℝ) p eX • (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ) =
      ⟪stripRealFourierLI (partXL 0 uφ),
        stripRealFourierLI (Wkp.value 1 u)⟫_ℂ := by
    have hinner : ∫ p in (channelStrip : Set _),
          lineDeriv ℝ (φ : _ → ℝ) p eX • (Wkp.value 1 u : _ → ℝ) p =
        ⟪Wkp.value 0 (partXL 0 uφ), Wkp.value 1 u⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [restrictL_ofTestFunction_part_ae eX φ] with p hp
      rw [partXL_def, hp, RCLike.inner_apply, conj_trivial, mul_comm, smul_eq_mul]
    rw [Wkp.value_zero] at hinner
    rw [hinner, inner_stripRealFourierLI]
  have hR : ((-∫ p in (channelStrip : Set _),
        (φ : _ → ℝ) p • (partXL 0 u : _ → ℝ) p : ℝ) : ℂ) =
      -⟪stripRealFourierLI (Wkp.value 1 uφ),
        stripRealFourierLI (partXL 0 u)⟫_ℂ := by
    have hinner : ∫ p in (channelStrip : Set _),
          (φ : _ → ℝ) p • (partXL 0 u : _ → ℝ) p =
        ⟪Wkp.value 1 uφ, Wkp.value 0 (partXL 0 u)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [restrictL_ofTestFunction_value_ae φ] with p hp
      rw [Wkp.value_zero, hp, RCLike.inner_apply, conj_trivial, mul_comm, smul_eq_mul]
    rw [Wkp.value_zero] at hinner
    rw [hinner, Complex.ofReal_neg, inner_stripRealFourierLI]
  apply Complex.ofReal_injective
  rw [hL, hR, L2.inner_def, L2.inner_def, ← MeasureTheory.integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [stripRealFourierLI_partXL_ae 0 uφ, stripRealFourierLI_partXL_ae 0 u]
    with ξ h1 h2
  have h1' : stripRealFourierLI (partXL 0 uφ) ξ =
      (Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 1 uφ) ξ := by
    simpa only [Wkp.value_zero, Nat.zero_add] using h1
  have h2' : stripRealFourierLI (partXL 0 u) ξ =
      (Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 1 u) ξ := by
    simpa only [Wkp.value_zero, Nat.zero_add] using h2
  rw [h1', h2', inner_smul_left, inner_smul_right, starRingEnd_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma extend_u_eY (u : Wkp volume channelStrip 2 1)
    (h_h1z : ∀ᵐ ξ : ℝ ∂volume, ∃ w : H1ZeroComplex,
      w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        lineDeriv ℝ (φ : _ → ℝ) p eY • (Wkp.value 1 u : _ → ℝ) p =
      -∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : _ → ℝ) p • (partYL 0 u : _ → ℝ) p := by
  let uφ := Wkp.restrictL (p := 2) (U := channelStrip) le_top 1
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)
  have hL : ((∫ p in (channelStrip : Set _),
        lineDeriv ℝ (φ : _ → ℝ) p eY • (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ) =
      ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 uφ)),
        stripRealFourierLI (Wkp.value 1 u)⟫_ℂ := by
    have hinner : ∫ p in (channelStrip : Set _),
          lineDeriv ℝ (φ : _ → ℝ) p eY • (Wkp.value 1 u : _ → ℝ) p =
        ⟪Wkp.value 0 (partYL 0 uφ), Wkp.value 1 u⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [restrictL_ofTestFunction_part_ae eY φ] with p hp
      rw [partYL_def, hp, RCLike.inner_apply, conj_trivial, mul_comm, smul_eq_mul]
    rw [hinner, inner_stripRealFourierLI]
  have hR : ((-∫ p in (channelStrip : Set _),
        (φ : _ → ℝ) p • (partYL 0 u : _ → ℝ) p : ℝ) : ℂ) =
      -⟪stripRealFourierLI (Wkp.value 1 uφ),
        stripRealFourierLI (Wkp.value 0 (partYL 0 u))⟫_ℂ := by
    have hinner : ∫ p in (channelStrip : Set _),
          (φ : _ → ℝ) p • (partYL 0 u : _ → ℝ) p =
        ⟪Wkp.value 1 uφ, Wkp.value 0 (partYL 0 u)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [restrictL_ofTestFunction_value_ae φ] with p hp
      rw [Wkp.value_zero, hp, RCLike.inner_apply, conj_trivial, mul_comm, smul_eq_mul]
    rw [hinner, Complex.ofReal_neg, inner_stripRealFourierLI]
  apply Complex.ofReal_injective
  rw [hL, hR, L2.inner_def, L2.inner_def, ← MeasureTheory.integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [exists_h1_stripRealFourierLI_ae 0 uφ,
    exists_h1_stripRealFourierLI_ae 0 u, h_h1z]
    with ξ ⟨wφ, hwφ_h1, hwφ_ae, hdwφ_ae⟩ ⟨wu, hwu_h1, hwu_ae, hdwu_ae⟩ ⟨w0, hw0_ae⟩
  have hwu_eq : EqOn wu w0.1 (Icc (-1 : ℝ) 1) := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hwu_h1.continuousOn
      w0.2.isInH1Interval.continuousOn
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hwu_ae.trans hw0_ae.symm
  have hwu_h1z : TauCeti.IsInH1ZeroInterval (-1) 1 wu :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hwu_h1,
      (hwu_eq ⟨le_rfl, neg_one_le_one⟩).trans w0.2.left_eq_zero,
      (hwu_eq ⟨neg_one_le_one, le_rfl⟩).trans w0.2.right_eq_zero⟩
  have hLHS : ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 uφ)) ξ,
      stripRealFourierLI (Wkp.value 1 u) ξ⟫_ℂ =
      star (∫ y in (-1 : ℝ)..1, deriv wφ y * star (wu y)) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hdwφ_ae, hwu_ae] with y h1 h2
    rw [RCLike.inner_apply', ← h1, ← h2]
    simp [mul_comm]
  have hRHS : -⟪stripRealFourierLI (Wkp.value 1 uφ) ξ,
      stripRealFourierLI (Wkp.value 0 (partYL 0 u)) ξ⟫_ℂ =
      star (-∫ y in (-1 : ℝ)..1, wφ y * star (deriv wu y)) := by
    rw [star_neg]
    congr 1
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hwφ_ae, hdwu_ae] with y h1 h2
    rw [RCLike.inner_apply', ← h1, ← h2]
    simp [mul_comm]
  rw [hLHS, hRHS, TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hwφ_h1 hwu_h1z]

private lemma exists_extend_uTop (u : Wkp volume channelStrip 2 1)
    (h_h1z : ∀ᵐ ξ : ℝ ∂volume, ∃ w : H1ZeroComplex,
      w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ)) :
    ∃ uTop : Wkp volume ⊤ 2 1,
      Wkp.value 1 uTop =
        extendByZeroLpₗᵢ ℝ volume measurableSet_channelStrip.nullMeasurableSet
          (subset_univ _) (Wkp.value 1 u) ∧
      Wkp.restrictL (U := channelStrip) le_top 1 uTop = u := by
  have hnm : NullMeasurableSet (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    measurableSet_channelStrip.nullMeasurableSet
  have hsubTop : (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _) := subset_univ _
  let extVal := extendByZeroLpₗᵢ ℝ volume hnm hsubTop (Wkp.value 1 u)
  let extX := extendByZeroLpₗᵢ ℝ volume hnm hsubTop (partXL 0 u)
  let extY := extendByZeroLpₗᵢ ℝ volume hnm hsubTop (partYL 0 u)
  have ext_int (g : Lp ℝ 2 μStrip) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
      ∫ p, (φ : _ → ℝ) p •
          (extendByZeroLpₗᵢ ℝ volume hnm hsubTop g : _ → ℝ) p =
        ∫ p in (channelStrip : Set _), (φ : _ → ℝ) p • (g : _ → ℝ) p := by
    have hcoe : (extendByZeroLpₗᵢ ℝ volume hnm hsubTop g : _ → ℝ) =ᵐ[volume]
        (channelStrip : Set (EuclideanSpace ℝ (Fin 2))).indicator (g : _ → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        coeFn_extendByZeroLpₗᵢ ℝ hnm hsubTop g
    have hae : (fun p ↦ (φ : _ → ℝ) p •
          (extendByZeroLpₗᵢ ℝ volume hnm hsubTop g : _ → ℝ) p) =ᵐ[volume]
        (channelStrip : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun p ↦ (φ : _ → ℝ) p • (g : _ → ℝ) p) := by
      filter_upwards [hcoe] with p hp
      rw [hp]
      by_cases hmem : p ∈ (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) <;> simp [hmem]
    rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_channelStrip]
  have hwdX : HasWeakLineDerivOn volume (⊤ : Opens _) extVal extX eX := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn extVal one_le_two,
        Lp.locallyIntegrableOn extX one_le_two, fun φ ↦ ?_⟩
    have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eX • (extVal : _ → ℝ) p =
        ∫ p in (channelStrip : Set _),
          lineDeriv ℝ (φ : _ → ℝ) p eX • (Wkp.value 1 u : _ → ℝ) p := by
      simpa only [TestFunction.coe_lineDerivCLM] using
        ext_int (Wkp.value 1 u) (TestFunction.lineDerivCLM ℝ eX φ)
    rw [hL, ext_int (partXL 0 u) φ]
    exact extend_u_eX u φ
  have hwdY : HasWeakLineDerivOn volume (⊤ : Opens _) extVal extY eY := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn extVal one_le_two,
        Lp.locallyIntegrableOn extY one_le_two, fun φ ↦ ?_⟩
    have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eY • (extVal : _ → ℝ) p =
        ∫ p in (channelStrip : Set _),
          lineDeriv ℝ (φ : _ → ℝ) p eY • (Wkp.value 1 u : _ → ℝ) p := by
      simpa only [TestFunction.coe_lineDerivCLM] using
        ext_int (Wkp.value 1 u) (TestFunction.lineDerivCLM ℝ eY φ)
    rw [hL, ext_int (partYL 0 u) φ]
    exact extend_u_eY u h_h1z φ
  let wX : Wkp volume (⊤ : Opens _) 2 0 := extX
  let wY : Wkp volume (⊤ : Opens _) 2 0 := extY
  have hwd_basis : ∀ i : Fin 2, ∃ d : Wkp volume (⊤ : Opens _) 2 0,
      HasWeakLineDerivOn volume (⊤ : Opens _) extVal (Wkp.value 0 d)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := fun i ↦ by
    fin_cases i
    · exact ⟨wX, by simpa only [Fin.mk_zero, basisFun_fin2_zero, Wkp.value_zero] using hwdX⟩
    · exact ⟨wY, by simpa only [Fin.mk_one, basisFun_fin2_one, Wkp.value_zero] using hwdY⟩
  obtain ⟨uTop, huTop_val⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun (Fin 2) ℝ) extVal 0 hwd_basis
  refine ⟨uTop, huTop_val, ?_⟩
  apply Wkp.ext 1; apply Lp.ext
  refine (Wkp.value_restrictL_ae le_top 1 uTop).trans ?_
  rw [huTop_val]
  exact coeFn_extendByZeroLpₗᵢ_restrict ℝ hnm hsubTop (Wkp.value 1 u)

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma wkp_gradient_coords_ae' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ((fun p ↦ (Wkp.iteratedGradient 0 u p) 0) =ᵐ[volume.restrict (Ω : Set _)] partXL 0 u) ∧
    ((fun p ↦ (Wkp.iteratedGradient 0 u p) 1) =ᵐ[volume.restrict (Ω : Set _)]
      partYL 0 u) := by
  have hcoord (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2))
      (hvi : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, v⟫_ℝ = w i) :
      (fun p ↦ (Wkp.iteratedGradient 0 u p) i) =ᵐ[volume.restrict (Ω : Set _)]
        wkpLineDerivL v 0 u := by
    have h1 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u)
        (fun p ↦ (Wkp.iteratedGradient 0 u p) i) v := by
      have hfd := (Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v
      refine hfd.congr_ae_deriv (.of_forall fun p ↦ ?_)
      simp only [innerSL_apply_apply]
      linarith [real_inner_comm v (Wkp.iteratedGradient 0 u p),
        hvi (Wkp.iteratedGradient 0 u p)]
    have h2 := hasWeakLineDerivOn_wkpLineDerivL v 0 u
    rw [Wkp.value_zero] at h2
    exact h1.ae_eq h2
  refine ⟨?_, ?_⟩
  · rw [partXL_def]
    exact hcoord 0 eX fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply, conj_trivial]
  · rw [partYL_def]
    exact hcoord 1 eY fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply, conj_trivial]

private lemma partX_partY_mul_sep {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {u w : Wkp volume Ω 2 1}
    (hw : (Wkp.value 1 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * Wkp.value 1 u p) :
    ((partXL 0 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * partXL 0 u p + deriv f (p 0) * g (p 1) * Wkp.value 1 u p) ∧
    ((partYL 0 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * partYL 0 u p + f (p 0) * deriv g (p 1) * Wkp.value 1 u p) := by
  let ζ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ f (p 0) * g (p 1)
  have hζ : ContDiff ℝ ∞ ζ :=
    (hf.comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).mul
      (hg.comp
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hgrad := Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul hζ hw
  have hgradζ (p : EuclideanSpace ℝ (Fin 2)) :
      (∇ ζ p) 0 = deriv f (p 0) * g (p 1) ∧ (∇ ζ p) 1 = f (p 0) * deriv g (p 1) := by
    have hP0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 0))
        (deriv f (p 0) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
      have hc := (hf.differentiable (by simp) (p 0)).hasDerivAt.hasFDerivAt.comp p
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [mul_comm]
    have hP1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 1))
        (deriv g (p 1) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
      have hc := (hg.differentiable (by simp) (p 1)).hasDerivAt.hasFDerivAt.comp p
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [mul_comm]
    have hfd : fderiv ℝ ζ p =
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 0)) p •
          (deriv g (p 1) •
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 1)) p •
          (deriv f (p 0) •
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
      (hP0.mul hP1).fderiv
    have hinner (v : EuclideanSpace ℝ (Fin 2)) : ⟪∇ ζ p, v⟫_ℝ = fderiv ℝ ζ p v := by
      change innerSL ℝ (∇ ζ p) v = fderiv ℝ ζ p v
      rw [← toDual_gradient]
      rfl
    refine ⟨?_, ?_⟩
    · have h0 : (∇ ζ p) 0 = ⟪∇ ζ p, eX⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
      rw [h0, hinner eX, hfd]
      simp [eX_zero, eX_one, mul_comm]
    · have h1 : (∇ ζ p) 1 = ⟪∇ ζ p, eY⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
      rw [h1, hinner eY, hfd]
      simp [eY_zero, eY_one]
  refine ⟨?_, ?_⟩
  · filter_upwards [(wkp_gradient_coords_ae' w).1, (wkp_gradient_coords_ae' u).1, hgrad]
      with p hpw hpu hgr
    rw [← hpw, hgr, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpu, (hgradζ p).1]
    ring
  · filter_upwards [(wkp_gradient_coords_ae' w).2, (wkp_gradient_coords_ae' u).2, hgrad]
      with p hpw hpu hgr
    rw [← hpw, hgr, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpu, (hgradζ p).2]
    ring

private lemma abs_deriv_cutoffXFn_le (R : ℝ) {M : ℝ}
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (x : ℝ) :
    |deriv (cutoffXFn R) x| ≤ 2 * M := by
  let g₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (R + 1 - t)
  let g₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (R + 1 + t)
  have hd1 : HasDerivAt g₁ (-deriv Real.smoothTransition (R + 1 - x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ R + 1 - t) (-1) x := (hasDerivAt_id x).const_sub (R + 1)
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
        x hlin
  have hd2 : HasDerivAt g₂ (deriv Real.smoothTransition (R + 1 + x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ R + 1 + t) 1 x :=
      (hasDerivAt_id x).const_add (R + 1)
    simpa only [Function.comp_def, mul_one] using
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
        x hlin
  have hprod : deriv (cutoffXFn R) x =
      (-deriv Real.smoothTransition (R + 1 - x)) * g₂ x +
        g₁ x * deriv Real.smoothTransition (R + 1 + x) := by
    have hfn : cutoffXFn R = g₁ * g₂ := funext fun t ↦ by rw [cutoffXFn_def]; rfl
    rw [hfn]; exact (hd1.mul hd2).deriv
  rw [hprod]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg1 : |g₁ x| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (R + 1 - x)],
    Real.smoothTransition.le_one _⟩
  have hg2 : |g₂ x| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (R + 1 + x)],
    Real.smoothTransition.le_one _⟩
  have ht1 : |(-deriv Real.smoothTransition (R + 1 - x)) * g₂ x| ≤ M := by
    rw [abs_mul, abs_neg]
    calc |deriv Real.smoothTransition (R + 1 - x)| * |g₂ x| ≤ M * 1 :=
          mul_le_mul (hM _) hg2 (abs_nonneg _) hM0
      _ = M := mul_one M
  have ht2 : |g₁ x * deriv Real.smoothTransition (R + 1 + x)| ≤ M := by
    rw [abs_mul]
    calc |g₁ x| * |deriv Real.smoothTransition (R + 1 + x)| ≤ 1 * M :=
          mul_le_mul hg1 (hM _) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  linarith [abs_add_le ((-deriv Real.smoothTransition (R + 1 - x)) * g₂ x)
    (g₁ x * deriv Real.smoothTransition (R + 1 + x))]

private lemma exists_mul_coord1_wkpTop (w : Wkp volume ⊤ 2 1) (η : ℝ → ℝ)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) {M : ℝ} (_hM_nn : 0 ≤ M)
    (hη_bd : ∀ y, |η y| ≤ M) (hη_d : ∀ y, |deriv η y| ≤ M) :
    ∃ wη : Wkp volume ⊤ 2 1,
      (Wkp.value 1 wη : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * Wkp.value 1 w p := by
  have hη_cont : Continuous η := hη_cd.continuous
  have hdη_cont : Continuous (deriv η) := hη_cd.continuous_deriv (by simp)
  have hval_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * Wkp.value 1 w p) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    refine MemLp.mono' ((Lp.memLp (Wkp.value 1 w)).norm.const_mul M)
      ((hη_cont.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη_bd (p 1)) (abs_nonneg _)
  have hdX_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * partXL 0 w p) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    refine MemLp.mono' ((Lp.memLp (partXL 0 w)).norm.const_mul M)
      ((hη_cont.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη_bd (p 1)) (abs_nonneg _)
  have hdY₁_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * partYL 0 w p) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    refine MemLp.mono' ((Lp.memLp (partYL 0 w)).norm.const_mul M)
      ((hη_cont.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη_bd (p 1)) (abs_nonneg _)
  have hdY₂_mem :
      MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ deriv η (p 1) * Wkp.value 1 w p) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    refine MemLp.mono' ((Lp.memLp (Wkp.value 1 w)).norm.const_mul M)
      ((hdη_cont.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη_d (p 1)) (abs_nonneg _)
  let val := hval_mem.toLp _
  let dX := hdX_mem.toLp _
  let dY := (hdY₁_mem.add hdY₂_mem).toLp _
  let mulTest (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    { toFun := fun p ↦ η (p 1) * (φ : _ → ℝ) p
      contDiff' := (hη_cd.comp contDiff_coord1).mul φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport.mul_left
      tsupport_subset' := fun _ _ ↦ trivial }
  have hcoord1_deriv (p : EuclideanSpace ℝ (Fin 2)) :
      lineDeriv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p eX = 0 ∧
      lineDeriv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p eY = deriv η (p 1) := by
    have hηp : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p :=
      (hη_cd.comp contDiff_coord1).differentiable (by simp) p
    have hc := (hη_cd.differentiable (by simp) (p 1)).hasDerivAt.hasFDerivAt.comp p
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hfd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv η (p 1)) ∘L
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := hc.fderiv
    refine ⟨?_, ?_⟩
    · rw [hηp.lineDeriv_eq_fderiv, hfd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      change eX 1 * deriv η (p 1) = 0
      rw [eX_one, zero_mul]
    · rw [hηp.lineDeriv_eq_fderiv, hfd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      change eY 1 * deriv η (p 1) = deriv η (p 1)
      rw [eY_one, one_mul]
  have hwdX : HasWeakLineDerivOn volume (⊤ : Opens _) val dX eX := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn val one_le_two,
        Lp.locallyIntegrableOn dX one_le_two, fun φ ↦ ?_⟩
    have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eX • (val : _ → ℝ) p =
        ∫ p, lineDeriv ℝ (mulTest φ : _ → ℝ) p eX • (Wkp.value 1 w : _ → ℝ) p := by
      refine integral_congr_ae ?_
      have hval_ae : (val : _ → ℝ) =ᵐ[volume]
          fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * Wkp.value 1 w p := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hval_mem.coeFn_toLp
      filter_upwards [hval_ae] with p hp
      have hηp : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p :=
        (hη_cd.comp contDiff_coord1).differentiable (by simp) p
      have hφp : DifferentiableAt ℝ (φ : _ → ℝ) p := φ.contDiff.differentiable (by simp) p
      have hld : lineDeriv ℝ (mulTest φ : _ → ℝ) p eX =
          η (p 1) * lineDeriv ℝ (φ : _ → ℝ) p eX := by
        change lineDeriv ℝ
            ((fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) * (φ : _ → ℝ)) p eX = _
        rw [(hηp.mul hφp).lineDeriv_eq_fderiv, fderiv_mul hηp hφp]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← hηp.lineDeriv_eq_fderiv, ← hφp.lineDeriv_eq_fderiv, (hcoord1_deriv p).1,
          mul_zero, add_zero]
      rw [hp, hld, smul_eq_mul, smul_eq_mul]; ring
    have hR : ∫ p, (φ : _ → ℝ) p • (dX : _ → ℝ) p =
        ∫ p, (mulTest φ : _ → ℝ) p • (partXL 0 w : _ → ℝ) p := by
      refine integral_congr_ae ?_
      have hdX_ae : (dX : _ → ℝ) =ᵐ[volume]
          fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * partXL 0 w p := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hdX_mem.coeFn_toLp
      filter_upwards [hdX_ae] with p hp
      rw [hp]; change (φ : _ → ℝ) p • (η (p 1) * partXL 0 w p) =
        (η (p 1) * (φ : _ → ℝ) p) • partXL 0 w p
      rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hL, hR]
    simpa only [← partXL_def, Wkp.value_zero] using
      (hasWeakLineDerivOn_wkpLineDerivL eX 0 w).integral_lineDeriv_smul_eq_neg_integral_smul
        (mulTest φ)
  have hwdY : HasWeakLineDerivOn volume (⊤ : Opens _) val dY eY := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn val one_le_two,
        Lp.locallyIntegrableOn dY one_le_two, fun φ ↦ ?_⟩
    have hφ_mem : MemLp (φ : _ → ℝ) 2 volume := by
      have h1 : MemLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 φ : _ → ℝ) 2
          volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 φ)
      exact h1.ae_eq (testFunctionLp_top_ae φ)
    have hderiv_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
        deriv η (p 1) * (φ : _ → ℝ) p) 2 volume := by
      refine MemLp.mono' (hφ_mem.norm.const_mul M)
        ((hdη_cont.comp (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
          hφ_mem.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hη_d (p 1)) (abs_nonneg _)
    have hint_A : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        lineDeriv ℝ (φ : _ → ℝ) p eY • (val : _ → ℝ) p) volume := by
      let dφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := TestFunction.lineDerivCLM ℝ eY φ
      have hdφ_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
          lineDeriv ℝ (φ : _ → ℝ) p eY) 2 volume := by
        have h1 : MemLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 dφ : _ → ℝ) 2
            volume := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.memLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 dφ)
        refine (h1.ae_eq (testFunctionLp_top_ae dφ)).ae_eq (.of_forall fun p ↦ ?_)
        exact congrFun (TestFunction.coe_lineDerivCLM φ eY) p
      have hval_mem' : MemLp (val : _ → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp val
      have hi := hdφ_mem.integrable_mul hval_mem'
      simpa only [smul_eq_mul] using (hi : Integrable (fun p ↦ _ * _) volume)
    have hint_B : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        deriv η (p 1) * (φ : _ → ℝ) p • (Wkp.value 1 w : _ → ℝ) p) volume := by
      have hw_mem' : MemLp (Wkp.value 1 w : _ → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (Wkp.value 1 w)
      have hi := hderiv_mem.integrable_mul hw_mem'
      exact hi.congr (.of_forall fun p ↦ by simp only [Pi.mul_apply, smul_eq_mul, mul_assoc])
    have hsplit :
        ∫ p, lineDeriv ℝ (mulTest φ : _ → ℝ) p eY • (Wkp.value 1 w : _ → ℝ) p =
        (∫ p, lineDeriv ℝ (φ : _ → ℝ) p eY • (val : _ → ℝ) p) +
          ∫ p, deriv η (p 1) * (φ : _ → ℝ) p • (Wkp.value 1 w : _ → ℝ) p := by
      rw [← integral_add hint_A hint_B]
      have hval_ae : (val : _ → ℝ) =ᵐ[volume]
          fun p : EuclideanSpace ℝ (Fin 2) ↦ η (p 1) * Wkp.value 1 w p := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hval_mem.coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [hval_ae] with p hp
      have hηp : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) p :=
        (hη_cd.comp contDiff_coord1).differentiable (by simp) p
      have hφp : DifferentiableAt ℝ (φ : _ → ℝ) p := φ.contDiff.differentiable (by simp) p
      have hld : lineDeriv ℝ (mulTest φ : _ → ℝ) p eY =
          deriv η (p 1) * (φ : _ → ℝ) p + η (p 1) * lineDeriv ℝ (φ : _ → ℝ) p eY := by
        change lineDeriv ℝ
            ((fun q : EuclideanSpace ℝ (Fin 2) ↦ η (q 1)) * (φ : _ → ℝ)) p eY = _
        rw [(hηp.mul hφp).lineDeriv_eq_fderiv, fderiv_mul hηp hφp]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← hηp.lineDeriv_eq_fderiv, ← hφp.lineDeriv_eq_fderiv, (hcoord1_deriv p).2]
        ring
      rw [hld, hp, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    have hint_R1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (mulTest φ : _ → ℝ) p • (partYL 0 w : _ → ℝ) p) volume := by
      have h0' : MemLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2
          (mulTest φ) : _ → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 (mulTest φ))
      have h1 : MemLp (mulTest φ : _ → ℝ) 2 volume := h0'.ae_eq (testFunctionLp_top_ae (mulTest φ))
      have h2 : MemLp (partYL 0 w : _ → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (partYL 0 w)
      have hi := h1.integrable_mul h2
      simpa only [smul_eq_mul] using (hi : Integrable (fun p ↦ _ * _) volume)
    have hR : ∫ p, (φ : _ → ℝ) p • (dY : _ → ℝ) p =
        (∫ p, (mulTest φ : _ → ℝ) p • (partYL 0 w : _ → ℝ) p) +
          ∫ p, deriv η (p 1) * (φ : _ → ℝ) p • (Wkp.value 1 w : _ → ℝ) p := by
      rw [← integral_add hint_R1 hint_B]
      have hdY_ae : (dY : _ → ℝ) =ᵐ[volume]
          fun p : EuclideanSpace ℝ (Fin 2) ↦
            η (p 1) * partYL 0 w p + deriv η (p 1) * Wkp.value 1 w p := by
        have h : (dY : _ → ℝ) =ᵐ[
            volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)]
            fun p : EuclideanSpace ℝ (Fin 2) ↦
              η (p 1) * partYL 0 w p + deriv η (p 1) * Wkp.value 1 w p := by
          filter_upwards [(hdY₁_mem.add hdY₂_mem).coeFn_toLp] with p hp
          exact hp
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      refine integral_congr_ae ?_
      filter_upwards [hdY_ae] with p hp
      rw [hp]
      have hmul : (mulTest φ : _ → ℝ) p = η (p 1) * (φ : _ → ℝ) p := rfl
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hmul]; ring
    have hwd :=
      (hasWeakLineDerivOn_wkpLineDerivL eY 0 w).integral_lineDeriv_smul_eq_neg_integral_smul
        (mulTest φ)
    rw [← partYL_def, Wkp.value_zero] at hwd
    linarith
  let wX : Wkp volume (⊤ : Opens _) 2 0 := dX
  let wY : Wkp volume (⊤ : Opens _) 2 0 := dY
  have hwd_basis : ∀ i : Fin 2, ∃ d : Wkp volume (⊤ : Opens _) 2 0,
      HasWeakLineDerivOn volume (⊤ : Opens _) val (Wkp.value 0 d)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := fun i ↦ by
    fin_cases i
    · exact ⟨wX, by simpa only [Fin.mk_zero, basisFun_fin2_zero, Wkp.value_zero] using hwdX⟩
    · exact ⟨wY, by simpa only [Fin.mk_one, basisFun_fin2_one, Wkp.value_zero] using hwdY⟩
  obtain ⟨wη, hwη_val⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun (Fin 2) ℝ) val 0 hwd_basis
  refine ⟨wη, ?_⟩
  rw [hwη_val]
  simpa only [Opens.coe_top, Measure.restrict_univ] using hval_mem.coeFn_toLp

private lemma wkp_restrictL_mem_wkp0_of_cutoff (vw : Wkp volume ⊤ 2 1)
    (ψ : ℝ → ℝ) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_tsupp : tsupport ψ ⊆ Ioo (-1 : ℝ) 1)
    {a₂ b₁ : ℝ} (hψ_one : ∀ y ∈ Icc a₂ b₁, ψ y = 1)
    (hψ_dzero : ∀ y ∈ Icc a₂ b₁, deriv ψ y = 0)
    (hv0 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
      p 1 ∉ Icc a₂ b₁ → Wkp.value 1 vw p = 0) :
    Wkp.restrictL (U := channelStrip) le_top 1 vw ∈ wkp0Submodule volume channelStrip 2 1 := by
  let u : Wkp volume channelStrip 2 1 := Wkp.restrictL (U := channelStrip) le_top 1 vw
  obtain ⟨M, hM0, hM⟩ := smoothTransition_deriv_bound
  let ζ (m : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ cutoffXFn (m + 1 : ℝ) (p 0) * ψ (p 1)
  have hζ_cd (m : ℕ) : ContDiff ℝ ∞ (ζ m) :=
    ((contDiff_cutoffXFn (m + 1 : ℝ)).comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).mul
      (hψ_cd.comp contDiff_coord1)
  have hψ_supp_sub : Function.support ψ ⊆ Icc (-1 : ℝ) 1 :=
    fun y hy ↦ Ioo_subset_Icc_self (hψ_tsupp (subset_tsupport ψ hy))
  have hζ_supp (m : ℕ) : HasCompactSupport (ζ m) ∧ tsupport (ζ m) ⊆ (channelStrip : Set _) := by
    have hsub : Function.support (ζ m) ⊆
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
          (Set.univ.pi ![Icc (-(m + 2 : ℝ)) (m + 2 : ℝ), tsupport ψ]) := by
      intro p hp
      rw [Function.mem_support, mul_ne_zero_iff] at hp
      have hx : |p 0| ≤ m + 2 := by
        by_contra hlt; push Not at hlt
        exact hp.1 (cutoffXFn_eq_zero (by linarith))
      refine ⟨![p 0, p 1], fun i _ ↦ ?_, by ext i; fin_cases i <;> rfl⟩
      fin_cases i
      · exact abs_le.1 hx
      · exact subset_tsupport ψ (Function.mem_support.2 hp.2)
    have hK_ts : IsCompact (tsupport ψ) :=
      IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
        (closure_minimal hψ_supp_sub isClosed_Icc)
    have hK : IsCompact ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.univ.pi ![Icc (-(m + 2 : ℝ)) (m + 2 : ℝ), tsupport ψ])) :=
      (isCompact_univ_pi fun i ↦ by fin_cases i <;> [exact isCompact_Icc; exact hK_ts]).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    refine ⟨HasCompactSupport.of_support_subset_isCompact hK hsub,
      (closure_minimal hsub hK.isClosed).trans ?_⟩
    rintro p ⟨v, hv, rfl⟩
    have hv1 : v 1 ∈ tsupport ψ := hv 1 (mem_univ _)
    rw [SetLike.mem_coe, mem_channelStrip_iff]
    exact hψ_tsupp hv1
  choose v hv0_mem hv_ae using fun m : ℕ ↦ Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul
    (mu := volume) (Omega := channelStrip) (p := 2) (by norm_num)
    (hζ_cd m) (hζ_supp m).1 (hζ_supp m).2 1 u
  have hpart (m : ℕ) :=
    partX_partY_mul_sep (contDiff_cutoffXFn (m + 1 : ℝ)) hψ_cd (hv_ae m)
  have hu_ae : (Wkp.value 1 u : _ → ℝ) =ᵐ[μStrip] fun p ↦ ψ (p 1) * Wkp.value 1 u p := by
    have hv0_strip : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂μStrip,
        p 1 ∉ Icc a₂ b₁ → Wkp.value 1 vw p = 0 :=
      ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (by simpa only [Measure.restrict_univ] using hv0)
    filter_upwards [Wkp.value_restrictL_ae (U := channelStrip) le_top 1 vw, hv0_strip]
      with p hres hp0
    by_cases hmem : p 1 ∈ Icc a₂ b₁
    · rw [hψ_one (p 1) hmem, one_mul]
    · rw [show Wkp.value 1 u p = Wkp.value 1 vw p from hres, hp0 hmem, mul_zero]
  have hdψ0 : (fun p : EuclideanSpace ℝ (Fin 2) ↦ deriv ψ (p 1) * Wkp.value 1 u p) =ᵐ[μStrip]
      0 := by
    have hv0_strip : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂μStrip,
        p 1 ∉ Icc a₂ b₁ → Wkp.value 1 vw p = 0 :=
      ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (by simpa only [Measure.restrict_univ] using hv0)
    filter_upwards [Wkp.value_restrictL_ae (U := channelStrip) le_top 1 vw, hv0_strip]
      with p hres hp0
    dsimp only [Pi.zero_apply]
    by_cases hmem : p 1 ∈ Icc a₂ b₁
    · rw [hψ_dzero (p 1) hmem, zero_mul]
    · rw [show Wkp.value 1 u p = Wkp.value 1 vw p from hres, hp0 hmem, mul_zero]
  have hu_d_ae : ((partXL 0 u : _ → ℝ) =ᵐ[μStrip] fun p ↦ ψ (p 1) * partXL 0 u p) ∧
      ((partYL 0 u : _ → ℝ) =ᵐ[μStrip] fun p ↦ ψ (p 1) * partYL 0 u p) := by
    have h1u : (Wkp.value 1 u : _ → ℝ) =ᵐ[μStrip]
        fun p ↦ (1 : ℝ) * ψ (p 1) * Wkp.value 1 u p := by
      filter_upwards [hu_ae] with p hp; rw [one_mul]; exact hp
    have hp := partX_partY_mul_sep contDiff_const hψ_cd h1u
    refine ⟨?_, ?_⟩
    · filter_upwards [hp.1] with p hpx
      have h0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) (p 0) = 0 := by simp
      rw [one_mul, h0, zero_mul, zero_mul, add_zero] at hpx
      exact hpx
    · filter_upwards [hp.2, hdψ0] with p hpy hd0
      have h0 : deriv ψ (p 1) * Wkp.value 1 u p = 0 := hd0
      rw [one_mul, one_mul, h0, add_zero] at hpy
      exact hpy
  have hcx_abs (m : ℕ) (x : ℝ) : |cutoffXFn (m + 1 : ℝ) x - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [cutoffXFn_nonneg (m + 1 : ℝ) x],
      by linarith [cutoffXFn_le_one (m + 1 : ℝ) x]⟩
  have htend_mul (f : Lp ℝ 2 μStrip) :
      Tendsto (fun m : ℕ ↦ ∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * f p) ^ 2 ∂μStrip)
        atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (μ := μStrip) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ (f p) ^ 2)
      (fun m ↦ ((((contDiff_cutoffXFn (m + 1 : ℝ)).continuous.comp
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).sub
          continuous_const).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).pow 2)
      ((Lp.memLp f).integrable_sq) (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (cutoffXFn (m + 1 : ℝ) (p 0) - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hcx_abs m (p 0)) 2).trans_eq (one_pow 2)
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    · have hcut : Tendsto (fun m : ℕ ↦ cutoffXFn (m + 1 : ℝ) (p 0)) atTop (𝓝 1) := by
        obtain ⟨N, hN⟩ := exists_nat_ge |p 0|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        have hle : |p 0| ≤ (m + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ_of_le hm)
        exact (cutoffXFn_eq_one hle).symm
      simpa only [sub_self, zero_mul, zero_pow two_ne_zero] using
        ((hcut.sub_const (1 : ℝ)).mul_const (f p)).pow 2
  have htend_dx :
      Tendsto (fun m : ℕ ↦ ∫ p, (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) *
        Wkp.value 1 u p) ^ 2 ∂μStrip) atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hψ_cd.continuous.continuousOn
    have hψ_bd (y : ℝ) : |ψ y| ≤ max B 0 := by
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · exact (Real.norm_eq_abs _ ▸ hB y hy).trans (le_max_left _ _)
      · have hy0 : ψ y = 0 := by
          by_contra hne; exact hy (hψ_supp_sub (Function.mem_support.2 hne))
        rw [hy0, abs_zero]; exact le_max_right _ _
    let C : ℝ := (2 * M * max B 0) ^ 2
    rw [← MeasureTheory.integral_zero (μ := μStrip) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ C * (Wkp.value 1 u p) ^ 2)
      (fun m ↦ (((((contDiff_cutoffXFn (m + 1 : ℝ)).continuous_deriv (by simp)).comp
          (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mul
        (hψ_cd.continuous.comp (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).pow 2)
      (((Lp.memLp (Wkp.value 1 u)).integrable_sq).const_mul C)
      (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
      have h1 : (deriv (cutoffXFn (m + 1 : ℝ)) (p 0)) ^ 2 ≤ (2 * M) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_cutoffXFn_le _ hM _) 2
      have h2 : (ψ (p 1)) ^ 2 ≤ (max B 0) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd (p 1)) 2
      calc (deriv (cutoffXFn (m + 1 : ℝ)) (p 0)) ^ 2 * (ψ (p 1)) ^ 2 * (Wkp.value 1 u p) ^ 2
          ≤ (2 * M) ^ 2 * (max B 0) ^ 2 * (Wkp.value 1 u p) ^ 2 := by gcongr
        _ = C * (Wkp.value 1 u p) ^ 2 := by simp only [C, mul_pow]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |p 0|
      refine eventually_atTop.2 ⟨N + 1, fun m hm ↦ ?_⟩
      have hlt : |p 0| < (m + 1 : ℝ) := hN.trans (by exact_mod_cast (by omega : N < m + 1))
      have heq : cutoffXFn (m + 1 : ℝ) =ᶠ[𝓝 (p 0)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (a := -((m + 1 : ℝ))) (b := (m + 1 : ℝ))
          (abs_lt.1 hlt).1 (abs_lt.1 hlt).2] with t ht
        exact cutoffXFn_eq_one (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      dsimp only
      rw [heq.deriv_eq]; simp
  have hnorm_sq_tend : Tendsto (fun m : ℕ ↦ ‖v m - u‖ ^ 2) atTop (𝓝 0) := by
    have hle_sum (m : ℕ) : ‖v m - u‖ ^ 2 ≤
        (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * Wkp.value 1 u p) ^ 2 ∂μStrip) +
        2 * (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p) ^ 2 ∂μStrip) +
        2 * (∫ p, (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) *
          Wkp.value 1 u p) ^ 2 ∂μStrip) +
        (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partYL 0 u p) ^ 2 ∂μStrip) := by
      rw [norm_sq_wkp1_eq_sum (v m - u), lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
        lp_norm_sq_eq_integral']
      have hval_eq : ∫ p, ‖(Wkp.value 1 (v m - u) : _ → ℝ) p‖ ^ 2 ∂μStrip =
          ∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * Wkp.value 1 u p) ^ 2 ∂μStrip := by
        refine integral_congr_ae ?_
        have hsub : (Wkp.value 1 (v m - u) : _ → ℝ) =ᵐ[μStrip]
            fun p ↦ Wkp.value 1 (v m) p - Wkp.value 1 u p := by
          rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_sub]
          exact Lp.coeFn_sub _ _
        filter_upwards [hsub, hv_ae m, hu_ae] with p h1 h2 h3
        rw [h1, h2]
        dsimp only [ζ]
        rw [mul_assoc, ← h3, Real.norm_eq_abs, sq_abs]
        ring
      have hdy_eq : ∫ p, ‖(partYL 0 (v m - u) : _ → ℝ) p‖ ^ 2 ∂μStrip =
          ∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partYL 0 u p) ^ 2 ∂μStrip := by
        refine integral_congr_ae ?_
        filter_upwards [map_sub (partYL 0) (v m) u ▸ Lp.coeFn_sub (partYL 0 (v m)) (partYL 0 u),
          (hpart m).2, hu_d_ae.2, hdψ0] with p h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs, sq_abs]
        have hd0 : deriv ψ (p 1) * Wkp.value 1 u p = 0 := h4
        have h3' : ψ (p 1) * partYL 0 u p = partYL 0 u p := h3.symm
        calc (cutoffXFn (m + 1 : ℝ) (p 0) * ψ (p 1) * partYL 0 u p +
                cutoffXFn (m + 1 : ℝ) (p 0) * deriv ψ (p 1) * Wkp.value 1 u p -
                partYL 0 u p) ^ 2
            = (cutoffXFn (m + 1 : ℝ) (p 0) * (ψ (p 1) * partYL 0 u p) +
                cutoffXFn (m + 1 : ℝ) (p 0) * (deriv ψ (p 1) * Wkp.value 1 u p) -
                partYL 0 u p) ^ 2 := by ring
          _ = ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partYL 0 u p) ^ 2 := by
              rw [h3', hd0, mul_zero, add_zero]; ring
      have hint_sub (f : Lp ℝ 2 μStrip) :
          Integrable (fun p ↦ ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * f p) ^ 2) μStrip :=
        ((Lp.memLp f).integrable_sq).mono'
          (((((contDiff_cutoffXFn (m + 1 : ℝ)).continuous.comp
            (EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).sub
              continuous_const).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable f)).pow 2) (.of_forall fun p ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
              have hsq : (cutoffXFn (m + 1 : ℝ) (p 0) - 1) ^ 2 ≤ 1 := by
                rw [← sq_abs]
                exact (pow_le_pow_left₀ (abs_nonneg _) (hcx_abs m (p 0)) 2).trans_eq (one_pow 2)
              exact mul_le_of_le_one_left (sq_nonneg _) hsq)
      have hdx_le : ∫ p, ‖(partXL 0 (v m - u) : _ → ℝ) p‖ ^ 2 ∂μStrip ≤
          2 * (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p) ^ 2 ∂μStrip) +
          2 * (∫ p, (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) *
            Wkp.value 1 u p) ^ 2 ∂μStrip) := by
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          hψ_cd.continuous.continuousOn
        have hψ_bd (y : ℝ) : |ψ y| ≤ max B 0 := by
          by_cases hy : y ∈ Icc (-1 : ℝ) 1
          · exact (Real.norm_eq_abs _ ▸ hB y hy).trans (le_max_left _ _)
          · have hy0 : ψ y = 0 := by
              by_contra hne; exact hy (hψ_supp_sub (Function.mem_support.2 hne))
            rw [hy0, abs_zero]; exact le_max_right _ _
        let C : ℝ := (2 * M * max B 0) ^ 2
        have hi2 : Integrable (fun p ↦ (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) *
            Wkp.value 1 u p) ^ 2) μStrip :=
          (((Lp.memLp (Wkp.value 1 u)).integrable_sq).const_mul C).mono'
            ((((((contDiff_cutoffXFn (m + 1 : ℝ)).continuous_deriv (by simp)).comp
                (EuclideanSpace.proj (0 : Fin 2) :
                  EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mul
              (hψ_cd.continuous.comp (EuclideanSpace.proj (1 : Fin 2) :
                EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable (Wkp.value 1 u))).pow 2) (.of_forall fun p ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
                have h1 : (deriv (cutoffXFn (m + 1 : ℝ)) (p 0)) ^ 2 ≤ (2 * M) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_cutoffXFn_le _ hM _) 2
                have h2 : (ψ (p 1)) ^ 2 ≤ (max B 0) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd (p 1)) 2
                calc (deriv (cutoffXFn (m + 1 : ℝ)) (p 0)) ^ 2 * (ψ (p 1)) ^ 2 *
                        (Wkp.value 1 u p) ^ 2
                    ≤ (2 * M) ^ 2 * (max B 0) ^ 2 * (Wkp.value 1 u p) ^ 2 := by gcongr
                  _ = C * (Wkp.value 1 u p) ^ 2 := by simp only [C, mul_pow])
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← integral_add ((hint_sub (partXL 0 u)).const_mul 2) (hi2.const_mul 2)]
        refine MeasureTheory.integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
          (((hint_sub (partXL 0 u)).const_mul 2).add (hi2.const_mul 2)) ?_
        filter_upwards [map_sub (partXL 0) (v m) u ▸ Lp.coeFn_sub (partXL 0 (v m)) (partXL 0 u),
          (hpart m).1, hu_d_ae.1] with p h1 h2 h3
        rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs, sq_abs]
        have h3' : ψ (p 1) * partXL 0 u p = partXL 0 u p := h3.symm
        calc (cutoffXFn (m + 1 : ℝ) (p 0) * ψ (p 1) * partXL 0 u p +
                deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) * Wkp.value 1 u p -
                partXL 0 u p) ^ 2
            = ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p +
                deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) * Wkp.value 1 u p) ^ 2 := by
              rw [mul_assoc (cutoffXFn _ _), h3']; ring
          _ ≤ 2 * ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p) ^ 2 +
              2 * (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) * Wkp.value 1 u p) ^ 2 := by
              nlinarith [sq_nonneg ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p -
                deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) * Wkp.value 1 u p)]
      linarith
    have hrhs : Tendsto (fun m : ℕ ↦
        (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * Wkp.value 1 u p) ^ 2 ∂μStrip) +
        2 * (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partXL 0 u p) ^ 2 ∂μStrip) +
        2 * (∫ p, (deriv (cutoffXFn (m + 1 : ℝ)) (p 0) * ψ (p 1) *
          Wkp.value 1 u p) ^ 2 ∂μStrip) +
        (∫ p, ((cutoffXFn (m + 1 : ℝ) (p 0) - 1) * partYL 0 u p) ^ 2 ∂μStrip)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((((htend_mul (Wkp.value 1 u)).add ((htend_mul (partXL 0 u)).const_mul 2)).add
          (htend_dx.const_mul 2)).add (htend_mul (partYL 0 u)))
    exact squeeze_zero (fun m ↦ sq_nonneg _) hle_sum hrhs
  have htend : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
  exact (wkp0Submodule volume channelStrip 2 1).isClosed.mem_of_tendsto htend
    (Eventually.of_forall hv0_mem)

private lemma mem_wkp0Strip_of_shift_band (w : Wkp volume ⊤ 2 1) (dir δ : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ s : ℝ, 0 < s → s < δ → ∃ a₁ a₂ b₁ b₂ : ℝ,
      -1 < a₁ ∧ a₁ < a₂ ∧ a₂ ≤ b₁ ∧ b₁ < b₂ ∧ b₂ < 1 ∧
      ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
        p 1 ∉ Icc a₂ b₁ → Wkp.value 1 (Wkp.translate ((dir * s) • eY) 1 w) p = 0) :
    Wkp.restrictL (U := channelStrip) le_top 1 w ∈ wkp0Submodule volume channelStrip 2 1 := by
  have hs_tendsto : Tendsto (fun n : ℕ ↦ δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htrans_lim : Tendsto (fun n : ℕ ↦
      Wkp.restrictL (U := channelStrip) le_top 1
        (Wkp.translate ((dir * (δ / (2 * ((n : ℝ) + 1)))) • eY) 1 w))
      atTop (𝓝 (Wkp.restrictL (U := channelStrip) le_top 1 w)) := by
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
        Wkp.restrictL (U := channelStrip) le_top 1 (Wkp.translate v 1 w) :=
      (Wkp.restrictL (mu := volume) (p := 2) (U := channelStrip) le_top 1).continuous.comp
        (Wkp.continuous_translate (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 1 w)
    have harg : Tendsto
        (fun n : ℕ ↦ (dir * (δ / (2 * ((n : ℝ) + 1)))) • eY) atTop (𝓝 0) := by
      have h0 := (hs_tendsto.const_mul dir).smul_const eY
      simpa only [mul_zero, zero_smul] using h0
    simpa only [Function.comp_def, Wkp.translate_zero] using hcont.continuousAt.tendsto.comp harg
  refine (wkp0Submodule volume channelStrip 2 1).isClosed.mem_of_tendsto htrans_lim
    (Eventually.of_forall fun n ↦ ?_)
  set s : ℝ := δ / (2 * ((n : ℝ) + 1))
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < δ := by
    have h2 : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith
    exact div_lt_self hδ h2
  obtain ⟨a₁, a₂, b₁, b₂, ha1, ha12, hab, hb12, hb2, hv0⟩ := hsupp s hs_pos hs_lt
  let a₂' : ℝ := (a₁ + a₂) / 2
  let b₁' : ℝ := (b₁ + b₂) / 2
  have ha2' : a₂' < a₂ := by dsimp only [a₂']; linarith
  have hb1' : b₁ < b₁' := by dsimp only [b₁']; linarith
  let ψ : ℝ → ℝ := fun y ↦
    Real.smoothTransition ((y - a₁) / (a₂' - a₁)) *
      Real.smoothTransition ((b₂ - y) / (b₂ - b₁'))
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hψ_tsupp : tsupport ψ ⊆ Ioo (-1 : ℝ) 1 := by
    have h1 : Function.support ψ ⊆ Icc a₁ b₂ := by
      intro y hy
      rw [Function.mem_support] at hy
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hle : (y - a₁) / (a₂' - a₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp only [a₂']; linarith)
        exact hy (by dsimp only [ψ]; rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul])
      · by_contra hgt
        have hle : (b₂ - y) / (b₂ - b₁') ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp only [b₁']; linarith)
        exact hy (by dsimp only [ψ]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero])
    exact (closure_minimal h1 isClosed_Icc).trans fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hψ_one_Ioo : ∀ y ∈ Ioo a₂' b₁', ψ y = 1 := fun y hmem ↦ by
    have ha : 1 ≤ (y - a₁) / (a₂' - a₁) :=
      (one_le_div (by dsimp only [a₂']; linarith)).2 (by linarith [hmem.1])
    have hb : 1 ≤ (b₂ - y) / (b₂ - b₁') :=
      (one_le_div (by dsimp only [b₁']; linarith)).2 (by linarith [hmem.2])
    dsimp only [ψ]
    rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]
  have hψ_one : ∀ y ∈ Icc a₂ b₁, ψ y = 1 := fun y hmem ↦
    hψ_one_Ioo y ⟨lt_of_lt_of_le ha2' hmem.1, lt_of_le_of_lt hmem.2 hb1'⟩
  have hψ_dzero : ∀ y ∈ Icc a₂ b₁, deriv ψ y = 0 := fun y hmem ↦ by
    have hev : ψ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (a := a₂') (b := b₁')
        (lt_of_lt_of_le ha2' hmem.1) (lt_of_le_of_lt hmem.2 hb1')] with t ht
      exact hψ_one_Ioo t ht
    rw [hev.deriv_eq]; simp
  exact wkp_restrictL_mem_wkp0_of_cutoff (Wkp.translate ((dir * s) • eY) 1 w) ψ hψ_cd
    hψ_tsupp hψ_one hψ_dzero hv0

private lemma mem_wkp0Strip_shift_half (u : Wkp volume channelStrip 2 1)
    (uTop : Wkp volume ⊤ 2 1)
    (huTop_val : Wkp.value 1 uTop =
      extendByZeroLpₗᵢ ℝ volume measurableSet_channelStrip.nullMeasurableSet
        (subset_univ _) (Wkp.value 1 u))
    (η : ℝ → ℝ) (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) {M : ℝ} (hM_nn : 0 ≤ M)
    (hη_bd : ∀ y, |η y| ≤ M) (hη_d : ∀ y, |deriv η y| ≤ M) (dir : ℝ)
    (hvan : ∀ (s : ℝ), 0 < s → s < 1 / 4 → ∃ a₁ a₂ b₁ b₂ : ℝ,
      -1 < a₁ ∧ a₁ < a₂ ∧ a₂ ≤ b₁ ∧ b₁ < b₂ ∧ b₂ < 1 ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ∉ Icc a₂ b₁ →
        (p + (dir * s) • eY) ∉ (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) ∨
          η ((p + (dir * s) • eY) 1) = 0) :
    ∃ uH : Wkp volume ⊤ 2 1,
      (Wkp.value 1 uH : _ → ℝ) =ᵐ[volume] (fun p ↦ η (p 1) * Wkp.value 1 uTop p) ∧
      Wkp.restrictL (U := channelStrip) le_top 1 uH ∈
        wkp0Submodule volume channelStrip 2 1 := by
  obtain ⟨uH, huH_ae⟩ := exists_mul_coord1_wkpTop uTop η hη_cd hM_nn hη_bd hη_d
  refine ⟨uH, huH_ae, ?_⟩
  refine mem_wkp0Strip_of_shift_band uH dir (1 / 4) (by norm_num) fun s hs0 hslt ↦ ?_
  obtain ⟨a₁, a₂, b₁, b₂, ha1, ha12, hab, hb12, hb2, hcase⟩ := hvan s hs0 hslt
  refine ⟨a₁, a₂, b₁, b₂, ha1, ha12, hab, hb12, hb2, ?_⟩
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + (dir * s) • eY)
      volume volume :=
    (measurePreserving_add_right volume ((dir * s) • eY)).quasiMeasurePreserving
  have hval_uH := hqmp.ae huH_ae
  have hext := hqmp.ae (by
    simpa only [Opens.coe_top, Measure.restrict_univ, ← huTop_val] using
      ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ measurableSet_channelStrip.nullMeasurableSet
        (subset_univ _) (Wkp.value 1 u))
  have htr : (Wkp.value 1 (Wkp.translate ((dir * s) • eY) 1 uH) : _ → ℝ) =ᵐ[volume]
      (Wkp.value 1 uH) ∘ (· + (dir * s) • eY) := by
    rw [Wkp.value_translate]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Measure.coeFn_translateLp ((dir * s) • eY) (Wkp.value 1 uH)
  filter_upwards [htr, hval_uH, hext] with p hp1 hp2 hp3 hnot
  have hv_val : Wkp.value 1 (Wkp.translate ((dir * s) • eY) 1 uH) p =
      η ((p + (dir * s) • eY) 1) * Wkp.value 1 uTop (p + (dir * s) • eY) := by
    rw [hp1, Function.comp_apply, hp2]
  rw [hv_val]
  rcases hcase p hnot with hnotin | h0
  · have hzero : Wkp.value 1 uTop (p + (dir * s) • eY) = 0 := hp3 hnotin
    rw [hzero, mul_zero]
  · rw [h0, zero_mul]

/-- Converse zero-wall-trace criterion on `channelStrip`: if `u ∈ W^{1,2}(S)` has an
`H₀¹(-1, 1; ℂ)` representative for almost every horizontal Fourier mode
`stripRealFourierLI (Wkp.value 1 u) ξ`, then `u ∈ W₀^{1,2}(S)`. -/
theorem mem_wkp0Strip_of_h1Zero_fourier (u : Wkp volume channelStrip 2 1)
    (h_h1z : ∀ᵐ ξ : ℝ ∂volume, ∃ w : H1ZeroComplex,
      w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ)) :
    u ∈ wkp0Submodule volume channelStrip 2 1 := by
  obtain ⟨uTop, huTop_val, huTop_res⟩ := exists_extend_uTop u h_h1z
  let ηM : ℝ → ℝ := fun y ↦ Real.smoothTransition (1 - 2 * y)
  let ηP : ℝ → ℝ := fun y ↦ 1 - ηM y
  have hηM_cd : ContDiff ℝ (⊤ : ℕ∞) ηM :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hηP_cd : ContDiff ℝ (⊤ : ℕ∞) ηP := contDiff_const.sub hηM_cd
  obtain ⟨B, hB_nn, hB⟩ := smoothTransition_deriv_bound
  let M : ℝ := max 1 (2 * B)
  have hM_nn : 0 ≤ M := by positivity
  have hηM_bd (y : ℝ) : |ηM y| ≤ M := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (le_max_left _ _)
  have hηP_bd (y : ℝ) : |ηP y| ≤ M := by
    have hnn : 0 ≤ ηP y := sub_nonneg.2 (Real.smoothTransition.le_one _)
    have hle : ηP y ≤ 1 := sub_le_self 1 (Real.smoothTransition.nonneg _)
    rw [abs_of_nonneg hnn]
    exact hle.trans (le_max_left _ _)
  have hηM_d (y : ℝ) : |deriv ηM y| ≤ M := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_sub 1
    have hd : HasDerivAt ηM (deriv Real.smoothTransition (1 - 2 * y) * (-2)) y :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt.comp
        y h1
    rw [hd.deriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right (hB _) (by norm_num)).trans
      (by rw [mul_comm]; exact le_max_right _ _)
  have hηP_d (y : ℝ) : |deriv ηP y| ≤ M := by
    have hd : deriv ηP y = -deriv ηM y := by simp [ηP]
    rw [hd, abs_neg]; exact hηM_d y
  obtain ⟨uM, huM_ae, hM_mem⟩ :=
    mem_wkp0Strip_shift_half u uTop huTop_val ηM hηM_cd hM_nn hηM_bd hηM_d (-1)
      fun s hs0 hslt ↦ ⟨-1 + s / 2, -1 + s, 1 / 2 + s, 7 / 8, by linarith, by linarith,
        by linarith, by linarith, by norm_num, fun p hnot ↦ by
          have hcoord : (p + (-1 * s) • eY) 1 = p 1 - s := by simp [eY_one]; ring
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · left; rw [SetLike.mem_coe, mem_channelStrip_iff, not_and_or, not_lt, not_lt]
            left; rw [hcoord]; linarith
          · right; rw [hcoord]; exact Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  obtain ⟨uP, huP_ae, hP_mem⟩ :=
    mem_wkp0Strip_shift_half u uTop huTop_val ηP hηP_cd hM_nn hηP_bd hηP_d 1
      fun s hs0 hslt ↦ ⟨-3 / 8, -s, 1 - s, 1 - s / 2, by norm_num, by linarith, by linarith,
        by linarith, by linarith, fun p hnot ↦ by
          have hcoord : (p + (1 * s) • eY) 1 = p 1 + s := by simp [eY_one]
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · right; rw [hcoord]
            exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by linarith)).symm
          · left; rw [SetLike.mem_coe, mem_channelStrip_iff, not_and_or, not_lt, not_lt]
            right; rw [hcoord]; linarith⟩
  have hsum : uM + uP = uTop := by
    apply Wkp.ext 1; apply Lp.ext
    refine ae_restrict_of_ae ?_
    have hadd : (Wkp.value 1 (uM + uP) : _ → ℝ) =ᵐ[volume]
        fun p ↦ Wkp.value 1 uM p + Wkp.value 1 uP p := by
      rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_add]
      have h : ((Wkp.valueL 1 uM + Wkp.valueL 1 uP :
          Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _))) : _ → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)]
          fun p ↦ Wkp.valueL 1 uM p + Wkp.valueL 1 uP p :=
        Lp.coeFn_add (Wkp.valueL 1 uM) (Wkp.valueL 1 uP)
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    filter_upwards [hadd, huM_ae, huP_ae] with p h1 h2 h3
    rw [h1, h2, h3, ← add_mul, show ηM (p 1) + ηP (p 1) = 1 from by simp [ηP], one_mul]
  have hres_sum : Wkp.restrictL (U := channelStrip) le_top 1 uM +
      Wkp.restrictL (U := channelStrip) le_top 1 uP = u := by
    rw [← map_add, hsum, huTop_res]
  rw [← hres_sum]
  exact add_mem hM_mem hP_mem

end ZeroWallConverse

end TauCeti.PDE.ChannelStokes
