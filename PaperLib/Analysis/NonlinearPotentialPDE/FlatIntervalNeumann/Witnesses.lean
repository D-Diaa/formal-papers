/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.NonlinearPotentialPDE.FlatIntervalNeumann.Eigenvalue
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Base-Case Witnesses and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)

This module under standard Lean axioms supplies unconditional base-case witnesses and
hypothesis-sharpness
counterexamples for the Lindqvist variational eigenpair theorem and the Tolksdorf--Lieberman
regularity theorem in `PaperLib.Analysis.NonlinearPotentialPDE.TolksdorfLieberman`, built on
the flat compact Riemannian interval `WithMetric (flatIccMetric a b)`.

## Main declarations

* Base-case (under standard Lean axioms) witnesses: `TauCeti.Manifold.lindqvist_baseCase_Icc_pi`,
  `TauCeti.Manifold.lindqvist_baseCase_Icc_two_pi`,
  `TauCeti.Manifold.tolksdorfLieberman_baseCase_cos`,
  `TauCeti.Manifold.tolksdorfLieberman_baseCase_cos_two`.
* Under standard Lean axioms, hypothesis-sharpness counterexamples:
  `TauCeti.Manifold.firstNeumannPLaplaceEigenvalue_disconnected_eq_zero`,
  `TauCeti.Manifold.linear_harmonic_fails_neumannBC_and_weakEigenfunction`,
  `TauCeti.Manifold.pointModified_zero_isWeakEigenfunction_not_contMDiff`.

## References

* P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, SpringerBriefs in Mathematics,
  Springer, 2019, ISBN 978-3-030-14500-2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology Fact.Manifold PaperLib
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

private lemma integral_abs_rpow_pos_of_continuous {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hu : Continuous u) {x₀ : M} (hx₀ : u x₀ ≠ 0) : 0 < ∫ x, |u x| ^ p ∂μ := by
  have hint : Integrable (fun x ↦ |u x| ^ p) μ :=
    (hu.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_contra! hle
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hsub : {x : M | 0 < |u x|} ⊆ {x : M | ¬ |u x| ^ p = 0} :=
    fun _ hx h0 ↦ (Real.rpow_pos_of_pos hx p).ne' h0
  exact ((isOpen_lt (continuous_const (y := (0 : ℝ))) hu.abs).measure_pos μ
    ⟨x₀, abs_pos.mpr hx₀⟩).ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma deriv_cos_mul (freq t : ℝ) :
    deriv (fun s ↦ Real.cos (freq * s)) t = -freq * Real.sin (freq * t) ∧
      deriv (deriv (fun s ↦ Real.cos (freq * s))) t = -(freq ^ 2) * Real.cos (freq * t) := by
  have hd1 : ∀ s, deriv (fun r ↦ Real.cos (freq * r)) s = -freq * Real.sin (freq * s) := fun s ↦ by
    rw [(show HasDerivAt (fun r ↦ Real.cos (freq * r)) (-Real.sin (freq * s) * freq) s by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_cos (freq * s)).comp s ((hasDerivAt_id s).const_mul freq)).deriv]; ring
  refine ⟨hd1 t, ?_⟩
  rw [show deriv (fun s ↦ Real.cos (freq * s)) = fun s ↦ -freq * Real.sin (freq * s) from
      funext hd1,
    (show HasDerivAt (fun s ↦ -freq * Real.sin (freq * s)) (-freq * (Real.cos (freq * t) * freq)) t
      by simpa only [Function.comp_def, mul_one] using
        ((Real.hasDerivAt_sin (freq * t)).comp t ((hasDerivAt_id t).const_mul freq)).const_mul
          (-freq)).deriv]
  ring

private lemma abs_sub_flatIccCoord_le_riemannianEDist {a b : ℝ} [hab : Fact (a < b)]
    {x y : WithMetric (flatIccMetric a b)} :
    |flatIccCoord a b x - flatIccCoord a b y| ≤ (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal := by
  have _ : PreconnectedSpace (WithMetric (flatIccMetric a b)) :=
    (WithMetric.homeomorph (flatIccMetric a b)).symm.surjective.denseRange.preconnectedSpace
      (WithMetric.homeomorph (flatIccMetric a b)).symm.continuous
  refine (ENNReal.toReal_ofReal (abs_nonneg _)) ▸ ENNReal.toReal_mono
    (Manifold.riemannianEDist_ne_top (𝓡∂ 1) x y)
    (Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_)
  let f : ℝ → ℝ := flatIccCoord a b ∘ γ
  have hf_cd : ContDiffOn ℝ 1 f (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_flatIccCoord (k := 1)).comp_contMDiffOn hγ)
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hf_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hderiv_int : IntervalIntegrable (deriv f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ((hf_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht ↦
        (hf_deriv t ht).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))) measurableSet_Ioo
  have hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, |deriv f t| = ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1‖ := fun t ht ↦ by
    have hd : deriv f t =
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) (γ t) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1) := by
      rw [show deriv f t = mfderiv 𝓘(ℝ) 𝓘(ℝ) f t 1 by rw [mfderiv_eq_fderiv]; rfl]
      exact congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_comp t
        ((contMDiff_flatIccCoord (k := 1)).mdifferentiableAt one_ne_zero)
        ((hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero))
    have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv
      (γ t) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1) (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1)
    rw [inner_tangentSpace_vectorSpace] at hiso
    have hsq : |deriv f t| ^ 2 = ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hiso, ← hd, sq_abs]
      change deriv f t ^ 2 = deriv f t * deriv f t; rw [sq]
    nlinarith [abs_nonneg (deriv f t), norm_nonneg (mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1)]
  calc
    ENNReal.ofReal |flatIccCoord a b x - flatIccCoord a b y|
        ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv f t|) := ENNReal.ofReal_le_ofReal (by
          rw [show |flatIccCoord a b x - flatIccCoord a b y| = |f 1 - f 0| by
              rw [abs_sub_comm]; simp [f, hγ0, hγ1],
            ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
              hf_cd.continuousOn hf_deriv hderiv_int]
          exact intervalIntegral.abs_integral_le_integral_abs zero_le_one)
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f t| := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hderiv_int.abs)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) (𝓡∂ 1) γ t 1‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hspeed t ht, ofReal_norm]
    _ = Manifold.pathELength (𝓡∂ 1) γ 0 1 := Manifold.pathELength_eq_lintegral_mfderiv_Ioo.symm

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses for Lindqvist and Tolksdorf--Lieberman
-/

section StandardAxiomsBaseCases

private lemma lindqvist_baseCase_Icc (L : ℝ) [hL : Fact (0 < L)] :
    let M := WithMetric (flatIccMetric 0 L)
    firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2 = (Real.pi / L) ^ 2 ∧
      0 < firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2 ∧
      (∃ u : M → ℝ, u ∈ neumannZeroMeanCone (M := M) (𝓡∂ 1) 2 ∧
        IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2
          (firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2) u ∧
        ∃ g : (x : M) → TangentSpace (𝓡∂ 1) x, HasWeakMGradientLp (𝓡∂ 1) 2 u g ∧
          pRayleighQuotientOf (𝓡∂ 1) 2 u g = firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2) ∧
      (∀ (v : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ 1) x),
        HasWeakMGradientLp (𝓡∂ 1) 2 v g →
        (∫ x, signedPower 2 (v x) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) = 0 →
        firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2 *
            (∫ x, |v x| ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) ≤
          ∫ x, ‖g x‖ ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) := by
  have hlam := PDE.firstNeumannPLaplaceEigenvalue_flatIcc_two L
  obtain ⟨hcone, heig, hray⟩ :=
    PDE.cos_mode_mem_neumannZeroMeanCone_and_eigenpair (L := L) (k := 1) one_pos
  simp only [Nat.cast_one, one_mul] at hcone heig hray
  exact ⟨hlam, hlam ▸ sq_pos_of_pos (div_pos Real.pi_pos hL.out),
    ⟨_, hcone, hlam ▸ (isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr ⟨_, heig⟩,
      _, ((isWeakNeumannPLaplaceEigenpair_iff _ _ _ _ _).mp heig).1, hray.trans hlam.symm⟩,
    fun _ _ hg hmean ↦ hlam ▸ PDE.neumann_wirtinger_flatIcc_weak hg hmean⟩

/-- **Base-Case (under standard Lean axioms) Witness 1 for Lindqvist**: on `[0, π]` at `p = 2`,
`λ_{1,2} = 1 > 0`,
attained in `neumannZeroMeanCone`, with sharp `2`-Poincaré inequality. -/
theorem lindqvist_baseCase_Icc_pi :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2 = 1 ∧
      (∃ u : M → ℝ, u ∈ neumannZeroMeanCone (M := M) (𝓡∂ 1) 2 ∧
        IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 1 u ∧
        ∃ g : (x : M) → TangentSpace (𝓡∂ 1) x, HasWeakMGradientLp (𝓡∂ 1) 2 u g ∧
          pRayleighQuotientOf (𝓡∂ 1) 2 u g = 1) ∧
      (∀ (v : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ 1) x),
        HasWeakMGradientLp (𝓡∂ 1) 2 v g →
        (∫ x, signedPower 2 (v x) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) = 0 →
        (∫ x, |v x| ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) ≤
          ∫ x, ‖g x‖ ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨hlam, -, hex, hpoinc⟩ := lindqvist_baseCase_Icc Real.pi
  rw [div_self Real.pi_ne_zero, one_pow] at hlam
  refine ⟨hlam, ?_, fun v g hg hmean ↦ by simpa only [hlam, one_mul] using hpoinc v g hg hmean⟩
  simpa only [hlam] using hex

/-- **Base-Case (under standard Lean axioms) Witness 2 for Lindqvist**: on `[0, 2π]` at `p = 2`,
`λ_{1,2} = 1/4 > 0`,
attained in `neumannZeroMeanCone`, with sharp `2`-Poincaré inequality. -/
theorem lindqvist_baseCase_Icc_two_pi :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let M := WithMetric (flatIccMetric 0 (2 * Real.pi))
    firstNeumannPLaplaceEigenvalue (M := M) (𝓡∂ 1) 2 = 1 / 4 ∧
      (∃ u : M → ℝ, u ∈ neumannZeroMeanCone (M := M) (𝓡∂ 1) 2 ∧
        IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 (1 / 4) u ∧
        ∃ g : (x : M) → TangentSpace (𝓡∂ 1) x, HasWeakMGradientLp (𝓡∂ 1) 2 u g ∧
          pRayleighQuotientOf (𝓡∂ 1) 2 u g = 1 / 4) ∧
      (∀ (v : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ 1) x),
        HasWeakMGradientLp (𝓡∂ 1) 2 v g →
        (∫ x, signedPower 2 (v x) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) = 0 →
        (1 / 4 : ℝ) * (∫ x, |v x| ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) ≤
          ∫ x, ‖g x‖ ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hval : (Real.pi / (2 * Real.pi)) ^ 2 = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
  obtain ⟨hlam, -, hex, hpoinc⟩ := lindqvist_baseCase_Icc (2 * Real.pi)
  rw [hval] at hlam
  refine ⟨hlam, ?_, fun v g hg hmean ↦ by simpa only [hlam] using hpoinc v g hg hmean⟩
  simpa only [hlam] using hex

private lemma tolksdorfLieberman_baseCase_mode {k : ℕ} (hk : 0 < k) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    let u : M → ℝ := fun x ↦ Real.cos ((k : ℝ) * flatIccCoord 0 Real.pi x)
    IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 ((k : ℝ) ^ 2) u ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 ((k : ℝ) ^ 2) u (mgradient (𝓡∂ 1) u) ∧
      (∀ x y : M,
        |u x - u y| ≤
          ((k : ℝ) ^ 2 + (k : ℝ)) * Real.sqrt Real.pi *
            (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ (1 / 2 : ℝ) ∧
        |‖mgradient (𝓡∂ 1) u x‖ - ‖mgradient (𝓡∂ 1) u y‖| ≤
          ((k : ℝ) ^ 2 + (k : ℝ)) * Real.sqrt Real.pi *
            (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ (1 / 2 : ℝ)) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (0 + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (0 + 1)) u x) (unitOutwardNormal (n := 0) hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 2 u x ∧
        pLaplaceBeltrami (𝓡∂ 1) 2 u x = -((k : ℝ) ^ 2) * signedPower 2 (u x)) ∧
      (∀ x : M, x ∉ (𝓡∂ 1).boundary M → mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 3 u x) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let h : ℝ → ℝ := fun t ↦ Real.cos ((k : ℝ) * t)
  let u : WithMetric (flatIccMetric 0 Real.pi) → ℝ :=
    fun x ↦ Real.cos ((k : ℝ) * flatIccCoord 0 Real.pi x)
  have hu_eq : u = h ∘ flatIccCoord 0 Real.pi := rfl
  have hh_inf : ContDiff ℝ ∞ h := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hu_inf : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ u := hh_inf.contMDiff.comp contMDiff_flatIccCoord
  obtain ⟨-, heig0, -⟩ :=
    PDE.cos_mode_mem_neumannZeroMeanCone_and_eigenpair (L := Real.pi) (k := k) hk
  rw [show (fun x : WithMetric (flatIccMetric 0 Real.pi) ↦
      Real.cos ((k : ℝ) * Real.pi * flatIccCoord 0 Real.pi x / Real.pi)) = u from funext fun x ↦ by
        simp only [u]; congr 1; field_simp [Real.pi_ne_zero],
    show ((k : ℝ) * Real.pi / Real.pi) ^ 2 = (k : ℝ) ^ 2 by field_simp [Real.pi_ne_zero]] at heig0
  refine ⟨(isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr ⟨_, heig0⟩,
    hu_inf.of_le (by simp), heig0, ?_, ?_, ?_, fun _ _ _ ↦ (hu_inf.of_le (by simp)).contMDiffAt⟩
  · intro x y
    have hbd : |flatIccCoord 0 Real.pi x - flatIccCoord 0 Real.pi y| ≤ Real.pi := by
      rw [abs_le, flatIccCoord_def, flatIccCoord_def]
      exact ⟨by linarith [x.ofWithMetric.property.1, y.ofWithMetric.property.2],
        by linarith [x.ofWithMetric.property.2, y.ofWithMetric.property.1]⟩
    have hhalf : |flatIccCoord 0 Real.pi x - flatIccCoord 0 Real.pi y| ≤
        Real.sqrt Real.pi * (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.mul_self_sqrt (abs_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt hbd)
        (Real.sqrt_le_sqrt abs_sub_flatIccCoord_le_riemannianEDist) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcos_lip : |u x - u y| ≤
        (k : ℝ) * |flatIccCoord 0 Real.pi x - flatIccCoord 0 Real.pi y| := by
      simpa only [← mul_sub, abs_mul, abs_of_nonneg hk_nn] using Real.abs_cos_sub_cos_le
        ((k : ℝ) * flatIccCoord 0 Real.pi x) ((k : ℝ) * flatIccCoord 0 Real.pi y)
    have hgrad_lip : |‖mgradient (𝓡∂ 1) u x‖ - ‖mgradient (𝓡∂ 1) u y‖| ≤
        (k : ℝ) ^ 2 * |flatIccCoord 0 Real.pi x - flatIccCoord 0 Real.pi y| := by
      rw [hu_eq, norm_mgradient_comp_flatIccCoord (hh_inf.differentiable (by simp) _),
        norm_mgradient_comp_flatIccCoord (hh_inf.differentiable (by simp) _),
        (deriv_cos_mul (k : ℝ) _).1, (deriv_cos_mul (k : ℝ) _).1,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg hk_nn, ← mul_sub, abs_mul, abs_of_nonneg hk_nn]
      have hsin := (abs_abs_sub_abs_le_abs_sub _ _).trans
        (Real.abs_sin_sub_sin_le ((k : ℝ) * flatIccCoord 0 Real.pi x)
          ((k : ℝ) * flatIccCoord 0 Real.pi y))
      rw [← mul_sub, abs_mul, abs_of_nonneg hk_nn] at hsin; nlinarith
    have hmul_le := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (k : ℝ) ^ 2 + (k : ℝ) by positivity)
    constructor <;> nlinarith [sq_nonneg (k : ℝ),
      abs_nonneg (flatIccCoord 0 Real.pi x - flatIccCoord 0 Real.pi y)]
  · intro x hx
    change inner ℝ (mgradient (𝓡∂ (0 + 1)) (h ∘ flatIccCoord 0 Real.pi) x)
        (unitOutwardNormal (n := 0) hx) = 0
    rw [inner_mgradient_unitOutwardNormal_flatIcc hx (hh_inf.differentiable (by simp) _)]
    rcases (mem_boundary_flatIcc_iff x).mp hx with rfl | rfl <;>
      simp [h, (deriv_cos_mul (k : ℝ) _).1, Real.pi_pos, Real.sin_nat_mul_pi]
  · intro x _
    refine ⟨(hu_inf.of_le (by simp)).contMDiffAt, ?_⟩
    rw [pLaplaceBeltrami_two, show (fun x ↦ Real.cos ((k : ℝ) * flatIccCoord 0 Real.pi x)) =
        h ∘ flatIccCoord 0 Real.pi from rfl,
      laplaceBeltrami_comp_flatIccCoord (hh_inf.of_le (by simp)), (deriv_cos_mul (k : ℝ) _).2,
      signedPower_two]
    rfl

/-- **Base-Case (under standard Lean axioms) Witness 1 for Tolksdorf--Lieberman**: on `[0, π]` at `p
= 2`,
`u(x) = cos x` (`λ = 1`) satisfies all `C^{1,α}`, Neumann BC, and classical PDE conclusions. -/
theorem tolksdorfLieberman_baseCase_cos :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    let u : M → ℝ := fun x ↦ Real.cos (flatIccCoord 0 Real.pi x)
    IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 1 u ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 1 u (mgradient (𝓡∂ 1) u) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M,
        |u x - u y| ≤ C * (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ α ∧
        |‖mgradient (𝓡∂ 1) u x‖ - ‖mgradient (𝓡∂ 1) u y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ α) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (0 + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (0 + 1)) u x) (unitOutwardNormal (n := 0) hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 2 u x ∧
        pLaplaceBeltrami (𝓡∂ 1) 2 u x = -1 * signedPower 2 (u x)) ∧
      (∀ x : M, x ∉ (𝓡∂ 1).boundary M → mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 3 u x) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tolksdorfLieberman_baseCase_mode (k := 1) one_pos
  simp only [Nat.cast_one, one_mul, one_pow] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, ⟨1 / 2, by norm_num, by norm_num, _, by positivity, h4⟩, h5, h6, h7⟩

/-- **Base-Case (under standard Lean axioms) Witness 2 for Tolksdorf--Lieberman**: on `[0, π]` at `p
= 2`,
`u(x) = cos (2 x)` (`λ = 4`) satisfies all `C^{1,α}`, Neumann BC, and classical PDE conclusions. -/
theorem tolksdorfLieberman_baseCase_cos_two :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    let u : M → ℝ := fun x ↦ Real.cos (2 * flatIccCoord 0 Real.pi x)
    IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 4 u ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 4 u (mgradient (𝓡∂ 1) u) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M,
        |u x - u y| ≤ C * (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ α ∧
        |‖mgradient (𝓡∂ 1) u x‖ - ‖mgradient (𝓡∂ 1) u y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ 1) x y).toReal ^ α) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (0 + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (0 + 1)) u x) (unitOutwardNormal (n := 0) hx) = 0) ∧
      (∀ x : M, mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 2 u x ∧
        pLaplaceBeltrami (𝓡∂ 1) 2 u x = -4 * signedPower 2 (u x)) ∧
      (∀ x : M, x ∉ (𝓡∂ 1).boundary M → mgradient (𝓡∂ 1) u x ≠ 0 →
        ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) 3 u x) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tolksdorfLieberman_baseCase_mode (k := 2) two_pos
  simp only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, ⟨1 / 2, by norm_num, by norm_num, _, by positivity, h4⟩, h5, h6, h7⟩

end StandardAxiomsBaseCases

/-! ### 2. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section StandardAxiomsSharpness

/-- **Sharpness (under standard Lean axioms) Counterexample for Lindqvist (Connectedness is
essential)**: on `[0, 1] ⊕
[0, 1]`, a locally constant two-valued function balancing `∫ Φ_p(u) = 0` gives `λ_{1,p} = 0`. -/
theorem firstNeumannPLaplaceEigenvalue_disconnected_eq_zero {p : ℝ} (hp : 1 < p) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let g := (flatIccMetric (0 : ℝ) 1).sumTangentSpace (flatIccMetric (0 : ℝ) 1)
    ¬ ConnectedSpace (WithMetric g) ∧
      firstNeumannPLaplaceEigenvalue (M := WithMetric g) (𝓡∂ 1) p = 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g := (flatIccMetric (0 : ℝ) 1).sumTangentSpace (flatIccMetric (0 : ℝ) 1)
  let M := WithMetric g; let μ := TauCeti.riemannianVolume (𝓡∂ 1) M
  let U : Set M := WithMetric.ofWithMetric ⁻¹' range Sum.inl
  have hUo : IsOpen U := isOpen_range_inl.preimage WithMetric.continuous_ofWithMetric
  have hUc : IsClosed U := isClosed_range_inl.preimage WithMetric.continuous_ofWithMetric
  have hUne : U.Nonempty := ⟨WithMetric.toWithMetric g (Sum.inl ⊥), by simp [U]⟩
  have hUcne : Uᶜ.Nonempty := ⟨WithMetric.toWithMetric g (Sum.inr ⊥), by simp [U]⟩
  refine ⟨fun _ ↦ ?_, le_antisymm ?_ (firstNeumannPLaplaceEigenvalue_nonneg (𝓡∂ 1) p)⟩
  · rcases isClopen_iff.mp ⟨hUc, hUo⟩ with h | h
    · exact hUne.ne_empty h
    · obtain ⟨x, hx⟩ := hUcne; exact hx (h.symm ▸ mem_univ x)
  · set m₁ : ℝ := (μ U).toReal; set m₂ : ℝ := (μ Uᶜ).toReal
    have hm₁ : 0 < m₁ := ENNReal.toReal_pos (hUo.measure_pos μ hUne).ne' (measure_ne_top μ U)
    have hm₂ : 0 < m₂ := ENNReal.toReal_pos
      (hUc.isOpen_compl.measure_pos μ hUcne).ne' (measure_ne_top μ Uᶜ)
    set c₁ : ℝ := m₂ ^ (p - 1)⁻¹; set c₂ : ℝ := m₁ ^ (p - 1)⁻¹
    have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hm₂ _
    have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos hm₁ _
    let u : M → ℝ := Sum.elim (fun _ ↦ c₁) (fun _ ↦ -c₂) ∘ WithMetric.ofWithMetric
    have hu_c1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u :=
      (contMDiff_const.sumElim contMDiff_const).comp WithMetric.contMDiff_ofWithMetric
    have hgrad0 : mgradient (𝓡∂ 1) u = 0 := by
      funext x; change mgradient (𝓡∂ 1) u x = 0; rw [mgradient_eq_zero_iff]
      have hloc : u =ᶠ[𝓝 x] fun _ ↦ u x := by
        cases hx : x.ofWithMetric with
        | inl y =>
          filter_upwards [hUo.mem_nhds (by simp [U, hx])] with z ⟨w, hw⟩; simp [u, hx, ← hw]
        | inr y =>
          filter_upwards [(isOpen_range_inr.preimage WithMetric.continuous_ofWithMetric).mem_nhds
            (by simp [hx])] with z ⟨w, hw⟩; simp [u, hx, ← hw]
      exact hloc.mvfderiv_eq.trans (mvfderiv_const (c := u x))
    have hmean : ∫ x, signedPower p (u x) ∂μ = 0 := by
      have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
      rw [show (fun x ↦ signedPower p (u x)) =
          fun x ↦ U.indicator (fun _ ↦ m₂) x + Uᶜ.indicator (fun _ ↦ -m₁) x from funext fun x ↦ by
        cases hx : x.ofWithMetric with
        | inl y =>
          have hxU : x ∈ U := ⟨y, hx.symm⟩
          simp [u, hx, hxU, signedPower_of_nonneg hp hc₁.le, c₁, Real.rpow_inv_rpow hm₂.le hp1]
        | inr y =>
          have hxU : x ∉ U := by rintro ⟨z, hz⟩; exact Sum.inl_ne_inr (hz.trans hx)
          simp [u, hx, hxU, signedPower_neg, signedPower_of_nonneg hp hc₂.le, c₂,
            Real.rpow_inv_rpow hm₁.le hp1],
        integral_add ((integrable_const _).indicator hUo.measurableSet)
          ((integrable_const _).indicator hUc.isOpen_compl.measurableSet),
        integral_indicator hUo.measurableSet, integral_indicator hUc.isOpen_compl.measurableSet,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
        Measure.real_def]
      ring
    have hcone : u ∈ neumannZeroMeanCone (M := M) (𝓡∂ 1) p :=
      (mem_neumannZeroMeanCone_iff _ _ _).mpr
        ⟨⟨mgradient (𝓡∂ 1) u, hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hp) hu_c1⟩,
          integral_abs_rpow_pos_of_continuous (zero_lt_one.trans hp) hu_c1.continuous
            (x₀ := WithMetric.toWithMetric g (Sum.inl ⊥)) (by simpa [u] using hc₁.ne'),
          (hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hp) hu_c1).integrable_signedPower hp,
          hmean⟩
    have hle := firstNeumannPLaplaceEigenvalue_le_pRayleighQuotient (zero_lt_one.trans hp) hu_c1
      hcone
    have hray0 : pRayleighQuotient (𝓡∂ 1) p u = 0 := by
      rw [pRayleighQuotient_def, hgrad0]; simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
    linarith

/-- **Sharpness (under standard Lean axioms) Counterexample 1 for Tolksdorf--Lieberman (Weak Neumann
eigenfunction
hypothesis is essential)**: on `[0, π]` at `p = 2`, `u(x) = x` is `C^∞` and `2`-harmonic everywhere
yet fails the Neumann boundary condition at both endpoints and is NOT a weak eigenfunction. -/
theorem linear_harmonic_fails_neumannBC_and_weakEigenfunction :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    let u : M → ℝ := flatIccCoord 0 Real.pi
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ u ∧
      (∀ x : M, pLaplaceBeltrami (𝓡∂ 1) 2 u x = -0 * signedPower 2 (u x)) ∧
      (∀ (x : M) (hx : x ∈ (𝓡∂ (0 + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (0 + 1)) u x) (unitOutwardNormal (n := 0) hx) ≠ 0) ∧
      ¬ IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 0 u := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let M := WithMetric (flatIccMetric 0 Real.pi); let u : M → ℝ := flatIccCoord 0 Real.pi
  refine ⟨contMDiff_flatIccCoord, fun x ↦ ?_, fun x hx ↦ ?_, fun hfun ↦ ?_⟩
  · rw [pLaplaceBeltrami_two]
    change laplaceBeltrami (𝓡∂ 1) (id ∘ flatIccCoord 0 Real.pi) x = _
    rw [laplaceBeltrami_comp_flatIccCoord contDiff_id]; simp
  · change inner ℝ (mgradient (𝓡∂ (0 + 1)) (id ∘ flatIccCoord 0 Real.pi) x)
        (unitOutwardNormal (n := 0) hx) ≠ 0
    rw [inner_mgradient_unitOutwardNormal_flatIcc hx differentiableAt_id, deriv_id']
    split_ifs <;> norm_num
  · obtain ⟨g, hg⟩ := (isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mp hfun
    have hg0 : ∫ x, ‖g x‖ ^ (2 : ℝ) ∂(TauCeti.riemannianVolume (𝓡∂ 1) M) = 0 := by
      simpa only [zero_mul] using hg.energy_eq one_lt_two
    obtain ⟨_, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
      (hasWeakMGradientLp_iff _ _ _ _).mp ((isWeakNeumannPLaplaceEigenpair_iff _ _ _ _ _).mp hg).1
    have hu_sub_mean : ∫ x, signedPower 2 (u x - Real.pi / 2)
        ∂(TauCeti.riemannianVolume (𝓡∂ 1) M) = 0 := by
      simp only [signedPower_two]
      rw [integral_comp_flatIccCoord (a := 0) (b := Real.pi) (fun t ↦ t - Real.pi / 2)
        (continuous_id.sub continuous_const).continuousOn]
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (s - Real.pi / 2) ^ 2 / 2) (t - Real.pi / 2) t :=
        fun t ↦ by simpa using ((hasDerivAt_id t).sub_const (Real.pi / 2)).pow 2 |>.div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]; ring
    have hgm : ∀ k (x : WithMetric (flatIccMetric 0 Real.pi)),
        mgradient (𝓡∂ 1) (fun y : WithMetric (flatIccMetric 0 Real.pi) ↦ uSeq k y - Real.pi / 2) x =
          mgradient (𝓡∂ 1) (uSeq k) x := fun k x ↦ by
      rw [show (fun y ↦ uSeq k y - Real.pi / 2) = uSeq k + fun _ ↦ -(Real.pi / 2) from
          funext fun _ ↦ sub_eq_add_neg _ _,
        mgradient_add ((huSeq k).mdifferentiable one_ne_zero)
          ((contMDiff_const (c := -(Real.pi / 2))).mdifferentiable one_ne_zero),
        mgradient_const, add_zero]
    have hg_sub : HasWeakMGradientLp (𝓡∂ 1) 2 (fun x ↦ u x - Real.pi / 2) g :=
      (hasWeakMGradientLp_iff _ _ _ _).mpr ⟨
        ((contMDiff_flatIccCoord (k := 1)).continuous.sub
          continuous_const).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
        hg_lp, fun k x ↦ uSeq k x - Real.pi / 2, fun k ↦ (huSeq k).sub contMDiff_const,
        fun k ↦ by simpa only [sub_sub_sub_cancel_right] using hint_u k,
        fun k ↦ (hint_g k).congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hgm k x]),
        by simpa only [sub_sub_sub_cancel_right] using hconv_u,
        by
          convert hconv_g using 1; ext k
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hgm k x])⟩
    have hw := PDE.neumann_wirtinger_flatIcc_weak hg_sub hu_sub_mean
    rw [div_self Real.pi_ne_zero, one_pow, one_mul, hg0] at hw
    linarith [integral_abs_rpow_pos_of_continuous (μ := TauCeti.riemannianVolume (𝓡∂ 1) M) two_pos
      (u := fun x : M ↦ u x - Real.pi / 2)
      ((contMDiff_flatIccCoord (k := 1)).continuous.sub continuous_const)
      (x₀ := WithMetric.toWithMetric (flatIccMetric 0 Real.pi) ⊥) (by simp [u, Real.pi_ne_zero])]

/-- **Sharpness (under standard Lean axioms) Counterexample 2 for Tolksdorf--Lieberman
(A.e.-representative / continuity
necessity)**: modifying `0` at `⊥` on `[0, π]` yields a discontinuous, non-`C^1` weak Neumann
`2`-Laplace eigenfunction with eigenvalue `0`. -/
theorem pointModified_zero_isWeakEigenfunction_not_contMDiff :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let M := WithMetric (flatIccMetric 0 Real.pi)
    let botPt : M := WithMetric.toWithMetric (flatIccMetric 0 Real.pi) ⊥
    let u : M → ℝ := Set.indicator {botPt} (fun _ ↦ (1 : ℝ))
    IsWeakNeumannPLaplaceEigenfunction (𝓡∂ 1) 2 0 u ∧
      ¬ Continuous u ∧ ¬ ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let M := WithMetric (flatIccMetric 0 Real.pi); let μ := TauCeti.riemannianVolume (𝓡∂ 1) M
  let botPt : M := WithMetric.toWithMetric (flatIccMetric 0 Real.pi) ⊥
  let u : M → ℝ := Set.indicator {botPt} (fun _ ↦ (1 : ℝ))
  have huae : u =ᵐ[μ] (0 : M → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (by
      rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset
        (μ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).addHaar)
        (singleton_subset_iff.mpr (mem_extChartAt_source botPt))]; simp)
    by_contra hne; exact hx (Set.indicator_of_notMem hne _)
  have hu_weak : HasWeakMGradientLp (𝓡∂ 1) 2 u 0 :=
    (hasWeakMGradientLp_iff _ _ _ _).mpr ⟨MemLp.zero.ae_eq huae.symm,
      by simpa only [Pi.zero_apply, norm_zero] using
        (MemLp.zero' : MemLp (fun _ : M ↦ (0 : ℝ)) _ μ),
      fun _ _ ↦ 0, fun _ ↦ contMDiff_const,
      fun _ ↦ (integrable_zero M ℝ μ).congr (by
        filter_upwards [huae] with x hx; simp [hx, Real.zero_rpow two_ne_zero]),
      fun _ ↦ by simp [mgradient_const, Real.zero_rpow two_ne_zero],
      by
        have h0 : ∫ x, |(0 : ℝ) - u x| ^ (2 : ℝ) ∂μ = 0 := integral_eq_zero_of_ae (by
          filter_upwards [huae] with x hx; simp [hx, Real.zero_rpow two_ne_zero])
        change Tendsto (fun _ : ℕ ↦ ∫ x, |(0 : ℝ) - u x| ^ (2 : ℝ) ∂μ) atTop (𝓝 0)
        rw [h0]; exact tendsto_const_nhds,
      by
        have h0 : ∫ x, ‖mgradient (𝓡∂ 1) (fun _ : M ↦ (0 : ℝ)) x -
            (0 : (x : M) → TangentSpace (𝓡∂ 1) x) x‖ ^ (2 : ℝ) ∂μ = 0 := by
          simp [mgradient_const, Real.zero_rpow two_ne_zero]
        change Tendsto (fun _ : ℕ ↦ ∫ x, ‖mgradient (𝓡∂ 1) (fun _ : M ↦ (0 : ℝ)) x -
          (0 : (x : M) → TangentSpace (𝓡∂ 1) x) x‖ ^ (2 : ℝ) ∂μ) atTop (𝓝 0)
        rw [h0]; exact tendsto_const_nhds⟩
  have hnot_cont : ¬ Continuous u := fun hcont ↦ by
    have h1 := congrFun ((Continuous.ae_eq_iff_eq μ hcont continuous_const).mp huae) botPt
    simp only [u, Set.indicator_of_mem (mem_singleton botPt)] at h1
    exact one_ne_zero h1
  refine ⟨(isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr
    ⟨0, (isWeakNeumannPLaplaceEigenpair_iff _ _ _ _ _).mpr ⟨hu_weak, fun φ gφ _ ↦ ?_⟩⟩,
    hnot_cont, fun hcm ↦ hnot_cont hcm.continuous⟩
  have hrhs_ae : (fun x ↦ signedPower 2 (u x) * φ x) =ᵐ[μ] 0 := by
    filter_upwards [huae] with x hx; simp [hx]
  exact ⟨(show (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec 2
      ((0 : (x : M) → TangentSpace (𝓡∂ 1) x) x)) (gφ x)) = 0 by ext; simp) ▸ integrable_zero M ℝ μ,
    (integrable_zero M ℝ μ).congr hrhs_ae.symm, by simp⟩

end StandardAxiomsSharpness

end TauCeti.Manifold

end
