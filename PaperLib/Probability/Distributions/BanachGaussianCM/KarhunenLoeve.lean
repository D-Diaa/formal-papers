/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BanachGaussianCM.CameronMartin
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianGammaRadonifying.GammaRadonifying
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Karhunen–Loève Expansion and Compactness of the Cameron–Martin Embedding

This module establishes the Banach-space Karhunen–Loève approximation, standard-Gaussian finite
marginal identification, compact embedding of the Cameron–Martin space, and weak-to-strong
continuity for centered Gaussian Borel probability measures `γ` on second-countable real Banach
spaces `X`:

1. **Karhunen–Loève expansion**: exact `γ`-a.e. finite orthonormal expansion when
   `CovarianceRKHS γ` is finite-dimensional, unconditional `L²(γ; X)` convergence of partial sums
   along any `HilbertBasis ℕ ℝ (CovarianceRKHS γ)`, finite orthonormal standard-Gaussian law
   identification, and simultaneous `γ`-a.e. finite-rank approximation of `id` and any fixed
   `fstar : CovarianceRKHS γ`.
2. **Compact Cameron–Martin embedding**: `covarianceRKHSEmb γ : CovarianceRKHS γ →L[ℝ] X` is a
   compact operator (hence Dunford–Pettis, mapping weakly convergent sequences in `CovarianceRKHS γ`
   to norm-convergent sequences in `X`).

## Main declarations

* `ProbabilityTheory.IsGaussian.karhunenLoeve_ae_eq_of_fintype`,
  `ProbabilityTheory.IsGaussian.tendsto_eLpNorm_karhunenLoeve_nat`,
  `ProbabilityTheory.IsGaussian.map_orthonormal_covarianceRKHS_eq_stdGaussian`,
  `ProbabilityTheory.IsGaussian.exists_ae_tendsto_karhunenLoeve`:
  finite- and infinite-dimensional Karhunen–Loève expansions and simultaneous a.e. approximation.
* `ProbabilityTheory.IsGaussian.isCompactOperator_covarianceRKHSEmb`,
  `ProbabilityTheory.IsGaussian.exists_pos_opNorm_le_covarianceRKHSEmb`,
  `ProbabilityTheory.IsGaussian.tendsto_covarianceRKHSEmb_of_tendsto_weak`:
  compactness, positive norm-bound constant, and weak-to-strong continuity of the Cameron–Martin
  embedding.
-/

public section

open Filter MeasureTheory InnerProductSpace Topology
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Auxiliary Hilbert-Basis and Measurability Tools -/

section Aux

private lemma aestronglyMeasurable_sub_of_tendsto_ae {α Y : Type*}
    [NormedAddCommGroup Y] [CompleteSpace Y]
    {m m₀ : MeasurableSpace α} {γ : Measure[m₀] α} {f : ℕ → α → Y} {g : α → Y}
    (hf : ∀ k, StronglyMeasurable[m] (f k))
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[m] g γ := by
  classical
  let C : Set α := ⋂ N : ℕ, ⋃ K : ℕ, ⋂ p ≥ K, ⋂ q ≥ K,
    {x : α | ‖f p x - f q x‖ < ((N + 1 : ℕ) : ℝ)⁻¹}
  have hC_meas : MeasurableSet[m] C :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
          StronglyMeasurable.measurableSet_lt ((hf p).sub (hf q)).norm stronglyMeasurable_const
  have hC_cauchy : ∀ x ∈ C, CauchySeq (fun k ↦ f k x) := fun x hx ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hxN := Set.mem_iInter.mp hx N
    rcases Set.mem_iUnion.mp hxN with ⟨K, hxK⟩
    refine ⟨K, fun p hp q hq ↦ ?_⟩
    have hlt : ‖f p x - f q x‖ < ((N + 1 : ℕ) : ℝ)⁻¹ :=
      Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxK p) hp) q) hq
    rw [dist_eq_norm]
    exact hlt.trans (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hN)
  let hseq : ℕ → α → Y := fun k ↦ C.piecewise (f k) (fun _ ↦ 0)
  have hhseq_meas : ∀ k, StronglyMeasurable[m] (hseq k) := fun k ↦
    StronglyMeasurable.piecewise hC_meas (hf k) stronglyMeasurable_const
  have hhseq_conv : ∀ x : α, ∃ l : Y, Tendsto (fun k ↦ hseq k x) atTop (𝓝 l) := fun x ↦ by
    by_cases hx : x ∈ C
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hC_cauchy x hx)
      exact ⟨l, hl.congr fun k ↦ (Set.piecewise_eq_of_mem C (f k) (fun _ ↦ 0) hx).symm⟩
    · exact ⟨0, tendsto_const_nhds.congr fun k ↦
        (Set.piecewise_eq_of_notMem C (f k) (fun _ ↦ 0) hx).symm⟩
  let g' : α → Y := fun x ↦ (hhseq_conv x).choose
  have hg'_meas : StronglyMeasurable[m] g' :=
    stronglyMeasurable_of_tendsto (m := m) atTop hhseq_meas
      (tendsto_pi_nhds.mpr fun x ↦ (hhseq_conv x).choose_spec)
  exact ⟨g', hg'_meas, hlim.mono fun x hx ↦ by
    have hxC : x ∈ C := by
      refine Set.mem_iInter.mpr fun N ↦ Set.mem_iUnion.mpr ?_
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (((N + 1 : ℕ) : ℝ)⁻¹)
        (inv_pos.mpr (by positivity))
      exact ⟨K, Set.mem_iInter.mpr fun p ↦ Set.mem_iInter.mpr fun hp ↦
        Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun hq ↦ by
          simpa [dist_eq_norm] using hK p hp q hq⟩
    have hlim' : Tendsto (fun k ↦ f k x) atTop (𝓝 (g' x)) :=
      ((hhseq_conv x).choose_spec).congr fun k ↦ Set.piecewise_eq_of_mem C (f k) (fun _ ↦ 0) hxC
    exact tendsto_nhds_unique hx hlim'⟩

private lemma lp_linearComb_ae {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {γ : Measure X} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → CovarianceRKHS γ) :
    ((∑ i ∈ s, c i • f i : CovarianceRKHS γ) : Lp ℝ 2 γ) =ᵐ[γ]
      fun h ↦ ∑ i ∈ s, c i * (f i : Lp ℝ 2 γ) h := by
  have h1 : ((∑ i ∈ s, c i • f i : CovarianceRKHS γ) : Lp ℝ 2 γ) =
      ∑ i ∈ s, c i • (f i : Lp ℝ 2 γ) := by simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [h1]
  have hsmul : ∀ i ∈ s, (c i • (f i : Lp ℝ 2 γ)) =ᵐ[γ] fun h ↦ c i * (f i : Lp ℝ 2 γ) h :=
    fun i _ ↦ (Lp.coeFn_smul (c i) (f i : Lp ℝ 2 γ)).mono fun h hh ↦ by simpa using hh
  filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ c i • (f i : Lp ℝ 2 γ)),
    (ae_ball_iff s.countable_toSet).mpr hsmul] with h hsum hsm
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hsm i hi

private lemma norm_eq_iSup_abs_norming_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} (hu : DenseRange u) {φ : ℕ → StrongDual ℝ X}
    (hφ_norm : ∀ n, ‖φ n‖ ≤ 1) (hφ_eq : ∀ n, φ n (u n) = ‖u n‖) (x : X) :
    ‖x‖ = ⨆ n : ℕ, |φ n x| := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ |φ n x|) := ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    exact ((φ n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ_norm n))⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦
    ((φ n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ_norm n)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu x) (ε / 2) (half_pos hε)
  have hdist : ‖x - u n‖ < ε / 2 := by rwa [dist_eq_norm] at hn
  have hdist' : ‖u n - x‖ < ε / 2 := by rwa [norm_sub_rev]
  have h1 : ‖x‖ - ‖u n‖ ≤ ‖x - u n‖ := (le_abs_self _).trans (abs_norm_sub_norm_le x (u n))
  have h2 : |φ n (u n) - φ n x| ≤ ‖u n - x‖ := by
    rw [← map_sub]
    exact ((φ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm n))
  have h3 : ‖u n‖ - |φ n x| ≤ ‖u n - x‖ := by
    rw [← hφ_eq n]
    exact (by linarith [le_abs_self (φ n x), le_abs_self (-(φ n x)),
      le_abs_self (φ n (u n) - φ n x), neg_le_abs (φ n (u n) - φ n x)] :
      φ n (u n) - |φ n x| ≤ |φ n (u n) - φ n x|).trans h2
  linarith [le_ciSup hbdd n]

private lemma hasGaussianLaw_fin_covarianceRKHS {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {k : ℕ} (f : Fin k → CovarianceRKHS γ) :
    HasGaussianLaw (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h) γ := by
  have hmeas : AEMeasurable (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h) γ :=
    AEMeasurable.of_eval fun i ↦ (Lp.aestronglyMeasurable (f i : Lp ℝ 2 γ)).aemeasurable
  let B : StrongDual ℝ (Fin k → ℝ) →L[ℝ] StrongDual ℝ (Fin k → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ
        (fun L₁ L₂ ↦
          ⟪∑ i : Fin k, L₁ (Pi.single i 1) • f i, ∑ j : Fin k, L₂ (Pi.single j 1) • f j⟫_ℝ)
        (fun x y z ↦ by simp [add_smul, Finset.sum_add_distrib, inner_add_left])
        (fun c x y ↦ by simp [mul_smul, ← Finset.smul_sum, inner_smul_left])
        (fun x y z ↦ by simp [add_smul, Finset.sum_add_distrib, inner_add_right])
        (fun c x y ↦ by simp [mul_smul, ← Finset.smul_sum, inner_smul_right]))
      ((∑ i : Fin k, ‖f i‖) ^ 2)
      (fun L₁ L₂ ↦ by
        simp only [LinearMap.mk₂_apply]
        have hbd : ∀ L : StrongDual ℝ (Fin k → ℝ),
            ‖∑ i : Fin k, L (Pi.single i 1) • f i‖ ≤ ‖L‖ * ∑ i : Fin k, ‖f i‖ := fun L ↦ by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : ‖Pi.single (M := fun _ : Fin k ↦ ℝ) i (1 : ℝ)‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro b; by_cases h : b = i <;> simp [h]
          exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg L))
        calc |⟪∑ i : Fin k, L₁ (Pi.single i 1) • f i, ∑ j : Fin k, L₂ (Pi.single j 1) • f j⟫_ℝ|
            ≤ ‖∑ i : Fin k, L₁ (Pi.single i 1) • f i‖ *
                ‖∑ j : Fin k, L₂ (Pi.single j 1) • f j‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖L₁‖ * ∑ i : Fin k, ‖f i‖) * (‖L₂‖ * ∑ i : Fin k, ‖f i‖) :=
              mul_le_mul (hbd L₁) (hbd L₂) (norm_nonneg _) (by positivity)
          _ = (∑ i : Fin k, ‖f i‖) ^ 2 * ‖L₁‖ * ‖L₂‖ := by ring)
  have hpsd : B.toBilinForm.IsPosSemidef :=
    { eq := fun x y ↦ by
        change ⟪∑ i : Fin k, x (Pi.single i 1) • f i, ∑ j : Fin k, y (Pi.single j 1) • f j⟫_ℝ = _
        exact real_inner_comm _ _
      nonneg := fun x ↦ by
        change 0 ≤ ⟪∑ i : Fin k, x (Pi.single i 1) • f i, ∑ j : Fin k, x (Pi.single j 1) • f j⟫_ℝ
        exact real_inner_self_nonneg }
  refine ⟨hmeas, (isGaussian_iff_gaussian_charFunDual (μ := γ.map
    (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h))).mpr ⟨0, B, hpsd, fun L ↦ ?_⟩⟩
  rw [charFunDual_apply, integral_map hmeas (by fun_prop)]
  let g : CovarianceRKHS γ := ∑ i : Fin k, L (Pi.single i 1) • f i
  have hsum_ae : (fun h ↦ L (fun i : Fin k ↦ (f i : Lp ℝ 2 γ) h)) =ᵐ[γ]
      fun h ↦ (g : Lp ℝ 2 γ) h := by
    have hdecomp : ∀ x : Fin k → ℝ, L x = ∑ i : Fin k, x i * L (Pi.single i 1) := fun x ↦ by
      conv_lhs => rw [show x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul]
    filter_upwards [lp_linearComb_ae Finset.univ (fun i ↦ L (Pi.single i 1)) f] with h hh
    rw [hdecomp, hh]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [integral_congr_ae (hsum_ae.mono fun h hh ↦ congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I))
    hh), IsGaussian.charFun_covarianceRKHS hγ0 g]
  simp [B, g, neg_div]

private lemma partialSum_ae_eq_condExp_id {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {N : ℕ} (e : Fin N → CovarianceRKHS γ) (he : Orthonormal ℝ e)
    (g : Fin N → X → ℝ) (hg_meas : ∀ k, Measurable (g k))
    (hg_ae : ∀ k, g k =ᵐ[γ] (e k : Lp ℝ 2 γ)) :
    (fun h ↦ ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k)) =ᵐ[γ]
      γ[(id : X → X) | MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance] := by
  have hmN : MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance ≤
      (inferInstance : MeasurableSpace X) := (Measurable.of_eval hg_meas).comap_le
  have hid_int : Integrable (id : X → X) γ := IsGaussian.integrable_id
  have hS_meas : StronglyMeasurable[MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance]
      (fun h ↦ ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k)) := by
    have heq : (fun h ↦ ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k)) =
        ∑ k : Fin N, (fun h ↦ g k h • covarianceRKHSEmb γ (e k)) := by
      ext h; simp [Finset.sum_apply]
    rw [heq]
    refine Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N)) fun k _ ↦ ?_
    have hk : Measurable[MeasurableSpace.comap (fun h (j : Fin N) ↦ g j h) inferInstance] (g k) :=
      (measurable_pi_apply k).comp (comap_measurable (fun h (j : Fin N) ↦ g j h))
    exact hk.stronglyMeasurable.smul_const _
  have hS_int : Integrable (fun h ↦ ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k)) γ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (((Lp.memLp (e k : Lp ℝ 2 γ)).integrable one_le_two).congr (hg_ae k).symm).smul_const _
  refine ae_eq_condExp_of_forall_setIntegral_eq hmN hid_int (fun s _ _ ↦ hS_int.integrableOn)
    (fun s hs _ ↦ ?_) hS_meas.aestronglyMeasurable
  suffices hdual : ∀ xStar : StrongDual ℝ X,
      xStar (∫ h in s, ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k) ∂γ) =
        xStar (∫ h in s, (id : X → X) h ∂γ) by
    by_contra hne
    obtain ⟨xStar, -, hx⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : xStar ((∫ h in s, ∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k) ∂γ) -
        ∫ h in s, (id : X → X) h ∂γ) = 0 := by rw [map_sub, hdual xStar, sub_self]
    rw [hx] at h0; exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) h0
  intro xStar
  rw [← xStar.integral_comp_comm hS_int.integrableOn,
    ← xStar.integral_comp_comm hid_int.integrableOn]
  let r : CovarianceRKHS γ := toCovarianceRKHS γ xStar -
    ∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hr_ae : (r : Lp ℝ 2 γ) =ᵐ[γ]
      fun h ↦ xStar h - xStar (∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k)) := by
    have hx_ae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
      rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)
      ((∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k : CovarianceRKHS γ) : Lp ℝ 2 γ),
      hx_ae, lp_linearComb_ae Finset.univ (fun k ↦ ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ) e,
      ae_all_iff.mpr hg_ae] with h h1 h2 h3 h4
    change ((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) -
      ((∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k : CovarianceRKHS γ) : Lp ℝ 2 γ)) h = _
    rw [h1, Pi.sub_apply, h2, h3, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, h4 k, inner_toCovarianceRKHS_right, mul_comm]
  let fam : Fin (N + 1) → CovarianceRKHS γ := Fin.cons r e
  have hgauss_all : HasGaussianLaw (fun h (j : Fin (N + 1)) ↦ (fam j : Lp ℝ 2 γ) h) γ :=
    hasGaussianLaw_fin_covarianceRKHS hγ0 fam
  let splitCLM : (Fin (N + 1) → ℝ) →L[ℝ] (Fin 1 → ℝ) × (Fin N → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1)))
      (ContinuousLinearMap.pi fun k : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) k.succ)
  have hgauss_pair : HasGaussianLaw (fun h ↦ (fun _ : Fin 1 ↦ (r : Lp ℝ 2 γ) h,
      fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) γ :=
    (HasGaussianLaw.map_of_measurable splitCLM hgauss_all splitCLM.continuous.measurable).congr
      (ae_of_all _ fun h ↦ by ext <;> simp [splitCLM, fam])
  have hcov0 : ∀ (_ : Fin 1) (k : Fin N),
      cov[fun h ↦ (r : Lp ℝ 2 γ) h, fun h ↦ (e k : Lp ℝ 2 γ) h; γ] = 0 := fun _ k ↦ by
    rw [covariance_eq_sub (Lp.memLp (r : Lp ℝ 2 γ)) (Lp.memLp (e k : Lp ℝ 2 γ)),
      IsGaussian.integral_covarianceRKHS_eq_zero hγ0 r,
      IsGaussian.integral_covarianceRKHS_eq_zero hγ0 (e k), mul_zero, sub_zero]
    have hinner : ∫ h, ((fun x ↦ (r : Lp ℝ 2 γ) x) * (fun x ↦ (e k : Lp ℝ 2 γ) x)) h ∂γ =
        ⟪r, e k⟫_ℝ := by
      change _ = ⟪(r : Lp ℝ 2 γ), (e k : Lp ℝ 2 γ)⟫_ℝ
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun h ↦ mul_comm _ _)
    rw [hinner]; simp only [r, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp he k k]; simp [real_inner_comm]
    · intro j _ hjk; rw [orthonormal_iff_ite.mp he j k]; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hindep_g : IndepFun (fun h ↦ (r : Lp ℝ 2 γ) h) (fun h (k : Fin N) ↦ g k h) γ :=
    ((hgauss_pair.indepFun_of_covariance_eval hcov0).comp (measurable_pi_apply (0 : Fin 1))
      measurable_id).congr EventuallyEq.rfl (by
        filter_upwards [ae_all_iff.mpr hg_ae] with h hh; ext k; exact (hh k).symm)
  rcases hs with ⟨B, hB, rfl⟩
  have hind_indep : IndepFun (fun h ↦ (r : Lp ℝ 2 γ) h)
      (fun h ↦ (B.indicator (fun _ ↦ (1 : ℝ))) (fun k : Fin N ↦ g k h)) γ :=
    hindep_g.comp measurable_id (measurable_const.indicator hB)
  have hzero : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B, (r : Lp ℝ 2 γ) h ∂γ = 0 := by
    have hset : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B, (r : Lp ℝ 2 γ) h ∂γ =
        ∫ h, (r : Lp ℝ 2 γ) h * (B.indicator (fun _ ↦ (1 : ℝ))) (fun k : Fin N ↦ g k h) ∂γ := by
      rw [← integral_indicator (hmN _ ⟨B, hB, rfl⟩)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ by
        by_cases hh : (fun k : Fin N ↦ g k h) ∈ B <;> simp [hh])
    rw [hset, hind_indep.integral_fun_mul_eq_mul_integral
      (Lp.aestronglyMeasurable (r : Lp ℝ 2 γ))
      ((measurable_const.indicator hB).comp (Measurable.of_eval hg_meas)).aestronglyMeasurable,
      IsGaussian.integral_covarianceRKHS_eq_zero hγ0 r, zero_mul]
  have hdiff_zero : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B,
      (xStar h - xStar (∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k))) ∂γ = 0 := by
    rw [← integral_congr_ae (ae_restrict_of_ae hr_ae), hzero]
  have hx_int : Integrable (fun h : X ↦ xStar h) γ := xStar.integrable_comp hid_int
  have hxS_int : Integrable (fun h : X ↦
      xStar (∑ k : Fin N, g k h • covarianceRKHSEmb γ (e k))) γ :=
    xStar.integrable_comp hS_int
  rw [integral_sub hx_int.integrableOn hxS_int.integrableOn] at hdiff_zero
  exact (sub_eq_zero.mp hdiff_zero).symm

private lemma aestronglyMeasurable_dual_iSup_of_hilbertBasis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {γ : Measure X} [IsGaussian γ]
    (b : HilbertBasis ℕ ℝ (CovarianceRKHS γ))
    (g : ℕ → X → ℝ) (hg_ae : ∀ k, g k =ᵐ[γ] (b k : Lp ℝ 2 γ)) (xStar : StrongDual ℝ X) :
    AEStronglyMeasurable[⨆ N : ℕ,
      MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (xStar : X → ℝ) γ := by
  have hg_mInf : ∀ k : ℕ,
      Measurable[⨆ N : ℕ, MeasurableSpace.comap (fun h (j : Fin N) ↦ g j.1 h) inferInstance]
        (g k) := fun k ↦
    ((measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp
      (comap_measurable (fun h (j : Fin (k + 1)) ↦ g j.1 h))).mono
        (le_iSup (fun N ↦ MeasurableSpace.comap (fun h (j : Fin N) ↦ g j.1 h) inferInstance)
          (k + 1)) le_rfl
  let f : CovarianceRKHS γ := toCovarianceRKHS γ xStar
  let s : ℕ → X → ℝ := fun N h ↦ ∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ * g k h
  have hs_meas : ∀ N, StronglyMeasurable[⨆ M : ℕ,
      MeasurableSpace.comap (fun h (k : Fin M) ↦ g k.1 h) inferInstance] (s N) := fun N ↦ by
    have heq : s N = ∑ k ∈ Finset.range N, (fun h ↦ ⟪b k, f⟫_ℝ * g k h) := by
      ext h; simp [s, Finset.sum_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range N) fun k _ ↦
      (measurable_const.mul (hg_mInf k)).stronglyMeasurable
  have hhasSum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) atTop (𝓝 f) := by
    simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr f).tendsto_sum_nat
  have htend_lp : Tendsto (fun N ↦ eLpNorm (s N - (xStar : X → ℝ)) 2 γ) atTop (𝓝 0) := by
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hx_ae : (f : Lp ℝ 2 γ) =ᵐ[γ] (xStar : X → ℝ) := by
      rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
    have heq : ∀ N, eLpNorm (s N - (xStar : X → ℝ)) 2 γ =
        ‖(∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) - f‖ₑ := fun N ↦ by
      have hdiff_ae : (s N - (xStar : X → ℝ)) =ᵐ[γ]
          (((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) : Lp ℝ 2 γ) -
            (f : Lp ℝ 2 γ) : Lp ℝ 2 γ) := by
        filter_upwards [Lp.coeFn_sub
          ((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) : Lp ℝ 2 γ)
          (f : Lp ℝ 2 γ),
          lp_linearComb_ae (Finset.range N) (fun k ↦ ⟪b k, f⟫_ℝ) b,
          ae_all_iff.mpr hg_ae, hx_ae] with h h1 h2 h3 h4
        rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h4]; dsimp only [s]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [h3 k]
      rw [eLpNorm_congr_ae hdiff_ae]
      exact (Lp.eNorm_def (((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) :
        Lp ℝ 2 γ) - (f : Lp ℝ 2 γ))).symm
    simp_rw [heq]
    have hsub : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) - f) atTop (𝓝 0) := by
      simpa using hhasSum.sub (tendsto_const_nhds (x := f))
    simpa [Function.comp_def] using continuous_eNorm.continuousAt.tendsto.comp hsub
  have htm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) htend_lp
  obtain ⟨ns, -, hns_ae⟩ := htm.exists_seq_tendsto_ae
  exact aestronglyMeasurable_sub_of_tendsto_ae (γ := γ) (g := (xStar : X → ℝ))
    (fun k ↦ hs_meas (ns k)) hns_ae

private lemma stronglyMeasurable_find_approx {Ω α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    (m : MeasurableSpace Ω) (u : ℕ → α) (P : ℕ → Set Ω) (hP_meas : ∀ n, MeasurableSet[m] (P n))
    [DecidablePred fun x : Ω ↦ ∃ n : ℕ, x ∈ P n] [∀ x : Ω, DecidablePred fun n : ℕ ↦ x ∈ P n] :
    StronglyMeasurable[m] (fun x : Ω ↦ if h : ∃ n : ℕ, x ∈ P n then u (Nat.find h) else u 0) := by
  classical
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U _ ↦ ?_)
  have hpre : (fun x : Ω ↦ if h : ∃ n : ℕ, x ∈ P n then u (Nat.find h) else u 0) ⁻¹' U =
      (⋃ n : ℕ, if u n ∈ U then P n \ (⋃ j < n, P j) else ∅) ∪
        (if u 0 ∈ U then (⋃ n : ℕ, P n)ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    by_cases hex : ∃ n : ℕ, x ∈ P n
    · simp only [hex, ↓reduceDIte]
      constructor
      · intro hxU; left; refine ⟨Nat.find hex, ?_⟩
        simp only [hxU, ↓reduceIte, Set.mem_sdiff, Set.mem_iUnion, not_exists]
        exact ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
      · rintro (⟨n, hn⟩ | h2)
        · split_ifs at hn with hun
          · rw [Set.mem_sdiff] at hn
            have hne : n = Nat.find hex := le_antisymm
              (le_of_not_gt fun hlt ↦ hn.2 (Set.mem_iUnion.mpr ⟨Nat.find hex,
                Set.mem_iUnion.mpr ⟨hlt, Nat.find_spec hex⟩⟩))
              (Nat.find_min' hex hn.1)
            rwa [← hne]
          · exact hn.elim
        · split_ifs at h2
          · exact (h2 (Set.mem_iUnion.mpr hex)).elim
          · exact h2.elim
    · simp only [hex, ↓reduceDIte]
      constructor
      · intro hxU; right
        simp only [hxU, ↓reduceIte, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        exact fun n hn ↦ hex ⟨n, hn⟩
      · rintro (⟨n, hn⟩ | h2)
        · split_ifs at hn
          · exact (hex ⟨n, hn.1⟩).elim
          · exact hn.elim
        · split_ifs at h2 with hu0
          · exact hu0
          · exact h2.elim
  rw [hpre]
  refine @MeasurableSet.union Ω m _ _ (@MeasurableSet.iUnion Ω _ m _ _ fun n ↦ ?_) ?_
  · split_ifs
    · exact (hP_meas n).diff (@MeasurableSet.iUnion Ω _ m _ _ fun j ↦
        @MeasurableSet.iUnion Ω _ m _ _ fun _ ↦ hP_meas j)
    · exact @MeasurableSet.empty Ω m
  · split_ifs
    · exact (@MeasurableSet.iUnion Ω _ m _ _ hP_meas).compl
    · exact @MeasurableSet.empty Ω m

private lemma aestronglyMeasurable_id_iSup_of_hilbertBasis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {γ : Measure X} [IsGaussian γ]
    (b : HilbertBasis ℕ ℝ (CovarianceRKHS γ))
    (g : ℕ → X → ℝ) (hg_ae : ∀ k, g k =ᵐ[γ] (b k : Lp ℝ 2 γ)) :
    AEStronglyMeasurable[⨆ N : ℕ,
      MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (id : X → X) γ := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose φ hφ_norm hφ_eq using fun n : ℕ ↦ exists_dual_vector'' ℝ (u n)
  have hnorm_eq : ∀ x : X, ‖x‖ = ⨆ n : ℕ, |φ n x| :=
    norm_eq_iSup_abs_norming_dual hu hφ_norm hφ_eq
  have hrep : ∀ n : ℕ, ∃ ψ : X → ℝ,
      Measurable[⨆ N : ℕ, MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] ψ ∧
        ψ =ᵐ[γ] φ n := fun n ↦
    have hdual := aestronglyMeasurable_dual_iSup_of_hilbertBasis b g hg_ae (φ n)
    ⟨hdual.mk (φ n), hdual.stronglyMeasurable_mk.measurable, hdual.ae_eq_mk.symm⟩
  choose ψ hψ_meas hψ_ae using hrep
  classical
  let P : ℕ → ℕ → Set X := fun k n ↦ {x | (⨆ m : ℕ, |ψ m x - φ m (u n)|) < ((k + 1 : ℕ) : ℝ)⁻¹}
  have hP_meas : ∀ k n,
      MeasurableSet[⨆ N : ℕ, MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance]
        (P k n) := fun k n ↦
    measurableSet_lt (Measurable.iSup fun m ↦
      continuous_abs.measurable.comp ((hψ_meas m).sub measurable_const)) measurable_const
  let approx : ℕ → X → X := fun k x ↦ if h : ∃ n : ℕ, x ∈ P k n then u (Nat.find h) else u 0
  have happrox_meas : ∀ k : ℕ,
      StronglyMeasurable[⨆ N : ℕ,
        MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (approx k) := fun k ↦
    stronglyMeasurable_find_approx _ u (P k) (hP_meas k)
  refine aestronglyMeasurable_sub_of_tendsto_ae (γ := γ) (g := (id : X → X)) happrox_meas ?_
  filter_upwards [ae_all_iff.mpr hψ_ae] with x hx
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsup_eq : ∀ n : ℕ, (⨆ m : ℕ, |ψ m x - φ m (u n)|) = ‖x - u n‖ := fun n ↦ by
    rw [hnorm_eq (x - u n)]; exact congrArg iSup (funext fun m ↦ by rw [map_sub, hx m])
  have hex : ∃ n : ℕ, x ∈ P k n := by
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu x) (((k + 1 : ℕ) : ℝ)⁻¹)
      (inv_pos.mpr (by positivity))
    exact ⟨n, by simpa [P, hsup_eq n, ← dist_eq_norm] using hn⟩
  have hspec : ‖x - u (Nat.find hex)‖ < ((k + 1 : ℕ) : ℝ)⁻¹ := by
    simpa [P, hsup_eq] using Nat.find_spec hex
  simp only [approx, hex, ↓reduceDIte, id_eq]; rw [dist_comm, dist_eq_norm]
  calc ‖x - u (Nat.find hex)‖ < ((k + 1 : ℕ) : ℝ)⁻¹ := hspec
    _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast Nat.add_le_add_right hk 1
    _ = 1 / ((K : ℝ) + 1) := by rw [one_div]; push_cast; rfl
    _ < ε := hK

private lemma sq_toReal_eLpNorm_two_eq_integral {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {γ : Measure X} {f : X → Y} (hf : MemLp f 2 γ) :
    (eLpNorm f 2 γ).toReal ^ 2 = ∫ h, ‖f h‖ ^ 2 ∂γ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  norm_num
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hf.integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun h ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

private lemma isCompactOperator_sum_smulRight {H X ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (e : ι → H) (v : ι → X) :
    IsCompactOperator
      (DFunLike.coe (∑ i ∈ s, ((innerSL ℝ (e i)).smulRight (v i) : H →L[ℝ] X))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero (M₁ := H) (M₂ := X)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hrank : IsCompactOperator
        (DFunLike.coe (((innerSL ℝ (e a)).smulRight (v a) : H →L[ℝ] X))) := by
      have hfac : ((innerSL ℝ (e a)).smulRight (v a) : H →L[ℝ] X) =
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (v a)).comp (innerSL ℝ (e a))) := by
        ext h; simp
      rw [hfac]
      exact (isCompactOperator_of_locallyCompactSpace_rng
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (v a))).comp_clm (innerSL ℝ (e a))
    exact hrank.add ih

end Aux

/-! ### Section 1: Karhunen–Loève Expansion and Standard-Gaussian Marginals -/

section KarhunenLoeve

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Finite-dimensional Karhunen–Loève expansion**: if `CovarianceRKHS γ` admits a finite
Hilbert basis `b : HilbertBasis ι ℝ (CovarianceRKHS γ)` and measurable representatives
`g i =ᵐ[γ] (b i : Lp ℝ 2 γ)`, then `∑ i, g i h • covarianceRKHSEmb γ (b i) = h` holds
`γ`-almost everywhere. -/
theorem IsGaussian.karhunenLoeve_ae_eq_of_fintype {ι : Type*} [Fintype ι] {γ : Measure X}
    [IsGaussian γ] (b : HilbertBasis ι ℝ (CovarianceRKHS γ)) (g : ι → X → ℝ)
    (hg_ae : ∀ i, g i =ᵐ[γ] (b i : Lp ℝ 2 γ)) :
    (fun h ↦ ∑ i : ι, g i h • covarianceRKHSEmb γ (b i)) =ᵐ[γ] id := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose xStar hx_norm hx_eq using fun n : ℕ ↦ exists_dual_vector'' ℝ (u n)
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hdual_zero : ∀ n : ℕ, (fun h ↦ xStar n (h - ∑ i : ι,
      g i h • covarianceRKHSEmb γ (b i))) =ᵐ[γ] 0 := fun n ↦ by
    have hspan_x : ∑ i : ι, ⟪b i, toCovarianceRKHS γ (xStar n)⟫_ℝ • b i =
        toCovarianceRKHS γ (xStar n) := by
      have hsum := (b.hasSum_repr (toCovarianceRKHS γ (xStar n))).tsum_eq
      rw [tsum_fintype] at hsum
      simpa [HilbertBasis.repr_apply_apply] using hsum
    have hx_ae : (toCovarianceRKHS γ (xStar n) : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar n h := by
      rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
      exact ((xStar n).comp_memLp' hν).coeFn_toLp
    filter_upwards [hx_ae,
      lp_linearComb_ae Finset.univ (fun i ↦ ⟪b i, toCovarianceRKHS γ (xStar n)⟫_ℝ) b,
      ae_all_iff.mpr hg_ae] with h h1 h2 h3
    rw [map_sub, map_sum, Pi.zero_apply, sub_eq_zero, ← h1, ← hspan_x, h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, inner_toCovarianceRKHS_right, h3 i, mul_comm]
  filter_upwards [ae_all_iff.mpr hdual_zero] with h hh
  set d : X := h - ∑ i : ι, g i h • covarianceRKHSEmb γ (b i)
  have hd0 : ‖d‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg d)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu d) (ε / 2) (half_pos hε)
    have hdist : ‖d - u n‖ < ε / 2 := by simpa [dist_eq_norm] using hn
    have h1 : ‖d‖ - ‖u n‖ ≤ ‖d - u n‖ := (le_abs_self _).trans (abs_norm_sub_norm_le d (u n))
    have h2 : ‖u n‖ ≤ ‖d - u n‖ := by
      have hxn : xStar n d = 0 := hh n
      have hxeq : xStar n (u n) = ‖u n‖ := by simpa using hx_eq n
      rw [← hxeq, show xStar n (u n) = xStar n (u n - d) by
        rw [map_sub, hxn, sub_zero], ← norm_sub_rev]
      exact (le_abs_self _).trans (((xStar n).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hx_norm n)))
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hd0)).symm

/-- **Banach-space Karhunen–Loève `L²` convergence theorem**: for a centered Gaussian measure
`γ` on a second-countable real Banach space `X` and any Hilbert basis
`b : HilbertBasis ℕ ℝ (CovarianceRKHS γ)` with measurable representatives `g k =ᵐ[γ] (b k : Lp)`,
the partial sums `∑ k ∈ Finset.range N, g k h • covarianceRKHSEmb γ (b k)` converge in `L²(γ; X)`
to `id`. -/
theorem IsGaussian.tendsto_eLpNorm_karhunenLoeve_nat {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (b : HilbertBasis ℕ ℝ (CovarianceRKHS γ)) (g : ℕ → X → ℝ)
    (hg_meas : ∀ k, Measurable (g k)) (hg_ae : ∀ k, g k =ᵐ[γ] (b k : Lp ℝ 2 γ)) :
    Tendsto
      (fun N ↦ eLpNorm ((fun h ↦ ∑ k ∈ Finset.range N, g k h • covarianceRKHSEmb γ (b k)) - id)
        2 γ)
      atTop (𝓝 0) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace X) :=
    { seq := fun N ↦ MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance
      mono' := fun N M hNM ↦ by
        change MeasurableSpace.comap
          ((fun (v : Fin M → ℝ) (k : Fin N) ↦ v (Fin.castLE hNM k)) ∘
            (fun h (j : Fin M) ↦ g j.1 h)) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castLE hNM k)).comap_le
      le' := fun N ↦ (Measurable.of_eval fun k : Fin N ↦ hg_meas k.1).comap_le }
  let S : ℕ → X → X := fun N h ↦ ∑ k : Fin N, g k.1 h • covarianceRKHSEmb γ (b k.1)
  have hS_cond : ∀ N : ℕ, S N =ᵐ[γ] γ[(id : X → X) | ℱ N] := fun N ↦ by
    have heN : Orthonormal ℝ (fun k : Fin N ↦ b k.1) := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [Fin.ext_iff] using orthonormal_iff_ite.mp b.orthonormal i.1 j.1
    exact partialSum_ae_eq_condExp_id hγ0 (fun k : Fin N ↦ b k.1) heN
      (fun k : Fin N ↦ g k.1) (fun k ↦ hg_meas k.1) (fun k ↦ hg_ae k.1)
  have hid_mInf : AEStronglyMeasurable[⨆ N : ℕ, ℱ N] (id : X → X) γ :=
    aestronglyMeasurable_id_iSup_of_hilbertBasis b g hg_ae
  have hcond_iSup : γ[(id : X → X) | ⨆ N : ℕ, ℱ N] =ᵐ[γ] (id : X → X) :=
    condExp_of_aestronglyMeasurable' (iSup_le fun N ↦ ℱ.le N) hid_mInf IsGaussian.integrable_id
  have hLevy : Tendsto (fun N ↦ eLpNorm (S N - (id : X → X)) 2 γ) atTop (𝓝 0) :=
    (IsGaussian.memLp_two_id.tendsto_eLpNorm_condExp_banach (ℱ := ℱ) one_le_two
      ENNReal.ofNat_ne_top).congr fun N ↦ eLpNorm_congr_ae <| by
        filter_upwards [hS_cond N, hcond_iSup] with h h1 h2; simp only [Pi.sub_apply, h1, h2]
  refine hLevy.congr fun N ↦ congrArg (fun f : X → X ↦ eLpNorm (f - id) 2 γ) ?_
  ext h; dsimp only [S]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ g k h • covarianceRKHSEmb γ (b k)) N

/-- Pushing centered `γ` forward along a finite orthonormal family `e : Fin N → CovarianceRKHS γ`
gives the standard Gaussian distribution on `EuclideanSpace ℝ (Fin N)`. -/
theorem IsGaussian.map_orthonormal_covarianceRKHS_eq_stdGaussian {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {N : ℕ} {e : Fin N → CovarianceRKHS γ} (he : Orthonormal ℝ e) :
    γ.map (fun h ↦ WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) =
      stdGaussian (EuclideanSpace ℝ (Fin N)) := by
  have hmeas : AEMeasurable (fun h ↦ WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) γ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun k ↦ (Lp.aestronglyMeasurable (e k : Lp ℝ 2 γ)).aemeasurable)
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, integral_map hmeas (by fun_prop), charFun_stdGaussian]
  let g : CovarianceRKHS γ := ∑ k : Fin N, t k • e k
  have hinner_ae : (fun h ↦ ⟪WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h), t⟫_ℝ) =ᵐ[γ]
      fun h ↦ (g : Lp ℝ 2 γ) h := by
    filter_upwards [lp_linearComb_ae Finset.univ (fun k ↦ t k) e] with h hh
    rw [hh, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
  have hnorm_g : ‖g‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [g, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp he k k]; simp [sq]
    · intro j _ hjk; rw [orthonormal_iff_ite.mp he j k]; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hcf_eq : ∫ h, Complex.exp (↑⟪WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h), t⟫_ℝ *
      Complex.I) ∂γ = ∫ h, Complex.exp (↑((g : Lp ℝ 2 γ) h) * Complex.I) ∂γ :=
    integral_congr_ae (hinner_ae.mono fun h hh ↦ congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I))
      hh)
  rw [hcf_eq, IsGaussian.charFun_covarianceRKHS hγ0 g, ← Complex.ofReal_pow, hnorm_g,
    Complex.ofReal_pow]

/-- **Simultaneous `γ`-a.e. finite-rank Karhunen–Loève and RKHS approximation** (unified across
finite- and infinite-dimensional `CovarianceRKHS γ`): for centered `γ` and any fixed
`fstar : CovarianceRKHS γ`, there exist finite orthonormal families `e k` and measurable
representatives `g k i =ᵐ[γ] (e k i : Lp ℝ 2 γ)` whose partial sums converge `γ`-a.e. both to
`id` in `X` and to `fstar` in `ℝ`. -/
theorem IsGaussian.exists_ae_tendsto_karhunenLoeve {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (fstar : CovarianceRKHS γ) :
    ∃ (m : ℕ → ℕ) (e : (k : ℕ) → Fin (m k) → CovarianceRKHS γ) (g : (k : ℕ) → Fin (m k) → X → ℝ),
      (∀ k, Orthonormal ℝ (e k)) ∧
      (∀ k i, Measurable (g k i) ∧ g k i =ᵐ[γ] (e k i : Lp ℝ 2 γ)) ∧
      (∀ᵐ u ∂γ,
        Tendsto (fun k ↦ ∑ i : Fin (m k), g k i u • covarianceRKHSEmb γ (e k i)) atTop (𝓝 u) ∧
        Tendsto (fun k ↦ ∑ i : Fin (m k), ⟪e k i, fstar⟫_ℝ * g k i u) atTop
          (𝓝 ((fstar : Lp ℝ 2 γ) u))) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (CovarianceRKHS γ)
  have hcount : Countable ι := countable_of_hilbertBasis b
  by_cases hfin : Finite ι
  · let _ : Fintype ι := Fintype.ofFinite ι
    let d := Fintype.card ι
    let eqv : Fin d ≃ ι := (Fintype.equivFin ι).symm
    let e₀ : Fin d → CovarianceRKHS γ := fun i ↦ b (eqv i)
    have he₀ : Orthonormal ℝ e₀ := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [e₀, eqv.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j)
    have hg_ex : ∀ i : Fin d, ∃ gi : X → ℝ, Measurable gi ∧ gi =ᵐ[γ] (e₀ i : Lp ℝ 2 γ) :=
      fun i ↦
        ⟨(Lp.aestronglyMeasurable (e₀ i : Lp ℝ 2 γ)).mk _,
          (Lp.aestronglyMeasurable (e₀ i : Lp ℝ 2 γ)).stronglyMeasurable_mk.measurable,
          (Lp.aestronglyMeasurable (e₀ i : Lp ℝ 2 γ)).ae_eq_mk.symm⟩
    choose g₀ hg₀_meas hg₀_ae using hg_ex
    have hid_ae : (fun u ↦ ∑ i : Fin d, g₀ i u • covarianceRKHSEmb γ (e₀ i)) =ᵐ[γ] id := by
      have hspan_top : (⊤ : Submodule ℝ (CovarianceRKHS γ)) ≤
          (Submodule.span ℝ (Set.range e₀)).topologicalClosure := by
        have hr : Set.range e₀ = Set.range b := by
          ext x
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨eqv i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eqv.symm j, by simpa [e₀] using hj⟩⟩
        rw [hr]; exact b.dense_span.symm.le
      let bFin : HilbertBasis (Fin d) ℝ (CovarianceRKHS γ) := HilbertBasis.mk he₀ hspan_top
      have hbFin_eq : ∀ i : Fin d, bFin i = e₀ i := fun i ↦ by
        simp [bFin, HilbertBasis.coe_mk]
      have hg_bFin : ∀ i : Fin d, g₀ i =ᵐ[γ] (bFin i : Lp ℝ 2 γ) := fun i ↦ by
        simpa [hbFin_eq i] using hg₀_ae i
      filter_upwards [IsGaussian.karhunenLoeve_ae_eq_of_fintype bFin g₀ hg_bFin] with u hu
      simpa [hbFin_eq] using hu
    have hf_ae : (fun u ↦ ∑ i : Fin d, ⟪e₀ i, fstar⟫_ℝ * g₀ i u) =ᵐ[γ]
        (fstar : Lp ℝ 2 γ) := by
      have hspan : ∑ i : Fin d, ⟪e₀ i, fstar⟫_ℝ • e₀ i = fstar := by
        have hsum := (b.hasSum_repr fstar).tsum_eq
        rw [tsum_fintype, ← Equiv.sum_comp eqv] at hsum
        simpa [e₀, HilbertBasis.repr_apply_apply] using hsum
      filter_upwards [lp_linearComb_ae Finset.univ (fun i ↦ ⟪e₀ i, fstar⟫_ℝ) e₀,
        ae_all_iff.mpr hg₀_ae] with u hcomb hg_u
      conv_rhs => rw [← hspan]
      rw [hcomb]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (⟪e₀ i, fstar⟫_ℝ * ·) (hg_u i)
    refine ⟨fun _ ↦ d, fun _ ↦ e₀, fun _ ↦ g₀, fun _ ↦ he₀,
      fun _ i ↦ ⟨hg₀_meas i, hg₀_ae i⟩, ?_⟩
    filter_upwards [hid_ae, hf_ae] with u hu1 hu2
    exact ⟨tendsto_const_nhds.congr (fun _ ↦ hu1.symm),
      tendsto_const_nhds.congr (fun _ ↦ hu2.symm)⟩
  · have hinf : Infinite ι := not_finite_iff_infinite.mp hfin
    let _ : Encodable ι := Encodable.ofCountable ι
    let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    let eqv : ℕ ≃ ι := (Denumerable.eqv ι).symm
    let eℕ : HilbertBasis ℕ ℝ (CovarianceRKHS γ) :=
      HilbertBasis.mk (v := fun k ↦ b (eqv k))
        (by
          rw [orthonormal_iff_ite]; intro i j
          simpa [eqv.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j))
        (by
          have hr : Set.range (fun k : ℕ ↦ b (eqv k)) = Set.range b := by
            ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨eqv k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨eqv.symm i, by simpa using hi⟩⟩
          rw [hr]; exact b.dense_span.symm.le)
    have hg_ex : ∀ k : ℕ, ∃ gk : X → ℝ, Measurable gk ∧ gk =ᵐ[γ] (eℕ k : Lp ℝ 2 γ) := fun k ↦
      ⟨(Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).mk _,
        (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).stronglyMeasurable_mk.measurable,
        (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).ae_eq_mk.symm⟩
    choose gℕ hgℕ_meas hgℕ_ae using hg_ex
    have hKL := IsGaussian.tendsto_eLpNorm_karhunenLoeve_nat hγ0 eℕ gℕ hgℕ_meas hgℕ_ae
    have htm₁ : TendstoInMeasure γ
        (fun N u ↦ ∑ k ∈ Finset.range N, gℕ k u • covarianceRKHSEmb γ (eℕ k)) atTop id :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hKL
    obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := htm₁.exists_seq_tendsto_ae
    let Fℕ : ℕ → CovarianceRKHS γ := fun N ↦ ∑ k ∈ Finset.range N, ⟪eℕ k, fstar⟫_ℝ • eℕ k
    have hF_norm : Tendsto Fℕ atTop (𝓝 fstar) := by
      simpa only [Fℕ, HilbertBasis.repr_apply_apply] using (eℕ.hasSum_repr fstar).tendsto_sum_nat
    have hF_lp : Tendsto (fun j ↦ eLpNorm
        (fun u ↦ (∑ k ∈ Finset.range (ns₁ j), ⟪eℕ k, fstar⟫_ℝ * gℕ k u) -
          (fstar : Lp ℝ 2 γ) u) 2 γ) atTop (𝓝 0) := by
      have heq : ∀ j, eLpNorm
          (fun u ↦ (∑ k ∈ Finset.range (ns₁ j), ⟪eℕ k, fstar⟫_ℝ * gℕ k u) -
            (fstar : Lp ℝ 2 γ) u) 2 γ = ‖Fℕ (ns₁ j) - fstar‖ₑ := fun j ↦ by
        have hdiff_ae : (fun u ↦ (∑ k ∈ Finset.range (ns₁ j), ⟪eℕ k, fstar⟫_ℝ * gℕ k u) -
            (fstar : Lp ℝ 2 γ) u) =ᵐ[γ]
            ((Fℕ (ns₁ j) : Lp ℝ 2 γ) - (fstar : Lp ℝ 2 γ) : Lp ℝ 2 γ) := by
          filter_upwards [Lp.coeFn_sub (Fℕ (ns₁ j) : Lp ℝ 2 γ) (fstar : Lp ℝ 2 γ),
            lp_linearComb_ae (Finset.range (ns₁ j)) (fun k ↦ ⟪eℕ k, fstar⟫_ℝ) eℕ,
            ae_all_iff.mpr hgℕ_ae] with u h1 h2 h3
          rw [h1, Pi.sub_apply, h2]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ congrArg (⟪eℕ k, fstar⟫_ℝ * ·) (h3 k)
        rw [eLpNorm_congr_ae hdiff_ae]
        exact (Lp.eNorm_def ((Fℕ (ns₁ j) : Lp ℝ 2 γ) - (fstar : Lp ℝ 2 γ))).symm
      simp_rw [heq]
      have hsub : Tendsto (fun j ↦ Fℕ (ns₁ j) - fstar) atTop (𝓝 0) := by
        simpa using (hF_norm.comp hns₁_mono.tendsto_atTop).sub (tendsto_const_nhds (x := fstar))
      simpa [Function.comp_def] using continuous_eNorm.continuousAt.tendsto.comp hsub
    have htm₂ : TendstoInMeasure γ
        (fun j u ↦ ∑ k ∈ Finset.range (ns₁ j), ⟪eℕ k, fstar⟫_ℝ * gℕ k u)
        atTop (fstar : Lp ℝ 2 γ) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hF_lp
    obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := htm₂.exists_seq_tendsto_ae
    refine ⟨fun k ↦ ns₁ (ns₂ k), fun k i ↦ eℕ i.1, fun k i ↦ gℕ i.1, fun k ↦ ?_,
      fun k i ↦ ⟨hgℕ_meas i.1, hgℕ_ae i.1⟩, ?_⟩
    · rw [orthonormal_iff_ite]; intro i j
      simpa [Fin.ext_iff] using orthonormal_iff_ite.mp eℕ.orthonormal i.1 j.1
    · filter_upwards [hns₁_ae, hns₂_ae] with u hu1 hu2
      have h1 : Tendsto (fun k ↦ ∑ i : Fin (ns₁ (ns₂ k)),
          gℕ i.1 u • covarianceRKHSEmb γ (eℕ i.1)) atTop (𝓝 u) := by
        refine (hu1.comp hns₂_mono.tendsto_atTop).congr fun k ↦ ?_
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ gℕ j u • covarianceRKHSEmb γ (eℕ j))
          (ns₁ (ns₂ k))).symm
      have h2 : Tendsto (fun k ↦ ∑ i : Fin (ns₁ (ns₂ k)),
          ⟪eℕ i.1, fstar⟫_ℝ * gℕ i.1 u) atTop (𝓝 ((fstar : Lp ℝ 2 γ) u)) := by
        refine hu2.congr fun k ↦ ?_
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ ⟪eℕ j, fstar⟫_ℝ * gℕ j u) (ns₁ (ns₂ k))).symm
      exact ⟨h1, h2⟩

end KarhunenLoeve

/-! ### Section 2: Compactness and Weak-to-Strong Continuity of `covarianceRKHSEmb` -/

section Compactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Compactness of the Cameron–Martin embedding**: for any centered Gaussian Borel probability
measure `γ` on a second-countable real Banach space `X`,
`covarianceRKHSEmb γ : CovarianceRKHS γ →L[ℝ] X` is a compact operator. -/
theorem IsGaussian.isCompactOperator_covarianceRKHSEmb {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) : IsCompactOperator (covarianceRKHSEmb γ : CovarianceRKHS γ → X) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (CovarianceRKHS γ)
  have hcount : Countable ι := countable_of_hilbertBasis b
  by_cases hfin : Finite ι
  · let _ : Fintype ι := Fintype.ofFinite ι
    have heq : (covarianceRKHSEmb γ) =
        ∑ i : ι, (innerSL ℝ (b i)).smulRight (covarianceRKHSEmb γ (b i)) := by
      ext f
      have hspan : ∑ i : ι, ⟪b i, f⟫_ℝ • b i = f := by
        have hsum := (b.hasSum_repr f).tsum_eq
        rw [tsum_fintype] at hsum
        simpa [HilbertBasis.repr_apply_apply] using hsum
      conv_lhs => rw [← hspan, map_sum]
      simp [map_smul]
    rw [heq]
    exact isCompactOperator_sum_smulRight Finset.univ b (fun i ↦ covarianceRKHSEmb γ (b i))
  · have hinf : Infinite ι := not_finite_iff_infinite.mp hfin
    let _ : Encodable ι := Encodable.ofCountable ι
    let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    let eqv : ℕ ≃ ι := (Denumerable.eqv ι).symm
    let eℕ : HilbertBasis ℕ ℝ (CovarianceRKHS γ) :=
      HilbertBasis.mk (v := fun k ↦ b (eqv k))
        (by
          rw [orthonormal_iff_ite]; intro i j
          simpa [eqv.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j))
        (by
          have hr : Set.range (fun k : ℕ ↦ b (eqv k)) = Set.range b := by
            ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨eqv k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨eqv.symm i, by simpa using hi⟩⟩
          rw [hr]; exact b.dense_span.symm.le)
    have hg_ex : ∀ k : ℕ, ∃ gk : X → ℝ, Measurable gk ∧ gk =ᵐ[γ] (eℕ k : Lp ℝ 2 γ) := fun k ↦
      ⟨(Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).mk _,
        (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).stronglyMeasurable_mk.measurable,
        (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).ae_eq_mk.symm⟩
    choose g hg_meas hg_ae using hg_ex
    let S : ℕ → X → X := fun N u ↦ ∑ k ∈ Finset.range N, g k u • covarianceRKHSEmb γ (eℕ k)
    let T : ℕ → CovarianceRKHS γ →L[ℝ] X := fun N ↦
      ∑ k ∈ Finset.range N, (innerSL ℝ (eℕ k)).smulRight (covarianceRKHSEmb γ (eℕ k))
    have hKL := IsGaussian.tendsto_eLpNorm_karhunenLoeve_nat hγ0 eℕ g hg_meas hg_ae
    have hKL_real : Tendsto (fun N ↦ (eLpNorm (S N - id) 2 γ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hKL
    have hT_int (N : ℕ) (f : CovarianceRKHS γ) :
        T N f = ∫ u, (f : Lp ℝ 2 γ) u • S N u ∂γ := by
      have hterm (k : ℕ) :
          ⟪eℕ k, f⟫_ℝ • covarianceRKHSEmb γ (eℕ k) =
            ∫ u, ((f : Lp ℝ 2 γ) u * g k u) • covarianceRKHSEmb γ (eℕ k) ∂γ := by
        have hinner : ⟪eℕ k, f⟫_ℝ = ∫ u, (f : Lp ℝ 2 γ) u * g k u ∂γ := by
          have h1 : ⟪eℕ k, f⟫_ℝ = ⟪(eℕ k : Lp ℝ 2 γ), (f : Lp ℝ 2 γ)⟫_ℝ := rfl
          rw [h1, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hg_ae k] with u hu
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hu, mul_comm]
        rw [hinner, integral_smul_const]
      have hint_term (k : ℕ) :
          Integrable (fun u ↦ ((f : Lp ℝ 2 γ) u * g k u) • covarianceRKHSEmb γ (eℕ k)) γ := by
        have hg_mem : MemLp (g k) 2 γ := (Lp.memLp (eℕ k : Lp ℝ 2 γ)).ae_eq (hg_ae k).symm
        exact ((Lp.memLp (f : Lp ℝ 2 γ)).integrable_mul hg_mem).smul_const _
      simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply]
      change ∑ k ∈ Finset.range N, ⟪eℕ k, f⟫_ℝ • covarianceRKHSEmb γ (eℕ k) = _
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun k _ ↦ hint_term k]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [S, Finset.smul_sum, smul_smul]
    have hS_mem (N : ℕ) : MemLp (S N) 2 γ :=
      memLp_finsetSum (Finset.range N) fun k _ ↦
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (covarianceRKHSEmb γ (eℕ k))).comp_memLp'
          ((Lp.memLp (eℕ k : Lp ℝ 2 γ)).ae_eq (hg_ae k).symm)
    have hT_bound (N : ℕ) : ‖covarianceRKHSEmb γ - T N‖ ≤ (eLpNorm (S N - id) 2 γ).toReal := by
      refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
      have hν := IsGaussian.memLp_two_id (μ := γ)
      have hS_diff_mem : MemLp (fun u ↦ u - S N u) 2 γ := hν.sub (hS_mem N)
      have hint_f_id : Integrable (fun u ↦ (f : Lp ℝ 2 γ) u • u) γ :=
        Integrable.mono'
          ((Lp.memLp (f : Lp ℝ 2 γ)).norm.integrable_mul hν.norm)
          ((Lp.aestronglyMeasurable _).smul hν.aestronglyMeasurable)
          (ae_of_all _ fun u ↦ (norm_smul _ _).le)
      have hint_f_S : Integrable (fun u ↦ (f : Lp ℝ 2 γ) u • S N u) γ :=
        Integrable.mono'
          ((Lp.memLp (f : Lp ℝ 2 γ)).norm.integrable_mul (hS_mem N).norm)
          ((Lp.aestronglyMeasurable _).smul (hS_mem N).aestronglyMeasurable)
          (ae_of_all _ fun u ↦ (norm_smul _ _).le)
      have hsub_eq : (covarianceRKHSEmb γ - T N) f = ∫ u, (f : Lp ℝ 2 γ) u • (u - S N u) ∂γ := by
        rw [sub_apply, covarianceRKHSEmb_apply hν f, hT_int N f, ← integral_sub hint_f_id hint_f_S]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [smul_sub]
      rw [hsub_eq, mul_comm]
      have hnorm_le : ‖∫ u, (f : Lp ℝ 2 γ) u • (u - S N u) ∂γ‖ ≤
          ∫ u, |(f : Lp ℝ 2 γ) u| * ‖u - S N u‖ ∂γ := by
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
        dsimp only; rw [norm_smul, Real.norm_eq_abs]
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (Lp.memLp (f : Lp ℝ 2 γ)).norm hS_diff_mem.norm
      have hf_sq : ∫ u, |(f : Lp ℝ 2 γ) u| ^ 2 ∂γ = ‖f‖ ^ 2 := by
        have heq := sq_toReal_eLpNorm_two_eq_integral (Lp.memLp (f : Lp ℝ 2 γ))
        rw [← Lp.norm_def] at heq
        simpa [Real.norm_eq_abs, sq_abs] using heq.symm
      have hdiff_sq : ∫ u, ‖u - S N u‖ ^ 2 ∂γ = (eLpNorm (S N - id) 2 γ).toReal ^ 2 := by
        rw [← sq_toReal_eLpNorm_two_eq_integral hS_diff_mem]
        have heq : (eLpNorm (fun u ↦ u - S N u) 2 γ) = eLpNorm (S N - id) 2 γ := by
          rw [← eLpNorm_neg]
          refine eLpNorm_congr_ae (ae_of_all _ fun u ↦ ?_)
          simp [Pi.sub_apply, neg_sub]
        rw [heq]
      have hsq : (∫ u, |(f : Lp ℝ 2 γ) u| * ‖u - S N u‖ ∂γ) ^ 2 ≤
          (‖f‖ * (eLpNorm (S N - id) 2 γ).toReal) ^ 2 := by
        calc (∫ u, |(f : Lp ℝ 2 γ) u| * ‖u - S N u‖ ∂γ) ^ 2
            ≤ (∫ u, ‖(f : Lp ℝ 2 γ) u‖ ^ 2 ∂γ) * ∫ u, ‖u - S N u‖ ^ 2 ∂γ := by
              simpa [Real.norm_eq_abs] using hcs
          _ = ‖f‖ ^ 2 * (eLpNorm (S N - id) 2 γ).toReal ^ 2 := by
              rw [show ∫ u, ‖(f : Lp ℝ 2 γ) u‖ ^ 2 ∂γ = ∫ u, |(f : Lp ℝ 2 γ) u| ^ 2 ∂γ from by
                  simp [Real.norm_eq_abs], hf_sq, hdiff_sq]
          _ = (‖f‖ * (eLpNorm (S N - id) 2 γ).toReal) ^ 2 := by ring
      exact hnorm_le.trans <| (sq_le_sq₀ (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).mp hsq
    have hT_tend : Tendsto T atTop (𝓝 (covarianceRKHSEmb γ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hKL_real ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
      exact (hT_bound n).trans_lt hlt
    exact isCompactOperator_of_tendsto hT_tend (Eventually.of_forall fun N ↦
      isCompactOperator_sum_smulRight (Finset.range N) eℕ (fun k ↦ covarianceRKHSEmb γ (eℕ k)))

/-- **Weak-to-strong continuity of the Cameron–Martin embedding**: every sequence weakly
convergent in `CovarianceRKHS γ` maps under `covarianceRKHSEmb γ` to a norm-convergent sequence in
`X`. -/
theorem IsGaussian.tendsto_covarianceRKHSEmb_of_tendsto_weak {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {f : ℕ → CovarianceRKHS γ} {fstar : CovarianceRKHS γ}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ (CovarianceRKHS γ) (f n)) atTop
      (𝓝 (toWeakSpace ℝ (CovarianceRKHS γ) fstar))) :
    Tendsto (fun n ↦ covarianceRKHSEmb γ (f n)) atTop (𝓝 (covarianceRKHSEmb γ fstar)) :=
  ContinuousLinearMap.isDunfordPettis_def.mp
    (IsGaussian.isCompactOperator_covarianceRKHSEmb hγ0).isDunfordPettis hf

end Compactness

/-- Positive operator-norm domination constant for `covarianceRKHSEmb γ`:
`∃ C > 0, ∀ f : CovarianceRKHS γ, ‖covarianceRKHSEmb γ f‖ ≤ C * ‖f‖`. -/
theorem IsGaussian.exists_pos_opNorm_le_covarianceRKHSEmb {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] (γ : Measure X) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : CovarianceRKHS γ, ‖covarianceRKHSEmb γ f‖ ≤ C * ‖f‖ :=
  ⟨max 1 ‖covarianceRKHSEmb γ‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f ↦
    ((covarianceRKHSEmb γ).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f))⟩

end ProbabilityTheory
