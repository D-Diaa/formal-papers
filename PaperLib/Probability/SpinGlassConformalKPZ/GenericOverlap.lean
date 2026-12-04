module

public import PaperLib.Probability.SpinGlassConformalKPZ.GenericIBP
public import PaperLib.Probability.SpinGlassConformalKPZ.RPCOverlap
public import PaperLib.Probability.SpinGlassConformalKPZ.RPCExist
public import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Generic Mixed $p$-Spin Overlap Convergence and RPC Limit

Proves `panchenko_generic_overlap_convergence_aux.{u}` under standard Lean axioms:
1. Existence of an RPC overlap law `νStar` governed by `parisiMinimizer β h`.
2. Weak-$*$ convergence of `pSpinOverlapLaw` across arbitrary universes `u` to `νStar` when
   `β` is generic (`IsGenericPSpinWeights β`).
3. Right-differentiability of `t ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h`
   at `(β p) ^ 2` with derivative `(1 / 2) * (1 - ∫ q, q^p ∂(parisiMinimizer β h))` for `p ≥ 2`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section FullIBPAndMarginals

private lemma ibp_full {N : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (ψ : (Fin n → Fin N → Bool) → ℝ) :
    (∫ ω, (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs ∂(pInf N)) =
      β (k + 2) * ∫ ω, ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
          (∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2) -
            (n : ℝ) * ∑ σ' : Fin N → Bool,
              pSpinGibbsWeight β (gInf N) h ω σ' *
                (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)) ∂(pInf N) := by
  let Mψ : ℝ := ∑ σs : Fin n → Fin N → Bool, |ψ σs|
  let LHS_fn (M : ℕ) (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
        pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs
  let LHS_lim (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
        pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs
  let RHS_fn (M : ℕ) (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) * ψ σs *
        (∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2) -
          (n : ℝ) * ∑ σ' : Fin N → Bool,
            pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
              (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2))
  let RHS_lim (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
        (∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2) -
          (n : ℝ) * ∑ σ' : Fin N → Bool,
            pSpinGibbsWeight β (gInf N) h ω σ' *
              (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2))
  have hae_w := ae_tendsto_pSpinGibbsWeight_trunc (N := N) hβ h
  have hwa (β' : ℕ → ℝ) (hβ' : IsAdmissiblePSpinWeights β') (σ : Fin N → Bool) :
      AEStronglyMeasurable (fun ω ↦ pSpinGibbsWeight β' (gInf N) h ω σ) (pInf N) :=
    ((Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_pSpinHamiltonian_inf hβ' σ).add_const _)).div
      (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp_aemeasurable
          ((aemeasurable_pSpinHamiltonian_inf hβ' τ).add_const _))).aestronglyMeasurable
  have hLHS_lim : Tendsto (fun M ↦ ∫ ω, LHS_fn M ω ∂(pInf N)) atTop
      (𝓝 (∫ ω, LHS_lim ω ∂(pInf N))) := by
    let bound (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
      (1 / (N : ℝ)) * Mψ * ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω|
    have hbound_int : Integrable bound (pInf N) :=
      (integrable_sum_abs_pSpinFieldK N k).const_mul ((1 / (N : ℝ)) * Mψ)
    refine tendsto_integral_of_dominated_convergence bound (fun M ↦ ?_) hbound_int
      (fun M ↦ .of_forall fun ω ↦ ?_) ?_
    · refine ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun σs _ ↦
        ((aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
          hwa _ (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) (σs i)).mul
          (measurable_pSpinFieldK N k (σs ⟨0, hn⟩)).aestronglyMeasurable).mul
          aestronglyMeasurable_const)).const_mul _
    · rw [Real.norm_eq_abs]
      dsimp only [LHS_fn, bound]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
      have hsum_le : ∑ σs : Fin n → Fin N → Bool,
          |(∏ i : Fin n, pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)) *
            pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs| ≤
          ∑ σs : Fin n → Fin N → Bool, |ψ σs| * ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω| := by
        refine Finset.sum_le_sum fun σs _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
          pSpinGibbsWeight_nonneg _ _ _ _ _)]
        have hp1 : ∏ i : Fin n,
            pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
            simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
              (f := fun τ ↦ pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ)
              (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
        have hfs : |pSpinFieldK N k (σs ⟨0, hn⟩) ω| ≤
            ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω| :=
          Finset.single_le_sum (f := fun σ ↦ |pSpinFieldK N k σ ω|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (σs ⟨0, hn⟩))
        calc (∏ i, _) * |pSpinFieldK N k (σs ⟨0, hn⟩) ω| * |ψ σs|
            ≤ 1 * (∑ σ, |pSpinFieldK N k σ ω|) * |ψ σs| :=
              mul_le_mul (mul_le_mul hp1 hfs (abs_nonneg _) zero_le_one) le_rfl (abs_nonneg _)
                (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          _ = |ψ σs| * ∑ σ, |pSpinFieldK N k σ ω| := by ring
      calc (1 / (N : ℝ)) * |∑ σs, _|
          ≤ (1 / (N : ℝ)) * ∑ σs, |ψ σs| * ∑ σ, |pSpinFieldK N k σ ω| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le)
              (by positivity)
        _ = 1 / (N : ℝ) * Mψ * ∑ σ, |pSpinFieldK N k σ ω| := by
            dsimp only [Mψ]; rw [← Finset.sum_mul, mul_assoc]
    · filter_upwards [hae_w] with ω hω
      exact tendsto_const_nhds.mul (tendsto_finset_sum_real Finset.univ fun σs _ ↦
        ((tendsto_finset_prod_real Finset.univ fun i _ ↦ hω (σs i)).mul
          tendsto_const_nhds).mul tendsto_const_nhds)
  have hRHS_lim : Tendsto (fun M ↦ ∫ ω, RHS_fn M ω ∂(pInf N)) atTop
      (𝓝 (∫ ω, RHS_lim ω ∂(pInf N))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mψ * (2 * (n : ℝ)))
      (fun M ↦ ?_) (integrable_const _) (fun M ↦ .of_forall fun ω ↦ ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun σs _ ↦
        ((aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
          hwa _ (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) (σs i)).mul
          aestronglyMeasurable_const).mul
          (aestronglyMeasurable_const.sub ((Finset.aestronglyMeasurable_fun_sum Finset.univ
            fun σ' _ ↦ (hwa _ (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) σ').mul
              aestronglyMeasurable_const).const_mul _))
    · rw [Real.norm_eq_abs]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σs _ ↦ ?_)).trans_eq (by dsimp only [Mψ]; rw [Finset.sum_mul])
      have hp1 : |∏ i : Fin n,
          pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω (σs i)| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
          simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
            (f := fun τ ↦ pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω τ)
            (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
      have hov_le (σ₁ σ₂ : Fin N → Bool) : |(pSpinOverlap σ₁ σ₂) ^ (k + 2)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_pSpinOverlap_le_one _ _)
      have hbr : |∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2) -
          (n : ℝ) * ∑ σ', pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
            (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)| ≤ 2 * (n : ℝ) := by
        have hs1 : |∑ i : Fin n, (pSpinOverlap (σs ⟨0, hn⟩) (σs i)) ^ (k + 2)| ≤ n :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
            hov_le _ _).trans_eq (by simp))
        have hs2_le (σ' : Fin N → Bool) :
            |pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
              (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)| ≤
              pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' := by
          rw [abs_mul, abs_of_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _)]
          exact mul_le_of_le_one_right (pSpinGibbsWeight_nonneg _ _ _ _ _) (hov_le _ _)
        have hs2 : |∑ σ', pSpinGibbsWeight (pSpinTruncWeights M β) (gInf N) h ω σ' *
            (pSpinOverlap (σs ⟨0, hn⟩) σ') ^ (k + 2)| ≤ 1 :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun σ' _ ↦ hs2_le σ').trans_eq
              (sum_pSpinGibbsWeight _ _ _ _))
        calc _ ≤ |∑ i : Fin n, _| + |(n : ℝ) * ∑ σ', _| := abs_sub _ _
          _ ≤ n + n * 1 := add_le_add hs1 (by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg n))
          _ = 2 * (n : ℝ) := by ring
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 * |ψ σs|) * (2 * (n : ℝ)) :=
            mul_le_mul (mul_le_mul hp1 le_rfl (abs_nonneg _) zero_le_one) hbr (abs_nonneg _)
              (by positivity)
        _ = |ψ σs| * (2 * (n : ℝ)) := by ring
    · filter_upwards [hae_w] with ω hω
      refine tendsto_finset_sum_real Finset.univ fun σs _ ↦ ?_
      exact ((tendsto_finset_prod_real Finset.univ fun i _ ↦ hω (σs i)).mul
          tendsto_const_nhds).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_finset_sum_real Finset.univ fun σ' _ ↦ (hω σ').mul tendsto_const_nhds)))
  have hev_eq : ∀ᶠ M in atTop,
      ∫ ω, LHS_fn M ω ∂(pInf N) = β (k + 2) * ∫ ω, RHS_fn M ω ∂(pInf N) :=
    eventually_atTop.mpr ⟨k + 1, fun M hM ↦ ibp_trunc_full hN β h (by omega) hn ψ⟩
  exact tendsto_nhds_unique_of_eventuallyEq hLHS_lim (hRHS_lim.const_mul (β (k + 2))) hev_eq

private lemma aemeasurable_map_pSpinReplicaMeasure_inf {N : ℕ} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    AEMeasurable (fun ω ↦ (pSpinReplicaMeasure β (gInf N) h ω).map pSpinOverlapArray) (pInf N) := by
  let H' : (Fin N → Bool) → (PSpinCouplingIndex N → ℝ) → ℝ := fun σ ↦
    (aemeasurable_pSpinHamiltonian_inf hβ σ).mk (pSpinHamiltonian β (gInf N) σ)
  have hH'_meas : ∀ σ, Measurable (H' σ) := fun σ ↦
    (aemeasurable_pSpinHamiltonian_inf hβ σ).measurable_mk
  have hH'_ae : ∀ᵐ ω ∂(pInf N), ∀ σ, H' σ ω = pSpinHamiltonian β (gInf N) σ ω :=
    ae_all_iff.mpr fun σ ↦ (aemeasurable_pSpinHamiltonian_inf hβ σ).ae_eq_mk.symm
  let Z' (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    ∑ σ : Fin N → Bool, Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i))
  have hZ'_pos (ω) : 0 < Z' ω := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let w' (ω : PSpinCouplingIndex N → ℝ) (σ : Fin N → Bool) : ℝ :=
    Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i)) / Z' ω
  have hw'_nn (ω σ) : 0 ≤ w' ω σ := div_nonneg (Real.exp_pos _).le (hZ'_pos ω).le
  have hw'_sum (ω) : ∑ σ : Fin N → Bool, w' ω σ = 1 := by
    simp only [w', ← Finset.sum_div]; exact div_self (hZ'_pos ω).ne'
  have hw'_meas (σ) : Measurable fun ω ↦ w' ω σ :=
    (Real.measurable_exp.comp ((hH'_meas σ).add measurable_const)).div
      (Finset.measurable_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp ((hH'_meas τ).add measurable_const))
  let G0 (ω : PSpinCouplingIndex N → ℝ) : ProbabilityMeasure (Fin N → Bool) :=
    ⟨(PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w' ω σ)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw'_nn ω σ, hw'_sum ω,
        ENNReal.ofReal_one])).toMeasure,
      PMF.toMeasure.isProbabilityMeasure _⟩
  have hG0_meas : Measurable G0 := by
    classical
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_)
    have heval : (fun ω ↦ (G0 ω : Measure (Fin N → Bool)) s) =
        fun ω ↦ ∑ σ : Fin N → Bool, if σ ∈ s then ENNReal.ofReal (w' ω σ) else 0 := by
      ext ω
      simp only [G0, ProbabilityMeasure.coe_mk, PMF.toMeasure_apply_fintype, PMF.ofFintype_apply,
        Set.indicator]
    change Measurable fun ω ↦ (G0 ω : Measure (Fin N → Bool)) s
    rw [heval]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ by
      by_cases hmem : σ ∈ s
      · simp only [hmem, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp (hw'_meas σ)
      · simp only [hmem, ↓reduceIte]; exact measurable_const
  refine ((Measure.measurable_map _ measurable_pSpinOverlapArray).comp
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG0_meas)).aemeasurable.congr ?_
  filter_upwards [hH'_ae] with ω hω
  have hGeq : (G0 ω : Measure (Fin N → Bool)) = pSpinGibbsMeasure β (gInf N) h ω := by
    refine Measure.ext_of_singleton fun σ ↦ ?_
    rw [pSpinGibbsMeasure_singleton]
    simp only [G0, ProbabilityMeasure.coe_mk, PMF.toMeasure_apply_fintype, PMF.ofFintype_apply,
      Set.indicator_singleton, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, w', Z',
      pSpinGibbsWeight_def, pSpinPartition_def, hω]
  dsimp only [Function.comp_apply]
  rw [pSpinReplicaMeasure_def, hGeq]

private lemma integral_pSpinOverlapLaw_fin {N : ℕ} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) (n : ℕ) (φ : (Fin n → Fin N → Bool) → ℝ)
    (f : OverlapArray → ℝ) (hf_cont : Continuous f)
    (hf_eq : ∀ σs : ℕ → Fin N → Bool,
      f (pSpinOverlapArray σs) = φ (fun i : Fin n ↦ σs (i : ℕ))) :
    (∫ Q, f Q ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) =
      ∫ ω, ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * φ σs ∂(pInf N) := by
  have hdis := isStandardGaussianDisorder_gInf N
  have hprob := isProbabilityMeasure_pSpinOverlapMeasure hβ hdis h
  rw [pSpinOverlapLaw_toMeasure hβ hdis h, pSpinOverlapMeasure_def]
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf_cont.continuousOn
  have hintBind : Integrable f (pSpinOverlapMeasure (pInf N) β (gInf N) h) :=
    Integrable.of_bound hf_cont.aestronglyMeasurable C (.of_forall fun Q ↦ hC Q (Set.mem_univ Q))
  rw [Measure.integral_bind (aemeasurable_map_pSpinReplicaMeasure_inf hβ h) hintBind]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [integral_map measurable_pSpinOverlapArray.aemeasurable hf_cont.aestronglyMeasurable]
  simp_rw [hf_eq]
  let proj : (ℕ → Fin N → Bool) → (Fin n → Fin N → Bool) := fun σs i ↦ σs (i : ℕ)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hmap : (pSpinReplicaMeasure β (gInf N) h ω).map proj =
      Measure.pi fun _ : Fin n ↦ pSpinGibbsMeasure β (gInf N) h ω := by
    let p : ProbabilityMeasure (Fin N → Bool) := ⟨pSpinGibbsMeasure β (gInf N) h ω, inferInstance⟩
    dsimp only [proj]
    rw [pSpinReplicaMeasure_def]
    exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const p n
  rw [← integral_map hproj_meas.aemeasurable (measurable_of_finite φ).aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun σs _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [pSpinGibbsMeasure_singleton, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (pSpinGibbsWeight_nonneg _ _ _ _ _)]

end FullIBPAndMarginals

section GibbsFieldConcentration

private lemma gibbs_abs_pSpinFieldK_sub_le {N : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (k : ℕ) (h : ℝ) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let s := β (k + 2)
    ∀ᵐ ω ∂(pInf N),
      ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
          |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L| ≤
        Real.log 2 / ((N : ℝ) * δ) +
          (|(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
              pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
            |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
              pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|) := by
  intro s
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNd_pos : (0 : ℝ) < (N : ℝ) * δ := mul_pos hNpos hδ
  filter_upwards [ae_summable_pSpinTerm_inf (N := N) hβ k] with ω hω
  let w (σ : Fin N → Bool) : ℝ := pSpinGibbsWeight β (gInf N) h ω σ
  let X (σ : Fin N → Bool) : ℝ := (1 / (N : ℝ)) * pSpinFieldK N k σ ω - L
  have hw_nn : ∀ σ ∈ (Finset.univ : Finset (Fin N → Bool)), 0 ≤ w σ :=
    fun σ _ ↦ pSpinGibbsWeight_nonneg β (gInf N) h ω σ
  have hw_sum : ∑ σ : Fin N → Bool, w σ = 1 := sum_pSpinGibbsWeight β (gInf N) h ω
  have hjensen := convexOn_exp.map_sum_le hw_nn hw_sum
    (fun σ _ ↦ Set.mem_univ ((N : ℝ) * δ * |X σ|))
  simp only [smul_eq_mul] at hjensen
  have harg : ∑ σ : Fin N → Bool, w σ * ((N : ℝ) * δ * |X σ|) =
      (N : ℝ) * δ * ∑ σ : Fin N → Bool, w σ * |X σ| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hexp_abs (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total x 0 with hle | hge
    · rw [abs_of_nonpos hle]; linarith [Real.exp_pos x]
    · rw [abs_of_nonneg hge]; linarith [Real.exp_pos (-x)]
  have hsum_exp : ∑ σ : Fin N → Bool, w σ * Real.exp ((N : ℝ) * δ * |X σ|) ≤
      (∑ σ : Fin N → Bool, w σ * Real.exp ((N : ℝ) * δ * X σ)) +
        (∑ σ : Fin N → Bool, w σ * Real.exp (-((N : ℝ) * δ * X σ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn σ (Finset.mem_univ σ))
    rw [show (N : ℝ) * δ * |X σ| = |(N : ℝ) * δ * X σ| by
      rw [abs_mul, abs_of_nonneg hNd_pos.le]]
    exact hexp_abs _
  have heval (t : ℝ) :
      (∑ σ : Fin N → Bool, w σ * Real.exp (t * (N : ℝ) * X σ)) =
        Real.exp ((N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + t))
          (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω - t * L)) := by
    have hupd_self : Function.update β (k + 2) s = β := by simp [s]
    have hZ_s := pSpinPartition_pos β (gInf N) h ω
    have hZ_st := pSpinPartition_pos (Function.update β (k + 2) (s + t)) (gInf N) h ω
    have hterm (σ : Fin N → Bool) :
        w σ * Real.exp (t * (N : ℝ) * X σ) =
          Real.exp (pSpinHamiltonian (Function.update β (k + 2) (s + t)) (gInf N) σ ω +
            h * ∑ i : Fin N, isingSpin (σ i)) *
            Real.exp (-((N : ℝ) * t * L)) / pSpinPartition β (gInf N) h ω := by
      have hs := pSpinHamiltonian_update_eq k σ (hω σ) s
      rw [hupd_self] at hs
      have hst := pSpinHamiltonian_update_eq k σ (hω σ) (s + t)
      have harg_t : t * (N : ℝ) * X σ = t * pSpinFieldK N k σ ω - (N : ℝ) * t * L := by
        dsimp only [X]; field_simp [hNpos.ne']
      rw [harg_t]
      simp only [w, pSpinGibbsWeight_def]
      rw [hs, hst, sub_eq_add_neg, Real.exp_add]
      have hlin : pSpinHamiltonian (Function.update β (k + 2) 0) (gInf N) σ ω +
          s * pSpinFieldK N k σ ω + (h * ∑ i : Fin N, isingSpin (σ i) +
            (t * pSpinFieldK N k σ ω + -((N : ℝ) * (t * L)))) =
          pSpinHamiltonian (Function.update β (k + 2) 0) (gInf N) σ ω +
            (s + t) * pSpinFieldK N k σ ω + h * ∑ i : Fin N, isingSpin (σ i) +
            -((N : ℝ) * t * L) := by ring
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, hlin,
        Real.exp_add]
      simp only [mul_assoc]
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← pSpinPartition_def]
    rw [pSpinRandomFreeEnergy_def, pSpinRandomFreeEnergy_def]
    have hlog_sub : (N : ℝ) * ((1 / (N : ℝ)) * Real.log (pSpinPartition
          (Function.update β (k + 2) (s + t)) (gInf N) h ω) -
        (1 / (N : ℝ)) * Real.log (pSpinPartition β (gInf N) h ω) - t * L) =
        Real.log (pSpinPartition (Function.update β (k + 2) (s + t)) (gInf N) h ω) -
          Real.log (pSpinPartition β (gInf N) h ω) + (-((N : ℝ) * t * L)) := by
      field_simp [hNpos.ne']; ring
    rw [hlog_sub, Real.exp_add, Real.exp_sub, Real.exp_log hZ_st, Real.exp_log hZ_s]
    ring
  have hev_p : (∑ σ : Fin N → Bool, w σ * Real.exp ((N : ℝ) * δ * X σ)) =
      Real.exp ((N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ))
        (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω - δ * L)) := by
    have h1 := heval δ
    have harg_p (σ : Fin N → Bool) : δ * (N : ℝ) * X σ = (N : ℝ) * δ * X σ := by ring
    simpa only [harg_p] using h1
  have hev_m : (∑ σ : Fin N → Bool, w σ * Real.exp (-((N : ℝ) * δ * X σ))) =
      Real.exp ((N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ))
        (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω + δ * L)) := by
    have h1 := heval (-δ)
    have harg_m (σ : Fin N → Bool) : (-δ) * (N : ℝ) * X σ = -((N : ℝ) * δ * X σ) := by ring
    simp_rw [harg_m] at h1
    simpa only [← sub_eq_add_neg, neg_mul, sub_neg_eq_add] using h1
  let B : ℝ :=
    |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
        pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
      |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
        pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|
  have hb1 : (N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
      pSpinRandomFreeEnergy β (gInf N) h ω - δ * L) ≤ (N : ℝ) * δ * B := by
    have heq : (N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
        pSpinRandomFreeEnergy β (gInf N) h ω - δ * L) =
        (N : ℝ) * δ * ((pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ))
          (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L) := by
      field_simp [hδ.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hNd_pos.le
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hb2 : (N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
      pSpinRandomFreeEnergy β (gInf N) h ω + δ * L) ≤ (N : ℝ) * δ * B := by
    have heq : (N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
        pSpinRandomFreeEnergy β (gInf N) h ω + δ * L) =
        (N : ℝ) * δ * ((pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ))
          (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L) := by
      field_simp [hδ.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hNd_pos.le
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have htot : Real.exp ((N : ℝ) * δ * ∑ σ : Fin N → Bool, w σ * |X σ|) ≤
      Real.exp (Real.log 2 + (N : ℝ) * δ * B) := by
    calc Real.exp ((N : ℝ) * δ * ∑ σ : Fin N → Bool, w σ * |X σ|)
        = Real.exp (∑ σ : Fin N → Bool, w σ * ((N : ℝ) * δ * |X σ|)) := by rw [harg]
      _ ≤ ∑ σ : Fin N → Bool, w σ * Real.exp ((N : ℝ) * δ * |X σ|) := hjensen
      _ ≤ (∑ σ : Fin N → Bool, w σ * Real.exp ((N : ℝ) * δ * X σ)) +
          (∑ σ : Fin N → Bool, w σ * Real.exp (-((N : ℝ) * δ * X σ))) := hsum_exp
      _ = Real.exp ((N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ))
            (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω - δ * L)) +
          Real.exp ((N : ℝ) * (pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ))
            (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω + δ * L)) := by
          rw [hev_p, hev_m]
      _ ≤ Real.exp ((N : ℝ) * δ * B) + Real.exp ((N : ℝ) * δ * B) :=
          add_le_add (Real.exp_le_exp.mpr hb1) (Real.exp_le_exp.mpr hb2)
      _ = Real.exp (Real.log 2 + (N : ℝ) * δ * B) := by
          rw [Real.exp_add, Real.exp_log two_pos]; ring
  have hlin := Real.exp_le_exp.mp htot
  rw [← le_div_iff₀' hNd_pos, add_div, mul_div_cancel_left₀ _ hNd_pos.ne'] at hlin
  exact hlin

private lemma tendsto_gibbs_abs_pSpinFieldK_sub {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (k : ℕ) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    Tendsto (fun N ↦ ∫ ω, ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
        |(1 / (N : ℝ)) * pSpinFieldK N k σ ω -
          β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
            ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))| ∂(pInf N))
      atTop (𝓝 0) := by
  let s := β (k + 2)
  let Φ (u : ℝ) : ℝ := parisiVariationalInf (Function.update β (k + 2) u) h
  let L : ℝ := s * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
    ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  have hΦ_deriv : HasDerivAt Φ L s := hasDerivAt_parisiVariationalInf_update hβ hpos k h hζ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_d := hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_d
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hlim_d (ε / 8) (by positivity)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have h_pos_d : |(Φ (s + δ) - Φ s) / δ - L| < ε / 8 := by
    have hne : s + δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s + δ) s < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact half_lt_self hδ₀
    simpa [slope_def_field, Real.dist_eq] using hδ₀_spec hne hdt
  have h_neg_d : |(Φ (s - δ) - Φ s) / δ + L| < ε / 8 := by
    have hne : s - δ ∈ ({s}ᶜ : Set ℝ) := by simp [hδ.ne']
    have hdt : dist (s - δ) s < δ₀ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact half_lt_self hδ₀
    have hsl := hδ₀_spec hne hdt
    have hid : slope Φ s (s - δ) - L = -((Φ (s - δ) - Φ s) / δ + L) := by
      rw [slope_def_field]; field_simp [hδ.ne']; ring
    rw [Real.dist_eq, hid, abs_neg] at hsl
    exact hsl
  have hupd_self : Function.update β (k + 2) s = β := by simp [s]
  have hF_lim (u : ℝ) :
      Tendsto (fun N ↦ pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h)
        atTop (𝓝 (Φ u)) :=
    tendsto_pSpinFreeEnergy_seq_parisiVariationalInf.{0} (isAdmissiblePSpinWeights_update hβ _ u)
      h _ (fun N ↦ pInf N) (fun N ↦ gInf N) (fun N _ ↦ isStandardGaussianDisorder_gInf N)
  have hev_F (u : ℝ) : ∀ᶠ N in atTop,
      |pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h - Φ u| <
        ε * δ / 16 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hF_lim u) (ε * δ / 16) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN⟩
  have hconc_lim (u : ℝ) (hu : IsAdmissiblePSpinWeights (Function.update β (k + 2) u)) :
      ∀ᶠ N in atTop,
        ∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω -
          pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h| ∂(pInf N) <
          ε * δ / 16 := by
    let C := pSpinCovSeries (Function.update β (k + 2) u) 1
    have h0 : Tendsto (fun N : ℕ ↦ Real.sqrt (C / (N : ℝ))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h0 (ε * δ / 16) (by positivity)
    refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hbd := integral_abs_pSpinRandomFreeEnergy_sub_le (le_trans (le_max_right _ _) hN) hu
      (isStandardGaussianDisorder_gInf N) h
    have hlt : Real.sqrt (C / (N : ℝ)) < ε * δ / 16 := by
      have := hN₀ N (le_trans (le_max_left _ _) hN)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact hbd.trans_lt hlt
  have hlog_lim : ∀ᶠ N : ℕ in atTop, Real.log 2 / ((N : ℝ) * δ) < ε / 4 := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log 2 / ((N : ℝ) * δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h0 (ε / 4) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
        0 ≤ Real.log 2 / ((N : ℝ) * δ))] using hN₀ N hN⟩
  have hev := (eventually_ge_atTop 1).and ((hev_F (s + δ)).and ((hev_F s).and ((hev_F (s - δ)).and
    ((hconc_lim (s + δ) (isAdmissiblePSpinWeights_update hβ (k + 2) (s + δ))).and
      ((hconc_lim s (isAdmissiblePSpinWeights_update hβ (k + 2) s)).and
        ((hconc_lim (s - δ) (isAdmissiblePSpinWeights_update hβ (k + 2) (s - δ))).and
          hlog_lim))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hFp, hFs, hFm, hCp, hCs, hCm, hlog⟩ := hN₀ N hN
  rw [hupd_self] at hFs hCs
  have hdis := isStandardGaussianDisorder_gInf N
  have hβp := isAdmissiblePSpinWeights_update hβ (k + 2) (s + δ)
  have hβm := isAdmissiblePSpinWeights_update hβ (k + 2) (s - δ)
  have hf_int (β' : ℕ → ℝ) (hβ' : IsAdmissiblePSpinWeights β') :
      Integrable (pSpinRandomFreeEnergy β' (gInf N) h) (pInf N) :=
    (memLp_pSpinRandomFreeEnergy hβ' hdis h).integrable one_le_two
  have hfp := hf_int _ hβp
  have hfs := hf_int β hβ
  have hfm := hf_int _ hβm
  have haeW (σ : Fin N → Bool) : AEMeasurable (fun ω ↦ pSpinGibbsWeight β (gInf N) h ω σ)
      (pInf N) :=
    (Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)).div
      (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp_aemeasurable
          ((aemeasurable_pSpinHamiltonian_inf hβ τ).add_const _))
  have hL_int : Integrable (fun ω ↦ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
      |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|) (pInf N) := by
    have hae : AEStronglyMeasurable (fun ω ↦ ∑ σ : Fin N → Bool,
        pSpinGibbsWeight β (gInf N) h ω σ * |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|)
        (pInf N) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ ↦
        ((haeW σ).mul ((continuous_abs.measurable.comp
          (((measurable_pSpinFieldK N k σ).const_mul (1 / (N : ℝ))).sub
            measurable_const)).aemeasurable)).aestronglyMeasurable
    refine ((integrable_sum_abs_pSpinFieldK N k).const_mul (1 / (N : ℝ)) |>.add
      (integrable_const |L|)).mono' hae (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
        |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L| :=
      Finset.sum_nonneg fun σ _ ↦ mul_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
          |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|
        ≤ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
            ((1 / (N : ℝ)) * |pSpinFieldK N k σ ω| + |L|) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
            (pSpinGibbsWeight_nonneg _ _ _ _ _)
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
      _ ≤ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
            ((1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| + |L|) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
            (pSpinGibbsWeight_nonneg _ _ _ _ _)
          have hs_le : (1 / (N : ℝ)) * |pSpinFieldK N k σ ω| ≤
              (1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun τ ↦ |pSpinFieldK N k τ ω|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ))
              (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
          linarith
      _ = (1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| + |L| := by
          rw [← Finset.sum_mul, sum_pSpinGibbsWeight, one_mul]
  let FN (u : ℝ) := pSpinFreeEnergy (pInf N) (Function.update β (k + 2) u) (gInf N) h
  have hbd_ae := gibbs_abs_pSpinFieldK_sub_le hN1 hβ k h L hδ
  let RHS (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
    Real.log 2 / ((N : ℝ) * δ) +
      (|(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
        |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|)
  have hRHS_int : Integrable RHS (pInf N) :=
    (integrable_const _).add
      (((((hfp.sub hfs).div_const δ).sub (integrable_const L)).abs).add
        ((((hfm.sub hfs).div_const δ).add (integrable_const L)).abs))
  have hint_le : ∫ ω, ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
      |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L| ∂(pInf N) ≤ ∫ ω, RHS ω ∂(pInf N) :=
    integral_mono_ae hL_int hRHS_int hbd_ae
  have hdiv_abs (x : ℝ) : |x / δ| = |x| / δ := by rw [abs_div, abs_of_pos hδ]
  have hdiff_int (u c : ℝ) (hfu : Integrable (pSpinRandomFreeEnergy (Function.update β (k + 2) u)
        (gInf N) h) (pInf N))
      (hFu : |FN u - Φ u| < ε * δ / 16)
      (hCu : (∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω -
        FN u| ∂(pInf N)) < ε * δ / 16)
      (hslope : |(Φ u - Φ s) / δ + c| < ε / 8) :
      ∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω -
          pSpinRandomFreeEnergy β (gInf N) h ω) / δ + c| ∂(pInf N) < 3 * ε / 8 := by
    let Ru (ω : PSpinCouplingIndex N → ℝ) :=
      pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω
    let Rs (ω : PSpinCouplingIndex N → ℝ) := pSpinRandomFreeEnergy β (gInf N) h ω
    have hpw (ω : PSpinCouplingIndex N → ℝ) :
        |(Ru ω - Rs ω) / δ + c| ≤
          (|Ru ω - FN u| + |Rs ω - FN s|) / δ +
          (|FN u - Φ u| / δ + |FN s - Φ s| / δ + |(Φ u - Φ s) / δ + c|) := by
      have hid : (Ru ω - Rs ω) / δ + c =
          ((Ru ω - FN u) - (Rs ω - FN s)) / δ +
            (FN u - Φ u) / δ - (FN s - Φ s) / δ + ((Φ u - Φ s) / δ + c) := by
        field_simp [hδ.ne']; ring
      have hdiv_le (a b : ℝ) : |(a - b) / δ| ≤ (|a| + |b|) / δ := by
        rw [hdiv_abs]; exact div_le_div_of_nonneg_right (abs_sub a b) hδ.le
      have h1 := abs_add_le
        (((Ru ω - FN u) - (Rs ω - FN s)) / δ + (FN u - Φ u) / δ - (FN s - Φ s) / δ)
        ((Φ u - Φ s) / δ + c)
      have h2 := abs_sub
        (((Ru ω - FN u) - (Rs ω - FN s)) / δ + (FN u - Φ u) / δ)
        ((FN s - Φ s) / δ)
      have h3 := abs_add_le
        (((Ru ω - FN u) - (Rs ω - FN s)) / δ)
        ((FN u - Φ u) / δ)
      have h4 := hdiv_le (Ru ω - FN u) (Rs ω - FN s)
      simp only [hdiv_abs] at h2 h3 h4
      rw [hid]
      linarith
    have hint1 : Integrable (fun ω ↦ |(Ru ω - Rs ω) / δ + c|) (pInf N) :=
      ((((hfu.sub hfs).div_const δ).add (integrable_const c)).abs)
    have hint_l : Integrable (fun ω ↦ (|Ru ω - FN u| + |Rs ω - FN s|) / δ) (pInf N) :=
      (((hfu.sub (integrable_const _)).abs.add
        (hfs.sub (integrable_const _)).abs).div_const δ)
    have hint2 : Integrable (fun ω ↦ (|Ru ω - FN u| + |Rs ω - FN s|) / δ +
        (|FN u - Φ u| / δ + |FN s - Φ s| / δ + |(Φ u - Φ s) / δ + c|)) (pInf N) :=
      hint_l.add (integrable_const _)
    have hint_Ru : Integrable (fun ω ↦ |Ru ω - FN u|) (pInf N) :=
      (hfu.sub (integrable_const _)).abs
    have hint_Rs : Integrable (fun ω ↦ |Rs ω - FN s|) (pInf N) :=
      (hfs.sub (integrable_const _)).abs
    have h_int_sum : (∫ ω, |Ru ω - FN u| + |Rs ω - FN s| ∂(pInf N)) =
        (∫ ω, |Ru ω - FN u| ∂(pInf N)) + (∫ ω, |Rs ω - FN s| ∂(pInf N)) :=
      integral_add hint_Ru hint_Rs
    have hm := integral_mono hint1 hint2 hpw
    rw [integral_add hint_l (integrable_const _), integral_div, h_int_sum,
      integral_const, probReal_univ, one_smul] at hm
    dsimp only [Ru, Rs] at hm
    have hCs' :
        (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N)) < ε * δ / 16 := by
      simpa only [FN, hupd_self] using hCs
    have hFs' : |FN s - Φ s| < ε * δ / 16 := by simpa only [FN, hupd_self] using hFs
    have hsum_d : ((∫ ω, |pSpinRandomFreeEnergy (Function.update β (k + 2) u) (gInf N) h ω -
          FN u| ∂(pInf N)) +
        (∫ ω, |pSpinRandomFreeEnergy β (gInf N) h ω - FN s| ∂(pInf N))) / δ <
        ε / 8 := by rw [div_lt_iff₀ hδ]; linarith
    have hFu_d : |FN u - Φ u| / δ < ε / 16 := by rw [div_lt_iff₀ hδ]; linarith
    have hFs_d : |FN s - Φ s| / δ < ε / 16 := by rw [div_lt_iff₀ hδ]; linarith
    linarith
  have hAp_le : ∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
      pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| ∂(pInf N) < 3 * ε / 8 := by
    simpa only [sub_eq_add_neg] using hdiff_int (s + δ) (-L) hfp hFp hCp (by
      simpa only [sub_eq_add_neg] using h_pos_d)
  have hAm_le : ∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
      pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L| ∂(pInf N) < 3 * ε / 8 :=
    hdiff_int (s - δ) L hfm hFm hCm h_neg_d
  have hRHS_eq : ∫ ω, RHS ω ∂(pInf N) =
      Real.log 2 / ((N : ℝ) * δ) +
        ((∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| ∂(pInf N)) +
          (∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L| ∂(pInf N))) := by
    have h1 : Integrable (fun ω ↦ |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ))
        (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L|) (pInf N) :=
      (((hfp.sub hfs).div_const δ).sub (integrable_const L)).abs
    have h2 : Integrable (fun ω ↦ |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ))
        (gInf N) h ω - pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|) (pInf N) :=
      (((hfm.sub hfs).div_const δ).add (integrable_const L)).abs
    have h12 : Integrable (fun ω ↦
        |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
          |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|) (pInf N) := h1.add h2
    have hrhs_add : (∫ ω, RHS ω ∂(pInf N)) =
        (∫ _ : PSpinCouplingIndex N → ℝ, Real.log 2 / ((N : ℝ) * δ) ∂(pInf N)) +
          ∫ ω, (|(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
              pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
            |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
              pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|) ∂(pInf N) :=
      integral_add (integrable_const _) h12
    have h12_eq : (∫ ω, (|(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| +
          |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L|) ∂(pInf N)) =
        (∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s + δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ - L| ∂(pInf N)) +
          (∫ ω, |(pSpinRandomFreeEnergy (Function.update β (k + 2) (s - δ)) (gInf N) h ω -
            pSpinRandomFreeEnergy β (gInf N) h ω) / δ + L| ∂(pInf N)) :=
      integral_add h1 h2
    rw [hrhs_add, h12_eq, integral_const, probReal_univ, one_smul]
  have hnonneg : 0 ≤ ∫ ω, ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
      |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L| ∂(pInf N) :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end GibbsFieldConcentration

section GGMonomialsAndMoments

private lemma pSpinGibbsWeight_prod_marginal_eq {N : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (ω : PSpinCouplingIndex N → ℝ) {n : ℕ} (hn : 1 ≤ n) (g : (Fin N → Bool) → ℝ) :
    ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * g (σs ⟨0, hn⟩) =
      ∑ σ₀ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ₀ * g σ₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let e : (Fin N → Bool) × (Fin m → Fin N → Bool) ≃ (Fin (m + 1) → Fin N → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, Fin.tail f)
      left_inv := fun p ↦ by rcases p with ⟨σ₀, τ⟩; simp [Fin.cons_zero, Fin.tail_cons]
      right_inv := fun f ↦ Fin.cons_self_tail f }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
  have hterm (τ : Fin m → Fin N → Bool) :
      (∏ i : Fin (m + 1), pSpinGibbsWeight β (gInf N) h ω (e (σ₀, τ) i)) *
          g (e (σ₀, τ) ⟨0, hn⟩) =
        pSpinGibbsWeight β (gInf N) h ω σ₀ * g σ₀ *
          ∏ j : Fin m, pSpinGibbsWeight β (gInf N) h ω (τ j) := by
    dsimp only [e]
    rw [Fin.prod_univ_succ]
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0]
    simp only [Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum fun (_ : Fin m) (σ : Fin N → Bool) ↦
    pSpinGibbsWeight β (gInf N) h ω σ, sum_pSpinGibbsWeight, Finset.prod_const_one, mul_one]

private lemma tendsto_ibp_monomial_limit {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (k : ℕ) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h)
    {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) :
    let μ (N : ℕ) := pSpinOverlapLaw (pInf N) β (gInf N) h
    let f_k : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ (x : ℝ) ^ (k + 2)
    let L : ℝ := β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
      ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
    Tendsto (fun N ↦
        β (k + 2) * ((∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) +
          (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, ℓ)) ∂(μ N : Measure OverlapArray)) -
          (n : ℝ) * ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, n)) ∂(μ N : Measure OverlapArray)) -
        L * ∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray))
      atTop (𝓝 0) := by
  intro μ f_k L
  let ΨQ : OverlapArray → ℝ := fun Q ↦ Ψ (overlapPrincipal n Q)
  have hΨQ_cont : Continuous ΨQ :=
    Ψ.continuous.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ Ψ.continuous.continuousOn
  have hM' : ∀ A, |Ψ A| ≤ M := fun A ↦ by
    simpa only [Real.norm_eq_abs] using hM A (Set.mem_univ A)
  have hconc := tendsto_gibbs_abs_pSpinFieldK_sub hβ hpos k h hζ₀
  refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    (by simpa using hconc.const_mul M)
  let ψ (σs : Fin n → Fin N → Bool) : ℝ :=
    Ψ (fun idx ↦ ⟨pSpinOverlap (σs idx.1) (σs idx.2),
      ⟨(abs_le.mp (abs_pSpinOverlap_le_one _ _)).1,
       (abs_le.mp (abs_pSpinOverlap_le_one _ _)).2⟩⟩)
  have hibp := ibp_full hN hβ h k hn ψ
  have h_id0 :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) =
        ∫ ω, ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs ∂(pInf N) :=
    integral_pSpinOverlapLaw_fin hβ h n ψ ΨQ hΨQ_cont fun σs ↦ by
      dsimp only [ΨQ, ψ]; congr 1; ext ⟨i, j⟩
      simp [overlapPrincipal_apply, pSpinOverlapArray_coe_apply]
  have h_id_ℓ (ℓ : Fin n) :
      (∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray)) =
        ∫ ω, ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
            (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2) ∂(pInf N) := by
    refine (integral_pSpinOverlapLaw_fin hβ h n
      (fun σs ↦ ψ σs * (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2))
      (fun Q ↦ Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))))
      (hΨQ_cont.mul ((continuous_subtype_val.pow (k + 2)).comp (continuous_apply (0, (ℓ : ℕ)))))
      fun σs ↦ ?_).trans ?_
    · dsimp only [ψ, f_k]
      rw [pSpinOverlapArray_coe_apply]
      congr 1; congr 1; ext ⟨i, j⟩
      simp [overlapPrincipal_apply, pSpinOverlapArray_coe_apply]
    · exact integral_congr_ae (.of_forall fun ω ↦ Finset.sum_congr rfl fun σs _ ↦ by ring)
  have h_id_n :
      (∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, n)) ∂(μ N : Measure OverlapArray)) =
        ∫ ω, ∑ τ : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
            ∑ σ' : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ' *
              (pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2) ∂(pInf N) := by
    let e_snoc : (Fin n → Fin N → Bool) × (Fin N → Bool) ≃ (Fin (n + 1) → Fin N → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last n))
        left_inv := fun p ↦ by rcases p with ⟨τ, σ'⟩; simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun f ↦ Fin.snoc_init_self f }
    have hi := integral_pSpinOverlapLaw_fin hβ h (n + 1)
      (fun σs : Fin (n + 1) → Fin N → Bool ↦
        ψ (fun i ↦ σs i.castSucc) * (pSpinOverlap (σs 0) (σs (Fin.last n))) ^ (k + 2))
      (fun Q ↦ Ψ (overlapPrincipal n Q) * f_k (Q (0, n)))
      (hΨQ_cont.mul ((continuous_subtype_val.pow (k + 2)).comp (continuous_apply (0, n))))
      fun σs ↦ by
        dsimp only [ψ, f_k]
        rw [pSpinOverlapArray_coe_apply]
        simp only [Fin.val_castSucc, Fin.val_last]
        congr 1; congr 1; ext ⟨i, j⟩
        simp [overlapPrincipal_apply, pSpinOverlapArray_coe_apply]
    rw [hi]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Equiv.sum_comp e_snoc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    simp only [e_snoc, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    have h0 : Fin.snoc (α := fun _ ↦ Fin N → Bool) τ σ' 0 = τ ⟨0, hn⟩ := by
      have hz : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hz, Fin.snoc_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, h0]
    ring
  have hdiag :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) =
        ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (⟨0, hn⟩ : Fin n)))
          ∂(μ N : Measure OverlapArray) := by
    rw [h_id0, h_id_ℓ ⟨0, hn⟩]
    refine integral_congr_ae (.of_forall fun ω ↦ Finset.sum_congr rfl fun σs _ ↦ ?_)
    rw [pSpinOverlap_self hN, one_pow, mul_one]
  have hIco :
      (∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, ℓ)) ∂(μ N : Measure OverlapArray)) =
        ∑ ℓ : Fin n, if (ℓ : ℕ) = 0 then 0 else
          ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray) := by
    let g (m : ℕ) : ℝ :=
      ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, m)) ∂(μ N : Measure OverlapArray)
    change ∑ ℓ ∈ Finset.Ico 1 n, g ℓ = ∑ ℓ : Fin n, if (ℓ : ℕ) = 0 then 0 else g (ℓ : ℕ)
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m = 0 then 0 else g m) n]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
    have hsplit : ∑ ℓ ∈ Finset.range n, (if ℓ = 0 then 0 else g ℓ) =
        ∑ ℓ ∈ Finset.Ico 1 n, g ℓ := by
      rw [hrange, Finset.sum_insert h0mem]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne0 : ℓ ≠ 0 := by have := (Finset.mem_Ico.mp hℓ).1; omega
      simp only [hne0, ↓reduceIte]
    rw [hsplit]
  have hRHS_eq :
      β (k + 2) * ((∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) +
        (∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, ℓ)) ∂(μ N : Measure OverlapArray)) -
        (n : ℝ) * ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, n)) ∂(μ N : Measure OverlapArray)) =
        (∫ ω, (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
            pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs ∂(pInf N)) := by
    rw [hibp]
    congr 1
    rw [hdiag, hIco]
    have hsum_all :
        (∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (⟨0, hn⟩ : Fin n)))
            ∂(μ N : Measure OverlapArray)) +
          (∑ ℓ : Fin n, if (ℓ : ℕ) = 0 then 0 else
            ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray)) =
          ∑ ℓ : Fin n,
            ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray) := by
      have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ (fun ℓ : Fin n ↦
          if (ℓ : ℕ) = 0 then 0 else
            ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray)) h0,
        ← Finset.add_sum_erase Finset.univ (fun ℓ : Fin n ↦
          ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, (ℓ : ℕ))) ∂(μ N : Measure OverlapArray)) h0]
      simp only [↓reduceIte, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne : (ℓ : ℕ) ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hℓ).1 (Fin.ext hv)
      simp only [hne, ↓reduceIte]
    rw [hsum_all]
    simp_rw [h_id_ℓ]
    rw [h_id_n]
    have hint_τ (ℓ : Fin n) : Integrable (fun ω ↦ ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
          (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2)) (pInf N) := by
      have haeW (σ : Fin N → Bool) :
          AEStronglyMeasurable (fun ω ↦ pSpinGibbsWeight β (gInf N) h ω σ) (pInf N) :=
        ((Real.measurable_exp.comp_aemeasurable
          ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)).div
          (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
            Real.measurable_exp.comp_aemeasurable
              ((aemeasurable_pSpinHamiltonian_inf hβ τ).add_const _))).aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun ω ↦ ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
            (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2)) (pInf N) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun σs _ ↦
          ((aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
            haeW (σs i)).mul aestronglyMeasurable_const).mul aestronglyMeasurable_const
      exact Integrable.of_bound hm (∑ σs : Fin n → Fin N → Bool, |ψ σs|) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σs _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
          pSpinGibbsWeight_nonneg _ _ _ _ _)]
        have hp1 : ∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
            simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
              (f := fun τ ↦ pSpinGibbsWeight β (gInf N) h ω τ)
              (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
        have ho1 : |(pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_pSpinOverlap_le_one _ _)
        calc (∏ i, _) * |ψ σs| * |(pSpinOverlap _ _) ^ (k + 2)| ≤ 1 * |ψ σs| * 1 :=
              mul_le_mul (mul_le_mul hp1 le_rfl (abs_nonneg _) zero_le_one) ho1
                (abs_nonneg _) (by positivity)
          _ = |ψ σs| := by ring)
    have hint_all : Integrable (fun ω ↦ ∑ τ : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
          ∑ i : Fin n, (pSpinOverlap (τ ⟨0, hn⟩) (τ i)) ^ (k + 2)) (pInf N) := by
      have heq : (fun ω ↦ ∑ τ : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
            ∑ i : Fin n, (pSpinOverlap (τ ⟨0, hn⟩) (τ i)) ^ (k + 2)) =
          fun ω ↦ ∑ ℓ : Fin n, ∑ τ : Fin n → Fin N → Bool,
            (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
              (pSpinOverlap (τ ⟨0, hn⟩) (τ ℓ)) ^ (k + 2) := by
        ext ω; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ ↦ Finset.mul_sum _ _ _
      rw [heq]; exact integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_τ ℓ
    have hint_n : Integrable (fun ω ↦ ∑ τ : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
          ∑ σ' : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ' *
            (pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2)) (pInf N) := by
      have haeW (σ : Fin N → Bool) :
          AEStronglyMeasurable (fun ω ↦ pSpinGibbsWeight β (gInf N) h ω σ) (pInf N) :=
        ((Real.measurable_exp.comp_aemeasurable
          ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)).div
          (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
            Real.measurable_exp.comp_aemeasurable
              ((aemeasurable_pSpinHamiltonian_inf hβ τ).add_const _))).aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun ω ↦ ∑ τ : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i)) * ψ τ *
            ∑ σ' : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ' *
              (pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2)) (pInf N) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun τ _ ↦
          ((aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
            haeW (τ i)).mul aestronglyMeasurable_const).mul
            (Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ' _ ↦
              (haeW σ').mul aestronglyMeasurable_const)
      exact Integrable.of_bound hm (∑ τ : Fin n → Fin N → Bool, |ψ τ|) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
          pSpinGibbsWeight_nonneg _ _ _ _ _)]
        have hp1 : ∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (τ i) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
            simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
              (f := fun σ' ↦ pSpinGibbsWeight β (gInf N) h ω σ')
              (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (τ i))
        have hs2_le (σ' : Fin N → Bool) :
            |pSpinGibbsWeight β (gInf N) h ω σ' *
              (pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2)| ≤
              pSpinGibbsWeight β (gInf N) h ω σ' := by
          rw [abs_mul, abs_of_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _)]
          have ho1 : |(pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2)| ≤ 1 := by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_pSpinOverlap_le_one _ _)
          exact mul_le_of_le_one_right (pSpinGibbsWeight_nonneg _ _ _ _ _) ho1
        have hs2 : |∑ σ', pSpinGibbsWeight β (gInf N) h ω σ' *
            (pSpinOverlap (τ ⟨0, hn⟩) σ') ^ (k + 2)| ≤ 1 :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun σ' _ ↦ hs2_le σ').trans_eq
              (sum_pSpinGibbsWeight _ _ _ _))
        calc (∏ i, _) * |ψ τ| * |∑ σ', _| ≤ 1 * |ψ τ| * 1 :=
              mul_le_mul (mul_le_mul hp1 le_rfl (abs_nonneg _) zero_le_one) hs2
                (abs_nonneg _) (by positivity)
          _ = |ψ τ| := by ring)
    have hsum_int : ∀ s : Finset (Fin n),
        (∑ ℓ ∈ s, ∫ ω, ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
            (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2) ∂(pInf N)) =
        ∫ ω, ∑ ℓ ∈ s, ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
            (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2) ∂(pInf N) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih,
          ← integral_add (hint_τ a) (integrable_finsetSum s fun ℓ _ ↦ hint_τ ℓ)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
    have hint_all' : Integrable (fun ω ↦ ∑ ℓ : Fin n, ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs *
          (pSpinOverlap (σs ⟨0, hn⟩) (σs ℓ)) ^ (k + 2)) (pInf N) :=
      integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_τ ℓ
    rw [hsum_int Finset.univ, ← integral_const_mul, ← integral_sub hint_all' (hint_n.const_mul n)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [mul_sub]
    congr 1
    · rw [Finset.mul_sum]
    · ring
  rw [hRHS_eq, h_id0, ← integral_const_mul]
  have haeW (σ : Fin N → Bool) :
      AEStronglyMeasurable (fun ω ↦ pSpinGibbsWeight β (gInf N) h ω σ) (pInf N) :=
    ((Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_pSpinHamiltonian_inf hβ σ).add_const _)).div
      (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp_aemeasurable
          ((aemeasurable_pSpinHamiltonian_inf hβ τ).add_const _))).aestronglyMeasurable
  have hint_L : Integrable (fun ω ↦ (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
        pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs) (pInf N) := by
    have hm : AEStronglyMeasurable (fun ω ↦ (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs) (pInf N) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun σs _ ↦
        ((aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
          haeW (σs i)).mul (measurable_pSpinFieldK N k (σs ⟨0, hn⟩)).aestronglyMeasurable).mul
          aestronglyMeasurable_const).const_mul _
    refine ((integrable_sum_abs_pSpinFieldK N k).const_mul
      ((1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool, |ψ σs|)).mono' hm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    have hsum_le : ∑ σs : Fin n → Fin N → Bool,
        |(∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs| ≤
        ∑ σs : Fin n → Fin N → Bool, |ψ σs| * ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω| := by
      refine Finset.sum_le_sum fun σs _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
        pSpinGibbsWeight_nonneg _ _ _ _ _)]
      have hp1 : ∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
          simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
            (f := fun τ ↦ pSpinGibbsWeight β (gInf N) h ω τ)
            (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
      have hfs : |pSpinFieldK N k (σs ⟨0, hn⟩) ω| ≤
          ∑ σ : Fin N → Bool, |pSpinFieldK N k σ ω| :=
        Finset.single_le_sum (f := fun σ ↦ |pSpinFieldK N k σ ω|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (σs ⟨0, hn⟩))
      calc (∏ i, _) * |pSpinFieldK N k (σs ⟨0, hn⟩) ω| * |ψ σs|
          ≤ 1 * (∑ σ, |pSpinFieldK N k σ ω|) * |ψ σs| :=
            mul_le_mul (mul_le_mul hp1 hfs (abs_nonneg _) zero_le_one) le_rfl (abs_nonneg _)
              (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        _ = |ψ σs| * ∑ σ, |pSpinFieldK N k σ ω| := by ring
    calc (1 / (N : ℝ)) * |∑ σs, _|
        ≤ (1 / (N : ℝ)) * ∑ σs, |ψ σs| * ∑ σ, |pSpinFieldK N k σ ω| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le)
            (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      _ = (1 / (N : ℝ)) * (∑ σs, |ψ σs|) * ∑ σ, |pSpinFieldK N k σ ω| := by
          rw [← Finset.sum_mul, mul_assoc]
  have hint_R : Integrable (fun ω ↦ L * ∑ σs : Fin n → Fin N → Bool,
      (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs) (pInf N) := by
    have hm : AEStronglyMeasurable (fun ω ↦ L * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs) (pInf N) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun σs _ ↦
        (aestronglyMeasurable_finset_prod_real Finset.univ fun i _ ↦
          haeW (σs i)).mul aestronglyMeasurable_const).const_mul _
    refine Integrable.of_bound hm (|L| * ∑ σs : Fin n → Fin N → Bool, |ψ σs|)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun σs _ ↦ ?_)) (abs_nonneg _)).trans_eq (by rw [Finset.mul_sum])
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _)]
    have hp1 : ∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) fun i _ ↦ by
        simpa only [sum_pSpinGibbsWeight] using Finset.single_le_sum
          (f := fun τ ↦ pSpinGibbsWeight β (gInf N) h ω τ)
          (fun _ _ ↦ pSpinGibbsWeight_nonneg _ _ _ _ _) (Finset.mem_univ (σs i))
    exact mul_le_of_le_one_left (abs_nonneg _) hp1
  rw [← integral_sub hint_L hint_R, Real.norm_eq_abs]
  have hnorm_le := norm_integral_le_integral_norm (μ := pInf N)
    (fun ω : PSpinCouplingIndex N → ℝ ↦
      (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs -
      L * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs)
  simp only [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans ?_
  have hint_bd : Integrable (fun ω ↦ M * ∑ σ : Fin N → Bool,
      pSpinGibbsWeight β (gInf N) h ω σ * |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|) (pInf N) := by
    have hae : AEStronglyMeasurable (fun ω ↦ M * ∑ σ : Fin N → Bool,
        pSpinGibbsWeight β (gInf N) h ω σ * |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|)
        (pInf N) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ ↦
        (haeW σ).mul ((continuous_abs.measurable.comp
          (((measurable_pSpinFieldK N k σ).const_mul (1 / (N : ℝ))).sub
            measurable_const)).aemeasurable.aestronglyMeasurable)).const_mul
        _
    refine (((integrable_sum_abs_pSpinFieldK N k).const_mul (1 / (N : ℝ)) |>.add
      (integrable_const |L|)).const_mul M).mono' hae (.of_forall fun ω ↦ ?_)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' (fun _ ↦ ⟨0, by norm_num⟩))
    have hnn : 0 ≤ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
        |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L| :=
      Finset.sum_nonneg fun σ _ ↦ mul_nonneg (pSpinGibbsWeight_nonneg _ _ _ _ _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    calc ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
          |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|
        ≤ ∑ σ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ *
            ((1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| + |L|) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
            (pSpinGibbsWeight_nonneg _ _ _ _ _)
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
          have hs_le : (1 / (N : ℝ)) * |pSpinFieldK N k σ ω| ≤
              (1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun τ ↦ |pSpinFieldK N k τ ω|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ))
              (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
          linarith
      _ = (1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |pSpinFieldK N k τ ω| + |L| := by
          rw [← Finset.sum_mul, sum_pSpinGibbsWeight, one_mul]
  have hint_bd' : Integrable (fun ω ↦ M * ∑ σ : Fin N → Bool,
      pSpinGibbsWeight β (gInf N) h ω σ *
        |(N : ℝ)⁻¹ * pSpinFieldK N k σ ω -
          β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
            ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))|) (pInf N) := by
    simpa only [L, one_div] using hint_bd
  rw [← integral_const_mul]
  refine integral_mono (hint_L.sub hint_R).abs hint_bd' fun ω ↦ ?_
  dsimp only
  have hdiff : (1 / (N : ℝ)) * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          pSpinFieldK N k (σs ⟨0, hn⟩) ω * ψ σs -
      L * ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) * ψ σs =
      ∑ σs : Fin n → Fin N → Bool,
        (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
          ((1 / (N : ℝ)) * pSpinFieldK N k (σs ⟨0, hn⟩) ω - L) * ψ σs := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σs _ ↦ by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σs : Fin n → Fin N → Bool,
        |(∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
            ((1 / (N : ℝ)) * pSpinFieldK N k (σs ⟨0, hn⟩) ω - L) * ψ σs|
      ≤ ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
            |(1 / (N : ℝ)) * pSpinFieldK N k (σs ⟨0, hn⟩) ω - L| * M := by
        refine Finset.sum_le_sum fun σs _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
          pSpinGibbsWeight_nonneg _ _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (hM' _) (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
          pSpinGibbsWeight_nonneg _ _ _ _ _) (abs_nonneg _))
    _ = M * ∑ σs : Fin n → Fin N → Bool,
          (∏ i : Fin n, pSpinGibbsWeight β (gInf N) h ω (σs i)) *
            |(1 / (N : ℝ)) * pSpinFieldK N k (σs ⟨0, hn⟩) ω - L| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σs _ ↦ by ring
    _ = M * ∑ σ₀ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ₀ *
          |(1 / (N : ℝ)) * pSpinFieldK N k σ₀ ω - L| := by
        rw [pSpinGibbsWeight_prod_marginal_eq β h ω hn
          (fun σ ↦ |(1 / (N : ℝ)) * pSpinFieldK N k σ ω - L|)]
    _ = M * ∑ σ₀ : Fin N → Bool, pSpinGibbsWeight β (gInf N) h ω σ₀ *
          |(N : ℝ)⁻¹ * pSpinFieldK N k σ₀ ω -
            β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
              ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))| := by
        dsimp only [L]; simp only [one_div]

private lemma tendsto_integral_overlapCoord_pow {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1)
    {k : ℕ} (hk : β (k + 2) ≠ 0) (h : ℝ) {ζ₀ : ParisiMeasure}
    (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    Tendsto (fun N ↦ ∫ Q, (overlapCoord 0 1 Q) ^ (k + 2)
        ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray))
      atTop (𝓝 (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
        ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))) := by
  let Ψ1 : C(Fin 1 × Fin 1 → Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
  have hlim := tendsto_ibp_monomial_limit hβ hpos k h hζ₀ le_rfl Ψ1
  let L : ℝ := β (k + 2) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2)
    ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  have h_eq (N : ℕ) :
      β (k + 2) * ((∫ Q, Ψ1 (overlapPrincipal 1 Q)
            ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) +
          (∑ ℓ ∈ Finset.Ico 1 1, ∫ Q, Ψ1 (overlapPrincipal 1 Q) * ((Q (0, ℓ) : ℝ) ^ (k + 2))
            ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) -
          (1 : ℝ) * ∫ Q, Ψ1 (overlapPrincipal 1 Q) * ((Q (0, 1) : ℝ) ^ (k + 2))
            ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) -
        L * ∫ Q, Ψ1 (overlapPrincipal 1 Q)
          ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray) =
      (-β (k + 2)) * ((∫ Q, (overlapCoord 0 1 Q) ^ (k + 2)
          ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) -
        ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))) := by
    have hprob := isProbabilityMeasure_pSpinOverlapMeasure hβ (isStandardGaussianDisorder_gInf N) h
    have hμ1 : (∫ Q, Ψ1 (overlapPrincipal 1 Q)
        ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) = 1 := by
      dsimp only [Ψ1]; simp [integral_const, probReal_univ]
    simp only [Ψ1, ContinuousMap.coe_mk, one_mul, Finset.Ico_self, Finset.sum_empty,
      add_zero] at hμ1 ⊢
    rw [hμ1]
    dsimp only [L]
    simp only [overlapCoord_apply]
    ring
  have hlim' : Tendsto (fun N ↦ (-β (k + 2)) * ((∫ Q, (overlapCoord 0 1 Q) ^ (k + 2)
        ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) -
      ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))))
      atTop (𝓝 0) := by
    refine hlim.congr fun N ↦ ?_
    dsimp only
    simpa only [Nat.cast_one] using h_eq N
  have hzero : Tendsto (fun N ↦ (∫ Q, (overlapCoord 0 1 Q) ^ (k + 2)
        ∂(pSpinOverlapLaw (pInf N) β (gInf N) h : Measure OverlapArray)) -
      ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
      atTop (𝓝 0) := by
    simpa only [zero_div] using (hlim'.div_const (-β (k + 2))).congr (fun N ↦ by
      rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hk)])
  exact tendsto_sub_nhds_zero_iff.mp hzero

private lemma tendsto_ghirlandaGuerraDefect_monomial {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1)
    {k : ℕ} (hk : β (k + 2) ≠ 0) (h : ℝ) {ζ₀ : ParisiMeasure}
    (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h)
    {n : ℕ} (hn : 1 ≤ n) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun N ↦ ghirlandaGuerraDefect n (pSpinOverlapLaw (pInf N) β (gInf N) h) Ψ
        (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 2)))
      atTop (𝓝 0) := by
  let μ (N : ℕ) := pSpinOverlapLaw (pInf N) β (gInf N) h
  let f_k : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ (x : ℝ) ^ (k + 2)
  let m0 : ℝ := ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 2) ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
  let L : ℝ := β (k + 2) * (1 - m0)
  have hlim := tendsto_ibp_monomial_limit hβ hpos k h hζ₀ hn Ψ
  have hmom := tendsto_integral_overlapCoord_pow hβ hpos hk h hζ₀
  simp_rw [overlapCoord_apply] at hmom
  have hΨQ_cont : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    Ψ.continuous.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ Ψ.continuous.continuousOn
  have hM' (Q : OverlapArray) : |Ψ (overlapPrincipal n Q)| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (overlapPrincipal n Q) (Set.mem_univ _)
  have hΨ_bd (N : ℕ) : |∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)| ≤ M := by
    have hint : Integrable (fun Q ↦ Ψ (overlapPrincipal n Q)) (μ N : Measure OverlapArray) :=
      Integrable.of_bound hΨQ_cont.aestronglyMeasurable M (.of_forall fun Q ↦ by
        rw [Real.norm_eq_abs]; exact hM' Q)
    have hbd := norm_integral_le_integral_norm
      (μ := (μ N : Measure OverlapArray)) (fun Q ↦ Ψ (overlapPrincipal n Q))
    rw [Real.norm_eq_abs] at hbd
    refine hbd.trans ?_
    exact (integral_mono hint.norm (integrable_const M) fun Q ↦ by
      rw [Real.norm_eq_abs]; exact hM' Q).trans_eq (by simp [integral_const, probReal_univ])
  have hprod_0 : Tendsto (fun N ↦ (∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) *
      ((∫ Q, f_k (Q (0, 1)) ∂(μ N : Measure OverlapArray)) - m0)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ M * ‖(∫ Q, f_k (Q (0, 1)) ∂(μ N : Measure OverlapArray)) - m0‖)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N ↦ ‖(∫ Q, f_k (Q (0, 1)) ∂(μ N : Measure OverlapArray)) - m0‖)
          atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hmom)
      simpa using hsub.const_mul M
    refine squeeze_zero_norm (fun N ↦ ?_) h0
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hΨ_bd N) (norm_nonneg _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid (N : ℕ) :
      -(β (k + 2) * (n : ℝ)) * ghirlandaGuerraDefect n (μ N) Ψ f_k =
        (β (k + 2) * ((∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) +
          (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, ℓ)) ∂(μ N : Measure OverlapArray)) -
          (n : ℝ) * ∫ Q, Ψ (overlapPrincipal n Q) * f_k (Q (0, n)) ∂(μ N : Measure OverlapArray)) -
          L * ∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) +
        β (k + 2) * ((∫ Q, Ψ (overlapPrincipal n Q) ∂(μ N : Measure OverlapArray)) *
          ((∫ Q, f_k (Q (0, 1)) ∂(μ N : Measure OverlapArray)) - m0)) := by
    rw [ghirlandaGuerraDefect_def]
    dsimp only [L]
    field_simp [hn_ne]
    ring
  have htot := (hlim.add (hprod_0.const_mul (β (k + 2)))).congr (fun N ↦ (hid N).symm)
  simp only [mul_zero, add_zero] at htot
  have hdiv := htot.div_const (-(β (k + 2) * (n : ℝ)))
  have hne : -(β (k + 2) * (n : ℝ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hk hn_ne)
  simpa only [zero_div, mul_div_cancel_left₀ _ hne] using hdiv

end GGMonomialsAndMoments

section GenericConvergence

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (h : ∃ᶠ N in atTop, P N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j) := by
  rw [Filter.frequently_atTop] at h
  choose step hstep using h
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_⟩
  · exact Nat.lt_of_succ_le (hstep (φ j + 1)).1
  · cases j with
    | zero => exact (hstep 0).2
    | succ j => exact (hstep (φ j + 1)).2

/-- Proof under standard Lean axioms of Panchenko's generic mixed $p$-spin overlap convergence and
envelope differentiability theorem, returning the 6 defining properties of `IsRPCOverlapLaw`. -/
theorem panchenko_generic_overlap_convergence_aux.{u} {β : ℕ → ℝ}
    (hgen : IsGenericPSpinWeights β) (h : ℝ)
    {ζStar : ParisiMeasure} (hζStar : parisiFunctional β h ζStar = parisiVariationalInf β h) :
    ∃ νStar : ProbabilityMeasure OverlapArray,
      (IsReplicaOverlapLaw νStar ∧ (νStar : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
        HasUltrametricSupport νStar ∧ SatisfiesGhirlandaGuerra νStar ∧
        (∀ᵐ Q ∂(νStar : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
        (νStar : Measure OverlapArray).map (overlapCoord 0 1) =
          (ζStar : Measure (Set.Icc (0 : ℝ) 1)).map
            (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ∧
      (∀ (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ),
        (∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) →
        Tendsto (fun N : ℕ ↦ pSpinOverlapLaw (P N) β (g N) h) atTop (𝓝 νStar)) ∧
      ∀ p : ℕ, 2 ≤ p →
        HasDerivWithinAt
          (fun t : ℝ ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h)
          ((1 / 2 : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
            ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))))
          (Set.Ici 0) ((β p) ^ 2) := by
  have hβ : IsAdmissiblePSpinWeights β := hgen.1
  have hpos : 0 < pSpinCovSeries β 1 := hgen.pSpinCovSeries_one_pos
  obtain ⟨νStar, hrepStar, hunitStar, hultraStar, hggStar, hposStar, hmargStar⟩ :=
    exists_isRPCOverlap_props ζStar
  let μN (N : ℕ) : ProbabilityMeasure OverlapArray := pSpinOverlapLaw (pInf N) β (gInf N) h
  have hμ_lim : Tendsto μN atTop (𝓝 νStar) := by
    by_contra hnot
    rw [not_tendsto_iff_exists_frequently_notMem] at hnot
    obtain ⟨U, hU, hfreq⟩ := hnot
    obtain ⟨φ₀, hφ₀_mono, hφ₀_not⟩ :=
      exists_strictMono_of_frequently (hfreq.and_eventually (eventually_ge_atTop 1))
    obtain ⟨νLim, ψ, hψ_mono, hlim⟩ :=
      exists_subseq_tendsto_probabilityMeasure_overlapArray (fun j ↦ μN (φ₀ j))
    have hne_star : νLim ≠ νStar := by
      rintro rfl
      obtain ⟨j, hj⟩ := eventually_atTop.mp (hlim.eventually hU)
      exact (hφ₀_not (ψ j)).1 (hj j le_rfl)
    have hrepLim : IsReplicaOverlapLaw νLim :=
      isReplicaOverlapLaw_of_tendsto hlim fun j ↦
        isReplicaOverlapLaw_pSpinOverlapLaw hβ (isStandardGaussianDisorder_gInf _) h
    have hunitLim : (νLim : Measure OverlapArray) unitPsdOverlapCone = 1 :=
      unitPsdOverlapCone_measure_eq_one_of_tendsto hlim fun j ↦
        pSpinOverlapLaw_unitPsdOverlapCone_eq_one (hφ₀_not (ψ j)).2 hβ
          (isStandardGaussianDisorder_gInf _) h
    have hggLim : SatisfiesGhirlandaGuerra νLim := by
      rw [satisfiesGhirlandaGuerra_iff_continuous]
      intro n hn Ψ f
      have hsub_mono : StrictMono (φ₀ ∘ ψ) := hφ₀_mono.comp hψ_mono
      have hlim_zero : ∀ g ∈ Submodule.span ℝ (pSpinMonomialSet β),
          Tendsto (fun N ↦ ghirlandaGuerraDefect n (μN N) Ψ g) atTop (𝓝 0) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg_mem =>
          rw [pSpinMonomialSet_def] at hg_mem
          rcases hg_mem with rfl | ⟨k, hk_ne, rfl⟩
          · exact tendsto_const_nhds.congr fun N ↦
              (ghirlandaGuerraDefect_const (by omega : 1 ≤ n) (μN N) Ψ.continuous 1).symm
          · exact tendsto_ghirlandaGuerraDefect_monomial hβ hpos hk_ne h hζStar
              (by omega : 1 ≤ n) Ψ
        | zero =>
          exact tendsto_const_nhds.congr fun N ↦
            (ghirlandaGuerraDefect_const (by omega : 1 ≤ n) (μN N) Ψ.continuous 0).symm
        | add g₁ g₂ _ _ ih₁ ih₂ =>
          change Tendsto (fun N ↦ ghirlandaGuerraDefect n (μN N) Ψ fun x ↦ g₁ x + g₂ x)
            atTop (𝓝 0)
          simpa only [add_zero] using (ih₁.add ih₂).congr fun N ↦
            (ghirlandaGuerraDefect_add (μN N) Ψ.continuous g₁.continuous g₂.continuous).symm
        | smul c g _ ih =>
          change Tendsto (fun N ↦ ghirlandaGuerraDefect n (μN N) Ψ fun x ↦ c * g x)
            atTop (𝓝 0)
          simpa only [mul_zero] using (ih.const_mul c).congr fun N ↦
            (ghirlandaGuerraDefect_const_mul (μN N) Ψ c g).symm
      have hspan_zero : ∀ g ∈ Submodule.span ℝ (pSpinMonomialSet β),
          ghirlandaGuerraDefect n νLim Ψ g = 0 := by
        intro g hg
        have hlim_sub : Tendsto (fun j ↦ ghirlandaGuerraDefect n (μN (φ₀ (ψ j))) Ψ g)
            atTop (𝓝 (ghirlandaGuerraDefect n νLim Ψ g)) :=
          (continuous_ghirlandaGuerraDefect_measure Ψ g).tendsto νLim |>.comp hlim
        exact tendsto_nhds_unique hlim_sub ((hlim_zero g hg).comp hsub_mono.tendsto_atTop)
      obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
        Ψ.continuous.continuousOn
      have hM' (A : Fin n × Fin n → Set.Icc (-1 : ℝ) 1) : |Ψ A| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM A (Set.mem_univ A)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' (fun _ ↦ ⟨0, by norm_num⟩))
      rw [← abs_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      let δ : ℝ := ε / (3 * (M + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp
        (hgen.2.closure_eq ▸ Set.mem_univ f) δ hδ
      have hfg (x : Set.Icc (-1 : ℝ) 1) : |f x - g x| ≤ δ := by
        rw [dist_eq_norm] at hg_dist
        exact (ContinuousMap.norm_coe_le_norm (f - g) x).trans hg_dist.le
      have hdiff := ghirlandaGuerraDefect_abs_sub_le (by omega : 1 ≤ n) νLim Ψ.continuous hM'
        f.continuous g.continuous hfg
      rw [hspan_zero g hg_mem, sub_zero] at hdiff
      refine hdiff.trans ?_
      calc 3 * M * δ ≤ 3 * (M + 1) * δ := by gcongr; linarith
        _ = ε := by dsimp only [δ]; field_simp [(by positivity : 3 * (M + 1) ≠ 0)]
    have hposLim : ∀ᵐ Q ∂(νLim : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q :=
      ae_nonneg_overlapCoord_zero_one νLim hrepLim hggLim
    have hmargLim : (νLim : Measure OverlapArray).map (overlapCoord 0 1) =
        (ζStar : Measure (Set.Icc (0 : ℝ) 1)).map
          (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
      refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      rw [integral_map (measurable_overlapCoord 0 1).aemeasurable φ.continuous.aestronglyMeasurable,
        integral_map continuous_subtype_val.measurable.aemeasurable
          φ.continuous.aestronglyMeasurable]
      let φIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
        ⟨fun x ↦ φ (x : ℝ), φ.continuous.comp continuous_subtype_val⟩
      let toIcc (q : Set.Icc (0 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 :=
        ⟨(q : ℝ), by linarith [q.2.1], q.2.2⟩
      have hg_int (f' : C(Set.Icc (-1 : ℝ) 1, ℝ)) (μ' : ProbabilityMeasure OverlapArray) :
          Integrable (fun Q : OverlapArray ↦ f' (Q (0, 1))) (μ' : Measure OverlapArray) := by
        obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
          f'.continuous.continuousOn
        exact Integrable.of_bound
          (f'.continuous.comp (continuous_apply (0, 1))).aestronglyMeasurable
          C (.of_forall fun Q ↦ hC _ (Set.mem_univ _))
      have hζ_int (f' : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
          Integrable (fun q : Set.Icc (0 : ℝ) 1 ↦ f' (toIcc q))
            (ζStar : Measure (Set.Icc (0 : ℝ) 1)) := by
        obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
          f'.continuous.continuousOn
        exact Integrable.of_bound
          (f'.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)).aestronglyMeasurable
          C (.of_forall fun q ↦ hC _ (Set.mem_univ _))
      have h_lim_N_all : ∀ g ∈ Submodule.span ℝ (pSpinMonomialSet β),
          Tendsto (fun N ↦ ∫ Q, g (Q (0, 1)) ∂(μN N : Measure OverlapArray))
            atTop (𝓝 (∫ q : Set.Icc (0 : ℝ) 1, g (toIcc q)
              ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1)))) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg_mem =>
          rw [pSpinMonomialSet_def] at hg_mem
          rcases hg_mem with rfl | ⟨k, hk_ne, rfl⟩
          · simp [integral_const, probReal_univ]
          · simpa [overlapCoord_apply, toIcc] using
              tendsto_integral_overlapCoord_pow hβ hpos hk_ne h hζStar
        | zero => simp
        | add g₁ g₂ _ _ ih₁ ih₂ =>
          simpa only [ContinuousMap.coe_add, Pi.add_apply,
            integral_add (hg_int g₁ _) (hg_int g₂ _),
            integral_add (hζ_int g₁) (hζ_int g₂)] using ih₁.add ih₂
        | smul c g _ ih =>
          simpa only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
            integral_const_mul] using ih.const_mul c
      have h_eq_span (g : C(Set.Icc (-1 : ℝ) 1, ℝ))
          (hg : g ∈ Submodule.span ℝ (pSpinMonomialSet β)) :
          (∫ Q, g (Q (0, 1)) ∂(νLim : Measure OverlapArray)) =
            ∫ q : Set.Icc (0 : ℝ) 1, g (toIcc q)
              ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1)) := by
        have hint_lim (f' : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
            Tendsto (fun j ↦ ∫ Q, f' (Q (0, 1)) ∂(μN (φ₀ (ψ j)) : Measure OverlapArray))
              atTop (𝓝 (∫ Q, f' (Q (0, 1)) ∂(νLim : Measure OverlapArray))) := by
          obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
            f'.continuous.continuousOn
          let fb : BoundedContinuousFunction OverlapArray ℝ :=
            BoundedContinuousFunction.mkOfBound
              ⟨fun Q ↦ f' (Q (0, 1)), f'.continuous.comp (continuous_apply (0, 1))⟩
              (C + C) fun Q₁ Q₂ ↦ by
                rw [Real.dist_eq]
                exact (abs_sub _ _).trans (add_le_add (hC _ (Set.mem_univ _))
                  (hC _ (Set.mem_univ _)))
          exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fb
        exact tendsto_nhds_unique (hint_lim g)
          ((h_lim_N_all g hg).comp (hφ₀_mono.comp hψ_mono).tendsto_atTop)
      have h_eq_cont :
          (∫ Q, φIcc (Q (0, 1)) ∂(νLim : Measure OverlapArray)) =
            ∫ q : Set.Icc (0 : ℝ) 1, φIcc (toIcc q)
              ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1)) := by
        rw [← sub_eq_zero, ← abs_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
        rw [zero_add]
        obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp
          (hgen.2.closure_eq ▸ Set.mem_univ φIcc) (ε / 3) (by positivity)
        have hfg (x : Set.Icc (-1 : ℝ) 1) : |φIcc x - g x| ≤ ε / 3 := by
          rw [dist_eq_norm] at hg_dist
          exact (ContinuousMap.norm_coe_le_norm (φIcc - g) x).trans hg_dist.le
        have h1 : |(∫ Q, φIcc (Q (0, 1)) ∂(νLim : Measure OverlapArray)) -
            ∫ Q, g (Q (0, 1)) ∂(νLim : Measure OverlapArray)| ≤ ε / 3 := by
          rw [← integral_sub (hg_int φIcc _) (hg_int g _)]
          have hbd := norm_integral_le_integral_norm (μ := (νLim : Measure OverlapArray))
            ((fun Q : OverlapArray ↦ φIcc (Q (0, 1))) - fun Q : OverlapArray ↦ g (Q (0, 1)))
          simp only [Real.norm_eq_abs] at hbd
          refine hbd.trans ?_
          exact (integral_mono ((hg_int φIcc _).sub (hg_int g _)).norm (integrable_const (ε / 3))
            fun Q ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hfg _).trans_eq
            (by simp [integral_const, probReal_univ])
        have h2 : |(∫ q : Set.Icc (0 : ℝ) 1, g (toIcc q)
              ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))) -
            ∫ q : Set.Icc (0 : ℝ) 1, φIcc (toIcc q)
              ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))| ≤ ε / 3 := by
          rw [← integral_sub (hζ_int g) (hζ_int φIcc)]
          have hbd := norm_integral_le_integral_norm
            (μ := (ζStar : Measure (Set.Icc (0 : ℝ) 1)))
            ((fun q : Set.Icc (0 : ℝ) 1 ↦ g (toIcc q)) -
              fun q : Set.Icc (0 : ℝ) 1 ↦ φIcc (toIcc q))
          simp only [Real.norm_eq_abs] at hbd
          refine hbd.trans ?_
          exact (integral_mono ((hζ_int g).sub (hζ_int φIcc)).norm (integrable_const (ε / 3))
            fun q ↦ by
              dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]; exact hfg _).trans_eq
            (by simp [integral_const, probReal_univ])
        calc |(∫ Q, φIcc (Q (0, 1)) ∂(νLim : Measure OverlapArray)) -
              ∫ q, φIcc (toIcc q) ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))|
            = |((∫ Q, φIcc (Q (0, 1)) ∂(νLim : Measure OverlapArray)) -
                ∫ Q, g (Q (0, 1)) ∂(νLim : Measure OverlapArray)) +
                ((∫ q, g (toIcc q) ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))) -
                ∫ q, φIcc (toIcc q) ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1)))| := by
              rw [h_eq_span g hg_mem]; ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
          _ ≤ ε := by linarith
      simpa only [φIcc, toIcc, ContinuousMap.coe_mk, overlapCoord_apply] using h_eq_cont
    exact hne_star (eq_of_isRPCOverlap_props hrepLim hunitLim hggLim hposLim hmargLim
      hrepStar hunitStar hggStar hposStar hmargStar)
  refine ⟨νStar, ⟨hrepStar, hunitStar, hultraStar, hggStar, hposStar, hmargStar⟩, ?_, ?_⟩
  · intro Ω _ P g hg
    refine hμ_lim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    exact (pSpinOverlapLaw_eq_infinitePi.{u} hβ (hg N hN) h).symm
  · intro p hp
    exact hasDerivWithinAt_parisiVariationalInf_update_sq hβ hpos hp h hζStar

end GenericConvergence

end ProbabilityTheory
