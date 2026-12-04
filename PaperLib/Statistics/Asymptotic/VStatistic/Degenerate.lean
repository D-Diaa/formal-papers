module

public import PaperLib.Statistics.Asymptotic.VStatistic.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Copula.Measure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Independence.InfinitePi

/-!
# Degenerate Hilbert-Kernel $V$-Statistic CLT and Sharpness Witnesses

This module proves the degenerate $n$-scaled $V$-statistic central limit theorem for centered
Hilbert-space feature maps (`tendstoInDistribution_mul_empiricalVStat_degenerate`) via finite
spectral projection multivariate CLTs, uniform $L^1$ Parseval tail bounds, and Lévy
characteristic-function convergence, followed by non-vacuity and sharpness witnesses on $[0, 1]$
under `unitUniformMeasure`.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_mul_empiricalVStat_degenerate`.
- `ProbabilityTheory.exists_empiricalVStat_nondegenerate_witness`,
  `ProbabilityTheory.exists_empiricalVStat_degenerate_witness`,
  `ProbabilityTheory.exists_empiricalVStat_uniformSLLN_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory

section DegenerateCLT

section SpectralAndDegenerateCLT

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendstoInDistribution_pi_sum_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure α} [IsProbabilityMeasure μ] {V : α → EuclideanSpace ℝ ι}
    (hV : MemLp V 2 μ) (hmean : ∫ a, V a ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
  let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmk (k : ℕ) := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k
  have hmap_k (k : ℕ) : Pinf.map (fun ω : ℕ → α ↦ V (ω k)) = μ.map V := by
    change Pinf.map (V ∘ Function.eval k) = μ.map V
    rw [← AEMeasurable.map_map_of_aemeasurable ((hmk k).map_eq.symm ▸ hV.aemeasurable)
      (hmk k).measurable.aemeasurable, (hmk k).map_eq]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → α) ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ Pinf)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
    have hm0 : ∫ ω : ℕ → α, V (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = 0 := by
      have h_aem := (hmk 0).map_eq.symm ▸ hV.aestronglyMeasurable
      change ∫ ω : ℕ → α, V (Function.eval 0 ω) ∂Pinf = 0
      rw [← integral_map (hmk 0).measurable.aemeasurable h_aem, (hmk 0).map_eq, hmean]
    have hident (k : ℕ) : IdentDistrib (fun ω : ℕ → α ↦ V (ω k)) (fun ω : ℕ → α ↦ V (ω 0))
        Pinf Pinf :=
      ⟨hV.aemeasurable.comp_quasiMeasurePreserving (hmk k).quasiMeasurePreserving,
        hV.aemeasurable.comp_quasiMeasurePreserving (hmk 0).quasiMeasurePreserving,
        (hmap_k k).trans (hmap_k 0).symm⟩
    have hV0 : MemLp (fun ω : ℕ → α ↦ V (ω 0)) 2 Pinf := hV.comp_measurePreserving (hmk 0)
    simpa only [Function.comp_apply, Function.eval, hm0, smul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
        (P' := multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) (Z := id)
        ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ hV.aemeasurable.mk V) fun _ ↦
          hV.aemeasurable.measurable_mk).congr fun k ↦
            (hmk k).quasiMeasurePreserving.ae_eq_comp hV.aemeasurable.ae_eq_mk.symm)
        hident hV0 (hmap_k 0 ▸ HasLaw.id)
  have hae (n : ℕ) : AEMeasurable
      (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hV.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving)
  refine ⟨hae, hclt_inf.aemeasurable_limit, ?_⟩
  have hlaw (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)) =
        Pinf.map (fun ω : ℕ → α ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k)) := by
    have hmp := measurePreserving_takeFin_infinitePi μ n
    rw [← hmp.map_eq, AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hae n)
      hmp.measurable.aemeasurable]
    congr 1; funext ω; exact congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ V (ω k)) n)
  have hpm (n : ℕ) :
      (⟨(Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) =
      ⟨Pinf.map (fun ω : ℕ → α ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k)), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw n)
  simpa only [hpm] using hclt_inf.tendsto

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  rw [show Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel],
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := a - b
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im]
    have h2 := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    ring_nf at h2 hsc ⊢; nlinarith [Real.sin_sq_add_cos_sq u]
  have h1 : |Real.sin (u / 2)| ^ 2 ≤ |u / 2| ^ 2 :=
    sq_le_sq.2 (by simpa using Real.abs_sin_le_abs)
  have h2 : 4 * |u / 2| ^ 2 = |u| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← sq_abs (Real.sin (u / 2))] at hsq
  nlinarith [norm_nonneg (Complex.exp ((u : ℂ) * Complex.I) - 1), abs_nonneg u]

private lemma norm_charFun_map_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hdiff : Integrable (fun ω ↦ |f ω - g ω|) P) (t : ℝ) :
    ‖charFun (P.map f) t - charFun (P.map g) t‖ ≤ |t| * ∫ ω, |f ω - g ω| ∂P := by
  have hi (h : Ω → ℝ) (hh : AEMeasurable h P) :
      Integrable (fun ω ↦ Complex.exp (((t * h ω : ℝ) : ℂ) * Complex.I)) P :=
    Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).measurable.comp_aemeasurable
      hh).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply_real, charFun_apply_real, integral_map hf (by fun_prop),
    integral_map hg (by fun_prop)]
  have h_eq (h : Ω → ℝ) :
      (fun ω ↦ Complex.exp ((t : ℂ) * (h ω : ℂ) * Complex.I)) =
        fun ω ↦ Complex.exp (((t * h ω : ℝ) : ℂ) * Complex.I) := by
    ext ω; push_cast; rfl
  rw [h_eq f, h_eq g, ← integral_sub (hi f hf) (hi g hg)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((hi f hf).sub (hi g hg)).norm
    (hdiff.const_mul |t|) fun ω ↦ ?_).trans_eq (integral_const_mul |t| _))
  change ‖Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I) -
    Complex.exp (((t * g ω : ℝ) : ℂ) * Complex.I)‖ ≤ |t| * |f ω - g ω|
  simpa only [← mul_sub, abs_mul] using norm_cexp_ofReal_mul_I_sub_le (t * f ω) (t * g ω)

private lemma integral_comp_measurePreserving {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {ν : Measure β} {f : Ω → β} (hf : MeasurePreserving f P ν)
    {g : β → ℝ} (hg : Integrable g ν) : ∫ ω, g (f ω) ∂P = ∫ y, g y ∂ν := by
  have hae : AEStronglyMeasurable g (P.map f) := hf.map_eq.symm ▸ hg.aestronglyMeasurable
  exact (integral_map hf.measurable.aemeasurable hae).symm.trans (by rw [hf.map_eq])

private lemma integral_sqrt_inv_sum_inner_sq_pi {μ : Measure α} [IsProbabilityMeasure μ]
    {Φ : α → H} (hΦ : MemLp Φ 2 μ) (hmean : ∫ a, Φ a ∂μ = 0) (v : H) {n : ℕ} (hn1 : 1 ≤ n) :
    Integrable (fun x : Fin n → α ↦ ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪v, Φ (x i)⟫_ℝ) ^ 2)
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x : Fin n → α, ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪v, Φ (x i)⟫_ℝ) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) = ⟪covOp μ Φ v, v⟫_ℝ := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_sq_term (x : Fin n → α) :
      ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪v, Φ (x i)⟫_ℝ) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have h_lp := (innerSL ℝ v).comp_memLp' hΦ
  have hpair_int (i k : Fin n) :
      Integrable (fun x : Fin n → α ↦ ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ) Pn := by
    by_cases hik : i = k
    · subst hik; have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have hi2 : Integrable (fun a ↦ ⟪v, Φ a⟫_ℝ * ⟪v, Φ a⟫_ℝ) μ := by
        simpa [sq] using h_lp.integrable_norm_pow two_ne_zero
      exact (hmp.map_eq.symm ▸ hi2).comp_measurable hmp.measurable
    · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hik
      have hp_int : Integrable (fun p : α × α ↦ ⟪v, Φ p.1⟫_ℝ * ⟪v, Φ p.2⟫_ℝ) (μ.prod μ) :=
        (h_lp.integrable one_le_two).mul_prod (h_lp.integrable one_le_two)
      exact (hmp.map_eq.symm ▸ hp_int).comp_measurable hmp.measurable
  refine ⟨?_, ?_⟩
  · simp_rw [h_sq_term]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpair_int i k).const_mul _
  simp_rw [h_sq_term]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hpair_int i k]
  have h_off (i k : Fin n) (hik : i ≠ k) :
      ∫ x : Fin n → α, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ ∂Pn = 0 := by
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hik
    have hp_int : Integrable (fun p : α × α ↦ ⟪v, Φ p.1⟫_ℝ * ⟪v, Φ p.2⟫_ℝ) (μ.prod μ) :=
      (h_lp.integrable one_le_two).mul_prod (h_lp.integrable one_le_two)
    rw [integral_comp_measurePreserving hmp hp_int,
      integral_prod_mul (f := fun a ↦ ⟪v, Φ a⟫_ℝ) (g := fun a ↦ ⟪v, Φ a⟫_ℝ)]
    have hm : ∫ a, ⟪v, Φ a⟫_ℝ ∂μ = 0 := by
      change ∫ a, (innerSL ℝ v) (Φ a) ∂μ = 0
      rw [(innerSL ℝ v).integral_comp_comm (hΦ.integrable one_le_two), hmean, map_zero]
    rw [hm, mul_zero]
  have h_diag (i : Fin n) :
      ∫ x : Fin n → α, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x i)⟫_ℝ ∂Pn = ⟪covOp μ Φ v, v⟫_ℝ := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hi2 : Integrable (fun a ↦ ⟪v, Φ a⟫_ℝ * ⟪v, Φ a⟫_ℝ) μ := by
      simpa [sq] using h_lp.integrable_norm_pow two_ne_zero
    rw [integral_comp_measurePreserving hmp hi2, inner_covOp hΦ]
    exact integral_congr_ae (.of_forall fun a ↦ by dsimp only; rw [real_inner_comm v])
  have hsum_eq : ∑ i : Fin n, ∫ x, ∑ k : Fin n, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ ∂Pn =
      (n : ℝ) * ⟪covOp μ Φ v, v⟫_ℝ := by
    have h1 (i : Fin n) : ∫ x, ∑ k : Fin n, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ ∂Pn =
        ∑ k : Fin n, ∫ x, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ ∂Pn :=
      integral_finsetSum Finset.univ fun k _ ↦ hpair_int i k
    simp_rw [h1]
    have h2 (i : Fin n) :
        ∑ k : Fin n, ∫ x, ⟪v, Φ (x i)⟫_ℝ * ⟪v, Φ (x k)⟫_ℝ ∂Pn = ⟪covOp μ Φ v, v⟫_ℝ := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ h_off i k hki.symm)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), h_diag i]
    simp [h2]
  rw [hsum_eq]; field_simp [hn_ne]

private lemma hasLaw_diagGaussian (M : ℕ) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    HasLaw (fun ω' : ℕ → ℝ ↦ WithLp.toLp 2 (fun j : Fin M ↦ √(lam j.1) * ω' j.1))
      (multivariateGaussian 0 (Matrix.diagonal (fun j : Fin M ↦ lam j.1)))
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let G : (ℕ → ℝ) → EuclideanSpace ℝ (Fin M) :=
    fun ω' ↦ WithLp.toLp 2 (fun j : Fin M ↦ √(lam j.1) * ω' j.1)
  have hG_meas : Measurable G :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j.1))
  refine ⟨hG_meas.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hS_psd : (Matrix.diagonal (fun j : Fin M ↦ lam j.1)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ hlam j.1
  rw [charFun_multivariateGaussian hS_psd, inner_zero_right]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  rw [charFun_apply, integral_map hG_meas.aemeasurable (by fun_prop)]
  have hind : iIndepFun (fun (j : Fin M) (ω' : ℕ → ℝ) ↦
      Complex.exp (((√(lam j.1) * u j * ω' j.1 : ℝ) : ℂ) * Complex.I)) P' :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).precomp
      Fin.val_injective).comp
      (fun (j : Fin M) (r : ℝ) ↦ Complex.exp (((√(lam j.1) * u j * r : ℝ) : ℂ) * Complex.I))
      (fun _ ↦ by fun_prop)
  have hpt (ω' : ℕ → ℝ) :
      Complex.exp ((⟪G ω', u⟫_ℝ : ℂ) * Complex.I) =
        ∏ j : Fin M, Complex.exp (((√(lam j.1) * u j * ω' j.1 : ℝ) : ℂ) * Complex.I) := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ by
      congr 1; simp only [G]; push_cast; ring
  simp_rw [hpt]
  rw [iIndepFun.integral_fun_prod_eq_prod_integral hind (fun j ↦ (by fun_prop :
    Measurable fun ω' : ℕ → ℝ ↦
      Complex.exp (((√(lam j.1) * u j * ω' j.1 : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable)]
  have hfac (j : Fin M) :
      ∫ ω' : ℕ → ℝ, Complex.exp (((√(lam j.1) * u j * ω' j.1 : ℝ) : ℂ) * Complex.I) ∂P' =
        Complex.exp (-(((lam j.1 * u j ^ 2 : ℝ) : ℂ) / 2)) := by
    have hcf : ∫ ω' : ℕ → ℝ,
          Complex.exp (((√(lam j.1) * u j * ω' j.1 : ℝ) : ℂ) * Complex.I) ∂P' =
        charFun (P'.map (fun ω' : ℕ → ℝ ↦ ω' j.1)) (√(lam j.1) * u j) := by
      rw [charFun_apply_real, integral_map (measurable_pi_apply j.1).aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [Complex.ofReal_mul])
    rw [hcf, Measure.infinitePi_map_eval _ j.1, charFun_gaussianReal]
    congr 1; rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (hlam j.1)]; push_cast; ring
  simp_rw [hfac, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 4; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Degenerate Hilbert-kernel $V$-statistic central limit theorem**: for a separable real Hilbert
space $H$ and a centered square-integrable feature map $\Phi : \alpha \to H$ ($\mathbb{E}_\mu[\Phi]
= 0$), the $n$-rescaled $V$-statistic $n\,V_n(\langle \Phi(\cdot), \Phi(\cdot) \rangle; x)$
converges in distribution under $\mu^{\otimes n}$ to the infinite weighted chi-squared series
$\sum_{j=0}^\infty \lambda_j Z_j^2$, where $(\lambda_j)$ are the eigenvalues of `covOp μ Φ` and
$Z_j \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_mul_empiricalVStat_degenerate [TopologicalSpace.SeparableSpace H]
    {μ : Measure α} [IsProbabilityMeasure μ] {Φ : α → H}
    (hΦ_meas : AEStronglyMeasurable Φ μ) (hΦ_sq : Integrable (fun x ↦ ‖Φ x‖ ^ 2) μ)
    (hΦ_mean : ∫ x, Φ x ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦
        (n : ℝ) * empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x)
      atTop (fun ω' : ℕ → ℝ ↦ ∑' j : ℕ, covEigenvalues μ Φ j * (ω' j) ^ 2)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  have hΦ : MemLp Φ 2 μ := (memLp_two_iff_integrable_sq_norm hΦ_meas).mpr hΦ_sq
  let e : ℕ → H := covEigenvector μ Φ
  let lam : ℕ → ℝ := covEigenvalues μ Φ
  have hlam_nn : ∀ j, 0 ≤ lam j := covEigenvalues_nonneg μ Φ
  obtain ⟨hlam_sum, hlam_tsum⟩ := summable_and_tsum_covEigenvalues hΦ
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let T : (n : ℕ) → (Fin n → α) → ℝ :=
    fun n x ↦ (n : ℝ) * empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x
  let T_M : ℕ → (n : ℕ) → (Fin n → α) → ℝ := fun M n x ↦
    ∑ j ∈ Finset.range M, ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪e j, Φ (x i)⟫_ℝ) ^ 2
  let Z : (ℕ → ℝ) → ℝ := fun ω' ↦ ∑' j : ℕ, lam j * (ω' j) ^ 2
  let Z_M : ℕ → (ℕ → ℝ) → ℝ := fun M ω' ↦ ∑ j ∈ Finset.range M, lam j * (ω' j) ^ 2
  have hT_aem (n : ℕ) : AEMeasurable (T n) (Measure.pi fun _ : Fin n ↦ μ) :=
    (aemeasurable_empiricalVStat_pi (memLp_inner_prod hΦ).aestronglyMeasurable.aemeasurable
      (continuous_inner.comp_aestronglyMeasurable
        (hΦ_meas.prodMk hΦ_meas)).aemeasurable).const_mul _
  have hZ_meas : Measurable Z :=
    Measurable.tsum fun j ↦ measurable_const.mul ((measurable_pi_apply j).pow_const 2)
  have h_fixedM (M : ℕ) :
      TendstoInDistribution (T_M M) atTop (Z_M M)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) P' := by
    let Y_M : α → EuclideanSpace ℝ (Fin M) :=
      fun a ↦ ∑ j : Fin M, ⟪e j.1, Φ a⟫_ℝ • EuclideanSpace.single j (1 : ℝ)
    have hY_apply (a : α) (j : Fin M) : (Y_M a).ofLp j = ⟪e j.1, Φ a⟫_ℝ := by
      simp [Y_M, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    have hY_meas : AEStronglyMeasurable Y_M μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((innerSL ℝ (e j.1)).continuous.comp_aestronglyMeasurable hΦ_meas).smul
          aestronglyMeasurable_const
    have hY_lp : MemLp Y_M 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm hY_meas).mpr ?_
      refine (hΦ_sq.const_mul (M : ℝ)).mono (hY_meas.norm.pow 2) (.of_forall fun a ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (sq_nonneg _)), EuclideanSpace.real_norm_sq_eq]
      simp_rw [hY_apply]
      calc ∑ j : Fin M, ⟪e j.1, Φ a⟫_ℝ ^ 2
          ≤ ∑ _j : Fin M, ‖Φ a‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have h2 : |⟪e j.1, Φ a⟫_ℝ| ≤ ‖Φ a‖ :=
              (abs_real_inner_le_norm (e j.1) (Φ a)).trans
                (mul_le_of_le_one_left (norm_nonneg _) (norm_covEigenvector_le_one μ Φ j.1))
            rw [← sq_abs ⟪e j.1, Φ a⟫_ℝ]
            exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = (M : ℝ) * ‖Φ a‖ ^ 2 := by simp
    have hY_mean : ∫ a, Y_M a ∂μ = 0 := by
      ext j
      have heval : (EuclideanSpace.proj j) (∫ a, Y_M a ∂μ) =
          ∫ a, (EuclideanSpace.proj j) (Y_M a) ∂μ :=
        ((EuclideanSpace.proj j).integral_comp_comm (hY_lp.integrable one_le_two)).symm
      rw [PiLp.zero_apply]
      change (EuclideanSpace.proj j) (∫ a, Y_M a ∂μ) = 0
      rw [heval]
      have h_proj_eq : (fun a ↦ (EuclideanSpace.proj j) (Y_M a)) =
          fun a ↦ (innerSL ℝ (e j.1)) (Φ a) := by
        ext a; exact hY_apply a j
      rw [h_proj_eq, (innerSL ℝ (e j.1)).integral_comp_comm (hΦ.integrable one_le_two),
        hΦ_mean, map_zero]
    have hS_eq : TauCeti.covMatrix (μ.map Y_M) = Matrix.diagonal (fun j : Fin M ↦ lam j.1) := by
      ext i j
      rw [covMatrix_map_apply hY_lp i j]
      simp_rw [hY_apply]
      have h_mean_k (k : Fin M) : ∫ a, ⟪e k.1, Φ a⟫_ℝ ∂μ = 0 := by
        change ∫ a, (innerSL ℝ (e k.1)) (Φ a) ∂μ = 0
        rw [(innerSL ℝ (e k.1)).integral_comp_comm (hΦ.integrable one_le_two), hΦ_mean, map_zero]
      have hcov_eq := covariance_eq_sub ((innerSL ℝ (e i.1)).comp_memLp' hΦ)
        ((innerSL ℝ (e j.1)).comp_memLp' hΦ)
      change cov[fun a ↦ ⟪e i.1, Φ a⟫_ℝ, fun a ↦ ⟪e j.1, Φ a⟫_ℝ; μ] =
        (∫ a, ⟪e i.1, Φ a⟫_ℝ * ⟪e j.1, Φ a⟫_ℝ ∂μ) -
          (∫ a, ⟪e i.1, Φ a⟫_ℝ ∂μ) * (∫ a, ⟪e j.1, Φ a⟫_ℝ ∂μ) at hcov_eq
      change cov[fun a ↦ ⟪e i.1, Φ a⟫_ℝ, fun a ↦ ⟪e j.1, Φ a⟫_ℝ; μ] =
        Matrix.diagonal (fun k : Fin M ↦ lam k.1) i j
      rw [hcov_eq, h_mean_k i, h_mean_k j, mul_zero, sub_zero]
      have hcov_in : ∫ a, ⟪e i.1, Φ a⟫_ℝ * ⟪e j.1, Φ a⟫_ℝ ∂μ =
          ⟪covOp μ Φ (e i.1), e j.1⟫_ℝ := by
        rw [inner_covOp hΦ]
        refine integral_congr_ae (.of_forall fun a ↦ ?_)
        dsimp only; rw [real_inner_comm (e i.1), real_inner_comm (e j.1)]
      rw [hcov_in, covOp_covEigenvector, inner_smul_left, RCLike.conj_to_real,
        inner_covEigenvector_eq]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
        split_ifs with he0
        · ring
        · dsimp only [lam]
          rw [covEigenvalues_eq_zero_of_decode_none μ Φ (Bool.eq_false_iff.mpr he0), mul_zero]
      · have hij' : i.1 ≠ j.1 := Fin.val_injective.ne hij
        simp [hij, hij']
    have hclt_vec := tendstoInDistribution_pi_sum_multivariateGaussian hY_lp hY_mean
    have hlaw_G : HasLaw (fun ω' : ℕ → ℝ ↦ WithLp.toLp 2 (fun j : Fin M ↦ √(lam j.1) * ω' j.1))
        (multivariateGaussian 0 (TauCeti.covMatrix (μ.map Y_M))) P' := by
      rw [hS_eq]; exact hasLaw_diagGaussian M hlam_nn
    have hclt_vec' : TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, Y_M (x i))
        atTop (fun ω' : ℕ → ℝ ↦ WithLp.toLp 2 (fun j : Fin M ↦ √(lam j.1) * ω' j.1))
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) P' := by
      refine ⟨hclt_vec.forall_aemeasurable, hlaw_G.aemeasurable, ?_⟩
      simpa only [hlaw_G.map_eq, Measure.map_id] using hclt_vec.tendsto
    have hcont_comp := hclt_vec'.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin M) ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2)
    have hTM_eq : (fun (n : ℕ) (x : Fin n → α) ↦
        ‖(√(n : ℝ))⁻¹ • ∑ i : Fin n, Y_M (x i)‖ ^ 2) = T_M M := by
      ext n x; dsimp only [T_M]
      rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪e j, Φ (x i)⟫_ℝ) ^ 2) M]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hY_apply]
    have hZM_eq : (fun ω' : ℕ → ℝ ↦
        ‖WithLp.toLp 2 (fun j : Fin M ↦ √(lam j.1) * ω' j.1)‖ ^ 2) = Z_M M := by
      ext ω'; dsimp only [Z_M]
      rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ lam j * (ω' j) ^ 2) M]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_pow, Real.sq_sqrt (hlam_nn j.1)]
    simpa only [Function.comp_def, hTM_eq, hZM_eq] using hcont_comp
  have hT_int (n : ℕ) (hn1 : 1 ≤ n) :
      Integrable (T n) (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x, T n x ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ a, ‖Φ a‖ ^ 2 ∂μ := by
    let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT_eq : T n = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪Φ (x i), Φ (x j)⟫_ℝ := by
      ext x; dsimp only [T, empiricalVStat_def]; field_simp [hn_ne]
    have hk_prod := memLp_inner_prod hΦ
    have hdiag_int : Integrable (fun a ↦ ⟪Φ a, Φ a⟫_ℝ) μ := by
      simpa only [real_inner_self_eq_norm_sq] using hΦ_sq
    have hterm_int (i j : Fin n) : Integrable (fun x : Fin n → α ↦ ⟪Φ (x i), Φ (x j)⟫_ℝ) Pn := by
      by_cases hij : i = j
      · subst hij; have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
        exact (hmp.map_eq.symm ▸ hdiag_int).comp_measurable hmp.measurable
      · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij
        exact (hmp.map_eq.symm ▸ (hk_prod.integrable one_le_two)).comp_measurable hmp.measurable
    have hint_T : Integrable (T n) Pn := by
      rw [hT_eq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).const_mul _
    refine ⟨hint_T, ?_⟩
    rw [hT_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    have h_off (i j : Fin n) (hij : i ≠ j) :
        ∫ x : Fin n → α, ⟪Φ (x i), Φ (x j)⟫_ℝ ∂Pn = 0 := by
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij
      have h_aem := hmp.map_eq.symm ▸ (hk_prod.integrable one_le_two).aestronglyMeasurable
      rw [← integral_map hmp.measurable.aemeasurable h_aem, hmp.map_eq,
        integral_prod _ (hk_prod.integrable one_le_two)]
      refine integral_eq_zero_of_ae (.of_forall fun a ↦ ?_)
      change ∫ y, (innerSL ℝ (Φ a)) (Φ y) ∂μ = 0
      rw [(innerSL ℝ (Φ a)).integral_comp_comm (hΦ.integrable one_le_two), hΦ_mean, map_zero]
    have h_diag (i : Fin n) : ∫ x : Fin n → α, ⟪Φ (x i), Φ (x i)⟫_ℝ ∂Pn = ∫ a, ‖Φ a‖ ^ 2 ∂μ := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      rw [integral_comp_measurePreserving hmp hdiag_int]
      exact integral_congr_ae (.of_forall fun a ↦ real_inner_self_eq_norm_sq (Φ a))
    have hsum_eq : ∑ i : Fin n, ∫ x, ∑ j : Fin n, ⟪Φ (x i), Φ (x j)⟫_ℝ ∂Pn =
        (n : ℝ) * ∫ a, ‖Φ a‖ ^ 2 ∂μ := by
      have h1 (i : Fin n) : ∫ x, ∑ j : Fin n, ⟪Φ (x i), Φ (x j)⟫_ℝ ∂Pn =
          ∑ j : Fin n, ∫ x, ⟪Φ (x i), Φ (x j)⟫_ℝ ∂Pn :=
        integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j
      simp_rw [h1]
      have h2 (i : Fin n) : ∑ j : Fin n, ∫ x, ⟪Φ (x i), Φ (x j)⟫_ℝ ∂Pn = ∫ a, ‖Φ a‖ ^ 2 ∂μ := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ h_off i j hji.symm)
          (fun hi ↦ (hi (Finset.mem_univ i)).elim), h_diag i]
      simp [h2]
    rw [hsum_eq]; field_simp [hn_ne]
  have hTM_int (M n : ℕ) (hn1 : 1 ≤ n) :
      Integrable (T_M M n) (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x, T_M M n x ∂(Measure.pi fun _ : Fin n ↦ μ) = ∑ j ∈ Finset.range M, lam j := by
    have h_j (j : ℕ) := integral_sqrt_inv_sum_inner_sq_pi hΦ hΦ_mean (e j) hn1
    refine ⟨integrable_finsetSum (Finset.range M) fun j _ ↦ (h_j j).1, ?_⟩
    rw [integral_finsetSum (Finset.range M) fun j _ ↦ (h_j j).1]
    refine Finset.sum_congr rfl fun j _ ↦ (h_j j).2.trans ?_
    rw [covOp_covEigenvector, inner_smul_left, RCLike.conj_to_real, inner_covEigenvector_eq]
    simp only [↓reduceIte]; split_ifs with he0
    · ring
    · dsimp only [lam]
      rw [covEigenvalues_eq_zero_of_decode_none μ Φ (Bool.eq_false_iff.mpr he0), mul_zero]
  have hT_tail_L1 (M n : ℕ) :
      ∫ x, |T n x - T_M M n x| ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ ∑' j : ℕ, lam (M + j) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [T, T_M, CharP.cast_eq_zero, zero_mul, Real.sqrt_zero, inv_zero,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_self, abs_zero, integral_zero]
      exact tsum_nonneg fun _ ↦ hlam_nn _
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hparseval (x : Fin n → α) :
        HasSum (fun j : ℕ ↦ ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ⟪e j, Φ (x i)⟫_ℝ) ^ 2) (T n x) := by
      have hT_norm : T n x = ‖(√(n : ℝ))⁻¹ • ∑ i : Fin n, Φ (x i)‖ ^ 2 :=
        mul_empiricalVStat_inner_eq_norm_sq Φ x
      rw [hT_norm]
      refine (hasSum_sq_inner_covEigenvector μ Φ ((√(n : ℝ))⁻¹ • ∑ i : Fin n, Φ (x i))).congr_fun
        fun j ↦ ?_
      rw [inner_smul_right, inner_sum]
    have habs (x : Fin n → α) : |T n x - T_M M n x| = T n x - T_M M n x :=
      abs_of_nonneg (sub_nonneg.mpr (sum_le_hasSum (Finset.range M) (fun j _ ↦ sq_nonneg _)
        (hparseval x)))
    simp_rw [habs]
    rw [integral_sub (hT_int n hn1).1 (hTM_int M n hn1).1, (hT_int n hn1).2,
      (hTM_int M n hn1).2, ← hlam_tsum, ← hlam_sum.sum_add_tsum_nat_add M, add_sub_cancel_left]
    exact le_of_eq (tsum_congr fun j ↦ congrArg lam (add_comm j M))
  have hZ_tail_L1 (M : ℕ) :
      Integrable (fun ω' ↦ |Z ω' - Z_M M ω'|) P' ∧
      ∫ ω', |Z ω' - Z_M M ω'| ∂P' = ∑' j : ℕ, lam (M + j) := by
    have hgauss_sq : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 1 = 1 := by
      have hi : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal 2).integrable_norm_pow two_ne_zero
      have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
        have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        rw [variance_eq_integral aemeasurable_id] at hv
        simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
        exact hv
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _), h1,
        ENNReal.ofReal_one]
    have hterm_lint (j : ℕ) :
        ∫⁻ ω' : ℕ → ℝ, ENNReal.ofReal (lam j * (ω' j) ^ 2) ∂P' = ENNReal.ofReal (lam j) := by
      have hmeas_j : Measurable (fun x : ℝ ↦ ENNReal.ofReal (lam j * x ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const 2))
      rw [← lintegral_map hmeas_j (measurable_pi_apply j), Measure.infinitePi_map_eval]
      simp_rw [ENNReal.ofReal_mul (hlam_nn j)]
      rw [lintegral_const_mul _ (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)), hgauss_sq, mul_one]
    have hZ_lint :
        ∫⁻ ω' : ℕ → ℝ, ∑' j : ℕ, ENNReal.ofReal (lam j * (ω' j) ^ 2) ∂P' =
          ENNReal.ofReal (∑' j : ℕ, lam j) := by
      rw [lintegral_tsum (f := fun (j : ℕ) (ω' : ℕ → ℝ) ↦ ENNReal.ofReal (lam j * (ω' j) ^ 2))
        fun j ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_pi_apply j).pow_const 2))).aemeasurable]
      simp_rw [hterm_lint]
      exact (ENNReal.ofReal_tsum_of_nonneg hlam_nn hlam_sum).symm
    have hae_sum : ∀ᵐ ω' ∂P', Summable (fun j : ℕ ↦ lam j * (ω' j) ^ 2) :=
      (ae_lt_top (Measurable.tsum fun j ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_pi_apply j).pow_const 2)))
        (hZ_lint ▸ ENNReal.ofReal_ne_top)).mono fun ω' hω' ↦
          (ENNReal.summable_toReal hω'.ne).congr fun j ↦
            ENNReal.toReal_ofReal (mul_nonneg (hlam_nn j) (sq_nonneg _))
    have htail_ae : ∀ᵐ ω' ∂P',
        |Z ω' - Z_M M ω'| = ∑' j : ℕ, lam (M + j) * (ω' (M + j)) ^ 2 :=
      hae_sum.mono fun ω' hω' ↦ by
        have hsplit := hω'.sum_add_tsum_nat_add M
        have hsub : Z ω' - Z_M M ω' = ∑' j : ℕ, lam (M + j) * (ω' (M + j)) ^ 2 := by
          dsimp only [Z, Z_M]; rw [← hsplit]
          have heq : (∑' j : ℕ, lam (j + M) * ω' (j + M) ^ 2) =
              ∑' j : ℕ, lam (M + j) * ω' (M + j) ^ 2 :=
            tsum_congr fun j ↦ by rw [add_comm j M]
          linarith
        rw [hsub, abs_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (hlam_nn _) (sq_nonneg _))]
    have hlam_shift_sum : Summable (fun j : ℕ ↦ lam (M + j)) :=
      ((summable_nat_add_iff M).mpr hlam_sum).congr fun j ↦ congrArg lam (add_comm j M)
    have htail_lint :
        ∫⁻ ω' : ℕ → ℝ, ENNReal.ofReal (|Z ω' - Z_M M ω'|) ∂P' =
          ENNReal.ofReal (∑' j : ℕ, lam (M + j)) := by
      have hcongr : (fun ω' : ℕ → ℝ ↦ ENNReal.ofReal (|Z ω' - Z_M M ω'|)) =ᵐ[P']
          fun ω' ↦ ∑' j : ℕ, ENNReal.ofReal (lam (M + j) * (ω' (M + j)) ^ 2) :=
        htail_ae.and hae_sum |>.mono fun ω' ⟨h1, h2⟩ ↦ by
          have h2' : Summable (fun j : ℕ ↦ lam (M + j) * (ω' (M + j)) ^ 2) :=
            ((summable_nat_add_iff M).mpr h2).congr fun j ↦ by rw [add_comm j M]
          dsimp only
          rw [h1, ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (hlam_nn _) (sq_nonneg _)) h2']
      rw [lintegral_congr_ae hcongr,
        lintegral_tsum (f := fun (j : ℕ) (ω' : ℕ → ℝ) ↦
          ENNReal.ofReal (lam (M + j) * (ω' (M + j)) ^ 2)) fun j ↦
            (ENNReal.measurable_ofReal.comp (measurable_const.mul
              ((measurable_pi_apply (M + j)).pow_const 2))).aemeasurable]
      simp_rw [hterm_lint]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hlam_nn (M + j)) hlam_shift_sum).symm
    have hint_tail : Integrable (fun ω' ↦ |Z ω' - Z_M M ω'|) P' :=
      ⟨(continuous_abs.measurable.comp (hZ_meas.sub (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).pow_const 2)))).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)).mpr
          (htail_lint ▸ ENNReal.ofReal_lt_top)⟩
    refine ⟨hint_tail, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_tail (ae_of_all _ fun _ ↦ abs_nonneg _)
    rw [htail_lint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)
      (tsum_nonneg fun j ↦ hlam_nn (M + j))).mp h1
  refine TendstoInDistribution.of_tendsto_charFun hT_aem hZ_meas.aemeasurable fun t ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun M : ℕ ↦ |t| * ∑' j : ℕ, lam (M + j)) atTop (𝓝 0) := by
    have h0 := (tendsto_sum_nat_add lam).const_mul |t|
    simpa [add_comm] using h0
  obtain ⟨M, hM⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ((h_fixedM M).tendsto_charFun t) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hdiff_emp : Integrable (fun x : Fin n → α ↦ |T n x - T_M M n x|) Pn := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact ((hT_int n (Nat.pos_of_ne_zero hn0)).1.sub
        (hTM_int M n (Nat.pos_of_ne_zero hn0)).1).abs
  have h_emp_diff :
      dist (charFun (Pn.map (T n)) t) (charFun (Pn.map (T_M M n)) t) ≤
        |t| * ∑' j : ℕ, lam (M + j) := by
    rw [dist_eq_norm]
    exact (norm_charFun_map_sub_le (hT_aem n)
      ((h_fixedM M).forall_aemeasurable n) hdiff_emp t).trans
      (mul_le_mul_of_nonneg_left (hT_tail_L1 M n) (abs_nonneg t))
  have h_lim_diff :
      dist (charFun (P'.map (Z_M M)) t) (charFun (P'.map Z) t) ≤
        |t| * ∑' j : ℕ, lam (M + j) := by
    rw [dist_comm, dist_eq_norm, ← (hZ_tail_L1 M).2]
    exact norm_charFun_map_sub_le hZ_meas.aemeasurable (h_fixedM M).aemeasurable_limit
      (hZ_tail_L1 M).1 t
  have hM_mid : dist (charFun (Pn.map (T_M M n)) t) (charFun (P'.map (Z_M M)) t) < ε / 3 :=
    hN n hn
  have htri := dist_triangle4 (charFun (Pn.map (T n)) t) (charFun (Pn.map (T_M M n)) t)
    (charFun (P'.map (Z_M M)) t) (charFun (P'.map Z) t)
  linarith

end SpectralAndDegenerateCLT

end DegenerateCLT

/-! ### 6. Non-Vacuity and Sharpness Witnesses on $[0, 1]$ -/

section Witnesses

private lemma integral_id_unitUniform : ∫ x : ℝ, x ∂unitUniformMeasure = 1 / 2 := by
  rw [integral_unitUniformMeasure, integral_id]; norm_num

private lemma memLp_two_id_unitUniform : MemLp (fun x : ℝ ↦ x) 2 unitUniformMeasure :=
  memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure aestronglyMeasurable_id 2

/-- Non-degenerate non-vacuity and sharpness witness on $[0, 1]$ under `unitUniformMeasure`:
$h(x, y) = x + y$ has $4\,\mathrm{Var}(g_1) = 1/3 > 0$ and satisfies
`tendstoInDistribution_empiricalVStat` with limit $\mathcal{N}(0, 1/3)$, while failing
`Matrix.PosSemidef`; and $(x - 1/2) + (y - 1/2)$ evaluates negatively at `![0, 0]`. -/
theorem exists_empiricalVStat_nondegenerate_witness :
    Nontrivial ℝ ∧ ∃ (μ : ProbabilityMeasure ℝ) (h : ℝ → ℝ → ℝ),
      (∀ x y, h x y = h y x) ∧
      MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 ((μ : Measure ℝ).prod (μ : Measure ℝ)) ∧
      Integrable (fun x ↦ h x x) (μ : Measure ℝ) ∧
      (4 * Var[uStatProj1 (μ : Measure ℝ) (fun y : Fin 2 → ℝ ↦ h (y 0) (y 1));
        (μ : Measure ℝ)] = 1 / 3) ∧
      TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (empiricalVStat h x - 1))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ (μ : Measure ℝ))
        (gaussianReal 0 (NNReal.mk (1 / 3) (by norm_num))) ∧
      ¬ Matrix.PosSemidef h ∧
      empiricalVStat (fun x y : ℝ ↦ (x - 1 / 2) + (y - 1 / 2)) ![0, 0] = -1 := by
  let μ₀ : ProbabilityMeasure ℝ := ⟨unitUniformMeasure, inferInstance⟩
  let h : ℝ → ℝ → ℝ := fun x y ↦ x + y
  have hsym : ∀ x y, h x y = h y x := fun _ _ ↦ add_comm _ _
  have hmem_id := memLp_two_id_unitUniform
  have hint_id := hmem_id.integrable one_le_two
  have hmem_prod : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2
      (unitUniformMeasure.prod unitUniformMeasure) :=
    (hmem_id.comp_measurePreserving measurePreserving_fst).add
      (hmem_id.comp_measurePreserving measurePreserving_snd)
  have hdiag : Integrable (fun x : ℝ ↦ h x x) unitUniformMeasure := hint_id.add hint_id
  have hmean : ∫ p : ℝ × ℝ, h p.1 p.2 ∂(unitUniformMeasure.prod unitUniformMeasure) = 1 := by
    rw [integral_prod _ (hmem_prod.integrable one_le_two)]
    simp_rw [h, integral_add (integrable_const _) hint_id, integral_const, probReal_univ,
      one_smul, integral_id_unitUniform, integral_add hint_id (integrable_const _),
      integral_id_unitUniform, integral_const, probReal_univ, one_smul]; norm_num
  let k : (Fin 2 → ℝ) → ℝ := fun y ↦ h (y 0) (y 1)
  have hk2 : MemLp k 2 (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) :=
    (hmem_id.comp_measurePreserving (measurePreserving_eval _ 0)).add
      (hmem_id.comp_measurePreserving (measurePreserving_eval _ 1))
  have hk_mean : uStatMean unitUniformMeasure k = 1 := by
    rw [uStatMean_def]
    have hmp := measurePreserving_finTwoArrow unitUniformMeasure
    change ∫ y, (Function.uncurry h) (MeasurableEquiv.finTwoArrow y) ∂_ = 1
    rw [hmp.integral_comp' (g := Function.uncurry h)]; exact hmean
  have hproj (x : ℝ) : uStatProj1 unitUniformMeasure k x = x - 1 / 2 := by
    rw [uStatProj1_def, hk_mean]
    simp_rw [show ∀ y : Fin 2 → ℝ, k (Function.update y 0 x) = x + y 1 from fun _ ↦ by simp [k, h]]
    rw [integral_add (integrable_const x)
      (integrable_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1) hint_id),
      integral_const, probReal_univ, one_smul,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1)
        (f := fun t : ℝ ↦ t) aestronglyMeasurable_id, integral_id_unitUniform]; ring
  have hvar : Var[uStatProj1 unitUniformMeasure k; unitUniformMeasure] = 1 / 12 := by
    rw [variance_uStatProj1_eq_integral_sq unitUniformMeasure hk2]
    simp_rw [hproj]
    rw [integral_unitUniformMeasure,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2), integral_pow]
    norm_num
  have hvar4 : 4 * Var[uStatProj1 unitUniformMeasure (fun y : Fin 2 → ℝ ↦ h (y 0) (y 1));
      unitUniformMeasure] = 1 / 3 := by
    change 4 * Var[uStatProj1 unitUniformMeasure k; unitUniformMeasure] = 1 / 3
    rw [hvar]; norm_num
  have hclt := tendstoInDistribution_empiricalVStat unitUniformMeasure hsym hmem_prod hdiag
  rw [hmean] at hclt
  have hv_nn : NNReal.mk (4 * Var[uStatProj1 unitUniformMeasure
      (fun y : Fin 2 → ℝ ↦ h (y 0) (y 1)); unitUniformMeasure])
      (mul_nonneg (by norm_num) (variance_nonneg _ _)) =
      NNReal.mk (1 / 3) (by norm_num) :=
    NNReal.coe_injective hvar4
  rw [hv_nn] at hclt
  have hnot_psd : ¬ Matrix.PosSemidef h := fun hpsd ↦ by
    have hcs := (posSemidef_props hpsd).2.2 0 1; norm_num [h] at hcs
  have hneg : empiricalVStat (fun x y : ℝ ↦ (x - 1 / 2) + (y - 1 / 2)) ![0, 0] = -1 := by
    simp [empiricalVStat_def, Fin.sum_univ_two]; norm_num
  exact ⟨inferInstance, μ₀, h, hsym, hmem_prod, hdiag, hvar4, hclt, hnot_psd, hneg⟩

/-- Degenerate centered Hilbert-kernel witness on $[0, 1]$ under `unitUniformMeasure`:
$\Phi(x) = x - 1/2 \in \mathbb{R}$ is centered with $\int \Phi^2 = 1/12 > 0$, so
$\sum_j \lambda_j = 1/12 > 0$, `uStatProj1` vanishes identically ($4\,\mathrm{Var}(g_1) = 0$), and
`tendstoInDistribution_mul_empiricalVStat_degenerate` holds with nontrivial $n$-scaled limit. -/
theorem exists_empiricalVStat_degenerate_witness :
    Nontrivial ℝ ∧ ∃ (μ : ProbabilityMeasure ℝ) (Φ : ℝ → ℝ),
      AEStronglyMeasurable Φ (μ : Measure ℝ) ∧
      Integrable (fun x ↦ ‖Φ x‖ ^ 2) (μ : Measure ℝ) ∧ (∫ x, Φ x ∂(μ : Measure ℝ) = 0) ∧
      (∫ x, ‖Φ x‖ ^ 2 ∂(μ : Measure ℝ) = 1 / 12) ∧
      (∑' j : ℕ, covEigenvalues (μ : Measure ℝ) Φ j = 1 / 12) ∧
      (∀ x, uStatProj1 (μ : Measure ℝ) (fun y : Fin 2 → ℝ ↦ ⟪Φ (y 0), Φ (y 1)⟫_ℝ) x = 0) ∧
      TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → ℝ) ↦
          (n : ℝ) * empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x)
        atTop (fun ω' : ℕ → ℝ ↦ ∑' j : ℕ, covEigenvalues (μ : Measure ℝ) Φ j * (ω' j) ^ 2)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ (μ : Measure ℝ))
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let μ₀ : ProbabilityMeasure ℝ := ⟨unitUniformMeasure, inferInstance⟩
  let Φ : ℝ → ℝ := fun x ↦ x - 1 / 2
  have hmeas : AEStronglyMeasurable Φ unitUniformMeasure :=
    aestronglyMeasurable_id.sub aestronglyMeasurable_const
  have hmem : MemLp Φ 2 unitUniformMeasure := memLp_two_id_unitUniform.sub (memLp_const _)
  have hsq : Integrable (fun x ↦ ‖Φ x‖ ^ 2) unitUniformMeasure :=
    hmem.integrable_norm_pow two_ne_zero
  have hmean : ∫ x, Φ x ∂unitUniformMeasure = 0 := by
    rw [integral_sub (memLp_two_id_unitUniform.integrable one_le_two) (integrable_const _),
      integral_id_unitUniform, integral_const, probReal_univ, one_smul]; norm_num
  have hnorm_int : ∫ x, ‖Φ x‖ ^ 2 ∂unitUniformMeasure = 1 / 12 := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_unitUniformMeasure,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2), integral_pow]
    norm_num
  have htsum : ∑' j : ℕ, covEigenvalues unitUniformMeasure Φ j = 1 / 12 :=
    (summable_and_tsum_covEigenvalues hmem).2.trans hnorm_int
  have hproj (x : ℝ) :
      uStatProj1 unitUniformMeasure (fun y : Fin 2 → ℝ ↦ ⟪Φ (y 0), Φ (y 1)⟫_ℝ) x = 0 := by
    rw [uStatProj1_def, uStatMean_def]
    have hmp := measurePreserving_finTwoArrow unitUniformMeasure
    have hprod_eq :
        ∫ y : Fin 2 → ℝ, ⟪Φ (y 0), Φ (y 1)⟫_ℝ ∂(Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) =
          0 := by
      have h_eq (y : Fin 2 → ℝ) :
          ⟪Φ (y 0), Φ (y 1)⟫_ℝ =
            (fun p : ℝ × ℝ ↦ Φ p.1 * Φ p.2) (MeasurableEquiv.finTwoArrow y) := by
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [h_eq]
      rw [hmp.integral_comp' (g := fun p : ℝ × ℝ ↦ Φ p.1 * Φ p.2), integral_prod_mul,
        hmean, mul_zero]
    rw [hprod_eq, sub_zero]
    simp_rw [show ∀ y : Fin 2 → ℝ, ⟪Φ (Function.update y 0 x 0), Φ (Function.update y 0 x 1)⟫_ℝ =
        Φ (y 1) * Φ x from fun _ ↦ by simp [RCLike.inner_apply]]
    rw [integral_mul_const,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1)
        (f := Φ) hmeas, hmean, zero_mul]
  exact ⟨inferInstance, μ₀, Φ, hmeas, hsq, hmean, hnorm_int, htsum, hproj,
    tendstoInDistribution_mul_empiricalVStat_degenerate hmeas hsq hmean⟩

/-- Compact uniform SLLN witness and `empiricalVStat ≠ orderedUStatistic` / `n = 0` boundary
witness on $[0, 1]$ under `unitUniformMeasure`. -/
theorem exists_empiricalVStat_uniformSLLN_witness :
    Nontrivial ℝ ∧
      (∃ μ : ProbabilityMeasure ℝ,
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure ℝ)),
          TendstoUniformlyOn
            (fun (n : ℕ) (θ : ℝ) ↦
              empiricalVStat (fun x y ↦ (x - θ) * (y - θ)) (fun i : Fin n ↦ ω i.val))
            (fun θ ↦ ∫ p : ℝ × ℝ, (p.1 - θ) * (p.2 - θ)
              ∂((μ : Measure ℝ).prod (μ : Measure ℝ)))
            atTop (Set.Icc (0 : ℝ) 1)) ∧
      empiricalVStat (fun x y : ℝ ↦ x * y) ![0, 1] ≠
        orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![0, 1] ∧
      empiricalVStat (fun _ _ : ℝ ↦ 1) Fin.elim0 ≠ 1 := by
  let μ₀ : ProbabilityMeasure ℝ := ⟨unitUniformMeasure, inferInstance⟩
  let V : ℝ → ℝ → ℝ → ℝ := fun θ x y ↦ (x - θ) * (y - θ)
  let E : ℝ → ℝ := fun x ↦ 2 * x ^ 2 + 2
  have hV_meas (θ : ℝ) : Measurable (Function.uncurry (V θ)) :=
    (measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const)
  have hV_cont (x y : ℝ) : ContinuousOn (fun θ ↦ V θ x y) (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
  have hV_psd (θ : ℝ) : Matrix.PosSemidef (V θ) := by
    simpa only [V, star_trivial] using TauCeti.posSemidef_rankOne (fun x : ℝ ↦ x - θ)
  have hsq_id : Integrable (fun x : ℝ ↦ x ^ 2) unitUniformMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using
      memLp_two_id_unitUniform.integrable_norm_pow two_ne_zero
  have hE_int : Integrable E unitUniformMeasure := (hsq_id.const_mul 2).add (integrable_const _)
  have hE_bd (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : V θ x x ≤ E x := by
    dsimp [V, E]; have h1 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
    nlinarith [sq_nonneg (x + θ)]
  have hunif := ae_uniform_tendsto_empiricalVStat_of_isCompact (μ₀ : Measure ℝ) isCompact_Icc
    (fun θ _ ↦ hV_meas θ) hV_cont (fun θ _ ↦ hV_psd θ) hE_int hE_bd
  have hne_U : empiricalVStat (fun x y : ℝ ↦ x * y) ![0, 1] ≠
      orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![0, 1] := by
    have hV2 : empiricalVStat (fun x y : ℝ ↦ x * y) ![0, 1] = 1 / 4 := by
      simp [empiricalVStat_def, Fin.sum_univ_two]; norm_num
    have hU2 : orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![0, 1] = 0 := by
      rw [orderedUStatistic_def, smul_eq_mul]
      have hsum : ∑ e : Fin 2 ↪ Fin 2, (![0, 1] : Fin 2 → ℝ) (e 0) *
          (![0, 1] : Fin 2 → ℝ) (e 1) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
        have h0 : e 0 = 0 ∨ e 0 = 1 := by
          rcases eq_or_ne (e 0) 0 with h | h
          · exact Or.inl h
          · exact Or.inr (Fin.ext (by omega))
        have h1 : e 1 = 0 ∨ e 1 = 1 := by
          rcases eq_or_ne (e 1) 0 with h | h
          · exact Or.inl h
          · exact Or.inr (Fin.ext (by omega))
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
      simp only [Function.comp_apply]
      rw [hsum, mul_zero]
    rw [hV2, hU2]; norm_num
  have hne_zero : empiricalVStat (fun _ _ : ℝ ↦ 1) Fin.elim0 ≠ 1 := by
    rw [empiricalVStat_zero]; norm_num
  exact ⟨inferInstance, ⟨μ₀, hunif⟩, hne_U, hne_zero⟩

end Witnesses

end ProbabilityTheory
