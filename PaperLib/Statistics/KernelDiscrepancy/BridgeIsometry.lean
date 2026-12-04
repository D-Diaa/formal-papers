module

public import PaperLib.Statistics.KernelDiscrepancy.EmpiricalBridge

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Wiener Isometry on Product Test Functions for the Independence Copula Bridge

This module proves the Wiener isometry identity
(`ProbabilityTheory.integral_sq_inner_ibpGaussianL2OpCont_indep`) evaluating the squared
`L²(P_W)` inner product of the Hilbert-embedded empirical copula bridge under
`MultivariateCopula.indep d` (`2 ≤ d`) against antisymmetric product test functions
`piProdFun φ`:

1. **Product test functions in `L¹` and `L²`** (`ProbabilityTheory.piProdFun`,
   `ProbabilityTheory.integrable_piProdFun`, `ProbabilityTheory.memLp_piProdFun`).
2. **Pointwise and marginal-projected IBP evaluation**: expresses
   `⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), toLp (piProdFun φ)⟫_ℝ` in terms
   of one-dimensional Gaussian convolutions and their derivatives.
3. **Product Wiener isometry**: applies Fubini's theorem and the one-dimensional IBP identity
   `oneDim_min_ibp_identity` from `EmpiricalBridge` to compute the `P_W`-second moment.
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section BridgeIsometry

/-- Product test function `w ↦ ∏ r : Fin d, φ r (w r)` on `EuclideanSpace ℝ (Fin d)`. -/
def piProdFun {d : ℕ} (φ : Fin d → ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, φ r (w r)

theorem piProdFun_def {d : ℕ} (φ : Fin d → ℝ → ℝ) :
    piProdFun φ = fun w ↦ ∏ r : Fin d, φ r (w r) := by rfl

@[simp, grind =]
theorem piProdFun_apply {d : ℕ} (φ : Fin d → ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    piProdFun φ w = ∏ r : Fin d, φ r (w r) := by rfl

/-- Integrability on `EuclideanSpace ℝ (Fin d)` of a product test function `piProdFun φ`
from coordinatewise `L¹(ℝ)` integrability. -/
theorem integrable_piProdFun {d : ℕ} {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ r : Fin d, Integrable (φ r) volume) :
    Integrable (piProdFun φ) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ r : Fin d, φ r (x r))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod hφ
  have hme := (toEuclidean d).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hmp := volume_preserving_toEuclidean_symm d
  have heq : piProdFun φ = (fun x : Fin d → ℝ ↦ ∏ r : Fin d, φ r (x r)) ∘ (toEuclidean d).symm := by
    ext w; simp only [piProdFun_apply, Function.comp_def, toEuclidean_symm_apply]
  rw [heq]
  exact (hmp.integrable_comp_emb hme).mpr hpi

/-- Square-integrability (`MemLp 2`) on `EuclideanSpace ℝ (Fin d)` of a product test function
`piProdFun φ` from coordinatewise `MemLp 2` hypotheses. -/
theorem memLp_piProdFun {d : ℕ} {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ r : Fin d, MemLp (φ r) 2 volume) :
    MemLp (piProdFun φ) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hsq_pi : Integrable (fun x : Fin d → ℝ ↦ ∏ r : Fin d, (φ r (x r)) ^ 2)
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun r ↦
      (memLp_two_iff_integrable_sq (hφ r).aestronglyMeasurable).mp (hφ r)
  have hmeas_pi : AEStronglyMeasurable (fun x : Fin d → ℝ ↦ ∏ r : Fin d, φ r (x r))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ ?_
    exact (hφ r).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) r)
  have hmp := volume_preserving_toEuclidean_symm d
  have heq : piProdFun φ = (fun x : Fin d → ℝ ↦ ∏ r : Fin d, φ r (x r)) ∘ (toEuclidean d).symm := by
    ext w; simp only [piProdFun_apply, Function.comp_def, toEuclidean_symm_apply]
  rw [heq]
  have hmem_pi : MemLp (fun x : Fin d → ℝ ↦ ∏ r : Fin d, φ r (x r)) 2
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    refine (memLp_two_iff_integrable_sq hmeas_pi).mpr ?_
    refine hsq_pi.congr (ae_of_all _ fun x ↦ by simp [Finset.prod_pow])
  exact hmem_pi.comp_measurePreserving hmp

private lemma inner_ibpGaussianL2OpCont_piProd {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (φ : Fin d → ℝ → ℝ) (hφ_int : ∀ r : Fin d, Integrable (φ r) volume)
    (hφ_mem : MemLp (piProdFun φ) 2 volume) (g : C(Cube01 d, ℝ)) :
    ⟪ibpGaussianL2OpCont σ hσ g, hφ_mem.toLp (piProdFun φ)⟫_ℝ =
      (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d *
        ∑ S : Finset (Fin d), ∫ u : Cube01 d,
          (∏ r : Fin d, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
            else ibpGaussConv σ (φ r) 1) *
            g (fun r ↦ if r ∈ S then u r else 1) := by
  let scale : ℝ := (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d
  rw [L2.inner_toLp (ibpGaussianL2OpCont σ hσ g) hφ_mem]
  have hae := ibpGaussianL2OpCont_ae_eq hσ g
  have h1 : ∫ w : EuclideanSpace ℝ (Fin d),
        ⟪(ibpGaussianL2OpCont σ hσ g : EuclideanSpace ℝ (Fin d) → ℝ) w, piProdFun φ w⟫_ℝ =
      scale * ∫ w : EuclideanSpace ℝ (Fin d), ibpGaussianEval d σ w g * piProdFun φ w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun w hw ↦ ?_)
    dsimp only; rw [hw, RCLike.inner_apply, conj_trivial]
    ring
  rw [h1]
  congr 1
  have hprod_int_w (S : Finset (Fin d)) :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
        ibpKernelProd σ S p.1 p.2 * g (fun r ↦ if r ∈ S then p.2 r else 1) *
          piProdFun φ p.1)
        (volume.prod (volume : Measure (Cube01 d))) := by
    have hphi_prod : Integrable (piProdFun φ) volume := integrable_piProdFun hφ_int
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
        ibpKernelProd σ S p.1 p.2 * g (fun r ↦ if r ∈ S then p.2 r else 1) *
          piProdFun φ p.1) (volume.prod (volume : Measure (Cube01 d))) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
          ibpKernelProd σ S p.1 p.2 * g (fun r ↦ if r ∈ S then p.2 r else 1)) :=
        (continuous_ibpKernelProd σ S).mul
          (g.continuous.comp ((continuous_slice S).comp continuous_snd))
      exact hc.aestronglyMeasurable.mul
        (hphi_prod.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
        ((2 / σ) ^ S.card * ‖g‖) * |piProdFun φ p.1|)
        (volume.prod (volume : Measure (Cube01 d))) :=
      ((hphi_prod.abs.const_mul ((2 / σ) ^ S.card * ‖g‖)).mul_prod
        (integrable_const (1 : ℝ))).congr
        (ae_of_all _ fun p ↦ by simp)
    refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hk_bd : |ibpKernelProd σ S p.1 p.2| ≤ (2 / σ) ^ S.card := by
      rw [ibpKernelProd_def, abs_mul]
      have hsc : |∏ r ∈ Sᶜ, Real.exp (-(1 - p.1 r) ^ 2 / σ ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
          Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun _ _ ↦
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg σ)
      have hs : |∏ r ∈ S, (-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) *
          Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)| ≤ (2 / σ) ^ S.card := by
        rw [Finset.abs_prod]
        have hle : ∀ t : Finset (Fin d),
            ∏ r ∈ t, |(-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) *
              Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)| ≤ (2 / σ) ^ t.card := fun t ↦ by
          induction t using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ' (2 / σ)]
            exact mul_le_mul (abs_deriv_gaussian_le hσ _) ih
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        exact hle S
      exact (mul_le_mul hsc hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmul_le : |ibpKernelProd σ S p.1 p.2| * |g (fun r ↦ if r ∈ S then p.2 r else 1)| ≤
        (2 / σ) ^ S.card * ‖g‖ :=
      mul_le_mul hk_bd (g.norm_coe_le_norm _) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _)
  have heval_sum (w : EuclideanSpace ℝ (Fin d)) :
      ibpGaussianEval d σ w g * piProdFun φ w = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
        ∫ u : Cube01 d, ibpKernelProd σ S w u * g (fun r ↦ if r ∈ S then u r else 1) *
          piProdFun φ w := by
    simp only [ibpGaussianEval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_assoc, ← integral_mul_const, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [ibpKernelProd_def]; ring
  simp_rw [heval_sum]
  rw [integral_finsetSum Finset.univ fun S _ ↦ (hprod_int_w S).integral_prod_left.const_mul _]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_const_mul, integral_integral_swap (hprod_int_w S)]
  have hterm_u (u : Cube01 d) :
      (-1 : ℝ) ^ S.card * ∫ w : EuclideanSpace ℝ (Fin d),
        ibpKernelProd σ S w u * g (fun r ↦ if r ∈ S then u r else 1) * piProdFun φ w =
      (∏ r : Fin d, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
        else ibpGaussConv σ (φ r) 1) *
        g (fun r ↦ if r ∈ S then u r else 1) := by
    let fac : Fin d → ℝ → ℝ := fun r t ↦
      (if r ∈ S then (-2 * ((u r : ℝ) - t) / σ ^ 2) * Real.exp (-((u r : ℝ) - t) ^ 2 / σ ^ 2)
        else Real.exp (-(1 - t) ^ 2 / σ ^ 2)) * φ r t
    have hfw (w : EuclideanSpace ℝ (Fin d)) :
        ibpKernelProd σ S w u * piProdFun φ w = ∏ r : Fin d, fac r (w r) := by
      rw [ibpKernelProd_def, piProdFun_apply,
        ← Finset.prod_compl_mul_prod S (fun r ↦ φ r (w r))]
      have h1 : (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
          (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
            Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
          ((∏ r ∈ Sᶜ, φ r (w r)) * (∏ r ∈ S, φ r (w r))) =
          (∏ r ∈ Sᶜ, fac r (w r)) * (∏ r ∈ S, fac r (w r)) := by
        have hsc : (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) * (∏ r ∈ Sᶜ, φ r (w r)) =
            ∏ r ∈ Sᶜ, fac r (w r) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_compl] at hr
          simp [fac, hr]
        have hs : (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
              Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) * (∏ r ∈ S, φ r (w r)) =
            ∏ r ∈ S, fac r (w r) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          simp [fac, hr]
        rw [← hsc, ← hs]
        ring
      rw [h1, Finset.prod_compl_mul_prod]
    have heq_w : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ibpKernelProd σ S w u * g (fun r ↦ if r ∈ S then u r else 1) * piProdFun φ w) =
        fun w ↦ g (fun r ↦ if r ∈ S then u r else 1) * ∏ r : Fin d, fac r (w r) := by
      ext w
      rw [← hfw w]
      ring
    rw [heq_w, integral_const_mul]
    have hme := (toEuclidean d).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
    have hmp := volume_preserving_toEuclidean_symm d
    have h_pi : ∫ w : EuclideanSpace ℝ (Fin d), (∏ r : Fin d, fac r (w r)) =
        ∏ r : Fin d, ∫ t : ℝ, fac r t := by
      have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, fac r (w r)) =
          fun w ↦ (fun x : Fin d → ℝ ↦ ∏ r : Fin d, fac r (x r))
            ((toEuclidean d).symm.toHomeomorph w) := by
        ext w
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← toEuclidean_symm_apply d w r]
        rfl
      have hmap_int := hme.integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (g := fun x : Fin d → ℝ ↦ ∏ r : Fin d, fac r (x r))
      rw [heq, ← hmap_int]
      change ∫ x : Fin d → ℝ, ∏ r : Fin d, fac r (x r) ∂(volume.map (toEuclidean d).symm) = _
      rw [hmp.map_eq]
      change ∫ x : Fin d → ℝ, ∏ r : Fin d, fac r (x r)
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = _
      rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ) fac]
    rw [h_pi]
    have hfac_int (r : Fin d) :
        ∫ t : ℝ, fac r t =
          if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ) else ibpGaussConv σ (φ r) 1 := by
      by_cases hr : r ∈ S
      · simp only [fac, hr, ↓reduceIte, ibpGaussConvDeriv_def]
      · simp only [fac, hr, ↓reduceIte, ibpGaussConv_def]
    simp_rw [hfac_int]
    have hneg_prod : (-1 : ℝ) ^ S.card *
        (∏ r : Fin d, if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) =
        ∏ r : Fin d, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1 := by
      rw [← Finset.prod_compl_mul_prod S, ← Finset.prod_compl_mul_prod S]
      have h1 : (∏ r ∈ Sᶜ, if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) =
          ∏ r ∈ Sᶜ, ibpGaussConv σ (φ r) 1 :=
        Finset.prod_congr rfl fun r hr ↦ by rw [Finset.mem_compl] at hr; simp [hr]
      have h2 : (∏ r ∈ Sᶜ, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) =
          ∏ r ∈ Sᶜ, ibpGaussConv σ (φ r) 1 :=
        Finset.prod_congr rfl fun r hr ↦ by rw [Finset.mem_compl] at hr; simp [hr]
      have h3 : (∏ r ∈ S, if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) =
          ∏ r ∈ S, ibpGaussConvDeriv σ (φ r) (u r : ℝ) :=
        Finset.prod_congr rfl fun r hr ↦ by simp [hr]
      have h4 : (∏ r ∈ S, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) =
          (-1 : ℝ) ^ S.card * ∏ r ∈ S, ibpGaussConvDeriv σ (φ r) (u r : ℝ) := by
        calc (∏ r ∈ S, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
            else ibpGaussConv σ (φ r) 1)
            = ∏ r ∈ S, (-1 : ℝ) * ibpGaussConvDeriv σ (φ r) (u r : ℝ) :=
              Finset.prod_congr rfl fun r hr ↦ by simp [hr]
          _ = (-1 : ℝ) ^ S.card * ∏ r ∈ S, ibpGaussConvDeriv σ (φ r) (u r : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, h2, h3, h4]
      ring
    calc (-1 : ℝ) ^ S.card * (g (fun r ↦ if r ∈ S then u r else 1) *
            ∏ r : Fin d, if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ)
              else ibpGaussConv σ (φ r) 1)
        = ((-1 : ℝ) ^ S.card *
            ∏ r : Fin d, if r ∈ S then ibpGaussConvDeriv σ (φ r) (u r : ℝ)
              else ibpGaussConv σ (φ r) 1) *
            g (fun r ↦ if r ∈ S then u r else 1) := by ring
      _ = _ := by rw [hneg_prod]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hterm_u)

private lemma inner_ibpGaussianL2OpCont_indep_marginal_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (φ : Fin d → ℝ → ℝ) (hφ_int : ∀ r : Fin d, Integrable (φ r) volume)
    (hφ_mem : MemLp (piProdFun φ) 2 volume)
    (hanti0 : ∀ w : ℝ, φ ⟨0, by omega⟩ (1 - w) = -φ ⟨0, by omega⟩ w)
    (hanti1 : ∀ w : ℝ, φ ⟨1, by omega⟩ (1 - w) = -φ ⟨1, by omega⟩ w)
    (f : C(Cube01 d, ℝ)) :
    ⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), hφ_mem.toLp (piProdFun φ)⟫_ℝ =
      ⟪ibpGaussianL2OpCont σ hσ f, hφ_mem.toLp (piProdFun φ)⟫_ℝ := by
  let m (i : Fin d) : C(Cube01 d, ℝ) :=
    ⟨fun u ↦ (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i)), by
      have hupd := continuous_update_one i (continuous_apply i)
      have hprod : Continuous (fun u : Cube01 d ↦ ∏ j ∈ Finset.univ.erase i, (u j : ℝ)) := by
        fun_prop
      exact hprod.mul (f.continuous.comp hupd)⟩
  have hsplit : indepBridgeProjCont d f = f - ∑ i : Fin d, m i := by
    ext u
    simp only [indepBridgeProjCont_apply, ContinuousMap.sub_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, m, ContinuousMap.coe_mk]
  rw [hsplit, map_sub, inner_sub_left, map_sum, sum_inner]
  suffices hzero : ∀ i : Fin d,
      ⟪ibpGaussianL2OpCont σ hσ (m i), hφ_mem.toLp (piProdFun φ)⟫_ℝ = 0 by
    simp [hzero]
  intro i
  rw [inner_ibpGaussianL2OpCont_piProd hσ φ hφ_int hφ_mem (m i)]
  refine mul_eq_zero_of_right _ ?_
  let r₀ : Fin d := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hr₀_ne : r₀ ≠ i := by
    dsimp only [r₀]
    split_ifs with h
    · subst h; intro heq; simp [Fin.ext_iff] at heq
    · exact Ne.symm h
  have hr₀_ibp : ∫ t : unitInterval, ibpGaussConvDeriv σ (φ r₀) (t : ℝ) * (t : ℝ) =
      ibpGaussConv σ (φ r₀) 1 := by
    rw [integral_unitInterval_ibpGaussConvDeriv_mul_coe hσ (hφ_int r₀)]
    have h0 : ∫ t : unitInterval, ibpGaussConv σ (φ r₀) (t : ℝ) = 0 := by
      dsimp only [r₀]
      split_ifs
      · exact (ibpGaussConv_antisymm (hφ_int ⟨1, by omega⟩) hanti1).2
      · exact (ibpGaussConv_antisymm (hφ_int ⟨0, by omega⟩) hanti0).2
    rw [h0, sub_zero]
  let term (S : Finset (Fin d)) : ℝ :=
    ∫ u : Cube01 d,
      (∏ r : Fin d, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
        else ibpGaussConv σ (φ r) 1) *
        (m i) (fun r ↦ if r ∈ S then u r else 1)
  have hcancel (S : Finset (Fin d)) (hS : r₀ ∉ S) : term (insert r₀ S) = -term S := by
    let A (T : Finset (Fin d)) (t : unitInterval) : ℝ :=
      if r₀ ∈ T then -ibpGaussConvDeriv σ (φ r₀) (t : ℝ) * (t : ℝ) else ibpGaussConv σ (φ r₀) 1
    let B (T : Finset (Fin d)) (u' : {r : Fin d // r ≠ r₀} → unitInterval) : ℝ :=
      (∏ r : {r : Fin d // r ≠ r₀},
          if r.1 ∈ T then -ibpGaussConvDeriv σ (φ r.1) (u' r : ℝ) else ibpGaussConv σ (φ r.1) 1) *
        ((∏ j ∈ (Finset.univ : Finset {r : Fin d // r ≠ r₀}).filter (fun r ↦ r.1 ≠ i),
            if j.1 ∈ T then (u' j : ℝ) else 1) *
          f (Function.update (1 : Cube01 d) i
            (if i ∈ T then u' ⟨i, hr₀_ne.symm⟩ else 1)))
    have hB_eq (u' : {r : Fin d // r ≠ r₀} → unitInterval) : B (insert r₀ S) u' = B S u' := by
      dsimp only [B]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [r.2]
      · congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [j.2]
        · simp [hr₀_ne.symm]
    have hfactor (T : Finset (Fin d)) (u : Cube01 d) :
        (∏ r : Fin d, if r ∈ T then -ibpGaussConvDeriv σ (φ r) (u r : ℝ)
          else ibpGaussConv σ (φ r) 1) *
          (m i) (fun r ↦ if r ∈ T then u r else 1) =
        A T (u r₀) * B T (fun r : {r : Fin d // r ≠ r₀} ↦ u r.1) := by
      let p1 := fun r : Fin d ↦
        if r ∈ T then -ibpGaussConvDeriv σ (φ r) (u r : ℝ) else ibpGaussConv σ (φ r) 1
      have hp1 : ∏ r : Fin d, p1 r =
          (p1 r₀) * ∏ r : {r : Fin d // r ≠ r₀}, p1 r.1 := by
        rw [← Finset.mul_prod_erase Finset.univ p1 (Finset.mem_univ r₀)]
        congr 1
        exact Finset.prod_subtype (Finset.univ.erase r₀) (p := fun r ↦ r ≠ r₀)
          (fun r ↦ by simp [Finset.mem_erase]) p1
      let q1 := fun j : Fin d ↦ if j ∈ T then (u j : ℝ) else 1
      have hq1 : (∏ j ∈ Finset.univ.erase i, q1 j) =
          q1 r₀ * ∏ j ∈ (Finset.univ : Finset {r : Fin d // r ≠ r₀}).filter (fun r ↦ r.1 ≠ i),
            q1 j.1 := by
        have hr₀_mem : r₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) q1 hr₀_mem]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨j, hj⟩ hjf
          refine ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hjf).2, Finset.mem_univ _⟩⟩, rfl⟩
        · intro _ _; rfl
      have hm_eq : (m i) (fun r ↦ if r ∈ T then u r else 1) =
          (∏ j ∈ Finset.univ.erase i, q1 j) *
            f (Function.update (1 : Cube01 d) i (if i ∈ T then u i else 1)) := by
        simp only [m, ContinuousMap.coe_mk]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          by_cases hjT : j ∈ T <;> simp [q1, hjT]
      rw [hm_eq]
      change (∏ r : Fin d, p1 r) * ((∏ j ∈ Finset.univ.erase i, q1 j) *
          f (Function.update 1 i (if i ∈ T then u i else 1))) = _
      rw [hp1, hq1]
      have hAB : p1 r₀ * q1 r₀ = A T (u r₀) := by
        by_cases hrT : r₀ ∈ T <;> simp [p1, q1, A, hrT, mul_one]
      calc (p1 r₀ * ∏ r : {r : Fin d // r ≠ r₀}, p1 r.1) *
            ((q1 r₀ * ∏ j ∈ (Finset.univ : Finset {r : Fin d // r ≠ r₀}).filter (fun r ↦ r.1 ≠ i),
                q1 j.1) * f (Function.update 1 i (if i ∈ T then u i else 1)))
          = (p1 r₀ * q1 r₀) *
              ((∏ r : {r : Fin d // r ≠ r₀}, p1 r.1) *
                ((∏ j ∈ (Finset.univ : Finset {r : Fin d // r ≠ r₀}).filter (fun r ↦ r.1 ≠ i),
                  q1 j.1) * f (Function.update 1 i (if i ∈ T then u i else 1)))) := by ring
        _ = A T (u r₀) * B T (fun r ↦ u r.1) := by rw [hAB]
    have hsplit_int (T : Finset (Fin d)) :
        term T = (∫ t : unitInterval, A T t) * ∫ u', B T u' := by
      dsimp only [term]
      simp_rw [hfactor T]
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ unitInterval) (fun r ↦ r = r₀)
      have hmp := volume_preserving_piEquivPiSubtypeProd
        (fun _ : Fin d ↦ unitInterval) (fun r ↦ r = r₀)
      let F : ({r : Fin d // r = r₀} → unitInterval) ×
          ({r : Fin d // ¬r = r₀} → unitInterval) → ℝ :=
        fun p ↦ A T (p.1 ⟨r₀, rfl⟩) * B T p.2
      have hF_eq : (fun u : Cube01 d ↦ A T (u r₀) * B T (fun r ↦ u r.1)) = F ∘ e := by
        ext u; rfl
      have hmap_int := e.measurableEmbedding.integral_map
        (μ := (volume : Measure (Cube01 d))) (g := F)
      change ∫ u : Cube01 d, F (e u) ∂(volume : Measure (Cube01 d)) = _
      rw [← hmap_int, hmp.map_eq, Measure.volume_eq_prod]
      have hpm := integral_prod_mul
        (μ := @volume ({r : Fin d // r = r₀} → unitInterval)
          (@MeasureSpace.pi _ (Subtype.fintype fun r ↦ r = r₀) _ _))
        (ν := (volume : Measure ({r : Fin d // ¬r = r₀} → unitInterval)))
        (fun x ↦ A T (x ⟨r₀, rfl⟩)) (fun u' ↦ B T u')
      rw [hpm]
      congr 1
      have hvol_eq : @volume ({r : Fin d // r = r₀} → unitInterval)
          (@MeasureSpace.pi _ (Subtype.fintype fun r ↦ r = r₀) _ _) =
          Measure.pi fun _ : {r : Fin d // r = r₀} ↦ (volume : Measure unitInterval) := by
        rw [Subsingleton.elim (Subtype.fintype fun r ↦ r = r₀) (Fintype.subtypeEq r₀)]
        rfl
      rw [hvol_eq]
      have h1d : (fun x : {r : Fin d // r = r₀} → unitInterval ↦ A T (x ⟨r₀, rfl⟩)) =
          fun x ↦ ∏ r : {r : Fin d // r = r₀}, A T (x r) := by
        ext x
        have : Unique {r : Fin d // r = r₀} := ⟨⟨⟨r₀, rfl⟩⟩, fun ⟨r, hr⟩ ↦ by subst hr; rfl⟩
        rw [Fintype.prod_unique]
        congr 1; exact congrArg x (Subsingleton.elim _ _)
      rw [h1d, integral_fintype_prod_eq_prod]
      have : Unique {r : Fin d // r = r₀} := ⟨⟨⟨r₀, rfl⟩⟩, fun ⟨r, hr⟩ ↦ by subst hr; rfl⟩
      rw [Fintype.prod_unique]
    rw [hsplit_int (insert r₀ S), hsplit_int S]
    have hA_ins : ∫ t : unitInterval, A (insert r₀ S) t = -∫ t : unitInterval, A S t := by
      have heq1 : (fun t : unitInterval ↦ A (insert r₀ S) t) =
          fun t : unitInterval ↦ -(ibpGaussConvDeriv σ (φ r₀) (t : ℝ) * (t : ℝ)) := by
        ext t; simp [A]
      have heq2 : (fun t : unitInterval ↦ A S t) = fun _ ↦ ibpGaussConv σ (φ r₀) 1 := by
        ext t; simp [A, hS]
      rw [heq1, heq2, integral_neg, hr₀_ibp, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hB_ins : ∫ u', B (insert r₀ S) u' = ∫ u', B S u' :=
      integral_congr_ae (ae_of_all _ hB_eq)
    rw [hA_ins, hB_ins, neg_mul]
  change ∑ S : Finset (Fin d), term S = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) ↦ r₀ ∉ S)]
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬r₀ ∉ S), term S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ r₀ ∉ S), (-term S) := by
    refine Finset.sum_bij (fun S hS ↦ S.erase r₀) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS ⊢
      exact Finset.notMem_erase _ _
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS ⊢
      refine ⟨insert r₀ S, Finset.mem_insert_self _ _, Finset.erase_insert hS⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      have h1 := hcancel (S.erase r₀) (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hS] at h1
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma sum_finset_prod_bool_eq {d : ℕ} (H : Fin d → Bool → ℝ) :
    ∑ S : Finset (Fin d), (∏ r : Fin d, H r (decide (r ∈ S))) =
      ∏ r : Fin d, (H r false + H r true) := by
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    { toFun := fun b ↦ Finset.univ.filter (fun r ↦ b r = true)
      invFun := fun S r ↦ decide (r ∈ S)
      left_inv := fun b ↦ by ext r; simp
      right_inv := fun S ↦ by ext r; simp }
  rw [← Equiv.sum_comp e]
  have heq (b : Fin d → Bool) :
      (∏ r : Fin d, H r (decide (r ∈ e b))) = ∏ r : Fin d, H r (b r) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [e]
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun r c ↦ H r c)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

private lemma sum_finset_double_prod_bool_eq {d : ℕ} (H : Fin d → Bool → Bool → ℝ) :
    ∑ S₁ : Finset (Fin d), ∑ S₂ : Finset (Fin d),
        (∏ r : Fin d, H r (decide (r ∈ S₁)) (decide (r ∈ S₂))) =
      ∏ r : Fin d, (H r false false + H r true false + H r false true + H r true true) := by
  let e : (Fin d → Bool × Bool) ≃ Finset (Fin d) × Finset (Fin d) :=
    { toFun := fun b ↦
        (Finset.univ.filter (fun r ↦ (b r).1 = true), Finset.univ.filter (fun r ↦ (b r).2 = true))
      invFun := fun p r ↦ (decide (r ∈ p.1), decide (r ∈ p.2))
      left_inv := fun b ↦ by ext r <;> simp
      right_inv := fun p ↦ by ext r <;> simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  have heq (b : Fin d → Bool × Bool) :
      (∏ r : Fin d, H r (decide (r ∈ (e b).1)) (decide (r ∈ (e b).2))) =
        ∏ r : Fin d, H r (b r).1 (b r).2 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [e]
  simp_rw [heq]
  rw [← Fintype.prod_sum (f := fun r (c : Bool × Bool) ↦ H r c.1 c.2)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

/-- **Wiener isometry on antisymmetric product test functions**: under
`P_W := pinnedBridgeLaw (MultivariateCopula.indep d).unitProbMeasure` (`2 ≤ d`), if `φ` is a
family of coordinatewise `L¹(ℝ)` functions with `piProdFun φ ∈ L²(ℝ^d)` that are antisymmetric
around `1/2` in coordinates `0` and `1`, then
`∫ f, ⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), toLp (piProdFun φ)⟫_ℝ ^ 2 ∂P_W`
equals `(σ * √(π / 2)) ^ (-d) * ∏ r, ∫ t : unitInterval, (ibpGaussConv σ (φ r) t) ^ 2`. -/
theorem integral_sq_inner_ibpGaussianL2OpCont_indep {d : ℕ} (hd : 2 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (φ : Fin d → ℝ → ℝ) (hφ_int : ∀ r : Fin d, Integrable (φ r) volume)
    (hφ_mem : MemLp (piProdFun φ) 2 volume)
    (hanti0 : ∀ w : ℝ, φ ⟨0, by omega⟩ (1 - w) = -φ ⟨0, by omega⟩ w)
    (hanti1 : ∀ w : ℝ, φ ⟨1, by omega⟩ (1 - w) = -φ ⟨1, by omega⟩ w) :
    let _ : NeZero d := ⟨by omega⟩
    let P_W : Measure C(Cube01 d, ℝ) :=
      ((pinnedBridgeLaw ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d))
        (continuous_cubeCdf_indep d)) : Measure C(Cube01 d, ℝ))
    ∫ f : C(Cube01 d, ℝ),
        ⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), hφ_mem.toLp (piProdFun φ)⟫_ℝ ^ 2
        ∂P_W =
      ((Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d) ^ 2 *
        ∏ r : Fin d, ∫ t : unitInterval, (ibpGaussConv σ (φ r) (t : ℝ)) ^ 2 := by
  intro _ P_W
  let μ_ind := (MultivariateCopula.indep d).unitProbMeasure
  let scale : ℝ := (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d
  let coeff (S : Finset (Fin d)) (u : Cube01 d) : ℝ :=
    ∏ r : Fin d, if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ) else ibpGaussConv σ (φ r) 1
  let slice (S : Finset (Fin d)) (u : Cube01 d) : Cube01 d := fun r ↦ if r ∈ S then u r else 1
  have heq_f (f : C(Cube01 d, ℝ)) :
      ⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), hφ_mem.toLp (piProdFun φ)⟫_ℝ =
        scale * ∑ S : Finset (Fin d), ∫ u : Cube01 d, coeff S u * f (slice S u) := by
    rw [inner_ibpGaussianL2OpCont_indep_marginal_eq_zero hd hσ φ hφ_int hφ_mem hanti0 hanti1 f,
      inner_ibpGaussianL2OpCont_piProd hσ φ hφ_int hφ_mem f]
  have hsq_eq (f : C(Cube01 d, ℝ)) :
      ⟪ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f), hφ_mem.toLp (piProdFun φ)⟫_ℝ ^ 2 =
        scale ^ 2 * ∑ S₁ : Finset (Fin d), ∑ S₂ : Finset (Fin d),
          ∫ p : Cube01 d × Cube01 d,
            coeff S₁ p.1 * coeff S₂ p.2 * (f (slice S₁ p.1) * f (slice S₂ p.2)) := by
    rw [heq_f f, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    have hprod := integral_prod_mul
      (μ := (volume : Measure (Cube01 d))) (ν := (volume : Measure (Cube01 d)))
      (fun u ↦ coeff S₁ u * f (slice S₁ u)) (fun v ↦ coeff S₂ v * f (slice S₂ v))
    rw [← hprod]
    refine integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  simp_rw [hsq_eq]
  have hcoeff_cont (S : Finset (Fin d)) : Continuous (coeff S) := by
    refine continuous_finsetProd _ fun r _ ↦ ?_
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte]
      exact ((continuous_ibpGaussConvDeriv hσ (hφ_int r)).neg).comp
        (continuous_subtype_val.comp (continuous_apply r))
    · simp only [hr, ↓reduceIte]; exact continuous_const
  have hint_prod (S₁ S₂ : Finset (Fin d)) :
      Integrable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
        coeff S₁ q.2.1 * coeff S₂ q.2.2 * (q.1 (slice S₁ q.2.1) * q.1 (slice S₂ q.2.2)))
        (P_W.prod (volume.prod volume)) := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Cube01 d)))
      |>.exists_bound_of_continuousOn
      (hcoeff_cont S₁).continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Cube01 d)))
      |>.exists_bound_of_continuousOn
      (hcoeff_cont S₂).continuousOn
    let M : ℝ := max M₁ 0 * max M₂ 0
    have hM0 : 0 ≤ M := by positivity
    have hmeas : AEStronglyMeasurable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
        coeff S₁ q.2.1 * coeff S₂ q.2.2 * (q.1 (slice S₁ q.2.1) * q.1 (slice S₂ q.2.2)))
        (P_W.prod (volume.prod volume)) := by
      have hc1 : Continuous (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          coeff S₁ q.2.1 * coeff S₂ q.2.2) :=
        ((hcoeff_cont S₁).comp (continuous_fst.comp continuous_snd)).mul
          ((hcoeff_cont S₂).comp (continuous_snd.comp continuous_snd))
      have hc2 : Continuous (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          q.1 (slice S₁ q.2.1)) :=
        (continuous_eval_comp (continuous_slice S₁)).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hc3 : Continuous (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          q.1 (slice S₂ q.2.2)) :=
        (continuous_eval_comp (continuous_slice S₂)).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
    have hint_sq (k : Fin 2 → Cube01 d → Cube01 d) (hk : Continuous (k 0)) :
        Integrable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦ (q.1 (k 0 q.2.1)) ^ 2)
          (P_W.prod (volume.prod volume)) := by
      have hmp := lintegral_eval_sq_pinnedBridgeLaw_le_one μ_ind (continuous_cubeCdf_indep d) hk
      have hc_sq : Continuous (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          (q.1 (k 0 q.2.1)) ^ 2) :=
        ((continuous_eval_comp hk).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).pow 2
      refine ⟨hc_sq.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          (‖(q.1 (k 0 q.2.1)) ^ 2‖ₑ : ℝ≥0∞)) =
          fun q ↦ ENNReal.ofReal ((q.1 (k 0 q.2.1)) ^ 2) := by
        ext q; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      change ∫⁻ q, ‖(q.1 (k 0 q.2.1)) ^ 2‖ₑ ∂(P_W.prod (volume.prod volume)) < ∞
      rw [heq]
      have hlint : ∫⁻ q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d),
            ENNReal.ofReal ((q.1 (k 0 q.2.1)) ^ 2) ∂(P_W.prod (volume.prod volume)) =
          ∫⁻ f : C(Cube01 d, ℝ), ENNReal.ofReal (∫ u : Cube01 d, (f (k 0 u)) ^ 2) ∂P_W := by
        have hmeas_q : AEMeasurable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
            ENNReal.ofReal ((q.1 (k 0 q.2.1)) ^ 2)) (P_W.prod (volume.prod volume)) :=
          (ENNReal.continuous_ofReal.comp hc_sq).measurable.aemeasurable
        rw [lintegral_prod _ hmeas_q]
        refine lintegral_congr fun f ↦ ?_
        have hint_u : Integrable (fun u : Cube01 d ↦ (f (k 0 u)) ^ 2) volume :=
          ((f.continuous.comp hk).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _)]
        have hc_u : Continuous (fun p : Cube01 d × Cube01 d ↦ ENNReal.ofReal ((f (k 0 p.1)) ^ 2)) :=
          ENNReal.continuous_ofReal.comp ((f.continuous.comp (hk.comp continuous_fst)).pow 2)
        rw [lintegral_prod _ hc_u.measurable.aemeasurable]
        simp
      rw [hlint]
      exact hmp.trans_lt ENNReal.one_lt_top
    have hsq1 : Integrable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
        (q.1 (slice S₁ q.2.1)) ^ 2) (P_W.prod (volume.prod volume)) :=
      hint_sq (fun _ ↦ slice S₁) (continuous_slice S₁)
    have hsq2 : Integrable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
        (q.1 (slice S₂ q.2.2)) ^ 2) (P_W.prod (volume.prod volume)) := by
      have hmp := lintegral_eval_sq_pinnedBridgeLaw_le_one μ_ind (continuous_cubeCdf_indep d)
        (continuous_slice S₂)
      have hc_sq : Continuous (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          (q.1 (slice S₂ q.2.2)) ^ 2) :=
        ((continuous_eval_comp (continuous_slice S₂)).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).pow 2
      refine ⟨hc_sq.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          (‖(q.1 (slice S₂ q.2.2)) ^ 2‖ₑ : ℝ≥0∞)) =
          fun q ↦ ENNReal.ofReal ((q.1 (slice S₂ q.2.2)) ^ 2) := by
        ext q; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      change ∫⁻ q, ‖(q.1 (slice S₂ q.2.2)) ^ 2‖ₑ ∂(P_W.prod (volume.prod volume)) < ∞
      have hmeas_q2 : AEMeasurable (fun q : C(Cube01 d, ℝ) × (Cube01 d × Cube01 d) ↦
          ENNReal.ofReal ((q.1 (slice S₂ q.2.2)) ^ 2)) (P_W.prod (volume.prod volume)) :=
        (ENNReal.continuous_ofReal.comp hc_sq).measurable.aemeasurable
      rw [heq, lintegral_prod _ hmeas_q2]
      have hinner (f : C(Cube01 d, ℝ)) :
          ∫⁻ p : Cube01 d × Cube01 d, ENNReal.ofReal ((f (slice S₂ p.2)) ^ 2)
              ∂(volume.prod volume) =
            ENNReal.ofReal (∫ v : Cube01 d, (f (slice S₂ v)) ^ 2) := by
        have hint_v : Integrable (fun v : Cube01 d ↦ (f (slice S₂ v)) ^ 2) volume :=
          ((f.continuous.comp (continuous_slice S₂)).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hmeas_v : AEMeasurable (fun p : Cube01 d × Cube01 d ↦
            ENNReal.ofReal ((f (slice S₂ p.2)) ^ 2)) (volume.prod volume) :=
          (ENNReal.continuous_ofReal.comp
            ((f.continuous.comp ((continuous_slice S₂).comp continuous_snd)).pow 2)).measurable
            |>.aemeasurable
        rw [ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ ↦ sq_nonneg _),
          lintegral_prod_symm _ hmeas_v]
        simp only [lintegral_const, measure_univ, mul_one]
      simp_rw [hinner]
      exact hmp.trans_lt ENNReal.one_lt_top
    refine ((hsq1.add hsq2).const_mul M).mono' hmeas (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hc_bd : |coeff S₁ q.2.1| * |coeff S₂ q.2.2| ≤ M :=
      mul_le_mul ((hM₁ q.2.1 (Set.mem_univ _)).trans (le_max_left _ _))
        ((hM₂ q.2.2 (Set.mem_univ _)).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    have hxy : |q.1 (slice S₁ q.2.1)| * |q.1 (slice S₂ q.2.2)| ≤
        (q.1 (slice S₁ q.2.1)) ^ 2 + (q.1 (slice S₂ q.2.2)) ^ 2 := by
      nlinarith [sq_nonneg (|q.1 (slice S₁ q.2.1)| - |q.1 (slice S₂ q.2.2)|),
        sq_abs (q.1 (slice S₁ q.2.1)), sq_abs (q.1 (slice S₂ q.2.2))]
    exact mul_le_mul hc_bd hxy (by positivity) hM0
  have hsum_int_S1 : ∀ S₁ ∈ (Finset.univ : Finset (Finset (Fin d))),
      Integrable (fun f : C(Cube01 d, ℝ) ↦ ∑ S₂ : Finset (Fin d),
        ∫ p : Cube01 d × Cube01 d,
          coeff S₁ p.1 * coeff S₂ p.2 * (f (slice S₁ p.1) * f (slice S₂ p.2))) P_W :=
    fun S₁ _ ↦ integrable_finsetSum Finset.univ fun S₂ _ ↦ (hint_prod S₁ S₂).integral_prod_left
  rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ hsum_int_S1]
  congr 1
  have hinner_sum : ∀ S₁ : Finset (Fin d),
      (∫ f : C(Cube01 d, ℝ), (∑ S₂ : Finset (Fin d),
        ∫ p : Cube01 d × Cube01 d,
          coeff S₁ p.1 * coeff S₂ p.2 * (f (slice S₁ p.1) * f (slice S₂ p.2))) ∂P_W) =
      ∑ S₂ : Finset (Fin d), ∫ f : C(Cube01 d, ℝ), (∫ p : Cube01 d × Cube01 d,
        coeff S₁ p.1 * coeff S₂ p.2 * (f (slice S₁ p.1) * f (slice S₂ p.2))) ∂P_W :=
    fun S₁ ↦ integral_finsetSum Finset.univ fun S₂ _ ↦ (hint_prod S₁ S₂).integral_prod_left
  simp_rw [hinner_sum]
  have hcov (x y : Cube01 d) :
      ∫ f : C(Cube01 d, ℝ), f x * f y ∂P_W =
        (∏ r : Fin d, min (x r : ℝ) (y r : ℝ)) -
          (∏ r : Fin d, (x r : ℝ)) * (∏ r : Fin d, (y r : ℝ)) := by
    have h0x := integral_eval_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d) x
    have h0y := integral_eval_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d) y
    have hcov_eq := covariance_eval_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d) x y
    rw [covariance] at hcov_eq
    simp_rw [h0x, h0y, sub_zero] at hcov_eq
    change ∫ f : C(Cube01 d, ℝ), f x * f y ∂P_W = pinnedBridgeCov (cubeCdf μ_ind) x y at hcov_eq
    rw [hcov_eq, pinnedBridgeCov_def, cubeCdf_indep_eq, cubeCdf_indep_eq, cubeCdf_indep_eq]
    congr 1
  have hswap_term (S₁ S₂ : Finset (Fin d)) :
      (∫ f : C(Cube01 d, ℝ), (∫ p : Cube01 d × Cube01 d,
          coeff S₁ p.1 * coeff S₂ p.2 * (f (slice S₁ p.1) * f (slice S₂ p.2))) ∂P_W) =
        (∫ p : Cube01 d × Cube01 d, coeff S₁ p.1 * coeff S₂ p.2 *
            ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) -
          (∫ u : Cube01 d, coeff S₁ u * ∏ r : Fin d, (slice S₁ u r : ℝ)) *
            (∫ v : Cube01 d, coeff S₂ v * ∏ r : Fin d, (slice S₂ v r : ℝ)) := by
    rw [integral_integral_swap (hint_prod S₁ S₂)]
    have hinner_p (p : Cube01 d × Cube01 d) :
        (∫ f : C(Cube01 d, ℝ), coeff S₁ p.1 * coeff S₂ p.2 *
            (f (slice S₁ p.1) * f (slice S₂ p.2)) ∂P_W) =
          coeff S₁ p.1 * coeff S₂ p.2 *
            (∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) -
            (coeff S₁ p.1 * ∏ r : Fin d, (slice S₁ p.1 r : ℝ)) *
              (coeff S₂ p.2 * ∏ r : Fin d, (slice S₂ p.2 r : ℝ)) := by
      rw [integral_const_mul, hcov (slice S₁ p.1) (slice S₂ p.2)]
      ring
    simp_rw [hinner_p]
    have hiA : Integrable (fun p : Cube01 d × Cube01 d ↦ coeff S₁ p.1 * coeff S₂ p.2 *
        ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ)))
        (volume.prod volume) := by
      have hc : Continuous (fun p : Cube01 d × Cube01 d ↦ coeff S₁ p.1 * coeff S₂ p.2 *
          ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) :=
        ((hcoeff_cont S₁).comp continuous_fst).mul ((hcoeff_cont S₂).comp continuous_snd) |>.mul
          (continuous_finsetProd Finset.univ fun r _ ↦
            (continuous_subtype_val.comp ((continuous_apply r).comp
              ((continuous_slice S₁).comp continuous_fst))).min
              (continuous_subtype_val.comp ((continuous_apply r).comp
                ((continuous_slice S₂).comp continuous_snd))))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiB : Integrable (fun p : Cube01 d × Cube01 d ↦
        (coeff S₁ p.1 * ∏ r : Fin d, (slice S₁ p.1 r : ℝ)) *
          (coeff S₂ p.2 * ∏ r : Fin d, (slice S₂ p.2 r : ℝ)))
        (volume.prod volume) := by
      have hc1 : Continuous (fun u : Cube01 d ↦ coeff S₁ u * ∏ r : Fin d, (slice S₁ u r : ℝ)) :=
        (hcoeff_cont S₁).mul (continuous_finsetProd Finset.univ fun r _ ↦
          continuous_subtype_val.comp ((continuous_apply r).comp (continuous_slice S₁)))
      have hc2 : Continuous (fun v : Cube01 d ↦ coeff S₂ v * ∏ r : Fin d, (slice S₂ v r : ℝ)) :=
        (hcoeff_cont S₂).mul (continuous_finsetProd Finset.univ fun r _ ↦
          continuous_subtype_val.comp ((continuous_apply r).comp (continuous_slice S₂)))
      exact ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.volume_eq_prod, integral_sub hiA hiB]
    congr 1
    exact integral_prod_mul (fun u ↦ coeff S₁ u * ∏ r : Fin d, (slice S₁ u r : ℝ))
      (fun v ↦ coeff S₂ v * ∏ r : Fin d, (slice S₂ v r : ℝ))
  simp_rw [hswap_term]
  have hsum_split :
      ∑ S₁ : Finset (Fin d), ∑ S₂ : Finset (Fin d),
        ((∫ p : Cube01 d × Cube01 d, coeff S₁ p.1 * coeff S₂ p.2 *
            ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) -
          (∫ u : Cube01 d, coeff S₁ u * ∏ r : Fin d, (slice S₁ u r : ℝ)) *
            (∫ v : Cube01 d, coeff S₂ v * ∏ r : Fin d, (slice S₂ v r : ℝ))) =
      (∑ S₁ : Finset (Fin d), ∑ S₂ : Finset (Fin d),
        ∫ p : Cube01 d × Cube01 d, coeff S₁ p.1 * coeff S₂ p.2 *
          ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) -
        (∑ S₁ : Finset (Fin d), ∫ u : Cube01 d, coeff S₁ u * ∏ r : Fin d, (slice S₁ u r : ℝ)) *
          (∑ S₂ : Finset (Fin d),
            ∫ v : Cube01 d, coeff S₂ v * ∏ r : Fin d, (slice S₂ v r : ℝ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hsum_split]
  have h_mean_zero :
      ∑ S : Finset (Fin d), ∫ u : Cube01 d, coeff S u * ∏ r : Fin d, (slice S u r : ℝ) = 0 := by
    let F1 (r : Fin d) (b : Bool) : ℝ :=
      if b then -(∫ a : unitInterval, ibpGaussConvDeriv σ (φ r) (a : ℝ) * (a : ℝ))
      else ibpGaussConv σ (φ r) 1
    have h_u (S : Finset (Fin d)) :
        (∫ u : Cube01 d, coeff S u * ∏ r : Fin d, (slice S u r : ℝ)) =
          ∏ r : Fin d, F1 r (decide (r ∈ S)) := by
      have heq : (fun u : Cube01 d ↦ coeff S u * ∏ r : Fin d, (slice S u r : ℝ)) =
          fun u ↦ ∏ r : Fin d,
            (if r ∈ S then -ibpGaussConvDeriv σ (φ r) (u r : ℝ) * (u r : ℝ)
              else ibpGaussConv σ (φ r) 1) := by
        ext u
        simp only [coeff, slice, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ S <;> simp [hr]
      change ∫ u : Cube01 d, coeff S u * ∏ r : Fin d, (slice S u r : ℝ)
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)) = _
      rw [heq, integral_fintype_prod_eq_prod
        (f := fun r (t : unitInterval) ↦
          if r ∈ S then -ibpGaussConvDeriv σ (φ r) (t : ℝ) * (t : ℝ)
          else ibpGaussConv σ (φ r) 1)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ S
      · simp only [F1, hr, decide_true, ↓reduceIte, neg_mul, integral_neg]
      · simp only [F1, hr, decide_false, Bool.false_eq_true, ↓reduceIte, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
    simp_rw [h_u, sum_finset_prod_bool_eq]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) ?_
    simp only [F1, Bool.false_eq_true, ↓reduceIte]
    rw [integral_unitInterval_ibpGaussConvDeriv_mul_coe hσ (hφ_int ⟨0, by omega⟩),
      (ibpGaussConv_antisymm (hφ_int ⟨0, by omega⟩) hanti0).2, sub_zero, add_neg_cancel]
  rw [h_mean_zero, mul_zero, sub_zero]
  let H (r : Fin d) (b₁ b₂ : Bool) : ℝ :=
    if b₁ then
      if b₂ then ∫ a : unitInterval, ∫ b : unitInterval,
          ibpGaussConvDeriv σ (φ r) (a : ℝ) * ibpGaussConvDeriv σ (φ r) (b : ℝ) *
            min (a : ℝ) (b : ℝ)
      else -(ibpGaussConv σ (φ r) 1 *
        ∫ a : unitInterval, ibpGaussConvDeriv σ (φ r) (a : ℝ) * (a : ℝ))
    else
      if b₂ then -(ibpGaussConv σ (φ r) 1 *
        ∫ b : unitInterval, ibpGaussConvDeriv σ (φ r) (b : ℝ) * (b : ℝ))
      else (ibpGaussConv σ (φ r) 1) ^ 2
  have hterm_prod (S₁ S₂ : Finset (Fin d)) :
      (∫ p : Cube01 d × Cube01 d, coeff S₁ p.1 * coeff S₂ p.2 *
          ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) =
        ∏ r : Fin d, H r (decide (r ∈ S₁)) (decide (r ∈ S₂)) := by
    let K (r : Fin d) (a b : unitInterval) : ℝ :=
      (if r ∈ S₁ then -ibpGaussConvDeriv σ (φ r) (a : ℝ) else ibpGaussConv σ (φ r) 1) *
        (if r ∈ S₂ then -ibpGaussConvDeriv σ (φ r) (b : ℝ) else ibpGaussConv σ (φ r) 1) *
        min (if r ∈ S₁ then (a : ℝ) else 1) (if r ∈ S₂ then (b : ℝ) else 1)
    have hint_uv : Integrable (fun p : Cube01 d × Cube01 d ↦ ∏ r : Fin d, K r (p.1 r) (p.2 r))
        (volume.prod volume) := by
      have hc : Continuous (fun p : Cube01 d × Cube01 d ↦ ∏ r : Fin d, K r (p.1 r) (p.2 r)) := by
        refine continuous_finsetProd Finset.univ fun r _ ↦ ?_
        have hc1 : Continuous (fun p : Cube01 d × Cube01 d ↦
            if r ∈ S₁ then -ibpGaussConvDeriv σ (φ r) (p.1 r : ℝ) else ibpGaussConv σ (φ r) 1) := by
          by_cases hr : r ∈ S₁
          · simp only [hr, ↓reduceIte]
            exact ((continuous_ibpGaussConvDeriv hσ (hφ_int r)).neg).comp
              (continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst))
          · simp only [hr, ↓reduceIte]; exact continuous_const
        have hc2 : Continuous (fun p : Cube01 d × Cube01 d ↦
            if r ∈ S₂ then -ibpGaussConvDeriv σ (φ r) (p.2 r : ℝ) else ibpGaussConv σ (φ r) 1) := by
          by_cases hr : r ∈ S₂
          · simp only [hr, ↓reduceIte]
            exact ((continuous_ibpGaussConvDeriv hσ (hφ_int r)).neg).comp
              (continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd))
          · simp only [hr, ↓reduceIte]; exact continuous_const
        have hc3 : Continuous (fun p : Cube01 d × Cube01 d ↦
            min (if r ∈ S₁ then (p.1 r : ℝ) else 1) (if r ∈ S₂ then (p.2 r : ℝ) else 1)) := by
          refine Continuous.min ?_ ?_
          · by_cases hr : r ∈ S₁
            · simp only [hr, ↓reduceIte]
              exact continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst)
            · simp only [hr, ↓reduceIte]; exact continuous_const
          · by_cases hr : r ∈ S₂
            · simp only [hr, ↓reduceIte]
              exact continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd)
            · simp only [hr, ↓reduceIte]; exact continuous_const
        exact (hc1.mul hc2).mul hc3
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq_p : (fun p : Cube01 d × Cube01 d ↦ coeff S₁ p.1 * coeff S₂ p.2 *
          ∏ r : Fin d, min ((slice S₁ p.1 r : ℝ)) ((slice S₂ p.2 r : ℝ))) =
        fun p ↦ ∏ r : Fin d, K r (p.1 r) (p.2 r) := by
      ext p
      simp only [coeff, slice, K, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂ <;> simp [h1, h2]
    rw [heq_p, Measure.volume_eq_prod, integral_prod _ hint_uv]
    have hinner (u : Cube01 d) :
        (∫ v : Cube01 d, ∏ r : Fin d, K r (u r) (v r)) =
          ∏ r : Fin d, ∫ b : unitInterval, K r (u r) b := by
      change ∫ v : Fin d → unitInterval, ∏ r : Fin d, K r (u r) (v r)
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)) = _
      exact integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ unitInterval)
        (fun r b ↦ K r (u r) b)
    simp_rw [hinner]
    change ∫ u : Fin d → unitInterval, (∏ r : Fin d, ∫ b : unitInterval, K r (u r) b)
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)) = _
    rw [integral_fintype_prod_eq_prod (f := fun r a ↦ ∫ b : unitInterval, K r a b)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂
    · simp only [H, h1, h2, decide_true, ↓reduceIte]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
      simp [K, h1, h2]
    · simp only [H, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      have heq_ab : (fun a : unitInterval ↦ ∫ b : unitInterval, K r a b) =
          fun a : unitInterval ↦
            -(ibpGaussConv σ (φ r) 1 * (ibpGaussConvDeriv σ (φ r) (a : ℝ) * (a : ℝ))) := by
        ext a
        have heqb (b : unitInterval) :
            K r a b =
              -(ibpGaussConv σ (φ r) 1 * (ibpGaussConvDeriv σ (φ r) (a : ℝ) * (a : ℝ))) := by
          simp only [K, h1, h2, ↓reduceIte, min_eq_left (a.2.2)]
          ring
        simp_rw [heqb, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [heq_ab, integral_neg, integral_const_mul]
    · simp only [H, h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      have heq_ab : (fun a : unitInterval ↦ ∫ b : unitInterval, K r a b) =
          fun _ ↦ -(ibpGaussConv σ (φ r) 1 *
            ∫ b : unitInterval, ibpGaussConvDeriv σ (φ r) (b : ℝ) * (b : ℝ)) := by
        ext a
        have heqb (b : unitInterval) :
            K r a b =
              -(ibpGaussConv σ (φ r) 1 * (ibpGaussConvDeriv σ (φ r) (b : ℝ) * (b : ℝ))) := by
          simp only [K, h1, h2, ↓reduceIte, min_eq_right (b.2.2)]
          ring
        simp_rw [heqb, integral_neg, integral_const_mul]
      rw [heq_ab, integral_const, probReal_univ, smul_eq_mul, one_mul]
    · simp only [H, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have heq_ab : (fun a : unitInterval ↦ ∫ b : unitInterval, K r a b) =
          fun _ ↦ (ibpGaussConv σ (φ r) 1) ^ 2 := by
        ext a
        have heqb (b : unitInterval) : K r a b = (ibpGaussConv σ (φ r) 1) ^ 2 := by
          simp [K, h1, h2, sq]
        simp_rw [heqb, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [heq_ab, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hterm_prod, sum_finset_double_prod_bool_eq]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have h_sum : H r false false + H r true false + H r false true + H r true true =
      (ibpGaussConv σ (φ r) 1) ^ 2 -
        2 * ibpGaussConv σ (φ r) 1 *
          (∫ a : unitInterval, ibpGaussConvDeriv σ (φ r) (a : ℝ) * (a : ℝ)) +
        ∫ a : unitInterval, ∫ b : unitInterval,
          ibpGaussConvDeriv σ (φ r) (a : ℝ) * ibpGaussConvDeriv σ (φ r) (b : ℝ) *
            min (a : ℝ) (b : ℝ) := by
    simp only [H, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [h_sum]
  exact oneDim_min_ibp_identity hσ (hφ_int r)

end BridgeIsometry

end ProbabilityTheory
