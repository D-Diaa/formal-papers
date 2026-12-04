module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.TiltMoments
public import PaperLib.Probability.Diffusion.RectifiedFlow.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.Probability.Moments.SecondMomentMatrix
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Multivariate Gaussian Stein Identities and Rectified Flow Score-Error Bounds

This module proves the coordinatewise first-order Gaussian Stein integration-by-parts identity,
the second-moment multivariate Gaussian Stein identity for `⟪z, h z⟫_ℝ ^ 2`, and the conditional
posterior score-error bound for `C²` vector fields under linear Gaussian interpolation
`X_t = t X_1 + (1 - t) Z` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `PaperLib.ProbabilityTheory.integral_coord_mul_stdGaussian`: coordinatewise first-order
  Gaussian Stein identity on `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.ProbabilityTheory.integral_inner_sq_stdGaussian_eq_stein`,
  `PaperLib.ProbabilityTheory.integral_inner_sq_stdGaussian_eq_stein_of_bounded`: second-moment
  multivariate Gaussian Stein vector-field identity.
- `PaperLib.ProbabilityTheory.abs_integral_rectifiedFlow_residual_inner_le`,
  `PaperLib.ProbabilityTheory.abs_integral_rectifiedFlow_residual_inner_le_of_bounded`:
  conditional posterior score-error inequality under `rectifiedFlowLaw P t`.
-/

public section

noncomputable section

open MeasureTheory Real Set Finset
open scoped ENNReal NNReal Gradient InnerProductSpace

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Multivariate Gaussian Stein Vector-Field Second-Moment Identity -/

section MultivariateStein

private lemma measurePreserving_pi_update_inv {d : ℕ} (i : Fin d) :
    let μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
    let μ₂ : Measure ({k : Fin d // k ≠ i} → ℝ) :=
      Measure.pi fun _ : {k : Fin d // k ≠ i} ↦ gaussianReal (0 : ℝ) 1
    let inv : ℝ × ({k : Fin d // k ≠ i} → ℝ) → (Fin d → ℝ) :=
      fun p k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩
    MeasurePreserving inv ((gaussianReal (0 : ℝ) 1).prod μ₂) μ_pi ∧
      MeasurePreserving (fun x : Fin d → ℝ ↦ fun k : {k : Fin d // k ≠ i} ↦ x k.1) μ_pi μ₂ := by
  classical
  intro μ_pi μ₂ inv
  let fwd : (Fin d → ℝ) → ℝ × ({k : Fin d // k ≠ i} → ℝ) := fun x ↦ (x i, fun k ↦ x k.1)
  have hfwd_meas : Measurable fwd :=
    (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1)
  have hinv_meas : Measurable inv := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [inv]
    split_ifs with hk
    · exact measurable_fst
    · exact (measurable_pi_apply (⟨k, hk⟩ : {k : Fin d // k ≠ i})).comp measurable_snd
  have hinv_fwd : ∀ x : Fin d → ℝ, inv (fwd x) = x := by
    intro x; ext k; by_cases hk : k = i <;> simp [inv, fwd, hk]
  have hfwd_inv : ∀ p : ℝ × ({k : Fin d // k ≠ i} → ℝ), fwd (inv p) = p := by
    intro ⟨u, y⟩
    refine Prod.ext ?_ (funext fun ⟨k, hk⟩ ↦ ?_)
    · simp [inv, fwd]
    · simp [inv, fwd, hk]
  have hinv_eq : ((gaussianReal (0 : ℝ) 1).prod μ₂).map inv = μ_pi := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hinv_meas (MeasurableSet.univ_pi hs)]
    have hpre : inv ⁻¹' (Set.univ.pi s) =
        s i ×ˢ Set.univ.pi (fun k : {k : Fin d // k ≠ i} ↦ s k.1) := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, mem_prod, inv]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun ⟨k, hk⟩ ↦ ?_⟩
        simpa [hk] using h k
      · rintro ⟨hu, hy⟩ k
        by_cases hk : k = i
        · subst hk; simpa using hu
        · simpa [hk] using hy ⟨k, hk⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hsub : (∏ k : {k : Fin d // k ≠ i}, (gaussianReal (0 : ℝ) 1) (s k.1)) =
        ∏ j ∈ Finset.univ.erase i, (gaussianReal (0 : ℝ) 1) (s j) := by
      refine (Finset.prod_subtype (Finset.univ.erase i) ?_
        (fun j ↦ (gaussianReal (0 : ℝ) 1) (s j))).symm
      intro j; simp
    rw [hsub, Finset.mul_prod_erase Finset.univ (fun j ↦ (gaussianReal (0 : ℝ) 1) (s j))
      (Finset.mem_univ i)]
  have hinv_mp : MeasurePreserving inv ((gaussianReal (0 : ℝ) 1).prod μ₂) μ_pi :=
    ⟨hinv_meas, hinv_eq⟩
  have hfwd_mp : MeasurePreserving fwd μ_pi ((gaussianReal (0 : ℝ) 1).prod μ₂) := by
    refine ⟨hfwd_meas, ?_⟩
    rw [← hinv_eq, Measure.map_map hfwd_meas hinv_meas]
    have hid : fwd ∘ inv = id := funext hfwd_inv
    rw [hid, Measure.map_id]
  exact ⟨hinv_mp,
    (MeasureTheory.measurePreserving_snd (μ := gaussianReal (0 : ℝ) 1) (ν := μ₂)).comp hfwd_mp⟩

private lemma integral_stdGaussian_update {d : ℕ} (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z, F z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z, (∫ u : ℝ, F (WithLp.toLp 2 (Function.update z.ofLp i u)) ∂(gaussianReal 0 1))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  let μ₂ : Measure ({k : Fin d // k ≠ i} → ℝ) :=
    Measure.pi fun _ : {k : Fin d // k ≠ i} ↦ gaussianReal (0 : ℝ) 1
  let inv : ℝ × ({k : Fin d // k ≠ i} → ℝ) → (Fin d → ℝ) :=
    fun p k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  obtain ⟨hinv_mp, hmp_snd⟩ := measurePreserving_pi_update_inv (d := d) i
  have hinv_eq : ((gaussianReal 0 1).prod μ₂).map inv = μ_pi := hinv_mp.map_eq
  have hmp_snd_eq :
      μ_pi.map (fun x : Fin d → ℝ ↦ fun k : {k : Fin d // k ≠ i} ↦ x k.1) = μ₂ := hmp_snd.map_eq
  have hsymm_eq : ∀ (x : Fin d → ℝ) (u : ℝ),
      inv (u, fun k : {k : Fin d // k ≠ i} ↦ x k.1) = Function.update x i u := by
    intro x u; ext k; by_cases hk : k = i <;> simp [inv, Function.update, hk]
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    WithLp.measurable_toLp 2 _
  let G : (Fin d → ℝ) → ℝ := fun x ↦ F (WithLp.toLp 2 x)
  have hG : Integrable G μ_pi := by
    rw [← map_pi_eq_stdGaussian] at hF
    exact hF.comp_measurable htoLp_meas
  have hG_prod : Integrable (fun p : ℝ × ({k : Fin d // k ≠ i} → ℝ) ↦ G (inv p))
      ((gaussianReal 0 1).prod μ₂) :=
    hinv_mp.integrable_comp_of_integrable hG
  have hF_aesm : AEStronglyMeasurable F
      (μ_pi.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) := by
    rw [map_pi_eq_stdGaussian]; exact hF.aestronglyMeasurable
  have hL : (∫ z, F z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = ∫ x, G x ∂μ_pi := by
    rw [← map_pi_eq_stdGaussian, integral_map htoLp_meas.aemeasurable hF_aesm]
  have hR : (∫ z, (∫ u : ℝ, F (WithLp.toLp 2 (Function.update z.ofLp i u)) ∂(gaussianReal 0 1))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∫ x, (∫ u : ℝ, G (Function.update x i u) ∂(gaussianReal 0 1)) ∂μ_pi := by
    have hmp_ofLp : (μ_pi.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) = μ_pi := by
      rw [Measure.map_map (WithLp.measurable_ofLp 2 _) htoLp_meas]
      have hid : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2 = id := by
        ext x k; rfl
      rw [hid, Measure.map_id]
    have hinner_aesm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ u : ℝ, F (WithLp.toLp 2 (Function.update z.ofLp i u)) ∂(gaussianReal 0 1))
        (μ_pi.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) := by
      have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ u : ℝ, F (WithLp.toLp 2 (Function.update z.ofLp i u)) ∂(gaussianReal 0 1)) =
          (fun y : {k : Fin d // k ≠ i} → ℝ ↦ ∫ u : ℝ, G (inv (u, y)) ∂(gaussianReal 0 1)) ∘
            (fun x : Fin d → ℝ ↦ fun k : {k : Fin d // k ≠ i} ↦ x k.1) ∘ WithLp.ofLp := by
        ext z; simp only [Function.comp_apply, hsymm_eq]; rfl
      rw [hae]
      have h1 : AEStronglyMeasurable
          ((fun y : {k : Fin d // k ≠ i} → ℝ ↦ ∫ u : ℝ, G (inv (u, y)) ∂(gaussianReal 0 1)) ∘
            (fun x : Fin d → ℝ ↦ fun k : {k : Fin d // k ≠ i} ↦ x k.1)) μ_pi :=
        (hmp_snd_eq.symm ▸ hG_prod.integral_prod_right.aestronglyMeasurable).comp_measurable
          hmp_snd.measurable
      exact (hmp_ofLp.symm ▸ h1).comp_measurable (WithLp.measurable_ofLp 2 _)
    rw [← map_pi_eq_stdGaussian, integral_map htoLp_meas.aemeasurable hinner_aesm]
  have h1 : (∫ x, G x ∂μ_pi) = ∫ p, G (inv p) ∂((gaussianReal 0 1).prod μ₂) := by
    rw [← hinv_eq, integral_map hinv_mp.measurable.aemeasurable
      (hinv_eq.symm ▸ hG.aestronglyMeasurable)]
  have h2 : (∫ y, (∫ u : ℝ, G (inv (u, y)) ∂(gaussianReal 0 1)) ∂μ₂) =
      ∫ x, (∫ u : ℝ, G (inv (u, fun k : {k : Fin d // k ≠ i} ↦ x k.1)) ∂(gaussianReal 0 1))
        ∂μ_pi := by
    rw [← hmp_snd_eq, integral_map hmp_snd.measurable.aemeasurable
      (hmp_snd_eq.symm ▸ hG_prod.integral_prod_right.aestronglyMeasurable)]
  rw [hL, hR, h1, integral_prod_symm _ hG_prod, h2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [hsymm_eq]

private lemma integrable_update_ae {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))),
      Integrable (fun u : ℝ ↦ F (WithLp.toLp 2 (Function.update z.ofLp i u)))
        (gaussianReal 0 1) := by
  let μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  let μ₂ : Measure ({k : Fin d // k ≠ i} → ℝ) :=
    Measure.pi fun _ : {k : Fin d // k ≠ i} ↦ gaussianReal (0 : ℝ) 1
  let inv : ℝ × ({k : Fin d // k ≠ i} → ℝ) → (Fin d → ℝ) :=
    fun p k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  obtain ⟨hinv_mp, hmp_snd⟩ := measurePreserving_pi_update_inv (d := d) i
  have hsymm_eq : ∀ (x : Fin d → ℝ) (u : ℝ),
      inv (u, fun k : {k : Fin d // k ≠ i} ↦ x k.1) = Function.update x i u := by
    intro x u; ext k; by_cases hk : k = i <;> simp [inv, Function.update, hk]
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    WithLp.measurable_toLp 2 _
  let G : (Fin d → ℝ) → ℝ := fun x ↦ F (WithLp.toLp 2 x)
  have hG : Integrable G μ_pi := by
    rw [← map_pi_eq_stdGaussian] at hF
    exact hF.comp_measurable htoLp_meas
  have hG_prod : Integrable (fun p : ℝ × ({k : Fin d // k ≠ i} → ℝ) ↦ G (inv p))
      ((gaussianReal 0 1).prod μ₂) :=
    hinv_mp.integrable_comp_of_integrable hG
  have hae₂ : ∀ᵐ y ∂μ₂, Integrable (fun u : ℝ ↦ G (inv (u, y))) (gaussianReal 0 1) :=
    hG_prod.prod_left_ae
  have hae_pi : ∀ᵐ x ∂μ_pi,
      Integrable (fun u : ℝ ↦ G (Function.update x i u)) (gaussianReal 0 1) := by
    filter_upwards [hmp_snd.quasiMeasurePreserving.ae hae₂] with x hx
    simpa only [hsymm_eq] using hx
  have hmp_ofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) μ_pi := by
    refine ⟨WithLp.measurable_ofLp 2 _, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _) htoLp_meas]
    have hid : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2 = id := by
      ext x k; rfl
    rw [hid, Measure.map_id]
  filter_upwards [hmp_ofLp.quasiMeasurePreserving.ae hae_pi] with z hz
  exact hz

/-- Coordinatewise first-order Gaussian Stein integration-by-parts identity on
`EuclideanSpace ℝ (Fin d)`: for any differentiable `φ : EuclideanSpace ℝ (Fin d) → ℝ` with
integrable `z ↦ z i * φ z` and `z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)` under
`stdGaussian`,
`∫ z, z i * φ z ∂(stdGaussian _) = ∫ z, fderiv ℝ φ z (EuclideanSpace.single i 1) ∂(stdGaussian _)`.
-/
theorem integral_coord_mul_stdGaussian {d : ℕ} (i : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ)
    (hint₁ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * φ z)
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hint₂ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ φ z (EuclideanSpace.single i 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * φ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z : EuclideanSpace ℝ (Fin d), fderiv ℝ φ z (EuclideanSpace.single i 1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e_i : E := EuclideanSpace.single i (1 : ℝ)
  have hae₁ := integrable_update_ae i hint₁
  have hae₂ := integrable_update_ae i hint₂
  rw [integral_stdGaussian_update i hint₁, integral_stdGaussian_update i hint₂]
  refine integral_congr_ae ?_
  filter_upwards [hae₁, hae₂] with z hz₁ hz₂
  let z₀ : E := WithLp.toLp 2 (Function.update z.ofLp i 0)
  let g : ℝ → ℝ := fun u ↦ φ (WithLp.toLp 2 (Function.update z.ofLp i u))
  have hupd_eq : ∀ u : ℝ, WithLp.toLp 2 (Function.update z.ofLp i u) = z₀ + u • e_i := by
    intro u
    ext k
    by_cases hk : k = i
    · subst hk
      simp [z₀, e_i, E, Function.update]
    · simp [z₀, e_i, E, Function.update, hk]
  have hcoord : (fun u : ℝ ↦
      (WithLp.toLp 2 (Function.update z.ofLp i u)) i *
        φ (WithLp.toLp 2 (Function.update z.ofLp i u))) = fun u ↦ u * g u :=
    funext fun u ↦ by simp [g]
  have hderiv : ∀ u : ℝ, HasDerivAt g (fderiv ℝ φ (z₀ + u • e_i) e_i) u := by
    intro u
    have hline : HasDerivAt (fun v : ℝ ↦ z₀ + v • e_i) e_i u := by
      simpa using ((hasDerivAt_id u).smul_const e_i).const_add z₀
    have hcomp := (hφ (z₀ + u • e_i)).hasFDerivAt.comp_hasDerivAt u hline
    simpa only [g, hupd_eq, Function.comp_def] using hcomp
  have hg_diff : Differentiable ℝ g := fun u ↦ (hderiv u).differentiableAt
  have hg_deriv_eq : (fun u : ℝ ↦
      fderiv ℝ φ (WithLp.toLp 2 (Function.update z.ofLp i u)) e_i) = deriv g :=
    funext fun u ↦ by rw [(hderiv u).deriv, hupd_eq u]
  rw [hcoord] at hz₁ ⊢
  rw [hg_deriv_eq] at hz₂ ⊢
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff hz₁ hz₂

private lemma inner_gradient_eq_sum_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (v z : EuclideanSpace ℝ (Fin d)) :
    ⟪v, ∇ f z⟫_ℝ = ∑ i : Fin d, v i * fderiv ℝ f z (EuclideanSpace.single i 1) := by
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [real_inner_comm]
  conv_lhs => rw [hv_sum]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right]
  congr 1
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (∇ f z)
    (EuclideanSpace.single i 1) = _
  rw [toDual_gradient]

private lemma norm_single_one_le {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 :=
  (EuclideanSpace.orthonormal_single.norm_eq_one i).le

private lemma memLp_coord_stdGaussian_fin {d : ℕ} (i : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa only [EuclideanSpace.coe_proj] using
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace.proj (𝕜 := ℝ) i) p hp

private lemma holderTriple_four_four_two_fin : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1; norm_num

private lemma stein_pair_identity {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh_diff : Differentiable ℝ h) (hfh_diff : Differentiable ℝ (fderiv ℝ h))
    (hint_hh : ∀ k l : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ h z k * h z l)
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hint_zz_hh : ∀ i j k l : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j * (h z k * h z l))
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hint_z_dh_h : ∀ j i k l : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        z j * (fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ)) k * h z l))
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hint_dh_dh : ∀ i k j l : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ)) k *
          fderiv ℝ h z (EuclideanSpace.single j (1 : ℝ)) l)
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hint_h_ddh : ∀ m i j k : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        h z m * fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) k)
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : Measure E := stdGaussian E
    let e : Fin d → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
    ∫ z : E, z i * (z j * h z i * h z j) ∂γ =
      ∫ z : E,
        ((if j = i then (1 : ℝ) else 0) * h z i * h z j +
          fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j +
          fderiv ℝ h z (e i) i * fderiv ℝ h z (e j) j +
          fderiv ℝ h z (e j) i * fderiv ℝ h z (e i) j +
          h z i * fderiv ℝ (fderiv ℝ h) z (e j) (e i) j) ∂γ := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let e : Fin d → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let φ : E → ℝ := fun z ↦ z j * h z i * h z j
  have hd_proj : ∀ (k : Fin d) (z : E),
      HasFDerivAt (fun y : E ↦ y k) (EuclideanSpace.proj (𝕜 := ℝ) k) z := fun k z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd_coord : ∀ (k : Fin d) (z : E), HasFDerivAt (fun y : E ↦ h y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ h z)) z := fun k z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z (hh_diff z).hasFDerivAt
  have hφ_hasFDeriv : ∀ z : E, HasFDerivAt φ
      ((z j * h z i) • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ h z)) +
        h z j • (z j • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ h z)) +
          h z i • (EuclideanSpace.proj (𝕜 := ℝ) j))) z := fun z ↦
    ((hd_proj j z).fun_mul (hd_coord i z)).fun_mul (hd_coord j z)
  have hφ_diff : Differentiable ℝ φ := fun z ↦ (hφ_hasFDeriv z).differentiableAt
  have hφ_fderiv : ∀ z : E, fderiv ℝ φ z (e i) =
      (if j = i then (1 : ℝ) else 0) * h z i * h z j +
        z j * (fderiv ℝ h z (e i) i * h z j) +
        z j * (h z i * fderiv ℝ h z (e i) j) := by
    intro z
    have hpe : (EuclideanSpace.proj (𝕜 := ℝ) j) (e i) = if j = i then 1 else 0 := by
      simp [e, E]
    rw [(hφ_hasFDeriv z).fderiv]
    simp [hpe]
    split_ifs <;> ring
  have h1 : Integrable (fun z : E ↦ (if j = i then (1 : ℝ) else 0) * h z i * h z j) γ := by
    simpa [mul_assoc] using (hint_hh i j).const_mul (if j = i then (1 : ℝ) else 0)
  have h2 : Integrable (fun z : E ↦ z j * (fderiv ℝ h z (e i) i * h z j)) γ :=
    hint_z_dh_h j i i j
  have h3 : Integrable (fun z : E ↦ z j * (h z i * fderiv ℝ h z (e i) j)) γ :=
    (hint_z_dh_h j i j i).congr (ae_of_all γ fun z ↦ by ring)
  have hφ_int2 : Integrable (fun z : E ↦ fderiv ℝ φ z (e i)) γ := by
    simpa only [hφ_fderiv] using (h1.fun_add h2).fun_add h3
  have hstep1 := integral_coord_mul_stdGaussian i hφ_diff
    (by simpa only [φ, mul_assoc] using hint_zz_hh i j i j) hφ_int2
  let ψ₁ : E → ℝ := fun z ↦ fderiv ℝ h z (e i) i * h z j
  let ψ₂ : E → ℝ := fun z ↦ h z i * fderiv ℝ h z (e i) j
  have hd_dh : ∀ (k : Fin d) (z : E), HasFDerivAt (fun y : E ↦ fderiv ℝ h y (e i) k)
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp
        (ContinuousLinearMap.apply ℝ E (e i))).comp (fderiv ℝ (fderiv ℝ h) z)) z := fun k z ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.apply ℝ E (e i))).hasFDerivAt.comp z (hfh_diff z).hasFDerivAt
  have hψ₁_hasFDeriv : ∀ z : E, HasFDerivAt ψ₁
      (fderiv ℝ h z (e i) i • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ h z)) +
        h z j • (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (ContinuousLinearMap.apply ℝ E (e i))).comp (fderiv ℝ (fderiv ℝ h) z))) z := fun z ↦
    (hd_dh i z).fun_mul (hd_coord j z)
  have hψ₂_hasFDeriv : ∀ z : E, HasFDerivAt ψ₂
      (h z i • (((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.apply ℝ E (e i))).comp (fderiv ℝ (fderiv ℝ h) z)) +
        fderiv ℝ h z (e i) j • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ h z))) z :=
    fun z ↦ (hd_coord i z).fun_mul (hd_dh j z)
  have hψ₁_fderiv : ∀ z : E, fderiv ℝ ψ₁ z (e j) =
      fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j +
        fderiv ℝ h z (e i) i * fderiv ℝ h z (e j) j := fun z ↦ by
    rw [(hψ₁_hasFDeriv z).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hψ₂_fderiv : ∀ z : E, fderiv ℝ ψ₂ z (e j) =
      fderiv ℝ h z (e j) i * fderiv ℝ h z (e i) j +
        h z i * fderiv ℝ (fderiv ℝ h) z (e j) (e i) j := fun z ↦ by
    rw [(hψ₂_hasFDeriv z).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hψ₁_int2 : Integrable (fun z : E ↦ fderiv ℝ ψ₁ z (e j)) γ := by
    have ha : Integrable (fun z : E ↦ fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j) γ :=
      (hint_h_ddh j i j i).congr (ae_of_all γ fun z ↦ mul_comm _ _)
    simpa only [hψ₁_fderiv] using ha.fun_add (hint_dh_dh i i j j)
  have hψ₂_int2 : Integrable (fun z : E ↦ fderiv ℝ ψ₂ z (e j)) γ := by
    simpa only [hψ₂_fderiv] using (hint_dh_dh j i i j).fun_add (hint_h_ddh i i j j)
  have hstep2a : (∫ z : E, z j * ψ₁ z ∂γ) = ∫ z : E, fderiv ℝ ψ₁ z (e j) ∂γ :=
    integral_coord_mul_stdGaussian j (fun z ↦ (hψ₁_hasFDeriv z).differentiableAt) h2 hψ₁_int2
  have hstep2b : (∫ z : E, z j * ψ₂ z ∂γ) = ∫ z : E, fderiv ℝ ψ₂ z (e j) ∂γ :=
    integral_coord_mul_stdGaussian j (fun z ↦ (hψ₂_hasFDeriv z).differentiableAt) h3 hψ₂_int2
  calc ∫ z : E, z i * (z j * h z i * h z j) ∂γ
      = ∫ z : E, z i * φ z ∂γ := by simp only [φ, mul_assoc]
    _ = ∫ z : E, fderiv ℝ φ z (e i) ∂γ := hstep1
    _ = (∫ z : E, (if j = i then (1 : ℝ) else 0) * h z i * h z j ∂γ) +
          (∫ z : E, z j * ψ₁ z ∂γ) + (∫ z : E, z j * ψ₂ z ∂γ) := by
        simp_rw [hφ_fderiv]
        rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2]
    _ = (∫ z : E, (if j = i then (1 : ℝ) else 0) * h z i * h z j ∂γ) +
          (∫ z : E, fderiv ℝ ψ₁ z (e j) ∂γ) + (∫ z : E, fderiv ℝ ψ₂ z (e j) ∂γ) := by
        rw [hstep2a, hstep2b]
    _ = _ := by
        rw [← integral_add h1 hψ₁_int2, ← integral_add (h1.fun_add hψ₁_int2) hψ₂_int2]
        refine integral_congr_ae (ae_of_all γ fun z ↦ ?_)
        dsimp only
        rw [hψ₁_fderiv z, hψ₂_fderiv z]; ring

/-- **Multivariate Gaussian Stein Vector-Field Second-Moment Identity**: for any `C²` vector field
`h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` with `MemLp h 4`, `MemLp (fderiv ℝ h) 4`,
and `MemLp (fderiv ℝ (fderiv ℝ h)) 2` under `stdGaussian`,
`∫ z, ⟪z, h z⟫_ℝ ^ 2 ∂(stdGaussian _) =
∫ z, (‖h z‖ ^ 2 + (∑ i, fderiv ℝ h z (single i 1) i) ^ 2 +
  ∑ i, ∑ j, fderiv ℝ h z (single i 1) j * fderiv ℝ h z (single j 1) i +
  2 * ⟪h z, ∇ (fun y ↦ ∑ i, fderiv ℝ h y (single i 1) i) z⟫_ℝ) ∂(stdGaussian _)`. -/
theorem integral_inner_sq_stdGaussian_eq_stein {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h)
    (hh0 : MemLp h 4 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hh1 : MemLp (fderiv ℝ h) 4 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hh2 : MemLp (fderiv ℝ (fderiv ℝ h)) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, h z⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        (‖h z‖ ^ 2 +
          (∑ i : Fin d, fderiv ℝ h z (EuclideanSpace.single i 1) i) ^ 2 +
          ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ h z (EuclideanSpace.single i 1) j *
              fderiv ℝ h z (EuclideanSpace.single j 1) i +
          2 * ⟪h z, ∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ h y (EuclideanSpace.single i 1) i) z⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let e : Fin d → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have h442 := holderTriple_four_four_two_fin
  have hh_diff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hfh_cont : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) le_rfl
  have hfh_diff : Differentiable ℝ (fderiv ℝ h) := hfh_cont.differentiable one_ne_zero
  have hh0_two : MemLp h 2 γ := hh0.mono_exponent (by norm_num)
  have hh1_two : MemLp (fderiv ℝ h) 2 γ := hh1.mono_exponent (by norm_num)
  have hcoord_h : ∀ k : Fin d, Continuous (fun z : E ↦ h z k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hh_diff.continuous
  have hcoord_dh : ∀ (i k : Fin d), Continuous (fun z : E ↦ fderiv ℝ h z (e i) k) := fun i k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.apply ℝ E (e i))).continuous.comp hfh_diff.continuous
  have hcoord_ddh : ∀ (i j k : Fin d),
      AEStronglyMeasurable (fun z : E ↦ fderiv ℝ (fderiv ℝ h) z (e j) (e i) k) γ := by
    intro i j k
    let L : (E →L[ℝ] (E →L[ℝ] E)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp
        ((ContinuousLinearMap.apply ℝ E (e i)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (e j)))
    exact L.continuous.comp_aestronglyMeasurable hh2.aestronglyMeasurable
  have hbound_h : ∀ (k : Fin d) (z : E), abs (h z k) ≤ ‖h z‖ := fun k z ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h z) k
  have hbound_dh : ∀ (i k : Fin d) (z : E), abs (fderiv ℝ h z (e i) k) ≤ ‖fderiv ℝ h z‖ := by
    intro i k z
    calc abs (fderiv ℝ h z (e i) k) ≤ ‖fderiv ℝ h z (e i)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ h z (e i)) k
      _ ≤ ‖fderiv ℝ h z‖ * ‖e i‖ := (fderiv ℝ h z).le_opNorm (e i)
      _ ≤ ‖fderiv ℝ h z‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_single_one_le i) (norm_nonneg (fderiv ℝ h z))
      _ = ‖fderiv ℝ h z‖ := mul_one _
  have hbound_ddh : ∀ (i j k : Fin d) (z : E),
      abs (fderiv ℝ (fderiv ℝ h) z (e j) (e i) k) ≤ ‖fderiv ℝ (fderiv ℝ h) z‖ := by
    intro i j k z
    calc abs (fderiv ℝ (fderiv ℝ h) z (e j) (e i) k) ≤ ‖fderiv ℝ (fderiv ℝ h) z (e j) (e i)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (fderiv ℝ (fderiv ℝ h) z (e j) (e i)) k
      _ ≤ ‖fderiv ℝ (fderiv ℝ h) z (e j)‖ * ‖e i‖ := (fderiv ℝ (fderiv ℝ h) z (e j)).le_opNorm _
      _ ≤ ‖fderiv ℝ (fderiv ℝ h) z (e j)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_single_one_le i)
            (norm_nonneg (fderiv ℝ (fderiv ℝ h) z (e j)))
      _ = ‖fderiv ℝ (fderiv ℝ h) z (e j)‖ := mul_one _
      _ ≤ ‖fderiv ℝ (fderiv ℝ h) z‖ * ‖e j‖ := (fderiv ℝ (fderiv ℝ h) z).le_opNorm (e j)
      _ ≤ ‖fderiv ℝ (fderiv ℝ h) z‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_single_one_le j) (norm_nonneg (fderiv ℝ (fderiv ℝ h) z))
      _ = ‖fderiv ℝ (fderiv ℝ h) z‖ := mul_one _
  have hint_hh : ∀ k l : Fin d, Integrable (fun z : E ↦ h z k * h z l) γ := fun k l ↦ by
    refine hh0_two.norm.integrable_sq.mono' ((hcoord_h k).mul (hcoord_h l)).aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hbound_h k z) (hbound_h l z) (abs_nonneg _) (norm_nonneg _)
  have hint_zz_hh : ∀ i j k l : Fin d,
      Integrable (fun z : E ↦ z i * z j * (h z k * h z l)) γ := fun i j k l ↦ by
    have hzz : MemLp (fun z : E ↦ z i * z j) 2 γ :=
      (memLp_coord_stdGaussian_fin i 4 (by simp)).mul (memLp_coord_stdGaussian_fin j 4 (by simp))
    have hhh2 : MemLp (fun z : E ↦ ‖h z‖ * ‖h z‖) 2 γ := hh0.norm.mul hh0.norm
    have hcont : Continuous (fun z : E ↦ z i * z j * (h z k * h z l)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).mul ((hcoord_h k).mul (hcoord_h l))
    refine (hzz.norm.integrable_mul hhh2).mono' hcont.aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    change |z i * z j * (h z k * h z l)| ≤ |z i * z j| * (‖h z‖ * ‖h z‖)
    rw [abs_mul, abs_mul (h z k)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hbound_h k z) (hbound_h l z) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hint_z_dh_h : ∀ j i k l : Fin d,
      Integrable (fun z : E ↦ z j * (fderiv ℝ h z (e i) k * h z l)) γ := fun j i k l ↦ by
    have hz : MemLp (fun z : E ↦ z j) 2 γ := memLp_coord_stdGaussian_fin j 2 (by simp)
    have hdhh : MemLp (fun z : E ↦ ‖fderiv ℝ h z‖ * ‖h z‖) 2 γ := hh1.norm.mul hh0.norm
    have hcont : Continuous (fun z : E ↦ z j * (fderiv ℝ h z (e i) k * h z l)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).mul ((hcoord_dh i k).mul (hcoord_h l))
    refine (hz.norm.integrable_mul hdhh).mono' hcont.aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    change |z j * (fderiv ℝ h z (e i) k * h z l)| ≤ |z j| * (‖fderiv ℝ h z‖ * ‖h z‖)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hbound_dh i k z) (hbound_h l z) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hint_dh_dh : ∀ i k j l : Fin d,
      Integrable (fun z : E ↦ fderiv ℝ h z (e i) k * fderiv ℝ h z (e j) l) γ := fun i k j l ↦ by
    refine hh1_two.norm.integrable_sq.mono'
      ((hcoord_dh i k).mul (hcoord_dh j l)).aestronglyMeasurable (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hbound_dh i k z) (hbound_dh j l z) (abs_nonneg _) (norm_nonneg _)
  have hint_h_ddh : ∀ m i j k : Fin d,
      Integrable (fun z : E ↦ h z m * fderiv ℝ (fderiv ℝ h) z (e j) (e i) k) γ := fun m i j k ↦ by
    have hhm : MemLp (fun z : E ↦ h z m) 2 γ :=
      hh0_two.norm.mono' (hcoord_h m).aestronglyMeasurable (ae_of_all γ fun z ↦ by
        rw [Real.norm_eq_abs]; exact hbound_h m z)
    have hdd : MemLp (fun z : E ↦ fderiv ℝ (fderiv ℝ h) z (e j) (e i) k) 2 γ :=
      hh2.norm.mono' (hcoord_ddh i j k) (ae_of_all γ fun z ↦ by
        rw [Real.norm_eq_abs]; exact hbound_ddh i j k z)
    exact hhm.integrable_mul hdd
  have hpair_stein : ∀ i j : Fin d,
      ∫ z : E, z i * (z j * h z i * h z j) ∂γ =
        ∫ z : E,
          ((if j = i then (1 : ℝ) else 0) * h z i * h z j +
            fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j +
            fderiv ℝ h z (e i) i * fderiv ℝ h z (e j) j +
            fderiv ℝ h z (e j) i * fderiv ℝ h z (e i) j +
            h z i * fderiv ℝ (fderiv ℝ h) z (e j) (e i) j) ∂γ :=
    stein_pair_identity hh_diff hfh_diff hint_hh hint_zz_hh hint_z_dh_h hint_dh_dh hint_h_ddh
  let div_h : E → ℝ := fun y ↦ ∑ i : Fin d, fderiv ℝ h y (e i) i
  have hdiv_fderiv : ∀ (z u : E),
      fderiv ℝ div_h z u = ∑ i : Fin d, fderiv ℝ (fderiv ℝ h) z u (e i) i := by
    intro z u
    have hd_term : ∀ i : Fin d, HasFDerivAt (fun y : E ↦ fderiv ℝ h y (e i) i)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (ContinuousLinearMap.apply ℝ E (e i))).comp (fderiv ℝ (fderiv ℝ h) z)) z := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ E (e i))).hasFDerivAt.comp z (hfh_diff z).hasFDerivAt
    rw [(HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i (y : E) ↦ fderiv ℝ h y (e i) i) fun i _ ↦ hd_term i).fderiv]
    simp
  have hpt_lhs : ∀ z : E, ⟪z, h z⟫_ℝ ^ 2 =
      ∑ p : Fin d × Fin d, z p.1 * (z p.2 * h z p.1 * h z p.2) := fun z ↦ by
    rw [Fintype.sum_prod_type, sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [star_trivial]; ring
  have hpt_rhs : ∀ z : E,
      (∑ p : Fin d × Fin d,
        ((if p.2 = p.1 then (1 : ℝ) else 0) * h z p.1 * h z p.2 +
          fderiv ℝ (fderiv ℝ h) z (e p.2) (e p.1) p.1 * h z p.2 +
          fderiv ℝ h z (e p.1) p.1 * fderiv ℝ h z (e p.2) p.2 +
          fderiv ℝ h z (e p.2) p.1 * fderiv ℝ h z (e p.1) p.2 +
          h z p.1 * fderiv ℝ (fderiv ℝ h) z (e p.2) (e p.1) p.2)) =
      (‖h z‖ ^ 2 + (∑ i : Fin d, fderiv ℝ h z (e i) i) ^ 2 +
        ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ h z (e i) j * fderiv ℝ h z (e j) i +
        2 * ⟪h z, ∇ div_h z⟫_ℝ) := by
    intro z
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hterm1 : (∑ i : Fin d, ∑ j : Fin d, (if j = i then (1 : ℝ) else 0) * h z i * h z j) =
        ‖h z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
    have hterm2 : (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ h z (e i) i * fderiv ℝ h z (e j) j) =
        (∑ i : Fin d, fderiv ℝ h z (e i) i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hterm3 : (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ h z (e j) i * fderiv ℝ h z (e i) j) =
        ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ h z (e i) j * fderiv ℝ h z (e j) i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hterm4 : (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j) =
        ⟪h z, ∇ div_h z⟫_ℝ := by
      rw [inner_gradient_eq_sum_fderiv, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hdiv_fderiv z (e j), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hterm5 : (∑ i : Fin d, ∑ j : Fin d, h z i * fderiv ℝ (fderiv ℝ h) z (e j) (e i) j) =
        ⟪h z, ∇ div_h z⟫_ℝ := by
      have hsymm := (hh.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
      rw [inner_gradient_eq_sum_fderiv]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hdiv_fderiv z (e i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm (e j) (e i)]
    rw [hterm1, hterm2, hterm3, hterm4, hterm5]; ring
  simp_rw [hpt_lhs]
  rw [integral_finsetSum _ fun p _ ↦ by simpa only [mul_assoc] using hint_zz_hh p.1 p.2 p.1 p.2]
  have hsum_pair :
      (∑ p : Fin d × Fin d, ∫ z : E, z p.1 * (z p.2 * h z p.1 * h z p.2) ∂γ) =
        ∑ p : Fin d × Fin d, ∫ z : E,
          ((if p.2 = p.1 then (1 : ℝ) else 0) * h z p.1 * h z p.2 +
            fderiv ℝ (fderiv ℝ h) z (e p.2) (e p.1) p.1 * h z p.2 +
            fderiv ℝ h z (e p.1) p.1 * fderiv ℝ h z (e p.2) p.2 +
            fderiv ℝ h z (e p.2) p.1 * fderiv ℝ h z (e p.1) p.2 +
            h z p.1 * fderiv ℝ (fderiv ℝ h) z (e p.2) (e p.1) p.2) ∂γ :=
    Finset.sum_congr rfl fun p _ ↦ hpair_stein p.1 p.2
  rw [hsum_pair, ← integral_finsetSum _ fun ⟨i, j⟩ _ ↦ by
    have h1 : Integrable (fun z : E ↦ (if j = i then (1 : ℝ) else 0) * h z i * h z j) γ := by
      simpa [mul_assoc] using (hint_hh i j).const_mul (if j = i then (1 : ℝ) else 0)
    have h2 : Integrable (fun z : E ↦ fderiv ℝ (fderiv ℝ h) z (e j) (e i) i * h z j) γ :=
      (hint_h_ddh j i j i).congr (ae_of_all γ fun z ↦ mul_comm _ _)
    exact (((h1.fun_add h2).fun_add (hint_dh_dh i i j j)).fun_add
      (hint_dh_dh j i i j)).fun_add (hint_h_ddh i i j j)]
  exact integral_congr_ae (ae_of_all γ hpt_rhs)

/-- Bounded-derivative corollary of
`PaperLib.ProbabilityTheory.integral_inner_sq_stdGaussian_eq_stein`. -/
theorem integral_inner_sq_stdGaussian_eq_stein_of_bounded {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ z, ‖h z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ h z‖ ≤ M₁)
    (hM₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ M₂) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, h z⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        (‖h z‖ ^ 2 +
          (∑ i : Fin d, fderiv ℝ h z (EuclideanSpace.single i 1) i) ^ 2 +
          ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ h z (EuclideanSpace.single i 1) j *
              fderiv ℝ h z (EuclideanSpace.single j 1) i +
          2 * ⟪h z, ∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ h y (EuclideanSpace.single i 1) i) z⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hh1_cont : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) le_rfl
  exact integral_inner_sq_stdGaussian_eq_stein hh
    (MemLp.of_bound hh.continuous.aestronglyMeasurable M₀ (ae_of_all _ hM₀))
    (MemLp.of_bound hh1_cont.continuous.aestronglyMeasurable M₁ (ae_of_all _ hM₁))
    (MemLp.of_bound (hh1_cont.fderiv_right (m := 0) le_rfl).continuous.aestronglyMeasurable
      M₂ (ae_of_all _ hM₂))

end MultivariateStein

/-! ### Section 2: Rectified Flow Conditional Score-Error Bound -/

section RectifiedFlowScoreError

private lemma abs_integral_rectifiedFlow_residual_inner_le_sqrt_prod {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {ε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε_diff : Differentiable ℝ ε)
    (hε0 : MemLp ε 4 (rectifiedFlowLaw P t))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    let μ_X := rectifiedFlowLaw P t
    let μ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ∫ y, y ∂(expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))
    abs (∫ x in A, (1 - t)⁻¹ ^ 2 * ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X) ≤
      (1 - t)⁻¹ * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2
        ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) ^ ((1 : ℝ) / 2) := by
  intro μ_X μ₁
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let κ : Kernel E E := rectifiedFlowPosteriorKernel P t
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hs : 0 < t ^ 2 / (1 - t) ^ 2 := by positivity
  have hκ_eq : ∀ x : E, κ x = expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) :=
    fun x ↦ by
      rw [rectifiedFlowPosteriorKernel_apply,
        rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x]
  have hμ₁_eq : μ₁ = rectifiedFlowCondMean P t := funext fun x ↦ by
    dsimp only [μ₁]
    rw [rectifiedFlowCondMean_def, rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x]
  have hμ₁_cont : Continuous μ₁ := hμ₁_eq ▸ (contDiff_rectifiedFlowCondMean P ht₀ ht₁).continuous
  let G : E × E → ℝ := fun q ↦ ⟪q.1 - t • q.2, ε q.1⟫_ℝ
  have hG_cont : Continuous G := by
    have := hε_diff.continuous
    unfold G; fun_prop
  have hG_abs_cont : Continuous (fun q : E × E ↦ abs (G q)) := continuous_abs.comp hG_cont
  have hpt_eq : ∀ x : E, ⟪x - t • μ₁ x, ε x⟫_ℝ = ∫ y, G (x, y) ∂(κ x) := fun x ↦ by
    have hid_int : Integrable (fun y : E ↦ y) (κ x) := by
      rw [hκ_eq x]; exact integrable_id_expQuadLinearTilt P _ hs
    have hconst_int : Integrable (fun _ : E ↦ x) (κ x) := integrable_const x
    have hsmul_int : Integrable (fun y : E ↦ t • y) (κ x) := hid_int.smul t
    have hsub_int : Integrable (fun y : E ↦ x - t • y) (κ x) := hconst_int.sub hsmul_int
    have hres : x - t • μ₁ x = ∫ y, (x - t • y) ∂(κ x) := by
      rw [integral_sub hconst_int hsmul_int,
        integral_const, probReal_univ, one_smul, integral_smul]
      simp only [μ₁, hκ_eq x]
      rfl
    rw [hres, real_inner_comm]
    change (innerSL ℝ (ε x)) (∫ y, (x - t • y) ∂(κ x)) = _
    rw [← (innerSL ℝ (ε x)).integral_comp_comm hsub_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [G, innerSL_apply_apply, real_inner_comm]
  let φ : E × E → E × E := fun p ↦ (rectifiedFlowInterp t p, p.1)
  have hφ_meas : Measurable φ := (measurable_rectifiedFlowInterp t).prodMk measurable_fst
  have hcompProd : μ_X ⊗ₘ κ = (P.prod γ).map φ :=
    compProd_rectifiedFlowLaw_rectifiedFlowPosteriorKernel_eq P ht₀.le ht₁.le
  have hGφ_abs : ∀ p : E × E,
      abs (G (φ p)) = (1 - t) * abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ := fun p ↦ by
    dsimp only [G, φ]
    rw [rectifiedFlowInterp_def, add_sub_cancel_left, real_inner_smul_left, abs_mul,
      abs_of_pos h1t]
  have hε0_two : MemLp ε 2 μ_X := hε0.mono_exponent (by norm_num)
  have hprod_ε2 : MemLp (fun p : E × E ↦ ε (rectifiedFlowInterp t p)) 2 (P.prod γ) := by
    have h := hε0_two
    rw [show μ_X = (P.prod γ).map (rectifiedFlowInterp t) from rectifiedFlowLaw_def P t] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable
      (measurable_rectifiedFlowInterp t).aemeasurable).mp h
  have hprod_ε4 : MemLp (fun p : E × E ↦ ε (rectifiedFlowInterp t p)) 4 (P.prod γ) := by
    have h := hε0
    rw [rectifiedFlowLaw_def P t] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable
      (measurable_rectifiedFlowInterp t).aemeasurable).mp h
  have hprod_abs_int :
      Integrable (fun p : E × E ↦ abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ) (P.prod γ) := by
    refine ((IsGaussian.memLp_two_id (μ := γ)).comp_snd P).norm.integrable_mul hprod_ε2.norm
      |>.mono' (by have := hε_diff.continuous; fun_prop) (ae_of_all _ fun p ↦ ?_)
    change ‖|⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ|‖ ≤ ‖p.2‖ * ‖ε (rectifiedFlowInterp t p)‖
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_real_inner_le_norm _ _
  have hG_abs_int : Integrable (fun q : E × E ↦ abs (G q)) (μ_X ⊗ₘ κ) := by
    rw [hcompProd, integrable_map_measure hG_abs_cont.aestronglyMeasurable hφ_meas.aemeasurable]
    exact (hprod_abs_int.const_mul (1 - t)).congr (ae_of_all _ fun p ↦ (hGφ_abs p).symm)
  have hG_int : Integrable G (μ_X ⊗ₘ κ) :=
    hG_abs_int.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs])
  have houter_int : Integrable (fun x : E ↦ ∫ y, abs (G (x, y)) ∂(κ x)) μ_X := by
    simpa only [Real.norm_eq_abs] using
      ((Measure.integrable_compProd_iff hG_cont.aestronglyMeasurable).mp hG_int).2
  have hres_int : Integrable (fun x : E ↦ ⟪x - t • μ₁ x, ε x⟫_ℝ) μ_X := by
    have hcont_res : Continuous (fun x : E ↦ ⟪x - t • μ₁ x, ε x⟫_ℝ) := by
      have := hε_diff.continuous
      fun_prop
    refine houter_int.mono' hcont_res.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, hpt_eq x]
    exact abs_integral_le_integral_abs
  have habs_le : abs (∫ x in A, ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X) ≤
      (1 - t) * ∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ) := by
    calc abs (∫ x in A, ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X)
        ≤ ∫ x in A, ‖⟪x - t • μ₁ x, ε x⟫_ℝ‖ ∂μ_X := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in A, (∫ y, abs (G (x, y)) ∂(κ x)) ∂μ_X := by
          refine setIntegral_mono_on hres_int.norm.integrableOn houter_int.integrableOn hA
            fun x _ ↦ ?_
          rw [Real.norm_eq_abs, hpt_eq x]
          exact abs_integral_le_integral_abs
      _ ≤ ∫ x, (∫ y, abs (G (x, y)) ∂(κ x)) ∂μ_X :=
          setIntegral_le_integral houter_int
            (ae_of_all μ_X fun x ↦ integral_nonneg fun y ↦ abs_nonneg _)
      _ = ∫ q, abs (G q) ∂(μ_X ⊗ₘ κ) := (Measure.integral_compProd hG_abs_int).symm
      _ = ∫ p, abs (G (φ p)) ∂(P.prod γ) := by
          rw [hcompProd, integral_map hφ_meas.aemeasurable hG_abs_cont.aestronglyMeasurable]
      _ = (1 - t) * ∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun p ↦ hGφ_abs p)
  have hcs_prod : (∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ)) ≤
      (∫ p : E × E, ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2 ∂(P.prod γ)) ^ ((1 : ℝ) / 2) := by
    have hsnd4 : MemLp (fun p : E × E ↦ p.2) 4 (P.prod γ) :=
      (IsGaussian.memLp_id γ 4 (by simp)).comp_snd P
    have h442 := holderTriple_four_four_two_fin
    have hU_memLp : MemLp (fun p : E × E ↦ abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ) 2
        (P.prod γ) := by
      refine (hsnd4.norm.mul hprod_ε4.norm).mono' (by have := hε_diff.continuous; fun_prop)
        (ae_of_all _ fun p ↦ ?_)
      change ‖|⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ|‖ ≤ ‖p.2‖ * ‖ε (rectifiedFlowInterp t p)‖
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_real_inner_le_norm _ _
    have hvar_nn : 0 ≤ Var[fun p : E × E ↦ abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ; P.prod γ] :=
      variance_nonneg _ _
    rw [variance_eq_sub hU_memLp] at hvar_nn
    have hsq_le : (∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ)) ^ 2 ≤
        ∫ p : E × E, ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2 ∂(P.prod γ) := by
      simpa [sq_abs, rectifiedFlowInterp_def] using hvar_nn
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (integral_nonneg fun p ↦ abs_nonneg _), Real.sqrt_eq_rpow] at hsqrt
  rw [integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc (1 - t)⁻¹ ^ 2 * abs (∫ x in A, ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X)
      ≤ (1 - t)⁻¹ ^ 2 *
          ((1 - t) * ∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ)) :=
        mul_le_mul_of_nonneg_left habs_le (sq_nonneg _)
    _ = (1 - t)⁻¹ * ∫ p : E × E, abs ⟪p.2, ε (rectifiedFlowInterp t p)⟫_ℝ ∂(P.prod γ) := by
        field_simp [h1t.ne']
    _ ≤ (1 - t)⁻¹ *
          (∫ p : E × E, ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2 ∂(P.prod γ)) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hcs_prod (inv_nonneg.mpr h1t.le)

private lemma ae_fibers_memLp_rectifiedFlow {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} {ε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε_diff : Differentiable ℝ ε) (hfε_diff : Differentiable ℝ (fderiv ℝ ε))
    (hε0 : MemLp ε 4 (rectifiedFlowLaw P t))
    (hε1 : MemLp (fderiv ℝ ε) 4 (rectifiedFlowLaw P t))
    (hε2 : MemLp (fderiv ℝ (fderiv ℝ ε)) 2 (rectifiedFlowLaw P t)) :
    ∀ᵐ v ∂P,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ε (t • v + (1 - t) • z)) 4
          (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
        MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ ε (t • v + (1 - t) • z)) 4
          (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (fderiv ℝ ε) (t • v + (1 - t) • z)‖ ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f_t : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    rectifiedFlowInterp t
  have hf_meas : Measurable f_t := measurable_rectifiedFlowInterp t
  have hlaw : rectifiedFlowLaw P t = (P.prod γ).map f_t := rectifiedFlowLaw_def P t
  have hm_ffε : Measurable (fderiv ℝ (fderiv ℝ ε)) := measurable_fderiv ℝ (fderiv ℝ ε)
  have hp1 : Integrable (fun p ↦ ‖ε (f_t p)‖ ^ 4) (P.prod γ) := by
    have hint : Integrable (fun x ↦ ‖ε x‖ ^ 4) ((P.prod γ).map f_t) := by
      rw [← hlaw]; exact hε0.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    exact (integrable_map_measure (hε_diff.continuous.norm.pow 4).aestronglyMeasurable
      hf_meas.aemeasurable).mp hint
  have hp2 : Integrable (fun p ↦ ‖fderiv ℝ ε (f_t p)‖ ^ 4) (P.prod γ) := by
    have hint : Integrable (fun x ↦ ‖fderiv ℝ ε x‖ ^ 4) ((P.prod γ).map f_t) := by
      rw [← hlaw]; exact hε1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    exact (integrable_map_measure (hfε_diff.continuous.norm.pow 4).aestronglyMeasurable
      hf_meas.aemeasurable).mp hint
  have hp3 : Integrable (fun p ↦ ‖fderiv ℝ (fderiv ℝ ε) (f_t p)‖ ^ 2) (P.prod γ) := by
    have hint0 : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ ε) x‖ ^ 2) (rectifiedFlowLaw P t) :=
      (memLp_two_iff_integrable_sq_norm hε2.aestronglyMeasurable).mp hε2
    have hint : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ ε) x‖ ^ 2) ((P.prod γ).map f_t) := by
      rw [← hlaw]; exact hint0
    exact (integrable_map_measure ((hm_ffε.norm.pow_const 2).aestronglyMeasurable)
      hf_meas.aemeasurable).mp hint
  filter_upwards [hp1.prod_right_ae, hp2.prod_right_ae, hp3.prod_right_ae] with v hv1 hv2 hv3
  change Integrable (fun z ↦ ‖ε (f_t (v, z))‖ ^ 4) γ at hv1
  change Integrable (fun z ↦ ‖fderiv ℝ ε (f_t (v, z))‖ ^ 4) γ at hv2
  change Integrable (fun z ↦ ‖fderiv ℝ (fderiv ℝ ε) (f_t (v, z))‖ ^ 2) γ at hv3
  simp only [f_t, rectifiedFlowInterp_def] at hv1 hv2 hv3
  let aff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ t • v + (1 - t) • z
  have haff_cont : Continuous aff := by fun_prop
  refine ⟨?_, ?_, hv3⟩
  · have haesm : AEStronglyMeasurable (fun z ↦ ε (aff z)) γ :=
      (hε_diff.continuous.comp haff_cont).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff haesm (by norm_num) (by simp)]
    simpa [aff] using hv1
  · have haesm : AEStronglyMeasurable (fun z ↦ fderiv ℝ ε (aff z)) γ :=
      (hfε_diff.continuous.comp haff_cont).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff haesm (by norm_num) (by simp)]
    simpa [aff] using hv2

private lemma sqrt_integral_inner_sq_rectifiedFlowInterp_le {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {ε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : ContDiff ℝ 2 ε)
    (hε0 : MemLp ε 4 (rectifiedFlowLaw P t))
    (hε1 : MemLp (fderiv ℝ ε) 4 (rectifiedFlowLaw P t))
    (hε2 : MemLp (fderiv ℝ (fderiv ℝ ε)) 2 (rectifiedFlowLaw P t)) :
    let μ_X := rectifiedFlowLaw P t
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2
        ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) ^ ((1 : ℝ) / 2) ≤
      2 * (∫ x, ‖ε x‖ ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (1 - t) * (∫ x, ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ ε x (EuclideanSpace.single i 1) j) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (1 - t) * (∫ x, (∑ i : Fin d, fderiv ℝ ε x (EuclideanSpace.single i 1) i) ^ 2 ∂μ_X) ^
          ((1 : ℝ) / 2) +
        (1 - t) * (∫ x, ‖∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ ε y (EuclideanSpace.single i 1) i) x‖ ^ 2
          ∂μ_X) ^ ((1 : ℝ) / 2) := by
  intro μ_X
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let e : Fin d → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have h442 := holderTriple_four_four_two_fin
  let f_t : E × E → E := rectifiedFlowInterp t
  have hf_meas : Measurable f_t := measurable_rectifiedFlowInterp t
  have hε_diff : Differentiable ℝ ε := hε.differentiable (by norm_num)
  have hfε_cont : ContDiff ℝ 1 (fderiv ℝ ε) := hε.fderiv_right (m := 1) le_rfl
  have hfε_diff : Differentiable ℝ (fderiv ℝ ε) := hfε_cont.differentiable one_ne_zero
  have hε0_two : MemLp ε 2 μ_X := hε0.mono_exponent (by norm_num)
  have hε1_two : MemLp (fderiv ℝ ε) 2 μ_X := hε1.mono_exponent (by norm_num)
  let div_ε : E → ℝ := fun x ↦ ∑ i : Fin d, fderiv ℝ ε x (e i) i
  have hdiv_diff : Differentiable ℝ div_ε := fun x ↦ by
    have hd_i : ∀ i : Fin d, DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ ε y (e i) i) x := fun i ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ E (e i))).differentiableAt.comp x (hfε_diff x))
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_i i
  have hdiv_fderiv : ∀ (x u : E),
      fderiv ℝ div_ε x u = ∑ i : Fin d, fderiv ℝ (fderiv ℝ ε) x u (e i) i := fun x u ↦ by
    have hd_term : ∀ i : Fin d, HasFDerivAt (fun y : E ↦ fderiv ℝ ε y (e i) i)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (ContinuousLinearMap.apply ℝ E (e i))).comp (fderiv ℝ (fderiv ℝ ε) x)) x := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ E (e i))).hasFDerivAt.comp x (hfε_diff x).hasFDerivAt
    rw [(HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i (y : E) ↦ fderiv ℝ ε y (e i) i) fun i _ ↦ hd_term i).fderiv]
    simp
  let Ψ : E → ℝ := fun x ↦
    ‖ε x‖ ^ 2 + (1 - t) ^ 2 * ((div_ε x) ^ 2 +
      ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i +
      2 * ⟪ε x, ∇ div_ε x⟫_ℝ)
  have hae_fibers := ae_fibers_memLp_rectifiedFlow P hε_diff hfε_diff hε0 hε1 hε2
  have hfiber_eq : ∀ᵐ v ∂P,
      (∫ z : E, ⟪z, ε (t • v + (1 - t) • z)⟫_ℝ ^ 2 ∂γ) =
        ∫ z : E, Ψ (t • v + (1 - t) • z) ∂γ := by
    filter_upwards [hae_fibers] with v ⟨hv0, hv1, hv2⟩
    let aff : E → E := fun z ↦ t • v + (1 - t) • z
    let h_v : E → E := fun z ↦ ε (aff z)
    have hh_v_cont : ContDiff ℝ 2 h_v :=
      hε.comp (contDiff_const.add ((contDiff_const (c := 1 - t)).smul contDiff_id))
    have haff_fderiv : ∀ z : E,
        HasFDerivAt aff ((1 - t) • ContinuousLinearMap.id ℝ E) z := fun z ↦
      ((hasFDerivAt_id z).const_smul (1 - t)).const_add (t • v)
    have hhv_fderiv : ∀ z : E, fderiv ℝ h_v z = (1 - t) • fderiv ℝ ε (aff z) := fun z ↦ by
      have hd : HasFDerivAt h_v
          ((fderiv ℝ ε (aff z)).comp ((1 - t) • ContinuousLinearMap.id ℝ E)) z :=
        (hε_diff (aff z)).hasFDerivAt.comp z (haff_fderiv z)
      rw [hd.fderiv]; ext u; simp
    have hhv_fderiv_fun : fderiv ℝ h_v = fun z ↦ (1 - t) • fderiv ℝ ε (aff z) :=
      funext hhv_fderiv
    have hhv_ffderiv : ∀ (z u w : E),
        fderiv ℝ (fderiv ℝ h_v) z u w = (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ ε) (aff z) u w := by
      intro z u w
      have hd1 : HasFDerivAt (fun y : E ↦ fderiv ℝ ε (aff y))
          ((fderiv ℝ (fderiv ℝ ε) (aff z)).comp ((1 - t) • ContinuousLinearMap.id ℝ E)) z :=
        (hfε_diff (aff z)).hasFDerivAt.comp z (haff_fderiv z)
      have hd2 : HasFDerivAt (fun y : E ↦ (1 - t) • fderiv ℝ ε (aff y))
          ((1 - t) • ((fderiv ℝ (fderiv ℝ ε) (aff z)).comp
            ((1 - t) • ContinuousLinearMap.id ℝ E))) z :=
        hd1.const_smul (1 - t)
      rw [hhv_fderiv_fun, hd2.fderiv]; simp [sq, mul_smul]
    have hhv1 : MemLp (fderiv ℝ h_v) 4 γ := by rw [hhv_fderiv_fun]; exact hv1.const_smul (1 - t)
    have hhv2 : MemLp (fderiv ℝ (fderiv ℝ h_v)) 2 γ := by
      have hm_hv2 : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ h_v)) γ :=
        (measurable_fderiv ℝ (fderiv ℝ h_v)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm_hv2]
      refine (hv2.const_mul ((1 - t) ^ 4)).mono'
        (hm_hv2.norm.pow 2) (ae_of_all γ fun z ↦ ?_)
      have hnorm_le : ‖fderiv ℝ (fderiv ℝ h_v) z‖ ≤
          (1 - t) ^ 2 * ‖fderiv ℝ (fderiv ℝ ε) (aff z)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        rw [hhv_ffderiv z u w, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        calc (1 - t) ^ 2 * ‖fderiv ℝ (fderiv ℝ ε) (aff z) u w‖
            ≤ (1 - t) ^ 2 * (‖fderiv ℝ (fderiv ℝ ε) (aff z) u‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ ε) (aff z) u).le_opNorm w)
                (sq_nonneg _)
          _ ≤ (1 - t) ^ 2 * (‖fderiv ℝ (fderiv ℝ ε) (aff z)‖ * ‖u‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ε) (aff z)).le_opNorm u)
                  (norm_nonneg w))
                (sq_nonneg _)
          _ = (1 - t) ^ 2 * ‖fderiv ℝ (fderiv ℝ ε) (aff z)‖ * ‖u‖ * ‖w‖ := by ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖fderiv ℝ (fderiv ℝ h_v) z‖ ^ 2
          ≤ ((1 - t) ^ 2 * ‖fderiv ℝ (fderiv ℝ ε) (aff z)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = (1 - t) ^ 4 * ‖fderiv ℝ (fderiv ℝ ε) (aff z)‖ ^ 2 := by ring
    rw [integral_inner_sq_stdGaussian_eq_stein hh_v_cont hv0 hhv1 hhv2]
    refine integral_congr_ae (ae_of_all γ fun z ↦ ?_)
    have hsum1 : (∑ i : Fin d, fderiv ℝ h_v z (e i) i) = (1 - t) * div_ε (aff z) := by
      simp [hhv_fderiv, div_ε, E, Finset.mul_sum]
    have hsum2 : (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ h_v z (e i) j * fderiv ℝ h_v z (e j) i) =
        (1 - t) ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ ε (aff z) (e i) j * fderiv ℝ ε (aff z) (e j) i := by
      simp only [hhv_fderiv, smul_apply, E, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hgrad_eq : ⟪h_v z, ∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ h_v y (e i) i) z⟫_ℝ =
        (1 - t) ^ 2 * ⟪ε (aff z), ∇ div_ε (aff z)⟫_ℝ := by
      have hfun_div : (fun y : E ↦ ∑ i : Fin d, fderiv ℝ h_v y (e i) i) =
          fun y : E ↦ (1 - t) * div_ε (aff y) := by
        ext y
        simp [hhv_fderiv, div_ε, E, Finset.mul_sum]
      rw [hfun_div, inner_gradient_eq_sum_fderiv, inner_gradient_eq_sum_fderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_comp : HasFDerivAt (fun y : E ↦ (1 - t) * div_ε (aff y))
          ((1 - t) • ((fderiv ℝ div_ε (aff z)).comp ((1 - t) • ContinuousLinearMap.id ℝ E))) z :=
        ((hdiv_diff (aff z)).hasFDerivAt.comp z (haff_fderiv z)).const_mul (1 - t)
      rw [hd_comp.fderiv]
      simp [h_v]
      ring
    dsimp only [Ψ]
    rw [hsum1, hsum2, hgrad_eq]; ring
  have hint_I1 : Integrable (fun x : E ↦ ‖ε x‖ ^ 2) μ_X := hε0_two.norm.integrable_sq
  have hint_dh_sq : ∀ i j : Fin d, Integrable (fun x : E ↦ (fderiv ℝ ε x (e i) j) ^ 2) μ_X := by
    intro i j
    have hcont_ij : Continuous (fun x : E ↦ (fderiv ℝ ε x (e i) j) ^ 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (ContinuousLinearMap.apply ℝ E (e i))).continuous.comp hfε_diff.continuous).pow 2
    refine hε1_two.norm.integrable_sq.mono' hcont_ij.aestronglyMeasurable
      (ae_of_all μ_X fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : abs (fderiv ℝ ε x (e i) j) ≤ ‖fderiv ℝ ε x‖ := by
      calc abs (fderiv ℝ ε x (e i) j) ≤ ‖fderiv ℝ ε x (e i)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ ε x (e i)) j
        _ ≤ ‖fderiv ℝ ε x‖ * ‖e i‖ := (fderiv ℝ ε x).le_opNorm (e i)
        _ ≤ ‖fderiv ℝ ε x‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_one_le i) (norm_nonneg _)
        _ = ‖fderiv ℝ ε x‖ := mul_one _
    exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle)
  have hint_I2 :
      Integrable (fun x : E ↦ ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2) μ_X :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_dh_sq i j
  have hdiv_memLp : MemLp div_ε 2 μ_X := by
    refine (hε1_two.norm.const_mul (d : ℝ)).mono' hdiv_diff.continuous.aestronglyMeasurable
      (ae_of_all μ_X fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc abs (∑ i : Fin d, fderiv ℝ ε x (e i) i)
        ≤ ∑ i : Fin d, abs (fderiv ℝ ε x (e i) i) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖fderiv ℝ ε x‖ := Finset.sum_le_sum fun i _ ↦ by
          calc abs (fderiv ℝ ε x (e i) i) ≤ ‖fderiv ℝ ε x (e i)‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ ε x (e i)) i
            _ ≤ ‖fderiv ℝ ε x‖ * ‖e i‖ := (fderiv ℝ ε x).le_opNorm (e i)
            _ ≤ ‖fderiv ℝ ε x‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_single_one_le i) (norm_nonneg _)
            _ = ‖fderiv ℝ ε x‖ := mul_one _
      _ = (d : ℝ) * ‖fderiv ℝ ε x‖ := by simp
  have hint_I3 : Integrable (fun x : E ↦ (div_ε x) ^ 2) μ_X := by
    simpa [Real.norm_eq_abs, sq_abs] using hdiv_memLp.norm.integrable_sq
  have hgrad_memLp : MemLp (fun x : E ↦ ∇ div_ε x) 2 μ_X := by
    refine (hε2.norm.const_mul (d : ℝ)).mono'
      (TauCeti.measurable_gradient div_ε).aestronglyMeasurable (ae_of_all μ_X fun x ↦ ?_)
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [hdiv_fderiv x u]
    calc ‖∑ i : Fin d, fderiv ℝ (fderiv ℝ ε) x u (e i) i‖
        ≤ ∑ i : Fin d, ‖fderiv ℝ (fderiv ℝ ε) x u (e i) i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ‖fderiv ℝ (fderiv ℝ ε) x‖ * ‖u‖ := Finset.sum_le_sum fun i _ ↦ by
          calc ‖fderiv ℝ (fderiv ℝ ε) x u (e i) i‖ ≤ ‖fderiv ℝ (fderiv ℝ ε) x u (e i)‖ :=
                PiLp.norm_apply_le _ i
            _ ≤ ‖fderiv ℝ (fderiv ℝ ε) x u‖ * ‖e i‖ := (fderiv ℝ (fderiv ℝ ε) x u).le_opNorm _
            _ ≤ ‖fderiv ℝ (fderiv ℝ ε) x u‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_single_one_le i) (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ ε) x u‖ := mul_one _
            _ ≤ ‖fderiv ℝ (fderiv ℝ ε) x‖ * ‖u‖ := (fderiv ℝ (fderiv ℝ ε) x).le_opNorm u
      _ = (d : ℝ) * ‖fderiv ℝ (fderiv ℝ ε) x‖ * ‖u‖ := by simp [mul_assoc]
  have hint_I4 : Integrable (fun x : E ↦ ‖∇ div_ε x‖ ^ 2) μ_X := hgrad_memLp.norm.integrable_sq
  have hint_cross_dh : Integrable
      (fun x : E ↦ ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i) μ_X := by
    have hcont_cross : Continuous (fun x : E ↦
        ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i) := by
      have := hfε_diff.continuous
      fun_prop
    refine hint_I2.mono' hcont_cross.aestronglyMeasurable (ae_of_all μ_X fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc abs (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i)
        ≤ ∑ i : Fin d, ∑ j : Fin d, abs (fderiv ℝ ε x (e i) j) * abs (fderiv ℝ ε x (e j) i) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          calc abs (∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i)
              ≤ ∑ j : Fin d, abs (fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i) :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin d, abs (fderiv ℝ ε x (e i) j) * abs (fderiv ℝ ε x (e j) i) := by
                simp_rw [abs_mul]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            ((fderiv ℝ ε x (e i) j) ^ 2 + (fderiv ℝ ε x (e j) i) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            nlinarith [sq_nonneg (abs (fderiv ℝ ε x (e i) j) - abs (fderiv ℝ ε x (e j) i)),
              sq_abs (fderiv ℝ ε x (e i) j), sq_abs (fderiv ℝ ε x (e j) i)]
      _ = ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
          have hsym_sum : (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e j) i) ^ 2) =
              ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 := Finset.sum_comm
          rw [hsym_sum]; ring
  have hint_inner_grad : Integrable (fun x : E ↦ 2 * ⟪ε x, ∇ div_ε x⟫_ℝ) μ_X := by
    have hmeas_inner : Measurable (fun x : E ↦ 2 * ⟪ε x, ∇ div_ε x⟫_ℝ) :=
      (continuous_inner.measurable.comp
        (hε_diff.continuous.measurable.prodMk (TauCeti.measurable_gradient div_ε))).const_mul 2
    refine ((hε0_two.norm.integrable_mul hgrad_memLp.norm).const_mul 2).mono'
      hmeas_inner.aestronglyMeasurable (ae_of_all μ_X fun x ↦ ?_)
    change |2 * ⟪ε x, ∇ div_ε x⟫_ℝ| ≤ 2 * (‖ε x‖ * ‖∇ div_ε x‖)
    rw [abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
  have hint_Ψ : Integrable Ψ μ_X :=
    hint_I1.fun_add
      (((hint_I3.fun_add hint_cross_dh).fun_add hint_inner_grad).const_mul ((1 - t) ^ 2))
  have hprod_Ψ : Integrable (fun p : E × E ↦ Ψ (f_t p)) (P.prod γ) := by
    have h := hint_Ψ
    rw [show μ_X = (P.prod γ).map f_t from rectifiedFlowLaw_def P t] at h
    exact (integrable_map_measure h.aestronglyMeasurable hf_meas.aemeasurable).mp h
  have hprod_sq : Integrable (fun p : E × E ↦ ⟪p.2, ε (f_t p)⟫_ℝ ^ 2) (P.prod γ) := by
    have hlaw : μ_X = (P.prod γ).map f_t := rectifiedFlowLaw_def P t
    have hprod_ε4 : MemLp (fun p : E × E ↦ ε (f_t p)) 4 (P.prod γ) :=
      (memLp_map_measure_iff (hlaw ▸ hε0.aestronglyMeasurable) hf_meas.aemeasurable).mp
        (hlaw ▸ hε0)
    have hsnd4 : MemLp (fun p : E × E ↦ p.2) 4 (P.prod γ) :=
      (IsGaussian.memLp_id γ 4 (by simp)).comp_snd P
    have hU : MemLp (fun p : E × E ↦ ⟪p.2, ε (f_t p)⟫_ℝ) 2 (P.prod γ) :=
      (hsnd4.norm.mul hprod_ε4.norm).mono' (by have := hε_diff.continuous; fun_prop)
        (ae_of_all _ fun p ↦ by
          change |⟪p.2, ε (f_t p)⟫_ℝ| ≤ ‖p.2‖ * ‖ε (f_t p)‖
          exact abs_real_inner_le_norm _ _)
    simpa [Real.norm_eq_abs, sq_abs] using hU.norm.integrable_sq
  have hsq_eq_Ψ : (∫ p : E × E, ⟪p.2, ε (f_t p)⟫_ℝ ^ 2 ∂(P.prod γ)) = ∫ x : E, Ψ x ∂μ_X := by
    rw [integral_prod _ hprod_sq]
    have hcong : (∫ v : E, (∫ z : E, ⟪z, ε (f_t (v, z))⟫_ℝ ^ 2 ∂γ) ∂P) =
        ∫ v : E, (∫ z : E, Ψ (f_t (v, z)) ∂γ) ∂P := by
      simp_rw [f_t, rectifiedFlowInterp_def]
      exact integral_congr_ae hfiber_eq
    have hΨ_aesm : AEStronglyMeasurable Ψ ((P.prod γ).map f_t) := by
      rw [← rectifiedFlowLaw_def P t]
      exact hint_Ψ.aestronglyMeasurable
    rw [hcong, ← integral_prod _ hprod_Ψ,
      ← integral_map hf_meas.aemeasurable hΨ_aesm]
    rw [← rectifiedFlowLaw_def]
  let I₁ : ℝ := ∫ x, ‖ε x‖ ^ 2 ∂μ_X
  let I₂ : ℝ := ∫ x, ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 ∂μ_X
  let I₃ : ℝ := ∫ x, (div_ε x) ^ 2 ∂μ_X
  let I₄ : ℝ := ∫ x, ‖∇ div_ε x‖ ^ 2 ∂μ_X
  have hI_nn : 0 ≤ I₁ ∧ 0 ≤ I₂ ∧ 0 ≤ I₃ ∧ 0 ≤ I₄ :=
    ⟨integral_nonneg fun x ↦ sq_nonneg _,
      integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _,
      integral_nonneg fun x ↦ sq_nonneg _, integral_nonneg fun x ↦ sq_nonneg _⟩
  have hΨ_le_Φ : ∀ x : E, Ψ x ≤
      4 * ‖ε x‖ ^ 2 + (1 - t) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2) +
        (1 - t) ^ 2 * (div_ε x) ^ 2 + (1 - t) ^ 2 * ‖∇ div_ε x‖ ^ 2 := by
    intro x
    have h1t_le_one : (1 - t) ^ 2 ≤ 1 := by
      have h1t_lt : 1 - t < 1 := sub_lt_self 1 ht₀
      nlinarith
    have hcs_grad : 2 * ⟪ε x, ∇ div_ε x⟫_ℝ ≤ ‖ε x‖ ^ 2 + ‖∇ div_ε x‖ ^ 2 := by
      have h1 : ⟪ε x, ∇ div_ε x⟫_ℝ ≤ ‖ε x‖ * ‖∇ div_ε x‖ := real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖ε x‖ - ‖∇ div_ε x‖)]
    have hcs_mat : (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i) ≤
        ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 := by
      calc (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i)
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              ((fderiv ℝ ε x (e i) j) ^ 2 + (fderiv ℝ ε x (e j) i) ^ 2) / 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              nlinarith [sq_nonneg (fderiv ℝ ε x (e i) j - fderiv ℝ ε x (e j) i)]
        _ = ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 := by
            simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
            have hsym_sum : (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e j) i) ^ 2) =
                ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2 := Finset.sum_comm
            rw [hsym_sum]; ring
    have hgrad_part : (1 - t) ^ 2 * (2 * ⟪ε x, ∇ div_ε x⟫_ℝ) ≤
        3 * ‖ε x‖ ^ 2 + (1 - t) ^ 2 * ‖∇ div_ε x‖ ^ 2 := by
      have h1 : (1 - t) ^ 2 * (2 * ⟪ε x, ∇ div_ε x⟫_ℝ) ≤
          (1 - t) ^ 2 * (‖ε x‖ ^ 2 + ‖∇ div_ε x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_grad (sq_nonneg _)
      have h2 : (1 - t) ^ 2 * ‖ε x‖ ^ 2 ≤ 3 * ‖ε x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (h1t_le_one.trans (by norm_num)) (sq_nonneg _)
      linarith
    have hmat_part : (1 - t) ^ 2 *
        (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ ε x (e i) j * fderiv ℝ ε x (e j) i) ≤
        (1 - t) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs_mat (sq_nonneg _)
    dsimp only [Ψ]
    linarith
  have hΨ_int_le : (∫ x, Ψ x ∂μ_X) ≤
      4 * I₁ + (1 - t) ^ 2 * I₂ + (1 - t) ^ 2 * I₃ + (1 - t) ^ 2 * I₄ := by
    let f1 : E → ℝ := fun x ↦ 4 * ‖ε x‖ ^ 2
    let f2 : E → ℝ := fun x ↦ (1 - t) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ ε x (e i) j) ^ 2
    let f3 : E → ℝ := fun x ↦ (1 - t) ^ 2 * (div_ε x) ^ 2
    let f4 : E → ℝ := fun x ↦ (1 - t) ^ 2 * ‖∇ div_ε x‖ ^ 2
    have hi1 : Integrable f1 μ_X := hint_I1.const_mul 4
    have hi2 : Integrable f2 μ_X := hint_I2.const_mul ((1 - t) ^ 2)
    have hi3 : Integrable f3 μ_X := hint_I3.const_mul ((1 - t) ^ 2)
    have hi4 : Integrable f4 μ_X := hint_I4.const_mul ((1 - t) ^ 2)
    have hint_Φ : Integrable (fun x : E ↦ f1 x + f2 x + f3 x + f4 x) μ_X :=
      ((hi1.fun_add hi2).fun_add hi3).fun_add hi4
    refine (integral_mono hint_Ψ hint_Φ hΨ_le_Φ).trans_eq ?_
    change ∫ x : E, ((f1 x + f2 x + f3 x) + f4 x) ∂μ_X = _
    rw [integral_add ((hi1.fun_add hi2).fun_add hi3) hi4, integral_add (hi1.fun_add hi2) hi3,
      integral_add hi1 hi2]
    simp only [f1, f2, f3, f4, integral_const_mul, I₁, I₂, I₃, I₄]
    rfl
  have hsqrt_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := by
    intro a b ha hb
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hsq_eq : (∫ p : E × E, ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2 ∂(P.prod γ)) =
      ∫ x : E, Ψ x ∂μ_X := by
    simpa only [f_t, rectifiedFlowInterp_def] using hsq_eq_Ψ
  rw [hsq_eq, ← Real.sqrt_eq_rpow]
  rcases hI_nn with ⟨h1, h2, h3, h4⟩
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  calc √(∫ x, Ψ x ∂μ_X)
      ≤ √(4 * I₁ + (1 - t) ^ 2 * I₂ + (1 - t) ^ 2 * I₃ + (1 - t) ^ 2 * I₄) :=
        Real.sqrt_le_sqrt hΨ_int_le
    _ ≤ √(4 * I₁ + (1 - t) ^ 2 * I₂ + (1 - t) ^ 2 * I₃) + √((1 - t) ^ 2 * I₄) :=
        hsqrt_add (by positivity) (by positivity)
    _ ≤ √(4 * I₁ + (1 - t) ^ 2 * I₂) + √((1 - t) ^ 2 * I₃) + √((1 - t) ^ 2 * I₄) := by
        gcongr; exact hsqrt_add (by positivity) (by positivity)
    _ ≤ √(4 * I₁) + √((1 - t) ^ 2 * I₂) + √((1 - t) ^ 2 * I₃) + √((1 - t) ^ 2 * I₄) := by
        gcongr; exact hsqrt_add (by positivity) (by positivity)
    _ = 2 * I₁ ^ ((1 : ℝ) / 2) + (1 - t) * I₂ ^ ((1 : ℝ) / 2) +
          (1 - t) * I₃ ^ ((1 : ℝ) / 2) + (1 - t) * I₄ ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num) I₁, hsqrt4,
          Real.sqrt_mul (sq_nonneg _) I₂, Real.sqrt_mul (sq_nonneg _) I₃,
          Real.sqrt_mul (sq_nonneg _) I₄, Real.sqrt_sq h1t.le,
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- **Rectified Flow Conditional Score-Error Bound**: for `t ∈ (0, 1)`, any probability measure `P`
on `EuclideanSpace ℝ (Fin d)`, `μ_X := rectifiedFlowLaw P t`, posterior mean
`μ₁(x) := ∫ y, y ∂(expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))`,
any `C²` vector field `ε` with `MemLp ε 4 μ_X`, `MemLp (fderiv ℝ ε) 4 μ_X`, and
`MemLp (fderiv ℝ (fderiv ℝ ε)) 2 μ_X`, and any measurable set `A`:
`abs (∫ x in A, (1 - t)⁻¹ ^ 2 * ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X) ≤
2 * (∫ x, ‖ε x‖ ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) / (1 - t) +
(∫ x, ∑ i, ∑ j, (fderiv ℝ ε x (EuclideanSpace.single i 1) j) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
(∫ x, (∑ i, fderiv ℝ ε x (EuclideanSpace.single i 1) i) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
(∫ x, ‖∇ (fun y ↦ ∑ i, fderiv ℝ ε y (EuclideanSpace.single i 1) i) x‖ ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2)`.
-/
theorem abs_integral_rectifiedFlow_residual_inner_le {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {ε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : ContDiff ℝ 2 ε)
    (hε0 : MemLp ε 4 (rectifiedFlowLaw P t))
    (hε1 : MemLp (fderiv ℝ ε) 4 (rectifiedFlowLaw P t))
    (hε2 : MemLp (fderiv ℝ (fderiv ℝ ε)) 2 (rectifiedFlowLaw P t))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    let μ_X := rectifiedFlowLaw P t
    let μ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ∫ y, y ∂(expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))
    abs (∫ x in A, (1 - t)⁻¹ ^ 2 * ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X) ≤
      2 * (∫ x, ‖ε x‖ ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) / (1 - t) +
        (∫ x, ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ ε x (EuclideanSpace.single i 1) j) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (∫ x, (∑ i : Fin d, fderiv ℝ ε x (EuclideanSpace.single i 1) i) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (∫ x, ‖∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ ε y (EuclideanSpace.single i 1) i) x‖ ^ 2 ∂μ_X) ^
          ((1 : ℝ) / 2) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hcs := abs_integral_rectifiedFlow_residual_inner_le_sqrt_prod P ht₀ ht₁
    (hε.differentiable (by norm_num)) hε0 hA
  have hstein := sqrt_integral_inner_sq_rectifiedFlowInterp_le P ht₀ ht₁ hε hε0 hε1 hε2
  calc abs (∫ x in A, (1 - t)⁻¹ ^ 2 * ⟪x - t •
          (∫ y, y ∂expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2)), ε x⟫_ℝ
          ∂(rectifiedFlowLaw P t))
      ≤ (1 - t)⁻¹ * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ⟪p.2, ε (t • p.1 + (1 - t) • p.2)⟫_ℝ ^ 2
          ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) ^ ((1 : ℝ) / 2) := hcs
    _ ≤ (1 - t)⁻¹ * _ := mul_le_mul_of_nonneg_left hstein (inv_nonneg.mpr h1t.le)
    _ = _ := by field_simp [h1t.ne']

/-- Bounded-derivative corollary of
`PaperLib.ProbabilityTheory.abs_integral_rectifiedFlow_residual_inner_le`. -/
theorem abs_integral_rectifiedFlow_residual_inner_le_of_bounded {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {ε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : ContDiff ℝ 2 ε)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ x, ‖ε x‖ ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ ε x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ ε) x‖ ≤ M₂)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    let μ_X := rectifiedFlowLaw P t
    let μ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ∫ y, y ∂(expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))
    abs (∫ x in A, (1 - t)⁻¹ ^ 2 * ⟪x - t • μ₁ x, ε x⟫_ℝ ∂μ_X) ≤
      2 * (∫ x, ‖ε x‖ ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) / (1 - t) +
        (∫ x, ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ ε x (EuclideanSpace.single i 1) j) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (∫ x, (∑ i : Fin d, fderiv ℝ ε x (EuclideanSpace.single i 1) i) ^ 2 ∂μ_X) ^ ((1 : ℝ) / 2) +
        (∫ x, ‖∇ (fun y ↦ ∑ i : Fin d, fderiv ℝ ε y (EuclideanSpace.single i 1) i) x‖ ^ 2 ∂μ_X) ^
          ((1 : ℝ) / 2) := by
  have hfε_cont : ContDiff ℝ 1 (fderiv ℝ ε) := hε.fderiv_right (m := 1) le_rfl
  exact abs_integral_rectifiedFlow_residual_inner_le P ht₀ ht₁ hε
    (MemLp.of_bound hε.continuous.aestronglyMeasurable M₀ (ae_of_all _ hM₀))
    (MemLp.of_bound hfε_cont.continuous.aestronglyMeasurable M₁ (ae_of_all _ hM₁))
    (MemLp.of_bound (hfε_cont.fderiv_right (m := 0) le_rfl).continuous.aestronglyMeasurable
      M₂ (ae_of_all _ hM₂)) hA

end RectifiedFlowScoreError

/-! ### Section 3: Non-Vacuity Witness -/

section NonVacuityWitnesses

/-- Linear vector-field witness `h(z) = z` for `integral_inner_sq_stdGaussian_eq_stein`,
verifying `E[‖Z‖⁴] = d² + 2d = d + d² + d + 0` (and `= 3` when `d = 1`). -/
private theorem integral_inner_sq_stdGaussian_id_witness (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, id z⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
  have hid : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, id z⟫_ℝ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4 := by
    ext z; simp only [id_eq, real_inner_self_eq_norm_sq]; ring
  rw [hid, integral_norm_pow_four_stdGaussian]
  simp [Fintype.card_fin]

end NonVacuityWitnesses

end PaperLib.ProbabilityTheory

end
