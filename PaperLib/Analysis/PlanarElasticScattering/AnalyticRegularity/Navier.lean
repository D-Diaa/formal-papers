module

public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.WeberMeanValue
public import PaperLib.Analysis.PlanarElasticScattering.RigidCovariance

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Petrowsky Analytic Regularity and Unique Continuation for Weak Planar Navier–Lamé Solutions

Unconditional (under standard Lean axioms) interior real-analyticity and unique continuation for
distributional
solutions of the constant-coefficient planar Navier–Lamé system `L_{λ,μ} u + c u = 0` on open
subsets `Ω ⊆ EuclideanSpace ℝ (Fin 2)` under strong ellipticity (`IsPlanarStronglyElliptic lam mu`,
i.e. `0 < μ` and `0 < λ + 2 μ`):
- Smooth mollification of weak Navier–Lamé solutions via normalized shrinking bumps, yielding
  smooth classical solutions on interior balls converging in `L¹` and almost everywhere.
- Unconditional local real-analyticity across all parameter regimes: `λ + μ = 0` (reduction to
  componentwise `IsWeakHelmholtzOn`), `c = 0` (biharmonic two-radius disk mean-value inversion and
  weak Poisson slice lift `analyticOnNhd_of_weak_laplacian_eq_harmonic`), and `c ≠ 0 ∧ λ + μ ≠ 0`
  (Helmholtz–Lamé splitting and two-radius Weber disk mean-value inversion).
- Global gluing to an analytic classical representative, continuous regularity, unique continuation
  on preconnected open sets, and constant-density `IsWeakKupradzeOn` specializations.

## Main declarations

- `Elasticity.IsWeakConstNavierEqOn.exists_analyticOnNhd_ae_eq`,
  `Elasticity.IsWeakConstNavierEqOn.analyticOnNhd`,
  `Elasticity.IsWeakConstNavierEqOn.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball`,
  `Elasticity.IsWeakConstNavierEqOn.eqOn_zero_of_isPreconnected_of_eqOn_zero_ball`
- `Elasticity.IsWeakKupradzeOn.exists_analyticOnNhd_ae_eq`,
  `Elasticity.IsWeakKupradzeOn.analyticOnNhd`,
  `Elasticity.IsWeakKupradzeOn.eqOn_zero_of_isPreconnected_of_eqOn_zero_ball`
-/

@[expose] public section

namespace Elasticity

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace Topology
open scoped ContDiff Convolution Distributions

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev C₂ := EuclideanSpace ℂ (Fin 2)

/-! ### Private Differential, Mollification, and Average-Convergence Helpers -/
section PrivateHelpers

private noncomputable def cProj (i : Fin 2) : C₂ →L[ℝ] ℂ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i

private lemma contDiff_planarPartial {n : ℕ∞ω} (m : ℕ∞ω) {f : E₂ → ℂ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) (j : Fin 2) : ContDiff ℝ m (planarPartial j f) :=
  (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp (hf.fderiv_right hmn)

private lemma contDiff_planarDiv {n : ℕ∞ω} (m : ℕ∞ω) {u : E₂ → C₂} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (planarDiv u) := by
  rw [funext (planarDiv_def u)]
  exact (contDiff_planarPartial m ((cProj 0).contDiff.comp hu) hmn 0).add
    (contDiff_planarPartial m ((cProj 1).contDiff.comp hu) hmn 1)

private lemma contDiff_planarCurl {n : ℕ∞ω} (m : ℕ∞ω) {u : E₂ → C₂} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (planarCurl u) := by
  rw [funext (planarCurl_def u)]
  exact (contDiff_planarPartial m ((cProj 1).contDiff.comp hu) hmn 0).sub
    (contDiff_planarPartial m ((cProj 0).contDiff.comp hu) hmn 1)

private lemma contDiff_planarVecMk {n : ℕ∞ω} {g₀ g₁ : E₂ → ℂ}
    (h₀ : ContDiff ℝ n g₀) (h₁ : ContDiff ℝ n g₁) :
    ContDiff ℝ n (fun y ↦ planarVecMk (g₀ y) (g₁ y)) := by
  rw [show (fun y ↦ planarVecMk (g₀ y) (g₁ y)) =
      fun y ↦ g₀ y • planarVecMk 1 0 + g₁ y • planarVecMk 0 1 from
    funext fun _ ↦ euclideanFinTwo_ext (by simp) (by simp)]
  exact (h₀.smul contDiff_const).add (h₁.smul contDiff_const)

private lemma contDiff_planarGrad {n : ℕ∞ω} (m : ℕ∞ω) {f : E₂ → ℂ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (planarGrad f) := by
  rw [funext (planarGrad_def f)]
  exact contDiff_planarVecMk (contDiff_planarPartial m hf hmn 0) (contDiff_planarPartial m hf hmn 1)

private lemma contDiff_planarRotGrad {n : ℕ∞ω} (m : ℕ∞ω) {f : E₂ → ℂ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (planarRotGrad f) := by
  rw [funext (planarRotGrad_def f)]
  exact contDiff_planarVecMk (contDiff_planarPartial m hf hmn 1)
    (contDiff_planarPartial m hf hmn 0).neg

private lemma laplacian_eq_planarVecLaplacian {u : E₂ → C₂} {x : E₂} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = planarVecLaplacian u x := by
  have h : ∀ i : Fin 2, Δ u x i = planarScalarLaplacian (fun y ↦ u y i) x := fun i ↦ by
    rw [← laplacian_eq_planarScalarLaplacian (hu.coord i)]
    exact (hu.laplacian_CLM_comp_left (l := cProj i)).symm
  exact euclideanFinTwo_ext (by rw [h 0, planarVecLaplacian_apply])
    (by rw [h 1, planarVecLaplacian_apply])

private lemma planarPartial_planarScalarLaplacian {f : E₂ → ℂ} {x : E₂} (hf : ContDiffAt ℝ 3 f x)
    (i : Fin 2) : planarPartial i (planarScalarLaplacian f) x =
      planarScalarLaplacian (planarPartial i f) x := by
  have h1 : ∀ j : Fin 2, ContDiffAt ℝ 2 (planarPartial j f) x := fun j ↦
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.contDiffAt.comp x
      (hf.fderiv_right (m := 2) (by norm_num))
  have hd := fun j ↦ (h1 j).differentiableAt_planarPartial j
  have hcomm : ∀ j : Fin 2, planarPartial i (planarPartial j (planarPartial j f)) x =
      planarPartial j (planarPartial j (planarPartial i f)) x := fun j ↦ by
    have hev : planarPartial j (planarPartial i f) =ᶠ[𝓝 x] planarPartial i (planarPartial j f) :=
      (hf.eventually (by simp : (3 : ℕ∞ω) ≠ ∞)).mono fun _ hy ↦
        (hy.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).planarPartial_comm_gen j i
    rw [planarPartial_congr_nhds j hev, (h1 j).planarPartial_comm_gen i j]
  rw [funext (planarScalarLaplacian_def f), planarPartial_add i (hd 0) (hd 1),
    hcomm 0, hcomm 1, planarScalarLaplacian_def]

private lemma planarScalarLaplacian_const_mul (α : ℂ) (f : E₂ → ℂ) (x : E₂) :
    planarScalarLaplacian (fun z ↦ α * f z) x = α * planarScalarLaplacian f x := by
  rw [planarScalarLaplacian_def, funext (planarPartial_const_mul 0 α f),
    funext (planarPartial_const_mul 1 α f), planarPartial_const_mul, planarPartial_const_mul,
    ← mul_add, ← planarScalarLaplacian_def]

private lemma contDiffAt_planarDiv_and_curl {u : E₂ → C₂} {x : E₂} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 2 (planarDiv u) x ∧ ContDiffAt ℝ 2 (planarCurl u) x := by
  have h1 : ∀ a b : Fin 2, ContDiffAt ℝ 2 (planarPartial b (fun y ↦ u y a)) x := fun a b ↦
    (ContinuousLinearMap.apply ℝ ℂ (planarBasis b)).contDiff.contDiffAt.comp x
      ((hu.coord a).fderiv_right (m := 2) (by norm_num))
  exact ⟨((h1 0 0).add (h1 1 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (planarDiv_def u y).symm),
    ((h1 1 0).sub (h1 0 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (planarCurl_def u y).symm)⟩

private lemma planarPartial_lameNavierOp_coord {lam mu : ℝ} {u : E₂ → C₂} {x : E₂}
    (hu : ContDiffAt ℝ 3 u x) (i j : Fin 2) :
    planarPartial j (fun y ↦ lameNavierOp lam mu u y i) x =
      ((lam + 2 * mu : ℝ) : ℂ) * planarPartial j (fun y ↦ planarGrad (planarDiv u) y i) x -
        (mu : ℂ) * planarPartial j (fun y ↦ planarRotGrad (planarCurl u) y i) x := by
  obtain ⟨hdiv, hcurl⟩ := contDiffAt_planarDiv_and_curl hu
  have hev : (fun y ↦ lameNavierOp lam mu u y i) =ᶠ[𝓝 x] fun y ↦
      ((lam + 2 * mu : ℝ) : ℂ) * planarGrad (planarDiv u) y i -
        (mu : ℂ) * planarRotGrad (planarCurl u) y i :=
    (hu.eventually (by simp : (3 : ℕ∞ω) ≠ ∞)).mono fun y hy ↦ by
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : C₂ ↦ v i) (lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu
          (hy.of_le (by norm_num)))
  have hdp : DifferentiableAt ℝ (fun y ↦ planarGrad (planarDiv u) y i) x := by
    rw [show (fun y ↦ planarGrad (planarDiv u) y i) = planarPartial i (planarDiv u) from
      funext fun y ↦ planarGrad_apply (planarDiv u) y i]
    exact hdiv.differentiableAt_planarPartial i
  have hds : DifferentiableAt ℝ (fun y ↦ planarRotGrad (planarCurl u) y i) x := by
    fin_cases i
    · change DifferentiableAt ℝ (fun y ↦ planarRotGrad (planarCurl u) y 0) x
      rw [funext (planarRotGrad_zero_apply _)]; exact hcurl.differentiableAt_planarPartial 1
    · change DifferentiableAt ℝ (fun y ↦ planarRotGrad (planarCurl u) y 1) x
      rw [funext (planarRotGrad_one_apply _)]; exact (hcurl.differentiableAt_planarPartial 0).neg
  rw [planarPartial_congr_nhds j hev, planarPartial_sub j (hdp.const_mul _) (hds.const_mul _),
    planarPartial_const_mul, planarPartial_const_mul]

private lemma planarDiv_lameNavierOp {lam mu : ℝ} {u : E₂ → C₂} {x : E₂} (hu : ContDiffAt ℝ 3 u x) :
    planarDiv (lameNavierOp lam mu u) x =
      ((lam + 2 * mu : ℝ) : ℂ) * planarScalarLaplacian (planarDiv u) x := by
  have hdiv_g := planarDiv_planarGrad (planarDiv u) x
  have hdiv_r := planarDiv_planarRotGrad (contDiffAt_planarDiv_and_curl hu).2
  rw [planarDiv_def] at hdiv_g hdiv_r
  rw [planarDiv_def, planarPartial_lameNavierOp_coord hu 0 0,
    planarPartial_lameNavierOp_coord hu 1 1]
  linear_combination ((lam + 2 * mu : ℝ) : ℂ) * hdiv_g - (mu : ℂ) * hdiv_r

private lemma planarCurl_lameNavierOp {lam mu : ℝ} {u : E₂ → C₂} {x : E₂}
    (hu : ContDiffAt ℝ 3 u x) :
    planarCurl (lameNavierOp lam mu u) x = (mu : ℂ) * planarScalarLaplacian (planarCurl u) x := by
  have hcurl_g := planarCurl_planarGrad (contDiffAt_planarDiv_and_curl hu).1
  have hcurl_r := planarCurl_planarRotGrad (planarCurl u) x
  rw [planarCurl_def] at hcurl_g hcurl_r
  rw [planarCurl_def, planarPartial_lameNavierOp_coord hu 1 0,
    planarPartial_lameNavierOp_coord hu 0 1]
  linear_combination ((lam + 2 * mu : ℝ) : ℂ) * hcurl_g - (mu : ℂ) * hcurl_r

private lemma locallyIntegrable_coord {f : E₂ → C₂} (hf : LocallyIntegrable f volume) (i : Fin 2) :
    LocallyIntegrable (fun t : E₂ ↦ f t i) volume :=
  locallyIntegrableOn_univ.mp ((cProj i).locallyIntegrableOn_comp (locallyIntegrableOn_univ.mpr hf))

private lemma planarPartial_conv_coord {ρ : E₂ → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) {f : E₂ → C₂} (hf : LocallyIntegrable f volume) (i j : Fin 2) (x : E₂) :
    planarPartial j (fun y ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) y i) x =
      ∫ t : E₂, (planarPartial j (fun z ↦ (ρ z : ℂ)) (x - t)) * f t i := by
  have hcomp : (fun y ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) y i) =
      (Complex.ofRealCLM ∘ ρ) ⋆[mul ℝ ℂ, volume] (fun t ↦ f t i) := funext fun y ↦ by
    change cProj i ((ρ ⋆[lsmul ℝ ℝ, volume] f) y) = _
    rw [convolution_def, convolution_def,
      ← (cProj i).integral_comp_comm (hρc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous hf y)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [cProj, Complex.real_smul])
  rw [hcomp, planarPartial_def, ← convolution_flip,
    (hρc.comp_left (g := Complex.ofRealCLM) (map_zero _)).fderiv_convolution_right_apply
      (mul ℝ ℂ).flip (locallyIntegrable_coord hf i) (Complex.ofRealCLM.contDiff.comp hρ) x
      (planarBasis j), convolution_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    simp [planarPartial_def, Function.comp_def, mul_comm])

private lemma planarPartial_planarPartial_conv_coord {ρ : E₂ → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 2 ρ) {f : E₂ → C₂} (hf : LocallyIntegrable f volume) (i j k : Fin 2)
    (x : E₂) :
    planarPartial k (planarPartial j (fun y ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) y i)) x =
      ∫ t : E₂, (planarPartial k (planarPartial j (fun z ↦ (ρ z : ℂ))) (x - t)) * f t i := by
  have h1 : planarPartial j (fun y ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) y i) =
      (fun z ↦ planarPartial j (fun w ↦ (ρ w : ℂ)) z) ⋆[mul ℝ ℂ, volume] (fun t ↦ f t i) :=
    funext fun y ↦ by
      rw [planarPartial_conv_coord hρc (hρ.of_le (by norm_num)) hf i j y, ← convolution_flip,
        convolution_def]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
  have hρjc : HasCompactSupport (planarPartial j fun w ↦ (ρ w : ℂ)) :=
    ((hρc.comp_left (g := Complex.ofRealCLM) (map_zero _)).fderiv ℝ).comp_left
      (g := ContinuousLinearMap.apply ℝ ℂ (planarBasis j)) rfl
  rw [h1, planarPartial_def, ← convolution_flip,
    hρjc.fderiv_convolution_right_apply (mul ℝ ℂ).flip (locallyIntegrable_coord hf i)
      (contDiff_planarPartial 1 (Complex.ofRealCLM.contDiff.comp hρ) (by norm_num) j) x
      (planarBasis k), convolution_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [planarPartial_def, mul_comm])

private lemma planarPartial_sub_arg {g : E₂ → ℂ} (hg : Differentiable ℝ g) (y t : E₂) (j : Fin 2) :
    planarPartial j (fun z ↦ g (y - z)) t = -planarPartial j g (y - t) := by
  have hcomp : HasFDerivAt (fun z : E₂ ↦ g (y - z))
      ((fderiv ℝ g (y - t)).comp (0 - ContinuousLinearMap.id ℝ E₂)) t :=
    (hg (y - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const (𝕜 := ℝ) y t).sub (hasFDerivAt_id (𝕜 := ℝ) t))
  rw [hcomp.planarPartial j]; simp [planarPartial_def]

private lemma planarPartial_planarPartial_sub_arg {g : E₂ → ℂ} (hg : ContDiff ℝ 2 g) (y t : E₂)
    (j k : Fin 2) :
    planarPartial k (planarPartial j (fun z ↦ g (y - z))) t =
      planarPartial k (planarPartial j g) (y - t) := by
  rw [show planarPartial j (fun z ↦ g (y - z)) = fun z ↦ -planarPartial j g (y - z) from
      funext fun z ↦ planarPartial_sub_arg (hg.differentiable (by norm_num)) y z j,
    planarPartial_neg, planarPartial_sub_arg
      ((contDiff_planarPartial 1 hg (by norm_num) j).differentiable one_ne_zero) y t k, neg_neg]

private lemma lameNavierOp_singleTestVec {Ω : Opens E₂} (lam mu : ℝ) (φ : 𝓓(Ω, ℝ)) (k : Fin 2)
    (t : E₂) :
    let φC : E₂ → ℂ := fun z ↦ ((φ : E₂ → ℝ) z : ℂ)
    lameNavierOp lam mu (testVec (singleTestVec k φ)) t =
      planarVecMk
        (if k = 0 then (mu : ℂ) * planarScalarLaplacian φC t +
            ((lam + mu : ℝ) : ℂ) * planarPartial 0 (planarPartial 0 φC) t
          else ((lam + mu : ℝ) : ℂ) * planarPartial 0 (planarPartial 1 φC) t)
        (if k = 0 then ((lam + mu : ℝ) : ℂ) * planarPartial 1 (planarPartial 0 φC) t
          else (mu : ℂ) * planarScalarLaplacian φC t +
            ((lam + mu : ℝ) : ℂ) * planarPartial 1 (planarPartial 1 φC) t) := by
  intro φC
  have hp0 : ∀ j : Fin 2, planarPartial j (fun _ : E₂ ↦ (0 : ℂ)) = fun _ ↦ 0 := fun j ↦
    funext (planarPartial_const j 0)
  have hlap0 : planarScalarLaplacian (fun _ : E₂ ↦ (0 : ℂ)) t = 0 := by
    rw [planarScalarLaplacian_def, hp0 0, hp0 1, hp0 0, hp0 1, add_zero]
  have htv0 : testVec (singleTestVec 0 φ) = fun z ↦ planarVecMk (φC z) 0 :=
    funext fun z ↦ euclideanFinTwo_ext (by simp [φC]) (by simp)
  have htv1 : testVec (singleTestVec 1 φ) = fun z ↦ planarVecMk 0 (φC z) :=
    funext fun z ↦ euclideanFinTwo_ext (by simp) (by simp [φC])
  have hdiv0 : planarDiv (fun z ↦ planarVecMk (φC z) 0) = planarPartial 0 φC := by
    funext z; simp [planarDiv_def]
  have hdiv1 : planarDiv (fun z ↦ planarVecMk 0 (φC z)) = planarPartial 1 φC := by
    funext z; simp [planarDiv_def]
  fin_cases k
  · simp only [Fin.zero_eta, ↓reduceIte]; rw [htv0]
    exact euclideanFinTwo_ext (by simp [lameNavierOp_apply, hdiv0])
      (by simp [lameNavierOp_apply, hdiv0, hlap0])
  · simp only [Fin.mk_one, (by decide : ¬((1 : Fin 2) = 0)), ↓reduceIte]; rw [htv1]
    exact euclideanFinTwo_ext (by simp [lameNavierOp_apply, hdiv1, hlap0])
      (by simp [lameNavierOp_apply, hdiv1])

private lemma lameNavierOp_normed_convolution_add_smul_eq_zero {lam mu c : ℝ} {Ω : Opens E₂}
    {u f : E₂ → C₂} (hw : IsWeakConstNavierEqOn lam mu c Ω u 0) (φ : ContDiffBump (0 : E₂))
    (hf : Integrable f volume) {y : E₂} (hyΩ : closedBall y φ.rOut ⊆ (Ω : Set E₂))
    (hfu : EqOn f u (closedBall y φ.rOut)) :
    lameNavierOp lam mu (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) y +
      (c : ℂ) • (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  set ρ : E₂ → ℝ := φ.normed volume with hρ_def; set ρC : E₂ → ℂ := fun z ↦ (ρ z : ℂ)
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ2 : ContDiff ℝ 2 ρ := φ.contDiff_normed (n := 2)
  have hρC2 : ContDiff ℝ 2 ρC := Complex.ofRealCLM.contDiff.comp hρ2
  set g : E₂ → ℝ := fun t ↦ ρ (y - t) with hg_def
  have hg_supp : tsupport g ⊆ closedBall y φ.rOut := closure_minimal (fun t ht ↦ by
    have hmem : y - t ∈ Function.support ρ := ht
    rw [hρ_def, φ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hmem
    exact mem_closedBall'.2 hmem.le) isClosed_closedBall
  let ψs : 𝓓(Ω, ℝ) := ⟨g, φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall y φ.rOut).of_isClosed_subset (isClosed_tsupport _) hg_supp,
    hg_supp.trans hyΩ⟩
  have hψs_coe : (ψs : E₂ → ℝ) = g := rfl
  have hcoord : ∀ k : Fin 2, (lameNavierOp lam mu (ρ ⋆[lsmul ℝ ℝ, volume] f) y +
      (c : ℂ) • (ρ ⋆[lsmul ℝ ℝ, volume] f) y) k = 0 := fun k ↦ by
    have hwk := (isWeakConstNavierEqOn_iff lam mu c Ω u 0).mp hw |>.2.2 (singleTestVec k ψs)
    simp only [Pi.zero_apply, planarBilinDot_zero_left, integral_zero] at hwk
    have h0_coe : ((0 : 𝓓(Ω, ℝ)) : E₂ → ℝ) = 0 := rfl
    have hL_eval : ∀ (k' : Fin 2) (t : E₂),
        lameNavierOp lam mu (testVec (singleTestVec k' ψs)) t =
          planarVecMk
            (if k' = 0 then (mu : ℂ) * planarScalarLaplacian ρC (y - t) +
                ((lam + mu : ℝ) : ℂ) * planarPartial 0 (planarPartial 0 ρC) (y - t)
              else ((lam + mu : ℝ) : ℂ) * planarPartial 0 (planarPartial 1 ρC) (y - t))
            (if k' = 0 then ((lam + mu : ℝ) : ℂ) * planarPartial 1 (planarPartial 0 ρC) (y - t)
              else (mu : ℂ) * planarScalarLaplacian ρC (y - t) +
                ((lam + mu : ℝ) : ℂ) * planarPartial 1 (planarPartial 1 ρC) (y - t)) :=
      fun k' t ↦ by
        have hpp := fun a b ↦ planarPartial_planarPartial_sub_arg hρC2 y t b a
        have hsl : planarScalarLaplacian (fun z ↦ ρC (y - z)) t =
            planarScalarLaplacian ρC (y - t) :=
          by rw [planarScalarLaplacian_def, hpp 0 0, hpp 1 1, planarScalarLaplacian_def]
        rw [lameNavierOp_singleTestVec lam mu ψs k' t]; change planarVecMk _ _ = _
        simp only [hψs_coe, hg_def, show (fun z ↦ (ρ (y - z) : ℂ)) = fun z ↦ ρC (y - z) from rfl,
          hpp, hsl]
    have hconv_k : ∀ i : Fin 2, ((ρ ⋆[lsmul ℝ ℝ, volume] f) y) i = ∫ t : E₂, ρC (y - t) * f t i :=
      fun i ↦ by
        change cProj i ((ρ ⋆[lsmul ℝ ℝ, volume] f) y) = _
        rw [← convolution_flip, convolution_def, ← (cProj i).integral_comp_comm
          (MeasureTheory.convolutionExistsAt_flip.mpr <| hρc.convolutionExists_left (lsmul ℝ ℝ)
            (φ.contDiff_normed (n := 0)).continuous hf.locallyIntegrable y)]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [cProj, ρC, Complex.real_smul])
    have hpp_conv : ∀ i a b : Fin 2,
        planarPartial a (planarPartial b (fun z ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) z i)) y =
          ∫ t : E₂, planarPartial a (planarPartial b ρC) (y - t) * f t i := fun i a b ↦
      planarPartial_planarPartial_conv_coord hρc hρ2 hf.locallyIntegrable i b a y
    have hdiv_conv : ∀ a : Fin 2,
        planarPartial a (planarDiv (ρ ⋆[lsmul ℝ ℝ, volume] f)) y =
          (∫ t : E₂, planarPartial a (planarPartial 0 ρC) (y - t) * f t 0) +
            ∫ t : E₂, planarPartial a (planarPartial 1 ρC) (y - t) * f t 1 := fun a ↦ by
      have hsm := hρc.contDiff_convolution_left (lsmul ℝ ℝ) hρ2 hf.locallyIntegrable
      have hd : ∀ i : Fin 2, DifferentiableAt ℝ
          (planarPartial i fun w ↦ (ρ ⋆[lsmul ℝ ℝ, volume] f) w i) y := fun i ↦
        (hsm.contDiffAt (x := y) |>.coord i).differentiableAt_planarPartial i
      rw [funext (planarDiv_def _), planarPartial_add a (hd 0) (hd 1), hpp_conv 0 a 0,
        hpp_conv 1 a 1]
    have hint_bdd : ∀ {w : E₂ → ℂ}, Continuous w → HasCompactSupport w → ∀ i : Fin 2,
        Integrable (fun t : E₂ ↦ w (y - t) * f t i) volume := fun hw hwc i ↦ by
      obtain ⟨M, hM⟩ := hw.bounded_above_of_compact_support hwc
      exact (((cProj i).integrable_comp hf).bdd_mul
        (hw.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ hM (y - t))).congr (ae_of_all _ fun t ↦ by simp [cProj, mul_comm])
    have hint_pp : ∀ i a b : Fin 2,
        Integrable (fun t : E₂ ↦ planarPartial a (planarPartial b ρC) (y - t) * f t i) volume :=
      fun i a b ↦ hint_bdd
        (contDiff_planarPartial 0 (contDiff_planarPartial 1 hρC2 (by norm_num) b)
          (by norm_num) a).continuous
        (((((hρc.comp_left (g := Complex.ofRealCLM) (map_zero _)).fderiv ℝ).comp_left
          (g := ContinuousLinearMap.apply ℝ ℂ (planarBasis b)) rfl).fderiv ℝ).comp_left
          (g := ContinuousLinearMap.apply ℝ ℂ (planarBasis a)) rfl) i
    have hint_ρ := fun i ↦ hint_bdd hρC2.continuous
      (hρc.comp_left (g := Complex.ofRealCLM) (map_zero _)) i
    have hpair : (lameNavierOp lam mu (ρ ⋆[lsmul ℝ ℝ, volume] f) y +
        (c : ℂ) • (ρ ⋆[lsmul ℝ ℝ, volume] f) y) k =
        ∫ t : E₂, (planarBilinDot (f t) (lameNavierOp lam mu (testVec (singleTestVec k ψs)) t) +
          (c : ℂ) * planarBilinDot (f t) (testVec (singleTestVec k ψs) t)) := by
      fin_cases k
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lameNavierOp_apply,
          planarScalarLaplacian_def, hpp_conv, hdiv_conv, hconv_k]
        have hi1 := ((hint_pp 0 0 0).fun_add (hint_pp 0 1 1)).const_mul (mu : ℂ)
        have hi2 := ((hint_pp 0 0 0).fun_add (hint_pp 1 0 1)).const_mul ((lam + mu : ℝ) : ℂ)
        rw [← integral_add (hint_pp 0 0 0) (hint_pp 0 1 1), ← integral_const_mul,
          ← integral_add (hint_pp 0 0 0) (hint_pp 1 0 1), ← integral_const_mul,
          ← integral_const_mul, ← integral_add hi1 hi2,
          ← integral_add (hi1.fun_add hi2) ((hint_ρ 0).const_mul (c : ℂ))]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only; rw [hL_eval 0 t]
        simp only [↓reduceIte, planarBilinDot_def, planarVecMk_zero_apply, planarVecMk_one_apply,
          testVec_apply, singleTestVec_apply, (by decide : ¬((1 : Fin 2) = 0)), hψs_coe, h0_coe,
          Pi.zero_apply, Complex.ofReal_zero, hg_def, planarScalarLaplacian_def]
        push_cast
        linear_combination ((lam : ℂ) + (mu : ℂ)) * f t 1 *
          hρC2.planarPartial_comm (by norm_num) (y - t)
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lameNavierOp_apply,
          planarScalarLaplacian_def, hpp_conv, hdiv_conv, hconv_k]
        have hi1 := ((hint_pp 1 0 0).fun_add (hint_pp 1 1 1)).const_mul (mu : ℂ)
        have hi2 := ((hint_pp 0 1 0).fun_add (hint_pp 1 1 1)).const_mul ((lam + mu : ℝ) : ℂ)
        rw [← integral_add (hint_pp 1 0 0) (hint_pp 1 1 1), ← integral_const_mul,
          ← integral_add (hint_pp 0 1 0) (hint_pp 1 1 1), ← integral_const_mul,
          ← integral_const_mul, ← integral_add hi1 hi2,
          ← integral_add (hi1.fun_add hi2) ((hint_ρ 1).const_mul (c : ℂ))]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only; rw [hL_eval 1 t]
        simp only [(by decide : ¬((1 : Fin 2) = 0)), (by decide : ¬((0 : Fin 2) = 1)), ↓reduceIte,
          planarBilinDot_def, planarVecMk_zero_apply, planarVecMk_one_apply, testVec_apply,
          singleTestVec_apply, hψs_coe, h0_coe, Pi.zero_apply, Complex.ofReal_zero, hg_def,
          planarScalarLaplacian_def]
        push_cast
        linear_combination -((lam : ℂ) + (mu : ℂ)) * f t 0 *
          hρC2.planarPartial_comm (by norm_num) (y - t)
    rw [hpair, ← hwk]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ closedBall y φ.rOut
    · rw [hfu ht]
    · have hnot : t ∉ tsupport (testVec (singleTestVec k ψs)) := fun h ↦ ht <|
        closure_minimal (fun z hz ↦ by
          by_contra hnz
          have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnz (hg_supp hm)
          apply hz; apply euclideanFinTwo_ext <;> (
            simp only [testVec_apply, singleTestVec_apply, PiLp.zero_apply]
            split_ifs; · simp [hψs_coe, hgz]
            · rfl)) isClosed_closedBall h
      have h0 : testVec (singleTestVec k ψs) t = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hL0 : lameNavierOp lam mu (testVec (singleTestVec k ψs)) t = 0 := by
        obtain ⟨U, hUsub, hUopen, htU⟩ :=
          _root_.mem_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hnot)
        have hp0 : ∀ i j z, z ∈ U →
            planarPartial j (fun w ↦ testVec (singleTestVec k ψs) w i) z = 0 := fun i j z hz ↦ by
          rw [planarPartial_congr_nhds (f₂ := (0 : E₂ → ℂ)) j
              (eventuallyEq_of_mem (hUopen.mem_nhds hz) fun w hw' ↦ by
                have hw0 : testVec (singleTestVec k ψs) w = 0 := hUsub hw'; simp [hw0]),
            planarPartial_zero]
        have hdiv0 : planarDiv (testVec (singleTestVec k ψs)) =ᶠ[𝓝 t] 0 :=
          eventuallyEq_of_mem (hUopen.mem_nhds htU) fun z hz ↦ by
            rw [planarDiv_def, hp0 0 0 z hz, hp0 1 1 z hz, add_zero]; rfl
        have hlap0 : ∀ i, planarScalarLaplacian (fun w ↦ testVec (singleTestVec k ψs) w i) t = 0 :=
          fun i ↦ by
            rw [planarScalarLaplacian_def,
              planarPartial_congr_nhds (f₂ := (0 : E₂ → ℂ)) 0
                (eventuallyEq_of_mem (hUopen.mem_nhds htU) (hp0 i 0)),
              planarPartial_congr_nhds (f₂ := (0 : E₂ → ℂ)) 1
                (eventuallyEq_of_mem (hUopen.mem_nhds htU) (hp0 i 1)),
              planarPartial_zero, planarPartial_zero, add_zero]
        exact euclideanFinTwo_ext
          (by rw [lameNavierOp_apply, hlap0 0, planarPartial_congr_nhds 0 hdiv0,
                planarPartial_zero]; simp)
          (by rw [lameNavierOp_apply, hlap0 1, planarPartial_congr_nhds 1 hdiv0,
                planarPartial_zero]; simp)
      simp [h0, hL0]
  exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)

private lemma dist_setAverage_ball_le_of_integrable {g f : E₂ → C₂} {y : E₂} {r : ℝ}
    (hg : Integrable g volume) (hf : Integrable f volume) :
    dist (⨍ z in ball y r, g z ∂volume) (⨍ z in ball y r, f z ∂volume) ≤
      ((volume : Measure E₂).real (ball (0 : E₂) r))⁻¹ * (eLpNorm (g - f) 1 volume).toReal := by
  rw [dist_eq_norm, ← average_sub hg.integrableOn hf.integrableOn, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), Measure.addHaar_real_ball_center]
  gcongr
  exact (norm_integral_le_integral_norm _).trans <|
    (setIntegral_le_integral (hg.sub hf).norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans_eq <| by
      rw [eLpNorm_one_eq_lintegral_eNorm (hg.sub hf).aestronglyMeasurable]
      exact integral_norm_eq_lintegral_eNorm (hg.sub hf).aestronglyMeasurable

private lemma tendstoUniformlyOn_setAverage_ball {U : ℕ → E₂ → C₂} {f : E₂ → C₂} {s : Set E₂}
    (r : ℝ) (hU : ∀ n, Integrable (U n) volume) (hf : Integrable f volume)
    (hL1 : Tendsto (fun n ↦ eLpNorm (U n - f) 1 volume) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n y ↦ ⨍ z in ball y r, U n z ∂volume)
      (fun y ↦ ⨍ z in ball y r, f z ∂volume) atTop s := by
  have hlim : Tendsto (fun n ↦
      ((volume : Measure E₂).real (ball (0 : E₂) r))⁻¹ * (eLpNorm (U n - f) 1 volume).toReal)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1).const_mul
      ((volume : Measure E₂).real (ball (0 : E₂) r))⁻¹
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn y _
  rw [dist_comm]; exact (dist_setAverage_ball_le_of_integrable (hU n) hf).trans_lt hn

private lemma tendstoUniformlyOn_linear_comb {A₁ A₂ : ℕ → E₂ → C₂} {F₁ F₂ : E₂ → C₂}
    {s : Set E₂} (a b : ℝ) (h₁ : TendstoUniformlyOn A₁ F₁ atTop s)
    (h₂ : TendstoUniformlyOn A₂ F₂ atTop s) :
    TendstoUniformlyOn (fun n y ↦ a • A₁ n y + b • A₂ n y) (fun y ↦ a • F₁ y + b • F₂ y)
      atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢; intro ε hε
  set M : ℝ := |a| + |b| + 1; have hM : 0 < M := by positivity
  filter_upwards [h₁ (ε / M) (div_pos hε hM), h₂ (ε / M) (div_pos hε hM)] with n hn₁ hn₂ y hy
  rw [dist_eq_norm, show (a • F₁ y + b • F₂ y) - (a • A₁ n y + b • A₂ n y) =
      a • (F₁ y - A₁ n y) + b • (F₂ y - A₂ n y) by module]
  calc ‖a • (F₁ y - A₁ n y) + b • (F₂ y - A₂ n y)‖
      ≤ |a| * dist (F₁ y) (A₁ n y) + |b| * dist (F₂ y) (A₂ n y) := by
        simpa [norm_smul, Real.norm_eq_abs, dist_eq_norm] using
          norm_add_le (a • (F₁ y - A₁ n y)) (b • (F₂ y - A₂ n y))
    _ ≤ |a| * (ε / M) + |b| * (ε / M) :=
        add_le_add (mul_le_mul_of_nonneg_left (hn₁ y hy).le (abs_nonneg a))
          (mul_le_mul_of_nonneg_left (hn₂ y hy).le (abs_nonneg b))
    _ < M * (ε / M) := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by simp only [M]; linarith) (div_pos hε hM)
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendsto_integral_smul_of_tendstoUniformlyOn {B : Opens E₂} (ψ : 𝓓(B, ℝ))
    {V : ℕ → E₂ → C₂} {v : E₂ → C₂} (hV : ∀ n, LocallyIntegrableOn (V n) B volume)
    (hv : ContinuousOn v B) (hunif : TendstoUniformlyOn V v atTop (B : Set E₂)) :
    Tendsto (fun n ↦ ∫ x, (ψ : E₂ → ℝ) x • V n x) atTop (𝓝 (∫ x, (ψ : E₂ → ℝ) x • v x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set K := tsupport (ψ : E₂ → ℝ); have hK : IsCompact K := ψ.hasCompactSupport.isCompact
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ψ.contDiff.continuous.continuousOn
  set C : ℝ := (max M 0 + 1) * ((volume : Measure E₂).real K + 1)
  have hC : 0 < C := mul_pos (by linarith [le_max_right M 0])
    (by linarith [measureReal_nonneg (μ := (volume : Measure E₂)) (s := K)])
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / C) (div_pos hε hC)] with n hn
  rw [dist_eq_norm, ← integral_sub (TestFunction.integrable_smul ψ (hV n))
    (TestFunction.integrable_smul ψ (hv.locallyIntegrableOn B.isOpen.measurableSet)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x (hx : x ∉ tsupport (ψ : E₂ → ℝ)) ↦
      by simp [image_eq_zero_of_notMem_tsupport hx],
    setIntegral_congr_fun hK.measurableSet fun _ _ ↦ (smul_sub _ _ _).symm]
  calc ‖∫ x in K, (ψ : E₂ → ℝ) x • (V n x - v x)‖
      ≤ ((max M 0 + 1) * (ε / C)) * (volume : Measure E₂).real K :=
        norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (hM x hx)).trans
            (by linarith [le_max_left M 0]))
            (by rw [← dist_eq_norm, dist_comm]; exact (hn x (ψ.tsupport_subset hx)).le)
            (norm_nonneg _) (by linarith [le_max_right M 0])
    _ < ((max M 0 + 1) * (ε / C)) * ((volume : Measure E₂).real K + 1) :=
        mul_lt_mul_of_pos_left (by linarith)
          (mul_pos (by linarith [le_max_right M 0]) (div_pos hε hC))
    _ = ε := by
        rw [show ((max M 0 + 1) * (ε / C)) * ((volume : Measure E₂).real K + 1) =
          ε * (C / C) by simp only [C]; ring, div_self hC.ne', mul_one]

private lemma isWeakHelmholtzOn_of_tendstoUniformlyOn {c : ℝ} {B : Opens E₂} {U : ℕ → E₂ → C₂}
    {v : E₂ → C₂} (hU : ∀ n, IsWeakHelmholtzOn c B (U n)) (hv_cont : ContinuousOn v B)
    (hunif : TendstoUniformlyOn U v atTop (B : Set E₂)) : IsWeakHelmholtzOn c B v := by
  refine ⟨hv_cont.locallyIntegrableOn B.isOpen.measurableSet, fun φ ↦ ?_⟩
  let ψ : 𝓓(B, ℝ) := LineDeriv.laplacianCLM ℝ E₂ (𝓓(B, ℝ)) φ + c • φ
  have htend := tendsto_integral_smul_of_tendstoUniformlyOn ψ (fun n ↦ (hU n).1) hv_cont hunif
  simp_rw [show ∀ x, (ψ : E₂ → ℝ) x = Δ (φ : E₂ → ℝ) x + c * φ x from
    fun x ↦ by simp [ψ, TestFunction.laplacianCLM_apply]] at htend
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ ((hU n).2 φ).symm)

private lemma integral_laplacian_eq_of_tendstoUniformlyOn {B : Opens E₂} {U W : ℕ → E₂ → C₂}
    {u w : E₂ → C₂} (hU : ∀ n, ContDiffOn ℝ 2 (U n) B)
    (hUW : ∀ n, ∀ x ∈ (B : Set E₂), Δ (U n) x = W n x)
    (hu_cont : ContinuousOn u B) (hw_cont : ContinuousOn w B)
    (hunifU : TendstoUniformlyOn U u atTop (B : Set E₂))
    (hunifW : TendstoUniformlyOn W w atTop (B : Set E₂)) (φ : 𝓓(B, ℝ)) :
    ∫ x, Δ (φ : E₂ → ℝ) x • u x = ∫ x, (φ : E₂ → ℝ) x • w x := by
  have hL := tendsto_integral_smul_of_tendstoUniformlyOn
    (LineDeriv.laplacianCLM ℝ E₂ (𝓓(B, ℝ)) φ)
    (fun n ↦ (hU n).continuousOn.locallyIntegrableOn B.isOpen.measurableSet) hu_cont hunifU
  simp only [TestFunction.laplacianCLM_apply] at hL
  have hR := tendsto_integral_smul_of_tendstoUniformlyOn φ
    (fun n ↦ (((hU n).continuousOn_laplacian B.isOpen).congr fun x hx ↦
      (hUW n x hx).symm).locallyIntegrableOn B.isOpen.measurableSet) hw_cont hunifW
  exact tendsto_nhds_unique (hL.congr fun n ↦ by
    rw [ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (hU n) (μ := volume) φ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ (B : Set E₂); · rw [hUW n x hx]
    · simp [φ.zero_on_compl hx]) hR

/-- Common shrinking-mollifier package on a safety ball `closedBall x₀ (4 * R) ⊆ Ω`. -/
private lemma exists_mollified_seq_of_weak {lam mu c : ℝ} {Ω : Opens E₂} {u : E₂ → C₂}
    (hw : IsWeakConstNavierEqOn lam mu c Ω u 0) {x₀ : E₂} {R : ℝ} (hR : 0 < R)
    (hxΩ : closedBall x₀ (4 * R) ⊆ (Ω : Set E₂)) :
    let f := (closedBall x₀ (4 * R)).indicator u
    Integrable f volume ∧ ∃ U : ℕ → E₂ → C₂,
      (∀ n, ContDiff ℝ ∞ (U n)) ∧ (∀ n, Integrable (U n) volume) ∧
      (∀ n, ∀ y ∈ ball x₀ (3 * R), lameNavierOp lam mu (U n) y + (c : ℂ) • U n y = 0) ∧
      Tendsto (fun n ↦ eLpNorm (U n - f) 1 volume) atTop (𝓝 0) ∧
      (∀ᵐ y ∂volume, y ∈ ball x₀ R → Tendsto (fun n ↦ U n y) atTop (𝓝 (u y))) := by
  intro f
  have hf : Integrable f volume :=
    (hw.1.integrableOn_compact_subset hxΩ (isCompact_closedBall x₀ _)).integrable_indicator
      measurableSet_closedBall
  set φ : ℕ → ContDiffBump (0 : E₂) := ContDiffBump.shrinking hR
  have hφR : ∀ n, (φ n).rOut ≤ R := fun n ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    exact div_le_self hR.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hφ0 : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hR
  set U : ℕ → E₂ → C₂ := fun n ↦ (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  refine ⟨hf, U, fun n ↦ (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hf.locallyIntegrable,
    fun n ↦ (φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf,
    fun n y hy ↦ ?_,
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ0
      (memLp_one_iff_integrable.2 hf), ?_⟩
  · have hsub : closedBall y (φ n).rOut ⊆ closedBall x₀ (4 * R) := fun z hz ↦ by
      rw [mem_closedBall]; rw [mem_ball] at hy
      linarith [dist_triangle z y x₀, mem_closedBall.1 hz, hφR n]
    exact lameNavierOp_normed_convolution_add_smul_eq_zero hw (φ n) hf (hsub.trans hxΩ)
      (fun z hz ↦ indicator_of_mem (hsub hz) u)
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (K := 2) hφ0 (Eventually.of_forall fun n ↦
        (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR n).le) hf.locallyIntegrable] with y hy hyx
    have hyK : y ∈ closedBall x₀ (4 * R) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hyx)
    simpa [f, indicator_of_mem hyK] using hy

end PrivateHelpers

/-! ### Local Real-Analyticity in the Three Parameter Regimes -/
section LocalAnalyticity

private lemma exists_analyticOnNhd_ae_eq_of_lam_add_mu_eq_zero {lam mu c : ℝ}
    (hmu : 0 < mu) (hlm : lam + mu = 0) {Ω : Opens E₂} {u : E₂ → C₂}
    (hw : IsWeakConstNavierEqOn lam mu c Ω u 0) :
    ∃ v : E₂ → C₂, AnalyticOnNhd ℝ v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  have hcoord : ∀ k : Fin 2, IsWeakHelmholtzOn (c / mu) Ω (fun x ↦ u x k) := fun k ↦ by
    refine ⟨(cProj k).locallyIntegrableOn_comp hw.1, fun φ ↦ ?_⟩
    have hwk := ((isWeakConstNavierEqOn_iff lam mu c Ω u 0).mp hw).2.2 (singleTestVec k φ)
    simp only [Pi.zero_apply, planarBilinDot_zero_left, integral_zero] at hwk
    have hpt : ∀ x, planarBilinDot (u x) (lameNavierOp lam mu (testVec (singleTestVec k φ)) x) +
        (c : ℂ) * planarBilinDot (u x) (testVec (singleTestVec k φ) x) =
        (mu : ℂ) * ((Δ (φ : E₂ → ℝ) x + (c / mu) * φ x) • u x k) := fun x ↦ by
      rw [lameNavierOp_singleTestVec lam mu φ k x]
      have h0_coe : ((0 : 𝓓(Ω, ℝ)) : E₂ → ℝ) = 0 := rfl
      fin_cases k
      · simp only [Fin.zero_eta, ↓reduceIte, hlm, Complex.ofReal_zero, zero_mul, add_zero,
          planarBilinDot_def, planarVecMk_zero_apply, planarVecMk_one_apply, testVec_apply,
          singleTestVec_apply, (by decide : ¬((1 : Fin 2) = 0)), h0_coe, Pi.zero_apply,
          planarScalarLaplacian_testFunction_eq_laplacian, Complex.real_smul]
        push_cast; field_simp [hmu.ne']; ring
      · simp only [Fin.mk_one, (by decide : ¬((1 : Fin 2) = 0)), (by decide : ¬((0 : Fin 2) = 1)),
          ↓reduceIte, hlm, Complex.ofReal_zero, zero_mul, add_zero, planarBilinDot_def,
          planarVecMk_zero_apply, planarVecMk_one_apply, testVec_apply, singleTestVec_apply,
          h0_coe, Pi.zero_apply, planarScalarLaplacian_testFunction_eq_laplacian,
          Complex.real_smul]
        push_cast; field_simp [hmu.ne']; ring
    simp_rw [hpt, integral_const_mul] at hwk
    exact (mul_eq_zero.mp hwk).resolve_left (Complex.ofReal_ne_zero.mpr hmu.ne')
  obtain ⟨v₀, hv₀, hae₀⟩ := (hcoord 0).exists_analyticOnNhd_ae_eq
  obtain ⟨v₁, hv₁, hae₁⟩ := (hcoord 1).exists_analyticOnNhd_ae_eq
  refine ⟨fun x ↦ planarVecMk (v₀ x) (v₁ x), fun x hx ↦ ?_, ?_⟩
  · rw [show (fun y ↦ planarVecMk (v₀ y) (v₁ y)) =
        fun y ↦ v₀ y • planarVecMk 1 0 + v₁ y • planarVecMk 0 1 by
      funext y; exact euclideanFinTwo_ext (by simp) (by simp)]
    exact ((hv₀ x hx).smul analyticAt_const).add ((hv₁ x hx).smul analyticAt_const)
  · filter_upwards [hae₀, hae₁] with x h0 h1; exact euclideanFinTwo_ext h0 h1

private lemma biharmonic_of_lameNavierOp_eq_zero {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) {U : E₂ → C₂} (hU : ContDiff ℝ ∞ U)
    {x₀ : E₂} {R₀ : ℝ} (hpde : ∀ y ∈ ball x₀ R₀, lameNavierOp lam mu U y = 0) :
    ∀ y ∈ ball x₀ R₀, Δ (Δ U) y = 0 := fun y hy ↦ by
  have hdiv_harm : ∀ z ∈ ball x₀ R₀, planarScalarLaplacian (planarDiv U) z = 0 := fun z hz ↦ by
    have h0_coord : ∀ i : Fin 2,
        (fun w ↦ lameNavierOp lam mu U w i) =ᶠ[𝓝 z] (0 : E₂ → ℂ) := fun i ↦
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw' ↦ by simp [hpde w hw']
    have hd0 : planarDiv (lameNavierOp lam mu U) z = 0 := by
      rw [planarDiv_def, planarPartial_congr_nhds 0 (h0_coord 0),
        planarPartial_congr_nhds 1 (h0_coord 1), planarPartial_zero, planarPartial_zero, add_zero]
    rw [planarDiv_lameNavierOp (hU.contDiffAt.of_le (by norm_num))] at hd0
    exact (mul_eq_zero.mp hd0).resolve_left (Complex.ofReal_ne_zero.mpr hell.2.ne')
  set α : ℂ := -(((lam + mu : ℝ) / mu : ℝ) : ℂ)
  set G : E₂ → C₂ := fun z ↦ α • planarGrad (planarDiv U) z
  have hLap_eq : Δ U =ᶠ[𝓝 y] G := eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
    have h0 := hpde z hz
    rw [lameNavierOp_def, ← laplacian_eq_planarVecLaplacian (hU.contDiffAt.of_le (by norm_num))]
      at h0
    have hmuC : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell.1.ne'
    have hc0 := congrArg (fun v : C₂ ↦ v 0) h0; have hc1 := congrArg (fun v : C₂ ↦ v 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hc0 hc1
    push_cast at hc0 hc1
    exact euclideanFinTwo_ext
      (by simp only [G, α, PiLp.smul_apply, smul_eq_mul]; push_cast; field_simp [hmuC]
          linear_combination hc0)
      (by simp only [G, α, PiLp.smul_apply, smul_eq_mul]; push_cast; field_simp [hmuC]
          linear_combination hc1)
  have hdiv3 : ContDiff ℝ 3 (planarDiv U) :=
    contDiff_planarDiv 3 (hU.of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)) (by norm_num)
  have hG_cd : ContDiff ℝ 2 G :=
    (contDiff_const (c := α)).smul (contDiff_planarGrad 2 hdiv3 (by norm_num))
  rw [(laplacian_congr_nhds hLap_eq).eq_of_nhds, laplacian_eq_planarVecLaplacian hG_cd.contDiffAt]
  have hG_coord : ∀ i : Fin 2, planarScalarLaplacian (fun z ↦ G z i) y = 0 := fun i ↦ by
    have hzero_ev : planarScalarLaplacian (planarDiv U) =ᶠ[𝓝 y] (0 : E₂ → ℂ) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hdiv_harm
    rw [show (fun z ↦ G z i) = fun z ↦ α * planarPartial i (planarDiv U) z from
        funext fun _ ↦ by simp [G],
      planarScalarLaplacian_const_mul, ← planarPartial_planarScalarLaplacian hdiv3.contDiffAt i,
      planarPartial_congr_nhds i hzero_ev, planarPartial_zero, mul_zero]
  exact euclideanFinTwo_ext (by simp [hG_coord 0]) (by simp [hG_coord 1])

private lemma exists_analyticOnNhd_ball_ae_eq_of_zero {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) {Ω : Opens E₂} {u : E₂ → C₂}
    (hw : IsWeakConstNavierEqOn lam mu 0 Ω u 0) {x₀ : E₂} {R : ℝ} (hR : 0 < R)
    (hxΩ : closedBall x₀ (4 * R) ⊆ (Ω : Set E₂)) :
    ∃ v : E₂ → C₂, AnalyticOnNhd ℝ v (ball x₀ R) ∧ u =ᵐ[volume.restrict (ball x₀ R)] v := by
  set f := (closedBall x₀ (4 * R)).indicator u
  obtain ⟨hf, U, hU_sm, hU_int, hU_pde0, hL1, hae⟩ := exists_mollified_seq_of_weak hw hR hxΩ
  have hU_bih : ∀ n, ∀ y ∈ ball x₀ (3 * R), Δ (Δ (U n)) y = 0 := fun n ↦
    biharmonic_of_lameNavierOp_eq_zero hell (hU_sm n) fun y hy ↦ by simpa using hU_pde0 n y hy
  set A₁ : ℕ → E₂ → C₂ := fun n y ↦ ⨍ z in ball y R, U n z ∂volume
  set A₂ : ℕ → E₂ → C₂ := fun n y ↦ ⨍ z in ball y (2 * R), U n z ∂volume
  set F₁ : E₂ → C₂ := fun y ↦ ⨍ z in ball y R, f z ∂volume
  set F₂ : E₂ → C₂ := fun y ↦ ⨍ z in ball y (2 * R), f z ∂volume
  have hA₁_unif := tendstoUniformlyOn_setAverage_ball (s := ball x₀ R) R hU_int hf hL1
  have hA₂_unif := tendstoUniformlyOn_setAverage_ball (s := ball x₀ R) (2 * R) hU_int hf hL1
  have hU_expr : ∀ n, ∀ y ∈ ball x₀ R,
      U n y = (4 / 3 : ℝ) • A₁ n y + (-1 / 3 : ℝ) • A₂ n y ∧
      Δ (U n) y = (-8 / (3 * R ^ 2) : ℝ) • A₁ n y + (8 / (3 * R ^ 2) : ℝ) • A₂ n y :=
    fun n y hy ↦ by
      have hb : ∀ {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hle : ρ₀ ≤ 2 * R),
          (⨍ z in ball y ρ₀, U n z ∂volume) = U n y + (ρ₀ ^ 2 / 8) • Δ (U n) y :=
        fun hρ₀ hle ↦ setAverage_ball_biharmonic isOpen_ball
          (fun z hz ↦ by
            rw [mem_ball] at hy ⊢; linarith [dist_triangle z y x₀, mem_closedBall.1 hz])
          hρ₀ ((hU_sm n).of_le (by norm_num)).contDiffOn (hU_bih n)
      have hb1 : A₁ n y = U n y + (R ^ 2 / 8) • Δ (U n) y := hb hR (by linarith)
      have hb2 : A₂ n y = U n y + ((2 * R) ^ 2 / 8) • Δ (U n) y := hb (by positivity) le_rfl
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
      constructor
      · rw [hb1, hb2]
        have hc1 : (4 / 3 : ℝ) * (R ^ 2 / 8) + (-1 / 3 : ℝ) * ((2 * R) ^ 2 / 8) = 0 := by ring
        calc U n y = ((4 / 3 : ℝ) + (-1 / 3 : ℝ)) • U n y +
              ((4 / 3 : ℝ) * (R ^ 2 / 8) + (-1 / 3 : ℝ) * ((2 * R) ^ 2 / 8)) • Δ (U n) y := by
              rw [hc1, show (4 / 3 : ℝ) + (-1 / 3 : ℝ) = 1 by ring, one_smul, zero_smul, add_zero]
          _ = _ := by module
      · rw [hb1, hb2]
        have hc2 : (-8 / (3 * R ^ 2) : ℝ) * (R ^ 2 / 8) +
            (8 / (3 * R ^ 2) : ℝ) * ((2 * R) ^ 2 / 8) = 1 := by field_simp; ring
        calc Δ (U n) y = ((-8 / (3 * R ^ 2) : ℝ) + (8 / (3 * R ^ 2) : ℝ)) • U n y +
              ((-8 / (3 * R ^ 2) : ℝ) * (R ^ 2 / 8) +
                (8 / (3 * R ^ 2) : ℝ) * ((2 * R) ^ 2 / 8)) • Δ (U n) y := by
              rw [show (-8 / (3 * R ^ 2) : ℝ) + (8 / (3 * R ^ 2) : ℝ) = 0 by ring, hc2,
                zero_smul, one_smul, zero_add]
          _ = _ := by module
  set u_lim : E₂ → C₂ := fun y ↦ (4 / 3 : ℝ) • F₁ y + (-1 / 3 : ℝ) • F₂ y
  set w_lap : E₂ → C₂ := fun y ↦ (-8 / (3 * R ^ 2) : ℝ) • F₁ y + (8 / (3 * R ^ 2) : ℝ) • F₂ y
  have hu_unif : TendstoUniformlyOn U u_lim atTop (ball x₀ R) :=
    (tendstoUniformlyOn_linear_comb (4 / 3) (-1 / 3) hA₁_unif hA₂_unif).congr
      (Eventually.of_forall fun n y hy ↦ (hU_expr n y hy).1.symm)
  have hw_unif : TendstoUniformlyOn (fun n ↦ Δ (U n)) w_lap atTop (ball x₀ R) :=
    (tendstoUniformlyOn_linear_comb (-8 / (3 * R ^ 2)) (8 / (3 * R ^ 2)) hA₁_unif hA₂_unif).congr
      (Eventually.of_forall fun n y hy ↦ (hU_expr n y hy).2.symm)
  have hu_cont : ContinuousOn u_lim (ball x₀ R) :=
    hu_unif.continuousOn ((Eventually.of_forall fun n ↦
      (hU_sm n).continuous.continuousOn).frequently)
  set B : Opens E₂ := ⟨ball x₀ R, isOpen_ball⟩
  have hΔU_cd : ∀ n, ContDiff ℝ 2 (Δ (U n)) := fun n ↦ by
    rw [funext (TauCeti.laplacian_eq_traceL (U n))]
    exact (TauCeti.traceL (E := E₂) (F := C₂)).contDiff.comp
      (((hU_sm n).of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)).fderiv_right (m := 3)
        (by norm_num) |>.fderiv_right (m := 2) (by norm_num))
  have hw_cont : ContinuousOn w_lap B :=
    hw_unif.continuousOn
      ((Eventually.of_forall fun n ↦ (hΔU_cd n).continuous.continuousOn).frequently)
  have hw_harm : HarmonicOnNhd w_lap B :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn hw_cont).mpr <|
      isWeakHelmholtzOn_zero_iff_weaklyHarmonicOn.mp <|
        isWeakHelmholtzOn_of_tendstoUniformlyOn
          (fun n ↦ IsWeakHelmholtzOn.of_contDiffOn (hΔU_cd n).contDiffOn fun y hy ↦ by
            simp [hU_bih n y (ball_subset_ball (by linarith) hy)]) hw_cont hw_unif
  refine ⟨u_lim, analyticOnNhd_of_weak_laplacian_eq_harmonic (Ω := B) hu_cont hw_harm
    (integral_laplacian_eq_of_tendstoUniformlyOn (B := B)
      (fun n ↦ ((hU_sm n).of_le (by norm_num)).contDiffOn) (fun _ _ _ ↦ rfl)
      hu_cont hw_cont hu_unif hw_unif), ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy hyx using tendsto_nhds_unique (hy hyx) (hu_unif.tendsto_at hyx)

private lemma helmholtz_split_of_lameNavierOp_add_smul_eq_zero {lam mu c : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hc : c ≠ 0) {U : E₂ → C₂} (hU : ContDiff ℝ ∞ U)
    {x₀ : E₂} {R₀ : ℝ} (hpde : ∀ y ∈ ball x₀ R₀, lameNavierOp lam mu U y + (c : ℂ) • U y = 0) :
    let c_p := c / (lam + 2 * mu)
    let c_s := c / mu
    let Up : E₂ → C₂ := fun y ↦ (-(c_p⁻¹ : ℝ) : ℂ) • planarGrad (planarDiv U) y
    let Us : E₂ → C₂ := fun y ↦ ((c_s⁻¹ : ℝ) : ℂ) • planarRotGrad (planarCurl U) y
    ContDiff ℝ 2 Up ∧ ContDiff ℝ 2 Us ∧
      (∀ y ∈ ball x₀ R₀, U y = Up y + Us y) ∧
      (∀ y ∈ ball x₀ R₀, Δ Up y + c_p • Up y = 0) ∧
      (∀ y ∈ ball x₀ R₀, Δ Us y + c_s • Us y = 0) := by
  intro c_p c_s Up Us
  have hU4 : ContDiff ℝ 4 U := hU.of_le (by norm_num)
  have hdiv3 : ContDiff ℝ 3 (planarDiv U) := contDiff_planarDiv 3 hU4 (by norm_num)
  have hcurl3 : ContDiff ℝ 3 (planarCurl U) := contDiff_planarCurl 3 hU4 (by norm_num)
  have hUp_cd : ContDiff ℝ 2 Up :=
    (contDiff_const (c := (-(c_p⁻¹ : ℝ) : ℂ))).smul (contDiff_planarGrad 2 hdiv3 (by norm_num))
  have hUs_cd : ContDiff ℝ 2 Us :=
    (contDiff_const (c := ((c_s⁻¹ : ℝ) : ℂ))).smul (contDiff_planarRotGrad 2 hcurl3 (by norm_num))
  have hpC : ((lam : ℂ) + 2 * (mu : ℂ)) ≠ 0 := by
    exact_mod_cast (Complex.ofReal_ne_zero.mpr hell.2.ne')
  have hmC : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell.1.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsplit : ∀ y ∈ ball x₀ R₀, U y = Up y + Us y := fun y hy ↦ by
    have h0 := hpde y hy
    rw [lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu (hU4.contDiffAt.of_le (by norm_num))] at h0
    have hcoord : ∀ i : Fin 2, U y i = (Up y + Us y) i := fun i ↦ by
      have hi := congrArg (fun v : C₂ ↦ v i) h0
      simp only [Up, Us, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at hi ⊢
      push_cast at hi; simp only [c_p, c_s, inv_div]; push_cast
      field_simp [hcC, hpC, hmC]; linear_combination hi
    exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)
  have hL_coord : ∀ z ∈ ball x₀ R₀, ∀ i : Fin 2,
      (fun w ↦ lameNavierOp lam mu U w i) =ᶠ[𝓝 z] fun w ↦ (-(c : ℂ)) * U w i := fun z hz i ↦
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw' ↦ by
      simpa only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using
        congrArg (fun v : C₂ ↦ v i) (eq_neg_of_add_eq_zero_left (hpde w hw'))
  have hUp_helm : ∀ y ∈ ball x₀ R₀, Δ Up y + c_p • Up y = 0 := fun y hy ↦ by
    have hdiv_helm : ∀ z ∈ ball x₀ R₀,
        planarScalarLaplacian (planarDiv U) z = -(c_p : ℂ) * planarDiv U z := fun z hz ↦ by
      have hd : planarDiv (lameNavierOp lam mu U) z = (-(c : ℂ)) * planarDiv U z := by
        rw [planarDiv_def, planarPartial_congr_nhds 0 (hL_coord z hz 0),
          planarPartial_congr_nhds 1 (hL_coord z hz 1),
          planarPartial_const_mul, planarPartial_const_mul, ← mul_add, ← planarDiv_def]
      rw [planarDiv_lameNavierOp (hU4.contDiffAt.of_le (by norm_num))] at hd
      push_cast at hd; simp only [c_p]; push_cast; field_simp [hpC]; linear_combination hd
    rw [laplacian_eq_planarVecLaplacian hUp_cd.contDiffAt]
    have hcoord : ∀ i : Fin 2, (planarVecLaplacian Up y + c_p • Up y) i = 0 := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, planarVecLaplacian_apply, Up, smul_eq_mul,
        Complex.real_smul, planarGrad_apply]
      rw [planarScalarLaplacian_const_mul,
        ← planarPartial_planarScalarLaplacian hdiv3.contDiffAt i,
        planarPartial_congr_nhds i (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hdiv_helm),
        planarPartial_const_mul]
      push_cast; ring
    exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)
  have hUs_helm : ∀ y ∈ ball x₀ R₀, Δ Us y + c_s • Us y = 0 := fun y hy ↦ by
    have hcurl_helm : ∀ z ∈ ball x₀ R₀,
        planarScalarLaplacian (planarCurl U) z = -(c_s : ℂ) * planarCurl U z := fun z hz ↦ by
      have hc' : planarCurl (lameNavierOp lam mu U) z = (-(c : ℂ)) * planarCurl U z := by
        rw [planarCurl_def, planarPartial_congr_nhds 0 (hL_coord z hz 1),
          planarPartial_congr_nhds 1 (hL_coord z hz 0),
          planarPartial_const_mul, planarPartial_const_mul, ← mul_sub, ← planarCurl_def]
      rw [planarCurl_lameNavierOp (hU4.contDiffAt.of_le (by norm_num))] at hc'
      simp only [c_s]; push_cast; field_simp [hmC]; linear_combination hc'
    rw [laplacian_eq_planarVecLaplacian hUs_cd.contDiffAt]
    apply euclideanFinTwo_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, planarVecLaplacian_apply, Us, smul_eq_mul,
        Complex.real_smul, planarRotGrad_zero_apply, PiLp.zero_apply]
      rw [planarScalarLaplacian_const_mul,
        ← planarPartial_planarScalarLaplacian hcurl3.contDiffAt 1,
        planarPartial_congr_nhds 1 (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hcurl_helm),
        planarPartial_const_mul]
      push_cast; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, planarVecLaplacian_apply, Us, smul_eq_mul,
        Complex.real_smul, planarRotGrad_one_apply, PiLp.zero_apply]
      rw [show (fun z ↦ ((c_s⁻¹ : ℝ) : ℂ) * -planarPartial 0 (planarCurl U) z) =
            fun z ↦ (-((c_s⁻¹ : ℝ) : ℂ)) * planarPartial 0 (planarCurl U) z from
          funext fun _ ↦ by ring,
        planarScalarLaplacian_const_mul,
        ← planarPartial_planarScalarLaplacian hcurl3.contDiffAt 0,
        planarPartial_congr_nhds 0 (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hcurl_helm),
        planarPartial_const_mul]
      push_cast; ring
  exact ⟨hUp_cd, hUs_cd, hsplit, hUp_helm, hUs_helm⟩

private lemma exists_analyticOnNhd_ball_ae_eq_of_ne_zero {lam mu c : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hc : c ≠ 0) (hlm : lam + mu ≠ 0) {Ω : Opens E₂}
    {u : E₂ → C₂} (hw : IsWeakConstNavierEqOn lam mu c Ω u 0) {x₀ : E₂} {R : ℝ} (hR : 0 < R)
    (hxΩ : closedBall x₀ (4 * R) ⊆ (Ω : Set E₂)) :
    ∃ v : E₂ → C₂, AnalyticOnNhd ℝ v (ball x₀ R) ∧ u =ᵐ[volume.restrict (ball x₀ R)] v := by
  set c_p : ℝ := c / (lam + 2 * mu); set c_s : ℝ := c / mu
  have hcp_ne_cs : c_p ≠ c_s := fun h ↦
    hlm (by nlinarith [mul_left_cancel₀ hc ((div_eq_div_iff hell.2.ne' hell.1.ne').mp h)])
  obtain ⟨r, hr, h2r_le, hcp_bd, hcs_bd, hdet⟩ :=
    exists_radius_weberDiskCoeff_det_ne_zero hcp_ne_cs (show 0 < 2 * R by positivity)
  set f := (closedBall x₀ (4 * R)).indicator u
  obtain ⟨hf, U, hU_sm, hU_int, hU_pde, hL1, hae⟩ := exists_mollified_seq_of_weak hw hR hxΩ
  set Up : ℕ → E₂ → C₂ := fun n y ↦ (-(c_p⁻¹ : ℝ) : ℂ) • planarGrad (planarDiv (U n)) y
  set Us : ℕ → E₂ → C₂ := fun n y ↦ ((c_s⁻¹ : ℝ) : ℂ) • planarRotGrad (planarCurl (U n)) y
  have hsp_all := fun n ↦
    helmholtz_split_of_lameNavierOp_add_smul_eq_zero hell hc (hU_sm n) (hU_pde n)
  have hUp_sm : ∀ n, ContDiff ℝ 2 (Up n) := fun n ↦ (hsp_all n).1
  have hUs_sm : ∀ n, ContDiff ℝ 2 (Us n) := fun n ↦ (hsp_all n).2.1
  have hsplit : ∀ n, ∀ y ∈ ball x₀ (3 * R), U n y = Up n y + Us n y := fun n ↦ (hsp_all n).2.2.1
  have hUp_helm : ∀ n, ∀ y ∈ ball x₀ (3 * R), Δ (Up n) y + c_p • Up n y = 0 :=
    fun n ↦ (hsp_all n).2.2.2.1
  have hUs_helm : ∀ n, ∀ y ∈ ball x₀ (3 * R), Δ (Us n) y + c_s • Us n y = 0 :=
    fun n ↦ (hsp_all n).2.2.2.2
  set d₁ : ℝ := weberDiskCoeff c_p r; set d₂ : ℝ := weberDiskCoeff c_s r
  set D₁ : ℝ := weberDiskCoeff c_p (2 * r); set D₂ : ℝ := weberDiskCoeff c_s (2 * r)
  set ΔW : ℝ := d₁ * D₂ - d₂ * D₁
  set A₁ : ℕ → E₂ → C₂ := fun n y ↦ ⨍ z in ball y r, U n z ∂volume
  set A₂ : ℕ → E₂ → C₂ := fun n y ↦ ⨍ z in ball y (2 * r), U n z ∂volume
  set F₁ : E₂ → C₂ := fun y ↦ ⨍ z in ball y r, f z ∂volume
  set F₂ : E₂ → C₂ := fun y ↦ ⨍ z in ball y (2 * r), f z ∂volume
  have hA₁_unif := tendstoUniformlyOn_setAverage_ball (s := ball x₀ R) r hU_int hf hL1
  have hA₂_unif := tendstoUniformlyOn_setAverage_ball (s := ball x₀ R) (2 * r) hU_int hf hL1
  have hW_inv : ∀ n, ∀ y ∈ ball x₀ R,
      Up n y = (D₂ / ΔW) • A₁ n y + (-d₂ / ΔW) • A₂ n y ∧
      Us n y = (-D₁ / ΔW) • A₁ n y + (d₁ / ΔW) • A₂ n y := fun n y hy ↦ by
    have havg : ∀ {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hle : ρ₀ ≤ 2 * R)
        (hb_p : |c_p| * ρ₀ ^ 2 ≤ 1) (hb_s : |c_s| * ρ₀ ^ 2 ≤ 1),
        (⨍ z in ball y ρ₀, U n z ∂volume) =
          weberDiskCoeff c_p ρ₀ • Up n y + weberDiskCoeff c_s ρ₀ • Us n y :=
      fun {ρ₀} hρ₀ hle hb_p hb_s ↦ by
        have hsub : closedBall y ρ₀ ⊆ ball x₀ (3 * R) := fun z hz ↦ by
          rw [mem_ball] at hy ⊢; linarith [dist_triangle z y x₀, mem_closedBall.1 hz, hle]
        have hi_p : IntegrableOn (Up n) (ball y ρ₀) volume :=
          ((hUp_sm n).continuous.continuousOn.integrableOn_compact
            (isCompact_closedBall y ρ₀)).mono_set ball_subset_closedBall
        have hi_s : IntegrableOn (Us n) (ball y ρ₀) volume :=
          ((hUs_sm n).continuous.continuousOn.integrableOn_compact
            (isCompact_closedBall y ρ₀)).mono_set ball_subset_closedBall
        rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ fun z hz ↦
            (hsplit n z (hsub (ball_subset_closedBall hz))).trans (Pi.add_apply _ _ _).symm),
          average_add hi_p hi_s,
          setAverage_ball_eq_weberDiskCoeff_smul hsub hρ₀ (hUp_sm n).contDiffOn (hUp_helm n) hb_p,
          setAverage_ball_eq_weberDiskCoeff_smul hsub hρ₀ (hUs_sm n).contDiffOn (hUs_helm n) hb_s]
    have havg1 : A₁ n y = d₁ • Up n y + d₂ • Us n y := havg hr (by linarith)
      ((mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)).trans hcp_bd)
      ((mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)).trans hcs_bd)
    have havg2 : A₂ n y = D₁ • Up n y + D₂ • Us n y :=
      havg (by positivity) h2r_le hcp_bd hcs_bd
    constructor
    · rw [havg1, havg2]
      have hc1 : (D₂ / ΔW) * d₁ + (-d₂ / ΔW) * D₁ = 1 := by field_simp [hdet]; simp only [ΔW]; ring
      calc Up n y = ((D₂ / ΔW) * d₁ + (-d₂ / ΔW) * D₁) • Up n y +
            ((D₂ / ΔW) * d₂ + (-d₂ / ΔW) * D₂) • Us n y := by
            rw [hc1, show (D₂ / ΔW) * d₂ + (-d₂ / ΔW) * D₂ = 0 by ring, one_smul, zero_smul,
              add_zero]
        _ = _ := by module
    · rw [havg1, havg2]
      have hc2 : (-D₁ / ΔW) * d₂ + (d₁ / ΔW) * D₂ = 1 := by field_simp [hdet]; simp only [ΔW]; ring
      calc Us n y = ((-D₁ / ΔW) * d₁ + (d₁ / ΔW) * D₁) • Up n y +
            ((-D₁ / ΔW) * d₂ + (d₁ / ΔW) * D₂) • Us n y := by
            rw [show (-D₁ / ΔW) * d₁ + (d₁ / ΔW) * D₁ = 0 by ring, hc2, zero_smul, one_smul,
              zero_add]
        _ = _ := by module
  set up_lim : E₂ → C₂ := fun y ↦ (D₂ / ΔW) • F₁ y + (-d₂ / ΔW) • F₂ y
  set us_lim : E₂ → C₂ := fun y ↦ (-D₁ / ΔW) • F₁ y + (d₁ / ΔW) • F₂ y
  have hup_unif : TendstoUniformlyOn Up up_lim atTop (ball x₀ R) :=
    (tendstoUniformlyOn_linear_comb (D₂ / ΔW) (-d₂ / ΔW) hA₁_unif hA₂_unif).congr
      (Eventually.of_forall fun n y hy ↦ (hW_inv n y hy).1.symm)
  have hus_unif : TendstoUniformlyOn Us us_lim atTop (ball x₀ R) :=
    (tendstoUniformlyOn_linear_comb (-D₁ / ΔW) (d₁ / ΔW) hA₁_unif hA₂_unif).congr
      (Eventually.of_forall fun n y hy ↦ (hW_inv n y hy).2.symm)
  have hup_cont : ContinuousOn up_lim (ball x₀ R) :=
    hup_unif.continuousOn ((Eventually.of_forall fun n ↦
      (hUp_sm n).continuous.continuousOn).frequently)
  have hus_cont : ContinuousOn us_lim (ball x₀ R) :=
    hus_unif.continuousOn ((Eventually.of_forall fun n ↦
      (hUs_sm n).continuous.continuousOn).frequently)
  set B : Opens E₂ := ⟨ball x₀ R, isOpen_ball⟩
  have hup_weak : IsWeakHelmholtzOn c_p B up_lim :=
    isWeakHelmholtzOn_of_tendstoUniformlyOn
      (fun n ↦ IsWeakHelmholtzOn.of_contDiffOn (hUp_sm n).contDiffOn
        fun y hy ↦ hUp_helm n y (ball_subset_ball (by linarith) hy)) hup_cont hup_unif
  have hus_weak : IsWeakHelmholtzOn c_s B us_lim :=
    isWeakHelmholtzOn_of_tendstoUniformlyOn
      (fun n ↦ IsWeakHelmholtzOn.of_contDiffOn (hUs_sm n).contDiffOn
        fun y hy ↦ hUs_helm n y (ball_subset_ball (by linarith) hy)) hus_cont hus_unif
  have hsum_unif : TendstoUniformlyOn U (fun y ↦ up_lim y + us_lim y) atTop (ball x₀ R) :=
    (tendstoUniformlyOn_linear_comb 1 1 hup_unif hus_unif).congr
      (Eventually.of_forall fun n y hy ↦ by
        simp [hsplit n y (ball_subset_ball (by linarith) hy)]) |>
      fun h ↦ h.congr_right fun y _ ↦ by simp
  refine ⟨fun y ↦ up_lim y + us_lim y,
    (hup_weak.analyticOnNhd hup_cont).add (hus_weak.analyticOnNhd hus_cont), ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy hyx using tendsto_nhds_unique (hy hyx) (hsum_unif.tendsto_at hyx)

private lemma glue_local_analyticOnNhd_ae_eq {Ω : Opens E₂} {u : E₂ → C₂}
    (hloc : ∀ x ∈ (Ω : Set E₂), ∃ R > 0, ball x R ⊆ (Ω : Set E₂) ∧
      ∃ v : E₂ → C₂, AnalyticOnNhd ℝ v (ball x R) ∧ u =ᵐ[volume.restrict (ball x R)] v) :
    ∃ v : E₂ → C₂, AnalyticOnNhd ℝ v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  classical
  choose! R hR hRsub v hv hvu using hloc
  have hagree : ∀ x₁ ∈ (Ω : Set E₂), ∀ x₂ ∈ (Ω : Set E₂),
      EqOn (v x₁) (v x₂) (ball x₁ (R x₁) ∩ ball x₂ (R x₂)) := fun x₁ hx₁ x₂ hx₂ ↦ by
    have h1 : u =ᵐ[volume.restrict (ball x₁ (R x₁) ∩ ball x₂ (R x₂))] v x₁ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvu x₁ hx₁)
    have h2 : u =ᵐ[volume.restrict (ball x₁ (R x₁) ∩ ball x₂ (R x₂))] v x₂ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hvu x₂ hx₂)
    exact Measure.eqOn_open_of_ae_eq (h1.symm.trans h2) (isOpen_ball.inter isOpen_ball)
      ((hv x₁ hx₁).continuousOn.mono inter_subset_left)
      ((hv x₂ hx₂).continuousOn.mono inter_subset_right)
  set V : E₂ → C₂ := fun y ↦ v y y
  have hV_eq : ∀ x ∈ (Ω : Set E₂), EqOn V (v x) (ball x (R x)) := fun x hx y hy ↦
    hagree y (hRsub x hx hy) x hx ⟨mem_ball_self (hR y (hRsub x hx hy)), hy⟩
  refine ⟨V, fun x hx ↦ ((hv x hx) x (mem_ball_self (hR x hx))).congr
      (eventually_of_mem (ball_mem_nhds x (hR x hx)) fun _ hy ↦ (hV_eq x hx hy).symm), ?_⟩
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨hxΩ, -⟩ := Classical.not_imp.1 hx
  refine ⟨_ ∩ ball x (R x), inter_mem_nhdsWithin _ (ball_mem_nhds x (hR x hxΩ)), ?_⟩
  have hx' := (ae_restrict_iff' measurableSet_ball).1 (hvu x hxΩ)
  rw [ae_iff] at hx'
  refine measure_mono_null (fun y ⟨hy, hyB⟩ ↦ ?_) hx'
  obtain ⟨-, hyuv⟩ := Classical.not_imp.1 hy
  exact Classical.not_imp.2 ⟨hyB, by rwa [← hV_eq x hxΩ hyB]⟩

end LocalAnalyticity

/-! ### Petrowsky Real-Analyticity and Unique Continuation for Planar Navier–Lamé Systems -/
section NavierPetrowsky

variable {lam mu c : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}

/-- **Petrowsky interior real-analyticity for weak constant-coefficient planar Navier–Lamé
solutions.** Under strong ellipticity (`0 < μ` and `0 < λ + 2 μ`), any weak solution of
`L_{λ,μ} u + c u = 0` on an open set `Ω ⊆ ℝ²` agrees almost everywhere on `Ω` with a real-analytic
(hence `C^∞`) classical solution on `Ω`. -/
theorem IsWeakConstNavierEqOn.exists_analyticOnNhd_ae_eq (hell : IsPlanarStronglyElliptic lam mu)
    (hu : IsWeakConstNavierEqOn lam mu c Ω u 0) :
    ∃ u_an : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      AnalyticOnNhd ℝ u_an Ω ∧ ContDiffOn ℝ ∞ u_an Ω ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          lameNavierOp lam mu u_an x + (c : ℂ) • u_an x = 0) ∧
        u =ᵐ[volume.restrict Ω] u_an := by
  have hex : ∃ u_an : E₂ → C₂, AnalyticOnNhd ℝ u_an Ω ∧ u =ᵐ[volume.restrict Ω] u_an := by
    by_cases hlm : lam + mu = 0
    · exact exists_analyticOnNhd_ae_eq_of_lam_add_mu_eq_zero hell.1 hlm hu
    · refine glue_local_analyticOnNhd_ae_eq fun x hx ↦ ?_
      obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
      have h4 : closedBall x (4 * (r / 4)) ⊆ (Ω : Set E₂) := by
        rwa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      have hsub : ball x (r / 4) ⊆ (Ω : Set E₂) :=
        (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hrΩ)
      by_cases hc : c = 0
      · subst hc; exact ⟨r / 4, by positivity, hsub,
          exists_analyticOnNhd_ball_ae_eq_of_zero hell hu (by positivity) h4⟩
      · exact ⟨r / 4, by positivity, hsub,
          exists_analyticOnNhd_ball_ae_eq_of_ne_zero hell hc hlm hu (by positivity) h4⟩
  obtain ⟨u_an, han, hae⟩ := hex
  have hcd : ContDiffOn ℝ ∞ u_an Ω := han.contDiffOn Ω.isOpen.uniqueDiffOn
  have hw_an : IsWeakConstNavierEqOn lam mu c Ω u_an 0 :=
    hu.congr_ae hae EventuallyEq.rfl EventuallyEq.rfl
  refine ⟨u_an, han, hcd, fun x hx ↦ ?_, hae⟩
  simpa using eq_of_isWeakNavierEqOn_of_contDiffOn (hcd.of_le (by simp))
    continuousOn_const continuousOn_const hw_an x hx

/-- **Petrowsky interior real-analyticity for continuous weak planar Navier–Lamé solutions.** -/
theorem IsWeakConstNavierEqOn.analyticOnNhd (hell : IsPlanarStronglyElliptic lam mu)
    (hu : IsWeakConstNavierEqOn lam mu c Ω u 0) (hcont : ContinuousOn u Ω) :
    AnalyticOnNhd ℝ u Ω ∧ ContDiffOn ℝ ∞ u Ω ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        lameNavierOp lam mu u x + (c : ℂ) • u x = 0) := by
  obtain ⟨u_an, han, _, _, hae⟩ := hu.exists_analyticOnNhd_ae_eq hell
  have heq : EqOn u u_an Ω := Measure.eqOn_open_of_ae_eq hae Ω.isOpen hcont han.continuousOn
  have hu_an : AnalyticOnNhd ℝ u Ω := fun x hx ↦
    (han x hx).congr (eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ (heq hy).symm)
  have hu_cd : ContDiffOn ℝ ∞ u Ω := hu_an.contDiffOn Ω.isOpen.uniqueDiffOn
  refine ⟨hu_an, hu_cd, fun x hx ↦ ?_⟩
  simpa using eq_of_isWeakNavierEqOn_of_contDiffOn (hu_cd.of_le (by simp))
    continuousOn_const continuousOn_const hu x hx

/-- **Unique continuation for weak constant-coefficient planar Navier–Lamé solutions** on
preconnected open `Ω ⊆ ℝ²`: if `u = 0` a.e. on some open ball inside `Ω`, then `u = 0` a.e. on
`Ω`. -/
theorem IsWeakConstNavierEqOn.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball
    (hell : IsPlanarStronglyElliptic lam mu) (hu : IsWeakConstNavierEqOn lam mu c Ω u 0)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) (hsub : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hball : u =ᵐ[volume.restrict (ball x₀ r)] 0) :
    u =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨u_an, han, _, _, hae⟩ := hu.exists_analyticOnNhd_ae_eq hell
  have h1 : u =ᵐ[volume.restrict (ball x₀ r)] u_an := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hv_eq : EqOn u_an 0 (ball x₀ r) := Measure.eqOn_open_of_ae_eq (h1.symm.trans hball)
    isOpen_ball (han.continuousOn.mono hsub) continuousOn_const
  have hv_zero : EqOn u_an 0 Ω := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx₀
    (eventually_of_mem (ball_mem_nhds x₀ hr) hv_eq)
  exact hae.trans ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (ae_of_all _ fun _ hx ↦ hv_zero hx))

/-- **Unique continuation for continuous weak planar Navier–Lamé solutions** on preconnected open
`Ω ⊆ ℝ²`: vanishing on an open ball inside `Ω` forces vanishing everywhere on `Ω`. -/
theorem IsWeakConstNavierEqOn.eqOn_zero_of_isPreconnected_of_eqOn_zero_ball
    (hell : IsPlanarStronglyElliptic lam mu) (hu : IsWeakConstNavierEqOn lam mu c Ω u 0)
    (hcont : ContinuousOn u Ω) (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) (hsub : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hball : EqOn u 0 (ball x₀ r)) : EqOn u 0 Ω :=
  Measure.eqOn_open_of_ae_eq
    (hu.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball hell hconn hx₀ hr hsub
      ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hball)))
    Ω.isOpen hcont continuousOn_const

private lemma isWeakConstNavierEqOn_of_isWeakKupradzeOn {rho omega : ℝ}
    (hu : IsWeakKupradzeOn lam mu (fun _ ↦ rho) omega Ω u) :
    IsWeakConstNavierEqOn lam mu (rho * omega ^ 2) Ω u 0 := by
  rw [isWeakConstNavierEqOn_iff]; rw [isWeakKupradzeOn_iff] at hu
  exact ⟨hu.1, locallyIntegrableOn_zero, fun ψ ↦ by simpa using hu.2.2 ψ⟩

/-- **Petrowsky interior real-analyticity (a.e. representative) for constant-density weak
Kupradze–Navier solutions.** -/
theorem IsWeakKupradzeOn.exists_analyticOnNhd_ae_eq {rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu)
    (hu : IsWeakKupradzeOn lam mu (fun _ ↦ rho) omega Ω u) :
    ∃ u_an : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      AnalyticOnNhd ℝ u_an Ω ∧ ContDiffOn ℝ ∞ u_an Ω ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          kupradzeNavierOp lam mu rho omega u_an x = 0) ∧
        u =ᵐ[volume.restrict Ω] u_an := by
  obtain ⟨u_an, han, hcd, hpde, hae⟩ :=
    (isWeakConstNavierEqOn_of_isWeakKupradzeOn hu).exists_analyticOnNhd_ae_eq hell
  exact ⟨u_an, han, hcd, fun x hx ↦ by simpa [kupradzeNavierOp_def] using hpde x hx, hae⟩

/-- **Petrowsky interior real-analyticity for continuous constant-density weak Kupradze–Navier
solutions.** -/
theorem IsWeakKupradzeOn.analyticOnNhd {rho omega : ℝ} (hell : IsPlanarStronglyElliptic lam mu)
    (hu : IsWeakKupradzeOn lam mu (fun _ ↦ rho) omega Ω u) (hcont : ContinuousOn u Ω) :
    AnalyticOnNhd ℝ u Ω ∧ ContDiffOn ℝ ∞ u Ω ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        kupradzeNavierOp lam mu rho omega u x = 0) := by
  obtain ⟨han, hcd, hpde⟩ :=
    (isWeakConstNavierEqOn_of_isWeakKupradzeOn hu).analyticOnNhd hell hcont
  exact ⟨han, hcd, fun x hx ↦ by simpa [kupradzeNavierOp_def] using hpde x hx⟩

/-- **Unique continuation for continuous constant-density weak Kupradze–Navier solutions** on
preconnected open `Ω ⊆ ℝ²`. -/
theorem IsWeakKupradzeOn.eqOn_zero_of_isPreconnected_of_eqOn_zero_ball {rho omega : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu)
    (hu : IsWeakKupradzeOn lam mu (fun _ ↦ rho) omega Ω u) (hcont : ContinuousOn u Ω)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) (hsub : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hball : EqOn u 0 (ball x₀ r)) : EqOn u 0 Ω :=
  (isWeakConstNavierEqOn_of_isWeakKupradzeOn hu).eqOn_zero_of_isPreconnected_of_eqOn_zero_ball
    hell hcont hconn hx₀ hr hsub hball

end NavierPetrowsky

end Elasticity
