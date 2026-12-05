module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.TietzeExtension
import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedPartition
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Unbounded-Domain Neumann-Compatible $C^{2,\delta'}$ Initial-Datum Approximation

Approximates an arbitrary bounded continuous initial datum $u_0 \in C^0_b(\overline{\Omega})$ on a
(possibly unbounded, possibly boundaryless) open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$)
with uniformly $C^{3,\alpha}$ defining-function boundary by a sequence $u_{0,k}$ satisfying:
1. $u_{0,k} \in C^{2,\delta'}(\overline{\Omega})$ (`MemSpatialC2Holder δ' Ω (u₀_seq k)`),
2. global $C^2_b(\mathbb{R}^d)$ slice bounds $|u_{0,k}|, \|\nabla u_{0,k}\|, |\Delta u_{0,k}| \le
   M_{\mathrm{glob}}(k)$ on all of $\mathbb{R}^d$,
3. uniform $C^0$ preservation $|u_{0,k}(x)| \le M_0$ on $\overline{\Omega}$,
4. exact homogeneous Neumann compatibility
   $\langle \nabla u_{0,k}(q), -\nu_{\mathrm{in}}(q) \rangle = 0$ on $\partial\Omega$, and
5. locally uniform convergence $u_{0,k} \to u_0$ on $\overline{\Omega} \cap \overline{B(0, R)}$
   for every $R > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti
open scoped Convolution ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

open TauCeti.PDE

namespace PaperLib.PDE

section UnboundedInitialApprox

private abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin d)

private local instance instNormedGradInit (d : ℕ) :
    NormedAddCommGroup (Amb d →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceGradInit (d : ℕ) :
    NormedSpace ℝ (Amb d →L[ℝ] ℝ) := inferInstance

private local instance instNormedHessInit (d : ℕ) :
    NormedAddCommGroup (Amb d →L[ℝ] Amb d →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceHessInit (d : ℕ) :
    NormedSpace ℝ (Amb d →L[ℝ] Amb d →L[ℝ] ℝ) := inferInstance

/-! ### 1. General $C^{2,\delta}$ Calculus Helpers -/

private lemma norm_bilin_le {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {M : ℝ} (hM : ‖B‖ ≤ M) (v : E₁) (w : E₂) :
    ‖B v w‖ ≤ M * ‖v‖ * ‖w‖ :=
  (B v).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))) (norm_nonneg w))

private lemma norm_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin d, ‖(EuclideanSpace.single i (1 : ℝ)) j‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_one]

private lemma holder_of_lip_and_bdd {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {δ L B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) {f : E → F}
    (hlip : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖) (hbdd : ∀ x, ‖f x‖ ≤ B) (a b : E) :
    ‖f a - f b‖ ≤ (L + 2 * B) * ‖a - b‖ ^ δ := by
  by_cases h1 : ‖a - b‖ ≤ 1
  · have hrpow : ‖a - b‖ ≤ ‖a - b‖ ^ δ := by
      by_cases h0 : ‖a - b‖ = 0
      · rw [h0, Real.zero_rpow hδ0.ne']
      · have hpos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hδ1
    exact (hlip a b).trans ((mul_le_mul_of_nonneg_left hrpow hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · push Not at h1
    have hge1 : 1 ≤ ‖a - b‖ ^ δ := Real.one_le_rpow h1.le hδ0.le
    calc ‖f a - f b‖ ≤ ‖f a‖ + ‖f b‖ := norm_sub_le (f a) (f b)
      _ ≤ B + B := add_le_add (hbdd a) (hbdd b)
      _ ≤ (L + 2 * B) * ‖a - b‖ ^ δ := by nlinarith

private lemma fderiv_eq_curryFin1_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    fderiv ℝ f = fun y ↦ continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 f y) := by
  funext y; ext v; simp

private lemma norm_comp_linearIsometryEquiv_left {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) (L : E →L[ℝ] F) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp L‖ = ‖L‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖e (L v)‖ ≤ ‖L‖ * ‖v‖
    rw [e.norm_map]; exact L.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 := (e.toContinuousLinearEquiv.toContinuousLinearMap.comp L).le_opNorm v
    change ‖e (L v)‖ ≤ _ at h1
    rwa [e.norm_map] at h1

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let e := continuousMultilinearCurryFin1 ℝ E F
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.differentiable_iteratedFDeriv (m := 1) (by norm_num)).differentiableAt
  have hfd : fderiv ℝ (fderiv ℝ f) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) x) := by
    rw [fderiv_eq_curryFin1_iteratedFDeriv f]
    exact (e.toContinuousLinearEquiv.hasFDerivAt.comp x hdiff1.hasFDerivAt).fderiv
  rw [hfd, norm_comp_linearIsometryEquiv_left, norm_fderiv_iteratedFDeriv]

private lemma norm_fderiv_fderiv_sub_eq_iteratedFDeriv_two_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (a b : E) :
    ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ =
      ‖iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b‖ := by
  let e1 := continuousMultilinearCurryFin1 ℝ E F
  let e2 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) F
  have hdiff1 : ∀ x, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x := fun x ↦
    (hf.differentiable_iteratedFDeriv (m := 1) (by norm_num)).differentiableAt
  have hfd2 : ∀ x, fderiv ℝ (fderiv ℝ f) x =
      e1.toContinuousLinearEquiv.toContinuousLinearMap.comp (e2 (iteratedFDeriv ℝ 2 f x)) :=
    fun x ↦ by
      rw [fderiv_eq_curryFin1_iteratedFDeriv f]
      exact (e1.toContinuousLinearEquiv.hasFDerivAt.comp x (hdiff1 x).hasFDerivAt).fderiv
  rw [hfd2 a, hfd2 b, ← ContinuousLinearMap.comp_sub, ← map_sub,
    norm_comp_linearIsometryEquiv_left, e2.norm_map]

private lemma comp_c2Holder_bounds {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {F : E₂ → E₃} {G : E₁ → E₂} (hF_cd : ContDiff ℝ 2 F) (hG_cd : ContDiff ℝ 2 G)
    {MF1 MF2 MFH MG1 MG2 MGH : ℝ}
    (hMF1 : 0 ≤ MF1) (hMF2 : 0 ≤ MF2) (hMFH : 0 ≤ MFH)
    (hMG1 : 0 ≤ MG1) (hMG2 : 0 ≤ MG2) (hMGH : 0 ≤ MGH)
    (hF1 : ∀ y, ‖fderiv ℝ F y‖ ≤ MF1) (hF2 : ∀ y, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ MF2)
    (hFH : ∀ y₁ y₂, ‖fderiv ℝ (fderiv ℝ F) y₁ - fderiv ℝ (fderiv ℝ F) y₂‖ ≤ MFH * ‖y₁ - y₂‖ ^ δ)
    (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ MG1) (hG2 : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ MG2)
    (hGH : ∀ x₁ x₂, ‖fderiv ℝ (fderiv ℝ G) x₁ - fderiv ℝ (fderiv ℝ G) x₂‖ ≤ MGH * ‖x₁ - x₂‖ ^ δ) :
    ContDiff ℝ 2 (F ∘ G) ∧
    (∀ x, ‖fderiv ℝ (F ∘ G) x‖ ≤ MF1 * MG1) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (F ∘ G)) x‖ ≤ MF2 * MG1 ^ 2 + MF1 * MG2) ∧
    ∀ a b, ‖fderiv ℝ (fderiv ℝ (F ∘ G)) a - fderiv ℝ (fderiv ℝ (F ∘ G)) b‖ ≤
      (MFH * MG1 ^ δ * MG1 ^ 2 + MF2 * (2 * MG1) * (MG2 + 2 * MG1) +
        (MF2 * MG1 + 2 * MF1) * MG2 + MF1 * MGH) * ‖a - b‖ ^ δ := by
  have hGlip : ∀ a b, ‖G a - G b‖ ≤ MG1 * ‖a - b‖ := fun a b ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hG_cd.differentiable (by norm_num) x) (fun x _ ↦ hG1 x) trivial trivial
  have hF1_hol : ∀ a b, ‖fderiv ℝ F (G a) - fderiv ℝ F (G b)‖ ≤
      (MF2 * MG1 + 2 * MF1) * ‖a - b‖ ^ δ := fun a b ↦
    holder_of_lip_and_bdd hδ0 hδ1 (by positivity) hMF1
      (fun x y ↦ (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hF_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
        (fun z _ ↦ hF2 z) trivial trivial).trans
        ((mul_le_mul_of_nonneg_left (hGlip x y) hMF2).trans_eq (by ring)))
      (fun x ↦ hF1 (G x)) a b
  have hG1_hol : ∀ a b, ‖fderiv ℝ G a - fderiv ℝ G b‖ ≤
      (MG2 + 2 * MG1) * ‖a - b‖ ^ δ := fun a b ↦
    holder_of_lip_and_bdd hδ0 hδ1 hMG2 hMG1
      (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hG_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
        (fun z _ ↦ hG2 z) trivial trivial) hG1 a b
  refine ⟨hF_cd.comp hG_cd, fun x ↦ ?_, fun x ↦ ?_, fun a b ↦ ?_⟩
  · rw [fderiv_comp x (hF_cd.differentiable (by norm_num) (G x))
      (hG_cd.differentiable (by norm_num) x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hF1 _) (hG1 _) (norm_nonneg _) hMF1)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [fderiv_fderiv_comp_apply hF_cd.contDiffAt hG_cd.contDiffAt v w]
    have hv := ((fderiv ℝ G x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hG1 x) (norm_nonneg v))
    have hw := ((fderiv ℝ G x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hG1 x) (norm_nonneg w))
    have ht1 : ‖fderiv ℝ (fderiv ℝ F) (G x) (fderiv ℝ G x v) (fderiv ℝ G x w)‖ ≤
        MF2 * MG1 ^ 2 * ‖v‖ * ‖w‖ :=
      (norm_bilin_le _ (hF2 _) _ _).trans (by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hv hMF2) hw (norm_nonneg _) (by positivity)
        linarith only [h])
    have ht2 : ‖fderiv ℝ F (G x) (fderiv ℝ (fderiv ℝ G) x v w)‖ ≤ MF1 * MG2 * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ F (G x)).le_opNorm _).trans
        ((mul_le_mul (hF1 _) (norm_bilin_le _ (hG2 x) v w) (norm_nonneg _) hMF1).trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [_root_.sub_apply]
    rw [fderiv_fderiv_comp_apply hF_cd.contDiffAt hG_cd.contDiffAt v w,
      fderiv_fderiv_comp_apply hF_cd.contDiffAt hG_cd.contDiffAt v w]
    set A₁ := fderiv ℝ (fderiv ℝ F) (G a)
    set A₂ := fderiv ℝ (fderiv ℝ F) (G b)
    set u₁ := fderiv ℝ G a v
    set u₂ := fderiv ℝ G b v
    set z₁ := fderiv ℝ G a w
    set z₂ := fderiv ℝ G b w
    set B₁ := fderiv ℝ F (G a)
    set B₂ := fderiv ℝ F (G b)
    set H₁ := fderiv ℝ (fderiv ℝ G) a v w
    set H₂ := fderiv ℝ (fderiv ℝ G) b v w
    have hsplit : (A₁ u₁ z₁ + B₁ H₁) - (A₂ u₂ z₂ + B₂ H₂) =
        ((A₁ - A₂) u₁ z₁ + A₂ (u₁ - u₂) z₁ + A₂ u₂ (z₁ - z₂)) +
          ((B₁ - B₂) H₁ + B₂ (H₁ - H₂)) := by
      simp only [_root_.sub_apply, map_sub]; abel
    rw [hsplit]
    have hu1 : ‖u₁‖ ≤ MG1 * ‖v‖ :=
      (fderiv ℝ G a).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hG1 a) (norm_nonneg v))
    have hu2 : ‖u₂‖ ≤ MG1 * ‖v‖ :=
      (fderiv ℝ G b).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hG1 b) (norm_nonneg v))
    have hz1 : ‖z₁‖ ≤ MG1 * ‖w‖ :=
      (fderiv ℝ G a).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (hG1 a) (norm_nonneg w))
    have hdu : ‖u₁ - u₂‖ ≤ (MG2 + 2 * MG1) * ‖a - b‖ ^ δ * ‖v‖ :=
      (fderiv ℝ G a - fderiv ℝ G b).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (hG1_hol a b) (norm_nonneg v))
    have hdz : ‖z₁ - z₂‖ ≤ (MG2 + 2 * MG1) * ‖a - b‖ ^ δ * ‖w‖ :=
      (fderiv ℝ G a - fderiv ℝ G b).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right (hG1_hol a b) (norm_nonneg w))
    have hdA : ‖A₁ - A₂‖ ≤ MFH * MG1 ^ δ * ‖a - b‖ ^ δ :=
      (hFH (G a) (G b)).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hGlip a b) hδ0.le) hMFH).trans_eq
        (by rw [Real.mul_rpow hMG1 (norm_nonneg _)]; ring))
    have ht1 : ‖(A₁ - A₂) u₁ z₁‖ ≤ MFH * MG1 ^ δ * MG1 ^ 2 * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ :=
      (norm_bilin_le _ hdA u₁ z₁).trans (by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hu1
          (show 0 ≤ MFH * MG1 ^ δ * ‖a - b‖ ^ δ by positivity)) hz1
          (norm_nonneg _) (by positivity)
        linarith only [h])
    have ht2 : ‖A₂ (u₁ - u₂) z₁‖ ≤ MF2 * MG1 * (MG2 + 2 * MG1) * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ :=
      (norm_bilin_le _ (hF2 _) _ _).trans (by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hdu hMF2) hz1
          (norm_nonneg _) (by positivity)
        linarith only [h])
    have ht3 : ‖A₂ u₂ (z₁ - z₂)‖ ≤ MF2 * MG1 * (MG2 + 2 * MG1) * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ :=
      (norm_bilin_le _ (hF2 _) _ _).trans (by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hu2 hMF2) hdz
          (norm_nonneg _) (by positivity)
        linarith only [h])
    have ht4 : ‖(B₁ - B₂) H₁‖ ≤ (MF2 * MG1 + 2 * MF1) * MG2 * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ :=
      ((B₁ - B₂).le_opNorm H₁).trans ((mul_le_mul (hF1_hol a b) (norm_bilin_le _ (hG2 a) v w)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht5 : ‖B₂ (H₁ - H₂)‖ ≤ MF1 * MGH * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ :=
      (B₂.le_opNorm _).trans ((mul_le_mul (hF1 _) (norm_bilin_le _ (hGH a b) v w)
        (norm_nonneg _) hMF1).trans_eq (by ring))
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (norm_add_le _ _))).trans ?_
    linarith only [ht1, ht2, ht3, ht4, ht5]

private lemma mul_c2Holder_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {φ ψ : E → ℝ} (hφ_cd : ContDiff ℝ 2 φ) (hψ_cd : ContDiff ℝ 2 ψ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ0 : ∀ x, |φ x| ≤ A) (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ A)
    (hφ2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A)
    (hφH : ∀ a b, ‖fderiv ℝ (fderiv ℝ φ) a - fderiv ℝ (fderiv ℝ φ) b‖ ≤ A * ‖a - b‖ ^ δ)
    (hψ0 : ∀ x, |ψ x| ≤ B) (hψ1 : ∀ x, ‖fderiv ℝ ψ x‖ ≤ B)
    (hψ2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ B)
    (hψH : ∀ a b, ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ ≤ B * ‖a - b‖ ^ δ) :
    ContDiff ℝ 2 (fun x ↦ φ x * ψ x) ∧
    (∀ x, |φ x * ψ x| ≤ A * B) ∧
    (∀ x, ‖fderiv ℝ (fun y ↦ φ y * ψ y) x‖ ≤ 2 * A * B) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ φ y * ψ y)) x‖ ≤ 4 * A * B) ∧
    ∀ a b, ‖fderiv ℝ (fderiv ℝ (fun y ↦ φ y * ψ y)) a -
        fderiv ℝ (fderiv ℝ (fun y ↦ φ y * ψ y)) b‖ ≤ 24 * A * B * ‖a - b‖ ^ δ := by
  have hφ0_hol : ∀ a b, |φ a - φ b| ≤ 3 * A * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [Real.norm_eq_abs, show A + 2 * A = 3 * A by ring] using
      holder_of_lip_and_bdd hδ0 hδ1 hA hA
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hφ_cd.differentiable (by norm_num) z) (fun z _ ↦ hφ1 z) trivial trivial)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hφ0 x) a b
  have hψ0_hol : ∀ a b, |ψ a - ψ b| ≤ 3 * B * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [Real.norm_eq_abs, show B + 2 * B = 3 * B by ring] using
      holder_of_lip_and_bdd hδ0 hδ1 hB hB
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hψ_cd.differentiable (by norm_num) z) (fun z _ ↦ hψ1 z) trivial trivial)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hψ0 x) a b
  have hφ1_hol : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ 3 * A * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [show A + 2 * A = 3 * A by ring] using
      holder_of_lip_and_bdd hδ0 hδ1 hA hA
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hφ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
          (fun z _ ↦ hφ2 z) trivial trivial) hφ1 a b
  have hψ1_hol : ∀ a b, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ 3 * B * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [show B + 2 * B = 3 * B by ring] using
      holder_of_lip_and_bdd hδ0 hδ1 hB hB
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hψ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
          (fun z _ ↦ hψ2 z) trivial trivial) hψ1 a b
  have hD1φ : ∀ x u, |fderiv ℝ φ x u| ≤ A * ‖u‖ := fun x u ↦ by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ φ x).le_opNorm u |>.trans
      (mul_le_mul_of_nonneg_right (hφ1 x) (norm_nonneg u))
  have hD1ψ : ∀ x u, |fderiv ℝ ψ x u| ≤ B * ‖u‖ := fun x u ↦ by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ ψ x).le_opNorm u |>.trans
      (mul_le_mul_of_nonneg_right (hψ1 x) (norm_nonneg u))
  have hD2φ : ∀ x v w, |fderiv ℝ (fderiv ℝ φ) x v w| ≤ A * ‖v‖ * ‖w‖ := fun x v w ↦ by
    rw [← Real.norm_eq_abs]; exact norm_bilin_le _ (hφ2 x) v w
  have hD2ψ : ∀ x v w, |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ B * ‖v‖ * ‖w‖ := fun x v w ↦ by
    rw [← Real.norm_eq_abs]; exact norm_bilin_le _ (hψ2 x) v w
  refine ⟨hφ_cd.mul hψ_cd,
    fun x ↦ by rw [abs_mul]; exact mul_le_mul (hφ0 x) (hψ0 x) (abs_nonneg _) hA,
    fun x ↦ ?_, fun x ↦ ?_, fun a b ↦ ?_⟩
  · rw [fderiv_fun_mul (hφ_cd.differentiable (by norm_num) x)
      (hψ_cd.differentiable (by norm_num) x)]
    have h1 : ‖φ x • fderiv ℝ ψ x‖ ≤ A * B := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hφ0 x) (hψ1 x) (norm_nonneg _) hA
    have h2 : ‖ψ x • fderiv ℝ φ x‖ ≤ A * B := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm A B]
      exact mul_le_mul (hψ0 x) (hφ1 x) (norm_nonneg _) hB
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    change |fderiv ℝ (fderiv ℝ (φ * ψ)) x v w| ≤ _
    rw [fderiv_fderiv_mul_apply hφ_cd.contDiffAt hψ_cd.contDiffAt v w]
    have ht1 : |ψ x * fderiv ℝ (fderiv ℝ φ) x v w| ≤ A * B * ‖v‖ * ‖w‖ := by
      rw [abs_mul]; exact (mul_le_mul (hψ0 x) (hD2φ x v w) (abs_nonneg _) hB).trans_eq (by ring)
    have ht2 : |fderiv ℝ φ x v * fderiv ℝ ψ x w| ≤ A * B * ‖v‖ * ‖w‖ := by
      rw [abs_mul]; exact (mul_le_mul (hD1φ x v) (hD1ψ x w) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht3 : |fderiv ℝ ψ x v * fderiv ℝ φ x w| ≤ A * B * ‖v‖ * ‖w‖ := by
      rw [abs_mul]; exact (mul_le_mul (hD1ψ x v) (hD1φ x w) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht4 : |φ x * fderiv ℝ (fderiv ℝ ψ) x v w| ≤ A * B * ‖v‖ * ‖w‖ := by
      rw [abs_mul]; exact (mul_le_mul (hφ0 x) (hD2ψ x v w) (abs_nonneg _) hA).trans_eq (by ring)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ht4 ht1)) ht2)) ht3 |>.trans_eq (by ring))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    change |fderiv ℝ (fderiv ℝ (φ * ψ)) a v w - fderiv ℝ (fderiv ℝ (φ * ψ)) b v w| ≤ _
    rw [fderiv_fderiv_mul_apply hφ_cd.contDiffAt hψ_cd.contDiffAt v w,
      fderiv_fderiv_mul_apply hφ_cd.contDiffAt hψ_cd.contDiffAt v w]
    have hps : ∀ x₁ y₁ x₂ y₂ Mx My dx dy : ℝ,
        |x₁| ≤ Mx → |y₂| ≤ My → |x₁ - x₂| ≤ dx → |y₁ - y₂| ≤ dy → 0 ≤ Mx → 0 ≤ My →
        |x₁ * y₁ - x₂ * y₂| ≤ Mx * dy + dx * My := by
      intro x₁ y₁ x₂ y₂ Mx My dx dy hx₁ hy₂ hdx hdy hMx hMy
      rw [show x₁ * y₁ - x₂ * y₂ = x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂ by ring]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul hx₁ hdy (abs_nonneg _) hMx)
        (by rw [abs_mul]; exact mul_le_mul hdx hy₂ (abs_nonneg _) (le_trans (abs_nonneg _) hdx)))
    have hD2φ_d : |fderiv ℝ (fderiv ℝ φ) a v w - fderiv ℝ (fderiv ℝ φ) b v w| ≤
        A * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ := by
      change ‖(fderiv ℝ (fderiv ℝ φ) a - fderiv ℝ (fderiv ℝ φ) b) v w‖ ≤ _
      exact norm_bilin_le _ (hφH a b) v w
    have hD2ψ_d : |fderiv ℝ (fderiv ℝ ψ) a v w - fderiv ℝ (fderiv ℝ ψ) b v w| ≤
        B * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ := by
      change ‖(fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b) v w‖ ≤ _
      exact norm_bilin_le _ (hψH a b) v w
    have hD1φ_d : ∀ u, |fderiv ℝ φ a u - fderiv ℝ φ b u| ≤ 3 * A * ‖a - b‖ ^ δ * ‖u‖ := fun u ↦ by
      change ‖(fderiv ℝ φ a - fderiv ℝ φ b) u‖ ≤ _
      exact (fderiv ℝ φ a - fderiv ℝ φ b).le_opNorm u |>.trans
        (mul_le_mul_of_nonneg_right (hφ1_hol a b) (norm_nonneg u))
    have hD1ψ_d : ∀ u, |fderiv ℝ ψ a u - fderiv ℝ ψ b u| ≤ 3 * B * ‖a - b‖ ^ δ * ‖u‖ := fun u ↦ by
      change ‖(fderiv ℝ ψ a - fderiv ℝ ψ b) u‖ ≤ _
      exact (fderiv ℝ ψ a - fderiv ℝ ψ b).le_opNorm u |>.trans
        (mul_le_mul_of_nonneg_right (hψ1_hol a b) (norm_nonneg u))
    have ht1 := hps _ _ _ _ (A * ‖v‖ * ‖w‖) B (A * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖)
      (3 * B * ‖a - b‖ ^ δ) (hD2φ a v w) (hψ0 b) hD2φ_d (hψ0_hol a b) (by positivity) hB
    have ht2 := hps _ _ _ _ (A * ‖v‖) (B * ‖w‖) (3 * A * ‖a - b‖ ^ δ * ‖v‖)
      (3 * B * ‖a - b‖ ^ δ * ‖w‖) (hD1φ a v) (hD1ψ b w) (hD1φ_d v) (hD1ψ_d w)
      (by positivity) (by positivity)
    have ht3 := hps _ _ _ _ (A * ‖w‖) (B * ‖v‖) (3 * A * ‖a - b‖ ^ δ * ‖w‖)
      (3 * B * ‖a - b‖ ^ δ * ‖v‖) (hD1φ a w) (hD1ψ b v) (hD1φ_d w) (hD1ψ_d v)
      (by positivity) (by positivity)
    have ht4 := hps _ _ _ _ A (B * ‖v‖ * ‖w‖) (3 * A * ‖a - b‖ ^ δ)
      (B * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖) (hφ0 a) (hD2ψ b v w) (hφ0_hol a b) hD2ψ_d
      hA (by positivity)
    rw [show (φ a * fderiv ℝ (fderiv ℝ ψ) a v w + ψ a * fderiv ℝ (fderiv ℝ φ) a v w +
          fderiv ℝ φ a v * fderiv ℝ ψ a w + fderiv ℝ ψ a v * fderiv ℝ φ a w) -
        (φ b * fderiv ℝ (fderiv ℝ ψ) b v w + ψ b * fderiv ℝ (fderiv ℝ φ) b v w +
          fderiv ℝ φ b v * fderiv ℝ ψ b w + fderiv ℝ ψ b v * fderiv ℝ φ b w) =
        ((fderiv ℝ (fderiv ℝ φ) a v w * ψ a - fderiv ℝ (fderiv ℝ φ) b v w * ψ b) +
          (fderiv ℝ φ a v * fderiv ℝ ψ a w - fderiv ℝ φ b v * fderiv ℝ ψ b w)) +
        ((fderiv ℝ φ a w * fderiv ℝ ψ a v - fderiv ℝ φ b w * fderiv ℝ ψ b v) +
          (φ a * fderiv ℝ (fderiv ℝ ψ) a v w - φ b * fderiv ℝ (fderiv ℝ ψ) b v w)) by ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    have hsum : (A * ‖v‖ * ‖w‖ * (3 * B * ‖a - b‖ ^ δ) + A * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ * B) +
        (A * ‖v‖ * (3 * B * ‖a - b‖ ^ δ * ‖w‖) + 3 * A * ‖a - b‖ ^ δ * ‖v‖ * (B * ‖w‖)) +
        ((A * ‖w‖ * (3 * B * ‖a - b‖ ^ δ * ‖v‖) + 3 * A * ‖a - b‖ ^ δ * ‖w‖ * (B * ‖v‖)) +
        (A * (B * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖) + 3 * A * ‖a - b‖ ^ δ * (B * ‖v‖ * ‖w‖))) =
        20 * (A * B * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖) := by ring
    have hnn : 0 ≤ A * B * ‖a - b‖ ^ δ * ‖v‖ * ‖w‖ := by positivity
    linarith only [ht1, ht2, ht3, ht4, hsum, hnn]

private lemma memSpatialC2Holder_and_global_bounds {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (Ω : Set (Amb d)) {u : Amb d → ℝ} (hu_cd : ContDiff ℝ 2 u)
    {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ x, |u x| ≤ C) (h1 : ∀ x, ‖fderiv ℝ u x‖ ≤ C)
    (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C)
    (hH : ∀ a b, ‖fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b‖ ≤ C * ‖a - b‖ ^ δ) :
    MemSpatialC2Holder δ Ω u ∧
    ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x : Amb d, |u x| ≤ Mg ∧ ‖gradient u x‖ ≤ Mg ∧ |Δ u x| ≤ Mg := by
  have hspatialHolder_lt : ∀ {v : Amb d → ℝ} {Mv Hv : ℝ}, 0 ≤ Mv → 0 ≤ Hv →
      (∀ x, |v x| ≤ Mv) → (∀ a b, |v a - v b| ≤ Hv * ‖a - b‖ ^ δ) →
      spatialHolderENorm δ Ω v < ⊤ := fun {v Mv Hv} hMv hHv hv0 hvH ↦ by
    rw [spatialHolderENorm_apply, spatialC0ENorm_apply]
    have hsup1 : (⨆ x ∈ closure Ω, ENNReal.ofReal |v x|) ≤ ENNReal.ofReal Mv :=
      iSup₂_le fun x _ ↦ ENNReal.ofReal_le_ofReal (hv0 x)
    have hsup2 : (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
        ENNReal.ofReal (|v x - v y| / ‖x - y‖ ^ δ)) ≤ ENNReal.ofReal Hv :=
      iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ENNReal.ofReal_le_ofReal (by
        by_cases hxy : ‖x - y‖ = 0
        · rw [hxy, Real.zero_rpow hδ0.ne', div_zero]; exact hHv
        · exact (div_le_iff₀ (Real.rpow_pos_of_pos
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)) δ)).mpr (hvH x y))
    exact lt_of_le_of_lt (add_le_add hsup1 hsup2) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hu_hol : ∀ a b, |u a - u b| ≤ 3 * C * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [Real.norm_eq_abs, show C + 2 * C = 3 * C by ring] using
      holder_of_lip_and_bdd hδ0 hδ1.le hC hC
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hu_cd.differentiable (by norm_num) z) (fun z _ ↦ h1 z) trivial trivial)
        (fun x ↦ by simpa [Real.norm_eq_abs] using h0 x) a b
  have hfd1_hol : ∀ a b, ‖fderiv ℝ u a - fderiv ℝ u b‖ ≤ 3 * C * ‖a - b‖ ^ δ := fun a b ↦ by
    simpa [show C + 2 * C = 3 * C by ring] using
      holder_of_lip_and_bdd hδ0 hδ1.le hC hC
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
          (fun z _ ↦ h2 z) trivial trivial) h1 a b
  have hsp2_eq : ∀ (i j : Fin d) (x : Amb d),
      spatialSecondPartial i j u x =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun i j x ↦ by
      rw [spatialSecondPartial_apply,
        show (fun y ↦ gradient u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) from
          funext fun y ↦ gradient_apply_eq_fderiv u y j]
      exact fderiv_clm_apply_const_apply
        ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hmem : MemSpatialC2Holder δ Ω u := memSpatialC2Holder_iff.mpr ⟨hδ0, hδ1, hu_cd, by
    rw [spatialC2HolderENorm_apply]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hspatialHolder_lt (Hv := 3 * C) hC (by positivity) h0 hu_hol
    · exact ENNReal.sum_lt_top.mpr fun i _ ↦
        hspatialHolder_lt (Hv := 3 * C) hC (by positivity)
          (fun x ↦ by
            rw [gradient_apply_eq_fderiv, ← Real.norm_eq_abs]
            simpa [norm_single_one i] using ((fderiv ℝ u x).le_opNorm
              (EuclideanSpace.single i 1)).trans
                (mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _)))
          (fun a b ↦ by
            rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
            change ‖(fderiv ℝ u a - fderiv ℝ u b) (EuclideanSpace.single i 1)‖ ≤ _
            simpa [norm_single_one i] using ((fderiv ℝ u a - fderiv ℝ u b).le_opNorm
              (EuclideanSpace.single i 1)).trans
              (mul_le_mul_of_nonneg_right (hfd1_hol a b) (norm_nonneg _)))
    · exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
        hspatialHolder_lt (Hv := C) hC hC
          (fun x ↦ by
            rw [hsp2_eq i j x, ← Real.norm_eq_abs]
            simpa [norm_single_one i, norm_single_one j] using norm_bilin_le _ (h2 x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (fun a b ↦ by
            rw [hsp2_eq i j a, hsp2_eq i j b]
            change ‖(fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ _
            simpa [norm_single_one i, norm_single_one j] using norm_bilin_le _ (hH a b)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⟩
  refine ⟨hmem, (max 1 (d : ℝ)) * C, by positivity, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (h0 x).trans (le_mul_of_one_le_left hC (le_max_left 1 _))
  · change ‖(InnerProductSpace.toDual ℝ (Amb d)).symm (fderiv ℝ u x)‖ ≤ _
    rw [(InnerProductSpace.toDual ℝ (Amb d)).symm.norm_map (fderiv ℝ u x)]
    exact (h1 x).trans (le_mul_of_one_le_left hC (le_max_left 1 _))
  · have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : ∑ i : Fin d, |fderiv ℝ (fun y ↦ fderiv ℝ u y
          (EuclideanSpace.basisFun (Fin d) ℝ i)) x (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤
        ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ ↦ by
      rw [fderiv_clm_apply_const_apply hdiff, EuclideanSpace.basisFun_apply, ← Real.norm_eq_abs]
      simpa [norm_single_one i] using norm_bilin_le _ (h2 x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
    exact hsum_le.trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hC)

/-! ### 2. Bounded Tietze Extension and Smooth Global Mollification -/

private lemma exists_bounded_continuous_extension_unbounded {d : ℕ} {Ω : Set (Amb d)}
    {u₀ : Amb d → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu₀_bd : ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ U : Amb d → ℝ, Continuous U ∧ (∀ x ∈ closure Ω, U x = u₀ x) ∧ ∀ y : Amb d, |U y| ≤ M₀ := by
  let f_sub : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict u₀, hu₀.domRestrict⟩
  obtain ⟨g_ext, hg_ext⟩ := ContinuousMap.exists_restrict_eq isClosed_closure f_sub
  let U : Amb d → ℝ := fun y ↦ max (-M₀) (min M₀ (g_ext y))
  refine ⟨U, continuous_const.max (continuous_const.min g_ext.continuous), fun x hx ↦ ?_,
    fun y ↦ ?_⟩
  · have hg_x : g_ext x = u₀ x := congrArg (fun φ : C(closure Ω, ℝ) ↦ φ ⟨x, hx⟩) hg_ext
    have hbd := abs_le.mp (hu₀_bd x hx)
    dsimp only [U]
    rw [hg_x, min_eq_right hbd.2, max_eq_right hbd.1]
  · dsimp only [U]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma exists_smooth_local_uniform_approx {d : ℕ} {U : Amb d → ℝ}
    (hU_cont : Continuous U) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hU_bd : ∀ y : Amb d, |U y| ≤ M₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ g_seq : ℕ → Amb d → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g_seq k)) ∧
      (∀ k x, |g_seq k x| ≤ M₀) ∧
      (∀ k, ∃ Cg : ℝ, 0 ≤ Cg ∧
        (∀ x, ‖fderiv ℝ (g_seq k) x‖ ≤ Cg) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (g_seq k)) x‖ ≤ Cg) ∧
        (∀ a b, ‖fderiv ℝ (fderiv ℝ (g_seq k)) a - fderiv ℝ (fderiv ℝ (g_seq k)) b‖ ≤
          Cg * ‖a - b‖ ^ δ)) ∧
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ x : Amb d, ‖x‖ ≤ R → |g_seq k x - U x| < ε := by
  let b_seq : ℕ → ContDiffBump (0 : Amb d) := fun k ↦
    { rIn := 1 / (2 * ((k : ℝ) + 1))
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left one_pos (by positivity) (by linarith) }
  let η_seq : ℕ → Amb d → ℝ := fun k ↦ (b_seq k).normed volume
  let g_seq : ℕ → Amb d → ℝ := fun k ↦ (η_seq k) ⋆[lsmul ℝ ℝ, volume] U
  have hη_cont : ∀ k, Continuous (η_seq k) := fun k ↦
    ((b_seq k).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hg_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g_seq k) := fun k ↦
    (b_seq k).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (b_seq k).contDiff_normed hU_cont.locallyIntegrable
  have hη_int : ∀ k, Integrable (η_seq k) := fun k ↦
    (hη_cont k).integrable_of_hasCompactSupport (b_seq k).hasCompactSupport_normed
  have hg_int_prod : ∀ k x, Integrable (fun y : Amb d ↦ η_seq k y * U (x - y)) := fun k x ↦
    ((hη_cont k).mul (hU_cont.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (b_seq k).hasCompactSupport_normed.mul_right
  have hg_def : ∀ k x, g_seq k x = ∫ y : Amb d, η_seq k y * U (x - y) := fun k x ↦ by
    dsimp only [g_seq]; rw [MeasureTheory.convolution_def]; simp [lsmul_apply]
  have hg_bd : ∀ k x, |g_seq k x| ≤ M₀ := fun k x ↦ by
    rw [hg_def k x, ← Real.norm_eq_abs]
    calc ‖∫ y : Amb d, η_seq k y * U (x - y)‖
        ≤ ∫ y : Amb d, ‖η_seq k y * U (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Amb d, η_seq k y * M₀ := by
          refine integral_mono (hg_int_prod k x).norm ((hη_int k).mul_const M₀) fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b_seq k).nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left (hU_bd (x - y)) ((b_seq k).nonneg_normed y)
      _ = (∫ y : Amb d, η_seq k y) * M₀ := integral_mul_const M₀ _
      _ = M₀ := by rw [(b_seq k).integral_normed, one_mul]
  have hU_norm : ∀ y : Amb d, ‖U y‖ ≤ M₀ := fun y ↦ by simpa [Real.norm_eq_abs] using hU_bd y
  refine ⟨g_seq, hg_smooth, hg_bd, fun k ↦ ?_, fun R hR ε hε ↦ ?_⟩
  · let C1 : ℝ := M₀ * ∫ y, ‖iteratedFDeriv ℝ 1 (η_seq k) y‖
    let C2 : ℝ := M₀ * ∫ y, ‖iteratedFDeriv ℝ 2 (η_seq k) y‖
    let C3 : ℝ := M₀ * ∫ y, ‖iteratedFDeriv ℝ 3 (η_seq k) y‖
    have hC1_nn : 0 ≤ C1 := mul_nonneg hM₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    have hC2_nn : 0 ≤ C2 := mul_nonneg hM₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    have hC3_nn : 0 ≤ C3 := mul_nonneg hM₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    have hD1 : ∀ x, ‖fderiv ℝ (g_seq k) x‖ ≤ C1 := fun x ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact (b_seq k).hasCompactSupport_normed.norm_iteratedFDeriv_convolution_left_le
        ((b_seq k).contDiff_normed (n := (⊤ : ℕ∞))) le_top hU_cont.locallyIntegrable hU_norm x
    have hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (g_seq k)) x‖ ≤ C2 := fun x ↦ by
      rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two ((hg_smooth k).of_le (by simp))]
      exact (b_seq k).hasCompactSupport_normed.norm_iteratedFDeriv_convolution_left_le
        ((b_seq k).contDiff_normed (n := (⊤ : ℕ∞))) le_top hU_cont.locallyIntegrable hU_norm x
    have hD3 : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 2 (g_seq k)) x‖ ≤ C3 := fun x ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      exact (b_seq k).hasCompactSupport_normed.norm_iteratedFDeriv_convolution_left_le
        ((b_seq k).contDiff_normed (n := (⊤ : ℕ∞))) le_top hU_cont.locallyIntegrable hU_norm x
    have hD2_hol : ∀ a b, ‖fderiv ℝ (fderiv ℝ (g_seq k)) a - fderiv ℝ (fderiv ℝ (g_seq k)) b‖ ≤
        (C3 + 2 * C2) * ‖a - b‖ ^ δ := fun a b ↦ by
      rw [norm_fderiv_fderiv_sub_eq_iteratedFDeriv_two_sub ((hg_smooth k).of_le (by simp))]
      have hg3 : ContDiff ℝ 3 (g_seq k) := (hg_smooth k).of_le (by simp)
      exact holder_of_lip_and_bdd hδ0 hδ1 hC3_nn hC2_nn
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hg3.differentiable_iteratedFDeriv (m := 2) (by norm_num)).differentiableAt)
          (fun z _ ↦ hD3 z) trivial trivial)
        (fun x ↦ by rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two ((hg_smooth k).of_le (by simp))]
                    exact hD2 x) a b
    refine ⟨max C1 (max C2 (C3 + 2 * C2)), le_trans hC1_nn (le_max_left _ _),
      fun x ↦ (hD1 x).trans (le_max_left _ _),
      fun x ↦ (hD2 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun a b ↦ (hD2_hol a b).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · set K_big := closedBall (0 : Amb d) (R + 2)
    have huc : UniformContinuousOn U K_big :=
      (isCompact_closedBall (0 : Amb d) (R + 2)).uniformContinuousOn_of_continuous
        hU_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt ((min δ_uc 1)⁻¹)
    refine ⟨N, fun k hk x hxR ↦ ?_⟩
    have hrOut_lt : (b_seq k).rOut < min δ_uc 1 := by
      have hk_gt : (min δ_uc 1)⁻¹ < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk)
      dsimp only [b_seq]
      rw [one_div]
      exact inv_lt_of_inv_lt₀ (lt_min hδ_uc_pos zero_lt_one) hk_gt
    have hx_K : x ∈ K_big := by rw [mem_closedBall, dist_zero_right]; linarith
    have hdiff_eq : g_seq k x - U x = ∫ y : Amb d, η_seq k y * (U (x - y) - U x) := by
      have hUx : U x = ∫ y : Amb d, η_seq k y * U x := by
        rw [integral_mul_const, (b_seq k).integral_normed, one_mul]
      conv_lhs => rw [hg_def k x, hUx]
      rw [← integral_sub (hg_int_prod k x) ((hη_int k).mul_const (U x))]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hdiff_eq]
    have hp_int : Integrable (fun y : Amb d ↦ η_seq k y * (U (x - y) - U x)) := by
      rw [show (fun y : Amb d ↦ η_seq k y * (U (x - y) - U x)) =
          fun y ↦ η_seq k y * U (x - y) - η_seq k y * U x from funext fun _ ↦ by ring]
      exact (hg_int_prod k x).sub ((hη_int k).mul_const (U x))
    have hpt_le : ∀ y : Amb d, ‖η_seq k y * (U (x - y) - U x)‖ ≤ η_seq k y * (ε / 2) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b_seq k).nonneg_normed y)]
      by_cases hy_supp : y ∈ tsupport (η_seq k)
      · have hy_ball : ‖y‖ ≤ (b_seq k).rOut := by
          dsimp only [η_seq] at hy_supp
          rw [(b_seq k).tsupport_normed_eq (μ := (volume : Measure (Amb d))),
            mem_closedBall, dist_zero_right] at hy_supp
          exact hy_supp
        have hxy_K : x - y ∈ K_big := by
          rw [mem_closedBall, dist_zero_right]
          linarith [norm_sub_le x y, hy_ball, hrOut_lt.trans_le (min_le_right _ _), hxR]
        have hdist : dist (x - y) x < δ_uc := by
          rw [dist_eq_norm, show (x - y) - x = -y by abel, norm_neg]
          exact hy_ball.trans_lt (hrOut_lt.trans_le (min_le_left _ _))
        have hclose := hδ_uc (x - y) hxy_K x hx_K hdist
        rw [Real.dist_eq] at hclose
        exact mul_le_mul_of_nonneg_left hclose.le ((b_seq k).nonneg_normed y)
      · have hy0 : η_seq k y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
        change η_seq k y * |U (x - y) - U x| ≤ η_seq k y * (ε / 2)
        rw [hy0, zero_mul, zero_mul]
    rw [← Real.norm_eq_abs]
    calc ‖∫ y : Amb d, η_seq k y * (U (x - y) - U x)‖
        ≤ ∫ y : Amb d, ‖η_seq k y * (U (x - y) - U x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Amb d, η_seq k y * (ε / 2) :=
          integral_mono hp_int.norm ((hη_int k).mul_const (ε / 2)) hpt_le
      _ = (∫ y : Amb d, η_seq k y) * (ε / 2) := integral_mul_const (ε / 2) _
      _ = ε / 2 := by rw [(b_seq k).integral_normed, one_mul]
      _ < ε := half_lt_self hε

/-! ### 3. Normal-Direction Squash Map -/

private def vertCoordCLM (d : ℕ) (hd : 0 < d) : Amb d →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private lemma vertCoordCLM_apply {d : ℕ} (hd : 0 < d) (w : Amb d) :
    vertCoordCLM d hd w = verticalCoord w := by
  simp [vertCoordCLM, verticalCoord_apply_of_pos hd]

private lemma norm_verticalBasisVec {d : ℕ} (hd : 0 < d) :
    ‖verticalBasisVec hd‖ = 1 := by
  have heq : verticalBasisVec hd =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
    ext i
    by_cases hi : i.1 < d - 1
    · have hne : i ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
        have hval := congrArg Fin.val h
        simp only at hval
        omega
      have htan := congrArg (fun v : EuclideanSpace ℝ (Fin (d - 1)) ↦ v ⟨i.1, hi⟩)
        (tangentialCoord_verticalBasisVec hd)
      simp only [tangentialCoord_apply, PiLp.zero_apply] at htan
      simpa [EuclideanSpace.single, hne] using htan
    · have hi_lt := i.isLt
      have hi_eq : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by ext; dsimp; omega
      subst hi_eq
      have hv := verticalCoord_verticalBasisVec hd
      rw [verticalCoord_apply_of_pos hd] at hv
      simpa [EuclideanSpace.single] using hv
  rw [heq, norm_single_one]

private lemma fderiv_fderiv_clm_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ L y)) x = 0 := by
  rw [show fderiv ℝ (fun y ↦ L y) = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply]

private def squashBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

private def squashMap {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (w : Amb d) : Amb d :=
  w - (squashBump ε hε (verticalCoord w) * verticalCoord w) • verticalBasisVec hd

private lemma squashMap_props {d : ℕ} (hd : 0 < d) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (squashMap hd ε hε) ∧
    (∀ w, ‖squashMap hd ε hε w - w‖ ≤ ε) ∧
    (∀ w, verticalCoord w = 0 → squashMap hd ε hε w = w) ∧
    (∀ w, verticalCoord w = 0 → fderiv ℝ (squashMap hd ε hε) w (verticalBasisVec hd) = 0) ∧
    ∃ Csq : ℝ, 0 ≤ Csq ∧
      (∀ w, ‖fderiv ℝ (squashMap hd ε hε) w‖ ≤ Csq) ∧
      (∀ w, ‖fderiv ℝ (fderiv ℝ (squashMap hd ε hε)) w‖ ≤ Csq) ∧
      ∀ w₁ w₂, ‖fderiv ℝ (fderiv ℝ (squashMap hd ε hε)) w₁ -
          fderiv ℝ (fderiv ℝ (squashMap hd ε hε)) w₂‖ ≤ Csq * ‖w₁ - w₂‖ ^ δ := by
  let β := squashBump ε hε
  let φ : ℝ → ℝ := fun s ↦ β s * s
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := β.contDiff.mul contDiff_id
  have hφ_cs : HasCompactSupport φ := β.hasCompactSupport.mul_right
  have hsq_eq : squashMap hd ε hε =
      fun w ↦ w - φ (vertCoordCLM d hd w) • verticalBasisVec hd := by
    funext w; simp only [squashMap, φ, β, vertCoordCLM_apply]
  have hsq_cd : ContDiff ℝ (⊤ : ℕ∞) (squashMap hd ε hε) := by
    rw [hsq_eq]
    exact contDiff_id.sub ((hφ_cd.comp (vertCoordCLM d hd).contDiff).smul contDiff_const)
  have hsq_dist : ∀ w, ‖squashMap hd ε hε w - w‖ ≤ ε := fun w ↦ by
    dsimp only [squashMap]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_verticalBasisVec hd, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (β.nonneg' (verticalCoord w))]
    by_cases hs : |verticalCoord w| ≤ ε
    · exact (mul_le_mul β.le_one hs (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)
    · push Not at hs
      have h0 : β (verticalCoord w) = 0 :=
        β.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs.le)
      rw [h0, zero_mul]; exact hε.le
  have hsq_zero : ∀ w, verticalCoord w = 0 → squashMap hd ε hε w = w := fun w hw ↦ by
    simp [squashMap, hw]
  have hsq_deriv : ∀ w, verticalCoord w = 0 →
      fderiv ℝ (squashMap hd ε hε) w (verticalBasisVec hd) = 0 := fun w hw ↦ by
    let L : Amb d →L[ℝ] Amb d :=
      ContinuousLinearMap.id ℝ (Amb d) - (vertCoordCLM d hd).smulRight (verticalBasisVec hd)
    have hopen : IsOpen {y : Amb d | |vertCoordCLM d hd y| < ε / 2} :=
      isOpen_lt (vertCoordCLM d hd).continuous.abs continuous_const
    have hev : squashMap hd ε hε =ᶠ[𝓝 w] fun y ↦ L y := by
      filter_upwards [hopen.mem_nhds (by simp [vertCoordCLM_apply, hw, half_pos hε])] with y hy
      have hβ1 : β (verticalCoord y) = 1 := β.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        exact (show |verticalCoord y| < ε / 2 by simpa [vertCoordCLM_apply] using hy).le)
      dsimp only [squashMap, L]; rw [hβ1, one_mul]; simp [vertCoordCLM_apply]
    rw [hev.fderiv_eq, L.fderiv]
    simp [L, vertCoordCLM_apply, verticalCoord_verticalBasisVec hd]
  have hbd_deriv : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ‖iteratedFDeriv ℝ m φ s‖ ≤ B := fun m ↦ by
    obtain ⟨B, hB⟩ :=
      ((hφ_cd.continuous_iteratedFDeriv (by simp)).norm).bounded_above_of_compact_support
        (hφ_cs.iteratedFDeriv m).norm
    refine ⟨max 0 B, le_max_left _ _, fun s ↦ ?_⟩
    have hBs := hB s
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hBs
    exact hBs.trans (le_max_right _ _)
  obtain ⟨B1, hB1_nn, hB1⟩ := hbd_deriv 1
  obtain ⟨B2, hB2_nn, hB2⟩ := hbd_deriv 2
  obtain ⟨B3, hB3_nn, hB3⟩ := hbd_deriv 3
  let ψ : Amb d → Amb d := fun w ↦ φ (vertCoordCLM d hd w) • verticalBasisVec hd
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (hφ_cd.comp (vertCoordCLM d hd).contDiff).smul contDiff_const
  let e_lin : ℝ →L[ℝ] Amb d := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (verticalBasisVec hd)
  have he_norm : ‖e_lin‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
    simp [e_lin, norm_smul, norm_verticalBasisVec hd]
  have hvc_norm : ‖vertCoordCLM d hd‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul, vertCoordCLM_apply, verticalCoord_apply_of_pos hd]
    exact PiLp.norm_apply_le w ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hφ_D1 : ∀ s, ‖fderiv ℝ φ s‖ ≤ B1 := fun s ↦ by rw [← norm_iteratedFDeriv_one]; exact hB1 s
  have hφ_D2 : ∀ s, ‖fderiv ℝ (fderiv ℝ φ) s‖ ≤ B2 := fun s ↦ by
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two (hφ_cd.of_le (by simp))]; exact hB2 s
  have hφ_H2 : ∀ s₁ s₂, ‖fderiv ℝ (fderiv ℝ φ) s₁ - fderiv ℝ (fderiv ℝ φ) s₂‖ ≤
      (B3 + 2 * B2) * ‖s₁ - s₂‖ ^ δ := fun s₁ s₂ ↦ by
    rw [norm_fderiv_fderiv_sub_eq_iteratedFDeriv_two_sub (hφ_cd.of_le (by simp))]
    have hφ3 : ContDiff ℝ 3 φ := hφ_cd.of_le (by simp)
    exact holder_of_lip_and_bdd hδ0 hδ1 hB3_nn hB2_nn
      (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hφ3.differentiable_iteratedFDeriv (m := 2) (by norm_num)).differentiableAt)
        (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hB3 z) trivial trivial)
      (fun x ↦ hB2 x) s₁ s₂
  have heφ_c2 := comp_c2Holder_bounds hδ0 hδ1 (e_lin.contDiff (n := 2)) (hφ_cd.of_le (by simp))
    zero_le_one le_rfl le_rfl hB1_nn hB2_nn (by positivity)
    (fun _ ↦ by rw [e_lin.fderiv]; exact he_norm)
    (fun x ↦ by rw [fderiv_fderiv_clm_eq_zero e_lin x, norm_zero])
    (fun a b ↦ by
      rw [fderiv_fderiv_clm_eq_zero e_lin a, fderiv_fderiv_clm_eq_zero e_lin b, sub_self,
        norm_zero, zero_mul])
    hφ_D1 hφ_D2 hφ_H2
  have hψ_c2 := comp_c2Holder_bounds hδ0 hδ1 heφ_c2.1
    ((vertCoordCLM d hd).contDiff (n := 2))
    (by positivity) (by positivity) (by positivity) zero_le_one le_rfl le_rfl
    heφ_c2.2.1 heφ_c2.2.2.1 heφ_c2.2.2.2
    (fun _ ↦ by rw [(vertCoordCLM d hd).fderiv]; exact hvc_norm)
    (fun x ↦ by rw [fderiv_fderiv_clm_eq_zero (vertCoordCLM d hd) x, norm_zero])
    (fun a b ↦ by
      rw [fderiv_fderiv_clm_eq_zero (vertCoordCLM d hd) a,
        fderiv_fderiv_clm_eq_zero (vertCoordCLM d hd) b, sub_self, norm_zero, zero_mul])
  have hψ_eq : (e_lin ∘ φ) ∘ (vertCoordCLM d hd) = ψ := rfl
  rw [hψ_eq] at hψ_c2
  have hsq_D1 : ∀ w, ‖fderiv ℝ (squashMap hd ε hε) w‖ ≤ 1 + 1 * B1 * 1 := fun w ↦ by
    rw [hsq_eq]
    have hfd : fderiv ℝ (fun y ↦ y - ψ y) w = ContinuousLinearMap.id ℝ (Amb d) - fderiv ℝ ψ w :=
      ((hasFDerivAt_id w).sub (hψ_cd.differentiable (by simp) w).hasFDerivAt).fderiv
    change ‖fderiv ℝ (fun y ↦ y - ψ y) w‖ ≤ _
    rw [hfd]
    exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hψ_c2.2.1 w))
  have hsq_D2_eq : ∀ w, fderiv ℝ (fderiv ℝ (squashMap hd ε hε)) w =
      -fderiv ℝ (fderiv ℝ ψ) w := fun w ↦ by
    have hfd : fderiv ℝ (squashMap hd ε hε) =
        fun y ↦ ContinuousLinearMap.id ℝ (Amb d) - fderiv ℝ ψ y := funext fun y ↦ by
      rw [hsq_eq]
      exact ((hasFDerivAt_id y).sub (hψ_cd.differentiable (by simp) y).hasFDerivAt).fderiv
    rw [hfd]
    have hψ2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by simp)
    have hdiff_ψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) w :=
      (hψ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
    have hsub := ((hasFDerivAt_const (ContinuousLinearMap.id ℝ (Amb d)) w).fun_sub
      hdiff_ψ1.hasFDerivAt).fderiv
    simpa only [zero_sub] using hsub
  set C1s : ℝ := 1 + 1 * B1 * 1
  set C2s : ℝ := (0 * B1 ^ 2 + 1 * B2) * 1 ^ 2 + 1 * B1 * 0
  set CHs : ℝ := (0 * B1 ^ δ * B1 ^ 2 + 0 * (2 * B1) * (B2 + 2 * B1) +
      (0 * B1 + 2 * 1) * B2 + 1 * (B3 + 2 * B2)) * 1 ^ δ * 1 ^ 2 +
    (0 * B1 ^ 2 + 1 * B2) * (2 * 1) * (0 + 2 * 1) +
    ((0 * B1 ^ 2 + 1 * B2) * 1 + 2 * (1 * B1)) * 0 + 1 * B1 * 0
  refine ⟨hsq_cd, hsq_dist, hsq_zero, hsq_deriv, max C1s (max C2s CHs),
    le_trans (by dsimp only [C1s]; positivity) (le_max_left _ _),
    fun w ↦ (hsq_D1 w).trans (le_max_left _ _),
    fun w ↦ by
      rw [hsq_D2_eq w, norm_neg]
      exact (hψ_c2.2.2.1 w).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun w₁ w₂ ↦ by
      rw [hsq_D2_eq w₁, hsq_D2_eq w₂, show -fderiv ℝ (fderiv ℝ ψ) w₁ - -fderiv ℝ (fderiv ℝ ψ) w₂ =
          -(fderiv ℝ (fderiv ℝ ψ) w₁ - fderiv ℝ (fderiv ℝ ψ) w₂) by abel, norm_neg]
      exact (hψ_c2.2.2.2 w₁ w₂).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-! ### 4. Main Unbounded Neumann-Compatible Approximation Theorem -/

/-- **Unbounded-domain Neumann-compatible $C^{2,\delta'}$ initial-datum approximation**: on any
open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with uniformly $C^{3,\alpha}$
defining-function boundary, every bounded continuous $u_0 \in C^0_b(\overline{\Omega})$ with
$|u_0| \le M_0$ admits a sequence $u_{0,k} \in C^{2,\delta'}(\overline{\Omega})$ satisfying
global $C^2_b(\mathbb{R}^d)$ bounds, $|u_{0,k}| \le M_0$ on $\overline{\Omega}$, exact homogeneous
Neumann boundary conditions on $\partial\Omega$, and locally uniform convergence to $u_0$ on
$\overline{\Omega}$. -/
theorem exists_unbounded_neumann_c2Holder_approx {d : ℕ} (hd : 1 ≤ d) {α r₀ M δ' M₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω)
    (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hM₀_nn : 0 ≤ M₀) (hu₀_bd : ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ (u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (M_glob : ℕ → ℝ),
      (∀ k, MemSpatialC2Holder δ' Ω (u₀_seq k)) ∧
      (∀ k, 0 ≤ M_glob k ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        |u₀_seq k x| ≤ M_glob k ∧
        ‖gradient (u₀_seq k) x‖ ≤ M_glob k ∧
        |Δ (u₀_seq k) x| ≤ M_glob k) ∧
      (∀ k, ∀ x ∈ closure Ω, |u₀_seq k x| ≤ M₀) ∧
      (∀ k, ∀ q ∈ frontier Ω, ⟪gradient (u₀_seq k) q, -inwardUnitNormal Ω q⟫_ℝ = 0) ∧
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ R → |u₀_seq k x - u₀ x| < ε := by
  classical
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  obtain ⟨U, hU_cont, hU_eq, hU_bd⟩ :=
    exists_bounded_continuous_extension_unbounded hu₀_cont hM₀_nn hu₀_bd
  obtain ⟨g_seq, hg_smooth, hg_bd, hg_c2, hg_conv⟩ :=
    exists_smooth_local_uniform_approx hU_cont hM₀_nn hU_bd hδ'0 hδ'1.le
  set D := definingDomainBundle Ω
  obtain ⟨ρ₁, K₂, K_δ, K₂_inv, K_δ_inv, hρ₁, hK₂, hKδ, hK₂i, hKδi, hcharts⟩ :=
    exists_uniform_straightened_charts_of_defining hΩ hδ'0 hδ'1
  let r : ℝ := min 1 (ρ₁ / 4)
  have hr : 0 < r := lt_min zero_lt_one (by linarith)
  have h4r : 4 * r ≤ ρ₁ := by linarith [min_le_right (1 : ℝ) (ρ₁ / 4)]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let h : ℝ := r / (32 * Real.sqrt d)
  have hh : 0 < h := div_pos hr (by positivity)
  have hh_sqrt : h * Real.sqrt d = r / 32 := by dsimp only [h]; field_simp
  let J_bdry : Set (Fin d → ℤ) :=
    {j | ∃ z ∈ frontier Ω, ‖z - scaledLatticeCenter h j‖ ≤ r / 8}
  let J_int : Set (Fin d → ℤ) := J_bdryᶜ
  let center : (j : Fin d → ℤ) → j ∈ J_bdry → Amb d := fun _ hj ↦ Classical.choose hj
  have hcenter_mem : ∀ j hj, center j hj ∈ frontier Ω := fun _ hj ↦ (Classical.choose_spec hj).1
  have hcenter_dist : ∀ j hj, ‖center j hj - scaledLatticeCenter h j‖ ≤ r / 8 :=
    fun _ hj ↦ (Classical.choose_spec hj).2
  let chart : (j : Fin d → ℤ) → (hj : j ∈ J_bdry) →
      StraightenedBoundaryChart δ' D ρ₁ K₂ K_δ K₂_inv K_δ_inv (center j hj) :=
    fun j hj ↦ Classical.choice (hcharts (center j hj)
      (by rw [definingDomainBundle_boundarySet]; exact hcenter_mem j hj))
  let eta0 : Amb d → ℝ := tsumScaledLatticeBump h J_int
  let eta : (Fin d → ℤ) → Amb d → ℝ := fun j x ↦ scaledLatticeBump h j x
  obtain ⟨heta0_cd, heta0_nn, heta0_le1, heta0_D1, heta0_D2, _, heta0_H2⟩ :=
    tsumScaledLatticeBump_bounds hδ'0 hδ'1.le hh J_int
  have hB_nn : 0 ≤ latticeBumpConst d := by linarith [one_le_latticeBumpConst d]
  let A_eta : ℝ := max 1 (max ((7 : ℝ) ^ d * latticeBumpConst d * h⁻¹)
    (max ((7 : ℝ) ^ d * latticeBumpConst d * h⁻¹ ^ 2)
      (2 * ((7 : ℝ) ^ d * latticeBumpConst d * h⁻¹ ^ 2) * h⁻¹ ^ δ')))
  have hAeta_nn : 0 ≤ A_eta := le_trans zero_le_one (le_max_left _ _)
  have heta0_A : (∀ x, |eta0 x| ≤ A_eta) ∧ (∀ x, ‖fderiv ℝ eta0 x‖ ≤ A_eta) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ eta0) x‖ ≤ A_eta) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ eta0) a - fderiv ℝ (fderiv ℝ eta0) b‖ ≤
        A_eta * ‖a - b‖ ^ δ') :=
    ⟨fun x ↦ by rw [abs_of_nonneg (heta0_nn x)]; exact (heta0_le1 x).trans (le_max_left _ _),
     fun x ↦ (heta0_D1 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
     fun x ↦ (heta0_D2 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
       (le_max_right _ _))),
     fun a b ↦ (heta0_H2 a b).trans (mul_le_mul_of_nonneg_right
       ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
       (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have heta_A : ∀ j, (∀ x, |eta j x| ≤ A_eta) ∧ (∀ x, ‖fderiv ℝ (eta j) x‖ ≤ A_eta) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (eta j)) x‖ ≤ A_eta) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (eta j)) a - fderiv ℝ (fderiv ℝ (eta j)) b‖ ≤
        A_eta * ‖a - b‖ ^ δ') := fun j ↦ by
    obtain ⟨_, hnn, hle1, hD1, hD2, _, hH2⟩ := sum_scaledLatticeBump_bounds hδ'0 hδ'1.le hh {j}
    have hfun : (fun x ↦ ∑ k ∈ ({j} : Finset _), scaledLatticeBump h k x) = eta j :=
      funext fun x ↦ by simp [eta]
    rw [hfun] at hnn hle1 hD1 hD2 hH2
    exact ⟨fun x ↦ by rw [abs_of_nonneg (hnn x)]; exact (hle1 x).trans (le_max_left _ _),
      fun x ↦ (hD1 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun x ↦ (hD2 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))),
      fun a b ↦ (hH2 a b).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have htsum_eq_fin : ∀ (F : (j : Fin d → ℤ) → j ∈ J_bdry → Amb d → ℝ) (x₀ y : Amb d),
      ‖y - x₀‖ ≤ h →
      (∑' j : Fin d → ℤ, if hj : j ∈ J_bdry then eta j y * F j hj y else 0) =
      ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
        if hj : j ∈ J_bdry then eta j y * F j hj y else 0 := fun F x₀ y hy ↦ by
    refine tsum_eq_sum fun j hj ↦ ?_
    by_cases hjB : j ∈ J_bdry
    · have hnotC : j ∉ latticeCube d h 3 x₀ := fun hc ↦
        hj ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mpr ⟨hc, hjB⟩)
      simp only [hjB, ↓reduceDIte]
      dsimp only [eta]
      rw [scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy le_rfl hnotC, zero_mul]
    · simp only [hjB, ↓reduceDIte]
  have hsum_one_ball : ∀ x₀ y : Amb d, ‖y - x₀‖ ≤ h →
      eta0 y + (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
        eta j y) = 1 := fun x₀ y hy ↦ by
    let C := latticeCube d h 3 x₀
    have heta0_y : eta0 y =
        ∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) (latticeCube d h 3 y), eta j y :=
      (tsumScaledLatticeBump_eventuallyEq_sum hh J_int y).self_of_nhds
    have heta0_fin : eta0 y =
        ∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C, eta j y := by
      rw [heta0_y]
      set Fy := @Finset.filter _ (· ∈ J_int) (Classical.decPred _) (latticeCube d h 3 y)
      set FC := @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C
      have h_union : (∑ j ∈ Fy, eta j y) = ∑ j ∈ Fy ∪ FC, eta j y :=
        Finset.sum_subset Finset.subset_union_left fun j hj hjn ↦ by
          have hjC : j ∈ FC := (Finset.mem_union.mp hj).resolve_left hjn
          have hjI : j ∈ J_int :=
            ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mp hjC).2
          have hnotY : j ∉ latticeCube d h 3 y := fun hyc ↦
            hjn ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mpr ⟨hyc, hjI⟩)
          exact scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh (by simp [hh.le]) le_rfl hnotY
      have h_union2 : (∑ j ∈ FC, eta j y) = ∑ j ∈ Fy ∪ FC, eta j y :=
        Finset.sum_subset Finset.subset_union_right fun j hj hjn ↦ by
          have hjY : j ∈ Fy := (Finset.mem_union.mp hj).resolve_right hjn
          have hjI : j ∈ J_int :=
            ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mp hjY).2
          have hnotC : j ∉ C := fun hc ↦
            hjn ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mpr ⟨hc, hjI⟩)
          exact scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy le_rfl hnotC
      exact h_union.trans h_union2.symm
    rw [heta0_fin, add_comm]
    have hsplit :
        (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) C, eta j y) +
        (∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C, eta j y) =
        ∑ j ∈ C, eta j y := by
      have hfilt_eq : @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C =
          @Finset.filter _ (fun j ↦ ¬ j ∈ J_bdry) (Classical.decPred _) C := by
        ext j; simp [J_int]
      rw [hfilt_eq]
      convert Finset.sum_filter_add_sum_filter_not C (fun j ↦ j ∈ J_bdry) (fun j ↦ eta j y)
    rw [hsplit]
    have hout : ∀ j ∉ C, eta j y = 0 := fun j hj ↦
      scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy le_rfl hj
    have hsum1 : HasSum (fun j ↦ eta j y) 1 := by
      simpa only [eta, scaledLatticeBump_def] using hasSum_latticeBump_sub (h⁻¹ • y)
    exact (hasSum_sum_of_ne_finset_zero hout).unique hsum1
  have heta0_zero_near_bdry : ∀ q ∈ frontier Ω, ∀ y : Amb d, ‖y - q‖ < r / 16 → eta0 y = 0 := by
    intro q hq y hyq
    have heta0_y : eta0 y =
        ∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) (latticeCube d h 3 y), eta j y :=
      (tsumScaledLatticeBump_eventuallyEq_sum hh J_int y).self_of_nhds
    rw [heta0_y]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjI : j ∈ J_int :=
      ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mp hj).2
    by_contra hne
    have hyc : ‖y - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hne
    have hqc : ‖q - scaledLatticeCenter h j‖ ≤ r / 8 := by
      have htri : ‖q - scaledLatticeCenter h j‖ ≤
          ‖q - y‖ + ‖y - scaledLatticeCenter h j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (q - y) (y - scaledLatticeCenter h j)
      rw [norm_sub_rev q y] at htri; linarith
    exact hjI ⟨q, hq, hqc⟩
  have htsupp_eta_inv : ∀ j (hj : j ∈ J_bdry), ∀ x ∈ tsupport (eta j),
      ‖(chart j hj).invFun x‖ < ρ₁ := fun j hj x hx ↦ by
    have hxc : ‖x - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_mem_tsupport_scaledLatticeBump hh hx
    have hxz : ‖x - center j hj‖ ≤ 5 * r / 32 := by
      have htri : ‖x - center j hj‖ ≤
          ‖x - scaledLatticeCenter h j‖ + ‖center j hj - scaledLatticeCenter h j‖ := by
        rw [show x - center j hj =
            (x - scaledLatticeCenter h j) - (center j hj - scaledLatticeCenter h j) by abel]
        exact norm_sub_le _ _
      linarith [hcenter_dist j hj]
    have hinv := (chart j hj).lip_invFun x (center j hj)
    rw [(chart j hj).inv_center, sub_zero] at hinv
    linarith
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ by dsimp only [ε_seq]; positivity
  let hfun : ℕ → (j : Fin d → ℤ) → j ∈ J_bdry → Amb d → ℝ := fun k j hj x ↦
    g_seq k ((chart j hj).toFun (squashMap hd_pos (ε_seq k) (hε_pos k) ((chart j hj).invFun x)))
  let u₀_seq : ℕ → Amb d → ℝ := fun k x ↦
    eta0 x * g_seq k x +
      ∑' j : Fin d → ℤ, if hj : j ∈ J_bdry then eta j x * hfun k j hj x else 0
  have hhfun_c2 : ∀ k, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ j (hj : j ∈ J_bdry),
      ContDiff ℝ 2 (hfun k j hj) ∧ (∀ x, |hfun k j hj x| ≤ B_k) ∧
      (∀ x, ‖fderiv ℝ (hfun k j hj) x‖ ≤ B_k) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (hfun k j hj)) x‖ ≤ B_k) ∧
      ∀ a b, ‖fderiv ℝ (fderiv ℝ (hfun k j hj)) a - fderiv ℝ (fderiv ℝ (hfun k j hj)) b‖ ≤
        B_k * ‖a - b‖ ^ δ' := fun k ↦ by
    obtain ⟨Cg, hCg_nn, hCg1, hCg2, hCgH⟩ := hg_c2 k
    obtain ⟨hsq_cd, _, _, _, Csq, hCsq_nn, hCsq1, hCsq2, hCsqH⟩ :=
      squashMap_props hd_pos hδ'0 hδ'1.le (hε_pos k)
    have hcomp1 := fun j (hj : j ∈ J_bdry) ↦
      comp_c2Holder_bounds hδ'0 hδ'1.le ((hg_smooth k).of_le (by simp))
        (chart j hj).contDiff_toFun hCg_nn hCg_nn hCg_nn (by norm_num) hK₂ hKδ
        hCg1 hCg2 hCgH (chart j hj).norm_fderiv_toFun (chart j hj).norm_fderiv2_toFun
        (chart j hj).hold_fderiv2_toFun
    have hcomp2 := fun j (hj : j ∈ J_bdry) ↦
      comp_c2Holder_bounds hδ'0 hδ'1.le (hcomp1 j hj).1 (hsq_cd.of_le (by simp))
        (by positivity) (by positivity) (by positivity) hCsq_nn hCsq_nn hCsq_nn
        (hcomp1 j hj).2.1 (hcomp1 j hj).2.2.1 (hcomp1 j hj).2.2.2 hCsq1 hCsq2 hCsqH
    have hcomp3 := fun j (hj : j ∈ J_bdry) ↦
      comp_c2Holder_bounds hδ'0 hδ'1.le (hcomp2 j hj).1 (chart j hj).contDiff_invFun
        (by positivity) (by positivity) (by positivity) (by norm_num) hK₂i hKδi
        (hcomp2 j hj).2.1 (hcomp2 j hj).2.2.1 (hcomp2 j hj).2.2.2
        (chart j hj).norm_fderiv_invFun (chart j hj).norm_fderiv2_invFun
        (chart j hj).hold_fderiv2_invFun
    set M1₁ : ℝ := Cg * (3 / 2)
    set M2₁ : ℝ := Cg * (3 / 2 : ℝ) ^ 2 + Cg * K₂
    set MH₁ : ℝ := Cg * (3 / 2 : ℝ) ^ δ' * (3 / 2 : ℝ) ^ 2 +
      Cg * (2 * (3 / 2 : ℝ)) * (K₂ + 2 * (3 / 2)) + (Cg * (3 / 2) + 2 * Cg) * K₂ + Cg * K_δ
    set M1₂ : ℝ := M1₁ * Csq
    set M2₂ : ℝ := M2₁ * Csq ^ 2 + M1₁ * Csq
    set MH₂ : ℝ := MH₁ * Csq ^ δ' * Csq ^ 2 + M2₁ * (2 * Csq) * (Csq + 2 * Csq) +
      (M2₁ * Csq + 2 * M1₁) * Csq + M1₁ * Csq
    set B_k : ℝ := max M₀ (max (M1₂ * 2) (max (M2₂ * 2 ^ 2 + M1₂ * K₂_inv)
      (MH₂ * (2 : ℝ) ^ δ' * 2 ^ 2 + M2₂ * (2 * 2) * (K₂_inv + 2 * 2) +
        (M2₂ * 2 + 2 * M1₂) * K₂_inv + M1₂ * K_δ_inv)))
    refine ⟨B_k, le_trans hM₀_nn (le_max_left _ _), fun j hj ↦
      ⟨(hcomp3 j hj).1, fun x ↦ (hg_bd k _).trans (le_max_left _ _),
       fun x ↦ (hcomp3 j hj).2.1 x |>.trans ((le_max_left _ _).trans (le_max_right _ _)),
       fun x ↦ (hcomp3 j hj).2.2.1 x |>.trans
         ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
       fun a b ↦ (hcomp3 j hj).2.2.2 a b |>.trans (mul_le_mul_of_nonneg_right
         ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
         (Real.rpow_nonneg (norm_nonneg _) _))⟩⟩
  have hu₀_eq_fin : ∀ k (x₀ y : Amb d), ‖y - x₀‖ ≤ h →
      u₀_seq k y = eta0 y * g_seq k y +
        ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
          if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0 := fun k x₀ y hy ↦ by
    dsimp only [u₀_seq]; rw [htsum_eq_fin (hfun k) x₀ y hy]
  have hreg_and_glob : ∀ k, MemSpatialC2Holder δ' Ω (u₀_seq k) ∧
      ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x : Amb d, |u₀_seq k x| ≤ Mg ∧
        ‖gradient (u₀_seq k) x‖ ≤ Mg ∧ |Δ (u₀_seq k) x| ≤ Mg := fun k ↦ by
    obtain ⟨Cg, hCg_nn, hCg1, hCg2, hCgH⟩ := hg_c2 k
    obtain ⟨B_k, hBk_nn, hBk⟩ := hhfun_c2 k
    set Bg : ℝ := max M₀ Cg
    have hBg_nn : 0 ≤ Bg := le_trans hM₀_nn (le_max_left _ _)
    have hm0 := mul_c2Holder_bounds hδ'0 hδ'1.le (heta0_cd.of_le (by simp))
      ((hg_smooth k).of_le (by simp)) hAeta_nn hBg_nn
      heta0_A.1 heta0_A.2.1 heta0_A.2.2.1 heta0_A.2.2.2
      (fun x ↦ (hg_bd k x).trans (le_max_left _ _))
      (fun x ↦ (hCg1 x).trans (le_max_right _ _))
      (fun x ↦ (hCg2 x).trans (le_max_right _ _))
      (fun a b ↦ (hCgH a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (norm_nonneg _) _)))
    have hmj := fun j (hj : j ∈ J_bdry) ↦
      mul_c2Holder_bounds hδ'0 hδ'1.le ((contDiff_scaledLatticeBump h j).of_le (by simp))
        (hBk j hj).1 hAeta_nn hBk_nn
        (heta_A j).1 (heta_A j).2.1 (heta_A j).2.2.1 (heta_A j).2.2.2
        (hBk j hj).2.1 (hBk j hj).2.2.1 (hBk j hj).2.2.2.1 (hBk j hj).2.2.2.2
    have hcard_le : ∀ x₀ : Amb d,
        ((@Finset.filter _ (· ∈ J_bdry) (Classical.decPred _)
          (latticeCube d h 3 x₀)).card : ℝ) ≤ (7 : ℝ) ^ d := fun x₀ ↦ by
      have h1 := (Finset.card_filter_le (latticeCube d h 3 x₀) (· ∈ J_bdry)).trans_eq
        (card_latticeCube d h 3 x₀)
      exact_mod_cast h1
    have hterm_cd : ∀ j : Fin d → ℤ,
        ContDiff ℝ 2 (fun y ↦ if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0) :=
      fun j ↦ by
        by_cases hj : j ∈ J_bdry
        · simp only [hj, ↓reduceDIte]; exact (hmj j hj).1
        · simp only [hj, ↓reduceDIte]; exact contDiff_const
    have hu_cd : ContDiff ℝ 2 (u₀_seq k) := by
      rw [contDiff_iff_contDiffAt]
      intro x₀
      have hloc_cd : ContDiff ℝ 2 (fun y ↦ eta0 y * g_seq k y +
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
            if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0) :=
        hm0.1.add (ContDiff.sum fun j _ ↦ hterm_cd j)
      refine hloc_cd.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds x₀ hh] with y hy
      rw [mem_ball, dist_eq_norm] at hy; exact hu₀_eq_fin k x₀ y hy.le
    have hD1_eq : ∀ x₀ y, ‖y - x₀‖ < h →
        fderiv ℝ (u₀_seq k) y = fderiv ℝ (fun z ↦ eta0 z * g_seq k z) y +
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
            fderiv ℝ (fun z ↦ if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0) y := by
      intro x₀ y hy
      have hev : u₀_seq k =ᶠ[𝓝 y] fun z ↦ eta0 z * g_seq k z +
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
            if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0 := by
        filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball x₀ h by
          rwa [mem_ball, dist_eq_norm])] with z hz
        rw [mem_ball, dist_eq_norm] at hz; exact hu₀_eq_fin k x₀ z hz.le
      rw [hev.fderiv_eq, fderiv_fun_add (hm0.1.differentiable (by norm_num) y)
        (DifferentiableAt.fun_sum fun j _ ↦ (hterm_cd j).differentiable (by norm_num) y),
        fderiv_fun_sum fun j _ ↦ (hterm_cd j).differentiable (by norm_num) y]
    have hD2_eq : ∀ x₀ y, ‖y - x₀‖ < h →
        fderiv ℝ (fderiv ℝ (u₀_seq k)) y =
          fderiv ℝ (fderiv ℝ (fun z ↦ eta0 z * g_seq k z)) y +
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
            fderiv ℝ (fderiv ℝ (fun z ↦
              if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0)) y := by
      intro x₀ y hy
      have hev : fderiv ℝ (u₀_seq k) =ᶠ[𝓝 y] fun w ↦
          fderiv ℝ (fun z ↦ eta0 z * g_seq k z) w +
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x₀),
            fderiv ℝ (fun z ↦ if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0) w := by
        filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball x₀ h by
          rwa [mem_ball, dist_eq_norm])] with w hw
        rw [mem_ball, dist_eq_norm] at hw; exact hD1_eq x₀ w hw
      rw [hev.fderiv_eq, fderiv_fun_add
        ((hm0.1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
        (DifferentiableAt.fun_sum fun j _ ↦
          ((hterm_cd j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y),
        fderiv_fun_sum fun j _ ↦
          ((hterm_cd j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y]
    set C0 : ℝ := A_eta * Bg + (7 : ℝ) ^ d * (A_eta * B_k)
    set C1 : ℝ := 2 * A_eta * Bg + (7 : ℝ) ^ d * (2 * A_eta * B_k)
    set C2 : ℝ := 4 * A_eta * Bg + (7 : ℝ) ^ d * (4 * A_eta * B_k)
    set CH : ℝ := max (24 * A_eta * Bg + (7 : ℝ) ^ d * (24 * A_eta * B_k))
      (2 * C2 * h⁻¹ ^ δ')
    have h0_bd : ∀ x, |u₀_seq k x| ≤ C0 := fun x ↦ by
      rw [hu₀_eq_fin k x x (by simp [hh.le])]
      refine (abs_add_le _ _).trans (add_le_add (hm0.2.1 x)
        ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      calc ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x), _
          ≤ ∑ _j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              (A_eta * B_k) := Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j ∈ J_bdry
            · simp only [hj, ↓reduceDIte]; exact (hmj j hj).2.1 x
            · simp only [hj, ↓reduceDIte, abs_zero]; positivity
        _ ≤ (7 : ℝ) ^ d * (A_eta * B_k) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le x) (by positivity)
    have h1_bd : ∀ x, ‖fderiv ℝ (u₀_seq k) x‖ ≤ C1 := fun x ↦ by
      rw [hD1_eq x x (by simp [hh])]
      refine (norm_add_le _ _).trans (add_le_add (hm0.2.2.1 x) ((norm_sum_le _ _).trans ?_))
      calc ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x), _
          ≤ ∑ _j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              (2 * A_eta * B_k) := Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j ∈ J_bdry
            · simp only [hj, ↓reduceDIte]; exact (hmj j hj).2.2.1 x
            · simp only [hj, ↓reduceDIte]
              rw [fderiv_const_apply, norm_zero]; positivity
        _ ≤ (7 : ℝ) ^ d * (2 * A_eta * B_k) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le x) (by positivity)
    have h2_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (u₀_seq k)) x‖ ≤ C2 := fun x ↦ by
      rw [hD2_eq x x (by simp [hh])]
      refine (norm_add_le _ _).trans (add_le_add (hm0.2.2.2.1 x) ((norm_sum_le _ _).trans ?_))
      calc ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x), _
          ≤ ∑ _j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              (4 * A_eta * B_k) := Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j ∈ J_bdry
            · simp only [hj, ↓reduceDIte]; exact (hmj j hj).2.2.2.1 x
            · simp only [hj, ↓reduceDIte, show fderiv ℝ (fun _ : Amb d ↦ (0 : ℝ)) = fun _ ↦ 0 from
                funext fun _ ↦ fderiv_const_apply _, fderiv_const_apply, norm_zero]; positivity
        _ ≤ (7 : ℝ) ^ d * (4 * A_eta * B_k) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le x) (by positivity)
    have hH_bd : ∀ a b, ‖fderiv ℝ (fderiv ℝ (u₀_seq k)) a -
        fderiv ℝ (fderiv ℝ (u₀_seq k)) b‖ ≤ CH * ‖a - b‖ ^ δ' := fun a b ↦ by
      by_cases hab : ‖b - a‖ < h
      · rw [hD2_eq a a (by simp [hh]), hD2_eq a b hab, add_sub_add_comm, ← Finset.sum_sub_distrib]
        have hsum_le : ‖∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _)
            (latticeCube d h 3 a),
            (fderiv ℝ (fderiv ℝ (fun z ↦
              if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0)) a -
             fderiv ℝ (fderiv ℝ (fun z ↦
              if hj : j ∈ J_bdry then eta j z * hfun k j hj z else 0)) b)‖ ≤
            (7 : ℝ) ^ d * (24 * A_eta * B_k * ‖a - b‖ ^ δ') :=
          (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j ∈ J_bdry
            · simp only [hj, ↓reduceDIte]; exact (hmj j hj).2.2.2.2 a b
            · simp only [hj, ↓reduceDIte, show fderiv ℝ (fun _ : Amb d ↦ (0 : ℝ)) = fun _ ↦ 0
                from funext fun _ ↦ fderiv_const_apply _, fderiv_const_apply, sub_self,
                norm_zero]; positivity).trans (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le a) (by positivity))
        refine (norm_add_le _ _).trans ((add_le_add (hm0.2.2.2.2 a b) hsum_le).trans ?_)
        rw [show 24 * A_eta * Bg * ‖a - b‖ ^ δ' +
            (7 : ℝ) ^ d * (24 * A_eta * B_k * ‖a - b‖ ^ δ') =
            (24 * A_eta * Bg + (7 : ℝ) ^ d * (24 * A_eta * B_k)) * ‖a - b‖ ^ δ' by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      · push Not at hab
        rw [norm_sub_rev] at hab
        have h1 : 1 ≤ h⁻¹ ^ δ' * ‖a - b‖ ^ δ' := by
          rw [← Real.mul_rpow (inv_nonneg.mpr hh.le) (norm_nonneg _)]
          exact Real.one_le_rpow (by rw [inv_mul_eq_div, one_le_div hh]; exact hab) hδ'0.le
        calc ‖fderiv ℝ (fderiv ℝ (u₀_seq k)) a - fderiv ℝ (fderiv ℝ (u₀_seq k)) b‖
            ≤ ‖fderiv ℝ (fderiv ℝ (u₀_seq k)) a‖ + ‖fderiv ℝ (fderiv ℝ (u₀_seq k)) b‖ :=
              norm_sub_le _ _
          _ ≤ 2 * C2 := by linarith [h2_bd a, h2_bd b]
          _ ≤ (2 * C2) * (h⁻¹ ^ δ' * ‖a - b‖ ^ δ') :=
              le_mul_of_one_le_right (by dsimp only [C2]; positivity) h1
          _ = (2 * C2 * h⁻¹ ^ δ') * ‖a - b‖ ^ δ' := by ring
          _ ≤ CH * ‖a - b‖ ^ δ' :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    exact memSpatialC2Holder_and_global_bounds hδ'0 hδ'1 Ω hu_cd
      (le_trans (by dsimp only [C0]; positivity) (le_max_left _ _))
      (fun x ↦ (h0_bd x).trans (le_max_left _ _))
      (fun x ↦ (h1_bd x).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun x ↦ (h2_bd x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))
      (fun a b ↦ (hH_bd a b).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (Real.rpow_nonneg (norm_nonneg _) _)))
  have hu₀_bd_M0 : ∀ k x, |u₀_seq k x| ≤ M₀ := fun k x ↦ by
    rw [hu₀_eq_fin k x x (by simp [hh.le])]
    have hsum1 := hsum_one_ball x x (by simp [hh.le])
    calc |eta0 x * g_seq k x +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              if hj : j ∈ J_bdry then eta j x * hfun k j hj x else 0|
        ≤ |eta0 x * g_seq k x| +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              |if hj : j ∈ J_bdry then eta j x * hfun k j hj x else 0| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ eta0 x * M₀ +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              eta j x * M₀ := by
          refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
          · rw [abs_mul, abs_of_nonneg (heta0_nn x)]
            exact mul_le_mul_of_nonneg_left (hg_bd k x) (heta0_nn x)
          · have hjB : j ∈ J_bdry :=
              ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2
            simp only [hjB, ↓reduceDIte, abs_mul]
            rw [show |eta j x| = eta j x from abs_of_nonneg (scaledLatticeBump_nonneg h j x)]
            exact mul_le_mul_of_nonneg_left (hg_bd k _) (scaledLatticeBump_nonneg h j x)
      _ = (eta0 x + ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _)
            (latticeCube d h 3 x), eta j x) * M₀ := by rw [← Finset.sum_mul, ← add_mul]
      _ = M₀ := by rw [hsum1, one_mul]
  have hu₀_neum : ∀ k, ∀ q ∈ frontier Ω,
      ⟪gradient (u₀_seq k) q, -inwardUnitNormal Ω q⟫_ℝ = 0 := fun k q hq ↦ by
    let Fq := @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 q)
    let δq : ℝ := min h (r / 16)
    have hδq : 0 < δq := lt_min hh (by positivity)
    have hsum_one_near : (fun y ↦ ∑ j ∈ Fq, eta j y) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ball_mem_nhds q hδq] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := hsum_one_ball q y (hy.trans_le (min_le_left _ _)).le
      rw [heta0_zero_near_bdry q hq y (hy.trans_le (min_le_right _ _)), zero_add] at h1
      exact h1
    have hu_near : u₀_seq k =ᶠ[𝓝 q] fun y ↦
        ∑ j ∈ Fq, if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0 := by
      filter_upwards [ball_mem_nhds q hδq] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [hu₀_eq_fin k q y (hy.trans_le (min_le_left _ _)).le,
        heta0_zero_near_bdry q hq y (hy.trans_le (min_le_right _ _)), zero_mul, zero_add]
    have hsum_fderiv : ∑ j ∈ Fq, fderiv ℝ (eta j) q = 0 := by
      rw [← fderiv_fun_sum fun j _ ↦ (contDiff_scaledLatticeBump h j).differentiable
        (by simp) q, hsum_one_near.fderiv_eq, fderiv_const_apply]
    set ν := -inwardUnitNormal Ω q
    have hν_eq : ν = D.outwardNormal q := (definingDomainBundle_outwardNormal Ω q).symm
    rw [inner_gradient_eq_fderiv, hu_near.fderiv_eq]
    have hdiff_t : ∀ j ∈ Fq, DifferentiableAt ℝ
        (fun y ↦ if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0) q := fun j hj ↦ by
      have hjB : j ∈ J_bdry :=
        ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2
      simp only [hjB, ↓reduceDIte]
      obtain ⟨_, _, hBk⟩ := hhfun_c2 k
      exact ((contDiff_scaledLatticeBump h j).differentiable (by simp) q).mul
        ((hBk j hjB).1.differentiable (by norm_num) q)
    rw [fderiv_fun_sum hdiff_t, FunLike.coe_sum, Finset.sum_apply]
    have hterm_eq : ∀ j ∈ Fq,
        fderiv ℝ (fun y ↦ if hj : j ∈ J_bdry then eta j y * hfun k j hj y else 0) q ν =
          g_seq k q * fderiv ℝ (eta j) q ν := fun j hj ↦ by
      have hjB : j ∈ J_bdry :=
        ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2
      simp only [hjB, ↓reduceDIte]
      obtain ⟨_, _, hBk⟩ := hhfun_c2 k
      have hdh : DifferentiableAt ℝ (hfun k j hjB) q := (hBk j hjB).1.differentiable (by norm_num) q
      have hde : DifferentiableAt ℝ (eta j) q :=
        (contDiff_scaledLatticeBump h j).differentiable (by simp) q
      rw [fderiv_fun_mul hde hdh, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul]
      by_cases hq_ts : q ∈ tsupport (eta j)
      · have hinv_lt : ‖(chart j hjB).invFun q‖ < ρ₁ := htsupp_eta_inv j hjB q hq_ts
        set w := (chart j hjB).invFun q
        have hto_w : (chart j hjB).toFun w = q := (chart j hjB).right_inv q
        have hvc0 : verticalCoord w = 0 :=
          ((chart j hjB).mem_boundary_iff w hinv_lt).mp (by
            rw [hto_w, definingDomainBundle_boundarySet]; exact hq)
        obtain ⟨hsq_cd, _, hsq_zero, hsq_deriv, _⟩ :=
          squashMap_props hd_pos hδ'0 hδ'1.le (hε_pos k)
        have hh_val : hfun k j hjB q = g_seq k q := by
          dsimp only [hfun]; rw [hsq_zero w hvc0, hto_w]
        have hh_neum : fderiv ℝ (hfun k j hjB) q ν = 0 := by
          rw [hν_eq, ← inner_gradient_eq_fderiv, ← hto_w,
            (chart j hjB).neumann_iff hd_pos w hinv_lt hvc0 (hfun k j hjB) (by rwa [hto_w])]
          have hcomp_eq : hfun k j hjB ∘ (chart j hjB).toFun =
              (g_seq k ∘ (chart j hjB).toFun) ∘ squashMap hd_pos (ε_seq k) (hε_pos k) := by
            funext y; simp [hfun, (chart j hjB).left_inv]
          rw [hcomp_eq, fderiv_comp w
            (((hg_smooth k).of_le (by simp)).comp (chart j hjB).contDiff_toFun
              |>.differentiable (by norm_num) _)
            (hsq_cd.differentiable (by simp) w),
            ContinuousLinearMap.comp_apply, hsq_deriv w hvc0, map_zero]
        rw [hh_val, hh_neum, mul_zero, zero_add]
      · have hev0 : eta j =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq_ts
        have hval0 : eta j q = 0 := image_eq_zero_of_notMem_tsupport hq_ts
        have hfd0 : fderiv ℝ (eta j) q = 0 := by rw [hev0.fderiv_eq]; simp
        rw [hval0, hfd0]; simp
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← Finset.sum_apply,
      ← FunLike.coe_sum, hsum_fderiv, _root_.zero_apply, mul_zero]
  have hu₀_conv : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∀ x ∈ closure Ω, ‖x‖ ≤ R → |u₀_seq k x - u₀ x| < ε := fun R hR ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := hg_conv (R + 2) (by linarith) (ε / 3) (by linarith)
    have huc : UniformContinuousOn U (closedBall (0 : Amb d) (R + 2)) :=
      (isCompact_closedBall (0 : Amb d) (R + 2)).uniformContinuousOn_of_continuous
        hU_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (min δ_uc 1)⁻¹)
    refine ⟨max N₁ N₂, fun k hk x hx hxR ↦ ?_⟩
    have hk1 : N₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : N₂ ≤ k := le_trans (le_max_right _ _) hk
    have hεk_lt : (3 / 2 : ℝ) * ε_seq k < min δ_uc 1 := by
      have hmin_pos : 0 < min δ_uc 1 := lt_min hδ_uc_pos zero_lt_one
      have hk_gt : 2 * (min δ_uc 1)⁻¹ < (k : ℝ) + 1 :=
        hN₂.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk2)
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      have h2 : (2 : ℝ) < ((k : ℝ) + 1) * min δ_uc 1 := by
        rwa [← div_lt_iff₀ hmin_pos, div_eq_mul_inv]
      have h1 : (2 : ℝ) * ((k : ℝ) + 1)⁻¹ < min δ_uc 1 :=
        (mul_inv_lt_iff₀ hpos).mpr (by linarith only [h2])
      dsimp only [ε_seq]; rw [one_div]; linarith
    have hg_close : |g_seq k x - U x| < ε / 3 := hN₁ k hk1 x (by linarith)
    have hh_close : ∀ j (hj : j ∈ J_bdry), |hfun k j hj x - U x| < 2 * ε / 3 := fun j hj ↦ by
      obtain ⟨_, hsq_dist, _, _, _⟩ := squashMap_props hd_pos hδ'0 hδ'1.le (hε_pos k)
      set y := (chart j hj).toFun
        (squashMap hd_pos (ε_seq k) (hε_pos k) ((chart j hj).invFun x))
      have hyx : ‖y - x‖ ≤ (3 / 2 : ℝ) * ε_seq k := by
        have hlip := (chart j hj).lip_toFun
          (squashMap hd_pos (ε_seq k) (hε_pos k) ((chart j hj).invFun x))
          ((chart j hj).invFun x)
        rw [(chart j hj).right_inv] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (hsq_dist _) (by norm_num))
      have hy_R2 : ‖y‖ ≤ R + 2 := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith [hyx, hεk_lt.trans_le (min_le_right _ _)]
      have hg_y : |g_seq k y - U y| < ε / 3 := hN₁ k hk1 y hy_R2
      have hU_yx : |U y - U x| < ε / 3 := by
        have hdist : dist y x < δ_uc := by
          rw [dist_eq_norm]; exact hyx.trans_lt (hεk_lt.trans_le (min_le_left _ _))
        simpa [Real.dist_eq] using hδ_uc y
          (by rw [mem_closedBall, dist_zero_right]; exact hy_R2)
          x (by rw [mem_closedBall, dist_zero_right]; linarith) hdist
      calc |hfun k j hj x - U x| = |g_seq k y - U x| := rfl
        _ ≤ |g_seq k y - U y| + |U y - U x| := by
            simpa [sub_add_sub_cancel] using abs_add_le (g_seq k y - U y) (U y - U x)
        _ < ε / 3 + ε / 3 := add_lt_add hg_y hU_yx
        _ = 2 * ε / 3 := by ring
    have hsum1 := hsum_one_ball x x (by simp [hh.le])
    rw [← hU_eq x hx, hu₀_eq_fin k x x (by simp [hh.le])]
    have hUx : U x = eta0 x * U x +
        ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
          if hj : j ∈ J_bdry then eta j x * U x else 0 := by
      have hcongr : ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
            (if hj : j ∈ J_bdry then eta j x * U x else 0) =
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
            eta j x * U x := Finset.sum_congr rfl fun j hj ↦ by
        have hjB : j ∈ J_bdry :=
          ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2
        simp only [hjB, ↓reduceDIte]
      rw [hcongr, ← Finset.sum_mul, ← add_mul, hsum1, one_mul]
    have hdiff_rew : eta0 x * g_seq k x +
        (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
          if hj : j ∈ J_bdry then eta j x * hfun k j hj x else 0) - U x =
        eta0 x * (g_seq k x - U x) +
        ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
          if hj : j ∈ J_bdry then eta j x * (hfun k j hj x - U x) else 0 := by
      conv_lhs => rw [hUx]
      have hsub_sum :
          (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
            if hj : j ∈ J_bdry then eta j x * hfun k j hj x else 0) -
          (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
            if hj : j ∈ J_bdry then eta j x * U x else 0) =
          ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
            if hj : j ∈ J_bdry then eta j x * (hfun k j hj x - U x) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ J_bdry
        · simp only [hj, ↓reduceDIte, mul_sub]
        · simp only [hj, ↓reduceDIte, sub_self]
      linarith only [hsub_sum]
    rw [hdiff_rew]
    calc |eta0 x * (g_seq k x - U x) +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              if hj : j ∈ J_bdry then eta j x * (hfun k j hj x - U x) else 0|
        ≤ |eta0 x * (g_seq k x - U x)| +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              |if hj : j ∈ J_bdry then eta j x * (hfun k j hj x - U x) else 0| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ eta0 x * (2 * ε / 3) +
            ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube d h 3 x),
              eta j x * (2 * ε / 3) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
          · rw [abs_mul, abs_of_nonneg (heta0_nn x)]
            exact mul_le_mul_of_nonneg_left (by linarith) (heta0_nn x)
          · have hjB : j ∈ J_bdry :=
              ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2
            simp only [hjB, ↓reduceDIte, abs_mul]
            rw [show |eta j x| = eta j x from abs_of_nonneg (scaledLatticeBump_nonneg h j x)]
            exact mul_le_mul_of_nonneg_left (hh_close j hjB).le (scaledLatticeBump_nonneg h j x)
      _ = (eta0 x + ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _)
            (latticeCube d h 3 x), eta j x) * (2 * ε / 3) := by rw [← Finset.sum_mul, ← add_mul]
      _ = 2 * ε / 3 := by rw [hsum1, one_mul]
      _ < ε := by linarith
  exact ⟨u₀_seq, fun k ↦ Classical.choose (hreg_and_glob k).2,
    fun k ↦ (hreg_and_glob k).1,
    fun k ↦ Classical.choose_spec (hreg_and_glob k).2,
    fun k x _ ↦ hu₀_bd_M0 k x, hu₀_neum, hu₀_conv⟩

end UnboundedInitialApprox

end PaperLib.PDE

end
