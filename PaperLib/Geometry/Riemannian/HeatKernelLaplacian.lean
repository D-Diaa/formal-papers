module

public import PaperLib.Geometry.Riemannian.NormalBallExpansion
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Small-Time Gaussian Kernel Asymptotics on Riemannian Submanifolds

Small-time asymptotics of localized Euclidean heat-kernel averages on a compact boundaryless
smooth Riemannian submanifold `ι : M → EuclideanSpace ℝ (Fin m)` (Belkin and Niyogi, 2008).
Using geodesic normal coordinates, the Taylor expansion of the Riemannian volume density, and the
orthogonality of the second fundamental form to the tangent space (imported from
`PaperLib.Geometry.Riemannian.NormalBallExpansion`), the localized Gaussian integral converges
to the pointwise value `φ p` as `t → 0⁺`, while the normalized heat-kernel difference quotient
converges to `-laplaceBeltrami I φ p`.

## Main declarations

- `TauCeti.Manifold.gaussianSubmanifoldIntegral`,
  `TauCeti.Manifold.gaussianSubmanifoldIntegral_def`: localized Euclidean Gaussian integral on a
  submanifold of Euclidean space, together with positivity and linearity lemmas.
- `TauCeti.Manifold.tendsto_gaussianSubmanifoldIntegral_zero`: zeroth-order normalization
  `gaussianSubmanifoldIntegral I ι t ε p φ → φ p` as `t → 0⁺` for continuous `φ`.
- `TauCeti.Manifold.tendsto_sub_gaussianSubmanifoldIntegral_div_self`,
  `TauCeti.Manifold.tendsto_sub_gaussianSubmanifoldIntegral_div_self_of_apply_eq_zero`:
  first-order heat-kernel Laplacian convergence `(φ p * G_t 1(p) - G_t φ(p)) / t → -Δ φ(p)` as
  `t → 0⁺` for smooth `φ`.
- `TauCeti.Manifold.tendsto_gaussianSubmanifoldIntegral_circle_zero`,
  `TauCeti.Manifold.tendsto_sub_gaussianSubmanifoldIntegral_circle_div_self`: concrete unit-circle
  instantiation in `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Localized Euclidean Gaussian kernel integral -/

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **localized Euclidean Gaussian kernel integral** of `φ : M → ℝ` at `p : M` with scale
`t > 0` and cutoff radius `ε > 0` along `ι : M → EuclideanSpace ℝ (Fin m)`:
`(4 π t)^(-dim M / 2) ∫_{‖ι p - ι y‖ < ε} exp(-‖ι p - ι y‖² / (4 t)) φ(y) dV(y)`. -/
def gaussianSubmanifoldIntegral
    {m : ℕ} (ι : M → EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (p : M) (φ : M → ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ y in {z : M | ‖ι p - ι z‖ < ε},
      Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M)

/-- Definitional unfolding of `TauCeti.Manifold.gaussianSubmanifoldIntegral`. -/
theorem gaussianSubmanifoldIntegral_def
    {m : ℕ} (ι : M → EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (p : M) (φ : M → ℝ) :
    gaussianSubmanifoldIntegral I ι t ε p φ =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in {z : M | ‖ι p - ι z‖ < ε},
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M) := rfl

variable {I}

/-- Nonnegativity of `gaussianSubmanifoldIntegral` for `0 < t` and nonnegative integrands on the
cutoff ball. -/
theorem gaussianSubmanifoldIntegral_nonneg
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι) {t ε : ℝ} (ht : 0 < t)
    (p : M) {φ : M → ℝ} (hφ : ∀ y ∈ {z : M | ‖ι p - ι z‖ < ε}, 0 ≤ φ y) :
    0 ≤ gaussianSubmanifoldIntegral I ι t ε p φ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (setIntegral_nonneg (isOpen_lt (continuous_const.sub hι).norm continuous_const).measurableSet
      fun y hy ↦ mul_nonneg (Real.exp_pos _).le (hφ y hy))

/-- Additivity of `gaussianSubmanifoldIntegral` in the integrand on a compact manifold. -/
theorem gaussianSubmanifoldIntegral_add [CompactSpace M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι) (t ε : ℝ) (p : M)
    {φ ψ : M → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    gaussianSubmanifoldIntegral I ι t ε p (fun y ↦ φ y + ψ y) =
      gaussianSubmanifoldIntegral I ι t ε p φ + gaussianSubmanifoldIntegral I ι t ε p ψ := by
  have hint (g : M → ℝ) (hg : Continuous g) :
      IntegrableOn (fun y ↦ Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y)
        {z : M | ‖ι p - ι z‖ < ε} (TauCeti.riemannianVolume I M) :=
    ((by fun_prop : Continuous fun y ↦ Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y
      ).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ).mono_set
      (subset_univ _)
  simp only [gaussianSubmanifoldIntegral_def, mul_add]
  rw [integral_add (hint φ hφ) (hint ψ hψ), mul_add]

/-- Scalar homogeneity of `gaussianSubmanifoldIntegral`. -/
theorem gaussianSubmanifoldIntegral_smul
    {m : ℕ} (ι : M → EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (p : M) (c : ℝ) (φ : M → ℝ) :
    gaussianSubmanifoldIntegral I ι t ε p (fun y ↦ c * φ y) =
      c * gaussianSubmanifoldIntegral I ι t ε p φ := by
  simp only [gaussianSubmanifoldIntegral_def,
    show (fun y ↦ Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * (c * φ y)) =
      fun y ↦ c * (Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y) by funext y; ring,
    integral_const_mul]; ring

/-- Difference identity expressing `φ p * G_t 1(p) - G_t φ(p)` as a single localized Gaussian
integral of `y ↦ φ p - φ y`. -/
theorem gaussianSubmanifoldIntegral_sub_apply_eq [CompactSpace M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι) (t ε : ℝ) (p : M)
    {φ : M → ℝ} (hφ : Continuous φ) :
    φ p * gaussianSubmanifoldIntegral I ι t ε p (fun _ ↦ 1) -
        gaussianSubmanifoldIntegral I ι t ε p φ =
      gaussianSubmanifoldIntegral I ι t ε p (fun y ↦ φ p - φ y) := by
  have h1 := gaussianSubmanifoldIntegral_add (I := I) hι t ε p
    (φ := fun y ↦ φ p - φ y) (ψ := φ) (continuous_const.sub hφ) hφ
  rw [show (fun y ↦ (φ p - φ y) + φ y) = fun _ ↦ φ p * (1 : ℝ) by funext _; ring,
    gaussianSubmanifoldIntegral_smul] at h1
  linarith

end Definition

/-! ### 2. Small-time Gaussian kernel asymptotics on compact submanifolds -/

section MainTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuous_stdGaussian (d : ℕ) : Continuous (TauCeti.stdGaussian d) := by
  rw [show TauCeti.stdGaussian d = fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖w‖ ^ 2 / 4)
    from funext (TauCeti.stdGaussian_def d)]; fun_prop

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma integrableOn_of_continuous_compact {f : M → ℝ} (hf : Continuous f) (S : Set M) :
    IntegrableOn f S (TauCeti.riemannianVolume I M) :=
  (hf.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ).mono_set
    (subset_univ _)

private lemma abs_setIntegral_ball_le_integral_of_norm_le {d : ℕ} (R : ℝ)
    {f Dom : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (Metric.ball 0 R) volume) (hDom : Integrable Dom volume)
    (hDom0 : ∀ w, 0 ≤ Dom w) (hpt : ∀ w ∈ Metric.ball 0 R, ‖f w‖ ≤ Dom w) :
    |∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f w| ≤ ∫ w, Dom w :=
  (by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun w : EuclideanSpace ℝ (Fin d) ↦ f w) :
    |∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f w| ≤
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖f w‖).trans
    ((setIntegral_mono_on hf.norm hDom.integrableOn Metric.isOpen_ball.measurableSet hpt).trans
      (setIntegral_le_integral hDom (ae_of_all _ hDom0)))

omit [MeasurableSpace M] [BorelSpace M] in
private lemma exists_sup_norm_on_compact {f : M → ℝ} (hf : Continuous f) :
    ∃ C ≥ 0, ∀ y : M, |f y| ≤ C := by
  by_cases hne : (Set.univ : Set M).Nonempty
  · obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn hne hf.abs.continuousOn
    exact ⟨|f y₀|, abs_nonneg _, fun y ↦ hy₀ (mem_univ y)⟩
  · exact ⟨0, le_rfl, fun y ↦ False.elim (hne ⟨y, mem_univ y⟩)⟩

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma tendsto_outer_gaussian_integral_zero
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (_hι : Continuous ι)
    {δ : ℝ} (hδ : 0 < δ) (p : M) {S : Set M}
    (hS_dist : ∀ z ∈ S, δ ≤ ‖ι p - ι z‖) {ψ : M → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun t ↦
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in S, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * ψ y
          ∂(TauCeti.riemannianVolume I M)) / t)
      (𝓝[>] 0) (𝓝 0) := by
  let d := Module.finrank ℝ E
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_sup_norm_on_compact hψ
  have hfin : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
  let V_M : ℝ := (TauCeti.riemannianVolume I M).real Set.univ
  let N : ℕ := d + 2
  let C_N : ℝ := (2 * ((2 * N : ℕ) : ℝ) + 2) ^ (2 * N) / δ ^ (2 * N)
  let C_tot : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * C_N * Mψ * V_M
  have hlim0 : Tendsto (fun t : ℝ ↦ C_tot * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_tot)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ))))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  have hexp_bound : Real.exp (-δ ^ 2 / (4 * t)) ≤ C_N * t ^ N := by
    have hb := TauCeti.one_add_pow_mul_exp_neg_sq_div_four_le (2 * N)
      (r := δ / Real.sqrt t) (by positivity)
    rw [show -(δ / Real.sqrt t) ^ 2 / 4 = -δ ^ 2 / (4 * t) by
      rw [div_pow, Real.sq_sqrt ht0.le]; ring] at hb
    have h1 : (δ / Real.sqrt t) ^ (2 * N) * Real.exp (-δ ^ 2 / (4 * t)) ≤
        (2 * ((2 * N : ℕ) : ℝ) + 2) ^ (2 * N) := by
      rw [← show 2 * (((2 * N : ℕ) : ℝ) + 1) = 2 * ((2 * N : ℕ) : ℝ) + 2 by ring]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) (2 * N)) (Real.exp_pos _).le).trans hb
    rw [div_pow, pow_mul (Real.sqrt t) 2 N, Real.sq_sqrt ht0.le, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos ht0 N)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ (2 * N))]; linarith
  have hint_norm : ‖∫ y in S, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * ψ y
      ∂(TauCeti.riemannianVolume I M)‖ ≤ (C_N * t ^ N * Mψ) * V_M := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top (TauCeti.riemannianVolume I M) S)
      fun y hy ↦ ?_).trans
      (mul_le_mul_of_nonneg_left
        (measureReal_mono (subset_univ S) (measure_ne_top (TauCeti.riemannianVolume I M) Set.univ))
        (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_y : Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) ≤ Real.exp (-δ ^ 2 / (4 * t)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (pow_le_pow_left₀ hδ.le (hS_dist y hy) 2)) (by positivity))
    exact mul_le_mul (hexp_y.trans hexp_bound) (hMψ y) (abs_nonneg _) (by positivity)
  have ht_pow : t ^ (-(d : ℝ) / 2) * t ^ N / t ≤ t := by
    have h1 : t ^ (-(d : ℝ) / 2) ≤ t ^ (-(d : ℝ)) := by
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg ht0.le, Real.rpow_neg ht0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith))
    have h2 : t ^ (-(d : ℝ)) * t ^ N = t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0,
        show -(d : ℝ) + (N : ℝ) = (2 : ℝ) by simp [N], Real.rpow_two]
    calc t ^ (-(d : ℝ) / 2) * t ^ N / t ≤ (t ^ (-(d : ℝ)) * t ^ N) / t := by gcongr
      _ = t ^ 2 / t := by rw [h2]
      _ = t := by field_simp [ht0.ne']
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), Real.mul_rpow (by positivity) ht0.le]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
        ‖∫ y in S, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * ψ y
          ∂(TauCeti.riemannianVolume I M)‖ / t
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
        ((C_N * t ^ N * Mψ) * V_M) / t := by gcongr
    _ = C_tot * (t ^ (-(d : ℝ) / 2) * t ^ N / t) := by simp only [C_tot]; ring
    _ ≤ C_tot * t := mul_le_mul_of_nonneg_left ht_pow (by positivity)

private lemma setIntegral_normalBall_eq
    (p : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    {r : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r)) {g : M → ℝ} (hg : Continuous g) :
    ∫ y in riemannianExp I M p '' Metric.ball 0 r, g y ∂(TauCeti.riemannianVolume I M) =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
        TauCeti.riemannianJacobian (I := I)
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
          (riemannianExp I M p ∘ b.repr.symm) u *
        g (riemannianExp I M p (b.repr.symm u)) := by
  let d := Module.finrank ℝ E
  let e := b.repr.symm
  let bStd := EuclideanSpace.basisFun (Fin d) ℝ
  let γ₀ := riemannianExp I M p ∘ e
  have hmaps : MapsTo e.toContinuousLinearMap (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
      (Metric.ball 0 r) := fun u hu ↦ by
    simpa [Metric.mem_ball, dist_zero_right, e.norm_map] using hu
  obtain ⟨Φ_inf, hΦ_src, hΦ_coe⟩ := hU.exists_partialDiffeomorph_riemannianExp_comp
    e.toContinuousLinearEquiv Metric.isOpen_ball hmaps
  let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I (EuclideanSpace ℝ (Fin d)) M 1 :=
    { toPartialEquiv := Φ_inf.toPartialEquiv, open_source := Φ_inf.open_source,
      open_target := Φ_inf.open_target,
      contMDiffOn_toFun := Φ_inf.contMDiffOn_toFun.of_le (by simp),
      contMDiffOn_invFun := Φ_inf.contMDiffOn_invFun.of_le (by simp) }
  have hΦ_apply (u : EuclideanSpace ℝ (Fin d)) : Φ u = γ₀ u := congrFun hΦ_coe u
  have hΦ_tgt : Φ.target = riemannianExp I M p '' Metric.ball 0 r := by
    rw [← Φ.toPartialEquiv.image_source_eq_target]
    change Φ_inf.toPartialEquiv.source.image Φ = _; rw [hΦ_src]; ext y
    simp only [mem_image, hΦ_apply, γ₀, Function.comp_apply, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨e u, by simpa [e.norm_map] using hu, h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨b.repr v, by simpa [b.repr.norm_map] using hv, by simp [e, h]⟩⟩
  have hγ₀_cmd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I 1 γ₀ (Metric.ball 0 r) :=
    (hΦ_src ▸ Φ.contMDiffOn_toFun).congr fun u _ ↦ (hΦ_apply u).symm
  have hJ_cont : ContinuousOn (TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀)
      (Metric.ball 0 r) :=
    TauCeti.continuousOn_riemannianJacobian bStd.toBasis hγ₀_cmd Metric.isOpen_ball
  have hJ_eq (u : EuclideanSpace ℝ (Fin d)) :
      TauCeti.riemannianJacobian (I := I) bStd.toBasis Φ u =
        TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u := by
    simp only [TauCeti.riemannianJacobian_eq_sqrt_det_gram]; congr 2; ext i j
    rw [show (Φ : EuclideanSpace ℝ (Fin d) → M) = γ₀ from funext hΦ_apply]
  have hlint_eq (f : M → ℝ) (hf0 : ∀ y, 0 ≤ f y) :
      ∫⁻ y in riemannianExp I M p '' Metric.ball 0 r, ENNReal.ofReal ‖f y‖
          ∂(TauCeti.riemannianVolume I M) =
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          ENNReal.ofReal ‖TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * f (γ₀ u)‖ := by
    have hcov := Φ.setLIntegral_riemannianVolume_eq one_ne_zero bStd.toBasis
      (fun y ↦ ENNReal.ofReal (f y))
    change ∫⁻ y in Φ.target, ENNReal.ofReal (f y) ∂(TauCeti.riemannianVolume I M) =
      ∫⁻ x in Φ_inf.toPartialEquiv.source,
        ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) bStd.toBasis Φ x) *
          ENNReal.ofReal (f (Φ x)) ∂bStd.toBasis.addHaar at hcov
    rw [hΦ_tgt, hΦ_src, bStd.addHaar_eq_volume] at hcov
    rw [setLIntegral_congr_fun hU.isOpen_image.measurableSet (fun y _ ↦ by
        rw [Real.norm_of_nonneg (hf0 y)]), hcov]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ ↦ ?_
    have hJnn := TauCeti.riemannianJacobian_nonneg (I := I) bStd.toBasis γ₀ u
    rw [hJ_eq u, hΦ_apply, ← ENNReal.ofReal_mul hJnn,
      Real.norm_of_nonneg (mul_nonneg hJnn (hf0 _))]
  have hrhs_bdd (f : M → ℝ) (hf_cont : Continuous f) (hf0 : ∀ y, 0 ≤ f y) :
      IntegrableOn
        (fun u ↦ TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * f (γ₀ u))
        (Metric.ball 0 r) volume := by
    refine ⟨(hJ_cont.mul (hf_cont.comp_continuousOn hγ₀_cmd.continuousOn)).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet, ?_⟩
    have hfin : HasFiniteIntegral f ((TauCeti.riemannianVolume I M).restrict
        (riemannianExp I M p '' Metric.ball 0 r)) :=
      (integrableOn_of_continuous_compact (I := I) hf_cont _).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin ⊢
    rwa [← hlint_eq f hf0]
  have hnonneg_case (f : M → ℝ) (hf_cont : Continuous f) (hf0 : ∀ y, 0 ≤ f y) :
      ∫ y in riemannianExp I M p '' Metric.ball 0 r, f y ∂(TauCeti.riemannianVolume I M) =
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * f (γ₀ u) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0)
        (integrableOn_of_continuous_compact hf_cont _).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u ↦ mul_nonneg (TauCeti.riemannianJacobian_nonneg _ _ _) (hf0 _))
        (hrhs_bdd f hf_cont hf0).aestronglyMeasurable]
    have h1 := hlint_eq f hf0
    simp only [Real.norm_of_nonneg (hf0 _), Real.norm_of_nonneg
      (mul_nonneg (TauCeti.riemannianJacobian_nonneg (I := I) bStd.toBasis γ₀ _) (hf0 _))] at h1
    exact congrArg ENNReal.toReal h1
  let g_pos : M → ℝ := fun y ↦ max (g y) 0
  let g_neg : M → ℝ := fun y ↦ max (-g y) 0
  have hg_split : g = fun y ↦ g_pos y - g_neg y := by
    funext y; dsimp only [g_pos, g_neg]
    rcases le_total (g y) 0 with h | h <;> simp [h]
  have hrhs_split : (fun u ↦ TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * g (γ₀ u)) =
      fun u ↦ TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * g_pos (γ₀ u) -
        TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * g_neg (γ₀ u) := by
    funext u; rw [hg_split]; dsimp only; ring
  change ∫ y in riemannianExp I M p '' Metric.ball 0 r, g y ∂(TauCeti.riemannianVolume I M) =
    ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      TauCeti.riemannianJacobian (I := I) bStd.toBasis γ₀ u * g (γ₀ u)
  conv_lhs => rw [hg_split]; dsimp only
  conv_rhs => rw [hrhs_split]
  have hint_pos : IntegrableOn g_pos (riemannianExp I M p '' Metric.ball 0 r)
      (TauCeti.riemannianVolume I M) :=
    integrableOn_of_continuous_compact (hg.max continuous_const) _
  have hint_neg : IntegrableOn g_neg (riemannianExp I M p '' Metric.ball 0 r)
      (TauCeti.riemannianVolume I M) :=
    integrableOn_of_continuous_compact (hg.neg.max continuous_const) _
  rw [integral_sub hint_pos hint_neg,
    integral_sub (hrhs_bdd g_pos (hg.max continuous_const) (fun _ ↦ le_max_right _ _))
      (hrhs_bdd g_neg (hg.neg.max continuous_const) (fun _ ↦ le_max_right _ _)),
    hnonneg_case g_pos (hg.max continuous_const) (fun _ ↦ le_max_right _ _),
    hnonneg_case g_neg (hg.neg.max continuous_const) (fun _ ↦ le_max_right _ _)]

private lemma setIntegral_normalBall_rescaled_eq
    (p : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    {r : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {g : M → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) =
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r / Real.sqrt t),
          Real.exp (-‖ι p - ι (riemannianExp I M p (b.repr.symm (Real.sqrt t • w)))‖ ^ 2 /
              (4 * t)) *
            TauCeti.riemannianJacobian (I := I)
              (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
              (riemannianExp I M p ∘ b.repr.symm) (Real.sqrt t • w) *
            g (riemannianExp I M p (b.repr.symm (Real.sqrt t • w))) := by
  let d := Module.finrank ℝ E
  let γ₀ : EuclideanSpace ℝ (Fin d) → M := riemannianExp I M p ∘ b.repr.symm
  let J : EuclideanSpace ℝ (Fin d) → ℝ :=
    TauCeti.riemannianJacobian (I := I) (EuclideanSpace.basisFun (Fin d) ℝ).toBasis γ₀
  have hg_prod : Continuous (fun y : M ↦ Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y) := by
    fun_prop
  rw [setIntegral_normalBall_eq p b hU hg_prod]
  have hcongr : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      J u * (Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u)) =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        Real.exp (-‖u‖ ^ 2 / (4 * t)) *
          (Real.exp (‖u‖ ^ 2 / (4 * t)) * J u *
            Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u)) := by
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ ↦ ?_
    calc J u * (Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u))
        = (Real.exp (-‖u‖ ^ 2 / (4 * t)) * Real.exp (‖u‖ ^ 2 / (4 * t))) *
            (J u * Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u)) := by
          rw [← Real.exp_add, show -‖u‖ ^ 2 / (4 * t) + ‖u‖ ^ 2 / (4 * t) = 0 by ring,
            Real.exp_zero, one_mul, mul_assoc]
      _ = Real.exp (-‖u‖ ^ 2 / (4 * t)) *
            (Real.exp (‖u‖ ^ 2 / (4 * t)) * J u *
              Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u)) := by ring
  change (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        J u * (Real.exp (-‖ι p - ι (γ₀ u)‖ ^ 2 / (4 * t)) * g (γ₀ u)) =
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
        Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
          J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w))
  rw [hcongr, setIntegral_rescaled_ball d ht]; congr 1
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ ?_
  rw [stdGaussian_eq_exp_smul d ht w]
  calc Real.exp (-‖Real.sqrt t • w‖ ^ 2 / (4 * t)) *
        (Real.exp (‖Real.sqrt t • w‖ ^ 2 / (4 * t)) * J (Real.sqrt t • w) *
          Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
          g (γ₀ (Real.sqrt t • w)))
      = (Real.exp (-‖Real.sqrt t • w‖ ^ 2 / (4 * t)) *
          Real.exp (‖Real.sqrt t • w‖ ^ 2 / (4 * t))) *
          (Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
            J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w))) := by ring
    _ = Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
          J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w)) := by
        rw [← Real.exp_add, show -‖Real.sqrt t • w‖ ^ 2 / (4 * t) +
          ‖Real.sqrt t • w‖ ^ 2 / (4 * t) = 0 by ring, Real.exp_zero, one_mul]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma exists_outer_ambient_sep
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    (hinj : Function.Injective ι) (p : M) {W : Set M} (hW_open : IsOpen W)
    (hpW : p ∈ W) (S : Set M) :
    ∃ δ > 0, ∀ z ∈ S \ W, δ ≤ ‖ι p - ι z‖ := by
  by_cases hne : ((Set.univ : Set M) \ W).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      (isCompact_univ.diff hW_open).exists_isMinOn hne (continuous_const.sub hι).norm.continuousOn
    exact ⟨‖ι p - ι z₀‖,
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (fun h' : z₀ = p ↦ hz₀.2 (h' ▸ hpW)) (hinj h.symm)),
      fun z hz ↦ hmin ⟨mem_univ z, hz.2⟩⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hne.subset ⟨mem_univ z, hz.2⟩)⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma integrableOn_rescaled_ball_of_continuousOn
    {d m k : ℕ} {r t C_dom : ℝ} (ht : 0 < t) (p : M)
    {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {γ₀ : EuclideanSpace ℝ (Fin d) → M} (hγ₀ : ContinuousOn γ₀ (Metric.ball 0 r))
    {J : EuclideanSpace ℝ (Fin d) → ℝ} (hJ : ContinuousOn J (Metric.ball 0 r))
    {g : M → ℝ} (hg : Continuous g)
    (hdom_pt : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
      |Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
        J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w))| ≤
        C_dom * ((1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 8))) :
    IntegrableOn
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
          J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t)) volume := by
  have hmaps_s := mapsTo_smul_sqrt_ball d (r := r) ht
  have hcont_sc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) := by fun_prop
  have hcont_γs := hγ₀.comp hcont_sc.continuousOn hmaps_s
  have hcont_F : ContinuousOn
      (fun w ↦ Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
        J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w)))
      (Metric.ball 0 (r / Real.sqrt t)) :=
    ((Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.sub (hι.comp_continuousOn hcont_γs)).norm.pow 2).neg.div_const
        (4 * t))).mul
      (hJ.comp hcont_sc.continuousOn hmaps_s)).mul (hg.comp_continuousOn hcont_γs)
  refine (((integrable_one_add_norm_pow_mul_exp_neg_sq_div_eight d k).const_mul
    C_dom).integrableOn (s := Metric.ball 0 (r / Real.sqrt t))).mono'
    (hcont_F.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    (ae_restrict_mem Metric.isOpen_ball.measurableSet |>.mono fun w hw ↦ by
      rw [Real.norm_eq_abs]; exact hdom_pt w hw)

private lemma exp_neg_div_le_exp_neg_div_eight {d : ℕ} {a t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin d)) (ha_low : ‖Real.sqrt t • w‖ ^ 2 / 2 ≤ a) :
    Real.exp (-a / (4 * t)) ≤ Real.exp (-‖w‖ ^ 2 / 8) := by
  apply Real.exp_le_exp.mpr
  have hsq : ‖Real.sqrt t • w‖ ^ 2 / 2 = t * ‖w‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma abs_exp_dist_sq_sub_stdGaussian_le {d : ℕ} {a C_d t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin d)) (ha_low : ‖Real.sqrt t • w‖ ^ 2 / 2 ≤ a)
    (hab : |a - ‖Real.sqrt t • w‖ ^ 2| ≤ C_d * ‖Real.sqrt t • w‖ ^ 4) :
    |Real.exp (-a / (4 * t)) - TauCeti.stdGaussian d w| ≤
      Real.exp (-‖w‖ ^ 2 / 8) * (C_d * t * ‖w‖ ^ 4 / 4) := by
  have hexp_diff := abs_exp_neg_div_sub_exp_neg_div_le ht ha_low (sq_nonneg _)
  rw [← stdGaussian_eq_exp_smul d ht w] at hexp_diff
  have hnorm_u : ‖Real.sqrt t • w‖ = Real.sqrt t * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  rw [show -‖Real.sqrt t • w‖ ^ 2 / (8 * t) = -‖w‖ ^ 2 / 8 by
    rw [hnorm_u, mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']] at hexp_diff
  have hu_pow4 : ‖Real.sqrt t • w‖ ^ 4 = t ^ 2 * ‖w‖ ^ 4 := by
    rw [hnorm_u, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht.le]
  refine hexp_diff.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : |a - ‖Real.sqrt t • w‖ ^ 2| ≤ C_d * (t ^ 2 * ‖w‖ ^ 4) := by
    simpa [hu_pow4] using hab
  nlinarith [ht]

/-- Shared normal-ball setup at `p : M` with respect to an orthonormal basis `b` of
`TangentSpace I p`. -/
private structure NormalBallSetup
    {m : ℕ} (ι : M → EuclideanSpace ℝ (Fin m)) (ε : ℝ) (p : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)) where
  r : ℝ
  hr : 0 < r
  hr_one : r ≤ 1
  hU : IsNormalDomain I M p (Metric.ball 0 r)
  hγ_cont : ContinuousOn (riemannianExp I M p ∘ b.repr.symm)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r)
  hJ_cont : ContinuousOn
    (TauCeti.riemannianJacobian (I := I)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
      (riemannianExp I M p ∘ b.repr.symm))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r)
  hW_sub : riemannianExp I M p '' Metric.ball 0 r ⊆ {z : M | ‖ι p - ι z‖ < ε}
  δ : ℝ
  hδ : 0 < δ
  houter_dist : ∀ z ∈ {z : M | ‖ι p - ι z‖ < ε} \ (riemannianExp I M p '' Metric.ball 0 r),
    δ ≤ ‖ι p - ι z‖
  C_J : ℝ
  hCJ0 : 0 ≤ C_J
  hJ_est : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
    |TauCeti.riemannianJacobian (I := I)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
      (riemannianExp I M p ∘ b.repr.symm) u - 1| ≤ C_J * ‖u‖ ^ 2
  hJ_bdd : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
    |TauCeti.riemannianJacobian (I := I)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
      (riemannianExp I M p ∘ b.repr.symm) u| ≤ 1 + C_J
  C_d : ℝ
  hCd0 : 0 ≤ C_d
  hdist_est : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
    |‖ι p - ι (riemannianExp I M p (b.repr.symm u))‖ ^ 2 - ‖u‖ ^ 2| ≤ C_d * ‖u‖ ^ 4 ∧
      ‖u‖ ^ 2 / 2 ≤ ‖ι p - ι (riemannianExp I M p (b.repr.symm u))‖ ^ 2

omit [MeasurableSpace M] [BorelSpace M] in
private lemma exists_normalBallSetup [I.Boundaryless] [T2Space M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι) (hinj : Function.Injective ι)
    {ε r_extra : ℝ} (hε : 0 < ε) (hr_extra : 0 < r_extra) (p : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)) :
    ∃ S : NormalBallSetup (I := I) ι ε p b, S.r ≤ r_extra := by
  let d := Module.finrank ℝ E
  let e := b.repr.symm
  let bStd := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨r₀, hr₀, hU₀⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₁, hr₁, C_J, hCJ0, hJ_est⟩ := exists_riemannianJacobian_sub_one_le p b
  obtain ⟨r₂, hr₂, C_d, hCd0, hdist_est⟩ := exists_ambient_norm_sq_sub_le hι p b
  have hexp_cont : ContinuousAt (fun v : TangentSpace I p ↦ ι (riemannianExp I M p v)) 0 :=
    (hι.contMDiff.continuous.continuousAt).comp
      ((continuousOn_riemannianExp p).continuousAt
        ((isOpen_expDomain p).mem_nhds (zero_mem_expDomain p)))
  have hlim_ι : Tendsto (fun v : TangentSpace I p ↦ ι (riemannianExp I M p v)) (𝓝 0) (𝓝 (ι p)) := by
    simpa [riemannianExp_zero] using hexp_cont.tendsto
  obtain ⟨r₃, hr₃, hball_ε⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlim_ι.eventually (Metric.ball_mem_nhds (ι p) hε))
  let r : ℝ := min (min r₀ r₁) (min (min r₂ r₃) (min r_extra 1))
  have hr : 0 < r :=
    lt_min (lt_min hr₀ hr₁) (lt_min (lt_min hr₂ hr₃) (lt_min hr_extra zero_lt_one))
  have hr_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_r₂ : r ≤ r₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_r₃ : r ≤ r₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_ex : r ≤ r_extra := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_one : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU : IsNormalDomain I M p (Metric.ball 0 r) := hU₀.ball (Metric.ball_subset_ball hr_r₀) hr
  have hmaps_e : MapsTo e (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (Metric.ball 0 r) :=
    fun u hu ↦ by simpa [Metric.mem_ball, dist_zero_right, e.norm_map] using hu
  have hγ_cont : ContinuousOn (riemannianExp I M p ∘ e)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    (hU.isLocalDiffeomorphOn.contMDiffOn.continuousOn).comp e.continuous.continuousOn hmaps_e
  have hJ_cont : ContinuousOn
      (TauCeti.riemannianJacobian (I := I) bStd.toBasis (riemannianExp I M p ∘ e))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    TauCeti.continuousOn_riemannianJacobian _
      (((hU.isLocalDiffeomorphOn.contMDiffOn).comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        (e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.contMDiffOn
        hmaps_e).of_le (by simp))
      Metric.isOpen_ball
  have hW_sub : riemannianExp I M p '' Metric.ball 0 r ⊆ {z : M | ‖ι p - ι z‖ < ε} := by
    rintro _ ⟨v, hv, rfl⟩
    have hb := Metric.mem_ball.mp (hball_ε v ((Metric.ball_subset_ball hr_r₃) hv))
    rwa [dist_eq_norm, norm_sub_rev] at hb
  obtain ⟨δ, hδ, houter_dist⟩ := exists_outer_ambient_sep hι.contMDiff.continuous hinj p
    hU.isOpen_image hU.self_mem_image {z : M | ‖ι p - ι z‖ < ε}
  refine ⟨⟨r, hr, hr_one, hU, hγ_cont, hJ_cont, hW_sub, δ, hδ, houter_dist, C_J, hCJ0,
    fun u hu ↦ hJ_est u ((Metric.ball_subset_ball hr_r₁) hu),
    fun u hu ↦ ?_, C_d, hCd0,
    fun u hu ↦ hdist_est u ((Metric.ball_subset_ball hr_r₂) hu)⟩, hr_ex⟩
  have hu_one : ‖u‖ ≤ 1 := by
    have hlt : ‖u‖ < 1 := by
      simpa [dist_zero_right] using Metric.mem_ball.mp ((Metric.ball_subset_ball hr_one) hu)
    exact hlt.le
  have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have h1 := hJ_est u ((Metric.ball_subset_ball hr_r₁) hu)
  rw [abs_of_nonneg (TauCeti.riemannianJacobian_nonneg _ _ _)]
  have h2 := (abs_le.mp h1).2
  nlinarith [norm_nonneg u, hu_sq]

private lemma NormalBallSetup.split_integral
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {ε : ℝ} {p : M} {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)}
    (S : NormalBallSetup (I := I) ι ε p b) (t : ℝ) {g : M → ℝ} (hg : Continuous g) :
    gaussianSubmanifoldIntegral I ι t ε p g =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in riemannianExp I M p '' Metric.ball 0 S.r,
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) +
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in {z : M | ‖ι p - ι z‖ < ε} \ (riemannianExp I M p '' Metric.ball 0 S.r),
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) := by
  rw [gaussianSubmanifoldIntegral_def]
  have hBε_meas : MeasurableSet {z : M | ‖ι p - ι z‖ < ε} :=
    (isOpen_lt (continuous_const.sub hι).norm continuous_const).measurableSet
  have hint : IntegrableOn (fun y : M ↦ Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y)
      {z : M | ‖ι p - ι z‖ < ε} (TauCeti.riemannianVolume I M) :=
    integrableOn_of_continuous_compact (by fun_prop) _
  have hunion : (riemannianExp I M p '' Metric.ball 0 S.r) ∪
      ({z : M | ‖ι p - ι z‖ < ε} \ (riemannianExp I M p '' Metric.ball 0 S.r)) =
      {z : M | ‖ι p - ι z‖ < ε} := Set.union_sdiff_cancel S.hW_sub
  conv_lhs => rw [← hunion]
  rw [setIntegral_union disjoint_sdiff_self_right
    (hBε_meas.diff S.hU.isOpen_image.measurableSet)
    (hint.mono_set S.hW_sub) (hint.mono_set Set.sdiff_subset), mul_add]

private lemma NormalBallSetup.tendsto_outer_div_zero
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {ε : ℝ} {p : M} {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)}
    (S : NormalBallSetup (I := I) ι ε p b) {g : M → ℝ} (hg : Continuous g) :
    Tendsto (fun t ↦
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in {z : M | ‖ι p - ι z‖ < ε} \ (riemannianExp I M p '' Metric.ball 0 S.r),
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y
            ∂(TauCeti.riemannianVolume I M)) / t)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_outer_gaussian_integral_zero hι S.hδ p S.houter_dist hg

/-- Kernel and volume-density replacement bound on the rescaled normal ball for integrands
bounded by `M_g * ‖u‖ ^ k`. -/
private lemma abs_rescaled_normalBall_sub_stdGaussian_le
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {ε : ℝ} {p : M} (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    (T : NormalBallSetup (I := I) ι ε p b)
    {g : M → ℝ} (hg : Continuous g) {k : ℕ} {M_g : ℝ} (hMg0 : 0 ≤ M_g)
    (hg_bound : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) T.r,
      |g (riemannianExp I M p (b.repr.symm u))| ≤ M_g * ‖u‖ ^ k)
    {t : ℝ} (ht0 : 0 < t) :
    |(4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) -
    (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (T.r / Real.sqrt t),
        TauCeti.stdGaussian (Module.finrank ℝ E) w *
          g (riemannianExp I M p (b.repr.symm (Real.sqrt t • w)))| ≤
      ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (T.C_J * M_g *
          (∫ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
            (1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian (Module.finrank ℝ E) w) +
         (T.C_d * (1 + T.C_J) * M_g / 4) *
          (∫ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
            (1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8)))) *
      (t * (Real.sqrt t) ^ k) := by
  let d := Module.finrank ℝ E
  let γ₀ : EuclideanSpace ℝ (Fin d) → M := riemannianExp I M p ∘ b.repr.symm
  let J : EuclideanSpace ℝ (Fin d) → ℝ :=
    TauCeti.riemannianJacobian (I := I) (EuclideanSpace.basisFun (Fin d) ℝ).toBasis γ₀
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hmaps_s := mapsTo_smul_sqrt_ball d (r := T.r) ht0
  have hCJ0 : 0 ≤ T.C_J := T.hCJ0
  have hCd0 : 0 ≤ T.C_d := T.hCd0
  have h1CJ : 0 ≤ 1 + T.C_J := by linarith
  have hCdJ : 0 ≤ T.C_d * (1 + T.C_J) * M_g / 4 := by positivity
  let G₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) *
      J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w))
  let G₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))
  have hg_scaled (w : EuclideanSpace ℝ (Fin d))
      (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) :
      |g (γ₀ (Real.sqrt t • w))| ≤ M_g * (Real.sqrt t) ^ k * ‖w‖ ^ k := by
    have h1 := hg_bound (Real.sqrt t • w) (hmaps_s hw)
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at h1
    exact h1.trans_eq (by ring)
  have hint_G₁ : IntegrableOn G₁
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) volume := by
    refine integrableOn_rescaled_ball_of_continuousOn ht0 p hι T.hγ_cont T.hJ_cont hg (k := k)
      (C_dom := (1 + T.C_J) * M_g * (Real.sqrt t) ^ k) fun w hw ↦ ?_
    have hu := hmaps_s hw
    have hexp_le := exp_neg_div_le_exp_neg_div_eight ht0 w (T.hdist_est _ hu).2
    have hgw : |g (γ₀ (Real.sqrt t • w))| ≤ M_g * (Real.sqrt t) ^ k * (1 + ‖w‖) ^ k :=
      (hg_scaled w hw).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) (by positivity))
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul hexp_le (T.hJ_bdd _ hu) (abs_nonneg _) (by positivity))
      hgw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_G₀ : IntegrableOn G₀
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) volume := by
    have hcont_sc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) := by fun_prop
    refine integrableOn_ball_of_le_stdGaussian (k := k) (C := M_g * (Real.sqrt t) ^ k)
      (((continuous_stdGaussian d).continuousOn.mul
        (hg.comp_continuousOn (T.hγ_cont.comp hcont_sc.continuousOn hmaps_s))).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) fun w hw ↦ ?_
    simp only [G₀, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.stdGaussian_pos d w)]
    have hgw : |g (γ₀ (Real.sqrt t • w))| ≤ M_g * (Real.sqrt t) ^ k * (1 + ‖w‖) ^ k :=
      (hg_scaled w hw).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) (by positivity))
    exact (mul_le_mul_of_nonneg_left hgw (TauCeti.stdGaussian_pos d w).le).trans_eq (by ring)
  let Dom : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (t * (Real.sqrt t) ^ k) *
      (T.C_J * M_g * ((1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w) +
       (T.C_d * (1 + T.C_J) * M_g / 4) * ((1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8)))
  have hint_Dom : Integrable Dom :=
    (((TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d (k + 2)).const_mul (T.C_J * M_g)).add
      ((integrable_one_add_norm_pow_mul_exp_neg_sq_div_eight d (k + 4)).const_mul
        (T.C_d * (1 + T.C_J) * M_g / 4))).const_mul (t * (Real.sqrt t) ^ k)
  have hDom_nn : ∀ w, 0 ≤ Dom w := fun w ↦
    mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (mul_nonneg hCJ0 hMg0)
        (mul_nonneg (by positivity) (TauCeti.stdGaussian_pos d w).le))
      (mul_nonneg hCdJ (mul_nonneg (by positivity) (Real.exp_pos _).le)))
  have hpt : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
      ‖G₁ w - G₀ w‖ ≤ Dom w := by
    intro w hw; have hu := hmaps_s hw
    have hstd_nn : 0 ≤ TauCeti.stdGaussian d w := (TauCeti.stdGaussian_pos d w).le
    have hexp_nn : 0 ≤ Real.exp (-‖w‖ ^ 2 / 8) := (Real.exp_pos _).le
    obtain ⟨hd_err, hd_low⟩ := T.hdist_est (Real.sqrt t • w) hu
    have hexp_est := abs_exp_dist_sq_sub_stdGaussian_le ht0 w hd_low hd_err
    have hJw := T.hJ_est (Real.sqrt t • w) hu
    rw [show ‖Real.sqrt t • w‖ ^ 2 = t * ‖w‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, Real.sq_sqrt ht0.le]] at hJw
    have hgw := hg_scaled w hw
    have hwk4 : ‖w‖ ^ 4 * ‖w‖ ^ k ≤ (1 + ‖w‖) ^ (k + 4) := by
      rw [← pow_add, add_comm 4 k]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k + 4)
    have hwk2 : ‖w‖ ^ 2 * ‖w‖ ^ k ≤ (1 + ‖w‖) ^ (k + 2) := by
      rw [← pow_add, add_comm 2 k]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k + 2)
    have h1_rhs : 0 ≤ Real.exp (-‖w‖ ^ 2 / 8) * (T.C_d * t * ‖w‖ ^ 4 / 4) :=
      mul_nonneg hexp_nn (by positivity)
    have ha1 := mul_le_mul (mul_le_mul hexp_est (T.hJ_bdd _ hu) (abs_nonneg _) h1_rhs)
      hgw (abs_nonneg _) (mul_nonneg h1_rhs h1CJ)
    have ha1' : |Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) -
          TauCeti.stdGaussian d w| * |J (Real.sqrt t • w)| * |g (γ₀ (Real.sqrt t • w))| ≤
        (t * (Real.sqrt t) ^ k) *
          ((T.C_d * (1 + T.C_J) * M_g / 4) * ((‖w‖ ^ 4 * ‖w‖ ^ k) * Real.exp (-‖w‖ ^ 2 / 8))) :=
      ha1.trans_eq (by ring)
    have ha : |Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) -
          TauCeti.stdGaussian d w| * |J (Real.sqrt t • w)| * |g (γ₀ (Real.sqrt t • w))| ≤
        (t * (Real.sqrt t) ^ k) *
          ((T.C_d * (1 + T.C_J) * M_g / 4) * ((1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8))) :=
      ha1'.trans (by gcongr)
    have hb1 := mul_le_mul (mul_le_mul_of_nonneg_left hJw hstd_nn)
      hgw (abs_nonneg _) (mul_nonneg hstd_nn (by positivity))
    have hb1' : TauCeti.stdGaussian d w * |J (Real.sqrt t • w) - 1| * |g (γ₀ (Real.sqrt t • w))| ≤
        (t * (Real.sqrt t) ^ k) *
          (T.C_J * M_g * ((‖w‖ ^ 2 * ‖w‖ ^ k) * TauCeti.stdGaussian d w)) :=
      hb1.trans_eq (by ring)
    have hb : TauCeti.stdGaussian d w * |J (Real.sqrt t • w) - 1| * |g (γ₀ (Real.sqrt t • w))| ≤
        (t * (Real.sqrt t) ^ k) *
          (T.C_J * M_g * ((1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w)) :=
      hb1'.trans (by gcongr)
    calc ‖G₁ w - G₀ w‖ =
          |(Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) -
              TauCeti.stdGaussian d w) * J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w)) +
            TauCeti.stdGaussian d w * (J (Real.sqrt t • w) - 1) * g (γ₀ (Real.sqrt t • w))| := by
          rw [Real.norm_eq_abs]; congr 1; simp only [G₁, G₀]; ring
      _ ≤ |(Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) -
              TauCeti.stdGaussian d w) * J (Real.sqrt t • w) * g (γ₀ (Real.sqrt t • w))| +
            |TauCeti.stdGaussian d w * (J (Real.sqrt t • w) - 1) * g (γ₀ (Real.sqrt t • w))| :=
          abs_add_le _ _
      _ = |Real.exp (-‖ι p - ι (γ₀ (Real.sqrt t • w))‖ ^ 2 / (4 * t)) -
              TauCeti.stdGaussian d w| * |J (Real.sqrt t • w)| * |g (γ₀ (Real.sqrt t • w))| +
            TauCeti.stdGaussian d w * |J (Real.sqrt t • w) - 1| * |g (γ₀ (Real.sqrt t • w))| := by
          simp only [abs_mul, abs_of_pos (TauCeti.stdGaussian_pos d w)]
      _ ≤ (t * (Real.sqrt t) ^ k) *
            ((T.C_d * (1 + T.C_J) * M_g / 4) * ((1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8))) +
          (t * (Real.sqrt t) ^ k) *
            (T.C_J * M_g * ((1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w)) := add_le_add ha hb
      _ = Dom w := by dsimp only [Dom]; ring
  have hdiff : ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M)) -
    ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) =
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), (G₁ w - G₀ w) := by
    rw [setIntegral_normalBall_rescaled_eq p b T.hU hι hg ht0]
    have hsub : ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        (G₁ w - G₀ w) =
        (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), G₁ w) -
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), G₀ w :=
      integral_sub hint_G₁ hint_G₀
    rw [hsub, mul_sub]
    dsimp only [G₁, G₀, d, γ₀, J]
    rfl
  change |(4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) -
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))| ≤ _
  rw [hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hint_le := abs_setIntegral_ball_le_integral_of_norm_le (T.r / Real.sqrt t)
    (hint_G₁.sub hint_G₀) hint_Dom hDom_nn hpt
  have hDom_int : ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ w, Dom w) =
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (T.C_J * M_g *
          (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w) +
         (T.C_d * (1 + T.C_J) * M_g / 4) *
          (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8)))) *
      (t * (Real.sqrt t) ^ k) := by
    have hi1 := TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d (k + 2)
    have hi2 := integrable_one_add_norm_pow_mul_exp_neg_sq_div_eight d (k + 4)
    have hDom_split : (∫ w, Dom w) =
        ((t * (Real.sqrt t) ^ k) * (T.C_J * M_g)) *
          (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w) +
        ((t * (Real.sqrt t) ^ k) * (T.C_d * (1 + T.C_J) * M_g / 4)) *
          (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8)) := by
      have hfn : Dom = fun w ↦
          ((t * (Real.sqrt t) ^ k) * (T.C_J * M_g)) *
            ((1 + ‖w‖) ^ (k + 2) * TauCeti.stdGaussian d w) +
          ((t * (Real.sqrt t) ^ k) * (T.C_d * (1 + T.C_J) * M_g / 4)) *
            ((1 + ‖w‖) ^ (k + 4) * Real.exp (-‖w‖ ^ 2 / 8)) := by
        funext w; dsimp only [Dom]; ring
      rw [hfn, integral_add (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hDom_split]; dsimp only [d]; ring
  exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (by positivity) _)).trans_eq hDom_int

/-- Inner normal-ball quadratic approximation for the first-order Laplacian asymptotics. -/
private lemma tendsto_inner_laplacian_approx [I.Boundaryless] [T2Space M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {ε : ℝ} {p : M} (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    (T : NormalBallSetup (I := I) ι ε p b)
    {φ : M → ℝ} (hφ : Continuous φ)
    {C_ψ : ℝ} (hCψ0 : 0 ≤ C_ψ)
    (hball_ψ : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) T.r,
      ‖(φ ∘ riemannianExp I M p ∘ b.repr.symm) u -
        (φ ∘ riemannianExp I M p ∘ b.repr.symm) 0 -
        fderiv ℝ (φ ∘ riemannianExp I M p ∘ b.repr.symm) 0 u -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (φ ∘ riemannianExp I M p ∘ b.repr.symm)) 0 u u‖ ≤
        C_ψ * ‖u‖ ^ 3) :
    Tendsto (fun t ↦
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * (φ p - φ y)
            ∂(TauCeti.riemannianVolume I M)) / t -
      (-(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (T.r / Real.sqrt t),
          fderiv ℝ (fderiv ℝ (φ ∘ riemannianExp I M p ∘ b.repr.symm)) 0 w w *
            TauCeti.stdGaussian (Module.finrank ℝ E) w)))
      (𝓝[>] 0) (nhds 0) := by
  let d := Module.finrank ℝ E
  let γ₀ : EuclideanSpace ℝ (Fin d) → M := riemannianExp I M p ∘ b.repr.symm
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ γ₀
  let L_ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ ψ 0
  let B_ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ ψ) 0
  let g : M → ℝ := fun y ↦ φ p - φ y
  let M₁ : ℝ := ‖L_ψ‖ + (1 / 2 : ℝ) * ‖B_ψ‖ + C_ψ
  have hψ_rem (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ Metric.ball 0 T.r) :
      |g (γ₀ u) - (-L_ψ u - (1 / 2 : ℝ) * B_ψ u u)| ≤ C_ψ * ‖u‖ ^ 3 := by
    have h1 := hball_ψ u hu
    rw [Real.norm_eq_abs, show (φ ∘ riemannianExp I M p ∘ b.repr.symm) 0 = φ p by
      simp only [Function.comp_apply, map_zero]; rw [riemannianExp_zero]] at h1
    rwa [show g (γ₀ u) - (-L_ψ u - (1 / 2 : ℝ) * B_ψ u u) =
        -(ψ u - φ p - L_ψ u - (2⁻¹ : ℝ) * B_ψ u u) by
      simp only [g, ψ, L_ψ, B_ψ, Function.comp_apply]; ring, abs_neg]
  have hψ_lip (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ Metric.ball 0 T.r) :
      |g (γ₀ u)| ≤ M₁ * ‖u‖ ^ 1 := by
    have hu_one : ‖u‖ ≤ 1 := by
      have hlt : ‖u‖ < 1 := by
        simpa [dist_zero_right] using Metric.mem_ball.mp ((Metric.ball_subset_ball T.hr_one) hu)
      exact hlt.le
    have hB : |(1 / 2 : ℝ) * B_ψ u u| ≤ (1 / 2 : ℝ) * ‖B_ψ‖ * ‖u‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
      have h2 := B_ψ.le_opNorm₂ u u
      have hsq : ‖u‖ * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_right (norm_nonneg _) hu_one
      nlinarith [norm_nonneg B_ψ, norm_nonneg u]
    have hcub : ‖u‖ ^ 3 ≤ ‖u‖ := by
      calc ‖u‖ ^ 3 = ‖u‖ * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ * 1 := by gcongr; nlinarith [norm_nonneg u]
        _ = ‖u‖ := mul_one _
    have h1 := abs_sub_abs_le_abs_sub (g (γ₀ u)) (-L_ψ u - (1 / 2 : ℝ) * B_ψ u u)
    have h2 : |-L_ψ u - (1 / 2 : ℝ) * B_ψ u u| ≤ |L_ψ u| + |(1 / 2 : ℝ) * B_ψ u u| := by
      simpa [sub_eq_add_neg] using abs_add_le (-L_ψ u) (-((1 / 2 : ℝ) * B_ψ u u))
    calc |g (γ₀ u)| ≤ |g (γ₀ u) - (-L_ψ u - (1 / 2 : ℝ) * B_ψ u u)| +
          |-L_ψ u - (1 / 2 : ℝ) * B_ψ u u| := by linarith [h1]
      _ ≤ C_ψ * ‖u‖ ^ 3 + (‖L_ψ‖ * ‖u‖ + (1 / 2 : ℝ) * ‖B_ψ‖ * ‖u‖) :=
          add_le_add (hψ_rem u hu) (h2.trans (add_le_add (L_ψ.le_opNorm u) hB))
      _ ≤ C_ψ * ‖u‖ + (‖L_ψ‖ * ‖u‖ + (1 / 2 : ℝ) * ‖B_ψ‖ * ‖u‖) := by gcongr
      _ = M₁ * ‖u‖ ^ 1 := by simp only [M₁, pow_one]; ring
  let K_ker : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    (T.C_J * M₁ * (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 3 * TauCeti.stdGaussian d w) +
     (T.C_d * (1 + T.C_J) * M₁ / 4) *
       (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 5 * Real.exp (-‖w‖ ^ 2 / 8)))
  let K_tay : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    (C_ψ * ∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 3 * TauCeti.stdGaussian d w)
  have hsqrt_lim : Tendsto (fun t : ℝ ↦ (K_ker + K_tay) * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
      simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    simpa using (tendsto_const_nhds (x := K_ker + K_tay)).mul (h0.mono_left nhdsWithin_le_nhds)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt_lim)
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hmaps_s := mapsTo_smul_sqrt_ball d (r := T.r) ht0
  have hker := abs_rescaled_normalBall_sub_stdGaussian_le hι b T (continuous_const.sub hφ)
    (k := 1) (M_g := M₁) (by positivity) hψ_lip ht0
  rw [pow_one] at hker
  have hker_div : |((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M)) / t -
    ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t)| ≤ K_ker * Real.sqrt t := by
    have hdiv_eq : ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M)) / t -
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t) =
      ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M) -
      (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t := by
      rw [integral_div, ← mul_div_assoc, div_sub_div_same]
    rw [hdiv_eq, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    exact hker.trans_eq (by dsimp only [K_ker]; ring)
  let R_tay : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (TauCeti.stdGaussian d w *
      (g (γ₀ (Real.sqrt t • w)) -
        (-L_ψ (Real.sqrt t • w) - (1 / 2 : ℝ) * B_ψ (Real.sqrt t • w) (Real.sqrt t • w)))) / t
  have hR_bound : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
      ‖R_tay w‖ ≤ (Real.sqrt t * C_ψ) * ((1 + ‖w‖) ^ 3 * TauCeti.stdGaussian d w) := by
    intro w hw
    simp only [R_tay, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0,
      abs_of_pos (TauCeti.stdGaussian_pos d w)]
    have hψw := hψ_rem (Real.sqrt t • w) (hmaps_s hw)
    rw [show ‖Real.sqrt t • w‖ ^ 3 = t * Real.sqrt t * ‖w‖ ^ 3 by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, show (3 : ℕ) = 2 + 1 by rfl,
        pow_add, pow_one, Real.sq_sqrt ht0.le]] at hψw
    have hw3 : ‖w‖ ^ 3 ≤ (1 + ‖w‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3
    have hstd_nn : 0 ≤ TauCeti.stdGaussian d w := (TauCeti.stdGaussian_pos d w).le
    calc TauCeti.stdGaussian d w *
          |g (γ₀ (Real.sqrt t • w)) -
            (-L_ψ (Real.sqrt t • w) - (1 / 2 : ℝ) * B_ψ (Real.sqrt t • w) (Real.sqrt t • w))| / t
        ≤ TauCeti.stdGaussian d w * (C_ψ * (t * Real.sqrt t * ‖w‖ ^ 3)) / t := by gcongr
      _ = Real.sqrt t * C_ψ * (‖w‖ ^ 3 * TauCeti.stdGaussian d w) := by field_simp [ht0.ne']
      _ ≤ Real.sqrt t * C_ψ * ((1 + ‖w‖) ^ 3 * TauCeti.stdGaussian d w) := by gcongr
  have hcont_sc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) := by fun_prop
  have hR_cont : ContinuousOn R_tay
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) :=
    ((continuous_stdGaussian d).continuousOn.mul
      (((continuous_const.sub hφ).comp_continuousOn
          (T.hγ_cont.comp hcont_sc.continuousOn hmaps_s)).sub
        (((L_ψ.continuous.comp hcont_sc).neg.sub
          (continuous_const.mul
            (B_ψ.continuous₂.comp₂ hcont_sc hcont_sc))).continuousOn))).div_const t
  have hint_R : IntegrableOn R_tay
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) volume :=
    integrableOn_ball_of_le_stdGaussian (k := 3) (C := Real.sqrt t * C_ψ)
      (hR_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet) hR_bound
  have htay_le : |(4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), R_tay w| ≤
      K_tay * Real.sqrt t := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have h1 := abs_setIntegral_ball_le_integral_of_norm_le (T.r / Real.sqrt t) hint_R
      ((TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d 3).const_mul (Real.sqrt t * C_ψ))
      (fun w ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (TauCeti.stdGaussian_pos d w).le))
      hR_bound
    rw [integral_const_mul] at h1
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)).trans_eq
      (by dsimp only [K_tay]; ring)
  have htay_eq : ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t) -
    (-(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        B_ψ w w * TauCeti.stdGaussian d w)) =
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), R_tay w := by
    have hquad_eq : -(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          B_ψ w w * TauCeti.stdGaussian d w) =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
            (-(1 / 2 : ℝ)) * (B_ψ w w * TauCeti.stdGaussian d w) := by
      rw [integral_const_mul]; ring
    rw [hquad_eq, ← mul_sub]; congr 1; rw [sub_eq_iff_eq_add]
    have hdiff_pt : ∀ w, (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t =
        (R_tay w + (-(1 / 2 : ℝ)) * (B_ψ w w * TauCeti.stdGaussian d w)) +
          (-(Real.sqrt t / t)) * (L_ψ w * TauCeti.stdGaussian d w) := fun w ↦ by
      have hsq : Real.sqrt t * (Real.sqrt t * B_ψ w w) = t * B_ψ w w := by
        rw [← mul_assoc, Real.mul_self_sqrt ht0.le]
      simp only [R_tay, map_smul, smul_apply, smul_eq_mul]
      field_simp [ht0.ne']
      rw [← hsq]
      ring
    have hint_quad_s : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          (-(1 / 2 : ℝ)) * (B_ψ w w * TauCeti.stdGaussian d w))
        (Metric.ball 0 (T.r / Real.sqrt t)) volume :=
      integrableOn_ball_of_le_stdGaussian (k := 2) (C := (1 / 2 : ℝ) * ‖B_ψ‖)
        (continuous_const.mul ((B_ψ.continuous₂.comp₂ continuous_id continuous_id).mul
          (continuous_stdGaussian d))).aestronglyMeasurable
        fun w _ ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (TauCeti.stdGaussian_pos d w)]
          have hB : |B_ψ w w| ≤ ‖B_ψ‖ * (1 + ‖w‖) ^ 2 := by
            rw [← Real.norm_eq_abs]
            exact (B_ψ.le_opNorm₂ w w).trans (by
              have hsq : ‖w‖ * ‖w‖ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
              nlinarith [norm_nonneg B_ψ])
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB
            (TauCeti.stdGaussian_pos d w).le) (by positivity)).trans_eq (by ring)
    have hint_lin_s : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          (-(Real.sqrt t / t)) * (L_ψ w * TauCeti.stdGaussian d w))
        (Metric.ball 0 (T.r / Real.sqrt t)) volume :=
      integrableOn_ball_of_le_stdGaussian (k := 1) (C := (Real.sqrt t / t) * ‖L_ψ‖)
        (continuous_const.mul (L_ψ.continuous.mul (continuous_stdGaussian d))).aestronglyMeasurable
        fun w _ ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos hs_pos ht0),
            abs_of_pos (TauCeti.stdGaussian_pos d w), pow_one]
          have hL : |L_ψ w| ≤ ‖L_ψ‖ * (1 + ‖w‖) := by
            rw [← Real.norm_eq_abs]
            exact (L_ψ.le_opNorm w).trans
              (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L_ψ))
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL
            (TauCeti.stdGaussian_pos d w).le) (by positivity)).trans_eq (by ring)
    have hlin0 : (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        (-(Real.sqrt t / t)) * (L_ψ w * TauCeti.stdGaussian d w)) = 0 := by
      rw [integral_const_mul, integral_ball_clm_mul_stdGaussian_eq_zero, mul_zero]
    have hint_Rq : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          R_tay w + (-(1 / 2 : ℝ)) * (B_ψ w w * TauCeti.stdGaussian d w))
        (Metric.ball 0 (T.r / Real.sqrt t)) volume := hint_R.add hint_quad_s
    rw [← integral_add hint_R hint_quad_s,
      ← add_zero (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        (R_tay w + (-(1 / 2 : ℝ)) * (B_ψ w w * TauCeti.stdGaussian d w))),
      ← hlin0, ← integral_add hint_Rq hint_lin_s]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ hdiff_pt w
  rw [Real.norm_eq_abs]
  let X₁ := ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
      Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * g y ∂(TauCeti.riemannianVolume I M)) / t
  let X₂ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
      (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t
  let X₃ := -(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
      B_ψ w w * TauCeti.stdGaussian d w)
  have htri := abs_add_le (X₁ - X₂) (X₂ - X₃)
  rw [sub_add_sub_cancel] at htri
  change |X₁ - X₃| ≤ (K_ker + K_tay) * Real.sqrt t
  have h1 : |X₁ - X₂| ≤ K_ker * Real.sqrt t := hker_div
  have h2 : |X₂ - X₃| ≤ K_tay * Real.sqrt t := by
    change |((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          (TauCeti.stdGaussian d w * g (γ₀ (Real.sqrt t • w))) / t) -
      (-(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          B_ψ w w * TauCeti.stdGaussian d w))| ≤ _
    rw [htay_eq]
    exact htay_le
  linarith

/-- **Belkin–Niyogi first-order heat-kernel Laplacian asymptotics (Theorem 3.1).**
For a compact boundaryless smooth Riemannian submanifold `ι : M → EuclideanSpace ℝ (Fin m)` and a
smooth function `φ : M → ℝ`, the normalized localized Gaussian difference quotient converges to
`-laplaceBeltrami I φ p` as `t → 0⁺`. -/
theorem tendsto_sub_gaussianSubmanifoldIntegral_div_self [I.Boundaryless] [T2Space M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι) (hinj : Function.Injective ι)
    {ε : ℝ} (hε : 0 < ε) (p : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    Tendsto (fun t ↦
      (φ p * gaussianSubmanifoldIntegral I ι t ε p (fun _ ↦ 1) -
        gaussianSubmanifoldIntegral I ι t ε p φ) / t)
      (𝓝[>] 0) (nhds (-laplaceBeltrami I φ p)) := by
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ (TangentSpace I p) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr rfl)
  let e := b.repr.symm
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ riemannianExp I M p ∘ e
  have hψ_cd : ContDiffAt ℝ 3 ψ 0 := by
    have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) (e 0) := by
      simpa using contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)
    have hφ0 : ContMDiffAt I 𝓘(ℝ) ∞ φ (riemannianExp I M p (e 0)) := by
      simpa [riemannianExp_zero] using hφ.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp
      (hφ0.comp 0 (hexp.comp 0 e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt))).of_le
      (by simp)
  obtain ⟨C_ψ, hCψ0, hb_ψ⟩ := Asymptotics.isBigO_iff'.mp hψ_cd.isBigO_sub_taylor_two
  simp only [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hb_ψ
  obtain ⟨r₄, hr₄, hball_ψ⟩ := Metric.eventually_nhds_iff_ball.mp hb_ψ
  obtain ⟨T, hT_r₄⟩ := exists_normalBallSetup hι hinj hε hr₄ p b
  let B_ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ ψ) 0
  have hι_cont : Continuous ι := hι.contMDiff.continuous
  have hg_cont : Continuous (fun y ↦ φ p - φ y) := continuous_const.sub hφ.continuous
  have hinner_diff := tendsto_inner_laplacian_approx hι_cont b T hφ.continuous hCψ0.le
    fun u hu ↦ hball_ψ u ((Metric.ball_subset_ball hT_r₄) hu)
  have htrace : Tendsto (fun t ↦
      -(1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          B_ψ w w * TauCeti.stdGaussian d w))
      (𝓝[>] 0) (nhds (-laplaceBeltrami I φ p)) := by
    have hlim := (tendsto_setIntegral_ball_div_sqrt_bilin d B_ψ T.hr).const_mul (-(1 / 2 : ℝ))
    have hsum : -(1 / 2 : ℝ) * (2 * ∑ i : Fin d,
        B_ψ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        -laplaceBeltrami I φ p := by
      have hterm (i : Fin d) : B_ψ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          hessian I φ p (b i) (b i) := by
        have he_i : e (EuclideanSpace.single i 1) = b i := by simp [e]
        simpa [B_ψ, ψ, e, he_i] using
          fderiv_fderiv_comp_exp_eq_hessian p b (hφ.contMDiffAt.of_le (by simp))
            (EuclideanSpace.single i 1)
      simp_rw [hterm]; rw [← laplaceBeltrami_eq_sum_hessian I φ p b]; ring
    rwa [hsum] at hlim
  have htot := (hinner_diff.add htrace).add (T.tendsto_outer_div_zero hι_cont hg_cont)
  rw [zero_add, add_zero] at htot
  refine htot.congr fun t ↦ ?_
  rw [sub_add_cancel, gaussianSubmanifoldIntegral_sub_apply_eq hι_cont t ε p hφ.continuous,
    T.split_integral hι_cont t hg_cont, add_div]

/-- Inner normal-ball zeroth-order Gaussian approximation. -/
private lemma eventually_inner_normalization_approx
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : Continuous ι)
    {ε η : ℝ} (hη : 0 < η) {p : M}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    (T : NormalBallSetup (I := I) ι ε p b)
    {φ : M → ℝ} (hφ : Continuous φ)
    (hball_φ : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) T.r,
      dist (φ (riemannianExp I M p (b.repr.symm u))) (φ p) < η / 3) :
    ∃ K₀ ≥ 0, ∀ᶠ t in 𝓝[>] 0,
      |(4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
          Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y
            ∂(TauCeti.riemannianVolume I M) -
      φ p * ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (T.r / Real.sqrt t),
          TauCeti.stdGaussian (Module.finrank ℝ E) w)| ≤ K₀ * t + η / 3 := by
  let d := Module.finrank ℝ E
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_sup_norm_on_compact hφ
  let K₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    (T.C_J * Mφ * (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 2 * TauCeti.stdGaussian d w) +
     (T.C_d * (1 + T.C_J) * Mφ / 4) *
       (∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 4 * Real.exp (-‖w‖ ^ 2 / 8)))
  have hK₀0 : 0 ≤ K₀ := by
    have h1 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 2 * TauCeti.stdGaussian d w :=
      integral_nonneg fun w ↦ mul_nonneg (by positivity) (TauCeti.stdGaussian_pos d w).le
    have h2 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), (1 + ‖w‖) ^ 4 * Real.exp (-‖w‖ ^ 2 / 8) :=
      integral_nonneg fun w ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
    have h3 : 0 ≤ T.C_d * (1 + T.C_J) * Mφ / 4 :=
      div_nonneg (mul_nonneg (mul_nonneg T.hCd0 (by linarith [T.hCJ0])) hMφ0) (by norm_num)
    exact mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) _)
      (add_nonneg (mul_nonneg (mul_nonneg T.hCJ0 hMφ0) h1) (mul_nonneg h3 h2))
  refine ⟨K₀, hK₀0, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hmaps_s := mapsTo_smul_sqrt_ball d (r := T.r) ht0
  have hcont_sc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) := by fun_prop
  have hker := abs_rescaled_normalBall_sub_stdGaussian_le hι b T hφ (k := 0) (M_g := Mφ) hMφ0
    (fun u _ ↦ by simpa using hMφ _) ht0
  simp only [pow_zero, mul_one] at hker
  let G₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    TauCeti.stdGaussian d w * φ (riemannianExp I M p (b.repr.symm (Real.sqrt t • w)))
  let G_p : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ φ p * TauCeti.stdGaussian d w
  have hint_G₀ : IntegrableOn G₀
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) volume :=
    integrableOn_ball_of_le_stdGaussian (k := 0) (C := Mφ)
      (((continuous_stdGaussian d).continuousOn.mul
        (hφ.comp_continuousOn (T.hγ_cont.comp hcont_sc.continuousOn hmaps_s))).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) fun w _ ↦ by
          simp only [G₀, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.stdGaussian_pos d w),
            pow_zero, one_mul]
          exact (mul_le_mul_of_nonneg_left
            (hMφ _) (TauCeti.stdGaussian_pos d w).le).trans_eq (by ring)
  have hint_Gp : IntegrableOn G_p
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t)) volume :=
    ((TauCeti.integrable_stdGaussian d).const_mul (φ p)).integrableOn
  have hGp_eq : φ p * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
        TauCeti.stdGaussian d w) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), G_p w := by
    simp only [G_p, integral_const_mul]; ring
  have hb2 : (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      |∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), (G₀ w - G_p w)| ≤
      η / 3 := by
    have h1 := abs_setIntegral_ball_le_integral_of_norm_le (T.r / Real.sqrt t)
      (hint_G₀.sub hint_Gp) ((TauCeti.integrable_stdGaussian d).const_mul (η / 3))
      (fun w ↦ mul_nonneg (by positivity) (TauCeti.stdGaussian_pos d w).le) fun w hw ↦ by
        have hb := hball_φ _ (hmaps_s hw); rw [Real.dist_eq] at hb
        rw [Real.norm_eq_abs, show (G₀ - G_p) w =
            TauCeti.stdGaussian d w *
              (φ (riemannianExp I M p (b.repr.symm (Real.sqrt t • w))) - φ p) by
          simp [G₀, G_p]; ring,
          abs_mul, abs_of_pos (TauCeti.stdGaussian_pos d w), mul_comm]
        exact mul_le_mul_of_nonneg_right hb.le (TauCeti.stdGaussian_pos d w).le
    rw [integral_const_mul] at h1
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          |∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), (G₀ w - G_p w)|
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((η / 3) * ∫ w, TauCeti.stdGaussian d w) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
      _ = (η / 3) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ w, TauCeti.stdGaussian d w) := by ring
      _ = η / 3 := by rw [integral_stdGaussian_norm d, mul_one]
  let Y₁ := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
      Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M)
  let Y₂ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), G₀ w
  let Y₃ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), G_p w
  have htri := abs_add_le (Y₁ - Y₂) (Y₂ - Y₃)
  rw [sub_add_sub_cancel] at htri
  have hY23 : |Y₂ - Y₃| ≤ η / 3 := by
    have hsub : Y₂ - Y₃ = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), (G₀ w - G_p w) := by
      dsimp only [Y₂, Y₃]; rw [← mul_sub, ← integral_sub hint_G₀ hint_Gp]
    rw [hsub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    exact hb2
  have hY12 : |Y₁ - Y₂| ≤ K₀ * t := by
    dsimp only [Y₁, Y₂, K₀, d]
    simp only [zero_add] at hker
    exact hker
  have hgoal : Y₁ - Y₃ = (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ y in riemannianExp I M p '' Metric.ball 0 T.r,
        Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M) -
      φ p * ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (T.r / Real.sqrt t),
          TauCeti.stdGaussian (Module.finrank ℝ E) w) := by
    dsimp only [Y₁, Y₃, d]; rw [hGp_eq]
  rw [← hgoal]; linarith

/-- **Belkin–Niyogi zeroth-order volume density normalization (Proposition 3.2).**
For a compact boundaryless smooth Riemannian submanifold `ι : M → EuclideanSpace ℝ (Fin m)` and a
continuous function `φ : M → ℝ`, `gaussianSubmanifoldIntegral I ι t ε p φ → φ p` as `t → 0⁺`. -/
theorem tendsto_gaussianSubmanifoldIntegral_zero [I.Boundaryless] [T2Space M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι) (hinj : Function.Injective ι)
    {ε : ℝ} (hε : 0 < ε) (p : M) {φ : M → ℝ} (hφ : Continuous φ) :
    Tendsto (fun t ↦ gaussianSubmanifoldIntegral I ι t ε p φ) (𝓝[>] 0) (nhds (φ p)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ (TangentSpace I p) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr rfl)
  have he_cont : ContinuousAt b.repr.symm 0 := b.repr.symm.continuous.continuousAt
  have hexp_cont : ContinuousAt (riemannianExp I M p) (b.repr.symm 0) := by
    rw [map_zero]
    exact (continuousOn_riemannianExp (I := I) p).continuousAt
      ((isOpen_expDomain (I := I) p).mem_nhds (zero_mem_expDomain p))
  have hφγ_cont : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (riemannianExp I M p (b.repr.symm u))) 0 :=
    hφ.continuousAt.comp (hexp_cont.comp he_cont)
  have hφγ_tend := hφγ_cont.tendsto
  rw [Metric.tendsto_nhds] at hφγ_tend
  obtain ⟨r₄, hr₄, hball_φ⟩ := Metric.eventually_nhds_iff_ball.mp
    (hφγ_tend (η / 3) (by positivity))
  obtain ⟨T, hT_r₄⟩ := exists_normalBallSetup hι hinj hε hr₄ p b
  let W : Set M := riemannianExp I M p '' Metric.ball 0 T.r
  let Bε : Set M := {z : M | ‖ι p - ι z‖ < ε}
  have hι_cont : Continuous ι := hι.contMDiff.continuous
  obtain ⟨K₀, _, hinner_approx⟩ := eventually_inner_normalization_approx hι_cont hη b T
    hφ fun u hu ↦ by
      simpa [riemannianExp_zero] using hball_φ u ((Metric.ball_subset_ball hT_r₄) hu)
  have houter0 : Tendsto (fun t ↦
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        ∫ y in Bε \ W, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y
          ∂(TauCeti.riemannianVolume I M))
      (𝓝[>] 0) (nhds 0) := by
    have h1 := (T.tendsto_outer_div_zero hι_cont hφ).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ))))
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    dsimp only [Bε, W, d, id_eq]; rw [div_mul_cancel₀ _ ht0.ne']
  have hlim_norm := (tendsto_setIntegral_ball_div_sqrt_stdGaussian d T.hr).const_mul (φ p)
  rw [mul_one] at hlim_norm
  have houter_lt : ∀ᶠ t in 𝓝[>] 0,
      |(4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        ∫ y in Bε \ W, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y
          ∂(TauCeti.riemannianVolume I M)| < η / 3 := by
    refine (Metric.tendsto_nhds.mp houter0 (η / 3) (by positivity)).mono fun t ht ↦ ?_
    simpa [Real.dist_eq] using ht
  have hnorm_lt : ∀ᶠ t in 𝓝[>] 0,
      |φ p * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t),
          TauCeti.stdGaussian d w) - φ p| < η / 6 := by
    refine (Metric.tendsto_nhds.mp hlim_norm (η / 6) (by positivity)).mono fun t ht ↦ ?_
    simpa [Real.dist_eq] using ht
  have hK₀_lt : ∀ᶠ t in 𝓝[>] 0, K₀ * t < η / 6 := by
    have h1 : Tendsto (fun t : ℝ ↦ K₀ * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K₀)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ))))
    exact (tendsto_order.mp h1).2 (η / 6) (by positivity)
  filter_upwards [hinner_approx, houter_lt, hnorm_lt, hK₀_lt] with t ht_in ht_out ht_norm ht_K
  set I_W := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    ∫ y in W, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M)
  set I_out := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    ∫ y in Bε \ W, Real.exp (-‖ι p - ι y‖ ^ 2 / (4 * t)) * φ y ∂(TauCeti.riemannianVolume I M)
  set I_std := φ p * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (T.r / Real.sqrt t), TauCeti.stdGaussian d w)
  rw [Real.dist_eq, T.split_integral hι_cont t hφ,
    show I_W + I_out - φ p = (I_W - I_std) + (I_std - φ p) + I_out by ring]
  have htri1 := abs_add_le ((I_W - I_std) + (I_std - φ p)) I_out
  have htri2 := abs_add_le (I_W - I_std) (I_std - φ p)
  linarith

/-- Corollary of `tendsto_sub_gaussianSubmanifoldIntegral_div_self` when `φ p = 0`. -/
theorem tendsto_sub_gaussianSubmanifoldIntegral_div_self_of_apply_eq_zero
    [I.Boundaryless] [T2Space M]
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι) (hinj : Function.Injective ι)
    {ε : ℝ} (hε : 0 < ε) (p : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφp : φ p = 0) :
    Tendsto (fun t ↦ (φ p - gaussianSubmanifoldIntegral I ι t ε p φ) / t)
      (𝓝[>] 0) (nhds (-laplaceBeltrami I φ p)) := by
  simpa [hφp] using tendsto_sub_gaussianSubmanifoldIntegral_div_self hι hinj hε p hφ

private lemma isIsometricEmbedding_coe_sphere_inf :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 1) (𝓡 2) ∞
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨himm, _⟩ :=
    PaperLib.Geometry.Riemannian.isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mp
      (PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere_euclideanSpace 1)
  exact PaperLib.Geometry.Riemannian.isIsometricEmbedding_of_isIsometricImmersion_of_injective
    (himm.of_le le_top) Subtype.val_injective

/-- Concrete unit-circle instantiation of zeroth-order Gaussian normalization on
`S¹ ⊂ EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_gaussianSubmanifoldIntegral_circle_zero
    {ε : ℝ} (hε : 0 < ε) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hφ : Continuous φ) :
    let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := borel _
    have _ : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨rfl⟩
    Tendsto (fun t ↦ gaussianSubmanifoldIntegral (𝓡 1)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        t ε p φ)
      (𝓝[>] 0) (nhds (φ p)) := by
  intro _ _
  exact tendsto_gaussianSubmanifoldIntegral_zero
    isIsometricEmbedding_coe_sphere_inf Subtype.val_injective hε p hφ

/-- Concrete unit-circle instantiation of first-order heat-kernel Laplacian convergence on
`S¹ ⊂ EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_sub_gaussianSubmanifoldIntegral_circle_div_self
    {ε : ℝ} (hε : 0 < ε) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hφ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ φ) :
    let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := borel _
    have _ : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨rfl⟩
    Tendsto (fun t ↦
      (φ p * gaussianSubmanifoldIntegral (𝓡 1)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
          t ε p (fun _ ↦ 1) -
        gaussianSubmanifoldIntegral (𝓡 1)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
          t ε p φ) / t)
      (𝓝[>] 0) (nhds (-laplaceBeltrami (𝓡 1) φ p)) := by
  intro _ _
  exact tendsto_sub_gaussianSubmanifoldIntegral_div_self
    isIsometricEmbedding_coe_sphere_inf Subtype.val_injective hε p hφ

end MainTheorems

end TauCeti.Manifold

end
