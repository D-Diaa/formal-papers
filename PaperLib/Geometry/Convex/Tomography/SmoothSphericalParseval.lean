module

public import PaperLib.Geometry.Convex.Tomography.HomogeneousFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Angular Fourier Representation and General-Degree Spherical Parseval

Smooth angular Fourier representation on the unit sphere $S(E)$ in general homogeneity degree
$k \in (-\dim_{\mathbb{R}} E, 0)$ (Koldobsky, *Fourier Analysis in Convex Geometry*, Lemma 3.16),
self-adjointness of the extension operator $u \mapsto \mathrm{rep}_k(u)$ on smooth sphere
functions (spherical Parseval self-adjointness), and specialization in degree
$k = 1 - \dim_{\mathbb{R}} E$ to $\pi \mathcal{R} u$, proved under standard Lean axioms.

## Main declarations

* `Convex.angularFourierSmoothRep`: smooth cutoff ray integral representation $\mathrm{rep}_k(u)$.
* `Convex.angularFourierSmoothRep_def`: unapplied definitional unfolding.
* `Convex.continuous_angularFourierSmoothRep`: continuity of $\mathrm{rep}_k(u)$ on $S(E)$.
* `Convex.angularFourier_homogeneousTemperedDistribution_eq_smoothRep`: distributional angular
  Fourier identification $\langle \widehat{E_k u}, \varphi \rangle =
  \int_E \varphi(x)\,\|x\|^{-n - k}\,\mathrm{rep}_k(u)(\|x\|^{-1} x)\,dx$.
* `Convex.spherical_parseval_selfAdjoint_smooth`: self-adjointness
  $\int_{S(E)} \mathrm{rep}_k(u)(v)\,w(v)\,d\sigma(v) =
  \int_{S(E)} u(v)\,\mathrm{rep}_k(w)(v)\,d\sigma(v)$ for general $k \in (-n, 0)$.
* `Convex.angularFourierSmoothRep_one_sub_finrank_eq_funkTransform`: degree $1 - n$ bridge
  $\mathrm{rep}_{1 - n}(u)(v) = \pi (\mathcal{R} u)(v)$ for even $u$.
-/

public section

open MeasureTheory Metric Set Filter SchwartzMap ContinuousLinearMap FourierTransform
open scoped InnerProductSpace Topology ENNReal ContDiff Pointwise

namespace Convex

section SmoothSphericalParseval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def rayBoundSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (r : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun s ↦ s ^ α * SchwartzMap.seminorm ℝ 0 0 φ) r +
    (Ioi (1 : ℝ)).indicator (fun s ↦
      s ^ (α - ((Nat.ceil α + 2 : ℕ) : ℝ)) * SchwartzMap.seminorm ℝ (Nat.ceil α + 2) 0 φ) r

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rayBoundSmooth_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (r : ℝ) : 0 ≤ rayBoundSmooth α φ r := by
  refine add_nonneg (indicator_nonneg (fun _ hs ↦ ?_) r) (indicator_nonneg (fun _ hs ↦ ?_) r)
  · exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (apply_nonneg _ _)
  · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.out.le) _) (apply_nonneg _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integrableOn_rayBoundSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : -1 < α) (φ : 𝓢(E, F)) :
    IntegrableOn (rayBoundSmooth α φ) (Ioi (0 : ℝ)) volume := by
  have h1 := IntegrableOn.integrable_indicator
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)).mul_const
      (SchwartzMap.seminorm ℝ 0 0 φ)) measurableSet_Ioc
  have hk : α - ((Nat.ceil α + 2 : ℕ) : ℝ) < -1 := by
    have hceil : α ≤ (Nat.ceil α : ℝ) := by
      by_cases h0 : 0 ≤ α
      · exact Nat.le_ceil α
      · exact (not_le.mp h0).le.trans (Nat.cast_nonneg _)
    push_cast; linarith
  have h2 := IntegrableOn.integrable_indicator
    ((integrableOn_Ioi_rpow_of_lt hk zero_lt_one).mul_const
      (SchwartzMap.seminorm ℝ (Nat.ceil α + 2) 0 φ)) measurableSet_Ioi
  exact (h1.add h2).integrableOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_smul_ray_le_rayBoundSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (θ : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    ‖r ^ α • φ (r • θ.1)‖ ≤ rayBoundSmooth α φ r := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hbd : rayBoundSmooth α φ r = r ^ α * SchwartzMap.seminorm ℝ 0 0 φ := by
      dsimp only [rayBoundSmooth]
      rw [indicator_of_mem (⟨hr, hr1⟩ : r ∈ Ioc 0 1),
        indicator_of_notMem (not_lt.mpr hr1 : r ∉ Ioi 1), add_zero]
    exact hbd ▸ mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (Real.rpow_nonneg hr.le _)
  · set k : ℕ := Nat.ceil α + 2
    have hbd : rayBoundSmooth α φ r = r ^ (α - (k : ℝ)) * SchwartzMap.seminorm ℝ k 0 φ := by
      dsimp only [rayBoundSmooth]
      rw [indicator_of_notMem (fun h ↦ hr1.not_ge h.2 : r ∉ Ioc 0 1),
        indicator_of_mem (hr1 : r ∈ Ioi 1), zero_add]
    have hsem := φ.le_seminorm ℝ k 0 (r • θ.1)
    rw [norm_iteratedFDeriv_zero, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos hr] at hsem
    have hpow : r ^ α = r ^ (α - (k : ℝ)) * r ^ k := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_add hr, sub_add_cancel]
    rw [hbd, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsem (Real.rpow_nonneg hr.le _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_Ioi_mul_left_smooth {c : ℝ} (hc : 0 < c) :
    (fun r : ℝ ↦ c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext s; exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hc hr,
    fun hs ↦ ⟨c⁻¹ * s, mul_pos (inv_pos.mpr hc) hs, by field_simp [hc.ne']⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioi_mul_left_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ} (hc : 0 < c) (g : ℝ → G) :
    ∫ s in Ioi (0 : ℝ), g s = ∫ r in Ioi (0 : ℝ), c • g (c * r) := by
  conv_lhs => rw [← image_Ioi_mul_left_smooth hc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g]; simp only [abs_of_pos hc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_Ioi_mul_left_smooth {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), g s = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal c * g (c * r) := by
  conv_lhs => rw [← image_Ioi_mul_left_smooth hc]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ ↦ by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g]; simp only [abs_of_pos hc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioi_inv_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) : ∫ s in Ioi (0 : ℝ), g s = ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • g t⁻¹ := by
  have himg : (Inv.inv : ℝ → ℝ) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ inv_pos.mpr ht, fun hs ↦ ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩⟩
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_inv ht.out.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_inj.mp h) g]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_inv_smul_mem_sphere {x : E} (hx : ‖x‖ ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx]

private noncomputable def β₀ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma β₀_eq_zero_of_norm_le_one (r : ℝ) (hr : r ≤ 1) : β₀ r = 0 :=
  β₀.zero_of_le_dist (by
    change (1 : ℝ) ≤ dist r 2; rw [Real.dist_eq]; exact le_abs.mpr (Or.inr (by linarith)))

private lemma β₀_eq_zero_of_three_le (r : ℝ) (hr : 3 ≤ r) : β₀ r = 0 :=
  β₀.zero_of_le_dist (by
    change (1 : ℝ) ≤ dist r 2; rw [Real.dist_eq]; exact le_abs.mpr (Or.inl (by linarith)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_of_contDiffOn_sphereHomogeneousExt {u : sphere (0 : E) 1 → ℝ}
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) : Continuous u := by
  have hcomp : Continuous (fun v : sphere (0 : E) 1 ↦ sphereHomogeneousExt 0 u v.1) :=
    hu.continuousOn.comp_continuous continuous_subtype_val fun v ↦ by
      rw [mem_compl_singleton_iff]; intro h0
      have h1 := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  simpa only [sphereHomogeneousExt_coe_sphere] using hcomp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_smoothSphereCutoff (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) :
    ContDiff ℝ ∞ (fun x : E ↦ ((β₀ ‖x‖ * sphereHomogeneousExt 0 u x : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with y hy
    change β₀ ‖y‖ * sphereHomogeneousExt 0 u y = 0
    rw [β₀_eq_zero_of_norm_le_one ‖y‖ (mem_ball_zero_iff.mp hy).le, zero_mul]
  · exact ((β₀.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
      (hu.contDiffAt (isOpen_compl_singleton.mem_nhds hx))

omit [MeasurableSpace E] [BorelSpace E] in
private noncomputable def smoothSphereCutoff (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) : 𝓢(E, ℂ) :=
  (HasCompactSupport.intro (isCompact_closedBall (0 : E) 3) fun x hx ↦ by
    have h3 : 3 ≤ ‖x‖ := (not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)).le
    simp [β₀_eq_zero_of_three_le ‖x‖ h3]).toSchwartzMap (contDiff_smoothSphereCutoff u hu)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma smoothSphereCutoff_apply (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) (x : E) :
    smoothSphereCutoff u hu x = ((β₀ ‖x‖ * sphereHomogeneousExt 0 u x : ℝ) : ℂ) := by
  rw [smoothSphereCutoff, HasCompactSupport.toSchwartzMap_toFun]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma smoothSphereCutoff_eq_zero_of_norm_le_one (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) {x : E} (hx : ‖x‖ ≤ 1) :
    smoothSphereCutoff u hu x = 0 := by
  rw [smoothSphereCutoff_apply, β₀_eq_zero_of_norm_le_one ‖x‖ hx, zero_mul, Complex.ofReal_zero]

private lemma integrableOn_Ioi_rpow_mul_bump {c : ℝ} (hc : 0 < c) (k : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-k - 1) * β₀ (s * c)) (Ioi (0 : ℝ)) volume := by
  have hIoc : IntegrableOn (fun s : ℝ ↦ s ^ (-k - 1) * β₀ (s * c)) (Ioc c⁻¹ (3 * c⁻¹)) volume :=
    ((ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hc) (Set.mem_Icc.mp hs).1))).mul
      (β₀.continuous.comp (continuous_id.mul continuous_const)).continuousOn
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (IntegrableOn.integrable_indicator hIoc measurableSet_Ioc).integrableOn.congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioi
  by_cases hs : s ∈ Ioc c⁻¹ (3 * c⁻¹)
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs]
    rcases le_or_gt s c⁻¹ with hs1 | hs1
    · simp [β₀_eq_zero_of_norm_le_one (s * c)
        ((mul_le_mul_of_nonneg_right hs1 hc.le).trans_eq (inv_mul_cancel₀ hc.ne'))]
    · have hs3 : 3 * c⁻¹ ≤ s := by by_contra hlt; exact hs ⟨hs1, (not_le.mp hlt).le⟩
      have hsc : 3 ≤ s * c := by
        have := mul_le_mul_of_nonneg_right hs3 hc.le
        rwa [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one] at this
      simp [β₀_eq_zero_of_three_le (s * c) hsc]

private noncomputable def cutoffWeight (k : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (-k - 1) * β₀ r

private lemma cutoffWeight_pos (k : ℝ) : 0 < cutoffWeight k := by
  have hint_cw : IntegrableOn (fun r : ℝ ↦ r ^ (-k - 1) * β₀ r) (Ioi (0 : ℝ)) volume := by
    simpa only [mul_one] using integrableOn_Ioi_rpow_mul_bump zero_lt_one k
  rw [cutoffWeight, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.out.le _) β₀.nonneg) hint_cw]
  have hsub : Ioo (3 / 2 : ℝ) (5 / 2) ⊆
      Function.support (fun r : ℝ ↦ r ^ (-k - 1) * β₀ r) ∩ Ioi (0 : ℝ) := fun r hr ↦ by
    have hr1 := (Set.mem_Ioo.mp hr).1; have hr2 := (Set.mem_Ioo.mp hr).2
    have hmem : r ∈ closedBall (2 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
    refine ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩
    rw [Function.mem_support, β₀.one_of_mem_closedBall hmem, mul_one]
    exact (Real.rpow_pos_of_pos (by linarith) _).ne'
  exact (isOpen_Ioo.measure_pos volume ⟨2, by norm_num⟩).trans_le (measure_mono hsub)

/-- Smooth angular Fourier representation on the unit sphere in degree
$k \in (-\dim_{\mathbb{R}} E, 0)$ (Koldobsky, *Fourier Analysis in Convex Geometry*, Lemma 3.16):
for $u : S(E) \to \mathbb{R}$ whose $0$-homogeneous extension $E_0 u$ is smooth away from $0$,
\[
  \mathrm{rep}_k(u)(v)
  := \left(\int_0^\infty r^{-k-1} \beta_0(r)\,dr\right)^{-1}
     \int_0^\infty t^{\dim_{\mathbb{R}} E + k - 1}\,\widehat{\Phi_u}(t v)\,dt,
\]
where $\Phi_u(x) = \beta_0(\|x\|)\,E_0 u(x) \in \mathcal{S}(E, \mathbb{C})$ uses the fixed
smooth radial bump $\beta_0$ centered at $2$ with support in $[1, 3]$. -/
noncomputable def angularFourierSmoothRep (k : ℝ)
    (_hk : k ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E))
    (v : sphere (0 : E) 1) : ℂ :=
  ((cutoffWeight k : ℝ) : ℂ)⁻¹ *
    ∫ t in Ioi (0 : ℝ), ((t ^ ((Module.finrank ℝ E : ℝ) + k - 1) : ℝ) : ℂ) *
      TemperedDistribution.angularFourierSchwartz (smoothSphereCutoff u hu) (t • v.1)

/-- Unapplied characterization of `Convex.angularFourierSmoothRep`. -/
theorem angularFourierSmoothRep_def (k : ℝ) (hk : k ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0)
    (u : sphere (0 : E) 1 → ℝ)
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) :
    angularFourierSmoothRep k hk u hu = fun v : sphere (0 : E) 1 ↦
      ((∫ r in Ioi (0 : ℝ),
          r ^ (-k - 1) *
            (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (2 : ℝ)) r : ℝ) : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), ((t ^ ((Module.finrank ℝ E : ℝ) + k - 1) : ℝ) : ℂ) *
          ∫ x : E,
            (((⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (2 : ℝ)) ‖x‖ *
                sphereHomogeneousExt 0 u x : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (⟪x, t • v.1⟫_ℝ : ℂ)) := by
  ext v
  simp only [angularFourierSmoothRep, cutoffWeight, β₀,
    TemperedDistribution.angularFourierSchwartz_apply, smoothSphereCutoff_apply]

/-- Continuity of `Convex.angularFourierSmoothRep k hk u hu` on the unit sphere $S(E)$. -/
theorem continuous_angularFourierSmoothRep {k : ℝ}
    (hk : k ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E)) :
    Continuous (angularFourierSmoothRep k hk u hu) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + k - 1
  have hα : -1 < α := by linarith [hk.1]
  set Ψ := TemperedDistribution.angularFourierSchwartz (smoothSphereCutoff u hu)
  refine continuous_const.mul (continuous_of_dominated
    (bound := rayBoundSmooth α Ψ) ?_ ?_ (integrableOn_rayBoundSmooth hα Ψ) ?_)
  · exact fun _ ↦ ((Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.out.ne')).mul
      (Ψ.continuous.comp (continuous_id.smul continuous_const)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · exact fun v ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      simpa only [Complex.real_smul] using norm_smul_ray_le_rayBoundSmooth α Ψ v ht.out
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      continuous_const.mul (Ψ.continuous.comp (continuous_const.smul continuous_subtype_val))

private lemma angularFourierSchwartz_parseval_smul (f g : 𝓢(E, ℂ)) {s : ℝ} (hs : 0 < s) :
    ∫ x : E, TemperedDistribution.angularFourierSchwartz f x * g (s • x) =
      ∫ w : E, f (s • w) * TemperedDistribution.angularFourierSchwartz g w := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set n := Module.finrank ℝ E
  let f_s : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')) f
  let g_dil : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')) g
  have hparseval : ∫ x : E, TemperedDistribution.angularFourierSchwartz f_s x * g x =
      ∫ w : E, f_s w * TemperedDistribution.angularFourierSchwartz g w := by
    let G : E → ℂ := fun x ↦ TemperedDistribution.angularFourierSchwartz f_s x * g x
    have hInt := Measure.integral_comp_smul_of_nonneg (volume : Measure E) G (2 * Real.pi)
      (hR := h2pi.le)
    have hcongr : (fun ξ : E ↦ G ((2 * Real.pi) • ξ)) = fun ξ ↦ 𝓕 f_s ξ * g_dil ξ := by
      ext ξ; dsimp only [G]
      rw [TemperedDistribution.angularFourierSchwartz_eq_fourier, smul_smul,
        inv_mul_cancel₀ h2pi.ne', one_smul]; rfl
    have hscale : ∫ x : E, G x =
        (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ : E, 𝓕 f_s ξ * g_dil ξ := by
      calc ∫ x : E, G x
        _ = (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ x : E, G x) := by
          rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (pow_ne_zero _ h2pi.ne'), Complex.ofReal_one, one_mul]
        _ = (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ : E, 𝓕 f_s ξ * g_dil ξ := by rw [← hInt, hcongr]
    rw [show (fun x ↦ TemperedDistribution.angularFourierSchwartz f_s x * g x) = G from rfl,
      hscale, SchwartzMap.integral_fourier_mul_eq f_s g_dil, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [TemperedDistribution.angularFourierSchwartz_eq_smul_fourier_comp g, smul_apply,
      smul_eq_mul]; exact mul_left_comm _ _ _
  have hf_s : ∀ y : E, TemperedDistribution.angularFourierSchwartz f_s y =
      ((s ^ (-(n : ℝ)) : ℝ) : ℂ) * TemperedDistribution.angularFourierSchwartz f (s⁻¹ • y) :=
    fun y ↦ by
      rw [TemperedDistribution.angularFourierSchwartz_apply,
        TemperedDistribution.angularFourierSchwartz_apply]
      let H : E → ℂ := fun x ↦ f x * Complex.exp (-Complex.I * (⟪x, s⁻¹ • y⟫_ℝ : ℂ))
      have hInt := Measure.integral_comp_smul_of_nonneg (volume : Measure E) H s (hR := hs.le)
      have hcongr : (fun w : E ↦ f_s w * Complex.exp (-Complex.I * (⟪w, y⟫_ℝ : ℂ))) =
          fun w ↦ H (s • w) := by
        ext w; dsimp only [H]
        rw [show ⟪s • w, s⁻¹ • y⟫_ℝ = ⟪w, y⟫_ℝ by
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
            mul_inv_cancel₀ hs.ne', one_mul]]; rfl
      rw [hcongr, hInt, Complex.real_smul, ← Real.rpow_natCast s, Real.rpow_neg hs.le]
  let K : E → ℂ := fun y ↦ TemperedDistribution.angularFourierSchwartz f_s y * g y
  have hInt := Measure.integral_comp_smul_of_nonneg (volume : Measure E) K s (hR := hs.le)
  have hK : (fun x : E ↦ K (s • x)) = fun x ↦ ((s ^ (-(n : ℝ)) : ℝ) : ℂ) *
      (TemperedDistribution.angularFourierSchwartz f x * g (s • x)) := by
    ext x; dsimp only [K]; rw [hf_s (s • x), inv_smul_smul₀ hs.ne']; ring
  rw [hK, integral_const_mul, Complex.real_smul, ← Real.rpow_natCast s,
    ← Real.rpow_neg hs.le] at hInt
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne')
    hInt).trans hparseval

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioi_rpow_mul_bump_norm {k : ℝ} {x : E} (hx : x ≠ 0) :
    ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖) = ‖x‖ ^ k * cutoffWeight k := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsub := integral_Ioi_mul_left_smooth hxnorm (fun r : ℝ ↦ r ^ (-k - 1) * β₀ r)
  have hcongr : ∫ s in Ioi (0 : ℝ), ‖x‖ • ((‖x‖ * s) ^ (-k - 1) * β₀ (‖x‖ * s)) =
      ‖x‖ ^ (-k) * ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hpow : ‖x‖ * ‖x‖ ^ (-k - 1) = ‖x‖ ^ (-k) := by
      conv_lhs => lhs; rw [← Real.rpow_one ‖x‖]
      rw [← Real.rpow_add hxnorm]; congr 1; ring
    rw [smul_eq_mul, Real.mul_rpow hxnorm.le hs.out.le, mul_comm ‖x‖ s]
    calc ‖x‖ * (‖x‖ ^ (-k - 1) * s ^ (-k - 1) * β₀ (s * ‖x‖))
      _ = (‖x‖ * ‖x‖ ^ (-k - 1)) * (s ^ (-k - 1) * β₀ (s * ‖x‖)) := by ring
      _ = ‖x‖ ^ (-k) * (s ^ (-k - 1) * β₀ (s * ‖x‖)) := by rw [hpow]
  have hcw : cutoffWeight k =
      ‖x‖ ^ (-k) * ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖) := hsub.trans hcongr
  calc ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖)
    _ = ‖x‖ ^ k * (‖x‖ ^ (-k) * ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖)) := by
      rw [← mul_assoc, ← Real.rpow_add hxnorm, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = ‖x‖ ^ k * cutoffWeight k := by rw [← hcw]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma sphereHomogeneousExt_eq_integral_smoothSphereCutoff {k : ℝ}
    (u : sphere (0 : E) 1 → ℝ) (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) :
    (sphereHomogeneousExt k u x : ℂ) = ((cutoffWeight k : ℝ) : ℂ)⁻¹ *
      ∫ s in Ioi (0 : ℝ), ((s ^ (-k - 1) : ℝ) : ℂ) * smoothSphereCutoff u hu (s • x) := by
  have hcongr : ∫ s in Ioi (0 : ℝ), ((s ^ (-k - 1) : ℝ) : ℂ) * smoothSphereCutoff u hu (s • x) =
      ((sphereHomogeneousExt 0 u x *
        ∫ s in Ioi (0 : ℝ), s ^ (-k - 1) * β₀ (s * ‖x‖) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [smoothSphereCutoff_apply, norm_smul, Real.norm_of_nonneg hs.out.le,
      sphereHomogeneousExt_smul_pos 0 u hs.out x, Real.rpow_zero, one_mul]; push_cast; ring
  rw [hcongr, integral_Ioi_rpow_mul_bump_norm hx]
  have hmul : sphereHomogeneousExt 0 u x * (‖x‖ ^ k * cutoffWeight k) =
      cutoffWeight k * sphereHomogeneousExt k u x := by
    rw [sphereHomogeneousExt_of_ne_zero 0 u hx, sphereHomogeneousExt_of_ne_zero k u hx,
      Real.rpow_zero, one_mul]; ring
  rw [hmul, Complex.ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (cutoffWeight_pos k).ne'), one_mul]

private lemma integrable_schwartz_mul_rpow_sphere_fn (hdim : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0)
    {g : sphere (0 : E) 1 → ℂ} (hg : Continuous g) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ)
      else ((‖x‖ ^ p : ℝ) : ℂ) * g ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hrest : (volume : Measure E).restrict ({(0 : E)}ᶜ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])
  have hcont_sub : Continuous (fun x : ({0}ᶜ : Set E) ↦ φ x.1 * (((‖x.1‖ ^ p : ℝ) : ℂ) *
      g ⟨‖x.1‖⁻¹ • x.1, norm_inv_smul_mem_sphere (norm_ne_zero_iff.mpr x.2)⟩)) :=
    (φ.continuous.comp continuous_subtype_val).mul
      ((Complex.continuous_ofReal.comp (Continuous.rpow_const continuous_subtype_val.norm
        fun x ↦ Or.inl (norm_ne_zero_iff.mpr x.2))).mul
      (hg.comp (Continuous.subtype_mk
        ((continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2).smul
          continuous_subtype_val) _)))
  have haesm : AEStronglyMeasurable (fun x : E ↦ φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ)
      else ((‖x‖ ^ p : ℝ) : ℂ) * g ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩) volume := by
    rw [← hrest]
    exact (continuousOn_iff_continuous_domRestrict.mpr (hcont_sub.congr fun x ↦ by
      dsimp only [Set.domRestrict]; rw [dite_eq_right (norm_ne_zero_iff.mpr x.2)])
      ).aestronglyMeasurable isOpen_compl_singleton.measurableSet
  refine ((integrable_schwartz_mul_sphereHomogeneousExt hp
    (integrable_toSphere_of_continuous (E := E) (continuous_const (y := (1 : ℝ))))
      φ).norm.const_mul (max B 0)).mono' haesm (ae_of_all _ fun x ↦ ?_)
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx; subst hx0; simp
  · rw [dite_eq_right hx, norm_mul, norm_mul,
      sphereHomogeneousExt_of_ne_zero _ _ (norm_ne_zero_iff.mp hx), mul_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    calc ‖φ x‖ * (‖x‖ ^ p * ‖g _‖)
      _ ≤ ‖φ x‖ * (‖x‖ ^ p * max B 0) := by
        gcongr; exact (hB _ (mem_univ _)).trans (le_max_left B 0)
      _ = max B 0 * (‖φ x‖ * ‖x‖ ^ p) := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lintegral_Ioi_rpow_mul_enorm_smul (α : ℝ) (Ψ : 𝓢(E, ℂ)) {x : E} (hx : x ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ α) * ‖Ψ (t • x)‖ₑ =
      ENNReal.ofReal (‖x‖ ^ (-α - 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ α) * ‖Ψ (r • (‖x‖⁻¹ • x))‖ₑ := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [lintegral_Ioi_mul_left_smooth (inv_pos.mpr hxnorm)
    (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) * ‖Ψ (t • x)‖ₑ)]
  have hpow : ‖x‖⁻¹ * ‖x‖ ^ (-α) = ‖x‖ ^ (-α - 1) := by
    rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxnorm, sub_eq_add_neg, add_comm]
  have hcongr : EqOn (fun r : ℝ ↦ ENNReal.ofReal ‖x‖⁻¹ *
        (ENNReal.ofReal ((‖x‖⁻¹ * r) ^ α) * ‖Ψ ((‖x‖⁻¹ * r) • x)‖ₑ))
      (fun r ↦ ENNReal.ofReal (‖x‖ ^ (-α - 1)) *
        (ENNReal.ofReal (r ^ α) * ‖Ψ (r • (‖x‖⁻¹ • x))‖ₑ)) (Ioi (0 : ℝ)) := fun r hr ↦ by
    dsimp only
    rw [Real.mul_rpow (inv_pos.mpr hxnorm).le hr.out.le, Real.inv_rpow hxnorm.le,
      ← Real.rpow_neg hxnorm.le, ENNReal.ofReal_mul (Real.rpow_nonneg hxnorm.le _), ← mul_assoc,
      ← mul_assoc (ENNReal.ofReal ‖x‖⁻¹), ← ENNReal.ofReal_mul (inv_pos.mpr hxnorm).le, hpow,
      mul_assoc, mul_comm ‖x‖⁻¹ r, mul_smul]
  exact (setLIntegral_congr_fun measurableSet_Ioi hcongr).trans (lintegral_const_mul'' _
    ((measurable_id.pow_const _).ennreal_ofReal.mul
      (Ψ.continuous.comp (continuous_id.smul continuous_const)).measurable.eNorm).aemeasurable)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioi_rpow_mul_smul (α : ℝ) (Ψ : 𝓢(E, ℂ)) {x : E} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ((t ^ α : ℝ) : ℂ) * Ψ (t • x) =
      ((‖x‖ ^ (-α - 1) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), ((r ^ α : ℝ) : ℂ) * Ψ (r • (‖x‖⁻¹ • x)) := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [integral_Ioi_mul_left_smooth (inv_pos.mpr hxnorm), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hpow : ‖x‖⁻¹ * ‖x‖ ^ (-α) = ‖x‖ ^ (-α - 1) := by
    rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxnorm, sub_eq_add_neg, add_comm]
  rw [Complex.real_smul, Real.mul_rpow (inv_pos.mpr hxnorm).le hr.out.le,
    Real.inv_rpow hxnorm.le, ← Real.rpow_neg hxnorm.le, Complex.ofReal_mul]
  calc ((‖x‖⁻¹ : ℝ) : ℂ) * (((‖x‖ ^ (-α) : ℝ) : ℂ) * ((r ^ α : ℝ) : ℂ) * Ψ ((‖x‖⁻¹ * r) • x))
    _ = ((‖x‖⁻¹ * ‖x‖ ^ (-α) : ℝ) : ℂ) * (((r ^ α : ℝ) : ℂ) * Ψ ((‖x‖⁻¹ * r) • x)) := by
      rw [Complex.ofReal_mul]; ring
    _ = ((‖x‖ ^ (-α - 1) : ℝ) : ℂ) * (((r ^ α : ℝ) : ℂ) * Ψ (r • (‖x‖⁻¹ • x))) := by
      rw [hpow, mul_comm ‖x‖⁻¹ r, mul_smul]

/-- Smooth angular Fourier representation of `homogeneousTemperedDistribution k` on any
$k \in (-\dim_{\mathbb{R}} E, 0)$ (Koldobsky, *Fourier Analysis in Convex Geometry*, Lemma 3.16):
if $E_0 u$ is smooth away from $0$, then
\[
  \langle \widehat{E_k u}, \varphi \rangle
  = \int_E \varphi(x)\,\|x\|^{-n - k}\,\mathrm{rep}_k(u)(\|x\|^{-1} x)\,dx.
\] -/
theorem angularFourier_homogeneousTemperedDistribution_eq_smoothRep {k : ℝ}
    (hk : k ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E))
    (hu_int : Integrable u (volume : Measure E).toSphere) (φ : 𝓢(E, ℂ)) :
    TemperedDistribution.angularFourier
      (homogeneousTemperedDistribution k hk u hu_int) φ =
      ∫ x : E, φ x *
        if hx : ‖x‖ = 0 then (0 : ℂ)
        else ((‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - k) : ℝ) : ℂ) *
          angularFourierSmoothRep k hk u hu ⟨‖x‖⁻¹ • x, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx]⟩ := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith [hk.1, hk.2])
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  set c_k := cutoffWeight k
  set ψ := TemperedDistribution.angularFourierSchwartz φ
  set Φ_u := smoothSphereCutoff u hu
  set Ψ := TemperedDistribution.angularFourierSchwartz Φ_u
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F₁ : E → ℝ → ℂ := fun x s ↦ ψ x * (((s ^ (-k - 1) : ℝ) : ℂ) * Φ_u (s • x))
  have hF₁_int : Integrable (Function.uncurry F₁) (volume.prod ν) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F₁) (volume.prod ν) :=
      ((ψ.continuous.comp continuous_fst).measurable.mul
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const _).comp measurable_snd)).mul
          (Φ_u.continuous.measurable.comp
            (continuous_snd.smul continuous_fst).measurable))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    change (∫⁻ p : E × ℝ, ‖Function.uncurry F₁ p‖ₑ ∂(volume.prod ν)) < ⊤
    rw [lintegral_prod _ hmeas.eNorm]
    have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    obtain ⟨U₀, hU₀⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_of_contDiffOn_sphereHomogeneousExt hu).continuousOn
    set U := max U₀ 0
    have hU0 : 0 ≤ U := le_max_right U₀ 0
    have hrow : ∀ x : E, (∫⁻ s : ℝ, ‖F₁ x s‖ₑ ∂ν) ≤ ENNReal.ofReal (U * c_k) *
          ‖ψ x * (sphereHomogeneousExt k (fun _ ↦ 1) x : ℂ)‖ₑ := fun x ↦ by
      by_cases hx : x = 0
      · subst hx
        have h0 : ∀ s ∈ Ioi (0 : ℝ), ‖F₁ 0 s‖ₑ = 0 := fun s _ ↦ by
          dsimp only [F₁]; rw [smul_zero, smoothSphereCutoff_eq_zero_of_norm_le_one u hu
            (by rw [norm_zero]; exact zero_le_one), mul_zero, mul_zero, eNorm_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]; exact bot_le
      · have hΦ_bd : ∀ {s : ℝ}, 0 < s → ‖Φ_u (s • x)‖ ≤ U * β₀ (s * ‖x‖) := fun {s} hs ↦ by
          rw [smoothSphereCutoff_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg β₀.nonneg, norm_smul, Real.norm_of_nonneg hs.le,
            sphereHomogeneousExt_smul_pos 0 u hs x, sphereHomogeneousExt_of_ne_zero 0 u hx]
          simp only [Real.rpow_zero, one_mul, mul_comm (β₀ (s * ‖x‖))]
          exact mul_le_mul_of_nonneg_right ((hU₀ _ (mem_univ _)).trans (le_max_left U₀ 0)) β₀.nonneg
        have hle_s : ∀ s ∈ Ioi (0 : ℝ), ‖F₁ x s‖ₑ ≤ (‖ψ x‖ₑ * ENNReal.ofReal U) *
              ENNReal.ofReal (s ^ (-k - 1) * β₀ (s * ‖x‖)) := fun s hs ↦ by
          dsimp only [F₁]; rw [eNorm_mul, eNorm_mul, mul_assoc ‖ψ x‖ₑ]
          refine mul_le_mul_right ?_ _
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hs.out.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.out.le _), ← ENNReal.ofReal_mul hU0]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (hΦ_bd hs.out) (Real.rpow_nonneg hs.out.le _)).trans_eq
              (by ring))
        have hlin_bump : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-k - 1) * β₀ (s * ‖x‖)) =
            ENNReal.ofReal (‖x‖ ^ k * c_k) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrableOn_Ioi_rpow_mul_bump (norm_pos_iff.mpr hx) k)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
              mul_nonneg (Real.rpow_nonneg hs.out.le _) β₀.nonneg),
            integral_Ioi_rpow_mul_bump_norm hx]
        have hn_k : ‖((‖x‖ ^ k : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖x‖ ^ k) := by
          rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        calc ∫⁻ s : ℝ, ‖F₁ x s‖ₑ ∂ν
          _ ≤ ∫⁻ s : ℝ, (‖ψ x‖ₑ * ENNReal.ofReal U) *
                ENNReal.ofReal (s ^ (-k - 1) * β₀ (s * ‖x‖)) ∂ν :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hle_s)
          _ = (‖ψ x‖ₑ * ENNReal.ofReal U) *
                ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-k - 1) * β₀ (s * ‖x‖)) :=
            lintegral_const_mul'' _ ((measurable_id.pow_const _).mul
              ((β₀.continuous.comp (continuous_id.mul continuous_const)).measurable)
                ).ennreal_ofReal.aemeasurable
          _ = (‖ψ x‖ₑ * ENNReal.ofReal U) * ENNReal.ofReal (‖x‖ ^ k * c_k) := by rw [hlin_bump]
          _ = ENNReal.ofReal (U * c_k) *
                ‖ψ x * (sphereHomogeneousExt k (fun _ ↦ 1) x : ℂ)‖ₑ := by
            rw [sphereHomogeneousExt_of_ne_zero k _ hx, mul_one, eNorm_mul, hn_k,
              ENNReal.ofReal_mul hU0, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _)]; ring
    have hdom := integrable_schwartz_mul_sphereHomogeneousExt hk
      (integrable_toSphere_of_continuous (E := E) (continuous_const (y := (1 : ℝ)))) ψ
    refine lt_of_le_of_lt (lintegral_mono hrow) ?_
    rw [lintegral_const_mul'' _ hdom.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdom.hasFiniteIntegral
  have hlhs_fub : TemperedDistribution.angularFourier
      (homogeneousTemperedDistribution k hk u hu_int) φ =
      ((c_k : ℝ) : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ x : E, F₁ x s := by
    rw [TemperedDistribution.angularFourier_apply, homogeneousTemperedDistribution_apply]
    have hinner : (fun x : E ↦ ψ x * (sphereHomogeneousExt k u x : ℂ)) =
        fun x ↦ ((c_k : ℝ) : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), F₁ x s := by
      ext x; by_cases hx : x = 0
      · subst hx
        have h0 : ∀ s ∈ Ioi (0 : ℝ), F₁ 0 s = 0 := fun s _ ↦ by
          dsimp only [F₁]; rw [smul_zero, smoothSphereCutoff_eq_zero_of_norm_le_one u hu
            (by rw [norm_zero]; exact zero_le_one), mul_zero, mul_zero]
        rw [sphereHomogeneousExt_zero, Complex.ofReal_zero, mul_zero,
          setIntegral_congr_fun measurableSet_Ioi h0, integral_zero, mul_zero]
      · rw [sphereHomogeneousExt_eq_integral_smoothSphereCutoff u hu hx]
        dsimp only [F₁]; rw [integral_const_mul]; ring
    rw [hinner, integral_const_mul, integral_integral_swap hF₁_int]
  have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
      ∫ x : E, F₁ x s = ((s ^ (-(n : ℝ) - k - 1) : ℝ) : ℂ) * ∫ x : E, φ x * Ψ (s⁻¹ • x) := by
    intro s hs
    have hF₁s : (fun x : E ↦ F₁ x s) =
        fun x ↦ ((s ^ (-k - 1) : ℝ) : ℂ) * (ψ x * Φ_u (s • x)) := funext fun x ↦ by
      dsimp only [F₁]; ring
    rw [hF₁s, integral_const_mul, angularFourierSchwartz_parseval_smul φ Φ_u hs.out]
    have hsub := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
      (fun x : E ↦ φ x * Ψ (s⁻¹ • x)) (inv_nonneg.mpr hs.out.le)
    simp only [inv_inv] at hsub
    have hcongr_z : ∫ z : E, φ (s • z) * Ψ z =
        (((s ^ (-(n : ℝ)) : ℝ) : ℂ)) * ∫ x : E, φ x * Ψ (s⁻¹ • x) := by
      have h1 : (fun z : E ↦ φ (s • z) * Ψ z) = fun z ↦ φ (s • z) * Ψ (s⁻¹ • (s • z)) := by
        ext z; rw [inv_smul_smul₀ hs.out.ne']
      rw [h1, hsub, Complex.real_smul, inv_pow, ← Real.rpow_natCast s, Real.rpow_neg hs.out.le]
    rw [hcongr_z, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hs.out,
      show -k - 1 + -(n : ℝ) = -(n : ℝ) - k - 1 by ring]
  have hinv_t : ∫ s in Ioi (0 : ℝ), ∫ x : E, F₁ x s =
      ∫ t in Ioi (0 : ℝ), ∫ x : E, ((t ^ ((n : ℝ) + k - 1) : ℝ) : ℂ) * (φ x * Ψ (t • x)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hstep_s, integral_Ioi_inv_smooth]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [inv_inv, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hpow : (t ^ 2)⁻¹ * (t⁻¹) ^ (-(n : ℝ) - k - 1) = t ^ ((n : ℝ) + k - 1) := by
      rw [Real.inv_rpow ht.out.le, ← Real.rpow_neg ht.out.le, ← Real.rpow_natCast t 2,
        ← Real.rpow_neg ht.out.le, ← Real.rpow_add ht.out]; congr 1; ring
    dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, hpow]
  let F₂ : ℝ → E → ℂ := fun t x ↦ ((t ^ ((n : ℝ) + k - 1) : ℝ) : ℂ) * (φ x * Ψ (t • x))
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by simp [ae_iff]
  have hF₂_int : Integrable (Function.uncurry F₂) (ν.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F₂) (ν.prod volume) :=
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const _).comp measurable_fst)).mul
        ((φ.continuous.comp continuous_snd).measurable.mul
          (Ψ.continuous.measurable.comp
            (continuous_fst.smul continuous_snd).measurable))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    change (∫⁻ p : ℝ × E, ‖Function.uncurry F₂ p‖ₑ ∂(ν.prod volume)) < ⊤
    rw [lintegral_prod_symm _ hmeas.eNorm]
    set α : ℝ := (n : ℝ) + k - 1
    have hα : -1 < α := by linarith [hk.1]
    set I_Ψ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (rayBoundSmooth α Ψ r)
    have hI_Ψ_eq : I_Ψ = ∫⁻ r in Ioi (0 : ℝ), ‖rayBoundSmooth α Ψ r‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [← Real.norm_of_nonneg (rayBoundSmooth_nonneg α Ψ r), ofReal_norm, eNorm_norm]
    have hI_Ψ : I_Ψ < ⊤ := hI_Ψ_eq ▸ (integrableOn_rayBoundSmooth hα Ψ).hasFiniteIntegral
    have hcol : ∀ᵐ x : E ∂volume, (∫⁻ t : ℝ, ‖F₂ t x‖ₑ ∂ν) ≤ I_Ψ *
          ‖φ x * (sphereHomogeneousExt (-(n : ℝ) - k) (fun _ ↦ 1) x : ℂ)‖ₑ := by
      filter_upwards [hae_ne] with x hx
      have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let θ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hxnorm.ne'⟩
      have hbound_r : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ α) * ‖Ψ (r • θ.1)‖ₑ ≤ I_Ψ := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ ?_)
        have hb := norm_smul_ray_le_rayBoundSmooth α Ψ θ hr.out
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.out.le _)] at hb
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.out.le _)]
        exact ENNReal.ofReal_le_ofReal hb
      have hn_nk : ‖((‖x‖ ^ (-(n : ℝ) - k) : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - k)) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hxnorm.le _)]
      calc ∫⁻ t : ℝ, ‖F₂ t x‖ₑ ∂ν
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖φ x‖ₑ * (ENNReal.ofReal (t ^ α) * ‖Ψ (t • x)‖ₑ) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ by
            dsimp only [F₂]; rw [eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _)]; exact le_of_eq (by ring))
        _ = ‖φ x‖ₑ * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ α) * ‖Ψ (t • x)‖ₑ :=
          lintegral_const_mul'' _ ((measurable_id.pow_const _).ennreal_ofReal.mul
            (Ψ.continuous.measurable.comp (continuous_id.smul continuous_const).measurable).eNorm
            ).aemeasurable
        _ = ‖φ x‖ₑ * (ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - k)) *
              ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ α) * ‖Ψ (r • θ.1)‖ₑ) := by
          rw [lintegral_Ioi_rpow_mul_enorm_smul α Ψ hx,
            show -α - 1 = -(n : ℝ) - k by dsimp [α]; ring]
        _ ≤ ‖φ x‖ₑ * (ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - k)) * I_Ψ) := by gcongr
        _ = I_Ψ * ‖φ x * (sphereHomogeneousExt (-(n : ℝ) - k) (fun _ ↦ 1) x : ℂ)‖ₑ := by
          rw [sphereHomogeneousExt_of_ne_zero _ _ hx, mul_one, eNorm_mul, hn_nk]; ring
    have hnk : -(n : ℝ) - k ∈ Ioo (-(n : ℝ)) 0 := ⟨by linarith [hk.2], by linarith [hk.1]⟩
    have hdom := integrable_schwartz_mul_sphereHomogeneousExt hnk
      (integrable_toSphere_of_continuous (E := E) (continuous_const (y := (1 : ℝ)))) φ
    refine lt_of_le_of_lt (lintegral_mono_ae hcol) ?_
    rw [lintegral_const_mul'' _ hdom.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hI_Ψ hdom.hasFiniteIntegral
  rw [hlhs_fub, hinv_t, integral_integral_swap hF₂_int, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_ne] with x hx
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [dite_eq_right hxnorm.ne']
  have hF₂_pull : ((c_k : ℝ) : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), F₂ t x =
      φ x * (((c_k : ℝ) : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), ((t ^ ((n : ℝ) + k - 1) : ℝ) : ℂ) * Ψ (t • x)) := by
    have hcomm : (fun t : ℝ ↦ F₂ t x) =
        fun t ↦ φ x * (((t ^ ((n : ℝ) + k - 1) : ℝ) : ℂ) * Ψ (t • x)) :=
      funext fun _ ↦ by dsimp only [F₂]; ring
    rw [hcomm, integral_const_mul]; ring
  rw [hF₂_pull, integral_Ioi_rpow_mul_smul ((n : ℝ) + k - 1) Ψ hx,
    show -((n : ℝ) + k - 1) - 1 = -(n : ℝ) - k by ring]
  dsimp only [angularFourierSmoothRep, c_k, Ψ, Φ_u]; ring

/-- Self-adjointness of `Convex.angularFourierSmoothRep` on smooth sphere functions in general
degree $k \in (-\dim_{\mathbb{R}} E, 0)$ (Koldobsky, *Fourier Analysis in Convex Geometry*,
spherical Parseval formula):
$\int_{S(E)} \mathrm{rep}_k(u)(v)\,w(v)\,d\sigma(v) =
\int_{S(E)} u(v)\,\mathrm{rep}_k(w)(v)\,d\sigma(v)$. -/
theorem spherical_parseval_selfAdjoint_smooth (hdim : 1 ≤ Module.finrank ℝ E) {k : ℝ}
    (hk : k ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u w : sphere (0 : E) 1 → ℝ}
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E))
    (hw : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 w) ({0}ᶜ : Set E)) :
    ∫ v : sphere (0 : E) 1, angularFourierSmoothRep k hk u hu v * (w v : ℂ)
        ∂(volume : Measure E).toSphere =
      ∫ v : sphere (0 : E) 1, (u v : ℂ) * angularFourierSmoothRep k hk w hw v
        ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  set n := Module.finrank ℝ E
  have hu_int : Integrable u (volume : Measure E).toSphere :=
    integrable_toSphere_of_continuous (continuous_of_contDiffOn_sphereHomogeneousExt hu)
  set Φ_w := smoothSphereCutoff w hw
  set c_k := cutoffWeight k
  have hc_ne : ((c_k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cutoffWeight_pos k).ne'
  have hlhs := angularFourier_homogeneousTemperedDistribution_eq_smoothRep hk hu hu_int Φ_w
  have hrhs : TemperedDistribution.angularFourier
      (homogeneousTemperedDistribution k hk u hu_int) Φ_w =
      ((c_k : ℝ) : ℂ) * ∫ v : sphere (0 : E) 1, (u v : ℂ) * angularFourierSmoothRep k hk w hw v
        ∂(volume : Measure E).toSphere := by
    rw [TemperedDistribution.angularFourier_apply,
      homogeneousTemperedDistribution_eq_integral_toSphere, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hexp : ((n - 1 : ℕ) : ℝ) + k = (n : ℝ) + k - 1 := by
      rw [Nat.cast_sub hdim, Nat.cast_one]; ring
    rw [hexp]; dsimp only [angularFourierSmoothRep, c_k, Φ_w]
    rw [← mul_assoc, mul_comm ((cutoffWeight k : ℝ) : ℂ) (u v : ℂ), mul_assoc,
      mul_inv_cancel_left₀ hc_ne]
  have hint_polar := integrable_schwartz_mul_rpow_sphere_fn hdim
    (⟨by linarith [hk.2], by linarith [hk.1]⟩ : -(n : ℝ) - k ∈ Ioo (-(n : ℝ)) 0)
    (continuous_angularFourierSmoothRep hk hu) Φ_w
  have hlhs_polar : ∫ x : E, (Φ_w x *
      if hx : ‖x‖ = 0 then (0 : ℂ)
      else ((‖x‖ ^ (-(n : ℝ) - k) : ℝ) : ℂ) *
        angularFourierSmoothRep k hk u hu ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩) =
      ((c_k : ℝ) : ℂ) * ∫ v : sphere (0 : E) 1, angularFourierSmoothRep k hk u hu v * (w v : ℂ)
        ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_polar, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    have hsub : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • (Φ_w (r • v.1) *
          if hx : ‖r • v.1‖ = 0 then (0 : ℂ)
          else ((‖r • v.1‖ ^ (-(n : ℝ) - k) : ℝ) : ℂ) *
            angularFourierSmoothRep k hk u hu
              ⟨‖r • v.1‖⁻¹ • (r • v.1), norm_inv_smul_mem_sphere hx⟩)) =
        (angularFourierSmoothRep k hk u hu v * (w v : ℂ)) *
          ((∫ r in Ioi (0 : ℝ), r ^ (-k - 1) * β₀ r : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hnorm_rv : ‖r • v.1‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.out.le]
      have hnz_rv : ‖r • v.1‖ ≠ 0 := by rw [hnorm_rv]; exact hr.out.ne'
      have hdir : (⟨‖r • v.1‖⁻¹ • (r • v.1), norm_inv_smul_mem_sphere hnz_rv⟩ :
          sphere (0 : E) 1) = v := Subtype.ext (by simp [hnorm_rv, hr.out.ne'])
      rw [dite_eq_right hnz_rv, hdir, smoothSphereCutoff_apply, hnorm_rv,
        sphereHomogeneousExt_smul_pos 0 w hr.out v.1, sphereHomogeneousExt_coe_sphere,
        Real.rpow_zero, one_mul, Complex.real_smul]
      have hpowc : ((r ^ (n - 1) : ℝ) : ℂ) * ((r ^ (-(n : ℝ) - k) : ℝ) : ℂ) =
          ((r ^ (-k - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.out,
          Nat.cast_sub hdim, Nat.cast_one]; congr 2; ring
      push_cast at hpowc ⊢
      calc (r ^ (n - 1) : ℂ) * (((β₀ r : ℂ) * (w v : ℂ)) *
            (((r ^ (-(n : ℝ) - k) : ℝ) : ℂ) * angularFourierSmoothRep k hk u hu v))
        _ = ((r ^ (n - 1) : ℂ) * ((r ^ (-(n : ℝ) - k) : ℝ) : ℂ)) * (β₀ r : ℂ) *
              (angularFourierSmoothRep k hk u hu v * (w v : ℂ)) := by ring
        _ = (angularFourierSmoothRep k hk u hu v * (w v : ℂ)) *
              (((r ^ (-k - 1) : ℝ) : ℂ) * (β₀ r : ℂ)) := by rw [hpowc]; ring
    rw [hsub]; dsimp only [c_k, cutoffWeight]; ring
  exact mul_left_cancel₀ hc_ne ((hlhs.symm.trans hrhs).symm.trans hlhs_polar).symm

/-- Specialization of `Convex.angularFourierSmoothRep` to homogeneity degree
$1 - \dim_{\mathbb{R}} E$: for $\dim_{\mathbb{R}} E \ge 2$ and an even profile
$u : S(E) \to \mathbb{R}$ whose $0$-homogeneous extension $E_0 u$ is smooth away from $0$,
$\mathrm{rep}_{1 - n}(u)(v) = \pi\,(\mathcal{R} u)(v)$ for all $v \in S(E)$. -/
theorem angularFourierSmoothRep_one_sub_finrank_eq_funkTransform
    (hdim : 2 ≤ Module.finrank ℝ E) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContDiffOn ℝ ∞ (sphereHomogeneousExt 0 u) ({0}ᶜ : Set E))
    (heven : ∀ v, u (-v) = u v) (v : sphere (0 : E) 1) :
    angularFourierSmoothRep (1 - (Module.finrank ℝ E : ℝ))
      (one_sub_finrank_mem_Ioo hdim) u hu v = ((Real.pi * funkTransform u v : ℝ) : ℂ) := by
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim1
  set n := Module.finrank ℝ E
  set k : ℝ := 1 - (n : ℝ)
  have hk := one_sub_finrank_mem_Ioo hdim
  have hu_cont := continuous_of_contDiffOn_sphereHomogeneousExt hu
  have hu_int : Integrable u (volume : Measure E).toSphere :=
    integrable_toSphere_of_continuous hu_cont
  let f : sphere (0 : E) 1 → ℂ :=
    fun w ↦ angularFourierSmoothRep k hk u hu w - ((Real.pi * funkTransform u w : ℝ) : ℂ)
  have hf_cont : Continuous f :=
    (continuous_angularFourierSmoothRep hk hu).sub
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_funkTransform_of_continuous hu_cont)))
  have hzero : ∀ φ : 𝓢(E, ℂ), (∫ x : E, φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ)
      else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩) = 0 := by
    intro φ
    have h1 := angularFourier_homogeneousTemperedDistribution_eq_smoothRep hk hu hu_int φ
    have h2 := congrArg (fun S : 𝓢'(E, ℂ) ↦ S φ)
      (angularFourier_sphereHomogeneousExt_one_sub_finrank hdim hu_cont heven)
    rw [smul_apply, smul_eq_mul, homogeneousTemperedDistribution_apply] at h2
    have h12 := h1.symm.trans h2
    have hexp : -(n : ℝ) - k = -1 := by dsimp only [k]; ring
    have hint1 := integrable_schwartz_mul_rpow_sphere_fn hdim1
      (neg_one_mem_Ioo_neg_finrank hdim) (continuous_angularFourierSmoothRep hk hu) φ
    have hint2 : Integrable (fun x : E ↦
        (Real.pi : ℂ) * (φ x * (sphereHomogeneousExt (-1) (funkTransform u) x : ℂ))) volume :=
      (integrable_schwartz_mul_sphereHomogeneousExt (neg_one_mem_Ioo_neg_finrank hdim)
        (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous hu_cont))
        φ).const_mul (Real.pi : ℂ)
    rw [hexp] at h12; rw [← integral_const_mul] at h12
    have hdiff := sub_eq_zero.mpr h12
    rw [← integral_sub hint1 hint2] at hdiff
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hdiff
    by_cases hx : ‖x‖ = 0
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      subst hx0; rw [dite_eq_left norm_zero, dite_eq_left norm_zero]
      simp [sphereHomogeneousExt_zero]
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hx
      rw [dite_eq_right hx, dite_eq_right hx,
        sphereHomogeneousExt_of_ne_zero (-1) (funkTransform u) hx0]
      dsimp only [f]; push_cast; ring
  by_contra hne
  have hpos_fv : 0 < ‖f v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let θ_sub : ({(0 : E)}ᶜ : Set E) → sphere (0 : E) 1 :=
    fun x ↦ ⟨‖x.1‖⁻¹ • x.1, norm_inv_smul_mem_sphere (norm_ne_zero_iff.mpr x.2)⟩
  have hcont_fθ : Continuous (fun x : ({(0 : E)}ᶜ : Set E) ↦ f (θ_sub x)) :=
    hf_cont.comp (Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2).smul
        continuous_subtype_val) _)
  have hv₀ : θ_sub ⟨v.1, hv_ne⟩ = v := Subtype.ext (by simp [θ_sub, norm_eq_of_mem_sphere])
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
    hcont_fθ.continuousAt (‖f v‖ / 2) (half_pos hpos_fv)
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  let χ : ContDiffBump v.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ : 𝓢(E, ℂ) :=
    (χ.hasCompactSupport.toSchwartzMap χ.contDiff).postcompCLM Complex.ofRealCLM
  have hφ_apply : ∀ x : E, φ x = (χ x : ℂ) := fun x ↦ by
    change ((χ.hasCompactSupport.toSchwartzMap χ.contDiff x : ℝ) : ℂ) = (χ x : ℂ)
    rw [HasCompactSupport.toSchwartzMap_toFun]
  have hχ_zero_out : ∀ x : E, x ∉ ball v.1 δ → χ x = 0 := fun x hx ↦
    χ.zero_of_le_dist (not_lt.mp (mem_ball.not.mp hx))
  have hball_nz : ∀ x ∈ ball v.1 δ, x ≠ 0 ∧ 1 / 2 < ‖x‖ := fun x hx ↦ by
    have hdist : ‖x - v.1‖ < 1 / 2 :=
      (dist_eq_norm x v.1 ▸ mem_ball.mp hx).trans_le (min_le_right _ _)
    have h1 : 1 / 2 < ‖x‖ := by
      have := norm_sub_norm_le v.1 x; rw [norm_eq_of_mem_sphere, norm_sub_rev] at this; linarith
    exact ⟨norm_pos_iff.mp (by linarith), h1⟩
  let g_c : E → ℝ := fun x ↦ χ x * ‖x‖ ^ (-1 : ℝ)
  have hg_c_cont : Continuous g_c := by
    rw [continuous_iff_continuousAt]; intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [ball_mem_nhds (0 : E) (by positivity : (0 : ℝ) < 1 / 2)] with y hy
      have hy_out : y ∉ ball v.1 δ := fun hm ↦ by
        linarith [(hball_nz y hm).2, mem_ball_zero_iff.mp hy]
      dsimp only [g_c]; rw [hχ_zero_out y hy_out, zero_mul]
    · exact (χ.continuous.continuousAt.mul (ContinuousAt.rpow_const
        continuous_norm.continuousAt (Or.inl (norm_ne_zero_iff.mpr hx0))) : ContinuousAt g_c x)
  have hg_c_int : Integrable g_c volume := hg_c_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall v.1 δ) fun x hx ↦ by
      dsimp only [g_c]; rw [hχ_zero_out x fun hm ↦ hx (ball_subset_closedBall hm), zero_mul])
  set c : ℝ := ∫ x : E, g_c x
  have hc_pos : 0 < c := by
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦
      mul_nonneg χ.nonneg (Real.rpow_nonneg (norm_nonneg x) _)) hg_c_int).mpr ?_
    refine hg_c_cont.isOpen_support.measure_pos volume ⟨v.1, ?_⟩
    rw [Function.mem_support]; dsimp only [g_c]
    rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le), one_mul,
      norm_eq_of_mem_sphere, Real.one_rpow]
    exact one_ne_zero
  have hgc_eq : (fun x : E ↦ φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ) else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f v) =
      fun x ↦ (g_c x : ℂ) * f v := by
    ext x; rw [hφ_apply]
    by_cases hx : ‖x‖ = 0
    · simp [hx, g_c, Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    · rw [dite_eq_right hx]; dsimp only [g_c]; rw [Complex.ofReal_mul]; ring
  have hc_eq : (c : ℂ) * f v = ∫ x : E, φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ) else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f v := by
    rw [hgc_eq, integral_mul_const, integral_complex_ofReal]
  have hint_f := integrable_schwartz_mul_rpow_sphere_fn hdim1
    (neg_one_mem_Ioo_neg_finrank hdim) hf_cont φ
  have hint_fv : Integrable (fun x : E ↦ φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ) else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f v) volume :=
    hgc_eq ▸ hg_c_int.ofReal.mul_const (f v)
  have hdiff_int : -(c : ℂ) * f v = ∫ x : E, φ x *
      if hx : ‖x‖ = 0 then (0 : ℂ)
      else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) *
        (f ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ - f v) := by
    calc -(c : ℂ) * f v
      _ = (∫ x : E, φ x * if hx : ‖x‖ = 0 then (0 : ℂ)
            else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩) -
          ∫ x : E, φ x * if hx : ‖x‖ = 0 then (0 : ℂ) else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * f v := by
        rw [hzero φ, ← hc_eq, zero_sub, neg_mul]
      _ = _ := by
        rw [← integral_sub hint_f hint_fv]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : ‖x‖ = 0
        · simp [hx]
        · dsimp only; rw [dite_eq_right hx, dite_eq_right hx, dite_eq_right hx]; ring
  have hnorm_le : c * ‖f v‖ ≤ c * (‖f v‖ / 2) := by
    have hnorm_lhs : ‖-(c : ℂ) * f v‖ = c * ‖f v‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hnorm_int : ‖∫ x : E, φ x * if hx : ‖x‖ = 0 then (0 : ℂ)
          else ((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) *
            (f ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ - f v)‖ ≤
        ∫ x : E, g_c x * (‖f v‖ / 2) := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hg_c_int.mul_const (‖f v‖ / 2)) (ae_of_all _ fun x ↦ ?_))
      dsimp only; rw [hφ_apply]
      by_cases hx : x ∈ ball v.1 δ
      · have hx_ne := (hball_nz x hx).1
        have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
        have hdist : dist (⟨x, hx_ne⟩ : ({0}ᶜ : Set E)) ⟨v.1, hv_ne⟩ < δ₀ :=
          (mem_ball.mp hx).trans_le (min_le_left _ _)
        have hdiff_le : ‖f (θ_sub ⟨x, hx_ne⟩) - f v‖ ≤ ‖f v‖ / 2 := by
          have hb := (hball hdist).le; rwa [hv₀, dist_eq_norm] at hb
        rw [dite_eq_right hnx]
        calc ‖(χ x : ℂ) * (((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * (f (θ_sub ⟨x, hx_ne⟩) - f v))‖
          _ = χ x * ‖x‖ ^ (-1 : ℝ) * ‖f (θ_sub ⟨x, hx_ne⟩) - f v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
              mul_assoc]
          _ ≤ g_c x * (‖f v‖ / 2) :=
            mul_le_mul_of_nonneg_left hdiff_le
              (mul_nonneg χ.nonneg (Real.rpow_nonneg (norm_nonneg x) _))
      · rw [hχ_zero_out x hx, Complex.ofReal_zero, zero_mul, norm_zero]
        dsimp only [g_c]; rw [hχ_zero_out x hx, zero_mul, zero_mul]
    rw [← hnorm_lhs, hdiff_int]; exact hnorm_int.trans_eq (integral_mul_const _ _)
  nlinarith

end SmoothSphericalParseval

end Convex
