module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.FieldApproximation
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.WeakStarLimits

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth-Initial-Datum Weak Cauchy Existence via Regularized Velocity Limits

Establishes Step 1 of Cauchy existence for the DiPerna–Lions continuity equation
$\partial_t u + \mathrm{div}_x(b u) = 0$ on $(0, T) \times \mathbb{R}^d$ under a Sobolev velocity
field $(b, Db)$ with spatial linear growth and bounded spatial divergence
$\mathrm{div}_x b \in L^1((0, T); L^\infty(\mathbb{R}^d))$, for arbitrary smooth compactly
supported initial data $u_0 \in C_c^\infty(\mathbb{R}^d)$:

1. **Smooth Cauchy weak upgrade** (`smooth_cauchy_weak_continuity`): for any smooth compactly
   supported solution $u$ of the interior weak continuity equation on $(0, T) \times \mathbb{R}^d$
   with $u(0, \cdot) = u_0$, smooth step-cutoff testing near $t = 0$ upgrades the weak identity to
   test functions $\varphi \in C_c^\infty((-\infty, T) \times \mathbb{R}^d)$ with initial trace term
   $-\int_{\mathbb{R}^d} u_0(x)\,\varphi(0, x)\,dx$.
2. **Spacetime weak-limit $L^q$ transfer** (`ae_eLpNorm_le_of_weak_limit`): uniform a.e.-$t$
   spatial $L^q(\mathbb{R}^d)$ bounds ($1 \le q \le \infty$) pass to spacetime $L^1$-weak-star
   limits via truncated extremal dual test functions and Young's inequality.
3. **Cauchy weak existence for smooth initial data**
   (`exists_cauchy_weak_continuity_solution_of_smooth_init`): combines the regularized velocity
   fields $(B_k, D_k)$ from `FieldApproximation`, smooth characteristic solutions $u_k$ from
   `SmoothFlow`, and weak-star sequential compactness from `WeakStarLimits` to produce a
   measurable weak Cauchy solution $u$ with uniform exponential $L^q$ bounds ($1 \le q \le \infty$).

## Main declarations

- `MeasureTheory.ContinuityTransportProof.smooth_cauchy_weak_continuity`: upgrades smooth interior
  weak continuity solutions to the weak Cauchy continuity identity on
  $(-\infty, T) \times \mathbb{R}^d$.
- `MeasureTheory.ContinuityTransportProof.ae_eLpNorm_le_of_weak_limit`: transfers uniform spatial
  $L^q$ bounds ($1 \le q \le \infty$) across spacetime weak-star limits.
- `MeasureTheory.ContinuityTransportProof.exists_cauchy_weak_continuity_solution_of_smooth_init`:
  existence of a weak Cauchy continuity solution with uniform exponential $L^q$ bounds for smooth
  compactly supported initial data $u_0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace RealInnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Smooth Cauchy Weak Continuity Upgrade -/

section SmoothCauchyUpgrade

private lemma testFunction_deriv_fst_cont_and_zero {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn U φ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) ∧
    (∀ q : ℝ × EuclideanSpace ℝ (Fin d), q ∉ tsupport φ → deriv (fun s ↦ φ (s, q.2)) q.1 = 0) := by
  have heq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      deriv (fun s ↦ φ (s, q.2)) q.1 =
        fderiv ℝ φ q ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := fun q ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (((hφ.1.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.1 h1).deriv
  refine ⟨?_, fun q hq ↦ ?_⟩
  · simp_rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      (hφ.1.continuous_fderiv (by simp))
  · have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 := by
      have hpre : (fun s : ℝ ↦ (s, q.2)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 q.1 :=
        (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      filter_upwards [hpre] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    simpa using hev.deriv_eq

private lemma testFunction_fderiv_snd_cont_and_zero {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn U φ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) ∧
    (∀ q : ℝ × EuclideanSpace ℝ (Fin d), q ∉ tsupport φ →
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 = 0) := by
  have heq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 =
        (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := fun q ↦ by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (q.1, x))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    exact ((hφ.1.differentiable (by simp) q).hasFDerivAt.comp q.2 h1).fderiv
  refine ⟨?_, fun q hq ↦ ?_⟩
  · simp_rw [heq]
    have hcomp : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ ↦
        L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous
    exact hcomp.comp (hφ.1.continuous_fderiv (by simp))
  · have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (q.1, x)) =ᶠ[𝓝 q.2] 0 := by
      have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (q.1, x)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 q.2 :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
      filter_upwards [hpre] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    simpa using hev.fderiv_eq

private def temporalStepCutoff (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  ((Set.Ici (2 * δ)).indicator (fun _ : ℝ ↦ (1 : ℝ))) ⋆[
    (ContinuousLinearMap.lsmul ℝ ℝ).flip, (volume : Measure ℝ)]
    (mollifierBump (E := ℝ) δ hδ).normed volume

private lemma temporalStepCutoff_properties {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (temporalStepCutoff δ hδ) ∧
    (∀ t, 0 ≤ temporalStepCutoff δ hδ t) ∧
    (∀ t, temporalStepCutoff δ hδ t ≤ 1) ∧
    (∀ t ≤ δ, temporalStepCutoff δ hδ t = 0) ∧
    (∀ t ≥ 3 * δ, temporalStepCutoff δ hδ t = 1) ∧
    (∀ t, 0 ≤ t → deriv (temporalStepCutoff δ hδ) t =
      (mollifierBump (E := ℝ) δ hδ).normed volume (t - 2 * δ)) := by
  let ρ : ℝ → ℝ := (mollifierBump (E := ℝ) δ hδ).normed volume
  let H : ℝ → ℝ := (Set.Ici (2 * δ)).indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (mollifierBump (E := ℝ) δ hδ).contDiff_normed
  have hρ_cs : HasCompactSupport ρ := (mollifierBump (E := ℝ) δ hδ).hasCompactSupport_normed
  have hρ_nn : ∀ r, 0 ≤ ρ r := fun r ↦ (mollifierBump (E := ℝ) δ hδ).nonneg_normed r
  have hρ_int : Integrable ρ volume := (mollifierBump (E := ℝ) δ hδ).integrable_normed
  have hρ_one : ∫ r, ρ r = 1 := (mollifierBump (E := ℝ) δ hδ).integral_normed
  have hρ_zero : ∀ r, δ ≤ |r| → ρ r = 0 := fun r hr ↦ by
    have hnot : r ∉ Function.support ρ := by
      rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
        mollifierBump_rOut]
      exact not_lt.mpr hr
    exact Function.notMem_support.mp hnot
  have hH_loc : LocallyIntegrable H volume := by
    refine ( locallyIntegrable_const (1 : ℝ) ).indicator measurableSet_Ici
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (temporalStepCutoff δ hδ) :=
    hρ_cs.contDiff_convolution_right _ hH_loc hρ_cd
  have happly : ∀ t, temporalStepCutoff δ hδ t = ∫ s, ρ (t - s) * H s := fun t ↦ by
    simp only [temporalStepCutoff, MeasureTheory.convolution_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rfl
  have hshift_int : ∀ t, Integrable (fun s : ℝ ↦ ρ (t - s)) volume := fun t ↦
    hρ_int.comp_sub_left t
  have hshift_one : ∀ t, ∫ s, ρ (t - s) = 1 := fun t ↦ by
    rw [integral_sub_left_eq_self, hρ_one]
  refine ⟨hcd, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [happly t]
    exact integral_nonneg fun s ↦ mul_nonneg (hρ_nn (t - s))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
  · intro t
    rw [happly t, ← hshift_one t]
    refine integral_mono ?_ (hshift_int t) fun s ↦ ?_
    · refine (hshift_int t).mono'
        (((hρ_cd.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
          (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable)
        (ae_of_all _ fun s ↦ ?_)
      by_cases hs : 2 * δ ≤ s
      · simp [H, hs, abs_of_nonneg (hρ_nn _)]
      · simp [H, hs, hρ_nn]
    · by_cases hs : 2 * δ ≤ s
      · simp [H, hs]
      · simp [H, hs, hρ_nn]
  · intro t ht
    rw [happly t]
    refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
    change ρ (t - s) * H s = 0
    by_cases hs : 2 * δ ≤ s
    · have hge : δ ≤ |t - s| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [hρ_zero (t - s) hge, zero_mul]
    · simp [H, hs]
  · intro t ht
    rw [happly t, ← hshift_one t]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change ρ (t - s) * H s = ρ (t - s)
    by_cases hs : 2 * δ ≤ s
    · simp [H, hs]
    · have hge : δ ≤ |t - s| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [hρ_zero (t - s) hge]; simp
  · intro t ht
    have heq_nhds : temporalStepCutoff δ hδ =ᶠ[𝓝 t]
        fun u ↦ ∫ s in (0 : ℝ)..u, ρ (s - 2 * δ) := by
      have hmem : Set.Ioi (-δ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
      filter_upwards [hmem] with u hu
      have hu_lt : -δ < u := hu
      rw [happly u]
      have hae : (fun s ↦ ρ (u - s) * H s) =ᵐ[volume]
          (Set.Ioc (2 * δ) (u + 2 * δ)).indicator (fun r ↦ ρ (u - r)) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * δ))] with s hs_ne
        by_cases hs1 : 2 * δ ≤ s
        · have hs_gt : 2 * δ < s := lt_of_le_of_ne hs1 (Ne.symm hs_ne)
          have hH1 : H s = 1 := Set.indicator_of_mem (Set.mem_Ici.mpr hs1) _
          by_cases hs2 : s ≤ u + 2 * δ
          · rw [hH1, mul_one, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs_gt, hs2⟩)]
          · push Not at hs2
            have hge : δ ≤ |u - s| := by rw [abs_of_neg (by linarith)]; linarith
            rw [hρ_zero (u - s) hge, zero_mul,
              Set.indicator_of_notMem (fun h ↦ hs2.not_ge (Set.mem_Ioc.mp h).2)]
        · have hlt : s < 2 * δ := not_le.mp hs1
          simp [H, hs1, hlt.not_gt]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc]
      rcases le_or_gt u 0 with hu0 | hu0
      · rw [Set.Ioc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
        symm
        rw [intervalIntegral.integral_of_ge hu0, neg_eq_zero]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hρ_zero (r - 2 * δ) ?_
        rw [abs_of_neg (by linarith [hr.2])]; linarith [hr.2]
      · rw [← intervalIntegral.integral_of_le (by linarith : 2 * δ ≤ u + 2 * δ)]
        have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ ρ (x - 2 * δ)) (u + 2 * δ)
          (a := 2 * δ) (b := u + 2 * δ)
        have hcongr : (∫ x in (2 * δ)..(u + 2 * δ), ρ (u + 2 * δ - x - 2 * δ)) =
            ∫ s in (2 * δ)..(u + 2 * δ), ρ (u - s) :=
          intervalIntegral.integral_congr fun s _ ↦ by ring_nf
        rw [← hcongr, hsub, show u + 2 * δ - (u + 2 * δ) = 0 by ring,
          show u + 2 * δ - 2 * δ = u by ring]
    have hcont_shift : Continuous (fun s : ℝ ↦ ρ (s - 2 * δ)) :=
      hρ_cd.continuous.comp (continuous_id.sub continuous_const)
    exact ((intervalIntegral.integral_hasDerivAt_right (hcont_shift.intervalIntegrable 0 t)
      (hcont_shift.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont_shift.continuousAt).congr_of_eventuallyEq heq_nhds).deriv

/-- **Smooth Cauchy weak continuity upgrade**: if $u, B$ are smooth on
$\mathbb{R} \times \mathbb{R}^d$, $u(0, \cdot) = u_0$, and $u$ satisfies the interior weak
continuity equation on $(0, T) \times \mathbb{R}^d$, then $u$ satisfies the weak Cauchy continuity
equation against every test function $\varphi \in C_c^\infty((-\infty, T) \times \mathbb{R}^d)$
with initial trace $-\int_{\mathbb{R}^d} u_0(x)\,\varphi(0, x)\,dx$. -/
theorem smooth_cauchy_weak_continuity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu0 : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x = u₀ x)
    (hweak_int : ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) ψ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ ψ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ ψ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))) = 0)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))
      (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))) =
      -∫ x : EuclideanSpace ℝ (Fin d), u₀ x * φ (0, x) := by
  obtain ⟨hdt_cont, hdt_zero⟩ := testFunction_deriv_fst_cont_and_zero hφ
  obtain ⟨hdx_cont, hdx_zero⟩ := testFunction_fderiv_snd_cont_and_zero hφ
  set F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2)
  have hF_cont : Continuous F := by
    refine (hu_cd.continuous.mul hdt_cont).add ?_
    exact hdx_cont.clm_apply (hu_cd.continuous.smul hB_cd.continuous)
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦ ?_
    by_contra hnot
    exact hq (by simp [F, hdt_zero q hnot, hdx_zero q hnot])
  have hF_int : IntegrableOn F (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    (hF_cont.integrable_of_hasCompactSupport hF_cs).integrableOn
  refine ⟨hF_int, ?_⟩
  set Kx : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hKx : IsCompact Kx := hφ.2.1.image continuous_snd
  set G : ℝ → ℝ := fun t ↦ ∫ x : EuclideanSpace ℝ (Fin d), u t x * φ (t, x)
  have hG_eq : ∀ t : ℝ, G t = ∫ x in Kx, u t x * φ (t, x) := fun t ↦ by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : (t, x) ∉ tsupport φ := fun hm ↦ hx ⟨(t, x), hm, rfl⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hG_cont : Continuous G := by
    have hfn : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 * φ q) :=
      hu_cd.continuous.mul hφ.1.continuous
    have hbc : Continuous (fun t : ℝ ↦ ∫ x in Kx, u t x * φ (t, x)) :=
      (ContDiff.parametric_integral (μ := volume) hKx Subset.rfl hKx.measure_lt_top.ne
        (f := fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ u t x * φ (t, x))
        ((contDiff_zero (𝕜 := ℝ)).mpr hfn)).continuous
    exact hbc.congr fun t ↦ (hG_eq t).symm
  have hG0 : G 0 = ∫ x : EuclideanSpace ℝ (Fin d), u₀ x * φ (0, x) := by
    dsimp only [G]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change u 0 x * φ (0, x) = u₀ x * φ (0, x)
    rw [hu0 x]
  let δ : ℕ → ℝ := fun m ↦ min (T / 4) (mollifierScale m)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ lt_min (by positivity) (mollifierScale_pos m)
  have hδ_lt : ∀ m, 3 * δ m < T := fun m ↦ by
    have hle : δ m ≤ T / 4 := min_le_left _ _
    linarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hδ_pos m).le) (fun m ↦ min_le_right _ _) tendsto_mollifierScale
  let α : ℕ → ℝ → ℝ := fun m ↦ temporalStepCutoff (δ m) (hδ_pos m)
  let ρ : ℕ → ℝ → ℝ := fun m ↦ (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).normed volume
  have hα_props : ∀ m,
      ContDiff ℝ (⊤ : ℕ∞) (α m) ∧ (∀ t, 0 ≤ α m t) ∧ (∀ t, α m t ≤ 1) ∧
      (∀ t ≤ δ m, α m t = 0) ∧ (∀ t ≥ 3 * δ m, α m t = 1) ∧
      (∀ t, 0 ≤ t → deriv (α m) t = ρ m (t - 2 * δ m)) :=
    fun m ↦ temporalStepCutoff_properties (hδ_pos m)
  have hident : ∀ m : ℕ,
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ, α m q.1 * F q) +
        (∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t) = 0 := fun m ↦ by
    obtain ⟨hα_cd, _, _, hα_zero, _, hα_deriv⟩ := hα_props m
    set ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ α m q.1 * φ q
    have hψ_test : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) ψ := by
      refine ⟨(hα_cd.comp contDiff_fst).mul hφ.1, ?_, ?_⟩
      · exact HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦
          subset_tsupport φ (right_ne_zero_of_mul hq)
      · have hsub : tsupport ψ ⊆ Set.Ici (δ m) ×ˢ Set.univ ∩ tsupport φ := by
          refine subset_inter ?_ tsupport_mul_subset_right
          refine closure_minimal (fun q hq ↦ ?_) (isClosed_Ici.prod isClosed_univ)
          refine ⟨?_, trivial⟩
          by_contra hlt
          exact left_ne_zero_of_mul hq (hα_zero q.1 (not_le.mp hlt).le)
        intro q hq
        obtain ⟨⟨hq1, _⟩, hq2⟩ := hsub hq
        exact ⟨⟨lt_of_lt_of_le (hδ_pos m) hq1, (hφ.2.2 hq2).1⟩, trivial⟩
    have hzero := (hweak_int ψ hψ_test).2
    have hpt : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), q.1 ∈ Set.Ioo 0 T →
        u q.1 q.2 * deriv (fun s ↦ ψ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2) =
          α m q.1 * F q + ρ m (q.1 - 2 * δ m) * (u q.1 q.2 * φ q) := fun q hq1 ↦ by
      have hα_d : DifferentiableAt ℝ (α m) q.1 := (hα_cd.differentiable (by simp)) q.1
      have hφ_s : DifferentiableAt ℝ (fun s ↦ φ (s, q.2)) q.1 :=
        ((hφ.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).differentiableAt
      have hdt_ψ : deriv (fun s ↦ ψ (s, q.2)) q.1 =
          deriv (α m) q.1 * φ q + α m q.1 * deriv (fun s ↦ φ (s, q.2)) q.1 :=
        deriv_mul hα_d hφ_s
      have hdx_ψ : fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2 =
          α m q.1 • fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 :=
        fderiv_const_mul (((hφ.1.differentiable (by simp) q).hasFDerivAt.comp q.2
          ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).differentiableAt) (α m q.1)
      rw [hdt_ψ, hdx_ψ, hα_deriv q.1 hq1.1.le, smul_apply, smul_eq_mul]
      dsimp only [F]
      ring
    have hint1 : IntegrableOn (fun q ↦ α m q.1 * F q) (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      refine hF_int.norm.mono'
        (((hα_cd.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
          hF_int.aestronglyMeasurable) ?_
      filter_upwards with q
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((hα_props m).2.1 q.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hα_props m).2.2.1 q.1)
    have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ m) :=
      (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).contDiff_normed
    have hint2_full : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ρ m (q.1 - 2 * δ m) * (u q.1 q.2 * φ q)) volume := by
      refine (((hρ_cd.continuous.comp (continuous_fst.sub continuous_const)).mul
        (hu_cd.continuous.mul hφ.1.continuous)).integrable_of_hasCompactSupport ?_)
      exact HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦
        subset_tsupport φ (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
    have hint2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ρ m (q.1 - 2 * δ m) * (u q.1 q.2 * φ q)) (Set.Ioo 0 T ×ˢ Set.univ) volume :=
      hint2_full.integrableOn
    have hcongr : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ ψ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))) =
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ, α m q.1 * F q) +
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ, ρ m (q.1 - 2 * δ m) * (u q.1 q.2 * φ q) := by
      rw [← integral_add hint1 hint2]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ hpt q hq.1
    have hfub : (∫ q in Set.Ioo 0 T ×ˢ Set.univ, ρ m (q.1 - 2 * δ m) * (u q.1 q.2 * φ q)) =
        ∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
        integral_prod _ (by
          rwa [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod])]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      exact integral_const_mul (ρ m (t - 2 * δ m)) (fun x ↦ u t x * φ (t, x))
    rw [hcongr, hfub] at hzero
    exact hzero
  have hlim1 : Tendsto (fun m ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ, α m q.1 * F q) atTop
      (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, F q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖F q‖) ?_ hF_int.norm ?_ ?_
    · intro m
      exact (((hα_props m).1.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
        hF_int.aestronglyMeasurable
    · intro m
      filter_upwards with q
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((hα_props m).2.1 q.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hα_props m).2.2.1 q.1)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      have h3δ : Tendsto (fun m ↦ 3 * δ m) atTop (𝓝 0) := by
        simpa using hδ_tendsto.const_mul 3
      have hev : (fun _ : ℕ ↦ F q) =ᶠ[atTop] fun m ↦ α m q.1 * F q := by
        filter_upwards [(tendsto_order.1 h3δ).2 q.1 hq.1.1] with m hm
        rw [(hα_props m).2.2.2.2.1 q.1 hm.le, one_mul]
      exact tendsto_const_nhds.congr' hev
  have hlim2 : Tendsto (fun m ↦ ∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t) atTop (𝓝 (G 0)) := by
    have hfull : ∀ m : ℕ, (∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t) =
        ∫ r : ℝ, ρ m r * G (r + 2 * δ m) := fun m ↦ by
      have hset : (∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t) =
          ∫ t : ℝ, ρ m (t - 2 * δ m) * G t := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        have hout : δ m ≤ |t - 2 * δ m| := by
          by_contra hlt; push Not at hlt
          rw [abs_lt] at hlt
          exact ht ⟨by linarith [hδ_pos m], by linarith [hδ_lt m]⟩
        have hnot : t - 2 * δ m ∉ Function.support (ρ m) := by
          rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
            mollifierBump_rOut]
          exact not_lt.mpr hout
        rw [Function.notMem_support.mp hnot, zero_mul]
      rw [hset]
      have hshift := integral_sub_right_eq_self (μ := volume)
        (fun r : ℝ ↦ ρ m r * G (r + 2 * δ m)) (2 * δ m)
      have heq_f : (fun t : ℝ ↦ ρ m (t - 2 * δ m) * G (t - 2 * δ m + 2 * δ m)) =
          fun t : ℝ ↦ ρ m (t - 2 * δ m) * G t :=
        funext fun t ↦ by rw [sub_add_cancel]
      rwa [heq_f] at hshift
    simp_rw [hfull]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
      Metric.continuousAt_iff.mp hG_cont.continuousAt (ε / 2) (half_pos hε)
    have h3δ : Tendsto (fun m ↦ 3 * δ m) atTop (𝓝 0) := by
      simpa using hδ_tendsto.const_mul 3
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 h3δ).2 r₀ hr₀_pos)
    refine ⟨N, fun m hm ↦ ?_⟩
    have h3m : 3 * δ m < r₀ := hN m hm
    have hρ_int : Integrable (ρ m) volume :=
      (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).integrable_normed
    have hρ_one : ∫ r, ρ m r = 1 :=
      (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).integral_normed
    have hρ_nn : ∀ r, 0 ≤ ρ m r :=
      fun r ↦ (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).nonneg_normed r
    have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ m) :=
      (mollifierBump (E := ℝ) (δ m) (hδ_pos m)).contDiff_normed
    have hprod_int : Integrable (fun r : ℝ ↦ ρ m r * G (r + 2 * δ m)) volume := by
      refine ((hρ_cd.continuous.mul
        (hG_cont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport ?_)
      exact ((mollifierBump (E := ℝ) (δ m) (hδ_pos m)).hasCompactSupport_normed).mul_right
    have hdiff_eq : (∫ r : ℝ, ρ m r * G (r + 2 * δ m)) - G 0 =
        ∫ r : ℝ, ρ m r * (G (r + 2 * δ m) - G 0) := by
      have hc : G 0 = ∫ r : ℝ, ρ m r * G 0 := by rw [integral_mul_const, hρ_one, one_mul]
      conv_lhs => rw [hc]
      rw [← integral_sub hprod_int (hρ_int.mul_const (G 0))]
      exact integral_congr_ae (ae_of_all _ fun r ↦ (mul_sub (ρ m r) _ _).symm)
    rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
    have hpt_bound : ∀ r : ℝ, ‖ρ m r * (G (r + 2 * δ m) - G 0)‖ ≤ ρ m r * (ε / 2) := fun r ↦ by
      by_cases hr_supp : |r| < δ m
      · have hdist : dist (r + 2 * δ m) 0 < r₀ := by
          rw [Real.dist_eq, sub_zero]
          rw [abs_lt] at hr_supp ⊢
          exact ⟨by linarith [hδ_pos m, hr₀_pos], by linarith⟩
        have hG_lt : |G (r + 2 * δ m) - G 0| ≤ ε / 2 := (hr₀ hdist).le
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ_nn r), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hG_lt (hρ_nn r)
      · have hnot : r ∉ Function.support (ρ m) := by
          rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
            mollifierBump_rOut]
          exact hr_supp
        rw [Function.notMem_support.mp hnot, zero_mul, norm_zero, zero_mul]
    have hsub_int : Integrable (fun r : ℝ ↦ ρ m r * (G (r + 2 * δ m) - G 0)) volume :=
      (hprod_int.sub (hρ_int.mul_const (G 0))).congr (ae_of_all _ fun r ↦ (mul_sub _ _ _).symm)
    have hle : ‖∫ r : ℝ, ρ m r * (G (r + 2 * δ m) - G 0)‖ ≤ ε / 2 := by
      calc ‖∫ r : ℝ, ρ m r * (G (r + 2 * δ m) - G 0)‖
          ≤ ∫ r : ℝ, ‖ρ m r * (G (r + 2 * δ m) - G 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r : ℝ, ρ m r * (ε / 2) :=
            integral_mono hsub_int.norm (hρ_int.mul_const (ε / 2)) hpt_bound
        _ = (∫ r : ℝ, ρ m r) * (ε / 2) := integral_mul_const _ _
        _ = ε / 2 := by rw [hρ_one, one_mul]
    linarith
  -- Combine `hident`, `hlim1`, and `hlim2` by uniqueness of limits!
  have hsum_lim : Tendsto (fun m ↦
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ, α m q.1 * F q) +
        (∫ t in Set.Ioo 0 T, ρ m (t - 2 * δ m) * G t)) atTop
      (𝓝 ((∫ q in Set.Ioo 0 T ×ˢ Set.univ, F q) + G 0)) :=
    hlim1.add hlim2
  have hsum_zero : (∫ q in Set.Ioo 0 T ×ˢ Set.univ, F q) + G 0 = 0 :=
    tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun m ↦ (hident m).symm)
  rw [← hG0]
  linarith

end SmoothCauchyUpgrade

/-! ### Section 2: Spacetime Weak-Limit $L^q$ Norm Transfer -/

section WeakLimitLqTransfer

private def realSign (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

private lemma measurable_realSign : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

private lemma abs_realSign_le_one (s : ℝ) : |realSign s| ≤ 1 := by
  unfold realSign
  split_ifs <;> norm_num

private lemma mul_realSign_rpow_eq_abs_rpow (s : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    s * (realSign s * |s| ^ (r - 1)) = |s| ^ r := by
  have hmul : s * realSign s = |s| := by
    unfold realSign
    rcases lt_trichotomy 0 s with hpos | rfl | hneg
    · rw [ite_eq_left_iff.2 fun h ↦ (h hpos).elim, mul_one, abs_of_pos hpos]
    · simp
    · rw [ite_eq_right_iff.2 fun h ↦ (not_lt.2 hneg.le h).elim,
        ite_eq_left_iff.2 fun h ↦ (h hneg).elim, mul_neg_one, abs_of_neg hneg]
  calc s * (realSign s * |s| ^ (r - 1))
      = |s| * |s| ^ (r - 1) := by rw [← mul_assoc, hmul]
    _ = |s| ^ r := by
      rcases eq_or_lt_of_le (abs_nonneg s) with h0 | hpos
      · rw [← h0, zero_mul, Real.zero_rpow (by linarith : r ≠ 0)]
      · calc |s| * |s| ^ (r - 1)
            = |s| ^ (1 : ℝ) * |s| ^ (r - 1) := by rw [Real.rpow_one]
          _ = |s| ^ r := by rw [← Real.rpow_add hpos, add_sub_cancel]

private lemma norm_realSign_mul_rpow_le {s M : ℝ} (hs : |s| ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    ‖realSign s * |s| ^ (r - 1)‖ ≤ max M 0 ^ (r - 1) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) (r - 1))]
  calc |realSign s| * |s| ^ (r - 1)
      ≤ 1 * (max M 0) ^ (r - 1) :=
        mul_le_mul (abs_realSign_le_one s)
          (Real.rpow_le_rpow (abs_nonneg s) (hs.trans (le_max_left M 0)) (by linarith))
          (Real.rpow_nonneg (abs_nonneg s) _) zero_le_one
    _ = max M 0 ^ (r - 1) := one_mul _

/-- **Uniform spatial $L^q$ norm transfer across spacetime $L^1$-weak-star limits**:
if $u_j \to w$ against all $g \in L^1((0, T) \times \mathbb{R}^d)$, $w$ is bounded in
$L^\infty((0, T); L^\infty(\mathbb{R}^d))$, and $\lVert u_j(t) \rVert_{L^q} \le M_q$ for all $j$
and $t \in (0, T)$, then $\lVert w(t) \rVert_{L^q} \le M_q$ for a.e. $t \in (0, T)$, for every
$1 \le q \le \infty$. -/
theorem ae_eLpNorm_le_of_weak_limit {d : ℕ} {T : ℝ}
    {M₀ Mq : ℝ} (hMq : 0 ≤ Mq)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ j, Measurable (Function.uncurry (u j)))
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable (Function.uncurry w))
    (hw_top : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), eLpNorm (w t) ⊤ volume ≤ ENNReal.ofReal M₀)
    (hweak : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume →
      Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ, u j q.1 q.2 * g q)
        atTop (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, w q.1 q.2 * g q)))
    {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hu_q : ∀ j, ∀ t ∈ Set.Ioo 0 T, eLpNorm (u j t) q volume ≤ ENNReal.ofReal Mq) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), eLpNorm (w t) q volume ≤ ENNReal.ofReal Mq := by
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 T ×ˢ Set.univ)
  have hμ_eq : μ = (volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    volume_prod_restrict_Ioo_univ T
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo 0 T) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  -- Pointwise a.e. spacetime bound `|w q.1 q.2| ≤ M` on `μ` from `hw_top`.
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hw_ae_M : ∀ᵐ q ∂μ, |w q.1 q.2| ≤ M := by
    rw [hμ_eq]
    have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |w q.1 q.2| ≤ M} :=
      measurableSet_le hw_meas.norm measurable_const
    rw [Measure.ae_prod_iff_ae_ae hmset]
    filter_upwards [hw_top] with t ht
    have hsm : AEStronglyMeasurable (w t) volume :=
      (hw_meas.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm] at ht
    filter_upwards [eNorm_ae_le_eLpNormEssSup (w t) volume] with x hx
    have hle : ‖w t x‖ₑ ≤ ENNReal.ofReal M :=
      hx.trans (ht.trans (ENNReal.ofReal_le_ofReal (le_max_left M₀ 0)))
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM_nn] at hle
  -- Case 1: `q = ⊤`.
  by_cases hq_top : q = ⊤
  · subst hq_top
    -- Prove `|w| ≤ Mq` a.e. on `Ioo 0 T ×ˢ closedBall 0 N` via `ae_le_of_forall_setIntegral_le`.
    have hball_ae : ∀ N : ℕ, ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin d)) N)), |w q.1 q.2| ≤ Mq := fun N ↦ by
      set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) N
      have hBm : MeasurableSet B := measurableSet_closedBall
      have hBfin : volume B < ⊤ := (isCompact_closedBall 0 N).measure_lt_top
      set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 T ×ˢ B
      have hSm : MeasurableSet S := measurableSet_Ioo.prod hBm
      have hSfin : volume S < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hvol_Ioo hBfin
      have hw_int_S : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |w q.1 q.2|)
          (volume.restrict S) := by
        refine (integrableOn_const hSfin.ne (C := M)).mono'
          (continuous_abs.measurable.comp hw_meas).aestronglyMeasurable ?_
        have hsub : volume.restrict S ≤ μ :=
          Measure.restrict_mono (Set.prod_mono Subset.rfl (Set.subset_univ B)) le_rfl
        filter_upwards [ae_mono hsub hw_ae_M] with q hq
        rw [Real.norm_eq_abs, abs_abs]; exact hq
      have hconst_int_S : Integrable (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ Mq)
          (volume.restrict S) :=
        integrableOn_const hSfin.ne
      refine ae_le_of_forall_setIntegral_le hw_int_S hconst_int_S fun E hEm _ ↦ ?_
      -- Test `hweak` with `g(q) := (E ∩ S).indicator (fun q ↦ realSign (w q.1 q.2)) q`.
      set ES : Set (ℝ × EuclideanSpace ℝ (Fin d)) := E ∩ S
      have hESm : MeasurableSet ES := hEm.inter hSm
      have hES_sub : ES ⊆ Set.Ioo 0 T ×ˢ Set.univ :=
        Set.inter_subset_right.trans (Set.prod_mono Subset.rfl (Set.subset_univ B))
      have hES_fin : volume ES < ⊤ := (measure_mono Set.inter_subset_right).trans_lt hSfin
      let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
        ES.indicator (fun q ↦ realSign (w q.1 q.2))
      have hg_int_full : Integrable g volume := by
        rw [integrable_indicator_iff hESm]
        exact (integrableOn_const hES_fin.ne (C := (1 : ℝ))).mono'
          (measurable_realSign.comp hw_meas).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact abs_realSign_le_one _)
      have hlim := hweak g hg_int_full.integrableOn
      have hrew_w : (∫ q in Set.Ioo 0 T ×ˢ Set.univ, w q.1 q.2 * g q) =
          ∫ q in E, |w q.1 q.2| ∂(volume.restrict S) := by
        rw [Measure.restrict_restrict hEm]
        have heq_ind : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 * g q) =
            ES.indicator (fun q ↦ |w q.1 q.2|) := funext fun q ↦ by
          by_cases hq : q ∈ ES
          · simp only [g, Set.indicator_of_mem hq]
            have h := mul_realSign_rpow_eq_abs_rpow (w q.1 q.2) le_rfl
            simpa using h
          · simp [g, hq]
        rw [heq_ind, setIntegral_indicator hESm, Set.inter_eq_right.2 hES_sub]
      have hbound_j : ∀ j : ℕ,
          (∫ q in Set.Ioo 0 T ×ˢ Set.univ, u j q.1 q.2 * g q) ≤
            ∫ _ in E, Mq ∂(volume.restrict S) := fun j ↦ by
        have huj_ae : ∀ᵐ q ∂(volume.restrict ES), |u j q.1 q.2| ≤ Mq := by
          have hsub_μ : volume.restrict ES ≤ μ := Measure.restrict_mono hES_sub le_rfl
          refine ae_mono hsub_μ ?_
          have hm_uj : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |u j q.1 q.2| ≤ Mq} :=
            measurableSet_le (hu_meas j).norm measurable_const
          change ∀ᵐ q ∂μ, |u j q.1 q.2| ≤ Mq
          rw [hμ_eq, Measure.ae_prod_iff_ae_ae hm_uj]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have huj_t := hu_q j t ht
          have hsm_uj : AEStronglyMeasurable (u j t) volume :=
            ((hu_meas j).comp measurable_prodMk_left).aestronglyMeasurable
          rw [eLpNorm_exponent_top hsm_uj] at huj_t
          filter_upwards [eNorm_ae_le_eLpNormEssSup (u j t) volume] with x hx
          have hle := hx.trans huj_t
          rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hMq] at hle
        have heq_j : (∫ q in Set.Ioo 0 T ×ˢ Set.univ, u j q.1 q.2 * g q) =
            ∫ q in ES, u j q.1 q.2 * realSign (w q.1 q.2) := by
          have hind : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u j q.1 q.2 * g q) =
              ES.indicator (fun q ↦ u j q.1 q.2 * realSign (w q.1 q.2)) := funext fun q ↦ by
            by_cases hq : q ∈ ES <;> simp [g, hq]
          rw [hind, setIntegral_indicator hESm, Set.inter_eq_right.2 hES_sub]
        have hint_uj : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            u j q.1 q.2 * realSign (w q.1 q.2)) ES volume := by
          refine (integrableOn_const hES_fin.ne (C := Mq)).mono'
            (((hu_meas j).mul (measurable_realSign.comp hw_meas)).aestronglyMeasurable) ?_
          filter_upwards [huj_ae] with q hq
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |u j q.1 q.2| * |realSign (w q.1 q.2)| ≤ Mq * 1 :=
                mul_le_mul hq (abs_realSign_le_one _) (abs_nonneg _) hMq
            _ = Mq := mul_one Mq
        rw [heq_j, Measure.restrict_restrict hEm]
        refine setIntegral_mono_ae_restrict hint_uj (integrableOn_const hES_fin.ne) ?_
        filter_upwards [huj_ae] with q hq
        calc u j q.1 q.2 * realSign (w q.1 q.2)
            ≤ |u j q.1 q.2 * realSign (w q.1 q.2)| := le_abs_self _
          _ = |u j q.1 q.2| * |realSign (w q.1 q.2)| := abs_mul _ _
          _ ≤ Mq * 1 := mul_le_mul hq (abs_realSign_le_one _) (abs_nonneg _) hMq
          _ = Mq := mul_one Mq
      rw [hrew_w] at hlim
      exact le_of_tendsto hlim (Eventually.of_forall hbound_j)
    -- Union over `N : ℕ` covers `Ioo 0 T ×ˢ univ`, then slice via `ae_prod_iff_ae_ae`.
    have huniv : (⋃ N : ℕ, Set.Ioo 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) N) =
        Set.Ioo 0 T ×ˢ Set.univ := by
      ext q; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ⟨⌈‖q.2‖⌉₊, h1, Nat.le_ceil _⟩⟩
    have hae_all : ∀ᵐ q ∂μ, |w q.1 q.2| ≤ Mq := by
      change ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ), |w q.1 q.2| ≤ Mq
      rw [← huniv, ae_restrict_iUnion_iff]
      exact hball_ae
    have hm_wMq : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |w q.1 q.2| ≤ Mq} :=
      measurableSet_le hw_meas.norm measurable_const
    rw [hμ_eq, Measure.ae_prod_iff_ae_ae hm_wMq] at hae_all
    filter_upwards [hae_all] with t ht
    have hsm_wt : AEStronglyMeasurable (w t) volume :=
      (hw_meas.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm_wt]
    exact eLpNormEssSup_le_of_ae_bound (ht.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  -- Case 2: `1 ≤ q < ⊤`.
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set r : ℝ := q.toReal
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hq_top hq1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  -- For each `N : ℕ`, prove `∫_{closedBall 0 N} |w t x|^r dx ≤ Mq^r` for a.e. `t ∈ Ioo 0 T`.
  have hN_bound : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, |w t x| ^ r ≤ Mq ^ r := fun N ↦ by
    set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) N
    have hBm : MeasurableSet B := measurableSet_closedBall
    have hBfin : volume B < ⊤ := (isCompact_closedBall 0 N).measure_lt_top
    set FN : ℝ → ℝ := fun t ↦ ∫ x in B, |w t x| ^ r
    have hw_r_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |w q.1 q.2| ^ r)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict B)) := by
      have hfin_B : ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict B)) Set.univ < ⊤ := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top hvol_Ioo hBfin
      rw [← Measure.restrict_univ (μ := (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict B))]
      refine (integrableOn_const hfin_B.ne (C := M ^ r)).mono'
        ((hw_meas.norm.pow_const r).aestronglyMeasurable) ?_
      have hsub : ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict B)).restrict Set.univ ≤
          μ := by
        rw [Measure.restrict_univ, hμ_eq]
        exact Measure.prod_mono le_rfl Measure.restrict_le_self
      filter_upwards [ae_mono hsub hw_ae_M] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hq hr_pos.le
    refine ae_le_of_forall_setIntegral_le hw_r_int.integral_prod_left
      (integrableOn_const hvol_Ioo.ne) fun E hEm _ ↦ ?_
    set A : Set ℝ := E ∩ Set.Ioo 0 T
    have hAm : MeasurableSet A := hEm.inter measurableSet_Ioo
    have hAsub : A ⊆ Set.Ioo 0 T := Set.inter_subset_right
    have hAfin : volume A < ⊤ := (measure_mono hAsub).trans_lt hvol_Ioo
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        B.indicator (fun x ↦ realSign (w q.1 x) * |w q.1 x| ^ (r - 1)) q.2
    have hg_meas : Measurable g := by
      refine ((measurable_const.indicator hAm).comp measurable_fst).mul ?_
      have hpsi : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          realSign (w q.1 q.2) * |w q.1 q.2| ^ (r - 1)) :=
        (measurable_realSign.comp hw_meas).mul (hw_meas.norm.pow_const (r - 1))
      have heq_ind : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            B.indicator (fun x ↦ realSign (w q.1 x) * |w q.1 x| ^ (r - 1)) q.2) =
          (Set.univ ×ˢ B).indicator (fun q ↦ realSign (w q.1 q.2) * |w q.1 q.2| ^ (r - 1)) :=
        funext fun q ↦ by by_cases hq : q.2 ∈ B <;> simp [hq]
      rw [heq_ind]
      exact hpsi.indicator (MeasurableSet.univ.prod hBm)
    have hg_ae_bound : ∀ᵐ q ∂μ, ‖g q‖ ≤ M ^ (r - 1) := by
      filter_upwards [hw_ae_M] with q hq
      dsimp only [g]
      by_cases hA : q.1 ∈ A
      · by_cases hB : q.2 ∈ B
        · rw [Set.indicator_of_mem hA, one_mul, Set.indicator_of_mem hB]
          simpa [M, max_eq_left hM_nn] using norm_realSign_mul_rpow_le hq hr1
        · simp [hB, Real.rpow_nonneg hM_nn]
      · simp [hA, Real.rpow_nonneg hM_nn]
    have hg_int_μ : Integrable g μ := by
      have hAB_fin : μ (A ×ˢ B) < ⊤ := by
        rw [hμ_eq, Measure.prod_prod, Measure.restrict_apply hAm, Set.inter_eq_left.2 hAsub]
        exact ENNReal.mul_lt_top hAfin hBfin
      have hg_supp : ∀ q, g q = (A ×ˢ B).indicator g q := fun q ↦ by
        by_cases hq : q ∈ A ×ˢ B
        · rw [Set.indicator_of_mem hq]
        · rw [Set.indicator_of_notMem hq]
          by_cases h1 : q.1 ∈ A
          · simp [g, show q.2 ∉ B from fun hb ↦ hq ⟨h1, hb⟩]
          · simp [g, h1]
      rw [funext hg_supp, integrable_indicator_iff (hAm.prod hBm)]
      exact (integrableOn_const hAB_fin.ne (C := M ^ (r - 1))).mono' hg_meas.aestronglyMeasurable
        (ae_mono Measure.restrict_le_self hg_ae_bound)
    have hlim := hweak g hg_int_μ
    have hw_ind_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun _ ↦ (1 : ℝ)) q.1 * B.indicator (fun x ↦ |w q.1 x| ^ r) q.2) μ := by
      have heq_r : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            A.indicator (fun _ ↦ (1 : ℝ)) q.1 * B.indicator (fun x ↦ |w q.1 x| ^ r) q.2) =
          (A ×ˢ B).indicator (fun q ↦ |w q.1 q.2| ^ r) := funext fun q ↦ by
        by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;> simp [h1, h2]
      rw [hμ_eq, heq_r, integrable_indicator_iff (hAm.prod hBm), IntegrableOn,
        ← Measure.prod_restrict]
      exact hw_r_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hw_ind_eq : (∫ q, A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
          B.indicator (fun x ↦ |w q.1 x| ^ r) q.2 ∂μ) = ∫ t in A, FN t := by
      rw [hμ_eq, integral_prod _ (hμ_eq ▸ hw_ind_int), ← integral_indicator hAm]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦
        Set.indicator_of_notMem (fun hA ↦ ht (hAsub hA)) _]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      by_cases ht : t ∈ A
      · simp only [Set.indicator_of_mem ht, one_mul, integral_indicator hBm, FN]
      · simp [ht]
    have hrew_w : (∫ q in Set.Ioo 0 T ×ˢ Set.univ, w q.1 q.2 * g q) = ∫ t in A, FN t := by
      have hprod_eq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 * g q) =
          fun q ↦ A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
            B.indicator (fun x ↦ |w q.1 x| ^ r) q.2 := funext fun q ↦ by
        by_cases h1 : q.1 ∈ A
        · by_cases h2 : q.2 ∈ B
          · simp only [g, Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul]
            exact mul_realSign_rpow_eq_abs_rpow (w q.1 q.2) hr1
          · simp [g, h1, h2]
        · simp [g, h1]
      change ∫ q, w q.1 q.2 * g q ∂μ = ∫ t in A, FN t
      rw [hprod_eq, hw_ind_eq]
    rw [hrew_w] at hlim
    have huj_r_slice : ∀ j : ℕ, ∀ t ∈ Set.Ioo 0 T,
        Integrable (fun x ↦ |u j t x| ^ r) volume ∧
          (∫ x, |u j t x| ^ r) ≤ Mq ^ r := fun j t ht ↦ by
      have h := hu_q j t ht
      have hsm : AEStronglyMeasurable (u j t) volume :=
        ((hu_meas j).comp measurable_prodMk_left).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hsm] at h
      have hpow_le : (∫⁻ x, ‖u j t x‖ₑ ^ r) ≤ ENNReal.ofReal (Mq ^ r) := by
        have h1 : ((∫⁻ x, ‖u j t x‖ₑ ^ r) ^ (1 / r)) ^ r ≤ (ENNReal.ofReal Mq) ^ r :=
          ENNReal.rpow_le_rpow h hr_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hMq hr_pos.le] at h1
      have hint_x : Integrable (fun x ↦ |u j t x| ^ r) volume := by
        refine ⟨((((hu_meas j).comp measurable_prodMk_left).norm.pow_const r).aestronglyMeasurable),
          ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have heq_l : (∫⁻ x, ‖|u j t x| ^ r‖ₑ) = ∫⁻ x, ‖u j t x‖ₑ ^ r := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
        rw [heq_l]
        exact hpow_le.trans_lt ENNReal.ofReal_lt_top
      have hof : ENNReal.ofReal (∫ x, |u j t x| ^ r) ≤ ENNReal.ofReal (Mq ^ r) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        have heq_l : (∫⁻ x, ENNReal.ofReal (|u j t x| ^ r)) = ∫⁻ x, ‖u j t x‖ₑ ^ r := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
        rw [heq_l]; exact hpow_le
      exact ⟨hint_x, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hMq _)).1 hof⟩
    have huj_r_int : ∀ j : ℕ, Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r) μ := fun j ↦ by
      have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r) :=
        ((measurable_const.indicator hAm).comp measurable_fst).mul
          ((hu_meas j).norm.pow_const r)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, hμ_eq, lintegral_prod _ hm.eNorm.aemeasurable]
      have hslice : ∀ t ∈ Set.Ioo 0 T,
          ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) t * |u j t x| ^ r‖ₑ ≤ ENNReal.ofReal (Mq ^ r) :=
        fun t ht ↦ by
          by_cases htA : t ∈ A
          · simp only [Set.indicator_of_mem htA, one_mul]
            obtain ⟨hint_x, hle_x⟩ := huj_r_slice j t ht
            have heq_l : (∫⁻ x, ‖|u j t x| ^ r‖ₑ) = ENNReal.ofReal (∫ x, |u j t x| ^ r) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_x
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
              refine lintegral_congr fun x ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            rw [heq_l]
            exact ENNReal.ofReal_le_ofReal hle_x
          · simp [htA]
      calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) t * |u j t x| ^ r‖ₑ
          ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (Mq ^ r) :=
            setLIntegral_mono' measurableSet_Ioo hslice
        _ = ENNReal.ofReal (Mq ^ r) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_Ioo
    have huj_r_int_le : ∀ j : ℕ,
        (∫ q, A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r ∂μ) ≤
          ∫ _ in A, Mq ^ r := fun j ↦ by
      have hlhs : (∫ q, A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r ∂μ) =
          ∫ t in A, ∫ x, |u j t x| ^ r := by
        rw [hμ_eq, integral_prod _ (hμ_eq ▸ huj_r_int j), ← integral_indicator hAm]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦
          Set.indicator_of_notMem (fun hA ↦ ht (hAsub hA)) _]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        by_cases ht : t ∈ A <;> simp [ht]
      rw [hlhs]
      have hslice_int : IntegrableOn (fun t ↦ ∫ x, |u j t x| ^ r) A volume := by
        have hI : IntegrableOn (fun t ↦
            ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) t * |u j t x| ^ r) (Set.Ioo 0 T) volume :=
          (hμ_eq ▸ huj_r_int j).integral_prod_left
        refine (hI.mono_set hAsub).congr_fun (fun t ht ↦ ?_) hAm
        simp [ht]
      exact setIntegral_mono_on hslice_int (integrableOn_const hAfin.ne) hAm
        fun t ht ↦ (huj_r_slice j t (hAsub ht)).2
    rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
    · have hbound_j : ∀ j : ℕ,
          (∫ q in Set.Ioo 0 T ×ˢ Set.univ, u j q.1 q.2 * g q) ≤ ∫ _ in A, Mq ^ r := fun j ↦ by
        have hg_le1 : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
            |u j q.1 q.2 * g q| ≤
              A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r := fun q ↦ by
          dsimp only [g]
          by_cases h1 : q.1 ∈ A
          · by_cases h2 : q.2 ∈ B
            · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul,
                ← hr_eq1, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le_one _)
            · simp [h1, h2, Real.rpow_nonneg (abs_nonneg _)]
          · simp [h1]
        have hujg_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u j q.1 q.2 * g q) μ :=
          (huj_r_int j).mono' (((hu_meas j).mul hg_meas).aestronglyMeasurable)
            (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_le1 q)
        change ∫ q, u j q.1 q.2 * g q ∂μ ≤ ∫ _ in A, Mq ^ r
        exact (integral_mono hujg_int (huj_r_int j) fun q ↦
          (le_abs_self _).trans (hg_le1 q)).trans (huj_r_int_le j)
      have hlim_le := le_of_tendsto hlim (Eventually.of_forall hbound_j)
      simpa only [Measure.restrict_restrict hEm, A] using hlim_le
    · set r' : ℝ := r.conjExponent
      have hrr' : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr_gt1
      have hmul_exp : (r - 1) * r' = r := by
        rw [hrr'.conjugate_eq]
        field_simp [show r - 1 ≠ 0 by linarith]
      have hg_r'_le : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
          |g q| ^ r' ≤
            A.indicator (fun _ ↦ (1 : ℝ)) q.1 * B.indicator (fun x ↦ |w q.1 x| ^ r) q.2 :=
        fun q ↦ by
          dsimp only [g]
          by_cases h1 : q.1 ∈ A
          · by_cases h2 : q.2 ∈ B
            · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul]
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), hmul_exp]
              calc |realSign (w q.1 q.2)| ^ r' * |w q.1 q.2| ^ r
                  ≤ 1 ^ r' * |w q.1 q.2| ^ r :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (abs_nonneg _) (abs_realSign_le_one _) hrr'.symm.nonneg)
                      (Real.rpow_nonneg (abs_nonneg _) _)
                _ = |w q.1 q.2| ^ r := by rw [Real.one_rpow, one_mul]
            · simp [h1, h2, Real.zero_rpow hrr'.symm.pos.ne']
          · simp [h1, Real.zero_rpow hrr'.symm.pos.ne']
      have hyoung_pt : ∀ (j : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin d)),
          |u j q.1 q.2 * g q| ≤
            (A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r) / r +
              (A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
                B.indicator (fun x ↦ |w q.1 x| ^ r) q.2) / r' := fun j q ↦ by
        by_cases h1 : q.1 ∈ A
        · simp only [Set.indicator_of_mem h1, one_mul]
          calc |u j q.1 q.2 * g q|
              = |u j q.1 q.2| * |g q| := abs_mul _ _
            _ ≤ |u j q.1 q.2| ^ r / r + |g q| ^ r' / r' :=
                Real.young_inequality_of_nonneg (abs_nonneg _) (abs_nonneg _) hrr'
            _ ≤ |u j q.1 q.2| ^ r / r +
                  B.indicator (fun x ↦ |w q.1 x| ^ r) q.2 / r' := by
                have hle := hg_r'_le q
                simp only [Set.indicator_of_mem h1, one_mul] at hle
                exact add_le_add le_rfl (div_le_div_of_nonneg_right hle hrr'.symm.nonneg)
        · simp [g, h1]
      have hbound_young : ∀ j : ℕ,
          (∫ q in Set.Ioo 0 T ×ˢ Set.univ, u j q.1 q.2 * g q) ≤
            (∫ _ in A, Mq ^ r) / r + (∫ t in A, FN t) / r' := fun j ↦ by
        have hrhs_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r) / r +
              (A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
                B.indicator (fun x ↦ |w q.1 x| ^ r) q.2) / r') μ :=
          ((huj_r_int j).div_const r).add (hw_ind_int.div_const r')
        have hujg_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u j q.1 q.2 * g q) μ :=
          hrhs_int.mono' (((hu_meas j).mul hg_meas).aestronglyMeasurable)
            (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hyoung_pt j q)
        change ∫ q, u j q.1 q.2 * g q ∂μ ≤ _
        calc ∫ q, u j q.1 q.2 * g q ∂μ
            ≤ ∫ q, ((A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r) / r +
                  (A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
                    B.indicator (fun x ↦ |w q.1 x| ^ r) q.2) / r') ∂μ :=
              integral_mono hujg_int hrhs_int fun q ↦ (le_abs_self _).trans (hyoung_pt j q)
          _ = (∫ q, A.indicator (fun _ ↦ (1 : ℝ)) q.1 * |u j q.1 q.2| ^ r ∂μ) / r +
                (∫ q, A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
                  B.indicator (fun x ↦ |w q.1 x| ^ r) q.2 ∂μ) / r' := by
              rw [integral_add ((huj_r_int j).div_const r) (hw_ind_int.div_const r'),
                integral_div, integral_div]
          _ ≤ (∫ _ in A, Mq ^ r) / r + (∫ t in A, FN t) / r' := by
              rw [hw_ind_eq]
              exact add_le_add (div_le_div_of_nonneg_right (huj_r_int_le j) hr_pos.le) le_rfl
      have hlim_young : ∫ t in A, FN t ≤ (∫ _ in A, Mq ^ r) / r + (∫ t in A, FN t) / r' :=
        le_of_tendsto hlim (Eventually.of_forall hbound_young)
      -- Cancel `(∫ t in A, FN t) / r'` using `1 - 1 / r' = 1 / r > 0`!
      have hinv_sub : 1 - r'⁻¹ = r⁻¹ := by
        linarith [hrr'.inv_add_inv_eq_one]
      have hmul_le : r⁻¹ * ∫ t in A, FN t ≤ r⁻¹ * ∫ _ in A, Mq ^ r := by
        have h1 : (1 - r'⁻¹) * ∫ t in A, FN t ≤ r⁻¹ * ∫ _ in A, Mq ^ r := by
          linarith [show (∫ t in A, FN t) / r' = r'⁻¹ * ∫ t in A, FN t from div_eq_inv_mul _ _,
            show (∫ _ in A, Mq ^ r) / r = r⁻¹ * ∫ _ in A, Mq ^ r from div_eq_inv_mul _ _]
        rwa [hinv_sub] at h1
      have hres := le_of_mul_le_mul_left hmul_le (inv_pos.mpr hr_pos)
      simpa only [Measure.restrict_restrict hEm, A] using hres
  -- Slice `hw_ae_M` so that `|w t x| ≤ M` a.e.-`x` for a.e.-`t ∈ Ioo 0 T`.
  have hw_slice_M : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume, |w t x| ≤ M := by
    have hm_wM : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |w q.1 q.2| ≤ M} :=
      measurableSet_le hw_meas.norm measurable_const
    exact (Measure.ae_prod_iff_ae_ae hm_wM).mp (hμ_eq ▸ hw_ae_M)
  filter_upwards [ae_all_iff.2 hN_bound, hw_slice_M] with t ht htM
  have ht_meas : AEStronglyMeasurable (w t) volume :=
    (hw_meas.comp measurable_prodMk_left).aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun (N : ℕ) ↦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) N).indicator (w t))
    ?_ ?_ ht_meas ?_
  · refine Eventually.of_forall fun N ↦ ?_
    set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) N
    have hBm : MeasurableSet B := measurableSet_closedBall
    have hBfin : volume B < ⊤ := (isCompact_closedBall 0 N).measure_lt_top
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top ht_meas.restrict]
    have hint_B : IntegrableOn (fun x ↦ |w t x| ^ r) B volume := by
      refine (integrableOn_const hBfin.ne (C := M ^ r)).mono'
        (((continuous_abs.measurable.comp
          (hw_meas.comp measurable_prodMk_left)).pow_const r).aestronglyMeasurable) ?_
      filter_upwards [ae_mono Measure.restrict_le_self htM] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hx hr_pos.le
    have hlint : ∫⁻ x in B, ‖w t x‖ₑ ^ r = ENNReal.ofReal (∫ x in B, |w t x| ^ r) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_B
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ x in B, |w t x| ^ r) ^ (1 / r)
        ≤ (Mq ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (ht N) (by positivity)
      _ = Mq := by
          rw [← Real.rpow_mul hMq, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  · intro N
    exact ht_meas.indicator measurableSet_closedBall
  · refine ae_of_all _ fun x ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with N hN
    symm
    refine Set.indicator_of_mem ?_ _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hN)

end WeakLimitLqTransfer

/-! ### Section 3: Cauchy Weak Continuity Existence for Smooth Initial Data -/

section CauchyWeakExistence

private lemma one_sub_one_div_toReal_nonneg {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    0 ≤ 1 - 1 / q.toReal := by
  by_cases hq_top : q = ⊤
  · simp [hq_top]
  · have hr1 : 1 ≤ q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hq_top hq1
    have hle : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
    linarith

/-- **Step 1 of DiPerna–Lions Cauchy existence (smooth compactly supported initial data)**:
for any Sobolev velocity field $(b, Db)$ on $(0, T) \times \mathbb{R}^d$ with spatial linear-growth
splitting $\lVert b(t, x) \rVert / (1 + \lVert x \rVert) = b_1(t, x) + b_2(t, x)$ and bounded
spatial divergence $\mathrm{div}_x b \in L^1((0, T); L^\infty(\mathbb{R}^d))$, and any smooth
compactly supported initial datum $u_0 \in C_c^\infty(\mathbb{R}^d)$, there exists a jointly
measurable weak Cauchy continuity solution $u$ on $(0, T) \times \mathbb{R}^d$ satisfying:
1. local integrability of $u$ and $u b$ on $(0, T) \times \mathbb{R}^d$;
2. uniform exponential $L^q(\mathbb{R}^d)$ bounds for every $1 \le q \le \infty$;
3. the weak Cauchy continuity equation on $(-\infty, T) \times \mathbb{R}^d$ with initial datum
   $u_0$;
4. the interior weak continuity equation on $(0, T) \times \mathbb{R}^d$. -/
theorem exists_cauchy_weak_continuity_solution_of_smooth_init {d : ℕ} {T : ℝ} (hT : 0 < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak_b : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁_meas : Measurable (Function.uncurry b₁))
    (hb₁_int : IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb₂_meas : Measurable (Function.uncurry b₂))
    (hb₂_lt : ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤)
    (hsplit : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀)
    (hu₀_cs : HasCompactSupport u₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry u) ∧
      LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (u t) q volume ≤
          ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) *
            ((∫ s in Set.Ioo 0 T,
              (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤
                volume).toReal) + 1))) *
            eLpNorm u₀ q volume) ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) =
          -∫ x : EuclideanSpace ℝ (Fin d), u₀ x * φ (0, x)) ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0) := by
  -- Step 1: Smooth compactly supported velocity approximations `(B_k, D_seq k)`.
  obtain ⟨B, D_seq, hB_cd, hB_cs, hD_int, hD_nn, hdiv_le, hD_tot, hB_conv⟩ :=
    exists_smooth_approx_fields hT hb_meas hDb_meas hDb_loc hweak_b hb₁_meas hb₁_int hb₂_meas
      hb₂_lt hsplit hdiv_lt
  set D_tot : ℝ := (∫ s in Set.Ioo 0 T,
    (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤ volume).toReal) + 1
  -- Step 2: Smooth continuity solutions `u_k` for each `B_k` with initial datum `u₀`.
  choose u_seq hu_cd _ hu_init hu_lp_raw hu_weak_int using fun k ↦
    exists_smooth_continuity_solution hT (hB_cd k) (hB_cs k) (hD_int k) (hD_nn k) (hdiv_le k)
      hu₀_cd hu₀_cs
  have hu₀_memLp : ∀ q : ℝ≥0∞, MemLp u₀ q volume :=
    fun q ↦ hu₀_cd.continuous.memLp_of_hasCompactSupport hu₀_cs
  let Cq : ℝ≥0∞ → ℝ := fun q ↦
    Real.exp ((1 - 1 / q.toReal) * D_tot) * (eLpNorm u₀ q volume).toReal
  have hCq_nn : ∀ q, 0 ≤ Cq q :=
    fun q ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hCq_ofReal : ∀ q, ENNReal.ofReal (Cq q) =
      ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) * D_tot)) * eLpNorm u₀ q volume := fun q ↦ by
    dsimp only [Cq]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hu₀_memLp q).eLpNorm_ne_top]
  have hu_lp : ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (k : ℕ), ∀ t ∈ Set.Ioo 0 T,
      eLpNorm (u_seq k t) q volume ≤ ENNReal.ofReal (Cq q) := fun q hq1 k t ht ↦ by
    rw [hCq_ofReal q]
    have hraw := hu_lp_raw k q hq1 t (Set.Ioo_subset_Icc_self ht)
    have hint_le : ∫ s in Set.Ioo 0 t, D_seq k s ≤ D_tot := by
      refine (setIntegral_mono_set (hD_int k) ?_ ?_).trans (hD_tot k)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hD_nn k s hs
      · exact Eventually.of_forall (Set.Ioo_subset_Ioo_right ht.2.le)
    refine hraw.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hint_le (one_sub_one_div_toReal_nonneg hq1))
  -- Step 3: Extract a spacetime weak-star subsequence limit `u` via `WeakStarLimits`.
  obtain ⟨ns, u, hns_mono, hu_meas, hu_top, _, hweak_L1⟩ :=
    exists_subseq_spacetime_weak_limit hT (hCq_nn ⊤) (hCq_nn 2)
      (fun k ↦ (hu_cd k).continuous.measurable)
      (hu_lp ⊤ le_top)
      (hu_lp 2 (by norm_num))
  have hu_all_lp : ∀ q : ℝ≥0∞, 1 ≤ q → ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) q volume ≤
        ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) * D_tot)) * eLpNorm u₀ q volume :=
    fun q hq1 ↦ by
      rw [← hCq_ofReal q]
      exact ae_eLpNorm_le_of_weak_limit (hCq_nn q)
        (fun j ↦ (hu_cd (ns j)).continuous.measurable) hu_meas hu_top hweak_L1 hq1
        (fun j t ht ↦ hu_lp q hq1 (ns j) t ht)
  have hu_ae_bdd : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ), |u q.1 q.2| ≤ Cq ⊤ := by
    have hm_u : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |u q.1 q.2| ≤ Cq ⊤} :=
      measurableSet_le hu_meas.norm measurable_const
    rw [volume_prod_restrict_Ioo_univ T, Measure.ae_prod_iff_ae_ae hm_u]
    filter_upwards [hu_top] with t ht
    have hsm_ut : AEStronglyMeasurable (u t) volume :=
      (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm_ut] at ht
    filter_upwards [eNorm_ae_le_eLpNormEssSup (u t) volume] with x hx
    have hle := hx.trans ht
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (hCq_nn ⊤)] at hle
  have huj_ae_bdd : ∀ j : ℕ, ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      |u_seq (ns j) q.1 q.2| ≤ Cq ⊤ := fun j ↦ by
    have hm_uj : MeasurableSet
        {q : ℝ × EuclideanSpace ℝ (Fin d) | |u_seq (ns j) q.1 q.2| ≤ Cq ⊤} :=
      measurableSet_le (hu_cd (ns j)).continuous.measurable.norm measurable_const
    rw [volume_prod_restrict_Ioo_univ T, Measure.ae_prod_iff_ae_ae hm_uj]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_lp := hu_lp ⊤ le_top (ns j) t ht
    have hsm_ujt : AEStronglyMeasurable (u_seq (ns j) t) volume :=
      ((hu_cd (ns j)).continuous.measurable.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm_ujt] at ht_lp
    filter_upwards [eNorm_ae_le_eLpNormEssSup (u_seq (ns j) t) volume] with x hx
    have hle := hx.trans ht_lp
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (hCq_nn ⊤)] at hle
  have hb_int_K : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume :=
    fun _ hK ↦ integrableOn_b_of_linearGrowth hb_meas hb₁_int hb₂_meas hb₂_lt hsplit hK
  have hu_loc : LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [locallyIntegrableOn_iff (isOpen_Ioo.prod isOpen_univ).isLocallyClosed]
    intro C hC_sub hC_cpt
    refine (integrableOn_const hC_cpt.measure_lt_top.ne (C := Cq ⊤)).mono'
      hu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_mono (Measure.restrict_mono hC_sub le_rfl) hu_ae_bdd] with q hq
    rwa [Real.norm_eq_abs]
  have hub_loc : LocallyIntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [locallyIntegrableOn_iff (isOpen_Ioo.prod isOpen_univ).isLocallyClosed]
    intro C hC_sub hC_cpt
    have hb_C : IntegrableOn (Function.uncurry b) C volume :=
      (hb_int_K (Prod.snd '' C) (hC_cpt.image continuous_snd)).mono_set
        fun q hq ↦ ⟨(hC_sub hq).1, ⟨q, hq, rfl⟩⟩
    refine (hb_C.norm.const_mul (Cq ⊤)).mono'
      ((hu_meas.smul hb_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hC_sub le_rfl) hu_ae_bdd] with q hq
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  -- Step 4: Pass `j → ∞` in the smooth Cauchy weak continuity equation.
  have hcauchy : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) =
        -∫ x : EuclideanSpace ℝ (Fin d), u₀ x * φ (0, x) := fun φ hφ ↦ by
    obtain ⟨hdt_cont, hdt_zero⟩ := testFunction_deriv_fst_cont_and_zero hφ
    obtain ⟨hdx_cont, hdx_zero⟩ := testFunction_fderiv_snd_cont_and_zero hφ
    set Kx : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
    have hKx : IsCompact Kx := hφ.2.1.image continuous_snd
    let g₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ deriv (fun s ↦ φ (s, q.2)) q.1
    let g₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)
    have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 T ×ˢ Set.univ) volume :=
      (hdt_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦ by
          by_contra hnot; exact hq (hdt_zero q hnot))).integrableOn
    obtain ⟨M_dx, hM_dx⟩ := (HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun q hq ↦ by
      by_contra hnot; exact hq (hdx_zero q hnot)).exists_bound_of_continuous hdx_cont
    have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      have hg₂_supp : ∀ q ∈ Set.Ioo 0 T ×ˢ Set.univ,
          g₂ q = (Set.Ioo 0 T ×ˢ Kx).indicator g₂ q := fun q hq ↦ by
        by_cases h2 : q.2 ∈ Kx
        · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hq.1, h2⟩)]
        · rw [Set.indicator_of_notMem (fun hm : q ∈ Set.Ioo 0 T ×ˢ Kx ↦ h2 hm.2)]
          simp [g₂, hdx_zero q (fun hm ↦ h2 ⟨q, hm, rfl⟩)]
      have hg₂_K : IntegrableOn g₂ (Set.Ioo 0 T ×ˢ Kx) volume := by
        have hm : Measurable g₂ := by
          have hexp : g₂ = fun q ↦ ∑ i : Fin d,
              b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single i 1) := by
            ext q; dsimp only [g₂]
            conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin d) ℝ)
              (b q.1 q.2)]
            simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, smul_eq_mul]
          rw [hexp]
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hb_meas).mul
            (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
              hdx_cont).measurable)
        refine ((hb_int_K Kx hKx).norm.const_mul (max M_dx 0)).mono' hm.aestronglyMeasurable ?_
        filter_upwards with q
        calc ‖g₂ q‖ ≤ ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ * ‖b q.1 q.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ max M_dx 0 * ‖b q.1 q.2‖ :=
              mul_le_mul_of_nonneg_right ((hM_dx q).trans (le_max_left _ _)) (norm_nonneg _)
      rw [← integrable_indicator_iff (measurableSet_Ioo.prod hKx.measurableSet)] at hg₂_K
      exact hg₂_K.integrableOn.congr_fun (fun q hq ↦ (hg₂_supp q hq).symm)
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hrew_integrand : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2) =
          u q.1 q.2 * (g₁ q + g₂ q) := fun q ↦ by
      rw [map_smul, smul_eq_mul]; dsimp only [g₁, g₂]; ring
    have hu_test_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      simp_rw [hrew_integrand]
      refine ((hg₁_int.add hg₂_int).norm.const_mul (Cq ⊤)).mono'
        (hu_meas.aestronglyMeasurable.mul (hg₁_int.add hg₂_int).aestronglyMeasurable) ?_
      filter_upwards [hu_ae_bdd] with q hq
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    refine ⟨hu_test_int, ?_⟩
    have hcauchy_j : ∀ j : ℕ,
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            u_seq (ns j) q.1 q.2 * (g₁ q + g₂ q)) +
          (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            u_seq (ns j) q.1 q.2 *
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)) =
        -∫ x : EuclideanSpace ℝ (Fin d), u₀ x * φ (0, x) := fun j ↦ by
      obtain ⟨htot_int, hcj⟩ := smooth_cauchy_weak_continuity hT (hB_cd (ns j)) (hu_cd (ns j))
        (hu_init (ns j)) (hu_weak_int (ns j)) hφ
      have h1_int : IntegrableOn (fun q ↦ u_seq (ns j) q.1 q.2 * (g₁ q + g₂ q))
          (Set.Ioo 0 T ×ˢ Set.univ) volume := by
        refine ((hg₁_int.add hg₂_int).norm.const_mul (Cq ⊤)).mono'
          ((hu_cd (ns j)).continuous.measurable.aestronglyMeasurable.mul
            (hg₁_int.add hg₂_int).aestronglyMeasurable) ?_
        filter_upwards [huj_ae_bdd j] with q hq
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      have hpt_split : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
          u_seq (ns j) q.1 q.2 *
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2) =
            (u_seq (ns j) q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u_seq (ns j) q.1 q.2 • B (ns j) q.1 q.2)) -
            u_seq (ns j) q.1 q.2 * (g₁ q + g₂ q) := fun q ↦ by
        rw [map_sub, map_smul, smul_eq_mul]; dsimp only [g₁, g₂]; ring
      have h2_int : IntegrableOn (fun q ↦ u_seq (ns j) q.1 q.2 *
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume :=
        (htot_int.sub h1_int).congr_fun (fun q _ ↦ (hpt_split q).symm)
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [← integral_add h1_int h2_int]
      have hcongr : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (u_seq (ns j) q.1 q.2 * (g₁ q + g₂ q) +
              u_seq (ns j) q.1 q.2 *
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2))) =
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (u_seq (ns j) q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u_seq (ns j) q.1 q.2 • B (ns j) q.1 q.2)) := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_
        rw [hpt_split q, add_sub_cancel]
      rw [hcongr, hcj]
    have hlim_term1 : Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          u_seq (ns j) q.1 q.2 * (g₁ q + g₂ q)) atTop
        (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, u q.1 q.2 * (g₁ q + g₂ q))) :=
      hweak_L1 (fun q ↦ g₁ q + g₂ q) (hg₁_int.add hg₂_int)
    have hlim_term2 : Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          u_seq (ns j) q.1 q.2 *
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun j ↦ (Cq ⊤ * max M_dx 0) *
          ∫ q in Set.Ioo 0 T ×ˢ Kx, ‖B (ns j) q.1 q.2 - b q.1 q.2‖) atTop (𝓝 0) := by
        simpa using ((hB_conv Kx hKx).comp hns_mono.tendsto_atTop).const_mul (Cq ⊤ * max M_dx 0)
      refine squeeze_zero_norm ?_ hmaj
      intro j
      have hset_eq : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            u_seq (ns j) q.1 q.2 *
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)) =
          ∫ q in Set.Ioo 0 T ×ˢ Kx,
            u_seq (ns j) q.1 q.2 *
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2) := by
        rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
          ← integral_indicator (measurableSet_Ioo.prod hKx.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        by_cases h1 : q.1 ∈ Set.Ioo 0 T
        · by_cases h2 : q.2 ∈ Kx
          · simp [h1, h2]
          · simp [h1, h2, hdx_zero q (fun hm ↦ h2 ⟨q, hm, rfl⟩)]
        · simp [h1]
      rw [hset_eq]
      have huj_bdd_K : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Kx),
          |u_seq (ns j) q.1 q.2| ≤ Cq ⊤ :=
        ae_mono (Measure.restrict_mono (Set.prod_mono Subset.rfl (Set.subset_univ Kx)) le_rfl)
          (huj_ae_bdd j)
      have hB_diff_int : IntegrableOn
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖B (ns j) q.1 q.2 - b q.1 q.2‖)
          (Set.Ioo 0 T ×ˢ Kx) volume :=
        (((hB_cd (ns j)).continuous.integrable_of_hasCompactSupport
          (hB_cs (ns j))).integrableOn.sub (hb_int_K Kx hKx)).norm
      have hpt_err : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Kx),
          ‖u_seq (ns j) q.1 q.2 *
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)‖ ≤
            (Cq ⊤ * max M_dx 0) * ‖B (ns j) q.1 q.2 - b q.1 q.2‖ := by
        filter_upwards [huj_bdd_K] with q hq
        rw [norm_mul, Real.norm_eq_abs]
        calc |u_seq (ns j) q.1 q.2| *
              ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)‖
            ≤ Cq ⊤ * (‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ * ‖B (ns j) q.1 q.2 - b q.1 q.2‖) :=
              mul_le_mul hq (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (hCq_nn ⊤)
          _ ≤ Cq ⊤ * (max M_dx 0 * ‖B (ns j) q.1 q.2 - b q.1 q.2‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ((hM_dx q).trans (le_max_left _ _)) (norm_nonneg _))
                (hCq_nn ⊤)
          _ = (Cq ⊤ * max M_dx 0) * ‖B (ns j) q.1 q.2 - b q.1 q.2‖ := by ring
      have herr_int : IntegrableOn (fun q ↦ u_seq (ns j) q.1 q.2 *
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Kx) volume := by
        have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)) := by
          have hexp : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)) =
              fun q ↦ ∑ i : Fin d, (B (ns j) q.1 q.2 i - b q.1 q.2 i) *
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single i 1) := by
            ext q
            conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin d) ℝ)
              (B (ns j) q.1 q.2 - b q.1 q.2)]
            simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, smul_eq_mul]
          rw [hexp]
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
              (hB_cd (ns j)).continuous.measurable).sub
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hb_meas)).mul
            (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
              hdx_cont).measurable)
        exact (hB_diff_int.const_mul (Cq ⊤ * max M_dx 0)).mono'
          (((hu_cd (ns j)).continuous.measurable.mul hm).aestronglyMeasurable) hpt_err
      calc ‖∫ q in Set.Ioo 0 T ×ˢ Kx,
              u_seq (ns j) q.1 q.2 *
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)‖
          ≤ ∫ q in Set.Ioo 0 T ×ˢ Kx,
              ‖u_seq (ns j) q.1 q.2 *
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (B (ns j) q.1 q.2 - b q.1 q.2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in Set.Ioo 0 T ×ˢ Kx,
              (Cq ⊤ * max M_dx 0) * ‖B (ns j) q.1 q.2 - b q.1 q.2‖ :=
            setIntegral_mono_ae_restrict herr_int.norm
              (hB_diff_int.const_mul (Cq ⊤ * max M_dx 0)) hpt_err
        _ = (Cq ⊤ * max M_dx 0) * ∫ q in Set.Ioo 0 T ×ˢ Kx, ‖B (ns j) q.1 q.2 - b q.1 q.2‖ :=
            integral_const_mul _ _
    -- Combine `hlim_term1`, `hlim_term2`, and `hcauchy_j`!
    have hsum := hlim_term1.add hlim_term2
    rw [add_zero] at hsum
    have heq_lim := tendsto_nhds_unique hsum
      (tendsto_const_nhds.congr fun j ↦ (hcauchy_j j).symm)
    simpa only [hrew_integrand] using heq_lim
  -- Step 5: Interior weak continuity equation on `Ioo 0 T ×ˢ univ` follows immediately from
  -- `hcauchy` because every `φ` with `tsupport φ ⊆ Ioo 0 T ×ˢ univ` satisfies `φ (0, x) = 0`.
  have hinterior : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0 := fun φ hφ ↦ by
    have hφ_Iio : IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.prod_mono (fun _ ht ↦ ht.2) Subset.rfl)⟩
    obtain ⟨hint, heq⟩ := hcauchy φ hφ_Iio
    refine ⟨hint, ?_⟩
    have hzero_trace : ∀ x : EuclideanSpace ℝ (Fin d), φ (0, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (0 : ℝ)) (hφ.2.2 hm).1.1
    rw [heq]; simp [hzero_trace]
  exact ⟨u, hu_meas, hu_loc, hub_loc, hu_all_lp, hcauchy, hinterior⟩

end CauchyWeakExistence

end MeasureTheory.ContinuityTransportProof
