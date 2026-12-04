module

public import PaperLib.Analysis.LaplaceTransform.Quadrant.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quadrant Laplace–Green Functional Identity

This module establishes one-dimensional improper Laplace integration by parts on $(0, \infty)$
without extra decay assumptions at $\infty$, proves automatic Bochner integrability of the
vertical and horizontal boundary normal traces, and derives the Banach-valued Quadrant
Laplace–Green Functional Identity and its inhomogeneous and $\mathcal{G}_\Sigma$-harmonic
specializations.

## Main declarations

- `integral_exp_neg_mul_deriv_Ioi`: improper Laplace integration by parts on $(0, \infty)$
- `integrableOn_exp_neg_mul_deriv_fst_zero`, `integrableOn_exp_neg_mul_deriv_snd_zero`: automatic
  Bochner integrability of both boundary normal-derivative Laplace traces
- `quadrantLaplaceIntegrableAt_anisotropicGen`: quadrant-Laplace integrability of
  `anisotropicGen` from second-partial integrability
- `quadrantLaplace_partialXX`, `quadrantLaplace_partialYY`, `quadrantLaplace_partialXY`,
  `quadrantLaplace_anisotropicGen`: second-partial and anisotropic-generator quadrant Laplace
  identities
- `anisotropicKernel_smul_quadrantLaplace_eq`,
  `anisotropicKernel_smul_quadrantLaplace_eq_of_harmonic`: inhomogeneous and homogeneous
  quadrant Laplace functional equations
-/

@[expose] public section

section QuadrantSliceRegularity

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffAt_swap_of_contDiffAt {f : ℝ × ℝ → E}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ f q.swap) p :=
  fun p hp hp0 ↦ (hf_reg p.swap ⟨hp.2, hp.1⟩
    (fun h ↦ hp0 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))).comp p
    (contDiff_snd.prodMk contDiff_fst).contDiffAt

private lemma slice_u_reg_of_contDiffAt {f : ℝ × ℝ → E}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    {v : ℝ} (hv : 0 < v) :
    ContinuousWithinAt (fun u ↦ f (u, v)) (Ici 0) 0 ∧
      ContinuousWithinAt (fun u ↦ deriv (fun u' ↦ f (u', v)) u) (Ici 0) 0 ∧
      ContinuousWithinAt (fun u ↦ deriv (fun v' ↦ f (u, v')) v) (Ici 0) 0 ∧
      (∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u' ↦ f (u', v))
        (deriv (fun u' ↦ f (u', v)) u) u) ∧
      (∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u' ↦ deriv (fun u'' ↦ f (u'', v)) u')
        (deriv (fun u' ↦ deriv (fun u'' ↦ f (u'', v)) u') u) u) ∧
      (∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u' ↦ deriv (fun v' ↦ f (u', v')) v)
        (deriv (fun u' ↦ deriv (fun v' ↦ f (u', v')) v) u) u) := by
  have hc2 : ∀ u ≥ (0 : ℝ), ContDiffAt ℝ 2 f (u, v) := fun u hu ↦
    hf_reg (u, v) ⟨hu, hv.le⟩ (fun h ↦ hv.ne' (Prod.mk.inj h).2)
  have hinj : ∀ u : ℝ, HasDerivAt (fun u' : ℝ ↦ (u', v)) (1, 0) u := fun u ↦
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have hslice_c2 : ∀ u ≥ (0 : ℝ), ContDiffAt ℝ 2 (fun u' ↦ f (u', v)) u := fun u hu ↦
    (hc2 u hu).comp u (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd_u_diff : ∀ u ≥ (0 : ℝ), DifferentiableAt ℝ
      (fun u' ↦ deriv (fun u'' ↦ f (u'', v)) u') u := fun u hu ↦ by
    let ev1 : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E 1
    have hf1 : DifferentiableAt ℝ (fderiv ℝ fun u'' ↦ f (u'', v)) u :=
      ((hslice_c2 u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ f (u'', v)) u' 1) u :=
      (ev1.hasFDerivAt.comp u hf1.hasFDerivAt).differentiableAt
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_v_diff : ∀ u ≥ (0 : ℝ), DifferentiableAt ℝ
      (fun u' ↦ deriv (fun v' ↦ f (u', v')) v) u := fun u hu ↦ by
    have hev : (fun u' ↦ deriv (fun v' ↦ f (u', v')) v) =ᶠ[𝓝 u]
        fun u' ↦ fderiv ℝ f (u', v) (0, 1) := by
      filter_upwards [(hinj u).continuousAt.eventually ((hc2 u hu).eventually (by simp))]
        with u' hu'
      have hinj_v : HasDerivAt (fun v' : ℝ ↦ (u', v')) (0, 1) v :=
        (hasDerivAt_const v u').prodMk (hasDerivAt_id v)
      exact ((hu'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v hinj_v).deriv
    let ev01 : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0, 1)
    have hf1 : DifferentiableAt ℝ (fderiv ℝ f) (u, v) :=
      ((hc2 u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : DifferentiableAt ℝ (fun u' ↦ fderiv ℝ f (u', v) (0, 1)) u :=
      (ev01.hasFDerivAt.comp_hasDerivAt u
        (hf1.hasFDerivAt.comp_hasDerivAt u (hinj u))).differentiableAt
    exact hcomp.congr_of_eventuallyEq hev
  refine ⟨(hslice_c2 0 le_rfl).continuousAt.continuousWithinAt,
    (hd_u_diff 0 le_rfl).continuousAt.continuousWithinAt,
    (hd_v_diff 0 le_rfl).continuousAt.continuousWithinAt,
    fun u hu ↦ ((hslice_c2 u hu.le).differentiableAt (by norm_num)).hasDerivAt,
    fun u hu ↦ (hd_u_diff u hu.le).hasDerivAt,
    fun u hu ↦ (hd_v_diff u hu.le).hasDerivAt⟩

private lemma integrableOn_fst_of_exp_add {g : ℝ → E} {x y v : ℝ}
    (hg : Integrable (fun u ↦ Real.exp (-(x * u + y * v)) • g u)
      (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun u ↦ Real.exp (-(x * u)) • g u) (Ioi 0) := by
  have heq : (fun u ↦ Real.exp (-(x * u)) • g u) =
      fun u ↦ Real.exp (y * v) • (Real.exp (-(x * u + y * v)) • g u) := by
    ext u; rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [heq]
  exact hg.smul (Real.exp (y * v))

private lemma integrableOn_snd_of_exp_add {g : ℝ → E} {x y u : ℝ}
    (hg : Integrable (fun v ↦ Real.exp (-(x * u + y * v)) • g v)
      (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun v ↦ Real.exp (-(y * v)) • g v) (Ioi 0) := by
  have heq : (fun v ↦ Real.exp (-(y * v)) • g v) =
      fun v ↦ Real.exp (x * u) • (Real.exp (-(x * u + y * v)) • g v) := by
    ext v; rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [heq]
  exact hg.smul (Real.exp (x * u))

private lemma integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt {g : ℝ × ℝ → E} {x y : ℝ}
    (hg : QuadrantLaplaceIntegrableAt g x y) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • g p)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hprod_eq : volume.restrict posQuadrant =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [posQuadrant_def, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [quadrantLaplaceIntegrableAt_iff, IntegrableOn, hprod_eq] at hg
  exact hg

private lemma integrableOn_integral_fst_of_quadrantLaplaceIntegrableAt {g : ℝ × ℝ → E} {x y : ℝ}
    (hg : QuadrantLaplaceIntegrableAt g x y) :
    IntegrableOn (fun v ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • g (u, v)) (Ioi 0) :=
  (integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hg).integral_prod_right

/-- For a map $f : \mathbb{R} \times \mathbb{R} \to E$ into a real normed space $E$, if the second
partial derivatives $\partial_1^2 f$, $\partial_1\partial_2 f$, and $\partial_2^2 f$ are
quadrant-Laplace integrable at $(x, y)$, then `anisotropicGen` applied to $f$ is quadrant-Laplace
integrable at $(x, y)$. -/
theorem quadrantLaplaceIntegrableAt_anisotropicGen (σ₁₁ σ₁₂ σ₂₂ : ℝ) {f : ℝ × ℝ → E} {x y : ℝ}
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y)
    (hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    QuadrantLaplaceIntegrableAt (anisotropicGen σ₁₁ σ₁₂ σ₂₂ f) x y := by
  refine (((hfxx_int.smul (σ₁₁ / 2)).add (hfxy_int.smul σ₁₂)).add
    (hfyy_int.smul (σ₂₂ / 2))).congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [anisotropicGen_apply]

end QuadrantSliceRegularity

section ImproperLaplaceIBP

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One-dimensional improper Laplace integration by parts on $(0, \infty)$ for a real Banach space
$E$ without an extra limit hypothesis at $\infty$: if $\psi$ is right-continuous at $0$, has
derivative $\psi'$ on $(0, \infty)$, and both $t \mapsto \mathrm{e}^{-s t} \cdot \psi(t)$ and
$t \mapsto \mathrm{e}^{-s t} \cdot \psi'(t)$ are Bochner integrable on $(0, \infty)$, then
$\int_0^\infty \mathrm{e}^{-s t} \cdot \psi'(t)\,\mathrm{d}t =
s \cdot \int_0^\infty \mathrm{e}^{-s t} \cdot \psi(t)\,\mathrm{d}t - \psi(0)$. -/
theorem integral_exp_neg_mul_deriv_Ioi {ψ ψ' : ℝ → E} {s : ℝ}
    (hcont : ContinuousWithinAt ψ (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hψ_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) • ψ t) (Ioi 0))
    (hψ'_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) • ψ' t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ' t =
      s • (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ t) - ψ 0 := by
  let w : ℝ → E := fun t ↦ Real.exp (-(s * t)) • ψ t
  let w' : ℝ → E := fun t ↦ Real.exp (-(s * t)) • ψ' t - s • (Real.exp (-(s * t)) • ψ t)
  have hw_cont : ContinuousWithinAt w (Ici 0) 0 :=
    ((Continuous.continuousWithinAt (by fun_prop)).smul hcont)
  have hw_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (w' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(s * r))) (-(s * Real.exp (-(s * t)))) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(s * r)) (-s) t := by
        have h1 := (hasDerivAt_const t (0 : ℝ)).sub ((hasDerivAt_id t).const_mul s)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)).congr_deriv ?_
        ring
      exact hlin.exp.congr_deriv (by ring)
    have hprod := hexp.smul (hderiv t ht)
    refine hprod.congr_deriv ?_
    simp only [w', neg_smul, smul_smul, mul_comm s]
    abel
  have hw'_int : IntegrableOn w' (Ioi 0) := hψ'_int.sub (hψ_int.smul s)
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    let L := w 1 + ∫ t in Ioi (1 : ℝ), w' t
    have hw'_int1 : IntegrableOn w' (Ioi 1) :=
      hw'_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hlim_int := intervalIntegral_tendsto_integral_Ioi 1 hw'_int1 tendsto_id
    have hw_lim_L : Tendsto w atTop (𝓝 L) := by
      have hev : (fun T : ℝ ↦ w 1 + ∫ t in (1 : ℝ)..T, w' t) =ᶠ[atTop] w := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hdiff_on : ∀ t ∈ Set.uIcc 1 T, HasDerivAt w (w' t) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hT] at ht
          exact hw_deriv t (lt_of_lt_of_le zero_lt_one ht.1)
        have hint_T : IntervalIntegrable w' volume 1 T :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (hw'_int1.mono_set Ioc_subset_Ioi_self)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hint_T, add_sub_cancel]
      exact (tendsto_const_nhds.add hlim_int).congr' hev
    have hL_zero : L = 0 := by
      by_contra hL
      have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
      have hev_norm : ∀ᶠ t in atTop, ‖L‖ / 2 ≤ ‖w t‖ := by
        have hnhds := Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hL))
        filter_upwards [hw_lim_L.norm.eventually hnhds] with t ht
        exact ht.le
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_norm.and (eventually_gt_atTop (0 : ℝ)))
      have hw_norm0 : IntegrableOn (fun t ↦ ‖w t‖) (Ioi 0) := hψ_int.norm
      have hw_T₀ : IntegrableOn (fun t ↦ ‖w t‖) (Ioi T₀) :=
        hw_norm0.mono_set (Ioi_subset_Ioi (hT₀ T₀ le_rfl).2.le)
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖L‖ / 2) (Ioi T₀) := by
        refine hw_T₀.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        exact (hT₀ t (mem_Ioi.mp ht).le).1
      rw [integrableOn_const_iff] at hconst_int
      rcases hconst_int with hzero | hfin
      · exact hpos.ne' (eNorm_eq_zero.mp hzero)
      · exact (by simp [Real.volume_Ioi] : ¬ volume (Ioi T₀) < ⊤) hfin
    rwa [hL_zero] at hw_lim_L
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hw_cont hw_deriv hw'_int hw_tend
  have hw0 : w 0 = ψ 0 := by simp [w]
  rw [hw0, zero_sub] at hftc
  have hsm_int : IntegrableOn (fun t ↦ s • (Real.exp (-(s * t)) • ψ t)) (Ioi 0) := hψ_int.smul s
  have hsplit : ∫ t in Ioi (0 : ℝ), w' t =
      (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ' t) -
        s • ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ t := by
    rw [integral_sub hψ'_int hsm_int, integral_smul]
  rw [hsplit] at hftc
  set I₁ := ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ' t
  set I₀ := ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ψ t
  calc I₁ = (I₁ - s • I₀) + s • I₀ := (sub_add_cancel _ _).symm
    _ = -ψ 0 + s • I₀ := by rw [hftc]
    _ = s • I₀ - ψ 0 := by abel

end ImproperLaplaceIBP

section QuadrantLaplaceSecondPartials

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma partialXX_boundary_ae_eq {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y) :
    (fun v ↦ Real.exp (-(y * v)) • deriv (fun u ↦ f (u, v)) 0) =ᵐ[volume.restrict (Ioi 0)]
      fun v ↦ x ^ 2 • (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • f (u, v)) -
        ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) •
          deriv (fun u ↦ deriv (fun u' ↦ f (u', v)) u) u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hf_int).prod_left_ae,
    (integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hfx_int).prod_left_ae,
    (integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hfxx_int).prod_left_ae]
    with v hv hi0 hi1 hi2
  obtain ⟨hc0, hc1, _, hd0, hd1, _⟩ := slice_u_reg_of_contDiffAt hf_reg hv
  have hibp1 := integral_exp_neg_mul_deriv_Ioi hc0 hd0
    (integrableOn_fst_of_exp_add hi0) (integrableOn_fst_of_exp_add hi1)
  have hibp2 := integral_exp_neg_mul_deriv_Ioi hc1 hd1
    (integrableOn_fst_of_exp_add hi1) (integrableOn_fst_of_exp_add hi2)
  rw [hf_ax2 v hv, sub_zero] at hibp1
  rw [hibp1, smul_smul, ← sq] at hibp2
  have hmul_y : ∀ (g : ℝ → E), Real.exp (-(y * v)) •
        (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) • g u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • g u := fun g ↦ by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_smul, ← Real.exp_add, neg_add, add_comm]
  have h2 := congr_arg (fun z : E ↦ Real.exp (-(y * v)) • z) hibp2
  rw [smul_sub, smul_comm _ (x ^ 2), hmul_y, hmul_y] at h2
  set Bv := Real.exp (-(y * v)) • deriv (fun u' ↦ f (u', v)) 0
  set J₀ := x ^ 2 • ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • f (u, v)
  set J₂ := ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) •
    deriv (fun u' ↦ deriv (fun u'' ↦ f (u'', v)) u') u
  calc Bv = J₀ - (J₀ - Bv) := by abel
    _ = J₀ - J₂ := by rw [← h2]

/-- Automatic Bochner integrability on $(0, \infty)$ of the vertical boundary normal trace
$v \mapsto \mathrm{e}^{-y v} \cdot \partial_1 f(0, v)$ for a map
$f : \mathbb{R} \times \mathbb{R} \to E$ into a real Banach space $E$ that is $C^2$ on
$[0, \infty)^2 \setminus \{(0, 0)\}$, vanishes on $\{0\} \times (0, \infty)$, and has
$f, \partial_1 f, \partial_1^2 f$ quadrant-Laplace integrable at $(x, y)$. -/
theorem integrableOn_exp_neg_mul_deriv_fst_zero {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y) :
    IntegrableOn (fun v ↦ Real.exp (-(y * v)) • deriv (fun u ↦ f (u, v)) 0) (Ioi 0) :=
  (((integrableOn_integral_fst_of_quadrantLaplaceIntegrableAt hf_int).smul (x ^ 2)).sub
    (integrableOn_integral_fst_of_quadrantLaplaceIntegrableAt hfxx_int)).congr
    (partialXX_boundary_ae_eq hf_reg hf_ax2 hf_int hfx_int hfxx_int).symm

/-- Second-order partial $\partial_1^2 f$ quadrant Laplace identity: for a map
$f : \mathbb{R} \times \mathbb{R} \to E$ into a real Banach space $E$ that is $C^2$ on
$[0, \infty)^2 \setminus \{(0, 0)\}$, vanishes on $\{0\} \times (0, \infty)$, and has
$f, \partial_1 f, \partial_1^2 f$ quadrant-Laplace integrable at $(x, y)$,
$\mathcal{L}_Q(\partial_1^2 f)(x, y) =
x^2 \cdot \mathcal{L}_Q(f)(x, y) - \mathcal{L}_1(f)(y)$. -/
theorem quadrantLaplace_partialXX {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y) :
    quadrantLaplace (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y =
      x ^ 2 • quadrantLaplace f x y - quadrantBoundaryLaplaceFst f y := by
  have hi_fst : IntegrableOn
      (fun v ↦ x ^ 2 • ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • f (u, v)) (Ioi 0) :=
    (integrableOn_integral_fst_of_quadrantLaplaceIntegrableAt hf_int).smul (x ^ 2)
  have hi_snd : IntegrableOn (fun v ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) •
      deriv (fun u ↦ deriv (fun u' ↦ f (u', v)) u) u) (Ioi 0) :=
    integrableOn_integral_fst_of_quadrantLaplaceIntegrableAt hfxx_int
  have hint_eq := integral_congr_ae (partialXX_boundary_ae_eq hf_reg hf_ax2 hf_int hfx_int hfxx_int)
  rw [← quadrantBoundaryLaplaceFst_apply, integral_sub hi_fst hi_snd, integral_smul] at hint_eq
  have hfub : ∀ {g : ℝ × ℝ → E} (hg : QuadrantLaplaceIntegrableAt g x y),
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u + y * v)) • g (u, v)) =
        quadrantLaplace g x y := fun {g} hg ↦ by
    rw [quadrantLaplace_eq_iterated_snd hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_smul, ← Real.exp_add, neg_add, add_comm]
  rw [hfub hf_int, hfub hfxx_int] at hint_eq
  set L₂ := quadrantLaplace (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y
  set L₀ := x ^ 2 • quadrantLaplace f x y
  set B₁ := quadrantBoundaryLaplaceFst f y
  calc L₂ = L₀ - (L₀ - L₂) := by abel
    _ = L₀ - B₁ := by rw [← hint_eq]

/-- Automatic Bochner integrability on $(0, \infty)$ of the horizontal boundary normal trace
$u \mapsto \mathrm{e}^{-x u} \cdot \partial_2 f(u, 0)$ for a map
$f : \mathbb{R} \times \mathbb{R} \to E$ into a real Banach space $E$ that is $C^2$ on
$[0, \infty)^2 \setminus \{(0, 0)\}$, vanishes on $(0, \infty) \times \{0\}$, and has
$f, \partial_2 f, \partial_2^2 f$ quadrant-Laplace integrable at $(x, y)$. -/
theorem integrableOn_exp_neg_mul_deriv_snd_zero {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    IntegrableOn (fun u ↦ Real.exp (-(x * u)) • deriv (fun v ↦ f (u, v)) 0) (Ioi 0) :=
  integrableOn_exp_neg_mul_deriv_fst_zero (contDiffAt_swap_of_contDiffAt hf_reg) hf_ax1
    hf_int.swap hfy_int.swap hfyy_int.swap

/-- Second-order partial $\partial_2^2 f$ quadrant Laplace identity: for a map
$f : \mathbb{R} \times \mathbb{R} \to E$ into a real Banach space $E$ that is $C^2$ on
$[0, \infty)^2 \setminus \{(0, 0)\}$, vanishes on $(0, \infty) \times \{0\}$, and has
$f, \partial_2 f, \partial_2^2 f$ quadrant-Laplace integrable at $(x, y)$,
$\mathcal{L}_Q(\partial_2^2 f)(x, y) =
y^2 \cdot \mathcal{L}_Q(f)(x, y) - \mathcal{L}_2(f)(x)$. -/
theorem quadrantLaplace_partialYY {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    quadrantLaplace (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y =
      y ^ 2 • quadrantLaplace f x y - quadrantBoundaryLaplaceSnd f x := by
  let g : ℝ × ℝ → E := fun p ↦ f p.swap
  have heq := quadrantLaplace_partialXX (contDiffAt_swap_of_contDiffAt hf_reg) hf_ax1
    hf_int.swap hfy_int.swap hfyy_int.swap
  have hswap_f : quadrantLaplace g y x = quadrantLaplace f x y := quadrantLaplace_swap f y x
  have hswap_yy : quadrantLaplace
      (fun p : ℝ × ℝ ↦ deriv (fun u ↦ deriv (fun u' ↦ g (u', p.2)) u) p.1) y x =
      quadrantLaplace (fun p : ℝ × ℝ ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y :=
    quadrantLaplace_swap
      (fun p : ℝ × ℝ ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) y x
  have hbdy_eq : quadrantBoundaryLaplaceFst g x = quadrantBoundaryLaplaceSnd f x :=
    quadrantBoundaryLaplaceFst_swap f x
  rwa [hswap_f, hswap_yy, hbdy_eq] at heq

end QuadrantLaplaceSecondPartials

section QuadrantLaplaceGreenIdentity

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Mixed partial $\partial_1\partial_2 f$ quadrant Laplace identity on a real Banach space $E$
under vanishing Dirichlet boundary values on both positive axes (zero corner contribution). -/
theorem quadrantLaplace_partialXY {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y) :
    quadrantLaplace (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y =
      (x * y) • quadrantLaplace f x y := by
  have h0_p := integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hf_int
  have hy_p := integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hfy_int
  have hxy_p := integrable_prod_Ioi_of_quadrantLaplaceIntegrableAt hfxy_int
  have hstep1 : quadrantLaplace
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y =
      x • quadrantLaplace (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y := by
    rw [quadrantLaplace_eq_iterated_snd hfxy_int, quadrantLaplace_eq_iterated_snd hfy_int,
      ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hy_p.prod_left_ae, hxy_p.prod_left_ae]
      with v hv hiy hixy
    obtain ⟨_, _, hc_v, _, _, hd_v⟩ := slice_u_reg_of_contDiffAt hf_reg hv
    have hfv0 : deriv (fun v' ↦ f (0, v')) v = 0 := by
      have hev : (fun v' ↦ f (0, v')) =ᶠ[𝓝 v] fun _ ↦ (0 : E) := by
        filter_upwards [Ioi_mem_nhds hv] with v' hv'
        exact hf_ax2 v' hv'
      rw [hev.deriv_eq, deriv_const]
    have hibp := integral_exp_neg_mul_deriv_Ioi hc_v hd_v
      (integrableOn_fst_of_exp_add hiy) (integrableOn_fst_of_exp_add hixy)
    rw [hfv0, sub_zero] at hibp
    exact (congr_arg (fun z : E ↦ Real.exp (-(y * v)) • z) hibp).trans (smul_comm _ _ _)
  have hstep2 : quadrantLaplace (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y =
      y • quadrantLaplace f x y := by
    rw [quadrantLaplace_eq_iterated_fst hfy_int, quadrantLaplace_eq_iterated_fst hf_int,
      ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h0_p.prod_right_ae, hy_p.prod_right_ae]
      with u hu hi0 hiy
    obtain ⟨hc0, _, _, hd0, _, _⟩ := slice_u_reg_of_contDiffAt
      (contDiffAt_swap_of_contDiffAt hf_reg) hu
    simp only [Prod.swap] at hc0 hd0
    have hibp := integral_exp_neg_mul_deriv_Ioi hc0 hd0
      (integrableOn_snd_of_exp_add hi0) (integrableOn_snd_of_exp_add hiy)
    rw [hf_ax1 u hu, sub_zero] at hibp
    exact (congr_arg (fun z : E ↦ Real.exp (-(x * u)) • z) hibp).trans (smul_comm _ _ _)
  rw [hstep1, hstep2, mul_smul]

/-- **Quadrant Laplace–Green Functional Identity**: for $f : \mathbb{R} \times \mathbb{R} \to E$
into a real Banach space $E$ that is $C^2$ on $[0, \infty)^2 \setminus \{(0, 0)\}$, vanishes on
both open positive axes, and has quadrant-Laplace integrable partial derivatives up to order $2$ at
$(x, y)$, $\mathcal{L}_Q(\mathcal{G}_\Sigma f)(x, y) =
\gamma_\Sigma(x, y) \cdot \mathcal{L}_Q(f)(x, y) -
\frac{1}{2}\sigma_{11} \cdot \mathcal{L}_1(f)(y) - \frac{1}{2}\sigma_{22} \cdot
\mathcal{L}_2(f)(x)$. -/
theorem quadrantLaplace_anisotropicGen (σ₁₁ σ₁₂ σ₂₂ : ℝ) {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y)
    (hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    quadrantLaplace (anisotropicGen σ₁₁ σ₁₂ σ₂₂ f) x y =
      anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y • quadrantLaplace f x y -
        (σ₁₁ / 2) • quadrantBoundaryLaplaceFst f y -
        (σ₂₂ / 2) • quadrantBoundaryLaplaceSnd f x := by
  have h1 := quadrantLaplace_partialXX hf_reg hf_ax2 hf_int hfx_int hfxx_int
  have h2 := quadrantLaplace_partialYY hf_reg hf_ax1 hf_int hfy_int hfyy_int
  have h12 := quadrantLaplace_partialXY hf_reg hf_ax1 hf_ax2 hf_int hfy_int hfxy_int
  have hgen_eq : anisotropicGen σ₁₁ σ₁₂ σ₂₂ f =
      ((σ₁₁ / 2) • fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) +
        (σ₁₂ • fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) +
        ((σ₂₂ / 2) • fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) := by
    ext p
    simp [anisotropicGen_apply]
  rw [hgen_eq, quadrantLaplace_add ((hfxx_int.smul (σ₁₁ / 2)).add (hfxy_int.smul σ₁₂))
    (hfyy_int.smul (σ₂₂ / 2)),
    quadrantLaplace_add (hfxx_int.smul (σ₁₁ / 2)) (hfxy_int.smul σ₁₂),
    quadrantLaplace_smul, quadrantLaplace_smul, quadrantLaplace_smul,
    h1, h12, h2, smul_sub, smul_sub, ← mul_smul, ← mul_smul, ← mul_smul, anisotropicKernel_apply]
  have hker : (σ₁₁ / 2 * x ^ 2) • quadrantLaplace f x y +
        (σ₁₂ * (x * y)) • quadrantLaplace f x y +
        (σ₂₂ / 2 * y ^ 2) • quadrantLaplace f x y =
      ((σ₁₁ * x ^ 2 + 2 * σ₁₂ * x * y + σ₂₂ * y ^ 2) / 2) • quadrantLaplace f x y := by
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  rw [← hker]
  abel

/-- Inhomogeneous functional equation on a real Banach space $E$ for $\mathcal{G}_\Sigma f = h$ on
$(0, \infty)^2$: $\gamma_\Sigma(x, y) \cdot \mathcal{L}_Q(f)(x, y) =
\frac{1}{2}(\sigma_{11} \cdot \mathcal{L}_1(f)(y)
+ \sigma_{22} \cdot \mathcal{L}_2(f)(x)) + \mathcal{L}_Q(h)(x, y)$. -/
theorem anisotropicKernel_smul_quadrantLaplace_eq (σ₁₁ σ₁₂ σ₂₂ : ℝ) {f h : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_eq : EqOn (anisotropicGen σ₁₁ σ₁₂ σ₂₂ f) h posQuadrant)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y)
    (hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y • quadrantLaplace f x y =
      (1 / 2 : ℝ) • (σ₁₁ • quadrantBoundaryLaplaceFst f y +
        σ₂₂ • quadrantBoundaryLaplaceSnd f x) + quadrantLaplace h x y := by
  have hgreen := quadrantLaplace_anisotropicGen σ₁₁ σ₁₂ σ₂₂ hf_reg hf_ax1 hf_ax2
    hf_int hfx_int hfy_int hfxx_int hfxy_int hfyy_int
  rw [quadrantLaplace_congr hf_eq] at hgreen
  have hhalf : (1 / 2 : ℝ) • (σ₁₁ • quadrantBoundaryLaplaceFst f y +
      σ₂₂ • quadrantBoundaryLaplaceSnd f x) =
      (σ₁₁ / 2) • quadrantBoundaryLaplaceFst f y +
        (σ₂₂ / 2) • quadrantBoundaryLaplaceSnd f x := by
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hhalf, hgreen]
  abel

/-- Homogeneous functional equation on a real Banach space $E$ for $\mathcal{G}_\Sigma$-harmonic
functions on $(0, \infty)^2$:
$\gamma_\Sigma(x, y) \cdot \mathcal{L}_Q(f)(x, y) =
\frac{1}{2}(\sigma_{11} \cdot \mathcal{L}_1(f)(y) + \sigma_{22} \cdot \mathcal{L}_2(f)(x))$. -/
theorem anisotropicKernel_smul_quadrantLaplace_eq_of_harmonic (σ₁₁ σ₁₂ σ₂₂ : ℝ)
    {f : ℝ × ℝ → E} {x y : ℝ}
    (hf_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 f p)
    (hf_ax1 : ∀ u > 0, f (u, 0) = 0)
    (hf_ax2 : ∀ v > 0, f (0, v) = 0)
    (hf_harm : ∀ p ∈ posQuadrant, anisotropicGen σ₁₁ σ₁₂ σ₂₂ f p = 0)
    (hf_int : QuadrantLaplaceIntegrableAt f x y)
    (hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) x y)
    (hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ f (p.1, v)) p.2) x y)
    (hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1) x y)
    (hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1) x y)
    (hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) x y) :
    anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y • quadrantLaplace f x y =
      (1 / 2 : ℝ) • (σ₁₁ • quadrantBoundaryLaplaceFst f y +
        σ₂₂ • quadrantBoundaryLaplaceSnd f x) := by
  have h := anisotropicKernel_smul_quadrantLaplace_eq σ₁₁ σ₁₂ σ₂₂ hf_reg hf_ax1 hf_ax2
    (h := 0) hf_harm hf_int hfx_int hfy_int hfxx_int hfxy_int hfyy_int
  rwa [quadrantLaplace_zero, add_zero] at h

end QuadrantLaplaceGreenIdentity
