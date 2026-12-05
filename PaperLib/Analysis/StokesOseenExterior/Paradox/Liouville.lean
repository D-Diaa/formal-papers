module

public import PaperLib.Analysis.PDE.IncompressibleFluid

import PaperLib.Analysis.StokesOseenExterior.ExteriorHardy.LerayCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exterior Planar Stokes Liouville Theorem

This module establishes the exterior planar Stokes Liouville uniqueness theorem and the
impossibility of nonzero constant far-field velocity:

1. **Planar polar divergence identity**: polar-frame trace decomposition and annulus divergence
   formula via radial and angular integration by parts.
2. **Exterior planar Stokes Liouville theorem** (`PDE.exterior_planar_stokes_liouville`,
   `PDE.exterior_planar_stokes_liouville_of_isClassicalDivergenceFreeOn`): for every homogeneous
   classical Stokes flow $(u, p)$ on $\{x \in \mathbb{R}^2 : \|x\| > a\}$ extending as
   $C^1 \times C^0$ up to $\|x\| = a$ with $u = 0$ on $\|x\| = a$ and sublinear spherical
   stress-velocity decay $R \sup_{\|x\| = R} (\nu \|D u(x)\| + |p(x)|) \|u(x)\| \to 0$ as
   $R \to +\infty$, both $D u$ and $u$ vanish identically.
3. **Stokes' paradox far-field impossibility**
   (`PDE.eq_zero_farField_of_exterior_planar_stokes`): no homogeneous classical exterior planar
   Stokes flow vanishing on $\|x\| = a$ with
   $R \sup_{\|x\| = R} (\nu \|D u(x)\| + |p(x)|) \to 0$ can converge to a nonzero constant
   far-field velocity $U \in \mathbb{R}^2 \setminus \{0\}$.

## Main declarations

* `PDE.exterior_planar_stokes_liouville`: exterior planar Stokes Liouville uniqueness under
  sublinear spherical stress-velocity decay.
* `PDE.exterior_planar_stokes_liouville_of_isClassicalDivergenceFreeOn`: carrier bridge from
  `TauCeti.PDE.IsClassicalDivergenceFreeOn` to `PDE.exterior_planar_stokes_liouville`.
* `PDE.eq_zero_farField_of_exterior_planar_stokes`: impossibility of nonzero constant far-field
  velocity for exterior planar Stokes flows under sublinear spherical stress decay.
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Exterior planar Stokes Liouville theorem -/

private lemma hasDerivAt_planarPolarVec (θ : ℝ) :
    HasDerivAt planarPolarVec (planarPolarPerp θ) θ := by
  rw [show planarPolarVec = fun t ↦
      Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1 from
      funext planarPolarVec_def,
    planarPolarPerp_def]
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

private lemma hasDerivAt_planarPolarPerp (θ : ℝ) :
    HasDerivAt planarPolarPerp (-planarPolarVec θ) θ := by
  rw [show planarPolarPerp = fun t ↦
      (-Real.sin t) • EuclideanSpace.single 0 1 + Real.cos t • EuclideanSpace.single 1 1 from
      funext planarPolarPerp_def]
  refine (((Real.hasDerivAt_sin θ).neg.smul_const _).add
    ((Real.hasDerivAt_cos θ).smul_const _)).congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma trace_eq_fin_two
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) A.toLinearMap =
      ⟪A (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ +
        ⟪A (EuclideanSpace.single 1 1), EuclideanSpace.single 1 1⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply, real_inner_comm]

private lemma polar_trace_decomp
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) A.toLinearMap =
      ⟪A (planarPolarVec θ), planarPolarVec θ⟫_ℝ +
        ⟪A (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : e0 = Real.cos θ • planarPolarVec θ - Real.sin θ • planarPolarPerp θ := by
    ext i; fin_cases i
    · simp [e0, EuclideanSpace.single]; linarith [Real.cos_sq_add_sin_sq θ]
    · simp [e0, EuclideanSpace.single]; ring
  have he1 : e1 = Real.sin θ • planarPolarVec θ + Real.cos θ • planarPolarPerp θ := by
    ext i; fin_cases i
    · simp [e1, EuclideanSpace.single]; ring
    · simp [e1, EuclideanSpace.single]; linarith [Real.cos_sq_add_sin_sq θ]
  rw [trace_eq_fin_two A]; change ⟪A e0, e0⟫_ℝ + ⟪A e1, e1⟫_ℝ = _
  rw [he0, he1]
  simp only [map_sub, map_add, map_smul, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  linear_combination
    (⟪A (planarPolarVec θ), planarPolarVec θ⟫_ℝ +
      ⟪A (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ) * Real.cos_sq_add_sin_sq θ

private def polarRadDeriv (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) : ℝ :=
  ⟪W (p.1 • planarPolarVec p.2), planarPolarVec p.2⟫_ℝ +
    p.1 * ⟪fderiv ℝ W (p.1 • planarPolarVec p.2) (planarPolarVec p.2), planarPolarVec p.2⟫_ℝ

private lemma polar_div_identity
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hW : DifferentiableAt ℝ W (r • planarPolarVec θ)) :
    HasDerivAt (fun s : ℝ ↦ s * ⟪W (s • planarPolarVec θ), planarPolarVec θ⟫_ℝ)
        (polarRadDeriv W (r, θ)) r ∧
      HasDerivAt (fun φ : ℝ ↦ ⟪W (r • planarPolarVec φ), planarPolarPerp φ⟫_ℝ)
        (r * ⟪fderiv ℝ W (r • planarPolarVec θ) (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ -
          ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ) θ ∧
      r * pointwiseDiv W (r • planarPolarVec θ) = polarRadDeriv W (r, θ) +
        (r * ⟪fderiv ℝ W (r • planarPolarVec θ) (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ -
          ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ) := by
  have hdr_pt : HasDerivAt (fun s : ℝ ↦ s • planarPolarVec θ) (planarPolarVec θ) r := by
    simpa [one_smul] using (hasDerivAt_id' r).smul_const (planarPolarVec θ)
  have hdW_r := hW.hasFDerivAt.comp_hasDerivAt r hdr_pt
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * ⟪W (s • planarPolarVec θ), planarPolarVec θ⟫_ℝ)
      (polarRadDeriv W (r, θ)) r :=
    ((hasDerivAt_id' r).fun_mul
      (hdW_r.inner ℝ (hasDerivAt_const r (planarPolarVec θ)))).congr_deriv
      (by simp [polarRadDeriv])
  have hdW_θ := hW.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_planarPolarVec θ).const_smul r)
  have hd2 : HasDerivAt (fun φ : ℝ ↦ ⟪W (r • planarPolarVec φ), planarPolarPerp φ⟫_ℝ)
      (r * ⟪fderiv ℝ W (r • planarPolarVec θ) (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ -
        ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ) θ :=
    (hdW_θ.inner ℝ (hasDerivAt_planarPolarPerp θ)).congr_deriv
      (by simp only [Function.comp_apply, Pi.smul_apply, map_smul, inner_smul_left,
        inner_neg_right, RCLike.conj_to_real]; ring)
  refine ⟨hd1, hd2, ?_⟩
  rw [pointwiseDiv_def, polar_trace_decomp (fderiv ℝ W (r • planarPolarVec θ)) θ, polarRadDeriv]
  ring

private lemma continuousAt_polarRadDeriv {a : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖})
    {p : ℝ × ℝ} (hp0 : 0 < p.1) (hpa : a < p.1) :
    ContinuousAt (polarRadDeriv W) p := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hp_mem : p.1 • planarPolarVec p.2 ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} := by
    rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hp0.le]
    exact hpa
  let μ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ q.1 • planarPolarVec q.2
  have hμ_at : ContinuousAt μ p :=
    (continuous_fst.smul (continuous_planarPolarVec.comp continuous_snd)).continuousAt
  have hW_at : ContinuousAt W (μ p) := hW.continuousOn.continuousAt (hopen.mem_nhds hp_mem)
  have hdW_at : ContinuousAt (fderiv ℝ W) (μ p) :=
    (hW.continuousOn_fderiv_of_isOpen hopen le_rfl).continuousAt (hopen.mem_nhds hp_mem)
  have hpv_at := (continuous_planarPolarVec.comp continuous_snd).continuousAt (x := p)
  exact (ContinuousAt.inner (𝕜 := ℝ) (ContinuousAt.comp hW_at hμ_at) hpv_at).add
    (continuous_fst.continuousAt.mul
      (ContinuousAt.inner (𝕜 := ℝ) ((ContinuousAt.comp hdW_at hμ_at).clm_apply hpv_at) hpv_at))

private lemma swap_polarRadDeriv_integral {a r₁ R : ℝ} (ha : 0 < a) (har₁ : a < r₁)
    (hr₁R : r₁ ≤ R) {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    (∫ r in r₁..R, ∫ θ in -Real.pi..Real.pi, polarRadDeriv W (r, θ)) =
      ∫ θ in -Real.pi..Real.pi, ∫ r in r₁..R, polarRadDeriv W (r, θ) := by
  have hr₁_pos : 0 < r₁ := ha.trans har₁
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hjoint_cont : ContinuousOn (polarRadDeriv W) (Icc r₁ R ×ˢ Icc (-Real.pi) Real.pi) :=
    fun p hp ↦ (continuousAt_polarRadDeriv hW
      (hr₁_pos.trans_le hp.1.1) (har₁.trans_le hp.1.1)).continuousWithinAt
  have hjoint_int : IntegrableOn (polarRadDeriv W)
      (uIoc r₁ R ×ˢ uIoc (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, uIoc_of_le hr₁R, uIoc_of_le hpi_le]
    exact (hjoint_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact intervalIntegral_intervalIntegral_swap (F := Function.curry (polarRadDeriv W)) hjoint_int

private lemma ftc_polarRadDeriv_radial {a r₁ R : ℝ} (ha : 0 < a) (har₁ : a < r₁)
    (hr₁R : r₁ ≤ R) {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) (θ : ℝ) :
    (∫ r in r₁..R, polarRadDeriv W (r, θ)) =
      R * ⟪W (R • planarPolarVec θ), planarPolarVec θ⟫_ℝ -
        r₁ * ⟪W (r₁ • planarPolarVec θ), planarPolarVec θ⟫_ℝ := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hr₁_pos : 0 < r₁ := ha.trans har₁
  let H : ℝ → ℝ := fun r ↦ r * ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ
  have hr_mem : ∀ r ∈ Icc r₁ R,
      r • planarPolarVec θ ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} := fun r hr ↦ by
    rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one,
      Real.norm_of_nonneg (hr₁_pos.trans_le hr.1).le]
    exact har₁.trans_le hr.1
  have hH_cont : ContinuousOn H (Icc r₁ R) :=
    continuousOn_id.mul (ContinuousOn.inner (𝕜 := ℝ) (hW.continuousOn.comp
      (continuous_id.smul continuous_const).continuousOn hr_mem) continuousOn_const)
  have hH_deriv : ∀ r ∈ Ioo r₁ R, HasDerivAt H (polarRadDeriv W (r, θ)) r :=
    fun r hr ↦ (polar_div_identity ((hW.contDiffAt (hopen.mem_nhds
      (hr_mem r (Ioo_subset_Icc_self hr)))).differentiableAt one_ne_zero)).1
  have hf_cont : ContinuousOn (fun r ↦ polarRadDeriv W (r, θ)) (Icc r₁ R) :=
    fun r hr ↦ (ContinuousAt.comp (f := fun s : ℝ ↦ (s, θ))
      (continuousAt_polarRadDeriv hW (hr₁_pos.trans_le hr.1) (har₁.trans_le hr.1))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁R hH_cont hH_deriv
    (hf_cont.intervalIntegrable_of_Icc (μ := volume) hr₁R)

private lemma slice_divergence_polar {a r : ℝ} (ha : 0 < a) (har : a < r)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    r * (∫ θ in -Real.pi..Real.pi, pointwiseDiv W (r • planarPolarVec θ)) =
      ∫ θ in -Real.pi..Real.pi, polarRadDeriv W (r, θ) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hr_pos : 0 < r := ha.trans har
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f_ang : ℝ → ℝ := fun θ ↦
    r * ⟪fderiv ℝ W (r • planarPolarVec θ) (planarPolarPerp θ), planarPolarPerp θ⟫_ℝ -
      ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ
  have hr_mem : ∀ θ : ℝ,
      r • planarPolarVec θ ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} := fun θ ↦ by
    rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hr_pos.le]
    exact har
  have hdiff_r : ∀ θ : ℝ, DifferentiableAt ℝ W (r • planarPolarVec θ) := fun θ ↦
    (hW.contDiffAt (hopen.mem_nhds (hr_mem θ))).differentiableAt one_ne_zero
  have hf_rad_cont : Continuous (fun θ ↦ polarRadDeriv W (r, θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      ContinuousAt.comp (f := fun φ : ℝ ↦ (r, φ))
        (continuousAt_polarRadDeriv hW hr_pos har)
        (continuous_const.prodMk continuous_id).continuousAt
  have hf_ang_cont : Continuous f_ang := by
    have hcW : Continuous (fun θ ↦ W (r • planarPolarVec θ)) :=
      hW.continuousOn.comp_continuous (continuous_planarPolarVec.const_smul r) hr_mem
    have hcdW : Continuous (fun θ ↦ fderiv ℝ W (r • planarPolarVec θ) (planarPolarPerp θ)) :=
      ((hW.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous
        (continuous_planarPolarVec.const_smul r) hr_mem).clm_apply continuous_planarPolarPerp
    exact (continuous_const.mul (Continuous.inner (𝕜 := ℝ) hcdW continuous_planarPolarPerp)).sub
      (Continuous.inner (𝕜 := ℝ) hcW continuous_planarPolarVec)
  have hang_zero : ∫ θ in -Real.pi..Real.pi, f_ang θ = 0 := by
    let G : ℝ → ℝ := fun θ ↦ ⟪W (r • planarPolarVec θ), planarPolarPerp θ⟫_ℝ
    have hG_cont : ContinuousOn G (Icc (-Real.pi) Real.pi) :=
      (Continuous.inner (𝕜 := ℝ)
        (hW.continuousOn.comp_continuous (continuous_planarPolarVec.const_smul r) hr_mem)
        continuous_planarPolarPerp).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi_le hG_cont
      (fun θ _ ↦ (polar_div_identity (hdiff_r θ)).2.1)
      (hf_ang_cont.intervalIntegrable (μ := volume) _ _)]
    have hpv : planarPolarVec Real.pi = planarPolarVec (-Real.pi) := by ext i; fin_cases i <;> simp
    have hpp : planarPolarPerp Real.pi = planarPolarPerp (-Real.pi) := by
      ext i; fin_cases i <;> simp
    simp [G, hpv, hpp]
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr fun θ _ ↦ (polar_div_identity (hdiff_r θ)).2.2,
    intervalIntegral.integral_add (hf_rad_cont.intervalIntegrable (μ := volume) _ _)
      (hf_ang_cont.intervalIntegrable (μ := volume) _ _), hang_zero, add_zero]

private lemma intervalIntegrable_polar_flux {a s : ℝ} (ha : 0 < a) (hs : a < s)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    IntervalIntegrable (fun θ ↦ s * ⟪W (s • planarPolarVec θ), planarPolarVec θ⟫_ℝ)
      volume (-Real.pi) Real.pi := by
  have hs_pos : 0 < s := ha.trans hs
  have hmem : ∀ θ : ℝ,
      s • planarPolarVec θ ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} := fun θ ↦ by
    rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hs_pos.le]
    exact hs
  have hcW : Continuous (fun θ ↦ W (s • planarPolarVec θ)) :=
    hW.continuousOn.comp_continuous (continuous_planarPolarVec.const_smul s) hmem
  exact (continuous_const.mul (Continuous.inner (𝕜 := ℝ) hcW
    continuous_planarPolarVec)).intervalIntegrable (μ := volume) _ _

private lemma annulus_divergence_polar {a r₁ R : ℝ} (ha : 0 < a) (har₁ : a < r₁) (hr₁R : r₁ ≤ R)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiffOn ℝ 1 W {x | a < ‖x‖}) :
    (∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}, pointwiseDiv W x) =
      R * (∫ θ in -Real.pi..Real.pi, ⟪W (R • planarPolarVec θ), planarPolarVec θ⟫_ℝ) -
        r₁ * (∫ θ in -Real.pi..Real.pi, ⟪W (r₁ • planarPolarVec θ), planarPolarVec θ⟫_ℝ) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hr₁_pos : 0 < r₁ := ha.trans har₁
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R} ⊆ {x | a < ‖x‖} :=
    fun x hx ↦ har₁.trans_le hx.1
  rw [integral_annulus_planarPolarVec hr₁_pos.le hr₁R
    ((continuousOn_pointwiseDiv hopen hW).mono hsub)]
  rw [intervalIntegral.integral_congr fun r hr ↦
      slice_divergence_polar ha (har₁.trans_le ((uIcc_of_le hr₁R ▸ hr).1)) hW,
    swap_polarRadDeriv_integral ha har₁ hr₁R hW,
    intervalIntegral.integral_congr fun θ _ ↦ ftc_polarRadDeriv_radial ha har₁ hr₁R hW θ,
    intervalIntegral.integral_sub (intervalIntegrable_polar_flux ha (har₁.trans_le hr₁R) hW)
      (intervalIntegrable_polar_flux ha har₁ hW),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Exterior planar Stokes Liouville theorem.** Let $a > 0$ and $\nu > 0$. If
$(u, p)$ solves the homogeneous classical Stokes system on $\{x \in \mathbb{R}^2 : \|x\| > a\}$,
extends as $u \in C^1(\{x : \|x\| \ge a\}; \mathbb{R}^2)$ and
$p \in C^0(\{x : \|x\| \ge a\}; \mathbb{R})$ with $u(x) = 0$ on $\|x\| = a$, and satisfies
$R \sup_{\|x\| = R} (\nu \|D u(x)\| + |p(x)|) \|u(x)\| \to 0$ as $R \to +\infty$, then
$D u(x) = 0$ for all $\|x\| > a$ and $u(x) = 0$ for all $\|x\| \ge a$. -/
theorem exterior_planar_stokes_liouville
    {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu2 : ContDiffOn ℝ 2 u {x | a < ‖x‖})
    (hp_diff : DifferentiableOn ℝ p {x | a < ‖x‖})
    (hu1 : ContDiffOn ℝ 1 u {x | a ≤ ‖x‖})
    (hp_cont : ContinuousOn p {x | a ≤ ‖x‖})
    (hdiv : ∀ x, a < ‖x‖ → pointwiseDiv u x = 0)
    (hstokes : ∀ x, a < ‖x‖ → -(ν • Δ u x) + ∇ p x = 0)
    (hbc : ∀ x, ‖x‖ = a → u x = 0)
    (hdecay : Tendsto (fun R : ℝ ↦
      R * sSup ((fun x ↦ (ν * ‖fderiv ℝ u x‖ + |p x|) * ‖u x‖) '' Metric.sphere 0 R))
      atTop (𝓝 0)) :
    (∀ x, a < ‖x‖ → fderiv ℝ u x = 0) ∧ (∀ x, a ≤ ‖x‖ → u x = 0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | a < ‖x‖}
  let Ωbar : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ν • (fderiv ℝ u x).adjoint (u x) - p x • u x
  have hW_cd1 : ContDiffOn ℝ 1 W Ω := contDiffOn_stress_energy hu2 hp_diff hstokes
  let Flux : ℝ → ℝ := fun r ↦
    r * ∫ θ in -Real.pi..Real.pi, ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ
  have hFlux_inner : Tendsto Flux (𝓝[>] a) (𝓝 0) := by
    let R₀ : ℝ := a + 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}
    have hK_compact : IsCompact K := isCompact_annulus a R₀
    have hK_sub : K ⊆ Ωbar := fun x hx ↦ hx.1
    obtain ⟨M_du, hM_du⟩ := hK_compact.exists_bound_of_continuousOn
      ((hu1.continuousOn_fderivWithin (uniqueDiffOn_Ici_norm ha) le_rfl).mono hK_sub)
    obtain ⟨M_p, hM_p⟩ := hK_compact.exists_bound_of_continuousOn (hp_cont.mono hK_sub)
    have hpt_K : a • planarPolarVec 0 ∈ K :=
      ⟨by rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg ha.le],
       by rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg ha.le]; linarith⟩
    have hM_du_nn : 0 ≤ M_du := (norm_nonneg _).trans (hM_du _ hpt_K)
    have hM_p_nn : 0 ≤ M_p := (norm_nonneg _).trans (hM_p _ hpt_K)
    have hu_unif := Metric.uniformContinuousOn_iff.mp
      (hK_compact.uniformContinuousOn_of_continuous (hu1.continuousOn.mono hK_sub))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C_bd : ℝ := 2 * Real.pi * R₀ * (ν * M_du + M_p + 1)
    have hC_pos : 0 < C_bd := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := hu_unif (ε / C_bd) (div_pos hε hC_pos)
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (lt_add_one a) (by linarith : a < a + δ))))]
      with r ⟨har, hr_lt⟩
    have hr_pos : 0 < r := ha.trans har
    have hr_le : r ≤ R₀ := (hr_lt.trans_le (min_le_left _ _)).le
    have hr_δ : r - a < δ := by linarith [hr_lt.trans_le (min_le_right R₀ (a + δ))]
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hint_cont : Continuous (fun θ ↦ ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ)
        (hW_cd1.continuousOn.comp_continuous (continuous_planarPolarVec.const_smul r) fun θ ↦ by
          rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hr_pos.le]
          exact har)
        continuous_planarPolarVec
    have hpt_bd : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        |⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ| ≤ (ν * M_du + M_p) * (ε / C_bd) := by
      intro θ _
      let x := r • planarPolarVec θ; let x_a := a • planarPolarVec θ
      have hx_norm : ‖x‖ = r := by
        rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hr_pos.le]
      have hxa_norm : ‖x_a‖ = a := by
        rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg ha.le]
      have hx_K : x ∈ K := ⟨by rw [hx_norm]; exact har.le, by rw [hx_norm]; exact hr_le⟩
      have hxa_K : x_a ∈ K := ⟨by rw [hxa_norm], by rw [hxa_norm]; linarith⟩
      have hfd_eq : fderiv ℝ u x = fderivWithin ℝ u Ωbar x :=
        (fderivWithin_of_mem_nhds (Filter.mem_of_superset
          (hΩ_open.mem_nhds (by rw [mem_ofPred_eq, hx_norm]; exact har))
          fun y (hy : a < ‖y‖) ↦ show a ≤ ‖y‖ from hy.le)).symm
      have hdu_le : ‖fderiv ℝ u x‖ ≤ M_du := by rw [hfd_eq]; exact hM_du x hx_K
      have hp_le : |p x| ≤ M_p := by simpa [Real.norm_eq_abs] using hM_p x hx_K
      have hdist : dist x x_a < δ := by
        rw [dist_eq_norm, show x - x_a = (r - a) • planarPolarVec θ by simp [x, x_a, sub_smul],
          norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr har.le)]
        exact hr_δ
      have hu_lt : ‖u x‖ ≤ ε / C_bd := by
        have h1 := hδ x hx_K x_a hxa_K hdist
        rw [hbc x_a hxa_norm, dist_zero_right] at h1; exact h1.le
      exact (abs_inner_stress_energy_le hν x (norm_planarPolarVec θ)).trans (by gcongr)
    have hint_abs : |∫ θ in -Real.pi..Real.pi, ⟪W (r • planarPolarVec θ), planarPolarVec θ⟫_ℝ| ≤
        2 * Real.pi * ((ν * M_du + M_p) * (ε / C_bd)) :=
      (intervalIntegral.abs_integral_le_integral_abs hpi_le).trans
        ((intervalIntegral.integral_mono_on hpi_le
          (hint_cont.abs.intervalIntegrable (μ := volume) _ _)
          (intervalIntegrable_const (μ := volume)) hpt_bd).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
    rw [Real.dist_eq, sub_zero]
    have hFlux_le : |Flux r| ≤ 2 * Real.pi * R₀ * (ν * M_du + M_p) * (ε / C_bd) := by
      dsimp only [Flux]; rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul hr_le hint_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum_lt : 2 * Real.pi * R₀ * (ν * M_du + M_p) < C_bd := by
      dsimp only [C_bd]; nlinarith [Real.pi_pos]
    exact hFlux_le.trans_lt ((mul_lt_mul_of_pos_right hnum_lt (div_pos hε hC_pos)).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne'))
  have hFlux_outer : Tendsto Flux atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hdecay.const_mul (2 * Real.pi))
    filter_upwards [eventually_gt_atTop a] with R hRa
    have hR_pos : 0 < R := ha.trans hRa
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    let g_bd : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (ν * ‖fderiv ℝ u x‖ + |p x|) * ‖u x‖
    have hs_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ Ω := fun x hx ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx; rw [mem_ofPred_eq, hx]; exact hRa
    have hg_cont : ContinuousOn g_bd (Metric.sphere 0 R) :=
      ((continuousOn_const.mul
        (((hu2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousOn_fderiv_of_isOpen
          hΩ_open le_rfl).mono hs_sub).norm).add
        (hp_cont.mono fun x hx ↦ show a ≤ ‖x‖ from le_of_lt (hs_sub hx)).abs).mul
        (hu2.continuousOn.mono hs_sub).norm
    have hbdd : BddAbove (g_bd '' Metric.sphere 0 R) :=
      (isCompact_sphere 0 R).bddAbove_image hg_cont
    have hint_cont : Continuous (fun θ ↦ ⟪W (R • planarPolarVec θ), planarPolarVec θ⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ)
        (hW_cd1.continuousOn.comp_continuous (continuous_planarPolarVec.const_smul R) fun θ ↦ by
          rw [mem_ofPred_eq, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR_pos.le]
          exact hRa)
        continuous_planarPolarVec
    have hpt_le : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        |⟪W (R • planarPolarVec θ), planarPolarVec θ⟫_ℝ| ≤ sSup (g_bd '' Metric.sphere 0 R) :=
      fun θ _ ↦ (abs_inner_stress_energy_le hν _ (norm_planarPolarVec θ)).trans
        (le_csSup hbdd (mem_image_of_mem g_bd (by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_planarPolarVec, mul_one,
            Real.norm_of_nonneg hR_pos.le])))
    have hint_abs : |∫ θ in -Real.pi..Real.pi, ⟪W (R • planarPolarVec θ), planarPolarVec θ⟫_ℝ| ≤
        2 * Real.pi * sSup (g_bd '' Metric.sphere 0 R) :=
      (intervalIntegral.abs_integral_le_integral_abs hpi_le).trans
        ((intervalIntegral.integral_mono_on hpi_le
          (hint_cont.abs.intervalIntegrable (μ := volume) _ _)
          (intervalIntegrable_const (μ := volume)) hpt_le).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
    rw [Real.norm_eq_abs]; dsimp only [Flux]; rw [abs_mul, abs_of_pos hR_pos]
    exact (mul_le_mul_of_nonneg_left hint_abs hR_pos.le).trans_eq (by ring)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact exterior_stokes_liouville_of_annulus_flux (μ := volume) hrank ha hν
    hu2 hp_diff hu1.continuousOn hdiv hstokes hbc
    (fun har₁ hr₁R ↦ annulus_divergence_polar ha har₁ hr₁R hW_cd1)
    hFlux_inner hFlux_outer

/-- **Stokes' paradox far-field impossibility corollary.** No homogeneous classical exterior
planar Stokes flow on $\{x \in \mathbb{R}^2 : \|x\| \ge a\}$ ($a > 0$, $\nu > 0$) vanishing on
$\|x\| = a$ with $R \sup_{\|x\| = R} (\nu \|D u(x)\| + |p(x)|) \to 0$ as $R \to +\infty$ can
converge to a nonzero constant far-field velocity $U \in \mathbb{R}^2$ as $\|x\| \to +\infty$:
any such asymptotic velocity necessarily satisfies $U = 0$. -/
theorem eq_zero_farField_of_exterior_planar_stokes
    {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2)}
    (hu2 : ContDiffOn ℝ 2 u {x | a < ‖x‖})
    (hp_diff : DifferentiableOn ℝ p {x | a < ‖x‖})
    (hu1 : ContDiffOn ℝ 1 u {x | a ≤ ‖x‖})
    (hp_cont : ContinuousOn p {x | a ≤ ‖x‖})
    (hdiv : ∀ x, a < ‖x‖ → pointwiseDiv u x = 0)
    (hstokes : ∀ x, a < ‖x‖ → -(ν • Δ u x) + ∇ p x = 0)
    (hbc : ∀ x, ‖x‖ = a → u x = 0)
    (hfar : Tendsto u (cocompact _) (𝓝 U))
    (hstress : Tendsto (fun R : ℝ ↦
      R * sSup ((fun x ↦ ν * ‖fderiv ℝ u x‖ + |p x|) '' Metric.sphere 0 R))
      atTop (𝓝 0)) :
    U = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  obtain ⟨K_c, hK_compact, hK_sub⟩ :=
    mem_cocompact.mp (hfar.norm.eventually (Iio_mem_nhds (lt_add_one ‖U‖)))
  obtain ⟨R_K, hR_K⟩ := hK_compact.isBounded.subset_closedBall 0
  let R_b : ℝ := max a (max 0 R_K) + 1
  have hRb_gt_a : a < R_b := by dsimp [R_b]; linarith [le_max_left a (max 0 R_K)]
  have hu_bound : ∀ x : EuclideanSpace ℝ (Fin 2), R_b ≤ ‖x‖ → ‖u x‖ ≤ ‖U‖ + 1 := fun x hx ↦ by
    have hx_not_ball : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_K := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      dsimp [R_b] at hx
      linarith [le_max_right 0 R_K, le_max_right a (max 0 R_K)]
    exact (hK_sub fun hxK ↦ hx_not_ball (hR_K hxK)).le
  have hdecay : Tendsto (fun R : ℝ ↦
      R * sSup ((fun x ↦ (ν * ‖fderiv ℝ u x‖ + |p x|) * ‖u x‖) '' Metric.sphere 0 R))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hstress.const_mul (‖U‖ + 1))
    filter_upwards [eventually_ge_atTop R_b] with R hR
    have hRa : a < R := hRb_gt_a.trans_le hR
    have hR_pos : 0 < R := ha.trans hRa
    let f_st : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ν * ‖fderiv ℝ u x‖ + |p x|
    let g_bd : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f_st x * ‖u x‖
    have hs_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ Ω := fun x hx ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx; rw [mem_ofPred_eq, hx]; exact hRa
    have hf_cont : ContinuousOn f_st (Metric.sphere 0 R) :=
      (continuousOn_const.mul
        (((hu2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousOn_fderiv_of_isOpen
          hΩ_open le_rfl).mono hs_sub).norm).add
        (hp_cont.mono fun x hx ↦ show a ≤ ‖x‖ from le_of_lt (hs_sub hx)).abs
    have hbdd_f : BddAbove (f_st '' Metric.sphere 0 R) :=
      (isCompact_sphere 0 R).bddAbove_image hf_cont
    have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R).Nonempty :=
      ⟨R • planarPolarVec 0, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_planarPolarVec, mul_one,
          Real.norm_of_nonneg hR_pos.le]⟩
    have hg_nonneg : 0 ≤ sSup (g_bd '' Metric.sphere 0 R) := by
      obtain ⟨x₀, hx₀⟩ := hsp_ne
      exact (mul_nonneg (by positivity : 0 ≤ f_st x₀) (norm_nonneg (u x₀))).trans
        (le_csSup ((isCompact_sphere 0 R).bddAbove_image
          (hf_cont.mul (hu2.continuousOn.mono hs_sub).norm)) (mem_image_of_mem g_bd hx₀))
    have hg_le : sSup (g_bd '' Metric.sphere 0 R) ≤
        (‖U‖ + 1) * sSup (f_st '' Metric.sphere 0 R) := by
      refine csSup_le (hsp_ne.image g_bd) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hux : ‖u x‖ ≤ ‖U‖ + 1 := hu_bound x (by
        rw [Metric.mem_sphere, dist_zero_right] at hx; linarith)
      have hfx_nn : 0 ≤ f_st x := by dsimp [f_st]; positivity
      have hfx_le := le_csSup hbdd_f (mem_image_of_mem f_st hx)
      exact (mul_le_mul_of_nonneg_left hux hfx_nn).trans
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hfx_le (by positivity)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR_pos.le hg_nonneg)]
    exact (mul_le_mul_of_nonneg_left hg_le hR_pos.le).trans_eq (by ring)
  have hu_zero := (exterior_planar_stokes_liouville ha hν hu2 hp_diff hu1 hp_cont
    hdiv hstokes hbc hdecay).2
  let ray : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (a + (n : ℝ) + 1) • planarPolarVec 0
  have hray_norm : ∀ n, ‖ray n‖ = (n : ℝ) + (a + 1) := fun n ↦ by
    have hpos : 0 < a + (n : ℝ) + 1 := by positivity
    rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hpos.le]; ring
  have hray_cocomp : Tendsto ray atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr
      fun n ↦ (hray_norm n).symm
  exact tendsto_nhds_unique (hfar.comp hray_cocomp)
    (tendsto_const_nhds.congr fun n ↦ (hu_zero (ray n) (by
      rw [hray_norm]; linarith [Nat.cast_nonneg (α := ℝ) n])).symm)

/-- **Exterior planar Stokes Liouville theorem (via `IsClassicalDivergenceFreeOn`).**
Bridges `exterior_planar_stokes_liouville` to the canonical divergence-free predicate
`TauCeti.PDE.IsClassicalDivergenceFreeOn`. -/
theorem exterior_planar_stokes_liouville_of_isClassicalDivergenceFreeOn
    {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu2 : ContDiffOn ℝ 2 u {x | a < ‖x‖})
    (hp_diff : DifferentiableOn ℝ p {x | a < ‖x‖})
    (hu1 : ContDiffOn ℝ 1 u {x | a ≤ ‖x‖})
    (hp_cont : ContinuousOn p {x | a ≤ ‖x‖})
    (hdiv : IsClassicalDivergenceFreeOn {x | a < ‖x‖} u)
    (hstokes : ∀ x, a < ‖x‖ → -(ν • Δ u x) + ∇ p x = 0)
    (hbc : ∀ x, ‖x‖ = a → u x = 0)
    (hdecay : Tendsto (fun R : ℝ ↦
      R * sSup ((fun x ↦ (ν * ‖fderiv ℝ u x‖ + |p x|) * ‖u x‖) '' Metric.sphere 0 R))
      atTop (𝓝 0)) :
    (∀ x, a < ‖x‖ → fderiv ℝ u x = 0) ∧ (∀ x, a ≤ ‖x‖ → u x = 0) :=
  exterior_planar_stokes_liouville ha hν hu2 hp_diff hu1 hp_cont
    (fun _ hx ↦ hdiv.pointwiseDiv_eq_zero hx) hstokes hbc hdecay

end PDE
