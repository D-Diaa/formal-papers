module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryChart
public import PaperLib.Analysis.PDE.MongeAmpere.SavinHolder
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Boundary Strip Laplacian Integral Estimate `(E2)`

This module proves Pillar 2b of the De Philippis–Figalli–Savin / Savin global `W^{2, 1+ε}` proof:
for a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), there exist universal `r₀ > 0` and
`C_strip > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)` with `det D²u ≤ Lam` and `C³`
boundary datum `φ` bounded by `Mφ` satisfies
`∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (C_strip * r^(1/(n+1)))`
for all `0 < r ≤ r₀`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open PaperLib.Analysis.PDE.MongeAmpere
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section SingleChartStrip

/-- A function that is continuous on a compact subset `K ⊆ Ω` and vanishes on `Ω \ K` is
integrable on `Ω`. -/
private lemma integrableOn_of_continuousOn_compact_support {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩo : IsOpen Ω) (hK_cpt : IsCompact K) (_hK_sub : K ⊆ Ω)
    (hf_cont : ContinuousOn f K) (hf_zero : ∀ x ∈ Ω, x ∉ K → f x = 0) :
    IntegrableOn f Ω := by
  classical
  let g : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator f
  have hg_K : IntegrableOn g K :=
    (hf_cont.integrableOn_compact hK_cpt).congr_fun
      (fun x hx ↦ (indicator_of_mem hx f).symm) hK_cpt.measurableSet
  have hg_all : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx ↦ by
      by_contra hnot; exact hx (indicator_of_notMem hnot f)).1 hg_K
  exact hg_all.integrableOn.congr_fun (fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK f
    · change K.indicator f x = f x
      rw [indicator_of_notMem hxK f, hf_zero x hx hxK]) hΩo.measurableSet

/-- Tangential-normal change of variables and 1D Hölder cancellation bound for the `χ'` term `T2`
in a single boundary-flattening chart `chart`. -/
private lemma single_chart_t2_bound {m : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c_g M_g L₀ r_nt C_grad M_cone L_ζ M_b r_c ε : ℝ}
    {kLip kJac lJac mGradRho lGradRho : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hΩo : IsOpen Ω) (hcg_pos : 0 < c_g) (hMg_pos : 0 < M_g) (hL₀_pos : 0 < L₀)
    (hCgrad_pos : 0 < C_grad) (hLζ_pos : 0 < L_ζ) (hMb_pos : 0 < M_b)
    (hrc_pos : 0 < r_c) (hε : 0 < ε) (h2ε : 2 * ε ≤ r_c)
    (hKlip_p : 0 < kLip) (hKjac_p : 0 < kJac) (hLjac_p : 0 < lJac)
    (_hMgrad_p : 0 < mGradRho) (_hLgrad_p : 0 < lGradRho)
    (chart : BoundaryFlatteningChart 3 Ω W ρ z₀)
    (hdet_cont : ContinuousOn (fun y ↦ (fderiv ℝ chart.Ψ y).det)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius))
    (hdet_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      |(fderiv ℝ chart.Ψ y).det| ≤ kJac)
    (hdet_lip : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        |(fderiv ℝ chart.Ψ y).det - (fderiv ℝ chart.Ψ z).det| ≤ lJac * ‖y - z‖)
    (hgradρ_cont : ContinuousOn (fun y ↦ ∇ ρ (chart.Ψ y))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius))
    (hgradρ_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      ‖∇ ρ (chart.Ψ y)‖ ≤ mGradRho)
    (hgradρ_lip : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ‖∇ ρ (chart.Ψ y) - ∇ ρ (chart.Ψ z)‖ ≤ lGradRho * ‖y - z‖)
    (hfiber_cone : ∀ {y₀ y_s : EuclideanSpace ℝ (Fin (m + 1))},
      y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius →
      y_s ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius →
      y₀ 0 = 0 → 0 < y_s 0 →
      (∀ j : Fin (m + 1), j ≠ 0 → y_s j = y₀ j) →
      let z := chart.Ψ y₀
      let x := chart.Ψ y_s
      let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
      let x₁ := ⟪x - z, e₁⟫_ℝ
      let x' := (x - z) - x₁ • e₁
      z ∈ frontier Ω ∧ x ∈ Ω ∧
        (c_g / M_g) * y_s 0 ≤ x₁ ∧ x₁ ≤ kLip * y_s 0 ∧
        ‖x - z‖ ≤ kLip * y_s 0 ∧ ‖x'‖ ≤ (kLip * M_g / c_g) * x₁)
    (hMcone_ge : kLip * M_g / c_g ≤ M_cone)
    (h2rc_le1 : 2 * r_c ≤ 1)
    (h2rc_le_δ : 2 * r_c ≤ chart.chartRadius - chart.innerChartRadius)
    (h2rc_le_rnt : kLip * (2 * r_c) ≤ r_nt)
    (ζ : ContDiffBump z₀)
    (hζ_out : ∀ x, x ∉ closedBall z₀ chart.domainRadius → ζ x = 0)
    (hζ_lip : ∀ x y : EuclideanSpace ℝ (Fin (m + 1)), |ζ x - ζ y| ≤ L_ζ * ‖x - y‖)
    (cutoff : SmoothCutoff 1 2)
    (hb_le : ∀ t, cutoff.density t ≤ M_b)
    (hgradu_cont : ContinuousOn (∇ u) Ω) (hgrad_u : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀)
    (hnt_grad : ∀ z ∈ frontier Ω,
      let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
      ∃ p₀ : EuclideanSpace ℝ (Fin (m + 1)),
        ∀ x ∈ Ω,
          let x₁ := ⟪x - z, e₁⟫_ℝ
          let x' := (x - z) - x₁ • e₁
          0 < x₁ → x₁ ≤ r_nt → ‖x'‖ ≤ M_cone * x₁ →
          ‖∇ u x - p₀‖ ≤ C_grad * x₁ ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) :
    let e_prod : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
    let B_m : Set (Fin m → ℝ) := {y' : Fin m → ℝ | ‖e_prod.symm (0, y')‖ < chart.innerChartRadius}
    let β : ℝ := (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
    let C_fiber : ℝ :=
      (lJac + kJac * L_ζ * kLip) * (L₀ * mGradRho) +
        kJac * (C_grad * kLip ^ β * mGradRho + L₀ * lGradRho)
    |∫ x in Ω, (cutoff.density (-(‖∇ ρ z₀‖⁻¹ * ρ x) / ε) / ε -
        cutoff.density (-(‖∇ ρ z₀‖⁻¹ * ρ x) / r_c) / r_c) *
        (ζ x * ⟪∇ u x, ∇ ρ x⟫_ℝ)| ≤
      (volume B_m).toReal * (2 * C_fiber * (2 * r_c) ^ β) := by
  intro e_prod B_m β C_fiber
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith
  have hCfiber_pos : 0 < C_fiber := by positivity
  -- Coordinate and measure-preservation properties of `e_prod`.
  have he_mp : MeasurePreserving e_prod volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have he_mp_symm : MeasurePreserving e_prod.symm (volume.prod volume) volume := he_mp.symm
  have he_symm_apply : ∀ (s : ℝ) (y' : Fin m → ℝ),
      e_prod.symm (s, y') =
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) s y') :=
    fun s y' ↦ by
      simp only [e_prod, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
  have he_symm_zero : ∀ (s : ℝ) (y' : Fin m → ℝ), e_prod.symm (s, y') 0 = s := fun s y' ↦ by
    rw [he_symm_apply]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) 0 s y'
  have he_symm_succ : ∀ (s : ℝ) (y' : Fin m → ℝ) (j : Fin m),
      e_prod.symm (s, y') j.succ = y' j := fun s y' j ↦ by
    rw [he_symm_apply]
    simp
  have he_symm_cont : Continuous e_prod.symm := by
    have hpi : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) p.1 p.2) := by
      refine continuous_pi fun j ↦ ?_
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa only [Fin.insertNth_apply_same] using continuous_fst
      · have heq : (fun p : ℝ × (Fin m → ℝ) ↦
              Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) p.1 p.2 k.succ) =
            fun p ↦ p.2 k := by
          ext p; simp
        rw [heq]; exact (continuous_apply k).comp continuous_snd
    have hfun : (e_prod.symm : ℝ × (Fin m → ℝ) → E) =
        fun p ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) p.1 p.2) :=
      funext fun ⟨s, y'⟩ ↦ he_symm_apply s y'
    rw [hfun]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp hpi
  let e₀ : E := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0 from
      (EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ 0).symm]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 0
  have he_symm_sub : ∀ (s : ℝ) (y' : Fin m → ℝ),
      e_prod.symm (s, y') - e_prod.symm (0, y') = s • e₀ := fun s y' ↦ by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      change e_prod.symm (s, y') 0 - e_prod.symm (0, y') 0 = s * e₀ 0
      rw [he_symm_zero, he_symm_zero, he₀0]; ring
    · have he₀k : e₀ k.succ = 0 := by simp [e₀, EuclideanSpace.single]
      change e_prod.symm (s, y') k.succ - e_prod.symm (0, y') k.succ = s * e₀ k.succ
      rw [he_symm_succ, he_symm_succ, he₀k]; ring
  have he_symm_dist : ∀ (s : ℝ) (y' : Fin m → ℝ),
      ‖e_prod.symm (s, y') - e_prod.symm (0, y')‖ = |s| := fun s y' ↦ by
    rw [he_symm_sub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have he_zero_le : ∀ y : E, ‖e_prod.symm (0, (e_prod y).2)‖ ≤ ‖y‖ := fun y ↦ by
    have hcoord : ∀ j : Fin (m + 1), ‖e_prod.symm (0, (e_prod y).2) j‖ ≤ ‖y j‖ := fun j ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · rw [he_symm_zero, norm_zero]; exact norm_nonneg _
      · have hk : e_prod.symm (0, (e_prod y).2) k.succ = y k.succ := by
          rw [he_symm_succ]
          have h1 := congrFun (congrArg WithLp.ofLp (e_prod.symm_apply_apply y)) k.succ
          have h2 := he_symm_succ (e_prod y).1 (e_prod y).2 k
          exact h2.symm.trans h1
        rw [hk]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
  have hBm_open : IsOpen B_m := by
    have hcont : Continuous (fun y' : Fin m → ℝ ↦ ‖e_prod.symm (0, y')‖) :=
      (he_symm_cont.comp (continuous_const.prodMk continuous_id)).norm
    exact isOpen_lt hcont continuous_const
  have hBm_fin : volume B_m < ⊤ := by
    have hsub : B_m ⊆ closedBall (0 : Fin m → ℝ) chart.innerChartRadius := fun y' hy' ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg chart.innerChartRadius_pos.le]
      intro j
      have h1 : ‖y' j‖ = ‖e_prod.symm (0, y') j.succ‖ := by rw [he_symm_succ]
      rw [h1]
      exact (PiLp.norm_apply_le (e_prod.symm (0, y')) j.succ).trans (le_of_lt hy')
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  -- Product chart box `P_box = Ioo 0 (2 * r_c) ×ˢ B_m` and `S_y = e_prod.symm '' P_box`.
  set P_box : Set (ℝ × (Fin m → ℝ)) := Ioo (0 : ℝ) (2 * r_c) ×ˢ B_m
  set S_y : Set E := e_prod.symm '' P_box
  have hSy_meas : MeasurableSet S_y :=
    e_prod.symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioo.prod hBm_open.measurableSet)
  have hbox_fiber : ∀ s ∈ Ioo (0 : ℝ) (2 * r_c), ∀ y' ∈ B_m,
      e_prod.symm (0, y') ∈ closedBall (0 : E) chart.chartRadius ∧
      e_prod.symm (s, y') ∈ closedBall (0 : E) chart.chartRadius ∧
      (∀ j : Fin (m + 1), j ≠ 0 → e_prod.symm (s, y') j = e_prod.symm (0, y') j) :=
    fun s hs y' hy' ↦ by
      have hy'_lt : ‖e_prod.symm (0, y')‖ < chart.innerChartRadius := hy'
      have hy₀_mem : e_prod.symm (0, y') ∈ closedBall (0 : E) chart.chartRadius := by
        rw [mem_closedBall_zero_iff]
        linarith [hy'_lt, chart.innerChartRadius_lt_chartRadius]
      have hys_mem : e_prod.symm (s, y') ∈ closedBall (0 : E) chart.chartRadius := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_le_norm_add_norm_sub (e_prod.symm (0, y')) (e_prod.symm (s, y'))
        rw [norm_sub_rev, he_symm_dist, abs_of_pos hs.1] at htri
        linarith [hy'_lt, hs.2, h2rc_le_δ]
      have hcoords : ∀ j : Fin (m + 1), j ≠ 0 →
          e_prod.symm (s, y') j = e_prod.symm (0, y') j := fun j hj ↦ by
        refine Fin.cases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) j hj
        rw [he_symm_succ, he_symm_succ]
      exact ⟨hy₀_mem, hys_mem, hcoords⟩
  have hSy_clR : S_y ⊆ closedBall (0 : E) chart.chartRadius := by
    rintro y ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    exact (hbox_fiber s hs y' hy').2.1
  have hΨSy_Ω : chart.Ψ '' S_y ⊆ Ω := by
    rintro x ⟨y, ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩, rfl⟩
    obtain ⟨hy₀_m, hys_m, hcoords⟩ := hbox_fiber s hs y' hy'
    exact (hfiber_cone hy₀_m hys_m
      (he_symm_zero 0 y') (by rw [he_symm_zero]; exact hs.1) hcoords).2.1
  -- `T2` vanishes on `Ω \ chart.Ψ '' S_y`.
  set s_fn : E → ℝ := fun x ↦ -(‖∇ ρ z₀‖⁻¹ * ρ x)
  set T2 : E → ℝ := fun x ↦
    (cutoff.density (s_fn x / ε) / ε - cutoff.density (s_fn x / r_c) / r_c) *
      (ζ x * ⟪∇ u x, ∇ ρ x⟫_ℝ)
  have hT2_zero_diff : ∀ x ∈ Ω \ chart.Ψ '' S_y, T2 x = 0 := fun x ⟨_, hxnot⟩ ↦ by
    by_contra hne
    have hball : x ∈ closedBall z₀ chart.domainRadius := by
      by_contra hnot
      exact hne (by dsimp only [T2]; rw [hζ_out x hnot, zero_mul, mul_zero])
    have hs_mem : s_fn x ∈ Ioo (0 : ℝ) (2 * r_c) := by
      by_cases hb1 : cutoff.density (s_fn x / ε) = 0
      · have hb2 : cutoff.density (s_fn x / r_c) ≠ 0 := by
          intro h2; exact hne (by dsimp only [T2]; rw [hb1, h2]; norm_num)
        have hI : s_fn x / r_c ∈ Ioo (1 : ℝ) 2 := by
          by_contra hnot; exact hb2 (cutoff.density_eq_zero_of_notMem hnot)
        exact ⟨by have := (lt_div_iff₀ hrc_pos).1 hI.1; linarith,
               by have := (div_lt_iff₀ hrc_pos).1 hI.2; linarith⟩
      · have hI : s_fn x / ε ∈ Ioo (1 : ℝ) 2 := by
          by_contra hnot; exact hb1 (cutoff.density_eq_zero_of_notMem hnot)
        exact ⟨by have := (lt_div_iff₀ hε).1 hI.1; linarith,
               by have := (div_lt_iff₀ hε).1 hI.2; linarith⟩
    set y : E := chart.Φ x
    have hy_ball : y ∈ ball (0 : E) chart.innerChartRadius := chart.mapsTo_Φ hball
    have hy0 : y 0 = s_fn x := chart.Φ_coord x (chart.closedBall_domainRadius_subset hball)
    have hΨy : chart.Ψ y = x := chart.left_inv x hball
    have hp1 : (e_prod y).1 ∈ Ioo (0 : ℝ) (2 * r_c) := by
      have heq : (e_prod y).1 = y 0 := by
        rw [← he_symm_zero (e_prod y).1 (e_prod y).2, e_prod.symm_apply_apply]
      rw [heq, hy0]; exact hs_mem
    have hp2 : (e_prod y).2 ∈ B_m :=
      lt_of_le_of_lt (he_zero_le y) (mem_ball_zero_iff.1 hy_ball)
    have hy_Sy : y ∈ S_y := ⟨e_prod y, ⟨hp1, hp2⟩, e_prod.symm_apply_apply y⟩
    exact hxnot ⟨y, hy_Sy, hΨy⟩
  -- Change of variables `Ω → chart.Ψ '' S_y → S_y → P_box → B_m ×ˢ Ioo 0 (2 * r_c)`.
  set G : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    |(fderiv ℝ chart.Ψ (e_prod.symm p)).det| *
      (ζ (chart.Ψ (e_prod.symm p)) *
        ⟪∇ u (chart.Ψ (e_prod.symm p)), ∇ ρ (chart.Ψ (e_prod.symm p))⟫_ℝ)
  set H : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    (cutoff.density (p.1 / ε) / ε - cutoff.density (p.1 / r_c) / r_c) * G p
  have hH_eq : ∀ p ∈ P_box,
      |(fderiv ℝ chart.Ψ (e_prod.symm p)).det| * T2 (chart.Ψ (e_prod.symm p)) = H p :=
    fun ⟨s, y'⟩ ⟨hs, hy'⟩ ↦ by
      have hys_m := (hbox_fiber s hs y' hy').2.1
      have hs_eq : s_fn (chart.Ψ (e_prod.symm (s, y'))) = s := by
        dsimp only [s_fn]
        rw [chart.Ψ_coord (chart.closedBall_chartRadius_subset_V hys_m), he_symm_zero]
      dsimp only [T2, H, G]
      rw [hs_eq]; ring
  have hG_cont : ContinuousOn G P_box := by
    have he_box : MapsTo e_prod.symm P_box (closedBall (0 : E) chart.chartRadius) :=
      fun ⟨s, y'⟩ ⟨hs, hy'⟩ ↦ (hbox_fiber s hs y' hy').2.1
    have hΨ_Ω : MapsTo (fun p ↦ chart.Ψ (e_prod.symm p)) P_box Ω :=
      fun ⟨s, y'⟩ ⟨hs, hy'⟩ ↦ hΨSy_Ω ⟨e_prod.symm (s, y'), ⟨(s, y'), ⟨hs, hy'⟩, rfl⟩, rfl⟩
    have hΨ_cont : ContinuousOn chart.Ψ (closedBall (0 : E) chart.chartRadius) :=
      chart.continuousOn_Ψ.mono chart.closedBall_chartRadius_subset_V
    have hdet_c : ContinuousOn (fun p ↦ |(fderiv ℝ chart.Ψ (e_prod.symm p)).det|) P_box :=
      (hdet_cont.comp he_symm_cont.continuousOn he_box).abs
    have hζ_c : ContinuousOn (fun p ↦ ζ (chart.Ψ (e_prod.symm p))) P_box :=
      ζ.continuous.comp_continuousOn (hΨ_cont.comp he_symm_cont.continuousOn he_box)
    have hgradu_c : ContinuousOn (fun p ↦ ∇ u (chart.Ψ (e_prod.symm p))) P_box :=
      hgradu_cont.comp (hΨ_cont.comp he_symm_cont.continuousOn he_box) hΨ_Ω
    have hgradρ_c : ContinuousOn (fun p ↦ ∇ ρ (chart.Ψ (e_prod.symm p))) P_box :=
      hgradρ_cont.comp he_symm_cont.continuousOn he_box
    exact hdet_c.mul (hζ_c.mul (hgradu_c.inner hgradρ_c))
  have hH_swap_int : IntegrableOn (fun q : (Fin m → ℝ) × ℝ ↦ H q.swap)
      (B_m ×ˢ Ioo (0 : ℝ) (2 * r_c)) (volume.prod volume) := by
    have hP_open : IsOpen (B_m ×ˢ Ioo (0 : ℝ) (2 * r_c)) := hBm_open.prod isOpen_Ioo
    have hP_fin : (volume.prod volume) (B_m ×ˢ Ioo (0 : ℝ) (2 * r_c)) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hBm_fin measure_Ioo_lt_top
    have hH_cont : ContinuousOn (fun q : (Fin m → ℝ) × ℝ ↦ H q.swap)
        (B_m ×ˢ Ioo (0 : ℝ) (2 * r_c)) := by
      have hswap_maps : MapsTo Prod.swap (B_m ×ˢ Ioo (0 : ℝ) (2 * r_c)) P_box :=
        fun ⟨y', s⟩ ⟨hy', hs⟩ ↦ ⟨hs, hy'⟩
      have hker_c : Continuous (fun q : (Fin m → ℝ) × ℝ ↦
          cutoff.density (q.2 / ε) / ε - cutoff.density (q.2 / r_c) / r_c) :=
        ((cutoff.continuous_density.comp (continuous_snd.div_const ε)).div_const ε).sub
          ((cutoff.continuous_density.comp (continuous_snd.div_const r_c)).div_const r_c)
      exact hker_c.continuousOn.mul (hG_cont.comp continuous_swap.continuousOn hswap_maps)
    set M_H : ℝ := (M_b / ε + M_b / r_c) * (kJac * (L₀ * mGradRho))
    refine (integrableOn_const (hs := hP_fin.ne) (C := M_H)).mono'
      (hH_cont.aestronglyMeasurable hP_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hP_open.measurableSet] with ⟨y', s⟩ ⟨hy', hs⟩
    have hys_m := (hbox_fiber s hs y' hy').2.1
    have hxΩ : chart.Ψ (e_prod.symm (s, y')) ∈ Ω :=
      hΨSy_Ω ⟨e_prod.symm (s, y'), ⟨(s, y'), ⟨hs, hy'⟩, rfl⟩, rfl⟩
    rw [Real.norm_eq_abs]
    dsimp only [H, G, Prod.swap]
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |cutoff.density (s / ε) / ε - cutoff.density (s / r_c) / r_c| ≤
        M_b / ε + M_b / r_c := by
      have ha : |cutoff.density (s / ε) / ε| ≤ M_b / ε := by
        rw [abs_of_nonneg (div_nonneg (cutoff.nonneg_density _) hε.le)]
        exact div_le_div_of_nonneg_right (hb_le _) hε.le
      have hb' : |cutoff.density (s / r_c) / r_c| ≤ M_b / r_c := by
        rw [abs_of_nonneg (div_nonneg (cutoff.nonneg_density _) hrc_pos.le)]
        exact div_le_div_of_nonneg_right (hb_le _) hrc_pos.le
      exact (abs_sub _ _).trans (add_le_add ha hb')
    have h2 : |(|(fderiv ℝ chart.Ψ (e_prod.symm (s, y'))).det|)| ≤ kJac := by
      rw [abs_abs]; exact hdet_bd _ hys_m
    have h3 : |ζ (chart.Ψ (e_prod.symm (s, y')))| ≤ 1 := by
      rw [abs_of_nonneg ζ.nonneg]; exact ζ.le_one
    have h4 : |⟪∇ u (chart.Ψ (e_prod.symm (s, y'))), ∇ ρ (chart.Ψ (e_prod.symm (s, y')))⟫_ℝ| ≤
        L₀ * mGradRho :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hgrad_u _ hxΩ) (hgradρ_bd _ hys_m) (norm_nonneg _) hL₀_pos.le)
    have h234 : |(|(fderiv ℝ chart.Ψ (e_prod.symm (s, y'))).det|)| *
        (|ζ (chart.Ψ (e_prod.symm (s, y')))| *
          |⟪∇ u (chart.Ψ (e_prod.symm (s, y'))), ∇ ρ (chart.Ψ (e_prod.symm (s, y')))⟫_ℝ|) ≤
        kJac * (L₀ * mGradRho) := by
      have h34 : |ζ (chart.Ψ (e_prod.symm (s, y')))| *
          |⟪∇ u (chart.Ψ (e_prod.symm (s, y'))), ∇ ρ (chart.Ψ (e_prod.symm (s, y')))⟫_ℝ| ≤
          1 * (L₀ * mGradRho) :=
        mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
      rw [one_mul] at h34
      exact mul_le_mul h2 h34 (by positivity) hKjac_p.le
    exact mul_le_mul h1 h234 (by positivity) (by positivity)
  have hT2_fubini : ∫ x in Ω, T2 x =
      ∫ y' in B_m, ∫ s in Ioo (0 : ℝ) (2 * r_c),
        (cutoff.density (s / ε) / ε - cutoff.density (s / r_c) / r_c) * G (s, y') := by
    calc ∫ x in Ω, T2 x
        = ∫ x in chart.Ψ '' S_y, T2 x :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩo.measurableSet hΨSy_Ω hT2_zero_diff
      _ = ∫ y in S_y, |(fderiv ℝ chart.Ψ y).det| • T2 (chart.Ψ y) :=
          integral_image_eq_integral_abs_det_fderiv_smul volume hSy_meas
            (fun y hy ↦ (chart.hasFDerivAt_Ψ (by norm_num)
              (chart.closedBall_chartRadius_subset_V (hSy_clR hy))).hasFDerivWithinAt)
            (chart.injOn_Ψ.mono (hSy_clR.trans chart.closedBall_chartRadius_subset_V)) T2
      _ = ∫ p in P_box,
            |(fderiv ℝ chart.Ψ (e_prod.symm p)).det| * T2 (chart.Ψ (e_prod.symm p))
              ∂(volume.prod volume) := by
          simpa only [smul_eq_mul] using
            he_mp_symm.setIntegral_image_emb e_prod.symm.measurableEmbedding
              (fun y ↦ |(fderiv ℝ chart.Ψ y).det| * T2 (chart.Ψ y)) P_box
      _ = ∫ p in P_box, H p ∂(volume.prod volume) :=
          setIntegral_congr_fun (measurableSet_Ioo.prod hBm_open.measurableSet) hH_eq
      _ = ∫ q in B_m ×ˢ Ioo (0 : ℝ) (2 * r_c), H q.swap ∂(volume.prod volume) :=
          (setIntegral_prod_swap (Ioo (0 : ℝ) (2 * r_c)) B_m H).symm
      _ = ∫ y' in B_m, ∫ s in Ioo (0 : ℝ) (2 * r_c), H (s, y') :=
          setIntegral_prod (fun q : (Fin m → ℝ) × ℝ ↦ H q.swap) hH_swap_int
  -- Fiber-wise 1D Hölder cancellation bound for every `y' ∈ B_m`.
  have hfiber_bd : ∀ y' ∈ B_m,
      |∫ s in Ioo (0 : ℝ) (2 * r_c),
        (cutoff.density (s / ε) / ε - cutoff.density (s / r_c) / r_c) * G (s, y')| ≤
      2 * C_fiber * (2 * r_c) ^ β := fun y' hy' ↦ by
    set y₀ : E := e_prod.symm (0, y')
    have hy'_lt : ‖y₀‖ < chart.innerChartRadius := hy'
    have hy₀_m : y₀ ∈ closedBall (0 : E) chart.chartRadius := by
      rw [mem_closedBall_zero_iff]
      linarith [hy'_lt, chart.innerChartRadius_lt_chartRadius]
    set z : E := chart.Ψ y₀
    have hz_fr : z ∈ frontier Ω := by
      obtain ⟨_, hys_m, hcoords⟩ := hbox_fiber r_c ⟨hrc_pos, by linarith⟩ y' hy'
      exact (hfiber_cone hy₀_m hys_m
        (he_symm_zero 0 y') (by rw [he_symm_zero]; exact hrc_pos) hcoords).1
    obtain ⟨p₀, hp₀⟩ := hnt_grad z hz_fr
    set g₀ : ℝ := |(fderiv ℝ chart.Ψ y₀).det| * (ζ z * ⟪p₀, ∇ ρ z⟫_ℝ)
    have hg_cont : ContinuousOn (fun s ↦ G (s, y')) (Ioo (0 : ℝ) (2 * r_c)) :=
      hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, hy'⟩
    have hg_holder : ∀ s ∈ Ioo (0 : ℝ) (2 * r_c), |G (s, y') - g₀| ≤ C_fiber * s ^ β :=
      fun s hs ↦ by
        have hs_pos : 0 < s := hs.1
        obtain ⟨_, hys_m, hcoords⟩ := hbox_fiber s hs y' hy'
        set y_s : E := e_prod.symm (s, y')
        set x : E := chart.Ψ y_s
        have hfc := hfiber_cone hy₀_m hys_m
          (he_symm_zero 0 y') (by rw [he_symm_zero]; exact hs.1) hcoords
        dsimp only at hfc
        have hys_dist : ‖y_s - y₀‖ = s := by
          rw [he_symm_dist, abs_of_pos hs.1]
        have hs_le_pow : s ≤ s ^ β := by
          have hs_le1 : s ≤ 1 := hs.2.le.trans h2rc_le1
          calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
            _ ≤ s ^ β := Real.rpow_le_rpow_of_exponent_ge hs.1 hs_le1 hβ_le1
        have hx₁_pos : 0 < ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ := by
          have h1 : (c_g / M_g) * y_s 0 ≤ ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ := hfc.2.2.1
          rw [he_symm_zero] at h1
          exact lt_of_lt_of_le (by positivity) h1
        have hx₁_le : ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ ≤ kLip * s := by
          have h1 := hfc.2.2.2.1
          rwa [he_symm_zero] at h1
        have hx₁_rnt : ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ ≤ r_nt :=
          hx₁_le.trans ((mul_le_mul_of_nonneg_left hs.2.le hKlip_p.le).trans h2rc_le_rnt)
        have hx'_cone : ‖(x - z) - ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ •
            (-(‖∇ ρ z‖⁻¹ • ∇ ρ z))‖ ≤ M_cone * ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ :=
          hfc.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hMcone_ge hx₁_pos.le)
        have hgrad_diff : ‖∇ u x - p₀‖ ≤ C_grad * kLip ^ β * s ^ β := by
          have h1 := hp₀ x hfc.2.1 hx₁_pos hx₁_rnt hx'_cone
          calc ‖∇ u x - p₀‖
              ≤ C_grad * ⟪x - z, -(‖∇ ρ z‖⁻¹ • ∇ ρ z)⟫_ℝ ^ β := h1
            _ ≤ C_grad * (kLip * s) ^ β :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hx₁_pos.le hx₁_le hβ_pos.le) hCgrad_pos.le
            _ = C_grad * kLip ^ β * s ^ β := by
                rw [Real.mul_rpow hKlip_p.le hs.1.le]; ring
        -- Split `G (s, y') - g₀ = (a_s - a_0) * b_s + a_0 * (b_s - b_0)`.
        set a_s : ℝ := |(fderiv ℝ chart.Ψ y_s).det| * ζ x
        set a_0 : ℝ := |(fderiv ℝ chart.Ψ y₀).det| * ζ z
        set b_s : ℝ := ⟪∇ u x, ∇ ρ x⟫_ℝ
        set b_0 : ℝ := ⟪p₀, ∇ ρ z⟫_ℝ
        have hdet_d : |(|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|)| ≤
            lJac * s :=
          (abs_abs_sub_abs_le_abs_sub _ _).trans
            (by simpa only [hys_dist] using hdet_lip y_s hys_m y₀ hy₀_m)
        have hζ_d : |ζ x - ζ z| ≤ L_ζ * kLip * s := by
          calc |ζ x - ζ z| ≤ L_ζ * ‖x - z‖ := hζ_lip x z
            _ ≤ L_ζ * (kLip * s) := by
                have h1 := hfc.2.2.2.2.1
                rw [he_symm_zero] at h1
                exact mul_le_mul_of_nonneg_left h1 hLζ_pos.le
            _ = L_ζ * kLip * s := by ring
        have ha_diff : |a_s - a_0| ≤ (lJac + kJac * L_ζ * kLip) * s ^ β := by
          have hid : a_s - a_0 =
              (|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|) * ζ z +
                |(fderiv ℝ chart.Ψ y_s).det| * (ζ x - ζ z) := by dsimp only [a_s, a_0]; ring
          rw [hid]
          have h1 : |(|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|) * ζ z| ≤
              lJac * s := by
            rw [abs_mul, abs_of_nonneg ζ.nonneg]
            calc |(|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|)| * ζ z
                ≤ (lJac * s) * 1 :=
                  mul_le_mul hdet_d ζ.le_one ζ.nonneg (by positivity)
              _ = lJac * s := mul_one _
          have h2 : |(|(fderiv ℝ chart.Ψ y_s).det| * (ζ x - ζ z))| ≤
              kJac * L_ζ * kLip * s := by
            rw [abs_mul, abs_abs]
            calc |(fderiv ℝ chart.Ψ y_s).det| * |ζ x - ζ z|
                ≤ kJac * (L_ζ * kLip * s) :=
                  mul_le_mul (hdet_bd y_s hys_m) hζ_d (abs_nonneg _) hKjac_p.le
              _ = kJac * L_ζ * kLip * s := by ring
          calc |(|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|) * ζ z +
                  |(fderiv ℝ chart.Ψ y_s).det| * (ζ x - ζ z)|
              ≤ |(|(fderiv ℝ chart.Ψ y_s).det| - |(fderiv ℝ chart.Ψ y₀).det|) * ζ z| +
                  |(|(fderiv ℝ chart.Ψ y_s).det| * (ζ x - ζ z))| := abs_add_le _ _
            _ ≤ (lJac + kJac * L_ζ * kLip) * s := by linarith
            _ ≤ (lJac + kJac * L_ζ * kLip) * s ^ β :=
                mul_le_mul_of_nonneg_left hs_le_pow (by positivity)
        have hbs_bd : |b_s| ≤ L₀ * mGradRho :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hgrad_u x hfc.2.1) (hgradρ_bd y_s hys_m) (norm_nonneg _) hL₀_pos.le)
        have ha0_bd : |a_0| ≤ kJac := by
          dsimp only [a_0]; rw [abs_mul, abs_abs, abs_of_nonneg ζ.nonneg]
          calc |(fderiv ℝ chart.Ψ y₀).det| * ζ z ≤ kJac * 1 :=
                mul_le_mul (hdet_bd y₀ hy₀_m) ζ.le_one ζ.nonneg hKjac_p.le
            _ = kJac := mul_one _
        have hb_diff : |b_s - b_0| ≤
            (C_grad * kLip ^ β * mGradRho + L₀ * lGradRho) * s ^ β := by
          have hid : b_s - b_0 = ⟪∇ u x - p₀, ∇ ρ z⟫_ℝ + ⟪∇ u x, ∇ ρ x - ∇ ρ z⟫_ℝ := by
            dsimp only [b_s, b_0]; rw [inner_sub_left, inner_sub_right]; ring
          rw [hid]
          have h1 : |⟪∇ u x - p₀, ∇ ρ z⟫_ℝ| ≤ C_grad * kLip ^ β * mGradRho * s ^ β := by
            calc |⟪∇ u x - p₀, ∇ ρ z⟫_ℝ| ≤ ‖∇ u x - p₀‖ * ‖∇ ρ z‖ := abs_real_inner_le_norm _ _
              _ ≤ (C_grad * kLip ^ β * s ^ β) * mGradRho :=
                  mul_le_mul hgrad_diff (hgradρ_bd y₀ hy₀_m) (norm_nonneg _) (by positivity)
              _ = C_grad * kLip ^ β * mGradRho * s ^ β := by ring
          have h2 : |⟪∇ u x, ∇ ρ x - ∇ ρ z⟫_ℝ| ≤ L₀ * lGradRho * s ^ β := by
            have hlip := hgradρ_lip y_s hys_m y₀ hy₀_m
            rw [hys_dist] at hlip
            calc |⟪∇ u x, ∇ ρ x - ∇ ρ z⟫_ℝ| ≤ ‖∇ u x‖ * ‖∇ ρ x - ∇ ρ z‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ L₀ * (lGradRho * s) :=
                  mul_le_mul (hgrad_u x hfc.2.1) hlip (norm_nonneg _) hL₀_pos.le
              _ = L₀ * lGradRho * s := by ring
              _ ≤ L₀ * lGradRho * s ^ β :=
                  mul_le_mul_of_nonneg_left hs_le_pow (by positivity)
          calc |⟪∇ u x - p₀, ∇ ρ z⟫_ℝ + ⟪∇ u x, ∇ ρ x - ∇ ρ z⟫_ℝ|
              ≤ |⟪∇ u x - p₀, ∇ ρ z⟫_ℝ| + |⟪∇ u x, ∇ ρ x - ∇ ρ z⟫_ℝ| := abs_add_le _ _
            _ ≤ (C_grad * kLip ^ β * mGradRho + L₀ * lGradRho) * s ^ β := by
                linarith
        have hG_id : G (s, y') - g₀ = (a_s - a_0) * b_s + a_0 * (b_s - b_0) := by
          dsimp only [G, g₀, a_s, a_0, b_s, b_0, y_s, x, z]; ring
        rw [hG_id]
        calc |(a_s - a_0) * b_s + a_0 * (b_s - b_0)|
            ≤ |(a_s - a_0) * b_s| + |a_0 * (b_s - b_0)| := abs_add_le _ _
          _ = |a_s - a_0| * |b_s| + |a_0| * |b_s - b_0| := by rw [abs_mul, abs_mul]
          _ ≤ ((lJac + kJac * L_ζ * kLip) * s ^ β) * (L₀ * mGradRho) +
                kJac * ((C_grad * kLip ^ β * mGradRho + L₀ * lGradRho) * s ^ β) :=
              add_le_add
                (mul_le_mul ha_diff hbs_bd (abs_nonneg _) (by positivity))
                (mul_le_mul ha0_bd hb_diff (abs_nonneg _) hKjac_p.le)
          _ = C_fiber * s ^ β := by dsimp only [C_fiber]; ring
    exact cutoff.holder_cancellation (by norm_num : (0 : ℝ) ≤ 1) hε hrc_pos (by linarith) le_rfl
      hβ_pos hCfiber_pos.le hg_cont hg_holder
  rw [hT2_fubini]
  have hnorm_le := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := B_m)
    (f := fun y' ↦ ∫ s in Ioo (0 : ℝ) (2 * r_c),
      (cutoff.density (s / ε) / ε - cutoff.density (s / r_c) / r_c) * G (s, y'))
    (C := 2 * C_fiber * (2 * r_c) ^ β) hBm_fin (by
      filter_upwards [ae_restrict_mem hBm_open.measurableSet] with y' hy'
      simpa only [Real.norm_eq_abs] using hfiber_bd y' hy')
  rw [Real.norm_eq_abs, Measure.real] at hnorm_le
  linarith only [hnorm_le]

/-- Green-identity step bound for a single boundary-flattening chart at inner cutoff `ε > 0`. -/
private lemma single_chart_strip_step_bound {m : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c_g C_vol L₀ L_ζ rhoC r r_c β ε M_T2 C_bound : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hΩo : IsOpen Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hcg_pos : 0 < c_g) (hCvol_pos : 0 < C_vol) (hL₀_pos : 0 < L₀) (hLζ_pos : 0 < L_ζ)
    (hcl_32_W : closedBall z₀ ((3 / 2) * rhoC) ⊆ W)
    (hcg_z₀ : c_g ≤ ‖∇ ρ z₀‖)
    (hvol_strip : ∀ r' : ℝ, 0 ≤ r' →
      volume {y ∈ Ω | -r' < ρ y} ≤ ENNReal.ofReal (C_vol * r'))
    (hr_pos : 0 < r) (hr_le1 : r ≤ 1) (hβ_le1 : β ≤ 1)
    (hrc_eq : r_c = r / ‖∇ ρ z₀‖) (hε : 0 < ε) (h2ε : 2 * ε ≤ r_c)
    (ζ : ContDiffBump z₀)
    (hζ_tsupp : tsupport ζ = closedBall z₀ ((3 / 2) * rhoC))
    (hζ_zero_out : ∀ x, x ∉ closedBall z₀ ((3 / 2) * rhoC) → ζ x = 0 ∧ ∇ ζ x = 0)
    (hgradζ_le : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖∇ ζ x‖ ≤ L_ζ)
    {b σ : ℝ → ℝ} (hb_cont : Continuous b) (hb_zero_Ioo : ∀ t, t ∉ Ioo (1 : ℝ) 2 → b t = 0)
    (hσ_cd : ContDiff ℝ 1 σ) (hσ_deriv : ∀ t, HasDerivAt σ (b t) t)
    (hσ_mono : Monotone σ) (hσ_bounds : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1)
    (hσ_le1 : ∀ t ≤ 1, σ t = 0) (hσ_ge2 : ∀ t ≥ 2, σ t = 1)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hΔ_nn : ∀ x ∈ Ω, 0 ≤ Δ u x) (hΔ_cont : ContinuousOn (Δ u) Ω)
    (hgradu_cont : ContinuousOn (∇ u) Ω) (hgrad_u : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀)
    (hT2_bd : |∫ x in Ω, (b (-(‖∇ ρ z₀‖⁻¹ * ρ x) / ε) / ε -
        b (-(‖∇ ρ z₀‖⁻¹ * ρ x) / r_c) / r_c) * (ζ x * ⟪∇ u x, ∇ ρ x⟫_ℝ)| ≤ M_T2)
    (hC_ge : 3 * L₀ * L_ζ * C_vol * r ^ β + c_g⁻¹ * M_T2 ≤ C_bound) :
    ∫⁻ x in Ω, ENNReal.ofReal
      (ζ x * (σ (-(‖∇ ρ z₀‖⁻¹ * ρ x) / ε) - σ (-(‖∇ ρ z₀‖⁻¹ * ρ x) / r_c)) * Δ u x) ≤
      ENNReal.ofReal C_bound := by
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hgz₀_pos : 0 < ‖∇ ρ z₀‖ := lt_of_lt_of_le hcg_pos hcg_z₀
  have hrc_pos : 0 < r_c := by rw [hrc_eq]; exact div_pos hr_pos hgz₀_pos
  have hζ_cd : ContDiff ℝ ∞ ζ := ζ.contDiff
  have hζ_grad_cont : Continuous (∇ ζ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hζ_cd.continuous_fderiv (by norm_num))
  have hgradρ_cont_W : ContinuousOn (∇ ρ) W :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hρ3.continuousOn_fderiv_of_isOpen hWo (by norm_num))
  set s_fn : E → ℝ := fun x ↦ -(‖∇ ρ z₀‖⁻¹ * ρ x)
  have hs_cd : ContDiffOn ℝ 3 s_fn W := (contDiffOn_const.mul hρ3).neg
  let ψ : E → ℝ := fun x ↦
    if x ∈ W then ζ x * (σ (s_fn x / ε) - σ (s_fn x / r_c)) else 0
  set K_ε : Set E :=
    closedBall z₀ ((3 / 2) * rhoC) ∩ {x : E | ‖∇ ρ z₀‖ * ε ≤ -ρ x}
  have hKε_cpt : IsCompact K_ε := by
    have hcl : IsClosed {x ∈ closedBall z₀ ((3 / 2) * rhoC) | ‖∇ ρ z₀‖ * ε ≤ -ρ x} :=
      ((hρ3.continuousOn.mono hcl_32_W).neg).preimage_isClosed_of_isClosed
        (isCompact_closedBall z₀ ((3 / 2) * rhoC)).isClosed isClosed_Ici
    exact (isCompact_closedBall z₀ ((3 / 2) * rhoC)).of_isClosed_subset hcl inter_subset_left
  have hKε_sub_Ω : K_ε ⊆ Ω := fun x hx ↦ by
    have hρ_neg : ρ x < 0 := by
      have h1 : ‖∇ ρ z₀‖ * ε ≤ -ρ x := hx.2
      have h2 : 0 < ‖∇ ρ z₀‖ * ε := mul_pos hgz₀_pos hε
      linarith
    exact (hsign x (hcl_32_W hx.1)).2 hρ_neg
  have hs_lt_of_not_Kε : ∀ x ∈ closedBall z₀ ((3 / 2) * rhoC), x ∉ K_ε → s_fn x < ε :=
    fun x hx hnot ↦ by
      have hlt : -ρ x < ‖∇ ρ z₀‖ * ε := lt_of_not_ge fun h ↦ hnot ⟨hx, h⟩
      dsimp only [s_fn]
      calc -(‖∇ ρ z₀‖⁻¹ * ρ x) = ‖∇ ρ z₀‖⁻¹ * (-ρ x) := by ring
        _ < ‖∇ ρ z₀‖⁻¹ * (‖∇ ρ z₀‖ * ε) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.2 hgz₀_pos)
        _ = ε := inv_mul_cancel_left₀ hgz₀_pos.ne' ε
  have hψ_zero_out : ∀ x, x ∉ K_ε → ψ x = 0 := fun x hnot ↦ by
    by_cases hxW : x ∈ W
    · by_cases hball : x ∈ closedBall z₀ ((3 / 2) * rhoC)
      · have hs_lt := hs_lt_of_not_Kε x hball hnot
        have h1 : s_fn x / ε ≤ 1 := (div_le_one hε).2 hs_lt.le
        have h2 : s_fn x / r_c ≤ 1 := (div_le_one hrc_pos).2 (by linarith)
        simp only [ψ, hxW, ↓reduceIte, hσ_le1 _ h1, hσ_le1 _ h2, sub_self, mul_zero]
      · simp only [ψ, hxW, ↓reduceIte, (hζ_zero_out x hball).1, zero_mul]
    · simp only [ψ, hxW, ↓reduceIte]
  have hψ_tsupp_Kε : tsupport ψ ⊆ K_ε :=
    closure_minimal (fun x hx ↦ by by_contra hnot; exact hx (hψ_zero_out x hnot)) hKε_cpt.isClosed
  have hψ_cpt : HasCompactSupport ψ :=
    hKε_cpt.of_isClosed_subset (isClosed_tsupport ψ) hψ_tsupp_Kε
  have hψ_tsupp_Ω : tsupport ψ ⊆ Ω := hψ_tsupp_Kε.trans hKε_sub_Ω
  have hψ_cd : ContDiff ℝ 1 ψ := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ W
    · have hev : ψ =ᶠ[𝓝 x] fun y ↦ ζ y * (σ (s_fn y / ε) - σ (s_fn y / r_c)) :=
        Filter.eventually_of_mem (hWo.mem_nhds hx) fun y hy ↦ by simp only [ψ, hy, ↓reduceIte]
      have hs_at : ContDiffAt ℝ 1 s_fn x :=
        (hs_cd.contDiffAt (hWo.mem_nhds hx)).of_le (by norm_num)
      have hχ_at : ContDiffAt ℝ 1 (fun y ↦ σ (s_fn y / ε) - σ (s_fn y / r_c)) x :=
        (hσ_cd.contDiffAt.comp x (hs_at.div_const ε)).sub
          (hσ_cd.contDiffAt.comp x (hs_at.div_const r_c))
      exact ((hζ_cd.of_le (by norm_num)).contDiffAt.mul hχ_at).congr_of_eventuallyEq hev
    · have hnot_ts : x ∈ (tsupport ζ)ᶜ := by
        rw [hζ_tsupp]; exact fun h ↦ hx (hcl_32_W h)
      have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hnot_ts)
          fun y hy ↦ by
          by_cases hyW : y ∈ W
          · simp only [ψ, hyW, ↓reduceIte, image_eq_zero_of_notMem_tsupport hy, zero_mul]
          · simp only [ψ, hyW, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgradψ_eq : ∀ x ∈ Ω,
      ∇ ψ x = (σ (s_fn x / ε) - σ (s_fn x / r_c)) • ∇ ζ x +
        (ζ x * (b (s_fn x / ε) / ε - b (s_fn x / r_c) / r_c)) •
          (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ x)) := fun x hx ↦ by
    have hxW : x ∈ W := hclW (subset_closure hx)
    have hρ_at : HasGradientAt ρ (∇ ρ x) x :=
      ((hρ3.contDiffAt (hWo.mem_nhds hxW)).differentiableAt (by norm_num)).hasGradientAt
    have hs_fd : HasFDerivAt s_fn
        (InnerProductSpace.toDual ℝ E (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ x))) x := by
      have h1 : HasFDerivAt s_fn (-(‖∇ ρ z₀‖⁻¹ • InnerProductSpace.toDual ℝ E (∇ ρ x))) x :=
        ((hasGradientAt_iff_hasFDerivAt.mp hρ_at).const_mul ‖∇ ρ z₀‖⁻¹).neg
      exact h1.congr_fderiv (by simp only [map_neg, map_smul])
    have hχ_fd : ∀ a : ℝ, HasFDerivAt (fun y ↦ σ (s_fn y / a))
        ((b (s_fn x / a) / a) • InnerProductSpace.toDual ℝ E (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ x))) x :=
      fun a ↦ by
        have hdiv : HasFDerivAt (fun y ↦ s_fn y / a)
            (a⁻¹ • InnerProductSpace.toDual ℝ E (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ x))) x := by
          simpa only [div_eq_inv_mul] using hs_fd.const_mul a⁻¹
        refine ((hσ_deriv (s_fn x / a)).hasFDerivAt.comp x hdiv).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          _root_.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
    have hζ_fd : HasFDerivAt ζ (InnerProductSpace.toDual ℝ E (∇ ζ x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hζ_cd.differentiable (by norm_num)).differentiableAt.hasGradientAt)
    have hev : ψ =ᶠ[𝓝 x] fun y ↦ ζ y * (σ (s_fn y / ε) - σ (s_fn y / r_c)) :=
      Filter.eventually_of_mem (hWo.mem_nhds hxW) fun y hy ↦ by simp only [ψ, hy, ↓reduceIte]
    have hψ_fd : HasFDerivAt ψ
        (InnerProductSpace.toDual ℝ E
          ((σ (s_fn x / ε) - σ (s_fn x / r_c)) • ∇ ζ x +
            (ζ x * (b (s_fn x / ε) / ε - b (s_fn x / r_c) / r_c)) •
              (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ x)))) x := by
      refine ((hζ_fd.mul ((hχ_fd ε).sub (hχ_fd r_c))).congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, Pi.sub_apply,
        map_add, map_smul, map_neg, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hψ_fd).gradient
  set T1 : E → ℝ := fun x ↦ (σ (s_fn x / ε) - σ (s_fn x / r_c)) * ⟪∇ u x, ∇ ζ x⟫_ℝ
  set T2 : E → ℝ := fun x ↦
    (b (s_fn x / ε) / ε - b (s_fn x / r_c) / r_c) * (ζ x * ⟪∇ u x, ∇ ρ x⟫_ℝ)
  have hinner_split : ∀ x ∈ Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ = T1 x - ‖∇ ρ z₀‖⁻¹ * T2 x := fun x hx ↦ by
    rw [hgradψ_eq x hx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, real_inner_smul_right]
    dsimp only [T1, T2]; ring
  have hs_K : ContinuousOn s_fn K_ε :=
    hs_cd.continuousOn.mono (hKε_sub_Ω.trans (subset_closure.trans hclW))
  have hT1_int : IntegrableOn T1 Ω :=
    integrableOn_of_continuousOn_compact_support hΩo hKε_cpt hKε_sub_Ω
      (((hσ_cd.continuous.comp_continuousOn (hs_K.div_const ε)).sub
        (hσ_cd.continuous.comp_continuousOn (hs_K.div_const r_c))).mul
        ((hgradu_cont.mono hKε_sub_Ω).inner hζ_grad_cont.continuousOn))
      (fun x _ hnot ↦ by
        by_cases hball : x ∈ closedBall z₀ ((3 / 2) * rhoC)
        · have hs_lt := hs_lt_of_not_Kε x hball hnot
          dsimp only [T1]
          rw [hσ_le1 _ ((div_le_one hε).2 hs_lt.le),
            hσ_le1 _ ((div_le_one hrc_pos).2 (by linarith)), sub_self, zero_mul]
        · dsimp only [T1]; rw [(hζ_zero_out x hball).2, inner_zero_right, mul_zero])
  have hT2_int : IntegrableOn T2 Ω :=
    integrableOn_of_continuousOn_compact_support hΩo hKε_cpt hKε_sub_Ω
      ((((hb_cont.comp_continuousOn (hs_K.div_const ε)).div_const ε).sub
        ((hb_cont.comp_continuousOn (hs_K.div_const r_c)).div_const r_c)).mul
        (ζ.continuous.continuousOn.mul
          ((hgradu_cont.mono hKε_sub_Ω).inner
            (hgradρ_cont_W.mono (hKε_sub_Ω.trans (subset_closure.trans hclW))))))
      (fun x _ hnot ↦ by
        by_cases hball : x ∈ closedBall z₀ ((3 / 2) * rhoC)
        · have hs_lt := hs_lt_of_not_Kε x hball hnot
          have h1 : s_fn x / ε ∉ Ioo (1 : ℝ) 2 :=
            fun h ↦ not_le_of_gt h.1 ((div_le_one hε).2 hs_lt.le)
          have h2 : s_fn x / r_c ∉ Ioo (1 : ℝ) 2 :=
            fun h ↦ not_le_of_gt h.1 ((div_le_one hrc_pos).2 (by linarith))
          dsimp only [T2]; rw [hb_zero_Ioo _ h1, hb_zero_Ioo _ h2]; norm_num
        · dsimp only [T2]; rw [(hζ_zero_out x hball).1, zero_mul, mul_zero])
  have hψΔ_int : IntegrableOn (fun x ↦ ψ x * Δ u x) Ω :=
    integrableOn_of_continuousOn_compact_support hΩo hKε_cpt hKε_sub_Ω
      (hψ_cd.continuous.continuousOn.mul (hΔ_cont.mono hKε_sub_Ω))
      (fun x _ hnot ↦ by rw [hψ_zero_out x hnot, zero_mul])
  have hT1_bd : |∫ x in Ω, T1 x| ≤ 3 * L₀ * L_ζ * C_vol * r ^ β := by
    set S3 : Set E := {y ∈ Ω | -(3 * r) < ρ y}
    have hS3_sub : S3 ⊆ Ω := fun _ hy ↦ hy.1
    have hT1_zero_out : ∀ x ∈ Ω \ S3, T1 x = 0 := fun x ⟨hxΩ, hxnot⟩ ↦ by
      have hρ_le : ρ x ≤ -(3 * r) := le_of_not_gt fun h ↦ hxnot ⟨hxΩ, h⟩
      have hs_ge : 2 * r_c ≤ s_fn x := by
        rw [hrc_eq]; dsimp only [s_fn]
        have h1 : 3 * r ≤ -ρ x := by linarith
        have h2 : ‖∇ ρ z₀‖⁻¹ * (3 * r) ≤ ‖∇ ρ z₀‖⁻¹ * (-ρ x) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hgz₀_pos.le)
        have h3 : 2 * (r / ‖∇ ρ z₀‖) ≤ ‖∇ ρ z₀‖⁻¹ * (3 * r) := by
          rw [div_eq_inv_mul]; nlinarith [inv_pos.2 hgz₀_pos, hr_pos]
        linarith
      have h1 : 2 ≤ s_fn x / r_c := (le_div_iff₀ hrc_pos).2 hs_ge
      have h2 : 2 ≤ s_fn x / ε := (le_div_iff₀ hε).2 (by linarith)
      dsimp only [T1]; rw [hσ_ge2 _ h2, hσ_ge2 _ h1, sub_self, zero_mul]
    have hS3_vol : volume S3 ≤ ENNReal.ofReal (C_vol * (3 * r)) :=
      hvol_strip (3 * r) (by positivity)
    have hS3_fin : volume S3 < ⊤ := lt_of_le_of_lt hS3_vol ENNReal.ofReal_lt_top
    have hS3_open : IsOpen S3 :=
      (hρ3.continuousOn.mono (subset_closure.trans hclW)).isOpen_inter_preimage hΩo isOpen_Ioi
    have hT1_S3 : |∫ x in S3, T1 x| ≤ L₀ * L_ζ * (volume S3).toReal := by
      have hnorm := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := S3)
        (f := T1) (C := L₀ * L_ζ) hS3_fin (by
          filter_upwards [ae_restrict_mem hS3_open.measurableSet] with x hx
          rw [Real.norm_eq_abs]; dsimp only [T1]; rw [abs_mul]
          have hχ_abs : |σ (s_fn x / ε) - σ (s_fn x / r_c)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hσ_bounds (s_fn x / ε), hσ_bounds (s_fn x / r_c)]
          have hin : |⟪∇ u x, ∇ ζ x⟫_ℝ| ≤ L₀ * L_ζ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hgrad_u x hx.1) (hgradζ_le x) (norm_nonneg _) hL₀_pos.le)
          calc |σ (s_fn x / ε) - σ (s_fn x / r_c)| * |⟪∇ u x, ∇ ζ x⟫_ℝ|
              ≤ 1 * (L₀ * L_ζ) := mul_le_mul hχ_abs hin (abs_nonneg _) zero_le_one
            _ = L₀ * L_ζ := one_mul _)
      simpa only [Real.norm_eq_abs, Measure.real] using hnorm
    have hvol_real : (volume S3).toReal ≤ C_vol * (3 * r) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS3_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hr_le_pow : r ≤ r ^ β := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hβ_le1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩo.measurableSet hS3_sub hT1_zero_out]
    calc |∫ x in S3, T1 x| ≤ L₀ * L_ζ * (volume S3).toReal := hT1_S3
      _ ≤ L₀ * L_ζ * (C_vol * (3 * r)) :=
          mul_le_mul_of_nonneg_left hvol_real (by positivity)
      _ = 3 * L₀ * L_ζ * C_vol * r := by ring
      _ ≤ 3 * L₀ * L_ζ * C_vol * r ^ β :=
          mul_le_mul_of_nonneg_left hr_le_pow (by positivity)
  have hgreen := integral_mul_laplacian_eq_neg_integral_inner_gradient_on
    hΩo hu_cd hψ_cd hψ_cpt hψ_tsupp_Ω
  have hψΔ_eq : ∀ x ∈ Ω,
      ψ x * Δ u x = ζ x * (σ (s_fn x / ε) - σ (s_fn x / r_c)) * Δ u x := fun x hx ↦ by
    simp only [ψ, hclW (subset_closure hx), ↓reduceIte]
  have hψΔ_nn : ∀ x ∈ Ω, 0 ≤ ψ x * Δ u x := fun x hx ↦ by
    rw [hψΔ_eq x hx]
    have hs_pos : 0 < s_fn x := by
      have hρ_neg : ρ x < 0 := (hsign x (hclW (subset_closure hx))).1 hx
      dsimp only [s_fn]
      have : 0 < ‖∇ ρ z₀‖⁻¹ * (-ρ x) := mul_pos (inv_pos.2 hgz₀_pos) (neg_pos.2 hρ_neg)
      linarith
    have hdiv_le : s_fn x / r_c ≤ s_fn x / ε :=
      div_le_div_of_nonneg_left hs_pos.le hε (by linarith)
    exact mul_nonneg (mul_nonneg ζ.nonneg (sub_nonneg.2 (hσ_mono hdiv_le))) (hΔ_nn x hx)
  have hint_le : ∫ x in Ω, ψ x * Δ u x ≤ C_bound := by
    have hsplit_int : ∫ x in Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ =
        (∫ x in Ω, T1 x) - ‖∇ ρ z₀‖⁻¹ * ∫ x in Ω, T2 x := by
      rw [setIntegral_congr_fun hΩo.measurableSet hinner_split,
        integral_sub hT1_int (hT2_int.const_mul _), integral_const_mul]
    have hT2_scaled : ‖∇ ρ z₀‖⁻¹ * |∫ x in Ω, T2 x| ≤ c_g⁻¹ * M_T2 :=
      mul_le_mul ((inv_le_inv₀ hgz₀_pos hcg_pos).2 hcg_z₀) hT2_bd (abs_nonneg _)
        (inv_nonneg.2 hcg_pos.le)
    calc ∫ x in Ω, ψ x * Δ u x
        = -(∫ x in Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ) := hgreen
      _ ≤ |∫ x in Ω, ⟪∇ u x, ∇ ψ x⟫_ℝ| := neg_le_abs _
      _ = |(∫ x in Ω, T1 x) - ‖∇ ρ z₀‖⁻¹ * ∫ x in Ω, T2 x| := by rw [hsplit_int]
      _ ≤ |∫ x in Ω, T1 x| + |‖∇ ρ z₀‖⁻¹ * ∫ x in Ω, T2 x| := abs_sub _ _
      _ = |∫ x in Ω, T1 x| + ‖∇ ρ z₀‖⁻¹ * |∫ x in Ω, T2 x| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hgz₀_pos.le)]
      _ ≤ 3 * L₀ * L_ζ * C_vol * r ^ β + c_g⁻¹ * M_T2 := add_le_add hT1_bd hT2_scaled
      _ ≤ C_bound := hC_ge
  have hlint_eq : ∫⁻ x in Ω, ENNReal.ofReal (ψ x * Δ u x) =
      ENNReal.ofReal (∫ x in Ω, ψ x * Δ u x) :=
    (ofReal_integral_eq_lintegral_ofReal hψΔ_int
      (by filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx; exact hψΔ_nn x hx)).symm
  have hcongr : ∫⁻ x in Ω, ENNReal.ofReal (ζ x * (σ (s_fn x / ε) - σ (s_fn x / r_c)) * Δ u x) =
      ∫⁻ x in Ω, ENNReal.ofReal (ψ x * Δ u x) :=
    setLIntegral_congr_fun hΩo.measurableSet fun x hx ↦ by rw [hψΔ_eq x hx]
  rw [hcongr, hlint_eq]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- Single-chart boundary strip estimate: given a local boundary-flattening chart `chart` around
`z₀ ∈ frontier Ω`, a spatial bump `ζ` supported in
`closedBall z₀ ((3 / 4) * chart.domainRadius)`, and a smooth 1D cutoff `cutoff : SmoothCutoff 1 2`,
the weighted strip integral `∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (ζ x * Δ u x)` is
bounded by `C_chart * r ^ β` for all `0 < r ≤ r₀_c`. -/
private lemma single_chart_strip_integral_le {m : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c c_g M_g C_vol L₀ r_nt C_grad M_cone kLip : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hΩo : IsOpen Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hc : 0 < c) (hcg_pos : 0 < c_g) (hMg_pos : 0 < M_g) (hCvol_pos : 0 < C_vol)
    (hL₀_pos : 0 < L₀) (hrnt_pos : 0 < r_nt) (hCgrad_pos : 0 < C_grad)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hcg_le : ∀ z ∈ frontier Ω, c_g ≤ ‖∇ ρ z‖)
    (hMg_le : ∀ z ∈ frontier Ω, ‖∇ ρ z‖ ≤ M_g)
    (hcg_z₀ : c_g ≤ ‖∇ ρ z₀‖)
    (hvol_strip : ∀ r : ℝ, 0 ≤ r →
      volume {y ∈ Ω | -r < ρ y} ≤ ENNReal.ofReal (C_vol * r))
    (chart : BoundaryFlatteningChart 3 Ω W ρ z₀)
    (hKlip_p : 0 < kLip)
    (hkLip_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ‖chart.Ψ y - chart.Ψ z‖ ≤ kLip * ‖y - z‖)
    (hMcone_ge : kLip * M_g / c_g ≤ M_cone)
    (cutoff : SmoothCutoff 1 2) :
    let ζ : ContDiffBump z₀ :=
      ⟨chart.domainRadius / 2, (3 / 4) * chart.domainRadius,
        half_pos chart.domainRadius_pos, by linarith [chart.domainRadius_pos]⟩
    ∃ (r₀_c C_chart : ℝ), 0 < r₀_c ∧ 0 < C_chart ∧
      ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀) →
        (∀ z ∈ frontier Ω,
          let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
          ∃ p₀ : EuclideanSpace ℝ (Fin (m + 1)),
            ∀ x ∈ Ω,
              let x₁ := ⟪x - z, e₁⟫_ℝ
              let x' := (x - z) - x₁ • e₁
              0 < x₁ → x₁ ≤ r_nt → ‖x'‖ ≤ M_cone * x₁ →
              ‖∇ u x - p₀‖ ≤ C_grad * x₁ ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) →
        ∀ r : ℝ, 0 < r → r ≤ r₀_c →
          ∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (ζ x * Δ u x) ≤
            ENNReal.ofReal (C_chart * r ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) := by
  intro ζ
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set β : ℝ := (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith
  have hgz₀_pos : 0 < ‖∇ ρ z₀‖ := lt_of_lt_of_le hcg_pos hcg_z₀
  let e_prod : E ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  set B_m : Set (Fin m → ℝ) := {y' : Fin m → ℝ | ‖e_prod.symm (0, y')‖ < chart.innerChartRadius}
  -- Gradient/Lipschitz bounds for `ζ` and uniform bound for `cutoff.density`.
  have hζ_cd : ContDiff ℝ ∞ ζ := ζ.contDiff
  have hζ_grad_cont : Continuous (∇ ζ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hζ_cd.continuous_fderiv (by norm_num))
  have hζ_tsupp : tsupport ζ = closedBall z₀ ((3 / 4) * chart.domainRadius) := ζ.tsupport_eq
  have hζ_zero_out : ∀ x, x ∉ closedBall z₀ ((3 / 4) * chart.domainRadius) →
      ζ x = 0 ∧ ∇ ζ x = 0 := fun x hx ↦ by
    have hnot : x ∈ (tsupport ζ)ᶜ := by rw [hζ_tsupp]; exact hx
    have hev : (ζ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
    refine ⟨hev.eq_of_nhds, ?_⟩
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ζ x) = 0
    rw [hev.fderiv_eq]
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun _ : E ↦ (0 : ℝ)) x) = 0
    rw [fderiv_const_apply, map_zero]
  obtain ⟨L_ζ0, hLζ0⟩ :=
    (isCompact_closedBall z₀ ((3 / 4) * chart.domainRadius)).exists_bound_of_continuousOn
      hζ_grad_cont.norm.continuousOn
  set L_ζ : ℝ := max L_ζ0 1
  have hLζ_pos : 0 < L_ζ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgradζ_le : ∀ x : E, ‖∇ ζ x‖ ≤ L_ζ := fun x ↦ by
    by_cases hx : x ∈ closedBall z₀ ((3 / 4) * chart.domainRadius)
    · have h1 := hLζ0 x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · rw [(hζ_zero_out x hx).2, norm_zero]; exact hLζ_pos.le
  have hζ_lip : ∀ x y : E, |ζ x - ζ y| ≤ L_ζ * ‖x - y‖ := fun x y ↦ by
    have hdiff : Differentiable ℝ ζ := hζ_cd.differentiable (by norm_num)
    have hbd : ∀ w : E, ‖fderiv ℝ ζ w‖ ≤ L_ζ := fun w ↦ by
      rw [← norm_gradient_eq_norm_fderiv]; exact hgradζ_le w
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff w)
        (fun w _ ↦ hbd w) (mem_univ y) (mem_univ x)
  obtain ⟨M_b0, hMb0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cutoff.continuous_density.abs.continuousOn (s := Icc (1 : ℝ) 2))
  set M_b : ℝ := max M_b0 1
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_le : ∀ t : ℝ, cutoff.density t ≤ M_b := fun t ↦ by
    by_cases ht : t ∈ Ioo (1 : ℝ) 2
    · have h1 := hMb0 t (Ioo_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (cutoff.nonneg_density t)] at h1
      exact h1.trans (le_max_left _ _)
    · rw [cutoff.density_eq_zero_of_notMem ht]; exact hMb_pos.le
  obtain ⟨kJac, lJac, hKjac_p, hLjac_p, hdet_cont, hdet_bd, hdet_lip⟩ :=
    chart.exists_det_fderiv_bounds (by norm_num)
  obtain ⟨mGradRho, lGradRho, hMgrad_p, hLgrad_p, hgradρ_cont, hgradρ_bd, hgradρ_lip⟩ :=
    chart.exists_grad_comp_bounds (by norm_num) hWo (hρ3.of_le (by norm_num))
  have hfiber_cone : ∀ {y₀ y_s : E},
      y₀ ∈ closedBall (0 : E) chart.chartRadius →
      y_s ∈ closedBall (0 : E) chart.chartRadius →
      y₀ 0 = 0 → 0 < y_s 0 →
      (∀ j : Fin (m + 1), j ≠ 0 → y_s j = y₀ j) →
      let z := chart.Ψ y₀
      let x := chart.Ψ y_s
      let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
      let x₁ := ⟪x - z, e₁⟫_ℝ
      let x' := (x - z) - x₁ • e₁
      z ∈ frontier Ω ∧ x ∈ Ω ∧
        (c_g / M_g) * y_s 0 ≤ x₁ ∧ x₁ ≤ kLip * y_s 0 ∧
        ‖x - z‖ ≤ kLip * y_s 0 ∧ ‖x'‖ ≤ (kLip * M_g / c_g) * x₁ :=
    fun hy₀ hy_s hy₀_0 hy_s_0 hy_eq ↦
      chart.fiber_nontangential_cone hΩo hWo hρ3 hc hcg_pos hMg_pos hhessρ
        hcg_le hMg_le hkLip_bd hy₀ hy_s hy₀_0 hy_s_0 hy_eq
  have hΔchart_pos : 0 < chart.chartRadius - chart.innerChartRadius :=
    sub_pos.2 chart.innerChartRadius_lt_chartRadius
  set r₀_c : ℝ :=
    min 1 (min (c_g / 2)
      (min (c_g * (chart.chartRadius - chart.innerChartRadius) / 2)
        (c_g * r_nt / (2 * kLip))))
  have hr₀c_pos : 0 < r₀_c := by
    dsimp only [r₀_c]
    exact lt_min zero_lt_one (lt_min (by positivity)
      (lt_min (by positivity) (div_pos (mul_pos hcg_pos hrnt_pos) (by positivity))))
  set C_fiber : ℝ :=
    (lJac + kJac * L_ζ * kLip) * (L₀ * mGradRho) +
      kJac * (C_grad * kLip ^ β * mGradRho + L₀ * lGradRho)
  have hCfiber_pos : 0 < C_fiber := by positivity
  set C_chart : ℝ :=
    3 * L₀ * L_ζ * C_vol +
      c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 / c_g) ^ β)) + 1
  have hCchart_pos : 0 < C_chart := by positivity
  refine ⟨r₀_c, C_chart, hr₀c_pos, hCchart_pos, ?_⟩
  intro u hu_cd hu_conv hgrad_u hnt_grad r hr_pos hr_le
  set r_c : ℝ := r / ‖∇ ρ z₀‖
  have hrc_pos : 0 < r_c := div_pos hr_pos hgz₀_pos
  have hr_le1 : r ≤ 1 := hr_le.trans (min_le_left _ _)
  have hrc_le_div : r_c ≤ r / c_g := div_le_div_of_nonneg_left hr_pos.le hcg_pos hcg_z₀
  have h2rc_le1 : 2 * r_c ≤ 1 := by
    have h1 : r ≤ c_g / 2 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r / c_g ≤ 1 / 2 := (div_le_iff₀ hcg_pos).2 (by linarith)
    linarith
  have h2rc_le_δ : 2 * r_c ≤ chart.chartRadius - chart.innerChartRadius := by
    have h1 : r ≤ c_g * (chart.chartRadius - chart.innerChartRadius) / 2 :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : r / c_g ≤ (chart.chartRadius - chart.innerChartRadius) / 2 :=
      (div_le_iff₀ hcg_pos).2 (by linarith)
    linarith
  have h2rc_le_rnt : kLip * (2 * r_c) ≤ r_nt := by
    have h1 : r ≤ c_g * r_nt / (2 * kLip) :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : 2 * kLip * r ≤ c_g * r_nt := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * kLip)).1 h1
      linarith
    calc kLip * (2 * r_c) ≤ kLip * (2 * (r / c_g)) :=
          mul_le_mul_of_nonneg_left (by linarith) hKlip_p.le
      _ = (2 * kLip * r) / c_g := by ring
      _ ≤ (c_g * r_nt) / c_g := div_le_div_of_nonneg_right h2 hcg_pos.le
      _ = r_nt := mul_div_cancel_left₀ r_nt hcg_pos.ne'
  set s_fn : E → ℝ := fun x ↦ -(‖∇ ρ z₀‖⁻¹ * ρ x)
  have hs_cd : ContDiffOn ℝ 3 s_fn W := (contDiffOn_const.mul hρ3).neg
  have hΔ_nn : ∀ x ∈ Ω, 0 ≤ Δ u x := fun x hx ↦
    (norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx).1
  have hΔ_cont : ContinuousOn (Δ u) Ω := hu_cd.continuousOn_laplacian hΩo
  have hgradu_cont : ContinuousOn (∇ u) Ω :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen hΩo (by norm_num))
  have hcl_32_sub : closedBall z₀ ((3 / 4) * chart.domainRadius) ⊆
      closedBall z₀ chart.domainRadius :=
    closedBall_subset_closedBall (by linarith [chart.domainRadius_pos])
  have hcl_32_W : closedBall z₀ ((3 / 4) * chart.domainRadius) ⊆ W :=
    hcl_32_sub.trans chart.closedBall_domainRadius_subset
  have hstep : ∀ ε : ℝ, 0 < ε → 2 * ε ≤ r_c →
      ∫⁻ x in Ω, ENNReal.ofReal
        (ζ x * (cutoff.primitive (s_fn x / ε) - cutoff.primitive (s_fn x / r_c)) * Δ u x) ≤
        ENNReal.ofReal (C_chart * r ^ β) := fun ε hε h2ε ↦ by
    have hT2_bd := single_chart_t2_bound hΩo hcg_pos hMg_pos hL₀_pos hCgrad_pos hLζ_pos hMb_pos
      hrc_pos hε h2ε hKlip_p hKjac_p hLjac_p hMgrad_p hLgrad_p chart
      hdet_cont hdet_bd hdet_lip hgradρ_cont hgradρ_bd hgradρ_lip hfiber_cone
      hMcone_ge h2rc_le1 h2rc_le_δ h2rc_le_rnt ζ
      (fun x hx ↦ (hζ_zero_out x fun h ↦ hx (hcl_32_sub h)).1) hζ_lip
      cutoff hb_le hgradu_cont hgrad_u hnt_grad
    have h2rc_pow : (2 * r_c) ^ β ≤ (2 / c_g) ^ β * r ^ β := by
      calc (2 * r_c) ^ β ≤ (2 * (r / c_g)) ^ β :=
            Real.rpow_le_rpow (by positivity) (by linarith) hβ_pos.le
        _ = ((2 / c_g) * r) ^ β := by congr 1; ring
        _ = (2 / c_g) ^ β * r ^ β := Real.mul_rpow (by positivity) hr_pos.le
    have hC_ge : 3 * L₀ * L_ζ * C_vol * r ^ β +
        c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 * r_c) ^ β)) ≤ C_chart * r ^ β := by
      have h1 : c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 * r_c) ^ β)) ≤
          c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 / c_g) ^ β)) * r ^ β := by
        calc c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 * r_c) ^ β))
            ≤ c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * ((2 / c_g) ^ β * r ^ β))) := by
              gcongr
          _ = c_g⁻¹ * ((volume B_m).toReal * (2 * C_fiber * (2 / c_g) ^ β)) * r ^ β := by ring
      have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr_pos β
      dsimp only [C_chart]; nlinarith
    have hrad_eq : (3 / 4 : ℝ) * chart.domainRadius = (3 / 2) * (chart.domainRadius / 2) := by
      ring
    exact single_chart_strip_step_bound hΩo hWo hclW hρ3 hsign hcg_pos hCvol_pos hL₀_pos hLζ_pos
      (hrad_eq ▸ hcl_32_W) hcg_z₀ hvol_strip hr_pos hr_le1 hβ_le1 rfl hε h2ε ζ
      (hrad_eq ▸ hζ_tsupp) (hrad_eq ▸ hζ_zero_out) hgradζ_le
      cutoff.continuous_density (fun _ ht ↦ cutoff.density_eq_zero_of_notMem ht)
      (cutoff.contDiff_primitive.of_le (by norm_num)) cutoff.hasDerivAt_primitive
      cutoff.monotone_primitive (fun t ↦ ⟨cutoff.primitive_nonneg t, cutoff.primitive_le_one t⟩)
      (fun _ ht ↦ cutoff.primitive_eq_zero_of_le ht)
      (fun _ ht ↦ cutoff.primitive_eq_one_of_ge ht)
      hu_cd hΔ_nn hΔ_cont hgradu_cont hgrad_u hT2_bd hC_ge
  -- Pass `ε_k = r_c / (2 * (k + 2)) → 0` via `lintegral_iSup'`.
  let ε_seq : ℕ → ℝ := fun k ↦ r_c / (2 * ((k : ℝ) + 2))
  let f_seq : ℕ → E → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal
      (ζ x * (cutoff.primitive (s_fn x / ε_seq k) - cutoff.primitive (s_fn x / r_c)) * Δ u x)
  have hf_meas : ∀ k : ℕ, AEMeasurable (f_seq k) (volume.restrict Ω) := fun k ↦ by
    have hcont : ContinuousOn
        (fun x ↦ ζ x * (cutoff.primitive (s_fn x / ε_seq k) -
          cutoff.primitive (s_fn x / r_c)) * Δ u x) Ω :=
      (ζ.continuous.continuousOn.mul
        ((cutoff.contDiff_primitive.continuous.comp_continuousOn
            ((hs_cd.continuousOn.mono (subset_closure.trans hclW)).div_const (ε_seq k))).sub
          (cutoff.contDiff_primitive.continuous.comp_continuousOn
            ((hs_cd.continuousOn.mono (subset_closure.trans hclW)).div_const r_c)))).mul hΔ_cont
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hcont.aestronglyMeasurable hΩo.measurableSet).aemeasurable
  have hf_mono : ∀ᵐ x ∂(volume.restrict Ω), Monotone fun k ↦ f_seq k x := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx k₁ k₂ hk
    have hs_pos : 0 < s_fn x := by
      have hρ_neg : ρ x < 0 := (hsign x (hclW (subset_closure hx))).1 hx
      dsimp only [s_fn]
      have : 0 < ‖∇ ρ z₀‖⁻¹ * (-ρ x) := mul_pos (inv_pos.2 hgz₀_pos) (neg_pos.2 hρ_neg)
      linarith
    have hε_pos2 : 0 < ε_seq k₂ := div_pos hrc_pos (by positivity)
    have hε_le : ε_seq k₂ ≤ ε_seq k₁ := by
      dsimp only [ε_seq]
      refine div_le_div_of_nonneg_left hrc_pos.le (by positivity) ?_
      have : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.2 hk
      linarith
    have hσ_le : cutoff.primitive (s_fn x / ε_seq k₁) ≤ cutoff.primitive (s_fn x / ε_seq k₂) :=
      cutoff.monotone_primitive (div_le_div_of_nonneg_left hs_pos.le hε_pos2 hε_le)
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hσ_le _) ζ.nonneg) (hΔ_nn x hx)
  have hpt_sup : ∀ x ∈ {y ∈ Ω | -r < ρ y},
      ENNReal.ofReal (ζ x * Δ u x) ≤ ⨆ k, f_seq k x := fun x ⟨hxΩ, hxstrip⟩ ↦ by
    have hs_pos : 0 < s_fn x := by
      have hρ_neg : ρ x < 0 := (hsign x (hclW (subset_closure hxΩ))).1 hxΩ
      dsimp only [s_fn]
      have : 0 < ‖∇ ρ z₀‖⁻¹ * (-ρ x) := mul_pos (inv_pos.2 hgz₀_pos) (neg_pos.2 hρ_neg)
      linarith
    have hs_lt_rc : s_fn x < r_c := by
      dsimp only [s_fn, r_c]
      have h1 : -ρ x < r := by linarith
      calc -(‖∇ ρ z₀‖⁻¹ * ρ x) = ‖∇ ρ z₀‖⁻¹ * (-ρ x) := by ring
        _ < ‖∇ ρ z₀‖⁻¹ * r := mul_lt_mul_of_pos_left h1 (inv_pos.2 hgz₀_pos)
        _ = r / ‖∇ ρ z₀‖ := by rw [div_eq_inv_mul]
    obtain ⟨k, hk⟩ := exists_nat_gt (r_c / s_fn x)
    have h2ε_lt : 2 * ε_seq k < s_fn x := by
      dsimp only [ε_seq]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 : r_c / s_fn x < (k : ℝ) + 2 := lt_trans hk (by linarith)
      have h2 : r_c < ((k : ℝ) + 2) * s_fn x := (div_lt_iff₀ hs_pos).1 h1
      have h3 : 2 * (r_c / (2 * ((k : ℝ) + 2))) = r_c / ((k : ℝ) + 2) := by
        field_simp [hk_pos.ne']
      rw [h3]
      exact (div_lt_iff₀ hk_pos).2 (by linarith)
    have hσ1 : cutoff.primitive (s_fn x / ε_seq k) = 1 :=
      cutoff.primitive_eq_one_of_ge ((le_div_iff₀ (div_pos hrc_pos (by positivity))).2 h2ε_lt.le)
    have hσ0 : cutoff.primitive (s_fn x / r_c) = 0 :=
      cutoff.primitive_eq_zero_of_le ((div_le_one hrc_pos).2 hs_lt_rc.le)
    refine le_iSup_of_le k ?_
    dsimp only [f_seq]
    rw [hσ1, hσ0, sub_zero, mul_one]
  calc ∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (ζ x * Δ u x)
      ≤ ∫⁻ x in {y ∈ Ω | -r < ρ y}, ⨆ k, f_seq k x :=
        setLIntegral_mono_ae'
          ((hρ3.continuousOn.mono (subset_closure.trans hclW)).isOpen_inter_preimage
            hΩo isOpen_Ioi).measurableSet
          (Filter.Eventually.of_forall hpt_sup)
    _ ≤ ∫⁻ x in Ω, ⨆ k, f_seq k x :=
        lintegral_mono_set fun _ hx ↦ hx.1
    _ = ⨆ k, ∫⁻ x in Ω, f_seq k x := lintegral_iSup' hf_meas hf_mono
    _ ≤ ENNReal.ofReal (C_chart * r ^ β) := iSup_le fun k ↦ by
        have hεk_pos : 0 < ε_seq k := div_pos hrc_pos (by positivity)
        have h2εk_le : 2 * ε_seq k ≤ r_c := by
          dsimp only [ε_seq]
          have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have h3 : 2 * (r_c / (2 * ((k : ℝ) + 2))) = r_c / ((k : ℝ) + 2) := by
            field_simp [hk_pos.ne']
          rw [h3]
          exact div_le_self hrc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact hstep (ε_seq k) hεk_pos h2εk_le

end SingleChartStrip

section GlobalBoundaryStrip

/-- **Boundary strip Laplacian integral estimate `(E2)`**: for a bounded uniformly convex `C³`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), there exist universal `r₀ > 0` and `C_strip > 0` such that every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` with `det D²u ≤ Lam` and `C³` boundary datum `φ` bounded by `Mφ`
satisfies
`∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (C_strip * r^(1/(n+1)))`
for all `0 < r ≤ r₀`. -/
theorem exists_boundary_strip_lintegral_laplacian_le {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {Lam Mφ : ℝ} (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (r₀ C_strip : ℝ), 0 < r₀ ∧ 0 < C_strip ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (Δ u x) ≤
            ENNReal.ofReal (C_strip * r ^ ((1 : ℝ) / ((n : ℝ) + 1))) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hn_pos : 0 < m + 1 := Nat.succ_pos m
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨_, _, _, L₀, _, _, _, hL₀_pos, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn_pos hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  obtain ⟨c_g, M_g, _, _, _, _, _, hcg_pos, hcg_Mg, _, _, _, _, _, hcg_le, hMg_le, _, _⟩ :=
    exists_uniformConvex_geometry hn_pos hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hcg_pos hcg_Mg
  obtain ⟨C_vol, hCvol_pos, hvol_strip⟩ :=
    measure_boundary_strip_le hn_pos hΩo hΩb hΩne hΩc hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign hhessρ
  let cutoff : SmoothCutoff 1 2 := SmoothCutoff.ofInterval (by norm_num : (1 : ℝ) < 2)
  -- Choose a local boundary-flattening chart at every `z ∈ frontier Ω`.
  have hchart_ex : ∀ z : frontier Ω, BoundaryFlatteningChart 3 Ω W ρ z.1 := fun z ↦
    Classical.choice (exists_boundaryFlatteningChart (k := 3) (by norm_num) (by simp)
      hWo hρ3 hsign (hclW (frontier_subset_closure z.2))
      (hfrρ z.1 z.2).1 (hfrρ z.1 z.2).2)
  have hkLip_ex : ∀ z : frontier Ω, ∃ kLip : ℝ, 0 < kLip ∧
      ∀ y ∈ closedBall (0 : E) (hchart_ex z).chartRadius,
        ∀ w ∈ closedBall (0 : E) (hchart_ex z).chartRadius,
          ‖(hchart_ex z).Ψ y - (hchart_ex z).Ψ w‖ ≤ kLip * ‖y - w‖ := fun z ↦
    (hchart_ex z).exists_lipschitz_bound (by norm_num)
  choose kLip_fn hkLip_pos hkLip_bd using hkLip_ex
  -- Cover compact `frontier Ω` by finitely many chart balls
  -- `ball z ((hchart_ex z).domainRadius / 2)`.
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨I, hI_cov⟩ := hfr_cpt.elim_finite_subcover
    (fun z : frontier Ω ↦ ball z.1 ((hchart_ex z).domainRadius / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.2
      ⟨⟨x, hx⟩, mem_ball_self (half_pos (hchart_ex ⟨x, hx⟩).domainRadius_pos)⟩)
  -- Single global non-tangential gradient Hölder estimate with `M_cone` covering all charts in `I`.
  set M_cone : ℝ := 1 + ∑ i ∈ I, kLip_fn i * M_g / c_g
  have hMcone_ge1 : 1 ≤ M_cone :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (hkLip_pos i).le hMg_pos.le) hcg_pos.le)
  have hMcone_i : ∀ i ∈ I, kLip_fn i * M_g / c_g ≤ M_cone := fun i hi ↦ by
    have hle : kLip_fn i * M_g / c_g ≤ ∑ j ∈ I, kLip_fn j * M_g / c_g :=
      Finset.single_le_sum (fun j _ ↦
        div_nonneg (mul_nonneg (hkLip_pos j).le hMg_pos.le) hcg_pos.le) hi
    dsimp only [M_cone]; linarith
  obtain ⟨r_nt, C_grad, hrnt_pos, hCgrad_pos, hnt_all⟩ :=
    exists_nontangential_boundary_grad_holder hn hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign
      hfrρ hhessρ hLam hMφ hMcone_ge1
  -- Extract per-chart radius and constant for each `i ∈ I`.
  have hsingle : ∀ i : frontier Ω, i ∈ I →
      ∃ (r₀_i C_i : ℝ), 0 < r₀_i ∧ 0 < C_i ∧
        let ζ : ContDiffBump i.1 :=
          ⟨(hchart_ex i).domainRadius / 2, (3 / 4) * (hchart_ex i).domainRadius,
            half_pos (hchart_ex i).domainRadius_pos,
            by linarith [(hchart_ex i).domainRadius_pos]⟩
        ∀ {u : E → ℝ}, ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
          (∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀) →
          (∀ z ∈ frontier Ω,
            let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
            ∃ p₀ : E, ∀ x ∈ Ω,
              let x₁ := ⟪x - z, e₁⟫_ℝ
              let x' := (x - z) - x₁ • e₁
              0 < x₁ → x₁ ≤ r_nt → ‖x'‖ ≤ M_cone * x₁ →
              ‖∇ u x - p₀‖ ≤ C_grad * x₁ ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) →
          ∀ r : ℝ, 0 < r → r ≤ r₀_i →
            ∫⁻ x in {y ∈ Ω | -r < ρ y}, ENNReal.ofReal (ζ x * Δ u x) ≤
              ENNReal.ofReal (C_i * r ^ ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) :=
    fun i hi ↦ single_chart_strip_integral_le hΩo hWo hclW hρ3 hsign hc hcg_pos hMg_pos
      hCvol_pos hL₀_pos hrnt_pos hCgrad_pos hhessρ hcg_le
      (fun w hw ↦ hMg_le w (frontier_subset_closure hw)) (hcg_le i.1 i.2) hvol_strip
      (hchart_ex i) (hkLip_pos i) (hkLip_bd i) (hMcone_i i hi) cutoff
  choose r₀_chart C_chart hr₀_pos hC_pos hchart_est using hsingle
  -- Positive thickness `r_cov` inside which `{y ∈ Ω | -r_cov < ρ y} ⊆ U_cov`.
  set U_cov : Set E := ⋃ i ∈ I, ball i.1 ((hchart_ex i).domainRadius / 2)
  have hUcov_open : IsOpen U_cov := isOpen_biUnion fun _ _ ↦ isOpen_ball
  set K_rem : Set E := closure Ω \ U_cov
  have hKrem_cpt : IsCompact K_rem :=
    hΩb.isCompact_closure.diff hUcov_open
  have hKrem_pos : ∀ x ∈ K_rem, 0 < -ρ x := fun x ⟨hx_cl, hx_notU⟩ ↦ by
    have hxΩ : x ∈ Ω := by
      by_contra hnotΩ
      have hx_fr : x ∈ frontier Ω := ⟨hx_cl, by rwa [hΩo.interior_eq]⟩
      exact hx_notU (hI_cov hx_fr)
    exact neg_pos.2 ((hsign x (hclW hx_cl)).1 hxΩ)
  have hr_cov_ex : ∃ r_cov : ℝ, 0 < r_cov ∧ ∀ x ∈ K_rem, r_cov ≤ -ρ x := by
    by_cases hne : K_rem.Nonempty
    · obtain ⟨x_min, hx_min, hmin⟩ :=
        hKrem_cpt.exists_isMinOn hne
          ((hρ3.continuousOn.mono (sdiff_subset.trans hclW)).neg)
      exact ⟨-ρ x_min, hKrem_pos x_min hx_min, fun x hx ↦ hmin hx⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hne] at hx; exact False.elim hx⟩
  obtain ⟨r_cov, hrcov_pos, hrcov_le⟩ := hr_cov_ex
  -- Universal radius `r₀` and strip constant `C_strip`.
  let r_list : Finset ℝ := insert r_cov (I.attach.image fun i ↦ r₀_chart i.1 i.2)
  have hr_list_ne : r_list.Nonempty := Finset.insert_nonempty _ _
  set r₀ : ℝ := r_list.min' hr_list_ne
  have hr₀_pos_val : 0 < r₀ := by
    rw [Finset.lt_min'_iff]
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact hrcov_pos
    · rcases Finset.mem_image.1 ha' with ⟨i, _, rfl⟩
      exact hr₀_pos i.1 i.2
  have hr₀_le_cov : r₀ ≤ r_cov := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hr₀_le_i : ∀ (i : frontier Ω) (hi : i ∈ I), r₀ ≤ r₀_chart i hi := fun i hi ↦
    Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩))
  set C_strip : ℝ := (∑ i ∈ I.attach, C_chart i.1 i.2) + 1
  have hCstrip_pos : 0 < C_strip :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hC_pos i.1 i.2).le) zero_lt_one
  refine ⟨r₀, C_strip, hr₀_pos_val, hCstrip_pos, ?_⟩
  intro u φ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry r hr_pos hr_le
  have hgrad_u : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀ :=
    (hglob hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry).2.2
  have hnt_u := hnt_all hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  set β : ℝ := (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
  set S_r : Set E := {y ∈ Ω | -r < ρ y}
  have hSr_open : IsOpen S_r :=
    (hρ3.continuousOn.mono (subset_closure.trans hclW)).isOpen_inter_preimage hΩo isOpen_Ioi
  have hΔ_cont : ContinuousOn (Δ u) Ω := hu_cd.continuousOn_laplacian hΩo
  have hΔ_nn : ∀ x ∈ Ω, 0 ≤ Δ u x := fun x hx ↦
    (norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx).1
  let ζ_fn : frontier Ω → E → ℝ := fun i x ↦
    (⟨(hchart_ex i).domainRadius / 2, (3 / 4) * (hchart_ex i).domainRadius,
      half_pos (hchart_ex i).domainRadius_pos,
      by linarith [(hchart_ex i).domainRadius_pos]⟩ : ContDiffBump i.1) x
  have hζ_nn : ∀ i x, 0 ≤ ζ_fn i x := fun i x ↦ ContDiffBump.nonneg _
  have hsum_ge1 : ∀ x ∈ S_r, (1 : ℝ) ≤ ∑ i ∈ I.attach, ζ_fn i.1 x := fun x ⟨hxΩ, hxstrip⟩ ↦ by
    have hxU : x ∈ U_cov := by
      by_contra hnotU
      have h1 : r_cov ≤ -ρ x := hrcov_le x ⟨subset_closure hxΩ, hnotU⟩
      have h2 : -ρ x < r := by linarith
      linarith [hr_le.trans hr₀_le_cov]
    rcases mem_iUnion₂.1 hxU with ⟨i, hi, hball⟩
    have h1 : ζ_fn i x = 1 :=
      ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hball)
    calc (1 : ℝ) = ζ_fn i x := h1.symm
      _ ≤ ∑ j ∈ I.attach, ζ_fn j.1 x :=
          Finset.single_le_sum (f := fun j : {x // x ∈ I} ↦ ζ_fn j.1 x)
            (fun j _ ↦ hζ_nn j.1 x) (Finset.mem_attach I ⟨i, hi⟩)
  have hpt_le : ∀ x ∈ S_r,
      ENNReal.ofReal (Δ u x) ≤ ∑ i ∈ I.attach, ENNReal.ofReal (ζ_fn i.1 x * Δ u x) :=
    fun x hx ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hζ_nn i.1 x) (hΔ_nn x hx.1),
        ← Finset.sum_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Δ u x = 1 * Δ u x := (one_mul _).symm
        _ ≤ (∑ i ∈ I.attach, ζ_fn i.1 x) * Δ u x :=
            mul_le_mul_of_nonneg_right (hsum_ge1 x hx) (hΔ_nn x hx.1)
  have hmeas_term : ∀ i ∈ I.attach,
      AEMeasurable (fun x ↦ ENNReal.ofReal (ζ_fn i.1 x * Δ u x)) (volume.restrict S_r) :=
    fun i _ ↦ by
      have hζc : Continuous (ζ_fn i.1) := ContDiffBump.continuous _
      have hc : ContinuousOn (fun x ↦ ζ_fn i.1 x * Δ u x) S_r :=
        hζc.continuousOn.mul (hΔ_cont.mono fun _ hy ↦ hy.1)
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hc.aestronglyMeasurable hSr_open.measurableSet).aemeasurable
  calc ∫⁻ x in S_r, ENNReal.ofReal (Δ u x)
      ≤ ∫⁻ x in S_r, ∑ i ∈ I.attach, ENNReal.ofReal (ζ_fn i.1 x * Δ u x) :=
        setLIntegral_mono_ae' hSr_open.measurableSet (Filter.Eventually.of_forall hpt_le)
    _ = ∑ i ∈ I.attach, ∫⁻ x in S_r, ENNReal.ofReal (ζ_fn i.1 x * Δ u x) :=
        lintegral_finsetSum' _ hmeas_term
    _ ≤ ∑ i ∈ I.attach, ENNReal.ofReal (C_chart i.1 i.2 * r ^ β) :=
        Finset.sum_le_sum fun i _ ↦
          hchart_est i.1 i.2 hu_cd hu_conv hgrad_u hnt_u r hr_pos
            (hr_le.trans (hr₀_le_i i.1 i.2))
    _ = ENNReal.ofReal (∑ i ∈ I.attach, C_chart i.1 i.2 * r ^ β) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (hC_pos i.1 i.2).le (Real.rpow_nonneg hr_pos.le β)).symm
    _ ≤ ENNReal.ofReal (C_strip * r ^ β) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_strip]; linarith)
          (Real.rpow_nonneg hr_pos.le β)

end GlobalBoundaryStrip

end TauCeti.PDE.MongeAmpere
