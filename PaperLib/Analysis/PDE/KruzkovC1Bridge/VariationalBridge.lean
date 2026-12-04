module

public import PaperLib.Analysis.PDE.KruzkovC1Bridge.TraceContinuity

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Corrias–Falcone–Natalini $C^1$ Convex Flux Variational Bridge

Establishes the Corrias–Falcone–Natalini variational representation theorem for one-dimensional
scalar conservation laws $\partial_t u + \partial_x(F(u)) = 0$ with an arbitrary $C^1$, convex,
superlinear flux $F : \mathbb{R} \to \mathbb{R}$ (allowing flat segments where $F'$ is constant
and points where $F''$ fails to exist) and bounded initial datum $u_0 \in L^\infty(\mathbb{R})$:

* Letting $U_0(y) = \int_0^y u_0(s)\,\mathrm{d}s$ and
  $U(t, x) = \mathrm{hopfLaxEvo}(F^*, U_0, t, x)$ be the unique evolutionary viscosity solution of
  $\partial_t U + F(\partial_x U) = 0$
  with $U(0, \cdot) = U_0$, the piecewise profile
  $$u(t, x) = \begin{cases} u_0(x), & t \le 0, \\ \partial_x U(t, x), & t > 0, \end{cases}$$
  is a global 1D Kružkov entropy solution
  (`TauCeti.PDE.isKruzkovEntropySolution1D_deriv_hopfLaxEvo`).
* Every global 1D Kružkov entropy solution $w$ of $\partial_t w + \partial_x(F(w)) = 0$ with
  initial datum $u_0$ satisfies $w(t, \cdot) =_{\mathrm{a.e.}} u(t, \cdot)$ for every $t \ge 0$
  (`TauCeti.PDE.kruzkovEntropySolution1D_ae_eq_deriv_hopfLaxEvo`).

## Main declarations

* `TauCeti.PDE.isKruzkovEntropySolution1D_deriv_hopfLaxEvo`: global 1D Kružkov entropy solution
  existence and variational representation for arbitrary $C^1$ convex superlinear fluxes and
  $L^\infty(\mathbb{R})$ initial data.
* `TauCeti.PDE.kruzkovEntropySolution1D_ae_eq_deriv_hopfLaxEvo`: a.e. uniqueness and variational
  identification for every 1D Kružkov entropy solution with initial datum `u₀`.
* `TauCeti.PDE.corriasFalconeNatalini_flatSpot_witness`: non-vacuity witness on a genuine
  non-strictly-convex, non-$C^2$ flux with a flat spot and discontinuous initial datum.
* `TauCeti.PDE.not_fenchelBiconjugate_of_nonconvex_witness` and
  `TauCeti.PDE.fenchelConjugate_sublinear_eq_top_witness`: sharpness witnesses for the convexity
  and superlinearity hypotheses.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Corrias–Falcone–Natalini Variational Representation and Uniqueness -/

section CorriasFalconeNatalini

/-- **Corrias–Falcone–Natalini $C^1$ convex flux variational representation theorem**:
for any $C^1$, convex, superlinear flux $F : \mathbb{R} \to \mathbb{R}$ and any initial datum
$u_0 \in L^\infty(\mathbb{R})$ with $|u_0(x)| \le M$ a.e. ($M \ge 0$), let
$U_0(y) = \int_0^y u_0(s)\,\mathrm{d}s$ and let $U(t, x) = \mathrm{hopfLaxEvo}(F^*, U_0, t, x)$
be the unique evolutionary viscosity solution of $\partial_t U + F(\partial_x U) = 0$
with $U(0, \cdot) = U_0$. Then the piecewise spatial derivative
$$u(t, x) = \begin{cases} u_0(x), & t \le 0, \\ \partial_x U(t, x), & t > 0, \end{cases}$$
is a global one-dimensional Kružkov entropy solution of $\partial_t u + \partial_x(F(u)) = 0$
with initial datum $u_0$. -/
theorem isKruzkovEntropySolution1D_deriv_hopfLaxEvo {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
    let U : ℝ → ℝ → ℝ := hopfLaxEvo (fenchelConj1D F) U₀
    let u : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ 0 then u₀ x else deriv (U t) x
    IsKruzkovEntropySolution1D F u₀ u := by
  intro U₀ U u
  let L := fenchelConj1D F
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ := lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  have hLc : Continuous L := continuous_fenchelConj1D hF1.continuous hFsup
  have hLconv : ConvexOn ℝ univ L := convexOn_fenchelConj1D hF1.continuous hFsup
  have hL_sup : Tendsto (fun w : ℝ ↦ L w / ‖w‖) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using tendsto_fenchelConj1D_div_abs_atTop hF1.continuous hFsup
  have hL_bddB : BddBelow (range L) := ⟨-F 0, forall_mem_range.2 fun w ↦ by
    have h := mul_sub_le_fenchelConj1D hF1.continuous hFsup 0 w
    rw [zero_mul, zero_sub] at h
    exact h⟩
  let U_ext : ℝ → ℝ → ℝ := fun t x ↦ U (max t 0) x
  have hU_contOn : ContinuousOn (Function.uncurry U) (Ici (0 : ℝ) ×ˢ univ) :=
    continuousOn_hopfLaxEvo hU₀ hLc hLconv hL_sup
  have hU_ext_cont : Continuous (Function.uncurry U_ext) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (max p.1 0, p.2)) :=
      (continuous_fst.max continuous_const).prodMk continuous_snd
    have hsub : ∀ p : ℝ × ℝ, (max p.1 0, p.2) ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p ↦
      ⟨le_max_right p.1 0, trivial⟩
    exact hU_contOn.comp_continuous hmap hsub
  have hderiv_meas : Measurable (fun p : ℝ × ℝ ↦ deriv (U_ext p.1) p.2) :=
    measurable_deriv_with_param hU_ext_cont
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hu_eq_ext : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      Function.uncurry u p = deriv (U_ext p.1) p.2 := fun p hp ↦ by
    have hp1 : 0 < p.1 := hp.1
    change (if p.1 ≤ 0 then u₀ p.2 else deriv (U p.1) p.2) = deriv (U (max p.1 0)) p.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hp1 (not_lt.mpr h), max_eq_left hp1.le]
  have hu_aem : AEStronglyMeasurable (Function.uncurry u)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    refine hderiv_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self |>.congr ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with p hp
    exact (hu_eq_ext p hp).symm
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hu_ae_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      ‖Function.uncurry u p‖ ≤ M := by
    have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume,
        |deriv (U_ext p.1) p.2| ≤ M := by
      change ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume,
        (abs ∘ fun q : ℝ × ℝ ↦ deriv (U_ext q.1) q.2) p ≤ M
      rw [Measure.ae_prod_iff_ae_ae
        (measurableSet_le (continuous_abs.measurable.comp hderiv_meas) measurable_const)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hUt_lip : LipschitzWith ⟨M, hM⟩ (U t) := lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht.le
      refine Eventually.of_forall fun x ↦ ?_
      have heq : U_ext t = U t := funext fun y ↦ by dsimp only [U_ext]; rw [max_eq_left ht.le]
      rw [Function.comp_apply, heq, ← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (x₀ := x) hUt_lip
    rw [← hprod_eq] at h1
    filter_upwards [h1, ae_restrict_mem hD_open.measurableSet] with p hp1 hp2
    rw [Real.norm_eq_abs, hu_eq_ext p hp2]
    exact hp1
  have hmem_top : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
    memLp_top_of_bound hu_aem M hu_ae_bd
  have hloc_slice : ∀ t ≥ 0, LocallyIntegrable (u t) volume := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [u] using hu₀_loc
    · have hcongr : u t = fun x ↦ deriv (U t) x :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)
      rw [hcongr]
      have hUt_lip : LipschitzWith ⟨M, hM⟩ (U t) :=
        lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht_pos.le
      intro x
      refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
      exact Integrable.mono' (integrableOn_const (C := M) isCompact_Icc.measure_lt_top.ne)
        (measurable_deriv (U t)).aestronglyMeasurable.restrict
        (Eventually.of_forall fun y ↦ norm_deriv_le_of_lipschitz (x₀ := y) hUt_lip)
  have hzero : u 0 =ᵐ[volume] u₀ := Eventually.of_forall fun x ↦ by simp [u]
  have hloc_u : LocallyIntegrableOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := by
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
    refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)), ?_⟩
    exact Integrable.mono' (integrableOn_const (C := M) hK_comp.measure_lt_top.ne)
      (hu_aem.mono_measure (Measure.restrict_mono hK_sub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hK_sub hu_ae_bd)
  have hloc_Fu : LocallyIntegrableOn (F ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := by
    obtain ⟨MF, hMF⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hF1.continuous.continuousOn
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
    refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)), ?_⟩
    refine Integrable.mono' (integrableOn_const (C := MF) hK_comp.measure_lt_top.ne)
      ((hF1.continuous.comp_aestronglyMeasurable hu_aem).mono_measure
        (Measure.restrict_mono hK_sub le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub hu_ae_bd] with q hq
    rw [Real.norm_eq_abs] at hq
    exact hMF (Function.uncurry u q) (abs_le.mp hq)
  refine ⟨hmem_top, hloc_slice, hzero,
    fun K hK t₀ ht₀ ↦ tendsto_l1_deriv_hopfLaxEvo hF1 hFconv hFsup hM hu₀_loc hu₀_bd hK ht₀,
    hloc_u, hloc_Fu, fun k φ hφ ↦ ?_⟩
  obtain ⟨η, hη_top, hη_nn, hη_supp, hη_one, hη_even⟩ := exists_even_unit_mollifier
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_le1 : ∀ m, ε m ≤ 1 := fun m ↦ by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
  let um : ℕ → ℝ → ℝ → ℝ := fun m ↦ laxOleinikCanonicalSol (Fm m) M u₀
  have hFm_cd : ∀ m, ContDiff ℝ 2 (Fm m) := fun m ↦
    contDiff_two_approxFlux hF1.continuous hη_top hη_supp (hε_pos m)
  have hFm_c1 : ∀ m, ContDiff ℝ 1 (Fm m) := fun m ↦ (hFm_cd m).of_le (by norm_num)
  have hFm_sc : ∀ m, StrictConvexOn ℝ univ (Fm m) := fun m ↦
    strictConvexOn_approxFlux hF1.continuous hFconv hη_top.continuous hη_nn hη_supp (hε_pos m)
  have hFm_Top : ∀ m, Tendsto (deriv (Fm m)) atTop atTop := fun m ↦
    tendsto_deriv_approxFlux_atTop hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hFm_Bot : ∀ m, Tendsto (deriv (Fm m)) atBot atBot := fun m ↦
    tendsto_deriv_approxFlux_atBot hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hum_sol : ∀ m, IsKruzkovEntropySolution1D (Fm m) u₀ (um m) := fun m ↦
    isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd
  let gm : ℕ → ℝ × ℝ → ℝ := fun m p ↦
    if 0 < p.1 then laxOleinikSol (scalarLegendre (Fm m)) U₀ p.1 p.2 else 0
  let g : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 then deriv (U_ext p.1) p.2 else 0
  have hgm_meas : ∀ m, Measurable (gm m) := fun m ↦ by
    have hLm1 : ContDiff ℝ 1 (scalarLegendre (Fm m)) :=
      contDiff_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m)
    obtain ⟨Cm, hCm⟩ := exists_linear_le_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m)
      (hFm_Bot m) (M + 1)
    exact measurable_laxOleinikSol hLm1 hU₀ hCm
  have hg_meas : Measurable g :=
    hderiv_meas.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hae_prod_lim : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      Tendsto (fun m ↦ um m p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    let Good : Set (ℝ × ℝ) := {p : ℝ × ℝ | Tendsto (fun m ↦ dist (gm m p) (g p)) atTop (𝓝 0)}
    have hGood_meas : MeasurableSet Good :=
      measurableSet_tendsto (𝓝 0) fun m ↦ (hgm_meas m).dist hg_meas
    have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume,
        (fun q : ℝ × ℝ ↦ Tendsto (fun m ↦ dist (gm m q) (g q)) atTop (𝓝 0)) p := by
      rw [Measure.ae_prod_iff_ae_ae hGood_meas]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hslice := tendsto_ae_laxOleinikCanonicalSol_approxFlux hF1 hFconv hFsup hη_top hη_nn
        hη_supp hη_one hη_even hM hu₀_loc hu₀_bd ht
      filter_upwards [hslice] with x hx
      have heq_m : ∀ m, gm m (t, x) = um m t x := fun m ↦ by
        dsimp only [gm, um]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
          laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear (hFm_cd m)
            (hFm_sc m) (hFm_Top m) (hFm_Bot m) hM hu₀_loc hu₀_bd ht x]
      have heq_g : g (t, x) = deriv (U t) x := by
        dsimp only [g, U_ext]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), max_eq_left ht.le]
      change Tendsto (fun m ↦ dist (gm m (t, x)) (g (t, x))) atTop (𝓝 0)
      simp_rw [heq_m, heq_g]
      exact tendsto_iff_dist_tendsto_zero.mp hx
    rw [← hprod_eq] at h1
    filter_upwards [h1, ae_restrict_mem hD_open.measurableSet] with p hp1 hp2
    have hp1_pos : 0 < p.1 := hp2.1
    have heq_m : ∀ m, gm m p = um m p.1 p.2 := fun m ↦ by
      dsimp only [gm, um]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1_pos h),
        laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear (hFm_cd m)
          (hFm_sc m) (hFm_Top m) (hFm_Bot m) hM hu₀_loc hu₀_bd hp1_pos p.2]
    have heq_g : g p = u p.1 p.2 := by
      dsimp only [g, u, U_ext]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1_pos h),
        ite_eq_right_iff.mpr (fun h ↦ absurd hp1_pos (not_lt.mpr h)), max_eq_left hp1_pos.le]
    change Tendsto (fun m ↦ dist (gm m p) (g p)) atTop (𝓝 0) at hp1
    simp_rw [heq_m, heq_g] at hp1
    exact tendsto_iff_dist_tendsto_zero.mpr hp1
  let Kbox : Set (ℝ × ℝ) := tsupport φ
  have hKbox_comp : IsCompact Kbox := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (deriv_fst_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (p.1, z)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (p.1, z)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext (deriv_snd_eq_fderiv hφ1)
    rw [heq]; fun_prop
  obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hKbox_comp.exists_bound_of_continuousOn hdx_c.continuousOn
  let R_val : ℝ := max M |k|
  have hR_val_nn : 0 ≤ R_val := le_max_of_le_left hM
  obtain ⟨MF, hMF⟩ := (isCompact_Icc (a := -(R_val + 1)) (b :=
    R_val + 1)).exists_bound_of_continuousOn
    hF1.continuous.continuousOn
  let MF_unif : ℝ := max MF 0 + R_val ^ 2
  have hFm_unif_bd : ∀ m, ∀ v : ℝ, |v| ≤ R_val → |Fm m v| ≤ MF_unif := fun m v hv ↦ by
    have hη_int : Integrable η volume :=
      hη_top.continuous.integrable_of_hasCompactSupport
        (MeasureTheory.rescaledBump1D_one η ▸
          MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
    have hint_c : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * max MF 0)
        volume := (MeasureTheory.integrable_rescaledBump1D (hε_pos m) hη_int).mul_const _
    have hpt : ∀ y : ℝ,
        ‖MeasureTheory.rescaledBump1D η (ε m) y * F (v - y)‖ ≤
          MeasureTheory.rescaledBump1D η (ε m) y * max MF 0 := fun y ↦ by
      by_cases hy : ε m < |y|
      · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs (hε_pos m) hη_supp hy, zero_mul,
          norm_zero, zero_mul]
      · push Not at hy
        have hmem : v - y ∈ Icc (-(R_val + 1)) (R_val + 1) := by
          have ha := abs_le.mp hv
          have hb := abs_le.mp (hy.trans (hε_le1 m))
          exact ⟨by linarith, by linarith⟩
        have hFv : |F (v - y)| ≤ max MF 0 :=
          (Real.norm_eq_abs _ ▸ hMF (v - y) hmem).trans (le_max_left MF 0)
        rw [norm_mul, Real.norm_of_nonneg
          (MeasureTheory.rescaledBump1D_nonneg (hε_pos m).le hη_nn y),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hFv
          (MeasureTheory.rescaledBump1D_nonneg (hε_pos m).le hη_nn y)
    have hmoll_bd : |MeasureTheory.intervalMollify η (ε m) F v| ≤ max MF 0 := by
      rw [MeasureTheory.intervalMollify_apply]
      simp only [smul_eq_mul, ← Real.norm_eq_abs]
      calc ‖∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) y * F (v - y)‖
          ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) y * max MF 0 :=
            norm_integral_le_of_norm_le hint_c (Eventually.of_forall hpt)
        _ = max MF 0 := by
            rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D (hε_pos m), hη_one,
              one_mul]
    have hsq_bd : |ε m * v ^ 2| ≤ R_val ^ 2 := by
      rw [abs_mul, abs_of_pos (hε_pos m), abs_of_nonneg (sq_nonneg v)]
      have hv2 : v ^ 2 ≤ R_val ^ 2 := by
        rw [← sq_abs v]
        exact sq_le_sq' (by linarith [abs_nonneg v]) hv
      nlinarith [hε_pos m, hε_le1 m, sq_nonneg v]
    dsimp only [Fm]
    rw [approxFlux_apply]
    exact (abs_add_le _ _).trans (add_le_add hmoll_bd hsq_bd)
  let B : ℝ := (M + |k|) * max Mdt 0 + 2 * MF_unif * max Mdx 0
  have hB_nn : 0 ≤ B := by positivity
  let dom : ℝ × ℝ → ℝ := Kbox.indicator (fun _ ↦ B)
  have hdom_int : Integrable dom (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
    ((integrableOn_const (C := B) hKbox_comp.measure_lt_top.ne).integrable_indicator
      hKbox_comp.measurableSet).integrableOn
  have hFm_unif : TendstoUniformlyOn (fun ε p ↦ approxFlux F η ε p) F (𝓝[>] 0)
      (Icc (-R_val) R_val) :=
    tendstoUniformlyOn_approxFlux hF1.continuous hη_top.continuous hη_nn hη_supp hη_one R_val
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      (Eventually.of_forall hε_pos)
  have hFm_seq_unif : TendstoUniformlyOn (fun m p ↦ Fm m p) F atTop (Icc (-R_val) R_val) :=
    hFm_unif.seq_tendstoUniformlyOn ε hε_nhds
  suffices hlim : Tendsto (fun m : ℕ ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|um m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux (Fm m) k (um m p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2))
      atTop
      (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux F k (u p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2))) by
    exact ge_of_tendsto hlim
      (Eventually.of_forall fun m ↦ (hum_sol m).satisfiesKruzkovEntropy1DOn.entropy_ineq k hφ)
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  · intro m
    have hm_um := (hum_sol m).memLp_top.aestronglyMeasurable
    have hm_kf := (continuous_kruzkovFlux (hFm_cd m).continuous k).comp_aestronglyMeasurable hm_um
    exact (((hm_um.sub aestronglyMeasurable_const).norm.mul hdt_c.aestronglyMeasurable).add
      (hm_kf.mul hdx_c.aestronglyMeasurable))
  · intro m
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with p hp
    have hum_bd : |um m p.1 p.2| ≤ M :=
      abs_laxOleinikCanonicalSol_le (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd hp.1 p.2
    by_cases hpK : p ∈ Kbox
    · dsimp only [dom]
      rw [indicator_of_mem hpK]
      have h1 : ‖|um m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤
          (M + |k|) * max Mdt 0 := by
        rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
        exact mul_le_mul ((abs_sub _ _).trans (by linarith))
          ((hMdt p hpK).trans (le_max_left Mdt 0)) (norm_nonneg _) (by positivity)
      have hum_R : |um m p.1 p.2| ≤ R_val := hum_bd.trans (le_max_left M |k|)
      have hk_R : |k| ≤ R_val := le_max_right M |k|
      have hkf : |kruzkovFlux (Fm m) k (um m p.1 p.2)| = |Fm m (um m p.1 p.2) - Fm m k| := by
        rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
      have h2 : ‖kruzkovFlux (Fm m) k (um m p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2‖ ≤
          2 * MF_unif * max Mdx 0 := by
        rw [norm_mul, Real.norm_eq_abs, hkf]
        have hF1_bd := hFm_unif_bd m (um m p.1 p.2) hum_R
        have hF2_bd := hFm_unif_bd m k hk_R
        exact mul_le_mul ((abs_sub _ _).trans (by linarith))
          ((hMdx p hpK).trans (le_max_left Mdx 0)) (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · dsimp only [dom]
      rw [indicator_of_notMem hpK]
      have hfd0 := fderiv_eq_zero_of_notMem_tsupport hpK
      have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
        rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
      have hdx0 : deriv (fun z ↦ φ (p.1, z)) p.2 = 0 := by
        rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
      simp [hdt0, hdx0]
  · filter_upwards [hae_prod_lim, hu_ae_bd, ae_restrict_mem hD_open.measurableSet] with
      p hp_lim hu_bd hp_D
    rw [Real.norm_eq_abs] at hu_bd
    have h1 : Tendsto (fun m ↦ |um m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1) atTop
        (𝓝 (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1)) :=
      ((hp_lim.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
    have hF_um_lim : Tendsto (fun m ↦ Fm m (um m p.1 p.2)) atTop (𝓝 (F (u p.1 p.2))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hFm_seq_unif
        (δ / 2) (half_pos hδ))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hF1.continuous.continuousAt.tendsto.comp hp_lim)
        (δ / 2) (half_pos hδ)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      have hum_mem : um m p.1 p.2 ∈ Icc (-R_val) R_val :=
        abs_le.mp ((abs_laxOleinikCanonicalSol_le (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd
          hp_D.1 p.2).trans (le_max_left M |k|))
      have ha := hN₁ m ((le_max_left N₁ N₂).trans hm) (um m p.1 p.2) hum_mem
      have hb := hN₂ m ((le_max_right N₁ N₂).trans hm)
      dsimp only [Function.comp_def] at hb
      rw [Real.dist_eq] at ha hb ⊢
      exact (abs_sub_le (Fm m (um m p.1 p.2)) (F (um m p.1 p.2)) (F (u p.1 p.2))).trans_lt
        (by linarith [abs_sub_comm (F (um m p.1 p.2)) (Fm m (um m p.1 p.2))])
    have hF_k_lim : Tendsto (fun m ↦ Fm m k) atTop (𝓝 (F k)) :=
      hFm_seq_unif.tendsto_at (abs_le.mp (le_max_right M |k|))
    have hkf_lim : Tendsto (fun m ↦ kruzkovFlux (Fm m) k (um m p.1 p.2)) atTop
        (𝓝 (kruzkovFlux F k (u p.1 p.2))) := by
      have hcongr_m : (fun m ↦ kruzkovFlux (Fm m) k (um m p.1 p.2)) =
          fun m ↦ Real.sign (um m p.1 p.2 - k) * (Fm m (um m p.1 p.2) - Fm m k) :=
        funext fun m ↦ (real_sign_mul_sub_eq_kruzkovFlux _ _ _).symm
      rw [hcongr_m, ← real_sign_mul_sub_eq_kruzkovFlux]
      by_cases huk : u p.1 p.2 = k
      · rw [huk, sub_self, Real.sign_zero, zero_mul]
        have hsub0 : Tendsto (fun m ↦ Fm m (um m p.1 p.2) - Fm m k) atTop (𝓝 (F k - F k)) :=
          (huk ▸ hF_um_lim).sub hF_k_lim
        rw [sub_self] at hsub0
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using hsub0.norm)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.norm_eq_abs]
        have hsgn_bd : |Real.sign (um m p.1 p.2 - k)| ≤ 1 := by
          rcases lt_trichotomy (um m p.1 p.2 - k) 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt]; norm_num
          · rw [heq, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos hgt]; norm_num
        exact mul_le_of_le_one_left (abs_nonneg _) hsgn_bd
      · have hsgn_ev : ∀ᶠ m in atTop,
            Real.sign (um m p.1 p.2 - k) = Real.sign (u p.1 p.2 - k) := by
          rcases lt_or_gt_of_ne huk with hlt | hgt
          · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_lim (k - u p.1 p.2) (sub_pos.mpr hlt)
            refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
            have hdm := hN m hm
            rw [Real.dist_eq] at hdm
            have hm_lt : um m p.1 p.2 - k < 0 := by linarith [(abs_lt.mp hdm).2]
            rw [Real.sign_of_neg hm_lt, Real.sign_of_neg (sub_neg.mpr hlt)]
          · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_lim (u p.1 p.2 - k) (sub_pos.mpr hgt)
            refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
            have hdm := hN m hm
            rw [Real.dist_eq] at hdm
            have hm_gt : 0 < um m p.1 p.2 - k := by linarith [(abs_lt.mp hdm).1]
            rw [Real.sign_of_pos hm_gt, Real.sign_of_pos (sub_pos.mpr hgt)]
        refine Tendsto.congr' ?_ (tendsto_const_nhds.mul (hF_um_lim.sub hF_k_lim))
        filter_upwards [hsgn_ev] with m hm
        rw [hm]
    exact h1.add (hkf_lim.mul tendsto_const_nhds)

/-- **Corrias–Falcone–Natalini a.e. uniqueness and variational identification**:
for any $C^1$, convex, superlinear flux $F : \mathbb{R} \to \mathbb{R}$ and any initial datum
$u_0 \in L^\infty(\mathbb{R})$ with $|u_0(x)| \le M$ a.e. ($M \ge 0$), every global 1D Kružkov
entropy solution `w` of $\partial_t w + \partial_x(F(w)) = 0$ with initial datum `u₀` satisfies
`w t =ᵐ[volume] fun x ↦ if t ≤ 0 then u₀ x else deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x`
for every `t ≥ 0`. -/
theorem kruzkovEntropySolution1D_ae_eq_deriv_hopfLaxEvo {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {w : ℝ → ℝ → ℝ} (hw : IsKruzkovEntropySolution1D F u₀ w) {t : ℝ} (ht : 0 ≤ t) :
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
    let U : ℝ → ℝ → ℝ := hopfLaxEvo (fenchelConj1D F) U₀
    w t =ᵐ[volume] fun x ↦ if t ≤ 0 then u₀ x else deriv (U t) x := by
  intro U₀ U
  have hu := isKruzkovEntropySolution1D_deriv_hopfLaxEvo hF1 hFconv hFsup hM hu₀_loc hu₀_bd
  have hu₀_mem : MemLp u₀ ∞ volume :=
    memLp_top_of_bound hu₀_loc.aestronglyMeasurable M (by simpa [Real.norm_eq_abs] using hu₀_bd)
  exact kruzkov1D_uniqueness_ae hF1 hu₀_mem hu hw ht

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

private def flatSpotFlux (p : ℝ) : ℝ :=
  if p < -1 then (p + 1) ^ 2 / 2 else if p ≤ 1 then 0 else (p - 1) ^ 2 / 2

private def flatSpotFluxDeriv (p : ℝ) : ℝ :=
  if p < -1 then p + 1 else if p ≤ 1 then 0 else p - 1

private lemma flatSpotFluxDeriv_eq (p : ℝ) :
    flatSpotFluxDeriv p = min (p + 1) 0 + max (p - 1) 0 := by
  dsimp only [flatSpotFluxDeriv]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), add_zero]
  · push Not at h1
    rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]
  · push Not at h2
    rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_add]

private lemma hasDerivAt_flatSpotFlux (p : ℝ) :
    HasDerivAt flatSpotFlux (flatSpotFluxDeriv p) p := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  rcases lt_trichotomy p (-1) with hp_lt | rfl | hp_gt
  · refine ⟨min ((-1 - p) / 2) (2 * c), by positivity, fun q hq ↦ ?_⟩
    rw [Real.dist_eq] at hq
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have hq_m1 : q < -1 := by linarith [(abs_lt.mp hq).2, min_le_left ((-1 - p) / 2) (2 * c)]
    have hq_2c : |q - p| ≤ 2 * c := hq.le.trans (min_le_right ((-1 - p) / 2) (2 * c))
    have hfp : flatSpotFlux p = (p + 1) ^ 2 / 2 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h
    have hfq : flatSpotFlux q = (q + 1) ^ 2 / 2 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hq_m1 h
    have hdp : flatSpotFluxDeriv p = p + 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h
    have hsub : flatSpotFlux q - flatSpotFlux p - (q - p) * flatSpotFluxDeriv p =
        (q - p) ^ 2 / 2 := by
      rw [hfq, hfp, hdp]
      ring
    have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [hsub, abs_div, habs2, abs_sq, ← sq_abs, div_le_iff₀ two_pos]
    nlinarith [abs_nonneg (q - p)]
  · refine ⟨min 1 (2 * c), by positivity, fun q hq ↦ ?_⟩
    rw [Real.dist_eq] at hq
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have hq_le1 : q ≤ 1 := by linarith [(abs_lt.mp hq).2, min_le_left (1 : ℝ) (2 * c)]
    have hq_2c : |q - -1| ≤ 2 * c := hq.le.trans (min_le_right (1 : ℝ) (2 * c))
    have hfp : flatSpotFlux (-1) = 0 := by simp [flatSpotFlux]
    have hdp : flatSpotFluxDeriv (-1) = 0 := by simp [flatSpotFluxDeriv]
    by_cases hq_m1 : q < -1
    · have hfq : flatSpotFlux q = (q + 1) ^ 2 / 2 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hq_m1 h
      have hsub : flatSpotFlux q - flatSpotFlux (-1) - (q - -1) * flatSpotFluxDeriv (-1) =
          (q - -1) ^ 2 / 2 := by
        rw [hfq, hfp, hdp]
        ring
      have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [hsub, abs_div, habs2, abs_sq, ← sq_abs, div_le_iff₀ two_pos]
      nlinarith [abs_nonneg (q - -1)]
    · have hfq : flatSpotFlux q = 0 := by simp [flatSpotFlux, hq_m1, hq_le1]
      rw [hfq, hfp, hdp]
      simpa using mul_nonneg hc.le (abs_nonneg (q - -1))
  · rcases lt_trichotomy p 1 with hp_lt1 | rfl | hp_gt1
    · have hp1 : 0 < (p + 1) / 2 := by linarith
      have hp2 : 0 < (1 - p) / 2 := by linarith
      refine ⟨min ((p + 1) / 2) ((1 - p) / 2), lt_min hp1 hp2, fun q hq ↦ ?_⟩
      rw [Real.dist_eq] at hq
      simp only [Real.norm_eq_abs, smul_eq_mul]
      have hq_ge : ¬ q < -1 := not_lt.mpr (by
        linarith [(abs_lt.mp hq).1, min_le_left ((p + 1) / 2) ((1 - p) / 2)])
      have hq_le : q ≤ 1 := by
        linarith [(abs_lt.mp hq).2, min_le_right ((p + 1) / 2) ((1 - p) / 2)]
      have hfp : flatSpotFlux p = 0 := by simp [flatSpotFlux, not_lt.mpr hp_gt.le, hp_lt1.le]
      have hfq : flatSpotFlux q = 0 := by simp [flatSpotFlux, hq_ge, hq_le]
      have hdp : flatSpotFluxDeriv p = 0 := by
        simp [flatSpotFluxDeriv, not_lt.mpr hp_gt.le, hp_lt1.le]
      rw [hfq, hfp, hdp]
      simpa using mul_nonneg hc.le (abs_nonneg (q - p))
    · refine ⟨min 1 (2 * c), by positivity, fun q hq ↦ ?_⟩
      rw [Real.dist_eq] at hq
      simp only [Real.norm_eq_abs, smul_eq_mul]
      have hq_ge : ¬ q < -1 := not_lt.mpr (by
        linarith [(abs_lt.mp hq).1, min_le_left (1 : ℝ) (2 * c)])
      have hq_2c : |q - 1| ≤ 2 * c := hq.le.trans (min_le_right (1 : ℝ) (2 * c))
      have hfp : flatSpotFlux 1 = 0 := by simp [flatSpotFlux]
      have hdp : flatSpotFluxDeriv 1 = 0 := by simp [flatSpotFluxDeriv]
      by_cases hq_le1 : q ≤ 1
      · have hfq : flatSpotFlux q = 0 := by simp [flatSpotFlux, hq_ge, hq_le1]
        rw [hfq, hfp, hdp]
        simpa using mul_nonneg hc.le (abs_nonneg (q - 1))
      · have hfq : flatSpotFlux q = (q - 1) ^ 2 / 2 := by simp [flatSpotFlux, hq_ge, hq_le1]
        have hsub : flatSpotFlux q - flatSpotFlux 1 - (q - 1) * flatSpotFluxDeriv 1 =
            (q - 1) ^ 2 / 2 := by
          rw [hfq, hfp, hdp]
          ring
        have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
        rw [hsub, abs_div, habs2, abs_sq, ← sq_abs, div_le_iff₀ two_pos]
        nlinarith [abs_nonneg (q - 1)]
    · refine ⟨min ((p - 1) / 2) (2 * c), by positivity, fun q hq ↦ ?_⟩
      rw [Real.dist_eq] at hq
      simp only [Real.norm_eq_abs, smul_eq_mul]
      have hq_gt1 : 1 < q := by linarith [(abs_lt.mp hq).1, min_le_left ((p - 1) / 2) (2 * c)]
      have hq_2c : |q - p| ≤ 2 * c := hq.le.trans (min_le_right ((p - 1) / 2) (2 * c))
      have hp_ge : ¬ p < -1 := not_lt.mpr (by linarith)
      have hq_ge : ¬ q < -1 := not_lt.mpr (by linarith)
      have hfp : flatSpotFlux p = (p - 1) ^ 2 / 2 := by
        dsimp only [flatSpotFlux]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_gt1)]
      have hfq : flatSpotFlux q = (q - 1) ^ 2 / 2 := by
        dsimp only [flatSpotFlux]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq_gt1)]
      have hdp : flatSpotFluxDeriv p = p - 1 := by
        dsimp only [flatSpotFluxDeriv]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_gt1)]
      have hsub : flatSpotFlux q - flatSpotFlux p - (q - p) * flatSpotFluxDeriv p =
          (q - p) ^ 2 / 2 := by
        rw [hfq, hfp, hdp]
        ring
      have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [hsub, abs_div, habs2, abs_sq, ← sq_abs, div_le_iff₀ two_pos]
      nlinarith [abs_nonneg (q - p)]

/-- **Non-vacuity witness**: there exist a non-strictly-convex, non-$C^2$, $C^1$ convex superlinear
flux `F : ℝ → ℝ` with a nontrivial flat segment `[-1, 1]` and a discontinuous $L^\infty$ initial
datum `u₀` for which `isKruzkovEntropySolution1D_deriv_hopfLaxEvo` produces a global 1D Kružkov
entropy solution. -/
theorem corriasFalconeNatalini_flatSpot_witness :
    ∃ (F : ℝ → ℝ) (u₀ : ℝ → ℝ),
      ContDiff ℝ 1 F ∧ ConvexOn ℝ univ F ∧
      Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop ∧
      ¬ StrictConvexOn ℝ univ F ∧ ¬ DifferentiableAt ℝ (deriv F) 1 ∧
      IsKruzkovEntropySolution1D F u₀
        (fun t x ↦ if t ≤ 0 then u₀ x else
          deriv (hopfLaxEvo (fenchelConj1D F) (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t) x) := by
  let u₀ : ℝ → ℝ := fun x ↦ if x < 0 then 2 else 0
  have hF_deriv : deriv flatSpotFlux = flatSpotFluxDeriv :=
    funext fun p ↦ (hasDerivAt_flatSpotFlux p).deriv
  have hF_c1 : ContDiff ℝ 1 flatSpotFlux := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun p ↦ (hasDerivAt_flatSpotFlux p).differentiableAt, ?_⟩
    rw [hF_deriv]
    have heq : flatSpotFluxDeriv = fun p ↦ min (p + 1) 0 + max (p - 1) 0 :=
      funext flatSpotFluxDeriv_eq
    rw [heq]
    fun_prop
  have hF_conv : ConvexOn ℝ univ flatSpotFlux := by
    refine Monotone.convexOn_univ_of_deriv (fun p ↦ (hasDerivAt_flatSpotFlux p).differentiableAt) ?_
    rw [hF_deriv]
    intro a b hab
    rw [flatSpotFluxDeriv_eq, flatSpotFluxDeriv_eq]
    exact add_le_add (min_le_min (by linarith) le_rfl) (max_le_max (by linarith) le_rfl)
  have hF_sup : Tendsto (fun p ↦ flatSpotFlux p / |p|) (cocompact ℝ) atTop := by
    have hnorm : Tendsto (fun p : ℝ ↦ |p|) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop
    have hlin : Tendsto (fun p : ℝ ↦ |p| / 8) (cocompact ℝ) atTop :=
      hnorm.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' (cocompact ℝ) ?_ hlin
    filter_upwards [hnorm.eventually_ge_atTop 2] with p (hp : 2 ≤ |p|)
    have hp_pos : 0 < |p| := by linarith
    rw [le_div_iff₀ hp_pos]
    have hnum : |p| ^ 2 / 8 ≤ flatSpotFlux p := by
      rcases le_abs.mp hp with hp2 | hpm2
      · have hp_ge : 2 ≤ p := hp2
        have h1 : ¬ p < -1 := not_lt.mpr (by linarith)
        have h2 : ¬ p ≤ 1 := not_le.mpr (by linarith)
        rw [flatSpotFlux, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, abs_of_pos (by linarith)]
        nlinarith
      · have hp_le : p ≤ -2 := by linarith
        have h1 : p < -1 := by linarith
        rw [flatSpotFlux, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, abs_of_neg (by linarith)]
        nlinarith
    calc (|p| / 8) * |p| = |p| ^ 2 / 8 := by ring
      _ ≤ flatSpotFlux p := hnum
  have hF_not_sc : ¬ StrictConvexOn ℝ univ flatSpotFlux := by
    intro hsc
    have h := hsc.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have hm1 : flatSpotFlux (-1) = 0 := by simp [flatSpotFlux]
    have h0 : flatSpotFlux (1 / 2 * -1 + 1 / 2 * 1) = 0 := by
      have heq : (1 / 2 : ℝ) * -1 + 1 / 2 * 1 = 0 := by norm_num
      rw [heq]
      simp [flatSpotFlux]
    have h1 : flatSpotFlux 1 = 0 := by simp [flatSpotFlux]
    linarith
  have hF_not_c2 : ¬ DifferentiableAt ℝ (deriv flatSpotFlux) 1 := by
    intro hd
    rw [hF_deriv] at hd
    let seqL : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    let seqR : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 2)⁻¹
    have hlimL : Tendsto seqL atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seqL] using tendsto_const_nhds.sub h1
    have hlimR : Tendsto seqR atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seqR] using tendsto_const_nhds.add h1
    have hneL : ∀ n, seqL n ≠ 1 := fun n ↦ by
      dsimp only [seqL]
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    have hneR : ∀ n, seqR n ≠ 1 := fun n ↦ by
      dsimp only [seqR]
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    have hsL : Tendsto (fun n ↦ (flatSpotFluxDeriv (seqL n) - flatSpotFluxDeriv 1) / (seqL n - 1))
        atTop (𝓝 (deriv flatSpotFluxDeriv 1)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlimL
          (Eventually.of_forall hneL))
      simpa [Function.comp_def, slope_def_field] using h1
    have hsR : Tendsto (fun n ↦ (flatSpotFluxDeriv (seqR n) - flatSpotFluxDeriv 1) / (seqR n - 1))
        atTop (𝓝 (deriv flatSpotFluxDeriv 1)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlimR
          (Eventually.of_forall hneR))
      simpa [Function.comp_def, slope_def_field] using h1
    have hL0 : (fun n ↦ (flatSpotFluxDeriv (seqL n) - flatSpotFluxDeriv 1) / (seqL n - 1)) =
        fun _ ↦ 0 := funext fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hge_m1 : ¬ seqL n < -1 := not_lt.mpr (by dsimp only [seqL]; linarith)
      have hle_1 : seqL n ≤ 1 := by dsimp only [seqL]; linarith
      have h1_val : flatSpotFluxDeriv 1 = 0 := by simp [flatSpotFluxDeriv]
      have hseq_val : flatSpotFluxDeriv (seqL n) = 0 := by
        simp [flatSpotFluxDeriv, hge_m1, hle_1]
      rw [hseq_val, h1_val, sub_zero, zero_div]
    have hR1 : (fun n ↦ (flatSpotFluxDeriv (seqR n) - flatSpotFluxDeriv 1) / (seqR n - 1)) =
        fun _ ↦ 1 := funext fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hge_m1 : ¬ seqR n < -1 := not_lt.mpr (by dsimp only [seqR]; linarith)
      have hgt_1 : ¬ seqR n ≤ 1 := not_le.mpr (by dsimp only [seqR]; linarith)
      have h1_val : flatSpotFluxDeriv 1 = 0 := by simp [flatSpotFluxDeriv]
      have hseq_val : flatSpotFluxDeriv (seqR n) = ((n : ℝ) + 2)⁻¹ := by
        simp [flatSpotFluxDeriv, hge_m1, hgt_1, seqR]
      rw [hseq_val, h1_val, sub_zero]
      have hsub : seqR n - 1 = ((n : ℝ) + 2)⁻¹ := by dsimp only [seqR]; ring
      rw [hsub, div_self hpos.ne']
    rw [hL0] at hsL
    rw [hR1] at hsR
    have hd0 : deriv flatSpotFluxDeriv 1 = 0 := tendsto_nhds_unique hsL tendsto_const_nhds
    have hd1 : deriv flatSpotFluxDeriv 1 = 1 := tendsto_nhds_unique hsR tendsto_const_nhds
    linarith
  have hu₀_loc : LocallyIntegrable u₀ volume := by
    have hm : Measurable u₀ :=
      measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    intro x
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    refine Integrable.mono' (integrableOn_const (C := 2) isCompact_Icc.measure_lt_top.ne)
      hm.aestronglyMeasurable.restrict (Eventually.of_forall fun y ↦ ?_)
    dsimp only [u₀]
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ 2 := Eventually.of_forall fun x ↦ by
    dsimp only [u₀]
    split_ifs <;> norm_num
  exact ⟨flatSpotFlux, u₀, hF_c1, hF_conv, hF_sup, hF_not_sc, hF_not_c2,
    isKruzkovEntropySolution1D_deriv_hopfLaxEvo hF_c1 hF_conv hF_sup (by norm_num) hu₀_loc hu₀_bd⟩

/-- **Hypothesis-sharpness witness for convexity**: for the smooth, superlinear, non-convex
double-well flux `F(p) = p ^ 4 - 2 * p ^ 2`, Fenchel–Moreau biconjugation fails (`F** 0 ≠ F 0`).
-/
theorem not_fenchelBiconjugate_of_nonconvex_witness :
    let F : ℝ → ℝ := fun p ↦ p ^ 4 - 2 * p ^ 2
    ¬ ConvexOn ℝ univ F ∧ fenchelConj1D (fenchelConj1D F) 0 ≠ F 0 := by
  intro F
  have hF_not_conv : ¬ ConvexOn ℝ univ F := by
    intro hconv
    have h := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have hm1 : F (-1) = -1 := by dsimp only [F]; norm_num
    have h1 : F 1 = -1 := by dsimp only [F]; norm_num
    have h0 : F (1 / 2 * -1 + 1 / 2 * 1) = 0 := by dsimp only [F]; norm_num
    linarith
  have hF_c : Continuous F := by dsimp only [F]; fun_prop
  have hF_sup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop := by
    have hlin : Tendsto (fun p : ℝ ↦ |p|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono' (cocompact ℝ) ?_ hlin
    filter_upwards [hlin.eventually_ge_atTop 2] with p (hp : 2 ≤ |p|)
    have hp_pos : 0 < |p| := by linarith
    rw [le_div_iff₀ hp_pos]
    have hp2 : 4 ≤ p ^ 2 := by
      have h1 : (2 : ℝ) ^ 2 ≤ |p| ^ 2 := sq_le_sq' (by linarith) hp
      rw [sq_abs] at h1
      linarith
    have hsq : |p| ^ 2 = p ^ 2 := sq_abs p
    have hp4 : 4 * p ^ 2 ≤ p ^ 4 := by
      have h1 : p ^ 4 - 4 * p ^ 2 = p ^ 2 * (p ^ 2 - 4) := by ring
      have h2 : 0 ≤ p ^ 2 * (p ^ 2 - 4) := mul_nonneg (sq_nonneg p) (by linarith)
      linarith
    dsimp only [F]
    linarith
  have hF_star_ge : ∀ w : ℝ, |w| + 1 ≤ fenchelConj1D F w := by
    intro w
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]
      have h := mul_sub_le_fenchelConj1D hF_c hF_sup 1 w
      have h1 : F 1 = -1 := by dsimp only [F]; norm_num
      linarith
    · rw [abs_of_nonpos hw]
      have h := mul_sub_le_fenchelConj1D hF_c hF_sup (-1) w
      have hm1 : F (-1) = -1 := by dsimp only [F]; norm_num
      linarith
  have hF_star_c : Continuous (fenchelConj1D F) := continuous_fenchelConj1D hF_c hF_sup
  have hF_star_sup : Tendsto (fun w ↦ fenchelConj1D F w / |w|) (cocompact ℝ) atTop :=
    tendsto_fenchelConj1D_div_abs_atTop hF_c hF_sup
  obtain ⟨w₀, hw₀⟩ := exists_fenchelConj1D_eq hF_star_c hF_star_sup 0
  have hle_m1 : fenchelConj1D (fenchelConj1D F) 0 ≤ -1 := by
    rw [hw₀, mul_zero, zero_sub]
    linarith [hF_star_ge w₀, abs_nonneg w₀]
  have h0_eq : F 0 = 0 := by dsimp only [F]; norm_num
  exact ⟨hF_not_conv, by linarith⟩

/-- **Hypothesis-sharpness witness for superlinearity**: for the smooth, strictly convex,
sublinear flux `F(p) = √(1 + p ^ 2)`, the extended-real Fenchel conjugate takes the value `⊤`
at `w = 2`. -/
theorem fenchelConjugate_sublinear_eq_top_witness :
    let F : ℝ → ℝ := fun p ↦ √(1 + p ^ 2)
    ContDiff ℝ ∞ F ∧ StrictConvexOn ℝ univ F ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) 2 = ⊤ := by
  intro F
  have hpos : ∀ p : ℝ, (1 + p ^ 2 : ℝ) ≠ 0 := fun p ↦ by positivity
  have hF_cd : ContDiff ℝ ∞ F :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt hpos
  have hF_deriv : ∀ p : ℝ, HasDerivAt F (p / √(1 + p ^ 2)) p := fun p ↦ by
    have h1 : HasDerivAt (fun q : ℝ ↦ 1 + q ^ 2) (2 * p) p := by
      convert (hasDerivAt_pow 2 p).const_add 1 using 1
      ring
    convert h1.sqrt (hpos p) using 1
    field_simp
  have hF_sc : StrictConvexOn ℝ univ F := by
    have hsm : StrictMono (deriv F) := by
      intro a b hab
      rw [(hF_deriv a).deriv, (hF_deriv b).deriv]
      have ha_pos : 0 < √(1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hb_pos : 0 < √(1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_div_iff₀ ha_pos hb_pos]
      have hdiff : (b * √(1 + a ^ 2)) ^ 2 - (a * √(1 + b ^ 2)) ^ 2 = (b - a) * (b + a) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      by_cases hb : b ≤ 0
      · have ha_neg : a < 0 := by linarith
        have hba_pos : 0 < b - a := sub_pos.mpr hab
        have hba_neg : b + a < 0 := by linarith
        have hsq : (b * √(1 + a ^ 2)) ^ 2 < (a * √(1 + b ^ 2)) ^ 2 := by
          nlinarith
        have habs := sq_lt_sq.mp hsq
        have hL : |b * √(1 + a ^ 2)| = -(b * √(1 + a ^ 2)) :=
          abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb ha_pos.le)
        have hR : |a * √(1 + b ^ 2)| = -(a * √(1 + b ^ 2)) :=
          abs_of_neg (mul_neg_of_neg_of_pos ha_neg hb_pos)
        linarith
      · push Not at hb
        by_cases ha : a ≤ 0
        · have hL : a * √(1 + b ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hb_pos.le
          have hR : 0 < b * √(1 + a ^ 2) := mul_pos hb ha_pos
          linarith
        · push Not at ha
          have hba_pos : 0 < b - a := sub_pos.mpr hab
          have hba_sum : 0 < b + a := by linarith
          have hsq : (a * √(1 + b ^ 2)) ^ 2 < (b * √(1 + a ^ 2)) ^ 2 := by
            nlinarith
          have habs := sq_lt_sq.mp hsq
          have hL : |a * √(1 + b ^ 2)| = a * √(1 + b ^ 2) :=
            abs_of_pos (mul_pos ha hb_pos)
          have hR : |b * √(1 + a ^ 2)| = b * √(1 + a ^ 2) :=
            abs_of_pos (mul_pos hb ha_pos)
          linarith
    exact hsm.strictConvexOn_univ_of_deriv hF_cd.continuous
  refine ⟨hF_cd, hF_sc, eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)⟩
  induction r using EReal.rec with
  | bot =>
    exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
      (f := fun p ↦ (F p : EReal)) (EReal.coe_ne_top (F 0)) 2)
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt (r + 1)
    have hle : (((n : ℝ) - 1 : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) 2 := by
      have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) (n : ℝ) 2
      have hinner : @inner ℝ ℝ _ (n : ℝ) 2 = 2 * (n : ℝ) := by simp [mul_comm]
      have hsqrt : √(1 + (n : ℝ) ^ 2) ≤ (n : ℝ) + 1 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hreal : (n : ℝ) - 1 ≤ 2 * (n : ℝ) - F (n : ℝ) := by
        dsimp only [F]; linarith
      have hcoe : (((n : ℝ) - 1 : ℝ) : EReal) ≤
          ((2 : ℝ) : EReal) * (n : ℝ) - (F (n : ℝ) : EReal) := by
        simpa [EReal.coe_sub, EReal.coe_mul] using EReal.coe_le_coe_iff.mpr hreal
      exact hcoe.trans (by simpa [innerₗ_apply_apply, hinner] using h1)
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle
  | top => exact False.elim (lt_irrefl (⊤ : EReal) hr)

end CorriasFalconeNatalini

end TauCeti.PDE
