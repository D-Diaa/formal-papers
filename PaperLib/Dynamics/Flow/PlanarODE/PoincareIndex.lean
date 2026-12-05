module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Affine
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Concat
import TauCeti.Analysis.Contour.Winding.Number.Degree
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Green.FiniteSum
import TauCeti.Analysis.Green.Jordan

/-!
# Hopf Umlaufsatz, Nitecki's Factoring Obstruction, and the Poincaré–Hopf Index Theorem

Planar ODE index theory and periodic-orbit obstructions on `ℂ` and 2D invariant subspaces.

## Main results

- Uniqueness & invariance: `PaperLib.Dynamics.PlanarODE.ode_eq_of_hasDerivAt_contDiffOn`,
  `PaperLib.Dynamics.PlanarODE.periodicOrbit_minimalPeriod`,
  `PaperLib.Dynamics.PlanarODE.orbit_sub_mem_submodule`.
- Hopf Umlaufsatz: `PaperLib.Dynamics.PlanarODE.hopf_umlaufsatz_degree`,
  `PaperLib.Dynamics.PlanarODE.exists_continuous_angle_lift_deriv`,
  `PaperLib.Dynamics.PlanarODE.hopf_umlaufsatz_windingNumber`,
  `PaperLib.Dynamics.PlanarODE.hopf_umlaufsatz_windingNumber_of_contDiff`.
- Nitecki obstruction: `PaperLib.Dynamics.PlanarODE.no_periodicOrbit_of_factor_through_real`,
  `PaperLib.Dynamics.PlanarODE.no_periodicOrbit_of_factor_through_real_subspace2D`.
- Poincaré–Hopf & saddles: `PaperLib.Dynamics.PlanarODE.finite_zeros_mem_filledHull_sdiff`,
  `PaperLib.Dynamics.PlanarODE.poincare_index_sum_periodicOrbit`,
  `PaperLib.Dynamics.PlanarODE.no_periodicOrbit_of_all_equilibria_saddle_complex`,
  `PaperLib.Dynamics.PlanarODE.no_periodicOrbit_of_all_equilibria_saddle_slice2D`,
  `PaperLib.Dynamics.PlanarODE.no_periodicOrbit_of_all_equilibria_saddle_subspace2D`.
- Benchmarks: `PaperLib.Dynamics.PlanarODE.harmonicOscillator_windingNumber_deriv`,
  `PaperLib.Dynamics.PlanarODE.linearSaddle_complex_no_periodicOrbit`,
  `PaperLib.Dynamics.PlanarODE.linearSaddle_finTwo_no_periodicOrbit`.

## References

- L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  DOI: 10.1007/978-1-4613-0003-8.
- F. Dumortier, J. Llibre, J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Springer, 2006, DOI: 10.1007/978-3-540-32902-2.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Springer, 1988, DOI: 10.1007/978-1-4612-1037-5.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology
open scoped NNReal unitInterval

namespace PaperLib.Dynamics.PlanarODE

/-! ### 1. Autonomous `C¹` ODE uniqueness, minimal period, and subspace invariance -/

section ODEUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_lipschitzOnWith_closedBall_of_contDiffOn
    {W : Set E} (hW : IsOpen W) {V : E → E} (hV : ContDiffOn ℝ 1 V W) {x₀ : E} (hx₀ : x₀ ∈ W) :
    ∃ r > 0, ∃ K : ℝ≥0, closedBall x₀ r ⊆ W ∧ LipschitzOnWith K V (closedBall x₀ r) := by
  have hfc := ((hV.continuousOn_fderiv_of_isOpen hW le_rfl) x₀ hx₀).continuousAt (hW.mem_nhds hx₀)
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.continuousAt_iff.mp hfc 1 one_pos
  let r := min (r₁ / 2) (r₂ / 2)
  have hsub : closedBall x₀ r ⊆ W := fun x hx ↦ hr₁W (mem_ball.mpr
    ((mem_closedBall.mp hx).trans_lt (by linarith [min_le_left (r₁ / 2) (r₂ / 2)])))
  let K : ℝ≥0 := ⟨‖fderiv ℝ V x₀‖ + 1, by positivity⟩
  refine ⟨r, by positivity, K, hsub, (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ ((hV x (hsub hx)).contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt
      one_ne_zero) (fun x hx ↦ ?_)⟩
  have hxd := hr₂b ((mem_closedBall.mp hx).trans_lt (by linarith [min_le_right (r₁ / 2) (r₂ / 2)]))
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  calc ‖fderiv ℝ V x‖ = ‖(fderiv ℝ V x - fderiv ℝ V x₀) + fderiv ℝ V x₀‖ := by simp
    _ ≤ ‖fderiv ℝ V x - fderiv ℝ V x₀‖ + ‖fderiv ℝ V x₀‖ := norm_add_le _ _
    _ ≤ 1 + ‖fderiv ℝ V x₀‖ := by rw [← dist_eq_norm]; linarith
    _ = K := add_comm _ _

private lemma ode_eq_forward_of_hasDerivAt_contDiffOn
    {W : Set E} (hW : IsOpen W) {V : E → E} (hV : ContDiffOn ℝ 1 V W)
    {f g : ℝ → E} (hfW : ∀ t, f t ∈ W) (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) {t₀ : ℝ} (heq : f t₀ = g t₀) : ∀ t ≥ t₀, f t = g t := by
  intro b hb; by_contra hne
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  let S : Set ℝ := {t ∈ Icc t₀ b | f t = g t}
  have hSbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩; let t₁ := sSup S
  have ht₁S : t₁ ∈ S := (isClosed_Icc.inter (isClosed_eq hfc hgc)).csSup_mem
    ⟨t₀, ⟨le_rfl, hb⟩, heq⟩ hSbdd
  obtain ⟨r, hr, K, _, hVlip⟩ := exists_lipschitzOnWith_closedBall_of_contDiffOn hW hV (hfW t₁)
  have hft : ∀ᶠ t in 𝓝 t₁, f t ∈ closedBall (f t₁) r := hfc.continuousAt (closedBall_mem_nhds _ hr)
  have hgt : ∀ᶠ t in 𝓝 t₁, g t ∈ closedBall (f t₁) r := by
    rw [ht₁S.2]; exact hgc.continuousAt (closedBall_mem_nhds _ hr)
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp (hft.and hgt)
  let t₂ := min b (t₁ + ε / 2); have ht₁₂ : t₁ < t₂ := lt_min
    (ht₁S.1.2.lt_of_ne fun htb ↦ hne (htb ▸ ht₁S.2)) (by linarith)
  have hdist_le : ∀ t ∈ Icc t₁ t₂, dist (f t) (g t) ≤ 0 * Real.exp (K * (t - t₁)) :=
    dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ V) (s := fun _ ↦ closedBall (f t₁) r)
      (fun _ _ ↦ hVlip) hfc.continuousOn (fun t _ ↦ (hf t).hasDerivWithinAt) (fun t ht ↦
        (hεball (Real.dist_eq t t₁ ▸ abs_lt.mpr ⟨by linarith [ht.1],
          by linarith [ht.2, min_le_right b (t₁ + ε / 2)]⟩)).1)
      hgc.continuousOn (fun t _ ↦ (hg t).hasDerivWithinAt) (fun t ht ↦
        (hεball (Real.dist_eq t t₁ ▸ abs_lt.mpr ⟨by linarith [ht.1],
          by linarith [ht.2, min_le_right b (t₁ + ε / 2)]⟩)).2) (by simp [ht₁S.2])
  have h0 := hdist_le t₂ (right_mem_Icc.mpr ht₁₂.le); rw [zero_mul] at h0
  exact ht₁₂.not_ge (le_csSup hSbdd ⟨⟨ht₁S.1.1.trans ht₁₂.le, min_le_left _ _⟩, dist_le_zero.mp h0⟩)

/-- **Global uniqueness for autonomous `C¹` ODE solutions on an open set.** -/
theorem ode_eq_of_hasDerivAt_contDiffOn
    {W : Set E} (hW : IsOpen W) {V : E → E} (hV : ContDiffOn ℝ 1 V W)
    {f g : ℝ → E} (hfW : ∀ t, f t ∈ W) (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) {t₀ : ℝ} (heq : f t₀ = g t₀) : ∀ t, f t = g t := fun t ↦ by
  rcases le_total t₀ t with ht | ht
  · exact ode_eq_forward_of_hasDerivAt_contDiffOn hW hV hfW hf hg heq t ht
  · have hb := ode_eq_forward_of_hasDerivAt_contDiffOn hW hV.neg (fun s ↦ hfW (-s))
      (fun s ↦ by simpa [Function.comp_def] using (hf (-s)).scomp s (hasDerivAt_neg s))
      (fun s ↦ by simpa [Function.comp_def] using (hg (-s)).scomp s (hasDerivAt_neg s))
      (t₀ := -t₀) (by simpa using heq) (-t) (neg_le_neg ht)
    simpa using hb

/-- **Minimal positive period and nonvanishing speed for nonconstant periodic `C¹` ODE orbits.** -/
theorem periodicOrbit_minimalPeriod
    {W : Set E} (hW : IsOpen W) {V : E → E} (hV : ContDiffOn ℝ 1 V W)
    {γ : ℝ → E} (hγW : ∀ t, γ t ∈ W) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    ∃ τ > 0, Function.Periodic γ τ ∧ InjOn γ (Ico 0 τ) ∧ ∀ t, V (γ t) ≠ 0 := by
  have hne : ∀ t, V (γ t) ≠ 0 := fun t₀ hzero ↦ by
    have hc : ∀ t, γ t = γ t₀ := ode_eq_of_hasDerivAt_contDiffOn hW hV hγW hsol
      (fun t ↦ by simpa [hzero] using hasDerivAt_const t (γ t₀)) rfl
    obtain ⟨t₁, t₂, h12⟩ := hnonconst; exact h12 ((hc t₁).trans (hc t₂).symm)
  have hshift : ∀ t₁ t₂, γ t₁ = γ t₂ → Function.Periodic γ (t₂ - t₁) := fun t₁ t₂ h12 t ↦ by
    have hsol1 : ∀ s, HasDerivAt (fun u ↦ γ (u + (t₂ - t₁))) (V (γ (s + (t₂ - t₁)))) s :=
      fun s ↦ by simpa [Function.comp_def] using
        (hsol (s + (t₂ - t₁))).scomp s ((hasDerivAt_id s).add_const (t₂ - t₁))
    exact ode_eq_of_hasDerivAt_contDiffOn hW hV (fun s ↦ hγW _) hsol1 hsol (t₀ := t₁)
      (by rw [show t₁ + (t₂ - t₁) = t₂ by ring, h12]) t
  let P : Set ℝ := {p : ℝ | 0 < p ∧ γ p = γ 0}; have hPT : T ∈ P := ⟨hT, by simpa using hper 0⟩
  have hP_pos : ∃ δ > 0, ∀ p ∈ P, δ ≤ p := by
    by_contra hno; push Not at hno
    have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    choose p hpP hplt using fun n : ℕ ↦ hno (((n : ℝ) + 1)⁻¹) (by positivity)
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hsol 0)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
          (fun n ↦ (hpP n).1.le) (fun n ↦ (hplt n).le))
        (Eventually.of_forall fun n ↦ (hpP n).1.ne'))
    rw [show slope γ 0 ∘ p = fun _ ↦ 0 by ext n; simp [slope_def_module, (hpP n).2]] at hslope
    exact hne 0 (tendsto_nhds_unique hslope tendsto_const_nhds)
  obtain ⟨δ, hδ, hP_bdd⟩ := hP_pos; let τ := sInf P
  have hτ_mem : γ τ = γ 0 := (isClosed_eq (continuous_iff_continuousAt.mpr fun t ↦
    (hsol t).continuousAt) continuous_const).closure_subset (closure_mono
      (fun y (hy : y ∈ P) ↦ hy.2) (csInf_mem_closure ⟨T, hPT⟩ ⟨δ, fun y hy ↦ hP_bdd y hy⟩))
  refine ⟨τ, hδ.trans_le (le_csInf ⟨T, hPT⟩ hP_bdd),
    by simpa using hshift 0 τ hτ_mem.symm, fun s hs t ht hst ↦ ?_, hne⟩
  wlog hle : s ≤ t generalizing s t
  · exact (this t ht s hs hst.symm (le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  · exfalso; have := csInf_le ⟨δ, fun y hy ↦ hP_bdd y hy⟩
      ⟨sub_pos.mpr hlt, by simpa using hshift s t hst 0⟩; linarith [hs.1, ht.2]

/-- If `γ' t ∈ S` everywhere for a finite-dimensional subspace `S`, then `γ t - γ 0 ∈ S`. -/
theorem orbit_sub_mem_submodule {S : Submodule ℝ E} [Module.Finite ℝ S] {γ γ' : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγS : ∀ t, γ' t ∈ S) (t : ℝ) : γ t - γ 0 ∈ S := by
  by_contra hnot
  obtain ⟨φ, u, hφS, hφpt⟩ :=
    geometric_hahn_banach_closed_point S.convex S.isClosed_of_finiteDimensional hnot
  have hφ0 : ∀ v ∈ S, φ v = 0 := fun v hv ↦ by_contra fun hv0 ↦ by
    have hlt := hφS _ (S.smul_mem ((u + 1) / φ v) hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0] at hlt; linarith
  have hu_pos : 0 < u := by simpa [hφ0 0 S.zero_mem] using hφS 0 S.zero_mem
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (φ.hasFDerivAt.comp_hasDerivAt s (hγ s)).differentiableAt)
    (fun s ↦ by rw [(φ.hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv, hφ0 _ (hγS s)]) t 0
  change φ (γ t) = φ (γ 0) at hconst
  linarith [show φ (γ t - γ 0) = 0 by rw [map_sub, hconst, sub_self]]

private theorem fderiv_mem_submodule_of_mapsTo {W : Set E} (hW : IsOpen W) {S : Submodule ℝ E}
    [Module.Finite ℝ S] {V : E → E} (hV : ∀ x ∈ W, V x ∈ S) {p : E} (hp : p ∈ W)
    (hVp : DifferentiableAt ℝ V p) (v : E) : fderiv ℝ V p v ∈ S := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ V (p + t • v)) (fderiv ℝ V p v) 0 := by
    have hVp0 : HasFDerivAt V (fderiv ℝ V p) (p + (0 : ℝ) • v) := by simpa using hVp.hasFDerivAt
    simpa [Function.comp_def] using
      hVp0.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  refine S.isClosed_of_finiteDimensional.mem_of_tendsto (by simpa [Function.comp_def,
    slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv) ?_
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), p + t • v ∈ W :=
    (show ContinuousAt (fun t : ℝ ↦ p + t • v) 0 by fun_prop) (by simpa using hW.mem_nhds hp)
  filter_upwards [nhdsWithin_le_nhds hmem] with t ht
  exact S.smul_mem t⁻¹ (S.sub_mem (hV _ ht) (hV p hp))
end ODEUniqueness

/-! ### 2. Hopf Umlaufsatz (Turning Tangents Theorem) -/

section HopfUmlaufsatz
private lemma sub_eq_smul_integral_deriv {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    γ t - γ s = (t - s) • ∫ u in (0 : ℝ)..1, deriv γ ((1 - u) * s + u * t) := by
  let g : ℝ → ℂ := fun u ↦ γ ((1 - u) * s + u * t)
  have _hcont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hdiff : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt g ((t - s) • deriv γ ((1 - u) * s + u * t)) u :=
    fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * s) (-s) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const s
      have h2 : HasDerivAt (fun x : ℝ ↦ x * t) t u := by simpa using (hasDerivAt_id u).mul_const t
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) * s + x * t) (t - s) u := by
        convert h1.add h2 using 1; ring
      simpa [g, Function.comp_def] using
        (((hγ.differentiable one_ne_zero) _).hasDerivAt).scomp u hlin
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
  rw [show g 1 = γ t by simp [g], show g 0 = γ s by simp [g],
    intervalIntegral.integral_smul] at hftc; exact hftc.symm

private lemma continuous_range_subset_Icc_of_notMem_Ioo {φ : I → ℝ} (hφ : Continuous φ)
    {t₀ : I} {a b δ : ℝ} (hδ : 0 < δ) (h0 : φ t₀ ∈ Icc a b)
    (hlo : ∀ t, φ t ∉ Ioo (a - δ) a) (hhi : ∀ t, φ t ∉ Ioo b (b + δ)) : ∀ t, φ t ∈ Icc a b := by
  have hord : OrdConnected (range φ) :=
    image_univ (f := φ) ▸ (isPreconnected_univ.image φ hφ.continuousOn).ordConnected
  intro t; refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hlt ↦ ?_⟩
  · rw [not_le] at hlt; rcases le_or_gt (φ t) (a - δ) with _ | hgt
    · have him : a - δ / 2 ∈ Icc (φ t) (φ t₀) := ⟨by linarith, by linarith [h0.1]⟩
      obtain ⟨s, hs⟩ := hord.out (mem_range_self t) (mem_range_self t₀) him
      exact hlo s ⟨by linarith, by linarith⟩
    · exact hlo t ⟨hgt, hlt⟩
  · rw [not_le] at hlt; rcases le_or_gt (b + δ) (φ t) with _ | hgt
    · have him : b + δ / 2 ∈ Icc (φ t₀) (φ t) := ⟨by linarith [h0.2], by linarith⟩
      obtain ⟨s, hs⟩ := hord.out (mem_range_self t₀) (mem_range_self t) him
      exact hhi s ⟨by linarith, by linarith⟩
    · exact hhi t ⟨hlt, hgt⟩

private lemma sin_neg_of_mem_Ioo_pi_two_pi {θ : ℝ} (hθ : θ ∈ Ioo Real.pi (2 * Real.pi)) :
    Real.sin θ < 0 := by
  rw [show Real.sin θ = -Real.sin (θ - Real.pi) by rw [Real.sin_sub_pi, neg_neg], neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])

private lemma sin_pos_of_mem_Ioo_two_pi_three_pi {θ : ℝ}
    (hθ : θ ∈ Ioo (2 * Real.pi) (3 * Real.pi)) : 0 < Real.sin θ := by
  rw [show Real.sin θ = Real.sin (θ - 2 * Real.pi) by
    rw [← Real.sin_add_two_pi (θ - 2 * Real.pi)]; ring_nf]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {τ : ℝ} (hper : Function.Periodic γ τ) : Function.Periodic (deriv γ) τ := fun t ↦ by
  have h1 := deriv_comp_add_const γ τ t
  rw [show (fun s ↦ γ (s + τ)) = γ from funext hper] at h1; exact h1.symm

private def circleUnit (z : ℂ) (hz : z ≠ 0) : Circle := ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)])⟩

private lemma coe_circleUnit (z : ℂ) (hz : z ≠ 0) : (circleUnit z hz : ℂ) = z / ‖z‖ := rfl

private def circleUnitLoop {f : ℝ → ℂ} (hf : Continuous f) (hne : ∀ t, f t ≠ 0)
    (τ : ℝ) (hper : f τ = f 0) : Path (circleUnit (f 0) (hne 0)) (circleUnit (f 0) (hne 0)) where
  toFun t := circleUnit (f (t * τ)) (hne _)
  continuous_toFun := ((hf.comp (by fun_prop)).div (Complex.continuous_ofReal.comp
    (hf.comp (by fun_prop)).norm) (fun t ↦ Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (hne _)))).subtype_mk _
  source' := Circle.ext (by simp [coe_circleUnit])
  target' := Circle.ext (by simp [coe_circleUnit, hper])

private lemma coe_circleUnitLoop {f : ℝ → ℂ} (hf : Continuous f) (hne : ∀ t, f t ≠ 0)
    (τ : ℝ) (hper : f τ = f 0) (t : I) :
    (circleUnitLoop hf hne τ hper t : ℂ) = f (t * τ) / ‖f (t * τ)‖ := rfl

private def secantVec (γ : ℝ → ℂ) (τ : ℝ) (q : ℝ × ℝ) : ℂ := if q.1 < q.2 then
  if q.1 = 0 ∧ q.2 = τ then -(deriv γ 0 / ‖deriv γ 0‖) else (γ q.2 - γ q.1) / ‖γ q.2 - γ q.1‖
  else deriv γ q.2 / ‖deriv γ q.2‖

private lemma secantVec_norm_and_continuousOn
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0) :
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ q.2 → q.2 ≤ τ → ‖secantVec γ τ q‖ = 1) ∧
      ContinuousOn (secantVec γ τ) {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ τ} := by
  let Isec : ℝ × ℝ → ℂ := fun q ↦ ∫ u in (0 : ℝ)..1, deriv γ ((1 - u) * q.1 + u * q.2)
  let Jsec : ℝ × ℝ → ℂ := fun q ↦ -Isec (q.2 - τ, q.1)
  have _hcontγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hI_cont : Continuous Isec :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hJ_cont : Continuous Jsec := hI_cont.neg.comp (by fun_prop)
  have hI_diag (t : ℝ) : Isec (t, t) = deriv γ t := by
    simp only [Isec, show (fun u : ℝ ↦ deriv γ ((1 - u) * t + u * t)) = fun _ ↦ deriv γ t by
      ext u; ring_nf, intervalIntegral.integral_const, sub_zero, one_smul]
  have hγτ0 : γ τ = γ 0 := by simpa using hper 0
  have hI_off {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ τ) (hnt : ¬(s = 0 ∧ t = τ)) :
      γ t - γ s ≠ 0 ∧ Isec (s, t) ≠ 0 ∧ (t - s) • Isec (s, t) = γ t - γ s := by
    have hγne : γ t - γ s ≠ 0 := sub_ne_zero.mpr (by
      rcases eq_or_lt_of_le ht with rfl | ht_lt
      · have hs0 : 0 < s := hs.lt_of_ne fun h ↦ hnt ⟨h.symm, rfl⟩
        rw [hγτ0]; exact fun heq ↦ hs0.ne' (hinj ⟨hs, hst⟩ ⟨le_rfl, hτ⟩ heq.symm)
      · exact fun heq ↦ hst.ne' (hinj ⟨hs.trans hst.le, ht_lt⟩ ⟨hs, hst.trans ht_lt⟩ heq))
    have hsub : γ t - γ s = (t - s) • Isec (s, t) := sub_eq_smul_integral_deriv hγ s t
    exact ⟨hγne, fun h0 ↦ by rw [h0, smul_zero] at hsub; exact hγne hsub, hsub.symm⟩
  have hJ_prop {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ τ) :
      Jsec (s, t) ≠ 0 ∧ (τ + s - t) • Jsec (s, t) = γ t - γ s := by
    have hsub : (τ + s - t) • Jsec (s, t) = γ t - γ s := by
      have hs' := sub_eq_smul_integral_deriv hγ (t - τ) s
      rw [show γ (t - τ) = γ t by simpa using (hper (t - τ)).symm] at hs'
      calc (τ + s - t) • Jsec (s, t) = (s - (t - τ)) • (-Isec (t - τ, s)) := by
            dsimp only [Jsec]; congr 1; ring
        _ = -((s - (t - τ)) • Isec (t - τ, s)) := smul_neg _ _
        _ = γ t - γ s := by rw [← hs', neg_sub]
    refine ⟨?_, hsub⟩
    by_cases h0τ : s = 0 ∧ t = τ
    · simpa [Jsec, h0τ.1, h0τ.2, hI_diag 0] using hne 0
    · intro h0; rw [h0, smul_zero] at hsub; exact (hI_off hs hst ht h0τ).1 hsub.symm
  have hnorm_div (z : ℂ) (hz : z ≠ 0) : ‖z / ‖z‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨fun q hq1 _ hq2 ↦ ?_, fun q hq ↦ ?_⟩
  · dsimp only [secantVec]; split_ifs with hlt h0τ
    · rw [norm_neg]; exact hnorm_div _ (hne 0)
    · exact hnorm_div _ (hI_off hq1 hlt hq2 h0τ).1
    · exact hnorm_div _ (hne q.2)
  · have hEqI {q : ℝ × ℝ} (hq : 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ τ) (hnt : q ≠ (0, τ)) :
        secantVec γ τ q = Isec q / ‖Isec q‖ ∧ Isec q ≠ 0 := by
      rcases hq.2.1.eq_or_lt with heq | hlt
      · have hq' : q = (q.2, q.2) := Prod.ext heq rfl
        rw [hq']; exact ⟨by simp [secantVec, hI_diag], by simpa [hI_diag] using hne q.2⟩
      · have hnt' : ¬(q.1 = 0 ∧ q.2 = τ) := fun h ↦ hnt (Prod.ext h.1 h.2)
        obtain ⟨_, hIne, hsub⟩ := hI_off hq.1 hlt hq.2.2 hnt'
        have hpos : 0 < q.2 - q.1 := sub_pos.mpr hlt; refine ⟨?_, hIne⟩
        simp only [secantVec, hlt, ↓reduceIte, hnt', ← hsub, Complex.real_smul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_mul]
        have hc : ((q.2 - q.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hn : (‖Isec q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hIne)
        field_simp [hc, hn]
    have hEqJ {q : ℝ × ℝ} (hq : 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ τ) (hlt : q.1 < q.2) :
        secantVec γ τ q = Jsec q / ‖Jsec q‖ ∧ Jsec q ≠ 0 := by
      obtain ⟨hJne, hsub⟩ := hJ_prop hq.1 hlt hq.2.2; refine ⟨?_, hJne⟩
      by_cases h0τ : q.1 = 0 ∧ q.2 = τ
      · have hq' : q = (0, τ) := Prod.ext h0τ.1 h0τ.2
        rw [hq']; simp only [secantVec, hτ, ↓reduceIte, true_and, Jsec, sub_self, hI_diag 0,
          norm_neg]; ring
      · have hpos : 0 < τ + q.1 - q.2 := (show (0 : ℝ) ≤ τ + q.1 - q.2 by
          linarith [hq.1, hq.2.2]).lt_of_ne fun h ↦ h0τ ⟨by linarith [hq.1, hq.2.2], by
            linarith [hq.1, hq.2.2]⟩
        simp only [secantVec, hlt, ↓reduceIte, h0τ, ← hsub, Complex.real_smul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_mul]
        have hc : ((τ + q.1 - q.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hn : (‖Jsec q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hJne)
        field_simp [hc, hn]
    by_cases h0τ : q = (0, τ)
    · refine (hJ_cont.continuousAt.div (Complex.continuous_ofReal.comp hJ_cont.norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hEqJ hq (by
          simp [h0τ, hτ])).2))).continuousWithinAt.congr_of_eventuallyEq ?_
        (hEqJ hq (by simp [h0τ, hτ])).1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_fst
        continuous_snd).mem_nhds (by simp [h0τ, hτ]))] with r hrΔ hrlt; exact (hEqJ hrΔ hrlt).1
    · refine (hI_cont.continuousAt.div (Complex.continuous_ofReal.comp hI_cont.norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (hEqI hq h0τ).2))).continuousWithinAt.congr_of_eventuallyEq ?_ (hEqI hq h0τ).1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds h0τ)] with r hrΔ hrne; exact (hEqI hrΔ hrne).1

private lemma int_eq_zero_of_add_mul_two_pi_mem {a b x : ℝ} {m : ℤ}
    (hm : x = b + m * (2 * Real.pi)) (ha : a ≤ x) (hb : x ≤ a + Real.pi)
    (hba : a ≤ b) (hba' : b ≤ a + Real.pi) : m = 0 := by
  have hm_le : m ≤ 0 := by
    by_contra hlt; rw [not_le] at hlt; have : (1 : ℝ) ≤ m := by exact_mod_cast hlt
    nlinarith [hm, ha, hb, hba, hba', Real.pi_pos]
  have hm_ge : -1 < m := by
    by_contra hlt; rw [not_lt] at hlt; have : (m : ℝ) ≤ -1 := by exact_mod_cast hlt
    nlinarith [hm, ha, hb, hba, hba', Real.pi_pos]
  omega

/-- Core positive-orientation Hopf Umlaufsatz: when `γ 0` minimizes `(γ t).im`,
`(deriv γ 0).im = 0`, and `0 < (deriv γ 0).re`, the unit tangent loop has degree `1`. -/
private theorem hopf_umlaufsatz_degree_pos
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0)
    (hmin : ∀ t, (γ 0).im ≤ (γ t).im) (him0 : (deriv γ 0).im = 0) (hre0 : 0 < (deriv γ 0).re)
    {u : Circle} (p : Path u u)
    (hp : ∀ t : I, (p t : ℂ) = deriv γ (t * τ) / ‖deriv γ (t * τ)‖) : Circle.degree p = 1 := by
  obtain ⟨hSnorm, hScont⟩ := secantVec_norm_and_continuousOn hτ hγ hper hinj hne
  let mapΔ : I × I → ℝ × ℝ := fun vu ↦ ((vu.1 : ℝ) * ((vu.2 : ℝ) * τ), (vu.2 : ℝ) * τ)
  have hmapΔ : ∀ vu : I × I, mapΔ vu ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ τ} :=
    fun ⟨v, u⟩ ↦ ⟨mul_nonneg v.2.1 (mul_nonneg u.2.1 hτ.le),
      mul_le_of_le_one_left (mul_nonneg u.2.1 hτ.le) v.2.2, mul_le_of_le_one_left hτ.le u.2.2⟩
  let H : C(I × I, Circle) :=
    { toFun := fun vu ↦ ⟨secantVec γ τ (mapΔ vu),
        mem_sphere_zero_iff_norm.mpr (hSnorm _ (hmapΔ vu).1 (hmapΔ vu).2.1 (hmapΔ vu).2.2)⟩
      continuous_toFun := (hScont.comp_continuous (by fun_prop) hmapΔ).subtype_mk _ }
  have hH (v u : I) : (H (v, u) : ℂ) = secantVec γ τ (mapΔ (v, u)) := rfl
  have hderiv0_unit : deriv γ 0 / ‖deriv γ 0‖ = 1 := by
    rw [show deriv γ 0 = ((deriv γ 0).re : ℂ) from Complex.ext rfl (by simp [him0]),
      Complex.norm_real, Real.norm_of_nonneg hre0.le,
      div_self (Complex.ofReal_ne_zero.mpr hre0.ne')]
  let H₀ : C(I, Circle) := H.comp ⟨fun u ↦ (0, u), by fun_prop⟩
  obtain ⟨f, hf_lifts, hf0⟩ := Circle.isCoveringMap_exp.exists_path_lifts H₀ 0 (by
    simpa [H₀, Circle.exp_zero] using Circle.ext (by simp [hH, mapΔ, secantVec, hderiv0_unit]))
  let Θ : C(I × I, ℝ) := Circle.isCoveringMap_exp.liftHomotopy H f
    (fun u ↦ by simpa [H₀] using (congr_fun hf_lifts u).symm)
  have hΘ_exp (v u : I) : Circle.exp (Θ (v, u)) = H (v, u) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f _) (v, u)
  have hΘ_u0 (v : I) : Θ (v, 0) = 0 := by
    rw [Circle.isCoveringMap_exp.const_of_comp (g := fun v : I ↦ Θ (v, 0)) (by fun_prop)
      (fun _ _ ↦ by rw [hΘ_exp, hΘ_exp]; exact Circle.ext (by simp [hH, mapΔ])) v 0,
      Circle.isCoveringMap_exp.liftHomotopy_zero H f _ 0, hf0]
  have hsin_eq (v u : I) : Real.sin (Θ (v, u)) = (H (v, u) : ℂ).im := by
    rw [← hΘ_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hΘ_0u_range (u : I) : Θ (0, u) ∈ Icc 0 Real.pi := by
    have him_nonneg (x : I) : 0 ≤ (H (0, x) : ℂ).im := by
      rw [hH]; dsimp only [mapΔ, secantVec]; simp only [Set.Icc.coe_zero, zero_mul]
      split_ifs with hlt h0τ
      · simp [him0]
      · rw [Complex.div_ofReal_im]; exact div_nonneg (sub_nonneg.mpr (hmin _)) (norm_nonneg _)
      · simp [le_antisymm (not_lt.mp hlt) (mul_nonneg x.2.1 hτ.le), him0]
    exact continuous_range_subset_Icc_of_notMem_Ioo (φ := fun u ↦ Θ (0, u)) (by fun_prop)
      (t₀ := 0) (a := 0) (b := Real.pi) Real.pi_pos (by simp [hΘ_u0 0, Real.pi_pos.le])
      (fun x hx ↦ by
        have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := Θ (0, x))
          (by linarith [hx.2]) (by linarith [hx.1]); linarith [hs, hsin_eq 0 x, him_nonneg x])
      (fun x hx ↦ by
        have hs := sin_neg_of_mem_Ioo_pi_two_pi (by simpa [two_mul] using hx)
        linarith [hs, hsin_eq 0 x, him_nonneg x]) u
  have hΘ_01 : Θ (0, 1) = Real.pi := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (Θ (0, 1)) = Circle.exp Real.pi by
      rw [hΘ_exp]; exact Circle.ext (by simp [hH, mapΔ, secantVec, hτ, hderiv0_unit,
        Complex.exp_pi_mul_I]))
    simpa [int_eq_zero_of_add_mul_two_pi_mem hm (hΘ_0u_range 1).1
      (by linarith [(hΘ_0u_range 1).2]) Real.pi_pos.le (by linarith)] using hm
  have hΘ_v1_range (v : I) : Θ (v, 1) ∈ Icc Real.pi (2 * Real.pi) := by
    have him_nonpos (x : I) : (H (x, 1) : ℂ).im ≤ 0 := by
      rw [hH]; dsimp only [mapΔ, secantVec]; simp only [Set.Icc.coe_one, one_mul]
      split_ifs with hlt h0τ
      · simp [him0]
      · rw [Complex.div_ofReal_im]; refine div_nonpos_of_nonpos_of_nonneg ?_ (norm_nonneg _)
        rw [show γ τ = γ 0 by simpa using hper 0, Complex.sub_im]; linarith [hmin ((x : ℝ) * τ)]
      · simp [show deriv γ τ = deriv γ 0 by simpa using periodic_deriv hper 0, him0]
    exact continuous_range_subset_Icc_of_notMem_Ioo (φ := fun v ↦ Θ (v, 1)) (by fun_prop)
      (t₀ := 0) (a := Real.pi) (b := 2 * Real.pi) Real.pi_pos
      ⟨hΘ_01.ge, by linarith [hΘ_01, Real.pi_pos]⟩
      (fun x hx ↦ by
        have hs := Real.sin_pos_of_pos_of_lt_pi (x := Θ (x, 1))
          (by linarith [hx.1]) (by linarith [hx.2]); linarith [hs, hsin_eq x 1, him_nonpos x])
      (fun x hx ↦ by
        have hs := sin_pos_of_mem_Ioo_two_pi_three_pi ⟨hx.1, by linarith [hx.2]⟩
        linarith [hs, hsin_eq x 1, him_nonpos x]) v
  have hΘ_11 : Θ (1, 1) = 2 * Real.pi := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (Θ (1, 1)) = Circle.exp (2 * Real.pi) by
      rw [hΘ_exp, Circle.exp_two_pi]; exact Circle.ext (by simp [hH, mapΔ, secantVec,
        show deriv γ τ = deriv γ 0 by simpa using periodic_deriv hper 0, hderiv0_unit]))
    simpa [int_eq_zero_of_add_mul_two_pi_mem (a := Real.pi) (b := 2 * Real.pi) hm
      (hΘ_v1_range 1).1 (by linarith [(hΘ_v1_range 1).2]) (by linarith [Real.pi_pos])
      (by linarith)] using hm
  refine Circle.degree_eq_of_sub_eq p (θ := fun t ↦ Θ (1, t)) (by fun_prop) (fun t ↦ ?_)
    (n := 1) (by rw [hΘ_11, hΘ_u0 1]; ring)
  rw [hΘ_exp]; exact Circle.ext (by rw [hp t, hH]; simp [mapΔ, secantVec])

private lemma periodic_injOn_add_const {E : Type*} {γ : ℝ → E} {τ : ℝ} (hτ : 0 < τ)
    (hper : Function.Periodic γ τ) (hinj : InjOn γ (Ico 0 τ)) (c : ℝ) :
    InjOn (fun t ↦ γ (t + c)) (Ico 0 τ) := fun s hs t ht heq ↦ by
  obtain ⟨m₁, hm₁, -⟩ := existsUnique_zsmul_near_of_pos' hτ (s + c)
  obtain ⟨m₂, hm₂, -⟩ := existsUnique_zsmul_near_of_pos' hτ (t + c)
  have hst := hinj hm₁ hm₂ (by rw [hper.sub_zsmul_eq, hper.sub_zsmul_eq]; exact heq)
  have hmul : s - t = ((m₁ - m₂ : ℤ) : ℝ) * τ := by
    have : s + c - (m₁ : ℝ) * τ = t + c - (m₂ : ℝ) * τ := by simpa [zsmul_eq_mul] using hst
    push_cast; linarith
  have hm0 : m₁ - m₂ = 0 := by_contra fun hne ↦ by
    have h1 : (1 : ℝ) ≤ |(m₁ - m₂ : ℤ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |s - t| < τ := abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have h3 : |s - t| = |(m₁ - m₂ : ℤ)| * τ := by rw [hmul, abs_mul, abs_of_pos hτ]; simp
    nlinarith
  have hm_eq : m₁ = m₂ := sub_eq_zero.mp hm0; subst hm_eq; simpa [sub_eq_zero] using hmul

private lemma jordanSign_add_const {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ) (c : ℝ) :
    TauCeti.Contour.jordanSign (fun t ↦ γ (t + c)) 0 τ = TauCeti.Contour.jordanSign γ 0 τ := by
  have himg : (fun t ↦ γ (t + c)) '' uIcc 0 τ = γ '' uIcc 0 τ := by
    have h1 : (fun t ↦ γ (t + c)) '' uIcc 0 τ = γ '' uIcc c (c + τ) := by
      rw [uIcc_of_le hτ.le, uIcc_of_le (le_add_of_nonneg_right hτ.le)]; ext z
      simp only [mem_image, mem_Icc]; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t + c, ⟨by linarith [ht.1],
        by linarith [ht.2]⟩, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨u - c, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        by simpa using h⟩⟩
    rw [h1, hper.image_uIcc hτ.ne' c, show γ '' uIcc 0 τ = range γ by
      simpa using hper.image_uIcc hτ.ne' 0]
  have hwind : ∀ z ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ),
      TauCeti.Contour.windingNumber (fun t ↦ γ (t + c)) 0 τ z =
        TauCeti.Contour.windingNumber γ 0 τ z := fun z hz ↦ by
    have hac1 : AbsolutelyContinuousOnInterval (fun t ↦ γ (t + c)) 0 τ :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn ((hγ.comp (contDiff_id.add
        contDiff_const)).contDiffOn (s := uIcc 0 τ))).absolutelyContinuousOnInterval
    have hac2 : AbsolutelyContinuousOnInterval γ 0 τ := (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (hγ.contDiffOn (s := uIcc 0 τ))).absolutelyContinuousOnInterval
    rw [hac1.windingNumber_eq_integral (himg ▸ hz.2), hac2.windingNumber_eq_integral hz.2]; congr 1
    have hper_int : Function.Periodic (fun t ↦ (γ t - z)⁻¹ * deriv γ t) τ := fun t ↦ by
      dsimp only; rw [hper t, periodic_deriv hper t]
    simp_rw [show ∀ t : ℝ, deriv (fun s ↦ γ (s + c)) t = deriv γ (t + c) from
      fun t ↦ by simpa using deriv_comp_add_const γ c t]
    have hsub := intervalIntegral.integral_comp_add_right (fun t ↦ (γ t - z)⁻¹ * deriv γ t) c
      (a := 0) (b := τ)
    rw [zero_add, add_comm τ c] at hsub; rw [hsub, hper_int.intervalIntegral_add_eq c 0, zero_add]
  classical
  simp only [TauCeti.Contour.jordanSign_def, himg]
  have hcon (k : ℂ) : (∀ z ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ),
      TauCeti.Contour.windingNumber (fun t ↦ γ (t + c)) 0 τ z = k) ↔
      ∀ z ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ),
        TauCeti.Contour.windingNumber γ 0 τ z = k := forall₂_congr fun z hz ↦ by rw [hwind z hz]
  rw [hcon 1, hcon (-1)]

private lemma circle_degree_tangent_shift {γ : ℝ → ℂ} {τ : ℝ}
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ) (hne : ∀ t, deriv γ t ≠ 0)
    (c : ℝ) {u₁ u₂ : Circle} (p₁ : Path u₁ u₁) (p₂ : Path u₂ u₂)
    (hp₁ : ∀ t : I, (p₁ t : ℂ) = deriv γ (t * τ) / ‖deriv γ (t * τ)‖)
    (hp₂ : ∀ t : I, (p₂ t : ℂ) = deriv γ (t * τ + c) / ‖deriv γ (t * τ + c)‖) :
    Circle.degree p₁ = Circle.degree p₂ := by
  have hcontγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  let F : C(I × I, Circle) :=
    { toFun := fun st ↦ circleUnit (deriv γ (st.2 * τ + st.1 * c)) (hne _)
      continuous_toFun := ((hcontγ'.comp (by fun_prop)).div
        (Complex.continuous_ofReal.comp (hcontγ'.comp (by fun_prop)).norm)
        (fun st ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _)))).subtype_mk _ }
  have hF (s t : I) : (F (s, t) : ℂ) = deriv γ (t * τ + s * c) / ‖deriv γ (t * τ + s * c)‖ := rfl
  refine Circle.degree_eq_of_homotopy p₁ p₂ F (fun t ↦ Circle.ext (by rw [hF, hp₁ t]; simp))
    (fun t ↦ Circle.ext (by rw [hF, hp₂ t]; simp)) (fun s ↦ Circle.ext ?_)
  rw [hF, hF]; simp [show deriv γ (τ + s * c) = deriv γ (s * c) by
    simpa [add_comm] using periodic_deriv hper (s * c)]

private lemma re_deriv_mul_jordanSign_pos_of_isMin
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0)
    (hmin : ∀ t, (γ 0).im ≤ (γ t).im) (him0 : (deriv γ 0).im = 0) :
    0 < (TauCeti.Contour.jordanSign γ 0 τ : ℝ) * (deriv γ 0).re := by
  let γm : ℝ → ℂ := fun t ↦ γ (t - τ / 2)
  have hγm : ContDiff ℝ 1 γm := hγ.comp (contDiff_id.sub contDiff_const)
  have hacm : AbsolutelyContinuousOnInterval γm 0 τ := (TauCeti.IsPiecewiseC1On.of_contDiffOn
    (hγm.contDiffOn (s := uIcc 0 τ))).absolutelyContinuousOnInterval
  have hdm : HasDerivAt γm (deriv γ 0) (τ / 2) := by
    have h1 : HasDerivAt γ (deriv γ 0) (τ / 2 - τ / 2) := by
      simpa [sub_self] using ((hγ.differentiable one_ne_zero) 0).hasDerivAt
    simpa [γm, Function.comp_def] using HasDerivAt.scomp (x := τ / 2)
      (h := fun t : ℝ ↦ t - τ / 2) h1 ((hasDerivAt_id (τ / 2)).sub_const (τ / 2))
  have hev := hacm.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    (by dsimp [γm]; rw [show τ - τ / 2 = (0 - τ / 2) + τ by ring, hper])
    (by simpa [γm, sub_eq_add_neg] using periodic_injOn_add_const hτ hper hinj (-(τ / 2)))
    ⟨by linarith, by linarith⟩ hdm (hne 0)
  obtain ⟨hstep, hmem_hull, hhstep_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hw_im := ((TauCeti.filledHull_subset_closedConvexHull (K := γm '' uIcc 0 τ)
    ⟨γm 0, 0, left_mem_uIcc, rfl⟩).trans (closedConvexHull_min
      (by rintro _ ⟨t, _, rfl⟩; exact hmin (t - τ / 2))
      (convex_halfSpace_ge Complex.imCLM.isLinear _)
      (isClosed_le continuous_const Complex.continuous_im))) hmem_hull.1.1
  change (γ 0).im ≤ (γm (τ / 2) + hstep •
    ((TauCeti.Contour.jordanSign γm 0 τ : ℝ) • (Complex.I * deriv γ 0))).im at hw_im
  rw [show γm (τ / 2) = γ 0 by simp [γm], Complex.add_im, Complex.real_smul, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hw_im
  have hprod_nonneg : 0 ≤ (TauCeti.Contour.jordanSign γm 0 τ : ℝ) * (deriv γ 0).re :=
    nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ hstep * ((TauCeti.Contour.jordanSign γm 0 τ : ℝ) * (deriv γ 0).re)) hhstep_pos
  rw [show TauCeti.Contour.jordanSign γm 0 τ = TauCeti.Contour.jordanSign γ 0 τ by
    simpa [γm, sub_eq_add_neg] using jordanSign_add_const hτ hγ hper (-(τ / 2))] at hprod_nonneg
  exact hprod_nonneg.lt_of_ne' (mul_ne_zero (Int.cast_ne_zero.mpr
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn (hγ.contDiffOn
      (s := uIcc 0 τ))).absolutelyContinuousOnInterval.jordanSign_ne_zero hτ
        (by simpa using (hper 0).symm) hinj)) (fun hre ↦ hne 0 (Complex.ext hre him0)))

/-- **Hopf Umlaufsatz (Turning Tangents Theorem), Circle-Degree Form.** -/
theorem hopf_umlaufsatz_degree
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0) {u : Circle} (p : Path u u)
    (hp : ∀ t : I, (p t : ℂ) = deriv γ (t * τ) / ‖deriv γ (t * τ)‖) :
    Circle.degree p = TauCeti.Contour.jordanSign γ 0 τ := by
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hτ.le)
    (Complex.continuous_im.comp hγ.continuous).continuousOn
  have hmin_all : ∀ t : ℝ, (γ t_min).im ≤ (γ t).im := fun t ↦ by
    obtain ⟨r, hr, hrt⟩ := hper.exists_mem_Ico₀ hτ t
    rw [hrt]; exact ht_min (Ico_subset_Icc_self hr)
  let γ₁ : ℝ → ℂ := fun t ↦ γ (t + t_min)
  have hγ₁ : ContDiff ℝ 1 γ₁ := hγ.comp (contDiff_id.add contDiff_const)
  have hper₁ : Function.Periodic γ₁ τ := fun t ↦ by
    simpa [γ₁, add_right_comm] using hper (t + t_min)
  have hinj₁ : InjOn γ₁ (Ico 0 τ) := periodic_injOn_add_const hτ hper hinj t_min
  have hderiv₁ (t : ℝ) : deriv γ₁ t = deriv γ (t + t_min) := deriv_comp_add_const γ t_min t
  have hne₁ : ∀ t, deriv γ₁ t ≠ 0 := fun t ↦ by rw [hderiv₁]; exact hne _
  have hmin₁ : ∀ t, (γ₁ 0).im ≤ (γ₁ t).im := fun t ↦ by simpa [γ₁] using hmin_all (t + t_min)
  have him0 : (deriv γ₁ 0).im = 0 := by
    have hlocalmin : IsLocalMin (fun t ↦ (γ₁ t).im) 0 := Filter.Eventually.of_forall hmin₁
    have hd : HasDerivAt (fun t ↦ (γ₁ t).im) (deriv γ₁ 0).im 0 := by
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
        (((hγ₁.differentiable one_ne_zero) 0).hasDerivAt) <;> rfl
    exact hlocalmin.hasDerivAt_eq_zero hd
  have hprod_pos := re_deriv_mul_jordanSign_pos_of_isMin hτ hγ₁ hper₁ hinj₁ hne₁ hmin₁ him0
  let p₁ := circleUnitLoop (hγ₁.continuous_deriv le_rfl) hne₁ τ
    (by simpa using periodic_deriv hper₁ 0)
  have hp₁_coe (t : I) : (p₁ t : ℂ) = deriv γ₁ (t * τ) / ‖deriv γ₁ (t * τ)‖ :=
    coe_circleUnitLoop _ _ _ _ t
  rw [circle_degree_tangent_shift hγ hper hne t_min p p₁ hp (fun t ↦ by rw [hp₁_coe t, hderiv₁]),
    ← jordanSign_add_const hτ hγ hper t_min]
  rcases (TauCeti.IsPiecewiseC1On.of_contDiffOn (hγ₁.contDiffOn
    (s := uIcc 0 τ))).absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one hτ
      (by simpa using (hper₁ 0).symm) hinj₁ with hpos | hneg
  · rw [hpos]; exact hopf_umlaufsatz_degree_pos hτ hγ₁ hper₁ hinj₁ hne₁ hmin₁ him0
      (by simpa [hpos] using hprod_pos) p₁ hp₁_coe
  · rw [hneg]
    have hre0_neg : (deriv γ₁ 0).re < 0 := by
      have : (-1 : ℝ) * (deriv γ₁ 0).re > 0 := by simpa [hneg] using hprod_pos
      linarith
    let γ_rev : ℝ → ℂ := fun t ↦ γ₁ (-t)
    have hinj_rev : InjOn γ_rev (Ico 0 τ) := fun s hs t ht heq ↦ by
      have hcon : EqOn γ_rev (fun x ↦ γ₁ (τ - x)) (Ico 0 τ) := fun x _ ↦ by
        dsimp [γ_rev]; simpa [sub_eq_add_neg, add_comm] using (hper₁ (-x)).symm
      rw [hcon hs, hcon ht] at heq; dsimp only at heq
      have hτ0 : γ₁ (τ - 0) = γ₁ 0 := by simpa using hper₁ 0
      rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rfl
      · exfalso; rw [hτ0] at heq; exact (by linarith [ht.2] : 0 ≠ τ - t)
          (hinj₁ ⟨le_rfl, hτ⟩ ⟨by linarith [ht.2], by linarith [ht0]⟩ heq)
      · exfalso; rw [hτ0] at heq; exact (by linarith [hs.2] : τ - s ≠ 0)
          (hinj₁ ⟨by linarith [hs.2], by linarith [hs0]⟩ ⟨le_rfl, hτ⟩ heq)
      · linarith [hinj₁ ⟨by linarith [hs.2], by linarith [hs0]⟩
          ⟨by linarith [ht.2], by linarith [ht0]⟩ heq]
    have hderiv_rev (t : ℝ) : deriv γ_rev t = -deriv γ₁ (-t) := by
      simpa [γ_rev, Function.comp_def] using
        (((hγ₁.differentiable one_ne_zero) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)).deriv
    have hne_rev : ∀ t, deriv γ_rev t ≠ 0 := fun t ↦ by
      rw [hderiv_rev]; exact neg_ne_zero.mpr (hne₁ _)
    let u_rev : Circle := (-1 : Circle) * circleUnit (deriv γ₁ 0) (hne₁ 0)
    let p_rev : Path u_rev u_rev :=
      { toFun := fun t ↦ (-1 : Circle) * p₁ (σ t)
        continuous_toFun := by fun_prop
        source' := by simp [u_rev, p₁]
        target' := by simp [u_rev, p₁] }
    have hp_rev : ∀ t : I, (p_rev t : ℂ) = deriv γ_rev (t * τ) / ‖deriv γ_rev (t * τ)‖ := fun t ↦ by
      have hper1' : deriv γ₁ ((1 - (t : ℝ)) * τ) = deriv γ₁ (-(t * τ)) := by
        rw [show (1 - (t : ℝ)) * τ = -(t * τ) + τ by ring]; exact periodic_deriv hper₁ _
      have hp1_val : (p₁ (σ t) : ℂ) =
          deriv γ₁ ((1 - (t : ℝ)) * τ) / ‖deriv γ₁ ((1 - (t : ℝ)) * τ)‖ := hp₁_coe (σ t)
      simp only [p_rev, Path.coe_mk_mk, Circle.coe_neg, hp1_val, hper1', hderiv_rev, neg_div,
        norm_neg, neg_one_mul]
    have hdeg_rev : Circle.degree p_rev = 1 := hopf_umlaufsatz_degree_pos hτ
      (hγ₁.comp contDiff_neg) (fun t ↦ by calc γ_rev (t + τ) = γ₁ (-(t + τ) + τ) := (hper₁ _).symm
        _ = γ₁ (-t) := by ring_nf) hinj_rev hne_rev
      (fun t ↦ by dsimp [γ_rev]; simpa using hmin₁ (-t))
      (by change (deriv γ_rev 0).im = 0; rw [hderiv_rev, neg_zero, Complex.neg_im, him0, neg_zero])
      (by change 0 < (deriv γ_rev 0).re; rw [hderiv_rev, neg_zero, Complex.neg_re, neg_pos];
          exact hre0_neg) p_rev hp_rev
    have hdeg_rel : Circle.degree p_rev = -Circle.degree p₁ := by
      have heq_path : ∀ t : I, p_rev t = ((Path.refl (-1 : Circle)).mul p₁.symm) t := fun t ↦
        Circle.ext (by simp [p_rev])
      rw [Circle.degree_congr p_rev _ heq_path, Circle.degree_mul, Circle.degree_refl,
        Circle.degree_symm, zero_add]
    omega

/-- **Continuous global angle lift of the tangent direction.** -/
theorem exists_continuous_angle_lift_deriv
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, (Circle.exp (θ t) : ℂ) = deriv γ t / ‖deriv γ t‖) ∧
      θ τ - θ 0 = (TauCeti.Contour.jordanSign γ 0 τ : ℝ) * (2 * Real.pi) := by
  have hcontγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  let g : C(ℝ, Circle) :=
    { toFun := fun t ↦ circleUnit (deriv γ t) (hne t)
      continuous_toFun := (hcontγ'.div (Complex.continuous_ofReal.comp hcontγ'.norm)
        (fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t)))).subtype_mk _ }
  obtain ⟨θ, ⟨_, hθ_lifts⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    g (0 : ℝ) (Complex.arg (g 0)) (by simp)
  let p := circleUnitLoop hcontγ' hne τ (by simpa using periodic_deriv hper 0)
  have hsub := Circle.sub_eq_degree_mul p (θ := fun t : I ↦ θ (t * τ)) (by fun_prop) (fun t ↦ by
    apply Circle.ext; rw [coe_circleUnitLoop]
    exact congrArg Subtype.val (congr_fun hθ_lifts (t * τ)))
  simp only [Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, zero_mul,
    hopf_umlaufsatz_degree hτ hγ hper hinj hne p (coe_circleUnitLoop _ _ _ _)] at hsub
  exact ⟨θ, θ.continuous, fun t ↦ congrArg Subtype.val (congr_fun hθ_lifts t), hsub⟩

/-- **Hopf Umlaufsatz (Winding-Number Form).** -/
theorem hopf_umlaufsatz_windingNumber
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0)
    (hpw : TauCeti.IsPiecewiseC1On (deriv γ) 0 τ) :
    TauCeti.Contour.windingNumber (deriv γ) 0 τ 0 = (TauCeti.Contour.jordanSign γ 0 τ : ℂ) := by
  have hper' : deriv γ τ = deriv γ 0 := by simpa using periodic_deriv hper 0
  let q : Path (deriv γ 0) (deriv γ 0) :=
    { toFun := fun t ↦ deriv γ (t * τ)
      continuous_toFun := (hγ.continuous_deriv le_rfl).comp (by fun_prop)
      source' := by simp
      target' := by simp [hper'] }
  let p := circleUnitLoop (hγ.continuous_deriv le_rfl) hne τ hper'
  have hq_pw : TauCeti.IsPiecewiseC1On q.extend 0 1 := by
    let φ : ℝ → ℝ := fun t ↦ t * τ
    have hφ_c1 : ContDiffOn ℝ 1 φ (uIcc 0 1) := (contDiff_id.mul contDiff_const).contDiffOn
    obtain ⟨bp, hbp_sub, hbp_c1⟩ := hpw.exists_breakpoints
    refine (TauCeti.IsPiecewiseC1On.of_breakpoints (hpw.continuousOn.comp hφ_c1.continuousOn
      fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; rw [uIcc_of_le hτ.le]; exact
        ⟨mul_nonneg ht.1 hτ.le, mul_le_of_le_one_left hτ.le ht.2⟩) (bp.image (· / τ)) (fun x hx ↦ by
        simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
        obtain ⟨y, hy, rfl⟩ := hx; have hy' := hbp_sub hy
        rw [min_eq_left hτ.le, max_eq_right hτ.le] at hy'
        rw [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
        exact ⟨div_pos hy'.1 hτ, (div_lt_one hτ).mpr hy'.2⟩) (fun c d hcd hdisj ↦ by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hcd
        have hsub' : Icc (c * τ) (d * τ) ⊆ uIcc 0 τ := fun y hy ↦ by
          rw [uIcc_of_le hτ.le]
          have hcd' : c ≤ d := by_contra fun hlt ↦ by rw [not_le] at hlt; nlinarith [hy.1, hy.2]
          exact ⟨(mul_nonneg (hcd (left_mem_Icc.mpr hcd')).1 hτ.le).trans hy.1,
            hy.2.trans (mul_le_of_le_one_left hτ.le (hcd (right_mem_Icc.mpr hcd')).2)⟩
        have hdisj' : Disjoint (bp : Set ℝ) (Ioo (c * τ) (d * τ)) := by
          rw [Set.disjoint_left] at hdisj ⊢; intro y hybp hyoo
          exact hdisj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hybp))
            ⟨(lt_div_iff₀ hτ).mpr hyoo.1, (div_lt_iff₀ hτ).mpr hyoo.2⟩
        exact (hbp_c1 (c * τ) (d * τ) hsub' hdisj').comp (hφ_c1.mono (hcd.trans
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).ge)) fun t ht ↦
          ⟨mul_le_mul_of_nonneg_right ht.1 hτ.le, mul_le_mul_of_nonneg_right ht.2 hτ.le⟩)).congr
      (fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        simpa [q, φ, (rfl : ((⟨t, ht⟩ : I) : ℝ) = t)] using Path.extend_apply q ht)
  have hreparam : TauCeti.Contour.windingNumber q.extend 0 1 0 =
      TauCeti.Contour.windingNumber (deriv γ) 0 τ 0 := by
    rw [TauCeti.Contour.windingNumber_congr_curve (γ₁ := q.extend)
      (γ₂ := deriv γ ∘ fun t ↦ t * τ) fun t ht ↦ by
        rw [uIoo_of_le zero_le_one] at ht
        simpa [q] using Path.extend_apply q (Ioo_subset_Icc_self ht)]
    exact hpw.absolutelyContinuousOnInterval.windingNumber_comp_of_monotoneOn
      (TauCeti.IsPiecewiseC1On.of_contDiffOn
        (contDiff_id.mul contDiff_const).contDiffOn).absolutelyContinuousOnInterval
      zero_le_one (fun _ _ _ _ hst ↦ mul_le_mul_of_nonneg_right hst hτ.le) (zero_mul τ)
      (one_mul τ) (by rintro ⟨t, _, ht⟩; exact hne t ht)
  rw [← hreparam, TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm q p hq_pw
    (fun t ↦ hne _) (fun t ↦ by rw [coe_circleUnitLoop]; simp [q]),
    hopf_umlaufsatz_degree hτ hγ hper hinj hne p (coe_circleUnitLoop _ _ _ _)]

/-- Specialization of `hopf_umlaufsatz_windingNumber` to `ContDiff ℝ 2` curves. -/
theorem hopf_umlaufsatz_windingNumber_of_contDiff
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0) :
    TauCeti.Contour.windingNumber (deriv γ) 0 τ 0 = (TauCeti.Contour.jordanSign γ 0 τ : ℂ) := by
  have hc1 : ContDiff ℝ 1 (deriv γ) := by
    rw [show deriv γ = fun t ↦ fderiv ℝ γ t 1 from funext fun _ ↦ rfl]
    exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hγ.fderiv_right (by norm_num))
  exact hopf_umlaufsatz_windingNumber hτ (hγ.of_le (by norm_num)) hper hinj hne
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1.contDiffOn)
end HopfUmlaufsatz

/-! ### 3. Nitecki's Real-Factoring Obstruction -/

section Nitecki
/-- **Nitecki's real-factoring obstruction, planar form:** no `C¹` simple closed `τ`-periodic
curve `γ` can satisfy `deriv γ t = (ρ t) • g (s t)` on `[0, τ]` with `ρ > 0`, `s` continuous
(`s τ = s 0`), and `g` continuous on `s '' Icc 0 τ`. -/
theorem no_periodicOrbit_of_factor_through_real
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hne : ∀ t, deriv γ t ≠ 0) {ρ s : ℝ → ℝ} {g : ℝ → ℂ}
    (hρ : ∀ t ∈ Icc 0 τ, 0 < ρ t) (hs : ContinuousOn s (Icc 0 τ)) (hs_per : s τ = s 0)
    (hg : ContinuousOn g (s '' Icc 0 τ)) (hfac : ∀ t ∈ Icc 0 τ, deriv γ t = (ρ t) • g (s t)) :
    False := by
  have hK_eq : s '' Icc 0 τ = Icc (sInf (s '' Icc 0 τ)) (sSup (s '' Icc 0 τ)) :=
    eq_Icc_of_connected_compact ((isConnected_Icc hτ.le).image s hs)
      (isCompact_Icc.image_of_continuousOn hs)
  set a := sInf (s '' Icc 0 τ); set b := sSup (s '' Icc 0 τ)
  have hab : a ≤ b := nonempty_Icc.mp (hK_eq ▸ ((isConnected_Icc hτ.le).image s hs).nonempty)
  have hg_ne : ∀ y ∈ Icc a b, g y ≠ 0 := fun y hy hgy0 ↦ by
    rw [← hK_eq] at hy; obtain ⟨t, ht, rfl⟩ := hy; exact hne t (by rw [hfac t ht, hgy0, smul_zero])
  have hs_mem (t : I) : s (t * τ) ∈ Icc a b :=
    hK_eq ▸ ⟨t * τ, ⟨mul_nonneg t.2.1 hτ.le, mul_le_of_le_one_left hτ.le t.2.2⟩, rfl⟩
  have hfac_unit (t : I) :
      deriv γ (t * τ) / ‖deriv γ (t * τ)‖ = g (s (t * τ)) / ‖g (s (t * τ))‖ := by
    have ht : t * τ ∈ Icc 0 τ := ⟨mul_nonneg t.2.1 hτ.le, mul_le_of_le_one_left hτ.le t.2.2⟩
    have hρt := hρ _ ht
    rw [hfac _ ht, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρt.le,
      Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hρt.ne',
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne _ (hs_mem t)))]
  let p := circleUnitLoop (hγ.continuous_deriv le_rfl) hne τ (by simpa using periodic_deriv hper 0)
  have hdeg_ne : Circle.degree p ≠ 0 := by
    rw [hopf_umlaufsatz_degree hτ hγ hper hinj hne p (coe_circleUnitLoop _ _ _ _)]
    exact (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (hγ.contDiffOn (s := uIcc 0 τ))).absolutelyContinuousOnInterval.jordanSign_ne_zero
      hτ (by simpa using (hper 0).symm) hinj
  refine hdeg_ne ?_
  rcases hab.eq_or_lt with heq | hlt
  · refine (Circle.degree_congr p (Path.refl (circleUnit (deriv γ 0) (hne 0)))
      fun t ↦ Circle.ext ?_).trans (Circle.degree_refl _)
    have hst : s (t * τ) = a := le_antisymm (heq ▸ (hs_mem t).2) (hs_mem t).1
    have hs0 : s 0 = a := by
      have := hs_mem 0; rw [Set.Icc.coe_zero, zero_mul] at this
      exact le_antisymm (heq ▸ this.2) this.1
    have h0 := hfac_unit 0; rw [Set.Icc.coe_zero, zero_mul] at h0
    rw [coe_circleUnitLoop, Path.refl_apply, coe_circleUnit, hfac_unit t, h0, hst, hs0]
  · let q : Path (circleUnit (g a) (hg_ne a (left_mem_Icc.mpr hab)))
        (circleUnit (g b) (hg_ne b (right_mem_Icc.mpr hab))) :=
      { toFun := fun r ↦ circleUnit (g ((1 - (r : ℝ)) * a + r * b)) (hg_ne _
          ⟨by nlinarith [r.2.1, r.2.2, hab], by nlinarith [r.2.1, r.2.2, hab]⟩)
        continuous_toFun := by
          have hmaps : ∀ r : I, (1 - (r : ℝ)) * a + r * b ∈ s '' Icc 0 τ := fun r ↦
            hK_eq ▸ ⟨by nlinarith [r.2.1, r.2.2, hab], by nlinarith [r.2.1, r.2.2, hab]⟩
          have hgc := hg.comp_continuous (by fun_prop : Continuous fun r : I ↦
            (1 - (r : ℝ)) * a + r * b) hmaps
          exact (hgc.div (Complex.continuous_ofReal.comp hgc.norm) (fun r ↦
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
              (hg_ne _ (hK_eq ▸ hmaps r))))).subtype_mk _
        source' := Circle.ext (by simp [coe_circleUnit])
        target' := Circle.ext (by simp [coe_circleUnit]) }
    obtain ⟨θ, hθ⟩ := Circle.exists_lift q
    let φ : I → I := fun t ↦ ⟨(s (t * τ) - a) / (b - a), div_nonneg (sub_nonneg.mpr
      (hs_mem t).1) (sub_pos.mpr hlt).le, (div_le_one (sub_pos.mpr hlt)).mpr
        (sub_le_sub_right (hs_mem t).2 a)⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk (((hs.comp_continuous (by fun_prop)
      fun t ↦ ⟨mul_nonneg t.2.1 hτ.le, mul_le_of_le_one_left hτ.le t.2.2⟩).sub
        continuous_const).div_const (b - a)) _
    refine Circle.degree_eq_of_sub_eq p (θ := fun t : I ↦ θ (φ t)) (θ.continuous.comp hφ_cont)
      (fun t ↦ Circle.ext ?_) (n := 0) (by simp [show φ 1 = φ 0 from
        Subtype.ext (by simp [φ, hs_per])])
    have hlin : (1 - (φ t : ℝ)) * a + (φ t : ℝ) * b = s (t * τ) := by
      dsimp [φ]; field_simp [(sub_pos.mpr hlt).ne']; ring
    rw [hθ (φ t), show (q (φ t) : ℂ) = g ((1 - (φ t : ℝ)) * a + (φ t : ℝ) * b) /
      ‖g ((1 - (φ t : ℝ)) * a + (φ t : ℝ) * b)‖ from rfl, coe_circleUnitLoop, hfac_unit t, hlin]

private lemma exists_planar_projection_subspace2D
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {S : Submodule ℝ E} (hS : Module.finrank ℝ S = 2)
    {V : E → E} (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S)
    {γ : ℝ → E} (hγW : ∀ t, γ t ∈ W) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    ∃ (e : S ≃L[ℝ] ℂ) (π : E →L[ℝ] ℂ) (τ : ℝ),
      0 < τ ∧ Function.Periodic γ τ ∧ InjOn γ (Ico 0 τ) ∧ (∀ t, V (γ t) ≠ 0) ∧
        (∀ v : S, π (v : E) = e v) ∧ (∀ t, γ t - γ 0 ∈ S) ∧
        let γc : ℝ → ℂ := fun t ↦ π (γ t - γ 0)
        ContDiff ℝ 1 γc ∧ Function.Periodic γc τ ∧ InjOn γc (Ico 0 τ) ∧
          (∀ t, deriv γc t ≠ 0) ∧ (∀ t, HasDerivAt γc (π (V (γ t))) t) := by
  obtain ⟨τ, hτ, hτ_per, hinj, hne⟩ := periodicOrbit_minimalPeriod hW hV hγW hsol hT hper hnonconst
  have : Module.Finite ℝ S := Module.finite_of_finrank_pos (by omega)
  have horb : ∀ t, γ t - γ 0 ∈ S := orbit_sub_mem_submodule hsol (fun t ↦ hVS _ (hγW t))
  let e : S ≃L[ℝ] ℂ :=
    (LinearEquiv.ofFinrankEq S ℂ (by rw [hS, Complex.finrank_real_complex])).toContinuousLinearEquiv
  obtain ⟨π₁, hπ₁, -⟩ := exists_extension_norm_eq S (Complex.reCLM.comp (e : S →L[ℝ] ℂ))
  obtain ⟨π₂, hπ₂, -⟩ := exists_extension_norm_eq S (Complex.imCLM.comp (e : S →L[ℝ] ℂ))
  let π : E →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (π₁.prod π₂)
  have hπ_eq (v : S) : π (v : E) = e v := Complex.ext (by simpa [π] using hπ₁ v) (by
    simpa [π] using hπ₂ v)
  let γc : ℝ → ℂ := fun t ↦ π (γ t - γ 0)
  have hγc_deriv (t : ℝ) : HasDerivAt γc (π (V (γ t))) t := by
    simpa [γc, Function.comp_def] using π.hasFDerivAt.comp_hasDerivAt t ((hsol t).sub_const (γ 0))
  refine ⟨e, π, τ, hτ, hτ_per, hinj, hne, hπ_eq, horb, (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr
    ⟨fun t ↦ (hγc_deriv t).differentiableAt, (funext fun t ↦ (hγc_deriv t).deriv) ▸
      π.continuous.comp (hV.continuousOn.comp_continuous (continuous_iff_continuousAt.mpr fun t ↦
        (hsol t).continuousAt) hγW)⟩, fun t ↦ by simp [hτ_per t], fun s hs t ht heq ↦ by
    have heq' : e ⟨γ s - γ 0, horb s⟩ = e ⟨γ t - γ 0, horb t⟩ := by rw [← hπ_eq, ← hπ_eq]; exact heq
    exact hinj hs ht (sub_left_inj.mp (congrArg Subtype.val (e.injective heq'))), fun t ↦ by
    rw [(hγc_deriv t).deriv]; change π (⟨V (γ t), hVS _ (hγW t)⟩ : S) ≠ 0; rw [hπ_eq]
    intro h0; exact hne t (congrArg Subtype.val (e.injective (h0.trans e.map_zero.symm))),
    hγc_deriv⟩

/-- **Nitecki's real-factoring obstruction, 2D invariant subspace form.** -/
theorem no_periodicOrbit_of_factor_through_real_subspace2D
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {S : Submodule ℝ E} (hS : Module.finrank ℝ S = 2)
    {V : E → E} (hV : ContDiffOn ℝ 1 V W) (hVS : ∀ x ∈ W, V x ∈ S)
    {ρ s : E → ℝ} {g : ℝ → E} (hρ : ∀ x ∈ W, 0 < ρ x) (hs : ContinuousOn s W)
    (hg : Continuous g) (hfac : ∀ x ∈ W, V x = ρ x • g (s x))
    {γ : ℝ → E} (hγW : ∀ t, γ t ∈ W) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    False := by
  obtain ⟨_, π, τ, hτ, hτ_per, _, _, _, _, hγc_c1, hγc_per, hγc_inj, hγc_ne, hγc_deriv⟩ :=
    exists_planar_projection_subspace2D hW hS hV hVS hγW hsol hT hper hnonconst
  refine no_periodicOrbit_of_factor_through_real hτ hγc_c1 hγc_per hγc_inj hγc_ne
    (ρ := ρ ∘ γ) (s := s ∘ γ) (g := fun u ↦ π (g u)) (fun t _ ↦ hρ _ (hγW t))
    (hs.comp (continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt).continuousOn
      (fun t _ ↦ hγW t)) (by simp [Function.comp_apply, show γ τ = γ 0 by simpa using hτ_per 0])
    (π.continuous.comp hg).continuousOn (fun t _ ↦ ?_)
  rw [(hγc_deriv t).deriv, hfac _ (hγW t), map_smul]; rfl
end Nitecki

/-! ### 4. Poincaré–Hopf Index Sum and Saddle-Exclusion Theorems -/

section PoincareHopf
private lemma filledHull_subset_of_isOpen_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U K : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) (hK_cpt : IsCompact K)
    (hK_ne : K.Nonempty) (hKU : K ⊆ U) : TauCeti.filledHull K ⊆ U := by
  obtain ⟨ε, hε, hthick⟩ := hK_cpt.exists_thickening_subset_open hU hKU
  intro x hx; obtain ⟨y, hy_hull, hy_dist⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (convexHull ℝ K) by rw [← closedConvexHull_eq_closure_convexHull]; exact
      TauCeti.filledHull_subset_closedConvexHull hK_ne hx) ε hε
  let T : E →ᵃ[ℝ] E := AffineMap.id ℝ E + AffineMap.const ℝ E (x - y)
  have hTK : T '' K ⊆ U := fun _ ⟨k, hk, heq⟩ ↦ heq ▸ hthick
    (Metric.mem_thickening_iff.mpr ⟨k, hk, by simpa [T, dist_eq_norm] using hy_dist⟩)
  rw [show x = T y by simp [T]]
  exact (convexHull_min hTK hUc) (by rw [← AffineMap.image_convexHull]; exact ⟨y, hy_hull, rfl⟩)

private lemma linearMap_complex_det_eq_normSq_sub (L : ℂ →L[ℝ] ℂ) :
    let α : ℂ := (1 / 2 : ℂ) * (L 1 - Complex.I * L Complex.I)
    let β : ℂ := (1 / 2 : ℂ) * (L 1 + Complex.I * L Complex.I)
    (∀ z, L z = α * z + β * starRingEnd ℂ z) ∧
      LinearMap.det L.toLinearMap = Complex.normSq α - Complex.normSq β := by
  intro α β; have h1 : L 1 = α + β := by dsimp [α, β]; ring
  have hI : L Complex.I = Complex.I * (α - β) := by dsimp [α, β]; calc
    L Complex.I = -(Complex.I * Complex.I) * L Complex.I := by simp
    _ = Complex.I * ((1 / 2 : ℂ) * (L 1 - Complex.I * L Complex.I) -
          (1 / 2 : ℂ) * (L 1 + Complex.I * L Complex.I)) := by ring
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hadd : L (↑z.re + ↑z.im * Complex.I) = z.re • L 1 + z.im • L Complex.I := by
      rw [show (↑z.re : ℂ) = z.re • (1 : ℂ) by simp [Complex.real_smul],
        show (↑z.im : ℂ) * Complex.I = z.im • Complex.I by simp [Complex.real_smul],
        map_add, map_smul, map_smul]
    calc L z = L (↑z.re + ↑z.im * Complex.I) := by rw [Complex.re_add_im z]
      _ = ↑z.re * (α + β) + ↑z.im * (Complex.I * (α - β)) := by
        rw [hadd, h1, hI, Complex.real_smul, Complex.real_smul]
      _ = α * (↑z.re + ↑z.im * Complex.I) + β * (↑z.re - ↑z.im * Complex.I) := by ring
      _ = α * z + β * starRingEnd ℂ z := by
        rw [Complex.re_add_im z, show starRingEnd ℂ z = ↑z.re - ↑z.im * Complex.I by
          apply Complex.ext <;> simp]
  · rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.coe_basisOneI_repr, ContinuousLinearMap.coe_coe, h1, hI,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply]; ring

private lemma windingNumber_continuousLinearMap_circleMap (L : ℂ →L[ℝ] ℂ)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) {r : ℝ} (hr : 0 < r) :
    TauCeti.Contour.windingNumber (fun θ ↦ L (circleMap 0 r θ)) 0 (2 * Real.pi) 0 =
      if 0 < LinearMap.det L.toLinearMap then (1 : ℂ) else -1 := by
  obtain ⟨hL_eq, hL_det⟩ := linearMap_complex_det_eq_normSq_sub L
  set α : ℂ := (1 / 2 : ℂ) * (L 1 - Complex.I * L Complex.I)
  set β : ℂ := (1 / 2 : ℂ) * (L 1 + Complex.I * L Complex.I)
  have hL_ac : AbsolutelyContinuousOnInterval (fun θ ↦ L (circleMap 0 r θ)) 0 (2 * Real.pi) :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn ((L.contDiff.comp ((contDiff_circleMap 0 r).of_le
      le_top)).contDiffOn (s := uIcc 0 (2 * Real.pi)))).absolutelyContinuousOnInterval
  have hL_closed : L (circleMap 0 r 0) = L (circleMap 0 r (2 * Real.pi)) := by
    simpa using congrArg L ((periodic_circleMap 0 r 0).symm)
  have hcirc_ac : AbsolutelyContinuousOnInterval (circleMap 0 r) 0 (2 * Real.pi) :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (((contDiff_circleMap 0 r).of_le le_top).contDiffOn
      (s := uIcc 0 (2 * Real.pi)))).absolutelyContinuousOnInterval
  have hnorm_circ (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by
    simpa [dist_zero_right] using (circleMap_mem_sphere (0 : ℂ) hr.le θ)
  split_ifs with hpos
  · have hnorm : ‖β‖ < ‖α‖ := by
      have hnsq : Complex.normSq β < Complex.normSq α := by linarith
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg α, norm_nonneg β]
    rw [(hcirc_ac.const_smul α).windingNumber_eq_of_dist_lt_dist hL_ac
      (by simpa using congrArg (α * ·) ((periodic_circleMap 0 r 0).symm)) hL_closed (fun θ _ ↦ by
        have h1 : ‖β * starRingEnd ℂ (circleMap 0 r θ)‖ = ‖β‖ * r := by
          rw [norm_mul, Complex.norm_conj, hnorm_circ]
        have h2 : ‖α * circleMap 0 r θ‖ = ‖α‖ * r := by rw [norm_mul, hnorm_circ]
        simpa [dist_eq_norm, hL_eq] using (by linarith [mul_lt_mul_of_pos_right hnorm hr] :
          ‖β * starRingEnd ℂ (circleMap 0 r θ)‖ < ‖α * circleMap 0 r θ‖))]
    simpa using (TauCeti.Contour.windingNumber_const_mul (γ := circleMap 0 r) (a := 0)
      (b := 2 * Real.pi) (z₀ := 0) (fun h0 ↦ (norm_nonneg β).not_gt (by
        simpa [h0] using hnorm))).trans
      (TauCeti.Contour.windingNumber_circleMap_center_eq_one hr.ne')
  · have hneg : LinearMap.det L.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet
    have hnorm : ‖α‖ < ‖β‖ := by
      have hnsq : Complex.normSq α < Complex.normSq β := by linarith
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg α, norm_nonneg β]
    have hconj_eq (θ : ℝ) :
        starRingEnd ℂ (circleMap 0 r θ) = circleMap 0 r (-1 * θ + 2 * Real.pi) := by
      simp only [circleMap_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg, neg_one_mul]; congr 1
      rw [show ((-θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = -(↑θ * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    let γ_conj : ℝ → ℂ := fun θ ↦ β * circleMap 0 r (-1 * θ + 2 * Real.pi)
    have hconj_ac : AbsolutelyContinuousOnInterval γ_conj 0 (2 * Real.pi) :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn ((contDiff_const.mul (((contDiff_circleMap 0 r).of_le
        le_top).comp ((contDiff_const.mul contDiff_id).add contDiff_const))).contDiffOn
        (s := uIcc 0 (2 * Real.pi)))).absolutelyContinuousOnInterval
    rw [hconj_ac.windingNumber_eq_of_dist_lt_dist hL_ac (by simp [γ_conj, circleMap_zero])
      hL_closed (fun θ _ ↦ by
        have h1 : ‖α * circleMap 0 r θ‖ = ‖α‖ * r := by rw [norm_mul, hnorm_circ]
        have h2 : ‖γ_conj θ‖ = ‖β‖ * r := by dsimp only [γ_conj]; rw [norm_mul, hnorm_circ]
        have hdiff : L (circleMap 0 r θ) - γ_conj θ = α * circleMap 0 r θ := by
          rw [hL_eq]; dsimp only [γ_conj]; rw [← hconj_eq]; ring
        simpa [dist_eq_norm, hdiff] using (by linarith [mul_lt_mul_of_pos_right hnorm hr] :
          ‖α * circleMap 0 r θ‖ < ‖γ_conj θ‖))]
    have hmul : TauCeti.Contour.windingNumber γ_conj 0 (2 * Real.pi) 0 =
        TauCeti.Contour.windingNumber (circleMap 0 r ∘ fun θ ↦ -1 * θ + 2 * Real.pi)
          0 (2 * Real.pi) 0 := by
      simpa [γ_conj] using TauCeti.Contour.windingNumber_const_mul
        (γ := circleMap 0 r ∘ fun θ ↦ -1 * θ + 2 * Real.pi) (a := 0) (b := 2 * Real.pi)
        (z₀ := 0) (fun h0 ↦ (norm_nonneg α).not_gt (by simpa [h0] using hnorm))
    rw [hmul, TauCeti.Contour.windingNumber_comp_mul_add
      (fun u _ ↦ ((contDiff_circleMap 0 r).differentiable one_ne_zero) u)
      (Complex.continuous_deriv_circleMap 0 r).continuousOn (fun u _ ↦ circleMap_ne_center hr.ne')]
    simp only [mul_zero, zero_add, neg_one_mul, neg_add_cancel]
    rw [TauCeti.Contour.windingNumber_symm (TauCeti.Contour.cauchyPVExistsAt_of_avoidance
      (continuous_circleMap 0 r).continuousOn (fun _ _ ↦ circleMap_ne_center hr.ne')
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv (continuous_circleMap 0 r).continuousOn
        (fun _ _ ↦ circleMap_ne_center hr.ne')
        ((Complex.continuous_deriv_circleMap 0 r).intervalIntegrable _ _))),
      TauCeti.Contour.windingNumber_circleMap_center_eq_one hr.ne']

private lemma exists_lower_bound_and_circle_windingNumber_of_fderiv_det_ne_zero
    {U : Set ℂ} (hU : IsOpen U) {V : ℂ → ℂ} (hV : ContDiffOn ℝ 1 V U)
    {p : ℂ} (hpU : p ∈ U) (hp0 : V p = 0) (hdet : LinearMap.det (fderiv ℝ V p).toLinearMap ≠ 0) :
    ∃ r₀ > 0, closedBall p r₀ ⊆ U ∧ (∀ z ∈ closedBall p r₀, z ≠ p → V z ≠ 0) ∧
      ∀ r ∈ Ioc 0 r₀, TauCeti.Contour.windingNumber (V ∘ circleMap p r) 0 (2 * Real.pi) 0 =
        if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℂ) else -1 := by
  let L := fderiv ℝ V p; let e : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquivOfDetNeZero hdet
  let c : ℝ := (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1)⁻¹; have hc_pos : 0 < c := by positivity
  have hc_le (v : ℂ) : c * ‖v‖ ≤ ‖L v‖ := by
    have h1 : ‖v‖ ≤ (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1) * ‖L v‖ := calc
      ‖v‖ = ‖e.symm (L v)‖ := congrArg norm (e.symm_apply_apply v).symm
      _ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖L v‖ := (e.symm : ℂ →L[ℝ] ℂ).le_opNorm (L v)
      _ ≤ (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1) * ‖L v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hfd : HasFDerivAt V L p :=
    (((hV p hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨r₁, hr₁, hr₁_bound⟩ :=
    Metric.eventually_nhds_iff.mp (hfd.isLittleO.bound (half_pos hc_pos))
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU p hpU; let r₀ := min (r₁ / 2) (r₂ / 2)
  have hr₀U : closedBall p r₀ ⊆ U := fun z hz ↦ hr₂U (mem_ball.mpr
    ((mem_closedBall.mp hz).trans_lt (by linarith [min_le_right (r₁ / 2) (r₂ / 2)])))
  have hdiff_bound {z : ℂ} (hz : z ∈ closedBall p r₀) : ‖V z - L (z - p)‖ ≤ c / 2 * ‖z - p‖ := by
    simpa [hp0, sub_zero] using hr₁_bound
      ((mem_closedBall.mp hz).trans_lt (by linarith [min_le_left (r₁ / 2) (r₂ / 2)]))
  refine ⟨r₀, by positivity, hr₀U, fun z hz hzp ↦ ?_, fun r hr ↦ ?_⟩
  · have htri : ‖L (z - p)‖ ≤ ‖V z - L (z - p)‖ + ‖V z‖ := by calc
      ‖L (z - p)‖ = ‖(L (z - p) - V z) + V z‖ := by simp
      _ ≤ ‖L (z - p) - V z‖ + ‖V z‖ := norm_add_le _ _
      _ = ‖V z - L (z - p)‖ + ‖V z‖ := by rw [norm_sub_rev]
    have hpos : 0 < c / 2 * ‖z - p‖ :=
      mul_pos (half_pos hc_pos) (norm_pos_iff.mpr (sub_ne_zero.mpr hzp))
    exact norm_ne_zero_iff.mp (by linarith [hc_le (z - p), hdiff_bound hz] : 0 < ‖V z‖).ne'
  · have hmem_ball (θ : ℝ) : circleMap p r θ ∈ closedBall p r₀ := mem_closedBall.mpr (by
      simpa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr.1] using hr.2)
    have hVc_ac : AbsolutelyContinuousOnInterval (V ∘ circleMap p r) 0 (2 * Real.pi) :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (hV.comp ((contDiff_circleMap p r).of_le
        le_top).contDiffOn (fun θ _ ↦ hr₀U (hmem_ball θ)))).absolutelyContinuousOnInterval
    have hL_ac : AbsolutelyContinuousOnInterval (fun θ ↦ L (circleMap 0 r θ)) 0 (2 * Real.pi) :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn ((L.contDiff.comp ((contDiff_circleMap 0 r).of_le
        le_top)).contDiffOn (s := uIcc 0 (2 * Real.pi)))).absolutelyContinuousOnInterval
    rw [hL_ac.windingNumber_eq_of_dist_lt_dist hVc_ac
      (by simpa using congrArg L ((periodic_circleMap 0 r 0).symm))
      (by simpa [Function.comp_def] using congrArg V ((periodic_circleMap p r 0).symm))
      (fun θ _ ↦ by
        have hnorm_eq : ‖circleMap p r θ - p‖ = r := by
          simp [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr.1]
        have hcr := hc_le (circleMap 0 r θ); rw [norm_circleMap_zero, abs_of_pos hr.1] at hcr
        have hdb := hdiff_bound (hmem_ball θ); rw [hnorm_eq] at hdb
        simpa [dist_eq_norm, circleMap_sub_center] using
          hdb.trans_lt ((by nlinarith [hc_pos, hr.1] : c / 2 * r < c * r).trans_le hcr))]
    exact windingNumber_continuousLinearMap_circleMap L hdet hr.1

/-- **Finiteness of nondegenerate equilibria inside a periodic orbit.** -/
theorem finite_zeros_mem_filledHull_sdiff
    {U : Set ℂ} (hU : IsOpen U) (hUconv : Convex ℝ U) {V : ℂ → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {γ : ℝ → ℂ} {τ : ℝ} (hγU : ∀ t, γ t ∈ U) (hne : ∀ t, V (γ t) ≠ 0) (hcontγ : Continuous γ)
    (hnondeg : ∀ p ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ),
      V p = 0 → LinearMap.det (fderiv ℝ V p).toLinearMap ≠ 0) :
    {p ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ) | V p = 0}.Finite := by
  classical
  let C := γ '' uIcc 0 τ; let F := TauCeti.filledHull C; let Z := {p ∈ F \ C | V p = 0}
  have hC_cpt : IsCompact C := isCompact_uIcc.image_of_continuousOn hcontγ.continuousOn
  have hFU : F ⊆ U := filledHull_subset_of_isOpen_of_convex hU hUconv hC_cpt
    ⟨γ 0, 0, left_mem_uIcc, rfl⟩ (by rintro _ ⟨t, _, rfl⟩; exact hγU t)
  have hF_cpt : IsCompact F := Metric.isCompact_of_isClosed_isBounded
    (IsClosed.isClosed_filledHull hC_cpt.isClosed)
    (TauCeti.isBounded_filledHull.mpr hC_cpt.isBounded)
  have hZ_cpt : IsCompact Z := by
    have : Z = Subtype.val '' {p : F | V p.1 = 0} := by
      ext p; simp only [Z, mem_ofPred_eq, mem_image, Subtype.exists]
      exact ⟨fun ⟨⟨hF, _⟩, h0⟩ ↦ ⟨p, hF, h0, rfl⟩,
        fun ⟨p, hF, h0, heq⟩ ↦ heq ▸ ⟨⟨hF, by rintro ⟨t, _, rfl⟩; exact hne t h0⟩, h0⟩⟩
    rw [this]; have : CompactSpace F := isCompact_iff_compactSpace.mp hF_cpt
    exact (isClosed_eq (hV.continuousOn.comp_continuous continuous_subtype_val (fun p ↦ hFU p.2))
      continuous_const).isCompact.image continuous_subtype_val
  have hball : ∀ p ∈ Z, ∃ r > 0, ball p r ∩ Z ⊆ {p} := fun p hpZ ↦ by
    obtain ⟨r, hr, _, huniq, -⟩ := exists_lower_bound_and_circle_windingNumber_of_fderiv_det_ne_zero
      hU (hV.of_le (by norm_num)) (hFU hpZ.1.1) hpZ.2 (hnondeg p hpZ.1 hpZ.2)
    exact ⟨r, hr, fun q ⟨hqb, hqZ⟩ ↦
      by_contra fun hqp ↦ huniq q (ball_subset_closedBall hqb) hqp hqZ.2⟩
  choose r hr hball_sub using hball
  obtain ⟨t, ht⟩ := hZ_cpt.elim_finite_subcover (fun p : Z ↦ ball p.1 (r p.1 p.2))
    (fun _ ↦ isOpen_ball) (fun p hpZ ↦ mem_iUnion.mpr ⟨⟨p, hpZ⟩, mem_ball_self (hr p hpZ)⟩)
  refine (t.image Subtype.val).finite_toSet.subset (fun p hpZ ↦ ?_)
  obtain ⟨q, hqt, hqb⟩ := mem_iUnion₂.mp (ht hpZ)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqt, (hball_sub q.1 q.2 ⟨hqb, hpZ⟩).symm⟩)

private lemma closed_log_deriv_form_curl_zero {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {V : ℂ → ℂ} (hV : ContDiffOn ℝ 2 V U₀) :
    let U_punct := {z ∈ U₀ | V z ≠ 0}; let P : ℂ → ℝ := fun z ↦ (fderiv ℝ V z 1 / V z).im
    let Q : ℂ → ℝ := fun z ↦ (fderiv ℝ V z Complex.I / V z).im
    IsOpen U_punct ∧ ContDiffOn ℝ 1 P U_punct ∧ ContDiffOn ℝ 1 Q U_punct ∧
      (∀ z ∈ U_punct, TauCeti.Green.curl P Q z = 0) ∧
      ∀ {η : ℝ → ℂ} {a b : ℝ}, a < b → ContDiff ℝ 1 η → η a = η b → η '' uIcc a b ⊆ U_punct →
        (∫ t in a..b, TauCeti.Green.circulationFun P Q η t) =
          2 * Real.pi * (TauCeti.Contour.windingNumber (V ∘ η) a b 0).re := by
  intro U_punct P Q
  have hUp_open : IsOpen U_punct := isOpen_iff_mem_nhds.mpr fun z ⟨hzU, hz0⟩ ↦ Filter.inter_mem
    (hU₀.mem_nhds hzU) (((hV z hzU).contDiffAt (hU₀.mem_nhds hzU)).continuousAt.eventually_ne hz0)
  have hV_c1 : ContDiffOn ℝ 1 V U_punct := (hV.of_le (by norm_num)).mono fun _ hz ↦ hz.1
  have hform_c1 (v : ℂ) : ContDiffOn ℝ 1 (fun z ↦ (fderiv ℝ V z v / V z).im) U_punct := by
    rw [show (fun z ↦ (fderiv ℝ V z v / V z).im) = fun z ↦ (fderiv ℝ V z v * (V z)⁻¹).im from
      funext fun z ↦ by rw [div_eq_mul_inv]]
    exact Complex.imCLM.contDiff.comp_contDiffOn
      ((((ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn (hV.fderiv_of_isOpen hU₀
        (by norm_num))).mono fun _ (hz : _ ∈ U_punct) ↦ hz.1).mul
        (hV_c1.inv fun _ (hz : _ ∈ U_punct) ↦ hz.2))
  have hP_c1 : ContDiffOn ℝ 1 P U_punct := hform_c1 1
  have hQ_c1 : ContDiffOn ℝ 1 Q U_punct := hform_c1 Complex.I
  have hcurl : ∀ z ∈ U_punct, TauCeti.Green.curl P Q z = 0 := fun z ⟨hzU, hz0⟩ ↦ by
    have hVat : ContDiffAt ℝ 2 V z := (hV z hzU).contDiffAt (hU₀.mem_nhds hzU)
    have hFat := ((hVat.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hVat1 := (hVat.differentiableAt two_ne_zero).hasFDerivAt
    have hQ_re : HasDerivAt (fun x : ℝ ↦ Q ⟨x, z.im⟩) (((fderiv ℝ (fderiv ℝ V) z 1 Complex.I * V z -
        fderiv ℝ V z Complex.I * fderiv ℝ V z 1) / V z ^ 2)).im z.re := by
      have hnum : HasDerivAt (fun x : ℝ ↦ fderiv ℝ V ⟨x, z.im⟩ Complex.I)
          (fderiv ℝ (fderiv ℝ V) z 1 Complex.I) z.re := by simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z hFat).hasDerivAt_re_slice
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re
        (hnum.fun_div hVat1.hasDerivAt_re_slice hz0) using 1 <;> first | ext x; rfl | rfl
    have hP_im : HasDerivAt (fun y : ℝ ↦ P ⟨z.re, y⟩) (((fderiv ℝ (fderiv ℝ V) z Complex.I 1 * V z -
        fderiv ℝ V z 1 * fderiv ℝ V z Complex.I) / V z ^ 2)).im z.im := by
      have hnum : HasDerivAt (fun y : ℝ ↦ fderiv ℝ V ⟨z.re, y⟩ 1)
          (fderiv ℝ (fderiv ℝ V) z Complex.I 1) z.im := by simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z hFat).hasDerivAt_im_slice
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im
        (hnum.fun_div hVat1.hasDerivAt_im_slice hz0) using 1 <;> first | ext y; rfl | rfl
    rw [TauCeti.Green.curl_eq_deriv_slices (((hP_c1 z ⟨hzU, hz0⟩).contDiffAt
      (hUp_open.mem_nhds ⟨hzU, hz0⟩)).differentiableAt one_ne_zero) (((hQ_c1 z
        ⟨hzU, hz0⟩).contDiffAt (hUp_open.mem_nhds ⟨hzU, hz0⟩)).differentiableAt one_ne_zero),
      hQ_re.deriv, hP_im.deriv, (hVat.isSymmSndFDerivAt (by simp)).eq 1 Complex.I,
      mul_comm (fderiv ℝ V z Complex.I) (fderiv ℝ V z 1), sub_self]
  refine ⟨hUp_open, hP_c1, hQ_c1, hcurl, fun {η a b} _ hη hclosed htrace ↦ ?_⟩
  have hVη_ac : AbsolutelyContinuousOnInterval (V ∘ η) a b := (TauCeti.IsPiecewiseC1On.of_contDiffOn
    (hV_c1.comp hη.contDiffOn (fun t ht ↦ htrace ⟨t, ht, rfl⟩))).absolutelyContinuousOnInterval
  have hVη_off : (0 : ℂ) ∉ (V ∘ η) '' uIcc a b :=
    fun ⟨t, ht, ht0⟩ ↦ (htrace ⟨t, ht, rfl⟩).2 ht0
  have hint_eq : (∫ t in a..b, TauCeti.Green.circulationFun P Q η t) =
      (∫ t in a..b, (V (η t))⁻¹ * deriv (V ∘ η) t).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
      (by simpa using hVη_ac.intervalIntegrable_inv_sub_mul_deriv hVη_off)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hη_mem := htrace ⟨t, ht, rfl⟩
    have hcomp := (((hV (η t) hη_mem.1).contDiffAt (hU₀.mem_nhds hη_mem.1)).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hη.differentiable one_ne_zero) t).hasDerivAt
    have hlin : fderiv ℝ V (η t) (deriv η t) =
        (deriv η t).re • fderiv ℝ V (η t) 1 + (deriv η t).im • fderiv ℝ V (η t) Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (deriv η t)]
      rw [show (↑(deriv η t).re : ℂ) = (deriv η t).re • (1 : ℂ) by simp [Complex.real_smul],
        show (↑(deriv η t).im : ℂ) * Complex.I = (deriv η t).im • Complex.I by
          simp [Complex.real_smul], map_add, map_smul, map_smul]
    have h_im_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp
    change TauCeti.Green.circulationFun P Q η t = ((V (η t))⁻¹ * deriv (V ∘ η) t).im
    rw [hcomp.deriv, show (V (η t))⁻¹ * fderiv ℝ V (η t) (deriv η t) =
      ↑(deriv η t).re * (fderiv ℝ V (η t) 1 * (V (η t))⁻¹) +
        ↑(deriv η t).im * (fderiv ℝ V (η t) Complex.I * (V (η t))⁻¹) by
      rw [hlin, Complex.real_smul, Complex.real_smul]; ring, Complex.add_im, h_im_mul, h_im_mul,
      TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply]
    simp only [P, Q, div_eq_mul_inv]; ring
  obtain ⟨n, hn⟩ := hVη_ac.exists_int_windingNumber (by simp [hclosed]) hVη_off
  have hmul : ∫ t in a..b, (V (η t))⁻¹ * deriv (V ∘ η) t =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber (V ∘ η) a b 0 := by
    have := congrArg (2 * (Real.pi : ℂ) * Complex.I * ·) (hVη_ac.windingNumber_eq_integral hVη_off)
    rw [← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul] at this
    simpa [sub_zero] using this.symm
  rw [hint_eq, hmul, hn]; simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat]; ring

/-- **Poincaré–Hopf Index Sum Theorem for Periodic Orbits:** for a `C²` vector field `V` on open
convex `U ⊆ ℂ` and simple closed `τ`-periodic solution `γ` with nondegenerate interior zeros,
`Z := {p ∈ filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ) | V p = 0}` is finite with index sum `1`. -/
theorem poincare_index_sum_periodicOrbit
    {U : Set ℂ} (hU : IsOpen U) (hUconv : Convex ℝ U) {V : ℂ → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hγU : ∀ t, γ t ∈ U) (hper : Function.Periodic γ τ) (hinj : InjOn γ (Ico 0 τ))
    (hne : ∀ t, V (γ t) ≠ 0)
    (hnondeg : ∀ p ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ),
      V p = 0 → LinearMap.det (fderiv ℝ V p).toLinearMap ≠ 0) :
    let Z := {p ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ) | V p = 0}
    ∃ hZ : Z.Finite, ∑ p ∈ hZ.toFinset,
      (if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℤ) else -1) = 1 := by
  classical
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hγ_c1 : ContDiff ℝ 1 γ := (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr ⟨fun t ↦
    (hsol t).differentiableAt, (funext fun t ↦ (hsol t).deriv) ▸
      hV.continuousOn.comp_continuous hγ_cont hγU⟩
  have hZ : {p ∈ TauCeti.filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ) | V p = 0}.Finite :=
    finite_zeros_mem_filledHull_sdiff hU hUconv hV hγU hne hγ_cont hnondeg
  refine ⟨hZ, ?_⟩
  let C := γ '' uIcc 0 τ; let F := TauCeti.filledHull C; let Z_fin := hZ.toFinset
  have hC_cpt : IsCompact C := isCompact_uIcc.image_of_continuousOn hγ_cont.continuousOn
  have hFU : F ⊆ U := filledHull_subset_of_isOpen_of_convex hU hUconv hC_cpt
    ⟨γ 0, 0, left_mem_uIcc, rfl⟩ (by rintro _ ⟨t, _, rfl⟩; exact hγU t)
  have hball_rad : ∀ p ∈ Z_fin, ∃ r₀ > 0, closedBall p r₀ ⊆ F \ C ∧ closedBall p r₀ ⊆ U ∧
      (∀ z ∈ closedBall p r₀, z ≠ p → V z ≠ 0) ∧
      ∀ r ∈ Ioc 0 r₀, TauCeti.Contour.windingNumber (V ∘ circleMap p r) 0 (2 * Real.pi) 0 =
        if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℂ) else -1 := fun p hp ↦ by
    have hpZ := hZ.mem_toFinset.mp hp
    obtain ⟨r₁, _, hr₁Ω⟩ := Metric.isOpen_iff.mp (IsClosed.isOpen_filledHull_sdiff hC_cpt.isClosed)
      p hpZ.1
    obtain ⟨r₂, _, hr₂U, huniq, hwind⟩ :=
      exists_lower_bound_and_circle_windingNumber_of_fderiv_det_ne_zero hU (hV.of_le (by norm_num))
        (hFU hpZ.1.1) hpZ.2 (hnondeg p hpZ.1 hpZ.2)
    exact ⟨min (r₁ / 2) r₂, by positivity, fun z hz ↦ hr₁Ω (mem_ball.mpr
      ((mem_closedBall.mp hz).trans_lt (by linarith [min_le_left (r₁ / 2) r₂]))),
      fun z hz ↦ hr₂U ((mem_closedBall.mp hz).trans (min_le_right _ _)),
      fun z hz ↦ huniq z ((mem_closedBall.mp hz).trans (min_le_right _ _)),
      fun r hr ↦ hwind r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩
  let rad : ℂ → ℝ := fun p ↦ if hp : p ∈ Z_fin then (hball_rad p hp).choose else 1
  have hrad_pos (p : ℂ) : 0 < rad p := by
    by_cases hp : p ∈ Z_fin
    · simpa [rad, hp] using (hball_rad p hp).choose_spec.1
    · simp [rad, hp]
  let R₀ := if hneZ : Z_fin.Nonempty then Z_fin.inf' hneZ rad else 1
  let Rsep := if hneD : Z_fin.offDiag.Nonempty then
    Z_fin.offDiag.inf' hneD (fun pq ↦ dist pq.1 pq.2 / 3) else 1
  have hR₀ : 0 < R₀ := by
    by_cases hneZ : Z_fin.Nonempty
    · simpa [R₀, hneZ, Finset.lt_inf'_iff] using fun p _ ↦ hrad_pos p
    · simp [R₀, hneZ]
  have hRsep : 0 < Rsep := by
    by_cases hneD : Z_fin.offDiag.Nonempty
    · simp only [Rsep, hneD, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_offDiag]
      exact fun pq hpq ↦ div_pos (dist_pos.mpr hpq.2.2) (by norm_num)
    · simp [Rsep, hneD]
  let r := min R₀ Rsep; have hr_pos : 0 < r := lt_min hR₀ hRsep
  have hr_le {p : ℂ} (hp : p ∈ Z_fin) : r ≤ rad p := (min_le_left _ _).trans (by
    have hneZ : Z_fin.Nonempty := ⟨p, hp⟩
    simp only [R₀, hneZ, ↓reduceDIte]; exact Finset.inf'_le rad hp)
  have hr_sep {p q : ℂ} (hp : p ∈ Z_fin) (hq : q ∈ Z_fin) (hpq : p ≠ q) : r < dist q p := by
    have hmem : (q, p) ∈ Z_fin.offDiag := Finset.mem_offDiag.mpr ⟨hq, hp, hpq.symm⟩
    have hneD : Z_fin.offDiag.Nonempty := ⟨(q, p), hmem⟩
    have hle : Rsep ≤ dist q p / 3 := by
      simp only [Rsep, hneD, ↓reduceDIte]
      exact Finset.inf'_le (fun x : ℂ × ℂ ↦ dist x.1 x.2 / 3) hmem
    linarith [min_le_right R₀ Rsep, dist_pos.mpr hpq.symm]
  obtain ⟨hUp_open, hP_c1, hQ_c1, hcurl, hcirc_eval⟩ := closed_log_deriv_form_curl_zero hU hV
  let U_punct := {z ∈ U | V z ≠ 0}; let s : Finset (Option ℂ) := insert none (Z_fin.image some)
  let P : ℂ → ℝ := fun z ↦ (fderiv ℝ V z 1 / V z).im
  let Q : ℂ → ℝ := fun z ↦ (fderiv ℝ V z Complex.I / V z).im
  let jsign : ℤ := TauCeti.Contour.jordanSign γ 0 τ
  have hac_γ : AbsolutelyContinuousOnInterval γ 0 τ := (TauCeti.IsPiecewiseC1On.of_contDiffOn
    (hγ_c1.contDiffOn (s := uIcc 0 τ))).absolutelyContinuousOnInterval
  have hclosed_γ : γ 0 = γ τ := by simpa using (hper 0).symm
  have hjsign_sq : (jsign : ℂ) * jsign = 1 := by
    rcases hac_γ.jordanSign_eq_one_or_neg_one hτ hclosed_γ hinj with h | h <;> simp [jsign, h]
  have hgreen := TauCeti.Green.green_ac_winding_sum (s := s)
    (γ := fun o ↦ Option.rec γ (fun p ↦ circleMap p r) o) (a := fun _ ↦ 0)
    (b := fun o ↦ Option.rec τ (fun _ ↦ 2 * Real.pi) o)
    (w := fun o ↦ Option.rec jsign (fun _ ↦ -1) o) (U := U_punct) (P := P) (Q := Q)
    (fun i _ ↦ Option.casesOn i hτ (fun _ ↦ Real.two_pi_pos))
    (fun i _ ↦ Option.casesOn i hac_γ (fun p ↦ (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (((contDiff_circleMap p r).of_le le_top).contDiffOn
        (s := uIcc 0 (2 * Real.pi)))).absolutelyContinuousOnInterval))
    (fun i _ ↦ Option.casesOn i hclosed_γ (fun p ↦ by simpa using (periodic_circleMap p r 0).symm))
    hUp_open (fun i hi ↦ by
      cases i with
      | none => rintro z ⟨t, _, rfl⟩; exact ⟨hγU t, hne t⟩
      | some p =>
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (Finset.mem_of_mem_insert_of_ne hi (by simp))
        obtain rfl := Option.some.inj hqp; have hspec := (hball_rad q hq).choose_spec
        have hle : r ≤ (hball_rad q hq).choose := by simpa [rad, hq] using hr_le hq
        rintro z ⟨θ, _, rfl⟩
        have hmem : circleMap q r θ ∈ closedBall q (hball_rad q hq).choose := mem_closedBall.mpr
          (by simpa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hr_pos] using hle)
        exact ⟨hspec.2.2.1 hmem, hspec.2.2.2.1 _ hmem (circleMap_ne_center hr_pos.ne')⟩)
    hP_c1 hQ_c1 (fun z hz ↦ by
      rw [Finset.sum_insert (by simp : (none : Option ℂ) ∉ Z_fin.image some),
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; dsimp only
      by_cases hzF : z ∈ F
      · have hzV : V z = 0 := by_contra fun hne0 ↦ hz ⟨hFU hzF, hne0⟩
        have hzC : z ∉ C := by rintro ⟨t, _, rfl⟩; exact hne t hzV
        have hzZ : z ∈ Z_fin := hZ.mem_toFinset.mpr ⟨⟨hzF, hzC⟩, hzV⟩
        rw [hac_γ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hτ hclosed_γ hinj ⟨hzF, hzC⟩,
          Finset.sum_eq_single z (fun p hp hpz ↦ by
            rw [TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr_pos.le
              (hr_sep hp hzZ hpz), mul_zero]) (fun h ↦ absurd hzZ h),
          TauCeti.Contour.windingNumber_circleMap_center_eq_one hr_pos.ne', mul_one]
        linear_combination hjsign_sq
      · rw [hac_γ.windingNumber_eq_zero_of_notMem_filledHull hclosed_γ hzF, mul_zero, zero_add,
          Finset.sum_eq_zero fun p hp ↦ by
            have hdist : r < dist z p := by_contra fun hle ↦ hzF
              ((hball_rad p hp).choose_spec.2.1 (mem_closedBall.mpr ((not_lt.mp hle).trans
                (by simpa [rad, hp] using hr_le hp)))).1
            rw [TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr_pos.le hdist,
              mul_zero]])
  have hRHS_zero : ∫ z in U_punct, (∑ i ∈ s, ((Option.rec jsign (fun _ ↦ -1) i : ℤ) : ℝ) *
      TauCeti.Green.windingWeight (Option.rec γ (fun p ↦ circleMap p r) i) 0
        (Option.rec τ (fun _ ↦ 2 * Real.pi) i) z) * TauCeti.Green.curl P Q z = 0 := by
    rw [setIntegral_congr_fun hUp_open.measurableSet (fun z hz ↦ by rw [hcurl z hz, mul_zero])]
    simp
  have hLHS_zero := hgreen.2.2.trans hRHS_zero
  rw [Finset.sum_insert (by simp : (none : Option ℂ) ∉ Z_fin.image some),
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at hLHS_zero
  have hγ_int : ∫ t in (0 : ℝ)..τ, TauCeti.Green.circulationFun P Q γ t = 2 * Real.pi * jsign := by
    rw [hcirc_eval hτ hγ_c1 hclosed_γ (fun z ⟨t, _, hz⟩ ↦ hz ▸ ⟨hγU t, hne t⟩)]
    have hVγ : V ∘ γ = deriv γ := funext fun t ↦ (hsol t).deriv.symm
    rw [hVγ, hopf_umlaufsatz_windingNumber hτ hγ_c1 hper hinj (fun t ↦ hVγ ▸ hne t)
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (hVγ ▸ (hV.of_le (by norm_num)).comp
        hγ_c1.contDiffOn (fun t _ ↦ hγU t)))]; simp [jsign]
  have hcircle_int : ∀ p ∈ Z_fin,
      ∫ t in (0 : ℝ)..(2 * Real.pi), TauCeti.Green.circulationFun P Q (circleMap p r) t =
        2 * Real.pi * if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℝ) else -1 := by
    intro p hp; have hspec := (hball_rad p hp).choose_spec
    have hrp : r ≤ (hball_rad p hp).choose := by simpa [rad, hp] using hr_le hp
    have hmem_ball (θ : ℝ) : circleMap p r θ ∈ closedBall p (hball_rad p hp).choose :=
      mem_closedBall.mpr (by simpa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
        (abs_of_pos hr_pos)] using hrp)
    rw [hcirc_eval Real.two_pi_pos ((contDiff_circleMap p r).of_le le_top)
      (by simpa using (periodic_circleMap p r 0).symm)
      (fun z ⟨θ, _, hz⟩ ↦ hz ▸ ⟨hspec.2.2.1 (hmem_ball θ),
        hspec.2.2.2.1 _ (hmem_ball θ) (circleMap_ne_center hr_pos.ne')⟩),
      hspec.2.2.2.2 r ⟨hr_pos, hrp⟩]; split_ifs <;> simp
  have hσ_r : (jsign : ℝ) * jsign = 1 := by exact_mod_cast congrArg Complex.re hjsign_sq
  have hdiv : 2 * Real.pi * ((jsign : ℝ) * jsign - ∑ p ∈ Z_fin,
      if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℝ) else -1) = 0 := by
    dsimp only at hLHS_zero
    rw [hγ_int, Finset.sum_congr rfl (fun p hp ↦ by rw [hcircle_int p hp])] at hLHS_zero
    rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    calc 2 * Real.pi * ((jsign : ℝ) * jsign) + ∑ p ∈ Z_fin, -(2 * Real.pi *
          if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℝ) else -1)
        = (jsign : ℝ) * (2 * Real.pi * jsign) + ∑ p ∈ Z_fin, ((Int.cast (-1 : ℤ) : ℝ) *
            (2 * Real.pi * if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap
              then (1 : ℝ) else -1)) := by
          congr 1; · ring
          · exact Finset.sum_congr rfl (fun p _ ↦ by
              simp only [Int.cast_neg, Int.cast_one]; split_ifs <;> ring)
      _ = 0 := hLHS_zero
  have hsum_real : (∑ p ∈ Z_fin, (if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap
      then (1 : ℝ) else -1)) = 1 := by
    rcases mul_eq_zero.mp hdiv with h2pi | hdiff0
    · linarith [Real.two_pi_pos]
    · linarith
  exact_mod_cast (by simpa using hsum_real : ((∑ p ∈ Z_fin,
    if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℤ) else -1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ))

/-- **Saddle Exclusion Theorem in `ℂ`.** -/
theorem no_periodicOrbit_of_all_equilibria_saddle_complex
    {U : Set ℂ} (hU : IsOpen U) (hUconv : Convex ℝ U) {V : ℂ → ℂ} (hV : ContDiffOn ℝ 2 V U)
    (hsaddle : ∀ p ∈ U, V p = 0 → LinearMap.det (fderiv ℝ V p).toLinearMap < 0)
    {γ : ℝ → ℂ} (hγU : ∀ t, γ t ∈ U) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    False := by
  obtain ⟨τ, hτ, hτ_per, hinj, hne⟩ :=
    periodicOrbit_minimalPeriod hU (hV.of_le (by norm_num)) hγU hsol hT hper hnonconst
  have hFU : TauCeti.filledHull (γ '' uIcc 0 τ) ⊆ U := filledHull_subset_of_isOpen_of_convex hU
    hUconv (isCompact_uIcc.image_of_continuousOn
      (continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt).continuousOn)
    ⟨γ 0, 0, left_mem_uIcc, rfl⟩ (by rintro _ ⟨t, _, rfl⟩; exact hγU t)
  obtain ⟨hZ, hsum⟩ := poincare_index_sum_periodicOrbit hU hUconv hV hτ hsol hγU hτ_per hinj hne
    (fun p hp hp0 ↦ (hsaddle p (hFU hp.1) hp0).ne)
  have hsum_neg : ∑ p ∈ hZ.toFinset,
      (if 0 < LinearMap.det (fderiv ℝ V p).toLinearMap then (1 : ℤ) else -1) =
      -(hZ.toFinset.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun p hp ↦ ite_eq_right_iff.mpr fun hpos ↦ False.elim
      (lt_asymm hpos (hsaddle p (hFU (hZ.mem_toFinset.mp hp).1.1) (hZ.mem_toFinset.mp hp).2)))]
    simp
  rw [hsum_neg] at hsum; omega

/-- **Saddle Exclusion on a 2D Invariant Affine Slice.** -/
theorem no_periodicOrbit_of_all_equilibria_saddle_slice2D
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) {S : Submodule ℝ E}
    (hS : Module.finrank ℝ S = 2) {V : E → E} (hV : ContDiffOn ℝ 2 V W) (hVS : ∀ x ∈ W, V x ∈ S)
    {γ : ℝ → E} (hγW : ∀ t, γ t ∈ W) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    (hsaddle : ∀ p ∈ W, p - γ 0 ∈ S → V p = 0 →
      ∀ (hinv : ∀ v ∈ S, fderiv ℝ V p v ∈ S),
        LinearMap.det ((fderiv ℝ V p).toLinearMap.restrict hinv) < 0) : False := by
  have : Module.Finite ℝ S := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, π, τ, hτ, _, _, _, hπ_eq, _, _, hγc_per, _, _, hγc_deriv⟩ :=
    exists_planar_projection_subspace2D hW (V := V) hS (hV.of_le (by norm_num)) hVS
      hγW hsol hT hper hnonconst
  let Φ : ℂ →ᵃ[ℝ] E := AffineMap.const ℝ ℂ (γ 0) +
    (S.subtypeL.comp (e.symm : ℂ →L[ℝ] S)).toAffineMap
  let Vc : ℂ → ℂ := fun z ↦ π (V (Φ z))
  have hΦ_c : ContDiff ℝ 2 Φ :=
    contDiff_const.add ((S.subtypeL.comp (e.symm : ℂ →L[ℝ] S)).contDiff)
  have hVc_saddle : ∀ z ∈ Φ ⁻¹' W, Vc z = 0 → LinearMap.det (fderiv ℝ Vc z).toLinearMap < 0 := by
    intro z hzW hz0
    have hVΦ0 : V (Φ z) = 0 := by
      change π (⟨V (Φ z), hVS _ hzW⟩ : S) = 0 at hz0; rw [hπ_eq] at hz0
      exact congrArg Subtype.val (e.injective (hz0.trans e.map_zero.symm))
    have hsub_mem : Φ z - γ 0 ∈ S := by
      change (γ 0 + ((e.symm z : S) : E)) - γ 0 ∈ S; rw [add_sub_cancel_left]; exact (e.symm z).2
    have hVp_diff : DifferentiableAt ℝ V (Φ z) :=
      ((hV (Φ z) hzW).contDiffAt (hW.mem_nhds hzW)).differentiableAt two_ne_zero
    have hinv : ∀ v ∈ S, fderiv ℝ V (Φ z) v ∈ S := fun v _ ↦
      fderiv_mem_submodule_of_mapsTo hW hVS hzW hVp_diff v
    have hfd_Vc : HasFDerivAt Vc (π.comp ((fderiv ℝ V (Φ z)).comp
        (S.subtypeL.comp (e.symm : ℂ →L[ℝ] S)))) z := by
      convert (π.hasFDerivAt.comp (Φ z) hVp_diff.hasFDerivAt).comp z
        (((S.subtypeL.comp (e.symm : ℂ →L[ℝ] S)).hasFDerivAt).const_add (γ 0)) using 1 <;> rfl
    have hconj_eq : (fderiv ℝ Vc z).toLinearMap = (e.toLinearEquiv : S →ₗ[ℝ] ℂ) ∘ₗ
        ((fderiv ℝ V (Φ z)).toLinearMap.restrict hinv) ∘ₗ (e.toLinearEquiv.symm : ℂ →ₗ[ℝ] S) := by
      ext w; rw [hfd_Vc.fderiv]
      change π (fderiv ℝ V (Φ z) ((e.symm w : S) : E)) =
        e (((fderiv ℝ V (Φ z)).toLinearMap.restrict hinv) (e.symm w))
      have hmem := hinv ((e.symm w : S) : E) (e.symm w).2
      change π (⟨fderiv ℝ V (Φ z) ((e.symm w : S) : E), hmem⟩ : S) = _; rw [hπ_eq]; rfl
    rw [hconj_eq, LinearMap.det_conj]; exact hsaddle (Φ z) hzW hsub_mem hVΦ0 hinv
  let γc : ℝ → ℂ := fun t ↦ π (γ t - γ 0)
  have hΦ_γc (t : ℝ) : Φ (γc t) = γ t := by
    have horb : γ t - γ 0 ∈ S := orbit_sub_mem_submodule hsol (fun s ↦ hVS _ (hγW s)) t
    change γ 0 + ((e.symm (π (⟨γ t - γ 0, horb⟩ : S)) : S) : E) = γ t
    rw [hπ_eq, e.symm_apply_apply]; simp
  exact no_periodicOrbit_of_all_equilibria_saddle_complex (hW.preimage hΦ_c.continuous)
    (hWconv.affine_preimage Φ) (π.contDiff.comp_contDiffOn (hV.comp hΦ_c.contDiffOn fun _ h ↦ h))
    hVc_saddle (fun t ↦ show Φ (γc t) ∈ W by rw [hΦ_γc]; exact hγW t)
    (fun t ↦ show HasDerivAt γc (Vc (γc t)) t by
      rw [show Vc (γc t) = π (V (γ t)) by simp [Vc, hΦ_γc]]; exact hγc_deriv t)
    hτ hγc_per (let ⟨t₁, t₂, h12⟩ := hnonconst
      ⟨t₁, t₂, fun heq ↦ h12 (by rw [← hΦ_γc t₁, heq, hΦ_γc t₂])⟩)

/-- **Saddle Exclusion on a 2D Invariant Subspace.** -/
theorem no_periodicOrbit_of_all_equilibria_saddle_subspace2D {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) {S : Submodule ℝ E}
    (hS : Module.finrank ℝ S = 2) {V : E → E} (hV : ContDiffOn ℝ 2 V W) (hVS : ∀ x ∈ W, V x ∈ S)
    (hsaddle : ∀ p ∈ W, V p = 0 → ∀ (hinv : ∀ v ∈ S, fderiv ℝ V p v ∈ S),
      LinearMap.det ((fderiv ℝ V p).toLinearMap.restrict hinv) < 0)
    {γ : ℝ → E} (hγW : ∀ t, γ t ∈ W) (hsol : ∀ t, HasDerivAt γ (V (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) :
    False := no_periodicOrbit_of_all_equilibria_saddle_slice2D hW hWconv hS hV hVS hγW hsol hT hper
  hnonconst (fun p hp _ hp0 hinv ↦ hsaddle p hp hp0 hinv)
end PoincareHopf

/-! ### 5. Benchmark Witnesses -/

section Benchmarks
/-- **Benchmark 1 (Harmonic Oscillator):** `windingNumber (deriv (exp (I * t))) 0 (2 * π) 0 = 1`. -/
theorem harmonicOscillator_windingNumber_deriv :
    TauCeti.Contour.windingNumber (deriv fun t : ℝ ↦ Complex.exp (Complex.I * t))
      0 (2 * Real.pi) 0 = 1 := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hγ : ContDiff ℝ 2 γ :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    dsimp [γ]; rw [Complex.ofReal_add, mul_add, Complex.exp_add, h2pi, mul_one]
  have hinj : InjOn γ (Ico 0 (2 * Real.pi)) := fun s hs t ht heq ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hk_real : s = t + (k : ℝ) * (2 * Real.pi) := by
      have hdiv := congrArg (· / Complex.I) hk
      simp only [add_div, mul_div_cancel_left₀ _ Complex.I_ne_zero] at hdiv
      simpa [mul_assoc, Complex.I_ne_zero] using congrArg Complex.re hdiv
    have hk0 : k = 0 := by
      have h1 : k ≤ 0 := by_contra fun hlt ↦ by
        have : (1 : ℝ) ≤ k := by exact_mod_cast not_le.mp hlt
        nlinarith [hk_real, hs.2, ht.1, Real.two_pi_pos]
      have h2 : 0 ≤ k := by_contra fun hlt ↦ by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
        nlinarith [hk_real, hs.1, ht.2, Real.two_pi_pos]
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real; exact hk_real
  have hne : ∀ t, deriv γ t ≠ 0 := fun t ↦ by
    rw [(by simpa [γ, mul_comm] using ((Complex.ofRealCLM.hasDerivAt
      (x := t)).const_mul Complex.I).cexp : HasDerivAt γ (Complex.I * γ t) t).deriv]
    exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  rw [hopf_umlaufsatz_windingNumber_of_contDiff Real.two_pi_pos hγ hper hinj hne,
    show TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) = 1 from by
      rw [show γ = circleMap 0 1 from funext fun t ↦ by
        simp [γ, circleMap_zero, mul_comm Complex.I]]
      exact TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero, Int.cast_one]

/-- **Benchmark 2 (Linear Saddle on `ℂ`).** -/
theorem linearSaddle_complex_no_periodicOrbit {γ : ℝ → ℂ}
    (hsol : ∀ t, HasDerivAt γ (starRingEnd ℂ (γ t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) : False := by
  refine no_periodicOrbit_of_all_equilibria_saddle_complex isOpen_univ convex_univ
    (V := starRingEnd ℂ) Complex.conjCLE.contDiff.contDiffOn (fun p _ _ ↦ ?_)
    (fun _ ↦ trivial) hsol hT hper hnonconst
  rw [show (fderiv ℝ (starRingEnd ℂ) p).toLinearMap = Complex.conjAe.toLinearEquiv.toLinearMap from
    LinearMap.ext fun z ↦ congrArg (· z) Complex.conjCLE.fderiv, Complex.det_conjAe]; norm_num

/-- **Benchmark 3 (Linear Saddle on `Fin 2 → ℝ`).** -/
theorem linearSaddle_finTwo_no_periodicOrbit {γ : ℝ → (Fin 2 → ℝ)}
    (hsol : ∀ t, HasDerivAt γ (![γ t 0, -γ t 1]) t) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hnonconst : ∃ t₁ t₂, γ t₁ ≠ γ t₂) : False := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ![x 0, -x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  refine no_periodicOrbit_of_all_equilibria_saddle_subspace2D isOpen_univ convex_univ
    (S := ⊤) (by simp) (V := L) L.contDiff.contDiffOn (fun _ _ ↦ Submodule.mem_top)
    (fun p _ _ hinv ↦ ?_) (fun _ ↦ trivial) hsol hT hper hnonconst
  let e : (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 2 → ℝ) := Submodule.topEquiv
  have hconj : ((fderiv ℝ (L : (Fin 2 → ℝ) → (Fin 2 → ℝ)) p).toLinearMap.restrict hinv) =
      (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] _) ∘ₗ L.toLinearMap ∘ₗ
        (e.symm.symm : (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 2 → ℝ)) := by ext ⟨x, _⟩ i; simp [e]
  rw [hconj, LinearMap.det_conj L.toLinearMap e.symm,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]; simp [L]
end Benchmarks
end PaperLib.Dynamics.PlanarODE
