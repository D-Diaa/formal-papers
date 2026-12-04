/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerCao.Defs
public import PaperLib.Analysis.PDE.Chemotaxis.InitialApprox
public import PaperLib.Analysis.PDE.Chemotaxis.NeumannGreenPairing

import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey

/-!
# Scalar-Duality Neumann Heat Duhamel Bounds and Morrey Supremum Control

This module establishes the scalar-duality homogeneous Neumann heat-semigroup Duhamel estimates and
the Morrey `W^{1,q}(Ω) ↪ C⁰(closure Ω)` (`q > n`) supremum bound on smooth bounded connected
Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **`L^∞(Ω)` divergence-forcing and `L^q(Ω)` gradient scalar-forcing bounds**: testing the
   compact-subinterval Duhamel identity against approximate tent functions
   `max 0 (r - dist · x₀)` (`r → 0⁺`) and `-divVec Ξ` (`Ξ ∈ 𝓓(Ω, ℝⁿ)`) combined with the
   Winkler–Cao dispersive estimates yields quantitative short-time and horizon-independent bounds
   on `sup_{closure Ω} |w(·, t)|` and `‖∇w(·, t)‖_{L^q}`.
2. **Uniform Morrey `W^{1,q} → C⁰` bound**: for `q > n`, every `v ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)`
   satisfies `|v(x)| ≤ C_mor * (domainW1pENorm Ω (ENNReal.ofReal q) v).toReal` on `closure Ω`.

## Main results

* `PaperLib.Analysis.PDE.linf_duhamel_div_forcing_bound`: `L^∞(closure Ω)` Duhamel bound for
  parabolic Neumann equations with divergence + scalar forcing (`W ∈ L^q`, `q > n`).
* `PaperLib.Analysis.PDE.lq_grad_duhamel_scalar_forcing_bound`: `L^q(Ω)` spatial-gradient Duhamel
  bound for parabolic Neumann equations with rough `C⁰ ∩ W^{1,q}` initial data and `L^q` forcing.
* `PaperLib.Analysis.PDE.exists_morrey_sup_bound_of_w1q`: uniform `C⁰(closure Ω)` control by
  `domainW1pENorm Ω (ENNReal.ofReal q)` for `q > n`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller–Segel
  model*, J. Differential Equations 248 (2010), 2889–2905.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped BigOperators ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian
  Manifold NNReal

/-! ### Section 1: `L^∞` Divergence-Forcing and `L^q`-Gradient Scalar-Forcing Duhamel Bounds -/

section DuhamelEstimates

private lemma gradient_eq_of_eqOn_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {h_ext h : EuclideanSpace ℝ (Fin n) → ℝ}
    (heq : EqOn h_ext h (closure Ω)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    gradient h_ext x = gradient h x := by
  have hev : h_ext =ᶠ[𝓝 x] h :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) (heq.mono subset_closure)
  change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ h_ext x) = _
  rw [hev.fderiv_eq]; rfl

/-- **`L^∞(closure Ω)` Duhamel bound for parabolic Neumann equations with divergence forcing**:
for `n < q`, `0 < d`, `0 ≤ α`, if `∂_s w = d Δw - α w - divVec W + H` on `Ω × (0, t)` with
homogeneous Neumann BC for `w` and zero normal flux for `W` on `frontier Ω`, then `|w(x, t)|` is
bounded on `closure Ω` by `M₀ + C_div * M_W * min (...) (d⁻¹ * K_wc) + M_H * t` with constants
`(lam₁, C_div)` depending ONLY on `(Ω, n, q)`. -/
theorem linf_duhamel_div_forcing_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q) :
    let β := smoothingExponent n q
    ∃ lam₁ C_div : ℝ, 0 < lam₁ ∧ 0 < C_div ∧
      ∀ {d α t M₀ M_W M_H : ℝ}, 0 < d → 0 ≤ α → 0 < t →
        0 ≤ M₀ → 0 ≤ M_W → 0 ≤ M_H →
        ∀ {w H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
          {W : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)},
        ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc 0 t) →
        (∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 (fun y ↦ w y s) x) →
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ w y z.2) z.1)
          (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 t, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
          ⟪gradient (fun y ↦ w y s) x, ν⟫_ℝ = 0) →
        ContinuousOn (Function.uncurry W) (closure Ω ×ˢ Ioo 0 t) →
        (∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ContDiffAt ℝ 1 (fun y ↦ W y s) x) →
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
            TauCeti.PDE.divVec (fun y ↦ W y z.2) z.1) (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 t, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
          ⟪W x s, ν⟫_ℝ = 0) →
        ContinuousOn (Function.uncurry H) (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ Ω, ∀ s ∈ Ioo 0 t,
          HasDerivAt (w x) (d * Δ (fun y ↦ w y s) x - α * w x s -
            TauCeti.PDE.divVec (fun y ↦ W y s) x + H x s) s) →
        (∀ x ∈ closure Ω, |w x 0| ≤ M₀) →
        (∀ s ∈ Ioo 0 t,
          ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) (fun x ↦ W x s)‖ ≤ M_W) →
        (∀ x ∈ closure Ω, ∀ s ∈ Ioo 0 t, |H x s| ≤ M_H) →
        ∀ x₀ ∈ closure Ω,
          |w x₀ t| ≤ M₀ + C_div * M_W *
            min (t + d ^ (-β) * (t ^ (1 - β) / (1 - β)))
              (d⁻¹ * duhamelKernelIntegral β lam₁) + M_H * t := by
  intro β
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam⟩ :=
    exists_neumannDispersiveFamily_connected hn hΩ
  have hk₂_pos : 0 < k₂ := hfam.k₂_pos
  have hβ_lt1 : β < 1 := smoothingExponent_lt_one hq
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_gt2 : 2 < q := lt_of_le_of_lt hn2 hq
  set qnn : ℝ≥0∞ := ENNReal.ofReal q
  set q' : ℝ≥0∞ := ENNReal.ofReal (q / (q - 1))
  have hq'_real_ge1 : 1 ≤ q / (q - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have : Fact (1 ≤ qnn) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have : Fact (1 ≤ q') := ⟨ENNReal.one_le_ofReal.mpr hq'_real_ge1⟩
  have hconj_real : q.HolderConjugate (q / (q - 1)) := by
    refine ⟨?_, by linarith, div_pos (by linarith) (by linarith)⟩
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
  have hconj : ENNReal.HolderConjugate qnn q' := by
    dsimp only [qnn, q']
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith),
      ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact (ENNReal.holderConjugate_coe_iff).mpr
      ⟨Subtype.ext (by rw [inv_one]; exact hconj_real.inv_add_inv_eq_one),
       by change 0 < q; linarith,
       by change 0 < q / (q - 1); positivity⟩
  have h1_le_q' : (1 : ℝ≥0∞) ≤ q' := Fact.out
  have hexp_eq : -1 / 2 - (n : ℝ) / 2 * ((1 : ℝ≥0∞).toReal⁻¹ - q'.toReal⁻¹) = -β := by
    dsimp only [q', β]
    rw [smoothingExponent_def, ENNReal.toReal_one, inv_one,
      ENNReal.toReal_ofReal (by positivity)]
    have hinv : (q / (q - 1))⁻¹ = 1 - q⁻¹ := by
      field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
    rw [hinv]
    ring
  refine ⟨lam₁, k₂, hfam.spectralGap_pos, hk₂_pos, ?_⟩
  intro d α t M₀ M_W M_H hd hα ht _hM₀ hMW hMH w H W
    hw_cont hw_cd2 hw_lap_cont hw_bc hW_cont hW_cd1 hdivW_cont hW_bc hH_cont hw_pde
    hw0_bd hW_bd hH_bd
  set RHS := M₀ + k₂ * M_W *
      min (t + d ^ (-β) * (t ^ (1 - β) / (1 - β)))
        (d⁻¹ * duhamelKernelIntegral β lam₁) + M_H * t
  have h_open : ∀ x₀ ∈ Ω, |w x₀ t| ≤ RHS := by
    intro x₀ hx₀
    refine le_of_forall_pos_lt_add fun η_err hη_err ↦ ?_
    have hw_t_cont : ContinuousOn (fun x ↦ w x t) (closure Ω) :=
      hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, right_mem_Icc.mpr ht.le⟩
    have hw_t_at : ContinuousAt (fun x ↦ w x t) x₀ :=
      hw_t_cont.continuousAt (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx₀) subset_closure)
    obtain ⟨r₁, hr₁, hr₁_osc⟩ := Metric.continuousAt_iff.mp hw_t_at (η_err / 2) (half_pos hη_err)
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
    set r : ℝ := min r₁ r₂ / 2
    have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hball_sub : Metric.ball x₀ r ⊆ Ω :=
      (Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_right r₁ r₂])).trans hr₂_sub
    let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max 0 (r - dist x x₀)
    have hφ₀_cont : Continuous φ₀ :=
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hφ₀_nn : ∀ x, 0 ≤ φ₀ x := fun x ↦ le_max_left 0 _
    have hmass_pos : 0 < ∫ x in Ω, φ₀ x := by
      have hsub_pos : ∀ x ∈ Metric.ball x₀ (r / 2), r / 2 ≤ φ₀ x := fun x hx ↦ by
        change r / 2 ≤ max 0 (r - dist x x₀)
        have hlt : dist x x₀ < r / 2 := hx
        exact le_trans (by linarith) (le_max_right 0 _)
      have hmeas_pos : 0 < volume (Metric.ball x₀ (r / 2)) :=
        Metric.measure_ball_pos volume x₀ (half_pos hr_pos)
      have hint_φ₀ : IntegrableOn φ₀ Ω :=
        (hφ₀_cont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
      have hball_Ω : Metric.ball x₀ (r / 2) ⊆ Ω :=
        (Metric.ball_subset_ball (half_le_self hr_pos.le)).trans hball_sub
      have hconst_int : IntegrableOn (fun _ ↦ r / 2) (Metric.ball x₀ (r / 2)) :=
        integrableOn_const (hs := (Metric.isBounded_ball.measure_lt_top (μ := volume)).ne)
      have hle1 : (r / 2) * volume.real (Metric.ball x₀ (r / 2)) ≤
          ∫ x in Metric.ball x₀ (r / 2), φ₀ x := by
        have hm := setIntegral_mono_on hconst_int (hint_φ₀.mono_set hball_Ω)
          measurableSet_ball hsub_pos
        simpa [mul_comm] using hm
      have hle2 : ∫ x in Metric.ball x₀ (r / 2), φ₀ x ≤ ∫ x in Ω, φ₀ x :=
        setIntegral_mono_set hint_φ₀ (Eventually.of_forall hφ₀_nn)
          (Eventually.of_forall fun _ hx ↦ hball_Ω hx)
      have hv_real_pos : 0 < volume.real (Metric.ball x₀ (r / 2)) :=
        ENNReal.toReal_pos hmeas_pos.ne' (Metric.isBounded_ball.measure_lt_top (μ := volume)).ne
      exact lt_of_lt_of_le (mul_pos (half_pos hr_pos) hv_real_pos) (hle1.trans hle2)
    obtain ⟨ψ, hψ_sol, hψ_op⟩ := hfam.classical_compat hφ₀_cont.continuousOn
    obtain ⟨hψ_cont, -, -, -, hψ_init⟩ :=
      isClassicalNeumannHeatSolution_iff.mp hψ_sol
    obtain ⟨hψ_cd2, -, -⟩ := classicalHeat_regularity hψ_sol
    have hψ_nn := neumannHeat_nonneg hn hΩ.isSmoothBoundedDomain hψ_sol fun x _ ↦ hφ₀_nn x
    let R_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
      -TauCeti.PDE.divVec (fun y ↦ W y s) x + H x s
    let w_dt : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
      d * Δ (fun y ↦ w y s) x - α * w x s + R_fn x s
    have hR_cont : ContinuousOn (Function.uncurry R_fn) (closure Ω ×ˢ Ioo 0 t) :=
      hdivW_cont.neg.add hH_cont
    have hw_dt_cont : ContinuousOn (Function.uncurry w_dt) (closure Ω ×ˢ Ioo 0 t) :=
      ((continuousOn_const.mul hw_lap_cont).sub
        (continuousOn_const.mul (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)))).add hR_cont
    obtain ⟨hI_cont, hI_ftc⟩ := duhamel_subinterval_identity hn hΩ.isSmoothBoundedDomain hd ht
      hw_cont hw_cd2 hw_bc hw_dt_cont
      (fun x hx s hs ↦ (hw_pde x hx s hs).congr_deriv (by dsimp [w_dt, R_fn]; ring))
      hR_cont (fun _ _ _ _ ↦ rfl) hψ_sol
    let I : ℝ → ℝ := fun s ↦
      Real.exp (-α * (t - s)) * ∫ x in Ω, w x s * ψ x (d * (t - s))
    set M_φ : ℝ := ∫ x in Ω, φ₀ x
    have hφ_norm1 : ‖continuousOnClosureToLp Ω 1 φ₀‖ = M_φ :=
      norm_continuousOnClosureToLp_one_nonneg hΩ.isOpen.measurableSet hΩ.isBounded
        hφ₀_cont.continuousOn fun x _ ↦ hφ₀_nn x
    let B_ker : ℝ → ℝ := fun s ↦
      k₂ * M_W * M_φ * (Real.exp (-α * (t - s)) *
        ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s))))) +
      M_H * M_φ
    have hgR_bd : ∀ s ∈ Ioo 0 t,
        |Real.exp (-α * (t - s)) * ∫ x in Ω, R_fn x s * ψ x (d * (t - s))| ≤ B_ker s := by
      intro s hs
      have hτ : 0 < d * (t - s) := mul_pos hd (sub_pos.mpr hs.2)
      have hsplit : EqOn (fun x ↦ R_fn x s * ψ x (d * (t - s)))
          (fun x ↦ (-TauCeti.PDE.divVec (fun y ↦ W y s) x) * ψ x (d * (t - s)) +
            H x s * ψ x (d * (t - s))) Ω := fun x _ ↦ by dsimp [R_fn]; ring
      have hint_div : IntegrableOn
          (fun x ↦ (-TauCeti.PDE.divVec (fun y ↦ W y s) x) * ψ x (d * (t - s))) Ω :=
        (((hdivW_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, hs⟩).neg.mul
          (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hτ.le⟩)).integrableOn_compact hΩb.isCompact_closure).mono_set
          subset_closure
      have hint_H : IntegrableOn (fun x ↦ H x s * ψ x (d * (t - s))) Ω :=
        (((hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, hs⟩).mul
          (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hτ.le⟩)).integrableOn_compact hΩb.isCompact_closure).mono_set
          subset_closure
      obtain ⟨ψ_ext, hψ_ext_cd, hψ_ext_eq⟩ :=
        exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩb
          (hψ_cd2 (d * (t - s)) hτ)
      have hdiv_eq : ∫ x in Ω, (-TauCeti.PDE.divVec (fun y ↦ W y s) x) * ψ x (d * (t - s)) =
          ∫ x in Ω, ⟪W x s, gradient (fun y ↦ ψ y (d * (t - s))) x⟫_ℝ := by
        calc ∫ x in Ω, (-TauCeti.PDE.divVec (fun y ↦ W y s) x) * ψ x (d * (t - s))
            = ∫ x in Ω, (-TauCeti.PDE.divVec (fun y ↦ W y s) x) * ψ_ext x :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [hψ_ext_eq (subset_closure hx)]
          _ = ∫ x in Ω, ⟪W x s, gradient ψ_ext x⟫_ℝ :=
              integral_divVec_mul_zeroNormal hn hΩb (hW_cd1 s hs)
                (fun _ _ ↦ (hψ_ext_cd.of_le one_le_two).contDiffAt)
                (fun x hx ν hν ↦ hW_bc x hx s hs ν hν)
          _ = ∫ x in Ω, ⟪W x s, gradient (fun y ↦ ψ y (d * (t - s))) x⟫_ℝ :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [gradient_eq_of_eqOn_closure hΩ.isOpen hψ_ext_eq hx]
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hsplit, integral_add hint_div hint_H,
        hdiv_eq]
      let W_lp := continuousOnClosureVecToLp Ω qnn (fun x ↦ W x s)
      let G_lp := gradHeatOp 1 q' (d * (t - s)) (continuousOnClosureToLp Ω 1 φ₀)
      have hWs_cont : ContinuousOn (fun x ↦ W x s) (closure Ω) :=
        hW_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      have hW_ae := coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet
        hΩ.isBounded qnn hWs_cont
      have hG_ae := (hψ_op 1 q' h1_le_q' hτ).2
      have hinner_eq : ∫ x in Ω, ⟪W x s, gradient (fun y ↦ ψ y (d * (t - s))) x⟫_ℝ =
          ∫ x in Ω, ⟪W_lp x, G_lp x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hW_ae, hG_ae] with x hxW hxG
        rw [hxW, hxG]
      have h1_bd : |∫ x in Ω, ⟪W x s, gradient (fun y ↦ ψ y (d * (t - s))) x⟫_ℝ| ≤
          k₂ * M_W * M_φ *
            ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s)))) := by
        rw [hinner_eq]
        have hh := @abs_integral_inner_le_lp n Ω qnn q' hconj W_lp G_lp
        have hg_n := hfam.norm_gradHeatOp_le h1_le_q' hτ
          (continuousOnClosureToLp Ω 1 φ₀)
        rw [hexp_eq, hφ_norm1] at hg_n
        exact hh.trans ((mul_le_mul (hW_bd s hs) hg_n (norm_nonneg _) hMW).trans_eq (by ring))
      have h2_bd : |∫ x in Ω, H x s * ψ x (d * (t - s))| ≤ M_H * M_φ := by
        have hψ_int : IntegrableOn (fun x ↦ ψ x (d * (t - s))) Ω :=
          ((hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hτ.le⟩).integrableOn_compact hΩb.isCompact_closure).mono_set
            subset_closure
        have hle_abs : |∫ x in Ω, H x s * ψ x (d * (t - s))| ≤
            ∫ x in Ω, M_H * ψ x (d * (t - s)) := by
          refine (abs_integral_le_integral_abs).trans
            (integral_mono_ae hint_H.norm (hψ_int.const_mul M_H) ?_)
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
          rw [abs_mul, abs_of_nonneg (hψ_nn x (subset_closure hx) _ hτ.le)]
          exact mul_le_mul_of_nonneg_right (hH_bd x (subset_closure hx) s hs)
            (hψ_nn x (subset_closure hx) _ hτ.le)
        rwa [integral_const_mul, neumannHeat_mass_conservation hn hΩb hψ_sol hτ] at hle_abs
      have hexp_pos : 0 ≤ Real.exp (-α * (t - s)) := (Real.exp_pos _).le
      have hexp_le1 : Real.exp (-α * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      rw [abs_mul, abs_of_nonneg hexp_pos]
      have htri := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add h1_bd h2_bd)) hexp_pos
      have hmH : Real.exp (-α * (t - s)) * (M_H * M_φ) ≤ M_H * M_φ :=
        mul_le_of_le_one_left (mul_nonneg hMH hmass_pos.le) hexp_le1
      dsimp only [B_ker]
      linarith
    have hsub_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        |I (t - ε) - I ε| ≤
          k₂ * M_W * M_φ * min (t + d ^ (-β) * (t ^ (1 - β) / (1 - β)))
            (d⁻¹ * duhamelKernelIntegral β lam₁) + M_H * M_φ * t := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with ε hε
      obtain ⟨hε_pos, hε_lt⟩ := hε
      have hle_ab : ε ≤ t - ε := by linarith
      rw [hI_ftc ε hε_pos hε_lt]
      let g_R : ℝ → ℝ := fun s ↦
        Real.exp (-α * (t - s)) * ∫ x in Ω, R_fn x s * ψ x (d * (t - s))
      have hgR_c : ContinuousOn g_R (Icc ε (t - ε)) := by
        have hsub : Icc ε (t - ε) ⊆ Ioo 0 t :=
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hRc : ContinuousOn
            (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦ R_fn x s * ψ x (d * (t - s)))
            (Icc ε (t - ε) ×ˢ closure Ω) := by
          have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ R_fn p.2 p.1)
              (Icc ε (t - ε) ×ˢ closure Ω) :=
            hR_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hsub hp.1⟩
          have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.2 (d * (t - p.1)))
              (Icc ε (t - ε) ×ˢ closure Ω) :=
            hψ_cont.comp (continuousOn_snd.prodMk
              (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
              fun p hp ↦ ⟨hp.2, mul_nonneg hd.le (sub_nonneg.mpr (hsub hp.1).2.le)⟩
          exact h1.mul h2
        exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
          |>.continuousOn).mul (continuousOn_setIntegral_compact hΩb hRc)
      let B_ker1 : ℝ → ℝ := fun s ↦
        k₂ * M_W * M_φ * (Real.exp (-α * (t - s)) *
          ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s)))))
      have hBk1_c : ContinuousOn B_ker1 (Icc ε (t - ε)) := by
        have hsub_pos : ∀ s ∈ Icc ε (t - ε), d * (t - s) ≠ 0 :=
          fun s hs ↦ (mul_pos hd (by linarith [hs.2])).ne'
        exact continuousOn_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)) |>.continuousOn).mul
          ((continuousOn_const.add ((continuousOn_const.mul
            (continuousOn_const.sub continuousOn_id)).rpow_const
              fun s hs ↦ Or.inl (hsub_pos s hs))).mul
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn))
      have hBk_c : ContinuousOn B_ker (Icc ε (t - ε)) := hBk1_c.add continuousOn_const
      have habs_le : |∫ s in ε..(t - ε), g_R s| ≤ ∫ s in ε..(t - ε), B_ker s :=
        (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans
          (intervalIntegral.integral_mono_on hle_ab
            (hgR_c.abs.intervalIntegrable_of_Icc (μ := volume) hle_ab)
            (hBk_c.intervalIntegrable_of_Icc (μ := volume) hle_ab)
            fun s hs ↦ hgR_bd s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hBk_split : ∫ s in ε..(t - ε), B_ker s =
          (k₂ * M_W * M_φ) * (∫ s in ε..(t - ε), Real.exp (-α * (t - s)) *
            ((1 + (d * (t - s)) ^ (-β)) * Real.exp (-lam₁ * (d * (t - s))))) +
          (M_H * M_φ) * (t - ε - ε) := by
        change ∫ s in ε..(t - ε), B_ker1 s + M_H * M_φ = _
        rw [intervalIntegral.integral_add
            (hBk1_c.intervalIntegrable_of_Icc (μ := volume) hle_ab)
            (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          mul_comm (t - ε - ε)]
      have hker_le := subinterval_kernel_integral_le hd hβ_lt1 hfam.spectralGap_pos hα
        hε_pos hε_lt
      have ht_sub : t - ε - ε ≤ t := by linarith
      exact habs_le.trans (hBk_split ▸ add_le_add
        (mul_le_mul_of_nonneg_left hker_le (by positivity))
        (mul_le_mul_of_nonneg_left ht_sub (by positivity)))
    have ht_left : Tendsto (fun ε ↦ I (t - ε)) (𝓝[>] 0) (𝓝 (I t)) := by
      have hcomp : ContinuousOn (fun ε ↦ I (t - ε)) (Icc 0 t) :=
        hI_cont.comp (continuousOn_const.sub continuousOn_id)
          fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
      simpa only [sub_zero] using ((hcomp 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self
        |>.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT ht)).tendsto
    have ht_right : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
      (hI_cont 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self |>.mono_of_mem_nhdsWithin
        (Ioo_mem_nhdsGT ht)
    have hlim_bd := le_of_tendsto ((ht_left.sub ht_right).abs) hsub_bd
    have hI0_bd : |I 0| ≤ M₀ * M_φ := by
      dsimp only [I]
      rw [sub_zero, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hexp_le1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hint_w0ψ : IntegrableOn (fun x ↦ w x 0 * ψ x (d * t)) Ω :=
        (((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, left_mem_Icc.mpr ht.le⟩).mul
          (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, (mul_pos hd ht).le⟩)).integrableOn_compact
          hΩb.isCompact_closure).mono_set subset_closure
      have hψ_dt_int : IntegrableOn (fun x ↦ ψ x (d * t)) Ω :=
        ((hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, (mul_pos hd ht).le⟩).integrableOn_compact
          hΩb.isCompact_closure).mono_set subset_closure
      have hint_bd : |∫ x in Ω, w x 0 * ψ x (d * t)| ≤ M₀ * M_φ := by
        have h1 : |∫ x in Ω, w x 0 * ψ x (d * t)| ≤ ∫ x in Ω, M₀ * ψ x (d * t) := by
          refine (abs_integral_le_integral_abs).trans
            (integral_mono_ae hint_w0ψ.norm (hψ_dt_int.const_mul M₀) ?_)
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
          rw [abs_mul,
            abs_of_nonneg (hψ_nn x (subset_closure hx) _ (mul_pos hd ht).le)]
          exact mul_le_mul_of_nonneg_right (hw0_bd x (subset_closure hx))
            (hψ_nn x (subset_closure hx) _ (mul_pos hd ht).le)
        rwa [integral_const_mul,
          neumannHeat_mass_conservation hn hΩb hψ_sol (mul_pos hd ht)] at h1
      exact (mul_le_mul hexp_le1 hint_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hIt_eq : I t = ∫ x in Ω, w x t * φ₀ x := by
      dsimp only [I]
      simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
      exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
        rw [hψ_init x (subset_closure hx)]
    have hIt_bd : |∫ x in Ω, w x t * φ₀ x| ≤ RHS * M_φ := by
      have htri : |I t| ≤ |I 0| + |I t - I 0| := by
        simpa using abs_add_le (I 0) (I t - I 0)
      rw [← hIt_eq]
      dsimp only [RHS]
      linarith [htri, hI0_bd, hlim_bd]
    have hosc_int : |w x₀ t * M_φ - ∫ x in Ω, w x t * φ₀ x| ≤ (η_err / 2) * M_φ := by
      have hint_φ₀ : IntegrableOn φ₀ Ω :=
        (hφ₀_cont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
      have hint_wtφ₀ : IntegrableOn (fun x ↦ w x t * φ₀ x) Ω :=
        ((hw_t_cont.mul hφ₀_cont.continuousOn).integrableOn_compact
          hΩb.isCompact_closure).mono_set subset_closure
      rw [← integral_const_mul, ← integral_sub (hint_φ₀.const_mul (w x₀ t)) hint_wtφ₀]
      refine (abs_integral_le_integral_abs).trans ?_
      have hm : ∫ x in Ω, ‖w x₀ t * φ₀ x - w x t * φ₀ x‖ ≤
          ∫ x in Ω, (η_err / 2) * φ₀ x := by
        refine integral_mono_ae ((hint_φ₀.const_mul (w x₀ t)).sub hint_wtφ₀).norm
          (hint_φ₀.const_mul (η_err / 2)) ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x _
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hφ₀_nn x)]
        by_cases hdist : dist x x₀ < r
        · have hr1_lt : dist x x₀ < r₁ :=
            hdist.trans_le ((half_le_self (lt_min hr₁ hr₂).le).trans (min_le_left r₁ r₂))
          have hosc := hr₁_osc hr1_lt
          rw [Real.dist_eq, abs_sub_comm] at hosc
          exact mul_le_mul_of_nonneg_right hosc.le (hφ₀_nn x)
        · have hφ0 : φ₀ x = 0 := max_eq_left (by linarith)
          rw [hφ0, mul_zero, mul_zero]
      rwa [integral_const_mul] at hm
    have hprod_le : |w x₀ t| * M_φ ≤ (RHS + η_err / 2) * M_φ := by
      have h1 : |w x₀ t * M_φ| ≤ |∫ x in Ω, w x t * φ₀ x| +
          |w x₀ t * M_φ - ∫ x in Ω, w x t * φ₀ x| := by
        simpa using abs_add_le (∫ x in Ω, w x t * φ₀ x)
          (w x₀ t * M_φ - ∫ x in Ω, w x t * φ₀ x)
      rw [abs_mul, abs_of_pos hmass_pos] at h1
      linarith
    have hdiv := le_of_mul_le_mul_right hprod_le hmass_pos
    linarith
  intro x₀ hx₀
  have hw_t_cont : ContinuousOn (fun x ↦ |w x t|) (closure Ω) :=
    (hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, right_mem_Icc.mpr ht.le⟩).abs
  have hisClosed : IsClosed (closure Ω ∩ {x | |w x t| ≤ RHS}) :=
    hw_t_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hcl_sub : closure Ω ⊆ closure Ω ∩ {x | |w x t| ≤ RHS} :=
    closure_minimal (fun x hx ↦ ⟨subset_closure hx, h_open x hx⟩) hisClosed
  exact (hcl_sub hx₀).2

/-- **`L^q(Ω)` spatial-gradient Duhamel bound for parabolic Neumann equations with rough
`C⁰ ∩ W^{1,q}` initial data and `L^q` scalar forcing** (`q > n`). -/
theorem lq_grad_duhamel_scalar_forcing_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q) :
    ∃ lam₁ C_init C_forc : ℝ, 0 < lam₁ ∧ 0 < C_init ∧ 0 < C_forc ∧
      ∀ {d α t M_G : ℝ}, 0 < d → 0 ≤ α → 0 < t → 0 ≤ M_G →
        ∀ {w₀ : EuclideanSpace ℝ (Fin n) → ℝ}
          {w G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        ContinuousOn w₀ (closure Ω) →
        MemDomainW1p Ω (ENNReal.ofReal q) w₀ →
        ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc 0 t) →
        (∀ x ∈ closure Ω, w x 0 = w₀ x) →
        (∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 (fun y ↦ w y s) x) →
        (∀ x ∈ closure Ω, ContDiffAt ℝ 1 (fun y ↦ w y t) x) →
        ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ gradient (fun z ↦ w z t) y)
          (closure Ω) →
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ w y z.2) z.1)
          (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 t, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
          ⟪gradient (fun y ↦ w y s) x, ν⟫_ℝ = 0) →
        ContinuousOn (Function.uncurry G) (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ Ω, ∀ s ∈ Ioo 0 t,
          HasDerivAt (w x) (d * Δ (fun y ↦ w y s) x - α * w x s + G x s) s) →
        (∀ s ∈ Ioo 0 t,
          ‖continuousOnClosureToLp Ω (ENNReal.ofReal q) (fun x ↦ G x s)‖ ≤ M_G) →
        ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
            (gradient (fun y ↦ w y t))‖ ≤
          C_init * (domainW1pENorm Ω (ENNReal.ofReal q) w₀).toReal +
          C_forc * M_G *
            min (t + d ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
              (d⁻¹ * duhamelKernelIntegral (1 / 2) lam₁) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam⟩ :=
    exists_neumannDispersiveFamily_connected hn hΩ
  have hk₂_pos : 0 < k₂ := hfam.k₂_pos
  have hk₃_pos : 0 < k₃ := hfam.k₃_pos
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_gt2 : 2 < q := lt_of_le_of_lt hn2 hq
  set qnn : ℝ≥0∞ := ENNReal.ofReal q
  set q' : ℝ≥0∞ := ENNReal.ofReal (q / (q - 1))
  have hq'_real_ge1 : 1 ≤ q / (q - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have : Fact (1 ≤ qnn) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have : Fact (1 ≤ q') := ⟨ENNReal.one_le_ofReal.mpr hq'_real_ge1⟩
  have hq2 : (2 : ℝ≥0∞) ≤ qnn := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq_gt2.le
  have hqt : qnn < ⊤ := ENNReal.ofReal_lt_top
  have hq't : q' < ⊤ := ENNReal.ofReal_lt_top
  have hconj_real : q.HolderConjugate (q / (q - 1)) := by
    refine ⟨?_, by linarith, div_pos (by linarith) (by linarith)⟩
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
  have hconj : ENNReal.HolderConjugate qnn q' := by
    dsimp only [qnn, q']
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith),
      ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact (ENNReal.holderConjugate_coe_iff).mpr
      ⟨Subtype.ext (by rw [inv_one]; exact hconj_real.inv_add_inv_eq_one),
       by change 0 < q; linarith,
       by change 0 < q / (q - 1); positivity⟩
  refine ⟨lam₁, k₃, k₂, hfam.spectralGap_pos, hk₃_pos, hk₂_pos, ?_⟩
  intro d α t M_G hd hα ht hMG w₀ w G
    hw₀_cont hw₀_w1q hw_cont hw_init hw_cd2 hw_cd_t hw_grad_t hw_lap_cont hw_bc
    hG_cont hw_pde hG_bd
  set C_rhs : ℝ := k₃ * (domainW1pENorm Ω qnn w₀).toReal +
      k₂ * M_G * min (t + d ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
        (d⁻¹ * duhamelKernelIntegral (1 / 2) lam₁)
  have hCrhs_nn : 0 ≤ C_rhs := by
    have hmin_nn : 0 ≤ min (t + d ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
        (d⁻¹ * duhamelKernelIntegral (1 / 2) lam₁) :=
      le_min (by positivity)
        (mul_nonneg (inv_nonneg.mpr hd.le)
          (duhamelKernelIntegral_pos (by norm_num) hfam.spectralGap_pos).le)
    dsimp only [C_rhs]
    exact add_nonneg (mul_nonneg hfam.k₃_pos.le ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg hfam.k₂_pos.le hMG) hmin_nn)
  have htest_bd : ∀ Ξ : 𝓓(⟨Ω, hΩ.isOpen⟩, EuclideanSpace ℝ (Fin n)),
      |∫ x in Ω, ⟪gradient (fun y ↦ w y t) x, Ξ x⟫_ℝ| ≤
        C_rhs * ‖TestFunction.ambientToLp q' (volume.restrict Ω) Ξ‖ := by
    intro Ξ
    let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -TauCeti.PDE.divVec Ξ x
    have hφ₀_cont : Continuous φ₀ :=
      (TauCeti.PDE.continuous_divVec (Ξ.contDiff.of_le (by simp))).neg
    obtain ⟨ψ, hψ_sol, _⟩ := hfam.classical_compat hφ₀_cont.continuousOn
    obtain ⟨hψ_cont, -, -, -, hψ_init⟩ :=
      isClassicalNeumannHeatSolution_iff.mp hψ_sol
    let w_dt : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
      d * Δ (fun y ↦ w y s) x - α * w x s + G x s
    have hw_dt_cont : ContinuousOn (Function.uncurry w_dt) (closure Ω ×ˢ Ioo 0 t) :=
      ((continuousOn_const.mul hw_lap_cont).sub
        (continuousOn_const.mul (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self)))).add hG_cont
    obtain ⟨hI_cont, hI_ftc⟩ := duhamel_subinterval_identity hn hΩ.isSmoothBoundedDomain hd ht
      hw_cont hw_cd2 hw_bc hw_dt_cont hw_pde hG_cont (fun _ _ _ _ ↦ rfl) hψ_sol
    let I : ℝ → ℝ := fun s ↦
      Real.exp (-α * (t - s)) * ∫ x in Ω, w x s * ψ x (d * (t - s))
    let Ξ_lp := TestFunction.ambientToLp q' (volume.restrict Ω) Ξ
    have hI0_bd : |I 0| ≤ k₃ * (domainW1pENorm Ω qnn w₀).toReal * ‖Ξ_lp‖ := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hψ_dt_int : IntegrableOn (fun x ↦ |ψ x (d * t)|) Ω :=
        (((hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, (mul_pos hd ht).le⟩).abs).integrableOn_compact
          hΩb.isCompact_closure).mono_set subset_closure
      set M_ψ : ℝ := ∫ x in Ω, |ψ x (d * t)|
      have hMψ_nn : 0 ≤ M_ψ := integral_nonneg fun _ ↦ abs_nonneg _
      let η_a : ℝ := δ / (2 * (M_ψ + k₃ * ‖Ξ_lp‖ + 1))
      have hηa_pos : 0 < η_a := div_pos hδ (by positivity)
      obtain ⟨w_ap, hwap_cd, -, -, hwap_c0, hwap_w1q⟩ :=
        exists_smooth_neumann_approx_c0_w1q hn hΩb hq hw₀_cont hw₀_w1q hηa_pos
      obtain ⟨u_ap, huap_sol, huap_op⟩ := hfam.classical_compat hwap_cd.continuous.continuousOn
      obtain ⟨huap_cd2, -, -⟩ := classicalHeat_regularity huap_sol
      have hsym := neumannHeat_symm_pairing hn hΩb huap_sol hψ_sol
        (mul_pos hd ht)
      obtain ⟨u_ap_ext, huap_ext_cd, huap_ext_eq⟩ :=
        exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩb
          (huap_cd2 (d * t) (mul_pos hd ht))
      have hibp := integral_mul_neg_divVec_testFunction hn hΩb
        (fun _ _ ↦ (huap_ext_cd.of_le one_le_two).contDiffAt) Ξ
      have hap_eq : ∫ x in Ω, w_ap x * ψ x (d * t) =
          ∫ x in Ω, ⟪gradient (fun y ↦ u_ap y (d * t)) x, Ξ x⟫_ℝ := by
        calc ∫ x in Ω, w_ap x * ψ x (d * t)
            = ∫ x in Ω, u_ap x (d * t) * (-TauCeti.PDE.divVec Ξ x) := hsym.symm
          _ = ∫ x in Ω, u_ap_ext x * (-TauCeti.PDE.divVec Ξ x) :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [huap_ext_eq (subset_closure hx)]
          _ = ∫ x in Ω, ⟪gradient u_ap_ext x, Ξ x⟫_ℝ := hibp
          _ = ∫ x in Ω, ⟪gradient (fun y ↦ u_ap y (d * t)) x, Ξ x⟫_ℝ :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [gradient_eq_of_eqOn_closure hΩ.isOpen huap_ext_eq hx]
      have hgrad_ae := (huap_op qnn qnn le_rfl (mul_pos hd ht)).2
      have hintertw := hfam.gradPropOp_intertwine hq2 hqt (mul_pos hd ht)
        hwap_cd.continuous.continuousOn
        (hwap_cd.differentiable (by simp)).differentiableOn
        ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
          (hwap_cd.fderiv_right (m := ∞) (by simp))).continuous.continuousOn
      let G_wap := gradPropOp qnn qnn (d * t)
        (continuousOnClosureVecToLp Ω qnn (gradient w_ap))
      have hinner_lp : ∫ x in Ω, ⟪gradient (fun y ↦ u_ap y (d * t)) x, Ξ x⟫_ℝ =
          ∫ x in Ω, ⟪G_wap x, Ξ_lp x⟫_ℝ := by
        refine integral_congr_ae ?_
        have hG_ae : (G_wap : _ → _) =ᵐ[volume.restrict Ω]
            fun x ↦ gradient (fun y ↦ u_ap y (d * t)) x := by
          dsimp only [G_wap]
          rw [hintertw]
          exact hgrad_ae
        filter_upwards [hG_ae, TestFunction.coeFn_ambientToLp (p := q')
          (ν := volume.restrict Ω) Ξ] with x hx1 hx2
        rw [hx1, hx2]
      have hap_bd : |∫ x in Ω, w_ap x * ψ x (d * t)| ≤
          k₃ * ‖continuousOnClosureVecToLp Ω qnn (gradient w_ap)‖ * ‖Ξ_lp‖ := by
        rw [hap_eq, hinner_lp]
        have hh := @abs_integral_inner_le_lp n Ω qnn q' hconj G_wap Ξ_lp
        have hg := hfam.norm_gradPropOp_self_le hq2 hqt (mul_pos hd ht).le
          (continuousOnClosureVecToLp Ω qnn (gradient w_ap))
        have hexp1 : Real.exp (-lam₁ * (d * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hfam.spectralGap_pos, mul_pos hd ht])
        have hg' : ‖G_wap‖ ≤
            k₃ * ‖continuousOnClosureVecToLp Ω qnn (gradient w_ap)‖ :=
          hg.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hk₃_pos.le hexp1) (norm_nonneg _))
        exact hh.trans (mul_le_mul_of_nonneg_right hg' (norm_nonneg _))
      have hgrad_wap_le : ‖continuousOnClosureVecToLp Ω qnn (gradient w_ap)‖ ≤
          (domainW1pENorm Ω qnn w₀).toReal + η_a := by
        obtain ⟨V₀, hV₀_ae⟩ := (memDomainW1p_iff_exists_w1p hΩ.isOpen qnn).mp hw₀_w1q
        let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
        have hwap_grad_cont : Continuous (gradient w_ap) :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp
            (hwap_cd.continuous_fderiv (by simp))
        obtain ⟨W_ap, hWap_val, hWap_gr⟩ :=
          TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
            (mu := volume) (Omega := Ωo) (p := qnn)
            ((hwap_cd.of_le (by simp)).contDiffOn)
            (memLp_of_continuousOn_closure hΩ.isOpen.measurableSet hΩ.isBounded qnn
              hwap_cd.continuous.continuousOn)
            (memLp_of_continuousOn_closure hΩ.isOpen.measurableSet hΩ.isBounded qnn
              hwap_grad_cont.continuousOn)
        change _ =ᵐ[volume.restrict Ω] _ at hWap_val hWap_gr
        let D_ap : TauCeti.W1p volume Ωo qnn := W_ap - V₀
        have hD_val : (TauCeti.W1p.value D_ap : _ → ℝ) =ᵐ[volume.restrict Ω]
            fun x ↦ w_ap x - w₀ x :=
          (TauCeti.W1p.value_sub_ae W_ap V₀).trans (hWap_val.sub hV₀_ae)
        have hD_enorm : eLpNorm (TauCeti.W1p.gradient D_ap) qnn (volume.restrict Ω) ≤
            ENNReal.ofReal η_a := by
          have heq := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
            ((Lp.memLp (TauCeti.W1p.value D_ap)).ae_eq hD_val)
            (Lp.memLp (TauCeti.W1p.gradient D_ap))
            ((TauCeti.W1p.hasWeakFDerivOn D_ap).congr_ae hD_val)
          exact le_add_self.trans (heq.symm.trans_le hwap_w1q)
        have hD_gr_norm : ‖TauCeti.W1p.gradient D_ap‖ ≤ η_a := by
          rw [Lp.norm_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_enorm).trans_eq
            (ENNReal.toReal_ofReal hηa_pos.le)
        have hV₀_enorm : eLpNorm (TauCeti.W1p.gradient V₀) qnn (volume.restrict Ω) ≤
            domainW1pENorm Ω qnn w₀ := by
          have heq := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
            ((Lp.memLp (TauCeti.W1p.value V₀)).ae_eq hV₀_ae)
            (Lp.memLp (TauCeti.W1p.gradient V₀))
            ((TauCeti.W1p.hasWeakFDerivOn V₀).congr_ae hV₀_ae)
          exact le_add_self.trans heq.symm.le
        have hV₀_gr_norm : ‖TauCeti.W1p.gradient V₀‖ ≤ (domainW1pENorm Ω qnn w₀).toReal := by
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (domainW1pENorm_lt_top_iff.mpr hw₀_w1q).ne hV₀_enorm
        have hWap_eq : continuousOnClosureVecToLp Ω qnn (gradient w_ap) =
            TauCeti.W1p.gradient W_ap := by
          rw [Lp.ext_iff]
          exact (coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet
            hΩ.isBounded qnn hwap_grad_cont.continuousOn).trans hWap_gr.symm
        have hgr_tri : ‖TauCeti.W1p.gradient W_ap‖ ≤
            ‖TauCeti.W1p.gradient V₀‖ + ‖TauCeti.W1p.gradient D_ap‖ := by
          have heq_w : W_ap = V₀ + D_ap := (add_sub_cancel V₀ W_ap).symm
          rw [heq_w, TauCeti.W1p.gradient_add]
          exact norm_add_le _ _
        rw [hWap_eq]
        linarith
      have hdiff_int :
          |(∫ x in Ω, w₀ x * ψ x (d * t)) - ∫ x in Ω, w_ap x * ψ x (d * t)| ≤ η_a * M_ψ := by
        have hint1 : IntegrableOn (fun x ↦ w₀ x * ψ x (d * t)) Ω :=
          ((hw₀_cont.mul (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, (mul_pos hd ht).le⟩)).integrableOn_compact
            hΩb.isCompact_closure).mono_set subset_closure
        have hint2 : IntegrableOn (fun x ↦ w_ap x * ψ x (d * t)) Ω :=
          ((hwap_cd.continuous.continuousOn.mul
            (hψ_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx ↦ ⟨hx, (mul_pos hd ht).le⟩)).integrableOn_compact
            hΩb.isCompact_closure).mono_set subset_closure
        rw [← integral_sub hint1 hint2]
        refine (abs_integral_le_integral_abs).trans ?_
        have hm : ∫ x in Ω, ‖w₀ x * ψ x (d * t) - w_ap x * ψ x (d * t)‖ ≤
            ∫ x in Ω, η_a * |ψ x (d * t)| := by
          refine integral_mono_ae (hint1.sub hint2).norm (hψ_dt_int.const_mul η_a) ?_
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hwap_c0 x (subset_closure hx)) (abs_nonneg _)
        rwa [integral_const_mul] at hm
      have hI0_eq : I 0 = Real.exp (-α * t) * ∫ x in Ω, w₀ x * ψ x (d * t) := by
        dsimp only [I]
        rw [sub_zero]
        congr 1
        exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
          rw [hw_init x (subset_closure hx)]
      have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have htri0 : |∫ x in Ω, w₀ x * ψ x (d * t)| ≤
          |∫ x in Ω, w_ap x * ψ x (d * t)| +
            |(∫ x in Ω, w₀ x * ψ x (d * t)) - ∫ x in Ω, w_ap x * ψ x (d * t)| := by
        simpa using abs_add_le (∫ x in Ω, w_ap x * ψ x (d * t))
          ((∫ x in Ω, w₀ x * ψ x (d * t)) - ∫ x in Ω, w_ap x * ψ x (d * t))
      have hraw : |I 0| ≤ k₃ * ((domainW1pENorm Ω qnn w₀).toReal + η_a) * ‖Ξ_lp‖ +
          η_a * M_ψ := by
        rw [hI0_eq, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        have h1 := hap_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgrad_wap_le hfam.k₃_pos.le) (norm_nonneg _))
        exact (mul_le_of_le_one_left (abs_nonneg _) hexp1).trans
          (htri0.trans (add_le_add h1 hdiff_int))
      have herr_lt : η_a * (M_ψ + k₃ * ‖Ξ_lp‖) < δ := by
        have hpos_den : 0 < M_ψ + k₃ * ‖Ξ_lp‖ + 1 := by positivity
        calc η_a * (M_ψ + k₃ * ‖Ξ_lp‖)
            ≤ η_a * (M_ψ + k₃ * ‖Ξ_lp‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hηa_pos.le
          _ = δ / 2 := by dsimp [η_a]; field_simp [hpos_den.ne']
          _ < δ := half_lt_self hδ
      linarith
    let B_ker : ℝ → ℝ := fun s ↦
      k₂ * M_G * ‖Ξ_lp‖ * (Real.exp (-α * (t - s)) *
        ((1 + (d * (t - s)) ^ (-(1 / 2 : ℝ))) * Real.exp (-lam₁ * (d * (t - s)))))
    have hgG_bd : ∀ s ∈ Ioo 0 t,
        |Real.exp (-α * (t - s)) * ∫ x in Ω, G x s * ψ x (d * (t - s))| ≤ B_ker s := by
      intro s hs
      have hτ : 0 < d * (t - s) := mul_pos hd (sub_pos.mpr hs.2)
      have hGs_cont : ContinuousOn (fun x ↦ G x s) (closure Ω) :=
        hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      obtain ⟨u_G, huG_sol, huG_op⟩ := hfam.classical_compat hGs_cont
      obtain ⟨huG_cd2, -, -⟩ := classicalHeat_regularity huG_sol
      have hsym := neumannHeat_symm_pairing hn hΩ.isSmoothBoundedDomain huG_sol hψ_sol hτ
      obtain ⟨u_G_ext, huG_ext_cd, huG_ext_eq⟩ :=
        exists_ambient_contDiff_two_of_contDiffWithinAt_closure hn hΩ.isSmoothBoundedDomain
          (huG_cd2 (d * (t - s)) hτ)
      have hibp := integral_mul_neg_divVec_testFunction hn hΩ.isSmoothBoundedDomain
        (fun _ _ ↦ (huG_ext_cd.of_le one_le_two).contDiffAt) Ξ
      have hGs_eq : ∫ x in Ω, G x s * ψ x (d * (t - s)) =
          ∫ x in Ω, ⟪gradient (fun y ↦ u_G y (d * (t - s))) x, Ξ x⟫_ℝ := by
        calc ∫ x in Ω, G x s * ψ x (d * (t - s))
            = ∫ x in Ω, u_G x (d * (t - s)) * (-TauCeti.PDE.divVec Ξ x) := hsym.symm
          _ = ∫ x in Ω, u_G_ext x * (-TauCeti.PDE.divVec Ξ x) :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [huG_ext_eq (subset_closure hx)]
          _ = ∫ x in Ω, ⟪gradient u_G_ext x, Ξ x⟫_ℝ := hibp
          _ = ∫ x in Ω, ⟪gradient (fun y ↦ u_G y (d * (t - s))) x, Ξ x⟫_ℝ :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
                rw [gradient_eq_of_eqOn_closure hΩ.isOpen huG_ext_eq hx]
      let GH_s := gradHeatOp qnn qnn (d * (t - s))
        (continuousOnClosureToLp Ω qnn (fun x ↦ G x s))
      have hinner_lp : ∫ x in Ω, ⟪gradient (fun y ↦ u_G y (d * (t - s))) x, Ξ x⟫_ℝ =
          ∫ x in Ω, ⟪GH_s x, Ξ_lp x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [(huG_op qnn qnn le_rfl hτ).2,
          TestFunction.coeFn_ambientToLp (p := q') (ν := volume.restrict Ω) Ξ] with x hx1 hx2
        rw [hx1, hx2]
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, hGs_eq, hinner_lp]
      have hh := @abs_integral_inner_le_lp n Ω qnn q' hconj GH_s Ξ_lp
      have hg_n := hfam.norm_gradHeatOp_le (le_refl qnn) hτ
        (continuousOnClosureToLp Ω qnn (fun x ↦ G x s))
      rw [sub_self, mul_zero, sub_zero, show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring] at hg_n
      have hprod := hh.trans (mul_le_mul_of_nonneg_right
        (hg_n.trans (mul_le_mul_of_nonneg_left (hG_bd s hs) (by positivity))) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans_eq (by dsimp [B_ker]; ring)
    have hsub_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        |I (t - ε) - I ε| ≤
          k₂ * M_G * ‖Ξ_lp‖ *
            min (t + d ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
              (d⁻¹ * duhamelKernelIntegral (1 / 2) lam₁) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with ε hε
      obtain ⟨hε_pos, hε_lt⟩ := hε
      have hle_ab : ε ≤ t - ε := by linarith
      rw [hI_ftc ε hε_pos hε_lt]
      let g_G : ℝ → ℝ := fun s ↦
        Real.exp (-α * (t - s)) * ∫ x in Ω, G x s * ψ x (d * (t - s))
      have hgG_c : ContinuousOn g_G (Icc ε (t - ε)) := by
        have hsub : Icc ε (t - ε) ⊆ Ioo 0 t :=
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hGc : ContinuousOn
            (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦ G x s * ψ x (d * (t - s)))
            (Icc ε (t - ε) ×ˢ closure Ω) := by
          have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.2 p.1)
              (Icc ε (t - ε) ×ˢ closure Ω) :=
            hG_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hsub hp.1⟩
          have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ p.2 (d * (t - p.1)))
              (Icc ε (t - ε) ×ˢ closure Ω) :=
            hψ_cont.comp (continuousOn_snd.prodMk
              (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)))
              fun p hp ↦ ⟨hp.2, mul_nonneg hd.le (sub_nonneg.mpr (hsub hp.1).2.le)⟩
          exact h1.mul h2
        exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
          |>.continuousOn).mul (continuousOn_setIntegral_compact hΩb hGc)
      have hBk_c : ContinuousOn B_ker (Icc ε (t - ε)) := by
        have hsub_pos : ∀ s ∈ Icc ε (t - ε), d * (t - s) ≠ 0 :=
          fun s hs ↦ (mul_pos hd (by linarith [hs.2])).ne'
        exact continuousOn_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)) |>.continuousOn).mul
          ((continuousOn_const.add ((continuousOn_const.mul
            (continuousOn_const.sub continuousOn_id)).rpow_const
              fun s hs ↦ Or.inl (hsub_pos s hs))).mul
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn))
      have habs_le : |∫ s in ε..(t - ε), g_G s| ≤ ∫ s in ε..(t - ε), B_ker s :=
        (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans
          (intervalIntegral.integral_mono_on hle_ab
            (hgG_c.abs.intervalIntegrable_of_Icc (μ := volume) hle_ab)
            (hBk_c.intervalIntegrable_of_Icc (μ := volume) hle_ab)
            fun s hs ↦ hgG_bd s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hker_le := subinterval_kernel_integral_le (β := 1 / 2)
        hd (by norm_num) hfam.spectralGap_pos hα hε_pos hε_lt
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show t ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * t ^ (1 / 2 : ℝ) by ring] at hker_le
      have hBk_eq : ∫ s in ε..(t - ε), B_ker s =
          (k₂ * M_G * ‖Ξ_lp‖) * ∫ s in ε..(t - ε), Real.exp (-α * (t - s)) *
            ((1 + (d * (t - s)) ^ (-(1 / 2 : ℝ))) * Real.exp (-lam₁ * (d * (t - s)))) := by
        dsimp only [B_ker]
        exact intervalIntegral.integral_const_mul _ _
      exact habs_le.trans (hBk_eq ▸ mul_le_mul_of_nonneg_left hker_le (by positivity))
    have ht_left : Tendsto (fun ε ↦ I (t - ε)) (𝓝[>] 0) (𝓝 (I t)) := by
      have hcomp : ContinuousOn (fun ε ↦ I (t - ε)) (Icc 0 t) :=
        hI_cont.comp (continuousOn_const.sub continuousOn_id)
          fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
      simpa only [sub_zero] using ((hcomp 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self
        |>.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT ht)).tendsto
    have ht_right : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) :=
      (hI_cont 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self |>.mono_of_mem_nhdsWithin
        (Ioo_mem_nhdsGT ht)
    have hlim_bd := le_of_tendsto ((ht_left.sub ht_right).abs) hsub_bd
    have hIt_eq : I t = ∫ x in Ω, ⟪gradient (fun y ↦ w y t) x, Ξ x⟫_ℝ := by
      have hIt_raw : I t = ∫ x in Ω, w x t * (-TauCeti.PDE.divVec Ξ x) := by
        dsimp only [I]
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
        exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
          rw [hψ_init x (subset_closure hx)]
      exact hIt_raw.trans
        (integral_mul_neg_divVec_testFunction hn hΩ.isSmoothBoundedDomain hw_cd_t Ξ)
    have htri : |I t| ≤ |I 0| + |I t - I 0| := by simpa using abs_add_le (I 0) (I t - I 0)
    rw [← hIt_eq]
    dsimp only [C_rhs]
    linarith [htri, hI0_bd, hlim_bd]
  -- Step 2: Recover `‖[∇w(·, t)]_q‖ ≤ C_rhs` via `Ψ = ‖V‖ ^ (q - 2) • V` approximated in `L^{q'}`.
  let V_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient (fun y ↦ w y t)
  let V_lp := continuousOnClosureVecToLp Ω qnn V_fn
  rcases eq_or_lt_of_le (norm_nonneg V_lp) with hV0 | hV_pos
  · rw [← hV0]; exact hCrhs_nn
  · let Ψ_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (‖V_fn x‖ ^ (q - 2)) • V_fn x
    have hΨ_cont : ContinuousOn Ψ_fn (closure Ω) :=
      ((hw_grad_t.norm).rpow_const fun _ _ ↦ Or.inr (by linarith)).smul hw_grad_t
    let Ψ_lp := continuousOnClosureVecToLp Ω q' Ψ_fn
    have hinner_pt : ∀ x, ⟪V_fn x, Ψ_fn x⟫_ℝ = ‖V_fn x‖ ^ q := fun x ↦ by
      dsimp only [Ψ_fn]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases eq_or_lt_of_le (norm_nonneg (V_fn x)) with h0 | hp
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast, ← Real.rpow_add hp]
        congr 1; push_cast; ring
    have hnorm_Ψ_pt : ∀ x, ‖Ψ_fn x‖ ^ (q / (q - 1)) = ‖V_fn x‖ ^ q := fun x ↦ by
      dsimp only [Ψ_fn]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rcases eq_or_lt_of_le (norm_nonneg (V_fn x)) with h0 | hp
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul,
          Real.zero_rpow (by positivity), Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one hp.ne', ← Real.rpow_mul hp.le]
        congr 1
        field_simp [show q - 1 ≠ 0 by linarith]; ring
    have hV_pow : ‖V_lp‖ ^ q = ∫ x in Ω, ‖V_fn x‖ ^ q :=
      norm_rpow_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded
        (by linarith) hw_grad_t
    have hΨ_pow : ‖Ψ_lp‖ ^ (q / (q - 1)) = ‖V_lp‖ ^ q := by
      have h1 := norm_rpow_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded
        hq'_real_ge1 hΨ_cont
      rw [hV_pow]
      exact h1.trans (setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hnorm_Ψ_pt x)
    have hΨ_norm_eq : ‖Ψ_lp‖ = ‖V_lp‖ ^ (q - 1) := by
      have h1 := congrArg (fun z : ℝ ↦ z ^ ((q - 1) / q)) hΨ_pow
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hV_pos.le,
        show (q / (q - 1)) * ((q - 1) / q) = 1 by
          field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith],
        show q * ((q - 1) / q) = q - 1 by field_simp [show q ≠ 0 by linarith],
        Real.rpow_one] at h1
      exact h1
    have hpow_le : ‖V_lp‖ ^ q ≤ C_rhs * ‖Ψ_lp‖ := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let η_d : ℝ := δ / (2 * (C_rhs + ‖V_lp‖ + 1))
      have hηd_pos : 0 < η_d := div_pos hδ (by positivity)
      obtain ⟨Ξ, hΞ_dist⟩ := exists_testFunction_approx_vecLp_open hΩ.isOpen q' hq't Ψ_lp hηd_pos
      let Ξ_lp := TestFunction.ambientToLp q' (volume.restrict Ω) Ξ
      have hΞ_norm : ‖Ξ_lp‖ ≤ ‖Ψ_lp‖ + η_d := by
        have htri : ‖Ξ_lp‖ ≤ ‖Ψ_lp‖ + ‖Ψ_lp - Ξ_lp‖ := by
          have heq : Ξ_lp = Ψ_lp - (Ψ_lp - Ξ_lp) := (sub_sub_cancel Ψ_lp Ξ_lp).symm
          conv_lhs => rw [heq]
          exact norm_sub_le _ _
        linarith [hΞ_dist.le]
      have hsplit : ∫ x in Ω, ‖V_fn x‖ ^ q =
          (∫ x in Ω, ⟪V_fn x, Ξ x⟫_ℝ) + ∫ x in Ω, ⟪V_fn x, Ψ_fn x - Ξ x⟫_ℝ := by
        have hint1 : IntegrableOn (fun x ↦ ⟪V_fn x, Ξ x⟫_ℝ) Ω :=
          ((hw_grad_t.inner Ξ.contDiff.continuous.continuousOn).integrableOn_compact
            hΩb.isCompact_closure).mono_set subset_closure
        have hint2 : IntegrableOn (fun x ↦ ⟪V_fn x, Ψ_fn x - Ξ x⟫_ℝ) Ω :=
          ((hw_grad_t.inner (hΨ_cont.sub Ξ.contDiff.continuous.continuousOn)).integrableOn_compact
            hΩb.isCompact_closure).mono_set subset_closure
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
        rw [← inner_add_right, add_sub_cancel, hinner_pt x]
      have hrem_lp : ∫ x in Ω, ⟪V_fn x, Ψ_fn x - Ξ x⟫_ℝ =
          ∫ x in Ω, ⟪V_lp x, (Ψ_lp - Ξ_lp) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet
            hΩ.isBounded qnn hw_grad_t,
          Lp.coeFn_sub Ψ_lp Ξ_lp,
          coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet
            hΩ.isBounded q' hΨ_cont,
          TestFunction.coeFn_ambientToLp (p := q') (ν := volume.restrict Ω) Ξ]
          with x hxV hsub hxΨ hxΞ
        rw [hxV, hsub, Pi.sub_apply, hxΨ, hxΞ]
      have hrem_bd : |∫ x in Ω, ⟪V_fn x, Ψ_fn x - Ξ x⟫_ℝ| ≤ ‖V_lp‖ * η_d := by
        rw [hrem_lp]
        exact (@abs_integral_inner_le_lp n Ω qnn q' hconj V_lp (Ψ_lp - Ξ_lp)).trans
          (mul_le_mul_of_nonneg_left hΞ_dist.le hV_pos.le)
      have hmain := (htest_bd Ξ).trans (mul_le_mul_of_nonneg_left hΞ_norm hCrhs_nn)
      have herr_lt : η_d * (C_rhs + ‖V_lp‖) < δ := by
        have hden : 0 < C_rhs + ‖V_lp‖ + 1 := by positivity
        calc η_d * (C_rhs + ‖V_lp‖)
            ≤ η_d * (C_rhs + ‖V_lp‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hηd_pos.le
          _ = δ / 2 := by dsimp [η_d]; field_simp [hden.ne']
          _ < δ := half_lt_self hδ
      rw [hV_pow, hsplit]
      linarith [le_abs_self (∫ x in Ω, ⟪V_fn x, Ξ x⟫_ℝ),
        le_abs_self (∫ x in Ω, ⟪V_fn x, Ψ_fn x - Ξ x⟫_ℝ), hmain, hrem_bd, herr_lt]
    rw [hΨ_norm_eq, show ‖V_lp‖ ^ q = ‖V_lp‖ * ‖V_lp‖ ^ (q - 1) by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hV_pos, Real.rpow_one]] at hpow_le
    exact le_of_mul_le_mul_right hpow_le (Real.rpow_pos_of_pos hV_pos (q - 1))

end DuhamelEstimates

/-! ### Section 2: Uniform Morrey `W^{1,q}(Ω) → C⁰(closure Ω)` Supremum Control -/

section MorreySupBound

private lemma eqOn_closure_of_ae_eq_open_aux {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {U : Set X} (hU : IsOpen U) {f₁ f₂ : X → ℝ}
    (hc₁ : ContinuousOn f₁ (closure U)) (hc₂ : ContinuousOn f₂ (closure U))
    (hae : f₁ =ᵐ[μ.restrict U] f₂) :
    EqOn f₁ f₂ (closure U) := by
  have heqU : EqOn f₁ f₂ U := fun x hx ↦ by
    by_contra hne
    have hpair : ContinuousOn (fun y ↦ (f₁ y, f₂ y)) U :=
      (hc₁.mono subset_closure).prodMk (hc₂.mono subset_closure)
    let W : Set X := U ∩ (fun y ↦ (f₁ y, f₂ y)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2}
    have hW_open : IsOpen W :=
      hpair.isOpen_inter_preimage hU (isOpen_ne_fun continuous_fst continuous_snd)
    have hW_pos : 0 < μ W := hW_open.measure_pos μ ⟨x, hx, hne⟩
    have hW_zero : μ W = 0 := by
      have h0 : μ.restrict U {y | f₁ y ≠ f₂ y} = 0 := ae_iff.mp hae
      rwa [Measure.restrict_apply' hU.measurableSet, inter_comm] at h0
    exact hW_pos.ne' hW_zero
  intro x hx
  have hne_bot : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht1 : Tendsto f₁ (𝓝[U] x) (𝓝 (f₁ x)) := (hc₁ x hx).mono subset_closure
  have ht2 : Tendsto f₂ (𝓝[U] x) (𝓝 (f₂ x)) := (hc₂ x hx).mono subset_closure
  exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ heqU hy)) ht2

private lemma holder_eval_abs_le_opNorm_aux {V X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MetricSpace X] {α : ℝ≥0}
    (T : V →L[ℝ] TauCeti.HolderSpace α X ℝ) (v : V) (x : X) :
    |T v x| ≤ ‖T‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
  exact ((T v).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    ((T v).norm_toBoundedContinuousFunction_le.trans (T.le_opNorm v))

private lemma lp_norm_eq_toReal_eLpNorm {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (f : Lp F p (μ.restrict (⟨U, hU⟩ : Opens E))) :
    ‖f‖ = (eLpNorm (f : E → F) p (μ.restrict U)).toReal :=
  Lp.norm_def f

private lemma lp_eLpNorm_ne_top {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (f : Lp F p (μ.restrict (⟨U, hU⟩ : Opens E))) :
    eLpNorm (f : E → F) p (μ.restrict U) ≠ ⊤ :=
  (Lp.memLp f).eLpNorm_lt_top.ne

private lemma w1p_norm_le_domainW1pENorm_toReal {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {q : ℝ} {qnn : ℝ≥0} (hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞)) [Fact (1 ≤ (qnn : ℝ≥0∞))]
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (V₀ : TauCeti.W1p volume ⟨Ω, hΩ⟩ (qnn : ℝ≥0∞))
    (hV₀_ae : (TauCeti.W1p.value V₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] v) :
    ‖V₀‖ ≤ (domainW1pENorm Ω (ENNReal.ofReal q) v).toReal := by
  have heq := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ Fact.out
    ((Lp.memLp (TauCeti.W1p.value V₀)).ae_eq hV₀_ae)
    (Lp.memLp (TauCeti.W1p.gradient V₀))
    ((TauCeti.W1p.hasWeakFDerivOn V₀).congr_ae hV₀_ae)
  rw [eLpNorm_congr_ae hV₀_ae.symm] at heq
  have htr : (domainW1pENorm Ω (qnn : ℝ≥0∞) v).toReal =
      ‖TauCeti.W1p.value V₀‖ + ‖TauCeti.W1p.gradient V₀‖ := by
    rw [heq, ENNReal.toReal_add (lp_eLpNorm_ne_top hΩ (TauCeti.W1p.value V₀))
        (lp_eLpNorm_ne_top hΩ (TauCeti.W1p.gradient V₀)),
      ← lp_norm_eq_toReal_eLpNorm hΩ (TauCeti.W1p.value V₀),
      ← lp_norm_eq_toReal_eLpNorm hΩ (TauCeti.W1p.gradient V₀)]
  rw [hq_eq, htr]
  exact TauCeti.W1p.norm_le_norm_value_add_norm_gradient V₀

private lemma exists_morrey_pullback_map {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (qnn : ℝ≥0) [Fact (1 ≤ (qnn : ℝ≥0∞))] (hq : (n : ℝ) < (qnn : ℝ)) :
    ∃ (C_mor : ℝ)
      (G : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (qnn : ℝ≥0∞) → EuclideanSpace ℝ (Fin n) → ℝ),
      0 < C_mor ∧
      (∀ V₀, ContinuousOn (G V₀) (closure Ω)) ∧
      (∀ V₀, ∀ x ∈ closure Ω, |G V₀ x| ≤ C_mor * ‖V₀‖) ∧
      (∀ V₀, G V₀ =ᵐ[volume.restrict Ω] TauCeti.W1p.value V₀) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let eN := TauCeti.PDE.splitFirstCoordEquiv hn1
  let EucSplit := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  let Ω' : Opens EucSplit := ⟨eN '' Ω, eN.toHomeomorph.isOpenMap _ hΩ.isOpen⟩
  have hΩ'_lip : (Ω' : Set EucSplit).IsLipschitzDomainWith 1 :=
    TauCeti.PDE.isLipschitzDomainWith_image_of_isSmoothBoundedDomain hn1 hΩ
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set EucSplit) :=
    eN.lipschitzWith.isBounded_image hΩ.isBounded
  have hpre : (Ω' : Set EucSplit) = eN.symm.toAffineIsometryEquiv ⁻¹' (Ωo : Set _) := by
    ext y
    simp only [Ω', Ωo, mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
  have hdim : (Module.finrank ℝ EucSplit : ℝ≥0) < qnn := by
    have hfr : Module.finrank ℝ EucSplit = n := by
      rw [← eN.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact_mod_cast (hfr.symm ▸ hq : (Module.finrank ℝ EucSplit : ℝ) < qnn)
  obtain ⟨T_mor, hT_mor_ae⟩ :=
    TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (p := qnn) hdim hΩ'_lip hΩ'_bdd
  let compL := TauCeti.W1p.compAffineIsometryEquivL (p := (qnn : ℝ≥0∞))
    eN.symm.toAffineIsometryEquiv hpre
  have hcl_sub : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ closure Ω →
      eN x ∈ closure (Ω' : Set EucSplit) := fun hx ↦
    image_closure_subset_closure_image eN.continuous ⟨_, hx, rfl⟩
  let eCl : closure Ω → closure (Ω' : Set EucSplit) := fun z ↦ ⟨eN z.1, hcl_sub z.2⟩
  have heCl_cont : Continuous eCl :=
    Continuous.subtype_mk (eN.continuous.comp continuous_subtype_val) _
  have hmp : MeasurePreserving eN (volume.restrict Ω) (volume.restrict (Ω' : Set EucSplit)) := by
    have hpre_Ω : Ω = eN ⁻¹' (Ω' : Set EucSplit) := by
      ext x
      change x ∈ Ω ↔ eN x ∈ eN '' Ω
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hx'eq⟩ ↦ eN.injective hx'eq ▸ hx'⟩
    conv_lhs => rw [hpre_Ω]
    exact eN.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  refine ⟨‖T_mor‖ + 1,
    fun V₀ x ↦ if hx : x ∈ closure Ω then T_mor (compL V₀) ⟨eN x, hcl_sub hx⟩ else 0,
    by positivity, fun V₀ ↦ ?_, fun V₀ x hx ↦ ?_, fun V₀ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert (T_mor (compL V₀)).continuous.comp heCl_cont using 1
    ext z
    exact dite_eq_left z.2
  · dsimp only
    rw [dite_eq_left hx]
    have h1 : |T_mor (compL V₀) ⟨eN x, hcl_sub hx⟩| ≤ ‖T_mor‖ * ‖compL V₀‖ :=
      holder_eval_abs_le_opNorm_aux T_mor (compL V₀) ⟨eN x, hcl_sub hx⟩
    have h2 : ‖compL V₀‖ ≤ ‖V₀‖ :=
      TauCeti.W1p.norm_compAffineIsometryEquivL_le eN.symm.toAffineIsometryEquiv hpre V₀
    calc |T_mor (compL V₀) ⟨eN x, hcl_sub hx⟩| ≤ ‖T_mor‖ * ‖compL V₀‖ := h1
      _ ≤ ‖T_mor‖ * ‖V₀‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg T_mor)
      _ ≤ (‖T_mor‖ + 1) * ‖V₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg V₀)
  · have h1 : ∀ᵐ y ∂volume.restrict (Ω' : Set EucSplit),
        ∀ hy : y ∈ (Ω' : Set EucSplit),
          T_mor (compL V₀) ⟨y, subset_closure hy⟩ = TauCeti.W1p.value (compL V₀) y :=
      ae_restrict_of_ae (hT_mor_ae (compL V₀))
    have h2 := TauCeti.W1p.value_compAffineIsometryEquivL_ae
      eN.symm.toAffineIsometryEquiv hpre V₀
    filter_upwards [hmp.quasiMeasurePreserving.ae h1, hmp.quasiMeasurePreserving.ae h2,
      ae_restrict_mem hΩ.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [dite_eq_left (subset_closure hxΩ)]
    have hx' : eN x ∈ (Ω' : Set EucSplit) := ⟨x, hxΩ, rfl⟩
    exact (hx1 hx').trans (hx2.trans (congrArg (TauCeti.W1p.value V₀) (eN.symm_apply_apply x)))

/-- **Uniform Morrey `W^{1,q}(Ω) ↪ C⁰(closure Ω)` (`q > n`) supremum bound**: on any smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), there exists `C_mor > 0` such that every
`v ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)` satisfies
`|v x| ≤ C_mor * (domainW1pENorm Ω (ENNReal.ofReal q) v).toReal` on `closure Ω`. -/
theorem exists_morrey_sup_bound_of_w1q {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q) :
    ∃ C_mor : ℝ, 0 < C_mor ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closure Ω) →
        MemDomainW1p Ω (ENNReal.ofReal q) v →
        ∀ x ∈ closure Ω,
          |v x| ≤ C_mor * (domainW1pENorm Ω (ENNReal.ofReal q) v).toReal := by
  have hq1 : 1 ≤ q := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let qnn : ℝ≥0 := ⟨q, by linarith⟩
  have hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
  have : Fact (1 ≤ (qnn : ℝ≥0∞)) := ⟨by rw [← hq_eq]; exact ENNReal.one_le_ofReal.mpr hq1⟩
  have hq_nn : (n : ℝ) < (qnn : ℝ) := hq
  obtain ⟨C_mor, G, hC_pos, hG_cont, hG_bd, hG_ae⟩ := exists_morrey_pullback_map hn hΩ qnn hq_nn
  refine ⟨C_mor, hC_pos, fun v hv_cont hv_w1q x hx ↦ ?_⟩
  have hv_mem' : MemDomainW1p Ω (qnn : ℝ≥0∞) v := by rwa [← hq_eq]
  obtain ⟨V₀, hV₀_ae⟩ := (memDomainW1p_iff_exists_w1p hΩ.isOpen (qnn : ℝ≥0∞)).mp hv_mem'
  have heq := eqOn_closure_of_ae_eq_open_aux hΩ.isOpen (hG_cont V₀) hv_cont
    ((hG_ae V₀).trans hV₀_ae) hx
  rw [← heq]
  exact (hG_bd V₀ x hx).trans
    (mul_le_mul_of_nonneg_left (w1p_norm_le_domainW1pENorm_toReal hΩ.isOpen hq_eq V₀ hV₀_ae)
      hC_pos.le)

end MorreySupBound

end PaperLib.Analysis.PDE

end
