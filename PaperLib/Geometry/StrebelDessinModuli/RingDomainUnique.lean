module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalLocalStructure

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniqueness of Strebel Ring Domains

Proves global uniqueness of ring domains for a Strebel differential `q.IsStrebelOn P L` on a
connected Hausdorff Riemann surface `X` with at least `3` poles (`3 ≤ P.card`):

1. `eqOn_of_mdifferentiableOn_of_eventuallyEq`: identity principle for holomorphic maps from an open
   preconnected subset of `ℂ` into a Hausdorff Riemann surface `X`.
2. `StrebelWitness.ringDomain_unique`: any two Strebel witnesses `W₁ W₂ : StrebelWitness q P L`
   have identical ring domains `W₁.U p = W₂.U p` (and hence identical critical sets) and their
   uniformizers `W₁.ψ p`, `W₂.ψ p` differ only by a constant unimodular rotation `u` (`‖u‖ = 1`).

## Main declarations

* `TauCeti.RiemannSurface.eqOn_of_mdifferentiableOn_of_eventuallyEq`
* `TauCeti.RiemannSurface.StrebelWitness.ringDomain_unique`
* `TauCeti.RiemannSurface.StrebelWitness.criticalSet_eq`
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C''' : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### 1. Identity Principle and Analytic Continuation -/

section IdentityPrinciple

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- Identity principle for holomorphic maps from an open preconnected subset `U ⊆ ℂ` into a
Hausdorff Riemann surface `X`: if `F₁, F₂` are `MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)` on `U` and agree on
a neighborhood of some `z₀ ∈ U`, then they agree on all of `U`. -/
theorem eqOn_of_mdifferentiableOn_of_eventuallyEq [IsManifold 𝓘(ℂ) 1 X]
    {U : Set ℂ} {F₁ F₂ : ℂ → X} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hF₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₁ U) (hF₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₂ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq : F₁ =ᶠ[𝓝 z₀] F₂) :
    Set.EqOn F₁ F₂ U := by
  let A : Set ℂ := {z ∈ U | F₁ =ᶠ[𝓝 z] F₂}
  have hsub : U ⊆ A := subset_of_isPreconnected_clopen (S := U) (A := A) hU_conn
    (fun _ h ↦ h.1) ⟨hz₀, heq⟩
    (fun a ha ↦ by
      obtain ⟨V, hVsub, hVopen, haV⟩ := mem_nhds_iff.mp ha.2
      exact ⟨U ∩ V, hU_open.inter hVopen, ⟨ha.1, haV⟩, fun z hz ↦
        ⟨hz.1, Filter.eventually_of_mem (hVopen.mem_nhds hz.2.2) hVsub⟩⟩)
    (fun z hzU hzcl ↦ by
      have hFz : F₁ z = F₂ z := by
        have hlim1 : Tendsto F₁ (𝓝[A] z) (𝓝 (F₁ z)) :=
          (hF₁.continuousOn.continuousAt (hU_open.mem_nhds hzU)).tendsto.mono_left
            nhdsWithin_le_nhds
        have hlim2 : Tendsto F₁ (𝓝[A] z) (𝓝 (F₂ z)) :=
          ((hF₂.continuousOn.continuousAt (hU_open.mem_nhds hzU)).tendsto.mono_left
            nhdsWithin_le_nhds).congr'
            (eventually_nhdsWithin_of_forall fun a ha ↦ ha.2.self_of_nhds.symm)
        have : (𝓝[A] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
        exact tendsto_nhds_unique hlim1 hlim2
      let c := chartAt ℂ (F₁ z)
      have hV1 : IsOpen (U ∩ F₁ ⁻¹' c.source) :=
        hF₁.continuousOn.isOpen_inter_preimage hU_open c.open_source
      have hV2 : IsOpen (U ∩ F₂ ⁻¹' c.source) :=
        hF₂.continuousOn.isOpen_inter_preimage hU_open c.open_source
      have hVeq : U ∩ F₁ ⁻¹' c.source ∩ F₂ ⁻¹' c.source =
          (U ∩ F₁ ⁻¹' c.source) ∩ (U ∩ F₂ ⁻¹' c.source) := by
        ext w; simp only [mem_inter_iff]; tauto
      have hVopen : IsOpen (U ∩ F₁ ⁻¹' c.source ∩ F₂ ⁻¹' c.source) := hVeq ▸ hV1.inter hV2
      have hzV : z ∈ U ∩ F₁ ⁻¹' c.source ∩ F₂ ⁻¹' c.source :=
        ⟨⟨hzU, mem_chart_source ℂ (F₁ z)⟩, by rw [mem_preimage, ← hFz]; exact mem_chart_source ℂ _⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen z hzV
      have hdiff1 : DifferentiableOn ℂ (c ∘ F₁) (Metric.ball z ε) := fun w hw ↦ by
        have hwV := hball hw
        have hmd := (mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
          (F₁ z)) hwV.1.2).comp w ((hF₁ w hwV.1.1).mdifferentiableAt (hU_open.mem_nhds hwV.1.1))
        exact hmd.differentiableAt.differentiableWithinAt
      have hdiff2 : DifferentiableOn ℂ (c ∘ F₂) (Metric.ball z ε) := fun w hw ↦ by
        have hwV := hball hw
        have hmd := (mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
          (F₁ z)) hwV.2).comp w ((hF₂ w hwV.1.1).mdifferentiableAt (hU_open.mem_nhds hwV.1.1))
        exact hmd.differentiableAt.differentiableWithinAt
      have hana1 : AnalyticOnNhd ℂ (c ∘ F₁) (Metric.ball z ε) :=
        hdiff1.analyticOnNhd Metric.isOpen_ball
      have hana2 : AnalyticOnNhd ℂ (c ∘ F₂) (Metric.ball z ε) :=
        hdiff2.analyticOnNhd Metric.isOpen_ball
      obtain ⟨a, haA, hdist⟩ := Metric.mem_closure_iff.mp hzcl ε hε
      have ha_ball : a ∈ Metric.ball z ε := by rwa [Metric.mem_ball, dist_comm]
      have hev_c : (c ∘ F₁) =ᶠ[𝓝 a] (c ∘ F₂) := haA.2.mono fun w hw ↦ congrArg c hw
      have heq_c : Set.EqOn (c ∘ F₁) (c ∘ F₂) (Metric.ball z ε) :=
        hana1.eqOn_of_preconnected_of_eventuallyEq hana2 (convex_ball z ε).isPreconnected
          ha_ball hev_c
      refine ⟨hzU, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
        fun w hw ↦ ?_⟩
      have hwV := hball hw
      have hcw := congrArg c.symm (heq_c hw)
      simpa only [Function.comp_apply, c.left_inv hwV.1.2, c.left_inv hwV.2] using hcw)
  exact fun z hz ↦ (hsub hz).2.self_of_nhds

/-- Helper: there exists a third element in any finset of cardinality at least `3`. -/
theorem exists_third_mem {α : Type*} {P : Finset α} (hP : 3 ≤ P.card)
    (a b : α) : ∃ c ∈ P, c ≠ a ∧ c ≠ b := by
  classical
  have hsub : (P.erase a |>.erase b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : (P.erase a |>.erase b).card = 0 := by rw [hemp, Finset.card_empty]
    have h1 : P.card - 1 ≤ (P.erase a).card := Finset.pred_card_le_card_erase
    have h2 : (P.erase a).card - 1 ≤ ((P.erase a).erase b).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨c, hc⟩ := hsub
  exact ⟨c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc⟩

/-- Helper: if `e^{i t} = 1` with `0 < t`, then `2 π ≤ t`. -/
theorem two_pi_le_of_exp_I_mul_eq_one {t : ℝ} (ht : 0 < t)
    (hexp : Complex.exp (Complex.I * (t : ℂ)) = 1) : 2 * Real.pi ≤ t := by
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨n, hn⟩ := hexp
  have ht_eq : t = (n : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, add_zero, sub_zero, Complex.intCast_re,
      Complex.intCast_im, mul_zero, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hn_pos : (0 : ℤ) < n := by
    by_contra hle
    push Not at hle
    have hnr : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    have : t ≤ 0 := by rw [ht_eq]; exact mul_nonpos_of_nonpos_of_nonneg hnr (by positivity)
    linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  nlinarith [Real.pi_pos]

/-- Helper: surjectivity of `t ↦ C * exp (ε i α t)` onto the unit circle on `[0, T]` once
`2 π ≤ α * T`. -/
theorem exists_mem_Icc_exp_eq {C w : ℂ} {α T ε : ℝ} (hC : ‖C‖ = 1) (hw : ‖w‖ = 1)
    (hα : 0 < α) (hαT : 2 * Real.pi ≤ α * T) (hε : ε = 1 ∨ ε = -1) :
    ∃ t ∈ Icc 0 T, C * Complex.exp ((ε : ℂ) * Complex.I * (α : ℂ) * (t : ℂ)) = w := by
  have hC0 : C ≠ 0 := by intro h; rw [h, norm_zero] at hC; norm_num at hC
  let u : ℂ := w / C
  have hu_norm : ‖u‖ = 1 := by simp [u, hw, hC]
  let θ : ℝ := if 0 ≤ u.arg then u.arg else u.arg + 2 * Real.pi
  have hθ_nonneg : 0 ≤ θ := by
    dsimp only [θ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg u]
  have hθ_le : θ ≤ 2 * Real.pi := by
    dsimp only [θ]
    split_ifs with h
    · linarith [Complex.arg_le_pi u]
    · linarith
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at hpolar
    dsimp only [θ]
    split_ifs with h
    · exact hpolar
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I from rfl,
        Complex.exp_two_pi_mul_I, mul_one]
      exact hpolar
  rcases hε with rfl | rfl
  · refine ⟨θ / α, ⟨div_nonneg hθ_nonneg hα.le, (div_le_iff₀ hα).mpr (by nlinarith)⟩, ?_⟩
    have harg : ((1 : ℝ) : ℂ) * Complex.I * (α : ℂ) * ((θ / α : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']
    rw [harg, hexp_θ, mul_div_cancel₀ _ hC0]
  · let θ' : ℝ := 2 * Real.pi - θ
    have hθ'_nn : 0 ≤ θ' := by linarith
    have hθ'_le : θ' ≤ 2 * Real.pi := by linarith
    refine ⟨θ' / α, ⟨div_nonneg hθ'_nn hα.le, (div_le_iff₀ hα).mpr (by nlinarith)⟩, ?_⟩
    have harg : ((-1 : ℝ) : ℂ) * Complex.I * (α : ℂ) * ((θ' / α : ℝ) : ℂ) =
        (θ : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I := by
      dsimp only [θ']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']; ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hexp_θ, mul_div_cancel₀ _ hC0]

end IdentityPrinciple

/-! ### 2. Uniqueness of Ring Domains -/

section RingDomainUnique

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

omit [T2Space X] in
/-- Near a pole `p ∈ P`, the transition map `W₂.ψ p ∘ W₁.φ p` between two Strebel witnesses is
linear: `W₂.ψ p (W₁.φ p z) = u * z` for a nonzero constant `u`. -/
private theorem exists_scale_near_zero
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (W₁ W₂ : StrebelWitness q P L) (p : P) :
    ∃ (u : ℂ) (δ : ℝ), u ≠ 0 ∧ 0 < δ ∧ δ ≤ min 1 ‖u‖⁻¹ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) δ, W₁.φ p z ∈ W₂.U p ∧ W₂.ψ p (W₁.φ p z) = u * z := by
  have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  have hLpC : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLp.ne'
  have hopen_pre : IsOpen (Metric.ball (0 : ℂ) 1 ∩ W₁.φ p ⁻¹' W₂.U p) :=
    (W₁.continuousOn_φ p).isOpen_inter_preimage Metric.isOpen_ball (W₂.isOpen_U p)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩ W₁.φ p ⁻¹' W₂.U p :=
    ⟨Metric.mem_ball_self zero_lt_one, by rw [mem_preimage, W₁.φ_zero]; exact W₂.mem_U p⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
  let f : ℂ → ℂ := W₂.ψ p ∘ W₁.φ p
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) δ₀) := fun z hz ↦ by
    have hz' := hδ₀_sub hz
    have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W₁.φ p) z :=
      (W₁.mdiff_φ p z hz'.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz'.1)
    have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W₂.ψ p) (W₁.φ p z) :=
      (W₂.mdiff_ψ p _ hz'.2).mdifferentiableAt ((W₂.isOpen_U p).mem_nhds hz'.2)
    exact (hmd2.comp z hmd1).differentiableAt.differentiableWithinAt
  have hf_ana : AnalyticAt ℂ f 0 :=
    hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos))
  have hf0 : f 0 = 0 := by
    simp only [f, Function.comp_apply, W₁.φ_zero, W₂.ψ_pole]
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) δ₀, z ≠ 0 → f z ≠ 0 := fun z hz hz0 hf0z ↦ by
    have hz' := hδ₀_sub hz
    have hφeq : W₁.φ p z = p.1 := (W₂.ψ_eq_zero_iff hz'.2).mp hf0z
    have h1 := W₁.leftInvOn p hz'.1
    rw [hφeq, W₁.ψ_pole] at h1
    exact hz0 h1.symm
  -- On `ball 0 δ₀ \ {0}`, pulling back `q` gives `(z * f'(z))^2 = f(z)^2`.
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) δ₀, z ≠ 0 → (z * deriv f z) ^ 2 = (f z) ^ 2 := by
    intro z hz hz0
    have hz' := hδ₀_sub hz
    have hf_ball : f z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨W₂.mapsTo_ψ p hz'.2, hf_ne z hz hz0⟩
    have hmd_f : DifferentiableAt ℂ f z := hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hmd_φ2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W₂.φ p) (f z) :=
      (W₂.mdiff_φ p _ hf_ball.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hf_ball.1)
    have hφ_eq : W₁.φ p =ᶠ[𝓝 z] W₂.φ p ∘ f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact (W₂.rightInvOn p (hδ₀_sub hw).2).symm
    have hcoeff_eq : (q.pullback (W₁.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
        (q.pullback (W₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (f z) * deriv f z ^ 2 := by
      have h0 : (OpenPartialHomeomorph.refl ℂ).symm z = z := rfl
      have h1 : (q.pullback (W₁.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
          (q.pullback (W₂.φ p ∘ f)).coeff (OpenPartialHomeomorph.refl ℂ) z := by
        simp only [QuadraticDifferential.coeff_def]; rw [h0, q.pullback_congr_apply hφ_eq]
      have h2 : (q.pullback (W₂.φ p ∘ f)).coeff (OpenPartialHomeomorph.refl ℂ) z =
          ((q.pullback (W₂.φ p)).pullback f).coeff (OpenPartialHomeomorph.refl ℂ) z := by
        simp only [QuadraticDifferential.coeff_def]
        rw [h0, q.pullback_comp_apply hmd_f.mdifferentiableAt hmd_φ2]
      have hpb := (q.pullback (W₂.φ p)).coeff_pullback refl_mem_maximalAtlas_one
        refl_mem_maximalAtlas_one (mem_univ z) (mem_univ (f z)) hmd_f.mdifferentiableAt
      rw [h1, h2]
      simpa only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
        id_eq, Function.comp_id, Function.id_comp, Function.comp_apply] using hpb
    rw [W₁.coeff_pullback_φ p z ⟨hz'.1, hz0⟩, W₂.coeff_pullback_φ p (f z) hf_ball] at hcoeff_eq
    have hfz0 : f z ≠ 0 := hf_ball.2
    field_simp [hz0, hfz0] at hcoeff_eq
    linear_combination hcoeff_eq
  -- Factor `f z = z ^ m * h z` near `0` with `h 0 ≠ 0` and deduce `m = 1`.
  have hord_ne_top : analyticOrderAt f 0 ≠ ⊤ := by
    intro htop
    have hev : f =ᶠ[𝓝 (0 : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.mp hev
    let z₁ : ℂ := ((min δ₀ r / 2 : ℝ) : ℂ)
    have hm_pos : 0 < min δ₀ r / 2 := div_pos (lt_min hδ₀_pos hr) two_pos
    have hz₁0 : z₁ ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    have hz₁_norm : ‖z₁‖ = min δ₀ r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
    have hz₁_δ : z₁ ∈ Metric.ball (0 : ℂ) δ₀ := by
      rw [mem_ball_zero_iff, hz₁_norm]; linarith [min_le_left δ₀ r]
    have hz₁_r : dist z₁ 0 < r := by
      rw [dist_zero_right, hz₁_norm]; linarith [min_le_right δ₀ r]
    exact hf_ne z₁ hz₁_δ hz₁0 (hrsub hz₁_r)
  lift analyticOrderAt f 0 to ℕ using hord_ne_top with m hm
  obtain ⟨h, hh_ana, hh0, hfh⟩ := hf_ana.analyticOrderAt_eq_natCast.mp hm.symm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 := hfh.self_of_nhds
    simp only [hm_eq, pow_zero, one_smul, hf0] at h0
    exact hh0 h0.symm
  have hsq_h : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ((m : ℂ) * h z + z * deriv h z) ^ 2 = (h z) ^ 2 := by
    have hev_nhds := eventually_eventually_nhds.mpr hfh
    have hball_nhds : Metric.ball (0 : ℂ) δ₀ ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos)
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz,
      nhdsWithin_le_nhds hev_nhds, nhdsWithin_le_nhds hfh,
      nhdsWithin_le_nhds hh_ana.eventually_analyticAt, nhdsWithin_le_nhds hball_nhds]
      with z hz0 hevf hfz hhz hzball
    have hderiv_f : deriv f z = (m : ℂ) * z ^ (m - 1) * h z + z ^ m * deriv h z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := by
        simpa using (hasDerivAt_id z).fun_pow m
      have hprod := hpow.fun_mul hhz.differentiableAt.hasDerivAt
      have hevf' : f =ᶠ[𝓝 z] fun x ↦ x ^ m * h x :=
        hevf.mono fun x hx ↦ by simpa only [sub_zero, smul_eq_mul] using hx
      simpa only [Function.comp_apply, id_eq] using (hprod.congr_of_eventuallyEq hevf').deriv
    have hzm : z * z ^ (m - 1) = z ^ m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [pow_succ, mul_comm]
    have hzf : z * deriv f z = z ^ m * ((m : ℂ) * h z + z * deriv h z) := by
      rw [hderiv_f]; linear_combination (m : ℂ) * h z * hzm
    have hode_z := hode z hzball hz0
    simp only [sub_zero, smul_eq_mul] at hfz
    rw [hzf, hfz, mul_pow, mul_pow] at hode_z
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero m hz0)) hode_z
  have hm_eq_one : m = 1 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ ((m : ℂ) * h z + z * deriv h z) ^ 2) 0 :=
      (((continuousAt_const.mul hh_ana.continuousAt).add
        (continuousAt_id.mul hh_ana.deriv.continuousAt)).pow 2)
    have hlim1 : Tendsto (fun z : ℂ ↦ ((m : ℂ) * h z + z * deriv h z) ^ 2) (𝓝[≠] 0)
        (𝓝 (((m : ℂ) * h 0) ^ 2)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun z : ℂ ↦ ((m : ℂ) * h z + z * deriv h z) ^ 2) (𝓝[≠] 0)
        (𝓝 (h 0 ^ 2)) :=
      ((hh_ana.continuousAt.pow 2).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hsq_h.mono fun _ hx ↦ hx.symm)
    have heq := tendsto_nhds_unique hlim1 hlim2
    rw [mul_pow] at heq
    have hm2 : (m : ℂ) ^ 2 = 1 := by
      have := mul_right_cancel₀ (pow_ne_zero 2 hh0) (heq.trans (one_mul _).symm)
      exact this
    have hm2_nat : m * m = 1 := by
      have : ((m * m : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by simpa [sq] using hm2
      exact Nat.cast_injective this
    nlinarith
  subst hm_eq_one
  -- Now `f z = z * h z` and `(h z + z * h'(z))^2 = h(z)^2`; near `0`, `h'(z) = 0`, so `h` is const.
  have hdh_zero : ∀ᶠ z in 𝓝 (0 : ℂ), deriv h z = 0 := by
    have hne_neg : ∀ᶠ z in 𝓝 (0 : ℂ), (h z + z * deriv h z) ≠ -(h z) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ h z + z * deriv h z + h z) 0 :=
        (hh_ana.continuousAt.add (continuousAt_id.mul hh_ana.deriv.continuousAt)).add
          hh_ana.continuousAt
      have hne0 : h 0 + 0 * deriv h 0 + h 0 ≠ 0 := by
        simpa [two_mul] using mul_ne_zero two_ne_zero hh0
      exact (hcont.eventually_ne hne0).mono fun z hz hneg ↦
        hz (by linear_combination hneg)
    have hdh_punc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv h z = 0 := by
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz,
        hsq_h, nhdsWithin_le_nhds hne_neg] with z hz0 hsq hnn
      simp only [Nat.cast_one, one_mul] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · have hzd : z * deriv h z = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hzd).resolve_left hz0
      · exact absurd h2 hnn
    have hdh0 : deriv h 0 = 0 :=
      tendsto_nhds_unique (hh_ana.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hdh_punc.mono fun _ hx ↦ hx.symm))
    rw [eventually_nhdsWithin_iff] at hdh_punc
    filter_upwards [hdh_punc] with z hz
    by_cases hz0 : z = 0
    · rw [hz0, hdh0]
    · exact hz hz0
  have hball_all : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ Metric.ball (0 : ℂ) δ₀ ∧ f z = z * h z ∧ AnalyticAt ℂ h z ∧ deriv h z = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos), hfh,
      hh_ana.eventually_analyticAt, hdh_zero] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, by simpa using hz2, hz3, hz4⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hball_all
  let δ : ℝ := min δ₁ (min 1 ‖h 0‖⁻¹)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr hh0)))
  have hh_const : ∀ z ∈ Metric.ball (0 : ℂ) δ, h z = h 0 := fun z hz ↦ by
    have hball_sub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) δ₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 δ).isPreconnected
      (fun w hw ↦ (hδ₁_sub (hball_sub hw)).2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hδ₁_sub (hball_sub hw)).2.2.2) hz (Metric.mem_ball_self hδ_pos)
  refine ⟨h 0, δ, hh0, hδ_pos, min_le_right _ _, fun z hz ↦ ?_⟩
  have hz₁ : dist z 0 < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
  have hprops := hδ₁_sub hz₁
  refine ⟨(hδ₀_sub hprops.1).2, ?_⟩
  change f z = h 0 * z
  rw [hprops.2.1, hh_const z hz, mul_comm]

omit [T2Space X] in
/-- Explicit regular flat chart of uniform radius `r₀ > 0` around every point
`W.φ p (R₁ * exp (i θ))` on the circle of radius `R₁ ∈ (0, 1)` inside a ring domain `W.U p`. -/
private theorem exists_ringCircle_flatChart [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (W : StrebelWitness q P L) (p : P)
    {R₁ : ℝ} (hR₁_pos : 0 < R₁) (hR₁_lt : R₁ < 1) :
    let α : ℝ := 2 * Real.pi / L p.1
    let r₀ : ℝ := min (L p.1 / 4) ((-Real.log R₁) / (2 * α))
    0 < r₀ ∧ R₁ * Real.exp (α * r₀) < 1 ∧
      ∀ θ : ℝ, ∃ e : OpenPartialHomeomorph X ℂ,
        e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
        e.target = Metric.ball 0 r₀ ∧
        e.source ⊆ (P : Set X)ᶜ ∧
        W.φ p ((R₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ e.source ∧
        e (W.φ p ((R₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) r₀,
          e.symm ζ = W.φ p ((R₁ : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)))) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) r₀, q.coeff e ζ = 1) := by
  intro α r₀
  have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  have hα_pos : 0 < α := div_pos (by positivity) hLp
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁_pos.ne'
  have hlog_neg : Real.log R₁ < 0 := Real.log_neg hR₁_pos hR₁_lt
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (div_pos (neg_pos.mpr hlog_neg) (by positivity))
  have hαr₀_pi : α * r₀ ≤ Real.pi / 2 := by
    have hle : r₀ ≤ L p.1 / 4 := min_le_left _ _
    calc α * r₀ ≤ (2 * Real.pi / L p.1) * (L p.1 / 4) :=
          mul_le_mul_of_nonneg_left hle hα_pos.le
      _ = Real.pi / 2 := by field_simp [hLp.ne']; ring
  have hR₂_lt : R₁ * Real.exp (α * r₀) < 1 := by
    have hle : r₀ ≤ (-Real.log R₁) / (2 * α) := min_le_right _ _
    have hmul : α * r₀ < -Real.log R₁ := by
      have h1 : α * r₀ ≤ (-Real.log R₁) / 2 := by
        calc α * r₀ ≤ α * ((-Real.log R₁) / (2 * α)) :=
              mul_le_mul_of_nonneg_left hle hα_pos.le
          _ = (-Real.log R₁) / 2 := by field_simp [hα_pos.ne']
      linarith
    calc R₁ * Real.exp (α * r₀) < R₁ * Real.exp (-Real.log R₁) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hmul) hR₁_pos
      _ = R₁ * R₁⁻¹ := by rw [Real.exp_neg, Real.exp_log hR₁_pos]
      _ = 1 := mul_inv_cancel₀ hR₁_pos.ne'
  refine ⟨hr₀_pos, hR₂_lt, fun θ ↦ ?_⟩
  let E : ℂ → ℂ := fun ζ ↦ (R₁ : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ))
  let rot : ℂ := (R₁⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let invE : ℂ → ℂ := fun z ↦ (Complex.I * (α : ℂ))⁻¹ * Complex.log (rot * z)
  have hrot_mul_E : ∀ ζ : ℂ, rot * E ζ = Complex.exp (Complex.I * (α : ℂ) * ζ) := fun ζ ↦ by
    dsimp only [rot, E]
    calc (R₁⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
            ((R₁ : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)))
        = ((R₁⁻¹ : ℂ) * (R₁ : ℂ)) *
            (Complex.exp (-Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ))) := by ring
      _ = 1 * Complex.exp (-Complex.I * (θ : ℂ) + Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)) := by
            rw [inv_mul_cancel₀ hR₁C, ← Complex.exp_add]
      _ = Complex.exp (Complex.I * (α : ℂ) * ζ) := by rw [one_mul]; congr 1; ring
  have hE_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, E ζ ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    refine ⟨?_, mul_ne_zero hR₁C (Complex.exp_ne_zero _)⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le,
      Complex.norm_exp]
    have hre : (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)).re = -(α * ζ.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have him_le : -(α * ζ.im) ≤ α * r₀ := by
      have h1 : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
      have h2 : -r₀ ≤ ζ.im := by linarith [neg_abs_le ζ.im]
      nlinarith
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him_le) hR₁_pos.le) hR₂_lt
  have hrotE_re : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, 0 < (rot * E ζ).re := by
    intro ζ hζ
    rw [hrot_mul_E, Complex.exp_re]
    have him : (Complex.I * (α : ℂ) * ζ).im = α * ζ.re := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [him]
    have hre_lt : |ζ.re| < r₀ :=
      lt_of_le_of_lt (Complex.abs_re_le_norm ζ) (mem_ball_zero_iff.mp hζ)
    have h1 : -(Real.pi / 2) < α * ζ.re ∧ α * ζ.re < Real.pi / 2 := by
      have h2 : |α * ζ.re| < α * r₀ := by
        rw [abs_mul, abs_of_pos hα_pos]; exact mul_lt_mul_of_pos_left hre_lt hα_pos
      exact ⟨by linarith [neg_abs_le (α * ζ.re)], by linarith [le_abs_self (α * ζ.re)]⟩
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h1)
  have hinvE_E : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, invE (E ζ) = ζ := by
    intro ζ hζ
    dsimp only [invE]
    rw [hrot_mul_E]
    have hre_lt : |ζ.re| < r₀ :=
      lt_of_le_of_lt (Complex.abs_re_le_norm ζ) (mem_ball_zero_iff.mp hζ)
    have him_eq : (Complex.I * (α : ℂ) * ζ).im = α * ζ.re := by
      simp [Complex.mul_re, Complex.mul_im]
    have him_bounds : -Real.pi < (Complex.I * (α : ℂ) * ζ).im ∧
        (Complex.I * (α : ℂ) * ζ).im ≤ Real.pi := by
      rw [him_eq]
      have h2 : |α * ζ.re| < α * r₀ := by
        rw [abs_mul, abs_of_pos hα_pos]; exact mul_lt_mul_of_pos_left hre_lt hα_pos
      exact ⟨by linarith [neg_abs_le (α * ζ.re), Real.pi_pos],
        by linarith [le_abs_self (α * ζ.re), Real.pi_pos]⟩
    rw [Complex.log_exp him_bounds.1 him_bounds.2, inv_mul_cancel_left₀
      (mul_ne_zero Complex.I_ne_zero hαC)]
  let S : Set X :=
    {x ∈ W.U p | 0 < (rot * W.ψ p x).re ∧ invE (W.ψ p x) ∈ Metric.ball (0 : ℂ) r₀}
  have hS_open : IsOpen S := by
    let U₁ : Set X := W.U p ∩ (fun x ↦ (rot * W.ψ p x).re) ⁻¹' Ioi 0
    have hU₁_open : IsOpen U₁ :=
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (W.continuousOn_ψ p))).isOpen_inter_preimage
        (W.isOpen_U p) isOpen_Ioi
    have hinv_cont : ContinuousOn (fun x ↦ invE (W.ψ p x)) U₁ := by
      intro x hx
      have hψc := (W.continuousOn_ψ p).continuousAt ((W.isOpen_U p).mem_nhds hx.1)
      have hlogc : ContinuousAt Complex.log (rot * W.ψ p x) :=
        (Complex.hasDerivAt_log (Or.inl hx.2)).continuousAt
      have hc : ContinuousAt (fun y ↦ invE (W.ψ p y)) x :=
        continuousAt_const.mul
          (ContinuousAt.comp (f := fun y ↦ rot * W.ψ p y) hlogc (continuousAt_const.mul hψc))
      exact hc.continuousWithinAt
    have hSeq : S = U₁ ∩ (fun x ↦ invE (W.ψ p x)) ⁻¹' Metric.ball (0 : ℂ) r₀ := by
      ext x
      simp only [S, U₁, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, and_assoc]
    rw [hSeq]
    exact hinv_cont.isOpen_inter_preimage hU₁_open Metric.isOpen_ball
  let e : OpenPartialHomeomorph X ℂ :=
    { toFun := fun x ↦ invE (W.ψ p x)
      invFun := fun ζ ↦ W.φ p (E ζ)
      source := S
      target := Metric.ball (0 : ℂ) r₀
      map_source' := fun _ hx ↦ hx.2.2
      map_target' := fun ζ hζ ↦ by
        refine ⟨W.mapsTo_φ p (hE_ball ζ hζ).1, ?_, ?_⟩
        · rw [W.leftInvOn p (hE_ball ζ hζ).1]; exact hrotE_re ζ hζ
        · rw [W.leftInvOn p (hE_ball ζ hζ).1, hinvE_E ζ hζ]; exact hζ
      left_inv' := fun x hx ↦ by
        have hre : 0 < (rot * W.ψ p x).re := hx.2.1
        have hne : rot * W.ψ p x ≠ 0 := fun h0 ↦ by
          rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
        have hEinv : E (invE (W.ψ p x)) = W.ψ p x := by
          dsimp only [E, invE]
          rw [mul_add, ← mul_assoc, mul_inv_cancel_left₀ (mul_ne_zero Complex.I_ne_zero hαC),
            Complex.exp_add, Complex.exp_log hne]
          dsimp only [rot]
          calc (R₁ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) *
                  ((R₁⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * W.ψ p x))
              = ((R₁ : ℂ) * (R₁⁻¹ : ℂ)) *
                  (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
                  W.ψ p x := by ring
            _ = 1 * Complex.exp (Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ)) * W.ψ p x := by
                  rw [mul_inv_cancel₀ hR₁C, ← Complex.exp_add]
            _ = W.ψ p x := by simp
        rw [hEinv, W.rightInvOn p hx.1]
      right_inv' := fun ζ hζ ↦ by
        rw [W.leftInvOn p (hE_ball ζ hζ).1, hinvE_E ζ hζ]
      open_source := hS_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := fun x hx ↦ by
        have hψc := (W.continuousOn_ψ p).continuousAt ((W.isOpen_U p).mem_nhds hx.1)
        have hlogc : ContinuousAt Complex.log (rot * W.ψ p x) :=
          (Complex.hasDerivAt_log (Or.inl hx.2.1)).continuousAt
        exact (continuousAt_const.mul (ContinuousAt.comp (f := fun y ↦ rot * W.ψ p y) hlogc
          (continuousAt_const.mul hψc))).continuousWithinAt
      continuousOn_invFun := by
        have hEc : Continuous E :=
          continuous_const.mul (continuous_const.mul (continuous_const.add
            (continuous_const.mul continuous_id))).cexp
        exact (W.continuousOn_φ p).comp hEc.continuousOn (fun ζ hζ ↦ (hE_ball ζ hζ).1) }
  have hmd_e : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := fun x hx ↦ by
    have hψd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W.ψ p) x :=
      (W.mdiff_ψ p x hx.1).mdifferentiableAt ((W.isOpen_U p).mem_nhds hx.1)
    have hinv_d : DifferentiableAt ℂ invE (W.ψ p x) := by
      have hlogd : HasDerivAt Complex.log (rot * W.ψ p x)⁻¹ (rot * W.ψ p x) :=
        Complex.hasDerivAt_log (Or.inl hx.2.1)
      have hmul : HasDerivAt (fun z : ℂ ↦ rot * z) rot (W.ψ p x) := by
        simpa using (hasDerivAt_id (W.ψ p x)).const_mul rot
      exact ((hlogd.comp (W.ψ p x) hmul).const_mul (Complex.I * (α : ℂ))⁻¹).differentiableAt
    exact (hinv_d.mdifferentiableAt.comp x hψd).mdifferentiableWithinAt
  have hE_hasDeriv : ∀ ζ : ℂ, HasDerivAt E (Complex.I * (α : ℂ) * E ζ) ζ := fun ζ ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * ((θ : ℂ) + (α : ℂ) * w))
        (Complex.I * (α : ℂ)) ζ := by
      have hlin : HasDerivAt (fun w : ℂ ↦ (θ : ℂ) + (α : ℂ) * w) (α : ℂ) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (α : ℂ)).const_add (θ : ℂ)
      simpa using hlin.const_mul Complex.I
    have h2 := (Complex.hasDerivAt_exp _).comp ζ h1
    have h3 : HasDerivAt E
        ((R₁ : ℂ) * (Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)) * (Complex.I * (α : ℂ))))
        ζ := h2.const_mul (R₁ : ℂ)
    have hder : Complex.I * (α : ℂ) * E ζ =
        (R₁ : ℂ) * (Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ)) * (Complex.I * (α : ℂ))) := by
      dsimp only [E]; ring
    rwa [hder]
  have hmd_esym : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := fun ζ hζ ↦ by
    have hφd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W.φ p) (E ζ) :=
      (W.mdiff_φ p _ (hE_ball ζ hζ).1).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds (hE_ball ζ hζ).1)
    exact (hφd.comp ζ (hE_hasDeriv ζ).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    mem_maximalAtlas_one_of_mdifferentiableOn hmd_e hmd_esym
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self hr₀_pos
  have hxθ_eq : e.symm 0 = W.φ p ((R₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    change W.φ p (E 0) = _
    simp [E]
  refine ⟨e, he_max, rfl, fun x hx hp ↦ ?_, hxθ_eq ▸ e.map_target h0_mem,
    by rw [← hxθ_eq, e.right_inv h0_mem], fun _ _ ↦ rfl, fun ζ hζ ↦ ?_⟩
  · have hxU : x ∈ W.U p := hx.1
    by_cases hxp : x = p.1
    · have hre := hx.2.1
      rw [hxp, W.ψ_pole, mul_zero, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    · have hp_mem : x ∈ W.U ⟨x, hp⟩ := W.mem_U ⟨x, hp⟩
      exact Set.disjoint_left.mp
        (W.pairwise_disjoint (fun heq ↦ hxp (congrArg Subtype.val heq).symm)) hxU hp_mem
  · -- Compute `q.coeff e ζ = 1` via `q.coeff_pullback` along `e.symm = W.φ p ∘ E`.
    have hE_z := hE_ball ζ hζ
    have hmd_φ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W.φ p) (E ζ) :=
      (W.mdiff_φ p _ hE_z.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hE_z.1)
    have hmd_E : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E ζ :=
      (hE_hasDeriv ζ).differentiableAt.mdifferentiableAt
    have hpb1 := q.coeff_pullback (φ := e.symm) refl_mem_maximalAtlas_one he_max
      (mem_univ ζ) (e.map_target hζ) (hmd_esym.mdifferentiableAt (Metric.isOpen_ball.mem_nhds hζ))
    have hcomp_id : ((e ∘ e.symm) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 ζ] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with u hu
      exact e.right_inv hu
    simp only [OpenPartialHomeomorph.refl_apply, id_eq, e.right_inv hζ] at hpb1
    rw [hcomp_id.deriv_eq, deriv_id ζ, one_pow, mul_one] at hpb1
    have hpb2 := (q.pullback (W.φ p)).coeff_pullback refl_mem_maximalAtlas_one
      refl_mem_maximalAtlas_one (mem_univ ζ) (mem_univ (E ζ)) hmd_E
    have hcomp_pb : (q.pullback e.symm).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
        ((q.pullback (W.φ p)).pullback E).coeff (OpenPartialHomeomorph.refl ℂ) ζ := by
      change (q.pullback (W.φ p ∘ E)).coeff (OpenPartialHomeomorph.refl ℂ) ζ = _
      have h0 : (OpenPartialHomeomorph.refl ℂ).symm ζ = ζ := rfl
      simp only [QuadraticDifferential.coeff_def]
      rw [h0, q.pullback_comp_apply hmd_E hmd_φ]
    rw [← hpb1, hcomp_pb]
    have hpb2' : ((q.pullback (W.φ p)).pullback E).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
        (q.pullback (W.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (E ζ) * deriv E ζ ^ 2 := by
      simpa only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
        id_eq, Function.comp_id, Function.id_comp, Function.comp_apply] using hpb2
    rw [hpb2', W.coeff_pullback_φ p _ hE_z, (hE_hasDeriv ζ).deriv]
    have hLpC : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLp.ne'
    have hE0 : E ζ ≠ 0 := hE_z.2
    have hI : (Complex.I * (α : ℂ) * E ζ) ^ 2 = -((α : ℂ) ^ 2 * E ζ ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq]; ring
    rw [hI]
    dsimp only [α]
    push_cast
    field_simp [hE0, hLpC, pi_ne_zero_C''']

/-- Core norm bound `‖u‖ ≤ 1` in ring-domain uniqueness. -/
private theorem norm_scale_le_one [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card)
    (W₁ W₂ : StrebelWitness q P L) (p : P)
    {u : ℂ} (hu : u ≠ 0)
    (hagree : ∀ z ∈ Metric.ball (0 : ℂ) (min 1 ‖u‖⁻¹), W₁.φ p z = W₂.φ p (u * z)) :
    ‖u‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let R₁ : ℝ := ‖u‖⁻¹
  have hR₁_pos : 0 < R₁ := inv_pos.mpr (by linarith)
  have hR₁_lt : R₁ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hmin : min 1 ‖u‖⁻¹ = R₁ := min_eq_right hR₁_lt.le
  have hagreeR : ∀ z ∈ Metric.ball (0 : ℂ) R₁, W₁.φ p z = W₂.φ p (u * z) := by
    rwa [hmin] at hagree
  -- `W₂.U p = W₁.φ p '' ball 0 R₁`.
  have hU2_eq : W₂.U p = W₁.φ p '' Metric.ball (0 : ℂ) R₁ := by
    ext x
    constructor
    · intro hx
      let w : ℂ := W₂.ψ p x
      have hw : w ∈ Metric.ball (0 : ℂ) 1 := W₂.mapsTo_ψ p hx
      have hz_ball : u⁻¹ * w ∈ Metric.ball (0 : ℂ) R₁ := by
        rw [mem_ball_zero_iff, norm_mul, norm_inv]
        rw [mem_ball_zero_iff] at hw
        calc ‖u‖⁻¹ * ‖w‖ < ‖u‖⁻¹ * 1 := mul_lt_mul_of_pos_left hw hR₁_pos
          _ = R₁ := mul_one R₁
      refine ⟨u⁻¹ * w, hz_ball, ?_⟩
      rw [hagreeR _ hz_ball, mul_inv_cancel_left₀ hu]
      exact W₂.rightInvOn p hx
    · rintro ⟨z, hz, rfl⟩
      rw [hagreeR z hz]
      apply W₂.mapsTo_φ p
      rw [mem_ball_zero_iff, norm_mul]
      rw [mem_ball_zero_iff] at hz
      calc ‖u‖ * ‖z‖ < ‖u‖ * R₁ := mul_lt_mul_of_pos_left hz (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
  -- The circle `Γ = W₁.φ p '' {‖z‖ = R₁}` lies inside `W₂.criticalSet`.
  let Γ : Set X := W₁.φ p '' {z : ℂ | ‖z‖ = R₁}
  have hΓ_crit : Γ ⊆ W₂.criticalSet := by
    rintro _ ⟨z, hz_norm, rfl⟩
    rw [W₂.mem_criticalSet_iff]
    intro p' hp'
    by_cases hpeq : p' = p
    · rw [hpeq, hU2_eq] at hp'
      obtain ⟨z', hz', heq⟩ := hp'
      have hzz' : z = z' := by
        have h1 := congrArg (W₁.ψ p) heq
        rw [W₁.leftInvOn p (Metric.ball_subset_ball hR₁_lt.le hz'),
          W₁.leftInvOn p (by rw [mem_ball_zero_iff, hz_norm]; exact hR₁_lt)] at h1
        exact h1.symm
      rw [← hzz', mem_ball_zero_iff, hz_norm] at hz'
      exact lt_irrefl R₁ hz'
    · have hcont : ContinuousAt (fun t : ℝ ↦ W₁.φ p ((t : ℂ) * z)) 1 := by
        have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * z) 1 :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt
        have hz1 : ((1 : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Complex.ofReal_one, one_mul, mem_ball_zero_iff, hz_norm]; exact hR₁_lt
        exact ContinuousAt.comp (g := W₁.φ p) (f := fun t : ℝ ↦ (t : ℂ) * z)
          ((W₁.continuousOn_φ p).continuousAt (Metric.isOpen_ball.mem_nhds hz1)) h1
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, W₁.φ p ((t : ℂ) * z) ∈ W₂.U p' :=
        (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
          ((W₂.isOpen_U p').mem_nhds (by simpa using hp'))
      have hev2 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
      obtain ⟨t, htU, htIoo⟩ := (hev.and hev2).exists
      have htz_ball : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) R₁ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg htIoo.1.le, hz_norm]
        nlinarith [htIoo.2]
      have htz_p : W₁.φ p ((t : ℂ) * z) ∈ W₂.U p := by
        rw [hU2_eq]; exact ⟨(t : ℂ) * z, htz_ball, rfl⟩
      exact Set.disjoint_left.mp (W₂.pairwise_disjoint hpeq) htU htz_p
  -- Apply `exists_ringCircle_flatChart` and `localStructure_regularCritical` at every `θ : ℝ`.
  have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  let α : ℝ := 2 * Real.pi / L p.1
  have hα_pos : 0 < α := div_pos (by positivity) hLp
  obtain ⟨hr₀_pos, hR₂_lt, hcharts⟩ := exists_ringCircle_flatChart hq W₁ p hR₁_pos hR₁_lt
  let r₀ : ℝ := min (L p.1 / 4) ((-Real.log R₁) / (2 * α))
  let E : ℝ → ℂ → ℂ := fun θ ζ ↦ (R₁ : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) + (α : ℂ) * ζ))
  have hlower : ∀ θ : ℝ, ∃ (p' : P) (C : ℂ), ‖C‖ = 1 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, ζ.im < 0 →
        W₁.φ p (E θ ζ) ∈ W₂.U p' ∧
        W₂.ψ p' (W₁.φ p (E θ ζ)) =
          C * Complex.exp (-Complex.I * ((2 * Real.pi / L p'.1 : ℝ) : ℂ) * ζ) := by
    intro θ
    obtain ⟨e, he_max, he_tgt, he_poles, hxθ_src, he0, he_sym, hcoeff⟩ := hcharts θ
    have hxθ_crit : W₁.φ p ((R₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ W₂.criticalSet :=
      hΓ_crit ⟨_, by
        change ‖(R₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = R₁
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le,
          Complex.norm_exp_I_mul_ofReal, mul_one], rfl⟩
    obtain ⟨_, ⟨p_lo, C_lo, hClo, hlo⟩, _⟩ :=
      localStructure_regularCritical hq W₂ hxθ_crit hr₀_pos he_max hxθ_src he0
        he_tgt he_poles hcoeff
    refine ⟨p_lo, C_lo, hClo, fun ζ hζ hζim ↦ ?_⟩
    have hval := hlo ζ hζ hζim
    rwa [he_sym ζ hζ] at hval
  choose p_of C_of hC_norm hC_eq using hlower
  -- On the outer circle `r_out = R₁ * exp (α * r₀ / 2)`, `p_of θ` is locally constant, hence const.
  let r_out : ℝ := R₁ * Real.exp (α * r₀ / 2)
  have hrout_gt : R₁ < r_out := by
    dsimp only [r_out]
    have h1 : 1 < Real.exp (α * r₀ / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hrout_lt : r_out < 1 := by
    have hle : Real.exp (α * r₀ / 2) ≤ Real.exp (α * r₀) :=
      Real.exp_le_exp.mpr (by linarith [mul_pos hα_pos hr₀_pos])
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hR₁_pos.le) hR₂_lt
  have hζ_mem : ∀ s : ℝ, |s| < r₀ / 2 →
      ((s : ℂ) - Complex.I * ((r₀ / 2 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) r₀ ∧
      ((s : ℂ) - Complex.I * ((r₀ / 2 : ℝ) : ℂ)).im < 0 := by
    intro s hs
    refine ⟨?_, by simp; linarith⟩
    rw [mem_ball_zero_iff, Complex.norm_def]
    have hsq : Complex.normSq ((s : ℂ) - Complex.I * ((r₀ / 2 : ℝ) : ℂ)) < r₀ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero,
        sub_self, sub_zero, Complex.sub_im, one_mul, zero_sub, neg_mul, mul_neg, neg_neg]
      have hs2 : s * s < (r₀ / 2) * (r₀ / 2) := by
        have h1 : |s| * |s| < (r₀ / 2) * (r₀ / 2) :=
          mul_lt_mul'' hs hs (abs_nonneg s) (abs_nonneg s)
        simpa only [← sq, sq_abs] using h1
      nlinarith
    calc Real.sqrt (Complex.normSq ((s : ℂ) - Complex.I * ((r₀ / 2 : ℝ) : ℂ)))
        < Real.sqrt (r₀ ^ 2) := Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hsq
      _ = r₀ := Real.sqrt_sq hr₀_pos.le
  have hE_out : ∀ θ s : ℝ,
      E θ ((s : ℂ) - Complex.I * ((r₀ / 2 : ℝ) : ℂ)) =
        (r_out : ℂ) * Complex.exp (Complex.I * ((θ + α * s : ℝ) : ℂ)) := by
    intro θ s
    dsimp only [E, r_out]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -((α : ℂ) * (r₀ : ℂ) / 2) * hI2
  have hp_const : ∀ θ : ℝ, p_of θ = p_of 0 := by
    let A : Set ℝ := {θ : ℝ | p_of θ = p_of 0}
    have hsub : (Set.univ : Set ℝ) ⊆ A :=
      subset_of_isPreconnected_clopen (S := Set.univ) (A := A) isPreconnected_univ
        (subset_univ _) rfl
        (fun θ hθ ↦ by
          refine ⟨Metric.ball θ (α * r₀ / 2), Metric.isOpen_ball,
            Metric.mem_ball_self (by positivity), fun θ' ⟨_, hθ'⟩ ↦ ?_⟩
          have hs : |(θ' - θ) / α| < r₀ / 2 := by
            rw [abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
            rw [Metric.mem_ball, Real.dist_eq] at hθ'
            linarith
          have hz := hζ_mem ((θ' - θ) / α) hs
          have h1 := (hC_eq θ _ hz.1 hz.2).1
          have h2 := (hC_eq θ' _ (hζ_mem 0 (by simp; linarith)).1
            (hζ_mem 0 (by simp; linarith)).2).1
          rw [hE_out, show θ + α * ((θ' - θ) / α) = θ' by field_simp [hα_pos.ne']; ring] at h1
          rw [hE_out, mul_zero, add_zero] at h2
          by_contra hne
          have hne' : p_of θ' ≠ p_of θ := by intro h; exact hne (h.trans hθ)
          exact Set.disjoint_left.mp (W₂.pairwise_disjoint hne') h2 h1)
        (fun θ _ hθcl ↦ by
          obtain ⟨θ₁, hθ₁A, hdist⟩ := Metric.mem_closure_iff.mp hθcl (α * r₀ / 2) (by positivity)
          have hs : |(θ - θ₁) / α| < r₀ / 2 := by
            rw [abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
            rw [Real.dist_eq] at hdist
            linarith
          have hz := hζ_mem ((θ - θ₁) / α) hs
          have h1 := (hC_eq θ₁ _ hz.1 hz.2).1
          have h2 := (hC_eq θ _ (hζ_mem 0 (by simp; linarith)).1
            (hζ_mem 0 (by simp; linarith)).2).1
          rw [hE_out, show θ₁ + α * ((θ - θ₁) / α) = θ by field_simp [hα_pos.ne']; ring] at h1
          rw [hE_out, mul_zero, add_zero] at h2
          by_contra hne
          have hne' : p_of θ ≠ p_of θ₁ := by intro h; exact hne (h.trans hθ₁A)
          exact Set.disjoint_left.mp (W₂.pairwise_disjoint hne') h2 h1)
    exact fun θ ↦ hsub (mem_univ θ)
  let p' : P := p_of 0
  have hp'_ne : p' ≠ p := by
    intro heq
    have hz0 := hζ_mem 0 (by simp; linarith)
    have h1 := (hC_eq 0 _ hz0.1 hz0.2).1
    rw [show p_of 0 = p' from rfl, heq, hU2_eq, hE_out] at h1
    obtain ⟨z', hz', hφeq⟩ := h1
    have hzz' : (r_out : ℂ) * Complex.exp (Complex.I * ((0 + α * 0 : ℝ) : ℂ)) = z' := by
      have h2 := congrArg (W₁.ψ p) hφeq
      rw [W₁.leftInvOn p (Metric.ball_subset_ball hR₁_lt.le hz'),
          W₁.leftInvOn p (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (lt_trans hR₁_pos hrout_gt).le,
              Complex.norm_exp_I_mul_ofReal, mul_one]; exact hrout_lt)] at h2
      exact h2.symm
    rw [← hzz', mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (lt_trans hR₁_pos hrout_gt).le,
      Complex.norm_exp_I_mul_ofReal, mul_one] at hz'
    linarith
  -- Compute `β := L p / L p' = 1` from periodicity and injectivity on the circle `r_out`.
  have hLp' : 0 < L p'.1 := (hq.isStrebelRingPole p'.2).1
  let α' : ℝ := 2 * Real.pi / L p'.1
  let β : ℝ := L p.1 / L p'.1
  have hβ_pos : 0 < β := div_pos hLp hLp'
  have hα'_eq : α' / α = β := by
    dsimp only [α', α, β]; field_simp [hLp.ne', hLp'.ne', Real.pi_ne_zero]
  let g_out : ℝ → ℂ := fun θ ↦ W₂.ψ p' (W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
  have hg_out_loc : ∀ θ₀ s : ℝ, |s| < r₀ / 2 →
      g_out (θ₀ + α * s) = g_out θ₀ * Complex.exp (-Complex.I * ((β * (α * s) : ℝ) : ℂ)) := by
    intro θ₀ s hs
    have h1 := (hC_eq θ₀ _ (hζ_mem s hs).1 (hζ_mem s hs).2).2
    have h0 := (hC_eq θ₀ _ (hζ_mem 0 (by simp; linarith)).1
      (hζ_mem 0 (by simp; linarith)).2).2
    have hpθ : p_of θ₀ = p' := hp_const θ₀
    rw [hpθ, hE_out] at h1 h0
    simp only [mul_zero, add_zero] at h0
    change W₂.ψ p' (W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * ((θ₀ + α * s : ℝ) : ℂ)))) =
      W₂.ψ p' (W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))) * _
    rw [h1, h0]
    rw [mul_assoc (C_of θ₀), ← Complex.exp_add]
    congr 2
    have hβα : β * α = α' := by rw [← hα'_eq, div_mul_cancel₀ _ hα_pos.ne']
    have hβαC : (β : ℂ) * (α : ℂ) = (2 * (Real.pi : ℂ) / (L p'.1 : ℂ)) := by
      exact_mod_cast hβα
    push_cast
    linear_combination Complex.I * (s : ℂ) * hβαC
  have hg_out_global : ∀ θ : ℝ,
      g_out θ = g_out 0 * Complex.exp (-Complex.I * ((β * θ : ℝ) : ℂ)) := by
    let H : ℝ → ℂ := fun θ ↦ g_out θ * Complex.exp (Complex.I * ((β * θ : ℝ) : ℂ))
    have hH_const : ∀ θ : ℝ, H θ = H 0 := by
      let A : Set ℝ := {θ : ℝ | H θ = H 0}
      have hsub : (Set.univ : Set ℝ) ⊆ A :=
        subset_of_isPreconnected_clopen (S := Set.univ) (A := A) isPreconnected_univ
          (subset_univ _) rfl
          (fun θ hθ ↦ by
            refine ⟨Metric.ball θ (α * r₀ / 2), Metric.isOpen_ball,
              Metric.mem_ball_self (by positivity), fun θ' ⟨_, hθ'⟩ ↦ ?_⟩
            have hs : |(θ' - θ) / α| < r₀ / 2 := by
              rw [abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
              rw [Metric.mem_ball, Real.dist_eq] at hθ'
              linarith
            have hloc := hg_out_loc θ ((θ' - θ) / α) hs
            rw [show θ + α * ((θ' - θ) / α) = θ' by field_simp [hα_pos.ne']; ring,
              show α * ((θ' - θ) / α) = θ' - θ by field_simp [hα_pos.ne']] at hloc
            change H θ' = H 0
            rw [← hθ]
            dsimp only [H]
            rw [hloc, mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring)
          (fun θ _ hθcl ↦ by
            obtain ⟨θ₁, hθ₁A, hdist⟩ := Metric.mem_closure_iff.mp hθcl (α * r₀ / 2) (by positivity)
            have hs : |(θ - θ₁) / α| < r₀ / 2 := by
              rw [abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
              rw [Real.dist_eq] at hdist
              linarith
            have hloc := hg_out_loc θ₁ ((θ - θ₁) / α) hs
            rw [show θ₁ + α * ((θ - θ₁) / α) = θ by field_simp [hα_pos.ne']; ring,
              show α * ((θ - θ₁) / α) = θ - θ₁ by field_simp [hα_pos.ne']] at hloc
            change H θ = H 0
            rw [← hθ₁A]
            dsimp only [H]
            rw [hloc, mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring)
      exact fun θ ↦ hsub (mem_univ θ)
    intro θ
    have h1 := congrArg (fun z ↦ z * Complex.exp (-Complex.I * ((β * θ : ℝ) : ℂ))) (hH_const θ)
    dsimp only [H] at h1
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h1
    rw [mul_assoc, ← Complex.exp_add, show Complex.I * ((β * θ : ℝ) : ℂ) +
      -Complex.I * ((β * θ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, mul_one] at h1
    exact h1
  have hg0_ne : g_out 0 ≠ 0 := by
    intro h0
    have hz0 := hζ_mem 0 (by simp; linarith)
    have hin := (hC_eq 0 _ hz0.1 hz0.2).1
    rw [show p_of 0 = p' from rfl, hE_out, mul_zero, add_zero] at hin
    have hpeq := (W₂.ψ_eq_zero_iff hin).mp h0
    have hmem1 : W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ∈ W₁.U p :=
      W₁.mapsTo_φ p (by simp [Real.norm_of_nonneg (lt_trans hR₁_pos hrout_gt).le, hrout_lt])
    rw [hpeq] at hmem1
    exact Set.disjoint_left.mp (W₁.pairwise_disjoint hp'_ne) (W₁.mem_U p') hmem1
  have hβ_eq_one : β = 1 := by
    have h2pi : g_out (2 * Real.pi) = g_out 0 := by
      dsimp only [g_out]
      congr 3
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_comm Complex.I, mul_assoc,
        show (2 : ℂ) * ((Real.pi : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
    rw [hg_out_global (2 * Real.pi)] at h2pi
    have hexp1 : Complex.exp (-Complex.I * ((β * (2 * Real.pi) : ℝ) : ℂ)) = 1 :=
      mul_left_cancel₀ hg0_ne (h2pi.trans (mul_one _).symm)
    have hexp_pos : Complex.exp (Complex.I * ((β * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((β * (2 * Real.pi) : ℝ) : ℂ) =
          -(-Complex.I * ((β * (2 * Real.pi) : ℝ) : ℂ)) by ring, Complex.exp_neg, hexp1, inv_one]
    have hge1 : 1 ≤ β := by
      have h1 := two_pi_le_of_exp_I_mul_eq_one (by positivity) hexp_pos
      nlinarith [Real.pi_pos]
    by_contra hne1
    have hgt1 : 1 < β := lt_of_le_of_ne hge1 (Ne.symm hne1)
    let θ₁ : ℝ := 2 * Real.pi / β
    have hθ₁_pos : 0 < θ₁ := div_pos (by positivity) hβ_pos
    have hθ₁_lt : θ₁ < 2 * Real.pi := by
      dsimp only [θ₁]; rw [div_lt_iff₀ hβ_pos]; nlinarith [Real.pi_pos]
    have hgθ₁ : g_out θ₁ = g_out 0 := by
      rw [hg_out_global θ₁]
      have hprod : β * θ₁ = 2 * Real.pi := mul_div_cancel₀ _ hβ_pos.ne'
      rw [hprod, show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    have hz0 := hζ_mem 0 (by simp; linarith)
    have hin0 : W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ∈ W₂.U p' := by
      have h := (hC_eq 0 _ hz0.1 hz0.2).1
      rw [show p_of 0 = p' from rfl, hE_out, mul_zero, add_zero] at h
      exact h
    have hin1 : W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) ∈ W₂.U p' := by
      have h := (hC_eq θ₁ _ hz0.1 hz0.2).1
      rw [hp_const θ₁, hE_out, mul_zero, add_zero] at h
      exact h
    have hφeq : W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) =
        W₁.φ p ((r_out : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) := by
      have := congrArg (W₂.φ p') hgθ₁
      simpa only [g_out, W₂.rightInvOn p' hin1, W₂.rightInvOn p' hin0] using this
    have hz_eq := congrArg (W₁.ψ p) hφeq
    rw [W₁.leftInvOn p (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_trans hR₁_pos hrout_gt).le,
            Complex.norm_exp_I_mul_ofReal, mul_one]; exact hrout_lt),
        W₁.leftInvOn p (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_trans hR₁_pos hrout_gt).le,
            Complex.norm_exp_I_mul_ofReal, mul_one]; exact hrout_lt)] at hz_eq
    have hexp_θ₁ : Complex.exp (Complex.I * (θ₁ : ℂ)) = 1 := by
      have hroC : (r_out : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hR₁_pos hrout_gt).ne'
      have := mul_left_cancel₀ hroC hz_eq
      simpa using this
    linarith [two_pi_le_of_exp_I_mul_eq_one hθ₁_pos hexp_θ₁]
  have hLp_eq : L p'.1 = L p.1 := by
    dsimp only [β] at hβ_eq_one
    exact ((div_eq_one_iff_eq hLp'.ne').mp hβ_eq_one).symm
  -- For every `z` in the open annulus `{R₁ < ‖z‖ < R₂}`, `W₁.φ p z ∈ W₂.U p'` and
  -- `‖W₂.ψ p' (W₁.φ p z)‖ = R₁ / ‖z‖`.
  let R₂ : ℝ := R₁ * Real.exp (α * r₀)
  have hR₂_gt : R₁ < R₂ := by
    dsimp only [R₂]
    have h1 : 1 < Real.exp (α * r₀) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hann : ∀ (r : ℝ) (θ : ℝ), R₁ < r → r < R₂ →
      W₁.φ p ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ W₂.U p' ∧
      W₂.ψ p' (W₁.φ p ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        C_of θ * Complex.exp (-(α * (Real.log (r / R₁) / α) : ℝ)) := by
    intro r θ hr1 hr2
    let y : ℝ := Real.log (r / R₁) / α
    have hy_pos : 0 < y := div_pos (Real.log_pos ((one_lt_div hR₁_pos).mpr hr1)) hα_pos
    have hy_lt : y < r₀ := by
      dsimp only [y]
      rw [div_lt_iff₀ hα_pos, Real.log_lt_iff_lt_exp (div_pos (lt_trans hR₁_pos hr1) hR₁_pos),
        div_lt_iff₀ hR₁_pos]
      simpa [R₂, mul_comm] using hr2
    have hζ_b : (-Complex.I * (y : ℂ)) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le]
      exact hy_lt
    have hζ_im : (-Complex.I * (y : ℂ)).im < 0 := by simp [hy_pos]
    have hval := hC_eq θ (-Complex.I * (y : ℂ)) hζ_b hζ_im
    rw [hp_const θ, hLp_eq] at hval
    have hE_eq : E θ (-Complex.I * (y : ℂ)) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp only [E]
      have harg : Complex.I * ((θ : ℂ) + (α : ℂ) * (-Complex.I * (y : ℂ))) =
          (Real.log (r / R₁) : ℂ) + Complex.I * (θ : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hαy : (α : ℂ) * (y : ℂ) = (Real.log (r / R₁) : ℂ) := by
          dsimp only [y]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne']
        linear_combination -((α : ℂ) * (y : ℂ)) * hI2 + hαy
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (div_pos (lt_trans hR₁_pos hr1) hR₁_pos), ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hR₁_pos.ne']
    rw [hE_eq] at hval
    refine ⟨hval.1, ?_⟩
    rw [hval.2]; congr 2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [α, y]; push_cast
    linear_combination (2 * (Real.pi : ℂ) / (L p.1 : ℂ) *
      (Real.log (r / R₁) / (2 * (Real.pi : ℂ) / (L p.1 : ℂ)))) * hI2
  -- Furthermore, `C_of θ = C_of 0 * exp (-i θ)` for every `θ : ℝ`!
  have hC_rot : ∀ θ : ℝ, C_of θ = C_of 0 * Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro θ
    have h1 := (hann r_out θ hrout_gt (by
      dsimp only [r_out, R₂]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [mul_pos hα_pos hr₀_pos]))
        hR₁_pos)).2
    have h0 := (hann r_out 0 hrout_gt (by
      dsimp only [r_out, R₂]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [mul_pos hα_pos hr₀_pos]))
        hR₁_pos)).2
    have hglob := hg_out_global θ
    dsimp only [g_out] at hglob
    rw [h1, h0, hβ_eq_one, one_mul] at hglob
    have hexp_ne : Complex.exp (-(α * (Real.log (r_out / R₁) / α) : ℝ)) ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hexp_ne (by linear_combination hglob)
  -- Define `Ω := W₂.U p ∪ Γ ∪ W₂.U p'` and show `Ω` is open, compact (hence closed), and nonempty.
  let Ω : Set X := W₂.U p ∪ Γ ∪ W₂.U p'
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = (W₁.φ p '' Metric.ball (0 : ℂ) R₂) ∪ W₂.U p' := by
      ext x
      constructor
      · rintro ((hx | hx) | hx)
        · rw [hU2_eq] at hx
          exact Or.inl (image_mono (Metric.ball_subset_ball hR₂_gt.le) hx)
        · rcases hx with ⟨z, hz, rfl⟩
          exact Or.inl ⟨z, by rw [mem_ball_zero_iff, hz]; exact hR₂_gt, rfl⟩
        · exact Or.inr hx
      · rintro (⟨z, hz, rfl⟩ | hx)
        · rw [mem_ball_zero_iff] at hz
          rcases lt_trichotomy ‖z‖ R₁ with hlt | heq | hgt'
          · exact Or.inl (Or.inl (by rw [hU2_eq]; exact ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩))
          · exact Or.inl (Or.inr ⟨z, heq, rfl⟩)
          · have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
              rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z
            have hmem := (hann ‖z‖ z.arg hgt' hz).1
            rw [hpolar] at hmem
            exact Or.inr hmem
        · exact Or.inr hx
    rw [hΩ_eq]
    have himg_open : IsOpen (W₁.φ p '' Metric.ball (0 : ℂ) R₂) := by
      have heq : W₁.φ p '' Metric.ball (0 : ℂ) R₂ = W₁.U p ∩ W₁.ψ p ⁻¹' Metric.ball (0 : ℂ) R₂ := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR₂_lt.le hz
          exact ⟨W₁.mapsTo_φ p hz1, by rw [mem_preimage, W₁.leftInvOn p hz1]; exact hz⟩
        · rintro ⟨hxU, hxB⟩
          exact ⟨W₁.ψ p x, hxB, W₁.rightInvOn p hxU⟩
      rw [heq]
      exact (W₁.continuousOn_ψ p).isOpen_inter_preimage (W₁.isOpen_U p) Metric.isOpen_ball
    exact himg_open.union (W₂.isOpen_U p')
  have hΩ_closed : IsClosed Ω := by
    let ρ : ℝ := (R₁ + R₂) / 2
    have hρ_gt : R₁ < ρ := by dsimp only [ρ]; linarith
    have hρ_lt : ρ < R₂ := by dsimp only [ρ]; linarith
    let ρ' : ℝ := R₁ / ρ
    have hρ'_lt : ρ' < 1 := (div_lt_one (lt_trans hR₁_pos hρ_gt)).mpr hρ_gt
    have hΩ_eq : Ω = (W₁.φ p '' Metric.closedBall (0 : ℂ) ρ) ∪
        (W₂.φ p' '' Metric.closedBall (0 : ℂ) ρ') := by
      ext x
      constructor
      · rintro ((hx | hx) | hx)
        · rw [hU2_eq] at hx
          rcases hx with ⟨z, hz, rfl⟩
          exact Or.inl ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_gt.le hz), rfl⟩
        · rcases hx with ⟨z, hz, rfl⟩
          exact Or.inl ⟨z, by rw [Metric.mem_closedBall, dist_zero_right, hz]; exact hρ_gt.le, rfl⟩
        · let w : ℂ := W₂.ψ p' x
          have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := W₂.mapsTo_ψ p' hx
          by_cases hle : ‖w‖ ≤ ρ'
          · exact Or.inr ⟨w, by rwa [Metric.mem_closedBall, dist_zero_right], W₂.rightInvOn p' hx⟩
          · push Not at hle
            have hw_pos : 0 < ‖w‖ := lt_trans (div_pos hR₁_pos (lt_trans hR₁_pos hρ_gt)) hle
            have hw_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
            let r : ℝ := R₁ / ‖w‖
            have hr_gt : R₁ < r := by
              dsimp only [r]; rw [lt_div_iff₀ hw_pos]; nlinarith
            have hr_lt_ρ : r < ρ := by
              dsimp only [r]; rw [div_lt_iff₀ hw_pos]
              have h1 := (div_lt_iff₀ (lt_trans hR₁_pos hρ_gt)).mp hle
              linarith
            have hunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
            obtain ⟨θ, _, hθeq⟩ := exists_mem_Icc_exp_eq (C := C_of 0) (w := w / (‖w‖ : ℂ))
              (α := 1) (T := 2 * Real.pi) (ε := -1) (hC_norm 0) hunit zero_lt_one (by linarith)
              (Or.inr rfl)
            have hψeq := (hann r θ hr_gt (lt_trans hr_lt_ρ hρ_lt)).2
            rw [hC_rot θ] at hψeq
            have hexp_r : Complex.exp (-(α * (Real.log (r / R₁) / α) : ℝ)) = (‖w‖ : ℂ) := by
              rw [mul_div_cancel₀ _ hα_pos.ne', ← Complex.ofReal_neg, ← Complex.ofReal_exp,
                Real.exp_neg, Real.exp_log (div_pos (lt_trans hR₁_pos hr_gt) hR₁_pos)]
              dsimp only [r]
              rw [div_div_cancel_left₀ hR₁_pos.ne', inv_inv]
            rw [hexp_r] at hψeq
            have hθeq' : C_of 0 * Complex.exp (-Complex.I * (θ : ℂ)) = w / (‖w‖ : ℂ) := by
              simpa [neg_mul] using hθeq
            rw [hθeq', div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')] at hψeq
            have hxin := (hann r θ hr_gt (lt_trans hr_lt_ρ hρ_lt)).1
            have hx_eq : W₁.φ p ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = x := by
              have h1 := congrArg (W₂.φ p') hψeq
              dsimp only [w] at h1
              rwa [W₂.rightInvOn p' hxin, W₂.rightInvOn p' hx] at h1
            refine Or.inl ⟨(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)), ?_, hx_eq⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (lt_trans hR₁_pos hr_gt).le, Complex.norm_exp_I_mul_ofReal,
              mul_one]
            exact hr_lt_ρ.le
      · rintro (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
        · rw [Metric.mem_closedBall, dist_zero_right] at hz
          have hz_lt : ‖z‖ < R₂ := lt_of_le_of_lt hz hρ_lt
          rcases lt_trichotomy ‖z‖ R₁ with hlt | heq | hgt'
          · exact Or.inl (Or.inl (by rw [hU2_eq]; exact ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩))
          · exact Or.inl (Or.inr ⟨z, heq, rfl⟩)
          · have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
              rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z
            have hmem := (hann ‖z‖ z.arg hgt' hz_lt).1
            rw [hpolar] at hmem
            exact Or.inr hmem
        · exact Or.inr (W₂.mapsTo_φ p' (Metric.closedBall_subset_ball hρ'_lt hw))
    rw [hΩ_eq]
    have hK1 : IsCompact (W₁.φ p '' Metric.closedBall (0 : ℂ) ρ) :=
      (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
        ((W₁.continuousOn_φ p).mono (Metric.closedBall_subset_ball (lt_trans hρ_lt hR₂_lt)))
    have hK2 : IsCompact (W₂.φ p' '' Metric.closedBall (0 : ℂ) ρ') :=
      (isCompact_closedBall (0 : ℂ) ρ').image_of_continuousOn
        ((W₂.continuousOn_φ p').mono (Metric.closedBall_subset_ball hρ'_lt))
    exact (hK1.union hK2).isClosed
  have hΩ_univ : Ω = Set.univ :=
    IsClopen.eq_univ ⟨hΩ_closed, hΩ_open⟩ ⟨p.1, Or.inl (Or.inl (W₂.mem_U p))⟩
  obtain ⟨p₃, hp₃P, hp₃_ne_p, hp₃_ne_p'⟩ := exists_third_mem hP p.1 p'.1
  have hp₃_Ω : p₃ ∈ Ω := hΩ_univ.symm ▸ mem_univ p₃
  rcases hp₃_Ω with ((h1 | h2) | h3)
  · exact Set.disjoint_left.mp
      (W₂.pairwise_disjoint (fun h ↦ hp₃_ne_p (congrArg Subtype.val h))) (W₂.mem_U ⟨p₃, hp₃P⟩) h1
  · rcases h2 with ⟨z, hz, hφeq⟩
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hR₁_lt
    have hmem1 : p₃ ∈ W₁.U p := hφeq ▸ W₁.mapsTo_φ p hz1
    exact Set.disjoint_left.mp
      (W₁.pairwise_disjoint (fun h ↦ hp₃_ne_p (congrArg Subtype.val h))) (W₁.mem_U ⟨p₃, hp₃P⟩) hmem1
  · exact Set.disjoint_left.mp
      (W₂.pairwise_disjoint (fun h ↦ hp₃_ne_p' (congrArg Subtype.val h))) (W₂.mem_U ⟨p₃, hp₃P⟩) h3

/-- **Uniqueness of Strebel ring domains**: on a connected Hausdorff Riemann surface `X`, if
`q.IsStrebelOn P L` with `3 ≤ P.card`, then any two Strebel witnesses `W₁ W₂ : StrebelWitness q P L`
have identical ring domains `W₁.U p = W₂.U p` and their uniformizers differ by a constant unimodular
rotation `u` (`‖u‖ = 1`). -/
theorem StrebelWitness.ringDomain_unique [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card)
    (W₁ W₂ : StrebelWitness q P L) (p : P) :
    W₁.U p = W₂.U p ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x ∈ W₁.U p, W₂.ψ p x = u * W₁.ψ p x := by
  obtain ⟨u, δ, hu, hδ_pos, hδ_le, hloc⟩ := exists_scale_near_zero hq W₁ W₂ p
  let R₁ : ℝ := min 1 ‖u‖⁻¹
  have hR₁_pos : 0 < R₁ := lt_min zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr hu))
  have hF₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (W₁.φ p) (Metric.ball (0 : ℂ) R₁) :=
    (W₁.mdiff_φ p).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hF₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ W₂.φ p (u * z)) (Metric.ball (0 : ℂ) R₁) := by
    have hmul : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ u * z) (Metric.ball (0 : ℂ) R₁) :=
      (differentiable_id.const_mul u).mdifferentiable.mdifferentiableOn
    refine (W₂.mdiff_φ p).comp hmul fun z hz ↦ ?_
    rw [mem_preimage, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul]
    calc ‖u‖ * ‖z‖ < ‖u‖ * R₁ := mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hu)
      _ ≤ ‖u‖ * ‖u‖⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg u)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)
  have hev : W₁.φ p =ᶠ[𝓝 (0 : ℂ)] fun z ↦ W₂.φ p (u * z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with z hz
    have h1 := hloc z hz
    rw [← h1.2, W₂.rightInvOn p h1.1]
  have hagree : ∀ z ∈ Metric.ball (0 : ℂ) R₁, W₁.φ p z = W₂.φ p (u * z) :=
    eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball (convex_ball 0 R₁).isPreconnected
      hF₁ hF₂ (Metric.mem_ball_self hR₁_pos) hev
  have hu_le : ‖u‖ ≤ 1 := norm_scale_le_one hq hP W₁ W₂ p hu hagree
  -- Apply the symmetric bound to `W₂` vs `W₁` with scale `u⁻¹`.
  have hmin1 : R₁ = 1 := min_eq_left ((one_le_inv₀ (norm_pos_iff.mpr hu)).mpr hu_le)
  have hagree1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, W₁.φ p z = W₂.φ p (u * z) := by
    rwa [hmin1] at hagree
  have hagree_inv : ∀ w ∈ Metric.ball (0 : ℂ) (min 1 ‖u⁻¹‖⁻¹),
      W₂.φ p w = W₁.φ p (u⁻¹ * w) := by
    intro w hw
    have hw_lt : ‖w‖ < ‖u‖ := by
      have h1 := mem_ball_zero_iff.mp hw
      have h2 : min 1 ‖u⁻¹‖⁻¹ ≤ ‖u‖ := by rw [norm_inv, inv_inv]; exact min_le_right _ _
      exact lt_of_lt_of_le h1 h2
    have hz1 : u⁻¹ * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv]
      calc ‖u‖⁻¹ * ‖w‖ < ‖u‖⁻¹ * ‖u‖ :=
            mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr (norm_pos_iff.mpr hu))
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
    rw [hagree1 _ hz1, mul_inv_cancel_left₀ hu]
  have hu_inv_le : ‖u⁻¹‖ ≤ 1 := norm_scale_le_one hq hP W₂ W₁ p (inv_ne_zero hu) hagree_inv
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_inv] at hu_inv_le
    exact le_antisymm hu_le ((inv_le_one₀ (norm_pos_iff.mpr hu)).mp hu_inv_le)
  refine ⟨?_, u, hu_norm, fun x hx ↦ ?_⟩
  · ext x
    constructor
    · intro hx
      have h1 := hagree1 (W₁.ψ p x) (W₁.mapsTo_ψ p hx)
      rw [W₁.rightInvOn p hx] at h1
      rw [h1]
      apply W₂.mapsTo_φ p
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp (W₁.mapsTo_ψ p hx)
    · intro hx
      have h1 := hagree_inv (W₂.ψ p x) (by
        rw [norm_inv, hu_norm, inv_one, inv_one, min_self]
        exact W₂.mapsTo_ψ p hx)
      rw [W₂.rightInvOn p hx] at h1
      rw [h1]
      apply W₁.mapsTo_φ p
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
      exact mem_ball_zero_iff.mp (W₂.mapsTo_ψ p hx)
  · have h1 := hagree1 (W₁.ψ p x) (W₁.mapsTo_ψ p hx)
    rw [W₁.rightInvOn p hx] at h1
    conv_lhs => rw [h1]
    rw [W₂.leftInvOn p]
    rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp (W₁.mapsTo_ψ p hx)

/-- Any two Strebel witnesses for `q.IsStrebelOn P L` (with `3 ≤ P.card` on a connected Hausdorff
Riemann surface) have the exact same critical set. -/
theorem StrebelWitness.criticalSet_eq [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card)
    (W₁ W₂ : StrebelWitness q P L) :
    W₁.criticalSet = W₂.criticalSet := by
  ext x
  simp only [StrebelWitness.mem_criticalSet_iff]
  exact forall_congr' fun p ↦ by rw [(W₁.ringDomain_unique hq hP W₂ p).1]

end RingDomainUnique

end TauCeti.RiemannSurface
