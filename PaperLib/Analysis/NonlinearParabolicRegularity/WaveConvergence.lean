module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatPositivity
public import PaperLib.Analysis.NonlinearParabolicRegularity.WaveBarriers

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cylindrical Asymptotic Traveling-Wave Convergence

This file proves the cylindrical asymptotic traveling-wave convergence theorem: any
`[0, 1]`-valued classical entire cylindrical solution `u` with localized drift `k` that is
asymptotically trapped between two shifted traveling waves `φ(x₁ + c t + z_low)` and
`φ(x₁ + c t + z_high)` converges uniformly on `closure (cylDomain Ω)` to a shifted wave
`φ(x₁ + c t + β)` with `β ∈ [z_low, z_high]`.

The proof combines:
1. Forward Fife–McLeod exponential sub- and super-barriers (`WaveBarriers`).
2. A Chen-type geometric squeezing step combining a half-measure dichotomy on a fixed interior ball,
   an exponential heat-supersolution shift (`+ 2 * ε` trick), and `cyl_heat_positivity`.
3. Monotone nested-interval iteration collapsing the trapping width geometrically to a unique
   asymptotic phase shift `β`.

## Main declarations

* `TauCeti.PDE.exists_convergesToShiftedWaveAtTop_of_isAsymptoticallyTrapped`: uniform asymptotic
  convergence of a trapped `[0, 1]`-valued classical entire cylindrical solution to a shifted
  traveling wave `φ(x₁ + c t + β)` with `β ∈ [z_low, z_high]`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology

/-! ### Chen squeezing step and asymptotic convergence -/

section ChenSqueezing

private structure WaveCtx (n : ℕ) where
  hn : 2 ≤ n
  Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))
  hΩ : IsSmoothConnectedDomain Ω
  f : ℝ → ℝ
  θ : ℝ
  φ : ℝ → ℝ
  c : ℝ
  hf : IsAdmissibleInvadingBistable f θ
  hφ : IsPosInvadingBistableWave f φ c
  k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  x₀ : ℝ
  hk : HasLocalizedCylDrift Ω k x₀
  u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  hu : IsEntireCylSol Ω k f u
  hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1
  lipF : ℝ
  γ : ℝ
  η₀ : ℝ
  bφ : ℝ
  αφ : ℝ
  cφ : ℝ
  bk : ℝ
  zMid : ℝ
  mφ : ℝ
  βfm : ℝ
  kfm : ℝ
  zTail : ℝ
  hL_pos : 0 < lipF
  hγ_pos : 0 < γ
  hη₀_pos : 0 < η₀
  hη₀_lt : η₀ < 1 / 4
  hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |f a - f b| ≤ lipF * |a - b|
  hφ_c2 : ContDiff ℝ 2 φ
  hM_φ_pos : 0 < bφ
  hM_φ_deriv : ∀ z : ℝ, deriv φ z ≤ bφ
  hM_φ_lip : ∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ bφ * |z₁ - z₂|
  hα_pos : 0 < αφ
  hC_φ_pos : 0 < cφ
  hM_k_nonneg : 0 ≤ bk
  hk_norm : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ bk
  hZ_mid_pos : 0 < zMid
  hm_φ_pos : 0 < mφ
  hβ_pos : 0 < βfm
  hK_pos : 0 < kfm
  hZ_tail_pos : 0 < zTail
  hZ_tail_bound : ∀ z : ℝ, zTail ≤ |z| → deriv φ z ≤ βfm / (4 * kfm)
  hlower : ∀ {T ξ₀ q₀ : ℝ}, 0 < q₀ → q₀ ≤ η₀ →
    (∀ x ∈ closure (cylDomain Ω), φ (axialCoord x + c * T + ξ₀) - q₀ ≤ u T x) →
    zMid < -x₀ + c * T + ξ₀ - (kfm / βfm) * η₀ →
    bk * cφ * Real.exp (-αφ * (-x₀ + c * T + ξ₀ - (kfm / βfm) * η₀)) ≤ γ * q₀ →
    ∀ t ≥ T, ∀ x ∈ closure (cylDomain Ω),
      φ (axialCoord x + c * t + (ξ₀ - (kfm / βfm) * q₀)) -
        q₀ * Real.exp (-βfm * (t - T)) ≤ u t x
  hupper : ∀ {T ξ₀ q₀ : ℝ}, 0 < q₀ → q₀ ≤ η₀ →
    (∀ x ∈ closure (cylDomain Ω), u T x ≤ φ (axialCoord x + c * T + ξ₀) + q₀) →
    zMid < -x₀ + c * T + ξ₀ →
    bk * cφ * Real.exp (-αφ * (-x₀ + c * T + ξ₀)) ≤ γ * q₀ →
    ∀ t ≥ T, ∀ x ∈ closure (cylDomain Ω),
      u t x ≤ φ (axialCoord x + c * t + (ξ₀ + (kfm / βfm) * q₀)) +
        q₀ * Real.exp (-βfm * (t - T))

private def AsympTrapped {n : ℕ} (E : WaveCtx n) (ξ_lo ξ_hi : ℝ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
    E.φ (axialCoord x + E.c * t + ξ_lo) - ε ≤ E.u t x ∧
    E.u t x ≤ E.φ (axialCoord x + E.c * t + ξ_hi) + ε

private lemma asympTrapped_of_exp_lower {n : ℕ} (E : WaveCtx n) {ξ_lo ξ_lo' ξ_hi T q₀ : ℝ}
    (htrap : AsympTrapped E ξ_lo ξ_hi)
    (hlow : ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * t + ξ_lo') - q₀ * Real.exp (-E.βfm * (t - T)) ≤ E.u t x) :
    AsympTrapped E ξ_lo' ξ_hi := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := htrap ε hε
  have hlim : Tendsto (fun t : ℝ ↦ q₀ * Real.exp (-E.βfm * (t - T))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -E.βfm * (t - T)) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun t : ℝ ↦ E.βfm * (t - T)) atTop atTop :=
        h1.const_mul_atTop E.hβ_pos
      exact (tendsto_neg_atTop_atBot.comp h2).congr fun t ↦ by dsimp; ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max T (max T₁ T₂), fun t ht x hx ↦ ⟨?_, (hT₁ t ((le_max_left _ _).trans
    ((le_max_right _ _).trans ht)) x hx).2⟩⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht2 : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  linarith [hlow t htT x hx, hT₂ t ht2]

private lemma asympTrapped_of_exp_upper {n : ℕ} (E : WaveCtx n) {ξ_lo ξ_hi ξ_hi' T q₀ : ℝ}
    (htrap : AsympTrapped E ξ_lo ξ_hi)
    (hhi : ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.u t x ≤ E.φ (axialCoord x + E.c * t + ξ_hi') + q₀ * Real.exp (-E.βfm * (t - T))) :
    AsympTrapped E ξ_lo ξ_hi' := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := htrap ε hε
  have hlim : Tendsto (fun t : ℝ ↦ q₀ * Real.exp (-E.βfm * (t - T))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -E.βfm * (t - T)) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun t : ℝ ↦ E.βfm * (t - T)) atTop atTop :=
        h1.const_mul_atTop E.hβ_pos
      exact (tendsto_neg_atTop_atBot.comp h2).congr fun t ↦ by dsimp; ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max T (max T₁ T₂), fun t ht x hx ↦ ⟨(hT₁ t ((le_max_left _ _).trans
    ((le_max_right _ _).trans ht)) x hx).1, ?_⟩⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht2 : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  linarith [hhi t htT x hx, hT₂ t ht2]

/-- Measurable half-measure dichotomy of a ball inside `cylDomain E.Ω`. -/
private lemma ball_wave_dichotomy {n : ℕ} (E : WaveCtx n) {p : EuclideanSpace ℝ (Fin n)}
    {r T ξ_mid : ℝ} (hB_sub : ball p r ⊆ cylDomain E.Ω) :
    let B := ball p r
    let E₁ := {x ∈ B | E.φ (axialCoord x + E.c * T + ξ_mid) ≤ E.u T x}
    let E₂ := {x ∈ B | E.u T x < E.φ (axialCoord x + E.c * T + ξ_mid)}
    MeasurableSet E₁ ∧ MeasurableSet E₂ ∧
      (volume B ≤ 2 * volume E₁ ∨ volume B ≤ 2 * volume E₂) := by
  intro B E₁ E₂
  have huT_cont : ContinuousOn (E.u T) (closure (cylDomain E.Ω)) :=
    (isEntireCylSol_iff.mp E.hu).1.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨mem_univ T, hx⟩
  have hg_cont : ContinuousOn (fun x ↦ E.u T x - E.φ (axialCoord x + E.c * T + ξ_mid)) B := by
    refine (huT_cont.mono (hB_sub.trans subset_closure)).sub ?_
    exact (E.hφ_c2.continuous.comp ((continuous_axialCoord.add continuous_const).add
      continuous_const)).continuousOn
  have hE₂_open : IsOpen E₂ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont_at : ContinuousAt (fun y ↦ E.u T y - E.φ (axialCoord y + E.c * T + ξ_mid)) x :=
      hg_cont.continuousAt (isOpen_ball.mem_nhds hx.1)
    have hlt : E.u T x - E.φ (axialCoord x + E.c * T + ξ_mid) < 0 := sub_neg.mpr hx.2
    have hnhd1 : {y | E.u T y - E.φ (axialCoord y + E.c * T + ξ_mid) < 0} ∈ 𝓝 x :=
      hcont_at.eventually (gt_mem_nhds hlt)
    have hnhd2 : B ∈ 𝓝 x := isOpen_ball.mem_nhds hx.1
    filter_upwards [Filter.inter_mem hnhd2 hnhd1] with y hy
    exact ⟨hy.1, sub_neg.mp hy.2⟩
  have hE₁_eq : E₁ = B \ E₂ := by
    ext x; simp [E₁, E₂, not_lt]
  have hE₂_meas : MeasurableSet E₂ := hE₂_open.measurableSet
  have hE₁_meas : MeasurableSet E₁ := by
    rw [hE₁_eq]; exact isOpen_ball.measurableSet.diff hE₂_meas
  have hB_eq : B ⊆ E₁ ∪ E₂ := fun x hx ↦ by
    by_cases h : E.φ (axialCoord x + E.c * T + ξ_mid) ≤ E.u T x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, not_le.mp h⟩
  have hsum : volume B ≤ volume E₁ + volume E₂ :=
    (measure_mono hB_eq).trans (measure_union_le E₁ E₂)
  refine ⟨hE₁_meas, hE₂_meas, ?_⟩
  rcases le_total (volume E₁) (volume E₂) with h12 | h21
  · refine Or.inr ?_
    calc volume B ≤ volume E₁ + volume E₂ := hsum
      _ ≤ volume E₂ + volume E₂ := add_le_add h12 le_rfl
      _ = 2 * volume E₂ := (two_mul _).symm
  · refine Or.inl ?_
    calc volume B ≤ volume E₁ + volume E₂ := hsum
      _ ≤ volume E₁ + volume E₁ := add_le_add le_rfl h21
      _ = 2 * volume E₁ := (two_mul _).symm

/-- Verify the heat-supersolution hypotheses for the `+ 2 * ε` lower-shift function `W₁`. -/
private lemma heat_supersol_lower_shift {n : ℕ} (E : WaveCtx n)
    {T τ a R_fix ξ_lo ε : ℝ} (hε : 0 < ε) (hslab_free : a + R_fix + 2 < -E.x₀)
    (hlow_ε : ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * t + ξ_lo) - ε ≤ E.u t x) :
    let W₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
      Real.exp (E.lipF * (t - T)) * (E.u t x - E.φ (axialCoord x + E.c * t + ξ_lo) + 2 * ε)
    let S_cl := {x ∈ closure (cylDomain E.Ω) | axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2)}
    ContinuousOn (Function.uncurry W₁) (Icc T (T + τ) ×ˢ S_cl) ∧
    (∀ t ∈ Icc T (T + τ), ∀ x ∈ closure (cylDomain E.Ω),
      axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2) → 0 ≤ W₁ t x) ∧
    (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylDomain E.Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      DifferentiableAt ℝ (fun s ↦ W₁ s x) t ∧ ContDiffAt ℝ 2 (W₁ t) x ∧
      0 ≤ deriv (fun s ↦ W₁ s x) t - Laplacian.laplacian (W₁ t) x) ∧
    (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylLateralBoundary E.Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      ContDiffAt ℝ 1 (W₁ t) x ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt E.Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (W₁ t) x) (cylLiftNormal ν') ≤ 0) := by
  intro W₁ S_cl
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨_, hφd, hdφd, hode, hφ_mem, _, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨_, _, hk_supp⟩ := hasLocalizedCylDrift_iff.mp E.hk
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp E.hu
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    E.φ (axialCoord x + (E.c * t + ξ_lo)) + (-2 * ε)
  have hW₁_eq : ∀ t x, W₁ t x = Real.exp (E.lipF * (t - T)) * (E.u t x - ψ t x) := fun t x ↦ by
    dsimp only [W₁, ψ]; rw [add_assoc]; ring
  have hψ_c2 : ∀ t : ℝ, ContDiff ℝ 2 (ψ t) := fun t ↦
    contDiff_axialWave hn_pos E.hφ_c2 (E.c * t + ξ_lo) (-2 * ε)
  have hψ_dt : ∀ t x, HasDerivAt (fun s ↦ ψ s x)
      (E.c * deriv E.φ (axialCoord x + E.c * t + ξ_lo)) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ axialCoord x + (E.c * s + ξ_lo)) E.c t := by
      simpa using (((hasDerivAt_id t).const_mul E.c).add_const ξ_lo).const_add (axialCoord x)
    have h2 := ((hφd (axialCoord x + (E.c * t + ξ_lo))).hasDerivAt.comp t h1).add_const (-2 * ε)
    refine h2.congr_deriv ?_
    rw [show axialCoord x + (E.c * t + ξ_lo) = axialCoord x + E.c * t + ξ_lo by ring]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (E.lipF * (p.1 - T))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
    have hφ_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        E.φ (axialCoord p.2 + E.c * p.1 + ξ_lo)) :=
      E.hφ_c2.continuous.comp (((continuous_axialCoord.comp continuous_snd).add
        (continuous_const.mul continuous_fst)).add continuous_const)
    have hu_c : ContinuousOn (Function.uncurry E.u) (Icc T (T + τ) ×ˢ S_cl) :=
      hu_cont.mono (prod_mono (subset_univ _) fun x hx ↦ hx.1)
    exact hexp_c.continuousOn.mul ((hu_c.sub hφ_c.continuousOn).add continuousOn_const)
  · intro t ht x hx _
    have h1 := hlow_ε t ht.1 x hx
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  · intro t ht x hx hax
    have hx_cl : x ∈ closure (cylDomain E.Ω) := subset_closure hx
    have hW₁_fun : W₁ t = Real.exp (E.lipF * (t - T)) • (E.u t - ψ t) :=
      funext fun y ↦ by rw [hW₁_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hdiff_c2 : ContDiffAt ℝ 2 (E.u t - ψ t) x := (hu_c2 t x hx).sub (hψ_c2 t).contDiffAt
    have hW₁_c2 : ContDiffAt ℝ 2 (W₁ t) x := by
      rw [hW₁_fun]; exact hdiff_c2.const_smul (Real.exp (E.lipF * (t - T)))
    have hdt_e : HasDerivAt (fun s : ℝ ↦ Real.exp (E.lipF * (s - T)))
        (E.lipF * Real.exp (E.lipF * (t - T))) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ E.lipF * (s - T)) E.lipF t := by
        simpa using ((hasDerivAt_id t).sub_const T).const_mul E.lipF
      exact hin.exp.congr_deriv (by ring)
    have hdt_w : HasDerivAt (fun s ↦ E.u s x - ψ s x)
        (deriv (fun s ↦ E.u s x) t - E.c * deriv E.φ (axialCoord x + E.c * t + ξ_lo)) t :=
      (hu_dt t x hx_cl).hasDerivAt.sub (hψ_dt t x)
    have hdt_W₁ : HasDerivAt (fun s ↦ W₁ s x)
        (Real.exp (E.lipF * (t - T)) * (E.lipF * (E.u t x - ψ t x) +
          (deriv (fun s ↦ E.u s x) t - E.c * deriv E.φ (axialCoord x + E.c * t + ξ_lo)))) t := by
      have hmul := (hdt_e.mul hdt_w).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hW₁_eq s x)
      exact hmul.congr_deriv (by ring)
    have hlap_W₁ : Laplacian.laplacian (W₁ t) x =
        Real.exp (E.lipF * (t - T)) *
          (Laplacian.laplacian (E.u t) x - deriv (deriv E.φ) (axialCoord x + E.c * t + ξ_lo)) := by
      rw [hW₁_fun, InnerProductSpace.laplacian_smul (Real.exp (E.lipF * (t - T))) hdiff_c2,
        (hu_c2 t x hx).laplacian_sub (hψ_c2 t).contDiffAt,
        laplacian_axialWave hn_pos E.hφ_c2 hdφd (E.c * t + ξ_lo) (-2 * ε) x, smul_eq_mul,
        show axialCoord x + (E.c * t + ξ_lo) = axialCoord x + E.c * t + ξ_lo by ring]
    have hkx0 : E.k x = 0 := hk_supp x hx_cl (Or.inl (by linarith [hax.2]))
    have hu_heat : deriv (fun s ↦ E.u s x) t - Laplacian.laplacian (E.u t) x = E.f (E.u t x) := by
      have hp := hu_pde t x hx
      rw [stationaryDriftOp_apply, hkx0, inner_zero_left, add_zero] at hp
      linarith
    set z : ℝ := axialCoord x + E.c * t + ξ_lo
    have hdiff_eq : deriv (fun s ↦ W₁ s x) t - Laplacian.laplacian (W₁ t) x =
        Real.exp (E.lipF * (t - T)) *
          (E.lipF * (E.u t x - E.φ z + 2 * ε) + (E.f (E.u t x) - E.f (E.φ z))) := by
      rw [hdt_W₁.deriv, hlap_W₁]
      have hode_z := hode z
      have hψ_val : E.u t x - ψ t x = E.u t x - E.φ z + 2 * ε := by
        dsimp only [ψ, z]; rw [add_assoc]; ring
      rw [hψ_val]
      dsimp only [z] at hode_z ⊢
      linear_combination Real.exp (E.lipF * (t - T)) * (hu_heat + hode_z)
    have hlip_b : |E.f (E.u t x) - E.f (E.φ z)| ≤ E.lipF * (E.u t x - E.φ z + 2 * ε) := by
      have h1 := E.hlip (E.u t x) (E.hb_u t x hx_cl) (E.φ z) ⟨(hφ_mem z).1.le, (hφ_mem z).2.le⟩
      have h2 : |E.u t x - E.φ z| ≤ E.u t x - E.φ z + 2 * ε := by
        rw [abs_le]
        have hlo := hlow_ε t ht.1.le x hx_cl
        exact ⟨by linarith, by linarith⟩
      exact h1.trans (mul_le_mul_of_nonneg_left h2 E.hL_pos.le)
    refine ⟨hdt_W₁.differentiableAt, hW₁_c2, ?_⟩
    rw [hdiff_eq]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [neg_le_abs (E.f (E.u t x) - E.f (E.φ z))])
  · intro t _ x hx _
    have hx_cl : x ∈ closure (cylDomain E.Ω) := by
      rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
    have hW₁_fun : W₁ t = Real.exp (E.lipF * (t - T)) • (E.u t - ψ t) :=
      funext fun y ↦ by rw [hW₁_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hdiff_c1 : ContDiffAt ℝ 1 (E.u t - ψ t) x :=
      (hu_c1 t x hx_cl).sub ((hψ_c2 t).of_le one_le_two).contDiffAt
    refine ⟨by rw [hW₁_fun]; exact hdiff_c1.const_smul (Real.exp (E.lipF * (t - T))),
      fun ν' hν' ↦ ?_⟩
    have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c1 t x hx_cl).differentiableAt one_ne_zero
    have hd1_ψ : DifferentiableAt ℝ (ψ t) x := (hψ_c2 t).differentiable (by decide) x
    rw [hW₁_fun, TauCeti.gradient_const_smul, TauCeti.gradient_sub hd1_u hd1_ψ,
      RCLike.conj_to_real, inner_smul_left, inner_sub_left, hu_bc t x hx ν' hν',
      inner_grad_cylLiftNormal_axialWave hn_pos hφd (E.c * t + ξ_lo) (-2 * ε) x ν']
    simp

/-- Verify the heat-supersolution hypotheses for the `+ 2 * ε` upper-shift function `W₂`. -/
private lemma heat_supersol_upper_shift {n : ℕ} (E : WaveCtx n)
    {T τ a R_fix ξ_hi ε : ℝ} (hε : 0 < ε) (hslab_free : a + R_fix + 2 < -E.x₀)
    (hhi_ε : ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.u t x ≤ E.φ (axialCoord x + E.c * t + ξ_hi) + ε) :
    let W₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
      Real.exp (E.lipF * (t - T)) * (E.φ (axialCoord x + E.c * t + ξ_hi) - E.u t x + 2 * ε)
    let S_cl := {x ∈ closure (cylDomain E.Ω) | axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2)}
    ContinuousOn (Function.uncurry W₂) (Icc T (T + τ) ×ˢ S_cl) ∧
    (∀ t ∈ Icc T (T + τ), ∀ x ∈ closure (cylDomain E.Ω),
      axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2) → 0 ≤ W₂ t x) ∧
    (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylDomain E.Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      DifferentiableAt ℝ (fun s ↦ W₂ s x) t ∧ ContDiffAt ℝ 2 (W₂ t) x ∧
      0 ≤ deriv (fun s ↦ W₂ s x) t - Laplacian.laplacian (W₂ t) x) ∧
    (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylLateralBoundary E.Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      ContDiffAt ℝ 1 (W₂ t) x ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt E.Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (W₂ t) x) (cylLiftNormal ν') ≤ 0) := by
  intro W₂ S_cl
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨_, hφd, hdφd, hode, hφ_mem, _, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨_, _, hk_supp⟩ := hasLocalizedCylDrift_iff.mp E.hk
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp E.hu
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    E.φ (axialCoord x + (E.c * t + ξ_hi)) + (2 * ε)
  have hW₂_eq : ∀ t x, W₂ t x = Real.exp (E.lipF * (t - T)) * (ψ t x - E.u t x) := fun t x ↦ by
    dsimp only [W₂, ψ]; rw [add_assoc]; ring
  have hψ_c2 : ∀ t : ℝ, ContDiff ℝ 2 (ψ t) := fun t ↦
    contDiff_axialWave hn_pos E.hφ_c2 (E.c * t + ξ_hi) (2 * ε)
  have hψ_dt : ∀ t x, HasDerivAt (fun s ↦ ψ s x)
      (E.c * deriv E.φ (axialCoord x + E.c * t + ξ_hi)) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ axialCoord x + (E.c * s + ξ_hi)) E.c t := by
      simpa using (((hasDerivAt_id t).const_mul E.c).add_const ξ_hi).const_add (axialCoord x)
    have h2 := ((hφd (axialCoord x + (E.c * t + ξ_hi))).hasDerivAt.comp t h1).add_const (2 * ε)
    refine h2.congr_deriv ?_
    rw [show axialCoord x + (E.c * t + ξ_hi) = axialCoord x + E.c * t + ξ_hi by ring]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (E.lipF * (p.1 - T))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
    have hφ_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        E.φ (axialCoord p.2 + E.c * p.1 + ξ_hi)) :=
      E.hφ_c2.continuous.comp (((continuous_axialCoord.comp continuous_snd).add
        (continuous_const.mul continuous_fst)).add continuous_const)
    have hu_c : ContinuousOn (Function.uncurry E.u) (Icc T (T + τ) ×ˢ S_cl) :=
      hu_cont.mono (prod_mono (subset_univ _) fun x hx ↦ hx.1)
    exact hexp_c.continuousOn.mul ((hφ_c.continuousOn.sub hu_c).add continuousOn_const)
  · intro t ht x hx _
    have h1 := hhi_ε t ht.1 x hx
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  · intro t ht x hx hax
    have hx_cl : x ∈ closure (cylDomain E.Ω) := subset_closure hx
    have hW₂_fun : W₂ t = Real.exp (E.lipF * (t - T)) • (ψ t - E.u t) :=
      funext fun y ↦ by rw [hW₂_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hdiff_c2 : ContDiffAt ℝ 2 (ψ t - E.u t) x := (hψ_c2 t).contDiffAt.sub (hu_c2 t x hx)
    have hW₂_c2 : ContDiffAt ℝ 2 (W₂ t) x := by
      rw [hW₂_fun]; exact hdiff_c2.const_smul (Real.exp (E.lipF * (t - T)))
    have hdt_e : HasDerivAt (fun s : ℝ ↦ Real.exp (E.lipF * (s - T)))
        (E.lipF * Real.exp (E.lipF * (t - T))) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ E.lipF * (s - T)) E.lipF t := by
        simpa using ((hasDerivAt_id t).sub_const T).const_mul E.lipF
      exact hin.exp.congr_deriv (by ring)
    have hdt_w : HasDerivAt (fun s ↦ ψ s x - E.u s x)
        (E.c * deriv E.φ (axialCoord x + E.c * t + ξ_hi) - deriv (fun s ↦ E.u s x) t) t :=
      (hψ_dt t x).sub (hu_dt t x hx_cl).hasDerivAt
    have hdt_W₂ : HasDerivAt (fun s ↦ W₂ s x)
        (Real.exp (E.lipF * (t - T)) * (E.lipF * (ψ t x - E.u t x) +
          (E.c * deriv E.φ (axialCoord x + E.c * t + ξ_hi) - deriv (fun s ↦ E.u s x) t))) t := by
      have hmul := (hdt_e.mul hdt_w).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hW₂_eq s x)
      exact hmul.congr_deriv (by ring)
    have hlap_W₂ : Laplacian.laplacian (W₂ t) x =
        Real.exp (E.lipF * (t - T)) *
          (deriv (deriv E.φ) (axialCoord x + E.c * t + ξ_hi) - Laplacian.laplacian (E.u t) x) := by
      rw [hW₂_fun, InnerProductSpace.laplacian_smul (Real.exp (E.lipF * (t - T))) hdiff_c2,
        (hψ_c2 t).contDiffAt.laplacian_sub (hu_c2 t x hx),
        laplacian_axialWave hn_pos E.hφ_c2 hdφd (E.c * t + ξ_hi) (2 * ε) x, smul_eq_mul,
        show axialCoord x + (E.c * t + ξ_hi) = axialCoord x + E.c * t + ξ_hi by ring]
    have hkx0 : E.k x = 0 := hk_supp x hx_cl (Or.inl (by linarith [hax.2]))
    have hu_heat : deriv (fun s ↦ E.u s x) t - Laplacian.laplacian (E.u t) x = E.f (E.u t x) := by
      have hp := hu_pde t x hx
      rw [stationaryDriftOp_apply, hkx0, inner_zero_left, add_zero] at hp
      linarith
    set z : ℝ := axialCoord x + E.c * t + ξ_hi
    have hdiff_eq : deriv (fun s ↦ W₂ s x) t - Laplacian.laplacian (W₂ t) x =
        Real.exp (E.lipF * (t - T)) *
          (E.lipF * (E.φ z - E.u t x + 2 * ε) + (E.f (E.φ z) - E.f (E.u t x))) := by
      rw [hdt_W₂.deriv, hlap_W₂]
      have hode_z := hode z
      have hψ_val : ψ t x - E.u t x = E.φ z - E.u t x + 2 * ε := by
        dsimp only [ψ, z]; rw [add_assoc]; ring
      rw [hψ_val]
      dsimp only [z] at hode_z ⊢
      linear_combination Real.exp (E.lipF * (t - T)) * (-hu_heat - hode_z)
    have hlip_b : |E.f (E.φ z) - E.f (E.u t x)| ≤ E.lipF * (E.φ z - E.u t x + 2 * ε) := by
      have h1 := E.hlip (E.φ z) ⟨(hφ_mem z).1.le, (hφ_mem z).2.le⟩ (E.u t x) (E.hb_u t x hx_cl)
      have h2 : |E.φ z - E.u t x| ≤ E.φ z - E.u t x + 2 * ε := by
        rw [abs_le]
        have hhi := hhi_ε t ht.1.le x hx_cl
        exact ⟨by linarith, by linarith⟩
      exact h1.trans (mul_le_mul_of_nonneg_left h2 E.hL_pos.le)
    refine ⟨hdt_W₂.differentiableAt, hW₂_c2, ?_⟩
    rw [hdiff_eq]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [neg_le_abs (E.f (E.φ z) - E.f (E.u t x))])
  · intro t _ x hx _
    have hx_cl : x ∈ closure (cylDomain E.Ω) := by
      rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
    have hW₂_fun : W₂ t = Real.exp (E.lipF * (t - T)) • (ψ t - E.u t) :=
      funext fun y ↦ by rw [hW₂_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hdiff_c1 : ContDiffAt ℝ 1 (ψ t - E.u t) x :=
      ((hψ_c2 t).of_le one_le_two).contDiffAt.sub (hu_c1 t x hx_cl)
    refine ⟨by rw [hW₂_fun]; exact hdiff_c1.const_smul (Real.exp (E.lipF * (t - T))),
      fun ν' hν' ↦ ?_⟩
    have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c1 t x hx_cl).differentiableAt one_ne_zero
    have hd1_ψ : DifferentiableAt ℝ (ψ t) x := (hψ_c2 t).differentiable (by decide) x
    rw [hW₂_fun, TauCeti.gradient_const_smul, TauCeti.gradient_sub hd1_ψ hd1_u,
      RCLike.conj_to_real, inner_smul_left, inner_sub_left, hu_bc t x hx ν' hν',
      inner_grad_cylLiftNormal_axialWave hn_pos hφd (E.c * t + ξ_hi) (2 * ε) x ν']
    simp

/-- Lower-shift branch of the Chen squeezing step after `cyl_heat_positivity`. -/
private lemma chen_squeeze_lower_finish {n : ℕ} (E : WaveCtx n)
    {z_low ξ_lo ξ_hi D D₀ R_fix τ κ_heat m_ball c_gain σ₀ δ_shift q₀ ε T a : ℝ}
    (hlo_z : z_low ≤ ξ_lo) (hD_pos : 0 < D) (hD_eq : D = ξ_hi - ξ_lo)
    (hD_le_D₀ : D ≤ D₀) (hR_fix : R_fix = E.zTail + E.zMid + D₀ + 2 * E.c + 2)
    (hτ_gt1 : 1 < τ) (hτ_lt2 : τ < 2) (hκ_pos : 0 < κ_heat) (hm_ball_pos : 0 < m_ball)
    (hc_gain : c_gain = κ_heat * Real.exp (-2 * E.lipF) * m_ball / 2)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / 8)
    (hδ_eq : δ_shift = 2 * σ₀ * D) (hδ_pos : 0 < δ_shift)
    (hMφ_δ : E.bφ * δ_shift ≤ (c_gain / 2) * D)
    (hq₀_pos : 0 < q₀) (hq₀_eq : q₀ = (E.βfm / (2 * E.kfm)) * δ_shift)
    (hq₀_le_η₀ : q₀ ≤ E.η₀) (hshift_eq : (E.kfm / E.βfm) * q₀ = σ₀ * D)
    (hε_gain : 2 * ε ≤ (c_gain / 4) * D) (hε_q₀ : ε ≤ q₀ / 4)
    (ha_eq : a = -E.c * T - (ξ_lo + ξ_hi) / 2)
    (hclr_base : E.zMid < -E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)
    (hdrift_base : E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) ≤ E.γ * q₀)
    (htr : AsympTrapped E ξ_lo ξ_hi)
    (hlow_Tτ : ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) - ε ≤ E.u (T + τ) x)
    (hgain_in : ∀ x ∈ closure (cylDomain E.Ω), axialCoord x ∈ Icc (a - R_fix) (a + R_fix) →
      κ_heat * (m_ball * (D / 2)) ≤ Real.exp (E.lipF * (T + τ - T)) *
        (E.u (T + τ) x - E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) + 2 * ε)) :
    ∃ ξ_lo' ξ_hi' : ℝ, ξ_lo ≤ ξ_lo' ∧ ξ_lo' ≤ ξ_hi' ∧ ξ_hi' ≤ ξ_hi ∧
      ξ_hi' - ξ_lo' ≤ (1 - σ₀) * (ξ_hi - ξ_lo) ∧ AsympTrapped E ξ_lo' ξ_hi' := by
  obtain ⟨hc_pos, hφd, _, _, _, _, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  have hcτ_lt : E.c * τ < 2 * E.c := by
    have := mul_lt_mul_of_pos_left hτ_lt2 hc_pos; linarith
  have hcτ_gt : E.c < E.c * τ := by
    have := mul_lt_mul_of_pos_left hτ_gt1 hc_pos; linarith
  have hδ_le_q : δ_shift ≤ D / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * σ₀ ≤ 1 / 4) hD_pos.le
    linarith
  have hinit_Tτ : ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift)) - q₀ ≤ E.u (T + τ) x := by
    intro x hx_cl
    by_cases hin : axialCoord x ∈ Icc (a - R_fix) (a + R_fix)
    · have hW_ge := hgain_in x hx_cl hin
      have hexp_le : Real.exp (-2 * E.lipF) ≤ Real.exp (-E.lipF * τ) :=
        Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_left hτ_lt2.le E.hL_pos.le; linarith)
      have hpos_gain : c_gain * D ≤
          E.u (T + τ) x - E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) + 2 * ε := by
        have h1 : Real.exp (-(E.lipF * τ)) * (κ_heat * (m_ball * (D / 2))) ≤
            Real.exp (-(E.lipF * τ)) * (Real.exp (E.lipF * (T + τ - T)) *
              (E.u (T + τ) x - E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) + 2 * ε)) :=
          mul_le_mul_of_nonneg_left hW_ge (Real.exp_pos _).le
        have hcancel : Real.exp (-(E.lipF * τ)) * (Real.exp (E.lipF * (T + τ - T)) *
              (E.u (T + τ) x - E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) + 2 * ε)) =
            E.u (T + τ) x - E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) + 2 * ε := by
          rw [show T + τ - T = τ by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, one_mul]
        rw [hcancel] at h1
        have h2 : c_gain * D ≤ Real.exp (-(E.lipF * τ)) * (κ_heat * (m_ball * (D / 2))) := by
          rw [hc_gain]
          have hexp_le' : Real.exp (-2 * E.lipF) ≤ Real.exp (-(E.lipF * τ)) := by
            simpa [neg_mul] using hexp_le
          have hfac : 0 ≤ κ_heat * m_ball * D / 2 := by positivity
          have := mul_le_mul_of_nonneg_right hexp_le' hfac
          linarith
        exact h2.trans h1
      have hlip_δ : E.φ (axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift)) -
          E.φ (axialCoord x + E.c * (T + τ) + ξ_lo) ≤ E.bφ * δ_shift := by
        have h1 := E.hM_φ_lip (axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift))
          (axialCoord x + E.c * (T + τ) + ξ_lo)
        have h2 : |(axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift)) -
            (axialCoord x + E.c * (T + τ) + ξ_lo)| = δ_shift := by
          rw [show (axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift)) -
            (axialCoord x + E.c * (T + τ) + ξ_lo) = δ_shift by ring, abs_of_pos hδ_pos]
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      have hcg_nonneg : 0 ≤ c_gain * D := by rw [hc_gain]; positivity
      have hcg2 : c_gain / 2 * D = c_gain * D / 2 := by ring
      have hcg4 : c_gain / 4 * D = c_gain * D / 4 := by ring
      linarith
    · have htr_x := hlow_Tτ x hx_cl
      set z₁ : ℝ := axialCoord x + E.c * (T + τ) + ξ_lo
      set z₂ : ℝ := axialCoord x + E.c * (T + τ) + (ξ_lo + δ_shift)
      have htail_diff : E.φ z₂ - E.φ z₁ ≤ (E.βfm / (4 * E.kfm)) * δ_shift := by
        have hout : axialCoord x < a - R_fix ∨ a + R_fix < axialCoord x := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hin; exact hin
        have hderiv_seg : ∀ z ∈ Icc z₁ z₂, deriv E.φ z ≤ E.βfm / (4 * E.kfm) := fun z hz ↦ by
          apply E.hZ_tail_bound
          rcases hout with hleft | hright
          · have hz_neg : z ≤ -E.zTail := by
              have : z₂ ≤ -E.zTail := by
                dsimp only [z₂]; linarith [E.hZ_mid_pos]
              linarith [hz.2]
            rw [abs_of_neg (by linarith [E.hZ_tail_pos])]; linarith
          · have hz_pos : E.zTail ≤ z := by
              have : E.zTail ≤ z₁ := by
                dsimp only [z₁]; linarith [E.hZ_mid_pos]
              linarith [hz.1]
            rw [abs_of_pos (by linarith [E.hZ_tail_pos])]; exact hz_pos
        have hmv := wave_sub_le_mul_of_deriv_le hφd hderiv_seg
          ⟨le_rfl, by dsimp [z₁, z₂]; linarith⟩ ⟨by dsimp [z₁, z₂]; linarith, le_rfl⟩
          (by dsimp [z₁, z₂]; linarith)
        rwa [show z₂ - z₁ = δ_shift by dsimp [z₁, z₂]; ring] at hmv
      have hq_half : (E.βfm / (4 * E.kfm)) * δ_shift = q₀ / 2 := by
        rw [hq₀_eq]; ring
      dsimp only [z₁, z₂] at htail_diff
      linarith
  have harg_le : -E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀ ≤
      -E.x₀ + E.c * (T + τ) + (ξ_lo + δ_shift) - (E.kfm / E.βfm) * E.η₀ := by
    linarith
  have hbar := E.hlower (T := T + τ) (ξ₀ := ξ_lo + δ_shift) (q₀ := q₀)
    hq₀_pos hq₀_le_η₀ hinit_Tτ (lt_of_lt_of_le hclr_base harg_le) (by
      have hexp_le : Real.exp (-E.αφ * (-E.x₀ + E.c * (T + τ) + (ξ_lo + δ_shift) -
          (E.kfm / E.βfm) * E.η₀)) ≤
          Real.exp (-E.αφ * (-E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) :=
        Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_left harg_le E.hα_pos.le; linarith)
      exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg E.hM_k_nonneg E.hC_φ_pos.le)).trans
        hdrift_base)
  have hshift_simp : ξ_lo + δ_shift - (E.kfm / E.βfm) * q₀ = ξ_lo + σ₀ * D := by
    rw [hshift_eq, hδ_eq]; ring
  rw [hshift_simp] at hbar
  have hσD_pos : 0 < σ₀ * D := mul_pos hσ₀_pos hD_pos
  have hσD_le : σ₀ * D ≤ D := mul_le_of_le_one_left hD_pos.le (by linarith)
  refine ⟨ξ_lo + σ₀ * D, ξ_hi, by linarith, by linarith, le_rfl,
    le_of_eq (by rw [hD_eq]; ring), asympTrapped_of_exp_lower E htr hbar⟩

/-- Upper-shift branch of the Chen squeezing step after `cyl_heat_positivity`. -/
private lemma chen_squeeze_upper_finish {n : ℕ} (E : WaveCtx n)
    {z_low ξ_lo ξ_hi D D₀ R_fix τ κ_heat m_ball c_gain σ₀ δ_shift q₀ ε T a : ℝ}
    (hlo_z : z_low ≤ ξ_lo) (hD_pos : 0 < D) (hD_eq : D = ξ_hi - ξ_lo)
    (hD_le_D₀ : D ≤ D₀) (hR_fix : R_fix = E.zTail + E.zMid + D₀ + 2 * E.c + 2)
    (hτ_gt1 : 1 < τ) (hτ_lt2 : τ < 2) (hκ_pos : 0 < κ_heat) (hm_ball_pos : 0 < m_ball)
    (hc_gain : c_gain = κ_heat * Real.exp (-2 * E.lipF) * m_ball / 2)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / 8)
    (hδ_eq : δ_shift = 2 * σ₀ * D) (hδ_pos : 0 < δ_shift)
    (hMφ_δ : E.bφ * δ_shift ≤ (c_gain / 2) * D)
    (hq₀_pos : 0 < q₀) (hq₀_eq : q₀ = (E.βfm / (2 * E.kfm)) * δ_shift)
    (hq₀_le_η₀ : q₀ ≤ E.η₀) (hshift_eq : (E.kfm / E.βfm) * q₀ = σ₀ * D)
    (hε_gain : 2 * ε ≤ (c_gain / 4) * D) (hε_q₀ : ε ≤ q₀ / 4)
    (ha_eq : a = -E.c * T - (ξ_lo + ξ_hi) / 2)
    (hclr_base : E.zMid < -E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)
    (hdrift_base : E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) ≤ E.γ * q₀)
    (htr : AsympTrapped E ξ_lo ξ_hi)
    (hhi_Tτ : ∀ x ∈ closure (cylDomain E.Ω),
      E.u (T + τ) x ≤ E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) + ε)
    (hgain_in : ∀ x ∈ closure (cylDomain E.Ω), axialCoord x ∈ Icc (a - R_fix) (a + R_fix) →
      κ_heat * (m_ball * (D / 2)) ≤ Real.exp (E.lipF * (T + τ - T)) *
        (E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) - E.u (T + τ) x + 2 * ε)) :
    ∃ ξ_lo' ξ_hi' : ℝ, ξ_lo ≤ ξ_lo' ∧ ξ_lo' ≤ ξ_hi' ∧ ξ_hi' ≤ ξ_hi ∧
      ξ_hi' - ξ_lo' ≤ (1 - σ₀) * (ξ_hi - ξ_lo) ∧ AsympTrapped E ξ_lo' ξ_hi' := by
  obtain ⟨hc_pos, hφd, _, _, _, _, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  have hcτ_lt : E.c * τ < 2 * E.c := by
    have := mul_lt_mul_of_pos_left hτ_lt2 hc_pos; linarith
  have hcτ_gt : E.c < E.c * τ := by
    have := mul_lt_mul_of_pos_left hτ_gt1 hc_pos; linarith
  have hδ_le_q : δ_shift ≤ D / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * σ₀ ≤ 1 / 4) hD_pos.le
    linarith
  have hinit_Tτ : ∀ x ∈ closure (cylDomain E.Ω),
      E.u (T + τ) x ≤ E.φ (axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift)) + q₀ := by
    intro x hx_cl
    by_cases hin : axialCoord x ∈ Icc (a - R_fix) (a + R_fix)
    · have hW_ge := hgain_in x hx_cl hin
      have hexp_le : Real.exp (-2 * E.lipF) ≤ Real.exp (-E.lipF * τ) :=
        Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_left hτ_lt2.le E.hL_pos.le; linarith)
      have hpos_gain : c_gain * D ≤
          E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) - E.u (T + τ) x + 2 * ε := by
        have h1 : Real.exp (-(E.lipF * τ)) * (κ_heat * (m_ball * (D / 2))) ≤
            Real.exp (-(E.lipF * τ)) * (Real.exp (E.lipF * (T + τ - T)) *
              (E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) - E.u (T + τ) x + 2 * ε)) :=
          mul_le_mul_of_nonneg_left hW_ge (Real.exp_pos _).le
        have hcancel : Real.exp (-(E.lipF * τ)) * (Real.exp (E.lipF * (T + τ - T)) *
              (E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) - E.u (T + τ) x + 2 * ε)) =
            E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) - E.u (T + τ) x + 2 * ε := by
          rw [show T + τ - T = τ by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, one_mul]
        rw [hcancel] at h1
        have h2 : c_gain * D ≤ Real.exp (-(E.lipF * τ)) * (κ_heat * (m_ball * (D / 2))) := by
          rw [hc_gain]
          have hexp_le' : Real.exp (-2 * E.lipF) ≤ Real.exp (-(E.lipF * τ)) := by
            simpa [neg_mul] using hexp_le
          have hfac : 0 ≤ κ_heat * m_ball * D / 2 := by positivity
          have := mul_le_mul_of_nonneg_right hexp_le' hfac
          linarith
        exact h2.trans h1
      have hlip_δ : E.φ (axialCoord x + E.c * (T + τ) + ξ_hi) -
          E.φ (axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift)) ≤ E.bφ * δ_shift := by
        have h1 := E.hM_φ_lip (axialCoord x + E.c * (T + τ) + ξ_hi)
          (axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift))
        have h2 : |(axialCoord x + E.c * (T + τ) + ξ_hi) -
            (axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift))| = δ_shift := by
          rw [show (axialCoord x + E.c * (T + τ) + ξ_hi) -
            (axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift)) = δ_shift by ring,
            abs_of_pos hδ_pos]
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      have hcg_nonneg : 0 ≤ c_gain * D := by rw [hc_gain]; positivity
      have hcg2 : c_gain / 2 * D = c_gain * D / 2 := by ring
      have hcg4 : c_gain / 4 * D = c_gain * D / 4 := by ring
      linarith
    · have htr_x := hhi_Tτ x hx_cl
      set z₁ : ℝ := axialCoord x + E.c * (T + τ) + (ξ_hi - δ_shift)
      set z₂ : ℝ := axialCoord x + E.c * (T + τ) + ξ_hi
      have htail_diff : E.φ z₂ - E.φ z₁ ≤ (E.βfm / (4 * E.kfm)) * δ_shift := by
        have hout : axialCoord x < a - R_fix ∨ a + R_fix < axialCoord x := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hin; exact hin
        have hderiv_seg : ∀ z ∈ Icc z₁ z₂, deriv E.φ z ≤ E.βfm / (4 * E.kfm) := fun z hz ↦ by
          apply E.hZ_tail_bound
          rcases hout with hleft | hright
          · have hz_neg : z ≤ -E.zTail := by
              have : z₂ ≤ -E.zTail := by
                dsimp only [z₂]; linarith [E.hZ_mid_pos]
              linarith [hz.2]
            rw [abs_of_neg (by linarith [E.hZ_tail_pos])]; linarith
          · have hz_pos : E.zTail ≤ z := by
              have : E.zTail ≤ z₁ := by
                dsimp only [z₁]; linarith [E.hZ_mid_pos]
              linarith [hz.1]
            rw [abs_of_pos (by linarith [E.hZ_tail_pos])]; exact hz_pos
        have hmv := wave_sub_le_mul_of_deriv_le hφd hderiv_seg
          ⟨le_rfl, by dsimp [z₁, z₂]; linarith⟩ ⟨by dsimp [z₁, z₂]; linarith, le_rfl⟩
          (by dsimp [z₁, z₂]; linarith)
        rwa [show z₂ - z₁ = δ_shift by dsimp [z₁, z₂]; ring] at hmv
      have hq_half : (E.βfm / (4 * E.kfm)) * δ_shift = q₀ / 2 := by
        rw [hq₀_eq]; ring
      dsimp only [z₁, z₂] at htail_diff
      linarith
  have harg_le : -E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀ ≤
      -E.x₀ + E.c * (T + τ) + (ξ_hi - δ_shift) := by
    have hpos_term : 0 ≤ (E.kfm / E.βfm) * E.η₀ :=
      mul_nonneg (div_nonneg E.hK_pos.le E.hβ_pos.le) E.hη₀_pos.le
    linarith
  have hbar := E.hupper (T := T + τ) (ξ₀ := ξ_hi - δ_shift) (q₀ := q₀)
    hq₀_pos hq₀_le_η₀ hinit_Tτ (lt_of_lt_of_le hclr_base harg_le) (by
      have hexp_le : Real.exp (-E.αφ * (-E.x₀ + E.c * (T + τ) + (ξ_hi - δ_shift))) ≤
          Real.exp (-E.αφ * (-E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) :=
        Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_left harg_le E.hα_pos.le; linarith)
      exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg E.hM_k_nonneg E.hC_φ_pos.le)).trans
        hdrift_base)
  have hshift_simp : ξ_hi - δ_shift + (E.kfm / E.βfm) * q₀ = ξ_hi - σ₀ * D := by
    rw [hshift_eq, hδ_eq]; ring
  rw [hshift_simp] at hbar
  have hσD_pos : 0 < σ₀ * D := mul_pos hσ₀_pos hD_pos
  have hσD_le : σ₀ * D ≤ D := mul_le_of_le_one_left hD_pos.le (by linarith)
  refine ⟨ξ_lo, ξ_hi - σ₀ * D, le_rfl, by linarith, by linarith,
    le_of_eq (by rw [hD_eq]; ring), asympTrapped_of_exp_upper E htr hbar⟩

/-- Iterate a uniform geometric squeezing step on `[z_low, z_high]` to obtain convergence to a
shifted wave `φ(x₁ + c t + β)` with `β ∈ [z_low, z_high]`. -/
private lemma chen_nested_convergence {n : ℕ} (E : WaveCtx n) {z_low z_high σ₀ : ℝ}
    (hz_le : z_low ≤ z_high) (hσ₀_pos : 0 < σ₀) (hσ₀_lt1 : σ₀ < 1)
    (htrap0 : AsympTrapped E z_low z_high)
    (hsqueeze : ∀ ξ_lo ξ_hi : ℝ, z_low ≤ ξ_lo → ξ_lo ≤ ξ_hi → ξ_hi ≤ z_high →
      AsympTrapped E ξ_lo ξ_hi →
      ∃ ξ_lo' ξ_hi' : ℝ, ξ_lo ≤ ξ_lo' ∧ ξ_lo' ≤ ξ_hi' ∧ ξ_hi' ≤ ξ_hi ∧
        ξ_hi' - ξ_lo' ≤ (1 - σ₀) * (ξ_hi - ξ_lo) ∧ AsympTrapped E ξ_lo' ξ_hi') :
    ∃ β : ℝ, β ∈ Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop E.Ω E.φ E.c β E.u := by
  let P : ℝ × ℝ → Prop := fun p ↦
    z_low ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ z_high ∧ AsympTrapped E p.1 p.2
  have hstep_fn : ∀ s : {p : ℝ × ℝ // P p},
      ∃ s' : {p : ℝ × ℝ // P p}, s.1.1 ≤ s'.1.1 ∧ s'.1.2 ≤ s.1.2 ∧
        s'.1.2 - s'.1.1 ≤ (1 - σ₀) * (s.1.2 - s.1.1) := fun ⟨⟨a, b⟩, ha, hab, hb, htr⟩ ↦ by
    obtain ⟨a', b', haa', ha'b', hb'b, hwidth, htr'⟩ := hsqueeze a b ha hab hb htr
    exact ⟨⟨(a', b'), ha.trans haa', ha'b', hb'b.trans hb, htr'⟩, haa', hb'b, hwidth⟩
  choose next hnext_lo hnext_hi hnext_w using hstep_fn
  let s₀ : {p : ℝ × ℝ // P p} := ⟨(z_low, z_high), le_rfl, hz_le, le_rfl, htrap0⟩
  let seq : ℕ → {p : ℝ × ℝ // P p} := fun m ↦ Nat.rec s₀ (fun _ s ↦ next s) m
  have hlo_mono : Monotone (fun m ↦ (seq m).1.1) :=
    monotone_nat_of_le_succ fun m ↦ hnext_lo (seq m)
  have hhi_anti : Antitone (fun m ↦ (seq m).1.2) :=
    antitone_nat_of_succ_le fun m ↦ hnext_hi (seq m)
  have hwidth : ∀ m : ℕ, (seq m).1.2 - (seq m).1.1 ≤ (1 - σ₀) ^ m * (z_high - z_low) := by
    intro m
    induction m with
    | zero => simp [seq, s₀]
    | succ m ih =>
      have h1 : (seq (m + 1)).1.2 - (seq (m + 1)).1.1 ≤
          (1 - σ₀) * ((seq m).1.2 - (seq m).1.1) := hnext_w (seq m)
      have h1m_nn : 0 ≤ 1 - σ₀ := by linarith
      calc (seq (m + 1)).1.2 - (seq (m + 1)).1.1
          ≤ (1 - σ₀) * ((seq m).1.2 - (seq m).1.1) := h1
        _ ≤ (1 - σ₀) * ((1 - σ₀) ^ m * (z_high - z_low)) :=
            mul_le_mul_of_nonneg_left ih h1m_nn
        _ = (1 - σ₀) ^ (m + 1) * (z_high - z_low) := by rw [pow_succ']; ring
  let β : ℝ := sSup (range fun m : ℕ ↦ (seq m).1.1)
  have hbdd_above : BddAbove (range fun m : ℕ ↦ (seq m).1.1) :=
    ⟨z_high, by rintro _ ⟨m, rfl⟩; exact (seq m).2.2.1.trans (seq m).2.2.2.1⟩
  have hlo_le_β : ∀ m : ℕ, (seq m).1.1 ≤ β := fun m ↦ le_csSup hbdd_above ⟨m, rfl⟩
  have hβ_le_hi : ∀ m : ℕ, β ≤ (seq m).1.2 := fun m ↦ by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    rcases le_total k m with hkm | hmk
    · exact (hlo_mono hkm).trans (seq m).2.2.1
    · exact (seq k).2.2.1.trans (hhi_anti hmk)
  have hβ_mem : β ∈ Icc z_low z_high :=
    ⟨(seq 0).2.1.trans (hlo_le_β 0), (hβ_le_hi 0).trans (seq 0).2.2.2.1⟩
  refine ⟨β, hβ_mem, convergesToShiftedWaveAtTop_iff.mpr fun ε hε ↦ ?_⟩
  have hlim_w : Tendsto (fun m : ℕ ↦ E.bφ * ((1 - σ₀) ^ m * (z_high - z_low))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 - σ₀) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hlim_w.eventually (gt_mem_nhds (half_pos hε)))
  have hm_lt : E.bφ * ((1 - σ₀) ^ m * (z_high - z_low)) < ε / 2 := hm m le_rfl
  obtain ⟨T_ε, hT_ε⟩ := (seq m).2.2.2.2 (ε / 2) (half_pos hε)
  refine ⟨T_ε, fun t ht x hx ↦ ?_⟩
  have htr := hT_ε t ht x hx
  have hlo_diff : |E.φ (axialCoord x + E.c * t + β) -
      E.φ (axialCoord x + E.c * t + (seq m).1.1)| < ε / 2 := by
    have h1 := E.hM_φ_lip (axialCoord x + E.c * t + β) (axialCoord x + E.c * t + (seq m).1.1)
    have h2 : |(axialCoord x + E.c * t + β) - (axialCoord x + E.c * t + (seq m).1.1)| =
        β - (seq m).1.1 := by
      rw [show (axialCoord x + E.c * t + β) - (axialCoord x + E.c * t + (seq m).1.1) =
        β - (seq m).1.1 by ring, abs_of_nonneg (sub_nonneg.mpr (hlo_le_β m))]
    rw [h2] at h1
    have h3 : β - (seq m).1.1 ≤ (1 - σ₀) ^ m * (z_high - z_low) :=
      (sub_le_sub_right (hβ_le_hi m) _).trans (hwidth m)
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h3 E.hM_φ_pos.le)) hm_lt
  have hhi_diff : |E.φ (axialCoord x + E.c * t + (seq m).1.2) -
      E.φ (axialCoord x + E.c * t + β)| < ε / 2 := by
    have h1 := E.hM_φ_lip (axialCoord x + E.c * t + (seq m).1.2) (axialCoord x + E.c * t + β)
    have h2 : |(axialCoord x + E.c * t + (seq m).1.2) - (axialCoord x + E.c * t + β)| =
        (seq m).1.2 - β := by
      rw [show (axialCoord x + E.c * t + (seq m).1.2) - (axialCoord x + E.c * t + β) =
        (seq m).1.2 - β by ring, abs_of_nonneg (sub_nonneg.mpr (hβ_le_hi m))]
    rw [h2] at h1
    have h3 : (seq m).1.2 - β ≤ (1 - σ₀) ^ m * (z_high - z_low) :=
      (sub_le_sub_left (hlo_le_β m) _).trans (hwidth m)
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h3 E.hM_φ_pos.le)) hm_lt
  rw [abs_lt]
  constructor
  · linarith [htr.1, (abs_lt.mp hlo_diff).2]
  · linarith [htr.2, (abs_lt.mp hhi_diff).2]

/-- **Cylindrical asymptotic traveling-wave convergence**: any `[0, 1]`-valued classical entire
cylindrical solution `u` with localized drift `k` that is asymptotically trapped between two
shifted waves `φ(x₁ + c t + z_low)` and `φ(x₁ + c t + z_high)` converges uniformly on
`closure (cylDomain Ω)` to `φ(x₁ + c t + β)` for some `β ∈ [z_low, z_high]`. -/
theorem exists_convergesToShiftedWaveAtTop_of_isAsymptoticallyTrapped
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ z_low z_high : ℝ} {q_low q_high : ℝ → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (htrap : IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_low q_high u) :
    ∃ β : ℝ, β ∈ Set.Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop Ω φ c β u := by
  have hn_pos : 0 < n := by omega
  obtain ⟨lipF, γ, η₀, bφ, αφ, cφ, zMid, mφ, βfm, kfm, zTail,
    hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, _, _, hφ_c2,
    hM_φ_pos, hM_φ_deriv, hM_φ_lip, hα_pos, hC_φ_pos, _,
    hZ_mid_pos, _, _, hm_φ_pos, _, hβ_pos, _, _, hK_pos, _,
    hZ_tail_pos, hZ_tail_bound, hbarriers⟩ := exists_fifeMcLeod_barriers hf hφ
  obtain ⟨bk, hM_k_nonneg, hk_norm, _⟩ :=
    exists_bound_localizedCylDrift hn_pos hΩ.isSmoothBoundedDomain hk
  obtain ⟨hlower, hupper⟩ := hbarriers hn hΩ hk hM_k_nonneg hk_norm hu hb_u
  let E : WaveCtx n :=
    ⟨hn, Ω, hΩ, f, θ, φ, c, hf, hφ, k, x₀, hk, u, hu, hb_u,
      lipF, γ, η₀, bφ, αφ, cφ, bk, zMid, mφ, βfm, kfm, zTail,
      hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, hφ_c2,
      hM_φ_pos, hM_φ_deriv, hM_φ_lip, hα_pos, hC_φ_pos,
      hM_k_nonneg, hk_norm, hZ_mid_pos, hm_φ_pos, hβ_pos, hK_pos,
      hZ_tail_pos, hZ_tail_bound, hlower, hupper⟩
  obtain ⟨hc_pos, hφd, _, _, _, hφ'_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  have hφ_smono : StrictMono E.φ := strictMono_of_deriv_pos hφ'_pos
  -- Step 1: initial asymptotic trapping and `z_low ≤ z_high`.
  obtain ⟨hq_low, hq_high, htrap_all⟩ := isAsymptoticallyTrappedBetweenWaves_iff.mp htrap
  have htrap0 : AsympTrapped E z_low z_high := by
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hq_low.eventually (gt_mem_nhds hε))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hq_high.eventually (gt_mem_nhds hε))
    refine ⟨max t₀ (max T₁ T₂), fun t ht x hx ↦ ?_⟩
    have h0 := htrap_all t ((le_max_left _ _).trans ht) x hx
    have h1 := hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
    have h2 := hT₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hz_le : z_low ≤ z_high := by
    by_contra! hgt
    have hδ_pos : 0 < (E.φ z_low - E.φ z_high) / 3 := by
      have : E.φ z_high < E.φ z_low := hφ_smono hgt
      linarith
    obtain ⟨T_c, hT_c⟩ := htrap0 ((E.φ z_low - E.φ z_high) / 3) hδ_pos
    obtain ⟨y_w, hy_w⟩ := E.hΩ.nonempty
    let x_w : EuclideanSpace ℝ (Fin n) := cylCoordInsert y_w (-E.c * T_c)
    have hx_cl : x_w ∈ closure (cylDomain E.Ω) :=
      subset_closure (mem_cylDomain_iff.mpr
        ⟨hn_pos, by rw [cylCrossProj_cylCoordInsert hn_pos]; exact hy_w⟩)
    have hax : axialCoord x_w = -E.c * T_c := axialCoord_cylCoordInsert hn_pos y_w (-E.c * T_c)
    have htr := hT_c T_c le_rfl x_w hx_cl
    rw [show axialCoord x_w + E.c * T_c + z_low = z_low by rw [hax]; ring,
      show axialCoord x_w + E.c * T_c + z_high = z_high by rw [hax]; ring] at htr
    linarith [htr.1, htr.2]
  -- Step 2: fixed geometric parameters and one call to `cyl_heat_positivity`.
  let D₀ : ℝ := max (z_high - z_low) 1
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_fix : ℝ := E.zTail + E.zMid + D₀ + 2 * E.c + 2
  have hR_fix_pos : 0 < R_fix := by dsimp [R_fix]; linarith [E.hZ_tail_pos, E.hZ_mid_pos]
  obtain ⟨y₀, r_ball, τ, κ_heat, _, hr_ball_pos, hτ_gt1, hτ_lt2, hκ_pos, hball_sub, hheat⟩ :=
    cyl_heat_positivity E.hn E.hΩ hR_fix_pos
  obtain ⟨m_ball, hm_ball_pos, hm_ball_bound⟩ := exists_pos_lower_bound_deriv_wave E.hφ
    (a := -(R_fix + 2 + D₀)) (b := R_fix + 2 + D₀) (by linarith)
  let c_gain : ℝ := κ_heat * Real.exp (-2 * E.lipF) * m_ball / 2
  have hc_gain_pos : 0 < c_gain := by dsimp [c_gain]; positivity
  let σ₀ : ℝ := (1 / 2) * min (min (c_gain / (2 * E.bφ)) (1 / 4))
    ((2 * E.kfm * E.η₀) / (E.βfm * D₀))
  have hσ₀_pos : 0 < σ₀ := by
    dsimp only [σ₀]
    have h1 : 0 < c_gain / (2 * E.bφ) := div_pos hc_gain_pos (by linarith [E.hM_φ_pos])
    have h2 : 0 < (2 * E.kfm * E.η₀) / (E.βfm * D₀) :=
      div_pos (mul_pos (mul_pos zero_lt_two E.hK_pos) E.hη₀_pos) (mul_pos E.hβ_pos hD₀_pos)
    have hm1 : 0 < min (c_gain / (2 * E.bφ)) (1 / 4) := lt_min h1 (by norm_num)
    exact mul_pos (by norm_num) (lt_min hm1 h2)
  have hσ₀_le_eighth : σ₀ ≤ 1 / 8 := by
    have h1 : min (min (c_gain / (2 * E.bφ)) (1 / 4))
        ((2 * E.kfm * E.η₀) / (E.βfm * D₀)) ≤ 1 / 4 :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [σ₀]; linarith
  have hσ₀_gain : 2 * σ₀ ≤ c_gain / (2 * E.bφ) := by
    have h1 : min (min (c_gain / (2 * E.bφ)) (1 / 4))
        ((2 * E.kfm * E.η₀) / (E.βfm * D₀)) ≤ c_gain / (2 * E.bφ) :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [σ₀]; linarith
  have hσ₀_η : 2 * σ₀ ≤ (2 * E.kfm * E.η₀) / (E.βfm * D₀) := by
    have h1 : min (min (c_gain / (2 * E.bφ)) (1 / 4))
        ((2 * E.kfm * E.η₀) / (E.βfm * D₀)) ≤ (2 * E.kfm * E.η₀) / (E.βfm * D₀) :=
      min_le_right _ _
    dsimp only [σ₀]; linarith
  -- Step 3 & 4: apply Chen squeezing and iterate nested intervals to `β`.
  refine chen_nested_convergence E hz_le hσ₀_pos (by linarith) htrap0 ?_
  intro ξ_lo ξ_hi hlo_z hlohi hhi_z htr
  rcases hlohi.eq_or_lt with rfl | hD_lt
  · exact ⟨ξ_lo, ξ_lo, le_rfl, le_rfl, le_rfl, by simp, htr⟩
  set D : ℝ := ξ_hi - ξ_lo
  have hD_pos : 0 < D := sub_pos.mpr hD_lt
  have hD_le_D₀ : D ≤ D₀ := (by linarith : D ≤ z_high - z_low).trans (le_max_left _ _)
  set ξ_mid : ℝ := (ξ_lo + ξ_hi) / 2
  set δ_shift : ℝ := 2 * σ₀ * D
  have hδ_pos : 0 < δ_shift := by positivity
  have hMφ_δ : E.bφ * δ_shift ≤ (c_gain / 2) * D := by
    have hmul : (2 * σ₀) * (2 * E.bφ) ≤ c_gain :=
      (le_div_iff₀ (by linarith [E.hM_φ_pos])).mp hσ₀_gain
    have h1 := mul_le_mul_of_nonneg_right hmul hD_pos.le
    dsimp only [δ_shift]; linarith
  set q₀ : ℝ := (E.βfm / (2 * E.kfm)) * δ_shift
  have hq₀_pos : 0 < q₀ := mul_pos (div_pos E.hβ_pos (by linarith [E.hK_pos])) hδ_pos
  have hq₀_le_η₀ : q₀ ≤ E.η₀ := by
    have hmul : (2 * σ₀) * (E.βfm * D₀) ≤ 2 * E.kfm * E.η₀ :=
      (le_div_iff₀ (mul_pos E.hβ_pos hD₀_pos)).mp hσ₀_η
    have hmul2 : E.βfm * δ_shift ≤ 2 * E.kfm * E.η₀ := by
      have h1 : E.βfm * D ≤ E.βfm * D₀ := mul_le_mul_of_nonneg_left hD_le_D₀ E.hβ_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hσ₀_pos] : 0 ≤ 2 * σ₀)
      have h3 : E.βfm * δ_shift = (2 * σ₀) * (E.βfm * D) := by dsimp [δ_shift]; ring
      linarith
    dsimp only [q₀]
    have : (E.βfm / (2 * E.kfm)) * δ_shift = (E.βfm * δ_shift) / (2 * E.kfm) := by ring
    rw [this, div_le_iff₀ (by linarith [E.hK_pos])]
    linarith
  have hshift_eq : (E.kfm / E.βfm) * q₀ = σ₀ * D := by
    dsimp only [q₀, δ_shift]
    field_simp [E.hβ_pos.ne', E.hK_pos.ne']
  set ε : ℝ := min ((c_gain / 8) * D) (q₀ / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_gain : 2 * ε ≤ (c_gain / 4) * D := by
    have : ε ≤ (c_gain / 8) * D := min_le_left _ _
    linarith
  have hε_q₀ : ε ≤ q₀ / 4 := min_le_right _ _
  obtain ⟨T_ε, hT_ε⟩ := htr ε hε_pos
  have hlim_drift : Tendsto (fun s : ℝ ↦ E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * (s + 1) + z_low - (E.kfm / E.βfm) * E.η₀)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ -E.x₀ + E.c * (s + 1) + z_low - (E.kfm / E.βfm) * E.η₀)
        atTop atTop := by
      have h1 : Tendsto (fun s : ℝ ↦ E.c * (s + 1)) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc_pos
      have h2 : Tendsto (fun s : ℝ ↦
          E.c * (s + 1) + (-E.x₀ + z_low - (E.kfm / E.βfm) * E.η₀)) atTop atTop :=
        h1.atTop_add tendsto_const_nhds
      exact h2.congr fun s ↦ by ring
    have harg : Tendsto (fun s : ℝ ↦
        -E.αφ * (-E.x₀ + E.c * (s + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hlin.const_mul_atTop E.hα_pos)).congr fun s ↦ by dsimp; ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  obtain ⟨T_dr, hT_dr⟩ := eventually_atTop.mp
    (hlim_drift.eventually (gt_mem_nhds (mul_pos E.hγ_pos hq₀_pos)))
  let T_slab : ℝ := (E.x₀ + R_fix + 3 - ξ_mid) / E.c
  let T_clr : ℝ := (E.zMid + E.x₀ - z_low + (E.kfm / E.βfm) * E.η₀ + 1) / E.c
  let T : ℝ := max (max T_ε T_dr) (max T_slab T_clr)
  have hT_ge_ε : T_ε ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT_ge_dr : T_dr ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_ge_slab : T_slab ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_ge_clr : T_clr ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  set a : ℝ := -E.c * T - ξ_mid
  have hslab_free : a + R_fix + 2 < -E.x₀ := by
    have h1 : E.x₀ + R_fix + 3 - ξ_mid ≤ E.c * T := by
      have := (div_le_iff₀ hc_pos).mp hT_ge_slab; linarith
    dsimp only [a]; linarith
  have hclr_base : E.zMid < -E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀ := by
    have h1 : E.zMid + E.x₀ - z_low + (E.kfm / E.βfm) * E.η₀ + 1 ≤ E.c * T := by
      have := (div_le_iff₀ hc_pos).mp hT_ge_clr; linarith
    linarith [hc_pos]
  have hdrift_base : E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * (T + 1) + z_low - (E.kfm / E.βfm) * E.η₀)) ≤
      E.γ * q₀ := (hT_dr T hT_ge_dr).le
  have hB_sub_dom : ball (cylCoordInsert y₀ a) r_ball ⊆ cylDomain E.Ω := fun x hx ↦
    (hball_sub a (ball_subset_closedBall hx)).1
  have hB_ax : ∀ x ∈ ball (cylCoordInsert y₀ a) r_ball,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) := fun x hx ↦
    (hball_sub a (ball_subset_closedBall hx)).2
  obtain ⟨hE₁_meas, hE₂_meas, hcases⟩ := ball_wave_dichotomy E (p := cylCoordInsert y₀ a)
    (r := r_ball) (T := T) (ξ_mid := ξ_mid) hB_sub_dom
  rcases hcases with hvol1 | hvol2
  · let E₁ := {x ∈ ball (cylCoordInsert y₀ a) r_ball |
      E.φ (axialCoord x + E.c * T + ξ_mid) ≤ E.u T x}
    let W₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
      Real.exp (E.lipF * (t - T)) * (E.u t x - E.φ (axialCoord x + E.c * t + ξ_lo) + 2 * ε)
    obtain ⟨hW₁_cont, hW₁_nn, hW₁_reg, hW₁_bc⟩ := heat_supersol_lower_shift E (τ := τ)
      (a := a) (R_fix := R_fix) (ξ_lo := ξ_lo) hε_pos hslab_free
      (fun t ht x hx ↦ (hT_ε t (hT_ge_ε.trans ht) x hx).1)
    have hW₁_init : ∀ x ∈ E₁, m_ball * (D / 2) ≤ W₁ T x := fun x hx ↦ by
      have hax := hB_ax x hx.1
      have hz₁ : axialCoord x + E.c * T + ξ_lo ∈ Icc (-(R_fix + 2 + D₀)) (R_fix + 2 + D₀) := by
        dsimp only [a, ξ_mid, D] at hax ⊢; constructor <;> linarith [hax.1, hax.2]
      have hz₂ : axialCoord x + E.c * T + ξ_mid ∈ Icc (-(R_fix + 2 + D₀)) (R_fix + 2 + D₀) := by
        dsimp only [a, ξ_mid, D] at hax ⊢; constructor <;> linarith [hax.1, hax.2]
      have hmv := wave_sub_ge_mul_of_deriv_ge hφd hm_ball_bound hz₁ hz₂
        (by dsimp [ξ_mid]; linarith)
      have hdiff_eq : (axialCoord x + E.c * T + ξ_mid) - (axialCoord x + E.c * T + ξ_lo) =
          D / 2 := by dsimp [ξ_mid, D]; ring
      rw [hdiff_eq] at hmv
      dsimp only [W₁]
      rw [sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith [hx.2]
    have hgain_in := hheat T a (m_ball * (D / 2)) W₁ E₁ (by positivity) hE₁_meas
      (fun _ hx ↦ hx.1) hvol1 hW₁_cont hW₁_nn hW₁_reg hW₁_bc hW₁_init
    exact chen_squeeze_lower_finish E hlo_z hD_pos rfl hD_le_D₀ rfl hτ_gt1 hτ_lt2 hκ_pos
      hm_ball_pos rfl hσ₀_pos hσ₀_le_eighth rfl hδ_pos hMφ_δ hq₀_pos rfl hq₀_le_η₀ hshift_eq
      hε_gain hε_q₀ rfl hclr_base hdrift_base htr
      (fun x hx ↦ (hT_ε (T + τ) (by linarith) x hx).1) hgain_in
  · let E₂ := {x ∈ ball (cylCoordInsert y₀ a) r_ball |
      E.u T x < E.φ (axialCoord x + E.c * T + ξ_mid)}
    let W₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
      Real.exp (E.lipF * (t - T)) * (E.φ (axialCoord x + E.c * t + ξ_hi) - E.u t x + 2 * ε)
    obtain ⟨hW₂_cont, hW₂_nn, hW₂_reg, hW₂_bc⟩ := heat_supersol_upper_shift E (τ := τ)
      (a := a) (R_fix := R_fix) (ξ_hi := ξ_hi) hε_pos hslab_free
      (fun t ht x hx ↦ (hT_ε t (hT_ge_ε.trans ht) x hx).2)
    have hW₂_init : ∀ x ∈ E₂, m_ball * (D / 2) ≤ W₂ T x := fun x hx ↦ by
      have hax := hB_ax x hx.1
      have hz₁ : axialCoord x + E.c * T + ξ_mid ∈ Icc (-(R_fix + 2 + D₀)) (R_fix + 2 + D₀) := by
        dsimp only [a, ξ_mid, D] at hax ⊢; constructor <;> linarith [hax.1, hax.2]
      have hz₂ : axialCoord x + E.c * T + ξ_hi ∈ Icc (-(R_fix + 2 + D₀)) (R_fix + 2 + D₀) := by
        dsimp only [a, ξ_mid, D] at hax ⊢; constructor <;> linarith [hax.1, hax.2]
      have hmv := wave_sub_ge_mul_of_deriv_ge hφd hm_ball_bound hz₁ hz₂
        (by dsimp [ξ_mid]; linarith)
      have hdiff_eq : (axialCoord x + E.c * T + ξ_hi) - (axialCoord x + E.c * T + ξ_mid) =
          D / 2 := by dsimp [ξ_mid, D]; ring
      rw [hdiff_eq] at hmv
      dsimp only [W₂]
      rw [sub_self, mul_zero, Real.exp_zero, one_mul]
      linarith [hx.2]
    have hgain_in := hheat T a (m_ball * (D / 2)) W₂ E₂ (by positivity) hE₂_meas
      (fun _ hx ↦ hx.1) hvol2 hW₂_cont hW₂_nn hW₂_reg hW₂_bc hW₂_init
    exact chen_squeeze_upper_finish E hlo_z hD_pos rfl hD_le_D₀ rfl hτ_gt1 hτ_lt2 hκ_pos
      hm_ball_pos rfl hσ₀_pos hσ₀_le_eighth rfl hδ_pos hMφ_δ hq₀_pos rfl hq₀_le_η₀ hshift_eq
      hε_gain hε_q₀ rfl hclr_base hdrift_base htr
      (fun x hx ↦ (hT_ε (T + τ) (by linarith) x hx).2) hgain_in

/-- Backward-compatibility alias for
`exists_convergesToShiftedWaveAtTop_of_isAsymptoticallyTrapped`. -/
theorem bhm_cylindricalAsymptoticWave_convergence_proof
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ z_low z_high : ℝ} {q_low q_high : ℝ → ℝ}
    (hu : IsEntireCylSol Ω k f u)
    (hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Icc 0 1)
    (htrap : IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_low q_high u) :
    ∃ β : ℝ, β ∈ Set.Icc z_low z_high ∧ ConvergesToShiftedWaveAtTop Ω φ c β u :=
  exists_convergesToShiftedWaveAtTop_of_isAsymptoticallyTrapped hn hΩ hf hφ hk hu hb_u htrap

end ChenSqueezing

end TauCeti.PDE

end
