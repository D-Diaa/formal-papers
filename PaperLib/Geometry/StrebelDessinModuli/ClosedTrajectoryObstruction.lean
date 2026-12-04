module

public import PaperLib.Geometry.StrebelDessinModuli.RingDomainUnique

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-!
# Absence of Closed Regular Critical Trajectories

Proves `StrebelWitness.no_closed_regular_trajectory`: for a Strebel differential
`q.IsStrebelOn P L` on a connected Hausdorff Riemann surface `X` with at least `3` poles
(`3 ≤ P.card`), the critical set `W.criticalSet` cannot contain any periodic unit-speed regular
critical trajectory.

## Main declarations

* `TauCeti.RiemannSurface.StrebelWitness.no_closed_regular_trajectory`
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

section NoClosedRegularTrajectory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- **Absence of closed regular critical trajectories**: on a connected Hausdorff Riemann surface
`X`, if `q.IsStrebelOn P L` with `3 ≤ P.card`, then `W.criticalSet` contains no periodic unit-speed
regular critical trajectory. -/
theorem StrebelWitness.no_closed_regular_trajectory [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (hP : 3 ≤ P.card) (W : StrebelWitness q P L)
    {γ : ℝ → X} {T : ℝ} (hT : 0 < T) (hper : ∀ t : ℝ, γ (t + T) = γ t)
    (hcrit : ∀ t : ℝ, γ t ∈ W.criticalSet)
    (hflat : ∀ t : ℝ, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ γ t ∈ e.source ∧ e (γ t) = 0 ∧
      e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w = 1) ∧
      (∀ s : ℝ, |s| < r → γ (t + s) = e.symm (s : ℂ))) :
    False := by
  choose r_of e_of hr_pos he_max hγ_src he0 he_tgt he_poles hcoeff hγ_eq using hflat
  have hloc : ∀ t : ℝ, ∃ (p_hi : P) (C_hi : ℂ) (p_lo : P) (C_lo : ℂ),
      ‖C_hi‖ = 1 ∧ ‖C_lo‖ = 1 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) (r_of t), 0 < ζ.im →
        (e_of t).symm ζ ∈ W.U p_hi ∧
        W.ψ p_hi ((e_of t).symm ζ) =
          C_hi * Complex.exp (Complex.I * ((2 * Real.pi / L p_hi.1 : ℝ) : ℂ) * ζ)) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) (r_of t), ζ.im < 0 →
        (e_of t).symm ζ ∈ W.U p_lo ∧
        W.ψ p_lo ((e_of t).symm ζ) =
          C_lo * Complex.exp (-Complex.I * ((2 * Real.pi / L p_lo.1 : ℝ) : ℂ) * ζ)) := by
    intro t
    obtain ⟨⟨p_hi, C_hi, hChi, hhi⟩, ⟨p_lo, C_lo, hClo, hlo⟩, _⟩ :=
      localStructure_regularCritical hq W (hcrit t) (hr_pos t) (he_max t) (hγ_src t) (he0 t)
        (he_tgt t) (he_poles t) (hcoeff t)
    exact ⟨p_hi, C_hi, p_lo, C_lo, hChi, hClo, hhi, hlo⟩
  choose p_hi C_hi p_lo C_lo hChi_norm hClo_norm hhi_eq hlo_eq using hloc
  -- Overlap lemma: if `|s| < r_of t`, then `(e_of (t + s)).symm ζ = (e_of t).symm (s + ζ)` near 0.
  have hoverlap : ∀ (t s : ℝ), |s| < r_of t →
      ∃ δ > 0, δ ≤ r_of (t + s) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ, (s : ℂ) + ζ ∈ Metric.ball (0 : ℂ) (r_of t)) ∧
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, (e_of (t + s)).symm ζ = (e_of t).symm ((s : ℂ) + ζ) := by
    intro t s hs
    let δ : ℝ := min (r_of (t + s)) (r_of t - |s|)
    have hδ_pos : 0 < δ := lt_min (hr_pos (t + s)) (sub_pos.mpr hs)
    have hδ_sub : ∀ ζ ∈ Metric.ball (0 : ℂ) δ, (s : ℂ) + ζ ∈ Metric.ball (0 : ℂ) (r_of t) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      calc ‖(s : ℂ) + ζ‖ ≤ ‖(s : ℂ)‖ + ‖ζ‖ := norm_add_le _ _
        _ = |s| + ‖ζ‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < |s| + (r_of t - |s|) := by linarith [min_le_right (r_of (t + s)) (r_of t - |s|)]
        _ = r_of t := by ring
    have hpre_open : IsOpen (Metric.ball (0 : ℂ) δ ∩ (e_of (t + s)).symm ⁻¹' (e_of t).source) :=
      ((e_of (t + s)).continuousOn_symm.mono
        (by rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _))).isOpen_inter_preimage
        Metric.isOpen_ball (e_of t).open_source
    have h0_pre : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ ∩ (e_of (t + s)).symm ⁻¹' (e_of t).source := by
      refine ⟨Metric.mem_ball_self hδ_pos, ?_⟩
      rw [mem_preimage]
      have h0eq : (e_of (t + s)).symm 0 = (e_of t).symm (s : ℂ) := by
        have h1 := hγ_eq (t + s) 0 (by simpa using hr_pos (t + s))
        have h2 := hγ_eq t s hs
        rw [add_zero, Complex.ofReal_zero] at h1; exact h1.symm.trans h2
      rw [h0eq]
      exact (e_of t).map_target (by
        rw [he_tgt, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
    let g : ℂ → ℂ := fun ζ ↦ e_of t ((e_of (t + s)).symm ζ) - ((s : ℂ) + ζ)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) δ₁) := fun ζ hζ ↦ by
      have hζ' := hδ₁_sub hζ
      have hζ_tgt : ζ ∈ (e_of (t + s)).target := by
        rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _) hζ'.1
      have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_of (t + s)).symm ζ :=
        mdifferentiableAt_symm_of_mem_maximalAtlas (he_max (t + s)) hζ_tgt
      have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_of t) ((e_of (t + s)).symm ζ) :=
        mdifferentiableAt_of_mem_maximalAtlas (he_max t) hζ'.2
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (s : ℂ) + w) ζ :=
        (differentiableAt_const _).add differentiableAt_id
      exact ((hmd2.comp ζ hmd1).differentiableAt.sub hlin).differentiableWithinAt
    have hg_ana : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) δ₁) :=
      hg_diff.analyticOnNhd Metric.isOpen_ball
    have hg_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h0V, hVU⟩ := hU
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
      let u : ℝ := min η δ₁ / 2
      have hu_pos : 0 < u := by positivity
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hu_norm : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      have hu_δ₁ : (u : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ := by
        rw [mem_ball_zero_iff, hu_norm]; dsimp only [u]; linarith [min_le_right η δ₁]
      have hu_V : (u : ℂ) ∈ V := hη_sub (by
        rw [mem_ball_zero_iff, hu_norm]; dsimp only [u]; linarith [min_le_left η δ₁])
      refine ⟨(u : ℂ), hVU ⟨hu_V, hu_ne⟩, ?_⟩
      have hu_rts : |u| < r_of (t + s) := by
        rw [abs_of_pos hu_pos]
        have hu_δ : u < δ := by
          have h := mem_ball_zero_iff.mp (hδ₁_sub hu_δ₁).1; rwa [hu_norm] at h
        exact lt_of_lt_of_le hu_δ (min_le_left _ _)
      have hsu_rt : |s + u| < r_of t := by
        have h1 := mem_ball_zero_iff.mp (hδ_sub (u : ℂ) (hδ₁_sub hu_δ₁).1)
        simpa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] using h1
      have h1 := hγ_eq (t + s) u hu_rts
      have h2 := hγ_eq t (s + u) hsu_rt
      rw [add_assoc] at h1
      have hsym_eq : (e_of (t + s)).symm (u : ℂ) = (e_of t).symm ((s : ℂ) + (u : ℂ)) := by
        rw [← h1, h2, Complex.ofReal_add]
      dsimp only [g]
      rw [hsym_eq, (e_of t).right_inv (by rw [he_tgt]; exact hδ_sub (u : ℂ) (hδ₁_sub hu_δ₁).1),
        sub_self]
    have hg_zero : Set.EqOn g 0 (Metric.ball (0 : ℂ) δ₁) :=
      hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 δ₁).isPreconnected
        (Metric.mem_ball_self hδ₁_pos) hg_freq
    have hev_eq : (e_of (t + s)).symm =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ (e_of t).symm ((s : ℂ) + ζ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos)] with ζ hζ
      have h0 : e_of t ((e_of (t + s)).symm ζ) = (s : ℂ) + ζ := sub_eq_zero.mp (hg_zero hζ)
      have h1 := congrArg (e_of t).symm h0
      rwa [(e_of t).left_inv (hδ₁_sub hζ).2] at h1
    have hmd_L : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e_of (t + s)).symm (Metric.ball (0 : ℂ) δ) := by
      intro ζ hζ
      have hζt : ζ ∈ (e_of (t + s)).target := by
        rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _) hζ
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas (he_max (t + s))
        hζt).mdifferentiableWithinAt
    have hmd_R : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun ζ ↦ (e_of t).symm ((s : ℂ) + ζ))
        (Metric.ball (0 : ℂ) δ) := fun ζ hζ ↦ by
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_of t).symm ((s : ℂ) + ζ) :=
        mdifferentiableAt_symm_of_mem_maximalAtlas (he_max t) (by rw [he_tgt]; exact hδ_sub ζ hζ)
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (s : ℂ) + w) ζ :=
        ((differentiableAt_const _).add differentiableAt_id).mdifferentiableAt
      exact (h1.comp ζ h2).mdifferentiableWithinAt
    refine ⟨δ, hδ_pos, min_le_left _ _, hδ_sub,
      eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball
        (convex_ball 0 δ).isPreconnected hmd_L hmd_R (Metric.mem_ball_self hδ_pos) hev_eq⟩
  -- Deduce `p_hi`, `p_lo` are constant and `C_hi`, `C_lo` rotate linearly in `t`.
  have hstep : ∀ t s : ℝ, |s| < r_of t →
      p_hi (t + s) = p_hi t ∧ p_lo (t + s) = p_lo t ∧
      C_hi (t + s) = C_hi t *
        Complex.exp (Complex.I * ((2 * Real.pi / L (p_hi t).1 : ℝ) : ℂ) * (s : ℂ)) ∧
      C_lo (t + s) = C_lo t *
        Complex.exp (-Complex.I * ((2 * Real.pi / L (p_lo t).1 : ℝ) : ℂ) * (s : ℂ)) := by
    intro t s hs
    obtain ⟨δ, hδ_pos, hδ_le, hδ_sub, hδ_eq⟩ := hoverlap t s hs
    let ζ_hi : ℂ := Complex.I * ((δ / 2 : ℝ) : ℂ)
    let ζ_lo : ℂ := -Complex.I * ((δ / 2 : ℝ) : ℂ)
    have hζhi_b : ζ_hi ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have hζlo_b : ζ_lo ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have h1_hi := hhi_eq (t + s) ζ_hi (Metric.ball_subset_ball hδ_le hζhi_b)
      (by simp [ζ_hi]; linarith)
    have h2_hi := hhi_eq t ((s : ℂ) + ζ_hi) (hδ_sub ζ_hi hζhi_b) (by simp [ζ_hi]; linarith)
    have h1_lo := hlo_eq (t + s) ζ_lo (Metric.ball_subset_ball hδ_le hζlo_b)
      (by simp [ζ_lo]; linarith)
    have h2_lo := hlo_eq t ((s : ℂ) + ζ_lo) (hδ_sub ζ_lo hζlo_b) (by simp [ζ_lo]; linarith)
    rw [hδ_eq ζ_hi hζhi_b] at h1_hi
    rw [hδ_eq ζ_lo hζlo_b] at h1_lo
    have hp_hi_eq : p_hi (t + s) = p_hi t := by
      by_contra hne
      exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1_hi.1 h2_hi.1
    have hp_lo_eq : p_lo (t + s) = p_lo t := by
      by_contra hne
      exact Set.disjoint_left.mp (W.pairwise_disjoint hne) h1_lo.1 h2_lo.1
    refine ⟨hp_hi_eq, hp_lo_eq, ?_, ?_⟩
    · have hψ : C_hi (t + s) *
          Complex.exp (Complex.I * ((2 * Real.pi / L (p_hi t).1 : ℝ) : ℂ) * ζ_hi) =
          C_hi t * Complex.exp (Complex.I * ((2 * Real.pi / L (p_hi t).1 : ℝ) : ℂ) *
            ((s : ℂ) + ζ_hi)) := by
        rw [hp_hi_eq] at h1_hi
        exact h1_hi.2.symm.trans h2_hi.2
      rw [mul_add, Complex.exp_add, ← mul_assoc (C_hi t)] at hψ
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hψ
    · have hψ : C_lo (t + s) *
          Complex.exp (-Complex.I * ((2 * Real.pi / L (p_lo t).1 : ℝ) : ℂ) * ζ_lo) =
          C_lo t * Complex.exp (-Complex.I * ((2 * Real.pi / L (p_lo t).1 : ℝ) : ℂ) *
            ((s : ℂ) + ζ_lo)) := by
        rw [hp_lo_eq] at h1_lo
        exact h1_lo.2.symm.trans h2_lo.2
      rw [mul_add, Complex.exp_add, ← mul_assoc (C_lo t)] at hψ
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hψ
  let pHi : P := p_hi 0
  let pLo : P := p_lo 0
  let αHi : ℝ := 2 * Real.pi / L pHi.1
  let αLo : ℝ := 2 * Real.pi / L pLo.1
  have hαHi_pos : 0 < αHi := div_pos (by positivity) (hq.isStrebelRingPole pHi.2).1
  have hαLo_pos : 0 < αLo := div_pos (by positivity) (hq.isStrebelRingPole pLo.2).1
  have hglobal : ∀ t : ℝ, p_hi t = pHi ∧ p_lo t = pLo ∧
      C_hi t = C_hi 0 * Complex.exp (Complex.I * (αHi : ℂ) * (t : ℂ)) ∧
      C_lo t = C_lo 0 * Complex.exp (-Complex.I * (αLo : ℂ) * (t : ℂ)) := by
    let A : Set ℝ := {t : ℝ | p_hi t = pHi ∧ p_lo t = pLo ∧
      C_hi t = C_hi 0 * Complex.exp (Complex.I * (αHi : ℂ) * (t : ℂ)) ∧
      C_lo t = C_lo 0 * Complex.exp (-Complex.I * (αLo : ℂ) * (t : ℂ))}
    have h0A : (0 : ℝ) ∈ A := by simp [A, pHi, pLo]
    have hsub : (Set.univ : Set ℝ) ⊆ A :=
      subset_of_isPreconnected_clopen (S := Set.univ) (A := A) isPreconnected_univ
        (subset_univ _) h0A
        (fun t ht ↦ by
          refine ⟨Metric.ball t (r_of t), Metric.isOpen_ball, Metric.mem_ball_self (hr_pos t),
            fun t' ⟨_, ht'⟩ ↦ ?_⟩
          have hs : |t' - t| < r_of t := by simpa [Metric.mem_ball, Real.dist_eq] using ht'
          have hst := hstep t (t' - t) hs
          rw [add_sub_cancel] at hst
          refine ⟨hst.1.trans ht.1, hst.2.1.trans ht.2.1, ?_, ?_⟩
          · rw [hst.2.2.1, ht.1, ht.2.2.1, mul_assoc, ← Complex.exp_add]
            congr 2; dsimp only [αHi]; push_cast; ring
          · rw [hst.2.2.2, ht.2.1, ht.2.2.2, mul_assoc, ← Complex.exp_add]
            congr 2; dsimp only [αLo]; push_cast; ring)
        (fun t _ htcl ↦ by
          obtain ⟨t₁, ht₁A, hdist⟩ := Metric.mem_closure_iff.mp htcl (r_of t) (hr_pos t)
          have hs : |t₁ - t| < r_of t := by rwa [Real.dist_eq, abs_sub_comm] at hdist
          have hst := hstep t (t₁ - t) hs
          rw [add_sub_cancel] at hst
          have hp1 : p_hi t = pHi := hst.1.symm.trans ht₁A.1
          have hp2 : p_lo t = pLo := hst.2.1.symm.trans ht₁A.2.1
          refine ⟨hp1, hp2, ?_, ?_⟩
          · have h1 := hst.2.2.1
            rw [ht₁A.2.2.1, hp1] at h1
            let e1 : ℂ := Complex.exp (-(Complex.I * (αHi : ℂ) * ((t₁ - t : ℝ) : ℂ)))
            have h2 := congrArg (fun z ↦ z * e1) h1
            dsimp only [e1, αHi] at h2 ⊢
            rw [mul_assoc (C_hi 0), ← Complex.exp_add, mul_assoc (C_hi t), ← Complex.exp_add,
              add_neg_cancel, Complex.exp_zero, mul_one] at h2
            rw [← h2]; congr 2; push_cast; ring
          · have h1 := hst.2.2.2
            rw [ht₁A.2.2.2, hp2] at h1
            let e2 : ℂ := Complex.exp (-(-Complex.I * (αLo : ℂ) * ((t₁ - t : ℝ) : ℂ)))
            have h2 := congrArg (fun z ↦ z * e2) h1
            dsimp only [e2, αLo] at h2 ⊢
            rw [mul_assoc (C_lo 0), ← Complex.exp_add, mul_assoc (C_lo t), ← Complex.exp_add,
              add_neg_cancel, Complex.exp_zero, mul_one] at h2
            rw [← h2]; congr 2; push_cast; ring)
    exact fun t ↦ hsub (mem_univ t)
  -- Periodicity `γ (T + u) = γ u` forces `C_hi T = C_hi 0` and `C_lo T = C_lo 0`, hence
  -- `2 π ≤ αHi * T` and `2 π ≤ αLo * T`.
  have hT_eq_charts : ∃ δ > 0, δ ≤ r_of T ∧ δ ≤ r_of 0 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) δ, (e_of T).symm ζ = (e_of 0).symm ζ := by
    let δ : ℝ := min (r_of T) (r_of 0)
    have hδ_pos : 0 < δ := lt_min (hr_pos T) (hr_pos 0)
    have hpre_open : IsOpen (Metric.ball (0 : ℂ) δ ∩ (e_of T).symm ⁻¹' (e_of 0).source) :=
      ((e_of T).continuousOn_symm.mono
        (by rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _))).isOpen_inter_preimage
        Metric.isOpen_ball (e_of 0).open_source
    have h0_pre : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ ∩ (e_of T).symm ⁻¹' (e_of 0).source := by
      refine ⟨Metric.mem_ball_self hδ_pos, ?_⟩
      rw [mem_preimage]
      have h1 : (e_of T).symm 0 = γ T := by
        simpa [add_zero] using (hγ_eq T 0 (by simpa using hr_pos T)).symm
      rw [h1, show T = 0 + T by ring, hper 0]
      exact hγ_src 0
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
    let g : ℂ → ℂ := fun ζ ↦ e_of 0 ((e_of T).symm ζ) - ζ
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) δ₁) := fun ζ hζ ↦ by
      have hζ' := hδ₁_sub hζ
      have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_of T).symm ζ :=
        mdifferentiableAt_symm_of_mem_maximalAtlas (he_max T)
          (by rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _) hζ'.1)
      have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e_of 0) ((e_of T).symm ζ) :=
        mdifferentiableAt_of_mem_maximalAtlas (he_max 0) hζ'.2
      exact ((hmd2.comp ζ hmd1).differentiableAt.sub differentiableAt_id).differentiableWithinAt
    have hg_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h0V, hVU⟩ := hU
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
      let u : ℝ := min η δ₁ / 2
      have hu_pos : 0 < u := by positivity
      have hu_norm : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      have hu_δ₁ : (u : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ := by
        rw [mem_ball_zero_iff, hu_norm]; dsimp only [u]; linarith [min_le_right η δ₁]
      have hu_V : (u : ℂ) ∈ V := hη_sub (by
        rw [mem_ball_zero_iff, hu_norm]; dsimp only [u]; linarith [min_le_left η δ₁])
      refine ⟨(u : ℂ), hVU ⟨hu_V, Complex.ofReal_ne_zero.mpr hu_pos.ne'⟩, ?_⟩
      have hu_δ : u < δ := by
        have h := mem_ball_zero_iff.mp (hδ₁_sub hu_δ₁).1; rwa [hu_norm] at h
      have h1 := hγ_eq T u (by rw [abs_of_pos hu_pos]; exact lt_of_lt_of_le hu_δ (min_le_left _ _))
      have h2 := hγ_eq 0 u (by rw [abs_of_pos hu_pos]; exact lt_of_lt_of_le hu_δ (min_le_right _ _))
      rw [zero_add] at h2
      have hper' : γ (T + u) = γ u := by rw [add_comm, hper u]
      have hsym_eq : (e_of T).symm (u : ℂ) = (e_of 0).symm (u : ℂ) := by rw [← h1, hper', h2]
      dsimp only [g]
      rw [hsym_eq, (e_of 0).right_inv (by
        rw [he_tgt]; exact Metric.ball_subset_ball (min_le_right _ _) (hδ₁_sub hu_δ₁).1), sub_self]
    have hg_zero : Set.EqOn g 0 (Metric.ball (0 : ℂ) δ₁) :=
      (hg_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball 0 δ₁).isPreconnected (Metric.mem_ball_self hδ₁_pos) hg_freq
    have hev : (e_of T).symm =ᶠ[𝓝 (0 : ℂ)] (e_of 0).symm := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos)] with ζ hζ
      have h1 := congrArg (e_of 0).symm (sub_eq_zero.mp (hg_zero hζ))
      rwa [(e_of 0).left_inv (hδ₁_sub hζ).2] at h1
    have hmd_T : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e_of T).symm (Metric.ball (0 : ℂ) δ) := by
      intro ζ hζ
      have hζt : ζ ∈ (e_of T).target := by
        rw [he_tgt]; exact Metric.ball_subset_ball (min_le_left _ _) hζ
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas (he_max T) hζt).mdifferentiableWithinAt
    have hmd_0 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e_of 0).symm (Metric.ball (0 : ℂ) δ) := by
      intro ζ hζ
      have hζt : ζ ∈ (e_of 0).target := by
        rw [he_tgt]; exact Metric.ball_subset_ball (min_le_right _ _) hζ
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas (he_max 0) hζt).mdifferentiableWithinAt
    refine ⟨δ, hδ_pos, min_le_left _ _, min_le_right _ _,
      eqOn_of_mdifferentiableOn_of_eventuallyEq Metric.isOpen_ball (convex_ball 0 δ).isPreconnected
        hmd_T hmd_0 (Metric.mem_ball_self hδ_pos) hev⟩
  have hαT_hi : 2 * Real.pi ≤ αHi * T := by
    obtain ⟨δ, hδ_pos, hδT, hδ0, hδeq⟩ := hT_eq_charts
    let ζ : ℂ := Complex.I * ((δ / 2 : ℝ) : ℂ)
    have hζb : ζ ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have h1 := (hhi_eq T ζ (Metric.ball_subset_ball hδT hζb) (by simp [ζ]; linarith)).2
    have h2 := (hhi_eq 0 ζ (Metric.ball_subset_ball hδ0 hζb) (by simp [ζ]; linarith)).2
    rw [(hglobal T).1, hδeq ζ hζb] at h1
    have hCeq : C_hi T = C_hi 0 := mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.symm.trans h2)
    rw [(hglobal T).2.2.1] at hCeq
    have hC0_ne : C_hi 0 ≠ 0 := by
      intro h; have h0 := hChi_norm 0; rw [h, norm_zero] at h0; norm_num at h0
    have hexp1 : Complex.exp (Complex.I * ((αHi * T : ℝ) : ℂ)) = 1 := by
      have h := mul_left_cancel₀ hC0_ne (hCeq.trans (mul_one _).symm)
      simpa [mul_assoc, Complex.ofReal_mul] using h
    exact two_pi_le_of_exp_I_mul_eq_one (mul_pos hαHi_pos hT) hexp1
  have hαT_lo : 2 * Real.pi ≤ αLo * T := by
    obtain ⟨δ, hδ_pos, hδT, hδ0, hδeq⟩ := hT_eq_charts
    let ζ : ℂ := -Complex.I * ((δ / 2 : ℝ) : ℂ)
    have hζb : ζ ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; linarith
    have h1 := (hlo_eq T ζ (Metric.ball_subset_ball hδT hζb) (by simp [ζ]; linarith)).2
    have h2 := (hlo_eq 0 ζ (Metric.ball_subset_ball hδ0 hζb) (by simp [ζ]; linarith)).2
    rw [(hglobal T).2.1, hδeq ζ hζb] at h1
    have hCeq : C_lo T = C_lo 0 := mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.symm.trans h2)
    rw [(hglobal T).2.2.2] at hCeq
    have hC0_ne : C_lo 0 ≠ 0 := by
      intro h; have h0 := hClo_norm 0; rw [h, norm_zero] at h0; norm_num at h0
    have hexp1 : Complex.exp (Complex.I * ((αLo * T : ℝ) : ℂ)) = 1 := by
      have h := mul_left_cancel₀ hC0_ne (hCeq.trans (mul_one _).symm)
      have hneg : Complex.exp (-(Complex.I * ((αLo * T : ℝ) : ℂ))) = 1 := by
        simpa [neg_mul, mul_assoc, Complex.ofReal_mul] using h
      rwa [Complex.exp_neg, inv_eq_one] at hneg
    exact two_pi_le_of_exp_I_mul_eq_one (mul_pos hαLo_pos hT) hexp1
  -- Finite cover of `[0, T]` by `ball t (r_of t / 2)`.
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ℝ ↦ Metric.ball t (r_of t / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hr_pos t))⟩)
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, hT.le⟩
    have h0cov := hs_cov h0
    simp [hemp] at h0cov
  let rmin : ℝ := s.inf' hs_ne r_of
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hr_pos t
  let ε : ℝ := rmin / 4
  have hε_pos : 0 < ε := by positivity
  -- Define `Ω := W.U pHi ∪ (γ '' Set.univ) ∪ W.U pLo` and show it is open and compact
  -- (hence closed).
  let Ω : Set X := W.U pHi ∪ (γ '' Set.univ) ∪ W.U pLo
  have hchart_sub_Ω : ∀ t : ℝ, (e_of t).symm '' Metric.ball (0 : ℂ) (r_of t) ⊆ Ω := by
    rintro t _ ⟨ζ, hζ, rfl⟩
    rcases lt_trichotomy 0 ζ.im with hpos | hzero | hneg
    · exact Or.inl (Or.inl ((hglobal t).1 ▸ (hhi_eq t ζ hζ hpos).1))
    · have hζreal : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [← hzero])
      have hre_lt : |ζ.re| < r_of t := by
        have h1 := mem_ball_zero_iff.mp hζ
        rwa [hζreal, Complex.norm_real, Real.norm_eq_abs] at h1
      rw [hζreal, ← hγ_eq t ζ.re hre_lt]
      exact Or.inl (Or.inr ⟨t + ζ.re, mem_univ _, rfl⟩)
    · exact Or.inr ((hglobal t).2.1 ▸ (hlo_eq t ζ hζ hneg).1)
  have hper_z : ∀ k : ℤ, ∀ v : ℝ, γ (v + (k : ℝ) * T) = γ v := by
    intro k
    refine Int.induction_on k (by simp) (fun m hm v ↦ ?_) (fun m hm v ↦ ?_)
    · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper, hm]
    · rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul,
        show v + (↑(-↑m : ℤ) * T - T) = (v - T) + ↑(-↑m : ℤ) * T by ring, hm]
      have h := (hper (v - T)).symm; rwa [sub_add_cancel] at h
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = W.U pHi ∪
        (⋃ t ∈ s, (e_of t).symm '' Metric.ball (0 : ℂ) (r_of t)) ∪ W.U pLo := by
      ext x
      constructor
      · rintro ((hx | ⟨u, -, rfl⟩) | hx)
        · exact Or.inl (Or.inl hx)
        · let n : ℤ := Int.floor (u / T)
          let u₀ : ℝ := u - (n : ℝ) * T
          have hu₀_Icc : u₀ ∈ Icc 0 T := by
            have h1 := Int.floor_le (u / T)
            have h2 := Int.lt_floor_add_one (u / T)
            refine ⟨?_, ?_⟩
            · dsimp only [u₀]; nlinarith [(le_div_iff₀ hT).mp h1]
            · dsimp only [u₀]; nlinarith [(div_lt_iff₀ hT).mp h2]
          have hγu : γ u = γ u₀ := by
            have h := hper_z n u₀
            rwa [show u₀ + (n : ℝ) * T = u by dsimp only [u₀]; ring] at h
          have hcov := hs_cov hu₀_Icc
          simp only [mem_iUnion] at hcov
          obtain ⟨t, hts, htball⟩ := hcov
          have hdist : |u₀ - t| < r_of t := by
            rw [Metric.mem_ball, Real.dist_eq] at htball; linarith [hr_pos t]
          refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t, hts, ((u₀ - t : ℝ) : ℂ), ?_, ?_⟩))
          · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hdist
          · rw [← hγ_eq t (u₀ - t) hdist, add_sub_cancel, ← hγu]
        · exact Or.inr hx
      · rintro ((hx | hx) | hx)
        · exact Or.inl (Or.inl hx)
        · simp only [mem_iUnion] at hx
          obtain ⟨t, _, ht⟩ := hx
          exact hchart_sub_Ω t ht
        · exact Or.inr hx
    rw [hΩ_eq]
    have hmid_open : IsOpen (⋃ t ∈ s, (e_of t).symm '' Metric.ball (0 : ℂ) (r_of t)) := by
      refine isOpen_biUnion fun t _ ↦ ?_
      have heq : (e_of t).symm '' Metric.ball (0 : ℂ) (r_of t) = (e_of t).source := by
        rw [← he_tgt t]
        ext y
        exact ⟨by rintro ⟨w, hw, rfl⟩; exact (e_of t).map_target hw,
          fun hy ↦ ⟨e_of t y, (e_of t).map_source hy, (e_of t).left_inv hy⟩⟩
      rw [heq]; exact (e_of t).open_source
    exact ((W.isOpen_U pHi).union hmid_open).union (W.isOpen_U pLo)
  have hΩ_closed : IsClosed Ω := by
    let ρHi : ℝ := Real.exp (-(αHi * ε))
    let ρLo : ℝ := Real.exp (-(αLo * ε))
    have hρHi_lt : ρHi < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hαHi_pos hε_pos])
    have hρLo_lt : ρLo < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hαLo_pos hε_pos])
    let K_strip : Set X := ⋃ t ∈ s, (e_of t).symm '' Metric.closedBall (0 : ℂ) (3 * r_of t / 4)
    have hΩ_eq : Ω = (W.φ pHi '' Metric.closedBall (0 : ℂ) ρHi) ∪ K_strip ∪
        (W.φ pLo '' Metric.closedBall (0 : ℂ) ρLo) := by
      ext x
      constructor
      · rintro ((hx | ⟨u, -, rfl⟩) | hx)
        · let w : ℂ := W.ψ pHi x
          have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := W.mapsTo_ψ pHi hx
          by_cases hle : ‖w‖ ≤ ρHi
          · exact Or.inl (Or.inl ⟨w, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle),
              W.rightInvOn pHi hx⟩)
          · push Not at hle
            have hw_pos : 0 < ‖w‖ := lt_trans (Real.exp_pos _) hle
            have hw_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
            let y : ℝ := -Real.log ‖w‖ / αHi
            have hy_pos : 0 < y := div_pos (neg_pos.mpr (Real.log_neg hw_pos hw_lt1)) hαHi_pos
            have hy_lt : y < ε := by
              dsimp only [y]
              rw [div_lt_iff₀ hαHi_pos]
              have h1 := Real.log_lt_log (Real.exp_pos _) hle
              rw [Real.log_exp] at h1
              linarith
            have hunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
            obtain ⟨t₀, ht₀Icc, ht₀eq⟩ := exists_mem_Icc_exp_eq (C := C_hi 0) (w := w / (‖w‖ : ℂ))
              (α := αHi) (T := T) (ε := 1) (hChi_norm 0) hunit hαHi_pos hαT_hi (Or.inl rfl)
            have hcov := hs_cov ht₀Icc
            simp only [mem_iUnion] at hcov
            obtain ⟨t, hts, htball⟩ := hcov
            let ζ : ℂ := ((t₀ - t : ℝ) : ℂ) + Complex.I * (y : ℂ)
            have hrt_ge : rmin ≤ r_of t := Finset.inf'_le r_of hts
            have hζ_norm : ‖ζ‖ ≤ 3 * r_of t / 4 := by
              have h1 : |t₀ - t| < r_of t / 2 := by
                simpa [Metric.mem_ball, Real.dist_eq] using htball
              calc ‖ζ‖ ≤ ‖((t₀ - t : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
                _ = |t₀ - t| + y := by
                      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                        Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
                _ ≤ 3 * r_of t / 4 := by dsimp only [ε] at hy_lt; linarith
            have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) (3 * r_of t / 4) :=
              Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hζ_norm)
            have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) (r_of t) :=
              Metric.closedBall_subset_ball (by linarith [hr_pos t]) hζ_cb
            have hval := hhi_eq t ζ hζ_ball (by simp [ζ, hy_pos])
            rw [(hglobal t).1, (hglobal t).2.2.1] at hval
            have hψ_w : W.ψ pHi ((e_of t).symm ζ) = w := by
              rw [hval.2, mul_assoc, ← Complex.exp_add]
              have harg : Complex.I * (αHi : ℂ) * (t : ℂ) +
                  Complex.I * ((2 * Real.pi / L pHi.1 : ℝ) : ℂ) * ζ =
                  Complex.I * (αHi : ℂ) * (t₀ : ℂ) + (Real.log ‖w‖ : ℂ) := by
                change Complex.I * (αHi : ℂ) * (t : ℂ) + Complex.I * (αHi : ℂ) * ζ = _
                have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
                have hαy : (αHi : ℂ) * (y : ℂ) = -(Real.log ‖w‖ : ℂ) := by
                  dsimp only [y]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hαHi_pos.ne']
                dsimp only [ζ]
                push_cast
                linear_combination (αHi : ℂ) * (y : ℂ) * hI2 - hαy
              rw [harg, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_exp, Real.exp_log hw_pos]
              have ht₀eq' : C_hi 0 * Complex.exp (Complex.I * (αHi : ℂ) * (t₀ : ℂ)) =
                  w / (‖w‖ : ℂ) := by
                simpa using ht₀eq
              rw [ht₀eq', div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
            have hx_eq : (e_of t).symm ζ = x := by
              have h1 := congrArg (W.φ pHi) hψ_w
              dsimp only [w] at h1; rwa [W.rightInvOn pHi hval.1, W.rightInvOn pHi hx] at h1
            exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t, hts, ζ, hζ_cb, hx_eq⟩))
        · let n : ℤ := Int.floor (u / T)
          let u₀ : ℝ := u - (n : ℝ) * T
          have hu₀_Icc : u₀ ∈ Icc 0 T := by
            have h1 := Int.floor_le (u / T)
            have h2 := Int.lt_floor_add_one (u / T)
            exact ⟨by dsimp only [u₀]; nlinarith [(le_div_iff₀ hT).mp h1],
              by dsimp only [u₀]; nlinarith [(div_lt_iff₀ hT).mp h2]⟩
          have hγu : γ u = γ u₀ := by
            have h := hper_z n u₀
            rwa [show u₀ + (n : ℝ) * T = u by dsimp only [u₀]; ring] at h
          have hcov := hs_cov hu₀_Icc
          simp only [mem_iUnion] at hcov
          obtain ⟨t, hts, htball⟩ := hcov
          have hdist : |u₀ - t| < r_of t / 2 := by
            simpa [Metric.mem_ball, Real.dist_eq] using htball
          refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t, hts, ((u₀ - t : ℝ) : ℂ), ?_, ?_⟩))
          · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
            linarith [hr_pos t]
          · rw [← hγ_eq t (u₀ - t) (by linarith [hr_pos t]), add_sub_cancel, ← hγu]
        · let w : ℂ := W.ψ pLo x
          have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := W.mapsTo_ψ pLo hx
          by_cases hle : ‖w‖ ≤ ρLo
          · exact Or.inr ⟨w, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle),
              W.rightInvOn pLo hx⟩
          · push Not at hle
            have hw_pos : 0 < ‖w‖ := lt_trans (Real.exp_pos _) hle
            have hw_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
            let y : ℝ := -Real.log ‖w‖ / αLo
            have hy_pos : 0 < y := div_pos (neg_pos.mpr (Real.log_neg hw_pos hw_lt1)) hαLo_pos
            have hy_lt : y < ε := by
              dsimp only [y]
              rw [div_lt_iff₀ hαLo_pos]
              have h1 := Real.log_lt_log (Real.exp_pos _) hle
              rw [Real.log_exp] at h1
              linarith
            have hunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
            obtain ⟨t₀, ht₀Icc, ht₀eq⟩ := exists_mem_Icc_exp_eq (C := C_lo 0) (w := w / (‖w‖ : ℂ))
              (α := αLo) (T := T) (ε := -1) (hClo_norm 0) hunit hαLo_pos hαT_lo (Or.inr rfl)
            have hcov := hs_cov ht₀Icc
            simp only [mem_iUnion] at hcov
            obtain ⟨t, hts, htball⟩ := hcov
            let ζ : ℂ := ((t₀ - t : ℝ) : ℂ) - Complex.I * (y : ℂ)
            have hrt_ge : rmin ≤ r_of t := Finset.inf'_le r_of hts
            have hζ_norm : ‖ζ‖ ≤ 3 * r_of t / 4 := by
              have h1 : |t₀ - t| < r_of t / 2 := by
                simpa [Metric.mem_ball, Real.dist_eq] using htball
              calc ‖ζ‖ ≤ ‖((t₀ - t : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_sub_le _ _
                _ = |t₀ - t| + y := by
                      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                        Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
                _ ≤ 3 * r_of t / 4 := by dsimp only [ε] at hy_lt; linarith
            have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) (3 * r_of t / 4) :=
              Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hζ_norm)
            have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) (r_of t) :=
              Metric.closedBall_subset_ball (by linarith [hr_pos t]) hζ_cb
            have hval := hlo_eq t ζ hζ_ball (by simp [ζ, hy_pos])
            rw [(hglobal t).2.1, (hglobal t).2.2.2] at hval
            have hψ_w : W.ψ pLo ((e_of t).symm ζ) = w := by
              rw [hval.2, mul_assoc, ← Complex.exp_add]
              have harg : -Complex.I * (αLo : ℂ) * (t : ℂ) +
                  -Complex.I * ((2 * Real.pi / L pLo.1 : ℝ) : ℂ) * ζ =
                  -Complex.I * (αLo : ℂ) * (t₀ : ℂ) + (Real.log ‖w‖ : ℂ) := by
                change -Complex.I * (αLo : ℂ) * (t : ℂ) + -Complex.I * (αLo : ℂ) * ζ = _
                have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
                have hαy : (αLo : ℂ) * (y : ℂ) = -(Real.log ‖w‖ : ℂ) := by
                  dsimp only [y]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hαLo_pos.ne']
                dsimp only [ζ]
                push_cast
                linear_combination (αLo : ℂ) * (y : ℂ) * hI2 - hαy
              rw [harg, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_exp, Real.exp_log hw_pos]
              have ht₀eq' : C_lo 0 * Complex.exp (-Complex.I * (αLo : ℂ) * (t₀ : ℂ)) =
                  w / (‖w‖ : ℂ) := by
                simpa [neg_mul] using ht₀eq
              rw [ht₀eq', div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
            have hx_eq : (e_of t).symm ζ = x := by
              have h1 := congrArg (W.φ pLo) hψ_w
              dsimp only [w] at h1; rwa [W.rightInvOn pLo hval.1, W.rightInvOn pLo hx] at h1
            exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t, hts, ζ, hζ_cb, hx_eq⟩))
      · rintro ((⟨w, hw, rfl⟩ | hx) | ⟨w, hw, rfl⟩)
        · exact Or.inl (Or.inl (W.mapsTo_φ pHi (Metric.closedBall_subset_ball hρHi_lt hw)))
        · simp only [K_strip, mem_iUnion] at hx
          obtain ⟨t, _, ζ, hζ, rfl⟩ := hx
          exact hchart_sub_Ω t ⟨ζ, Metric.closedBall_subset_ball (by linarith [hr_pos t]) hζ, rfl⟩
        · exact Or.inr (W.mapsTo_φ pLo (Metric.closedBall_subset_ball hρLo_lt hw))
    rw [hΩ_eq]
    have hKHi : IsCompact (W.φ pHi '' Metric.closedBall (0 : ℂ) ρHi) :=
      (isCompact_closedBall (0 : ℂ) ρHi).image_of_continuousOn
        ((W.continuousOn_φ pHi).mono (Metric.closedBall_subset_ball hρHi_lt))
    have hKLo : IsCompact (W.φ pLo '' Metric.closedBall (0 : ℂ) ρLo) :=
      (isCompact_closedBall (0 : ℂ) ρLo).image_of_continuousOn
        ((W.continuousOn_φ pLo).mono (Metric.closedBall_subset_ball hρLo_lt))
    have hK_strip : IsCompact K_strip :=
      s.isCompact_biUnion fun t _ ↦
        (isCompact_closedBall (0 : ℂ) (3 * r_of t / 4)).image_of_continuousOn
          ((e_of t).continuousOn_symm.mono
            (by rw [he_tgt t]; exact Metric.closedBall_subset_ball (by linarith [hr_pos t])))
    exact ((hKHi.union hK_strip).union hKLo).isClosed
  have hΩ_univ : Ω = Set.univ :=
    IsClopen.eq_univ ⟨hΩ_closed, hΩ_open⟩ ⟨pHi.1, Or.inl (Or.inl (W.mem_U pHi))⟩
  obtain ⟨p₃, hp₃P, hp₃_ne1, hp₃_ne2⟩ := exists_third_mem hP pHi.1 pLo.1
  have hp₃_Ω : p₃ ∈ Ω := hΩ_univ.symm ▸ mem_univ p₃
  rcases hp₃_Ω with ((h1 | ⟨t, -, ht⟩) | h3)
  · exact Set.disjoint_left.mp
      (W.pairwise_disjoint (fun h ↦ hp₃_ne1 (congrArg Subtype.val h))) (W.mem_U ⟨p₃, hp₃P⟩) h1
  · exact (W.mem_criticalSet_iff.mp (ht ▸ hcrit t) ⟨p₃, hp₃P⟩) (W.mem_U ⟨p₃, hp₃P⟩)
  · exact Set.disjoint_left.mp
      (W.pairwise_disjoint (fun h ↦ hp₃_ne2 (congrArg Subtype.val h))) (W.mem_U ⟨p₃, hp₃P⟩) h3

end NoClosedRegularTrajectory

end TauCeti.RiemannSurface
