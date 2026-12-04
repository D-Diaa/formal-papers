module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RadialPathDecay

/-!
# Exponential Decay of Imaginary Period Differences Along Geodesic Return Charts

This module establishes the uniform exponential decay of imaginary period differences
`e^{-t} |Im(per_{α₂}(f⁻¹ ∘ γ)) - Im(per_{α₁}(f⁻¹ ∘ γ))|` for any relative path `γ` on a
translation surface `(S₀, p₀, κ)` when `α₁, α₂` share equal real relative periods, flat area,
and orientation, `α₁` is Teichmüller-geodesically recurrent, and `f` pulls back a continuous
family `β z` near `z₀` to `sl2Geodesic t • α₁`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold unitInterval

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 1. Flat-chart horizontal/vertical decomposition and regular-path decay -/

/-- Composition of a marked `C^1` diffeomorphism `g₀ : α₁ → α₀`, a geodesic linear deformation
`α₀ → α_def`, and a marked `C^1` diffeomorphism `h_t : α_def → βz` pulls `βz` back to
`sl2Geodesic t • α₁`. -/
private lemma geodesic_pullback_comp
    {α₁ α₀ α_def βz : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (g₀ : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hg₀p : ∀ j : Fin m, g₀ (p₀ j) = p₀ j)
    (hg₀ω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₀.realCovector (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) = α₁.realCovector x v)
    (hdef : α₀.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def)
    (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hh_tp : ∀ j : Fin m, h_t (p₀ j) = p₀ j)
    (hh_tω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      βz.realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) = α_def.realCovector x v) :
    (∀ j : Fin m, (g₀.trans h_t) (p₀ j) = p₀ j) ∧
    (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      βz.realCovector ((g₀.trans h_t) x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g₀.trans h_t) x v) =
        (sl2Geodesic t).1.mulVec (α₁.realCovector x v)) := by
  refine ⟨fun j ↦ by simp [hg₀p j, hh_tp j], fun x v ↦ ?_⟩
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g₀.trans h_t) x v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) := by
    have hc := mfderiv_comp x
      (h_t.contMDiff.mdifferentiable one_ne_zero (g₀ x))
      (g₀.contMDiff.mdifferentiable one_ne_zero x)
    exact congrArg (fun L ↦ L v) hc
  change βz.realCovector (h_t (g₀ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g₀.trans h_t) x v) = _
  rw [hcomp, hh_tω (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v),
    hdef (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v), hg₀ω x v]

/-- Uniform exponential decay of `imPeriodDiff` along a horizontal or upward-vertical flat-chart
segment inside `Metric.ball 0 r`. -/
private lemma exp_neg_delta_flatChart_hv_bound
    {α₁ α₂ α₀ α_def βz : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (g₀ : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hg₀p : ∀ j : Fin m, g₀ (p₀ j) = p₀ j)
    (hg₀ω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₀.realCovector (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) = α₁.realCovector x v)
    (hdef : α₀.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def)
    (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hh_tp : ∀ j : Fin m, h_t (p₀ j) = p₀ j)
    (hh_tω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      βz.realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) = α_def.realCovector x v)
    {φ : ComplexSurface α₁ → ℝ} {ψV ψH : S₀ → ℝ}
    (hψV_cont : Continuous ψV) (hψH_cont : Continuous ψH)
    {M_φ M_H M_V : ℝ} (hM_φ : ∀ x : S₀, |φ (toComplexSurface α₁ x)| ≤ M_φ)
    (hM_H : ∀ x : S₀, |ψH x| ≤ M_H) (hM_V : ∀ x : S₀, |ψV x| ≤ M_V)
    (_hM_φ0 : 0 ≤ M_φ) (_hM_H0 : 0 ≤ M_H) (hM_V0 : 0 ≤ M_V)
    (hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀) →
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) =
        (∫ s in a..b,
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))))
    (Φ : OpenPartialHomeomorph S₀ ℂ) (hreg : Φ.source ⊆ (Set.range p₀)ᶜ)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ x ∈ Φ.source, ∀ w : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x w = βz.complexCovector x w)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : ℂ) r ⊆ Φ.target)
    {L₀ η_b : ℝ} (hL₀ : 0 < L₀) (hη_b : 0 < η_b)
    (hψV_unif : ∀ L : ℝ, L₀ ≤ L → ∀ x : S₀,
      (∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α₁) →
      |(1 / L) * ∫ s in (0 : ℝ)..L, ψV (verticalFlow α₁ s x)| < η_b)
    {x y : S₀} (p : Path x y)
    (hp_ball : ∀ s : I, p s ∈ Φ.symm '' Metric.ball (0 : ℂ) (r / 2)) :
    Real.exp (-t) *
      |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map
        ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)| ≤
      Real.exp (-2 * t) * (2 * r * M_H) +
        (2 * r * η_b + Real.exp (-t) * (L₀ * M_V)) +
        Real.exp (-t) * (4 * M_φ) := by
  let f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀ := g₀.trans h_t
  obtain ⟨hfp, hfω⟩ := geodesic_pullback_comp g₀ hg₀p hg₀ω hdef h_t hh_tp hh_tω
  change Real.exp (-t) *
      |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk p).map ⟨f.symm, f.symm.continuous⟩)| ≤ _
  have hsub_half : Metric.ball (0 : ℂ) (r / 2) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball (by linarith)
  have hp_src : ∀ s : I, p s ∈ Φ.source := fun s ↦ by
    obtain ⟨w, hw, hweq⟩ := hp_ball s
    rw [← hweq]; exact Φ.map_target (hball (hsub_half hw))
  let u : ℂ := Φ x
  let v : ℂ := Φ y
  have hu_half : u ∈ Metric.ball (0 : ℂ) (r / 2) := by
    obtain ⟨w, hw, hweq⟩ := hp_ball 0
    have hpx : p 0 = x := p.source
    rw [hpx] at hweq
    dsimp only [u]; rw [← hweq, Φ.right_inv (hball (hsub_half hw))]; exact hw
  have hv_half : v ∈ Metric.ball (0 : ℂ) (r / 2) := by
    obtain ⟨w, hw, hweq⟩ := hp_ball 1
    have hpy : p 1 = y := p.target
    rw [hpy] at hweq
    dsimp only [v]; rw [← hweq, Φ.right_inv (hball (hsub_half hw))]; exact hw
  have hu_ball : u ∈ Metric.ball (0 : ℂ) r := hsub_half hu_half
  have hv_ball : v ∈ Metric.ball (0 : ℂ) r := hsub_half hv_half
  let m_pt : ℂ := ⟨v.re, u.im⟩
  have hm_ball : m_pt ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hu' : ‖u‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu_half
    have hv' : ‖v‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv_half
    calc ‖m_pt‖ ≤ |m_pt.re| + |m_pt.im| := Complex.norm_le_abs_re_add_abs_im m_pt
      _ = |v.re| + |u.im| := rfl
      _ ≤ ‖v‖ + ‖u‖ := add_le_add (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm u)
      _ < r / 2 + r / 2 := add_lt_add hv' hu'
      _ = r := add_halves r
  -- Horizontal segment `u → m_pt`
  obtain ⟨ρH, δH, hδH, hρH_cd, hρH_ball, hρH_eq⟩ :=
    exists_smooth_chart_segment Φ hcd_inv hball hu_ball hm_ball
  -- Vertical segment `m_pt → v`
  obtain ⟨ρV, δV, hδV, hρV_cd, hρV_ball, hρV_eq⟩ :=
    exists_smooth_chart_segment Φ hcd_inv hball hm_ball hv_ball
  have hρH0 : ρH 0 = x := by
    rw [hρH_eq 0 ⟨by linarith, by linarith⟩]
    simp [u, Φ.left_inv (by simpa [p.source] using hp_src 0)]
  have hρH1 : ρH 1 = Φ.symm m_pt := by
    rw [hρH_eq 1 ⟨by linarith, by linarith⟩]; simp
  have hρV0 : ρV 0 = Φ.symm m_pt := by
    rw [hρV_eq 0 ⟨by linarith, by linarith⟩]; simp
  have hρV1 : ρV 1 = y := by
    rw [hρV_eq 1 ⟨by linarith, by linarith⟩]
    simp [v, Φ.left_inv (by simpa [p.target] using hp_src 1)]
  let pH : Path x (Φ.symm m_pt) := (segmentPath hρH_cd.continuous 0 1).cast hρH0.symm hρH1.symm
  let pV : Path (Φ.symm m_pt) y := (segmentPath hρV_cd.continuous 0 1).cast hρV0.symm hρV1.symm
  have hp_hom : p.Homotopic (pH.trans pV) :=
    path_homotopic_of_mem_chart_ball Φ hball p (pH.trans pV)
      (fun s ↦ by
        obtain ⟨w, hw, hweq⟩ := hp_ball s
        exact ⟨w, hsub_half hw, hweq⟩)
      (fun s ↦ by
        rw [Path.trans_apply]
        split_ifs
        · exact hρH_ball _
        · exact hρV_ball _)
  rw [imPeriodDiff_map_eq_of_homotopic α₁ α₂ _ hp_hom, imPeriodDiff_map_trans]
  have hpH_eq : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk pH).map
      ⟨f.symm, f.symm.continuous⟩) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hρH_cd.continuous 0 1)).map
        ⟨f.symm, f.symm.continuous⟩) :=
    imPeriodDiff_map_eq_of_apply_eq α₁ α₂ _ pH _ (fun _ ↦ rfl)
  have hpV_eq : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk pV).map
      ⟨f.symm, f.symm.continuous⟩) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hρV_cd.continuous 0 1)).map
        ⟨f.symm, f.symm.continuous⟩) :=
    imPeriodDiff_map_eq_of_apply_eq α₁ α₂ _ pV _ (fun _ ↦ rfl)
  rw [hpH_eq, hpV_eq]
  -- Bound on horizontal segment `ρH`
  have hH_bd : Real.exp (-t) * |imPeriodDiff α₁ α₂
      ((Path.Homotopic.Quotient.mk (segmentPath hρH_cd.continuous 0 1)).map
        ⟨f.symm, f.symm.continuous⟩)| ≤
      Real.exp (-2 * t) * (2 * r * M_H) + Real.exp (-t) * (2 * M_φ) := by
    have hregH : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ρH s ∉ Set.range p₀ := fun s _ ↦ by
      obtain ⟨w, hw, hweq⟩ := hρH_ball s
      rw [← hweq]; exact hreg (Φ.map_target (hball hw))
    have hcovH : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s) = m_pt - u :=
      fun s hs ↦ complexCovector_flatChart_segment Φ hcd_to hcd_inv hderiv hball hu_ball hm_ball
        hδH hρH_eq (by rwa [Set.uIcc_of_le zero_le_one] at hs)
    have hstH := exp_neg_stokes_C1_seg f hfp hfω hψV_cont hψH_cont hC1_seg hρH_cd 0 1
      hregH (continuousOn_const.congr hcovH)
    have hreH : |(m_pt - u).re| ≤ 2 * r := by
      have hu' : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
      have hv' : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      calc |(m_pt - u).re| = |v.re - u.re| := rfl
        _ ≤ |v.re| + |u.re| := abs_sub _ _
        _ ≤ ‖v‖ + ‖u‖ := add_le_add (Complex.abs_re_le_norm v) (Complex.abs_re_le_norm u)
        _ ≤ 2 * r := by linarith
    have himH_zero : ∫ s in (0 : ℝ)..1,
        (βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s)).im *
          ψV (f.symm (ρH s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [hcovH s hs]; simp [m_pt]]
      simp
    have hintH_le : |∫ s in (0 : ℝ)..1,
        (βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s)).re *
          ψH (f.symm (ρH s))| ≤ 2 * r * M_H := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * r * M_H)
        (a := (0 : ℝ)) (b := 1) (f := fun s ↦
          (βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s)).re *
            ψH (f.symm (ρH s))) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, hcovH s (Set.uIoc_subset_uIcc hs)]
        exact mul_le_mul hreH (hM_H _) (abs_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs] using h1
    have habs_mulH : Real.exp (-t) * |imPeriodDiff α₁ α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hρH_cd.continuous 0 1)).map
          ⟨f.symm, f.symm.continuous⟩)| =
      |Real.exp (-t) * imPeriodDiff α₁ α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hρH_cd.continuous 0 1)).map
          ⟨f.symm, f.symm.continuous⟩)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    rw [habs_mulH, hstH, himH_zero, add_zero]
    have hφH : |φ (toComplexSurface α₁ (f.symm (ρH 1))) -
        φ (toComplexSurface α₁ (f.symm (ρH 0)))| ≤ 2 * M_φ :=
      (abs_sub _ _).trans (by linarith [hM_φ (f.symm (ρH 1)), hM_φ (f.symm (ρH 0))])
    calc |Real.exp (-2 * t) * (∫ s in (0 : ℝ)..1,
            (βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s)).re *
              ψH (f.symm (ρH s))) +
          Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρH 1))) -
            φ (toComplexSurface α₁ (f.symm (ρH 0))))|
        ≤ |Real.exp (-2 * t) * (∫ s in (0 : ℝ)..1,
            (βz.complexCovector (ρH s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρH s)).re *
              ψH (f.symm (ρH s)))| +
          |Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρH 1))) -
            φ (toComplexSurface α₁ (f.symm (ρH 0))))| := abs_add_le _ _
      _ ≤ Real.exp (-2 * t) * (2 * r * M_H) + Real.exp (-t) * (2 * M_φ) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
          exact add_le_add (mul_le_mul_of_nonneg_left hintH_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hφH (Real.exp_pos _).le)
  -- Bound on vertical segment `ρV`
  have hV_bd : Real.exp (-t) * |imPeriodDiff α₁ α₂
      ((Path.Homotopic.Quotient.mk (segmentPath hρV_cd.continuous 0 1)).map
        ⟨f.symm, f.symm.continuous⟩)| ≤
      (2 * r * η_b + Real.exp (-t) * (L₀ * M_V)) + Real.exp (-t) * (2 * M_φ) := by
    have hregV : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ρV s ∉ Set.range p₀ := fun s _ ↦ by
      obtain ⟨w, hw, hweq⟩ := hρV_ball s
      rw [← hweq]; exact hreg (Φ.map_target (hball hw))
    have hcovV : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        βz.complexCovector (ρV s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρV s) = v - m_pt :=
      fun s hs ↦ complexCovector_flatChart_segment Φ hcd_to hcd_inv hderiv hball hm_ball hv_ball
        hδV hρV_eq (by rwa [Set.uIcc_of_le zero_le_one] at hs)
    have hstV := exp_neg_stokes_C1_seg f hfp hfω hψV_cont hψH_cont hC1_seg hρV_cd 0 1
      hregV (continuousOn_const.congr hcovV)
    have hreV_zero : ∫ s in (0 : ℝ)..1,
        (βz.complexCovector (ρV s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρV s)).re *
          ψH (f.symm (ρV s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [hcovV s hs]; simp [m_pt]]
      simp
    let dy : ℝ := v.im - u.im
    have hdy_le : |dy| ≤ 2 * r := by
      have hu' : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
      have hv' : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      calc |v.im - u.im| ≤ |v.im| + |u.im| := abs_sub _ _
        _ ≤ ‖v‖ + ‖u‖ := add_le_add (Complex.abs_im_le_norm v) (Complex.abs_im_le_norm u)
        _ ≤ 2 * r := by linarith
    have hintV_eq : (∫ s in (0 : ℝ)..1,
        (βz.complexCovector (ρV s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) ρV s)).im *
          ψV (f.symm (ρV s))) =
        dy * ∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hcovV s hs]; rfl
    -- Helper bound for an upward vertical trajectory inside `Metric.ball 0 r`
    have hup_bd : ∀ (w_lo w_hi : ℂ), w_lo ∈ Metric.ball (0 : ℂ) r → w_hi ∈ Metric.ball (0 : ℂ) r →
        w_lo.re = w_hi.re → 0 < w_hi.im - w_lo.im →
        let len := w_hi.im - w_lo.im
        |len * ∫ s in (0 : ℝ)..1,
            ψV (f.symm (Φ.symm (w_lo + ((s * len : ℝ) : ℂ) * Complex.I)))| ≤
          2 * r * η_b + Real.exp (-t) * (L₀ * M_V) := by
      intro w_lo w_hi hlo hhi hre_eq hlen_pos len
      have hlen_le : len ≤ 2 * r := by
        have h1 : ‖w_lo‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hlo
        have h2 : ‖w_hi‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hhi
        calc w_hi.im - w_lo.im ≤ |w_hi.im| + |w_lo.im| := by
              linarith [le_abs_self w_hi.im, neg_le_abs w_lo.im]
          _ ≤ ‖w_hi‖ + ‖w_lo‖ := add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
          _ ≤ 2 * r := by linarith
      let L : ℝ := Real.exp t * len
      have hL_pos : 0 < L := mul_pos (Real.exp_pos t) hlen_pos
      by_cases hL_ge : L₀ ≤ L
      · -- Vertical segment of length `L ≥ L₀` is a vertical flow orbit of `α₁`
        have hw_lo_src : Φ.symm w_lo ∈ Φ.source := Φ.map_target (hball hlo)
        have hΦ_wlo : Φ (Φ.symm w_lo) = w_lo := Φ.right_inv (hball hlo)
        have hopen_ball : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
        obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hopen_ball w_lo hlo
        obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hopen_ball w_hi hhi
        let δ_f : ℝ := min ε₁ ε₂ / 2
        have hδ_f : 0 < δ_f := half_pos (lt_min hε₁ hε₂)
        have hseg_in : ∀ τ ∈ Set.Ioo (-δ_f) (len + δ_f),
            Φ (Φ.symm w_lo) + (τ : ℂ) * Complex.I ∈ Φ.target := fun τ hτ ↦ by
          rw [hΦ_wlo]
          apply hball
          by_cases h0 : 0 ≤ τ
          · by_cases h1 : τ ≤ len
            · have hconv : w_lo + (τ : ℂ) * Complex.I =
                  (1 - τ / len) • w_lo + (τ / len) • w_hi := by
                apply Complex.ext
                · simp [Complex.real_smul, hre_eq]; ring
                · simp [Complex.real_smul]; dsimp only [len]; field_simp [hlen_pos.ne']; ring
              rw [hconv]
              exact (convex_ball 0 r) hlo hhi
                (sub_nonneg.mpr ((div_le_one hlen_pos).mpr h1))
                (div_nonneg h0 hlen_pos.le) (by ring)
            · push Not at h1
              apply hball₂
              rw [Metric.mem_ball, dist_eq_norm]
              have hdiff : w_lo + (τ : ℂ) * Complex.I - w_hi =
                  ((τ - len : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext
                · simp [hre_eq]
                · simp [len]; ring
              rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (sub_pos.mpr h1)]
              dsimp only [δ_f] at hτ
              linarith [hτ.2, min_le_right ε₁ ε₂]
          · push Not at h0
            apply hball₁
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
              mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0]
            dsimp only [δ_f] at hτ
            linarith [hτ.1, min_le_left ε₁ ε₂]
        have hvf_β := verticalFlow_in_flatChart βz Φ hreg hcd_to hcd_inv hderiv hw_lo_src
          (a := -δ_f) (b := len + δ_f) ⟨by linarith, by linarith⟩ hseg_in
        let x_st : S₀ := f.symm (Φ.symm w_lo)
        have hfx_st : f x_st = Φ.symm w_lo := f.apply_symm_apply _
        have hdom_α₁ : ∀ u_t ∈ Set.Icc (0 : ℝ) L, (u_t, x_st) ∈ verticalFlowDomain α₁ ∧
            verticalFlow α₁ u_t x_st =
              f.symm (Φ.symm (w_lo + ((Real.exp (-t) * u_t : ℝ) : ℂ) * Complex.I)) := by
          intro u_t hu_t
          let τ : ℝ := Real.exp (-t) * u_t
          have hτ_ioo : τ ∈ Set.Ioo (-δ_f) (len + δ_f) := by
            have hτ0 : 0 ≤ τ := mul_nonneg (Real.exp_pos _).le hu_t.1
            have hτ1 : τ ≤ len := by
              calc Real.exp (-t) * u_t ≤ Real.exp (-t) * (Real.exp t * len) :=
                    mul_le_mul_of_nonneg_left hu_t.2 (Real.exp_pos _).le
                _ = len := by
                    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            exact ⟨by linarith, by linarith⟩
          have h1 := hvf_β τ hτ_ioo
          rw [hΦ_wlo] at h1
          have h2 := verticalFlow_diffeo_equivariant h_t hh_tp hh_tω τ (g₀ x_st)
          have hht_gx : h_t (g₀ x_st) = Φ.symm w_lo := hfx_st
          rw [hht_gx] at h2
          have h3 := verticalFlow_linearDeform_diag hdef τ (g₀ x_st)
          have hexp_τ : Real.exp t * τ = u_t := by
            dsimp only [τ]
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          rw [hexp_τ] at h3
          have h4 := verticalFlow_diffeo_equivariant g₀ hg₀p hg₀ω u_t x_st
          refine ⟨h4.1.mp (h3.1.mp (h2.1.mp h1.1)), ?_⟩
          have heq : f (verticalFlow α₁ u_t x_st) = Φ.symm (w_lo + (τ : ℂ) * Complex.I) := by
            change h_t (g₀ (verticalFlow α₁ u_t x_st)) = _
            rw [← h4.2, ← h3.2, ← h2.2, h1.2]
          simpa only [f.symm_apply_apply] using congrArg f.symm heq
        have hchg : (∫ s in (0 : ℝ)..1,
            ψV (f.symm (Φ.symm (w_lo + ((s * len : ℝ) : ℂ) * Complex.I)))) =
            (1 / L) * ∫ u_t in (0 : ℝ)..L, ψV (verticalFlow α₁ u_t x_st) := by
          have hcomp := intervalIntegral.integral_comp_mul_left
            (fun u_t ↦ ψV (verticalFlow α₁ u_t x_st)) (a := (0 : ℝ)) (b := 1) (c := L) hL_pos.ne'
          simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
          rw [one_div, ← hcomp]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hsL : L * s ∈ Set.Icc (0 : ℝ) L :=
            ⟨mul_nonneg hL_pos.le hs.1, by nlinarith [hs.2]⟩
          rw [(hdom_α₁ (L * s) hsL).2]
          have harg : Real.exp (-t) * (L * s) = s * len := by
            dsimp only [L]
            rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
              mul_comm]
          rw [harg]
        rw [hchg, abs_mul, abs_of_pos hlen_pos]
        have hunif := hψV_unif L hL_ge x_st (fun u_t hu_t ↦ (hdom_α₁ u_t hu_t).1)
        calc len * |(1 / L) * ∫ u_t in (0 : ℝ)..L, ψV (verticalFlow α₁ u_t x_st)|
            ≤ (2 * r) * η_b := mul_le_mul hlen_le hunif.le (abs_nonneg _) (by positivity)
          _ ≤ 2 * r * η_b + Real.exp (-t) * (L₀ * M_V) := le_add_of_nonneg_right (by positivity)
      · push Not at hL_ge
        have hlen_small : len ≤ Real.exp (-t) * L₀ := by
          have h1 : Real.exp (-t) * L < Real.exp (-t) * L₀ :=
            mul_lt_mul_of_pos_left hL_ge (Real.exp_pos _)
          have h2 : Real.exp (-t) * L = len := by
            dsimp only [L]
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          linarith
        have hint_le : |∫ s in (0 : ℝ)..1,
            ψV (f.symm (Φ.symm (w_lo + ((s * len : ℝ) : ℂ) * Complex.I)))| ≤ M_V := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_V)
            (a := (0 : ℝ)) (b := 1)
            (f := fun s ↦ ψV (f.symm (Φ.symm (w_lo + ((s * len : ℝ) : ℂ) * Complex.I))))
            fun s _ ↦ by simpa [Real.norm_eq_abs] using hM_V _
          simpa [Real.norm_eq_abs] using h1
        rw [abs_mul, abs_of_pos hlen_pos]
        calc len * |∫ s in (0 : ℝ)..1,
              ψV (f.symm (Φ.symm (w_lo + ((s * len : ℝ) : ℂ) * Complex.I)))|
            ≤ (Real.exp (-t) * L₀) * M_V :=
              mul_le_mul hlen_small hint_le (abs_nonneg _) (by positivity)
          _ = Real.exp (-t) * (L₀ * M_V) := by ring
          _ ≤ 2 * r * η_b + Real.exp (-t) * (L₀ * M_V) := le_add_of_nonneg_left (by positivity)
    have hintV_bd : |dy * ∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s))| ≤
        2 * r * η_b + Real.exp (-t) * (L₀ * M_V) := by
      rcases lt_trichotomy 0 dy with hpos | hzero | hneg
      · have heq : (∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s))) =
            ∫ s in (0 : ℝ)..1,
              ψV (f.symm (Φ.symm (m_pt + ((s * (v.im - m_pt.im) : ℝ) : ℂ) * Complex.I))) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [hρV_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          congr 3
          apply Complex.ext
          · simp [m_pt]; ring
          · simp [m_pt]; ring
        rw [heq]
        exact hup_bd m_pt v hm_ball hv_ball rfl hpos
      · rw [← hzero, zero_mul, abs_zero]
        positivity
      · have hpos : 0 < m_pt.im - v.im := by dsimp only [m_pt, dy] at hneg ⊢; linarith
        have hcomp_rev := intervalIntegral.integral_comp_sub_left
          (fun s ↦ ψV (f.symm (ρV s))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero, sub_self] at hcomp_rev
        have heq : (∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s))) =
            ∫ s in (0 : ℝ)..1,
              ψV (f.symm (Φ.symm (v + ((s * (m_pt.im - v.im) : ℝ) : ℂ) * Complex.I))) := by
          rw [← hcomp_rev]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [hρV_eq (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          congr 3
          apply Complex.ext
          · simp [m_pt]; ring
          · simp [m_pt]; ring
        rw [heq]
        have hdy_neg : dy = -(m_pt.im - v.im) := by dsimp only [m_pt, dy]; ring
        rw [hdy_neg, neg_mul, abs_neg]
        exact hup_bd v m_pt hv_ball hm_ball rfl hpos
    have habs_mulV : Real.exp (-t) * |imPeriodDiff α₁ α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hρV_cd.continuous 0 1)).map
          ⟨f.symm, f.symm.continuous⟩)| =
      |Real.exp (-t) * imPeriodDiff α₁ α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hρV_cd.continuous 0 1)).map
          ⟨f.symm, f.symm.continuous⟩)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    rw [habs_mulV, hstV, hreV_zero, mul_zero, zero_add, hintV_eq]
    have hφV : |φ (toComplexSurface α₁ (f.symm (ρV 1))) -
        φ (toComplexSurface α₁ (f.symm (ρV 0)))| ≤ 2 * M_φ :=
      (abs_sub _ _).trans (by linarith [hM_φ (f.symm (ρV 1)), hM_φ (f.symm (ρV 0))])
    calc |dy * (∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s))) +
          Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρV 1))) -
            φ (toComplexSurface α₁ (f.symm (ρV 0))))|
        ≤ |dy * (∫ s in (0 : ℝ)..1, ψV (f.symm (ρV s)))| +
          |Real.exp (-t) * (φ (toComplexSurface α₁ (f.symm (ρV 1))) -
            φ (toComplexSurface α₁ (f.symm (ρV 0))))| := abs_add_le _ _
      _ ≤ (2 * r * η_b + Real.exp (-t) * (L₀ * M_V)) + Real.exp (-t) * (2 * M_φ) := by
          refine add_le_add hintV_bd ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hφV (Real.exp_pos _).le
  calc Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρH_cd.continuous 0 1)).map ⟨f.symm, f.symm.continuous⟩) +
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρV_cd.continuous 0 1)).map ⟨f.symm, f.symm.continuous⟩)|
      ≤ Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hρH_cd.continuous 0 1)).map ⟨f.symm, f.symm.continuous⟩)| +
        Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hρV_cd.continuous 0 1)).map ⟨f.symm, f.symm.continuous⟩)| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
    _ ≤ (Real.exp (-2 * t) * (2 * r * M_H) + Real.exp (-t) * (2 * M_φ)) +
        ((2 * r * η_b + Real.exp (-t) * (L₀ * M_V)) + Real.exp (-t) * (2 * M_φ)) :=
        add_le_add hH_bd hV_bd
    _ = Real.exp (-2 * t) * (2 * r * M_H) + (2 * r * η_b + Real.exp (-t) * (L₀ * M_V)) +
        Real.exp (-t) * (4 * M_φ) := by ring

/-- Uniform exponential decay of `imPeriodDiff` along any continuous path completely avoiding
`Set.range p₀`. -/
private lemma exp_neg_delta_lt_of_regular_path [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T]
    {α₁ α₂ α₀ : TranslationStructure S₀ p₀ κ}
    (g₀ : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hg₀p : ∀ j : Fin m, g₀ (p₀ j) = p₀ j)
    (hg₀ω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₀.realCovector (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) = α₁.realCovector x v)
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    (z₀ : T)
    {φ : ComplexSurface α₁ → ℝ} {ψV ψH : S₀ → ℝ}
    (hψV_cont : Continuous ψV) (hψH_cont : Continuous ψH)
    {M_φ M_H M_V : ℝ} (hM_φ : ∀ x : S₀, |φ (toComplexSurface α₁ x)| ≤ M_φ)
    (hM_H : ∀ x : S₀, |ψH x| ≤ M_H) (hM_V : ∀ x : S₀, |ψV x| ≤ M_V)
    (hM_φ0 : 0 ≤ M_φ) (hM_H0 : 0 ≤ M_H) (hM_V0 : 0 ≤ M_V)
    (hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀) →
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) =
        (∫ s in a..b,
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))))
    (hψV_unif : ∀ η > 0, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ x : S₀,
      (∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α₁) →
      |(1 / L) * ∫ s in (0 : ℝ)..L, ψV (verticalFlow α₁ s x)| < η)
    {x y : S₀} (ρ : Path x y) (hρ_reg : ∀ s : I, ρ s ∉ Set.range p₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ (V : Set T) (T₁ : ℝ), IsOpen V ∧ z₀ ∈ V ∧
      ∀ (t : ℝ), T₁ ≤ t → ∀ z ∈ V,
      ∀ (α_def : TranslationStructure S₀ p₀ κ),
        α₀.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def →
      ∀ (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
        (∀ j : Fin m, h_t (p₀ j) = p₀ j) →
        (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          (β z).realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) = α_def.realCovector x v) →
      Real.exp (-t) *
        |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk ρ).map
          ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)| < η := by
  have hchart_at : ∀ s : I,
      ∃ (W : Set S₀) (V_s : Set T) (r : ℝ) (Φ : T → OpenPartialHomeomorph S₀ ℂ),
        IsOpen W ∧ ρ s ∈ W ∧ IsOpen V_s ∧ z₀ ∈ V_s ∧ 0 < r ∧
        (∀ z ∈ V_s,
          (Φ z).source ⊆ (Set.range p₀)ᶜ ∧
          Metric.ball (0 : ℂ) r ⊆ (Φ z).target ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ z) (Φ z).source ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ z).symm (Φ z).target ∧
          (∀ u ∈ (Φ z).source, ∀ w : TangentSpace 𝓘(ℝ, ℂ) u,
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ z) u w = (β z).complexCovector u w) ∧
          W ⊆ (Φ z).symm '' Metric.ball (0 : ℂ) (r / 2)) := by
    intro s
    obtain ⟨U, hU_open, hsU, hU_reg, U_T, hUT_open, hz₀UT, r, hr_pos, Φ, hΦ_cont, _, hΦ_prop⟩ :=
      exists_uniform_flatChart_of_continuousFamily hβ z₀ (hρ_reg s)
    have hcont_at : ContinuousAt (fun p : T × S₀ ↦ Φ p.1 p.2) (z₀, ρ s) :=
      hΦ_cont.continuousAt ((hUT_open.prod hU_open).mem_nhds ⟨hz₀UT, hsU⟩)
    have hval0 : Φ z₀ (ρ s) = 0 := (hΦ_prop z₀ hz₀UT).2.1
    have hnhds := hcont_at.preimage_mem_nhds
      (hval0 ▸ Metric.ball_mem_nhds (0 : ℂ) (half_pos hr_pos))
    rw [nhds_prod_eq] at hnhds
    obtain ⟨V₁, hV₁_nhds, W₁, hW₁_nhds, hVW_sub⟩ := Filter.mem_prod_iff.mp hnhds
    obtain ⟨V_s', hVs'V₁, hVs'_open, hz₀Vs'⟩ := mem_nhds_iff.mp hV₁_nhds
    obtain ⟨W', hW'W₁, hW'_open, hsW'⟩ := mem_nhds_iff.mp hW₁_nhds
    refine ⟨W' ∩ U, V_s' ∩ U_T, r, Φ, hW'_open.inter hU_open, ⟨hsW', hsU⟩,
      hVs'_open.inter hUT_open, ⟨hz₀Vs', hz₀UT⟩, hr_pos, fun z hz ↦ ?_⟩
    obtain ⟨hsrc, _, hcb, hcd, hcd_inv, hderiv, _⟩ := hΦ_prop z hz.2
    refine ⟨hsrc.symm ▸ hU_reg, Metric.ball_subset_closedBall.trans hcb, hsrc.symm ▸ hcd, hcd_inv,
      fun u hu w ↦ hderiv u (hsrc ▸ hu) w, fun u hu ↦ ?_⟩
    have hmem : Φ z u ∈ Metric.ball (0 : ℂ) (r / 2) := by
      rw [← hval0]
      exact hVW_sub (show (z, u) ∈ V₁ ×ˢ W₁ from ⟨hVs'V₁ hz.1, hW'W₁ hu.1⟩)
    exact ⟨Φ z u, hmem, (Φ z).left_inv (hsrc.symm ▸ hu.2)⟩
  choose W_s V_s r_s Φ_s hW_open hsW hV_open hz₀V hr_s hΦ_s using hchart_at
  obtain ⟨δ_leb, hδ_leb_pos, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := I)) (c := fun s : I ↦ ρ ⁻¹' W_s s)
    (fun s ↦ (hW_open s).preimage ρ.continuous)
    (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hsW s⟩)
  let M : ℕ := max 1 (Nat.ceil (2 / δ_leb))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hstep_lt : (1 : ℝ) / M < δ_leb := by
    have h1 : 2 / δ_leb ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 2 ≤ (M : ℝ) * δ_leb := (div_le_iff₀ hδ_leb_pos).mp h1
    rw [div_lt_iff₀ hM_pos]
    linarith
  let ρR : ℝ → S₀ := fun s ↦ ρ (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hρR_cont : Continuous ρR := ρ.continuous.comp continuous_projIcc
  have hpiece_idx : ∀ k : Fin M, ∃ s : I,
      ∀ u : I, segmentPath hρR_cont ((k : ℝ) / M) (((k : ℝ) + 1) / M) u ∈ W_s s := by
    intro k
    have hk_le : ((k : ℝ) + 1) / M ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast k.2)
    have htk_mem : (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
        (div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans hk_le⟩
    let c_pt : I := ⟨(k : ℝ) / M, htk_mem⟩
    obtain ⟨s, hs⟩ := hleb c_pt (Set.mem_univ _)
    refine ⟨s, fun u ↦ ?_⟩
    let t_u : ℝ := (1 - (u : ℝ)) * ((k : ℝ) / M) + (u : ℝ) * (((k : ℝ) + 1) / M)
    have htu_mem : t_u ∈ Set.Icc (0 : ℝ) 1 := by
      have hlo : (k : ℝ) / M ≤ t_u := by
        dsimp only [t_u]
        have : (k : ℝ) / M ≤ ((k : ℝ) + 1) / M :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
        nlinarith [u.2.1, u.2.2]
      have hhi : t_u ≤ ((k : ℝ) + 1) / M := by
        dsimp only [t_u]
        have : (k : ℝ) / M ≤ ((k : ℝ) + 1) / M :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
        nlinarith [u.2.1, u.2.2]
      exact ⟨htk_mem.1.trans hlo, hhi.trans hk_le⟩
    have hdist : dist (⟨t_u, htu_mem⟩ : I) c_pt < δ_leb := by
      change |t_u - (k : ℝ) / M| < δ_leb
      have hdiff : t_u - (k : ℝ) / M = (u : ℝ) * (1 / M) := by dsimp only [t_u]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg u.2.1 (one_div_pos.mpr hM_pos).le)]
      calc (u : ℝ) * (1 / M) ≤ 1 * (1 / M) :=
            mul_le_mul_of_nonneg_right u.2.2 (one_div_pos.mpr hM_pos).le
        _ = 1 / M := one_mul _
        _ < δ_leb := hstep_lt
    have hmem_pre := hs hdist
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t_u = ⟨t_u, htu_mem⟩ :=
      Set.projIcc_of_mem zero_le_one htu_mem
    simpa [segmentPath_apply, ρR, t_u, hproj] using hmem_pre
  choose idx hidx using hpiece_idx
  let V : Set T := ⋂ k : Fin M, V_s (idx k)
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun k ↦ hV_open (idx k)
  have hz₀V : z₀ ∈ V := Set.mem_iInter.mpr fun k ↦ hz₀V (idx k)
  let R_max : ℝ := ∑ k : Fin M, r_s (idx k) + 1
  have hR_max_pos : 0 < R_max := by
    have : 0 ≤ ∑ k : Fin M, r_s (idx k) := Finset.sum_nonneg fun k _ ↦ (hr_s (idx k)).le
    linarith
  let η_b : ℝ := η / (4 * (M : ℝ) * (2 * R_max))
  have hη_b_pos : 0 < η_b := by positivity
  obtain ⟨L₀, hL₀_pos, hL₀_unif⟩ := hψV_unif η_b hη_b_pos
  let K : ℝ := 2 * R_max * M_H + L₀ * M_V + 4 * M_φ + 1
  have hK_pos : 0 < K := by positivity
  let T₁ : ℝ := max 0 (Real.log (2 * (M : ℝ) * K / η) + 1)
  refine ⟨V, T₁, hV_open, hz₀V, ?_⟩
  intro t ht z hz α_def hdef h_t hh_tp hh_tω
  let f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀ := g₀.trans h_t
  change Real.exp (-t) *
      |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk ρ).map ⟨f.symm, f.symm.continuous⟩)| < η
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hlog : Real.log (2 * (M : ℝ) * K / η) < t := by
    linarith [le_max_right (0 : ℝ) (Real.log (2 * (M : ℝ) * K / η) + 1)]
  have hexp_lt : Real.exp (-t) * K < η / (2 * M) := by
    have h1 : 2 * (M : ℝ) * K / η < Real.exp t := (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
    rw [Real.exp_neg]
    have h2 : K < Real.exp t * (η / (2 * M)) := by
      have h3 := (div_lt_iff₀ hη).mp h1
      have h4 : 2 * (M : ℝ) * K < 2 * (M : ℝ) * (Real.exp t * (η / (2 * M))) := by
        have : 2 * (M : ℝ) * (Real.exp t * (η / (2 * M))) = Real.exp t * η := by
          field_simp [hM_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left h4 (by positivity)
    have h5 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos t))
    rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos t).ne', one_mul] at h5
  have hexp2_le : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hρ_eq : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk ρ).map ⟨f.symm, f.symm.continuous⟩) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hρR_cont 0 1)).map
        ⟨f.symm, f.symm.continuous⟩) :=
    imPeriodDiff_map_eq_of_apply_eq α₁ α₂ _ ρ (segmentPath hρR_cont 0 1) fun s ↦ by
      simp only [segmentPath_apply, ρR, mul_zero, zero_add, mul_one,
        Set.projIcc_of_mem zero_le_one s.2]
  rw [hρ_eq, imPeriodDiff_segmentPath_partition α₁ α₂ ⟨f.symm, f.symm.continuous⟩ hρR_cont hM1]
  have hterm_lt : ∀ k : Fin M,
      Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρR_cont ((k : ℝ) / M) (((k : ℝ) + 1) / M))).map
          ⟨f.symm, f.symm.continuous⟩)| < η / M := by
    intro k
    have hz_k : z ∈ V_s (idx k) := Set.mem_iInter.mp hz k
    obtain ⟨hreg_k, hball_k, hcd_k, hcd_inv_k, hderiv_k, hWsub_k⟩ := hΦ_s (idx k) z hz_k
    have hbd := exp_neg_delta_flatChart_hv_bound g₀ hg₀p hg₀ω hdef h_t hh_tp hh_tω hψV_cont hψH_cont
      hM_φ hM_H hM_V hM_φ0 hM_H0 hM_V0 hC1_seg (Φ_s (idx k) z) hreg_k hcd_k hcd_inv_k hderiv_k
      (hr_s (idx k)) hball_k hL₀_pos hη_b_pos hL₀_unif
      (segmentPath hρR_cont ((k : ℝ) / M) (((k : ℝ) + 1) / M))
      (fun u ↦ hWsub_k (hidx k u))
    have hrk_pos : 0 < r_s (idx k) := hr_s (idx k)
    have hrk_le : r_s (idx k) ≤ R_max := by
      have hle : r_s (idx k) ≤ ∑ j : Fin M, r_s (idx j) :=
        Finset.single_le_sum (fun j _ ↦ (hr_s (idx j)).le) (Finset.mem_univ k)
      dsimp only [R_max]; linarith
    have hterm1 : 2 * r_s (idx k) * η_b ≤ η / (2 * M) := by
      have h1 : 2 * r_s (idx k) * η_b ≤ 2 * R_max * η_b :=
        mul_le_mul_of_nonneg_right (by linarith) hη_b_pos.le
      have h2 : 2 * R_max * η_b = η / (4 * M) := by
        dsimp only [η_b]; field_simp [hM_pos.ne', hR_max_pos.ne']
      have h3 : η / (4 * M) ≤ η / (2 * M) := by
        have : 0 < η / (4 * M) := by positivity
        linarith [show η / (2 * M) = 2 * (η / (4 * M)) by ring]
      linarith
    have hterm2 : Real.exp (-2 * t) * (2 * r_s (idx k) * M_H) +
        Real.exp (-t) * (L₀ * M_V) + Real.exp (-t) * (4 * M_φ) ≤ Real.exp (-t) * K := by
      have h1 : Real.exp (-2 * t) * (2 * r_s (idx k) * M_H) ≤
          Real.exp (-t) * (2 * R_max * M_H) :=
        mul_le_mul hexp2_le (by nlinarith) (by positivity) (Real.exp_pos _).le
      have h2 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      dsimp only [K]; nlinarith
    linarith [show η / (2 * M) + η / (2 * M) = η / M by ring]
  calc Real.exp (-t) * |∑ k : Fin M, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρR_cont ((k : ℝ) / M) (((k : ℝ) + 1) / M))).map
          ⟨f.symm, f.symm.continuous⟩)|
      ≤ ∑ k : Fin M, Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hρR_cont ((k : ℝ) / M) (((k : ℝ) + 1) / M))).map
          ⟨f.symm, f.symm.continuous⟩)| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ < ∑ _k : Fin M, (η / M) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM1⟩, Finset.mem_univ _⟩ fun k _ ↦ hterm_lt k
    _ = η := by simp [mul_div_cancel₀ _ hM_pos.ne']

/-! ### 3. Main theorem: exponential decay of imaginary period differences -/

/-- **Exponential decay of imaginary period differences along geodesic return charts**:
if `α₁, α₂` have equal real relative periods, equal flat area, and compatible orientations,
`g₀ : α₁ → α₀` is a marked `C^1` translation equivalence onto a translation structure `α₀` that
is geodesically recurrent along a continuous family `β_rec` to `t_rec`, and `β` is any continuous
family near `z₀`, then for any relative path `γ : Path (p₀ i₀) (p₀ i₁)` and `ε > 0`, there exist
an open neighborhood `V ∋ z₀` and `T₁ : ℝ` such that for all `t ≥ T₁`, `z ∈ V`, linear
deformations `α_def` of `α₀` by `sl2Geodesic t`, and marked `C^1` diffeomorphisms `h_t` pulling
`β z` back to `α_def`, setting `f := g₀.trans h_t`,
`Real.exp (-t) * |Im(per_{α₂}(f⁻¹ ∘ γ)) - Im(per_{α₁}(f⁻¹ ∘ γ))| < ε`. -/
theorem exists_nbhd_exp_neg_im_period_sub_lt [PathConnectedSpace S₀]
    [MeasurableSpace S₀] [BorelSpace S₀]
    {T_rec T : Type*} [TopologicalSpace T_rec] [TopologicalSpace T]
    (hp₀ : Function.Injective p₀) (hm : 1 ≤ m)
    {α₁ α₂ α₀ : TranslationStructure S₀ p₀ κ}
    (g₀ : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hg₀p : ∀ i : Fin m, g₀ (p₀ i) = p₀ i)
    (hg₀ω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₀.realCovector (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) = α₁.realCovector x v)
    (hor : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂)
      (liftDiffeo α₁ α₂ (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)) x)
    (hre : ∀ z : RelHomology S₀ m, (relPeriod hm p₀ α₂ z).re = (relPeriod hm p₀ α₁ z).re)
    (harea : flatArea α₂ = flatArea α₁)
    {β_rec : T_rec → TranslationStructure S₀ p₀ κ}
    (hβ_rec : TranslationStructure.IsContinuousFamily β_rec) {t_rec : T_rec}
    (hrec : IsGeodesicRecurrentTo α₀ β_rec t_rec)
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β) (z₀ : T)
    {i₀ i₁ : Fin m} (γ : Path (p₀ i₀) (p₀ i₁)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Set T) (T₁ : ℝ), IsOpen V ∧ z₀ ∈ V ∧
      ∀ (t : ℝ), T₁ ≤ t → ∀ z ∈ V,
      ∀ (α_def : TranslationStructure S₀ p₀ κ),
        α₀.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def →
      ∀ (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
        (∀ i : Fin m, h_t (p₀ i) = p₀ i) →
        (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          (β z).realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) = α_def.realCovector x v) →
      Real.exp (-t) *
        |(translationPathPeriod α₂
          ((Path.Homotopic.Quotient.mk γ).map
            ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)).im -
         (translationPathPeriod α₁
          ((Path.Homotopic.Quotient.mk γ).map
            ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)).im| < ε := by
  -- Step 1: Generalized Stokes potential for `(α₁, α₂)` with `f = id`
  have hre_refl : ∀ z : RelHomology S₀ m,
      (relPeriod hm p₀ α₂ (relMap hm p₀
        ⟨(Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1 : S₀ → S₀),
          (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1).continuous⟩
        (fun _ ↦ rfl) z)).re = (relPeriod hm p₀ α₁ z).re := by
    intro z
    rw [relPeriod_relMap_of_diffeo hm p₀ (α₁ := α₂) (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
      (fun _ ↦ rfl) (fun x v ↦ by simp; rfl)]
    exact hre z
  obtain ⟨W, φ, ψV, ψH, hWo, hWrange, hφ_cd, hψV_cont, hψH_cont, _, hψ_zero_W, hint_ψV,
    hW_exact_raw, hC1_seg_raw⟩ :=
    exists_stokesPotential_of_re_relPeriod_eq hp₀ hm (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
      (fun _ ↦ rfl) hor hre_refl
  have hmap_id : ∀ {x y : S₀} (q : Path.Homotopic.Quotient x y),
      q.map ⟨(Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1 : S₀ → S₀),
        (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1).continuous⟩ = q := by
    intro x y q
    induction q using Path.Homotopic.Quotient.ind with
    | mk p =>
      rw [← Path.Homotopic.Quotient.mk_map]
      congr 1
  have hW_exact : ∀ {x y : S₀} (p : Path x y), (∀ s : I, p s ∈ W) →
      imPeriodDiff α₁ α₂ (.mk p) = φ (toComplexSurface α₁ y) - φ (toComplexSurface α₁ x) := by
    intro x y p hp
    have h := hW_exact_raw p hp
    rwa [hmap_id] at h
  have hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, c s ∉ Set.range p₀) →
      imPeriodDiff α₁ α₂ (.mk (segmentPath hc.continuous a b)) =
        (∫ s in a..b,
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).re * ψH (c s) +
          (α₁.complexCovector (c s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c s)).im * ψV (c s)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))) := by
    intro c hc a b hcnot
    have h := hC1_seg_raw hc a b hcnot
    rwa [hmap_id] at h
  -- Compact sup bounds for `φ`, `ψH`, `ψV`
  have hφ_cont : Continuous (fun x : S₀ ↦ φ (toComplexSurface α₁ x)) :=
    hφ_cd.continuous.comp (toComplexSurface α₁).continuous
  obtain ⟨M_φ0, hM_φ0_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  obtain ⟨M_H0, hM_H0_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hψH_cont.continuousOn
  obtain ⟨M_V0, hM_V0_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hψV_cont.continuousOn
  let M_φ : ℝ := max M_φ0 0
  let M_H : ℝ := max M_H0 0
  let M_V : ℝ := max M_V0 0
  have hM_φ : ∀ x : S₀, |φ (toComplexSurface α₁ x)| ≤ M_φ :=
    fun x ↦ (hM_φ0_bd x (Set.mem_univ _)).trans (le_max_left _ _)
  have hM_H : ∀ x : S₀, |ψH x| ≤ M_H :=
    fun x ↦ (hM_H0_bd x (Set.mem_univ _)).trans (le_max_left _ _)
  have hM_V : ∀ x : S₀, |ψV x| ≤ M_V :=
    fun x ↦ (hM_V0_bd x (Set.mem_univ _)).trans (le_max_left _ _)
  have hint_ψV_zero : ∫ x, ψV x ∂(areaMeasure α₁) = 0 := by rw [hint_ψV, harea, sub_self]
  have hψV_sing : ∀ i : Fin m, ψV (p₀ i) = 0 := fun i ↦ (hψ_zero_W (p₀ i) (hWrange ⟨i, rfl⟩)).1
  have hψV₀_cont : Continuous (ψV ∘ g₀.symm) := hψV_cont.comp g₀.symm.continuous
  have hψV₀_sing : ∀ i : Fin m, (ψV ∘ g₀.symm) (p₀ i) = 0 := fun i ↦ by
    have hsymm : g₀.symm (p₀ i) = p₀ i := g₀.symm_apply_eq.mpr (hg₀p i).symm
    simp only [Function.comp_apply, hsymm, hψV_sing i]
  have hint_ψV₀_zero : ∫ x, (ψV ∘ g₀.symm) x ∂(areaMeasure α₀) = 0 := by
    have hmp := measurePreserving_areaMeasure_of_diffeo g₀ hg₀ω
    rw [← hmp.integral_comp g₀.toHomeomorph.measurableEmbedding (ψV ∘ g₀.symm)]
    simpa [Function.comp_apply] using hint_ψV_zero
  have hψV_unif : ∀ η > 0, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ x : S₀,
      (∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α₁) →
      |(1 / L) * ∫ s in (0 : ℝ)..L, ψV (verticalFlow α₁ s x)| < η := by
    intro η hη
    obtain ⟨L₀, hL₀, hbd₀⟩ := tendsto_uniform_verticalBirkhoff_zero hp₀ hβ_rec hrec
      hψV₀_cont hψV₀_sing hint_ψV₀_zero hη
    refine ⟨L₀, hL₀, fun L hL x hdom ↦ ?_⟩
    have hdom₀ : ∀ s ∈ Set.Icc (0 : ℝ) L, (s, g₀ x) ∈ verticalFlowDomain α₀ := fun s hs ↦
      (verticalFlow_diffeo_equivariant g₀ hg₀p hg₀ω s x).1.mpr (hdom s hs)
    have hint_eq : (∫ s in (0 : ℝ)..L, (ψV ∘ g₀.symm) (verticalFlow α₀ s (g₀ x))) =
        ∫ s in (0 : ℝ)..L, ψV (verticalFlow α₁ s x) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [Function.comp_apply, (verticalFlow_diffeo_equivariant g₀ hg₀p hg₀ω s x).2,
          g₀.symm_apply_apply]
    rw [← hint_eq]
    exact hbd₀ L hL (g₀ x) hdom₀
  -- Step 2: Isolated chart balls around every point of `S₀`
  have hiso_ball : ∀ x : S₀, ∃ r : ℝ, 0 < r ∧
      Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      ((chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) r) ∩ Set.range p₀ ⊆ {x} := by
    intro x
    let S_other : Set S₀ := Set.range p₀ \ {x}
    have hSo_closed : IsClosed S_other := ((Set.finite_range p₀).sdiff).isClosed
    have hU_open : IsOpen ((chartAt ℂ x).source ∩ S_otherᶜ) :=
      (chartAt ℂ x).open_source.inter hSo_closed.isOpen_compl
    have hxU : x ∈ (chartAt ℂ x).source ∩ S_otherᶜ :=
      ⟨mem_chart_source ℂ x, fun h ↦ h.2 rfl⟩
    have hImg_open : IsOpen ((chartAt ℂ x) '' ((chartAt ℂ x).source ∩ S_otherᶜ)) :=
      (chartAt ℂ x).isOpen_image_of_subset_source hU_open Set.inter_subset_left
    have hxImg : chartAt ℂ x x ∈ (chartAt ℂ x) '' ((chartAt ℂ x).source ∩ S_otherᶜ) :=
      ⟨x, hxU, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hImg_open _ hxImg
    refine ⟨r, hr_pos, fun w hw ↦ ?_, fun y ⟨⟨w, hw, hweq⟩, hy_range⟩ ↦ ?_⟩
    · obtain ⟨u, ⟨hu_src, _⟩, rfl⟩ := hr_sub hw
      exact (chartAt ℂ x).map_source hu_src
    · obtain ⟨u, ⟨hu_src, hu_not⟩, hu_eq⟩ := hr_sub hw
      have hyu : y = u := by rw [← hweq, ← hu_eq, (chartAt ℂ x).left_inv hu_src]
      rw [hyu] at hy_range ⊢
      by_contra hne
      exact hu_not ⟨hy_range, hne⟩
  choose r_iso hr_iso_pos hr_iso_tgt hr_iso_sing using hiso_ball
  -- Step 3: Small endpoint rays `σ₀` at `p₀ i₀` and `σ₁` at `p₀ i₁`
  obtain ⟨a₀, σ₀, V₀, T₀, ha₀_ball, ha₀_reg, hσ₀_ball, hV₀_open, hz₀V₀, hσ₀_bd⟩ :=
    exp_neg_delta_lt_of_small_radial hβ z₀ hWo hWrange hψV_cont hψH_cont
      hM_φ hM_H hM_V (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      hW_exact hC1_seg i₀ (hr_iso_pos (p₀ i₀)) (hr_iso_tgt (p₀ i₀)) (hr_iso_sing (p₀ i₀))
      (by linarith : 0 < ε / 4)
  obtain ⟨a₁, σ₁, V₁, T₁_end, ha₁_ball, ha₁_reg, hσ₁_ball, hV₁_open, hz₀V₁, hσ₁_bd⟩ :=
    exp_neg_delta_lt_of_small_radial hβ z₀ hWo hWrange hψV_cont hψH_cont
      hM_φ hM_H hM_V (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      hW_exact hC1_seg i₁ (hr_iso_pos (p₀ i₁)) (hr_iso_tgt (p₀ i₁)) (hr_iso_sing (p₀ i₁))
      (by linarith : 0 < ε / 4)
  -- Step 4: Partition `γ` into `N ≥ 2` chart balls and replace each piece by a regular path
  let B_iso : S₀ → Set S₀ := fun x ↦ (chartAt ℂ x).symm '' Metric.ball (chartAt ℂ x x) (r_iso x)
  have hB_open : ∀ x : S₀, IsOpen (B_iso x) := fun x ↦
    (chartAt ℂ x).symm.isOpen_image_of_subset_source Metric.isOpen_ball (hr_iso_tgt x)
  have hxB : ∀ x : S₀, x ∈ B_iso x := fun x ↦
    ⟨chartAt ℂ x x, Metric.mem_ball_self (hr_iso_pos x),
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
  obtain ⟨δ_leb, hδ_leb_pos, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := I)) (c := fun s : I ↦ γ ⁻¹' B_iso (γ s))
    (fun s ↦ (hB_open (γ s)).preimage γ.continuous)
    (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hxB (γ s)⟩)
  have h0_nhds : (γ ⁻¹' B_iso (p₀ i₀)) ∈ 𝓝 (0 : I) :=
    ((hB_open (p₀ i₀)).preimage γ.continuous).mem_nhds (by simpa [γ.source] using hxB (p₀ i₀))
  have h1_nhds : (γ ⁻¹' B_iso (p₀ i₁)) ∈ 𝓝 (1 : I) :=
    ((hB_open (p₀ i₁)).preimage γ.continuous).mem_nhds (by simpa [γ.target] using hxB (p₀ i₁))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp h0_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp h1_nhds
  let δ_all : ℝ := min δ_leb (min δ₀ δ₁)
  have hδ_all_pos : 0 < δ_all := lt_min hδ_leb_pos (lt_min hδ₀_pos hδ₁_pos)
  let N : ℕ := max 2 (Nat.ceil (2 / δ_all))
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hstep_lt : (1 : ℝ) / N < δ_all := by
    have h1 : 2 / δ_all ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h2 : 2 ≤ (N : ℝ) * δ_all := (div_le_iff₀ hδ_all_pos).mp h1
    rw [div_lt_iff₀ hN_pos]; linarith
  let γR : ℝ → S₀ := fun s ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hγR_cont : Continuous γR := γ.continuous.comp continuous_projIcc
  have hpiece_center : ∀ k : Fin N, ∃ x : S₀,
      (k.1 = 0 → x = p₀ i₀) ∧ (k.1 + 1 = N → x = p₀ i₁) ∧
      ∀ u : I, segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N) u ∈ B_iso x := by
    intro k
    have hk_le : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast k.2)
    have htk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_div_of_nonneg_right (by linarith) hN_pos.le).trans hk_le⟩
    have htu_in : ∀ u : I,
        (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N) ∈ Set.Icc (0 : ℝ) 1 :=
      fun u ↦ by
        have hinc : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
        have hlo : (k : ℝ) / N ≤
            (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N) := by
          nlinarith [u.2.1, u.2.2]
        have hhi : (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N) ≤
            ((k : ℝ) + 1) / N := by
          nlinarith [u.2.1, u.2.2]
        exact ⟨htk_mem.1.trans hlo, hhi.trans hk_le⟩
    by_cases hk0 : k.1 = 0
    · refine ⟨p₀ i₀, fun _ ↦ rfl, fun hlast ↦ by omega, fun u ↦ ?_⟩
      let t_u : ℝ := (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N)
      have hdist : dist (⟨t_u, htu_in u⟩ : I) 0 < δ₀ := by
        change |t_u - 0| < δ₀
        have htu_eq : t_u = (u : ℝ) * (1 / N) := by dsimp only [t_u]; simp [hk0]
        rw [sub_zero, htu_eq, abs_of_nonneg (mul_nonneg u.2.1 (one_div_pos.mpr hN_pos).le)]
        calc (u : ℝ) * (1 / N) ≤ 1 * (1 / N) :=
              mul_le_mul_of_nonneg_right u.2.2 (one_div_pos.mpr hN_pos).le
          _ = 1 / N := one_mul _
          _ < δ_all := hstep_lt
          _ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t_u = ⟨t_u, htu_in u⟩ :=
        Set.projIcc_of_mem zero_le_one (htu_in u)
      simpa [segmentPath_apply, γR, t_u, hproj] using hδ₀_sub hdist
    · by_cases hkN : k.1 + 1 = N
      · refine ⟨p₀ i₁, fun h0 ↦ (hk0 h0).elim, fun _ ↦ rfl, fun u ↦ ?_⟩
        let t_u : ℝ := (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N)
        have hdist : dist (⟨t_u, htu_in u⟩ : I) 1 < δ₁ := by
          change |t_u - 1| < δ₁
          have hlast_eq : (((k : ℝ) + 1) / N) = 1 := by
            rw [div_eq_one_iff_eq hN_pos.ne']; exact_mod_cast hkN
          have htu_eq : 1 - t_u = (1 - (u : ℝ)) * (1 / N) := by
            dsimp only [t_u]
            have hk_eq : (k : ℝ) / N = 1 - 1 / N := by
              linarith [show (k : ℝ) / N + 1 / N = 1 by rw [← add_div, hlast_eq]]
            rw [hlast_eq, hk_eq]; ring
          rw [abs_sub_comm, htu_eq,
            abs_of_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (one_div_pos.mpr hN_pos).le)]
          calc (1 - (u : ℝ)) * (1 / N) ≤ 1 * (1 / N) :=
                mul_le_mul_of_nonneg_right (by linarith [u.2.1]) (one_div_pos.mpr hN_pos).le
            _ = 1 / N := one_mul _
            _ < δ_all := hstep_lt
            _ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t_u = ⟨t_u, htu_in u⟩ :=
          Set.projIcc_of_mem zero_le_one (htu_in u)
        simpa [segmentPath_apply, γR, t_u, hproj] using hδ₁_sub hdist
      · let c_pt : I := ⟨(k : ℝ) / N, htk_mem⟩
        obtain ⟨s, hs⟩ := hleb c_pt (Set.mem_univ _)
        refine ⟨γ s, fun h0 ↦ (hk0 h0).elim, fun hl ↦ (hkN hl).elim, fun u ↦ ?_⟩
        let t_u : ℝ := (1 - (u : ℝ)) * ((k : ℝ) / N) + (u : ℝ) * (((k : ℝ) + 1) / N)
        have hdist : dist (⟨t_u, htu_in u⟩ : I) c_pt < δ_leb := by
          change |t_u - (k : ℝ) / N| < δ_leb
          have hdiff : t_u - (k : ℝ) / N = (u : ℝ) * (1 / N) := by dsimp only [t_u]; ring
          rw [hdiff, abs_of_nonneg (mul_nonneg u.2.1 (one_div_pos.mpr hN_pos).le)]
          calc (u : ℝ) * (1 / N) ≤ 1 * (1 / N) :=
                mul_le_mul_of_nonneg_right u.2.2 (one_div_pos.mpr hN_pos).le
            _ = 1 / N := one_mul _
            _ < δ_all := hstep_lt
            _ ≤ δ_leb := min_le_left _ _
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t_u = ⟨t_u, htu_in u⟩ :=
          Set.projIcc_of_mem zero_le_one (htu_in u)
        simpa [segmentPath_apply, γR, t_u, hproj] using hs hdist
  choose ctr hctr0 hctrN hpiece_in using hpiece_center
  -- Choose regular perturbations `q_k` and short connector paths `η_k : Path (γR (k/N)) q_k`
  have hvert : ∀ k : Fin (N + 1), ∃ (q : S₀) (ηp : Path (γR ((k : ℝ) / N)) q),
      (k.1 = 0 → q = p₀ i₀ ∧ ∀ s : I, ηp s = γR ((k : ℝ) / N)) ∧
      (k.1 = N → q = p₀ i₁ ∧ ∀ s : I, ηp s = γR ((k : ℝ) / N)) ∧
      (0 < k.1 → k.1 < N → q ∉ Set.range p₀) ∧
      (∀ (j : Fin N), j.1 = k.1 → ∀ s : I, ηp s ∈ B_iso (ctr j)) ∧
      (∀ (j : Fin N), j.1 + 1 = k.1 → ∀ s : I, ηp s ∈ B_iso (ctr j)) := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hγ0 : γR ((k : ℝ) / N) = p₀ i₀ := by
        simp [hk0, γR, Set.projIcc_left, γ.source]
      let ηp : Path (γR ((k : ℝ) / N)) (p₀ i₀) := (Path.refl (γR ((k : ℝ) / N))).cast rfl hγ0.symm
      refine ⟨p₀ i₀, ηp, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun hN_eq ↦ by omega,
        fun hpos _ ↦ by omega, fun j hj _ ↦ ?_, fun j hj _ ↦ by omega⟩
      have h0 := hpiece_in j 0
      simpa [ηp, segmentPath_apply, hj] using h0
    · by_cases hkN : k.1 = N
      · have hγN : γR ((k : ℝ) / N) = p₀ i₁ := by
          simp [hkN, γR, div_self hN_pos.ne', Set.projIcc_right, γ.target]
        let ηp : Path (γR ((k : ℝ) / N)) (p₀ i₁) :=
          (Path.refl (γR ((k : ℝ) / N))).cast rfl hγN.symm
        refine ⟨p₀ i₁, ηp, fun h0 ↦ (hk0 h0).elim, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩,
          fun _ hlt ↦ by omega, fun j hj _ ↦ by omega, fun j hj _ ↦ ?_⟩
        have h1 := hpiece_in j 1
        have harg : ((j : ℝ) + 1) / N = (k : ℝ) / N := by congr 1; exact_mod_cast hj
        simpa [ηp, segmentPath_apply, harg] using h1
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        have hk_lt : k.1 < N := by omega
        let j_prev : Fin N := ⟨k.1 - 1, by omega⟩
        let j_next : Fin N := ⟨k.1, hk_lt⟩
        have hmem_prev : γR ((k : ℝ) / N) ∈ B_iso (ctr j_prev) := by
          have h1 := hpiece_in j_prev 1
          have harg : ((j_prev : ℝ) + 1) / N = (k : ℝ) / N := by
            congr 1; dsimp only [j_prev]; exact_mod_cast Nat.sub_add_cancel hk_pos
          simpa [segmentPath_apply, harg] using h1
        have hmem_next : γR ((k : ℝ) / N) ∈ B_iso (ctr j_next) := by
          have h0 := hpiece_in j_next 0
          simpa [segmentPath_apply, j_next] using h0
        let x_k : S₀ := γR ((k : ℝ) / N)
        let c_k := chartAt ℂ x_k
        let O_k : Set S₀ := c_k.source ∩ (B_iso (ctr j_prev) ∩ B_iso (ctr j_next))
        have hOk_open : IsOpen O_k :=
          c_k.open_source.inter ((hB_open _).inter (hB_open _))
        have hxk_Ok : x_k ∈ O_k := ⟨mem_chart_source ℂ x_k, hmem_prev, hmem_next⟩
        have hImg_open : IsOpen (c_k '' O_k) :=
          c_k.isOpen_image_of_subset_source hOk_open Set.inter_subset_left
        obtain ⟨r_k, hr_k_pos, hr_k_sub⟩ := Metric.isOpen_iff.mp hImg_open (c_k x_k)
          ⟨x_k, hxk_Ok, rfl⟩
        have hball_tgt_k : Metric.ball (c_k x_k) r_k ⊆ c_k.target := fun w hw ↦ by
          obtain ⟨u, hu, rfl⟩ := hr_k_sub hw; exact c_k.map_source hu.1
        have hball_sub_k : c_k.symm '' Metric.ball (c_k x_k) r_k ⊆ O_k := by
          rintro y ⟨w, hw, rfl⟩
          obtain ⟨u, hu, rfl⟩ := hr_k_sub hw
          rwa [c_k.left_inv hu.1]
        obtain ⟨q, hq_ball, hq_reg⟩ := exists_notMem_range_of_isOpen (p₀ := p₀)
          (c_k.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_tgt_k)
          ⟨x_k, c_k x_k, Metric.mem_ball_self hr_k_pos, c_k.left_inv (mem_chart_source ℂ x_k)⟩
        obtain ⟨w_q, hw_q_ball, rfl⟩ := hq_ball
        let ηp : Path x_k (c_k.symm w_q) := {
          toFun := fun s ↦ c_k.symm ((1 - (s : ℝ)) • c_k x_k + (s : ℝ) • w_q)
          continuous_toFun := c_k.continuousOn_symm.comp_continuous (by fun_prop) fun s ↦
            hball_tgt_k ((convex_ball (c_k x_k) r_k) (Metric.mem_ball_self hr_k_pos) hw_q_ball
              (sub_nonneg.mpr s.2.2) s.2.1 (by ring))
          source' := by simp [c_k.left_inv (mem_chart_source ℂ x_k)]
          target' := by simp
        }
        have hη_in : ∀ s : I, ηp s ∈ O_k := fun s ↦
          hball_sub_k ⟨_, (convex_ball (c_k x_k) r_k) (Metric.mem_ball_self hr_k_pos) hw_q_ball
            (sub_nonneg.mpr s.2.2) s.2.1 (by ring), rfl⟩
        refine ⟨c_k.symm w_q, ηp, fun h0 ↦ (hk0 h0).elim, fun hN_eq ↦ (hkN hN_eq).elim,
          fun _ _ ↦ hq_reg, fun j hj s ↦ ?_, fun j hj s ↦ ?_⟩
        · have hj_eq : j = j_next := Fin.ext hj
          rw [hj_eq]; exact (hη_in s).2.2
        · have hj_eq : j = j_prev := Fin.ext (by dsimp only [j_prev]; omega)
          rw [hj_eq]; exact (hη_in s).2.1
  choose q_v η_v hq0 hqN hq_reg hη_next hη_prev using hvert
  -- Step 5: Replace each piece `k : Fin N` inside `B_iso (ctr k)` by a regular path `ρ_k`
  have hreg_piece : ∀ k : Fin N, ∃ (x_k y_k : S₀) (ρ_k : Path x_k y_k),
      (∀ s : I, ρ_k s ∉ Set.range p₀) ∧
      ∀ (g : C(S₀, S₀)),
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
          (segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g) -
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.castSucc)).map g) +
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.succ)).map g) =
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk ρ_k).map g) +
          (if k.1 = 0 then imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) else 0) +
          (if k.1 + 1 = N then
            -imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g) else 0) := by
    intro k
    let c_k := chartAt ℂ (ctr k)
    let w_k : ℂ := c_k (ctr k)
    let r_k : ℝ := r_iso (ctr k)
    have hball_k : Metric.ball w_k r_k ⊆ c_k.target := hr_iso_tgt (ctr k)
    let seg_k := segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N)
    have harg0 : γR ((k.castSucc : ℝ) / N) = γR ((k : ℝ) / N) := rfl
    have harg1 : γR ((k.succ : ℝ) / N) = γR (((k : ℝ) + 1) / N) := by
      simp [Nat.cast_succ]
    let ηL := (η_v k.castSucc).cast harg0.symm rfl
    let ηR := (η_v k.succ).cast harg1.symm rfl
    let piece_k : Path (q_v k.castSucc) (q_v k.succ) := ηL.symm.trans (seg_k.trans ηR)
    have hpiece_ball : ∀ s : I, piece_k s ∈ c_k.symm '' Metric.ball w_k r_k := fun s ↦ by
      dsimp only [piece_k]
      rw [Path.trans_apply]
      split_ifs
      · exact hη_next k.castSucc k rfl _
      · rw [Path.trans_apply]
        split_ifs
        · exact hpiece_in k _
        · exact hη_prev k.succ k rfl _
    have hpiece_diff : ∀ g : C(S₀, S₀),
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk seg_k).map g) -
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.castSucc)).map g) +
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.succ)).map g) =
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk piece_k).map g) := fun g ↦ by
      dsimp only [piece_k]
      rw [imPeriodDiff_map_trans, imPeriodDiff_map_symm, imPeriodDiff_map_trans,
        imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g ηL (η_v k.castSucc) (fun _ ↦ rfl),
        imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g ηR (η_v k.succ) (fun _ ↦ rfl)]
      ring
    have hlift_reg : ∀ {u_pt v_pt : S₀},
        u_pt ∈ c_k.symm '' Metric.ball w_k r_k → v_pt ∈ c_k.symm '' Metric.ball w_k r_k →
        u_pt ∉ Set.range p₀ → v_pt ∉ Set.range p₀ →
        ∃ ρ_k : Path u_pt v_pt,
          (∀ s : I, ρ_k s ∈ c_k.symm '' Metric.ball w_k r_k) ∧
          (∀ s : I, ρ_k s ∉ Set.range p₀) := by
      intro u_pt v_pt hu hv hu_reg hv_reg
      obtain ⟨u_c, hu_c, rfl⟩ := hu
      obtain ⟨v_c, hv_c, rfl⟩ := hv
      by_cases hctr_sing : ctr k ∈ Set.range p₀
      · have hu_ne : u_c ≠ w_k := fun heq ↦ hu_reg (by
          rw [heq]; simpa [w_k, c_k.left_inv (mem_chart_source ℂ (ctr k))] using hctr_sing)
        have hv_ne : v_c ≠ w_k := fun heq ↦ hv_reg (by
          rw [heq]; simpa [w_k, c_k.left_inv (mem_chart_source ℂ (ctr k))] using hctr_sing)
        obtain ⟨p_c, hp_c⟩ := exists_path_ball_diff_singleton hu_c hv_c hu_ne hv_ne
        refine ⟨{
          toFun := fun s ↦ c_k.symm (p_c s)
          continuous_toFun := c_k.continuousOn_symm.comp_continuous p_c.continuous
            fun s ↦ hball_k (hp_c s).1
          source' := by simp [p_c.source]
          target' := by simp [p_c.target]
        }, fun s ↦ ⟨p_c s, (hp_c s).1, rfl⟩, fun s hmem ↦ ?_⟩
        have heq := hr_iso_sing (ctr k) ⟨⟨p_c s, (hp_c s).1, rfl⟩, hmem⟩
        have hpc_eq : p_c s = w_k := by
          have := congrArg c_k heq
          rwa [c_k.right_inv (hball_k (hp_c s).1)] at this
        exact (hp_c s).2 hpc_eq
      · refine ⟨{
          toFun := fun s ↦ c_k.symm ((1 - (s : ℝ)) • u_c + (s : ℝ) • v_c)
          continuous_toFun := c_k.continuousOn_symm.comp_continuous (by fun_prop) fun s ↦
            hball_k ((convex_ball w_k r_k) hu_c hv_c (sub_nonneg.mpr s.2.2) s.2.1 (by ring))
          source' := by simp
          target' := by simp
        }, fun s ↦ ⟨_, (convex_ball w_k r_k) hu_c hv_c (sub_nonneg.mpr s.2.2) s.2.1 (by ring), rfl⟩,
        fun s hmem ↦ ?_⟩
        have heq := hr_iso_sing (ctr k)
          ⟨⟨_, (convex_ball w_k r_k) hu_c hv_c (sub_nonneg.mpr s.2.2) s.2.1 (by ring), rfl⟩, hmem⟩
        exact hctr_sing (heq ▸ hmem)
    have hq_left_in : q_v k.castSucc ∈ c_k.symm '' Metric.ball w_k r_k := by
      simpa [piece_k.source] using hpiece_ball 0
    have hq_right_in : q_v k.succ ∈ c_k.symm '' Metric.ball w_k r_k := by
      simpa [piece_k.target] using hpiece_ball 1
    by_cases hk0 : k.1 = 0
    · have h01 : 0 + 1 ≠ N := by omega
      have hctr_eq : ctr k = p₀ i₀ := hctr0 k hk0
      have hqL_eq : q_v k.castSucc = p₀ i₀ := (hq0 k.castSucc hk0).1
      have hqR_reg : q_v k.succ ∉ Set.range p₀ := hq_reg k.succ (by simp) (by simp; omega)
      have ha₀_in : a₀ ∈ c_k.symm '' Metric.ball w_k r_k := by
        simpa [c_k, w_k, r_k, hctr_eq] using ha₀_ball
      have hσ₀_in : ∀ s : I, σ₀ s ∈ c_k.symm '' Metric.ball w_k r_k := by
        simpa [c_k, w_k, r_k, hctr_eq] using hσ₀_ball
      obtain ⟨ρ_k, hρ_ball, hρ_reg⟩ := hlift_reg ha₀_in hq_right_in ha₀_reg hqR_reg
      refine ⟨a₀, q_v k.succ, ρ_k, hρ_reg, fun g ↦ ?_⟩
      simp only [hk0, h01, ↓reduceIte, add_zero]
      rw [hpiece_diff g]
      let comb : Path (q_v k.castSucc) (q_v k.succ) := (σ₀.cast hqL_eq rfl).trans ρ_k
      have hhom : piece_k.Homotopic comb := path_homotopic_of_mem_chart_ball c_k hball_k piece_k
        comb hpiece_ball fun s ↦ by
          dsimp only [comb]; rw [Path.trans_apply]; split_ifs
          · exact hσ₀_in _
          · exact hρ_ball _
      rw [imPeriodDiff_map_eq_of_homotopic α₁ α₂ g hhom, imPeriodDiff_map_trans,
        imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g (σ₀.cast hqL_eq rfl) σ₀ (fun _ ↦ rfl), add_comm]
    · by_cases hkN : k.1 + 1 = N
      · have hctr_eq : ctr k = p₀ i₁ := hctrN k hkN
        have hqR_eq : q_v k.succ = p₀ i₁ := (hqN k.succ hkN).1
        have hqL_reg : q_v k.castSucc ∉ Set.range p₀ :=
          hq_reg k.castSucc (Nat.pos_of_ne_zero hk0) k.2
        have ha₁_in : a₁ ∈ c_k.symm '' Metric.ball w_k r_k := by
          simpa [c_k, w_k, r_k, hctr_eq] using ha₁_ball
        have hσ₁_in : ∀ s : I, σ₁ s ∈ c_k.symm '' Metric.ball w_k r_k := by
          simpa [c_k, w_k, r_k, hctr_eq] using hσ₁_ball
        obtain ⟨ρ_k, hρ_ball, hρ_reg⟩ := hlift_reg hq_left_in ha₁_in hqL_reg ha₁_reg
        refine ⟨q_v k.castSucc, a₁, ρ_k, hρ_reg, fun g ↦ ?_⟩
        simp only [hk0, ↓reduceIte, hkN, add_zero]
        rw [hpiece_diff g]
        let comb : Path (q_v k.castSucc) (q_v k.succ) := ρ_k.trans (σ₁.symm.cast rfl hqR_eq)
        have hhom : piece_k.Homotopic comb := path_homotopic_of_mem_chart_ball c_k hball_k piece_k
          comb hpiece_ball fun s ↦ by
            dsimp only [comb]; rw [Path.trans_apply]; split_ifs
            · exact hρ_ball _
            · exact hσ₁_in _
        rw [imPeriodDiff_map_eq_of_homotopic α₁ α₂ g hhom, imPeriodDiff_map_trans,
          imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g (σ₁.symm.cast rfl hqR_eq) σ₁.symm (fun _ ↦ rfl),
          imPeriodDiff_map_symm]
      · have hqL_reg : q_v k.castSucc ∉ Set.range p₀ :=
          hq_reg k.castSucc (Nat.pos_of_ne_zero hk0) k.2
        have hqR_reg : q_v k.succ ∉ Set.range p₀ :=
          hq_reg k.succ (by simp) (by simp; omega)
        obtain ⟨ρ_k, hρ_ball, hρ_reg⟩ := hlift_reg hq_left_in hq_right_in hqL_reg hqR_reg
        refine ⟨q_v k.castSucc, q_v k.succ, ρ_k, hρ_reg, fun g ↦ ?_⟩
        simp only [hk0, ↓reduceIte, hkN, add_zero]
        rw [hpiece_diff g]
        exact imPeriodDiff_map_eq_of_homotopic α₁ α₂ g
          (path_homotopic_of_mem_chart_ball c_k hball_k piece_k ρ_k hpiece_ball hρ_ball)
  choose x_p y_p ρ_p hρ_p_reg hρ_p_eq using hreg_piece
  -- Step 6: Apply regular-path exponential decay to each `ρ_p k` with tolerance `ε / (2 * N)`
  have hdec_p : ∀ k : Fin N, ∃ (V_k : Set T) (T_k : ℝ), IsOpen V_k ∧ z₀ ∈ V_k ∧
      ∀ (t : ℝ), T_k ≤ t → ∀ z ∈ V_k,
      ∀ (α_def : TranslationStructure S₀ p₀ κ),
        α₀.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def →
      ∀ (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
        (∀ i : Fin m, h_t (p₀ i) = p₀ i) →
        (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          (β z).realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) = α_def.realCovector x v) →
      Real.exp (-t) *
        |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map
          ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)| < ε / (2 * N) := fun k ↦
    exp_neg_delta_lt_of_regular_path g₀ hg₀p hg₀ω hβ z₀ hψV_cont hψH_cont
      hM_φ hM_H hM_V (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      hC1_seg hψV_unif (ρ_p k) (hρ_p_reg k) (by positivity)
  choose V_p T_p hVp_open hz₀Vp hVp_bd using hdec_p
  let V : Set T := V₀ ∩ V₁ ∩ ⋂ k : Fin N, V_p k
  let T_final : ℝ := max T₀ (max T₁_end (Finset.univ.sup' ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ T_p))
  refine ⟨V, T_final, (hV₀_open.inter hV₁_open).inter (isOpen_iInter_of_finite hVp_open),
    ⟨⟨hz₀V₀, hz₀V₁⟩, Set.mem_iInter.mpr hz₀Vp⟩, ?_⟩
  intro t ht z hz α_def hdef h_t hh_tp hh_tω
  let f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀ := g₀.trans h_t
  obtain ⟨hfp, hfω⟩ := geodesic_pullback_comp g₀ hg₀p hg₀ω hdef h_t hh_tp hh_tω
  let g : C(S₀, S₀) := ⟨f.symm, f.symm.continuous⟩
  change Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk γ).map g)| < ε
  have hγ_eq : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk γ).map g) =
      imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (segmentPath hγR_cont 0 1)).map g) :=
    imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g γ (segmentPath hγR_cont 0 1) fun s ↦ by
      simp only [segmentPath_apply, γR, mul_zero, zero_add, mul_one,
        Set.projIcc_of_mem zero_le_one s.2]
  have hη0_zero : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v 0)).map g) = 0 := by
    rw [imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g (η_v 0)
        (Path.refl (γR ((((0 : Fin (N + 1)) : ℕ) : ℝ) / N))) (hq0 0 rfl).2,
      ← Path.Homotopic.Quotient.mk_map, Path.map_refl, Path.Homotopic.Quotient.mk_refl,
      imPeriodDiff_refl]
  have hηN_zero : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v (Fin.last N))).map g) =
      0 := by
    rw [imPeriodDiff_map_eq_of_apply_eq α₁ α₂ g (η_v (Fin.last N))
        (Path.refl (γR (((Fin.last N : ℕ) : ℝ) / N))) (hqN (Fin.last N) rfl).2,
      ← Path.Homotopic.Quotient.mk_map, Path.map_refl, Path.Homotopic.Quotient.mk_refl,
      imPeriodDiff_refl]
  have htele : (∑ k : Fin N,
      (imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.succ)).map g) -
       imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.castSucc)).map g))) = 0 := by
    let F : ℕ → ℝ := fun n ↦
      if hn : n < N + 1 then imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v ⟨n, hn⟩)).map g)
      else 0
    have hsum_eq' : (∑ k : Fin N,
        (imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.succ)).map g) -
         imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.castSucc)).map g))) =
        ∑ k ∈ Finset.range N, (F (k + 1) - F k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [F, Fin.succ, Fin.castSucc, k.2]; rfl
    rw [hsum_eq', Finset.sum_range_sub F N]
    simp only [F, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    exact sub_eq_zero.mpr (hηN_zero.trans hη0_zero.symm)
  have hsum_eq : imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk γ).map g) =
      (∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)) +
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) -
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g) := by
    rw [hγ_eq, imPeriodDiff_segmentPath_partition α₁ α₂ g hγR_cont hN1]
    have hadd_zero : (∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g)) =
      ∑ k : Fin N, (imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g) -
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.castSucc)).map g) +
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (η_v k.succ)).map g)) := by
      have hsub := congrArg (fun x ↦ (∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk
        (segmentPath hγR_cont ((k : ℝ) / N) (((k : ℝ) + 1) / N))).map g)) + x) htele.symm
      rw [add_zero, ← Finset.sum_add_distrib] at hsub
      exact hsub.trans (Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hadd_zero]
    simp_rw [hρ_p_eq _ g, Finset.sum_add_distrib]
    have hsum0 : (∑ k : Fin N, if k.1 = 0 then
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) else 0) =
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) := by
      rw [Finset.sum_eq_single (⟨0, hN1⟩ : Fin N)]
      · simp
      · intro k _ hk; simp [Fin.ext_iff.not.mp hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum1 : (∑ k : Fin N, if k.1 + 1 = N then
        -imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g) else 0) =
        -imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g) := by
      rw [Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)]
      · simp [Nat.sub_add_cancel hN1]
      · intro k _ hk
        have hne : k.1 + 1 ≠ N := fun heq ↦ hk (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum0, hsum1]
    ring
  rw [hsum_eq]
  have hbd0 : Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g)| <
      ε / 4 :=
    hσ₀_bd t ((le_max_left _ _).trans ht) z hz.1.1 f hfp hfω
  have hbd1 : Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g)| <
      ε / 4 :=
    hσ₁_bd t (((le_max_left _ _).trans (le_max_right _ _)).trans ht) z hz.1.2 f hfp hfω
  have hbd_p : ∀ k : Fin N,
      Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)| <
        ε / (2 * N) := fun k ↦
    hVp_bd k t
      (((Finset.le_sup' T_p (Finset.mem_univ k)).trans (le_max_right _ _)).trans
        (le_max_right _ _) |>.trans ht)
      z (Set.mem_iInter.mp hz.2 k) α_def hdef h_t hh_tp hh_tω
  have hbd_sum : Real.exp (-t) *
      |∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)| < ε / 2 := by
    calc Real.exp (-t) *
          |∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)|
        ≤ ∑ k : Fin N, Real.exp (-t) *
            |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)| := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ < ∑ _k : Fin N, (ε / (2 * N)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ fun k _ ↦ hbd_p k
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have htri : |(∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)) +
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) -
        imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g)| ≤
      |∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)| +
        |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g)| +
        |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc Real.exp (-t) *
        |(∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)) +
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g) -
          imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g)|
      ≤ Real.exp (-t) *
          |∑ k : Fin N, imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk (ρ_p k)).map g)| +
        Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₀).map g)| +
        Real.exp (-t) * |imPeriodDiff α₁ α₂ ((Path.Homotopic.Quotient.mk σ₁).map g)| := by
        have h1 := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-t)).le
        linarith
    _ < ε / 2 + ε / 4 + ε / 4 := add_lt_add (add_lt_add hbd_sum hbd0) hbd1
    _ = ε := by ring

end Dynamics

