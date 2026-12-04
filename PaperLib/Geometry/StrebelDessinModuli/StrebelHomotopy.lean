module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelCoverMap
public import PaperLib.Geometry.StrebelDessinModuli.StrebelBoundary

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Strebel Free Homotopy, Monodromy, and Circle Length Lower Bound

Connects two Jenkins--Strebel differentials `q₁, q₂` on the same pole set `(P, L)` via the
universal cover of the critical graph `D₁.critGraph`:

1. **Transition Derivatives and Pullback Coefficients**:
   proves that the transition map `D₁.ψ p ∘ D₂.φ p` at any pole `p ∈ P` has nonzero derivative at
   `0` whose product with the reverse transition derivative equals `1`, establishes analyticity of
   `(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ)` on `ball 0 1 \ {0}`, and computes
   its exact expression on ring domains `D₁.U p'` and regular critical charts `C`.
2. **Boundary Walk Lift**:
   lifts the closed boundary loop around pole `p` in `D₁.critGraph` to a continuous path
   `α₀ : Icc 0 (2π) → TreePt D₁.strebelMetricGraph v₀` with deck monodromy `W`.
3. **Three-Stage Free Homotopy and Circle Length Lower Bound (`strebel_circle_length_ge`)**:
   deforms the boundary loop through a small circle around `p` in `D₁.U p` to the retracted circle
   `θ ↦ D₁.retract (D₂.φ p (circleMap 0 r θ))`, applies `free_homotopy_monodromy` and
   `TreePt.walkLen_le_dist_deck`, bounds the derivative along every open edge of the tree, and
   applies `dist_le_integral_of_edge_bound` to deduce
   `L p ≤ ∫ θ in (-π)..π, r * √‖(q₁.pullback (D₂.φ p)).coeff refl (circleMap 0 r θ)‖`.

## Main declarations

* `TauCeti.RiemannSurface.differentiableAt_transition_zero`
* `TauCeti.RiemannSurface.deriv_transition_mul_eq_one`
* `TauCeti.RiemannSurface.deriv_transition_ne_zero`
* `TauCeti.RiemannSurface.coeff_pullback_comp_local`
* `TauCeti.RiemannSurface.coeff_pullback_φ_of_mem_U`
* `TauCeti.RiemannSurface.coeff_pullback_φ_of_mem_chart`
* `TauCeti.RiemannSurface.analyticAt_pullback_φ`
* `TauCeti.RiemannSurface.strebel_circle_length_ge`
-/

@[expose] public noncomputable section

open Filter Function IsManifold Metric OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### 1. Private Calculus and Analytic Helpers -/

private theorem hasDerivAt_comp_real {f : ℂ → ℂ} {f' : ℂ} {g : ℝ → ℂ} {g' : ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' (g θ)) (hg : HasDerivAt g g' θ) :
    HasDerivAt (fun t ↦ f (g t)) (g' * f') θ :=
  (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hg

private theorem hasDerivAt_re_comp {h : ℝ → ℂ} {h' : ℂ} {θ : ℝ} (hh : HasDerivAt h h' θ) :
    HasDerivAt (fun t ↦ (h t).re) h'.re θ :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hh

private theorem hasDerivAt_im_comp {h : ℝ → ℂ} {h' : ℂ} {θ : ℝ} (hh : HasDerivAt h h' θ) :
    HasDerivAt (fun t ↦ (h t).im) h'.im θ :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hh

private theorem norm_exp_I_mul_ofReal_h (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem exp_I_mul_two_pi_h : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private theorem sectorMap_zero_cases (j : Fin (0 + 2)) (w : ℂ) :
    sectorMap 0 j w = if j.1 = 0 then w else -w := by
  split_ifs with hj
  · have : j = ⟨0, by decide⟩ := Fin.ext hj
    rw [this]; exact sectorMap_zero_idx0 w
  · have hjlt : j.1 < 2 := j.isLt
    have h1 : j.1 = 1 := by omega
    have : j = ⟨1, by decide⟩ := Fin.ext h1
    rw [this]; exact sectorMap_zero_idx1 w

private theorem sectorMap_of_k_zero {k : ℕ} (hk : k = 0) (j : Fin (k + 2)) (w : ℂ) :
    sectorMap k j w = if j.1 = 0 then w else -w := by
  subst hk; exact sectorMap_zero_cases j w

private theorem extφ_criticalChart_circle_of_eq {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {p : P} {u : ℂ} (hu : ‖u‖ = 1) {x₀ : OnePoint ℂ} (C : CriticalChart D x₀)
    (heq : D.extφ p u = x₀) :
    ∃ (j : Fin (C.k + 2)) (ε : ℝ), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u ∧ 0 < ε ∧ ε < Real.pi / 2 ∧
      ∀ θ : ℝ, |θ| < ε →
        ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.ρ ∧
        D.extφ p (u * Complex.exp (Complex.I * (θ : ℂ))) =
          C.γ (sectorMap C.k j ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ)) := by
  subst heq
  exact D.extφ_criticalChart_circle p hu C

/-! ### 2. Transition Derivatives and Pullback Coefficient Formulas -/

/-- The transition map `D₁.ψ p ∘ D₂.φ p` between two Strebel atlases at a common pole `p` is
complex differentiable at `0`. -/
theorem differentiableAt_transition_zero {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L) (p : P) :
    DifferentiableAt ℂ (D₁.ψ p ∘ D₂.φ p) 0 := by
  have hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.φ p) 0 :=
    (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₁.ψ p) (D₂.φ p 0) := by
    rw [D₂.φ_zero p]
    exact (D₁.mdiff_ψ p).mdifferentiableAt ((D₁.isOpen_U p).mem_nhds (D₁.mem_U p))
  exact mdifferentiableAt_iff_differentiableAt.mp (hψ.comp 0 hφ)

/-- The derivatives at `0` of the mutual transition maps between two Strebel atlases at a common
pole `p` are reciprocals: `deriv (D₂.ψ p ∘ D₁.φ p) 0 * deriv (D₁.ψ p ∘ D₂.φ p) 0 = 1`. -/
theorem deriv_transition_mul_eq_one {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L) (p : P) :
    deriv (D₂.ψ p ∘ D₁.φ p) 0 * deriv (D₁.ψ p ∘ D₂.φ p) 0 = 1 := by
  let h₁₂ : ℂ → ℂ := D₁.ψ p ∘ D₂.φ p
  let h₂₁ : ℂ → ℂ := D₂.ψ p ∘ D₁.φ p
  have h₁₂_da : DifferentiableAt ℂ h₁₂ 0 := differentiableAt_transition_zero D₁ D₂ p
  have h₂₁_da : DifferentiableAt ℂ h₂₁ 0 := differentiableAt_transition_zero D₂ D₁ p
  have h₁₂_zero : h₁₂ 0 = 0 := by simp [h₁₂, D₂.φ_zero p]
  have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p) :=
    (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball (D₁.isOpen_U p)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p :=
    ⟨mem_ball_self one_pos, by simp [D₂.φ_zero p, D₁.mem_U p]⟩
  have hev : (h₂₁ ∘ h₁₂) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [hU_open.mem_nhds h0_mem] with z hz
    simp only [comp_apply, id_eq, h₂₁, h₁₂, D₁.rightInvOn p hz.2, D₂.leftInvOn p hz.1]
  have hchain : deriv (h₂₁ ∘ h₁₂) 0 = deriv h₂₁ 0 * deriv h₁₂ 0 := by
    have hcomp := (h₁₂_zero ▸ h₂₁_da).hasDerivAt.comp 0 h₁₂_da.hasDerivAt
    simpa only [h₁₂_zero] using hcomp.deriv
  rw [← hchain, hev.deriv_eq, deriv_id]

/-- The transition map `D₁.ψ p ∘ D₂.φ p` has nonzero derivative at `0`. -/
theorem deriv_transition_ne_zero {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L) (p : P) :
    deriv (D₁.ψ p ∘ D₂.φ p) 0 ≠ 0 := by
  intro h0
  have h := deriv_transition_mul_eq_one D₁ D₂ p
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- Local pullback chain rule in `OpenPartialHomeomorph.refl ℂ` coordinates: if `φ =ᶠ[𝓝 z] γ ∘ F`
with `γ` holomorphic at `F z` and `F` complex differentiable at `z`, then
`(q.pullback φ).coeff refl z = (q.pullback γ).coeff refl (F z) * (deriv F z) ^ 2`. -/
theorem coeff_pullback_comp_local (q : QuadraticDifferential (OnePoint ℂ))
    {φ γ : ℂ → OnePoint ℂ} {F : ℂ → ℂ} {z : ℂ}
    (hev : φ =ᶠ[𝓝 z] γ ∘ F)
    (hγ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) γ (F z))
    (hF : DifferentiableAt ℂ F z) :
    (q.pullback φ).coeff (OpenPartialHomeomorph.refl ℂ) z =
      (q.pullback γ).coeff (OpenPartialHomeomorph.refl ℂ) (F z) * (deriv F z) ^ 2 := by
  have hF_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z := mdifferentiableAt_iff_differentiableAt.mpr hF
  have hφ_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z :=
    (hγ.comp z hF_m).congr_of_eventuallyEq hev
  have hval : φ z = γ (F z) := hev.self_of_nhds
  let d := chartAt ℂ (φ z)
  have hd_atlas : d ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := chart_mem_maximalAtlas (φ z)
  have hφ_src : φ z ∈ d.source := mem_chart_source ℂ (φ z)
  have hγ_src : γ (F z) ∈ d.source := hval ▸ hφ_src
  have hpb1 := q.coeff_pullback (φ := φ) (x := z) (e := OpenPartialHomeomorph.refl ℂ) (d := d)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) z) hd_atlas (mem_univ z) hφ_src hφ_m
  have hpb2 := q.coeff_pullback (φ := γ) (x := F z) (e := OpenPartialHomeomorph.refl ℂ) (d := d)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (F z)) hd_atlas (mem_univ (F z)) hγ_src hγ
  have hrefl : (OpenPartialHomeomorph.refl ℂ : ℂ → ℂ) = id := rfl
  simp only [OpenPartialHomeomorph.refl_symm, hrefl, id_eq, Function.comp_id] at hpb1 hpb2
  have hd_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d (γ (F z)) :=
    mdifferentiableAt_of_mem_maximalAtlas hd_atlas hγ_src
  have hdγ_da : DifferentiableAt ℂ (d ∘ γ) (F z) :=
    mdifferentiableAt_iff_differentiableAt.mp (hd_m.comp (F z) hγ)
  have hev_d : (d ∘ φ) =ᶠ[𝓝 z] ((d ∘ γ) ∘ F) := hev.mono fun w hw ↦ by
    simp only [comp_apply, hw]
  have hderiv : deriv (d ∘ φ) z = deriv (d ∘ γ) (F z) * deriv F z := by
    rw [hev_d.deriv_eq]
    exact (hdγ_da.hasDerivAt.comp z hF.hasDerivAt).deriv
  rw [hpb1, hpb2, hval, hderiv]
  ring

/-- Exact formula for `(q₁.pullback (D₂.φ p)).coeff refl z` whenever `D₂.φ p z ∈ D₁.U p'`. -/
theorem coeff_pullback_φ_of_mem_U {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (p p' : P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) (hU : D₂.φ p z ∈ D₁.U p') :
    (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
      -(((L p'.1 : ℂ) / (2 * Real.pi)) ^ 2) *
        (deriv (D₁.ψ p' ∘ D₂.φ p) z) ^ 2 / (D₁.ψ p' (D₂.φ p z)) ^ 2 := by
  let F : ℂ → ℂ := D₁.ψ p' ∘ D₂.φ p
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p') :=
    (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball (D₁.isOpen_U p')
  have hev : D₂.φ p =ᶠ[𝓝 z] D₁.φ p' ∘ F := by
    filter_upwards [hopen.mem_nhds ⟨hz.1, hU⟩] with w hw
    exact (D₁.rightInvOn p' hw.2).symm
  have hFz_ball : F z ∈ ball (0 : ℂ) 1 := D₁.mapsTo_ψ p' hU
  have hφ_ne_p : D₂.φ p z ≠ p.1 := fun h ↦ hz.2 (by
    have := D₂.leftInvOn p hz.1
    rw [h, D₂.ψ_pole p] at this; exact this.symm)
  have hφ_notP : D₂.φ p z ∉ P := D₂.notMem_P_of_mem_U_ne (D₂.mapsTo_φ p hz.1) hφ_ne_p
  have hFz_ne : F z ≠ 0 := fun h0 ↦ hφ_notP (by
    have := (D₁.ψ_eq_zero_iff hU).mp h0
    rw [this]; exact p'.2)
  have hγ_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₁.φ p') (F z) :=
    (D₁.mdiff_φ p').mdifferentiableAt (isOpen_ball.mem_nhds hFz_ball)
  have hF_da : DifferentiableAt ℂ F z := by
    have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hz.1)
    have h2 := (D₁.mdiff_ψ p').mdifferentiableAt ((D₁.isOpen_U p').mem_nhds hU)
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp z h1)
  rw [coeff_pullback_comp_local q₁ hev hγ_m hF_da,
    D₁.coeff_pullback_φ p' (F z) ⟨hFz_ball, hFz_ne⟩]
  simp only [F, comp_apply]
  ring

/-- Exact formula for `(q₁.pullback (D₂.φ p)).coeff refl z` whenever `D₂.φ p z` lies in a regular
`CriticalChart` (`C.k = 0`) of `D₁`. -/
theorem coeff_pullback_φ_of_mem_chart {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (p : P) {x₀ : OnePoint ℂ} (C : CriticalChart D₁ x₀) (hk0 : C.k = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) (hV : D₂.φ p z ∈ C.V) :
    (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
      (deriv (C.ζInv ∘ D₂.φ p) z) ^ 2 := by
  let H : ℂ → ℂ := C.ζInv ∘ D₂.φ p
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' C.V) :=
    (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball C.isOpen_V
  have hev : D₂.φ p =ᶠ[𝓝 z] C.γ ∘ H := by
    filter_upwards [hopen.mem_nhds ⟨hz.1, hV⟩] with w hw
    exact (C.rightInvOn hw.2).symm
  have hHz_ball : H z ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hV
  have hγ_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.γ (H z) :=
    C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds hHz_ball)
  have hH_da : DifferentiableAt ℂ H z := by
    have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hz.1)
    have h2 := C.mdiff_inv.mdifferentiableAt (C.isOpen_V.mem_nhds hV)
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp z h1)
  rw [coeff_pullback_comp_local q₁ hev hγ_m hH_da, C.coeff_pullback_γ (H z) hHz_ball, hk0,
    pow_zero, one_mul]

/-- The pulled-back coefficient `z ↦ (q₁.pullback (D₂.φ p)).coeff refl z` is complex analytic at
every point of the punctured unit disc `ball 0 1 \ {0}`. -/
theorem analyticAt_pullback_φ {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (p : P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    AnalyticAt ℂ (fun w ↦ (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) w) z := by
  have hφ_ne_p : D₂.φ p z ≠ p.1 := fun h ↦ hz.2 (by
    have := D₂.leftInvOn p hz.1
    rw [h, D₂.ψ_pole p] at this; exact this.symm)
  have hφ_notP : D₂.φ p z ∉ P := D₂.notMem_P_of_mem_U_ne (D₂.mapsTo_φ p hz.1) hφ_ne_p
  have hhol : q₁.HolomorphicAt (D₂.φ p z) := D₁.isStrebel.holomorphicAt_of_notMem hφ_notP
  have hana_q : AnalyticAt ℂ (q₁.coeff (chartAt ℂ (D₂.φ p z))) (chartAt ℂ (D₂.φ p z) (D₂.φ p z)) :=
    (QuadraticDifferential.holomorphicAt_def q₁ (D₂.φ p z)).mp hhol
  have hmd_ev : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.φ p) w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz.1) fun w hw ↦
      (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw)
  have hev := q₁.coeff_pullback_eventuallyEq hmd_ev
  change ((q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ)) =ᶠ[𝓝 z]
    (q₁.coeff (chartAt ℂ (D₂.φ p z)) ∘ (chartAt ℂ (D₂.φ p z) ∘ D₂.φ p)) *
      (deriv (chartAt ℂ (D₂.φ p z) ∘ D₂.φ p)) ^ 2 at hev
  let d := chartAt ℂ (D₂.φ p z)
  let g : ℂ → ℂ := d ∘ D₂.φ p
  have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' d.source) :=
    (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball d.open_source
  have hzU : z ∈ ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' d.source := ⟨hz.1, mem_chart_source ℂ (D₂.φ p z)⟩
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' d.source) := fun w hw ↦ by
    have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw.1)
    have h2 := mdifferentiableAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (D₂.φ p z)) hw.2
    exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
  have hg_ana : AnalyticAt ℂ g z := hg_diff.analyticAt (hU_open.mem_nhds hzU)
  have hana_q' : AnalyticAt ℂ (q₁.coeff d) (g z) := hana_q
  have hprod : AnalyticAt ℂ ((q₁.coeff d ∘ g) * (deriv g) ^ 2) z :=
    (hana_q'.comp hg_ana).mul (hg_ana.deriv.pow 2)
  exact hprod.congr hev.symm

/-! ### 3. Boundary Walk Lift in the Universal Cover Tree -/

private theorem exists_boundary_walk_lift {q₁ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (hcard : 3 ≤ P.card) (p : P) :
    ∃ (e₀ : StrebelDart D₁) (W : List (StrebelDart D₁))
      (hW_w : D₁.strebelMetricGraph.IsWalkFrom (D₁.dartSrc e₀) W)
      (hW_c : D₁.strebelMetricGraph.walkTgt (D₁.dartSrc e₀) W = D₁.dartSrc e₀)
      (α₀ : ℝ → TreePt D₁.strebelMetricGraph (D₁.dartSrc e₀)),
      e₀.1 = p ∧ W ≠ [] ∧ D₁.strebelMetricGraph.walkLen W = L p.1 ∧
      D₁.strebelMetricGraph.IsReduced (W ++ W) ∧
      ContinuousOn α₀ (Icc 0 (2 * Real.pi)) ∧
      α₀ 0 = TreePt.vtx (ReducedWalk.nil D₁.strebelMetricGraph (D₁.dartSrc e₀)) ∧
      α₀ (2 * Real.pi) =
        (TreePt.vtx (ReducedWalk.nil D₁.strebelMetricGraph (D₁.dartSrc e₀))).deckAct W hW_w hW_c ∧
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (D₁.treeProj (D₁.dartSrc e₀) (α₀ θ)).1 =
          D₁.extφ p (e₀.2.1 * Complex.exp (Complex.I * (θ : ℂ))) := by
  obtain ⟨e₀, W, he₀_p, hW_ne, hW_w, hW_c, hW_len, hW_cyc, hW_get⟩ :=
    D₁.exists_boundaryWalk hcard p
  let G := D₁.strebelMetricGraph
  let v₀ : G.V := D₁.dartSrc e₀
  have hW_red : G.IsReduced W := G.isReduced_append_left hW_cyc
  let c_p : ℝ := L p.1 / (2 * Real.pi)
  have hcp_pos : 0 < c_p := div_pos (D₁.L_pos p) (by positivity)
  -- Prefix reduced walks `W.take k` for `k ≤ W.length`.
  have htake_walk : ∀ k ≤ W.length, G.IsWalkFrom v₀ (W.take k) := fun k _ ↦
    (G.isWalkFrom_append.mp (by rwa [List.take_append_drop])).1
  have htake_red : ∀ k ≤ W.length, G.IsReduced (W.take k) := fun k _ ↦
    G.isReduced_append_left (by rwa [List.take_append_drop])
  let pref (k : ℕ) (hk : k ≤ W.length) : ReducedWalk G v₀ :=
    ⟨W.take k, htake_walk k hk, htake_red k hk⟩
  have htake_len : ∀ k ≤ W.length, G.walkLen (W.take k) = c_p * D₁.orbitAngle e₀ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, D₁.orbitAngle_zero, mul_zero]
      exact G.walkLen_nil
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem hk, G.walkLen_append, ih (Nat.le_of_succ_le hk),
        MetricGraph.walkLen_cons, MetricGraph.walkLen_nil, add_zero, D₁.orbitAngle_succ, mul_add]
      congr 1
      change D₁.dartLen W[k] = c_p * D₁.dartDelta (D₁.nextDart^[k] e₀)
      rw [hW_get k hk]
      change L (D₁.nextDart^[k] e₀).1.1 / (2 * Real.pi) * D₁.dartDelta (D₁.nextDart^[k] e₀) = _
      rw [D₁.nextDart_iterate_fst e₀ k, he₀_p]
  have hang_end : D₁.orbitAngle e₀ W.length = 2 * Real.pi := by
    have h := htake_len W.length le_rfl
    rw [List.take_length, hW_len] at h
    have hL : L p.1 ≠ 0 := (D₁.L_pos p).ne'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only [c_p] at h
    have h1 : L p.1 * (2 * Real.pi) = L p.1 * D₁.orbitAngle e₀ W.length := by
      calc L p.1 * (2 * Real.pi)
          = L p.1 / (2 * Real.pi) * D₁.orbitAngle e₀ W.length * (2 * Real.pi) := by rw [← h]
        _ = L p.1 * D₁.orbitAngle e₀ W.length := by
            rw [mul_right_comm, div_mul_cancel₀ _ h2pi]
    exact (mul_left_cancel₀ hL h1).symm
  have hstep_pos : ∀ k (hk : k < W.length),
      D₁.orbitAngle e₀ k < D₁.orbitAngle e₀ (k + 1) := fun k _ ↦ by
    rw [D₁.orbitAngle_succ]; linarith [D₁.dartDelta_pos (D₁.nextDart^[k] e₀)]
  have hangle_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ W.length →
      D₁.orbitAngle e₀ a ≤ D₁.orbitAngle e₀ b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
          (hstep_pos b hb).le
  have hsrc_k : ∀ k (hk : k < W.length), G.src W[k] = (pref k hk.le).tgt := fun k hk ↦ by
    have hw := htake_walk (k + 1) hk
    rw [List.take_succ_eq_append_getElem hk, G.isWalkFrom_append] at hw
    rw [ReducedWalk.tgt_def]
    exact ((G.isWalkFrom_cons _ _ _).mp hw.2).1
  have hred_k : ∀ k (hk : k < W.length), G.IsReduced ((pref k hk.le).darts ++ [W[k]]) :=
    fun k hk ↦ by
      have hr := htake_red (k + 1) hk
      rwa [List.take_succ_eq_append_getElem hk] at hr
  have hsnoc_k : ∀ k (hk : k < W.length),
      (pref k hk.le).snoc W[k] (hsrc_k k hk) (hred_k k hk) = pref (k + 1) hk := fun k hk ↦ by
    apply ReducedWalk.ext
    rw [ReducedWalk.snoc_darts]
    exact (List.take_succ_eq_append_getElem hk).symm
  have hlen_k : ∀ k (hk : k < W.length),
      G.len W[k] = c_p * (D₁.orbitAngle e₀ (k + 1) - D₁.orbitAngle e₀ k) := fun k hk ↦ by
    change D₁.dartLen W[k] = _
    rw [hW_get k hk, D₁.orbitAngle_succ, add_sub_cancel_left]
    change L (D₁.nextDart^[k] e₀).1.1 / (2 * Real.pi) * D₁.dartDelta (D₁.nextDart^[k] e₀) = _
    rw [D₁.nextDart_iterate_fst e₀ k, he₀_p]
  -- Define each single-edge linear path `seg k` on `Icc (θ_k) (θ_{k+1})`.
  let seg (k : ℕ) (hk : k < W.length) (θ : ℝ) : TreePt G v₀ :=
    if h1 : θ ≤ D₁.orbitAngle e₀ k then TreePt.vtx (pref k hk.le)
    else if h2 : θ < D₁.orbitAngle e₀ (k + 1) then
      TreePt.edge (pref k hk.le) W[k] (hsrc_k k hk) (hred_k k hk)
        (c_p * (θ - D₁.orbitAngle e₀ k))
        (mul_pos hcp_pos (sub_pos.mpr (lt_of_not_ge h1)))
        (by rw [hlen_k k hk]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right h2 _) hcp_pos)
    else TreePt.vtx (pref (k + 1) hk)
  have hseg_left : ∀ k (hk : k < W.length),
      seg k hk (D₁.orbitAngle e₀ k) = TreePt.vtx (pref k hk.le) := fun k hk ↦ by
    simp only [seg, le_refl, ↓reduceDIte]
  have hseg_right : ∀ k (hk : k < W.length),
      seg k hk (D₁.orbitAngle e₀ (k + 1)) = TreePt.vtx (pref (k + 1) hk) := fun k hk ↦ by
    have hnot1 : ¬ D₁.orbitAngle e₀ (k + 1) ≤ D₁.orbitAngle e₀ k := not_le.mpr (hstep_pos k hk)
    simp only [seg, hnot1, lt_irrefl, ↓reduceDIte]
  have hseg_dist : ∀ k (hk : k < W.length),
      ∀ θ₁ ∈ Icc (D₁.orbitAngle e₀ k) (D₁.orbitAngle e₀ (k + 1)),
      ∀ θ₂ ∈ Icc (D₁.orbitAngle e₀ k) (D₁.orbitAngle e₀ (k + 1)),
      dist (seg k hk θ₁) (seg k hk θ₂) = c_p * |θ₁ - θ₂| := by
    intro k hk θ₁ hθ₁ θ₂ hθ₂
    have hlen := hlen_k k hk
    have hsn := hsnoc_k k hk
    by_cases h1a : θ₁ ≤ D₁.orbitAngle e₀ k
    · have h1eq : θ₁ = D₁.orbitAngle e₀ k := le_antisymm h1a hθ₁.1
      rw [h1eq, hseg_left k hk]
      by_cases h2a : θ₂ ≤ D₁.orbitAngle e₀ k
      · have h2eq : θ₂ = D₁.orbitAngle e₀ k := le_antisymm h2a hθ₂.1
        rw [h2eq, hseg_left k hk, dist_self, sub_self, abs_zero, mul_zero]
      · by_cases h2b : θ₂ < D₁.orbitAngle e₀ (k + 1)
        · simp only [seg, h2a, h2b, ↓reduceDIte]
          rw [dist_comm, TreePt.dist_edge_vtx_left, abs_of_nonpos (sub_nonpos.mpr hθ₂.1)]
          ring
        · have h2eq : θ₂ = D₁.orbitAngle e₀ (k + 1) := le_antisymm hθ₂.2 (not_lt.mp h2b)
          rw [h2eq, hseg_right k hk, ← hsn, TreePt.dist_vtx_vtx, ReducedWalk.vdist_snoc, hlen,
            abs_of_nonpos (sub_nonpos.mpr (hstep_pos k hk).le)]
          ring
    · by_cases h1b : θ₁ < D₁.orbitAngle e₀ (k + 1)
      · by_cases h2a : θ₂ ≤ D₁.orbitAngle e₀ k
        · have h2eq : θ₂ = D₁.orbitAngle e₀ k := le_antisymm h2a hθ₂.1
          rw [h2eq, hseg_left k hk]
          simp only [seg, h1a, h1b, ↓reduceDIte]
          rw [TreePt.dist_edge_vtx_left, abs_of_nonneg (sub_nonneg.mpr hθ₁.1)]
        · by_cases h2b : θ₂ < D₁.orbitAngle e₀ (k + 1)
          · simp only [seg, h1a, h1b, h2a, h2b, ↓reduceDIte]
            rw [TreePt.dist_edge_same,
              show c_p * (θ₁ - D₁.orbitAngle e₀ k) - c_p * (θ₂ - D₁.orbitAngle e₀ k) =
                c_p * (θ₁ - θ₂) by ring, abs_mul, abs_of_pos hcp_pos]
          · have h2eq : θ₂ = D₁.orbitAngle e₀ (k + 1) := le_antisymm hθ₂.2 (not_lt.mp h2b)
            rw [h2eq, hseg_right k hk, ← hsn]
            simp only [seg, h1a, h1b, ↓reduceDIte]
            rw [TreePt.dist_edge_vtx_right, hlen, abs_of_nonpos (sub_nonpos.mpr hθ₁.2)]
            ring
      · have h1eq : θ₁ = D₁.orbitAngle e₀ (k + 1) := le_antisymm hθ₁.2 (not_lt.mp h1b)
        rw [h1eq, hseg_right k hk]
        by_cases h2a : θ₂ ≤ D₁.orbitAngle e₀ k
        · have h2eq : θ₂ = D₁.orbitAngle e₀ k := le_antisymm h2a hθ₂.1
          rw [h2eq, hseg_left k hk, ← hsn, dist_comm, TreePt.dist_vtx_vtx,
            ReducedWalk.vdist_snoc, hlen, abs_of_nonneg (sub_nonneg.mpr (hstep_pos k hk).le)]
        · by_cases h2b : θ₂ < D₁.orbitAngle e₀ (k + 1)
          · rw [← hsn]
            simp only [seg, h2a, h2b, ↓reduceDIte]
            rw [dist_comm, TreePt.dist_edge_vtx_right, hlen,
              abs_of_nonneg (sub_nonneg.mpr hθ₂.2)]
            ring
          · have h2eq : θ₂ = D₁.orbitAngle e₀ (k + 1) := le_antisymm hθ₂.2 (not_lt.mp h2b)
            rw [h2eq, hseg_right k hk, dist_self, sub_self, abs_zero, mul_zero]
  have hseg_cont : ∀ k (hk : k < W.length),
      ContinuousOn (seg k hk) (Icc (D₁.orbitAngle e₀ k) (D₁.orbitAngle e₀ (k + 1))) := by
    intro k hk θ₀ hθ₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₀ (div_pos hε hcp_pos)))) ?_
    intro θ ⟨hθ_mem, hθ_ball⟩
    change dist (seg k hk θ) (seg k hk θ₀) < ε
    rw [hseg_dist k hk θ hθ_mem θ₀ hθ₀]
    rw [Metric.mem_ball, Real.dist_eq] at hθ_ball
    calc c_p * |θ - θ₀| < c_p * (ε / c_p) := mul_lt_mul_of_pos_left hθ_ball hcp_pos
      _ = ε := mul_div_cancel₀ ε hcp_pos.ne'
  have hseg_proj : ∀ k (hk : k < W.length),
      ∀ θ ∈ Icc (D₁.orbitAngle e₀ k) (D₁.orbitAngle e₀ (k + 1)),
      (D₁.treeProj v₀ (seg k hk θ)).1 =
        D₁.extφ p (e₀.2.1 * Complex.exp (Complex.I * (θ : ℂ))) := by
    intro k hk θ hθ
    have hfst : W[k].1 = p := by rw [hW_get k hk, D₁.nextDart_iterate_fst, he₀_p]
    have hsnd : W[k].2.1 = e₀.2.1 * Complex.exp (Complex.I * (D₁.orbitAngle e₀ k : ℂ)) := by
      rw [hW_get k hk, D₁.nextDart_iterate_snd]
    simp only [seg]
    split_ifs with h1 h2
    · have hθeq : θ = D₁.orbitAngle e₀ k := le_antisymm h1 hθ.1
      rw [D₁.treeProj_vtx, ← hsrc_k k hk]
      change D₁.extφ W[k].1 W[k].2.1 = _
      rw [hsnd, hfst, hθeq]
    · rw [D₁.treeProj_edge]
      change D₁.extφ W[k].1
        (W[k].2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L W[k].1.1 *
          (c_p * (θ - D₁.orbitAngle e₀ k)) : ℝ) : ℂ))) = _
      have harg : W[k].2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L W[k].1.1 *
          (c_p * (θ - D₁.orbitAngle e₀ k)) : ℝ) : ℂ)) =
          e₀.2.1 * Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [hsnd, hfst, mul_assoc, ← Complex.exp_add]
        have hL : L p.1 ≠ 0 := (D₁.L_pos p).ne'
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hcancel : 2 * Real.pi / L p.1 * (c_p * (θ - D₁.orbitAngle e₀ k)) =
            θ - D₁.orbitAngle e₀ k := by dsimp only [c_p]; field_simp
        rw [hcancel]
        congr 2; push_cast; ring
      rw [harg, hfst]
    · have hθeq : θ = D₁.orbitAngle e₀ (k + 1) := le_antisymm hθ.2 (not_lt.mp h2)
      rw [D₁.treeProj_vtx, ← hsnoc_k k hk, ReducedWalk.snoc_tgt]
      have htgt : G.tgt W[k] = D₁.dartSrc (D₁.nextDart^[k + 1] e₀) := by
        rw [hW_get k hk, Function.iterate_succ_apply']; rfl
      rw [htgt]
      change D₁.extφ (D₁.nextDart^[k + 1] e₀).1 (D₁.nextDart^[k + 1] e₀).2.1 = _
      rw [D₁.nextDart_iterate_snd, D₁.nextDart_iterate_fst, hθeq]
      exact congrArg (fun q ↦ D₁.extφ q _) he₀_p
  -- Glue the segments `seg 0, ..., seg (n - 1)` by induction on `n ≤ W.length`.
  have hglue : ∀ (n : ℕ) (hn : n ≤ W.length), ∃ f : ℝ → TreePt G v₀,
      ContinuousOn f (Icc 0 (D₁.orbitAngle e₀ n)) ∧
      f 0 = TreePt.vtx (ReducedWalk.nil G v₀) ∧
      f (D₁.orbitAngle e₀ n) = TreePt.vtx (pref n hn) ∧
      ∀ θ ∈ Icc 0 (D₁.orbitAngle e₀ n),
        (D₁.treeProj v₀ (f θ)).1 =
          D₁.extφ p (e₀.2.1 * Complex.exp (Complex.I * (θ : ℂ))) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun _ ↦ TreePt.vtx (ReducedWalk.nil G v₀), continuousOn_const, rfl, ?_, ?_⟩
      · exact congrArg TreePt.vtx (ReducedWalk.ext (ReducedWalk.nil_darts G v₀))
      · intro θ hθ
        rw [D₁.orbitAngle_zero] at hθ
        have hθ0 : θ = 0 := le_antisymm hθ.2 hθ.1
        rw [hθ0, D₁.treeProj_vtx, ReducedWalk.tgt_def, ReducedWalk.nil_darts,
          MetricGraph.walkTgt_nil]
        change D₁.extφ e₀.1 e₀.2.1 = D₁.extφ p (e₀.2.1 * Complex.exp (Complex.I * (0 : ℂ)))
        simp only [mul_zero, Complex.exp_zero, mul_one]
        exact congrArg (fun q ↦ D₁.extφ q _) he₀_p
    | succ n ih =>
      obtain ⟨f, hf_cont, hf0, hfn, hf_proj⟩ := ih (Nat.le_of_succ_le hn)
      let f' : ℝ → TreePt G v₀ := fun θ ↦
        if θ ≤ D₁.orbitAngle e₀ n then f θ else seg n hn θ
      have h0_le_n : 0 ≤ D₁.orbitAngle e₀ n := by
        simpa [D₁.orbitAngle_zero] using hangle_mono (Nat.zero_le n) (Nat.le_of_succ_le hn)
      have hn_lt : D₁.orbitAngle e₀ n < D₁.orbitAngle e₀ (n + 1) := hstep_pos n hn
      have h_eq_left : EqOn f' f (Icc 0 (D₁.orbitAngle e₀ n)) := fun θ hθ ↦ by
        simp only [f', hθ.2, ↓reduceIte]
      have h_eq_right : EqOn f' (seg n hn) (Icc (D₁.orbitAngle e₀ n) (D₁.orbitAngle e₀ (n + 1))) :=
        fun θ hθ ↦ by
          by_cases hle : θ ≤ D₁.orbitAngle e₀ n
          · have heq : θ = D₁.orbitAngle e₀ n := le_antisymm hle hθ.1
            rw [heq]
            simp only [f', le_refl, ↓reduceIte, hfn, hseg_left n hn]
          · simp only [f', hle, ↓reduceIte]
      have hunion : Icc (0 : ℝ) (D₁.orbitAngle e₀ (n + 1)) =
          Icc 0 (D₁.orbitAngle e₀ n) ∪ Icc (D₁.orbitAngle e₀ n) (D₁.orbitAngle e₀ (n + 1)) :=
        (Icc_union_Icc_eq_Icc h0_le_n hn_lt.le).symm
      have hf'_cont : ContinuousOn f' (Icc 0 (D₁.orbitAngle e₀ (n + 1))) := by
        rw [hunion]
        exact ContinuousOn.union_of_isClosed (hf_cont.congr h_eq_left)
          ((hseg_cont n hn).congr h_eq_right) isClosed_Icc isClosed_Icc
      refine ⟨f', hf'_cont, ?_, ?_, ?_⟩
      · simp only [f', h0_le_n, ↓reduceIte, hf0]
      · have hnot : ¬ D₁.orbitAngle e₀ (n + 1) ≤ D₁.orbitAngle e₀ n := not_le.mpr hn_lt
        simp only [f', hnot, ↓reduceIte, hseg_right n hn]
      · intro θ hθ
        by_cases hle : θ ≤ D₁.orbitAngle e₀ n
        · rw [h_eq_left ⟨hθ.1, hle⟩]
          exact hf_proj θ ⟨hθ.1, hle⟩
        · rw [h_eq_right ⟨(not_le.mp hle).le, hθ.2⟩]
          exact hseg_proj n hn θ ⟨(not_le.mp hle).le, hθ.2⟩
  obtain ⟨α₀, hα₀_cont, hα₀_0, hα₀_end, hα₀_proj⟩ := hglue W.length le_rfl
  rw [hang_end] at hα₀_cont hα₀_end hα₀_proj
  have hdeck : TreePt.vtx (pref W.length le_rfl) =
      (TreePt.vtx (ReducedWalk.nil G v₀)).deckAct W hW_w hW_c := by
    have h := TreePt.deckAct_vtx_nil (G := G) (v₀ := v₀) W hW_w hW_c hW_red
    rw [h]
    congr 1; apply ReducedWalk.ext; exact List.take_length
  exact ⟨e₀, W, hW_w, hW_c, α₀, he₀_p, hW_ne, hW_len, hW_cyc, hα₀_cont, hα₀_0,
    hα₀_end.trans hdeck, hα₀_proj⟩

/-! ### 4. Three-Stage Free Homotopy and Monodromy Lower Bound -/

private theorem exists_circle_lift_with_monodromy {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (hcard : 3 ≤ P.card) (p : P) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (v₀ : D₁.strebelMetricGraph.V)
      (βLift : ℝ → TreePt D₁.strebelMetricGraph v₀),
      ContinuousOn βLift (Icc 0 (2 * Real.pi)) ∧
      (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (D₁.treeProj v₀ (βLift θ)).1 = D₁.retract (D₂.φ p (circleMap 0 r θ))) ∧
      L p.1 ≤ dist (βLift 0) (βLift (2 * Real.pi)) := by
  obtain ⟨e₀, W, hW_w, hW_c, α₀, he₀_p, hW_ne, hW_len, hW_cyc, hα₀_cont, hα₀_0,
    hα₀_end, hα₀_proj⟩ := exists_boundary_walk_lift D₁ hcard p
  let G := D₁.strebelMetricGraph
  let v₀ : G.V := D₁.dartSrc e₀
  let h : ℂ → ℂ := D₁.ψ p ∘ D₂.φ p
  let c : ℂ := deriv h 0
  have hc_ne : c ≠ 0 := deriv_transition_ne_zero D₁ D₂ p
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hh_da : DifferentiableAt ℂ h 0 := differentiableAt_transition_zero D₁ D₂ p
  have hh_0 : h 0 = 0 := by simp [h, D₂.φ_zero p]
  -- Choose a small radius `r₀ ∈ (0, r)` where `D₂.φ p '' closedBall 0 r₀ ⊆ D₁.U p` and
  -- `‖h z - c * z‖ ≤ (‖c‖ / 2) * ‖z‖`.
  have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p) :=
    (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball (D₁.isOpen_U p)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open 0
    ⟨mem_ball_self one_pos, by simp [D₂.φ_zero p, D₁.mem_U p]⟩
  have hlittle := hasDerivAt_iff_isLittleO.mp hh_da.hasDerivAt
  have hbound_ev := (Asymptotics.isLittleO_iff.mp hlittle) (half_pos hc_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hbound_ev
  let r₀ : ℝ := min (r / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr0) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hr₀_lt_r : r₀ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
  have hr₀_lt_δ₁ : r₀ < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hr₀_lt_δ₂ : r₀ < δ₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₂_pos)
  have hr₀_U : ∀ z : ℂ, ‖z‖ ≤ r₀ → z ∈ ball (0 : ℂ) 1 ∧ D₂.φ p z ∈ D₁.U p := fun z hz ↦
    hδ₁_sub (by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hr₀_lt_δ₁)
  have hr₀_est : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖h z - c * z‖ ≤ (‖c‖ / 2) * ‖z‖ := fun z hz ↦ by
    have hmem : z ∈ ball (0 : ℂ) δ₂ := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hr₀_lt_δ₂
    have h1 := hδ₂_sub hmem
    change ‖h z - h 0 - (z - 0) • c‖ ≤ (‖c‖ / 2) * ‖z - 0‖ at h1
    simpa only [hh_0, sub_zero, smul_eq_mul, mul_comm z c] using h1
  -- Alignment angle `α_rot` rotating `e₀.2.1` to `c / ‖c‖`.
  let u_c : ℂ := c / (‖c‖ : ℂ)
  have hu_c_norm : ‖u_c‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
  have he₀_norm : ‖e₀.2.1‖ = 1 := e₀.2.2.1
  let α_rot : ℝ := Complex.arg (u_c / e₀.2.1)
  have hrot : e₀.2.1 * Complex.exp (Complex.I * (α_rot : ℂ)) = u_c := by
    have hratio_norm : ‖u_c / e₀.2.1‖ = 1 := by rw [norm_div, hu_c_norm, he₀_norm, div_one]
    have h1 := Complex.norm_mul_exp_arg_mul_I (u_c / e₀.2.1)
    rw [hratio_norm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h1
    have he0_ne : e₀.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
    rw [show Complex.I * (α_rot : ℂ) = Complex.I * ((u_c / e₀.2.1).arg : ℂ) from rfl, h1,
      mul_div_cancel₀ _ he0_ne]
  -- Define the three homotopy stages as raw maps into `OnePoint ℂ`.
  let uLin : ℝ × ℝ → ℂ := fun x ↦
    let τ : ℝ := 3 * x.1 - 1
    let z : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ))
    ((1 - τ : ℝ) : ℂ) * (c * z) + (τ : ℂ) * h z
  have huLin_ne : ∀ s ∈ Icc ((1 : ℝ) / 3) (2 / 3), ∀ θ : ℝ, uLin (s, θ) ≠ 0 := by
    intro s hs θ
    let τ : ℝ := 3 * s - 1
    have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith [hs.1]
    have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith [hs.2]
    let z : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
        norm_exp_I_mul_ofReal_h, mul_one]
    have hrewrite : uLin (s, θ) = c * z + (τ : ℂ) * (h z - c * z) := by
      dsimp only [uLin, τ, z]; push_cast; ring
    have hlb : (‖c‖ / 2) * r₀ ≤ ‖uLin (s, θ)‖ := by
      rw [hrewrite]
      have htri := norm_sub_norm_le (c * z) (-((τ : ℂ) * (h z - c * z)))
      have h1 : ‖c * z‖ = ‖c‖ * r₀ := by rw [norm_mul, hz_norm]
      have h2 : ‖(τ : ℂ) * (h z - c * z)‖ = τ * ‖h z - c * z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
      rw [sub_neg_eq_add, norm_neg, h1, h2] at htri
      have hest := hr₀_est z hz_norm.le
      rw [hz_norm] at hest
      have hmul : τ * ‖h z - c * z‖ ≤ 1 * ((‖c‖ / 2) * r₀) :=
        mul_le_mul hτ1 hest (norm_nonneg _) zero_le_one
      linarith
    exact norm_ne_zero_iff.mp (by linarith [mul_pos (half_pos hc_pos) hr₀_pos])
  let H1 : ℝ × ℝ → OnePoint ℂ := fun x ↦
    D₁.extφ p (e₀.2.1 * Complex.exp (Complex.I * ((x.2 + 3 * x.1 * α_rot : ℝ) : ℂ)))
  let H2 : ℝ × ℝ → OnePoint ℂ := fun x ↦
    D₁.extφ p (uLin x / (‖uLin x‖ : ℂ))
  let H3 : ℝ × ℝ → OnePoint ℂ := fun x ↦
    let τ : ℝ := 3 * x.1 - 2
    let ρ : ℝ := (1 - τ) * r₀ + τ * r
    D₁.retract (D₂.φ p ((ρ : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ))))
  let Hraw : ℝ × ℝ → OnePoint ℂ := fun x ↦
    if x.1 ≤ 1 / 3 then H1 x else if x.1 ≤ 2 / 3 then H2 x else H3 x
  -- Matching at the seams `s = 1/3` and `s = 2/3`.
  have hseam12 : ∀ θ : ℝ, H1 (1 / 3, θ) = H2 (1 / 3, θ) := fun θ ↦ by
    dsimp only [H1, H2, uLin]
    have hτ : (3 * ((1 : ℝ) / 3) - 1) = 0 := by norm_num
    rw [hτ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    congr 1
    let z : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
        norm_exp_I_mul_ofReal_h, mul_one]
    have hnorm : ‖c * z‖ = ‖c‖ * r₀ := by rw [norm_mul, hz_norm]
    rw [hnorm, Complex.ofReal_mul]
    have h1 : c * z / ((‖c‖ : ℂ) * (r₀ : ℂ)) =
        u_c * Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp only [u_c, z]
      have hr0C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      have hcC : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hr0C, hcC]
    rw [h1, ← hrot, mul_assoc e₀.2.1, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hseam23 : ∀ θ : ℝ, H2 (2 / 3, θ) = H3 (2 / 3, θ) := fun θ ↦ by
    dsimp only [H2, H3, uLin]
    have hτ1 : (3 * ((2 : ℝ) / 3) - 1) = 1 := by norm_num
    have hτ2 : (3 * ((2 : ℝ) / 3) - 2) = 0 := by norm_num
    rw [hτ1, hτ2, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      sub_zero, one_mul, zero_mul, add_zero]
    let z : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
        norm_exp_I_mul_ofReal_h, mul_one]
    have hU := hr₀_U z hz_norm.le
    have hne : D₂.φ p z ≠ p.1 := fun h0 ↦ by
      have := D₂.leftInvOn p hU.1
      rw [h0, D₂.ψ_pole p] at this
      have hzn : ‖z‖ = 0 := by rw [← this, norm_zero]
      linarith [hz_norm]
    rw [D₁.retract_of_mem_U hU.2 hne]
    rfl
  -- Continuity of each stage on its closed sub-rectangle.
  have hH1_cont : ContinuousOn H1 (Icc 0 (1 / 3) ×ˢ Icc 0 (2 * Real.pi)) := by
    let g1 : ℝ × ℝ → ℂ := fun x ↦
      e₀.2.1 * Complex.exp (Complex.I * ((x.2 + 3 * x.1 * α_rot : ℝ) : ℂ))
    have hg1 : Continuous g1 :=
      continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.add ((continuous_const.mul continuous_fst).mul continuous_const)))).cexp)
    exact (D₁.continuousOn_extφ p).comp hg1.continuousOn fun x _ ↦ by
      rw [mem_closedBall_zero_iff]
      exact le_of_eq (by rw [norm_mul, he₀_norm, one_mul, norm_exp_I_mul_ofReal_h])
  have hH2_cont : ContinuousOn H2 (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) := by
    have hh_cont : ContinuousOn h (closedBall (0 : ℂ) r₀) := fun z hz ↦ by
      have hU := hr₀_U z (mem_closedBall_zero_iff.mp hz)
      have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hU.1)
      have h2 := (D₁.mdiff_ψ p).mdifferentiableAt ((D₁.isOpen_U p).mem_nhds hU.2)
      exact (h2.comp z h1).continuousAt.continuousWithinAt
    let zmap : ℝ × ℝ → ℂ := fun x ↦ (r₀ : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ))
    have hzmap_cont : Continuous zmap :=
      continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd)).cexp)
    have hzmap_maps : MapsTo zmap (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi))
        (closedBall (0 : ℂ) r₀) := fun x _ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₀_pos.le, norm_exp_I_mul_ofReal_h, mul_one]
    have huLin_cont : ContinuousOn uLin (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) := by
      have hτ_c : Continuous (fun x : ℝ × ℝ ↦ (3 * x.1 - 1 : ℝ)) :=
        (continuous_const.mul continuous_fst).sub continuous_const
      have h1_c : ContinuousOn (fun x : ℝ × ℝ ↦
          ((1 - (3 * x.1 - 1) : ℝ) : ℂ) * (c * zmap x))
          (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub hτ_c)).mul
          (continuous_const.mul hzmap_cont)).continuousOn
      have h2_c : ContinuousOn (fun x : ℝ × ℝ ↦
          ((3 * x.1 - 1 : ℝ) : ℂ) * h (zmap x))
          (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) :=
        (Complex.continuous_ofReal.comp hτ_c).continuousOn.mul
          (hh_cont.comp hzmap_cont.continuousOn hzmap_maps)
      exact h1_c.add h2_c
    have hnorm_cont : ContinuousOn (fun x ↦ uLin x / (‖uLin x‖ : ℂ))
        (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) :=
      huLin_cont.div (Complex.continuous_ofReal.comp_continuousOn huLin_cont.norm)
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (huLin_ne x.1 hx.1 x.2))
    exact (D₁.continuousOn_extφ p).comp hnorm_cont fun x hx ↦ by
      have hne := huLin_ne x.1 hx.1 x.2
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hne)]
  have hH3_cont : ContinuousOn H3 (Icc (2 / 3) 1 ×ˢ Icc 0 (2 * Real.pi)) := by
    let z3 : ℝ × ℝ → ℂ := fun x ↦
      (((1 - (3 * x.1 - 2)) * r₀ + (3 * x.1 - 2) * r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x.2 : ℂ))
    have hz3_cont : Continuous z3 :=
      (Complex.continuous_ofReal.comp
        (((continuous_const.sub ((continuous_const.mul continuous_fst).sub
          continuous_const)).mul continuous_const).add
        (((continuous_const.mul continuous_fst).sub continuous_const).mul
          continuous_const))).mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).cexp)
    have hz3_ball : ∀ x ∈ Icc ((2 : ℝ) / 3) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        z3 x ∈ ball (0 : ℂ) 1 ∧ z3 x ≠ 0 := by
      intro x hx
      let τ : ℝ := 3 * x.1 - 2
      have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith [hx.1.1]
      have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith [hx.1.2]
      let ρ : ℝ := (1 - τ) * r₀ + τ * r
      have hρ_lo : r₀ ≤ ρ := by dsimp only [ρ]; nlinarith
      have hρ_hi : ρ ≤ r := by dsimp only [ρ]; nlinarith
      have hnorm : ‖z3 x‖ = ρ := by
        dsimp only [z3, ρ, τ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_exp_I_mul_ofReal_h, mul_one]
      refine ⟨by rw [mem_ball_zero_iff, hnorm]; linarith,
        norm_ne_zero_iff.mp (by rw [hnorm]; linarith)⟩
    have hφz3_cont : ContinuousOn (fun x ↦ D₂.φ p (z3 x))
        (Icc (2 / 3) 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (D₂.mdiff_φ p).continuousOn.comp hz3_cont.continuousOn fun x hx ↦ (hz3_ball x hx).1
    exact D₁.continuousOn_retract.comp hφz3_cont fun x hx ↦ by
      have hz := hz3_ball x hx
      have hne : D₂.φ p (z3 x) ≠ p.1 := fun h0 ↦ hz.2 (by
        have := D₂.leftInvOn p hz.1
        rw [h0, D₂.ψ_pole p] at this; exact this.symm)
      exact D₂.notMem_P_of_mem_U_ne (D₂.mapsTo_φ p hz.1) hne
  -- Glue continuity of `Hraw` onto `Icc 0 1 ×ˢ Icc 0 (2π)`.
  have hHraw_12 : ContinuousOn Hraw (Icc 0 (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) := by
    have hunion : Icc (0 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) (2 * Real.pi) =
        (Icc 0 (1 / 3) ×ˢ Icc 0 (2 * Real.pi)) ∪ (Icc (1 / 3) (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · exact hH1_cont.congr fun x hx ↦ by simp only [Hraw, hx.1.2, ↓reduceIte]
    · refine hH2_cont.congr fun x hx ↦ ?_
      by_cases h1 : x.1 ≤ 1 / 3
      · have heq : x.1 = 1 / 3 := le_antisymm h1 hx.1.1
        simp only [Hraw, h1, ↓reduceIte]
        rw [show x = (1 / 3, x.2) from Prod.ext heq rfl]
        exact hseam12 x.2
      · simp only [Hraw, h1, hx.1.2, ↓reduceIte]
  have hHraw_cont : ContinuousOn Hraw (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := by
    have hunion : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) =
        (Icc 0 (2 / 3) ×ˢ Icc 0 (2 * Real.pi)) ∪ (Icc (2 / 3) 1 ×ˢ Icc 0 (2 * Real.pi)) := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hunion]
    refine ContinuousOn.union_of_isClosed hHraw_12 ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    refine hH3_cont.congr fun x hx ↦ ?_
    have hnot1 : ¬ x.1 ≤ 1 / 3 := by linarith [hx.1.1]
    by_cases h2 : x.1 ≤ 2 / 3
    · have heq : x.1 = 2 / 3 := le_antisymm h2 hx.1.1
      simp only [Hraw, hnot1, h2, ↓reduceIte]
      rw [show x = (2 / 3, x.2) from Prod.ext heq rfl]
      exact hseam23 x.2
    · simp only [Hraw, hnot1, h2, ↓reduceIte]
  -- Every value of `Hraw` on `Icc 0 1 ×ˢ Icc 0 (2π)` lies in `D₁.critGraph`.
  have hHraw_mem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      Hraw x ∈ D₁.critGraph := by
    intro x hx
    simp only [Hraw]
    split_ifs with h1 h2
    · exact D₁.extφ_mem_critGraph p
        (by rw [norm_mul, he₀_norm, one_mul, norm_exp_I_mul_ofReal_h])
    · have hne := huLin_ne x.1 ⟨(not_le.mp h1).le, h2⟩ x.2
      exact D₁.extφ_mem_critGraph p (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hne)])
    · let τ : ℝ := 3 * x.1 - 2
      have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith [not_le.mp h2]
      have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith [hx.1.2]
      let ρ : ℝ := (1 - τ) * r₀ + τ * r
      have hρ_lo : r₀ ≤ ρ := by dsimp only [ρ]; nlinarith
      have hρ_hi : ρ ≤ r := by dsimp only [ρ]; nlinarith
      let z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (x.2 : ℂ))
      have hz_norm : ‖z‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_exp_I_mul_ofReal_h, mul_one]
      have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; linarith
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; linarith)
      have hφ_ne : D₂.φ p z ≠ p.1 := fun h0 ↦ hz_ne (by
        have := D₂.leftInvOn p hz_ball
        rw [h0, D₂.ψ_pole p] at this; exact this.symm)
      exact D₁.retract_mem_critGraph (D₂.notMem_P_of_mem_U_ne (D₂.mapsTo_φ p hz_ball) hφ_ne)
  -- Package as `H : ℝ × ℝ → {x // x ∈ D₁.critGraph}`.
  let basePt : {x : OnePoint ℂ // x ∈ D₁.critGraph} :=
    ⟨v₀.1, D₁.zeroSet_subset_critGraph v₀.2⟩
  let H : ℝ × ℝ → {x : OnePoint ℂ // x ∈ D₁.critGraph} := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) then ⟨Hraw x, hHraw_mem x hx⟩
    else basePt
  have hH_val : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi), (H x).1 = Hraw x :=
    fun x hx ↦ by simp only [H, hx, ↓reduceDIte]
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := fun x hx ↦ by
    have h1 : ContinuousWithinAt (fun y ↦ (H y).1) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) x :=
      (hHraw_cont x hx).congr (fun y hy ↦ hH_val y hy) (hH_val x hx)
    exact tendsto_subtype_rng.mpr h1
  have hH_closed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 2 * Real.pi) := by
    intro s hs
    apply Subtype.ext
    rw [hH_val (s, 0) ⟨hs, left_mem_Icc.mpr Real.two_pi_pos.le⟩,
      hH_val (s, 2 * Real.pi) ⟨hs, right_mem_Icc.mpr Real.two_pi_pos.le⟩]
    simp only [Hraw]
    split_ifs with h1 h2
    · dsimp only [H1]; congr 2
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi + 3 * s * α_rot : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((0 + 3 * s * α_rot : ℝ) : ℂ)) := by
        rw [show Complex.I * ((2 * Real.pi + 3 * s * α_rot : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi : ℝ) : ℂ) + Complex.I * ((0 + 3 * s * α_rot : ℝ) : ℂ) by
            push_cast; ring, Complex.exp_add, exp_I_mul_two_pi_h, one_mul]
      rw [hexp]
    · dsimp only [H2, uLin]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, exp_I_mul_two_pi_h]
    · dsimp only [H3]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, exp_I_mul_two_pi_h]
  -- Apply `free_homotopy_monodromy`!
  have hH0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      D₁.treeProj v₀ (α₀ θ) = H (0, θ) := fun θ hθ ↦ by
    apply Subtype.ext
    rw [hα₀_proj θ hθ, hH_val (0, θ) ⟨left_mem_Icc.mpr zero_le_one, hθ⟩]
    simp only [Hraw, show (0 : ℝ) ≤ 1 / 3 by norm_num, ↓reduceIte, H1, mul_zero, zero_mul,
      add_zero]
  have hx₀ : D₁.treeProj v₀ (TreePt.vtx (ReducedWalk.nil G v₀)) = H (0, 0) := by
    rw [← hα₀_0]
    exact hH0 0 (left_mem_Icc.mpr Real.two_pi_pos.le)
  obtain ⟨βLift, hβ_cont, hβ_proj, hβ_mono⟩ := free_homotopy_monodromy
    (D₁.isEvenlyCovered_treeProj v₀) hW_w hW_c (D₁.treeProj_deckAct v₀ W hW_w hW_c)
    Real.two_pi_pos.le hH_cont hH_closed hx₀ hα₀_cont hα₀_0 hH0 hα₀_end
  refine ⟨v₀, βLift, hβ_cont, fun θ hθ ↦ ?_, ?_⟩
  · rw [hβ_proj θ hθ, hH_val (1, θ) ⟨right_mem_Icc.mpr zero_le_one, hθ⟩]
    have hnot1 : ¬ (1 : ℝ) ≤ 1 / 3 := by norm_num
    have hnot2 : ¬ (1 : ℝ) ≤ 2 / 3 := by norm_num
    simp only [Hraw, hnot1, hnot2, ↓reduceIte, H3]
    have hρ1 : (1 - (3 * (1 : ℝ) - 2)) * r₀ + (3 * (1 : ℝ) - 2) * r = r := by ring
    rw [hρ1]
    simp only [circleMap, zero_add, mul_comm (θ : ℂ) Complex.I]
  · rw [hβ_mono, ← hW_len]
    exact TreePt.walkLen_le_dist_deck hW_w hW_c hW_ne hW_cyc (βLift 0)

/-! ### 5. Local Edge Derivative Bound and `strebel_circle_length_ge` -/

private theorem regular_chart_dartArc {q₁ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D₁ : StrebelAtlas q₁ P L)
    (e : StrebelDart D₁) {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < D₁.dartLen e) :
    ∃ (C : CriticalChart D₁ (D₁.dartArc e t₀)) (ε : ℝ) (δ : ℝ),
      C.k = 0 ∧ (ε = 1 ∨ ε = -1) ∧ 0 < δ ∧ δ ≤ C.R ∧
      ∀ t : ℝ, |t - t₀| < δ →
        D₁.dartArc e t ∈ C.V ∧
        C.ζInv (D₁.dartArc e t) = ((ε * (t - t₀) : ℝ) : ℂ) := by
  obtain ⟨C⟩ := D₁.exists_criticalChart (D₁.dartArc_mem_critGraph e t₀)
  have hk0 : C.k = 0 := by
    by_contra hne
    have hz : D₁.dartArc e t₀ ∈ D₁.zeroSet := by
      rw [← C.γ_zero]
      exact (C.mem_zeroSet_iff (mem_ball_self C.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
    exact D₁.dartArc_notMem_zeroSet e ht₀0 ht₀1 hz
  have hρR : C.ρ = C.R := by rw [C.hρ, hk0]; norm_num
  let u₀ : ℂ := e.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L e.1.1 * t₀ : ℝ) : ℂ))
  have hu₀ : ‖u₀‖ = 1 := by rw [norm_mul, e.2.2.1, one_mul, norm_exp_I_mul_ofReal_h]
  obtain ⟨j, δ_ang, _, _, hδ_pos, _, hcirc⟩ := D₁.extφ_criticalChart_circle e.1 hu₀ C
  let ε : ℝ := if j.1 = 0 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hL_pos : 0 < L e.1.1 := D₁.L_pos e.1
  let δ : ℝ := min C.R (L e.1.1 / (2 * Real.pi) * δ_ang)
  have hδ : 0 < δ := lt_min C.hR (mul_pos (div_pos hL_pos (by positivity)) hδ_pos)
  refine ⟨C, ε, δ, hk0, hε, hδ, min_le_left _ _, fun t ht ↦ ?_⟩
  let θ : ℝ := 2 * Real.pi / L e.1.1 * (t - t₀)
  have hθ_lt : |θ| < δ_ang := by
    rw [abs_mul, abs_of_pos (div_pos (by positivity) hL_pos)]
    have ht' : |t - t₀| < L e.1.1 / (2 * Real.pi) * δ_ang :=
      lt_of_lt_of_le ht (min_le_right _ _)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc 2 * Real.pi / L e.1.1 * |t - t₀|
        < 2 * Real.pi / L e.1.1 * (L e.1.1 / (2 * Real.pi) * δ_ang) :=
          mul_lt_mul_of_pos_left ht' (div_pos h2pi hL_pos)
      _ = δ_ang := by field_simp
  have hc := hcirc θ hθ_lt
  have hcancel : L e.1.1 / (2 * Real.pi) * θ = t - t₀ := by
    dsimp only [θ]; have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hL : L e.1.1 ≠ 0 := hL_pos.ne'
    field_simp
  have harc_eq : D₁.dartArc e t = D₁.extφ e.1 (u₀ * Complex.exp (Complex.I * (θ : ℂ))) := by
    change D₁.extφ e.1 _ = _
    congr 1
    dsimp only [u₀, θ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsec : sectorMap C.k j (((L e.1.1 / (2 * Real.pi) * θ : ℝ) : ℂ)) =
      ((ε * (t - t₀) : ℝ) : ℂ) := by
    rw [hcancel, sectorMap_of_k_zero hk0 j]
    dsimp only [ε]; split_ifs <;> simp
  have harc_γ : D₁.dartArc e t = C.γ ((ε * (t - t₀) : ℝ) : ℂ) := by
    rw [harc_eq, hc.2, hsec]
  have hball : ((ε * (t - t₀) : ℝ) : ℂ) ∈ ball (0 : ℂ) C.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hε_abs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    rw [hε_abs, one_mul]
    exact lt_of_lt_of_le ht (min_le_left _ _)
  exact ⟨harc_γ ▸ C.mapsTo_γ hball, by rw [harc_γ, C.leftInvOn hball]⟩

private theorem edge_deriv_bound {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (p : P) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {v₀ : D₁.strebelMetricGraph.V}
    {βLift : ℝ → TreePt D₁.strebelMetricGraph v₀}
    {c d' : ℝ} (hc0 : 0 ≤ c) (hd2pi : d' ≤ 2 * Real.pi)
    (hβ_cont : ContinuousOn βLift (Icc 0 (2 * Real.pi)))
    (hβ_proj : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (D₁.treeProj v₀ (βLift θ)).1 = D₁.retract (D₂.φ p (circleMap 0 r θ)))
    (w : ReducedWalk D₁.strebelMetricGraph v₀) (e : StrebelDart D₁)
    (hsrc : D₁.dartSrc e = w.tgt)
    (hred : D₁.strebelMetricGraph.IsReduced (w.darts ++ [e]))
    (hedge : ∀ θ ∈ Ioo c d', ∃ s ht0 ht1, βLift θ = TreePt.edge w e hsrc hred s ht0 ht1)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo c d') :
    ∃ d : ℝ, HasDerivAt (fun θ ↦ dist (βLift θ) (TreePt.vtx w)) d θ₀ ∧
      |d| ≤ r * Real.sqrt
        ‖(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (circleMap 0 r θ₀)‖ := by
  let τ : ℝ → ℝ := fun θ ↦ dist (βLift θ) (TreePt.vtx w)
  have hτ_edge : ∀ θ ∈ Ioo c d',
      0 < τ θ ∧ τ θ < D₁.dartLen e ∧
      D₁.dartArc e (τ θ) = D₁.retract (D₂.φ p (circleMap 0 r θ)) := fun θ hθ ↦ by
    obtain ⟨s, hs0, hs1, hβ⟩ := hedge θ hθ
    have hτs : τ θ = s := by
      dsimp only [τ]; rw [hβ, TreePt.dist_edge_vtx_left]
    refine ⟨hτs ▸ hs0, hτs ▸ hs1, ?_⟩
    have hproj := hβ_proj θ ⟨hc0.trans hθ.1.le, hθ.2.le.trans hd2pi⟩
    rw [hβ, D₁.treeProj_edge] at hproj
    rwa [hτs]
  have hτ0 := hτ_edge θ₀ hθ₀
  obtain ⟨C, ε, δ_C, hk0, hε, hδ_C_pos, _, hC_arc⟩ :=
    regular_chart_dartArc D₁ e hτ0.1 hτ0.2.1
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hτ_cont : ContinuousAt τ θ₀ := by
    have hβ_ca : ContinuousAt βLift θ₀ :=
      (hβ_cont.mono (Icc_subset_Icc hc0 hd2pi)).continuousAt (Icc_mem_nhds hθ₀.1 hθ₀.2)
    exact hβ_ca.dist continuousAt_const
  -- Local formula `τ θ = τ θ₀ + ε * (C.ζInv (D₁.retract (D₂.φ p (circleMap 0 r θ)))).re`.
  have hτ_local : τ =ᶠ[𝓝 θ₀] fun θ ↦
      τ θ₀ + ε * (C.ζInv (D₁.retract (D₂.φ p (circleMap 0 r θ)))).re := by
    have hnear_Ioo : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ioo c d' := isOpen_Ioo.mem_nhds hθ₀
    have hnear_δ : ∀ᶠ θ in 𝓝 θ₀, |τ θ - τ θ₀| < δ_C := by
      have h := hτ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_C_pos))
      exact Filter.mem_of_superset h fun θ hθ ↦ by rwa [mem_preimage, mem_ball, Real.dist_eq] at hθ
    filter_upwards [hnear_Ioo, hnear_δ] with θ hθ hlt
    have hζ := (hC_arc (τ θ) hlt).2
    rw [(hτ_edge θ hθ).2.2] at hζ
    have hre : (C.ζInv (D₁.retract (D₂.φ p (circleMap 0 r θ)))).re = ε * (τ θ - τ θ₀) := by
      rw [hζ]; simp
    rw [hre]
    calc τ θ = τ θ₀ + (ε * ε) * (τ θ - τ θ₀) := by rw [hε_sq]; ring
      _ = τ θ₀ + ε * (ε * (τ θ - τ θ₀)) := by ring
  let w₀ : ℂ := circleMap 0 r θ₀
  have hw₀_norm : ‖w₀‖ = r := by
    simp only [w₀, norm_circleMap_zero, abs_of_pos hr0]
  have hw₀_mem : w₀ ∈ ball (0 : ℂ) 1 \ {0} :=
    ⟨by rw [mem_ball_zero_iff, hw₀_norm]; exact hr1,
      norm_ne_zero_iff.mp (by rw [hw₀_norm]; exact hr0.ne')⟩
  let z₀ : OnePoint ℂ := D₂.φ p w₀
  have hφ_c : ContinuousAt (fun θ ↦ D₂.φ p (circleMap 0 r θ)) θ₀ := by
    have h1 : ContinuousAt (D₂.φ p) (circleMap 0 r θ₀) :=
      ((D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw₀_mem.1)).continuousAt
    exact h1.comp (f := circleMap 0 r) (continuous_circleMap 0 r).continuousAt
  have hcirc_d : HasDerivAt (circleMap 0 r) (w₀ * Complex.I) θ₀ := hasDerivAt_circleMap 0 r θ₀
  have hnorm_circ : ‖w₀ * Complex.I‖ = r := by
    rw [norm_mul, hw₀_norm, Complex.norm_I, mul_one]
  by_cases hcrit : z₀ ∈ D₁.critGraph
  · -- Case A: `z₀ ∈ D₁.critGraph`, so `z₀ = D₁.retract z₀ = D₁.dartArc e (τ θ₀) ∈ C.V`.
    have hz₀_eq : z₀ = D₁.dartArc e (τ θ₀) := by
      rw [hτ0.2.2, D₁.retract_of_mem_critGraph hcrit]
    have hz₀_V : z₀ ∈ C.V := hz₀_eq.symm ▸ C.mem_V
    let H : ℂ → ℂ := C.ζInv ∘ D₂.φ p
    have hH_da : DifferentiableAt ℂ H w₀ := by
      have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw₀_mem.1)
      have h2 := C.mdiff_inv.mdifferentiableAt (C.isOpen_V.mem_nhds hz₀_V)
      exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp w₀ h1)
    have hτ_eq_H : τ =ᶠ[𝓝 θ₀] fun θ ↦ τ θ₀ + ε * (H (circleMap 0 r θ)).re := by
      filter_upwards [hτ_local, hφ_c.preimage_mem_nhds (C.isOpen_V.mem_nhds hz₀_V)] with θ h1 h2
      rw [h1]
      congr 2
      have hζ_ball : C.ζInv (D₂.φ p (circleMap 0 r θ)) ∈ ball (0 : ℂ) C.R := C.mapsTo_inv h2
      have hre_ball : ((C.ζInv (D₂.φ p (circleMap 0 r θ))).re : ℂ) ∈ ball (0 : ℂ) C.R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (mem_ball_zero_iff.mp hζ_ball)
      have hret : D₁.retract (D₂.φ p (circleMap 0 r θ)) =
          C.γ (((C.ζInv (D₂.φ p (circleMap 0 r θ))).re : ℝ) : ℂ) := by
        have h := D₁.retract_criticalChart_regular (D₁.dartArc_mem_critGraph e (τ θ₀)) C hk0
          hζ_ball
        rwa [C.rightInvOn h2] at h
      rw [hret, C.leftInvOn hre_ball]
      rfl
    have hH_hd : HasDerivAt H (deriv H w₀) (circleMap 0 r θ₀) := hH_da.hasDerivAt
    have hderiv_re : HasDerivAt (fun θ ↦ (H (circleMap 0 r θ)).re)
        ((w₀ * Complex.I) * deriv H w₀).re θ₀ :=
      hasDerivAt_re_comp (hasDerivAt_comp_real hH_hd hcirc_d)
    have hderiv_τ : HasDerivAt τ (ε * ((w₀ * Complex.I) * deriv H w₀).re) θ₀ := by
      have h := (hderiv_re.const_mul ε).const_add (τ θ₀)
      exact h.congr_of_eventuallyEq hτ_eq_H
    refine ⟨ε * ((w₀ * Complex.I) * deriv H w₀).re, hderiv_τ, ?_⟩
    have hcoeff := coeff_pullback_φ_of_mem_chart D₁ D₂ p C hk0 hw₀_mem hz₀_V
    rw [hcoeff, norm_pow, Real.sqrt_sq (norm_nonneg _), abs_mul, hε_abs, one_mul]
    calc |((w₀ * Complex.I) * deriv H w₀).re|
        ≤ ‖(w₀ * Complex.I) * deriv H w₀‖ := Complex.abs_re_le_norm _
      _ = r * ‖deriv H w₀‖ := by rw [norm_mul, hnorm_circ]
  · -- Case B: `z₀ ∉ D₁.critGraph`, so `z₀ ∈ D₁.U p' \ {p'}` for some pole `p' : P`.
    have hU_ex : ∃ p' : P, z₀ ∈ D₁.U p' := by
      have : z₀ ∈ ⋃ p' : P, D₁.U p' := by
        by_contra hno; exact hcrit hno
      exact mem_iUnion.mp this
    obtain ⟨p', hz₀_U⟩ := hU_ex
    have hz₀_ne_p : z₀ ≠ p.1 := fun h ↦ hw₀_mem.2 (by
      have hinv : D₂.ψ p z₀ = w₀ := D₂.leftInvOn p hw₀_mem.1
      rw [h, D₂.ψ_pole p] at hinv; exact hinv.symm)
    have hz₀_notP : z₀ ∉ P := D₂.notMem_P_of_mem_U_ne (D₂.mapsTo_φ p hw₀_mem.1) hz₀_ne_p
    have hz₀_ne_p' : z₀ ≠ p'.1 := fun h ↦ hz₀_notP (h ▸ p'.2)
    let F : ℂ → ℂ := D₁.ψ p' ∘ D₂.φ p
    let v_val : ℂ := F w₀
    have hv_ne : v_val ≠ 0 := fun h0 ↦ hz₀_ne_p' ((D₁.ψ_eq_zero_iff hz₀_U).mp h0)
    have hv_norm_pos : 0 < ‖v_val‖ := norm_pos_iff.mpr hv_ne
    let u₀ : ℂ := v_val / (‖v_val‖ : ℂ)
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_norm_pos.le,
        div_self hv_norm_pos.ne']
    have hext_eq : D₁.extφ p' u₀ = D₁.dartArc e (τ θ₀) := by
      rw [hτ0.2.2, D₁.retract_of_mem_U hz₀_U hz₀_ne_p']
      rfl
    obtain ⟨j, δ_e, _, _, hδ_e_pos, _, hcirc_e⟩ :=
      extφ_criticalChart_circle_of_eq D₁ hu₀ C hext_eq
    let σ : ℝ := if j.1 = 0 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    have hρR : C.ρ = C.R := by rw [C.hρ, hk0]; norm_num
    let g : ℝ → ℂ := fun θ ↦ F (circleMap 0 r θ) / v_val
    let η : ℝ → ℝ := fun θ ↦ (Complex.log (g θ)).im
    have hF_da : DifferentiableAt ℂ F w₀ := by
      have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw₀_mem.1)
      have h2 := (D₁.mdiff_ψ p').mdifferentiableAt ((D₁.isOpen_U p').mem_nhds hz₀_U)
      exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp w₀ h1)
    have hF_hd : HasDerivAt F (deriv F w₀) (circleMap 0 r θ₀) := hF_da.hasDerivAt
    have hg_d : HasDerivAt g ((w₀ * Complex.I) * (deriv F w₀ / v_val)) θ₀ := by
      have h1 := hasDerivAt_comp_real hF_hd hcirc_d
      simpa only [mul_div_assoc] using h1.div_const v_val
    have hg0 : g θ₀ = 1 := div_self hv_ne
    have hg0_slit : g θ₀ ∈ Complex.slitPlane := by rw [hg0]; exact Complex.one_mem_slitPlane
    have hlog_d : HasDerivAt (fun θ ↦ Complex.log (g θ))
        ((w₀ * Complex.I) * (deriv F w₀ / v_val)) θ₀ := by
      have h := hasDerivAt_comp_real (Complex.hasDerivAt_log hg0_slit) hg_d
      simpa only [hg0, inv_one, mul_one] using h
    have hη_d : HasDerivAt η (((w₀ * Complex.I) * (deriv F w₀ / v_val))).im θ₀ :=
      hasDerivAt_im_comp hlog_d
    have hη0 : η θ₀ = 0 := by simp [η, hg0]
    have hopen_U' : IsOpen (D₁.U p' \ {p'.1}) := (D₁.isOpen_U p').sdiff isClosed_singleton
    have hτ_eq_η : τ =ᶠ[𝓝 θ₀] fun θ ↦ τ θ₀ + ε * (σ * (L p'.1 / (2 * Real.pi)) * η θ) := by
      have hnear_U' : ∀ᶠ θ in 𝓝 θ₀, D₂.φ p (circleMap 0 r θ) ∈ D₁.U p' \ {p'.1} :=
        hφ_c.preimage_mem_nhds (hopen_U'.mem_nhds ⟨hz₀_U, hz₀_ne_p'⟩)
      have hnear_g : ∀ᶠ θ in 𝓝 θ₀, g θ ≠ 0 :=
        hg_d.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hg0]; exact one_ne_zero))
      have hnear_η : ∀ᶠ θ in 𝓝 θ₀, |η θ| < δ_e := by
        have h := hη_d.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hη0]; exact mem_ball_self hδ_e_pos))
        exact Filter.mem_of_superset h fun θ hθ ↦ by
          change |η θ| < δ_e
          simpa only [mem_preimage, mem_ball, Real.dist_eq, sub_zero] using hθ
      filter_upwards [hτ_local, hnear_U', hnear_g, hnear_η] with θ h1 hU' hg_ne hη_lt
      rw [h1, D₁.retract_of_mem_U hU'.1 hU'.2]
      -- Show `F (circleMap 0 r θ) / ‖F (circleMap 0 r θ)‖ = u₀ * exp (I * η θ)`.
      have hF_eq : F (circleMap 0 r θ) = v_val * Complex.exp (Complex.log (g θ)) := by
        rw [Complex.exp_log hg_ne]; dsimp only [g]; exact (mul_div_cancel₀ _ hv_ne).symm
      have hexp_split : Complex.exp (Complex.log (g θ)) =
          (Real.exp (Complex.log (g θ)).re : ℂ) * Complex.exp (Complex.I * (η θ : ℂ)) := by
        have hdecomp : Complex.log (g θ) =
            ((Complex.log (g θ)).re : ℂ) + Complex.I * (η θ : ℂ) := by
          apply Complex.ext <;> simp [η]
        conv_lhs => rw [hdecomp]
        rw [Complex.exp_add, Complex.ofReal_exp]
      have hratio : D₁.ψ p' (D₂.φ p (circleMap 0 r θ)) /
          (‖D₁.ψ p' (D₂.φ p (circleMap 0 r θ))‖ : ℂ) =
          u₀ * Complex.exp (Complex.I * (η θ : ℂ)) := by
        change F (circleMap 0 r θ) / (‖F (circleMap 0 r θ)‖ : ℂ) = _
        rw [hF_eq, hexp_split, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_I_mul_ofReal_h, mul_one,
          Complex.ofReal_mul]
        dsimp only [u₀]
        have he_ne : (Real.exp (Complex.log (g θ)).re : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        have hv_neC : (‖v_val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_norm_pos.ne'
        field_simp [he_ne, hv_neC]
      rw [hratio]
      have hc := hcirc_e (η θ) hη_lt
      have hsec : sectorMap C.k j (((L p'.1 / (2 * Real.pi) * η θ : ℝ) : ℂ)) =
          ((σ * (L p'.1 / (2 * Real.pi)) * η θ : ℝ) : ℂ) := by
        rw [sectorMap_of_k_zero hk0 j]
        dsimp only [σ]; split_ifs <;> simp
      have hball : ((σ * (L p'.1 / (2 * Real.pi)) * η θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.R := by
        have hmem := hc.1
        rw [hρR, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hmem
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, mul_assoc, abs_mul, hσ_abs,
          one_mul]
        exact hmem
      rw [hc.2, hsec, C.leftInvOn hball, Complex.ofReal_re]
    let d_val : ℝ :=
      ε * (σ * (L p'.1 / (2 * Real.pi)) * (((w₀ * Complex.I) * (deriv F w₀ / v_val))).im)
    have hderiv_τ : HasDerivAt τ d_val θ₀ := by
      have h := ((hη_d.const_mul (σ * (L p'.1 / (2 * Real.pi)))).const_mul ε).const_add (τ θ₀)
      exact h.congr_of_eventuallyEq hτ_eq_η
    refine ⟨d_val, hderiv_τ, ?_⟩
    have hcoeff := coeff_pullback_φ_of_mem_U D₁ D₂ p p' hw₀_mem hz₀_U
    have hLp_pos : 0 < L p'.1 / (2 * Real.pi) := div_pos (D₁.L_pos p') (by positivity)
    have hnorm_coeff : ‖(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) w₀‖ =
        (L p'.1 / (2 * Real.pi) * (‖deriv F w₀‖ / ‖v_val‖)) ^ 2 := by
      rw [hcoeff, norm_div, norm_mul, norm_neg, norm_pow, norm_pow, norm_pow, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (D₁.L_pos p').le]
      have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2pi_norm]
      change (L p'.1 / (2 * Real.pi)) ^ 2 * ‖deriv F w₀‖ ^ 2 / ‖v_val‖ ^ 2 = _
      ring
    rw [hnorm_coeff,
      Real.sqrt_sq (mul_nonneg hLp_pos.le (div_nonneg (norm_nonneg _) hv_norm_pos.le))]
    dsimp only [d_val]
    rw [abs_mul, hε_abs, one_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hLp_pos]
    calc L p'.1 / (2 * Real.pi) * |((w₀ * Complex.I) * (deriv F w₀ / v_val)).im|
        ≤ L p'.1 / (2 * Real.pi) * ‖(w₀ * Complex.I) * (deriv F w₀ / v_val)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hLp_pos.le
      _ = r * (L p'.1 / (2 * Real.pi) * (‖deriv F w₀‖ / ‖v_val‖)) := by
          rw [norm_mul, hnorm_circ, norm_div]; ring

/-- **Strebel circle-length lower bound**: for two Jenkins--Strebel differentials `q₁, q₂` on
`(P, L)` with `3 ≤ P.card`, every pole `p ∈ P`, and every radius `r ∈ (0, 1)`, the `|q₁|^{1/2}`
length of the `q₂`-trajectory circle `circleMap 0 r` around `p` is at least `L p`. -/
theorem strebel_circle_length_ge {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (hcard : 3 ≤ P.card) (p : P) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    L p.1 ≤ ∫ θ in (-Real.pi)..(Real.pi),
      r * Real.sqrt
        ‖(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (circleMap 0 r θ)‖ := by
  let M : ℝ → ℝ := fun θ ↦
    r * Real.sqrt
      ‖(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (circleMap 0 r θ)‖
  have hM_cont_all : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hw : circleMap 0 r θ ∈ ball (0 : ℂ) 1 \ {0} := by
      have hn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
      exact ⟨by rw [mem_ball_zero_iff, hn]; exact hr1,
        norm_ne_zero_iff.mp (by rw [hn]; exact hr0.ne')⟩
    have hf := (analyticAt_pullback_φ D₁ D₂ p hw).continuousAt
    exact continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp
        (hf.comp (continuous_circleMap 0 r).continuousAt).norm)
  have hM_nn : ∀ θ : ℝ, 0 ≤ M θ := fun θ ↦ mul_nonneg hr0.le (Real.sqrt_nonneg _)
  obtain ⟨v₀, βLift, hβ_cont, hβ_proj, hmono⟩ :=
    exists_circle_lift_with_monodromy D₁ D₂ hcard p hr0 hr1
  obtain ⟨ℓ_min, hℓ_pos, hℓ_le⟩ := D₁.exists_min_dartLen
  have hbound_0_2pi :
      dist (βLift 0) (βLift (2 * Real.pi)) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ := by
    refine dist_le_integral_of_edge_bound hℓ_pos hℓ_le Real.two_pi_pos.le hβ_cont
      hM_cont_all.continuousOn (fun θ _ ↦ hM_nn θ) ?_
    intro c d' hc0 hcd hd2pi w e hsrc hred hedge
    let τ : ℝ → ℝ := fun θ ↦ dist (βLift θ) (TreePt.vtx w)
    have hτ_cont : ContinuousOn τ (Icc c d') := fun θ hθ ↦
      ((hβ_cont.mono (Icc_subset_Icc hc0 hd2pi)) θ hθ).dist continuousWithinAt_const
    -- First prove `|τ θ₂ - τ θ₁| ≤ ∫ u in θ₁..θ₂, M u` for every `[θ₁, θ₂] ⊂ (c, d')`.
    have hsub_bound : ∀ θ₁ θ₂ : ℝ, c < θ₁ → θ₁ ≤ θ₂ → θ₂ < d' →
        dist (βLift θ₁) (βLift θ₂) ≤ ∫ u in θ₁..θ₂, M u := by
      intro θ₁ θ₂ hc1 h12 h2d
      obtain ⟨s₁, hs₁0, hs₁1, hβ₁⟩ := hedge θ₁ ⟨hc1, lt_of_le_of_lt h12 h2d⟩
      obtain ⟨s₂, hs₂0, hs₂1, hβ₂⟩ := hedge θ₂ ⟨lt_of_lt_of_le hc1 h12, h2d⟩
      have hdist_eq : dist (βLift θ₁) (βLift θ₂) = |τ θ₂ - τ θ₁| := by
        dsimp only [τ]
        rw [hβ₁, hβ₂, TreePt.dist_edge_same, TreePt.dist_edge_vtx_left, TreePt.dist_edge_vtx_left,
          abs_sub_comm]
      rw [hdist_eq]
      let G : ℝ → ℝ := fun θ ↦ ∫ u in θ₁..θ, M u
      have hG_deriv : ∀ θ : ℝ, HasDerivAt G (M θ) θ := fun θ ↦
        intervalIntegral.integral_hasDerivAt_right
          (hM_cont_all.intervalIntegrable θ₁ θ)
          (hM_cont_all.stronglyMeasurable.stronglyMeasurableAtFilter)
          (hM_cont_all.continuousAt)
      have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun θ ↦
        (hG_deriv θ).continuousAt
      have hIcc_sub : Icc θ₁ θ₂ ⊆ Icc c d' := Icc_subset_Icc hc1.le h2d.le
      have hmono_sub : MonotoneOn (G - τ) (Icc θ₁ θ₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc θ₁ θ₂)
          (hG_cont.continuousOn.sub (hτ_cont.mono hIcc_sub))
        · intro θ hθ
          rw [interior_Icc] at hθ
          obtain ⟨d, hd, _⟩ := edge_deriv_bound D₁ D₂ p hr0 hr1 hc0 hd2pi hβ_cont hβ_proj
            w e hsrc hred hedge ⟨hc1.trans hθ.1, hθ.2.trans h2d⟩
          exact ((hG_deriv θ).sub hd).differentiableAt.differentiableWithinAt
        · intro θ hθ
          rw [interior_Icc] at hθ
          obtain ⟨d, hd, hdb⟩ := edge_deriv_bound D₁ D₂ p hr0 hr1 hc0 hd2pi hβ_cont hβ_proj
            w e hsrc hred hedge ⟨hc1.trans hθ.1, hθ.2.trans h2d⟩
          rw [((hG_deriv θ).sub hd).deriv]
          linarith [(abs_le.mp hdb).2]
      have hmono_add : MonotoneOn (G + τ) (Icc θ₁ θ₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc θ₁ θ₂)
          (hG_cont.continuousOn.add (hτ_cont.mono hIcc_sub))
        · intro θ hθ
          rw [interior_Icc] at hθ
          obtain ⟨d, hd, _⟩ := edge_deriv_bound D₁ D₂ p hr0 hr1 hc0 hd2pi hβ_cont hβ_proj
            w e hsrc hred hedge ⟨hc1.trans hθ.1, hθ.2.trans h2d⟩
          exact ((hG_deriv θ).add hd).differentiableAt.differentiableWithinAt
        · intro θ hθ
          rw [interior_Icc] at hθ
          obtain ⟨d, hd, hdb⟩ := edge_deriv_bound D₁ D₂ p hr0 hr1 hc0 hd2pi hβ_cont hβ_proj
            w e hsrc hred hedge ⟨hc1.trans hθ.1, hθ.2.trans h2d⟩
          rw [((hG_deriv θ).add hd).deriv]
          linarith [(abs_le.mp hdb).1]
      have h1 := hmono_sub (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12
      have h2 := hmono_add (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12
      have hG1 : G θ₁ = 0 := intervalIntegral.integral_same
      simp only [Pi.sub_apply, Pi.add_apply, hG1, zero_sub, zero_add] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Take limits `θ₁ → c⁺` (for fixed `θ₂ ∈ (c, d')`) then `θ₂ → d'⁻`.
    have hstep1 : ∀ θ₂ ∈ Ioo c d', dist (βLift c) (βLift θ₂) ≤ ∫ u in c..θ₂, M u := by
      intro θ₂ hθ₂
      have hL_tend : Tendsto (fun θ₁ ↦ dist (βLift θ₁) (βLift θ₂)) (𝓝[>] c)
          (𝓝 (dist (βLift c) (βLift θ₂))) := by
        have hβc : ContinuousWithinAt βLift (Ioi c) c :=
          ((hβ_cont.mono (Icc_subset_Icc hc0 hd2pi)) c
            (left_mem_Icc.mpr hcd.le)).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hcd) Ioo_subset_Icc_self)
        exact hβc.tendsto.dist tendsto_const_nhds
      have hR_tend : Tendsto (fun θ₁ ↦ ∫ u in θ₁..θ₂, M u) (𝓝[>] c)
          (𝓝 (∫ u in c..θ₂, M u)) := by
        have hcont_int : Continuous (fun θ₁ ↦ ∫ u in θ₁..θ₂, M u) :=
          continuous_iff_continuousAt.mpr fun θ ↦
            (intervalIntegral.integral_hasDerivAt_left
              (hM_cont_all.intervalIntegrable θ θ₂)
              hM_cont_all.stronglyMeasurable.stronglyMeasurableAtFilter
              hM_cont_all.continuousAt).continuousAt
        exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hL_tend hR_tend ?_
      filter_upwards [Ioo_mem_nhdsGT hθ₂.1] with θ₁ hθ₁
      exact hsub_bound θ₁ θ₂ hθ₁.1 hθ₁.2.le hθ₂.2
    have hL2 : Tendsto (fun θ₂ ↦ dist (βLift c) (βLift θ₂)) (𝓝[<] d')
        (𝓝 (dist (βLift c) (βLift d'))) := by
      have hβd : ContinuousWithinAt βLift (Iio d') d' :=
        ((hβ_cont.mono (Icc_subset_Icc hc0 hd2pi)) d'
          (right_mem_Icc.mpr hcd.le)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hcd) Ioo_subset_Icc_self)
      exact tendsto_const_nhds.dist hβd.tendsto
    have hR2 : Tendsto (fun θ₂ ↦ ∫ u in c..θ₂, M u) (𝓝[<] d') (𝓝 (∫ u in c..d', M u)) := by
      have hcont_int : Continuous (fun θ₂ ↦ ∫ u in c..θ₂, M u) :=
        continuous_iff_continuousAt.mpr fun θ ↦
          (intervalIntegral.integral_hasDerivAt_right
            (hM_cont_all.intervalIntegrable c θ)
            hM_cont_all.stronglyMeasurable.stronglyMeasurableAtFilter
            hM_cont_all.continuousAt).continuousAt
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hL2 hR2 ?_
    filter_upwards [Ioo_mem_nhdsLT hcd] with θ₂ hθ₂
    exact hstep1 θ₂ hθ₂
  -- Convert `[0, 2π]` to `[-π, π]` by `2π`-periodicity of `circleMap 0 r`.
  have hper : Function.Periodic M (2 * Real.pi) := fun θ ↦ by
    dsimp only [M]
    rw [periodic_circleMap 0 r θ]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ = ∫ θ in (-Real.pi)..(Real.pi), M θ := by
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h
  exact hmono.trans (hbound_0_2pi.trans_eq hshift)

end TauCeti.RiemannSurface
