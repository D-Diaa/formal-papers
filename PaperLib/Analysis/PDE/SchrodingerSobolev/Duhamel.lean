module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Propagator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Bidirectional Duhamel Equivalence for the Free Schrödinger Group on `H^s`

This module establishes the variation-of-parameters (Duhamel) calculus on Bessel-potential Sobolev
spaces `H^{s}(E, F) = BesselPotentialSpace E F s 2` for the inhomogeneous linear Schrödinger
initial-value problem `i ∂_t u + Δ u = g`, `u(t₀) = u₀`, under standard Lean axioms.

Because the distributional Laplacian `laplacianH F s : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F)`
consumes two spatial derivatives, the natural strong Sobolev formulation on a compact interval
`[a, b] ⊆ ℝ` pairs spatial `H^{s + 2}(E, F)` values with `H^{s}(E, F)`-valued `HasDerivWithinAt`
time differentiability along `Set.Icc a b` (cf. F. Linares and G. Ponce, *Introduction to
Nonlinear Dispersive Equations*, 2nd ed., Springer, 2015, Section 4.2 and Corollary 5.5).

## Main declarations

* `SchrodingerSobolev.laplacianH_schrodingerPropagatorH`,
  `SchrodingerSobolev.laplacianH_inclusion`: intertwining of `laplacianH` with the free
  Schrödinger propagator `schrodingerPropagatorH` and Sobolev inclusions.
* `SchrodingerSobolev.duhamelSchrodingerH`, `SchrodingerSobolev.duhamelSchrodingerH_def`,
  `SchrodingerSobolev.duhamelSchrodingerH_self`,
  `SchrodingerSobolev.duhamelSchrodingerH_inclusion`,
  `SchrodingerSobolev.continuousOn_duhamelSchrodingerH`: the `H^{s}(E, F)` Duhamel operator
  `S_s(t - t₀) u₀ - i ∫ τ in t₀..t, S_s(t - τ) (g τ)`, its initial value, compatibility with
  Sobolev inclusions, and continuity on `[a, b]`.
* `SchrodingerSobolev.hasDerivWithinAt_inclusion_duhamelSchrodingerH`,
  `SchrodingerSobolev.hasDerivWithinAt_I_smul_inclusion_duhamelSchrodingerH`: forward Duhamel
  differentiation in `H^{s}(E, F)` along `Set.Icc a b` for `u₀ ∈ H^{s + 2}(E, F)` and continuous
  forcing `g : ℝ → H^{s + 2}(E, F)` on `Set.Icc a b`.
* `SchrodingerSobolev.duhamelSchrodingerH_eq_of_hasDerivWithinAt`,
  `SchrodingerSobolev.duhamelSchrodingerH_eq_of_hasDerivWithinAt_pde`,
  `SchrodingerSobolev.forall_eq_duhamelSchrodingerH_iff_hasDerivWithinAt_pde`: converse uniqueness
  and bidirectional equivalence between strong `H^{s}(E, F)`-differentiable solutions of
  `i ∂_t w + Δ w = g` on `Set.Icc a b` and the `H^{s + 2}(E, F)` Duhamel formula.
* `SchrodingerSobolev.exists_gaussian_duhamelSchrodingerH_witness`: explicit nonzero Gaussian
  solution witness on `H^{s + 2}(ℝ, ℂ)`.
-/

public noncomputable section

namespace SchrodingerSobolev

open Asymptotics Filter MeasureTheory Set Topology TauCeti
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace

/-! ### Part 1: Private interval-integral and interaction-picture helpers -/

section IntervalHelpers

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem uIcc_subset_Icc_of_mem {a b t₀ r : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hr : r ∈ Set.Icc a b) : Set.uIcc t₀ r ⊆ Set.Icc a b :=
  fun _ hτ ↦ ⟨(le_min ht₀.1 hr.1).trans hτ.1, hτ.2.trans (max_le ht₀.2 hr.2)⟩

private theorem intervalIntegral_clamp_eq {a b : ℝ} {G : ℝ → H} {t₀ r : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) :
    ∫ τ in t₀..r, G τ = ∫ τ in t₀..r, G (max a (min b τ)) := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hmem : τ ∈ Set.Icc a b := uIcc_subset_Icc_of_mem ht₀ hr hτ
  rw [min_eq_right hmem.2, max_eq_right hmem.1]

variable [CompleteSpace H]

private theorem hasDerivAt_intervalIntegral_clamp {a b : ℝ} (hab : a ≤ b) {G : ℝ → H}
    (hG : ContinuousOn G (Set.Icc a b)) (t₀ r : ℝ) :
    HasDerivAt (fun u ↦ ∫ τ in t₀..u, G (max a (min b τ))) (G (max a (min b r))) r := by
  let Gc : ℝ → H := fun τ ↦ G (max a (min b τ))
  have hGc : Continuous Gc :=
    hG.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun τ ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  exact intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable t₀ r)
    (hGc.stronglyMeasurableAtFilter volume (𝓝 r)) hGc.continuousAt

private theorem continuousOn_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b) {G : ℝ → H}
    (hG : ContinuousOn G (Set.Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) :
    ContinuousOn (fun r ↦ ∫ τ in t₀..r, G τ) (Set.Icc a b) := by
  have hdiff : Differentiable ℝ (fun u ↦ ∫ τ in t₀..u, G (max a (min b τ))) :=
    fun r ↦ (hasDerivAt_intervalIntegral_clamp hab hG t₀ r).differentiableAt
  exact hdiff.continuous.continuousOn.congr fun r hr ↦ intervalIntegral_clamp_eq ht₀ hr

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → H} (hG : ContinuousOn G (Set.Icc a b)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ τ in t₀..r, G τ) (G t) (Set.Icc a b) t := by
  have hder := (hasDerivAt_intervalIntegral_clamp hab hG t₀ t).hasDerivWithinAt (s := Set.Icc a b)
  rw [min_eq_right ht.2, max_eq_right ht.1] at hder
  exact hder.congr (fun r hr ↦ intervalIntegral_clamp_eq ht₀ hr)
    (intervalIntegral_clamp_eq ht₀ ht)

end IntervalHelpers

/-! ### Part 2: Intertwining of `laplacianH` and Sobolev Duhamel evolution -/

section DuhamelTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem injective_inclusion {r s : ℝ} (h : r ≤ s) :
    Function.Injective (BesselPotentialSpace.inclusion h : H^{s}(E, F) →L[ℂ] H^{r}(E, F)) := by
  intro u₁ u₂ heq
  apply BesselPotentialSpace.ext
  simpa only [BesselPotentialSpace.toDistr_inclusion] using
    congrArg BesselPotentialSpace.toDistr heq

private theorem continuousOn_schrodingerPropagatorH_comp {X : Type*} [TopologicalSpace X]
    (s : ℝ) {S : Set X} {α : X → ℝ} {g : X → H^{s}(E, F)}
    (hα : ContinuousOn α S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x ↦ schrodingerPropagatorH F s (α x) (g x)) S :=
  (continuous_schrodingerPropagatorH_uncurry s).comp_continuousOn (hα.prodMk hg)

/-- **Commutation of the distributional Laplacian with the free Schrödinger propagator**:
`Δ (S_{s + 2}(t) u) = S_s(t) (Δ u)` for all `s, t ∈ ℝ` and `u ∈ H^{s + 2}(E, F)`. -/
theorem laplacianH_schrodingerPropagatorH (s t : ℝ) (u : H^{s + 2}(E, F)) :
    laplacianH F s (schrodingerPropagatorH F (s + 2) t u) =
      schrodingerPropagatorH F s t (laplacianH F s u) := by
  have hsle : s ≤ s + 2 := by linarith
  let γ : ℝ → H^{s}(E, F) := fun τ ↦
    BesselPotentialSpace.inclusion hsle (schrodingerPropagatorH F (s + 2) τ u)
  have hder₁ : HasDerivAt γ
      (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) t u)) t :=
    hasDerivAt_inclusion_schrodingerPropagatorH s t u
  have hder₀ := hasDerivAt_inclusion_schrodingerPropagatorH s 0 u
  rw [schrodingerPropagatorH_zero, ContinuousLinearMap.id_apply] at hder₀
  have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const t
  have hshift := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (h := fun τ : ℝ ↦ τ - t) t
    (by rwa [sub_self]) hsub
  have hclm := ((schrodingerPropagatorH (E := E) F s t).restrictScalars ℝ).hasFDerivAt
    (x := γ (t - t))
  have hder₂ : HasDerivAt γ _ t :=
    (hclm.comp_hasDerivAt t hshift).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Function.comp_def, γ, ContinuousLinearMap.coe_restrictScalars',
        ← schrodingerPropagatorH_comp_inclusion hsle, ← schrodingerPropagatorH_add_apply,
        add_sub_cancel])
  have hIeq := hder₁.unique hder₂
  change Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) t u) =
    schrodingerPropagatorH F s t (((1 : ℝ) : ℂ) • (Complex.I • laplacianH F s u)) at hIeq
  rw [Complex.ofReal_one, one_smul, map_smul] at hIeq
  have hmul := congrArg ((-Complex.I) • ·) hIeq
  simpa [smul_smul] using hmul

/-- **Compatibility of the distributional Laplacian with Sobolev inclusions**: for `r ≤ s` and
`u ∈ H^{s + 2}(E, F)`, `Δ_r (inclusion u) = inclusion (Δ_s u)`. -/
theorem laplacianH_inclusion {r s : ℝ} (h : r ≤ s) (u : H^{s + 2}(E, F)) :
    laplacianH F r (BesselPotentialSpace.inclusion (by linarith : r + 2 ≤ s + 2) u) =
      BesselPotentialSpace.inclusion h (laplacianH F s u) := by
  apply BesselPotentialSpace.ext
  simp [toDistr_laplacianH, BesselPotentialSpace.toDistr_inclusion]

/-- The **inhomogeneous Schrödinger Duhamel evolution** on `H^{s}(E, F)` starting from `u₀` at
time `t₀` under forcing `g : ℝ → H^{s}(E, F)`:
`S_s(t - t₀) u₀ - i ∫ τ in t₀..t, S_s(t - τ) (g τ)`. -/
def duhamelSchrodingerH (s : ℝ) (g : ℝ → H^{s}(E, F)) (t₀ t : ℝ) (u₀ : H^{s}(E, F)) :
    H^{s}(E, F) :=
  schrodingerPropagatorH F s (t - t₀) u₀ -
    Complex.I • ∫ τ in t₀..t, schrodingerPropagatorH F s (t - τ) (g τ)

/-- Definitional unfolding formula for `duhamelSchrodingerH`. -/
theorem duhamelSchrodingerH_def (s : ℝ) (g : ℝ → H^{s}(E, F)) (t₀ t : ℝ) (u₀ : H^{s}(E, F)) :
    duhamelSchrodingerH s g t₀ t u₀ =
      schrodingerPropagatorH F s (t - t₀) u₀ -
        Complex.I • ∫ τ in t₀..t, schrodingerPropagatorH F s (t - τ) (g τ) := by
  rfl

/-- At the initial time `t = t₀`, `duhamelSchrodingerH` evaluates to the initial datum `u₀`. -/
@[simp, grind =]
theorem duhamelSchrodingerH_self (s : ℝ) (g : ℝ → H^{s}(E, F)) (t₀ : ℝ) (u₀ : H^{s}(E, F)) :
    duhamelSchrodingerH s g t₀ t₀ u₀ = u₀ := by
  rw [duhamelSchrodingerH_def]
  simp

/-- **Compatibility of `duhamelSchrodingerH` with Sobolev inclusions** on any unordered closed
interval `Set.uIcc a b` where `g` is continuous. -/
theorem duhamelSchrodingerH_inclusion {r s : ℝ} (h : r ≤ s) {a b : ℝ} (g : ℝ → H^{s}(E, F))
    (hg : ContinuousOn g (Set.uIcc a b)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.uIcc a b)
    (ht : t ∈ Set.uIcc a b) (u₀ : H^{s}(E, F)) :
    BesselPotentialSpace.inclusion h (duhamelSchrodingerH s g t₀ t u₀) =
      duhamelSchrodingerH r (fun τ ↦ BesselPotentialSpace.inclusion h (g τ)) t₀ t
        (BesselPotentialSpace.inclusion h u₀) := by
  have hcont_sub : ContinuousOn (fun τ : ℝ ↦ schrodingerPropagatorH F s (t - τ) (g τ))
      (Set.uIcc t₀ t) :=
    (continuousOn_schrodingerPropagatorH_comp s
      (continuousOn_const.sub continuousOn_id) hg).mono (Set.uIcc_subset_uIcc ht₀ ht)
  have hint : IntervalIntegrable (fun τ : ℝ ↦ schrodingerPropagatorH F s (t - τ) (g τ))
      volume t₀ t :=
    hcont_sub.intervalIntegrable
  rw [duhamelSchrodingerH_def, duhamelSchrodingerH_def, map_sub, map_smul,
    schrodingerPropagatorH_comp_inclusion,
    ← (BesselPotentialSpace.inclusion h).intervalIntegral_comp_comm hint]
  simp only [schrodingerPropagatorH_comp_inclusion]

private theorem duhamelSchrodingerH_eq_propagator_apply (s : ℝ) {a b : ℝ}
    {g : ℝ → H^{s}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (u₀ : H^{s}(E, F)) :
    duhamelSchrodingerH s g t₀ t u₀ =
      schrodingerPropagatorH F s t
        (schrodingerPropagatorH F s (-t₀) u₀ -
          Complex.I • ∫ τ in t₀..t, schrodingerPropagatorH F s (-τ) (g τ)) := by
  have hcont_neg : ContinuousOn (fun τ : ℝ ↦ schrodingerPropagatorH F s (-τ) (g τ))
      (Set.uIcc t₀ t) :=
    (continuousOn_schrodingerPropagatorH_comp s continuousOn_id.neg hg).mono
      (uIcc_subset_Icc_of_mem ht₀ ht)
  have hint : IntervalIntegrable (fun τ : ℝ ↦ schrodingerPropagatorH F s (-τ) (g τ))
      volume t₀ t :=
    hcont_neg.intervalIntegrable
  rw [map_sub, map_smul, ← schrodingerPropagatorH_add_apply, ← sub_eq_add_neg,
    ← (schrodingerPropagatorH F s t).intervalIntegral_comp_comm hint]
  simp only [← schrodingerPropagatorH_add_apply, ← sub_eq_add_neg]
  rfl

/-- **Continuity in time of `duhamelSchrodingerH`** on `[a, b]` when `g : ℝ → H^{s}(E, F)` is
continuous on `Set.Icc a b` and `t₀ ∈ Set.Icc a b`. -/
theorem continuousOn_duhamelSchrodingerH (s : ℝ) {a b : ℝ} {g : ℝ → H^{s}(E, F)}
    (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : H^{s}(E, F)) :
    ContinuousOn (fun t ↦ duhamelSchrodingerH s g t₀ t u₀) (Set.Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hG : ContinuousOn (fun τ : ℝ ↦ schrodingerPropagatorH F s (-τ) (g τ)) (Set.Icc a b) :=
    continuousOn_schrodingerPropagatorH_comp s continuousOn_id.neg hg
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ ∫ τ in t₀..t, schrodingerPropagatorH F s (-τ) (g τ)) (Set.Icc a b) :=
    continuousOn_intervalIntegral_of_continuousOn hab hG ht₀
  have hy_cont : ContinuousOn
      (fun t : ℝ ↦ schrodingerPropagatorH F s (-t₀) u₀ -
        Complex.I • ∫ τ in t₀..t, schrodingerPropagatorH F s (-τ) (g τ)) (Set.Icc a b) :=
    continuousOn_const.sub (hint_cont.const_smul Complex.I)
  exact (continuousOn_schrodingerPropagatorH_comp s continuousOn_id hy_cont).congr fun t ht ↦
    duhamelSchrodingerH_eq_propagator_apply s hg ht₀ ht u₀

/-! ### Part 3: Bidirectional strong `H^s` differential equivalence on `[a, b]` -/

private theorem hasDerivWithinAt_schrodingerPropagatorH_apply_of_eq_inclusion
    (s : ℝ) {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t)
    {v : ℝ → H^{s}(E, F)} {v' : H^{s}(E, F)} {S : Set ℝ}
    (hv : HasDerivWithinAt v v' S t) {w₀ : H^{s + 2}(E, F)}
    (hw₀ : v t = BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) w₀) :
    HasDerivWithinAt (fun r ↦ schrodingerPropagatorH F s (α r) (v r))
      (schrodingerPropagatorH F s (α t) v' +
        (α' : ℂ) • (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) (α t) w₀)))
      S t := by
  let D₃ : H^{s}(E, F) :=
    (α' : ℂ) • (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) (α t) w₀))
  have hterm3 : HasDerivWithinAt (fun r ↦ schrodingerPropagatorH F s (α r) (v t)) D₃ S t := by
    have hcomp : HasDerivAt
        (fun r ↦ BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2)
          (schrodingerPropagatorH F (s + 2) (α r) w₀)) D₃ t :=
      (hasDerivAt_inclusion_schrodingerPropagatorH s (α t) w₀).scomp t hα
    refine hcomp.hasDerivWithinAt.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) ?_
    · simp only [hw₀, schrodingerPropagatorH_comp_inclusion]
    · simp only [hw₀, schrodingerPropagatorH_comp_inclusion]
  rw [hasDerivWithinAt_iff_isLittleO]
  have ho1 : (fun r ↦
      schrodingerPropagatorH F s (α r) (v r - v t - ((r - t : ℝ) : ℂ) • v')) =o[𝓝[S] t]
      (fun r ↦ r - t) := by
    rw [isLittleO_iff]
    intro c hc
    refine (isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hv) hc).mono fun r hr ↦ ?_
    rwa [norm_schrodingerPropagatorH_apply]
  have ho2 : (fun r ↦ ((r - t : ℝ) : ℂ) •
      (schrodingerPropagatorH F s (α r) v' - schrodingerPropagatorH F s (α t) v')) =o[𝓝[S] t]
      (fun r ↦ r - t) := by
    have hcont : Tendsto
        (fun r ↦ schrodingerPropagatorH F s (α r) v' - schrodingerPropagatorH F s (α t) v')
        (𝓝[S] t) (𝓝 0) := by
      have h0 : Tendsto (fun r ↦ schrodingerPropagatorH F s (α r) v') (𝓝 t)
          (𝓝 (schrodingerPropagatorH F s (α t) v')) :=
        ((continuous_schrodingerPropagatorH_apply s v').tendsto (α t)).comp hα.continuousAt
      have hsub := h0.sub (tendsto_const_nhds (x := schrodingerPropagatorH F s (α t) v'))
      rw [sub_self] at hsub
      exact tendsto_nhdsWithin_of_tendsto_nhds hsub
    rw [isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ r in 𝓝[S] t,
        ‖schrodingerPropagatorH F s (α r) v' - schrodingerPropagatorH F s (α t) v'‖ < c := by
      simpa using hcont.eventually (Metric.ball_mem_nhds 0 hc)
    refine hev.mono fun r hr ↦ ?_
    rw [norm_smul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)
  have ho3 : (fun r ↦ schrodingerPropagatorH F s (α r) (v t) -
      schrodingerPropagatorH F s (α t) (v t) - ((r - t : ℝ) : ℂ) • D₃) =o[𝓝[S] t]
      (fun r ↦ r - t) :=
    hasDerivWithinAt_iff_isLittleO.mp hterm3
  change (fun r ↦ schrodingerPropagatorH F s (α r) (v r) -
      schrodingerPropagatorH F s (α t) (v t) -
      ((r - t : ℝ) : ℂ) • (schrodingerPropagatorH F s (α t) v' + D₃)) =o[𝓝[S] t] (fun r ↦ r - t)
  refine ((ho1.add ho2).add ho3).congr_left fun r ↦ ?_
  simp only [map_sub, map_smul, smul_sub, smul_add]
  abel

/-- **Forward Duhamel differentiation in `H^s`**: for `u₀ ∈ H^{s + 2}(E, F)` and continuous
forcing `g : ℝ → H^{s + 2}(E, F)` on `Set.Icc a b` (`a ≤ b`, `t₀ ∈ Set.Icc a b`), the
`H^{s}(E, F)`-valued curve `r ↦ inclusion (duhamelSchrodingerH (s + 2) g t₀ r u₀)` has derivative
within `Set.Icc a b` at every `t ∈ Set.Icc a b` equal to
`i Δ (duhamelSchrodingerH (s + 2) g t₀ t u₀) - i inclusion (g t)`. -/
theorem hasDerivWithinAt_inclusion_duhamelSchrodingerH (s : ℝ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → H^{s + 2}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : H^{s + 2}(E, F)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun r : ℝ ↦ BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2)
        (duhamelSchrodingerH (s + 2) g t₀ r u₀))
      (Complex.I • laplacianH F s (duhamelSchrodingerH (s + 2) g t₀ t u₀) -
        Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t))
      (Set.Icc a b) t := by
  have hsle : s ≤ s + 2 := by linarith
  let y : ℝ → H^{s + 2}(E, F) := fun r ↦
    schrodingerPropagatorH F (s + 2) (-t₀) u₀ -
      Complex.I • ∫ τ in t₀..r, schrodingerPropagatorH F (s + 2) (-τ) (g τ)
  have hG : ContinuousOn (fun τ : ℝ ↦ schrodingerPropagatorH F (s + 2) (-τ) (g τ))
      (Set.Icc a b) :=
    continuousOn_schrodingerPropagatorH_comp (s + 2) continuousOn_id.neg hg
  have hy_deriv : HasDerivWithinAt y
      (-(Complex.I • schrodingerPropagatorH F (s + 2) (-t) (g t))) (Set.Icc a b) t := by
    have hint := hasDerivWithinAt_intervalIntegral_of_continuousOn hab hG ht₀ ht
    have hsub := (hasDerivWithinAt_const t (Set.Icc a b)
      (schrodingerPropagatorH F (s + 2) (-t₀) u₀)).sub (hint.const_smul Complex.I)
    rw [zero_sub] at hsub
    exact hsub
  have hv_deriv : HasDerivWithinAt (fun r ↦ BesselPotentialSpace.inclusion hsle (y r))
      (BesselPotentialSpace.inclusion hsle
        (-(Complex.I • schrodingerPropagatorH F (s + 2) (-t) (g t))))
      (Set.Icc a b) t := by
    have hclm := ((BesselPotentialSpace.inclusion (E := E) (G := F) hsle).restrictScalars ℝ)
      |>.hasFDerivAt (x := y t)
    exact hclm.comp_hasDerivWithinAt t hy_deriv
  have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id' t
  have hprod := hasDerivWithinAt_schrodingerPropagatorH_apply_of_eq_inclusion s hid
    hv_deriv (w₀ := y t) rfl
  have huty : schrodingerPropagatorH F (s + 2) t (y t) =
      duhamelSchrodingerH (s + 2) g t₀ t u₀ :=
    (duhamelSchrodingerH_eq_propagator_apply (s + 2) hg ht₀ ht u₀).symm
  have hrhs : schrodingerPropagatorH F s t
      (BesselPotentialSpace.inclusion hsle
        (-(Complex.I • schrodingerPropagatorH F (s + 2) (-t) (g t)))) +
      ((1 : ℝ) : ℂ) • (Complex.I • laplacianH F s (schrodingerPropagatorH F (s + 2) t (y t))) =
      Complex.I • laplacianH F s (duhamelSchrodingerH (s + 2) g t₀ t u₀) -
        Complex.I • BesselPotentialSpace.inclusion hsle (g t) := by
    rw [huty, Complex.ofReal_one, one_smul, map_neg, map_smul,
      schrodingerPropagatorH_comp_inclusion, map_neg, map_smul,
      schrodingerPropagatorH_apply_neg_self, sub_eq_add_neg, add_comm]
  rw [hrhs] at hprod
  refine hprod.congr (fun r hr ↦ ?_) ?_
  · rw [duhamelSchrodingerH_eq_propagator_apply (s + 2) hg ht₀ hr u₀,
      schrodingerPropagatorH_comp_inclusion]
  · rw [duhamelSchrodingerH_eq_propagator_apply (s + 2) hg ht₀ ht u₀,
      schrodingerPropagatorH_comp_inclusion]

/-- **PDE form of forward Duhamel differentiation**: under the hypotheses of
`hasDerivWithinAt_inclusion_duhamelSchrodingerH`, the curve
`r ↦ i • inclusion (duhamelSchrodingerH (s + 2) g t₀ r u₀)` has derivative within `Set.Icc a b` at
`t` equal to `-Δ (duhamelSchrodingerH (s + 2) g t₀ t u₀) + inclusion (g t)`. -/
theorem hasDerivWithinAt_I_smul_inclusion_duhamelSchrodingerH (s : ℝ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → H^{s + 2}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : H^{s + 2}(E, F)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun r : ℝ ↦ Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2)
        (duhamelSchrodingerH (s + 2) g t₀ r u₀))
      (-laplacianH F s (duhamelSchrodingerH (s + 2) g t₀ t u₀) +
        BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t))
      (Set.Icc a b) t := by
  have h := (hasDerivWithinAt_inclusion_duhamelSchrodingerH s hab hg ht₀ u₀ ht).const_smul
    Complex.I
  have hrhs : Complex.I •
      (Complex.I • laplacianH F s (duhamelSchrodingerH (s + 2) g t₀ t u₀) -
        Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t)) =
      -laplacianH F s (duhamelSchrodingerH (s + 2) g t₀ t u₀) +
        BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t) := by
    rw [smul_sub, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul ℂ, neg_one_smul ℂ]
    abel
  rwa [hrhs] at h

/-- **Converse Duhamel representation (generator form)**: if `g : ℝ → H^{s + 2}(E, F)` is
continuous on `Set.Icc a b` (`a ≤ b`, `t₀ ∈ Set.Icc a b`) and `w : ℝ → H^{s + 2}(E, F)` satisfies
`d/dt (inclusion (w t)) = i Δ (w t) - i inclusion (g t)` within `Set.Icc a b` at every
`t ∈ Set.Icc a b`, then `w t = duhamelSchrodingerH (s + 2) g t₀ t (w t₀)` for all
`t ∈ Set.Icc a b`. -/
theorem duhamelSchrodingerH_eq_of_hasDerivWithinAt (s : ℝ) {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → H^{s + 2}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt
        (fun r : ℝ ↦ BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (w r))
        (Complex.I • laplacianH F s (w t) -
          Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t))
        (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    w t = duhamelSchrodingerH (s + 2) g t₀ t (w t₀) := by
  have hsle : s ≤ s + 2 := by linarith
  let g_s : ℝ → H^{s}(E, F) := fun τ ↦ BesselPotentialSpace.inclusion hsle (g τ)
  have hg_s : ContinuousOn g_s (Set.Icc a b) :=
    (BesselPotentialSpace.inclusion hsle).continuous.comp_continuousOn hg
  have hG_s : ContinuousOn (fun τ : ℝ ↦ schrodingerPropagatorH F s (-τ) (g_s τ))
      (Set.Icc a b) :=
    continuousOn_schrodingerPropagatorH_comp s continuousOn_id.neg hg_s
  let ψ : ℝ → H^{s}(E, F) := fun r ↦
    schrodingerPropagatorH F s (-r) (BesselPotentialSpace.inclusion hsle (w r))
  let φ : ℝ → H^{s}(E, F) := fun r ↦
    -(Complex.I • ∫ τ in t₀..r, schrodingerPropagatorH F s (-τ) (g_s τ))
  have hzero : ∀ r₀ ∈ Set.Icc a b, HasDerivWithinAt (fun r ↦ ψ r - φ r) 0 (Set.Icc a b) r₀ := by
    intro r₀ hr₀
    have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1) r₀ := (hasDerivAt_id' r₀).neg
    have hψ_raw := hasDerivWithinAt_schrodingerPropagatorH_apply_of_eq_inclusion s
      hneg (hderiv r₀ hr₀) (w₀ := w r₀) rfl
    have hψ_rhs : schrodingerPropagatorH F s (-r₀)
        (Complex.I • laplacianH F s (w r₀) -
          Complex.I • BesselPotentialSpace.inclusion hsle (g r₀)) +
        ((-1 : ℝ) : ℂ) • (Complex.I • laplacianH F s
          (schrodingerPropagatorH F (s + 2) (-r₀) (w r₀))) =
        -(Complex.I • schrodingerPropagatorH F s (-r₀) (g_s r₀)) := by
      rw [laplacianH_schrodingerPropagatorH, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_smul ℂ, map_sub, map_smul, map_smul]
      abel
    rw [hψ_rhs] at hψ_raw
    have hφ : HasDerivWithinAt φ (-(Complex.I • schrodingerPropagatorH F s (-r₀) (g_s r₀)))
        (Set.Icc a b) r₀ :=
      ((hasDerivWithinAt_intervalIntegral_of_continuousOn hab hG_s ht₀ hr₀).const_smul
        Complex.I).neg
    have hdiff := hψ_raw.sub hφ
    rwa [sub_self] at hdiff
  have hconst := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hzero ht ht₀
  have hφ₀ : φ t₀ = 0 := by simp [φ]
  have hψ_eq : ψ t = ψ t₀ + φ t := by
    have h1 : ψ t - φ t = ψ t₀ := by simpa [hφ₀] using hconst
    exact eq_add_of_sub_eq h1
  have happly := congrArg (schrodingerPropagatorH F s t) hψ_eq
  have hlhs : schrodingerPropagatorH F s t (ψ t) = BesselPotentialSpace.inclusion hsle (w t) := by
    simp [ψ]
  have hrhs_s : schrodingerPropagatorH F s t (ψ t₀ + φ t) =
      duhamelSchrodingerH s g_s t₀ t (BesselPotentialSpace.inclusion hsle (w t₀)) := by
    rw [duhamelSchrodingerH_eq_propagator_apply s hg_s ht₀ ht, sub_eq_add_neg]
  have hg_uIcc : ContinuousOn g (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have ht₀_u : t₀ ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  have ht_u : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  rw [hlhs, hrhs_s, ← duhamelSchrodingerH_inclusion hsle g hg_uIcc ht₀_u ht_u (w t₀)] at happly
  exact injective_inclusion hsle happly

/-- **Converse Duhamel representation (PDE form)**: if `g : ℝ → H^{s + 2}(E, F)` is continuous on
`Set.Icc a b` (`a ≤ b`, `t₀ ∈ Set.Icc a b`) and `w : ℝ → H^{s + 2}(E, F)` satisfies
`d/dt (i • inclusion (w t)) = -Δ (w t) + inclusion (g t)` within `Set.Icc a b` at every
`t ∈ Set.Icc a b`, then `w t = duhamelSchrodingerH (s + 2) g t₀ t (w t₀)` for all
`t ∈ Set.Icc a b`. -/
theorem duhamelSchrodingerH_eq_of_hasDerivWithinAt_pde (s : ℝ) {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → H^{s + 2}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt
        (fun r : ℝ ↦ Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (w r))
        (-laplacianH F s (w t) +
          BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t))
        (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    w t = duhamelSchrodingerH (s + 2) g t₀ t (w t₀) := by
  refine duhamelSchrodingerH_eq_of_hasDerivWithinAt s hab hg ht₀ (fun τ hτ ↦ ?_) ht
  have h := (hderiv τ hτ).const_smul (-Complex.I)
  have hfun : ((-Complex.I) • fun r : ℝ ↦
      Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (w r)) =
      fun r : ℝ ↦ BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (w r) := by
    ext r
    simp only [Pi.smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hrhs : (-Complex.I) • (-laplacianH F s (w τ) +
      BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g τ)) =
      Complex.I • laplacianH F s (w τ) -
        Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g τ) := by
    rw [smul_add, neg_smul, neg_smul, smul_neg, neg_neg]
    abel
  rwa [hfun, hrhs] at h

/-- **Bidirectional strong `H^s` Duhamel equivalence on `[a, b]`**: for continuous forcing
`g : ℝ → H^{s + 2}(E, F)` on `Set.Icc a b` (`a ≤ b`, `t₀ ∈ Set.Icc a b`), a curve
`w : ℝ → H^{s + 2}(E, F)` agrees on `Set.Icc a b` with `duhamelSchrodingerH (s + 2) g t₀ · u₀` if
and only if `w t₀ = u₀` and `r ↦ i • inclusion (w r)` solves `i ∂_t w + Δ w = g` in `H^{s}(E, F)`
within `Set.Icc a b` at every `t ∈ Set.Icc a b`. -/
theorem forall_eq_duhamelSchrodingerH_iff_hasDerivWithinAt_pde (s : ℝ) {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → H^{s + 2}(E, F)} (hg : ContinuousOn g (Set.Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : H^{s + 2}(E, F)) :
    (∀ t ∈ Set.Icc a b, w t = duhamelSchrodingerH (s + 2) g t₀ t u₀) ↔
      w t₀ = u₀ ∧ ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt
          (fun r : ℝ ↦ Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (w r))
          (-laplacianH F s (w t) +
            BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (g t))
          (Set.Icc a b) t := by
  refine ⟨fun hw ↦ ⟨?_, fun t ht ↦ ?_⟩, fun ⟨hw₀, hderiv⟩ t ht ↦ ?_⟩
  · rw [hw t₀ ht₀, duhamelSchrodingerH_self]
  · have hder := hasDerivWithinAt_I_smul_inclusion_duhamelSchrodingerH s hab hg ht₀ u₀ ht
    rw [← hw t ht] at hder
    exact hder.congr (fun r hr ↦ by rw [hw r hr]) (by rw [hw t ht])
  · rw [← hw₀]
    exact duhamelSchrodingerH_eq_of_hasDerivWithinAt_pde s hab hg ht₀ hderiv ht

end DuhamelTheory

/-! ### Part 4: Explicit Gaussian non-vacuity witness -/

section Witness

/-- **Explicit Gaussian non-vacuity witness**: for every `s ∈ ℝ`, there exist nonzero elements
`u₀, g₀ ∈ H^{s + 2}(ℝ, ℂ)` such that the Duhamel curve
`u t = duhamelSchrodingerH (s + 2) (fun _ ↦ g₀) 0 t u₀` satisfies `u 0 = u₀`, is continuous on
`Set.Icc 0 1` in `H^{s + 2}(ℝ, ℂ)`, and solves the strong inhomogeneous Schrödinger PDE in
`H^{s}(ℝ, ℂ)` at every `t ∈ Set.Icc 0 1`. -/
theorem exists_gaussian_duhamelSchrodingerH_witness (s : ℝ) :
    ∃ u₀ g₀ : H^{s + 2}(ℝ, ℂ), u₀ ≠ 0 ∧ g₀ ≠ 0 ∧
      let g : ℝ → H^{s + 2}(ℝ, ℂ) := fun _ ↦ g₀
      let u : ℝ → H^{s + 2}(ℝ, ℂ) := fun t ↦ duhamelSchrodingerH (s + 2) g 0 t u₀
      u 0 = u₀ ∧ ContinuousOn u (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt
            (fun r ↦ Complex.I • BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) (u r))
            (-laplacianH ℂ s (u t) +
              BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2) g₀)
            (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨u₀, hu₀, _⟩ := exists_ne_zero_schrodingerPropagatorH_gaussian (E := ℝ) (s + 2)
  have ht₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨u₀, u₀, hu₀, hu₀, duhamelSchrodingerH_self _ _ _ _,
    continuousOn_duhamelSchrodingerH (s + 2) continuousOn_const ht₀ u₀, fun t ht ↦ ?_⟩
  exact hasDerivWithinAt_I_smul_inclusion_duhamelSchrodingerH s zero_le_one continuousOn_const ht₀
    u₀ ht

end Witness

end SchrodingerSobolev
