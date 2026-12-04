module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Optimization.VariationalAnalysis.Coderivative

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Slant Differentiability, Calculus Rules, and Box-Projection Slanting Derivatives

Foundational theory of slant differentiability (Chen–Nashed–Qi; Hintermüller–Ito–Kunisch) on real
normed spaces:

1. **Definitions, equivalences, and congruence**: `Optimization.HasSlantFuncAt`,
   `Optimization.IsSlantlyDifferentiableAt`, `Optimization.HasSlantFuncOn`, and
   `Optimization.IsSlantlyDifferentiableOn`, with `_def`/`_iff` API, eventual-bound and
   little-$o$ characterizations (`Optimization.hasSlantFuncAt_iff_eventually`,
   `Optimization.hasSlantFuncAt_iff_isLittleO`), local congruence, and monotonicity on sets.
2. **Differentiability, semismoothness, and calmness bridges**: bridges with Fréchet
   differentiability under continuity of the slanting function
   (`Optimization.hasSlantFuncAt_of_hasFDerivAt`,
   `Optimization.HasSlantFuncAt.hasFDerivAt_of_continuousAt`,
   `Optimization.hasSlantFuncOn_fderiv_of_contDiffOn`), the embedding from multifunction-relative
   semismoothness (`Optimization.IsSemismoothWrtAt.hasSlantFuncAt`), and local calmness
   (`VariationalAnalysis.IsMapCalmAt` / `VariationalAnalysis.IsMapCalmAtWith`) and continuity
   from locally bounded slanting functions (`Optimization.HasSlantFuncAt.calm_of_locallyBounded`,
   `Optimization.HasSlantFuncAt.isMapCalmAtWith`, `Optimization.HasSlantFuncAt.isMapCalmAt`,
   `Optimization.HasSlantFuncAt.continuousAt_of_locallyBounded`).
3. **Algebraic, product, and chain-rule calculus**: constant, continuous linear, affine, sum,
   negation, difference, scalar multiple, linear post-composition, finite `PiLp 2` block-diagonal,
   coordinatewise `diagCLM` on `EuclideanSpace ℝ d`, `WithLp 2 (F₁ × F₂)` pairing via
   `WithLp.inlL` / `WithLp.inrL`, `2 × 2` block pairing via `ContinuousLinearMap.blockOp`, and the
   general and specialized chain rules (`Optimization.HasSlantFuncAt.comp`,
   `Optimization.HasSlantFuncAt.comp_of_isMapCalmAt`,
   `Optimization.HasSlantFuncAt.comp_of_locallyBounded`,
   `Optimization.HasSlantFuncAt.comp_hasFDerivAt`,
   `Optimization.HasSlantFuncAt.comp_of_hasFDerivAt`,
   `Optimization.HasSlantFuncAt.comp_of_hasFDerivAt_of_locallyBounded`).
4. **Box-projection slanting derivatives**: explicit slanting functions for compact scalar box
   projections `t ↦ max a (min b t)` (`Optimization.hasSlantFuncOn_projIcc_of_branch`,
   `Optimization.hasSlantFuncOn_projIcc`), extended-real scalar box projections
   (`Optimization.hasSlantFuncOn_extendedScalarBoxProj`), and Euclidean box projections
   (`Optimization.hasSlantFuncOn_projBox`, `Optimization.hasSlantFuncOn_extendedEuclideanBoxProj`).
5. **Positive witnesses, sharpness counterexamples, and pointwise calmness converse**: positive
   nondifferentiable box-projection witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`, an unbounded
   indicator slanting-function counterexample refuting unguarded continuity at a point
   (`Optimization.exists_hasSlantFuncAt_not_continuousAt_indicator`), a global `1`-Lipschitz
   staircase map failing `IsSlantlyDifferentiableOn` on every open neighborhood of `0`
   (`Optimization.exists_lipschitzWith_not_isSlantlyDifferentiableOn`), and the Hahn–Banach
   pointwise calmness converse (`Optimization.exists_locallyBounded_hasSlantFuncAt_of_calm`,
   `Optimization.exists_locallyBounded_hasSlantFuncAt_of_isMapCalmAt`).

## Main declarations

- **Core definitions & API**: `Optimization.HasSlantFuncAt`,
  `Optimization.IsSlantlyDifferentiableAt`, `Optimization.HasSlantFuncOn`,
  `Optimization.IsSlantlyDifferentiableOn`, `Optimization.hasSlantFuncAt_iff_eventually`,
  `Optimization.hasSlantFuncAt_iff_isLittleO`, `Optimization.HasSlantFuncAt.congr_of_eventuallyEq`,
  `Optimization.HasSlantFuncOn.mono`, `Optimization.IsSlantlyDifferentiableOn.mono`.
- **Bridges & calmness**: `Optimization.hasSlantFuncAt_of_hasFDerivAt`,
  `Optimization.HasSlantFuncAt.hasFDerivAt_of_continuousAt`,
  `Optimization.hasSlantFuncOn_fderiv_of_contDiffOn`,
  `Optimization.isSlantlyDifferentiableOn_of_contDiffOn`,
  `Optimization.IsSemismoothWrtAt.hasSlantFuncAt`,
  `Optimization.HasSlantFuncAt.calm_of_locallyBounded`,
  `Optimization.HasSlantFuncAt.isMapCalmAtWith`, `Optimization.HasSlantFuncAt.isMapCalmAt`,
  `Optimization.HasSlantFuncAt.continuousAt_of_locallyBounded`.
- **Calculus & products**: `Optimization.hasSlantFuncAt_const`, `Optimization.hasSlantFuncAt_clm`,
  `Optimization.HasSlantFuncAt.add`, `Optimization.HasSlantFuncAt.neg`,
  `Optimization.HasSlantFuncAt.sub`, `Optimization.HasSlantFuncAt.const_smul`,
  `Optimization.HasSlantFuncAt.clm_comp`,
  `Optimization.hasSlantFuncAt_euclidean_coordwise`, `Optimization.hasSlantFuncAt_withLp_prod`,
  `Optimization.HasSlantFuncAt.comp`, `Optimization.HasSlantFuncAt.comp_of_isMapCalmAt`,
  `Optimization.HasSlantFuncAt.comp_hasFDerivAt`,
  `Optimization.HasSlantFuncAt.comp_of_hasFDerivAt`,
  `Optimization.HasSlantFuncAt.comp_of_locallyBounded`.
- **Box projections**: `Optimization.hasSlantFuncOn_projIcc_of_branch`,
  `Optimization.hasSlantFuncOn_projIcc`, `Optimization.hasSlantFuncOn_extendedScalarBoxProj`,
  `Optimization.hasSlantFuncOn_projBox`, `Optimization.hasSlantFuncOn_extendedEuclideanBoxProj`.
- **Witnesses & converse**: `Optimization.exists_hasSlantFuncOn_projIcc_not_differentiableAt`,
  `Optimization.exists_hasSlantFuncOn_projBox_fin2_not_differentiableAt`,
  `Optimization.exists_hasSlantFuncAt_not_continuousAt_indicator`,
  `Optimization.exists_lipschitzWith_not_isSlantlyDifferentiableOn`,
  `Optimization.exists_locallyBounded_hasSlantFuncAt_of_calm`,
  `Optimization.exists_locallyBounded_hasSlantFuncAt_iff_calm`,
  `Optimization.exists_locallyBounded_hasSlantFuncAt_of_isMapCalmAt`,
  `Optimization.exists_locallyBounded_hasSlantFuncAt_iff_isMapCalmAt`.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Optimization

/-! ### Section 1: Core Definitions, Equivalences, and Congruence -/

section CoreDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `G : E → (E →L[ℝ] F)` is a slanting function for `f : E → F` at `x : E` if the linear
approximation error `‖f (x + h) - f x - G (x + h) h‖ / ‖h‖` tends to `0` along `𝓝[≠] (0 : E)`.
-/
def HasSlantFuncAt (f : E → F) (G : E → (E →L[ℝ] F)) (x : E) : Prop :=
  Filter.Tendsto (fun h : E ↦ ‖f (x + h) - f x - G (x + h) h‖ / ‖h‖) (𝓝[≠] (0 : E)) (𝓝 0)

/-- Definitional unfolding of `Optimization.HasSlantFuncAt`. -/
theorem hasSlantFuncAt_def (f : E → F) (G : E → (E →L[ℝ] F)) (x : E) :
    HasSlantFuncAt f G x =
      Filter.Tendsto (fun h : E ↦ ‖f (x + h) - f x - G (x + h) h‖ / ‖h‖)
        (𝓝[≠] (0 : E)) (𝓝 0) := by rfl

/-- Characterization of `Optimization.HasSlantFuncAt`. -/
@[simp, grind =]
theorem hasSlantFuncAt_iff {f : E → F} {G : E → (E →L[ℝ] F)} {x : E} :
    HasSlantFuncAt f G x ↔
      Filter.Tendsto (fun h : E ↦ ‖f (x + h) - f x - G (x + h) h‖ / ‖h‖)
        (𝓝[≠] (0 : E)) (𝓝 0) := by exact Iff.rfl

/-- `f : E → F` is slantly differentiable at `x : E` if it admits at least one slanting function
at `x`. -/
def IsSlantlyDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∃ G, HasSlantFuncAt f G x

/-- Definitional unfolding of `Optimization.IsSlantlyDifferentiableAt`. -/
theorem isSlantlyDifferentiableAt_def (f : E → F) (x : E) :
    IsSlantlyDifferentiableAt f x = ∃ G, HasSlantFuncAt f G x := by rfl

/-- Characterization of `Optimization.IsSlantlyDifferentiableAt`. -/
@[simp, grind =]
theorem isSlantlyDifferentiableAt_iff {f : E → F} {x : E} :
    IsSlantlyDifferentiableAt f x ↔ ∃ G, HasSlantFuncAt f G x := by exact Iff.rfl

theorem HasSlantFuncAt.isSlantlyDifferentiableAt {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G x) : IsSlantlyDifferentiableAt f x := ⟨G, h⟩

/-- `G : E → (E →L[ℝ] F)` is a slanting function for `f : E → F` on `s : Set E` if
`HasSlantFuncAt f G v` holds at every `v ∈ s`. -/
def HasSlantFuncOn (f : E → F) (G : E → (E →L[ℝ] F)) (s : Set E) : Prop :=
  ∀ v ∈ s, HasSlantFuncAt f G v

/-- Definitional unfolding of `Optimization.HasSlantFuncOn`. -/
theorem hasSlantFuncOn_def (f : E → F) (G : E → (E →L[ℝ] F)) (s : Set E) :
    HasSlantFuncOn f G s = ∀ v ∈ s, HasSlantFuncAt f G v := by rfl

/-- Characterization of `Optimization.HasSlantFuncOn`. -/
@[simp, grind =]
theorem hasSlantFuncOn_iff {f : E → F} {G : E → (E →L[ℝ] F)} {s : Set E} :
    HasSlantFuncOn f G s ↔ ∀ v ∈ s, HasSlantFuncAt f G v := by exact Iff.rfl

/-- `f : E → F` is slantly differentiable on `s : Set E` if `s` is open and `f` admits a common
slanting function `G` across all of `s`. -/
def IsSlantlyDifferentiableOn (f : E → F) (s : Set E) : Prop :=
  IsOpen s ∧ ∃ G, HasSlantFuncOn f G s

/-- Definitional unfolding of `Optimization.IsSlantlyDifferentiableOn`. -/
theorem isSlantlyDifferentiableOn_def (f : E → F) (s : Set E) :
    IsSlantlyDifferentiableOn f s = (IsOpen s ∧ ∃ G, HasSlantFuncOn f G s) := by rfl

/-- Characterization of `Optimization.IsSlantlyDifferentiableOn`. -/
@[simp, grind =]
theorem isSlantlyDifferentiableOn_iff {f : E → F} {s : Set E} :
    IsSlantlyDifferentiableOn f s ↔ IsOpen s ∧ ∃ G, HasSlantFuncOn f G s := by exact Iff.rfl

theorem IsSlantlyDifferentiableOn.isOpen {f : E → F} {s : Set E}
    (h : IsSlantlyDifferentiableOn f s) : IsOpen s := h.1

theorem HasSlantFuncOn.isSlantlyDifferentiableOn {f : E → F} {G : E → (E →L[ℝ] F)} {s : Set E}
    (hs : IsOpen s) (h : HasSlantFuncOn f G s) : IsSlantlyDifferentiableOn f s :=
  ⟨hs, G, h⟩

theorem IsSlantlyDifferentiableOn.isSlantlyDifferentiableAt {f : E → F} {s : Set E}
    (h : IsSlantlyDifferentiableOn f s) {x : E} (hx : x ∈ s) :
    IsSlantlyDifferentiableAt f x :=
  let ⟨G, hG⟩ := h.2
  ⟨G, hG x hx⟩

/-- Neighborhood `ε`-inequality characterization of `Optimization.HasSlantFuncAt`. -/
theorem hasSlantFuncAt_iff_eventually {f : E → F} {G : E → (E →L[ℝ] F)} {x : E} :
    HasSlantFuncAt f G x ↔
      ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x - G (x + h) h‖ ≤ ε * ‖h‖ := by
  constructor
  · intro hf ε hε
    have hmem : ∀ᶠ h : E in 𝓝[≠] (0 : E), ‖f (x + h) - f x - G (x + h) h‖ / ‖h‖ ≤ ε :=
      hf.eventually (Iic_mem_nhds hε)
    rw [eventually_nhdsWithin_iff] at hmem
    refine hmem.mono fun h hh ↦ ?_
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    · exact (div_le_iff₀ (norm_pos_iff.2 hne)).1 (hh hne)
  · intro hf
    rw [hasSlantFuncAt_iff, Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ h in 𝓝[≠] (0 : E), ‖f (x + h) - f x - G (x + h) h‖ ≤ (ε / 2) * ‖h‖ :=
      (hf (ε / 2) (half_pos hε)).filter_mono nhdsWithin_le_nhds
    refine (hev.and eventually_mem_nhdsWithin).mono fun h ⟨hle, hne⟩ ↦ ?_
    have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
    exact ((div_le_iff₀ hpos).2 hle).trans_lt (half_lt_self hε)

/-- Little-`o` characterization of `Optimization.HasSlantFuncAt`. -/
theorem hasSlantFuncAt_iff_isLittleO {f : E → F} {G : E → (E →L[ℝ] F)} {x : E} :
    HasSlantFuncAt f G x ↔
      (fun h : E ↦ f (x + h) - f x - G (x + h) h) =o[𝓝 (0 : E)] id := by
  rw [hasSlantFuncAt_iff_eventually, Asymptotics.isLittleO_iff]
  rfl

theorem HasSlantFuncAt.eventually_norm_sub_le {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x - G (x + h) h‖ ≤ ε * ‖h‖ :=
  hasSlantFuncAt_iff_eventually.1 h ε hε

/-- Local congruence of `Optimization.HasSlantFuncAt` under eventual equality of both `f` and `G`
near `x`. -/
theorem HasSlantFuncAt.congr_of_eventuallyEq {f₁ f₂ : E → F} {G₁ G₂ : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f₁ G₁ x) (hf : f₂ =ᶠ[𝓝 x] f₁) (hG : G₂ =ᶠ[𝓝 x] G₁) :
    HasSlantFuncAt f₂ G₂ x := by
  have hfx : f₂ x = f₁ x := hf.eq_of_nhds
  have hshift : Tendsto (fun k : E ↦ x + k) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  rw [hasSlantFuncAt_iff_eventually] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, hshift.eventually hf, hshift.eventually hG] with k hk hfk hGk
  simpa [hfx, hfk, hGk] using hk

/-- Congruence of `Optimization.HasSlantFuncAt` under punctured eventual equality of the slanting
function near `x`. -/
theorem HasSlantFuncAt.congr_slant {f : E → F} {G₁ G₂ : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G₁ x) (hG : G₂ =ᶠ[𝓝[≠] x] G₁) :
    HasSlantFuncAt f G₂ x := by
  have h0 : Tendsto (fun k : E ↦ x + k) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  have hshift : Tendsto (fun k : E ↦ x + k) (𝓝[≠] (0 : E)) (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.2
      ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun k hk heq ↦
          hk (add_left_cancel (heq.trans (add_zero x).symm))⟩
  exact h.congr' ((hshift.eventually hG).mono fun k hk ↦ by simp [hk])

/-- Monotonicity of `Optimization.HasSlantFuncOn` under set inclusion. -/
theorem HasSlantFuncOn.mono {f : E → F} {G : E → (E →L[ℝ] F)} {s t : Set E}
    (h : HasSlantFuncOn f G s) (hts : t ⊆ s) : HasSlantFuncOn f G t :=
  fun v hv ↦ h v (hts hv)

/-- Monotonicity of `Optimization.IsSlantlyDifferentiableOn` under open subset inclusion. -/
theorem IsSlantlyDifferentiableOn.mono {f : E → F} {s t : Set E}
    (h : IsSlantlyDifferentiableOn f s) (ht : IsOpen t) (hts : t ⊆ s) :
    IsSlantlyDifferentiableOn f t :=
  let ⟨G, hG⟩ := h.2
  ⟨ht, G, hG.mono hts⟩

end CoreDefs

/-! ### Section 2: Differentiability, Semismoothness, and Calmness Bridges -/

section Bridges

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f` is Fréchet differentiable at `x` with derivative `L`, then any function
`G : E → (E →L[ℝ] F)` continuous at `x` with `G x = L` is a slanting function for `f` at `x`. -/
theorem hasSlantFuncAt_of_hasFDerivAt {f : E → F} {L : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f L x) {G : E → (E →L[ℝ] F)} (hG : ContinuousAt G x) (hGx : G x = L) :
    HasSlantFuncAt f G x := by
  rw [hasSlantFuncAt_iff_eventually]
  intro ε hε
  have h1 : ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x - L h‖ ≤ (ε / 2) * ‖h‖ :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf).bound (half_pos hε)
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  have h2 : ∀ᶠ h in 𝓝 (0 : E), ‖G (x + h) - L‖ < ε / 2 :=
    hshift.eventually ((hGx ▸ hG.eventually (Metric.ball_mem_nhds (G x) (half_pos hε))).mono
      fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  filter_upwards [h1, h2] with h hh1 hh2
  have hdecomp : f (x + h) - f x - G (x + h) h = (f (x + h) - f x - L h) - (G (x + h) - L) h := by
    simp only [sub_apply]; abel
  calc ‖f (x + h) - f x - G (x + h) h‖
      ≤ ‖f (x + h) - f x - L h‖ + ‖(G (x + h) - L) h‖ := by rw [hdecomp]; exact norm_sub_le _ _
    _ ≤ (ε / 2) * ‖h‖ + ‖G (x + h) - L‖ * ‖h‖ :=
        add_le_add hh1 ((G (x + h) - L).le_opNorm h)
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hh2.le (norm_nonneg h))
    _ = ε * ‖h‖ := by ring

/-- If a slanting function `G` for `f` at `x` is continuous at `x`, then `f` is Fréchet
differentiable at `x` with derivative `G x`. -/
theorem HasSlantFuncAt.hasFDerivAt_of_continuousAt {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G x) (hG : ContinuousAt G x) : HasFDerivAt f (G x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := hf.eventually_norm_sub_le (half_pos hε)
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  have h2 : ∀ᶠ h in 𝓝 (0 : E), ‖G (x + h) - G x‖ < ε / 2 :=
    hshift.eventually ((hG.eventually (Metric.ball_mem_nhds (G x) (half_pos hε))).mono
      fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  filter_upwards [h1, h2] with h hh1 hh2
  have hdecomp : f (x + h) - f x - G x h = (f (x + h) - f x - G (x + h) h) + (G (x + h) - G x) h :=
    by simp only [sub_apply]; abel
  calc ‖f (x + h) - f x - G x h‖
      ≤ ‖f (x + h) - f x - G (x + h) h‖ + ‖(G (x + h) - G x) h‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + ‖G (x + h) - G x‖ * ‖h‖ :=
        add_le_add hh1 ((G (x + h) - G x).le_opNorm h)
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hh2.le (norm_nonneg h))
    _ = ε * ‖h‖ := by ring

/-- Every `C¹` map on an open set `s` admits `fderiv ℝ f` as a slanting function on `s`. -/
theorem hasSlantFuncOn_fderiv_of_contDiffOn {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ 1 f s) (hs : IsOpen s) :
    HasSlantFuncOn f (fderiv ℝ f) s := by
  intro x hx
  have hd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hx)
  have hc : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hs le_rfl).continuousAt (hs.mem_nhds hx)
  exact hasSlantFuncAt_of_hasFDerivAt hd.hasFDerivAt hc rfl

/-- Every `C¹` map on an open set `s` is slantly differentiable on `s`. -/
theorem isSlantlyDifferentiableOn_of_contDiffOn {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ 1 f s) (hs : IsOpen s) :
    IsSlantlyDifferentiableOn f s :=
  ⟨hs, fderiv ℝ f, hasSlantFuncOn_fderiv_of_contDiffOn hf hs⟩

/-- Any eventual selector `G y ∈ 𝓜 y` near `x` of a multifunction `𝓜` with respect to which `f`
is semismooth at `x` is a slanting function for `f` at `x`. -/
theorem IsSemismoothWrtAt.hasSlantFuncAt {f : E → F} {𝓜 : E → Set (E →L[ℝ] F)}
    {G : E → (E →L[ℝ] F)} {x : E}
    (hf : IsSemismoothWrtAt f 𝓜 x) (hG : ∀ᶠ y in 𝓝 x, G y ∈ 𝓜 y) :
    HasSlantFuncAt f G x := by
  rw [hasSlantFuncAt_iff_eventually]
  intro ε hε
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  filter_upwards [hf.2.2.2 ε hε, hshift.eventually hG] with h hh hGh
  exact hh (G (x + h)) hGh

/-- If `G` is a slanting function for `f` at `x` and `G` is locally bounded near `x`, then `f` is
calm at `x`. -/
theorem HasSlantFuncAt.calm_of_locallyBounded {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G x) (hG : ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) :
    ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ K * ‖h‖ := by
  obtain ⟨B, hB, hGbd⟩ := hG
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  refine ⟨B + 1, by linarith, ?_⟩
  filter_upwards [hf.eventually_norm_sub_le zero_lt_one, hshift.eventually hGbd] with h hh hGh
  calc ‖f (x + h) - f x‖
      = ‖(f (x + h) - f x - G (x + h) h) + G (x + h) h‖ := by abel_nf
    _ ≤ ‖f (x + h) - f x - G (x + h) h‖ + ‖G (x + h) h‖ := norm_add_le _ _
    _ ≤ 1 * ‖h‖ + ‖G (x + h)‖ * ‖h‖ := add_le_add hh ((G (x + h)).le_opNorm h)
    _ ≤ 1 * ‖h‖ + B * ‖h‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hGh (norm_nonneg h))
    _ = (B + 1) * ‖h‖ := by ring

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma isMapCalmAt_iff_eventually_calm {f : E → F} {x : E} :
    VariationalAnalysis.IsMapCalmAt f x ↔
      ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ K * ‖h‖ := by
  constructor
  · rintro ⟨κ, hκ, ε, hε, hball⟩
    refine ⟨κ, hκ, Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hε) fun h hh ↦ ?_⟩
    have hx : x + h ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    simpa [add_sub_cancel_left] using hball (x + h) hx
  · rintro ⟨K, hK, hev⟩
    have hback : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 (0 : E)) := by
      simpa [sub_self] using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hback.eventually hev)
    exact ⟨K, hK, ε, hε, fun y hy ↦ by simpa [add_sub_cancel] using hball hy⟩

/-- If `G` is a slanting function for `f` at `x` with `‖G y‖ ≤ B` (`B ≥ 0`) near `x`, then `f`
satisfies `VariationalAnalysis.IsMapCalmAtWith f x (B + 1)`. -/
theorem HasSlantFuncAt.isMapCalmAtWith {f : E → F} {G : E → (E →L[ℝ] F)} {x : E} {B : ℝ}
    (hf : HasSlantFuncAt f G x) (hB : 0 ≤ B) (hG : ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) :
    VariationalAnalysis.IsMapCalmAtWith f x (B + 1) := by
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  have hev : ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ (B + 1) * ‖h‖ := by
    filter_upwards [hf.eventually_norm_sub_le zero_lt_one, hshift.eventually hG] with h hh hGh
    calc ‖f (x + h) - f x‖
        = ‖(f (x + h) - f x - G (x + h) h) + G (x + h) h‖ := by abel_nf
      _ ≤ ‖f (x + h) - f x - G (x + h) h‖ + ‖G (x + h) h‖ := norm_add_le _ _
      _ ≤ 1 * ‖h‖ + ‖G (x + h)‖ * ‖h‖ := add_le_add hh ((G (x + h)).le_opNorm h)
      _ ≤ 1 * ‖h‖ + B * ‖h‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hGh (norm_nonneg h))
      _ = (B + 1) * ‖h‖ := by ring
  have hback : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 (0 : E)) := by
    simpa [sub_self] using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hback.eventually hev)
  exact ⟨by linarith, ε, hε, fun y hy ↦ by simpa [add_sub_cancel] using hball hy⟩

/-- If `G` is a slanting function for `f` at `x` and `G` is locally bounded near `x`, then `f`
satisfies `VariationalAnalysis.IsMapCalmAt f x`. -/
theorem HasSlantFuncAt.isMapCalmAt {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G x) (hG : ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) :
    VariationalAnalysis.IsMapCalmAt f x :=
  let ⟨B, hB, hGbd⟩ := hG
  ⟨B + 1, hf.isMapCalmAtWith hB hGbd⟩

/-- If `G` is a slanting function for `f` at `x` and `G` is locally bounded near `x`, then `f` is
continuous at `x`. -/
theorem HasSlantFuncAt.continuousAt_of_locallyBounded {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G x) (hG : ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) :
    ContinuousAt f x := by
  obtain ⟨K, hK, hcalm⟩ := hf.calm_of_locallyBounded hG
  have hK1 : 0 < K + 1 := by linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hshift : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 (0 : E)) := by
    simpa [sub_self] using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
  have hball : ∀ᶠ y in 𝓝 x, ‖y - x‖ < ε / (K + 1) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds x (div_pos hε hK1)) fun y hy ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhds_iff.1 ((hshift.eventually hcalm).and hball)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  obtain ⟨hfy, hlt⟩ := hmem hy
  have hfy' : ‖f (x + (y - x)) - f x‖ ≤ K * ‖y - x‖ := hfy
  rw [add_sub_cancel] at hfy'
  rw [dist_eq_norm]
  calc ‖f y - f x‖ ≤ K * ‖y - x‖ := hfy'
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hlt.le hK
    _ < ε := by
        rw [mul_div_assoc']; exact (div_lt_iff₀ hK1).2 (by nlinarith)

end Bridges

/-! ### Section 3: Algebraic, Product, and Chain-Rule Calculus -/

section AlgebraAndProduct

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every constant function has slanting function `0` everywhere. -/
theorem hasSlantFuncAt_const (c : F) (x : E) :
    HasSlantFuncAt (fun _ : E ↦ c) (fun _ ↦ (0 : E →L[ℝ] F)) x := by
  simpa [HasSlantFuncAt] using tendsto_const_nhds

/-- Every continuous linear map `A : E →L[ℝ] F` has constant slanting function `A` everywhere. -/
theorem hasSlantFuncAt_clm (A : E →L[ℝ] F) (x : E) :
    HasSlantFuncAt A (fun _ ↦ A) x := by
  simpa [HasSlantFuncAt, map_add] using tendsto_const_nhds

/-- Every continuous affine map `y ↦ A y + b` has constant slanting function `A` everywhere. -/
theorem hasSlantFuncAt_affine (A : E →L[ℝ] F) (b : F) (x : E) :
    HasSlantFuncAt (fun y ↦ A y + b) (fun _ ↦ A) x := by
  simpa [HasSlantFuncAt, map_add] using hasSlantFuncAt_clm A x

/-- Closure of `Optimization.HasSlantFuncAt` under pointwise addition. -/
theorem HasSlantFuncAt.add {f₁ f₂ : E → F} {G₁ G₂ : E → (E →L[ℝ] F)} {x : E}
    (h₁ : HasSlantFuncAt f₁ G₁ x) (h₂ : HasSlantFuncAt f₂ G₂ x) :
    HasSlantFuncAt (fun y ↦ f₁ y + f₂ y) (fun y ↦ G₁ y + G₂ y) x := by
  rw [hasSlantFuncAt_iff_eventually] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with h hh₁ hh₂
  have hdecomp : f₁ (x + h) + f₂ (x + h) - (f₁ x + f₂ x) - (G₁ (x + h) + G₂ (x + h)) h =
      (f₁ (x + h) - f₁ x - G₁ (x + h) h) + (f₂ (x + h) - f₂ x - G₂ (x + h) h) := by
    simp only [add_apply]; abel
  calc ‖f₁ (x + h) + f₂ (x + h) - (f₁ x + f₂ x) - (G₁ (x + h) + G₂ (x + h)) h‖
      ≤ ‖f₁ (x + h) - f₁ x - G₁ (x + h) h‖ + ‖f₂ (x + h) - f₂ x - G₂ (x + h) h‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add hh₁ hh₂
    _ = ε * ‖h‖ := by ring

/-- Closure of `Optimization.HasSlantFuncAt` under pointwise negation. -/
theorem HasSlantFuncAt.neg {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G x) :
    HasSlantFuncAt (fun y ↦ -f y) (fun y ↦ -G y) x := by
  rw [hasSlantFuncAt_iff_eventually] at h ⊢
  intro ε hε
  refine (h ε hε).mono fun h' hh' ↦ ?_
  have hdecomp : -f (x + h') - -f x - (-G (x + h')) h' = -(f (x + h') - f x - G (x + h') h') := by
    simp only [neg_apply]; abel
  rwa [hdecomp, norm_neg]

/-- Closure of `Optimization.HasSlantFuncAt` under pointwise subtraction. -/
theorem HasSlantFuncAt.sub {f₁ f₂ : E → F} {G₁ G₂ : E → (E →L[ℝ] F)} {x : E}
    (h₁ : HasSlantFuncAt f₁ G₁ x) (h₂ : HasSlantFuncAt f₂ G₂ x) :
    HasSlantFuncAt (fun y ↦ f₁ y - f₂ y) (fun y ↦ G₁ y - G₂ y) x := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `Optimization.HasSlantFuncAt` under scalar multiplication. -/
theorem HasSlantFuncAt.const_smul {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G x) (c : ℝ) :
    HasSlantFuncAt (fun y ↦ c • f y) (fun y ↦ c • G y) x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasSlantFuncAt_const (0 : F) x
  · rw [hasSlantFuncAt_iff_eventually] at h ⊢
    intro ε hε
    have hcpos : 0 < |c| := abs_pos.2 hc
    refine (h (ε / |c|) (div_pos hε hcpos)).mono fun h' hh' ↦ ?_
    have hdecomp : c • f (x + h') - c • f x - (c • G (x + h')) h' =
        c • (f (x + h') - f x - G (x + h') h') := by
      simp only [smul_apply, smul_sub]
    rw [hdecomp, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖f (x + h') - f x - G (x + h') h'‖
        ≤ |c| * ((ε / |c|) * ‖h'‖) := mul_le_mul_of_nonneg_left hh' hcpos.le
      _ = ε * ‖h'‖ := by field_simp [hcpos.ne']

/-- Closure of `Optimization.HasSlantFuncAt` under post-composition with a continuous linear map
(requiring no local boundedness hypothesis on `G`). -/
theorem HasSlantFuncAt.clm_comp {f : E → F} {G : E → (E →L[ℝ] F)} {x : E}
    (h : HasSlantFuncAt f G x) (B : F →L[ℝ] W) :
    HasSlantFuncAt (fun y ↦ B (f y)) (fun y ↦ B.comp (G y)) x := by
  rw [hasSlantFuncAt_iff_eventually] at h ⊢
  intro ε hε
  refine (h (ε / (‖B‖ + 1)) (div_pos hε (by positivity))).mono fun h' hh' ↦ ?_
  have hdecomp : B (f (x + h')) - B (f x) - (B.comp (G (x + h'))) h' =
      B (f (x + h') - f x - G (x + h') h') := by
    simp [map_sub]
  calc ‖B (f (x + h')) - B (f x) - (B.comp (G (x + h'))) h'‖
      = ‖B (f (x + h') - f x - G (x + h') h')‖ := by rw [hdecomp]
    _ ≤ ‖B‖ * ‖f (x + h') - f x - G (x + h') h'‖ := B.le_opNorm _
    _ ≤ ‖B‖ * ((ε / (‖B‖ + 1)) * ‖h'‖) := mul_le_mul_of_nonneg_left hh' (norm_nonneg B)
    _ = (‖B‖ * (ε / (‖B‖ + 1))) * ‖h'‖ := by ring
    _ ≤ ε * ‖h'‖ := mul_le_mul_of_nonneg_right
        (by
          rw [mul_div_assoc']
          exact (div_le_iff₀ (by positivity)).2 (by nlinarith [norm_nonneg B]))
        (norm_nonneg h')

/-- Coordinatewise `PiLp 2` block-diagonal slanting calculus using
`Optimization.piLpBlockDiagCLM`. -/
theorem hasSlantFuncAt_piLpBlockDiag {ι : Type*} [Fintype ι] {g : ι → E → F}
    {G : ι → E → (E →L[ℝ] F)} {x : PiLp 2 (fun _ : ι ↦ E)}
    (h : ∀ i, HasSlantFuncAt (g i) (G i) (x i)) :
    HasSlantFuncAt (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ WithLp.toLp 2 (fun i ↦ g i (y i)))
      (fun y ↦ piLpBlockDiagCLM (fun i ↦ G i (y i))) x := by
  rw [hasSlantFuncAt_iff_eventually]
  intro ε hε
  have hev : ∀ᶠ k : PiLp 2 (fun _ : ι ↦ E) in 𝓝 0, ∀ i : ι,
      ‖g i (x i + k i) - g i (x i) - G i (x i + k i) (k i)‖ ≤ ε * ‖k i‖ :=
    Filter.eventually_all.2 fun i ↦
      ((by simpa using (PiLp.continuous_apply 2 _ i).tendsto (0 : PiLp 2 (fun _ : ι ↦ E)) :
        Tendsto (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ y i) (𝓝 0) (𝓝 0)).eventually
          ((h i).eventually_norm_sub_le hε))
  refine hev.mono fun k hk ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hε.le (norm_nonneg k))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : ‖g i (x i + k i) - g i (x i) - G i (x i + k i) (k i)‖ ^ 2 ≤ (ε * ‖k i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hk i) 2
  simpa [piLpBlockDiagCLM_apply, mul_pow] using hsq

/-- Coordinatewise slanting calculus on `EuclideanSpace ℝ d` using `Optimization.diagCLM`. -/
theorem hasSlantFuncAt_euclidean_coordwise {d : Type*} [Fintype d]
    {g : d → ℝ → ℝ} {q : d → ℝ → ℝ} {x : EuclideanSpace ℝ d}
    (h : ∀ i, HasSlantFuncAt (g i) (fun t ↦ q i t • ContinuousLinearMap.id ℝ ℝ) (x i)) :
    HasSlantFuncAt (fun y : EuclideanSpace ℝ d ↦ WithLp.toLp 2 (fun i ↦ g i (y i)))
      (fun y ↦ diagCLM (fun i ↦ q i (y i))) x := by
  simpa only [diagCLM_def] using
    hasSlantFuncAt_piLpBlockDiag (G := fun i t ↦ q i t • ContinuousLinearMap.id ℝ ℝ) h

/-- Product pairing slanting calculus on `WithLp 2 (F₁ × F₂)` using `WithLp.inlL` and
`WithLp.inrL`. -/
theorem hasSlantFuncAt_withLp_prod {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f₁ : E → F₁} {G₁ : E → (E →L[ℝ] F₁)} {f₂ : E → F₂} {G₂ : E → (E →L[ℝ] F₂)} {x : E}
    (h₁ : HasSlantFuncAt f₁ G₁ x) (h₂ : HasSlantFuncAt f₂ G₂ x) :
    HasSlantFuncAt (fun y ↦ WithLp.toLp 2 (f₁ y, f₂ y))
      (fun y ↦ WithLp.inlL 2 ℝ F₁ F₂ ∘L G₁ y + WithLp.inrL 2 ℝ F₁ F₂ ∘L G₂ y) x := by
  have hsum : (fun y : E ↦ WithLp.inlL 2 ℝ F₁ F₂ (f₁ y) + WithLp.inrL 2 ℝ F₁ F₂ (f₂ y)) =
      fun y ↦ WithLp.toLp 2 (f₁ y, f₂ y) := by
    ext y; exact WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))
  rw [← hsum]
  exact (h₁.clm_comp (WithLp.inlL 2 ℝ F₁ F₂)).add (h₂.clm_comp (WithLp.inrL 2 ℝ F₁ F₂))

/-- Block-diagonal product slanting calculus on `WithLp 2 (E₁ × E₂) → WithLp 2 (F₁ × F₂)` using
`ContinuousLinearMap.blockOp`. -/
theorem hasSlantFuncAt_withLp_prod_blockOp {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f₁ : E₁ → F₁} {G₁ : E₁ → (E₁ →L[ℝ] F₁)} {f₂ : E₂ → F₂} {G₂ : E₂ → (E₂ →L[ℝ] F₂)}
    {x : WithLp 2 (E₁ × E₂)}
    (h₁ : HasSlantFuncAt f₁ G₁ x.fst) (h₂ : HasSlantFuncAt f₂ G₂ x.snd) :
    HasSlantFuncAt (fun y : WithLp 2 (E₁ × E₂) ↦ WithLp.toLp 2 (f₁ y.fst, f₂ y.snd))
      (fun y ↦ ContinuousLinearMap.blockOp (G₁ y.fst) 0 0 (G₂ y.snd)) x := by
  rw [hasSlantFuncAt_iff_eventually]
  intro ε hε
  have hf1 : Tendsto (fun k : WithLp 2 (E₁ × E₂) ↦ k.fst) (𝓝 0) (𝓝 0) :=
    (WithLp.continuous_fst 2 E₁ E₂).tendsto 0
  have hf2 : Tendsto (fun k : WithLp 2 (E₁ × E₂) ↦ k.snd) (𝓝 0) (𝓝 0) :=
    (WithLp.continuous_snd 2 E₁ E₂).tendsto 0
  filter_upwards [hf1.eventually (h₁.eventually_norm_sub_le hε),
    hf2.eventually (h₂.eventually_norm_sub_le hε)] with k hk₁ hk₂
  refine le_of_sq_le_sq ?_ (mul_nonneg hε.le (norm_nonneg k))
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  have hs1 : ‖f₁ (x.fst + k.fst) - f₁ x.fst - G₁ (x.fst + k.fst) k.fst‖ ^ 2 ≤
      (ε * ‖k.fst‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk₁ 2
  have hs2 : ‖f₂ (x.snd + k.snd) - f₂ x.snd - G₂ (x.snd + k.snd) k.snd‖ ^ 2 ≤
      (ε * ‖k.snd‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk₂ 2
  calc ‖(WithLp.toLp 2 (f₁ (x + k).fst, f₂ (x + k).snd) - WithLp.toLp 2 (f₁ x.fst, f₂ x.snd) -
          ContinuousLinearMap.blockOp (G₁ (x + k).fst) 0 0 (G₂ (x + k).snd) k).fst‖ ^ 2 +
        ‖(WithLp.toLp 2 (f₁ (x + k).fst, f₂ (x + k).snd) - WithLp.toLp 2 (f₁ x.fst, f₂ x.snd) -
          ContinuousLinearMap.blockOp (G₁ (x + k).fst) 0 0 (G₂ (x + k).snd) k).snd‖ ^ 2
      = ‖f₁ (x.fst + k.fst) - f₁ x.fst - G₁ (x.fst + k.fst) k.fst‖ ^ 2 +
          ‖f₂ (x.snd + k.snd) - f₂ x.snd - G₂ (x.snd + k.snd) k.snd‖ ^ 2 := by
          simp [ContinuousLinearMap.blockOp_apply]
    _ ≤ (ε * ‖k.fst‖) ^ 2 + (ε * ‖k.snd‖) ^ 2 := add_le_add hs1 hs2
    _ = ε ^ 2 * (‖k.fst‖ ^ 2 + ‖k.snd‖ ^ 2) := by ring

end AlgebraAndProduct

section ChainRule

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Chain rule for `Optimization.HasSlantFuncAt` under local boundedness of the outer slanting
function `G_f` near `g x` and local calmness of the inner map `g` at `x`. -/
theorem HasSlantFuncAt.comp {f : F → W} {G_f : F → (F →L[ℝ] W)}
    {g : E → F} {G_g : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G_f (g x))
    (hGf : ∃ B ≥ 0, ∀ᶠ y in 𝓝 (g x), ‖G_f y‖ ≤ B)
    (hg : HasSlantFuncAt g G_g x)
    (hcalm : ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖g (x + h) - g x‖ ≤ K * ‖h‖) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ (G_f (g y)).comp (G_g y)) x := by
  obtain ⟨B, hB, hGf_bd⟩ := hGf
  obtain ⟨K, hK, hcalm_bd⟩ := hcalm
  have hB1 : 0 < B + 1 := by linarith
  have hK1 : 0 < K + 1 := by linarith
  let k (h : E) : F := g (x + h) - g x
  have hk_tend : Tendsto k (𝓝 (0 : E)) (𝓝 (0 : F)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hball : ∀ᶠ h in 𝓝 (0 : E), ‖h‖ < δ / (K + 1) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 (div_pos hδ hK1)) fun h hh ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hh
    filter_upwards [hcalm_bd, hball] with h hh hlt
    rw [dist_zero_right]
    calc ‖k h‖ ≤ K * ‖h‖ := hh
      _ ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left hlt.le hK
      _ < δ := by rw [mul_div_assoc']; exact (div_lt_iff₀ hK1).2 (by nlinarith)
  have hg_tend : Tendsto (fun h : E ↦ g (x + h)) (𝓝 (0 : E)) (𝓝 (g x)) := by
    have heq : (fun h : E ↦ g x + k h) = fun h ↦ g (x + h) := by ext h; simp [k]
    rw [← heq]; simpa using (tendsto_const_nhds (x := g x)).add hk_tend
  rw [hasSlantFuncAt_iff_eventually]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * (K + 1))
  let ε₂ : ℝ := ε / (2 * (B + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  have hε₂ : 0 < ε₂ := div_pos hε (by linarith)
  filter_upwards [hk_tend.eventually (hf.eventually_norm_sub_le hε₁),
    hg_tend.eventually hGf_bd, hcalm_bd, hg.eventually_norm_sub_le hε₂] with
      h hf_h hGf_h hcalm_h hg_h
  have heq_f : g x + k h = g (x + h) := by simp [k]
  rw [heq_f] at hf_h
  have hdecomp : f (g (x + h)) - f (g x) - ((G_f (g (x + h))).comp (G_g (x + h))) h =
      (f (g (x + h)) - f (g x) - G_f (g (x + h)) (k h)) +
        G_f (g (x + h)) (k h - G_g (x + h) h) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]; abel
  have h1 : ‖f (g (x + h)) - f (g x) - G_f (g (x + h)) (k h)‖ ≤ (ε / 2) * ‖h‖ :=
    hf_h.trans ((mul_le_mul_of_nonneg_left hcalm_h hε₁.le).trans (by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      calc ε₁ * K = (ε / 2) * (K / (K + 1)) := by dsimp [ε₁]; field_simp [hK1.ne']
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hK1).2 (by linarith)) (half_pos hε).le
        _ = ε / 2 := mul_one _))
  have h2 : ‖G_f (g (x + h)) (k h - G_g (x + h) h)‖ ≤ (ε / 2) * ‖h‖ := by
    calc ‖G_f (g (x + h)) (k h - G_g (x + h) h)‖
        ≤ ‖G_f (g (x + h))‖ * ‖k h - G_g (x + h) h‖ := (G_f (g (x + h))).le_opNorm _
      _ ≤ B * (ε₂ * ‖h‖) := mul_le_mul hGf_h hg_h (norm_nonneg _) hB
      _ = (B * ε₂) * ‖h‖ := by ring
      _ ≤ (ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_right (by
          calc B * ε₂ = (ε / 2) * (B / (B + 1)) := by dsimp [ε₂]; field_simp [hB1.ne']
            _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one hB1).2 (by linarith)) (half_pos hε).le
            _ = ε / 2 := mul_one _) (norm_nonneg h)
  calc ‖f (g (x + h)) - f (g x) - ((G_f (g (x + h))).comp (G_g (x + h))) h‖
      ≤ ‖f (g (x + h)) - f (g x) - G_f (g (x + h)) (k h)‖ +
          ‖G_f (g (x + h)) (k h - G_g (x + h) h)‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add h1 h2
    _ = ε * ‖h‖ := by ring

/-- Chain rule for `Optimization.HasSlantFuncAt` using `VariationalAnalysis.IsMapCalmAt` for
the inner map `g` at `x`. -/
theorem HasSlantFuncAt.comp_of_isMapCalmAt {f : F → W} {G_f : F → (F →L[ℝ] W)}
    {g : E → F} {G_g : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G_f (g x))
    (hGf : ∃ B ≥ 0, ∀ᶠ y in 𝓝 (g x), ‖G_f y‖ ≤ B)
    (hg : HasSlantFuncAt g G_g x)
    (hcalm : VariationalAnalysis.IsMapCalmAt g x) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ (G_f (g y)).comp (G_g y)) x :=
  hf.comp hGf hg (isMapCalmAt_iff_eventually_calm.1 hcalm)

/-- Chain rule for `Optimization.HasSlantFuncAt` when both `G_f` and `G_g` are locally bounded.
-/
theorem HasSlantFuncAt.comp_of_locallyBounded {f : F → W} {G_f : F → (F →L[ℝ] W)}
    {g : E → F} {G_g : E → (E →L[ℝ] F)} {x : E}
    (hf : HasSlantFuncAt f G_f (g x))
    (hGf : ∃ B ≥ 0, ∀ᶠ y in 𝓝 (g x), ‖G_f y‖ ≤ B)
    (hg : HasSlantFuncAt g G_g x)
    (hGg : ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G_g y‖ ≤ B) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ (G_f (g y)).comp (G_g y)) x :=
  hf.comp hGf hg (hg.calm_of_locallyBounded hGg)

/-- Chain rule when the outer map has a locally bounded slanting function `G_f` at `g x` and the
inner map is Fréchet differentiable at `x`. -/
theorem HasSlantFuncAt.comp_hasFDerivAt {f : F → W} {G_f : F → (F →L[ℝ] W)}
    {g : E → F} {L_g : E →L[ℝ] F} {x : E}
    (hf : HasSlantFuncAt f G_f (g x))
    (hGf : ∃ B ≥ 0, ∀ᶠ y in 𝓝 (g x), ‖G_f y‖ ≤ B)
    (hg : HasFDerivAt g L_g x) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ (G_f (g y)).comp L_g) x :=
  hf.comp_of_locallyBounded hGf (hasSlantFuncAt_of_hasFDerivAt hg continuousAt_const rfl)
    ⟨‖L_g‖, norm_nonneg _, .of_forall fun _ ↦ le_rfl⟩

/-- Chain rule when the outer map is Fréchet differentiable at `g x` and the inner map is calm
at `x` with slanting function `G_g`. -/
theorem HasSlantFuncAt.comp_of_hasFDerivAt {f : F → W} {L_f : F →L[ℝ] W}
    {g : E → F} {G_g : E → (E →L[ℝ] F)} {x : E}
    (hg : HasSlantFuncAt g G_g x)
    (hf : HasFDerivAt f L_f (g x))
    (hcalm : ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖g (x + h) - g x‖ ≤ K * ‖h‖) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ L_f.comp (G_g y)) x :=
  (hasSlantFuncAt_of_hasFDerivAt hf continuousAt_const rfl).comp
    ⟨‖L_f‖, norm_nonneg _, .of_forall fun _ ↦ le_rfl⟩ hg hcalm

/-- Chain rule when the outer map is Fréchet differentiable at `g x` and the inner map has a
locally bounded slanting function `G_g` at `x`. -/
theorem HasSlantFuncAt.comp_of_hasFDerivAt_of_locallyBounded {f : F → W} {L_f : F →L[ℝ] W}
    {g : E → F} {G_g : E → (E →L[ℝ] F)} {x : E}
    (hg : HasSlantFuncAt g G_g x)
    (hf : HasFDerivAt f L_f (g x))
    (hGg : ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G_g y‖ ≤ B) :
    HasSlantFuncAt (fun y ↦ f (g y)) (fun y ↦ L_f.comp (G_g y)) x :=
  hg.comp_of_hasFDerivAt hf (hg.calm_of_locallyBounded hGg)

end ChainRule

/-! ### Section 4: Box Projection Slanting Derivatives -/

section BoxProjections

private lemma eventually_add_lt {x a : ℝ} (h : x < a) : ∀ᶠ k in 𝓝[≠] (0 : ℝ), x + k < a := by
  have h0 : Tendsto (fun k : ℝ ↦ x + k) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
  exact nhdsWithin_le_nhds (h0.eventually (Iio_mem_nhds h))

private lemma eventually_lt_add {a x : ℝ} (h : a < x) : ∀ᶠ k in 𝓝[≠] (0 : ℝ), a < x + k := by
  have h0 : Tendsto (fun k : ℝ ↦ x + k) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
  exact nhdsWithin_le_nhds (h0.eventually (Ioi_mem_nhds h))

private lemma eventually_add_Ioo {a b x : ℝ} (ha : a < x) (hb : x < b) :
    ∀ᶠ k in 𝓝[≠] (0 : ℝ), x + k ∈ Ioo a b :=
  (eventually_lt_add ha).and (eventually_add_lt hb)

private lemma max_min_eq_of_le_left {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) :
    max a (min b t) = a := by
  rw [min_eq_right (ht.trans hab), max_eq_left ht]

private lemma max_min_eq_of_mem {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    max a (min b t) = t := by
  rw [min_eq_right hb, max_eq_right ha]

private lemma max_min_eq_of_right_le {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) :
    max a (min b t) = b := by
  rw [min_eq_left ht, max_eq_right hab]

/-- Every branch selection `q : ℝ → ℝ` matching `0` outside `[a, b]`, `1` on `(a, b)`, and any
value in `[0, 1]` at the endpoints `a, b` yields a valid global slanting function for
`t ↦ max a (min b t)` when `a ≤ b`. -/
theorem hasSlantFuncOn_projIcc_of_branch {a b : ℝ} (hab : a ≤ b) {q : ℝ → ℝ}
    (hq : ∀ t, q t ∈ if t < a ∨ b < t then ({0} : Set ℝ)
      else if t = a ∨ t = b then Icc 0 1 else {1}) :
    HasSlantFuncOn (fun t : ℝ ↦ max a (min b t))
      (fun t ↦ q t • ContinuousLinearMap.id ℝ ℝ) Set.univ := by
  have hq0 : ∀ t, t < a ∨ b < t → q t = 0 := fun t ht ↦ by
    have hmem := hq t; simp only [ht, ↓reduceIte, mem_singleton_iff] at hmem; exact hmem
  have hq1 : ∀ t, a < t → t < b → q t = 1 := fun t hta htb ↦ by
    have hmem := hq t
    simp only [hta.not_gt, htb.not_gt, or_self, ↓reduceIte, hta.ne', htb.ne,
      mem_singleton_iff] at hmem
    exact hmem
  intro x _
  rw [hasSlantFuncAt_iff]
  refine tendsto_nhds_of_eventually_eq ?_
  rcases lt_trichotomy x a with hxa | rfl | hax
  · refine (eventually_add_lt hxa).mono fun h hh ↦ ?_
    rw [max_min_eq_of_le_left hab hh.le, max_min_eq_of_le_left hab hxa.le,
      hq0 (x + h) (Or.inl hh)]
    simp
  · rcases hab.eq_or_lt with rfl | hab_lt
    · refine eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · rw [max_min_eq_of_le_left le_rfl (by linarith), max_min_eq_of_le_left le_rfl le_rfl,
          hq0 (x + h) (Or.inl (by linarith))]
        simp
      · rw [max_min_eq_of_right_le le_rfl (by linarith), max_min_eq_of_le_left le_rfl le_rfl,
          hq0 (x + h) (Or.inr (by linarith))]
        simp
    · refine ((eventually_add_lt hab_lt).and eventually_mem_nhdsWithin).mono
        fun h ⟨hhb, (hne : h ≠ 0)⟩ ↦ ?_
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [max_min_eq_of_le_left hab_lt.le (by linarith),
          max_min_eq_of_le_left hab_lt.le le_rfl, hq0 (x + h) (Or.inl (by linarith))]
        simp
      · rw [max_min_eq_of_mem (by linarith) hhb.le, max_min_eq_of_le_left hab_lt.le le_rfl,
          hq1 (x + h) (by linarith) hhb]
        simp
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · refine (eventually_add_Ioo hax hxb).mono fun h ⟨h1, h2⟩ ↦ ?_
      rw [max_min_eq_of_mem h1.le h2.le, max_min_eq_of_mem hax.le hxb.le, hq1 (x + h) h1 h2]
      simp
    · refine ((eventually_lt_add hax).and eventually_mem_nhdsWithin).mono
        fun h ⟨hha, (hne : h ≠ 0)⟩ ↦ ?_
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [max_min_eq_of_mem hha.le (by linarith), max_min_eq_of_right_le hab le_rfl,
          hq1 (x + h) hha (by linarith)]
        simp
      · rw [max_min_eq_of_right_le hab (by linarith), max_min_eq_of_right_le hab le_rfl,
          hq0 (x + h) (Or.inr (by linarith))]
        simp
    · refine (eventually_lt_add hbx).mono fun h hh ↦ ?_
      rw [max_min_eq_of_right_le hab hh.le, max_min_eq_of_right_le hab hbx.le,
        hq0 (x + h) (Or.inr hh)]
      simp

/-- Canonical zero-at-boundary slanting function for the scalar box projection
`t ↦ max a (min b t)` (`a ≤ b`). -/
theorem hasSlantFuncOn_projIcc {a b : ℝ} (hab : a ≤ b) :
    HasSlantFuncOn (fun t : ℝ ↦ max a (min b t))
      (fun t ↦ (if a < t ∧ t < b then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ)
      Set.univ := by
  refine hasSlantFuncOn_projIcc_of_branch hab fun t ↦ ?_
  by_cases h1 : t < a ∨ b < t
  · have hnot : ¬ (a < t ∧ t < b) := fun ⟨hat, htb⟩ ↦
      h1.elim (fun h ↦ h.not_gt hat) (fun h ↦ h.not_gt htb)
    simp [h1, hnot]
  · by_cases h2 : t = a ∨ t = b
    · have hnot : ¬ (a < t ∧ t < b) := fun ⟨hat, htb⟩ ↦
        h2.elim (fun h ↦ hat.ne' h) (fun h ↦ htb.ne h)
      simp [h1, h2, hnot]
    · have hat : a < t := lt_of_le_of_ne (not_lt.1 fun h ↦ h1 (Or.inl h))
        (Ne.symm fun h ↦ h2 (Or.inl h))
      have htb : t < b := lt_of_le_of_ne (not_lt.1 fun h ↦ h1 (Or.inr h))
        (fun h ↦ h2 (Or.inr h))
      simp [h1, h2, hat, htb]

private lemma hasSlantFuncOn_max_left (r : ℝ) :
    HasSlantFuncOn (fun t : ℝ ↦ max t r)
      (fun t ↦ (if r < t then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ) Set.univ := by
  intro x _
  rw [hasSlantFuncAt_iff]
  refine tendsto_nhds_of_eventually_eq ?_
  rcases lt_trichotomy x r with hxr | rfl | hrx
  · refine (eventually_add_lt hxr).mono fun h hh ↦ ?_
    simp [max_eq_right hh.le, max_eq_right hxr.le, hh.not_gt]
  · refine eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · simp [max_eq_right (by linarith : x + h ≤ x), (by linarith : ¬ x < x + h)]
    · simp [max_eq_left (by linarith : x ≤ x + h), (by linarith : x < x + h)]
  · refine (eventually_lt_add hrx).mono fun h hh ↦ ?_
    simp [max_eq_left hh.le, max_eq_left hrx.le, hh]

/-- Canonical slanting function for the extended-real scalar box projection
`BoxProjection.extendedScalarBoxProj a b` on `Set.univ` when `a ≤ b`, `a ≠ ⊤`, and `b ≠ ⊥`. -/
theorem hasSlantFuncOn_extendedScalarBoxProj {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) :
    HasSlantFuncOn (BoxProjection.extendedScalarBoxProj a b)
      (fun t ↦ (if a < (t : EReal) ∧ (t : EReal) < b then (1 : ℝ) else 0) •
        ContinuousLinearMap.id ℝ ℝ)
      Set.univ := by
  cases a with
  | top => exact (ha rfl).elim
  | bot =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      intro x _
      have heq : BoxProjection.extendedScalarBoxProj ⊥ ⊤ = ⇑(ContinuousLinearMap.id ℝ ℝ) := by
        ext t; exact BoxProjection.extendedScalarBoxProj_bot_top t
      have hq : (fun t : ℝ ↦
          (if (⊥ : EReal) < (t : EReal) ∧ (t : EReal) < ⊤ then (1 : ℝ) else 0) •
            ContinuousLinearMap.id ℝ ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
        ext t; simp [EReal.bot_lt_coe, EReal.coe_lt_top]
      rw [heq, hq]
      exact hasSlantFuncAt_clm (ContinuousLinearMap.id ℝ ℝ) x
    | coe s =>
      intro x _
      have hmax := ((hasSlantFuncOn_max_left (-s)) (-x) (mem_univ _)).comp_hasFDerivAt
        ⟨1, zero_le_one, .of_forall fun y ↦ by
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
          split_ifs <;> norm_num⟩
        (-ContinuousLinearMap.id ℝ ℝ).hasFDerivAt |>.neg
      have hfun : (fun y : ℝ ↦ -max (-y) (-s)) =
          BoxProjection.extendedScalarBoxProj ⊥ (s : EReal) := by
        ext y; simp only [BoxProjection.extendedScalarBoxProj_bot_coe, min_def, max_def]
        split_ifs <;> linarith
      have hq : (fun y : ℝ ↦ -(((if -s < -y then (1 : ℝ) else 0) •
          ContinuousLinearMap.id ℝ ℝ).comp (-ContinuousLinearMap.id ℝ ℝ))) =
          fun y : ℝ ↦ (if (⊥ : EReal) < (y : EReal) ∧ (y : EReal) < (s : EReal) then (1 : ℝ)
            else 0) • ContinuousLinearMap.id ℝ ℝ := by
        ext y; simp [EReal.bot_lt_coe, EReal.coe_lt_coe_iff, neg_lt_neg_iff]
      rw [← hfun, ← hq]
      exact hmax
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      have heq : BoxProjection.extendedScalarBoxProj (r : EReal) ⊤ = fun t : ℝ ↦ max t r := by
        ext t; exact BoxProjection.extendedScalarBoxProj_coe_top r t
      have hq : (fun t : ℝ ↦
          (if (r : EReal) < (t : EReal) ∧ (t : EReal) < ⊤ then (1 : ℝ) else 0) •
            ContinuousLinearMap.id ℝ ℝ) =
          fun t : ℝ ↦ (if r < t then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ := by
        ext t; simp [EReal.coe_lt_top, EReal.coe_lt_coe_iff]
      rw [heq, hq]
      exact hasSlantFuncOn_max_left r
    | coe s =>
      have heq : BoxProjection.extendedScalarBoxProj (r : EReal) (s : EReal) =
          fun t : ℝ ↦ max r (min s t) := by
        ext t; rw [BoxProjection.extendedScalarBoxProj_coe_coe, max_comm, min_comm]
      have hq : (fun t : ℝ ↦
          (if (r : EReal) < (t : EReal) ∧ (t : EReal) < (s : EReal) then (1 : ℝ) else 0) •
            ContinuousLinearMap.id ℝ ℝ) =
          fun t : ℝ ↦ (if r < t ∧ t < s then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ := by
        ext t; simp [EReal.coe_lt_coe_iff]
      rw [heq, hq]
      exact hasSlantFuncOn_projIcc (EReal.coe_le_coe_iff.1 hab)

/-- Slanting function for the finite-dimensional Euclidean box projection `Optimization.projBox`
using `Optimization.diagCLM`. -/
theorem hasSlantFuncOn_projBox {d : Type*} [Fintype d] {l u : d → ℝ} (hlu : ∀ i, l i ≤ u i) :
    HasSlantFuncOn (projBox l u)
      (fun y ↦ diagCLM (fun i ↦ if l i < y i ∧ y i < u i then (1 : ℝ) else 0)) Set.univ := by
  intro x _
  exact hasSlantFuncAt_euclidean_coordwise
    (g := fun i t ↦ max (l i) (min (u i) t))
    (q := fun i t ↦ if l i < t ∧ t < u i then (1 : ℝ) else 0)
    fun i ↦ hasSlantFuncOn_projIcc (hlu i) (x i) (mem_univ _)

/-- Slanting function for the extended-real Euclidean box projection
`BoxProjection.extendedEuclideanBoxProj` using `Optimization.diagCLM`. -/
theorem hasSlantFuncOn_extendedEuclideanBoxProj {d : Type*} [Fintype d] {l u : d → EReal}
    (h : BoxProjection.IsExtendedBox l u) :
    HasSlantFuncOn (BoxProjection.extendedEuclideanBoxProj l u)
      (fun y ↦ diagCLM (fun i ↦
        if l i < (y i : EReal) ∧ (y i : EReal) < u i then (1 : ℝ) else 0)) Set.univ := by
  intro x _
  exact hasSlantFuncAt_euclidean_coordwise
    (g := fun i t ↦ BoxProjection.extendedScalarBoxProj (l i) (u i) t)
    (q := fun i t ↦ if l i < (t : EReal) ∧ (t : EReal) < u i then (1 : ℝ) else 0)
    fun i ↦ hasSlantFuncOn_extendedScalarBoxProj (h i).1 (h i).2.1 (h i).2.2 (x i) (mem_univ _)

end BoxProjections

/-! ### Section 5: Positive Witnesses, Sharpness Counterexamples, and Calmness Converse -/

section Witnesses

/-- Positive witness on `ℝ`: the scalar box projection `t ↦ max 0 (min 1 t)` is slantly
differentiable everywhere on `ℝ` despite failing Fréchet differentiability at `0`. -/
theorem exists_hasSlantFuncOn_projIcc_not_differentiableAt :
    ∃ (f : ℝ → ℝ) (G : ℝ → (ℝ →L[ℝ] ℝ)),
      HasSlantFuncOn f G Set.univ ∧ IsSlantlyDifferentiableOn f Set.univ ∧
        ¬ DifferentiableAt ℝ f 0 := by
  refine ⟨fun t ↦ max 0 (min 1 t),
    fun t ↦ (if (0 : ℝ) < t ∧ t < 1 then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ,
    hasSlantFuncOn_projIcc zero_le_one,
    (hasSlantFuncOn_projIcc zero_le_one).isSlantlyDifferentiableOn isOpen_univ, ?_⟩
  have heq : (fun t : ℝ ↦ max 0 (min 1 t)) =
      BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    ext t; rw [BoxProjection.extendedScalarBoxProj_coe_coe, max_comm, min_comm]
  rw [heq]
  exact BoxProjection.not_differentiableAt_extendedScalarBoxProj_left rfl (by norm_cast)

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `Optimization.projBox ![0, -1] ![2, 1]` is
slantly differentiable everywhere with `diagCLM` slanting function despite failing Fréchet
differentiability at `!₂[0, 1]`. -/
theorem exists_hasSlantFuncOn_projBox_fin2_not_differentiableAt :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      HasSlantFuncOn f G Set.univ ∧ IsSlantlyDifferentiableOn f Set.univ ∧
        ¬ DifferentiableAt ℝ f !₂[0, 1] := by
  let l : Fin 2 → ℝ := ![0, -1]
  let u : Fin 2 → ℝ := ![2, 1]
  have hlu : ∀ i, l i ≤ u i := fun i ↦ by fin_cases i <;> norm_num [l, u]
  refine ⟨projBox l u,
    fun y ↦ diagCLM (fun i ↦ if l i < y i ∧ y i < u i then (1 : ℝ) else 0),
    hasSlantFuncOn_projBox hlu,
    (hasSlantFuncOn_projBox hlu).isSlantlyDifferentiableOn isOpen_univ, ?_⟩
  have heq : projBox l u =
      BoxProjection.extendedEuclideanBoxProj (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) := by
    ext y i
    rw [projBox_apply, BoxProjection.extendedEuclideanBoxProj_apply,
      BoxProjection.extendedScalarBoxProj_coe_coe, max_comm, min_comm]
  rw [heq]
  refine BoxProjection.not_differentiableAt_extendedEuclideanBoxProj_of_active_bound (i := 0) ?_ ?_
  · change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; norm_num
  · exact Or.inl rfl

/-- Sharpness witness refuting unguarded continuity at a point: the step indicator
`f t = if 0 < t then 1 else 0` admits the unbounded slanting function
`G t = (if 0 < t then t⁻¹ else 0) • id` at `0`, yet fails `ContinuousAt f 0`. -/
theorem exists_hasSlantFuncAt_not_continuousAt_indicator :
    ∃ (f : ℝ → ℝ) (G : ℝ → (ℝ →L[ℝ] ℝ)), HasSlantFuncAt f G 0 ∧ ¬ ContinuousAt f 0 := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  let G : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (if 0 < t then t⁻¹ else 0) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨f, G, ?_, ?_⟩
  · rw [hasSlantFuncAt_iff]
    refine tendsto_nhds_of_eventually_eq ?_
    refine eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · simp [f, G, hneg.not_gt]
    · simp [f, G, hpos, inv_mul_cancel₀ hpos.ne']
  · intro hcont
    have htend : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
      hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hconst : (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) = fun _ ↦ 1 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [f, hpos, ↓reduceIte]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hconst, hf0] at htend
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend tendsto_const_nhds
    norm_num at h01

private noncomputable def staircasePiece (k : ℕ) (t : ℝ) : ℝ :=
  max (0 : ℝ) (min ((1 / 4 : ℝ) ^ (k + 2)) (t - (1 / 2 : ℝ) ^ (k + 2)))

private lemma staircasePiece_nonneg (k : ℕ) (t : ℝ) : 0 ≤ staircasePiece k t := le_max_left _ _

private lemma staircasePiece_le (k : ℕ) (t : ℝ) : staircasePiece k t ≤ (1 / 4 : ℝ) ^ (k + 2) :=
  max_le (by positivity) (min_le_left _ _)

private lemma staircasePiece_eq_zero {k : ℕ} {t : ℝ} (ht : t ≤ (1 / 2 : ℝ) ^ (k + 2)) :
    staircasePiece k t = 0 := by
  simp only [staircasePiece]
  rw [min_eq_right (le_trans (sub_nonpos.2 ht) (by positivity)), max_eq_left (sub_nonpos.2 ht)]

private lemma staircasePiece_eq_bound {k : ℕ} {t : ℝ}
    (ht : (1 / 2 : ℝ) ^ (k + 2) + (1 / 4 : ℝ) ^ (k + 2) ≤ t) :
    staircasePiece k t = (1 / 4 : ℝ) ^ (k + 2) := by
  simp only [staircasePiece]
  rw [min_eq_left (by linarith), max_eq_right (by positivity)]

private lemma staircasePiece_eq_sub {k : ℕ} {t : ℝ} (h1 : (1 / 2 : ℝ) ^ (k + 2) ≤ t)
    (h2 : t ≤ (1 / 2 : ℝ) ^ (k + 2) + (1 / 4 : ℝ) ^ (k + 2)) :
    staircasePiece k t = t - (1 / 2 : ℝ) ^ (k + 2) := by
  simp only [staircasePiece]
  rw [min_eq_right (by linarith), max_eq_right (sub_nonneg.2 h1)]

private lemma staircasePiece_mono_and_lip (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ staircasePiece k t - staircasePiece k s ∧
      staircasePiece k t - staircasePiece k s ≤ t - s := by
  have hmono : staircasePiece k s ≤ staircasePiece k t :=
    max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hst _))
  have hlip : |staircasePiece k t - staircasePiece k s| ≤ |t - s| := by
    have h1 := (abs_max_sub_max_le_max (0 : ℝ)
      (min ((1 / 4 : ℝ) ^ (k + 2)) (t - (1 / 2 : ℝ) ^ (k + 2))) 0
      (min ((1 / 4 : ℝ) ^ (k + 2)) (s - (1 / 2 : ℝ) ^ (k + 2)))).trans (max_le (by simp) le_rfl)
    have h2 := (abs_min_sub_min_le_max ((1 / 4 : ℝ) ^ (k + 2)) (t - (1 / 2 : ℝ) ^ (k + 2))
      ((1 / 4 : ℝ) ^ (k + 2)) (s - (1 / 2 : ℝ) ^ (k + 2))).trans (max_le (by simp) le_rfl)
    refine h1.trans (h2.trans_eq ?_)
    rw [sub_sub_sub_cancel_right]
  rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hst)] at hlip
  exact ⟨sub_nonneg.2 hmono, hlip⟩

private lemma staircase_gap {j k : ℕ} (hjk : j < k) :
    (1 / 2 : ℝ) ^ (k + 2) + (1 / 4 : ℝ) ^ (k + 2) < (1 / 2 : ℝ) ^ (j + 2) := by
  have h1 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (j + 1 + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 4 : ℝ) ^ (j + 1 + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlt : (1 / 4 : ℝ) ^ (j + 1 + 2) < (1 / 2 : ℝ) ^ (j + 1 + 2) :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hsplit : (1 / 2 : ℝ) ^ (j + 1 + 2) + (1 / 2 : ℝ) ^ (j + 1 + 2) = (1 / 2 : ℝ) ^ (j + 2) := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]; ring
  linarith

private lemma staircase_partial_sum_le (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ∑ k ∈ Finset.range N, (staircasePiece k t - staircasePiece k s) ≤ t - s := by
  induction N generalizing s t with
  | zero => simpa using sub_nonneg.2 hst
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set c : ℝ := (1 / 2 : ℝ) ^ (n + 2) + (1 / 4 : ℝ) ^ (n + 2)
    rcases le_or_gt c s with hcs | hsc
    · have h0 : staircasePiece n t - staircasePiece n s = 0 := by
        rw [staircasePiece_eq_bound (hcs.trans hst), staircasePiece_eq_bound hcs, sub_self]
      rw [h0, add_zero]; exact ih hst
    · rcases le_or_gt t c with htc | hct
      · have hzero : ∀ k ∈ Finset.range n, staircasePiece k t - staircasePiece k s = 0 := by
          intro k hk
          have hgap := staircase_gap (Finset.mem_range.1 hk)
          rw [staircasePiece_eq_zero (htc.trans hgap.le),
            staircasePiece_eq_zero (hst.trans (htc.trans hgap.le)), sub_self]
        rw [Finset.sum_eq_zero hzero, zero_add]; exact (staircasePiece_mono_and_lip n hst).2
      · have hsplit : ∑ k ∈ Finset.range n, (staircasePiece k t - staircasePiece k s) =
            ∑ k ∈ Finset.range n, (staircasePiece k t - staircasePiece k c) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hgap := staircase_gap (Finset.mem_range.1 hk)
          rw [staircasePiece_eq_zero (hsc.le.trans hgap.le), staircasePiece_eq_zero hgap.le]
        have hstep : staircasePiece n t - staircasePiece n s =
            staircasePiece n c - staircasePiece n s := by
          rw [staircasePiece_eq_bound hct.le, staircasePiece_eq_bound le_rfl]
        rw [hsplit, hstep]; linarith [ih hct.le, (staircasePiece_mono_and_lip n hsc.le).2]

/-- Sharpness witness refuting the converse on open sets: there exists a globally `1`-Lipschitz
function `f : ℝ → ℝ` that is not slantly differentiable on any open neighborhood of `0`. -/
theorem exists_lipschitzWith_not_isSlantlyDifferentiableOn :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧
      ∀ U : Set ℝ, IsOpen U → (0 : ℝ) ∈ U → ¬ IsSlantlyDifferentiableOn f U := by
  let f : ℝ → ℝ := fun t ↦ ∑' k : ℕ, staircasePiece k t
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 2)) :=
    (summable_nat_add_iff 2).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum (t : ℝ) : Summable (fun k : ℕ ↦ staircasePiece k t) :=
    Summable.of_nonneg_of_le (fun k ↦ staircasePiece_nonneg k t)
      (fun k ↦ staircasePiece_le k t) hgeom
  refine ⟨f, LipschitzWith.of_dist_le_mul fun t s ↦ ?_, fun U hUo h0U hSD ↦ ?_⟩
  · simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hle_of (a b : ℝ) (hab : a ≤ b) : 0 ≤ f b - f a ∧ f b - f a ≤ b - a := by
      have hdiff : Summable (fun k ↦ staircasePiece k b - staircasePiece k a) :=
        (hsum b).sub (hsum a)
      rw [show f b - f a = ∑' k, (staircasePiece k b - staircasePiece k a) from
        ((hsum b).tsum_sub (hsum a)).symm]
      refine ⟨tsum_nonneg fun k ↦ (staircasePiece_mono_and_lip k hab).1,
        hdiff.tsum_le_of_sum_le fun s ↦ ?_⟩
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ ↦
        (staircasePiece_mono_and_lip k hab).1).trans (staircase_partial_sum_le N hab)
    rcases le_total s t with hst | hts
    · obtain ⟨h0, h1⟩ := hle_of s t hst
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hst)]; exact h1
    · obtain ⟨h0, h1⟩ := hle_of t s hts
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]; exact h1
  · obtain ⟨_, G, hG⟩ := hSD
    obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    obtain ⟨ρ, hρ, h0_nhds⟩ := Metric.mem_nhds_iff.1
      ((hG 0 h0U).eventually_norm_sub_le (show (0 : ℝ) < 1 / 2 by norm_num))
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) + (1 / 4 : ℝ) ^ (k + 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.comp (tendsto_add_atTop_nat 2)).add (h2.comp (tendsto_add_atTop_nat 2))
    obtain ⟨K, hK⟩ := (hlim.eventually (Iio_mem_nhds (lt_min hr hρ))).exists_forall_of_atTop
    let k : ℕ := max K 1
    have hk_bound : (1 / 2 : ℝ) ^ (k + 2) + (1 / 4 : ℝ) ^ (k + 2) < min r ρ :=
      hK k (le_max_left K 1)
    have hk1 : 1 ≤ k := le_max_right K 1
    let a : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    let b : ℝ := (1 / 4 : ℝ) ^ (k + 2)
    let m : ℝ := a + b / 2
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hm_U : m ∈ U := hball_U <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by dsimp [m, a, b]; positivity)]
      have hm_lt : m < a + b := by dsimp [m]; linarith
      exact hm_lt.trans (hk_bound.trans_le (min_le_left _ _))
    obtain ⟨δ, hδ, hGm_ball⟩ := Metric.mem_nhds_iff.1
      ((hG m hm_U).eventually_norm_sub_le (show (0 : ℝ) < 1 / 4 by norm_num))
    let h : ℝ := min (b / 4) (δ / 2)
    have hh_pos : 0 < h := lt_min (by positivity) (half_pos hδ)
    have hh_ball : h ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hh_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    let y : ℝ := m + h
    have hy_gt : a < y := by dsimp [y, m]; linarith
    have hy_lt : y < a + b := by dsimp [y, m]; linarith [min_le_left (b / 4) (δ / 2)]
    have hpiece_eq : f y - f m = y - m := by
      rw [show f y - f m = ∑' j, (staircasePiece j y - staircasePiece j m) from
        ((hsum y).tsum_sub (hsum m)).symm, tsum_eq_single k]
      · rw [staircasePiece_eq_sub hy_gt.le hy_lt.le,
          staircasePiece_eq_sub (by dsimp [m]; linarith) (by dsimp [m]; linarith)]
        ring
      · intro j hjk
        rcases lt_or_gt_of_ne hjk with hj_lt | hk_lt
        · have hgap := staircase_gap hj_lt
          rw [staircasePiece_eq_zero (hy_lt.le.trans hgap.le),
            staircasePiece_eq_zero (by dsimp [m]; linarith), sub_self]
        · have hgap := staircase_gap hk_lt
          rw [staircasePiece_eq_bound (hgap.le.trans hy_gt.le),
            staircasePiece_eq_bound (by dsimp [m]; linarith), sub_self]
    have hGy : |1 - G y 1| * |h| ≤ (1 / 4 : ℝ) * |h| := by
      have h1 : ‖f (m + h) - f m - G (m + h) h‖ ≤ (1 / 4 : ℝ) * ‖h‖ := hGm_ball hh_ball
      have heq : f (m + h) - f m - G (m + h) h = (1 - G y 1) * h := by
        change f y - f m - G y h = (1 - G y 1) * h
        have hGlin : G y h = G y 1 * h := by
          conv_lhs => rw [show h = h • (1 : ℝ) by simp, map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hpiece_eq, hGlin]; dsimp [y]; ring
      rwa [heq, Real.norm_eq_abs, abs_mul] at h1
    have hG_gt : 3 / 4 ≤ G y 1 := by
      have h1 : |1 - G y 1| ≤ 1 / 4 := le_of_mul_le_mul_right hGy (abs_pos.2 hh_pos.ne')
      linarith [(abs_le.1 h1).2]
    have hy_pos : 0 < y := lt_trans (by dsimp [a]; positivity) hy_gt
    have hy_ball : y ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hy_pos.le]
      exact hy_lt.trans (hk_bound.trans_le (min_le_right _ _))
    have hf0 : f 0 = 0 := by
      simp [f, fun j ↦ staircasePiece_eq_zero (k := j) (by positivity)]
    have hfy_le : f y ≤ (4 / 3 : ℝ) * b := by
      have hsplit := (hsum y).sum_add_tsum_nat_add k
      have hinit : ∑ j ∈ Finset.range k, staircasePiece j y = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          staircasePiece_eq_zero (hy_lt.le.trans (staircase_gap (Finset.mem_range.1 hj)).le)
      have htail_sum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + k + 2)) :=
        hgeom.comp_injective fun _ _ h ↦ by omega
      have htail_le : ∑' m : ℕ, staircasePiece (m + k) y ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + k + 2) :=
        ((summable_nat_add_iff k).2 (hsum y)).tsum_le_tsum
          (fun m ↦ staircasePiece_le (m + k) y) htail_sum
      have hval : (∑' m : ℕ, (1 / 4 : ℝ) ^ (m + k + 2)) = (4 / 3 : ℝ) * b := by
        have hmul : (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + k + 2)) = fun m : ℕ ↦ b * (1 / 4 : ℝ) ^ m := by
          ext m; dsimp [b]; rw [show m + k + 2 = (k + 2) + m by omega, pow_add]
        rw [hmul, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      change ∑' j : ℕ, staircasePiece j y ≤ _
      rw [← hsplit, hinit, zero_add]
      exact htail_le.trans_eq hval
    have hratio : f y / y ≤ 1 / 6 := by
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have hb_div : b / a = a := by
        dsimp [a, b]
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (k + 2),
          pow_mul, sq, mul_div_cancel_right₀ _ ha_pos.ne']
      have ha_le : a ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc f y / y ≤ ((4 / 3 : ℝ) * b) / a := div_le_div₀ (by positivity) hfy_le ha_pos hy_gt.le
        _ = (4 / 3 : ℝ) * (b / a) := by ring
        _ = (4 / 3 : ℝ) * a := by rw [hb_div]
        _ ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ 3 := by gcongr
        _ = 1 / 6 := by norm_num
    have h0y : ‖f (0 + y) - f 0 - G (0 + y) y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := h0_nhds hy_ball
    rw [zero_add, hf0, sub_zero] at h0y
    have hGy_eq : G y y = G y 1 * y := by
      have hsmul := (G y).map_smul y (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hsmul
      rw [hsmul, mul_comm]
    rw [hGy_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy_pos] at h0y
    have hlower : (G y 1 - f y / y) * y ≤ |f y - G y 1 * y| := by
      have heq : (G y 1 - f y / y) * y = -(f y - G y 1 * y) := by
        field_simp [hy_pos.ne']; ring
      rw [heq]; exact neg_le_abs _
    have hlt_half : (1 / 2 : ℝ) * y < (G y 1 - f y / y) * y := by nlinarith
    linarith

/-- Pointwise calmness converse via Hahn–Banach (`exists_dual_vector`): every map calm at `x`
admits a locally bounded slanting function at `x`. -/
theorem exists_locallyBounded_hasSlantFuncAt_of_calm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E}
    (hcalm : ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ K * ‖h‖) :
    ∃ G : E → (E →L[ℝ] F),
      HasSlantFuncAt f G x ∧ ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B := by
  classical
  obtain ⟨K, hK, hcalm_bd⟩ := hcalm
  let dual (y : E) (hy : y ≠ x) : StrongDual ℝ E :=
    (exists_dual_vector ℝ (y - x) (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))).choose
  have hdual_spec (y : E) (hy : y ≠ x) : ‖dual y hy‖ = 1 ∧ dual y hy (y - x) = ‖y - x‖ :=
    (exists_dual_vector ℝ (y - x) (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))).choose_spec
  let G : E → (E →L[ℝ] F) := fun y ↦
    if hy : y = x then 0 else (‖y - x‖⁻¹ • dual y hy).smulRight (f y - f x)
  refine ⟨G, ?_, K, hK, ?_⟩
  · rw [hasSlantFuncAt_iff]
    refine tendsto_nhds_of_eventually_eq ?_
    refine eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_
    have hyx : x + h ≠ x := fun heq ↦ hh (add_left_cancel (heq.trans (add_zero x).symm))
    have hGh : G (x + h) h = f (x + h) - f x := by
      dsimp only [G]
      rw [dite_eq_right hyx, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      have hℓh : dual (x + h) hyx h = ‖h‖ := by
        simpa [add_sub_cancel_left] using (hdual_spec (x + h) hyx).2
      rw [hℓh, add_sub_cancel_left, inv_mul_cancel₀ (norm_ne_zero_iff.2 hh), one_smul]
    simp [hGh]
  · have hshift : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 (0 : E)) := by
      simpa [sub_self] using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
    refine (hshift.eventually hcalm_bd).mono fun y hy ↦ ?_
    by_cases hyx : y = x
    · simp [G, hyx, hK]
    · have hy_calm : ‖f y - f x‖ ≤ K * ‖y - x‖ := by simpa using hy
      refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
      dsimp only [G]
      rw [dite_eq_right hyx,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      have hℓv : |dual y hyx v| ≤ ‖v‖ := by
        calc |dual y hyx v| = ‖dual y hyx v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖dual y hyx‖ * ‖v‖ := (dual y hyx).le_opNorm v
          _ = ‖v‖ := by rw [(hdual_spec y hyx).1, one_mul]
      have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      calc ‖y - x‖⁻¹ * |dual y hyx v| * ‖f y - f x‖
          ≤ ‖y - x‖⁻¹ * ‖v‖ * (K * ‖y - x‖) := by gcongr
        _ = K * ‖v‖ := by field_simp [hnorm_pos.ne']

/-- Exact equivalence between local calmness at `x` and existence of a locally bounded slanting
function at `x`. -/
theorem exists_locallyBounded_hasSlantFuncAt_iff_calm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} :
    (∃ G : E → (E →L[ℝ] F), HasSlantFuncAt f G x ∧ ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) ↔
      ∃ K ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ K * ‖h‖ :=
  ⟨fun ⟨_, hf, hG⟩ ↦ hf.calm_of_locallyBounded hG, exists_locallyBounded_hasSlantFuncAt_of_calm⟩

/-- Pointwise calmness converse in terms of `VariationalAnalysis.IsMapCalmAt`: every map calm at
`x` admits a locally bounded slanting function at `x`. -/
theorem exists_locallyBounded_hasSlantFuncAt_of_isMapCalmAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hcalm : VariationalAnalysis.IsMapCalmAt f x) :
    ∃ G : E → (E →L[ℝ] F),
      HasSlantFuncAt f G x ∧ ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B :=
  exists_locallyBounded_hasSlantFuncAt_of_calm (isMapCalmAt_iff_eventually_calm.1 hcalm)

/-- Exact equivalence between `VariationalAnalysis.IsMapCalmAt` and existence of a locally
bounded slanting function at `x`. -/
theorem exists_locallyBounded_hasSlantFuncAt_iff_isMapCalmAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} :
    (∃ G : E → (E →L[ℝ] F), HasSlantFuncAt f G x ∧ ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ‖G y‖ ≤ B) ↔
      VariationalAnalysis.IsMapCalmAt f x :=
  ⟨fun ⟨_, hf, hG⟩ ↦ hf.isMapCalmAt hG, exists_locallyBounded_hasSlantFuncAt_of_isMapCalmAt⟩

end Witnesses

end Optimization
