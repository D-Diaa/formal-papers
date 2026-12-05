module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import PaperLib.Analysis.Complex.AngularDerivative
import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# Upper Half-Plane Stolz Cones, Angular Derivatives, and Julia–Carathéodory Theory

Boundary regularity and non-tangential curve transfer for holomorphic self-maps of the open upper
half-plane `ℂ⁺ = UpperHalfPlane.upperHalfPlaneSet`:

## Main declarations

* `Complex.uhpCone`: the upper half-plane Stolz cone
  `{z : ℂ | 0 < z.im ∧ |z.re - α| < δ * z.im}` at boundary point `α : ℝ` with aperture `δ : ℝ`.
* `Complex.uhpNontangentialFilter`: the non-tangential approach filter
  `⨆ δ > 0, 𝓝[uhpCone α δ] (α : ℂ)` at `α : ℝ` (with closed-aperture cone equivalence
  `Complex.uhpNontangentialFilter_eq_iSup_le` and vertical specialization
  `Filter.Tendsto.uhpVertical`).
* `Complex.HasUHPAngularDerivAt`: upper half-plane angular derivative predicate asserting
  `(f z - L) / (z - α) → c` along `uhpNontangentialFilter α` for `α, L : ℝ` and `c : ℂ`
  (with uniqueness lemmas and witnesses `Complex.hasUHPAngularDerivAt_id` and
  `Complex.not_hasUHPAngularDerivAt_add_I`).
* `Complex.uhpLowerDilation`: the unrestricted lower dilation limit
  `liminf_{z → α, z ∈ ℂ⁺} ENNReal.ofReal ((f z).im / z.im)` valued in `ℝ≥0∞`.
* `Complex.tendsto_uhpCone_of_quotient_pos`: non-tangential curve transfer showing that if
  `γ(t) → α` (`t → 1⁻`) within a Stolz cone, `Im f(γ(t)) > 0`, and
  `(f(γ(t)) - L) / (γ(t) - α) → c > 0`, then `f(γ(t))` eventually stays in a Stolz cone at `L`
  and converges to `L`.
* `Complex.uhp_julia_caratheodory_iff`: the upper half-plane Julia–Carathéodory theorem
  characterizing `uhpLowerDilation f α < ⊤` by the existence of `L : ℝ` and `c > 0` with
  `HasUHPAngularDerivAt f α L c`.
* `Complex.HasUHPAngularDerivAt.eq_uhpLowerDilation`: quantitative identification of the angular
  derivative with `uhpLowerDilation f α` and the non-tangential limit of `deriv f`.
* `Complex.uhpLowerDilation_eq_top_iff_of_vertical`, `Complex.uhpLowerDilation_eq_top_iff`:
  infinite angular derivative dichotomy `uhpLowerDilation f α = ⊤ ↔ ‖(f z - L) / (z - α)‖ → +∞`
  along `uhpNontangentialFilter α`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set Metric
open scoped Topology ENNReal

/-! ### Stolz Cones, Non-tangential Convergence, and UHP Angular Derivatives -/

namespace Complex

/-- The upper half-plane Stolz cone at boundary point `α : ℝ` with aperture `δ : ℝ`:
`{z : ℂ | 0 < z.im ∧ |z.re - α| < δ * z.im}`. -/
def uhpCone (α δ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ |z.re - α| < δ * z.im}

/-- Defining formula for `Complex.uhpCone`. -/
theorem uhpCone_def (α δ : ℝ) :
    uhpCone α δ = {z : ℂ | 0 < z.im ∧ |z.re - α| < δ * z.im} := by
  rw [uhpCone]

/-- Membership characterization for `Complex.uhpCone`. -/
@[simp, grind =]
theorem mem_uhpCone_iff {α δ : ℝ} {z : ℂ} :
    z ∈ uhpCone α δ ↔ 0 < z.im ∧ |z.re - α| < δ * z.im := by
  rw [uhpCone]; rfl

/-- Every Stolz cone lies inside `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpCone_subset_upperHalfPlaneSet (α δ : ℝ) :
    uhpCone α δ ⊆ UpperHalfPlane.upperHalfPlaneSet := fun _ hz ↦ (mem_uhpCone_iff.mp hz).1

/-- Monotonicity of `uhpCone` in the aperture parameter `δ`. -/
theorem uhpCone_mono {α δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    uhpCone α δ₁ ⊆ uhpCone α δ₂ := fun _ hz ↦
  ⟨hz.1, hz.2.trans_le (mul_le_mul_of_nonneg_right h hz.1.le)⟩

/-- Every vertical point `α + i η` (`η > 0`) lies in `uhpCone α δ` for `δ > 0`. -/
theorem add_mul_I_mem_uhpCone {α δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (α : ℂ) + (η : ℂ) * I ∈ uhpCone α δ :=
  ⟨by simpa using hη, by simpa [sub_self, abs_zero] using mul_pos hδ hη⟩

/-- The non-tangential approach filter at `α : ℝ` from the upper half-plane:
`⨆ δ > 0, 𝓝[uhpCone α δ] (α : ℂ)`. -/
def uhpNontangentialFilter (α : ℝ) : Filter ℂ :=
  ⨆ δ > (0 : ℝ), 𝓝[uhpCone α δ] (α : ℂ)

/-- Defining formula for `Complex.uhpNontangentialFilter`. -/
theorem uhpNontangentialFilter_def (α : ℝ) :
    uhpNontangentialFilter α = ⨆ δ > (0 : ℝ), 𝓝[uhpCone α δ] (α : ℂ) := by
  rw [uhpNontangentialFilter]

/-- Taking the supremum over closed-aperture Stolz cones `{z ∈ ℂ⁺ | |z.re - α| ≤ δ * z.im}`
yields the same non-tangential filter `Complex.uhpNontangentialFilter`. -/
theorem uhpNontangentialFilter_eq_iSup_le (α : ℝ) :
    uhpNontangentialFilter α =
      ⨆ δ > (0 : ℝ), 𝓝[{z : ℂ | 0 < z.im ∧ |z.re - α| ≤ δ * z.im}] (α : ℂ) := by
  rw [uhpNontangentialFilter_def]
  refine le_antisymm (iSup₂_mono fun δ _ ↦ nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1, hz.2.le⟩)
    (iSup₂_le fun δ hδ ↦ le_iSup₂_of_le (δ + 1) (by positivity)
      (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1, hz.2.trans_lt (by linarith [hz.1])⟩))

/-- Characterization of convergence along `Complex.uhpNontangentialFilter` via Stolz cones. -/
theorem tendsto_uhpNontangentialFilter_iff {β : Type*} {f : ℂ → β} {α : ℝ} {l : Filter β} :
    Tendsto f (uhpNontangentialFilter α) l ↔
      ∀ δ > (0 : ℝ), Tendsto f (𝓝[uhpCone α δ] (α : ℂ)) l := by
  simp only [uhpNontangentialFilter_def, tendsto_iSup]

private lemma tendsto_add_mul_I_uhpCone (α δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun η : ℝ ↦ (α : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[uhpCone α δ] (α : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds),
    eventually_nhdsWithin_of_forall fun _ hη ↦ add_mul_I_mem_uhpCone hδ hη⟩

private lemma nhdsWithin_uhpCone_neBot {α δ : ℝ} (hδ : 0 < δ) :
    (𝓝[uhpCone α δ] (α : ℂ)).NeBot := (tendsto_add_mul_I_uhpCone α δ hδ).neBot

/-- The non-tangential approach filter `Complex.uhpNontangentialFilter α` is nontrivial. -/
instance neBot_uhpNontangentialFilter (α : ℝ) : NeBot (uhpNontangentialFilter α) := by
  rw [uhpNontangentialFilter_def]
  have := nhdsWithin_uhpCone_neBot (α := α) one_pos
  exact neBot_of_le (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ 𝓝[uhpCone α δ] (α : ℂ)) 1 one_pos)

/-- The non-tangential filter is finer than `𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)`. -/
theorem uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet (α : ℝ) :
    uhpNontangentialFilter α ≤ 𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ) := by
  rw [uhpNontangentialFilter_def]
  exact iSup₂_le fun δ _ ↦ nhdsWithin_mono _ (uhpCone_subset_upperHalfPlaneSet α δ)

/-- Non-tangential convergence at `α` implies vertical convergence along `α + i η` as `η → 0⁺`. -/
theorem _root_.Filter.Tendsto.uhpVertical {β : Type*} {f : ℂ → β} {α : ℝ} {l : Filter β}
    (h : Tendsto f (uhpNontangentialFilter α) l) :
    Tendsto (fun η : ℝ ↦ f ((α : ℂ) + (η : ℂ) * I)) (𝓝[>] (0 : ℝ)) l :=
  (tendsto_uhpNontangentialFilter_iff.mp h 1 one_pos).comp (tendsto_add_mul_I_uhpCone α 1 one_pos)

private lemma sub_ofReal_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    z - (α : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith

private lemma abs_sub_le_mul_norm_sub_of_mem_uhpCone {α δ : ℝ} {z : ℂ}
    (hδ : 0 ≤ δ) (hz : z ∈ uhpCone α δ) (s : ℝ) :
    |α - s| ≤ (δ + 1) * ‖z - (s : ℂ)‖ := by
  have hre : |z.re - s| ≤ ‖z - (s : ℂ)‖ := by simpa using abs_re_le_norm (z - (s : ℂ))
  have him : z.im ≤ ‖z - (s : ℂ)‖ := by
    simpa [abs_of_pos hz.1] using abs_im_le_norm (z - (s : ℂ))
  calc |α - s| = |(α - z.re) + (z.re - s)| := by ring_nf
    _ ≤ |z.re - α| + |z.re - s| := (abs_add_le _ _).trans_eq (by rw [abs_sub_comm])
    _ ≤ δ * ‖z - (s : ℂ)‖ + ‖z - (s : ℂ)‖ :=
        add_le_add (hz.2.le.trans (mul_le_mul_of_nonneg_left him hδ)) hre
    _ = (δ + 1) * ‖z - (s : ℂ)‖ := by ring

private lemma norm_sub_ofReal_le_of_mem_uhpCone {α δ : ℝ} {z : ℂ} (hz : z ∈ uhpCone α δ) :
    ‖z - (α : ℂ)‖ ≤ (δ + 1) * z.im := by
  have h1 := norm_add_le ((z.re - α : ℝ) : ℂ) ((z.im : ℂ) * I)
  have h2 : z - (α : ℂ) = ((z.re - α : ℝ) : ℂ) + (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [← h2, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos hz.1] at h1
  linarith [hz.2]

private lemma re_div_mul_I (z : ℂ) (L : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ((z - (L : ℂ)) / ((η : ℂ) * I)).re = z.im / η := by
  rw [div_eq_mul_inv, mul_inv, inv_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  simp [div_eq_mul_inv, hη]

/-- Upper half-plane **angular derivative** of `f : ℂ → ℂ` at `α : ℝ` with real boundary limit
`L : ℝ` and angular derivative `c : ℂ`: `(f z - L) / (z - α) → c` as `z →_{∠} α`. -/
def HasUHPAngularDerivAt (f : ℂ → ℂ) (α L : ℝ) (c : ℂ) : Prop :=
  Tendsto (fun z : ℂ ↦ (f z - (L : ℂ)) / (z - (α : ℂ))) (uhpNontangentialFilter α) (𝓝 c)

/-- Defining formula for `Complex.HasUHPAngularDerivAt`. -/
theorem hasUHPAngularDerivAt_def (f : ℂ → ℂ) (α L : ℝ) (c : ℂ) :
    HasUHPAngularDerivAt f α L c ↔
      Tendsto (fun z : ℂ ↦ (f z - (L : ℂ)) / (z - (α : ℂ)))
        (uhpNontangentialFilter α) (𝓝 c) := by
  rw [HasUHPAngularDerivAt]

/-- Characterization of `Complex.HasUHPAngularDerivAt`. -/
@[simp, grind =]
theorem hasUHPAngularDerivAt_iff {f : ℂ → ℂ} {α L : ℝ} {c : ℂ} :
    HasUHPAngularDerivAt f α L c ↔
      Tendsto (fun z : ℂ ↦ (f z - (L : ℂ)) / (z - (α : ℂ)))
        (uhpNontangentialFilter α) (𝓝 c) := by
  rw [HasUHPAngularDerivAt]

/-- An angular derivative at `α` implies non-tangential convergence `f z →_{∠} L`. -/
theorem HasUHPAngularDerivAt.tendsto_nontangential {f : ℂ → ℂ} {α L : ℝ} {c : ℂ}
    (h : HasUHPAngularDerivAt f α L c) :
    Tendsto f (uhpNontangentialFilter α) (𝓝 (L : ℂ)) := by
  rw [tendsto_uhpNontangentialFilter_iff]
  intro δ hδ
  have hsub : Tendsto (fun z : ℂ ↦ z - (α : ℂ)) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using ((tendsto_id (x := 𝓝 (α : ℂ))).mono_left
      (nhdsWithin_le_nhds (s := uhpCone α δ))).sub (tendsto_const_nhds (x := (α : ℂ)))
  have hadd : Tendsto (fun z : ℂ ↦ (L : ℂ) + (z - (α : ℂ)) * ((f z - (L : ℂ)) / (z - (α : ℂ))))
      (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 (L : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (L : ℂ))).add
      (hsub.mul (tendsto_uhpNontangentialFilter_iff.mp (hasUHPAngularDerivAt_iff.mp h) δ hδ))
  refine hadd.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  rw [mul_div_cancel₀ _ (sub_ofReal_ne_zero_of_im_pos hz.1 α), add_sub_cancel]

/-- Uniqueness of the boundary limit `L` in `Complex.HasUHPAngularDerivAt`. -/
theorem HasUHPAngularDerivAt.unique_limit {f : ℂ → ℂ} {α L₁ L₂ : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasUHPAngularDerivAt f α L₁ c₁) (h₂ : HasUHPAngularDerivAt f α L₂ c₂) : L₁ = L₂ := by
  exact_mod_cast tendsto_nhds_unique h₁.tendsto_nontangential h₂.tendsto_nontangential

/-- Uniqueness of the angular derivative `c` in `Complex.HasUHPAngularDerivAt`. -/
theorem HasUHPAngularDerivAt.unique_deriv {f : ℂ → ℂ} {α L₁ L₂ : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasUHPAngularDerivAt f α L₁ c₁) (h₂ : HasUHPAngularDerivAt f α L₂ c₂) : c₁ = c₂ := by
  obtain rfl := h₁.unique_limit h₂
  exact tendsto_nhds_unique (hasUHPAngularDerivAt_iff.mp h₁) (hasUHPAngularDerivAt_iff.mp h₂)

/-- Positive witness for `Complex.HasUHPAngularDerivAt`: `id` has angular derivative `1` at `α`. -/
theorem hasUHPAngularDerivAt_id (α : ℝ) : HasUHPAngularDerivAt id α α 1 :=
  hasUHPAngularDerivAt_iff.mpr <| tendsto_uhpNontangentialFilter_iff.mpr fun _ _ ↦
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ by
      change (1 : ℂ) = (z - (α : ℂ)) / (z - (α : ℂ))
      exact (div_self (sub_ofReal_ne_zero_of_im_pos hz.1 α)).symm)

/-- Negative witness for `Complex.HasUHPAngularDerivAt`: `z ↦ z + I` has no real boundary limit
at `0`. -/
theorem not_hasUHPAngularDerivAt_add_I (L : ℝ) (c : ℂ) :
    ¬ HasUHPAngularDerivAt (fun z : ℂ ↦ z + I) 0 L c := fun h ↦ by
  have h0 : Tendsto (fun z : ℂ ↦ z) (uhpNontangentialFilter 0) (𝓝 (0 : ℂ)) :=
    (tendsto_id (x := 𝓝 (0 : ℂ))).mono_left
      ((uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet 0).trans nhdsWithin_le_nhds)
  have him := congrArg Complex.im
    (tendsto_nhds_unique h.tendsto_nontangential (by simpa using h0.add tendsto_const_nhds))
  simp at him

/-- The unrestricted **lower dilation limit** on the upper half-plane at `α : ℝ`:
`liminf_{z → α, z ∈ ℂ⁺} ENNReal.ofReal ((f z).im / z.im)`. -/
def uhpLowerDilation (f : ℂ → ℂ) (α : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun z : ℂ ↦ ENNReal.ofReal ((f z).im / z.im))
    (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ))

/-- Defining formula for `Complex.uhpLowerDilation`. -/
theorem uhpLowerDilation_def (f : ℂ → ℂ) (α : ℝ) :
    uhpLowerDilation f α =
      Filter.liminf (fun z : ℂ ↦ ENNReal.ofReal ((f z).im / z.im))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) := by
  rw [uhpLowerDilation]

/-- **Curve non-tangential transfer**: if `γ(t) → α` within a Stolz cone as `t → 1⁻`,
`Im f(γ(t)) > 0`, and `(f(γ(t)) - L) / (γ(t) - α) → c > 0` (`L, c : ℝ`), then `f(γ(t))`
eventually stays inside a Stolz cone at `L` and converges to `L`. -/
theorem tendsto_uhpCone_of_quotient_pos {f : ℂ → ℂ} {γ : ℝ → ℂ} {α L c δ : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hγ_lim : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 (α : ℂ)))
    (hγ_cone : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ uhpCone α δ)
    (hf_im : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < (f (γ t)).im)
    (hq : Tendsto (fun t ↦ (f (γ t) - (L : ℂ)) / (γ t - (α : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (c : ℂ))) :
    ∃ δ' > 0, (∀ᶠ t in 𝓝[<] (1 : ℝ), f (γ t) ∈ uhpCone L δ') ∧
      Tendsto (f ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 (L : ℂ)) := by
  have hlim : Tendsto (f ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 (L : ℂ)) := by
    have hadd : Tendsto (fun t ↦ (L : ℂ) + (γ t - (α : ℂ)) * ((f (γ t) - (L : ℂ)) /
        (γ t - (α : ℂ)))) (𝓝[<] (1 : ℝ)) (𝓝 (L : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (L : ℂ))).add
        ((hγ_lim.sub (tendsto_const_nhds (x := (α : ℂ)))).mul hq)
    refine hadd.congr' (hγ_cone.mono fun t ht ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mul_div_cancel₀ _ (sub_ofReal_ne_zero_of_im_pos ht.1 α), add_sub_cancel]
  set δ' : ℝ := 4 * (2 * c * δ + 1) / c + 1
  refine ⟨δ', by positivity, ?_, hlim⟩
  have hre_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      |((f (γ t) - (L : ℂ)) / (γ t - (α : ℂ))).re - c| < min (c / 2) c := by
    have hre := (Complex.continuous_re.tendsto (c : ℂ)).comp hq
    simp only [Complex.ofReal_re, Function.comp_def] at hre
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hre _ (lt_min (half_pos hc) hc)
  have him_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      |((f (γ t) - (L : ℂ)) / (γ t - (α : ℂ))).im| < min (c / (4 * δ)) 1 := by
    have him := (Complex.continuous_im.tendsto (c : ℂ)).comp hq
    simp only [Complex.ofReal_im, Function.comp_def] at him
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.mp him _ (lt_min (by positivity) one_pos)
  filter_upwards [hγ_cone, hf_im, hre_ev, him_ev] with t ht hfim hqr hqi
  refine ⟨hfim, ?_⟩
  set q : ℂ := (f (γ t) - (L : ℂ)) / (γ t - (α : ℂ))
  have hprod : f (γ t) - (L : ℂ) = q * (γ t - (α : ℂ)) :=
    (div_mul_cancel₀ _ (sub_ofReal_ne_zero_of_im_pos ht.1 α)).symm
  have hf_re : (f (γ t)).re - L = q.re * ((γ t).re - α) - q.im * (γ t).im := by
    simpa [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im] using
      congrArg Complex.re hprod
  have hf_im_eq : (f (γ t)).im = q.re * (γ t).im + q.im * ((γ t).re - α) := by
    simpa [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re] using
      congrArg Complex.im hprod
  have hqr_lo : c / 2 < q.re := by linarith [(abs_lt.mp hqr).1, min_le_left (c / 2) c]
  have hqr_hi : |q.re| < 2 * c := abs_lt.mpr
    ⟨by linarith [(abs_lt.mp hqr).1, min_le_right (c / 2) c],
     by linarith [(abs_lt.mp hqr).2, min_le_right (c / 2) c]⟩
  have hqi_1 : |q.im| < 1 := lt_of_lt_of_le hqi (min_le_right _ _)
  have hqi_mul : |q.im| * δ < c / 4 := by
    have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hqi (min_le_left _ _)) hδ
    rwa [show c / (4 * δ) * δ = c / 4 by field_simp [hδ.ne']] at this
  have him_lb : (c / 4) * (γ t).im ≤ (f (γ t)).im := by
    have : -(q.im * ((γ t).re - α)) ≤ |q.im| * (δ * (γ t).im) :=
      (neg_le_abs _).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)))
    nlinarith [ht.1]
  have hre_ub : |(f (γ t)).re - L| ≤ (2 * c * δ + 1) * (γ t).im := by
    rw [hf_re]
    calc |q.re * ((γ t).re - α) - q.im * (γ t).im|
        ≤ |q.re| * |(γ t).re - α| + |q.im| * |(γ t).im| := by
          simpa [abs_mul] using abs_sub (q.re * ((γ t).re - α)) (q.im * (γ t).im)
      _ ≤ (2 * c) * (δ * (γ t).im) + 1 * (γ t).im := by
          rw [abs_of_pos ht.1]
          exact add_le_add (mul_le_mul hqr_hi.le ht.2.le (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hqi_1.le ht.1.le)
      _ = (2 * c * δ + 1) * (γ t).im := by ring
  have hδ'_lt : 2 * c * δ + 1 < δ' * (c / 4) := by
    dsimp only [δ']; field_simp [hc.ne']; linarith
  have him_ub : δ' * (c / 4 * (γ t).im) ≤ δ' * (f (γ t)).im :=
    mul_le_mul_of_nonneg_left him_lb (by positivity)
  linarith [mul_lt_mul_of_pos_right hδ'_lt ht.1]

/-! #### UHP Julia–Carathéodory Theorem -/

private lemma measurable_inv_ofReal_norm_sq (z : ℂ) :
    Measurable (fun s : ℝ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) :=
  ((continuous_const.sub Complex.continuous_ofReal).norm.pow 2).measurable.ennreal_ofReal.inv

private lemma measurable_inv_ofReal_sub_sq (α : ℝ) :
    Measurable (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) :=
  ((continuous_const.sub continuous_id).pow 2).measurable.ennreal_ofReal.inv

private lemma tendsto_inv_ofReal_norm_sq {α s : ℝ} {l : Filter ℂ} (hl : l ≤ 𝓝 (α : ℂ)) :
    Tendsto (fun z : ℂ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) l
      (𝓝 ((ENNReal.ofReal ((α - s) ^ 2))⁻¹)) := by
  have h1 : Tendsto (fun z : ℂ ↦ ‖z - (s : ℂ)‖ ^ 2) l (𝓝 ((α - s) ^ 2)) := by
    refine ((((continuousAt_id (x := (α : ℂ))).sub
      (continuousAt_const (y := (s : ℂ)))).norm.tendsto.mono_left hl).pow 2).trans_eq ?_
    change 𝓝 (‖(α : ℂ) - (s : ℂ)‖ ^ 2) = 𝓝 ((α - s) ^ 2)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (continuous_inv.tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp h1)

private lemma lintegral_inv_norm_sq_le_liminf (ν : Measure ℝ) (α : ℝ) {l : Filter ℂ}
    [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (α : ℂ)) :
    ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν ≤
      Filter.liminf (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν) l := by
  have hlim (s : ℝ) : Filter.liminf (fun z : ℂ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) l =
      (ENNReal.ofReal ((α - s) ^ 2))⁻¹ := (tendsto_inv_ofReal_norm_sq hl).liminf_eq
  simp_rw [← hlim]
  exact lintegral_liminf_le measurable_inv_ofReal_norm_sq

private lemma lintegral_inv_norm_sq_liminf_and_nontangential (ν : Measure ℝ) (α : ℝ) :
    Filter.liminf (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) =
      ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν ∧
    Tendsto (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (uhpNontangentialFilter α) (𝓝 (∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν)) := by
  let J : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν
  let c : ℝ≥0∞ := ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν
  have hneBot : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)).NeBot :=
    (uhpNontangentialFilter α).neBot_of_le
      (uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)
  have hlo := lintegral_inv_norm_sq_le_liminf ν α
    (nhdsWithin_le_nhds (s := UpperHalfPlane.upperHalfPlaneSet))
  have hhi : Filter.liminf J (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) ≤ c := by
    refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    have hvert : Tendsto (fun η : ℝ ↦ (α : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) :=
      (tendsto_add_mul_I_uhpCone α 1 one_pos).mono_right
        (nhdsWithin_mono _ (uhpCone_subset_upperHalfPlaneSet α 1))
    rw [frequently_iff]; intro U hU
    obtain ⟨η, hηU, -⟩ := ((hvert.eventually hU).and self_mem_nhdsWithin).exists
    refine ⟨(α : ℂ) + (η : ℂ) * I, hηU, lintegral_mono fun s ↦
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)⟩
    have hnorm : ‖((α : ℂ) + (η : ℂ) * I) - (s : ℂ)‖ ^ 2 = (α - s) ^ 2 + η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    rw [hnorm]; linarith [sq_nonneg η]
  refine ⟨le_antisymm hhi hlo, tendsto_uhpNontangentialFilter_iff.mpr fun δ hδ ↦ ?_⟩
  have := nhdsWithin_uhpCone_neBot (α := α) hδ
  by_cases hc : c = ⊤
  · have htop : Filter.liminf J (𝓝[uhpCone α δ] (α : ℂ)) = ⊤ :=
      top_le_iff.mp (hc ▸ lintegral_inv_norm_sq_le_liminf ν α nhdsWithin_le_nhds)
    change Tendsto J (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 c); rw [hc]
    exact tendsto_order.mpr ⟨fun b hb ↦ eventually_lt_of_lt_liminf (by rwa [htop]),
      fun _ hb ↦ absurd hb not_top_lt⟩
  · have hα : ν {α} = 0 := by
      by_contra hne
      exact hc (top_le_iff.mp <| calc
        ⊤ = (ENNReal.ofReal ((α - α) ^ 2))⁻¹ * ν {α} := by simp [ENNReal.top_mul hne]
        _ = ∫⁻ s in ({α} : Set ℝ), (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν :=
            (lintegral_singleton (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) α).symm
        _ ≤ c := setLIntegral_le_lintegral _ _)
    have hae : ∀ᵐ s : ℝ ∂ν, s ≠ α := mem_ae_iff.mpr (by rw [Set.compl_ofPred]; simpa using hα)
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun s ↦ ENNReal.ofReal ((δ + 1) ^ 2) * (ENNReal.ofReal ((α - s) ^ 2))⁻¹)
      (Eventually.of_forall measurable_inv_ofReal_norm_sq) ?_ ?_
      (hae.mono fun s _ ↦ tendsto_inv_ofReal_norm_sq (nhdsWithin_le_nhds (s := uhpCone α δ)))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have htri := abs_sub_le_mul_norm_sub_of_mem_uhpCone hδ.le hz
      filter_upwards [hae] with s (hs : s ≠ α)
      have hsq : (α - s) ^ 2 ≤ (δ + 1) ^ 2 * ‖z - (s : ℂ)‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (htri s) 2
      have hpos_s : 0 < (α - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs))
      have hpos_z : 0 < ‖z - (s : ℂ)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz.1 s))
      rw [← ENNReal.ofReal_inv_of_pos hpos_z, ← ENNReal.ofReal_inv_of_pos hpos_s,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_iff_one_le_mul₀ hpos_z, ← div_eq_mul_inv, div_mul_eq_mul_div, one_le_div hpos_s]
      linarith
    · rw [lintegral_const_mul _ (measurable_inv_ofReal_sub_sq α)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc

private lemma uhp_pick_dilation_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    (α : ℝ) :
    Tendsto (fun z : ℂ ↦ ENNReal.ofReal ((f z).im / z.im)) (uhpNontangentialFilter α)
      (𝓝 (uhpLowerDilation f α)) := by
  obtain ⟨ρ, b, _, hb, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hf
    (fun z hz ↦ (hmaps hz : 0 < (f z).im).le)
  let dρ : Measure ℝ := ρ.withDensity (fun s ↦ ENNReal.ofReal (1 + s ^ 2))
  have hid (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      ENNReal.ofReal ((f z).im / z.im) =
        ENNReal.ofReal b + ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂dρ := by
    have hint := TauCeti.integrable_nevanlinnaKernel hz ρ
    have hswap : (∫ s, TauCeti.nevanlinnaKernel z s ∂ρ).im =
        ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ := by
      simpa [Function.comp_def] using (Complex.imCLM.integral_comp_comm hint).symm
    have him := congrArg Complex.im (hrep z hz)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, add_zero, zero_mul] at him
    rw [hswap] at him
    have hker_pt (s : ℝ) : (TauCeti.nevanlinnaKernel z s).im / z.im =
        (1 + s ^ 2) / ‖z - (s : ℂ)‖ ^ 2 := by
      rw [TauCeti.nevanlinnaKernel_im, Complex.normSq_eq_norm_sq, norm_sub_rev]
      field_simp [(show (0 : ℝ) < z.im from hz).ne']
    have hker : ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ =
        z.im * ∫ s, (1 + s ^ 2) / ‖z - (s : ℂ)‖ ^ 2 ∂ρ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only; rw [← hker_pt s, mul_div_cancel₀ _ (show z.im ≠ 0 from hz.ne')])
    have him_div : (f z).im / z.im = b + ∫ s, (1 + s ^ 2) / ‖z - (s : ℂ)‖ ^ 2 ∂ρ := by
      rw [him, hker, add_div, Complex.ofReal_re,
        mul_div_cancel_right₀ _ (show z.im ≠ 0 from hz.ne'),
        mul_div_cancel_left₀ _ (show z.im ≠ 0 from hz.ne')]
    have hint2 : Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ‖z - (s : ℂ)‖ ^ 2) ρ :=
      (hint.im.div_const z.im).congr (ae_of_all _ hker_pt)
    rw [him_div, ENNReal.ofReal_add hb (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ by positivity),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_inv_ofReal_norm_sq z)]
    congr 1; refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
    have hpos_z : 0 < ‖z - (s : ℂ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz s))
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hpos_z]; rfl
  have hliminf : uhpLowerDilation f α =
      ENNReal.ofReal b + ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂dρ := by
    rw [uhpLowerDilation_def, liminf_congr (eventually_nhdsWithin_of_forall hid)]
    have hneBot : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)).NeBot :=
      (uhpNontangentialFilter α).neBot_of_le
        (uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)
    have hle : ENNReal.ofReal b ≤ Filter.liminf (fun z ↦ ENNReal.ofReal b +
        ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂dρ)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) :=
      le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_self_add)
    have hsub := ENNReal.liminf_sub_const (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ))
      (fun z ↦ ENNReal.ofReal b + ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂dρ)
      (ENNReal.ofReal b)
    simp_rw [ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top] at hsub
    rw [← (lintegral_inv_norm_sq_liminf_and_nontangential dρ α).1, hsub, add_tsub_cancel_of_le hle]
  rw [hliminf]
  refine (Tendsto.add tendsto_const_nhds
    (lintegral_inv_norm_sq_liminf_and_nontangential dρ α).2).congr' ?_
  filter_upwards [(uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α) self_mem_nhdsWithin]
    with z hz
  exact (hid z hz).symm

private def cayleyAt (α : ℝ) (z : ℂ) : ℂ := (z - (α : ℂ) - I) / (z - (α : ℂ) + I)

private def cayleyAtInv (α : ℝ) (w : ℂ) : ℂ := (α : ℂ) + I * (1 + w) / (1 - w)

private def cayleyConj (f : ℂ → ℂ) (α : ℝ) (w : ℂ) : ℂ := cayleyAt 0 (f (cayleyAtInv α w))

private lemma sub_ofReal_add_I_ne_zero {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    z - (α : ℂ) + I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith

private lemma one_sub_ne_zero_of_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  fun h ↦ (mem_ball_zero_iff.mp hw).ne (by rw [← sub_eq_zero.mp h, norm_one])

private lemma one_sub_norm_sq_cayleyAt {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    1 - ‖cayleyAt α z‖ ^ 2 = 4 * z.im / ‖z - (α : ℂ) + I‖ ^ 2 := by
  rw [cayleyAt, norm_div, div_pow,
    one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_add_I_ne_zero hz α))).ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, sub_zero, add_zero, Complex.sub_im, Complex.add_im,
    Complex.ofReal_im, Complex.I_im]
  ring

private lemma mapsTo_cayleyAt (α : ℝ) :
    MapsTo (cayleyAt α) UpperHalfPlane.upperHalfPlaneSet (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff]
  have hpos : 0 < 1 - ‖cayleyAt α z‖ ^ 2 := by
    rw [one_sub_norm_sq_cayleyAt hz α]
    exact div_pos (by linarith [show 0 < z.im from hz])
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_add_I_ne_zero hz α)))
  nlinarith [norm_nonneg (cayleyAt α z)]

private lemma im_cayleyAtInv (w : ℂ) (α : ℝ) :
    (cayleyAtInv α w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [cayleyAtInv, Complex.add_im, Complex.ofReal_im, zero_add, mul_div_assoc,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    zero_add, Complex.sub_im, zero_sub, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma mapsTo_cayleyAtInv (α : ℝ) :
    MapsTo (cayleyAtInv α) (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
  change 0 < (cayleyAtInv α w).im; rw [im_cayleyAtInv w α]
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  exact div_pos (by nlinarith [norm_nonneg w])
    (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_ball hw)))

private lemma cayleyAtInv_cayleyAt {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    cayleyAtInv α (cayleyAt α z) = z := by
  rw [cayleyAtInv, cayleyAt]; field_simp [sub_ofReal_add_I_ne_zero hz α]; ring

private lemma cayleyAt_cayleyAtInv {w : ℂ} (hw : w ≠ 1) (α : ℝ) :
    cayleyAt α (cayleyAtInv α w) = w := by
  have h1 : cayleyAtInv α w - (α : ℂ) - I = 2 * I * w / (1 - w) := by
    rw [cayleyAtInv]; field_simp [sub_ne_zero.mpr hw.symm]; ring
  have h2 : cayleyAtInv α w - (α : ℂ) + I = 2 * I / (1 - w) := by
    rw [cayleyAtInv]; field_simp [sub_ne_zero.mpr hw.symm]; ring
  rw [cayleyAt, h1, h2, div_div_div_cancel_right₀ (sub_ne_zero.mpr hw.symm),
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero I_ne_zero)]

private lemma differentiableOn_cayleyConj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    (α : ℝ) : DifferentiableOn ℂ (cayleyConj f α) (ball (0 : ℂ) 1) :=
  ((((differentiableOn_id.sub_const _).sub_const _).div
    ((differentiableOn_id.sub_const _).add_const _) fun _ hz ↦ sub_ofReal_add_I_ne_zero hz 0).comp
    (hf.comp ((differentiableOn_const _).add
      (((differentiableOn_const _).mul ((differentiableOn_const _).add differentiableOn_id)).div
        ((differentiableOn_const _).sub differentiableOn_id) fun _ hw ↦ one_sub_ne_zero_of_ball hw))
      (mapsTo_cayleyAtInv α))
    (fun _ hw ↦ hmaps (mapsTo_cayleyAtInv α hw)))

private lemma mapsTo_cayleyConj {f : ℂ → ℂ}
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    (α : ℝ) : MapsTo (cayleyConj f α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun _ hw ↦ mapsTo_cayleyAt 0 (hmaps (mapsTo_cayleyAtInv α hw))

private lemma hasDerivAt_cayleyAtInv0 {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasDerivAt (cayleyAtInv 0) (2 * I / (1 - w) ^ 2) w := by
  have h1 : HasDerivAt (fun x : ℂ ↦ I * (1 + x) / (1 - x))
      ((I * 1 * (1 - w) - I * (1 + w) * (0 - 1)) / (1 - w) ^ 2) w :=
    ((((hasDerivAt_id w).const_add 1).const_mul I).div
      ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)) (one_sub_ne_zero_of_ball hw))
  exact ((h1.const_add (0 : ℂ)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [cayleyAtInv])

private lemma hasDerivAt_cayleyAt (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cayleyAt α) (2 * I / (z - (α : ℂ) + I) ^ 2) z :=
  ((((hasDerivAt_id z).sub_const (α : ℂ)).sub_const I).div
    (((hasDerivAt_id z).sub_const (α : ℂ)).add_const I)
    (sub_ofReal_add_I_ne_zero hz α)).congr_deriv (by simp only [id_eq]; ring)

private lemma tendsto_sub_add_I_uhpCone (α δ : ℝ) :
    Tendsto (fun z : ℂ ↦ z - (α : ℂ) + I) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 I) := by
  have h1 : Tendsto (fun z : ℂ ↦ z - (α : ℂ)) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (α : ℂ))).mono_left
      (nhdsWithin_le_nhds (s := uhpCone α δ))).sub (tendsto_const_nhds (x := (α : ℂ)))
  simpa using h1.add (tendsto_const_nhds (x := I))

private lemma add_I_mul_sub_I (L : ℝ) :
    ((L : ℂ) + I) * ((L : ℂ) - I) = ((L ^ 2 + 1 : ℝ) : ℂ) := by
  push_cast; ring_nf; rw [I_sq]; ring

private lemma tendsto_cayleyAt_ball (α : ℝ) :
    Tendsto (cayleyAt α) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ))
      (𝓝[ball (0 : ℂ) 1] (-1)) := by
  have hcont : ContinuousAt (cayleyAt α) (α : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).div
      ((continuousAt_id.sub continuousAt_const).add continuousAt_const) (by simp)
  have hself : cayleyAt α (α : ℂ) = -1 := by
    rw [cayleyAt, sub_self, zero_sub, zero_add, neg_div, div_self I_ne_zero]
  exact tendsto_nhdsWithin_iff.mpr ⟨hself ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hz ↦ mapsTo_cayleyAt α hz⟩

private lemma tendsto_cayleyAt_stolz {α δ : ℝ} (hδ : 0 < δ) :
    Tendsto (cayleyAt α) (𝓝[uhpCone α δ] (α : ℂ))
      (𝓝[stolzRegion (-1) (2 * (δ + 1))] (-1)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_cayleyAt_ball α).mono_left
        (nhdsWithin_mono _ (uhpCone_subset_upperHalfPlaneSet α δ))).mono_right
      nhdsWithin_le_nhds, ?_⟩
  have hball : ∀ᶠ z in 𝓝[uhpCone α δ] (α : ℂ), z ∈ uhpCone α δ ∧ z ∈ ball (α : ℂ) (1 / 2) :=
    eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds (α : ℂ) (by positivity : (0 : ℝ) < 1 / 2)))
  refine hball.mono fun z ⟨hz_cone, hz_ball⟩ ↦ ?_
  have hz_norm : ‖z - (α : ℂ)‖ < 1 / 2 := by
    simpa [Complex.dist_eq] using mem_ball_iff_norm.mp hz_ball
  have hza_le := norm_sub_ofReal_le_of_mem_uhpCone hz_cone
  rw [mem_uhpCone_iff] at hz_cone; rw [mem_stolzRegion_iff]
  refine ⟨mapsTo_cayleyAt α hz_cone.1, ?_⟩
  have hne := sub_ofReal_add_I_ne_zero hz_cone.1 α
  have hnum_eq : -1 - cayleyAt α z = -2 * (z - (α : ℂ)) / (z - (α : ℂ) + I) := by
    rw [cayleyAt]; field_simp [hne]; ring
  have hnum_norm : ‖-1 - cayleyAt α z‖ = 2 * ‖z - (α : ℂ)‖ / ‖z - (α : ℂ) + I‖ := by
    rw [hnum_eq, norm_div, norm_mul, show (-2 : ℂ) = -((2 : ℝ) : ℂ) by norm_num,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden_lb : 2 * z.im / ‖z - (α : ℂ) + I‖ ^ 2 ≤ 1 - ‖cayleyAt α z‖ := by
    have h1 := one_sub_norm_sq_cayleyAt hz_cone.1 α
    rw [show 1 - ‖cayleyAt α z‖ ^ 2 = (1 + ‖cayleyAt α z‖) * (1 - ‖cayleyAt α z‖) by ring,
      eq_div_iff (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'] at h1
    rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne))]
    have : ‖cayleyAt α z‖ < 1 := mem_ball_zero_iff.mp (mapsTo_cayleyAt α hz_cone.1)
    nlinarith [norm_nonneg (cayleyAt α z)]
  have hzai_lt : ‖z - (α : ℂ) + I‖ < 3 / 2 :=
    (norm_add_le _ _).trans_lt (by rw [Complex.norm_I]; linarith)
  have hpos_d : 0 < ‖z - (α : ℂ) + I‖ := norm_pos_iff.mpr hne
  rw [hnum_norm]
  have hstep : 2 * ‖z - (α : ℂ)‖ / ‖z - (α : ℂ) + I‖ <
      2 * (δ + 1) * (2 * z.im / ‖z - (α : ℂ) + I‖ ^ 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ hpos_d (sq_pos_of_pos hpos_d)]
    have hmul1 : 2 * ‖z - (α : ℂ)‖ * ‖z - (α : ℂ) + I‖ ^ 2 ≤
        2 * ((δ + 1) * z.im) * ‖z - (α : ℂ) + I‖ ^ 2 := by gcongr
    have hsq_lt : ‖z - (α : ℂ) + I‖ ^ 2 < 2 * ‖z - (α : ℂ) + I‖ := by nlinarith
    have hmul2 : 2 * ((δ + 1) * z.im) * ‖z - (α : ℂ) + I‖ ^ 2 <
        2 * (δ + 1) * (2 * z.im) * ‖z - (α : ℂ) + I‖ := by
      have : 0 < 2 * ((δ + 1) * z.im) := mul_pos two_pos (mul_pos (by linarith) hz_cone.1)
      linarith [mul_lt_mul_of_pos_left hsq_lt this]
    exact hmul1.trans_lt hmul2
  exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left hden_lb (by positivity))

private lemma tendsto_cayleyAtInv_uhpCone (α : ℝ) {M : ℝ} (hM : 1 < M) :
    Tendsto (cayleyAtInv α) (𝓝[stolzRegion (-1) M] (-1))
      (𝓝[uhpCone α (2 * M + 1)] (α : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : ContinuousAt (cayleyAtInv α) (-1) :=
      continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (by norm_num))
    rw [← show cayleyAtInv α (-1) = (α : ℂ) by simp [cayleyAtInv]]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [mem_stolzRegion_iff] at hw; rw [mem_uhpCone_iff]
    refine ⟨mapsTo_cayleyAtInv α hw.1, ?_⟩
    rw [im_cayleyAtInv w α]
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hre : |(cayleyAtInv α w).re - α| ≤ ‖-1 - w‖ / ‖1 - w‖ := by
      have h1 : |(cayleyAtInv α w).re - α| ≤ ‖cayleyAtInv α w - (α : ℂ)‖ := by
        simpa using abs_re_le_norm (cayleyAtInv α w - (α : ℂ))
      have h2 : cayleyAtInv α w - (α : ℂ) = -I * (-1 - w) / (1 - w) := by rw [cayleyAtInv]; ring
      rwa [h2, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul] at h1
    have h1w_lt : ‖1 - w‖ < 2 := (norm_sub_le _ _).trans_lt (by rw [norm_one]; linarith)
    have hpos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_ball hw.1)
    rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos hpos)]
    calc |(cayleyAtInv α w).re - α| * ‖1 - w‖ ^ 2
        ≤ (‖-1 - w‖ / ‖1 - w‖) * ‖1 - w‖ ^ 2 := mul_le_mul_of_nonneg_right hre (by positivity)
      _ = ‖-1 - w‖ * ‖1 - w‖ := by field_simp [hpos.ne']
      _ < (M * (1 - ‖w‖)) * 2 :=
          (mul_lt_mul_of_pos_right hw.2 hpos).trans_le
            (mul_le_mul_of_nonneg_left h1w_lt.le (by positivity))
      _ ≤ 2 * M * (1 - ‖w‖ ^ 2) := by
          have : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
          nlinarith
      _ < (2 * M + 1) * (1 - ‖w‖ ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) (by nlinarith [norm_nonneg w])

private lemma uhpLowerDilation_eq_of_hasUHPAngularDerivAt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    {α L c : ℝ} (hang : HasUHPAngularDerivAt f α L (c : ℂ)) :
    ENNReal.ofReal c = uhpLowerDilation f α := by
  have hre := (Complex.continuous_re.tendsto (c : ℂ)).comp
    (hasUHPAngularDerivAt_iff.mp hang).uhpVertical
  simp only [Complex.ofReal_re, Function.comp_def] at hre
  have hvert : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((f ((α : ℂ) + (η : ℂ) * I)).im /
      ((α : ℂ) + (η : ℂ) * I).im)) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal c)) := by
    refine (ENNReal.continuous_ofReal.tendsto c).comp (hre.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    simpa [add_sub_cancel_left] using re_div_mul_I (f ((α : ℂ) + (η : ℂ) * I)) L hη.ne'
  exact tendsto_nhds_unique hvert (uhp_pick_dilation_eq hf hmaps α).uhpVertical

private lemma sub_cayley_quot_eq {z u η : ℂ} {α : ℝ}
    (hza : z - (α : ℂ) ≠ 0) (hzai : z - (α : ℂ) + I ≠ 0)
    (h1u : 1 - u ≠ 0) (h1η : 1 - η ≠ 0) :
    (cayleyAtInv 0 u - cayleyAtInv 0 η) / (z - (α : ℂ)) =
      (4 * I / ((1 - u) * (1 - η) * (z - (α : ℂ) + I))) *
        ((η - u) / (-1 - cayleyAt α z)) := by
  have hmc : -1 - cayleyAt α z = -2 * (z - (α : ℂ)) / (z - (α : ℂ) + I) := by
    rw [cayleyAt]; field_simp [hzai]; ring
  have hsub_inv : cayleyAtInv 0 u - cayleyAtInv 0 η =
      2 * I * (u - η) / ((1 - u) * (1 - η)) := by
    simp only [cayleyAtInv, Complex.ofReal_zero, zero_add]; field_simp [h1u, h1η]; ring
  rw [hmc, hsub_inv]; field_simp [hza, hzai, h1u, h1η]; ring

private lemma ne_one_of_hasAngularDerivAt_cayleyConj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    {α δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hlt : uhpLowerDilation f α < ⊤)
    {η : ℂ} (hang_φ : HasAngularDerivAt (cayleyConj f α) (-1) η
      (starRingEnd ℂ (-1) * η * (δ₀ : ℂ))) :
    η ≠ 1 := by
  have hφ_diff := differentiableOn_cayleyConj hf hmaps α
  have hφ_maps := mapsTo_cayleyConj hmaps α
  have hneBot_uhp : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)).NeBot :=
    (uhpNontangentialFilter α).neBot_of_le
      (uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)
  intro hη1; subst hη1
  have hj := julia_lemma_of_hasAngularDerivAt hφ_diff hφ_maps hang_φ
  have hnorm_c : ‖starRingEnd ℂ (-1) * 1 * (δ₀ : ℂ)‖ = δ₀ := by simp [abs_of_pos hδ₀_pos]
  have hle_all : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ENNReal.ofReal ((δ₀ * ‖z - (α : ℂ)‖ ^ 2)⁻¹) ≤ ENNReal.ofReal ((f z).im / z.im) := by
    intro z hz; refine ENNReal.ofReal_le_ofReal ?_
    have hfz : 0 < (f z).im := hmaps hz
    have hjz := hj (cayleyAt α z) (mapsTo_cayleyAt α hz)
    have hφw : cayleyConj f α (cayleyAt α z) = cayleyAt 0 (f z) := by
      dsimp only [cayleyConj]; rw [cayleyAtInv_cayleyAt hz α]
    rw [hφw, hnorm_c] at hjz
    have h_lhs : ‖1 - cayleyAt 0 (f z)‖ ^ 2 / (1 - ‖cayleyAt 0 (f z)‖ ^ 2) =
        ((f z).im)⁻¹ := by
      have hne0 : f z + I ≠ 0 := by simpa using sub_ofReal_add_I_ne_zero hfz 0
      have h1 : 1 - cayleyAt 0 (f z) = 2 * I / (f z + I) := by
        rw [cayleyAt]; simp only [Complex.ofReal_zero, sub_zero]; field_simp [hne0]; ring
      have h2 : ‖1 - cayleyAt 0 (f z)‖ ^ 2 = 4 / ‖f z + I‖ ^ 2 := by
        rw [h1, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, div_pow]
        norm_num
      have h3 := one_sub_norm_sq_cayleyAt hfz 0
      simp only [Complex.ofReal_zero, sub_zero] at h3
      rw [h2, h3]; field_simp [hfz.ne', (norm_pos_iff.mpr hne0).ne']
    have h_rhs : ‖-1 - cayleyAt α z‖ ^ 2 / (1 - ‖cayleyAt α z‖ ^ 2) =
        ‖z - (α : ℂ)‖ ^ 2 / z.im := by
      have hne := sub_ofReal_add_I_ne_zero hz α
      have h1 : -1 - cayleyAt α z = -2 * (z - (α : ℂ)) / (z - (α : ℂ) + I) := by
        rw [cayleyAt]; field_simp [hne]; ring
      have h2 : ‖-1 - cayleyAt α z‖ ^ 2 = 4 * ‖z - (α : ℂ)‖ ^ 2 / ‖z - (α : ℂ) + I‖ ^ 2 := by
        rw [h1, norm_div, norm_mul, show (-2 : ℂ) = -((2 : ℝ) : ℂ) by norm_num,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow]
        norm_num
      rw [h2, one_sub_norm_sq_cayleyAt hz α]
      field_simp [(show 0 < z.im from hz).ne', (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne']
    rw [h_lhs, h_rhs] at hjz
    have hpos_za : 0 < ‖z - (α : ℂ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz α))
    have hz_im : 0 < z.im := hz
    rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hfz hz_im] at hjz
    rw [inv_le_iff_one_le_mul₀ (mul_pos hδ₀_pos hpos_za),
      show (f z).im / z.im * (δ₀ * ‖z - (α : ℂ)‖ ^ 2) =
        (f z).im * (δ₀ * ‖z - (α : ℂ)‖ ^ 2) / z.im by ring, le_div_iff₀ hz_im]
    linarith
  have htop_lim : Tendsto (fun z : ℂ ↦ ENNReal.ofReal ((δ₀ * ‖z - (α : ℂ)‖ ^ 2)⁻¹))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) (𝓝 ⊤) := by
    have h0 : Tendsto (fun z : ℂ ↦ δ₀ * ‖z - (α : ℂ)‖ ^ 2)
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ ‖z - (α : ℂ)‖ ^ 2)
          (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) (𝓝 0) := by
        simpa using ((((continuousAt_id (x := (α : ℂ))).sub
          (continuousAt_const (y := (α : ℂ)))).norm.tendsto.mono_left
            nhdsWithin_le_nhds).pow 2)
      simpa using (tendsto_const_nhds (x := δ₀)).mul h1
    have h1 := ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine (ENNReal.inv_zero ▸ (continuous_inv.tendsto 0).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ENNReal.ofReal_inv_of_pos (mul_pos hδ₀_pos
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz α))))).symm
  rw [uhpLowerDilation_def] at hlt
  exact hlt.ne (top_le_iff.mp (htop_lim.liminf_eq ▸ liminf_le_liminf
    (eventually_nhdsWithin_of_forall hle_all) (by isBoundedDefault) (by isBoundedDefault)))

/-- **Upper half-plane Julia–Carathéodory Theorem**: for a holomorphic self-map `f` of `ℂ⁺`
and `α : ℝ`, the lower dilation limit `uhpLowerDilation f α` is finite iff `f` admits a real
boundary limit `L : ℝ` and a strictly positive real angular derivative `c : ℝ` at `α`. -/
theorem uhp_julia_caratheodory_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    (α : ℝ) :
    uhpLowerDilation f α < ⊤ ↔
      ∃ L c : ℝ, 0 < c ∧ HasUHPAngularDerivAt f α L (c : ℂ) := by
  let φ := cayleyConj f α
  have hφ_diff := differentiableOn_cayleyConj hf hmaps α
  have hφ_maps := mapsTo_cayleyConj hmaps α
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
  have hneBot_uhp : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)).NeBot :=
    (uhpNontangentialFilter α).neBot_of_le
      (uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)
  constructor
  · intro hlt
    set M : ℝ := (uhpLowerDilation f α).toReal + 1
    have hM_pos : 0 < M := by positivity
    have hlt_M : uhpLowerDilation f α < ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
    rw [uhpLowerDilation_def] at hlt_M
    have hfreq := (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_M).and_eventually
      ((eventually_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (α : ℂ) one_pos)))
    have hfreq_φ : ∃ᶠ w in 𝓝[ball (0 : ℂ) 1] (-1),
        (((1 - ‖φ w‖) / (1 - ‖w‖) : ℝ) : EReal) ≤ ((8 * M : ℝ) : EReal) := by
      refine (tendsto_cayleyAt_ball α).frequently (hfreq.mono fun z ⟨hdz, hz, hball⟩ ↦ ?_)
      have hz_im : 0 < z.im := hz
      have hfz : 0 < (f z).im := hmaps hz
      have hφw : cayleyConj f α (cayleyAt α z) = cayleyAt 0 (f z) := by
        dsimp only [cayleyConj]; rw [cayleyAtInv_cayleyAt hz α]
      have hw_ball : cayleyAt α z ∈ ball (0 : ℂ) 1 := mapsTo_cayleyAt α hz
      have hzai : ‖z - (α : ℂ) + I‖ ≤ 2 :=
        (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith [mem_ball_iff_norm.mp hball])
      have hquot : (f z).im / z.im < M := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hdz
      have hs1 := one_sub_norm_sq_cayleyAt hfz 0
      simp only [Complex.ofReal_zero, sub_zero] at hs1
      have hsq1 : 1 - ‖cayleyAt 0 (f z)‖ ≤ 4 * (f z).im := by
        have h1m : ‖cayleyAt 0 (f z)‖ < 1 := mem_ball_zero_iff.mp (mapsTo_cayleyAt 0 hfz)
        have h : 1 - ‖cayleyAt 0 (f z)‖ ≤ 1 - ‖cayleyAt 0 (f z)‖ ^ 2 := by
          nlinarith [norm_nonneg (cayleyAt 0 (f z))]
        have h1fz : 1 ≤ ‖f z + I‖ :=
          (by simp; linarith : 1 ≤ (f z + I).im).trans
            ((le_abs_self _).trans (abs_im_le_norm (f z + I)))
        rw [hs1] at h; exact h.trans (div_le_self (by positivity) (by nlinarith))
      have hsq2 : 2 * z.im / 4 ≤ 1 - ‖cayleyAt α z‖ := by
        have hpos_d : 0 < ‖z - (α : ℂ) + I‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_add_I_ne_zero hz α))
        have h1m : ‖cayleyAt α z‖ < 1 := mem_ball_zero_iff.mp hw_ball
        have hle : 1 - ‖cayleyAt α z‖ ^ 2 ≤ 2 * (1 - ‖cayleyAt α z‖) := by
          nlinarith [norm_nonneg (cayleyAt α z)]
        have hmul : 4 * z.im ≤ 2 * (1 - ‖cayleyAt α z‖) * ‖z - (α : ℂ) + I‖ ^ 2 := by
          have h1 := one_sub_norm_sq_cayleyAt hz α
          rw [eq_div_iff hpos_d.ne'] at h1
          nlinarith [hpos_d.le]
        have h4 : ‖z - (α : ℂ) + I‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - (α : ℂ) + I)]
        have hnn : 0 ≤ 2 * (1 - ‖cayleyAt α z‖) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h4 hnn]
      have hcalc : (1 - ‖φ (cayleyAt α z)‖) / (1 - ‖cayleyAt α z‖) ≤ 8 * M := by
        dsimp only [φ]; rw [hφw]
        calc (1 - ‖cayleyAt 0 (f z)‖) / (1 - ‖cayleyAt α z‖)
            ≤ (4 * (f z).im) / (2 * z.im / 4) :=
                div_le_div₀ (by positivity) hsq1 (by positivity) hsq2
          _ = 8 * ((f z).im / z.im) := by ring
          _ ≤ 8 * M := mul_le_mul_of_nonneg_left hquot.le (by positivity)
      exact_mod_cast hcalc
    have hφ_lt : lowerDilationLim φ (-1) < ⊤ := by
      have : (𝓝[ball (0 : ℂ) 1] (-1)).NeBot := (tendsto_cayleyAt_ball α).neBot
      rw [lowerDilationLim_def]
      exact (liminf_le_of_frequently_le hfreq_φ (by isBoundedDefault)).trans_lt
        (EReal.coe_lt_top (8 * M))
    have hφ_pos := pos_lowerDilationLim_of_mapsTo_ball hφ_diff hφ_maps hm1
    set δ₀ : ℝ := (lowerDilationLim φ (-1)).toReal
    have hδ₀_eq : lowerDilationLim φ (-1) = (δ₀ : EReal) :=
      (EReal.coe_toReal hφ_lt.ne (ne_of_gt (lt_trans (EReal.bot_lt_coe 0) hφ_pos))).symm
    obtain ⟨hδ₀_pos, η, hη_norm, hφ_lim, hang_φ, _, _⟩ :=
      julia_caratheodory_eq hφ_diff hφ_maps hm1 hδ₀_eq
    have hη_ne_one : η ≠ 1 :=
      ne_one_of_hasAngularDerivAt_cayleyConj hf hmaps hδ₀_pos hlt hang_φ
    set L : ℝ := (cayleyAtInv 0 η).re
    have hL_eq : (L : ℂ) = cayleyAtInv 0 η := by
      apply Complex.ext <;> simp [L, im_cayleyAtInv η 0, hη_norm]
    have hη_val : η = ((L : ℂ) - I) / ((L : ℂ) + I) := by
      have h1 := (cayleyAt_cayleyAtInv hη_ne_one 0).symm
      rw [← hL_eq, cayleyAt] at h1; simpa using h1
    have hLI_ne : (L : ℂ) + I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
    set c : ℝ := (L ^ 2 + 1) * δ₀
    refine ⟨L, c, mul_pos (by positivity) hδ₀_pos,
      hasUHPAngularDerivAt_iff.mpr (tendsto_uhpNontangentialFilter_iff.mpr fun δ hδ ↦ ?_)⟩
    have hc_eq : (4 / (1 - η) ^ 2) * (starRingEnd ℂ (-1) * η * (δ₀ : ℂ)) = (c : ℂ) := by
      have h1η : 1 - η = 2 * I / ((L : ℂ) + I) := by rw [hη_val]; field_simp [hLI_ne]; ring
      rw [h1η, hη_val]; simp only [map_neg, map_one]
      calc (4 / (2 * I / ((L : ℂ) + I)) ^ 2) * (-1 * (((L : ℂ) - I) / ((L : ℂ) + I)) * (δ₀ : ℂ))
          = ((L : ℂ) + I) * ((L : ℂ) - I) * (δ₀ : ℂ) := by
            field_simp [hLI_ne, I_ne_zero]; rw [I_sq]; ring
        _ = (c : ℂ) := by rw [add_I_mul_sub_I]; simp [c]
    have hpre : Tendsto (fun z : ℂ ↦
        4 * I / ((1 - φ (cayleyAt α z)) * (1 - η) * (z - (α : ℂ) + I)))
        (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 (4 / (1 - η) ^ 2)) := by
      have hφ_comp : Tendsto (fun z : ℂ ↦ φ (cayleyAt α z)) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 η) :=
        ((hasNontangentialLimit_iff.mp hφ_lim) _ (by linarith)).comp (tendsto_cayleyAt_stolz hδ)
      have hden_lim : Tendsto (fun z : ℂ ↦
          (1 - φ (cayleyAt α z)) * (1 - η) * (z - (α : ℂ) + I))
          (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 ((1 - η) ^ 2 * I)) := by
        simpa [sq] using
          (((tendsto_const_nhds.sub hφ_comp).mul tendsto_const_nhds).mul
            (tendsto_sub_add_I_uhpCone α δ))
      refine (tendsto_const_nhds.div hden_lim
        (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hη_ne_one.symm)) I_ne_zero)).trans_eq ?_
      field_simp [I_ne_zero]
    have hq_comp : Tendsto (fun z : ℂ ↦ (η - φ (cayleyAt α z)) / (-1 - cayleyAt α z))
        (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 (starRingEnd ℂ (-1) * η * (δ₀ : ℂ))) :=
      ((hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hang_φ).2.2) _
        (by linarith)).comp (tendsto_cayleyAt_stolz hδ)
    refine (hc_eq ▸ hpre.mul hq_comp).congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    dsimp only
    have hfz_eq : f z = cayleyAtInv 0 (φ (cayleyAt α z)) := by
      dsimp only [φ, cayleyConj]
      rw [cayleyAtInv_cayleyAt hz.1 α, cayleyAtInv_cayleyAt (hmaps hz.1) 0]
    rw [hfz_eq, hL_eq]
    exact (sub_cayley_quot_eq (sub_ofReal_ne_zero_of_im_pos hz.1 α)
      (sub_ofReal_add_I_ne_zero hz.1 α)
      (one_sub_ne_zero_of_ball (hφ_maps (mapsTo_cayleyAt α hz.1)))
      (sub_ne_zero.mpr hη_ne_one.symm)).symm
  · rintro ⟨L, c, _, hang⟩
    rw [← uhpLowerDilation_eq_of_hasUHPAngularDerivAt hf hmaps hang]
    exact ENNReal.ofReal_lt_top

/-- Quantitative identification of `HasUHPAngularDerivAt` with `uhpLowerDilation` and the
non-tangential limit of `deriv f`. -/
theorem HasUHPAngularDerivAt.eq_uhpLowerDilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    {α L : ℝ} {c : ℂ} (hang : HasUHPAngularDerivAt f α L c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c = (c₀ : ℂ) ∧ ENNReal.ofReal c₀ = uhpLowerDilation f α ∧
      Tendsto (deriv f) (uhpNontangentialFilter α) (𝓝 c) := by
  let φ := cayleyConj f α
  have hφ_diff := differentiableOn_cayleyConj hf hmaps α
  have hφ_maps := mapsTo_cayleyConj hmaps α
  have hLI_ne : (L : ℂ) + I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  let η : ℂ := ((L : ℂ) - I) / ((L : ℂ) + I)
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_div, show (L : ℂ) - I = starRingEnd ℂ ((L : ℂ) + I) by simp [sub_eq_add_neg],
      Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hLI_ne)]
  have h1η : 1 - η = 2 * I / ((L : ℂ) + I) := by dsimp only [η]; field_simp [hLI_ne]; ring
  have h1η_ne : 1 - η ≠ 0 := by
    rw [h1η]; exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hLI_ne
  have hL_eq : (L : ℂ) = cayleyAtInv 0 η := by
    simp only [cayleyAtInv, Complex.ofReal_zero, zero_add, η]; field_simp [hLI_ne, I_ne_zero]; ring
  let cφ : ℂ := -(((L : ℂ) + I) ^ 2)⁻¹ * c
  have hang_φ : HasAngularDerivAt φ (-1) η cφ := by
    rw [hasAngularDerivAt_iff]
    refine ⟨by norm_num, hη_norm, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
    have hzt := tendsto_cayleyAtInv_uhpCone α hM
    have hf_lim : Tendsto φ (𝓝[stolzRegion (-1) M] (-1)) (𝓝 η) := by
      have h1 := (tendsto_uhpNontangentialFilter_iff.mp hang.tendsto_nontangential _
        (by linarith)).comp hzt
      exact ((h1.sub tendsto_const_nhds).div (h1.add tendsto_const_nhds) hLI_ne).congr fun w ↦ by
        simp [φ, cayleyConj, cayleyAt]
    have hz_lim : Tendsto (fun w : ℂ ↦ cayleyAtInv α w - (α : ℂ) + I)
        (𝓝[stolzRegion (-1) M] (-1)) (𝓝 I) :=
      (tendsto_sub_add_I_uhpCone α (2 * M + 1)).comp hzt
    have hpre : Tendsto (fun w : ℂ ↦
        (1 - φ w) * (1 - η) * (cayleyAtInv α w - (α : ℂ) + I) / (4 * I))
        (𝓝[stolzRegion (-1) M] (-1)) (𝓝 (-(((L : ℂ) + I) ^ 2)⁻¹)) := by
      have hval : (1 - η) * (1 - η) * I / (4 * I) = -(((L : ℂ) + I) ^ 2)⁻¹ := by
        rw [h1η]; field_simp [hLI_ne, I_ne_zero]; rw [I_sq]; ring
      exact hval ▸ (((tendsto_const_nhds.sub hf_lim).mul tendsto_const_nhds).mul hz_lim).div_const _
    have hq_lim := (tendsto_uhpNontangentialFilter_iff.mp (hasUHPAngularDerivAt_iff.mp hang) _
      (by linarith)).comp hzt
    refine (hpre.mul hq_lim).congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
    rw [mem_stolzRegion_iff] at hw
    have hw_uhp : 0 < (cayleyAtInv α w).im := mapsTo_cayleyAtInv α hw.1
    have hfz : 0 < (f (cayleyAtInv α w)).im := hmaps hw_uhp
    have hfz_eq : f (cayleyAtInv α w) = cayleyAtInv 0 (φ w) := by
      dsimp only [φ, cayleyConj]; rw [cayleyAtInv_cayleyAt hfz 0]
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw.1
    have h1φ := one_sub_ne_zero_of_ball (hφ_maps hw.1)
    have hzai := sub_ofReal_add_I_ne_zero hw_uhp α
    have h1 := sub_cayley_quot_eq (sub_ofReal_ne_zero_of_im_pos hw_uhp α) hzai h1φ h1η_ne
    rw [cayleyAt_cayleyAtInv hw_ne1 α] at h1
    dsimp only [Function.comp_apply]; rw [hfz_eq, hL_eq, h1]
    field_simp [h1φ, h1η_ne, hzai, I_ne_zero]; ring
  obtain ⟨hpos_cφ, _, hcφ_eq, hd_φ⟩ := hang_φ.eq_mul_lowerDilationLim hφ_diff hφ_maps
  set c₀ : ℝ := (L ^ 2 + 1) * ‖cφ‖
  have hc_eq : c = (c₀ : ℂ) := by
    have h1 : c = -((L : ℂ) + I) ^ 2 * cφ := by dsimp only [cφ]; field_simp [hLI_ne]
    rw [h1, hcφ_eq]; simp only [map_neg, map_one, η]
    calc -((L : ℂ) + I) ^ 2 * (-1 * (((L : ℂ) - I) / ((L : ℂ) + I)) * (‖cφ‖ : ℂ))
        = ((L : ℂ) + I) * ((L : ℂ) - I) * (‖cφ‖ : ℂ) := by field_simp [hLI_ne]
      _ = (c₀ : ℂ) := by rw [add_I_mul_sub_I]; simp [c₀]
  refine ⟨c₀, mul_pos (by positivity) hpos_cφ, hc_eq,
    uhpLowerDilation_eq_of_hasUHPAngularDerivAt hf hmaps (hc_eq ▸ hang),
    tendsto_uhpNontangentialFilter_iff.mpr fun δ hδ ↦ ?_⟩
  have hφ_lim : Tendsto (fun z : ℂ ↦ φ (cayleyAt α z)) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 η) :=
    ((hasNontangentialLimit_iff.mp hang_φ.hasNontangentialLimit) _ (by linarith)).comp
      (tendsto_cayleyAt_stolz hδ)
  have hd_comp : Tendsto (fun z : ℂ ↦ deriv φ (cayleyAt α z)) (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 cφ) :=
    ((hasNontangentialLimit_iff.mp hd_φ) _ (by linarith)).comp (tendsto_cayleyAt_stolz hδ)
  have hval : (2 * I / (1 - η) ^ 2) * cφ * (2 * I / I ^ 2) = c := by
    have hc1 : c = -((L : ℂ) + I) ^ 2 * cφ := by dsimp only [cφ]; field_simp [hLI_ne]
    rw [h1η, hc1]; field_simp [hLI_ne, I_ne_zero]; rw [I_sq]; ring
  have h_lim := hval ▸ (((tendsto_const_nhds.div ((tendsto_const_nhds.sub hφ_lim).pow 2)
    (pow_ne_zero 2 h1η_ne)).mul hd_comp).mul
    (tendsto_const_nhds.div ((tendsto_sub_add_I_uhpCone α δ).pow 2) (pow_ne_zero 2 I_ne_zero)))
  refine h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet := uhpCone_subset_upperHalfPlaneSet α δ hz
  have hφd :=
    (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mapsTo_cayleyAt α hz_uhp))).hasDerivAt
  have hcomp : HasDerivAt f ((2 * I / (1 - φ (cayleyAt α z)) ^ 2) *
      (deriv φ (cayleyAt α z) * (2 * I / (z - (α : ℂ) + I) ^ 2))) z :=
    ((hasDerivAt_cayleyAtInv0 (hφ_maps (mapsTo_cayleyAt α hz_uhp))).comp z
      (hφd.comp z (hasDerivAt_cayleyAt α hz_uhp))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz_uhp)
        fun u hu ↦ by
          dsimp only [Function.comp_apply, φ, cayleyConj]
          rw [cayleyAtInv_cayleyAt hu α, cayleyAtInv_cayleyAt (hmaps hu) 0])
  dsimp only [Pi.div_apply]; rw [hcomp.deriv]; ring

/-- Infinite angular derivative dichotomy under a real vertical limit: if
`f(α + i η) → L` (`L : ℝ`) as `η → 0⁺`, then `uhpLowerDilation f α = ⊤` iff
`‖(f z - L) / (z - α)‖ → +∞` as `z →_{∠} α`. -/
theorem uhpLowerDilation_eq_top_iff_of_vertical {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    {α L : ℝ}
    (hlim : Tendsto (fun η : ℝ ↦ f ((α : ℂ) + (η : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (L : ℂ))) :
    uhpLowerDilation f α = ⊤ ↔
      Tendsto (fun z : ℂ ↦ ‖(f z - (L : ℂ)) / (z - (α : ℂ))‖)
        (uhpNontangentialFilter α) atTop := by
  constructor
  · intro htop
    rw [tendsto_uhpNontangentialFilter_iff]
    intro δ hδ
    have hdiv_top : Tendsto (fun z : ℂ ↦ (f z).im / z.im) (𝓝[uhpCone α δ] (α : ℂ)) atTop := by
      have ht := tendsto_uhpNontangentialFilter_iff.mp (uhp_pick_dilation_eq hf hmaps α) δ hδ
      rw [htop] at ht; rw [Filter.tendsto_atTop]; intro B
      filter_upwards [ht.eventually (lt_mem_nhds (a := ENNReal.ofReal (max B 0))
        ENNReal.ofReal_lt_top)] with z hz
      by_contra hlt; push Not at hlt
      exact hz.not_ge (ENNReal.ofReal_le_ofReal (hlt.le.trans (le_max_left B 0)))
    refine tendsto_atTop_mono' _ (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
      (hdiv_top.const_mul_atTop (show 0 < (δ + 1)⁻¹ by positivity))
    have hden := norm_sub_ofReal_le_of_mem_uhpCone hz
    have hnum : (f z).im ≤ ‖f z - (L : ℂ)‖ := by
      have hfz : 0 < (f z).im := hmaps (uhpCone_subset_upperHalfPlaneSet α δ hz)
      simpa [abs_of_pos hfz] using abs_im_le_norm (f z - (L : ℂ))
    have hpos_za : 0 < ‖z - (α : ℂ)‖ := norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz.1 α)
    dsimp only; rw [norm_div]
    calc (δ + 1)⁻¹ * ((f z).im / z.im)
        = (f z).im / ((δ + 1) * z.im) := by
          field_simp [(show (0 : ℝ) < z.im from hz.1).ne', (by positivity : 0 < δ + 1)]
      _ ≤ ‖f z - (L : ℂ)‖ / ‖z - (α : ℂ)‖ := div_le_div₀ (norm_nonneg _) hnum hpos_za hden
  · intro htop; by_contra hne
    obtain ⟨L', c', _, hang⟩ :=
      (uhp_julia_caratheodory_iff hf hmaps α).mp (lt_top_iff_ne_top.mpr hne)
    obtain rfl : L' = L := by
      exact_mod_cast tendsto_nhds_unique hang.tendsto_nontangential.uhpVertical hlim
    exact not_tendsto_nhds_of_tendsto_atTop htop ‖(c' : ℂ)‖ (hasUHPAngularDerivAt_iff.mp hang).norm

/-- Infinite angular derivative dichotomy: if `f` has real non-tangential limit `L` at `α`, then
`uhpLowerDilation f α = ⊤` iff `‖(f z - L) / (z - α)‖ → +∞` as `z →_{∠} α`. -/
theorem uhpLowerDilation_eq_top_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : MapsTo f UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet)
    {α L : ℝ} (hlim : Tendsto f (uhpNontangentialFilter α) (𝓝 (L : ℂ))) :
    uhpLowerDilation f α = ⊤ ↔
      Tendsto (fun z : ℂ ↦ ‖(f z - (L : ℂ)) / (z - (α : ℂ))‖)
        (uhpNontangentialFilter α) atTop :=
  uhpLowerDilation_eq_top_iff_of_vertical hf hmaps hlim.uhpVertical

end Complex

end
