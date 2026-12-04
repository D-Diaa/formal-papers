module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Convex.MongeAmpere.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Section Geometry, Uniform Containment, and Tangent Growth

Under standard Lean axioms, geometric foundation for convex `C²` Monge–Ampère potentials `u` on
bounded open domains
`Ω ⊆ ℝⁿ` (`n ≥ 1`) satisfying `lam ≤ det D²u ≤ Lam`:

* Equivalence between classical determinant bounds `lam ≤ det D²u ≤ Lam` and two-sided Aleksandrov
  Monge–Ampère measure bounds (`mongeAmpereMeasure_bounds_of_contDiffOn`).
* Supporting-plane inequality and chord-extension property on compactly contained sections
  (`convexOn_tangent_plane_le`, `chord_mem_of_convexSection`).
* Uniform interior ball containment and gradient bounds on sublevel sections
  (`exists_ball_subset_and_norm_gradient_le_convexSection`).
* Affine-invariant uniform containment of interior sections `S_u(x, h_*) ⊆ S_u(0, t₂)` for
  `x ∈ S_u(0, t₁)` (`exists_interior_convexSection_subset`), proved by finite induction on the
  level of `u(x)` using chord symmetry and section engulfing.
* Uniform local `C^{1,α}` tangent growth and inner Euclidean ball inclusion
  `ball x (R₀ * (t / M₀)^{1/(1+α)}) ⊆ S_u(x, t)`
  (`exists_tangent_growth_inner_ball_convexSection`).

## Main declarations

* `TauCeti.PDE.mongeAmpereMeasure_bounds_of_contDiffOn`
* `TauCeti.PDE.convexOn_tangent_plane_le`
* `TauCeti.PDE.chord_mem_of_convexSection`
* `TauCeti.PDE.exists_ball_subset_and_norm_gradient_le_convexSection`
* `TauCeti.PDE.exists_interior_convexSection_subset`
* `TauCeti.PDE.exists_tangent_growth_inner_ball_convexSection`
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet
  mongeAmpereDet_apply mongeAmpereHessian mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section MeasureBridge

/-- Classical two-sided Hessian determinant bounds `lam ≤ det D²u ≤ Lam` on an open set `Ω` imply
the corresponding two-sided Aleksandrov Monge–Ampère measure bounds on `Ω`. -/
theorem mongeAmpereMeasure_bounds_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) :
    (lam.toNNReal : ℝ≥0∞) • volume.restrict Ω ≤
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≤
        (Lam.toNNReal : ℝ≥0∞) • volume.restrict Ω := by
  have hd1 : DifferentiableOn ℝ u Ω := hu_cd.differentiableOn two_ne_zero
  have hd2 : DifferentiableOn ℝ (∇ u) Ω := fun x hx ↦
    (((hu_cd.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).differentiableWithinAt
  rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ hu_conv hd1 hd2]
  constructor <;> refine Measure.le_iff.mpr fun s hs ↦ ?_
  · rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact fun _ ↦ by rw [← mongeAmpereDet_apply]; exact ENNReal.ofReal_le_ofReal (hdet x hx).1
  · rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact fun _ ↦ by rw [← mongeAmpereDet_apply]; exact ENNReal.ofReal_le_ofReal (hdet x hx).2

/-- A convex `C²` function on an open set `Ω` lies above its tangent plane at every point of `Ω`. -/
theorem convexOn_tangent_plane_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y := by
  have hdx := ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero).hasGradientAt
  have hray : HasDerivAt (fun t : ℝ ↦ u (x + t • (y - x))) ⟪∇ u x, y - x⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hdx' : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u x))
        (x + (0 : ℝ) • (y - x)) := by simpa using hdx.hasFDerivAt
    have hcomp := hdx'.comp_hasDerivAt 0 hpath
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      (u (x + t • (y - x)) - u x) / t ≤ u y - u x := fun t ht ↦ by
    have hconv_t := hu_conv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt] at hconv_t
    rw [div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hconv_t
    linarith
  have htend : Tendsto (fun t : ℝ ↦ (u (x + t • (y - x)) - u x) / t) (𝓝[>] 0)
      (𝓝 ⟪∇ u x, y - x⟫_ℝ) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hray).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    refine h.congr fun t ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hle : ⟪∇ u x, y - x⟫_ℝ ≤ u y - u x :=
    le_of_tendsto htend (((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin).mono fun t ⟨ht1, ht0⟩ ↦ hslope t ⟨ht0, ht1⟩)
  linarith

/-- Pointwise chord-extension property on any bounded section `S_u(x, s)` with `closure ⊆ Ω`. -/
theorem chord_mem_of_convexSection {n : ℕ}
    {C_ch : ℝ≥0}
    (hC_ch : ∀ (G : Set (EuclideanSpace ℝ (Fin n))) [DecidablePred (· ∈ G)]
      (v : EuclideanSpace ℝ (Fin n) → ℝ) (lam Lam : ℝ≥0) (h k : ℝ),
      IsOpen G → Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ p ∈ frontier G, v p = 0) → (∀ p ∈ G, -k ≤ v p) →
      (lam : ℝ≥0∞) • volume.restrict G ≤
        TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ G then (v p : EReal) else ⊤) →
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ G then (v p : EReal) else ⊤) G ≤
        Lam * volume G →
      ∀ y ∈ G, 0 ≤ h → v y ≤ -h → ∀ z ∈ G, ∀ t : ℝ, 0 ≤ t →
        (C_ch : ℝ) * Lam * k ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t <
          lam * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) →
        y + t • (y - z) ∈ G)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {s : ℝ}
    (hSb : Bornology.IsBounded (TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s))
    (hScl : closure (TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s) ⊆ Ω)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s)
    {d : ℝ} (hd : 0 ≤ d) (hdepth : u y - u x - ⟪∇ u x, y - x⟫_ℝ ≤ s - d)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : (C_ch : ℝ) * Lam * s ^ n * t < lam * d ^ n) :
    y + t • (y - z) ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s := by
  classical
  set ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ _ (∇ u x)
  set G := TauCeti.convexSection Ω u x ℓ s
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have huc : ContinuousOn u Ω := hu_cd.continuousOn
  have hGo : IsOpen G := TauCeti.isOpen_convexSection hΩ huc hℓ
  have hGΩ : G ⊆ Ω := TauCeti.convexSection_subset
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hMA := mongeAmpereMeasure_bounds_of_contDiffOn hΩ hu_cd hu_conv hdet
  set c : ℝ := ℓ x - u x - s
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ u p + (-ℓ) p + c
  have hfr : ∀ p ∈ frontier G, v p = 0 := fun p hp ↦ by
    have h := TauCeti.eq_of_mem_frontier_convexSection hΩ huc hℓ hScl hp
    simp only [v, LinearMap.neg_apply, map_sub, c] at h ⊢
    linarith
  have hlow : ∀ p ∈ G, -s ≤ v p := fun p hp ↦ by
    have h := convexOn_tangent_plane_le hΩ hu_cd hu_conv hx (hGΩ hp)
    simp only [v, ℓ, LinearMap.neg_apply, innerₗ_apply_apply, c]
    rw [inner_sub_right] at h
    linarith
  have hvy : v y ≤ -d := by
    simp only [v, ℓ, LinearMap.neg_apply, innerₗ_apply_apply, c]
    rw [inner_sub_right] at hdepth
    linarith
  have hMA_lo := TauCeti.smul_restrict_le_mongeAmpereMeasure_ite_convexSection_add_linearMap
    volume hΩ hu_conv (x := x) (ℓ := ℓ) (h := s) (-ℓ) c hMA.1
  have hMA_hi : TauCeti.mongeAmpereMeasure volume
      (fun p ↦ if p ∈ G then (v p : EReal) else ⊤) G ≤ (Lam.toNNReal : ℝ≥0) * volume G := by
    rw [show v = fun p ↦ u p + (-ℓ) p + c from rfl,
      TauCeti.mongeAmpereMeasure_ite_convexSection_add_linearMap volume hΩ hu_conv
        (x := x) (ℓ := ℓ) (h := s) (-ℓ) c,
      Measure.restrict_apply_self]
    simpa [Measure.restrict_apply hGo.measurableSet, inter_eq_left.mpr hGΩ] using
      Measure.le_iff'.mp hMA.2 G
  have hlt' : (C_ch : ℝ) * (Lam.toNNReal : ℝ≥0) * s ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t <
      (lam.toNNReal : ℝ≥0) * d ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace, Fintype.card_fin, Real.coe_toNNReal _ hlam.le,
      Real.coe_toNNReal _ hLam.le] using ht_lt
  exact hC_ch G v lam.toNNReal Lam.toNNReal d s hGo hSb
    (TauCeti.convexOn_convexSection_add_linearMap hu_conv (-ℓ) c)
    (TauCeti.continuousOn_closure_convexSection_add_linearMap huc hℓ.neg hScl c)
    hfr hlow hMA_lo hMA_hi y hy hd hvy z hz t ht hlt'

end MeasureBridge

section InteriorBallAndGradient

/-- Uniform interior Euclidean ball containment and gradient bound on sublevel sections `S(0, t₁)`
inside a normalized section `ball 0 r₁ ⊆ S(0, 1)`. -/
theorem exists_ball_subset_and_norm_gradient_le_convexSection {n : ℕ} (hn : 0 < n)
    {r₁ lam Lam t₁ t₂ : ℝ} (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1) :
    ∃ (ρ₀ L₀ : ℝ), 0 < ρ₀ ∧ 0 < L₀ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        closure (TauCeti.convexSection Ω u 0 0 t₂) ⊆ Ω →
        (∀ y ∈ TauCeti.convexSection Ω u 0 0 t₁,
          ball y ρ₀ ⊆ TauCeti.convexSection Ω u 0 0 t₂) ∧
        (∀ y ∈ TauCeti.convexSection Ω u 0 0 t₁, ‖∇ u y‖ ≤ L₀) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C_ch, hC_ch⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume (E := EuclideanSpace ℝ (Fin n))
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have ht₂_pos : 0 < t₂ := ht₁.trans ht₁₂
  set τ₀ : ℝ := lam * (t₂ - t₁) ^ n / (2 * ((C_ch : ℝ) + 1) * Lam * t₂ ^ n)
  have hτ₀ : 0 < τ₀ := by
    have hdiff : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    positivity
  set ρ₀ : ℝ := τ₀ / (1 + τ₀) * (t₂ * r₁)
  have hρ₀ : 0 < ρ₀ := by positivity
  set L₀ : ℝ := 2 * t₂ / ρ₀
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨ρ₀, L₀, hρ₀, hL₀, fun {Ω u} hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hball hcl ↦ ?_⟩
  have hℓ0 : innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0) = 0 := by
    ext v; simp [hgrad0]
  have hS_eq : ∀ s, TauCeti.convexSection Ω u 0 (innerₗ _ (∇ u 0)) s =
      TauCeti.convexSection Ω u 0 0 s := fun s ↦ by rw [hℓ0]
  have hu_nn : ∀ p ∈ Ω, 0 ≤ u p := fun p hp ↦ by
    have h := convexOn_tangent_plane_le hΩ hu_cd hu_conv h0 hp
    simpa [hu0, hgrad0] using h
  -- First, `ball 0 (t₂ * r₁) ⊆ S(0, t₂)` by convexity at `0`.
  have hball_t₂ : ball (0 : EuclideanSpace ℝ (Fin n)) (t₂ * r₁) ⊆
      TauCeti.convexSection Ω u 0 0 t₂ := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have hw' : t₂⁻¹ • w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₂_pos.le)]
      exact (inv_mul_lt_iff₀ ht₂_pos).mpr hw
    have hmem := TauCeti.smul_sub_add_mem_convexSection hu_conv h0 (hball hw') ht₂_pos ht₂.le
    simpa [smul_smul, mul_inv_cancel₀ ht₂_pos.ne'] using hmem
  -- Next, for every `y ∈ S(0, t₁)`, `ball y ρ₀ ⊆ S(0, t₂)`.
  have hball_y : ∀ y ∈ TauCeti.convexSection Ω u 0 0 t₁,
      ball y ρ₀ ⊆ TauCeti.convexSection Ω u 0 0 t₂ := fun y hy w hw ↦ by
    have he_lt : ‖w - y‖ < ρ₀ := by simpa [mem_ball, dist_eq_norm] using hw
    set z : EuclideanSpace ℝ (Fin n) := -((1 + τ₀) / τ₀) • (w - y)
    have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (t₂ * r₁) := by
      rw [mem_ball_zero_iff]
      have hnorm : ‖z‖ = (1 + τ₀) / τ₀ * ‖w - y‖ := by
        rw [show z = -(((1 + τ₀) / τ₀) • (w - y)) by simp [z], norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      calc (1 + τ₀) / τ₀ * ‖w - y‖ < (1 + τ₀) / τ₀ * ρ₀ :=
            mul_lt_mul_of_pos_left he_lt (by positivity)
        _ = t₂ * r₁ := by simp only [ρ₀]; field_simp [hτ₀.ne', (by linarith : 1 + τ₀ ≠ 0)]
    have hz : z ∈ TauCeti.convexSection Ω u 0 0 t₂ := hball_t₂ hz_ball
    have hy_t₂ : y ∈ TauCeti.convexSection Ω u 0 0 t₂ :=
      TauCeti.convexSection_mono_height ht₁₂.le hy
    have hlt_ch : (C_ch : ℝ) * Lam * t₂ ^ n * τ₀ < lam * (t₂ - t₁) ^ n := by
      have hrew : (C_ch : ℝ) * Lam * t₂ ^ n * τ₀ =
          ((C_ch : ℝ) / (2 * ((C_ch : ℝ) + 1))) * (lam * (t₂ - t₁) ^ n) := by
        simp only [τ₀]; field_simp [hLam.ne', (pow_pos ht₂_pos n).ne',
          (by positivity : (C_ch : ℝ) + 1 ≠ 0)]
      rw [hrew]
      have hfrac : (C_ch : ℝ) / (2 * ((C_ch : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [C_ch.coe_nonneg]
      exact mul_lt_of_lt_one_left (by positivity : 0 < lam * (t₂ - t₁) ^ n) hfrac
    have hdepth : u y - u 0 - ⟪∇ u 0, y - 0⟫_ℝ ≤ t₂ - (t₂ - t₁) := by
      have hyu := (TauCeti.mem_convexSection_iff.mp hy).2
      simp only [hu0, hgrad0, inner_zero_left, sub_zero, LinearMap.zero_apply, zero_add] at hyu ⊢
      linarith
    have hp : y + τ₀ • (y - z) ∈ TauCeti.convexSection Ω u 0 0 t₂ := by
      rw [← hS_eq]
      exact chord_mem_of_convexSection hC_ch hlam hlamLam hΩ hu_cd hu_conv hdet h0
        (hΩb.subset TauCeti.convexSection_subset) (by rwa [hS_eq])
        (by rwa [hS_eq]) (sub_nonneg.mpr ht₁₂.le) hdepth (by rwa [hS_eq]) hτ₀.le hlt_ch
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ TauCeti.convexSection Ω u 0 0 t₂ :=
      TauCeti.mem_convexSection_iff.mpr ⟨h0, by simp [hu0, ht₂_pos]⟩
    have hcomb := (TauCeti.convex_convexSection hu_conv) hp h0_mem
      (a := (1 + τ₀)⁻¹) (b := τ₀ / (1 + τ₀)) (by positivity) (by positivity)
      (by field_simp [(by linarith : 1 + τ₀ ≠ 0)])
    have hpt : (1 + τ₀)⁻¹ • (y + τ₀ • (y - z)) + (τ₀ / (1 + τ₀)) • (0 : EuclideanSpace ℝ (Fin n)) =
        w := by
      have hp_eq : y + τ₀ • (y - z) = (1 + τ₀) • w := by
        have hτz : -(τ₀ • z) = (1 + τ₀) • (w - y) := by
          rw [show z = -(((1 + τ₀) / τ₀) • (w - y)) by simp [z], smul_neg, neg_neg, smul_smul]
          congr 1; field_simp [hτ₀.ne']
        calc y + τ₀ • (y - z) = y + τ₀ • y + (-(τ₀ • z)) := by module
          _ = (1 + τ₀) • y + (1 + τ₀) • (w - y) := by rw [hτz]; module
          _ = (1 + τ₀) • w := by module
      rw [smul_zero, add_zero, hp_eq, smul_smul, inv_mul_cancel₀ (by linarith : 1 + τ₀ ≠ 0),
        one_smul]
    rwa [hpt] at hcomb
  refine ⟨hball_y, fun y hy ↦ ?_⟩
  by_cases hgy : ∇ u y = 0
  · rw [hgy, norm_zero]; exact hL₀.le
  have hgpos : 0 < ‖∇ u y‖ := norm_pos_iff.mpr hgy
  set w : EuclideanSpace ℝ (Fin n) := y + (ρ₀ / (2 * ‖∇ u y‖)) • ∇ u y
  have hw_ball : w ∈ ball y ρ₀ := by
    rw [mem_ball, dist_eq_norm, show w - y = (ρ₀ / (2 * ‖∇ u y‖)) • ∇ u y by simp [w],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [show ρ₀ / (2 * ‖∇ u y‖) * ‖∇ u y‖ = ρ₀ / 2 by field_simp [hgpos.ne']]
    exact half_lt_self hρ₀
  have hw_mem : w ∈ TauCeti.convexSection Ω u 0 0 t₂ := hball_y y hy hw_ball
  have hyΩ : y ∈ Ω := TauCeti.convexSection_subset hy
  have hwΩ : w ∈ Ω := TauCeti.convexSection_subset hw_mem
  have htan := convexOn_tangent_plane_le hΩ hu_cd hu_conv hyΩ hwΩ
  have hwu : u w < t₂ := by
    simpa [hu0] using (TauCeti.mem_convexSection_iff.mp hw_mem).2
  have hinner : ⟪∇ u y, w - y⟫_ℝ = ρ₀ / 2 * ‖∇ u y‖ := by
    rw [show w - y = (ρ₀ / (2 * ‖∇ u y‖)) • ∇ u y by simp [w],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgpos.ne']
  have hy_nn : 0 ≤ u y := hu_nn y hyΩ
  rw [hinner] at htan
  rw [show L₀ = 2 * t₂ / ρ₀ from rfl, le_div_iff₀ hρ₀]
  linarith

end InteriorBallAndGradient

section InteriorSectionContainment

/-- Strictly positive second derivative at `x` makes `S_u(x, t)` shrink into any open neighborhood
of `x` for sufficiently small `t > 0`. -/
private lemma exists_pos_convexSection_subset_of_isOpen {n : ℕ} (hn : 0 < n)
    {Ω T : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hlam : 0 < lam) (hΩ : IsOpen Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u) (hdet : lam ≤ mongeAmpereDet u x)
    (hT : IsOpen T) (hTΩ : T ⊆ Ω) (hx : x ∈ T) :
    ∃ t > 0, TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t ⊆ T := by
  have hxΩ : x ∈ Ω := hTΩ hx
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.mp hT x hx
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcb : closedBall x r ⊆ T :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hδT
  have hH_pd : (mongeAmpereHessian u x).PosDef :=
    (mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hxΩ).posDef_iff_det_ne_zero.mpr
      (by rw [det_mongeAmpereHessian]; exact (hlam.trans_le hdet).ne')
  have hdefect_pos : ∀ z ∈ closedBall x r, z ≠ x →
      0 < u z - u x - ⟪∇ u x, z - x⟫_ℝ := fun z hz hzx ↦ by
    set v := z - x
    have hv : v ≠ 0 := sub_ne_zero.mpr hzx
    have hq_pos : 0 < fderiv ℝ (fderiv ℝ u) x v v := by
      rw [← dotProduct_mongeAmpereHessian_mulVec]
      have hv_lp : (WithLp.ofLp v : Fin n → ℝ) ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
      simpa [star_trivial] using hH_pd.dotProduct_mulVec_pos hv_lp
    let g : ℝ → ℝ := fun s ↦ u (x + s • v) - u x - s * ⟪∇ u x, v⟫_ℝ
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ closedBall x r := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      have hvr : ‖v‖ ≤ r := by simpa [v, mem_closedBall, dist_eq_norm] using hz
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hvr
    have hg'_deriv0 : HasDerivAt (fun s : ℝ ↦ ⟪∇ u (x + s • v) - ∇ u x, v⟫_ℝ)
        (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
      have hdgrad : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) (x + (0 : ℝ) • v) := by
        simpa using (((hu_cd.contDiffAt (hΩ.mem_nhds hxΩ)).gradient_right (m := 1)
          le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have hpath : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hcomp : HasDerivAt (fun s : ℝ ↦ ∇ u (x + s • v) - ∇ u x) (fderiv ℝ (∇ u) x v) 0 := by
        simpa only [Function.comp_def] using
          (hdgrad.comp_hasDerivAt 0 hpath).sub_const (∇ u x)
      have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
      have heq_val : ⟪v, fderiv ℝ (∇ u) x v⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v v := by
        rw [real_inner_comm, TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v, heq_val] using hlin
    have htend := (hasDerivAt_iff_tendsto_slope.mp hg'_deriv0).mono_left
      (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ⟪∇ u (x + s • v) - ∇ u x, v⟫_ℝ := by
      have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          0 < slope (fun τ ↦ ⟪∇ u (x + τ • v) - ∇ u x, v⟫_ℝ) 0 s :=
        htend.eventually (Ioi_mem_nhds hq_pos)
      filter_upwards [hpos_ev, self_mem_nhdsWithin] with s hs hs0
      simp only [slope_def_field, zero_smul, add_zero, sub_self, inner_zero_left, sub_zero] at hs
      exact (div_pos_iff_of_pos_right hs0).mp hs
    obtain ⟨s₀, ⟨hs₀_pos, hs₀_lt1⟩, hs₀_g'⟩ :
        ∃ s₀ ∈ Ioo (0 : ℝ) 1, 0 < ⟪∇ u (x + s₀ • v) - ∇ u x, v⟫_ℝ := by
      have hmem := hev.and (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one))
      obtain ⟨s₀, ⟨hg', hlt1⟩, hgt0⟩ := (hmem.and self_mem_nhdsWithin).exists
      exact ⟨s₀, ⟨hgt0, hlt1⟩, hg'⟩
    have hgs₀_nn : 0 ≤ g s₀ := by
      have h := convexOn_tangent_plane_le hΩ hu_cd hu_conv hxΩ
        (hTΩ (hcb (hseg s₀ ⟨hs₀_pos.le, hs₀_lt1.le⟩)))
      rw [add_sub_cancel_left, real_inner_smul_right] at h
      simp only [g]; linarith
    have htan_s₀ := convexOn_tangent_plane_le hΩ hu_cd hu_conv
      (hTΩ (hcb (hseg s₀ ⟨hs₀_pos.le, hs₀_lt1.le⟩))) (hTΩ (hcb hz))
    have hdiff_pt : z - (x + s₀ • v) = (1 - s₀) • v := by simp only [v]; module
    rw [hdiff_pt, real_inner_smul_right] at htan_s₀
    have hg1 : g 1 = u z - u x - ⟪∇ u x, v⟫_ℝ := by simp [g, v]
    have hcomb : (1 - s₀) * ⟪∇ u (x + s₀ • v) - ∇ u x, v⟫_ℝ ≤ g 1 - g s₀ := by
      rw [inner_sub_left]; simp only [g, hg1, v]; linarith
    have hpos1 : 0 < (1 - s₀) * ⟪∇ u (x + s₀ • v) - ∇ u x, v⟫_ℝ :=
      mul_pos (sub_pos.mpr hs₀_lt1) hs₀_g'
    linarith
  have hne_sph : (sphere x r).Nonempty := by
    refine ⟨x + r • EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp [norm_smul, abs_of_pos hr]
  have hcomp_sph : IsCompact (sphere x r) := isCompact_sphere x r
  have hcont_def : ContinuousOn (fun z ↦ u z - u x - ⟪∇ u x, z - x⟫_ℝ) (sphere x r) := by
    have hsph_Ω : sphere x r ⊆ Ω := (sphere_subset_closedBall.trans hcb).trans hTΩ
    exact ((hu_cd.continuousOn.mono hsph_Ω).sub continuousOn_const).sub
      ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp_sph.exists_isMinOn hne_sph hcont_def
  set m := u z₀ - u x - ⟪∇ u x, z₀ - x⟫_ℝ
  have hm_pos : 0 < m := hdefect_pos z₀ (sphere_subset_closedBall hz₀_mem)
    (fun heq ↦ by rw [mem_sphere, heq, dist_self] at hz₀_mem; linarith)
  refine ⟨m, hm_pos, fun z hz ↦ ?_⟩
  by_contra hzT
  have hzx_ge : r ≤ ‖z - x‖ := by
    by_contra hlt; push Not at hlt
    exact hzT (hcb (by simpa [mem_closedBall, dist_eq_norm] using hlt.le))
  have hzx_pos : 0 < ‖z - x‖ := hr.trans_le hzx_ge
  set lam_s := r / ‖z - x‖
  have hlam_pos : 0 < lam_s := div_pos hr hzx_pos
  have hlam_le1 : lam_s ≤ 1 := (div_le_one hzx_pos).mpr hzx_ge
  set z' := x + lam_s • (z - x)
  have hz'_sph : z' ∈ sphere x r := by
    rw [mem_sphere, dist_eq_norm, show z' - x = lam_s • (z - x) by simp [z'],
      norm_smul, Real.norm_of_nonneg hlam_pos.le,
      show lam_s * ‖z - x‖ = r from div_mul_cancel₀ r hzx_pos.ne']
  have hzΩ : z ∈ Ω := TauCeti.convexSection_subset hz
  have hconv_z' := hu_conv.2 hxΩ hzΩ (sub_nonneg.mpr hlam_le1) hlam_pos.le (by ring)
  have hpt : (1 - lam_s) • x + lam_s • z = z' := by simp only [z']; module
  rw [hpt] at hconv_z'
  have hdef_z' : u z' - u x - ⟪∇ u x, z' - x⟫_ℝ ≤ lam_s * (u z - u x - ⟪∇ u x, z - x⟫_ℝ) := by
    rw [show z' - x = lam_s • (z - x) by simp [z'], real_inner_smul_right]
    simp only [smul_eq_mul] at hconv_z'; linarith
  have hm_le : m ≤ u z' - u x - ⟪∇ u x, z' - x⟫_ℝ := hz₀_min hz'_sph
  have hdef_z_lt : u z - u x - ⟪∇ u x, z - x⟫_ℝ < m := by
    have h := (TauCeti.mem_convexSection_iff.mp hz).2
    simp only [innerₗ_apply_apply] at h; linarith
  have hdef_z_nn : 0 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := by
    linarith [convexOn_tangent_plane_le hΩ hu_cd hu_conv hxΩ hzΩ]
  nlinarith

/-- If `S_u(x, h)` is not contained in a bounded open set `T` with `x ∈ T` and `closure T ⊆ Ω`,
then there exist `s ∈ (0, h)` and `y ∈ frontier T` such that `S_u(x, s) ⊆ T` and
`u y = u x + ⟪∇ u x, y - x⟫ + s`. -/
private lemma exists_touching_frontier_convexSection {n : ℕ} (hn : 0 < n)
    {Ω T : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam h : ℝ} (hlam : 0 < lam) (hΩ : IsOpen Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hT : IsOpen T) (hTb : Bornology.IsBounded T)
    (hTcl : closure T ⊆ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ T)
    (hdet : lam ≤ mongeAmpereDet u x) (hh : 0 < h)
    (hnot : ¬ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h ⊆ T) :
    ∃ s ∈ Ioo 0 h, ∃ y ∈ frontier T,
      TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s ⊆ T ∧
      u y = u x + ⟪∇ u x, y - x⟫_ℝ + s := by
  set ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ _ (∇ u x)
  set A : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ h ∧ TauCeti.convexSection Ω u x ℓ t ⊆ T}
  obtain ⟨t₀, ht₀_pos, ht₀_sub⟩ := exists_pos_convexSection_subset_of_isOpen hn hlam hΩ hu_cd
    hu_conv hdet hT (subset_closure.trans hTcl) hx
  have hA_ne : A.Nonempty := ⟨min t₀ h, lt_min ht₀_pos hh, min_le_right _ _,
    (TauCeti.convexSection_mono_height (min_le_left _ _)).trans ht₀_sub⟩
  have hA_bdd : BddAbove A := ⟨h, fun _ ht ↦ ht.2.1⟩
  set s := sSup A
  have hs_pos : 0 < s := (lt_min ht₀_pos hh).trans_le
    (le_csSup hA_bdd ⟨lt_min ht₀_pos hh, min_le_right _ _,
      (TauCeti.convexSection_mono_height (min_le_left _ _)).trans ht₀_sub⟩)
  have hs_le : s ≤ h := csSup_le hA_ne (fun _ ht ↦ ht.2.1)
  have hSs_sub : TauCeti.convexSection Ω u x ℓ s ⊆ T := fun z hz ↦ by
    set d := u z - u x - ℓ (z - x)
    have hd_lt : d < s := by
      have h := (TauCeti.mem_convexSection_iff.mp hz).2
      simp only [d]; linarith
    obtain ⟨t, htA, hdt⟩ := exists_lt_of_lt_csSup hA_ne hd_lt
    exact htA.2.2 (TauCeti.mem_convexSection_iff.mpr
      ⟨TauCeti.convexSection_subset hz, by simp only [d] at hdt; linarith⟩)
  have hs_lt : s < h := lt_of_le_of_ne hs_le fun heq ↦ hnot (heq ▸ hSs_sub)
  have hfr_comp : IsCompact (frontier T) :=
    hTb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_Ω : frontier T ⊆ Ω := frontier_subset_closure.trans hTcl
  have hfr_ge : ∀ y ∈ frontier T, s ≤ u y - u x - ⟪∇ u x, y - x⟫_ℝ := fun y hy ↦ by
    by_contra hlt; push Not at hlt
    have hyS : y ∈ TauCeti.convexSection Ω u x ℓ s :=
      TauCeti.mem_convexSection_iff.mpr ⟨hfr_Ω hy, by simp only [ℓ, innerₗ_apply_apply]; linarith⟩
    have hyT : y ∈ T := hSs_sub hyS
    rw [hT.frontier_eq] at hy
    exact hy.2 hyT
  have hex : ∃ y ∈ frontier T, u y - u x - ⟪∇ u x, y - x⟫_ℝ ≤ s := by
    by_contra hall; push Not at hall
    obtain ⟨ε, hε_pos, hε_le, hfr_eps⟩ :
        ∃ ε > 0, s + ε ≤ h ∧ ∀ y ∈ frontier T, s + ε ≤ u y - u x - ⟪∇ u x, y - x⟫_ℝ := by
      rcases (frontier T).eq_empty_or_nonempty with hemp | hne
      · exact ⟨h - s, sub_pos.mpr hs_lt, by linarith, fun y hy ↦ by simp [hemp] at hy⟩
      · have hcont : ContinuousOn (fun y ↦ u y - u x - ⟪∇ u x, y - x⟫_ℝ) (frontier T) :=
          ((hu_cd.continuousOn.mono hfr_Ω).sub continuousOn_const).sub
            ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)
        obtain ⟨y₀, hy₀, hy₀_min⟩ := hfr_comp.exists_isMinOn hne hcont
        set gap := u y₀ - u x - ⟪∇ u x, y₀ - x⟫_ℝ - s
        have hgap : 0 < gap := sub_pos.mpr (hall y₀ hy₀)
        refine ⟨min gap (h - s), lt_min hgap (sub_pos.mpr hs_lt),
          by linarith [min_le_right gap (h - s)], fun y hy ↦ ?_⟩
        have hmin : u y₀ - u x - ⟪∇ u x, y₀ - x⟫_ℝ ≤ u y - u x - ⟪∇ u x, y - x⟫_ℝ := hy₀_min hy
        have hle1 : min gap (h - s) ≤ gap := min_le_left _ _
        simp only [gap] at hle1; linarith
    have hsub_eps : TauCeti.convexSection Ω u x ℓ (s + ε) ⊆ T := fun z hz ↦ by
      by_contra hzT
      have hzΩ : z ∈ Ω := TauCeti.convexSection_subset hz
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • z
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      set B : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ T}
      have hB_ne : B.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [γ] using hzT⟩
      have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩
      set t_star := sInf B
      have ht_ge0 : 0 ≤ t_star := le_csInf hB_ne (fun _ ht ↦ ht.1.1)
      have ht_le1 : t_star ≤ 1 := csInf_le hB_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa [γ] using hzT⟩
      have hB_closed : IsClosed B := isClosed_Icc.inter (hT.isClosed_compl.preimage hγ_cont)
      have ht_memB : t_star ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      have ht_pos : 0 < t_star := lt_of_le_of_ne ht_ge0 fun h0 ↦ by
        have : γ 0 ∉ T := h0 ▸ ht_memB.2
        exact this (by simpa [γ] using hx)
      have hγ_cl : γ t_star ∈ closure T := by
        rw [mem_closure_iff_seq_limit]
        refine ⟨fun k ↦ γ (t_star * (1 - 1 / ((k : ℝ) + 2))), fun k ↦ ?_, ?_⟩
        · have htk_lt : t_star * (1 - 1 / ((k : ℝ) + 2)) < t_star := by
            have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
            nlinarith
          have htk_ge : 0 ≤ t_star * (1 - 1 / ((k : ℝ) + 2)) := by
            have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            exact mul_nonneg ht_pos.le (sub_nonneg.mpr h1)
          by_contra hnotT
          have hmemB : t_star * (1 - 1 / ((k : ℝ) + 2)) ∈ B :=
            ⟨⟨htk_ge, htk_lt.le.trans ht_le1⟩, hnotT⟩
          exact (not_le_of_gt htk_lt) (csInf_le hB_bdd hmemB)
        · have htend : Tendsto (fun k : ℕ ↦ t_star * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 t_star) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
              have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              refine h1.congr fun k ↦ ?_
              simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
              ring
            have h2 : Tendsto (fun k : ℕ ↦ t_star * (1 - 1 / ((k : ℝ) + 2))) atTop
                (𝓝 (t_star * (1 - 0))) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
            simpa using h2
          exact (hγ_cont.tendsto t_star).comp htend
      have hγ_fr : γ t_star ∈ frontier T := by
        rw [hT.frontier_eq]; exact ⟨hγ_cl, ht_memB.2⟩
      have hxΩ : x ∈ Ω := (subset_closure.trans hTcl) hx
      have hconv_t := hu_conv.2 hxΩ hzΩ (sub_nonneg.mpr ht_le1) ht_ge0 (by ring)
      have hdef_lt : u (γ t_star) - u x - ⟪∇ u x, γ t_star - x⟫_ℝ < s + ε := by
        have hsub : γ t_star - x = t_star • (z - x) := by simp only [γ]; module
        rw [hsub, real_inner_smul_right]
        have hz_lt : u z - u x - ⟪∇ u x, z - x⟫_ℝ < s + ε := by
          have h := (TauCeti.mem_convexSection_iff.mp hz).2
          simp only [ℓ, innerₗ_apply_apply] at h; linarith
        have hz_nn : 0 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := by
          linarith [convexOn_tangent_plane_le hΩ hu_cd hu_conv hxΩ hzΩ]
        simp only [smul_eq_mul] at hconv_t
        have hmul : t_star * (u z - u x - ⟪∇ u x, z - x⟫_ℝ) < s + ε :=
          (mul_le_of_le_one_left hz_nn ht_le1).trans_lt hz_lt
        linarith
      linarith [hfr_eps (γ t_star) hγ_fr]
    have hmemA : s + ε ∈ A := ⟨by linarith, hε_le, hsub_eps⟩
    linarith [le_csSup hA_bdd hmemA]
  obtain ⟨y, hy_fr, hy_le⟩ := hex
  exact ⟨s, ⟨hs_pos, hs_lt⟩, y, hy_fr, hSs_sub, by linarith [hfr_ge y hy_fr]⟩

/-- One chord-reflection descent step inside a touching section `S_u(x, s) ⊆ S_u(0, t₂)`: produces
a point `m ∈ S_u(x, s)` with defect `< s / 2` and potential drop `u m < u x - η`. -/
private lemma exists_descent_point_in_touching_section {n : ℕ}
    {C_ch : ℝ≥0}
    (hC_ch : ∀ (G : Set (EuclideanSpace ℝ (Fin n))) [DecidablePred (· ∈ G)]
      (v : EuclideanSpace ℝ (Fin n) → ℝ) (lam Lam : ℝ≥0) (h k : ℝ),
      IsOpen G → Bornology.IsBounded G → ConvexOn ℝ G v → ContinuousOn v (closure G) →
      (∀ p ∈ frontier G, v p = 0) → (∀ p ∈ G, -k ≤ v p) →
      (lam : ℝ≥0∞) • volume.restrict G ≤
        TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ G then (v p : EReal) else ⊤) →
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ G then (v p : EReal) else ⊤) G ≤
        Lam * volume G →
      ∀ y ∈ G, 0 ≤ h → v y ≤ -h → ∀ z ∈ G, ∀ t : ℝ, 0 ≤ t →
        (C_ch : ℝ) * Lam * k ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t <
          lam * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) →
        y + t • (y - z) ∈ G)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam Lam t₁ t₂ s : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu0 : u 0 = 0)
    (hdet : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam)
    (hcl : closure (TauCeti.convexSection Ω u 0 0 t₂) ⊆ Ω)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.convexSection Ω u 0 0 t₁)
    (hy_fr : y ∈ frontier (TauCeti.convexSection Ω u 0 0 t₂))
    (hs_pos : 0 < s)
    (hs_le : s ≤ min ((t₂ - t₁) / 2)
      (3 / 16 * (lam / (2 * ((C_ch : ℝ) + 1) * Lam)) * ((t₂ - t₁) / 2)))
    (hSs_sub : TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s ⊆
      TauCeti.convexSection Ω u 0 0 t₂)
    (hy_eq : u y = u x + ⟪∇ u x, y - x⟫_ℝ + s) :
    ∃ m ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s,
      u m - u x - ⟪∇ u x, m - x⟫_ℝ < s / 2 ∧
      u m < u x - 3 / 32 * (lam / (2 * ((C_ch : ℝ) + 1) * Lam)) * (t₂ - t₁) := by
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  set τ₁ : ℝ := lam / (2 * ((C_ch : ℝ) + 1) * Lam)
  have hτ₁ : 0 < τ₁ := by positivity
  have hxΩ : x ∈ Ω := TauCeti.convexSection_subset hx
  have hyΩ : y ∈ Ω := hcl (frontier_subset_closure hy_fr)
  have hy_u : u y = t₂ := by
    simpa [hu0] using TauCeti.eq_of_mem_frontier_convexSection hΩ hu_cd.continuousOn
      continuous_zero hcl hy_fr
  have hSs_cl : closure (TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s) ⊆ Ω :=
    (closure_mono hSs_sub).trans hcl
  set z := (1 / 4 : ℝ) • x + (3 / 4 : ℝ) • y
  have hz_mem : z ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s := by
    have hconv := hu_conv.2 hxΩ hyΩ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
    refine TauCeti.mem_convexSection_iff.mpr
      ⟨hu_conv.1 hxΩ hyΩ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num), ?_⟩
    have hzx : z - x = (3 / 4 : ℝ) • (y - x) := by simp only [z]; module
    rw [innerₗ_apply_apply, hzx, real_inner_smul_right]
    simp only [smul_eq_mul] at hconv; linarith
  have hlt_ch1 : (C_ch : ℝ) * Lam * s ^ n * τ₁ < lam * s ^ n := by
    have hrew : (C_ch : ℝ) * Lam * s ^ n * τ₁ =
        ((C_ch : ℝ) / (2 * ((C_ch : ℝ) + 1))) * (lam * s ^ n) := by
      simp only [τ₁]; field_simp [hLam.ne', (by positivity : (C_ch : ℝ) + 1 ≠ 0)]
    rw [hrew]
    exact mul_lt_of_lt_one_left (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith [C_ch.coe_nonneg])
  have hq_mem : x + τ₁ • (x - z) ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s :=
    chord_mem_of_convexSection hC_ch hlam hlamLam hΩ hu_cd hu_conv hdet hxΩ
      (hΩb.subset (hSs_sub.trans TauCeti.convexSection_subset)) hSs_cl
      (TauCeti.mem_convexSection_iff.mpr ⟨hxΩ, by simp [hs_pos]⟩)
      hs_pos.le (by simp) hz_mem hτ₁.le hlt_ch1
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + τ₁ • (x - z))
  have hm_mem : m ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s :=
    (TauCeti.convex_convexSection hu_conv)
      (TauCeti.mem_convexSection_iff.mpr ⟨hxΩ, by simp [hs_pos]⟩) hq_mem
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hm_def_lt : u m - u x - ⟪∇ u x, m - x⟫_ℝ < s / 2 := by
    have hconv := hu_conv.2 hxΩ (TauCeti.convexSection_subset hq_mem)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hq_lt : u (x + τ₁ • (x - z)) - u x - ⟪∇ u x, (x + τ₁ • (x - z)) - x⟫_ℝ < s := by
      have h := (TauCeti.mem_convexSection_iff.mp hq_mem).2
      simp only [innerₗ_apply_apply] at h; linarith
    have hmx : m - x = (1 / 2 : ℝ) • ((x + τ₁ • (x - z)) - x) := by simp only [m]; module
    rw [hmx, real_inner_smul_right]; simp only [smul_eq_mul] at hconv; linarith
  have hmx_eq : m - x = -((3 / 8 * τ₁) • (y - x)) := by simp only [m, z]; module
  have hux_t1 : u x < t₁ := by simpa [hu0] using (TauCeti.mem_convexSection_iff.mp hx).2
  have hinner_ge : (t₂ - t₁) / 2 < ⟪∇ u x, y - x⟫_ℝ := by
    have hs_half : s ≤ (t₂ - t₁) / 2 := hs_le.trans (min_le_left _ _)
    linarith
  have hs_eta : s / 2 ≤ 3 / 32 * τ₁ * (t₂ - t₁) := by
    have h1 : s ≤ 3 / 16 * τ₁ * ((t₂ - t₁) / 2) := hs_le.trans (min_le_right _ _)
    linarith
  refine ⟨m, hm_mem, hm_def_lt, ?_⟩
  rw [hmx_eq, inner_neg_right, real_inner_smul_right] at hm_def_lt
  have hprod : 3 / 8 * τ₁ * ((t₂ - t₁) / 2) < 3 / 8 * τ₁ * ⟪∇ u x, y - x⟫_ℝ :=
    mul_lt_mul_of_pos_left hinner_ge (by positivity)
  linarith

/-- **Uniform interior section containment.** Given `n ≥ 1`, `0 < lam ≤ Lam`, and `0 < t₁ < t₂ < 1`,
there is a universal height `h_* > 0` (independent of domain geometry `r₁, r₂`) such that for
every normalized convex `C²` potential `u` with `lam ≤ det D²u ≤ Lam` and `closure S(0, t₂) ⊆ Ω`,
every section `S_u(x, h_*)` centered at `x ∈ S_u(0, t₁)` stays inside `S_u(0, t₂)`. -/
theorem exists_interior_convexSection_subset {n : ℕ} (hn : 0 < n)
    {lam Lam t₁ t₂ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1) :
    ∃ h_star > 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        closure (TauCeti.convexSection Ω u 0 0 t₂) ⊆ Ω →
        ∀ x ∈ TauCeti.convexSection Ω u 0 0 t₁,
          TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h_star ⊆
            TauCeti.convexSection Ω u 0 0 t₂ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C_ch, hC_ch⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume (E := EuclideanSpace ℝ (Fin n))
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hgap : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  set τ₁ : ℝ := lam / (2 * ((C_ch : ℝ) + 1) * Lam)
  have hτ₁ : 0 < τ₁ := by positivity
  set τ₂ : ℝ := lam / (2 ^ (n + 1) * ((C_ch : ℝ) + 1) * Lam)
  have hτ₂ : 0 < τ₂ := by positivity
  set Θ : ℝ := 2 + 1 / τ₂
  have hΘ_gt1 : 1 < Θ := by
    have : 0 < 1 / τ₂ := by positivity
    linarith
  set h₀ : ℝ := min ((t₂ - t₁) / 2) (3 / 16 * τ₁ * ((t₂ - t₁) / 2))
  have hh₀ : 0 < h₀ := lt_min (by positivity) (by positivity)
  set η : ℝ := 3 / 32 * τ₁ * (t₂ - t₁)
  have hη : 0 < η := by positivity
  set K : ℕ := Nat.ceil (t₁ / η)
  set h_star : ℝ := h₀ / Θ ^ K
  have hh_star : 0 < h_star := by positivity
  refine ⟨h_star, hh_star, fun {Ω u} hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hcl ↦ ?_⟩
  set T := TauCeti.convexSection Ω u 0 0 t₂
  have hTo : IsOpen T := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_zero
  have hTb : Bornology.IsBounded T := hΩb.subset TauCeti.convexSection_subset
  have hu_nn : ∀ p ∈ Ω, 0 ≤ u p := fun p hp ↦ by
    simpa [hu0, hgrad0] using convexOn_tangent_plane_le hΩ hu_cd hu_conv h0 hp
  have hind : ∀ k : ℕ, ∀ x ∈ TauCeti.convexSection Ω u 0 0 t₁,
      u x < ((k : ℝ) + 1) * η →
      TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (h₀ / Θ ^ k) ⊆ T := by
    intro k
    induction k with
    | zero =>
      intro x hx hux_lt
      by_contra hnot
      have hxΩ : x ∈ Ω := TauCeti.convexSection_subset hx
      obtain ⟨s, ⟨hs_pos, hs_lt⟩, y, hy_fr, hSs_sub, hy_eq⟩ :=
        exists_touching_frontier_convexSection hn hlam hΩ hu_cd hu_conv hTo hTb hcl
          (TauCeti.convexSection_mono_height ht₁₂.le hx) (hdet x hxΩ).1 (by simpa using hh₀) hnot
      have hs_le_h₀ : s ≤ h₀ := by simpa only [pow_zero, div_one] using hs_lt.le
      obtain ⟨m, hm_mem, -, hum_lt⟩ := exists_descent_point_in_touching_section hC_ch hlam hlamLam
        hΩ hΩb hu_cd hu_conv hu0 hdet hcl hx hy_fr hs_pos hs_le_h₀ hSs_sub hy_eq
      have hum_nn : 0 ≤ u m := hu_nn m (TauCeti.convexSection_subset hm_mem)
      simp only [Nat.cast_zero, zero_add, one_mul, η, τ₁] at hux_lt
      linarith
    | succ k ih =>
      intro x hx hux_lt
      by_contra hnot
      have hxΩ : x ∈ Ω := TauCeti.convexSection_subset hx
      obtain ⟨s, ⟨hs_pos, hs_lt⟩, y, hy_fr, hSs_sub, hy_eq⟩ :=
        exists_touching_frontier_convexSection hn hlam hΩ hu_cd hu_conv hTo hTb hcl
          (TauCeti.convexSection_mono_height ht₁₂.le hx) (hdet x hxΩ).1 (by positivity) hnot
      have hs_le_h₀ : s ≤ h₀ := hs_lt.le.trans (div_le_self hh₀.le (one_le_pow₀ hΘ_gt1.le))
      obtain ⟨m, hm_mem, hm_def_lt, hum_lt⟩ := exists_descent_point_in_touching_section hC_ch hlam
        hlamLam hΩ hΩb hu_cd hu_conv hu0 hdet hcl hx hy_fr hs_pos hs_le_h₀ hSs_sub hy_eq
      have hmΩ : m ∈ Ω := TauCeti.convexSection_subset hm_mem
      have hyΩ : y ∈ Ω := hcl (frontier_subset_closure hy_fr)
      have hSs_cl : closure (TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s) ⊆ Ω :=
        (closure_mono hSs_sub).trans hcl
      have hux_t1 : u x < t₁ := by simpa [hu0] using (TauCeti.mem_convexSection_iff.mp hx).2
      have hm_S1 : m ∈ TauCeti.convexSection Ω u 0 0 t₁ := by
        refine TauCeti.mem_convexSection_iff.mpr ⟨hmΩ, ?_⟩
        simp only [hu0, LinearMap.zero_apply, zero_add]
        have : u m < u x - η := by simpa only [η, τ₁] using hum_lt
        linarith
      have hm_lvl : u m < ((k : ℝ) + 1) * η := by
        push_cast at hux_lt; simp only [η, τ₁] at hux_lt ⊢; linarith
      have hlt_ch2 : (C_ch : ℝ) * Lam * s ^ n * τ₂ < lam * (s / 2) ^ n := by
        have hrew : (C_ch : ℝ) * Lam * s ^ n * τ₂ =
            ((C_ch : ℝ) / (2 * ((C_ch : ℝ) + 1))) * (lam * (s / 2) ^ n) := by
          simp only [τ₂, div_pow, pow_succ]
          field_simp [hLam.ne', (by positivity : (C_ch : ℝ) + 1 ≠ 0)]
        rw [hrew]
        exact mul_lt_of_lt_one_left (by positivity)
          (by rw [div_lt_one (by positivity)]; linarith [C_ch.coe_nonneg])
      have hy_lam_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
          u ((1 - r) • x + r • y) <
            u m + ⟪∇ u m, ((1 - r) • x + r • y) - m⟫_ℝ + (s + s / τ₂) := fun r hr ↦ by
        set yr := (1 - r) • x + r • y
        have hyr_mem : yr ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s := by
          have hconv := hu_conv.2 hxΩ hyΩ (sub_nonneg.mpr hr.2.le) hr.1.le (by ring)
          refine TauCeti.mem_convexSection_iff.mpr
            ⟨hu_conv.1 hxΩ hyΩ (sub_nonneg.mpr hr.2.le) hr.1.le (by ring), ?_⟩
          have hyrx : yr - x = r • (y - x) := by simp only [yr]; module
          rw [innerₗ_apply_apply, hyrx, real_inner_smul_right]
          simp only [smul_eq_mul] at hconv
          have hrs : r * s < s := mul_lt_of_lt_one_left hs_pos hr.2
          linarith [show (1 - r) * u x + r * u y =
            u x + r * ⟪∇ u x, y - x⟫_ℝ + r * s by rw [hy_eq]; ring]
        have hch := chord_mem_of_convexSection hC_ch hlam hlamLam hΩ hu_cd hu_conv hdet hxΩ
          (hTb.subset hSs_sub) hSs_cl hm_mem (half_pos hs_pos).le (by linarith)
          hyr_mem hτ₂.le hlt_ch2
        have hsup_x : u x + ((innerₗ _ (∇ u x)) m - (innerₗ _ (∇ u x)) x) ≤ u m := by
          rw [← map_sub, innerₗ_apply_apply]
          exact convexOn_tangent_plane_le hΩ hu_cd hu_conv hxΩ hmΩ
        have hsup_m : ∀ p ∈ Ω, u m + ((innerₗ _ (∇ u m)) p - (innerₗ _ (∇ u m)) m) ≤ u p :=
          fun p hp ↦ by
            rw [← map_sub, innerₗ_apply_apply]
            exact convexOn_tangent_plane_le hΩ hu_cd hu_conv hmΩ hp
        have heng := TauCeti.mem_convexSection_of_add_smul_sub_mem hsup_x hsup_m hyr_mem hτ₂ hch
        simpa [innerₗ_apply_apply] using (TauCeti.mem_convexSection_iff.mp heng).2
      have hpath_lim : Tendsto (fun r : ℝ ↦ (1 - r) • x + r • y) (𝓝[<] 1) (𝓝 y) := by
        have hcont : Continuous (fun r : ℝ ↦ (1 - r) • x + r • y) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hu_lim : Tendsto (fun r : ℝ ↦ u ((1 - r) • x + r • y)) (𝓝[<] 1) (𝓝 (u y)) :=
        (hu_cd.continuousOn.continuousAt (hΩ.mem_nhds hyΩ)).tendsto.comp hpath_lim
      have hrhs_lim : Tendsto (fun r : ℝ ↦ u m + ⟪∇ u m, ((1 - r) • x + r • y) - m⟫_ℝ +
            (s + s / τ₂)) (𝓝[<] 1) (𝓝 (u m + ⟪∇ u m, y - m⟫_ℝ + (s + s / τ₂))) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.inner (hpath_lim.sub tendsto_const_nhds))).add
          tendsto_const_nhds)
      have hy_le_m : u y ≤ u m + ⟪∇ u m, y - m⟫_ℝ + (s + s / τ₂) :=
        le_of_tendsto_of_tendsto hu_lim hrhs_lim
          (((eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)).and
            self_mem_nhdsWithin).mono fun r ⟨hr0, hr1⟩ ↦ (hy_lam_bound r ⟨hr0, hr1⟩).le)
      have hy_Sm : y ∈ TauCeti.convexSection Ω u m (innerₗ _ (∇ u m)) (h₀ / Θ ^ k) := by
        refine TauCeti.mem_convexSection_iff.mpr ⟨hyΩ, ?_⟩
        rw [innerₗ_apply_apply]
        have hΘs : Θ * s < h₀ / Θ ^ k := by
          have h1 : s * Θ < h₀ / Θ ^ (k + 1) * Θ :=
            mul_lt_mul_of_pos_right hs_lt (zero_lt_one.trans hΘ_gt1)
          have h2 : h₀ / Θ ^ (k + 1) * Θ = h₀ / Θ ^ k := by
            rw [pow_succ]; field_simp [(zero_lt_one.trans hΘ_gt1).ne']
          linarith
        have hlt_Θ : s + s / τ₂ < Θ * s := by
          rw [show Θ * s = 2 * s + s / τ₂ by simp only [Θ]; ring]; linarith
        linarith
      have hyT : y ∈ T := ih m hm_S1 hm_lvl hy_Sm
      rw [hTo.frontier_eq] at hy_fr
      exact hy_fr.2 hyT
  intro x hx
  have hux : u x < ((K : ℝ) + 1) * η := by
    have ht1_le : t₁ ≤ (K : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (t₁ / η))
    have hux_lt : u x < t₁ := by simpa [hu0] using (TauCeti.mem_convexSection_iff.mp hx).2
    linarith
  exact hind K x hx hux

end InteriorSectionContainment

section TangentGrowthInnerBall

/-- Reverse tangent-gap inequality deduced from section engulfing. -/
private lemma reverse_gap_le_of_engulfing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {θ H : ℝ}
    (hx : x ∈ Ω) (hθ : 1 ≤ θ)
    (hD : 0 ≤ u y - u x - ⟪∇ u x, y - x⟫_ℝ)
    (hH : 2 * (u y - u x - ⟪∇ u x, y - x⟫_ℝ) < H)
    (heng : ∀ h : ℝ, u y - u x - ⟪∇ u x, y - x⟫_ℝ < h → 2 * h ≤ H →
      TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h ⊆
        TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) (θ * h)) :
    u x - u y - ⟪∇ u y, x - y⟫_ℝ ≤ θ * (u y - u x - ⟪∇ u x, y - x⟫_ℝ) := by
  set D := u y - u x - ⟪∇ u x, y - x⟫_ℝ
  have hθ1 : 0 < θ + 1 := by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := min (ε / (θ + 1)) ((H - 2 * D) / 2)
  have hδ : 0 < δ := lt_min (div_pos hε hθ1) (by linarith)
  have hδH : 2 * (D + δ) ≤ H := by linarith [min_le_right (ε / (θ + 1)) ((H - 2 * D) / 2)]
  have hxS : x ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (D + δ) :=
    TauCeti.mem_convexSection_iff.mpr ⟨hx, by simp; linarith⟩
  have hmem := (TauCeti.mem_convexSection_iff.mp (heng (D + δ) (by linarith) hδH hxS)).2
  rw [innerₗ_apply_apply] at hmem
  have hδε : θ * δ ≤ ε :=
    calc θ * δ ≤ (θ + 1) * δ := by nlinarith
      _ ≤ (θ + 1) * (ε / (θ + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1.le
      _ = ε := mul_div_cancel₀ ε hθ1.ne'
  linarith

/-- **Uniform tangent growth and inner Euclidean ball bound for interior sections.**
Given `n ≥ 1`, `0 < r₁`, `0 < lam ≤ Lam`, there exist universal `α ∈ (0, 1]`, `R₀ > 0`, `M₀ > 0`,
and `h_* > 0` such that for every normalized convex `C²` potential `u` with `lam ≤ det D²u ≤ Lam`,
`ball 0 r₁ ⊆ S(0, 1)`, and `closure S(0, 7/8) ⊆ Ω`, every `x ∈ S(0, 5/8)` satisfies:
1. `S_u(x, h_*) ⊆ S(0, 7/8)`;
2. `u z - u x - ⟪∇u x, z - x⟫ ≤ M₀ * (‖z - x‖ / R₀)^{1 + α}` for `‖z - x‖ ≤ R₀`;
3. `ball x (R₀ * (t / M₀)^{1 / (1 + α)}) ⊆ S_u(x, t)` for all `0 < t ≤ M₀`. -/
theorem exists_tangent_growth_inner_ball_convexSection {n : ℕ} (hn : 0 < n)
    {r₁ lam Lam : ℝ} (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (α R₀ M₀ h_star : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < R₀ ∧ 0 < M₀ ∧ 0 < h_star ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω →
        (∀ x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8),
          TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h_star ⊆
            TauCeti.convexSection Ω u 0 0 (7 / 8)) ∧
        (∀ x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8),
          ∀ z : EuclideanSpace ℝ (Fin n), ‖z - x‖ ≤ R₀ →
            z ∈ TauCeti.convexSection Ω u 0 0 (3 / 4) ∧
            u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ M₀ * (‖z - x‖ / R₀) ^ (1 + α)) ∧
        (∀ x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8),
          ∀ t : ℝ, 0 < t → t ≤ M₀ →
            ball x (R₀ * (t / M₀) ^ (1 + α)⁻¹) ⊆
              TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨ρ₁, _, hρ₁, _, hball_58⟩ := exists_ball_subset_and_norm_gradient_le_convexSection hn
    hr₁ hlam hlamLam (t₁ := 5 / 8) (t₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, L₀, _, hL₀, hgrad_34⟩ := exists_ball_subset_and_norm_gradient_le_convexSection hn
    hr₁ hlam hlamLam (t₁ := 3 / 4) (t₂ := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h_star, hh_star, hcont_34⟩ := exists_interior_convexSection_subset hn hlam hlamLam
    (t₁ := 3 / 4) (t₂ := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_eng, heng⟩ :=
    TauCeti.exists_convexSection_subset_convexSection volume (E := EuclideanSpace ℝ (Fin n))
  set θ : ℝ := 1 + (C_eng : ℝ) * Lam / lam
  have hθ_ge1 : 1 ≤ θ := le_add_of_nonneg_right (by positivity)
  set α : ℝ := θ⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans_le hθ_ge1)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hθ_ge1
  set R₀ : ℝ := min (ρ₁ / 2) (h_star / (8 * (L₀ + 1)))
  have hR₀ : 0 < R₀ := lt_min (half_pos hρ₁) (by positivity)
  set M₀ : ℝ := 2 * L₀ * R₀
  have hM₀ : 0 < M₀ := by positivity
  refine ⟨α, R₀, M₀, h_star, hα_pos, hα_le1, hR₀, hM₀, hh_star,
    fun {Ω u} hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hball hcl78 ↦ ?_⟩
  classical
  have hcl34 : closure (TauCeti.convexSection Ω u 0 0 (3 / 4)) ⊆ Ω :=
    (closure_mono (TauCeti.convexSection_mono_height (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8))).trans
      hcl78
  have hball_58' := (hball_58 hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hball hcl34).1
  have hgrad_34' := (hgrad_34 hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hball hcl78).2
  have hcont_34' := hcont_34 hΩ hΩb h0 hu_cd hu_conv hu0 hgrad0 hdet hcl78
  have hMA := mongeAmpereMeasure_bounds_of_contDiffOn hΩ hu_cd hu_conv hdet
  have hcont_58 : ∀ x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8),
      TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h_star ⊆
        TauCeti.convexSection Ω u 0 0 (7 / 8) := fun x hx ↦
    hcont_34' x (TauCeti.convexSection_mono_height (by norm_num) hx)
  have hgrowth : ∀ x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8),
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z - x‖ ≤ R₀ →
        z ∈ TauCeti.convexSection Ω u 0 0 (3 / 4) ∧
        u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ M₀ * (‖z - x‖ / R₀) ^ (1 + α) := by
    intro x hx
    have hx34 : x ∈ TauCeti.convexSection Ω u 0 0 (3 / 4) :=
      TauCeti.convexSection_mono_height (by norm_num) hx
    have hxΩ : x ∈ Ω := TauCeti.convexSection_subset hx34
    have hcb_sub : ∀ z, ‖z - x‖ ≤ R₀ → z ∈ TauCeti.convexSection Ω u 0 0 (3 / 4) := fun z hz ↦
      hball_58' x hx (by
        rw [mem_ball, dist_eq_norm]
        exact hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))
    have hsoft : ∀ z : EuclideanSpace ℝ (Fin n), ‖z - x‖ ≤ R₀ →
        u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ θ * (u x - u z - ⟪∇ u z, x - z⟫_ℝ) := fun z hz ↦ by
      have hz34 : z ∈ TauCeti.convexSection Ω u 0 0 (3 / 4) := hcb_sub z hz
      have hzΩ : z ∈ Ω := TauCeti.convexSection_subset hz34
      have hD_nn : 0 ≤ u x - u z - ⟪∇ u z, x - z⟫_ℝ := by
        linarith [convexOn_tangent_plane_le hΩ hu_cd hu_conv hzΩ hxΩ]
      have hD_le : u x - u z - ⟪∇ u z, x - z⟫_ℝ ≤ 2 * L₀ * ‖z - x‖ := by
        have h1 := convexOn_tangent_plane_le hΩ hu_cd hu_conv hxΩ hzΩ
        have h2 : -⟪∇ u x, z - x⟫_ℝ ≤ L₀ * ‖z - x‖ :=
          (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgrad_34' x hx34) (norm_nonneg _)))
        have h3 : -⟪∇ u z, x - z⟫_ℝ ≤ L₀ * ‖z - x‖ := by
          rw [← norm_sub_rev x z]
          exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgrad_34' z hz34) (norm_nonneg _)))
        linarith
      have h2D_lt : 2 * (u x - u z - ⟪∇ u z, x - z⟫_ℝ) < h_star := by
        have hR : 8 * (L₀ + 1) * R₀ ≤ h_star := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (L₀ + 1))).mp
            (show R₀ ≤ h_star / (8 * (L₀ + 1)) from min_le_right _ _)
          linarith
        nlinarith
      refine reverse_gap_le_of_engulfing hzΩ hθ_ge1 hD_nn h2D_lt fun h hh h2h ↦ ?_
      have hloc_sub : TauCeti.convexSection Ω u z (innerₗ _ (∇ u z)) (2 * h) ⊆
          TauCeti.convexSection Ω u 0 0 (7 / 8) :=
        (TauCeti.convexSection_mono_height h2h).trans (hcont_34' z hz34)
      have hxS : x ∈ TauCeti.convexSection Ω u z (innerₗ _ (∇ u z)) h :=
        TauCeti.mem_convexSection_iff.mpr ⟨hxΩ, by rw [innerₗ_apply_apply]; linarith⟩
      have hsup : ∀ p ∈ Ω, ∀ q ∈ Ω,
          u p + ((innerₗ _ (∇ u p)) q - (innerₗ _ (∇ u p)) p) ≤ u q := fun p hp q hq ↦ by
        rw [← map_sub, innerₗ_apply_apply]
        exact convexOn_tangent_plane_le hΩ hu_cd hu_conv hp hq
      have hhi := heng Ω u z (innerₗ _ (∇ u z)) h lam.toNNReal Lam.toNNReal hΩ hu_conv
        (hsup z hzΩ) (hΩb.subset (hloc_sub.trans TauCeti.convexSection_subset))
        ((closure_mono hloc_sub).trans hcl78) (Real.toNNReal_pos.mpr hlam) hMA.1 hMA.2
        x hxS (innerₗ _ (∇ u x)) (hsup x hxΩ)
      simpa only [θ, Real.coe_toNNReal _ hlam.le, Real.coe_toNNReal _ hLam.le] using hhi
    intro z hz
    refine ⟨hcb_sub z hz, ?_⟩
    rcases eq_or_ne z x with rfl | hzx
    · simp [Real.zero_rpow (by positivity : (1 + α) ≠ 0)]
    have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    set v : EuclideanSpace ℝ (Fin n) := (R₀ / ‖z - x‖) • (z - x)
    have hv_norm : ‖v‖ = R₀ := by
      rw [show v = (R₀ / ‖z - x‖) • (z - x) from rfl, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR₀.le hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
    let f : ℝ → ℝ := fun s ↦ u (x + s • v) - u x - ⟪∇ u x, s • v⟫_ℝ
    let f' : ℝ → ℝ := fun s ↦ ⟪∇ u (x + s • v) - ∇ u x, v⟫_ℝ
    have hray_mem : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(x + s • v) - x‖ ≤ R₀ := fun s hs ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le, hv_norm]
      exact mul_le_of_le_one_left hR₀.le hs.2
    have hf_deriv : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦ by
      have hmem : x + s • v ∈ Ω := TauCeti.convexSection_subset (hcb_sub _ (hray_mem s hs))
      have hdu := ((hu_cd.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt two_ne_zero).hasGradientAt
      have hpath : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x
      have h1 : HasDerivAt (fun τ : ℝ ↦ u (x + τ • v)) ⟪∇ u (x + s • v), v⟫_ℝ s := by
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hdu.hasFDerivAt.comp_hasDerivAt s hpath
      have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪∇ u x, v⟫_ℝ) ⟪∇ u x, v⟫_ℝ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪∇ u x, v⟫_ℝ
      have heq : f = (fun τ ↦ u (x + τ • v) - u x) - (fun τ ↦ τ * ⟪∇ u x, v⟫_ℝ) := by
        funext τ; simp [f]
      rw [heq, show f' s = ⟪∇ u (x + s • v), v⟫_ℝ - ⟪∇ u x, v⟫_ℝ by simp [f', inner_sub_left]]
      exact (h1.sub_const (u x)).sub h2
    have hmono : MonotoneOn (fun s : ℝ ↦ f s / s ^ (1 + α)) (Ioc 0 1) := by
      refine TauCeti.monotoneOn_div_rpow_of_mul_le_mul_deriv (convex_Ioc 0 1) (fun _ hs ↦ hs.1)
        (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hf_deriv s (interior_subset hs)) fun s hs ↦ ?_
      have hs' := interior_subset hs
      have hs_soft := hsoft (x + s • v) (hray_mem s hs')
      have hrev : u x - u (x + s • v) - ⟪∇ u (x + s • v), x - (x + s • v)⟫_ℝ =
          s * f' s - f s := by
        have hsub : x - (x + s • v) = -(s • v) := by module
        rw [hsub, inner_neg_right, real_inner_smul_right]
        simp only [f, f', inner_sub_left, real_inner_smul_right]; ring
      rw [add_sub_cancel_left] at hs_soft
      rw [hrev] at hs_soft
      have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ_ge1
      have hdiv := (div_le_iff₀ hθ_pos).mpr (show f s ≤ (s * f' s - f s) * θ by linarith)
      have hident : (1 + α) * f s = f s + f s / θ := by simp only [α, div_eq_mul_inv]; ring
      linarith
    set t_ray := ‖z - x‖ / R₀
    have ht_mem : t_ray ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hnorm_pos hR₀, (div_le_one hR₀).mpr hz⟩
    have hle_end := hmono ht_mem ⟨zero_lt_one, le_rfl⟩ ht_mem.2
    dsimp only at hle_end
    rw [Real.one_rpow, div_one] at hle_end
    have hpt : x + t_ray • v = z := by
      simp only [t_ray, v, smul_smul, div_mul_div_cancel₀ hR₀.ne', div_self hnorm_pos.ne', one_smul,
        add_sub_cancel]
    have hft : f t_ray = u z - u x - ⟪∇ u x, z - x⟫_ℝ := by
      simp only [f]
      rw [hpt, show t_ray • v = z - x by rw [← hpt, add_sub_cancel_left]]
    have hf1_le : f 1 ≤ M₀ := by
      have hxv34 := hcb_sub (x + v) (by simp [hv_norm])
      have hxvΩ : x + v ∈ Ω := TauCeti.convexSection_subset hxv34
      have h1 := convexOn_tangent_plane_le hΩ hu_cd hu_conv hxvΩ hxΩ
      have h2 : -⟪∇ u (x + v), x - (x + v)⟫_ℝ ≤ L₀ * R₀ := by
        rw [show x - (x + v) = -v by module, inner_neg_right, neg_neg]
        exact (real_inner_le_norm _ _).trans (by rw [hv_norm]; gcongr; exact hgrad_34' _ hxv34)
      have h3 : -⟪∇ u x, v⟫_ℝ ≤ L₀ * R₀ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (by rw [hv_norm]; gcongr; exact hgrad_34' x hx34))
      simp only [f, one_smul, M₀]; linarith
    rw [hft, div_le_iff₀ (Real.rpow_pos_of_pos ht_mem.1 _)] at hle_end
    exact hle_end.trans (mul_le_mul_of_nonneg_right hf1_le (Real.rpow_nonneg ht_mem.1.le _))
  refine ⟨hcont_58, hgrowth, fun x hx t ht htM z hz ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  have h1α : 0 < 1 + α := by positivity
  have hr_le : R₀ * (t / M₀) ^ (1 + α)⁻¹ ≤ R₀ :=
    mul_le_of_le_one_right hR₀.le (Real.rpow_le_one (by positivity) ((div_le_one hM₀).mpr htM)
      (inv_nonneg.mpr h1α.le))
  have ⟨hz34, hdef⟩ := hgrowth x hx z (hz.le.trans hr_le)
  refine TauCeti.mem_convexSection_iff.mpr ⟨TauCeti.convexSection_subset hz34, ?_⟩
  rw [innerₗ_apply_apply]
  have hdiv_lt : ‖z - x‖ / R₀ < (t / M₀) ^ (1 + α)⁻¹ := (div_lt_iff₀ hR₀).mpr (by linarith)
  have hpow_lt : (‖z - x‖ / R₀) ^ (1 + α) < t / M₀ := by
    calc (‖z - x‖ / R₀) ^ (1 + α) < ((t / M₀) ^ (1 + α)⁻¹) ^ (1 + α) :=
          Real.rpow_lt_rpow (by positivity) hdiv_lt h1α
      _ = t / M₀ := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α.ne', Real.rpow_one]
  have hmul_lt : M₀ * (‖z - x‖ / R₀) ^ (1 + α) < t := by
    calc M₀ * (‖z - x‖ / R₀) ^ (1 + α) < M₀ * (t / M₀) := mul_lt_mul_of_pos_left hpow_lt hM₀
      _ = t := mul_div_cancel₀ t hM₀.ne'
  linarith

end TangentGrowthInnerBall

end TauCeti.PDE
