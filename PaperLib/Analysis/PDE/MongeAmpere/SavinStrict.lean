module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Section.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quantitative Caffarelli Strict Convexity and Section Diameter Decay

Under standard Lean axioms, quantitative strict convexity for convex solutions of the Monge–Ampère
equation with
two-sided Aleksandrov measure bounds `λ μ ≤ MA_v ≤ Λ μ`, avoiding compactness arguments.
We prove:
* `exists_strictConvexity_height_of_normalized`: on a normalized domain `G ⊆ ball 0 1` with
  `v = 0` on `frontier G` and `v z ≤ -1 / 2`, any supporting plane at `z` stays at height
  `≥ H₀ > 0` on `frontier G`, so `closure (S_v(z, H₀ / 2)) ⊆ G`;
* `exists_strictConvexity_height_of_convexSection`: affine-invariant section containment
  `z ∈ S_u(y, H / 2) → closure (S_u(z, H₀' * H)) ⊆ S_u(y, H)`;
* `exists_section_diam_rpow_le_of_normalized`: power-law diameter decay for sections of
  differentiable solutions on normalized domains.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in
/-- On a bounded open set `G`, a convex function continuous on `closure G` and nonpositive on
`frontier G` is nonpositive on `G`. -/
private lemma nonpos_on_of_convexOn_of_frontier_nonpos {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hv : ConvexOn ℝ G v)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x ≤ 0)
    {x : E} (hx : x ∈ G) : v x ≤ 0 := by
  classical
  have h0MA : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then ((0 : ℝ) : EReal) else ⊤) ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_const μ 0]
    exact bot_le
  exact le_of_mongeAmpereMeasure_le_of_le_frontier μ hGo hGb (convexOn_const 0 hv.1) hv
    continuousOn_const hvc h0MA hfr hx

include μ in
/-- On a bounded open set `G`, a convex function continuous on `closure G` and nonpositive on
`frontier G` is nonpositive on `closure G`. -/
private lemma nonpos_on_closure_of_convexOn_of_frontier_nonpos {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hv : ConvexOn ℝ G v)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x ≤ 0)
    {x : E} (hx : x ∈ closure G) : v x ≤ 0 := by
  by_cases hxG : x ∈ G
  · exact nonpos_on_of_convexOn_of_frontier_nonpos μ hGo hGb hv hvc hfr hxG
  · exact hfr x ⟨hx, by rwa [hGo.interior_eq]⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Pulling a convex function back along `T.symm` preserves openness, frontier, convexity, and
continuity on the closure. -/
private lemma preimage_symm_props (T : E ≃ᵃ[ℝ] E) {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hvc : ContinuousOn v (closure G)) :
    IsOpen (T.symm ⁻¹' G) ∧ frontier (T.symm ⁻¹' G) = T.symm ⁻¹' frontier G ∧
      ConvexOn ℝ (T.symm ⁻¹' G) (fun y ↦ v (T.symm y)) ∧
      ContinuousOn (fun y ↦ v (T.symm y)) (closure (T.symm ⁻¹' G)) := by
  set H := (AffineEquiv.toContinuousAffineEquiv T.symm).toHomeomorph
  refine ⟨hGo.preimage H.continuous, (H.preimage_frontier G).symm,
    hv.comp_affineMap (T.symm : E →ᵃ[ℝ] E), ?_⟩
  have hcl : closure (T.symm ⁻¹' G) = T.symm ⁻¹' closure G := (H.preimage_closure G).symm
  rw [hcl]
  exact hvc.comp H.continuous.continuousOn fun _ hy ↦ hy

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex function on an open set `G` lies above its tangent plane at any point of
differentiability in `G`. -/
lemma fderiv_sub_le_of_convexOn {G : Set E} {v : E → ℝ} (_hGo : IsOpen G) (hv : ConvexOn ℝ G v)
    {z : E} (hz : z ∈ G) (hd : DifferentiableAt ℝ v z) {x : E} (hx : x ∈ G) :
    v z + fderiv ℝ v z (x - z) ≤ v x := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • (x - z)) (x - z) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (x - z)).const_add z
  have hfz : HasFDerivAt v (fderiv ℝ v z) (z + (0 : ℝ) • (x - z)) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ v (z + t • (x - z))) (fderiv ℝ v z (x - z)) 0 :=
    hfz.comp_hasDerivAt 0 hline
  have htend := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (v (z + t • (x - z)) - v z) ≤ v x - v z := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hconv := hv.2 hz hx (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have hid : (1 - t) • z + t • x = z + t • (x - z) := by module
    rw [hid] at hconv
    simp only [smul_eq_mul] at hconv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hle : fderiv ℝ v z (x - z) ≤ v x - v z :=
    le_of_tendsto htend (by simpa only [smul_eq_mul, zero_smul, add_zero, zero_add] using hev)
  linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- From a point `z ∈ G` in a bounded open set `G`, a ray in a nonzero direction `d` hits
`frontier G` at a first positive time `t > 0`. -/
private lemma exists_ray_hit_frontier_general {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) {z d : E} (hz : z ∈ G) (hd : d ≠ 0) :
    ∃ t > 0, z + t • d ∈ frontier G ∧ ∀ s ∈ Ico (0 : ℝ) t, z + s • d ∈ G := by
  obtain ⟨R, hR⟩ := hGb.subset_ball z
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, z + s • d ∈ G}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, fun s hs ↦ by
    have : s = 0 := le_antisymm hs.2 hs.1
    simpa [this] using hz⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := by
    refine ⟨max R 0 / ‖d‖, fun t ht ↦ ?_⟩
    have hmem : z + t • d ∈ ball z R := hR (ht.2 t ⟨ht.1, le_rfl⟩)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hmem
    rw [le_div_iff₀ (norm_pos_iff.2 hd)]
    exact hmem.le.trans (le_max_left R 0)
  set t₀ : ℝ := sSup S
  have hcont : Continuous (fun s : ℝ ↦ z + s • d) := by fun_prop
  have hopen_pre : IsOpen {s : ℝ | z + s • d ∈ G} := hGo.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_pre 0 (by simpa using hz)
  have ht₀_pos : 0 < t₀ := by
    have hmem : ε / 2 ∈ S := ⟨by linarith, fun s hs ↦ hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])⟩
    exact lt_of_lt_of_le (half_pos hε) (le_csSup hbdd hmem)
  have hIco : ∀ s ∈ Ico (0 : ℝ) t₀, z + s • d ∈ G := fun s hs ↦ by
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact htS.2 s ⟨hs.1, hst.le⟩
  have hcl : z + t₀ • d ∈ closure G := by
    have htend : Tendsto (fun n : ℕ ↦ z + (t₀ * (1 - 1 / ((n : ℝ) + 2))) • d) atTop
        (𝓝 (z + t₀ • d)) := by
      have h1 : Tendsto (fun n : ℕ ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))) atTop
          (𝓝 (t₀ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      rw [sub_zero, mul_one] at h1
      exact (hcont.tendsto t₀).comp h1
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ hIco _ ⟨?_, ?_⟩)
    · have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_nonneg ht₀_pos.le (sub_nonneg.2 h2)
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
  have hnotG : z + t₀ • d ∉ G := by
    intro hG
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 hopen_pre t₀ hG
    have hmem : t₀ + δ / 2 ∈ S := by
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      by_cases hst : s < t₀
      · exact hIco s ⟨hs.1, hst⟩
      · exact hδball (by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hs.2])
    linarith [le_csSup hbdd hmem]
  exact ⟨t₀, ht₀_pos, ⟨hcl, by rwa [hGo.interior_eq]⟩, hIco⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Reversed tangent-error comparison from section engulfing
(adapted from `GradientHolder.lean`). -/
private lemma reverse_gap_le_of_engulfing {Ω : Set E} {u : E → ℝ} {x y : E}
    {ℓ m : E →ₗ[ℝ] ℝ} {θ H : ℝ} (hx : x ∈ Ω) (hθ : 1 ≤ θ)
    (hD : 0 ≤ u y - u x - ℓ (y - x)) (hH : 2 * (u y - u x - ℓ (y - x)) < H)
    (heng : ∀ h : ℝ, u y - u x - ℓ (y - x) < h → 2 * h ≤ H →
      convexSection Ω u x ℓ h ⊆ convexSection Ω u y m (θ * h)) :
    u x - u y - m (x - y) ≤ θ * (u y - u x - ℓ (y - x)) := by
  let D := u y - u x - ℓ (y - x)
  have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
  have hθ1 : 0 < θ + 1 := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min (ε / (θ + 1)) ((H - 2 * D) / 2)
  have hδ : 0 < δ := lt_min (div_pos hε hθ1) (by dsimp only [D]; linarith)
  have hδH : 2 * (D + δ) ≤ H := by
    have h := min_le_right (ε / (θ + 1)) ((H - 2 * D) / 2)
    dsimp only [δ]
    linarith
  have hxS : x ∈ convexSection Ω u x ℓ (D + δ) := by
    refine mem_convexSection_iff.2 ⟨hx, ?_⟩
    simp only [sub_self, map_zero]
    dsimp only [D] at hδ ⊢
    linarith
  have hs := mem_convexSection_iff.1 (heng (D + δ) (by dsimp only [D]; linarith) hδH hxS)
  have hδε : θ * δ ≤ ε := by
    calc θ * δ ≤ (θ + 1) * δ := by nlinarith
      _ ≤ (θ + 1) * (ε / (θ + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1.le
      _ = ε := mul_div_cancel₀ _ hθ1.ne'
  dsimp only [D] at hs hδε ⊢
  nlinarith only [hs.2, hδε]

include μ in
omit [Nontrivial E] in
/-- Single-scale height jump in quantitative Caffarelli strict convexity: if `w₀ ∈ frontier G`
has tangent error `ε ≤ γ * h / 2`, then the maximal normalized height `M h` jumps by at least
`Δ₀ = t₀ * c₂ / 8` between scales `γ * h` and `h`. -/
private lemma strictConvexity_step {lam Lam C_E : ℝ≥0} {G : Set E} [DecidablePred (· ∈ G)]
    {v : E → ℝ} {z w₀ p e : E} {m : E →ₗ[ℝ] ℝ} {c₂ γ t₀ h : ℝ}
    (hC_E : ∀ (S : Set E) [DecidablePred (· ∈ S)] (W : E → ℝ) (lam' Lam' : ℝ≥0)
      (h' k' : ℝ),
      IsOpen S → Bornology.IsBounded S → ConvexOn ℝ S W → ContinuousOn W (closure S) →
      (∀ x ∈ frontier S, W x = 0) → (∀ x ∈ S, -k' ≤ W x) →
      (lam' : ℝ≥0∞) • μ.restrict S ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (W x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (W x : EReal) else ⊤) S ≤ Lam' * μ S →
      ∀ y ∈ S, 0 ≤ h' → W y ≤ -h' → ∀ q ∈ S, ∀ t : ℝ, 0 ≤ t →
        (C_E : ℝ) * (Lam' : ℝ) * k' ^ finrank ℝ E * t < (lam' : ℝ) * h' ^ finrank ℝ E →
        y + t • (y - q) ∈ S)
    (hlam_pos : (0 : ℝ) < lam) (hLam_pos : (0 : ℝ) < Lam)
    (hc₂_pos : 0 < c₂) (hγ_pos : 0 < γ) (hγ_le_c₂ : γ ≤ c₂ / 200)
    (ht₀_pos : 0 < t₀) (ht₀_le1 : t₀ ≤ 1)
    (ht₀_le : t₀ ≤ (lam : ℝ) / (2 * 4 ^ finrank ℝ E * ((C_E : ℝ) + 1) * (Lam : ℝ)))
    (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hv : ConvexOn ℝ G v)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x = 0)
    (hMAlo : (lam : ℝ≥0∞) • μ.restrict G ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤))
    (hMAhi : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict G)
    (hp_small : 1 / 8 < ‖p‖) (hp_pos : 0 < ‖p‖)
    (hvtilde_cont : ContinuousOn (fun x ↦ v x - v z - m (x - z)) (closure G))
    (hvtilde_nn : ∀ x ∈ closure G, 0 ≤ v x - v z - m (x - z))
    (hxn_eq : ∀ x : E,
      (-v z / ‖p‖ + ⟪e, z - x⟫_ℝ) = (v x - v z - m (x - z) - v x) / ‖p‖)
    (hxn_nn : ∀ x ∈ closure G, 0 ≤ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ)
    (hxn_le3 : ∀ x ∈ closure G, -v z / ‖p‖ + ⟪e, z - x⟫_ℝ ≤ 3)
    (hxn_affine : ∀ (a b : ℝ) (x y : E), a + b = 1 →
      -v z / ‖p‖ + ⟪e, z - (a • x + b • y)⟫_ℝ =
        a * (-v z / ‖p‖ + ⟪e, z - x⟫_ℝ) + b * (-v z / ‖p‖ + ⟪e, z - y⟫_ℝ))
    (hw₀ : w₀ ∈ frontier G)
    (hxn_w₀_le : -v z / ‖p‖ + ⟪e, z - w₀⟫_ℝ ≤ 8 * (v w₀ - v z - m (w₀ - z)))
    (hM_nonempty : ∀ k : ℝ, 0 ≤ k →
      ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ k}).Nonempty)
    (hM_bdd : ∀ k : ℝ,
      BddAbove ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ k}))
    (hM_ge_c₂ : ∀ k : ℝ, 0 ≤ k →
      c₂ ≤ sSup ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ k}))
    (hM_le3 : ∀ k : ℝ, 0 ≤ k →
      sSup ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ k}) ≤ 3)
    (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hεh : v w₀ - v z - m (w₀ - z) ≤ γ * h / 2) :
    t₀ * c₂ / 8 ≤
      sSup ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ h}) -
      sSup ((fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ) ''
        {x | x ∈ G ∧ v x - v z - m (x - z) ≤ γ * h}) := by
  classical
  set n := finrank ℝ E
  set vtilde : E → ℝ := fun x ↦ v x - v z - m (x - z)
  set xn : E → ℝ := fun x ↦ -v z / ‖p‖ + ⟪e, z - x⟫_ℝ
  set M : ℝ → ℝ := fun k ↦ sSup (xn '' {x | x ∈ G ∧ vtilde x ≤ k})
  set ε : ℝ := vtilde w₀
  set η : ℝ := γ * h
  have hη_pos : 0 < η := by positivity
  by_contra hsmall
  push Not at hsmall
  set δ : ℝ := M η / 2
  have hMη : M η = 2 * δ := by dsimp only [δ]; ring
  have hδ_lo : c₂ / 2 ≤ δ := by dsimp only [δ]; linarith [hM_ge_c₂ η hη_pos.le]
  have hδ_pos : 0 < δ := by linarith only [hc₂_pos, hδ_lo]
  have hδ_hi : δ ≤ 3 / 2 := by dsimp only [δ]; linarith [hM_le3 η hη_pos.le]
  have hMh_diff : M h - M η ≤ t₀ / 4 * δ := by
    have hΔ : t₀ * c₂ / 8 ≤ t₀ / 4 * δ := by nlinarith only [hδ_lo, ht₀_pos]
    linarith only [hsmall, hΔ]
  set α : ℝ := h / 12
  have hα_eq : α = h / 12 := rfl
  have hα_pos : 0 < α := by positivity
  have hα_lt_p : α < ‖p‖ := by dsimp only [α]; linarith only [hh8, hp_small]
  set L : E →ₗ[ℝ] ℝ := -m + α • innerₗ E e
  set cW : ℝ := -v z + m z - α * ((-v z) / ‖p‖ + ⟪e, z⟫_ℝ - δ)
  set W : E → ℝ := fun x ↦ v x + L x + cW
  have hW_eq : ∀ x : E, W x = vtilde x - α * (xn x - δ) := fun x ↦ by
    simp only [W, L, cW, vtilde, xn, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, map_sub, inner_sub_right]
    ring
  have hW_cont : ContinuousOn W (closure G) :=
    (hvc.add L.continuous_of_finiteDimensional.continuousOn).add continuousOn_const
  have hW_fr_pos : ∀ x ∈ frontier G, α * δ ≤ W x := fun x hx ↦ by
    rw [hW_eq]
    have hvx0 : v x = 0 := hfr x hx
    have hvt : vtilde x = ‖p‖ * xn x := by
      dsimp only [vtilde, xn]
      rw [hxn_eq, hvx0, sub_zero, mul_div_cancel₀ _ hp_pos.ne']
    have hxn0 : 0 ≤ xn x := hxn_nn x hx.1
    nlinarith only [hvt, hxn0, hα_lt_p]
  set S : Set E := {x ∈ G | W x < 0}
  have hSG : S ⊆ G := fun _ hx ↦ hx.1
  have hSo : IsOpen S := (hW_cont.mono subset_closure).isOpen_inter_preimage hGo isOpen_Iio
  have hSb : Bornology.IsBounded S := hGb.subset hSG
  have hS_sub_cl : S ⊆ {y ∈ closure G | W y ≤ 0} :=
    fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
  have hW_cl_le0 : ∀ x ∈ closure S, W x ≤ 0 := fun x hx ↦
    (closure_minimal hS_sub_cl
      (hW_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) hx).2
  have hScl : closure S ⊆ G := fun x hx ↦ by
    have hxcl : x ∈ closure G := closure_mono hSG hx
    by_contra hxG
    have hxfr : x ∈ frontier G := ⟨hxcl, by rwa [hGo.interior_eq]⟩
    linarith only [hW_fr_pos x hxfr, hW_cl_le0 x hx, mul_pos hα_pos hδ_pos]
  have hW_frS : ∀ x ∈ frontier S, W x = 0 := fun x hx ↦ by
    have hxG : x ∈ G := hScl hx.1
    have hnotS : x ∉ S := by simpa [hSo.interior_eq] using hx.2
    have hge0 : 0 ≤ W x := by
      by_contra hlt0
      exact hnotS ⟨hxG, not_le.1 hlt0⟩
    linarith only [hge0, hW_cl_le0 x hx.1]
  have hS_xn : ∀ x ∈ S, xn x ≤ M h := fun x hx ↦ by
    have hvt_lt : vtilde x < h := by
      have h1 : W x < 0 := hx.2
      rw [hW_eq] at h1
      have h3 : xn x ≤ 3 := hxn_le3 x (subset_closure hx.1)
      nlinarith only [h1, h3, hα_eq, hα_pos, hδ_pos, hh]
    exact le_csSup (hM_bdd h) ⟨x, ⟨hx.1, hvt_lt.le⟩, rfl⟩
  have hW_low : ∀ x ∈ S, -(2 * α * δ) ≤ W x := fun x hx ↦ by
    rw [hW_eq]
    have h1 : 0 ≤ vtilde x := hvtilde_nn x (subset_closure hx.1)
    have h2 : xn x - δ ≤ 2 * δ := by
      have h3 := hS_xn x hx
      nlinarith only [h3, hMh_diff, hMη, ht₀_le1, hδ_pos]
    nlinarith only [h1, h2, hα_pos]
  have hlt_sup : M η - t₀ / 8 * δ < M η := by
    linarith only [mul_pos (div_pos ht₀_pos (by norm_num : (0 : ℝ) < 8)) hδ_pos]
  obtain ⟨_, ⟨zstar, ⟨hzstarG, hzstar_vt⟩, rfl⟩, hzstar_xn⟩ :=
    exists_lt_of_lt_csSup (hM_nonempty η hη_pos.le) hlt_sup
  have hη_le : η ≤ 1 / 8 * (α * δ) := by
    have h1 : η = 12 * γ * α := by simp only [η, α]; ring
    have h2 : γ ≤ δ / 100 := by linarith only [hγ_le_c₂, hδ_lo]
    nlinarith only [h1, h2, hα_pos, hδ_pos]
  have hxn_diff : 7 / 8 * δ < xn zstar - δ := by
    nlinarith only [hzstar_xn, hMη, ht₀_le1, hδ_pos]
  have hW_zstar : W zstar ≤ -(1 / 2 * (α * δ)) := by
    rw [hW_eq]
    nlinarith only [hzstar_vt, hxn_diff, hη_le, hα_pos, hδ_pos]
  have hzstarS : zstar ∈ S := ⟨hzstarG, by linarith only [hW_zstar, mul_pos hα_pos hδ_pos]⟩
  have hS_eq_sec : S = convexSection G v zstar (-L) (-W zstar) := by
    ext x
    simp only [S, mem_ofPred_eq, mem_convexSection_iff, W, LinearMap.neg_apply, map_sub]
    constructor <;> rintro ⟨hxG, hlt'⟩ <;> exact ⟨hxG, by linarith⟩
  have hW_conv : ConvexOn ℝ S W := by
    rw [hS_eq_sec]
    exact convexOn_convexSection_add_linearMap hv L cW
  have hW_contS : ContinuousOn W (closure S) := hW_cont.mono (closure_mono hSG)
  have hMA_S_lo : (lam : ℝ≥0∞) • μ.restrict S ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (W x : EReal) else ⊤) := by
    have h1 := smul_restrict_le_mongeAmpereMeasure_ite_convexSection_add_linearMap μ
      (Ω := G) (u := v) (x := zstar) (ℓ := -L) (h := -W zstar) hGo hv L cW hMAlo
    simpa only [← hS_eq_sec, W] using h1
  have hMA_S_hi :
      mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (W x : EReal) else ⊤) S ≤
        Lam * μ S := by
    have h1 := mongeAmpereMeasure_ite_convexSection_add_linearMap μ
      (Ω := G) (u := v) (x := zstar) (ℓ := -L) (h := -W zstar) hGo hv L cW
    simp only [← hS_eq_sec, W] at h1
    rw [h1, Measure.restrict_apply_self]
    refine (Measure.le_iff'.1 hMAhi S).trans ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hSo.measurableSet,
      inter_eq_left.2 hSG]
  have hxn_w₀_small : xn w₀ < δ / 8 := by
    have h1 : 8 * ε ≤ 4 * η := by dsimp only [ε, η]; linarith only [hεh]
    have h2 : 4 * η ≤ c₂ / 400 := by
      have hη_eq : η = γ * h := rfl
      nlinarith only [hη_eq, hγ_le_c₂, hh8, hh, hc₂_pos]
    linarith only [hxn_w₀_le, h1, h2, hδ_lo, hc₂_pos]
  have hxn_cont : Continuous xn :=
    continuous_const.add (continuous_const.inner (continuous_const.sub continuous_id))
  have hw'_ex : ∃ w' ∈ G, vtilde w' < η ∧ xn w' < δ / 4 := by
    have hopen1 : ∀ᶠ x in 𝓝[closure G] w₀, vtilde x < η :=
      (hvtilde_cont w₀ hw₀.1).eventually
        (Iio_mem_nhds (by dsimp only [vtilde, η]; linarith only [hεh, hη_pos]))
    have hopen2 : ∀ᶠ x in 𝓝[closure G] w₀, xn x < δ / 4 :=
      (hxn_cont.continuousWithinAt (s := closure G) (x := w₀)).eventually
        (Iio_mem_nhds (by linarith only [hxn_w₀_small, hδ_pos]))
    have hboth : ∀ᶠ x in 𝓝[closure G] w₀, vtilde x < η ∧ xn x < δ / 4 :=
      hopen1.and hopen2
    rw [eventually_nhdsWithin_iff] at hboth
    obtain ⟨U, hUprop, hUo, hUw₀⟩ := _root_.mem_nhds_iff.1 hboth
    obtain ⟨w', hw'U, hw'G⟩ := _root_.mem_closure_iff.1 hw₀.1 U hUo hUw₀
    exact ⟨w', hw'G, hUprop hw'U (subset_closure hw'G)⟩
  obtain ⟨w', hw'G, hw'_vt, hw'_xn⟩ := hw'_ex
  have hdenom_pos : 0 < xn zstar - xn w' := by
    nlinarith only [hzstar_xn, hw'_xn, hMη, ht₀_le1, hδ_pos]
  set τ : ℝ := (5 / 4 * δ - xn w') / (xn zstar - xn w')
  have hτ0 : 0 < τ := div_pos (by linarith only [hw'_xn, hδ_pos]) hdenom_pos
  have hτ1 : τ < 1 := by
    rw [div_lt_one hdenom_pos]
    nlinarith only [hzstar_xn, hMη, ht₀_le1, hδ_pos]
  set q : E := (1 - τ) • w' + τ • zstar
  have hqG : q ∈ G := hv.1 hw'G hzstarG (by linarith only [hτ1]) hτ0.le (by ring)
  have hq_xn : xn q = 5 / 4 * δ := by
    have hq_aff : xn q = (1 - τ) * xn w' + τ * xn zstar :=
      hxn_affine (1 - τ) τ w' zstar (by ring)
    rw [hq_aff]
    have hne : xn zstar - xn w' ≠ 0 := hdenom_pos.ne'
    simp only [τ]
    field_simp
    ring
  have hq_vt : vtilde q ≤ η := by
    have hconv_vt : ConvexOn ℝ G vtilde := by
      have heq : vtilde = fun x ↦ v x + (-m) x + (-v z + m z) := by
        ext x; simp [vtilde, map_sub]; ring
      rw [heq]
      exact (hv.add ((-m).convexOn hv.1)).add_const _
    have h1 : vtilde ((1 - τ) • w' + τ • zstar) ≤
        (1 - τ) * vtilde w' + τ * vtilde zstar := by
      simpa only [smul_eq_mul] using
        hconv_vt.2 hw'G hzstarG (by linarith only [hτ1]) hτ0.le (by ring)
    change vtilde ((1 - τ) • w' + τ • zstar) ≤ η
    have hvt_z : vtilde zstar ≤ η := hzstar_vt
    nlinarith only [h1, hw'_vt, hvt_z, hτ0, hτ1]
  have hqS : q ∈ S := by
    refine ⟨hqG, ?_⟩
    rw [hW_eq, hq_xn]
    nlinarith only [hq_vt, hη_le, mul_pos hα_pos hδ_pos]
  have hstep_lt : (C_E : ℝ) * (Lam : ℝ) * (2 * α * δ) ^ n * t₀ <
      (lam : ℝ) * (1 / 2 * (α * δ)) ^ n := by
    have hαδ_pos : 0 < α * δ := mul_pos hα_pos hδ_pos
    have h1 : (2 * α * δ) ^ n = 2 ^ n * (α * δ) ^ n := by rw [mul_assoc, mul_pow]
    have h2 : (1 / 2 * (α * δ)) ^ n = (1 / 2 : ℝ) ^ n * (α * δ) ^ n := mul_pow _ _ _
    rw [h1, h2]
    have hcoeff : (C_E : ℝ) * (Lam : ℝ) * 2 ^ n * t₀ < (lam : ℝ) * (1 / 2 : ℝ) ^ n := by
      have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have hmul : (C_E : ℝ) * (Lam : ℝ) * 2 ^ n * t₀ ≤
          (C_E : ℝ) * (Lam : ℝ) * 2 ^ n *
            ((lam : ℝ) / (2 * 4 ^ n * ((C_E : ℝ) + 1) * (Lam : ℝ))) := by gcongr
      have hsimp : (C_E : ℝ) * (Lam : ℝ) * 2 ^ n *
            ((lam : ℝ) / (2 * 4 ^ n * ((C_E : ℝ) + 1) * (Lam : ℝ))) =
          ((C_E : ℝ) / (2 * ((C_E : ℝ) + 1))) * ((lam : ℝ) * (1 / 2 : ℝ) ^ n) := by
        have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
        have hCne : ((C_E : ℝ) + 1) ≠ 0 := by positivity
        have hinv : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
        rw [hinv, ← h4]
        field_simp
      have hlt_one : (C_E : ℝ) / (2 * ((C_E : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [C_E.coe_nonneg]
      calc (C_E : ℝ) * (Lam : ℝ) * 2 ^ n * t₀
          ≤ ((C_E : ℝ) / (2 * ((C_E : ℝ) + 1))) * ((lam : ℝ) * (1 / 2 : ℝ) ^ n) := by
            rw [← hsimp]; exact hmul
        _ < 1 * ((lam : ℝ) * (1 / 2 : ℝ) ^ n) :=
            mul_lt_mul_of_pos_right hlt_one (by positivity)
        _ = (lam : ℝ) * (1 / 2 : ℝ) ^ n := one_mul _
    calc (C_E : ℝ) * (Lam : ℝ) * (2 ^ n * (α * δ) ^ n) * t₀
        = ((C_E : ℝ) * (Lam : ℝ) * 2 ^ n * t₀) * (α * δ) ^ n := by ring
      _ < ((lam : ℝ) * (1 / 2 : ℝ) ^ n) * (α * δ) ^ n :=
          mul_lt_mul_of_pos_right hcoeff (by positivity)
      _ = (lam : ℝ) * ((1 / 2 : ℝ) ^ n * (α * δ) ^ n) := by ring
  have hystarS : zstar + t₀ • (zstar - q) ∈ S :=
    hC_E S W lam Lam (1 / 2 * (α * δ)) (2 * α * δ) hSo hSb hW_conv hW_contS hW_frS hW_low
      hMA_S_lo hMA_S_hi zstar hzstarS (by positivity) hW_zstar q hqS t₀ ht₀_pos.le hstep_lt
  have hystar_xn : xn (zstar + t₀ • (zstar - q)) = (1 + t₀) * xn zstar + (-t₀) * xn q := by
    have hid : zstar + t₀ • (zstar - q) = (1 + t₀) • zstar + (-t₀) • q := by module
    rw [hid]
    exact hxn_affine (1 + t₀) (-t₀) zstar q (by ring)
  have h15 : 15 / 8 * δ < xn zstar := by nlinarith only [hzstar_xn, hMη, ht₀_le1, hδ_pos]
  have h15t : t₀ * (15 / 8 * δ) < t₀ * xn zstar := mul_lt_mul_of_pos_left h15 ht₀_pos
  have hbig : M h < xn (zstar + t₀ • (zstar - q)) := by
    rw [hystar_xn, hq_xn]
    nlinarith only [hzstar_xn, h15t, hMh_diff, hMη, ht₀_pos, hδ_pos]
  linarith only [hbig, hS_xn _ hystarS]

/-- **Quantitative Caffarelli strict convexity on normalized domains.**
Let `G ⊆ ball 0 1` be open, `v` convex on `G`, continuous on `closure G`, vanishing on
`frontier G`, with two-sided Monge–Ampère bounds `lam μ ≤ MA_v ≤ Lam μ` on `G`
(`0 < lam ≤ Lam`). Then there exists `H₀ > 0`, depending only on `(E, μ, lam, Lam)`, such that
for every `z ∈ G` with `v z ≤ -1 / 2` and every supporting slope `m` at `z`, the tangent error
`H₀ ≤ v w - v z - m (w - z)` on `frontier G`, and hence
`closure (convexSection G v z m (H₀ / 2)) ⊆ G`. -/
theorem exists_strictConvexity_height_of_normalized (lam Lam : ℝ≥0)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ H₀ ≤ 1 / 4 ∧
      ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
        IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContinuousOn v (closure G) →
        (∀ x ∈ frontier G, v x = 0) →
        (lam : ℝ≥0∞) • μ.restrict G ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict G →
        ∀ z ∈ G, v z ≤ -1 / 2 → ∀ m : E →ₗ[ℝ] ℝ,
          (∀ x ∈ G, v z + (m x - m z) ≤ v x) →
          (∀ w ∈ frontier G, H₀ ≤ v w - v z - m (w - z)) ∧
            closure (convexSection G v z m (H₀ / 2)) ⊆ G := by
  classical
  obtain ⟨C_E, hC_E⟩ := exists_add_smul_sub_mem_of_mongeAmpereMeasure_le μ (E := E)
  set n := finrank ℝ E
  have hLam_pos : (0 : ℝ) < Lam := NNReal.coe_pos.2 (hlam.trans_le hlamLam)
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  set d₀ : ℝ := 1 / (2 ^ (3 * n) * (Lam : ℝ))
  have hd₀_pos : 0 < d₀ := by positivity
  set c₂ : ℝ := min (d₀ / 2) 1
  have hc₂_pos : 0 < c₂ := lt_min (half_pos hd₀_pos) one_pos
  have hc₂_le1 : c₂ ≤ 1 := min_le_right _ _
  set γ : ℝ := min (c₂ / 200) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_c₂ : γ ≤ c₂ / 200 := min_le_left _ _
  set t₀ : ℝ := min 1 ((lam : ℝ) / (2 * 4 ^ n * ((C_E : ℝ) + 1) * (Lam : ℝ)))
  have ht₀_pos : 0 < t₀ := lt_min one_pos (by positivity)
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  set Δ₀ : ℝ := t₀ * c₂ / 8
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set N : ℕ := Nat.ceil (3 / Δ₀) + 1
  have hN_gt : 3 < (N : ℝ) * Δ₀ := by
    have h1 : 3 / Δ₀ ≤ (Nat.ceil (3 / Δ₀) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (3 / Δ₀) : ℝ) + 1 := by simp [N]
    rw [h2, add_mul, one_mul]
    have h3 : 3 ≤ (Nat.ceil (3 / Δ₀) : ℝ) * Δ₀ := (div_le_iff₀ hΔ₀_pos).1 h1
    linarith
  set H₀ : ℝ := (1 / 16 : ℝ) * γ ^ N
  have hH₀_pos : 0 < H₀ := by positivity
  have hH₀_le : H₀ ≤ 1 / 4 := by
    have hpow : γ ^ N ≤ 1 := pow_le_one₀ hγ_pos.le (by linarith)
    dsimp only [H₀]
    nlinarith
  refine ⟨H₀, hH₀_pos, hH₀_le,
    fun G _ v hGo hG1 hv hvc hfr hMAlo hMAhi z hz hvz m hm ↦ ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hcl_ball : closure G ⊆ closedBall 0 1 :=
    (closure_mono hG1).trans closure_ball_subset_closedBall
  -- First prove the lower bound on `frontier G`; closure containment follows immediately.
  suffices hbd : ∀ w ∈ frontier G, H₀ ≤ v w - v z - m (w - z) by
    refine ⟨hbd, fun x hx ↦ ?_⟩
    have hxcl : x ∈ closure G := closure_mono convexSection_subset hx
    by_contra hxG
    have hxfr : x ∈ frontier G := ⟨hxcl, by rwa [hGo.interior_eq]⟩
    have hcont_sub : ContinuousOn (fun y ↦ v y - v z - m (y - z)) (closure G) :=
      (hvc.sub continuousOn_const).sub
        (m.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousOn
    have hle : v x - v z - m (x - z) ≤ H₀ / 2 := by
      have hSsub : convexSection G v z m (H₀ / 2) ⊆
          {y ∈ closure G | v y - v z - m (y - z) ≤ H₀ / 2} := fun y hy ↦ by
        obtain ⟨hyG, hylt⟩ := mem_convexSection_iff.1 hy
        exact ⟨subset_closure hyG, by linarith⟩
      have hclosed : IsClosed {y ∈ closure G | v y - v z - m (y - z) ≤ H₀ / 2} :=
        hcont_sub.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      exact (closure_minimal hSsub hclosed hx).2
    linarith [hbd x hxfr]
  -- Let `p` be the Riesz dual of `m`, so `m x = ⟪p, x⟫_ℝ`.
  set p : E := (InnerProductSpace.toDual ℝ E).symm m.toContinuousLinearMap
  have hmp : ∀ x : E, m x = ⟪p, x⟫_ℝ := fun x ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
      (y := m.toContinuousLinearMap) (x := x)).symm
  -- Nonpositivity of `v` on `closure G` and nonnegativity of `ṽ` on `closure G`.
  have hv_le0 : ∀ x ∈ closure G, v x ≤ 0 := fun x hx ↦
    nonpos_on_closure_of_convexOn_of_frontier_nonpos μ hGo hGb hv hvc
      (fun y hy ↦ (hfr y hy).le) hx
  set vtilde : E → ℝ := fun x ↦ v x - v z - m (x - z)
  have hvtilde_cont : ContinuousOn vtilde (closure G) :=
    (hvc.sub continuousOn_const).sub
      (m.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousOn
  have hvtilde_nn : ∀ x ∈ closure G, 0 ≤ vtilde x := fun x hx ↦ by
    have hsub : G ⊆ {y ∈ closure G | 0 ≤ vtilde y} := fun y hy ↦ by
      refine ⟨subset_closure hy, ?_⟩
      have := hm y hy
      dsimp only [vtilde]
      rw [map_sub]
      linarith
    have hclosed : IsClosed {y ∈ closure G | 0 ≤ vtilde y} :=
      hvtilde_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    exact (closure_minimal hsub hclosed hx).2
  -- Case 1: small slope `‖p‖ ≤ 1 / 8`.
  by_cases hp_small : ‖p‖ ≤ 1 / 8
  · intro w hw
    have hw_norm : ‖w‖ ≤ 1 := by simpa using hcl_ball hw.1
    have hz_norm : ‖z‖ ≤ 1 := (by simpa using hG1 hz : ‖z‖ < 1).le
    have hwz : ‖w - z‖ ≤ 2 := (norm_sub_le w z).trans (by linarith)
    have hinner : m (w - z) ≤ 1 / 4 := by
      rw [hmp]
      calc ⟪p, w - z⟫_ℝ ≤ |⟪p, w - z⟫_ℝ| := le_abs_self _
        _ ≤ ‖p‖ * ‖w - z‖ := abs_real_inner_le_norm p (w - z)
        _ ≤ (1 / 8) * 2 := by gcongr
        _ = 1 / 4 := by norm_num
    rw [hfr w hw]
    linarith
  -- Case 2: large slope `‖p‖ > 1 / 8`.
  push Not at hp_small
  have hp_pos : 0 < ‖p‖ := by linarith
  -- Lower bound `d₀ ≤ infDist z Gᶜ` from the Aleksandrov maximum principle.
  have hinfDist : d₀ ≤ infDist z Gᶜ := by
    have hamp := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hGo hGb hv hvc
      (fun x hx ↦ (hfr x hx).ge) hz
    have hBpos : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
    have hBtop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hMAG : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) G ≤
        (Lam : ℝ≥0∞) * μ (ball 0 1) := by
      refine (Measure.le_iff'.1 hMAhi G).trans ?_
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_self]
      gcongr
    have hdiam : diam G ≤ 2 :=
      (diam_mono hG1 isBounded_ball).trans ((diam_ball zero_le_one).trans_eq (mul_one 2))
    have hpow_lo : ENNReal.ofReal (1 / 2 : ℝ) ^ n ≤ ENNReal.ofReal (-v z) ^ n :=
      pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (by linarith)) n
    have hinf_nn : 0 ≤ infDist z Gᶜ := infDist_nonneg
    have hcomb : ENNReal.ofReal (1 / 2 : ℝ) ^ n * μ (ball 0 1) ≤
        ENNReal.ofReal (2 ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ) * μ (ball 0 1) := by
      have h1 : ENNReal.ofReal (1 / 2 : ℝ) ^ n * μ (ball 0 1) ≤
          2 ^ (n + 1) * ENNReal.ofReal (diam G ^ (n - 1) * infDist z Gᶜ) *
            ((Lam : ℝ≥0∞) * μ (ball 0 1)) :=
        (mul_le_mul_left hpow_lo _).trans (hamp.trans (mul_le_mul_right hMAG _))
      have h2 : diam G ^ (n - 1) * infDist z Gᶜ ≤ 2 ^ (n - 1) * infDist z Gᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hdiam _) infDist_nonneg
      have h3 : (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1) * infDist z Gᶜ) *
          (Lam : ℝ≥0∞) = ENNReal.ofReal (2 ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ) := by
        have h2pow : ((2 : ℝ≥0∞) ^ (n + 1)) = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        rw [h2pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hn1 : 1 ≤ n := finrank_pos
        have hexp : n + 1 + (n - 1) = 2 * n := by omega
        calc (2 : ℝ) ^ (n + 1) * (2 ^ (n - 1) * infDist z Gᶜ) * (Lam : ℝ)
            = (2 : ℝ) ^ (n + 1 + (n - 1)) * (Lam : ℝ) * infDist z Gᶜ := by rw [pow_add]; ring
          _ = (2 : ℝ) ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ := by rw [hexp]
      calc ENNReal.ofReal (1 / 2 : ℝ) ^ n * μ (ball 0 1)
          ≤ 2 ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1) * infDist z Gᶜ) *
              ((Lam : ℝ≥0∞) * μ (ball 0 1)) := h1.trans (by gcongr)
        _ = (2 ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1) * infDist z Gᶜ) * (Lam : ℝ≥0∞)) *
              μ (ball 0 1) := by ring
        _ = ENNReal.ofReal (2 ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ) * μ (ball 0 1) := by
            rw [h3]
    have hcancel := (ENNReal.mul_le_mul_iff_left hBpos.ne' hBtop).1 hcomb
    rw [← ENNReal.ofReal_pow (by norm_num)] at hcancel
    have hreal : (1 / 2 : ℝ) ^ n ≤ 2 ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcancel
    dsimp only [d₀]
    rw [div_le_iff₀ (by positivity)]
    have hpow_eq : (2 : ℝ) ^ (3 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := h2n.symm
      _ ≤ (2 : ℝ) ^ n * (2 ^ (2 * n) * (Lam : ℝ) * infDist z Gᶜ) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = infDist z Gᶜ * (2 ^ (3 * n) * (Lam : ℝ)) := by rw [hpow_eq]; ring
  -- Unit direction `e = ‖p‖⁻¹ • p` and height `xn x = (vtilde x - v x) / ‖p‖`.
  set e : E := ‖p‖⁻¹ • p
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp_pos.ne']
  have hep : ⟪p, e⟫_ℝ = ‖p‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hz_ball : z + (d₀ / 2) • e ∈ G := by
    by_contra hnot
    have hdle : infDist z Gᶜ ≤ d₀ / 2 := by
      refine (infDist_le_dist_of_mem hnot).trans ?_
      rw [dist_eq_norm, show z - (z + (d₀ / 2) • e) = -((d₀ / 2) • e) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hd₀_pos).le, he_norm, mul_one]
    linarith
  have hxz_ge : c₂ ≤ (-v z) / ‖p‖ := by
    have hsup := hm (z + (d₀ / 2) • e) hz_ball
    have hv0 : v (z + (d₀ / 2) • e) ≤ 0 := hv_le0 _ (subset_closure hz_ball)
    have hmd : m (z + (d₀ / 2) • e) - m z = (d₀ / 2) * ‖p‖ := by
      rw [← map_sub, add_sub_cancel_left, map_smul, smul_eq_mul, hmp, hep]
    have hdiv : d₀ / 2 ≤ (-v z) / ‖p‖ := by
      rw [le_div_iff₀ hp_pos]
      linarith
    exact (min_le_left _ _).trans hdiv
  set xn : E → ℝ := fun x ↦ (-v z) / ‖p‖ + ⟪e, z - x⟫_ℝ
  have hxn_eq : ∀ x : E, xn x = (vtilde x - v x) / ‖p‖ := fun x ↦ by
    simp only [xn, vtilde, hmp, e, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    field_simp
    ring
  have hxn_cont : Continuous xn :=
    continuous_const.add (continuous_const.inner (continuous_const.sub continuous_id))
  have hxn_nn : ∀ x ∈ closure G, 0 ≤ xn x := fun x hx ↦ by
    rw [hxn_eq]
    exact div_nonneg (by linarith [hvtilde_nn x hx, hv_le0 x hx]) hp_pos.le
  have hxn_z : c₂ ≤ xn z := by
    simpa only [xn, sub_self, inner_zero_right, add_zero] using hxz_ge
  have hxn_affine : ∀ (a b : ℝ) (x y : E), a + b = 1 →
      xn (a • x + b • y) = a * xn x + b * xn y := fun a b x y hab ↦ by
    have hsub : z - (a • x + b • y) = a • (z - x) + b • (z - y) := by
      calc z - (a • x + b • y) = (a + b) • z - (a • x + b • y) := by rw [hab, one_smul]
        _ = a • (z - x) + b • (z - y) := by module
    simp only [xn, hsub, inner_add_right, inner_smul_right]
    calc (-v z) / ‖p‖ + (a * ⟪e, z - x⟫_ℝ + b * ⟪e, z - y⟫_ℝ)
        = (a + b) * ((-v z) / ‖p‖) + (a * ⟪e, z - x⟫_ℝ + b * ⟪e, z - y⟫_ℝ) := by
            rw [hab, one_mul]
      _ = a * ((-v z) / ‖p‖ + ⟪e, z - x⟫_ℝ) +
            b * ((-v z) / ‖p‖ + ⟪e, z - y⟫_ℝ) := by ring
  -- Assume by contradiction that some `w₀ ∈ frontier G` has `vtilde w₀ < H₀`.
  intro w₀ hw₀
  by_contra hlt
  push Not at hlt
  set ε : ℝ := vtilde w₀
  have hε_nn : 0 ≤ ε := hvtilde_nn w₀ hw₀.1
  have hε_lt_H₀ : ε < H₀ := hlt
  have hε_lt_eighth : ε < 1 / 8 := hε_lt_H₀.trans_le (by
    have hpow : γ ^ N ≤ 1 := pow_le_one₀ hγ_pos.le (by linarith)
    dsimp only [H₀]
    nlinarith)
  have hxn_w₀ : xn w₀ = ε / ‖p‖ := by
    rw [hxn_eq, hfr w₀ hw₀, sub_zero]
  have hxn_w₀_le : xn w₀ ≤ 8 * ε := by
    rw [hxn_w₀, div_le_iff₀ hp_pos]
    nlinarith
  have hxn_le3 : ∀ x ∈ closure G, xn x ≤ 3 := fun x hx ↦ by
    have hdiff : xn x = xn w₀ + ⟪e, w₀ - x⟫_ℝ := by
      simp only [xn]
      rw [show z - x = (z - w₀) + (w₀ - x) by abel, inner_add_right]
      ring
    have hw₀_norm : ‖w₀‖ ≤ 1 := by simpa using hcl_ball hw₀.1
    have hx_norm : ‖x‖ ≤ 1 := by simpa using hcl_ball hx
    have hnorm : ‖w₀ - x‖ ≤ 2 := (norm_sub_le w₀ x).trans (by linarith)
    have hinner : ⟪e, w₀ - x⟫_ℝ ≤ 2 :=
      (le_abs_self _).trans
        ((abs_real_inner_le_norm e (w₀ - x)).trans (by rw [he_norm]; linarith))
    linarith
  -- Define `M h := sSup {xn x | x ∈ G ∧ vtilde x ≤ h}`.
  set M : ℝ → ℝ := fun h ↦ sSup (xn '' {x ∈ G | vtilde x ≤ h})
  have hM_nonempty : ∀ h : ℝ, 0 ≤ h →
      (xn '' {x ∈ G | vtilde x ≤ h}).Nonempty := fun h hh ↦
    ⟨xn z, z, ⟨hz, by simp [vtilde, hh]⟩, rfl⟩
  have hM_bdd : ∀ h : ℝ, BddAbove (xn '' {x ∈ G | vtilde x ≤ h}) := fun h ↦
    ⟨3, by rintro _ ⟨x, hx, rfl⟩; exact hxn_le3 x (subset_closure hx.1)⟩
  have hM_ge_c₂ : ∀ h : ℝ, 0 ≤ h → c₂ ≤ M h := fun h hh ↦
    hxn_z.trans (le_csSup (hM_bdd h) ⟨z, ⟨hz, by simp [vtilde, hh]⟩, rfl⟩)
  have hM_le3 : ∀ h : ℝ, 0 ≤ h → M h ≤ 3 := fun h hh ↦
    csSup_le (hM_nonempty h hh)
      (by rintro _ ⟨x, hx, rfl⟩; exact hxn_le3 x (subset_closure hx.1))
  -- One-step growth: for `h ∈ (0, 1/8]` with `ε ≤ γ * h / 2`, `M h - M (γ * h) ≥ Δ₀`.
  have hstep : ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ε ≤ γ * h / 2 →
      Δ₀ ≤ M h - M (γ * h) := fun h hh hh8 hεh ↦
    strictConvexity_step μ hC_E hlam_pos hLam_pos hc₂_pos hγ_pos hγ_le_c₂ ht₀_pos ht₀_le1
      (min_le_right _ _) hGo hGb hv hvc hfr hMAlo hMAhi hp_small hp_pos hvtilde_cont hvtilde_nn
      hxn_eq hxn_nn hxn_le3 hxn_affine hw₀ hxn_w₀_le hM_nonempty hM_bdd hM_ge_c₂ hM_le3
      hh hh8 hεh
  -- Telescope `M ((1/8) * γ^k) - M ((1/8) * γ^(k+1)) ≥ Δ₀` for `k = 0, ..., N - 1`.
  have htele : ∀ k ≤ N, (k : ℝ) * Δ₀ ≤ M (1 / 8) - M ((1 / 8) * γ ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      have hih := ih hkN
      set hkval : ℝ := (1 / 8 : ℝ) * γ ^ k
      have hhk_pos : 0 < hkval := by positivity
      have hhk_le8 : hkval ≤ 1 / 8 := by
        have hpow : γ ^ k ≤ 1 := pow_le_one₀ hγ_pos.le (by linarith)
        dsimp only [hkval]
        nlinarith
      have hε_le : ε ≤ γ * hkval / 2 := by
        have hpow_le : γ ^ N ≤ γ ^ (k + 1) :=
          pow_le_pow_of_le_one hγ_pos.le (by linarith) hk
        have hEq : γ * hkval / 2 = (1 / 16 : ℝ) * γ ^ (k + 1) := by
          simp only [hkval, pow_succ]; ring
        rw [hEq]
        dsimp only [H₀] at hε_lt_H₀
        nlinarith [hε_lt_H₀]
      have hst := hstep hkval hhk_pos hhk_le8 hε_le
      have hnext : γ * hkval = (1 / 8 : ℝ) * γ ^ (k + 1) := by
        simp only [hkval, pow_succ]; ring
      rw [hnext] at hst
      push_cast
      linarith
  have hfin := htele N le_rfl
  have hM0_le : M (1 / 8) ≤ 3 := hM_le3 (1 / 8) (by norm_num)
  have hMN_ge : 0 ≤ M ((1 / 8) * γ ^ N) := by
    linarith [hM_ge_c₂ ((1 / 8) * γ ^ N) (by positivity)]
  linarith

/-- **Affine-invariant strict convexity for interior sections.**
There exists a universal constant `H₀' ∈ (0, 1 / 2]` depending only on `(E, μ, lam, Lam)`
such that if `S = convexSection Ω u y ℓ H` is bounded with `closure S ⊆ Ω` and
`lam μ ≤ MA_u ≤ Lam μ` on `Ω`, then for every `z ∈ convexSection Ω u y ℓ (H / 2)` and
every supporting slope `m` of `u` at `z`,
`closure (convexSection Ω u z m (H₀' * H)) ⊆ convexSection Ω u y ℓ H`. -/
theorem exists_strictConvexity_height_of_convexSection (lam Lam : ℝ≥0)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ H₀' : ℝ, 0 < H₀' ∧ H₀' ≤ 1 / 2 ∧
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E)
        (ℓ : E →ₗ[ℝ] ℝ) (H : ℝ),
        IsOpen Ω → ConvexOn ℝ Ω u → y ∈ Ω →
        (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) →
        Bornology.IsBounded (convexSection Ω u y ℓ H) →
        closure (convexSection Ω u y ℓ H) ⊆ Ω →
        (lam : ℝ≥0∞) • μ.restrict Ω ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict Ω →
        ∀ z ∈ convexSection Ω u y ℓ (H / 2), ∀ m : E →ₗ[ℝ] ℝ,
          (∀ x ∈ Ω, u z + (m x - m z) ≤ u x) →
          closure (convexSection Ω u z m (H₀' * H)) ⊆ convexSection Ω u y ℓ H := by
  classical
  obtain ⟨r, hr, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  obtain ⟨C_up, hC_up⟩ := exists_mul_measure_convexSection_sq_le_mul_ofReal_pow μ (E := E)
  obtain ⟨C_lo, hC_lo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure μ (E := E)
  set n := finrank ℝ E
  set B1 := (μ (ball (0 : E) 1)).toReal
  set Br := (μ (ball (0 : E) r)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hBr_pos : 0 < Br :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hLam_pos : (0 : ℝ) < Lam := NNReal.coe_pos.2 (hlam.trans_le hlamLam)
  -- Universal bounds `c_min ≤ |det T⁻¹|² / H^n ≤ c_max`.
  set c_min : ℝ := 1 / (((C_lo : ℝ) + 1) * (Lam : ℝ) * B1 ^ 2)
  set c_max : ℝ := ((C_up : ℝ) + 1) / ((lam : ℝ) * Br ^ 2)
  have hc_min_pos : 0 < c_min := by positivity
  have hc_max_pos : 0 < c_max := by positivity
  set lam' : ℝ≥0 := (min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  set Lam' : ℝ≥0 := (max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  have hlam'_pos : 0 < lam' := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]
    exact lt_min (by positivity) (by positivity)
  have hlam'Lam' : lam' ≤ Lam' := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact min_le_max
  obtain ⟨H₀, hH₀_pos, hH₀_le, hstrict⟩ :=
    exists_strictConvexity_height_of_normalized μ lam' Lam' hlam'_pos hlam'Lam'
  refine ⟨H₀ / 2, half_pos hH₀_pos, by linarith,
    fun Ω _ u y ℓ H hΩ hu hy hℓ hSb hSΩ hMAlo hMAhi z hz m hm ↦ ?_⟩
  have hH_pos : 0 < H := by
    have := pos_of_mem_convexSection (hℓ z (convexSection_subset hz)) hz
    linarith
  set S := convexSection Ω u y ℓ H
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hSo : IsOpen S := isOpen_convexSection hΩ huc hℓc
  have hSc : Convex ℝ S := convex_convexSection hu
  have hyS : y ∈ S := mem_convexSection_iff.2 ⟨hy, by simpa using hH_pos⟩
  obtain ⟨T, hTr, hT1⟩ := hnorm S hSc hSb ⟨y, hSo.interior_eq.symm ▸ hyS⟩
  rw [show T '' S = T.symm ⁻¹' S from T.toEquiv.image_eq_preimage_symm S] at hTr hT1
  set G' := T.symm ⁻¹' S
  set d := |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hd_pos : 0 < d := by
    refine abs_pos.2 ?_
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det T.symm.linear).ne_zero
  have hμS : μ S = ENNReal.ofReal d * μ G' := by
    rw [← addHaar_image_affineEquiv μ T.symm, image_preimage_eq _ T.symm.surjective]
  have hμG'_top : μ G' ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hT1)
  have hμS_top : μ S ≠ ⊤ := by
    rw [hμS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμG'_top
  -- Bound `c_min ≤ d² / H^n ≤ c_max`.
  have hratio_lo : c_min ≤ d ^ 2 / H ^ n := by
    have hvol := hC_lo Ω u y ℓ H hΩ hu hy hSb hSΩ
    have hMAS : mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) S ≤
        (Lam : ℝ≥0∞) * μ S := by
      refine (Measure.le_iff'.1 hMAhi S).trans ?_
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hSo.measurableSet,
        inter_eq_left.2 convexSection_subset]
    have h1 : ENNReal.ofReal H ^ n ≤ (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2 := by
      calc ENNReal.ofReal H ^ n
          ≤ C_lo * μ S * ((Lam : ℝ≥0∞) * μ S) := hvol.trans (by gcongr)
        _ = (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2 := by ring
    have h2 : μ S ≤ ENNReal.ofReal d * μ (ball 0 1) := by
      rw [hμS]; exact mul_le_mul_right (measure_mono hT1) _
    have h3 : ENNReal.ofReal (H ^ n) ≤
        ENNReal.ofReal (((C_lo : ℝ) + 1) * (Lam : ℝ) * (d * B1) ^ 2) := by
      have hB1eq : μ (ball (0 : E) 1) = ENNReal.ofReal B1 :=
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      rw [ENNReal.ofReal_pow hH_pos.le]
      refine h1.trans ?_
      have hC_le : (C_lo : ℝ≥0∞) ≤ ENNReal.ofReal ((C_lo : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2
          ≤ ENNReal.ofReal ((C_lo : ℝ) + 1) * ENNReal.ofReal (Lam : ℝ) *
              (ENNReal.ofReal d * ENNReal.ofReal B1) ^ 2 := by
            rw [ENNReal.ofReal_coe_nnreal, ← hB1eq]
            gcongr
        _ = ENNReal.ofReal (((C_lo : ℝ) + 1) * (Lam : ℝ) * (d * B1) ^ 2) := by
            rw [← ENNReal.ofReal_mul hd_pos.le, ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    dsimp only [c_min]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hratio_hi : d ^ 2 / H ^ n ≤ c_max := by
    have hvol := hC_up Ω u y ℓ H lam hΩ hu hℓ hSb hSΩ hMAlo
    have h2 : ENNReal.ofReal d * μ (ball 0 r) ≤ μ S := by
      rw [hμS]; exact mul_le_mul_right (measure_mono hTr) _
    have hBreq : μ (ball (0 : E) r) = ENNReal.ofReal Br :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have h3 : ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2) ≤
        ENNReal.ofReal (((C_up : ℝ) + 1) * H ^ n) := by
      have hC_le : (C_up : ℝ≥0∞) ≤ ENNReal.ofReal ((C_up : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2)
          = (lam : ℝ≥0∞) * (ENNReal.ofReal d * μ (ball 0 r)) ^ 2 := by
            rw [hBreq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hd_pos.le]
        _ ≤ (lam : ℝ≥0∞) * μ S ^ 2 := by gcongr
        _ ≤ C_up * ENNReal.ofReal H ^ n := hvol
        _ ≤ ENNReal.ofReal ((C_up : ℝ) + 1) * ENNReal.ofReal (H ^ n) := by
            rw [ENNReal.ofReal_pow hH_pos.le]; gcongr
        _ = ENNReal.ofReal (((C_up : ℝ) + 1) * H ^ n) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    dsimp only [c_max]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Rescale `v x = H⁻¹ * (u x - u y - ℓ (x - y) - H)` on `S` and pull back to `G'`.
  set c₀ : ℝ := ℓ y - u y - H
  set v₀ : E → ℝ := fun x ↦ u x + (-ℓ) x + c₀
  set v : E → ℝ := fun x ↦ H⁻¹ * v₀ x
  set v' : E → ℝ := fun x' ↦ v (T.symm x')
  have hv₀_conv : ConvexOn ℝ S v₀ := convexOn_convexSection_add_linearMap hu (-ℓ) c₀
  have hv₀_cont : ContinuousOn v₀ (closure S) :=
    continuousOn_closure_convexSection_add_linearMap huc hℓc.neg hSΩ c₀
  have hv_conv : ConvexOn ℝ S v := hv₀_conv.smul (inv_pos.2 hH_pos).le
  have hv_cont : ContinuousOn v (closure S) := continuousOn_const.mul hv₀_cont
  have hv_fr : ∀ x ∈ frontier S, v x = 0 := fun x hx ↦ by
    have heq := eq_of_mem_frontier_convexSection hΩ huc hℓc hSΩ hx
    simp only [v, v₀, c₀, LinearMap.neg_apply, map_sub] at heq ⊢
    have : u x + -ℓ x + (ℓ y - u y - H) = 0 := by linarith
    rw [this, mul_zero]
  obtain ⟨hG'o, hfr', hv'_conv, hv'_cont⟩ := preimage_symm_props T hSo hv_conv hv_cont
  have hv'_fr : ∀ x' ∈ frontier G', v' x' = 0 := fun x' hx' ↦
    hv_fr (T.symm x') (by rw [hfr'] at hx'; exact hx')
  -- Transfer two-sided MA measure bounds to `v'` on `G'`.
  have hMAv : mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
      ENNReal.ofReal ((H⁻¹) ^ n) •
        (mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)).restrict S := by
    rw [show (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
        (fun x ↦ if x ∈ S then ((H⁻¹ * v₀ x : ℝ) : EReal) else ⊤) from rfl,
      mongeAmpereMeasure_ite_mul_of_pos μ (inv_pos.2 hH_pos),
      mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu (-ℓ) c₀]
  have hMAv'_lo : (lam' : ℝ≥0∞) • μ.restrict G' ≤
      mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hlo_s := Measure.le_iff'.1 hMAlo (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hlo_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by
        rw [image_inter_preimage], addHaar_image_affineEquiv μ T.symm]
    have hlam'_le :
        (lam' : ℝ≥0∞) ≤ ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)
          ≤ (lam : ℝ) * c_min := min_le_left _ _
        _ ≤ (lam : ℝ) * (d ^ 2 / H ^ n) := by gcongr
        _ = d ^ 2 / H ^ n * (lam : ℝ) := by ring
    calc (lam' : ℝ≥0∞) * μ (s ∩ G')
        ≤ (ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞)) * μ (s ∩ G') := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) * ((lam : ℝ≥0∞) *
            (ENNReal.ofReal d * μ (s ∩ G')))) := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]
          ring
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by rw [hμeq]
      _ ≤ _ := by gcongr
  have hMAv'_hi : mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) ≤
      (Lam' : ℝ≥0∞) • μ.restrict G' := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hhi_s := Measure.le_iff'.1 hMAhi (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hhi_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by
        rw [image_inter_preimage], addHaar_image_affineEquiv μ T.symm]
    have hLam'_ge :
        ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞) ≤ (Lam' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc d ^ 2 / H ^ n * (Lam : ℝ) = (Lam : ℝ) * (d ^ 2 / H ^ n) := by ring
        _ ≤ (Lam : ℝ) * c_max := by gcongr
        _ ≤ max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max) := le_max_right _ _
    calc ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)
              (T.symm '' s ∩ S))
        ≤ ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * (ENNReal.ofReal d * μ (s ∩ G')))) := by rw [hμeq]
      _ = (ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞)) * μ (s ∩ G') := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]
          ring
      _ ≤ (Lam' : ℝ≥0∞) * μ (s ∩ G') := by gcongr
  -- Apply normalized strict convexity to `v'` at `z' = T z` with transformed slope `m'`.
  set z' : E := T z
  have hzS : z ∈ S := convexSection_mono_height (by linarith) hz
  have hz'G' : z' ∈ G' := by simp [G', z', hzS]
  have hv'z' : v' z' ≤ -1 / 2 := by
    have hz_lt := (mem_convexSection_iff.1 hz).2
    simp only [v', z', AffineEquiv.symm_apply_apply, v, v₀, c₀, LinearMap.neg_apply,
      map_sub] at hz_lt ⊢
    rw [show (-1 / 2 : ℝ) = H⁻¹ * (-(H / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hH_pos).le
  set m' : E →ₗ[ℝ] ℝ := (H⁻¹ • (m - ℓ)).comp (T.symm.linear : E →ₗ[ℝ] E)
  have hm' : ∀ x' ∈ G', v' z' + (m' x' - m' z') ≤ v' x' := fun x' hx' ↦ by
    have hsup := hm (T.symm x') (convexSection_subset hx')
    have hdiff : T.symm x' - T.symm z' = (T.symm.linear : E →ₗ[ℝ] E) (x' - z') := by
      simpa using ((T.symm : E →ᵃ[ℝ] E).linear_apply_vsub x' z').symm
    have hlin : m' x' - m' z' = H⁻¹ * ((m (T.symm x') - m z) - (ℓ (T.symm x') - ℓ z)) := by
      rw [← map_sub]
      simp only [m', LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      rw [← hdiff, map_sub, map_sub]
      simp only [z', AffineEquiv.symm_apply_apply]
    rw [hlin]
    simp only [v', z', AffineEquiv.symm_apply_apply, v, v₀, c₀, LinearMap.neg_apply]
    have h1 : v₀ z + ((m (T.symm x') - m z) - (ℓ (T.symm x') - ℓ z)) ≤
        v₀ (T.symm x') := by
      simp only [v₀, LinearMap.neg_apply]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hH_pos).le
    simp only [v₀, LinearMap.neg_apply] at h2
    linarith
  have hcl' : closure (convexSection G' v' z' m' (H₀ / 2)) ⊆ G' :=
    (hstrict G' v' hG'o hT1 hv'_conv hv'_cont hv'_fr hMAv'_lo hMAv'_hi z' hz'G' hv'z' m' hm').2
  -- Identify `convexSection G' v' z' m' (H₀ / 2)` as preimage of `convexSection S u z m`.
  have hsec_eq : convexSection G' v' z' m' (H₀ / 2) =
      T.symm ⁻¹' convexSection S u z m (H₀ / 2 * H) := by
    ext x'
    simp only [mem_convexSection_iff, mem_preimage, G']
    have hdiff : T.symm x' - z = (T.symm.linear : E →ₗ[ℝ] E) (x' - z') := by
      have h := (T.symm : E →ᵃ[ℝ] E).linear_apply_vsub x' z'
      simpa [z'] using h.symm
    have hm'sub : m' (x' - z') = H⁻¹ * (m (T.symm x' - z) - ℓ (T.symm x' - z)) := by
      simp only [m', LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      rw [← hdiff]
    have hv'sub : v' x' - v' z' = H⁻¹ * (u (T.symm x') - u z - ℓ (T.symm x' - z)) := by
      simp only [v', z', AffineEquiv.symm_apply_apply, v, v₀, c₀, LinearMap.neg_apply, map_sub]
      ring
    constructor <;> rintro ⟨hx', hlt⟩ <;> refine ⟨hx', ?_⟩
    · have h1 : H⁻¹ * (u (T.symm x') - u z - m (T.symm x' - z)) < H⁻¹ * (H₀ / 2 * H) := by
        rw [show H⁻¹ * (H₀ / 2 * H) = H₀ / 2 by field_simp]
        linarith
      have h2 := lt_of_mul_lt_mul_left h1 (inv_pos.2 hH_pos).le
      linarith
    · have h1 : H⁻¹ * (u (T.symm x') - u z - m (T.symm x' - z)) < H₀ / 2 := by
        rw [show H₀ / 2 = H⁻¹ * (H₀ / 2 * H) by field_simp]
        exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hH_pos)
      linarith
  -- Transfer closure containment back to `S` and upgrade from `S` to `Ω`.
  set Hhomeo := (AffineEquiv.toContinuousAffineEquiv T.symm).toHomeomorph
  have hcl_S : closure (convexSection S u z m (H₀ / 2 * H)) ⊆ S := by
    intro x hx
    have hcl_pre : closure (T.symm ⁻¹' convexSection S u z m (H₀ / 2 * H)) =
        T.symm ⁻¹' closure (convexSection S u z m (H₀ / 2 * H)) :=
      (Hhomeo.preimage_closure _).symm
    have hx' : T x ∈ closure (convexSection G' v' z' m' (H₀ / 2)) := by
      rw [hsec_eq, hcl_pre]
      simpa using hx
    have := hcl' hx'
    simpa [G'] using this
  -- Every point of `convexSection Ω u z m (H₀ / 2 * H)` lies in `S` by convexity!
  have hsub_S : convexSection Ω u z m (H₀ / 2 * H) ⊆ S := by
    intro x hx
    by_contra hxS
    -- Segment from `z` to `x` stays in `convexSection Ω`, hence hits `frontier S`.
    have hzx_ne : x - z ≠ 0 := sub_ne_zero.2 fun h ↦ hxS (h ▸ hzS)
    obtain ⟨t, ht_pos, ht_fr, ht_in⟩ := exists_ray_hit_frontier_general hSo hSb hzS hzx_ne
    have ht_le1 : t ≤ 1 := by
      by_contra ht_gt1
      push Not at ht_gt1
      have h1 := ht_in 1 ⟨zero_le_one, ht_gt1⟩
      rw [one_smul, add_sub_cancel] at h1
      exact hxS h1
    have hpt_cl : z + t • (x - z) ∈ closure (convexSection S u z m (H₀ / 2 * H)) := by
      have hconv_sec := convex_convexSection (Ω := Ω) (x := z) (ℓ := m) (h := H₀ / 2 * H) hu
      have hcont : Continuous (fun s : ℝ ↦ z + s • (x - z)) := by fun_prop
      have htend : Tendsto (fun k : ℕ ↦ z + (t * (1 - 1 / ((k : ℝ) + 2))) • (x - z)) atTop
          (𝓝 (z + t • (x - z))) := by
        have h1 : Tendsto (fun k : ℕ ↦ t * (1 - 1 / ((k : ℝ) + 2))) atTop
            (𝓝 (t * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        rw [sub_zero, mul_one] at h1
        exact (hcont.tendsto t).comp h1
      refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      set s : ℝ := t * (1 - 1 / ((k : ℝ) + 2))
      have hs0 : 0 ≤ s := mul_nonneg ht_pos.le
        (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity)))
      have hst : s < t := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        nlinarith
      have hs1 : s ≤ 1 := hst.le.trans ht_le1
      have hSmem : z + s • (x - z) ∈ S := ht_in s ⟨hs0, hst⟩
      have hΩmem : z + s • (x - z) ∈ convexSection Ω u z m (H₀ / 2 * H) := by
        have hid : z + s • (x - z) = (1 - s) • z + s • x := by module
        rw [hid]
        exact hconv_sec
          (mem_convexSection_iff.2 ⟨convexSection_subset hzS, by
            simp only [sub_self, map_zero, add_zero, lt_add_iff_pos_right]
            positivity⟩)
          hx (by linarith) hs0 (by ring)
      exact mem_convexSection_iff.2 ⟨hSmem, (mem_convexSection_iff.1 hΩmem).2⟩
    have hpt_S : z + t • (x - z) ∈ S := hcl_S hpt_cl
    exact ht_fr.2 (by rwa [hSo.interior_eq])
  have heq_sec : convexSection Ω u z m (H₀ / 2 * H) = convexSection S u z m (H₀ / 2 * H) := by
    ext x
    simp only [mem_convexSection_iff]
    exact ⟨fun hx ↦ ⟨hsub_S (mem_convexSection_iff.2 hx), hx.2⟩,
      fun hx ↦ ⟨convexSection_subset hx.1, hx.2⟩⟩
  rw [heq_sec]
  exact hcl_S

/-- **Section diameter power decay on normalized domains.**
For a differentiable convex solution `v` on an open `G ⊆ ball 0 1` vanishing on `frontier G`
with `lam μ ≤ MA_v ≤ Lam μ` (`0 < lam ≤ Lam`), there exist `h_max > 0`, `C_diam > 0`, and
`α_diam ∈ (0, 1]` depending only on `(E, μ, lam, Lam)` such that for every `z ∈ G` with
`v z ≤ -1 / 2`, every `h ∈ (0, h_max]`, and every
`x ∈ convexSection G v z (fderiv ℝ v z).toLinearMap h`,
we have `‖x - z‖ ≤ C_diam * h ^ α_diam`. -/
theorem exists_section_diam_rpow_le_of_normalized (lam Lam : ℝ≥0)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (h_max C_diam α_diam : ℝ), 0 < h_max ∧ 0 < C_diam ∧ 0 < α_diam ∧ α_diam ≤ 1 ∧
      ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
        IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContinuousOn v (closure G) →
        DifferentiableOn ℝ v G → (∀ x ∈ frontier G, v x = 0) →
        (lam : ℝ≥0∞) • μ.restrict G ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict G →
        ∀ z ∈ G, v z ≤ -1 / 2 → ∀ h : ℝ, 0 < h → h ≤ h_max →
          ∀ x ∈ convexSection G v z (fderiv ℝ v z).toLinearMap h,
            ‖x - z‖ ≤ C_diam * h ^ α_diam := by
  classical
  obtain ⟨H₀, hH₀_pos, _, hstrict⟩ :=
    exists_strictConvexity_height_of_normalized μ lam Lam hlam hlamLam
  obtain ⟨C_eng, heng⟩ := exists_convexSection_subset_convexSection μ (E := E)
  set θ : ℝ := 1 + (C_eng : ℝ) * (Lam : ℝ) / (lam : ℝ)
  have hθ_ge1 : 1 ≤ θ := le_add_of_nonneg_right (by positivity)
  have h1θ_pos : 0 < 1 + θ := by linarith
  set α_diam : ℝ := (1 + θ)⁻¹
  have hα_pos : 0 < α_diam := inv_pos.2 h1θ_pos
  have hα_le1 : α_diam ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set h_max : ℝ := H₀ / 8
  set C_diam : ℝ := 2 * (5 / H₀) ^ α_diam
  refine ⟨h_max, C_diam, α_diam, by positivity, by positivity, hα_pos, hα_le1,
    fun G _ v hGo hG1 hv hvc hvd hfr hMAlo hMAhi z hz hvz h hh hhmax x hx ↦ ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hcl_ball : closure G ⊆ closedBall 0 1 :=
    (closure_mono hG1).trans closure_ball_subset_closedBall
  by_cases hxz : x = z
  · rw [hxz, sub_self, norm_zero]
    positivity
  have hsupp : ∀ y ∈ G, ∀ w ∈ G,
      v y + ((fderiv ℝ v y).toLinearMap w - (fderiv ℝ v y).toLinearMap y) ≤ v w := by
    intro y hy w hw
    have h1 := fderiv_sub_le_of_convexOn hGo hv hy
      ((hvd y hy).differentiableAt (hGo.mem_nhds hy)) hw
    simpa only [ContinuousLinearMap.coe_coe, map_sub] using h1
  obtain ⟨hfr_lo, hcl_sub⟩ := hstrict G v hGo hG1 hv hvc hfr hMAlo hMAhi z hz hvz
    (fderiv ℝ v z).toLinearMap (hsupp z hz)
  -- Extend the ray from `z` through `x` to hit `frontier G` at `w = z + t_max • (x - z)`.
  obtain ⟨tmax, htmax_pos, hfr_w, hray_G⟩ :=
    exists_ray_hit_frontier_general hGo hGb hz (sub_ne_zero.2 hxz)
  have hxG : x ∈ G := (mem_convexSection_iff.1 hx).1
  have htmax_gt1 : 1 < tmax := by
    by_contra hle
    push Not at hle
    have hwG : z + tmax • (x - z) ∈ G := by
      have hid : z + tmax • (x - z) = (1 - tmax) • z + tmax • x := by module
      rw [hid]
      exact hv.1 hz hxG (by linarith) htmax_pos.le (by ring)
    exact hfr_w.2 (by rwa [hGo.interior_eq])
  set w : E := z + tmax • (x - z)
  set d : E := w - z
  have hd_eq : d = tmax • (x - z) := by simp [d, w]
  have hd_norm : ‖d‖ ≤ 2 := by
    have hw_norm : ‖w‖ ≤ 1 := by simpa using hcl_ball hfr_w.1
    have hz_norm : ‖z‖ ≤ 1 := (by simpa using hG1 hz : ‖z‖ < 1).le
    exact (norm_sub_le w z).trans (by linarith)
  set s₀ : ℝ := tmax⁻¹
  have hs₀_pos : 0 < s₀ := inv_pos.2 htmax_pos
  have hs₀_lt1 : s₀ < 1 := inv_lt_one_of_one_lt₀ htmax_gt1
  have hx_eq : z + s₀ • d = x := by
    rw [hd_eq, smul_smul, inv_mul_cancel₀ htmax_pos.ne', one_smul, add_sub_cancel]
  have hxz_le : ‖x - z‖ ≤ 2 * s₀ := by
    rw [← hx_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀_pos.le]
    nlinarith
  -- Define `g s = v (z + s • d) - v z - fderiv ℝ v z (s • d)` on `[0, 1]`.
  set g : ℝ → ℝ := fun s ↦ v (z + s • d) - v z - fderiv ℝ v z (s • d)
  have hray_mem : ∀ s ∈ Ico (0 : ℝ) 1, z + s • d ∈ G := fun s hs ↦ by
    rw [hd_eq, smul_smul]
    exact hray_G (s * tmax) ⟨mul_nonneg hs.1 htmax_pos.le, by nlinarith [hs.2]⟩
  have hray_cl : ∀ s ∈ Icc (0 : ℝ) 1, z + s • d ∈ closure G := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · simpa [d] using hfr_w.1
    · exact subset_closure (hray_mem s ⟨hs.1, hlt⟩)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hline : Continuous (fun s : ℝ ↦ z + s • d) := by fun_prop
    have hv_comp : ContinuousOn (fun s : ℝ ↦ v (z + s • d)) (Icc 0 1) :=
      hvc.comp hline.continuousOn hray_cl
    have hlin : Continuous (fun s : ℝ ↦ fderiv ℝ v z (s • d)) := by fun_prop
    exact (hv_comp.sub continuousOn_const).sub hlin.continuousOn
  have hg_s₀ : g s₀ < h := by
    have hxlt := (mem_convexSection_iff.1 hx).2
    simp only [g, hx_eq, ContinuousLinearMap.coe_coe] at hxlt ⊢
    rw [show s₀ • d = x - z by rw [← hx_eq, add_sub_cancel_left]]
    linarith
  have hg_1 : H₀ ≤ g 1 := by
    have h1 := hfr_lo w hfr_w
    simpa only [g, one_smul, d, add_sub_cancel, ContinuousLinearMap.coe_coe] using h1
  have hh_lt_H5 : h ≤ H₀ / 8 := by simpa only [h_max] using hhmax
  -- By IVT on `[s₀, 1]`, find `s_* ∈ [s₀, 1]` with `g s_* = H₀ / 5`.
  have hIVT : H₀ / 5 ∈ g '' Icc s₀ 1 := by
    refine intermediate_value_Icc hs₀_lt1.le
      (hg_cont.mono (Icc_subset_Icc hs₀_pos.le le_rfl)) ?_
    exact ⟨by linarith, by linarith⟩
  obtain ⟨sstar, ⟨hs₀_le_star, hstar_le1⟩, hgsstar⟩ := hIVT
  have hstar_lt1 : sstar < 1 := by
    rcases hstar_le1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hstar_gt_s₀ : s₀ < sstar := by
    rcases hs₀_le_star.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  -- `g` is convex on `[0, 1)` with `g 0 = 0` and `g ≥ 0`, hence nondecreasing on `[0, s_*]`.
  have hg_nn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ g s := fun s hs ↦ by
    have h1 := hsupp z hz (z + s • d) (hray_mem s hs)
    simp only [ContinuousLinearMap.coe_coe, ← map_sub, add_sub_cancel_left] at h1
    dsimp only [g]
    linarith
  have hg_le_star : ∀ s ∈ Icc s₀ sstar, g s ≤ H₀ / 5 := fun s hs ↦ by
    have ht : s / sstar ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hs₀_pos.le.trans hs.1) (hs₀_pos.trans hstar_gt_s₀).le,
        (div_le_one (hs₀_pos.trans hstar_gt_s₀)).2 hs.2⟩
    have hstar_pos : 0 < sstar := hs₀_pos.trans hstar_gt_s₀
    have hconv := hv.2 hz (hray_mem sstar ⟨hstar_pos.le, hstar_lt1⟩)
      (show 0 ≤ 1 - s / sstar by linarith [ht.2]) ht.1 (by ring)
    have hid : (1 - s / sstar) • z + (s / sstar) • (z + sstar • d) = z + s • d := by
      have hne : sstar ≠ 0 := hstar_pos.ne'
      calc (1 - s / sstar) • z + (s / sstar) • (z + sstar • d)
          = ((1 - s / sstar) + s / sstar) • z + ((s / sstar) * sstar) • d := by module
        _ = z + s • d := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ s hne]
    rw [hid] at hconv
    simp only [smul_eq_mul] at hconv
    have hgs : g s ≤ (s / sstar) * g sstar := by
      simp only [g, map_smul, smul_eq_mul]
      have hne : sstar ≠ 0 := hstar_pos.ne'
      have hmul : (s / sstar) * (sstar * fderiv ℝ v z d) = s * fderiv ℝ v z d := by
        field_simp
      nlinarith
    rw [hgsstar] at hgs
    nlinarith [ht.2]
  -- Differential inequality on `(s₀, s_*)`: `s * g' s ≤ (1 + θ) * g s`.
  set g' : ℝ → ℝ := fun s ↦ fderiv ℝ v (z + s • d) d - fderiv ℝ v z d
  have hg_deriv : ∀ s ∈ Ioo s₀ sstar, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hs_mem : z + s • d ∈ G :=
      hray_mem s ⟨hs₀_pos.le.trans hs.1.le, hs.2.trans hstar_lt1⟩
    have hpt : HasDerivAt (fun t : ℝ ↦ z + t • d) d s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const d).const_add z
    have hv_d :=
      ((hvd _ hs_mem).differentiableAt (hGo.mem_nhds hs_mem)).hasFDerivAt.comp_hasDerivAt s
        hpt
    have hlin_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ v z (t • d)) (fderiv ℝ v z d) s := by
      have heq :
          (fun t : ℝ ↦ fderiv ℝ v z (t • d)) = fun t : ℝ ↦ t * fderiv ℝ v z d := by
        ext t; simp [map_smul, smul_eq_mul]
      rw [heq]
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (fderiv ℝ v z d)
    exact ((hv_d.sub_const (v z)).sub hlin_d)
  have hg_ineq : ∀ s ∈ Ioo s₀ sstar, s * g' s ≤ (1 + θ) * g s := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀_pos.trans hs.1
    have hs_mem : z + s • d ∈ G := hray_mem s ⟨hs_pos.le, hs.2.trans hstar_lt1⟩
    have hD_nn : 0 ≤ v (z + s • d) - v z - (fderiv ℝ v z).toLinearMap (z + s • d - z) := by
      simpa only [add_sub_cancel_left, ContinuousLinearMap.coe_coe] using
        hg_nn s ⟨hs_pos.le, hs.2.trans hstar_lt1⟩
    have hD_lt :
        2 * (v (z + s • d) - v z -
          (fderiv ℝ v z).toLinearMap (z + s • d - z)) < H₀ / 2 := by
      have hle := hg_le_star s ⟨hs.1.le, hs.2.le⟩
      simp only [g] at hle
      simp only [add_sub_cancel_left, ContinuousLinearMap.coe_coe]
      linarith
    have hrev := reverse_gap_le_of_engulfing (Ω := G) (u := v) (x := z) (y := z + s • d)
      (ℓ := (fderiv ℝ v z).toLinearMap) (m := (fderiv ℝ v (z + s • d)).toLinearMap)
      (θ := θ) (H := H₀ / 2) hz hθ_ge1 hD_nn hD_lt (fun k hk hkH ↦ by
        have hloc := isBounded_convexSection_and_closure_subset_of_le hkH
          ⟨hGb.subset convexSection_subset, hcl_sub⟩
        have hmem_k : z + s • d ∈ convexSection G v z (fderiv ℝ v z).toLinearMap k :=
          mem_convexSection_iff.2 ⟨hs_mem, by linarith⟩
        simpa only [θ] using heng G v z (fderiv ℝ v z).toLinearMap k lam Lam hGo hv
          (hsupp z hz) hloc.1 hloc.2 hlam hMAlo hMAhi (z + s • d) hmem_k
          (fderiv ℝ v (z + s • d)).toLinearMap (hsupp _ hs_mem))
    have hid : s * g' s - g s =
        v z - v (z + s • d) - (fderiv ℝ v (z + s • d)).toLinearMap (z - (z + s • d)) := by
      simp only [g, g', ContinuousLinearMap.coe_coe, show z - (z + s • d) = -(s • d) by abel,
        map_neg, map_smul, smul_eq_mul]
      ring
    have hgs_eq : v (z + s • d) - v z - (fderiv ℝ v z).toLinearMap (z + s • d - z) = g s := by
      simp only [g, add_sub_cancel_left, ContinuousLinearMap.coe_coe]
    rw [hgs_eq] at hrev
    linarith
  -- Apply `monotoneOn_div_rpow_of_mul_le_mul_deriv` to `-g` on `[s₀, s_*]`.
  have hmono : MonotoneOn (fun s : ℝ ↦ (-g s) / s ^ (1 + θ)) (Icc s₀ sstar) := by
    refine monotoneOn_div_rpow_of_mul_le_mul_deriv (f' := fun s ↦ -g' s) (convex_Icc s₀ sstar)
      (fun s hs ↦ hs₀_pos.trans_le hs.1)
      (hg_cont.mono (Icc_subset_Icc hs₀_pos.le hstar_le1)).neg
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s hs).neg)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        linarith [hg_ineq s hs])
  have hquot : (-g s₀) / s₀ ^ (1 + θ) ≤ (-g sstar) / sstar ^ (1 + θ) :=
    hmono ⟨le_rfl, hs₀_le_star⟩ ⟨hs₀_le_star, le_rfl⟩ hs₀_le_star
  have hquot' : g sstar / sstar ^ (1 + θ) ≤ g s₀ / s₀ ^ (1 + θ) := by
    simp only [neg_div] at hquot
    linarith
  have hsstar_pow_le1 : sstar ^ (1 + θ) ≤ 1 :=
    Real.rpow_le_one (hs₀_pos.trans hstar_gt_s₀).le hstar_le1 h1θ_pos.le
  have hH5_le : H₀ / 5 ≤ g s₀ / s₀ ^ (1 + θ) := by
    calc H₀ / 5 = (H₀ / 5) / 1 := (div_one _).symm
      _ ≤ (H₀ / 5) / sstar ^ (1 + θ) :=
          div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (hs₀_pos.trans hstar_gt_s₀) _) hsstar_pow_le1
      _ = g sstar / sstar ^ (1 + θ) := by rw [hgsstar]
      _ ≤ g s₀ / s₀ ^ (1 + θ) := hquot'
  have hs₀_pow_le : s₀ ^ (1 + θ) ≤ (5 / H₀) * h := by
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hs₀_pos _)).1 hH5_le
    calc s₀ ^ (1 + θ) = (5 / H₀) * ((H₀ / 5) * s₀ ^ (1 + θ)) := by field_simp
      _ ≤ (5 / H₀) * g s₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (5 / H₀) * h := mul_le_mul_of_nonneg_left hg_s₀.le (by positivity)
  have hs₀_le : s₀ ≤ (5 / H₀) ^ α_diam * h ^ α_diam := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs₀_pos.le _) hs₀_pow_le hα_pos.le
    rw [← Real.rpow_mul hs₀_pos.le, mul_inv_cancel₀ h1θ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hh.le] at hpow
    exact hpow
  calc ‖x - z‖ ≤ 2 * s₀ := hxz_le
    _ ≤ 2 * ((5 / H₀) ^ α_diam * h ^ α_diam) := by linarith
    _ = C_diam * h ^ α_diam := by simp only [C_diam]; ring

end TauCeti.PDE.MongeAmpere
