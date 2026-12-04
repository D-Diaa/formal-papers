module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowAdaptedMetric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Local Chart Atlas and Quantitative Banach Inverse

This module encapsulates all local manifold-chart geometry needed for hyperbolic flow shadowing
and Bowen cross-sections over a compact uniformly hyperbolic invariant set `Λ ⊆ M`:

1. **Finite precompact chart atlas (`Dynamics.FlowAtlas`)**: finite covering of `Λ` by extended
   charts with Lebesgue radius `δAt`, Euclidean padding radius `rCh`, uniform Riemannian/chart
   norm equivalence `(cNorm, CNorm)`, and uniform bi-Lipschitz distance equivalence
   `(cDist, CNorm)`.
2. **Chart-level splitting projections**: pushforward of `Es`, `Eu`, `H = Es ⊔ Eu`, `α`, and `X`
   into `E`, with uniform operator-norm bounds and uniform continuity on `Λ ∩ midSet a`.
3. **Quantitative Banach inverse (`Dynamics.banachInv`)**: for any `C¹` map `F : E → E` with
   `‖fderiv F - id‖ ≤ η < 1` on `closedBall 0 r`, constructs the unique inverse on
   `closedBall (F 0) ((1 - η) * r)` with `(1 - η)⁻¹`-Lipschitz and `(η / (1 - η))`-closeness bounds.
4. **Local flow boxes (`Dynamics.flowBox`, `Dynamics.flowBoxChart`, `Dynamics.flowBoxInv`)**:
   exact global flow-straightening `flowBox (w + t • chartX) = φ t (flowBox w)`, uniform `C¹`
   closeness of `flowBoxChart` to `id_E`, local transverse disks `Dynamics.transDisk`, uniform
   local flow injectivity, and uniform `C¹` derivative approximation of chart-level flow maps.
-/

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Generic Analytic Helpers -/

section AnalyticHelpers

/-- Uniform continuity of `fderiv ℝ f` around a compact subset `K` of an open set `Ω` on which
`f` is `C¹`. -/
public lemma exists_uniform_fderiv_close_on_compact
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {Ω K : Set F}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : ContDiffOn ℝ 1 f Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K,
      Metric.closedBall p ρ ⊆ Ω ∧
      ∀ q ∈ Metric.closedBall p ρ, ‖fderiv ℝ f q - fderiv ℝ f p‖ ≤ ε := by
  have hD : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hloc : ∀ p ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall p (2 * r) ⊆ Ω ∧
      ∀ q ∈ Metric.closedBall p (2 * r), ‖fderiv ℝ f q - fderiv ℝ f p‖ ≤ ε / 2 := by
    intro p hp
    have hpΩ : p ∈ Ω := hKΩ hp
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ p hpΩ
    have hcont : ContinuousAt (fderiv ℝ f) p := hD.continuousAt (hΩ.mem_nhds hpΩ)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    let r : ℝ := min (r₁ / 3) (r₂ / 3)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨r, hr, fun q hq ↦ hball₁ ?_, fun q hq ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hq
      rw [Metric.mem_ball]
      have : r ≤ r₁ / 3 := min_le_left _ _
      linarith
    · rw [Metric.mem_closedBall] at hq
      have hr2 : r ≤ r₂ / 3 := min_le_right _ _
      have hdist : dist q p < r₂ := by linarith
      exact (by simpa [dist_eq_norm] using (hball₂ hdist).le)
  choose rad hrad_pos hrad_sub hrad_est using fun p : K ↦ hloc p.1 p.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (rad p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩)
  by_cases hte : t.Nonempty
  · let ρ : ℝ := t.inf' hte rad
    have hρ : 0 < ρ := (Finset.lt_inf'_iff hte).mpr fun p _ ↦ hrad_pos p
    refine ⟨ρ, hρ, fun p hp ↦ ?_⟩
    obtain ⟨p₀, hp₀t, hp_ball⟩ := mem_iUnion₂.mp (ht hp)
    have hρ_le : ρ ≤ rad p₀ := Finset.inf'_le rad hp₀t
    have hp_in : p ∈ Metric.closedBall p₀.1 (2 * rad p₀) := by
      rw [Metric.mem_ball] at hp_ball
      rw [Metric.mem_closedBall]
      linarith [hrad_pos p₀]
    refine ⟨fun q hq ↦ hrad_sub p₀ ?_, fun q hq ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hq ⊢
      rw [Metric.mem_ball] at hp_ball
      calc dist q p₀.1 ≤ dist q p + dist p p₀.1 := dist_triangle q p p₀.1
        _ ≤ ρ + rad p₀ := by linarith
        _ ≤ 2 * rad p₀ := by linarith
    · have hq_in : q ∈ Metric.closedBall p₀.1 (2 * rad p₀) := by
        rw [Metric.mem_closedBall] at hq ⊢
        rw [Metric.mem_ball] at hp_ball
        calc dist q p₀.1 ≤ dist q p + dist p p₀.1 := dist_triangle q p p₀.1
          _ ≤ ρ + rad p₀ := by linarith
          _ ≤ 2 * rad p₀ := by linarith
      calc ‖fderiv ℝ f q - fderiv ℝ f p‖
          = ‖(fderiv ℝ f q - fderiv ℝ f p₀.1) - (fderiv ℝ f p - fderiv ℝ f p₀.1)‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ f q - fderiv ℝ f p₀.1‖ + ‖fderiv ℝ f p - fderiv ℝ f p₀.1‖ := norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hrad_est p₀ q hq_in) (hrad_est p₀ p hp_in)
        _ = ε := add_halves ε
  · refine ⟨1, zero_lt_one, fun p hp ↦ ?_⟩
    obtain ⟨p₀, hp₀t, _⟩ := mem_iUnion₂.mp (ht hp)
    exact (hte ⟨p₀, hp₀t⟩).elim

/-- In a finite-dimensional real normed space `E`, joint continuity of `(x, w) ↦ L x w` on
`K ×ˢ closedBall 0 1` implies operator-norm continuity of `x ↦ L x` on `K`. -/
public lemma continuousOn_clm_of_joint_continuousOn
    {X E G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set X} {L : X → (E →L[ℝ] G)}
    (hL : ContinuousOn (fun p : X × E ↦ L p.1 p.2) (K ×ˢ Set.univ)) :
    ContinuousOn L K := by
  intro x₀ hx₀
  change Filter.Tendsto L (𝓝[K] x₀) (𝓝 (L x₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : Set E := Metric.closedBall 0 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  let U : Set (X × E) := {p | ‖L p.1 p.2 - L x₀ p.2‖ < ε / 2}
  have hF : ContinuousOn (fun p : X × E ↦ ‖L p.1 p.2 - L x₀ p.2‖) (K ×ˢ Set.univ) :=
    (hL.sub ((L x₀).continuous.comp_continuousOn continuousOn_snd)).norm
  have hopen_sub : ∀ w ∈ B, ∃ V ∈ 𝓝[K] x₀, ∃ W ∈ 𝓝 w,
      ∀ x ∈ V, ∀ u ∈ W, ‖L x u - L x₀ u‖ < ε / 2 := by
    intro w _
    have hcont : ContinuousWithinAt (fun p : X × E ↦ ‖L p.1 p.2 - L x₀ p.2‖)
        (K ×ˢ Set.univ) (x₀, w) := hF (x₀, w) ⟨hx₀, Set.mem_univ w⟩
    have hlt : ‖L x₀ w - L x₀ w‖ < ε / 2 := by simp [half_pos hε]
    have hmem : {p : X × E | ‖L p.1 p.2 - L x₀ p.2‖ < ε / 2} ∈ 𝓝[K ×ˢ Set.univ] (x₀, w) :=
      hcont (Iio_mem_nhds hlt)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hmem
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hmem
    exact ⟨V, hV, W, hW, fun x hx u hu ↦ hVW (Set.mk_mem_prod hx hu)⟩
  choose V hV W hW hVW using fun w : B ↦ hopen_sub w.1 w.2
  have hcover : B ⊆ ⋃ w : B, interior (W w) := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, mem_interior_iff_mem_nhds.mpr (hW ⟨w, hw⟩)⟩
  obtain ⟨s, hs⟩ := hBc.elim_finite_subcover (fun w : B ↦ interior (W w))
    (fun _ ↦ isOpen_interior) hcover
  let V₀ : Set X := ⋂ w ∈ s, V w
  have hV₀ : V₀ ∈ 𝓝[K] x₀ := (Filter.biInter_finset_mem s).mpr fun w _ ↦ hV w
  refine Filter.mem_of_superset hV₀ fun x hx ↦ ?_
  change dist (L x) (L x₀) < ε
  rw [dist_eq_norm]
  have hle : ‖L x - L x₀‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : E := (‖u‖)⁻¹ • u
      have hvB : v ∈ B := by
        simp only [B, Metric.mem_closedBall, dist_zero_right, v, norm_smul, norm_inv, norm_norm]
        rw [inv_mul_cancel₀ hun.ne']
      obtain ⟨w, hws, hvw⟩ := mem_iUnion₂.mp (hs hvB)
      have hxV : x ∈ V w := (mem_iInter₂.mp hx) w hws
      have hvw' : v ∈ W w := interior_subset hvw
      have hest : ‖L x v - L x₀ v‖ < ε / 2 := hVW w x hxV v hvw'
      have hscale : ‖(L x - L x₀) u‖ = ‖u‖ * ‖L x v - L x₀ v‖ := by
        have huv : u = ‖u‖ • v := by
          dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
        conv_lhs => rw [huv]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hun.le]
        rfl
      rw [hscale]
      nlinarith [hun]
  linarith

end AnalyticHelpers

/-! ### 2. Quantitative Banach Inverse Function Theorem -/

section BanachInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Existence and uniqueness of the local inverse of `F : E → E` on `closedBall 0 r` whenever
`‖fderiv ℝ F w - id‖ ≤ η < 1` on `closedBall 0 r`. -/
public theorem existsUnique_banach_inverse {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {y : E} (hy : y ∈ Metric.closedBall z₀ ((1 - η) * r)) :
    ∃! w : E, w ∈ Metric.closedBall (0 : E) r ∧ F w = y := by
  let s : Set E := Metric.closedBall (0 : E) r
  have hs_conv : Convex ℝ s := convex_closedBall (0 : E) r
  have hs_comp : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hdev : ∀ w₁ ∈ s, ∀ w₂ ∈ s, ‖(F w₁ - F w₂) - (w₁ - w₂)‖ ≤ η * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    simpa only [ContinuousLinearMap.id_apply] using
      hs_conv.norm_image_sub_le_of_norm_fderiv_le' hdiff hclose hw₂ hw₁
  let T : E → E := fun w ↦ (y - z₀) + (w - (F w - z₀))
  have hT_lip : ∀ w₁ ∈ s, ∀ w₂ ∈ s, dist (T w₁) (T w₂) ≤ η * dist w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm]
    have hdiffT : T w₁ - T w₂ = -((F w₁ - F w₂) - (w₁ - w₂)) := by dsimp only [T]; abel
    rw [hdiffT, norm_neg]
    exact hdev w₁ hw₁ w₂ hw₂
  have hT_zero : T 0 = y - z₀ := by simp [T, h0]
  have hT_maps : MapsTo T s s := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0s : (0 : E) ∈ s := Metric.mem_closedBall_self hr.le
    have h1 : ‖T w - T 0‖ ≤ η * ‖w‖ := by
      simpa [dist_eq_norm] using hT_lip w hw 0 h0s
    have h2 : ‖T 0‖ ≤ (1 - η) * r := by
      rw [hT_zero]; simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hw_le : ‖w‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hw
    calc ‖T w‖ = ‖T 0 + (T w - T 0)‖ := by abel_nf
      _ ≤ ‖T 0‖ + ‖T w - T 0‖ := norm_add_le _ _
      _ ≤ (1 - η) * r + η * ‖w‖ := add_le_add h2 h1
      _ ≤ (1 - η) * r + η * r := by nlinarith
      _ = r := by ring
  let K : ℝ≥0 := ⟨η, hη0⟩
  have hKlt : K < 1 := hη1
  have hcontr : ContractingWith K (hT_maps.restrict T s s) := by
    refine ⟨hKlt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    exact hT_lip a.1 a.2 b.1 b.2
  have h0s : (0 : E) ∈ s := Metric.mem_closedBall_self hr.le
  obtain ⟨w, hws, hwfix, _, _⟩ :=
    hcontr.exists_fixedPoint' hs_comp hT_maps h0s (edist_ne_top 0 (T 0))
  have hFw : F w = y := by
    have hfix : (y - z₀) + (w - (F w - z₀)) = w := hwfix
    have hsub : y - F w = 0 := by
      have : y - F w = ((y - z₀) + (w - (F w - z₀))) - w := by abel
      rw [this, hfix, sub_self]
    exact (sub_eq_zero.mp hsub).symm
  refine ⟨w, ⟨hws, hFw⟩, fun w' ⟨hw's, hFw'⟩ ↦ ?_⟩
  have hdev' := hdev w' hw's w hws
  rw [hFw', hFw, sub_self, zero_sub, norm_neg] at hdev'
  have h0norm : (1 - η) * ‖w' - w‖ ≤ 0 := by linarith
  have hnorm0 : ‖w' - w‖ ≤ 0 := nonpos_of_mul_nonpos_right h0norm (by linarith)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- Proof-independent quantitative Banach inverse on `closedBall 0 r`. -/
public noncomputable def banachInv (F : E → E) (r : ℝ) (y : E) : E :=
  @dite _ (∃ w ∈ Metric.closedBall (0 : E) r, F w = y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

omit [NormedSpace ℝ E] [CompleteSpace E] in
public lemma banachInv_spec {F : E → E} {r : ℝ} {y : E}
    (hex : ∃ w ∈ Metric.closedBall (0 : E) r, F w = y) :
    banachInv F r y ∈ Metric.closedBall (0 : E) r ∧ F (banachInv F r y) = y := by
  simp only [banachInv, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

public lemma banachInv_mem {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {y : E} (hy : y ∈ Metric.closedBall z₀ ((1 - η) * r)) :
    banachInv F r y ∈ Metric.closedBall (0 : E) r :=
  (banachInv_spec (existsUnique_banach_inverse h0 hr hη0 hη1 hdiff hclose hy).exists).1

public lemma apply_banachInv {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {y : E} (hy : y ∈ Metric.closedBall z₀ ((1 - η) * r)) :
    F (banachInv F r y) = y :=
  (banachInv_spec (existsUnique_banach_inverse h0 hr hη0 hη1 hdiff hclose hy).exists).2

public lemma banachInv_apply {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {w : E} (hw : w ∈ Metric.closedBall (0 : E) r)
    (hFw : F w ∈ Metric.closedBall z₀ ((1 - η) * r)) :
    banachInv F r (F w) = w := by
  have hu := existsUnique_banach_inverse h0 hr hη0 hη1 hdiff hclose hFw
  exact hu.unique (banachInv_spec hu.exists) ⟨hw, rfl⟩

public lemma banachInv_center {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η) :
    banachInv F r z₀ = 0 := by
  rw [← h0]
  refine banachInv_apply h0 hr hη0 hη1 hdiff hclose (Metric.mem_closedBall_self hr.le) ?_
  rw [h0]
  exact Metric.mem_closedBall_self (mul_nonneg (by linarith) hr.le)

omit [CompleteSpace E] in
/-- Bi-Lipschitz bounds for `F` on `closedBall 0 r`. -/
public lemma banach_forward_bounds {F : E → E} {r η : ℝ}
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ Metric.closedBall (0 : E) r)
    (hw₂ : w₂ ∈ Metric.closedBall (0 : E) r) :
    ‖(F w₁ - F w₂) - (w₁ - w₂)‖ ≤ η * ‖w₁ - w₂‖ ∧
    (1 - η) * ‖w₁ - w₂‖ ≤ ‖F w₁ - F w₂‖ ∧
    ‖F w₁ - F w₂‖ ≤ (1 + η) * ‖w₁ - w₂‖ := by
  have hdev : ‖(F w₁ - F w₂) - (w₁ - w₂)‖ ≤ η * ‖w₁ - w₂‖ := by
    simpa only [ContinuousLinearMap.id_apply] using
      (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le' hdiff hclose hw₂ hw₁
  have h1 : ‖w₁ - w₂‖ - ‖F w₁ - F w₂‖ ≤ ‖(F w₁ - F w₂) - (w₁ - w₂)‖ := by
    simpa only [norm_sub_rev (F w₁ - F w₂) (w₁ - w₂)] using
      norm_sub_norm_le (w₁ - w₂) (F w₁ - F w₂)
  have h2 : ‖F w₁ - F w₂‖ - ‖w₁ - w₂‖ ≤ ‖(F w₁ - F w₂) - (w₁ - w₂)‖ :=
    norm_sub_norm_le (F w₁ - F w₂) (w₁ - w₂)
  exact ⟨hdev, by linarith, by linarith⟩

/-- Lipschitz and close-to-identity estimates for `banachInv F r`. -/
public lemma banachInv_bounds {F : E → E} {z₀ : E} {r η : ℝ}
    (h0 : F 0 = z₀) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hdiff : ∀ w ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F w)
    (hclose : ∀ w ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {y₁ y₂ : E}
    (hy₁ : y₁ ∈ Metric.closedBall z₀ ((1 - η) * r))
    (hy₂ : y₂ ∈ Metric.closedBall z₀ ((1 - η) * r)) :
    ‖banachInv F r y₁ - banachInv F r y₂‖ ≤ (1 - η)⁻¹ * ‖y₁ - y₂‖ ∧
    ‖(banachInv F r y₁ - banachInv F r y₂) - (y₁ - y₂)‖ ≤ (η / (1 - η)) * ‖y₁ - y₂‖ := by
  set w₁ := banachInv F r y₁
  set w₂ := banachInv F r y₂
  have hw₁ := banachInv_mem h0 hr hη0 hη1 hdiff hclose hy₁
  have hw₂ := banachInv_mem h0 hr hη0 hη1 hdiff hclose hy₂
  have hF₁ := apply_banachInv h0 hr hη0 hη1 hdiff hclose hy₁
  have hF₂ := apply_banachInv h0 hr hη0 hη1 hdiff hclose hy₂
  have hfwd := banach_forward_bounds hdiff hclose hw₁ hw₂
  rw [hF₁, hF₂] at hfwd
  have h1m : 0 < 1 - η := by linarith
  have hlip : ‖w₁ - w₂‖ ≤ (1 - η)⁻¹ * ‖y₁ - y₂‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' h1m]; exact hfwd.2.1
  refine ⟨hlip, ?_⟩
  rw [norm_sub_rev]
  calc ‖(y₁ - y₂) - (w₁ - w₂)‖ ≤ η * ‖w₁ - w₂‖ := hfwd.1
    _ ≤ η * ((1 - η)⁻¹ * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left hlip hη0
    _ = (η / (1 - η)) * ‖y₁ - y₂‖ := by ring

end BanachInverse

/-! ### 3. Finite Precompact Chart Atlas with Uniform Bi-Lipschitz Bounds -/

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Differential of `extChartAt 𝓘(ℝ, E) q` at `x`, typed with codomain `E`. -/
@[expose] public noncomputable def extChartDeriv (q x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) x

/-- Differential of `(extChartAt 𝓘(ℝ, E) q).symm` at `z`, typed with domain `E`. -/
@[expose] public noncomputable def extChartSymmDeriv (q : M) (z : E) :
    E →L[ℝ] TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm z) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm z

/-- A finite precompact chart atlas covering a compact set `Λ ⊆ M` with uniform Euclidean padding
radius, Lebesgue number, Riemannian/chart norm equivalence, and bi-Lipschitz distance bounds. -/
public structure FlowAtlas
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) where
  /-- Number of charts in the finite atlas. -/
  L : ℕ
  L_pos : 0 < L
  /-- Base points of the charts in `M`. -/
  q : Fin L → M
  /-- Chart Euclidean radii. -/
  R : Fin L → ℝ
  R_pos : ∀ a, 0 < R a
  target_sub : ∀ a, Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (4 * R a) ⊆
    (extChartAt 𝓘(ℝ, E) (q a)).target
  /-- Uniform minimum chart padding radius. -/
  rCh : ℝ
  rCh_pos : 0 < rCh
  rCh_le : ∀ a, rCh ≤ R a
  /-- Lebesgue number for the chart cover of `Λ`. -/
  δAt : ℝ
  δAt_pos : 0 < δAt
  lebesgue : ∀ x ∈ Λ, ∃ a : Fin L,
    Metric.ball x δAt ⊆ (extChartAt 𝓘(ℝ, E) (q a)).source ∩
      (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (R a)
  /-- Lower Riemannian-to-Euclidean tangent norm comparison constant. -/
  cNorm : ℝ
  /-- Upper Riemannian-to-Euclidean tangent norm comparison constant. -/
  CNorm : ℝ
  cNorm_pos : 0 < cNorm
  cNorm_le_CNorm : cNorm ≤ CNorm
  norm_bounds : ∀ (a : Fin L) (z : E),
    z ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a) →
    ∀ v : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) (q a)).symm z),
      cNorm * ‖extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v‖ ≤
        riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v ∧
      riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v ≤
        CNorm * ‖extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v‖
  /-- Lower bi-Lipschitz distance comparison constant in charts. -/
  cDist : ℝ
  cDist_pos : 0 < cDist
  cDist_le_CNorm : cDist ≤ CNorm
  dist_bounds : ∀ (a : Fin L) (z₁ z₂ : E),
    z₁ ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a) →
    z₂ ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a) →
      cDist * ‖z₁ - z₂‖ ≤
        dist ((extChartAt 𝓘(ℝ, E) (q a)).symm z₁) ((extChartAt 𝓘(ℝ, E) (q a)).symm z₂) ∧
      dist ((extChartAt 𝓘(ℝ, E) (q a)).symm z₁) ((extChartAt 𝓘(ℝ, E) (q a)).symm z₂) ≤
        CNorm * ‖z₁ - z₂‖

section FlowAtlasAPI

variable {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} (𝒜 : FlowAtlas gRiem Λ)

/-- Extended chart at index `a`. -/
@[expose] public noncomputable def FlowAtlas.chart (a : Fin 𝒜.L) : PartialEquiv M E :=
  extChartAt 𝓘(ℝ, E) (𝒜.q a)

/-- Chart center in `E` at index `a`. -/
@[expose] public noncomputable def FlowAtlas.center (a : Fin 𝒜.L) : E :=
  𝒜.chart a (𝒜.q a)

/-- Open inner chart domain `e_a⁻¹(ball(c_a, R_a))`. -/
@[expose] public noncomputable def FlowAtlas.innerSet (a : Fin 𝒜.L) : Set M :=
  (𝒜.chart a).source ∩ (𝒜.chart a) ⁻¹' Metric.ball (𝒜.center a) (𝒜.R a)

/-- Compact middle chart domain `e_a⁻¹(closedBall(c_a, 2 R_a))`. -/
@[expose] public noncomputable def FlowAtlas.midSet (a : Fin 𝒜.L) : Set M :=
  (𝒜.chart a).symm '' Metric.closedBall (𝒜.center a) (2 * 𝒜.R a)

/-- Compact outer chart domain `e_a⁻¹(closedBall(c_a, 3 R_a))`. -/
@[expose] public noncomputable def FlowAtlas.outerSet (a : Fin 𝒜.L) : Set M :=
  (𝒜.chart a).symm '' Metric.closedBall (𝒜.center a) (3 * 𝒜.R a)

@[simp] public lemma FlowAtlas.chart_eq (a : Fin 𝒜.L) :
    𝒜.chart a = extChartAt 𝓘(ℝ, E) (𝒜.q a) := rfl

@[simp] public lemma FlowAtlas.center_eq (a : Fin 𝒜.L) :
    𝒜.center a = extChartAt 𝓘(ℝ, E) (𝒜.q a) (𝒜.q a) := rfl

public lemma FlowAtlas.closedBall_three_sub_target (a : Fin 𝒜.L) :
    Metric.closedBall (𝒜.center a) (3 * 𝒜.R a) ⊆ (𝒜.chart a).target :=
  (Metric.closedBall_subset_closedBall (by linarith [𝒜.R_pos a])).trans (𝒜.target_sub a)

public lemma FlowAtlas.closedBall_two_sub_three (a : Fin 𝒜.L) :
    Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) ⊆ Metric.closedBall (𝒜.center a) (3 * 𝒜.R a) :=
  Metric.closedBall_subset_closedBall (by linarith [𝒜.R_pos a])

public lemma FlowAtlas.closedBall_two_sub_target (a : Fin 𝒜.L) :
    Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) ⊆ (𝒜.chart a).target :=
  (𝒜.closedBall_two_sub_three a).trans (𝒜.closedBall_three_sub_target a)

public lemma FlowAtlas.isOpen_innerSet (a : Fin 𝒜.L) : IsOpen (𝒜.innerSet a) := by
  exact isOpen_extChartAt_preimage' (𝒜.q a) Metric.isOpen_ball

public lemma FlowAtlas.innerSet_sub_midSet (a : Fin 𝒜.L) : 𝒜.innerSet a ⊆ 𝒜.midSet a := by
  intro x ⟨hxsrc, hxball⟩
  refine ⟨𝒜.chart a x, ?_, (𝒜.chart a).left_inv hxsrc⟩
  change 𝒜.chart a x ∈ Metric.ball (𝒜.center a) (𝒜.R a) at hxball
  rw [Metric.mem_ball] at hxball
  rw [Metric.mem_closedBall]
  linarith [𝒜.R_pos a]

public lemma FlowAtlas.midSet_sub_outerSet (a : Fin 𝒜.L) : 𝒜.midSet a ⊆ 𝒜.outerSet a :=
  Set.image_mono (𝒜.closedBall_two_sub_three a)

public lemma FlowAtlas.outerSet_sub_source (a : Fin 𝒜.L) :
    𝒜.outerSet a ⊆ (𝒜.chart a).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (𝒜.chart a).map_target (𝒜.closedBall_three_sub_target a hz)

public lemma FlowAtlas.midSet_sub_source (a : Fin 𝒜.L) : 𝒜.midSet a ⊆ (𝒜.chart a).source :=
  (𝒜.midSet_sub_outerSet a).trans (𝒜.outerSet_sub_source a)

public lemma FlowAtlas.chart_mem_closedBall_two {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.midSet a) :
    𝒜.chart a x ∈ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) := by
  rcases hx with ⟨z, hz, rfl⟩
  rwa [(𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a hz)]

public lemma FlowAtlas.chart_mem_closedBall_three {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.outerSet a) :
    𝒜.chart a x ∈ Metric.closedBall (𝒜.center a) (3 * 𝒜.R a) := by
  rcases hx with ⟨z, hz, rfl⟩
  rwa [(𝒜.chart a).right_inv (𝒜.closedBall_three_sub_target a hz)]

public lemma FlowAtlas.add_mem_mid_of_inner {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.innerSet a)
    {w : E} (hw : ‖w‖ ≤ 𝒜.rCh) :
    𝒜.chart a x + w ∈ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hx' : ‖𝒜.chart a x - 𝒜.center a‖ < 𝒜.R a := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx.2
  have hr : 𝒜.rCh ≤ 𝒜.R a := 𝒜.rCh_le a
  calc ‖(𝒜.chart a x + w) - 𝒜.center a‖
      = ‖(𝒜.chart a x - 𝒜.center a) + w‖ := by congr 1; abel
    _ ≤ ‖𝒜.chart a x - 𝒜.center a‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 2 * 𝒜.R a := by linarith

public lemma FlowAtlas.add_mem_outer_of_mid {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.midSet a)
    {w : E} (hw : ‖w‖ ≤ 𝒜.rCh) :
    𝒜.chart a x + w ∈ Metric.closedBall (𝒜.center a) (3 * 𝒜.R a) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hx' : ‖𝒜.chart a x - 𝒜.center a‖ ≤ 2 * 𝒜.R a := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using 𝒜.chart_mem_closedBall_two hx
  have hr : 𝒜.rCh ≤ 𝒜.R a := 𝒜.rCh_le a
  calc ‖(𝒜.chart a x + w) - 𝒜.center a‖
      = ‖(𝒜.chart a x - 𝒜.center a) + w‖ := by congr 1; abel
    _ ≤ ‖𝒜.chart a x - 𝒜.center a‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 3 * 𝒜.R a := by linarith

public lemma FlowAtlas.isCompact_midSet [FiniteDimensional ℝ E] (a : Fin 𝒜.L) :
    IsCompact (𝒜.midSet a) :=
  (isCompact_closedBall (𝒜.center a) (2 * 𝒜.R a)).image_of_continuousOn
    ((continuousOn_extChartAt_symm (𝒜.q a)).mono (𝒜.closedBall_two_sub_target a))

public lemma FlowAtlas.isCompact_outerSet [FiniteDimensional ℝ E] (a : Fin 𝒜.L) :
    IsCompact (𝒜.outerSet a) :=
  (isCompact_closedBall (𝒜.center a) (3 * 𝒜.R a)).image_of_continuousOn
    ((continuousOn_extChartAt_symm (𝒜.q a)).mono (𝒜.closedBall_three_sub_target a))

/-- Bi-Lipschitz chart-distance equivalence for points in `𝒜.midSet a`. -/
public lemma FlowAtlas.dist_bounds_pts {a : Fin 𝒜.L} {y z : M}
    (hy : y ∈ 𝒜.midSet a) (hz : z ∈ 𝒜.midSet a) :
    𝒜.cDist * ‖𝒜.chart a y - 𝒜.chart a z‖ ≤ dist y z ∧
    dist y z ≤ 𝒜.CNorm * ‖𝒜.chart a y - 𝒜.chart a z‖ := by
  have hy' := 𝒜.chart_mem_closedBall_two hy
  have hz' := 𝒜.chart_mem_closedBall_two hz
  have hb := 𝒜.dist_bounds a (𝒜.chart a y) (𝒜.chart a z) hy' hz'
  rw [← FlowAtlas.chart_eq, (𝒜.chart a).left_inv (𝒜.midSet_sub_source a hy),
    (𝒜.chart a).left_inv (𝒜.midSet_sub_source a hz)] at hb
  exact hb

/-- Chart differential `d(e_a)_x : T_x M →L[ℝ] E`. -/
@[expose] public noncomputable def dChart (a : Fin 𝒜.L) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a) x

/-- Inverse chart differential `d(e_a⁻¹)_{e_a(x)} : E →L[ℝ] T_x M`. -/
@[expose] public noncomputable def dChartSymm (a : Fin 𝒜.L) (x : M) :
    E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a).symm (𝒜.chart a x)

@[simp] public lemma dChart_apply (a : Fin 𝒜.L) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    dChart 𝒜 a x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a) x v := rfl

@[simp] public lemma dChartSymm_apply (a : Fin 𝒜.L) (x : M) (w : E) :
    dChartSymm 𝒜 a x w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a).symm (𝒜.chart a x) w := rfl

public lemma dChart_comp_dChartSymm {a : Fin 𝒜.L} {x : M} (hx : x ∈ (𝒜.chart a).source) :
    (dChart 𝒜 a x).comp (dChartSymm 𝒜 a x) = ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ, E)) hx
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact h

public lemma dChartSymm_comp_dChart {a : Fin 𝒜.L} {x : M} (hx : x ∈ (𝒜.chart a).source) :
    (dChartSymm 𝒜 a x).comp (dChart 𝒜 a x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hx
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact h

public lemma dChart_dChartSymm {a : Fin 𝒜.L} {x : M} (hx : x ∈ (𝒜.chart a).source) (w : E) :
    dChart 𝒜 a x (dChartSymm 𝒜 a x w) = w :=
  DFunLike.congr_fun (dChart_comp_dChartSymm 𝒜 hx) w

public lemma dChartSymm_dChart {a : Fin 𝒜.L} {x : M} (hx : x ∈ (𝒜.chart a).source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dChartSymm 𝒜 a x (dChart 𝒜 a x v) = v :=
  DFunLike.congr_fun (dChartSymm_comp_dChart 𝒜 hx) v

/-- Riemannian/Euclidean norm equivalence at any point of `𝒜.outerSet a`. -/
public lemma FlowAtlas.norm_bounds_pt {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.outerSet a)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    𝒜.cNorm * ‖dChart 𝒜 a x v‖ ≤ riemannianNorm gRiem x v ∧
    riemannianNorm gRiem x v ≤ 𝒜.CNorm * ‖dChart 𝒜 a x v‖ := by
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.outerSet_sub_source a hx
  have hmem := 𝒜.chart_mem_closedBall_three hx
  have hinv : (𝒜.chart a).symm (𝒜.chart a x) = x := (𝒜.chart a).left_inv hxsrc
  have hb := 𝒜.norm_bounds a (𝒜.chart a x) hmem
  rw [← FlowAtlas.chart_eq] at hb
  revert hb
  generalize hy : (𝒜.chart a).symm (𝒜.chart a x) = y at hinv ⊢
  subst hinv
  intro hb
  exact hb v

/-- Norm equivalence for `dChartSymm` at any point of `𝒜.outerSet a`. -/
public lemma FlowAtlas.norm_dChartSymm_bounds {a : Fin 𝒜.L} {x : M} (hx : x ∈ 𝒜.outerSet a)
    (w : E) :
    𝒜.cNorm * ‖w‖ ≤ riemannianNorm gRiem x (dChartSymm 𝒜 a x w) ∧
    riemannianNorm gRiem x (dChartSymm 𝒜 a x w) ≤ 𝒜.CNorm * ‖w‖ := by
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.outerSet_sub_source a hx
  have hb := 𝒜.norm_bounds_pt hx (dChartSymm 𝒜 a x w)
  rwa [dChart_dChartSymm 𝒜 hxsrc w] at hb

end FlowAtlasAPI

/-- Continuity of `z ↦ ⟨e⁻¹ z, d(e⁻¹)_z w⟩` on `e.target × E`. -/
public lemma continuousOn_tangentMap_extChartAt_symm (q : M) :
    ContinuousOn (fun p : E × E ↦
      TotalSpace.mk' E ((extChartAt 𝓘(ℝ, E) q).symm p.1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm p.1 p.2))
      ((extChartAt 𝓘(ℝ, E) q).target ×ˢ Set.univ) := by
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) q).symm
      (extChartAt 𝓘(ℝ, E) q).target :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).of_le (WithTop.coe_le_coe.mpr le_top)
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) q).target := isOpen_extChartAt_target q
  have hcont := hmd.continuousOn_tangentMapWithin le_rfl hopen.uniqueMDiffOn
  let ι : E × E → TangentBundle 𝓘(ℝ, E) E := fun p ↦ TotalSpace.mk' E p.1 p.2
  have hι : Continuous ι :=
    (tangentBundleModelSpaceHomeomorph (E := E) 𝓘(ℝ, E)).symm.continuous
  have hcomp : ContinuousOn (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm
      (extChartAt 𝓘(ℝ, E) q).target ∘ ι) ((extChartAt 𝓘(ℝ, E) q).target ×ˢ Set.univ) :=
    hcont.comp hι.continuousOn (fun p hp ↦ by simpa [ι] using hp.1)
  refine hcomp.congr fun p hp ↦ ?_
  have hwithin : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm
      (extChartAt 𝓘(ℝ, E) q).target p.1 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm p.1 :=
    mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn p.1 hp.1)
      (by
        have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hp.1
        rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h1)
  simp only [Function.comp_apply, ι, tangentMapWithin]
  exact TotalSpace.ext rfl (heq_of_eq (by rw [hwithin]))

/-- Existence of a finite precompact `FlowAtlas` over any compact nonempty `Λ ⊆ M` on a
finite-dimensional Riemannian manifold `(M, gRiem)`. -/
public theorem exists_flowAtlas [FiniteDimensional ℝ E]
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (hgRiem : gRiem.InducesRiemannianDistance)
    {Λ : Set M} (hΛc : IsCompact Λ) (hΛne : Λ.Nonempty) :
    Nonempty (FlowAtlas gRiem Λ) :=
  withRiemannianManifold gRiem hgRiem fun hnorm ↦ by
    -- Step 1: For each `p ∈ Λ`, choose a chart ball with 4x padding inside `target`.
    have hrad : ∀ p ∈ Λ, ∃ r : ℝ, 0 < r ∧
        Metric.closedBall (extChartAt 𝓘(ℝ, E) p p) (4 * r) ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
      intro p _
      have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen _ (mem_extChartAt_target p)
      refine ⟨r₀ / 5, by positivity, fun z hz ↦ hball ?_⟩
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    choose rad hrad_pos hrad_sub using fun p : Λ ↦ hrad p.1 p.2
    let W : Λ → Set M := fun p ↦
      (extChartAt 𝓘(ℝ, E) p.1).source ∩
        (extChartAt 𝓘(ℝ, E) p.1) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) p.1 p.1) (rad p)
    have hWo : ∀ p : Λ, IsOpen (W p) := fun p ↦
      isOpen_extChartAt_preimage' p.1 Metric.isOpen_ball
    have hcov : Λ ⊆ ⋃ p : Λ, W p := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_extChartAt_source x, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := hΛc.elim_finite_subcover W hWo hcov
    have hsne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hΛne
      obtain ⟨p, hps, _⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨p, hps⟩
    let L : ℕ := s.card
    have hL : 0 < L := Finset.card_pos.mpr hsne
    let eFin : Fin L ≃ {p : Λ // p ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let q : Fin L → M := fun a ↦ (eFin a).1.1
    let R : Fin L → ℝ := fun a ↦ rad (eFin a).1
    have hRpos : ∀ a, 0 < R a := fun a ↦ hrad_pos (eFin a).1
    have htarget : ∀ a, Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (4 * R a) ⊆
        (extChartAt 𝓘(ℝ, E) (q a)).target := fun a ↦ hrad_sub (eFin a).1
    have hneL : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    let rCh : ℝ := Finset.univ.inf' hneL R
    have hrCh_pos : 0 < rCh := (Finset.lt_inf'_iff hneL).mpr fun a _ ↦ hRpos a
    have hrCh_le : ∀ a, rCh ≤ R a := fun a ↦ Finset.inf'_le R (Finset.mem_univ a)
    -- Step 2: Lebesgue number for the finite open cover.
    have hcovFin : Λ ⊆ ⋃ a : Fin L,
        ((extChartAt 𝓘(ℝ, E) (q a)).source ∩
          (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (R a)) := by
      intro x hx
      obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx)
      refine mem_iUnion.mpr ⟨eFin.symm ⟨p, hps⟩, ?_⟩
      simpa only [q, R, Equiv.apply_symm_apply] using hxp
    obtain ⟨δAt, hδAt_pos, hleb⟩ := lebesgue_number_lemma_of_metric hΛc
      (fun a ↦ isOpen_extChartAt_preimage' (q a) Metric.isOpen_ball) hcovFin
    -- Step 3: Uniform Riemannian / Euclidean norm bounds on closedBall (c a) (3 * R a).
    have hnorm_ex : ∃ cNorm CNorm : ℝ, 0 < cNorm ∧ cNorm ≤ CNorm ∧
        ∀ (a : Fin L) (z : E),
          z ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a) →
          ∀ v : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) (q a)).symm z),
            cNorm * ‖extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v‖ ≤
              riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v ∧
            riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v ≤
              CNorm * ‖extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v‖ := by
      by_cases hnt : Nontrivial E
      · obtain ⟨u₁, u₂, hne⟩ := hnt
        have hSne : (Metric.sphere (0 : E) 1).Nonempty := by
          refine ⟨(‖u₁ - u₂‖)⁻¹ • (u₁ - u₂), ?_⟩
          have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          simp [norm_smul, inv_mul_cancel₀ hpos.ne']
        have hper : ∀ a : Fin L, ∃ ca Ca : ℝ, 0 < ca ∧ ca ≤ Ca ∧
            ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a),
            ∀ w : E,
              ca * ‖w‖ ≤ riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z)
                (extChartSymmDeriv (q a) z w) ∧
              riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z)
                (extChartSymmDeriv (q a) z w) ≤ Ca * ‖w‖ := by
          intro a
          let Kz : Set E := Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a)
          have hKz_sub : Kz ⊆ (extChartAt 𝓘(ℝ, E) (q a)).target :=
            (Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a)
          have hKc : IsCompact (Kz ×ˢ Metric.sphere (0 : E) 1) :=
            (isCompact_closedBall _ _).prod (isCompact_sphere 0 1)
          have hKne : (Kz ×ˢ Metric.sphere (0 : E) 1).Nonempty :=
            ⟨(extChartAt 𝓘(ℝ, E) (q a) (q a), hSne.some),
              Metric.mem_closedBall_self (by linarith [hRpos a]), hSne.some_mem⟩
          let F : E × E → ℝ := fun p ↦ riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm p.1)
            (extChartSymmDeriv (q a) p.1 p.2)
          have hFc : ContinuousOn F (Kz ×ˢ Metric.sphere (0 : E) 1) :=
            ((continuous_riemannianNorm gRiem).comp_continuousOn
              (continuousOn_tangentMap_extChartAt_symm (q a))).mono
              (Set.prod_mono hKz_sub (Set.subset_univ _))
          obtain ⟨pmin, hpmin, hmin⟩ := hKc.exists_isMinOn hKne hFc
          obtain ⟨pmax, hpmax, hmax⟩ := hKc.exists_isMaxOn hKne hFc
          have hca_pos : 0 < F pmin := by
            refine riemannianNorm_pos_of_ne_zero gRiem _ fun hzero ↦ ?_
            have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E))
              (hKz_sub hpmin.1)
            rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hcomp
            have heval : extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm pmin.1)
                (extChartSymmDeriv (q a) pmin.1 pmin.2) = pmin.2 :=
              DFunLike.congr_fun hcomp pmin.2
            rw [hzero, map_zero] at heval
            have hn1 : ‖pmin.2‖ = 1 := by simpa [Metric.mem_sphere] using hpmin.2
            rw [← heval, norm_zero] at hn1
            norm_num at hn1
          refine ⟨F pmin, F pmax, hca_pos, hmin hpmax, fun z hz w ↦ ?_⟩
          by_cases hw : w = 0
          · subst hw; rw [norm_zero, mul_zero, mul_zero, map_zero, riemannianNorm_zero]
            exact ⟨le_rfl, le_rfl⟩
          · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
            let u : E := (‖w‖)⁻¹ • w
            have huS : u ∈ Metric.sphere (0 : E) 1 := by
              simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
            have hlo : F pmin ≤ F (z, u) := hmin (Set.mk_mem_prod hz huS)
            have hhi : F (z, u) ≤ F pmax := hmax (Set.mk_mem_prod hz huS)
            have hscale : F (z, w) = ‖w‖ * F (z, u) := by
              have hwu : w = ‖w‖ • u := by
                dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
              dsimp only [F]
              conv_lhs => rw [hwu]
              rw [map_smul, riemannianNorm_smul, abs_of_pos hwn]
            rw [show riemannianNorm gRiem ((extChartAt 𝓘(ℝ, E) (q a)).symm z)
                (extChartSymmDeriv (q a) z w) = F (z, w) from rfl,
              hscale]
            exact ⟨by nlinarith, by nlinarith⟩
        choose ca Ca hca_pos hca_le hca_est using hper
        let cNorm : ℝ := Finset.univ.inf' hneL ca
        let CNorm : ℝ := Finset.univ.sup' hneL Ca
        have hcNorm_pos : 0 < cNorm :=
          (Finset.lt_inf'_iff hneL).mpr fun a _ ↦ hca_pos a
        have hcNorm_le : cNorm ≤ CNorm := by
          let a0 : Fin L := ⟨0, hL⟩
          exact (Finset.inf'_le ca (Finset.mem_univ a0)).trans
            ((hca_le a0).trans (Finset.le_sup' Ca (Finset.mem_univ a0)))
        refine ⟨cNorm, CNorm, hcNorm_pos, hcNorm_le, fun a z hz v ↦ ?_⟩
        have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) (q a)).target :=
          (Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) hz
        have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hz_tgt
        rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hcomp
        have hv_eq : extChartSymmDeriv (q a) z
            (extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v) = v :=
          DFunLike.congr_fun hcomp v
        have hest := hca_est a z hz (extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z) v)
        rw [hv_eq] at hest
        have hc1 : cNorm ≤ ca a := Finset.inf'_le ca (Finset.mem_univ a)
        have hc2 : Ca a ≤ CNorm := Finset.le_sup' Ca (Finset.mem_univ a)
        exact ⟨(mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)).trans hest.1,
          hest.2.trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))⟩
      · rw [not_nontrivial_iff_subsingleton] at hnt
        refine ⟨1, 1, zero_lt_one, le_rfl, fun a z _ v ↦ ?_⟩
        have hv : v = 0 := @Subsingleton.elim E hnt v 0
        subst hv; rw [map_zero, norm_zero, mul_zero, riemannianNorm_zero]; exact ⟨le_rfl, le_rfl⟩
    obtain ⟨cNorm, CNorm, hcNorm_pos, hcNorm_le, hnorm_bds⟩ := hnorm_ex
    -- Step 4: Uniform bi-Lipschitz distance equivalence on closedBall (c a) (2 * R a).
    have hthick : ∀ a : Fin L, ∃ δa : ℝ, 0 < δa ∧
        Metric.thickening (2 * δa)
          ((extChartAt 𝓘(ℝ, E) (q a)).symm ''
            Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a)) ⊆
        ((extChartAt 𝓘(ℝ, E) (q a)).source ∩
          (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹'
            Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a)) := by
      intro a
      have hK2c : IsCompact ((extChartAt 𝓘(ℝ, E) (q a)).symm ''
          Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a)) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt_symm (q a)).mono
            ((Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a)))
      have hU3o : IsOpen ((extChartAt 𝓘(ℝ, E) (q a)).source ∩
          (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹'
            Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a)) :=
        isOpen_extChartAt_preimage' (q a) Metric.isOpen_ball
      have hsub : ((extChartAt 𝓘(ℝ, E) (q a)).symm ''
          Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a)) ⊆
          ((extChartAt 𝓘(ℝ, E) (q a)).source ∩
            (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹'
              Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzt : z ∈ (extChartAt 𝓘(ℝ, E) (q a)).target :=
          (Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) hz
        refine ⟨(extChartAt 𝓘(ℝ, E) (q a)).map_target hzt, ?_⟩
        rw [Set.mem_preimage, (extChartAt 𝓘(ℝ, E) (q a)).right_inv hzt, Metric.mem_ball]
        rw [Metric.mem_closedBall] at hz
        linarith [hRpos a]
      obtain ⟨δ', hδ', hth⟩ := hK2c.exists_thickening_subset_open hU3o hsub
      exact ⟨δ' / 2, half_pos hδ', by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hth⟩
    choose δa hδa_pos hδa_sub using hthick
    let δBi : ℝ := Finset.univ.inf' hneL δa
    have hδBi_pos : 0 < δBi := (Finset.lt_inf'_iff hneL).mpr fun a _ ↦ hδa_pos a
    let Rmax : ℝ := Finset.univ.sup' hneL R
    have hRmax_pos : 0 < Rmax :=
      (hRpos ⟨0, hL⟩).trans_le (Finset.le_sup' R (Finset.mem_univ ⟨0, hL⟩))
    let cDist : ℝ := min cNorm (δBi / (4 * Rmax + 1))
    have hcDist_pos : 0 < cDist := lt_min hcNorm_pos (by positivity)
    have hcDist_le : cDist ≤ CNorm := (min_le_left _ _).trans hcNorm_le
    refine ⟨⟨L, hL, q, R, hRpos, htarget, rCh, hrCh_pos, hrCh_le, δAt, hδAt_pos, hleb,
      cNorm, CNorm, hcNorm_pos, hcNorm_le, hnorm_bds, cDist, hcDist_pos, hcDist_le, ?_⟩⟩
    intro a z₁ z₂ hz₁ hz₂
    let y₁ : M := (extChartAt 𝓘(ℝ, E) (q a)).symm z₁
    let y₂ : M := (extChartAt 𝓘(ℝ, E) (q a)).symm z₂
    constructor
    · by_cases hsmall : dist y₁ y₂ < δBi
      · suffices hle : cNorm * ‖z₁ - z₂‖ ≤ dist y₁ y₂ from
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hle
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let ε' : ℝ := min ε (δBi - dist y₁ y₂)
        have hε'pos : 0 < ε' := lt_min hε (sub_pos.mpr hsmall)
        have hed_lt : Manifold.riemannianEDist 𝓘(ℝ, E) y₁ y₂ <
            ENNReal.ofReal (dist y₁ y₂ + ε') := by
          rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) y₁ y₂, edist_dist]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
        obtain ⟨γ, hγ0, hγ1, hγc, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hed_lt
        have hγinU3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            γ t ∈ (extChartAt 𝓘(ℝ, E) (q a)).source ∩
              (extChartAt 𝓘(ℝ, E) (q a)) ⁻¹'
                Metric.ball (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a) := by
          intro t ht
          have hed_t : edist y₁ (γ t) < ENNReal.ofReal (2 * δa a) := by
            calc edist y₁ (γ t) = edist (γ 0) (γ t) := by rw [hγ0]
              _ ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 t :=
                TauCeti.IsRiemannianManifold.edist_le_pathELength
                  (hγc.mono (Set.Icc_subset_Icc le_rfl ht.2)) ht.1
              _ ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := Manifold.pathELength_mono le_rfl ht.2
              _ < ENNReal.ofReal (dist y₁ y₂ + ε') := hlen
              _ ≤ ENNReal.ofReal (2 * δa a) := ENNReal.ofReal_le_ofReal (by
                  have h1 : ε' ≤ δBi - dist y₁ y₂ := min_le_right _ _
                  have h2 : δBi ≤ δa a := Finset.inf'_le δa (Finset.mem_univ a)
                  linarith)
          rw [edist_dist] at hed_t
          have hd_t : dist y₁ (γ t) < 2 * δa a :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδa_pos a])).mp hed_t
          refine hδa_sub a ?_
          rw [Metric.mem_thickening_iff]
          exact ⟨y₁, ⟨z₁, hz₁, rfl⟩, by rwa [dist_comm]⟩
        have hγsrc : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ (chartAt E (q a)).source :=
          fun t ht ↦ by simpa [extChartAt_source] using (hγinU3 t ht).1
        let Cnn : ℝ≥0 := ⟨cNorm⁻¹, (inv_pos.mpr hcNorm_pos).le⟩
        have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal cNorm⁻¹ :=
          (ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hcNorm_pos).le).symm
        have hC : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖extChartDeriv (q a) (γ t)
                (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) t 1)‖ₑ ≤
              (Cnn : ℝ≥0∞) *
                ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) t 1‖ₑ := by
          intro t ht
          have hzt : extChartAt 𝓘(ℝ, E) (q a) (γ t) ∈
              Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a) :=
            Metric.ball_subset_closedBall (hγinU3 t ht).2
          have hlinv : (extChartAt 𝓘(ℝ, E) (q a)).symm (extChartAt 𝓘(ℝ, E) (q a) (γ t)) = γ t :=
            (extChartAt 𝓘(ℝ, E) (q a)).left_inv (hγinU3 t ht).1
          have hbd := hnorm_bds a (extChartAt 𝓘(ℝ, E) (q a) (γ t)) hzt
          have hbd' : cNorm * ‖extChartDeriv (q a) (γ t)
                (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) t 1)‖ ≤
              riemannianNorm gRiem (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) t 1) := by
            revert hbd
            generalize hp : (extChartAt 𝓘(ℝ, E) (q a)).symm (extChartAt 𝓘(ℝ, E) (q a) (γ t)) = p
              at hlinv ⊢
            subst hlinv
            intro hbd
            exact (hbd _).1
          rw [← ofReal_norm, ← ofReal_norm, hnorm, hCnn,
            ← ENNReal.ofReal_mul (inv_pos.mpr hcNorm_pos).le]
          exact ENNReal.ofReal_le_ofReal (by
            rw [inv_mul_eq_div, le_div_iff₀' hcNorm_pos]; exact hbd')
        have hest := TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength (I := 𝓘(ℝ, E)) (q a)
          zero_le_one hγc hγsrc (C := Cnn) hC
        have hz1' : extChartAt 𝓘(ℝ, E) (q a) (γ 0) = z₁ := by
          rw [hγ0]
          exact (extChartAt 𝓘(ℝ, E) (q a)).right_inv
            ((Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) hz₁)
        have hz2' : extChartAt 𝓘(ℝ, E) (q a) (γ 1) = z₂ := by
          rw [hγ1]
          exact (extChartAt 𝓘(ℝ, E) (q a)).right_inv
            ((Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) hz₂)
        rw [hz1', hz2', ← ofReal_norm, hCnn] at hest
        have hle_e : ENNReal.ofReal ‖z₂ - z₁‖ ≤ ENNReal.ofReal (cNorm⁻¹ * (dist y₁ y₂ + ε')) :=
          hest.trans ((mul_le_mul_right hlen.le _).trans_eq
            (ENNReal.ofReal_mul (inv_pos.mpr hcNorm_pos).le).symm)
        have hle_r : ‖z₂ - z₁‖ ≤ cNorm⁻¹ * (dist y₁ y₂ + ε') :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_e
        rw [norm_sub_rev] at hle_r
        have hmul : cNorm * ‖z₁ - z₂‖ ≤ dist y₁ y₂ + ε' := by
          have := mul_le_mul_of_nonneg_left hle_r hcNorm_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hcNorm_pos.ne', one_mul] at this
        linarith [min_le_left ε (δBi - dist y₁ y₂)]
      · have hge : δBi ≤ dist y₁ y₂ := le_of_not_gt hsmall
        have hzn : ‖z₁ - z₂‖ ≤ 4 * Rmax := by
          have h1 : dist z₁ (extChartAt 𝓘(ℝ, E) (q a) (q a)) ≤ 2 * R a := hz₁
          have h2 : dist z₂ (extChartAt 𝓘(ℝ, E) (q a) (q a)) ≤ 2 * R a := hz₂
          have hRa : R a ≤ Rmax := Finset.le_sup' R (Finset.mem_univ a)
          have htri := dist_triangle_right z₁ z₂ (extChartAt 𝓘(ℝ, E) (q a) (q a))
          rw [dist_eq_norm] at htri
          linarith
        have hc1 : cDist ≤ δBi / (4 * Rmax + 1) := min_le_right _ _
        calc cDist * ‖z₁ - z₂‖
            ≤ (δBi / (4 * Rmax + 1)) * (4 * Rmax) :=
              mul_le_mul hc1 hzn (norm_nonneg _) (by positivity)
          _ ≤ (δBi / (4 * Rmax + 1)) * (4 * Rmax + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = δBi := div_mul_cancel₀ δBi (by positivity)
          _ ≤ dist y₁ y₂ := hge
    · -- Upper bound via Riemannian mean-value inequality along the segment in `closedBall`.
      have hseg : segment ℝ z₁ z₂ ⊆ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (2 * R a) :=
        (convex_closedBall _ _).segment_subset hz₁ hz₂
      have hf : ∀ z ∈ segment ℝ z₁ z₂,
          ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) (q a)).symm z := fun z hz ↦ by
        have hzt : z ∈ (extChartAt 𝓘(ℝ, E) (q a)).target :=
          (Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) (hseg hz)
        exact ((contMDiffOn_extChartAt_symm (n := ∞) (q a)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contMDiffAt
          ((isOpen_extChartAt_target (q a)).mem_nhds hzt)
      have hC : ∀ z ∈ segment ℝ z₁ z₂,
          ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (q a)).symm z (z₂ - z₁)‖ ≤
            CNorm * ‖z₁ - z₂‖ := fun z hz ↦ by
        have hz3 : z ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) (q a) (q a)) (3 * R a) :=
          (Metric.closedBall_subset_closedBall (by linarith [hRpos a])) (hseg hz)
        have hzt : z ∈ (extChartAt 𝓘(ℝ, E) (q a)).target :=
          (Metric.closedBall_subset_closedBall (by linarith [hRpos a])).trans (htarget a) hz3
        have hbd := (hnorm_bds a z hz3
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (q a)).symm z (z₂ - z₁))).2
        have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hzt
        rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hcomp
        have heval : extChartDeriv (q a) ((extChartAt 𝓘(ℝ, E) (q a)).symm z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (q a)).symm z (z₂ - z₁)) = z₂ - z₁ :=
          DFunLike.congr_fun hcomp (z₂ - z₁)
        rw [heval, norm_sub_rev] at hbd
        rw [hnorm]
        exact hbd
      have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le hf hC
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hcNorm_pos.le.trans hcNorm_le)
        (norm_nonneg _))).mp hed

end Atlas

end Dynamics
