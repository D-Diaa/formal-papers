module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Comparison

/-!
# Global Barriers, Gradient Bounds, Aleksandrov Measure Bounds, and 1D Regularity

Under standard Lean axioms, global `L∞`, gradient, and Lipschitz a priori estimates for convex
`C²(Ω) ∩ C(closure Ω)`
Monge–Ampère solutions on uniformly convex `C³` domains `Ω ⊆ ℝⁿ`:
* Ray exit to `frontier Ω` and supporting-hyperplane inequality on `closure Ω`.
* Convexity criterion and determinant lower bound for symmetric positive-definite Hessians.
* Smooth `C²` Monge–Ampère comparison principle and Aleksandrov measure density bounds.
* Lower and upper Dirichlet barriers `φ + A ρ ≤ u ≤ φ - B ρ`, yielding uniform `L∞`, gradient,
  and Lipschitz bounds depending only on the domain geometry, `Lam`, and `Mφ`.
* Complete global `C^{1,α}` estimate in dimension `n = 1`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Ray exit, convexity, and supporting hyperplanes -/

/-- Any ray starting at an interior point `x ∈ Ω` of a bounded open set exits `Ω` at a first
positive time `t > 0` hitting `frontier Ω`. -/
theorem ma_ray_exit_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ s ∈ Ico (0 : ℝ) t, x + s • v ∈ Ω) ∧ x + t • v ∈ frontier Ω := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, x + s • v ∈ Ω}
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa [hs0] using hx⟩
  have hS_ne : S.Nonempty := ⟨0, hS0⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
    refine ⟨max R 0 / ‖v‖, fun t ht ↦ ?_⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : x + t • v ∈ closedBall x R := hR (ht.2 t ⟨ht.1, le_rfl⟩)
    have hnorm : t * ‖v‖ ≤ R := by
      have h1 : ‖(x + t • v) - x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hmem
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h1
    exact (le_div_iff₀ hv_pos).mpr (hnorm.trans (le_max_left R 0))
  let t₀ : ℝ := sSup S
  have ht₀_pos : 0 < t₀ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : r / (2 * ‖v‖) ∈ S := by
      refine ⟨by positivity, fun s hs ↦ hball ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have hmul : s * ‖v‖ ≤ r / 2 := by
        have := mul_le_mul_of_nonneg_right hs.2 hv_pos.le
        have hcancel : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
        linarith
      linarith
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < r / (2 * ‖v‖)) (le_csSup hS_bdd hmem)
  have hIco : ∀ s ∈ Ico (0 : ℝ) t₀, x + s • v ∈ Ω := fun s hs ↦ by
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hs.2
    exact htS.2 s ⟨hs.1, hst.le⟩
  have hcl : x + t₀ • v ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let δ : ℝ := min (t₀ / 2) (ε / (2 * ‖v‖))
    have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (by positivity)
    have hs_mem : t₀ - δ ∈ Ico (0 : ℝ) t₀ := ⟨by linarith [min_le_left (t₀ / 2) (ε / (2 * ‖v‖))],
      by linarith⟩
    refine ⟨x + (t₀ - δ) • v, hIco _ hs_mem, ?_⟩
    rw [dist_eq_norm, show (x + t₀ • v) - (x + (t₀ - δ) • v) = δ • v by
      rw [sub_smul]; abel, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hle : δ * ‖v‖ ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * ‖v‖) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right h1 hv_pos.le
      have hc : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_pos.ne']
      linarith
    linarith
  have hnot : x + t₀ • v ∉ Ω := by
    intro hmem
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (x + t₀ • v) hmem
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let η : ℝ := r / (2 * ‖v‖)
    have hη_pos : 0 < η := by positivity
    have hS_ext : t₀ + η ∈ S := by
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      by_cases hlt : s < t₀
      · exact hIco s ⟨hs.1, hlt⟩
      · apply hball
        rw [mem_ball, dist_eq_norm, show (x + s • v) - (x + t₀ • v) = (s - t₀) • v by
          rw [sub_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hle : (s - t₀) * ‖v‖ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith [hs.2])
          hv_pos.le
        have hcancel : η * ‖v‖ = r / 2 := by dsimp [η]; field_simp [hv_pos.ne']
        linarith
    linarith [le_csSup hS_bdd hS_ext]
  refine ⟨t₀, ht₀_pos, hIco, ?_⟩
  rw [frontier, hopen.interior_eq]
  exact ⟨hcl, hnot⟩

/-- Supporting-hyperplane inequality for a convex function `u ∈ C(closure Ω)` differentiable at
`x ∈ Ω`: `u x + ⟪∇ u x, y - x⟫ ≤ u y` for all `y ∈ closure Ω`. -/
theorem le_of_convexOn_continuousOn_gradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hy : y ∈ closure Ω) :
    u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y := by
  have hΩ : ∀ z ∈ Ω, u x + ⟪∇ u x, z - x⟫_ℝ ≤ u z := fun z hz ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (z - x)
    have hγd : HasDerivAt γ (z - x) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
    have hgd : HasDerivAt (u ∘ γ) ⟪∇ u x, z - x⟫_ℝ 0 := by
      have h0 : γ 0 = x := by simp [γ]
      have hgrad := hd.hasGradientAt.hasFDerivAt
      rw [← h0] at hgrad
      simpa [h0, InnerProductSpace.toDual_apply_apply] using hgrad.comp_hasDerivAt 0 hγd
    have hslope : Tendsto (fun t : ℝ ↦ (u (γ t) - u x) / t) (𝓝[>] 0) (𝓝 ⟪∇ u x, z - x⟫_ℝ) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hgd).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
      refine h1.congr fun t ↦ ?_
      simp [slope, γ, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (u (γ t) - u x) / t ≤ u z - u x :=
      eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one) fun t ht hpos ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp hpos
        have ht1 : t ≤ 1 := (Set.mem_Iio.mp ht).le
        have hcomb : γ t = (1 - t) • x + t • z := by
          simp only [γ, sub_smul, one_smul, smul_sub]; abel
        have hconv := hu_conv.2 hx hz (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
        rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
        rw [div_le_iff₀ ht0]
        linarith)
    linarith [le_of_tendsto hslope hle]
  obtain ⟨seq, hseqΩ, hlim⟩ := mem_closure_iff_seq_limit.mp hy
  have hlim_cl : Tendsto seq atTop (𝓝[closure Ω] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun k ↦ subset_closure (hseqΩ k))
  have hlhs : Tendsto (fun k ↦ u x + ⟪∇ u x, seq k - x⟫_ℝ) atTop (𝓝 (u x + ⟪∇ u x, y - x⟫_ℝ)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.inner (hlim.sub tendsto_const_nhds))
  have hrhs : Tendsto (fun k ↦ u (seq k)) atTop (𝓝 (u y)) :=
    (hu_cont y hy).tendsto.comp hlim_cl
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hΩ (seq k) (hseqΩ k))

/-- A `C²` function on an open convex set with positive semidefinite Hessian is convex. -/
theorem convexOn_of_contDiffOn_two_inner_nonneg {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hpsd : ∀ x ∈ Ω, ∀ v, 0 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ) :
    ConvexOn ℝ Ω f := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hz : z ∈ Ω := hconv hx hy ha hb hab
  obtain ⟨ξ₁, hξ₁, ht₁⟩ := segment_taylor_two hopen hf (hconv.segment_subset hz hx)
  obtain ⟨ξ₂, hξ₂, ht₂⟩ := segment_taylor_two hopen hf (hconv.segment_subset hz hy)
  have hge₁ : f z + ⟪∇ f z, x - z⟫_ℝ ≤ f x := by
    have := hpsd ξ₁ (hconv.segment_subset hz hx hξ₁) (x - z)
    linarith
  have hge₂ : f z + ⟪∇ f z, y - z⟫_ℝ ≤ f y := by
    have := hpsd ξ₂ (hconv.segment_subset hz hy hξ₂) (y - z)
    linarith
  have hzero : a • (x - z) + b • (y - z) = 0 := by
    have h1 : (a + b) • z = z := by rw [hab, one_smul]
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = z - z := by rw [h1]
      _ = 0 := sub_self z
  have hlin : a * ⟪∇ f z, x - z⟫_ℝ + b * ⟪∇ f z, y - z⟫_ℝ = 0 := by
    calc a * ⟪∇ f z, x - z⟫_ℝ + b * ⟪∇ f z, y - z⟫_ℝ
        = ⟪∇ f z, a • (x - z) + b • (y - z)⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hzero, inner_zero_right]
  have hmul₁ := mul_le_mul_of_nonneg_left hge₁ ha
  have hmul₂ := mul_le_mul_of_nonneg_left hge₂ hb
  have hfz : (a + b) * f z = f z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  change f z ≤ a * f x + b * f y
  linarith

/-- Maximum principle for convex continuous functions: if `h` is convex on a bounded open set `Ω`,
continuous on `closure Ω`, and `h ≤ 0` on `frontier Ω`, then `h ≤ 0` on `closure Ω`. -/
theorem convexOn_le_zero_of_le_zero_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hh_conv : ConvexOn ℝ Ω h) (hh_cont : ContinuousOn h (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, h x ≤ 0) :
    ∀ x ∈ closure Ω, h x ≤ 0 := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
      simp [e₀] at this
    obtain ⟨t₁, ht₁, hIco₁, hfr₁⟩ := ma_ray_exit_frontier hopen hbdd hxΩ he₀
    obtain ⟨t₂, ht₂, hIco₂, hfr₂⟩ := ma_ray_exit_frontier hopen hbdd hxΩ (neg_ne_zero.mpr he₀)
    have hle_in : ∀ θ ∈ Ioo (0 : ℝ) 1,
        h x ≤ (t₂ / (t₁ + t₂)) * h (x + (θ * t₁) • e₀) +
          (t₁ / (t₁ + t₂)) * h (x + (θ * t₂) • (-e₀)) := fun θ hθ ↦ by
      have hm₁ : x + (θ * t₁) • e₀ ∈ Ω :=
        hIco₁ (θ * t₁) ⟨mul_nonneg hθ.1.le ht₁.le, by nlinarith [hθ.2]⟩
      have hm₂ : x + (θ * t₂) • (-e₀) ∈ Ω :=
        hIco₂ (θ * t₂) ⟨mul_nonneg hθ.1.le ht₂.le, by nlinarith [hθ.2]⟩
      have hsum : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
        field_simp [show t₁ + t₂ ≠ 0 by linarith]; ring
      have hcomb : (t₂ / (t₁ + t₂)) • (x + (θ * t₁) • e₀) +
          (t₁ / (t₁ + t₂)) • (x + (θ * t₂) • (-e₀)) = x := by
        have hcoeff : (t₂ / (t₁ + t₂)) * (θ * t₁) - (t₁ / (t₁ + t₂)) * (θ * t₂) = 0 := by ring
        calc (t₂ / (t₁ + t₂)) • (x + (θ * t₁) • e₀) +
              (t₁ / (t₁ + t₂)) • (x + (θ * t₂) • (-e₀))
            = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
              ((t₂ / (t₁ + t₂)) * (θ * t₁) - (t₁ / (t₁ + t₂)) * (θ * t₂)) • e₀ := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, add_smul, sub_smul]; abel
          _ = x := by rw [hsum, one_smul, hcoeff, zero_smul, add_zero]
      have hcv := hh_conv.2 hm₁ hm₂ (div_nonneg ht₂.le (by linarith))
        (div_nonneg ht₁.le (by linarith)) hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      exact hcv
    have hlim₁ : Tendsto (fun θ : ℝ ↦ x + (θ * t₁) • e₀) (𝓝[<] 1)
        (𝓝[closure Ω] (x + t₁ • e₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun θ : ℝ ↦ x + (θ * t₁) • e₀) :=
          continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_iff.mpr (Eventually.mono (Ioi_mem_nhds zero_lt_one)
          fun θ hθ0 hθ1 ↦ subset_closure (hIco₁ (θ * t₁)
            ⟨mul_nonneg (Set.mem_Ioi.mp hθ0).le ht₁.le, by nlinarith [Set.mem_Iio.mp hθ1]⟩))
    have hlim₂ : Tendsto (fun θ : ℝ ↦ x + (θ * t₂) • (-e₀)) (𝓝[<] 1)
        (𝓝[closure Ω] (x + t₂ • (-e₀))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun θ : ℝ ↦ x + (θ * t₂) • (-e₀)) :=
          continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_iff.mpr (Eventually.mono (Ioi_mem_nhds zero_lt_one)
          fun θ hθ0 hθ1 ↦ subset_closure (hIco₂ (θ * t₂)
            ⟨mul_nonneg (Set.mem_Ioi.mp hθ0).le ht₂.le, by nlinarith [Set.mem_Iio.mp hθ1]⟩))
    have hrhs : Tendsto (fun θ : ℝ ↦ (t₂ / (t₁ + t₂)) * h (x + (θ * t₁) • e₀) +
        (t₁ / (t₁ + t₂)) * h (x + (θ * t₂) • (-e₀))) (𝓝[<] 1)
        (𝓝 ((t₂ / (t₁ + t₂)) * h (x + t₁ • e₀) + (t₁ / (t₁ + t₂)) * h (x + t₂ • (-e₀)))) :=
      (tendsto_const_nhds.mul ((hh_cont _ (frontier_subset_closure hfr₁)).tendsto.comp hlim₁)).add
        (tendsto_const_nhds.mul ((hh_cont _ (frontier_subset_closure hfr₂)).tendsto.comp hlim₂))
    have hge := ge_of_tendsto hrhs (eventually_nhdsWithin_iff.mpr
      (Eventually.mono (Ioi_mem_nhds zero_lt_one) fun θ hθ0 hθ1 ↦
        hle_in θ ⟨Set.mem_Ioi.mp hθ0, Set.mem_Iio.mp hθ1⟩))
    have h1 : h (x + t₁ • e₀) ≤ 0 := hfr _ hfr₁
    have h2 : h (x + t₂ • (-e₀)) ≤ 0 := hfr _ hfr₂
    have hnonpos : (t₂ / (t₁ + t₂)) * h (x + t₁ • e₀) +
        (t₁ / (t₁ + t₂)) * h (x + t₂ • (-e₀)) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    linarith
  · exact hfr x (by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩)

/-! ### Spectral determinant lower bound and smooth Monge–Ampère comparison -/

/-- If a symmetric linear operator `A` on `ℝⁿ` satisfies `μ ‖v‖² ≤ ⟪A v, v⟫` (`μ ≥ 0`), then
`μ ^ n ≤ det A`. -/
theorem pow_le_det_of_forall_inner_ge {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) {μ : ℝ}
    (hμ : 0 ≤ μ) (hsymm : ∀ v w, ⟪A v, w⟫_ℝ = ⟪A w, v⟫_ℝ)
    (hlb : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) :
    μ ^ n ≤ A.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have hM_apply : ∀ i j : Fin n, M i j = ⟪A (b j), b i⟫_ℝ := fun i j ↦ by
    have h1 : M i j = (b.repr (A (b j))) i := by
      simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [h1, b.repr_apply_apply, real_inner_comm]
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hM_apply]
    exact hsymm (b i) (b j)
  have hM_quad : ∀ v : EuclideanSpace ℝ (Fin n),
      dotProduct (WithLp.ofLp v) (Matrix.mulVec M (WithLp.ofLp v)) = ⟪A v, v⟫_ℝ := fun v ↦ by
    have hv_exp : v = ∑ j : Fin n, v j • b j := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
    have hAv : A v = ∑ j : Fin n, v j • A (b j) := by
      conv_lhs => rw [hv_exp]
      simp [map_sum, map_smul]
    calc dotProduct (WithLp.ofLp v) (Matrix.mulVec M (WithLp.ofLp v))
        = ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j := by
          simp [dotProduct, Matrix.mulVec]
      _ = ∑ i : Fin n, ∑ j : Fin n, v i * (v j * ⟪A (b j), b i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hM_apply]; ring
      _ = ∑ j : Fin n, v j * ⟪A (b j), ∑ i : Fin n, v i • b i⟫_ℝ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring
      _ = ⟪∑ j : Fin n, v j • A (b j), v⟫_ℝ := by
          rw [← hv_exp, sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]
      _ = ⟪A v, v⟫_ℝ := by rw [hAv]
  have hdet_eq : A.det = M.det := by
    change LinearMap.det A.toLinearMap = M.det
    exact (LinearMap.det_toMatrix b.toBasis A.toLinearMap).symm
  rw [hdet_eq, hM_herm.det_eq_prod_eigenvalues]
  have heig_ge : ∀ i : Fin n, μ ≤ hM_herm.eigenvalues i := fun i ↦ by
    let vi : EuclideanSpace ℝ (Fin n) := hM_herm.eigenvectorBasis i
    have hvi_norm : ‖vi‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
    have heq : hM_herm.eigenvalues i =
        dotProduct (WithLp.ofLp vi) (Matrix.mulVec M (WithLp.ofLp vi)) := by
      simpa [vi, RCLike.re_to_real] using hM_herm.eigenvalues_eq i
    rw [heq, hM_quad vi]
    simpa [hvi_norm] using hlb vi
  calc μ ^ n = ∏ _ : Fin n, μ := by simp
    _ ≤ ∏ i : Fin n, hM_herm.eigenvalues i := by
        gcongr with i _
        exact heig_ge i

/-- Aleksandrov Monge–Ampère measure density bounds for convex `C²` functions with
`lam ≤ det D²u ≤ Lam` on an open set `Ω`. -/
theorem mongeAmpereMeasure_bounds_of_det_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ}
    (hopen : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hdet : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) :
    ENNReal.ofReal lam • volume.restrict Ω ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
    TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      ENNReal.ofReal Lam • volume.restrict Ω := by
  have hd : DifferentiableOn ℝ u Ω := fun x hx ↦
    ((hu_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have hd₂ : DifferentiableOn ℝ (∇ u) Ω := fun x hx ↦ by
    have hcd : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hopen.mem_nhds hx)
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) x := hcd.fderiv_right (m := 1) (by norm_num)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
      x hfd).differentiableAt one_ne_zero |>.differentiableWithinAt
  have hMA := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hopen hu_conv hd hd₂
  rw [hMA]
  constructor
  · rw [Measure.le_iff]
    intro s hs
    have h1 : (ENNReal.ofReal lam • volume.restrict Ω) s =
        ∫⁻ _ in s, ENNReal.ofReal lam ∂(volume.restrict Ω) := by simp
    rw [h1, withDensity_apply _ hs]
    refine setLIntegral_mono_ae' hs ?_
    rw [ae_restrict_iff' hopen.measurableSet]
    exact Eventually.of_forall fun x hx _ ↦ ENNReal.ofReal_le_ofReal (hdet x hx).1
  · rw [Measure.le_iff]
    intro s hs
    have h1 : (ENNReal.ofReal Lam • volume.restrict Ω) s =
        ∫⁻ _ in s, ENNReal.ofReal Lam ∂(volume.restrict Ω) := by simp
    rw [h1, withDensity_apply _ hs]
    refine setLIntegral_mono_ae' hs ?_
    rw [ae_restrict_iff' hopen.measurableSet]
    exact Eventually.of_forall fun x hx _ ↦ ENNReal.ofReal_le_ofReal (hdet x hx).2

/-- Smooth `C²` Monge–Ampère comparison principle: if `u, v ∈ C(closure Ω) ∩ C²(Ω)` are convex on a
bounded open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) with `det D²u ≤ det D²v` on `Ω` and `v ≤ u` on `frontier Ω`,
then `v ≤ u` on `closure Ω`. -/
theorem le_of_det_le_of_le_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hv_conv : ConvexOn ℝ Ω v)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ (fderiv ℝ (∇ v) x).det)
    (hfr : ∀ x ∈ frontier Ω, v x ≤ u x) :
    ∀ x ∈ closure Ω, v x ≤ u x := by
  classical
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hdu : DifferentiableOn ℝ u Ω := fun x hx ↦
      ((hu_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)).differentiableWithinAt
    have hdu₂ : DifferentiableOn ℝ (∇ u) Ω := fun x hx ↦ by
      have hcd : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hopen.mem_nhds hx)
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.contDiff
        |>.comp_contDiffAt x (hcd.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        |>.differentiableWithinAt
    have hdv : DifferentiableOn ℝ v Ω := fun x hx ↦
      ((hv_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)).differentiableWithinAt
    have hdv₂ : DifferentiableOn ℝ (∇ v) Ω := fun x hx ↦ by
      have hcd : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (hopen.mem_nhds hx)
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.contDiff
        |>.comp_contDiffAt x (hcd.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        |>.differentiableWithinAt
    have hMAu := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) hopen hu_conv hdu hdu₂
    have hMAv := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) hopen hv_conv hdv hdv₂
    have hMA_le : TauCeti.mongeAmpereMeasure
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
        TauCeti.mongeAmpereMeasure
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
        (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤) := by
      rw [hMAu, hMAv, Measure.le_iff]
      intro s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      refine setLIntegral_mono_ae' hs ?_
      rw [ae_restrict_iff' hopen.measurableSet]
      exact Eventually.of_forall fun x hx _ ↦ ENNReal.ofReal_le_ofReal (hdet x hx)
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
        hopen hbdd hu_conv hv_conv hu_cont hv_cont hMA_le hfr hxΩ
    · exact hfr x (by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩)

/-! ### Global barriers, `L∞`, gradient, and Lipschitz bounds -/

/-- Hessian quadratic-form identity for `f + a * g` at a `C²` point. -/
private lemma inner_fderiv_gradient_add_const_mul {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g W) :
    ⟪fderiv ℝ (∇ fun y ↦ f y + a * g y) x v, v⟫_ℝ =
      ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ + a * ⟪fderiv ℝ (∇ g) x v, v⟫_ℝ := by
  have hgrad_ev : (∇ fun y ↦ f y + a * g y) =ᶠ[𝓝 x] (fun y ↦ ∇ f y + a • ∇ g y) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have hfd := (hf.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num)
    have hgd := (hg.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num)
    have hsum : HasGradientAt (fun z ↦ f z + a * g z) (∇ f y + a • ∇ g y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
      exact hfd.hasGradientAt.hasFDerivAt.fun_add (hgd.hasGradientAt.hasFDerivAt.const_mul a)
    exact hsum.gradient
  have hfd_f : DifferentiableAt ℝ (∇ f) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt x
      ((hf.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))).differentiableAt
      one_ne_zero
  have hfd_g : DifferentiableAt ℝ (∇ g) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt x
      ((hg.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))).differentiableAt
      one_ne_zero
  have hfd_add : fderiv ℝ (fun y ↦ ∇ f y + a • ∇ g y) x =
      fderiv ℝ (∇ f) x + a • fderiv ℝ (∇ g) x :=
    (hfd_f.hasFDerivAt.fun_add (hfd_g.hasFDerivAt.const_smul a)).fderiv
  rw [hgrad_ev.fderiv_eq, hfd_add, add_apply, smul_apply,
    inner_add_left, real_inner_smul_left]

/-- Uniform lower and upper barriers `φ + A ρ ≤ u ≤ φ - B ρ`, global `L∞` bound, global gradient
bound `‖∇ u‖ ≤ L₀`, and global Lipschitz bound on `closure Ω`. -/
theorem global_barriers_and_gradient_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c D_Ω M₁ Lam Mφ : ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hc : 0 < c) (hD_Ω : 0 < D_Ω) (hM₁ : 0 < M₁) (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁) :
    ∃ A B C₀ L₀ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < C₀ ∧ 0 < L₀ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ closure Ω, φ x + A * ρ x ≤ u x ∧ u x ≤ φ x - B * ρ x) ∧
        (∀ x ∈ closure Ω, |u x| ≤ C₀) ∧
        (∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀) ∧
        (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ L₀ * ‖x - y‖) := by
  let A : ℝ := (Mφ + Lam ^ (1 / (n : ℝ))) / c
  let B : ℝ := Mφ / c
  let L₀ : ℝ := Mφ + A * M₁
  let C₀ : ℝ := Mφ + (A + B) * (M₁ * D_Ω) + 1
  have hLam_rpow : 0 < Lam ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hLam _
  have hA : 0 < A := div_pos (by linarith) hc
  have hB : 0 ≤ B := div_nonneg hMφ hc.le
  have hL₀ : 0 < L₀ := by positivity
  have hC₀ : 0 < C₀ := by positivity
  -- Global Lipschitz and supremum bound for `ρ` on `closure Ω`.
  have hρ_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ M₁ * ‖x - y‖ := fun x hx y hy ↦ by
    have hdiff : ∀ z ∈ closure Ω, DifferentiableAt ℝ ρ z := fun z hz ↦
      (hρ2.contDiffAt (hW.mem_nhds (hclW hz))).differentiableAt (by norm_num)
    have hbd : ∀ z ∈ closure Ω, ‖fderiv ℝ ρ z‖ ≤ M₁ := fun z hz ↦ by
      have h1 : ‖fderiv ℝ ρ z‖ = ‖∇ ρ z‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [h1]; exact hgrad_le z hz
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hconv.closure hy hx
  have hρ_abs : ∀ x ∈ closure Ω, |ρ x| ≤ M₁ * D_Ω := fun x hx ↦ by
    obtain ⟨z₀, hz₀⟩ := frontier_nonempty_of_bounded_open_nonempty hn hopen hbdd hne
    have h0 := hρ_lip x hx z₀ (frontier_subset_closure hz₀)
    rw [(hfr z₀ hz₀).1, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (hdiam x hx z₀ (frontier_subset_closure hz₀)) hM₁.le)
  refine ⟨A, B, C₀, L₀, hA, hB, hC₀, hL₀,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hφ_cd2 : ContDiffOn ℝ 2 φ Ω := hφ_cd.of_le (by norm_num)
  have hρ_cd2Ω : ContDiffOn ℝ 2 ρ Ω := hρ2.mono (subset_closure.trans hclW)
  have hρ_cont_cl : ContinuousOn ρ (closure Ω) :=
    (hρ2.continuousOn).mono hclW
  have hφ_abs_cl : ∀ x ∈ closure Ω, |φ x| ≤ Mφ :=
    (exists_boundary_taylor_data_of_contDiffOn_three hopen hne hconv hMφ hφ_c hφ_cd hφ_b).1
  have hφ_lip_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ x - φ y| ≤ Mφ * ‖x - y‖ := by
    have hΩ : ∀ x ∈ Ω, ∀ y ∈ Ω, |φ x - φ y| ≤ Mφ * ‖x - y‖ := fun x hx y hy ↦ by
      have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ φ z := fun z hz ↦
        (hφ_cd2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
      have hbd : ∀ z ∈ Ω, ‖fderiv ℝ φ z‖ ≤ Mφ := fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one]; exact hφ_b 1 (by norm_num) z hz
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hconv hy hx
    intro x hx y hy
    obtain ⟨sx, hsxΩ, hsx⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨sy, hsyΩ, hsy⟩ := mem_closure_iff_seq_limit.mp hy
    have hsx' : Tendsto sx atTop (𝓝[closure Ω] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx
        (Eventually.of_forall fun k ↦ subset_closure (hsxΩ k))
    have hsy' : Tendsto sy atTop (𝓝[closure Ω] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy
        (Eventually.of_forall fun k ↦ subset_closure (hsyΩ k))
    have hlhs : Tendsto (fun k ↦ |φ (sx k) - φ (sy k)|) atTop (𝓝 |φ x - φ y|) :=
      (((hφ_c x hx).tendsto.comp hsx').sub ((hφ_c y hy).tendsto.comp hsy')).abs
    have hrhs : Tendsto (fun k ↦ Mφ * ‖sx k - sy k‖) atTop (𝓝 (Mφ * ‖x - y‖)) :=
      tendsto_const_nhds.mul ((hsx.sub hsy).norm)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hΩ _ (hsxΩ k) _ (hsyΩ k))
  -- Lower barrier `wLow = φ + A ρ`.
  let wLow : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x + A * ρ x
  have hwLow_cd : ContDiffOn ℝ 2 wLow Ω := hφ_cd2.add (contDiffOn_const.mul hρ_cd2Ω)
  have hwLow_cont : ContinuousOn wLow (closure Ω) := hφ_c.add (continuousOn_const.mul hρ_cont_cl)
  have hwLow_hess : ∀ x ∈ Ω, ∀ v,
      Lam ^ (1 / (n : ℝ)) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ wLow) x v, v⟫_ℝ := fun x hx v ↦ by
    rw [inner_fderiv_gradient_add_const_mul hopen hx hφ_cd2 hρ_cd2Ω]
    have hφ2 : |⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ| ≤ Mφ * ‖v‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ φ) x v) v
      have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ φ) x) v
      have h3 : ‖fderiv ℝ (∇ φ) x‖ ≤ Mφ := by
        rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two]; exact hφ_b 2 (by norm_num) x hx
      have h4 : ‖fderiv ℝ (∇ φ) x v‖ ≤ Mφ * ‖v‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
      exact h1.trans (by nlinarith [norm_nonneg v])
    have hρ_lb := hhess x (hclW (subset_closure hx)) v
    have hAc : A * c = Mφ + Lam ^ (1 / (n : ℝ)) := div_mul_cancel₀ _ hc.ne'
    have hlow : -Mφ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ := by linarith [(abs_le.mp hφ2).1]
    have hmul : A * (c * ‖v‖ ^ 2) ≤ A * ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hρ_lb hA.le
    nlinarith [sq_nonneg ‖v‖]
  have hwLow_conv : ConvexOn ℝ Ω wLow :=
    convexOn_of_contDiffOn_two_inner_nonneg hopen hconv hwLow_cd fun x hx v ↦
      (mul_nonneg hLam_rpow.le (sq_nonneg ‖v‖)).trans (hwLow_hess x hx v)
  have hwLow_det : ∀ x ∈ Ω, Lam ≤ (fderiv ℝ (∇ wLow) x).det := fun x hx ↦ by
    have hsymm : ∀ v w, ⟪fderiv ℝ (∇ wLow) x v, w⟫_ℝ = ⟪fderiv ℝ (∇ wLow) x w, v⟫_ℝ := fun v w ↦ by
      have hcd : ContDiffAt ℝ 2 wLow x := hwLow_cd.contDiffAt (hopen.mem_nhds hx)
      simp only [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      exact hcd.isSymmSndFDerivAt (by norm_num) v w
    have hpow := pow_le_det_of_forall_inner_ge (fderiv ℝ (∇ wLow) x) hLam_rpow.le hsymm
      (hwLow_hess x hx)
    have hrpow_eq : (Lam ^ (1 / (n : ℝ))) ^ n = Lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLam.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    rwa [hrpow_eq] at hpow
  have hlower : ∀ x ∈ closure Ω, φ x + A * ρ x ≤ u x :=
    le_of_det_le_of_le_frontier hn hopen hbdd hu_conv hwLow_conv hu_c hwLow_cont hu_cd hwLow_cd
      (fun x hx ↦ (hdet x hx).trans (hwLow_det x hx))
      (fun x hx ↦ by simp [(hfr x hx).1, hbdry hx])
  -- Upper barrier `w₊ = φ - B ρ`, proved by convexity of `h = u - φ + B ρ`.
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x - φ x) + B * ρ x
  have hh_cd : ContDiffOn ℝ 2 h Ω := (hu_cd.sub hφ_cd2).add (contDiffOn_const.mul hρ_cd2Ω)
  have hh_cont : ContinuousOn h (closure Ω) :=
    (hu_c.sub hφ_c).add (continuousOn_const.mul hρ_cont_cl)
  have hh_conv : ConvexOn ℝ Ω h := by
    refine convexOn_of_contDiffOn_two_inner_nonneg hopen hconv hh_cd fun x hx v ↦ ?_
    rw [inner_fderiv_gradient_add_const_mul hopen hx (hu_cd.sub hφ_cd2) hρ_cd2Ω]
    have hsub_eq : ⟪fderiv ℝ (∇ fun y ↦ u y - φ y) x v, v⟫_ℝ =
        ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ - ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ := by
      have heq : (fun y ↦ u y - φ y) = (fun y ↦ u y + (-1 : ℝ) * φ y) := by
        funext y; ring
      rw [heq, inner_fderiv_gradient_add_const_mul hopen hx hu_cd hφ_cd2]; ring
    rw [hsub_eq]
    have hu_psd : 0 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ := by
      -- Convexity of `u` gives `0 ≤ ⟪D²u v, v⟫` via 2nd-order Taylor along `x ± t v`.
      have hcd : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hopen.mem_nhds hx)
      by_contra hneg_ge
      have hneg : ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ < 0 := lt_of_not_ge hneg_ge
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hv_ne : v ≠ 0 := by intro hv0; rw [hv0, map_zero, inner_zero_left] at hneg; linarith
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hcont_q : ContinuousAt (fun z ↦ ⟪fderiv ℝ (∇ u) z v, v⟫_ℝ) x := by
        have hhd : ContinuousAt (fderiv ℝ (∇ u)) x :=
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
            x (hcd.fderiv_right (m := 1) (by norm_num))).fderiv_right (m := 0) le_rfl).continuousAt
        exact (((ContinuousLinearMap.apply ℝ _ v).continuous.tendsto _).comp hhd).inner
          tendsto_const_nhds
      obtain ⟨δ, hδ, hδ_neg⟩ := Metric.continuousAt_iff.mp hcont_q (|⟪fderiv ℝ (∇ u) x v, v⟫_ℝ| / 2)
        (half_pos (abs_pos.mpr hneg.ne))
      let t : ℝ := min (r / (2 * ‖v‖)) (δ / (2 * ‖v‖))
      have ht_pos : 0 < t := by positivity
      have hseg : segment ℝ x (x + t • v) ⊆ Ω := by
        intro z hz
        apply hball
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        rw [mem_ball, dist_eq_norm, show a • x + b • (x + t • v) - x = (b * t) • v by
          have : (a + b) • x = x := by rw [hab, one_smul]
          rw [smul_add, smul_smul, ← add_assoc, ← add_smul, this, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hb1 : b ≤ 1 := by linarith
        have h1 : t * ‖v‖ ≤ r / 2 := by
          have := mul_le_mul_of_nonneg_right (min_le_left (r / (2 * ‖v‖)) (δ / (2 * ‖v‖))) hv_pos.le
          have hc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
          linarith
        nlinarith
      obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hopen hu_cd hseg
      have hξ_dist : dist ξ x < δ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξ
        rw [dist_eq_norm, show a • x + b • (x + t • v) - x = (b * t) • v by
          have : (a + b) • x = x := by rw [hab, one_smul]
          rw [smul_add, smul_smul, ← add_assoc, ← add_smul, this, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hb1 : b ≤ 1 := by linarith
        have h1 : t * ‖v‖ ≤ δ / 2 := by
          have hmin : t ≤ δ / (2 * ‖v‖) := min_le_right _ _
          have := mul_le_mul_of_nonneg_right hmin hv_pos.le
          have hc : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
          linarith
        nlinarith
      have hξ_neg : ⟪fderiv ℝ (∇ u) ξ v, v⟫_ℝ < 0 := by
        have hdiff := hδ_neg hξ_dist
        rw [Real.dist_eq, abs_lt] at hdiff
        rw [abs_of_neg hneg] at hdiff
        linarith
      have hsupp := le_of_convexOn_continuousOn_gradient hu_conv hu_c hx
        (hcd.differentiableAt (by norm_num))
        (subset_closure (hseg (right_mem_segment ℝ x (x + t • v))))
      have hsub_tv : (x + t • v) - x = t • v := add_sub_cancel_left x (t • v)
      rw [hsub_tv, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right] at htay
      rw [hsub_tv, real_inner_smul_right] at hsupp
      have : 0 ≤ (1 / 2) * (t * (t * ⟪fderiv ℝ (∇ u) ξ v, v⟫_ℝ)) := by linarith
      nlinarith [sq_pos_of_pos ht_pos]
    have hφ2 : ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ ≤ Mφ * ‖v‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ φ) x v) v
      have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ φ) x) v
      have h3 : ‖fderiv ℝ (∇ φ) x‖ ≤ Mφ := by
        rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two]; exact hφ_b 2 (by norm_num) x hx
      have h4 : ‖fderiv ℝ (∇ φ) x v‖ ≤ Mφ * ‖v‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
      exact (le_abs_self _).trans (h1.trans (by nlinarith [norm_nonneg v]))
    have hρ_lb := hhess x (hclW (subset_closure hx)) v
    have hBc : B * c = Mφ := div_mul_cancel₀ _ hc.ne'
    have hmul : B * (c * ‖v‖ ^ 2) ≤ B * ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hρ_lb hB
    nlinarith [sq_nonneg ‖v‖]
  have hupper : ∀ x ∈ closure Ω, u x ≤ φ x - B * ρ x := fun x hx ↦ by
    have hle := convexOn_le_zero_of_le_zero_frontier hn hopen hbdd hh_conv hh_cont
      (fun z hz ↦ by simp [h, (hfr z hz).1, hbdry hz]) x hx
    dsimp only [h] at hle
    linarith
  -- Global `L∞` bound.
  have hu_abs : ∀ x ∈ closure Ω, |u x| ≤ C₀ := fun x hx ↦ by
    have hlow := hlower x hx
    have hup := hupper x hx
    have hφx := hφ_abs_cl x hx
    have hρx := hρ_abs x hx
    rw [abs_le] at hφx hρx ⊢
    constructor <;> nlinarith
  -- Global gradient bound `‖∇ u x‖ ≤ L₀` via shooting a ray in direction `∇ u x`.
  have hu_grad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀ := fun x hx ↦ by
    by_cases hg0 : ∇ u x = 0
    · rw [hg0, norm_zero]; exact hL₀.le
    have hg_pos : 0 < ‖∇ u x‖ := norm_pos_iff.mpr hg0
    let v : EuclideanSpace ℝ (Fin n) := ‖∇ u x‖⁻¹ • ∇ u x
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hg_pos.ne']
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
    obtain ⟨t, ht_pos, _, hfr_z⟩ := ma_ray_exit_frontier hopen hbdd hx hv_ne
    let z : EuclideanSpace ℝ (Fin n) := x + t • v
    have hsupp := le_of_convexOn_continuousOn_gradient hu_conv hu_c hx
      ((hu_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num))
      (frontier_subset_closure hfr_z)
    have hzx : z - x = t • v := add_sub_cancel_left x (t • v)
    have hinn : ⟪∇ u x, z - x⟫_ℝ = t * ‖∇ u x‖ := by
      rw [hzx, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    have huz : u z = φ z := hbdry hfr_z
    have hux_lb : φ x + A * ρ x ≤ u x := hlower x (subset_closure hx)
    have hρz : ρ z = 0 := (hfr z hfr_z).1
    have hznorm : ‖z - x‖ = t := by
      rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one]
    have hφ_diff : φ z - φ x ≤ Mφ * t := by
      have := hφ_lip_cl z (frontier_subset_closure hfr_z) x (subset_closure hx)
      rw [hznorm] at this
      exact (le_abs_self _).trans this
    have hρ_diff : ρ z - ρ x ≤ M₁ * t := by
      have := hρ_lip z (frontier_subset_closure hfr_z) x (subset_closure hx)
      rw [hznorm] at this
      exact (le_abs_self _).trans this
    have ht_mul : t * ‖∇ u x‖ ≤ t * L₀ := by
      dsimp only [L₀]
      nlinarith
    exact le_of_mul_le_mul_left ht_mul ht_pos
  -- Global Lipschitz bound on `closure Ω`.
  have hu_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ L₀ * ‖x - y‖ := by
    have hΩ : ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ L₀ * ‖x - y‖ := fun x hx y hy ↦ by
      have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ u z := fun z hz ↦
        (hu_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
      have hbd : ∀ z ∈ Ω, ‖fderiv ℝ u z‖ ≤ L₀ := fun z hz ↦ by
        rw [show ‖fderiv ℝ u z‖ = ‖∇ u z‖ by rw [gradient, LinearIsometryEquiv.norm_map]]
        exact hu_grad z hz
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hconv hy hx
    intro x hx y hy
    obtain ⟨sx, hsxΩ, hsx⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨sy, hsyΩ, hsy⟩ := mem_closure_iff_seq_limit.mp hy
    have hsx' : Tendsto sx atTop (𝓝[closure Ω] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx
        (Eventually.of_forall fun k ↦ subset_closure (hsxΩ k))
    have hsy' : Tendsto sy atTop (𝓝[closure Ω] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy
        (Eventually.of_forall fun k ↦ subset_closure (hsyΩ k))
    have hlhs : Tendsto (fun k ↦ |u (sx k) - u (sy k)|) atTop (𝓝 |u x - u y|) :=
      (((hu_c x hx).tendsto.comp hsx').sub ((hu_c y hy).tendsto.comp hsy')).abs
    have hrhs : Tendsto (fun k ↦ L₀ * ‖sx k - sy k‖) atTop (𝓝 (L₀ * ‖x - y‖)) :=
      tendsto_const_nhds.mul ((hsx.sub hsy).norm)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hΩ _ (hsxΩ k) _ (hsyΩ k))
  exact ⟨fun x hx ↦ ⟨hlower x hx, hupper x hx⟩, hu_abs, hu_grad, hu_lip⟩

/-! ### Complete 1D global `C^{1,α}` estimate (`n = 1`) -/

/-- Complete global `C^{1,1/2}` estimate in dimension `n = 1`. -/
theorem mongeAmpere_global_c1alpha_dim_one {Ω W : Set (EuclideanSpace ℝ (Fin 1))}
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} {c lam Lam Mφ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin 1) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧ HolderOnWith C₁.toNNReal α₀ (∇ u) Ω := by
  obtain ⟨δ_W, D_Ω, m_ρ, M₁, M₂, M₃, hδ_W, hD_Ω, _, hM₁, _, _, _, hdiam, _, hderiv⟩ :=
    exists_domain_bounds zero_lt_one hopen hbdd hne hW hclW hρ3 hfr
  obtain ⟨A, B, C₀, L₀, _, _, hC₀, hL₀, hGlob⟩ :=
    global_barriers_and_gradient_bound zero_lt_one hopen hbdd hne hconv hW hclW
      (hρ3.of_le (by norm_num)) hc hD_Ω hM₁ (lt_of_lt_of_le hlam hlamLam) hMφ
      hfr hhess hdiam (fun x hx ↦ (hderiv x hx x (mem_closedBall_self hδ_W.le)).1)
  let α₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  let C₁ : ℝ := max (max C₀ L₀) (Lam * D_Ω ^ (1 / 2 : ℝ) + 1)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨α₀, C₁, by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2),
    by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), hC₁,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  obtain ⟨_, hu_abs, hu_grad, _⟩ := hGlob hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2)
    hφ_c hφ_cd hφ_b hbdry
  have hC₀_le : C₀ ≤ C₁ := (le_max_left C₀ L₀).trans (le_max_left _ _)
  have hL₀_le : L₀ ≤ C₁ := (le_max_right C₀ L₀).trans (le_max_left _ _)
  refine ⟨fun x hx ↦ ⟨(hu_abs x (subset_closure hx)).trans hC₀_le, (hu_grad x hx).trans hL₀_le⟩, ?_⟩
  -- In dimension 1, `‖fderiv ℝ (∇ u) x‖ = |(fderiv ℝ (∇ u) x).det| ≤ Lam`.
  have hnorm_det : ∀ x ∈ Ω, ‖fderiv ℝ (∇ u) x‖ ≤ Lam := fun x hx ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hdet_eq : (fderiv ℝ (∇ u) x).det = (fderiv ℝ (∇ u) x e₀) 0 := by
      let b := EuclideanSpace.basisFun (Fin 1) ℝ
      change LinearMap.det (fderiv ℝ (∇ u) x).toLinearMap = _
      rw [← LinearMap.det_toMatrix b.toBasis]
      simp [LinearMap.toMatrix_apply, b, e₀]
    refine ContinuousLinearMap.opNorm_le_bound _ hLam.le fun v ↦ ?_
    have hv_eq : v = v 0 • e₀ := by ext i; fin_cases i; simp [e₀]
    have hnv : ‖v‖ = |v 0| := by
      conv_lhs => rw [hv_eq]
      rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    have hAv : fderiv ℝ (∇ u) x v = (v 0 * (fderiv ℝ (∇ u) x e₀) 0) • e₀ := by
      conv_lhs => rw [hv_eq]
      rw [map_smul]
      ext i; fin_cases i; simp [e₀]
    rw [hAv, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_mul, ← hdet_eq, hnv,
      abs_of_nonneg ((hlam.le).trans (hdet x hx).1), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdet x hx).2 (abs_nonneg _)
  have hLip : LipschitzOnWith Lam.toNNReal (∇ u) Ω :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ by
        have hcd := hu_cd.contDiffAt (hopen.mem_nhds hx)
        have h1 : ContDiff ℝ 1
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.contDiff
        exact (h1.comp_contDiffAt x (hcd.fderiv_right (m := 1) (by norm_num))).differentiableAt
          one_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hnorm_det x hx).trans (Real.le_coe_toNNReal Lam))
      hconv
  have hHol := hLip.holderOnWith.of_le (D := D_Ω.toNNReal) (fun x hx y hy ↦ by
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hdiam x (subset_closure hx) y (subset_closure hy)).trans
      (Real.le_coe_toNNReal D_Ω))) (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1) : α₀ ≤ 1)
  refine hHol.mono_const ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow,
    Real.coe_toNNReal Lam hLam.le,
    Real.coe_toNNReal D_Ω hD_Ω.le, Real.coe_toNNReal C₁ hC₁.le]
  have hsub : ((1 : ℝ≥0) : ℝ) - (α₀ : ℝ) = 1 / 2 := by
    rw [NNReal.coe_one]; change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
  rw [hsub]
  exact le_trans (by linarith) (le_max_right (max C₀ L₀) _)

end TauCeti.PDE
