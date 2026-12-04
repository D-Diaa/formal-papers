module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv

/-!
# Smooth Strictly Convex Inner Exhaustion of Bounded Convex Domains

This file establishes the geometric preliminaries for the Cheng–Yau exhaustion reduction on
bounded nonempty open convex domains `Ω ⊆ EuclideanSpace ℝ (Fin n)`:

1. Translation invariance of `IsChengYauPotential` (`TauCeti.isChengYauPotential_comp_sub_right`).
2. Positive semidefiniteness of the Hessian of any smooth globally convex function
   (`TauCeti.inner_fderiv_gradient_nonneg_of_convexOn`).
3. Smooth convex mollification of the Minkowski gauge `gauge Ω` via a normalized `ContDiffBump`
   convolution kernel (`TauCeti.mollifyGauge`), with uniform approximation bounds.
4. Construction of a strictly increasing inner exhaustion `D : ℕ → SmoothStrictlyConvexDomain n`
   with `closure (D k).domain ⊆ (D (k + 1)).domain ⊆ Ω` and `⋃ k, (D k).domain = Ω`
   (`TauCeti.exists_smoothStrictlyConvexDomain_exhaustion`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Gradient InnerProductSpace NNReal Pointwise Real

namespace TauCeti

section TranslationInvariance

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma hasFDerivAt_sub_const_id (a x : E) :
    HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) a x)
  rwa [sub_zero] at h

/-- Translation invariance of `IsChengYauPotential`: if `u` is a classical Cheng–Yau potential on
the shifted domain `(· + a) ⁻¹' Ω`, then `x ↦ u (x - a)` is a classical Cheng–Yau potential on
`Ω`. -/
theorem isChengYauPotential_comp_sub_right {Ω : Set E} (hΩ : IsOpen Ω) (a : E)
    {u : E → ℝ} (hu : IsChengYauPotential ((fun x ↦ x + a) ⁻¹' Ω) u) :
    IsChengYauPotential Ω (fun x ↦ u (x - a)) := by
  let Ω' : Set E := (fun x ↦ x + a) ⁻¹' Ω
  let e : E ≃ₜ E := Homeomorph.addRight (-a)
  have he_apply : ∀ x : E, e x = x - a := fun x ↦ (sub_eq_add_neg x a).symm
  have he_image : e '' Ω = Ω' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Ω', he_apply, sub_add_cancel] using hx
    · intro hy
      refine ⟨y + a, hy, ?_⟩
      simp [he_apply]
  have hmaps_cl : MapsTo (fun x : E ↦ x - a) (closure Ω) (closure Ω') := fun x hx ↦ by
    have h1 : e x ∈ e '' closure Ω := mem_image_of_mem e hx
    rw [e.image_closure, he_image] at h1
    simpa [he_apply] using h1
  have hmaps_fr : MapsTo (fun x : E ↦ x - a) (frontier Ω) (frontier Ω') := fun x hx ↦ by
    have h1 : e x ∈ e '' frontier Ω := mem_image_of_mem e hx
    rw [e.image_frontier, he_image] at h1
    simpa [he_apply] using h1
  have hmaps_open : MapsTo (fun x : E ↦ x - a) Ω Ω' := fun x hx ↦ by
    simpa [Ω', sub_add_cancel] using hx
  have hΩ'_open : IsOpen Ω' := hΩ.preimage (continuous_id.add continuous_const)
  have hgrad_eq : ∀ x ∈ Ω, ∇ (fun y ↦ u (y - a)) x = ∇ u (x - a) := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ u (x - a) :=
      (hu.contDiffOn.contDiffAt (hΩ'_open.mem_nhds (hmaps_open hx))).differentiableAt (by simp)
    have hcomp := hdiff.hasFDerivAt.comp x (hasFDerivAt_sub_const_id a x)
    have hfd : fderiv ℝ (fun y ↦ u (y - a)) x = fderiv ℝ u (x - a) := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
    simp [gradient, hfd]
  have hhess_eq : ∀ x ∈ Ω,
      fderiv ℝ (∇ (fun y ↦ u (y - a))) x = fderiv ℝ (∇ u) (x - a) := by
    intro x hx
    have hev : ∇ (fun y ↦ u (y - a)) =ᶠ[𝓝 x] fun y ↦ ∇ u (y - a) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hgrad_eq y hy
    have hdiff_grad : DifferentiableAt ℝ (∇ u) (x - a) :=
      ((hu.contDiffOn_gradient hΩ'_open).contDiffAt
        (hΩ'_open.mem_nhds (hmaps_open hx))).differentiableAt (by simp)
    have hcomp := hdiff_grad.hasFDerivAt.comp x (hasFDerivAt_sub_const_id a x)
    rw [hev.fderiv_eq]
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
  refine
    { continuousOn := hu.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        hmaps_cl
      contDiffOn := hu.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps_open
      neg_on := fun x hx ↦ hu.neg_on (x - a) (hmaps_open hx)
      zero_on_frontier := fun x hx ↦ hu.zero_on_frontier (x - a) (hmaps_fr hx)
      posDef_hessian := fun x hx v hv ↦ by
        rw [hhess_eq x hx]
        exact hu.posDef_hessian (x - a) (hmaps_open hx) v hv
      pde := fun x hx ↦ by
        rw [hhess_eq x hx]
        exact hu.pde (x - a) (hmaps_open hx) }

end TranslationInvariance

section ConvexHessian

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The Hessian of any smooth globally convex function on `ℝⁿ` is positive semidefinite
everywhere. -/
theorem inner_fderiv_gradient_nonneg_of_convexOn {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hconv : ConvexOn ℝ Set.univ f) (x v : E) :
    0 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hcomb : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc x + (a * s + b * t) • v
          = (a + b) • x + (a * s + b * t) • v := by rw [hab, one_smul]
        _ = a • (x + s • v) + b • (x + t • v) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]
            abel
    simpa only [φ, smul_eq_mul, hcomb] using
      hconv.2 (mem_univ (x + s • v)) (mem_univ (x + t • v)) ha hb hab
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ1 : ∀ t : ℝ, HasDerivAt φ ⟪∇ f (x + t • v), v⟫_ℝ t := fun t ↦ by
    have hfd : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have hc := hfd.comp_hasDerivAt t (hline t)
    rwa [← inner_gradient_left] at hc
  have hgrad_cd : ContDiff ℝ ∞ (∇ f) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have hφ2 : HasDerivAt (deriv φ) ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ 0 := by
    have heq : deriv φ = fun t ↦ ⟪v, ∇ f (x + t • v)⟫_ℝ :=
      funext fun t ↦ by rw [(hφ1 t).deriv, real_inner_comm]
    rw [heq]
    have h0 : x + (0 : ℝ) • v = x := by simp
    have hgd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) (x + (0 : ℝ) • v) := by
      rw [h0]
      exact (hgrad_cd.differentiable (by simp) x).hasFDerivAt
    let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E v
    have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 (hgd.comp_hasDerivAt 0 (hline 0))
    simpa [L, Function.comp_def, real_inner_comm] using hcomp
  have hmono : MonotoneOn (deriv φ) Set.univ :=
    hφ_conv.monotoneOn_deriv fun t _ ↦ (hφ1 t).differentiableAt
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[>] 0)
      (𝓝 ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hφ2
    have h' : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[≠] 0)
        (𝓝 ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ) := by
      simpa [slope_def_field, div_eq_inv_mul] using h
    exact h'.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono (mem_univ 0) (mem_univ t) ht.le))

private lemma hasGradientAt_mul_norm_sq (δ : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ δ * ‖y‖ ^ 2) ((2 * δ) • x) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E x) x := by
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    refine hi.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      id_eq, smul_eq_mul, real_inner_comm]
    ring
  have hfn : (fun y : E ↦ δ * ‖y‖ ^ 2) = fun y ↦ δ * ⟪y, y⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hasGradientAt_iff_hasFDerivAt, hfn]
  refine (h1.const_mul δ).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_apply, smul_eq_mul]
  ring

end ConvexHessian

section GaugeMollification

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Smooth mollification of the Minkowski gauge `gauge Ω` at scale `ε > 0` using a normalized
`ContDiffBump` kernel supported in `ball 0 ε`. -/
def mollifyGauge (Ω : Set E) (ε : ℝ) (hε : 0 < ε) : E → ℝ :=
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gauge Ω

@[simp]
lemma mollifyGauge_apply (Ω : Set E) (ε : ℝ) (hε : 0 < ε) (x : E) :
    mollifyGauge Ω ε hε x =
      ∫ z, (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E)).normed
        (volume : Measure E) z * gauge Ω (x - z) := rfl

lemma convexOn_gauge_of_convex {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) : ConvexOn ℝ Set.univ (gauge Ω) := by
  have hAbs : Absorbent ℝ Ω := absorbent_nhds_zero (hΩ_open.mem_nhds h0)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge Ω (a • x + b • y)
      ≤ gauge Ω (a • x) + gauge Ω (b • y) := gauge_add_le hΩ_conv hAbs _ _
    _ = a * gauge Ω x + b * gauge Ω y := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

lemma contDiff_mollifyGauge {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollifyGauge Ω ε hε) := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hcont : Continuous (gauge Ω) := continuous_gauge hΩ_conv (hΩ_open.mem_nhds h0)
  exact (φ.hasCompactSupport_normed (μ := (volume : Measure E))).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hcont.locallyIntegrable

lemma convexOn_mollifyGauge {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (mollifyGauge Ω ε hε) := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hcont : Continuous (gauge Ω) := continuous_gauge hΩ_conv (hΩ_open.mem_nhds h0)
  have hconv : ConvexOn ℝ Set.univ (gauge Ω) := convexOn_gauge_of_convex hΩ_open h0 hΩ_conv
  have hsupp : HasCompactSupport (φ.normed (volume : Measure E)) :=
    φ.hasCompactSupport_normed (μ := (volume : Measure E))
  have hint : ∀ w : E, Integrable (fun z : E ↦ φ.normed volume z * gauge Ω (w - z)) volume :=
    fun w ↦
      (φ.continuous_normed.mul
        (hcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hsupp.mul_right
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [mollifyGauge_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint x).const_mul a)
    ((hint y).const_mul b)]
  refine integral_mono (hint (a • x + b • y))
    (((hint x).const_mul a).add ((hint y).const_mul b)) fun z ↦ ?_
  have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z
        = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hcv := hconv.2 (mem_univ (x - z)) (mem_univ (y - z)) ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [hsub]
  have hφ_nn : 0 ≤ φ.normed volume z := φ.nonneg_normed z
  have hmul := mul_le_mul_of_nonneg_left hcv hφ_nn
  linarith

lemma abs_mollifyGauge_sub_gauge_le {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) {r : ℝ} (hr : 0 < r) (hball : ball (0 : E) r ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    |mollifyGauge Ω ε hε x - gauge Ω x| ≤ r⁻¹ * ε := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hcont : Continuous (gauge Ω) := continuous_gauge hΩ_conv (hΩ_open.mem_nhds h0)
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hrNN : (0 : ℝ≥0) < rNN := by exact_mod_cast hr
  have hLip : LipschitzWith rNN⁻¹ (gauge Ω) := hΩ_conv.lipschitzWith_gauge hrNN hball
  have hdist := φ.dist_normed_convolution_le (μ := (volume : Measure E)) (x₀ := x)
    (ε := r⁻¹ * ε) hcont.aestronglyMeasurable fun y hy ↦ by
      have hlt : dist y x < ε := by simpa [φ, Metric.mem_ball] using hy
      have h1 := hLip.dist_le_mul y x
      have hcoe : ((rNN⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := by rw [NNReal.coe_inv]; rfl
      rw [hcoe] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hr).le)
  simpa [mollifyGauge, φ, Real.dist_eq] using hdist

end GaugeMollification

section DomainExhaustion

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Smooth strictly convex inner exhaustion of a bounded open convex domain.**
For any bounded open convex set `Ω ⊆ ℝⁿ` containing `0`, there exists a sequence of bounded
smooth strictly convex domains `D : ℕ → SmoothStrictlyConvexDomain n` such that:
1. `(D k).domain ⊆ Ω` for all `k`,
2. `closure (D k).domain ⊆ (D (k + 1)).domain` for all `k`,
3. `{x | gauge Ω x < 1 - 1 / ((k : ℝ) + 2)} ⊆ (D k).domain` for all `k`, and
4. `⋃ k, (D k).domain = Ω`. -/
theorem exists_smoothStrictlyConvexDomain_exhaustion
    {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ D : ℕ → SmoothStrictlyConvexDomain n,
      (∀ k : ℕ, (D k).domain ⊆ Ω) ∧
      (∀ k : ℕ, closure (D k).domain ⊆ (D (k + 1)).domain) ∧
      (∀ k : ℕ, {x | gauge Ω x < 1 - 1 / ((k : ℝ) + 2)} ⊆ (D k).domain) ∧
      (⋃ k : ℕ, (D k).domain = Ω) := by
  obtain ⟨r_in, hr_in, hball_in⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
  let R_out : ℝ := max R₀ 1
  have hR_out : 0 < R_out := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hball_out : Ω ⊆ ball (0 : E) R_out :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  have hgauge_open : {x : E | gauge Ω x < 1} = Ω :=
    setOfPred_gauge_lt_one_eq_self_of_isOpen hΩ_conv h0 hΩ_open
  let s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [s]; linarith
  have hs_lt_one : ∀ k : ℕ, s k < 1 := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    dsimp only [s]; linarith
  have hs_strict : ∀ k : ℕ, s k < s (k + 1) := fun k ↦ by
    have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : (k : ℝ) + 2 < ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    have hdiv : 1 / (((k + 1 : ℕ) : ℝ) + 2) < 1 / ((k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt h1 h2
    dsimp only [s]; linarith
  let gap : ℕ → ℝ := fun k ↦ (s (k + 1) - s k) / 4
  have hgap_pos : ∀ k : ℕ, 0 < gap k := fun k ↦ by
    dsimp only [gap]; linarith [hs_strict k]
  let ε : ℕ → ℝ := fun k ↦ r_in * gap k
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ mul_pos hr_in (hgap_pos k)
  let δ : ℕ → ℝ := fun k ↦ gap k / R_out ^ 2
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos (hgap_pos k) (sq_pos_of_pos hR_out)
  let ρ : ℕ → E → ℝ := fun k x ↦
    mollifyGauge Ω (ε k) (hε_pos k) x + δ k * ‖x‖ ^ 2 - (s k + 2 * gap k)
  have hρ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (ρ k) := fun k ↦ by
    have hnorm : ContDiff ℝ ∞ (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact ((contDiff_mollifyGauge hΩ_open h0 hΩ_conv (hε_pos k)).add
      (contDiff_const.mul hnorm)).sub contDiff_const
  have hρ_strict : ∀ (k : ℕ) (x v : E),
      (2 * δ k) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ (ρ k)) x v, v⟫_ℝ := by
    intro k x v
    let g := mollifyGauge Ω (ε k) (hε_pos k)
    have hg_cd : ContDiff ℝ ∞ g := contDiff_mollifyGauge hΩ_open h0 hΩ_conv (hε_pos k)
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_mollifyGauge hΩ_open h0 hΩ_conv (hε_pos k)
    have hgrad_ρ : ∇ (ρ k) = fun y ↦ ∇ g y + (2 * δ k) • y := by
      funext y
      have h1 : HasGradientAt g (∇ g y) y :=
        (hg_cd.differentiable (by simp) y).hasGradientAt
      have h2 : HasGradientAt (fun z : E ↦ δ k * ‖z‖ ^ 2) ((2 * δ k) • y) y :=
        hasGradientAt_mul_norm_sq (δ k) y
      have h3 : HasGradientAt (fun _ : E ↦ s k + 2 * gap k) 0 y := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]
        exact hasFDerivAt_const _ y
      have htot : HasGradientAt (ρ k) (∇ g y + (2 * δ k) • y - 0) y := by
        rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_add]
        exact (h1.hasFDerivAt.add h2.hasFDerivAt).sub h3.hasFDerivAt
      simpa only [sub_zero] using htot.gradient
    have hfd_grad : fderiv ℝ (∇ (ρ k)) x =
        fderiv ℝ (∇ g) x + (2 * δ k) • ContinuousLinearMap.id ℝ E := by
      rw [hgrad_ρ]
      have hgd : DifferentiableAt ℝ (∇ g) x :=
        (((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
          (hg_cd.fderiv_right (m := ∞) (by simp))).differentiable (by simp) x)
      have hlin : HasFDerivAt (fun y : E ↦ (2 * δ k) • y)
          ((2 * δ k) • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (2 * δ k)
      exact (hgd.hasFDerivAt.add hlin).fderiv
    rw [hfd_grad, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [inner_fderiv_gradient_nonneg_of_convexOn hg_cd hg_conv x v]
  have hsub_in : ∀ (k : ℕ) (x : E), gauge Ω x < s k → ρ k x < 0 := by
    intro k x hx
    have hxΩ : x ∈ Ω := by
      rw [← hgauge_open]
      exact hx.trans (hs_lt_one k)
    have hnorm_lt : ‖x‖ < R_out := by
      simpa [Metric.mem_ball, dist_zero_right] using hball_out hxΩ
    have hnorm_sq : δ k * ‖x‖ ^ 2 ≤ gap k := by
      have hsq : ‖x‖ ^ 2 ≤ R_out ^ 2 := by nlinarith [norm_nonneg x]
      have hmul := mul_le_mul_of_nonneg_left hsq (hδ_pos k).le
      have hrhs : δ k * R_out ^ 2 = gap k := div_mul_cancel₀ (gap k) (sq_pos_of_pos hR_out).ne'
      linarith
    have happrox := abs_mollifyGauge_sub_gauge_le hΩ_open h0 hΩ_conv hr_in hball_in (hε_pos k) x
    have hgap_eq : r_in⁻¹ * ε k = gap k := inv_mul_cancel_left₀ hr_in.ne' (gap k)
    rw [hgap_eq] at happrox
    have hμ_le : mollifyGauge Ω (ε k) (hε_pos k) x ≤ gauge Ω x + gap k := by
      linarith [(abs_le.mp happrox).2]
    dsimp only [ρ]
    linarith
  have hρ_nonempty : ∀ k : ℕ, ({x : E | ρ k x < 0}).Nonempty := fun k ↦
    ⟨0, hsub_in k 0 (by rw [gauge_zero]; exact hs_pos k)⟩
  let D : ℕ → SmoothStrictlyConvexDomain n := fun k ↦
    SmoothStrictlyConvexDomain.ofGlobalStrictConvex (ρ k) (hρ_smooth k) (hρ_nonempty k)
      (2 * δ k) (mul_pos zero_lt_two (hδ_pos k)) (hρ_strict k)
  have hD_cl_gauge : ∀ (k : ℕ), ∀ x ∈ closure (D k).domain, gauge Ω x ≤ s k + 3 * gap k := by
    intro k x hx
    rw [(D k).closure_domain_eq] at hx
    have hρ_le : ρ k x ≤ 0 := hx
    have happrox := abs_mollifyGauge_sub_gauge_le hΩ_open h0 hΩ_conv hr_in hball_in (hε_pos k) x
    have hgap_eq : r_in⁻¹ * ε k = gap k := inv_mul_cancel_left₀ hr_in.ne' (gap k)
    rw [hgap_eq] at happrox
    have hquad_nn : 0 ≤ δ k * ‖x‖ ^ 2 := mul_nonneg (hδ_pos k).le (sq_nonneg _)
    have hμ_ge : gauge Ω x - gap k ≤ mollifyGauge Ω (ε k) (hε_pos k) x := by
      linarith [(abs_le.mp happrox).1]
    dsimp only [ρ] at hρ_le
    linarith
  have hD_cl_next : ∀ k : ℕ, closure (D k).domain ⊆ (D (k + 1)).domain := fun k x hx ↦ by
    have hle := hD_cl_gauge k x hx
    have hlt : gauge Ω x < s (k + 1) := by
      dsimp only [gap] at hle
      linarith [hs_strict k]
    exact hsub_in (k + 1) x hlt
  have hD_sub_Ω : ∀ k : ℕ, (D k).domain ⊆ Ω := fun k x hx ↦ by
    have hle := hD_cl_gauge k x (subset_closure hx)
    have hlt : gauge Ω x < 1 := by
      dsimp only [gap] at hle
      linarith [hs_strict k, hs_lt_one (k + 1)]
    rw [← hgauge_open]
    exact hlt
  refine ⟨D, hD_sub_Ω, hD_cl_next, fun k x hx ↦ hsub_in k x hx, ?_⟩
  refine Subset.antisymm (iUnion_subset hD_sub_Ω) fun x hx ↦ ?_
  have hlt : gauge Ω x < 1 := by rwa [← hgauge_open] at hx
  have hpos : 0 < 1 - gauge Ω x := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - gauge Ω x))
  have hk_lt : 1 / ((k : ℝ) + 2) < 1 - gauge Ω x := by
    have h1 : 1 / (1 - gauge Ω x) < (k : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    rw [div_lt_iff₀ hpos] at h1
    linarith
  exact mem_iUnion.mpr ⟨k, hsub_in k x (by dsimp only [s]; linarith)⟩

end DomainExhaustion

end TauCeti
