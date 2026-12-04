module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.BochnerReilly
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Convex Exhaustion and Level-Set Bochner--Reilly Inequality

This module constructs an exhaustion of any nonempty bounded open convex set
$\Omega \subset \mathbb{R}^3$ by smooth bounded convex sublevel domains
$\Omega_k = \{\psi_k < 0\} \Subset \Omega$ obtained by mollifying the Minkowski gauge of $\Omega$,
and proves Grisvard's $L^2$ Hessian--Laplacian inequality
$\int_{\Omega_0} \|D(\nabla w)\|_{\mathrm{HS}}^2 \le \int_{\Omega_0} (\Delta w)^2$ for every
$w \in C^3(\mathbb{R}^3; \mathbb{R})$ vanishing on $\partial\Omega_0 = \{\psi = 0\}$ via an
interior smooth level-set cutoff $\chi_\varepsilon(\psi)$ and the pointwise Bochner--Reilly
identity without curved surface measures or curved Gauss--Green theorems.

## Main declarations

* `MeasureTheory.SmoothConvexDomain`: smooth convex sublevel domain package
  $\Omega_0 = \{\psi < 0\}$ with nondegenerate boundary gradient.
* `MeasureTheory.exists_smoothConvexDomain_exhaustion`: exhaustion of any nonempty bounded open
  convex set $\Omega \subset \mathbb{R}^3$ by `SmoothConvexDomain`s.
* `MeasureTheory.setIntegral_sq_hilbertSchmidtNorm_le_sq_laplacian_of_smoothConvexDomain`:
  Grisvard's $L^2$ Hessian--Laplacian inequality on a `SmoothConvexDomain` for $C^3$ functions
  vanishing on the boundary.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Laplacian Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

/-- A bounded open convex domain `Ω₀ ⊂ ℝ³` presented as `{x | ψ x < 0}` for a globally smooth
convex defining function `ψ` whose gradient never vanishes on `∂Ω₀ = {x | ψ x = 0}`. -/
structure SmoothConvexDomain (Ω₀ : Opens Euclid3) (ψ : Euclid3 → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  convex : ConvexOn ℝ univ ψ
  nonempty : (Ω₀ : Set Euclid3).Nonempty
  isBounded : Bornology.IsBounded (Ω₀ : Set Euclid3)
  coe_eq : (Ω₀ : Set Euclid3) = {x | ψ x < 0}
  closure_eq : closure (Ω₀ : Set Euclid3) = {x | ψ x ≤ 0}
  frontier_eq : frontier (Ω₀ : Set Euclid3) = {x | ψ x = 0}
  grad_ne_zero : ∀ x ∈ frontier (Ω₀ : Set Euclid3), ∇ ψ x ≠ 0

/-! ### Part 1: Minkowski gauge mollification and smooth convex exhaustion -/

section SmoothConvexExhaustion

private lemma convexOn_fderiv_le {ψ : Euclid3 → ℝ} (hconv : ConvexOn ℝ univ ψ)
    (hdiff : Differentiable ℝ ψ) (x y : Euclid3) :
    ψ x + ⟪∇ ψ x, y - x⟫ ≤ ψ y := by
  have hcurv : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x))) ⟪∇ ψ x, y - x⟫ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hc := HasFDerivAt.comp_hasDerivAt_of_eq 0 (hdiff x).hasGradientAt.hasFDerivAt hline
      (by simp)
    exact (hc.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hslope : Tendsto (fun t : ℝ ↦ (ψ (x + t • (y - x)) - ψ x) / t) (𝓝[>] 0)
      (𝓝 ⟪∇ ψ x, y - x⟫) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hcurv).mono_left (nhdsWithin_mono 0 hsub)
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (x + t • (y - x)) - ψ x) / t ≤ ψ y - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hc := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← hpt] at hc
    rw [div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hc
    linarith
  have hlim : ⟪∇ ψ x, y - x⟫ ≤ ψ y - ψ x := le_of_tendsto hslope hle
  linarith

private lemma gauge_lipschitz_of_ball_subset {S : Set Euclid3} (hconv : Convex ℝ S)
    {r : ℝ} (hr : 0 < r) (hball : ball (0 : Euclid3) r ⊆ S) (x y : Euclid3) :
    |gauge S x - gauge S y| ≤ ‖x - y‖ / r := by
  have habs : Absorbent ℝ S :=
    absorbent_nhds_zero (Filter.mem_of_superset (ball_mem_nhds 0 hr) hball)
  have hbound : ∀ z : Euclid3, gauge S z ≤ ‖z‖ / r := fun z ↦ by
    calc gauge S z ≤ gauge (ball (0 : Euclid3) r) z :=
          gauge_mono (absorbent_nhds_zero (ball_mem_nhds 0 hr)) hball z
      _ = ‖z‖ / r := gauge_ball hr.le z
  have h1 : gauge S x - gauge S y ≤ ‖x - y‖ / r := by
    have hadd := gauge_add_le hconv habs y (x - y)
    rw [add_sub_cancel] at hadd
    linarith [hbound (x - y)]
  have h2 : gauge S y - gauge S x ≤ ‖x - y‖ / r := by
    have hadd := gauge_add_le hconv habs x (y - x)
    rw [add_sub_cancel] at hadd
    have hb := hbound (y - x)
    rw [norm_sub_rev] at hb
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma gauge_mollify_properties {S : Set Euclid3} (hconv : Convex ℝ S)
    {r : ℝ} (hr : 0 < r) (hball : ball (0 : Euclid3) r ⊆ S) (φ : ContDiffBump (0 : Euclid3)) :
    let g : Euclid3 → ℝ := gauge S
    let gφ : Euclid3 → ℝ := (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    ContDiff ℝ ∞ gφ ∧ ConvexOn ℝ univ gφ ∧
      ∀ x : Euclid3, |gφ x - g x| ≤ φ.rOut / r := by
  intro g gφ
  have hlip : ∀ x y : Euclid3, |g x - g y| ≤ ‖x - y‖ / r :=
    gauge_lipschitz_of_ball_subset hconv hr hball
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε * r, mul_pos hε hr, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    rw [Real.dist_eq]
    exact (hlip y x).trans_lt ((div_lt_iff₀ hr).mpr hy)
  have hg_loc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
  have hsmooth : ContDiff ℝ ∞ gφ :=
    φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hg_loc
  have hconv_g : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    have habs : Absorbent ℝ S :=
      absorbent_nhds_zero (Filter.mem_of_superset (ball_mem_nhds 0 hr) hball)
    calc g (a • x + b • y) ≤ g (a • x) + g (b • y) := gauge_add_le hconv habs _ _
      _ = a • g x + b • g y := by
          simp only [g, gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul]
  have hint_prod : ∀ z : Euclid3,
      Integrable (fun t : Euclid3 ↦ φ.normed volume t * g (z - t)) := fun z ↦
    (φ.continuous_normed.mul
      (hg_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hconv_gφ : ConvexOn ℝ univ gφ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hval : ∀ z, gφ z = ∫ t, φ.normed volume t * g (z - t) := fun z ↦ rfl
    rw [hval, hval, hval, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_prod x).const_mul a) ((hint_prod y).const_mul b)]
    refine integral_mono (hint_prod (a • x + b • y))
      (((hint_prod x).const_mul a).add ((hint_prod y).const_mul b)) fun t ↦ ?_
    have hcomb : (a • x + b • y) - t = a • (x - t) + b • (y - t) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    have hc := hconv_g.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hnn : 0 ≤ φ.normed volume t := φ.nonneg_normed t
    nlinarith
  have happrox : ∀ x : Euclid3, |gφ x - g x| ≤ φ.rOut / r := fun x ↦ by
    have hval : gφ x = ∫ t, φ.normed volume t * g (x - t) := rfl
    have hgx : g x = ∫ t, φ.normed volume t * g x := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
    rw [hval, hgx, ← integral_sub (hint_prod x) (φ.integrable_normed.mul_const (g x))]
    have hnorm : |∫ t, (φ.normed volume t * g (x - t) - φ.normed volume t * g x)| ≤
        ∫ t, ‖φ.normed volume t * g (x - t) - φ.normed volume t * g x‖ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (fun t ↦ φ.normed volume t * g (x - t) - φ.normed volume t * g x)
    refine hnorm.trans ?_
    have hrhs : ∫ t, φ.normed volume t * (φ.rOut / r) = φ.rOut / r := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
    rw [← hrhs]
    refine integral_mono ((hint_prod x).sub (φ.integrable_normed.mul_const (g x))).norm
      (φ.integrable_normed.mul_const (φ.rOut / r)) fun t ↦ ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t),
      Real.norm_eq_abs]
    by_cases ht : t ∈ Function.support (φ.normed volume)
    · rw [φ.support_normed_eq, mem_ball_zero_iff] at ht
      have hdiff : |g (x - t) - g x| ≤ φ.rOut / r := by
        have h1 := hlip (x - t) x
        rw [sub_sub_cancel_left, norm_neg] at h1
        exact h1.trans (div_le_div_of_nonneg_right ht.le hr.le)
      exact mul_le_mul_of_nonneg_left hdiff (φ.nonneg_normed t)
    · rw [Function.notMem_support.mp ht, zero_mul, zero_mul]
  exact ⟨hsmooth, hconv_gφ, happrox⟩

/-- **Smooth convex exhaustion of a bounded open convex domain in `ℝ³`.**
Every nonempty bounded open convex set `Ω ⊂ ℝ³` is exhausted from within by smooth bounded
convex sublevel domains `Ω_k = {ψ_k < 0} Subset Ω` satisfying `SmoothConvexDomain (Ω_k) (ψ_k)`. -/
theorem exists_smoothConvexDomain_exhaustion {Ω : Set Euclid3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) :
    ∃ (Ωk : ℕ → Opens Euclid3) (ψk : ℕ → Euclid3 → ℝ),
      (∀ k, SmoothConvexDomain (Ωk k) (ψk k)) ∧
      (∀ k, closure (Ωk k : Set Euclid3) ⊆ Ω) ∧
      (∀ K : Set Euclid3, IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, ∀ k ≥ N, K ⊆ (Ωk k : Set Euclid3)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let S : Set Euclid3 := (fun y ↦ y + x₀) ⁻¹' Ω
  have hS_open : IsOpen S := hopen.preimage (continuous_id.add continuous_const)
  have hS_conv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    change u • a + v • b + x₀ ∈ Ω
    have h1 : u • a + v • b + x₀ = u • (a + x₀) + v • (b + x₀) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
    rw [h1]
    exact hconv ha hb hu hv huv
  have hS_zero : (0 : Euclid3) ∈ S := by simpa [S] using hx₀
  have hS_ball : ball (0 : Euclid3) r ⊆ S := fun y hy ↦ by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hS_gauge_eq : ∀ y : Euclid3, gauge S y < 1 ↔ y ∈ S := fun y ↦ by
    have h := setOfPred_gauge_lt_one_eq_self_of_isOpen hS_conv hS_zero hS_open
    exact Set.ext_iff.mp h y
  let δ : ℕ → ℝ := fun k ↦ 1 / (4 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 4 := fun k ↦ by
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let φ : ℕ → ContDiffBump (0 : Euclid3) := fun k ↦
    ⟨r * δ k / 4, r * δ k / 2, by have := hδ_pos k; positivity,
      by have := hδ_pos k; nlinarith⟩
  let g : Euclid3 → ℝ := fun x ↦ gauge S (x - x₀)
  let g_moll : ℕ → Euclid3 → ℝ := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (gauge S)
  let ψk : ℕ → Euclid3 → ℝ := fun k x ↦ g_moll k (x - x₀) - (1 - δ k)
  have hprops : ∀ k, ContDiff ℝ ∞ (g_moll k) ∧ ConvexOn ℝ univ (g_moll k) ∧
      ∀ y : Euclid3, |g_moll k y - gauge S y| ≤ δ k / 2 := fun k ↦ by
    obtain ⟨hs, hc, ha⟩ := gauge_mollify_properties hS_conv hr hS_ball (φ k)
    refine ⟨hs, hc, fun y ↦ (ha y).trans_eq ?_⟩
    dsimp only [φ]
    field_simp
  have hψ_smooth : ∀ k, ContDiff ℝ ∞ (ψk k) := fun k ↦
    ((hprops k).1.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hψ_conv : ∀ k, ConvexOn ℝ univ (ψk k) := fun k ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    have hc := (hprops k).2.1.2 (mem_univ (x - x₀)) (mem_univ (y - x₀)) ha hb hab
    simp only [ψk, hcomb, smul_eq_mul] at hc ⊢
    have h1 : a * (1 - δ k) + b * (1 - δ k) = 1 - δ k := by rw [← add_mul, hab, one_mul]
    linarith
  have hψ_x₀ : ∀ k, ψk k x₀ ≤ -(5 / 8 : ℝ) := fun k ↦ by
    have h0 := (hprops k).2.2 0
    rw [gauge_zero, sub_zero] at h0
    have hgm : g_moll k 0 ≤ δ k / 2 := (le_abs_self _).trans h0
    have hle := hδ_le k
    dsimp only [ψk]
    rw [sub_self]
    linarith
  let Ωk : ℕ → Opens Euclid3 := fun k ↦
    ⟨{x | ψk k x < 0}, isOpen_lt (hψ_smooth k).continuous continuous_const⟩
  have hsub_cl : ∀ k, {x | ψk k x ≤ 0} ⊆ Ω := fun k x hx ↦ by
    have hx' : g_moll k (x - x₀) - (1 - δ k) ≤ 0 := hx
    have h1 : g_moll k (x - x₀) ≤ 1 - δ k := by linarith
    have h2 : gauge S (x - x₀) - g_moll k (x - x₀) ≤ δ k / 2 := by
      have habs := (hprops k).2.2 (x - x₀)
      linarith [(abs_le.mp habs).1]
    have hlt : gauge S (x - x₀) < 1 := by linarith [hδ_pos k]
    have hmem : x - x₀ ∈ S := (hS_gauge_eq (x - x₀)).mp hlt
    simpa [S] using hmem
  have hcl_eq : ∀ k, closure (Ωk k : Set Euclid3) = {x | ψk k x ≤ 0} := fun k ↦ by
    apply Subset.antisymm
    · exact closure_minimal (fun x (hx : ψk k x < 0) ↦ (le_of_lt hx : ψk k x ≤ 0))
        (isClosed_le (hψ_smooth k).continuous continuous_const)
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2) (ε / (2 * (‖x - x₀‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let y : Euclid3 := (1 - t) • x + t • x₀
      refine ⟨y, ?_, ?_⟩
      · change ψk k y < 0
        have hc := (hψ_conv k).2 (mem_univ x) (mem_univ x₀) (sub_nonneg.mpr ht_lt1.le) ht_pos.le
          (by ring)
        simp only [smul_eq_mul] at hc
        have hneg : t * ψk k x₀ < 0 :=
          mul_neg_of_pos_of_neg ht_pos ((hψ_x₀ k).trans_lt (by norm_num))
        have hle0 : (1 - t) * ψk k x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_lt1.le) hx
        linarith
      · have hdist : x - y = t • (x - x₀) := by
          dsimp only [y]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [dist_eq_norm, hdist, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ ε / (2 * (‖x - x₀‖ + 1)) := min_le_right _ _
        calc t * ‖x - x₀‖ ≤ (ε / (2 * (‖x - x₀‖ + 1))) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
          _ < (ε / (2 * (‖x - x₀‖ + 1))) * (2 * (‖x - x₀‖ + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [norm_nonneg (x - x₀)])
                (div_pos hε (by positivity))
          _ = ε := div_mul_cancel₀ ε (by positivity)
  have hfr_eq : ∀ k, frontier (Ωk k : Set Euclid3) = {x | ψk k x = 0} := fun k ↦ by
    rw [(Ωk k).isOpen.frontier_eq, hcl_eq k]
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, Opens.coe_mk, Ωk]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2),
      fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩
  refine ⟨Ωk, ψk, fun k ↦ ?_, fun k ↦ (hcl_eq k).symm ▸ hsub_cl k, fun K hK hKΩ ↦ ?_⟩
  · refine ⟨hψ_smooth k, hψ_conv k, ⟨x₀, (hψ_x₀ k).trans_lt (by norm_num)⟩,
      hbdd.subset (subset_closure.trans ((hcl_eq k).symm ▸ hsub_cl k)), rfl, hcl_eq k, hfr_eq k,
      fun x hx ↦ ?_⟩
    have hx0 : ψk k x = 0 := by rwa [hfr_eq k] at hx
    have hle := convexOn_fderiv_le (hψ_conv k) ((hψ_smooth k).differentiable (by simp)) x x₀
    rw [hx0, zero_add] at hle
    intro hgrad
    rw [hgrad, inner_zero_left] at hle
    linarith [hψ_x₀ k]
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ ↦ empty_subset _⟩
    · have hg_cont : Continuous g := by
        have hlip := gauge_lipschitz_of_ball_subset hS_conv hr hS_ball
        have hgc : Continuous (gauge S) := by
          refine Metric.continuous_iff.mpr fun z ε hε ↦
            ⟨ε * r, mul_pos hε hr, fun w hw ↦ ?_⟩
          rw [dist_eq_norm] at hw
          rw [Real.dist_eq]
          exact (hlip w z).trans_lt ((div_lt_iff₀ hr).mpr hw)
        exact hgc.comp (continuous_id.sub continuous_const)
      obtain ⟨xmax, hxmax_mem, hxmax⟩ := hK.exists_isMaxOn hKne hg_cont.continuousOn
      have hmax_lt : g xmax < 1 :=
        (hS_gauge_eq (xmax - x₀)).mpr (by simpa [S] using hKΩ hxmax_mem)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - g xmax))
      refine ⟨N, fun k hk x hxK ↦ ?_⟩
      change ψk k x < 0
      have hgx : g x ≤ g xmax := hxmax hxK
      have hdiff : g_moll k (x - x₀) - g x ≤ δ k / 2 :=
        (le_abs_self _).trans ((hprops k).2.2 (x - x₀))
      have hδ_small : (3 / 2 : ℝ) * δ k < 1 - g xmax := by
        dsimp only [δ]
        have hk1 : (1 / (1 - g xmax)) < (k : ℝ) + 1 := by
          have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        have hpos : 0 < 1 - g xmax := sub_pos.mpr hmax_lt
        have hmul : 1 < (1 - g xmax) * ((k : ℝ) + 1) := by
          have := (div_lt_iff₀ hpos).mp hk1
          linarith
        have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
        rw [show (3 / 2 : ℝ) * (1 / (4 * ((k : ℝ) + 1))) = 3 / (8 * ((k : ℝ) + 1)) by
            field_simp; ring,
          div_lt_iff₀ (by positivity)]
        linarith
      dsimp only [ψk]
      linarith

end SmoothConvexExhaustion

/-! ### Part 2: Level-set cutoff Bochner--Reilly inequality -/

section LevelSetBochnerReilly

private lemma deriv_smoothTransition_zero : deriv Real.smoothTransition 0 = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (Real.smoothTransition.deriv_of_neg ht).symm)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

private lemma deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · exact Real.smoothTransition.deriv_of_neg h
  · exact deriv_smoothTransition_zero

private lemma deriv_smoothTransition_one : deriv Real.smoothTransition 1 = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (Real.smoothTransition.deriv_of_one_lt ht).symm)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

private lemma deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · exact Real.smoothTransition.deriv_of_one_lt h
  · exact deriv_smoothTransition_one

/-- Whole-space divergence theorem for any compactly supported `C¹` vector field on `Euclid3`. -/
private lemma integral_trace_fderiv_eq_zero_of_hasCompactSupport {V : Euclid3 → Euclid3}
    (hV : ContDiff ℝ 1 V) (hVc : HasCompactSupport V) :
    ∫ x, LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3) = 0 := by
  let b := stdOrthonormalBasis ℝ Euclid3
  have htr : ∀ x, LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3) =
      ∑ i, fderiv ℝ (fun y ↦ ⟪b i, V y⟫) x (b i) := fun x ↦ by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := (innerSL ℝ (b i)).hasFDerivAt.comp x (hV.differentiable one_ne_zero x).hasFDerivAt
    change ⟪b i, fderiv ℝ V x (b i)⟫ = fderiv ℝ ((innerSL ℝ (b i)) ∘ V) x (b i)
    rw [hd.fderiv]
    rfl
  simp_rw [htr]
  have hint : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦ ⟪b i, V y⟫) x (b i)) :=
    fun i ↦ by
      have hci : ContDiff ℝ 1 (fun y ↦ ⟪b i, V y⟫) := (innerSL ℝ (b i)).contDiff.comp hV
      have hsi : HasCompactSupport (fun y ↦ ⟪b i, V y⟫) :=
        hVc.comp_left (inner_zero_right (b i))
      exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport hci hsi (b i)
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hci : ContDiff ℝ 1 (fun y ↦ ⟪b i, V y⟫) := (innerSL ℝ (b i)).contDiff.comp hV
  have hsi : HasCompactSupport (fun y ↦ ⟪b i, V y⟫) := hVc.comp_left (inner_zero_right (b i))
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hci hsi (b i)

/-- Level-set cutoff divergence identity on a `SmoothConvexDomain`:
for `χ_ε(t) = smoothTransition(-t / ε)` and `α_ε(t) = ε⁻¹ smoothTransition'(-t / ε)`,
`∫_{Ω₀} χ_ε(ψ) div(V) = ∫_{Ω₀} α_ε(ψ) ⟪V, ∇ψ⟫`. -/
private lemma setIntegral_levelSet_cutoff_divergence {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hΩ : SmoothConvexDomain Ω₀ ψ) {V : Euclid3 → Euclid3} (hV : ContDiff ℝ 1 V)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (Ω₀ : Set Euclid3),
        Real.smoothTransition (-ψ x / ε) *
          LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3) =
      ∫ x in (Ω₀ : Set Euclid3),
        (ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) * ⟪V x, ∇ ψ x⟫ := by
  let χ : Euclid3 → ℝ := fun x ↦ Real.smoothTransition (-ψ x / ε)
  let α : Euclid3 → ℝ := fun x ↦ ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)
  let F : Euclid3 → Euclid3 := fun x ↦ χ x • V x
  have hχ_smooth : ContDiff ℝ 1 χ :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      (((hΩ.contDiff.of_le (by simp)).neg).div_const ε)
  have hF_smooth : ContDiff ℝ 1 F := hχ_smooth.smul hV
  have hχ_zero_outside : ∀ x ∉ (Ω₀ : Set Euclid3), χ x = 0 := fun x hx ↦ by
    have hge : 0 ≤ ψ x := by
      rw [hΩ.coe_eq] at hx
      exact not_lt.mp hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) hε.le)
  have hα_zero_outside : ∀ x ∉ (Ω₀ : Set Euclid3), α x = 0 := fun x hx ↦ by
    have hge : 0 ≤ ψ x := by
      rw [hΩ.coe_eq] at hx
      exact not_lt.mp hx
    have hle : -ψ x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) hε.le
    simp only [α, deriv_smoothTransition_eq_zero_of_nonpos hle, mul_zero]
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hΩ.isBounded.isCompact_closure
      fun x hx ↦ ?_
    by_contra hnot
    have hxΩ : x ∉ (Ω₀ : Set Euclid3) := fun h ↦ hnot (subset_closure h)
    exact hx (by simp [F, hχ_zero_outside x hxΩ])
  have hχ_fderiv : ∀ x, HasFDerivAt χ (-(α x) • toDual ℝ Euclid3 (∇ ψ x)) x :=
    fun x ↦ by
      have h1 : HasFDerivAt (fun y ↦ -ψ y / ε)
          (-(ε⁻¹) • toDual ℝ Euclid3 (∇ ψ x)) x := by
        have hψ := ((hΩ.contDiff.differentiable (by simp)) x).hasGradientAt.hasFDerivAt
        have h2 := (hψ.neg).const_smul (ε⁻¹)
        have heq : (ε⁻¹ • -ψ) = (fun y ↦ -ψ y / ε) := by
          ext y; simp [div_eq_inv_mul]
        have hfeq : -(ε⁻¹) • toDual ℝ Euclid3 (∇ ψ x) =
            ε⁻¹ • -(toDual ℝ Euclid3 (∇ ψ x)) := by
          ext v; simp
        rw [heq] at h2
        rw [hfeq]
        exact h2
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (-ψ x / ε)) (-ψ x / ε) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hst.comp_hasFDerivAt x h1
      have hfeq : -(α x) • toDual ℝ Euclid3 (∇ ψ x) =
          deriv Real.smoothTransition (-ψ x / ε) •
            (-(ε⁻¹) • toDual ℝ Euclid3 (∇ ψ x)) := by
        ext v
        simp only [α, smul_apply, smul_eq_mul]
        ring
      rw [hfeq]
      exact hcomp
  have htr_F : ∀ x, LinearMap.trace ℝ Euclid3 (fderiv ℝ F x : Euclid3 →ₗ[ℝ] Euclid3) =
      χ x * LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3) -
        α x * ⟪V x, ∇ ψ x⟫ := fun x ↦ by
    let b := stdOrthonormalBasis ℝ Euclid3
    have hFd := (hχ_fderiv x).smul (hV.differentiable one_ne_zero x).hasFDerivAt
    have hF_eq : F = χ • V := rfl
    rw [hF_eq, hFd.fderiv, LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ i,
        ⟪b i, (χ x • fderiv ℝ V x +
            (-(α x) • toDual ℝ Euclid3 (∇ ψ x)).smulRight (V x)) (b i)⟫ =
          χ x * ⟪b i, fderiv ℝ V x (b i)⟫ -
            α x * (⟪∇ ψ x, b i⟫ * ⟪b i, V x⟫) := fun i ↦ by
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, toDual_apply_apply, inner_add_right,
        inner_smul_right, smul_eq_mul, neg_mul]
      ring
    change ∑ i, ⟪b i, (χ x • fderiv ℝ V x +
        (-(α x) • toDual ℝ Euclid3 (∇ ψ x)).smulRight (V x)) (b i)⟫ = _
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    exact (b.sum_inner_mul_inner (∇ ψ x) (V x)).trans (real_inner_comm _ _)
  have hzero := integral_trace_fderiv_eq_zero_of_hasCompactSupport hF_smooth hF_supp
  simp_rw [htr_F] at hzero
  have hint_on : ∀ {g : Euclid3 → ℝ}, Continuous g →
      IntegrableOn g (Ω₀ : Set Euclid3) volume := fun hg ↦
    (hg.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have htrV_cont : Continuous (fun x ↦ LinearMap.trace ℝ Euclid3
      (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3)) := by
    let b := stdOrthonormalBasis ℝ Euclid3
    have heq :
        (fun x ↦ LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3)) =
        fun x ↦ ∑ i, ⟪b i, fderiv ℝ V x (b i)⟫ := by
      ext x; rw [LinearMap.trace_eq_sum_inner _ b]; rfl
    rw [heq]
    have hVfd : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
    fun_prop
  have hα_cont : Continuous α :=
    continuous_const.mul
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        ((hΩ.contDiff.continuous.neg).div_const ε))
  have hψg_cont : Continuous (∇ ψ) :=
    (toDual ℝ Euclid3).symm.continuous.comp (hΩ.contDiff.continuous_fderiv (by simp))
  have h1_supp : ∀ x ∉ (Ω₀ : Set Euclid3),
      χ x * LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3) = 0 :=
    fun x hx ↦ by rw [hχ_zero_outside x hx, zero_mul]
  have h2_supp : ∀ x ∉ (Ω₀ : Set Euclid3), α x * ⟪V x, ∇ ψ x⟫ = 0 :=
    fun x hx ↦ by rw [hα_zero_outside x hx, zero_mul]
  have hi1 : Integrable (fun x ↦ χ x *
      LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3)) := by
    have heq :
        (fun x ↦ χ x * LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3)) =
        (Ω₀ : Set Euclid3).indicator (fun x ↦ χ x *
          LinearMap.trace ℝ Euclid3 (fderiv ℝ V x : Euclid3 →ₗ[ℝ] Euclid3)) := by
      ext x; by_cases hx : x ∈ (Ω₀ : Set Euclid3)
      · simp [hx]
      · simp [hx, h1_supp x hx]
    rw [heq]
    exact (integrable_indicator_iff Ω₀.isOpen.measurableSet).mpr
      (hint_on (hχ_smooth.continuous.mul htrV_cont))
  have hi2 : Integrable (fun x ↦ α x * ⟪V x, ∇ ψ x⟫) := by
    have heq : (fun x ↦ α x * ⟪V x, ∇ ψ x⟫) =
        (Ω₀ : Set Euclid3).indicator (fun x ↦ α x * ⟪V x, ∇ ψ x⟫) := by
      ext x; by_cases hx : x ∈ (Ω₀ : Set Euclid3)
      · simp [hx]
      · rw [indicator_of_notMem hx, h2_supp x hx]
    rw [heq]
    exact (integrable_indicator_iff Ω₀.isOpen.measurableSet).mpr
      (hint_on (hα_cont.mul (hV.continuous.inner hψg_cont)))
  rw [integral_sub hi1 hi2, sub_eq_zero] at hzero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1_supp,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2_supp]
  exact hzero

/-- On a `SmoothConvexDomain`, any open neighborhood of `∂Ω₀` contains a level-set collar
`{x ∈ closure Ω₀ | -ε₀ ≤ ψ x}` for some `ε₀ > 0`. -/
private lemma exists_levelSet_collar_subset {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hΩ : SmoothConvexDomain Ω₀ ψ) {W : Set Euclid3} (hW : IsOpen W)
    (hfrW : frontier (Ω₀ : Set Euclid3) ⊆ W) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x ∈ closure (Ω₀ : Set Euclid3), -ε₀ ≤ ψ x → x ∈ W := by
  let K : Set Euclid3 := closure (Ω₀ : Set Euclid3) \ W
  have hK_cpt : IsCompact K := hΩ.isBounded.isCompact_closure.diff hW
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun x hx _ ↦ ?_⟩
    by_contra hxW
    have : x ∈ K := ⟨hx, hxW⟩
    rw [hKe] at this
    exact this
  · obtain ⟨xₘ, hxₘK, hxₘ_max⟩ :=
      hK_cpt.exists_isMaxOn hKne hΩ.contDiff.continuous.continuousOn
    have hxₘ_lt : ψ xₘ < 0 := by
      have hle : ψ xₘ ≤ 0 := by have h1 := hxₘK.1; rwa [hΩ.closure_eq] at h1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        exact hxₘK.2 (hfrW (by rwa [hΩ.frontier_eq]))
    refine ⟨(-ψ xₘ) / 2, by linarith, fun x hx hge ↦ ?_⟩
    by_contra hxW
    have hle : ψ x ≤ ψ xₘ := hxₘ_max ⟨hx, hxW⟩
    linarith

/-- **Grisvard's $L^2$ Hessian--Laplacian inequality on a smooth bounded convex domain.**
For every `w ∈ C³(ℝ³; ℝ)` vanishing on `∂Ω₀ = {ψ = 0}`,
`∫_{Ω₀} ‖D(∇w)‖_HS² ≤ ∫_{Ω₀} (Δw)²`. -/
theorem setIntegral_sq_hilbertSchmidtNorm_le_sq_laplacian_of_smoothConvexDomain
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    {w : Euclid3 → ℝ} (hw : ContDiff ℝ 3 w)
    (hw0 : ∀ x ∈ frontier (Ω₀ : Set Euclid3), w x = 0) :
    ∫ x in (Ω₀ : Set Euclid3), (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2 ≤
      ∫ x in (Ω₀ : Set Euclid3), (Δ w x) ^ 2 := by
  let b := stdOrthonormalBasis ℝ Euclid3
  have hψg_smooth : ContDiff ℝ 1 (∇ ψ) :=
    (toDual ℝ Euclid3).symm.contDiff.comp (hΩ.contDiff.fderiv_right (by simp))
  have hψg_cont : Continuous (∇ ψ) := hψg_smooth.continuous
  -- Step 1: Uniform L¹ bound on the boundary-collar weight `α_ε(ψ)`.
  have hfr_cpt : IsCompact (frontier (Ω₀ : Set Euclid3)) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier (Ω₀ : Set Euclid3)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    obtain ⟨R, hR⟩ := hΩ.isBounded.subset_ball x₀
    let e₀ : Euclid3 := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hout : x₀ + (R + 1) • e₀ ∉ (Ω₀ : Set Euclid3) := fun hmem ↦ by
      have hdist := Metric.mem_ball.mp (hR hmem)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by
        have hpos : 0 < R := pos_of_mem_ball (hR hx₀); linarith), he₀, mul_one] at hdist
      linarith
    have hpsi0 : ψ x₀ < 0 := by rwa [hΩ.coe_eq] at hx₀
    have hpsi1 : 0 ≤ ψ (x₀ + (R + 1) • e₀) := by
      rw [hΩ.coe_eq] at hout
      exact not_lt.mp hout
    have hcont : ContinuousOn (fun t : ℝ ↦ ψ (x₀ + t • ((R + 1) • e₀))) (Icc 0 1) :=
      (hΩ.contDiff.continuous.comp (by fun_prop)).continuousOn
    have h0_mem : (0 : ℝ) ∈ Icc (ψ (x₀ + (0 : ℝ) • ((R + 1) • e₀)))
        (ψ (x₀ + (1 : ℝ) • ((R + 1) • e₀))) := by
      simp [hpsi0.le, hpsi1]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont h0_mem
    exact ⟨x₀ + t • ((R + 1) • e₀), by rw [hΩ.frontier_eq]; exact ht⟩
  obtain ⟨x_min, hx_min_fr, hx_min⟩ :=
    hfr_cpt.exists_isMinOn hfr_ne hψg_cont.norm.continuousOn
  let c₀ : ℝ := ‖∇ ψ x_min‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos (norm_pos_iff.mpr (hΩ.grad_ne_zero x_min hx_min_fr))
  have hW_sub : frontier (Ω₀ : Set Euclid3) ⊆ {x | c₀ < ‖∇ ψ x‖} := fun x hx ↦ by
    have hle : ‖∇ ψ x_min‖ ≤ ‖∇ ψ x‖ := hx_min hx
    change c₀ < ‖∇ ψ x‖
    dsimp only [c₀]
    linarith [norm_pos_iff.mpr (hΩ.grad_ne_zero x_min hx_min_fr)]
  obtain ⟨ε₀, hε₀_pos, hε₀_collar⟩ := exists_levelSet_collar_subset hΩ
    (isOpen_lt continuous_const hψg_cont.norm) hW_sub
  let Mψ : ℝ := ∫ x in (Ω₀ : Set Euclid3), |Δ ψ x|
  have hΔψ_cont : Continuous (Δ ψ) := by
    have heq : Δ ψ = fun x ↦ ∑ i, ⟪b i, fderiv ℝ (∇ ψ) x (b i)⟫ := by
      ext x
      rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      simp [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    rw [heq]
    have hfd : Continuous (fderiv ℝ (∇ ψ)) := hψg_smooth.continuous_fderiv one_ne_zero
    fun_prop
  have hMψ_nn : 0 ≤ Mψ := integral_nonneg fun _ ↦ abs_nonneg _
  have hα_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∫ x in (Ω₀ : Set Euclid3),
        ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε) ≤ Mψ / c₀ ^ 2 := by
    intro ε hε hε_le
    have hdiv := setIntegral_levelSet_cutoff_divergence hΩ hψg_smooth hε
    have htr_ψ : ∀ x,
        LinearMap.trace ℝ Euclid3 (fderiv ℝ (∇ ψ) x : Euclid3 →ₗ[ℝ] Euclid3) =
        Δ ψ x := fun x ↦ by
      rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one]
      simp [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    simp_rw [htr_ψ, real_inner_self_eq_norm_sq] at hdiv
    have hα_cont : Continuous (fun x ↦ ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) :=
      continuous_const.mul
        (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
          ((hΩ.contDiff.continuous.neg).div_const ε))
    have hint_on : ∀ {g : Euclid3 → ℝ}, Continuous g →
        IntegrableOn g (Ω₀ : Set Euclid3) volume := fun hg ↦
      (hg.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hlow : c₀ ^ 2 *
          ∫ x in (Ω₀ : Set Euclid3), ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε) ≤
        ∫ x in (Ω₀ : Set Euclid3),
          (ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) * ‖∇ ψ x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_on hα_cont).const_mul _)
        (hint_on (hα_cont.mul (hψg_cont.norm.pow 2))) Ω₀.isOpen.measurableSet fun x hx ↦ ?_
      have hα_nn : 0 ≤ ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε) :=
        mul_nonneg (inv_nonneg.mpr hε.le) Real.smoothTransition.monotone.deriv_nonneg
      by_cases hge : -ε ≤ ψ x
      · have hc : c₀ < ‖∇ ψ x‖ := hε₀_collar x (subset_closure hx) (by linarith)
        have hsq : c₀ ^ 2 ≤ ‖∇ ψ x‖ ^ 2 := by nlinarith
        nlinarith
      · have hgt : 1 < -ψ x / ε := (one_lt_div hε).mpr (by linarith)
        have hd0 : deriv Real.smoothTransition (-ψ x / ε) = 0 :=
          Real.smoothTransition.deriv_of_one_lt hgt
        simp [hd0]
    have hhigh :
        ∫ x in (Ω₀ : Set Euclid3), Real.smoothTransition (-ψ x / ε) * Δ ψ x ≤ Mψ := by
      refine setIntegral_mono_on
        (hint_on (((Real.smoothTransition.contDiff (n := 1)).continuous.comp
          ((hΩ.contDiff.continuous.neg).div_const ε)).mul hΔψ_cont))
        (hint_on hΔψ_cont.abs) Ω₀.isOpen.measurableSet fun x _ ↦ ?_
      calc Real.smoothTransition (-ψ x / ε) * Δ ψ x
          ≤ |Real.smoothTransition (-ψ x / ε) * Δ ψ x| := le_abs_self _
        _ = Real.smoothTransition (-ψ x / ε) * |Δ ψ x| := by
            rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        _ ≤ 1 * |Δ ψ x| :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (abs_nonneg _)
        _ = |Δ ψ x| := one_mul _
    rw [le_div_iff₀ (sq_pos_of_pos hc₀_pos)]
    linarith [hlow, hdiv, hhigh]
  -- Step 2: Apply the cutoff identity to the Bochner--Reilly field `𝓑_w` and pass `ε → 0⁺`.
  have hB_smooth : ContDiff ℝ 1 (TauCeti.bochnerReillyField w) :=
    TauCeti.contDiff_bochnerReillyField hw
  have hH_cont : Continuous (TauCeti.iteratedGradientChain w 1) :=
    (contDiff_iff_contDiffAt.mpr fun x ↦ TauCeti.contDiffAt_iteratedGradientChain
      (x := x) (m := 0) (j := 1) hw.contDiffAt (by norm_num) :
        ContDiff ℝ 0 (TauCeti.iteratedGradientChain w 1)).continuous
  have hΔw_cont : Continuous (Δ w) := by
    have heq : Δ w = fun x ↦ ∑ i, ⟪b i, TauCeti.iteratedGradientChain w 1 x (b i)⟫ := by
      ext x
      rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    rw [heq]
    fun_prop
  have hHS_cont :
      Continuous (fun x ↦ (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2) := by
    rw [funext fun x ↦
      TauCeti.sq_hilbertSchmidtNorm_eq_sum (TauCeti.iteratedGradientChain w 1 x) b]
    fun_prop
  have hint_on : ∀ {g : Euclid3 → ℝ}, Continuous g →
      IntegrableOn g (Ω₀ : Set Euclid3) volume := fun hg ↦
    (hg.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hdiff_nonneg : ∀ η : ℝ, 0 < η →
      -(η * (Mψ / c₀ ^ 2)) ≤
        ∫ x in (Ω₀ : Set Euclid3),
          ((Δ w x) ^ 2 - (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2) := by
    intro η hη
    let h : Euclid3 → ℝ := fun x ↦ ⟪TauCeti.bochnerReillyField w x, ∇ ψ x⟫
    have hh_cont : Continuous h := hB_smooth.continuous.inner hψg_cont
    have hfr_h : frontier (Ω₀ : Set Euclid3) ⊆ {x | -η < h x} := fun x hx ↦ by
      have hψ0 : ψ x = 0 := by rwa [hΩ.frontier_eq] at hx
      have hgne : ∇ ψ x ≠ 0 := hΩ.grad_ne_zero x hx
      have hnonneg := TauCeti.inner_bochnerReillyField_nonneg_of_convexOn_levelSet
        isOpen_univ (mem_univ x) (hΩ.contDiff.of_le (by simp)).contDiffOn hΩ.convex
        hψ0 hgne (hw.of_le (by norm_num)).contDiffOn
        (fun z _ hz ↦ hw0 z (by rwa [hΩ.frontier_eq]))
      rw [inner_smul_right] at hnonneg
      have h0 : 0 ≤ h x := by
        have hpos : 0 < ‖∇ ψ x‖ := norm_pos_iff.mpr hgne
        have := mul_nonneg hpos.le hnonneg
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
      change -η < h x
      linarith
    obtain ⟨ε₁, hε₁_pos, hε₁_collar⟩ := exists_levelSet_collar_subset hΩ
      (isOpen_lt continuous_const hh_cont) hfr_h
    let F_int : Euclid3 → ℝ := fun x ↦
      (Δ w x) ^ 2 - (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2
    have hF_int_cont : Continuous F_int := (hΔw_cont.pow 2).sub hHS_cont
    have hstep : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ min ε₀ ε₁ →
        -(η * (Mψ / c₀ ^ 2)) ≤
          ∫ x in (Ω₀ : Set Euclid3),
            Real.smoothTransition (-ψ x / (1 / ((n : ℝ) + 1))) * F_int x := by
      intro n hn
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hdiv := setIntegral_levelSet_cutoff_divergence hΩ hB_smooth hε
      simp_rw [fun x ↦ TauCeti.trace_fderiv_bochnerReillyField (x := x) hw.contDiffAt] at hdiv
      rw [hdiv]
      have hα_cont : Continuous (fun x ↦ ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) :=
        continuous_const.mul
          (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
            ((hΩ.contDiff.continuous.neg).div_const ε))
      have hlow : ∫ x in (Ω₀ : Set Euclid3),
            (ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) * (-η) ≤
          ∫ x in (Ω₀ : Set Euclid3),
            (ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε)) * h x := by
        refine setIntegral_mono_on (hint_on (hα_cont.mul continuous_const))
          (hint_on (hα_cont.mul hh_cont)) Ω₀.isOpen.measurableSet fun x hx ↦ ?_
        have hα_nn : 0 ≤ ε⁻¹ * deriv Real.smoothTransition (-ψ x / ε) :=
          mul_nonneg (inv_nonneg.mpr hε.le) Real.smoothTransition.monotone.deriv_nonneg
        by_cases hge : -ε ≤ ψ x
        · have hhx : -η < h x := hε₁_collar x (subset_closure hx)
            (by linarith [hn.trans (min_le_right ε₀ ε₁)])
          exact mul_le_mul_of_nonneg_left hhx.le hα_nn
        · have hgt : 1 < -ψ x / ε := (one_lt_div hε).mpr (by linarith)
          simp [Real.smoothTransition.deriv_of_one_lt hgt]
      rw [integral_mul_const] at hlow
      have hbd := hα_bound hε (hn.trans (min_le_left ε₀ ε₁))
      nlinarith
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ x in (Ω₀ : Set Euclid3),
          Real.smoothTransition (-ψ x / (1 / ((n : ℝ) + 1))) * F_int x)
        atTop (𝓝 (∫ x in (Ω₀ : Set Euclid3), F_int x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F_int x‖)
        (fun n ↦ (((Real.smoothTransition.contDiff (n := 1)).continuous.comp
          ((hΩ.contDiff.continuous.neg).div_const _)).mul hF_int_cont).aestronglyMeasurable)
        (hint_on hF_int_cont).norm
        (fun n ↦ Eventually.of_forall fun x ↦ ?_)
        ?_
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans_eq
          (one_mul _)
      · filter_upwards [ae_restrict_mem Ω₀.isOpen.measurableSet] with x hx
        have hψx : ψ x < 0 := by rwa [hΩ.coe_eq] at hx
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-ψ x))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hpos : 0 < -ψ x := neg_pos.mpr hψx
        have hge1 : 1 ≤ -ψ x / (1 / ((n : ℝ) + 1)) := by
          rw [div_eq_mul_inv, one_div, inv_inv]
          have h1 : 1 / (-ψ x) < (n : ℝ) + 1 := by
            have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          exact ((div_lt_iff₀ hpos).mp h1).le.trans_eq (mul_comm _ _)
        dsimp only
        rw [Real.smoothTransition.one_of_one_le hge1, one_mul]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ε₀ ε₁)
    have hev : ∀ᶠ n : ℕ in atTop, -(η * (Mψ / c₀ ^ 2)) ≤
        ∫ x in (Ω₀ : Set Euclid3),
          Real.smoothTransition (-ψ x / (1 / ((n : ℝ) + 1))) * F_int x := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ hstep n ?_⟩
      have hmin_pos : 0 < min ε₀ ε₁ := lt_min hε₀_pos hε₁_pos
      have h1 : 1 / min ε₀ ε₁ < (n : ℝ) + 1 := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (by have := (div_lt_iff₀ hmin_pos).mp h1; linarith)
    exact ge_of_tendsto hlim hev
  have h0 : 0 ≤ ∫ x in (Ω₀ : Set Euclid3),
      ((Δ w x) ^ 2 - (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2) := by
    by_contra hneg
    push Not at hneg
    let C : ℝ := Mψ / c₀ ^ 2 + 1
    have hC_pos : 0 < C := by positivity
    let I : ℝ := ∫ x in (Ω₀ : Set Euclid3),
      ((Δ w x) ^ 2 - (TauCeti.iteratedGradientChain w 1 x).hilbertSchmidtNorm ^ 2)
    have hI : I < 0 := hneg
    have hnegI : 0 < -I := neg_pos.mpr hI
    have hη : 0 < (-I) / (2 * C) := by positivity
    have hle := hdiff_nonneg ((-I) / (2 * C)) hη
    have hMle : Mψ / c₀ ^ 2 ≤ C := by dsimp only [C]; linarith
    have hmul : ((-I) / (2 * C)) * (Mψ / c₀ ^ 2) ≤ ((-I) / (2 * C)) * C :=
      mul_le_mul_of_nonneg_left hMle hη.le
    have hsimp : ((-I) / (2 * C)) * C = (-I) / 2 := by field_simp
    linarith
  rw [integral_sub (hint_on (g := fun x ↦ (Δ w x) ^ 2) (hΔw_cont.pow 2))
    (hint_on hHS_cont)] at h0
  linarith

end LevelSetBochnerReilly

end MeasureTheory
