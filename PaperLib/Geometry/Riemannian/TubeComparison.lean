/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.DomainPoisson
public import PaperLib.Geometry.Riemannian.SphereExitProfile

import PaperLib.Geometry.Riemannian.CodimOneGauss
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Metric Tubes and Minimal Hypersurface Tube Comparison

Built on `PaperLib.Geometry.Riemannian.DomainPoisson` and
`PaperLib.Geometry.Riemannian.SphereExitProfile`, this module develops the Riemannian
metric-tube comparison theory around closed minimal hypersurfaces under positive Ricci lower bounds:

1. **Metric Tubes**:
   `metricTube`, `openMetricTube`, and `metricTubeBoundary` with membership, openness/closedness,
   frontier, and compactness APIs (`isCompact_metricTube`).
2. **Model Tube Exit-Time Hierarchy & Volume**:
   `C^∞` regularity, evenness, strict positivity, and derivative formulas for the canonical 1D
   radial exit-time hierarchy `sphereTubeExitTime` on `(-π / 2, π / 2)` together with
   `modelTubeVolume`.
3. **Minimal Hypersurface Tube Comparison**:
   `IsFocalFreeTubeRadius`, `laplaceBeltrami_signedDist_eq_zero_of_isClosedMinimalSubmanifold`,
   radial Laplacian chain rule `laplaceBeltrami_comp_infDist`, Bochner–Riccati mean curvature
   comparison `neg_laplaceBeltrami_infDist_ge_tan` (`-Δ s_M ≥ (n - 1) tan s_M` under
   `Ric ≥ (n - 1) g`), Poisson hierarchy subsolution comparison
   `sphereTubeExitTime_le_of_isPoissonHierarchyOn`, equality rigidity
   `eqOn_sphereTubeExitTime_of_eq`, and the tubular volume ratio formula
   `modelTubeVolume_ratio_of_area_ode`.
4. **Concrete Witnesses**:
   `isFocalFreeTubeRadius_real_zero`, `not_isFocalFreeTubeRadius`, and
   `isPoissonHierarchyOn_real_sphereTubeExitTime`.

## Main declarations

* `TauCeti.Manifold.metricTube`, `TauCeti.Manifold.openMetricTube`,
  `TauCeti.Manifold.metricTubeBoundary`, `TauCeti.Manifold.isCompact_metricTube`:
  metric tubes around a subset and their topological and compactness API.
* `TauCeti.Manifold.modelTubeVolume`, `TauCeti.Manifold.contDiffOn_sphereTubeExitTime`,
  `TauCeti.Manifold.sphereTubeExitTime_neg`, `TauCeti.Manifold.sphereTubeExitTime_abs`,
  `TauCeti.Manifold.sphereTubeExitTime_pos`, `TauCeti.Manifold.deriv_sphereTubeExitTime_eq`,
  `TauCeti.Manifold.deriv_sphereTubeExitTime_neg`:
  model tube volume and `C^∞`/sign properties of `sphereTubeExitTime`.
* `TauCeti.Manifold.IsFocalFreeTubeRadius`,
  `TauCeti.Manifold.laplaceBeltrami_signedDist_eq_zero_of_isClosedMinimalSubmanifold`,
  `TauCeti.Manifold.laplaceBeltrami_comp_infDist`,
  `TauCeti.Manifold.neg_laplaceBeltrami_infDist_ge_tan`:
  focal-free tube radius predicate, minimal hypersurface Laplacian vanishing, radial chain rule,
  and Bochner–Riccati mean curvature comparison.
* `TauCeti.Manifold.sphereTubeExitTime_le_of_isPoissonHierarchyOn`,
  `TauCeti.Manifold.sphereTubeExitTime_one_le_of_isMeanExitFunctionOn`,
  `TauCeti.Manifold.eqOn_sphereTubeExitTime_one_of_eq`,
  `TauCeti.Manifold.eqOn_sphereTubeExitTime_of_eq`,
  `TauCeti.Manifold.modelTubeVolume_ratio_of_area_ode`:
  minimal hypersurface Poisson-hierarchy comparison, equality rigidity, and volume ratio formula.
* `TauCeti.Manifold.isFocalFreeTubeRadius_real_zero`,
  `TauCeti.Manifold.not_isFocalFreeTubeRadius`,
  `TauCeti.Manifold.isPoissonHierarchyOn_real_sphereTubeExitTime`:
  concrete Euclidean `ℝ` witnesses.
-/

public section

universe u

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.MinimalSurface
open TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Metric tubes and minimal hypersurface tube comparison -/

section MetricTubes

private theorem mem_Iπ_of_nonneg_lt {δ r : ℝ} (hδπ : δ ≤ Real.pi / 2) (hr0 : 0 ≤ r)
    (hrδ : r < δ) : r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], hrδ.trans_le hδπ⟩

/-- The closed **metric tube** of radius `r` around `S : Set M`. -/
@[expose] def metricTube (M : Type*) [PseudoMetricSpace M] (S : Set M) (r : ℝ) : Set M :=
  {x | Metric.infDist x S ≤ r}

/-- The **open metric tube** of radius `r` around `S : Set M`. -/
@[expose] def openMetricTube (M : Type*) [PseudoMetricSpace M] (S : Set M) (r : ℝ) : Set M :=
  {x | Metric.infDist x S < r}

/-- The **tubular boundary** at radius `r` around `S : Set M`. -/
@[expose] def metricTubeBoundary (M : Type*) [PseudoMetricSpace M] (S : Set M) (r : ℝ) : Set M :=
  {x | Metric.infDist x S = r}

section TubeAPI

variable {M : Type*} [PseudoMetricSpace M]

/-- Definitional unfolding of `metricTube`. -/
theorem metricTube_def (S : Set M) (r : ℝ) :
    metricTube M S r = {x | Metric.infDist x S ≤ r} := rfl

/-- Membership characterization for `metricTube`. -/
@[simp] theorem mem_metricTube {S : Set M} {r : ℝ} {x : M} :
    x ∈ metricTube M S r ↔ Metric.infDist x S ≤ r := Iff.rfl

/-- Definitional unfolding of `openMetricTube`. -/
theorem openMetricTube_def (S : Set M) (r : ℝ) :
    openMetricTube M S r = {x | Metric.infDist x S < r} := rfl

/-- Membership characterization for `openMetricTube`. -/
@[simp] theorem mem_openMetricTube {S : Set M} {r : ℝ} {x : M} :
    x ∈ openMetricTube M S r ↔ Metric.infDist x S < r := Iff.rfl

/-- Definitional unfolding of `metricTubeBoundary`. -/
theorem metricTubeBoundary_def (S : Set M) (r : ℝ) :
    metricTubeBoundary M S r = {x | Metric.infDist x S = r} := rfl

/-- Membership characterization for `metricTubeBoundary`. -/
@[simp] theorem mem_metricTubeBoundary {S : Set M} {r : ℝ} {x : M} :
    x ∈ metricTubeBoundary M S r ↔ Metric.infDist x S = r := Iff.rfl

/-- The open metric tube is contained in the closed metric tube of the same radius. -/
theorem openMetricTube_subset_metricTube (S : Set M) (r : ℝ) :
    openMetricTube M S r ⊆ metricTube M S r := fun _ hx ↦ le_of_lt (mem_openMetricTube.mp hx)

/-- The tubular boundary is contained in the closed metric tube of the same radius. -/
theorem metricTubeBoundary_subset_metricTube (S : Set M) (r : ℝ) :
    metricTubeBoundary M S r ⊆ metricTube M S r :=
  fun _ hx ↦ le_of_eq (mem_metricTubeBoundary.mp hx)

/-- A subset `S` is contained in `metricTube M S r` whenever `0 ≤ r`. -/
theorem subset_metricTube {S : Set M} {r : ℝ} (hr : 0 ≤ r) : S ⊆ metricTube M S r :=
  fun _ hx ↦ by simpa [Metric.infDist_zero_of_mem hx] using hr

/-- A subset `S` is contained in `openMetricTube M S r` whenever `0 < r`. -/
theorem subset_openMetricTube {S : Set M} {r : ℝ} (hr : 0 < r) : S ⊆ openMetricTube M S r :=
  fun _ hx ↦ by simpa [Metric.infDist_zero_of_mem hx] using hr

/-- The open metric tube `openMetricTube M S r` is open. -/
theorem isOpen_openMetricTube (S : Set M) (r : ℝ) : IsOpen (openMetricTube M S r) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

/-- The closed metric tube `metricTube M S r` is closed. -/
theorem isClosed_metricTube (S : Set M) (r : ℝ) : IsClosed (metricTube M S r) :=
  isClosed_le (Metric.continuous_infDist_pt S) continuous_const

/-- The tubular boundary `metricTubeBoundary M S r` is closed. -/
theorem isClosed_metricTubeBoundary (S : Set M) (r : ℝ) : IsClosed (metricTubeBoundary M S r) :=
  isClosed_eq (Metric.continuous_infDist_pt S) continuous_const

/-- The closure of the open metric tube is contained in the closed metric tube. -/
theorem closure_openMetricTube_subset_metricTube (S : Set M) (r : ℝ) :
    closure (openMetricTube M S r) ⊆ metricTube M S r :=
  (isClosed_metricTube S r).closure_subset_iff.mpr (openMetricTube_subset_metricTube S r)

/-- The frontier of the open metric tube is contained in the tubular boundary. -/
theorem frontier_openMetricTube_subset_metricTubeBoundary (S : Set M) (r : ℝ) :
    frontier (openMetricTube M S r) ⊆ metricTubeBoundary M S r := fun _ hx ↦
  le_antisymm (closure_openMetricTube_subset_metricTube S r hx.1) (not_lt.mp fun hlt ↦
    (by have h := hx.2; rwa [(isOpen_openMetricTube S r).interior_eq] at h :
      _ ∉ openMetricTube M S r) (mem_openMetricTube.mpr hlt))

/-- In a proper metric space, the closed metric tube around a nonempty compact set is compact. -/
theorem isCompact_metricTube [ProperSpace M] {S : Set M} (hS : IsCompact S) (hne : S.Nonempty)
    (r : ℝ) : IsCompact (metricTube M S r) := by
  obtain ⟨p₀, hp₀⟩ := hne; obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall p₀
  refine (isCompact_closedBall p₀ (R + r + 1)).of_isClosed_subset (isClosed_metricTube S r)
    fun x hx ↦ ?_
  obtain ⟨y, hyS, hxy⟩ := (Metric.infDist_lt_iff ⟨p₀, hp₀⟩).mp
    (lt_of_le_of_lt (mem_metricTube.mp hx) (lt_add_one r))
  have hpx := dist_triangle x y p₀; rw [dist_comm y p₀] at hpx
  exact Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall'.mp (hR hyS)])

end TubeAPI

section SphereTubeExitTimeAPI

/-- The **model tube volume** of radius `δ` around `S^{n-1} ⊂ S^n`. -/
@[expose] def modelTubeVolume (n : ℕ) (δ : ℝ) : ℝ :=
  2 * unitSphereVolume n * ∫ r in (0 : ℝ)..δ, (Real.cos r) ^ (n - 1)

/-- Definitional unfolding of `modelTubeVolume`. -/
theorem modelTubeVolume_def (n : ℕ) (δ : ℝ) : modelTubeVolume n δ =
    2 * unitSphereVolume n * ∫ r in (0 : ℝ)..δ, (Real.cos r) ^ (n - 1) := rfl

private theorem uIcc_subset_Ioo_of_mem {a x y : ℝ} (hx : x ∈ Ioo (-a) a)
    (hy : y ∈ Ioo (-a) a) : uIcc x y ⊆ Ioo (-a) a := fun _ hz ↦
  (mem_uIcc.mp hz).elim (fun h ↦ ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩)
    (fun h ↦ ⟨hy.1.trans_le h.1, h.2.trans_lt hx.2⟩)

private theorem hasDerivAt_integral_Ioo {g : ℝ → ℝ} {a b r : ℝ}
    (hb : b ∈ Ioo (-a) a) (hr : r ∈ Ioo (-a) a) (hg : ContinuousOn g (Ioo (-a) a)) :
    HasDerivAt (fun t ↦ ∫ τ in b..t, g τ) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Ioo_of_mem hb hr)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hg.continuousAt (isOpen_Ioo.mem_nhds hr))

private theorem contDiffOn_primitive_Ioo {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ContDiffOn ℝ ∞ g (Ioo (-a) a)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Ioo (-a) a) := by
  have hd : ∀ t ∈ Ioo (-a) a, HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
    fun t ht ↦ hasDerivAt_integral_Ioo ⟨neg_lt_zero.mpr ha, ha⟩ ht hg.continuousOn
  exact (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
      hg.congr fun t ht ↦ (hd t ht).deriv⟩

private theorem integral_cos_mul_pos {n : ℕ} {f : ℝ → ℝ} {t : ℝ} (ht0 : 0 < t)
    (htπ : t < Real.pi / 2) (hf_cont : ContinuousOn f (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hf_nn : ∀ τ ∈ Ioc 0 t, 0 ≤ f τ) (hf_mid : 0 < f (t / 2)) :
    0 < ∫ τ in (0 : ℝ)..t, (Real.cos τ) ^ (n - 1) * f τ :=
  intervalIntegral.integral_pos ht0
    ((((Real.continuous_cos.pow (n - 1)).continuousOn).mul hf_cont).mono
      fun _ hτ ↦ ⟨by linarith [Real.pi_pos, hτ.1], lt_of_le_of_lt hτ.2 htπ⟩)
    (fun τ hτ ↦ mul_nonneg (pow_nonneg (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hτ.1], lt_of_le_of_lt hτ.2 htπ⟩).le _) (hf_nn τ hτ))
    ⟨t / 2, ⟨by linarith, by linarith⟩, mul_pos (pow_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith⟩) (n - 1)) hf_mid⟩

private theorem sphereTubeExitTime_props {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n : ℕ) : ∀ k,
      ContDiffOn ℝ ∞ (sphereTubeExitTime δ n k) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        sphereTubeExitTime δ n k (-r) = sphereTubeExitTime δ n k r) ∧
      (∀ r ∈ Ico 0 δ, 0 < sphereTubeExitTime δ n k r) := by
  let Iπ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hπ : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have h0 : (0 : ℝ) ∈ Iπ := ⟨neg_lt_zero.mpr hπ, hπ⟩
  have hδ_mem : δ ∈ Iπ := ⟨by linarith, hδπ⟩
  have hcos_pos : ∀ t ∈ Iπ, 0 < Real.cos t := fun _ ht ↦ Real.cos_pos_of_mem_Ioo ht
  have hcos_cd : ContDiffOn ℝ ∞ (fun t ↦ (Real.cos t) ^ (n - 1)) Iπ :=
    (Real.contDiff_cos.pow (n - 1)).contDiffOn
  intro k; induction k with
  | zero =>
    exact ⟨contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ zero_lt_one⟩
  | succ k ih =>
    obtain ⟨hcd_k, heven_k, hpos_k⟩ := ih
    let m : ℝ → ℝ := fun τ ↦ (Real.cos τ) ^ (n - 1) * sphereTubeExitTime δ n k τ
    let F : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, m τ
    let g : ℝ → ℝ := fun t ↦ F t / (Real.cos t) ^ (n - 1)
    have hF_odd : ∀ t ∈ Iπ, F (-t) = -F t := fun t ht ↦ by
      have h1 : F (-t) = ∫ τ in t..0, m (-τ) := by
        rw [show F (-t) = ∫ τ in (0 : ℝ)..(-t), m τ from rfl,
          intervalIntegral.integral_comp_neg (a := t) (b := 0) m]; simp
      have hc : EqOn (fun τ ↦ m (-τ)) m (uIcc t 0) := fun τ hτ ↦ by
        simp only [m, Real.cos_neg, heven_k τ (uIcc_subset_Ioo_of_mem ht h0 hτ)]
      rw [h1, intervalIntegral.integral_congr hc, intervalIntegral.integral_symm]
    have hg_cd : ContDiffOn ℝ ∞ g Iπ :=
      (contDiffOn_primitive_Ioo hπ (hcos_cd.mul hcd_k)).div hcos_cd
        fun t ht ↦ pow_ne_zero (n - 1) (hcos_pos t ht).ne'
    have hderiv_u : ∀ r ∈ Iπ,
        HasDerivAt (sphereTubeExitTime δ n (k + 1)) (-(((k : ℝ) + 1) * g r)) r := by
      intro r hr
      have heq : sphereTubeExitTime δ n (k + 1) = fun t ↦ -(((k : ℝ) + 1) * ∫ s in δ..t, g s) :=
        funext fun t ↦ by rw [sphereTubeExitTime_succ, intervalIntegral.integral_symm δ t]; ring
      rw [heq]
      exact ((hasDerivAt_integral_Ioo hδ_mem hr hg_cd.continuousOn).const_mul ((k : ℝ) + 1)).neg
    have hcd_succ : ContDiffOn ℝ ∞ (sphereTubeExitTime δ n (k + 1)) Iπ :=
      (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨fun r hr ↦ (hderiv_u r hr).differentiableAt.differentiableWithinAt,
          (contDiffOn_const.mul hg_cd).neg.congr fun r hr ↦ (hderiv_u r hr).deriv⟩
    have heven_succ : ∀ r ∈ Iπ,
        sphereTubeExitTime δ n (k + 1) (-r) = sphereTubeExitTime δ n (k + 1) r := fun r hr ↦ by
      have h1 : IntervalIntegrable g volume (-r) 0 := (hg_cd.continuousOn.mono
        (uIcc_subset_Ioo_of_mem ⟨by linarith [hr.2], by linarith [hr.1]⟩ h0)).intervalIntegrable
      have h2 : IntervalIntegrable g volume 0 r :=
        (hg_cd.continuousOn.mono (uIcc_subset_Ioo_of_mem h0 hr)).intervalIntegrable
      have h3 : IntervalIntegrable g volume r δ :=
        (hg_cd.continuousOn.mono (uIcc_subset_Ioo_of_mem hr hδ_mem)).intervalIntegrable
      have hneg : ∫ t in (-r)..0, g t = ∫ t in (0 : ℝ)..r, g (-t) := by
        rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r) g, neg_zero]
      have hc : EqOn (fun t ↦ g (-t)) (fun t ↦ -g t) (uIcc 0 r) := fun t ht ↦ by
        simp only [g, Real.cos_neg, hF_odd t (uIcc_subset_Ioo_of_mem h0 hr ht)]; ring
      have hz : ∫ t in (-r)..r, g t = 0 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hneg,
          intervalIntegral.integral_congr hc, intervalIntegral.integral_neg, neg_add_cancel]
      rw [sphereTubeExitTime_succ, sphereTubeExitTime_succ]
      change ((k : ℝ) + 1) * ∫ t in (-r)..δ, g t = ((k : ℝ) + 1) * ∫ t in r..δ, g t
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3, hz, zero_add]
    have hg_pos : ∀ t ∈ Ioc 0 δ, 0 < g t := fun t ht ↦ div_pos
      (integral_cos_mul_pos (n := n) ht.1 (ht.2.trans_lt hδπ) hcd_k.continuousOn
        (fun τ hτ ↦ (lt_or_eq_of_le (hτ.2.trans ht.2)).elim
          (fun hlt ↦ (hpos_k τ ⟨hτ.1.le, hlt⟩).le) fun heq ↦ by
            rw [heq]; rcases k with _ | j
            exacts [zero_le_one, (sphereTubeExitTime_at_endpoint δ n j).ge])
        (hpos_k (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (pow_pos (hcos_pos t ⟨by linarith [ht.1], ht.2.trans_lt hδπ⟩) (n - 1))
    refine ⟨hcd_succ, heven_succ, fun r hr ↦ ?_⟩
    rw [sphereTubeExitTime_succ]
    exact mul_pos (by positivity) (intervalIntegral.integral_pos hr.2
      (hg_cd.continuousOn.mono fun t ht ↦ ⟨by linarith [hr.1, ht.1], ht.2.trans_lt hδπ⟩)
      (fun t ht ↦ (hg_pos t ⟨hr.1.trans_lt ht.1, ht.2⟩).le)
      ⟨(r + δ) / 2, ⟨by linarith [hr.2], by linarith [hr.2]⟩,
        hg_pos ((r + δ) / 2) ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩⟩)

/-- For `0 < δ < π / 2`, `sphereTubeExitTime δ n k` is `C^∞` on `(-π / 2, π / 2)`. -/
theorem contDiffOn_sphereTubeExitTime {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) :
    ContDiffOn ℝ ∞ (sphereTubeExitTime δ n k) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  (sphereTubeExitTime_props hδ₀ hδπ n k).1

/-- For `0 < δ < π / 2`, `sphereTubeExitTime δ n k` is even on `(-π / 2, π / 2)`. -/
theorem sphereTubeExitTime_neg {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) {r : ℝ} (hr : r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sphereTubeExitTime δ n k (-r) = sphereTubeExitTime δ n k r :=
  (sphereTubeExitTime_props hδ₀ hδπ n k).2.1 r hr

/-- For `0 < δ < π / 2`, `sphereTubeExitTime δ n k |r| = sphereTubeExitTime δ n k r`
when `|r| < π / 2`. -/
theorem sphereTubeExitTime_abs {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) {r : ℝ} (hr : |r| < Real.pi / 2) :
    sphereTubeExitTime δ n k |r| = sphereTubeExitTime δ n k r :=
  (le_total 0 r).elim (fun h ↦ by rw [abs_of_nonneg h]) fun h ↦ by
    rw [abs_of_nonpos h]; exact sphereTubeExitTime_neg hδ₀ hδπ n k (abs_lt.mp hr)

/-- For `0 < δ < π / 2`, `sphereTubeExitTime δ n k` is strictly positive on `[0, δ)`. -/
theorem sphereTubeExitTime_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) {r : ℝ} (hr : r ∈ Ico 0 δ) : 0 < sphereTubeExitTime δ n k r :=
  (sphereTubeExitTime_props hδ₀ hδπ n k).2.2 r hr

/-- Explicit derivative formula for `sphereTubeExitTime δ n (k + 1)` on `(-π / 2, π / 2)`. -/
theorem deriv_sphereTubeExitTime_eq {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) {r : ℝ} (hr : r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv (sphereTubeExitTime δ n (k + 1)) r = -((k + 1 : ℝ) / (Real.cos r) ^ (n - 1)) *
      ∫ τ in (0 : ℝ)..r, (Real.cos τ) ^ (n - 1) * sphereTubeExitTime δ n k τ := by
  let g : ℝ → ℝ := fun t ↦
    (∫ τ in (0 : ℝ)..t, (Real.cos τ) ^ (n - 1) * sphereTubeExitTime δ n k τ) /
      (Real.cos t) ^ (n - 1)
  have hg_cont : ContinuousOn g (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (contDiffOn_primitive_Ioo (half_pos Real.pi_pos) (((Real.contDiff_cos.pow
      (n - 1)).contDiffOn).mul (contDiffOn_sphereTubeExitTime hδ₀ hδπ n k))).continuousOn.div
      ((Real.continuous_cos.pow (n - 1)).continuousOn)
      fun t ht ↦ pow_ne_zero (n - 1) (Real.cos_pos_of_mem_Ioo ht).ne'
  have heq : sphereTubeExitTime δ n (k + 1) = fun t ↦ -(((k : ℝ) + 1) * ∫ s in δ..t, g s) :=
    funext fun t ↦ by rw [sphereTubeExitTime_succ, intervalIntegral.integral_symm δ t]; ring
  have hd : HasDerivAt (sphereTubeExitTime δ n (k + 1)) (-(((k : ℝ) + 1) * g r)) r := by
    rw [heq]
    exact ((hasDerivAt_integral_Ioo ⟨by linarith, hδπ⟩ hr hg_cont).const_mul ((k : ℝ) + 1)).neg
  exact hd.deriv.trans (by dsimp only [g]; ring)

/-- For `0 < δ < π / 2`, `deriv (sphereTubeExitTime δ n (k + 1))` is strictly negative
on `(0, δ)`. -/
theorem deriv_sphereTubeExitTime_neg {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (n k : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 δ) :
    deriv (sphereTubeExitTime δ n (k + 1)) r < 0 := by
  have hr_mem := mem_Iπ_of_nonneg_lt hδπ.le hr.1.le hr.2
  rw [deriv_sphereTubeExitTime_eq hδ₀ hδπ n k hr_mem, neg_mul, neg_lt_zero]
  exact mul_pos (div_pos (by positivity) (pow_pos (Real.cos_pos_of_mem_Ioo hr_mem) (n - 1)))
    (integral_cos_mul_pos hr.1 (hr.2.trans hδπ)
      (contDiffOn_sphereTubeExitTime hδ₀ hδπ n k).continuousOn (fun τ hτ ↦
        (sphereTubeExitTime_pos hδ₀ hδπ n k ⟨hτ.1.le, hτ.2.trans_lt hr.2⟩).le)
      (sphereTubeExitTime_pos hδ₀ hδπ n k ⟨by linarith [hr.1], by linarith [hr.2]⟩))

end SphereTubeExitTimeAPI

/-- A radius `δ > 0` is **focal-free** for a subset `S : Set M` if `s_M(x) = infDist(x, S)`
is `C^∞` with unit gradient on `openMetricTube M S δ \ S`, admits a smooth local signed
distance `ρ` (`s_M = |ρ|`, `‖∇ρ‖ = 1`) around every point of `S`, and every
`x ∈ openMetricTube M S δ \ S` is reached by a unit-speed normal gradient curve
`γ : [0, δ) → M` starting on `S` with `s_M(γ s) = s` and `ρ(γ s) = s` for small `s ≥ 0`. -/
def IsFocalFreeTubeRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Set M) (δ : ℝ) : Prop :=
  0 < δ ∧
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ Metric.infDist x S) (openMetricTube M S δ \ S) ∧
    (∀ x ∈ openMetricTube M S δ \ S,
      ‖mgradient I (fun y ↦ Metric.infDist y S) x‖ = 1) ∧
    (∀ p ∈ S, ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ρ p ∧
      ∀ᶠ y in 𝓝 p, ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) ∧
    (∀ x ∈ openMetricTube M S δ \ S, ∃ (γ : ℝ → M) (ρ : M → ℝ),
      γ 0 ∈ S ∧ γ (Metric.infDist x S) = x ∧ ContMDiffOn 𝓘(ℝ) I ∞ γ (Ico 0 δ) ∧
      (∀ s ∈ Ico 0 δ, Metric.infDist (γ s) S = s) ∧
      (∀ s ∈ Ioo 0 δ,
        curveVelocity I γ s = mgradient I (fun y ↦ Metric.infDist y S) (γ s)) ∧
      ContMDiffAt I 𝓘(ℝ) ∞ ρ (γ 0) ∧
      (∀ᶠ y in 𝓝 (γ 0), ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) ∧
      (∀ᶠ s in 𝓝[≥] 0, ρ (γ s) = s))

/-- Characterization equivalence for `IsFocalFreeTubeRadius`. -/
@[simp] theorem isFocalFreeTubeRadius_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Set M) (δ : ℝ) :
    IsFocalFreeTubeRadius I M S δ ↔
      0 < δ ∧
        ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ Metric.infDist x S) (openMetricTube M S δ \ S) ∧
        (∀ x ∈ openMetricTube M S δ \ S,
          ‖mgradient I (fun y ↦ Metric.infDist y S) x‖ = 1) ∧
        (∀ p ∈ S, ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ρ p ∧
          ∀ᶠ y in 𝓝 p, ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) ∧
        (∀ x ∈ openMetricTube M S δ \ S, ∃ (γ : ℝ → M) (ρ : M → ℝ),
          γ 0 ∈ S ∧ γ (Metric.infDist x S) = x ∧
          ContMDiffOn 𝓘(ℝ) I ∞ γ (Ico 0 δ) ∧
          (∀ s ∈ Ico 0 δ, Metric.infDist (γ s) S = s) ∧
          (∀ s ∈ Ioo 0 δ,
            curveVelocity I γ s = mgradient I (fun y ↦ Metric.infDist y S) (γ s)) ∧
          ContMDiffAt I 𝓘(ℝ) ∞ ρ (γ 0) ∧
          (∀ᶠ y in 𝓝 (γ 0), ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) ∧
          (∀ᶠ s in 𝓝[≥] 0, ρ (γ s) = s)) := Iff.rfl

section LocalExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_contMDiffMap_of_contMDiffAt {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : x ∈ U) (_ : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ) 2 f y)
      (F : ContMDiffMap I 𝓘(ℝ) M ℝ 2), (F : M → ℝ) =ᶠ[𝓝 x] f := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (n := ((2 : ℕ∞) : ℕ∞ω)) (by simp)).mp
      (hf.of_le (by simp : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)))
  obtain ⟨F, hF⟩ := (show ContMDiffOn I 𝓘(ℝ) (2 : ℕ∞) f U from
    fun y hy ↦ (hU_sub hy).contMDiffWithinAt).exists_contMDiffMap_eventuallyEq
    (hU_open.mem_nhds hxU)
  exact ⟨U, hU_open, hxU, hU_sub, F, hF⟩

end LocalExtension

section MinimalTubeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem sphereTubeExitTime_comp_infDist_eventuallyEq_signedDist
    {S : Set M} {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi / 2) (n k : ℕ)
    {ρ : M → ℝ} {p : M} (hp : p ∈ S) (hρ_cd : ContMDiffAt I 𝓘(ℝ) ∞ ρ p)
    (hρ_eik : ∀ᶠ y in 𝓝 p, ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) :
    ρ p = 0 ∧ (fun y ↦ sphereTubeExitTime δ n k (Metric.infDist y S)) =ᶠ[𝓝 p]
      (sphereTubeExitTime δ n k ∘ ρ) := by
  have hρp : ρ p = 0 := abs_eq_zero.mp (by
    rw [← hρ_eik.self_of_nhds.2]; exact Metric.infDist_zero_of_mem hp)
  refine ⟨hρp, ?_⟩
  filter_upwards [hρ_eik, hρ_cd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
    rw [hρp]; exact mem_Iπ_of_nonneg_lt (le_refl _) le_rfl (half_pos Real.pi_pos)))] with
    y ⟨_, hy_dist⟩ hy_bd
  change sphereTubeExitTime δ n k (Metric.infDist y S) = sphereTubeExitTime δ n k (ρ y)
  rw [hy_dist, sphereTubeExitTime_abs hδ₀ hδπ n k (abs_lt.mpr hy_bd)]

private theorem contMDiffOn_sphereTubeExitTime_comp_infDist
    {S : Set M} (hS : IsClosed S) {δ : ℝ} (hδπ : δ < Real.pi / 2)
    (hff : IsFocalFreeTubeRadius I M S δ) (n k : ℕ) :
    ContMDiffOn I 𝓘(ℝ) 2 (fun x ↦ sphereTubeExitTime δ n k (Metric.infDist x S))
      (openMetricTube M S δ) := by
  intro x hx; by_cases hxS : x ∈ S
  · obtain ⟨ρ, hρ_cd, hρ_eik⟩ := hff.2.2.2.1 x hxS
    obtain ⟨hρx, hev⟩ := sphereTubeExitTime_comp_infDist_eventuallyEq_signedDist
      hff.1 hδπ n k hxS hρ_cd hρ_eik
    have hmem : ρ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [hρx]; exact mem_Iπ_of_nonneg_lt (le_refl _) le_rfl (half_pos Real.pi_pos)
    exact (((((contDiffOn_sphereTubeExitTime hff.1 hδπ n k).contDiffAt
      (isOpen_Ioo.mem_nhds hmem)).contMDiffAt.comp x hρ_cd).of_le
      (by simp)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · exact ((((contDiffOn_sphereTubeExitTime hff.1 hδπ n k).contDiffAt (isOpen_Ioo.mem_nhds
      (mem_Iπ_of_nonneg_lt hδπ.le Metric.infDist_nonneg hx))).contMDiffAt.comp x
      (hff.2.1.contMDiffAt (((isOpen_openMetricTube S δ).sdiff hS).mem_nhds ⟨hx, hxS⟩))).of_le
      (by simp)).contMDiffWithinAt

/-- Along a minimal hypersurface `S`, any local smooth signed distance `ρ` satisfies
`Δ_M ρ p = 0`. -/
theorem laplaceBeltrami_signedDist_eq_zero_of_isClosedMinimalSubmanifold
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {ρ : M → ℝ} {p : M} (hp : p ∈ S) (hρ : ContMDiffAt I 𝓘(ℝ) ∞ ρ p)
    (hρ_eik : ∀ᶠ y in 𝓝 p, ‖mgradient I ρ y‖ = 1 ∧ Metric.infDist y S = |ρ y|) :
    laplaceBeltrami I ρ p = 0 := by
  rw [isClosedMinimalSubmanifold_iff] at hmin
  rcases hmin with ⟨X, i1, i2, i3, i4, i5, i6, i7, i8, f, hf, rfl, hH⟩
  let _ := i1; let _ := i2; let _ := i3; let _ := i4; let _ := i5
  let _ := i6; let _ := i7; let _ := i8; obtain ⟨x₀, rfl⟩ := hp
  have hcodim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) + 1 := by
    rw [hn, finrank_euclideanSpace_fin]; omega
  have hcomp_zero : ρ ∘ f =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
    (hf.contMDiff.continuous.continuousAt.tendsto.eventually hρ_eik).mono fun z ⟨_, hz⟩ ↦ by
      rw [Metric.infDist_zero_of_mem (Set.mem_range_self z)] at hz; exact abs_eq_zero.mp hz.symm
  have hρ2 : ContMDiffAt I 𝓘(ℝ) 2 ρ (f x₀) := hρ.of_le (by simp)
  have hν_mem : mgradient I ρ (f x₀) ∈
      (LinearMap.range (mfderiv (𝓡 (n - 1)) I f x₀).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩; rw [real_inner_comm, inner_mgradient]
    change (mvfderiv I ρ (f x₀)) ((mfderiv (𝓡 (n - 1)) I f x₀) w) = 0
    rw [← ContinuousLinearMap.comp_apply,
      ← mvfderiv_comp x₀ (hρ2.mdifferentiableAt (by simp))
        (hf.contMDiff.mdifferentiableAt (by simp)), hcomp_zero.mvfderiv_eq, mvfderiv_const,
      zero_apply]
  have hlap_tang : laplaceBeltrami (𝓡 (n - 1)) (ρ ∘ f) x₀ = 0 := by
    by_cases h1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))
    · rw [laplaceBeltrami_congr_of_eventuallyEq hcomp_zero
        (hρ2.comp x₀ (hf.contMDiff.of_le (by simp)).contMDiffAt) contMDiffAt_const,
        laplaceBeltrami_const]
    · rw [laplaceBeltrami_eq_sum_hessian (𝓡 (n - 1)) (ρ ∘ f) x₀
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (n - 1)) x₀))]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 ((by
        rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega :
          Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀) = 0) ▸ i)
  have hsc_zero : scalarMeanCurvature (𝓡 (n - 1)) I f x₀ (mgradient I ρ (f x₀)) = 0 := by
    have hdiag : ∀ u, manifoldSecondFundamentalForm (𝓡 (n - 1)) I f x₀ u u =
        immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f x₀ u := fun u ↦ by
      rw [manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
        (hf.contMDiff.of_le (by simp)).contMDiffAt u, immersionSecondFundamentalFormDiag_def]
    simp only [scalarMeanCurvature_def, scalarSecondFundamentalForm_def, hdiag,
      Finset.sum_neg_distrib]
    rw [← sum_inner, ← immersionMeanCurvature_def, hH x₀, inner_zero_left, neg_zero]
  rw [laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
      (hf.isIsometricImmersion.of_le (by simp)) hρ2 hcodim hν_mem hρ_eik.self_of_nhds.1,
    hlap_tang, hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1) hρ2
      (hρ_eik.mono fun _ hy ↦ by dsimp only; rw [hy.1, one_pow]) _,
    hsc_zero, zero_add, zero_add, zero_mul]

/-- **Radial Laplacian chain rule** for `s_M(x) = infDist(x, S)` on a focal-free open tube. -/
theorem laplaceBeltrami_comp_infDist
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : Set M} (hS : IsClosed S) {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {x : M} (hx : x ∈ openMetricTube M S δ \ S) (hfx : Metric.infDist x S ∈ s) :
    laplaceBeltrami I (fun y ↦ f (Metric.infDist y S)) x =
      deriv (deriv f) (Metric.infDist x S) +
        laplaceBeltrami I (fun y ↦ Metric.infDist y S) x * deriv f (Metric.infDist x S) := by
  have hs_at : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ Metric.infDist y S) x :=
    (hff.2.1.contMDiffAt (((isOpen_openMetricTube S δ).sdiff hS).mem_nhds hx)).of_le (by simp)
  have hf_at : ContDiffAt ℝ 2 f (Metric.infDist x S) :=
    (hf.contDiffAt (hs.mem_nhds hfx)).of_le (by simp)
  rw [show (fun y ↦ f (Metric.infDist y S)) = f ∘ (fun y ↦ Metric.infDist y S) from rfl,
    laplaceBeltrami_comp_of_contDiffAt (I := I) (f := fun y ↦ Metric.infDist y S) hf_at hs_at,
    hff.2.2.1 x hx, one_pow, mul_one]; ring

section T2

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]

private theorem orthonormalBasis_extend_unit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
    (hdim : Module.finrank ℝ V = d + 1) {v : V} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Option (Fin d)) ℝ V, b none = v := by
  have horth_fin : Module.finrank ℝ (Submodule.span ℝ {v})ᗮ = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 :=
      finrank_span_singleton fun h ↦ by rw [h, norm_zero] at hv; norm_num at hv
    omega
  let bOrth := (stdOrthonormalBasis ℝ (Submodule.span ℝ {v})ᗮ).reindex (finCongr horth_fin)
  let e : Option (Fin d) → V := Option.elim' v (fun i ↦ (bOrth i).1)
  have he : Orthonormal ℝ e :=
    ⟨fun k ↦ by cases k <;> [exact hv; exact bOrth.orthonormal.1 _], fun k l hkl ↦ by
      cases k <;> cases l
      · exact absurd rfl hkl
      · exact (bOrth _).2 v (Submodule.mem_span_singleton_self v)
      · rw [real_inner_comm]; exact (bOrth _).2 v (Submodule.mem_span_singleton_self v)
      · exact bOrth.orthonormal.2 fun h ↦ hkl (congrArg some h)⟩
  let bRaw := basisOfLinearIndependentOfCardEqFinrank he.linearIndependent
    (by rw [Fintype.card_option, Fintype.card_fin, hdim])
  exact ⟨bRaw.toOrthonormalBasis (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact he),
    by simp [Basis.coe_toOrthonormalBasis, bRaw, coe_basisOfLinearIndependentOfCardEqFinrank, e]⟩

/-- **Minimal hypersurface mean curvature comparison.** -/
theorem neg_laplaceBeltrami_infDist_ge_tan {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ ≤ Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w) :
    ∀ x ∈ openMetricTube M S δ \ S,
      ((n : ℝ) - 1) * Real.tan (Metric.infDist x S) ≤
        -laplaceBeltrami I (fun y ↦ Metric.infDist y S) x := by
  have hU_open := (isOpen_openMetricTube S δ).sdiff hmin.isClosed
  let s_M : M → ℝ := fun y ↦ Metric.infDist y S
  by_cases hn_eq : n = 1
  · subst hn_eq; intro x hx; simp only [Nat.cast_one, sub_self, zero_mul, neg_nonneg]
    obtain ⟨b, hb⟩ := orthonormalBasis_extend_unit (V := TangentSpace I x) (d := 0)
      (by rw [TauCeti.finrank_tangentSpace, hn]) (hff.2.2.1 x hx)
    have hsq : (fun y ↦ ‖mgradient I s_M y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ by
        dsimp only; rw [hff.2.2.1 y hy, one_pow]
    rw [laplaceBeltrami_eq_sum_hessian I s_M x b, Fintype.sum_option, hb,
      hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1)
        ((hff.2.1.contMDiffAt (hU_open.mem_nhds hx)).of_le (by simp)) hsq _]; simp
  · have hdim_e : 1 ≤ Module.finrank ℝ E := hn.symm ▸ hn1
    have hd_pos : (0 : ℝ) < (n : ℝ) - 1 := by exact_mod_cast (by omega : 0 < n - 1)
    intro x hx
    obtain ⟨γ, ρ, hγ0, hγx, hγ_cd, hγ_dist, hγ_vel, hρ_cd, hρ_eik, hργ⟩ :=
      hff.2.2.2.2 x hx
    let h : ℝ → ℝ := fun s ↦ if s = 0 then 0 else -laplaceBeltrami I s_M (γ s)
    have h_pos_eq : ∀ s ∈ Ioo 0 δ, h s = -laplaceBeltrami I s_M (γ s) :=
      fun s hs ↦ by simp [h, hs.1.ne']
    have h_tend0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨U_ρ, hU_ρ_open, hp_mem, hU_ρ_sub, G, hG⟩ :=
        exists_contMDiffMap_of_contMDiffAt hρ_cd
      have hG_lap_0 : -laplaceBeltrami I G (γ 0) = 0 := by
        rw [laplaceBeltrami_congr_of_eventuallyEq hG G.contMDiff.contMDiffAt
            (hρ_cd.of_le (by simp)),
          laplaceBeltrami_signedDist_eq_zero_of_isClosedMinimalSubmanifold hn hn1 hmin hγ0 hρ_cd
            hρ_eik, neg_zero]
      have hγ_cont0 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
        have h0 := (hγ_cd.continuousOn.continuousWithinAt ⟨le_rfl, hff.1⟩).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Ico_self)
        rwa [nhdsWithin_Ioo_eq_nhdsGT hff.1] at h0
      refine (by simpa [hG_lap_0] using ((continuous_laplaceBeltrami
        G.contMDiff).continuousAt.tendsto.comp hγ_cont0).neg :
        Tendsto (fun s ↦ -laplaceBeltrami I G (γ s)) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hff.1,
        hργ.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self),
        hγ_cont0.eventually hρ_eik.eventually_nhds, hγ_cont0.eventually hG.eventuallyEq_nhds,
        hγ_cont0.eventually (hU_ρ_open.mem_nhds hp_mem)] with s hs_mem _ hs_eik hs_G hs_U
      have hs_M_eq : s_M =ᶠ[𝓝 (γ s)] ρ := (hs_eik.and
        ((hU_ρ_sub _ hs_U).continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds (by linarith [hs_mem.1] : 0 < ρ (γ s))))).mono
        fun y ⟨h1, h2⟩ ↦ by change Metric.infDist y S = ρ y; rw [h1.2, abs_of_pos h2]
      rw [h_pos_eq s hs_mem, neg_inj]
      exact laplaceBeltrami_congr_of_eventuallyEq (hs_G.trans hs_M_eq.symm)
        G.contMDiff.contMDiffAt ((hU_ρ_sub _ hs_U).congr_of_eventuallyEq hs_M_eq)
    have hh_deriv : ∀ s ∈ Ioo 0 δ, ∃ h', HasDerivAt h h' s ∧
        h s ^ 2 / ((n : ℝ) - 1) + ((n : ℝ) - 1) ≤ h' := fun s hs ↦ by
      have hγs_mem : γ s ∈ openMetricTube M S δ \ S :=
        ⟨by simpa [mem_openMetricTube, hγ_dist s (Ioo_subset_Ico_self hs)] using hs.2,
          fun hm ↦ by
            have h0 := Metric.infDist_zero_of_mem hm
            rw [hγ_dist s (Ioo_subset_Ico_self hs)] at h0; linarith [hs.1]⟩
      obtain ⟨F, hF⟩ := hff.2.1.exists_contMDiffMap_eventuallyEq (hU_open.mem_nhds hγs_mem)
      have hF_lap := laplaceBeltrami_congr_of_eventuallyEq hF
        (F.contMDiff.of_le (by simp)).contMDiffAt
        ((hff.2.1.contMDiffAt (hU_open.mem_nhds hγs_mem)).of_le (by simp))
      have hF_grad := mgradient_eq_of_eventuallyEq (I := I) hF
      have hF_norm : ‖mgradient I F (γ s)‖ = 1 := hF_grad ▸ hff.2.2.1 (γ s) hγs_mem
      have hF_sq : (fun y ↦ ‖mgradient I F y‖ ^ 2) =ᶠ[𝓝 (γ s)] fun _ ↦ (1 : ℝ) :=
        (hF.eventuallyEq_nhds.and (hU_open.mem_nhds hγs_mem)).mono fun y ⟨hy, hyU⟩ ↦ by
          dsimp only; rw [mgradient_eq_of_eventuallyEq (I := I) hy, hff.2.2.1 y hyU, one_pow]
      obtain ⟨b, hb⟩ := orthonormalBasis_extend_unit (V := TangentSpace I (γ s)) (d := n - 1)
        (by rw [TauCeti.finrank_tangentSpace, hn]; omega) hF_norm
      have hboch := laplaceBeltrami_norm_sq_mgradient F.contMDiff (γ s) b
      rw [← laplaceBeltrami_congr_of_eventuallyEq hF_sq.symm contMDiffAt_const
          (contMDiffAt_const.congr_of_eventuallyEq hF_sq),
        laplaceBeltrami_const] at hboch
      have hhess_none : hessian I F (γ s) (b none) (b none) = 0 := by
        rw [hb]; exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1)
          (F.contMDiff.of_le (by simp)).contMDiffAt hF_sq (mgradient I F (γ s))
      have hcs_diag : (laplaceBeltrami I s_M (γ s)) ^ 2 ≤ ((n : ℝ) - 1) *
          ∑ i : Fin (n - 1), hessian I F (γ s) (b (some i)) (b (some i)) ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin (n - 1) ↦ hessian I F (γ s) (b (some i)) (b (some i)))
        have hsum : ∑ i : Fin (n - 1), hessian I F (γ s) (b (some i)) (b (some i)) =
            laplaceBeltrami I s_M (γ s) := by
          rw [← hF_lap, laplaceBeltrami_eq_sum_hessian I F (γ s) b, Fintype.sum_option,
            hhess_none, zero_add]
        rwa [hsum, Finset.card_univ, Fintype.card_fin, Nat.cast_pred hn1] at hcs
      have hhess_le : ∑ i : Fin (n - 1), hessian I F (γ s) (b (some i)) (b (some i)) ^ 2 ≤
          ∑ i : Option (Fin (n - 1)),
            ∑ j : Option (Fin (n - 1)), hessian I F (γ s) (b i) (b j) ^ 2 := by
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun j ↦ hessian I F (γ s) (b (some i)) (b j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (some i)))
      have hRic_s : (n : ℝ) - 1 ≤ (leviCivitaConnection I M).ricciTensor (γ s)
          (mgradient I F (γ s)) (mgradient I F (γ s)) := by
        simpa [hF_norm] using hRic (γ s) (mgradient I F (γ s))
      have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
        ((hγ_cd.mono Ioo_subset_Ico_self).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
          (by simp)
      have hh_ev : h =ᶠ[𝓝 s] fun t ↦ -laplaceBeltrami I F (γ t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs,
          hγ_diff.continuousAt.tendsto.eventually hF.symm.eventuallyEq_nhds,
          hγ_diff.continuousAt.tendsto.eventually (hU_open.mem_nhds hγs_mem)] with t ht htF htU
        rw [h_pos_eq t ht, neg_inj]
        exact laplaceBeltrami_congr_of_eventuallyEq htF
          ((hff.2.1.contMDiffAt (hU_open.mem_nhds htU)).of_le (by simp))
          (F.contMDiff.of_le (by simp)).contMDiffAt
      have hd_h :
          HasDerivAt h (-mvfderiv I (laplaceBeltrami I F) (γ s) (mgradient I F (γ s))) s := by
        rw [hF_grad, ← hγ_vel s hs]
        exact ((hasDerivAt_comp_curve ((contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞)
          (by simp) (by simp) (F.contMDiff.of_le (by simp))).mdifferentiable one_ne_zero (γ s))
          (hasMFDerivAt_curveVelocity hγ_diff)).neg).congr_of_eventuallyEq hh_ev
      have hdiv_le : h s ^ 2 / ((n : ℝ) - 1) ≤ ∑ i : Option (Fin (n - 1)),
          ∑ j : Option (Fin (n - 1)), hessian I F (γ s) (b i) (b j) ^ 2 := by
        rw [h_pos_eq s hs, neg_sq]; exact ((div_le_iff₀' hd_pos).mpr hcs_diag).trans hhess_le
      exact ⟨_, hd_h, by linarith⟩
    have hh_cont : ContinuousOn h (Ico 0 δ) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hIco : Ico 0 δ = insert 0 (Ioo 0 δ) := by
          ext t; exact ⟨fun ht ↦ ht.1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, ht.2⟩), fun ht ↦
            ht.elim (by rintro rfl; exact ⟨le_rfl, hff.1⟩) (fun h ↦ ⟨h.1.le, h.2⟩)⟩
        rw [ContinuousWithinAt, show h 0 = 0 by simp [h], hIco, nhdsWithin_insert]
        exact Filter.tendsto_sup.mpr ⟨by simpa [h] using tendsto_pure_nhds h 0,
          h_tend0.mono_left (nhdsWithin_mono 0 Ioo_subset_Ioi_self)⟩
      · exact (hh_deriv s ⟨hs_pos, hs.2⟩).choose_spec.1.continuousAt.continuousWithinAt
    have hx_mem : Metric.infDist x S ∈ Ioo 0 δ :=
      ⟨(hmin.isClosed.notMem_iff_infDist_pos hmin.nonempty).mp hx.2, hx.1⟩
    simpa only [h_pos_eq _ hx_mem, hγx] using tan_le_of_riccati_le hff.1 hδπ hd_pos hh_cont
      (by simp [h]) hh_deriv (Metric.infDist x S) (Ioo_subset_Ico_self hx_mem)

private theorem subsolution_sphereTubeExitTime_comp_infDist
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (m : ℕ) {x : M} (hx : x ∈ openMetricTube M S δ) :
    0 ≤ laplaceBeltrami I (fun y ↦ sphereTubeExitTime δ n (m + 1) (Metric.infDist y S)) x +
      ((m + 1 : ℕ) : ℝ) * sphereTubeExitTime δ n m (Metric.infDist x S) := by
  by_cases hxS : x ∈ S
  · obtain ⟨ρ, hρ_cd, hρ_eik⟩ := hff.2.2.2.1 x hxS
    obtain ⟨hρx, hev⟩ := sphereTubeExitTime_comp_infDist_eventuallyEq_signedDist
      hff.1 hδπ n (m + 1) hxS hρ_cd hρ_eik
    have h0_mem := mem_Iπ_of_nonneg_lt (le_refl _) le_rfl (half_pos Real.pi_pos)
    have hst_at : ContDiffAt ℝ 2 (sphereTubeExitTime δ n (m + 1)) (ρ x) :=
      ((contDiffOn_sphereTubeExitTime hff.1 hδπ n (m + 1)).contDiffAt
        (isOpen_Ioo.mem_nhds (by rw [hρx]; exact h0_mem))).of_le (by simp)
    rw [laplaceBeltrami_congr_of_eventuallyEq hev
        ((contMDiffOn_sphereTubeExitTime_comp_infDist hmin.isClosed hδπ hff n (m + 1)).contMDiffAt
          ((isOpen_openMetricTube S δ).mem_nhds hx))
        (hst_at.contMDiffAt.comp x (hρ_cd.of_le (by simp))),
      laplaceBeltrami_comp_of_contDiffAt hst_at (hρ_cd.of_le (by simp)),
      hρ_eik.self_of_nhds.1, one_pow, mul_one,
      laplaceBeltrami_signedDist_eq_zero_of_isClosedMinimalSubmanifold
        hn hn1 hmin hxS hρ_cd hρ_eik, mul_zero, zero_add, hρx, Metric.infDist_zero_of_mem hxS]
    have hode := sphereTubeExitTime_ode hn1 (by linarith [Real.pi_pos, hff.1]) hδπ m
      h0_mem.1 hff.1.le
    simp only [Real.tan_zero, mul_zero, zero_mul, sub_zero] at hode; push_cast; linarith
  · have hx_mem := mem_Iπ_of_nonneg_lt hδπ.le Metric.infDist_nonneg hx
    rw [laplaceBeltrami_comp_infDist hmin.isClosed hff isOpen_Ioo
      (contDiffOn_sphereTubeExitTime hff.1 hδπ n (m + 1)) ⟨hx, hxS⟩ hx_mem]
    have hode := sphereTubeExitTime_ode hn1 (by linarith [Real.pi_pos, hff.1]) hδπ m
      hx_mem.1 hx.le
    have hH_le := neg_laplaceBeltrami_infDist_ge_tan hn hn1 hmin hδπ.le hff hRic x ⟨hx, hxS⟩
    have hmul := mul_le_mul_of_nonpos_right (le_neg.mp hH_le)
      (deriv_sphereTubeExitTime_nonpos hn1 hff.1.le hδπ m Metric.infDist_nonneg hx.le)
    push_cast; linarith

end T2

section BoundarylessT2

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- **Minimal hypersurface Poisson hierarchy tube comparison.** -/
theorem sphereTubeExitTime_le_of_isPoissonHierarchyOn
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcomp_tube : IsCompact (metricTube M S δ))
    (hcomp : ∀ x ∈ openMetricTube M S δ, ¬ connectedComponent x ⊆ openMetricTube M S δ)
    {w : ℕ → M → ℝ} (hw : IsPoissonHierarchyOn I M (openMetricTube M S δ) w) :
    ∀ k ≥ 1, ∀ x ∈ closure (openMetricTube M S δ),
      sphereTubeExitTime δ n k (Metric.infDist x S) ≤ w k x := by
  have hΩ_int := (isOpen_openMetricTube S δ).interior_eq
  have hw0 := (isPoissonHierarchyOn_iff.mp hw).1
  refine le_of_isPoissonHierarchyOn (hn.symm ▸ hn1)
    (hcomp_tube.of_isClosed_subset isClosed_closure (closure_openMetricTube_subset_metricTube S δ))
    (fun x hx ↦ by rw [hΩ_int] at hx ⊢; exact hcomp x hx) hw
    (fun x hx ↦ by rw [hw0 x hx]; simp)
    (fun k _ ↦ (contDiffOn_sphereTubeExitTime hff.1 hδπ n k).continuousOn.comp
      (Metric.continuous_infDist_pt S).continuousOn fun x hx ↦
        ⟨by linarith [Real.pi_pos, Metric.infDist_nonneg (x := x) (s := S)],
          lt_of_le_of_lt (closure_openMetricTube_subset_metricTube S δ hx) hδπ⟩)
    (fun k _ ↦ by
      rw [hΩ_int]
      exact contMDiffOn_sphereTubeExitTime_comp_infDist hmin.isClosed hδπ hff n k)
    (fun k hk x hx ↦ by
      rw [hΩ_int] at hx; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact subsolution_sphereTubeExitTime_comp_infDist hn hn1 hmin hδπ hff hRic m hx)
    (fun k hk x hx ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [mem_metricTubeBoundary.mp (frontier_openMetricTube_subset_metricTubeBoundary S δ hx),
        sphereTubeExitTime_at_endpoint])

/-- **Minimal hypersurface mean-exit tube comparison** (`k = 1`, for any `IsMeanExitFunctionOn`). -/
theorem sphereTubeExitTime_one_le_of_isMeanExitFunctionOn
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcomp_tube : IsCompact (metricTube M S δ))
    (hcomp : ∀ x ∈ openMetricTube M S δ, ¬ connectedComponent x ⊆ openMetricTube M S δ)
    {w : M → ℝ} (hw : IsMeanExitFunctionOn I M (openMetricTube M S δ) w) :
    ∀ x ∈ closure (openMetricTube M S δ),
      sphereTubeExitTime δ n 1 (Metric.infDist x S) ≤ w x := by
  let Ω := openMetricTube M S δ
  let v₁ : M → ℝ := fun y ↦ sphereTubeExitTime δ n 1 (Metric.infDist y S)
  have hdim_e : 1 ≤ Module.finrank ℝ E := hn.symm ▸ hn1
  have hΩ_open := isOpen_openMetricTube S δ; have hΩ_int := hΩ_open.interior_eq
  have hv₁_cont : ContinuousOn v₁ (closure Ω) :=
    (contDiffOn_sphereTubeExitTime hff.1 hδπ n 1).continuousOn.comp
      (Metric.continuous_infDist_pt S).continuousOn fun x hx ↦
        ⟨by linarith [Real.pi_pos, Metric.infDist_nonneg (x := x) (s := S)],
          lt_of_le_of_lt (closure_openMetricTube_subset_metricTube S δ hx) hδπ⟩
  have hv₁_cmd : ContMDiffOn I 𝓘(ℝ) 2 v₁ (interior Ω) := by
    rw [hΩ_int]; exact contMDiffOn_sphereTubeExitTime_comp_infDist hmin.isClosed hδπ hff n 1
  obtain ⟨hw_cont, hw_cmd, hw_lap, hw_bdy⟩ := isMeanExitFunctionOn_iff.mp hw
  refine fun x hx ↦ sub_nonpos.mp (nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure
    hdim_e (hcomp_tube.of_isClosed_subset isClosed_closure
      (closure_openMetricTube_subset_metricTube S δ))
    (fun y hy ↦ by rw [hΩ_int] at hy ⊢; exact hcomp y hy)
    (hv₁_cont.sub hw_cont) (hv₁_cmd.sub hw_cmd) (fun y hy ↦ ?_)
    (fun y hy ↦ by
      change v₁ y - w y ≤ 0; dsimp only [v₁]
      rw [mem_metricTubeBoundary.mp (frontier_openMetricTube_subset_metricTubeBoundary S δ hy),
        sphereTubeExitTime_at_endpoint δ n 0, hw_bdy y hy, sub_self])
    x hx)
  have hyΩ : y ∈ Ω := by rwa [hΩ_int] at hy
  have hv1_lap := subsolution_sphereTubeExitTime_comp_infDist hn hn1 hmin hδπ hff hRic 0 hyΩ
  simp only [zero_add, sphereTubeExitTime_zero, mul_one, Nat.cast_one] at hv1_lap
  change 0 ≤ laplaceBeltrami I (fun z ↦ v₁ z - w z) y
  rw [laplaceBeltrami_sub_at hdim_e (hv₁_cmd.contMDiffAt (isOpen_interior.mem_nhds hy))
    (hw_cmd.contMDiffAt (isOpen_interior.mem_nhds hy))]
  linarith [hw_lap y hy]

/-- **Minimal hypersurface equality rigidity** (`k = 1`, for any `IsMeanExitFunctionOn`). -/
theorem eqOn_sphereTubeExitTime_one_of_eq
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcomp_tube : IsCompact (metricTube M S δ))
    (hcomp : ∀ x ∈ openMetricTube M S δ, ¬ connectedComponent x ⊆ openMetricTube M S δ)
    {w : M → ℝ} (hw : IsMeanExitFunctionOn I M (openMetricTube M S δ) w)
    {x₀ : M} (hx₀ : x₀ ∈ openMetricTube M S δ)
    (heq : w x₀ = sphereTubeExitTime δ n 1 (Metric.infDist x₀ S)) :
    (∀ x ∈ connectedComponentIn (openMetricTube M S δ) x₀,
      w x = sphereTubeExitTime δ n 1 (Metric.infDist x S)) ∧
    (∀ x ∈ connectedComponentIn (openMetricTube M S δ) x₀ \ S,
      -laplaceBeltrami I (fun y ↦ Metric.infDist y S) x =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist x S)) := by
  let Ω := openMetricTube M S δ; let C := connectedComponentIn Ω x₀
  let v₁ : M → ℝ := fun y ↦ sphereTubeExitTime δ n 1 (Metric.infDist y S)
  have hdim_e : 1 ≤ Module.finrank ℝ E := hn.symm ▸ hn1
  have hΩ_open := isOpen_openMetricTube S δ; have hΩ_int := hΩ_open.interior_eq
  have hC_open := isOpen_connectedComponentIn_of_isOpen (I := I) hΩ_open x₀
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω x₀
  have hv₁_cmd := contMDiffOn_sphereTubeExitTime_comp_infDist hmin.isClosed hδπ hff n 1
  obtain ⟨_, hw1_cmd, hw1_lap_eq, _⟩ := isMeanExitFunctionOn_iff.mp hw
  rw [hΩ_int] at hw1_cmd hw1_lap_eq
  have hw1_lap : ∀ x ∈ Ω, laplaceBeltrami I w x = -1 := fun x hxΩ ↦ by
    linarith [hw1_lap_eq x hxΩ]
  have hdiff_zero : ∀ x ∈ C, w x - v₁ x = 0 := by
    refine eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le hdim_e hC_open
      isPreconnected_connectedComponentIn
      ((hw1_cmd.mono hC_sub).sub (hv₁_cmd.mono hC_sub))
      (fun x hx ↦ sub_nonneg.mpr (sphereTubeExitTime_one_le_of_isMeanExitFunctionOn hn hn1 hmin
        hδπ hff hRic hcomp_tube hcomp hw x (subset_closure (hC_sub hx)))) (fun x hx ↦ ?_)
      ⟨x₀, mem_connectedComponentIn hx₀, by linarith⟩
    have hxΩ := hC_sub hx
    have hv1_lap := subsolution_sphereTubeExitTime_comp_infDist hn hn1 hmin hδπ hff hRic 0 hxΩ
    simp only [zero_add, sphereTubeExitTime_zero, mul_one, Nat.cast_one] at hv1_lap
    change laplaceBeltrami I (fun z ↦ w z - v₁ z) x ≤ 0
    rw [laplaceBeltrami_sub_at hdim_e
      (hw1_cmd.contMDiffAt (hΩ_open.mem_nhds hxΩ))
      (hv₁_cmd.contMDiffAt (hΩ_open.mem_nhds hxΩ))]; linarith [hw1_lap x hxΩ]
  refine ⟨fun x hx ↦ sub_eq_zero.mp (hdiff_zero x hx), fun x ⟨hxC, hxS⟩ ↦ ?_⟩
  have hxΩ := hC_sub hxC
  have hlap_eq := laplaceBeltrami_congr_of_eventuallyEq
    (Filter.eventually_of_mem (hC_open.mem_nhds hxC) fun y hy ↦ sub_eq_zero.mp (hdiff_zero y hy))
    (hw1_cmd.contMDiffAt (hΩ_open.mem_nhds hxΩ)) (hv₁_cmd.contMDiffAt (hΩ_open.mem_nhds hxΩ))
  have hx_mem := mem_Iπ_of_nonneg_lt hδπ.le Metric.infDist_nonneg hxΩ
  have hv1_lap := laplaceBeltrami_comp_infDist hmin.isClosed hff isOpen_Ioo
    (contDiffOn_sphereTubeExitTime hff.1 hδπ n 1) ⟨hxΩ, hxS⟩ hx_mem
  have hode := sphereTubeExitTime_ode hn1 (by linarith [Real.pi_pos, hff.1]) hδπ 0
    hx_mem.1 hxΩ.le
  rw [sphereTubeExitTime_zero, zero_add, Nat.cast_zero, zero_add, mul_one] at hode
  have hprod0 : (laplaceBeltrami I (fun y ↦ Metric.infDist y S) x +
      ((n : ℝ) - 1) * Real.tan (Metric.infDist x S)) *
      deriv (sphereTubeExitTime δ n 1) (Metric.infDist x S) = 0 := by
    have h1 : laplaceBeltrami I v₁ x = -1 := hlap_eq.symm.trans (hw1_lap x hxΩ)
    change laplaceBeltrami I (fun y ↦ sphereTubeExitTime δ n 1 (Metric.infDist y S)) x = _ at h1
    rw [hv1_lap] at h1; linarith
  exact (mul_eq_zero.mp hprod0).elim (fun h ↦ by linarith) fun hd0 ↦
    absurd hd0 (deriv_sphereTubeExitTime_neg hff.1 hδπ n 0
      ⟨(hmin.isClosed.notMem_iff_infDist_pos hmin.nonempty).mp hxS, hxΩ⟩).ne

/-- **Minimal hypersurface equality rigidity** (`IsPoissonHierarchyOn` wrapper). -/
theorem eqOn_sphereTubeExitTime_of_eq
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {S : Set M} (hmin : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hδπ : δ < Real.pi / 2) (hff : IsFocalFreeTubeRadius I M S δ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hcomp_tube : IsCompact (metricTube M S δ))
    (hcomp : ∀ x ∈ openMetricTube M S δ, ¬ connectedComponent x ⊆ openMetricTube M S δ)
    {w : ℕ → M → ℝ} (hw : IsPoissonHierarchyOn I M (openMetricTube M S δ) w)
    {x₀ : M} (hx₀ : x₀ ∈ openMetricTube M S δ)
    (heq : w 1 x₀ = sphereTubeExitTime δ n 1 (Metric.infDist x₀ S)) :
    (∀ x ∈ connectedComponentIn (openMetricTube M S δ) x₀,
      w 1 x = sphereTubeExitTime δ n 1 (Metric.infDist x S)) ∧
    (∀ x ∈ connectedComponentIn (openMetricTube M S δ) x₀ \ S,
      -laplaceBeltrami I (fun y ↦ Metric.infDist y S) x =
        ((n : ℝ) - 1) * Real.tan (Metric.infDist x S)) :=
  eqOn_sphereTubeExitTime_one_of_eq hn hn1 hmin hδπ hff hRic hcomp_tube hcomp
    hw.isMeanExitFunctionOn hx₀ heq

end BoundarylessT2

end MinimalTubeComparison

/-- **Tubular volume ratio formula** via the area-volume ODE
(`tubeVolume_eq_mul_integral_cos_pow`). -/
theorem modelTubeVolume_ratio_of_area_ode {n : ℕ} (hn : 1 ≤ n) {δ volS : ℝ}
    (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) {A V : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Icc 0 δ)) (hV_cont : ContinuousOn V (Icc 0 δ))
    (hA0 : A 0 = 2 * volS) (hV0 : V 0 = 0)
    (hV_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt V (A r) r)
    (hA_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt A (-(((n - 1 : ℕ) : ℝ) * Real.tan r) * A r) r) :
    V δ = (volS / unitSphereVolume n) * modelTubeVolume n δ := by
  have hvol :=
    tubeVolume_eq_mul_integral_cos_pow hδ₀ hδπ (n - 1) hA_cont hV_cont hV0 hV_deriv hA_deriv
  rw [hvol, hA0, modelTubeVolume_def]; field_simp [(unitSphereVolume_pos hn).ne']

end MetricTubes

/-! ### 2. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Euclidean `ℝ` focal-free tube witness.** -/
theorem isFocalFreeTubeRadius_real_zero :
    IsFocalFreeTubeRadius 𝓘(ℝ) ℝ ({0} : Set ℝ) (1 / 2) := by
  have hmgrad_id (x : ℝ) : mgradient 𝓘(ℝ) id x = (1 : ℝ) := by
    rw [mgradient_eq_gradient]
    apply (InnerProductSpace.toDual ℝ ℝ).injective; ext; simp [gradient]
  have hmgrad_neg (x : ℝ) : mgradient 𝓘(ℝ) (-id) x = (-1 : ℝ) := by
    rw [mgradient_eq_gradient]
    apply (InnerProductSpace.toDual ℝ ℝ).injective; ext; simp [gradient]
  have hnorm_real (x c : ℝ) : @norm (TangentSpace 𝓘(ℝ) x) inferInstance c = |c| :=
    (norm_tangentSpace_vectorSpace (F := ℝ) (x := x)).trans (Real.norm_eq_abs c)
  have hmgrad_abs (x : ℝ) (hx : x ≠ 0) :
      mgradient 𝓘(ℝ) (fun y : ℝ ↦ Metric.infDist y ({0} : Set ℝ)) x =
        if 0 < x then (1 : ℝ) else (-1 : ℝ) := by
    simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero]
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · simp only [hpos, ↓reduceIte]; rw [mgradient_eq_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun y hy ↦ abs_of_pos hy)]
      exact hmgrad_id x
    · exact (hx rfl).elim
    · simp only [hneg.not_gt, ↓reduceIte]; rw [mgradient_eq_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun y hy ↦ abs_of_neg hy)]
      exact hmgrad_neg x
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne (fun (h : x = 0) ↦ hx.2 (by simp [h])) with hneg | hpos
    · exact (contMDiffAt_id.neg.congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Iio.mem_nhds hneg) fun y hy ↦
          by simp [Metric.infDist_singleton, abs_of_neg hy])).contMDiffWithinAt
    · exact (contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioi.mem_nhds hpos) fun y hy ↦
          by simp [Metric.infDist_singleton, abs_of_pos hy])).contMDiffWithinAt
  · intro x hx; rw [hmgrad_abs x (fun (h : x = 0) ↦ hx.2 (by simp [h]))]
    split_ifs <;> · rw [hnorm_real]; norm_num
  · intro p hp; rw [mem_singleton_iff.mp hp]; exact ⟨id, contMDiffAt_id,
      Filter.univ_mem' fun y ↦ ⟨by rw [hmgrad_id y, hnorm_real]; norm_num, by simp⟩⟩
  · intro x hx
    rcases lt_or_gt_of_ne (fun (h : x = 0) ↦ hx.2 (by simp [h])) with hneg | hpos
    · refine ⟨(-id), (-id), show (-id (0 : ℝ)) ∈ ({0} : Set ℝ) from by simp,
        by simp [Metric.infDist_singleton, abs_of_neg hneg], contDiff_neg.contMDiff.contMDiffOn,
        fun s hs ↦ by simp [Metric.infDist_singleton, hs.1], fun s hs ↦ ?_, contMDiffAt_id.neg,
        Filter.univ_mem' fun y ↦ ⟨by rw [hmgrad_neg y, hnorm_real]; norm_num, by simp⟩,
        Filter.univ_mem' fun s ↦ neg_neg s⟩
      rw [curveVelocity_eq_deriv, (hasDerivAt_id s).neg.deriv]
      change (-1 : ℝ) = mgradient 𝓘(ℝ) _ (-s)
      rw [hmgrad_abs (-s) (by linarith [hs.1]), ite_eq_right (fun h ↦ by linarith [hs.1])]
    · refine ⟨id, id, rfl, by simp [Metric.infDist_singleton, abs_of_pos hpos], contMDiffOn_id,
        fun s hs ↦ by simp [Metric.infDist_singleton, hs.1], fun s hs ↦ ?_, contMDiffAt_id,
        Filter.univ_mem' fun y ↦ ⟨by rw [hmgrad_id y, hnorm_real]; norm_num, by simp⟩,
        Filter.univ_mem' fun s ↦ rfl⟩
      rw [curveVelocity_eq_deriv, (hasDerivAt_id s).deriv]
      change (1 : ℝ) = mgradient 𝓘(ℝ) _ s
      rw [hmgrad_abs s hs.1.ne', ite_eq_left hs.1]

/-- **Exact Poisson hierarchy witness on `openMetricTube ℝ {0} (1 / 2)`.** -/
theorem isPoissonHierarchyOn_real_sphereTubeExitTime :
    IsPoissonHierarchyOn 𝓘(ℝ) ℝ (openMetricTube ℝ ({0} : Set ℝ) (1 / 2))
      (fun k x ↦ sphereTubeExitTime (1 / 2) 1 k (Metric.infDist x ({0} : Set ℝ))) := by
  have h12₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h12π : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  let Ω := openMetricTube ℝ ({0} : Set ℝ) (1 / 2)
  have hΩ_open := isOpen_openMetricTube ({0} : Set ℝ) (1 / 2)
  have hΩ_int : interior Ω = Ω := hΩ_open.interior_eq
  rw [isPoissonHierarchyOn_iff]
  refine ⟨fun _ _ ↦ rfl, fun k hk ↦ ?_⟩
  have heq_loc : ∀ x ∈ Ω, (fun y : ℝ ↦
      sphereTubeExitTime (1 / 2) 1 k (Metric.infDist y ({0} : Set ℝ))) =ᶠ[𝓝 x]
        sphereTubeExitTime (1 / 2) 1 k := fun x hx ↦
    Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ by
      simpa [Metric.infDist_singleton] using sphereTubeExitTime_abs h12₀ h12π 1 k
        (lt_trans (by simpa [Ω, Metric.infDist_singleton] using hy) h12π)
  have hcont : ContinuousOn
      (fun x ↦ sphereTubeExitTime (1 / 2) 1 k (Metric.infDist x ({0} : Set ℝ))) (closure Ω) :=
    (contDiffOn_sphereTubeExitTime h12₀ h12π 1 k).continuousOn.comp
      (Metric.continuous_infDist_pt {0}).continuousOn fun x hx ↦
        ⟨by linarith [Real.pi_pos, Metric.infDist_nonneg (x := x) (s := ({0} : Set ℝ))],
          lt_of_le_of_lt (closure_openMetricTube_subset_metricTube {0} (1 / 2) hx) h12π⟩
  have hcmd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 2
      (fun x ↦ sphereTubeExitTime (1 / 2) 1 k (Metric.infDist x ({0} : Set ℝ)))
      (interior Ω) := by
    rw [hΩ_int]; intro x hx
    have hx_mem := abs_lt.mp (lt_trans (by simpa [Ω, Metric.infDist_singleton] using hx) h12π)
    exact (((contDiffOn_sphereTubeExitTime h12₀ h12π 1 k).contDiffAt
      (isOpen_Ioo.mem_nhds hx_mem)).contMDiffAt.of_le (by simp) |>.congr_of_eventuallyEq
      (heq_loc x hx)).contMDiffWithinAt
  refine ⟨hcont, hcmd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hΩ_int] at hx hcmd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hx_abs : |x| < 1 / 2 := by simpa [Ω, Metric.infDist_singleton] using hx
    have hx_mem := abs_lt.mp (lt_trans hx_abs h12π)
    have hgrad_diff : DifferentiableAt ℝ (gradient (sphereTubeExitTime (1 / 2) 1 (m + 1))) x := by
      rw [show gradient (sphereTubeExitTime (1 / 2) 1 (m + 1)) =
          deriv (sphereTubeExitTime (1 / 2) 1 (m + 1)) from by
        ext t; apply (InnerProductSpace.toDual ℝ ℝ).injective; ext
        simp [gradient]]
      exact (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp
        (contDiffOn_sphereTubeExitTime h12₀ h12π 1 (m + 1))).2.differentiableOn
        (by simp) x hx_mem).differentiableAt (isOpen_Ioo.mem_nhds hx_mem)
    rw [laplaceBeltrami_congr_of_eventuallyEq (heq_loc x hx)
        (hcmd.contMDiffAt (hΩ_open.mem_nhds hx))
        (((contDiffOn_sphereTubeExitTime h12₀ h12π 1 (m + 1)).contDiffAt
          (isOpen_Ioo.mem_nhds hx_mem)).contMDiffAt.of_le (by simp)),
      laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad_diff,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have hode := sphereTubeExitTime_ode le_rfl (by linarith [Real.pi_pos]) h12π m
      hx_mem.1 (abs_lt.mp hx_abs).2.le
    simp only [Nat.cast_one, sub_self, zero_mul, sub_zero] at hode ⊢
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, Nat.succ_sub_one,
      sphereTubeExitTime_abs h12₀ h12π 1 m (abs_lt.mpr hx_mem)]
    push_cast; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [mem_metricTubeBoundary.mp
        (frontier_openMetricTube_subset_metricTubeBoundary {0} (1 / 2) hx)]
    exact sphereTubeExitTime_at_endpoint (1 / 2) 1 m

/-- **Focal-free tube sharpness witness:** `δ = 1` is not focal-free for `S = {0, 1} ⊆ ℝ`
because `infDist · S` fails to be differentiable at the focal midpoint `1 / 2`. -/
theorem not_isFocalFreeTubeRadius :
    ¬ IsFocalFreeTubeRadius 𝓘(ℝ) ℝ ({0, 1} : Set ℝ) 1 := by
  intro h
  let f : ℝ → ℝ := fun y ↦ Metric.infDist y ({0, 1} : Set ℝ)
  have hdist_eq : ∀ y ∈ Ioo (0 : ℝ) 1, f y = min y (1 - y) := fun y hy ↦ by
    refine le_antisymm (le_min ?_ ?_) ((Metric.le_infDist ⟨0, by simp⟩).mpr fun z hz ↦ ?_)
    · refine (Metric.infDist_le_dist_of_mem (x := y) (y := (0 : ℝ)) (by simp)).trans_eq ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
    · refine (Metric.infDist_le_dist_of_mem (x := y) (y := (1 : ℝ)) (by simp)).trans_eq ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
    · rcases hz with rfl | rfl
      · simpa only [Real.dist_eq, sub_zero, abs_of_pos hy.1] using min_le_left y (1 - y)
      · simpa only [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub] using
          min_le_right y (1 - y)
  have hhalf_mem : (1 / 2 : ℝ) ∈ openMetricTube ℝ ({0, 1} : Set ℝ) 1 \ ({0, 1} : Set ℝ) := by
    refine ⟨?_, by norm_num⟩
    change f (1 / 2) < 1
    rw [hdist_eq (1 / 2) (by norm_num)]
    norm_num
  have hU_open : IsOpen (openMetricTube ℝ ({0, 1} : Set ℝ) 1 \ ({0, 1} : Set ℝ)) :=
    (isOpen_openMetricTube _ _).sdiff (Set.toFinite ({0, 1} : Set ℝ)).isClosed
  have hdiff : DifferentiableAt ℝ f (1 / 2) :=
    (h.2.1.contMDiffAt (hU_open.mem_nhds hhalf_mem)).mdifferentiableAt (by simp) |>.differentiableAt
  have hd_left : HasDerivWithinAt f 1 (Iic (1 / 2)) (1 / 2) := by
    refine (hasDerivWithinAt_id (1 / 2 : ℝ) (Iic (1 / 2))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds
          (isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)),
        self_mem_nhdsWithin] with y hy_Ioo hy_le
      rw [hdist_eq y hy_Ioo, id_eq, min_eq_left (by linarith [Set.mem_Iic.mp hy_le])]
    · simp only [id_eq]
      rw [hdist_eq (1 / 2) (by norm_num)]
      norm_num
  have hd_right : HasDerivWithinAt f (-1) (Ici (1 / 2)) (1 / 2) := by
    have hid : HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Ici (1 / 2)) (1 / 2) :=
      (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).congr_deriv (by ring)).hasDerivWithinAt
    refine hid.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds
          (isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)),
        self_mem_nhdsWithin] with y hy_Ioo hy_ge
      rw [hdist_eq y hy_Ioo, min_eq_right (by linarith [Set.mem_Ici.mp hy_ge])]
    · rw [hdist_eq (1 / 2) (by norm_num)]
      norm_num
  have h1 : derivWithin f (Iic (1 / 2)) (1 / 2) = 1 :=
    hd_left.derivWithin (uniqueDiffWithinAt_Iic (1 / 2))
  have h1' : derivWithin f (Iic (1 / 2)) (1 / 2) = deriv f (1 / 2) :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (1 / 2))
  have h2 : derivWithin f (Ici (1 / 2)) (1 / 2) = -1 :=
    hd_right.derivWithin (uniqueDiffWithinAt_Ici (1 / 2))
  have h2' : derivWithin f (Ici (1 / 2)) (1 / 2) = deriv f (1 / 2) :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (1 / 2))
  linarith

end Witnesses

end TauCeti.Manifold

end
