/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MetricViscosity.HopfLax
public import PaperLib.Analysis.PDE.MetricViscosity.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.Compact

/-!
# Metric Viscosity Comparison Principle, Uniqueness, and Hopf–Lax Representation

Metric viscosity solution verification for the infimal and supremal Hopf–Lax and Eikonal
evolutions on geodesic spaces, radial distance barriers and two-point growth bounds in complete
metric spaces, the two-time Ekeland variable-doubling comparison principle under
`ContinuousOn H (Ici 0)` in complete geodesic spaces, uniqueness of metric viscosity solutions
with linear growth, and Hopf–Lax / Eikonal representation theorems.

## Main declarations

All declarations live in `namespace PaperLib.MetricViscosity`:

- **Positive-half-line congruence and Hopf–Lax linear growth**:
  `hamiltonianSubEnvelope_congr`, `hamiltonianSupEnvelope_congr`,
  `isMetricViscositySubsolution_congr`, `isMetricViscositySupersolution_congr`,
  `isMetricViscositySolution_congr`, `isNegativeMetricViscositySolution_congr`,
  `IsCoerciveConvexHamiltonian.continuousOn_metricSupHopfLax`,
  `continuousOn_eikonalInfHopfLax`, `continuousOn_eikonalSupHopfLax`,
  `IsCoerciveConvexHamiltonian.abs_metricHopfLax_le_mul_dist_add_add_one`,
  `IsCoerciveConvexHamiltonian.abs_metricSupHopfLax_le_mul_dist_add_add_one`,
  `abs_eikonalInfHopfLax_le_mul_dist_add_add_one`,
  `abs_eikonalSupHopfLax_le_mul_dist_add_add_one`.
- **Metric viscosity solutions from Hopf–Lax formulas**:
  `IsCoerciveConvexHamiltonian.isMetricViscositySubsolution_metricHopfLax`,
  `IsCoerciveConvexHamiltonian.isMetricViscositySupersolution_metricHopfLax`,
  `IsCoerciveConvexHamiltonian.isMetricViscositySolution_metricHopfLax`,
  `IsCoerciveConvexHamiltonian.isNegativeMetricViscositySolution_metricSupHopfLax`,
  `isMetricViscositySubsolution_eikonalInfHopfLax`,
  `isMetricViscositySupersolution_eikonalInfHopfLax`,
  `isMetricViscositySolution_eikonalInfHopfLax`,
  `isNegativeMetricViscositySolution_eikonalSupHopfLax`.
- **Radial barriers and two-point growth bounds**:
  `le_add_mul_dist_of_isMetricViscositySubsolution`,
  `sub_mul_dist_le_of_isMetricViscositySupersolution`,
  `exists_sub_le_mul_dist_add_of_linear_growth`.
- **Comparison principle, uniqueness, and representation**:
  `le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution`,
  `le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith`,
  `eq_of_isMetricViscositySolution`, `eq_of_isNegativeMetricViscositySolution`,
  `IsCoerciveConvexHamiltonian.eq_metricHopfLax_of_isMetricViscositySolution`,
  `IsCoerciveConvexHamiltonian.isMetricViscositySolution_iff_eq_metricHopfLax`,
  `IsCoerciveConvexHamiltonian.eq_metricSupHopfLax_of_isNegativeMetricViscositySolution`,
  `IsCoerciveConvexHamiltonian.isNegativeMetricViscositySolution_iff_eq_metricSupHopfLax`,
  `eq_eikonalInfHopfLax_of_isMetricViscositySolution`,
  `isMetricViscositySolution_iff_eq_eikonalInfHopfLax`,
  `eq_eikonalSupHopfLax_of_isNegativeMetricViscositySolution`,
  `isNegativeMetricViscositySolution_iff_eq_eikonalSupHopfLax`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser Boston, 1997, DOI 10.1007/978-0-8176-4755-1.
- P. Cannarsa and C. Sinestrari, *Semiconcave Functions, Hamilton—Jacobi Equations, and Optimal
  Control*, Birkhäuser Boston, 2004, DOI 10.1007/b138356.
- C. Villani, *Topics in Optimal Transportation*, American Mathematical Society, 2003,
  DOI 10.1090/gsm/058.
- M. G. Crandall, H. Ishii, and P.-L. Lions, *User’s guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), no. 1, 1–67,
  DOI 10.1090/s0273-0979-1992-00266-5.
- M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton-Jacobi equations*, Trans. Amer.
  Math. Soc. **277** (1983), no. 1, 1–42, DOI 10.1090/s0002-9947-1983-0690039-8.
- W. Gangbo and A. Święch, *Metric viscosity solutions of Hamilton–Jacobi equations depending on
  local slopes*, Calc. Var. PDE **54** (2015), no. 1, 1183–1218, DOI 10.1007/s00526-015-0822-5.
- L. Ambrosio and J. Feng, *On a class of first order Hamilton–Jacobi equations in metric spaces*,
  J. Differential Equations **256** (2014), no. 7, 2194–2245, DOI 10.1016/j.jde.2013.12.018.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MetricViscosity
open TauCeti

/-! ### 1. Positive-half-line congruence, continuity, and linear growth -/

section CongruenceAndGrowth

/-- Congruence of `hamiltonianSubEnvelope` under agreement on `[0, ∞)`. -/
theorem hamiltonianSubEnvelope_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p) (a p : ℝ) :
    hamiltonianSubEnvelope H₁ a p = hamiltonianSubEnvelope H₂ a p := by
  rw [hamiltonianSubEnvelope_def, hamiltonianSubEnvelope_def]
  congr 1; exact Set.image_congr fun q hq ↦ hH q hq.1

/-- Congruence of `hamiltonianSupEnvelope` under agreement on `[0, ∞)`. -/
theorem hamiltonianSupEnvelope_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p) (a p : ℝ) :
    hamiltonianSupEnvelope H₁ a p = hamiltonianSupEnvelope H₂ a p := by
  rw [hamiltonianSupEnvelope_def, hamiltonianSupEnvelope_def]
  congr 1; exact Set.image_congr fun q hq ↦ hH q hq.1

variable {X : Type*} [PseudoMetricSpace X]

/-- Congruence of `IsMetricViscositySubsolution` under agreement of Hamiltonians on `[0, ∞)`. -/
theorem isMetricViscositySubsolution_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p)
    {u : X × ℝ → ℝ} :
    IsMetricViscositySubsolution H₁ u ↔ IsMetricViscositySubsolution H₂ u := by
  simp only [isMetricViscositySubsolution_def, hamiltonianSubEnvelope_congr hH]

/-- Congruence of `IsMetricViscositySupersolution` under agreement of Hamiltonians on `[0, ∞)`. -/
theorem isMetricViscositySupersolution_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p)
    {u : X × ℝ → ℝ} :
    IsMetricViscositySupersolution H₁ u ↔ IsMetricViscositySupersolution H₂ u := by
  simp only [isMetricViscositySupersolution_def, hamiltonianSupEnvelope_congr hH]

/-- Congruence of `IsMetricViscositySolution` under agreement of Hamiltonians on `[0, ∞)`. -/
theorem isMetricViscositySolution_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p)
    {u : X × ℝ → ℝ} :
    IsMetricViscositySolution H₁ u ↔ IsMetricViscositySolution H₂ u := by
  simp only [isMetricViscositySolution_iff, isMetricViscositySubsolution_congr hH,
    isMetricViscositySupersolution_congr hH]

/-- Congruence of `IsNegativeMetricViscositySolution` under agreement on `[0, ∞)`. -/
theorem isNegativeMetricViscositySolution_congr {H₁ H₂ : ℝ → ℝ} (hH : ∀ p ≥ 0, H₁ p = H₂ p)
    {u : X × ℝ → ℝ} :
    IsNegativeMetricViscositySolution H₁ u ↔ IsNegativeMetricViscositySolution H₂ u := by
  simp only [isNegativeMetricViscositySolution_iff_neg, isMetricViscositySolution_congr hH]

private lemma upperSemicontinuousOn_congr {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} (h : EqOn f g s) (hf : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn g s := fun x hx c hc ↦ by
  have hc' : f x < c := by rwa [h hx]
  filter_upwards [hf x hx c hc', self_mem_nhdsWithin] with y hy hys
  rwa [← h hys]

/-- Congruence of `IsMetricViscositySubsolution` under equality on `X × (0, ∞)`. -/
theorem isMetricViscositySubsolution_congr_on_Ioi {H : ℝ → ℝ} {u v : X × ℝ → ℝ}
    (huv : ∀ p : X × ℝ, 0 < p.2 → u p = v p) :
    IsMetricViscositySubsolution H u ↔ IsMetricViscositySubsolution H v := by
  have heq : EqOn u v (univ ×ˢ Ioi (0 : ℝ)) := fun p hp ↦ huv p hp.2
  have hlmax : ∀ (ψ : X × ℝ → ℝ) (p : X × ℝ), 0 < p.2 →
      (IsLocalMax (fun q ↦ u q - ψ q) p ↔ IsLocalMax (fun q ↦ v q - ψ q) p) := fun ψ p hp ↦ by
    have h1 : (fun q ↦ u q - ψ q) =ᶠ[𝓝 p] (fun q ↦ v q - ψ q) :=
      (Filter.eventually_of_mem ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p.1, hp⟩)
        heq).mono fun q hq ↦ by simp [hq]
    exact ⟨fun h ↦ h.congr h1, fun h ↦ h.congr h1.symm⟩
  simp only [isMetricViscositySubsolution_def]
  exact ⟨fun ⟨husc, hv⟩ ↦ ⟨upperSemicontinuousOn_congr heq husc, fun ψ₁ ψ₂ h₁ h₂ p hp hm ↦
      hv ψ₁ ψ₂ h₁ h₂ p hp ((hlmax _ p hp).2 hm)⟩,
    fun ⟨husc, hv⟩ ↦ ⟨upperSemicontinuousOn_congr heq.symm husc, fun ψ₁ ψ₂ h₁ h₂ p hp hm ↦
      hv ψ₁ ψ₂ h₁ h₂ p hp ((hlmax _ p hp).1 hm)⟩⟩

/-- Congruence of `IsMetricViscositySolution` under equality on `X × (0, ∞)`. -/
theorem isMetricViscositySolution_congr_on_Ioi {H : ℝ → ℝ} {u v : X × ℝ → ℝ}
    (huv : ∀ p : X × ℝ, 0 < p.2 → u p = v p) :
    IsMetricViscositySolution H u ↔ IsMetricViscositySolution H v := by
  have h1 := isMetricViscositySubsolution_congr_on_Ioi (H := H) huv
  have h2 := isMetricViscositySubsolution_congr_on_Ioi (H := -H) (u := -u) (v := -v)
    fun p hp ↦ by simp only [Pi.neg_apply, huv p hp]
  rw [isMetricViscositySolution_iff, isMetricViscositySolution_iff,
    isMetricViscositySupersolution_iff_neg, isMetricViscositySupersolution_iff_neg, h1, h2]

/-- Joint continuity of `metricSupHopfLax` on `X × [0, ∞)` in a geodesic space. -/
theorem IsCoerciveConvexHamiltonian.continuousOn_metricSupHopfLax [IsGeodesicSpace X]
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    ContinuousOn (fun p : X × ℝ ↦ metricSupHopfLax H u₀ p.1 p.2) (univ ×ˢ Ici 0) := by
  have heq : (fun p : X × ℝ ↦ metricSupHopfLax H u₀ p.1 p.2) =
      fun p ↦ -metricHopfLax H (fun y ↦ -u₀ y) p.1 p.2 := by
    ext p; exact metricSupHopfLax_eq_neg_metricHopfLax_neg H u₀ p.1 p.2
  rw [heq]; exact (hH.continuousOn_metricHopfLax hu₀.neg).neg

/-- Joint continuity of `eikonalInfHopfLax` on `X × [0, ∞)` in a geodesic space. -/
theorem continuousOn_eikonalInfHopfLax [IsGeodesicSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    ContinuousOn (fun p : X × ℝ ↦ eikonalInfHopfLax u₀ p.1 p.2) (univ ×ˢ Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := K + K) fun p hp q hq ↦ ?_).continuousOn
  have hsp := (lipschitzWith_eikonalInfHopfLax hu₀ p.2).dist_le_mul p.1 q.1
  have htm : dist (eikonalInfHopfLax u₀ q.1 p.2) (eikonalInfHopfLax u₀ q.1 q.2) ≤
      (K : ℝ) * dist p.2 q.2 := by
    rw [Real.dist_eq, Real.dist_eq]; exact abs_eikonalInfHopfLax_sub_time_le hu₀ q.1 hp.2 hq.2
  rw [NNReal.coe_add, Prod.dist_eq, add_mul]
  linarith [dist_triangle (eikonalInfHopfLax u₀ p.1 p.2) (eikonalInfHopfLax u₀ q.1 p.2)
    (eikonalInfHopfLax u₀ q.1 q.2),
    mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2)) K.coe_nonneg,
    mul_le_mul_of_nonneg_left (le_max_right (dist p.1 q.1) (dist p.2 q.2)) K.coe_nonneg]

/-- Joint continuity of `eikonalSupHopfLax` on `X × [0, ∞)` in a geodesic space. -/
theorem continuousOn_eikonalSupHopfLax [IsGeodesicSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    ContinuousOn (fun p : X × ℝ ↦ eikonalSupHopfLax u₀ p.1 p.2) (univ ×ˢ Ici 0) := by
  have heq : (fun p : X × ℝ ↦ eikonalSupHopfLax u₀ p.1 p.2) =
      fun p ↦ -eikonalInfHopfLax (fun y ↦ -u₀ y) p.1 p.2 := by
    ext p; exact eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg u₀ p.1 p.2
  rw [heq]; exact (continuousOn_eikonalInfHopfLax hu₀.neg).neg

/-- Linear growth bound `|metricHopfLax H u₀ x t| ≤ (|u₀ x₀| + K + H K) * (dist x₀ x + t + 1)`. -/
theorem IsCoerciveConvexHamiltonian.abs_metricHopfLax_le_mul_dist_add_add_one [IsGeodesicSpace X]
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    |metricHopfLax H u₀ x t| ≤ (|u₀ x₀| + (K : ℝ) + H K) * (dist x₀ x + t + 1) := by
  have hsp : |metricHopfLax H u₀ x t - metricHopfLax H u₀ x₀ t| ≤ (K : ℝ) * dist x₀ x := by
    rw [← Real.dist_eq, dist_comm x₀ x]
    exact (hH.lipschitzWith_metricHopfLax hu₀ t).dist_le_mul x x₀
  have htm : |metricHopfLax H u₀ x₀ t - u₀ x₀| ≤ H K * t := by
    simpa [metricHopfLax_of_nonpos H u₀ x₀ le_rfl, abs_of_nonneg ht] using
      hH.abs_metricHopfLax_sub_time_le hu₀ x₀ ht le_rfl
  have h1 := abs_add_le (metricHopfLax H u₀ x t - metricHopfLax H u₀ x₀ t)
    (metricHopfLax H u₀ x₀ t)
  have h2 := abs_add_le (metricHopfLax H u₀ x₀ t - u₀ x₀) (u₀ x₀)
  simp only [sub_add_cancel] at h1 h2
  have hHK : 0 ≤ H K := hH.nonneg K.coe_nonneg
  have hrem : 0 ≤ (|u₀ x₀| + H K) * dist x₀ x + (|u₀ x₀| + (K : ℝ)) * t + ((K : ℝ) + H K) := by
    positivity
  linarith

/-- Linear growth bound for `metricSupHopfLax`. -/
theorem IsCoerciveConvexHamiltonian.abs_metricSupHopfLax_le_mul_dist_add_add_one [IsGeodesicSpace X]
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    |metricSupHopfLax H u₀ x t| ≤ (|u₀ x₀| + (K : ℝ) + H K) * (dist x₀ x + t + 1) := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  rw [metricSupHopfLax_eq_neg_metricHopfLax_neg, abs_neg]
  simpa only [abs_neg] using hH.abs_metricHopfLax_le_mul_dist_add_add_one hneg x₀ x ht

/-- Linear growth bound `|eikonalInfHopfLax u₀ x t| ≤ (|u₀ x₀| + K) * (dist x₀ x + t + 1)`. -/
theorem abs_eikonalInfHopfLax_le_mul_dist_add_add_one [IsGeodesicSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    |eikonalInfHopfLax u₀ x t| ≤ (|u₀ x₀| + (K : ℝ)) * (dist x₀ x + t + 1) := by
  have hsp : |eikonalInfHopfLax u₀ x t - eikonalInfHopfLax u₀ x₀ t| ≤ (K : ℝ) * dist x₀ x := by
    rw [← Real.dist_eq, dist_comm x₀ x]
    exact (lipschitzWith_eikonalInfHopfLax hu₀ t).dist_le_mul x x₀
  have htm : |eikonalInfHopfLax u₀ x₀ t - u₀ x₀| ≤ (K : ℝ) * t := by
    simpa [eikonalInfHopfLax_of_nonpos u₀ x₀ le_rfl, abs_of_nonneg ht] using
      abs_eikonalInfHopfLax_sub_time_le hu₀ x₀ ht le_rfl
  have h1 := abs_add_le (eikonalInfHopfLax u₀ x t - eikonalInfHopfLax u₀ x₀ t)
    (eikonalInfHopfLax u₀ x₀ t)
  have h2 := abs_add_le (eikonalInfHopfLax u₀ x₀ t - u₀ x₀) (u₀ x₀)
  simp only [sub_add_cancel] at h1 h2
  have hrem : 0 ≤ |u₀ x₀| * dist x₀ x + |u₀ x₀| * t + (K : ℝ) := by positivity
  linarith

/-- Linear growth bound for `eikonalSupHopfLax`. -/
theorem abs_eikonalSupHopfLax_le_mul_dist_add_add_one [IsGeodesicSpace X] {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    |eikonalSupHopfLax u₀ x t| ≤ (|u₀ x₀| + (K : ℝ)) * (dist x₀ x + t + 1) := by
  have hneg : LipschitzWith K (fun y : X ↦ -u₀ y) := hu₀.neg
  rw [eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg, abs_neg]
  simpa only [abs_neg] using abs_eikonalInfHopfLax_le_mul_dist_add_add_one hneg x₀ x ht

end CongruenceAndGrowth

/-! ### 2. Metric viscosity solution verification for Hopf–Lax and Eikonal evolutions -/

section HopfLaxViscosity

variable {X : Type*} [MetricSpace X]

private lemma linear_lower_of_lipschitzWith {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    (x₀ y : X) : -(-u₀ x₀) - (K : ℝ) * dist y x₀ ≤ u₀ y := by
  have h := (le_abs_self (u₀ x₀ - u₀ y)).trans (Real.dist_eq (u₀ x₀) (u₀ y) ▸ hu₀.dist_le_mul x₀ y)
  rw [dist_comm x₀ y] at h; linarith

private lemma exists_ball_abs_time_diff_div_sub_deriv_lt {ψ : X × ℝ → ℝ}
    (hψ : IsMetricTestFunction ψ) {p : X × ℝ} (hp : 0 < p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r < p.2 ∧ ∀ y : X, dist p.1 y < r → ∀ h : ℝ, 0 < h → h < r →
      |(ψ (y, p.2) - ψ (y, p.2 - h)) / h - deriv (fun t ↦ ψ (p.1, t)) p.2| < ε := by
  obtain ⟨_, hψ_diff, hψ_cont⟩ := (isMetricTestFunction_def ψ).1 hψ
  obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.1
    (hψ_cont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p.1, hp⟩)) ε hε
  refine ⟨min r₀ (p.2 / 2), lt_min hr₀ (half_pos hp), (min_le_right _ _).trans_lt (half_lt_self hp),
    fun y hy h hh hhr ↦ ?_⟩
  have hdiff : ∀ t ∈ Icc (p.2 - h) p.2, DifferentiableAt ℝ (fun s ↦ ψ (y, s)) t := fun t ht ↦
    hψ_diff (y, t) (by have := lt_of_lt_of_le hhr (min_le_right _ _); linarith [ht.1])
  obtain ⟨τ, hτ, hslope⟩ := exists_deriv_eq_slope (fun s ↦ ψ (y, s)) (by linarith : p.2 - h < p.2)
    (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  rw [sub_sub_cancel] at hslope
  have hq : dist (y, τ) p < r₀ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_comm y p.1 ▸ hy).trans_le (min_le_left _ _), ?_⟩
    rw [Real.dist_eq, abs_lt]
    have := lt_of_lt_of_le hhr (min_le_left _ _); exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  simpa only [← hslope, Real.dist_eq] using hball hq

private lemma exists_mem_ball_sub_gt_of_lowerLocalSlope {f : X → ℝ} {x₀ : X}
    (hf : HasFiniteLocalSlope f x₀) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hm : 0 < lowerLocalSlope f x₀) :
    ∃ y ∈ Metric.ball x₀ r \ {x₀}, (lowerLocalSlope f x₀ - ε) * dist x₀ y < f x₀ - f y := by
  set ε' := min ε (lowerLocalSlope f x₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hm)
  have hfin : ennrealLowerLocalSlope f x₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ((hasFiniteLocalSlope_def f x₀).1 hf)
      (ennrealLowerLocalSlope_le_metric f x₀)
  have hlt : ENNReal.ofReal (lowerLocalSlope f x₀ - ε') < ennrealLowerLocalSlope f x₀ := by
    rw [← ENNReal.ofReal_toReal hfin, ← lowerLocalSlope_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hm).2 (by linarith)
  rw [ennrealLowerLocalSlope_eq_iInf_iSup] at hlt
  obtain ⟨y, hymem, hygt⟩ := by simpa only [lt_iSup_iff] using lt_of_lt_of_le hlt (iInf₂_le r hr)
  have hd : 0 < dist x₀ y := dist_pos.2 (Ne.symm hymem.2)
  have hreal : lowerLocalSlope f x₀ - ε' < -min (f y - f x₀) 0 / dist x₀ y := by
    by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hygt
  have hpos : 0 < lowerLocalSlope f x₀ - ε' := by
    linarith [min_le_right ε (lowerLocalSlope f x₀ / 2)]
  have hmin_neg : f y - f x₀ < 0 := by
    by_contra hge; push Not at hge; rw [min_eq_right hge, neg_zero, zero_div] at hreal; linarith
  rw [min_eq_left hmin_neg.le, neg_sub, lt_div_iff₀ hd] at hreal
  exact ⟨y, hymem, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith [min_le_left ε (lowerLocalSlope f x₀ / 2)]) hd.le) hreal⟩

private lemma deriv_nonpos_of_isLocalMax_of_antitone_time {u ψ : X × ℝ → ℝ}
    (hψ : IsMetricTestFunction ψ) {p : X × ℝ} (hp : 0 < p.2)
    (hmax : IsLocalMax (fun q ↦ u q - ψ q) p)
    (hanti : ∀ h : ℝ, 0 < h → h < p.2 → u p ≤ u (p.1, p.2 - h)) :
    deriv (fun t ↦ ψ (p.1, t)) p.2 ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hmax
  obtain ⟨r₂, hr₂, hr₂p, hball₂⟩ := exists_ball_abs_time_diff_div_sub_deriv_lt hψ hp hε
  set h := min (r₁ / 2) (r₂ / 2)
  have hh : 0 < h := lt_min (half_pos hr₁) (half_pos hr₂)
  have hh1 : h < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hh2 : h < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
  have hle : u (p.1, p.2 - h) - ψ (p.1, p.2 - h) ≤ u p - ψ p := hball₁ <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hh]; exact ⟨hr₁, hh1⟩
  have hquot : (ψ (p.1, p.2) - ψ (p.1, p.2 - h)) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hanti h hh (hh2.trans hr₂p)]) hh.le
  have happrox := hball₂ p.1 (by simpa using hr₂) h hh hh2
  rw [abs_lt] at happrox; linarith

private lemma exists_subsolution_test_step {u ψ₁ ψ₂ : X × ℝ → ℝ}
    (hψ₁ : IsLowerRegularTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂) {p : X × ℝ} (hp : 0 < p.2)
    (hmax : IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hma : 0 < metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1 - upperSemicontinuousSlopeEnvelope ψ₂ p) :
    ∃ y : X, ∃ h > 0, h < p.2 ∧ dist p.1 y = q * h ∧
      h * (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
        q * (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1 -
          upperSemicontinuousSlopeEnvelope ψ₂ p) - ε) ≤ u p - u (y, p.2 - h) := by
  obtain ⟨hψ₁_mt, hψ₁_low, _⟩ := (isLowerRegularTestFunction_def ψ₁).1 hψ₁
  set ψ : X × ℝ → ℝ := ψ₁ + ψ₂
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  set ε' := ε / (1 + 2 * q); have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hmax
  obtain ⟨r₂, hr₂, hr₂p, hball₂⟩ :=
    exists_ball_abs_time_diff_div_sub_deriv_lt (hψ₁_mt.add hψ₂) hp hε'
  obtain ⟨r₃, hr₃, hball₃⟩ := exists_ball_abs_sub_le_metricLocalSlope_add
    (hψ₂.hasFiniteLocalSlope hp) hε'
  set r := min (min r₁ r₂) (min r₃ (q * min r₁ r₂))
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (mul_pos hq (lt_min hr₁ hr₂)))
  have ha0 : 0 ≤ a := upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p
  obtain ⟨y, hymem, hy_slope⟩ := exists_mem_ball_sub_gt_of_lowerLocalSlope
    (hψ₁_mt.hasFiniteLocalSlope hp) hr hε' (by rw [hψ₁_low p hp]; linarith)
  rw [hψ₁_low p hp] at hy_slope
  have hd_pos : 0 < dist p.1 y := dist_pos.2 (Ne.symm hymem.2)
  have hd_lt : dist p.1 y < r := dist_comm y p.1 ▸ Metric.mem_ball.1 hymem.1
  set h := dist p.1 y / q; have hh_pos : 0 < h := div_pos hd_pos hq
  have hh_lt : h < min r₁ r₂ := (div_lt_iff₀ hq).2 <|
    (hd_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (mul_comm q _)
  have hh1 : h < r₁ := hh_lt.trans_le (min_le_left _ _)
  have hh2 : h < r₂ := hh_lt.trans_le (min_le_right _ _)
  have hmax_y : u (y, p.2 - h) - ψ (y, p.2 - h) ≤ u p - ψ p := hball₁ <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_comm y p.1, Real.dist_eq,
      sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
    exact ⟨hd_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hh1⟩
  have htm := hball₂ y (hd_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) h hh_pos hh2
  have htm_mul : (deriv (fun t ↦ ψ (p.1, t)) p.2 - ε') * h ≤ ψ (y, p.2) - ψ (y, p.2 - h) :=
    (le_div_iff₀ hh_pos).1 (by linarith [(abs_lt.1 htm).1])
  have hψ₂_le : |ψ₂ (y, p.2) - ψ₂ (p.1, p.2)| ≤ (a + ε') * dist p.1 y :=
    (hball₃ y (hd_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_right
        (by linarith [hψ₂.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp]) hd_pos.le)
  have hψ₂_diff : -(a + ε') * dist p.1 y ≤ ψ₂ (p.1, p.2) - ψ₂ (y, p.2) := by
    linarith [(abs_le.1 hψ₂_le).2]
  have hqh : q * h = dist p.1 y := mul_div_cancel₀ _ hq.ne'
  have hsplit : ψ (p.1, p.2) - ψ (y, p.2 - h) =
      (ψ (y, p.2) - ψ (y, p.2 - h)) + (ψ₁ (p.1, p.2) - ψ₁ (y, p.2)) +
        (ψ₂ (p.1, p.2) - ψ₂ (y, p.2)) := by dsimp [ψ]; ring
  have hε_eq : (1 + 2 * q) * ε' = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨y, h, hh_pos, hh2.trans hr₂p, hqh.symm, ?_⟩
  have h1 : q * (m - ε') * h = (m - ε') * dist p.1 y := by rw [mul_right_comm, hqh, mul_comm]
  have h2 : q * (a + ε') * h = (a + ε') * dist p.1 y := by rw [mul_right_comm, hqh, mul_comm]
  have h3 : h * (deriv (fun t ↦ ψ (p.1, t)) p.2 + q * (m - a) - ε) =
      (deriv (fun t ↦ ψ (p.1, t)) p.2 - ε' + q * (m - ε') - q * (a + ε')) * h := by
    rw [← hε_eq]; ring
  change h * (deriv (fun t ↦ ψ (p.1, t)) p.2 + q * (m - a) - ε) ≤ u p - u (y, p.2 - h)
  rw [h3]; nlinarith [hsplit, hmax_y, htm_mul, hy_slope, hψ₂_diff]

private lemma exists_supersolution_test_step {u ψ₁ ψ₂ : X × ℝ → ℝ}
    (hψ₁ : IsUpperRegularTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂) {p : X × ℝ} (hp : 0 < p.2)
    (hmin : IsLocalMin (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p) {V ε : ℝ} (hV : 0 ≤ V) (hε : 0 < ε) :
    ∃ h > 0, h < p.2 ∧ ∀ y ∈ closedBall p.1 (V * h),
      u p - u (y, p.2 - h) ≤
        (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1 +
          upperSemicontinuousSlopeEnvelope ψ₂ p + 2 * ε) * dist p.1 y +
        (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + ε) * h := by
  obtain ⟨hψ₁_mt, _, _⟩ := (isUpperRegularTestFunction_def ψ₁).1 hψ₁
  set ψ : X × ℝ → ℝ := ψ₁ + ψ₂
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hmin
  obtain ⟨r₂, hr₂, hr₂p, hball₂⟩ :=
    exists_ball_abs_time_diff_div_sub_deriv_lt (hψ₁_mt.add hψ₂) hp hε
  obtain ⟨r₃, hr₃, hball₃⟩ := exists_ball_abs_sub_le_metricLocalSlope_add
    (hψ₁_mt.hasFiniteLocalSlope hp) hε
  obtain ⟨r₄, hr₄, hball₄⟩ := exists_ball_abs_sub_le_metricLocalSlope_add
    (hψ₂.hasFiniteLocalSlope hp) hε
  set r := min (min r₁ r₂) (min r₃ r₄)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  set h := min (r / 2) (r / (2 * (V + 1)))
  have hh : 0 < h := lt_min (half_pos hr) (div_pos hr (by positivity))
  have hhr : h < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hVh : V * h < r := by
    have h2 : V * (r / (2 * (V + 1))) < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hV).trans_lt h2
  refine ⟨h, hh, (hhr.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans hr₂p,
    fun y hy_ball ↦ ?_⟩
  have hyd : dist p.1 y < r := (dist_comm p.1 y ▸ mem_closedBall.1 hy_ball).trans_lt hVh
  have hmin_y : u p - ψ p ≤ u (y, p.2 - h) - ψ (y, p.2 - h) := hball₁ <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_comm y p.1, Real.dist_eq,
      sub_sub_cancel_left, abs_neg, abs_of_pos hh]
    exact ⟨hyd.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hhr.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have htm := hball₂ y (hyd.trans_le ((min_le_left _ _).trans (min_le_right _ _))) h hh
    (hhr.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have htm_le : ψ (y, p.2) - ψ (y, p.2 - h) ≤ (deriv (fun t ↦ ψ (p.1, t)) p.2 + ε) * h :=
    (div_le_iff₀ hh).1 (by linarith [(abs_lt.1 htm).2])
  have h1' : ψ₁ (p.1, p.2) - ψ₁ (y, p.2) ≤ (m + ε) * dist p.1 y := by
    linarith [(abs_le.1 (hball₃ y (hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _))))).1]
  have h2' : ψ₂ (p.1, p.2) - ψ₂ (y, p.2) ≤ (a + ε) * dist p.1 y := by
    have h2 := hball₄ y (hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [hψ₂.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp] :
        metricLocalSlope (fun x ↦ ψ₂ (x, p.2)) p.1 + ε ≤ a + ε) (dist_nonneg (x := p.1) (y := y))
    linarith [(abs_le.1 h2).1]
  have hsplit : ψ (p.1, p.2) - ψ (y, p.2 - h) =
      (ψ₁ (p.1, p.2) - ψ₁ (y, p.2)) + (ψ₂ (p.1, p.2) - ψ₂ (y, p.2)) +
        (ψ (y, p.2) - ψ (y, p.2 - h)) := by dsimp [ψ]; ring
  change u p - u (y, p.2 - h) ≤
    (m + a + 2 * ε) * dist p.1 y + (deriv (fun t ↦ ψ (p.1, t)) p.2 + ε) * h
  linarith

variable [IsGeodesicSpace X]

/-- `metricHopfLax H u₀` is a metric viscosity subsolution of `∂_t u + H(|\nabla u|) = 0`. -/
theorem IsCoerciveConvexHamiltonian.isMetricViscositySubsolution_metricHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySubsolution H (fun p : X × ℝ ↦ metricHopfLax H u₀ p.1 p.2) := by
  rw [isMetricViscositySubsolution_def]
  refine ⟨(hH.continuousOn_metricHopfLax hu₀).upperSemicontinuousOn.mono
    (prod_mono Subset.rfl Ioi_subset_Ici_self), fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmax ↦ ?_⟩
  have hψ : IsMetricTestFunction (ψ₁ + ψ₂) := ((isLowerRegularTestFunction_def ψ₁).1 hψ₁).1.add hψ₂
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  rw [hamiltonianSubEnvelope_eq_of_monotoneOn hH.monotoneOn
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p) (metricLocalSlope_nonneg _ _)]
  have hdt0 : deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 ≤ 0 :=
    deriv_nonpos_of_isLocalMax_of_antitone_time hψ hp hmax fun h hh hhp ↦ by
      have hsem : metricHopfLax H u₀ p.1 p.2 =
          metricHopfLax H (fun z ↦ metricHopfLax H u₀ z (p.2 - h)) p.1 h := by
        simpa [sub_add_cancel] using hH.metricHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
          p.1 (sub_nonneg.2 hhp.le) hh.le
      rw [hsem]; exact hH.metricHopfLax_le_initial p.1 h
        (hH.bddBelow_range_hopfLax_of_lipschitzWith
          (hH.lipschitzWith_metricHopfLax hu₀ (p.2 - h)) p.1)
  rcases le_or_gt (m - a) 0 with hma | hma
  · rw [max_eq_right hma, hH.map_zero, add_zero]; exact hdt0
  · rw [max_eq_left hma.le, ← hH.halfLineLegendre_halfLineLegendre hma.le, add_comm,
      ← le_neg_iff_add_nonpos_right,
      hH.isCoerciveConvexHamiltonian_halfLineLegendre.halfLineLegendre_le_iff]
    intro q hq
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · rw [zero_mul, hH.halfLineLegendre_eq_zero_of_nonpos le_rfl, sub_zero]; linarith
    · rw [le_neg_iff_add_nonpos_right]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, h, hh, hhp, hdist, hstep⟩ :=
        exists_subsolution_test_step hψ₁ hψ₂ hp hmax hq_pos hε hma
      have hsem : metricHopfLax H u₀ p.1 p.2 =
          metricHopfLax H (fun z ↦ metricHopfLax H u₀ z (p.2 - h)) p.1 h := by
        simpa [sub_add_cancel] using hH.metricHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
          p.1 (sub_nonneg.2 hhp.le) hh.le
      have hdp : metricHopfLax H u₀ p.1 p.2 ≤
          metricHopfLax H u₀ y (p.2 - h) + h * halfLineLegendre H q := by
        rw [hsem, metricHopfLax_of_pos _ _ _ hh,
          show q = dist p.1 y / h by rw [hdist, mul_div_cancel_right₀ _ hh.ne']]
        exact csInf_le (hH.bddBelow_range_hopfLax_of_lipschitzWith
          (hH.lipschitzWith_metricHopfLax hu₀ (p.2 - h)) p.1 hh) ⟨y, rfl⟩
      have := le_of_mul_le_mul_left (by linarith :
        h * (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + q * (m - a) - ε) ≤
          h * halfLineLegendre H q) hh
      linarith

/-- `metricHopfLax H u₀` is a metric viscosity supersolution of `∂_t u + H(|\nabla u|) = 0`. -/
theorem IsCoerciveConvexHamiltonian.isMetricViscositySupersolution_metricHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySupersolution H (fun p : X × ℝ ↦ metricHopfLax H u₀ p.1 p.2) := by
  rw [isMetricViscositySupersolution_def]
  refine ⟨(hH.continuousOn_metricHopfLax hu₀).lowerSemicontinuousOn.mono
    (prod_mono Subset.rfl Ioi_subset_Ici_self), fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmin ↦ ?_⟩
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  have ha0 : 0 ≤ a := upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p
  have hm0 : 0 ≤ m := metricLocalSlope_nonneg _ _
  rw [hamiltonianSupEnvelope_eq_of_monotoneOn hH.monotoneOn ha0 hm0]
  obtain ⟨V, hV0, hprop⟩ := hH.exists_propagationSpeed K
  have hstep : ∀ ε > 0,
      -(2 * ε) ≤ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + H (m + a + 2 * ε) := by
    intro ε hε
    obtain ⟨h, hh, hhp, hbound⟩ := exists_supersolution_test_step hψ₁ hψ₂ hp hmin hV0 hε
    have hsem : metricHopfLax H u₀ p.1 p.2 = sInf ((fun y : X ↦
        metricHopfLax H u₀ y (p.2 - h) + h * halfLineLegendre H (dist p.1 y / h)) ''
        closedBall p.1 (V * h)) := by
      have h1 : metricHopfLax H u₀ p.1 p.2 =
          metricHopfLax H (fun z ↦ metricHopfLax H u₀ z (p.2 - h)) p.1 h := by
        simpa [sub_add_cancel] using hH.metricHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
          p.1 (sub_nonneg.2 hhp.le) hh.le
      rw [h1]; exact hprop (hH.lipschitzWith_metricHopfLax hu₀ (p.2 - h)) p.1 h hh
    have hne : ((fun y : X ↦ metricHopfLax H u₀ y (p.2 - h) +
        h * halfLineLegendre H (dist p.1 y / h)) '' closedBall p.1 (V * h)).Nonempty :=
      ⟨_, p.1, mem_closedBall_self (mul_nonneg hV0 hh.le), rfl⟩
    obtain ⟨_, ⟨y, hy_ball, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne
      (by linarith [hsem, mul_pos hε hh] : sInf _ < metricHopfLax H u₀ p.1 p.2 + ε * h)
    have hfy := mul_le_mul_of_nonneg_left
      (hH.mul_le_add_halfLineLegendre (by positivity : 0 ≤ m + a + 2 * ε) (dist p.1 y / h)) hh.le
    have hmul : h * ((m + a + 2 * ε) * (dist p.1 y / h)) = (m + a + 2 * ε) * dist p.1 y := by
      field_simp [hh.ne']
    exact le_of_mul_le_mul_right (by linarith [hbound y hy_ball, hfy, hmul]) hh
  have htend : Tendsto
      (fun ε : ℝ ↦ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + H (m + a + 2 * ε))
      (𝓝[>] 0) (𝓝 (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + H (m + a))) := by
    refine tendsto_const_nhds.add ((hH.continuousOn (m + a) (add_nonneg hm0 ha0)).tendsto.comp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by change 0 ≤ m + a + 2 * ε; positivity)
    have hc : Continuous fun ε : ℝ ↦ m + a + 2 * ε := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun ε : ℝ ↦ -(2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ -(2 * ε) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hneg htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hstep ε hε)

/-- `metricHopfLax H u₀` is a metric viscosity solution of `∂_t u + H(|\nabla u|) = 0`. -/
theorem IsCoerciveConvexHamiltonian.isMetricViscositySolution_metricHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySolution H (fun p : X × ℝ ↦ metricHopfLax H u₀ p.1 p.2) :=
  (isMetricViscositySolution_iff _ _).2
    ⟨hH.isMetricViscositySubsolution_metricHopfLax hu₀,
      hH.isMetricViscositySupersolution_metricHopfLax hu₀⟩

/-- `metricSupHopfLax H u₀` is a metric viscosity solution of `∂_t u - H(|\nabla u|) = 0`. -/
theorem IsCoerciveConvexHamiltonian.isNegativeMetricViscositySolution_metricSupHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsNegativeMetricViscositySolution H (fun p : X × ℝ ↦ metricSupHopfLax H u₀ p.1 p.2) := by
  rw [isNegativeMetricViscositySolution_iff_neg]
  have heq : -(fun p : X × ℝ ↦ metricSupHopfLax H u₀ p.1 p.2) =
      fun p : X × ℝ ↦ metricHopfLax H (fun y ↦ -u₀ y) p.1 p.2 := by
    ext p; simp [metricSupHopfLax_eq_neg_metricHopfLax_neg]
  rw [heq]; exact hH.isMetricViscositySolution_metricHopfLax hu₀.neg

/-- `eikonalInfHopfLax u₀` is a metric viscosity subsolution of `∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySubsolution_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySubsolution id (fun p : X × ℝ ↦ eikonalInfHopfLax u₀ p.1 p.2) := by
  rw [isMetricViscositySubsolution_def]
  refine ⟨(continuousOn_eikonalInfHopfLax hu₀).upperSemicontinuousOn.mono
    (prod_mono Subset.rfl Ioi_subset_Ici_self), fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmax ↦ ?_⟩
  have hψ : IsMetricTestFunction (ψ₁ + ψ₂) := ((isLowerRegularTestFunction_def ψ₁).1 hψ₁).1.add hψ₂
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  rw [hamiltonianSubEnvelope_eq_of_monotoneOn monotoneOn_id
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p) (metricLocalSlope_nonneg _ _), id_eq]
  have hdt0 : deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 ≤ 0 :=
    deriv_nonpos_of_isLocalMax_of_antitone_time hψ hp hmax fun h hh hhp ↦ by
      have hsem : eikonalInfHopfLax u₀ p.1 p.2 =
          eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z (p.2 - h)) p.1 h := by
        simpa [sub_add_cancel] using eikonalInfHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
          p.1 (sub_nonneg.2 hhp.le) hh.le
      rw [hsem, eikonalInfHopfLax_of_pos _ _ hh]
      exact csInf_le (bddBelow_image_closedBall_of_linear_lower
        (linear_lower_of_lipschitzWith (lipschitzWith_eikonalInfHopfLax hu₀ (p.2 - h)) p.1) p.1 h)
        ⟨p.1, mem_closedBall_self hh.le, rfl⟩
  rcases le_or_gt (m - a) 0 with hma | hma
  · rw [max_eq_right hma, add_zero]; exact hdt0
  · rw [max_eq_left hma.le]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, h, hh, hhp, hdist, hstep⟩ :=
      exists_subsolution_test_step hψ₁ hψ₂ hp hmax one_pos hε hma
    rw [one_mul] at hdist hstep
    have hdp : eikonalInfHopfLax u₀ p.1 p.2 ≤ eikonalInfHopfLax u₀ y (p.2 - h) := by
      have hsem : eikonalInfHopfLax u₀ p.1 p.2 =
          eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z (p.2 - h)) p.1 h := by
        simpa [sub_add_cancel] using eikonalInfHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
          p.1 (sub_nonneg.2 hhp.le) hh.le
      rw [hsem, eikonalInfHopfLax_of_pos _ _ hh]
      exact csInf_le (bddBelow_image_closedBall_of_linear_lower
        (linear_lower_of_lipschitzWith (lipschitzWith_eikonalInfHopfLax hu₀ (p.2 - h)) p.1) p.1 h)
        ⟨y, mem_closedBall.2 (dist_comm y p.1 ▸ hdist.le), rfl⟩
    have := le_of_mul_le_mul_left (by linarith :
      h * (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + (m - a) - ε) ≤ h * 0) hh
    linarith

/-- `eikonalInfHopfLax u₀` is a metric viscosity supersolution of `∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySupersolution_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySupersolution id (fun p : X × ℝ ↦ eikonalInfHopfLax u₀ p.1 p.2) := by
  rw [isMetricViscositySupersolution_def]
  refine ⟨(continuousOn_eikonalInfHopfLax hu₀).lowerSemicontinuousOn.mono
    (prod_mono Subset.rfl Ioi_subset_Ici_self), fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmin ↦ ?_⟩
  set a := upperSemicontinuousSlopeEnvelope ψ₂ p
  set m := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  have ha0 : 0 ≤ a := upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p
  have hm0 : 0 ≤ m := metricLocalSlope_nonneg _ _
  rw [hamiltonianSupEnvelope_eq_of_monotoneOn monotoneOn_id ha0 hm0, id_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε' := ε / 4; have hε' : 0 < ε' := by positivity
  obtain ⟨h, hh, hhp, hbound⟩ := exists_supersolution_test_step hψ₁ hψ₂ hp hmin zero_le_one hε'
  have hsem : eikonalInfHopfLax u₀ p.1 p.2 =
      sInf ((fun y : X ↦ eikonalInfHopfLax u₀ y (p.2 - h)) '' closedBall p.1 h) := by
    have h1 : eikonalInfHopfLax u₀ p.1 p.2 =
        eikonalInfHopfLax (fun z ↦ eikonalInfHopfLax u₀ z (p.2 - h)) p.1 h := by
      simpa [sub_add_cancel] using eikonalInfHopfLax_add (linear_lower_of_lipschitzWith hu₀ p.1)
        p.1 (sub_nonneg.2 hhp.le) hh.le
    rw [h1, eikonalInfHopfLax_of_pos _ _ hh]
  have hne : ((fun y : X ↦ eikonalInfHopfLax u₀ y (p.2 - h)) '' closedBall p.1 h).Nonempty :=
    ⟨_, p.1, mem_closedBall_self hh.le, rfl⟩
  obtain ⟨_, ⟨y, hy_ball, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne
    (by linarith [hsem, mul_pos hε' hh] : sInf _ < eikonalInfHopfLax u₀ p.1 p.2 + ε' * h)
  have hdist : dist p.1 y ≤ h := dist_comm p.1 y ▸ mem_closedBall.1 hy_ball
  have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ m + a + 2 * ε')
  have hbd := hbound y (by simpa [one_mul] using hy_ball)
  change eikonalInfHopfLax u₀ p.1 p.2 - eikonalInfHopfLax u₀ y (p.2 - h) ≤
    (m + a + 2 * ε') * dist p.1 y + (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + ε') * h at hbd
  have hle := le_of_mul_le_mul_right (by linarith :
    (-ε') * h ≤ (deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + (m + a) + 3 * ε') * h) hh
  dsimp only [ε'] at hle; linarith

/-- `eikonalInfHopfLax u₀` is a metric viscosity solution of `∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySolution_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsMetricViscositySolution id (fun p : X × ℝ ↦ eikonalInfHopfLax u₀ p.1 p.2) :=
  (isMetricViscositySolution_iff _ _).2
    ⟨isMetricViscositySubsolution_eikonalInfHopfLax hu₀,
      isMetricViscositySupersolution_eikonalInfHopfLax hu₀⟩

/-- `eikonalSupHopfLax u₀` is a metric viscosity solution of `∂_t u - |\nabla u| = 0`. -/
theorem isNegativeMetricViscositySolution_eikonalSupHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    IsNegativeMetricViscositySolution id (fun p : X × ℝ ↦ eikonalSupHopfLax u₀ p.1 p.2) := by
  rw [isNegativeMetricViscositySolution_iff_neg]
  have heq : -(fun p : X × ℝ ↦ eikonalSupHopfLax u₀ p.1 p.2) =
      fun p : X × ℝ ↦ eikonalInfHopfLax (fun y ↦ -u₀ y) p.1 p.2 := by
    ext p; simp [eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg]
  rw [heq]; exact isMetricViscositySolution_eikonalInfHopfLax hu₀.neg

end HopfLaxViscosity

/-! ### 3. Radial distance barriers and two-point growth bounds -/

section RadialBarriers

private lemma hasDerivAt_max_sub_zero_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (s - c) 0) ^ 2) (2 * max (t - c) 0) t := by
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (max (s - c) 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun s (hs : s < c) ↦ by
        dsimp only; rw [max_eq_right (by linarith : s - c ≤ 0)]; ring
    rw [max_eq_right (by linarith : t - c ≤ 0), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    simp only [sub_self, max_self, sq, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs, abs_mul]
    have hm : |max (s - t) 0| ≤ |s - t| := by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
    nlinarith [abs_nonneg (s - t), abs_nonneg (max (s - t) 0)]
  · have hev : (fun s : ℝ ↦ (max (s - c) 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ (s - c) ^ 2 :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s (hs : c < s) ↦ by
        dsimp only; rw [max_eq_left (by linarith : 0 ≤ s - c)]
    rw [max_eq_left (by linarith : 0 ≤ t - c)]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - c) ^ 2) (2 * (t - c)) t := by
      simpa [id] using ((hasDerivAt_id t).sub_const c).fun_pow 2
    exact h1.congr_of_eventuallyEq hev

private lemma isMetricTestFunction_linear_dist_sum {X : Type*} [PseudoMetricSpace X]
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (y₀ xHat : X) :
    IsMetricTestFunction (fun q : X × ℝ ↦ L * dist q.1 y₀ + δ * dist q.1 xHat) := by
  have h1 := isMetricTestFunction_mul_dist_add hL y₀ (g := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ differentiableAt_const 0) (by simpa using continuousOn_const)
  have h2 := isMetricTestFunction_mul_dist_add hδ xHat (g := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ differentiableAt_const 0) (by simpa using continuousOn_const)
  convert h1.add h2 using 1; ext q; simp

private lemma upperSemicontinuousSlopeEnvelope_linear_dist_sum_le {X : Type*} [PseudoMetricSpace X]
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (y₀ xHat : X) (p : X × ℝ) :
    upperSemicontinuousSlopeEnvelope
      (fun q : X × ℝ ↦ L * dist q.1 y₀ + δ * dist q.1 xHat) p ≤ L + δ := by
  rw [upperSemicontinuousSlopeEnvelope_def]
  have henn : ennrealUpperSemicontinuousSlopeEnvelope
      (fun q : X × ℝ ↦ L * dist q.1 y₀ + δ * dist q.1 xHat) p ≤ ENNReal.ofReal (L + δ) := by
    rw [ennrealUpperSemicontinuousSlopeEnvelope_def]
    refine limsup_le_of_le (h := Eventually.of_forall fun q ↦ ?_)
    dsimp only
    have hadd := ennrealMetricLocalSlope_add_le
      (fun x ↦ L * dist x y₀) (fun x ↦ δ * dist x xHat) q.1
    rw [ennrealMetricLocalSlope_const_mul, ennrealMetricLocalSlope_const_mul,
      abs_of_nonneg hL, abs_of_nonneg hδ] at hadd
    have h1 : ennrealMetricLocalSlope (fun x ↦ dist x y₀) q.1 ≤ 1 := by
      simpa using (LipschitzWith.dist_left y₀).localLipschitzConstant_le q.1
    have h2 : ennrealMetricLocalSlope (fun x ↦ dist x xHat) q.1 ≤ 1 := by
      simpa using (LipschitzWith.dist_left xHat).localLipschitzConstant_le q.1
    refine hadd.trans ?_
    rw [ENNReal.ofReal_add hL hδ]
    exact add_le_add ((mul_le_mul_of_nonneg_left h1 bot_le).trans (by simp))
      ((mul_le_mul_of_nonneg_left h2 bot_le).trans (by simp))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hL hδ))

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Radial distance barrier for metric viscosity subsolutions** in any complete metric space. -/
theorem le_add_mul_dist_of_isMetricViscositySubsolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {u : X × ℝ → ℝ} (hu_usc : UpperSemicontinuousOn u (univ ×ˢ Ici 0))
    (hu : IsMetricViscositySubsolution H u) (y₀ : X) {C L A : ℝ} (hL : 0 ≤ L)
    (hH_low : ∀ p ∈ Icc 0 (L + 1), -A ≤ H p)
    (hinit : ∀ x : X, u (x, 0) ≤ C + L * dist x y₀)
    (hgrow : ∀ T > 0, ∃ M : ℝ, ∀ x : X, ∀ t ∈ Icc 0 T, u (x, t) - L * dist x y₀ ≤ M)
    (x₁ : X) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    u (x₁, t₁) ≤ C + L * dist x₁ y₀ + A * t₁ := by
  by_contra hlt; push Not at hlt
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h0 ↦ by subst h0; linarith [hinit x₁]
  set η := u (x₁, t₁) - (C + L * dist x₁ y₀ + A * t₁); have hη : 0 < η := sub_pos.2 hlt
  set T₁ := t₁ + 1; have hT₁ : 0 < T₁ := by positivity
  obtain ⟨M, hM⟩ := hgrow T₁ hT₁
  set σ := η / (2 * t₁); have hσ : 0 < σ := div_pos hη (by positivity)
  set B := max 0 (M + |A| * T₁ - (C + η / 2)) + 1
  let g : ℝ → ℝ := fun t ↦ (A + σ) * t + B * (max (t - t₁) 0) ^ 2
  let Φ : X × ℝ → ℝ := fun q ↦ u q - L * dist q.1 y₀ - g q.2
  have hΦ_val : Φ (x₁, t₁) = C + η / 2 := by
    dsimp [Φ, g]; rw [sub_self, max_self, sq, mul_zero, mul_zero, add_zero]
    have hσt : σ * t₁ = η / 2 := by dsimp [σ]; field_simp [ht₁_pos.ne']
    linarith [show η = u (x₁, t₁) - (C + L * dist x₁ y₀ + A * t₁) from rfl]
  have hΦ_usc : UpperSemicontinuousOn Φ (univ ×ˢ Icc 0 T₁) := by
    have hpen : Continuous fun q : X × ℝ ↦ -(L * dist q.1 y₀) + -(g q.2) := by
      dsimp only [g]; fun_prop
    simpa only [Φ, sub_eq_add_neg, add_assoc] using
      (hu_usc.mono (prod_mono Subset.rfl fun _ (ht : _ ∈ Icc 0 T₁) ↦ ht.1)).add
        hpen.continuousOn.upperSemicontinuousOn
  have hΦ_bdd : BddAbove (Φ '' (univ ×ˢ Icc 0 T₁)) := by
    refine ⟨M + |A| * T₁, ?_⟩
    rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
    have h2 : -A * q.2 ≤ |A| * T₁ :=
      (mul_le_mul_of_nonneg_right (neg_le_abs A) hq.1).trans
        (mul_le_mul_of_nonneg_left hq.2 (abs_nonneg A))
    have h3 : 0 ≤ σ * q.2 := mul_nonneg hσ.le hq.1
    have h4 : 0 ≤ B * (max (q.2 - t₁) 0) ^ 2 := by positivity
    dsimp [Φ, g]; linarith [hM q.1 q.2 hq]
  obtain ⟨xHat, tHat, htHat, hstep, hmax, _⟩ :=
    exists_max_sub_mul_dist_on_prod_compact_of_upperSemicontinuousOn
      (nonempty_Icc.2 hT₁.le) isCompact_Icc hΦ_usc hΦ_bdd x₁ (k₀ := t₁) ⟨ht₁, by linarith⟩ one_pos
  have hΦ_ge : C + η / 2 ≤ Φ (xHat, tHat) := by
    have : 0 ≤ 1 * dist xHat x₁ := by positivity
    linarith [hΦ_val, hstep]
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htHat.1 fun h0 ↦ by
    subst h0; dsimp [Φ, g] at hΦ_ge
    rw [mul_zero, zero_add, zero_sub, max_eq_right (by linarith : -t₁ ≤ 0),
      sq, mul_zero, mul_zero, sub_zero] at hΦ_ge
    linarith [hinit xHat]
  have htHat_lt : tHat < T₁ := lt_of_le_of_ne htHat.2 fun hT ↦ by
    subst hT
    have h1 := hM xHat T₁ ⟨hT₁.le, le_rfl⟩
    have h2 : -A * T₁ ≤ |A| * T₁ := mul_le_mul_of_nonneg_right (neg_le_abs A) hT₁.le
    have hTsub : max (T₁ - t₁) 0 = 1 := by dsimp [T₁]; rw [add_sub_cancel_left]; norm_num
    have hB_ge : M + |A| * T₁ - (C + η / 2) + 1 ≤ B := by
      dsimp [B]; linarith [le_max_right (0 : ℝ) (M + |A| * T₁ - (C + η / 2))]
    dsimp [Φ, g] at hΦ_ge; rw [hTsub, one_pow, mul_one] at hΦ_ge; nlinarith [mul_pos hσ hT₁]
  have hg_deriv (t : ℝ) : HasDerivAt g (A + σ + B * (2 * max (t - t₁) 0)) t := by
    simpa [mul_one] using
      ((hasDerivAt_id t).const_mul (A + σ)).fun_add ((hasDerivAt_max_sub_zero_sq t₁ t).const_mul B)
  have hψ₁ : IsLowerRegularTestFunction (fun q : X × ℝ ↦ g q.2) :=
    isLowerRegularTestFunction_of_time (fun t _ ↦ (hg_deriv t).differentiableAt) <| by
      have heq : deriv g = fun t ↦ A + σ + B * (2 * max (t - t₁) 0) :=
        funext fun t ↦ (hg_deriv t).deriv
      rw [heq]; fun_prop
  have hψ₂ : IsMetricTestFunction (fun q : X × ℝ ↦ L * dist q.1 y₀ + 1 * dist q.1 xHat) :=
    isMetricTestFunction_linear_dist_sum hL zero_le_one y₀ xHat
  have hloc : IsLocalMax (fun q : X × ℝ ↦ u q - (g q.2 + (L * dist q.1 y₀ + 1 * dist q.1 xHat)))
      (xHat, tHat) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ xHat, htHat_pos, htHat_lt⟩] with q hq
    have hle := hmax q.1 q.2 ⟨hq.2.1.le, hq.2.2.le⟩
    dsimp only [Φ] at hle; simp only [dist_self, mul_zero] at hle ⊢; linarith
  have hvisc := hu.deriv_add_hamiltonianSubEnvelope_le_of_slope_le hH hψ₁ hψ₂ htHat_pos hloc
    (upperSemicontinuousSlopeEnvelope_linear_dist_sum_le hL zero_le_one y₀ xHat (xHat, tHat))
  dsimp only at hvisc; rw [metricLocalSlope_const] at hvisc
  have hder : deriv (fun t ↦ g t + (L * dist xHat y₀ + 1 * dist xHat xHat)) tHat =
      A + σ + B * (2 * max (tHat - t₁) 0) := by
    rw [deriv_add_const]; exact (hg_deriv tHat).deriv
  rw [hder] at hvisc
  have hH_ge : -A ≤ hamiltonianSubEnvelope H (L + 1) 0 := by
    rw [hamiltonianSubEnvelope_def]
    refine le_csInf ⟨H 0, 0, ⟨le_rfl, by rw [max_eq_left (by positivity)]; exact ⟨by linarith,
      by linarith⟩⟩, rfl⟩ ?_
    rintro _ ⟨p, ⟨hp0, hpI⟩, rfl⟩
    rw [max_eq_left (by positivity), zero_sub, zero_add] at hpI; exact hH_low p ⟨hp0, hpI.2⟩
  have hBterm : 0 ≤ B * (2 * max (tHat - t₁) 0) := by positivity
  linarith

/-- **Radial distance barrier for metric viscosity supersolutions** in any complete metric space. -/
theorem sub_mul_dist_le_of_isMetricViscositySupersolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {v : X × ℝ → ℝ} (hv_lsc : LowerSemicontinuousOn v (univ ×ˢ Ici 0))
    (hv : IsMetricViscositySupersolution H v) (y₀ : X) {C L A : ℝ} (hL : 0 ≤ L)
    (hH_high : ∀ p ∈ Icc 0 (L + 1), H p ≤ A)
    (hinit : ∀ y : X, C - L * dist y y₀ ≤ v (y, 0))
    (hgrow : ∀ T > 0, ∃ M : ℝ, ∀ y : X, ∀ s ∈ Icc 0 T, -M - L * dist y y₀ ≤ v (y, s))
    (y₁ : X) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) :
    C - L * dist y₁ y₀ - A * s₁ ≤ v (y₁, s₁) := by
  have hsub := le_add_mul_dist_of_isMetricViscositySubsolution (H := -H) hH.neg hv_lsc.neg
    ((isMetricViscositySupersolution_iff_neg H v).1 hv) y₀ (C := -C) (L := L) (A := A) hL
    (fun p hp ↦ by simp only [Pi.neg_apply]; linarith [hH_high p hp])
    (fun y ↦ by simp only [Pi.neg_apply]; linarith [hinit y])
    (fun T hT ↦ let ⟨M, hM⟩ := hgrow T hT; ⟨M, fun y s hs ↦ by
      simp only [Pi.neg_apply]; linarith [hM y s hs]⟩) y₁ hs₁
  simp only [Pi.neg_apply] at hsub; linarith

/-- **Two-point growth bound** from one-sided linear growth and cross-Lipschitz initial data:
`u (x, t) - v (y, s) ≤ L * dist x y + A * (t + s)`. -/
theorem exists_sub_le_mul_dist_add_of_linear_growth {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {u v : X × ℝ → ℝ} (hu_usc : UpperSemicontinuousOn u (univ ×ˢ Ici 0))
    (hu : IsMetricViscositySubsolution H u) (hv_lsc : LowerSemicontinuousOn v (univ ×ˢ Ici 0))
    (hv : IsMetricViscositySupersolution H v) (x₀ : X) {C₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) ≤ C₀ * (dist x₀ x + t + 1))
    (hv_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → -(C₀ * (dist x₀ y + s + 1)) ≤ v (y, s))
    (hinit : ∀ x y : X, u (x, 0) - v (y, 0) ≤ L₀ * dist x y) :
    ∃ L ≥ 0, ∃ A ≥ 0, ∀ x y : X, ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
      u (x, t) - v (y, s) ≤ L * dist x y + A * (t + s) := by
  set L := max L₀ (max C₀ 0)
  have hL : 0 ≤ L := le_max_of_le_left hL₀
  have hC₀L : C₀ ≤ L := (le_max_left C₀ 0).trans (le_max_right L₀ _)
  obtain ⟨p_max, _, hp_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ L + 1))
    ((hH.mono fun (_ : ℝ) (hp : _ ∈ Icc 0 (L + 1)) ↦ hp.1).abs)
  set A := |H p_max|; have hA : 0 ≤ A := abs_nonneg _
  have hH_low : ∀ p ∈ Icc 0 (L + 1), -A ≤ H p := fun p hp ↦ (abs_le.1 (hp_max hp)).1
  have hH_high : ∀ p ∈ Icc 0 (L + 1), H p ≤ A := fun p hp ↦ (abs_le.1 (hp_max hp)).2
  have hlin : ∀ w z : X, ∀ {T τ : ℝ}, τ ∈ Icc 0 T →
      C₀ * (dist x₀ z + τ + 1) ≤ L * (dist x₀ w + T + 1) + L * dist z w := fun w z {T τ} hτ ↦ by
    have hτ0 : 0 ≤ τ := hτ.1
    have h2 : C₀ * (dist x₀ z + τ + 1) ≤ L * (dist x₀ z + τ + 1) :=
      mul_le_mul_of_nonneg_right hC₀L (by positivity)
    have h3 : L * dist x₀ z ≤ L * dist z w + L * dist x₀ w := by
      rw [← mul_add, dist_comm x₀ z, dist_comm x₀ w]
      exact mul_le_mul_of_nonneg_left (dist_triangle z w x₀) hL
    have h4 : L * τ ≤ L * T := mul_le_mul_of_nonneg_left hτ.2 hL
    linarith
  have hu_bdd : ∀ w : X, ∀ T > 0, ∃ M : ℝ, ∀ x : X, ∀ t ∈ Icc 0 T, u (x, t) - L * dist x w ≤ M :=
    fun w T _ ↦ ⟨L * (dist x₀ w + T + 1), fun x t ht ↦ by linarith [hu_grow x t ht.1, hlin w x ht]⟩
  have hv_bdd : ∀ w : X, ∀ T > 0, ∃ M : ℝ, ∀ y : X, ∀ s ∈ Icc 0 T, -M - L * dist y w ≤ v (y, s) :=
    fun w T _ ↦ ⟨L * (dist x₀ w + T + 1), fun y s hs ↦ by linarith [hv_grow y s hs.1, hlin w y hs]⟩
  refine ⟨L, hL, A, hA, fun x y {t s} ht hs ↦ ?_⟩
  have hstep1 : ∀ z : X, u (x, t) ≤ v (z, 0) + L * dist x z + A * t := fun z ↦
    le_add_mul_dist_of_isMetricViscositySubsolution hH hu_usc hu z (C := v (z, 0)) hL hH_low
      (fun w ↦ by
        have := mul_le_mul_of_nonneg_right (le_max_left L₀ (max C₀ 0))
          (dist_nonneg (x := w) (y := z))
        linarith [hinit w z]) (hu_bdd z) x ht
  have hstep2 := sub_mul_dist_le_of_isMetricViscositySupersolution hH hv_lsc hv x
    (C := u (x, t) - A * t) (L := L) (A := A) hL hH_high
    (fun z ↦ by linarith [dist_comm x z ▸ hstep1 z]) (hv_bdd x) y hs
  rw [dist_comm y x] at hstep2; linarith

end RadialBarriers

/-! ### 4. Two-time Ekeland comparison principle, uniqueness, and Hopf–Lax representation -/

section ComparisonAndUniqueness

private lemma linear_sub_sq_le {c k : ℝ} (hk : 0 < k) (d : ℝ) :
    c * d - k * d ^ 2 ≤ c ^ 2 / (4 * k) := by
  have h : 0 ≤ k * (d - c / (2 * k)) ^ 2 := by positivity
  have heq : k * (d - c / (2 * k)) ^ 2 = k * d ^ 2 - c * d + c ^ 2 / (4 * k) := by
    field_simp [hk.ne']; ring
  linarith

private lemma exists_delta_hamiltonian_osc_lt {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {P σ : ℝ} (hσ : 0 < σ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ p ∈ Icc 0 P,
      hamiltonianSupEnvelope H δ p - hamiltonianSubEnvelope H δ p ≤ σ := by
  have hunif : UniformContinuousOn H (Icc 0 (P + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hH.mono fun (_ : ℝ) (hp : _ ∈ Icc _ _) ↦ hp.1)
  obtain ⟨δ₀, hδ₀, hosc⟩ := Metric.uniformContinuousOn_iff.1 hunif σ hσ
  refine ⟨min 1 (δ₀ / 3), lt_min one_pos (by positivity), min_le_left _ _, fun p hp ↦ ?_⟩
  set δ := min 1 (δ₀ / 3)
  have hδ0 : 0 ≤ δ := (lt_min one_pos (by positivity)).le
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h2δ : 2 * δ < δ₀ := by linarith [min_le_right (1 : ℝ) (δ₀ / 3)]
  let S : Set ℝ := Ici 0 ∩ Icc (p - max δ 0) (p + max δ 0)
  have hSne : S.Nonempty := ⟨p, hp.1, by rw [max_eq_left hδ0]; exact ⟨by linarith, by linarith⟩⟩
  have hpair : ∀ q₁ ∈ S, ∀ q₂ ∈ S, H q₁ - σ ≤ H q₂ := fun q₁ hq₁ q₂ hq₂ ↦ by
    dsimp only [S] at hq₁ hq₂; rw [max_eq_left hδ0] at hq₁ hq₂
    have hm1 : q₁ ∈ Icc 0 (P + 1) := ⟨hq₁.1, by linarith [hq₁.2.2, hp.2]⟩
    have hm2 : q₂ ∈ Icc 0 (P + 1) := ⟨hq₂.1, by linarith [hq₂.2.2, hp.2]⟩
    have hdist : dist q₁ q₂ < δ₀ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq₁.2.1, hq₁.2.2, hq₂.2.1, hq₂.2.2]
    have hHlt := hosc q₁ hm1 q₂ hm2 hdist
    rw [Real.dist_eq, abs_lt] at hHlt; linarith
  rw [hamiltonianSupEnvelope_def, hamiltonianSubEnvelope_def, sub_le_iff_le_add]
  refine csSup_le (hSne.image H) ?_
  rintro _ ⟨q₁, hq₁, rfl⟩
  have hinf : H q₁ - σ ≤ sInf (H '' S) :=
    le_csInf (hSne.image H) fun _ ⟨q₂, hq₂, h⟩ ↦ h ▸ hpair q₁ hq₁ q₂ hq₂
  linarith

/-- Subsolution slice inequality from a two-time doubling Ekeland maximum. -/
private lemma subsolution_doubling_slice {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ}
    (hu : IsMetricViscositySubsolution H u) {k ε σ B t₁ T₁ δ tHat sHat : ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (ht0 : 0 < tHat) (htT : tHat < T₁)
    (xHat yHat : X)
    (hmax : ∀ x : X, ∀ t ∈ Icc 0 T₁,
      u (x, t) - k * dist x yHat ^ 2 - (1 / ε) * (t - sHat) ^ 2 - σ * t -
        B * (max (t - t₁) 0) ^ 2 - δ * dist x xHat ≤
      u (xHat, tHat) - k * dist xHat yHat ^ 2 - (1 / ε) * (tHat - sHat) ^ 2 - σ * tHat -
        B * (max (tHat - t₁) 0) ^ 2) :
    (1 / ε) * (2 * (tHat - sHat)) + σ +
      hamiltonianSubEnvelope H δ (2 * k * dist xHat yHat) ≤ 0 := by
  let g₁ : ℝ → ℝ := fun t ↦ (1 / ε) * (t - sHat) ^ 2 + σ * t + B * (max (t - t₁) 0) ^ 2
  have hg₁ (t : ℝ) : HasDerivAt g₁
      ((1 / ε) * (2 * (t - sHat)) + σ + B * (2 * max (t - t₁) 0)) t := by
    have hq : HasDerivAt (fun s : ℝ ↦ (s - sHat) ^ 2) (2 * (t - sHat)) t := by
      simpa [id] using ((hasDerivAt_id t).sub_const sHat).fun_pow 2
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / ε) * (s - sHat) ^ 2 + σ * s +
        B * (max (s - t₁) 0) ^ 2)
        ((1 / ε) * (2 * (t - sHat)) + σ * 1 + B * (2 * max (t - t₁) 0)) t :=
      ((hq.const_mul (1 / ε)).fun_add ((hasDerivAt_id t).const_mul σ)).fun_add
        ((hasDerivAt_max_sub_zero_sq t₁ t).const_mul B)
    simpa only [mul_one] using h1
  have hψ₁ : IsLowerRegularTestFunction (fun q : X × ℝ ↦ k * dist q.1 yHat ^ 2 + g₁ q.2) :=
    IsGeodesicSpace.isLowerRegularTestFunction_mul_dist_sq_add hk yHat
      (fun t _ ↦ (hg₁ t).differentiableAt) <| by
        have heq : deriv g₁ = fun t ↦ (1 / ε) * (2 * (t - sHat)) + σ + B * (2 * max (t - t₁) 0) :=
          funext fun t ↦ (hg₁ t).deriv
        rw [heq]; fun_prop
  have hloc : IsLocalMax (fun q : X × ℝ ↦
      u q - ((k * dist q.1 yHat ^ 2 + g₁ q.2) + (δ * dist q.1 xHat + (0 : ℝ)))) (xHat, tHat) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ xHat, ht0, htT⟩] with q hq
    have hle := hmax q.1 q.2 ⟨hq.2.1.le, hq.2.2.le⟩
    dsimp only [g₁] at hle ⊢; simp only [dist_self, mul_zero, add_zero] at hle ⊢; linarith
  have hineq := hu.deriv_add_hamiltonianSubEnvelope_le_of_dist_perturbation hH hψ₁ hδ xHat
    (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ differentiableAt_const 0) (by simpa using continuousOn_const)
    ht0 hloc
  have hder : deriv (fun t ↦ (k * dist xHat yHat ^ 2 + g₁ t) + (δ * dist xHat xHat + 0)) tHat =
      (1 / ε) * (2 * (tHat - sHat)) + σ + B * (2 * max (tHat - t₁) 0) := by
    rw [deriv_add_const, deriv_const_add]; exact (hg₁ tHat).deriv
  dsimp only at hineq
  rw [hder, metricLocalSlope_add_const, IsGeodesicSpace.metricLocalSlope_mul_dist_sq hk] at hineq
  have hBt : 0 ≤ B * (2 * max (tHat - t₁) 0) := by positivity
  linarith

/-- Supersolution slice inequality from a two-time doubling Ekeland maximum. -/
private lemma supersolution_doubling_slice {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {v : X × ℝ → ℝ}
    (hv : IsMetricViscositySupersolution H v) {k ε σ B t₁ T₁ δ tHat sHat : ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hs0 : 0 < sHat) (hsT : sHat < T₁)
    (xHat yHat : X)
    (hmax : ∀ y : X, ∀ s ∈ Icc 0 T₁,
      -v (y, s) - k * dist xHat y ^ 2 - (1 / ε) * (tHat - s) ^ 2 - σ * s -
        B * (max (s - t₁) 0) ^ 2 - δ * dist y yHat ≤
      -v (yHat, sHat) - k * dist xHat yHat ^ 2 - (1 / ε) * (tHat - sHat) ^ 2 - σ * sHat -
        B * (max (sHat - t₁) 0) ^ 2) :
    0 ≤ (1 / ε) * (2 * (tHat - sHat)) - σ +
      hamiltonianSupEnvelope H δ (2 * k * dist xHat yHat) := by
  let g₂ : ℝ → ℝ := fun s ↦ -((1 / ε) * (tHat - s) ^ 2) - σ * s - B * (max (s - t₁) 0) ^ 2
  have hg₂ (s : ℝ) : HasDerivAt g₂
      ((1 / ε) * (2 * (tHat - s)) - σ - B * (2 * max (s - t₁) 0)) s := by
    have hq : HasDerivAt (fun τ : ℝ ↦ (tHat - τ) ^ 2) (-(2 * (tHat - s))) s := by
      have h0 := ((hasDerivAt_id' s).const_sub tHat).fun_pow 2
      convert h0 using 1; ring
    have h1 : HasDerivAt (fun τ : ℝ ↦ -((1 / ε) * (tHat - τ) ^ 2) - σ * τ -
        B * (max (τ - t₁) 0) ^ 2)
        (-((1 / ε) * -(2 * (tHat - s))) - σ * 1 - B * (2 * max (s - t₁) 0)) s :=
      (((hq.const_mul (1 / ε)).neg).fun_sub ((hasDerivAt_id s).const_mul σ)).fun_sub
        ((hasDerivAt_max_sub_zero_sq t₁ s).const_mul B)
    simpa only [mul_neg, neg_neg, mul_one] using h1
  have hφ₁ : IsUpperRegularTestFunction (fun q : X × ℝ ↦ -(k * dist q.1 xHat ^ 2) + g₂ q.2) :=
    IsGeodesicSpace.isUpperRegularTestFunction_neg_mul_dist_sq_add hk xHat
      (fun s _ ↦ (hg₂ s).differentiableAt) <| by
        have heq : deriv g₂ = fun s ↦ (1 / ε) * (2 * (tHat - s)) - σ - B * (2 * max (s - t₁) 0) :=
          funext fun s ↦ (hg₂ s).deriv
        rw [heq]; fun_prop
  have hφ₂ : IsMetricTestFunction (-(fun q : X × ℝ ↦ δ * dist q.1 yHat + (0 : ℝ))) :=
    (isMetricTestFunction_mul_dist_add hδ yHat (g := fun _ ↦ (0 : ℝ))
      (fun _ _ ↦ differentiableAt_const 0) (by simpa using continuousOn_const)).neg
  have hloc : IsLocalMin (fun q : X × ℝ ↦
      v q - ((-(k * dist q.1 xHat ^ 2) + g₂ q.2) +
        (-(fun r : X × ℝ ↦ δ * dist r.1 yHat + (0 : ℝ))) q)) (yHat, sHat) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ yHat, hs0, hsT⟩] with q hq
    have hle := hmax q.1 q.2 ⟨hq.2.1.le, hq.2.2.le⟩
    rw [dist_comm xHat q.1, dist_comm xHat yHat] at hle
    dsimp only [g₂, Pi.neg_apply] at hle ⊢
    simp only [dist_self, mul_zero, add_zero, neg_zero] at hle ⊢
    linarith
  have hslope_bd : upperSemicontinuousSlopeEnvelope
      (-(fun q : X × ℝ ↦ δ * dist q.1 yHat + (0 : ℝ))) (yHat, sHat) ≤ δ := by
    rw [upperSemicontinuousSlopeEnvelope_neg]
    exact upperSemicontinuousSlopeEnvelope_mul_dist_add_le hδ yHat (fun _ ↦ 0) (yHat, sHat)
  have hineq := hv.le_deriv_add_hamiltonianSupEnvelope_of_slope_le hH hφ₁ hφ₂ hs0 hloc hslope_bd
  have hder : deriv (fun s ↦ (-(k * dist yHat xHat ^ 2) + g₂ s) +
      (-(fun r : X × ℝ ↦ δ * dist r.1 yHat + (0 : ℝ))) (yHat, s)) sHat =
      (1 / ε) * (2 * (tHat - sHat)) - σ - B * (2 * max (sHat - t₁) 0) := by
    simp only [Pi.neg_apply, dist_self, mul_zero, add_zero, neg_zero]
    rw [deriv_const_add]; exact (hg₂ sHat).deriv
  have hslope : metricLocalSlope (fun y ↦ -(k * dist y xHat ^ 2) + g₂ sHat) yHat =
      2 * k * dist xHat yHat := by
    rw [metricLocalSlope_add_const,
      show (fun y ↦ -(k * dist y xHat ^ 2)) = -(fun y ↦ k * dist y xHat ^ 2) from rfl,
      metricLocalSlope_neg, IsGeodesicSpace.metricLocalSlope_mul_dist_sq hk, dist_comm yHat xHat]
  dsimp only at hineq
  rw [hder, hslope] at hineq
  have hBs : 0 ≤ B * (2 * max (sHat - t₁) 0) := by positivity
  linarith

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsGeodesicSpace X]

/-- **Comparison principle** (Gangbo–Święch 2015, Theorem 7.5) in a complete geodesic space
under `ContinuousOn H (Ici 0)`, one-sided linear growth, and cross-Lipschitz initial
comparison `u(x, 0) - v(y, 0) ≤ L₀ d(x, y)`. -/
theorem le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {u v : X × ℝ → ℝ}
    (hu_usc : UpperSemicontinuousOn u (univ ×ˢ Ici 0)) (hu : IsMetricViscositySubsolution H u)
    (hv_lsc : LowerSemicontinuousOn v (univ ×ˢ Ici 0)) (hv : IsMetricViscositySupersolution H v)
    (x₀ : X) {C₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) ≤ C₀ * (dist x₀ x + t + 1))
    (hv_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → -(C₀ * (dist x₀ y + s + 1)) ≤ v (y, s))
    (hinit : ∀ x y : X, u (x, 0) - v (y, 0) ≤ L₀ * dist x y)
    (x₁ : X) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    u (x₁, t₁) ≤ v (x₁, t₁) := by
  by_contra hlt; push Not at hlt
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h0 ↦ by
    subst h0; have := hinit x₁ x₁; rw [dist_self, mul_zero] at this; linarith
  obtain ⟨L, _, A, hA, htwo⟩ := exists_sub_le_mul_dist_add_of_linear_growth hH hu_usc hu hv_lsc hv
    x₀ hL₀ hu_grow hv_grow hinit
  set η := u (x₁, t₁) - v (x₁, t₁); have hη : 0 < η := sub_pos.2 hlt
  set T₁ := t₁ + 1; have hT₁ : 0 < T₁ := by positivity
  set σ := η / (8 * t₁); have hσ : 0 < σ := div_pos hη (by positivity)
  set k := (L ^ 2 + 1) / η; have hk : 0 < k := div_pos (by positivity) hη
  set ε := η / (A ^ 2 + 1)
  have hk_bd : L ^ 2 / (4 * k) < η / 4 := by
    have heq : L ^ 2 / (4 * k) = L ^ 2 * η / (4 * (L ^ 2 + 1)) := by dsimp [k]; field_simp [hη.ne']
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
  have hε_bd : A ^ 2 / (4 * (1 / ε)) < η / 4 := by
    have heq : A ^ 2 / (4 * (1 / ε)) = A ^ 2 * η / (4 * (A ^ 2 + 1)) := by
      dsimp [ε]; field_simp [hη.ne']
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
  set M₀ := η / 4 + 2 * A * T₁
  set B := max 0 (M₀ - 3 * η / 4) + 1; have hB : 0 < B := by positivity
  set P := L + Real.sqrt (8 * k * A * T₁ + L ^ 2)
  obtain ⟨δ, hδ, _, hosc⟩ := exists_delta_hamiltonian_osc_lt hH (P := P) hσ
  let Φ : (X × X) × (ℝ × ℝ) → ℝ := fun w ↦
    u (w.1.1, w.2.1) - v (w.1.2, w.2.2) - k * dist w.1.1 w.1.2 ^ 2 -
      (1 / ε) * (w.2.1 - w.2.2) ^ 2 - σ * (w.2.1 + w.2.2) -
      B * (max (w.2.1 - t₁) 0) ^ 2 - B * (max (w.2.2 - t₁) 0) ^ 2
  have hΦ_val : Φ ((x₁, x₁), (t₁, t₁)) = 3 * η / 4 := by
    dsimp [Φ]; rw [dist_self, sub_self, max_self]
    have hσt : σ * (t₁ + t₁) = η / 4 := by dsimp [σ]; field_simp [ht₁_pos.ne']; ring
    ring_nf at hσt ⊢; linarith
  have hΦ_usc : UpperSemicontinuousOn Φ (univ ×ˢ (Icc 0 T₁ ×ˢ Icc 0 T₁)) := by
    let S : Set ((X × X) × (ℝ × ℝ)) := univ ×ˢ (Icc 0 T₁ ×ˢ Icc 0 T₁)
    have h1 : UpperSemicontinuousOn (fun w : (X × X) × (ℝ × ℝ) ↦ u (w.1.1, w.2.1)) S :=
      hu_usc.comp (continuous_fst.fst.prodMk continuous_snd.fst).continuousOn
        fun _ hw ↦ ⟨mem_univ _, hw.2.1.1⟩
    have h2 : UpperSemicontinuousOn (fun w : (X × X) × (ℝ × ℝ) ↦ -v (w.1.2, w.2.2)) S :=
      hv_lsc.neg.comp (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
        fun _ hw ↦ ⟨mem_univ _, hw.2.2.1⟩
    have hpen : Continuous fun w : (X × X) × (ℝ × ℝ) ↦
        -(k * dist w.1.1 w.1.2 ^ 2) + -((1 / ε) * (w.2.1 - w.2.2) ^ 2) +
          -(σ * (w.2.1 + w.2.2)) + -(B * (max (w.2.1 - t₁) 0) ^ 2) +
          -(B * (max (w.2.2 - t₁) 0) ^ 2) := by fun_prop
    have heq : Φ = fun w ↦ (u (w.1.1, w.2.1) + -v (w.1.2, w.2.2)) +
        (-(k * dist w.1.1 w.1.2 ^ 2) + -((1 / ε) * (w.2.1 - w.2.2) ^ 2) +
          -(σ * (w.2.1 + w.2.2)) + -(B * (max (w.2.1 - t₁) 0) ^ 2) +
          -(B * (max (w.2.2 - t₁) 0) ^ 2)) := by ext w; dsimp [Φ]; ring
    rw [heq]; exact (h1.add h2).add hpen.continuousOn.upperSemicontinuousOn
  have hΦ_le_M₀ : ∀ x y : X, ∀ {t s : ℝ}, t ∈ Icc 0 T₁ → s ∈ Icc 0 T₁ →
      Φ ((x, y), (t, s)) ≤ M₀ - B * (max (t - t₁) 0) ^ 2 - B * (max (s - t₁) 0) ^ 2 := by
    intro x y t s ht hs
    have h1 := htwo x y ht.1 hs.1
    have h2 := linear_sub_sq_le (c := L) hk (dist x y)
    have h3 : A * (t + s) ≤ 2 * A * T₁ := by
      linarith [mul_le_mul_of_nonneg_left (by linarith [ht.2, hs.2] : t + s ≤ 2 * T₁) hA]
    have h4 : 0 ≤ (1 / ε) * (t - s) ^ 2 := by positivity
    have h5 : 0 ≤ σ * (t + s) := mul_nonneg hσ.le (add_nonneg ht.1 hs.1)
    dsimp [Φ, M₀]; linarith
  have hΦ_bdd : BddAbove (Φ '' (univ ×ˢ (Icc 0 T₁ ×ˢ Icc 0 T₁))) := by
    refine ⟨M₀, ?_⟩; rintro _ ⟨⟨⟨x, y⟩, ⟨t, s⟩⟩, ⟨_, ht, hs⟩, rfl⟩
    have h1 : 0 ≤ B * (max (t - t₁) 0) ^ 2 := by positivity
    have h2 : 0 ≤ B * (max (s - t₁) 0) ^ 2 := by positivity
    linarith [hΦ_le_M₀ x y ht hs]
  obtain ⟨⟨xHat, yHat⟩, ⟨tHat, sHat⟩, htsHat, hstep, hmax, _⟩ :=
    exists_max_sub_mul_dist_on_prod_compact_of_upperSemicontinuousOn
      ((nonempty_Icc.2 hT₁.le).prod (nonempty_Icc.2 hT₁.le)) (isCompact_Icc.prod isCompact_Icc)
      hΦ_usc hΦ_bdd (x₁, x₁) (k₀ := (t₁, t₁)) ⟨⟨ht₁, by linarith⟩, ⟨ht₁, by linarith⟩⟩ hδ
  have hΦ_ge : 3 * η / 4 ≤ Φ ((xHat, yHat), (tHat, sHat)) := by
    have : 0 ≤ δ * dist (xHat, yHat) (x₁, x₁) := mul_nonneg hδ.le dist_nonneg
    linarith [hΦ_val, hstep]
  have hBt : 0 ≤ B * (max (tHat - t₁) 0) ^ 2 := by positivity
  have hBs : 0 ≤ B * (max (sHat - t₁) 0) ^ 2 := by positivity
  have hσts : 0 ≤ σ * (tHat + sHat) := mul_nonneg hσ.le (add_nonneg htsHat.1.1 htsHat.2.1)
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htsHat.1.1 fun h0 ↦ by
    have h1 := htwo xHat yHat htsHat.1.1 htsHat.2.1
    have h2 := linear_sub_sq_le (c := L) hk (dist xHat yHat)
    have h3 := linear_sub_sq_le (c := A) (k := 1 / ε) (by positivity) sHat
    dsimp only [Φ] at hΦ_ge; rw [← h0] at h1 hΦ_ge hBt hσts
    dsimp only at h1; rw [zero_add] at h1; rw [zero_sub, neg_sq, zero_add] at hΦ_ge; linarith
  have hsHat_pos : 0 < sHat := lt_of_le_of_ne htsHat.2.1 fun h0 ↦ by
    have h1 := htwo xHat yHat htsHat.1.1 htsHat.2.1
    have h2 := linear_sub_sq_le (c := L) hk (dist xHat yHat)
    have h3 := linear_sub_sq_le (c := A) (k := 1 / ε) (by positivity) tHat
    dsimp only [Φ] at hΦ_ge; rw [← h0] at h1 hΦ_ge hBs hσts
    dsimp only at h1; rw [add_zero] at h1; rw [sub_zero, add_zero] at hΦ_ge; linarith
  have hTsub : max (T₁ - t₁) 0 = 1 := by dsimp [T₁]; rw [add_sub_cancel_left]; norm_num
  have hB_ge : M₀ - 3 * η / 4 + 1 ≤ B := by
    dsimp [B]; linarith [le_max_right (0 : ℝ) (M₀ - 3 * η / 4)]
  have htHat_lt : tHat < T₁ := lt_of_le_of_ne htsHat.1.2 fun hT ↦ by
    have h1 := hΦ_le_M₀ xHat yHat htsHat.1 htsHat.2
    rw [hT, hTsub, one_pow, mul_one] at h1; rw [hT] at hΦ_ge; linarith
  have hsHat_lt : sHat < T₁ := lt_of_le_of_ne htsHat.2.2 fun hT ↦ by
    have h1 := hΦ_le_M₀ xHat yHat htsHat.1 htsHat.2
    rw [hT, hTsub, one_pow, mul_one] at h1; rw [hT] at hΦ_ge; linarith
  set pHat := 2 * k * dist xHat yHat
  have hpHat_le : pHat ≤ P := by
    have h1 := htwo xHat yHat htsHat.1.1 htsHat.2.1
    have h2 : A * (tHat + sHat) ≤ 2 * A * T₁ := by
      linarith [mul_le_mul_of_nonneg_left (by linarith [htsHat.1.2, htsHat.2.2] :
        tHat + sHat ≤ 2 * T₁) hA]
    have h3 : 0 ≤ (1 / ε) * (tHat - sHat) ^ 2 := by positivity
    dsimp [Φ] at hΦ_ge
    have hquad : k * dist xHat yHat ^ 2 - L * dist xHat yHat ≤ 2 * A * T₁ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 4 * k)
    have hid : (pHat - L) ^ 2 =
        4 * k * (k * dist xHat yHat ^ 2 - L * dist xHat yHat) + L ^ 2 := by dsimp [pHat]; ring
    have hsq : (pHat - L) ^ 2 ≤ 8 * k * A * T₁ + L ^ 2 := by linarith [hid]
    have hrt : pHat - L ≤ Real.sqrt (8 * k * A * T₁ + L ^ 2) :=
      (le_abs_self _).trans (Real.sqrt_sq_eq_abs (pHat - L) ▸ Real.sqrt_le_sqrt hsq)
    dsimp [P]; linarith
  have hsub_max : ∀ x : X, ∀ t ∈ Icc 0 T₁,
      u (x, t) - k * dist x yHat ^ 2 - (1 / ε) * (t - sHat) ^ 2 - σ * t -
        B * (max (t - t₁) 0) ^ 2 - δ * dist x xHat ≤
      u (xHat, tHat) - k * dist xHat yHat ^ 2 - (1 / ε) * (tHat - sHat) ^ 2 - σ * tHat -
        B * (max (tHat - t₁) 0) ^ 2 := fun x t ht ↦ by
    have hle := hmax (x, yHat) (t, sHat) ⟨ht, htsHat.2⟩
    rw [show dist (x, yHat) (xHat, yHat) = dist x xHat by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]] at hle
    dsimp only [Φ] at hle; linarith
  have hsup_max : ∀ y : X, ∀ s ∈ Icc 0 T₁,
      -v (y, s) - k * dist xHat y ^ 2 - (1 / ε) * (tHat - s) ^ 2 - σ * s -
        B * (max (s - t₁) 0) ^ 2 - δ * dist y yHat ≤
      -v (yHat, sHat) - k * dist xHat yHat ^ 2 - (1 / ε) * (tHat - sHat) ^ 2 - σ * sHat -
        B * (max (sHat - t₁) 0) ^ 2 := fun y s hs ↦ by
    have hle := hmax (xHat, y) (tHat, s) ⟨htsHat.1, hs⟩
    rw [show dist (xHat, y) (xHat, yHat) = dist y yHat by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]] at hle
    dsimp only [Φ] at hle; linarith
  have hsub_ineq := subsolution_doubling_slice hH hu hk.le hB.le hδ.le htHat_pos htHat_lt
    xHat yHat hsub_max
  have hsup_ineq := supersolution_doubling_slice hH hv hk.le hB.le hδ.le hsHat_pos hsHat_lt
    xHat yHat hsup_max
  linarith [hosc pHat ⟨by positivity, hpHat_le⟩]

/-- Comparison principle specialization for a shared `K`-Lipschitz initial datum `u₀`. -/
theorem le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀)
    {u v : X × ℝ → ℝ} (hu_usc : UpperSemicontinuousOn u (univ ×ˢ Ici 0))
    (hu : IsMetricViscositySubsolution H u) (hv_lsc : LowerSemicontinuousOn v (univ ×ˢ Ici 0))
    (hv : IsMetricViscositySupersolution H v) (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) ≤ C₀ * (dist x₀ x + t + 1))
    (hv_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → -(C₀ * (dist x₀ y + s + 1)) ≤ v (y, s))
    (hu_init : ∀ x : X, u (x, 0) ≤ u₀ x) (hv_init : ∀ y : X, u₀ y ≤ v (y, 0))
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) ≤ v (x, t) :=
  le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution hH hu_usc hu hv_lsc hv x₀
    K.coe_nonneg hu_grow hv_grow (fun a b ↦ by
      have hlip := (le_abs_self (u₀ a - u₀ b)).trans
        (Real.dist_eq (u₀ a) (u₀ b) ▸ hu₀.dist_le_mul a b)
      linarith [hu_init a, hv_init b]) x ht

/-- **Uniqueness** of metric viscosity solutions of `∂_t u + H(|\nabla u|) = 0` under
`ContinuousOn H (Ici 0)`, `K`-Lipschitz initial datum, and linear growth. -/
theorem eq_of_isMetricViscositySolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {u v : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsMetricViscositySolution H u)
    (hv_cont : ContinuousOn v (univ ×ˢ Ici 0)) (hv : IsMetricViscositySolution H v)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hv_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → |v (y, s)| ≤ C₀ * (dist x₀ y + s + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (hv_init : ∀ y : X, v (y, 0) = u₀ y)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = v (x, t) := by
  obtain ⟨hu_sub, hu_sup⟩ := (isMetricViscositySolution_iff H u).1 hu
  obtain ⟨hv_sub, hv_sup⟩ := (isMetricViscositySolution_iff H v).1 hv
  exact le_antisymm
    (le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith hH hu₀
      hu_cont.upperSemicontinuousOn hu_sub hv_cont.lowerSemicontinuousOn hv_sup x₀
      (fun a r hr ↦ (le_abs_self _).trans (hu_grow a r hr))
      (fun b s hs ↦ (abs_le.1 (hv_grow b s hs)).1)
      (fun a ↦ (hu_init a).le) (fun b ↦ (hv_init b).ge) x ht)
    (le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith hH hu₀
      hv_cont.upperSemicontinuousOn hv_sub hu_cont.lowerSemicontinuousOn hu_sup x₀
      (fun a r hr ↦ (le_abs_self _).trans (hv_grow a r hr))
      (fun b s hs ↦ (abs_le.1 (hu_grow b s hs)).1)
      (fun a ↦ (hv_init a).le) (fun b ↦ (hu_init b).ge) x ht)

/-- **Uniqueness** of metric viscosity solutions of `∂_t u - H(|\nabla u|) = 0` (`(HJ2)`). -/
theorem eq_of_isNegativeMetricViscositySolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {u v : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsNegativeMetricViscositySolution H u)
    (hv_cont : ContinuousOn v (univ ×ˢ Ici 0)) (hv : IsNegativeMetricViscositySolution H v)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hv_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → |v (y, s)| ≤ C₀ * (dist x₀ y + s + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (hv_init : ∀ y : X, v (y, 0) = u₀ y)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = v (x, t) := by
  have h := eq_of_isMetricViscositySolution hH hu₀.neg hu_cont.neg
    ((isNegativeMetricViscositySolution_iff_neg H u).1 hu) hv_cont.neg
    ((isNegativeMetricViscositySolution_iff_neg H v).1 hv) x₀
    (fun a r hr ↦ by simpa using hu_grow a r hr) (fun b s hs ↦ by simpa using hv_grow b s hs)
    (fun a ↦ by simp [hu_init a]) (fun b ↦ by simp [hv_init b]) x ht
  simp only [Pi.neg_apply] at h; linarith

/-- **Hopf–Lax representation** for `(HJ)`: every continuous linear-growth metric viscosity
solution equals `metricHopfLax H u₀` on `X × [0, ∞)`. -/
theorem IsCoerciveConvexHamiltonian.eq_metricHopfLax_of_isMetricViscositySolution
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsMetricViscositySolution H u)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = metricHopfLax H u₀ x t := by
  set C := max C₀ (|u₀ x₀| + (K : ℝ) + H K)
  exact eq_of_isMetricViscositySolution hH.continuousOn hu₀ hu_cont hu
    (hH.continuousOn_metricHopfLax hu₀) (hH.isMetricViscositySolution_metricHopfLax hu₀) x₀
    (fun a r hr ↦ (hu_grow a r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun y s hs ↦ (hH.abs_metricHopfLax_le_mul_dist_add_add_one hu₀ x₀ y hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hu_init (fun y ↦ metricHopfLax_of_nonpos H u₀ y le_rfl) x ht

/-- Full `iff` Hopf–Lax characterization of metric viscosity solutions of `(HJ)` with
linear growth. -/
theorem IsCoerciveConvexHamiltonian.isMetricViscositySolution_iff_eq_metricHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0))
    (hu_grow : ∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
      |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) :
    IsMetricViscositySolution H u ↔
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) = metricHopfLax H u₀ x t := by
  refine ⟨fun hu x t ht ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨x₀, C₀, hgrow⟩ := hu_grow
    exact hH.eq_metricHopfLax_of_isMetricViscositySolution hu₀ hu_cont hu x₀ hgrow hu_init x ht
  · exact (isMetricViscositySolution_congr_on_Ioi fun p hp ↦ heq p.1 p.2 hp.le).2
      (hH.isMetricViscositySolution_metricHopfLax hu₀)

/-- **Supremal Hopf–Lax representation** for `(HJ2)` (`∂_t u - H(|\nabla u|) = 0`). -/
theorem IsCoerciveConvexHamiltonian.eq_metricSupHopfLax_of_isNegativeMetricViscositySolution
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsNegativeMetricViscositySolution H u)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = metricSupHopfLax H u₀ x t := by
  have hneg := hH.eq_metricHopfLax_of_isMetricViscositySolution hu₀.neg hu_cont.neg
    ((isNegativeMetricViscositySolution_iff_neg H u).1 hu) x₀
    (fun a r hr ↦ by simpa using hu_grow a r hr) (fun a ↦ by simp [hu_init a]) x ht
  change -u (x, t) = metricHopfLax H (fun y ↦ -u₀ y) x t at hneg
  rw [metricSupHopfLax_eq_neg_metricHopfLax_neg]; linarith

/-- Full `iff` supremal Hopf–Lax characterization of metric viscosity solutions of `(HJ2)`. -/
theorem IsCoerciveConvexHamiltonian.isNegativeMetricViscositySolution_iff_eq_metricSupHopfLax
    {H : ℝ → ℝ} (hH : IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0))
    (hu_grow : ∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
      |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) :
    IsNegativeMetricViscositySolution H u ↔
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) = metricSupHopfLax H u₀ x t := by
  refine ⟨fun hu x t ht ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨x₀, C₀, hgrow⟩ := hu_grow
    exact hH.eq_metricSupHopfLax_of_isNegativeMetricViscositySolution hu₀ hu_cont hu x₀ hgrow
      hu_init x ht
  · rw [isNegativeMetricViscositySolution_iff_neg]
    refine (isMetricViscositySolution_congr_on_Ioi fun p hp ↦ ?_).2
      (hH.isMetricViscositySolution_metricHopfLax hu₀.neg)
    simp only [Pi.neg_apply, heq p.1 p.2 hp.le, metricSupHopfLax_eq_neg_metricHopfLax_neg, neg_neg]
    rfl

/-- **Eikonal Hopf–Lax representation** for `∂_t u + |\nabla u| = 0`. -/
theorem eq_eikonalInfHopfLax_of_isMetricViscositySolution {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsMetricViscositySolution id u)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = eikonalInfHopfLax u₀ x t := by
  set C := max C₀ (|u₀ x₀| + (K : ℝ))
  exact eq_of_isMetricViscositySolution continuousOn_id hu₀ hu_cont hu
    (continuousOn_eikonalInfHopfLax hu₀) (isMetricViscositySolution_eikonalInfHopfLax hu₀) x₀
    (fun a r hr ↦ (hu_grow a r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun y s hs ↦ (abs_eikonalInfHopfLax_le_mul_dist_add_add_one hu₀ x₀ y hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hu_init (fun y ↦ eikonalInfHopfLax_of_nonpos u₀ y le_rfl) x ht

/-- Full `iff` Eikonal Hopf–Lax characterization of solutions of `∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySolution_iff_eq_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0))
    (hu_grow : ∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
      |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) :
    IsMetricViscositySolution id u ↔
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) = eikonalInfHopfLax u₀ x t := by
  refine ⟨fun hu x t ht ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨x₀, C₀, hgrow⟩ := hu_grow
    exact eq_eikonalInfHopfLax_of_isMetricViscositySolution hu₀ hu_cont hu x₀ hgrow hu_init x ht
  · exact (isMetricViscositySolution_congr_on_Ioi fun p hp ↦ heq p.1 p.2 hp.le).2
      (isMetricViscositySolution_eikonalInfHopfLax hu₀)

/-- **Supremal Eikonal Hopf–Lax representation** for `∂_t u - |\nabla u| = 0`. -/
theorem eq_eikonalSupHopfLax_of_isNegativeMetricViscositySolution {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0)) (hu : IsNegativeMetricViscositySolution id u)
    (x₀ : X) {C₀ : ℝ}
    (hu_grow : ∀ x : X, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    u (x, t) = eikonalSupHopfLax u₀ x t := by
  have hneg := eq_eikonalInfHopfLax_of_isMetricViscositySolution hu₀.neg hu_cont.neg
    ((isNegativeMetricViscositySolution_iff_neg id u).1 hu) x₀
    (fun a r hr ↦ by simpa using hu_grow a r hr) (fun a ↦ by simp [hu_init a]) x ht
  change -u (x, t) = eikonalInfHopfLax (fun y ↦ -u₀ y) x t at hneg
  rw [eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg]; linarith

/-- Full `iff` supremal Eikonal Hopf–Lax characterization of solutions of
`∂_t u - |\nabla u| = 0`. -/
theorem isNegativeMetricViscositySolution_iff_eq_eikonalSupHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {u : X × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici 0))
    (hu_grow : ∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
      |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : X, u (x, 0) = u₀ x) :
    IsNegativeMetricViscositySolution id u ↔
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → u (x, t) = eikonalSupHopfLax u₀ x t := by
  refine ⟨fun hu x t ht ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨x₀, C₀, hgrow⟩ := hu_grow
    exact eq_eikonalSupHopfLax_of_isNegativeMetricViscositySolution hu₀ hu_cont hu x₀ hgrow
      hu_init x ht
  · rw [isNegativeMetricViscositySolution_iff_neg]
    refine (isMetricViscositySolution_congr_on_Ioi fun p hp ↦ ?_).2
      (isMetricViscositySolution_eikonalInfHopfLax hu₀.neg)
    simp only [Pi.neg_apply, heq p.1 p.2 hp.le, eikonalSupHopfLax_eq_neg_eikonalInfHopfLax_neg,
      neg_neg]
    rfl

end ComparisonAndUniqueness

section ComparisonWitnesses

/-- Concrete representation witness on `ℝ`: the linear solution `(x, t) ↦ x - t` of
`∂_t u + |\nabla u| = 0` coincides with `eikonalInfHopfLax id x t` for all `t ≥ 0`. -/
theorem eikonalInfHopfLax_id_eq_sub (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    eikonalInfHopfLax id x t = x - t :=
  (eq_eikonalInfHopfLax_of_isMetricViscositySolution (K := 1) LipschitzWith.id
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2).continuousOn
    isMetricViscositySolution_eikonal_sub (0 : ℝ) (C₀ := 1)
    (fun y s hs ↦ by
      rw [one_mul, Real.dist_eq, zero_sub, abs_neg]
      have h1 : |y - s| ≤ |y| + |s| := abs_sub y s
      rw [abs_of_nonneg hs] at h1
      dsimp only; linarith)
    (fun y ↦ sub_zero y) x ht).symm

end ComparisonWitnesses

end PaperLib.MetricViscosity
