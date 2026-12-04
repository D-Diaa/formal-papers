/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PDE.AlexandrovMongeAmpere
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.PDE.MongeAmpere
import TauCeti.Analysis.Convex.MongeAmpere.Basic

/-!
# Caffarelli Interior Regularity for Real Monge–Ampère Equations

This module provides Caffarelli's interior regularity pillar for the real Monge–Ampère equation
built on the Alexandrov measure infrastructure in `PaperLib.Analysis.PDE.AlexandrovMongeAmpere`,
together with its Brenier optimal-transport corollary, a smooth radial bowl base case, and
Pogorelov's sharpness counterexample in dimension `n ≥ 3`.

All proved theorems and base cases use standard Lean axioms; `caffarelli_monge_ampere_regularity`
is the sole literature `megatheorem` pillar in this file.

## Main results

* `PaperLib.Analysis.PDE.caffarelli_monge_ampere_regularity`: Caffarelli's interior strict
  convexity, `C^{1,α}`, and `C^{2,β}` regularity theorem.
* `PaperLib.Analysis.PDE.caffarelli_brenier_map_injOn_and_holder`: injectivity and Hölder
  regularity of the Brenier map `∇ u`.
* `PaperLib.Analysis.PDE.radialBowl_caffarelli_regularity`: smooth radial bowl base case on
  `ball (0 : E) R` proved directly on standard Lean axioms.
* `PaperLib.Analysis.PDE.pogorelov_caffarelli_dirichlet_necessity`: three-dimensional Pogorelov
  counterexample showing the necessity of homogeneous Dirichlet boundary data, proved directly on
  standard Lean axioms.

## References

* L. A. Caffarelli, *Interior a priori estimates for solutions of fully non-linear equations*,
  Ann. of Math. (2) **130** (1989), no. 1, 189–213 (`10.2307/1971480`); *A localization property
  of viscosity solutions to the Monge–Ampère equation and their strict convexity*, Ann. of Math.
  (2) **131** (1990), no. 1, 129–134 (`10.2307/1971509`); *Interior `W^{2,p}` estimates for
  solutions of the Monge–Ampère equation*, Ann. of Math. (2) **131** (1990), no. 1, 135–150
  (`10.2307/1971510`); *Some regularity properties of solutions of Monge Ampère equation*, Comm.
  Pure Appl. Math. **44** (1991), no. 8–9, 965–969.
* Y. Brenier, *Polar factorization and monotone rearrangement of vector-valued functions*, Comm.
  Pure Appl. Math. **44** (1991), no. 4, 375–417 (`10.1002/cpa.3160440402`).
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, Chapter 3 (`10.4171/170`).
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Birkhäuser, 2016, Chapters 5 and 6
  (1st ed. 2001, `10.1007/978-1-4612-0195-3`).
* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloquium Publications
  **43**, 1995 (`10.1090/coll/043`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Caffarelli Interior Regularity Pillar and Brenier Corollary -/

section CaffarelliRegularity

/-- **Caffarelli Interior Regularity Theorem for the Real Monge–Ampère Equation**
(L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation
and their strict convexity*, Ann. of Math. (2) **131** (1990), no. 1, 129–134
(`10.2307/1971509`); *Some regularity properties of solutions of Monge Ampère equation*, Comm.
Pure Appl. Math. **44** (1991), no. 8–9, 965–969; *Interior `W^{2,p}` estimates for solutions of
the Monge–Ampère equation*, Ann. of Math. (2) **131** (1990), no. 1, 135–150, Theorem 2
(`10.2307/1971510`); A. Figalli, *The Monge–Ampère Equation and Its Applications*, EMS, 2017,
Chapter 3 (`10.4171/170`); C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Birkhäuser,
2016, Chapters 5–6):
let `Ω ⊆ E` be a bounded open convex domain (`dim E ≥ 1`), `K ⊆ Ω` be compact, and `u ∈ C(Ω̄)` be a
convex potential vanishing on `∂Ω` whose Monge–Ampère measure is pinched between `0 < lam ≤ Lam`:
`(volume.restrict Ω).withDensity lam ≤ μ_u ≤ (volume.restrict Ω).withDensity Lam`. Then:
1. `u` is strictly convex on `Ω`;
2. `u ∈ C¹(Ω)` and `∇ u` is `α`-Hölder continuous on `K` for some `α ∈ (0, 1)`;
3. if `μ_u` has `β`-Hölder continuous density `f` (`β ∈ (0, 1)`) pinched in `[lam, Lam]`, then
   `u ∈ C²(Ω)` and the Hessian `fderiv ℝ (∇ u)` is `β`-Hölder continuous on `K`. -/
megatheorem caffarelli_monge_ampere_regularity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω K : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hdir : ∀ x ∈ frontier Ω, u x = 0)
    (hlo : (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal lam) ≤
      mongeAmpereMeasure volume Ω u)
    (hhi : mongeAmpereMeasure volume Ω u ≤
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal Lam)) :
    StrictConvexOn ℝ Ω u ∧
      (ContDiffOn ℝ 1 u Ω ∧ ∃ (α C : ℝ≥0), α ∈ Ioo 0 1 ∧ HolderOnWith C α (∇ u) K) ∧
      (∀ (f : E → ℝ) (β Cf : ℝ≥0),
        β ∈ Ioo 0 1 → HolderOnWith Cf β f Ω →
        (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Lam) →
        mongeAmpereMeasure volume Ω u =
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
        ContDiffOn ℝ 2 u Ω ∧ ∃ C₂ : ℝ≥0, HolderOnWith C₂ β (fderiv ℝ (∇ u)) K)

/-- Under Caffarelli's pinching and zero-Dirichlet hypotheses, the Brenier optimal-transport map
`∇ u` is injective on `Ω` and Hölder continuous on every compact subset `K ⊆ Ω`. -/
@[megatheorem_corollary]
theorem caffarelli_brenier_map_injOn_and_holder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω K : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hdir : ∀ x ∈ frontier Ω, u x = 0)
    (hlo : (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal lam) ≤
      mongeAmpereMeasure volume Ω u)
    (hhi : mongeAmpereMeasure volume Ω u ≤
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal Lam)) :
    InjOn (∇ u) Ω ∧ ∃ (α C : ℝ≥0), α ∈ Ioo 0 1 ∧ HolderOnWith C α (∇ u) K := by
  obtain ⟨hstrict, ⟨hc1, hhold⟩, _⟩ :=
    caffarelli_monge_ampere_regularity hΩo hΩb hΩc hK hKΩ hlam hLam hu huc hdir hlo hhi
  refine ⟨?_, hhold⟩
  intro x₁ hx₁ x₂ hx₂ hgrad_eq
  by_contra hne
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  set F : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hF_conv : Convex ℝ {p : E × ℝ | F p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hu
  have hF_bot : ∀ x, F x ≠ ⊥ := fun x ↦ by dsimp [F]; split_ifs <;> simp
  have hsub : ∀ z ∈ Ω, ∀ x' ∈ Ω, u z + ⟪x' - z, ∇ u z⟫_ℝ ≤ u x' := fun z hz ↦ by
    have hnhd : (fun y ↦ (F y).toReal) =ᶠ[𝓝 z] u := by
      filter_upwards [hΩo.mem_nhds hz] with y hy; simp [F, hy]
    have hd_z : DifferentiableAt ℝ (fun y ↦ (F y).toReal) z :=
      ((hc1.differentiableOn one_ne_zero z hz).differentiableAt
        (hΩo.mem_nhds hz)).congr_of_eventuallyEq hnhd
    have hmem := (TauCeti.mem_subdifferential_ite_iff (innerₗ E) hz).mp
      (TauCeti.gradient_toReal_mem_subdifferential hF_conv hF_bot (by simp [hz]) hd_z)
    rw [hnhd.gradient.self_of_nhds] at hmem
    simpa only [innerₗ_apply_apply] using hmem
  set m : E := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hmΩ : m ∈ Ω := hΩc hx₁ hx₂ (by positivity) (by positivity) (by norm_num)
  have h₁ := hsub x₁ hx₁ m hmΩ
  have h₂ := hsub x₂ hx₂ m hmΩ
  rw [hgrad_eq] at h₁
  have hcancel : ⟪m - x₁, ∇ u x₂⟫_ℝ + ⟪m - x₂, ∇ u x₂⟫_ℝ = 0 := by
    rw [← inner_add_left]
    have h0 : (m - x₁) + (m - x₂) = 0 := by
      dsimp only [m]
      module
    rw [h0, inner_zero_left]
  have hm_strict : u m < (1 / 2 : ℝ) * u x₁ + (1 / 2 : ℝ) * u x₂ := by
    simpa [smul_eq_mul, m] using
      hstrict.2 hx₁ hx₂ hne (by positivity) (by positivity) (by norm_num)
  linarith

end CaffarelliRegularity

/-! ### 2. Base Case, Sharpness Counterexample, and Joint Non-Vacuity Witness -/

section BaseCaseAndSharpness

/-- **Smooth Radial Bowl Base Case**: on `ball (0 : E) R` (`α > 0`, `R > 0`),
`u x = α / 2 * (‖x‖ ^ 2 - R ^ 2)` is smooth, convex and strictly convex on `ball 0 R`, vanishes
on `frontier (ball 0 R)`, has Monge–Ampère measure `(volume.restrict (ball 0 R)).withDensity` of
constant density `α ^ finrank ℝ E`, has Lipschitz gradient `∇ u` (hence `1/2`-Hölder on `ball 0 R`),
and has constant (hence `β`-Hölder for every `β : ℝ≥0`) Hessian `fderiv ℝ (∇ u)` on `ball 0 R`. -/
theorem radialBowl_caffarelli_regularity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    let Ω : Set E := ball 0 R
    let u : E → ℝ := fun x ↦ α / 2 * (‖x‖ ^ 2 - R ^ 2)
    ConvexOn ℝ Ω u ∧
      StrictConvexOn ℝ Ω u ∧
      ContDiff ℝ ∞ u ∧
      (∀ x ∈ frontier Ω, u x = 0) ∧
      mongeAmpereMeasure volume Ω u =
        (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal (α ^ finrank ℝ E)) ∧
      LipschitzOnWith ⟨α, hα.le⟩ (∇ u) Ω ∧
      (∃ (γ C : ℝ≥0), γ ∈ Ioo 0 1 ∧ HolderOnWith C γ (∇ u) Ω) ∧
      ∀ β : ℝ≥0, HolderOnWith 0 β (fderiv ℝ (∇ u)) Ω := by
  intro Ω u
  have heq_bowl : u = TauCeti.mongeAmpereBowl α (0 : E) R := by
    ext x
    simp [u, TauCeti.mongeAmpereBowl_apply]
  have heq_p : u = TauCeti.mongeAmpereParaboloid α 0 0 (-(α / 2 * R ^ 2)) :=
    heq_bowl.trans (TauCeti.mongeAmpereBowl_eq_mongeAmpereParaboloid α 0 R)
  have hcd : ContDiff ℝ ∞ u := by
    rw [heq_p]
    exact (TauCeti.contDiff_mongeAmpereParaboloid α (0 : E) 0 _).of_le le_top
  have hconv : ConvexOn ℝ Ω u := by
    rw [heq_p]
    exact (TauCeti.convexOn_mongeAmpereParaboloid hα.le (0 : E) 0 _).subset
      (subset_univ _) (convex_ball 0 R)
  have hstrict : StrictConvexOn ℝ Ω u := by
    refine ⟨convex_ball 0 R, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hnorm_sq : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right]
        ring
      have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      linear_combination h1 + a * b * h2 + (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
    have hdiff_pos : 0 < a * b * ‖x - y‖ ^ 2 := by
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      positivity
    have hlt_sq : ‖a • x + b • y‖ ^ 2 - R ^ 2 <
        a * (‖x‖ ^ 2 - R ^ 2) + b * (‖y‖ ^ 2 - R ^ 2) := by
      have hR_eq : R ^ 2 = a * R ^ 2 + b * R ^ 2 := by
        linear_combination -(R ^ 2 * hab)
      linarith
    have hu_lt : u (a • x + b • y) < a * u x + b * u y := by
      dsimp only [u]
      nlinarith [hα]
    simpa [smul_eq_mul] using hu_lt
  have hfr : ∀ x ∈ frontier Ω, u x = 0 := by
    intro x hx
    rw [frontier_ball (0 : E) hR.ne'] at hx
    rw [heq_bowl]
    exact TauCeti.mongeAmpereBowl_eq_zero_of_mem_sphere hx
  have hgrad_p : ∇ u = fun x ↦ α • x := by
    ext x
    rw [heq_p, TauCeti.gradient_mongeAmpereParaboloid]
    simp
  have hma : mongeAmpereMeasure volume Ω u =
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal (α ^ finrank ℝ E)) := by
    rw [heq_p, mongeAmpereMeasure_eq_withDensity_det volume isOpen_ball
      (heq_p ▸ hconv) (heq_p ▸ (hcd.differentiable (by simp)).differentiableOn)
      (by
        rw [← heq_p, hgrad_p]
        exact (differentiable_id.const_smul α).differentiableOn)]
    congr 1
    ext x
    rw [TauCeti.det_fderiv_gradient_mongeAmpereParaboloid]
  let Kα : ℝ≥0 := ⟨α, hα.le⟩
  have hKα_eq : (Kα : ℝ≥0∞) = ENNReal.ofReal α := (ENNReal.ofReal_coe_nnreal).symm
  have hlip : LipschitzOnWith Kα (∇ u) Ω := by
    intro x _ y _
    rw [hgrad_p, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hα.le, ENNReal.ofReal_mul hα.le, hKα_eq]
  have hhol : ∃ (γ C : ℝ≥0), γ ∈ Ioo 0 1 ∧ HolderOnWith C γ (∇ u) Ω := by
    let C : ℝ≥0 := ⟨α * Real.sqrt (2 * R), by positivity⟩
    have hC_eq : (C : ℝ≥0∞) = ENNReal.ofReal (α * Real.sqrt (2 * R)) :=
      (ENNReal.ofReal_coe_nnreal).symm
    refine ⟨1 / 2, C, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro x hx y hy
    have hx_lt : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hy_lt : ‖y‖ < R := mem_ball_zero_iff.mp hy
    have hxy_le : ‖x - y‖ ≤ 2 * R := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R + R := add_le_add hx_lt.le hy_lt.le
        _ = 2 * R := by ring
    have hsqrt_le : Real.sqrt ‖x - y‖ ≤ Real.sqrt (2 * R) := Real.sqrt_le_sqrt hxy_le
    have hnorm_bound : α * ‖x - y‖ ≤
        (α * Real.sqrt (2 * R)) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      calc α * ‖x - y‖
          = α * (Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖) := by
              rw [Real.mul_self_sqrt (norm_nonneg _)]
        _ ≤ α * (Real.sqrt (2 * R) * Real.sqrt ‖x - y‖) := by gcongr
        _ = (α * Real.sqrt (2 * R)) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow ‖x - y‖]; ring
    calc edist (∇ u x) (∇ u y)
        ≤ (Kα : ℝ≥0∞) * edist x y := hlip hx hy
      _ = ENNReal.ofReal (α * ‖x - y‖) := by
          rw [hKα_eq, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hα.le]
      _ ≤ ENNReal.ofReal ((α * Real.sqrt (2 * R)) * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hnorm_bound
      _ = (C : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [ENNReal.ofReal_mul (by positivity), hC_eq, edist_dist, dist_eq_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
          norm_num
  have hhess : ∀ β : ℝ≥0, HolderOnWith 0 β (fderiv ℝ (∇ u)) Ω := by
    have hfderiv_eq : fderiv ℝ (∇ u) = fun _ ↦ α • ContinuousLinearMap.id ℝ E := by
      ext1 x
      rw [heq_p, TauCeti.fderiv_gradient_mongeAmpereParaboloid]
    intro β x _ y _
    rw [hfderiv_eq]
    simp
  exact ⟨hconv, hstrict, hcd, hfr, hma, hlip, hhol, hhess⟩

/-- **Necessity of Homogeneous Dirichlet Boundary Data in Dimension `n ≥ 3`**: on
`Ω = ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4)`, `pogorelovProfile 2` is `C¹`, convex, and has
off-axis Hessian determinant pinched in `[2/3, 34/27]`, yet is not strictly convex. -/
theorem pogorelov_caffarelli_dirichlet_necessity :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 (1 / 4)
    ContDiff ℝ 1 (pogorelovProfile 2) ∧
      ConvexOn ℝ Ω (pogorelovProfile 2) ∧
      (∀ x ∈ Ω, 0 < pogorelovHorizSq x →
        (2 / 3 : ℝ) ≤ (fderiv ℝ (∇ (pogorelovProfile 2)) x).det ∧
          (fderiv ℝ (∇ (pogorelovProfile 2)) x).det ≤ 34 / 27) ∧
      ¬StrictConvexOn ℝ Ω (pogorelovProfile 2) := by
  intro Ω
  obtain ⟨hc1, _, hnotsc, _, _, hconv3, hdet3⟩ :=
    pogorelovProfile_properties (m := 2) le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
  have hsub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 3) | |x.ofLp 2| < 1 / 3} := fun x hx ↦ by
    have hnorm : ‖x‖ < 1 / 4 := mem_ball_zero_iff.mp hx
    have h2 : |x.ofLp 2| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
    exact lt_trans (h2.trans_lt hnorm) (by norm_num)
  refine ⟨hc1, hconv3.subset hsub (convex_ball 0 (1 / 4)), fun x hx hpos ↦ ?_, hnotsc⟩
  have hx2 : |x.ofLp 2| ≤ 1 / 4 := by
    have hnorm : ‖x‖ < 1 / 4 := mem_ball_zero_iff.mp hx
    have h2 : |x.ofLp 2| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
    exact h2.trans hnorm.le
  exact ⟨(hdet3 x hpos hx2).2.1, (hdet3 x hpos hx2).2.2⟩

/- Joint non-vacuity witness for `caffarelli_monge_ampere_regularity` on `EuclideanSpace ℝ (Fin 2)`
showing every hypothesis is simultaneously satisfied on `Ω = ball 0 2`, `K = closedBall 0 1`,
`u(x) = (1 / 2) * (‖x‖² - 4)`, and `lam = Lam = 1`, `f ≡ 1`. -/
example : let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := ball 0 2
    let K : Set E := closedBall 0 1
    let u : E → ℝ := fun x ↦ (1 : ℝ) / 2 * (‖x‖ ^ 2 - 2 ^ 2)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x = 0) ∧
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal 1) ≤
        mongeAmpereMeasure volume Ω u ∧
      mongeAmpereMeasure volume Ω u ≤
        (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal 1) ∧
      (1 / 2 : ℝ≥0) ∈ Ioo 0 1 ∧
      HolderOnWith (0 : ℝ≥0) (1 / 2 : ℝ≥0) (fun _ : E ↦ (1 : ℝ)) Ω ∧
      (∀ x ∈ Ω, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      mongeAmpereMeasure volume Ω u =
        (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal 1) := by
  intro E Ω K u
  obtain ⟨hconv, _, hcd, hfr, hma, _⟩ :=
    radialBowl_caffarelli_regularity (E := E) zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have hma1 : mongeAmpereMeasure volume Ω u =
      (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal 1) := by
    simpa only [one_pow] using hma
  exact ⟨isOpen_ball, isBounded_ball, convex_ball 0 2, isCompact_closedBall 0 1,
    closedBall_subset_ball (by norm_num), zero_lt_one, le_rfl, hconv,
    hcd.continuous.continuousOn, hfr, hma1.ge, hma1.le, ⟨by norm_num, by norm_num⟩,
    fun x _ y _ ↦ by simp, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hma1⟩

end BaseCaseAndSharpness

end PaperLib.Analysis.PDE
