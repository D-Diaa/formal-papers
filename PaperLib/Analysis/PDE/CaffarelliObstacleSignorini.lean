module

public import PaperLib.Analysis.PDE.AlmgrenWeissMonotonicity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.PDE.SignoriniOptimalRegularity
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Caffarelli Classical Obstacle Problem, Signorini Thin Obstacle, and Regularity Pillars

Published free-boundary regularity theorems for the normalized classical obstacle problem
`Δ u = 1_{u > 0}` (`u ≥ 0`) and the Signorini thin-obstacle problem (`a = 0` Caffarelli–Silvestre
thin obstacle on `{x_{N+1} = 0}`), together with the derivation of optimal `C^{1,1/2}` Signorini
regularity from the Athanasopoulos–Caffarelli–Salsa minimal frequency bound, explicit sharp
profiles, and non-vacuity witnesses proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.signoriniThreeHalvesProfile`: optimal `3/2`-homogeneous planar Signorini
  profile `r^{3/2} cos(3 |θ| / 2)`.
* `PaperLib.Analysis.PDE.halfSpaceClassicalObstacle`: half-space classical obstacle profile
  `max(x_i, 0)² / 2`.

## Main results

* `PaperLib.Analysis.PDE.caffarelli_obstacle_regular_free_boundary`: Caffarelli regular
  free-boundary theorem for the classical obstacle problem.
* `PaperLib.Analysis.PDE.athanasopoulos_caffarelli_salsa_signorini_regularity`:
  Athanasopoulos–Caffarelli–Salsa minimal frequency gap (`N ≥ 3/2`) and `C^{1,α}` thin
  free-boundary regularity.
* `PaperLib.Analysis.PDE.athanasopoulos_caffarelli_signorini_c1_half`: Athanasopoulos–Caffarelli
  optimal `C^{1,1/2}` regularity for the Signorini thin-obstacle problem, proved as a corollary of
  `athanasopoulos_caffarelli_salsa_signorini_regularity`.
* `PaperLib.Analysis.PDE.caffarelli_acs_free_boundary_regularity`: combined classical/Signorini
  free-boundary regularity corollary.
* `PaperLib.Analysis.PDE.signoriniThreeHalvesProfile_properties`,
  `PaperLib.Analysis.PDE.isClassicalObstacleSol_halfSpace`,
  `PaperLib.Analysis.PDE.isWeakObstacleW22_halfSpace`,
  `PaperLib.Analysis.PDE.const_one_almgrenFrequency_eq_zero`: sharp profiles and
  hypothesis-necessity witnesses proved under standard Lean axioms.

## References

* L. A. Caffarelli, *The regularity of free boundaries in higher dimensions*, Acta Math. **139**
  (1977), 155–184 (`10.1007/bf02392236`).
* D. Kinderlehrer, L. Nirenberg, *Regularity in free boundary problems*, Ann. Scuola Norm. Sup.
  Pisa Cl. Sci. (4) **4** (1977), 373–437.
* L. A. Caffarelli, *The obstacle problem revisited*, J. Fourier Anal. Appl. **4** (1998),
  383–402 (`10.1007/bf02498216`).
* I. Athanasopoulos, L. A. Caffarelli, *Optimal regularity of lower dimensional obstacle problems*,
  Zap. Nauchn. Sem. POMI **310** (2004), 10–26; J. Math. Sci. **132** (2006), 274–284
  (`10.1007/s10958-005-0496-1`).
* I. Athanasopoulos, L. A. Caffarelli, S. Salsa, *The structure of the free boundary for lower
  dimensional obstacle problems*, Amer. J. Math. **130** (2008), 485–498 (`10.1353/ajm.2008.0016`).
* A. Petrosyan, H. Shahgholian, N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, AMS GSM **136**, 2012 (`10.1090/gsm/136`).
-/

public section
noncomputable section
namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped _root_.ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Caffarelli & Athanasopoulos–Caffarelli–Salsa Free-Boundary Regularity Pillars -/
section Megatheorems

/-- **Caffarelli Regular Free-Boundary Theorem for the Classical Obstacle Problem**
(L. A. Caffarelli, *The regularity of free boundaries in higher dimensions*, *Acta Math.* **139**
(1977), 155–184, `10.1007/bf02392236`, Theorem 2; D. Kinderlehrer and L. Nirenberg, *Regularity in
free boundary problems*, *Ann. Scuola Norm. Sup. Pisa Cl. Sci.* (4) **4** (1977), 373–437,
Theorem 1; L. A. Caffarelli, *The obstacle problem revisited*, *J. Fourier Anal. Appl.* **4**
(1998), 383–402, `10.1007/bf02498216`, Theorem 7; A. Petrosyan, H. Shahgholian, and N. Uraltseva,
*Regularity of Free Boundaries in Obstacle-Type Problems*, AMS GSM **136**, 2012,
`10.1090/gsm/136`, Chapters 4 & 6). -/
megatheorem caffarelli_obstacle_regular_free_boundary {n : ℕ} (hn : 1 ≤ n)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {u : 𝔼[n] → ℝ}
    (hu : IsClassicalObstacleSol (ball 0 R) u) (hu0 : u 0 = 0)
    (hfb : (0 : 𝔼[n]) ∈ closure {x ∈ ball 0 R | 0 < u x})
    (hdens : ∀ r₀ > 0, ∃ r ∈ Ioo 0 (min r₀ R),
      δ * volume.real (ball (0 : 𝔼[n]) r) ≤ volume.real {x ∈ ball 0 r | u x = 0}) :
    ∃ (ρ : ℝ) (e : 𝔼[n]) (g : 𝔼[n] → ℝ),
      ρ ∈ Ioo 0 R ∧ ‖e‖ = 1 ∧ ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
      (∀ x, g (x - ⟪x, e⟫_ℝ • e) = g x) ∧
      {x ∈ ball 0 ρ | 0 < u x} = {x ∈ ball 0 ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ}

/-- **Athanasopoulos–Caffarelli–Salsa Frequency Gap and `C^{1,α}` Thin Free-Boundary Regularity**
(I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The structure of the free boundary for lower
dimensional obstacle problems*, *Amer. J. Math.* **130** (2008), no. 2, 485–498,
`10.1353/ajm.2008.0016`, Theorems 1 & 2). -/
megatheorem athanasopoulos_caffarelli_salsa_signorini_regularity {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hr : 0 < r) (hrR : r < R) {v : 𝔼[N + 1] → ℝ}
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v) (hv0 : v 0 = 0)
    (hv_fb : (0 : 𝔼[N]) ∈
      closure {x' ∈ ball (0 : 𝔼[N]) R | 0 < v (CaffarelliSilvestre.thinEmbed x')}) :
    (∀ ρ ∈ Ioo 0 R, (3 / 2 : ℝ) ≤ almgrenFrequency v 0 ρ) ∧
    (Tendsto (almgrenFrequency v 0) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) →
      ∃ ρ₀ ∈ Ioo 0 r, ∃ α ∈ Ioo (0 : ℝ≥0) 1, ∃ (Cg : ℝ≥0) (e' : 𝔼[N]) (g : 𝔼[N] → ℝ),
        ‖e'‖ = 1 ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
        HolderOnWith Cg α (∇ g) (closedBall 0 ρ₀) ∧
        {x' ∈ ball (0 : 𝔼[N]) ρ₀ | 0 < v (CaffarelliSilvestre.thinEmbed x')} =
          {x' ∈ ball 0 ρ₀ | g (x' - ⟪x', e'⟫_ℝ • e') < ⟪x', e'⟫_ℝ})

/-- **Athanasopoulos–Caffarelli Optimal `C^{1,1/2}` Regularity for Signorini**
(I. Athanasopoulos and L. A. Caffarelli, *Optimal regularity of lower dimensional obstacle
problems*, *Zap. Nauchn. Sem. POMI* **310** (2004), 10–26; *J. Math. Sci.* **132** (2006),
274–284, `10.1007/s10958-005-0496-1`; A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity
of Free Boundaries in Obstacle-Type Problems*, AMS GSM **136**, 2012, `10.1090/gsm/136`,
Theorem 9.13), derived from `athanasopoulos_caffarelli_salsa_signorini_regularity`. -/
@[megatheorem_corollary]
theorem athanasopoulos_caffarelli_signorini_c1_half {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hr : 0 < r) (hrR : r < R) {v : 𝔼[N + 1] → ℝ}
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v) :
    ∃ (vPos : 𝔼[N + 1] → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 vPos (ball 0 r) ∧
      (∀ x ∈ ball 0 r, 0 ≤ CaffarelliSilvestre.verticalCoord x → vPos x = v x) ∧
      HolderOnWith C (1 / 2 : ℝ≥0) (∇ vPos) (closedBall 0 (r / 2)) := by
  refine signorini_c1_half_of_frequency_lower_bound hN hr hrR hv fun x' hx' hvx' hx'_cl ↦ ?_
  have hR₁ : 0 < R - ‖x'‖ := sub_pos.mpr (by simpa using hx')
  have hw := solvesLocalizedThinObstacle_translate_thinEmbed hv hx'
  have hw0 : (fun z ↦ v (z + CaffarelliSilvestre.thinEmbed x')) 0 = 0 := by simpa using hvx'
  have hw_fb : (0 : 𝔼[N]) ∈ closure {y' ∈ ball (0 : 𝔼[N]) (R - ‖x'‖) |
      0 < v (CaffarelliSilvestre.thinEmbed y' + CaffarelliSilvestre.thinEmbed x')} := by
    rw [Metric.mem_closure_iff] at hx'_cl ⊢
    intro ε hε
    obtain ⟨y', ⟨hy'_ball, hy'_pos⟩, hdist⟩ := hx'_cl (min ε (R - ‖x'‖)) (lt_min hε hR₁)
    refine ⟨y' - x', ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    · rw [← CaffarelliSilvestre.thinEmbed_add, sub_add_cancel]
      exact hy'_pos
    · rw [dist_zero_left, ← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le hdist (min_le_left _ _)
  exact (athanasopoulos_caffarelli_salsa_signorini_regularity hN (half_pos hR₁) (half_lt_self hR₁)
    hw hw0 hw_fb).1

/-- Combined free-boundary regularity corollary bundling Caffarelli's smooth regular free-boundary
graph theorem for classical obstacle solutions, Athanasopoulos–Caffarelli optimal `C^{1,1/2}`
regularity, and the Athanasopoulos–Caffarelli–Salsa `N ≥ 3/2` frequency lower bound. -/
@[megatheorem_corollary]
theorem caffarelli_acs_free_boundary_regularity {N : ℕ} (hN : 1 ≤ N)
    {R r δ : ℝ} (hr : 0 < r) (hrR : r < R) (hδ : 0 < δ) {u v : 𝔼[N + 1] → ℝ}
    (hu : IsClassicalObstacleSol (ball 0 R) u) (hu0 : u 0 = 0)
    (hu_fb : (0 : 𝔼[N + 1]) ∈ closure {x ∈ ball 0 R | 0 < u x})
    (hu_dens : ∀ r₀ > 0, ∃ ρ ∈ Ioo 0 (min r₀ R),
      δ * volume.real (ball (0 : 𝔼[N + 1]) ρ) ≤ volume.real {x ∈ ball 0 ρ | u x = 0})
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v) (hv0 : v 0 = 0)
    (hv_fb : (0 : 𝔼[N]) ∈
      closure {x' ∈ ball (0 : 𝔼[N]) R | 0 < v (CaffarelliSilvestre.thinEmbed x')}) :
    (∃ ρ ∈ Ioo 0 R, ∃ e ∈ sphere (0 : 𝔼[N + 1]) 1, ∃ g : 𝔼[N + 1] → ℝ,
        ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
        {x ∈ ball 0 ρ | 0 < u x} = {x ∈ ball 0 ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ}) ∧
      (∃ (vPos : 𝔼[N + 1] → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 vPos (ball 0 r) ∧
        (∀ x ∈ ball 0 r, 0 ≤ CaffarelliSilvestre.verticalCoord x → vPos x = v x) ∧
        HolderOnWith C (1 / 2 : ℝ≥0) (∇ vPos) (closedBall 0 (r / 2))) ∧
      (∀ ρ ∈ Ioo 0 R, (3 / 2 : ℝ) ≤ almgrenFrequency v 0 ρ) := by
  obtain ⟨ρ, e, g, hρ, he, hg_cd, hg0, hgg0, _, hset⟩ :=
    caffarelli_obstacle_regular_free_boundary (by omega : 1 ≤ N + 1) (lt_trans hr hrR) hδ hu hu0
      hu_fb hu_dens
  exact ⟨⟨ρ, hρ, e, mem_sphere_zero_iff_norm.mpr he, g, hg_cd, hg0, hgg0, hset⟩,
    athanasopoulos_caffarelli_signorini_c1_half hN hr hrR hv,
    (athanasopoulos_caffarelli_salsa_signorini_regularity hN hr hrR hv hv0 hv_fb).1⟩

end Megatheorems

/-! ### 2. Non-Degenerate Witnesses and Sharpness Counterexamples (Standard Lean Axioms) -/
section Witnesses

private lemma gradient_apply_single {n : ℕ} (f : 𝔼[n] → ℝ) (x : 𝔼[n]) (i : Fin n) :
    (∇ f x).ofLp i = fderiv ℝ f x (PiLp.single 2 i (1 : ℝ)) := by
  have h1 : ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h1; simpa using h1

private lemma ker_proj_volume_zero {n : ℕ} (i : Fin n) :
    volume (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap : Set (𝔼[n])) = 0 :=
  Measure.addHaar_submodule volume _ fun htop ↦ by
    have hm : EuclideanSpace.single i (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap := htop ▸ Submodule.mem_top
    simp at hm

/-- Optimal `3/2`-homogeneous planar Signorini thin-obstacle profile. -/
@[expose] def signoriniThreeHalvesProfile (x : 𝔼[2]) : ℝ :=
  (1 / Real.sqrt 2) * (2 * x.ofLp 0 - ‖x‖) * Real.sqrt (‖x‖ + x.ofLp 0)

/-- Definitional unfolding of `signoriniThreeHalvesProfile`. -/
theorem signoriniThreeHalvesProfile_def (x : 𝔼[2]) :
    signoriniThreeHalvesProfile x =
      (1 / Real.sqrt 2) * (2 * x.ofLp 0 - ‖x‖) * Real.sqrt (‖x‖ + x.ofLp 0) := rfl

private lemma norm_fin2_sq (x : 𝔼[2]) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two]

private lemma splitVec_fin1_zero (x' : 𝔼[1]) (t : ℝ) :
    (CaffarelliSilvestre.splitVec x' t).ofLp 0 = x'.ofLp 0 := rfl

private lemma splitVec_fin1_one (x' : 𝔼[1]) (t : ℝ) :
    (CaffarelliSilvestre.splitVec x' t).ofLp 1 = t := rfl

private lemma norm_add_coord_zero_nonneg (x : 𝔼[2]) : 0 ≤ ‖x‖ + x.ofLp 0 := by
  have habs : |x.ofLp 0| ≤ ‖x‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by rw [norm_fin2_sq]; linarith [sq_nonneg (x.ofLp 1)])
  linarith [neg_abs_le (x.ofLp 0)]

private lemma pos_norm_add_coord_zero {x : 𝔼[2]}
    (hx : ¬(x.ofLp 1 = 0 ∧ x.ofLp 0 ≤ 0)) : 0 < ‖x‖ + x.ofLp 0 := by
  by_contra hle; push Not at hle
  have heq : ‖x‖ + x.ofLp 0 = 0 := le_antisymm hle (norm_add_coord_zero_nonneg x)
  have hx1_sq : x.ofLp 1 ^ 2 = 0 := by linear_combination -norm_fin2_sq x + (‖x‖ - x.ofLp 0) * heq
  exact hx ⟨sq_eq_zero_iff.mp hx1_sq, by linarith [norm_nonneg x]⟩

private lemma signoriniThreeHalvesProfile_sq (x : 𝔼[2]) : signoriniThreeHalvesProfile x ^ 2 =
      (1 / 2 : ℝ) * (4 * x.ofLp 0 ^ 3 - 3 * ‖x‖ ^ 2 * x.ofLp 0 + ‖x‖ ^ 3) := by
  rw [signoriniThreeHalvesProfile_def, mul_pow, mul_pow, div_pow, one_pow,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt (norm_add_coord_zero_nonneg x)]; ring

private lemma hasFDerivAt_signoriniThreeHalvesProfile {x : 𝔼[2]}
    (hx : ¬(x.ofLp 1 = 0 ∧ x.ofLp 0 ≤ 0)) :
    HasFDerivAt signoriniThreeHalvesProfile ((3 / (2 * Real.sqrt 2) * Real.sqrt (‖x‖ + x.ofLp 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        ((3 * x.ofLp 1) / (2 * Real.sqrt 2 * Real.sqrt (‖x‖ + x.ofLp 0))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hr_add_pos := pos_norm_add_coord_zero hx
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hr_add_pos
  have hd_norm : HasFDerivAt (fun y : 𝔼[2] ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hd_nsq : HasFDerivAt (fun y : 𝔼[2] ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine (((Real.hasDerivAt_sqrt (sq_pos_of_pos hr_pos).ne').comp_hasFDerivAt x
      hd_nsq).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne']
  have hd_x0 : HasFDerivAt (fun y : 𝔼[2] ↦ y.ofLp 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd_sqrt : HasFDerivAt (fun y : 𝔼[2] ↦ Real.sqrt (‖y‖ + y.ofLp 0)) _ x :=
    (Real.hasDerivAt_sqrt hr_add_pos.ne').comp_hasFDerivAt x (hd_norm.add hd_x0)
  have hd_lin : HasFDerivAt (fun y : 𝔼[2] ↦ (1 / Real.sqrt 2) * (2 * y.ofLp 0 - ‖y‖))
      ((1 / Real.sqrt 2) • ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        ‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa using ((hd_x0.const_mul 2).sub hd_norm).const_mul (1 / Real.sqrt 2)
  refine (hd_lin.mul hd_sqrt).congr_fderiv ?_; ext v
  have hinner : ⟪x, v⟫_ℝ = x.ofLp 0 * v.ofLp 0 + x.ofLp 1 * v.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hs_pos : Real.sqrt (‖x‖ + x.ofLp 0) ≠ 0 := (Real.sqrt_pos.mpr hr_add_pos).ne'
  have h2_pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [add_apply, sub_apply, smul_apply,
    show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v = v.ofLp 0 from rfl,
    show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v.ofLp 1 from rfl,
    innerSL_apply_apply, hinner, smul_eq_mul]
  field_simp [hr_pos.ne', hs_pos, h2_pos]; rw [Real.sq_sqrt hr_add_pos.le]; ring

private lemma norm_gradient_signoriniThreeHalvesProfile_sq
    {x : 𝔼[2]} (hx : ¬(x.ofLp 1 = 0 ∧ x.ofLp 0 ≤ 0)) :
    ‖∇ signoriniThreeHalvesProfile x‖ ^ 2 = (9 / 4 : ℝ) * ‖x‖ := by
  have hr_add_pos := pos_norm_add_coord_zero hx
  have hfd := (hasFDerivAt_signoriniThreeHalvesProfile hx).fderiv
  have hg0 : (∇ signoriniThreeHalvesProfile x).ofLp 0 =
      (3 / (2 * Real.sqrt 2)) * Real.sqrt (‖x‖ + x.ofLp 0) := by
    rw [gradient_apply_single, hfd]; simp
  have hg1 : (∇ signoriniThreeHalvesProfile x).ofLp 1 =
      -((3 * x.ofLp 1) / (2 * Real.sqrt 2 * Real.sqrt (‖x‖ + x.ofLp 0))) := by
    rw [gradient_apply_single, hfd]; simp
  rw [norm_fin2_sq _, hg0, hg1, neg_sq, mul_pow, div_pow, div_pow, mul_pow, mul_pow]
  simp_rw [Real.sq_sqrt hr_add_pos.le, Real.sq_sqrt zero_le_two]
  rw [show x.ofLp 1 ^ 2 = ‖x‖ ^ 2 - x.ofLp 0 ^ 2 by linarith [norm_fin2_sq x]]
  field_simp [hr_add_pos.ne']; simp_rw [Real.sq_sqrt hr_add_pos.le, Real.sq_sqrt zero_le_two]; ring

private lemma sphereTwo_measure_eq_two_mul_ball :
    ((volume : Measure (𝔼[2])).toSphere univ).toReal = 2 * (volume (ball (0 : 𝔼[2]) 1)).toReal := by
  have hm : μHE[Module.finrank ℝ (𝔼[2]) - 1] (sphere (0 : 𝔼[2]) 1) =
      (volume : Measure (𝔼[2])).toSphere univ := by
    have hr1 : ((μHE[Module.finrank ℝ (𝔼[2]) - 1] :
        Measure (𝔼[2])).restrict (sphere 0 1)) univ =
        ((volume : Measure (𝔼[2])).toSphere.map Subtype.val) univ := by
      rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := 𝔼[2])]
    rwa [Measure.restrict_apply_univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hr1
  rw [← hm, TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := 𝔼[2]), finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.toReal_mul]; norm_num

/-- Sharp properties of `signoriniThreeHalvesProfile`: vertical evenness, `3/2`-homogeneity,
polar expression `r^{3/2} cos(3 |θ| / 2)`, thin trace `max(x₁, 0)^{3/2}`, upper normal derivative
`-(3/2) √(-x₁)` on `{x₁ < 0}`, constant Almgren frequency `3/2`, and failure of `C^{1,β}` regularity
for every `β > 1/2`. -/
theorem signoriniThreeHalvesProfile_properties : let v := signoriniThreeHalvesProfile
    CaffarelliSilvestre.IsVerticallyEven v ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ x, v (t • x) = t ^ (3 / 2 : ℝ) * v x) ∧
      (∀ (r θ : ℝ), 0 ≤ r → |θ| ≤ Real.pi →
        v ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ]) =
          r ^ (3 / 2 : ℝ) * Real.cos (3 * |θ| / 2)) ∧ (∀ x' : 𝔼[1],
        v (CaffarelliSilvestre.thinEmbed x') = max (x'.ofLp 0) 0 ^ (3 / 2 : ℝ)) ∧
      (∀ x' : 𝔼[1], x'.ofLp 0 < 0 →
        HasDerivWithinAt (fun t : ℝ ↦ v (CaffarelliSilvestre.splitVec x' t))
          (-(3 / 2 : ℝ) * Real.sqrt (-x'.ofLp 0)) (Ici 0) 0) ∧
      (∀ r > 0, almgrenFrequency v 0 r = 3 / 2) ∧ (∀ β : ℝ≥0, (1 / 2 : ℝ≥0) < β →
        ¬∃ C : ℝ≥0, HolderOnWith C β (fun s : ℝ ↦ -(3 / 2 : ℝ) * Real.sqrt (max (-s) 0))
          (Icc (-1) 0)) := by
  intro v; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx0 : (CaffarelliSilvestre.reflectVertical x).ofLp 0 = x.ofLp 0 := by
      rw [CaffarelliSilvestre.reflectVertical_def, splitVec_fin1_zero]
      simp [CaffarelliSilvestre.horizontalProj_def]
    have hx1 : (CaffarelliSilvestre.reflectVertical x).ofLp 1 = -x.ofLp 1 := rfl
    have hnorm : ‖CaffarelliSilvestre.reflectVertical x‖ = ‖x‖ := by
      have hsq : ‖CaffarelliSilvestre.reflectVertical x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_fin2_sq, norm_fin2_sq, hx0, hx1]; ring
      nlinarith [norm_nonneg (CaffarelliSilvestre.reflectVertical x), norm_nonneg x]
    simp only [v, signoriniThreeHalvesProfile_def, hnorm, hx0]
  · intro t ht x; by_cases ht0 : t = 0
    · subst ht0; rw [zero_smul, Real.zero_rpow (by norm_num)]; simp [v, signoriniThreeHalvesProfile]
    · have h32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht (by norm_num)]; congr 1; norm_num
      simp only [v, signoriniThreeHalvesProfile_def, norm_smul, Real.norm_of_nonneg ht,
        show (t • x).ofLp 0 = t * x.ofLp 0 from rfl,
        show t * ‖x‖ + t * x.ofLp 0 = t * (‖x‖ + x.ofLp 0) by ring, Real.sqrt_mul ht, h32]; ring
  · intro r θ hr hθ
    set p : 𝔼[2] := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ]
    have hp_norm : ‖p‖ = r := by
      have hsq : ‖p‖ ^ 2 = r ^ 2 := by
        rw [norm_fin2_sq]; change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg p, sq_nonneg (‖p‖ - r)]
    have hcos_nn : 0 ≤ Real.cos (|θ| / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ], by linarith⟩
    have hcos_sq : 1 + Real.cos θ = 2 * Real.cos (|θ| / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (|θ| / 2)
      rw [show 2 * (|θ| / 2) = |θ| by ring, Real.cos_abs θ] at h2; linarith
    have htriple : Real.cos (3 * |θ| / 2) = Real.cos (|θ| / 2) * (2 * Real.cos θ - 1) := by
      rw [show 3 * |θ| / 2 = 3 * (|θ| / 2) by ring, Real.cos_three_mul]
      linear_combination -2 * Real.cos (|θ| / 2) * hcos_sq
    have hr32 : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr (by norm_num)]; congr 1; norm_num
    simp only [v, signoriniThreeHalvesProfile_def, show p.ofLp 0 = r * Real.cos θ from rfl, hp_norm]
    rw [show r + r * Real.cos θ =
      r * (2 * Real.cos (|θ| / 2) ^ 2) by linear_combination r * hcos_sq,
      Real.sqrt_mul hr, Real.sqrt_mul zero_le_two, Real.sqrt_sq hcos_nn, htriple, hr32]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  · intro x'
    have hx0 : (CaffarelliSilvestre.thinEmbed x').ofLp 0 = x'.ofLp 0 := rfl
    have hx1 : (CaffarelliSilvestre.thinEmbed x').ofLp 1 = 0 := rfl
    have hn : ‖CaffarelliSilvestre.thinEmbed x'‖ = |x'.ofLp 0| := by
      have hsq : ‖CaffarelliSilvestre.thinEmbed x'‖ ^ 2 = |x'.ofLp 0| ^ 2 := by
        rw [norm_fin2_sq, hx0, hx1, sq_abs]; ring
      nlinarith [norm_nonneg (CaffarelliSilvestre.thinEmbed x'), abs_nonneg (x'.ofLp 0)]
    simp only [v, signoriniThreeHalvesProfile_def, hx0, hn]
    rcases le_or_gt (x'.ofLp 0) 0 with hle | hgt
    · rw [abs_of_nonpos hle, max_eq_right hle, Real.zero_rpow (by norm_num)]; simp
    · rw [abs_of_pos hgt, max_eq_left hgt.le,
        show x'.ofLp 0 + x'.ofLp 0 = 2 * x'.ofLp 0 by ring, Real.sqrt_mul zero_le_two]
      have h32 : x'.ofLp 0 ^ (3 / 2 : ℝ) = x'.ofLp 0 * Real.sqrt (x'.ofLp 0) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hgt.le (by norm_num)]; congr 1; norm_num
      rw [h32]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; ring
  · intro x' hx'; set a := -x'.ofLp 0; have ha : 0 < a := neg_pos.mpr hx'
    set g : ℝ → ℝ := fun t ↦ t * ((2 * x'.ofLp 0 - Real.sqrt (a ^ 2 + t ^ 2)) /
        (Real.sqrt 2 * Real.sqrt (Real.sqrt (a ^ 2 + t ^ 2) + a)))
    have heq_on : EqOn (fun t : ℝ ↦ v (CaffarelliSilvestre.splitVec x' t)) g (Ici 0) :=
        fun t ht ↦ by
      have hs0 : (CaffarelliSilvestre.splitVec x' t).ofLp 0 = -a := by
        rw [splitVec_fin1_zero]; dsimp only [a]; ring
      have hnorm : ‖CaffarelliSilvestre.splitVec x' t‖ = Real.sqrt (a ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_fin2_sq, hs0, splitVec_fin1_one]; ring_nf
      set R := Real.sqrt (a ^ 2 + t ^ 2)
      have hRa : a ≤ R := Real.sqrt_sq ha.le ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      have hRa_pos : 0 < Real.sqrt (R + a) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_eq : Real.sqrt (R - a) = t / Real.sqrt (R + a) :=
        (eq_div_iff hRa_pos.ne').mpr <| by
        rw [← Real.sqrt_mul (by linarith), show (R - a) * (R + a) = R ^ 2 - a ^ 2 by ring,
          Real.sq_sqrt (by positivity), show a ^ 2 + t ^ 2 - a ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht]
      dsimp only [v, signoriniThreeHalvesProfile, g]
      rw [hs0, hnorm, show R + -a = R - a by ring, hsqrt_eq,
        show 2 * x'.ofLp 0 = 2 * (-a) by dsimp [a]; ring]
      change (1 / Real.sqrt 2) * (2 * -a - R) * (t / Real.sqrt (R + a)) =
        t * ((2 * -a - R) / (Real.sqrt 2 * Real.sqrt (R + a)))
      field_simp [hRa_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hcont_q : ContinuousAt (fun t : ℝ ↦ (2 * x'.ofLp 0 - Real.sqrt (a ^ 2 + t ^ 2)) /
          (Real.sqrt 2 * Real.sqrt (Real.sqrt (a ^ 2 + t ^ 2) + a))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [sq, zero_mul, add_zero, Real.sqrt_mul_self ha.le]
      exact mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' (Real.sqrt_pos.mpr (by linarith)).ne'
    have hg_der : HasDerivAt g (-(3 / 2 : ℝ) * Real.sqrt a) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add]
      have hslope : (fun t : ℝ ↦ t⁻¹ • (g t - g 0)) =ᶠ[𝓝[≠] 0] fun t ↦
          (2 * x'.ofLp 0 - Real.sqrt (a ^ 2 + t ^ 2)) /
            (Real.sqrt 2 * Real.sqrt (Real.sqrt (a ^ 2 + t ^ 2) + a)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [g, zero_mul, sub_zero, smul_eq_mul]; field_simp [ht]
      rw [tendsto_congr' hslope]; have hval : (2 * x'.ofLp 0 - Real.sqrt (a ^ 2 + 0 ^ 2)) /
          (Real.sqrt 2 * Real.sqrt (Real.sqrt (a ^ 2 + 0 ^ 2) + a)) =
            -(3 / 2 : ℝ) * Real.sqrt a := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le, show a + a = 2 * a by ring,
          Real.sqrt_mul zero_le_two, show 2 * x'.ofLp 0 - a = -3 * a by dsimp only [a]; ring]
        have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        have hcalc : -3 * (Real.sqrt a * Real.sqrt a) /
            (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt a)) = -(3 / 2 : ℝ) * Real.sqrt a := by
          rw [show Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt a) = 2 * Real.sqrt a by
            rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]]; field_simp [ha_ne]
        rwa [Real.mul_self_sqrt ha.le] at hcalc
      rw [← hval]; exact hcont_q.tendsto.mono_left nhdsWithin_le_nhds
    exact (hg_der.hasDerivWithinAt (s := Ici 0)).congr heq_on (heq_on (le_rfl : (0 : ℝ) ∈ Ici 0))
  · intro r hr
    have hH : sphereHeightEnergy v 0 r = r ^ 4 * (volume (ball (0 : 𝔼[2]) 1)).toReal := by
      rw [sphereHeightEnergy_def,
        setIntegral_sphere_zero_eq_toSphere (by norm_num : 1 ≤ 2) hr (fun x ↦ v x ^ 2)]
      have h_odd : ∀ z : sphere (0 : 𝔼[2]) 1, v (r • z.1) ^ 2 = (1 / 2 : ℝ) * r ^ 3 +
            (1 / 2 : ℝ) * r ^ 3 * (4 * z.1.ofLp 0 ^ 3 - 3 * z.1.ofLp 0) := fun z ↦ by
        rw [signoriniThreeHalvesProfile_sq, norm_smul, Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp z.2, mul_one, show (r • z.1).ofLp 0 = r * z.1.ofLp 0 from rfl]
        ring
      simp_rw [h_odd]; have _ : Continuous (fun z : sphere (0 : 𝔼[2]) 1 ↦ z.1.ofLp 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val
      have hc2 : Integrable (fun z : sphere (0 : 𝔼[2]) 1 ↦ (1 / 2 : ℝ) * r ^ 3 *
          (4 * z.1.ofLp 0 ^ 3 - 3 * z.1.ofLp 0)) (volume : Measure (𝔼[2])).toSphere :=
        (by fun_prop : Continuous _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add (integrable_const _) hc2,
        MeasureTheory.integral_const_mul ((1 / 2 : ℝ) * r ^ 3)]
      set Q : 𝔼[2] → ℝ := fun x ↦ 4 * x.ofLp 0 ^ 3 - 3 * ‖x‖ ^ 2 * x.ofLp 0
      have hQ_c : Continuous Q := by
        have _ : Continuous (fun x : 𝔼[2] ↦ x.ofLp 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
        dsimp only [Q]; fun_prop
      have hQ_ball : ∫ x in ball (0 : 𝔼[2]) 1, Q x = 0 := by
        let negL : 𝔼[2] ≃ₗᵢ[ℝ] 𝔼[2] := LinearIsometryEquiv.neg ℝ
        have hmp := negL.measurePreserving.restrict_preimage (s := ball (0 : 𝔼[2]) 1)
          measurableSet_ball
        rw [show negL ⁻¹' ball (0 : 𝔼[2]) 1 = ball 0 1 by ext x; simp [negL]] at hmp
        have hint := hmp.integral_comp negL.toHomeomorph.measurableEmbedding Q
        have hodd_Q : ∀ x : 𝔼[2], Q (negL x) = -Q x := fun x ↦ by
          dsimp only [Q]; rw [negL.norm_map, show (negL x).ofLp 0 = -x.ofLp 0 from rfl]; ring
        simp_rw [hodd_Q, integral_neg] at hint; linarith
      have hQ_pol := TauCeti.setIntegral_ball_sub_eq_intervalIntegral (by norm_num : 1 ≤ 2)
        le_rfl zero_le_one ((hQ_c.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
      simp only [ball_zero, setIntegral_empty, sub_zero, hQ_ball] at hQ_pol
      have hQ_sph : ∀ t : ℝ, t ^ (2 - 1) * (∫ z : sphere (0 : 𝔼[2]) 1, Q (t • z.1)
            ∂(volume : Measure (𝔼[2])).toSphere) = t ^ 4 * ∫ z : sphere (0 : 𝔼[2]) 1,
            (4 * z.1.ofLp 0 ^ 3 - 3 * z.1.ofLp 0) ∂(volume : Measure (𝔼[2])).toSphere := fun t ↦ by
        have hz : ∀ z : sphere (0 : 𝔼[2]) 1, Q (t • z.1) = t ^ 3 *
            (4 * z.1.ofLp 0 ^ 3 - 3 * z.1.ofLp 0) := fun z ↦ by
          dsimp only [Q]; rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one,
            Real.norm_eq_abs, sq_abs, show (t • z.1).ofLp 0 = t * z.1.ofLp 0 from rfl]; ring
        simp_rw [hz, MeasureTheory.integral_const_mul]; ring
      simp_rw [hQ_sph, intervalIntegral.integral_mul_const, integral_pow] at hQ_pol
      rw [show (∫ z : sphere (0 : 𝔼[2]) 1, (4 * z.1.ofLp 0 ^ 3 - 3 * z.1.ofLp 0)
          ∂(volume : Measure (𝔼[2])).toSphere) = 0 from by linarith [hQ_pol], mul_zero, add_zero,
        MeasureTheory.integral_const, smul_eq_mul, measureReal_def,
        sphereTwo_measure_eq_two_mul_ball]; ring
    have hD : ballDirichletEnergy v 0 r =
      (3 / 2 : ℝ) * r ^ 3 * (volume (ball (0 : 𝔼[2]) 1)).toReal := by
      rw [ballDirichletEnergy_def]
      have hae : (fun x : 𝔼[2] ↦ ‖∇ v x‖ ^ 2) =ᵐ[volume] fun x ↦ (9 / 4 : ℝ) * ‖x‖ := by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_mono_null
          (fun _ (hx : _ ∈ {x : 𝔼[2] | x.ofLp 1 = 0 ∧ x.ofLp 0 ≤ 0}) ↦ hx.1)
          (ker_proj_volume_zero (1 : Fin 2)))
        by_contra hnot; exact hx (norm_gradient_signoriniThreeHalvesProfile_sq hnot)
      rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun _ hx _ ↦ hx)]
      have hpol := TauCeti.setIntegral_ball_sub_eq_intervalIntegral (by norm_num : 1 ≤ 2) le_rfl
        hr.le (g := fun x : 𝔼[2] ↦ (9 / 4 : ℝ) * ‖x‖) (((continuous_const.mul
        continuous_norm).continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼[2])
        r)).mono_set ball_subset_closedBall)
      simp only [ball_zero, setIntegral_empty, sub_zero] at hpol; rw [hpol]
      simp_rw [show ∀ t : ℝ, t ^ (2 - 1) * (∫ z : sphere (0 : 𝔼[2]) 1,
            (9 / 4 : ℝ) * ‖t • z.1‖ ∂(volume : Measure (𝔼[2])).toSphere) =
          (9 / 2 : ℝ) * (volume (ball (0 : 𝔼[2]) 1)).toReal * (t * |t|) from fun t ↦ by
        simp_rw [show ∀ z : sphere (0 : 𝔼[2]) 1, (9 / 4 : ℝ) * ‖t • z.1‖ = (9 / 4 : ℝ) * |t| from
          fun z ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one, Real.norm_eq_abs],
          MeasureTheory.integral_const, smul_eq_mul, measureReal_def,
          sphereTwo_measure_eq_two_mul_ball]; ring]
      rw [intervalIntegral.integral_congr_ae (g := fun t : ℝ ↦ (9 / 2 : ℝ) *
          (volume (ball (0 : 𝔼[2]) 1)).toReal * t ^ 2) (Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hr.le] at ht; simp only [abs_of_pos ht.1]; ring),
        intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [almgrenFrequency_def, hD, hH]; field_simp [hr.ne', (ENNReal.toReal_pos
      (measure_ball_pos volume (0 : 𝔼[2]) zero_lt_one).ne' measure_ball_lt_top.ne).ne']
  · intro β hβ ⟨C, hC⟩; have hβ_real : (1 / 2 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    set δ : ℝ := (β : ℝ) - 1 / 2; set M : ℝ := (C : ℝ) + 1; set ε : ℝ := (1 / M) ^ (1 / δ)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hM : 0 < M := by dsimp [M]; positivity
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (div_pos zero_lt_one hM) _
    have hε1 : ε ≤ 1 := Real.rpow_le_one (div_nonneg zero_le_one hM.le)
      (div_le_one_of_le₀ (by dsimp [M]; linarith [C.coe_nonneg]) hM.le) (by positivity)
    have hed := hC (x := -ε) ⟨by linarith, by linarith⟩ (y := 0) (by simp)
    rw [edist_dist, edist_dist, show dist (-(3 / 2 : ℝ) * Real.sqrt (max (- -ε) 0))
        (-(3 / 2 : ℝ) * Real.sqrt (max (-0) 0)) = (3 / 2 : ℝ) * Real.sqrt ε by
      simp [max_eq_left hε0.le, abs_of_pos (Real.sqrt_pos.mpr hε0)],
      show dist (-ε) (0 : ℝ) = ε by simp [abs_of_pos hε0], ENNReal.ofReal_rpow_of_pos hε0,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hed
    have hdist : (3 / 2 : ℝ) * Real.sqrt ε ≤ (C : ℝ) * ε ^ (β : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hε0.le _))).mp hed
    have hpow : ε ^ (β : ℝ) = Real.sqrt ε * (1 / M) := by
      have h1 : ε ^ δ = 1 / M := by dsimp [ε]; rw [← Real.rpow_mul
        (div_nonneg zero_le_one hM.le), one_div_mul_cancel hδ.ne', Real.rpow_one]
      rw [← h1, Real.sqrt_eq_rpow, ← Real.rpow_add hε0]; congr 1; dsimp [δ]; ring
    rw [hpow] at hdist
    have hle1 : (C : ℝ) * (1 / M) ≤ 1 := by rw [mul_one_div, div_le_one hM]; dsimp [M]; linarith
    nlinarith [Real.sqrt_pos.mpr hε0, mul_le_mul_of_nonneg_left hle1 (Real.sqrt_pos.mpr hε0).le]

/-- Half-space classical obstacle profile `u(x) = max(x_i, 0)² / 2` along coordinate `i : Fin n`. -/
@[expose] def halfSpaceClassicalObstacle {n : ℕ} (i : Fin n) (x : 𝔼[n]) : ℝ :=
  max (x.ofLp i) 0 ^ 2 / 2

private lemma hasDerivAt_halfSpace_oneDim (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2 / 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv
      (max_eq_right hlt.le).symm
    filter_upwards [Iio_mem_nhds hlt] with s hs; simp [max_eq_right hs.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, max_self]
    refine squeeze_zero_norm (fun s ↦ ?_) (by simpa using
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    rw [Real.norm_eq_abs, smul_eq_mul]; by_cases hs : 0 ≤ s
    · by_cases hs0 : s = 0
      · simp [hs0]
      · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        rw [max_eq_left hs, zero_pow two_ne_zero, zero_div, sub_zero,
          show s⁻¹ * (s ^ 2 / 2) = s / 2 by field_simp [hs0], abs_of_pos (half_pos hsp),
          abs_of_pos hsp]; linarith
    · push Not at hs; simp [max_eq_right hs.le]
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (max_eq_left hgt.le).symm
    filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [max_eq_left hs.le]

private lemma fderiv_halfSpaceClassicalObstacle_single {n : ℕ} (i j : Fin n) (x : 𝔼[n]) :
    fderiv ℝ (halfSpaceClassicalObstacle i) x (PiLp.single 2 j (1 : ℝ)) =
      if j = i then max (x.ofLp i) 0 else 0 := by
  have hfd : HasFDerivAt (halfSpaceClassicalObstacle i)
      (max (x.ofLp i) 0 • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    change HasFDerivAt ((fun s : ℝ ↦ max s 0 ^ 2 / 2) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i)) _ x
    exact (hasDerivAt_halfSpace_oneDim (x.ofLp i)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [hfd.fderiv]; by_cases hj : j = i <;> simp [smul_apply, hj]

private lemma hasWeakLineDerivOn_max_coord {n : ℕ} (Ω : TopologicalSpace.Opens (𝔼[n]))
    (i k : Fin n) :
    TauCeti.HasWeakLineDerivOn volume Ω (fun x : 𝔼[n] ↦ max (x.ofLp i) 0)
      (fun x ↦ if k = i then {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x else 0)
      (PiLp.single 2 k (1 : ℝ)) := by
  have hloc_lip : LocallyLipschitzOn Ω (fun x : 𝔼[n] ↦ max (x.ofLp i) 0) :=
    ((LipschitzWith.id.max (LipschitzWith.const 0)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith).locallyLipschitz.locallyLipschitzOn
  refine hloc_lip.hasWeakLineDerivOn ?_
  filter_upwards [compl_mem_ae_iff.mpr (ker_proj_volume_zero i)] with x hx _
  rcases lt_or_gt_of_ne (hx : x.ofLp i ≠ 0) with hneg | hpos
  · have hev : (fun y : 𝔼[n] ↦ max (y.ofLp i) 0) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
        continuous_const).mem_nhds hneg] with y (hy : y.ofLp i < 0); exact max_eq_right hy.le
    have hnot : x ∉ {y : 𝔼[n] | 0 < y.ofLp i} := not_lt.mpr hneg.le
    have hd0 : (if k = i then {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x else 0) =
        0 := by by_cases hki : k = i <;> simp [hki, Set.indicator_of_notMem hnot]
    rw [hd0]; exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).hasLineDerivAt _
  · have hev : (fun y : 𝔼[n] ↦ max (y.ofLp i) 0) =ᶠ[𝓝 x] fun y ↦ y.ofLp i := by
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mem_nhds hpos] with y (hy : 0 < y.ofLp i)
      exact max_eq_left hy.le
    have hmem : x ∈ {y : 𝔼[n] | 0 < y.ofLp i} := hpos
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) i) (PiLp.single 2 k (1 : ℝ)) =
        (if k = i then {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x else 0) := by
      by_cases hki : k = i <;> simp [hki, Set.indicator_of_mem hmem]
    rw [← hproj]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq hev).hasLineDerivAt
      (PiLp.single 2 k (1 : ℝ))

/-- The half-space profile `halfSpaceClassicalObstacle i` is a global normalized classical obstacle
solution on `ℝⁿ`. -/
theorem isClassicalObstacleSol_halfSpace {n : ℕ} (i : Fin n) :
    IsClassicalObstacleSol (Set.univ : Set (𝔼[n])) (halfSpaceClassicalObstacle i) := by
  have h1d_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ max t 0 ^ 2 / 2) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_halfSpace_oneDim t).differentiableAt, by
      rw [show deriv (fun s : ℝ ↦ max s 0 ^ 2 / 2) = fun t ↦ max t 0 from
        funext fun t ↦ (hasDerivAt_halfSpace_oneDim t).deriv]
      exact continuous_id.max continuous_const⟩
  have hproj_cd : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpos_eq : {x ∈ (Set.univ : Set (𝔼[n])) | 0 < halfSpaceClassicalObstacle i x} =
      {x | 0 < x.ofLp i} := by
    ext x; simp only [mem_univ, true_and, halfSpaceClassicalObstacle]; constructor
    · intro (h : 0 < max (x.ofLp i) 0 ^ 2 / 2)
      change 0 < x.ofLp i; by_contra hle; simp [max_eq_right (not_lt.mp hle)] at h
    · intro (hx : 0 < x.ofLp i)
      change 0 < max (x.ofLp i) 0 ^ 2 / 2; rw [max_eq_left hx.le]; positivity
  refine ⟨isOpen_univ, (h1d_c1.comp (hproj_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffOn,
    fun x _ ↦ by dsimp [halfSpaceClassicalObstacle]; positivity, ?_, ?_, ?_⟩
  · rw [hpos_eq]
    exact ((((hproj_cd.pow 2).div_const 2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).congr
      fun x (hx : 0 < x.ofLp i) ↦ by simp [halfSpaceClassicalObstacle, max_eq_left hx.le]
  · intro x _ hx
    have hxi : 0 < x.ofLp i := by
      have hm : x ∈ {y ∈ (Set.univ : Set (𝔼[n])) | 0 < halfSpaceClassicalObstacle i y} :=
        ⟨trivial, hx⟩
      rwa [hpos_eq] at hm
    have hev : halfSpaceClassicalObstacle i =ᶠ[𝓝 x] fun y : 𝔼[n] ↦ (1 / 2 : ℝ) * y.ofLp i ^ 2 := by
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mem_nhds hxi] with y (hy : 0 < y.ofLp i)
      simp [halfSpaceClassicalObstacle, max_eq_left hy.le]; ring
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    have hcd : ContDiff ℝ 2 (fun y : 𝔼[n] ↦ (1 / 2 : ℝ) * y.ofLp i ^ 2) :=
      (contDiff_const.mul (hproj_cd.pow 2)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hl := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      ((hcd.fderiv_right le_rfl).differentiable one_ne_zero x)
    simp_rw [EuclideanSpace.basisFun_apply] at hl; rw [hl]
    have hterm : ∀ j : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (fun z : 𝔼[n] ↦
        (1 / 2 : ℝ) * z.ofLp i ^ 2) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) =
        if j = i then 1 else 0 := fun j ↦ by
      have hfd1 : (fun y ↦ fderiv ℝ (fun z : 𝔼[n] ↦
            (1 / 2 : ℝ) * z.ofLp i ^ 2) y (EuclideanSpace.single j 1)) =
          fun y : 𝔼[n] ↦ if j = i then y.ofLp i else 0 := by
        ext y; have hd : HasFDerivAt (fun z : 𝔼[n] ↦ (1 / 2 : ℝ) * z.ofLp i ^ 2) _ y :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ)
        rw [hd.fderiv]; by_cases hj : j = i <;> simp [hj, smul_apply]
      rw [hfd1]; by_cases hj : j = i
      · subst hj; simpa using ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).fderiv ▸
          by simp
      · simp [hj]
    simp_rw [hterm]; simp
  · intro φ hφ hc _
    have hgrad_u : ∀ x : 𝔼[n],
        ∇ (halfSpaceClassicalObstacle i) x = max (x.ofLp i) 0 • EuclideanSpace.single i 1 :=
      fun x ↦ by
        ext j; rw [gradient_apply_single, fderiv_halfSpaceClassicalObstacle_single]
        by_cases hj : j = i <;> simp [hj]
    let topΩ : TopologicalSpace.Opens (𝔼[n]) := ⊤
    have hwd := hasWeakLineDerivOn_max_coord topΩ i i; simp only [ite_true] at hwd
    let ψ : 𝓓(topΩ, ℝ) := ⟨φ, hφ, hc, subset_univ _⟩
    have h_ibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simp only [smul_eq_mul] at h_ibp; rw [setIntegral_univ, hpos_eq]
    have hlhs_eq : (∫ x : 𝔼[n], ⟪∇ (halfSpaceClassicalObstacle i) x, ∇ φ x⟫_ℝ) = ∫ x : 𝔼[n],
          lineDeriv ℝ (ψ : 𝔼[n] → ℝ) x (PiLp.single 2 i 1) * max (x.ofLp i) 0 := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      have hψ : (ψ : 𝔼[n] → ℝ) = φ := rfl
      rw [hgrad_u x, real_inner_smul_left, real_inner_comm, inner_gradient_left,
        (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hψ]
      change max (x.ofLp i) 0 * (fderiv ℝ φ x) (PiLp.single 2 i 1) =
        (fderiv ℝ φ x) (PiLp.single 2 i 1) * max (x.ofLp i) 0; ring
    have hrhs_eq : (∫ x : 𝔼[n], (ψ : 𝔼[n] → ℝ) x *
          ({y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x)) =
        ∫ x in {y : 𝔼[n] | 0 < y.ofLp i}, φ x := by
      have hm_pos : MeasurableSet {y : 𝔼[n] | 0 < y.ofLp i} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
      rw [← integral_indicator hm_pos]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : 0 < x.ofLp i <;> simp [ψ, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [hlhs_eq, show (∫ x : 𝔼[n], lineDeriv ℝ (ψ : 𝔼[n] → ℝ) x (PiLp.single 2 i 1) *
        max (x.ofLp i) 0) = -∫ x : 𝔼[n], (ψ : 𝔼[n] → ℝ) x *
          ({y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x) from by
      simpa [topΩ] using h_ibp, hrhs_eq]

/-- For every `R > 0`, the half-space profile `halfSpaceClassicalObstacle i` satisfies the
localized `C¹ ∩ W^{2,2}(B_R(0))` obstacle hypothesis `IsWeakObstacleW22 R` under standard Lean
axioms. -/
theorem isWeakObstacleW22_halfSpace {n : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin n) :
    IsWeakObstacleW22 R (halfSpaceClassicalObstacle i) (fun j k x ↦
      if j = i ∧ k = i then {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x else 0) := by
  have hu := isClassicalObstacleSol_halfSpace i
  refine ⟨hR, hu.contDiffOn_one.mono (subset_univ _), fun x _ ↦ hu.nonneg x trivial,
    fun j k ↦ ?_, fun j k ↦ ?_, fun j k ↦ Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have : IsFiniteMeasure ((volume : Measure (𝔼[n])).restrict (ball 0 R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    by_cases hjk : j = i ∧ k = i
    · have hm : MeasurableSet {y : 𝔼[n] | 0 < y.ofLp i} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
      simp only [hjk]
      refine MemLp.of_bound ((measurable_const.indicator hm).aestronglyMeasurable) 1
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : 0 < x.ofLp i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    · simp only [hjk, ↓reduceIte]; exact MemLp.zero
  · have hfd_eq : (fun x ↦ fderiv ℝ (halfSpaceClassicalObstacle i) x (PiLp.single 2 j (1 : ℝ))) =
        fun x ↦ if j = i then max (x.ofLp i) 0 else 0 :=
      funext (fderiv_halfSpaceClassicalObstacle_single i j)
    rw [hfd_eq]
    by_cases hj : j = i
    · subst hj
      simpa only [true_and, ite_true] using
        hasWeakLineDerivOn_max_coord ⟨ball 0 R, isOpen_ball⟩ j k
    · simp only [hj, false_and, ↓reduceIte]
      exact (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn
        (Eventually.of_forall fun x _ ↦ (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _)
  · by_cases hjk : j = i ∧ k = i
    · simp [hjk]
    · have hkj : ¬(k = i ∧ j = i) := fun h ↦ hjk ⟨h.2, h.1⟩
      simp [hjk, hkj]
  · refine Eventually.of_forall fun x ↦ ?_
    have hsum : (∑ j : Fin n, if j = i ∧ j = i then
          {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x else 0) =
        {y : 𝔼[n] | 0 < y.ofLp i}.indicator (fun _ ↦ (1 : ℝ)) x := by simp [and_self]
    have hpos_iff : 0 < halfSpaceClassicalObstacle i x ↔ 0 < x.ofLp i := by
      simp only [halfSpaceClassicalObstacle]
      by_cases hx : 0 < x.ofLp i
      · simp [hx]
      · simp [hx, max_eq_right (not_lt.mp hx)]
    dsimp only; rw [hsum]; by_cases hx : 0 < x.ofLp i
    · simp [Set.indicator_of_mem, hx, hpos_iff.mpr hx]
    · simp [Set.indicator_of_notMem, hx, show ¬(0 < halfSpaceClassicalObstacle i x) from
        fun h ↦ hx (hpos_iff.mp h)]

/-- The constant global Signorini solution `v ≡ 1` has Almgren frequency identically zero,
witnessing necessity of `v 0 = 0` in the `N ≥ 3/2` frequency-gap theorem. -/
theorem const_one_almgrenFrequency_eq_zero {N : ℕ} (r : ℝ) :
    CaffarelliSilvestre.SolvesGlobalThinObstacle (N := N) 0 (fun _ ↦ (1 : ℝ)) ∧
      almgrenFrequency (fun _ : 𝔼[N + 1] ↦ (1 : ℝ)) 0 r = 0 ∧
      almgrenFrequency (fun _ : 𝔼[N + 1] ↦ (1 : ℝ)) 0 r < 3 / 2 :=
  ⟨CaffarelliSilvestre.solvesGlobalThinObstacle_const_one (by norm_num : (-1 : ℝ) < 0),
    almgrenFrequency_const 1 0 r, by rw [almgrenFrequency_const]; norm_num⟩

/-- Non-vacuity witness for `caffarelli_obstacle_regular_free_boundary` via
`halfSpaceClassicalObstacle 0` on `B_1(0) ⊆ ℝ²`. -/
example : let u : 𝔼[2] → ℝ := halfSpaceClassicalObstacle (0 : Fin 2)
    IsClassicalObstacleSol (ball 0 1) u ∧ u 0 = 0 ∧
      (0 : 𝔼[2]) ∈ closure {x ∈ ball 0 1 | 0 < u x} ∧
      (∀ r₀ > 0, ∃ r ∈ Ioo 0 (min r₀ 1), (1 / 2 : ℝ) * volume.real (ball (0 : 𝔼[2]) r) ≤
        volume.real {x ∈ ball 0 r | u x = 0}) ∧
      ∃ (ρ : ℝ) (e : 𝔼[2]) (g : 𝔼[2] → ℝ), ρ ∈ Ioo 0 1 ∧ ‖e‖ = 1 ∧ ContDiff ℝ ∞ g ∧
        g 0 = 0 ∧ ∇ g 0 = 0 ∧ (∀ x, g (x - ⟪x, e⟫_ℝ • e) = g x) ∧
        {x ∈ ball 0 ρ | 0 < u x} = {x ∈ ball 0 ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ} := by
  intro u; have hu_univ := isClassicalObstacleSol_halfSpace (n := 2) (0 : Fin 2)
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]
  refine ⟨⟨isOpen_ball, hu_univ.contDiffOn_one.mono (subset_univ _),
      fun x _ ↦ hu_univ.nonneg x trivial, hu_univ.contDiffOn_pos.mono fun x hx ↦ ⟨trivial, hx.2⟩,
      fun x _ hx ↦ hu_univ.laplacian_pos x trivial hx, fun φ hφ hc hsupp ↦ ?_⟩,
      by simp [u, halfSpaceClassicalObstacle], ?_, ?_,
      ⟨1 / 2, EuclideanSpace.single 0 1, 0, by norm_num, he0, contDiff_const, rfl,
        by simp [gradient], fun _ ↦ rfl, ?_⟩⟩
  · have h1 : ∫ x in ball (0 : 𝔼[2]) 1, ⟪∇ u x, ∇ φ x⟫_ℝ = ∫ x in Set.univ, ⟪∇ u x, ∇ φ x⟫_ℝ := by
      rw [setIntegral_univ, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (0 : 𝔼[2]) 1
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; have hfd : fderiv ℝ φ x = 0 := by
          by_contra hne; exact hx (hsupp (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
        simp [gradient, hfd]
    have h2 : ∫ x in {x ∈ ball (0 : 𝔼[2]) 1 | 0 < u x}, φ x =
        ∫ x in {x ∈ (Set.univ : Set (𝔼[2])) | 0 < u x}, φ x := by
      have ho : IsOpen {x : 𝔼[2] | 0 < u x} :=
        isOpen_lt continuous_const (continuousOn_univ.mp hu_univ.contDiffOn_one.continuousOn)
      have hm1 : MeasurableSet {x ∈ ball (0 : 𝔼[2]) 1 | 0 < u x} :=
        measurableSet_ball.inter ho.measurableSet
      have hm2 : MeasurableSet {x ∈ (Set.univ : Set (𝔼[2])) | 0 < u x} :=
        MeasurableSet.univ.inter ho.measurableSet
      rw [← integral_indicator hm1, ← integral_indicator hm2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (0 : 𝔼[2]) 1
      · by_cases hpos : 0 < u x
        · rw [Set.indicator_of_mem (s := {x ∈ ball (0 : 𝔼[2]) 1 | 0 < u x}) ⟨hx, hpos⟩,
            Set.indicator_of_mem (s := {x ∈ (Set.univ : Set (𝔼[2])) | 0 < u x}) ⟨trivial, hpos⟩]
        · rw [Set.indicator_of_notMem (s := {x ∈ ball (0 : 𝔼[2]) 1 | 0 < u x}) (fun h ↦ hpos h.2),
            Set.indicator_of_notMem (s := {x ∈ (Set.univ : Set (𝔼[2])) | 0 < u x})
              (fun h ↦ hpos h.2)]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))
        rw [Set.indicator_of_notMem (s := {x ∈ ball (0 : 𝔼[2]) 1 | 0 < u x}) (fun h ↦ hx h.1)]
        simp [Set.indicator_apply, h0]
    rw [h1, h2]; exact hu_univ.weak_euler_lagrange φ hφ hc (subset_univ _)
  · rw [Metric.mem_closure_iff]; intro ε hε
    set t := min (ε / 2) (1 / 2); have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
    refine ⟨t • EuclideanSpace.single 0 1, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, he0, mul_one, Real.norm_of_nonneg ht.le]
      linarith [min_le_right (ε / 2) (1 / 2)]
    · rw [show u (t • EuclideanSpace.single (0 : Fin 2) 1) = t ^ 2 / 2 from by
        simp [u, halfSpaceClassicalObstacle, max_eq_left ht.le]]; positivity
    · rw [dist_zero_left, norm_smul, he0, mul_one, Real.norm_of_nonneg ht.le]
      linarith [min_le_left (ε / 2) (1 / 2)]
  · intro r₀ hr₀; set r := min r₀ 1 / 2
    refine ⟨r, ⟨by positivity, half_lt_self (lt_min hr₀ zero_lt_one)⟩, ?_⟩
    let negL : 𝔼[2] ≃ₗᵢ[ℝ] 𝔼[2] := LinearIsometryEquiv.neg ℝ
    have hm_le : MeasurableSet {x ∈ ball (0 : 𝔼[2]) r | u x = 0} := by
      have : {x ∈ ball (0 : 𝔼[2]) r | u x = 0} = {x ∈ ball (0 : 𝔼[2]) r | x.ofLp 0 ≤ 0} := by
        ext x; simp only [mem_sep_iff, u, halfSpaceClassicalObstacle, and_congr_right_iff]; intro _
        by_cases h : 0 < x.ofLp 0
        · simp [max_eq_left h.le, h.ne', h.not_ge]
        · simp [not_lt.mp h]
      rw [this]; exact measurableSet_ball.inter
        (measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable measurable_const)
    have hle : volume {x ∈ ball (0 : 𝔼[2]) r | 0 < x.ofLp 0} ≤
        volume {x ∈ ball (0 : 𝔼[2]) r | u x = 0} :=
      (measure_mono (t := negL ⁻¹' {x ∈ ball (0 : 𝔼[2]) r | u x = 0}) fun x hx ↦
        ⟨by simpa [negL] using hx.1, by simp [u, halfSpaceClassicalObstacle, negL, hx.2.le]⟩).trans
        (negL.measurePreserving.measure_preimage hm_le.nullMeasurableSet).le
    have hunion : ball (0 : 𝔼[2]) r ⊆ {x ∈ ball (0 : 𝔼[2]) r | 0 < x.ofLp 0} ∪
        {x ∈ ball (0 : 𝔼[2]) r | u x = 0} := fun x hx ↦ by
      by_cases h : 0 < x.ofLp 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by simp [u, halfSpaceClassicalObstacle, not_lt.mp h]⟩
    have hf1 : volume {x ∈ ball (0 : 𝔼[2]) r | u x = 0} ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
    have hf2 : volume {x ∈ ball (0 : 𝔼[2]) r | 0 < x.ofLp 0} ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
    have htot := (measure_mono (μ := volume) hunion).trans (measure_union_le _ _)
    rw [measureReal_def, measureReal_def]
    linarith [ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf2, hf1⟩) htot,
      ENNReal.toReal_add hf2 hf1, ENNReal.toReal_mono hf1 hle]
  · ext x; simp only [mem_sep_iff, u, halfSpaceClassicalObstacle, EuclideanSpace.inner_single_right,
      and_congr_right_iff]; intro _
    by_cases h : 0 < x.ofLp 0
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (not_lt.mp h)]

/-- Counterexample showing necessity of the positive coincidence density hypothesis in
`caffarelli_obstacle_regular_free_boundary`: `u(x) = x₁² / 2` has empty interior coincidence set
and its positivity set is not a single half-space graph. -/
example : let u : 𝔼[2] → ℝ := fun x ↦ x.ofLp 0 ^ 2 / 2
    ¬ ∃ (ρ : ℝ) (e : 𝔼[2]) (g : 𝔼[2] → ℝ), ρ ∈ Ioo 0 1 ∧ ‖e‖ = 1 ∧ g 0 = 0 ∧
      (∀ x, g (x - ⟪x, e⟫_ℝ • e) = g x) ∧
      {x ∈ ball 0 ρ | 0 < u x} = {x ∈ ball 0 ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ} := by
  rintro u ⟨ρ, e, g, ⟨hρ0, _⟩, he, hg0, _, hset⟩
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  by_cases he0 : e.ofLp 0 = 0
  · have hx : (ρ / 2) • e ∈ {x ∈ ball (0 : 𝔼[2]) ρ | g (x - ⟪x, e⟫_ℝ • e) < ⟪x, e⟫_ℝ} :=
      ⟨by rw [mem_ball_zero_iff, norm_smul, he, mul_one,
          Real.norm_of_nonneg (by positivity)]; linarith,
       by rw [real_inner_smul_left, he2, mul_one, sub_self, hg0]; positivity⟩
    have hx' : (ρ / 2) • e ∈ {x ∈ ball (0 : 𝔼[2]) ρ | 0 < u x} := hset ▸ hx; simp [u, he0] at hx'
  · have hx : (-(ρ / 2)) • e ∈ {x ∈ ball (0 : 𝔼[2]) ρ | 0 < u x} :=
      ⟨by rw [mem_ball_zero_iff, norm_smul, he, mul_one, norm_neg,
          Real.norm_of_nonneg (by positivity)]; linarith,
       div_pos (sq_pos_iff.mpr (mul_ne_zero (by linarith) he0)) zero_lt_two⟩
    have hlt := (hset ▸ hx).2; rw [real_inner_smul_left, he2, mul_one, sub_self, hg0] at hlt
    linarith

/-- Joint non-vacuity witness for `IsSignoriniRellichRegular`, `IsWeakObstacleW22`,
`IsClassicalObstacleSol`, and `almgren_weiss_monotonicity_nondegeneracy`: the harmonic saddle
`v(x) = x₀² - x₁²` satisfies `IsSignoriniRellichRegular 1 v` with positive spherical height at
`r = 1/2`, and `u = halfSpaceClassicalObstacle 0` satisfies `IsWeakObstacleW22 1 u g` and
`IsClassicalObstacleSol Set.univ u`. -/
example : let v : 𝔼[2] → ℝ := fun x ↦ x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
    let u : 𝔼[2] → ℝ := halfSpaceClassicalObstacle (0 : Fin 2)
    IsSignoriniRellichRegular 1 v ∧ 0 < sphereHeightEnergy v 0 (1 / 2) ∧
      0 ≤ deriv (almgrenFrequency v 0) (1 / 2) ∧
      MonotoneOn (weissFunctional 2 1 u 0) (Ioo 0 1) ∧
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 ≤ sSup (u '' sphere 0 (1 / 2)) := by
  intro v u
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ContDiff ℝ ∞ p0 := p0.contDiff
  have hp1 : ContDiff ℝ ∞ p1 := p1.contDiff
  have hv_cd : ContDiff ℝ ∞ v := (hp0.pow 2).sub (hp1.pow 2)
  have hv_harm : ∀ x : 𝔼[2], Δ v x = 0 := fun x ↦ by
    have hl := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hv_cd.of_le (WithTop.coe_le_coe.mpr le_top) |>.fderiv_right le_rfl).differentiable
        one_ne_zero x)
    simp_rw [EuclideanSpace.basisFun_apply] at hl; rw [hl, Fin.sum_univ_two]
    have hfd_v : ∀ j : Fin 2, (fun y : 𝔼[2] ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) =
        fun y : 𝔼[2] ↦ if j = 0 then 2 * y.ofLp 0 else -2 * y.ofLp 1 := fun j ↦ by
      ext y
      have hd0 := (p0.hasFDerivAt (x := y)).pow 2
      have hd1 := (p1.hasFDerivAt (x := y)).pow 2
      rw [show v = (fun z : 𝔼[2] ↦ p0 z ^ 2) - fun z : 𝔼[2] ↦ p1 z ^ 2 from rfl,
        (hd0.sub hd1).fderiv]
      fin_cases j <;> simp [p0, p1, mul_comm]
    have h0 : fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) = 2 := by
      rw [hfd_v 0]; simp only [↓reduceIte]
      have hd : HasFDerivAt (fun y : 𝔼[2] ↦ 2 * y.ofLp 0) ((2 : ℝ) • p0) x :=
        p0.hasFDerivAt.const_mul 2
      rw [hd.fderiv]; simp [smul_apply, p0]
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) = -2 := by
      rw [hfd_v 1]; simp only [Fin.reduceEq, ↓reduceIte]
      have hd : HasFDerivAt (fun y : 𝔼[2] ↦ -2 * y.ofLp 1) ((-2 : ℝ) • p1) x :=
        p1.hasFDerivAt.const_mul (-2)
      rw [hd.fderiv]; simp [smul_apply, p1]
    rw [h0, h1]; ring
  have hv_reg : IsSignoriniRellichRegular 1 v :=
    IsSignoriniRellichRegular.of_harmonic (by norm_num : 1 ≤ 2) zero_lt_one
      (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun x _ ↦ hv_harm x
  have hv_sph_pos : 0 < sphereHeightEnergy v 0 (1 / 2) := by
    let x₀ : 𝔼[2] := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hsub : ball x₀ (1 / 8) ⊆ ball (0 : 𝔼[2]) 1 := fun x hx ↦ by
      rw [mem_ball_zero_iff]; have hx0 := mem_ball_iff_norm.mp hx
      have hnx₀ : ‖x₀‖ = 1 / 2 := by simp [x₀, PiLp.norm_single]
      linarith [norm_le_norm_sub_add x x₀]
    have hv_ge : ∀ x ∈ ball x₀ (1 / 8), (1 / 64 : ℝ) ≤ v x ^ 2 := fun x hx ↦ by
      have hx_norm := mem_ball_iff_norm.mp hx
      have h0 : |x.ofLp 0 - 1 / 2| < 1 / 8 := by
        calc |x.ofLp 0 - 1 / 2| = |(x - x₀).ofLp 0| := by simp [x₀]
          _ ≤ ‖x - x₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 0
          _ < 1 / 8 := hx_norm
      have h1 : |x.ofLp 1| < 1 / 8 := by
        calc |x.ofLp 1| = |(x - x₀).ofLp 1| := by simp [x₀]
          _ ≤ ‖x - x₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 1
          _ < 1 / 8 := hx_norm
      have hx0_lb : 3 / 8 < x.ofLp 0 := by linarith [abs_lt.mp h0]
      have hx1_lt : x.ofLp 1 ^ 2 < 1 / 64 := by
        have := sq_le_sq' (by linarith [abs_lt.mp h1]) (abs_lt.mp h1).2.le
        nlinarith [abs_lt.mp h1]
      have hx0_sq : 9 / 64 < x.ofLp 0 ^ 2 := by nlinarith
      nlinarith [show 1 / 8 ≤ v x from by dsimp only [v]; linarith]
    have hint_ball_pos : 0 < ∫ x in ball (0 : 𝔼[2]) 1, v x ^ 2 := by
      have hvol : 0 < volume.real (ball x₀ (1 / 8)) :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ (by norm_num)).ne' measure_ball_lt_top.ne
      have hint_sub : (1 / 64 : ℝ) * volume.real (ball x₀ (1 / 8)) ≤
          ∫ x in ball x₀ (1 / 8), v x ^ 2 := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (1 / 64 : ℝ)]
        exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          ((hv_cd.continuous.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall x₀ (1 / 8)) |>.mono_set ball_subset_closedBall)
          measurableSet_ball hv_ge
      have hle_ball : ∫ x in ball x₀ (1 / 8), v x ^ 2 ≤ ∫ x in ball (0 : 𝔼[2]) 1, v x ^ 2 :=
        setIntegral_mono_set
          ((hv_cd.continuous.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : 𝔼[2]) 1) |>.mono_set ball_subset_closedBall)
          (Eventually.of_forall fun x ↦ sq_nonneg (v x)) (Eventually.of_forall hsub)
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 64) hvol]
    have hpol := TauCeti.setIntegral_ball_sub_eq_intervalIntegral (by norm_num : 1 ≤ 2) le_rfl
      zero_le_one (g := fun x : 𝔼[2] ↦ v x ^ 2)
      ((hv_cd.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : 𝔼[2]) 1) |>.mono_set ball_subset_closedBall)
    simp only [ball_zero, setIntegral_empty, sub_zero] at hpol
    have hhom : ∀ t : ℝ, t ^ (2 - 1) * (∫ z : sphere (0 : 𝔼[2]) 1, v (t • z.1) ^ 2
          ∂(volume : Measure (𝔼[2])).toSphere) =
        t ^ 5 * ∫ z : sphere (0 : 𝔼[2]) 1, v z.1 ^ 2 ∂(volume : Measure (𝔼[2])).toSphere :=
      fun t ↦ by
        simp_rw [show ∀ z : sphere (0 : 𝔼[2]) 1, v (t • z.1) ^ 2 = t ^ 4 * v z.1 ^ 2 from
          fun z ↦ (by dsimp only [v]
                      change ((t * z.1.ofLp 0) ^ 2 - (t * z.1.ofLp 1) ^ 2) ^ 2 = _; ring),
          MeasureTheory.integral_const_mul]; ring
    simp_rw [hhom, intervalIntegral.integral_mul_const, integral_pow] at hpol
    have hs1_pos : 0 < ∫ z : sphere (0 : 𝔼[2]) 1, v z.1 ^ 2
        ∂(volume : Measure (𝔼[2])).toSphere := by linarith
    rw [sphereHeightEnergy_def, setIntegral_sphere_zero_eq_toSphere (by norm_num : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun x ↦ v x ^ 2)]
    simp_rw [show ∀ z : sphere (0 : 𝔼[2]) 1, v ((1 / 2 : ℝ) • z.1) ^ 2 =
        (1 / 2 : ℝ) ^ 4 * v z.1 ^ 2 from fun z ↦ (by
      dsimp only [v]
      change (((1 / 2 : ℝ) * z.1.ofLp 0) ^ 2 - ((1 / 2 : ℝ) * z.1.ofLp 1) ^ 2) ^ 2 = _; ring),
      MeasureTheory.integral_const_mul]
    positivity
  have hjoint := almgren_weiss_monotonicity_nondegeneracy (by norm_num : 1 ≤ 2) hv_reg
    (isWeakObstacleW22_halfSpace zero_lt_one (0 : Fin 2))
    (isClassicalObstacleSol_halfSpace (n := 2) (0 : Fin 2))
  have hx₀ : (0 : 𝔼[2]) ∈ closure {x ∈ (Set.univ : Set (𝔼[2])) | 0 < u x} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨(ε / 2) • EuclideanSpace.single 0 1, ⟨trivial, ?_⟩, ?_⟩
    · rw [show u ((ε / 2) • EuclideanSpace.single (0 : Fin 2) 1) = (ε / 2) ^ 2 / 2 from by
        simp [u, halfSpaceClassicalObstacle, max_eq_left (half_pos hε).le]]; positivity
    · rw [dist_zero_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]; linarith
  refine ⟨hv_reg, hv_sph_pos, hjoint.1 (1 / 2) (by norm_num) hv_sph_pos, hjoint.2.1, ?_⟩
  convert hjoint.2.2.2 0 hx₀ (1 / 2) (by norm_num) (subset_univ _) using 1; norm_num

end Witnesses

end PaperLib.Analysis.PDE
