/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.MongeAmpere.Viscosity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Normed.Operator.Determinant
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Viscosity-to-Aleksandrov Bridge for Monge–Ampère Supersolutions

Shows that every convex viscosity supersolution of the real Monge–Ampère equation `det D²u ≤ g`
with nonnegative upper semicontinuous right-hand side `g` on an open set `U` in a
finite-dimensional real inner product space `E` satisfies the Aleksandrov measure upper bound
`MA_u ≤ g dμ` on `U`.

The proof proceeds by Moreau–Yosida quadratic inf-convolution `infConv u K_ref ε_k` on compact
balls `K_ref = closedBall x₀ (3 * r) ⊆ U`: each approximant is convex and `ε_k⁻¹`-semi-concave,
hence `C^{1,1}`, so the area formula
`TauCeti.mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn` expresses its
Monge–Ampère measure as the integral of its a.e. Hessian determinant. At every second-order
differentiability point `x`, shifting a strictly convex quadratic test function from below to the
attaining minimizer `y` transfers the viscosity supersolution inequality to
`det(D² F_k(x)) ≤ sup_{B(x, rad k)} g`. Weak lower semicontinuity of Monge–Ampère measures under
locally uniform convergence (`TauCeti.mongeAmpereMeasure_le_liminf`) and dominated convergence for
monotone decreasing upper semicontinuous envelopes yield the bound on open subsets, which extends
to all Borel sets via outer regularity and a countable disjoint ball exhaustion of `U`.

## Main declarations

* `TauCeti.mongeAmpereMeasure_le_withDensity_of_isMongeAmpereViscositySupersolution`:
  measure-order upper bound `MA_u ≤ (μ.restrict U).withDensity (ofReal ∘ g)`.
* `TauCeti.mongeAmpereMeasure_apply_le_setLIntegral_of_isMongeAmpereViscositySupersolution`:
  set-lintegral upper bound `MA_u(V) ≤ ∫⁻ x in V, ENNReal.ofReal (g x) ∂μ` for measurable
  `V ⊆ U`.
* `TauCeti.mongeAmpereMeasure_isOpen_le_setLIntegral_of_isMongeAmpereViscositySupersolution`:
  open-subset convenience form.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

section ViscositySupersolutionMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Borel measurability of a real function upper semicontinuous on an open set `U` when extended
by `0` (via `ENNReal.ofReal` on `μ.restrict U`). -/
private theorem aemeasurable_ofReal_of_upperSemicontinuousOn [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {U : Set E} {g : E → ℝ} (hU : IsOpen U) (hg : UpperSemicontinuousOn g U) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) (μ.restrict U) := by
  classical
  let g' : E → ℝ := fun x ↦ if x ∈ U then g x else 0
  have hg'_meas : Measurable g' := by
    refine measurable_of_Iio fun a ↦ ?_
    have heq : g' ⁻¹' Iio a =
        (U ∩ g' ⁻¹' Iio a) ∪ (Uᶜ ∩ (if (0 : ℝ) < a then univ else ∅)) := by
      ext x; by_cases hx : x ∈ U <;> simp [g', hx]
    rw [heq]
    refine MeasurableSet.union ?_ ?_
    · have hopen : IsOpen (U ∩ g ⁻¹' Iio a) := by
        rw [Metric.isOpen_iff]
        rintro x ⟨hxU, hxa⟩
        have hnhds : ∀ᶠ y in 𝓝 x, g y < a := by
          have := hg x hxU a hxa
          rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hxU)] at this
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
        obtain ⟨δU, hδU, hballU⟩ := Metric.isOpen_iff.1 hU x hxU
        exact ⟨min δ δU, lt_min hδ hδU, fun y hy ↦
          ⟨hballU (mem_ball.2 ((mem_ball.1 hy).trans_le (min_le_right _ _))),
           hball ((mem_ball.1 hy).trans_le (min_le_left _ _))⟩⟩
      have hcongr : U ∩ g' ⁻¹' Iio a = U ∩ g ⁻¹' Iio a := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iio]
        exact and_congr_right fun hx ↦ by simp [g', hx]
      rw [hcongr]; exact hopen.measurableSet
    · split_ifs <;> simp [hU.measurableSet.compl]
  exact (ENNReal.measurable_ofReal.comp hg'_meas).aemeasurable.congr
    ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun x hx ↦ by simp [g', hx]))

/-- **Moreau–Yosida quadratic inf-convolution on a compact reference domain.**
Given `u` continuous and convex on a convex compact set `K_ref` and `ε > 0`,
`infConv u K_ref ε x := sInf {u y + ‖x - y‖ ^ 2 / (2 * ε) | y ∈ K_ref}`. -/
private def infConv (u : E → ℝ) (K_ref : Set E) (ε : ℝ) (x : E) : ℝ :=
  sInf {u y + ‖x - y‖ ^ 2 / (2 * ε) | y ∈ K_ref}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_eq_infConv {u : E → ℝ} {K_ref : Set E} {ε : ℝ}
    (hK : IsCompact K_ref) (hne : K_ref.Nonempty) (hu : ContinuousOn u K_ref) (x : E) :
    ∃ y ∈ K_ref, infConv u K_ref ε x = u y + ‖x - y‖ ^ 2 / (2 * ε) ∧
      ∀ z ∈ K_ref, u y + ‖x - y‖ ^ 2 / (2 * ε) ≤ u z + ‖x - z‖ ^ 2 / (2 * ε) := by
  have hcont : ContinuousOn (fun z ↦ u z + ‖x - z‖ ^ 2 / (2 * ε)) K_ref :=
    hu.add ((((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * ε)).continuousOn)
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨y, hy, le_antisymm ?_ ?_, fun z hz ↦ isMinOn_iff.1 hmin z hz⟩
  · exact csInf_le ⟨u y + ‖x - y‖ ^ 2 / (2 * ε), by
      rintro _ ⟨z, hz, rfl⟩; exact isMinOn_iff.1 hmin z hz⟩ ⟨y, hy, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩; exact isMinOn_iff.1 hmin z hz

omit [FiniteDimensional ℝ E] in
private theorem infConv_convexOn {u : E → ℝ} {K_ref : Set E} {ε : ℝ}
    (hK : IsCompact K_ref) (hne : K_ref.Nonempty) (hKc : Convex ℝ K_ref)
    (hu_cont : ContinuousOn u K_ref) (hu_conv : ConvexOn ℝ K_ref u) (hε : 0 < ε) :
    ConvexOn ℝ univ (infConv u K_ref ε) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨y₁, hy₁, heq₁, -⟩ := exists_eq_infConv hK hne hu_cont x₁
  obtain ⟨y₂, hy₂, heq₂, -⟩ := exists_eq_infConv hK hne hu_cont x₂
  obtain ⟨_, -, heq_m, hmin_m⟩ := exists_eq_infConv hK hne hu_cont (a • x₁ + b • x₂)
  have hy_mem : a • y₁ + b • y₂ ∈ K_ref := hKc hy₁ hy₂ ha hb hab
  have hle_m := hmin_m (a • y₁ + b • y₂) hy_mem
  have hu_le := hu_conv.2 hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul] at hu_le
  have hnorm_conv : ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖ ^ 2 ≤
      a * ‖x₁ - y₁‖ ^ 2 + b * ‖x₂ - y₂‖ ^ 2 := by
    have hsub : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by module
    rw [hsub]
    have htri : ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hsq := sq_le_sq'
      ((neg_nonpos.2 (by positivity : 0 ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖)).trans
        (norm_nonneg _)) htri
    have hdiff_sq : 0 ≤ a * b * (‖x₁ - y₁‖ - ‖x₂ - y₂‖) ^ 2 := by positivity
    have hid : (a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖) ^ 2 + a * b * (‖x₁ - y₁‖ - ‖x₂ - y₂‖) ^ 2 =
        (a + b) * (a * ‖x₁ - y₁‖ ^ 2 + b * ‖x₂ - y₂‖ ^ 2) := by ring
    rw [hab, one_mul] at hid
    exact hsq.trans (le_of_add_le_of_nonneg_left hid.le hdiff_sq)
  have hdiv_le : ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖ ^ 2 / (2 * ε) ≤
      a * (‖x₁ - y₁‖ ^ 2 / (2 * ε)) + b * (‖x₂ - y₂‖ ^ 2 / (2 * ε)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hnorm_conv (by positivity)
  rw [heq_m, heq₁, heq₂]
  calc u _ + ‖a • x₁ + b • x₂ - _‖ ^ 2 / (2 * ε)
      ≤ u (a • y₁ + b • y₂) + ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖ ^ 2 / (2 * ε) := hle_m
    _ ≤ (a * u y₁ + b * u y₂) + (a * (‖x₁ - y₁‖ ^ 2 / (2 * ε)) + b * (‖x₂ - y₂‖ ^ 2 / (2 * ε))) :=
        add_le_add hu_le hdiv_le
    _ = a * (u y₁ + ‖x₁ - y₁‖ ^ 2 / (2 * ε)) + b * (u y₂ + ‖x₂ - y₂‖ ^ 2 / (2 * ε)) := by ring

omit [FiniteDimensional ℝ E] in
private theorem infConv_isSemiConcaveOn {u : E → ℝ} {K_ref : Set E} {ε : ℝ}
    (hK : IsCompact K_ref) (hne : K_ref.Nonempty) (hu_cont : ContinuousOn u K_ref) (hε : 0 < ε) :
    IsSemiConcaveOn ε⁻¹ univ (infConv u K_ref ε) := fun x _ ↦ by
  obtain ⟨y, hy, heq_x, -⟩ := exists_eq_infConv hK hne hu_cont x
  refine ⟨ε⁻¹ • (x - y), fun z _ ↦ ?_⟩
  obtain ⟨_, -, heq_z, hmin_z⟩ := exists_eq_infConv hK hne hu_cont z
  have hle_z : infConv u K_ref ε z ≤ u y + ‖z - y‖ ^ 2 / (2 * ε) := heq_z.trans_le (hmin_z y hy)
  have hnorm : ‖z - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, z - x⟫ + ‖z - x‖ ^ 2 := by
    have h := norm_add_sq_real (x - y) (z - x)
    rw [show (x - y) + (z - x) = z - y by abel] at h
    exact h
  have hid : u y + ‖z - y‖ ^ 2 / (2 * ε) =
      (u y + ‖x - y‖ ^ 2 / (2 * ε)) + ⟪ε⁻¹ • (x - y), z - x⟫ + (ε⁻¹ / 2) * ‖z - x‖ ^ 2 := by
    rw [hnorm, real_inner_smul_left]; have := hε.ne'; field_simp; ring
  rw [heq_x]; exact hle_z.trans_eq hid

private lemma infConv_minimizer_dist_le {u : E → ℝ} {x₀ x y : E} {r M : ℝ} {k : ℕ}
    (hu_cont : ContinuousOn u (closedBall x₀ (3 * r)))
    (hM : ∀ z ∈ closedBall x₀ (3 * r), ‖u z‖ ≤ M) (hr : 0 < r)
    (hxW : x ∈ ball x₀ (2 * r)) (hy : y ∈ closedBall x₀ (3 * r))
    (heq : infConv u (closedBall x₀ (3 * r))
        (r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))) x =
      u y + ‖x - y‖ ^ 2 / (2 * (r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))))) :
    ‖x - y‖ ≤ r / Real.sqrt (2 * ((k : ℝ) + 1)) ∧ y ∈ ball x₀ (3 * r) := by
  set K_ref := closedBall x₀ (3 * r)
  set ε := r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hK_comp : IsCompact K_ref := isCompact_closedBall x₀ (3 * r)
  have hK_ne : K_ref.Nonempty := ⟨x₀, mem_closedBall_self (by positivity)⟩
  have hxK : x ∈ K_ref := ball_subset_closedBall (ball_subset_ball (by linarith) hxW)
  obtain ⟨_, -, heq', hmin'⟩ := exists_eq_infConv hK_comp hK_ne hu_cont x
  have hle_self : infConv u K_ref ε x ≤ u x := by simpa using heq'.trans_le (hmin' x hxK)
  have hosc : |u x - u y| ≤ 2 * M := by
    have hxM := Real.norm_eq_abs _ ▸ hM x hxK
    have hyM := Real.norm_eq_abs _ ▸ hM y hy
    exact (abs_sub _ _).trans (by linarith)
  have hdiff : u x - u y ≤ 2 * (max M 0 + 1) :=
    (le_abs_self _).trans (hosc.trans (by linarith [le_max_left M 0]))
  have h1 : ‖x - y‖ ^ 2 / (2 * ε) ≤ 2 * (max M 0 + 1) := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ 4 * (max M 0 + 1) * ε := by
    have := (div_le_iff₀ (mul_pos two_pos hε_pos)).1 h1
    linarith
  have hrhs : 4 * (max M 0 + 1) * ε = r ^ 2 / (2 * ((k : ℝ) + 1)) := by
    dsimp only [ε]; field_simp; ring
  rw [hrhs] at hsq
  have hnorm_le : ‖x - y‖ ≤ r / Real.sqrt (2 * ((k : ℝ) + 1)) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le] at this
  have hsqrt_gt1 : 1 < Real.sqrt (2 * ((k : ℝ) + 1)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * ((k : ℝ) + 1)) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlt_r : ‖x - y‖ < r := hnorm_le.trans_lt (div_lt_self hr hsqrt_gt1)
  refine ⟨hnorm_le, ?_⟩
  rw [mem_ball, dist_eq_norm, show y - x₀ = (x - x₀) - (x - y) by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_iff_norm.1 hxW])

private lemma infConv_tendstoLocallyUniformlyOn {u : E → ℝ} {x₀ : E} {r M : ℝ}
    (hu_cont : ContinuousOn u (closedBall x₀ (3 * r)))
    (hM : ∀ z ∈ closedBall x₀ (3 * r), ‖u z‖ ≤ M) (hr : 0 < r) :
    TendstoLocallyUniformlyOn
      (fun k : ℕ ↦ infConv u (closedBall x₀ (3 * r))
        (r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))))
      u atTop (ball x₀ (2 * r)) := by
  set K_ref := closedBall x₀ (3 * r)
  have hK_comp : IsCompact K_ref := isCompact_closedBall x₀ (3 * r)
  have hK_ne : K_ref.Nonempty := ⟨x₀, mem_closedBall_self (by positivity)⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKW _
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ_u, hδ_u, hu_uc⟩ := Metric.uniformContinuousOn_iff.1
    (hK_comp.uniformContinuousOn_of_continuous hu_cont) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((r / δ_u) ^ 2)
  filter_upwards [eventually_ge_atTop N] with k hk x hxK_sub
  have hxW : x ∈ ball x₀ (2 * r) := hKW hxK_sub
  have hxK_ref : x ∈ K_ref := ball_subset_closedBall (ball_subset_ball (by linarith) hxW)
  let εk : ℝ := r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))
  obtain ⟨y, hyK, heq, hmin⟩ := exists_eq_infConv hK_comp hK_ne hu_cont (ε := εk) x
  have hle_ux : infConv u K_ref εk x ≤ u x := by simpa using heq.trans_le (hmin x hxK_ref)
  obtain ⟨hdist_le, -⟩ := infConv_minimizer_dist_le hu_cont hM hr hxW hyK heq
  have hdist_lt_δ : dist x y < δ_u := by
    rw [dist_eq_norm]
    refine hdist_le.trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
    have h1 : r / δ_u < Real.sqrt (2 * ((k : ℝ) + 1)) := by
      have hrδ_pos : 0 < r / δ_u := div_pos hr hδ_u
      rw [← Real.sqrt_sq hrδ_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith [show (N : ℝ) ≤ k from Nat.cast_le.2 hk])
    exact (div_lt_iff₀ hδ_u).1 h1 |>.trans_eq (mul_comm _ _)
  have huy_close : |u x - u y| < η := by
    simpa [Real.dist_eq] using hu_uc x hxK_ref y hyK hdist_lt_δ
  have hge_ux : u x - η < infConv u K_ref εk x := by
    have : 0 ≤ ‖x - y‖ ^ 2 / (2 * εk) := by positivity
    linarith [(abs_lt.1 huy_close).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Supremum of `g` on `closedBall x ρ`, cut off to `0` outside `closedBall x₀ r`. -/
private def ballSup (g : E → ℝ) (x₀ : E) (r ρ : ℝ) (x : E) : ℝ :=
  Set.indicator (closedBall x₀ r) (fun x ↦ sSup (g '' closedBall x ρ)) x

private lemma upperSemicontinuousOn_ballSup {U O : Set E} {g : E → ℝ} {x₀ : E} {r ρ : ℝ}
    (hU : IsOpen U) (hg_usc : UpperSemicontinuousOn g U) (hball_cl : closedBall x₀ (3 * r) ⊆ U)
    (hOB : O ⊆ ball x₀ r) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ r) :
    UpperSemicontinuousOn (ballSup g x₀ r ρ) O := by
  intro x hxO a ha
  have hxB : x ∈ ball x₀ r := hOB hxO
  have hxCl : x ∈ closedBall x₀ r := ball_subset_closedBall hxB
  have hball_U : closedBall x ρ ⊆ U := fun z hz ↦ hball_cl <| by
    rw [mem_closedBall]
    linarith [dist_triangle z x x₀, mem_closedBall.1 hz, mem_closedBall.1 hxCl]
  rw [ballSup, Set.indicator_of_mem hxCl] at ha
  obtain ⟨zm, hzm, hzm_max⟩ := (hg_usc.mono hball_U).exists_isMaxOn
    ⟨x, mem_closedBall_self hρ_pos.le⟩ (isCompact_closedBall x ρ)
  have hbdd : BddAbove (g '' closedBall x ρ) :=
    ⟨g zm, by rintro _ ⟨z, hz, rfl⟩; exact isMaxOn_iff.1 hzm_max z hz⟩
  have hsup_eq : sSup (g '' closedBall x ρ) = g zm := by
    refine le_antisymm (csSup_le ⟨g x, x, mem_closedBall_self hρ_pos.le, rfl⟩ ?_)
      (le_csSup hbdd ⟨zm, hzm, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩; exact isMaxOn_iff.1 hzm_max z hz
  rw [hsup_eq] at ha
  let a' := (g zm + a) / 2
  have ha'1 : g zm < a' := by dsimp only [a']; linarith
  have ha'2 : a' < a := by dsimp only [a']; linarith
  have hopen_cover : ∀ z ∈ closedBall x ρ, ∃ δz > 0,
      ∀ w_pt ∈ ball z δz, w_pt ∈ U ∧ g w_pt < a' := fun z hz ↦ by
    have hzU : z ∈ U := hball_U hz
    have hgz_lt : g z < a' := (isMaxOn_iff.1 hzm_max z hz).trans_lt ha'1
    have hnhds : ∀ᶠ y in 𝓝 z, g y < a' := by
      have := hg_usc z hzU a' hgz_lt
      rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hzU)] at this
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.eventually_nhds_iff.1 hnhds
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.1 hU z hzU
    exact ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w_pt hw ↦
      ⟨hb2 (mem_ball.2 ((mem_ball.1 hw).trans_le (min_le_right _ _))),
       hb1 ((mem_ball.1 hw).trans_le (min_le_left _ _))⟩⟩
  choose! δz hδz_pos hδz_spec using hopen_cover
  have hsub_open : closedBall x ρ ⊆ ⋃ z ∈ closedBall x ρ, ball z (δz z) :=
    fun z hz ↦ mem_iUnion₂.2 ⟨z, hz, mem_ball_self (hδz_pos z hz)⟩
  obtain ⟨η, hη_pos, hthick⟩ := (isCompact_closedBall x ρ).exists_cthickening_subset_open
    (isOpen_biUnion fun z _ ↦ isOpen_ball) hsub_open
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hη_pos)] with x' hx'B hx'dist
  have hx'Cl : x' ∈ closedBall x₀ r := ball_subset_closedBall hx'B
  rw [ballSup, Set.indicator_of_mem hx'Cl]
  refine lt_of_le_of_lt (csSup_le ⟨g x', x', mem_closedBall_self hρ_pos.le, rfl⟩ ?_) ha'2
  rintro _ ⟨w_pt, hw_pt, rfl⟩
  have hw_thick : w_pt ∈ cthickening η (closedBall x ρ) := by
    refine mem_cthickening_of_dist_le w_pt (w_pt - x' + x) η (closedBall x ρ) ?_ ?_
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_iff_norm.1 hw_pt
    · rw [dist_eq_norm, show w_pt - (w_pt - x' + x) = x' - x by abel, ← dist_eq_norm]
      exact (mem_ball.1 hx'dist).le
  obtain ⟨z, hz, hw_ball⟩ := mem_iUnion₂.1 (hthick hw_thick)
  exact (hδz_spec z hz w_pt hw_ball).2.le

private lemma liminf_setLIntegral_ballSup_le [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {U O : Set E} {g : E → ℝ} {x₀ : E} {r : ℝ}
    (hU : IsOpen U) (hg_usc : UpperSemicontinuousOn g U) (hr : 0 < r)
    (hball_cl : closedBall x₀ (3 * r) ⊆ U) (hO : IsOpen O) (hOB : O ⊆ ball x₀ r) :
    liminf (fun k : ℕ ↦
        ∫⁻ x in O, ENNReal.ofReal (ballSup g x₀ r (r / Real.sqrt (2 * ((k : ℝ) + 1))) x) ∂μ)
      atTop ≤ ∫⁻ x in O, ENNReal.ofReal (g x) ∂μ := by
  let rad : ℕ → ℝ := fun k ↦ r / Real.sqrt (2 * ((k : ℝ) + 1))
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ div_pos hr (by positivity)
  have hrad_anti : Antitone rad := fun k m hkm ↦
    div_le_div_of_nonneg_left hr.le (by positivity)
      (Real.sqrt_le_sqrt (by linarith [show (k : ℝ) ≤ m from Nat.cast_le.2 hkm]))
  have hrad_le_r : ∀ k, rad k ≤ r := fun k ↦ by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * ((k : ℝ) + 1)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * ((k : ℝ) + 1)) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact div_le_self hr.le hge1
  have hball_rad_K : ∀ k, ∀ x ∈ closedBall x₀ r, closedBall x (rad k) ⊆ closedBall x₀ (3 * r) :=
    fun k x hx z hz ↦ by
      rw [mem_closedBall]
      linarith [dist_triangle z x x₀, mem_closedBall.1 hz, mem_closedBall.1 hx, hrad_le_r k]
  obtain ⟨z_gmax, -, hg_max_K⟩ := (hg_usc.mono hball_cl).exists_isMaxOn
    ⟨x₀, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x₀ (3 * r))
  set G_top := max (g z_gmax) 0
  have hg_le_top : ∀ z ∈ closedBall x₀ (3 * r), g z ≤ G_top := fun z hz ↦
    (isMaxOn_iff.1 hg_max_K z hz).trans (le_max_left _ _)
  have hG_bdd : ∀ k, ∀ x ∈ closedBall x₀ r, BddAbove (g '' closedBall x (rad k)) := fun k x hx ↦
    ⟨G_top, by rintro _ ⟨z, hz, rfl⟩; exact hg_le_top z (hball_rad_K k x hx hz)⟩
  have hG_le_top : ∀ k x, ballSup g x₀ r (rad k) x ≤ G_top := fun k x ↦ by
    by_cases hx : x ∈ closedBall x₀ r
    · rw [ballSup, Set.indicator_of_mem hx]
      refine csSup_le ⟨g x, x, mem_closedBall_self (hrad_pos k).le, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; exact hg_le_top z (hball_rad_K k x hx hz)
    · rw [ballSup, Set.indicator_of_notMem hx]; exact le_max_right _ _
  have hG_anti : ∀ x, Antitone (fun k ↦ ENNReal.ofReal (ballSup g x₀ r (rad k) x)) :=
    fun x k m hkm ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ closedBall x₀ r
      · rw [ballSup, Set.indicator_of_mem hx, ballSup, Set.indicator_of_mem hx]
        exact csSup_le_csSup (hG_bdd k x hx) ⟨g x, x, mem_closedBall_self (hrad_pos m).le, rfl⟩
          (image_mono (closedBall_subset_closedBall (hrad_anti hkm)))
      · rw [ballSup, Set.indicator_of_notMem hx, ballSup, Set.indicator_of_notMem hx]
  have hG_iInf_le : ∀ x ∈ O,
      (⨅ k, ENNReal.ofReal (ballSup g x₀ r (rad k) x)) ≤ ENNReal.ofReal (g x) := fun x hxO ↦ by
    have hxB : x ∈ ball x₀ r := hOB hxO
    have hxCl : x ∈ closedBall x₀ r := ball_subset_closedBall hxB
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have hxU : x ∈ U := hball_cl (ball_subset_closedBall (ball_subset_ball (by linarith) hxB))
    have hnhds_g : ∀ᶠ z in 𝓝 x, g z < g x + (η : ℝ) := by
      have := hg_usc x hxU (g x + (η : ℝ)) (lt_add_of_pos_right (g x) (NNReal.coe_pos.2 hη))
      rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hxU)] at this
    obtain ⟨δ_g, hδ_g, hg_loc⟩ := Metric.eventually_nhds_iff.1 hnhds_g
    obtain ⟨N, hN⟩ := exists_nat_gt ((r / δ_g) ^ 2)
    have hrad_lt : rad N < δ_g := by
      refine (div_lt_iff₀ (by positivity)).2 ?_
      have hrδ_pos : 0 < r / δ_g := div_pos hr hδ_g
      have h1 : r / δ_g < Real.sqrt (2 * ((N : ℝ) + 1)) := by
        rw [← Real.sqrt_sq hrδ_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      exact (div_lt_iff₀ hδ_g).1 h1 |>.trans_eq (mul_comm _ _)
    have hle_N : ballSup g x₀ r (rad N) x ≤ g x + (η : ℝ) := by
      rw [ballSup, Set.indicator_of_mem hxCl]
      refine csSup_le ⟨g x, x, mem_closedBall_self (hrad_pos N).le, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hg_loc ((mem_closedBall.1 hz).trans_lt hrad_lt)).le
    calc (⨅ k, ENNReal.ofReal (ballSup g x₀ r (rad k) x))
        ≤ ENNReal.ofReal (ballSup g x₀ r (rad N) x) := iInf_le _ N
      _ ≤ ENNReal.ofReal (g x + (η : ℝ)) := ENNReal.ofReal_le_ofReal hle_N
      _ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (g x) + η := by rw [ENNReal.ofReal_coe_nnreal]
  have hG_aemeas : ∀ k,
      AEMeasurable (fun x ↦ ENNReal.ofReal (ballSup g x₀ r (rad k) x)) (μ.restrict O) := fun k ↦
    aemeasurable_ofReal_of_upperSemicontinuousOn hO
      (upperSemicontinuousOn_ballSup hU hg_usc hball_cl hOB (hrad_pos k) (hrad_le_r k))
  have hbound_fin : ∫⁻ _ in O, ENNReal.ofReal G_top ∂μ ≠ ∞ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono hOB).trans_lt measure_ball_lt_top).ne
  have hdct := tendsto_lintegral_of_dominated_convergence'
    (μ := μ.restrict O) (F := fun k x ↦ ENNReal.ofReal (ballSup g x₀ r (rad k) x))
    (f := fun x ↦ ⨅ k, ENNReal.ofReal (ballSup g x₀ r (rad k) x))
    (fun _ ↦ ENNReal.ofReal G_top) hG_aemeas
    (fun k ↦ Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (hG_le_top k x))
    hbound_fin
    (Eventually.of_forall fun x ↦ tendsto_atTop_ciInf (hG_anti x) (OrderBot.bddBelow _))
  rw [hdct.liminf_eq]
  exact lintegral_mono_ae ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall hG_iInf_le))

private lemma quadForm_contDiff_convexOn_hessian (B : E →L[ℝ] E) (hBsym : B.IsSymmetric)
    (hBpos : ∀ v, 0 ≤ ⟪B v, v⟫) (c : ℝ) (p y : E) :
    let φ : E → ℝ := fun z ↦ c + ⟪p, z - y⟫ + ⟪B (z - y), z - y⟫ / 2
    ContDiff ℝ 2 φ ∧ ConvexOn ℝ univ φ ∧ fderiv ℝ (∇ φ) y = B := by
  intro φ
  have hφ_smooth : ContDiff ℝ 2 φ := by
    have hsub : ContDiff ℝ (2 : WithTop ℕ∞) (fun z : E ↦ z - y) := by fun_prop
    exact (contDiff_const.add (contDiff_const.inner ℝ hsub)).add
      (((B.contDiff.comp hsub).inner ℝ hsub).div_const 2)
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    set v₁ := z₁ - y; set v₂ := z₂ - y
    have hsub : a • z₁ + b • z₂ - y = a • v₁ + b • v₂ := by
      calc a • z₁ + b • z₂ - y = a • z₁ + b • z₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • v₁ + b • v₂ := by simp only [v₁, v₂]; module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hquad : ⟪B (a • v₁ + b • v₂), a • v₁ + b • v₂⟫ +
        a * b * ⟪B (v₁ - v₂), v₁ - v₂⟫ =
        (a + b) * (a * ⟪B v₁, v₁⟫ + b * ⟪B v₂, v₂⟫) := by
      have hs : ⟪B v₁, v₂⟫ = ⟪B v₂, v₁⟫ := by
        simpa [ContinuousLinearMap.coe_coe] using (hBsym v₁ v₂).trans (real_inner_comm _ _)
      simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
      ring
    rw [hab, one_mul] at hquad
    have hnn : 0 ≤ a * b * ⟪B (v₁ - v₂), v₁ - v₂⟫ :=
      mul_nonneg (mul_nonneg ha hb) (hBpos _)
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  have hφ_grad : ∀ z : E, HasGradientAt φ (p + B (z - y)) z := fun z ↦ by
    rw [hasGradientAt_iff_isLittleO]
    refine IsLittleO.of_bound fun δ_o hδ_o ↦ ?_
    set M_B := ‖B‖ + 1
    have hMB_pos : 0 < M_B := by positivity
    filter_upwards [Metric.ball_mem_nhds z (show 0 < 2 * δ_o / M_B by positivity)] with z' hz'
    set h := z' - z
    have hzv : z' - y = (z - y) + h := by simp [h]
    have hId : φ z' - φ z - ⟪p + B (z - y), h⟫ = ⟪B h, h⟫ / 2 := by
      have hs : ⟪B (z - y), h⟫ = ⟪B h, z - y⟫ := by
        simpa [ContinuousLinearMap.coe_coe] using (hBsym (z - y) h).trans (real_inner_comm _ _)
      simp only [φ, hzv, map_add, inner_add_left, inner_add_right, hs]; ring
    rw [hId, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hBpos h) zero_le_two)]
    have hh_le : ‖h‖ ≤ 2 * δ_o / M_B := by
      simpa [h, dist_eq_norm] using (mem_ball.1 hz').le
    have hBh : ⟪B h, h⟫ ≤ M_B * ‖h‖ ^ 2 := by
      calc ⟪B h, h⟫ ≤ ‖B h‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (B.le_opNorm h) (norm_nonneg _)
        _ ≤ M_B * ‖h‖ ^ 2 := by dsimp only [M_B]; nlinarith [sq_nonneg ‖h‖]
    calc ⟪B h, h⟫ / 2 ≤ (M_B / 2 * ‖h‖) * ‖h‖ := by nlinarith
      _ ≤ δ_o * ‖h‖ := by
        gcongr
        calc M_B / 2 * ‖h‖ ≤ M_B / 2 * (2 * δ_o / M_B) := by gcongr
          _ = δ_o := by field_simp
  have hφ_hess : fderiv ℝ (∇ φ) y = B := by
    have hgeq : ∇ φ = fun z ↦ p + B (z - y) := funext fun z ↦ (hφ_grad z).gradient
    rw [hgeq]
    have hdB : HasFDerivAt (fun z ↦ p + B (z - y)) B y := by
      simpa using (B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add p
    exact hdB.fderiv
  exact ⟨hφ_smooth, hφ_conv, hφ_hess⟩

private lemma infConv_det_le_of_isMongeAmpereViscositySupersolution
    {U : Set E} {u g : E → ℝ} {x₀ x y : E} {r ε : ℝ}
    (hu_cont : ContinuousOn u (closedBall x₀ (3 * r)))
    (hg_nn : ∀ z ∈ U, 0 ≤ g z) (hvisc : IsMongeAmpereViscositySupersolution U u g)
    (hr : 0 < r) (hball_cl : closedBall x₀ (3 * r) ⊆ U) (hy_ball3 : y ∈ ball x₀ (3 * r))
    (heq_xy : infConv u (closedBall x₀ (3 * r)) ε x = u y + ‖x - y‖ ^ 2 / (2 * ε))
    (hpos : (fderiv ℝ (∇ (infConv u (closedBall x₀ (3 * r)) ε)) x).IsPositive)
    (hT : (fun z ↦ infConv u (closedBall x₀ (3 * r)) ε z -
        infConv u (closedBall x₀ (3 * r)) ε x -
        ⟪∇ (infConv u (closedBall x₀ (3 * r)) ε) x, z - x⟫ -
        ⟪(fderiv ℝ (∇ (infConv u (closedBall x₀ (3 * r)) ε)) x) (z - x), z - x⟫ / 2)
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2) :
    (fderiv ℝ (∇ (infConv u (closedBall x₀ (3 * r)) ε)) x).det ≤ g y := by
  set K_ref := closedBall x₀ (3 * r)
  set F := infConv u K_ref ε
  set A := fderiv ℝ (∇ F) x
  have hK_comp : IsCompact K_ref := isCompact_closedBall x₀ (3 * r)
  have hK_ne : K_ref.Nonempty := ⟨x₀, mem_closedBall_self (by positivity)⟩
  have hyU : y ∈ U := hball_cl (ball_subset_closedBall hy_ball3)
  by_cases hker : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥
  · have hApos_lin : (A : E →ₗ[ℝ] E).IsPositive :=
      (ContinuousLinearMap.isPositive_toLinearMap_iff A).2 hpos
    obtain ⟨κ, hκ, hcoerc⟩ := hApos_lin.exists_pos_mul_norm_sq_le_re_inner hker
    simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] at hcoerc
    set I := ContinuousLinearMap.id ℝ E
    have hdet_pert : ∀ η ∈ Ioo (0 : ℝ) (κ / 2), (A + (-η) • I).det ≤ g y := fun η hη ↦ by
      set B := A + (-η) • I
      have hBsym : B.IsSymmetric :=
        hpos.isSymmetric.add fun u_v w_v ↦ by
          simp [I, real_inner_smul_left, real_inner_smul_right]
      have hBpos_inner : ∀ v, 0 ≤ ⟪B v, v⟫ := fun v ↦ by
        simp only [B, I, _root_.add_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        nlinarith [hcoerc v, hη.2, sq_nonneg ‖v‖]
      let φ : E → ℝ := fun z ↦ u y + ⟪∇ F x, z - y⟫ + ⟪B (z - y), z - y⟫ / 2
      obtain ⟨hφ_smooth, hφ_conv, hφ_hess⟩ :=
        quadForm_contDiff_convexOn_hessian B hBsym hBpos_inner (u y) (∇ F x) y
      have hmin_loc : IsLocalMin (fun z ↦ u z - φ z) y := by
        have hshift_tendsto : Tendsto (fun z : E ↦ x + (z - y)) (𝓝 y) (𝓝 x) := by
          have hc : Continuous (fun z : E ↦ x + (z - y)) :=
            continuous_const.add (continuous_id.sub continuous_const)
          simpa [sub_self, add_zero] using hc.tendsto y
        filter_upwards [isOpen_ball.mem_nhds hy_ball3,
          hshift_tendsto.eventually (hT.bound (half_pos hη.1))] with z hz_ball3 hz_o
        have hz_K : z ∈ K_ref := ball_subset_closedBall hz_ball3
        set h := z - y
        have hxh_sub : (x + h) - x = h := add_sub_cancel_left x h
        rw [hxh_sub, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖)] at hz_o
        have hlo_F : ⟪∇ F x, h⟫ + ⟪A h, h⟫ / 2 - (η / 2) * ‖h‖ ^ 2 ≤ F (x + h) - F x := by
          linarith [(abs_le.1 hz_o).1]
        have hup_F : F (x + h) ≤ u z + ‖x - y‖ ^ 2 / (2 * ε) := by
          obtain ⟨_, -, heq_xh, hmin_xh⟩ := exists_eq_infConv hK_comp hK_ne hu_cont (x + h)
          have hdiff_eq : (x + h) - z = x - y := by dsimp only [h]; abel
          simpa only [hdiff_eq] using heq_xh.trans_le (hmin_xh z hz_K)
        have hF_diff : F (x + h) - F x ≤ u z - u y := by linarith [heq_xy]
        have hφz_eq : φ z - u y = ⟪∇ F x, h⟫ + ⟪A h, h⟫ / 2 - (η / 2) * ‖h‖ ^ 2 := by
          simp only [φ, h, B, I, _root_.add_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
        change u y - φ y ≤ u z - φ z
        have hφy : φ y = u y := by simp [φ]
        linarith
      have hdet_visc := hvisc.det_le hyU hφ_smooth.contDiffAt ⟨univ, univ_mem, hφ_conv⟩ hmin_loc
      rwa [hφ_hess] at hdet_visc
    have hlim_det : Tendsto (fun η : ℝ ↦ (A + (-η) • I).det) (𝓝[>] 0) (𝓝 A.det) := by
      have hc : Continuous (fun η : ℝ ↦ (A + (-η) • I).det) :=
        ContinuousLinearMap.continuous_det.comp
          (continuous_const.add (continuous_id.neg.smul continuous_const))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim_det
      (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hκ)) hdet_pert)
  · have h0 : A.det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker
    rw [h0]; exact hg_nn y hyU

/-- **Local viscosity-to-Aleksandrov bound on open subsets of compactly contained balls.** -/
private theorem mongeAmpereMeasure_open_subset_ball_le
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} [DecidablePred (· ∈ U)] {u g : E → ℝ} {x₀ : E} {r : ℝ} {O : Set E}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hg_nn : ∀ x ∈ U, 0 ≤ g x)
    (hg_usc : UpperSemicontinuousOn g U) (hvisc : IsMongeAmpereViscositySupersolution U u g)
    (hr : 0 < r) (hball_cl : closedBall x₀ (3 * r) ⊆ U) (hO : IsOpen O) (hOB : O ⊆ ball x₀ r) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) O ≤
      ∫⁻ x in O, ENNReal.ofReal (g x) ∂μ := by
  classical
  set K_ref := closedBall x₀ (3 * r)
  set W := ball x₀ (2 * r)
  have hW_sub_U : W ⊆ U := (ball_subset_ball (by linarith)).trans
    (ball_subset_closedBall.trans hball_cl)
  have hB_sub_W : ball x₀ r ⊆ W := ball_subset_ball (by linarith)
  have hO_sub_W : O ⊆ W := hOB.trans hB_sub_W
  have hK_comp : IsCompact K_ref := isCompact_closedBall x₀ (3 * r)
  have hK_ne : K_ref.Nonempty := ⟨x₀, mem_closedBall_self (by positivity)⟩
  have hK_conv : Convex ℝ K_ref := convex_closedBall x₀ (3 * r)
  have hu_cont_K : ContinuousOn u K_ref := (hu.continuousOn hU).mono hball_cl
  have hu_conv_K : ConvexOn ℝ K_ref u := hu.subset hball_cl hK_conv
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hu_cont_K
  let ε : ℕ → ℝ := fun k ↦ r ^ 2 / (8 * (max M 0 + 1) * ((k : ℝ) + 1))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  let F : ℕ → E → ℝ := fun k ↦ infConv u K_ref (ε k)
  let rad : ℕ → ℝ := fun k ↦ r / Real.sqrt (2 * ((k : ℝ) + 1))
  have hF_unif : TendstoLocallyUniformlyOn F u atTop W :=
    infConv_tendstoLocallyUniformlyOn hu_cont_K hM hr
  obtain ⟨z_gmax, -, hg_max_K⟩ := (hg_usc.mono hball_cl).exists_isMaxOn hK_ne hK_comp
  have hdet_le_ae : ∀ k, ∀ᵐ x ∂(μ.restrict O),
      ENNReal.ofReal (fderiv ℝ (∇ (F k)) x).det ≤ ENNReal.ofReal (ballSup g x₀ r (rad k) x) :=
    fun k ↦ by
      have hFk_conv := infConv_convexOn hK_comp hK_ne hK_conv hu_cont_K hu_conv_K (hε_pos k)
      have hFk_semi := infConv_isSemiConcaveOn hK_comp hK_ne hu_cont_K (hε_pos k)
      have hae := ae_differentiableAt_gradient_and_isLittleO_of_convexOn_of_isSemiConcaveOn
        μ isOpen_univ isOpen_univ subset_rfl hFk_conv hFk_semi
      rw [ae_restrict_iff' hO.measurableSet]
      filter_upwards [hae] with x hx hxO
      have hxB : x ∈ ball x₀ r := hOB hxO
      have hxCl : x ∈ closedBall x₀ r := ball_subset_closedBall hxB
      obtain ⟨-, -, hpos, hT⟩ := hx (mem_univ x)
      obtain ⟨y, hyK, heq_xy, -⟩ := exists_eq_infConv hK_comp hK_ne hu_cont_K (ε := ε k) x
      obtain ⟨hxy_rad, hy_ball3⟩ :=
        infConv_minimizer_dist_le hu_cont_K hM hr (hB_sub_W hxB) hyK heq_xy
      have hdet_le_gy := infConv_det_le_of_isMongeAmpereViscositySupersolution
        hu_cont_K hg_nn hvisc hr hball_cl hy_ball3 heq_xy hpos hT
      have hrad_le_r : rad k ≤ r := by
        refine div_le_self hr.le ?_
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * ((k : ℝ) + 1)) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hgy_le : g y ≤ ballSup g x₀ r (rad k) x := by
        rw [ballSup, Set.indicator_of_mem hxCl]
        refine le_csSup ⟨g z_gmax, ?_⟩
          ⟨y, by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hxy_rad, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        refine isMaxOn_iff.1 hg_max_K z ?_
        rw [mem_closedBall]
        linarith [dist_triangle z x x₀, mem_closedBall.1 hz, mem_closedBall.1 hxCl, hrad_le_r]
      exact ENNReal.ofReal_le_ofReal (hdet_le_gy.trans hgy_le)
  have hMA_loc : mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) O =
      mongeAmpereMeasure μ (fun x ↦ if x ∈ W then (u x : EReal) else ⊤) O := by
    rw [mongeAmpereMeasure_ite_eq_restrict μ isOpen_ball (convex_ball x₀ (2 * r)) hW_sub_U hu,
      Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hO_sub_W]
  have hFk_conv_W : ∀ᶠ k in atTop, ConvexOn ℝ W (F k) := Eventually.of_forall fun k ↦
    (infConv_convexOn hK_comp hK_ne hK_conv hu_cont_K hu_conv_K (hε_pos k)).subset
      (subset_univ W) (convex_ball x₀ (2 * r))
  have hliminf := mongeAmpereMeasure_le_liminf μ (ν := μ) AbsolutelyContinuous.rfl isOpen_ball
    hFk_conv_W hF_unif hO hO_sub_W
  have hFk_MA : ∀ k, mongeAmpereMeasure μ (fun x ↦ if x ∈ W then (F k x : EReal) else ⊤) O ≤
      ∫⁻ x in O, ENNReal.ofReal (ballSup g x₀ r (rad k) x) ∂μ := fun k ↦ by
    have hFk_c := (infConv_convexOn hK_comp hK_ne hK_conv hu_cont_K hu_conv_K (hε_pos k)).subset
      (subset_univ W) (convex_ball x₀ (2 * r))
    have hFk_s := (infConv_isSemiConcaveOn hK_comp hK_ne hu_cont_K (hε_pos k)).subset
      (subset_univ W)
    rw [mongeAmpereMeasure_ite_apply_eq_setLIntegral_det_of_isSemiConcaveOn μ isOpen_ball
      isOpen_ball subset_rfl hFk_c hFk_s hO.measurableSet hO_sub_W]
    exact lintegral_mono_ae (hdet_le_ae k)
  calc mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) O
      = mongeAmpereMeasure μ (fun x ↦ if x ∈ W then (u x : EReal) else ⊤) O := hMA_loc
    _ ≤ liminf (fun k ↦ mongeAmpereMeasure μ (fun x ↦ if x ∈ W then (F k x : EReal) else ⊤) O)
        atTop := hliminf
    _ ≤ liminf (fun k ↦ ∫⁻ x in O, ENNReal.ofReal (ballSup g x₀ r (rad k) x) ∂μ) atTop :=
        liminf_le_liminf (Eventually.of_forall hFk_MA)
    _ ≤ ∫⁻ x in O, ENNReal.ofReal (g x) ∂μ :=
        liminf_setLIntegral_ballSup_le μ hU hg_usc hr hball_cl hO hOB

/-- **Convex viscosity supersolutions of the real Monge–Ampère equation satisfy the Aleksandrov
measure upper bound.**

Let `u : E → ℝ` be convex (hence continuous) on an open set `U ⊆ E`, and let `g : E → ℝ` be
nonnegative and upper semicontinuous on `U`. If `u` is a viscosity supersolution of
`det(D² u) ≤ g` on `U` (`IsMongeAmpereViscositySupersolution U u g`), then the Aleksandrov
Monge–Ampère measure of `u` (extended by `⊤` outside `U`) with respect to any additive Haar
measure `μ` is bounded above by the density measure `(μ.restrict U).withDensity (ofReal ∘ g)`. -/
theorem mongeAmpereMeasure_le_withDensity_of_isMongeAmpereViscositySupersolution
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} [DecidablePred (· ∈ U)] {u g : E → ℝ}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hg_nn : ∀ x ∈ U, 0 ≤ g x)
    (hg_usc : UpperSemicontinuousOn g U) (hvisc : IsMongeAmpereViscositySupersolution U u g) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) ≤
      (μ.restrict U).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  rw [Measure.le_iff]
  intro s hs
  let f : E → EReal := fun x ↦ if x ∈ U then (u x : EReal) else ⊤
  let ν := (μ.restrict U).withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hf_compl : mongeAmpereMeasure μ f Uᶜ = 0 := by
    have : (interior {x | f x ≠ ⊤})ᶜ = Uᶜ := by simp [f, hU.interior_eq]
    rw [← this, mongeAmpereMeasure_compl_interior]
  have hf_inter : mongeAmpereMeasure μ f s = mongeAmpereMeasure μ f (s ∩ U) := by
    have hdiff : mongeAmpereMeasure μ f (s \ U) = 0 :=
      measure_mono_null (sdiff_subset_compl s U) hf_compl
    rw [← measure_inter_add_sdiff s hU.measurableSet, hdiff, add_zero]
  have hν_inter : ν s = ν (s ∩ U) := by
    simp only [ν, withDensity_apply _ hs, withDensity_apply _ (hs.inter hU.measurableSet),
      Measure.restrict_restrict hs, Measure.restrict_restrict (hs.inter hU.measurableSet),
      inter_assoc, inter_self]
  rw [hf_inter, hν_inter]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · by_cases hne : (s ∩ U).Nonempty
    · obtain ⟨x₀, hx₀s, hx₀U⟩ := hne
      have hsU_univ : s ∩ U = univ := eq_univ_of_forall fun z ↦
        Subsingleton.elim z x₀ ▸ ⟨hx₀s, hx₀U⟩
      let φ : E → ℝ := fun _ ↦ u x₀
      have hφ_conv : ConvexOn ℝ univ φ := convexOn_const (u x₀) convex_univ
      have hmin : IsLocalMin (fun z ↦ u z - φ z) x₀ :=
        Eventually.of_forall fun z ↦ by dsimp only [φ]; rw [Subsingleton.elim z x₀]
      have h1_le : 1 ≤ g x₀ := by
        have hd := hvisc.det_le hx₀U contDiffAt_const ⟨univ, univ_mem, hφ_conv⟩ hmin
        rwa [ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton] at hd
      have hMA_le : mongeAmpereMeasure μ f (s ∩ U) ≤ μ univ := by
        rw [mongeAmpereMeasure_ite_apply μ hU hu AbsolutelyContinuous.rfl
          (hs.inter hU.measurableSet)]
        exact measure_mono (subset_univ _)
      have hν_ge : μ univ ≤ ν (s ∩ U) := by
        have hU_univ : U = univ := eq_univ_of_forall fun z ↦ Subsingleton.elim z x₀ ▸ hx₀U
        rw [withDensity_apply _ (hs.inter hU.measurableSet), hsU_univ, hU_univ,
          Measure.restrict_univ, Measure.restrict_univ]
        have hconst : (fun x : E ↦ ENNReal.ofReal (g x)) = fun _ ↦ ENNReal.ofReal (g x₀) :=
          funext fun z ↦ by rw [Subsingleton.elim z x₀]
        rw [hconst, lintegral_const]
        have h1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (g x₀) := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1_le
        calc μ univ = 1 * μ univ := (one_mul _).symm
          _ ≤ ENNReal.ofReal (g x₀) * μ univ := by gcongr
      exact hMA_le.trans hν_ge
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty, measure_empty]
  · have hball_meas : ∀ x₀ : E, ∀ r > 0, closedBall x₀ (3 * r) ⊆ U →
        ∀ t : Set E, MeasurableSet t → t ⊆ ball x₀ r →
          mongeAmpereMeasure μ f t ≤ ν t := fun x₀ r hr hcl t ht htB ↦ by
      have hBU : ball x₀ r ⊆ U := (ball_subset_ball (by linarith)).trans
        (ball_subset_closedBall.trans hcl)
      obtain ⟨zm, -, hzm_max⟩ := (hg_usc.mono hcl).exists_isMaxOn
        ⟨x₀, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x₀ (3 * r))
      set G_top := max (g zm) 0
      let νB := (μ.restrict (ball x₀ r)).withDensity (fun x ↦ ENNReal.ofReal (g x))
      have : IsFiniteMeasure (μ.restrict (ball x₀ r)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have : IsFiniteMeasure νB := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hle : ∫⁻ x in ball x₀ r, ENNReal.ofReal (g x) ∂μ ≤
            ∫⁻ _ in ball x₀ r, ENNReal.ofReal G_top ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2
            (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal ?_))
          exact (isMaxOn_iff.1 hzm_max x (ball_subset_closedBall
            (ball_subset_ball (by linarith) hx))).trans (le_max_left _ _)
        refine hle.trans_lt ?_
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩
      have : νB.OuterRegular := (withDensity_absolutelyContinuous _ _).outerRegular
      have hνB_eq : ν t = νB t := by
        simp only [ν, νB, withDensity_apply _ ht, Measure.restrict_restrict ht,
          inter_eq_left.2 (htB.trans hBU), inter_eq_left.2 htB]
      rw [hνB_eq, Set.measure_eq_iInf_isOpen t νB]
      refine le_iInf₂ fun V htV ↦ le_iInf fun hV ↦ ?_
      have hVB_open : IsOpen (V ∩ ball x₀ r) := hV.inter isOpen_ball
      have htVB : t ⊆ V ∩ ball x₀ r := subset_inter htV htB
      calc mongeAmpereMeasure μ f t ≤ mongeAmpereMeasure μ f (V ∩ ball x₀ r) := measure_mono htVB
        _ ≤ ∫⁻ x in V ∩ ball x₀ r, ENNReal.ofReal (g x) ∂μ :=
            mongeAmpereMeasure_open_subset_ball_le μ hU hu hg_nn hg_usc hvisc hr hcl hVB_open
              inter_subset_right
        _ = νB (V ∩ ball x₀ r) := by
            rw [withDensity_apply _ hVB_open.measurableSet,
              Measure.restrict_restrict hVB_open.measurableSet,
              inter_assoc, inter_self]
        _ ≤ νB V := measure_mono inter_subset_left
    by_cases hU_ne : U.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hU_ne, inter_empty, measure_empty, measure_empty]
    have hrad_ex : ∀ x : U, ∃ r > 0, closedBall (x : E) (3 * r) ⊆ U := fun ⟨x, hxU⟩ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hxU
      exact ⟨δ / 4, by positivity,
        (closedBall_subset_ball (by linarith)).trans hball⟩
    choose r_x hr_x hcl_x using hrad_ex
    let B : U → Set E := fun x ↦ ball (x : E) (r_x x)
    have hU_eq : U = ⋃ x : U, B x := le_antisymm
      (fun x hx ↦ mem_iUnion.2 (⟨⟨x, hx⟩, mem_ball_self (hr_x ⟨x, hx⟩)⟩ : ∃ y : U, x ∈ B y))
      (iUnion_subset fun x ↦ (ball_subset_ball (by linarith [hr_x x])).trans
        (ball_subset_closedBall.trans (hcl_x x)))
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B fun _ ↦ isOpen_ball
    rw [← hU_eq] at hTU
    by_cases hT_ne : T.Nonempty
    swap
    · have hU_emp : U = ∅ := by simp [← hTU, Set.not_nonempty_iff_eq_empty.1 hT_ne]
      rw [hU_emp, inter_empty, measure_empty, measure_empty]
    have : Nonempty T := hT_ne.to_subtype
    have : Countable T := hTc.to_subtype
    obtain ⟨e, he_surj⟩ := exists_surjective_nat T
    let C : ℕ → Set E := fun n ↦ B (e n)
    have hU_C : U = ⋃ n, C n := by
      rw [← hTU, biUnion_eq_iUnion]
      ext z; simp only [mem_iUnion, C]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, he_surj t |>.choose_spec ▸ ht⟩, fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩⟩
    let D : ℕ → Set E := disjointed C
    have hD_meas : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun _ ↦ measurableSet_ball
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed C
    have hU_D : U = ⋃ n, D n := by rw [iUnion_disjointed, ← hU_C]
    let A : ℕ → Set E := fun n ↦ (s ∩ U) ∩ D n
    have hA_meas : ∀ n, MeasurableSet (A n) :=
      fun n ↦ (hs.inter hU.measurableSet).inter (hD_meas n)
    have hA_disj : Pairwise (Function.onFun Disjoint A) :=
      fun i j hij ↦ (hD_disj hij).mono inter_subset_right inter_subset_right
    have hsU_A : s ∩ U = ⋃ n, A n := by
      rw [← inter_iUnion, ← hU_D, inter_assoc, inter_self]
    rw [hsU_A, measure_iUnion hA_disj hA_meas, measure_iUnion hA_disj hA_meas]
    exact tsum_le_tsum fun n ↦ hball_meas (e n : E) (r_x (e n)) (hr_x (e n))
      (hcl_x (e n)) (A n) (hA_meas n) (inter_subset_right.trans (disjointed_subset C n))

/-- **Set-lintegral upper bound on the Aleksandrov Monge–Ampère measure of a viscosity
supersolution.**

For `u` convex on open `U`, `g ≥ 0` upper semicontinuous on `U`, and
`IsMongeAmpereViscositySupersolution U u g`, every measurable set `V ⊆ U` satisfies
`MA_u(V) ≤ ∫⁻ x in V, ENNReal.ofReal (g x) ∂μ`. -/
theorem mongeAmpereMeasure_apply_le_setLIntegral_of_isMongeAmpereViscositySupersolution
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} [DecidablePred (· ∈ U)] {u g : E → ℝ}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hg_nn : ∀ x ∈ U, 0 ≤ g x)
    (hg_usc : UpperSemicontinuousOn g U) (hvisc : IsMongeAmpereViscositySupersolution U u g)
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) V ≤
      ∫⁻ x in V, ENNReal.ofReal (g x) ∂μ := by
  have hle := mongeAmpereMeasure_le_withDensity_of_isMongeAmpereViscositySupersolution
    μ hU hu hg_nn hg_usc hvisc V
  rwa [withDensity_apply _ hV, Measure.restrict_restrict hV, inter_eq_left.2 hVU] at hle

/-- Open-subset convenience form of
`mongeAmpereMeasure_apply_le_setLIntegral_of_isMongeAmpereViscositySupersolution`. -/
theorem mongeAmpereMeasure_isOpen_le_setLIntegral_of_isMongeAmpereViscositySupersolution
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} [DecidablePred (· ∈ U)] {u g : E → ℝ}
    (hU : IsOpen U) (hu : ConvexOn ℝ U u) (hg_nn : ∀ x ∈ U, 0 ≤ g x)
    (hg_usc : UpperSemicontinuousOn g U) (hvisc : IsMongeAmpereViscositySupersolution U u g)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) V ≤
      ∫⁻ x in V, ENNReal.ofReal (g x) ∂μ :=
  mongeAmpereMeasure_apply_le_setLIntegral_of_isMongeAmpereViscositySupersolution
    μ hU hu hg_nn hg_usc hvisc hV.measurableSet hVU

end ViscositySupersolutionMeasure

end TauCeti
