/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Analyticity and Generic Non-Vanishing of Moving-Ball Integrals

Given an open subset `Ω` of Euclidean space `EuclideanSpace ℝ (Fin n)` and a function
`f : EuclideanSpace ℝ (Fin n) → ℝ`, the admissible ball-configuration domain
`TauCeti.PDE.ballConfigDomain Ω` consists of all pairs `(x, ρ)` with `0 < ρ` and
`Metric.closedBall x ρ ⊆ Ω`. When `Ω` is open (and connected), `ballConfigDomain Ω` is open (and
connected).

For any `f`, the moving-ball integral `TauCeti.PDE.ballSetIntegral f (x, ρ) = ∫ y in ball x ρ, f y`
relates on `0 < ρ` to the scaled unit-ball integral
`TauCeti.PDE.unitBallScaleIntegral f (x, ρ) = ∫ η in ball 0 1, f (x + ρ • η)` via Haar scaling
`ballSetIntegral f p = p.2 ^ n * unitBallScaleIntegral f p`. When `f` is real analytic on `Ω`,
complexification on open neighborhoods (`AnalyticOnNhd.exists_complexification`) together with
holomorphic differentiation under compactly supported parameter integrals
(`TauCeti.analyticAt_integral_smul`) yields real analyticity of both `unitBallScaleIntegral f` and
`ballSetIntegral f` on `ballConfigDomain Ω`.

In positive dimension (`[NeZero n]`), non-vanishing of a continuous `f` on an open subset `U ⊆ Ω`
implies non-constancy of `ballSetIntegral f` on `ballConfigDomain Ω`. By Mityagin's zero-set
theorem (`AnalyticOnNhd.measure_setOf_eq_zero`) and Fubini's theorem, for any countable family of
non-identically-zero real-analytic functions `f k` on a connected open set `Ω` and any shift
constants `c k`, almost every small radius `ε₀` has the property that for almost every `x` with
`(x, ε₀) ∈ ballConfigDomain Ω`, every shifted ball integral `ballSetIntegral (f k) (x, ε₀) + c k`
is nonzero.

## Main declarations

* `TauCeti.PDE.ballConfigDomain`, `TauCeti.PDE.ballConfigDomain_def`,
  `TauCeti.PDE.mem_ballConfigDomain_iff`, `TauCeti.PDE.mem_of_mem_ballConfigDomain`
* `TauCeti.PDE.isOpen_ballConfigDomain`, `TauCeti.PDE.isPreconnected_ballConfigDomain`,
  `TauCeti.PDE.isConnected_ballConfigDomain`
* `TauCeti.PDE.unitBallScaleIntegral`, `TauCeti.PDE.unitBallScaleIntegral_def`,
  `TauCeti.PDE.ballSetIntegral`, `TauCeti.PDE.ballSetIntegral_def`,
  `TauCeti.PDE.ballSetIntegral_eq_pow_mul_unitBallScaleIntegral`
* `TauCeti.PDE.analyticOnNhd_unitBallScaleIntegral`,
  `TauCeti.PDE.analyticOnNhd_ballSetIntegral`
* `TauCeti.PDE.exists_mem_ballConfigDomain_ballSetIntegral_ne`,
  `TauCeti.PDE.volume_ballConfigDomain_levelSet_eq_zero`,
  `TauCeti.PDE.ae_volume_slice_ballConfigDomain_levelSet_eq_zero`,
  `TauCeti.PDE.exists_mem_Ioo_ae_ballSetIntegral_add_ne_zero`
* `TauCeti.PDE.ballSetIntegral_sq_finOne`,
  `TauCeti.PDE.analyticOnNhd_ballSetIntegral_sq_finOne`,
  `TauCeti.PDE.volume_ballConfigDomain_sq_finOne_levelSet_eq_zero`,
  `TauCeti.PDE.volume_ballConfigDomain_pos`,
  `TauCeti.PDE.volume_ballConfigDomain_zero_fun_pos`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Pointwise Topology

namespace TauCeti.PDE

/-! ### Admissible Ball-Configuration Domain -/

section Domain

/-- The admissible ball-configuration domain of a set `Ω ⊆ EuclideanSpace ℝ (Fin n)`:
all pairs `(x, ρ)` with `0 < ρ` and `Metric.closedBall x ρ ⊆ Ω`. -/
def ballConfigDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ Ω}

/-- Unfolding lemma for `TauCeti.PDE.ballConfigDomain`. -/
theorem ballConfigDomain_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ballConfigDomain Ω = {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ Ω} := by
  rw [ballConfigDomain]

/-- Membership characterization for `TauCeti.PDE.ballConfigDomain`. -/
@[simp, grind =]
theorem mem_ballConfigDomain_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ ballConfigDomain Ω ↔ 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ Ω := by
  rw [ballConfigDomain_def]
  rfl

/-- Every point `(x, ρ) ∈ ballConfigDomain Ω` has center `x ∈ Ω`. -/
theorem mem_of_mem_ballConfigDomain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ ballConfigDomain Ω) : p.1 ∈ Ω :=
  (mem_ballConfigDomain_iff.1 hp).2
    (Metric.mem_closedBall_self (mem_ballConfigDomain_iff.1 hp).1.le)

/-- If `Ω` is open in `EuclideanSpace ℝ (Fin n)`, then `ballConfigDomain Ω` is open. -/
theorem isOpen_ballConfigDomain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) : IsOpen (ballConfigDomain Ω) := by
  rw [Metric.isOpen_iff]
  rintro ⟨x₀, ρ₀⟩ hp₀
  obtain ⟨hρ₀, hsub⟩ := mem_ballConfigDomain_iff.1 hp₀
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall x₀ ρ₀).exists_thickening_subset_open hΩ hsub
  rw [thickening_closedBall hε hρ₀.le x₀] at hthick
  refine ⟨min (ε / 2) (ρ₀ / 2), lt_min (half_pos hε) (half_pos hρ₀), ?_⟩
  rintro ⟨x, ρ⟩ hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hq
  have hx : dist x x₀ < ε / 2 := hq.1.trans_le (min_le_left _ _)
  have hρ_lo : -(ρ₀ / 2) < ρ - ρ₀ := (neg_le_neg (min_le_right _ _)).trans_lt hq.2.1
  have hρ_hi : ρ - ρ₀ < ε / 2 := hq.2.2.trans_le (min_le_left _ _)
  refine mem_ballConfigDomain_iff.2 ⟨by linarith, fun y hy ↦ hthick ?_⟩
  rw [Metric.mem_ball]
  have hyx : dist y x ≤ ρ := Metric.mem_closedBall.1 hy
  linarith [dist_triangle y x x₀]

/-- Vertical segment inside `ballConfigDomain Ω` connecting `(x, r)` to `(x, s)` when both closed
balls lie in `Ω`. -/
private theorem joinedIn_ballConfigDomain_vertical {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsub : Metric.closedBall x (max r s) ⊆ Ω) :
    JoinedIn (ballConfigDomain Ω) (x, r) (x, s) := by
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ (x, (1 - t) * r + t * s))
    (continuous_const.prodMk (by fun_prop)).continuousOn
    (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hpos : 0 < (1 - t) * r + t * s := by
    have hmin : min r s ≤ (1 - t) * r + t * s := by
      nlinarith [min_le_left r s, min_le_right r s]
    exact lt_of_lt_of_le (lt_min hr hs) hmin
  have hle : (1 - t) * r + t * s ≤ max r s := by
    nlinarith [le_max_left r s, le_max_right r s]
  exact mem_ballConfigDomain_iff.2 ⟨hpos, (Metric.closedBall_subset_closedBall hle).trans hsub⟩

/-- If `Ω` is open and preconnected in `EuclideanSpace ℝ (Fin n)`, then `ballConfigDomain Ω` is
preconnected. -/
theorem isPreconnected_ballConfigDomain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) : IsPreconnected (ballConfigDomain Ω) := by
  rcases (ballConfigDomain Ω).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · rw [hemp]
    exact isPreconnected_empty
  have hΩconn : IsConnected Ω := ⟨⟨p₀.1, mem_of_mem_ballConfigDomain hp₀⟩, hconn⟩
  have hpath : IsPathConnected Ω := (hΩ.isConnected_iff_isPathConnected).1 hΩconn
  suffices hpc : IsPathConnected (ballConfigDomain Ω) from hpc.isConnected.isPreconnected
  refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨x₁, ρ₁⟩ := p₀
  obtain ⟨x₂, ρ₂⟩ := p
  obtain ⟨hρ₁, hsub₁⟩ := mem_ballConfigDomain_iff.1 hp₀
  obtain ⟨hρ₂, hsub₂⟩ := mem_ballConfigDomain_iff.1 hp
  have hx₁ : x₁ ∈ Ω := hsub₁ (Metric.mem_closedBall_self hρ₁.le)
  have hx₂ : x₂ ∈ Ω := hsub₂ (Metric.mem_closedBall_self hρ₂.le)
  let hJ : JoinedIn Ω x₁ x₂ := hpath.joinedIn x₁ hx₁ x₂ hx₂
  let γ := hJ.somePath
  have hγ_sub : Set.range γ ⊆ Ω := Set.range_subset_iff.2 fun t ↦ hJ.somePath_mem t
  obtain ⟨ε, hε, hthick⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hΩ hγ_sub
  let r₀ : ℝ := min (min ρ₁ ρ₂) (ε / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min hρ₁ hρ₂) (half_pos hε)
  have hr₀_le₁ : r₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le₂ : r₀ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_leε : r₀ ≤ ε / 2 := min_le_right _ _
  have hv₁ : JoinedIn (ballConfigDomain Ω) (x₁, ρ₁) (x₁, r₀) :=
    joinedIn_ballConfigDomain_vertical hρ₁ hr₀ (by simpa [max_eq_left hr₀_le₁] using hsub₁)
  have hv₂ : JoinedIn (ballConfigDomain Ω) (x₂, r₀) (x₂, ρ₂) :=
    joinedIn_ballConfigDomain_vertical hr₀ hρ₂ (by simpa [max_eq_right hr₀_le₂] using hsub₂)
  have hh : JoinedIn (ballConfigDomain Ω) (x₁, r₀) (x₂, r₀) := by
    refine ⟨γ.map (continuous_id.prodMk continuous_const), fun t ↦ ?_⟩
    refine mem_ballConfigDomain_iff.2 ⟨hr₀, fun y hy ↦ hthick ?_⟩
    refine Metric.mem_thickening_iff.2 ⟨γ t, Set.mem_range_self t, ?_⟩
    have hy' : dist y (γ t) ≤ r₀ := Metric.mem_closedBall.1 hy
    linarith
  exact (hv₁.trans hh).trans hv₂

/-- If `Ω` is open and connected in `EuclideanSpace ℝ (Fin n)`, then `ballConfigDomain Ω` is
connected. -/
theorem isConnected_ballConfigDomain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) : IsConnected (ballConfigDomain Ω) := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨⟨(x, r / 2), mem_ballConfigDomain_iff.2 ⟨half_pos hr, ?_⟩⟩,
    isPreconnected_ballConfigDomain hΩ hconn.isPreconnected⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball

end Domain

/-! ### Scaled Unit-Ball Transform and Ball Integral Identity -/

section Integrals

/-- The scaled unit-ball integral `(x, ρ) ↦ ∫ η in ball 0 1, f (x + ρ • η)`. -/
def unitBallScaleIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (p.1 + p.2 • η)

/-- Unfolding lemma for `TauCeti.PDE.unitBallScaleIntegral`. -/
theorem unitBallScaleIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    unitBallScaleIntegral f p =
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (p.1 + p.2 • η) := by
  rw [unitBallScaleIntegral]

/-- The moving-ball integral `(x, ρ) ↦ ∫ y in ball x ρ, f y`. -/
def ballSetIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ∫ y in Metric.ball p.1 p.2, f y

/-- Unfolding lemma for `TauCeti.PDE.ballSetIntegral`. -/
theorem ballSetIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ballSetIntegral f p = ∫ y in Metric.ball p.1 p.2, f y := by
  rw [ballSetIntegral]

@[simp]
theorem unitBallScaleIntegral_zero {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    unitBallScaleIntegral (0 : EuclideanSpace ℝ (Fin n) → ℝ) p = 0 := by
  simp [unitBallScaleIntegral_def]

@[simp]
theorem ballSetIntegral_zero {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ballSetIntegral (0 : EuclideanSpace ℝ (Fin n) → ℝ) p = 0 := by
  simp [ballSetIntegral_def]

@[simp]
theorem ballSetIntegral_eq_zero_of_nonpos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p.2 ≤ 0) :
    ballSetIntegral f p = 0 := by
  simp [ballSetIntegral_def, Metric.ball_eq_empty.2 hp]

@[simp]
theorem unitBallScaleIntegral_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    unitBallScaleIntegral (-f) p = -unitBallScaleIntegral f p := by
  simp [unitBallScaleIntegral_def, integral_neg]

@[simp]
theorem ballSetIntegral_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ballSetIntegral (-f) p = -ballSetIntegral f p := by
  simp [ballSetIntegral_def, integral_neg]

@[simp]
theorem unitBallScaleIntegral_smul {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    unitBallScaleIntegral (c • f) p = c * unitBallScaleIntegral f p := by
  simp [unitBallScaleIntegral_def, integral_const_mul]

@[simp]
theorem ballSetIntegral_smul {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ballSetIntegral (c • f) p = c * ballSetIntegral f p := by
  simp [ballSetIntegral_def, integral_const_mul]

/-- Exact Haar-measure change-of-variables identity relating `ballSetIntegral` and
`unitBallScaleIntegral` for positive radii `0 < p.2`. -/
theorem ballSetIntegral_eq_pow_mul_unitBallScaleIntegral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : 0 < p.2) :
    ballSetIntegral f p = p.2 ^ n * unitBallScaleIntegral f p := by
  have hshift :
      ∫ y in Metric.ball p.1 p.2, f y =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) p.2, f (p.1 + y) := by
    have hpre : (p.1 + ·) ⁻¹' Metric.ball p.1 p.2 = Metric.ball 0 p.2 := by
      ext y
      simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre]
    exact ((measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n)))
      p.1).setIntegral_preimage_emb (MeasurableEquiv.addLeft p.1).measurableEmbedding f
      (Metric.ball p.1 p.2)).symm
  have hsmul :
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (p.1 + p.2 • η) =
        (p.2 ^ n)⁻¹ * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) p.2, f (p.1 + y) := by
    have h := Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun y ↦ f (p.1 + y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hp
    have hball : p.2 • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) p.2 := by
      rw [_root_.smul_ball hp.ne' (0 : EuclideanSpace ℝ (Fin n)) 1, smul_zero,
        Real.norm_of_nonneg hp.le, mul_one]
    rw [finrank_euclideanSpace_fin, hball, smul_eq_mul] at h
    exact h
  rw [ballSetIntegral_def, unitBallScaleIntegral_def, hshift, hsmul,
    mul_inv_cancel_left₀ (pow_ne_zero n hp.ne')]

end Integrals

/-! ### Real Analyticity of Moving-Ball Integrals -/

section Analytic

/-- Coordinatewise inclusion `EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℂ)`. -/
private def complexify (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℂ) :=
  (ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private theorem complexify_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    complexify n x i = ((EuclideanSpace.equiv (Fin n) ℝ x i : ℝ) : ℂ) := by
  simp [complexify]

private theorem complexify_smul_ofReal {n : ℕ} (ρ : ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    (ρ : ℂ) • complexify n η = complexify n (ρ • η) := by
  ext i
  simp [complexify_apply]

/-- The open unit ball and closed unit ball of `EuclideanSpace ℝ (Fin n)` have the same restricted
Lebesgue measure. -/
private theorem volume_restrict_unitBall_eq_closedBall (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball 0 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall 0 1) := by
  refine Measure.restrict_congr_set ?_
  have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Metric.closedBall_sdiff_ball
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · exact measure_mono_null (Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall).subset (by simp)
  · rw [hdiff]
    exact Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero

/-- **Real analyticity of the scaled unit-ball integral.** If `Ω ⊆ EuclideanSpace ℝ (Fin n)` is
open and `f` is real analytic on `Ω`, then `unitBallScaleIntegral f` is real analytic on
`ballConfigDomain Ω`. -/
theorem analyticOnNhd_unitBallScaleIntegral {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) :
    AnalyticOnNhd ℝ (unitBallScaleIntegral f) (ballConfigDomain Ω) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let U : Set (Fin n → ℝ) := e.symm ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage e.symm.continuous
  have hg : AnalyticOnNhd ℝ (f ∘ e.symm) U := fun y hy ↦
    (hf (e.symm y) hy).comp (e.symm.toContinuousLinearMap.analyticAt y)
  obtain ⟨W, hW, hW_real, -, Fc, hFc, hFc_real, -⟩ := hg.exists_complexification hU
  have hW_mem : ∀ y : EuclideanSpace ℝ (Fin n), complexify n y ∈ W ↔ y ∈ Ω := fun y ↦ by
    have hfun : complexify n y = fun i ↦ ((e y i : ℝ) : ℂ) := by
      ext i
      exact complexify_apply y i
    rw [hfun, hW_real (e y)]
    simp [U]
  have hFc_val : ∀ y ∈ Ω, Fc (complexify n y) = (f y : ℂ) := fun y hy ↦ by
    have hfun : complexify n y = fun i ↦ ((e y i : ℝ) : ℂ) := by
      ext i
      exact complexify_apply y i
    have hyU : e y ∈ U := by simpa [U] using hy
    simpa [hfun] using hFc_real (e y) hyU
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hD_compact : IsCompact D := isCompact_closedBall 0 1
  let μD : Measure D := volume.comap Subtype.val
  have hμD : IsFiniteMeasure μD :=
    ⟨by rw [comap_subtype_coe_apply measurableSet_closedBall, Set.image_univ, Subtype.range_coe]
        exact measure_closedBall_lt_top⟩
  let K : Set (Fin n → ℂ) := complexify n '' D
  have hK : IsCompact K := hD_compact.image (complexify n).continuous
  let φ : D → (Fin n → ℂ) := fun η ↦ complexify n η.1
  have hφ : Continuous φ := (complexify n).continuous.comp continuous_subtype_val
  have hφK : ∀ η : D, φ η ∈ K := fun η ↦ Set.mem_image_of_mem _ η.2
  let G : (Fin n → ℂ) × ℂ → ℂ :=
    fun q ↦ ∫ η : D, (1 : ℂ) • Fc (q.1 + q.2 • φ η) ∂μD
  have hD_ball_mem : ∀ {x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ},
      (x, ρ) ∈ ballConfigDomain Ω → ∀ η : D, x + ρ • (η : EuclideanSpace ℝ (Fin n)) ∈ Ω := by
    intro x ρ hp η
    obtain ⟨hρ, hsub⟩ := mem_ballConfigDomain_iff.1 hp
    refine hsub ?_
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 η.2
    nlinarith
  have h_eq : ∀ p ∈ ballConfigDomain Ω,
      unitBallScaleIntegral f p = (G (complexify n p.1, (p.2 : ℂ))).re := by
    rintro ⟨x, ρ⟩ hp
    have h_int : G (complexify n x, (ρ : ℂ)) =
        ∫ η : D, (f (x + ρ • (η : EuclideanSpace ℝ (Fin n))) : ℂ) ∂μD := by
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      simp only [one_smul, φ, complexify_smul_ofReal, ← map_add]
      exact hFc_val _ (hD_ball_mem hp η)
    rw [h_int, integral_subtype_comap measurableSet_closedBall
      (fun η ↦ (f (x + ρ • η) : ℂ)), integral_complex_ofReal, Complex.ofReal_re,
      unitBallScaleIntegral_def, volume_restrict_unitBall_eq_closedBall]
  intro p₀ hp₀
  obtain ⟨x₀, ρ₀⟩ := p₀
  have hG : AnalyticAt ℂ G (complexify n x₀, (ρ₀ : ℂ)) := by
    refine TauCeti.analyticAt_integral_smul (f := fun q : ((Fin n → ℂ) × ℂ) × (Fin n → ℂ) ↦
      Fc (q.1.1 + q.1.2 • q.2)) hK hφ hφK ?_ (integrable_const (1 : ℂ))
    rintro _ ⟨η, hη, rfl⟩
    have hsum_mem : complexify n x₀ + (ρ₀ : ℂ) • complexify n η ∈ W := by
      rw [complexify_smul_ofReal, ← map_add, hW_mem]
      exact hD_ball_mem hp₀ ⟨η, hη⟩
    have hFc_at : AnalyticAt ℂ Fc (complexify n x₀ + (ρ₀ : ℂ) • complexify n η) :=
      hFc _ hsum_mem
    have harg : AnalyticAt ℂ (fun q : ((Fin n → ℂ) × ℂ) × (Fin n → ℂ) ↦ q.1.1 + q.1.2 • q.2)
        ((complexify n x₀, (ρ₀ : ℂ)), complexify n η) :=
      (analyticAt_fst.comp analyticAt_fst).add
        ((analyticAt_snd.comp analyticAt_fst).smul analyticAt_snd)
    exact hFc_at.comp_of_eq harg rfl
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] (Fin n → ℂ) × ℂ :=
    (complexify n).prodMap Complex.ofRealCLM
  have hreal : AnalyticAt ℝ (fun p ↦ (G (L p)).re) (x₀, ρ₀) :=
    (Complex.reCLM.analyticAt _).comp
      ((hG.restrictScalars (𝕜 := ℝ)).comp_of_eq (L.analyticAt (x₀, ρ₀)) rfl)
  exact hreal.congr (Filter.eventually_of_mem ((isOpen_ballConfigDomain hΩ).mem_nhds hp₀)
    fun p hp ↦ (h_eq p hp).symm)

/-- **Real analyticity of the moving-ball integral.** If `Ω ⊆ EuclideanSpace ℝ (Fin n)` is open
and `f` is real analytic on `Ω`, then `ballSetIntegral f` is real analytic on
`ballConfigDomain Ω`. -/
theorem analyticOnNhd_ballSetIntegral {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) :
    AnalyticOnNhd ℝ (ballSetIntegral f) (ballConfigDomain Ω) := by
  intro p₀ hp₀
  have hscale := analyticOnNhd_unitBallScaleIntegral hΩ hf p₀ hp₀
  have hpow : AnalyticAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ^ n) p₀ :=
    analyticAt_snd.pow n
  refine (hpow.mul hscale).congr ?_
  filter_upwards [(isOpen_ballConfigDomain hΩ).mem_nhds hp₀] with p hp
  exact (ballSetIntegral_eq_pow_mul_unitBallScaleIntegral f (mem_ballConfigDomain_iff.1 hp).1).symm

end Analytic

/-! ### Non-Constancy, Countable Level Sets, and Fubini Slice Selection -/

section NonConstancyAndFubini

/-- Helper for `exists_mem_ballConfigDomain_ballSetIntegral_ne` in the case `0 < f x₀`. -/
private theorem exists_ballSetIntegral_lt_of_pos {n : ℕ} [NeZero n]
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hfx₀ : 0 < f x₀) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧ Metric.closedBall x₀ δ₂ ⊆ U ∧
      (x₀, δ₁) ∈ ballConfigDomain Ω ∧ (x₀, δ₂) ∈ ballConfigDomain Ω ∧
      ballSetIntegral f (x₀, δ₁) < ballSetIntegral f (x₀, δ₂) := by
  have hx₀Ω : x₀ ∈ Ω := hUΩ hx₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hf_at : ContinuousAt f x₀ := hf.continuousAt (hΩ.mem_nhds hx₀Ω)
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := Metric.mem_nhds_iff.1 (Metric.tendsto_nhds.1 hf_at (f x₀) hfx₀)
  let δ₂ : ℝ := min (r₀ / 2) (r₁ / 2)
  let δ₁ : ℝ := δ₂ / 2
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hr₀) (half_pos hr₁)
  have hδ₁ : 0 < δ₁ := half_pos hδ₂
  have hδ₁₂ : δ₁ < δ₂ := half_lt_self hδ₂
  have hsubU : Metric.closedBall x₀ δ₂ ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hr₀_sub
  have hsub₂ : Metric.closedBall x₀ δ₂ ⊆ Ω := hsubU.trans hUΩ
  have hsub₁ : Metric.closedBall x₀ δ₁ ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hδ₁₂.le).trans hsub₂
  have hpos_ball : ∀ y ∈ Metric.ball x₀ δ₂, 0 < f y := fun y hy ↦ by
    have hyr₁ : y ∈ Metric.ball x₀ r₁ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₁.le)) hy
    have hdist : |f y - f x₀| < f x₀ := by simpa [Real.dist_eq] using hr₁_pos hyr₁
    linarith [(abs_lt.1 hdist).1]
  have hint₂ : IntegrableOn f (Metric.ball x₀ δ₂) :=
    (hf.mono hsub₂).integrableOn_compact (isCompact_closedBall x₀ δ₂) |>.mono_set
      Metric.ball_subset_closedBall
  have hball_sub : Metric.ball x₀ δ₁ ⊆ Metric.ball x₀ δ₂ := Metric.ball_subset_ball hδ₁₂.le
  have hint₁ : IntegrableOn f (Metric.ball x₀ δ₁) := hint₂.mono_set hball_sub
  have hdiff_eq :
      ballSetIntegral f (x₀, δ₂) - ballSetIntegral f (x₀, δ₁) =
        ∫ y in Metric.ball x₀ δ₂ \ Metric.ball x₀ δ₁, f y := by
    rw [ballSetIntegral_def, ballSetIntegral_def]
    dsimp only
    have hunion := setIntegral_union (f := f) (μ := volume) disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball) hint₁ (hint₂.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hball_sub] at hunion
    linarith
  have hn : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  let z : EuclideanSpace ℝ (Fin n) := x₀ + ((δ₁ + δ₂) / 2) • v
  have hz_dist : dist z x₀ = (δ₁ + δ₂) / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hopen_shell : IsOpen (Metric.ball x₀ δ₂ \ Metric.closedBall x₀ δ₁) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hz_mem : z ∈ Metric.ball x₀ δ₂ \ Metric.closedBall x₀ δ₁ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hz_dist]
      linarith
    · rw [Metric.mem_closedBall, hz_dist]
      linarith
  have hvol_pos : 0 < volume (Metric.ball x₀ δ₂ \ Metric.ball x₀ δ₁) :=
    (hopen_shell.measure_pos volume ⟨z, hz_mem⟩).trans_le
      (measure_mono (Set.sdiff_subset_sdiff_right Metric.ball_subset_closedBall))
  have hdiff_pos : 0 < ∫ y in Metric.ball x₀ δ₂ \ Metric.ball x₀ δ₁, f y := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint₂.mono_set Set.sdiff_subset)).2 ?_
    · refine ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
      exact (hpos_ball y hy.1).le
    · have hsupp : Metric.ball x₀ δ₂ \ Metric.ball x₀ δ₁ ⊆
          Function.support f ∩ (Metric.ball x₀ δ₂ \ Metric.ball x₀ δ₁) :=
        fun y hy ↦ ⟨Function.mem_support.2 (hpos_ball y hy.1).ne', hy⟩
      exact hvol_pos.trans_le (measure_mono hsupp)
  refine ⟨δ₁, δ₂, hδ₁, hδ₁₂, hsubU, mem_ballConfigDomain_iff.2 ⟨hδ₁, hsub₁⟩,
    mem_ballConfigDomain_iff.2 ⟨hδ₂, hsub₂⟩, ?_⟩
  linarith

/-- **Non-constancy of moving-ball integrals in positive dimension.** If `n ≠ 0`, `Ω` is open,
`f` is continuous on `Ω`, and `f` does not vanish at some point of an open subset `U ⊆ Ω`, then
there exist `x₀ ∈ U` and radii `0 < δ₁ < δ₂` with `Metric.closedBall x₀ δ₂ ⊆ U` and
`(x₀, δ₁), (x₀, δ₂) ∈ ballConfigDomain Ω` such that
`ballSetIntegral f (x₀, δ₁) ≠ ballSetIntegral f (x₀, δ₂)`. -/
theorem exists_mem_ballConfigDomain_ballSetIntegral_ne {n : ℕ} [NeZero n]
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hne : ∃ x₀ ∈ U, f x₀ ≠ 0) :
    ∃ x₀ ∈ U, ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧ Metric.closedBall x₀ δ₂ ⊆ U ∧
      (x₀, δ₁) ∈ ballConfigDomain Ω ∧ (x₀, δ₂) ∈ ballConfigDomain Ω ∧
      ballSetIntegral f (x₀, δ₁) ≠ ballSetIntegral f (x₀, δ₂) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  rcases hfx₀.lt_or_gt with hneg | hpos
  · obtain ⟨δ₁, δ₂, hδ₁, hδ₁₂, hsubU, hp₁, hp₂, hlt⟩ :=
      exists_ballSetIntegral_lt_of_pos hΩ hf.neg hU hUΩ hx₀ (neg_pos.2 hneg)
    refine ⟨x₀, hx₀, δ₁, δ₂, hδ₁, hδ₁₂, hsubU, hp₁, hp₂, ?_⟩
    rw [ballSetIntegral_neg, ballSetIntegral_neg] at hlt
    linarith
  · obtain ⟨δ₁, δ₂, hδ₁, hδ₁₂, hsubU, hp₁, hp₂, hlt⟩ :=
      exists_ballSetIntegral_lt_of_pos hΩ hf hU hUΩ hx₀ hpos
    exact ⟨x₀, hx₀, δ₁, δ₂, hδ₁, hδ₁₂, hsubU, hp₁, hp₂, hlt.ne⟩

/-- **Measure-zero level locus for countable families of real-analytic ball integrals.** In
positive dimension (`[NeZero n]`), for a connected open set `Ω` and a countable family `f k` of
real-analytic functions on `Ω`, none identically zero on `Ω`, the union of all level loci
`{p ∈ ballConfigDomain Ω | ballSetIntegral (f k) p + c k = 0}` has `(n + 1)`-dimensional Lebesgue
measure zero. -/
theorem volume_ballConfigDomain_levelSet_eq_zero {n : ℕ} [NeZero n]
    {ι : Type*} [Countable ι] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) Ω)
    (hne : ∀ k, ∃ x ∈ Ω, f k x ≠ 0) (c : ι → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ))
      {p ∈ ballConfigDomain Ω | ∃ k : ι, ballSetIntegral (f k) p + c k = 0} = 0 := by
  have hset :
      {p ∈ ballConfigDomain Ω | ∃ k : ι, ballSetIntegral (f k) p + c k = 0} =
        ⋃ k : ι, {p ∈ ballConfigDomain Ω | ballSetIntegral (f k) p + c k = 0} := by
    ext p
    simp
  rw [hset]
  refine measure_iUnion_null fun k ↦ ?_
  have hgk : AnalyticOnNhd ℝ (fun p ↦ ballSetIntegral (f k) p + c k) (ballConfigDomain Ω) :=
    fun p hp ↦ (analyticOnNhd_ballSetIntegral hΩ (hf k) p hp).add analyticAt_const
  obtain ⟨x₀, -, δ₁, δ₂, -, -, -, hp₁, hp₂, hne_val⟩ :=
    exists_mem_ballConfigDomain_ballSetIntegral_ne hΩ (hf k).continuousOn hΩ Subset.rfl (hne k)
  have hne_g : ∃ p ∈ ballConfigDomain Ω, ballSetIntegral (f k) p + c k ≠ 0 := by
    by_cases h1 : ballSetIntegral (f k) (x₀, δ₁) + c k = 0
    · refine ⟨(x₀, δ₂), hp₂, fun h2 ↦ hne_val ?_⟩
      linarith
    · exact ⟨(x₀, δ₁), hp₁, h1⟩
  have : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact hgk.measure_setOf_eq_zero (isPreconnected_ballConfigDomain hΩ hconn.isPreconnected) hne_g

/-- **Fubini slice theorem for countable level loci.** Under the hypotheses of
`volume_ballConfigDomain_levelSet_eq_zero`, for almost every radius `ρ : ℝ`, the `x`-slice of
points `(x, ρ) ∈ ballConfigDomain Ω` where `ballSetIntegral (f k) (x, ρ) + c k = 0` for some
`k` has `n`-dimensional Lebesgue measure zero. -/
theorem ae_volume_slice_ballConfigDomain_levelSet_eq_zero {n : ℕ} [NeZero n]
    {ι : Type*} [Countable ι] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) Ω)
    (hne : ∀ k, ∃ x ∈ Ω, f k x ≠ 0) (c : ι → ℝ) :
    ∀ᵐ ρ ∂(volume : Measure ℝ),
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        {x ∈ Ω | (x, ρ) ∈ ballConfigDomain Ω ∧
          ∃ k : ι, ballSetIntegral (f k) (x, ρ) + c k = 0} = 0 := by
  let Z : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {p ∈ ballConfigDomain Ω | ∃ k : ι, ballSetIntegral (f k) p + c k = 0}
  have hZ : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) Z = 0 :=
    volume_ballConfigDomain_levelSet_eq_zero hΩ hconn hf hne c
  have hZ_prod :
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) Z = 0 := by
    rwa [← Measure.volume_eq_prod]
  have hswap : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Prod.swap ⁻¹' Z) = 0 := by
    rw [Measure.measurePreserving_swap.measure_preimage (NullMeasurableSet.of_null hZ_prod),
      hZ_prod]
  have hae := Measure.measure_ae_null_of_prod_null hswap
  filter_upwards [hae] with ρ hρ
  have hslice :
      {x ∈ Ω | (x, ρ) ∈ ballConfigDomain Ω ∧ ∃ k : ι, ballSetIntegral (f k) (x, ρ) + c k = 0} =
        Prod.mk ρ ⁻¹' (Prod.swap ⁻¹' Z) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.swap_prod_mk, Z]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_of_mem_ballConfigDomain h.1, h⟩⟩
  rw [hslice]
  exact hρ

/-- **Generic radius and center selection for simultaneous non-vanishing.** Given a countable
family `f k` of non-identically-zero real-analytic functions on a connected open set `Ω`, shift
constants `c k`, and any `r > 0`, there exists `ε₀ ∈ Set.Ioo 0 r` such that for almost every
`x : EuclideanSpace ℝ (Fin n)`, `(x, ε₀) ∈ ballConfigDomain Ω` implies
`ballSetIntegral (f k) (x, ε₀) + c k ≠ 0` for all `k : ι`. -/
theorem exists_mem_Ioo_ae_ballSetIntegral_add_ne_zero {n : ℕ} [NeZero n]
    {ι : Type*} [Countable ι] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) Ω)
    (hne : ∀ k, ∃ x ∈ Ω, f k x ≠ 0) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ ∈ Set.Ioo 0 r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (x, ε₀) ∈ ballConfigDomain Ω → ∀ k : ι, ballSetIntegral (f k) (x, ε₀) + c k ≠ 0 := by
  have hae := ae_volume_slice_ballConfigDomain_levelSet_eq_zero hΩ hconn hf hne c
  have hvol_pos : (volume : Measure ℝ) (Set.Ioo 0 r) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    simpa using hr
  have hgood :
      ∃ ε₀ ∈ Set.Ioo 0 r,
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
          {x ∈ Ω | (x, ε₀) ∈ ballConfigDomain Ω ∧
            ∃ k : ι, ballSetIntegral (f k) (x, ε₀) + c k = 0} = 0 := by
    by_contra h
    push Not at h
    have hsub : Set.Ioo 0 r ⊆
        {ρ : ℝ | (volume : Measure (EuclideanSpace ℝ (Fin n)))
          {x ∈ Ω | (x, ρ) ∈ ballConfigDomain Ω ∧
            ∃ k : ι, ballSetIntegral (f k) (x, ρ) + c k = 0} ≠ 0} :=
      fun ρ hρ ↦ h ρ hρ
    exact hvol_pos (measure_mono_null hsub (ae_iff.1 hae))
  obtain ⟨ε₀, hε₀, hslice⟩ := hgood
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Ω | (x, ε₀) ∈ ballConfigDomain Ω ∧ ∃ k : ι, ballSetIntegral (f k) (x, ε₀) + c k = 0}
  have hS_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ S :=
    compl_mem_ae_iff.2 hslice
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [hS_ae] with x hx hmem k hzero
  exact hx ⟨mem_of_mem_ballConfigDomain hmem, hmem, k, hzero⟩

end NonConstancyAndFubini

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Volume-preserving measurable equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
private def equivFinOne : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem equivFinOne_apply (x : EuclideanSpace ℝ (Fin 1)) : equivFinOne x = x 0 :=
  rfl

private theorem volume_preserving_equivFinOne : MeasurePreserving equivFinOne volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem preimage_Ioo_equivFinOne (x : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) :
    equivFinOne ⁻¹' Set.Ioo (x 0 - ρ) (x 0 + ρ) = Metric.ball x ρ := by
  ext y
  have hdist : dist y x = |y 0 - x 0| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  simp only [Set.mem_preimage, equivFinOne_apply, Set.mem_Ioo, Metric.mem_ball, hdist, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

/-- Explicit evaluation of `ballSetIntegral` on `EuclideanSpace ℝ (Fin 1)` for `y ↦ (y 0) ^ 2`:
for `0 ≤ ρ`, `ballSetIntegral (fun y ↦ (y 0) ^ 2) (x, ρ) = 2 * (x 0) ^ 2 * ρ + 2 / 3 * ρ ^ 3`. -/
theorem ballSetIntegral_sq_finOne (x : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ballSetIntegral (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) (x, ρ) =
      2 * (x 0) ^ 2 * ρ + 2 / 3 * ρ ^ 3 := by
  rw [ballSetIntegral_def, ← preimage_Ioo_equivFinOne x ρ]
  have hmp := volume_preserving_equivFinOne.setIntegral_preimage_emb
    equivFinOne.measurableEmbedding (fun t : ℝ ↦ t ^ 2) (Set.Ioo (x 0 - ρ) (x 0 + ρ))
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) = fun y ↦ (equivFinOne y) ^ 2 := rfl
  rw [hfun, hmp]
  have hIoo : (volume : Measure ℝ).restrict (Set.Ioo (x 0 - ρ) (x 0 + ρ)) =
      volume.restrict (Set.Ioc (x 0 - ρ) (x 0 + ρ)) := by
    refine Measure.restrict_congr_set ?_
    exact Ioo_ae_eq_Ioc
  rw [hIoo, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  ring

/-- Positive witness: `ballSetIntegral (fun y ↦ (y 0) ^ 2)` is real analytic on
`ballConfigDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2)`. -/
theorem analyticOnNhd_ballSetIntegral_sq_finOne :
    AnalyticOnNhd ℝ (ballSetIntegral (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2))
      (ballConfigDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2)) := by
  have hf : AnalyticOnNhd ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) (Metric.ball 0 2) := by
    intro y _
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).analyticAt y).pow 2
  exact analyticOnNhd_ballSetIntegral Metric.isOpen_ball hf

/-- Positive witness: every level set of `ballSetIntegral (fun y ↦ (y 0) ^ 2)` inside
`ballConfigDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2)` has `2`-dimensional Lebesgue
measure zero. -/
theorem volume_ballConfigDomain_sq_finOne_levelSet_eq_zero (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1) × ℝ))
      {p ∈ ballConfigDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) |
        ballSetIntegral (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) p + c = 0} = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
  have hconn : IsConnected Ω :=
    ⟨⟨0, Metric.mem_ball_self two_pos⟩,
      (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 2).isPreconnected⟩
  have hf : AnalyticOnNhd ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) Ω := fun y _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).analyticAt y).pow 2
  have hne : ∃ x ∈ Ω, (x 0) ^ 2 ≠ 0 := by
    let x₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    refine ⟨x₁, ?_, by simp [x₁]⟩
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num [x₁]
  have h := volume_ballConfigDomain_levelSet_eq_zero (n := 1) (ι := Unit) Metric.isOpen_ball hconn
    (fun _ ↦ hf) (fun _ ↦ hne) (fun _ ↦ c)
  simpa using h

/-- Every nonempty open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` has an admissible ball-configuration
domain `ballConfigDomain Ω` of strictly positive `(n + 1)`-dimensional Lebesgue measure. -/
theorem volume_ballConfigDomain_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) (ballConfigDomain Ω) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hmem : (x, r / 2) ∈ ballConfigDomain Ω :=
    mem_ballConfigDomain_iff.2
      ⟨half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  exact (isOpen_ballConfigDomain hΩ).measure_pos volume ⟨(x, r / 2), hmem⟩

/-- Sharpness witness: if `f` vanishes identically on a nonempty open set `Ω` and `c = 0`, then the
zero locus `{p ∈ ballConfigDomain Ω | ballSetIntegral f p + 0 = 0}` equals `ballConfigDomain Ω` and
has strictly positive `(n + 1)`-dimensional Lebesgue measure. -/
theorem volume_ballConfigDomain_zero_fun_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Set.EqOn f 0 Ω) :
    {p ∈ ballConfigDomain Ω | ballSetIntegral f p + 0 = 0} = ballConfigDomain Ω ∧
      0 < (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ))
        {p ∈ ballConfigDomain Ω | ballSetIntegral f p + 0 = 0} := by
  have hset : {p ∈ ballConfigDomain Ω | ballSetIntegral f p + 0 = 0} = ballConfigDomain Ω := by
    ext p
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    have hzero : ballSetIntegral f p = 0 := by
      rw [ballSetIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      exact hf ((mem_ballConfigDomain_iff.1 hp).2 (Metric.ball_subset_closedBall hy))
    simp [hzero]
  rw [hset]
  exact ⟨rfl, volume_ballConfigDomain_pos hΩ hne⟩

end Witnesses

end TauCeti.PDE

end
