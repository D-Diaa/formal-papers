module

public import PaperLib.Geometry.Metric.BusemannConcave.BusemannConcave
public import Mathlib.Topology.MetricSpace.Completion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Busemann Concave Tangent Cones and Spaces of Directions with Common Length

This module constructs the tangent cone $T_x X$ and spaces of directions with common length
$\Sigma_x^l X$ at a point $x$ of a Busemann concave space, together with the angle quasi-metric
$\angle_x$ on $\Sigma_x^l X$:

- Pre-tangent rays `Metric.PreTangentRay`, their asymptotic distance `Metric.preTangentDist`,
  positive homogeneity, cutoff independence, pseudometric structure, and the Euclidean law of
  cosines via `Metric.fixedScaleAngle`.
- Pre-tangent cone `Metric.BusemannPreTangentCone` (`SeparationQuotient (PreTangentRay X x)`)
  and tangent cone `Metric.BusemannTangentCone` (its metric completion), equipped with apex,
  radial distance, and homogeneous radial scaling `coneScale`.
- Space of directions with common length `Metric.BusemannDirections` ($\Sigma_x^l X$) and angle
  quasi-metric `Metric.directionAngle`: reflexivity, symmetry, $[0, \pi]$ bounds, definiteness,
  chord formula $d(v, w) = 2 l \sin(\angle_x(v, w) / 2)$, agreement with `Metric.fixedScaleAngle`,
  scale invariance, density of pre-tangent rays
  (`Metric.BusemannDirections.exists_ray_directionAngle_lt`), and the relaxed triangle inequality
  $\angle_x(u, v) \le 2(\angle_x(u, w) + \angle_x(w, v))$.

## Main declarations

- `Metric.PreTangentRay`, `Metric.preTangentRayRad`, `Metric.preTangentRayLen`,
  `Metric.preTangentRayEval`, `Metric.preTangentRayScale`, `Metric.preTangentDist`,
  `Metric.PreTangentRay.instPseudoMetricSpace`, `Metric.PreTangentRay.dist_ray_sq_eq`:
  pre-tangent rays, asymptotic distance, pseudometric instance, and Euclidean law of cosines.
- `Metric.BusemannPreTangentCone`, `Metric.BusemannPreTangentCone.apex`,
  `Metric.BusemannPreTangentCone.ray`, `Metric.BusemannPreTangentCone.coneScale`:
  metric pre-tangent cone $\hat{T}_x X$ and radial scaling.
- `Metric.BusemannTangentCone`, `Metric.BusemannTangentCone.apex`,
  `Metric.BusemannTangentCone.coe`, `Metric.BusemannTangentCone.ray`,
  `Metric.BusemannTangentCone.rad`, `Metric.BusemannTangentCone.coneScale`:
  complete metric tangent cone $T_x X$ and radial scaling.
- `Metric.BusemannDirections`, `Metric.directionAngle`, `Metric.directionAngle_self`,
  `Metric.directionAngle_comm`, `Metric.directionAngle_mem_Icc`,
  `Metric.directionAngle_eq_zero_iff`, `Metric.dist_eq_two_mul_sin_half_directionAngle`,
  `Metric.directionAngle_ray_eq_fixedScaleAngle`, `Metric.directionAngle_ray_smul`,
  `Metric.BusemannDirections.exists_ray_directionAngle_lt`,
  `Metric.directionAngle_triangle_relaxed`:
  space of directions with common length $\Sigma_x^l X$ and angle quasi-metric.
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace Metric

/-! ### 1. Pre-Tangent Rays and Asymptotic Distance -/

/-- A pre-tangent ray at `x` in a pseudometric space `X`: either the formal `apex` (ensuring
nonemptiness even for singleton spaces) or a unit-speed geodesic germ paired with a nonnegative
radius `rad : ℝ≥0`. -/
inductive PreTangentRay (X : Type*) [PseudoMetricSpace X] (x : X)
  | apex
  | ray (germ : UnitGeodesicGerm X x) (rad : ℝ≥0)

section PreTangentRayBasic

variable {X : Type*} [PseudoMetricSpace X] {x : X}

instance PreTangentRay.instInhabited : Inhabited (PreTangentRay X x) := ⟨.apex⟩

/-- Radial parameter of a pre-tangent ray (`0` at `apex`, `r` at `ray γ r`). -/
def preTangentRayRad : PreTangentRay X x → ℝ≥0
  | .apex => 0
  | .ray _ r => r

@[simp, grind =]
lemma preTangentRayRad_apex : preTangentRayRad (.apex : PreTangentRay X x) = 0 := rfl

@[simp, grind =]
lemma preTangentRayRad_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    preTangentRayRad (.ray γ r) = r := rfl

/-- Domain length bound of a pre-tangent ray (`1` at `apex`, `γ.len` at `ray γ r`). -/
def preTangentRayLen : PreTangentRay X x → ℝ
  | .apex => 1
  | .ray γ _ => γ.len

@[simp, grind =]
lemma preTangentRayLen_apex : preTangentRayLen (.apex : PreTangentRay X x) = 1 := rfl

@[simp, grind =]
lemma preTangentRayLen_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    preTangentRayLen (.ray γ r) = γ.len := rfl

lemma preTangentRayLen_pos (u : PreTangentRay X x) : 0 < preTangentRayLen u := by
  cases u with
  | apex => exact zero_lt_one
  | ray γ _ => exact γ.len_pos

/-- Evaluation of a pre-tangent ray at scale `θ : ℝ` (`x` at `apex`, `γ (θ * r)` at `ray γ r`). -/
def preTangentRayEval : PreTangentRay X x → ℝ → X
  | .apex, _ => x
  | .ray γ r, θ => γ (θ * (r : ℝ))

@[simp, grind =]
lemma preTangentRayEval_apex (θ : ℝ) : preTangentRayEval (.apex : PreTangentRay X x) θ = x := rfl

@[simp, grind =]
lemma preTangentRayEval_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) (θ : ℝ) :
    preTangentRayEval (.ray γ r) θ = γ (θ * (r : ℝ)) := rfl

/-- Radial scaling of a pre-tangent ray by a nonnegative factor `c : ℝ≥0`. -/
def preTangentRayScale (c : ℝ≥0) : PreTangentRay X x → PreTangentRay X x
  | .apex => .apex
  | .ray γ r => .ray γ (c * r)

@[simp, grind =]
lemma preTangentRayScale_apex (c : ℝ≥0) :
    preTangentRayScale c (.apex : PreTangentRay X x) = .apex := rfl

@[simp, grind =]
lemma preTangentRayScale_ray (c : ℝ≥0) (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    preTangentRayScale c (.ray γ r) = .ray γ (c * r) := rfl

@[simp, grind =]
lemma preTangentRayRad_scale (c : ℝ≥0) (u : PreTangentRay X x) :
    preTangentRayRad (preTangentRayScale c u) = c * preTangentRayRad u := by
  cases u <;> simp

@[simp, grind =]
lemma preTangentRayLen_scale (c : ℝ≥0) (u : PreTangentRay X x) :
    preTangentRayLen (preTangentRayScale c u) = preTangentRayLen u := by
  cases u <;> rfl

lemma preTangentRayEval_scale (c : ℝ≥0) (u : PreTangentRay X x) (θ : ℝ) :
    preTangentRayEval (preTangentRayScale c u) θ = preTangentRayEval u (θ * (c : ℝ)) := by
  cases u with
  | apex => rfl
  | ray γ r => simp only [preTangentRayScale_ray, preTangentRayEval_ray, NNReal.coe_mul, mul_assoc]

@[simp]
lemma preTangentRayScale_one (u : PreTangentRay X x) : preTangentRayScale 1 u = u := by
  cases u <;> simp

lemma preTangentRayScale_mul (c₁ c₂ : ℝ≥0) (u : PreTangentRay X x) :
    preTangentRayScale c₁ (preTangentRayScale c₂ u) = preTangentRayScale (c₁ * c₂) u := by
  cases u <;> simp [mul_assoc]

lemma dist_base_preTangentRayEval (u : PreTangentRay X x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hdom : θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u) :
    dist x (preTangentRayEval u θ) = θ * (preTangentRayRad u : ℝ) := by
  cases u with
  | apex => simp
  | ray γ r => exact γ.dist_zero_apply ⟨mul_nonneg hθ r.coe_nonneg, hdom⟩

private lemma preTangentRay_toIsGeodesicSegment (u : PreTangentRay X x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hdom : θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u) :
    TauCeti.IsGeodesicSegment (fun s ↦ preTangentRayEval u (s * θ)) x (preTangentRayEval u θ) := by
  cases u with
  | apex => exact ⟨rfl, rfl, fun _ _ _ _ ↦ by simp⟩
  | ray γ r =>
    have hθr : θ * (r : ℝ) ∈ Icc (0 : ℝ) γ.len := ⟨mul_nonneg hθ r.coe_nonneg, hdom⟩
    refine ⟨by simp [γ.apply_zero], by simp, fun s hs t ht ↦ ?_⟩
    have hsI : s * θ * (r : ℝ) ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg (mul_nonneg hs.1 hθ) r.coe_nonneg,
        by rw [mul_assoc]; exact (mul_le_of_le_one_left hθr.1 hs.2).trans hθr.2⟩
    have htI : t * θ * (r : ℝ) ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg (mul_nonneg ht.1 hθ) r.coe_nonneg,
        by rw [mul_assoc]; exact (mul_le_of_le_one_left hθr.1 ht.2).trans hθr.2⟩
    simp only [preTangentRayEval_ray]
    rw [γ.dist_apply hsI htI, γ.dist_zero_apply hθr, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg hθ, abs_of_nonneg r.coe_nonneg, mul_assoc]

/-- Asymptotic distance between two pre-tangent rays at `x`:
$\sup \{ d(u(\theta), v(\theta)) / \theta \mid \theta \in (0, 1],\;
\theta r_u \le L_u,\; \theta r_v \le L_v \}$. -/
noncomputable def preTangentDist (u v : PreTangentRay X x) : ℝ :=
  sSup ((fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ) ''
    {θ ∈ Ioc (0 : ℝ) 1 |
      θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
      θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v})

lemma preTangentDist_def (u v : PreTangentRay X x) :
    preTangentDist u v =
      sSup ((fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ) ''
        {θ ∈ Ioc (0 : ℝ) 1 |
          θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
          θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v}) := rfl

lemma preTangentDist_domain_exists_cutoff (u v : PreTangentRay X x) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      c * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
      c * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v := by
  set ru : ℝ := (preTangentRayRad u : ℝ) + 1
  set rv : ℝ := (preTangentRayRad v : ℝ) + 1
  have hru : 0 < ru := by positivity
  have hrv : 0 < rv := by positivity
  set c : ℝ := min 1 (min (preTangentRayLen u / ru) (preTangentRayLen v / rv))
  have hc_pos : 0 < c := lt_min zero_lt_one
    (lt_min (div_pos (preTangentRayLen_pos u) hru) (div_pos (preTangentRayLen_pos v) hrv))
  refine ⟨c, hc_pos, min_le_left _ _, ?_, ?_⟩
  · have h1 : c ≤ preTangentRayLen u / ru := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le).trans
      ((mul_le_mul_of_nonneg_right h1 hru.le).trans (div_mul_cancel₀ _ hru.ne').le)
  · have h1 : c ≤ preTangentRayLen v / rv := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le).trans
      ((mul_le_mul_of_nonneg_right h1 hrv.le).trans (div_mul_cancel₀ _ hrv.ne').le)

private lemma preTangentDist_ratio_le_add_rad {u v : PreTangentRay X x} {θ : ℝ} (hθ : 0 < θ)
    (hu : θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u)
    (hv : θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v) :
    dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ ≤
      (preTangentRayRad u : ℝ) + (preTangentRayRad v : ℝ) := by
  have htri : dist (preTangentRayEval u θ) (preTangentRayEval v θ) ≤
      dist x (preTangentRayEval u θ) + dist x (preTangentRayEval v θ) := by
    rw [dist_comm x (preTangentRayEval u θ)]; exact dist_triangle _ _ _
  rw [dist_base_preTangentRayEval u hθ.le hu, dist_base_preTangentRayEval v hθ.le hv,
    ← mul_add] at htri
  exact (div_le_iff₀' hθ).2 htri

private lemma preTangentDist_bddAbove (u v : PreTangentRay X x) :
    BddAbove ((fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ) ''
      {θ ∈ Ioc (0 : ℝ) 1 |
        θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
        θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v}) := by
  refine ⟨(preTangentRayRad u : ℝ) + (preTangentRayRad v : ℝ), ?_⟩
  rintro _ ⟨θ, ⟨hθ, hu, hv⟩, rfl⟩
  exact preTangentDist_ratio_le_add_rad hθ.1 hu hv

lemma preTangentDist_self (u : PreTangentRay X x) : preTangentDist u u = 0 := by
  rw [preTangentDist_def]
  obtain ⟨c, hc0, hc1, hcu, _⟩ := preTangentDist_domain_exists_cutoff u u
  refine le_antisymm (csSup_le ⟨0, c, ⟨⟨hc0, hc1⟩, hcu, hcu⟩, by simp⟩ ?_) ?_
  · rintro _ ⟨θ, -, rfl⟩; simp
  · exact le_csSup (preTangentDist_bddAbove u u) ⟨c, ⟨⟨hc0, hc1⟩, hcu, hcu⟩, by simp⟩

lemma preTangentDist_comm (u v : PreTangentRay X x) :
    preTangentDist u v = preTangentDist v u := by
  rw [preTangentDist_def, preTangentDist_def]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, ⟨hθ, hu, hv⟩, rfl⟩; exact ⟨θ, ⟨hθ, hv, hu⟩, by rw [dist_comm]⟩
  · rintro ⟨θ, ⟨hθ, hv, hu⟩, rfl⟩; exact ⟨θ, ⟨hθ, hu, hv⟩, by rw [dist_comm]⟩

lemma preTangentDist_nonneg (u v : PreTangentRay X x) : 0 ≤ preTangentDist u v := by
  rw [preTangentDist_def]
  obtain ⟨c, hc0, hc1, hcu, hcv⟩ := preTangentDist_domain_exists_cutoff u v
  exact (div_nonneg dist_nonneg hc0.le).trans
    (le_csSup (preTangentDist_bddAbove u v) ⟨c, ⟨⟨hc0, hc1⟩, hcu, hcv⟩, rfl⟩)

lemma preTangentDist_le_add_rad (u v : PreTangentRay X x) :
    preTangentDist u v ≤ (preTangentRayRad u : ℝ) + (preTangentRayRad v : ℝ) := by
  rw [preTangentDist_def]
  obtain ⟨c, hc0, hc1, hcu, hcv⟩ := preTangentDist_domain_exists_cutoff u v
  refine csSup_le ⟨_, c, ⟨⟨hc0, hc1⟩, hcu, hcv⟩, rfl⟩ ?_
  rintro _ ⟨θ, ⟨hθ, hu, hv⟩, rfl⟩
  exact preTangentDist_ratio_le_add_rad hθ.1 hu hv

lemma preTangentDist_apex_left (u : PreTangentRay X x) :
    preTangentDist .apex u = (preTangentRayRad u : ℝ) := by
  rw [preTangentDist_def]
  let a : PreTangentRay X x := .apex
  obtain ⟨c, hc0, hc1, hca, hcu⟩ := preTangentDist_domain_exists_cutoff a u
  have hval : ∀ θ, θ ∈ {θ ∈ Ioc (0 : ℝ) 1 |
      θ * (preTangentRayRad a : ℝ) ≤ preTangentRayLen a ∧
      θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u} →
      dist (preTangentRayEval a θ) (preTangentRayEval u θ) / θ = (preTangentRayRad u : ℝ) := by
    intro θ ⟨hθ, _, hu⟩
    rw [preTangentRayEval_apex, dist_base_preTangentRayEval u hθ.1.le hu,
      mul_div_cancel_left₀ _ hθ.1.ne']
  have hne : ((fun θ : ℝ ↦ dist (preTangentRayEval a θ) (preTangentRayEval u θ) / θ) ''
      {θ ∈ Ioc (0 : ℝ) 1 |
        θ * (preTangentRayRad a : ℝ) ≤ preTangentRayLen a ∧
        θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u}).Nonempty :=
    ⟨(preTangentRayRad u : ℝ), c, ⟨⟨hc0, hc1⟩, hca, hcu⟩, hval c ⟨⟨hc0, hc1⟩, hca, hcu⟩⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨θ, hθ, rfl⟩; exact (hval θ hθ).le
  · exact (hval c ⟨⟨hc0, hc1⟩, hca, hcu⟩).ge.trans
      (le_csSup (preTangentDist_bddAbove a u) ⟨c, ⟨⟨hc0, hc1⟩, hca, hcu⟩, rfl⟩)

lemma preTangentDist_apex_right (u : PreTangentRay X x) :
    preTangentDist u .apex = (preTangentRayRad u : ℝ) := by
  rw [preTangentDist_comm, preTangentDist_apex_left]

@[simp, grind =]
lemma preTangentDist_apex_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    preTangentDist .apex (.ray γ r) = (r : ℝ) :=
  preTangentDist_apex_left (.ray γ r)

end PreTangentRayBasic

section PreTangentRayConcave

variable {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X] {x : X}

/-- In a Busemann concave space, $\theta \mapsto d(u(\theta), v(\theta)) / \theta$ is antitone on
the admissible positive $\theta$-domain of pre-tangent rays $u, v$. -/
theorem antitoneOn_preTangentDist_ratio (u v : PreTangentRay X x) :
    AntitoneOn (fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ)
      {θ : ℝ | 0 < θ ∧
        θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
        θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v} := by
  intro θ₁ hθ₁ θ₂ hθ₂ h12
  dsimp only
  have hθ₁_pos : 0 < θ₁ := hθ₁.1
  have hθ₂_pos : 0 < θ₂ := hθ₂.1
  have hseg₁ := preTangentRay_toIsGeodesicSegment u hθ₂_pos.le hθ₂.2.1
  have hseg₂ := preTangentRay_toIsGeodesicSegment v hθ₂_pos.le hθ₂.2.2
  set s := θ₁ / θ₂
  have hsI : s ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hθ₁_pos hθ₂_pos, (div_le_one hθ₂_pos).2 h12⟩
  have hanti := IsBusemannConcaveSpace.antitoneOn_dist_div hseg₁ hseg₂ hsI ⟨zero_lt_one, le_rfl⟩
    hsI.2
  dsimp only at hanti
  have hsθ : s * θ₂ = θ₁ := div_mul_cancel₀ _ hθ₂_pos.ne'
  rw [one_mul, div_one, hsθ] at hanti
  have hrew : dist (preTangentRayEval u θ₁) (preTangentRayEval v θ₁) / s =
      θ₂ * (dist (preTangentRayEval u θ₁) (preTangentRayEval v θ₁) / θ₁) := by
    simp only [s]; field_simp [hθ₁_pos.ne', hθ₂_pos.ne']
  rw [hrew] at hanti
  exact (div_le_iff₀' hθ₂_pos).2 hanti

/-- **Cutoff independence** for `Metric.preTangentDist`: the supremum over `(0, 1]` agrees with
the supremum over `(0, c]` for any admissible cutoff $c \in (0, 1]$. -/
theorem preTangentDist_eq_cutoff (u v : PreTangentRay X x) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hu : c * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u)
    (hv : c * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v) :
    preTangentDist u v =
      sSup ((fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ) ''
        Ioc (0 : ℝ) c) := by
  rw [preTangentDist_def]
  set f : ℝ → ℝ := fun θ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ
  set A : Set ℝ := {θ ∈ Ioc (0 : ℝ) 1 |
    θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
    θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v}
  have hsub : Ioc (0 : ℝ) c ⊆ A := fun θ hθ ↦
    ⟨⟨hθ.1, hθ.2.trans hc1⟩,
      (mul_le_mul_of_nonneg_right hθ.2 (preTangentRayRad u).coe_nonneg).trans hu,
      (mul_le_mul_of_nonneg_right hθ.2 (preTangentRayRad v).coe_nonneg).trans hv⟩
  have hne_c : (f '' Ioc (0 : ℝ) c).Nonempty := ⟨f c, c, ⟨hc, le_rfl⟩, rfl⟩
  have hbdd_A : BddAbove (f '' A) := preTangentDist_bddAbove u v
  have hbdd_c : BddAbove (f '' Ioc (0 : ℝ) c) := hbdd_A.mono (image_mono hsub)
  refine le_antisymm ?_ (csSup_le_csSup hbdd_A hne_c (image_mono hsub))
  refine csSup_le (hne_c.mono (image_mono hsub)) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  rcases le_or_gt θ c with hθc | hcθ
  · exact le_csSup hbdd_c ⟨θ, ⟨hθ.1.1, hθc⟩, rfl⟩
  · exact (antitoneOn_preTangentDist_ratio u v ⟨hc, hu, hv⟩ ⟨hθ.1.1, hθ.2.1, hθ.2.2⟩ hcθ.le).trans
      (le_csSup hbdd_c ⟨c, ⟨hc, le_rfl⟩, rfl⟩)

/-- **Small-scale convergence**: in a Busemann concave space,
$d(u(\theta), v(\theta)) / \theta \to \mathrm{preTangentDist}(u, v)$ as $\theta \to 0^+$. -/
theorem tendsto_preTangentDist_ratio (u v : PreTangentRay X x) :
    Tendsto (fun θ : ℝ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ) (𝓝[>] 0)
      (𝓝 (preTangentDist u v)) := by
  obtain ⟨c, hc0, hc1, hcu, hcv⟩ := preTangentDist_domain_exists_cutoff u v
  rw [preTangentDist_eq_cutoff u v hc0 hc1 hcu hcv]
  set f : ℝ → ℝ := fun θ ↦ dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ
  have hne : (f '' Ioc (0 : ℝ) c).Nonempty := ⟨f c, c, ⟨hc0, le_rfl⟩, rfl⟩
  have hbdd : BddAbove (f '' Ioc (0 : ℝ) c) := by
    refine ⟨(preTangentRayRad u : ℝ) + (preTangentRayRad v : ℝ), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact preTangentDist_ratio_le_add_rad hθ.1
      ((mul_le_mul_of_nonneg_right hθ.2 (preTangentRayRad u).coe_nonneg).trans hcu)
      ((mul_le_mul_of_nonneg_right hθ.2 (preTangentRayRad v).coe_nonneg).trans hcv)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hθ₀.1) Ioo_subset_Ioc_self] with θ hθ
    have hθ_dom : θ ∈ {t : ℝ | 0 < t ∧
        t * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
        t * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v} :=
      ⟨hθ.1,
        (mul_le_mul_of_nonneg_right (hθ.2.trans hθ₀.2) (preTangentRayRad u).coe_nonneg).trans hcu,
        (mul_le_mul_of_nonneg_right (hθ.2.trans hθ₀.2) (preTangentRayRad v).coe_nonneg).trans hcv⟩
    have hθ₀_dom : θ₀ ∈ {t : ℝ | 0 < t ∧
        t * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u ∧
        t * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v} :=
      ⟨hθ₀.1, (mul_le_mul_of_nonneg_right hθ₀.2 (preTangentRayRad u).coe_nonneg).trans hcu,
        (mul_le_mul_of_nonneg_right hθ₀.2 (preTangentRayRad v).coe_nonneg).trans hcv⟩
    exact hlt.trans_le (antitoneOn_preTangentDist_ratio u v hθ_dom hθ₀_dom hθ.2)
  · filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hc0) Ioo_subset_Ioc_self] with θ hθ
    exact (le_csSup hbdd ⟨θ, hθ, rfl⟩).trans_lt hb

/-- Monotone lower bound: for any admissible $\theta > 0$,
$d(u(\theta), v(\theta)) / \theta \le \mathrm{preTangentDist}(u, v)$. -/
theorem preTangentDist_ratio_le (u v : PreTangentRay X x) {θ : ℝ} (hθ : 0 < θ)
    (hu : θ * (preTangentRayRad u : ℝ) ≤ preTangentRayLen u)
    (hv : θ * (preTangentRayRad v : ℝ) ≤ preTangentRayLen v) :
    dist (preTangentRayEval u θ) (preTangentRayEval v θ) / θ ≤ preTangentDist u v := by
  refine ge_of_tendsto (tendsto_preTangentDist_ratio u v) ?_
  filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hθ) Ioo_subset_Ioc_self] with t ht
  exact antitoneOn_preTangentDist_ratio u v
    ⟨ht.1, (mul_le_mul_of_nonneg_right ht.2 (preTangentRayRad u).coe_nonneg).trans hu,
      (mul_le_mul_of_nonneg_right ht.2 (preTangentRayRad v).coe_nonneg).trans hv⟩
    ⟨hθ, hu, hv⟩ ht.2

/-- Triangle inequality for `Metric.preTangentDist` on Busemann concave spaces. -/
theorem preTangentDist_triangle (u v w : PreTangentRay X x) :
    preTangentDist u w ≤ preTangentDist u v + preTangentDist v w := by
  refine le_of_tendsto_of_tendsto (tendsto_preTangentDist_ratio u w)
    ((tendsto_preTangentDist_ratio u v).add (tendsto_preTangentDist_ratio v w)) ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hθ.le

/-- Positive homogeneity of `Metric.preTangentDist` under `Metric.preTangentRayScale`. -/
theorem preTangentDist_scale (c : ℝ≥0) (u v : PreTangentRay X x) :
    preTangentDist (preTangentRayScale c u) (preTangentRayScale c v) =
      (c : ℝ) * preTangentDist u v := by
  rcases eq_or_ne c 0 with rfl | hc_ne
  · simp only [NNReal.coe_zero, zero_mul]
    exact le_antisymm
      (by simpa using preTangentDist_le_add_rad (preTangentRayScale 0 u) (preTangentRayScale 0 v))
      (preTangentDist_nonneg _ _)
  · have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc_ne)
    have hmul : Tendsto (fun θ : ℝ ↦ θ * (c : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa only [zero_mul] using
            (Continuous.tendsto (f := fun θ : ℝ ↦ θ * (c : ℝ)) (by fun_prop) 0).mono_left
              nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with θ hθ; exact mul_pos hθ hc_pos⟩
    have h2 := ((tendsto_preTangentDist_ratio u v).comp hmul).const_mul (c : ℝ)
    have h3 : Tendsto (fun θ : ℝ ↦
        dist (preTangentRayEval (preTangentRayScale c u) θ)
          (preTangentRayEval (preTangentRayScale c v) θ) / θ)
        (𝓝[>] 0) (𝓝 ((c : ℝ) * preTangentDist u v)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      simp only [Function.comp_apply, preTangentRayEval_scale]
      field_simp [hc_pos.ne', hθ.ne']
    exact tendsto_nhds_unique (tendsto_preTangentDist_ratio _ _) h3

/-- Pseudometric space instance on `Metric.PreTangentRay X x` in a Busemann concave space. -/
noncomputable instance PreTangentRay.instPseudoMetricSpace :
    PseudoMetricSpace (PreTangentRay X x) where
  dist := preTangentDist
  dist_self := preTangentDist_self
  dist_comm := preTangentDist_comm
  dist_triangle := preTangentDist_triangle

lemma PreTangentRay.dist_def (u v : PreTangentRay X x) : dist u v = preTangentDist u v := rfl

@[simp, grind =]
lemma PreTangentRay.dist_apex_left (u : PreTangentRay X x) :
    dist (.apex : PreTangentRay X x) u = (preTangentRayRad u : ℝ) :=
  preTangentDist_apex_left u

@[simp, grind =]
lemma PreTangentRay.dist_apex_right (u : PreTangentRay X x) :
    dist u (.apex : PreTangentRay X x) = (preTangentRayRad u : ℝ) :=
  preTangentDist_apex_right u

@[simp, grind =]
lemma PreTangentRay.dist_scale (c : ℝ≥0) (u v : PreTangentRay X x) :
    dist (preTangentRayScale c u) (preTangentRayScale c v) = (c : ℝ) * dist u v :=
  preTangentDist_scale c u v

/-- **Euclidean law of cosines on pre-tangent rays**: for unit-speed geodesic
germs $\xi, \eta$ based at $x$ and positive radii $t, s > 0$,
$d((\xi, t), (\eta, s))^2 = t^2 + s^2 - 2 t s \cos \angle_x(\xi(t), \eta(s))$. -/
theorem PreTangentRay.dist_ray_sq_eq (ξ η : UnitGeodesicGerm X x) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    dist (PreTangentRay.ray ξ ⟨t, ht.le⟩) (PreTangentRay.ray η ⟨s, hs.le⟩) ^ 2 =
      t ^ 2 + s ^ 2 - 2 * t * s * Real.cos (fixedScaleAngle x ξ η t s) := by
  let rt : ℝ≥0 := ⟨t, ht.le⟩
  let rs : ℝ≥0 := ⟨s, hs.le⟩
  have hlim_lhs : Tendsto (fun θ : ℝ ↦ (dist (ξ (θ * t)) (η (θ * s)) / θ) ^ 2) (𝓝[>] 0)
      (𝓝 (dist (PreTangentRay.ray ξ rt) (PreTangentRay.ray η rs) ^ 2)) :=
    (tendsto_preTangentDist_ratio (.ray ξ rt) (.ray η rs)).pow 2
  have hlim_rhs : Tendsto (fun θ : ℝ ↦
      t ^ 2 + s ^ 2 - 2 * t * s * Real.cos (comparisonAngle x (ξ (θ * t)) (η (θ * s))))
      (𝓝[>] 0)
      (𝓝 (t ^ 2 + s ^ 2 - 2 * t * s * Real.cos (fixedScaleAngle x ξ η t s))) :=
    tendsto_const_nhds.sub
      (((Real.continuous_cos.tendsto _).comp
        (tendsto_comparisonAngle_fixedScaleAngle ξ η ht hs)).const_mul (2 * t * s))
  have hc_pos : 0 < min (ξ.len / t) (η.len / s) :=
    lt_min (div_pos ξ.len_pos ht) (div_pos η.len_pos hs)
  have hcongr : (fun θ : ℝ ↦ (dist (ξ (θ * t)) (η (θ * s)) / θ) ^ 2) =ᶠ[𝓝[>] 0]
      (fun θ : ℝ ↦
        t ^ 2 + s ^ 2 - 2 * t * s * Real.cos (comparisonAngle x (ξ (θ * t)) (η (θ * s)))) := by
    filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hc_pos) Ioo_subset_Ioc_self] with θ hθ
    have hθt : θ * t ≤ ξ.len :=
      (mul_le_mul_of_nonneg_right (hθ.2.trans (min_le_left _ _)) ht.le).trans
        (div_mul_cancel₀ _ ht.ne').le
    have hθs : θ * s ≤ η.len :=
      (mul_le_mul_of_nonneg_right (hθ.2.trans (min_le_right _ _)) hs.le).trans
        (div_mul_cancel₀ _ hs.ne').le
    have hlaw := dist_sq_eq_of_comparisonAngle x (ξ (θ * t)) (η (θ * s))
    rw [ξ.dist_zero_apply ⟨mul_nonneg hθ.1.le ht.le, hθt⟩,
      η.dist_zero_apply ⟨mul_nonneg hθ.1.le hs.le, hθs⟩] at hlaw
    rw [div_pow, hlaw]
    have hθne : θ ≠ 0 := hθ.1.ne'
    field_simp
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hcongr.symm)

end PreTangentRayConcave

/-! ### 2. Pre-Tangent Cone and Tangent Cone -/

/-- The pre-tangent cone $\hat{T}_x X$ at $x$ in a Busemann concave space, defined as the metric
separation quotient of `Metric.PreTangentRay X x`. -/
def BusemannPreTangentCone (X : Type*) [PseudoMetricSpace X] [IsBusemannConcaveSpace X] (x : X) :
    Type _ :=
  SeparationQuotient (PreTangentRay X x)

namespace BusemannPreTangentCone

/-- The apex $o$ of `Metric.BusemannPreTangentCone X x`. -/
noncomputable def apex (X : Type*) [PseudoMetricSpace X] [IsBusemannConcaveSpace X] (x : X) :
    BusemannPreTangentCone X x :=
  SeparationQuotient.mk .apex

section Basic

variable {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X] {x : X}

/-- Canonical metric space instance on `Metric.BusemannPreTangentCone X x`. -/
noncomputable instance instMetricSpace : MetricSpace (BusemannPreTangentCone X x) :=
  SeparationQuotient.instMetricSpace

/-- Quotient projection `PreTangentRay X x → BusemannPreTangentCone X x`. -/
noncomputable def mk (u : PreTangentRay X x) : BusemannPreTangentCone X x :=
  SeparationQuotient.mk u

lemma mk_def (u : PreTangentRay X x) : mk u = SeparationQuotient.mk u := rfl

lemma mk_surjective : Function.Surjective (mk (X := X) (x := x)) :=
  SeparationQuotient.surjective_mk

@[simp, grind =]
lemma dist_mk (u v : PreTangentRay X x) : dist (mk u) (mk v) = dist u v := rfl

lemma apex_def : apex X x = mk .apex := rfl

noncomputable instance instInhabited : Inhabited (BusemannPreTangentCone X x) := ⟨apex X x⟩

/-- Ray point $(\gamma, r)$ in `Metric.BusemannPreTangentCone X x`. -/
noncomputable def ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) : BusemannPreTangentCone X x :=
  mk (.ray γ r)

lemma ray_def (γ : UnitGeodesicGerm X x) (r : ℝ≥0) : ray γ r = mk (.ray γ r) := rfl

/-- Radial distance $|v|_x = d_x(v, o)$ on `Metric.BusemannPreTangentCone X x`. -/
noncomputable def rad (v : BusemannPreTangentCone X x) : ℝ := dist v (apex X x)

lemma rad_def (v : BusemannPreTangentCone X x) : rad v = dist v (apex X x) := rfl

@[simp, grind =]
lemma rad_apex : rad (apex X x) = 0 := dist_self _

@[simp, grind =]
lemma dist_ray_apex (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    dist (ray γ r) (apex X x) = (r : ℝ) :=
  PreTangentRay.dist_apex_right (.ray γ r)

@[simp, grind =]
lemma rad_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) : rad (ray γ r) = (r : ℝ) :=
  dist_ray_apex γ r

@[simp, grind =]
lemma ray_zero (γ : UnitGeodesicGerm X x) : ray γ 0 = apex X x :=
  eq_of_dist_eq_zero (by simp)

/-- Homogeneous radial scaling on `Metric.BusemannPreTangentCone X x`. -/
noncomputable def coneScale (c : ℝ≥0) :
    BusemannPreTangentCone X x → BusemannPreTangentCone X x :=
  SeparationQuotient.lift (fun u ↦ mk (preTangentRayScale c u)) fun u v huv ↦ by
    apply SeparationQuotient.mk_eq_mk.2
    rw [Metric.inseparable_iff] at huv ⊢
    rw [PreTangentRay.dist_scale, huv, mul_zero]

@[simp, grind =]
lemma coneScale_mk (c : ℝ≥0) (u : PreTangentRay X x) :
    coneScale c (mk u) = mk (preTangentRayScale c u) := rfl

@[simp, grind =]
lemma coneScale_apex (c : ℝ≥0) : coneScale c (apex X x) = apex X x := rfl

@[simp, grind =]
lemma coneScale_ray (c : ℝ≥0) (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    coneScale c (ray γ r) = ray γ (c * r) := rfl

@[simp, grind =]
lemma dist_coneScale (c : ℝ≥0) (u v : BusemannPreTangentCone X x) :
    dist (coneScale c u) (coneScale c v) = (c : ℝ) * dist u v := by
  obtain ⟨u, rfl⟩ := mk_surjective u
  obtain ⟨v, rfl⟩ := mk_surjective v
  exact PreTangentRay.dist_scale c u v

lemma lipschitzWith_coneScale (c : ℝ≥0) :
    LipschitzWith c (coneScale (X := X) (x := x) c) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ (dist_coneScale c u v).le

@[simp]
lemma coneScale_one (u : BusemannPreTangentCone X x) : coneScale 1 u = u := by
  obtain ⟨u, rfl⟩ := mk_surjective u
  rw [coneScale_mk, preTangentRayScale_one]

@[simp]
lemma coneScale_zero (u : BusemannPreTangentCone X x) : coneScale 0 u = apex X x := by
  apply eq_of_dist_eq_zero
  rw [← coneScale_apex 0, dist_coneScale, NNReal.coe_zero, zero_mul]

lemma coneScale_mul (c₁ c₂ : ℝ≥0) (u : BusemannPreTangentCone X x) :
    coneScale c₁ (coneScale c₂ u) = coneScale (c₁ * c₂) u := by
  obtain ⟨u, rfl⟩ := mk_surjective u
  simp [preTangentRayScale_mul]

end Basic

end BusemannPreTangentCone

/-- The tangent cone $T_x X$ at $x$ in a Busemann concave space, defined as the metric completion
of the pre-tangent cone `Metric.BusemannPreTangentCone X x`. -/
abbrev BusemannTangentCone (X : Type*) [PseudoMetricSpace X] [IsBusemannConcaveSpace X] (x : X) :
    Type _ :=
  UniformSpace.Completion (BusemannPreTangentCone X x)

namespace BusemannTangentCone

/-- The apex $o$ of `Metric.BusemannTangentCone X x`. -/
noncomputable def apex (X : Type*) [PseudoMetricSpace X] [IsBusemannConcaveSpace X] (x : X) :
    BusemannTangentCone X x :=
  UniformSpace.Completion.coe' (BusemannPreTangentCone.apex X x)

section Basic

variable {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X] {x : X}

/-- Canonical isometric embedding $\hat{T}_x X \to T_x X$. -/
noncomputable def coe : BusemannPreTangentCone X x → BusemannTangentCone X x :=
  UniformSpace.Completion.coe'

lemma coe_isometry : Isometry (coe (X := X) (x := x)) :=
  UniformSpace.Completion.coe_isometry

@[simp, grind =]
lemma dist_coe (u v : BusemannPreTangentCone X x) : dist (coe u) (coe v) = dist u v :=
  coe_isometry.dist_eq u v

lemma denseRange_coe : DenseRange (coe (X := X) (x := x)) :=
  UniformSpace.Completion.denseRange_coe

lemma apex_def : apex X x = coe (BusemannPreTangentCone.apex X x) := rfl

noncomputable instance instInhabited : Inhabited (BusemannTangentCone X x) := ⟨apex X x⟩

/-- Ray point $(\gamma, r)$ in `Metric.BusemannTangentCone X x`. -/
noncomputable def ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) : BusemannTangentCone X x :=
  coe (BusemannPreTangentCone.ray γ r)

lemma ray_def (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    ray γ r = coe (BusemannPreTangentCone.ray γ r) := rfl

/-- Radial distance $|v|_x = d_x(v, o)$ from the apex in `Metric.BusemannTangentCone X x`. -/
noncomputable def rad (v : BusemannTangentCone X x) : ℝ := dist v (apex X x)

lemma rad_def (v : BusemannTangentCone X x) : rad v = dist v (apex X x) := rfl

@[simp, grind =]
lemma rad_apex : rad (apex X x) = 0 := dist_self _

@[simp, grind =]
lemma dist_ray_apex (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    dist (ray γ r) (apex X x) = (r : ℝ) := by
  rw [ray_def, apex_def, dist_coe, BusemannPreTangentCone.dist_ray_apex]

@[simp, grind =]
lemma rad_ray (γ : UnitGeodesicGerm X x) (r : ℝ≥0) : rad (ray γ r) = (r : ℝ) :=
  dist_ray_apex γ r

@[simp, grind =]
lemma ray_zero (γ : UnitGeodesicGerm X x) : ray γ 0 = apex X x := by
  rw [ray_def, BusemannPreTangentCone.ray_zero, apex_def]

@[simp, grind =]
lemma dist_ray_ray (ξ η : UnitGeodesicGerm X x) (r s : ℝ≥0) :
    dist (ray ξ r) (ray η s) = preTangentDist (.ray ξ r) (.ray η s) := by
  rw [ray_def, ray_def, dist_coe, BusemannPreTangentCone.ray_def, BusemannPreTangentCone.ray_def,
    BusemannPreTangentCone.dist_mk, PreTangentRay.dist_def]

/-- Euclidean law of cosines for ray points in `Metric.BusemannTangentCone X x`. -/
theorem dist_ray_sq_eq (ξ η : UnitGeodesicGerm X x) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    dist (ray ξ ⟨t, ht.le⟩) (ray η ⟨s, hs.le⟩) ^ 2 =
      t ^ 2 + s ^ 2 - 2 * t * s * Real.cos (fixedScaleAngle x ξ η t s) := by
  let rt : ℝ≥0 := ⟨t, ht.le⟩
  let rs : ℝ≥0 := ⟨s, hs.le⟩
  change dist (ray ξ rt) (ray η rs) ^ 2 = _
  rw [ray_def, ray_def, dist_coe]
  exact PreTangentRay.dist_ray_sq_eq ξ η ht hs

/-- Homogeneous radial scaling on `Metric.BusemannTangentCone X x`, extending
`Metric.BusemannPreTangentCone.coneScale` by uniform continuity. -/
noncomputable def coneScale (c : ℝ≥0) :
    BusemannTangentCone X x → BusemannTangentCone X x :=
  UniformSpace.Completion.map (BusemannPreTangentCone.coneScale c)

@[simp, grind =]
lemma coneScale_coe (c : ℝ≥0) (u : BusemannPreTangentCone X x) :
    coneScale c (coe u) = coe (BusemannPreTangentCone.coneScale c u) :=
  UniformSpace.Completion.map_coe
    (BusemannPreTangentCone.lipschitzWith_coneScale c).uniformContinuous u

@[simp, grind =]
lemma coneScale_apex (c : ℝ≥0) : coneScale c (apex X x) = apex X x := by
  rw [apex_def, coneScale_coe, BusemannPreTangentCone.coneScale_apex]

@[simp, grind =]
lemma coneScale_ray (c : ℝ≥0) (γ : UnitGeodesicGerm X x) (r : ℝ≥0) :
    coneScale c (ray γ r) = ray γ (c * r) := by
  rw [ray_def, coneScale_coe, BusemannPreTangentCone.coneScale_ray, ← ray_def]

lemma continuous_coneScale (c : ℝ≥0) : Continuous (coneScale (X := X) (x := x) c) :=
  UniformSpace.Completion.continuous_map

/-- Distance scaling law $d_x(c \cdot u, c \cdot v) = c \cdot d_x(u, v)$ on
`Metric.BusemannTangentCone X x`. -/
@[simp, grind =]
theorem dist_coneScale (c : ℝ≥0) (u v : BusemannTangentCone X x) :
    dist (coneScale c u) (coneScale c v) = (c : ℝ) * dist u v := by
  refine UniformSpace.Completion.induction_on₂ u v ?_ fun a b ↦ ?_
  · exact isClosed_eq
      (((continuous_coneScale c).comp continuous_fst).dist
        ((continuous_coneScale c).comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  · change dist (coneScale c (coe a)) (coneScale c (coe b)) = (c : ℝ) * dist (coe a) (coe b)
    rw [coneScale_coe, coneScale_coe, dist_coe, dist_coe, BusemannPreTangentCone.dist_coneScale]

@[simp, grind =]
lemma rad_coneScale (c : ℝ≥0) (u : BusemannTangentCone X x) :
    rad (coneScale c u) = (c : ℝ) * rad u := by
  rw [rad_def, rad_def, ← coneScale_apex c, dist_coneScale, coneScale_apex]

@[simp]
lemma coneScale_one (u : BusemannTangentCone X x) : coneScale 1 u = u := by
  refine UniformSpace.Completion.induction_on u ?_ fun a ↦ ?_
  · exact isClosed_eq (continuous_coneScale 1) continuous_id
  · change coneScale 1 (coe a) = coe a
    rw [coneScale_coe, BusemannPreTangentCone.coneScale_one]

@[simp]
lemma coneScale_zero (u : BusemannTangentCone X x) : coneScale 0 u = apex X x := by
  apply eq_of_dist_eq_zero
  rw [← coneScale_apex 0, dist_coneScale, NNReal.coe_zero, zero_mul]

lemma coneScale_mul (c₁ c₂ : ℝ≥0) (u : BusemannTangentCone X x) :
    coneScale c₁ (coneScale c₂ u) = coneScale (c₁ * c₂) u := by
  refine UniformSpace.Completion.induction_on u ?_ fun a ↦ ?_
  · exact isClosed_eq ((continuous_coneScale c₁).comp (continuous_coneScale c₂))
      (continuous_coneScale (c₁ * c₂))
  · change coneScale c₁ (coneScale c₂ (coe a)) = coneScale (c₁ * c₂) (coe a)
    rw [coneScale_coe, coneScale_coe, coneScale_coe, BusemannPreTangentCone.coneScale_mul]

end Basic

end BusemannTangentCone

/-! ### 3. Space of Directions with Common Length $\Sigma_x^l X$ -/

/-- The space of directions at $x$ with common length $l$,
$\Sigma_x^l X := \{ v \in T_x X \mid d_x(v, o) = l \}$. -/
def BusemannDirections (X : Type*) [PseudoMetricSpace X] [IsBusemannConcaveSpace X]
    (x : X) (l : ℝ) : Type _ :=
  {v : BusemannTangentCone X x // dist v (BusemannTangentCone.apex X x) = l}

namespace BusemannDirections

variable {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X] {x : X} {l : ℝ}

/-- Metric space structure on `Metric.BusemannDirections X x l` inherited as a subspace of
`Metric.BusemannTangentCone X x`. -/
noncomputable instance instMetricSpace : MetricSpace (BusemannDirections X x l) :=
  Subtype.metricSpace

@[ext]
lemma ext {u v : BusemannDirections X x l} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- Construct a direction in $\Sigma_x^l X$ from a unit-speed geodesic germ $\gamma$ based at $x$
and $0 \le l$. -/
noncomputable def ofGerm (γ : UnitGeodesicGerm X x) (hl : 0 ≤ l) : BusemannDirections X x l :=
  ⟨BusemannTangentCone.ray γ ⟨l, hl⟩, BusemannTangentCone.dist_ray_apex γ ⟨l, hl⟩⟩

@[simp, grind =]
lemma ofGerm_val (γ : UnitGeodesicGerm X x) (hl : 0 ≤ l) :
    (ofGerm γ hl).1 = BusemannTangentCone.ray γ ⟨l, hl⟩ := rfl

lemma dist_le_two_mul (u v : BusemannDirections X x l) : dist u.1 v.1 ≤ 2 * l := by
  have h := dist_triangle_right u.1 v.1 (BusemannTangentCone.apex X x)
  rw [u.2, v.2] at h; linarith

end BusemannDirections

/-- The angle quasi-metric on $\Sigma_x^l X$:
$\angle_x(v, w) := \arccos\bigl((2 l^2 - d_x(v, w)^2) / (2 l^2)\bigr)$. -/
noncomputable def directionAngle {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X]
    {x : X} {l : ℝ} (v w : BusemannDirections X x l) : ℝ :=
  Real.arccos ((2 * l ^ 2 - dist v.1 w.1 ^ 2) / (2 * l ^ 2))

section DirectionAngle

variable {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X] {x : X} {l : ℝ}

lemma directionAngle_def (v w : BusemannDirections X x l) :
    directionAngle v w = Real.arccos ((2 * l ^ 2 - dist v.1 w.1 ^ 2) / (2 * l ^ 2)) := rfl

private lemma directionAngle_arg_mem_Icc (hl : 0 < l) (v w : BusemannDirections X x l) :
    (2 * l ^ 2 - dist v.1 w.1 ^ 2) / (2 * l ^ 2) ∈ Icc (-1 : ℝ) 1 := by
  have h2l : 0 < 2 * l ^ 2 := by positivity
  have hd_nn : 0 ≤ dist v.1 w.1 := dist_nonneg
  have hd_le : dist v.1 w.1 ≤ 2 * l := BusemannDirections.dist_le_two_mul v w
  have hd_sq : dist v.1 w.1 ^ 2 ≤ 4 * l ^ 2 := by nlinarith
  exact ⟨(le_div_iff₀ h2l).2 (by nlinarith), (div_le_iff₀ h2l).2 (by nlinarith)⟩

@[simp, grind =]
lemma directionAngle_self (hl : 0 < l) (v : BusemannDirections X x l) :
    directionAngle v v = 0 := by
  have h2l : 2 * l ^ 2 ≠ 0 := by positivity
  rw [directionAngle_def, dist_self, zero_pow two_ne_zero, sub_zero, div_self h2l, Real.arccos_one]

lemma directionAngle_comm (v w : BusemannDirections X x l) :
    directionAngle v w = directionAngle w v := by
  rw [directionAngle_def, directionAngle_def, dist_comm]

lemma directionAngle_mem_Icc (v w : BusemannDirections X x l) :
    directionAngle v w ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma cos_directionAngle (hl : 0 < l) (v w : BusemannDirections X x l) :
    Real.cos (directionAngle v w) = (2 * l ^ 2 - dist v.1 w.1 ^ 2) / (2 * l ^ 2) :=
  Real.cos_arccos (directionAngle_arg_mem_Icc hl v w).1 (directionAngle_arg_mem_Icc hl v w).2

/-- Chord identity on $\Sigma_x^l X$: $d_x(v, w) = 2 l \sin(\angle_x(v, w) / 2)$ for $l > 0$. -/
theorem dist_eq_two_mul_sin_half_directionAngle (hl : 0 < l) (v w : BusemannDirections X x l) :
    dist v.1 w.1 = 2 * l * Real.sin (directionAngle v w / 2) := by
  have hmem := directionAngle_mem_Icc v w
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hsin_nn : 0 ≤ Real.sin (directionAngle v w / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmem.1]) (by linarith [hmem.2])
  have hcos_half : Real.cos (directionAngle v w) =
      1 - 2 * Real.sin (directionAngle v w / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (directionAngle v w / 2)
    have h2 := Real.sin_sq_add_cos_sq (directionAngle v w / 2)
    rw [show 2 * (directionAngle v w / 2) = directionAngle v w by ring] at h1
    linarith
  have h2l : (2 * l ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq : dist v.1 w.1 ^ 2 = (2 * l * Real.sin (directionAngle v w / 2)) ^ 2 := by
    have heq := hcos_half.symm.trans (cos_directionAngle hl v w)
    have heq2 : (1 - 2 * Real.sin (directionAngle v w / 2) ^ 2) * (2 * l ^ 2) =
        2 * l ^ 2 - dist v.1 w.1 ^ 2 := by rw [heq, div_mul_cancel₀ _ h2l]
    nlinarith
  have hrhs_nn : 0 ≤ 2 * l * Real.sin (directionAngle v w / 2) := by positivity
  nlinarith [dist_nonneg (x := v.1) (y := w.1)]

/-- Definiteness of `Metric.directionAngle` on $\Sigma_x^l X$ for $l > 0$. -/
@[simp, grind =]
theorem directionAngle_eq_zero_iff (hl : 0 < l) (v w : BusemannDirections X x l) :
    directionAngle v w = 0 ↔ v = w := by
  constructor
  · intro h
    have hd := dist_eq_two_mul_sin_half_directionAngle hl v w
    rw [h, zero_div, Real.sin_zero, mul_zero] at hd
    exact BusemannDirections.ext (eq_of_dist_eq_zero hd)
  · rintro rfl; exact directionAngle_self hl v

/-- Agreement of `Metric.directionAngle` on ray directions with `Metric.fixedScaleAngle`. -/
theorem directionAngle_ray_eq_fixedScaleAngle (hl : 0 < l) (ξ η : UnitGeodesicGerm X x) :
    directionAngle (BusemannDirections.ofGerm ξ hl.le) (BusemannDirections.ofGerm η hl.le) =
      fixedScaleAngle x ξ η l l := by
  have hlaw := BusemannTangentCone.dist_ray_sq_eq ξ η hl hl
  have h2l : (2 * l ^ 2 : ℝ) ≠ 0 := by positivity
  rw [directionAngle_def, BusemannDirections.ofGerm_val, BusemannDirections.ofGerm_val, hlaw]
  have hsimp : (2 * l ^ 2 - (l ^ 2 + l ^ 2 - 2 * l * l * Real.cos (fixedScaleAngle x ξ η l l))) /
      (2 * l ^ 2) = Real.cos (fixedScaleAngle x ξ η l l) := by field_simp; ring
  rw [hsimp]
  have hmem := fixedScaleAngle_mem_Icc x ξ η hl hl
  exact Real.arccos_cos hmem.1 hmem.2

/-- Positive scale invariance of `Metric.directionAngle` on ray directions. -/
theorem directionAngle_ray_smul {lam : ℝ} (hlam : 0 < lam) (hl : 0 < l)
    (ξ η : UnitGeodesicGerm X x) :
    directionAngle (BusemannDirections.ofGerm ξ (mul_pos hlam hl).le)
        (BusemannDirections.ofGerm η (mul_pos hlam hl).le) =
      directionAngle (BusemannDirections.ofGerm ξ hl.le) (BusemannDirections.ofGerm η hl.le) := by
  rw [directionAngle_ray_eq_fixedScaleAngle (mul_pos hlam hl),
    directionAngle_ray_eq_fixedScaleAngle hl, fixedScaleAngle_smul ξ η hlam hl hl]

/-- **Relaxed triangle inequality** on $\Sigma_x^l X$:
$\angle_x(u, v) \le 2 (\angle_x(u, w) + \angle_x(w, v))$ for $l > 0$. -/
theorem directionAngle_triangle_relaxed (hl : 0 < l) (u v w : BusemannDirections X x l) :
    directionAngle u v ≤ 2 * (directionAngle u w + directionAngle w v) := by
  have hmem_uv := directionAngle_mem_Icc u v
  have hmem_uw := directionAngle_mem_Icc u w
  have hmem_wv := directionAngle_mem_Icc w v
  have htri : dist u.1 v.1 ≤ dist u.1 w.1 + dist w.1 v.1 := dist_triangle u.1 w.1 v.1
  rw [dist_eq_two_mul_sin_half_directionAngle hl u v,
    dist_eq_two_mul_sin_half_directionAngle hl u w,
    dist_eq_two_mul_sin_half_directionAngle hl w v] at htri
  have hsin_tri : Real.sin (directionAngle u v / 2) ≤
      Real.sin (directionAngle u w / 2) + Real.sin (directionAngle w v / 2) := by nlinarith
  have hlo : 2 / Real.pi * (directionAngle u v / 2) ≤ Real.sin (directionAngle u v / 2) :=
    Real.mul_le_sin (by linarith [hmem_uv.1]) (by linarith [hmem_uv.2])
  have hhi1 : Real.sin (directionAngle u w / 2) ≤ directionAngle u w / 2 :=
    Real.sin_le (by linarith [hmem_uw.1])
  have hhi2 : Real.sin (directionAngle w v / 2) ≤ directionAngle w v / 2 :=
    Real.sin_le (by linarith [hmem_wv.1])
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hcomb : directionAngle u v / Real.pi ≤ (directionAngle u w + directionAngle w v) / 2 := by
    have : 2 / Real.pi * (directionAngle u v / 2) = directionAngle u v / Real.pi := by ring
    linarith
  have hmul : directionAngle u v ≤ (Real.pi / 2) * (directionAngle u w + directionAngle w v) := by
    have h1 := (div_le_iff₀ hpi0).1 hcomb; linarith
  have hsum_nn : 0 ≤ directionAngle u w + directionAngle w v := add_nonneg hmem_uw.1 hmem_wv.1
  nlinarith

/-- Density of pre-tangent ray directions in $\Sigma_x^l X$ with respect to the tangent cone
metric. -/
theorem BusemannDirections.exists_ray_dist_lt (hl : 0 < l) (v : BusemannDirections X x l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : UnitGeodesicGerm X x, dist (BusemannDirections.ofGerm γ hl.le).1 v.1 < ε := by
  set δ : ℝ := min (l / 2) (ε / 3)
  have hδ0 : 0 < δ := lt_min (half_pos hl) (by positivity)
  have hδl : δ ≤ l / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 3 := min_le_right _ _
  obtain ⟨q, hqv⟩ := Metric.mem_closure_range_iff.1 (BusemannTangentCone.denseRange_coe v.1) δ hδ0
  rw [dist_comm] at hqv
  obtain ⟨u, rfl⟩ := BusemannPreTangentCone.mk_surjective q
  have hrad_diff : |dist (BusemannTangentCone.coe (BusemannPreTangentCone.mk u))
      (BusemannTangentCone.apex X x) - l| < δ := by
    rw [← v.2]; exact (abs_dist_sub_le _ _ _).trans_lt hqv
  cases u with
  | apex =>
    change |dist (BusemannTangentCone.apex X x) (BusemannTangentCone.apex X x) - l| < δ at hrad_diff
    rw [dist_self, zero_sub, abs_neg, abs_of_pos hl] at hrad_diff
    linarith
  | ray γ r =>
    have hray_eq : BusemannTangentCone.coe (BusemannPreTangentCone.mk (.ray γ r)) =
        BusemannTangentCone.ray γ r := rfl
    rw [hray_eq] at hqv hrad_diff
    rw [BusemannTangentCone.dist_ray_apex γ r] at hrad_diff
    let rl : ℝ≥0 := ⟨l, hl.le⟩
    have hdist_same : dist (BusemannTangentCone.ray γ rl) (BusemannTangentCone.ray γ r) ≤
        |l - (r : ℝ)| := by
      rw [BusemannTangentCone.dist_ray_ray]
      obtain ⟨c, hc0, hc1, hcu, hcv⟩ :=
        preTangentDist_domain_exists_cutoff (.ray γ rl) (.ray γ r)
      rw [preTangentDist_eq_cutoff _ _ hc0 hc1 hcu hcv]
      refine csSup_le ⟨_, c, ⟨hc0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 : θ * l ∈ Icc (0 : ℝ) γ.len :=
        ⟨mul_nonneg hθ.1.le hl.le, (mul_le_mul_of_nonneg_right hθ.2 hl.le).trans hcu⟩
      have h2 : θ * (r : ℝ) ∈ Icc (0 : ℝ) γ.len :=
        ⟨mul_nonneg hθ.1.le r.coe_nonneg, (mul_le_mul_of_nonneg_right hθ.2 r.coe_nonneg).trans hcv⟩
      simp only [preTangentRayEval_ray]
      change dist (γ (θ * l)) (γ (θ * (r : ℝ))) / θ ≤ |l - (r : ℝ)|
      rw [γ.dist_apply h1 h2, ← mul_sub, abs_mul, abs_of_pos hθ.1,
        mul_div_cancel_left₀ _ hθ.1.ne']
    refine ⟨γ, ?_⟩
    have htri := dist_triangle (BusemannTangentCone.ray γ rl) (BusemannTangentCone.ray γ r) v.1
    have habs_symm : |l - (r : ℝ)| = |(r : ℝ) - l| := abs_sub_comm _ _
    change dist (BusemannTangentCone.ray γ rl) v.1 < ε
    linarith

/-- Density of pre-tangent ray directions in $\Sigma_x^l X$ with respect to the angle
quasi-metric `Metric.directionAngle`. -/
theorem BusemannDirections.exists_ray_directionAngle_lt (hl : 0 < l)
    (v : BusemannDirections X x l) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : UnitGeodesicGerm X x,
      directionAngle (BusemannDirections.ofGerm γ hl.le) v < ε := by
  have hδ : 0 < 2 * l * ε / Real.pi := by positivity
  obtain ⟨γ, hγ⟩ := BusemannDirections.exists_ray_dist_lt hl v hδ
  refine ⟨γ, ?_⟩
  set u := BusemannDirections.ofGerm γ hl.le
  have hd := dist_eq_two_mul_sin_half_directionAngle hl u v
  have hmem := directionAngle_mem_Icc u v
  have hlo : 2 / Real.pi * (directionAngle u v / 2) ≤ Real.sin (directionAngle u v / 2) :=
    Real.mul_le_sin (by linarith [hmem.1]) (by linarith [hmem.2])
  have hle : 2 * l * (directionAngle u v / Real.pi) ≤ dist u.1 v.1 := by
    rw [hd]
    have h1 : 2 / Real.pi * (directionAngle u v / 2) = directionAngle u v / Real.pi := by ring
    nlinarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h2l : 0 < 2 * l := by positivity
  have hlt : 2 * l * (directionAngle u v / Real.pi) < 2 * l * (ε / Real.pi) := by
    have : 2 * l * ε / Real.pi = 2 * l * (ε / Real.pi) := by ring
    linarith
  exact (div_lt_div_iff_of_pos_right hpi0).1 ((mul_lt_mul_iff_right₀ h2l).1 hlt)

end DirectionAngle

end Metric

end
