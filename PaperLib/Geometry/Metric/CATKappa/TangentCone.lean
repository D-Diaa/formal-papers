module

public import PaperLib.Geometry.Metric.CATKappa.SpaceOfDirections
public import PaperLib.Geometry.Metric.MetricCone
public import Mathlib.Topology.MetricSpace.Completion

import PaperLib.Geometry.Metric.HopfRinow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tangent Cones, Logarithmic Maps, and First Variation in $\mathrm{CAT}(\kappa)$ Spaces

This module develops the tangent cone $T_p X$, logarithmic map, and first variation formula in
$\mathrm{CAT}(\kappa)$ metric spaces for arbitrary curvature bounds $\kappa \in \mathbb{R}$:

1. **Pre-tangent cone and completed tangent cone**: `Metric.PreTangentCone` (the metric cone over
   `Metric.CATKappaSpaceOfDirections`), `Metric.TangentCone` (its metric completion), basepoint
   `zero`, radial `norm`, cosine-pairing `inner`, radial `smul`, Cauchy–Schwarz, and continuity
   of `inner`.
2. **The $\mathrm{CAT}(0)$ theorem for tangent cones**: `Metric.TangentCone.instCompleteSpace` and
   `Metric.TangentCone.instIsCATZeroSpace`.
3. **Logarithmic map and first variation formula**: `Metric.tangentLog`, `Metric.norm_tangentLog`,
   `Metric.inner_tangentLog`, `Metric.continuousOn_tangentLog`, and the first variation formula
   along geodesic segments (`Metric.tendsto_dist_sub_div_of_isGeodesicSegment`), together with
   nontrivial witnesses on $\mathbb{R}$ and $\mathbb{R}^2$.

## Main declarations

- `Metric.PreTangentCone`, `Metric.TangentCone`, `Metric.TangentCone.zero`,
  `Metric.TangentCone.norm`, `Metric.TangentCone.inner`, `Metric.TangentCone.smul`,
  `Metric.TangentCone.dist_smul`, `Metric.TangentCone.norm_smul`,
  `Metric.TangentCone.inner_smul_left`, `Metric.TangentCone.inner_smul_right`,
  `Metric.TangentCone.abs_inner_le_norm_mul_norm`, `Metric.TangentCone.continuous_inner`,
  `Metric.TangentCone.instCompleteSpace`, `Metric.TangentCone.instIsCATZeroSpace`.
- `Metric.tangentLog`, `Metric.norm_tangentLog`, `Metric.inner_tangentLog`,
  `Metric.continuousOn_tangentLog`, `Metric.tendsto_dist_sub_div_of_isGeodesicSegment`.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.1 and Chapter II.1–II.3.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Pre-Tangent Cone and Completed Tangent Cone -/

/-- The pre-tangent cone at $p$ in a $\mathrm{CAT}(\kappa)$ space, defined as the Euclidean
metric cone over `Metric.CATKappaSpaceOfDirections κ h p`. -/
abbrev PreTangentCone (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) (p : X) :=
  MetricCone (CATKappaSpaceOfDirections κ h p)

/-- The tangent cone $T_p X$ at a point $p$ of a $\mathrm{CAT}(\kappa)$ metric space, defined as
the metric completion of the pre-tangent cone `Metric.PreTangentCone κ h p`. -/
def TangentCone (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) (p : X) : Type _ :=
  UniformSpace.Completion (PreTangentCone κ h p)

namespace TangentCone

section ConeOperations

variable {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X} {p : X}

/-- Canonical metric space instance on `Metric.TangentCone κ h p`. -/
noncomputable instance instMetricSpace : MetricSpace (TangentCone κ h p) :=
  inferInstanceAs (MetricSpace (UniformSpace.Completion (PreTangentCone κ h p)))

/-- `Metric.TangentCone κ h p` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (TangentCone κ h p) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (PreTangentCone κ h p)))

/-- Canonical isometric embedding of `Metric.PreTangentCone κ h p` into `Metric.TangentCone`. -/
noncomputable def ofPre (u : PreTangentCone κ h p) : TangentCone κ h p :=
  (u : UniformSpace.Completion (PreTangentCone κ h p))

lemma ofPre_def (u : PreTangentCone κ h p) :
    ofPre u = (u : UniformSpace.Completion (PreTangentCone κ h p)) := rfl

/-- `Metric.TangentCone.ofPre` is an isometry. -/
theorem isometry_ofPre : Isometry (ofPre (κ := κ) (h := h) (p := p)) :=
  UniformSpace.Completion.coe_isometry

/-- `Metric.TangentCone.ofPre` preserves distances. -/
@[simp, grind =]
lemma dist_ofPre (u v : PreTangentCone κ h p) : dist (ofPre u) (ofPre v) = dist u v :=
  UniformSpace.Completion.dist_eq u v

/-- The image of `Metric.TangentCone.ofPre` is dense in `Metric.TangentCone κ h p`. -/
theorem denseRange_ofPre : DenseRange (ofPre (κ := κ) (h := h) (p := p)) :=
  UniformSpace.Completion.denseRange_coe

/-- Closed-predicate induction principle on `Metric.TangentCone`. -/
@[elab_as_elim]
lemma induction_on {P : TangentCone κ h p → Prop} (u : TangentCone κ h p)
    (hclosed : IsClosed {x : TangentCone κ h p | P x})
    (ih : ∀ a : PreTangentCone κ h p, P (ofPre a)) : P u :=
  UniformSpace.Completion.induction_on u hclosed ih

/-- Closed-predicate binary induction principle on `Metric.TangentCone`. -/
@[elab_as_elim]
lemma induction_on₂ {P : TangentCone κ h p → TangentCone κ h p → Prop}
    (u v : TangentCone κ h p)
    (hclosed : IsClosed {q : TangentCone κ h p × TangentCone κ h p | P q.1 q.2})
    (ih : ∀ a b : PreTangentCone κ h p, P (ofPre a) (ofPre b)) : P u v :=
  UniformSpace.Completion.induction_on₂ u v hclosed ih

/-- The cone vertex (zero vector) in `Metric.TangentCone κ h p`. -/
noncomputable def zero : TangentCone κ h p := ofPre (.vertex : PreTangentCone κ h p)

noncomputable instance instZero : Zero (TangentCone κ h p) := ⟨zero⟩

lemma zero_def : (0 : TangentCone κ h p) = zero := rfl

lemma ofPre_vertex : (ofPre (.vertex : PreTangentCone κ h p) : TangentCone κ h p) = 0 := rfl

instance instNonempty : Nonempty (TangentCone κ h p) := ⟨0⟩

/-- The cone norm $\|u\| = d(u, 0)$ on `Metric.TangentCone κ h p`. -/
noncomputable def norm (u : TangentCone κ h p) : ℝ := dist u 0

lemma norm_def (u : TangentCone κ h p) : u.norm = dist u 0 := rfl

@[simp, grind =]
lemma norm_zero : (0 : TangentCone κ h p).norm = 0 := dist_self 0

lemma norm_nonneg (u : TangentCone κ h p) : 0 ≤ u.norm := dist_nonneg

@[simp, grind =]
lemma norm_eq_zero_iff {u : TangentCone κ h p} : u.norm = 0 ↔ u = 0 := dist_eq_zero

@[simp, grind =]
lemma norm_ofPre (u : PreTangentCone κ h p) : (ofPre u).norm = u.rad := by
  rw [norm_def, zero_def, zero, dist_ofPre, MetricCone.dist_left_vertex]

lemma continuous_norm : Continuous (norm (κ := κ) (h := h) (p := p)) := by unfold norm; fun_prop

lemma abs_norm_sub_norm_le_dist (u v : TangentCone κ h p) : |u.norm - v.norm| ≤ dist u v :=
  abs_dist_sub_le u v 0

lemma dist_le_norm_add_norm (u v : TangentCone κ h p) : dist u v ≤ u.norm + v.norm := by
  simpa only [norm_def, dist_comm 0 v] using dist_triangle u 0 v

/-- The cosine pairing (inner product) $\langle u, v \rangle = (\|u\|^2 + \|v\|^2 - d(u, v)^2) / 2$
on `Metric.TangentCone κ h p`. -/
noncomputable def inner (u v : TangentCone κ h p) : ℝ :=
  (u.norm ^ 2 + v.norm ^ 2 - dist u v ^ 2) / 2

lemma inner_def (u v : TangentCone κ h p) :
    inner u v = (u.norm ^ 2 + v.norm ^ 2 - dist u v ^ 2) / 2 := rfl

lemma inner_comm (u v : TangentCone κ h p) : inner u v = inner v u := by
  simp only [inner_def, dist_comm, add_comm]

@[simp, grind =]
lemma inner_self (u : TangentCone κ h p) : inner u u = u.norm ^ 2 := by
  simp only [inner_def, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]; ring

@[simp, grind =]
lemma inner_zero_left (v : TangentCone κ h p) : inner 0 v = 0 := by
  rw [inner_def, norm_zero, norm_def, dist_comm 0 v]; ring

@[simp, grind =]
lemma inner_zero_right (u : TangentCone κ h p) : inner u 0 = 0 := by
  rw [inner_comm, inner_zero_left]

lemma inner_ofPre_ray (d₁ d₂ : CATKappaSpaceOfDirections κ h p) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    inner (ofPre (.ray d₁ r₁ h₁)) (ofPre (.ray d₂ r₂ h₂)) = r₁ * r₂ * Real.cos (dist d₁ d₂) := by
  have hrad : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle d₁ d₂) := by
    have hge : 0 ≤ (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (coneAngle d₁ d₂)) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.2 (Real.cos_le_one _)))
    linarith [show (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (coneAngle d₁ d₂)) =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle d₁ d₂) by ring]
  rw [inner_def, norm_ofPre, norm_ofPre, dist_ofPre, MetricCone.dist_ray_ray, MetricCone.rad_ray,
    MetricCone.rad_ray, Real.sq_sqrt hrad, coneAngle_def,
    min_eq_left (CATKappaSpaceOfDirections.dist_le_pi d₁ d₂)]
  ring

/-- Joint continuity of `Metric.TangentCone.inner` on `Metric.TangentCone` pairs. -/
theorem continuous_inner :
    Continuous (fun q : TangentCone κ h p × TangentCone κ h p ↦ inner q.1 q.2) := by
  unfold inner norm; fun_prop

/-- Cauchy–Schwarz inequality for the cosine pairing on `Metric.TangentCone κ h p`. -/
theorem abs_inner_le_norm_mul_norm (u v : TangentCone κ h p) : |inner u v| ≤ u.norm * v.norm := by
  have h1 : (u.norm - v.norm) ^ 2 ≤ dist u v ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le_dist u v) 2
  have h2 : dist u v ^ 2 ≤ (u.norm + v.norm) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_le_norm_add_norm u v) 2
  rw [inner_def, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), div_le_iff₀ zero_lt_two, abs_le]
  constructor <;> linarith

private lemma lipschitzWith_coneScale_real (c : ℝ) :
    LipschitzWith c.toNNReal
      (coneScale c : PreTangentCone κ h p → PreTangentCone κ h p) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Real.toNNReal_of_nonpos hc]
    exact LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simp only [coneScale_of_nonpos hc, dist_self, NNReal.coe_zero, zero_mul, le_refl]
  · have hnn : (⟨c, hc.le⟩ : ℝ≥0) = c.toNNReal := by ext; simp [Real.coe_toNNReal c hc.le]
    rw [← hnn]; exact lipschitzWith_coneScale (Y := CATKappaSpaceOfDirections κ h p) ⟨c, hc.le⟩

/-- Radial scaling $v \mapsto c \cdot v$ on `Metric.TangentCone κ h p` (collapsing to `0` for
$c \le 0$). -/
noncomputable def smul (c : ℝ) (u : TangentCone κ h p) : TangentCone κ h p :=
  UniformSpace.Completion.map (coneScale c) u

lemma smul_def (c : ℝ) (u : TangentCone κ h p) :
    smul c u = UniformSpace.Completion.map (coneScale c) u := rfl

lemma smul_ofPre (c : ℝ) (u : PreTangentCone κ h p) :
    smul c (ofPre u) = ofPre (coneScale c u) :=
  UniformSpace.Completion.map_coe (lipschitzWith_coneScale_real c).uniformContinuous u

lemma continuous_smul (c : ℝ) : Continuous (smul (κ := κ) (h := h) (p := p) c) :=
  (lipschitzWith_coneScale_real c).completion_map.continuous

lemma smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (u : TangentCone κ h p) : smul c u = 0 := by
  refine induction_on u (isClosed_eq (continuous_smul c) continuous_const) fun a ↦ ?_
  rw [smul_ofPre, coneScale_of_nonpos hc, ofPre_vertex]

@[simp, grind =]
lemma smul_zero (c : ℝ) : smul c (0 : TangentCone κ h p) = 0 := by
  rw [zero_def, zero, smul_ofPre, coneScale_vertex]

@[simp, grind =]
lemma zero_smul (u : TangentCone κ h p) : smul 0 u = 0 := smul_of_nonpos le_rfl u

@[simp, grind =]
lemma one_smul (u : TangentCone κ h p) : smul 1 u = u := by
  refine induction_on u (isClosed_eq (continuous_smul 1) continuous_id) fun a ↦ ?_
  rw [smul_ofPre, coneScale_one]

lemma smul_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : TangentCone κ h p) :
    smul a (smul b u) = smul (a * b) u := by
  refine induction_on u (isClosed_eq ((continuous_smul a).comp (continuous_smul b))
    (continuous_smul (a * b))) fun c ↦ ?_
  rw [smul_ofPre, smul_ofPre, smul_ofPre, coneScale_mul ha hb]

/-- Distance scales linearly under nonnegative radial scaling on `Metric.TangentCone κ h p`. -/
theorem dist_smul {c : ℝ} (hc : 0 ≤ c) (u v : TangentCone κ h p) :
    dist (smul c u) (smul c v) = c * dist u v := by
  refine induction_on₂ u v
    (isClosed_eq (((continuous_smul c).comp continuous_fst).dist
        ((continuous_smul c).comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd)))
    fun a b ↦ ?_
  rw [smul_ofPre, smul_ofPre, dist_ofPre, dist_ofPre, dist_coneScale hc]

/-- Norm scales linearly under nonnegative radial scaling on `Metric.TangentCone κ h p`. -/
@[simp, grind =]
theorem norm_smul {c : ℝ} (hc : 0 ≤ c) (u : TangentCone κ h p) : (smul c u).norm = c * u.norm := by
  simpa only [norm_def, smul_zero] using dist_smul hc u 0

/-- Left homogeneity of `Metric.TangentCone.inner` under nonnegative radial scaling. -/
theorem inner_smul_left {c : ℝ} (hc : 0 ≤ c) (u v : TangentCone κ h p) :
    inner (smul c u) v = c * inner u v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  refine induction_on₂ u v
    (isClosed_eq (continuous_inner.comp (((continuous_smul c).comp continuous_fst).prodMk
        continuous_snd))
      (continuous_const.mul continuous_inner))
    fun a b ↦ ?_
  cases a with
  | vertex => rw [ofPre_vertex, smul_zero, inner_zero_left, mul_zero]
  | ray d₁ r₁ h₁ =>
    cases b with
    | vertex => rw [ofPre_vertex, inner_zero_right, inner_zero_right, mul_zero]
    | ray d₂ r₂ h₂ => rw [smul_ofPre, coneScale_ray hc_pos, inner_ofPre_ray, inner_ofPre_ray]; ring

/-- Right homogeneity of `Metric.TangentCone.inner` under nonnegative radial scaling. -/
theorem inner_smul_right {c : ℝ} (hc : 0 ≤ c) (u v : TangentCone κ h p) :
    inner u (smul c v) = c * inner u v := by rw [inner_comm, inner_smul_left hc, inner_comm]

/-- Canonical ray point in `Metric.TangentCone κ h p` in the direction of a unit-speed geodesic
germ $\gamma$ at radius $\max(0, r)$. -/
noncomputable def mk (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) (r : ℝ) :
    TangentCone κ h p := ofPre (coneGeodesicRay (CATKappaSpaceOfDirections.mk h γ) r)

lemma mk_def (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) (r : ℝ) :
    mk h γ r = ofPre (coneGeodesicRay (CATKappaSpaceOfDirections.mk h γ) r) := rfl

lemma mk_of_pos (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) {r : ℝ} (hr : 0 < r) :
    mk h γ r = ofPre (.ray (CATKappaSpaceOfDirections.mk h γ) r hr) := by
  rw [mk_def, coneGeodesicRay_of_pos _ hr]

lemma mk_of_nonpos (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) {r : ℝ} (hr : r ≤ 0) :
    mk h γ r = 0 := by rw [mk_def, coneGeodesicRay_of_nonpos hr, ofPre_vertex]

@[simp, grind =]
lemma norm_mk (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) {r : ℝ} (hr : 0 ≤ r) :
    (mk h γ r).norm = r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [mk_of_nonpos h γ le_rfl]
  · simp [mk_of_pos h γ hr_pos]

lemma inner_mk (h : IsCATKappaSpace κ X) (γ₁ γ₂ : UnitGeodesicGerm X p)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    inner (mk h γ₁ r₁) (mk h γ₂ r₂) = r₁ * r₂ * Real.cos (alexandrovAngle γ₁ γ₂) := by
  rcases eq_or_lt_of_le hr₁ with rfl | h₁
  · simp [mk_of_nonpos h γ₁ le_rfl]
  rcases eq_or_lt_of_le hr₂ with rfl | h₂
  · simp [mk_of_nonpos h γ₂ le_rfl]
  rw [mk_of_pos h γ₁ h₁, mk_of_pos h γ₂ h₂, inner_ofPre_ray, CATKappaSpaceOfDirections.dist_mk]

lemma dist_mk_sq (h : IsCATKappaSpace κ X) (γ₁ γ₂ : UnitGeodesicGerm X p)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist (mk h γ₁ r₁) (mk h γ₂ r₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (alexandrovAngle γ₁ γ₂) := by
  have hi := inner_mk h γ₁ γ₂ hr₁ hr₂
  rw [inner_def, norm_mk h γ₁ hr₁, norm_mk h γ₂ hr₂] at hi; linarith

lemma smul_mk (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) : smul c (mk h γ r) = mk h γ (c * r) := by
  rw [mk_def, mk_def, smul_ofPre, coneScale_coneGeodesicRay hc hr]

end ConeOperations

/-! ### 2. The $\mathrm{CAT}(0)$ Theorem for Tangent Cones -/

section CATZero

variable {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X} {p : X}

private noncomputable def prePt (u : PreTangentCone κ h p) (ε : ℝ) : X :=
  match u with
  | .vertex => p
  | .ray d r _ => d.out (ε * r)

private noncomputable def preLen : PreTangentCone κ h p → ℝ
  | .vertex => 1
  | .ray d r _ => d.out.len / r

private lemma preLen_pos (u : PreTangentCone κ h p) : 0 < preLen u := by
  cases u with
  | vertex => exact zero_lt_one
  | ray d r hr => exact div_pos d.out.len_pos hr

private lemma dist_p_prePt (u : PreTangentCone κ h p) {ε : ℝ} (hε : ε ∈ Ioc 0 (preLen u)) :
    dist p (prePt u ε) = ε * u.rad := by
  cases u with
  | vertex => simp [prePt]
  | ray d r hr =>
    simp only [prePt, preLen] at hε ⊢
    have hmem : ε * r ∈ Icc 0 d.out.len :=
      ⟨mul_nonneg hε.1.le hr.le, (le_div_iff₀ hr).1 hε.2⟩
    simpa [MetricCone.rad_ray] using d.out.dist_zero_apply hmem

private lemma eventually_Ioo_of_nhdsWithin_Ioi {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, P t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  exact ⟨δ, hδ, fun t ht ↦ hsub (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2) ht.1⟩

private lemma tendsto_nhdsWithin_Ioi_zero_mul_right {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul r) |>.mono_left
        nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hε ↦ mul_pos hε hr⟩

private lemma tendsto_div_dist_prePt (u₁ u₂ : PreTangentCone κ h p) :
    Tendsto (fun ε : ℝ ↦ dist (prePt u₁ ε) (prePt u₂ ε) / ε) (𝓝[>] 0) (𝓝 (dist u₁ u₂)) := by
  cases u₁ with
  | vertex =>
    cases u₂ with
    | vertex => simp [prePt]
    | ray d₂ r₂ h₂ =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (preLen_pos (.ray d₂ r₂ h₂))] with ε hε
      rw [prePt, dist_p_prePt (.ray d₂ r₂ h₂) hε, MetricCone.rad_ray,
        mul_div_cancel_left₀ _ hε.1.ne', MetricCone.dist_vertex_ray]
  | ray d₁ r₁ h₁ =>
    cases u₂ with
    | vertex =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (preLen_pos (.ray d₁ r₁ h₁))] with ε hε
      have hv : prePt (.vertex : PreTangentCone κ h p) ε = p := rfl
      rw [hv, dist_comm (prePt (.ray d₁ r₁ h₁) ε) p, dist_p_prePt (.ray d₁ r₁ h₁) hε,
        MetricCone.rad_ray, mul_div_cancel_left₀ _ hε.1.ne', MetricCone.dist_ray_vertex]
    | ray d₂ r₂ h₂ =>
      let γ₁ := d₁.out; let γ₂ := d₂.out
      have hang :=
        (UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₂).tendsto_alexandrovAngle
      have hcos_prod : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ₁ q.1) (γ₂ q.2))
          (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ₁ γ₂))) := by
        have hc := (Real.continuous_cos.tendsto _).comp hang
        exact hc.congr fun q ↦ by rw [Function.comp_apply, γ₁.apply_zero, cos_comparisonAngle]
      have hpair : Tendsto (fun ε : ℝ ↦ (ε * r₁, ε * r₂)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
        (tendsto_nhdsWithin_Ioi_zero_mul_right h₁).prodMk
          (tendsto_nhdsWithin_Ioi_zero_mul_right h₂)
      have hcos_ε : Tendsto (fun ε : ℝ ↦ comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂)))
          (𝓝[>] 0) (𝓝 (Real.cos (coneAngle d₁ d₂))) := by
        have h1 : CATKappaSpaceOfDirections.mk h γ₁ = d₁ := Quotient.out_eq d₁
        have h2 : CATKappaSpaceOfDirections.mk h γ₂ = d₂ := Quotient.out_eq d₂
        have hd_eq : alexandrovAngle (γ₁ : ℝ → X) γ₂ = coneAngle d₁ d₂ := by
          rw [← h1, ← h2, coneAngle_def, min_eq_left (CATKappaSpaceOfDirections.dist_le_pi _ _),
            CATKappaSpaceOfDirections.dist_mk]
        rw [← hd_eq]; exact hcos_prod.comp hpair
      have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (r₁ ^ 2 + r₂ ^ 2 -
            2 * r₁ * r₂ * comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂))))
          (𝓝[>] 0) (𝓝 (dist (MetricCone.ray d₁ r₁ h₁) (.ray d₂ r₂ h₂))) := by
        rw [MetricCone.dist_ray_ray]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos_ε))
      refine hlim.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT
          (lt_min (preLen_pos (.ray d₁ r₁ h₁)) (preLen_pos (.ray d₂ r₂ h₂)))] with ε hε
      have hd1 : dist p (γ₁ (ε * r₁)) = ε * r₁ := by
        simpa [prePt, MetricCone.rad_ray] using
          dist_p_prePt (.ray d₁ r₁ h₁) ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
      have hd2 : dist p (γ₂ (ε * r₂)) = ε * r₂ := by
        simpa [prePt, MetricCone.rad_ray] using
          dist_p_prePt (.ray d₂ r₂ h₂) ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
      have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * comparisonCos p (γ₁ (ε * r₁)) (γ₂ (ε * r₂)) =
          (dist (γ₁ (ε * r₁)) (γ₂ (ε * r₂)) / ε) ^ 2 := by
        rw [comparisonCos_def, hd1, hd2]; field_simp [hε.1.ne', h₁.ne', h₂.ne']; ring
      rw [hsq, Real.sqrt_sq (div_nonneg dist_nonneg hε.1.le)]; rfl

private noncomputable def preMidPt (u₁ u₂ : PreTangentCone κ h p) (ε : ℝ) : X :=
  if hd : edist (prePt u₁ ε) (prePt u₂ ε) < catKappaDiameter κ then
    (h.2.1 (prePt u₁ ε) (prePt u₂ ε) hd).choose (1 / 2)
  else p

private lemma preMidPt_spec (u₁ u₂ : PreTangentCone κ h p) {ε : ℝ}
    (hd : edist (prePt u₁ ε) (prePt u₂ ε) < catKappaDiameter κ) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ (prePt u₁ ε) (prePt u₂ ε) ∧
      preMidPt u₁ u₂ ε = γ (1 / 2) :=
  ⟨_, (h.2.1 (prePt u₁ ε) (prePt u₂ ε) hd).choose_spec, by simp [preMidPt, hd]⟩

private noncomputable def midLift (u₁ u₂ : PreTangentCone κ h p) (ε : ℝ) :
    PreTangentCone κ h p := by
  classical
  exact if hε : 0 < ε then
    if hq : preMidPt u₁ u₂ ε ≠ p then
      if hd : edist p (preMidPt u₁ u₂ ε) < catKappaDiameter κ then
        let γ := UnitGeodesicGerm.ofIsGeodesicSegment hq
          (h.2.1 p (preMidPt u₁ u₂ ε) hd).choose_spec
        .ray (CATKappaSpaceOfDirections.mk h γ) (dist p (preMidPt u₁ u₂ ε) / ε)
          (div_pos (dist_pos.2 hq.symm) hε)
      else .vertex
    else .vertex
  else .vertex

private lemma dist_p_preMidPt_le (u₁ u₂ : PreTangentCone κ h p) {ε : ℝ}
    (hε1 : ε ∈ Ioc 0 (preLen u₁)) (hε2 : ε ∈ Ioc 0 (preLen u₂))
    (hd : edist (prePt u₁ ε) (prePt u₂ ε) < catKappaDiameter κ) :
    dist p (preMidPt u₁ u₂ ε) ≤ ε * (2 * u₁.rad + u₂.rad) := by
  obtain ⟨γ, hγ, hmid⟩ := preMidPt_spec u₁ u₂ hd
  have h1 : dist p (prePt u₁ ε) = ε * u₁.rad := dist_p_prePt u₁ hε1
  have h2 : dist p (prePt u₂ ε) = ε * u₂.rad := dist_p_prePt u₂ hε2
  have h12 : dist (prePt u₁ ε) (prePt u₂ ε) ≤ ε * (u₁.rad + u₂.rad) := by
    have := dist_triangle (prePt u₁ ε) p (prePt u₂ ε)
    rw [dist_comm (prePt u₁ ε) p] at this; linarith
  have hm1 : dist (prePt u₁ ε) (preMidPt u₁ u₂ ε) = dist (prePt u₁ ε) (prePt u₂ ε) / 2 := by
    rw [hmid, hγ.dist_source_apply ⟨by norm_num, by norm_num⟩]; ring
  have := dist_triangle p (prePt u₁ ε) (preMidPt u₁ u₂ ε)
  nlinarith [hε1.1, u₁.rad_nonneg, u₂.rad_nonneg]

private lemma edist_lt_catKappaDiameter_of_dist_le (κ : ℝ) {x y : X} {B : ℝ}
    (hB : dist x y ≤ B) (hB_lt : 0 < κ → B < Real.pi / Real.sqrt κ) :
    edist x y < catKappaDiameter κ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top x y
  · rw [catKappaDiameter_of_pos hκ, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2
      (hB.trans_lt (hB_lt hκ))

private lemma dist_midLift_sq_le_eventually (u₁ u₂ z : PreTangentCone κ h p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dist (midLift u₁ u₂ ε) z ^ 2 ≤
        (dist z u₁ ^ 2 + dist z u₂ ^ 2) / 2 - dist u₁ u₂ ^ 2 / 4 + η := by
  classical
  let R : ℝ := 2 * u₁.rad + u₂.rad + z.rad + 1
  have hR : 0 < R := by linarith [u₁.rad_nonneg, u₂.rad_nonneg, z.rad_nonneg]
  let L0 : ℝ := min (min (preLen u₁) (preLen u₂)) (min (preLen z)
    (min (1 / (4 * (Real.sqrt |κ| + 1) * R))
      (if 0 < κ then Real.pi / (4 * (Real.sqrt κ + 1) * R) else 1)))
  have hL0 : 0 < L0 := by
    refine lt_min (lt_min (preLen_pos u₁) (preLen_pos u₂)) (lt_min (preLen_pos z) ?_)
    refine lt_min (by positivity) ?_
    split_ifs with hκ <;> [exact div_pos Real.pi_pos (by positivity); exact zero_lt_one]
  let hC : ℝ := 2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * R ^ 3
  let L1 : ℝ := min L0 (η / (3 * (hC + 1)))
  have hL1 : 0 < L1 := lt_min hL0 (div_pos hη (by positivity))
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      ((dist (prePt z ε) (prePt u₁ ε) / ε) ^ 2 + (dist (prePt z ε) (prePt u₂ ε) / ε) ^ 2) / 2 -
      (dist (prePt u₁ ε) (prePt u₂ ε) / ε) ^ 2 / 4) (𝓝[>] 0)
      (𝓝 ((dist z u₁ ^ 2 + dist z u₂ ^ 2) / 2 - dist u₁ u₂ ^ 2 / 4)) :=
    ((((tendsto_div_dist_prePt z u₁).pow 2).add ((tendsto_div_dist_prePt z u₂).pow 2)).div_const
      2).sub (((tendsto_div_dist_prePt u₁ u₂).pow 2).div_const 4)
  filter_upwards [Ioc_mem_nhdsGT hL1, hlim_rhs.eventually (gt_mem_nhds (by linarith :
    (dist z u₁ ^ 2 + dist z u₂ ^ 2) / 2 - dist u₁ u₂ ^ 2 / 4 <
      (dist z u₁ ^ 2 + dist z u₂ ^ 2) / 2 - dist u₁ u₂ ^ 2 / 4 + η / 3))] with
    ε ⟨hε_pos, hε_L1⟩ hε_rhs
  have hε0 : ε ≤ L0 := hε_L1.trans (min_le_left _ _)
  obtain ⟨⟨hε_u1', hε_u2'⟩, hε_z', hε_sq', hε_p'⟩ := by simpa only [L0, le_min_iff] using hε0
  have hε_u1 : ε ∈ Ioc 0 (preLen u₁) := ⟨hε_pos, hε_u1'⟩
  have hε_u2 : ε ∈ Ioc 0 (preLen u₂) := ⟨hε_pos, hε_u2'⟩
  have hε_z : ε ∈ Ioc 0 (preLen z) := ⟨hε_pos, hε_z'⟩
  have hε_sqrt : ε * R ≤ 1 / (4 * (Real.sqrt |κ| + 1)) := by
    calc ε * R ≤ (1 / (4 * (Real.sqrt |κ| + 1) * R)) * R := by gcongr
      _ = 1 / (4 * (Real.sqrt |κ| + 1)) := by field_simp [hR.ne']
  have hε_pi : 0 < κ → 4 * (ε * R) < Real.pi / Real.sqrt κ := fun hκ ↦ by
    have hr : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    have hle : ε ≤ Real.pi / (4 * (Real.sqrt κ + 1) * R) := by simpa [hκ] using hε_p'
    calc 4 * (ε * R) ≤ 4 * ((Real.pi / (4 * (Real.sqrt κ + 1) * R)) * R) := by gcongr
      _ = Real.pi / (Real.sqrt κ + 1) := by field_simp [hR.ne']
      _ < Real.pi / Real.sqrt κ := div_lt_div_of_pos_left Real.pi_pos hr (by linarith)
  have hε_C : hC * ε ≤ η / 3 := by
    have hle : ε ≤ η / (3 * (hC + 1)) := hε_L1.trans (min_le_right _ _)
    calc hC * ε ≤ (hC + 1) * ε := by nlinarith [hε_pos]
      _ ≤ (hC + 1) * (η / (3 * (hC + 1))) := by gcongr
      _ = η / 3 := by field_simp [(by positivity : hC + 1 ≠ 0)]
  have h_ed : ∀ {a b : X}, dist a b ≤ ε * R → edist a b < catKappaDiameter κ := fun hle ↦
    edist_lt_catKappaDiameter_of_dist_le κ hle fun hκ ↦ by linarith [hε_pi hκ, mul_pos hε_pos hR]
  have hdpz : dist p (prePt z ε) ≤ ε * R := by
    rw [dist_p_prePt z hε_z]
    exact mul_le_mul_of_nonneg_left (by linarith [u₁.rad_nonneg, u₂.rad_nonneg]) hε_pos.le
  have hd12_le : dist (prePt u₁ ε) (prePt u₂ ε) ≤ ε * R := by
    have h_rad : u₁.rad + u₂.rad ≤ R := by dsimp only [R]; linarith [u₁.rad_nonneg, z.rad_nonneg]
    calc dist (prePt u₁ ε) (prePt u₂ ε) ≤ dist p (prePt u₁ ε) + dist p (prePt u₂ ε) := by
          simpa only [dist_comm (prePt u₁ ε) p] using dist_triangle (prePt u₁ ε) p (prePt u₂ ε)
      _ = ε * (u₁.rad + u₂.rad) := by rw [dist_p_prePt u₁ hε_u1, dist_p_prePt u₂ hε_u2]; ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_left h_rad hε_pos.le
  have hd12_ed : edist (prePt u₁ ε) (prePt u₂ ε) < catKappaDiameter κ := h_ed hd12_le
  have hdpq_le : dist p (preMidPt u₁ u₂ ε) ≤ ε * R :=
    (dist_p_preMidPt_le u₁ u₂ hε_u1 hε_u2 hd12_ed).trans
      (mul_le_mul_of_nonneg_left (by linarith [z.rad_nonneg]) hε_pos.le)
  have hdpq_ed : edist p (preMidPt u₁ u₂ ε) < catKappaDiameter κ := h_ed hdpq_le
  have hd_triple_ed : ∀ a b c : X, dist a b ≤ ε * R → dist a c ≤ ε * R → dist b c ≤ ε * R →
      edist a b + edist a c + edist b c < 2 * catKappaDiameter κ := fun a b c _ _ _ ↦
    edist_sum_lt_two_catKappaDiameter κ fun hκ ↦ by
      have := hε_pi hκ; have := mul_pos hε_pos hR; linarith
  have hsqrt_le : ∀ {d : ℝ}, d ≤ ε * R → Real.sqrt |κ| * d ≤ 1 / 2 := fun {d} hd_le ↦
    calc Real.sqrt |κ| * d ≤ Real.sqrt |κ| * (ε * R) :=
          mul_le_mul_of_nonneg_left hd_le (Real.sqrt_nonneg |κ|)
      _ ≤ (Real.sqrt |κ| + 1) * (ε * R) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (Real.sqrt |κ| + 1) * (1 / (4 * (Real.sqrt |κ| + 1))) := by gcongr
      _ = 1 / 4 := by field_simp [(by positivity : Real.sqrt |κ| + 1 ≠ 0)]
      _ ≤ 1 / 2 := by norm_num
  have h1_step : dist (midLift u₁ u₂ ε) z ^ 2 ≤
      (dist (preMidPt u₁ u₂ ε) (prePt z ε) / ε) ^ 2 + η / 3 := by
    set q := preMidPt u₁ u₂ ε
    by_cases hq : q = p
    · have hq' : ¬ preMidPt u₁ u₂ ε ≠ p := not_not.2 hq
      have hml : midLift u₁ u₂ ε = .vertex := by
        dsimp only [midLift]; rw [dite_eq_left hε_pos, dite_eq_right hq']
      rw [hml, MetricCone.dist_vertex_left, hq, dist_p_prePt z hε_z,
        mul_div_cancel_left₀ _ hε_pos.ne']
      linarith
    · have hq' : preMidPt u₁ u₂ ε ≠ p := hq
      have hml : midLift u₁ u₂ ε = .ray
          (CATKappaSpaceOfDirections.mk h
            (UnitGeodesicGerm.ofIsGeodesicSegment hq (h.2.1 p q hdpq_ed).choose_spec))
          (dist p q / ε) (div_pos (dist_pos.2 (Ne.symm hq)) hε_pos) := by
        dsimp only [midLift]; rw [dite_eq_left hε_pos, dite_eq_left hq', dite_eq_left hdpq_ed]
      cases z with
      | vertex =>
        have hv : prePt (.vertex : PreTangentCone κ h p) ε = p := rfl
        rw [hml, MetricCone.dist_ray_vertex, hv, dist_comm q p]; linarith
      | ray d₃ r₃ h₃ =>
        set γq := UnitGeodesicGerm.ofIsGeodesicSegment hq (h.2.1 p q hdpq_ed).choose_spec
        set γ₃ := d₃.out
        have hγq_end : γq γq.len = q := by
          simp [γq, UnitGeodesicGerm.ofIsGeodesicSegment_apply,
            UnitGeodesicGerm.ofIsGeodesicSegment_len,
            div_self (dist_pos.2 (Ne.symm hq)).ne', (h.2.1 p q hdpq_ed).choose_spec.target]
        have h_er3_mem : ε * r₃ ∈ Ioc 0 γ₃.len := by
          have := hε_z.2; simp only [preLen] at this
          exact ⟨mul_pos hε_pos h₃, (le_div_iff₀ h₃).1 this⟩
        have hdqz_le : dist q (prePt (.ray d₃ r₃ h₃) ε) ≤ ε * R := by
          have htri := dist_triangle q p (prePt (.ray d₃ r₃ h₃) ε); rw [dist_comm q p] at htri
          have h1 := dist_p_preMidPt_le u₁ u₂ hε_u1 hε_u2 hd12_ed
          have h2 := dist_p_prePt (.ray d₃ r₃ h₃) hε_z
          have h3 : (MetricCone.ray d₃ r₃ h₃).rad = r₃ := rfl
          have h_rad : 2 * u₁.rad + u₂.rad + r₃ ≤ R := by dsimp only [R]; rw [h3]; linarith
          calc dist q (prePt (.ray d₃ r₃ h₃) ε)
              ≤ dist p q + dist p (prePt (.ray d₃ r₃ h₃) ε) := htri
            _ ≤ ε * (2 * u₁.rad + u₂.rad) + ε * r₃ := by
              rw [h2]; simp only [MetricCone.rad_ray] at *; linarith
            _ = ε * (2 * u₁.rad + u₂.rad + r₃) := by ring
            _ ≤ ε * R := mul_le_mul_of_nonneg_left h_rad hε_pos.le
        have h_perim := hd_triple_ed p q (prePt (.ray d₃ r₃ h₃) ε) hdpq_le hdpz hdqz_le
        have h_ang : alexandrovAngle γq γ₃ ≤
            comparisonAngleK κ p q (prePt (.ray d₃ r₃ h₃) ε) := by
          have hle := UnitGeodesicGerm.alexandrovAngle_le_comparisonAngleK_of_isCATKappaSpace
            h γq γ₃ ⟨γq.len_pos, le_rfl⟩ h_er3_mem (by rwa [hγq_end])
          rwa [hγq_end] at hle
        have hcosK : comparisonCosK κ p q (prePt (.ray d₃ r₃ h₃) ε) ≤
            Real.cos (alexandrovAngle γq γ₃) := by
          rw [← cos_comparisonAngleK_of_perim_lt h_perim]
          exact Real.strictAntiOn_cos.antitoneOn
            (UnitGeodesicGerm.alexandrovAngle_mem_Icc_of_isCATKappaSpace h γq γ₃)
            ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ h_ang
        have hcos_bd := (abs_le.1 (comparisonCos_sub_comparisonCosK_bound κ
          (dist_pos.2 (Ne.symm hq))
          (by rw [dist_p_prePt (.ray d₃ r₃ h₃) hε_z]; exact mul_pos hε_pos h₃)
          (hsqrt_le hdpq_le) (hsqrt_le hdpz))).2
        have hcos_le : comparisonCos p q (prePt (.ray d₃ r₃ h₃) ε) -
            (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * (ε * R) ≤
            Real.cos (alexandrovAngle γq γ₃) := by
          have hC0 : 0 ≤ (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| := by positivity
          have hmax := mul_le_mul_of_nonneg_left (max_le hdpq_le hdpz) hC0
          calc _ ≤ comparisonCos p q (prePt (.ray d₃ r₃ h₃) ε) -
                (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
                  max (dist p q) (dist p (prePt (.ray d₃ r₃ h₃) ε)) := sub_le_sub_left hmax _
            _ ≤ comparisonCosK κ p q (prePt (.ray d₃ r₃ h₃) ε) := by linarith
            _ ≤ Real.cos (alexandrovAngle γq γ₃) := hcosK
        have hrq : 0 < dist p q / ε := div_pos (dist_pos.2 (Ne.symm hq)) hε_pos
        have hrad_nn : 0 ≤ (dist p q / ε) ^ 2 + r₃ ^ 2 - 2 * (dist p q / ε) * r₃ *
            Real.cos (coneAngle (CATKappaSpaceOfDirections.mk h γq) d₃) := by
          have hge : 0 ≤ (dist p q / ε - r₃) ^ 2 + 2 * (dist p q / ε) * r₃ *
              (1 - Real.cos (coneAngle (CATKappaSpaceOfDirections.mk h γq) d₃)) :=
            add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
              (sub_nonneg.2 (Real.cos_le_one _)))
          linarith [show (dist p q / ε - r₃) ^ 2 + 2 * (dist p q / ε) * r₃ *
              (1 - Real.cos (coneAngle (CATKappaSpaceOfDirections.mk h γq) d₃)) =
            (dist p q / ε) ^ 2 + r₃ ^ 2 - 2 * (dist p q / ε) * r₃ *
              Real.cos (coneAngle (CATKappaSpaceOfDirections.mk h γq) d₃) by ring]
        have h_cos_prod : 2 * (dist p q / ε) * r₃ *
            comparisonCos p q (prePt (.ray d₃ r₃ h₃) ε) =
            (dist p q / ε) ^ 2 + r₃ ^ 2 - (dist q (prePt (.ray d₃ r₃ h₃) ε) / ε) ^ 2 := by
          rw [comparisonCos_def, dist_p_prePt (.ray d₃ r₃ h₃) hε_z, MetricCone.rad_ray]
          field_simp [hε_pos.ne', (dist_pos.2 (Ne.symm hq)).ne', h₃.ne']
        have h_err_bd : 2 * (dist p q / ε) * r₃ *
            ((4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * (ε * R)) ≤ η / 3 := by
          have hrq_le : dist p q / ε ≤ R := (div_le_iff₀ hε_pos).2 (by linarith [hdpq_le])
          have hr3_le : r₃ ≤ R := by
            have h3 : (MetricCone.ray d₃ r₃ h₃).rad = r₃ := rfl
            dsimp only [R]; rw [h3]; linarith [u₁.rad_nonneg, u₂.rad_nonneg]
          calc _ ≤ 2 * R * R *
                ((4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * (ε * R)) := by gcongr
            _ = hC * ε := by simp only [hC]; ring
            _ ≤ η / 3 := hε_C
        have hd₃_eq : CATKappaSpaceOfDirections.mk h γ₃ = d₃ := Quotient.out_eq d₃
        rw [hml]
        calc dist (MetricCone.ray (CATKappaSpaceOfDirections.mk h γq) (dist p q / ε) hrq)
                (MetricCone.ray d₃ r₃ h₃) ^ 2
            = (dist p q / ε) ^ 2 + r₃ ^ 2 - 2 * (dist p q / ε) * r₃ *
                Real.cos (alexandrovAngle γq γ₃) := by
              rw [MetricCone.dist_ray_ray, Real.sq_sqrt hrad_nn, ← hd₃_eq, coneAngle_def,
                min_eq_left (CATKappaSpaceOfDirections.dist_le_pi _ _),
                CATKappaSpaceOfDirections.dist_mk]
          _ ≤ (dist p q / ε) ^ 2 + r₃ ^ 2 - 2 * (dist p q / ε) * r₃ *
                (comparisonCos p q (prePt (.ray d₃ r₃ h₃) ε) -
                  (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * (ε * R)) := by gcongr
          _ = (dist q (prePt (.ray d₃ r₃ h₃) ε) / ε) ^ 2 + 2 * (dist p q / ε) * r₃ *
                ((4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * (ε * R)) := by
              rw [mul_sub, h_cos_prod]; ring
          _ ≤ (dist q (prePt (.ray d₃ r₃ h₃) ε) / ε) ^ 2 + η / 3 := by gcongr
  have h2_step : (dist (preMidPt u₁ u₂ ε) (prePt z ε) / ε) ^ 2 ≤
      ((dist (prePt z ε) (prePt u₁ ε) / ε) ^ 2 + (dist (prePt z ε) (prePt u₂ ε) / ε) ^ 2) / 2 -
        (dist (prePt u₁ ε) (prePt u₂ ε) / ε) ^ 2 / 4 + η / 3 := by
    obtain ⟨γ12, hγ12, hmid12⟩ := preMidPt_spec u₁ u₂ hd12_ed
    have h_tri_bd : ∀ w : PreTangentCone κ h p, ε ∈ Ioc 0 (preLen w) → w.rad + z.rad ≤ R →
        dist (prePt w ε) (prePt z ε) ≤ ε * R := fun w hεw h_rad ↦
      calc dist (prePt w ε) (prePt z ε) ≤ dist p (prePt w ε) + dist p (prePt z ε) :=
            dist_comm (prePt w ε) p ▸ dist_triangle (prePt w ε) p (prePt z ε)
        _ = ε * (w.rad + z.rad) := by rw [dist_p_prePt w hεw, dist_p_prePt z hε_z]; ring
        _ ≤ ε * R := mul_le_mul_of_nonneg_left h_rad hε_pos.le
    have hd1z : dist (prePt u₁ ε) (prePt z ε) ≤ ε * R :=
      h_tri_bd u₁ hε_u1 (by dsimp only [R]; linarith [u₁.rad_nonneg, u₂.rad_nonneg])
    have hd2z : dist (prePt u₂ ε) (prePt z ε) ≤ ε * R :=
      h_tri_bd u₂ hε_u2 (by dsimp only [R]; linarith [u₁.rad_nonneg])
    have hcn := h.dist_apply_half_sq_le hγ12 (prePt z ε)
      (hd_triple_ed _ _ _ hd12_le hd1z hd2z) (hsqrt_le hd12_le) (hsqrt_le hd1z)
    rw [← hmid12, dist_comm (prePt z ε) (preMidPt u₁ u₂ ε)] at hcn
    have hdiv := div_le_div_of_nonneg_right hcn (sq_nonneg ε)
    have h_err2 : 2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
        dist (prePt u₁ ε) (prePt u₂ ε) * dist (prePt u₁ ε) (prePt z ε) *
        max (dist (prePt u₁ ε) (prePt u₂ ε)) (dist (prePt u₁ ε) (prePt z ε)) / ε ^ 2 ≤
          η / 3 := by
      have hm := max_le hd12_le hd1z
      have hnum : 2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
          dist (prePt u₁ ε) (prePt u₂ ε) * dist (prePt u₁ ε) (prePt z ε) *
          max (dist (prePt u₁ ε) (prePt u₂ ε)) (dist (prePt u₁ ε) (prePt z ε)) ≤
          2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
            (ε * R) * (ε * R) * (ε * R) := by gcongr
      calc _ ≤ 2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
              (ε * R) * (ε * R) * (ε * R) / ε ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg ε)
        _ = hC * ε := by simp only [hC]; field_simp [hε_pos.ne']
        _ ≤ η / 3 := hε_C
    have h_rewrite :
        ((dist (prePt z ε) (prePt u₁ ε) ^ 2 + dist (prePt z ε) (prePt u₂ ε) ^ 2) / 2 -
          dist (prePt u₁ ε) (prePt u₂ ε) ^ 2 / 4) / ε ^ 2 =
        ((dist (prePt z ε) (prePt u₁ ε) / ε) ^ 2 + (dist (prePt z ε) (prePt u₂ ε) / ε) ^ 2) / 2 -
          (dist (prePt u₁ ε) (prePt u₂ ε) / ε) ^ 2 / 4 := by field_simp [hε_pos.ne']
    rw [add_div, h_rewrite, ← div_pow] at hdiv; linarith
  linarith

private lemma cauchy_ofPre_midLift (u₁ u₂ : PreTangentCone κ h p) :
    Cauchy (Filter.map (fun ε : ℝ ↦ ofPre (midLift u₁ u₂ ε)) (𝓝[>] 0)) := by
  rw [Metric.cauchy_iff]
  refine ⟨(Filter.map_neBot_iff _).2 (nhdsWithin_Ioi_neBot le_rfl), fun ε hε ↦ ?_⟩
  set η : ℝ := ε ^ 2 / 16
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hsub⟩ := eventually_Ioo_of_nhdsWithin_Ioi
    ((dist_midLift_sq_le_eventually u₁ u₂ u₁ hη).and (dist_midLift_sq_le_eventually u₁ u₂ u₂ hη))
  set ε₀ : ℝ := δ / 2
  obtain ⟨hε₀_1, hε₀_2⟩ := hsub ε₀ ⟨half_pos hδ, half_lt_self hδ⟩
  rw [dist_comm u₁ u₂, dist_comm u₂ u₁] at hε₀_2
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hε₀_1 hε₀_2
  have h_ball : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      dist (ofPre (midLift u₁ u₂ e)) (ofPre (midLift u₁ u₂ ε₀)) < ε / 2 := by
    refine (dist_midLift_sq_le_eventually u₁ u₂ (midLift u₁ u₂ ε₀) hη).mono fun e he ↦ ?_
    rw [dist_ofPre]
    have h_lt : 2 * η < (ε / 2) ^ 2 := by
      change 2 * (ε ^ 2 / 16) < (ε / 2) ^ 2; nlinarith [sq_pos_of_pos hε]
    exact (sq_lt_sq₀ dist_nonneg (half_pos hε).le).1 (by linarith)
  obtain ⟨t, ht, hsub_t⟩ := eventually_iff_exists_mem.1 h_ball
  refine ⟨ofPre '' (midLift u₁ u₂ '' t), Filter.image_mem_map (Filter.image_mem_map ht), ?_⟩
  rintro _ ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩ _ ⟨_, ⟨e₂, he₂, rfl⟩, rfl⟩
  calc dist (ofPre (midLift u₁ u₂ e₁)) (ofPre (midLift u₁ u₂ e₂))
      ≤ dist (ofPre (midLift u₁ u₂ e₁)) (ofPre (midLift u₁ u₂ ε₀)) +
          dist (ofPre (midLift u₁ u₂ ε₀)) (ofPre (midLift u₁ u₂ e₂)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsub_t e₁ he₁) (by rw [dist_comm]; exact hsub_t e₂ he₂)
    _ = ε := add_halves ε

private lemma exists_midpoint_cn_ofPre (u₁ u₂ : PreTangentCone κ h p) :
    ∃ m : TangentCone κ h p, Metric.IsMetricMidpoint (ofPre u₁) m (ofPre u₂) ∧
      ∀ z : TangentCone κ h p, dist z m ^ 2 ≤
        (dist z (ofPre u₁) ^ 2 + dist z (ofPre u₂) ^ 2) / 2 -
          dist (ofPre u₁) (ofPre u₂) ^ 2 / 4 := by
  obtain ⟨m, hm_lim⟩ := CompleteSpace.complete (cauchy_ofPre_midLift u₁ u₂)
  have hlim : Tendsto (fun ε : ℝ ↦ ofPre (midLift u₁ u₂ ε)) (𝓝[>] 0) (𝓝 m) := hm_lim
  have hcn_pre : ∀ z : PreTangentCone κ h p, dist (ofPre z) m ^ 2 ≤
      (dist (ofPre z) (ofPre u₁) ^ 2 + dist (ofPre z) (ofPre u₂) ^ 2) / 2 -
        dist (ofPre u₁) (ofPre u₂) ^ 2 / 4 := fun z ↦ by
    have h_dist_lim : Tendsto (fun ε : ℝ ↦ dist (midLift u₁ u₂ ε) z ^ 2) (𝓝[>] 0)
        (𝓝 (dist (ofPre z) m ^ 2)) := by
      have h1 := ((hlim.dist (tendsto_const_nhds (x := ofPre z))).pow 2)
      rw [dist_comm m (ofPre z)] at h1; exact h1.congr fun ε ↦ by rw [dist_ofPre]
    exact le_of_forall_pos_le_add fun η hη ↦ le_of_tendsto h_dist_lim (by
      simpa only [dist_ofPre] using dist_midLift_sq_le_eventually u₁ u₂ z hη)
  have hcn : ∀ z : TangentCone κ h p, dist z m ^ 2 ≤
      (dist z (ofPre u₁) ^ 2 + dist z (ofPre u₂) ^ 2) / 2 -
        dist (ofPre u₁) (ofPre u₂) ^ 2 / 4 := fun z ↦
    TangentCone.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) hcn_pre
  have h1 := hcn (ofPre u₁); have h2 := hcn (ofPre u₂)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    add_zero] at h1 h2
  have hd1_le : dist (ofPre u₁) m ≤ dist (ofPre u₁) (ofPre u₂) / 2 :=
    (sq_le_sq₀ dist_nonneg (by positivity)).1 (by linarith)
  have hd2_le : dist m (ofPre u₂) ≤ dist (ofPre u₁) (ofPre u₂) / 2 := by
    rw [dist_comm (ofPre u₂) (ofPre u₁), dist_comm (ofPre u₂) m] at h2
    exact (sq_le_sq₀ dist_nonneg (by positivity)).1 (by linarith)
  have htri := dist_triangle (ofPre u₁) m (ofPre u₂)
  exact ⟨m, (Metric.isMetricMidpoint_iff).2 ⟨by linarith, by linarith⟩, hcn⟩

private lemma exists_midpoint_cn (x y : TangentCone κ h p) :
    ∃ m : TangentCone κ h p, Metric.IsMetricMidpoint x m y ∧
      ∀ z : TangentCone κ h p, dist z m ^ 2 ≤
        (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  choose a ha using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose b hb using fun n : ℕ ↦
    TangentCone.denseRange_ofPre.exists_dist_lt y (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have ha_lim : Tendsto (fun n : ℕ ↦ ofPre (a n)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm]; exact (ha n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hb_lim : Tendsto (fun n : ℕ ↦ ofPre (b n)) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm]; exact (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  choose m hm_mid hm_cn using fun n ↦ exists_midpoint_cn_ofPre (a n) (b n)
  have hm_cauchy : CauchySeq m := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hxy_lim := ha_lim.dist hb_lim
    have hbd_lim : Tendsto (fun q : ℕ × ℕ ↦
        ((dist (ofPre (a q.1)) (ofPre (b q.1)) / 2 + dist (ofPre (a q.1)) (ofPre (a q.2))) ^ 2 +
          (dist (ofPre (a q.1)) (ofPre (b q.1)) / 2 +
            dist (ofPre (b q.1)) (ofPre (b q.2))) ^ 2) / 2 -
          dist (ofPre (a q.2)) (ofPre (b q.2)) ^ 2 / 4) (atTop ×ˢ atTop) (𝓝 0) := by
      have haa : Tendsto (fun q : ℕ × ℕ ↦ dist (ofPre (a q.1)) (ofPre (a q.2)))
          (atTop ×ˢ atTop) (𝓝 0) := by
        simpa [dist_self] using (ha_lim.comp tendsto_fst).dist (ha_lim.comp tendsto_snd)
      have hbb : Tendsto (fun q : ℕ × ℕ ↦ dist (ofPre (b q.1)) (ofPre (b q.2)))
          (atTop ×ˢ atTop) (𝓝 0) := by
        simpa [dist_self] using (hb_lim.comp tendsto_fst).dist (hb_lim.comp tendsto_snd)
      have h_all := ((((hxy_lim.comp tendsto_fst).div_const 2).add haa).pow 2 |>.add
        ((((hxy_lim.comp tendsto_fst).div_const 2).add hbb).pow 2)).div_const 2 |>.sub
        (((hxy_lim.comp tendsto_snd).pow 2).div_const 4)
      dsimp only [Function.comp_def] at h_all; convert h_all using 2; ring
    obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1
      (hbd_lim.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp₁
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hp₂
    refine ⟨max N₁ N₂, fun k hk n hn ↦ ?_⟩
    have hcn_k_n := hm_cn n (m k)
    have htri1 : dist (m k) (ofPre (a n)) ≤
        dist (ofPre (a k)) (ofPre (b k)) / 2 + dist (ofPre (a k)) (ofPre (a n)) := by
      have := dist_triangle (m k) (ofPre (a k)) (ofPre (a n))
      rw [dist_comm (m k) (ofPre (a k)), (hm_mid k).dist_left] at this; exact this
    have htri2 : dist (m k) (ofPre (b n)) ≤
        dist (ofPre (a k)) (ofPre (b k)) / 2 + dist (ofPre (b k)) (ofPre (b n)) := by
      have := dist_triangle (m k) (ofPre (b k)) (ofPre (b n))
      rw [(hm_mid k).dist_right] at this; exact this
    have h1 := pow_le_pow_left₀ dist_nonneg htri1 2
    have h2 := pow_le_pow_left₀ dist_nonneg htri2 2
    have h_lt := hp (hN₁ k ((le_max_left N₁ N₂).trans hk)) (hN₂ n ((le_max_right N₁ N₂).trans hn))
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 (by linarith)
  obtain ⟨m_lim, hm_lim⟩ := cauchySeq_tendsto_of_complete hm_cauchy
  refine ⟨m_lim, (Metric.isMetricMidpoint_iff).2 ⟨?_, ?_⟩, fun z ↦ ?_⟩
  · exact tendsto_nhds_unique ((ha_lim.dist hm_lim).congr fun n ↦ (hm_mid n).dist_left)
      ((ha_lim.dist hb_lim).div_const 2)
  · exact tendsto_nhds_unique ((hm_lim.dist hb_lim).congr fun n ↦ (hm_mid n).dist_right)
      ((ha_lim.dist hb_lim).div_const 2)
  · exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist hm_lim).pow 2)
      ((((((tendsto_const_nhds.dist ha_lim).pow 2).add
        ((tendsto_const_nhds.dist hb_lim).pow 2)).div_const 2).sub
        (((ha_lim.dist hb_lim).pow 2).div_const 4))) (Eventually.of_forall fun n ↦ hm_cn n z)

/-- The tangent cone $T_p X$ at any point $p$ of a $\mathrm{CAT}(\kappa)$ space
($\kappa \in \mathbb{R}$) is a $\mathrm{CAT}(0)$ metric space. -/
noncomputable instance instIsCATZeroSpace : TauCeti.IsCATZeroSpace (TangentCone κ h p) where
  toIsGeodesicSpace := TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint.2 fun x y ↦
    let ⟨m, hm, _⟩ := exists_midpoint_cn x y
    ⟨m, hm⟩
  dist_sq_le_of_dist_eq_half {x y m'} hx hy z := by
    obtain ⟨m, _, hcn⟩ := exists_midpoint_cn x y
    have h_self := hcn m'
    rw [dist_comm m' x, hx, hy] at h_self
    have hsq0 : dist m' m ^ 2 ≤ 0 := by linarith
    have hm_eq : m' = m := dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
    simpa only [hm_eq] using hcn z

end CATZero

end TangentCone

/-! ### 3. Logarithmic Map and First Variation Formula -/

section TangentLog

/-- The logarithmic map $\log_x : X \to T_x X$ in a $\mathrm{CAT}(\kappa)$ space, sending $x$ (and
points at extended distance $\ge \mathrm{catKappaDiameter}\,\kappa$) to $0$ and sending $y \ne x$
with $d(x, y) < \mathrm{catKappaDiameter}\,\kappa$ to the cone vector along the unique minimizing
geodesic segment $[x, y]$ at radius $d(x, y)$. -/
noncomputable def tangentLog (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (x y : X) : TangentCone κ h x := by
  classical
  exact if hy : y ≠ x then
    if hd : edist x y < catKappaDiameter κ then
      TangentCone.mk h (UnitGeodesicGerm.ofIsGeodesicSegment hy (h.2.1 x y hd).choose_spec)
        (dist x y)
    else 0
  else 0

@[simp, grind =]
lemma tangentLog_self (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) (x : X) :
    tangentLog κ h x x = 0 := by classical simp [tangentLog]

lemma tangentLog_of_ne {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hyx : y ≠ x) (hy : edist x y < catKappaDiameter κ) :
    tangentLog κ h x y = TangentCone.mk h
      (UnitGeodesicGerm.ofIsGeodesicSegment hyx (h.2.1 x y hy).choose_spec) (dist x y) := by
  classical simp [tangentLog, hyx, hy]

lemma tangentLog_of_not_lt {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hy : ¬ edist x y < catKappaDiameter κ) : tangentLog κ h x y = 0 := by
  classical simp [tangentLog, hy]

lemma tangentLog_eq_mk {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hyx : y ≠ x) (hy : edist x y < catKappaDiameter κ)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    tangentLog κ h x y =
      TangentCone.mk h (UnitGeodesicGerm.ofIsGeodesicSegment hyx hγ) (dist x y) := by
  rw [tangentLog_of_ne h hyx hy, TangentCone.mk_def, TangentCone.mk_def]
  congr 1
  rw [coneGeodesicRay_of_pos _ (dist_pos.2 hyx.symm),
    coneGeodesicRay_of_pos _ (dist_pos.2 hyx.symm), MetricCone.ray_inj]
  refine ⟨?_, rfl⟩
  rw [CATKappaSpaceOfDirections.mk_eq_mk_iff]
  have heq := h.eqOn_of_isGeodesicSegment hy (h.2.1 x y hy).choose_spec hγ
  refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  have hIoc := Ioc_mem_nhdsGT (dist_pos.2 hyx.symm)
  filter_upwards [Filter.prod_mem_prod hIoc hIoc] with ⟨s, t⟩ ⟨hs, ht⟩
  have hL : 0 < dist x y := dist_pos.2 hyx.symm
  have hs1 : s / dist x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1.le hL.le, (div_le_one hL).2 hs.2⟩
  set g₀ := UnitGeodesicGerm.ofIsGeodesicSegment hyx (h.2.1 x y hy).choose_spec
  set g₁ := UnitGeodesicGerm.ofIsGeodesicSegment hyx hγ
  have h_eq1 : g₀ s = g₁ s := by
    simpa [g₀, g₁, UnitGeodesicGerm.ofIsGeodesicSegment_apply] using heq hs1
  have hds : dist x (g₁ s) = s := g₁.dist_zero_apply (Ioc_subset_Icc_self hs)
  have hdt : dist x (g₁ t) = t := g₁.dist_zero_apply (Ioc_subset_Icc_self ht)
  have hdst : dist (g₁ s) (g₁ t) = |s - t| :=
    g₁.dist_apply (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)
  symm
  rw [g₀.apply_zero, comparisonAngle_eq_zero_iff (fun h0 ↦ by
      have := hds; rw [← h_eq1, h0, dist_self] at this; exact hs.1.ne' this.symm)
    (fun h0 ↦ by have := hdt; rw [h0, dist_self] at this; exact ht.1.ne' this.symm),
    h_eq1, hds, hdt, hdst]

/-- The cone norm of `Metric.tangentLog κ h x y` equals $d(x, y)$ whenever
`edist x y < Metric.catKappaDiameter κ`. -/
theorem norm_tangentLog {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hd : edist x y < catKappaDiameter κ) :
    (tangentLog κ h x y).norm = dist x y := by
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [tangentLog_of_ne h hyx hd]; exact TangentCone.norm_mk h _ dist_nonneg

/-- Inner-product formula for the logarithmic map `Metric.tangentLog`: for $y \ne x$ and $z \ne x$
with `edist x y < catKappaDiameter κ` and `edist x z < catKappaDiameter κ`,
$\langle \log_x y, \log_x z \rangle = d(x, y) d(x, z) \cos \angle_x(\gamma_1, \gamma_2)$ along any
minimizing geodesics $\gamma_1$ from $x$ to $y$ and $\gamma_2$ from $x$ to $z$. -/
theorem inner_tangentLog {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y z : X} (hyx : y ≠ x) (hzx : z ≠ x)
    (hy : edist x y < catKappaDiameter κ) (hz : edist x z < catKappaDiameter κ)
    {γ₁ γ₂ : ℝ → X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x z) :
    TangentCone.inner (tangentLog κ h x y) (tangentLog κ h x z) =
      dist x y * dist x z *
        Real.cos (alexandrovAngle (UnitGeodesicGerm.ofIsGeodesicSegment hyx hγ₁)
          (UnitGeodesicGerm.ofIsGeodesicSegment hzx hγ₂)) := by
  rw [tangentLog_eq_mk h hyx hy hγ₁, tangentLog_eq_mk h hzx hz hγ₂]
  exact TangentCone.inner_mk h _ _ dist_nonneg dist_nonneg

private noncomputable def modelCosK (κ a b c : ℝ) : ℝ :=
  if κ < 0 then
    (Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
        Real.cosh (Real.sqrt (-κ) * c)) /
      (Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b))
  else if κ = 0 then
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  else
    (Real.cos (Real.sqrt κ * c) - Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * b)) /
      (Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * b))

private lemma modelCosK_eq_comparisonCosK {X : Type*} [PseudoMetricSpace X] (κ : ℝ) (x y z : X) :
    modelCosK κ (dist x y) (dist x z) (dist y z) = comparisonCosK κ x y z := by
  rw [comparisonCosK_def, modelCosK]
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · simp [hκ]
  · simp [comparisonCos_def]
  · simp [not_lt.2 hκ.le, hκ.ne']

private lemma modelCosK_self_zero (κ : ℝ) {a : ℝ} (ha : 0 < a)
    (hdom : 0 < κ → a < Real.pi / Real.sqrt κ) : modelCosK κ a a 0 = 1 := by
  rw [modelCosK]
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · simp only [hκ, ↓reduceIte, mul_zero, Real.cosh_zero]
    have hsh := (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hκ)) ha)).ne'
    field_simp [hsh]; linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ) * a)]
  · simp only [lt_self_iff_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]; field_simp [ha.ne']; ring
  · simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte, mul_zero, Real.cos_zero]
    have hr := Real.sqrt_pos.2 hκ
    have hsin := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr ha)
      (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (hdom hκ))).ne'
    field_simp [hsin]; linarith [Real.sin_sq_add_cos_sq (Real.sqrt κ * a)]

private lemma continuousAt_modelCosK (κ : ℝ) {a : ℝ} (ha : 0 < a)
    (hdom : 0 < κ → a < Real.pi / Real.sqrt κ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ modelCosK κ a q.1 q.2) (a, 0) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have h_eq : (fun q : ℝ × ℝ ↦ modelCosK κ a q.1 q.2) = fun q ↦
        (Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * q.1) -
          Real.cosh (Real.sqrt (-κ) * q.2)) /
        (Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * q.1)) := by
      ext q; simp [modelCosK, hκ]
    rw [h_eq]
    have hsh := (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hκ)) ha)).ne'
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hsh hsh)
  · have h_eq : (fun q : ℝ × ℝ ↦ modelCosK 0 a q.1 q.2) = fun q ↦
        (a ^ 2 + q.1 ^ 2 - q.2 ^ 2) / (2 * a * q.1) := by ext q; simp [modelCosK]
    rw [h_eq]; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  · have h_eq : (fun q : ℝ × ℝ ↦ modelCosK κ a q.1 q.2) = fun q ↦
        (Real.cos (Real.sqrt κ * q.2) -
          Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * q.1)) /
        (Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * q.1)) := by
      ext q; simp [modelCosK, not_lt.2 hκ.le, hκ.ne']
    rw [h_eq]
    have hr := Real.sqrt_pos.2 hκ
    have hsin := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr ha)
      (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (hdom hκ))).ne'
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hsin hsin)

/-- Continuity of the logarithmic map `Metric.tangentLog κ h x` on the open ball of radius
`Metric.catKappaDiameter κ` around $x$. -/
theorem continuousOn_tangentLog {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (x : X) : ContinuousOn (tangentLog κ h x) {y : X | edist x y < catKappaDiameter κ} := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hy0x : y₀ = x
  · subst hy0x
    refine ⟨ε, hε, fun y hy hy_lt ↦ ?_⟩
    rw [tangentLog_self, ← TangentCone.norm_def, norm_tangentLog h hy]
    simpa [dist_comm] using hy_lt
  · set a : ℝ := dist x y₀
    have ha : 0 < a := dist_pos.2 (Ne.symm hy0x)
    have ha_dom : 0 < κ → a < Real.pi / Real.sqrt κ := fun hκ ↦ by
      rw [Set.mem_ofPred_eq, catKappaDiameter_of_pos hκ, edist_dist] at hy₀
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).mp hy₀
    let F : ℝ × ℝ → ℝ := fun q ↦ a ^ 2 + q.1 ^ 2 - 2 * a * q.1 * modelCosK κ a q.1 q.2
    have hF_cont : ContinuousAt F (a, 0) :=
      ((continuousAt_const.add (continuousAt_fst.pow 2)).sub
        ((continuousAt_const.mul continuousAt_fst).mul (continuousAt_modelCosK κ ha ha_dom)))
    have hF_val : F (a, 0) = 0 := by
      simp only [F, modelCosK_self_zero κ ha ha_dom, mul_one]; ring
    have ht1 : Tendsto (fun y : X ↦ dist x y) (𝓝 y₀) (𝓝 a) :=
      ((continuous_const (y := x)).dist continuous_id).continuousAt.tendsto
    have ht2 : Tendsto (fun y : X ↦ dist y₀ y) (𝓝 y₀) (𝓝 0) := by
      simpa only [id_eq, dist_self] using
        (((continuous_const (y := y₀)).dist continuous_id).continuousAt (x := y₀)).tendsto
    have hFy : Tendsto (fun y : X ↦ F (dist x y, dist y₀ y)) (𝓝 y₀) (𝓝 0) := by
      have h_pair : Tendsto (fun y : X ↦ (dist x y, dist y₀ y)) (𝓝 y₀) (𝓝 (a, 0)) := by
        rw [nhds_prod_eq]; exact ht1.prodMk ht2
      simpa only [Function.comp_def, hF_val] using hF_cont.tendsto.comp h_pair
    have h_perim : ∀ᶠ y in 𝓝 y₀,
        edist x y₀ + edist x y + edist y₀ y < 2 * catKappaDiameter κ := by
      rcases le_or_gt κ 0 with hκ | hκ
      · exact Eventually.of_forall fun y ↦ edist_sum_lt_two_catKappaDiameter κ fun h ↦ by linarith
      · have h_lim : Tendsto (fun y : X ↦ dist x y₀ + dist x y + dist y₀ y) (𝓝 y₀)
            (𝓝 (2 * a)) := by
          simpa only [two_mul, add_zero] using ((tendsto_const_nhds (x := a)).add ht1).add ht2
        refine (h_lim.eventually (gt_mem_nhds (by linarith [ha_dom hκ] :
            2 * a < 2 * (Real.pi / Real.sqrt κ)))).mono fun y hy ↦
          edist_sum_lt_two_catKappaDiameter κ fun _ ↦ hy
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1
      ((hFy.eventually (gt_mem_nhds (sq_pos_of_pos hε))).and
        ((continuousAt_id.eventually_ne hy0x).and h_perim))
    refine ⟨δ, hδ, fun y hy_mem hy_ball ↦ ?_⟩
    obtain ⟨hFy_lt, (hyx : y ≠ x), hy_perim⟩ := hsub hy_ball
    obtain ⟨γ₀, hγ₀⟩ := h.2.1 x y₀ hy₀
    obtain ⟨γ, hγ⟩ := h.2.1 x y hy_mem
    set g₀ := UnitGeodesicGerm.ofIsGeodesicSegment hy0x hγ₀
    set g := UnitGeodesicGerm.ofIsGeodesicSegment hyx hγ
    have hg₀_end : g₀ g₀.len = y₀ := by
      simp only [g₀, UnitGeodesicGerm.ofIsGeodesicSegment_apply,
        UnitGeodesicGerm.ofIsGeodesicSegment_len]
      rw [div_self ha.ne', hγ₀.target]
    have hg_end : g g.len = y := by
      simp only [g, UnitGeodesicGerm.ofIsGeodesicSegment_apply,
        UnitGeodesicGerm.ofIsGeodesicSegment_len]
      rw [div_self (dist_pos.2 (Ne.symm hyx)).ne', hγ.target]
    have h_ang : alexandrovAngle g₀ g ≤ comparisonAngleK κ x y₀ y := by
      have h_le := UnitGeodesicGerm.alexandrovAngle_le_comparisonAngleK_of_isCATKappaSpace h g₀ g
        ⟨g₀.len_pos, le_rfl⟩ ⟨g.len_pos, le_rfl⟩ (by rwa [hg₀_end, hg_end])
      rwa [hg₀_end, hg_end] at h_le
    have hcosK : comparisonCosK κ x y₀ y ≤ Real.cos (alexandrovAngle g₀ g) := by
      rw [← cos_comparisonAngleK_of_perim_lt hy_perim]
      exact Real.strictAntiOn_cos.antitoneOn
        (UnitGeodesicGerm.alexandrovAngle_mem_Icc_of_isCATKappaSpace h g₀ g)
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ h_ang
    have hdist_sq : dist (tangentLog κ h x y) (tangentLog κ h x y₀) ^ 2 ≤
        F (dist x y, dist y₀ y) := by
      rw [dist_comm, tangentLog_eq_mk h hy0x hy₀ hγ₀, tangentLog_eq_mk h hyx hy_mem hγ,
        TangentCone.dist_mk_sq h _ _ dist_nonneg dist_nonneg]
      have hF_eq : F (dist x y, dist y₀ y) =
          a ^ 2 + dist x y ^ 2 - 2 * a * dist x y * comparisonCosK κ x y₀ y := by
        simp only [F, a, modelCosK_eq_comparisonCosK]
      have hmul : 2 * dist x y₀ * dist x y * comparisonCosK κ x y₀ y ≤
          2 * dist x y₀ * dist x y * Real.cos (alexandrovAngle g₀ g) :=
        mul_le_mul_of_nonneg_left hcosK (by positivity)
      rw [hF_eq]; change _ ≤ _; dsimp only [a] at *; linarith
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 (hdist_sq.trans_lt hFy_lt)

private lemma eventually_Ioo_prod_of_nhdsWithin_Ioi {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), P q) :
    ∃ δ > 0, ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ, P (s, t) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := TangentCone.eventually_Ioo_of_nhdsWithin_Ioi hA
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := TangentCone.eventually_Ioo_of_nhdsWithin_Ioi hB
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs t ht ↦ hAB ⟨hsub₁ s ⟨hs.1,
    hs.2.trans_le (min_le_left _ _)⟩, hsub₂ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩

private lemma tendsto_mul_sub_div_zero {f : ℝ → ℝ} {f' c : ℝ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun t : ℝ ↦ (f (c * t) - f 0) / t) (𝓝[>] 0) (𝓝 (c * f')) := by
  have hc0 : (0 : ℝ) = c * 0 := (mul_zero c).symm
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (c * t)) (f' * c) 0 :=
    (hc0 ▸ hf).comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c)
  simpa only [mul_comm f' c] using ((hasDerivAt_iff_tendsto_slope.1 hd0).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht))).congr'
    (eventually_mem_nhdsWithin.mono fun t _ ↦ by simp [slope_def_field])

private lemma tendsto_sub_div_of_model_lower {b g' rhs ε : ℝ} {d g A B : ℝ → ℝ}
    (hg' : 0 < g') (hgd : HasDerivAt g g' b) (hd_lim : Tendsto d (𝓝[>] 0) (𝓝 b))
    (hA : Tendsto (fun t ↦ A t / t) (𝓝[>] 0) (𝓝 0))
    (hB : Tendsto (fun t ↦ B t / t) (𝓝[>] 0) (𝓝 (g' * rhs)))
    (hineq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ A t + B t ≤ g (d t) - g b) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), rhs - ε < (d t - b) / t := by
  let q : ℝ → ℝ := fun s ↦ if s = b then g' else (g s - g b) / (s - b)
  have hq_slope : Tendsto q (𝓝 b) (𝓝 g') := by
    rw [Metric.tendsto_nhds_nhds]; intro η hη
    obtain ⟨δ, hδ, hsub⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (hasDerivAt_iff_tendsto_slope.1 hgd) η hη
    refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩
    by_cases hsb : s = b
    · subst hsb; simpa [q] using hη
    · simpa [q, hsb, slope_def_field] using hsub hsb hs
  have hq_lim : Tendsto (fun t ↦ q (d t)) (𝓝[>] 0) (𝓝 g') := hq_slope.comp hd_lim
  have h_rhs_lim : Tendsto (fun t ↦ (A t / t + B t / t) / q (d t)) (𝓝[>] 0) (𝓝 rhs) := by
    have hdiv := (hA.add hB).div hq_lim hg'.ne'
    rw [zero_add, mul_div_cancel_left₀ _ hg'.ne'] at hdiv; exact hdiv.congr fun _ ↦ rfl
  filter_upwards [hineq, hq_lim.eventually (lt_mem_nhds (half_lt_self hg')),
    h_rhs_lim.eventually (lt_mem_nhds (by linarith : rhs - ε < rhs))] with
    t ⟨ht0, h_ab⟩ hq_lt h_rhs_lt
  have hq_pos : 0 < q (d t) := (half_pos hg').trans hq_lt
  have hg_diff : (d t - b) * q (d t) = g (d t) - g b := by
    by_cases hdb : d t = b
    · simp [q, hdb]
    · simp only [q, ite_eq_right (fun heq ↦ absurd heq hdb)]; field_simp [sub_ne_zero.2 hdb]
  have h1 : (A t + B t) / t / q (d t) ≤ (d t - b) * q (d t) / t / q (d t) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h_ab.trans hg_diff.symm.le) ht0.le)
      hq_pos.le
  have h_lhs : (A t + B t) / t / q (d t) = (A t / t + B t / t) / q (d t) := by rw [add_div]
  have h_rhs : (d t - b) * q (d t) / t / q (d t) = (d t - b) / t := by
    field_simp [ht0.ne', hq_pos.ne']
  linarith

/-- First variation formula in a $\mathrm{CAT}(\kappa)$ space: for $y \ne x$, $z \ne x$ with
`edist x y < catKappaDiameter κ` and `edist x z < catKappaDiameter κ`, and any minimizing
geodesic segment $\gamma$ from $x$ to $y$,
$\frac{d(\gamma(t), z) - d(x, z)}{t} \to -\frac{\langle \log_x y, \log_x z \rangle}{d(x, z)}$
as $t \to 0^+$. -/
theorem tendsto_dist_sub_div_of_isGeodesicSegment {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {x y z : X} (hyx : y ≠ x) (hzx : z ≠ x)
    (hy : edist x y < catKappaDiameter κ) (hz : edist x z < catKappaDiameter κ)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    Tendsto (fun t : ℝ ↦ (dist (γ t) z - dist x z) / t) (𝓝[>] 0)
      (𝓝 (-TangentCone.inner (tangentLog κ h x y) (tangentLog κ h x z) / dist x z)) := by
  obtain ⟨σ, hσ⟩ := h.2.1 x z hz
  set γu := UnitGeodesicGerm.ofIsGeodesicSegment hyx hγ
  set σu := UnitGeodesicGerm.ofIsGeodesicSegment hzx hσ
  set a : ℝ := dist x y; set b : ℝ := dist x z
  have ha : 0 < a := dist_pos.2 (Ne.symm hyx); have hb : 0 < b := dist_pos.2 (Ne.symm hzx)
  set θ : ℝ := alexandrovAngle γu σu
  have hinner : -TangentCone.inner (tangentLog κ h x y) (tangentLog κ h x z) / b =
      -(a * Real.cos θ) := by
    rw [inner_tangentLog h hyx hzx hy hz hγ hσ]
    change -(a * b * Real.cos θ) / b = -(a * Real.cos θ); field_simp [hb.ne']
  rw [hinner, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcos_lim : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos x (γu q.1) (σu q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
    have hang :=
      (UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace h γu σu).tendsto_alexandrovAngle
    exact ((Real.continuous_cos.tendsto θ).comp hang).congr fun q ↦ by
      rw [Function.comp_apply, γu.apply_zero, cos_comparisonAngle]
  set η : ℝ := ε / (4 * a); have hη : 0 < η := by positivity
  obtain ⟨δ_c, hδ_c, hsub_c⟩ := eventually_Ioo_prod_of_nhdsWithin_Ioi
    (hcos_lim.eventually (Metric.ball_mem_nhds _ hη))
  set r₀ : ℝ := min (δ_c / 2) (min a b); have hr₀ : 0 < r₀ := lt_min (half_pos hδ_c) (lt_min ha hb)
  have hr₀_a : r₀ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_b : r₀ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hr₀_δ : r₀ < δ_c := (min_le_left _ _).trans_lt (half_lt_self hδ_c)
  set u₀ : ℝ := r₀ / b; have hu₀ : u₀ ∈ Ioc 0 1 := ⟨div_pos hr₀ hb, (div_le_one hb).2 hr₀_b⟩
  have h_le_Icc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 := le_inf nhdsWithin_le_nhds
    (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have hid_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg_cont : ContinuousWithinAt γ (Icc 0 1) 0 := hγ.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hcont_dz : Tendsto (fun t : ℝ ↦ dist (γ t) z) (𝓝[>] 0) (𝓝 b) := by
    simpa only [hγ.source, b] using
      (hg_cont.tendsto.mono_left h_le_Icc).dist (tendsto_const_nhds (x := z))
  have ht_small_ub : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (dist (γ t) z - b) / t < -(a * Real.cos θ) + ε := by
    have hdx2 : dist x (σ u₀) = r₀ := by
      rw [hσ.dist_source_apply (Ioc_subset_Icc_self hu₀)]
      dsimp only [u₀]; rw [div_mul_cancel₀ _ (dist_pos.2 (Ne.symm hzx)).ne']
    have hcont_t : Tendsto (fun t : ℝ ↦ dist (γ t) (σ u₀)) (𝓝[>] 0) (𝓝 r₀) := by
      rw [← hdx2]
      simpa only [hγ.source] using
        (hg_cont.tendsto.mono_left h_le_Icc).dist (tendsto_const_nhds (x := σ u₀))
    have h_ratio_lim : Tendsto (fun t : ℝ ↦
        (t * a ^ 2 - 2 * a * r₀ * Real.cos θ) / (dist (γ t) (σ u₀) + r₀))
        (𝓝[>] 0) (𝓝 (-(a * Real.cos θ))) := by
      have hval : (0 * a ^ 2 - 2 * a * r₀ * Real.cos θ) / (r₀ + r₀) = -(a * Real.cos θ) := by
        field_simp [hr₀.ne']; ring
      have hlim : Tendsto (fun t : ℝ ↦
          (t * a ^ 2 - 2 * a * r₀ * Real.cos θ) / (dist (γ t) (σ u₀) + r₀))
          (𝓝[>] 0) (𝓝 ((0 * a ^ 2 - 2 * a * r₀ * Real.cos θ) / (r₀ + r₀))) :=
        ((hid_lim.mul_const (a ^ 2)).sub
          (tendsto_const_nhds (x := 2 * a * r₀ * Real.cos θ))).div
          (hcont_t.add (tendsto_const_nhds (x := r₀))) (by positivity)
      simpa only [hval] using hlim
    have hIoc_t : Ioc (0 : ℝ) (r₀ / a) ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT (div_pos hr₀ ha)) Ioo_subset_Ioc_self
    filter_upwards [hIoc_t, h_ratio_lim.eventually (gt_mem_nhds (by linarith :
        -(a * Real.cos θ) < -(a * Real.cos θ) + ε / 2))] with t ht hratio
    have ht1 : t ≤ 1 := ht.2.trans ((div_le_one ha).2 hr₀_a)
    have ht_tri : dist (γ t) z - b ≤ dist (γ t) (σ u₀) - r₀ := by
      have h1 := dist_triangle (γ t) (σ u₀) z
      have h2 := hσ.dist_apply_target (Ioc_subset_Icc_self hu₀)
      have h3 : (1 - u₀) * b = b - r₀ := by simp only [u₀]; field_simp [hb.ne']
      linarith
    have h_cos_bound : |comparisonCos x (γ t) (σ u₀) - Real.cos θ| < η := by
      have h1 : γu (t * a) = γ t := by
        dsimp only [γu, UnitGeodesicGerm.ofIsGeodesicSegment_apply]
        change γ (t * a / a) = γ t; rw [mul_div_cancel_right₀ _ ha.ne']
      have h2 : σu r₀ = σ u₀ := by simp [σu, UnitGeodesicGerm.ofIsGeodesicSegment_apply, u₀, b]
      rw [← h1, ← h2]
      exact hsub_c _ ⟨mul_pos ht.1 ha, ((le_div_iff₀ ha).1 ht.2).trans_lt hr₀_δ⟩ _ ⟨hr₀, hr₀_δ⟩
    have h_law : dist (γ t) (σ u₀) ^ 2 - r₀ ^ 2 =
        t ^ 2 * a ^ 2 - 2 * t * a * r₀ * comparisonCos x (γ t) (σ u₀) := by
      rw [comparisonCos_def, hγ.dist_source_apply ⟨ht.1.le, ht1⟩, hdx2]
      have ha' : dist x y ≠ 0 := ha.ne'
      change _ = _; dsimp only [a]; field_simp [ht.1.ne', ha', hr₀.ne']; ring
    have hden_pos : 0 < dist (γ t) (σ u₀) + r₀ := by positivity
    have h_id : (dist (γ t) (σ u₀) - r₀) / t =
        (t * a ^ 2 - 2 * a * r₀ * comparisonCos x (γ t) (σ u₀)) /
          (dist (γ t) (σ u₀) + r₀) := by
      rw [div_eq_div_iff ht.1.ne' hden_pos.ne']
      have : (dist (γ t) (σ u₀) - r₀) * (dist (γ t) (σ u₀) + r₀) =
          dist (γ t) (σ u₀) ^ 2 - r₀ ^ 2 := by ring
      linarith
    have h_err : (2 * a * r₀ * |Real.cos θ - comparisonCos x (γ t) (σ u₀)|) /
        (dist (γ t) (σ u₀) + r₀) < ε / 2 := by
      have h1 : |Real.cos θ - comparisonCos x (γ t) (σ u₀)| < η := by rwa [abs_sub_comm]
      have h2 : 2 * a * r₀ * |Real.cos θ - comparisonCos x (γ t) (σ u₀)| < 2 * a * r₀ * η := by
        gcongr
      have h3 : 2 * a * r₀ * η / (dist (γ t) (σ u₀) + r₀) ≤ 2 * a * r₀ * η / r₀ :=
        div_le_div_of_nonneg_left (by positivity) hr₀
          (by linarith [dist_nonneg (x := γ t) (y := σ u₀)])
      have h4 : 2 * a * r₀ * η / r₀ = ε / 2 := by
        simp only [η]; field_simp [hr₀.ne', ha.ne']; ring
      linarith [div_lt_div_of_pos_right h2 hden_pos]
    have h_ub1 : (dist (γ t) z - b) / t ≤ (dist (γ t) (σ u₀) - r₀) / t :=
      div_le_div_of_nonneg_right ht_tri ht.1.le
    have h_ub2 : (dist (γ t) (σ u₀) - r₀) / t ≤
        (t * a ^ 2 - 2 * a * r₀ * Real.cos θ) / (dist (γ t) (σ u₀) + r₀) +
        (2 * a * r₀ * |Real.cos θ - comparisonCos x (γ t) (σ u₀)|) /
          (dist (γ t) (σ u₀) + r₀) := by
      rw [h_id, ← add_div, div_le_div_iff_of_pos_right hden_pos]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * a * r₀)
        (sub_nonneg.2 (le_abs_self (Real.cos θ - comparisonCos x (γ t) (σ u₀))))]
    linarith
  have ht_small_lb : ∀ᶠ t in 𝓝[>] (0 : ℝ), -(a * Real.cos θ) - ε < (dist (γ t) z - b) / t := by
    have h_cosK_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ t ≤ 1 ∧ comparisonCosK κ x (γ t) z ≤ Real.cos θ := by
      have h_perim_t : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t ≤ 1 ∧ edist x (γ t) + edist x z + edist (γ t) z < 2 * catKappaDiameter κ := by
        rcases le_or_gt κ 0 with hκ | hκ
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
          exact ⟨ht.2, edist_sum_lt_two_catKappaDiameter κ fun h ↦ by linarith⟩
        · have h_lt : b < Real.pi / Real.sqrt κ := by
            rw [catKappaDiameter_of_pos hκ, edist_dist] at hz
            exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).mp hz
          have h_lim : Tendsto (fun t : ℝ ↦ t * a + b + dist (γ t) z) (𝓝[>] 0) (𝓝 (2 * b)) := by
            simpa [two_mul] using ((hid_lim.mul_const a).add
              (tendsto_const_nhds (x := b))).add hcont_dz
          filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
            h_lim.eventually (gt_mem_nhds (by linarith :
              2 * b < 2 * (Real.pi / Real.sqrt κ)))] with t ht hsum
          refine ⟨ht.2, edist_sum_lt_two_catKappaDiameter κ fun _ ↦ ?_⟩
          rwa [hγ.dist_source_apply ⟨ht.1.le, ht.2⟩]
      filter_upwards [eventually_mem_nhdsWithin, h_perim_t] with t (ht0 : 0 < t) ⟨ht1, hperim⟩
      refine ⟨ht0, ht1, ?_⟩
      have hγt_eq : γu (t * a) = γ t := by
        dsimp only [γu, UnitGeodesicGerm.ofIsGeodesicSegment_apply]
        change γ (t * a / a) = γ t; rw [mul_div_cancel_right₀ _ ha.ne']
      have hσb_eq : σu b = z := by
        dsimp only [σu, UnitGeodesicGerm.ofIsGeodesicSegment_apply]
        change σ (b / b) = z; rw [div_self hb.ne', hσ.target]
      have hperim' : edist x (γu (t * a)) + edist x (σu b) + edist (γu (t * a)) (σu b) <
          2 * catKappaDiameter κ := by rwa [hγt_eq, hσb_eq]
      have hang := UnitGeodesicGerm.alexandrovAngle_le_comparisonAngleK_of_isCATKappaSpace
        h γu σu ⟨mul_pos ht0 ha, mul_le_of_le_one_left ha.le ht1⟩ ⟨hb, le_rfl⟩ hperim'
      rw [hγt_eq, hσb_eq] at hang
      rw [← cos_comparisonAngleK_of_perim_lt hperim]
      exact Real.strictAntiOn_cos.antitoneOn
        (UnitGeodesicGerm.alexandrovAngle_mem_Icc_of_isCATKappaSpace h γu σu)
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
    rcases lt_trichotomy κ 0 with hκ | rfl | hκ
    · set r : ℝ := Real.sqrt (-κ)
      have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
      have hr_eq : ∀ t : ℝ, r * (t * a) = r * a * t := fun t ↦ by ring
      have hg' : 0 < r * Real.sinh (r * b) := mul_pos hr (Real.sinh_pos_iff.2 (mul_pos hr hb))
      have hgd : HasDerivAt (fun d ↦ Real.cosh (r * d)) (r * Real.sinh (r * b)) b :=
        ((Real.hasDerivAt_cosh (r * b)).comp b ((hasDerivAt_id b).const_mul r)).congr_deriv
          (by ring)
      have h_cos_t : Tendsto (fun t : ℝ ↦
          ((Real.cosh (r * (t * a)) - 1) * Real.cosh (r * b)) / t) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (tendsto_mul_sub_div_zero (c := r * a) (Real.hasDerivAt_cosh 0)).mul_const
          (Real.cosh (r * b))
        rw [Real.sinh_zero, mul_zero, zero_mul] at h0
        exact h0.congr fun t ↦ by rw [Real.cosh_zero, ← hr_eq]; ring
      have h_sin_t : Tendsto (fun t : ℝ ↦
          -(Real.sinh (r * (t * a)) * Real.sinh (r * b) * Real.cos θ) / t) (𝓝[>] 0)
          (𝓝 (r * Real.sinh (r * b) * -(a * Real.cos θ))) := by
        have h0 := (((tendsto_mul_sub_div_zero (c := r * a) (Real.hasDerivAt_sinh 0)).mul_const
          (Real.sinh (r * b))).mul_const (Real.cos θ)).neg
        rw [show -(r * a * Real.cosh 0 * Real.sinh (r * b) * Real.cos θ) =
          r * Real.sinh (r * b) * -(a * Real.cos θ) by simp [Real.cosh_zero]; ring] at h0
        exact h0.congr fun t ↦ by rw [Real.sinh_zero, sub_zero, ← hr_eq]; ring
      refine tendsto_sub_div_of_model_lower hg' hgd hcont_dz h_cos_t h_sin_t ?_ hε
      filter_upwards [h_cosK_le] with t ⟨ht0, ht1, hcosK⟩
      refine ⟨ht0, ?_⟩
      rw [comparisonCosK_of_neg hκ, hγ.dist_source_apply ⟨ht0.le, ht1⟩] at hcosK
      have hsh_pos : 0 < Real.sinh (r * (t * a)) * Real.sinh (r * b) :=
        mul_pos (Real.sinh_pos_iff.2 (mul_pos hr (mul_pos ht0 ha)))
          (Real.sinh_pos_iff.2 (mul_pos hr hb))
      linarith [(div_le_iff₀ hsh_pos).1 hcosK]
    · have h_rhs_lim : Tendsto (fun t : ℝ ↦ (-2 * a * b * Real.cos θ + t * a ^ 2) /
          (dist (γ t) z + b)) (𝓝[>] 0) (𝓝 (-(a * Real.cos θ))) := by
        have hval : (-2 * a * b * Real.cos θ + 0 * a ^ 2) / (b + b) = -(a * Real.cos θ) := by
          field_simp [hb.ne']; ring
        have hlim : Tendsto (fun t : ℝ ↦ (-2 * a * b * Real.cos θ + t * a ^ 2) /
            (dist (γ t) z + b)) (𝓝[>] 0) (𝓝 ((-2 * a * b * Real.cos θ + 0 * a ^ 2) / (b + b))) :=
          ((tendsto_const_nhds (x := -2 * a * b * Real.cos θ)).add
            (hid_lim.mul_const (a ^ 2))).div (hcont_dz.add (tendsto_const_nhds (x := b)))
            (by positivity)
        simpa only [hval] using hlim
      filter_upwards [h_cosK_le, h_rhs_lim.eventually (lt_mem_nhds (by linarith :
        -(a * Real.cos θ) - ε < -(a * Real.cos θ)))] with t ⟨ht0, ht1, hcosK⟩ hrhs
      rw [comparisonCosK_zero, comparisonCos_def, hγ.dist_source_apply ⟨ht0.le, ht1⟩] at hcosK
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * (t * a) * b)).1 hcosK
      have hden_dz : 0 < dist (γ t) z + b := by positivity
      have hdiff : (dist (γ t) z - b) * (dist (γ t) z + b) = dist (γ t) z ^ 2 - b ^ 2 := by ring
      have h1 : (-2 * a * b * Real.cos θ + t * a ^ 2) / (dist (γ t) z + b) ≤
          (dist (γ t) z - b) / t := by rw [div_le_div_iff₀ hden_dz ht0]; linarith
      linarith
    · set r : ℝ := Real.sqrt κ
      have hr : 0 < r := Real.sqrt_pos.2 hκ
      have hr_eq : ∀ t : ℝ, r * (t * a) = r * a * t := fun t ↦ by ring
      have hrb_lt : r * b < Real.pi := by
        rw [catKappaDiameter_of_pos hκ, edist_dist] at hz
        have hb_lt := (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hr)).mp hz
        rw [mul_comm]; exact (lt_div_iff₀ hr).mp hb_lt
      have hsin_b : 0 < Real.sin (r * b) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hb) hrb_lt
      have hg' : 0 < r * Real.sin (r * b) := mul_pos hr hsin_b
      have hgd : HasDerivAt (fun d ↦ -Real.cos (r * d)) (r * Real.sin (r * b)) b :=
        (((Real.hasDerivAt_cos (r * b)).comp b ((hasDerivAt_id b).const_mul r)).neg).congr_deriv
          (by ring)
      have h_cos_t : Tendsto (fun t : ℝ ↦
          ((1 - Real.cos (r * (t * a))) * Real.cos (r * b)) / t) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (tendsto_mul_sub_div_zero (c := r * a) (Real.hasDerivAt_cos 0)).neg.mul_const
          (Real.cos (r * b))
        rw [Real.sin_zero, neg_zero, mul_zero, neg_zero, zero_mul] at h0
        exact h0.congr fun t ↦ by rw [Real.cos_zero, ← hr_eq]; ring
      have h_sin_t : Tendsto (fun t : ℝ ↦
          -(Real.sin (r * (t * a)) * Real.sin (r * b) * Real.cos θ) / t) (𝓝[>] 0)
          (𝓝 (r * Real.sin (r * b) * -(a * Real.cos θ))) := by
        have h0 := (((tendsto_mul_sub_div_zero (c := r * a) (Real.hasDerivAt_sin 0)).mul_const
          (Real.sin (r * b))).mul_const (Real.cos θ)).neg
        rw [show -(r * a * Real.cos 0 * Real.sin (r * b) * Real.cos θ) =
          r * Real.sin (r * b) * -(a * Real.cos θ) by simp [Real.cos_zero]; ring] at h0
        exact h0.congr fun t ↦ by rw [Real.sin_zero, sub_zero, ← hr_eq]; ring
      have hev_ta_pi : ∀ᶠ t in 𝓝[>] (0 : ℝ), r * (t * a) < Real.pi := by
        have h0 : Tendsto (fun t : ℝ ↦ r * (t * a)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((hid_lim.mul_const a).const_mul r)
        exact h0.eventually (gt_mem_nhds Real.pi_pos)
      refine tendsto_sub_div_of_model_lower hg' hgd hcont_dz h_cos_t h_sin_t ?_ hε
      filter_upwards [h_cosK_le, hev_ta_pi] with t ⟨ht0, ht1, hcosK⟩ hta_pi
      refine ⟨ht0, ?_⟩
      rw [comparisonCosK_def] at hcosK
      simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte, hγ.dist_source_apply ⟨ht0.le, ht1⟩] at hcosK
      have hsin_ta : 0 < Real.sin (r * (t * a)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hr (mul_pos ht0 ha)) hta_pi
      linarith [(div_le_iff₀ (mul_pos hsin_ta hsin_b)).1 hcosK]
  obtain ⟨δ, hδ, hsub⟩ :=
    TangentCone.eventually_Ioo_of_nhdsWithin_Ioi (ht_small_ub.and ht_small_lb)
  refine ⟨δ, hδ, fun {t} ht hdist ↦ ?_⟩
  obtain ⟨hub, hlb⟩ :=
    hsub t ⟨ht, by simpa [Real.dist_eq, abs_of_pos (show 0 < t from ht)] using hdist⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end TangentLog

/-! ### 4. Nontriviality Witnesses on $\mathbb{R}$ and $\mathbb{R}^2$ -/

section Witnesses

/-- Concrete witness on $\mathbb{R}$ (which is $\mathrm{CAT}(\kappa)$ for every
$\kappa \in \mathbb{R}$): the tangent cone at $0$ is nontrivial for every $\kappa \in \mathbb{R}$,
with $\log_0(r)$ and $\log_0(-r)$ at radius $r = (\sqrt{|\kappa|} + 1)^{-1}$ having norm $r$,
inner product $-r^2$, and distance $2r$. -/
theorem tangentCone_real_witness (κ : ℝ) :
    let h := isCATKappaSpace_real κ
    let r : ℝ := 1 / (Real.sqrt |κ| + 1)
    let vpos := tangentLog κ h (0 : ℝ) r
    let vneg := tangentLog κ h (0 : ℝ) (-r)
    vpos.norm = r ∧ vneg.norm = r ∧
      TangentCone.inner vpos vneg = -(r ^ 2) ∧ dist vpos vneg = 2 * r ∧ vpos ≠ vneg := by
  intro h r vpos vneg
  have hr : 0 < r := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have hmr_ne : -r ≠ 0 := neg_ne_zero.2 hr_ne
  have hd1 : dist (0 : ℝ) r = r := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr]
  have hd2 : dist (0 : ℝ) (-r) = r := by rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos hr]
  have hdr_pos : edist (0 : ℝ) r < catKappaDiameter κ := by
    rcases le_or_gt κ 0 with hκ | hκ
    · rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top _ _
    · rw [catKappaDiameter_of_pos hκ, edist_dist, hd1]
      refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2 ?_
      have hsr := Real.sqrt_pos.2 hκ
      have hr_lt : r < 1 / Real.sqrt κ := by
        simp only [r, abs_of_pos hκ]; exact one_div_lt_one_div_of_lt hsr (by linarith)
      exact hr_lt.trans (div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) hsr)
  have hdr_neg : edist (0 : ℝ) (-r) < catKappaDiameter κ := by
    simpa [edist_dist, hd1, hd2] using hdr_pos
  have hn_pos : vpos.norm = r := by rw [norm_tangentLog h hdr_pos, hd1]
  have hn_neg : vneg.norm = r := by rw [norm_tangentLog h hdr_neg, hd2]
  let γ₁ : ℝ → ℝ := fun t ↦ t * r
  let γ₂ : ℝ → ℝ := fun t ↦ t * (-r)
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ 0 r :=
    { source := zero_mul r, target := one_mul r, dist_eq := fun s _ t _ ↦ by
        rw [hd1, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hr] }
  have hγ₂ : TauCeti.IsGeodesicSegment γ₂ 0 (-r) :=
    { source := zero_mul (-r), target := one_mul (-r), dist_eq := fun s _ t _ ↦ by
        rw [hd2, Real.dist_eq, ← sub_mul, abs_mul, abs_neg, abs_of_pos hr] }
  have hang : alexandrovAngle (UnitGeodesicGerm.ofIsGeodesicSegment hr_ne hγ₁)
      (UnitGeodesicGerm.ofIsGeodesicSegment hmr_ne hγ₂) = Real.pi := by
    refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
      ⟨s, t⟩ ⟨(hs : 0 < s), (ht : 0 < t)⟩
    symm
    simp only [UnitGeodesicGerm.ofIsGeodesicSegment_apply, γ₁, γ₂, hd1, hd2,
      div_mul_cancel₀ _ hr_ne]
    rw [show (t / r) * (-r) = -t by field_simp [hr_ne],
      comparisonAngle_eq_pi_iff hs.ne' (neg_ne_zero.2 ht.ne'), Real.dist_eq, Real.dist_eq,
      Real.dist_eq, sub_neg_eq_add, sub_zero, zero_sub, neg_neg, abs_of_pos hs, abs_of_pos ht,
      abs_of_pos (add_pos hs ht)]
  have hi : TangentCone.inner vpos vneg = -(r ^ 2) := by
    rw [inner_tangentLog h hr_ne hmr_ne hdr_pos hdr_neg hγ₁ hγ₂, hang, Real.cos_pi, hd1, hd2]; ring
  have hd : dist vpos vneg = 2 * r := by
    have hi_def := hi; rw [TangentCone.inner_def, hn_pos, hn_neg] at hi_def
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 (by linarith)
  exact ⟨hn_pos, hn_neg, hi, hd, fun heq ↦ by rw [heq, dist_self] at hd; linarith⟩

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the tangent cone at $0$ is nontrivial, with
orthogonal unit coordinate vectors $\log_0(e_0)$ and $\log_0(e_1)$ satisfying
$\langle \log_0 e_0, \log_0 e_1 \rangle = 0$ and $d(\log_0 e_0, \log_0 e_1) = \sqrt{2}$. -/
theorem tangentCone_euclidean_fin2_witness :
    let h : IsCATKappaSpace 0 (EuclideanSpace ℝ (Fin 2)) :=
      isCATKappaSpace_zero_iff.2 ⟨inferInstance, inferInstance⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let v₀ := tangentLog 0 h 0 e₀
    let v₁ := tangentLog 0 h 0 e₁
    v₀.norm = 1 ∧ v₁.norm = 1 ∧
      TangentCone.inner v₀ v₁ = 0 ∧ dist v₀ v₁ = Real.sqrt 2 ∧ v₀ ≠ v₁ := by
  intro h e₀ e₁ v₀ v₁
  have he0 : e₀ ≠ 0 := fun hq ↦ by simpa [e₀] using congrArg (fun x : _ ↦ x 0) hq
  have he1 : e₁ ≠ 0 := fun hq ↦ by simpa [e₁] using congrArg (fun x : _ ↦ x 1) hq
  have hd0 : edist (0 : EuclideanSpace ℝ (Fin 2)) e₀ < catKappaDiameter 0 := by simp
  have hd1 : edist (0 : EuclideanSpace ℝ (Fin 2)) e₁ < catKappaDiameter 0 := by simp
  have hn0 : v₀.norm = 1 := by rw [norm_tangentLog h hd0, dist_zero_left]; simp [e₀]
  have hn1 : v₁.norm = 1 := by rw [norm_tangentLog h hd1, dist_zero_left]; simp [e₁]
  have hne0 : ‖e₀‖ = 1 := by simp [e₀]
  have hne1 : ‖e₁‖ = 1 := by simp [e₁]
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₁
  have hγ₀ : TauCeti.IsGeodesicSegment γ₀ 0 e₀ :=
    { source := zero_smul ℝ e₀, target := one_smul ℝ e₀, dist_eq := fun s _ t _ ↦ by
        rw [dist_zero_left, hne0, mul_one, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          hne0, mul_one] }
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ 0 e₁ :=
    { source := zero_smul ℝ e₁, target := one_smul ℝ e₁, dist_eq := fun s _ t _ ↦ by
        rw [dist_zero_left, hne1, mul_one, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          hne1, mul_one] }
  have hang : alexandrovAngle (UnitGeodesicGerm.ofIsGeodesicSegment he0 hγ₀)
      (UnitGeodesicGerm.ofIsGeodesicSegment he1 hγ₁) = Real.pi / 2 := by
    refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
      ⟨s, t⟩ ⟨(hs : 0 < s), (ht : 0 < t)⟩
    symm
    have hde0 : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by simp [e₀]
    have hde1 : dist (0 : EuclideanSpace ℝ (Fin 2)) e₁ = 1 := by simp [e₁]
    simp only [UnitGeodesicGerm.ofIsGeodesicSegment_apply, γ₀, γ₁, hde0, hde1, div_one, zero_smul]
    rw [comparisonAngle_eq_innerProduct_angle, sub_zero, sub_zero,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht, InnerProductGeometry.angle,
      show ⟪e₀, e₁⟫ = 0 by simp [e₀, e₁, PiLp.inner_apply], zero_div, Real.arccos_zero]
  have hi : TangentCone.inner v₀ v₁ = 0 := by
    rw [inner_tangentLog h he0 he1 hd0 hd1 hγ₀ hγ₁, hang, Real.cos_pi_div_two, mul_zero]
  have hd : dist v₀ v₁ = Real.sqrt 2 := by
    have hi_def := hi; rw [TangentCone.inner_def, hn0, hn1] at hi_def
    rw [← show dist v₀ v₁ ^ 2 = 2 by linarith, Real.sqrt_sq dist_nonneg]
  exact ⟨hn0, hn1, hi, hd, fun heq ↦ by
    rw [heq, dist_self] at hd; linarith [Real.sqrt_pos.2 two_pos]⟩

end Witnesses

end Metric
