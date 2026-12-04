module

public import PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import TauCeti.Topology.MetricSpace.CBBZero

/-!
# Comparison Angle Antitonicity, Four-Point Characterization, and Witnesses in $\mathrm{CBB}(0)$

This module establishes the coordinatewise antitonicity of Euclidean comparison angles, the
supremum formula and adjacent-angle identity for Alexandrov angles, the four-point comparison-angle
characterization of $\mathrm{CBB}(0)$ geodesic spaces, and explicit nontrivial witnesses:

- Coordinatewise monotonicity of the Euclidean comparison cosine
  (`Metric.comparisonCos_mono_of_isCBBZeroSpace`), coordinatewise antitonicity of the Euclidean
  comparison angle (`Metric.comparisonAngle_anti_of_isCBBZeroSpace`), existence
  (`Metric.hasAlexandrovAngle_of_isCBBZeroSpace`), and supremum formula
  (`Metric.alexandrovAngle_eq_sSup_of_isCBBZeroSpace`) in $\mathrm{CBB}(0)$ spaces.
- Adjacent-angle identity along interior branch geodesics (`Metric.alexandrovAngle_add_eq_pi`) and
  the Alexandrov four-point angle-sum characterization of $\mathrm{CBB}(0)$ spaces
  (`TauCeti.isCBBZeroSpace_iff_comparisonAngle_sum_le`).
- Explicit nontrivial witnesses on $\mathbb{R}$ and on $\mathbb{R} \times \mathbb{R}$ (with the
  supremum metric), including minimizing geodesics without an Alexandrov angle and a four-point
  configuration whose comparison angles sum to $3\pi > 2\pi$.

## Main declarations

- `Metric.comparisonCos_mono_of_isCBBZeroSpace`, `Metric.comparisonAngle_anti_of_isCBBZeroSpace`,
  `Metric.hasAlexandrovAngle_of_isCBBZeroSpace`,
  `Metric.alexandrovAngle_eq_sSup_of_isCBBZeroSpace`: $\mathrm{CBB}(0)$ antitonicity, existence,
  and supremum formula for Alexandrov angles.
- `Metric.comparisonAngle_le_alexandrovAngle_of_isCBBZeroSpace`,
  `Metric.comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace`,
  `Metric.alexandrovAngle_mem_Icc_of_isCBBZeroSpace`,
  `Metric.alexandrovAngle_triangle_of_isCBBZeroSpace`, `Metric.alexandrovAngle_add_eq_pi`:
  lower bounds, triangle inequality, and supplementary adjacent angles in $\mathrm{CBB}(0)$ spaces.
- `TauCeti.isCBBZeroSpace_iff_comparisonAngle_sum_le`: four-point comparison-angle characterization
  of $\mathrm{CBB}(0)$ geodesic spaces.
- `Metric.comparisonAngle_real_zero_neg_one_one`, `Metric.comparisonAngle_real_zero_one_two`,
  `Metric.hasAlexandrovAngle_real_lineMap`, `Metric.not_hasAlexandrovAngle_real_prod_geodesics`,
  `Metric.comparisonAngle_sum_gt_two_pi_real_prod`,
  `Metric.exists_comparisonAngle_sum_gt_two_pi_real_prod`: nontrivial positive and negative
  witnesses.
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Antitonicity, Supremum Formula, and Adjacent Angles in $\mathrm{CBB}(0)$ Spaces -/

section OrderLimits

private lemma tendsto_nhdsGT_prod_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun u : ℝ ↦ (u * c₁, u * c₂)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
  have hmul : ∀ {c : ℝ}, 0 < c → Tendsto (fun u : ℝ ↦ u * c) (𝓝[>] 0) (𝓝[>] 0) := fun hc ↦
    tendsto_nhdsWithin_iff.2
      ⟨by simpa only [zero_mul] using
          (Continuous.tendsto (f := fun u : ℝ ↦ u * _) (by fun_prop) 0).mono_left
            nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos hu hc⟩
  exact (hmul hc₁).prodMk (hmul hc₂)

private lemma tendsto_nhdsGT_prod_sSup_of_anti {g : ℝ × ℝ → ℝ}
    (hbdd : ∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, g q ≤ Real.pi)
    (hanti : ∀ q₁ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ∀ q₂ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        q₁.1 ≤ q₂.1 → q₁.2 ≤ q₂.2 → g q₂ ≤ g q₁) :
    Tendsto g (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sSup (g '' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)))) := by
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hS_ne : (g '' S).Nonempty := ⟨g (1, 1), (1, 1), ⟨⟨zero_lt_one, le_rfl⟩,
    ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩
  have hS_bdd : BddAbove (g '' S) := ⟨Real.pi, by rintro _ ⟨q, hq, rfl⟩; exact hbdd q hq⟩
  have hIoc : ∀ {r : ℝ}, 0 < r → Ioc (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := fun hr ↦
    mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Ioc_self
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hS_ne ha
    filter_upwards [Filter.prod_mem_prod (hIoc hq₀.1.1) (hIoc hq₀.2.1)] with q hq
    have hqS : q ∈ S := ⟨⟨hq.1.1, hq.1.2.trans hq₀.1.2⟩, ⟨hq.2.1, hq.2.2.trans hq₀.2.2⟩⟩
    exact hgt.trans_le (hanti q hqS q₀ hq₀ hq.1.2 hq.2.2)
  · filter_upwards [Filter.prod_mem_prod (hIoc one_pos) (hIoc one_pos)] with q hq
    exact (le_csSup hS_bdd ⟨q, hq, rfl⟩).trans_lt hb

end OrderLimits

section CBBZero

variable {X : Type*} [MetricSpace X] [TauCeti.IsCBBZeroSpace X]

private lemma comparisonCos_mono_left_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') :
    comparisonCos p (γ s) (σ t) ≤ comparisonCos p (γ s') (σ t) := by
  have ha : 0 < dist p x := dist_pos.2 hx.symm
  have hb : 0 < dist p y := dist_pos.2 hy.symm
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hs'I : s' ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs'
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  set r := s / s'
  have hrpos : 0 < r := div_pos hs.1 hs'.1
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hrpos.le, (div_le_one hs'.1).2 hss'⟩
  have hsr : r * s' = s := div_mul_cancel₀ s hs'.1.ne'
  have hτ := hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) hs'I
  rw [hγ.source] at hτ
  have hline : AffineMap.lineMap (0 : ℝ) s' r = s := by
    rw [AffineMap.lineMap_apply_ring', ← hsr]; ring
  have hcbb := hτ.le_dist_sq (σ t) hrI
  rw [hline, dist_comm (σ t) (γ s), dist_comm (σ t) p, dist_comm (σ t) (γ s'),
    hγ.dist_source_apply hs'I, hσ.dist_source_apply htI] at hcbb
  have hs_sq : (s * dist p x) ^ 2 = r ^ 2 * (s' * dist p x) ^ 2 := by rw [← hsr]; ring
  have hnum :
      (s * dist p x) ^ 2 + (t * dist p y) ^ 2 - dist (γ s) (σ t) ^ 2 ≤
        r * ((s' * dist p x) ^ 2 + (t * dist p y) ^ 2 - dist (γ s') (σ t) ^ 2) := by
    rw [hs_sq]; nlinarith
  rw [comparisonCos_def, comparisonCos_def, hγ.dist_source_apply hs'I, hγ.dist_source_apply hsI,
    hσ.dist_source_apply htI,
    div_le_div_iff₀ (mul_pos (mul_pos two_pos (mul_pos hs.1 ha)) (mul_pos ht.1 hb))
      (mul_pos (mul_pos two_pos (mul_pos hs'.1 ha)) (mul_pos ht.1 hb)),
    show 2 * (s * dist p x) * (t * dist p y) = r * (2 * (s' * dist p x) * (t * dist p y)) by
      rw [← hsr]; ring]
  nlinarith [mul_pos (mul_pos two_pos (mul_pos hs'.1 ha)) (mul_pos ht.1 hb)]

/-- In a $\mathrm{CBB}(0)$ space, the Euclidean comparison cosine along nondegenerate geodesic
segments $\gamma, \sigma$ issuing from $p$ is coordinatewise nondecreasing on $(0, 1]^2$. -/
theorem comparisonCos_mono_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonCos p (γ s) (σ t) ≤ comparisonCos p (γ s') (σ t') := by
  calc
    comparisonCos p (γ s) (σ t) ≤ comparisonCos p (γ s') (σ t) :=
      comparisonCos_mono_left_of_isCBBZeroSpace hx hy hγ hσ hs hs' ht hss'
    _ = comparisonCos p (σ t) (γ s') := comparisonCos_comm _ _ _
    _ ≤ comparisonCos p (σ t') (γ s') :=
      comparisonCos_mono_left_of_isCBBZeroSpace hy hx hσ hγ ht ht' hs' htt'
    _ = comparisonCos p (γ s') (σ t') := comparisonCos_comm _ _ _

/-- In a $\mathrm{CBB}(0)$ space, the Euclidean comparison angle
$\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$ along nondegenerate geodesic segments $\gamma, \sigma$
issuing from $p$ is coordinatewise nonincreasing on $(0, 1]^2$. -/
theorem comparisonAngle_anti_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonAngle p (γ s') (σ t') ≤ comparisonAngle p (γ s) (σ t) := by
  rw [comparisonAngle_def, comparisonAngle_def]
  exact Real.arccos_le_arccos
    (comparisonCos_mono_of_isCBBZeroSpace hx hy hγ hσ hs hs' ht ht' hss' htt')

private lemma tendsto_comparisonAngle_sSup_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sSup ((fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2)) ''
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)))) :=
  tendsto_nhdsGT_prod_sSup_of_anti
    (fun q _ ↦ comparisonAngle_le_pi p (γ q.1) (σ q.2))
    (fun _ hq₁ _ hq₂ h₁ h₂ ↦
      comparisonAngle_anti_of_isCBBZeroSpace hx hy hγ hσ hq₁.1 hq₂.1 hq₁.2 hq₂.2 h₁ h₂)

/-- Every pair of nondegenerate minimizing geodesic segments starting at $p$ in a $\mathrm{CBB}(0)$
space admits an Alexandrov angle. -/
theorem hasAlexandrovAngle_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    HasAlexandrovAngle γ σ :=
  hasAlexandrovAngle_iff.2
    ⟨_, (tendsto_comparisonAngle_sSup_of_isCBBZeroSpace hx hy hγ hσ).congr fun _ ↦ by
      rw [hγ.source]⟩

/-- In a $\mathrm{CBB}(0)$ space, the Alexandrov angle between nondegenerate minimizing geodesic
segments $\gamma, \sigma$ starting at $p$ equals the supremum of
$\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$ over $(s, t) \in (0, 1]^2$. -/
theorem alexandrovAngle_eq_sSup_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    alexandrovAngle γ σ =
      sSup ((fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2)) ''
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
  alexandrovAngle_eq_of_tendsto
    ((tendsto_comparisonAngle_sSup_of_isCBBZeroSpace hx hy hγ hσ).congr fun _ ↦ by
      rw [hγ.source])

/-- In a $\mathrm{CBB}(0)$ space, the comparison angle $\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$
is bounded above by the Alexandrov angle at $p$ for all $s, t \in (0, 1]$. -/
theorem comparisonAngle_le_alexandrovAngle_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    comparisonAngle p (γ s) (σ t) ≤ alexandrovAngle γ σ := by
  rw [alexandrovAngle_eq_sSup_of_isCBBZeroSpace hx hy hγ hσ]
  exact le_csSup ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _⟩
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩

/-- In a $\mathrm{CBB}(0)$ space, the endpoint comparison angle $\tilde{\angle}_0(x p y)$ is at most
the Alexandrov angle between nondegenerate minimizing geodesics from $p$ to $x$ and $y$. -/
theorem comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    comparisonAngle p x y ≤ alexandrovAngle γ σ := by
  simpa only [hγ.target, hσ.target] using
    comparisonAngle_le_alexandrovAngle_of_isCBBZeroSpace hx hy hγ hσ
      ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩

/-- In a $\mathrm{CBB}(0)$ space, the Alexandrov angle between nondegenerate minimizing geodesics
issuing from $p$ lies in $[0, \pi]$. -/
theorem alexandrovAngle_mem_Icc_of_isCBBZeroSpace {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    alexandrovAngle γ σ ∈ Icc 0 Real.pi :=
  (hasAlexandrovAngle_of_isCBBZeroSpace hx hy hγ hσ).alexandrovAngle_mem_Icc

/-- Triangle inequality for Alexandrov angles in $\mathrm{CBB}(0)$ spaces without explicit
angle-existence hypotheses. -/
theorem alexandrovAngle_triangle_of_isCBBZeroSpace {p x₁ x₂ x₃ : X} {γ₁ γ₂ γ₃ : ℝ → X}
    (hx₁ : x₁ ≠ p) (hx₂ : x₂ ≠ p) (hx₃ : x₃ ≠ p)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ p x₁)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ p x₂)
    (hγ₃ : TauCeti.IsGeodesicSegment γ₃ p x₃) :
    alexandrovAngle γ₁ γ₃ ≤ alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₃ :=
  alexandrovAngle_triangle hx₁ hx₂ hx₃ hγ₁ hγ₂ hγ₃
    (hasAlexandrovAngle_of_isCBBZeroSpace hx₁ hx₂ hγ₁ hγ₂)
    (hasAlexandrovAngle_of_isCBBZeroSpace hx₂ hx₃ hγ₂ hγ₃)
    (hasAlexandrovAngle_of_isCBBZeroSpace hx₁ hx₃ hγ₁ hγ₃)

private lemma isGeodesicSegment_left_branch {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y}
    {x y : Y} (hγ : TauCeti.IsGeodesicSegment γ x y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ ((1 - u) * t₀)) (γ t₀) x := by
  have h := hγ.comp_lineMap ht₀ (left_mem_Icc.2 zero_le_one)
  rw [hγ.source] at h
  refine h.congr fun u _ ↦ congrArg γ ?_
  rw [AffineMap.lineMap_apply_ring']; ring

private lemma isGeodesicSegment_right_branch {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y}
    {x y : Y} (hγ : TauCeti.IsGeodesicSegment γ x y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (t₀ + u * (1 - t₀))) (γ t₀) y := by
  have h := hγ.comp_lineMap ht₀ (right_mem_Icc.2 zero_le_one)
  rw [hγ.target] at h
  refine h.congr fun u _ ↦ congrArg γ ?_
  rw [AffineMap.lineMap_apply_ring']; ring

private lemma alexandrovAngle_branches_eq_pi {Y : Type*} [MetricSpace Y] {x y : Y} {γ : ℝ → Y}
    {t₀ : ℝ} (hxy : x ≠ y) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hγ : TauCeti.IsGeodesicSegment γ x y) :
    alexandrovAngle (fun u ↦ γ ((1 - u) * t₀)) (fun u ↦ γ (t₀ + u * (1 - t₀))) = Real.pi := by
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  have hL : 0 < dist x y := dist_pos.2 hxy
  apply alexandrovAngle_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIoc hIoc] with ⟨s, t⟩ ⟨hs, ht⟩
  simp only [sub_zero, one_mul] at hs ht ⊢
  have huL : (1 - s) * t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.2 hs.2) ht₀.1.le, by nlinarith [hs.1, hs.2, ht₀.1, ht₀.2]⟩
  have huR : t₀ + t * (1 - t₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, ht₀.1, ht₀.2], by nlinarith [ht.2, ht₀.2]⟩
  have hdLm : dist (γ ((1 - s) * t₀)) (γ t₀) = s * t₀ * dist x y := by
    rw [hγ.dist_eq _ huL _ ht₀I, abs_of_nonpos (by nlinarith [hs.1, ht₀.1])]; ring
  have hdRm : dist (γ t₀) (γ (t₀ + t * (1 - t₀))) = t * (1 - t₀) * dist x y := by
    rw [hγ.dist_eq _ ht₀I _ huR, abs_of_nonpos (by nlinarith [ht.1, ht₀.2])]; ring
  have hdLR : dist (γ ((1 - s) * t₀)) (γ (t₀ + t * (1 - t₀))) =
      (s * t₀ + t * (1 - t₀)) * dist x y := by
    rw [hγ.dist_eq _ huL _ huR, abs_of_nonpos (by nlinarith [hs.1, ht.1, ht₀.1, ht₀.2])]; ring
  have hL_ne : γ ((1 - s) * t₀) ≠ γ t₀ := fun heq ↦
    (mul_pos (mul_pos hs.1 ht₀.1) hL).ne (by rwa [heq, dist_self] at hdLm)
  have hR_ne : γ (t₀ + t * (1 - t₀)) ≠ γ t₀ := fun heq ↦
    (mul_pos (mul_pos ht.1 (sub_pos.2 ht₀.2)) hL).ne (by rwa [heq, dist_self] at hdRm)
  symm
  rw [comparisonAngle_eq_pi_iff hL_ne hR_ne, hdLm, hdRm, hdLR]; ring

private lemma cos_alexandrovAngle_branches_add_nonneg {x y w : X} {γ η : ℝ → X} {t₀ : ℝ}
    (hxy : x ≠ y) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hw : w ≠ γ t₀)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hη : TauCeti.IsGeodesicSegment η (γ t₀) w) :
    0 ≤ Real.cos (alexandrovAngle (fun u ↦ γ ((1 - u) * t₀)) η) +
      Real.cos (alexandrovAngle (fun u ↦ γ (t₀ + u * (1 - t₀))) η) := by
  set m := γ t₀
  set γL : ℝ → X := fun u ↦ γ ((1 - u) * t₀)
  set γR : ℝ → X := fun u ↦ γ (t₀ + u * (1 - t₀))
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  have hγL : TauCeti.IsGeodesicSegment γL m x := isGeodesicSegment_left_branch hγ ht₀I
  have hγR : TauCeti.IsGeodesicSegment γR m y := isGeodesicSegment_right_branch hγ ht₀I
  set L := dist x y
  set Lη := dist m w
  have hL : 0 < L := dist_pos.2 hxy
  have hLη : 0 < Lη := dist_pos.2 hw.symm
  have hxm : x ≠ m := fun heq ↦ by
    linarith [dist_eq_zero.2 heq, (hγ.dist_source_apply ht₀I : dist x m = t₀ * dist x y),
      mul_pos ht₀.1 hL]
  have hym : y ≠ m := fun heq ↦ by
    linarith [dist_eq_zero.2 heq.symm, (hγ.dist_apply_target ht₀I : dist m y = (1 - t₀) * dist x y),
      mul_pos (sub_pos.2 ht₀.2) hL]
  have hcL : 0 < 1 / (t₀ * L) := one_div_pos.2 (mul_pos ht₀.1 hL)
  have hcR : 0 < 1 / ((1 - t₀) * L) := one_div_pos.2 (mul_pos (sub_pos.2 ht₀.2) hL)
  have hcη : 0 < 1 / Lη := one_div_pos.2 hLη
  have hlimL :
      Tendsto
        (fun ε : ℝ ↦ Real.cos (comparisonAngle m (γL (ε * (1 / (t₀ * L)))) (η (ε * (1 / Lη)))))
        (𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γL η))) :=
    (Real.continuous_cos.continuousAt.tendsto.comp
      (((hasAlexandrovAngle_of_isCBBZeroSpace hxm hw hγL hη).tendsto_alexandrovAngle.comp
        (tendsto_nhdsGT_prod_mul hcL hcη)).congr fun _ ↦ by
        rw [Function.comp_apply, hγL.source])).congr fun _ ↦ rfl
  have hlimR :
      Tendsto
        (fun ε : ℝ ↦
          Real.cos (comparisonAngle m (γR (ε * (1 / ((1 - t₀) * L)))) (η (ε * (1 / Lη)))))
        (𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γR η))) :=
    (Real.continuous_cos.continuousAt.tendsto.comp
      (((hasAlexandrovAngle_of_isCBBZeroSpace hym hw hγR hη).tendsto_alexandrovAngle.comp
        (tendsto_nhdsGT_prod_mul hcR hcη)).congr fun _ ↦ by
        rw [Function.comp_apply, hγR.source])).congr fun _ ↦ rfl
  have hε₀ : 0 < min (min (t₀ * L) ((1 - t₀) * L)) Lη :=
    lt_min (lt_min (mul_pos ht₀.1 hL) (mul_pos (sub_pos.2 ht₀.2) hL)) hLη
  have hnb : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (hlimL.add hlimR) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hε0 : 0 < ε := hε.1
  have hεL : ε < t₀ * L := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεR : ε < (1 - t₀) * L := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεη : ε < Lη := hε.2.trans_le (min_le_right _ _)
  set xL := γL (ε * (1 / (t₀ * L)))
  set xR := γR (ε * (1 / ((1 - t₀) * L)))
  set z := η (ε * (1 / Lη))
  have ht₀_ne : t₀ ≠ 0 := ht₀.1.ne'
  have ht₀1_ne : 1 - t₀ ≠ 0 := (sub_pos.2 ht₀.2).ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hLη_ne : Lη ≠ 0 := hLη.ne'
  have hxL_eq : xL = γ (t₀ - ε / L) := congrArg γ (by field_simp)
  have hxR_eq : xR = γ (t₀ + ε / L) := congrArg γ (by field_simp)
  have huL_I : t₀ - ε / L ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_iff₀ hL).2 hεL], by linarith [ht₀.2, div_pos hε0 hL]⟩
  have huR_I : t₀ + ε / L ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₀.1, div_pos hε0 hL], by linarith [(div_lt_iff₀ hL).2 hεR]⟩
  have hz_I : ε * (1 / Lη) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by simpa [div_eq_mul_inv] using ((div_le_one hLη).2 hεη.le)⟩
  have hdxL : dist xL m = ε := by
    rw [hxL_eq, hγ.dist_eq _ huL_I _ ht₀I, abs_of_nonpos (by linarith [div_pos hε0 hL])]
    field_simp; ring
  have hdxR : dist m xR = ε := by
    rw [hxR_eq, hγ.dist_eq _ ht₀I _ huR_I, abs_of_nonpos (by linarith [div_pos hε0 hL])]
    field_simp; ring
  have hdLR : dist xL xR = 2 * ε := by
    rw [hxL_eq, hxR_eq, hγ.dist_eq _ huL_I _ huR_I, abs_of_nonpos (by linarith [div_pos hε0 hL])]
    field_simp; ring
  have hdz : dist m z = ε := by
    rw [hη.dist_source_apply hz_I]; change ε * (1 / Lη) * Lη = ε; field_simp
  have hmid := TauCeti.IsCBBZeroSpace.le_dist_sq_of_dist_eq_half (x := xL) (y := xR) (m := m)
    (by rw [hdxL, hdLR]; ring) (by rw [hdxR, hdLR]; ring) z
  rw [hdLR, dist_comm z m, hdz, dist_comm z xL, dist_comm z xR] at hmid
  rw [cos_comparisonAngle, cos_comparisonAngle, comparisonCos_def, comparisonCos_def,
    dist_comm m xL, hdxL, hdxR, hdz, ← add_div]
  exact div_nonneg (by nlinarith) (by positivity)

/-- Adjacent-angle identity in $\mathrm{CBB}(0)$ spaces: along a nondegenerate minimizing geodesic
$\gamma$ from $x$ to $y$ at an interior time $t_0 \in (0, 1)$, the Alexandrov angles made by the
two branch segments $u \mapsto \gamma((1 - u) t_0)$ and $u \mapsto \gamma(t_0 + u(1 - t_0))$ with
any nondegenerate minimizing geodesic $\eta$ starting at $\gamma(t_0)$ sum to $\pi$. -/
theorem alexandrovAngle_add_eq_pi {x y w : X} {γ η : ℝ → X} {t₀ : ℝ}
    (hxy : x ≠ y) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hw : w ≠ γ t₀)
    (hγ : TauCeti.IsGeodesicSegment γ x y)
    (hη : TauCeti.IsGeodesicSegment η (γ t₀) w) :
    alexandrovAngle (fun u ↦ γ ((1 - u) * t₀)) η +
      alexandrovAngle (fun u ↦ γ (t₀ + u * (1 - t₀))) η = Real.pi := by
  set m := γ t₀
  set γL : ℝ → X := fun u ↦ γ ((1 - u) * t₀)
  set γR : ℝ → X := fun u ↦ γ (t₀ + u * (1 - t₀))
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  have hγL : TauCeti.IsGeodesicSegment γL m x := isGeodesicSegment_left_branch hγ ht₀I
  have hγR : TauCeti.IsGeodesicSegment γR m y := isGeodesicSegment_right_branch hγ ht₀I
  have hL : 0 < dist x y := dist_pos.2 hxy
  have hxm : x ≠ m := fun heq ↦ by
    linarith [dist_eq_zero.2 heq, (hγ.dist_source_apply ht₀I : dist x m = t₀ * dist x y),
      mul_pos ht₀.1 hL]
  have hym : y ≠ m := fun heq ↦ by
    linarith [dist_eq_zero.2 heq.symm, (hγ.dist_apply_target ht₀I : dist m y = (1 - t₀) * dist x y),
      mul_pos (sub_pos.2 ht₀.2) hL]
  have hge_pi : Real.pi ≤ alexandrovAngle γL η + alexandrovAngle γR η := by
    have htri := alexandrovAngle_triangle_of_isCBBZeroSpace hxm hw hym hγL hη hγR
    rwa [alexandrovAngle_branches_eq_pi hxy ht₀ hγ,
      alexandrovAngle_comm (hη.source.trans hγR.source.symm)] at htri
  have hcos_sum := cos_alexandrovAngle_branches_add_nonneg hxy ht₀ hw hγ hη
  have hmemL := alexandrovAngle_mem_Icc_of_isCBBZeroSpace hxm hw hγL hη
  have hmemR := alexandrovAngle_mem_Icc_of_isCBBZeroSpace hym hw hγR hη
  have hsub_mem : Real.pi - alexandrovAngle γL η ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.2 hmemL.2, sub_le_self _ hmemL.1⟩
  have hcos_le : Real.cos (Real.pi - alexandrovAngle γL η) ≤ Real.cos (alexandrovAngle γR η) := by
    rw [Real.cos_pi_sub]; linarith
  have hle := (Real.strictAntiOn_cos.le_iff_ge hsub_mem hmemR).1 hcos_le
  exact le_antisymm (by linarith) hge_pi

end CBBZero

end Metric

/-! ### Alexandrov Four-Point Characterization of $\mathrm{CBB}(0)$ Spaces -/

namespace TauCeti

/-- A geodesic metric space is $\mathrm{CBB}(0)$ if and only if for every basepoint $m$ and every
triple of points $x, y, z$ distinct from $m$, the sum of the three Euclidean comparison angles
$\tilde{\angle}_0(x m y) + \tilde{\angle}_0(y m z) + \tilde{\angle}_0(z m x)$ is at most $2\pi$. -/
theorem isCBBZeroSpace_iff_comparisonAngle_sum_le {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] :
    IsCBBZeroSpace X ↔
      ∀ m x y z : X, x ≠ m → y ≠ m → z ≠ m →
        Metric.comparisonAngle m x y + Metric.comparisonAngle m y z +
          Metric.comparisonAngle m z x ≤ 2 * Real.pi := by
  refine ⟨fun hCBB m x y z hx hy hz ↦ ?_, fun hsum ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment m x
    have hγ_cont : Tendsto γ (𝓝[>] 0) (𝓝 m) := by
      have hc := (hγ.continuousOn.continuousWithinAt (left_mem_Icc.2 zero_le_one)).tendsto
      rw [hγ.source] at hc
      exact hc.mono_left
        (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
    have hlim₁ := Metric.tendsto_comparisonAngle_of_tendsto hγ_cont tendsto_const_nhds
      tendsto_const_nhds hx hy
    have hlim₂ := Metric.tendsto_comparisonAngle_of_tendsto hγ_cont tendsto_const_nhds
      tendsto_const_nhds hy hz
    have hlim₃ := Metric.tendsto_comparisonAngle_of_tendsto hγ_cont tendsto_const_nhds
      tendsto_const_nhds hz hx
    have hnb : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto ((hlim₁.add hlim₂).add hlim₃) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos, hγ_cont.eventually (isOpen_ne.mem_nhds hy.symm),
      hγ_cont.eventually (isOpen_ne.mem_nhds hz.symm)] with t ht hty htz
    set mt := γ t
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hmx_pos : 0 < dist m x := dist_pos.2 hx.symm
    have hmt_m : m ≠ mt := fun heq ↦ by
      linarith [dist_eq_zero.2 heq, (hγ.dist_source_apply htI : dist m mt = t * dist m x),
        mul_pos ht.1 hmx_pos]
    have hx_mt : x ≠ mt := fun heq ↦ by
      linarith [dist_eq_zero.2 heq.symm,
        (hγ.dist_apply_target htI : dist mt x = (1 - t) * dist m x),
        mul_pos (sub_pos.2 ht.2) hmx_pos]
    obtain ⟨ηy, hηy⟩ := IsGeodesicSpace.exists_isGeodesicSegment mt y
    obtain ⟨ηz, hηz⟩ := IsGeodesicSpace.exists_isGeodesicSegment mt z
    set γL : ℝ → X := fun u ↦ γ ((1 - u) * t)
    set γR : ℝ → X := fun u ↦ γ (t + u * (1 - t))
    have hγL : IsGeodesicSegment γL mt m := Metric.isGeodesicSegment_left_branch hγ htI
    have hγR : IsGeodesicSegment γR mt x := Metric.isGeodesicSegment_right_branch hγ htI
    have := hCBB
    have hb₁ := Metric.comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace
      hx_mt hty.symm hγR hηy
    have hb₂ := Metric.comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace
      hty.symm htz.symm hηy hηz
    have hb₃ : Metric.comparisonAngle mt z x ≤ Metric.alexandrovAngle γR ηz := by
      rw [Metric.comparisonAngle_comm mt z x]
      exact Metric.comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace
        hx_mt htz.symm hγR hηz
    have htri := Metric.alexandrovAngle_triangle_of_isCBBZeroSpace
      hty.symm hmt_m htz.symm hηy hγL hηz
    rw [Metric.alexandrovAngle_comm (hηy.source.trans hγL.source.symm)] at htri
    have hadj_y := Metric.alexandrovAngle_add_eq_pi hx.symm ht hty.symm hγ hηy
    have hadj_z := Metric.alexandrovAngle_add_eq_pi hx.symm ht htz.symm hγ hηz
    linarith
  · refine { toIsGeodesicSpace := ‹_›, le_dist_sq_of_dist_eq_half := ?_ }
    intro x y m hxm_eq hmy_eq z
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self, zero_div, dist_eq_zero] at hxm_eq
      subst hxm_eq; simp
    by_cases hzm : z = m
    · subst hzm
      rw [dist_self, dist_comm z x, hxm_eq, hmy_eq]; linarith
    set r := dist x y / 2
    have hr : 0 < r := half_pos (dist_pos.2 hxy)
    have hxm : x ≠ m := fun heq ↦ by rw [heq, dist_self] at hxm_eq; exact hr.ne hxm_eq
    have hym : y ≠ m := fun heq ↦ by rw [heq, dist_self] at hmy_eq; exact hr.ne hmy_eq
    have hpi : Metric.comparisonAngle m x y = Real.pi := by
      rw [Metric.comparisonAngle_eq_pi_iff hxm hym, hxm_eq, hmy_eq]; ring
    have h4 := hsum m x y z hxm hym hzm
    have hcos_le :
        Real.cos (Real.pi - Metric.comparisonAngle m y z) ≤
          Real.cos (Metric.comparisonAngle m z x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Metric.comparisonAngle_nonneg m z x)
        (sub_le_self _ (Metric.comparisonAngle_nonneg m y z)) (by linarith)
    rw [Real.cos_pi_sub, Metric.comparisonAngle_comm m z x, Metric.cos_comparisonAngle,
      Metric.cos_comparisonAngle] at hcos_le
    have hcos_sum : 0 ≤ Metric.comparisonCos m x z + Metric.comparisonCos m y z := by linarith
    have hden : 0 < 2 * r * dist m z := mul_pos (mul_pos two_pos hr) (dist_pos.2 (Ne.symm hzm))
    rw [Metric.comparisonCos_def, Metric.comparisonCos_def, dist_comm m x, hxm_eq, hmy_eq,
      ← add_div] at hcos_sum
    have hnum_pos :
        0 ≤ (r ^ 2 + dist m z ^ 2 - dist x z ^ 2) + (r ^ 2 + dist m z ^ 2 - dist y z ^ 2) :=
      ((div_nonneg_iff.1 hcos_sum).resolve_right fun h ↦ absurd h.2 (not_le.2 hden)).1
    rw [dist_comm x z, dist_comm y z, dist_comm m z] at hnum_pos
    have hr_sq : r ^ 2 = dist x y ^ 2 / 4 := by simp only [r]; ring
    linarith

end TauCeti

/-! ### Nontriviality and Separation Witnesses -/

namespace Metric

/-- On $\mathbb{R}$, opposite points $-1$ and $1$ form comparison angle $\pi$ at $0$. -/
theorem comparisonAngle_real_zero_neg_one_one :
    comparisonAngle (0 : ℝ) (-1) 1 = Real.pi := by
  rw [comparisonAngle_eq_pi_iff (by norm_num) (by norm_num)]
  norm_num [Real.dist_eq]

/-- On $\mathbb{R}$, aligned positive points $1$ and $2$ form comparison angle $0$ at $0$. -/
theorem comparisonAngle_real_zero_one_two :
    comparisonAngle (0 : ℝ) 1 2 = 0 := by
  rw [comparisonAngle_eq_zero_iff (by norm_num) (by norm_num)]
  norm_num [Real.dist_eq]

/-- Positive witness on $\mathbb{R}$: the opposite affine geodesic segments from $0$ to $-1$ and
$1$ admit an Alexandrov angle equal to $\pi$. -/
theorem hasAlexandrovAngle_real_lineMap :
    HasAlexandrovAngle (AffineMap.lineMap (0 : ℝ) (-1)) (AffineMap.lineMap (0 : ℝ) 1) ∧
      alexandrovAngle (AffineMap.lineMap (0 : ℝ) (-1)) (AffineMap.lineMap (0 : ℝ) 1) =
        Real.pi := by
  have hL : TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) (-1)) 0 (-1) :=
    TauCeti.isGeodesicSegment_lineMap 0 (-1)
  have hR : TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 :=
    TauCeti.isGeodesicSegment_lineMap 0 1
  refine ⟨hasAlexandrovAngle_of_isCBBZeroSpace (by norm_num) (by norm_num) hL hR, ?_⟩
  apply le_antisymm (alexandrovAngle_mem_Icc_of_isCBBZeroSpace
    (by norm_num) (by norm_num) hL hR).2
  simpa only [comparisonAngle_real_zero_neg_one_one] using
    comparisonAngle_endpoints_le_alexandrovAngle_of_isCBBZeroSpace
      (by norm_num) (by norm_num) hL hR

/-- Negative witness on $\mathbb{R} \times \mathbb{R}$ (with its supremum metric): the two
constant-speed minimizing geodesic segments $s \mapsto (s, s)$ and $t \mapsto (t, 0)$ starting at
$(0, 0)$ fail to have an Alexandrov angle, since $\tilde{\angle}_0$ equals $\arccos(1/2)$ along
$t = s$ and $0$ along $t = 2s$. -/
theorem not_hasAlexandrovAngle_real_prod_geodesics :
    TauCeti.IsGeodesicSegment (fun s : ℝ ↦ (s, s)) (0, 0) (1, 1) ∧
      TauCeti.IsGeodesicSegment (fun t : ℝ ↦ (t, (0 : ℝ))) (0, 0) (1, 0) ∧
      ¬ HasAlexandrovAngle (fun s : ℝ ↦ (s, s)) (fun t : ℝ ↦ (t, (0 : ℝ))) := by
  refine ⟨⟨rfl, rfl, fun s _ t _ ↦ by simp [Prod.dist_eq, Real.dist_eq]⟩,
    ⟨rfl, rfl, fun s _ t _ ↦ by simp [Prod.dist_eq, Real.dist_eq]⟩, ?_⟩
  intro h
  obtain ⟨θ, hθ⟩ := hasAlexandrovAngle_iff.1 h
  have hnb : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have h₁ : Tendsto (fun _ : ℝ ↦ Real.arccos (1 / 2)) (𝓝[>] 0) (𝓝 θ) := by
    refine (hθ.comp (tendsto_nhdsGT_prod_mul one_pos one_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp only [Function.comp_apply, mul_one, comparisonAngle_def, comparisonCos_def,
      Prod.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_of_pos hu, max_self, sub_self,
      abs_zero, max_eq_left hu.le, max_eq_right hu.le]
    have hune : u ≠ 0 := hu.ne'
    congr 1; field_simp; ring
  have h₂ : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 θ) := by
    refine (hθ.comp (tendsto_nhdsGT_prod_mul one_pos two_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hsub : |u - u * 2| = u := by
      rw [show u - u * 2 = -u by ring, abs_neg, abs_of_pos hu]
    simp only [Function.comp_apply, mul_one, comparisonAngle_def, comparisonCos_def,
      Prod.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_of_pos hu,
      abs_of_pos (mul_pos hu two_pos), max_self, sub_self, abs_zero,
      max_eq_left (mul_pos hu two_pos).le, hsub]
    have hune : u ≠ 0 := hu.ne'
    rw [show (u ^ 2 + (u * 2) ^ 2 - u ^ 2) / (2 * u * (u * 2)) = 1 by field_simp; ring,
      Real.arccos_one]
  have hθ₁ : θ = Real.arccos (1 / 2) := tendsto_nhds_unique h₁ tendsto_const_nhds
  have hθ₂ : θ = 0 := tendsto_nhds_unique h₂ tendsto_const_nhds
  have hcos := congrArg Real.cos (hθ₁.symm.trans hθ₂)
  rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_zero] at hcos
  norm_num at hcos

/-- On $\mathbb{R} \times \mathbb{R}$ with the supremum metric, the quadruple $m = (0, 0)$,
$x = (1, 1)$, $y = (1, -1)$, $z = (-1, 0)$ satisfies $x, y, z \ne m$ and has comparison angle sum
$3\pi > 2\pi$, witnessing failure of the Alexandrov four-point condition. -/
theorem comparisonAngle_sum_gt_two_pi_real_prod :
    2 * Real.pi <
      comparisonAngle ((0 : ℝ), (0 : ℝ)) (1, 1) (1, -1) +
        comparisonAngle ((0 : ℝ), (0 : ℝ)) (1, -1) (-1, 0) +
        comparisonAngle ((0 : ℝ), (0 : ℝ)) (-1, 0) (1, 1) := by
  have h₁ : comparisonAngle ((0 : ℝ), (0 : ℝ)) (1, 1) (1, -1) = Real.pi := by
    rw [comparisonAngle_eq_pi_iff (by simp) (by simp)]; norm_num [Prod.dist_eq, Real.dist_eq]
  have h₂ : comparisonAngle ((0 : ℝ), (0 : ℝ)) (1, -1) (-1, 0) = Real.pi := by
    rw [comparisonAngle_eq_pi_iff (by simp) (by simp)]; norm_num [Prod.dist_eq, Real.dist_eq]
  have h₃ : comparisonAngle ((0 : ℝ), (0 : ℝ)) (-1, 0) (1, 1) = Real.pi := by
    rw [comparisonAngle_eq_pi_iff (by simp) (by simp)]; norm_num [Prod.dist_eq, Real.dist_eq]
  rw [h₁, h₂, h₃]
  linarith [Real.pi_pos]

/-- Existential witness of a quadruple $(m, x, y, z)$ in the geodesic space
$\mathbb{R} \times \mathbb{R}$ (supremum metric) with $x, y, z \ne m$ violating the $2\pi$
four-point comparison angle bound. -/
theorem exists_comparisonAngle_sum_gt_two_pi_real_prod :
    ∃ m x y z : ℝ × ℝ,
      x ≠ m ∧ y ≠ m ∧ z ≠ m ∧
        2 * Real.pi <
          comparisonAngle m x y + comparisonAngle m y z + comparisonAngle m z x :=
  ⟨(0, 0), (1, 1), (1, -1), (-1, 0), by simp, by simp, by simp,
    comparisonAngle_sum_gt_two_pi_real_prod⟩

end Metric

end
