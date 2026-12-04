module

public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.CATSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Metric Rescaling, Curvature Monotonicity, and Canonical Geodesics in $\mathrm{CAT}(\kappa)$ Spaces

This module extends `PaperLib.Geometry.Metric.CATKappa` with:

1. **Diameter and curvature rescaling**: `Metric.catKappaDiameter_rescaled`,
   `Metric.IsCATKappaSpace.map_of_dist_eq_mul`, `Metric.IsCATKappaSpace.rescaled`, and
   `Metric.isCATKappaSpace_rescaled_iff` (showing $c$-rescaling divides curvature by $c^2$).
2. **$\kappa$-domain radii and sets**: `Metric.IsKappaDomainRadius`, `Metric.IsBoundedKappaDomain`,
   and `Metric.IsKappaDomain`, bounding pairwise distances strictly below $D_\kappa$ and
   perimeters strictly below $2 D_\kappa$.
3. **Curvature monotonicity (Bridson–Haefliger monotonicity)**: `Metric.IsCATKappaSpace.mono_of_le`,
   proving `IsCATKappaSpace κ₁ X → κ₁ ≤ κ₂ → IsCATKappaSpace κ₂ X` across all curvature signs,
   together with `Metric.IsCATKappaSpace.isCATZeroSpace_of_nonpos` and
   `Metric.IsCATKappaSpace.isCATSpace_of_nonpos`.
4. **Geodesic uniqueness and canonical geodesic bicombing**:
   `Metric.IsCATKappaSpace.existsUnique_isGeodesicSegment_of_edist_lt`,
   `Metric.catKappaGeodesic`, and its boundary, coincidence, and rescaling API.

## Main declarations

- `Metric.catKappaDiameter_rescaled`, `Metric.IsCATKappaSpace.map_of_dist_eq_mul`,
  `Metric.IsCATKappaSpace.rescaled`, `Metric.isCATKappaSpace_rescaled_iff`,
  `Metric.IsCATKappaSpace.map_isometryEquiv`.
- `Metric.IsKappaDomainRadius`, `Metric.IsBoundedKappaDomain`, `Metric.IsKappaDomain`.
- `Metric.IsCATKappaSpace.mono_of_le`, `Metric.IsCATKappaSpace.isCATZeroSpace_of_nonpos`,
  `Metric.IsCATKappaSpace.isCATSpace_of_nonpos`.
- `Metric.IsCATKappaSpace.hasAlexandrovAngle_and_le_of_perim_lt`,
  `Metric.IsCATKappaSpace.existsUnique_isGeodesicSegment_of_edist_lt`,
  `Metric.catKappaGeodesic`, `Metric.isGeodesicSegment_catKappaGeodesic`,
  `Metric.eqOn_catKappaGeodesic`, `Metric.catKappaGeodesic_zero`,
  `Metric.catKappaGeodesic_one`, `Metric.catKappaGeodesic_self`.

## Source correspondence

Standard $\mathrm{CAT}(\kappa)$ rescaling, curvature monotonicity, and local geodesic uniqueness
(Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, Ch. II.1), extending
`PaperLib.Geometry.Metric.CATKappa` and `PaperLib.Geometry.Metric.CATSpace`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Metric

/-! ### 1. Diameter API and Rescaling Behavior -/

section Diameter

/-- For any $\kappa \in \mathbb{R}$, the model diameter `Metric.catKappaDiameter κ` is strictly
positive. -/
theorem catKappaDiameter_pos (κ : ℝ) : 0 < catKappaDiameter κ := by
  rw [catKappaDiameter_def]
  split_ifs with hκ
  · exact ENNReal.ofReal_pos.mpr (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))
  · exact ENNReal.zero_lt_top

/-- For any $\kappa \in \mathbb{R}$, `Metric.catKappaDiameter κ` is nonzero. -/
theorem catKappaDiameter_ne_zero (κ : ℝ) : catKappaDiameter κ ≠ 0 :=
  (catKappaDiameter_pos κ).ne'

/-- Curvature monotonicity (antitonicity) of `Metric.catKappaDiameter`: if $\kappa_1 \le \kappa_2$,
then $D_{\kappa_2} \le D_{\kappa_1}$. -/
theorem catKappaDiameter_anti {κ₁ κ₂ : ℝ} (h12 : κ₁ ≤ κ₂) :
    catKappaDiameter κ₂ ≤ catKappaDiameter κ₁ := by
  by_cases h₂ : 0 < κ₂ <;> by_cases h₁ : 0 < κ₁ <;>
    simp only [catKappaDiameter_def, h₂, h₁, ↓reduceIte]
  · exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr h₁) (Real.sqrt_le_sqrt h12))
  · exact le_top
  · exact absurd (lt_of_lt_of_le h₁ h12) h₂
  · exact le_rfl

/-- Behavior of `Metric.catKappaDiameter` under metric rescaling by $c > 0$:
$D_{\kappa / c^2} = c \cdot D_\kappa$. -/
theorem catKappaDiameter_rescaled (κ : ℝ) {c : ℝ} (hc : 0 < c) :
    catKappaDiameter (κ / c ^ 2) = ENNReal.ofReal c * catKappaDiameter κ := by
  rw [catKappaDiameter_def, catKappaDiameter_def]
  by_cases hκ : 0 < κ
  · have hκc : 0 < κ / c ^ 2 := div_pos hκ (sq_pos_of_pos hc)
    simp only [hκc, hκ, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hc.le, Real.sqrt_div hκ.le, Real.sqrt_sq hc.le]
    congr 1
    field_simp [hc.ne', (Real.sqrt_pos.mpr hκ).ne']
  · have hκc : ¬ 0 < κ / c ^ 2 := by
      rw [not_lt] at hκ ⊢
      exact div_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg c)
    simp only [hκc, hκ, ↓reduceIte]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- Characterization of `edist x y < catKappaDiameter κ` in terms of real distances. -/
theorem edist_lt_catKappaDiameter_iff {X : Type*} [PseudoMetricSpace X] {κ : ℝ} {x y : X} :
    edist x y < catKappaDiameter κ ↔ (0 < κ → dist x y < Real.pi / Real.sqrt κ) := by
  rw [edist_dist, catKappaDiameter_def]
  split_ifs with hκ
  · simp only [hκ, forall_true_left]
    exact ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))
  · simp [hκ, ENNReal.ofReal_lt_top]

/-- Characterization of the perimeter bound `edist p x + edist p y + edist x y < 2 * D_κ`. -/
theorem edist_sum_lt_two_mul_catKappaDiameter_iff {X : Type*} [PseudoMetricSpace X] {κ : ℝ}
    {p x y : X} :
    edist p x + edist p y + edist x y < 2 * catKappaDiameter κ ↔
      (0 < κ → dist p x + dist p y + dist x y < 2 * Real.pi / Real.sqrt κ) := by
  rw [edist_dist, edist_dist, edist_dist, catKappaDiameter_def]
  split_ifs with hκ
  · have hpos : 0 < 2 * Real.pi / Real.sqrt κ :=
      div_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hκ)
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / Real.sqrt κ) =
        ENNReal.ofReal (2 * Real.pi / Real.sqrt κ) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_div_assoc],
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
    simpa [hκ] using ENNReal.ofReal_lt_ofReal_iff hpos
  · simp [hκ, ENNReal.mul_top two_ne_zero]

/-- If the perimeter of `(p, x, y)` is strictly below `2 * catKappaDiameter κ`, each side has
`edist` strictly below `catKappaDiameter κ`. -/
theorem edist_lt_catKappaDiameter_of_perim_lt {X : Type*} [PseudoMetricSpace X] {κ : ℝ}
    {p x y : X} (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ) :
    edist p x < catKappaDiameter κ ∧ edist p y < catKappaDiameter κ ∧
      edist x y < catKappaDiameter κ := by
  rw [edist_sum_lt_two_mul_catKappaDiameter_iff] at hperim
  simp only [edist_lt_catKappaDiameter_iff]
  refine ⟨fun hκ ↦ ?_, fun hκ ↦ ?_, fun hκ ↦ ?_⟩
  · have h2 : 2 * Real.pi / Real.sqrt κ = 2 * (Real.pi / Real.sqrt κ) := by ring
    have htri := dist_triangle p y x
    rw [dist_comm y x] at htri
    linarith [hperim hκ]
  · have h2 : 2 * Real.pi / Real.sqrt κ = 2 * (Real.pi / Real.sqrt κ) := by ring
    have htri := dist_triangle p x y
    linarith [hperim hκ]
  · have h2 : 2 * Real.pi / Real.sqrt κ = 2 * (Real.pi / Real.sqrt κ) := by ring
    have htri := dist_triangle x p y
    rw [dist_comm x p] at htri
    linarith [hperim hκ]

end Diameter

/-! ### 2. $\kappa$-Domain Radii and Convexity Domains -/

section KappaDomain

/-- A radius $r \ge 0$ is a *$\kappa$-domain radius* if $r < \pi / (2 \sqrt{\kappa})$ whenever
$\kappa > 0$. -/
def IsKappaDomainRadius (κ r : ℝ) : Prop :=
  0 ≤ r ∧ (0 < κ → r < Real.pi / (2 * Real.sqrt κ))

theorem isKappaDomainRadius_def (κ r : ℝ) :
    IsKappaDomainRadius κ r = (0 ≤ r ∧ (0 < κ → r < Real.pi / (2 * Real.sqrt κ))) := rfl

@[simp, grind =]
theorem isKappaDomainRadius_iff {κ r : ℝ} :
    IsKappaDomainRadius κ r ↔ 0 ≤ r ∧ (0 < κ → r < Real.pi / (2 * Real.sqrt κ)) := Iff.rfl

theorem isKappaDomainRadius_of_nonpos {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 ≤ r) :
    IsKappaDomainRadius κ r :=
  ⟨hr, fun h ↦ absurd h (not_lt.mpr hκ)⟩

theorem isKappaDomainRadius_of_pos {κ r : ℝ} (_hκ : 0 < κ) (hr0 : 0 ≤ r)
    (hr : r < Real.pi / (2 * Real.sqrt κ)) : IsKappaDomainRadius κ r :=
  ⟨hr0, fun _ ↦ hr⟩

theorem IsKappaDomainRadius.mono {κ₁ κ₂ r : ℝ} (h12 : κ₁ ≤ κ₂) (h : IsKappaDomainRadius κ₂ r) :
    IsKappaDomainRadius κ₁ r :=
  ⟨h.1, fun hκ₁ ↦ (h.2 (hκ₁.trans_le h12)).trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h12) zero_le_two))⟩

theorem IsKappaDomainRadius.rescaled {κ c r : ℝ} (hc : 0 < c) (h : IsKappaDomainRadius κ r) :
    IsKappaDomainRadius (κ / c ^ 2) (c * r) := by
  refine ⟨mul_nonneg hc.le h.1, fun hκc ↦ ?_⟩
  have hκ : 0 < κ := (div_pos_iff.mp hκc).resolve_right
    (fun hbad ↦ not_lt.mpr (sq_nonneg c) hbad.2) |>.1
  have hr := h.2 hκ
  rw [Real.sqrt_div hκ.le, Real.sqrt_sq hc.le]
  calc
    c * r < c * (Real.pi / (2 * Real.sqrt κ)) := mul_lt_mul_of_pos_left hr hc
    _ = Real.pi / (2 * (Real.sqrt κ / c)) := by field_simp [hc.ne', (Real.sqrt_pos.mpr hκ).ne']

theorem IsKappaDomainRadius.two_mul_lt_catKappaDiameter {κ r : ℝ}
    (h : IsKappaDomainRadius κ r) : ENNReal.ofReal (2 * r) < catKappaDiameter κ := by
  rw [catKappaDiameter_def]
  split_ifs with hκ
  · refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))).mpr ?_
    have hr := h.2 hκ
    rw [lt_div_iff₀ (by positivity)] at hr
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hκ)]
    linarith
  · exact ENNReal.ofReal_lt_top

/-- A subset $D \subseteq X$ is a *bounded $\kappa$-domain* if $D = \overline{B}(o, r)$ for some
center $o \in X$ and $\kappa$-domain radius $r$. -/
def IsBoundedKappaDomain (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (D : Set X) : Prop :=
  ∃ o : X, ∃ r : ℝ, IsKappaDomainRadius κ r ∧ D = closedBall o r

theorem isBoundedKappaDomain_def (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (D : Set X) :
    IsBoundedKappaDomain κ D =
      (∃ o : X, ∃ r : ℝ, IsKappaDomainRadius κ r ∧ D = closedBall o r) := rfl

@[simp, grind =]
theorem isBoundedKappaDomain_iff {κ : ℝ} {X : Type*} [PseudoMetricSpace X] {D : Set X} :
    IsBoundedKappaDomain κ D ↔
      ∃ o : X, ∃ r : ℝ, IsKappaDomainRadius κ r ∧ D = closedBall o r := Iff.rfl

theorem isBoundedKappaDomain_closedBall {κ : ℝ} {X : Type*} [PseudoMetricSpace X] (o : X)
    {r : ℝ} (hr : IsKappaDomainRadius κ r) : IsBoundedKappaDomain κ (closedBall o r) :=
  ⟨o, r, hr, rfl⟩

/-- A subset $D \subseteq X$ is a *$\kappa$-domain* if either $\kappa \le 0$ and $D = X$, or $D$
is a bounded $\kappa$-domain. -/
def IsKappaDomain (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (D : Set X) : Prop :=
  (κ ≤ 0 ∧ D = univ) ∨ IsBoundedKappaDomain κ D

theorem isKappaDomain_def (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (D : Set X) :
    IsKappaDomain κ D = ((κ ≤ 0 ∧ D = univ) ∨ IsBoundedKappaDomain κ D) := rfl

@[simp, grind =]
theorem isKappaDomain_iff {κ : ℝ} {X : Type*} [PseudoMetricSpace X] {D : Set X} :
    IsKappaDomain κ D ↔ (κ ≤ 0 ∧ D = univ) ∨ IsBoundedKappaDomain κ D := Iff.rfl

theorem isKappaDomain_univ {κ : ℝ} {X : Type*} [PseudoMetricSpace X] (hκ : κ ≤ 0) :
    IsKappaDomain κ (univ : Set X) :=
  Or.inl ⟨hκ, rfl⟩

theorem isKappaDomain_closedBall {κ : ℝ} {X : Type*} [PseudoMetricSpace X] (o : X) {r : ℝ}
    (hr : IsKappaDomainRadius κ r) : IsKappaDomain κ (closedBall o r) :=
  Or.inr (isBoundedKappaDomain_closedBall o hr)

theorem IsKappaDomain.nonempty {κ : ℝ} {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {D : Set X} (hD : IsKappaDomain κ D) : D.Nonempty := by
  rcases hD with ⟨_, rfl⟩ | ⟨o, r, hr, rfl⟩
  · exact Set.univ_nonempty
  · exact ⟨o, mem_closedBall_self hr.1⟩

theorem IsKappaDomain.isClosed {κ : ℝ} {X : Type*} [PseudoMetricSpace X] {D : Set X}
    (hD : IsKappaDomain κ D) : IsClosed D := by
  rcases hD with ⟨_, rfl⟩ | ⟨o, r, _, rfl⟩
  · exact isClosed_univ
  · exact isClosed_closedBall

theorem IsKappaDomain.edist_lt_catKappaDiameter {κ : ℝ} {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : IsKappaDomain κ D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    edist x y < catKappaDiameter κ := by
  rcases hD with ⟨hκ, _⟩ | ⟨o, r, hr, rfl⟩
  · rw [catKappaDiameter_of_nonpos hκ]
    exact edist_lt_top x y
  · have hle : dist x y ≤ 2 * r := by
      have htri := dist_triangle x o y
      rw [dist_comm o y] at htri
      rw [mem_closedBall] at hx hy
      linarith
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hle).trans_lt hr.two_mul_lt_catKappaDiameter

end KappaDomain

/-! ### 3. Rescaling Invariance of `IsCATKappaSpace` -/

section Rescaling

private lemma lipschitzWith_of_dist_eq_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} (hc : 0 < c) (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v) :
    LipschitzWith c.toNNReal e ∧ LipschitzWith c⁻¹.toNNReal e.symm :=
  ⟨LipschitzWith.of_dist_le_mul fun u v ↦ by rw [he, Real.coe_toNNReal c hc.le],
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      have h := he (e.symm u) (e.symm v)
      simp only [Equiv.apply_symm_apply] at h
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), h, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul]⟩

private lemma isGeodesicSegment_comp_of_dist_eq_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} (_hc : 0 < c) (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v)
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (e ∘ γ) (e x) (e y) where
  source := by simp [hγ.source]
  target := by simp [hγ.target]
  dist_eq s hs t ht := by
    simp only [Function.comp_apply, he, hγ.dist_eq s hs t ht]
    ring

/-- If a bijection $e : X \simeq Y$ between metric spaces scales distances by $c > 0$, then
`Metric.IsCATKappaSpace κ X` pushes forward to `Metric.IsCATKappaSpace (κ / c ^ 2) Y`. -/
theorem IsCATKappaSpace.map_of_dist_eq_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {κ c : ℝ} (hc : 0 < c) (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v)
    (hX : IsCATKappaSpace κ X) : IsCATKappaSpace (κ / c ^ 2) Y := by
  have : CompleteSpace X := hX.1
  obtain ⟨he_lip, he_symm_lip⟩ := lipschitzWith_of_dist_eq_mul hc e he
  let ue : X ≃ᵤ Y := ⟨e, he_lip.uniformContinuous, he_symm_lip.uniformContinuous⟩
  have hcomp : CompleteSpace Y := ue.completeSpace_iff.1 hX.1
  have he_symm : ∀ u v : Y, dist (e.symm u) (e.symm v) = c⁻¹ * dist u v := fun u v ↦ by
    have h := he (e.symm u) (e.symm v)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hed_symm : ∀ u v : Y,
      edist (e.symm u) (e.symm v) < catKappaDiameter κ ↔
        edist u v < catKappaDiameter (κ / c ^ 2) := fun u v ↦ by
    rw [catKappaDiameter_rescaled κ hc, edist_dist, edist_dist, he_symm,
      ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_inv_of_pos hc, ← ENNReal.div_eq_inv_mul,
      ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl hc_ne_top), mul_comm]
  refine ⟨hcomp, fun u v huv ↦ ?_, fun p u v γ σ hu hv hγ hσ hperim s hs t ht ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hX.2.1 (e.symm u) (e.symm v) ((hed_symm u v).2 huv)
    refine ⟨e ∘ γ, ?_⟩
    simpa only [Equiv.apply_symm_apply] using isGeodesicSegment_comp_of_dist_eq_mul hc e he hγ
  · have hγ' : TauCeti.IsGeodesicSegment (e.symm ∘ γ) (e.symm p) (e.symm u) :=
      isGeodesicSegment_comp_of_dist_eq_mul (inv_pos.2 hc) e.symm he_symm hγ
    have hσ' : TauCeti.IsGeodesicSegment (e.symm ∘ σ) (e.symm p) (e.symm v) :=
      isGeodesicSegment_comp_of_dist_eq_mul (inv_pos.2 hc) e.symm he_symm hσ
    have hperim' : edist (e.symm p) (e.symm u) + edist (e.symm p) (e.symm v) +
        edist (e.symm u) (e.symm v) < 2 * catKappaDiameter κ := by
      rw [edist_sum_lt_two_mul_catKappaDiameter_iff] at hperim ⊢
      intro hκ
      have hκc : 0 < κ / c ^ 2 := div_pos hκ (sq_pos_of_pos hc)
      have hreal := hperim hκc
      rw [Real.sqrt_div hκ.le, Real.sqrt_sq hc.le] at hreal
      simp only [he_symm, ← mul_add]
      calc
        c⁻¹ * (dist p u + dist p v + dist u v)
            < c⁻¹ * (2 * Real.pi / (Real.sqrt κ / c)) := mul_lt_mul_of_pos_left hreal (inv_pos.2 hc)
        _ = 2 * Real.pi / Real.sqrt κ := by field_simp [hc.ne', (Real.sqrt_pos.mpr hκ).ne']
    have hang := hX.2.2 (e.symm p) (e.symm u) (e.symm v) (e.symm ∘ γ) (e.symm ∘ σ)
      (fun h ↦ hu (e.symm.injective h)) (fun h ↦ hv (e.symm.injective h))
      hγ' hσ' hperim' s hs t ht
    have hmap : ∀ a b d : Y,
        comparisonAngleK (κ / c ^ 2) a b d =
          comparisonAngleK κ (e.symm a) (e.symm b) (e.symm d) := fun a b d ↦ by
      have hres := comparisonAngleK_of_dist_eq_mul hc he (κ / c ^ 2)
        (e.symm a) (e.symm b) (e.symm d)
      simp only [Equiv.apply_symm_apply] at hres
      have hc2 : c ^ 2 * (κ / c ^ 2) = κ := mul_div_cancel₀ κ (sq_pos_of_pos hc).ne'
      rwa [hc2] at hres
    change comparisonAngleK (κ / c ^ 2) p (γ s) (σ t) ≤ comparisonAngleK (κ / c ^ 2) p u v
    rwa [hmap p (γ s) (σ t), hmap p u v]

/-- Positive metric rescaling of a $\mathrm{CAT}(\kappa)$ space by $c > 0$ yields a
$\mathrm{CAT}(\kappa / c^2)$ space. -/
theorem IsCATKappaSpace.rescaled {κ c : ℝ} {hc : 0 < c} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) : IsCATKappaSpace (κ / c ^ 2) (Rescaled c hc X) :=
  hX.map_of_dist_eq_mul hc (Rescaled.uniformEquiv c hc X).symm.toEquiv (fun _ _ ↦ rfl)

/-- `Metric.Rescaled c hc X` is $\mathrm{CAT}(\kappa / c^2)$ if and only if $X$ is
$\mathrm{CAT}(\kappa)$. -/
theorem isCATKappaSpace_rescaled_iff {κ c : ℝ} {hc : 0 < c} {X : Type*} [MetricSpace X] :
    IsCATKappaSpace (κ / c ^ 2) (Rescaled c hc X) ↔ IsCATKappaSpace κ X := by
  refine ⟨fun hR ↦ ?_, fun hX ↦ hX.rescaled⟩
  have hX := hR.map_of_dist_eq_mul (inv_pos.2 hc) (Rescaled.uniformEquiv c hc X).toEquiv
    (fun a b ↦ Rescaled.dist_ofRescaled a b)
  rwa [show (κ / c ^ 2) / (c⁻¹) ^ 2 = κ by field_simp [hc.ne']] at hX

/-- An isometric equivalence preserves `Metric.IsCATKappaSpace`. -/
theorem IsCATKappaSpace.map_isometryEquiv {κ : ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (hX : IsCATKappaSpace κ X) : IsCATKappaSpace κ Y := by
  simpa using hX.map_of_dist_eq_mul one_pos e.toEquiv (fun u v ↦ by simpa using e.dist_eq u v)

end Rescaling

/-! ### 4. Curvature Monotonicity (Bridson–Haefliger Theorem) -/

section Monotonicity

section SmallAngleLimits

private lemma mul_sinc_eq_sin (u : ℝ) : u * Real.sinc u = Real.sin u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]

private lemma one_sub_comparisonCosK_pos_eq {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : 0 < k) {p x y : X} (hx : x ≠ p) (hy : y ≠ p)
    (hx_dom : dist p x < Real.pi / Real.sqrt k) (hy_dom : dist p y < Real.pi / Real.sqrt k) :
    1 - comparisonCosK k p x y =
      (1 - comparisonCos p x y) *
        (Real.sinc ((Real.sqrt k * dist x y +
            (Real.sqrt k * dist p x - Real.sqrt k * dist p y)) / 2) *
          Real.sinc ((Real.sqrt k * dist x y -
            (Real.sqrt k * dist p x - Real.sqrt k * dist p y)) / 2) /
          (Real.sinc (Real.sqrt k * dist p x) * Real.sinc (Real.sqrt k * dist p y))) := by
  set r := Real.sqrt k
  have hr : 0 < r := Real.sqrt_pos.mpr hk
  set a := r * dist p x
  set b := r * dist p y
  set c := r * dist x y
  have ha_pos : 0 < a := mul_pos hr (dist_pos.2 hx.symm)
  have hb_pos : 0 < b := mul_pos hr (dist_pos.2 hy.symm)
  have ha_lt : a < Real.pi := by
    rw [show a = r * dist p x by rfl, mul_comm]; exact (lt_div_iff₀ hr).1 hx_dom
  have hb_lt : b < Real.pi := by
    rw [show b = r * dist p y by rfl, mul_comm]; exact (lt_div_iff₀ hr).1 hy_dom
  have hsa : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt).ne'
  have hsb : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt).ne'
  have hsinc_a : Real.sinc a ≠ 0 := by
    intro h0
    apply hsa
    rw [← mul_sinc_eq_sin a, h0, mul_zero]
  have hsinc_b : Real.sinc b ≠ 0 := by
    intro h0
    apply hsb
    rw [← mul_sinc_eq_sin b, h0, mul_zero]
  rw [comparisonCosK_def, ite_eq_right (not_lt.2 hk.le), ite_eq_right hk.ne', comparisonCos_def]
  have hlhs : 1 - (Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b) =
      (Real.cos (a - b) - Real.cos c) / (Real.sin a * Real.sin b) := by
    rw [Real.cos_sub]
    field_simp [hsa, hsb]
    ring
  have hcos_sub : Real.cos (a - b) - Real.cos c =
      2 * Real.sin ((c + (a - b)) / 2) * Real.sin ((c - (a - b)) / 2) := by
    rw [Real.cos_sub_cos]
    have h1 : (a - b + c) / 2 = (c + (a - b)) / 2 := by ring
    have h2 : (a - b - c) / 2 = -((c - (a - b)) / 2) := by ring
    rw [h1, h2, Real.sin_neg]
    ring
  change 1 - (Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b) =
      (1 - (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y)) *
        (Real.sinc ((c + (a - b)) / 2) * Real.sinc ((c - (a - b)) / 2) /
          (Real.sinc a * Real.sinc b))
  rw [hlhs, hcos_sub]
  have h0 : 1 - (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y) =
      (c ^ 2 - (a - b) ^ 2) / (2 * a * b) := by
    dsimp only [a, b, c]
    field_simp [(dist_pos.2 hx.symm).ne', (dist_pos.2 hy.symm).ne', hr.ne']
    ring
  rw [h0]
  have hs1 : Real.sin ((c + (a - b)) / 2) = ((c + (a - b)) / 2) * Real.sinc ((c + (a - b)) / 2) :=
    (mul_sinc_eq_sin _).symm
  have hs2 : Real.sin ((c - (a - b)) / 2) = ((c - (a - b)) / 2) * Real.sinc ((c - (a - b)) / 2) :=
    (mul_sinc_eq_sin _).symm
  have hsin_a : Real.sin a = a * Real.sinc a := (mul_sinc_eq_sin a).symm
  have hsin_b : Real.sin b = b * Real.sinc b := (mul_sinc_eq_sin b).symm
  rw [hs1, hs2, hsin_a, hsin_b]
  field_simp [ha_pos.ne', hb_pos.ne', hsinc_a, hsinc_b]
  ring

private lemma tendsto_comparisonCosK_sub_comparisonCos {X : Type*} [MetricSpace X] (k : ℝ)
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonCosK k p (γ q.1) (σ q.2) - comparisonCos p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · set r := Real.sqrt (-k)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hk)
    let C : ℝ × ℝ → ℝ := fun q ↦
      Real.sinh (r * max (q.1 * dist p x) (q.2 * dist p y)) /
        (r * max (q.1 * dist p x) (q.2 * dist p y))
    have hR_pos : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        0 < max (q.1 * dist p x) (q.2 * dist p y) := fun q hq ↦
      lt_max_of_lt_left (mul_pos hq.1.1 (dist_pos.2 hx.symm))
    have hR_tendsto : Tendsto (fun q : ℝ × ℝ ↦ r * max (q.1 * dist p x) (q.2 * dist p y))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hfst : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
          tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
        have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
          tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
        have ht1 : Tendsto (fun q : ℝ × ℝ ↦ q.1 * dist p x) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
          simpa using hfst.mul_const (dist p x)
        have ht2 : Tendsto (fun q : ℝ × ℝ ↦ q.2 * dist p y) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
          simpa using hsnd.mul_const (dist p y)
        simpa [max_self, mul_zero] using (ht1.max ht2).const_mul r
      · filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
          with q hq
        exact mul_pos hr (hR_pos q hq)
    have hsinc_lim : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[>] 0) (𝓝 1) := by
      have hder : HasDerivAt Real.sinh (Real.cosh 0) 0 := Real.hasDerivAt_sinh 0
      rw [Real.cosh_zero] at hder
      have hlim := hder.tendsto_slope_zero
      refine hlim.mono_left (nhdsWithin_mono _ (fun _ hu ↦ ne_of_gt hu)) |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [div_eq_inv_mul]
    have hC_lim : Tendsto C (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := hsinc_lim.comp hR_tendsto
    have hbound : Tendsto (fun q : ℝ × ℝ ↦ 2 * (C q ^ 2 - 1)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa using ((hC_lim.pow 2).sub_const 1).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards with q
      rw [← comparisonCosK_zero p (γ q.1) (σ q.2)]
      exact sub_nonneg.2 (comparisonCosK_anti_k (p := p) (x := γ q.1) (y := σ q.2) hk.le
        fun h ↦ absurd h (lt_irrefl 0))
    · filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
        with q hq
      have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.le⟩
      have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
      set R := max (q.1 * dist p x) (q.2 * dist p y)
      have hR : 0 < R := hR_pos q hq
      have hx_le : dist p (γ q.1) ≤ R := by
        rw [hγ.dist_source_apply hq1]; exact le_max_left _ _
      have hy_le : dist p (σ q.2) ≤ R := by
        rw [hσ.dist_source_apply hq2]; exact le_max_right _ _
      have hsin := sin_comparisonAngle_div_two_le_of_neg hk hR hx_le hy_le
      have hhalf (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsn1 : 0 ≤ Real.sin (comparisonAngle p (γ q.1) (σ q.2) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (div_nonneg (comparisonAngle_nonneg _ _ _) zero_le_two)
          (by linarith [comparisonAngle_le_pi p (γ q.1) (σ q.2), Real.pi_pos])
      have hsn2 : 0 ≤ C q * Real.sin (comparisonAngleK k p (γ q.1) (σ q.2) / 2) :=
        mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.2 (mul_pos hr hR).le) (mul_pos hr hR).le)
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (div_nonneg (comparisonAngleK_nonneg _ _ _ _) zero_le_two)
            (by linarith [comparisonAngleK_le_pi k p (γ q.1) (σ q.2), Real.pi_pos]))
      have hsq := sq_le_sq₀ hsn1 hsn2 |>.2 hsin
      have h1_eq : 1 - comparisonCos p (γ q.1) (σ q.2) =
          2 * Real.sin (comparisonAngle p (γ q.1) (σ q.2) / 2) ^ 2 := by
        rw [← cos_comparisonAngle, hhalf]
      have h2_eq : 1 - comparisonCosK k p (γ q.1) (σ q.2) =
          2 * Real.sin (comparisonAngleK k p (γ q.1) (σ q.2) / 2) ^ 2 := by
        rw [← cos_comparisonAngleK_of_nonpos hk.le, hhalf]
      have hle_cos : 1 - comparisonCos p (γ q.1) (σ q.2) ≤
          C q ^ 2 * (1 - comparisonCosK k p (γ q.1) (σ q.2)) := by
        rw [h1_eq, h2_eq]
        nlinarith [mul_pow (C q) (Real.sin (comparisonAngleK k p (γ q.1) (σ q.2) / 2)) 2]
      have hmem := comparisonCosK_mem_Icc_of_nonpos hk.le p (γ q.1) (σ q.2)
      have hnn_C : 0 ≤ C q ^ 2 - 1 := by
        have h1C : 1 ≤ C q := by
          have hrR : 0 < r * R := mul_pos hr hR
          have hsub : 0 ≤ Real.sinh (r * R) - r * R := by
            simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone hrR.le
          exact (one_le_div hrR).2 (sub_nonneg.1 hsub)
        nlinarith
      nlinarith [hmem.1, hmem.2]
  · simp
  · set r := Real.sqrt k
    have hr : 0 < r := Real.sqrt_pos.mpr hk
    let ratio : ℝ × ℝ → ℝ := fun q ↦
      Real.sinc ((r * dist (γ q.1) (σ q.2) + (r * dist p (γ q.1) - r * dist p (σ q.2))) / 2) *
        Real.sinc ((r * dist (γ q.1) (σ q.2) - (r * dist p (γ q.1) - r * dist p (σ q.2))) / 2) /
        (Real.sinc (r * dist p (γ q.1)) * Real.sinc (r * dist p (σ q.2)))
    have hlim_a : Tendsto (fun q : ℝ × ℝ ↦ r * dist p (γ q.1)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
        tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ r * (q.1 * dist p x)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa using (ht.mul_const (dist p x)).const_mul r
      refine h0.congr' ?_
      filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
        with q hq
      rw [hγ.dist_source_apply ⟨hq.1.1.le, hq.1.2.le⟩]
    have hlim_b : Tendsto (fun q : ℝ × ℝ ↦ r * dist p (σ q.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
        tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ r * (q.2 * dist p y)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa using (ht.mul_const (dist p y)).const_mul r
      refine h0.congr' ?_
      filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
        with q hq
      rw [hσ.dist_source_apply ⟨hq.2.1.le, hq.2.2.le⟩]
    have hlim_c : Tendsto (fun q : ℝ × ℝ ↦ r * dist (γ q.1) (σ q.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hlim_a.add hlim_b) (fun _ ↦ mul_nonneg hr.le dist_nonneg) (fun q ↦ ?_)
      have htri := dist_triangle (γ q.1) p (σ q.2)
      rw [dist_comm (γ q.1) p] at htri
      linarith [mul_le_mul_of_nonneg_left htri hr.le]
    have hlim_u : Tendsto (fun q : ℝ × ℝ ↦
        (r * dist (γ q.1) (σ q.2) + (r * dist p (γ q.1) - r * dist p (σ q.2))) / 2)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa using ((hlim_c.add (hlim_a.sub hlim_b)).div_const 2)
    have hlim_v : Tendsto (fun q : ℝ × ℝ ↦
        (r * dist (γ q.1) (σ q.2) - (r * dist p (γ q.1) - r * dist p (σ q.2))) / 2)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa using ((hlim_c.sub (hlim_a.sub hlim_b)).div_const 2)
    have hratio_lim : Tendsto ratio (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
      have hs1 := Real.continuous_sinc.continuousAt.tendsto.comp hlim_u
      have hs2 := Real.continuous_sinc.continuousAt.tendsto.comp hlim_v
      have hs3 := Real.continuous_sinc.continuousAt.tendsto.comp hlim_a
      have hs4 := Real.continuous_sinc.continuousAt.tendsto.comp hlim_b
      simp only [Real.sinc_zero] at hs1 hs2 hs3 hs4
      have hdiv := (hs1.mul hs2).div (hs3.mul hs4) (by norm_num)
      simp only [mul_one, div_one] at hdiv
      exact hdiv
    have hbound : Tendsto (fun q : ℝ × ℝ ↦ 2 * |1 - ratio q|) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim).abs.const_mul 2
      simpa using hlim
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [sub_zero, Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    set δ := min 1 (Real.pi / (2 * r * (dist p x + dist p y + 1)))
    have hδ : 0 < δ := lt_min one_pos (div_pos Real.pi_pos (by positivity))
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioo_mem_nhdsGT hδ)] with q hq
    have hq1_le : q.1 ≤ 1 := hq.1.2.le.trans (min_le_left _ _)
    have hq2_le : q.2 ≤ 1 := hq.2.2.le.trans (min_le_left _ _)
    have hq1_Icc : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq1_le⟩
    have hq2_Icc : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq2_le⟩
    have hx_ne : γ q.1 ≠ p := fun h ↦
      (mul_pos hq.1.1 (dist_pos.2 hx.symm)).ne'
        (by simpa [h] using (hγ.dist_source_apply hq1_Icc).symm)
    have hy_ne : σ q.2 ≠ p := fun h ↦
      (mul_pos hq.2.1 (dist_pos.2 hy.symm)).ne'
        (by simpa [h] using (hσ.dist_source_apply hq2_Icc).symm)
    have hqx : dist p (γ q.1) < Real.pi / r := by
      rw [hγ.dist_source_apply hq1_Icc]
      have hq1_bd : q.1 < Real.pi / (2 * r * (dist p x + dist p y + 1)) :=
        hq.1.2.trans_le (min_le_right _ _)
      have hm : q.1 * dist p x ≤ q.1 * (dist p x + dist p y + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := p) (y := y)]) hq.1.1.le
      have h2 : q.1 * (dist p x + dist p y + 1) < Real.pi / (2 * r) := by
        rw [lt_div_iff₀ (by positivity)] at hq1_bd ⊢
        linarith
      linarith [show Real.pi / (2 * r) < Real.pi / r by
        rw [div_lt_div_iff₀ (by positivity) hr]; nlinarith [Real.pi_pos]]
    have hqy : dist p (σ q.2) < Real.pi / r := by
      rw [hσ.dist_source_apply hq2_Icc]
      have hq2_bd : q.2 < Real.pi / (2 * r * (dist p x + dist p y + 1)) :=
        hq.2.2.trans_le (min_le_right _ _)
      have hm : q.2 * dist p y ≤ q.2 * (dist p x + dist p y + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := p) (y := x)]) hq.2.1.le
      have h2 : q.2 * (dist p x + dist p y + 1) < Real.pi / (2 * r) := by
        rw [lt_div_iff₀ (by positivity)] at hq2_bd ⊢
        linarith
      linarith [show Real.pi / (2 * r) < Real.pi / r by
        rw [div_lt_div_iff₀ (by positivity) hr]; nlinarith [Real.pi_pos]]
    have heq := one_sub_comparisonCosK_pos_eq hk hx_ne hy_ne hqx hqy
    have hsub : comparisonCosK k p (γ q.1) (σ q.2) - comparisonCos p (γ q.1) (σ q.2) =
        (1 - comparisonCos p (γ q.1) (σ q.2)) * (1 - ratio q) := by
      linarith
    rw [hsub, abs_mul]
    have h0_mem := comparisonCos_mem_Icc p (γ q.1) (σ q.2)
    have h0_bd : |1 - comparisonCos p (γ q.1) (σ q.2)| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [h0_mem.2])]
      linarith [h0_mem.1]
    exact mul_le_mul_of_nonneg_right h0_bd (abs_nonneg _)

private lemma edist_sum3_le {X : Type*} [PseudoMetricSpace X] {a b c d e f u v w g h k : X}
    (hle : dist a b + dist c d + dist e f ≤ dist u v + dist w g + dist h k) :
    edist a b + edist c d + edist e f ≤ edist u v + edist w g + edist h k := by
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

private lemma comparisonCosK_anti_of_isCATKappaSpace_local {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : IsCATKappaSpace k X) {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Ioc (0 : ℝ) 1) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hperim : edist p (γ s₀) + edist p (σ t₀) + edist (γ s₀) (σ t₀) < 2 * catKappaDiameter k)
    {s s' t t' : ℝ} (hs : s ∈ Ioc (0 : ℝ) s₀) (hs' : s' ∈ Ioc (0 : ℝ) s₀)
    (ht : t ∈ Ioc (0 : ℝ) t₀) (ht' : t' ∈ Ioc (0 : ℝ) t₀) (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonCosK k p (γ s') (σ t') ≤ comparisonCosK k p (γ s) (σ t) := by
  have hs'1 : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2.trans hs₀.2⟩
  have ht'1 : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.trans ht₀.2⟩
  have hs₀1 : s₀ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs₀
  have ht₀1 : t₀ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht₀
  have hγs' : γ s' ≠ p := fun h ↦ (mul_pos hs'.1 (dist_pos.2 hx.symm)).ne'
    (by simpa [h] using (hγ.dist_source_apply hs'1).symm)
  have hσt' : σ t' ≠ p := fun h ↦ (mul_pos ht'.1 (dist_pos.2 hy.symm)).ne'
    (by simpa [h] using (hσ.dist_source_apply ht'1).symm)
  have hperim' :
      edist p (γ s') + edist p (σ t') + edist (γ s') (σ t') < 2 * catKappaDiameter k := by
    refine lt_of_le_of_lt (edist_sum3_le ?_) hperim
    have htri : dist (γ s') (σ t') ≤ dist (γ s') (γ s₀) + dist (γ s₀) (σ t₀) + dist (σ t₀) (σ t') :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (σ t₀) (σ t')] at htri
    have h1 := hγ.dist_source_apply hs'1
    have h2 := hγ.dist_source_apply hs₀1
    have h3 := hγ.dist_eq s' hs'1 s₀ hs₀1
    have h4 := hσ.dist_source_apply ht'1
    have h5 := hσ.dist_source_apply ht₀1
    have h6 := hσ.dist_eq t' ht'1 t₀ ht₀1
    rw [abs_of_nonpos (sub_nonpos.2 hs'.2), neg_sub] at h3
    rw [abs_of_nonpos (sub_nonpos.2 ht'.2), neg_sub] at h6
    linarith
  have hγ' : TauCeti.IsGeodesicSegment (fun u ↦ γ (AffineMap.lineMap 0 s' u)) p (γ s') := by
    simpa only [hγ.source] using hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) hs'1
  have hσ' : TauCeti.IsGeodesicSegment (fun u ↦ σ (AffineMap.lineMap 0 t' u)) p (σ t') := by
    simpa only [hσ.source] using hσ.comp_lineMap (left_mem_Icc.2 zero_le_one) ht'1
  have hu : s / s' ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 hs'.1, (div_le_one hs'.1).2 hss'⟩
  have hv : t / t' ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht.1 ht'.1, (div_le_one ht'.1).2 htt'⟩
  have hang := hk.2.2 p (γ s') (σ t') _ _ hγs' hσt' hγ' hσ' hperim' (s / s') hu (t / t') hv
  have hl1 : AffineMap.lineMap (0 : ℝ) s' (s / s') = s := by
    rw [AffineMap.lineMap_apply_ring']; field_simp [hs'.1.ne']; ring
  have hl2 : AffineMap.lineMap (0 : ℝ) t' (t / t') = t := by
    rw [AffineMap.lineMap_apply_ring']; field_simp [ht'.1.ne']; ring
  rw [hl1, hl2] at hang
  have hdom1 : 0 < k → dist p (γ s') < Real.pi / Real.sqrt k ∧
      dist p (σ t') < Real.pi / Real.sqrt k ∧
      dist p (γ s') + dist p (σ t') + dist (γ s') (σ t') ≤ 2 * Real.pi / Real.sqrt k :=
    fun hk_pos ↦ by
      obtain ⟨h1, h2, _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim'
      exact ⟨edist_lt_catKappaDiameter_iff.1 h1 hk_pos, edist_lt_catKappaDiameter_iff.1 h2 hk_pos,
        (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim' hk_pos).le⟩
  have hdom2 : 0 < k → dist p (γ s) < Real.pi / Real.sqrt k ∧
      dist p (σ t) < Real.pi / Real.sqrt k ∧
      dist p (γ s) + dist p (σ t) + dist (γ s) (σ t) ≤ 2 * Real.pi / Real.sqrt k :=
    fun hk_pos ↦ by
      have hperim'' :
          edist p (γ s) + edist p (σ t) + edist (γ s) (σ t) < 2 * catKappaDiameter k := by
        refine lt_of_le_of_lt (edist_sum3_le ?_) hperim'
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hs₀.2⟩
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans ht₀.2⟩
        have htri : dist (γ s) (σ t) ≤ dist (γ s) (γ s') + dist (γ s') (σ t') + dist (σ t') (σ t) :=
          dist_triangle4 _ _ _ _
        rw [dist_comm (σ t') (σ t)] at htri
        have h3 := hγ.dist_eq s hs1 s' hs'1
        have h6 := hσ.dist_eq t ht1 t' ht'1
        rw [abs_of_nonpos (sub_nonpos.2 hss'), neg_sub] at h3
        rw [abs_of_nonpos (sub_nonpos.2 htt'), neg_sub] at h6
        linarith [hγ.dist_source_apply hs1, hγ.dist_source_apply hs'1,
          hσ.dist_source_apply ht1, hσ.dist_source_apply ht'1]
      obtain ⟨h1, h2, _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim''
      exact ⟨edist_lt_catKappaDiameter_iff.1 h1 hk_pos, edist_lt_catKappaDiameter_iff.1 h2 hk_pos,
        (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim'' hk_pos).le⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
  rw [comparisonAngleK_def, comparisonAngleK_def,
    Real.cos_arccos (comparisonCosK_mem_Icc p (γ s) (σ t) hdom2).1
      (comparisonCosK_mem_Icc p (γ s) (σ t) hdom2).2,
    Real.cos_arccos (comparisonCosK_mem_Icc p (γ s') (σ t') hdom1).1
      (comparisonCosK_mem_Icc p (γ s') (σ t') hdom1).2] at hcos
  exact hcos

/-- For two nondegenerate geodesic segments starting at $p$ whose endpoints have triangle perimeter
strictly below $2 D_\kappa$, their Alexandrov angle exists and is bounded above by the constant-
curvature comparison angle `Metric.comparisonAngleK k p x y`. -/
theorem IsCATKappaSpace.hasAlexandrovAngle_and_le_of_perim_lt {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : IsCATKappaSpace k X) {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter k) :
    HasAlexandrovAngle γ σ ∧ alexandrovAngle γ σ ≤ comparisonAngleK k p x y := by
  have hanti : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ t' ∈ Ioc (0 : ℝ) 1,
      s ≤ s' → t ≤ t' → comparisonCosK k p (γ s') (σ t') ≤ comparisonCosK k p (γ s) (σ t) :=
    fun s hs s' hs' t ht t' ht' hss' htt' ↦
      comparisonCosK_anti_of_isCATKappaSpace_local hk hx hy hγ hσ
        ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩ (by simpa [hγ.target, hσ.target] using hperim)
        hs hs' ht ht' hss' htt'
  have hmono : ∀ q₁ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ∀ q₂ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      q₁.1 ≤ q₂.1 → q₁.2 ≤ q₂.2 →
        comparisonAngleK k p (γ q₁.1) (σ q₁.2) ≤ comparisonAngleK k p (γ q₂.1) (σ q₂.2) :=
    fun _ hq₁ _ hq₂ h₁ h₂ ↦ by
      rw [comparisonAngleK_def, comparisonAngleK_def]
      exact Real.arccos_le_arccos (hanti _ hq₁.1 _ hq₂.1 _ hq₁.2 _ hq₂.2 h₁ h₂)
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  set g : ℝ × ℝ → ℝ := fun q ↦ comparisonAngleK k p (γ q.1) (σ q.2)
  set θ : ℝ := sInf (g '' S)
  have hS_ne : (g '' S).Nonempty :=
    ⟨g (1, 1), (1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩
  have hS_bdd : BddBelow (g '' S) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact comparisonAngleK_nonneg _ _ _ _⟩
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ioc_self
  have hg_tendsto : Tendsto g (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
      exact ha.trans_le (csInf_le hS_bdd ⟨q, hq, rfl⟩)
    · obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne hb
      have hIoc1 : Ioc (0 : ℝ) q₀.1 ∈ 𝓝[>] (0 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsGT hq₀.1.1) Ioo_subset_Ioc_self
      have hIoc2 : Ioc (0 : ℝ) q₀.2 ∈ 𝓝[>] (0 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsGT hq₀.2.1) Ioo_subset_Ioc_self
      filter_upwards [Filter.prod_mem_prod hIoc1 hIoc2] with q hq
      have hqS : q ∈ S := ⟨⟨hq.1.1, hq.1.2.trans hq₀.1.2⟩, ⟨hq.2.1, hq.2.2.trans hq₀.2.2⟩⟩
      exact (hmono q hqS q₀ hq₀ hq.1.2 hq.2.2).trans_lt hlt
  have hcos_k : Tendsto (fun q : ℝ × ℝ ↦ comparisonCosK k p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) :=
    (Real.continuous_cos.continuousAt.tendsto.comp hg_tendsto).congr' <| by
      filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
      rcases le_or_gt k 0 with hk0 | hk0
      · exact cos_comparisonAngleK_of_nonpos hk0 _ _ _
      · have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq.1
        have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq.2
        have hperim_q :
            edist p (γ q.1) + edist p (σ q.2) + edist (γ q.1) (σ q.2) < 2 * catKappaDiameter k := by
          refine lt_of_le_of_lt (edist_sum3_le ?_) hperim
          have htri : dist (γ q.1) (σ q.2) ≤ dist (γ q.1) x + dist x y + dist y (σ q.2) :=
            dist_triangle4 _ _ _ _
          have h1 := hγ.dist_source_apply hq1
          have h2 := hγ.dist_apply_target hq1
          have h3 := hσ.dist_source_apply hq2
          have h4 := hσ.dist_apply_target hq2
          rw [dist_comm y (σ q.2)] at htri
          linarith
        obtain ⟨h1, h2, _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim_q
        exact cos_comparisonAngleK_of_pos (edist_lt_catKappaDiameter_iff.1 h1 hk0)
          (edist_lt_catKappaDiameter_iff.1 h2 hk0)
          (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_q hk0).le
  have hcos_0 : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
    have hdiff := tendsto_comparisonCosK_sub_comparisonCos k hx hy hγ hσ
    simpa using hcos_k.sub hdiff
  have hang_0 : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) := by
    have hnb : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      Filter.prod_neBot.2 ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
    have hθ_mem : θ ∈ Icc 0 Real.pi := isClosed_Icc.mem_of_tendsto hg_tendsto
      (Eventually.of_forall fun q ↦
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩)
    have hlim := Real.continuous_arccos.continuousAt.tendsto.comp hcos_0
    simp only [Function.comp_def, Real.arccos_cos hθ_mem.1 hθ_mem.2,
      ← comparisonAngle_def] at hlim
    exact hlim.congr fun _ ↦ by rw [hγ.source]
  refine ⟨hasAlexandrovAngle_iff.2 ⟨θ, hang_0⟩, ?_⟩
  rw [alexandrovAngle_eq_of_tendsto hang_0]
  have hle : θ ≤ g (1, 1) :=
    csInf_le hS_bdd ⟨(1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩
  simpa [g, hγ.target, hσ.target] using hle

end SmallAngleLimits

section AlgebraicAlexandrovLemma

private lemma comparisonCosK_le_of_sum_angle_ge_pi {X : Type*} [MetricSpace X] {k : ℝ}
    {p u x y : X} (hu_p : u ≠ p) (hu_x : u ≠ x) (hu_y : u ≠ y) (hy_p : y ≠ p)
    (ha_add : dist p u + dist u x = dist p x)
    (hdom : 0 < k → dist p x < Real.pi / Real.sqrt k ∧ dist p y < Real.pi / Real.sqrt k ∧
      dist u y < Real.pi / Real.sqrt k)
    (hsum : comparisonCosK k u p y + comparisonCosK k u x y ≤ 0) :
    comparisonCosK k p x y ≤ comparisonCosK k p u y := by
  have ha₁ : 0 < dist p u := dist_pos.2 hu_p.symm
  have ha₂ : 0 < dist u x := dist_pos.2 hu_x
  have ha : 0 < dist p x := by linarith
  have hb : 0 < dist p y := dist_pos.2 hy_p.symm
  have hd : 0 < dist u y := dist_pos.2 hu_y
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · set r := Real.sqrt (-k)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hk)
    set s₁ := Real.sinh (r * dist p u)
    set s₂ := Real.sinh (r * dist u x)
    set s := Real.sinh (r * dist p x)
    set sb := Real.sinh (r * dist p y)
    set sd := Real.sinh (r * dist u y)
    set c₁ := Real.cosh (r * dist p u)
    set c₂ := Real.cosh (r * dist u x)
    set c := Real.cosh (r * dist p x)
    set cb := Real.cosh (r * dist p y)
    set cd := Real.cosh (r * dist u y)
    set cc := Real.cosh (r * dist x y)
    have hs₁ : 0 < s₁ := Real.sinh_pos_iff.2 (mul_pos hr ha₁)
    have hs₂ : 0 < s₂ := Real.sinh_pos_iff.2 (mul_pos hr ha₂)
    have hs : 0 < s := Real.sinh_pos_iff.2 (mul_pos hr ha)
    have hsb : 0 < sb := Real.sinh_pos_iff.2 (mul_pos hr hb)
    have hsd : 0 < sd := Real.sinh_pos_iff.2 (mul_pos hr hd)
    have hadd_s : s = s₁ * c₂ + c₁ * s₂ := by
      dsimp only [s, s₁, c₂, c₁, s₂]
      rw [← ha_add, mul_add, Real.sinh_add]
    have hsub_s : s₂ = s * c₁ - c * s₁ := by
      dsimp only [s₂, s, c₁, c, s₁]
      rw [show dist u x = dist p x - dist p u by linarith, mul_sub, Real.sinh_sub]
    rw [comparisonCosK_of_neg hk, comparisonCosK_of_neg hk, dist_comm u p] at hsum
    have hden1 : 0 < s₁ * sd := mul_pos hs₁ hsd
    have hden2 : 0 < s₂ * sd := mul_pos hs₂ hsd
    change (c₁ * cd - cb) / (s₁ * sd) + (c₂ * cd - cc) / (s₂ * sd) ≤ 0 at hsum
    have hsum' : s₂ * (c₁ * cd - cb) + s₁ * (c₂ * cd - cc) ≤ 0 := by
      rw [div_add_div _ _ hden1.ne' hden2.ne', div_nonpos_iff] at hsum
      have hnum : (c₁ * cd - cb) * (s₂ * sd) + (s₁ * sd) * (c₂ * cd - cc) ≤ 0 := by
        rcases hsum with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [mul_pos hden1 hden2]
        · exact h1
      have hsd_mul : sd * (s₂ * (c₁ * cd - cb) + s₁ * (c₂ * cd - cc)) ≤ 0 := by linarith
      exact (mul_nonpos_iff.1 hsd_mul).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hsd.not_ge)
    have hineq : s * cd ≤ s₂ * cb + s₁ * cc := by rw [hadd_s]; linarith [hsum']
    rw [comparisonCosK_of_neg hk, comparisonCosK_of_neg hk]
    change (c * cb - cc) / (s * sb) ≤ (c₁ * cb - cd) / (s₁ * sb)
    rw [div_le_div_iff₀ (mul_pos hs hsb) (mul_pos hs₁ hsb)]
    have hmul : s₁ * (c * cb - cc) ≤ s * (c₁ * cb - cd) := by rw [hsub_s] at hineq; linarith [hineq]
    nlinarith [mul_le_mul_of_nonneg_right hmul hsb.le]
  · simp only [comparisonCosK_zero, comparisonCos_def] at hsum ⊢
    rw [dist_comm u p] at hsum
    have hden1 : 0 < 2 * dist p u * dist u y := by positivity
    have hden2 : 0 < 2 * dist u x * dist u y := by positivity
    rw [div_add_div _ _ hden1.ne' hden2.ne', div_nonpos_iff] at hsum
    have hnum : (dist p u ^ 2 + dist u y ^ 2 - dist p y ^ 2) * (2 * dist u x * dist u y) +
        (2 * dist p u * dist u y) * (dist u x ^ 2 + dist u y ^ 2 - dist x y ^ 2) ≤ 0 := by
      rcases hsum with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith [mul_pos hden1 hden2]
      · exact h1
    have hquad : dist u x * (dist p u ^ 2 + dist u y ^ 2 - dist p y ^ 2) +
        dist p u * (dist u x ^ 2 + dist u y ^ 2 - dist x y ^ 2) ≤ 0 := by
      have hfac : 2 * dist u y * (dist u x * (dist p u ^ 2 + dist u y ^ 2 - dist p y ^ 2) +
          dist p u * (dist u x ^ 2 + dist u y ^ 2 - dist x y ^ 2)) ≤ 0 := by linarith
      exact (mul_nonpos_iff.1 hfac).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (by linarith))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha₂_eq : dist u x = dist p x - dist p u := by linarith
    have hmul : dist p u * (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) ≤
        dist p x * (dist p u ^ 2 + dist p y ^ 2 - dist u y ^ 2) := by
      rw [ha₂_eq] at hquad
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hmul (mul_pos (by norm_num : (0 : ℝ) < 2) hb).le]
  · set r := Real.sqrt k
    have hr : 0 < r := Real.sqrt_pos.mpr hk
    have hdom' := hdom hk
    have ha₁_lt : dist p u < Real.pi / r := by linarith [hdom'.1, ha₂]
    have ha₂_lt : dist u x < Real.pi / r := by linarith [hdom'.1, ha₁]
    set s₁ := Real.sin (r * dist p u)
    set s₂ := Real.sin (r * dist u x)
    set s := Real.sin (r * dist p x)
    set sb := Real.sin (r * dist p y)
    set sd := Real.sin (r * dist u y)
    set c₁ := Real.cos (r * dist p u)
    set c₂ := Real.cos (r * dist u x)
    set c := Real.cos (r * dist p x)
    set cb := Real.cos (r * dist p y)
    set cd := Real.cos (r * dist u y)
    set cc := Real.cos (r * dist x y)
    have hsin_pos : ∀ {w : ℝ}, 0 < w → w < Real.pi / r → 0 < Real.sin (r * w) := fun hw1 hw2 ↦
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hw1)
        (by rw [mul_comm]; exact (lt_div_iff₀ hr).1 hw2)
    have hs₁ : 0 < s₁ := hsin_pos ha₁ ha₁_lt
    have hs₂ : 0 < s₂ := hsin_pos ha₂ ha₂_lt
    have hs : 0 < s := hsin_pos ha hdom'.1
    have hsb : 0 < sb := hsin_pos hb hdom'.2.1
    have hsd : 0 < sd := hsin_pos hd hdom'.2.2
    have hadd_s : s = s₁ * c₂ + c₁ * s₂ := by
      dsimp only [s, s₁, c₂, c₁, s₂]
      rw [← ha_add, mul_add, Real.sin_add]
    have hsub_s : s₂ = s * c₁ - c * s₁ := by
      dsimp only [s₂, s, c₁, c, s₁]
      rw [show dist u x = dist p x - dist p u by linarith, mul_sub, Real.sin_sub]
    rw [comparisonCosK_def, comparisonCosK_def, dist_comm u p] at hsum
    simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte] at hsum
    change (cb - c₁ * cd) / (s₁ * sd) + (cc - c₂ * cd) / (s₂ * sd) ≤ 0 at hsum
    have hden1 : 0 < s₁ * sd := mul_pos hs₁ hsd
    have hden2 : 0 < s₂ * sd := mul_pos hs₂ hsd
    have hsum' : s₂ * (cb - c₁ * cd) + s₁ * (cc - c₂ * cd) ≤ 0 := by
      rw [div_add_div _ _ hden1.ne' hden2.ne', div_nonpos_iff] at hsum
      have hnum : (cb - c₁ * cd) * (s₂ * sd) + (s₁ * sd) * (cc - c₂ * cd) ≤ 0 := by
        rcases hsum with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [mul_pos hden1 hden2]
        · exact h1
      have hsd_mul : sd * (s₂ * (cb - c₁ * cd) + s₁ * (cc - c₂ * cd)) ≤ 0 := by linarith
      exact (mul_nonpos_iff.1 hsd_mul).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hsd.not_ge)
    have hineq : s₂ * cb + s₁ * cc ≤ s * cd := by rw [hadd_s]; linarith [hsum']
    rw [comparisonCosK_def, comparisonCosK_def]
    simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte]
    change (cc - c * cb) / (s * sb) ≤ (cd - c₁ * cb) / (s₁ * sb)
    rw [div_le_div_iff₀ (mul_pos hs hsb) (mul_pos hs₁ hsb)]
    have hmul : s₁ * (cc - c * cb) ≤ s * (cd - c₁ * cb) := by rw [hsub_s] at hineq; linarith [hineq]
    nlinarith [mul_le_mul_of_nonneg_right hmul hsb.le]

end AlgebraicAlexandrovLemma

private lemma isCATKappaSpace_one_sided_mono {X : Type*} [MetricSpace X] {κ₁ κ₂ : ℝ}
    (h1 : IsCATKappaSpace κ₁ X) (h12 : κ₁ ≤ κ₂) {p x y : X} {γ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ₂)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    comparisonAngleK κ₂ p (γ s) y ≤ comparisonAngleK κ₂ p x y := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [hγ.target]
  set u := γ s
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hu_p : u ≠ p := fun h ↦ (mul_pos hs.1 (dist_pos.2 hx.symm)).ne'
    (by simpa [u, h] using (hγ.dist_source_apply hsI).symm)
  have hu_x : u ≠ x := fun h ↦ (mul_pos (sub_pos.2 hs_lt) (dist_pos.2 hx.symm)).ne'
    (by simpa [u, h] using (hγ.dist_apply_target hsI).symm)
  by_cases huy : u = y
  · rw [huy]
    have hdom : 0 < κ₂ → dist p y < Real.pi / Real.sqrt κ₂ ∧ dist p y < Real.pi / Real.sqrt κ₂ ∧
        dist p y + dist p y + dist y y ≤ 2 * Real.pi / Real.sqrt κ₂ := fun hk₂ ↦ by
      have hreal := edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim hk₂
      have hpy : dist p y < Real.pi / Real.sqrt κ₂ := by
        have htri := dist_triangle p x y
        have h2 : 2 * Real.pi / Real.sqrt κ₂ = 2 * (Real.pi / Real.sqrt κ₂) := by ring
        linarith
      exact ⟨hpy, hpy, by rw [dist_self, add_zero, mul_div_assoc]; linarith⟩
    have hcos_self : comparisonCosK κ₂ p y y = 1 := by
      rw [comparisonCosK_def]
      rcases lt_trichotomy κ₂ 0 with hk₂ | rfl | hk₂
      · simp only [hk₂, ↓reduceIte, dist_self, mul_zero, Real.cosh_zero]
        have hsh : Real.sinh (Real.sqrt (-κ₂) * dist p y) ≠ 0 :=
          (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk₂))
            (dist_pos.2 hy.symm))).ne'
        field_simp [hsh]
        linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ₂) * dist p y)]
      · simp [comparisonCos_self hy]
      · simp only [not_lt.2 hk₂.le, hk₂.ne', ↓reduceIte, dist_self, mul_zero, Real.cos_zero]
        have hsn : Real.sin (Real.sqrt κ₂ * dist p y) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.2 hk₂) (dist_pos.2 hy.symm))
            (by rw [mul_comm]; exact (lt_div_iff₀ (Real.sqrt_pos.2 hk₂)).1 (hdom hk₂).1)).ne'
        field_simp [hsn]
        linarith [Real.sin_sq_add_cos_sq (Real.sqrt κ₂ * dist p y)]
    rw [comparisonAngleK_def, hcos_self, Real.arccos_one]
    exact comparisonAngleK_nonneg _ _ _ _
  have ha_add : dist p u + dist u x = dist p x := by
    rw [hγ.dist_source_apply hsI, hγ.dist_apply_target hsI]
    ring
  have hperim_upy : edist p u + edist p y + edist u y < 2 * catKappaDiameter κ₂ :=
    (edist_sum3_le (by linarith [dist_triangle u x y])).trans_lt hperim
  have hperim_uxy : edist u x + edist u y + edist x y < 2 * catKappaDiameter κ₂ :=
    (edist_sum3_le
      (by have htri := dist_triangle u p y; rw [dist_comm u p] at htri; linarith)).trans_lt hperim
  have hed_uy : edist u y < catKappaDiameter κ₁ :=
    (edist_lt_catKappaDiameter_of_perim_lt hperim_upy).2.2.trans_le (catKappaDiameter_anti h12)
  obtain ⟨τ, hτ⟩ := h1.2.1 u y hed_uy
  let γL : ℝ → X := fun t ↦ γ (AffineMap.lineMap s 0 t)
  let γR : ℝ → X := fun t ↦ γ (AffineMap.lineMap s 1 t)
  have hγL : TauCeti.IsGeodesicSegment γL u p := by
    simpa only [hγ.source] using hγ.comp_lineMap hsI (left_mem_Icc.2 zero_le_one)
  have hγR : TauCeti.IsGeodesicSegment γR u x := by
    simpa only [hγ.target] using hγ.comp_lineMap hsI (right_mem_Icc.2 zero_le_one)
  have hperim_upy1 : edist u p + edist u y + edist p y < 2 * catKappaDiameter κ₁ := by
    have hcomm : edist u p + edist u y + edist p y = edist p u + edist p y + edist u y := by
      rw [edist_comm u p]; ring
    rw [hcomm]
    exact hperim_upy.trans_le (mul_le_mul_of_nonneg_left (catKappaDiameter_anti h12) zero_le_two)
  have hperim_uxy1 : edist u x + edist u y + edist x y < 2 * catKappaDiameter κ₁ :=
    hperim_uxy.trans_le (mul_le_mul_of_nonneg_left (catKappaDiameter_anti h12) zero_le_two)
  obtain ⟨hHas1, hle1⟩ :=
    h1.hasAlexandrovAngle_and_le_of_perim_lt hu_p.symm (Ne.symm huy) hγL hτ hperim_upy1
  obtain ⟨hHas2, hle2⟩ :=
    h1.hasAlexandrovAngle_and_le_of_perim_lt (Ne.symm huy) hu_x.symm hτ hγR
      (by rw [edist_comm y x, add_comm (edist u y) (edist u x)]; exact hperim_uxy1)
  have htend_pi : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γL 0) (γL q.1) (γR q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 Real.pi) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
      with q hq
    have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.le⟩
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
    have hne1 : γL q.1 ≠ u := fun h ↦
      (mul_pos hq.1.1 (dist_pos.2 hu_p)).ne'
        (by simpa [h] using (hγL.dist_source_apply hq1).symm)
    have hne2 : γR q.2 ≠ u := fun h ↦
      (mul_pos hq.2.1 (dist_pos.2 hu_x)).ne'
        (by simpa [h] using (hγR.dist_source_apply hq2).symm)
    rw [hγL.source, eq_comm, comparisonAngle_eq_pi_iff hne1 hne2]
    have hl1 : AffineMap.lineMap s 0 q.1 = (1 - q.1) * s := by
      rw [AffineMap.lineMap_apply_ring']; ring
    have hl2 : AffineMap.lineMap s 1 q.2 = s + q.2 * (1 - s) := by
      rw [AffineMap.lineMap_apply_ring']; ring
    have hm1 : AffineMap.lineMap s 0 q.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hsI.1, hq1.1, hq1.2], by nlinarith [hsI.2, hq1.1, hq1.2]⟩
    have hm2 : AffineMap.lineMap s 1 q.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hsI.1, hq2.1, hq2.2], by nlinarith [hsI.2, hq2.1, hq2.2]⟩
    have hd1 : dist (γL q.1) u = q.1 * dist p u := by
      rw [dist_comm, hγL.dist_source_apply hq1, dist_comm u p]
    have hd2 : dist u (γR q.2) = q.2 * dist u x := hγR.dist_source_apply hq2
    have hd12 : dist (γL q.1) (γR q.2) =
        |(1 - q.1) * s - (s + q.2 * (1 - s))| * dist p x := by
      dsimp only [γL, γR]
      rw [← hl1, ← hl2]
      exact hγ.dist_eq _ hm1 _ hm2
    have hneg : (1 - q.1) * s - (s + q.2 * (1 - s)) ≤ 0 := by
      nlinarith [hsI.1, hsI.2, hq1.1, hq2.1]
    rw [hd1, hd2, hd12, abs_of_nonpos hneg, hγ.dist_source_apply hsI, hγ.dist_apply_target hsI]
    ring
  have hHas12 : HasAlexandrovAngle γL γR := hasAlexandrovAngle_iff.2 ⟨Real.pi, htend_pi⟩
  have h12_eq : alexandrovAngle γL γR = Real.pi := alexandrovAngle_eq_of_tendsto htend_pi
  have htri_ang := alexandrovAngle_triangle hu_p.symm (Ne.symm huy) hu_x.symm hγL hτ hγR
    hHas1 hHas2 hHas12
  rw [h12_eq] at htri_ang
  have hτ_comm : alexandrovAngle τ γR = alexandrovAngle γR τ :=
    alexandrovAngle_comm (hτ.source.trans hγR.source.symm)
  have hdom_upy : 0 < κ₂ → dist u p < Real.pi / Real.sqrt κ₂ ∧ dist u y < Real.pi / Real.sqrt κ₂ ∧
      dist u p + dist u y + dist p y ≤ 2 * Real.pi / Real.sqrt κ₂ := fun hk₂ ↦ by
    have hup_comm : edist u p + edist u y + edist p y = edist p u + edist p y + edist u y := by
      rw [edist_comm u p]; ring
    have hperim_upy' := hup_comm ▸ hperim_upy
    obtain ⟨h1', h2', _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim_upy'
    exact ⟨edist_lt_catKappaDiameter_iff.1 h1' hk₂, edist_lt_catKappaDiameter_iff.1 h2' hk₂,
      (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_upy' hk₂).le⟩
  have hdom_uxy : 0 < κ₂ → dist u x < Real.pi / Real.sqrt κ₂ ∧ dist u y < Real.pi / Real.sqrt κ₂ ∧
      dist u x + dist u y + dist x y ≤ 2 * Real.pi / Real.sqrt κ₂ := fun hk₂ ↦ by
    obtain ⟨h1', h2', _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim_uxy
    exact ⟨edist_lt_catKappaDiameter_iff.1 h1' hk₂, edist_lt_catKappaDiameter_iff.1 h2' hk₂,
      (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_uxy hk₂).le⟩
  have hdom_uxy' : 0 < κ₂ → dist u y < Real.pi / Real.sqrt κ₂ ∧ dist u x < Real.pi / Real.sqrt κ₂ ∧
      dist u y + dist u x + dist y x ≤ 2 * Real.pi / Real.sqrt κ₂ := fun hk₂ ↦ by
    have h := hdom_uxy hk₂
    refine ⟨h.2.1, h.1, ?_⟩
    rw [dist_comm y x]; linarith [h.2.2]
  have hm1 := comparisonAngleK_mono_k h12 u p y hdom_upy
  have hm2 := comparisonAngleK_mono_k h12 u y x hdom_uxy'
  have hpi_le : Real.pi ≤ comparisonAngleK κ₂ u p y + comparisonAngleK κ₂ u x y := by
    rw [comparisonAngleK_comm κ₂ u x y]
    linarith [htri_ang, hle1, hle2, hτ_comm]
  have hcos_sum : comparisonCosK κ₂ u p y + comparisonCosK κ₂ u x y ≤ 0 := by
    have hcos_le : Real.cos (comparisonAngleK κ₂ u p y) ≤
        Real.cos (Real.pi - comparisonAngleK κ₂ u x y) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨sub_nonneg.2 (comparisonAngleK_le_pi _ _ _ _),
          sub_le_self _ (comparisonAngleK_nonneg _ _ _ _)⟩
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
        (by linarith)
    rw [Real.cos_pi_sub] at hcos_le
    rcases le_or_gt κ₂ 0 with hk₂ | hk₂
    · rw [cos_comparisonAngleK_of_nonpos hk₂, cos_comparisonAngleK_of_nonpos hk₂] at hcos_le
      linarith
    · rw [cos_comparisonAngleK_of_pos (hdom_upy hk₂).1 (hdom_upy hk₂).2.1 (hdom_upy hk₂).2.2,
        cos_comparisonAngleK_of_pos (hdom_uxy hk₂).1 (hdom_uxy hk₂).2.1
          (hdom_uxy hk₂).2.2] at hcos_le
      linarith
  have hdom_top : 0 < κ₂ → dist p x < Real.pi / Real.sqrt κ₂ ∧ dist p y < Real.pi / Real.sqrt κ₂ ∧
      dist u y < Real.pi / Real.sqrt κ₂ := fun hk₂ ↦ by
    obtain ⟨h1', h2', _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim
    exact ⟨edist_lt_catKappaDiameter_iff.1 h1' hk₂, edist_lt_catKappaDiameter_iff.1 h2' hk₂,
      (hdom_upy hk₂).2.1⟩
  have hcos_le := comparisonCosK_le_of_sum_angle_ge_pi hu_p hu_x huy hy ha_add hdom_top hcos_sum
  rw [comparisonAngleK_def, comparisonAngleK_def]
  exact Real.arccos_le_arccos hcos_le

/-- **Bridson–Haefliger curvature monotonicity**: every $\mathrm{CAT}(\kappa_1)$ metric space
is $\mathrm{CAT}(\kappa_2)$ whenever $\kappa_1 \le \kappa_2$. -/
theorem IsCATKappaSpace.mono_of_le {X : Type*} [MetricSpace X] {κ₁ κ₂ : ℝ}
    (h₁ : IsCATKappaSpace κ₁ X) (h12 : κ₁ ≤ κ₂) : IsCATKappaSpace κ₂ X := by
  refine ⟨h₁.1, fun x y hxy ↦ h₁.2.1 x y (hxy.trans_le (catKappaDiameter_anti h12)),
    fun p x y γ σ hx hy hγ hσ hperim s hs t ht ↦ ?_⟩
  have hstep1 := isCATKappaSpace_one_sided_mono h₁ h12 hx hy hγ hperim hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hγs : γ s ≠ p := fun h ↦ (mul_pos hs.1 (dist_pos.2 hx.symm)).ne'
    (by simpa [h] using (hγ.dist_source_apply hsI).symm)
  have hperim2 : edist p y + edist p (γ s) + edist y (γ s) < 2 * catKappaDiameter κ₂ :=
    (edist_sum3_le (by
      have htri := dist_triangle y x (γ s)
      rw [dist_comm y x, dist_comm x (γ s)] at htri
      linarith [hγ.dist_source_apply hsI, hγ.dist_apply_target hsI])).trans_lt hperim
  have hstep2 := isCATKappaSpace_one_sided_mono h₁ h12 hy hγs hσ hperim2 ht
  rw [comparisonAngleK_comm κ₂ p (γ s) (σ t)]
  rw [comparisonAngleK_comm κ₂ p y (γ s)] at hstep2
  exact hstep2.trans hstep1

/-- Every $\mathrm{CAT}(\kappa)$ space with $\kappa \le 0$ is a $\mathrm{CAT}(0)$ space. -/
theorem IsCATKappaSpace.isCATZeroSpace_of_nonpos {X : Type*} [MetricSpace X] {κ : ℝ}
    (hκ : κ ≤ 0) (h : IsCATKappaSpace κ X) : TauCeti.IsCATZeroSpace X :=
  (isCATKappaSpace_zero_iff.1 (h.mono_of_le hκ)).2

private lemma isCATNegOneSpace_of_isCATKappaSpace {Y : Type*} [MetricSpace Y]
    (h : IsCATKappaSpace (-1) Y) : IsCATNegOneSpace Y where
  exists_isGeodesicSegment x y :=
    h.2.1 x y (by rw [catKappaDiameter_of_nonpos (by norm_num)]; exact edist_lt_top x y)
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self, zero_div, dist_eq_zero] at hx
      subst hx
      rw [dist_self, zero_div, Real.cosh_zero]
      linarith [Real.cosh_pos (dist z x)]
    by_cases hzm : z = m
    · subst hzm
      rw [dist_self, Real.cosh_zero, dist_comm z x, hx, hy]
      linarith
    have hmx : x ≠ m := fun heq ↦ by
      rw [heq, dist_self] at hx
      exact hxy (dist_eq_zero.1 (by linarith))
    have hmy : y ≠ m := fun heq ↦ by
      rw [← heq, dist_self] at hy
      exact hxy (dist_eq_zero.1 (by linarith))
    have hper : ∀ a b : Y, edist m a + edist m b + edist a b < 2 * catKappaDiameter (-1) :=
      fun a b ↦ by
        rw [catKappaDiameter_of_nonpos (by norm_num), ENNReal.mul_top two_ne_zero]
        exact ENNReal.add_lt_top.2
          ⟨ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, edist_lt_top _ _⟩, edist_lt_top _ _⟩
    obtain ⟨γ₁, hγ₁⟩ :=
      h.2.1 m x (by rw [catKappaDiameter_of_nonpos (by norm_num)]; exact edist_lt_top _ _)
    obtain ⟨γ₂, hγ₂⟩ :=
      h.2.1 m y (by rw [catKappaDiameter_of_nonpos (by norm_num)]; exact edist_lt_top _ _)
    obtain ⟨τ, hτ⟩ :=
      h.2.1 m z (by rw [catKappaDiameter_of_nonpos (by norm_num)]; exact edist_lt_top _ _)
    obtain ⟨hHas1, hle1⟩ :=
      h.hasAlexandrovAngle_and_le_of_perim_lt hmx hzm hγ₁ hτ (hper x z)
    obtain ⟨hHas2, hle2⟩ :=
      h.hasAlexandrovAngle_and_le_of_perim_lt hzm hmy hτ hγ₂ (hper z y)
    have hHas12 : HasAlexandrovAngle γ₁ γ₂ :=
      hasAlexandrovAngle_of_dist_eq_add hmx hmy hγ₁ hγ₂
        (by linarith [dist_comm m x, dist_comm m y, hx, hy])
    have h12_eq : alexandrovAngle γ₁ γ₂ = Real.pi :=
      alexandrovAngle_eq_pi_of_dist_eq_add hmx hmy hγ₁ hγ₂
        (by linarith [dist_comm m x, dist_comm m y, hx, hy])
    have htri := alexandrovAngle_triangle hmx hzm hmy hγ₁ hτ hγ₂ hHas1 hHas2 hHas12
    rw [h12_eq] at htri
    have hpi_le : Real.pi ≤ comparisonAngleK (-1) m x z + comparisonAngleK (-1) m z y :=
      htri.trans (add_le_add hle1 hle2)
    have hcos_le : Real.cos (comparisonAngleK (-1) m x z) ≤
        Real.cos (Real.pi - comparisonAngleK (-1) m z y) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨sub_nonneg.2 (comparisonAngleK_le_pi _ _ _ _),
          sub_le_self _ (comparisonAngleK_nonneg _ _ _ _)⟩
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
        (by linarith)
    rw [Real.cos_pi_sub, cos_comparisonAngleK_of_nonpos (by norm_num),
      cos_comparisonAngleK_of_nonpos (by norm_num)] at hcos_le
    rw [comparisonCosK_neg_one, comparisonCosK_neg_one, hypComparisonCos_def, hypComparisonCos_def,
      dist_comm m x, hx, hy] at hcos_le
    have hℓ : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
    have hmz : 0 < dist m z := dist_pos.2 (Ne.symm hzm)
    have hden : 0 < Real.sinh (dist x y / 2) * Real.sinh (dist m z) :=
      mul_pos (Real.sinh_pos_iff.2 hℓ) (Real.sinh_pos_iff.2 hmz)
    have hsum_le : (Real.cosh (dist x y / 2) * Real.cosh (dist m z) - Real.cosh (dist x z)) /
        (Real.sinh (dist x y / 2) * Real.sinh (dist m z)) +
        (Real.cosh (dist m z) * Real.cosh (dist x y / 2) - Real.cosh (dist z y)) /
        (Real.sinh (dist m z) * Real.sinh (dist x y / 2)) ≤ 0 := by linarith
    rw [mul_comm (Real.sinh (dist m z)), ← add_div, div_nonpos_iff] at hsum_le
    have hnum : (Real.cosh (dist x y / 2) * Real.cosh (dist m z) - Real.cosh (dist x z)) +
        (Real.cosh (dist m z) * Real.cosh (dist x y / 2) - Real.cosh (dist z y)) ≤ 0 := by
      rcases hsum_le with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 hden.not_ge
      · exact h1
    rw [dist_comm z m, dist_comm z x]
    linarith

/-- Every $\mathrm{CAT}(\kappa)$ space with $\kappa \le 0$ satisfies `Metric.IsCATSpace κ X`. -/
theorem IsCATKappaSpace.isCATSpace_of_nonpos {X : Type*} [MetricSpace X] {κ : ℝ}
    (hκ : κ ≤ 0) (h : IsCATKappaSpace κ X) : IsCATSpace κ X := by
  have hzero : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
  rcases hκ.eq_or_lt with rfl | hneg
  · exact isCATSpace_zero_iff_isCATZeroSpace.2 hzero
  · set c := Real.sqrt (-κ)
    have hc : 0 < c := Real.sqrt_pos.2 (neg_pos.2 hneg)
    have hneg1 : IsCATKappaSpace (-1) (Rescaled c hc X) := by
      have heq : κ / c ^ 2 = -1 := by
        dsimp only [c]; rw [Real.sq_sqrt (neg_pos.2 hneg).le]; field_simp [hneg.ne]
      exact heq ▸ h.rescaled (hc := hc)
    exact (isCATSpace_neg_iff_isCATNegOneSpace_rescaled hneg).2
      (isCATNegOneSpace_of_isCATKappaSpace hneg1)

end Monotonicity

/-! ### 5. Local Geodesic Uniqueness and Canonical Geodesic Bicombing -/

section GeodesicUniqueness

/-- For $x \ne p$ with $d(p, x) < \pi / \sqrt{\kappa}$ when $\kappa > 0$, the self-comparison
cosine equals $1$. -/
theorem comparisonCosK_self_eq_one {X : Type*} [MetricSpace X] {κ : ℝ} {p x : X} (hx : x ≠ p)
    (hdom : 0 < κ → dist p x < Real.pi / Real.sqrt κ) :
    comparisonCosK κ p x x = 1 := by
  rw [comparisonCosK_def]
  rcases lt_trichotomy κ 0 with hk | rfl | hk
  · simp only [hk, ↓reduceIte, dist_self, mul_zero, Real.cosh_zero]
    have hsh : Real.sinh (Real.sqrt (-κ) * dist p x) ≠ 0 :=
      (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk))
        (dist_pos.2 hx.symm))).ne'
    field_simp [hsh]
    linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ) * dist p x)]
  · simp [comparisonCos_self hx]
  · simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte, dist_self, mul_zero, Real.cos_zero]
    have hsn : Real.sin (Real.sqrt κ * dist p x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.2 hk) (dist_pos.2 hx.symm))
        (by rw [mul_comm]; exact (lt_div_iff₀ (Real.sqrt_pos.2 hk)).1 (hdom hk))).ne'
    field_simp [hsn]
    linarith [Real.sin_sq_add_cos_sq (Real.sqrt κ * dist p x)]

/-- For $x \ne p$ with $d(p, x) < \pi / \sqrt{\kappa}$ when $\kappa > 0$, the self-comparison
angle equals $0$. -/
theorem comparisonAngleK_self_eq_zero {X : Type*} [MetricSpace X] {κ : ℝ} {p x : X} (hx : x ≠ p)
    (hdom : 0 < κ → dist p x < Real.pi / Real.sqrt κ) :
    comparisonAngleK κ p x x = 0 := by
  rw [comparisonAngleK_def, comparisonCosK_self_eq_one hx hdom, Real.arccos_one]

/-- Uniqueness of geodesic segments in a $\mathrm{CAT}(\kappa)$ space for pairs at extended
distance strictly less than $D_\kappa$. -/
theorem IsCATKappaSpace.existsUnique_isGeodesicSegment_of_edist_lt {X : Type*} [MetricSpace X]
    {κ : ℝ} (h : IsCATKappaSpace κ X) {x y : X} (hxy : edist x y < catKappaDiameter κ) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧
      ∀ γ' : ℝ → X, TauCeti.IsGeodesicSegment γ' x y → Set.EqOn γ γ' (Icc 0 1) := by
  obtain ⟨γ, hγ⟩ := h.2.1 x y hxy
  refine ⟨γ, hγ, fun γ' hγ' t ht ↦ ?_⟩
  by_cases hxeq : x = y
  · subst hxeq
    have h1 : dist x (γ t) = 0 := by simpa using hγ.dist_source_apply ht
    have h2 : dist x (γ' t) = 0 := by simpa using hγ'.dist_source_apply ht
    exact (dist_eq_zero.1 h1).symm.trans (dist_eq_zero.1 h2)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hγ.source.trans hγ'.source.symm
  have hperim : edist x y + edist x y + edist y y < 2 * catKappaDiameter κ := by
    rw [edist_self, add_zero, ← two_mul, mul_comm (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hxy
  have hang := h.2.2 x y y γ γ' (Ne.symm hxeq) (Ne.symm hxeq) hγ hγ' hperim
    t ⟨ht0, ht.2⟩ t ⟨ht0, ht.2⟩
  have hdom : 0 < κ → dist x y < Real.pi / Real.sqrt κ := fun hκ ↦
    edist_lt_catKappaDiameter_iff.1 hxy hκ
  rw [comparisonAngleK_self_eq_zero (Ne.symm hxeq) hdom] at hang
  have hang0 : comparisonAngleK κ x (γ t) (γ' t) = 0 :=
    le_antisymm hang (comparisonAngleK_nonneg _ _ _ _)
  have hcos1 : comparisonCosK κ x (γ t) (γ' t) = 1 := by
    have h := congrArg Real.cos hang0
    rw [Real.cos_zero] at h
    have hperim_t :
        edist x (γ t) + edist x (γ' t) + edist (γ t) (γ' t) < 2 * catKappaDiameter κ := by
      refine lt_of_le_of_lt ?_ hperim
      rw [edist_self, add_zero]
      simp_rw [edist_dist]
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri := dist_triangle (γ t) y (γ' t)
      rw [dist_comm y (γ' t)] at htri
      have h1 := hγ.dist_source_apply ht
      have h2 := hγ.dist_apply_target ht
      have h3 := hγ'.dist_source_apply ht
      have h4 := hγ'.dist_apply_target ht
      linarith
    rcases le_or_gt κ 0 with hκ | hκ
    · rwa [cos_comparisonAngleK_of_nonpos hκ] at h
    · obtain ⟨h1', h2', _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim_t
      rwa [cos_comparisonAngleK_of_pos (edist_lt_catKappaDiameter_iff.1 h1' hκ)
        (edist_lt_catKappaDiameter_iff.1 h2' hκ)
        (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_t hκ).le] at h
  have hd1 : dist x (γ t) = t * dist x y := hγ.dist_source_apply ht
  have hd2 : dist x (γ' t) = t * dist x y := hγ'.dist_source_apply ht
  have hL : 0 < t * dist x y := mul_pos ht0 (dist_pos.2 hxeq)
  have hd_zero : dist (γ t) (γ' t) = 0 := by
    rw [comparisonCosK_def] at hcos1
    rcases lt_trichotomy κ 0 with hκ | rfl | hκ
    · simp only [hκ, ↓reduceIte, hd1, hd2] at hcos1
      set r := Real.sqrt (-κ)
      have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
      have hsh : 0 < Real.sinh (r * (t * dist x y)) := Real.sinh_pos_iff.2 (mul_pos hr hL)
      rw [div_eq_one_iff_eq (mul_pos hsh hsh).ne'] at hcos1
      have hch1 : Real.cosh (r * dist (γ t) (γ' t)) = 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (r * (t * dist x y))]
      have h0 : r * dist (γ t) (γ' t) = 0 := by
        have hle := Real.cosh_strictMonoOn (a := 0) (b := r * dist (γ t) (γ' t))
          le_rfl (mul_nonneg hr.le dist_nonneg)
        by_contra hne
        have hpos : 0 < r * dist (γ t) (γ' t) :=
          lt_of_le_of_ne (mul_nonneg hr.le dist_nonneg) (Ne.symm hne)
        linarith [hle hpos, Real.cosh_zero]
      exact (mul_eq_zero.1 h0).resolve_left hr.ne'
    · simp only [lt_self_iff_false, ↓reduceIte, comparisonCos_def, hd1, hd2] at hcos1
      rw [div_eq_one_iff_eq (by positivity)] at hcos1
      have hsq : dist (γ t) (γ' t) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 hsq
    · simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte, hd1, hd2] at hcos1
      set r := Real.sqrt κ
      have hr : 0 < r := Real.sqrt_pos.2 hκ
      have hlt_pi : r * (t * dist x y) < Real.pi := by
        have hxy_lt := hdom hκ
        rw [lt_div_iff₀ hr, mul_comm] at hxy_lt
        calc
          r * (t * dist x y) = t * (r * dist x y) := by ring
          _ ≤ 1 * (r * dist x y) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ < Real.pi := by linarith
      have hsn : 0 < Real.sin (r * (t * dist x y)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hL) hlt_pi
      rw [div_eq_one_iff_eq (mul_pos hsn hsn).ne'] at hcos1
      have hcos_eq : Real.cos (r * dist (γ t) (γ' t)) = 1 := by
        linarith [Real.sin_sq_add_cos_sq (r * (t * dist x y))]
      obtain ⟨k', hk'⟩ := (Real.cos_eq_one_iff _).1 hcos_eq
      have htri := dist_triangle (γ t) x (γ' t)
      rw [dist_comm (γ t) x, hd1, hd2] at htri
      have hbd : r * dist (γ t) (γ' t) < 2 * Real.pi := by nlinarith [hlt_pi, hr]
      have hnn : 0 ≤ r * dist (γ t) (γ' t) := mul_nonneg hr.le dist_nonneg
      rw [← hk'] at hbd hnn
      have hk0 : k' = 0 := by
        have hk_ge : (0 : ℝ) ≤ k' := by nlinarith [Real.pi_pos]
        have hk_lt : (k' : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have hk_ge_int : (0 : ℤ) ≤ k' := by exact_mod_cast hk_ge
        have hk_lt_int : k' < 1 := by exact_mod_cast hk_lt
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk'
      exact (mul_eq_zero.1 hk'.symm).resolve_left hr.ne'
  exact dist_eq_zero.1 hd_zero

/-- The canonical constant-speed minimizing geodesic segment `Metric.catKappaGeodesic κ h x y`
between $x$ and $y$ when `edist x y < catKappaDiameter κ`, extended outside `[0, 1]` via
`projIcc 0 1` and defaulting to `x` when `catKappaDiameter κ ≤ edist x y`. -/
noncomputable def catKappaGeodesic (κ : ℝ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (x y : X) (t : ℝ) : X :=
  @dite _ (edist x y < catKappaDiameter κ) (Classical.propDecidable _)
    (fun hed ↦ (h.2.1 x y hed).choose (projIcc (0 : ℝ) 1 zero_le_one t))
    (fun _ ↦ x)

lemma catKappaGeodesic_def (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (x y : X) (t : ℝ) :
    catKappaGeodesic κ h x y t =
      @dite _ (edist x y < catKappaDiameter κ) (Classical.propDecidable _)
        (fun hed ↦ (h.2.1 x y hed).choose (projIcc (0 : ℝ) 1 zero_le_one t))
        (fun _ ↦ x) := rfl

theorem catKappaGeodesic_of_edist_lt {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hed : edist x y < catKappaDiameter κ) (t : ℝ) :
    catKappaGeodesic κ h x y t = (h.2.1 x y hed).choose (projIcc (0 : ℝ) 1 zero_le_one t) :=
  dite_eq_left hed

theorem catKappaGeodesic_of_not_edist_lt {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {x y : X} (hed : ¬ edist x y < catKappaDiameter κ) (t : ℝ) :
    catKappaGeodesic κ h x y t = x :=
  dite_eq_right hed

/-- When `edist x y < catKappaDiameter κ`, `Metric.catKappaGeodesic κ h x y` is a constant-speed
minimizing geodesic segment from `x` to `y`. -/
theorem isGeodesicSegment_catKappaGeodesic {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {x y : X} (hed : edist x y < catKappaDiameter κ) :
    TauCeti.IsGeodesicSegment (catKappaGeodesic κ h x y) x y := by
  have hch := (h.2.1 x y hed).choose_spec
  refine hch.congr fun t ht ↦ ?_
  rw [catKappaGeodesic_of_edist_lt h hed t, projIcc_of_mem zero_le_one ht]

/-- Every geodesic segment from `x` to `y` with `edist x y < catKappaDiameter κ` agrees with
`Metric.catKappaGeodesic κ h x y` on `[0, 1]`. -/
theorem eqOn_catKappaGeodesic {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {γ : ℝ → X} {x y : X} (hed : edist x y < catKappaDiameter κ)
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    Set.EqOn γ (catKappaGeodesic κ h x y) (Icc 0 1) :=
  ((h.existsUnique_isGeodesicSegment_of_edist_lt hed).choose_spec.2 γ hγ).symm.trans
    ((h.existsUnique_isGeodesicSegment_of_edist_lt hed).choose_spec.2
      (catKappaGeodesic κ h x y) (isGeodesicSegment_catKappaGeodesic h hed))

/-- Pointwise coincidence of any geodesic segment from `x` to `y` with `catKappaGeodesic` at
$t \in [0, 1]$. -/
theorem eq_catKappaGeodesic {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {γ : ℝ → X} {x y : X} (hed : edist x y < catKappaDiameter κ)
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = catKappaGeodesic κ h x y t :=
  eqOn_catKappaGeodesic h hed hγ ht

@[simp, grind =]
theorem catKappaGeodesic_zero {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (x y : X) : catKappaGeodesic κ h x y 0 = x := by
  by_cases hed : edist x y < catKappaDiameter κ
  · exact (isGeodesicSegment_catKappaGeodesic h hed).source
  · exact catKappaGeodesic_of_not_edist_lt h hed 0

@[simp, grind =]
theorem catKappaGeodesic_one {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hed : edist x y < catKappaDiameter κ) :
    catKappaGeodesic κ h x y 1 = y :=
  (isGeodesicSegment_catKappaGeodesic h hed).target

@[simp, grind =]
theorem catKappaGeodesic_self {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (x : X) (t : ℝ) : catKappaGeodesic κ h x x t = x := by
  have hed : edist x x < catKappaDiameter κ := by rw [edist_self]; exact catKappaDiameter_pos κ
  rw [catKappaGeodesic_of_edist_lt h hed]
  exact (dist_eq_zero.1 (by
    simpa using (h.2.1 x x hed).choose_spec.dist_source_apply (Subtype.coe_prop _))).symm

/-- Reversing time $t \mapsto 1 - t$ on $[0, 1]$ reverses `Metric.catKappaGeodesic`. -/
theorem catKappaGeodesic_reverse {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {x y : X} (hed : edist x y < catKappaDiameter κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    catKappaGeodesic κ h x y (1 - t) = catKappaGeodesic κ h y x t :=
  eq_catKappaGeodesic h (by rwa [edist_comm]) (isGeodesicSegment_catKappaGeodesic h hed).reverse ht

/-- Canonical geodesics commute with positive metric rescaling when $t \in [0, 1]$. -/
theorem catKappaGeodesic_rescaled {κ c : ℝ} {hc : 0 < c} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {x y : X} (hed : edist x y < catKappaDiameter κ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    catKappaGeodesic (κ / c ^ 2) h.rescaled (Rescaled.toRescaled c hc x)
      (Rescaled.toRescaled c hc y) t =
      Rescaled.toRescaled c hc (catKappaGeodesic κ h x y t) := by
  have hed' : edist (Rescaled.toRescaled c hc x) (Rescaled.toRescaled c hc y) <
      catKappaDiameter (κ / c ^ 2) := by
    rw [catKappaDiameter_rescaled κ hc, edist_dist, Rescaled.dist_toRescaled,
      ENNReal.ofReal_mul hc.le, ← edist_dist, mul_comm (ENNReal.ofReal c),
      mul_comm (ENNReal.ofReal c)]
    exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hed
  have hseg : TauCeti.IsGeodesicSegment
      (Rescaled.toRescaled c hc ∘ catKappaGeodesic κ h x y)
      (Rescaled.toRescaled c hc x) (Rescaled.toRescaled c hc y) :=
    isGeodesicSegment_comp_of_dist_eq_mul hc (Rescaled.uniformEquiv c hc X).symm.toEquiv
      (fun _ _ ↦ rfl) (isGeodesicSegment_catKappaGeodesic h hed)
  exact (eq_catKappaGeodesic h.rescaled hed' hseg ht).symm

end GeodesicUniqueness

end Metric

end
