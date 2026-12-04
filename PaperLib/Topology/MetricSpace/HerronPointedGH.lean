module

public import PaperLib.Topology.MetricSpace.PointedGHSpace

/-!
# Herron's Pointed Gromov–Hausdorff Distance and Rough Isometries

This module formalizes Herron's formulation of the pointed Gromov–Hausdorff distance
`Metric.herronDist` ($\mathcal{GH}_*$) in terms of genuine metrics on the disjoint union
$X \sqcup Y$ and open neighborhoods of the two factors inside extended closed balls, proves its
$4$-bi-Lipschitz equivalence with Gromov's pointed Gromov–Hausdorff distance `Metric.pointedGHDist`
and the triangle inequality via metric gluing, descends it to a metric on
`GromovHausdorff.PointedGHSpace` inducing the same uniformity and topology via
`GromovHausdorff.HerronPointedGHSpace` and `GromovHausdorff.herronPointedGHSpaceEquiv`, and proves
Herron's quantitative rough-isometry upper bounds together with the strictness dichotomy and a
non-proper sharpness counterexample.

## Main declarations

- `Metric.extendedClosedBall`, `Metric.extendedClosedBall_def`, `Metric.mem_extendedClosedBall`,
  `Metric.extendedClosedBall_zero`, `Metric.extendedClosedBall_top`,
  `Metric.extendedClosedBall_ofReal`, `Metric.self_mem_extendedClosedBall`,
  `Metric.isClosed_extendedClosedBall`, `Metric.isCompact_extendedClosedBall`,
  `Metric.isCompact_extendedClosedBall_top`: extended closed balls $B_d(x, R)$ for
  $R \in [0, \infty]$ and their compactness in proper and compact spaces.
- `Metric.openNeighborhood`, `Metric.openNeighborhood_def`, `Metric.mem_openNeighborhood_iff`,
  `Metric.isOpen_openNeighborhood`: open $r$-neighborhoods $N_d(A, r)$ avoiding infimal-distance
  degeneracy on empty sets.
- `Metric.IsHerronAdmissible`, `Metric.isHerronAdmissible_iff`, `Metric.IsHerronAdmissible.mono`,
  `Metric.exists_isHerronAdmissible`, `Metric.herronRawDist`, `Metric.herronDist`: $(t; a, b)$-
  admissible metrics on $X \sqcup Y$, Herron's raw quantity $\widetilde{\mathcal{GH}_*}$, and
  Herron's capped distance $\mathcal{GH}_* := \min\{\widetilde{\mathcal{GH}_*}, 1/2\}$.
- `Metric.herronDist_le_pointedGHDist`, `Metric.pointedGHDist_le_four_mul_herronDist`,
  `Metric.herronDist_triangle`, `Metric.herronDist_comm`, `Metric.herronDist_congr`,
  `Metric.herronDist_eq_zero_iff_nonempty_pointed_isometryEquiv`: two-sided bi-Lipschitz comparison
  $\mathcal{GH}_* \le d_{\mathrm{pGH}} \le 4\,\mathcal{GH}_*$, the triangle inequality, and proper
  isometric rigidity.
- `GromovHausdorff.PointedGHSpace.herronDist`, `GromovHausdorff.PointedGHSpace.herronDist_mk`,
  `GromovHausdorff.HerronPointedGHSpace`, `GromovHausdorff.herronPointedGHSpaceUniformEquiv`,
  `GromovHausdorff.herronPointedGHSpaceEquiv`: metric descent to $\mathbb{M}_{\mathrm{p}}$ and
  uniform/topological equivalence with $(\mathbb{M}_{\mathrm{p}}, d_{\mathrm{pGH}})$.
- `Metric.IsPointedRoughIsometry`, `Metric.isPointedRoughIsometry_iff`,
  `Metric.IsPointedRoughIsometry.herronDist_le`,
  `Metric.IsPointedRoughIsometry.herronDist_lt_of_top`,
  `Metric.IsPointedRoughIsometry.herronDist_lt_of_properSpace`,
  `Metric.exists_isRoughIsometry_not_herronDist_lt`, `Metric.isRoughIsometry_real_zero_one_twenty`:
  pointed $(R, \varepsilon)$-rough isometries, quantitative upper bounds, strictness when
  $R = \infty$ or the target is proper, and sharpness counterexample on `Option ℕ`.
-/

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace Function
open scoped Topology ENNReal Uniformity

universe u v w

namespace Metric

/-! ### Subsection 1: Extended closed balls and open neighborhoods -/

section ExtendedBallsAndNeighborhoods

/-- Extended closed ball `B_d(x, R) = {y | edist x y ≤ R}` for `R ∈ [0, ∞]`. -/
def extendedClosedBall {X : Type*} [PseudoEMetricSpace X] (x : X) (R : ℝ≥0∞) : Set X :=
  {y | edist x y ≤ R}

/-- Unfolding lemma for `Metric.extendedClosedBall`. -/
theorem extendedClosedBall_def {X : Type*} [PseudoEMetricSpace X] (x : X) (R : ℝ≥0∞) :
    extendedClosedBall x R = {y | edist x y ≤ R} := rfl

@[simp, grind =]
theorem mem_extendedClosedBall {X : Type*} [PseudoEMetricSpace X] {x y : X} {R : ℝ≥0∞} :
    y ∈ extendedClosedBall x R ↔ edist x y ≤ R := Iff.rfl

@[simp]
theorem extendedClosedBall_zero {X : Type*} [EMetricSpace X] (x : X) :
    extendedClosedBall x 0 = {x} := by
  ext y; simp [eq_comm]

@[simp]
theorem extendedClosedBall_top {X : Type*} [PseudoEMetricSpace X] (x : X) :
    extendedClosedBall x ⊤ = univ := by
  ext y; simp

/-- When `0 ≤ r`, `Metric.extendedClosedBall x (ENNReal.ofReal r)` coincides with
`Metric.closedBall x r`. -/
theorem extendedClosedBall_ofReal {X : Type*} [PseudoMetricSpace X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    extendedClosedBall x (ENNReal.ofReal r) = closedBall x r := by
  ext y
  rw [mem_extendedClosedBall, mem_closedBall, edist_dist, dist_comm y x]
  exact ENNReal.ofReal_le_ofReal_iff hr

/-- Every point belongs to every extended closed ball centered at it. -/
theorem self_mem_extendedClosedBall {X : Type*} [PseudoEMetricSpace X] (x : X) (R : ℝ≥0∞) :
    x ∈ extendedClosedBall x R := by
  simp

/-- Monotonicity of `Metric.extendedClosedBall` in the radius `R : ℝ≥0∞`. -/
theorem extendedClosedBall_mono {X : Type*} [PseudoEMetricSpace X] (x : X) {R₁ R₂ : ℝ≥0∞}
    (hR : R₁ ≤ R₂) : extendedClosedBall x R₁ ⊆ extendedClosedBall x R₂ := fun _ hy ↦
  le_trans hy hR

/-- Every `Metric.extendedClosedBall` in a pseudo-emetric space is closed. -/
theorem isClosed_extendedClosedBall {X : Type*} [PseudoEMetricSpace X] (x : X) (R : ℝ≥0∞) :
    IsClosed (extendedClosedBall x R) :=
  isClosed_Iic.preimage (continuous_const.edist continuous_id)

/-- Every finite-radius `Metric.extendedClosedBall` in a proper space is compact. -/
theorem isCompact_extendedClosedBall {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x : X) {R : ℝ≥0∞} (hR : R ≠ ⊤) : IsCompact (extendedClosedBall x R) := by
  rw [← ENNReal.ofReal_toReal hR, extendedClosedBall_ofReal x ENNReal.toReal_nonneg]
  exact isCompact_closedBall x R.toReal

/-- Every `Metric.extendedClosedBall` in a compact space is compact. -/
theorem isCompact_extendedClosedBall_of_compactSpace {X : Type*} [PseudoEMetricSpace X]
    [CompactSpace X] (x : X) (R : ℝ≥0∞) : IsCompact (extendedClosedBall x R) :=
  (isClosed_extendedClosedBall x R).isCompact

/-- In a compact space, `Metric.extendedClosedBall x ⊤` is compact. -/
theorem isCompact_extendedClosedBall_top {X : Type*} [PseudoEMetricSpace X] [CompactSpace X]
    (x : X) : IsCompact (extendedClosedBall x ⊤) := by
  rw [extendedClosedBall_top]; exact isCompact_univ

/-- Open `r`-neighborhood `N_d(A, r) = {x | ∃ a ∈ A, dist x a < r}` in a pseudometric space. -/
def openNeighborhood {X : Type*} [PseudoMetricSpace X] (A : Set X) (r : ℝ) : Set X :=
  {x | ∃ a ∈ A, dist x a < r}

/-- Unfolding lemma for `Metric.openNeighborhood`. -/
theorem openNeighborhood_def {X : Type*} [PseudoMetricSpace X] (A : Set X) (r : ℝ) :
    openNeighborhood A r = {x | ∃ a ∈ A, dist x a < r} := rfl

/-- Membership characterization for `Metric.openNeighborhood`. -/
theorem mem_openNeighborhood_iff {X : Type*} [PseudoMetricSpace X] {A : Set X} {r : ℝ} {x : X} :
    x ∈ openNeighborhood A r ↔ ∃ a ∈ A, dist x a < r := Iff.rfl

@[simp]
theorem openNeighborhood_empty {X : Type*} [PseudoMetricSpace X] (r : ℝ) :
    openNeighborhood (∅ : Set X) r = ∅ := by
  ext x; simp [mem_openNeighborhood_iff]

/-- Open neighborhoods of nonpositive radius are empty. -/
theorem openNeighborhood_nonpos {X : Type*} [PseudoMetricSpace X] (A : Set X) {r : ℝ}
    (hr : r ≤ 0) : openNeighborhood A r = ∅ := by
  ext x; simp only [mem_openNeighborhood_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro a _; exact not_lt.2 (hr.trans dist_nonneg)

/-- Every set is contained in its open `r`-neighborhood when `r > 0`. -/
theorem subset_openNeighborhood {X : Type*} [PseudoMetricSpace X] (A : Set X) {r : ℝ}
    (hr : 0 < r) : A ⊆ openNeighborhood A r := fun a ha ↦ ⟨a, ha, by simpa using hr⟩

/-- Monotonicity of `Metric.openNeighborhood` in the subset argument. -/
theorem openNeighborhood_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hAB : A ⊆ B)
    (r : ℝ) : openNeighborhood A r ⊆ openNeighborhood B r := fun _ ⟨a, ha, hxa⟩ ↦
  ⟨a, hAB ha, hxa⟩

/-- Monotonicity of `Metric.openNeighborhood` in the radius argument. -/
theorem openNeighborhood_mono_radius {X : Type*} [PseudoMetricSpace X] (A : Set X) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : openNeighborhood A r₁ ⊆ openNeighborhood A r₂ := fun _ ⟨a, ha, hxa⟩ ↦
  ⟨a, ha, hxa.trans_le hr⟩

/-- Every `Metric.openNeighborhood` is open. -/
theorem isOpen_openNeighborhood {X : Type*} [PseudoMetricSpace X] (A : Set X) (r : ℝ) :
    IsOpen (openNeighborhood A r) := by
  have heq : openNeighborhood A r = ⋃ a ∈ A, ball a r := by
    ext x; simp [mem_openNeighborhood_iff, mem_ball]
  rw [heq]; exact isOpen_biUnion fun _ _ ↦ isOpen_ball

end ExtendedBallsAndNeighborhoods

/-! ### Subsection 2: Herron admissibility, distance, and bi-Lipschitz equivalence -/

section HerronDistance

private def shiftCrossDist {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y]
    (m : PseudoMetricSpace (X ⊕ Y)) (δ : ℝ) : X ⊕ Y → X ⊕ Y → ℝ
  | .inl u, .inl u' => dist u u'
  | .inr v, .inr v' => dist v v'
  | .inl u, .inr v => @dist (X ⊕ Y) m.toDist (.inl u) (.inr v) + δ
  | .inr v, .inl u => @dist (X ⊕ Y) m.toDist (.inr v) (.inl u) + δ

@[instance_reducible]
private def shiftCrossMetric {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (m : PseudoMetricSpace (X ⊕ Y))
    (hinl : @Isometry X (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inl)
    (hinr : @Isometry Y (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inr)
    {δ : ℝ} (hδ : 0 < δ) : MetricSpace (X ⊕ Y) where
  dist := shiftCrossDist m δ
  dist_self
    | .inl u => dist_self u
    | .inr v => dist_self v
  dist_comm
    | .inl u, .inl u' => dist_comm u u'
    | .inr v, .inr v' => dist_comm v v'
    | .inl u, .inr v => by simp [shiftCrossDist, @dist_comm (X ⊕ Y) m]
    | .inr v, .inl u => by simp [shiftCrossDist, @dist_comm (X ⊕ Y) m]
  dist_triangle
    | .inl u₁, .inl u₂, .inl u₃ => dist_triangle u₁ u₂ u₃
    | .inr v₁, .inr v₂, .inr v₃ => dist_triangle v₁ v₂ v₃
    | .inl u₁, .inl u₂, .inr v => by
        simp only [shiftCrossDist]
        have h12 := hinl.dist_eq u₁ u₂
        have htri := @dist_triangle (X ⊕ Y) m (.inl u₁) (.inl u₂) (.inr v)
        linarith
    | .inl u₁, .inr v, .inl u₂ => by
        simp only [shiftCrossDist]
        have h12 := hinl.dist_eq u₁ u₂
        have htri := @dist_triangle (X ⊕ Y) m (.inl u₁) (.inr v) (.inl u₂)
        linarith
    | .inl u, .inr v₁, .inr v₂ => by
        simp only [shiftCrossDist]
        have h12 := hinr.dist_eq v₁ v₂
        have htri := @dist_triangle (X ⊕ Y) m (.inl u) (.inr v₁) (.inr v₂)
        linarith
    | .inr v, .inl u₁, .inl u₂ => by
        simp only [shiftCrossDist]
        have h12 := hinl.dist_eq u₁ u₂
        have htri := @dist_triangle (X ⊕ Y) m (.inr v) (.inl u₁) (.inl u₂)
        linarith
    | .inr v₁, .inl u, .inr v₂ => by
        simp only [shiftCrossDist]
        have h12 := hinr.dist_eq v₁ v₂
        have htri := @dist_triangle (X ⊕ Y) m (.inr v₁) (.inl u) (.inr v₂)
        linarith
    | .inr v₁, .inr v₂, .inl u => by
        simp only [shiftCrossDist]
        have h12 := hinr.dist_eq v₁ v₂
        have htri := @dist_triangle (X ⊕ Y) m (.inr v₁) (.inr v₂) (.inl u)
        linarith
  eq_of_dist_eq_zero := fun {p q} h ↦ match p, q, h with
    | .inl _, .inl _, h => congr_arg Sum.inl (eq_of_dist_eq_zero h)
    | .inr _, .inr _, h => congr_arg Sum.inr (eq_of_dist_eq_zero h)
    | .inl u, .inr v, h => by
        change @dist (X ⊕ Y) m.toDist (.inl u) (.inr v) + δ = 0 at h
        exfalso; linarith [@dist_nonneg (X ⊕ Y) m (.inl u) (.inr v)]
    | .inr v, .inl u, h => by
        change @dist (X ⊕ Y) m.toDist (.inr v) (.inl u) + δ = 0 at h
        exfalso; linarith [@dist_nonneg (X ⊕ Y) m (.inr v) (.inl u)]
  toUniformSpace := Sum.instUniformSpace
  uniformity_dist := uniformity_dist_of_mem_uniformity _ _ fun s ↦ by
    simp only [Sum.uniformity, Filter.mem_sup, Filter.mem_map, mem_uniformity_dist, mem_preimage]
    refine ⟨?_, fun ⟨η, hη0, H⟩ ↦ ⟨⟨η, hη0, fun _ _ h ↦ H h⟩, ⟨η, hη0, fun _ _ h ↦ H h⟩⟩⟩
    rintro ⟨⟨δX, hδX, hX⟩, ⟨δY, hδY, hY⟩⟩
    refine ⟨min (min δX δY) δ, lt_min (lt_min hδX hδY) hδ, ?_⟩
    rintro (u₁ | v₁) (u₂ | v₂) h <;> simp only [lt_min_iff, shiftCrossDist] at h
    · exact hX h.1.1
    · exfalso; linarith [@dist_nonneg (X ⊕ Y) m (.inl u₁) (.inr v₂), h.2]
    · exfalso; linarith [@dist_nonneg (X ⊕ Y) m (.inr v₁) (.inl u₂), h.2]
    · exact hY h.1.2

/-- Herron's `(t; a, b)`-admissibility predicate on a metric `h : MetricSpace (X ⊕ Y)`: `t > 0`,
`Sum.inl` and `Sum.inr` are isometric embeddings, `dist (.inl a) (.inr b) < t`,
`closedBall (.inl a) t⁻¹ ⊆ openNeighborhood (range Sum.inr) t`, and
`closedBall (.inr b) t⁻¹ ⊆ openNeighborhood (range Sum.inl) t`. -/
def IsHerronAdmissible {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y)
    (t : ℝ) (h : MetricSpace (X ⊕ Y)) : Prop :=
  0 < t ∧ (@Isometry X (X ⊕ Y) _ h.toPseudoEMetricSpace Sum.inl) ∧
    (@Isometry Y (X ⊕ Y) _ h.toPseudoEMetricSpace Sum.inr) ∧
    @dist (X ⊕ Y) h.toDist (.inl a) (.inr b) < t ∧
    @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) t⁻¹ ⊆
      @openNeighborhood (X ⊕ Y) h.toPseudoMetricSpace (range Sum.inr) t ∧
    @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) t⁻¹ ⊆
      @openNeighborhood (X ⊕ Y) h.toPseudoMetricSpace (range Sum.inl) t

/-- Unfolding characterization of `Metric.IsHerronAdmissible`. -/
theorem isHerronAdmissible_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y)
    (t : ℝ) (h : MetricSpace (X ⊕ Y)) :
    IsHerronAdmissible a b t h ↔
      0 < t ∧ (@Isometry X (X ⊕ Y) _ h.toPseudoEMetricSpace Sum.inl) ∧
        (@Isometry Y (X ⊕ Y) _ h.toPseudoEMetricSpace Sum.inr) ∧
        @dist (X ⊕ Y) h.toDist (.inl a) (.inr b) < t ∧
        @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) t⁻¹ ⊆
          @openNeighborhood (X ⊕ Y) h.toPseudoMetricSpace (range Sum.inr) t ∧
        @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) t⁻¹ ⊆
          @openNeighborhood (X ⊕ Y) h.toPseudoMetricSpace (range Sum.inl) t := Iff.rfl

/-- Upward monotonicity of `Metric.IsHerronAdmissible` in the parameter `t > 0`. -/
theorem IsHerronAdmissible.mono {X Y : Type*} [MetricSpace X] [MetricSpace Y] {a : X} {b : Y}
    {t t' : ℝ} {h : MetricSpace (X ⊕ Y)} (ht : t ≤ t') (hadm : IsHerronAdmissible a b t h) :
    IsHerronAdmissible a b t' h := by
  rcases hadm with ⟨ht0, hinl, hinr, hab, hsubX, hsubY⟩
  have hinv : t'⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht
  refine ⟨ht0.trans_le ht, hinl, hinr, hab.trans_le ht, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' : z ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) t⁻¹ :=
      (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) z t⁻¹).2
        (((@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) z t'⁻¹).1 hz).trans hinv)
    obtain ⟨w, hw, hzw⟩ := hsubX hz'
    exact ⟨w, hw, hzw.trans_le ht⟩
  · have hz' : z ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) t⁻¹ :=
      (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) z t⁻¹).2
        (((@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) z t'⁻¹).1 hz).trans hinv)
    obtain ⟨w, hw, hzw⟩ := hsubY hz'
    exact ⟨w, hw, hzw.trans_le ht⟩

/-- Every pair of pointed metric spaces admits a `(2; a, b)`-admissible metric on `X ⊕ Y`. -/
theorem exists_isHerronAdmissible {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b 2 h := by
  obtain ⟨m, hinl, hinr, hm0⟩ := exists_admissiblePointedPseudometric a b
  let h := shiftCrossMetric m hinl hinr (δ := 1) zero_lt_one
  refine ⟨h, by norm_num, @Isometry.of_dist_eq X (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inl
      fun _ _ ↦ rfl, @Isometry.of_dist_eq Y (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inr
      fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · change @dist (X ⊕ Y) m.toDist (.inl a) (.inr b) + 1 < 2; linarith
  · rintro (u | v) hu
    · refine ⟨.inr b, ⟨b, rfl⟩, ?_⟩
      have hua : dist u a ≤ 2⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hu
      have htri := @dist_triangle (X ⊕ Y) m (.inl u) (.inl a) (.inr b)
      have hmua : @dist (X ⊕ Y) m.toDist (.inl u) (.inl a) = dist u a := hinl.dist_eq u a
      change @dist (X ⊕ Y) m.toDist (.inl u) (.inr b) + 1 < 2
      linarith
    · exact ⟨.inr v, ⟨v, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; norm_num⟩
  · rintro (u | v) hv
    · exact ⟨.inl u, ⟨u, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; norm_num⟩
    · refine ⟨.inl a, ⟨a, rfl⟩, ?_⟩
      have hvb : dist v b ≤ 2⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hv
      have htri := @dist_triangle (X ⊕ Y) m (.inr v) (.inr b) (.inl a)
      have hmvb : @dist (X ⊕ Y) m.toDist (.inr v) (.inr b) = dist v b := hinr.dist_eq v b
      have hmba : @dist (X ⊕ Y) m.toDist (.inr b) (.inl a) = 0 := by
        rw [@dist_comm (X ⊕ Y) m]; exact hm0
      change @dist (X ⊕ Y) m.toDist (.inr v) (.inl a) + 1 < 2
      linarith

/-- Herron's raw pointed Gromov–Hausdorff quantity before capping at `1 / 2`. -/
def herronRawDist {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) : ℝ :=
  sInf {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h}

/-- Unfolding lemma for `Metric.herronRawDist`. -/
theorem herronRawDist_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    herronRawDist a b = sInf {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h} := rfl

private theorem herronSet_bddBelow {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    BddBelow {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h} :=
  ⟨0, fun _ ⟨_, hadm⟩ ↦ hadm.1.le⟩

private theorem herronSet_nonempty {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h}.Nonempty :=
  let ⟨h, hadm⟩ := exists_isHerronAdmissible a b; ⟨2, h, hadm⟩

/-- Herron's raw pointed Gromov–Hausdorff quantity is nonnegative. -/
theorem herronRawDist_nonneg {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    0 ≤ herronRawDist a b :=
  le_csInf (herronSet_nonempty a b) fun _ ⟨_, hadm⟩ ↦ hadm.1.le

/-- Herron's pointed Gromov–Hausdorff distance `min (herronRawDist a b) (1 / 2)`. -/
def herronDist {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) : ℝ :=
  min (herronRawDist a b) (1 / 2)

/-- Unfolding lemma for `Metric.herronDist`. -/
theorem herronDist_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    herronDist a b = min (herronRawDist a b) (1 / 2) := rfl

/-- Herron's pointed Gromov–Hausdorff distance is nonnegative. -/
theorem herronDist_nonneg {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    0 ≤ herronDist a b :=
  le_min (herronRawDist_nonneg a b) (by norm_num)

/-- Herron's pointed Gromov–Hausdorff distance is bounded above by `1 / 2`. -/
theorem herronDist_le_half {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    herronDist a b ≤ 1 / 2 :=
  min_le_right _ _

/-- Upper bound criterion for `Metric.herronDist` from any `(t; a, b)`-admissible metric. -/
theorem herronDist_le_of_isHerronAdmissible {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a : X} {b : Y} {t : ℝ} {h : MetricSpace (X ⊕ Y)} (hadm : IsHerronAdmissible a b t h) :
    herronDist a b ≤ t :=
  (min_le_left _ _).trans (csInf_le (herronSet_bddBelow a b) ⟨h, hadm⟩)

/-- Strict upper bound `herronDist a b < ε` (with `ε ≤ 1 / 2`) yields a parameter `t < ε` and a
`(t; a, b)`-admissible metric on `X ⊕ Y`. -/
theorem exists_isHerronAdmissible_of_herronDist_lt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a : X} {b : Y} {ε : ℝ} (hlt : herronDist a b < ε) (hε : ε ≤ 1 / 2) :
    ∃ t < ε, ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h := by
  have hraw : herronRawDist a b < ε := by
    rcases min_cases (herronRawDist a b) (1 / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rwa [herronDist_def, heq] at hlt
    · exfalso; rw [herronDist_def, heq] at hlt; linarith
  obtain ⟨t, ⟨h, hadm⟩, ht⟩ :=
    (csInf_lt_iff (herronSet_bddBelow a b) (herronSet_nonempty a b)).1 hraw
  exact ⟨t, ht, h, hadm⟩

/-- First half of Herron's bi-Lipschitz equivalence: `herronDist a b ≤ pointedGHDist a b`. -/
theorem herronDist_le_pointedGHDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (a : X) (b : Y) : herronDist a b ≤ pointedGHDist a b := by
  by_cases hhalf : 1 / 2 ≤ pointedGHDist a b
  · exact (herronDist_le_half a b).trans hhalf
  have hlt_half : pointedGHDist a b < 1 / 2 := not_le.1 hhalf
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (pointedGHDist a b + δ) ((pointedGHDist a b + 1 / 2) / 2)
  have hε_gt : pointedGHDist a b < ε := lt_min (by linarith) (by linarith)
  have hε_half : ε < 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
  rw [pointedGHDist_def] at hε_gt
  have hbdd : BddBelow ((fun m : PseudoMetricSpace (X ⊕ Y) ↦
      @pointedHausdorffDist (X ⊕ Y) m (.inl a) (range Sum.inl) (range Sum.inr)) ''
      {m | IsAdmissiblePointedPseudometric a b m}) :=
    ⟨0, by rintro _ ⟨m, -, rfl⟩; exact @pointedHausdorffDist_nonneg (X ⊕ Y) m _ _ _⟩
  have hne : ((fun m : PseudoMetricSpace (X ⊕ Y) ↦
      @pointedHausdorffDist (X ⊕ Y) m (.inl a) (range Sum.inl) (range Sum.inr)) ''
      {m | IsAdmissiblePointedPseudometric a b m}).Nonempty :=
    let ⟨m, hm⟩ := exists_admissiblePointedPseudometric a b; ⟨_, ⟨m, hm, rfl⟩⟩
  obtain ⟨_, ⟨m, ⟨hinl, hinr, hm0⟩, rfl⟩, hm_lt⟩ := (csInf_lt_iff hbdd hne).1 hε_gt
  obtain ⟨η, hη0, hηε, -, hap⟩ :=
    exists_isPointedHausdorffApprox_of_pointedHausdorffDist_lt hm_lt hε_half.le
  let γ : ℝ := (ε - η) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hε0 : 0 < ε := hη0.trans hηε
  let h := shiftCrossMetric m hinl hinr hγ0
  have hadm : IsHerronAdmissible a b ε h := by
    refine ⟨hε0, @Isometry.of_dist_eq X (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inl fun _ _ ↦ rfl,
      @Isometry.of_dist_eq Y (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inr fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · change @dist (X ⊕ Y) m.toDist (.inl a) (.inr b) + γ < ε
      rw [hm0, zero_add]; dsimp [γ]; linarith
    · rintro (u | v) hu
      · have hua : @dist (X ⊕ Y) m.toDist (.inl u) (.inl a) ≤ 1 / η := by
          have hua' : dist u a ≤ ε⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hu
          rw [hinl.dist_eq]
          exact hua'.trans ((one_div ε).symm ▸ one_div_le_one_div_of_le hη0 hηε.le)
        obtain ⟨_, ⟨v, rfl⟩, huv⟩ := hap.1 (.inl u) ⟨⟨u, rfl⟩, hua⟩
        refine ⟨.inr v, ⟨v, rfl⟩, ?_⟩
        change @dist (X ⊕ Y) m.toDist (.inl u) (.inr v) + γ < ε
        dsimp [γ]; linarith
      · exact ⟨.inr v, ⟨v, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; exact hε0⟩
    · rintro (u | v) hv
      · exact ⟨.inl u, ⟨u, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; exact hε0⟩
      · have hva : @dist (X ⊕ Y) m.toDist (.inr v) (.inl a) ≤ 1 / η := by
          have hvb : dist v b ≤ ε⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hv
          have htri := @dist_triangle (X ⊕ Y) m (.inr v) (.inr b) (.inl a)
          have hmvb : @dist (X ⊕ Y) m.toDist (.inr v) (.inr b) = dist v b := hinr.dist_eq v b
          have hmba : @dist (X ⊕ Y) m.toDist (.inr b) (.inl a) = 0 := by
            rw [@dist_comm (X ⊕ Y) m]; exact hm0
          have hinv : ε⁻¹ ≤ 1 / η :=
            (one_div ε).symm ▸ one_div_le_one_div_of_le hη0 hηε.le
          linarith
        obtain ⟨_, ⟨u, rfl⟩, hvu⟩ := hap.2 (.inr v) ⟨⟨v, rfl⟩, hva⟩
        refine ⟨.inl u, ⟨u, rfl⟩, ?_⟩
        change @dist (X ⊕ Y) m.toDist (.inr v) (.inl u) + γ < ε
        dsimp [γ]; linarith
  exact (herronDist_le_of_isHerronAdmissible hadm).trans (min_le_left _ _)

/-- Second half of Herron's bi-Lipschitz equivalence:
`pointedGHDist a b ≤ 4 * herronDist a b`. -/
theorem pointedGHDist_le_four_mul_herronDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (a : X) (b : Y) : pointedGHDist a b ≤ 4 * herronDist a b := by
  by_cases h8 : 1 / 8 ≤ herronDist a b
  · exact (pointedGHDist_le_half a b).trans (by linarith)
  have hlt8 : herronDist a b < 1 / 8 := not_le.1 h8
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (herronDist a b + δ / 4) ((herronDist a b + 1 / 8) / 2)
  have hε_gt : herronDist a b < ε := lt_min (by linarith) (by linarith)
  have hε8 : ε < 1 / 8 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨t, htε, h, hadm⟩ := exists_isHerronAdmissible_of_herronDist_lt hε_gt (by linarith)
  rcases hadm with ⟨ht0, hinl, hinr, hab, hsubX, hsubY⟩
  have ht8 : t < 1 / 8 := htε.trans hε8
  have h2t_half : 2 * t < 1 / 2 := by linarith
  have hrad_X : 1 / (2 * t) ≤ t⁻¹ := by
    rw [← one_div t]; exact one_div_le_one_div_of_le ht0 (by linarith)
  have hrad_Y : 1 / (2 * t) + t ≤ t⁻¹ := by
    rw [← one_div t, ← sub_nonneg]
    have hnum : 1 / t - (1 / (2 * t) + t) = (1 - 2 * t ^ 2) / (2 * t) := by field_simp; ring
    rw [hnum]; exact div_nonneg (by nlinarith) (by positivity)
  have hap : @IsPointedHausdorffApprox (X ⊕ Y) h.toPseudoMetricSpace (.inl a) (range Sum.inl)
      (range Sum.inr) (2 * t) := ⟨by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    have hu' : Sum.inl u ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) t⁻¹ :=
      (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).2
        (((@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hu).trans hrad_X)
    obtain ⟨w, hw, huw⟩ := hsubX hu'
    exact ⟨w, hw, huw.le.trans (by linarith)⟩, by
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    have hvb : Sum.inr v ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) t⁻¹ := by
      refine (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).2 ?_
      have hva := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hv
      have htri := @dist_triangle (X ⊕ Y) h.toPseudoMetricSpace (.inr v) (.inl a) (.inr b)
      linarith
    obtain ⟨w, hw, hvw⟩ := hsubY hvb
    exact ⟨w, hw, hvw.le.trans (by linarith)⟩⟩
  have hH : @pointedHausdorffDist (X ⊕ Y) h.toPseudoMetricSpace (.inl a)
      (range Sum.inl) (range Sum.inr) ≤ 2 * t :=
    @pointedHausdorffDist_le_of_isPointedHausdorffApprox (X ⊕ Y) h.toPseudoMetricSpace _ _ _ _
      (by positivity) hap
  have hbase := @pointedGHDist_le_add_two_mul_dist X Y (X ⊕ Y) _ _ h.toPseudoMetricSpace
    Sum.inl Sum.inr hinl hinr a b
  have hmin : ε ≤ herronDist a b + δ / 4 := min_le_left _ _
  linarith

/-- Herron's pointed Gromov–Hausdorff distance from `(X, a)` to itself is zero. -/
@[simp]
theorem herronDist_self {X : Type*} [MetricSpace X] (a : X) : herronDist a a = 0 :=
  le_antisymm ((herronDist_le_pointedGHDist a a).trans_eq (pointedGHDist_self a))
    (herronDist_nonneg a a)

private theorem isHerronAdmissible_swap {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a : X} {b : Y} {t : ℝ} {h : MetricSpace (X ⊕ Y)} (hadm : IsHerronAdmissible a b t h) :
    IsHerronAdmissible b a t (@MetricSpace.induced (Y ⊕ X) (X ⊕ Y)
      (Equiv.sumComm Y X) (Equiv.sumComm Y X).injective h) := by
  let h' := @MetricSpace.induced (Y ⊕ X) (X ⊕ Y)
    (Equiv.sumComm Y X) (Equiv.sumComm Y X).injective h
  rcases hadm with ⟨ht0, hinl, hinr, hab, hsubX, hsubY⟩
  refine ⟨ht0, @Isometry.of_dist_eq Y (Y ⊕ X) _ h'.toPseudoMetricSpace Sum.inl fun v₁ v₂ ↦
      @Isometry.dist_eq Y (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inr hinr v₁ v₂,
    @Isometry.of_dist_eq X (Y ⊕ X) _ h'.toPseudoMetricSpace Sum.inr fun u₁ u₂ ↦
      @Isometry.dist_eq X (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inl hinl u₁ u₂, ?_, ?_, ?_⟩
  · change @dist (X ⊕ Y) h.toDist (.inr b) (.inl a) < t
    rwa [@dist_comm (X ⊕ Y) h.toPseudoMetricSpace]
  · intro z hz
    have hz' : Equiv.sumComm Y X z ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inr b) t⁻¹ := hz
    obtain ⟨w, ⟨u, rfl⟩, hzw⟩ := hsubY hz'
    exact ⟨.inr u, ⟨u, rfl⟩, hzw⟩
  · intro z hz
    have hz' : Equiv.sumComm Y X z ∈ @closedBall (X ⊕ Y) h.toPseudoMetricSpace (.inl a) t⁻¹ := hz
    obtain ⟨w, ⟨v, rfl⟩, hzw⟩ := hsubX hz'
    exact ⟨.inl v, ⟨v, rfl⟩, hzw⟩

/-- Symmetry of Herron's pointed Gromov–Hausdorff distance. -/
theorem herronDist_comm {X Y : Type*} [MetricSpace X] [MetricSpace Y] (a : X) (b : Y) :
    herronDist a b = herronDist b a := by
  have hset : {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h} =
      {t : ℝ | ∃ h : MetricSpace (Y ⊕ X), IsHerronAdmissible b a t h} :=
    Set.ext fun t ↦ ⟨fun ⟨h, hadm⟩ ↦ ⟨_, isHerronAdmissible_swap hadm⟩,
      fun ⟨h, hadm⟩ ↦ ⟨_, isHerronAdmissible_swap hadm⟩⟩
  rw [herronDist_def, herronDist_def, herronRawDist_def, herronRawDist_def, hset]

private theorem isHerronAdmissible_congr {X X' Y Y' : Type*}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') {a : X} {b : Y} {t : ℝ} {h' : MetricSpace (X' ⊕ Y')}
    (hadm : IsHerronAdmissible (eX a) (eY b) t h') :
    IsHerronAdmissible a b t (@MetricSpace.induced (X ⊕ Y) (X' ⊕ Y')
      (Equiv.sumCongr eX.toEquiv eY.toEquiv)
      (Equiv.sumCongr eX.toEquiv eY.toEquiv).injective h') := by
  let φ : X ⊕ Y ≃ X' ⊕ Y' := Equiv.sumCongr eX.toEquiv eY.toEquiv
  let h := @MetricSpace.induced (X ⊕ Y) (X' ⊕ Y') φ φ.injective h'
  rcases hadm with ⟨ht0, hinl, hinr, hab, hsubX, hsubY⟩
  refine ⟨ht0, @Isometry.of_dist_eq X (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inl fun u₁ u₂ ↦ by
      change @dist (X' ⊕ Y') h'.toDist (.inl (eX u₁)) (.inl (eX u₂)) = dist u₁ u₂
      rw [@Isometry.dist_eq X' (X' ⊕ Y') _ h'.toPseudoMetricSpace Sum.inl hinl, eX.dist_eq],
    @Isometry.of_dist_eq Y (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inr fun v₁ v₂ ↦ by
      change @dist (X' ⊕ Y') h'.toDist (.inr (eY v₁)) (.inr (eY v₂)) = dist v₁ v₂
      rw [@Isometry.dist_eq Y' (X' ⊕ Y') _ h'.toPseudoMetricSpace Sum.inr hinr, eY.dist_eq],
    hab, ?_, ?_⟩
  · intro z hz
    have hz' : φ z ∈ @closedBall (X' ⊕ Y') h'.toPseudoMetricSpace (.inl (eX a)) t⁻¹ := hz
    obtain ⟨w, ⟨v', rfl⟩, hzw⟩ := hsubX hz'
    refine ⟨.inr (eY.symm v'), ⟨eY.symm v', rfl⟩, ?_⟩
    change @dist (X' ⊕ Y') h'.toDist (φ z) (φ (.inr (eY.symm v'))) < t
    have hphi : φ (.inr (eY.symm v')) = .inr v' := congr_arg Sum.inr (eY.apply_symm_apply v')
    rwa [hphi]
  · intro z hz
    have hz' : φ z ∈ @closedBall (X' ⊕ Y') h'.toPseudoMetricSpace (.inr (eY b)) t⁻¹ := hz
    obtain ⟨w, ⟨u', rfl⟩, hzw⟩ := hsubY hz'
    refine ⟨.inl (eX.symm u'), ⟨eX.symm u', rfl⟩, ?_⟩
    change @dist (X' ⊕ Y') h'.toDist (φ z) (φ (.inl (eX.symm u'))) < t
    have hphi : φ (.inl (eX.symm u')) = .inl u' := congr_arg Sum.inl (eX.apply_symm_apply u')
    rwa [hphi]

/-- Invariance of `Metric.herronDist` under pointed isometric equivalences. -/
theorem herronDist_congr {X X' Y Y' : Type*}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') (a : X) (b : Y) :
    herronDist (eX a) (eY b) = herronDist a b := by
  have hset : {t : ℝ | ∃ h' : MetricSpace (X' ⊕ Y'), IsHerronAdmissible (eX a) (eY b) t h'} =
      {t : ℝ | ∃ h : MetricSpace (X ⊕ Y), IsHerronAdmissible a b t h} :=
    Set.ext fun t ↦ ⟨fun ⟨h', hadm⟩ ↦ ⟨_, isHerronAdmissible_congr eX eY hadm⟩,
      fun ⟨h, hadm⟩ ↦ ⟨_, isHerronAdmissible_congr eX.symm eY.symm (by simpa using hadm)⟩⟩
  rw [herronDist_def, herronDist_def, herronRawDist_def, herronRawDist_def, hset]

/-- If `e : X ≃ᵢ Y` is a surjective isometry with `e a = b`, then `herronDist a b = 0`. -/
theorem herronDist_eq_zero_of_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a : X} {b : Y} (e : X ≃ᵢ Y) (he : e a = b) : herronDist a b = 0 :=
  le_antisymm ((herronDist_le_pointedGHDist a b).trans_eq
    (pointedGHDist_eq_zero_of_isometryEquiv e he)) (herronDist_nonneg a b)

private lemma two_mul_add_inv_lt_inv {t₁ t₂ δ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hδ : 0 < δ)
    (ht : t₁ + t₂ + δ < 1 / 2) : 2 * t₁ + (t₁ + t₂ + δ)⁻¹ < t₂⁻¹ := by
  set t := t₁ + t₂ + δ
  rw [← sub_pos, ← one_div t, ← one_div t₂]
  have hnum : 1 / t₂ - (2 * t₁ + 1 / t) = (t₁ * (1 - 2 * t₂ * t) + δ) / (t₂ * t) := by
    change 1 / t₂ - (2 * t₁ + 1 / (t₁ + t₂ + δ)) =
      (t₁ * (1 - 2 * t₂ * (t₁ + t₂ + δ)) + δ) / (t₂ * (t₁ + t₂ + δ))
    field_simp; ring
  rw [hnum]
  have ht2_t : 2 * t₂ * t < 1 := by nlinarith
  exact div_pos (by nlinarith) (by positivity)

/-- Triangle inequality for Herron's pointed Gromov–Hausdorff distance. -/
theorem herronDist_triangle {X₁ X₂ X₃ : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace X₃]
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    herronDist x₁ x₃ ≤ herronDist x₁ x₂ + herronDist x₂ x₃ := by
  set α := herronDist x₁ x₂; set β := herronDist x₂ x₃
  have hα0 : 0 ≤ α := herronDist_nonneg _ _
  have hβ0 : 0 ≤ β := herronDist_nonneg _ _
  by_cases hhalf : 1 / 2 ≤ α + β
  · exact (herronDist_le_half x₁ x₃).trans hhalf
  have hab : α + β < 1 / 2 := not_le.1 hhalf
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set δ' := min (δ / 3) ((1 / 2 - (α + β)) / 4)
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by linarith)
  have hδ'r : δ' ≤ (1 / 2 - (α + β)) / 4 := min_le_right _ _
  obtain ⟨t₁, ht₁_lt, h₁₂, hadm₁⟩ :=
    exists_isHerronAdmissible_of_herronDist_lt (a := x₁) (b := x₂) (ε := α + δ')
      (by linarith) (by linarith)
  obtain ⟨t₂, ht₂_lt, h₂₃, hadm₂⟩ :=
    exists_isHerronAdmissible_of_herronDist_lt (a := x₂) (b := x₃) (ε := β + δ')
      (by linarith) (by linarith)
  rcases hadm₁ with ⟨ht₁0, h12_inl, h12_inr, h12_base, h12_X, h12_Y⟩
  rcases hadm₂ with ⟨ht₂0, h23_inl, h23_inr, h23_base, h23_X, h23_Y⟩
  obtain ⟨Z, instZ, ψ₁, ψ₂, ψ₃, hψ₁, hψ₂, hψ₃, hd₁₂, hd₂₃⟩ :=
    @exists_metricSpace_glue_three X₁ X₂ X₃ _ _ _ (X₁ ⊕ X₂) (X₂ ⊕ X₃)
      h₁₂.toPseudoMetricSpace h₂₃.toPseudoMetricSpace
      Sum.inl Sum.inr Sum.inl Sum.inr h12_inl h12_inr h23_inl h23_inr
  let _ : MetricSpace Z := instZ
  let m₁₃ : PseudoMetricSpace (X₁ ⊕ X₃) := PseudoMetricSpace.induced (Sum.elim ψ₁ ψ₃) inferInstance
  have hm_inl : @Isometry X₁ (X₁ ⊕ X₃) _ m₁₃.toPseudoEMetricSpace Sum.inl :=
    @Isometry.of_dist_eq X₁ (X₁ ⊕ X₃) _ m₁₃ Sum.inl fun u₁ u₂ ↦ hψ₁.dist_eq u₁ u₂
  have hm_inr : @Isometry X₃ (X₁ ⊕ X₃) _ m₁₃.toPseudoEMetricSpace Sum.inr :=
    @Isometry.of_dist_eq X₃ (X₁ ⊕ X₃) _ m₁₃ Sum.inr fun w₁ w₂ ↦ hψ₃.dist_eq w₁ w₂
  let h₁₃ := shiftCrossMetric m₁₃ hm_inl hm_inr hδ'0
  set t := t₁ + t₂ + δ'
  have ht_half : t < 1 / 2 := by linarith
  have hinv_X : 2 * t₁ + t⁻¹ < t₂⁻¹ := two_mul_add_inv_lt_inv ht₁0 ht₂0 hδ'0 ht_half
  have hinv_Y : 2 * t₂ + t⁻¹ < t₁⁻¹ := by
    simpa [t, add_comm, add_left_comm, add_assoc] using
      two_mul_add_inv_lt_inv ht₂0 ht₁0 hδ'0 (by linarith)
  have hinv_1 : t⁻¹ ≤ t₁⁻¹ := (one_div t).symm ▸
    (one_div t₁).symm ▸ one_div_le_one_div_of_le ht₁0 (by linarith)
  have hinv_2 : t⁻¹ ≤ t₂⁻¹ := (one_div t).symm ▸
    (one_div t₂).symm ▸ one_div_le_one_div_of_le ht₂0 (by linarith)
  have hadm₁₃ : IsHerronAdmissible x₁ x₃ t h₁₃ := by
    refine ⟨by positivity,
      @Isometry.of_dist_eq X₁ (X₁ ⊕ X₃) _ h₁₃.toPseudoMetricSpace Sum.inl fun _ _ ↦ rfl,
      @Isometry.of_dist_eq X₃ (X₁ ⊕ X₃) _ h₁₃.toPseudoMetricSpace Sum.inr fun _ _ ↦ rfl,
      ?_, ?_, ?_⟩
    · change dist (ψ₁ x₁) (ψ₃ x₃) + δ' < t
      have htri := dist_triangle (ψ₁ x₁) (ψ₂ x₂) (ψ₃ x₃)
      rw [hd₁₂, hd₂₃] at htri
      linarith
    · rintro (u | w) hu
      · have hu₁ : Sum.inl u ∈ @closedBall (X₁ ⊕ X₂) h₁₂.toPseudoMetricSpace (.inl x₁) t₁⁻¹ :=
          (@mem_closedBall (X₁ ⊕ X₂) h₁₂.toPseudoMetricSpace _ _ _).2 <| by
            rw [@Isometry.dist_eq X₁ (X₁ ⊕ X₂) _ h₁₂.toPseudoMetricSpace Sum.inl h12_inl]
            exact ((@mem_closedBall (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace _ _ _).1 hu).trans hinv_1
        obtain ⟨_, ⟨v, rfl⟩, huv⟩ := h12_X hu₁
        have huvZ : dist (ψ₁ u) (ψ₂ v) < t₁ := by rwa [hd₁₂]
        have hv₂ : Sum.inl v ∈ @closedBall (X₂ ⊕ X₃) h₂₃.toPseudoMetricSpace (.inl x₂) t₂⁻¹ :=
          (@mem_closedBall (X₂ ⊕ X₃) h₂₃.toPseudoMetricSpace _ _ _).2 <| by
            rw [@Isometry.dist_eq X₂ (X₂ ⊕ X₃) _ h₂₃.toPseudoMetricSpace Sum.inl h23_inl,
              ← hψ₂.dist_eq]
            have hux : dist (ψ₁ u) (ψ₁ x₁) ≤ t⁻¹ := by
              rw [hψ₁.dist_eq]
              exact (@mem_closedBall (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace _ _ _).1 hu
            have hx12 : dist (ψ₁ x₁) (ψ₂ x₂) < t₁ := by rw [hd₁₂]; exact h12_base
            have htri := dist_triangle4 (ψ₂ v) (ψ₁ u) (ψ₁ x₁) (ψ₂ x₂)
            rw [dist_comm (ψ₂ v) (ψ₁ u)] at htri
            linarith
        obtain ⟨_, ⟨w, rfl⟩, hvw⟩ := h23_X hv₂
        have hvwZ : dist (ψ₂ v) (ψ₃ w) < t₂ := by rwa [hd₂₃]
        refine ⟨.inr w, ⟨w, rfl⟩, ?_⟩
        change dist (ψ₁ u) (ψ₃ w) + δ' < t
        linarith [dist_triangle (ψ₁ u) (ψ₂ v) (ψ₃ w)]
      · exact ⟨.inr w, ⟨w, rfl⟩, by rw [@dist_self (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace]; positivity⟩
    · rintro (u | w) hw
      · exact ⟨.inl u, ⟨u, rfl⟩, by rw [@dist_self (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace]; positivity⟩
      · have hw₂ : Sum.inr w ∈ @closedBall (X₂ ⊕ X₃) h₂₃.toPseudoMetricSpace (.inr x₃) t₂⁻¹ :=
          (@mem_closedBall (X₂ ⊕ X₃) h₂₃.toPseudoMetricSpace _ _ _).2 <| by
            rw [@Isometry.dist_eq X₃ (X₂ ⊕ X₃) _ h₂₃.toPseudoMetricSpace Sum.inr h23_inr]
            exact ((@mem_closedBall (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace _ _ _).1 hw).trans hinv_2
        obtain ⟨_, ⟨v, rfl⟩, hwv⟩ := h23_Y hw₂
        have hvwZ : dist (ψ₂ v) (ψ₃ w) < t₂ := by
          rw [@dist_comm (X₂ ⊕ X₃) h₂₃.toPseudoMetricSpace] at hwv
          rwa [hd₂₃]
        have hv₁ : Sum.inr v ∈ @closedBall (X₁ ⊕ X₂) h₁₂.toPseudoMetricSpace (.inr x₂) t₁⁻¹ :=
          (@mem_closedBall (X₁ ⊕ X₂) h₁₂.toPseudoMetricSpace _ _ _).2 <| by
            rw [@Isometry.dist_eq X₂ (X₁ ⊕ X₂) _ h₁₂.toPseudoMetricSpace Sum.inr h12_inr,
              ← hψ₂.dist_eq]
            have hwx : dist (ψ₃ w) (ψ₃ x₃) ≤ t⁻¹ := by
              rw [hψ₃.dist_eq]
              exact (@mem_closedBall (X₁ ⊕ X₃) h₁₃.toPseudoMetricSpace _ _ _).1 hw
            have hx23 : dist (ψ₃ x₃) (ψ₂ x₂) < t₂ := by rw [dist_comm, hd₂₃]; exact h23_base
            have htri := dist_triangle4 (ψ₂ v) (ψ₃ w) (ψ₃ x₃) (ψ₂ x₂)
            linarith
        obtain ⟨_, ⟨u, rfl⟩, hvu⟩ := h12_Y hv₁
        have huvZ : dist (ψ₁ u) (ψ₂ v) < t₁ := by
          rw [@dist_comm (X₁ ⊕ X₂) h₁₂.toPseudoMetricSpace] at hvu
          rwa [hd₁₂]
        refine ⟨.inl u, ⟨u, rfl⟩, ?_⟩
        change dist (ψ₃ w) (ψ₁ u) + δ' < t
        have htri := dist_triangle (ψ₃ w) (ψ₂ v) (ψ₁ u)
        rw [dist_comm (ψ₃ w) (ψ₂ v), dist_comm (ψ₂ v) (ψ₁ u)] at htri
        linarith
  have hle := herronDist_le_of_isHerronAdmissible hadm₁₃
  linarith [min_le_left (δ / 3) ((1 / 2 - (α + β)) / 4)]

/-- Vanishing equivalence between `Metric.herronDist` and `Metric.pointedGHDist`. -/
theorem herronDist_eq_zero_iff_pointedGHDist_eq_zero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (a : X) (b : Y) : herronDist a b = 0 ↔ pointedGHDist a b = 0 :=
  ⟨fun h ↦ le_antisymm ((pointedGHDist_le_four_mul_herronDist a b).trans_eq (by rw [h]; ring))
      (pointedGHDist_nonneg a b),
   fun h ↦ le_antisymm ((herronDist_le_pointedGHDist a b).trans_eq h) (herronDist_nonneg a b)⟩

/-- For proper pointed metric spaces `(X, a)` and `(Y, b)`, `herronDist a b = 0` holds if and only
if there exists a pointed surjective isometry `e : X ≃ᵢ Y` sending `a` to `b`. -/
theorem herronDist_eq_zero_iff_nonempty_pointed_isometryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] (a : X) (b : Y) :
    herronDist a b = 0 ↔ Nonempty {e : X ≃ᵢ Y // e a = b} :=
  (herronDist_eq_zero_iff_pointedGHDist_eq_zero a b).trans
    (pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv a b)

end HerronDistance

end Metric

/-! ### Subsection 3: Metric descent to `PointedGHSpace` and uniform/topological equivalence -/

namespace GromovHausdorff

namespace PointedGHSpace

/-- Herron's pointed Gromov–Hausdorff distance descended to `PointedGHSpace`. -/
def herronDist : PointedGHSpace → PointedGHSpace → ℝ :=
  Quotient.lift₂ (fun p q : PointedProperSubsets ↦ Metric.herronDist p.pt q.pt)
    fun p₁ q₁ p₂ q₂ ⟨⟨ep, hep⟩⟩ ⟨⟨eqv, heq⟩⟩ ↦ by
      rw [← hep, ← heq]
      exact (Metric.herronDist_congr ep eqv p₁.pt q₁.pt).symm

/-- `PointedGHSpace.mk` preserves `Metric.herronDist` on proper pointed metric spaces. -/
@[simp, grind =]
theorem herronDist_mk {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y) :
    (mk x).herronDist (mk y) = Metric.herronDist x y := by
  change Metric.herronDist (PointedProperSubsets.ofProper x).pt
    (PointedProperSubsets.ofProper y).pt = Metric.herronDist x y
  rw [← PointedProperSubsets.equivOfProper_apply_basepoint x,
    ← PointedProperSubsets.equivOfProper_apply_basepoint y]
  exact Metric.herronDist_congr (PointedProperSubsets.equivOfProper x)
    (PointedProperSubsets.equivOfProper y) x y

/-- `PointedGHSpace.herronDist` equals `Metric.herronDist` between representatives. -/
theorem herronDist_eq_repPt (p q : PointedGHSpace) :
    p.herronDist q = Metric.herronDist p.repPt q.repPt := by
  conv_lhs => rw [← mk_repPt p, ← mk_repPt q, herronDist_mk]

/-- Nonnegativity of `PointedGHSpace.herronDist`. -/
theorem herronDist_nonneg (p q : PointedGHSpace) : 0 ≤ p.herronDist q := by
  rw [herronDist_eq_repPt]; exact Metric.herronDist_nonneg _ _

/-- Every `PointedGHSpace.herronDist` value is at most `1 / 2`. -/
theorem herronDist_le_half (p q : PointedGHSpace) : p.herronDist q ≤ 1 / 2 := by
  rw [herronDist_eq_repPt]; exact Metric.herronDist_le_half _ _

/-- `PointedGHSpace.herronDist` vanishes on identical classes. -/
@[simp]
theorem herronDist_self (p : PointedGHSpace) : p.herronDist p = 0 := by
  rw [herronDist_eq_repPt, Metric.herronDist_self]

/-- Symmetry of `PointedGHSpace.herronDist`. -/
theorem herronDist_comm (p q : PointedGHSpace) : p.herronDist q = q.herronDist p := by
  rw [herronDist_eq_repPt, herronDist_eq_repPt, Metric.herronDist_comm]

/-- Triangle inequality for `PointedGHSpace.herronDist`. -/
theorem herronDist_triangle (p q r : PointedGHSpace) :
    p.herronDist r ≤ p.herronDist q + q.herronDist r := by
  simp only [herronDist_eq_repPt]; exact Metric.herronDist_triangle _ _ _

/-- Definiteness of `PointedGHSpace.herronDist`. -/
theorem herronDist_eq_zero_iff (p q : PointedGHSpace) : p.herronDist q = 0 ↔ p = q := by
  conv_lhs => rw [← mk_repPt p, ← mk_repPt q, herronDist_mk]
  rw [Metric.herronDist_eq_zero_iff_nonempty_pointed_isometryEquiv, ← mk_eq_mk_iff,
    mk_repPt, mk_repPt]

/-- Lower comparison `p.herronDist q ≤ dist p q` on `PointedGHSpace`. -/
theorem herronDist_le_dist (p q : PointedGHSpace) : p.herronDist q ≤ dist p q := by
  rw [herronDist_eq_repPt, dist_eq_pointedGHDist_repPt]
  exact Metric.herronDist_le_pointedGHDist _ _

/-- Upper comparison `dist p q ≤ 4 * p.herronDist q` on `PointedGHSpace`. -/
theorem dist_le_four_mul_herronDist (p q : PointedGHSpace) : dist p q ≤ 4 * p.herronDist q := by
  rw [herronDist_eq_repPt, dist_eq_pointedGHDist_repPt]
  exact Metric.pointedGHDist_le_four_mul_herronDist _ _

end PointedGHSpace

/-- Wrapper around `PointedGHSpace` equipping the pointed Gromov–Hausdorff space with Herron's
metric `PointedGHSpace.herronDist`. -/
@[ext]
structure HerronPointedGHSpace where
  /-- Underlying pointed isometry class in `PointedGHSpace`. -/
  toPointedGHSpace : PointedGHSpace

namespace HerronPointedGHSpace

/-- Default point `[{0}, 0]` of `HerronPointedGHSpace`. -/
instance instInhabited : Inhabited HerronPointedGHSpace := ⟨⟨default⟩⟩

/-- Canonical `MetricSpace` structure on `HerronPointedGHSpace` given by Herron's distance. -/
instance instMetricSpace : MetricSpace HerronPointedGHSpace where
  dist p q := p.toPointedGHSpace.herronDist q.toPointedGHSpace
  dist_self p := PointedGHSpace.herronDist_self _
  dist_comm p q := PointedGHSpace.herronDist_comm _ _
  dist_triangle p q r := PointedGHSpace.herronDist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h :=
    HerronPointedGHSpace.ext ((PointedGHSpace.herronDist_eq_zero_iff _ _).1 h)

@[simp, grind =]
theorem dist_eq (p q : HerronPointedGHSpace) :
    dist p q = p.toPointedGHSpace.herronDist q.toPointedGHSpace := rfl

/-- Every distance in `HerronPointedGHSpace` is at most `1 / 2`. -/
theorem dist_le_half (p q : HerronPointedGHSpace) : dist p q ≤ 1 / 2 :=
  PointedGHSpace.herronDist_le_half _ _

end HerronPointedGHSpace

/-- Canonical uniform equivalence between `(PointedGHSpace, herronDist)` and
`(PointedGHSpace, d_pGH)`. -/
def herronPointedGHSpaceUniformEquiv : HerronPointedGHSpace ≃ᵤ PointedGHSpace where
  toEquiv := ⟨HerronPointedGHSpace.toPointedGHSpace, HerronPointedGHSpace.mk,
    fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  uniformContinuous_toFun := Metric.uniformContinuous_iff.2 fun ε hε ↦
    ⟨ε / 4, by positivity, fun {a b} hab ↦ by
      rw [HerronPointedGHSpace.dist_eq] at hab
      exact (PointedGHSpace.dist_le_four_mul_herronDist _ _).trans_lt (by linarith)⟩
  uniformContinuous_invFun := Metric.uniformContinuous_iff.2 fun ε hε ↦
    ⟨ε, hε, fun {a b} hab ↦ by
      rw [HerronPointedGHSpace.dist_eq]
      exact (PointedGHSpace.herronDist_le_dist _ _).trans_lt hab⟩

@[simp, grind =]
theorem herronPointedGHSpaceUniformEquiv_apply (p : HerronPointedGHSpace) :
    herronPointedGHSpaceUniformEquiv p = p.toPointedGHSpace := rfl

@[simp, grind =]
theorem herronPointedGHSpaceUniformEquiv_symm_apply (q : PointedGHSpace) :
    herronPointedGHSpaceUniformEquiv.symm q = ⟨q⟩ := rfl

/-- Canonical homeomorphism between `HerronPointedGHSpace` and `PointedGHSpace`. -/
def herronPointedGHSpaceEquiv : HerronPointedGHSpace ≃ₜ PointedGHSpace :=
  herronPointedGHSpaceUniformEquiv.toHomeomorph

@[simp, grind =]
theorem herronPointedGHSpaceEquiv_apply (p : HerronPointedGHSpace) :
    herronPointedGHSpaceEquiv p = p.toPointedGHSpace := rfl

@[simp, grind =]
theorem herronPointedGHSpaceEquiv_symm_apply (q : PointedGHSpace) :
    herronPointedGHSpaceEquiv.symm q = ⟨q⟩ := rfl

namespace HerronPointedGHSpace

/-- Completeness of `HerronPointedGHSpace`, transferred via uniform equivalence with
`PointedGHSpace`. -/
instance instCompleteSpace : CompleteSpace HerronPointedGHSpace :=
  herronPointedGHSpaceUniformEquiv.completeSpace_iff.2 inferInstance

/-- Separability of `HerronPointedGHSpace`, transferred via `herronPointedGHSpaceEquiv`. -/
instance instSeparableSpace : SeparableSpace HerronPointedGHSpace :=
  herronPointedGHSpaceEquiv.symm.surjective.denseRange.separableSpace
    herronPointedGHSpaceEquiv.symm.continuous

/-- Second countability of `HerronPointedGHSpace`. -/
instance instSecondCountableTopology : SecondCountableTopology HerronPointedGHSpace :=
  UniformSpace.secondCountable_of_separable HerronPointedGHSpace

end HerronPointedGHSpace

end GromovHausdorff

/-! ### Subsection 4: Rough isometries, Herron's bound, strictness dichotomy, and sharpness -/

namespace Metric

section RoughIsometry

/-- Pointed `(R, ε)`-rough isometry from `(X, a)` to `(Y, b)` (with `ε > 0`,
`ENNReal.ofReal ε < R`): `dist (f a) b ≤ ε`,
`extendedClosedBall b (R - ENNReal.ofReal ε) ⊆ openNeighborhood (f '' extendedClosedBall a R) ε`,
and `|dist x y - dist (f x) (f y)| ≤ ε` on `extendedClosedBall a R`. -/
def IsPointedRoughIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : ℝ≥0∞) (ε : ℝ) (a : X) (b : Y) (f : X → Y) : Prop :=
  0 < ε ∧ ENNReal.ofReal ε < R ∧ dist (f a) b ≤ ε ∧
    extendedClosedBall b (R - ENNReal.ofReal ε) ⊆
      openNeighborhood (f '' extendedClosedBall a R) ε ∧
    ∀ x ∈ extendedClosedBall a R, ∀ y ∈ extendedClosedBall a R,
      |dist x y - dist (f x) (f y)| ≤ ε

/-- Unfolding characterization of `Metric.IsPointedRoughIsometry`. -/
theorem isPointedRoughIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : ℝ≥0∞) (ε : ℝ) (a : X) (b : Y) (f : X → Y) :
    IsPointedRoughIsometry R ε a b f ↔
      0 < ε ∧ ENNReal.ofReal ε < R ∧ dist (f a) b ≤ ε ∧
        extendedClosedBall b (R - ENNReal.ofReal ε) ⊆
          openNeighborhood (f '' extendedClosedBall a R) ε ∧
        ∀ x ∈ extendedClosedBall a R, ∀ y ∈ extendedClosedBall a R,
          |dist x y - dist (f x) (f y)| ≤ ε := Iff.rfl

@[instance_reducible]
private def roughIsometryGlueMetric {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {R : ℝ≥0∞} {ε : ℝ} {a : X} {b : Y} {f : X → Y} (hf : IsPointedRoughIsometry R ε a b f) :
    MetricSpace (X ⊕ Y) :=
  let B : Set X := extendedClosedBall a R
  have : Nonempty B := ⟨⟨a, self_mem_extendedClosedBall a R⟩⟩
  glueMetricApprox (Subtype.val : B → X) (fun p ↦ f p.1) (ε / 2) (half_pos hf.1) fun p q ↦
    (hf.2.2.2.2 p.1 p.2 q.1 q.2).trans_eq (by ring)

private lemma isHerronAdmissible_roughIsometryGlueMetric {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {R : ℝ≥0∞} {ε : ℝ} {a : X} {b : Y} {f : X → Y}
    (hf : IsPointedRoughIsometry R ε a b f) {t : ℝ} (ht_eps : (3 / 2 : ℝ) * ε < t)
    (ht_X : ∀ u : X, dist u a ≤ t⁻¹ → u ∈ extendedClosedBall a R)
    (ht_Y : ∀ v : Y, dist v b ≤ t⁻¹ → v ∈ openNeighborhood (f '' extendedClosedBall a R) ε) :
    IsHerronAdmissible a b t (roughIsometryGlueMetric hf) := by
  let h := roughIsometryGlueMetric hf
  let B : Set X := extendedClosedBall a R
  have : Nonempty B := ⟨⟨a, self_mem_extendedClosedBall a R⟩⟩
  let Φ : B → X := Subtype.val
  let Ψ : B → Y := fun p ↦ f p.1
  have ht0 : 0 < t := lt_trans (by linarith [hf.1]) ht_eps
  have hglued : ∀ u (hu : u ∈ B), @dist (X ⊕ Y) h.toDist (.inl u) (.inr (f u)) = ε / 2 :=
    fun u hu ↦ glueDist_glued_points Φ Ψ (ε / 2) ⟨u, hu⟩
  refine ⟨ht0,
    @Isometry.of_dist_eq X (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inl fun _ _ ↦ rfl,
    @Isometry.of_dist_eq Y (X ⊕ Y) _ h.toPseudoMetricSpace Sum.inr fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · have htri := @dist_triangle (X ⊕ Y) h.toPseudoMetricSpace (.inl a) (.inr (f a)) (.inr b)
    have hbase := hglued a (self_mem_extendedClosedBall a R)
    have hfab : @dist (X ⊕ Y) h.toDist (.inr (f a)) (.inr b) = dist (f a) b := rfl
    linarith [hf.2.2.1]
  · rintro (u | v) hu
    · have hua : dist u a ≤ t⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hu
      refine ⟨.inr (f u), ⟨f u, rfl⟩, ?_⟩
      rw [hglued u (ht_X u hua)]
      linarith [hf.1]
    · exact ⟨.inr v, ⟨v, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; exact ht0⟩
  · rintro (u | v) hv
    · exact ⟨.inl u, ⟨u, rfl⟩, by rw [@dist_self (X ⊕ Y) h.toPseudoMetricSpace]; exact ht0⟩
    · have hvb : dist v b ≤ t⁻¹ := (@mem_closedBall (X ⊕ Y) h.toPseudoMetricSpace _ _ _).1 hv
      obtain ⟨_, ⟨u, huB, rfl⟩, hvu⟩ := ht_Y v hvb
      refine ⟨.inl u, ⟨u, rfl⟩, ?_⟩
      have htri := @dist_triangle (X ⊕ Y) h.toPseudoMetricSpace (.inr v) (.inr (f u)) (.inl u)
      have hfu : @dist (X ⊕ Y) h.toDist (.inr (f u)) (.inl u) = ε / 2 := by
        rw [@dist_comm (X ⊕ Y) h.toPseudoMetricSpace]; exact hglued u huB
      have hvfu : @dist (X ⊕ Y) h.toDist (.inr v) (.inr (f u)) = dist v (f u) := rfl
      linarith

/-- Whenever `R = ⊤`, an `(R, ε)`-rough isometry strictly bounds `herronDist a b < 2 * ε`. -/
theorem IsPointedRoughIsometry.herronDist_lt_of_top {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ε : ℝ} {a : X} {b : Y} {f : X → Y} (hf : IsPointedRoughIsometry ⊤ ε a b f) :
    herronDist a b < 2 * ε := by
  have ht_eps : (3 / 2 : ℝ) * ε < (7 / 4 : ℝ) * ε := by linarith [hf.1]
  have hadm := isHerronAdmissible_roughIsometryGlueMetric hf ht_eps (fun u _ ↦ by simp)
    fun v _ ↦ hf.2.2.2.1 (by simp)
  exact (herronDist_le_of_isHerronAdmissible hadm).trans_lt (by linarith [hf.1])

/-- Unconditional rough-isometry bound: existence of an `(R, ε)`-rough isometry yields
`herronDist a b ≤ max (2 * ε) (R - ENNReal.ofReal ε)⁻¹.toReal`. -/
theorem IsPointedRoughIsometry.herronDist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {R : ℝ≥0∞} {ε : ℝ} {a : X} {b : Y} {f : X → Y} (hf : IsPointedRoughIsometry R ε a b f) :
    herronDist a b ≤ max (2 * ε) (R - ENNReal.ofReal ε)⁻¹.toReal := by
  by_cases htop : R = ⊤
  · subst htop
    have hmax : max (2 * ε) (⊤ - ENNReal.ofReal ε)⁻¹.toReal = 2 * ε := by
      simp [max_eq_left (by linarith [hf.1] : (0 : ℝ) ≤ 2 * ε)]
    rw [hmax]
    exact hf.herronDist_lt_of_top.le
  have hsub_ne : R - ENNReal.ofReal ε ≠ ⊤ := ne_top_of_le_ne_top htop tsub_le_self
  have hsub_pos : 0 < R - ENNReal.ofReal ε := tsub_pos_of_lt hf.2.1
  set r : ℝ := (R - ENNReal.ofReal ε).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hsub_pos.ne' hsub_ne
  have hinv_eq : (R - ENNReal.ofReal ε)⁻¹.toReal = r⁻¹ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hsub_ne]
    rw [← ENNReal.ofReal_inv_of_pos hr0, ENNReal.toReal_ofReal (inv_nonneg.2 hr0.le)]
  have hrR : r + ε = R.toReal := by
    have hsub := ENNReal.toReal_sub_of_le hf.2.1.le htop
    rw [ENNReal.toReal_ofReal hf.1.le] at hsub
    change r = R.toReal - ε at hsub; linarith
  rw [hinv_eq]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set t := max (2 * ε) r⁻¹ + δ
  have ht_eps : (3 / 2 : ℝ) * ε < t :=
    (show (3 / 2 : ℝ) * ε < 2 * ε by linarith [hf.1]).trans_le
      ((le_max_left (2 * ε) r⁻¹).trans (by linarith))
  have ht_r : t⁻¹ ≤ r :=
    (inv_anti₀ (inv_pos.2 hr0) ((le_max_right (2 * ε) r⁻¹).trans (by linarith))).trans_eq
      (inv_inv r)
  have hadm := isHerronAdmissible_roughIsometryGlueMetric hf ht_eps
    (fun u hu ↦ by
      rw [← ENNReal.ofReal_toReal htop, extendedClosedBall_ofReal a ENNReal.toReal_nonneg,
        mem_closedBall]
      linarith [hf.1, ht_r])
    (fun v hv ↦ hf.2.2.2.1 <| by
      rw [← ENNReal.ofReal_toReal hsub_ne, extendedClosedBall_ofReal b hr0.le, mem_closedBall]
      exact hv.trans ht_r)
  exact herronDist_le_of_isHerronAdmissible hadm

/-- Strict rough-isometry bound when the target metric space `Y` is proper:
`herronDist a b < max (2 * ε) (R - ENNReal.ofReal ε)⁻¹.toReal`. -/
theorem IsPointedRoughIsometry.herronDist_lt_of_properSpace {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [ProperSpace Y] {R : ℝ≥0∞} {ε : ℝ} {a : X} {b : Y} {f : X → Y}
    (hf : IsPointedRoughIsometry R ε a b f) :
    herronDist a b < max (2 * ε) (R - ENNReal.ofReal ε)⁻¹.toReal := by
  by_cases htop : R = ⊤
  · subst htop
    have hmax : max (2 * ε) (⊤ - ENNReal.ofReal ε)⁻¹.toReal = 2 * ε := by
      simp [max_eq_left (by linarith [hf.1] : (0 : ℝ) ≤ 2 * ε)]
    rw [hmax]
    exact hf.herronDist_lt_of_top
  have hsub_ne : R - ENNReal.ofReal ε ≠ ⊤ := ne_top_of_le_ne_top htop tsub_le_self
  have hsub_pos : 0 < R - ENNReal.ofReal ε := tsub_pos_of_lt hf.2.1
  set r : ℝ := (R - ENNReal.ofReal ε).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hsub_pos.ne' hsub_ne
  have hinv_eq : (R - ENNReal.ofReal ε)⁻¹.toReal = r⁻¹ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hsub_ne]
    rw [← ENNReal.ofReal_inv_of_pos hr0, ENNReal.toReal_ofReal (inv_nonneg.2 hr0.le)]
  have hrR : r + ε = R.toReal := by
    have hsub := ENNReal.toReal_sub_of_le hf.2.1.le htop
    rw [ENNReal.toReal_ofReal hf.1.le] at hsub
    change r = R.toReal - ε at hsub; linarith
  rw [hinv_eq]
  let U : Set Y := openNeighborhood (f '' extendedClosedBall a R) ε
  have hU_open : IsOpen U := isOpen_openNeighborhood _ _
  have hcov_r : closedBall b r ⊆ U := by
    rw [← extendedClosedBall_ofReal b hr0.le, ENNReal.ofReal_toReal hsub_ne]
    exact hf.2.2.2.1
  let F : ℕ → Set Y := fun n ↦ closedBall b (r + 1 / (n + 1 : ℝ)) ∩ Uᶜ
  have hF_empty : ∃ n : ℕ, ¬ (F n).Nonempty := by
    by_contra! hne
    have hF_anti : ∀ n : ℕ, F (n + 1) ⊆ F n := fun n y ⟨hy1, hy2⟩ ↦
      ⟨mem_closedBall.2 ((mem_closedBall.1 hy1).trans <| by
        have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        gcongr), hy2⟩
    have hF0_eq : F 0 = closedBall b (r + 1 / ((0 : ℕ) + 1 : ℝ)) ∩ Uᶜ := rfl
    have hF0_comp : IsCompact (F 0) :=
      (isCompact_closedBall b (r + 1 / ((0 : ℕ) + 1 : ℝ))).of_isClosed_subset
        (isClosed_closedBall.inter hU_open.isClosed_compl) (hF0_eq ▸ inter_subset_left)
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
      isClosed_closedBall.inter hU_open.isClosed_compl
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_anti hne hF0_comp hF_closed
    have hyU : y ∉ U := (mem_iInter.1 hy 0).2
    have hyr : y ∈ closedBall b r := mem_closedBall.2 <| by
      by_contra! hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
      have hyn := mem_closedBall.1 (mem_iInter.1 hy n).1
      linarith
    exact hyU (hcov_r hyr)
  obtain ⟨n, hn⟩ := hF_empty
  have hcov_n : closedBall b (r + 1 / (n + 1 : ℝ)) ⊆ U := fun y hy ↦ by
    by_contra hyU; exact hn ⟨y, hy, hyU⟩
  set r'' : ℝ := min (r + 1 / (n + 1 : ℝ)) (r + ε / 2)
  have hr_lt : r < r'' := lt_min (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    (by linarith [hf.1])
  have hr''_R : r'' ≤ R.toReal := (min_le_right _ _).trans (by linarith [hf.1])
  set t : ℝ := max ((7 / 4 : ℝ) * ε) r''⁻¹
  have ht_eps : (3 / 2 : ℝ) * ε < t := lt_of_lt_of_le (by linarith [hf.1]) (le_max_left _ _)
  have ht_r'' : t⁻¹ ≤ r'' :=
    (inv_anti₀ (inv_pos.2 (hr0.trans hr_lt)) (le_max_right _ _)).trans_eq (inv_inv r'')
  have hadm := isHerronAdmissible_roughIsometryGlueMetric hf ht_eps
    (fun u hu ↦ by
      rw [← ENNReal.ofReal_toReal htop, extendedClosedBall_ofReal a ENNReal.toReal_nonneg,
        mem_closedBall]
      exact hu.trans (ht_r''.trans hr''_R))
    (fun v hv ↦ hcov_n <| mem_closedBall.2 <| hv.trans (ht_r''.trans (min_le_left _ _)))
  have ht_lt : t < max (2 * ε) r⁻¹ := max_lt_iff.2
    ⟨lt_max_of_lt_left (by linarith [hf.1]),
      lt_max_of_lt_right (inv_strictAnti₀ hr0 hr_lt)⟩
  exact (herronDist_le_of_isHerronAdmissible hadm).trans_lt ht_lt

private def optionNatStarDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => 3 + 1 / (n + 1 : ℝ)
  | some n, none => 3 + 1 / (n + 1 : ℝ)
  | some m, some n => if m = n then 0 else 6 + 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ)

@[instance_reducible]
private def optionNatStarMetric : MetricSpace (Option ℕ) where
  dist := optionNatStarDist
  dist_self
    | none => rfl
    | some _ => by simp [optionNatStarDist]
  dist_comm
    | none, none => rfl
    | none, some _ => rfl
    | some _, none => rfl
    | some m, some n => by
        by_cases hmn : m = n
        · subst hmn; simp [optionNatStarDist]
        · simp [optionNatStarDist, hmn, Ne.symm hmn, add_comm, add_left_comm]
  dist_triangle
    | none, none, r => by
        cases r with
        | none => simp [optionNatStarDist]
        | some n => simp [optionNatStarDist]
    | none, some m, none => by
        simp only [optionNatStarDist]; positivity
    | none, some m, some n => by
        simp only [optionNatStarDist]
        by_cases hmn : m = n
        · subst hmn; simp only [↓reduceIte]; linarith [show (0 : ℝ) ≤ 1 / (m + 1 : ℝ) by positivity]
        · simp only [hmn, ↓reduceIte]; linarith [show (0 : ℝ) ≤ 1 / (m + 1 : ℝ) by positivity]
    | some m, none, none => by simp [optionNatStarDist]
    | some m, none, some n => by
        simp only [optionNatStarDist]
        by_cases hmn : m = n
        · subst hmn; simp only [↓reduceIte]; positivity
        · simp only [hmn, ↓reduceIte]; linarith
    | some m, some k, none => by
        simp only [optionNatStarDist]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp only [hmk, ↓reduceIte]; linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
    | some m, some k, some n => by
        simp only [optionNatStarDist]
        by_cases hmn : m = n
        · subst hmn; simp only [↓reduceIte]
          by_cases hmk : m = k
          · subst hmk; simp
          · simp only [hmk, Ne.symm hmk, ↓reduceIte]; positivity
        · simp only [hmn, ↓reduceIte]
          by_cases hmk : m = k
          · subst hmk; simp [hmn]
          · by_cases hkn : k = n
            · subst hkn; simp [hmn]
            · simp only [hmk, hkn, ↓reduceIte]
              linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
  eq_of_dist_eq_zero := fun {p q} h ↦ match p, q, h with
    | none, none, _ => rfl
    | none, some n, h => by
        change 3 + 1 / (n + 1 : ℝ) = 0 at h
        exfalso; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    | some n, none, h => by
        change 3 + 1 / (n + 1 : ℝ) = 0 at h
        exfalso; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    | some m, some n, h => by
        simp only [optionNatStarDist] at h
        split_ifs at h with hmn
        · rw [hmn]
        · exfalso
          linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity,
            show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

/-- Sharpness counterexample showing that strict inequality in
`Metric.IsPointedRoughIsometry.herronDist_lt_of_properSpace` can fail for finite `R` when the target
`Y` is not proper: on `X = PUnit` and `Y = Option ℕ` with star distances `3 + 1 / (n + 1)` from
`none` to `some n` (and `6 + 1 / (m + 1) + 1 / (n + 1)` between distinct leaves), the constant map
`fun _ ↦ none` is a `(31 / 10, 1 / 10)`-rough isometry yet `herronDist` is not strictly less than
`max (2 * (1 / 10)) (31 / 10 - 1 / 10)⁻¹ = 1 / 3`. -/
theorem exists_isRoughIsometry_not_herronDist_lt :
    ∃ inst : MetricSpace (Option ℕ),
      (∀ n : ℕ, @dist (Option ℕ) inst.toDist none (some n) = 3 + 1 / (n + 1 : ℝ)) ∧
      (∀ m n : ℕ, @dist (Option ℕ) inst.toDist (some m) (some n) =
        if m = n then 0 else 6 + 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ)) ∧
      @IsPointedRoughIsometry PUnit (Option ℕ) _ inst.toPseudoMetricSpace
        (ENNReal.ofReal (31 / 10)) (1 / 10) PUnit.unit none (fun _ ↦ none) ∧
      ¬ @herronDist PUnit (Option ℕ) _ inst PUnit.unit none <
        max (2 * (1 / 10 : ℝ)) (ENNReal.ofReal (31 / 10) - ENNReal.ofReal (1 / 10))⁻¹.toReal := by
  let inst : MetricSpace (Option ℕ) := optionNatStarMetric
  have hd_none : ∀ n : ℕ, @dist (Option ℕ) inst.toDist none (some n) = 3 + 1 / (n + 1 : ℝ) :=
    fun _ ↦ rfl
  have hd_some : ∀ m n : ℕ, @dist (Option ℕ) inst.toDist (some m) (some n) =
      if m = n then 0 else 6 + 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := fun _ _ ↦ rfl
  have hsub : ENNReal.ofReal (31 / 10) - ENNReal.ofReal (1 / 10) = ENNReal.ofReal 3 := by
    rw [← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have hrough : @IsPointedRoughIsometry PUnit (Option ℕ) _ inst.toPseudoMetricSpace
      (ENNReal.ofReal (31 / 10)) (1 / 10) PUnit.unit none (fun _ ↦ none) := by
    refine ⟨by norm_num, ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num),
      by rw [@dist_self (Option ℕ) inst.toPseudoMetricSpace]; norm_num, fun y hy ↦ ?_,
      fun x _ y _ ↦ ?_⟩
    · rw [hsub, @extendedClosedBall_ofReal (Option ℕ) inst.toPseudoMetricSpace none 3 (by norm_num),
        @mem_closedBall (Option ℕ) inst.toPseudoMetricSpace] at hy
      cases y with
      | none =>
          exact ⟨none, ⟨PUnit.unit, self_mem_extendedClosedBall _ _, rfl⟩,
            by rw [@dist_self (Option ℕ) inst.toPseudoMetricSpace]; norm_num⟩
      | some n =>
          have h3 : 3 + 1 / (n + 1 : ℝ) ≤ 3 := by
            rwa [@dist_comm (Option ℕ) inst.toPseudoMetricSpace, hd_none] at hy
          exfalso; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    · rw [@dist_self PUnit, @dist_self (Option ℕ) inst.toPseudoMetricSpace]
      norm_num
  refine ⟨inst, hd_none, hd_some, hrough, fun hlt ↦ ?_⟩
  have hmax : max (2 * (1 / 10 : ℝ))
      (ENNReal.ofReal (31 / 10) - ENNReal.ofReal (1 / 10))⁻¹.toReal = 1 / 3 := by
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hmax] at hlt
  obtain ⟨t, ht_lt, h, ht0, -, hinr, hbase, -, hsubY⟩ :=
    @exists_isHerronAdmissible_of_herronDist_lt PUnit (Option ℕ) _ inst PUnit.unit none (1 / 3)
      hlt (by norm_num)
  have ht_inv : (3 : ℝ) < t⁻¹ := by
    rw [← one_div t, lt_one_div (by norm_num) ht0]; linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht_inv)
  have hball : Sum.inr (some n) ∈
      @closedBall (PUnit ⊕ Option ℕ) h.toPseudoMetricSpace (.inr none) t⁻¹ := by
    rw [@mem_closedBall (PUnit ⊕ Option ℕ) h.toPseudoMetricSpace,
      @Isometry.dist_eq (Option ℕ) (PUnit ⊕ Option ℕ) _ h.toPseudoMetricSpace Sum.inr hinr,
      @dist_comm (Option ℕ) inst.toPseudoMetricSpace, hd_none]
    linarith
  obtain ⟨_, ⟨u, rfl⟩, hdu⟩ := hsubY hball
  cases u
  have htri := @dist_triangle (PUnit ⊕ Option ℕ) h.toPseudoMetricSpace
    (.inr (some n)) (.inl PUnit.unit) (.inr none)
  have hdn : @dist (PUnit ⊕ Option ℕ) h.toDist (.inr (some n)) (.inr none) =
      3 + 1 / (n + 1 : ℝ) := by
    rw [@Isometry.dist_eq (Option ℕ) (PUnit ⊕ Option ℕ) _ h.toPseudoMetricSpace Sum.inr hinr,
      @dist_comm (Option ℕ) inst.toPseudoMetricSpace, hd_none]
  linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

/-- Positive non-vacuity witness on `(ℝ, 0)` vs `(ℝ, 1 / 20)`: the identity map is a pointed
`(∞, 1 / 20)`-rough isometry and a pointed `(4, 1 / 20)`-rough isometry despite shifting the
basepoint, and `herronDist (0 : ℝ) (1 / 20 : ℝ) = 0 < 2 * (1 / 20)`. -/
theorem isRoughIsometry_real_zero_one_twenty :
    IsPointedRoughIsometry ⊤ (1 / 20) (0 : ℝ) (1 / 20 : ℝ) id ∧
      IsPointedRoughIsometry (ENNReal.ofReal 4) (1 / 20) (0 : ℝ) (1 / 20 : ℝ) id ∧
      herronDist (0 : ℝ) (1 / 20 : ℝ) < 2 * (1 / 20) ∧
      herronDist (0 : ℝ) (1 / 20 : ℝ) = 0 := by
  have htop : IsPointedRoughIsometry ⊤ (1 / 20) (0 : ℝ) (1 / 20 : ℝ) id :=
    ⟨by norm_num, ENNReal.ofReal_lt_top, by norm_num [Real.dist_eq],
      fun y _ ↦ ⟨y, ⟨y, by simp, rfl⟩, by norm_num⟩,
      fun x _ y _ ↦ by norm_num⟩
  have hfin : IsPointedRoughIsometry (ENNReal.ofReal 4) (1 / 20) (0 : ℝ) (1 / 20 : ℝ) id := by
    refine ⟨by norm_num, ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num),
      by norm_num [Real.dist_eq], fun y hy ↦ ?_, fun x _ y _ ↦ by norm_num⟩
    rw [← ENNReal.ofReal_sub _ (by norm_num), extendedClosedBall_ofReal _ (by norm_num),
      mem_closedBall, Real.dist_eq] at hy
    refine ⟨y, ⟨y, ?_, rfl⟩, by norm_num⟩
    rw [extendedClosedBall_ofReal _ (by norm_num), mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [abs_le.1 hy]
  have hzero : herronDist (0 : ℝ) (1 / 20 : ℝ) = 0 :=
    le_antisymm ((herronDist_le_pointedGHDist _ _).trans_eq
      (pointedGHDist_real_zero_eq_zero (1 / 20))) (herronDist_nonneg _ _)
  exact ⟨htop, hfin, htop.herronDist_lt_of_top, hzero⟩

end RoughIsometry

end Metric
