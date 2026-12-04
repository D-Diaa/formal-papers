module

public import PaperLib.FieldTheory.OrderedField.EuclideanField.Basic
public import PaperLib.Geometry.Euclidean.CompassConstructible
public import PaperLib.Geometry.Euclidean.CompassConstructibleTower
public import PaperLib.Geometry.Euclidean.RulerCompass.Basic
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic

/-!
# Constructible Planar Points, the Euclidean Field of Constructible Reals, and Regular Polygons

This module develops the finite-step planar ruler-and-compass calculus from the standard two-point
base `{(0, 0), (1, 0)}` in `EuclideanSpace ℝ (Fin 2)`, bridges it with
`EuclideanGeometry.IsConstructiblePoint`, `EuclideanGeometry.IsConstructibleReal`, and
`EuclideanGeometry.constructibleReals` from `CompassConstructible`, equips `constructibleReals`
with `PaperLib.Field.IsEuclideanField`, and derives the cosine criterion for regular polygons:

* **Sequential state composition and distinct-center circles**: monotonicity of construction curves,
  sequential concatenation of `IsConstructibleState` and `ConstructibleWithinSteps` derivations,
  and distinctness of positive-radius compass circles with distinct centers.
* **Base points, finite-step equivalence, and intersection primitives**:
  `EuclideanGeometry.basePoints`, `EuclideanGeometry.basePoints_eq_pair`,
  `EuclideanGeometry.IsConstructiblePointSet`, the equivalence
  `EuclideanGeometry.exists_constructibleWithinSteps_iff_isConstructiblePoint` linking
  `ConstructibleWithinSteps` to `CompassConstructible.IsConstructiblePoint`, closure under subsets
  and finite sets, line/circle intersection combinators, and explicit perpendicular bisectors.
* **Constructible real API and quadratic closure**: coordinate characterization for `planarPoint`,
  dot-notation closure API on `IsConstructibleReal` (including totalized `Real.sqrt`), the
  `PaperLib.Field.IsEuclideanField` instance
  `EuclideanGeometry.instIsEuclideanFieldConstructibleReals` on
  `EuclideanGeometry.constructibleReals`, and closure under real roots of quadratic equations.
* **Regular polygon constructibility via the cosine criterion**: equivalence between
  constructibility of `Polygon.regular n c r θ₀` (`3 ≤ n`, `r ≠ 0`) and constructibility of
  `Real.cos (2 * Real.pi / n)` (and `2 * Real.cos (2 * Real.pi / n)`), half-angle doubling,
  concrete witnesses for `n = 3, 4, 5, 6`, and exact optimal step count `2` for `(2, 0)`.

## Main declarations

* `EuclideanGeometry.IsConstructionCurve.mono`, `EuclideanGeometry.IsConstructibleState.append`,
  `EuclideanGeometry.ConstructibleWithinSteps.subset`,
  `EuclideanGeometry.ConstructibleWithinSteps.mono_init`,
  `EuclideanGeometry.ConstructibleWithinSteps.trans`,
  `EuclideanGeometry.ConstructibleWithinSteps.union`,
  `EuclideanGeometry.constructibleWithinSteps_empty_one_iff`,
  `EuclideanGeometry.compassCircle_ne_of_center_ne`.
* `EuclideanGeometry.basePoints`, `EuclideanGeometry.basePoints_eq_pair`,
  `EuclideanGeometry.IsConstructiblePointSet`,
  `EuclideanGeometry.exists_constructibleWithinSteps_iff_isConstructiblePoint`,
  `EuclideanGeometry.isConstructiblePointSet_iff_of_finite`,
  `EuclideanGeometry.isConstructiblePointSet_range_iff`,
  `EuclideanGeometry.exists_perpBisector_constructible`.
* `EuclideanGeometry.isConstructiblePoint_planarPoint_iff`,
  `EuclideanGeometry.IsConstructibleReal.sqrt`,
  `EuclideanGeometry.instIsEuclideanFieldConstructibleReals`,
  `EuclideanGeometry.IsConstructibleReal.of_quadratic_eq_zero`,
  `EuclideanGeometry.IsConstructibleReal.of_add_and_mul`.
* `EuclideanGeometry.isConstructibleReal_sin_iff_cos`,
  `EuclideanGeometry.isConstructiblePointSet_regular_of_cos`,
  `EuclideanGeometry.isConstructibleReal_cos_of_regular`,
  `EuclideanGeometry.isConstructiblePointSet_regular_iff`,
  `EuclideanGeometry.isConstructiblePointSet_regular_unit_iff`,
  `EuclideanGeometry.isConstructiblePointSet_regular_unit_iff_two_mul_cos`,
  `EuclideanGeometry.optimalConstructionSteps_planarPoint_two`.
-/

public section

namespace EuclideanGeometry

open Metric Set

/-! ### Sequential composition of constructible states and distinct-center circles -/

section StateComposition

/-- Enlarging the available point set preserves admissibility of construction curves. -/
theorem IsConstructionCurve.mono {S₁ S₂ C : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂)
    (hC : IsConstructionCurve S₁ C) : IsConstructionCurve S₂ C := by
  rw [isConstructionCurve_iff] at hC ⊢
  rcases hC with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨c, hc, p, hp, hcp, rfl⟩
  · exact Or.inl ⟨p, hsub hp, q, hsub hq, hpq, rfl⟩
  · exact Or.inr ⟨c, hsub hc, p, hsub hp, hcp, rfl⟩

/-- Sequential concatenation of ruler-and-compass derivations: if `(P₁, 𝒞₁)` is reachable in `k₁`
steps from `(G₁, P₀)` and `(Q₂, 𝒟₂)` is reachable in `k₂` steps from `(G₂, Q₀)` with
`G₂ ⊆ G₁ ∪ 𝒞₁` and `Q₀ ⊆ P₁`, then some `(P₃, 𝒞₃)` reachable in `k₁ + k₂` steps from `(G₁, P₀)`
contains both `P₁ ∪ Q₂` and `𝒞₁ ∪ 𝒟₂`. -/
theorem IsConstructibleState.append {G₁ G₂ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ Q₀ P₁ Q₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞₁ 𝒟₂ : Set (Set (EuclideanSpace ℝ (Fin 2)))} {k₁ k₂ : ℕ}
    (h₁ : IsConstructibleState G₁ P₀ k₁ P₁ 𝒞₁) (h₂ : IsConstructibleState G₂ Q₀ k₂ Q₂ 𝒟₂)
    (hG : G₂ ⊆ G₁ ∪ 𝒞₁) (hQ : Q₀ ⊆ P₁) :
    ∃ P₃ 𝒞₃, IsConstructibleState G₁ P₀ (k₁ + k₂) P₃ 𝒞₃ ∧
      P₁ ∪ Q₂ ⊆ P₃ ∧ 𝒞₁ ∪ 𝒟₂ ⊆ 𝒞₃ := by
  induction h₂ with
  | base => exact ⟨P₁, 𝒞₁, h₁, Set.union_subset Subset.rfl hQ, by simp⟩
  | @step m Qm 𝒟m C _ hC ih =>
    obtain ⟨P₃, 𝒞₃, hstate₃, hsubP, hsubC⟩ := ih
    have hC' : IsConstructionCurve P₃ C := hC.mono (subset_union_right.trans hsubP)
    have hstep : IsConstructibleState G₁ P₀ (k₁ + (m + 1))
        (P₃ ∪ {x | ∃ L ∈ G₁ ∪ 𝒞₃, L ≠ C ∧ x ∈ C ∩ L}) (insert C 𝒞₃) := by
      simpa [Nat.add_assoc] using IsConstructibleState.step hstate₃ hC'
    refine ⟨_, _, hstep, fun x hx ↦ ?_, fun L hL ↦ ?_⟩
    · rcases hx with hx₁ | hx₂ | ⟨L, hL, hLC, hxCL⟩
      · exact Or.inl (hsubP (Or.inl hx₁))
      · exact Or.inl (hsubP (Or.inr hx₂))
      · refine Or.inr ⟨L, ?_, hLC, hxCL⟩
        rcases hL with hLG | hLD
        · exact (hG hLG).elim Or.inl (fun hLC₁ ↦ Or.inr (hsubC (Or.inl hLC₁)))
        · exact Or.inr (hsubC (Or.inr hLD))
    · rcases hL with hLC₁ | hLD
      · exact Set.mem_insert_of_mem C (hsubC (Or.inl hLC₁))
      · rcases Set.mem_insert_iff.mp hLD with hLC | hLD'
        · rw [hLC]; exact Set.mem_insert C 𝒞₃
        · exact Set.mem_insert_of_mem C (hsubC (Or.inr hLD'))

/-- Monotonicity of `ConstructibleWithinSteps` under shrinking the target point set. -/
theorem ConstructibleWithinSteps.subset {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hsub : S₁ ⊆ S₂)
    (h : ConstructibleWithinSteps G P₀ k S₂) : ConstructibleWithinSteps G P₀ k S₁ := by
  rw [constructibleWithinSteps_iff] at h ⊢
  obtain ⟨m, hm, P, 𝒞, hstate, hS₂⟩ := h
  exact ⟨m, hm, P, 𝒞, hstate, hsub.trans hS₂⟩

/-- Monotonicity of `ConstructibleWithinSteps` under enlarging background curves and initial
points. -/
theorem ConstructibleWithinSteps.mono_init {G₁ G₂ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P₀' S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hG : G₁ ⊆ G₂) (hP : P₀ ⊆ P₀') (h : ConstructibleWithinSteps G₁ P₀ k S) :
    ConstructibleWithinSteps G₂ P₀' k S := by
  rw [constructibleWithinSteps_iff] at h ⊢
  obtain ⟨m, hm, P, 𝒞, hstate, hS⟩ := h
  obtain ⟨P₃, 𝒞₃, hstate₃, hsubP, _⟩ :=
    (IsConstructibleState.base (G := G₂) (P₀ := P₀')).append hstate (hG.trans subset_union_left) hP
  rw [Nat.zero_add] at hstate₃
  exact ⟨m, hm, P₃, 𝒞₃, hstate₃, hS.trans (subset_union_right.trans hsubP)⟩

/-- Sequential composition of step-bounded constructions: if `S₁` is constructible within `k₁`
steps from `(G, P₀)` and `S₂` is constructible within `k₂` steps from `(G, P₁)` where
`P₁ ⊆ P₀ ∪ S₁`, then `S₁ ∪ S₂` is constructible within `k₁ + k₂` steps from `(G, P₀)`. -/
theorem ConstructibleWithinSteps.trans {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P₁ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    (h₁ : ConstructibleWithinSteps G P₀ k₁ S₁) (hsub : P₁ ⊆ P₀ ∪ S₁)
    (h₂ : ConstructibleWithinSteps G P₁ k₂ S₂) :
    ConstructibleWithinSteps G P₀ (k₁ + k₂) (S₁ ∪ S₂) := by
  rw [constructibleWithinSteps_iff] at h₁ h₂ ⊢
  obtain ⟨m₁, hm₁, Q₁, 𝒞₁, hstate₁, hS₁⟩ := h₁
  obtain ⟨m₂, hm₂, Q₂, 𝒟₂, hstate₂, hS₂⟩ := h₂
  have hP₁_sub : P₁ ⊆ Q₁ := hsub.trans (Set.union_subset hstate₁.base_subset hS₁)
  obtain ⟨Q₃, 𝒞₃, hstate₃, hsubQ, _⟩ := hstate₁.append hstate₂ subset_union_left hP₁_sub
  exact ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Q₃, 𝒞₃, hstate₃,
    (Set.union_subset_union hS₁ hS₂).trans hsubQ⟩

/-- Union of two step-bounded target sets from the same `(G, P₀)` within `k₁ + k₂` steps. -/
theorem ConstructibleWithinSteps.union {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    (h₁ : ConstructibleWithinSteps G P₀ k₁ S₁) (h₂ : ConstructibleWithinSteps G P₀ k₂ S₂) :
    ConstructibleWithinSteps G P₀ (k₁ + k₂) (S₁ ∪ S₂) :=
  h₁.trans subset_union_left h₂

/-- With no background curves (`G = ∅`), `1` ruler-and-compass step cannot create any intersection
points, so constructibility within `1` step reduces to `S ⊆ P₀`. -/
theorem constructibleWithinSteps_empty_one_iff {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} :
    ConstructibleWithinSteps ∅ P₀ 1 S ↔ S ⊆ P₀ := by
  rw [constructibleWithinSteps_one_iff]
  refine ⟨?_, Or.inl⟩
  rintro (hsub | ⟨C, -, hsub⟩)
  · exact hsub
  · exact fun x hx ↦ (hsub hx).elim id fun ⟨L, hL, _⟩ ↦ False.elim (Set.notMem_empty L hL)

/-- Two compass circles with distinct centers, the first having positive radius (`c₁ ≠ p₁`), are
distinct subsets of `EuclideanSpace ℝ (Fin 2)`. -/
theorem compassCircle_ne_of_center_ne {c₁ p₁ c₂ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hc : c₁ ≠ c₂) (h₁ : c₁ ≠ p₁) : compassCircle c₁ p₁ ≠ compassCircle c₂ p₂ := by
  intro heq
  set v : EuclideanSpace ℝ (Fin 2) := c₁ - c₂
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  have hR_pos : 0 < dist c₁ p₁ := dist_pos.mpr h₁
  set t : ℝ := dist c₁ p₁ / ‖v‖
  have ht_pos : 0 < t := div_pos hR_pos hv_pos
  have htv : t * ‖v‖ = dist c₁ p₁ := div_mul_cancel₀ _ hv_pos.ne'
  let xp : EuclideanSpace ℝ (Fin 2) := c₁ + t • v
  let xm : EuclideanSpace ℝ (Fin 2) := c₁ - t • v
  have hxp_mem : xp ∈ compassCircle c₁ p₁ := by
    rw [mem_compassCircle_iff, dist_eq_norm]
    change ‖c₁ + t • v - c₁‖ = dist c₁ p₁
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, htv]
  have hxm_mem : xm ∈ compassCircle c₁ p₁ := by
    rw [mem_compassCircle_iff, dist_eq_norm]
    change ‖c₁ - t • v - c₁‖ = dist c₁ p₁
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, htv]
  have hxp_c₂ : dist xp c₂ = dist c₂ p₂ := mem_compassCircle_iff.mp (heq ▸ hxp_mem)
  have hxm_c₂ : dist xm c₂ = dist c₂ p₂ := mem_compassCircle_iff.mp (heq ▸ hxm_mem)
  have hsq : dist xp c₂ ^ 2 = dist xm c₂ ^ 2 := by rw [hxp_c₂, hxm_c₂]
  have hvp : xp - c₂ = (1 + t) • v := by dsimp [xp, v]; module
  have hvm : xm - c₂ = (1 - t) • v := by dsimp [xm, v]; module
  rw [dist_eq_norm, dist_eq_norm, hvp, hvm, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  have hprod : 4 * t * ‖v‖ ^ 2 = 0 := by linear_combination hsq
  have : 0 < 4 * t * ‖v‖ ^ 2 := by positivity
  linarith

end StateComposition

/-! ### Base points, step-bounded point sets, and finite-step equivalence -/

section ConstructiblePoints

/-- The standard initial set `{(0, 0), (1, 0)}` in `EuclideanSpace ℝ (Fin 2)`. -/
def basePoints : Set (EuclideanSpace ℝ (Fin 2)) := {planarPoint 0 0, planarPoint 1 0}

/-- Definitional unfolding of `EuclideanGeometry.basePoints`. -/
lemma basePoints_def : basePoints = {planarPoint 0 0, planarPoint 1 0} := by rfl

/-- `EuclideanGeometry.basePoints` coincides with `{0, WithLp.toLp 2 ![1, 0]}`. -/
lemma basePoints_eq_pair :
    basePoints = ({0, WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : planarPoint 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  have h1 : planarPoint 1 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := planarPoint_def 1 0
  rw [basePoints_def, h0, h1]

/-- Membership characterization for `EuclideanGeometry.basePoints`. -/
@[simp, grind =] lemma mem_basePoints_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ basePoints ↔ p = planarPoint 0 0 ∨ p = planarPoint 1 0 := by simp [basePoints]

/-- The origin `(0, 0)` belongs to `EuclideanGeometry.basePoints`. -/
lemma origin_mem_basePoints : planarPoint 0 0 ∈ basePoints := by simp [basePoints]

/-- The zero vector `0 : EuclideanSpace ℝ (Fin 2)` belongs to `EuclideanGeometry.basePoints`. -/
lemma zero_mem_basePoints : (0 : EuclideanSpace ℝ (Fin 2)) ∈ basePoints := by
  rw [basePoints_eq_pair]; simp

/-- The unit x-axis point `(1, 0)` belongs to `EuclideanGeometry.basePoints`. -/
lemma unitX_mem_basePoints : planarPoint 1 0 ∈ basePoints := by simp [basePoints]

/-- Finiteness of `EuclideanGeometry.basePoints`. -/
lemma finite_basePoints : basePoints.Finite := by exact (Set.finite_singleton _).insert _

/-- A subset `S ⊆ ℝ²` is constructible from `(∅, basePoints)` in finitely many steps. -/
def IsConstructiblePointSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ k, ConstructibleWithinSteps ∅ basePoints k S

/-- Definitional unfolding of `EuclideanGeometry.IsConstructiblePointSet`. -/
lemma isConstructiblePointSet_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConstructiblePointSet S ↔ ∃ k, ConstructibleWithinSteps ∅ basePoints k S := by rfl

/-- Characterization of `EuclideanGeometry.IsConstructiblePointSet`. -/
@[grind =] lemma isConstructiblePointSet_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConstructiblePointSet S ↔ ∃ k, ConstructibleWithinSteps ∅ basePoints k S := by rfl

/-- The empty set is a constructible point set (`0` steps). -/
@[simp] theorem isConstructiblePointSet_empty : IsConstructiblePointSet ∅ := by
  exact ⟨0, constructibleWithinSteps_zero_iff.mpr (Set.empty_subset _)⟩

/-- The initial configuration `basePoints` is a constructible point set (`0` steps). -/
theorem isConstructiblePointSet_basePoints : IsConstructiblePointSet basePoints := by
  exact ⟨0, constructibleWithinSteps_zero_iff.mpr Subset.rfl⟩

/-- Constructible point sets are closed under taking subsets. -/
theorem IsConstructiblePointSet.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂)
    (h : IsConstructiblePointSet S₂) : IsConstructiblePointSet S₁ := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, hk.subset hsub⟩

/-- Constructible point sets are closed under binary union. -/
theorem IsConstructiblePointSet.union {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsConstructiblePointSet S₁) (h₂ : IsConstructiblePointSet S₂) :
    IsConstructiblePointSet (S₁ ∪ S₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂; exact ⟨k₁ + k₂, hk₁.union hk₂⟩

private lemma isConstructiblePointSet_singleton_of_mem_inter
    {A C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
    (hA : IsConstructiblePointSet A) (hC₁ : IsConstructionCurve A C₁)
    (hC₂ : IsConstructionCurve A C₂) (hne : C₁ ≠ C₂) (hz₁ : z ∈ C₁) (hz₂ : z ∈ C₂) :
    IsConstructiblePointSet {z} := by
  obtain ⟨k, hk⟩ := hA
  have htwo : ConstructibleWithinSteps ∅ A 2 {z} := by
    rw [constructibleWithinSteps_two_iff]
    refine Or.inr (Or.inr ⟨C₁, C₂, hC₁, hC₂.mono subset_union_left,
      Set.singleton_subset_iff.mpr ?_⟩)
    exact Set.mem_union_right _
      ⟨C₁, Set.mem_union_right _ (Set.mem_singleton C₁), hne, ⟨hz₂, hz₁⟩⟩
  exact ⟨k + 2, (hk.trans subset_union_right htwo).subset subset_union_right⟩

private lemma isConstructiblePoint_of_isConstructibleState {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState ∅ basePoints m P 𝒞) :
    (∀ q ∈ P, IsConstructiblePoint q) ∧
      (∀ C ∈ 𝒞,
        (∃ a b, a ≠ b ∧ IsConstructiblePoint a ∧ IsConstructiblePoint b ∧
          C = rulerLine a b) ∨
        (∃ c r, c ≠ r ∧ IsConstructiblePoint c ∧ IsConstructiblePoint r ∧
          C = compassCircle c r)) := by
  induction h with
  | base =>
    refine ⟨fun q hq ↦ ?_, fun C hC ↦ False.elim (Set.notMem_empty C hC)⟩
    rw [basePoints_eq_pair] at hq
    exact .mem hq
  | @step m Pm 𝒞m C hstate hC ih =>
    rcases ih with ⟨ihP, ihC⟩
    have hC_desc :
        (∃ a b, a ≠ b ∧ IsConstructiblePoint a ∧ IsConstructiblePoint b ∧
          C = rulerLine a b) ∨
        (∃ c r, c ≠ r ∧ IsConstructiblePoint c ∧ IsConstructiblePoint r ∧
          C = compassCircle c r) := by
      rw [isConstructionCurve_iff] at hC
      rcases hC with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨c, hc, r, hr, hcr, rfl⟩
      · exact Or.inl ⟨a, b, hab, ihP a ha, ihP b hb, rfl⟩
      · exact Or.inr ⟨c, r, hcr, ihP c hc, ihP r hr, rfl⟩
    refine ⟨fun q hq ↦ ?_, fun L hL ↦ ?_⟩
    · rcases hq with hqP | ⟨L, hL, hLC, hqC, hqL⟩
      · exact ihP q hqP
      · have hL𝒞 : L ∈ 𝒞m := by simpa using hL
        rcases hC_desc with ⟨a, b, hab, ha, hb, rfl⟩ | ⟨c₁, r₁, hc₁r₁, hc₁, hr₁, rfl⟩ <;>
        rcases ihC L hL𝒞 with ⟨c, d, hcd, hc, hd, rfl⟩ | ⟨c₂, r₂, hc₂r₂, hc₂, hr₂, rfl⟩
        · have hspan : affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d} := by
            simpa [rulerLine_def] using hLC.symm
          rw [rulerLine_def] at hqC hqL
          exact .line_line ha hb hc hd hab hcd hspan hqC hqL
        · rw [rulerLine_def] at hqC; rw [compassCircle_def] at hqL
          exact .line_circle ha hb hc₂ hr₂ hab hqC hqL
        · rw [compassCircle_def] at hqC; rw [rulerLine_def] at hqL
          exact .line_circle hc hd hc₁ hr₁ hcd hqL hqC
        · have hne : c₁ ≠ c₂ := by
            intro heq
            subst heq
            have hd₁ : dist q c₁ = dist c₁ r₁ := mem_compassCircle_iff.mp hqC
            have hd₂ : dist q c₁ = dist c₁ r₂ := mem_compassCircle_iff.mp hqL
            apply hLC
            simp only [compassCircle_def, ← hd₁, ← hd₂]
          rw [compassCircle_def] at hqC hqL
          exact .circle_circle hc₁ hr₁ hc₂ hr₂ hne hqC hqL
    · rcases Set.mem_insert_iff.mp hL with rfl | hL𝒞
      · exact hC_desc
      · exact ihC L hL𝒞

private lemma isConstructiblePointSet_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePointSet {a}) (hb : IsConstructiblePointSet {b})
    (hc : IsConstructiblePointSet {c}) (hd : IsConstructiblePointSet {d}) :
    IsConstructiblePointSet ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hu : ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) =
      ({a} ∪ {b}) ∪ ({c} ∪ {d}) := by ext x; simp; tauto
  rw [hu]; exact (ha.union hb).union (hc.union hd)

private lemma isConstructiblePointSet_singleton_of_isConstructiblePoint
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsConstructiblePoint p) :
    IsConstructiblePointSet {p} := by
  induction hp with
  | mem hq =>
    rw [← basePoints_eq_pair] at hq
    exact ⟨0, constructibleWithinSteps_zero_iff.mpr (Set.singleton_subset_iff.mpr hq)⟩
  | @line_line a b c d q _ _ _ _ hab hcd hspan hq1 hq2 iha ihb ihc ihd =>
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {a, b, c, d}
    have hA : IsConstructiblePointSet A := isConstructiblePointSet_four iha ihb ihc ihd
    have hne : rulerLine a b ≠ rulerLine c d := by simpa [rulerLine_def] using hspan
    refine isConstructiblePointSet_singleton_of_mem_inter hA ?_ ?_ hne
      (by rwa [rulerLine_def]) (by rwa [rulerLine_def])
    · exact isConstructionCurve_iff.mpr (Or.inl ⟨a, by simp [A], b, by simp [A], hab, rfl⟩)
    · exact isConstructionCurve_iff.mpr (Or.inl ⟨c, by simp [A], d, by simp [A], hcd, rfl⟩)
  | @line_circle a b c r q _ _ _ _ hab hq1 hq2 iha ihb ihc ihr =>
    by_cases hcr : c = r
    · subst hcr
      rw [Metric.mem_sphere, dist_self, dist_eq_zero] at hq2
      rwa [hq2]
    · let A : Set (EuclideanSpace ℝ (Fin 2)) := {a, b, c, r}
      have hA : IsConstructiblePointSet A := isConstructiblePointSet_four iha ihb ihc ihr
      refine isConstructiblePointSet_singleton_of_mem_inter hA ?_ ?_
        (rulerLine_ne_compassCircle hab) (by rwa [rulerLine_def]) (by rwa [compassCircle_def])
      · exact isConstructionCurve_iff.mpr (Or.inl ⟨a, by simp [A], b, by simp [A], hab, rfl⟩)
      · exact isConstructionCurve_iff.mpr (Or.inr ⟨c, by simp [A], r, by simp [A], hcr, rfl⟩)
  | @circle_circle c₁ r₁ c₂ r₂ q _ _ _ _ hc₁₂ hq1 hq2 ihc₁ ihr₁ ihc₂ ihr₂ =>
    by_cases h₁ : c₁ = r₁
    · subst h₁
      rw [Metric.mem_sphere, dist_self, dist_eq_zero] at hq1
      rwa [hq1]
    · by_cases h₂ : c₂ = r₂
      · subst h₂
        rw [Metric.mem_sphere, dist_self, dist_eq_zero] at hq2
        rwa [hq2]
      · let A : Set (EuclideanSpace ℝ (Fin 2)) := {c₁, r₁, c₂, r₂}
        have hA : IsConstructiblePointSet A :=
          isConstructiblePointSet_four ihc₁ ihr₁ ihc₂ ihr₂
        refine isConstructiblePointSet_singleton_of_mem_inter hA ?_ ?_
          (compassCircle_ne_of_center_ne hc₁₂ h₁)
          (by rwa [compassCircle_def]) (by rwa [compassCircle_def])
        · exact isConstructionCurve_iff.mpr (Or.inr ⟨c₁, by simp [A], r₁, by simp [A], h₁, rfl⟩)
        · exact isConstructionCurve_iff.mpr (Or.inr ⟨c₂, by simp [A], r₂, by simp [A], h₂, rfl⟩)

/-- Finite-step constructibility from `(∅, basePoints)` in `RulerCompass.Basic` is equivalent to
`IsConstructiblePoint` in `CompassConstructible`. -/
theorem exists_constructibleWithinSteps_iff_isConstructiblePoint
    {p : EuclideanSpace ℝ (Fin 2)} :
    (∃ k, ConstructibleWithinSteps ∅ basePoints k {p}) ↔ IsConstructiblePoint p := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hp ↦ isConstructiblePointSet_singleton_of_isConstructiblePoint hp⟩
  rw [constructibleWithinSteps_iff] at hk
  obtain ⟨m, _, P, 𝒞, hstate, hsub⟩ := hk
  exact (isConstructiblePoint_of_isConstructibleState hstate).1 p (hsub (Set.mem_singleton p))

/-- A singleton `{p}` is a constructible point set iff `p` is a constructible point. -/
@[simp, grind =] theorem isConstructiblePointSet_singleton_iff {p : EuclideanSpace ℝ (Fin 2)} :
    IsConstructiblePointSet {p} ↔ IsConstructiblePoint p :=
  exists_constructibleWithinSteps_iff_isConstructiblePoint

/-- Every element of a constructible point set is a constructible point. -/
theorem IsConstructiblePointSet.isConstructiblePoint {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hS : IsConstructiblePointSet S) (hp : p ∈ S) :
    IsConstructiblePoint p :=
  isConstructiblePointSet_singleton_iff.mp (hS.subset (Set.singleton_subset_iff.mpr hp))

/-- Adjoining a constructible point to a constructible point set yields a constructible set. -/
theorem IsConstructiblePointSet.insert {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsConstructiblePoint p)
    (hS : IsConstructiblePointSet S) : IsConstructiblePointSet (insert p S) := by
  rw [← Set.singleton_union]; exact (isConstructiblePointSet_singleton_iff.mpr hp).union hS

/-- Characterization of `IsConstructiblePointSet (insert p S)`. -/
@[simp] theorem isConstructiblePointSet_insert_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsConstructiblePointSet (insert p S) ↔ IsConstructiblePoint p ∧ IsConstructiblePointSet S :=
  ⟨fun h ↦ ⟨h.isConstructiblePoint (Set.mem_insert p S), h.subset (Set.subset_insert p S)⟩,
    fun ⟨hp, hS⟩ ↦ hS.insert hp⟩

/-- A finite subset `S ⊆ ℝ²` is constructible iff every `p ∈ S` is a constructible point. -/
theorem isConstructiblePointSet_iff_of_finite {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S.Finite) : IsConstructiblePointSet S ↔ ∀ p ∈ S, IsConstructiblePoint p := by
  refine ⟨fun hS p hp ↦ hS.isConstructiblePoint hp, ?_⟩
  induction S, hfin using Set.Finite.induction_on with
  | empty => exact fun _ ↦ isConstructiblePointSet_empty
  | @insert a s _ _ ih =>
    exact fun hall ↦ (ih fun p hp ↦ hall p (Set.mem_insert_of_mem a hp)).insert
      (hall a (Set.mem_insert a s))

/-- The range of `f : ι → ℝ²` (`Finite ι`) is constructible iff every `f i` is constructible. -/
theorem isConstructiblePointSet_range_iff {ι : Type*} [Finite ι]
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    IsConstructiblePointSet (Set.range f) ↔ ∀ i, IsConstructiblePoint (f i) := by
  rw [isConstructiblePointSet_iff_of_finite (Set.finite_range f)]; simp

/-- The origin `planarPoint 0 0` is constructible. -/
theorem isConstructiblePoint_origin : IsConstructiblePoint (planarPoint 0 0) :=
  isConstructiblePointSet_basePoints.isConstructiblePoint origin_mem_basePoints

/-- The unit x-axis point `planarPoint 1 0` is constructible. -/
theorem isConstructiblePoint_unitX : IsConstructiblePoint (planarPoint 1 0) :=
  isConstructiblePointSet_basePoints.isConstructiblePoint unitX_mem_basePoints

/-- The unit y-axis point `planarPoint 0 1` is constructible. -/
theorem isConstructiblePoint_unitY : IsConstructiblePoint (planarPoint 0 1) := by
  rw [planarPoint_def]; exact isConstructiblePoint_e1

/-- Any point `z ∈ C₁ ∩ C₂` on distinct admissible curves from a constructible set is
constructible. -/
theorem IsConstructiblePoint.of_mem_inter {A C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hA : IsConstructiblePointSet A)
    (hC₁ : IsConstructionCurve A C₁) (hC₂ : IsConstructionCurve A C₂)
    (hne : C₁ ≠ C₂) (hz₁ : z ∈ C₁) (hz₂ : z ∈ C₂) : IsConstructiblePoint z :=
  isConstructiblePointSet_singleton_iff.mp
    (isConstructiblePointSet_singleton_of_mem_inter hA hC₁ hC₂ hne hz₁ hz₂)

/-- Intersection of two distinct ruler lines through constructible points is constructible. -/
theorem IsConstructiblePoint.of_mem_rulerLine_inter_rulerLine
    {p₁ q₁ p₂ q₂ z : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : IsConstructiblePoint p₁) (hq₁ : IsConstructiblePoint q₁)
    (hp₂ : IsConstructiblePoint p₂) (hq₂ : IsConstructiblePoint q₂)
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂)
    (hz₁ : z ∈ rulerLine p₁ q₁) (hz₂ : z ∈ rulerLine p₂ q₂) : IsConstructiblePoint z := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p₁, q₁, p₂, q₂}
  exact IsConstructiblePoint.of_mem_inter (A := A) (by simp [A, hp₁, hq₁, hp₂, hq₂])
    (isConstructionCurve_iff.mpr (Or.inl ⟨p₁, by simp [A], q₁, by simp [A], h₁, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inl ⟨p₂, by simp [A], q₂, by simp [A], h₂, rfl⟩)) hne hz₁ hz₂

/-- Intersection of a ruler line and a compass circle from constructible points is constructible. -/
theorem IsConstructiblePoint.of_mem_rulerLine_inter_compassCircle
    {p q c r z : EuclideanSpace ℝ (Fin 2)}
    (hp : IsConstructiblePoint p) (hq : IsConstructiblePoint q)
    (hc : IsConstructiblePoint c) (hr : IsConstructiblePoint r) (hpq : p ≠ q) (hcr : c ≠ r)
    (hz₁ : z ∈ rulerLine p q) (hz₂ : z ∈ compassCircle c r) : IsConstructiblePoint z := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p, q, c, r}
  exact IsConstructiblePoint.of_mem_inter (A := A) (by simp [A, hp, hq, hc, hr])
    (isConstructionCurve_iff.mpr (Or.inl ⟨p, by simp [A], q, by simp [A], hpq, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inr ⟨c, by simp [A], r, by simp [A], hcr, rfl⟩))
    (rulerLine_ne_compassCircle hpq) hz₁ hz₂

/-- Intersection of two distinct compass circles from constructible points is constructible. -/
theorem IsConstructiblePoint.of_mem_compassCircle_inter_compassCircle
    {c₁ p₁ c₂ p₂ z : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : IsConstructiblePoint c₁) (hp₁ : IsConstructiblePoint p₁)
    (hc₂ : IsConstructiblePoint c₂) (hp₂ : IsConstructiblePoint p₂)
    (h₁ : c₁ ≠ p₁) (h₂ : c₂ ≠ p₂) (hne : compassCircle c₁ p₁ ≠ compassCircle c₂ p₂)
    (hz₁ : z ∈ compassCircle c₁ p₁) (hz₂ : z ∈ compassCircle c₂ p₂) : IsConstructiblePoint z := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {c₁, p₁, c₂, p₂}
  exact IsConstructiblePoint.of_mem_inter (A := A) (by simp [A, hc₁, hp₁, hc₂, hp₂])
    (isConstructionCurve_iff.mpr (Or.inr ⟨c₁, by simp [A], p₁, by simp [A], h₁, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inr ⟨c₂, by simp [A], p₂, by simp [A], h₂, rfl⟩)) hne hz₁ hz₂

/-- Explicit perpendicular-bisector construction: for any two distinct constructible points
`a ≠ b`, the intersection of `compassCircle a b` and `compassCircle b a` produces two distinct
constructible points `u ≠ v` whose `rulerLine u v` is `{z | dist z a ^ 2 = dist z b ^ 2}`. -/
theorem exists_perpBisector_constructible {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) (hb : IsConstructiblePoint b) (hab : a ≠ b) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      IsConstructiblePoint u ∧ IsConstructiblePoint v ∧ u ≠ v ∧
        ∀ z, z ∈ rulerLine u v ↔ dist z a ^ 2 = dist z b ^ 2 := by
  set s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : EuclideanSpace ℝ (Fin 2) :=
    planarPoint ((a 0 + b 0) / 2 - s / 2 * (b 1 - a 1)) ((a 1 + b 1) / 2 + s / 2 * (b 0 - a 0))
  let v : EuclideanSpace ℝ (Fin 2) :=
    planarPoint ((a 0 + b 0) / 2 + s / 2 * (b 1 - a 1)) ((a 1 + b 1) / 2 - s / 2 * (b 0 - a 0))
  have hc_ne : compassCircle a b ≠ compassCircle b a := compassCircle_ne_of_center_ne hab hab
  have hu : IsConstructiblePoint u := by
    refine IsConstructiblePoint.of_mem_compassCircle_inter_compassCircle ha hb hb ha hab hab.symm
      hc_ne ?_ ?_ <;>
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [u, planarPoint_apply_zero, planarPoint_apply_one]
      linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * hs_sq / 4
  have hv : IsConstructiblePoint v := by
    refine IsConstructiblePoint.of_mem_compassCircle_inter_compassCircle ha hb hb ha hab hab.symm
      hc_ne ?_ ?_ <;>
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [v, planarPoint_apply_zero, planarPoint_apply_one]
      linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * hs_sq / 4
  have huv : u ≠ v := by
    intro heq
    have h0 : u 0 = v 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    have h1 : u 1 = v 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    simp only [u, v, planarPoint_apply_zero, planarPoint_apply_one] at h0 h1
    have hb1 : b 1 - a 1 = 0 :=
      (mul_eq_zero.mp (show s * (b 1 - a 1) = 0 by linarith)).resolve_left hs_pos.ne'
    have hb0 : b 0 - a 0 = 0 :=
      (mul_eq_zero.mp (show s * (b 0 - a 0) = 0 by linarith)).resolve_left hs_pos.ne'
    apply hab; ext i; fin_cases i <;> dsimp <;> linarith
  refine ⟨u, v, hu, hv, huv, fun z ↦ ?_⟩
  rw [mem_rulerLine_iff_det huv, dist_sq_eq, dist_sq_eq]
  simp only [u, v, planarPoint_apply_zero, planarPoint_apply_one]
  refine ⟨fun hdet ↦ ?_, fun hdist ↦ by linear_combination -s / 2 * hdist⟩
  have hmul : s * ((z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2 -
      ((z 0 - b 0) ^ 2 + (z 1 - b 1) ^ 2)) = 0 := by linear_combination -2 * hdet
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs_pos.ne')

end ConstructiblePoints

/-! ### Constructible real dot-notation API, Euclidean field instance, and quadratics -/

section ConstructibleField

private lemma planarPoint_ne_of_fst_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    planarPoint x₁ y₁ ≠ planarPoint x₂ y₂ := fun heq ↦ h (planarPoint_inj.mp heq).1

private lemma origin_ne_unitX : planarPoint 0 0 ≠ planarPoint 1 0 :=
  planarPoint_ne_of_fst_ne zero_ne_one

private lemma mem_xAxis_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ rulerLine (planarPoint 0 0) (planarPoint 1 0) ↔ z 1 = 0 := by
  rw [mem_rulerLine_iff_det origin_ne_unitX]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero, mul_zero, mul_one]
  exact eq_comm

/-- Coordinate equivalence: `planarPoint x y` is constructible if and only if both `x` and `y` are
constructible real numbers. -/
@[simp, grind =] theorem isConstructiblePoint_planarPoint_iff {x y : ℝ} :
    IsConstructiblePoint (planarPoint x y) ↔ IsConstructibleReal x ∧ IsConstructibleReal y := by
  simpa [planarPoint_apply_zero, planarPoint_apply_one] using
    isConstructiblePoint_iff_coord (planarPoint x y)

/-- Constructible real numbers are closed under negation. -/
theorem IsConstructibleReal.neg {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal (-x) := isConstructibleReal_neg hx

/-- Negation preserves and reflects `IsConstructibleReal`. -/
@[simp] theorem isConstructibleReal_neg_iff {x : ℝ} :
    IsConstructibleReal (-x) ↔ IsConstructibleReal x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, fun h ↦ h.neg⟩

/-- Constructible real numbers are closed under addition. -/
theorem IsConstructibleReal.add {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x + y) := isConstructibleReal_add hx hy

/-- Constructible real numbers are closed under subtraction. -/
theorem IsConstructibleReal.sub {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x - y) := isConstructibleReal_sub hx hy

/-- Constructible real numbers are closed under multiplication. -/
theorem IsConstructibleReal.mul {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x * y) := isConstructibleReal_mul hx hy

private lemma IsConstructibleReal.two_mul {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal (2 * x) := (isConstructibleReal_natCast 2).mul hx

private lemma IsConstructibleReal.div_two {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal (x / 2) := isConstructibleReal_div hx (isConstructibleReal_natCast 2)

/-- Constructible real numbers are closed under multiplicative inversion (with `0⁻¹ = 0`). -/
theorem IsConstructibleReal.inv {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal x⁻¹ := isConstructibleReal_inv hx

/-- Multiplicative inversion preserves and reflects `IsConstructibleReal`. -/
@[simp] theorem isConstructibleReal_inv_iff {x : ℝ} :
    IsConstructibleReal x⁻¹ ↔ IsConstructibleReal x :=
  ⟨fun h ↦ inv_inv x ▸ h.inv, fun h ↦ h.inv⟩

/-- Constructible real numbers are closed under division (with `x / 0 = 0`). -/
theorem IsConstructibleReal.div {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x / y) := isConstructibleReal_div hx hy

/-- Constructible real numbers are closed under natural-number powers. -/
theorem IsConstructibleReal.pow {x : ℝ} (hx : IsConstructibleReal x) (n : ℕ) :
    IsConstructibleReal (x ^ n) := constructibleReals.pow_mem hx n

/-- Constructible real numbers are closed under integer powers. -/
theorem IsConstructibleReal.zpow {x : ℝ} (hx : IsConstructibleReal x) (n : ℤ) :
    IsConstructibleReal (x ^ n) := constructibleReals.zpow_mem hx n

/-- Constructible real numbers are closed under `Real.sqrt` (`Real.sqrt x = 0` for `x ≤ 0`). -/
theorem IsConstructibleReal.sqrt {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal (Real.sqrt x) := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [Real.sqrt_eq_zero_of_nonpos hx0]; exact isConstructibleReal_zero
  · exact isConstructibleReal_sqrt hx_pos.le hx

/-- Constructible real numbers are closed under absolute value. -/
theorem IsConstructibleReal.abs {x : ℝ} (hx : IsConstructibleReal x) : IsConstructibleReal |x| :=
  (abs_choice x).elim (fun h ↦ h.symm ▸ hx) (fun h ↦ h.symm ▸ hx.neg)

/-- Absolute value preserves and reflects `IsConstructibleReal`. -/
@[simp] theorem isConstructibleReal_abs_iff {x : ℝ} :
    IsConstructibleReal |x| ↔ IsConstructibleReal x :=
  ⟨fun h ↦ (abs_choice x).elim (fun heq ↦ heq ▸ h)
    (fun heq ↦ isConstructibleReal_neg_iff.mp (heq ▸ h)), fun h ↦ h.abs⟩

/-- Euclidean distance between any two constructible points is a constructible real number. -/
theorem IsConstructiblePoint.isConstructibleReal_dist {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsConstructiblePoint p) (hq : IsConstructiblePoint q) :
    IsConstructibleReal (dist p q) := by
  obtain ⟨hp0, hp1⟩ := (isConstructiblePoint_iff_coord p).mp hp
  obtain ⟨hq0, hq1⟩ := (isConstructiblePoint_iff_coord q).mp hq
  rw [show dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) by
    rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]]
  exact (((hp0.sub hq0).pow 2).add ((hp1.sub hq1).pow 2)).sqrt

/-- The carrier of `constructibleReals` is a Euclidean field (`PaperLib.Field.IsEuclideanField`). -/
instance instIsEuclideanFieldConstructibleReals :
    PaperLib.Field.IsEuclideanField constructibleReals :=
  PaperLib.Field.IsEuclideanField.of_linearOrderedField fun {x} hx ↦
    ⟨⟨Real.sqrt (x : ℝ), (mem_constructibleReals_iff.mp x.2).sqrt⟩,
      Subtype.ext (Real.mul_self_sqrt hx).symm⟩

/-- Every real root `x : ℝ` of `a * x ^ 2 + b * x + c = 0` (`a ≠ 0`) over `𝔼` lies in `𝔼`. -/
theorem IsConstructibleReal.of_quadratic_eq_zero {a b c x : ℝ} (ha : a ≠ 0)
    (ha_c : IsConstructibleReal a) (hb_c : IsConstructibleReal b)
    (hc_c : IsConstructibleReal c) (hroot : a * x ^ 2 + b * x + c = 0) :
    IsConstructibleReal x := by
  set d : ℝ := b ^ 2 - 4 * a * c
  have hsq : (2 * a * x + b) ^ 2 = d := by dsimp [d]; linear_combination 4 * a * hroot
  have hd_nn : 0 ≤ d := by rw [← hsq]; exact sq_nonneg _
  have hd_c : IsConstructibleReal d :=
    (hb_c.pow 2).sub (((isConstructibleReal_natCast 4).mul ha_c).mul hc_c)
  have hsq_eq : (2 * a * x + b) ^ 2 = Real.sqrt d ^ 2 := by rw [Real.sq_sqrt hd_nn, hsq]
  have hlin : IsConstructibleReal (2 * a * x + b) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | heq <;> rw [heq]
    · exact hd_c.sqrt
    · exact hd_c.sqrt.neg
  have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  rw [show x = (2 * a * x + b - b) / (2 * a) by field_simp [h2a_ne]; ring]
  exact (hlin.sub hb_c).div ha_c.two_mul

/-- Monic quadratic closure: if `x ^ 2 + b * x + c = 0` with `b, c` constructible, `x` is too. -/
theorem IsConstructibleReal.of_monic_quadratic_eq_zero {b c x : ℝ}
    (hb_c : IsConstructibleReal b) (hc_c : IsConstructibleReal c)
    (hroot : x ^ 2 + b * x + c = 0) : IsConstructibleReal x :=
  IsConstructibleReal.of_quadratic_eq_zero one_ne_zero isConstructibleReal_one hb_c hc_c
    (by simpa using hroot)

/-- Vieta quadratic closure: if `x + y` and `x * y` are constructible, then `x` and `y` are. -/
theorem IsConstructibleReal.of_add_and_mul {x y : ℝ}
    (hsum : IsConstructibleReal (x + y)) (hmul : IsConstructibleReal (x * y)) :
    IsConstructibleReal x ∧ IsConstructibleReal y := by
  have hx := IsConstructibleReal.of_monic_quadratic_eq_zero hsum.neg hmul (by ring)
  exact ⟨hx, by simpa [add_sub_cancel_left] using hsum.sub hx⟩

end ConstructibleField

/-! ### Regular polygon constructibility via the cosine criterion and concrete witnesses -/

section RegularPolygons

/-- For any `θ : ℝ`, `Real.sin θ` is constructible iff `Real.cos θ` is constructible. -/
theorem isConstructibleReal_sin_iff_cos {θ : ℝ} :
    IsConstructibleReal (Real.sin θ) ↔ IsConstructibleReal (Real.cos θ) := by
  refine ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩
  · have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    refine isConstructibleReal_abs_iff.mp ?_
    rw [← Real.sqrt_sq_eq_abs, ← h1]; exact (isConstructibleReal_one.sub (hs.pow 2)).sqrt
  · have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    refine isConstructibleReal_abs_iff.mp ?_
    rw [← Real.sqrt_sq_eq_abs, ← h1]; exact (isConstructibleReal_one.sub (hc.pow 2)).sqrt

/-- `planarPoint (Real.cos θ) (Real.sin θ)` is constructible iff `Real.cos θ` is constructible. -/
theorem isConstructiblePoint_cos_sin_iff {θ : ℝ} :
    IsConstructiblePoint (planarPoint (Real.cos θ) (Real.sin θ)) ↔
      IsConstructibleReal (Real.cos θ) := by
  rw [isConstructiblePoint_planarPoint_iff, isConstructibleReal_sin_iff_cos, and_self]

/-- Scaling by `2` preserves and reflects constructibility of `Real.cos θ`. -/
theorem isConstructibleReal_two_mul_cos_iff {θ : ℝ} :
    IsConstructibleReal (2 * Real.cos θ) ↔ IsConstructibleReal (Real.cos θ) :=
  ⟨fun h ↦ by simpa using h.div_two, fun h ↦ h.two_mul⟩

/-- Half-angle closure: if `Real.cos θ` is constructible, then `Real.cos (θ / 2)` is too. -/
theorem IsConstructibleReal.cos_half {θ : ℝ} (h : IsConstructibleReal (Real.cos θ)) :
    IsConstructibleReal (Real.cos (θ / 2)) := by
  have hsq : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  refine isConstructibleReal_abs_iff.mp ?_
  rw [← Real.sqrt_sq_eq_abs, hsq]; exact ((isConstructibleReal_one.add h).div_two).sqrt

/-- Polygon-bisection: `Real.cos (2π / n)` constructible implies `Real.cos (2π / (2n))` too. -/
theorem isConstructibleReal_cos_two_pi_div_two_mul {n : ℕ}
    (h : IsConstructibleReal (Real.cos (2 * Real.pi / n))) :
    IsConstructibleReal (Real.cos (2 * Real.pi / ((2 * n : ℕ) : ℝ))) := by
  rw [show 2 * Real.pi / ((2 * n : ℕ) : ℝ) = (2 * Real.pi / n) / 2 by push_cast; ring]
  exact h.cos_half

/-- Multiple-angle closure: `Real.cos θ` constructible implies `cos (kθ)` and `sin (kθ)` too. -/
theorem IsConstructibleReal.cos_and_sin_nat_mul {θ : ℝ} (h : IsConstructibleReal (Real.cos θ))
    (k : ℕ) : IsConstructibleReal (Real.cos (k * θ)) ∧ IsConstructibleReal (Real.sin (k * θ)) := by
  have hs : IsConstructibleReal (Real.sin θ) := isConstructibleReal_sin_iff_cos.mpr h
  induction k with
  | zero => simp [isConstructibleReal_one, isConstructibleReal_zero]
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring, Real.cos_add, Real.sin_add]
    exact ⟨(ih.1.mul h).sub (ih.2.mul hs), (ih.2.mul h).add (ih.1.mul hs)⟩

/-- Constructible `c`, `r`, `Real.cos θ₀`, and `Real.cos (2 * Real.pi / n)` imply constructibility
of the vertex set of `Polygon.regular n c r θ₀`. -/
theorem isConstructiblePointSet_regular_of_cos {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ}
    (hc : IsConstructiblePoint c) (hr : IsConstructibleReal r)
    (hθ : IsConstructibleReal (Real.cos θ₀))
    (hcos : IsConstructibleReal (Real.cos (2 * Real.pi / n))) :
    IsConstructiblePointSet (Set.range (Polygon.regular n c r θ₀)) := by
  rw [isConstructiblePointSet_range_iff]; intro k
  obtain ⟨hc0, hc1⟩ := (isConstructiblePoint_iff_coord c).mp hc
  have hθs : IsConstructibleReal (Real.sin θ₀) := isConstructibleReal_sin_iff_cos.mpr hθ
  obtain ⟨hck, hsk⟩ := hcos.cos_and_sin_nat_mul (k : ℕ)
  have hang : 2 * Real.pi * (k : ℕ) / n = (k : ℝ) * (2 * Real.pi / n) := by ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [isConstructiblePoint_iff_coord]
  simp only [Polygon.regular_apply, ↓reduceIte, h10, hang, Real.cos_add, Real.sin_add]
  exact ⟨hc0.add (hr.mul ((hθ.mul hck).sub (hθs.mul hsk))),
    hc1.add (hr.mul ((hθs.mul hck).add (hθ.mul hsk)))⟩

/-- Euclidean-invariant converse (`3 ≤ n`, `r ≠ 0`): constructibility of the vertex set of
`Polygon.regular n c r θ₀` implies constructibility of `Real.cos (2 * Real.pi / n)`. -/
theorem isConstructibleReal_cos_of_regular {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ}
    (hn : 3 ≤ n) (hr0 : r ≠ 0)
    (hpoly : IsConstructiblePointSet (Set.range (Polygon.regular n c r θ₀))) :
    IsConstructibleReal (Real.cos (2 * Real.pi / n)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  let P := Polygon.regular n c r θ₀
  have hv₀ : IsConstructiblePoint (P i₀) := hpoly.isConstructiblePoint ⟨i₀, rfl⟩
  have hv₁ : IsConstructiblePoint (P i₁) := hpoly.isConstructiblePoint ⟨i₁, rfl⟩
  have hv₂ : IsConstructiblePoint (P i₂) := hpoly.isConstructiblePoint ⟨i₂, rfl⟩
  have hd₁ : IsConstructibleReal (dist (P i₁) (P i₀) ^ 2) :=
    (hv₁.isConstructibleReal_dist hv₀).pow 2
  have hd₂ : IsConstructibleReal (dist (P i₂) (P i₀) ^ 2) :=
    (hv₂.isConstructibleReal_dist hv₀).pow 2
  set δ : ℝ := 2 * Real.pi / n
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1_eq : dist (P i₁) (P i₀) ^ 2 = 2 * r ^ 2 * (1 - Real.cos δ) := by
    rw [dist_sq_eq]
    simp only [P, i₀, i₁, Polygon.regular_apply, ↓reduceIte, h10, Nat.cast_zero, mul_zero,
      zero_div, add_zero, Nat.cast_one, mul_one]
    have hcd : Real.cos (θ₀ + δ) * Real.cos θ₀ + Real.sin (θ₀ + δ) * Real.sin θ₀ = Real.cos δ := by
      simpa [add_sub_cancel_left] using (Real.cos_sub (θ₀ + δ) θ₀).symm
    nlinarith [Real.cos_sq_add_sin_sq (θ₀ + δ), Real.cos_sq_add_sin_sq θ₀]
  have h2_eq : dist (P i₂) (P i₀) ^ 2 = 2 * (1 + Real.cos δ) * (2 * r ^ 2 * (1 - Real.cos δ)) := by
    rw [dist_sq_eq]
    simp only [P, i₀, i₂, Polygon.regular_apply, ↓reduceIte, h10, Nat.cast_zero, mul_zero,
      zero_div, add_zero, Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / (n : ℝ) = 2 * δ by dsimp [δ]; ring]
    have hcd : Real.cos (θ₀ + 2 * δ) * Real.cos θ₀ +
        Real.sin (θ₀ + 2 * δ) * Real.sin θ₀ = Real.cos (2 * δ) := by
      simpa [add_sub_cancel_left] using (Real.cos_sub (θ₀ + 2 * δ) θ₀).symm
    have hc2 : Real.cos (2 * δ) = 2 * Real.cos δ ^ 2 - 1 := Real.cos_two_mul δ
    nlinarith [Real.cos_sq_add_sin_sq (θ₀ + 2 * δ), Real.cos_sq_add_sin_sq θ₀]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [δ]; positivity) <| by
      rw [show δ / 2 = Real.pi / n by dsimp [δ]; ring]
      exact (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
  have h1_sub_cos : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at hc; linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  have hd₁_ne : 2 * r ^ 2 * (1 - Real.cos δ) ≠ 0 := by
    rw [h1_sub_cos]; have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0; positivity
  have hquot : IsConstructibleReal (2 * (1 + Real.cos δ)) := by
    have hq := hd₂.div hd₁; rwa [h2_eq, h1_eq, mul_div_cancel_right₀ _ hd₁_ne] at hq
  have hres := hquot.div_two.sub isConstructibleReal_one
  rwa [show 2 * (1 + Real.cos δ) / 2 - 1 = Real.cos δ by ring] at hres

/-- General regular polygon constructibility equivalence (`3 ≤ n`, `r ≠ 0`). -/
theorem isConstructiblePointSet_regular_iff {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ}
    (hn : 3 ≤ n) (hc : IsConstructiblePoint c) (hr : IsConstructibleReal r) (hr0 : r ≠ 0)
    (hθ : IsConstructiblePoint (planarPoint (Real.cos θ₀) (Real.sin θ₀))) :
    IsConstructiblePointSet (Set.range (Polygon.regular n c r θ₀)) ↔
      IsConstructibleReal (Real.cos (2 * Real.pi / n)) :=
  ⟨isConstructibleReal_cos_of_regular hn hr0,
    isConstructiblePointSet_regular_of_cos hc hr (isConstructiblePoint_cos_sin_iff.mp hθ)⟩

/-- Unit regular `n`-gon constructibility criterion (`3 ≤ n`) via `Real.cos (2 * Real.pi / n)`. -/
theorem isConstructiblePointSet_regular_unit_iff {n : ℕ} (hn : 3 ≤ n) :
    IsConstructiblePointSet (Set.range (Polygon.regular n 0 1 0)) ↔
      IsConstructibleReal (Real.cos (2 * Real.pi / n)) :=
  (isConstructiblePointSet_range_iff _).trans (regular_constructible_iff_cos hn)

/-- Unit regular `n`-gon constructibility in terms of `2 * Real.cos (2 * Real.pi / n)` (`3 ≤ n`). -/
theorem isConstructiblePointSet_regular_unit_iff_two_mul_cos {n : ℕ} (hn : 3 ≤ n) :
    IsConstructiblePointSet (Set.range (Polygon.regular n 0 1 0)) ↔
      IsConstructibleReal (2 * Real.cos (2 * Real.pi / n)) :=
  (isConstructiblePointSet_regular_unit_iff hn).trans isConstructibleReal_two_mul_cos_iff.symm

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring, Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (-1 + Real.sqrt 5) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 8

/-- `Real.cos (2 * Real.pi / 3)` is a constructible real number. -/
theorem isConstructibleReal_cos_two_pi_div_three :
    IsConstructibleReal (Real.cos (2 * Real.pi / 3)) := by
  rw [cos_two_pi_div_three]; exact isConstructibleReal_one.neg.div_two

/-- `Real.cos (2 * Real.pi / 4)` is a constructible real number. -/
theorem isConstructibleReal_cos_two_pi_div_four :
    IsConstructibleReal (Real.cos (2 * Real.pi / 4)) := by
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  exact isConstructibleReal_zero

/-- `Real.cos (2 * Real.pi / 5)` is a constructible real number. -/
theorem isConstructibleReal_cos_two_pi_div_five :
    IsConstructibleReal (Real.cos (2 * Real.pi / 5)) := by
  rw [cos_two_pi_div_five]
  exact (isConstructibleReal_one.neg.add (isConstructibleReal_natCast 5).sqrt).div
    (isConstructibleReal_natCast 4)

/-- `Real.cos (2 * Real.pi / 6)` is a constructible real number. -/
theorem isConstructibleReal_cos_two_pi_div_six :
    IsConstructibleReal (Real.cos (2 * Real.pi / 6)) := by
  rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  exact isConstructibleReal_one.div_two

/-- The unit regular equilateral triangle `Polygon.regular 3 0 1 0` is constructible. -/
theorem isConstructiblePointSet_regular_three :
    IsConstructiblePointSet (Set.range (Polygon.regular 3 0 1 0)) :=
  (isConstructiblePointSet_range_iff _).mpr isConstructible_regular_three

/-- The unit regular square `Polygon.regular 4 0 1 0` is constructible. -/
theorem isConstructiblePointSet_regular_four :
    IsConstructiblePointSet (Set.range (Polygon.regular 4 0 1 0)) :=
  (isConstructiblePointSet_range_iff _).mpr isConstructible_regular_four

/-- The unit regular pentagon `Polygon.regular 5 0 1 0` is constructible. -/
theorem isConstructiblePointSet_regular_five :
    IsConstructiblePointSet (Set.range (Polygon.regular 5 0 1 0)) :=
  (isConstructiblePointSet_regular_unit_iff (by norm_num)).mpr
    isConstructibleReal_cos_two_pi_div_five

/-- The unit regular hexagon `Polygon.regular 6 0 1 0` is constructible. -/
theorem isConstructiblePointSet_regular_six :
    IsConstructiblePointSet (Set.range (Polygon.regular 6 0 1 0)) :=
  (isConstructiblePointSet_regular_unit_iff (by norm_num)).mpr
    isConstructibleReal_cos_two_pi_div_six

/-- Step-sharpness negative witness: `{planarPoint 2 0}` is not constructible within `1` step from
`(∅, basePoints)`. -/
theorem not_constructibleWithinSteps_one_planarPoint_two :
    ¬ ConstructibleWithinSteps ∅ basePoints 1 {planarPoint 2 0} := by
  rw [constructibleWithinSteps_empty_one_iff, Set.singleton_subset_iff, mem_basePoints_iff]
  rintro (h | h) <;> · have h0 := (planarPoint_inj.mp h).1; norm_num at h0

/-- Step-sharpness positive witness: `{planarPoint 2 0}` is constructible within `2` steps from
`(∅, basePoints)`. -/
theorem constructibleWithinSteps_two_planarPoint_two :
    ConstructibleWithinSteps ∅ basePoints 2 {planarPoint 2 0} := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := rulerLine (planarPoint 0 0) (planarPoint 1 0)
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := compassCircle (planarPoint 1 0) (planarPoint 0 0)
  have hC₁ : IsConstructionCurve basePoints C₁ :=
    isConstructionCurve_iff.mpr (Or.inl ⟨planarPoint 0 0, origin_mem_basePoints,
      planarPoint 1 0, unitX_mem_basePoints, origin_ne_unitX, rfl⟩)
  have hC₂ : IsConstructionCurve
      (basePoints ∪ {y | ∃ L ∈ (∅ : Set _), L ≠ C₁ ∧ y ∈ C₁ ∩ L}) C₂ :=
    isConstructionCurve_iff.mpr (Or.inr ⟨planarPoint 1 0, Set.mem_union_left _ unitX_mem_basePoints,
      planarPoint 0 0, Set.mem_union_left _ origin_mem_basePoints, origin_ne_unitX.symm, rfl⟩)
  have hz₁ : planarPoint 2 0 ∈ C₁ := by rw [mem_xAxis_iff, planarPoint_apply_one]
  have hz₂ : planarPoint 2 0 ∈ C₂ := by
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]; norm_num
  rw [constructibleWithinSteps_two_iff]
  refine Or.inr (Or.inr ⟨C₁, C₂, hC₁, hC₂, Set.singleton_subset_iff.mpr ?_⟩)
  exact Set.mem_union_right _ ⟨C₁, Set.mem_union_right _ (Set.mem_singleton C₁),
    rulerLine_ne_compassCircle origin_ne_unitX, ⟨hz₂, hz₁⟩⟩

/-- Exact optimal step count `2` for constructing `{planarPoint 2 0}` from `(∅, basePoints)`. -/
theorem optimalConstructionSteps_planarPoint_two :
    optimalConstructionSteps ∅ basePoints {planarPoint 2 0} = 2 := by
  rw [optimalConstructionSteps_eq_iff ⟨2, constructibleWithinSteps_two_planarPoint_two⟩]
  exact ⟨constructibleWithinSteps_two_planarPoint_two, fun n hn hstep ↦
    not_constructibleWithinSteps_one_planarPoint_two (hstep.mono (by omega))⟩

end RegularPolygons

end EuclideanGeometry
