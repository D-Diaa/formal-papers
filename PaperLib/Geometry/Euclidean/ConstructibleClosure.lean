module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Straightedge-and-Compass Constructible Closure in the Euclidean Plane

Foundational closure predicates, closure operator, and induction/monotonicity API for Euclidean
straightedge-and-compass constructions on `EuclideanSpace ℝ (Fin 2)`, parameterized by an arbitrary
auxiliary closure operation
`extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))` so that both classical
ruler-and-compass geometry (`extra = fun _ ↦ ∅`) and augmented systems (such as conic-intersection
or origami constructions) share a single closure theory.

## Main declarations

* `EuclideanGeometry.unitX`, `EuclideanGeometry.unitY`, `EuclideanGeometry.stdBasisPoints`:
  standard unit basis points `(1, 0)`, `(0, 1)` and base set `{0, (1, 0)}` in
  `EuclideanSpace ℝ (Fin 2)`.
* `EuclideanGeometry.IsLineLineClosed`, `EuclideanGeometry.IsLineCircleClosed`,
  `EuclideanGeometry.IsCircleCircleClosed`: the three elementary straightedge-and-compass
  intersection closure predicates on sets of planar points.
* `EuclideanGeometry.constructibleClosure`, `EuclideanGeometry.IsConstructibleNumber`:
  least closure under the three intersection rules together with `extra`, and the induced predicate
  on constructible real numbers realized as distances between constructible points.
* `EuclideanGeometry.subset_constructibleClosure`, `EuclideanGeometry.constructibleClosure_ind`,
  `EuclideanGeometry.isLineLineClosed_constructibleClosure`,
  `EuclideanGeometry.isLineCircleClosed_constructibleClosure`,
  `EuclideanGeometry.isCircleCircleClosed_constructibleClosure`,
  `EuclideanGeometry.extra_subset_constructibleClosure`,
  `EuclideanGeometry.constructibleClosure_mono`,
  `EuclideanGeometry.constructibleClosure_mono_extra`,
  `EuclideanGeometry.constructibleClosure_idem`: closure, induction, monotonicity, and idempotence
  properties of `constructibleClosure`.
* `EuclideanGeometry.mem_constructibleClosure_of_inter_line_line`,
  `EuclideanGeometry.mem_constructibleClosure_of_inter_line_circle`,
  `EuclideanGeometry.mem_constructibleClosure_of_inter_circle_circle`: pointwise intersection
  membership rules for `constructibleClosure`.
-/

public section

open scoped Real InnerProductSpace

namespace EuclideanGeometry

/-! ### Private planar coordinate and metric helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]
  ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]
  simp

private lemma dist_eq_of_sq_eq {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) : dist x y = r := by
  have hd : dist x y ^ 2 = r ^ 2 := by rw [fin2_dist_sq_eq, hsq]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-! ### Section 1: Standard Basis Points and Closure Predicates -/

section Definitions

/-- The standard horizontal unit vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitX : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- The standard vertical unit vector `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- The standard base set `{0, (1, 0)}` of two points at unit distance on the horizontal axis. -/
noncomputable def stdBasisPoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, unitX}

/-- Definitional unfolding of `EuclideanGeometry.unitX`. -/
theorem unitX_def : unitX = WithLp.toLp 2 ![1, 0] := by
  rw [unitX]

/-- Definitional unfolding of `EuclideanGeometry.unitY`. -/
theorem unitY_def : unitY = WithLp.toLp 2 ![0, 1] := by
  rw [unitY]

/-- Definitional unfolding of `EuclideanGeometry.stdBasisPoints`. -/
theorem stdBasisPoints_def : stdBasisPoints = {0, unitX} := by
  rw [stdBasisPoints]

/-- First coordinate of `unitX`. -/
@[simp, grind =]
theorem unitX_zero : unitX 0 = 1 := by
  rw [unitX]
  rfl

/-- Second coordinate of `unitX`. -/
@[simp, grind =]
theorem unitX_one : unitX 1 = 0 := by
  rw [unitX]
  rfl

/-- First coordinate of `unitY`. -/
@[simp, grind =]
theorem unitY_zero : unitY 0 = 0 := by
  rw [unitY]
  rfl

/-- Second coordinate of `unitY`. -/
@[simp, grind =]
theorem unitY_one : unitY 1 = 1 := by
  rw [unitY]
  rfl

/-- Membership characterization for `stdBasisPoints`. -/
@[simp, grind =]
theorem mem_stdBasisPoints_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stdBasisPoints ↔ p = 0 ∨ p = unitX := by
  rw [stdBasisPoints]
  rfl

/-- The origin `0` belongs to `stdBasisPoints`. -/
theorem zero_mem_stdBasisPoints : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdBasisPoints := by
  rw [mem_stdBasisPoints_iff]
  exact Or.inl rfl

/-- The horizontal unit point `unitX` belongs to `stdBasisPoints`. -/
theorem unitX_mem_stdBasisPoints : unitX ∈ stdBasisPoints := by
  rw [mem_stdBasisPoints_iff]
  exact Or.inr rfl

/-- `unitX` is nonzero. -/
theorem unitX_ne_zero : unitX ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h0 : unitX 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  norm_num at h0

/-- `unitY` is nonzero. -/
theorem unitY_ne_zero : unitY ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h1 : unitY 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) h
  norm_num at h1

/-- Distance from `0` to `unitX` equals `1`. -/
@[simp]
theorem dist_zero_unitX : dist (0 : EuclideanSpace ℝ (Fin 2)) unitX = 1 := by
  apply dist_eq_of_sq_eq (by norm_num)
  simp

/-- Distance from `unitX` to `0` equals `1`. -/
theorem dist_unitX_zero : dist unitX (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
  rw [dist_comm, dist_zero_unitX]

/-- Distance from `0` to `unitY` equals `1`. -/
@[simp]
theorem dist_zero_unitY : dist (0 : EuclideanSpace ℝ (Fin 2)) unitY = 1 := by
  apply dist_eq_of_sq_eq (by norm_num)
  simp

/-- Distance from `unitY` to `0` equals `1`. -/
theorem dist_unitY_zero : dist unitY (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
  rw [dist_comm, dist_zero_unitY]

/-- A set `C ⊆ ℝ²` is closed under line-line intersections if any intersection point of two
distinct lines determined by pairs of distinct points in `C` belongs to `C`. -/
def IsLineLineClosed (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ q₁ ∈ C, ∀ q₂ ∈ C, p₁ ≠ p₂ → q₁ ≠ q₂ →
    affineSpan ℝ ({p₁, p₂} : Set _) ≠ affineSpan ℝ ({q₁, q₂} : Set _) →
    ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩ (affineSpan ℝ ({q₁, q₂} : Set _) : Set _),
      x ∈ C

/-- Definitional unfolding of `EuclideanGeometry.IsLineLineClosed`. -/
theorem isLineLineClosed_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLineLineClosed C =
      (∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ q₁ ∈ C, ∀ q₂ ∈ C, p₁ ≠ p₂ → q₁ ≠ q₂ →
        affineSpan ℝ ({p₁, p₂} : Set _) ≠ affineSpan ℝ ({q₁, q₂} : Set _) →
        ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩
          (affineSpan ℝ ({q₁, q₂} : Set _) : Set _), x ∈ C) := by
  rw [IsLineLineClosed]

/-- Logical unfolding of `EuclideanGeometry.IsLineLineClosed`. -/
theorem isLineLineClosed_iff (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLineLineClosed C ↔
      ∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ q₁ ∈ C, ∀ q₂ ∈ C, p₁ ≠ p₂ → q₁ ≠ q₂ →
        affineSpan ℝ ({p₁, p₂} : Set _) ≠ affineSpan ℝ ({q₁, q₂} : Set _) →
        ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩
          (affineSpan ℝ ({q₁, q₂} : Set _) : Set _), x ∈ C := by
  rw [IsLineLineClosed]

/-- A set `C ⊆ ℝ²` is closed under line-circle intersections if any intersection point of a line
through two distinct points of `C` with a circle centered at `c ∈ C` of nonzero radius `dist a b`
for `a, b ∈ C` belongs to `C`. -/
def IsLineCircleClosed (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ c ∈ C, ∀ a ∈ C, ∀ b ∈ C, p₁ ≠ p₂ → a ≠ b →
    ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩ Metric.sphere c (dist a b), x ∈ C

/-- Definitional unfolding of `EuclideanGeometry.IsLineCircleClosed`. -/
theorem isLineCircleClosed_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLineCircleClosed C =
      (∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ c ∈ C, ∀ a ∈ C, ∀ b ∈ C, p₁ ≠ p₂ → a ≠ b →
        ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩ Metric.sphere c (dist a b), x ∈ C) := by
  rw [IsLineCircleClosed]

/-- Logical unfolding of `EuclideanGeometry.IsLineCircleClosed`. -/
theorem isLineCircleClosed_iff (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLineCircleClosed C ↔
      ∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ c ∈ C, ∀ a ∈ C, ∀ b ∈ C, p₁ ≠ p₂ → a ≠ b →
        ∀ x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _) ∩ Metric.sphere c (dist a b), x ∈ C := by
  rw [IsLineCircleClosed]

/-- A set `C ⊆ ℝ²` is closed under circle-circle intersections if any intersection point of two
distinct circles centered in `C` with nonzero radii realized as distances between points in `C`
belongs to `C`. -/
def IsCircleCircleClosed (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ c₁ ∈ C, ∀ a₁ ∈ C, ∀ b₁ ∈ C, ∀ c₂ ∈ C, ∀ a₂ ∈ C, ∀ b₂ ∈ C, a₁ ≠ b₁ → a₂ ≠ b₂ →
    Metric.sphere c₁ (dist a₁ b₁) ≠ Metric.sphere c₂ (dist a₂ b₂) →
    ∀ x ∈ Metric.sphere c₁ (dist a₁ b₁) ∩ Metric.sphere c₂ (dist a₂ b₂), x ∈ C

/-- Definitional unfolding of `EuclideanGeometry.IsCircleCircleClosed`. -/
theorem isCircleCircleClosed_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCircleCircleClosed C =
      (∀ c₁ ∈ C, ∀ a₁ ∈ C, ∀ b₁ ∈ C, ∀ c₂ ∈ C, ∀ a₂ ∈ C, ∀ b₂ ∈ C, a₁ ≠ b₁ → a₂ ≠ b₂ →
        Metric.sphere c₁ (dist a₁ b₁) ≠ Metric.sphere c₂ (dist a₂ b₂) →
        ∀ x ∈ Metric.sphere c₁ (dist a₁ b₁) ∩ Metric.sphere c₂ (dist a₂ b₂), x ∈ C) := by
  rw [IsCircleCircleClosed]

/-- Logical unfolding of `EuclideanGeometry.IsCircleCircleClosed`. -/
theorem isCircleCircleClosed_iff (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCircleCircleClosed C ↔
      ∀ c₁ ∈ C, ∀ a₁ ∈ C, ∀ b₁ ∈ C, ∀ c₂ ∈ C, ∀ a₂ ∈ C, ∀ b₂ ∈ C, a₁ ≠ b₁ → a₂ ≠ b₂ →
        Metric.sphere c₁ (dist a₁ b₁) ≠ Metric.sphere c₂ (dist a₂ b₂) →
        ∀ x ∈ Metric.sphere c₁ (dist a₁ b₁) ∩ Metric.sphere c₂ (dist a₂ b₂), x ∈ C := by
  rw [IsCircleCircleClosed]

/-- The least subset of `EuclideanSpace ℝ (Fin 2)` containing `S` that is closed under
line-line, line-circle, and circle-circle intersections as well as an auxiliary closure operation
`extra`. -/
def constructibleClosure
    (extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sInf {C | S ⊆ C ∧ IsLineLineClosed C ∧ IsLineCircleClosed C ∧ IsCircleCircleClosed C ∧
    extra C ⊆ C}

/-- Definitional unfolding of `EuclideanGeometry.constructibleClosure`. -/
theorem constructibleClosure_def
    (extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    constructibleClosure extra S =
      sInf {C | S ⊆ C ∧ IsLineLineClosed C ∧ IsLineCircleClosed C ∧ IsCircleCircleClosed C ∧
        extra C ⊆ C} := by
  rw [constructibleClosure]

/-- A real number `r` is constructible relative to `(extra, S)` if `|r|` equals the Euclidean
distance between two points in `constructibleClosure extra S`. -/
def IsConstructibleNumber
    (extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Prop :=
  ∃ p ∈ constructibleClosure extra S, ∃ q ∈ constructibleClosure extra S, |r| = dist p q

/-- Definitional unfolding of `EuclideanGeometry.IsConstructibleNumber`. -/
theorem isConstructibleNumber_def
    (extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsConstructibleNumber extra S r =
      (∃ p ∈ constructibleClosure extra S, ∃ q ∈ constructibleClosure extra S, |r| = dist p q) := by
  rw [IsConstructibleNumber]

/-- Logical unfolding of `EuclideanGeometry.IsConstructibleNumber`. -/
theorem isConstructibleNumber_iff
    (extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsConstructibleNumber extra S r ↔
      ∃ p ∈ constructibleClosure extra S, ∃ q ∈ constructibleClosure extra S, |r| = dist p q := by
  rw [IsConstructibleNumber]

end Definitions

/-! ### Section 2: Closure API and Induction Principle -/

section ClosureAPI

variable {extra : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
  {S T : Set (EuclideanSpace ℝ (Fin 2))}

/-- The base set `S` is contained in `constructibleClosure extra S`. -/
theorem subset_constructibleClosure : S ⊆ constructibleClosure extra S := by
  intro x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter]
  rintro C ⟨hSC, -, -, -, -⟩
  exact hSC hx

/-- Induction / minimality principle for `constructibleClosure`: any set `C` containing `S` and
satisfying all four closure conditions contains `constructibleClosure extra S`. -/
theorem constructibleClosure_ind {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ C) (hLL : IsLineLineClosed C) (hLC : IsLineCircleClosed C)
    (hCC : IsCircleCircleClosed C) (hex : extra C ⊆ C) :
    constructibleClosure extra S ⊆ C := by
  rw [constructibleClosure_def]
  exact sInf_le ⟨hS, hLL, hLC, hCC, hex⟩

/-- `constructibleClosure extra S` is closed under line-line intersections. -/
theorem isLineLineClosed_constructibleClosure :
    IsLineLineClosed (constructibleClosure extra S) := by
  rw [isLineLineClosed_iff]
  intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hp hq hne x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter] at hp₁ hp₂ hq₁ hq₂ ⊢
  rintro C hC
  exact hC.2.1 p₁ (hp₁ C hC) p₂ (hp₂ C hC) q₁ (hq₁ C hC) q₂ (hq₂ C hC) hp hq hne x hx

/-- `constructibleClosure extra S` is closed under line-circle intersections. -/
theorem isLineCircleClosed_constructibleClosure :
    IsLineCircleClosed (constructibleClosure extra S) := by
  rw [isLineCircleClosed_iff]
  intro p₁ hp₁ p₂ hp₂ c hc a ha b hb hp hab x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter] at hp₁ hp₂ hc ha hb ⊢
  rintro C hC
  exact hC.2.2.1 p₁ (hp₁ C hC) p₂ (hp₂ C hC) c (hc C hC) a (ha C hC) b (hb C hC) hp hab x hx

/-- `constructibleClosure extra S` is closed under circle-circle intersections. -/
theorem isCircleCircleClosed_constructibleClosure :
    IsCircleCircleClosed (constructibleClosure extra S) := by
  rw [isCircleCircleClosed_iff]
  intro c₁ hc₁ a₁ ha₁ b₁ hb₁ c₂ hc₂ a₂ ha₂ b₂ hb₂ hab₁ hab₂ hne x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter] at hc₁ ha₁ hb₁ hc₂ ha₂ hb₂ ⊢
  rintro C hC
  exact hC.2.2.2.1 c₁ (hc₁ C hC) a₁ (ha₁ C hC) b₁ (hb₁ C hC)
    c₂ (hc₂ C hC) a₂ (ha₂ C hC) b₂ (hb₂ C hC) hab₁ hab₂ hne x hx

/-- When `extra` is monotone, `extra (constructibleClosure extra S)` is contained in
`constructibleClosure extra S`. -/
theorem extra_subset_constructibleClosure (hmono : Monotone extra) :
    extra (constructibleClosure extra S) ⊆ constructibleClosure extra S := by
  intro x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter]
  rintro C hC
  have hsub : constructibleClosure extra S ⊆ C :=
    constructibleClosure_ind hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2
  exact hC.2.2.2.2 (hmono hsub hx)

/-- `constructibleClosure` is monotone in the base set `S`. -/
theorem constructibleClosure_mono (hST : S ⊆ T) :
    constructibleClosure extra S ⊆ constructibleClosure extra T := by
  intro x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter] at hx ⊢
  rintro C hC
  exact hx C ⟨hST.trans hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

/-- `constructibleClosure` is monotone in the auxiliary closure operator `extra`. -/
theorem constructibleClosure_mono_extra
    {extra₁ extra₂ : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hle : ∀ C, extra₁ C ⊆ extra₂ C) :
    constructibleClosure extra₁ S ⊆ constructibleClosure extra₂ S := by
  intro x hx
  rw [constructibleClosure_def, Set.sInf_eq_sInter, Set.mem_sInter] at hx ⊢
  rintro C hC
  exact hx C ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, (hle C).trans hC.2.2.2.2⟩

/-- Idempotence of `constructibleClosure` for a monotone auxiliary operator `extra`. -/
theorem constructibleClosure_idem (hmono : Monotone extra) :
    constructibleClosure extra (constructibleClosure extra S) = constructibleClosure extra S := by
  exact Set.Subset.antisymm
    (constructibleClosure_ind Set.Subset.rfl isLineLineClosed_constructibleClosure
      isLineCircleClosed_constructibleClosure isCircleCircleClosed_constructibleClosure
      (extra_subset_constructibleClosure hmono))
    subset_constructibleClosure

/-- Pointwise membership rule for line-line intersections in `constructibleClosure`. -/
theorem mem_constructibleClosure_of_inter_line_line
    {p₁ p₂ q₁ q₂ x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ constructibleClosure extra S) (hp₂ : p₂ ∈ constructibleClosure extra S)
    (hq₁ : q₁ ∈ constructibleClosure extra S) (hq₂ : q₂ ∈ constructibleClosure extra S)
    (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
    (hne : affineSpan ℝ ({p₁, p₂} : Set _) ≠ affineSpan ℝ ({q₁, q₂} : Set _))
    (hx₁ : x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _))
    (hx₂ : x ∈ (affineSpan ℝ ({q₁, q₂} : Set _) : Set _)) :
    x ∈ constructibleClosure extra S := by
  have hLL := isLineLineClosed_constructibleClosure (extra := extra) (S := S)
  rw [isLineLineClosed_iff] at hLL
  exact hLL p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hp hq hne x ⟨hx₁, hx₂⟩

/-- Pointwise membership rule for line-circle intersections in `constructibleClosure`. -/
theorem mem_constructibleClosure_of_inter_line_circle
    {p₁ p₂ c a b x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ constructibleClosure extra S) (hp₂ : p₂ ∈ constructibleClosure extra S)
    (hc : c ∈ constructibleClosure extra S) (ha : a ∈ constructibleClosure extra S)
    (hb : b ∈ constructibleClosure extra S) (hp : p₁ ≠ p₂) (hab : a ≠ b)
    (hx₁ : x ∈ (affineSpan ℝ ({p₁, p₂} : Set _) : Set _))
    (hx₂ : dist x c = dist a b) :
    x ∈ constructibleClosure extra S := by
  have hLC := isLineCircleClosed_constructibleClosure (extra := extra) (S := S)
  rw [isLineCircleClosed_iff] at hLC
  exact hLC p₁ hp₁ p₂ hp₂ c hc a ha b hb hp hab x ⟨hx₁, Metric.mem_sphere.mpr hx₂⟩

/-- Pointwise membership rule for circle-circle intersections in `constructibleClosure`. -/
theorem mem_constructibleClosure_of_inter_circle_circle
    {c₁ a₁ b₁ c₂ a₂ b₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : c₁ ∈ constructibleClosure extra S) (ha₁ : a₁ ∈ constructibleClosure extra S)
    (hb₁ : b₁ ∈ constructibleClosure extra S) (hc₂ : c₂ ∈ constructibleClosure extra S)
    (ha₂ : a₂ ∈ constructibleClosure extra S) (hb₂ : b₂ ∈ constructibleClosure extra S)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hne : Metric.sphere c₁ (dist a₁ b₁) ≠ Metric.sphere c₂ (dist a₂ b₂))
    (hx₁ : dist x c₁ = dist a₁ b₁) (hx₂ : dist x c₂ = dist a₂ b₂) :
    x ∈ constructibleClosure extra S := by
  have hCC := isCircleCircleClosed_constructibleClosure (extra := extra) (S := S)
  rw [isCircleCircleClosed_iff] at hCC
  exact hCC c₁ hc₁ a₁ ha₁ b₁ hb₁ c₂ hc₂ a₂ ha₂ b₂ hb₂
    hab₁ hab₂ hne x ⟨Metric.mem_sphere.mpr hx₁, Metric.mem_sphere.mpr hx₂⟩

end ClosureAPI

end EuclideanGeometry
