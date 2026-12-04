module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Straightedge-and-Compass Constructibility and Algebraic Closure

Classical Euclidean straightedge-and-collapsing-compass constructibility on
`EuclideanSpace ℝ (Fin 2)`, equivalence with the modern (transferable-radius) compass, and
algebraic closure under field operations and nonnegative square roots:

* **Constructible points, reals, and complex numbers**: `IsConstructibleFrom S`,
  `IsConstructiblePoint`, `IsConstructibleReal`, and `IsConstructibleComplex`, with monotonicity,
  idempotence, `_def`/`_iff` unfolding lemmas, and `@[simp]` base lemmas.
* **Geometric closures and modern-compass equivalence**: point reflections, midpoints,
  parallelogram translation `a + b - c`, collapsing-to-modern compass transfer on `Metric.sphere c
  (dist a b)`, `AnnulusTrilateration.circleInterPos` / `circleInterNeg` constructibility, line
  reflection and orthogonal projection, parallels, quarter-turn rotation `rot90`, and coordinate
  projection `IsConstructiblePoint p ↔ IsConstructibleReal (p 0) ∧ IsConstructibleReal (p 1)`.
* **Algebraic closure**: subfield structure `constructibleReals : Subfield ℝ` closed under
  `Real.sqrt` on `[0, ∞)`, and closure of `IsConstructibleComplex` under ring, inverse,
  conjugation, and power operations.

## Main declarations

* `EuclideanGeometry.IsConstructibleFrom`, `EuclideanGeometry.IsConstructiblePoint`,
  `EuclideanGeometry.IsConstructibleReal`, `EuclideanGeometry.IsConstructibleComplex`.
* `EuclideanGeometry.isConstructibleFrom_midpoint`,
  `EuclideanGeometry.isConstructibleFrom_translate_add_sub`,
  `EuclideanGeometry.isConstructibleFrom_line_sphere_dist`,
  `EuclideanGeometry.isConstructibleFrom_sphere_dist_sphere_dist`,
  `EuclideanGeometry.isConstructibleFrom_perp_foot`,
  `EuclideanGeometry.isConstructiblePoint_iff_coord`.
* `EuclideanGeometry.constructibleReals`, `EuclideanGeometry.isConstructibleReal_sqrt`,
  `EuclideanGeometry.isConstructibleComplex_iff_re_im`.
-/

@[expose] public section

namespace EuclideanGeometry

open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Private coordinate helpers -/

private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner]; ring

private lemma fin2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq]; simp

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma fin2_midpoint_zero (a b : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ a b) 0 = (a 0 + b 0) / 2 := by
  simp [midpoint, AffineMap.lineMap_apply]; ring

private lemma fin2_midpoint_one (a b : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ a b) 1 = (a 1 + b 1) / 2 := by
  simp [midpoint, AffineMap.lineMap_apply]; ring

private lemma dist_eq_of_sq_eq {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

/-! ### Section 1: Constructible Sets, Points, Reals, and Complex Numbers -/

section ConstructibleDefs

/-- Points in `EuclideanSpace ℝ (Fin 2)` constructible from a seed set `S` by straightedge and
collapsing compass. -/
inductive IsConstructibleFrom (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → Prop where
  | mem {p : EuclideanSpace ℝ (Fin 2)} : p ∈ S → IsConstructibleFrom S p
  | line_line {a b c d p : EuclideanSpace ℝ (Fin 2)} :
      IsConstructibleFrom S a → IsConstructibleFrom S b →
      IsConstructibleFrom S c → IsConstructibleFrom S d →
      a ≠ b → c ≠ d → affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d} →
      p ∈ affineSpan ℝ {a, b} → p ∈ affineSpan ℝ {c, d} →
      IsConstructibleFrom S p
  | line_circle {a b c r p : EuclideanSpace ℝ (Fin 2)} :
      IsConstructibleFrom S a → IsConstructibleFrom S b →
      IsConstructibleFrom S c → IsConstructibleFrom S r →
      a ≠ b → p ∈ affineSpan ℝ {a, b} → p ∈ Metric.sphere c (dist c r) →
      IsConstructibleFrom S p
  | circle_circle {c₁ r₁ c₂ r₂ p : EuclideanSpace ℝ (Fin 2)} :
      IsConstructibleFrom S c₁ → IsConstructibleFrom S r₁ →
      IsConstructibleFrom S c₂ → IsConstructibleFrom S r₂ →
      c₁ ≠ c₂ → p ∈ Metric.sphere c₁ (dist c₁ r₁) → p ∈ Metric.sphere c₂ (dist c₂ r₂) →
      IsConstructibleFrom S p

/-- Monotonicity of `IsConstructibleFrom` with respect to the seed set. -/
theorem IsConstructibleFrom.mono {S T : Set (EuclideanSpace ℝ (Fin 2))} (hST : S ⊆ T)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsConstructibleFrom S p) :
    IsConstructibleFrom T p := by
  induction hp with
  | mem h => exact .mem (hST h)
  | line_line _ _ _ _ hab hcd hne h1 h2 iha ihb ihc ihd =>
    exact .line_line iha ihb ihc ihd hab hcd hne h1 h2
  | line_circle _ _ _ _ hab h1 h2 iha ihb ihc ihr =>
    exact .line_circle iha ihb ihc ihr hab h1 h2
  | circle_circle _ _ _ _ hne h1 h2 ihc1 ihr1 ihc2 ihr2 =>
    exact .circle_circle ihc1 ihr1 ihc2 ihr2 hne h1 h2

/-- Transitivity of `IsConstructibleFrom`: constructing from constructible seeds yields no new
points. -/
theorem IsConstructibleFrom.trans {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hST : ∀ q ∈ S, IsConstructibleFrom T q) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsConstructibleFrom S p) : IsConstructibleFrom T p := by
  induction hp with
  | mem h => exact hST _ h
  | line_line _ _ _ _ hab hcd hne h1 h2 iha ihb ihc ihd =>
    exact .line_line iha ihb ihc ihd hab hcd hne h1 h2
  | line_circle _ _ _ _ hab h1 h2 iha ihb ihc ihr =>
    exact .line_circle iha ihb ihc ihr hab h1 h2
  | circle_circle _ _ _ _ hne h1 h2 ihc1 ihr1 ihc2 ihr2 =>
    exact .circle_circle ihc1 ihr1 ihc2 ihr2 hne h1 h2

/-- Idempotence of `IsConstructibleFrom`. -/
theorem isConstructibleFrom_setOf_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsConstructibleFrom {q | IsConstructibleFrom S q} p ↔ IsConstructibleFrom S p :=
  ⟨fun h ↦ h.trans fun _ hq ↦ hq, fun h ↦ .mem h⟩

/-- Planar points constructible from `{(0, 0), (1, 0)}` by straightedge and compass. -/
def IsConstructiblePoint (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsConstructibleFrom {0, WithLp.toLp 2 ![1, 0]} p

/-- Definitional unfolding of `IsConstructiblePoint`. -/
theorem isConstructiblePoint_def (p : EuclideanSpace ℝ (Fin 2)) :
    IsConstructiblePoint p = IsConstructibleFrom {0, WithLp.toLp 2 ![1, 0]} p := rfl

/-- Unfolding equivalence for `IsConstructiblePoint`. -/
theorem isConstructiblePoint_iff {p : EuclideanSpace ℝ (Fin 2)} :
    IsConstructiblePoint p ↔ IsConstructibleFrom {0, WithLp.toLp 2 ![1, 0]} p := Iff.rfl

/-- The origin `0` is a constructible point. -/
@[simp] theorem isConstructiblePoint_zero : IsConstructiblePoint 0 :=
  .mem (Set.mem_insert _ _)

/-- The first standard basis point `(1, 0)` is a constructible point. -/
@[simp] theorem isConstructiblePoint_e0 : IsConstructiblePoint (WithLp.toLp 2 ![1, 0]) :=
  .mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- A real number `x : ℝ` is constructible if `(x, 0)` is a constructible point. -/
def IsConstructibleReal (x : ℝ) : Prop :=
  IsConstructiblePoint (WithLp.toLp 2 ![x, 0])

/-- Definitional unfolding of `IsConstructibleReal`. -/
theorem isConstructibleReal_def (x : ℝ) :
    IsConstructibleReal x = IsConstructiblePoint (WithLp.toLp 2 ![x, 0]) := rfl

/-- Unfolding equivalence for `IsConstructibleReal`. -/
theorem isConstructibleReal_iff {x : ℝ} :
    IsConstructibleReal x ↔ IsConstructiblePoint (WithLp.toLp 2 ![x, 0]) := Iff.rfl

/-- `0 : ℝ` is a constructible real number. -/
@[simp] theorem isConstructibleReal_zero : IsConstructibleReal 0 := by
  have hz : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := fin2_ext (by simp) (by simp)
  rw [isConstructibleReal_iff, hz]
  exact isConstructiblePoint_zero

/-- `1 : ℝ` is a constructible real number. -/
@[simp] theorem isConstructibleReal_one : IsConstructibleReal 1 :=
  isConstructiblePoint_e0

/-- A complex number `z : ℂ` is constructible if `(z.re, z.im)` is a constructible point. -/
def IsConstructibleComplex (z : ℂ) : Prop :=
  IsConstructiblePoint (WithLp.toLp 2 ![z.re, z.im])

/-- Definitional unfolding of `IsConstructibleComplex`. -/
theorem isConstructibleComplex_def (z : ℂ) :
    IsConstructibleComplex z = IsConstructiblePoint (WithLp.toLp 2 ![z.re, z.im]) := rfl

/-- Unfolding equivalence for `IsConstructibleComplex`. -/
theorem isConstructibleComplex_iff {z : ℂ} :
    IsConstructibleComplex z ↔ IsConstructiblePoint (WithLp.toLp 2 ![z.re, z.im]) := Iff.rfl

/-- `0 : ℂ` is a constructible complex number. -/
@[simp] theorem isConstructibleComplex_zero : IsConstructibleComplex 0 := by
  have hz : WithLp.toLp 2 ![((0 : ℂ)).re, ((0 : ℂ)).im] = 0 := fin2_ext (by simp) (by simp)
  rw [isConstructibleComplex_iff, hz]
  exact isConstructiblePoint_zero

/-- `1 : ℂ` is a constructible complex number. -/
@[simp] theorem isConstructibleComplex_one : IsConstructibleComplex 1 := by
  rw [isConstructibleComplex_iff]; simp

end ConstructibleDefs

/-! ### Section 2: Geometric Closures and Modern-Compass Equivalence -/

section GeometricClosures

variable {S : Set (EuclideanSpace ℝ (Fin 2))}

/-- Point reflection `2 • c - a` of a constructible point `a` across a constructible center
`c` is constructible. -/
theorem isConstructibleFrom_pointReflection {a c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hc : IsConstructibleFrom S c) :
    IsConstructibleFrom S (2 • c - a) := by
  by_cases hac : a = c
  · subst hac; simpa [two_smul]
  · refine .line_circle ha hc hc ha hac ?_ ?_
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨2, fin2_ext (by simp [AffineMap.lineMap_apply]; ring)
        (by simp [AffineMap.lineMap_apply]; ring)⟩
    · rw [Metric.mem_sphere]
      exact dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp; ring)

/-- Midpoint of two constructible points is constructible. -/
theorem isConstructibleFrom_midpoint {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b) :
    IsConstructibleFrom S (midpoint ℝ a b) := by
  by_cases hab : a = b
  · subst hab; simpa
  · set r := dist a b
    have hr : 0 < r := dist_pos.mpr hab
    set p := circleInterPos a b r r
    set q := circleInterNeg a b r r
    have hlo : |r - r| ≤ r := by simp [hr.le]
    have hhi : r ≤ r + r := by linarith
    have hp : IsConstructibleFrom S p :=
      .circle_circle ha hb hb ha hab
        (by rw [Metric.mem_sphere]; exact dist_circleInterPos_left hab hr.le hr.le hlo hhi)
        (by rw [Metric.mem_sphere, dist_comm b a]
            exact dist_circleInterPos_right hab hr.le hr.le hlo hhi)
    have hq : IsConstructibleFrom S q :=
      .circle_circle ha hb hb ha hab
        (by rw [Metric.mem_sphere]; exact dist_circleInterNeg_left hab hr.le hr.le hlo hhi)
        (by rw [Metric.mem_sphere, dist_comm b a]
            exact dist_circleInterNeg_right hab hr.le hr.le hlo hhi)
    have hdisc : 0 < r ^ 2 - ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) ^ 2 := by
      have : r ^ 2 - ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) ^ 2 = (3 / 4) * r ^ 2 := by
        field_simp [hr.ne']; ring
      rw [this]; positivity
    have hcp : 0 < planarCross (b - a) (p - a) := by
      rw [planarCross_circleInterPos hab r r, max_eq_right hdisc.le]
      exact mul_pos hr (Real.sqrt_pos.mpr hdisc)
    have hcq : planarCross (b - a) (q - a) < 0 := by
      rw [planarCross_circleInterNeg hab r r, max_eq_right hdisc.le]
      exact neg_lt_zero.mpr (mul_pos hr (Real.sqrt_pos.mpr hdisc))
    have hpq : p ≠ q := fun h ↦ by rw [h] at hcp; linarith
    have hspan : affineSpan ℝ {a, b} ≠ affineSpan ℝ {p, q} := by
      intro heq
      have hmem : p ∈ affineSpan ℝ {a, b} := heq ▸ left_mem_affineSpan_pair ℝ p q
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      have hz : planarCross (b - a) (p - a) = 0 := by
        rw [← ht, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right,
          planarCross_smul_right, planarCross_self, mul_zero]
      linarith
    refine .line_line ha hb hp hq hab hpq hspan ?_ ?_
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨2⁻¹, fin2_ext
        (by simp [AffineMap.lineMap_apply, fin2_midpoint_zero]; ring)
        (by simp [AffineMap.lineMap_apply, fin2_midpoint_one]; ring)⟩
    · have hmid : AffineMap.lineMap p q (2⁻¹ : ℝ) = midpoint ℝ a b := by
        dsimp [p, q]
        rw [AffineMap.lineMap_apply_module, circleInterPos_def, circleInterNeg_def]
        have hcoeff : ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) * r⁻¹ = 2⁻¹ := by
          field_simp [hr.ne']; ring
        have hd_eq : dist a b = r := rfl
        rw [hd_eq]
        refine fin2_ext ?_ ?_
        · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            fin2_midpoint_zero]
          linear_combination ((b 0 - a 0) * hcoeff)
        · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            fin2_midpoint_one]
          linear_combination ((b 1 - a 1) * hcoeff)
      exact hmid ▸ AffineMap.lineMap_mem_affineSpan_pair 2⁻¹ p q

/-- Parallelogram fourth vertex `a + b - c` of three constructible points is constructible. -/
theorem isConstructibleFrom_translate_add_sub {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b)
    (hc : IsConstructibleFrom S c) :
    IsConstructibleFrom S (a + b - c) := by
  have heq : 2 • midpoint ℝ a b - c = a + b - c :=
    fin2_ext (by simp [fin2_midpoint_zero]; ring) (by simp [fin2_midpoint_one]; ring)
  exact heq ▸ isConstructibleFrom_pointReflection hc (isConstructibleFrom_midpoint ha hb)

/-- Line-circle intersection using a modern compass (`Metric.sphere c (dist a b)` with
constructible `a, b, c`) produces a point constructible by collapsing compass. -/
theorem isConstructibleFrom_line_sphere_dist {u v c a b p : EuclideanSpace ℝ (Fin 2)}
    (hu : IsConstructibleFrom S u) (hv : IsConstructibleFrom S v)
    (hc : IsConstructibleFrom S c) (ha : IsConstructibleFrom S a)
    (hb : IsConstructibleFrom S b) (huv : u ≠ v) (hp1 : p ∈ affineSpan ℝ {u, v})
    (hp2 : p ∈ Metric.sphere c (dist a b)) :
    IsConstructibleFrom S p := by
  have hr : IsConstructibleFrom S (c + b - a) := isConstructibleFrom_translate_add_sub hc hb ha
  have hdist : dist c (c + b - a) = dist a b :=
    dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp; ring)
  exact .line_circle hu hv hc hr huv hp1 (hdist.symm ▸ hp2)

/-- Circle-circle intersection using two modern-compass circles `Metric.sphere c₁ (dist a₁ b₁)`
and `Metric.sphere c₂ (dist a₂ b₂)` produces a point constructible by collapsing compass. -/
theorem isConstructibleFrom_sphere_dist_sphere_dist
    {c₁ a₁ b₁ c₂ a₂ b₂ p : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : IsConstructibleFrom S c₁) (ha₁ : IsConstructibleFrom S a₁)
    (hb₁ : IsConstructibleFrom S b₁) (hc₂ : IsConstructibleFrom S c₂)
    (ha₂ : IsConstructibleFrom S a₂) (hb₂ : IsConstructibleFrom S b₂)
    (hne : c₁ ≠ c₂) (hp1 : p ∈ Metric.sphere c₁ (dist a₁ b₁))
    (hp2 : p ∈ Metric.sphere c₂ (dist a₂ b₂)) :
    IsConstructibleFrom S p := by
  have hr₁ : IsConstructibleFrom S (c₁ + b₁ - a₁) :=
    isConstructibleFrom_translate_add_sub hc₁ hb₁ ha₁
  have hr₂ : IsConstructibleFrom S (c₂ + b₂ - a₂) :=
    isConstructibleFrom_translate_add_sub hc₂ hb₂ ha₂
  have hd₁ : dist c₁ (c₁ + b₁ - a₁) = dist a₁ b₁ :=
    dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp; ring)
  have hd₂ : dist c₂ (c₂ + b₂ - a₂) = dist a₂ b₂ :=
    dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp; ring)
  exact .circle_circle hc₁ hr₁ hc₂ hr₂ hne (hd₁.symm ▸ hp1) (hd₂.symm ▸ hp2)

/-- The positive half-plane circle-circle intersection `circleInterPos c₁ c₂ (dist a₁ b₁)
(dist a₂ b₂)` is constructible whenever the triangle inequalities hold. -/
theorem isConstructibleFrom_circleInterPos {c₁ c₂ a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : IsConstructibleFrom S c₁) (hc₂ : IsConstructibleFrom S c₂)
    (ha₁ : IsConstructibleFrom S a₁) (hb₁ : IsConstructibleFrom S b₁)
    (ha₂ : IsConstructibleFrom S a₂) (hb₂ : IsConstructibleFrom S b₂)
    (hne : c₁ ≠ c₂) (hlo : |dist a₁ b₁ - dist a₂ b₂| ≤ dist c₁ c₂)
    (hhi : dist c₁ c₂ ≤ dist a₁ b₁ + dist a₂ b₂) :
    IsConstructibleFrom S (circleInterPos c₁ c₂ (dist a₁ b₁) (dist a₂ b₂)) :=
  isConstructibleFrom_sphere_dist_sphere_dist hc₁ ha₁ hb₁ hc₂ ha₂ hb₂ hne
    (dist_circleInterPos_left hne dist_nonneg dist_nonneg hlo hhi)
    (dist_circleInterPos_right hne dist_nonneg dist_nonneg hlo hhi)

/-- The negative half-plane circle-circle intersection `circleInterNeg c₁ c₂ (dist a₁ b₁)
(dist a₂ b₂)` is constructible whenever the triangle inequalities hold. -/
theorem isConstructibleFrom_circleInterNeg {c₁ c₂ a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : IsConstructibleFrom S c₁) (hc₂ : IsConstructibleFrom S c₂)
    (ha₁ : IsConstructibleFrom S a₁) (hb₁ : IsConstructibleFrom S b₁)
    (ha₂ : IsConstructibleFrom S a₂) (hb₂ : IsConstructibleFrom S b₂)
    (hne : c₁ ≠ c₂) (hlo : |dist a₁ b₁ - dist a₂ b₂| ≤ dist c₁ c₂)
    (hhi : dist c₁ c₂ ≤ dist a₁ b₁ + dist a₂ b₂) :
    IsConstructibleFrom S (circleInterNeg c₁ c₂ (dist a₁ b₁) (dist a₂ b₂)) :=
  isConstructibleFrom_sphere_dist_sphere_dist hc₁ ha₁ hb₁ hc₂ ha₂ hb₂ hne
    (dist_circleInterNeg_left hne dist_nonneg dist_nonneg hlo hhi)
    (dist_circleInterNeg_right hne dist_nonneg dist_nonneg hlo hhi)

/-- Orthogonal projection (foot of the perpendicular) from `c` onto the line through distinct
constructible points `a` and `b` is constructible. -/
theorem isConstructibleFrom_perp_foot {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b)
    (hc : IsConstructibleFrom S c) (hab : a ≠ b) :
    IsConstructibleFrom S (a + (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a)) := by
  set foot := a + (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a)
  have hnorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  by_cases hmem : c ∈ affineSpan ℝ {a, b}
  · obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have heq : foot = AffineMap.lineMap a b t := by
      dsimp [foot]
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hnorm), add_comm]
    exact heq ▸ hc
  · set r₁ := dist a c
    set r₂ := dist b c
    have hd : 0 < dist a b := dist_pos.mpr hab
    have hlo : |r₁ - r₂| ≤ dist a b := abs_dist_sub_le a b c
    have hhi : dist a b ≤ r₁ + r₂ := dist_triangle_right a b c
    have hc1 : dist c a = r₁ := dist_comm c a
    have hc2 : dist c b = r₂ := dist_comm c b
    set pPos := circleInterPos a b r₁ r₂
    set pNeg := circleInterNeg a b r₁ r₂
    have hpPos : IsConstructibleFrom S pPos :=
      .circle_circle ha hc hb hc hab
        (by rw [Metric.mem_sphere]
            exact dist_circleInterPos_left hab dist_nonneg dist_nonneg hlo hhi)
        (by rw [Metric.mem_sphere]
            exact dist_circleInterPos_right hab dist_nonneg dist_nonneg hlo hhi)
    have hpNeg : IsConstructibleFrom S pNeg :=
      .circle_circle ha hc hb hc hab
        (by rw [Metric.mem_sphere]
            exact dist_circleInterNeg_left hab dist_nonneg dist_nonneg hlo hhi)
        (by rw [Metric.mem_sphere]
            exact dist_circleInterNeg_right hab dist_nonneg dist_nonneg hlo hhi)
    have hmid : midpoint ℝ pPos pNeg = foot := by
      have hnum : dist a b ^ 2 + r₁ ^ 2 - r₂ ^ 2 = 2 * inner ℝ (c - a) (b - a) := by
        rw [fin2_dist_sq, show r₁ ^ 2 = dist a c ^ 2 from rfl,
          show r₂ ^ 2 = dist b c ^ 2 from rfl, fin2_dist_sq, fin2_dist_sq, fin2_inner]
        simp only [PiLp.sub_apply]; ring
      have hd2 : ‖b - a‖ ^ 2 = dist a b ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hsc : (dist a b ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist a b) * (dist a b)⁻¹ =
          inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2 := by
        rw [hnum, hd2]; field_simp [hd.ne']
      dsimp [pPos, pNeg, foot]
      rw [circleInterPos_def, circleInterNeg_def]
      refine fin2_ext ?_ ?_
      · simp only [fin2_midpoint_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (b 0 - a 0) * hsc
      · simp only [fin2_midpoint_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (b 1 - a 1) * hsc
    dsimp [pPos, pNeg] at hmid
    rcases eq_circleInterPos_or_circleInterNeg_of_dist_eq hab hc1 hc2 with hpos | hneg
    · have hmid' : midpoint ℝ c pNeg = foot := hpos ▸ hmid
      exact hmid' ▸ isConstructibleFrom_midpoint hc hpNeg
    · have hmid' : midpoint ℝ pPos c = foot := hneg ▸ hmid
      rw [midpoint_comm] at hmid'
      exact hmid' ▸ isConstructibleFrom_midpoint hc hpPos

/-- Reflection of `c` across the line `affineSpan ℝ {a, b}` (`a ≠ b`) is constructible. -/
theorem isConstructibleFrom_reflect_line {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b)
    (hc : IsConstructibleFrom S c) (hab : a ≠ b) :
    IsConstructibleFrom S
      (2 • (a + (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a)) - c) :=
  isConstructibleFrom_pointReflection hc (isConstructibleFrom_perp_foot ha hb hc hab)

/-- Given distinct constructible points `a, b` and a constructible point `c`, there exists a
constructible point `d ≠ c` on the line through `c` perpendicular to `b - a`. -/
theorem isConstructibleFrom_exists_perp {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b)
    (hc : IsConstructibleFrom S c) (hab : a ≠ b) :
    ∃ d : EuclideanSpace ℝ (Fin 2), d ≠ c ∧ inner ℝ (d - c) (b - a) = 0 ∧
      IsConstructibleFrom S d := by
  by_cases hmem : c ∈ affineSpan ℝ {a, b}
  · set p₀ := if c = a then b else a
    have hp₀ : IsConstructibleFrom S p₀ := by dsimp [p₀]; split_ifs <;> assumption
    have hp₀_ne : p₀ ≠ c := by
      dsimp [p₀]; split_ifs with h <;> [exact h ▸ hab.symm; exact Ne.symm h]
    set p₁ := 2 • c - p₀
    have hp₁ : IsConstructibleFrom S p₁ := isConstructibleFrom_pointReflection hp₀ hc
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hp₀_ne (by
      have : p₁ = 2 • c - p₀ := rfl
      rw [← h] at this
      exact fin2_ext (by have := congr_arg (fun z ↦ z 0) this; simp at this; linarith)
        (by have := congr_arg (fun z ↦ z 1) this; simp at this; linarith))
    set r := dist p₀ p₁
    have hr : 0 < r := dist_pos.mpr hp₀₁
    set q := circleInterPos p₀ p₁ r r
    have hlo : |r - r| ≤ r := by simp [hr.le]
    have hhi : r ≤ r + r := by linarith
    have hq : IsConstructibleFrom S q :=
      .circle_circle hp₀ hp₁ hp₁ hp₀ hp₀₁
        (by rw [Metric.mem_sphere]; exact dist_circleInterPos_left hp₀₁ hr.le hr.le hlo hhi)
        (by rw [Metric.mem_sphere, dist_comm p₁ p₀]
            exact dist_circleInterPos_right hp₀₁ hr.le hr.le hlo hhi)
    have hc_mid : c = midpoint ℝ p₀ p₁ :=
      fin2_ext (by simp [p₁, fin2_midpoint_zero]) (by simp [p₁, fin2_midpoint_one])
    have hq_sub : q - c =
        Real.sqrt (max 0 (r ^ 2 - ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) ^ 2)) •
          rot90 (r⁻¹ • (p₁ - p₀)) := by
      rw [hc_mid]
      dsimp [q]
      rw [circleInterPos_def]
      have hsc : (r ^ 2 + r ^ 2 - r ^ 2) / (2 * r) * r⁻¹ = 2⁻¹ := by
        field_simp [hr.ne']; ring
      have hr_eq : dist p₀ p₁ = r := rfl
      rw [hr_eq]
      refine fin2_ext ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          fin2_midpoint_zero]
        linear_combination (p₁ 0 - p₀ 0) * hsc
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          fin2_midpoint_one]
        linear_combination (p₁ 1 - p₀ 1) * hsc
    have hdisc : 0 < r ^ 2 - ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) ^ 2 := by
      have : r ^ 2 - ((r ^ 2 + r ^ 2 - r ^ 2) / (2 * r)) ^ 2 = (3 / 4) * r ^ 2 := by
        field_simp [hr.ne']; ring
      rw [this]; positivity
    have hq_ne : q ≠ c := by
      intro hq_eq
      have h0 : q - c = 0 := sub_eq_zero.mpr hq_eq
      rw [hq_sub, max_eq_right hdisc.le, smul_eq_zero] at h0
      rcases h0 with hrt | hrot
      · exact (Real.sqrt_pos.mpr hdisc).ne' hrt
      · have hnorm : ‖rot90 (r⁻¹ • (p₁ - p₀))‖ = ‖r⁻¹ • (p₁ - p₀)‖ := norm_rot90 _
        rw [hrot, norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          ← dist_eq_norm, dist_comm p₁ p₀, inv_mul_cancel₀ hr.ne'] at hnorm
        norm_num at hnorm
    obtain ⟨t₀, ht₀⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have hp₀_mem : p₀ ∈ affineSpan ℝ {a, b} := by
      dsimp [p₀]; split_ifs
      · exact right_mem_affineSpan_pair ℝ a b
      · exact left_mem_affineSpan_pair ℝ a b
    obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₀_mem
    have hperp : inner ℝ (q - c) (b - a) = 0 := by
      have hp10 : p₁ - p₀ = (2 : ℝ) • (c - p₀) := by dsimp [p₁]; module
      have hcp0 : c - p₀ = (t₀ - t₁) • (b - a) := by
        rw [← ht₀, ← ht₁, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
        simp only [vadd_eq_add, vsub_eq_sub]; module
      rw [hq_sub, hp10, hcp0, smul_smul, smul_smul, rot90_smul, real_inner_smul_left,
        real_inner_smul_left, inner_rot90_self, mul_zero, mul_zero]
    exact ⟨q, hq_ne, hperp, hq⟩
  · set foot := a + (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a)
    have hfoot : IsConstructibleFrom S foot := isConstructibleFrom_perp_foot ha hb hc hab
    have hmem_foot : foot ∈ affineSpan ℝ {a, b} := by
      have hlin : AffineMap.lineMap a b (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) = foot := by
        dsimp [foot]; rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]
      exact hlin ▸ AffineMap.lineMap_mem_affineSpan_pair _ a b
    have hne : foot ≠ c := fun h ↦ hmem (h ▸ hmem_foot)
    have hnorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
    have hperp : inner ℝ (foot - c) (b - a) = 0 := by
      dsimp [foot]
      rw [show a + (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a) - c =
        (inner ℝ (c - a) (b - a) / ‖b - a‖ ^ 2) • (b - a) - (c - a) by abel,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnorm), sub_self]
    exact ⟨foot, hne, hperp, hfoot⟩

/-- A point `c + (b - a)` determining the line through `c` parallel to `affineSpan ℝ {a, b}`
is constructible. -/
theorem isConstructibleFrom_parallel {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b)
    (hc : IsConstructibleFrom S c) :
    IsConstructibleFrom S (c + (b - a)) := by
  have heq : c + b - a = c + (b - a) := add_sub_assoc c b a
  exact heq ▸ isConstructibleFrom_translate_add_sub hc hb ha

section OriginSeed

variable (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S)

include h0

/-- Sum of two constructible points is constructible when `0 ∈ S`. -/
theorem isConstructibleFrom_add {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b) :
    IsConstructibleFrom S (a + b) := by
  simpa using isConstructibleFrom_translate_add_sub ha hb (.mem h0)

/-- Negation of a constructible point is constructible when `0 ∈ S`. -/
theorem isConstructibleFrom_neg {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) : IsConstructibleFrom S (-a) := by
  simpa using isConstructibleFrom_pointReflection ha (.mem h0)

/-- Difference of two constructible points is constructible when `0 ∈ S`. -/
theorem isConstructibleFrom_sub {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) (hb : IsConstructibleFrom S b) :
    IsConstructibleFrom S (a - b) := by
  simpa [sub_eq_add_neg] using isConstructibleFrom_translate_add_sub (.mem h0) ha hb

end OriginSeed

section StandardSeed

variable (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S)
variable (he0 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ S)

include h0 he0

/-- `(-1, 0)` is constructible from any seed set containing `(0, 0)` and `(1, 0)`. -/
theorem isConstructibleFrom_neg_e0 :
    IsConstructibleFrom S (WithLp.toLp 2 ![(-1 : ℝ), 0]) := by
  have heq : 2 • (0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0] =
      WithLp.toLp 2 ![(-1 : ℝ), 0] :=
    fin2_ext (by simp) (by simp)
  exact heq ▸ isConstructibleFrom_pointReflection (.mem he0) (.mem h0)

/-- `(0, 1)` is constructible from any seed set containing `(0, 0)` and `(1, 0)`. -/
theorem isConstructibleFrom_e1 :
    IsConstructibleFrom S (WithLp.toLp 2 ![(0 : ℝ), 1]) := by
  set e0 := WithLp.toLp 2 ![(1 : ℝ), 0]
  set negE0 := WithLp.toLp 2 ![(-1 : ℝ), 0]
  set pPos := WithLp.toLp 2 ![0, Real.sqrt 3]
  set pNeg := WithLp.toLp 2 ![0, -Real.sqrt 3]
  set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hneg : IsConstructibleFrom S negE0 := isConstructibleFrom_neg_e0 h0 he0
  have hne_axes : e0 ≠ negE0 := fun h ↦ by
    have := congr_arg (fun z ↦ z 0) h; simp [e0, negE0] at this; norm_num at this
  have hpPos : IsConstructibleFrom S pPos := by
    refine .circle_circle (.mem he0) hneg hneg (.mem he0) hne_axes ?_ ?_
    · rw [Metric.mem_sphere]
      refine dist_eq_of_sq_eq ?_
      rw [fin2_dist_sq, fin2_dist_sq]
      simp [e0, negE0, pPos]; norm_num
    · rw [Metric.mem_sphere]
      refine dist_eq_of_sq_eq ?_
      rw [fin2_dist_sq, fin2_dist_sq]
      simp [e0, negE0, pPos]; norm_num
  have hpNeg : IsConstructibleFrom S pNeg := by
    refine .circle_circle (.mem he0) hneg hneg (.mem he0) hne_axes ?_ ?_
    · rw [Metric.mem_sphere]
      refine dist_eq_of_sq_eq ?_
      rw [fin2_dist_sq, fin2_dist_sq]
      simp [e0, negE0, pNeg]; norm_num
    · rw [Metric.mem_sphere]
      refine dist_eq_of_sq_eq ?_
      rw [fin2_dist_sq, fin2_dist_sq]
      simp [e0, negE0, pNeg]; norm_num
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hp_ne : pPos ≠ pNeg := fun h ↦ by
    have := congr_arg (fun z ↦ z 1) h; simp [pPos, pNeg] at this; linarith
  have he1_span : e1 ∈ affineSpan ℝ {pPos, pNeg} := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(Real.sqrt 3 - 1) / (2 * Real.sqrt 3), fin2_ext ?_ ?_⟩
    · simp [AffineMap.lineMap_apply, pPos, pNeg, e1]
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pPos, pNeg, e1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hs3.ne']; ring
  have he1_sph : e1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (dist 0 e0) := by
    rw [Metric.mem_sphere]
    exact dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp [e0, e1])
  exact .line_circle hpPos hpNeg (.mem h0) (.mem he0) hp_ne he1_span he1_sph

/-- Constructible points from `{(0, 0), (1, 0)}` are closed under `WithLp.toLp 2 ![·, 0]`
coordinate extraction. -/
private lemma isConstructibleFrom_coord_x {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) :
    IsConstructibleFrom S (WithLp.toLp 2 ![a 0, 0]) := by
  set e0 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e0 := fun h ↦ by
    have := congr_arg (fun z ↦ z 0) h; simp [e0] at this
  have hfoot := isConstructibleFrom_perp_foot (.mem h0) (.mem he0) ha hne
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) +
      (inner ℝ (a - 0) (e0 - 0) / ‖e0 - 0‖ ^ 2) • (e0 - 0) =
      WithLp.toLp 2 ![a 0, 0] := by
    rw [sub_zero, sub_zero, fin2_inner, fin2_norm_sq]
    refine fin2_ext ?_ ?_ <;> simp [e0]
  exact heq ▸ hfoot

private lemma isConstructibleFrom_coord_y_axis {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) :
    IsConstructibleFrom S (WithLp.toLp 2 ![0, a 1]) := by
  set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he1 := isConstructibleFrom_e1 h0 he0
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e1 := fun h ↦ by
    have := congr_arg (fun z ↦ z 1) h; simp [e1] at this
  have hfoot := isConstructibleFrom_perp_foot (.mem h0) he1 ha hne
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) +
      (inner ℝ (a - 0) (e1 - 0) / ‖e1 - 0‖ ^ 2) • (e1 - 0) =
      WithLp.toLp 2 ![0, a 1] := by
    rw [sub_zero, sub_zero, fin2_inner, fin2_norm_sq]
    refine fin2_ext ?_ ?_ <;> simp [e1]
  exact heq ▸ hfoot

/-- Transferring a point on the `y`-axis `(0, y)` onto `(y, 0)` on the `x`-axis. -/
private lemma isConstructibleFrom_x_axis_of_y_axis {y : ℝ}
    (hy : IsConstructibleFrom S (WithLp.toLp 2 ![0, y])) :
    IsConstructibleFrom S (WithLp.toLp 2 ![y, 0]) := by
  set e0 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e0 := fun h ↦ by
    have := congr_arg (fun z ↦ z 0) h; simp [e0] at this
  refine .line_circle (.mem h0) (.mem he0) (.mem h0) hy hne ?_ ?_
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨y, fin2_ext (by simp [AffineMap.lineMap_apply, e0])
      (by simp [AffineMap.lineMap_apply, e0])⟩
  · rw [Metric.mem_sphere]
    exact dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp)

/-- Transferring a point on the `x`-axis `(y, 0)` onto `(0, y)` on the `y`-axis. -/
private lemma isConstructibleFrom_y_axis_of_x_axis {y : ℝ}
    (hy : IsConstructibleFrom S (WithLp.toLp 2 ![y, 0])) :
    IsConstructibleFrom S (WithLp.toLp 2 ![0, y]) := by
  set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he1 := isConstructibleFrom_e1 h0 he0
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e1 := fun h ↦ by
    have := congr_arg (fun z ↦ z 1) h; simp [e1] at this
  refine .line_circle (.mem h0) he1 (.mem h0) hy hne ?_ ?_
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨y, fin2_ext (by simp [AffineMap.lineMap_apply])
      (by simp [AffineMap.lineMap_apply])⟩
  · rw [Metric.mem_sphere]
    exact dist_eq_of_sq_eq (by rw [fin2_dist_sq, fin2_dist_sq]; simp)

/-- Quarter-turn rotation `rot90 a` of a constructible point `a` is constructible when
`{0, (1, 0)} ⊆ S`. -/
theorem isConstructibleFrom_rot90 {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructibleFrom S a) : IsConstructibleFrom S (rot90 a) := by
  have hx :=
    isConstructibleFrom_x_axis_of_y_axis h0 he0 (isConstructibleFrom_coord_y_axis h0 he0 ha)
  have hy := isConstructibleFrom_y_axis_of_x_axis h0 he0 (isConstructibleFrom_coord_x h0 he0 ha)
  have heq : -(WithLp.toLp 2 ![a 1, 0]) + WithLp.toLp 2 ![0, a 0] = rot90 a :=
    fin2_ext (by simp [rot90_apply_zero]) (by simp [rot90_apply_one])
  exact heq ▸ isConstructibleFrom_add h0 (isConstructibleFrom_neg h0 hx) hy

end StandardSeed

/-- `(-1, 0)` is a constructible point. -/
theorem isConstructiblePoint_neg_e0 :
    IsConstructiblePoint (WithLp.toLp 2 ![(-1 : ℝ), 0]) :=
  isConstructibleFrom_neg_e0 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `(0, 1)` is a constructible point. -/
theorem isConstructiblePoint_e1 :
    IsConstructiblePoint (WithLp.toLp 2 ![(0 : ℝ), 1]) :=
  isConstructibleFrom_e1 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Sum of two constructible points is constructible. -/
theorem isConstructiblePoint_add {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) (hb : IsConstructiblePoint b) :
    IsConstructiblePoint (a + b) :=
  isConstructibleFrom_add (Set.mem_insert _ _) ha hb

/-- Negation of a constructible point is constructible. -/
theorem isConstructiblePoint_neg {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) : IsConstructiblePoint (-a) :=
  isConstructibleFrom_neg (Set.mem_insert _ _) ha

/-- Difference of two constructible points is constructible. -/
theorem isConstructiblePoint_sub {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) (hb : IsConstructiblePoint b) :
    IsConstructiblePoint (a - b) :=
  isConstructibleFrom_sub (Set.mem_insert _ _) ha hb

/-- Quarter-turn `rot90 a` of a constructible point `a` is constructible. -/
theorem isConstructiblePoint_rot90 {a : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) : IsConstructiblePoint (rot90 a) :=
  isConstructibleFrom_rot90 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ha

/-- Midpoint of two constructible points is constructible. -/
theorem isConstructiblePoint_midpoint {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) (hb : IsConstructiblePoint b) :
    IsConstructiblePoint (midpoint ℝ a b) :=
  isConstructibleFrom_midpoint ha hb

/-- Point reflection `2 • c - a` of constructible points is constructible. -/
theorem isConstructiblePoint_pointReflection {a c : EuclideanSpace ℝ (Fin 2)}
    (ha : IsConstructiblePoint a) (hc : IsConstructiblePoint c) :
    IsConstructiblePoint (2 • c - a) :=
  isConstructibleFrom_pointReflection ha hc

/-- A point `p ∈ ℝ²` is constructible if and only if both coordinates `p 0` and `p 1` are
constructible real numbers. -/
theorem isConstructiblePoint_iff_coord (p : EuclideanSpace ℝ (Fin 2)) :
    IsConstructiblePoint p ↔ IsConstructibleReal (p 0) ∧ IsConstructibleReal (p 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({0, WithLp.toLp 2 ![(1 : ℝ), 0]} : Set _) :=
    Set.mem_insert _ _
  have he0 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ ({0, WithLp.toLp 2 ![(1 : ℝ), 0]} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  refine ⟨fun hp ↦ ⟨isConstructibleFrom_coord_x h0 he0 hp,
    isConstructibleFrom_x_axis_of_y_axis h0 he0 (isConstructibleFrom_coord_y_axis h0 he0 hp)⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  have hy_axis := isConstructibleFrom_y_axis_of_x_axis h0 he0 hy
  have heq : WithLp.toLp 2 ![p 0, 0] + WithLp.toLp 2 ![0, p 1] = p :=
    fin2_ext (by simp) (by simp)
  exact heq ▸ isConstructiblePoint_add hx hy_axis

end GeometricClosures

/-! ### Section 3: Field and Square-Root Closure -/

section AlgebraicClosure

/-- Sum of two constructible real numbers is constructible. -/
theorem isConstructibleReal_add {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x + y) := by
  have heq : WithLp.toLp 2 ![x, 0] + WithLp.toLp 2 ![y, 0] = WithLp.toLp 2 ![x + y, 0] :=
    fin2_ext (by simp) (by simp)
  rw [isConstructibleReal_iff, ← heq]
  exact isConstructiblePoint_add hx hy

/-- Negation of a constructible real number is constructible. -/
theorem isConstructibleReal_neg {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal (-x) := by
  have heq : -(WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![-x, 0] :=
    fin2_ext (by simp) (by simp)
  rw [isConstructibleReal_iff, ← heq]
  exact isConstructiblePoint_neg hx

/-- Difference of two constructible real numbers is constructible. -/
theorem isConstructibleReal_sub {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x - y) := by
  rw [sub_eq_add_neg]; exact isConstructibleReal_add hx (isConstructibleReal_neg hy)

/-- Product of two constructible real numbers is constructible. -/
theorem isConstructibleReal_mul {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x * y) := by
  have hy_axis : IsConstructiblePoint (WithLp.toLp 2 ![0, y]) :=
    (isConstructiblePoint_iff_coord _).mpr ⟨isConstructibleReal_zero, hy⟩
  set p₁ := WithLp.toLp 2 ![x, 0]
  set p₂ := WithLp.toLp 2 ![x - 1, y]
  have hp₂_eq : p₁ + WithLp.toLp 2 ![0, y] - WithLp.toLp 2 ![1, 0] = p₂ :=
    fin2_ext (by simp [p₁, p₂]) (by simp [p₁, p₂])
  have hp₂ : IsConstructiblePoint p₂ :=
    hp₂_eq ▸ isConstructibleFrom_translate_add_sub hx hy_axis isConstructiblePoint_e0
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
    have := congr_arg (fun z ↦ z 0) h; simp [p₁, p₂] at this; linarith
  set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hne_y : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e1 := fun h ↦ by
    have := congr_arg (fun z ↦ z 1) h; simp [e1] at this
  have hspan : affineSpan ℝ {p₁, p₂} ≠ affineSpan ℝ {0, e1} := by
    intro heq
    have hmem1 : p₁ ∈ affineSpan ℝ {0, e1} := heq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hmem2 : p₂ ∈ affineSpan ℝ {0, e1} := heq ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem1
    obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem2
    have h0a := congr_arg (fun z ↦ z 0) ht₁
    have h0b := congr_arg (fun z ↦ z 0) ht₂
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, sub_zero, e1, p₁, p₂, Matrix.cons_val_zero] at h0a h0b
    linarith
  set q := WithLp.toLp 2 ![0, x * y]
  have hq1 : q ∈ affineSpan ℝ {p₁, p₂} := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨x, fin2_ext (by simp [AffineMap.lineMap_apply, p₁, p₂, q])
      (by simp [AffineMap.lineMap_apply, p₁, p₂, q])⟩
  have hq2 : q ∈ affineSpan ℝ {0, e1} := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨x * y, fin2_ext (by simp [AffineMap.lineMap_apply, e1, q])
      (by simp [AffineMap.lineMap_apply, e1, q])⟩
  have hq : IsConstructiblePoint q :=
    .line_line hx hp₂ isConstructiblePoint_zero isConstructiblePoint_e1 hp₁₂ hne_y hspan hq1 hq2
  exact ((isConstructiblePoint_iff_coord q).mp hq).2

/-- Multiplicative inverse of a constructible real number is constructible. -/
theorem isConstructibleReal_inv {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleReal x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · set p₁ := WithLp.toLp 2 ![(1 : ℝ), 0]
    set p₂ := WithLp.toLp 2 ![1 - x, 1]
    have hp₂_eq : p₁ + WithLp.toLp 2 ![(0 : ℝ), 1] - WithLp.toLp 2 ![x, 0] = p₂ :=
      fin2_ext (by simp [p₁, p₂]) (by simp [p₁, p₂])
    have hp₂ : IsConstructiblePoint p₂ :=
      hp₂_eq ▸ isConstructibleFrom_translate_add_sub isConstructiblePoint_e0
        isConstructiblePoint_e1 hx
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hx0 (by
      have := congr_arg (fun z ↦ z 0) h; simp [p₁, p₂] at this; linarith)
    set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hne_y : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e1 := fun h ↦ by
      have := congr_arg (fun z ↦ z 1) h; simp [e1] at this
    have hspan : affineSpan ℝ {p₁, p₂} ≠ affineSpan ℝ {0, e1} := by
      intro heq
      have hmem : p₁ ∈ affineSpan ℝ {0, e1} := heq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      have h0 := congr_arg (fun z ↦ z 0) ht
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero, e1, p₁,
        Matrix.cons_val_zero] at h0
      norm_num at h0
    set q := WithLp.toLp 2 ![0, x⁻¹]
    have hq1 : q ∈ affineSpan ℝ {p₁, p₂} := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨x⁻¹, fin2_ext ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, p₁, p₂, q, Matrix.cons_val_zero]
        field_simp [hx0]; ring
      · simp [AffineMap.lineMap_apply, p₁, p₂, q]
    have hq2 : q ∈ affineSpan ℝ {0, e1} := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨x⁻¹, fin2_ext (by simp [AffineMap.lineMap_apply, e1, q])
        (by simp [AffineMap.lineMap_apply, e1, q])⟩
    have hq : IsConstructiblePoint q :=
      .line_line isConstructiblePoint_e0 hp₂ isConstructiblePoint_zero isConstructiblePoint_e1
        hp₁₂ hne_y hspan hq1 hq2
    exact ((isConstructiblePoint_iff_coord q).mp hq).2

/-- Quotient of two constructible real numbers is constructible. -/
theorem isConstructibleReal_div {x y : ℝ} (hx : IsConstructibleReal x)
    (hy : IsConstructibleReal y) : IsConstructibleReal (x / y) := by
  rw [div_eq_mul_inv]; exact isConstructibleReal_mul hx (isConstructibleReal_inv hy)

/-- Every natural number cast to `ℝ` is constructible. -/
theorem isConstructibleReal_natCast (n : ℕ) : IsConstructibleReal (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simpa only [Nat.cast_succ] using isConstructibleReal_add ih isConstructibleReal_one

/-- Every integer cast to `ℝ` is constructible. -/
theorem isConstructibleReal_intCast (n : ℤ) : IsConstructibleReal (n : ℝ) := by
  cases n with
  | ofNat k => simpa using isConstructibleReal_natCast k
  | negSucc k =>
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using
      isConstructibleReal_neg (isConstructibleReal_natCast (k + 1))

/-- Every rational number cast to `ℝ` is constructible. -/
theorem isConstructibleReal_ratCast (q : ℚ) : IsConstructibleReal (q : ℝ) := by
  rw [Rat.cast_def]
  exact isConstructibleReal_div (isConstructibleReal_intCast q.num)
    (isConstructibleReal_natCast q.den)

/-- Square root `Real.sqrt x` of a nonnegative constructible real `x` is constructible. -/
theorem isConstructibleReal_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx : IsConstructibleReal x) :
    IsConstructibleReal (Real.sqrt x) := by
  set m := midpoint ℝ (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![x, 0])
  have hm : IsConstructiblePoint m := isConstructiblePoint_midpoint isConstructiblePoint_neg_e0 hx
  set e1 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hne_y : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e1 := fun h ↦ by
    have := congr_arg (fun z ↦ z 1) h; simp [e1] at this
  set q := WithLp.toLp 2 ![0, Real.sqrt x]
  have hq1 : q ∈ affineSpan ℝ {0, e1} := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨Real.sqrt x, fin2_ext (by simp [AffineMap.lineMap_apply, e1, q])
      (by simp [AffineMap.lineMap_apply, e1, q])⟩
  have hq2 : q ∈ Metric.sphere m (dist m (WithLp.toLp 2 ![x, 0])) := by
    rw [Metric.mem_sphere]
    refine dist_eq_of_sq_eq ?_
    rw [fin2_dist_sq, fin2_dist_sq]
    simp only [m, fin2_midpoint_zero, fin2_midpoint_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, q, zero_sub, sub_zero]
    norm_num; rw [Real.sq_sqrt hx0]; ring
  have hq : IsConstructiblePoint q :=
    .line_circle isConstructiblePoint_zero isConstructiblePoint_e1 hm hx hne_y hq1 hq2
  exact ((isConstructiblePoint_iff_coord q).mp hq).2

/-- The subfield `constructibleReals : Subfield ℝ` of constructible real numbers. -/
def constructibleReals : Subfield ℝ where
  carrier := {x : ℝ | IsConstructibleReal x}
  zero_mem' := isConstructibleReal_zero
  one_mem' := isConstructibleReal_one
  add_mem' := isConstructibleReal_add
  neg_mem' := isConstructibleReal_neg
  mul_mem' := isConstructibleReal_mul
  inv_mem' _ hx := isConstructibleReal_inv hx

/-- Membership criterion for `constructibleReals`. -/
@[simp] theorem mem_constructibleReals_iff {x : ℝ} :
    x ∈ constructibleReals ↔ IsConstructibleReal x := Iff.rfl

/-- A complex number `z` is constructible iff its real and imaginary parts are constructible
reals. -/
theorem isConstructibleComplex_iff_re_im (z : ℂ) :
    IsConstructibleComplex z ↔ IsConstructibleReal z.re ∧ IsConstructibleReal z.im := by
  simp [isConstructibleComplex_iff, isConstructiblePoint_iff_coord]

/-- The imaginary unit `Complex.I` is constructible. -/
theorem isConstructibleComplex_I : IsConstructibleComplex Complex.I :=
  (isConstructibleComplex_iff_re_im _).mpr ⟨by simp, by simp⟩

/-- Real cast `((x : ℝ) : ℂ)` is a constructible complex number iff `x` is a constructible
real. -/
theorem isConstructibleComplex_ofReal_iff (x : ℝ) :
    IsConstructibleComplex (x : ℂ) ↔ IsConstructibleReal x := by
  simp [isConstructibleComplex_iff_re_im]

/-- Every constructible real number casts to a constructible complex number. -/
theorem isConstructibleComplex_ofReal {x : ℝ} (hx : IsConstructibleReal x) :
    IsConstructibleComplex (x : ℂ) :=
  (isConstructibleComplex_ofReal_iff x).mpr hx

/-- Sum of two constructible complex numbers is constructible. -/
theorem isConstructibleComplex_add {z w : ℂ} (hz : IsConstructibleComplex z)
    (hw : IsConstructibleComplex w) : IsConstructibleComplex (z + w) := by
  rw [isConstructibleComplex_iff_re_im] at hz hw ⊢
  exact ⟨isConstructibleReal_add hz.1 hw.1, isConstructibleReal_add hz.2 hw.2⟩

/-- Negation of a constructible complex number is constructible. -/
theorem isConstructibleComplex_neg {z : ℂ} (hz : IsConstructibleComplex z) :
    IsConstructibleComplex (-z) := by
  rw [isConstructibleComplex_iff_re_im] at hz ⊢
  exact ⟨isConstructibleReal_neg hz.1, isConstructibleReal_neg hz.2⟩

/-- Difference of two constructible complex numbers is constructible. -/
theorem isConstructibleComplex_sub {z w : ℂ} (hz : IsConstructibleComplex z)
    (hw : IsConstructibleComplex w) : IsConstructibleComplex (z - w) := by
  rw [sub_eq_add_neg]; exact isConstructibleComplex_add hz (isConstructibleComplex_neg hw)

/-- Product of two constructible complex numbers is constructible. -/
theorem isConstructibleComplex_mul {z w : ℂ} (hz : IsConstructibleComplex z)
    (hw : IsConstructibleComplex w) : IsConstructibleComplex (z * w) := by
  rw [isConstructibleComplex_iff_re_im] at hz hw ⊢
  simp only [Complex.mul_re, Complex.mul_im]
  exact ⟨isConstructibleReal_sub (isConstructibleReal_mul hz.1 hw.1)
      (isConstructibleReal_mul hz.2 hw.2),
    isConstructibleReal_add (isConstructibleReal_mul hz.1 hw.2)
      (isConstructibleReal_mul hz.2 hw.1)⟩

/-- Multiplicative inverse of a constructible complex number is constructible. -/
theorem isConstructibleComplex_inv {z : ℂ} (hz : IsConstructibleComplex z) :
    IsConstructibleComplex z⁻¹ := by
  rw [isConstructibleComplex_iff_re_im] at hz ⊢
  have hnorm : IsConstructibleReal (z.re * z.re + z.im * z.im) :=
    isConstructibleReal_add (isConstructibleReal_mul hz.1 hz.1)
      (isConstructibleReal_mul hz.2 hz.2)
  have hre : z⁻¹.re = z.re / (z.re * z.re + z.im * z.im) := by
    simp [Complex.inv_re, Complex.normSq_apply]
  have him : z⁻¹.im = -z.im / (z.re * z.re + z.im * z.im) := by
    simp [Complex.inv_im, Complex.normSq_apply]
  rw [hre, him]
  exact ⟨isConstructibleReal_div hz.1 hnorm,
    isConstructibleReal_div (isConstructibleReal_neg hz.2) hnorm⟩

/-- Quotient of two constructible complex numbers is constructible. -/
theorem isConstructibleComplex_div {z w : ℂ} (hz : IsConstructibleComplex z)
    (hw : IsConstructibleComplex w) : IsConstructibleComplex (z / w) := by
  rw [div_eq_mul_inv]; exact isConstructibleComplex_mul hz (isConstructibleComplex_inv hw)

/-- Complex conjugate of a constructible complex number is constructible. -/
theorem isConstructibleComplex_conj {z : ℂ} (hz : IsConstructibleComplex z) :
    IsConstructibleComplex (starRingEnd ℂ z) := by
  rw [isConstructibleComplex_iff_re_im] at hz ⊢
  simpa using ⟨hz.1, isConstructibleReal_neg hz.2⟩

/-- Natural-number power of a constructible complex number is constructible. -/
theorem isConstructibleComplex_pow {z : ℂ} (hz : IsConstructibleComplex z) (n : ℕ) :
    IsConstructibleComplex (z ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact isConstructibleComplex_mul ih hz

/-- Every natural number cast to `ℂ` is constructible. -/
theorem isConstructibleComplex_natCast (n : ℕ) : IsConstructibleComplex (n : ℂ) := by
  simpa using isConstructibleComplex_ofReal (isConstructibleReal_natCast n)

/-- Every integer cast to `ℂ` is constructible. -/
theorem isConstructibleComplex_intCast (n : ℤ) : IsConstructibleComplex (n : ℂ) := by
  simpa using isConstructibleComplex_ofReal (isConstructibleReal_intCast n)

/-- Every rational number cast to `ℂ` is constructible. -/
theorem isConstructibleComplex_ratCast (q : ℚ) : IsConstructibleComplex (q : ℂ) := by
  simpa using isConstructibleComplex_ofReal (isConstructibleReal_ratCast q)

end AlgebraicClosure

end EuclideanGeometry
