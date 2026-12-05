module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.TFAE
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Existence Criterion for Hyperbolic Triangles and Compact Tetrahedra

Intrinsic existence theory for hyperbolic triangles and compact hyperbolic tetrahedra on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))` in terms of prescribed edge lengths
`(l01, l02, l03, l12, l13, l23)` pivoted along edge `0-1`.

## Main declarations

- `IsTriangleSides`, `IsStrictTriangleSides`: weak/strict triangle side predicates, `|b - c|` forms,
  symmetry, and positive/boundary/negative witnesses.
- `hingeRadical`: symmetric polynomial, `(cosh c - cosh (a - b)) * (cosh (a + b) - cosh c)` and
  four-`sinh` factorizations, sign criteria (`hingeRadical_nonneg_iff`, `hingeRadical_pos_iff`),
  and `literal_split_radicand_neg_of_strict`.
- `hingeX`, `hingeY`, `hingeCenter`, `hingeAmplitude`, `minOppEdge`, `maxOppEdge`: hinge
  coordinates, center, amplitude, and extremal opposite edge lengths.
- `edgeCosMatrix`, `hyperboloidCoordMatrix`, `det_edgeCosMatrix_cosh_eq_hinge`,
  `det_edgeCosMatrix_of_hyperboloid`, `det_edgeCosMatrix_lt_zero_iff_linearIndependent`: `4 × 4`
  edge cosine matrix, quadratic factorization, `det E = -(det V)^2`, and linear independence.
- `hingedTetrahedron`: global `Hyperboloid.parametrization` realization with opposite-edge law,
  spherical cosine law, extremal angle identities, and linear independence characterization.
- `exists_hyperboloid_triangle_iff_weak`, `exists_noncollinear_hyperboloid_triangle_iff_strict`,
  `exists_linearIndependent_hyperboloid_iff_strict_hinge`,
  `exists_linearIndependent_hyperboloid_tfae`, `exists_hyperboloid_iff_weak_hinge`,
  `exists_hyperboloid_iff_of_l01_eq_zero`, `exists_hyperboloid_iff_all`: complete realizability.
-/

public section

open scoped InnerProductSpace Matrix

namespace TauCeti.Hyperboloid

private lemma sinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 :=
  fun h ↦ hx (Real.sinh_injective (h.trans Real.sinh_zero.symm))

/-! ### Triangle side predicates and the hyperbolic hinge radical -/

section TriangleSides

/-- Weak triangle inequalities on `(a, b, c)`. -/
def IsTriangleSides (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

lemma isTriangleSides_def (a b c : ℝ) : IsTriangleSides a b c =
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b) := by rfl

@[grind =] theorem isTriangleSides_iff {a b c : ℝ} : IsTriangleSides a b c ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b := by rfl

theorem isTriangleSides_iff_abs {a b c : ℝ} :
    IsTriangleSides a b c ↔ |b - c| ≤ a ∧ a ≤ b + c := by
  rw [isTriangleSides_iff, abs_le]
  exact ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
    fun ⟨⟨hl, hr⟩, h1⟩ ↦ ⟨by linarith, by linarith, by linarith, h1, by linarith, by linarith⟩⟩

theorem IsTriangleSides.swap_left {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides b a c :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.2]⟩

theorem IsTriangleSides.swap_right {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides a c b :=
  ⟨h.1, h.2.2.1, h.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem IsTriangleSides.rot {a b c : ℝ} (h : IsTriangleSides a b c) : IsTriangleSides b c a :=
  h.swap_left.swap_right

/-- Strict triangle inequalities on `(a, b, c)`. -/
def IsStrictTriangleSides (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b

lemma isStrictTriangleSides_def (a b c : ℝ) : IsStrictTriangleSides a b c =
    (0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b) := by rfl

@[grind =] theorem isStrictTriangleSides_iff {a b c : ℝ} : IsStrictTriangleSides a b c ↔
    0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b := by rfl

theorem isStrictTriangleSides_iff_abs {a b c : ℝ} :
    IsStrictTriangleSides a b c ↔ |b - c| < a ∧ a < b + c := by
  rw [isStrictTriangleSides_iff, abs_lt]
  exact ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
    fun ⟨⟨hl, hr⟩, h1⟩ ↦ ⟨by linarith, by linarith, by linarith, h1, by linarith, by linarith⟩⟩

theorem IsStrictTriangleSides.to_weak {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    IsTriangleSides a b c :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

theorem IsStrictTriangleSides.swap_left {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    IsStrictTriangleSides b a c :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.2]⟩

theorem IsStrictTriangleSides.swap_right {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    IsStrictTriangleSides a c b :=
  ⟨h.1, h.2.2.1, h.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem IsStrictTriangleSides.rot {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    IsStrictTriangleSides b c a := h.swap_left.swap_right

theorem isStrictTriangleSides_one : IsStrictTriangleSides 1 1 1 := by
  rw [isStrictTriangleSides_iff]; norm_num

theorem isTriangleSides_not_strict_one_one_two :
    IsTriangleSides 1 1 2 ∧ ¬ IsStrictTriangleSides 1 1 2 := by
  rw [isTriangleSides_iff, isStrictTriangleSides_iff]; norm_num

theorem not_isTriangleSides_one_one_three : ¬ IsTriangleSides 1 1 3 := by
  rw [isTriangleSides_iff]; norm_num

/-- The **hyperbolic hinge radical** `sinh a ^ 2 * sinh b ^ 2 - (cosh a * cosh b - cosh c) ^ 2`. -/
noncomputable def hingeRadical (a b c : ℝ) : ℝ :=
  Real.sinh a ^ 2 * Real.sinh b ^ 2 - (Real.cosh a * Real.cosh b - Real.cosh c) ^ 2

lemma hingeRadical_def (a b c : ℝ) : hingeRadical a b c =
    Real.sinh a ^ 2 * Real.sinh b ^ 2 - (Real.cosh a * Real.cosh b - Real.cosh c) ^ 2 := by rfl

theorem hingeRadical_eq_poly (a b c : ℝ) : hingeRadical a b c =
    1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by
  rw [hingeRadical_def, Real.sinh_sq, Real.sinh_sq]; ring

theorem hingeRadical_comm_left (a b c : ℝ) : hingeRadical a b c = hingeRadical b a c := by
  rw [hingeRadical_eq_poly, hingeRadical_eq_poly]; ring

theorem hingeRadical_comm_right (a b c : ℝ) : hingeRadical a b c = hingeRadical a c b := by
  rw [hingeRadical_eq_poly, hingeRadical_eq_poly]; ring

theorem hingeRadical_rot (a b c : ℝ) : hingeRadical b c a = hingeRadical a b c := by
  rw [hingeRadical_eq_poly, hingeRadical_eq_poly]; ring

/-- Positive-radicand factorization `(cosh c - cosh (a - b)) * (cosh (a + b) - cosh c)`. -/
theorem hingeRadical_eq_sub_cosh_mul (a b c : ℝ) : hingeRadical a b c =
    (Real.cosh c - Real.cosh (a - b)) * (Real.cosh (a + b) - Real.cosh c) := by
  rw [hingeRadical_def, Real.cosh_sub, Real.cosh_add]; ring

private lemma cosh_sub_cosh_eq (x y : ℝ) :
    Real.cosh x - Real.cosh y = 2 * Real.sinh ((x + y) / 2) * Real.sinh ((x - y) / 2) := by
  have hx : Real.cosh x = Real.cosh ((x + y) / 2 + (x - y) / 2) := by congr 1; ring
  have hy : Real.cosh y = Real.cosh ((x + y) / 2 - (x - y) / 2) := by congr 1; ring
  rw [hx, hy, Real.cosh_add, Real.cosh_sub]; ring

/-- Exact four-`sinh` Heron-type factorization of `hingeRadical`. -/
theorem hingeRadical_eq_four_sinh_mul (a b c : ℝ) :
    hingeRadical a b c = 4 * Real.sinh ((a + b + c) / 2) * Real.sinh ((a + b - c) / 2) *
      Real.sinh ((a + c - b) / 2) * Real.sinh ((b + c - a) / 2) := by
  rw [hingeRadical_eq_sub_cosh_mul, cosh_sub_cosh_eq c (a - b), cosh_sub_cosh_eq (a + b) c,
    show (c + (a - b)) / 2 = (a + c - b) / 2 by ring,
    show (c - (a - b)) / 2 = (b + c - a) / 2 by ring]; ring

/-- On any triple `(p, q, r)` of `hyperboloid E`, `hingeRadical` equals `hyperboloidAmplitude`. -/
theorem hingeRadical_hyperboloidDist_eq_amplitude {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q r : hyperboloid E) :
    hingeRadical (hyperboloidDist p q) (hyperboloidDist p r) (hyperboloidDist q r) =
      hyperboloidAmplitude p q r := by rw [hingeRadical_eq_poly, hyperboloidAmplitude_def]; ring

private lemma hingeRadical_neg_of_lt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < c) :
    hingeRadical a b c < 0 := by
  rw [hingeRadical_eq_four_sinh_mul]
  have hs {x : ℝ} (hx : 0 < x) : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have h1 : Real.sinh ((a + b - c) / 2) < 0 := Real.sinh_neg_iff.mpr (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hs (by linarith))) h1)
    (hs (by linarith))) (hs (by linarith))

/-- For nonnegative `a, b, c`, `0 ≤ hingeRadical a b c ↔ IsTriangleSides a b c`. -/
theorem hingeRadical_nonneg_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ hingeRadical a b c ↔ IsTriangleSides a b c := by
  refine ⟨fun h ↦ ⟨ha, hb, hc,
    not_lt.mp fun hlt ↦ not_le_of_gt (hingeRadical_rot a b c ▸ hingeRadical_neg_of_lt hb hc hlt) h,
    not_lt.mp fun hlt ↦
      not_le_of_gt (hingeRadical_comm_right a b c ▸ hingeRadical_neg_of_lt ha hc hlt) h,
    not_lt.mp fun hlt ↦ not_le_of_gt (hingeRadical_neg_of_lt ha hb hlt) h⟩,
    fun ⟨_, _, _, h1, h2, h3⟩ ↦ ?_⟩
  rw [hingeRadical_eq_four_sinh_mul]
  have hs {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh (x / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hs (by linarith)))
    (hs (by linarith))) (hs (by linarith))) (hs (by linarith))

/-- For nonnegative `a, b, c`, `0 < hingeRadical a b c ↔ IsStrictTriangleSides a b c`. -/
theorem hingeRadical_pos_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < hingeRadical a b c ↔ IsStrictTriangleSides a b c := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, h1, h2, h3⟩ ↦ ?_⟩
  · rcases (hingeRadical_nonneg_iff ha hb hc).mp h.le with ⟨_, _, _, h1, h2, h3⟩
    have hne {x y z : ℝ} (h0 : hingeRadical x y z ≠ 0) : z ≠ x + y := fun he ↦ h0 <| by
      rw [hingeRadical_eq_four_sinh_mul, show (x + y - z) / 2 = 0 by linarith, Real.sinh_zero]; ring
    have h1' : a < b + c := lt_of_le_of_ne h1 (hne (by rw [hingeRadical_rot]; exact h.ne'))
    have h2' : b < a + c := lt_of_le_of_ne h2 (hne (by rw [← hingeRadical_comm_right]; exact h.ne'))
    have h3' : c < a + b := lt_of_le_of_ne h3 (hne h.ne')
    exact ⟨by linarith, by linarith, by linarith, h1', h2', h3'⟩
  · rw [hingeRadical_eq_four_sinh_mul]
    have hs {x : ℝ} (hx : 0 < x) : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr (by linarith)
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (hs (by linarith)))
      (hs (by linarith))) (hs (by linarith))) (hs (by linarith))

theorem cosh_sub_sq_nonneg_of_isTriangleSides {a b c : ℝ} (h : IsTriangleSides a b c) :
    0 ≤ hingeRadical a b c := (hingeRadical_nonneg_iff h.1 h.2.1 h.2.2.1).mpr h

theorem cosh_sub_sq_pos_of_isStrictTriangleSides {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    0 < hingeRadical a b c := (hingeRadical_pos_iff h.1.le h.2.1.le h.2.2.1.le).mpr h

/-- Reversing `(cosh (a + b) - cosh c)` yields a negative radicand for strict triangles. -/
theorem literal_split_radicand_neg_of_strict {a b c : ℝ} (h : IsStrictTriangleSides a b c) :
    (Real.cosh c - Real.cosh (a + b)) * (Real.cosh c - Real.cosh (a - b)) < 0 := by
  have hpos := cosh_sub_sq_pos_of_isStrictTriangleSides h
  rw [hingeRadical_eq_sub_cosh_mul] at hpos; linarith
end TriangleSides

/-! ### Hinge coordinates, center, amplitude, and opposite-edge bounds -/

section HingeDefs

/-- First spatial coordinate `(cosh a * cosh b - cosh c) / sinh a` in standard hinge position. -/
noncomputable def hingeX (a b c : ℝ) : ℝ := (Real.cosh a * Real.cosh b - Real.cosh c) / Real.sinh a

lemma hingeX_def (a b c : ℝ) :
    hingeX a b c = (Real.cosh a * Real.cosh b - Real.cosh c) / Real.sinh a := by rfl

/-- Second spatial coordinate `√(hingeRadical a b c) / sinh a` in standard hinge position. -/
noncomputable def hingeY (a b c : ℝ) : ℝ := Real.sqrt (hingeRadical a b c) / Real.sinh a

lemma hingeY_def (a b c : ℝ) : hingeY a b c = Real.sqrt (hingeRadical a b c) / Real.sinh a := by rfl

/-- `hingeX a b c ^ 2 + hingeY a b c ^ 2 = sinh b ^ 2` when `a ≠ 0` and `0 ≤ hingeRadical a b c`. -/
theorem hingeX_sq_add_hingeY_sq {a b c : ℝ} (ha : a ≠ 0) (hr : 0 ≤ hingeRadical a b c) :
    hingeX a b c ^ 2 + hingeY a b c ^ 2 = Real.sinh b ^ 2 := by
  have hsa := sinh_ne_zero ha
  rw [hingeX_def, hingeY_def, div_pow, div_pow, Real.sq_sqrt hr, hingeRadical_def]
  field_simp [hsa]; ring

theorem hingeY_nonneg {a b c : ℝ} (ha : 0 < a) : 0 ≤ hingeY a b c := by
  rw [hingeY_def]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sinh_pos_iff.mpr ha).le

section HingeParams
variable (l01 l02 l03 l12 l13 : ℝ)
/-- The **hinge center** `C` for a compact hyperbolic tetrahedron hinged along edge `0-1`. -/
noncomputable def hingeCenter : ℝ :=
  Real.cosh l02 * Real.cosh l03 - (Real.cosh l01 * Real.cosh l02 - Real.cosh l12) *
    (Real.cosh l01 * Real.cosh l03 - Real.cosh l13) / Real.sinh l01 ^ 2

lemma hingeCenter_def : hingeCenter l01 l02 l03 l12 l13 = Real.cosh l02 * Real.cosh l03 -
    (Real.cosh l01 * Real.cosh l02 - Real.cosh l12) *
      (Real.cosh l01 * Real.cosh l03 - Real.cosh l13) / Real.sinh l01 ^ 2 := by rfl

theorem hingeCenter_eq_sub_hingeX_mul : hingeCenter l01 l02 l03 l12 l13 =
    Real.cosh l02 * Real.cosh l03 - hingeX l01 l02 l12 * hingeX l01 l03 l13 := by
  rw [hingeCenter_def, hingeX_def, hingeX_def, div_mul_div_comm, ← sq]

/-- The **hinge amplitude** `S` controlling the variation of `cosh l23` around edge `0-1`. -/
noncomputable def hingeAmplitude : ℝ :=
  Real.sqrt (hingeRadical l01 l02 l12) * Real.sqrt (hingeRadical l01 l03 l13) / Real.sinh l01 ^ 2

lemma hingeAmplitude_def : hingeAmplitude l01 l02 l03 l12 l13 =
    Real.sqrt (hingeRadical l01 l02 l12) * Real.sqrt (hingeRadical l01 l03 l13) /
      Real.sinh l01 ^ 2 := by rfl

theorem hingeAmplitude_eq_hingeY_mul :
    hingeAmplitude l01 l02 l03 l12 l13 = hingeY l01 l02 l12 * hingeY l01 l03 l13 := by
  rw [hingeAmplitude_def, hingeY_def, hingeY_def, div_mul_div_comm, ← sq]

theorem hingeAmplitude_nonneg : 0 ≤ hingeAmplitude l01 l02 l03 l12 l13 := by
  rw [hingeAmplitude_def]; positivity

/-- Positive-radicand split form of `hingeAmplitude` in terms of `cosh` differences. -/
theorem hingeAmplitude_eq_sqrt_sub_cosh_mul : hingeAmplitude l01 l02 l03 l12 l13 =
    Real.sqrt ((Real.cosh l12 - Real.cosh (l01 - l02)) *
        (Real.cosh (l01 + l02) - Real.cosh l12)) *
      Real.sqrt ((Real.cosh l13 - Real.cosh (l01 - l03)) *
        (Real.cosh (l01 + l03) - Real.cosh l13)) / Real.sinh l01 ^ 2 := by
  rw [hingeAmplitude_def, hingeRadical_eq_sub_cosh_mul, hingeRadical_eq_sub_cosh_mul]

/-- The **minimum opposite edge length** `arcosh (hingeCenter - hingeAmplitude)` at `θ = 0`. -/
noncomputable def minOppEdge : ℝ :=
  Real.arcosh (hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13)

lemma minOppEdge_def : minOppEdge l01 l02 l03 l12 l13 =
    Real.arcosh (hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13) := by rfl

/-- The **maximum opposite edge length** `arcosh (hingeCenter + hingeAmplitude)` at `θ = π`. -/
noncomputable def maxOppEdge : ℝ :=
  Real.arcosh (hingeCenter l01 l02 l03 l12 l13 + hingeAmplitude l01 l02 l03 l12 l13)

lemma maxOppEdge_def : maxOppEdge l01 l02 l03 l12 l13 =
    Real.arcosh (hingeCenter l01 l02 l03 l12 l13 + hingeAmplitude l01 l02 l03 l12 l13) := by rfl
end HingeParams

theorem hingeAmplitude_sq {l01 l02 l03 l12 l13 : ℝ}
    (h12 : 0 ≤ hingeRadical l01 l02 l12) (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    hingeAmplitude l01 l02 l03 l12 l13 ^ 2 =
      hingeRadical l01 l02 l12 * hingeRadical l01 l03 l13 / Real.sinh l01 ^ 4 := by
  rw [hingeAmplitude_def, div_pow, mul_pow, Real.sq_sqrt h12, Real.sq_sqrt h13, ← pow_mul]

theorem hingeAmplitude_pos_of_isStrictTriangleSides {l01 l02 l03 l12 l13 : ℝ}
    (h12 : IsStrictTriangleSides l01 l02 l12) (h13 : IsStrictTriangleSides l01 l03 l13) :
    0 < hingeAmplitude l01 l02 l03 l12 l13 := by
  rw [hingeAmplitude_def]; have hs := Real.sinh_pos_iff.mpr h12.1
  have hr1 := cosh_sub_sq_pos_of_isStrictTriangleSides h12
  have hr2 := cosh_sub_sq_pos_of_isStrictTriangleSides h13; positivity
end HingeDefs

/-! ### The `4 × 4` edge cosine matrix and Lorentzian Gram determinant -/

section EdgeMatrix

section Symm4
variable (c01 c02 c03 c12 c13 c23 : ℝ)

/-- Symmetric `4 × 4` unit-diagonal **edge cosine matrix** with off-diagonal entries `c_{ij}`. -/
def edgeCosMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
  | 0, 1 | 1, 0 => c01 | 0, 2 | 2, 0 => c02 | 0, 3 | 3, 0 => c03
  | 1, 2 | 2, 1 => c12 | 1, 3 | 3, 1 => c13 | 2, 3 | 3, 2 => c23

lemma edgeCosMatrix_def : edgeCosMatrix c01 c02 c03 c12 c13 c23 =
    Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
    | 0, 1 | 1, 0 => c01 | 0, 2 | 2, 0 => c02 | 0, 3 | 3, 0 => c03
    | 1, 2 | 2, 1 => c12 | 1, 3 | 3, 1 => c13 | 2, 3 | 3, 2 => c23 := by rfl

@[simp, grind =] theorem edgeCosMatrix_diag (i : Fin 4) :
    edgeCosMatrix c01 c02 c03 c12 c13 c23 i i = 1 := by fin_cases i <;> rfl

/-- `edgeCosMatrix` is symmetric. -/
theorem isSymm_edgeCosMatrix : (edgeCosMatrix c01 c02 c03 c12 c13 c23).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit polynomial expansion of `(edgeCosMatrix c01 c02 c03 c12 c13 c23).det`. -/
theorem det_edgeCosMatrix_eq : (edgeCosMatrix c01 c02 c03 c12 c13 c23).det =
    1 - c01 ^ 2 - c02 ^ 2 - c03 ^ 2 - c12 ^ 2 - c13 ^ 2 - c23 ^ 2 +
      2 * (c01 * c02 * c12 + c01 * c03 * c13 + c02 * c03 * c23 + c12 * c13 * c23) +
      c01 ^ 2 * c23 ^ 2 + c02 ^ 2 * c13 ^ 2 + c03 ^ 2 * c12 ^ 2 -
      2 * (c01 * c02 * c13 * c23 + c01 * c03 * c12 * c23 + c02 * c03 * c12 * c13) := by
  rw [Matrix.det_fin_four]; simp only [edgeCosMatrix_def, Matrix.of_apply]; ring
end Symm4

/-- Quadratic factorization of `det (edgeCosMatrix ...)` in `cosh l23` whenever `l01 ≠ 0`. -/
theorem det_edgeCosMatrix_cosh_eq_hinge {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : l01 ≠ 0) :
    (edgeCosMatrix (Real.cosh l01) (Real.cosh l02) (Real.cosh l03)
        (Real.cosh l12) (Real.cosh l13) (Real.cosh l23)).det =
      Real.sinh l01 ^ 2 * ((Real.cosh l23 - hingeCenter l01 l02 l03 l12 l13) ^ 2 -
        hingeRadical l01 l02 l12 * hingeRadical l01 l03 l13 / Real.sinh l01 ^ 4) := by
  have hsa := sinh_ne_zero hl01
  rw [det_edgeCosMatrix_eq, hingeCenter_def, hingeRadical_eq_poly, hingeRadical_eq_poly]
  field_simp [hsa]; rw [Real.sinh_sq]; ring

/-- Ambient `4 × 4` coordinate matrix with `i`-th row `(t_i, x_{i,0}, x_{i,1}, x_{i,2})`. -/
def hyperboloidCoordMatrix (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match j with
  | 0 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).1 | 1 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 0
  | 2 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 1 | 3 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 2

private def coordEquiv : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p j := match j with | 0 => p.1 | 1 => p.2 0 | 2 => p.2 1 | 3 => p.2 2
  invFun f := (f 0, WithLp.toLp 2 ![f 1, f 2, f 3])
  map_add' _ _ := by ext j; fin_cases j <;> rfl
  map_smul' _ _ := by ext j; fin_cases j <;> rfl
  left_inv p := by refine Prod.ext rfl ?_; ext k; fin_cases k <;> rfl
  right_inv f := by ext j; fin_cases j <;> rfl

section CoordMatrix
variable (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)))
lemma hyperboloidCoordMatrix_def : hyperboloidCoordMatrix v = Matrix.of fun i j ↦ match j with
    | 0 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).1 | 1 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 0
    | 2 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 1
    | 3 => (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 2 := by rfl

@[simp, grind =] lemma hyperboloidCoordMatrix_zero (i : Fin 4) :
    hyperboloidCoordMatrix v i 0 = (v i : ℝ × EuclideanSpace ℝ (Fin 3)).1 := by rfl

@[simp, grind =] lemma hyperboloidCoordMatrix_one (i : Fin 4) :
    hyperboloidCoordMatrix v i 1 = (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 0 := by rfl

@[simp, grind =] lemma hyperboloidCoordMatrix_two (i : Fin 4) :
    hyperboloidCoordMatrix v i 2 = (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 1 := by rfl

@[simp, grind =] lemma hyperboloidCoordMatrix_three (i : Fin 4) :
    hyperboloidCoordMatrix v i 3 = (v i : ℝ × EuclideanSpace ℝ (Fin 3)).2 2 := by rfl

/-- **Lorentzian Gram determinant identity**: `det E(v) = -(det (hyperboloidCoordMatrix v))^2`. -/
theorem det_edgeCosMatrix_of_hyperboloid :
    (edgeCosMatrix
      (Real.cosh (hyperboloidDist (v 0) (v 1))) (Real.cosh (hyperboloidDist (v 0) (v 2)))
      (Real.cosh (hyperboloidDist (v 0) (v 3))) (Real.cosh (hyperboloidDist (v 1) (v 2)))
      (Real.cosh (hyperboloidDist (v 1) (v 3))) (Real.cosh (hyperboloidDist (v 2) (v 3)))).det =
      -(hyperboloidCoordMatrix v).det ^ 2 := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (![-1, 1, 1, 1] : Fin 4 → ℝ)
  have hdetJ : J.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  trans (-(hyperboloidCoordMatrix v * J * (hyperboloidCoordMatrix v)ᵀ)).det
  · congr 1; ext i j
    have hmul : (hyperboloidCoordMatrix v * J * (hyperboloidCoordMatrix v)ᵀ) i j =
        lorentzForm (v i : ℝ × EuclideanSpace ℝ (Fin 3)) (v j) := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [J, Matrix.mul_diagonal, Matrix.transpose_apply, hyperboloidCoordMatrix_zero,
        hyperboloidCoordMatrix_one, hyperboloidCoordMatrix_two, hyperboloidCoordMatrix_three,
        lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]; ring
    rw [Matrix.neg_apply, hmul]; fin_cases i <;> fin_cases j <;>
      simp only [edgeCosMatrix_def, Matrix.of_apply, cosh_hyperboloidDist,
        lorentzForm_self_eq_neg_one, neg_neg] <;>
      first | rfl | exact congrArg Neg.neg (lorentzForm_comm _ _)
  · rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hdetJ]; ring

/-- The edge cosine matrix determinant of any four points on `ℍ^3` is nonpositive. -/
theorem det_edgeCosMatrix_nonpos_of_hyperboloid :
    (edgeCosMatrix
      (Real.cosh (hyperboloidDist (v 0) (v 1))) (Real.cosh (hyperboloidDist (v 0) (v 2)))
      (Real.cosh (hyperboloidDist (v 0) (v 3))) (Real.cosh (hyperboloidDist (v 1) (v 2)))
      (Real.cosh (hyperboloidDist (v 1) (v 3))) (Real.cosh (hyperboloidDist (v 2) (v 3)))).det ≤
      0 := by rw [det_edgeCosMatrix_of_hyperboloid]; exact neg_nonpos.mpr (sq_nonneg _)

/-- Linear independence of four points on `ℍ^3` holds iff `det (hyperboloidCoordMatrix v) ≠ 0`. -/
theorem linearIndependent_iff_det_hyperboloidCoordMatrix_ne_zero :
    LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) ↔
      (hyperboloidCoordMatrix v).det ≠ 0 := by
  have hcomp : (⇑(coordEquiv : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (Fin 4 → ℝ)) ∘
      fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) = (hyperboloidCoordMatrix v).row := by
    ext i j; fin_cases j <;> rfl
  rw [← LinearMap.linearIndependent_iff (f := coordEquiv.toLinearMap) (LinearEquiv.ker coordEquiv),
    hcomp, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Four points on `ℍ^3` are linearly independent iff their edge cosine matrix has `det < 0`. -/
theorem det_edgeCosMatrix_lt_zero_iff_linearIndependent :
    (edgeCosMatrix
      (Real.cosh (hyperboloidDist (v 0) (v 1))) (Real.cosh (hyperboloidDist (v 0) (v 2)))
      (Real.cosh (hyperboloidDist (v 0) (v 3))) (Real.cosh (hyperboloidDist (v 1) (v 2)))
      (Real.cosh (hyperboloidDist (v 1) (v 3))) (Real.cosh (hyperboloidDist (v 2) (v 3)))).det <
      0 ↔ LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) := by
  rw [det_edgeCosMatrix_of_hyperboloid, linearIndependent_iff_det_hyperboloidCoordMatrix_ne_zero,
    neg_lt_zero, sq_pos_iff]
end CoordMatrix

end EdgeMatrix

/-! ### Explicit hinged tetrahedron construction on `hyperboloid (EuclideanSpace ℝ (Fin 3))` -/

section HingedTetrahedron

private lemma inner_toLp_three (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![x₂, y₂, z₂]⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_toLp_three (x y z : ℝ) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_three]; ring

private lemma time_param_eq_cosh {x y z l : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = Real.sinh l ^ 2) :
    (parametrization (WithLp.toLp 2 ![x, y, z]) : ℝ × EuclideanSpace ℝ (Fin 3)).1 =
      Real.cosh l := by
  rw [coe_parametrization, norm_sq_toLp_three, h,
    show 1 + Real.sinh l ^ 2 = Real.cosh l ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq l],
    Real.sqrt_sq (Real.cosh_pos l).le]

private lemma hyperboloidDist_eq_of_cosh {p q : hyperboloid (EuclideanSpace ℝ (Fin 3))} {l : ℝ}
    (hl : 0 ≤ l) (h : -lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) q = Real.cosh l) :
    hyperboloidDist p q = l :=
  Real.cosh_injOn (hyperboloidDist_nonneg p q) hl (by rw [cosh_hyperboloidDist, h])

/-- Explicit one-parameter **hinged tetrahedron** on `hyperboloid (EuclideanSpace ℝ (Fin 3))`
built unconditionally via `Hyperboloid.parametrization` with dihedral angle `θ` around `0-1`. -/
noncomputable def hingedTetrahedron (l01 l02 l03 l12 l13 θ : ℝ) :
    Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)) := fun i ↦ match i with
  | 0 => parametrization (WithLp.toLp 2 ![0, 0, 0])
  | 1 => parametrization (WithLp.toLp 2 ![Real.sinh l01, 0, 0])
  | 2 => parametrization (WithLp.toLp 2 ![hingeX l01 l02 l12, hingeY l01 l02 l12, 0])
  | 3 => parametrization (WithLp.toLp 2 ![hingeX l01 l03 l13,
      hingeY l01 l03 l13 * Real.cos θ, hingeY l01 l03 l13 * Real.sin θ])

section HingedEval
variable (l01 l02 l03 l12 l13 θ : ℝ)
lemma hingedTetrahedron_def : hingedTetrahedron l01 l02 l03 l12 l13 θ = fun i ↦ match i with
    | 0 => parametrization (WithLp.toLp 2 ![0, 0, 0])
    | 1 => parametrization (WithLp.toLp 2 ![Real.sinh l01, 0, 0])
    | 2 => parametrization (WithLp.toLp 2 ![hingeX l01 l02 l12, hingeY l01 l02 l12, 0])
    | 3 => parametrization (WithLp.toLp 2 ![hingeX l01 l03 l13,
        hingeY l01 l03 l13 * Real.cos θ, hingeY l01 l03 l13 * Real.sin θ]) := by rfl

@[simp, grind =] lemma hingedTetrahedron_zero : hingedTetrahedron l01 l02 l03 l12 l13 θ 0 =
    parametrization (WithLp.toLp 2 ![0, 0, 0]) := by rfl

@[simp, grind =] lemma hingedTetrahedron_one : hingedTetrahedron l01 l02 l03 l12 l13 θ 1 =
    parametrization (WithLp.toLp 2 ![Real.sinh l01, 0, 0]) := by rfl

@[simp, grind =] lemma hingedTetrahedron_two : hingedTetrahedron l01 l02 l03 l12 l13 θ 2 =
    parametrization (WithLp.toLp 2 ![hingeX l01 l02 l12, hingeY l01 l02 l12, 0]) := by rfl

@[simp, grind =] lemma hingedTetrahedron_three : hingedTetrahedron l01 l02 l03 l12 l13 θ 3 =
    parametrization (WithLp.toLp 2 ![hingeX l01 l03 l13,
      hingeY l01 l03 l13 * Real.cos θ, hingeY l01 l03 l13 * Real.sin θ]) := by rfl

@[grind =] theorem time_hingedTetrahedron_zero :
    (hingedTetrahedron l01 l02 l03 l12 l13 θ 0 : ℝ × EuclideanSpace ℝ (Fin 3)).1 = 1 := by
  simp [norm_sq_toLp_three]

@[grind =] theorem time_hingedTetrahedron_one :
    (hingedTetrahedron l01 l02 l03 l12 l13 θ 1 : ℝ × EuclideanSpace ℝ (Fin 3)).1 =
      Real.cosh l01 := time_param_eq_cosh (by ring)
end HingedEval

section HingedCoords
variable {l01 l02 l03 l12 l13 θ : ℝ}
theorem time_hingedTetrahedron_two (hl01 : l01 ≠ 0) (h12 : 0 ≤ hingeRadical l01 l02 l12) :
    (hingedTetrahedron l01 l02 l03 l12 l13 θ 2 : ℝ × EuclideanSpace ℝ (Fin 3)).1 = Real.cosh l02 :=
  time_param_eq_cosh (by linarith [hingeX_sq_add_hingeY_sq hl01 h12])

theorem time_hingedTetrahedron_three (hl01 : l01 ≠ 0) (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    (hingedTetrahedron l01 l02 l03 l12 l13 θ 3 : ℝ × EuclideanSpace ℝ (Fin 3)).1 = Real.cosh l03 :=
  time_param_eq_cosh (by
    linear_combination hingeX_sq_add_hingeY_sq hl01 h13 +
      hingeY l01 l03 l13 ^ 2 * Real.sin_sq_add_cos_sq θ)

private lemma dist_zero_of_time {q : hyperboloid (EuclideanSpace ℝ (Fin 3))} {l : ℝ}
    (hl : 0 ≤ l) (ht : (q : ℝ × EuclideanSpace ℝ (Fin 3)).1 = Real.cosh l) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 0) q = l :=
  hyperboloidDist_eq_of_cosh hl (by
    rw [lorentzForm_apply, time_hingedTetrahedron_zero, ht]; simp [PiLp.inner_apply,
      Fin.sum_univ_three])

private lemma dist_one_of_sq {a b c y z : ℝ} (ha : a ≠ 0) (hc : 0 ≤ c)
    (hsq : hingeX a b c ^ 2 + y ^ 2 + z ^ 2 = Real.sinh b ^ 2) :
    hyperboloidDist (parametrization (WithLp.toLp 2 ![Real.sinh a, 0, 0]))
      (parametrization (WithLp.toLp 2 ![hingeX a b c, y, z])) = c := by
  have hsa := sinh_ne_zero ha; refine hyperboloidDist_eq_of_cosh hc ?_
  rw [lorentzForm_apply, time_param_eq_cosh (l := a) (by ring), time_param_eq_cosh hsq]
  simp only [coe_parametrization, inner_toLp_three, hingeX_def]; field_simp [hsa]; ring

theorem hyperboloidDist_hingedTetrahedron_zero_one (hl01 : 0 ≤ l01) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 0)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 1) = l01 :=
  dist_zero_of_time hl01 (time_hingedTetrahedron_one l01 l02 l03 l12 l13 θ)

theorem hyperboloidDist_hingedTetrahedron_zero_two (hl01 : l01 ≠ 0) (hl02 : 0 ≤ l02)
    (h12 : 0 ≤ hingeRadical l01 l02 l12) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 0)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 2) = l02 :=
  dist_zero_of_time hl02 (time_hingedTetrahedron_two hl01 h12)

theorem hyperboloidDist_hingedTetrahedron_zero_three (hl01 : l01 ≠ 0) (hl03 : 0 ≤ l03)
    (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 0)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 3) = l03 :=
  dist_zero_of_time hl03 (time_hingedTetrahedron_three hl01 h13)

theorem hyperboloidDist_hingedTetrahedron_one_two (hl01 : l01 ≠ 0) (hl12 : 0 ≤ l12)
    (h12 : 0 ≤ hingeRadical l01 l02 l12) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 1)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 2) = l12 :=
  dist_one_of_sq hl01 hl12 (by linarith [hingeX_sq_add_hingeY_sq hl01 h12])

theorem hyperboloidDist_hingedTetrahedron_one_three (hl01 : l01 ≠ 0) (hl13 : 0 ≤ l13)
    (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 1)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 3) = l13 :=
  dist_one_of_sq hl01 hl13 (by
    linear_combination hingeX_sq_add_hingeY_sq hl01 h13 +
      hingeY l01 l03 l13 ^ 2 * Real.sin_sq_add_cos_sq θ)

/-- **Opposite-edge cosine law** for `hingedTetrahedron`. -/
theorem cosh_hyperboloidDist_hingedTetrahedron_two_three (hl01 : l01 ≠ 0)
    (h12 : 0 ≤ hingeRadical l01 l02 l12) (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    Real.cosh (hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 θ 2)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 3)) =
      hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13 * Real.cos θ := by
  rw [cosh_hyperboloidDist, lorentzForm_apply, time_hingedTetrahedron_two hl01 h12,
    time_hingedTetrahedron_three hl01 h13]
  simp only [hingedTetrahedron_two, hingedTetrahedron_three, coe_parametrization, inner_toLp_three]
  rw [hingeCenter_eq_sub_hingeX_mul, hingeAmplitude_eq_hingeY_mul]; ring
end HingedCoords

section OppEdgeBounds
variable {l01 l02 l03 l12 l13 : ℝ} (hl01 : l01 ≠ 0)
  (h12 : 0 ≤ hingeRadical l01 l02 l12) (h13 : 0 ≤ hingeRadical l01 l03 l13)
include hl01 h12 h13
/-- Whenever `l01 ≠ 0` and both face radicals are nonnegative, `1 ≤ C - S`. -/
theorem one_le_hingeCenter_sub_amplitude :
    1 ≤ hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13 := by
  have h := cosh_hyperboloidDist_hingedTetrahedron_two_three (θ := 0) hl01 h12 h13
  rw [Real.cos_zero, mul_one, cosh_hyperboloidDist] at h; rw [← h]; exact one_le_neg_lorentzForm _ _

theorem cosh_minOppEdge : Real.cosh (minOppEdge l01 l02 l03 l12 l13) =
    hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13 :=
  Real.cosh_arcosh (one_le_hingeCenter_sub_amplitude hl01 h12 h13)

theorem cosh_maxOppEdge : Real.cosh (maxOppEdge l01 l02 l03 l12 l13) =
    hingeCenter l01 l02 l03 l12 l13 + hingeAmplitude l01 l02 l03 l12 l13 :=
  Real.cosh_arcosh (by linarith [one_le_hingeCenter_sub_amplitude hl01 h12 h13,
    hingeAmplitude_nonneg l01 l02 l03 l12 l13])

theorem minOppEdge_nonneg : 0 ≤ minOppEdge l01 l02 l03 l12 l13 :=
  Real.arcosh_nonneg (one_le_hingeCenter_sub_amplitude hl01 h12 h13)

theorem maxOppEdge_nonneg : 0 ≤ maxOppEdge l01 l02 l03 l12 l13 :=
  Real.arcosh_nonneg (by linarith [one_le_hingeCenter_sub_amplitude hl01 h12 h13,
    hingeAmplitude_nonneg l01 l02 l03 l12 l13])

theorem minOppEdge_le_maxOppEdge :
    minOppEdge l01 l02 l03 l12 l13 ≤ maxOppEdge l01 l02 l03 l12 l13 := by
  have h1 := one_le_hingeCenter_sub_amplitude hl01 h12 h13
  have ha := hingeAmplitude_nonneg l01 l02 l03 l12 l13
  exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr (by linarith)

theorem hyperboloidDist_hingedTetrahedron_two_three_zero :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 0 2)
      (hingedTetrahedron l01 l02 l03 l12 l13 0 3) = minOppEdge l01 l02 l03 l12 l13 :=
  Real.cosh_injOn (hyperboloidDist_nonneg _ _) (minOppEdge_nonneg hl01 h12 h13) (by
    rw [cosh_hyperboloidDist_hingedTetrahedron_two_three hl01 h12 h13, Real.cos_zero, mul_one,
      cosh_minOppEdge hl01 h12 h13])

theorem hyperboloidDist_hingedTetrahedron_two_three_pi :
    hyperboloidDist (hingedTetrahedron l01 l02 l03 l12 l13 Real.pi 2)
      (hingedTetrahedron l01 l02 l03 l12 l13 Real.pi 3) = maxOppEdge l01 l02 l03 l12 l13 :=
  Real.cosh_injOn (hyperboloidDist_nonneg _ _) (maxOppEdge_nonneg hl01 h12 h13) (by
    rw [cosh_hyperboloidDist_hingedTetrahedron_two_three hl01 h12 h13, Real.cos_pi,
      cosh_maxOppEdge hl01 h12 h13]; ring)
end OppEdgeBounds

/-- `minOppEdge < maxOppEdge` when both hinged faces satisfy strict triangle inequalities. -/
theorem minOppEdge_lt_maxOppEdge {l01 l02 l03 l12 l13 : ℝ}
    (h12 : IsStrictTriangleSides l01 l02 l12) (h13 : IsStrictTriangleSides l01 l03 l13) :
    minOppEdge l01 l02 l03 l12 l13 < maxOppEdge l01 l02 l03 l12 l13 := by
  have h1 := one_le_hingeCenter_sub_amplitude h12.1.ne'
    (cosh_sub_sq_pos_of_isStrictTriangleSides h12).le
    (cosh_sub_sq_pos_of_isStrictTriangleSides h13).le
  have ha := hingeAmplitude_pos_of_isStrictTriangleSides h12 h13
  exact (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr (by linarith)

/-- Vertex angle cosine at vertex `0` in face `(0, 1, 2)` of `hingedTetrahedron`. -/
theorem hyperboloidCosAngle_hingedTetrahedron_zero_one_two (l01 l02 l03 l12 l13 θ : ℝ)
    (hl01 : 0 < l01) (hl02 : 0 ≤ l02) (hl12 : 0 ≤ l12) (h12 : 0 ≤ hingeRadical l01 l02 l12) :
    hyperboloidCosAngle (hingedTetrahedron l01 l02 l03 l12 l13 θ 0)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 1)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 2) = hingeX l01 l02 l12 / Real.sinh l02 := by
  rw [hyperboloidCosAngle_eq_cosh, hyperboloidDist_hingedTetrahedron_zero_one hl01.le,
    hyperboloidDist_hingedTetrahedron_zero_two hl01.ne' hl02 h12,
    hyperboloidDist_hingedTetrahedron_one_two hl01.ne' hl12 h12, hingeX_def, div_div]

theorem hyperboloidCosAngle_hingedTetrahedron_zero_one_three (l01 l02 l03 l12 l13 θ : ℝ)
    (hl01 : 0 < l01) (hl03 : 0 ≤ l03) (hl13 : 0 ≤ l13) (h13 : 0 ≤ hingeRadical l01 l03 l13) :
    hyperboloidCosAngle (hingedTetrahedron l01 l02 l03 l12 l13 θ 0)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 1)
      (hingedTetrahedron l01 l02 l03 l12 l13 θ 3) = hingeX l01 l03 l13 / Real.sinh l03 := by
  rw [hyperboloidCosAngle_eq_cosh, hyperboloidDist_hingedTetrahedron_zero_one hl01.le,
    hyperboloidDist_hingedTetrahedron_zero_three hl01.ne' hl03 h13,
    hyperboloidDist_hingedTetrahedron_one_three hl01.ne' hl13 h13, hingeX_def, div_div]

private lemma sin_angle_eq_hingeY_div {a b c : ℝ} {p q r : hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ hingeRadical a b c)
    (hcos : hyperboloidCosAngle p q r = hingeX a b c / Real.sinh b) :
    Real.sin (hyperboloidAngle p q r) = hingeY a b c / Real.sinh b := by
  have hsb := Real.sinh_pos_iff.mpr hb
  rw [sin_hyperboloidAngle_eq_sqrt, hcos,
    show 1 - (hingeX a b c / Real.sinh b) ^ 2 = (hingeY a b c / Real.sinh b) ^ 2 by
      field_simp [hsb.ne']; linarith [hingeX_sq_add_hingeY_sq ha.ne' hr],
    Real.sqrt_sq (div_nonneg (hingeY_nonneg ha) hsb.le)]

section FaceAngles
variable {l01 l02 l03 l12 l13 : ℝ} (hl01 : 0 < l01) (hl02 : 0 < l02) (hl03 : 0 < l03)
  (hl12 : 0 ≤ l12) (hl13 : 0 ≤ l13) (h12 : 0 ≤ hingeRadical l01 l02 l12)
  (h13 : 0 ≤ hingeRadical l01 l03 l13)
include hl01 hl02 hl03 hl12 hl13 h12 h13
/-- **Spherical law of cosines** at vertex `0` of `hingedTetrahedron`. -/
theorem hyperboloidCosAngle_hingedTetrahedron_zero_two_three (θ : ℝ) :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 θ
    hyperboloidCosAngle (v 0) (v 2) (v 3) =
      Real.cos (hyperboloidAngle (v 0) (v 1) (v 2)) *
          Real.cos (hyperboloidAngle (v 0) (v 1) (v 3)) +
        Real.sin (hyperboloidAngle (v 0) (v 1) (v 2)) *
          Real.sin (hyperboloidAngle (v 0) (v 1) (v 3)) * Real.cos θ := by
  dsimp only
  have hα := hyperboloidCosAngle_hingedTetrahedron_zero_one_two l01 l02 l03 l12 l13 θ
    hl01 hl02.le hl12 h12
  have hβ := hyperboloidCosAngle_hingedTetrahedron_zero_one_three l01 l02 l03 l12 l13 θ
    hl01 hl03.le hl13 h13
  rw [cos_hyperboloidAngle, cos_hyperboloidAngle, hα, hβ,
    sin_angle_eq_hingeY_div hl01 hl02 h12 hα, sin_angle_eq_hingeY_div hl01 hl03 h13 hβ,
    hyperboloidCosAngle_eq_cosh, hyperboloidDist_hingedTetrahedron_zero_two hl01.ne' hl02.le h12,
    hyperboloidDist_hingedTetrahedron_zero_three hl01.ne' hl03.le h13,
    cosh_hyperboloidDist_hingedTetrahedron_two_three hl01.ne' h12 h13,
    hingeCenter_eq_sub_hingeX_mul, hingeAmplitude_eq_hingeY_mul]
  have hs2 := (Real.sinh_pos_iff.mpr hl02).ne'; have hs3 := (Real.sinh_pos_iff.mpr hl03).ne'
  field_simp [hs2, hs3]; ring

/-- At `θ = 0`, the vertex angle `∠₀(2, 3)` equals `|∠₀(1, 2) - ∠₀(1, 3)|`. -/
theorem hyperboloidAngle_hingedTetrahedron_zero_two_three_zero :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 0
    hyperboloidAngle (v 0) (v 2) (v 3) =
      |hyperboloidAngle (v 0) (v 1) (v 2) - hyperboloidAngle (v 0) (v 1) (v 3)| := by
  dsimp only; set v := hingedTetrahedron l01 l02 l03 l12 l13 0
  have hc := hyperboloidCosAngle_hingedTetrahedron_zero_two_three hl01 hl02 hl03 hl12 hl13 h12 h13 0
  dsimp only at hc; rw [Real.cos_zero, mul_one, ← Real.cos_sub] at hc
  rw [hyperboloidAngle_def, hc, ← Real.cos_abs]
  have h1 := hyperboloidAngle_nonneg (v 0) (v 1) (v 2)
  have h2 := hyperboloidAngle_le_pi (v 0) (v 1) (v 2)
  have h3 := hyperboloidAngle_nonneg (v 0) (v 1) (v 3)
  have h4 := hyperboloidAngle_le_pi (v 0) (v 1) (v 3)
  exact Real.arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma cos_hinged_pi :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
    hyperboloidCosAngle (v 0) (v 2) (v 3) =
      Real.cos (hyperboloidAngle (v 0) (v 1) (v 2) + hyperboloidAngle (v 0) (v 1) (v 3)) := by
  dsimp only; have hc := hyperboloidCosAngle_hingedTetrahedron_zero_two_three
    hl01 hl02 hl03 hl12 hl13 h12 h13 Real.pi
  dsimp only at hc; rw [Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, ← Real.cos_add] at hc; exact hc

/-- At `θ = π` with `∠₀(1, 2) + ∠₀(1, 3) ≤ π`, `∠₀(2, 3) = ∠₀(1, 2) + ∠₀(1, 3)`. -/
theorem hyperboloidAngle_hingedTetrahedron_zero_two_three_pi_of_add_le
    (hadd : let v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
      hyperboloidAngle (v 0) (v 1) (v 2) + hyperboloidAngle (v 0) (v 1) (v 3) ≤ Real.pi) :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
    hyperboloidAngle (v 0) (v 2) (v 3) =
      hyperboloidAngle (v 0) (v 1) (v 2) + hyperboloidAngle (v 0) (v 1) (v 3) := by
  dsimp only at hadd ⊢; rw [hyperboloidAngle_def, cos_hinged_pi hl01 hl02 hl03 hl12 hl13 h12 h13]
  exact Real.arccos_cos
    (add_nonneg (hyperboloidAngle_nonneg _ _ _) (hyperboloidAngle_nonneg _ _ _)) hadd

/-- At `θ = π` with `π < ∠₀(1, 2) + ∠₀(1, 3)`, `∠₀(2, 3) = 2 * π - (∠₀(1, 2) + ∠₀(1, 3))`. -/
theorem hyperboloidAngle_hingedTetrahedron_zero_two_three_pi_of_pi_lt_add
    (hadd : let v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
      Real.pi < hyperboloidAngle (v 0) (v 1) (v 2) + hyperboloidAngle (v 0) (v 1) (v 3)) :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
    hyperboloidAngle (v 0) (v 2) (v 3) =
      2 * Real.pi - (hyperboloidAngle (v 0) (v 1) (v 2) + hyperboloidAngle (v 0) (v 1) (v 3)) := by
  dsimp only at hadd ⊢; set v := hingedTetrahedron l01 l02 l03 l12 l13 Real.pi
  rw [hyperboloidAngle_def, cos_hinged_pi hl01 hl02 hl03 hl12 hl13 h12 h13, ← Real.cos_two_pi_sub]
  have hα := hyperboloidAngle_le_pi (v 0) (v 1) (v 2)
  have hβ := hyperboloidAngle_le_pi (v 0) (v 1) (v 3)
  exact Real.arccos_cos (by linarith) (by linarith)
end FaceAngles

/-- Exact lower-triangular determinant of the ambient coordinate matrix of `hingedTetrahedron`. -/
theorem det_hyperboloidCoordMatrix_hingedTetrahedron (l01 l02 l03 l12 l13 θ : ℝ) :
    (hyperboloidCoordMatrix (hingedTetrahedron l01 l02 l03 l12 l13 θ)).det =
      Real.sinh l01 * hingeY l01 l02 l12 * (hingeY l01 l03 l13 * Real.sin θ) := by
  rw [Matrix.det_fin_four]
  simp only [hyperboloidCoordMatrix_zero, hyperboloidCoordMatrix_one,
    hyperboloidCoordMatrix_two, hyperboloidCoordMatrix_three, hingedTetrahedron_zero,
    hingedTetrahedron_one, hingedTetrahedron_two, hingedTetrahedron_three, coe_parametrization,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_sq_toLp_three]
  norm_num [mul_assoc]

/-- Linear independence characterization of `hingedTetrahedron` (`0 < l01`). -/
theorem linearIndependent_hingedTetrahedron_iff {l01 l02 l03 l12 l13 θ : ℝ}
    (hl01 : 0 < l01) (hl02 : 0 ≤ l02) (hl03 : 0 ≤ l03) (hl12 : 0 ≤ l12) (hl13 : 0 ≤ l13) :
    LinearIndependent ℝ
      (fun i ↦ (hingedTetrahedron l01 l02 l03 l12 l13 θ i : ℝ × EuclideanSpace ℝ (Fin 3))) ↔
      IsStrictTriangleSides l01 l02 l12 ∧ IsStrictTriangleSides l01 l03 l13 ∧
        Real.sin θ ≠ 0 := by
  have hs := (Real.sinh_pos_iff.mpr hl01).ne'
  rw [linearIndependent_iff_det_hyperboloidCoordMatrix_ne_zero,
    det_hyperboloidCoordMatrix_hingedTetrahedron, ← hingeRadical_pos_iff hl01.le hl02 hl12,
    ← hingeRadical_pos_iff hl01.le hl03 hl13, hingeY_def, hingeY_def]
  simp only [mul_ne_zero_iff, div_ne_zero_iff, hs, ne_eq, not_false_eq_true, and_true, true_and,
    Real.sqrt_ne_zero']
end HingedTetrahedron

/-! ### Triangle and tetrahedron existence criteria -/

section ExistenceCriteria

/-- **Weak hyperbolic triangle realizability** on `hyperboloid (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_hyperboloid_triangle_iff_weak {a b c : ℝ} :
    (∃ p q r : hyperboloid (EuclideanSpace ℝ (Fin 3)),
      hyperboloidDist p q = a ∧ hyperboloidDist p r = b ∧ hyperboloidDist q r = c) ↔
      IsTriangleSides a b c := by
  refine ⟨fun ⟨p, q, r, hpq, hpr, hqr⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hpq; subst hpr; subst hqr
    exact ⟨hyperboloidDist_nonneg p q, hyperboloidDist_nonneg p r, hyperboloidDist_nonneg q r,
      by simpa [hyperboloidDist_comm r q] using hyperboloidDist_triangle p r q,
      hyperboloidDist_triangle p q r,
      by simpa [hyperboloidDist_comm q p] using hyperboloidDist_triangle q p r⟩
  · rcases eq_or_lt_of_le h.1 with rfl | ha
    · have hbc : b = c := le_antisymm (by linarith [h.2.2.2.2.1]) (by linarith [h.2.2.2.2.2])
      subst hbc; let v := hingedTetrahedron b 0 0 0 0 0
      exact ⟨v 0, v 0, v 1, hyperboloidDist_self (v 0),
        hyperboloidDist_hingedTetrahedron_zero_one h.2.1,
        hyperboloidDist_hingedTetrahedron_zero_one h.2.1⟩
    · have hr := cosh_sub_sq_nonneg_of_isTriangleSides h; let v := hingedTetrahedron a b b c c 0
      exact ⟨v 0, v 1, v 2, hyperboloidDist_hingedTetrahedron_zero_one ha.le,
        hyperboloidDist_hingedTetrahedron_zero_two ha.ne' h.2.1 hr,
        hyperboloidDist_hingedTetrahedron_one_two ha.ne' h.2.2.1 hr⟩

/-- **Strict hyperbolic triangle realizability** on `hyperboloid (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_noncollinear_hyperboloid_triangle_iff_strict {a b c : ℝ} :
    (∃ p q r : hyperboloid (EuclideanSpace ℝ (Fin 3)), IsNoncollinearTriple p q r ∧
      hyperboloidDist p q = a ∧ hyperboloidDist p r = b ∧ hyperboloidDist q r = c) ↔
      IsStrictTriangleSides a b c := by
  refine ⟨fun ⟨p, q, r, hnc, hpq, hpr, hqr⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hpq; subst hpr; subst hqr; rcases isNoncollinearTriple_iff.mp hnc with ⟨h1, h2, h3⟩
    exact ⟨(hyperboloidDist_pos_iff p q).mpr (ne_of_isNoncollinearTriple_pq hnc),
      (hyperboloidDist_pos_iff p r).mpr (ne_of_isNoncollinearTriple_pr hnc),
      (hyperboloidDist_pos_iff q r).mpr (ne_of_isNoncollinearTriple_qr hnc), h3, h2, h1⟩
  · obtain ⟨p, q, r, hpq, hpr, hqr⟩ := exists_hyperboloid_triangle_iff_weak.mpr h.to_weak
    refine ⟨p, q, r, ?_, hpq, hpr, hqr⟩
    rw [isNoncollinearTriple_iff, hpq, hpr, hqr]; exact ⟨h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.1⟩

private lemma triangle_sides_of_hyperboloid (p q r : hyperboloid (EuclideanSpace ℝ (Fin 3))) :
    IsTriangleSides (hyperboloidDist p q) (hyperboloidDist p r) (hyperboloidDist q r) :=
  exists_hyperboloid_triangle_iff_weak.mp ⟨p, q, r, rfl, rfl, rfl⟩

private lemma oppEdge_lt_iff_sq_lt {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : l01 ≠ 0) (hl23 : 0 ≤ l23)
    (hr12 : 0 ≤ hingeRadical l01 l02 l12) (hr13 : 0 ≤ hingeRadical l01 l03 l13) :
    (minOppEdge l01 l02 l03 l12 l13 < l23 ∧ l23 < maxOppEdge l01 l02 l03 l12 l13) ↔
      (Real.cosh l23 - hingeCenter l01 l02 l03 l12 l13) ^ 2 <
        hingeAmplitude l01 l02 l03 l12 l13 ^ 2 := by
  have h1 := Real.cosh_lt_cosh (x := minOppEdge l01 l02 l03 l12 l13) (y := l23)
  have h2 := Real.cosh_lt_cosh (x := l23) (y := maxOppEdge l01 l02 l03 l12 l13)
  simp only [abs_of_nonneg (minOppEdge_nonneg hl01 hr12 hr13), abs_of_nonneg hl23,
    abs_of_nonneg (maxOppEdge_nonneg hl01 hr12 hr13), cosh_minOppEdge hl01 hr12 hr13,
    cosh_maxOppEdge hl01 hr12 hr13] at h1 h2
  rw [← h1, ← h2, sq_lt_sq, abs_of_nonneg (hingeAmplitude_nonneg _ _ _ _ _), abs_lt]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma oppEdge_le_iff_sq_le {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : l01 ≠ 0) (hl23 : 0 ≤ l23)
    (hr12 : 0 ≤ hingeRadical l01 l02 l12) (hr13 : 0 ≤ hingeRadical l01 l03 l13) :
    (minOppEdge l01 l02 l03 l12 l13 ≤ l23 ∧ l23 ≤ maxOppEdge l01 l02 l03 l12 l13) ↔
      (Real.cosh l23 - hingeCenter l01 l02 l03 l12 l13) ^ 2 ≤
        hingeAmplitude l01 l02 l03 l12 l13 ^ 2 := by
  have h1 := Real.cosh_le_cosh (x := minOppEdge l01 l02 l03 l12 l13) (y := l23)
  have h2 := Real.cosh_le_cosh (x := l23) (y := maxOppEdge l01 l02 l03 l12 l13)
  simp only [abs_of_nonneg (minOppEdge_nonneg hl01 hr12 hr13), abs_of_nonneg hl23,
    abs_of_nonneg (maxOppEdge_nonneg hl01 hr12 hr13), cosh_minOppEdge hl01 hr12 hr13,
    cosh_maxOppEdge hl01 hr12 hr13] at h1 h2
  rw [← h1, ← h2, sq_le_sq, abs_of_nonneg (hingeAmplitude_nonneg _ _ _ _ _), abs_le]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma hinged_realizes_of_cos {l01 l02 l03 l12 l13 l23 θ : ℝ} (hl01 : 0 < l01)
    (h12 : IsTriangleSides l01 l02 l12) (h13 : IsTriangleSides l01 l03 l13) (hl23 : 0 ≤ l23)
    (hcos : hingeCenter l01 l02 l03 l12 l13 - hingeAmplitude l01 l02 l03 l12 l13 * Real.cos θ =
      Real.cosh l23) :
    let v := hingedTetrahedron l01 l02 l03 l12 l13 θ
    hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
      hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
      hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23 := by
  have hr12 := cosh_sub_sq_nonneg_of_isTriangleSides h12
  have hr13 := cosh_sub_sq_nonneg_of_isTriangleSides h13
  exact ⟨hyperboloidDist_hingedTetrahedron_zero_one hl01.le,
    hyperboloidDist_hingedTetrahedron_zero_two hl01.ne' h12.2.1 hr12,
    hyperboloidDist_hingedTetrahedron_zero_three hl01.ne' h13.2.1 hr13,
    hyperboloidDist_hingedTetrahedron_one_two hl01.ne' h12.2.2.1 hr12,
    hyperboloidDist_hingedTetrahedron_one_three hl01.ne' h13.2.2.1 hr13,
    Real.cosh_injOn (hyperboloidDist_nonneg _ _) hl23
      (by rw [cosh_hyperboloidDist_hingedTetrahedron_two_three hl01.ne' hr12 hr13, hcos])⟩

private lemma cos_arccos_hinge {C S y : ℝ} (hS : 0 < S) (hlo : -S ≤ y - C) (hhi : y - C ≤ S) :
    C - S * Real.cos (Real.arccos ((C - y) / S)) = y := by
  rw [Real.cos_arccos ((le_div_iff₀ hS).mpr (by linarith)) ((div_le_iff₀ hS).mpr (by linarith))]
  field_simp [hS.ne']; ring

private lemma sq_lt_of_det_lt {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : 0 < l01)
    (hr12 : 0 ≤ hingeRadical l01 l02 l12) (hr13 : 0 ≤ hingeRadical l01 l03 l13)
    (hdet : (edgeCosMatrix (Real.cosh l01) (Real.cosh l02) (Real.cosh l03)
      (Real.cosh l12) (Real.cosh l13) (Real.cosh l23)).det < 0) :
    (Real.cosh l23 - hingeCenter l01 l02 l03 l12 l13) ^ 2 <
      hingeAmplitude l01 l02 l03 l12 l13 ^ 2 := by
  rw [det_edgeCosMatrix_cosh_eq_hinge hl01.ne', ← hingeAmplitude_sq hr12 hr13] at hdet
  nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hl01)]

/-- **Strict compact hyperbolic tetrahedron existence criterion** on
`hyperboloid (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_linearIndependent_hyperboloid_iff_strict_hinge {l01 l02 l03 l12 l13 l23 : ℝ} :
    (∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) ∧
      hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
      hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
      hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23) ↔
      IsStrictTriangleSides l01 l02 l12 ∧ IsStrictTriangleSides l01 l03 l13 ∧
        minOppEdge l01 l02 l03 l12 l13 < l23 ∧ l23 < maxOppEdge l01 l02 l03 l12 l13 := by
  constructor
  · rintro ⟨v, hli, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hl01 : 0 < hyperboloidDist (v 0) (v 1) := (hyperboloidDist_pos_iff _ _).mpr
      fun heq ↦ Fin.zero_ne_one (hli.injective (congrArg Subtype.val heq))
    have h12 := triangle_sides_of_hyperboloid (v 0) (v 1) (v 2)
    have h13 := triangle_sides_of_hyperboloid (v 0) (v 1) (v 3)
    have hr12 := cosh_sub_sq_nonneg_of_isTriangleSides h12
    have hr13 := cosh_sub_sq_nonneg_of_isTriangleSides h13
    have hsq := sq_lt_of_det_lt hl01 hr12 hr13
      ((det_edgeCosMatrix_lt_zero_iff_linearIndependent v).mpr hli)
    have hprod := lt_of_le_of_lt (sq_nonneg _) hsq
    rw [hingeAmplitude_sq hr12 hr13,
      div_pos_iff_of_pos_right (pow_pos (Real.sinh_pos_iff.mpr hl01) 4)] at hprod
    exact ⟨(hingeRadical_pos_iff h12.1 h12.2.1 h12.2.2.1).mp
        (lt_of_le_of_ne hr12 fun h0 ↦ by rw [← h0, zero_mul] at hprod; exact lt_irrefl _ hprod),
      (hingeRadical_pos_iff h13.1 h13.2.1 h13.2.2.1).mp
        (lt_of_le_of_ne hr13 fun h0 ↦ by rw [← h0, mul_zero] at hprod; exact lt_irrefl _ hprod),
      (oppEdge_lt_iff_sq_lt hl01.ne' (hyperboloidDist_nonneg _ _) hr12 hr13).mpr hsq⟩
  · rintro ⟨h12, h13, hmin, hmax⟩
    have hl01 := h12.1; have hr12 := (cosh_sub_sq_pos_of_isStrictTriangleSides h12).le
    have hr13 := (cosh_sub_sq_pos_of_isStrictTriangleSides h13).le
    have hl23 : 0 ≤ l23 := (lt_of_le_of_lt (minOppEdge_nonneg hl01.ne' hr12 hr13) hmin).le
    have hamp := hingeAmplitude_pos_of_isStrictTriangleSides h12 h13
    rcases abs_lt.mp ((sq_lt_sq.mp ((oppEdge_lt_iff_sq_lt hl01.ne' hl23 hr12 hr13).mp
      ⟨hmin, hmax⟩)).trans_eq (abs_of_pos hamp)) with ⟨hlo, hhi⟩
    set c := (hingeCenter l01 l02 l03 l12 l13 - Real.cosh l23) /
      hingeAmplitude l01 l02 l03 l12 l13
    have hc_lo : -1 < c := (lt_div_iff₀ hamp).mpr (by linarith)
    have hc_hi : c < 1 := (div_lt_iff₀ hamp).mpr (by linarith)
    exact ⟨hingedTetrahedron l01 l02 l03 l12 l13 (Real.arccos c),
      (linearIndependent_hingedTetrahedron_iff hl01 h12.2.1.le h13.2.1.le h12.2.2.1.le
        h13.2.2.1.le).mpr ⟨h12, h13, by
          rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by nlinarith)).ne'⟩,
      hinged_realizes_of_cos hl01 h12.to_weak h13.to_weak hl23
        (cos_arccos_hinge hamp hlo.le hhi.le)⟩

/-- **Equivalent (`List.TFAE`) characterizations** of nondegenerate hyperbolic tetrahedra. -/
theorem exists_linearIndependent_hyperboloid_tfae (l01 l02 l03 l12 l13 l23 : ℝ) :
    List.TFAE [
      ∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
        LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) ∧
        hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
        hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
        hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23,
      IsStrictTriangleSides l01 l02 l12 ∧ IsStrictTriangleSides l01 l03 l13 ∧
        minOppEdge l01 l02 l03 l12 l13 < l23 ∧ l23 < maxOppEdge l01 l02 l03 l12 l13,
      0 < hingeRadical l01 l02 l12 ∧ 0 < hingeRadical l01 l03 l13 ∧
        0 < l01 ∧ 0 ≤ l02 ∧ 0 ≤ l03 ∧ 0 ≤ l12 ∧ 0 ≤ l13 ∧ 0 ≤ l23 ∧
        (edgeCosMatrix (Real.cosh l01) (Real.cosh l02) (Real.cosh l03)
          (Real.cosh l12) (Real.cosh l13) (Real.cosh l23)).det < 0 ] := by
  tfae_have 1 ↔ 2 := exists_linearIndependent_hyperboloid_iff_strict_hinge
  tfae_have 1 → 3 := by
    rintro ⟨v, hli, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h2 := exists_linearIndependent_hyperboloid_iff_strict_hinge.mp
      ⟨v, hli, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨cosh_sub_sq_pos_of_isStrictTriangleSides h2.1,
      cosh_sub_sq_pos_of_isStrictTriangleSides h2.2.1, h2.1.1, hyperboloidDist_nonneg _ _,
      hyperboloidDist_nonneg _ _, hyperboloidDist_nonneg _ _, hyperboloidDist_nonneg _ _,
      hyperboloidDist_nonneg _ _, (det_edgeCosMatrix_lt_zero_iff_linearIndependent v).mpr hli⟩
  tfae_have 3 → 2 := fun ⟨hr12, hr13, hl01, hl02, hl03, hl12, hl13, hl23, hdet⟩ ↦
    ⟨(hingeRadical_pos_iff hl01.le hl02 hl12).mp hr12,
      (hingeRadical_pos_iff hl01.le hl03 hl13).mp hr13,
      (oppEdge_lt_iff_sq_lt hl01.ne' hl23 hr12.le hr13.le).mpr
        (sq_lt_of_det_lt hl01 hr12.le hr13.le hdet)⟩
  tfae_finish

/-- **Weak `4`-point realization criterion for `0 < l01`**, allowing degenerate configurations. -/
theorem exists_hyperboloid_iff_weak_hinge {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : 0 < l01) :
    (∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
      hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
      hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23) ↔
      IsTriangleSides l01 l02 l12 ∧ IsTriangleSides l01 l03 l13 ∧
        minOppEdge l01 l02 l03 l12 l13 ≤ l23 ∧ l23 ≤ maxOppEdge l01 l02 l03 l12 l13 := by
  constructor
  · rintro ⟨v, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h12 := triangle_sides_of_hyperboloid (v 0) (v 1) (v 2)
    have h13 := triangle_sides_of_hyperboloid (v 0) (v 1) (v 3)
    have hr12 := cosh_sub_sq_nonneg_of_isTriangleSides h12
    have hr13 := cosh_sub_sq_nonneg_of_isTriangleSides h13
    have hdet := det_edgeCosMatrix_nonpos_of_hyperboloid v
    rw [det_edgeCosMatrix_cosh_eq_hinge hl01.ne', ← hingeAmplitude_sq hr12 hr13] at hdet
    exact ⟨h12, h13, (oppEdge_le_iff_sq_le hl01.ne' (hyperboloidDist_nonneg _ _) hr12 hr13).mpr
      (by nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hl01)])⟩
  · rintro ⟨h12, h13, hmin, hmax⟩
    have hr12 := cosh_sub_sq_nonneg_of_isTriangleSides h12
    have hr13 := cosh_sub_sq_nonneg_of_isTriangleSides h13
    have hl23 : 0 ≤ l23 := le_trans (minOppEdge_nonneg hl01.ne' hr12 hr13) hmin
    rcases abs_le.mp ((sq_le_sq.mp ((oppEdge_le_iff_sq_le hl01.ne' hl23 hr12 hr13).mp
      ⟨hmin, hmax⟩)).trans_eq (abs_of_nonneg (hingeAmplitude_nonneg _ _ _ _ _))) with ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le (hingeAmplitude_nonneg l01 l02 l03 l12 l13) with hzero | hamp
    · exact ⟨hingedTetrahedron l01 l02 l03 l12 l13 0,
        hinged_realizes_of_cos hl01 h12 h13 hl23 (by rw [← hzero]; linarith)⟩
    · exact ⟨hingedTetrahedron l01 l02 l03 l12 l13 (Real.arccos
        ((hingeCenter l01 l02 l03 l12 l13 - Real.cosh l23) / hingeAmplitude l01 l02 l03 l12 l13)),
        hinged_realizes_of_cos hl01 h12 h13 hl23 (cos_arccos_hinge hamp hlo hhi)⟩

/-- **Boundary `l01 = 0` realization criterion**: when `l01 = 0`, vertices `0` and `1` coincide. -/
theorem exists_hyperboloid_iff_of_l01_eq_zero {l01 l02 l03 l12 l13 l23 : ℝ} (hl01 : l01 = 0) :
    (∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
      hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
      hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23) ↔
      0 ≤ l02 ∧ 0 ≤ l03 ∧ l02 = l12 ∧ l03 = l13 ∧ IsTriangleSides l02 l03 l23 := by
  subst hl01
  refine ⟨fun ⟨v, h01, h02, h03, h12, h13, h23⟩ ↦ ?_, fun ⟨_, _, h12, h13, htri⟩ ↦ ?_⟩
  · subst h02; subst h03; subst h23
    have hv := (hyperboloidDist_eq_zero_iff (v 0) (v 1)).mp h01
    exact ⟨hyperboloidDist_nonneg _ _, hyperboloidDist_nonneg _ _,
      by rw [hv, h12], by rw [hv, h13], triangle_sides_of_hyperboloid (v 0) (v 2) (v 3)⟩
  · obtain ⟨p, q, r, hpq, hpr, hqr⟩ := exists_hyperboloid_triangle_iff_weak.mpr htri
    exact ⟨![p, p, q, r], hyperboloidDist_self p, hpq, hpr, h12 ▸ hpq, h13 ▸ hpr, hqr⟩

/-- **Full unconditional weak existence criterion** across all of `ℝ^6`. -/
theorem exists_hyperboloid_iff_all (l01 l02 l03 l12 l13 l23 : ℝ) :
    (∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      hyperboloidDist (v 0) (v 1) = l01 ∧ hyperboloidDist (v 0) (v 2) = l02 ∧
      hyperboloidDist (v 0) (v 3) = l03 ∧ hyperboloidDist (v 1) (v 2) = l12 ∧
      hyperboloidDist (v 1) (v 3) = l13 ∧ hyperboloidDist (v 2) (v 3) = l23) ↔
      (0 < l01 ∧ IsTriangleSides l01 l02 l12 ∧ IsTriangleSides l01 l03 l13 ∧
        minOppEdge l01 l02 l03 l12 l13 ≤ l23 ∧ l23 ≤ maxOppEdge l01 l02 l03 l12 l13) ∨
      (l01 = 0 ∧ 0 ≤ l02 ∧ 0 ≤ l03 ∧ l02 = l12 ∧ l03 = l13 ∧ IsTriangleSides l02 l03 l23) := by
  rcases lt_trichotomy l01 0 with hneg | hzero | hpos
  · exact ⟨fun ⟨v, h01, _⟩ ↦ by linarith [hyperboloidDist_nonneg (v 0) (v 1)],
      fun h ↦ h.elim (fun ⟨hp, _⟩ ↦ by linarith) (fun ⟨hz, _⟩ ↦ by linarith)⟩
  · rw [exists_hyperboloid_iff_of_l01_eq_zero hzero]
    exact ⟨fun h ↦ Or.inr ⟨hzero, h⟩, fun h ↦ h.elim (fun ⟨hp, _⟩ ↦ by linarith) And.right⟩
  · rw [exists_hyperboloid_iff_weak_hinge hpos]
    exact ⟨fun h ↦ Or.inl ⟨hpos, h⟩, fun h ↦ h.elim And.right (fun ⟨hz, _⟩ ↦ by linarith)⟩

/-- Positive witness: a nondegenerate regular compact hyperbolic tetrahedron of edge length `1`. -/
theorem exists_linearIndependent_equilateral_one :
    ∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) ∧
      hyperboloidDist (v 0) (v 1) = 1 ∧ hyperboloidDist (v 0) (v 2) = 1 ∧
      hyperboloidDist (v 0) (v 3) = 1 ∧ hyperboloidDist (v 1) (v 2) = 1 ∧
      hyperboloidDist (v 1) (v 3) = 1 ∧ hyperboloidDist (v 2) (v 3) = 1 := by
  refine ((exists_linearIndependent_hyperboloid_tfae 1 1 1 1 1 1).out 1 3).mpr ?_
  have hr := cosh_sub_sq_pos_of_isStrictTriangleSides isStrictTriangleSides_one
  refine ⟨hr, hr, one_pos, zero_le_one, zero_le_one, zero_le_one, zero_le_one, zero_le_one, ?_⟩
  have hc : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  rw [show (edgeCosMatrix (Real.cosh 1) (Real.cosh 1) (Real.cosh 1) (Real.cosh 1)
      (Real.cosh 1) (Real.cosh 1)).det = -(Real.cosh 1 - 1) ^ 3 * (3 * Real.cosh 1 + 1) by
    rw [det_edgeCosMatrix_eq]; ring]
  nlinarith [pow_pos (show 0 < Real.cosh 1 - 1 by linarith) 3,
    show 0 < 3 * Real.cosh 1 + 1 by linarith]

/-- Negative witness: at `minOppEdge 1 1 1 1 1`, weak realizability holds but strict fails. -/
theorem not_exists_linearIndependent_at_minOppEdge_one :
    (∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      hyperboloidDist (v 0) (v 1) = 1 ∧ hyperboloidDist (v 0) (v 2) = 1 ∧
      hyperboloidDist (v 0) (v 3) = 1 ∧ hyperboloidDist (v 1) (v 2) = 1 ∧
      hyperboloidDist (v 1) (v 3) = 1 ∧
      hyperboloidDist (v 2) (v 3) = minOppEdge 1 1 1 1 1) ∧
    ¬ ∃ v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin 3))) ∧
      hyperboloidDist (v 0) (v 1) = 1 ∧ hyperboloidDist (v 0) (v 2) = 1 ∧
      hyperboloidDist (v 0) (v 3) = 1 ∧ hyperboloidDist (v 1) (v 2) = 1 ∧
      hyperboloidDist (v 1) (v 3) = 1 ∧
      hyperboloidDist (v 2) (v 3) = minOppEdge 1 1 1 1 1 := by
  have h1 := isStrictTriangleSides_one; have hr := (cosh_sub_sq_pos_of_isStrictTriangleSides h1).le
  exact ⟨(exists_hyperboloid_iff_weak_hinge one_pos).mpr
    ⟨h1.to_weak, h1.to_weak, le_rfl, minOppEdge_le_maxOppEdge one_ne_zero hr hr⟩,
    fun hex ↦ lt_irrefl _ (exists_linearIndependent_hyperboloid_iff_strict_hinge.mp hex).2.2.1⟩
end ExistenceCriteria
end TauCeti.Hyperboloid
