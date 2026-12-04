module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# General Euclidean Fermat--Torricelli Optimality and Uniqueness

This module establishes the general Hilbert/Euclidean theory of the Steiner--Fermat objective
`Q ↦ dist A Q + dist B Q + dist C Q` for three points `A, B, C` in any real inner-product affine
space:

1. **Predicates and symmetries**: `EuclideanGeometry.fermatObj`,
   `EuclideanGeometry.IsStrictFermatPoint` (`P₀ ≠ A, B, C` and pairwise angles `2π / 3`),
   `EuclideanGeometry.AllAnglesLeTwoPiDivThree`, and `EuclideanGeometry.AllAnglesLtTwoPiDivThree`,
   with permutation and isometry covariance.
2. **Global optimality and uniqueness**:
   - Any strict Fermat point `P₀` is the unique global minimizer of `fermatObj A B C`.
   - Whenever `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`, the vertex `A` itself is the unique global
     minimizer of `fermatObj A B C`, so no strict Fermat point exists.

## Main declarations

- `EuclideanGeometry.fermatObj`, `EuclideanGeometry.IsStrictFermatPoint`,
  `EuclideanGeometry.AllAnglesLeTwoPiDivThree`, `EuclideanGeometry.AllAnglesLtTwoPiDivThree`.
- `EuclideanGeometry.fermatObj_le_of_isStrictFermatPoint`,
  `EuclideanGeometry.eq_of_fermatObj_le_of_isStrictFermatPoint`,
  `EuclideanGeometry.fermatObj_le_vertex_of_two_pi_div_three_le`,
  `EuclideanGeometry.eq_vertex_of_fermatObj_le_of_two_pi_div_three_le`,
  `EuclideanGeometry.not_isStrictFermatPoint_of_two_pi_div_three_le`,
  `EuclideanGeometry.not_isStrictFermatPoint_of_not_allAnglesLt`.
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace Real

namespace EuclideanGeometry

section GeneralMetricAndInnerProduct

/-- The Fermat--Torricelli objective `Q ↦ dist A Q + dist B Q + dist C Q` measuring total
Euclidean distance from `Q` to the three points `A`, `B`, `C`. -/
noncomputable def fermatObj {P : Type*} [PseudoMetricSpace P] (A B C Q : P) : ℝ :=
  dist A Q + dist B Q + dist C Q

/-- Definitional unfolding of `EuclideanGeometry.fermatObj`. -/
@[simp, grind =]
theorem fermatObj_def {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj A B C Q = dist A Q + dist B Q + dist C Q :=
  rfl

/-- `fermatObj` is nonnegative. -/
theorem fermatObj_nonneg {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    0 ≤ fermatObj A B C Q := by
  simp only [fermatObj_def]
  positivity

/-- Symmetry of `fermatObj` under swapping `A` and `B`. -/
theorem fermatObj_swap_left {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj B A C Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- Symmetry of `fermatObj` under swapping `B` and `C`. -/
theorem fermatObj_swap_right {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj A C B Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- Cyclic invariance of `fermatObj`. -/
theorem fermatObj_cycle {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj B C A Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- `fermatObj` is preserved by metric isometries. -/
theorem fermatObj_isometry {P₁ P₂ : Type*} [PseudoMetricSpace P₁]
    [PseudoMetricSpace P₂] {f : P₁ → P₂} (hf : Isometry f) (A B C Q : P₁) :
    fermatObj (f A) (f B) (f C) (f Q) = fermatObj A B C Q := by
  simp only [fermatObj_def, hf.dist_eq]

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A point `P₀` is a *strict Fermat point* of `(A, B, C)` if `P₀` is distinct from `A`, `B`, `C`
and all three rays from `P₀` to `A`, `B`, `C` meet at pairwise angles `2π / 3`. -/
def IsStrictFermatPoint (A B C P₀ : P) : Prop :=
  P₀ ≠ A ∧ P₀ ≠ B ∧ P₀ ≠ C ∧
    ∠ A P₀ B = 2 * π / 3 ∧ ∠ B P₀ C = 2 * π / 3 ∧ ∠ C P₀ A = 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.IsStrictFermatPoint`. -/
theorem isStrictFermatPoint_def (A B C P₀ : P) :
    IsStrictFermatPoint A B C P₀ ↔
      P₀ ≠ A ∧ P₀ ≠ B ∧ P₀ ≠ C ∧
        ∠ A P₀ B = 2 * π / 3 ∧ ∠ B P₀ C = 2 * π / 3 ∧ ∠ C P₀ A = 2 * π / 3 :=
  Iff.rfl

/-- All three vertex angles of the triple `(A, B, C)` are at most `2π / 3`. -/
def AllAnglesLeTwoPiDivThree (A B C : P) : Prop :=
  ∠ B A C ≤ 2 * π / 3 ∧ ∠ A B C ≤ 2 * π / 3 ∧ ∠ A C B ≤ 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.AllAnglesLeTwoPiDivThree`. -/
@[simp, grind =]
theorem allAnglesLeTwoPiDivThree_def (A B C : P) :
    AllAnglesLeTwoPiDivThree A B C ↔
      ∠ B A C ≤ 2 * π / 3 ∧ ∠ A B C ≤ 2 * π / 3 ∧ ∠ A C B ≤ 2 * π / 3 :=
  Iff.rfl

/-- Strict non-degeneracy and angle condition: `A`, `B`, `C` are pairwise distinct and all three
interior angles are strictly less than `2π / 3`. -/
def AllAnglesLtTwoPiDivThree (A B C : P) : Prop :=
  A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
    ∠ B A C < 2 * π / 3 ∧ ∠ A B C < 2 * π / 3 ∧ ∠ A C B < 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.AllAnglesLtTwoPiDivThree`. -/
@[simp, grind =]
theorem allAnglesLtTwoPiDivThree_def (A B C : P) :
    AllAnglesLtTwoPiDivThree A B C ↔
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        ∠ B A C < 2 * π / 3 ∧ ∠ A B C < 2 * π / 3 ∧ ∠ A C B < 2 * π / 3 :=
  Iff.rfl

/-- `AllAnglesLtTwoPiDivThree` implies `AllAnglesLeTwoPiDivThree`. -/
theorem AllAnglesLtTwoPiDivThree.le {A B C : P} (h : AllAnglesLtTwoPiDivThree A B C) :
    AllAnglesLeTwoPiDivThree A B C :=
  ⟨h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

/-- Symmetry of `IsStrictFermatPoint` under swapping `B` and `C`. -/
theorem IsStrictFermatPoint.swap_right {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint A C B P₀ :=
  ⟨h.1, h.2.2.1, h.2.1,
    (angle_comm A P₀ C).trans h.2.2.2.2.2,
    (angle_comm C P₀ B).trans h.2.2.2.2.1,
    (angle_comm B P₀ A).trans h.2.2.2.1⟩

/-- Symmetry of `IsStrictFermatPoint` under swapping `A` and `B`. -/
theorem IsStrictFermatPoint.swap_left {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint B A C P₀ :=
  ⟨h.2.1, h.1, h.2.2.1,
    (angle_comm B P₀ A).trans h.2.2.2.1,
    (angle_comm A P₀ C).trans h.2.2.2.2.2,
    (angle_comm C P₀ B).trans h.2.2.2.2.1⟩

/-- Cyclic symmetry of `IsStrictFermatPoint`. -/
theorem IsStrictFermatPoint.cycle {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint B C A P₀ :=
  h.swap_left.swap_right

private lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma norm_eq_real_inner_iff_smul {u v : V} (hu : ‖u‖ = 1) :
    ⟪u, v⟫ = ‖v‖ ↔ v = ‖v‖ • u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : ‖v - ‖v‖ • u‖ ^ 2 = 0 := by
      have hvu : ⟪v, u⟫ = ‖v‖ := by rw [real_inner_comm, h]
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg v), hu, mul_one,
        real_inner_smul_right, hvu]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · conv_lhs => rw [h]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

private lemma unitVec_inner_eq_neg_half {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hθ : InnerProductGeometry.angle x y = 2 * π / 3) :
    ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ = -(1 / 2) := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [real_inner_smul_left, real_inner_smul_right,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hθ, cos_two_pi_div_three]
  field_simp [hx', hy']

private lemma unitVec_inner_le_neg_half {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hθ : 2 * π / 3 ≤ InnerProductGeometry.angle x y) :
    ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ ≤ -(1 / 2) := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hcos : Real.cos (InnerProductGeometry.angle x y) ≤ -(1 / 2) := by
    rw [← cos_two_pi_div_three]
    have h1 : 2 * π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h2 : InnerProductGeometry.angle x y ∈ Set.Icc (0 : ℝ) π :=
      ⟨InnerProductGeometry.angle_nonneg x y, InnerProductGeometry.angle_le_pi x y⟩
    exact Real.strictAntiOn_cos.antitoneOn h1 h2 hθ
  rw [real_inner_smul_left, real_inner_smul_right,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  calc ‖x‖⁻¹ * (‖y‖⁻¹ * (Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖)))
      = Real.cos (InnerProductGeometry.angle x y) := by field_simp [hx', hy']
    _ ≤ -(1 / 2) := hcos

private lemma inner_unitVec_add_vsub_le (X P₀ Q : P) (hPX : P₀ ≠ X) :
    dist X P₀ + ⟪‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀), P₀ -ᵥ Q⟫ ≤ dist X Q ∧
      (⟪‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀), X -ᵥ Q⟫ =
        dist X P₀ + ⟪‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀), P₀ -ᵥ Q⟫) := by
  have hvX : X -ᵥ P₀ ≠ 0 := vsub_ne_zero.mpr hPX.symm
  let u : V := ‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hvX
  have hcs : ⟪u, X -ᵥ Q⟫ ≤ ‖X -ᵥ Q‖ := by simpa [hu] using real_inner_le_norm u (X -ᵥ Q)
  have hsplit : ⟪u, X -ᵥ Q⟫ = dist X P₀ + ⟪u, P₀ -ᵥ Q⟫ := by
    have hid : X -ᵥ Q = (X -ᵥ P₀) + (P₀ -ᵥ Q) := (vsub_add_vsub_cancel X P₀ Q).symm
    rw [hid, inner_add_right, dist_eq_norm_vsub V X P₀]
    congr 1
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hvX)]
  refine ⟨?_, hsplit⟩
  rwa [dist_eq_norm_vsub V X Q, ← hsplit]

private lemma vsub_eq_norm_sub_norm_smul {X P₀ Q : P} (hPX : P₀ ≠ X)
    (heq : ⟪‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀), X -ᵥ Q⟫ = ‖X -ᵥ Q‖) :
    P₀ -ᵥ Q = (‖X -ᵥ Q‖ - ‖X -ᵥ P₀‖) • (‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀)) := by
  have hvX : X -ᵥ P₀ ≠ 0 := vsub_ne_zero.mpr hPX.symm
  let u : V := ‖X -ᵥ P₀‖⁻¹ • (X -ᵥ P₀)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hvX
  have hcol : X -ᵥ Q = ‖X -ᵥ Q‖ • u := (norm_eq_real_inner_iff_smul hu).mp heq
  have hXP : X -ᵥ P₀ = ‖X -ᵥ P₀‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hvX) _).symm
  calc P₀ -ᵥ Q = (X -ᵥ Q) - (X -ᵥ P₀) := by simp
    _ = ‖X -ᵥ Q‖ • u - ‖X -ᵥ P₀‖ • u := by conv_lhs => rw [hcol, hXP]
    _ = (‖X -ᵥ Q‖ - ‖X -ᵥ P₀‖) • u := (sub_smul _ _ _).symm

private lemma vsub_eq_norm_sub_norm_smul_rev {X A Q : P} (hAX : X ≠ A)
    (heq : ⟪‖X -ᵥ A‖⁻¹ • (X -ᵥ A), X -ᵥ Q⟫ = ‖X -ᵥ Q‖) :
    Q -ᵥ A = (‖X -ᵥ A‖ - ‖X -ᵥ Q‖) • (‖X -ᵥ A‖⁻¹ • (X -ᵥ A)) := by
  have hvX : X -ᵥ A ≠ 0 := vsub_ne_zero.mpr hAX
  let u : V := ‖X -ᵥ A‖⁻¹ • (X -ᵥ A)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hvX
  have hcol : X -ᵥ Q = ‖X -ᵥ Q‖ • u := (norm_eq_real_inner_iff_smul hu).mp heq
  have hXA : X -ᵥ A = ‖X -ᵥ A‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hvX) _).symm
  calc Q -ᵥ A = (X -ᵥ A) - (X -ᵥ Q) := by simp
    _ = ‖X -ᵥ A‖ • u - ‖X -ᵥ Q‖ • u := by conv_lhs => rw [hXA, hcol]
    _ = (‖X -ᵥ A‖ - ‖X -ᵥ Q‖) • u := (sub_smul _ _ _).symm

private lemma unitVec_sum_eq_zero_of_inner {u₁ u₂ u₃ : V}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (h12 : ⟪u₁, u₂⟫ = -(1 / 2)) (h23 : ⟪u₂, u₃⟫ = -(1 / 2))
    (h31 : ⟪u₃, u₁⟫ = -(1 / 2)) :
    u₁ + u₂ + u₃ = 0 := by
  have h13 : ⟪u₁, u₃⟫ = -(1 / 2) := by rw [real_inner_comm, h31]
  have hsq : ‖u₁ + u₂ + u₃‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, h1, h2, h3, h12, h23, h13]
    ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma linearIndependent_pair_of_abs_inner_lt_one {u₁ u₂ : V}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (habs : |⟪u₁, u₂⟫| < 1) :
    LinearIndependent ℝ ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • u₁ + c 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hsq : ‖c 0 • u₁ + c 1 • u₂‖ ^ 2 = 0 := by rw [hc', norm_zero, sq, mul_zero]
  rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at hsq
  have h2ab : 2 * |c 0 * c 1| ≤ c 0 ^ 2 + c 1 ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs (c 0), sq_abs (c 1), sq_nonneg (|c 0| - |c 1|)]
  have hcross : 2 * |c 0 * c 1 * ⟪u₁, u₂⟫| ≤ |⟪u₁, u₂⟫| * (c 0 ^ 2 + c 1 ^ 2) := by
    calc 2 * |c 0 * c 1 * ⟪u₁, u₂⟫|
        = |⟪u₁, u₂⟫| * (2 * |c 0 * c 1|) := by rw [abs_mul]; ring
      _ ≤ |⟪u₁, u₂⟫| * (c 0 ^ 2 + c 1 ^ 2) := mul_le_mul_of_nonneg_left h2ab (abs_nonneg _)
  have hle : (1 - |⟪u₁, u₂⟫|) * (c 0 ^ 2 + c 1 ^ 2) ≤ 0 := by
    have htri : c 0 ^ 2 + c 1 ^ 2 - |⟪u₁, u₂⟫| * (c 0 ^ 2 + c 1 ^ 2) ≤ 0 := by
      nlinarith [neg_abs_le (c 0 * c 1 * ⟪u₁, u₂⟫)]
    linarith
  have hsum0 : c 0 ^ 2 + c 1 ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (sub_pos.mpr habs)
  have hc0 : c 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c 1)]) (sq_nonneg _))
  have hc1 : c 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c 0)]) (sq_nonneg _))
  intro i
  fin_cases i <;> assumption

/-- **Global optimality of a strict Fermat point**: in any real Euclidean affine space, any
strict Fermat point `P₀` of `(A, B, C)` minimizes `fermatObj A B C`. -/
theorem fermatObj_le_of_isStrictFermatPoint {A B C P₀ : P} (hP : IsStrictFermatPoint A B C P₀)
    (Q : P) :
    fermatObj A B C P₀ ≤ fermatObj A B C Q := by
  rcases hP with ⟨hPA, hPB, hPC, hAPB, hBPC, hCPA⟩
  let u₁ : V := ‖A -ᵥ P₀‖⁻¹ • (A -ᵥ P₀)
  let u₂ : V := ‖B -ᵥ P₀‖⁻¹ • (B -ᵥ P₀)
  let u₃ : V := ‖C -ᵥ P₀‖⁻¹ • (C -ᵥ P₀)
  have hsum : u₁ + u₂ + u₃ = 0 :=
    unitVec_sum_eq_zero_of_inner
      (norm_smul_inv_norm (vsub_ne_zero.mpr hPA.symm))
      (norm_smul_inv_norm (vsub_ne_zero.mpr hPB.symm))
      (norm_smul_inv_norm (vsub_ne_zero.mpr hPC.symm))
      (unitVec_inner_eq_neg_half (vsub_ne_zero.mpr hPA.symm) (vsub_ne_zero.mpr hPB.symm) hAPB)
      (unitVec_inner_eq_neg_half (vsub_ne_zero.mpr hPB.symm) (vsub_ne_zero.mpr hPC.symm) hBPC)
      (unitVec_inner_eq_neg_half (vsub_ne_zero.mpr hPC.symm) (vsub_ne_zero.mpr hPA.symm) hCPA)
  have hleA := (inner_unitVec_add_vsub_le A P₀ Q hPA).1
  have hleB := (inner_unitVec_add_vsub_le B P₀ Q hPB).1
  have hleC := (inner_unitVec_add_vsub_le C P₀ Q hPC).1
  have hinner0 : ⟪u₁, P₀ -ᵥ Q⟫ + ⟪u₂, P₀ -ᵥ Q⟫ + ⟪u₃, P₀ -ᵥ Q⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, hsum, inner_zero_left]
  simp only [fermatObj_def]
  linarith

/-- **Uniqueness of the strict Fermat point**: any point `Q` achieving `fermatObj A B C Q ≤
fermatObj A B C P₀` equals `P₀`. -/
theorem eq_of_fermatObj_le_of_isStrictFermatPoint {A B C P₀ Q : P}
    (hP : IsStrictFermatPoint A B C P₀) (hQ : fermatObj A B C Q ≤ fermatObj A B C P₀) :
    Q = P₀ := by
  rcases hP with ⟨hPA, hPB, hPC, hAPB, hBPC, hCPA⟩
  have hvA : A -ᵥ P₀ ≠ 0 := vsub_ne_zero.mpr hPA.symm
  have hvB : B -ᵥ P₀ ≠ 0 := vsub_ne_zero.mpr hPB.symm
  have hvC : C -ᵥ P₀ ≠ 0 := vsub_ne_zero.mpr hPC.symm
  let u₁ : V := ‖A -ᵥ P₀‖⁻¹ • (A -ᵥ P₀)
  let u₂ : V := ‖B -ᵥ P₀‖⁻¹ • (B -ᵥ P₀)
  let u₃ : V := ‖C -ᵥ P₀‖⁻¹ • (C -ᵥ P₀)
  have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm hvA
  have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm hvB
  have h12 : ⟪u₁, u₂⟫ = -(1 / 2) := unitVec_inner_eq_neg_half hvA hvB hAPB
  have hsum : u₁ + u₂ + u₃ = 0 :=
    unitVec_sum_eq_zero_of_inner hu₁ hu₂ (norm_smul_inv_norm hvC) h12
      (unitVec_inner_eq_neg_half hvB hvC hBPC) (unitVec_inner_eq_neg_half hvC hvA hCPA)
  have hleA := inner_unitVec_add_vsub_le A P₀ Q hPA
  have hleB := inner_unitVec_add_vsub_le B P₀ Q hPB
  have hleC := inner_unitVec_add_vsub_le C P₀ Q hPC
  have hinner0 : ⟪u₁, P₀ -ᵥ Q⟫ + ⟪u₂, P₀ -ᵥ Q⟫ + ⟪u₃, P₀ -ᵥ Q⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, hsum, inner_zero_left]
  simp only [fermatObj_def] at hQ
  have heqA : ⟪u₁, A -ᵥ Q⟫ = ‖A -ᵥ Q‖ := by
    rw [← dist_eq_norm_vsub V A Q, hleA.2]
    linarith [hleA.1, hleB.1, hleC.1]
  have heqB : ⟪u₂, B -ᵥ Q⟫ = ‖B -ᵥ Q‖ := by
    rw [← dist_eq_norm_vsub V B Q, hleB.2]
    linarith [hleA.1, hleB.1, hleC.1]
  have hdiffA := vsub_eq_norm_sub_norm_smul hPA heqA
  have hdiffB := vsub_eq_norm_sub_norm_smul hPB heqB
  have hlin := linearIndependent_pair_of_abs_inner_lt_one hu₁ hu₂ (by rw [h12]; norm_num)
  have hcomb : (‖A -ᵥ Q‖ - ‖A -ᵥ P₀‖) • u₁ + (-(‖B -ᵥ Q‖ - ‖B -ᵥ P₀‖)) • u₂ = 0 := by
    rw [neg_smul, ← hdiffA, ← hdiffB, add_neg_cancel]
  have hc0 : ‖A -ᵥ Q‖ - ‖A -ᵥ P₀‖ = 0 :=
    Fintype.linearIndependent_iff.mp hlin ![‖A -ᵥ Q‖ - ‖A -ᵥ P₀‖, -(‖B -ᵥ Q‖ - ‖B -ᵥ P₀‖)]
      (by rw [Fin.sum_univ_two]; exact hcomb) 0
  exact (vsub_eq_zero_iff_eq.mp (by rw [hdiffA, hc0, zero_smul])).symm

/-- **Vertex optimality at large angle**: if `2π / 3 ≤ ∠ B A C` (or if `A = B` or `A = C`), then
the vertex `A` minimizes `fermatObj A B C`. -/
theorem fermatObj_le_vertex_of_two_pi_div_three_le {A B C : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) (Q : P) :
    fermatObj A B C A ≤ fermatObj A B C Q := by
  rcases h with rfl | rfl | hAng
  · simp only [fermatObj_def, dist_self, zero_add]
    linarith [dist_triangle A Q C, dist_comm A C, dist_comm Q C, dist_nonneg (x := A) (y := Q)]
  · simp only [fermatObj_def, dist_self, add_zero]
    linarith [dist_triangle A Q B, dist_comm A B, dist_comm Q B, dist_nonneg (x := A) (y := Q)]
  · by_cases hAB : B = A
    · subst hAB; simp only [fermatObj_def, dist_self, zero_add]
      linarith [dist_triangle B Q C, dist_comm B C, dist_comm Q C, dist_nonneg (x := B) (y := Q)]
    by_cases hAC : C = A
    · subst hAC; simp only [fermatObj_def, dist_self, add_zero]
      linarith [dist_triangle C Q B, dist_comm C B, dist_comm Q B, dist_nonneg (x := C) (y := Q)]
    let u₁ : V := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)
    let u₂ : V := ‖C -ᵥ A‖⁻¹ • (C -ᵥ A)
    have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm (vsub_ne_zero.mpr hAB)
    have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm (vsub_ne_zero.mpr hAC)
    have h12 : ⟪u₁, u₂⟫ ≤ -(1 / 2) :=
      unitVec_inner_le_neg_half (vsub_ne_zero.mpr hAB) (vsub_ne_zero.mpr hAC) hAng
    have hnorm_sum : ‖u₁ + u₂‖ ≤ 1 := by
      have hsq : ‖u₁ + u₂‖ ^ 2 ≤ 1 ^ 2 := by rw [norm_add_sq_real, hu₁, hu₂]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hleB := (inner_unitVec_add_vsub_le B A Q (Ne.symm hAB)).1
    have hleC := (inner_unitVec_add_vsub_le C A Q (Ne.symm hAC)).1
    have hleA : ⟪u₁ + u₂, Q -ᵥ A⟫ ≤ dist A Q := by
      rw [dist_comm, dist_eq_norm_vsub V Q A]
      exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_sum)
    have hneg : ⟪u₁, A -ᵥ Q⟫ + ⟪u₂, A -ᵥ Q⟫ = -⟪u₁ + u₂, Q -ᵥ A⟫ := by
      rw [← inner_add_left, ← neg_vsub_eq_vsub_rev Q A, inner_neg_right]
    simp only [fermatObj_def, dist_self, zero_add]
    linarith

/-- **Uniqueness of the large-angle vertex minimizer**: if `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`,
and `fermatObj A B C Q ≤ fermatObj A B C A`, then `Q = A`. -/
theorem eq_vertex_of_fermatObj_le_of_two_pi_div_three_le {A B C Q : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) (hQ : fermatObj A B C Q ≤ fermatObj A B C A) :
    Q = A := by
  rcases h with rfl | rfl | hAng
  · simp only [fermatObj_def, dist_self, zero_add] at hQ
    have hdist0 : dist A Q ≤ 0 := by
      linarith [dist_triangle A Q C, dist_comm A C, dist_comm Q C]
    exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
  · simp only [fermatObj_def, dist_self, add_zero] at hQ
    have hdist0 : dist A Q ≤ 0 := by
      linarith [dist_triangle A Q B, dist_comm A B, dist_comm Q B]
    exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
  · by_cases hAB : B = A
    · subst hAB; simp only [fermatObj_def, dist_self, zero_add] at hQ
      have hdist0 : dist B Q ≤ 0 := by
        linarith [dist_triangle B Q C, dist_comm B C, dist_comm Q C]
      exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
    by_cases hAC : C = A
    · subst hAC; simp only [fermatObj_def, dist_self, add_zero] at hQ
      have hdist0 : dist C Q ≤ 0 := by
        linarith [dist_triangle C Q B, dist_comm C B, dist_comm Q B]
      exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
    let u₁ : V := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)
    let u₂ : V := ‖C -ᵥ A‖⁻¹ • (C -ᵥ A)
    have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm (vsub_ne_zero.mpr hAB)
    have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm (vsub_ne_zero.mpr hAC)
    have h12 : ⟪u₁, u₂⟫ ≤ -(1 / 2) :=
      unitVec_inner_le_neg_half (vsub_ne_zero.mpr hAB) (vsub_ne_zero.mpr hAC) hAng
    have hnorm_sum : ‖u₁ + u₂‖ ≤ 1 := by
      have hsq : ‖u₁ + u₂‖ ^ 2 ≤ 1 ^ 2 := by rw [norm_add_sq_real, hu₁, hu₂]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hleB := inner_unitVec_add_vsub_le B A Q (Ne.symm hAB)
    have hleC := inner_unitVec_add_vsub_le C A Q (Ne.symm hAC)
    have hleA : ⟪u₁ + u₂, Q -ᵥ A⟫ ≤ ‖Q -ᵥ A‖ :=
      (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_sum)
    have hneg : ⟪u₁, A -ᵥ Q⟫ + ⟪u₂, A -ᵥ Q⟫ = -⟪u₁ + u₂, Q -ᵥ A⟫ := by
      rw [← inner_add_left, ← neg_vsub_eq_vsub_rev Q A, inner_neg_right]
    simp only [fermatObj_def, dist_self, zero_add] at hQ
    by_cases hsum0 : u₁ + u₂ = 0
    · rw [hsum0, inner_zero_left, neg_zero] at hneg
      rw [dist_comm A Q, dist_eq_norm_vsub V Q A] at hQ
      have h0 : ‖Q -ᵥ A‖ = 0 := le_antisymm (by linarith [hleB.1, hleC.1]) (norm_nonneg _)
      exact vsub_eq_zero_iff_eq.mp (norm_eq_zero.mp h0)
    · have hu_ne : ⟪u₁, u₂⟫ ≠ -1 := fun h1 ↦ hsum0 <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_add_sq_real, hu₁, hu₂, h1]; ring
      have hge1 : -1 < ⟪u₁, u₂⟫ := lt_of_le_of_ne
        (by simpa [hu₁, hu₂] using neg_le_of_abs_le (abs_real_inner_le_norm u₁ u₂)) hu_ne.symm
      have habs : |⟪u₁, u₂⟫| < 1 := abs_lt.mpr ⟨hge1, by linarith⟩
      rw [dist_comm A Q, dist_eq_norm_vsub V Q A] at hQ
      have heqB : ⟪u₁, B -ᵥ Q⟫ = ‖B -ᵥ Q‖ := by
        rw [← dist_eq_norm_vsub V B Q, hleB.2]; linarith [hleB.1, hleC.1]
      have heqC : ⟪u₂, C -ᵥ Q⟫ = ‖C -ᵥ Q‖ := by
        rw [← dist_eq_norm_vsub V C Q, hleC.2]; linarith [hleB.1, hleC.1]
      have hdiffB := vsub_eq_norm_sub_norm_smul_rev hAB heqB
      have hdiffC := vsub_eq_norm_sub_norm_smul_rev hAC heqC
      have hlin := linearIndependent_pair_of_abs_inner_lt_one hu₁ hu₂ habs
      have hcomb : (‖B -ᵥ A‖ - ‖B -ᵥ Q‖) • u₁ + (-(‖C -ᵥ A‖ - ‖C -ᵥ Q‖)) • u₂ = 0 := by
        rw [neg_smul, ← hdiffB, ← hdiffC, add_neg_cancel]
      have hc0 : ‖B -ᵥ A‖ - ‖B -ᵥ Q‖ = 0 :=
        Fintype.linearIndependent_iff.mp hlin ![‖B -ᵥ A‖ - ‖B -ᵥ Q‖, -(‖C -ᵥ A‖ - ‖C -ᵥ Q‖)]
          (by rw [Fin.sum_univ_two]; exact hcomb) 0
      exact vsub_eq_zero_iff_eq.mp (by rw [hdiffB, hc0, zero_smul])

/-- **Converse non-existence of strict Fermat points**: if `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`,
then `(A, B, C)` admits no strict Fermat point `P₀`. -/
theorem not_isStrictFermatPoint_of_two_pi_div_three_le {A B C : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) :
    ¬ ∃ P₀ : P, IsStrictFermatPoint A B C P₀ := by
  rintro ⟨P₀, hP₀⟩
  exact hP₀.1 (eq_vertex_of_fermatObj_le_of_two_pi_div_three_le h
    (fermatObj_le_of_isStrictFermatPoint hP₀ A))

/-- Symmetric non-existence of strict Fermat points when any of the three vertex angles is at
least `2π / 3` (or vertices coincide). -/
theorem not_isStrictFermatPoint_of_not_allAnglesLt {A B C : P}
    (h : ¬ AllAnglesLtTwoPiDivThree A B C) :
    ¬ ∃ P₀ : P, IsStrictFermatPoint A B C P₀ := by
  rintro ⟨P₀, hP₀⟩
  apply h
  have hAB : A ≠ B := fun h0 ↦ not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inl h0) ⟨P₀, hP₀⟩
  have hBC : B ≠ C := fun h0 ↦
    not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inl h0) ⟨P₀, hP₀.cycle⟩
  have hAC : A ≠ C := fun h0 ↦
    not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inl h0)) ⟨P₀, hP₀⟩
  have hA : ∠ B A C < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inr hle)) ⟨P₀, hP₀⟩
  have hB : ∠ A B C < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le
      (Or.inr (Or.inr (by rwa [angle_comm]))) ⟨P₀, hP₀.cycle⟩
  have hC : ∠ A C B < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inr hle)) ⟨P₀, hP₀.cycle.cycle⟩
  exact ⟨hAB, hBC, hAC, hA, hB, hC⟩

end GeneralMetricAndInnerProduct

end EuclideanGeometry
