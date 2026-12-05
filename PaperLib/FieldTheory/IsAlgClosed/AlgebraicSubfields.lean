/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.FieldTheory.AlgebraicClosure

import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Real and Complex Algebraic Subfields and the Algebraic Unit Circle

This module constructs the subfields of real and complex algebraic numbers inside `ℝ` and `ℂ`,
together with the algebraic unit circle subgroup `AlgebraicCircle ≤ Circle`, establishing their
countability, square-root and conjugation closure properties, and Euclidean density.

## Main declarations

- `PaperLib.FieldTheory.realAlgebraicSubfield`, `PaperLib.FieldTheory.dense_realAlgebraicSubfield`,
  `PaperLib.FieldTheory.sqrt_mem_realAlgebraicSubfield`
- `PaperLib.FieldTheory.complexAlgebraicSubfield`,
  `PaperLib.FieldTheory.mem_complexAlgebraicSubfield_iff_re_im`,
  `PaperLib.FieldTheory.dense_complexAlgebraicSubfield`
- `PaperLib.FieldTheory.algebraicCircleSubgroup`, `PaperLib.FieldTheory.AlgebraicCircle`,
  `PaperLib.FieldTheory.algebraicCircleStereographic`,
  `PaperLib.FieldTheory.dense_coe_algebraicCircle_sphere`
-/

public section

noncomputable section

open Complex Filter Polynomial Set TopologicalSpace
open scoped ComplexConjugate Topology

namespace PaperLib.FieldTheory

/-- The subfield $\mathbb{R}_{\mathrm{alg}} = \{t \in \mathbb{R} \mid t \text{ is algebraic over }
\mathbb{Q}\}$ of real algebraic numbers, realized as the underlying subfield of
`algebraicClosure ℚ ℝ`. -/
@[expose]
def realAlgebraicSubfield : Subfield ℝ :=
  (algebraicClosure ℚ ℝ).toSubfield

@[simp, grind =]
theorem mem_realAlgebraicSubfield_iff {t : ℝ} :
    t ∈ realAlgebraicSubfield ↔ IsAlgebraic ℚ t :=
  mem_algebraicClosure_iff

/-- The real algebraic subfield `realAlgebraicSubfield` is countable. -/
instance instCountableRealAlgebraicSubfield : Countable realAlgebraicSubfield :=
  Cardinal.mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℝ)).trans_eq
      (max_eq_right Cardinal.mk_le_aleph0)

/-- The real algebraic subfield is dense in `ℝ`. -/
theorem dense_realAlgebraicSubfield : Dense (realAlgebraicSubfield : Set ℝ) := by
  refine Dense.mono ?_ Rat.denseRange_cast
  rintro _ ⟨q, rfl⟩
  exact mem_realAlgebraicSubfield_iff.mpr (isAlgebraic_ratCast ℚ q)

/-- Nonnegative elements of `realAlgebraicSubfield` have square roots in
`realAlgebraicSubfield`. -/
theorem sqrt_mem_realAlgebraicSubfield {t : ℝ} (ht0 : 0 ≤ t) (ht : t ∈ realAlgebraicSubfield) :
    √t ∈ realAlgebraicSubfield := by
  rw [mem_realAlgebraicSubfield_iff] at ht ⊢
  exact IsAlgebraic.of_pow (n := 2) (by decide) (by rwa [Real.sq_sqrt ht0])

/-- The subfield $\mathbb{C}_{\mathrm{alg}} = \{z \in \mathbb{C} \mid z \text{ is algebraic over }
\mathbb{Q}\}$ of complex algebraic numbers, realized as the underlying subfield of
`algebraicClosure ℚ ℂ`. -/
@[expose]
def complexAlgebraicSubfield : Subfield ℂ :=
  (algebraicClosure ℚ ℂ).toSubfield

@[simp, grind =]
theorem mem_complexAlgebraicSubfield_iff {z : ℂ} :
    z ∈ complexAlgebraicSubfield ↔ IsAlgebraic ℚ z :=
  mem_algebraicClosure_iff

/-- The complex algebraic subfield `complexAlgebraicSubfield` is countable. -/
instance instCountableComplexAlgebraicSubfield : Countable complexAlgebraicSubfield :=
  Cardinal.mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans_eq
      (max_eq_right Cardinal.mk_le_aleph0)

/-- The imaginary unit `Complex.I` is algebraic over `ℚ`. -/
theorem I_mem_complexAlgebraicSubfield : Complex.I ∈ complexAlgebraicSubfield :=
  mem_complexAlgebraicSubfield_iff.mpr <|
    IsAlgebraic.of_pow (n := 2) (by decide) <| by
      rw [Complex.I_sq]
      exact mem_complexAlgebraicSubfield_iff.mp (neg_mem (one_mem complexAlgebraicSubfield))

/-- Real algebraic numbers coerce into `complexAlgebraicSubfield`. -/
theorem ofReal_mem_complexAlgebraicSubfield_iff {t : ℝ} :
    (t : ℂ) ∈ complexAlgebraicSubfield ↔ t ∈ realAlgebraicSubfield := by
  rw [mem_complexAlgebraicSubfield_iff, mem_realAlgebraicSubfield_iff]
  exact isAlgebraic_algHom_iff (Complex.ofRealAm.restrictScalars ℚ) Complex.ofReal_injective

/-- Complex conjugation preserves `complexAlgebraicSubfield`. -/
theorem conj_mem_complexAlgebraicSubfield {z : ℂ} (hz : z ∈ complexAlgebraicSubfield) :
    conj z ∈ complexAlgebraicSubfield :=
  mem_complexAlgebraicSubfield_iff.mpr <|
    (mem_complexAlgebraicSubfield_iff.mp hz).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

/-- A complex number belongs to `complexAlgebraicSubfield` if and only if both its real and
imaginary parts belong to `realAlgebraicSubfield`. -/
theorem mem_complexAlgebraicSubfield_iff_re_im {z : ℂ} :
    z ∈ complexAlgebraicSubfield ↔
      z.re ∈ realAlgebraicSubfield ∧ z.im ∈ realAlgebraicSubfield := by
  constructor
  · intro hz
    have hconj := conj_mem_complexAlgebraicSubfield hz
    have hre : (z.re : ℂ) ∈ complexAlgebraicSubfield := by
      have hre_eq : (z.re : ℂ) = (z + conj z) / 2 := by
        rw [Complex.add_conj]; push_cast; ring
      exact hre_eq ▸ div_mem (add_mem hz hconj) (ofNat_mem complexAlgebraicSubfield 2)
    have him : (z.im : ℂ) ∈ complexAlgebraicSubfield := by
      have him_eq : (z.im : ℂ) = (z - conj z) / (2 * Complex.I) := by
        have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        rw [Complex.sub_conj]; push_cast; field_simp [h2I]
      exact him_eq ▸ div_mem (sub_mem hz hconj)
        (mul_mem (ofNat_mem complexAlgebraicSubfield 2) I_mem_complexAlgebraicSubfield)
    exact ⟨ofReal_mem_complexAlgebraicSubfield_iff.mp hre,
      ofReal_mem_complexAlgebraicSubfield_iff.mp him⟩
  · rintro ⟨hre, him⟩
    rw [← Complex.re_add_im z]
    exact add_mem (ofReal_mem_complexAlgebraicSubfield_iff.mpr hre)
      (mul_mem (ofReal_mem_complexAlgebraicSubfield_iff.mpr him) I_mem_complexAlgebraicSubfield)

/-- The complex algebraic subfield is dense in `ℂ`. -/
theorem dense_complexAlgebraicSubfield : Dense (complexAlgebraicSubfield : Set ℂ) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨x, hx_dist, hx_alg⟩ :=
    Metric.dense_iff.mp dense_realAlgebraicSubfield z.re (ε / 2) (half_pos hε)
  obtain ⟨y, hy_dist, hy_alg⟩ :=
    Metric.dense_iff.mp dense_realAlgebraicSubfield z.im (ε / 2) (half_pos hε)
  refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_,
    add_mem (ofReal_mem_complexAlgebraicSubfield_iff.mpr hx_alg)
      (mul_mem (ofReal_mem_complexAlgebraicSubfield_iff.mpr hy_alg) I_mem_complexAlgebraicSubfield)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdecomp : (x : ℂ) + (y : ℂ) * Complex.I - z =
      ((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I := by
    nth_rw 1 [← Complex.re_add_im z]; push_cast; ring
  rw [hdecomp]
  calc
    ‖((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I‖ ≤
        ‖((x - z.re : ℝ) : ℂ)‖ + ‖((y - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |x - z.re| + |y - z.im| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = dist x z.re + dist y z.im := by rw [Real.dist_eq, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hx_dist) (Metric.mem_ball.mp hy_dist)
    _ = ε := add_halves ε

/-- The subgroup of complex algebraic numbers of Euclidean modulus `1` inside `Circle`. -/
@[expose]
def algebraicCircleSubgroup : Subgroup Circle where
  carrier := {u : Circle | (u : ℂ) ∈ complexAlgebraicSubfield}
  mul_mem' hu hv := by
    simp only [Set.mem_ofPred_eq, Circle.coe_mul]
    exact mul_mem hu hv
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Circle.coe_one]
    exact one_mem complexAlgebraicSubfield
  inv_mem' hu := by
    simp only [Set.mem_ofPred_eq, Circle.coe_inv]
    exact inv_mem hu

/-- The group of complex algebraic numbers of Euclidean modulus `1`, realized as the subgroup
`algebraicCircleSubgroup ≤ Circle`. -/
abbrev AlgebraicCircle : Type := algebraicCircleSubgroup

@[simp]
theorem mem_algebraicCircleSubgroup_iff {u : Circle} :
    u ∈ algebraicCircleSubgroup ↔ (u : ℂ) ∈ complexAlgebraicSubfield := by
  unfold algebraicCircleSubgroup; rfl

namespace AlgebraicCircle

/-- Underlying element of `Circle`. -/
@[expose]
def toCircle (u : AlgebraicCircle) : Circle := u.1

/-- Underlying element of `complexAlgebraicSubfield`. -/
@[expose]
def toSubfield (u : AlgebraicCircle) : complexAlgebraicSubfield := ⟨(u.1 : ℂ), u.2⟩

/-- Coercion from `AlgebraicCircle` to `ℂ`. -/
instance instCoeOutComplex : CoeOut AlgebraicCircle ℂ :=
  ⟨fun u ↦ (u.1 : ℂ)⟩

@[simp, grind =]
theorem coe_toCircle (u : AlgebraicCircle) : (u.toCircle : ℂ) = (u : ℂ) := by
  unfold toCircle; rfl

@[simp, grind =]
theorem coe_toSubfield (u : AlgebraicCircle) : (u.toSubfield : ℂ) = (u : ℂ) := by
  unfold toSubfield; rfl

@[grind =]
theorem norm_coe_complex (u : AlgebraicCircle) : ‖(u : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.1.prop

theorem coe_complex_ne_zero (u : AlgebraicCircle) : (u : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (u.norm_coe_complex.symm ▸ one_ne_zero)

theorem toSubfield_ne_zero (u : AlgebraicCircle) : u.toSubfield ≠ 0 :=
  fun h ↦ u.coe_complex_ne_zero (congrArg (Subtype.val : complexAlgebraicSubfield → ℂ) h)

@[ext]
theorem ext {u v : AlgebraicCircle} (h : (u : ℂ) = (v : ℂ)) : u = v :=
  Subtype.ext (Circle.ext h)

@[simp, grind =] theorem toSubfield_one : (1 : AlgebraicCircle).toSubfield = 1 := by
  apply Subtype.ext; simp [toSubfield]

@[simp, grind =] theorem toSubfield_mul (u v : AlgebraicCircle) :
    (u * v).toSubfield = u.toSubfield * v.toSubfield := by
  apply Subtype.ext; simp [toSubfield]

@[simp, grind =] theorem toSubfield_inv (u : AlgebraicCircle) :
    (u⁻¹).toSubfield = u.toSubfield⁻¹ := by
  apply Subtype.ext; simp [toSubfield]

@[simp, grind =] theorem coe_complex_one : ((1 : AlgebraicCircle) : ℂ) = 1 := by
  rw [← coe_toSubfield, toSubfield_one]; rfl

@[simp, grind =]
theorem coe_complex_mul (u v : AlgebraicCircle) :
    ((u * v : AlgebraicCircle) : ℂ) = (u : ℂ) * (v : ℂ) := by
  rw [← coe_toSubfield, toSubfield_mul, Subfield.coe_mul, coe_toSubfield, coe_toSubfield]

@[simp, grind =]
theorem coe_complex_inv (u : AlgebraicCircle) :
    ((u⁻¹ : AlgebraicCircle) : ℂ) = (u : ℂ)⁻¹ := by
  rw [← coe_toSubfield, toSubfield_inv, Subfield.coe_inv, coe_toSubfield]

/-- `AlgebraicCircle` is countable because its projection to `complexAlgebraicSubfield` is
injective. -/
instance instCountable : Countable AlgebraicCircle :=
  Function.Injective.countable (f := toSubfield) fun _ _ h ↦
    ext (congrArg (Subtype.val : complexAlgebraicSubfield → ℂ) h)

end AlgebraicCircle

/-- Rational stereographic point $(1 - q^2 + 2qi) / (1 + q^2) \in \mathrm{AlgebraicCircle}$ for
$q \in \mathbb{Q}$. -/
def algebraicCircleStereographic (q : ℚ) : AlgebraicCircle :=
  ⟨⟨(1 - (q : ℂ) ^ 2 + 2 * (q : ℂ) * Complex.I) / (1 + (q : ℂ) ^ 2),
      mem_sphere_zero_iff_norm.mpr <| by
        have hpos : (0 : ℝ) < 1 + (q : ℝ) ^ 2 := by positivity
        have hnum : (1 : ℂ) - (q : ℂ) ^ 2 + 2 * (q : ℂ) * Complex.I =
            ((1 - (q : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (q : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hden : (1 : ℂ) + (q : ℂ) ^ 2 = ((1 + (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_div, hnum, hden, Complex.norm_add_mul_I, Complex.norm_of_nonneg hpos.le]
        have hsq : (1 - (q : ℝ) ^ 2) ^ 2 + (2 * (q : ℝ)) ^ 2 = (1 + (q : ℝ) ^ 2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq hpos.le, div_self hpos.ne']⟩,
    by
      have hq : (q : ℂ) ∈ complexAlgebraicSubfield :=
        mem_complexAlgebraicSubfield_iff.mpr (isAlgebraic_ratCast ℚ q)
      refine div_mem (add_mem (sub_mem (one_mem _) (pow_mem hq 2)) ?_)
        (add_mem (one_mem _) (pow_mem hq 2))
      exact mul_mem (mul_mem (ofNat_mem _ 2) hq) I_mem_complexAlgebraicSubfield⟩

@[simp]
theorem coe_algebraicCircleStereographic (q : ℚ) :
    (algebraicCircleStereographic q : ℂ) =
      (1 - (q : ℂ) ^ 2 + 2 * (q : ℂ) * Complex.I) / (1 + (q : ℂ) ^ 2) := by
  unfold algebraicCircleStereographic; rfl

private def realStereographic (t : ℝ) : ℂ :=
  (1 - (t : ℂ) ^ 2 + 2 * (t : ℂ) * Complex.I) / (1 + (t : ℂ) ^ 2)

private theorem continuous_realStereographic : Continuous realStereographic := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
  have hden : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hden]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- The image of `AlgebraicCircle` in `ℂ` is dense in the Euclidean unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem dense_coe_algebraicCircle_sphere :
    closure (((↑) : AlgebraicCircle → ℂ) '' Set.univ) = Metric.sphere (0 : ℂ) 1 := by
  apply Subset.antisymm
  · refine closure_minimal ?_ Metric.isClosed_sphere
    rintro _ ⟨u, -, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr u.norm_coe_complex
  · intro z hz
    have hznorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hsq_z : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hnsq := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hznorm, one_pow] at hnsq
      nlinarith
    by_cases hz_neg : z = -1
    · subst hz_neg
      refine mem_closure_iff.mpr fun U hU hmem ↦ ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (-1) hmem
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      let q : ℚ := (N : ℚ) + 1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; push_cast; positivity
      refine ⟨algebraicCircleStereographic q, ⟨hball ?_, ⟨algebraicCircleStereographic q,
        Set.mem_univ _, rfl⟩⟩⟩
      rw [Metric.mem_ball, dist_eq_norm, coe_algebraicCircleStereographic]
      have hden_ne : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
        have : (1 : ℂ) + (q : ℂ) ^ 2 = ((1 + (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        exact this ▸ Complex.ofReal_ne_zero.mpr (by positivity)
      have hdiff : (1 - (q : ℂ) ^ 2 + 2 * (q : ℂ) * Complex.I) / (1 + (q : ℂ) ^ 2) - (-1) =
          2 * (1 + (q : ℂ) * Complex.I) / (1 + (q : ℂ) ^ 2) := by field_simp [hden_ne]; ring
      rw [hdiff, norm_div, norm_mul, Complex.norm_ofNat]
      have hnum_norm : ‖(1 : ℂ) + (q : ℂ) * Complex.I‖ = √(1 + (q : ℝ) ^ 2) := by
        have : (1 : ℂ) + (q : ℂ) * Complex.I = ((1 : ℝ) : ℂ) + ((q : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_add_mul_I]; simp
      have hden_norm : ‖(1 : ℂ) + (q : ℂ) ^ 2‖ = 1 + (q : ℝ) ^ 2 := by
        have : (1 : ℂ) + (q : ℂ) ^ 2 = ((1 + (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_of_nonneg (by positivity)]
      rw [hnum_norm, hden_norm]
      have hpos : (0 : ℝ) < 1 + (q : ℝ) ^ 2 := by positivity
      have hsqrt_pos : (0 : ℝ) < √(1 + (q : ℝ) ^ 2) := Real.sqrt_pos.mpr hpos
      have hsqrt_eq : 2 * √(1 + (q : ℝ) ^ 2) / (1 + (q : ℝ) ^ 2) = 2 / √(1 + (q : ℝ) ^ 2) := by
        nth_rw 2 [← Real.mul_self_sqrt hpos.le]; field_simp [hsqrt_pos.ne']
      rw [hsqrt_eq]
      calc
        2 / √(1 + (q : ℝ) ^ 2) ≤ 2 / (q : ℝ) :=
          div_le_div_of_nonneg_left zero_le_two hq_pos (Real.le_sqrt_of_sq_le (by linarith))
        _ < 2 / (2 / ε) :=
          div_lt_div_of_pos_left two_pos (div_pos two_pos hε) (by dsimp [q]; push_cast; linarith)
        _ = ε := by field_simp [hε.ne']
    · have hre_gt : -1 < z.re := by
        have hle : -1 ≤ z.re := by
          have habs : |z.re| ≤ 1 := by simpa [hznorm] using Complex.abs_re_le_norm z
          linarith [neg_abs_le z.re]
        rcases eq_or_lt_of_le hle with hre_eq | hlt
        · exfalso
          exact hz_neg (Complex.ext (by simp [← hre_eq]) (by simp [show z.im = 0 by nlinarith]))
        · exact hlt
      have h1re : 0 < 1 + z.re := by linarith
      let t : ℝ := z.im / (1 + z.re)
      have hstereo_t : realStereographic t = z := by
        have h1t : 1 + t ^ 2 = 2 / (1 + z.re) := by dsimp [t]; field_simp [h1re.ne']; nlinarith
        have hre_part : (1 - t ^ 2) / (1 + t ^ 2) = z.re := by
          have h1mt : 1 - t ^ 2 = 2 * z.re / (1 + z.re) := by
            dsimp [t]; field_simp [h1re.ne']; nlinarith
          rw [h1mt, h1t]; field_simp [h1re.ne']
        have him_part : 2 * t / (1 + t ^ 2) = z.im := by
          rw [h1t]; dsimp [t]; field_simp [h1re.ne']
        dsimp [realStereographic]
        have hsplit : (1 - (t : ℂ) ^ 2 + 2 * (t : ℂ) * Complex.I) / (1 + (t : ℂ) ^ 2) =
            (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
              (((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) := by
          have hden_c : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hden_c]; push_cast; ring
        rw [hsplit, hre_part, him_part, Complex.re_add_im]
      rw [← hstereo_t]
      refine mem_closure_iff.mpr fun U hU hmem ↦ ?_
      rcases Rat.denseRange_cast.inter_open_nonempty _
          (hU.preimage continuous_realStereographic) ⟨t, hmem⟩ with ⟨_, hqU, q, rfl⟩
      exact ⟨realStereographic q, hqU, algebraicCircleStereographic q, Set.mem_univ _,
        by simp [realStereographic]⟩

end PaperLib.FieldTheory

end
