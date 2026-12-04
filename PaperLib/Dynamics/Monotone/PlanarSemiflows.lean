module

public import PaperLib.Dynamics.Monotone.OrderInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Semiflow Witnesses and Sharpness Counterexamples on the Unit Square

This module constructs two explicit closed-form continuous semiflows on the planar unit square
`[0, 1]^2 = [(0, 0), (1, 1)]_{K, [0, 1]^2}` ordered by the standard nonnegative orthant cone
`K = ℝ_{≥ 0}^2`, establishing both intended-domain non-vacuity and hypothesis sharpness for the
Dancer–Hess / Smith Order-Interval Tipping-Point Trichotomy and Bistability Theorem
(`Dynamics.orderInterval_trichotomy` and `Dynamics.orderInterval_bistable` in
`PaperLib.Dynamics.Monotone.OrderInterval`).

## Main declarations

* `Dynamics.orthantCone2`: the standard nonnegative orthant cone `ℝ_{≥ 0}^2` in `ℝ × ℝ`.
* `Dynamics.unitSquare2`: the compact convex planar unit square `[0, 1] × [0, 1]`.
* `Dynamics.planarBistableSemiflow`, `Dynamics.planarBistableSemiflow_spec`: closed-form 2D
  strongly `(orthantCone2, ⊤)`-monotone bistable semiflow on `unitSquare2` fixing `(0, 0)` and
  `(1, 1)` with unique intermediate stationary point `(1/2, 1/2)` and basins
  `{u ∈ [0, 1]^2 | u₁ + u₂ < 1}` and `{u ∈ [0, 1]^2 | u₁ + u₂ > 1}`.
* `Dynamics.planarWeakMonoSemiflow`, `Dynamics.planarWeakMonoSemiflow_sharpness`: closed-form 2D
  weakly `orthantCone2`-monotone semiflow on `unitSquare2` whose sole stationary points in
  `unitSquare2` are `(0, 0)` and `(1, 1)`, yet `S(t, (1, 0)) → (0, 0)` and `S(t, (0, 1)) → (1, 1)`.
-/

public section

namespace Dynamics

open Function Set Filter Topology Metric Real
open scoped Pointwise
open Dynamics.Semigroup

/-! ### 1. Standard Planar Orthant Cone and Unit Square -/

/-- The standard nonnegative orthant cone `ℝ_{≥ 0}^2 = {u ∈ ℝ × ℝ | 0 ≤ u.1 ∧ 0 ≤ u.2}`. -/
def orthantCone2 : PointedCone ℝ (ℝ × ℝ) where
  carrier := {u : ℝ × ℝ | 0 ≤ u.1 ∧ 0 ≤ u.2}
  add_mem' ha hb := ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  zero_mem' := ⟨le_rfl, le_rfl⟩
  smul_mem' c _ ha := ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2⟩

@[simp, grind =]
theorem mem_orthantCone2 {u : ℝ × ℝ} :
    u ∈ orthantCone2 ↔ 0 ≤ u.1 ∧ 0 ≤ u.2 :=
  Iff.rfl

/-- `orthantCone2` is closed in `ℝ × ℝ`. -/
theorem isClosed_orthantCone2 : IsClosed (orthantCone2 : Set (ℝ × ℝ)) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)

/-- `orthantCone2` is a proper (salient) cone: `orthantCone2 ⊓ -orthantCone2 = ⊥`. -/
theorem orthantCone2_inf_neg_eq_bot : orthantCone2 ⊓ -orthantCone2 = ⊥ := by
  ext ⟨u₁, u₂⟩
  simp only [Submodule.mem_inf, Submodule.mem_neg, mem_orthantCone2, Prod.fst_neg,
    Prod.snd_neg, Submodule.mem_bot, Prod.mk_eq_zero]
  constructor
  · rintro ⟨⟨hu₁, hu₂⟩, ⟨hnu₁, hnu₂⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simp

@[simp, grind =]
theorem mem_interior_orthantCone2 {u : ℝ × ℝ} :
    u ∈ interior (orthantCone2 : Set (ℝ × ℝ)) ↔ 0 < u.1 ∧ 0 < u.2 := by
  rw [← relConeInterior_top, mem_relConeInterior_iff]
  constructor
  · rintro ⟨-, W, hW, huW, hWK⟩
    rcases Metric.isOpen_iff.mp hW u huW with ⟨δ, hδ, hball⟩
    have h1 : (u.1 - δ / 2, u.2) ∈ orthantCone2 := by
      refine hWK ⟨hball (Metric.mem_ball.mpr ?_), Submodule.mem_top⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simp [hδ]⟩
      rw [Real.dist_eq]
      have : |u.1 - δ / 2 - u.1| = δ / 2 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have h2 : (u.1, u.2 - δ / 2) ∈ orthantCone2 := by
      refine hWK ⟨hball (Metric.mem_ball.mpr ?_), Submodule.mem_top⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [hδ], ?_⟩
      rw [Real.dist_eq]
      have : |u.2 - δ / 2 - u.2| = δ / 2 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  · rintro ⟨hu₁, hu₂⟩
    refine ⟨Submodule.mem_top, {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2},
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd),
      ⟨hu₁, hu₂⟩, fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩

@[grind =]
theorem mem_relConeInterior_orthantCone2_top {u : ℝ × ℝ} :
    u ∈ relConeInterior orthantCone2 ⊤ ↔ 0 < u.1 ∧ 0 < u.2 := by
  rw [relConeInterior_top, mem_interior_orthantCone2]

/-- The compact convex planar unit square `[0, 1] × [0, 1] ⊆ ℝ × ℝ`. -/
def unitSquare2 : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

@[simp, grind =]
theorem mem_unitSquare2 {u : ℝ × ℝ} :
    u ∈ unitSquare2 ↔ (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ (0 ≤ u.2 ∧ u.2 ≤ 1) :=
  Iff.rfl

/-- `unitSquare2` is convex in `ℝ × ℝ`. -/
theorem convex_unitSquare2 : Convex ℝ unitSquare2 :=
  (convex_Icc 0 1).prod (convex_Icc 0 1)

/-- `unitSquare2` is compact in `ℝ × ℝ`. -/
theorem isCompact_unitSquare2 : IsCompact unitSquare2 :=
  isCompact_Icc.prod isCompact_Icc

@[simp]
theorem coneIcc_orthantCone2_unitSquare2 :
    coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1) = unitSquare2 := by
  ext ⟨u₁, u₂⟩
  simp only [mem_coneIcc_iff, mem_unitSquare2, mem_orthantCone2, Prod.fst_sub, Prod.snd_sub]
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨⟨h01, h11⟩, ⟨h02, h12⟩⟩
    exact ⟨⟨⟨h01, h11⟩, ⟨h02, h12⟩⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 2. Closed-Form 2D Strongly Monotone Bistable Semiflow -/

private noncomputable def bistableRadicand (t y : ℝ) : ℝ :=
  1 - y ^ 2 + y ^ 2 * Real.exp (2 * t)

private lemma bistableRadicand_zero (y : ℝ) : bistableRadicand 0 y = 1 := by
  simp [bistableRadicand]

private lemma bistableRadicand_ge_one {t y : ℝ} (ht : 0 ≤ t) :
    1 ≤ bistableRadicand t y := by
  have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hmul : 0 ≤ y ^ 2 * (Real.exp (2 * t) - 1) :=
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hexp)
  dsimp [bistableRadicand]
  linarith

private lemma bistableRadicand_le_exp {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Icc (-1 : ℝ) 1) :
    bistableRadicand t y ≤ Real.exp (2 * t) := by
  have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hmul : (1 - y ^ 2) * (Real.exp (2 * t) - 1) ≥ 0 :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hexp)
  dsimp [bistableRadicand]
  linarith

private noncomputable def bistableCore (t y : ℝ) : ℝ :=
  y * Real.exp t / Real.sqrt (bistableRadicand t y)

private lemma bistableCore_zero (y : ℝ) : bistableCore 0 y = y := by
  simp [bistableCore, bistableRadicand_zero]

private lemma bistableCore_comp {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (y : ℝ) :
    bistableCore t (bistableCore s y) = bistableCore (t + s) y := by
  have hrs_pos : 0 < bistableRadicand s y := lt_of_lt_of_le zero_lt_one (bistableRadicand_ge_one hs)
  have hsq_s : Real.sqrt (bistableRadicand s y) ^ 2 = bistableRadicand s y :=
    Real.sq_sqrt hrs_pos.le
  have hrad_comp :
      bistableRadicand t (bistableCore s y) =
        bistableRadicand (t + s) y / bistableRadicand s y := by
    conv_lhs => rw [bistableRadicand]; dsimp only [bistableCore]
    rw [div_pow, hsq_s]
    dsimp only [bistableRadicand] at hrs_pos ⊢
    have hne : 1 - y ^ 2 + y ^ 2 * Real.exp (2 * s) ≠ 0 := hrs_pos.ne'
    field_simp [hne]
    have hexp2s : Real.exp s ^ 2 = Real.exp (2 * s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp2ts : Real.exp (2 * s) * Real.exp (2 * t) = Real.exp (2 * (t + s)) := by
      rw [← Real.exp_add]; ring_nf
    calc
      1 - y ^ 2 + y ^ 2 * Real.exp (2 * s) - y ^ 2 * Real.exp s ^ 2 +
          y ^ 2 * Real.exp s ^ 2 * Real.exp (2 * t)
        = 1 - y ^ 2 + y ^ 2 * (Real.exp (2 * s) * Real.exp (2 * t)) := by
            rw [hexp2s]; ring
      _ = 1 - y ^ 2 + y ^ 2 * Real.exp (2 * (t + s)) := by rw [hexp2ts]
  have hrt_pos : 0 < Real.sqrt (bistableRadicand s y) := Real.sqrt_pos.mpr hrs_pos
  have hrts_pos : 0 < bistableRadicand (t + s) y :=
    lt_of_lt_of_le zero_lt_one (bistableRadicand_ge_one (add_nonneg ht hs))
  calc
    bistableCore t (bistableCore s y)
      = bistableCore s y * Real.exp t / Real.sqrt (bistableRadicand t (bistableCore s y)) := rfl
    _ = (y * Real.exp s / Real.sqrt (bistableRadicand s y)) * Real.exp t /
          Real.sqrt (bistableRadicand (t + s) y / bistableRadicand s y) := by
        rw [hrad_comp]; rfl
    _ = bistableCore (t + s) y := by
        dsimp only [bistableCore]
        rw [Real.sqrt_div hrts_pos.le]
        have hrts_sqrt_ne : Real.sqrt (bistableRadicand (t + s) y) ≠ 0 :=
          (Real.sqrt_pos.mpr hrts_pos).ne'
        field_simp [hrt_pos.ne', hrts_sqrt_ne]
        rw [mul_assoc, ← Real.exp_add, add_comm s t]

private lemma hasDerivAt_bistableCore {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (bistableCore t)
      (Real.exp t / (bistableRadicand t y * Real.sqrt (bistableRadicand t y))) y := by
  have hr_pos : 0 < bistableRadicand t y := lt_of_lt_of_le zero_lt_one (bistableRadicand_ge_one ht)
  have hsq_pos : 0 < Real.sqrt (bistableRadicand t y) := Real.sqrt_pos.mpr hr_pos
  have hrad_deriv :
      HasDerivAt (bistableRadicand t) (2 * (Real.exp (2 * t) - 1) * y) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y)
    have h2 : HasDerivAt (bistableRadicand t)
        (0 - 2 * y + 2 * y * Real.exp (2 * t)) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub h1).add (h1.mul_const (Real.exp (2 * t)))
    exact h2.congr_deriv (by ring)
  have hsqrt_deriv :
      HasDerivAt (fun z ↦ Real.sqrt (bistableRadicand t z))
        ((2 * (Real.exp (2 * t) - 1) * y) / (2 * Real.sqrt (bistableRadicand t y))) y :=
    hrad_deriv.sqrt hr_pos.ne'
  have hnum_deriv : HasDerivAt (fun z : ℝ ↦ z * Real.exp t) (1 * Real.exp t) y :=
    (hasDerivAt_id y).mul_const (Real.exp t)
  have hdiv := hnum_deriv.div hsqrt_deriv hsq_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (bistableRadicand t y) ^ 2 = bistableRadicand t y := Real.sq_sqrt hr_pos.le
  field_simp [hr_pos.ne', hsq_pos.ne']
  rw [hsq]
  dsimp [bistableRadicand]
  ring

private lemma bistableCore_sub_ge {t y₁ y₂ : ℝ} (ht : 0 ≤ t)
    (hy₁ : y₁ ∈ Icc (-1 : ℝ) 1) (hy₂ : y₂ ∈ Icc (-1 : ℝ) 1) (hle : y₁ ≤ y₂) :
    Real.exp (-2 * t) * (y₂ - y₁) ≤ bistableCore t y₂ - bistableCore t y₁ := by
  let f : ℝ → ℝ := fun z ↦ Real.exp (-2 * t) * (z - y₁)
  let B : ℝ → ℝ := fun z ↦ bistableCore t z - bistableCore t y₁
  let B' : ℝ → ℝ := fun z ↦
    Real.exp t / (bistableRadicand t z * Real.sqrt (bistableRadicand t z))
  have hf_der : ∀ z, HasDerivAt f (Real.exp (-2 * t)) z := fun z ↦ by
    have hsub : HasDerivAt (fun w : ℝ ↦ w - y₁) 1 z := (hasDerivAt_id' z).sub_const y₁
    have hmul : HasDerivAt f (Real.exp (-2 * t) * 1) z := hsub.const_mul (Real.exp (-2 * t))
    exact hmul.congr_deriv (mul_one _)
  have hB_der : ∀ z, HasDerivAt B (B' z) z := fun z ↦
    (hasDerivAt_bistableCore ht z).sub_const (bistableCore t y₁)
  have hbound : ∀ z ∈ Ico y₁ y₂, Real.exp (-2 * t) ≤ B' z := by
    intro z hz
    have hz_Icc : z ∈ Icc (-1 : ℝ) 1 := ⟨hy₁.1.trans hz.1, hz.2.le.trans hy₂.2⟩
    have hr_pos : 0 < bistableRadicand t z :=
      lt_of_lt_of_le zero_lt_one (bistableRadicand_ge_one ht)
    have hr_le : bistableRadicand t z ≤ Real.exp (2 * t) := bistableRadicand_le_exp ht hz_Icc
    have hsq_le : Real.sqrt (bistableRadicand t z) ≤ Real.exp t := by
      calc
        Real.sqrt (bistableRadicand t z) ≤ Real.sqrt (Real.exp (2 * t)) := Real.sqrt_le_sqrt hr_le
        _ = Real.sqrt (Real.exp t ^ 2) := by
          congr 1; rw [sq, ← Real.exp_add]; ring_nf
        _ = Real.exp t := Real.sqrt_sq (Real.exp_pos t).le
    have hprod_le :
        bistableRadicand t z * Real.sqrt (bistableRadicand t z) ≤ Real.exp (3 * t) := by
      calc
        bistableRadicand t z * Real.sqrt (bistableRadicand t z)
          ≤ Real.exp (2 * t) * Real.exp t :=
            mul_le_mul hr_le hsq_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (3 * t) := by rw [← Real.exp_add]; ring_nf
    have hprod_pos : 0 < bistableRadicand t z * Real.sqrt (bistableRadicand t z) :=
      mul_pos hr_pos (Real.sqrt_pos.mpr hr_pos)
    calc
      Real.exp (-2 * t) = Real.exp t / Real.exp (3 * t) := by
        rw [← Real.exp_sub]; ring_nf
      _ ≤ Real.exp t / (bistableRadicand t z * Real.sqrt (bistableRadicand t z)) :=
        div_le_div_of_nonneg_left (Real.exp_pos t).le hprod_pos hprod_le
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun z _ ↦ (hf_der z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hf_der z).hasDerivWithinAt)
    (by simp [f, B])
    (fun z _ ↦ (hB_der z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hB_der z).hasDerivWithinAt)
    hbound (right_mem_Icc.mpr hle)

private noncomputable def bistableMid (t m : ℝ) : ℝ :=
  (1 + bistableCore t (2 * m - 1)) / 2

private lemma bistableMid_zero (m : ℝ) : bistableMid 0 m = m := by
  dsimp [bistableMid]
  rw [bistableCore_zero]
  ring

private lemma bistableMid_comp {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (m : ℝ) :
    bistableMid t (bistableMid s m) = bistableMid (t + s) m := by
  dsimp [bistableMid]
  have hlin : 2 * ((1 + bistableCore s (2 * m - 1)) / 2) - 1 = bistableCore s (2 * m - 1) := by
    ring
  rw [hlin, bistableCore_comp ht hs]

private lemma bistableMid_zero_pt (t : ℝ) : bistableMid t 0 = 0 := by
  have hexp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    have hsq : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq, Real.sqrt_sq (Real.exp_pos t).le]
  dsimp [bistableMid, bistableCore, bistableRadicand]
  norm_num
  rw [hexp, neg_div, div_self (Real.exp_pos t).ne']
  ring

private lemma bistableMid_one_pt (t : ℝ) : bistableMid t 1 = 1 := by
  have hexp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    have hsq : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq, Real.sqrt_sq (Real.exp_pos t).le]
  dsimp [bistableMid, bistableCore, bistableRadicand]
  norm_num
  rw [hexp, div_self (Real.exp_pos t).ne']
  norm_num

private lemma bistableMid_half_pt (t : ℝ) : bistableMid t (1 / 2) = 1 / 2 := by
  dsimp [bistableMid, bistableCore, bistableRadicand]
  norm_num

private lemma bistableMid_sub_ge {t m₁ m₂ : ℝ} (ht : 0 ≤ t)
    (hm₁ : m₁ ∈ Icc (0 : ℝ) 1) (hm₂ : m₂ ∈ Icc (0 : ℝ) 1) (hle : m₁ ≤ m₂) :
    Real.exp (-2 * t) * (m₂ - m₁) ≤ bistableMid t m₂ - bistableMid t m₁ := by
  have hy₁ : 2 * m₁ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hm₁.1], by linarith [hm₁.2]⟩
  have hy₂ : 2 * m₂ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hm₂.1], by linarith [hm₂.2]⟩
  have hcore := bistableCore_sub_ge ht hy₁ hy₂ (by linarith)
  dsimp [bistableMid]
  linarith

private lemma tendsto_bistableCore_pos {y : ℝ} (hy_pos : 0 < y) :
    Tendsto (fun t ↦ bistableCore t y) atTop (nhds 1) := by
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
  have heq : (fun t ↦ bistableCore t y) =ᶠ[atTop]
      fun t ↦ (Real.sqrt (1 + ((1 - y ^ 2) / y ^ 2) * Real.exp (-(2 * t))))⁻¹ := by
    refine (eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_
    have hy_exp_pos : 0 < y * Real.exp t := mul_pos hy_pos (Real.exp_pos t)
    have hrad_eq : bistableRadicand t y =
        (y * Real.exp t) ^ 2 * (1 + ((1 - y ^ 2) / y ^ 2) * Real.exp (-(2 * t))) := by
      dsimp [bistableRadicand]
      have hexp2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
      have hexp_mul : Real.exp t ^ 2 * Real.exp (-(2 * t)) = 1 := by
        rw [hexp2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hy2_pos.ne']
      calc
        1 - y ^ 2 + y ^ 2 * Real.exp (2 * t)
          = (1 - y ^ 2) * (Real.exp t ^ 2 * Real.exp (-(2 * t))) + y ^ 2 * Real.exp t ^ 2 := by
              rw [hexp_mul, hexp2]; ring
        _ = Real.exp t ^ 2 * (y ^ 2 + (1 - y ^ 2) * Real.exp (-(2 * t))) := by ring
    dsimp [bistableCore]
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy_exp_pos.le]
    field_simp [hy_exp_pos.ne']
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (nhds 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id
    exact tendsto_exp_neg_atTop_nhds_zero.comp h2
  have hinner :
      Tendsto (fun t : ℝ ↦ 1 + ((1 - y ^ 2) / y ^ 2) * Real.exp (-(2 * t))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hexp0.const_mul ((1 - y ^ 2) / y ^ 2))
  have hsqrt :
      Tendsto (fun t ↦ Real.sqrt (1 + ((1 - y ^ 2) / y ^ 2) * Real.exp (-(2 * t))))
        atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  have hlim :
      Tendsto (fun t ↦ (Real.sqrt (1 + ((1 - y ^ 2) / y ^ 2) * Real.exp (-(2 * t))))⁻¹)
        atTop (nhds 1) := by
    simpa using hsqrt.inv₀ (by norm_num)
  exact hlim.congr' heq.symm

private lemma tendsto_bistableCore_neg {y : ℝ} (hy_neg : y < 0) :
    Tendsto (fun t ↦ bistableCore t y) atTop (nhds (-1)) := by
  have hpos : Tendsto (fun t ↦ bistableCore t (-y)) atTop (nhds 1) :=
    tendsto_bistableCore_pos (neg_pos.mpr hy_neg)
  have hodd : ∀ t, bistableCore t y = -bistableCore t (-y) := fun t ↦ by
    simp [bistableCore, bistableRadicand, neg_div]
  simpa [hodd] using hpos.neg

/-- Closed-form 2D strongly monotone bistable semiflow on `[0, 1]^2`:
`S(t, u) = (ψ_t((u₁ + u₂)/2) + e^{-3t}(u₁ - u₂)/2, ψ_t((u₁ + u₂)/2) - e^{-3t}(u₁ - u₂)/2)`. -/
noncomputable def planarBistableSemiflow (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let m := (u.1 + u.2) / 2
  let w := (u.1 - u.2) / 2
  (bistableMid t m + Real.exp (-3 * t) * w, bistableMid t m - Real.exp (-3 * t) * w)

@[simp, grind =]
theorem planarBistableSemiflow_zero (u : ℝ × ℝ) :
    planarBistableSemiflow 0 u = u := by
  ext <;> simp [planarBistableSemiflow, bistableMid_zero] <;> ring

private lemma continuousOn_planarBistableSemiflow :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ planarBistableSemiflow p.1 p.2)
      (Ici 0 ×ˢ unitSquare2) := by
  let Sset : Set (ℝ × (ℝ × ℝ)) := Ici 0 ×ˢ unitSquare2
  have hmid : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ bistableMid p.1 ((p.2.1 + p.2.2) / 2)) Sset := by
    dsimp [bistableMid, bistableCore]
    have hnum : ContinuousOn
        (fun p : ℝ × (ℝ × ℝ) ↦ (2 * ((p.2.1 + p.2.2) / 2) - 1) * Real.exp p.1) Sset := by
      fun_prop
    have hden : ContinuousOn
        (fun p : ℝ × (ℝ × ℝ) ↦ Real.sqrt (bistableRadicand p.1 (2 * ((p.2.1 + p.2.2) / 2) - 1)))
        Sset := by
      dsimp [bistableRadicand]
      fun_prop
    have hdiv : ContinuousOn
        (fun p : ℝ × (ℝ × ℝ) ↦
          (2 * ((p.2.1 + p.2.2) / 2) - 1) * Real.exp p.1 /
            Real.sqrt (bistableRadicand p.1 (2 * ((p.2.1 + p.2.2) / 2) - 1))) Sset :=
      hnum.div hden fun p hp ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (bistableRadicand_ge_one hp.1))).ne'
    exact (continuousOn_const.add hdiv).div_const 2
  have hw : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) ↦ Real.exp (-3 * p.1) * ((p.2.1 - p.2.2) / 2)) Sset := by
    fun_prop
  dsimp [planarBistableSemiflow]
  exact ContinuousOn.prodMk (hmid.add hw) (hmid.sub hw)

private lemma isSemiflowOn_planarBistableSemiflow :
    IsSemiflowOn planarBistableSemiflow unitSquare2 := by
  refine ⟨fun u _ ↦ planarBistableSemiflow_zero u, ?_, ?_⟩
  · intro t s ht hs u _
    have hm :
        (bistableMid s ((u.1 + u.2) / 2) + Real.exp (-3 * s) * ((u.1 - u.2) / 2) +
          (bistableMid s ((u.1 + u.2) / 2) - Real.exp (-3 * s) * ((u.1 - u.2) / 2))) / 2 =
        bistableMid s ((u.1 + u.2) / 2) := by ring
    have hw :
        (bistableMid s ((u.1 + u.2) / 2) + Real.exp (-3 * s) * ((u.1 - u.2) / 2) -
          (bistableMid s ((u.1 + u.2) / 2) - Real.exp (-3 * s) * ((u.1 - u.2) / 2))) / 2 =
        Real.exp (-3 * s) * ((u.1 - u.2) / 2) := by ring
    ext
    · dsimp [planarBistableSemiflow]
      rw [hm, hw, bistableMid_comp ht hs, ← mul_assoc, ← Real.exp_add]
      ring_nf
    · dsimp [planarBistableSemiflow]
      rw [hm, hw, bistableMid_comp ht hs, ← mul_assoc, ← Real.exp_add]
      ring_nf
  · intro t ht
    have hpair : Continuous (fun u : ℝ × ℝ ↦ (t, u)) := continuous_const.prodMk continuous_id
    change ContinuousOn
      ((fun p : ℝ × (ℝ × ℝ) ↦ planarBistableSemiflow p.1 p.2) ∘ fun u : ℝ × ℝ ↦ (t, u))
      unitSquare2
    exact continuousOn_planarBistableSemiflow.comp hpair.continuousOn fun u hu ↦ ⟨ht, hu⟩

private lemma isForwardInvariant_planarBistableSemiflow :
    IsForwardInvariant planarBistableSemiflow unitSquare2 := by
  intro t ht u hu
  rcases mem_unitSquare2.mp hu with ⟨⟨hu₁0, hu₁1⟩, ⟨hu₂0, hu₂1⟩⟩
  rw [mem_unitSquare2]
  dsimp only [planarBistableSemiflow]
  set m : ℝ := (u.1 + u.2) / 2
  set w : ℝ := (u.1 - u.2) / 2
  have hm_Icc : m ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hw_le_m : |w| ≤ m := abs_le.mpr ⟨by dsimp [m, w]; linarith, by dsimp [m, w]; linarith⟩
  have hw_le_1m : |w| ≤ 1 - m :=
    abs_le.mpr ⟨by dsimp [m, w]; linarith, by dsimp [m, w]; linarith⟩
  have hexp_le : Real.exp (-3 * t) ≤ Real.exp (-2 * t) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmid_lo : Real.exp (-3 * t) * |w| ≤ bistableMid t m := by
    have h1 := bistableMid_sub_ge ht ⟨le_rfl, zero_le_one⟩ hm_Icc hm_Icc.1
    rw [bistableMid_zero_pt, sub_zero, sub_zero] at h1
    calc
      Real.exp (-3 * t) * |w| ≤ Real.exp (-2 * t) * m :=
        mul_le_mul hexp_le hw_le_m (abs_nonneg w) (Real.exp_pos _).le
      _ ≤ bistableMid t m := h1
  have hmid_hi : Real.exp (-3 * t) * |w| ≤ 1 - bistableMid t m := by
    have h2 := bistableMid_sub_ge ht hm_Icc ⟨zero_le_one, le_rfl⟩ hm_Icc.2
    rw [bistableMid_one_pt] at h2
    calc
      Real.exp (-3 * t) * |w| ≤ Real.exp (-2 * t) * (1 - m) :=
        mul_le_mul hexp_le hw_le_1m (abs_nonneg w) (Real.exp_pos _).le
      _ ≤ 1 - bistableMid t m := h2
  have hw_abs : -|w| ≤ w ∧ w ≤ |w| := ⟨neg_abs_le w, le_abs_self w⟩
  have hexp_pos : 0 ≤ Real.exp (-3 * t) := (Real.exp_pos _).le
  have hmul_lo : -(Real.exp (-3 * t) * |w|) ≤ Real.exp (-3 * t) * w := by
    nlinarith [hw_abs.1]
  have hmul_hi : Real.exp (-3 * t) * w ≤ Real.exp (-3 * t) * |w| :=
    mul_le_mul_of_nonneg_left hw_abs.2 hexp_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma isStronglyConeMonotoneOn_planarBistableSemiflow :
    IsStronglyConeMonotoneOn orthantCone2 ⊤ planarBistableSemiflow unitSquare2 := by
  have hstep : ∀ {t : ℝ}, 0 ≤ t → ∀ {u v : ℝ × ℝ},
      u ∈ unitSquare2 → v ∈ unitSquare2 → v - u ∈ orthantCone2 →
      let dm := ((v.1 + v.2) / 2) - ((u.1 + u.2) / 2)
      (Real.exp (-2 * t) - Real.exp (-3 * t)) * dm ≤
          (planarBistableSemiflow t v).1 - (planarBistableSemiflow t u).1 ∧
        (Real.exp (-2 * t) - Real.exp (-3 * t)) * dm ≤
          (planarBistableSemiflow t v).2 - (planarBistableSemiflow t u).2 := by
    intro t ht u v hu hv hvu
    rcases mem_unitSquare2.mp hu with ⟨⟨hu₁0, hu₁1⟩, ⟨hu₂0, hu₂1⟩⟩
    rcases mem_unitSquare2.mp hv with ⟨⟨hv₁0, hv₁1⟩, ⟨hv₂0, hv₂1⟩⟩
    rcases mem_orthantCone2.mp hvu with ⟨hd₁, hd₂⟩
    change 0 ≤ v.1 - u.1 at hd₁
    change 0 ≤ v.2 - u.2 at hd₂
    dsimp only [planarBistableSemiflow]
    set mu : ℝ := (u.1 + u.2) / 2
    set mv : ℝ := (v.1 + v.2) / 2
    set wu : ℝ := (u.1 - u.2) / 2
    set wv : ℝ := (v.1 - v.2) / 2
    have hmu : mu ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [mu]; linarith, by dsimp [mu]; linarith⟩
    have hmv : mv ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [mv]; linarith, by dsimp [mv]; linarith⟩
    have hm_le : mu ≤ mv := by dsimp [mu, mv]; linarith
    have hmid_diff := bistableMid_sub_ge ht hmu hmv hm_le
    have hw_abs : |wv - wu| ≤ mv - mu :=
      abs_le.mpr ⟨by dsimp [mu, mv, wu, wv]; linarith, by dsimp [mu, mv, wu, wv]; linarith⟩
    have hexp_pos : 0 ≤ Real.exp (-3 * t) := (Real.exp_pos _).le
    have hw_hi : Real.exp (-3 * t) * (wv - wu) ≤ Real.exp (-3 * t) * (mv - mu) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw_abs) hexp_pos
    have hw_lo : -(Real.exp (-3 * t) * (mv - mu)) ≤ Real.exp (-3 * t) * (wv - wu) := by
      have : -(mv - mu) ≤ wv - wu := by linarith [neg_abs_le (wv - wu), hw_abs]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · intro t ht u v hu hv hvu
    rcases hstep ht hu hv hvu with ⟨h1, h2⟩
    rcases mem_orthantCone2.mp hvu with ⟨hd₁, hd₂⟩
    change 0 ≤ v.1 - u.1 at hd₁
    change 0 ≤ v.2 - u.2 at hd₂
    have hdm : 0 ≤ ((v.1 + v.2) / 2) - ((u.1 + u.2) / 2) := by linarith
    have hexp_diff : 0 ≤ Real.exp (-2 * t) - Real.exp (-3 * t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have hprod : 0 ≤ (Real.exp (-2 * t) - Real.exp (-3 * t)) *
        (((v.1 + v.2) / 2) - ((u.1 + u.2) / 2)) := mul_nonneg hexp_diff hdm
    exact ⟨hprod.trans h1, hprod.trans h2⟩
  · intro t ht u v hu hv hvu hne
    rcases hstep ht.le hu hv hvu with ⟨h1, h2⟩
    rcases mem_orthantCone2.mp hvu with ⟨hd₁, hd₂⟩
    change 0 ≤ v.1 - u.1 at hd₁
    change 0 ≤ v.2 - u.2 at hd₂
    have hsum_pos : 0 < (v.1 - u.1) + (v.2 - u.2) := by
      by_contra hle
      have h01 : v.1 = u.1 := by linarith
      have h02 : v.2 = u.2 := by linarith
      exact hne (Prod.ext h01.symm h02.symm)
    have hdm_pos : 0 < ((v.1 + v.2) / 2) - ((u.1 + u.2) / 2) := by linarith
    have hexp_pos : 0 < Real.exp (-2 * t) - Real.exp (-3 * t) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hprod_pos : 0 < (Real.exp (-2 * t) - Real.exp (-3 * t)) *
        (((v.1 + v.2) / 2) - ((u.1 + u.2) / 2)) := mul_pos hexp_pos hdm_pos
    exact mem_relConeInterior_orthantCone2_top.mpr ⟨hprod_pos.trans_le h1, hprod_pos.trans_le h2⟩

private lemma tendsto_planarBistable_low {u : ℝ × ℝ}
    (hsum : u.1 + u.2 < 1) :
    Tendsto (fun t ↦ planarBistableSemiflow t u) atTop (nhds (0, 0)) := by
  have hy_neg : 2 * ((u.1 + u.2) / 2) - 1 < 0 := by linarith
  have hcore := tendsto_bistableCore_neg hy_neg
  have hmid : Tendsto (fun t ↦ bistableMid t ((u.1 + u.2) / 2)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hcore).div_const 2
    simpa [bistableMid] using h
  have hw0 : Tendsto (fun t ↦ Real.exp (-3 * t) * ((u.1 - u.2) / 2)) atTop (nhds 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * t))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_id)
    have hexp' : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (nhds 0) := by
      simpa [neg_mul] using hexp
    simpa using hexp'.mul_const ((u.1 - u.2) / 2)
  have h1 : Tendsto (fun t ↦ (planarBistableSemiflow t u).1) atTop (nhds 0) := by
    simpa [planarBistableSemiflow] using hmid.add hw0
  have h2 : Tendsto (fun t ↦ (planarBistableSemiflow t u).2) atTop (nhds 0) := by
    simpa [planarBistableSemiflow] using hmid.sub hw0
  exact h1.prodMk_nhds h2

private lemma tendsto_planarBistable_high {u : ℝ × ℝ}
    (hsum : 1 < u.1 + u.2) :
    Tendsto (fun t ↦ planarBistableSemiflow t u) atTop (nhds (1, 1)) := by
  have hy_pos : 0 < 2 * ((u.1 + u.2) / 2) - 1 := by linarith
  have hcore := tendsto_bistableCore_pos hy_pos
  have hmid : Tendsto (fun t ↦ bistableMid t ((u.1 + u.2) / 2)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hcore).div_const 2
    norm_num at h
    simpa [bistableMid] using h
  have hw0 : Tendsto (fun t ↦ Real.exp (-3 * t) * ((u.1 - u.2) / 2)) atTop (nhds 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * t))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_id)
    have hexp' : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (nhds 0) := by
      simpa [neg_mul] using hexp
    simpa using hexp'.mul_const ((u.1 - u.2) / 2)
  have h1 : Tendsto (fun t ↦ (planarBistableSemiflow t u).1) atTop (nhds 1) := by
    simpa [planarBistableSemiflow] using hmid.add hw0
  have h2 : Tendsto (fun t ↦ (planarBistableSemiflow t u).2) atTop (nhds 1) := by
    simpa [planarBistableSemiflow] using hmid.sub hw0
  exact h1.prodMk_nhds h2

/-- **Non-vacuity witness for `orderInterval_bistable` in 2D**: `planarBistableSemiflow` satisfies
all hypotheses of `orderInterval_bistable` on `unitSquare2 = [(0, 0), (1, 1)]_{orthantCone2}`,
realizes `OrderTippingCase3Bistable`, attracts `{u ∈ [0, 1]^2 | u₁ + u₂ < 1}` to `(0, 0)` and
`{u ∈ [0, 1]^2 | u₁ + u₂ > 1}` to `(1, 1)`, and has `(1/2, 1/2)` as stationary point. -/
theorem planarBistableSemiflow_spec :
    IsSemiflowOn planarBistableSemiflow unitSquare2 ∧
      IsForwardInvariant planarBistableSemiflow unitSquare2 ∧
      IsStronglyConeMonotoneOn orthantCone2 ⊤ planarBistableSemiflow unitSquare2 ∧
      OrderTippingCase3Bistable orthantCone2 planarBistableSemiflow unitSquare2 (0, 0) (1, 1) ∧
      IsStationaryPoint planarBistableSemiflow (1 / 2, 1 / 2) ∧
      (∀ u ∈ unitSquare2, u.1 + u.2 < 1 →
        Tendsto (fun t ↦ planarBistableSemiflow t u) atTop (nhds (0, 0))) ∧
      (∀ u ∈ unitSquare2, 1 < u.1 + u.2 →
        Tendsto (fun t ↦ planarBistableSemiflow t u) atTop (nhds (1, 1))) := by
  have hx_stat : IsStationaryPoint planarBistableSemiflow (0, 0) := fun t _ ↦ by
    ext <;> simp [planarBistableSemiflow, bistableMid_zero_pt]
  have hy_stat : IsStationaryPoint planarBistableSemiflow (1, 1) := fun t _ ↦ by
    ext <;> simp [planarBistableSemiflow, bistableMid_one_pt]
  have hhalf_stat : IsStationaryPoint planarBistableSemiflow (1 / 2, 1 / 2) := fun t _ ↦ by
    ext <;> dsimp [planarBistableSemiflow] <;> norm_num [bistableMid_half_pt]
  have hx_att : IsLocallyAttractingOn planarBistableSemiflow
      (coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1)) (0, 0) := by
    rw [coneIcc_orthantCone2_unitSquare2]
    refine ⟨{u : ℝ × ℝ | u.1 + u.2 < 1},
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const, by norm_num, ?_⟩
    rintro u ⟨hu_lt, -⟩
    exact tendsto_planarBistable_low hu_lt
  have hy_att : IsLocallyAttractingOn planarBistableSemiflow
      (coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1)) (1, 1) := by
    rw [coneIcc_orthantCone2_unitSquare2]
    refine ⟨{u : ℝ × ℝ | 1 < u.1 + u.2},
      isOpen_lt continuous_const (continuous_fst.add continuous_snd), by norm_num, ?_⟩
    rintro u ⟨hu_gt, -⟩
    exact tendsto_planarBistable_high hu_gt
  have hbi := orderInterval_bistable isClosed_orthantCone2 orthantCone2_inf_neg_eq_bot
    convex_unitSquare2 (fun _ _ _ _ ↦ Submodule.mem_top)
    (by simp [unitSquare2]) (by simp [unitSquare2]) (by simp) (by simp)
    (by simpa using isCompact_unitSquare2)
    isSemiflowOn_planarBistableSemiflow isForwardInvariant_planarBistableSemiflow
    (by simpa using continuousOn_planarBistableSemiflow)
    isStronglyConeMonotoneOn_planarBistableSemiflow hx_stat hy_stat hx_att hy_att
  exact ⟨isSemiflowOn_planarBistableSemiflow, isForwardInvariant_planarBistableSemiflow,
    isStronglyConeMonotoneOn_planarBistableSemiflow, hbi.2.2.1, hhalf_stat,
    fun _ _ hlt ↦ tendsto_planarBistable_low hlt,
    fun _ _ hgt ↦ tendsto_planarBistable_high hgt⟩

/-! ### 3. Sharpness of Strong Cone Monotonicity under Weak Monotonicity -/

private noncomputable def logistic1D (t y : ℝ) : ℝ :=
  y * Real.exp t / (1 - y + y * Real.exp t)

private lemma logistic1D_zero (y : ℝ) : logistic1D 0 y = y := by
  simp [logistic1D]

private lemma logistic1D_denom_ge_one {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 ≤ 1 - y + y * Real.exp t := by
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hmul : 0 ≤ y * (Real.exp t - 1) := mul_nonneg hy.1 (sub_nonneg.mpr hexp)
  linarith

private lemma logistic1D_denom_le_exp {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 - y + y * Real.exp t ≤ Real.exp t := by
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hmul : 0 ≤ (1 - y) * (Real.exp t - 1) :=
    mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hexp)
  linarith

private lemma logistic1D_mem_Icc {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Icc (0 : ℝ) 1) :
    logistic1D t y ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < 1 - y + y * Real.exp t :=
    lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one ht hy)
  refine ⟨div_nonneg (mul_nonneg hy.1 (Real.exp_pos t).le) hden.le, ?_⟩
  exact (div_le_one hden).mpr (by linarith [hy.2])

private lemma logistic1D_comp {t s y : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hy : y ∈ Icc (0 : ℝ) 1) :
    logistic1D t (logistic1D s y) = logistic1D (t + s) y := by
  have hds : 0 < 1 - y + y * Real.exp s :=
    lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one hs hy)
  have hdts : 0 < 1 - y + y * (Real.exp t * Real.exp s) := by
    rw [← Real.exp_add]
    exact lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one (add_nonneg ht hs) hy)
  have hdt : 0 < 1 - logistic1D s y + logistic1D s y * Real.exp t :=
    lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one ht (logistic1D_mem_Icc hs hy))
  dsimp [logistic1D] at hdt ⊢
  rw [Real.exp_add]
  field_simp [hds.ne', hdts.ne', hdt.ne']
  ring

private lemma logistic1D_sub_ge {t y₁ y₂ : ℝ} (ht : 0 ≤ t)
    (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) (hle : y₁ ≤ y₂) :
    Real.exp (-t) * (y₂ - y₁) ≤ logistic1D t y₂ - logistic1D t y₁ := by
  have hd₁_pos : 0 < 1 - y₁ + y₁ * Real.exp t :=
    lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one ht hy₁)
  have hd₂_pos : 0 < 1 - y₂ + y₂ * Real.exp t :=
    lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one ht hy₂)
  have hdiff : logistic1D t y₂ - logistic1D t y₁ =
      Real.exp t * (y₂ - y₁) / ((1 - y₂ + y₂ * Real.exp t) * (1 - y₁ + y₁ * Real.exp t)) := by
    dsimp [logistic1D]
    rw [div_sub_div _ _ hd₂_pos.ne' hd₁_pos.ne']
    congr 1
    ring
  have hprod_le :
      (1 - y₂ + y₂ * Real.exp t) * (1 - y₁ + y₁ * Real.exp t) ≤ Real.exp t * Real.exp t :=
    mul_le_mul (logistic1D_denom_le_exp ht hy₂) (logistic1D_denom_le_exp ht hy₁)
      hd₁_pos.le (Real.exp_pos t).le
  rw [hdiff]
  calc
    Real.exp (-t) * (y₂ - y₁) = Real.exp t * (y₂ - y₁) / (Real.exp t * Real.exp t) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos t).ne']
    _ ≤ Real.exp t * (y₂ - y₁) /
        ((1 - y₂ + y₂ * Real.exp t) * (1 - y₁ + y₁ * Real.exp t)) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hle))
        (mul_pos hd₂_pos hd₁_pos) hprod_le

/-- Closed-form 2D weakly `orthantCone2`-monotone semiflow on `[0, 1]^2`:
`S(t, u) = (φ_t(u₂) + e^{-t}(u₁ - u₂), φ_t(u₂))` with `φ_t(y) = y e^t / (1 - y + y e^t)`. -/
noncomputable def planarWeakMonoSemiflow (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (logistic1D t u.2 + Real.exp (-t) * (u.1 - u.2), logistic1D t u.2)

@[simp, grind =]
theorem planarWeakMonoSemiflow_zero (u : ℝ × ℝ) :
    planarWeakMonoSemiflow 0 u = u := by
  ext <;> simp [planarWeakMonoSemiflow, logistic1D_zero]

private lemma continuousOn_planarWeakMonoSemiflow :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ planarWeakMonoSemiflow p.1 p.2)
      (Ici 0 ×ˢ unitSquare2) := by
  let Sset : Set (ℝ × (ℝ × ℝ)) := Ici 0 ×ˢ unitSquare2
  have hlog : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ logistic1D p.1 p.2.2) Sset := by
    dsimp [logistic1D]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    exact (lt_of_lt_of_le zero_lt_one
      (logistic1D_denom_ge_one hp.1 (mem_unitSquare2.mp hp.2).2)).ne'
  have hexp : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ Real.exp (-p.1) * (p.2.1 - p.2.2)) Sset := by
    fun_prop
  dsimp [planarWeakMonoSemiflow]
  exact ContinuousOn.prodMk (hlog.add hexp) hlog

private lemma isSemiflowOn_planarWeakMonoSemiflow :
    IsSemiflowOn planarWeakMonoSemiflow unitSquare2 := by
  refine ⟨fun u _ ↦ planarWeakMonoSemiflow_zero u, ?_, ?_⟩
  · intro t s ht hs u hu
    have hu₂ : u.2 ∈ Icc (0 : ℝ) 1 := (mem_unitSquare2.mp hu).2
    ext
    · dsimp [planarWeakMonoSemiflow]
      rw [logistic1D_comp ht hs hu₂]
      have hexp : Real.exp (-t) * (Real.exp (-s) * (u.1 - u.2)) =
          Real.exp (-(t + s)) * (u.1 - u.2) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf
      linarith
    · dsimp [planarWeakMonoSemiflow]
      exact (logistic1D_comp ht hs hu₂).symm
  · intro t ht
    have hpair : Continuous (fun u : ℝ × ℝ ↦ (t, u)) := continuous_const.prodMk continuous_id
    change ContinuousOn
      ((fun p : ℝ × (ℝ × ℝ) ↦ planarWeakMonoSemiflow p.1 p.2) ∘ fun u : ℝ × ℝ ↦ (t, u))
      unitSquare2
    exact continuousOn_planarWeakMonoSemiflow.comp hpair.continuousOn fun u hu ↦ ⟨ht, hu⟩

private lemma isForwardInvariant_planarWeakMonoSemiflow :
    IsForwardInvariant planarWeakMonoSemiflow unitSquare2 := by
  intro t ht u hu
  rcases mem_unitSquare2.mp hu with ⟨hu₁, hu₂⟩
  have hlog := logistic1D_mem_Icc ht hu₂
  have hlo := logistic1D_sub_ge ht ⟨le_rfl, zero_le_one⟩ hu₂ hu₂.1
  have hhi := logistic1D_sub_ge ht hu₂ ⟨zero_le_one, le_rfl⟩ hu₂.2
  have h0 : logistic1D t 0 = 0 := by simp [logistic1D]
  have h1 : logistic1D t 1 = 1 := by
    dsimp [logistic1D]
    norm_num [div_self (Real.exp_pos t).ne']
  rw [h0, sub_zero, sub_zero] at hlo
  rw [h1] at hhi
  have hx1_nonneg : 0 ≤ Real.exp (-t) * u.1 := mul_nonneg (Real.exp_pos _).le hu₁.1
  have hx1_le : Real.exp (-t) * u.1 ≤ Real.exp (-t) :=
    mul_le_of_le_one_right (Real.exp_pos _).le hu₁.2
  refine mem_unitSquare2.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp [planarWeakMonoSemiflow]; linarith
  · dsimp [planarWeakMonoSemiflow]; linarith
  · exact hlog

private lemma isConeMonotoneOn_planarWeakMonoSemiflow :
    IsConeMonotoneOn orthantCone2 planarWeakMonoSemiflow unitSquare2 := by
  intro t ht u v hu hv hvu
  rcases mem_orthantCone2.mp hvu with ⟨hd₁, hd₂⟩
  change 0 ≤ v.1 - u.1 at hd₁
  change 0 ≤ v.2 - u.2 at hd₂
  have hu₂ : u.2 ∈ Icc (0 : ℝ) 1 := (mem_unitSquare2.mp hu).2
  have hv₂ : v.2 ∈ Icc (0 : ℝ) 1 := (mem_unitSquare2.mp hv).2
  have hsub := logistic1D_sub_ge ht hu₂ hv₂ (by linarith)
  have hexp_u1 : 0 ≤ Real.exp (-t) * (v.1 - u.1) := mul_nonneg (Real.exp_pos _).le hd₁
  have hexp_u2 : 0 ≤ Real.exp (-t) * (v.2 - u.2) := mul_nonneg (Real.exp_pos _).le hd₂
  refine ⟨?_, by dsimp [planarWeakMonoSemiflow]; linarith⟩
  dsimp [planarWeakMonoSemiflow]
  linarith

/-- **Sharpness of strong cone monotonicity in `orderInterval_trichotomy`**: on `unitSquare2`,
`planarWeakMonoSemiflow` is a jointly continuous, forward-invariant, weakly `orthantCone2`-monotone
semiflow fixing `(0, 0)` and `(1, 1)`, yet Cases 1, 2, and 3 of `orderInterval_trichotomy` all fail
simultaneously. -/
theorem planarWeakMonoSemiflow_sharpness :
    IsSemiflowOn planarWeakMonoSemiflow unitSquare2 ∧
      IsForwardInvariant planarWeakMonoSemiflow unitSquare2 ∧
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ planarWeakMonoSemiflow p.1 p.2)
        (Ici 0 ×ˢ coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1)) ∧
      IsConeMonotoneOn orthantCone2 planarWeakMonoSemiflow unitSquare2 ∧
      IsStationaryPoint planarWeakMonoSemiflow (0, 0) ∧
      IsStationaryPoint planarWeakMonoSemiflow (1, 1) ∧
      ¬ OrderTippingCase1 orthantCone2 planarWeakMonoSemiflow unitSquare2 (0, 0) (1, 1) ∧
      ¬ OrderTippingCase2 orthantCone2 planarWeakMonoSemiflow unitSquare2 (0, 0) (1, 1) ∧
      ¬ HasIntermediateStationaryPoint orthantCone2 planarWeakMonoSemiflow unitSquare2
          (0, 0) (1, 1) := by
  have hx_stat : IsStationaryPoint planarWeakMonoSemiflow (0, 0) := fun t _ ↦ by
    ext <;> simp [planarWeakMonoSemiflow, logistic1D]
  have hy_stat : IsStationaryPoint planarWeakMonoSemiflow (1, 1) := fun t _ ↦ by
    ext <;> dsimp [planarWeakMonoSemiflow, logistic1D] <;>
      norm_num [div_self (Real.exp_pos t).ne']
  have h10_tend : Tendsto (fun t ↦ planarWeakMonoSemiflow t (1, 0)) atTop (nhds (0, 0)) := by
    have hfst : Tendsto (fun t ↦ (planarWeakMonoSemiflow t (1, 0)).1) atTop (nhds 0) := by
      simpa [planarWeakMonoSemiflow, logistic1D] using tendsto_exp_neg_atTop_nhds_zero
    have hsnd : Tendsto (fun t ↦ (planarWeakMonoSemiflow t (1, 0)).2) atTop (nhds 0) := by
      simp [planarWeakMonoSemiflow, logistic1D]
    exact hfst.prodMk_nhds hsnd
  have h01_tend : Tendsto (fun t ↦ planarWeakMonoSemiflow t (0, 1)) atTop (nhds (1, 1)) := by
    have hfst : Tendsto (fun t ↦ (planarWeakMonoSemiflow t (0, 1)).1) atTop (nhds 1) := by
      have heq : (fun t ↦ (planarWeakMonoSemiflow t (0, 1)).1) = fun t ↦ 1 - Real.exp (-t) := by
        funext t
        dsimp [planarWeakMonoSemiflow, logistic1D]
        norm_num [div_self (Real.exp_pos t).ne']
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
    have hsnd : Tendsto (fun t ↦ (planarWeakMonoSemiflow t (0, 1)).2) atTop (nhds 1) := by
      have heq : (fun t ↦ (planarWeakMonoSemiflow t (0, 1)).2) = fun _ ↦ (1 : ℝ) := by
        funext t
        dsimp [planarWeakMonoSemiflow, logistic1D]
        norm_num [div_self (Real.exp_pos t).ne']
      rw [heq]
      exact tendsto_const_nhds
    exact hfst.prodMk_nhds hsnd
  have hnot1 :
      ¬ OrderTippingCase1 orthantCone2 planarWeakMonoSemiflow unitSquare2 (0, 0) (1, 1) := by
    intro h1
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1) := by
      rw [coneIcc_orthantCone2_unitSquare2]; simp [unitSquare2]
    have hlim := tendsto_nhds_unique h10_tend (h1.1 (1, 0) hmem (by simp))
    exact zero_ne_one (congrArg Prod.fst hlim)
  have hnot2 :
      ¬ OrderTippingCase2 orthantCone2 planarWeakMonoSemiflow unitSquare2 (0, 0) (1, 1) := by
    intro h2
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ coneIcc orthantCone2 unitSquare2 (0, 0) (1, 1) := by
      rw [coneIcc_orthantCone2_unitSquare2]; simp [unitSquare2]
    have hlim := tendsto_nhds_unique h01_tend (h2.1 (0, 1) hmem (by simp))
    exact one_ne_zero (congrArg Prod.fst hlim)
  have hnot3 :
      ¬ HasIntermediateStationaryPoint orthantCone2 planarWeakMonoSemiflow unitSquare2
          (0, 0) (1, 1) := by
    rintro ⟨⟨u₁, u₂⟩, huI, hne0, hne1, hstat⟩
    rw [coneIcc_orthantCone2_unitSquare2] at huI
    rcases mem_unitSquare2.mp huI with ⟨_, hu₂_Icc⟩
    have h1 := hstat (zero_le_one : (0 : ℝ) ≤ 1)
    have h2eq : logistic1D 1 u₂ = u₂ := by simpa [planarWeakMonoSemiflow] using congrArg Prod.snd h1
    have h1eq : logistic1D 1 u₂ + Real.exp (-1) * (u₁ - u₂) = u₁ := by
      simpa [planarWeakMonoSemiflow] using congrArg Prod.fst h1
    rw [h2eq] at h1eq
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hu12 : u₁ = u₂ := by nlinarith
    have hden_pos : 0 < 1 - u₂ + u₂ * Real.exp 1 :=
      lt_of_lt_of_le zero_lt_one (logistic1D_denom_ge_one zero_le_one hu₂_Icc)
    dsimp [logistic1D] at h2eq
    have hmul_eq : u₂ * Real.exp 1 = u₂ * (1 - u₂ + u₂ * Real.exp 1) :=
      (div_eq_iff hden_pos.ne').mp h2eq
    have hquad : u₂ * (1 - u₂) * (Real.exp 1 - 1) = 0 := by linear_combination hmul_eq
    have hexp1_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hu₂_cases : u₂ = 0 ∨ u₂ = 1 := by
      rcases mul_eq_zero.mp hquad with hprod | hexp0
      · rcases mul_eq_zero.mp hprod with rfl | h1u
        · exact Or.inl rfl
        · exact Or.inr (by linarith)
      · exfalso; linarith
    rcases hu₂_cases with rfl | rfl
    · exact hne0 (Prod.ext hu12 rfl)
    · exact hne1 (Prod.ext hu12 rfl)
  exact ⟨isSemiflowOn_planarWeakMonoSemiflow, isForwardInvariant_planarWeakMonoSemiflow,
    by simpa using continuousOn_planarWeakMonoSemiflow,
    isConeMonotoneOn_planarWeakMonoSemiflow, hx_stat, hy_stat, hnot1, hnot2, hnot3⟩

end Dynamics
