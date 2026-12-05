module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schottky Uniformization: Loxodromic Generators, Isometric Disks, and Bers Kernels

This module formalizes normalized loxodromic Möbius generators in $\mathrm{SL}(2, \mathbb{C})$,
their conjugation to dilation maps $w \mapsto \lambda w$, their fractional linear actions and
complex derivatives, the Schottky isometric disk and boundary-circle correspondence, and the
rational Ahlfors--Bers kernel.

## Main declarations

- `Schottky.LoxodromicGenerator`, `Schottky.LoxodromicGenerator.swap`: parameter data
  $(a, b, \lambda, \sqrt{\lambda})$ with $a \ne b$ and $0 < \|\lambda\| < 1$, and fixed-point swap.
- `Schottky.conjMobius`, `Schottky.conjMobiusInv`, `Schottky.scaledMap`: conjugating Möbius map
  $\varsigma_{a, b}(w) = (bw + a)/(w + 1)$, its inverse, and dilation $w \mapsto \lambda w$.
- `Schottky.loxodromicLowerLeft`, `Schottky.loxodromicMatrix`, `Schottky.mobiusMap`,
  `Schottky.loxodromicMap`, `Schottky.loxodromicMap_crossRatio`,
  `Schottky.hasDerivAt_loxodromicMap`, `Schottky.deriv_loxodromicMap`: $\mathrm{SL}(2, \mathbb{C})$
  realization, cross-ratio equation, and derivative formulas.
- `Schottky.schottkyOpenDisk`, `Schottky.schottkyClosedDisk`, `Schottky.schottkyCircle`,
  `Schottky.schottkyRepellingDisk`, `Schottky.schottkyRepellingClosedDisk`: Schottky isometric
  disks, boundary circles, disjointness, and mapping theorems.
- `Schottky.bersKernel`, `Schottky.bersKernel_eq_div`, `Schottky.bersKernel_zero`,
  `Schottky.bersKernel_one`: Ahlfors--Bers rational kernel and partial-fraction identity.
-/

public section

open scoped MatrixGroups

namespace Schottky

/-! ### 1. Loxodromic Parameter Data and Conjugation Maps -/

section LoxodromicParameters

/-- Parameters $(a, b, \lambda, \sqrt{\lambda})$ specifying a normalized loxodromic Möbius
generator with attracting fixed point $a$, repelling fixed point $b \ne a$, multiplier
$0 < \|\lambda\| < 1$, and chosen square root $\sqrt{\lambda}$. -/
@[ext]
structure LoxodromicGenerator : Type where
  /-- Attracting fixed point $a \in \mathbb{C}$. -/
  attractor : ℂ
  /-- Repelling fixed point $b \in \mathbb{C}$. -/
  repeller : ℂ
  /-- Contraction multiplier $\lambda \in \mathbb{C}$ with $0 < \|\lambda\| < 1$. -/
  multiplier : ℂ
  /-- Chosen square root $\sqrt{\lambda} \in \mathbb{C}$ for $\mathrm{SL}(2, \mathbb{C})$
  normalization. -/
  sqrtMultiplier : ℂ
  /-- Distinct fixed points $a \ne b$. -/
  attractor_ne_repeller : attractor ≠ repeller
  /-- Square-root relation $(\sqrt{\lambda})^2 = \lambda$. -/
  sqrtMultiplier_sq : sqrtMultiplier ^ 2 = multiplier
  /-- Non-degeneracy $\lambda \ne 0$. -/
  multiplier_ne_zero : multiplier ≠ 0
  /-- Strict contraction condition $\|\lambda\| < 1$. -/
  norm_multiplier_lt_one : ‖multiplier‖ < 1

namespace LoxodromicGenerator

@[simp]
lemma mk_attractor (a b l s : ℂ) (hab : a ≠ b) (hs : s ^ 2 = l) (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) : (LoxodromicGenerator.mk a b l s hab hs hl0 hl1).attractor = a := rfl

@[simp]
lemma mk_repeller (a b l s : ℂ) (hab : a ≠ b) (hs : s ^ 2 = l) (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) : (LoxodromicGenerator.mk a b l s hab hs hl0 hl1).repeller = b := rfl

@[simp]
lemma mk_multiplier (a b l s : ℂ) (hab : a ≠ b) (hs : s ^ 2 = l) (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) : (LoxodromicGenerator.mk a b l s hab hs hl0 hl1).multiplier = l := rfl

@[simp]
lemma mk_sqrtMultiplier (a b l s : ℂ) (hab : a ≠ b) (hs : s ^ 2 = l) (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    (LoxodromicGenerator.mk a b l s hab hs hl0 hl1).sqrtMultiplier = s := rfl

/-- Default `Inhabited` instance on `Schottky.LoxodromicGenerator`. -/
noncomputable instance instInhabited : Inhabited LoxodromicGenerator :=
  ⟨⟨1, -1, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- `Schottky.LoxodromicGenerator` is nontrivial. -/
instance instNontrivial : Nontrivial LoxodromicGenerator := by
  refine ⟨⟨1, -1, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, -2, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have ha := congrArg LoxodromicGenerator.attractor h
  norm_num at ha

lemma sqrtMultiplier_ne_zero (d : LoxodromicGenerator) : d.sqrtMultiplier ≠ 0 := fun h ↦
  d.multiplier_ne_zero (by rw [← d.sqrtMultiplier_sq, h, sq, mul_zero])

lemma attractor_sub_repeller_ne_zero (d : LoxodromicGenerator) : d.attractor - d.repeller ≠ 0 :=
  sub_ne_zero.mpr d.attractor_ne_repeller

lemma one_sub_multiplier_ne_zero (d : LoxodromicGenerator) : 1 - d.multiplier ≠ 0 := fun h ↦
  lt_irrefl (1 : ℝ) (by simpa [(sub_eq_zero.mp h).symm] using d.norm_multiplier_lt_one)

lemma norm_multiplier_pos (d : LoxodromicGenerator) : 0 < ‖d.multiplier‖ :=
  norm_pos_iff.mpr d.multiplier_ne_zero

/-- Swap attracting and repelling fixed points, corresponding to $\mathrm{SL}(2, \mathbb{C})$
inversion. -/
def swap (d : LoxodromicGenerator) : LoxodromicGenerator :=
  ⟨d.repeller, d.attractor, d.multiplier, d.sqrtMultiplier, d.attractor_ne_repeller.symm,
    d.sqrtMultiplier_sq, d.multiplier_ne_zero, d.norm_multiplier_lt_one⟩

lemma swap_def (d : LoxodromicGenerator) :
    d.swap = ⟨d.repeller, d.attractor, d.multiplier, d.sqrtMultiplier,
      d.attractor_ne_repeller.symm, d.sqrtMultiplier_sq, d.multiplier_ne_zero,
      d.norm_multiplier_lt_one⟩ := (rfl)

@[simp, grind =] lemma swap_attractor (d : LoxodromicGenerator) :
    d.swap.attractor = d.repeller := by simp [swap_def]

@[simp, grind =] lemma swap_repeller (d : LoxodromicGenerator) :
    d.swap.repeller = d.attractor := by simp [swap_def]

@[simp, grind =] lemma swap_multiplier (d : LoxodromicGenerator) :
    d.swap.multiplier = d.multiplier := by simp [swap_def]

@[simp, grind =] lemma swap_sqrtMultiplier (d : LoxodromicGenerator) :
    d.swap.sqrtMultiplier = d.sqrtMultiplier := by simp [swap_def]

@[simp] lemma swap_swap (d : LoxodromicGenerator) : d.swap.swap = d := by ext <;> simp

end LoxodromicGenerator

/-- Conjugating Möbius map $\varsigma_{a, b}(w) = (bw + a)/(w + 1)$ carrying $0 \mapsto a$ and
$\infty \mapsto b$. -/
noncomputable def conjMobius (a b w : ℂ) : ℂ := (b * w + a) / (w + 1)

lemma conjMobius_def (a b w : ℂ) : conjMobius a b w = (b * w + a) / (w + 1) := (rfl)

@[simp, grind =]
lemma conjMobius_zero (a b : ℂ) : conjMobius a b 0 = a := by simp [conjMobius_def]

/-- Inverse conjugating Möbius map $\varsigma_{a, b}^{-1}(z) = (a - z)/(z - b)$. -/
noncomputable def conjMobiusInv (a b z : ℂ) : ℂ := (a - z) / (z - b)

lemma conjMobiusInv_def (a b z : ℂ) : conjMobiusInv a b z = (a - z) / (z - b) := (rfl)

@[simp, grind =]
lemma conjMobiusInv_attractor (a b : ℂ) : conjMobiusInv a b a = 0 := by simp [conjMobiusInv_def]

theorem conjMobiusInv_conjMobius {a b w : ℂ} (hab : a ≠ b) (hw : w + 1 ≠ 0) :
    conjMobiusInv a b (conjMobius a b w) = w := by
  rw [conjMobiusInv_def, conjMobius_def]
  have hnum : a - (b * w + a) / (w + 1) = w * (a - b) / (w + 1) := by field_simp; ring
  have hden : (b * w + a) / (w + 1) - b = (a - b) / (w + 1) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hw, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab)]

theorem conjMobius_conjMobiusInv {a b z : ℂ} (hab : a ≠ b) (hzb : z ≠ b) :
    conjMobius a b (conjMobiusInv a b z) = z := by
  rw [conjMobius_def, conjMobiusInv_def]
  have hzb' : z - b ≠ 0 := sub_ne_zero.mpr hzb
  have hnum : b * ((a - z) / (z - b)) + a = z * (a - b) / (z - b) := by field_simp; ring
  have hden : (a - z) / (z - b) + 1 = (a - b) / (z - b) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hzb', mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab)]

/-- Normalized dilation $w \mapsto \lambda w$. -/
noncomputable def scaledMap (lambda w : ℂ) : ℂ := lambda * w

lemma scaledMap_def (lambda w : ℂ) : scaledMap lambda w = lambda * w := (rfl)

@[simp, grind =]
lemma scaledMap_zero (lambda : ℂ) : scaledMap lambda 0 = 0 := by simp [scaledMap_def]

theorem hasDerivAt_scaledMap (lambda w : ℂ) : HasDerivAt (scaledMap lambda) lambda w := by
  have h : scaledMap lambda = fun z ↦ lambda * z := funext (scaledMap_def lambda)
  rw [h]; simpa using (hasDerivAt_id w).const_mul lambda

@[simp, grind =]
theorem deriv_scaledMap (lambda w : ℂ) : deriv (scaledMap lambda) w = lambda :=
  (hasDerivAt_scaledMap lambda w).deriv

end LoxodromicParameters

/-! ### 2. Normalized $\mathrm{SL}(2, \mathbb{C})$ Matrices, Möbius Action, and Derivatives -/

section LoxodromicMatrices

/-- Lower-left entry $l = (1 - \lambda) / (\sqrt{\lambda}(a - b))$ of `loxodromicMatrix d`. -/
noncomputable def loxodromicLowerLeft (d : LoxodromicGenerator) : ℂ :=
  (1 - d.multiplier) / (d.sqrtMultiplier * (d.attractor - d.repeller))

lemma loxodromicLowerLeft_def (d : LoxodromicGenerator) :
    loxodromicLowerLeft d =
      (1 - d.multiplier) / (d.sqrtMultiplier * (d.attractor - d.repeller)) := (rfl)

lemma loxodromicLowerLeft_ne_zero (d : LoxodromicGenerator) : loxodromicLowerLeft d ≠ 0 := by
  rw [loxodromicLowerLeft_def]
  exact div_ne_zero d.one_sub_multiplier_ne_zero
    (mul_ne_zero d.sqrtMultiplier_ne_zero d.attractor_sub_repeller_ne_zero)

private noncomputable def loxodromicRawMatrix (d : LoxodromicGenerator) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Δ := d.sqrtMultiplier * (d.attractor - d.repeller)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (d.attractor - d.multiplier * d.repeller) / Δ
    | 0, 1 => (d.multiplier - 1) * d.attractor * d.repeller / Δ
    | 1, 0 => (1 - d.multiplier) / Δ
    | 1, 1 => (d.multiplier * d.attractor - d.repeller) / Δ

private lemma det_loxodromicRawMatrix (d : LoxodromicGenerator) :
    (loxodromicRawMatrix d).det = 1 := by
  rw [Matrix.det_fin_two, loxodromicRawMatrix]
  dsimp only [Matrix.of_apply]
  set Δ := d.sqrtMultiplier * (d.attractor - d.repeller)
  have hΔ : Δ ≠ 0 := mul_ne_zero d.sqrtMultiplier_ne_zero d.attractor_sub_repeller_ne_zero
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_one_iff_eq (mul_ne_zero hΔ hΔ)]
  have hsq : d.sqrtMultiplier ^ 2 = d.multiplier := d.sqrtMultiplier_sq
  linear_combination -(d.attractor - d.repeller) ^ 2 * hsq

/-- Normalized matrix in $\mathrm{SL}(2, \mathbb{C})$ realizing the loxodromic map with data
`d`. -/
noncomputable def loxodromicMatrix (d : LoxodromicGenerator) : SL(2, ℂ) :=
  ⟨loxodromicRawMatrix d, det_loxodromicRawMatrix d⟩

lemma loxodromicMatrix_def (d : LoxodromicGenerator) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (d.attractor - d.multiplier * d.repeller) /
            (d.sqrtMultiplier * (d.attractor - d.repeller))
        | 0, 1 => (d.multiplier - 1) * d.attractor * d.repeller /
            (d.sqrtMultiplier * (d.attractor - d.repeller))
        | 1, 0 => (1 - d.multiplier) / (d.sqrtMultiplier * (d.attractor - d.repeller))
        | 1, 1 => (d.multiplier * d.attractor - d.repeller) /
            (d.sqrtMultiplier * (d.attractor - d.repeller)) := (rfl)

@[simp, grind =] lemma loxodromicMatrix_zero_zero (d : LoxodromicGenerator) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (d.attractor - d.multiplier * d.repeller) /
        (d.sqrtMultiplier * (d.attractor - d.repeller)) := by rw [loxodromicMatrix_def]; rfl

@[simp, grind =] lemma loxodromicMatrix_zero_one (d : LoxodromicGenerator) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (d.multiplier - 1) * d.attractor * d.repeller /
        (d.sqrtMultiplier * (d.attractor - d.repeller)) := by rw [loxodromicMatrix_def]; rfl

@[simp, grind =] theorem loxodromicMatrix_one_zero (d : LoxodromicGenerator) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = loxodromicLowerLeft d := by
  rw [loxodromicMatrix_def, loxodromicLowerLeft_def]; rfl

@[simp, grind =] lemma loxodromicMatrix_one_one (d : LoxodromicGenerator) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      (d.multiplier * d.attractor - d.repeller) /
        (d.sqrtMultiplier * (d.attractor - d.repeller)) := by rw [loxodromicMatrix_def]; rfl

/-- Swapping attractor and repeller inverts `loxodromicMatrix` in $\mathrm{SL}(2, \mathbb{C})$. -/
theorem loxodromicMatrix_swap (d : LoxodromicGenerator) :
    loxodromicMatrix d.swap = (loxodromicMatrix d)⁻¹ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hΔ : d.sqrtMultiplier * (d.repeller - d.attractor) =
      -(d.sqrtMultiplier * (d.attractor - d.repeller)) := by ring
  fin_cases i <;> fin_cases j <;>
    simp [loxodromicLowerLeft_def, hΔ, div_neg] <;> ring

/-- Fractional linear action of $g \in \mathrm{SL}(2, \mathbb{C})$ on $\mathbb{C}$. -/
noncomputable def mobiusMap (g : SL(2, ℂ)) (w : ℂ) : ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)

lemma mobiusMap_def (g : SL(2, ℂ)) (w : ℂ) :
    mobiusMap g w =
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := (rfl)

theorem hasDerivAt_mobiusMap (g : SL(2, ℂ)) {w : ℂ}
    (hden : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) :
    HasDerivAt (mobiusMap g)
      (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ)) w := by
  have hfun : mobiusMap g = fun z ↦
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) :=
    funext (mobiusMap_def g)
  rw [hfun]
  have hnum : HasDerivAt
      (fun z ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) w := by
    simpa using ((hasDerivAt_id w).const_mul ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).add_const
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  have hdenD : HasDerivAt
      (fun z ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) w := by
    simpa using ((hasDerivAt_id w).const_mul ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).add_const
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  have hq := hnum.div hdenD hden
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    have hd := g.det_coe; rwa [Matrix.det_fin_two] at hd
  have heq : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) -
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) /
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ 2 =
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, inv_eq_one_div, ← sq]
    congr 1; linear_combination hdet
  rwa [heq] at hq

theorem deriv_mobiusMap (g : SL(2, ℂ)) {w : ℂ}
    (hden : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) :
    deriv (mobiusMap g) w =
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ) :=
  (hasDerivAt_mobiusMap g hden).deriv

/-- Fractional linear Möbius transformation $L_d : \mathbb{C} \to \mathbb{C}$ associated to
`d : LoxodromicGenerator`. -/
noncomputable def loxodromicMap (d : LoxodromicGenerator) (w : ℂ) : ℂ :=
  mobiusMap (loxodromicMatrix d) w

lemma loxodromicMap_def (d : LoxodromicGenerator) (w : ℂ) :
    loxodromicMap d w = mobiusMap (loxodromicMatrix d) w := (rfl)

/-- Rational formula for `loxodromicMap d w` with the normalizing factor cancelled. -/
theorem loxodromicMap_eq_div (d : LoxodromicGenerator) (w : ℂ) :
    loxodromicMap d w =
      ((d.attractor - d.multiplier * d.repeller) * w +
        (d.multiplier - 1) * d.attractor * d.repeller) /
        ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) := by
  rw [loxodromicMap_def, mobiusMap_def, loxodromicMatrix_zero_zero, loxodromicMatrix_zero_one,
    loxodromicMatrix_one_zero, loxodromicLowerLeft_def, loxodromicMatrix_one_one]
  set Δ := d.sqrtMultiplier * (d.attractor - d.repeller)
  have hΔ : Δ ≠ 0 := mul_ne_zero d.sqrtMultiplier_ne_zero d.attractor_sub_repeller_ne_zero
  rw [show (d.attractor - d.multiplier * d.repeller) / Δ * w +
      (d.multiplier - 1) * d.attractor * d.repeller / Δ =
      ((d.attractor - d.multiplier * d.repeller) * w +
        (d.multiplier - 1) * d.attractor * d.repeller) / Δ by ring]
  rw [show (1 - d.multiplier) / Δ * w + (d.multiplier * d.attractor - d.repeller) / Δ =
      ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) / Δ by ring]
  exact div_div_div_cancel_right₀ hΔ _ _

/-- Conjugacy identity $L_d(z) = \varsigma_{a, b}(\lambda \cdot \varsigma_{a, b}^{-1}(z))$. -/
theorem loxodromicMap_eq_conjMobius (d : LoxodromicGenerator) {z : ℂ} (hzb : z ≠ d.repeller) :
    loxodromicMap d z =
      conjMobius d.attractor d.repeller
        (scaledMap d.multiplier (conjMobiusInv d.attractor d.repeller z)) := by
  rw [loxodromicMap_eq_div, conjMobius_def, scaledMap_def, conjMobiusInv_def]
  have hzb' : z - d.repeller ≠ 0 := sub_ne_zero.mpr hzb
  have hnum : d.repeller * (d.multiplier * ((d.attractor - z) / (z - d.repeller))) +
      d.attractor = ((d.attractor - d.multiplier * d.repeller) * z +
        (d.multiplier - 1) * d.attractor * d.repeller) / (z - d.repeller) := by
    field_simp; ring
  have hdenom : d.multiplier * ((d.attractor - z) / (z - d.repeller)) + 1 =
      ((1 - d.multiplier) * z + (d.multiplier * d.attractor - d.repeller)) /
        (z - d.repeller) := by
    field_simp; ring
  rw [hnum, hdenom, div_div_div_cancel_right₀ hzb']

@[simp, grind =]
theorem loxodromicMap_attractor (d : LoxodromicGenerator) :
    loxodromicMap d d.attractor = d.attractor := by
  rw [loxodromicMap_eq_div, div_eq_iff (by
    rw [show (1 - d.multiplier) * d.attractor + (d.multiplier * d.attractor - d.repeller) =
      d.attractor - d.repeller by ring]; exact d.attractor_sub_repeller_ne_zero)]
  ring

@[simp, grind =]
theorem loxodromicMap_repeller (d : LoxodromicGenerator) :
    loxodromicMap d d.repeller = d.repeller := by
  rw [loxodromicMap_eq_div, div_eq_iff (by
    rw [show (1 - d.multiplier) * d.repeller + (d.multiplier * d.attractor - d.repeller) =
      d.multiplier * (d.attractor - d.repeller) by ring]
    exact mul_ne_zero d.multiplier_ne_zero d.attractor_sub_repeller_ne_zero)]
  ring

/-- Cross-ratio fixed-point identity $(L_d(w) - a)(w - b) = \lambda (L_d(w) - b)(w - a)$. -/
theorem loxodromicMap_crossRatio (d : LoxodromicGenerator) {w : ℂ}
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    (loxodromicMap d w - d.attractor) * (w - d.repeller) =
      d.multiplier * (loxodromicMap d w - d.repeller) * (w - d.attractor) := by
  rw [loxodromicMap_eq_div]
  set D := (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)
  set N := (d.attractor - d.multiplier * d.repeller) * w +
    (d.multiplier - 1) * d.attractor * d.repeller
  rw [div_sub' hden, div_sub' hden, div_mul_eq_mul_div, mul_assoc d.multiplier,
    div_mul_eq_mul_div, mul_div_assoc']
  congr 1; ring

theorem loxodromicMap_ne_repeller (d : LoxodromicGenerator) {w : ℂ} (hwb : w ≠ d.repeller)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    loxodromicMap d w ≠ d.repeller := by
  intro heq
  have hcr := loxodromicMap_crossRatio d hden
  rw [heq, sub_self, mul_zero, zero_mul] at hcr
  exact mul_ne_zero (sub_ne_zero.mpr d.attractor_ne_repeller.symm) (sub_ne_zero.mpr hwb) hcr

private lemma loxodromicMatrix_denom_eq (d : LoxodromicGenerator) (w : ℂ) :
    (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
      (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) /
        (d.sqrtMultiplier * (d.attractor - d.repeller)) := by
  rw [loxodromicMatrix_one_zero, loxodromicLowerLeft_def, loxodromicMatrix_one_one]; ring

theorem hasDerivAt_loxodromicMap (d : LoxodromicGenerator) {w : ℂ}
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    HasDerivAt (loxodromicMap d)
      ((loxodromicLowerLeft d * w +
        (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ)) w := by
  have hden' : (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
      (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    rw [loxodromicMatrix_denom_eq]
    exact div_ne_zero hden (mul_ne_zero d.sqrtMultiplier_ne_zero d.attractor_sub_repeller_ne_zero)
  have h := hasDerivAt_mobiusMap (loxodromicMatrix d) hden'
  rwa [loxodromicMatrix_one_zero] at h

theorem deriv_loxodromicMap (d : LoxodromicGenerator) {w : ℂ}
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    deriv (loxodromicMap d) w =
      (loxodromicLowerLeft d * w +
        (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ) :=
  (hasDerivAt_loxodromicMap d hden).deriv

theorem hasDerivAt_loxodromicMap_eq_div (d : LoxodromicGenerator) {w : ℂ}
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    HasDerivAt (loxodromicMap d)
      ((d.multiplier * (d.attractor - d.repeller) ^ 2) /
        ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) ^ 2) w := by
  have h := hasDerivAt_loxodromicMap d hden
  have heq : (loxodromicLowerLeft d * w +
        (loxodromicMatrix d : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ (-2 : ℤ) =
      (d.multiplier * (d.attractor - d.repeller) ^ 2) /
        ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) ^ 2 := by
    rw [← loxodromicMatrix_one_zero, loxodromicMatrix_denom_eq, zpow_neg, zpow_two, ← sq,
      div_pow, inv_div, mul_pow, d.sqrtMultiplier_sq]
  rwa [heq] at h

theorem deriv_loxodromicMap_eq_div (d : LoxodromicGenerator) {w : ℂ}
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    deriv (loxodromicMap d) w =
      (d.multiplier * (d.attractor - d.repeller) ^ 2) /
        ((1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller)) ^ 2 :=
  (hasDerivAt_loxodromicMap_eq_div d hden).deriv

end LoxodromicMatrices

/-! ### 3. Schottky Isometric Disks and Ping-Pong Mapping -/

section SchottkyDisks

/-- Open attracting Schottky disk $\{w \in \mathbb{C} \mid \|w - a\| < \|R\| \|w - b\|\}$. -/
def schottkyOpenDisk (a b R w : ℂ) : Prop := ‖w - a‖ < ‖R‖ * ‖w - b‖

@[simp, grind =] lemma schottkyOpenDisk_iff (a b R w : ℂ) :
    schottkyOpenDisk a b R w ↔ ‖w - a‖ < ‖R‖ * ‖w - b‖ := Iff.rfl

/-- Closed attracting Schottky disk $\{w \in \mathbb{C} \mid \|w - a\| \le \|R\| \|w - b\|\}$. -/
def schottkyClosedDisk (a b R w : ℂ) : Prop := ‖w - a‖ ≤ ‖R‖ * ‖w - b‖

@[simp, grind =] lemma schottkyClosedDisk_iff (a b R w : ℂ) :
    schottkyClosedDisk a b R w ↔ ‖w - a‖ ≤ ‖R‖ * ‖w - b‖ := Iff.rfl

/-- Schottky boundary circle $\{w \in \mathbb{C} \mid \|w - a\| = \|R\| \|w - b\|\}$. -/
def schottkyCircle (a b R w : ℂ) : Prop := ‖w - a‖ = ‖R‖ * ‖w - b‖

@[simp, grind =] lemma schottkyCircle_iff (a b R w : ℂ) :
    schottkyCircle a b R w ↔ ‖w - a‖ = ‖R‖ * ‖w - b‖ := Iff.rfl

/-- Open repelling Schottky disk $\{w \in \mathbb{C} \mid \|w - b\| < \|R_{\mathrm{inv}}\|
\|w - a\|\}$. -/
def schottkyRepellingDisk (a b R_inv w : ℂ) : Prop := ‖w - b‖ < ‖R_inv‖ * ‖w - a‖

@[simp, grind =] lemma schottkyRepellingDisk_iff (a b R_inv w : ℂ) :
    schottkyRepellingDisk a b R_inv w ↔ ‖w - b‖ < ‖R_inv‖ * ‖w - a‖ := Iff.rfl

/-- Closed repelling Schottky disk $\{w \in \mathbb{C} \mid \|w - b\| \le \|R_{\mathrm{inv}}\|
\|w - a\|\}$. -/
def schottkyRepellingClosedDisk (a b R_inv w : ℂ) : Prop := ‖w - b‖ ≤ ‖R_inv‖ * ‖w - a‖

@[simp, grind =] lemma schottkyRepellingClosedDisk_iff (a b R_inv w : ℂ) :
    schottkyRepellingClosedDisk a b R_inv w ↔ ‖w - b‖ ≤ ‖R_inv‖ * ‖w - a‖ := Iff.rfl

lemma schottkyOpenDisk_subset_closedDisk {a b R w : ℂ} (hw : schottkyOpenDisk a b R w) :
    schottkyClosedDisk a b R w := le_of_lt hw

lemma schottkyCircle_subset_closedDisk {a b R w : ℂ} (hw : schottkyCircle a b R w) :
    schottkyClosedDisk a b R w := le_of_eq hw

lemma schottkyRepellingDisk_iff_openDisk (a b R_inv w : ℂ) :
    schottkyRepellingDisk a b R_inv w ↔ schottkyOpenDisk b a R_inv w := Iff.rfl

lemma schottkyRepellingClosedDisk_iff_closedDisk (a b R_inv w : ℂ) :
    schottkyRepellingClosedDisk a b R_inv w ↔ schottkyClosedDisk b a R_inv w := Iff.rfl

theorem disjoint_schottkyOpenDisk_repelling {a b R R_inv : ℂ} (hprod : ‖R‖ * ‖R_inv‖ ≤ 1) :
    Disjoint {w | schottkyOpenDisk a b R w} {w | schottkyRepellingDisk a b R_inv w} := by
  rw [Set.disjoint_left]
  intro w h1 h2
  rw [Set.mem_ofPred_eq, schottkyOpenDisk_iff] at h1
  rw [Set.mem_ofPred_eq, schottkyRepellingDisk_iff] at h2
  have hmul : ‖w - a‖ * ‖w - b‖ < (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) :=
    mul_lt_mul' (le_of_lt h1) h2 (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) h1)
  have hle' : (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) ≤ ‖w - a‖ * ‖w - b‖ := by
    rw [show (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) =
      (‖R‖ * ‖R_inv‖) * (‖w - a‖ * ‖w - b‖) by ring]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod
  exact not_lt_of_ge hle' hmul

theorem disjoint_schottkyClosedDisk_repelling {a b R R_inv : ℂ} (hab : a ≠ b)
    (hprod : ‖R‖ * ‖R_inv‖ < 1) :
    Disjoint {w | schottkyClosedDisk a b R w}
      {w | schottkyRepellingClosedDisk a b R_inv w} := by
  rw [Set.disjoint_left]
  intro w h1 h2
  rw [Set.mem_ofPred_eq, schottkyClosedDisk_iff] at h1
  rw [Set.mem_ofPred_eq, schottkyRepellingClosedDisk_iff] at h2
  have hwa : 0 < ‖w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [h, sub_self, norm_zero, mul_zero] at h2
    exact not_le_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) h2)
  have hwb : 0 < ‖w - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [h, sub_self, norm_zero, mul_zero] at h1
    exact not_le_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) h1)
  have hmul : ‖w - a‖ * ‖w - b‖ ≤ (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) :=
    mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlt : (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) < ‖w - a‖ * ‖w - b‖ := by
    rw [show (‖R‖ * ‖w - b‖) * (‖R_inv‖ * ‖w - a‖) =
      (‖R‖ * ‖R_inv‖) * (‖w - a‖ * ‖w - b‖) by ring]
    exact mul_lt_of_lt_one_left (mul_pos hwa hwb) hprod
  exact not_lt_of_ge hmul hlt

theorem loxodromicDenom_ne_zero_of_not_repellingDisk {d : LoxodromicGenerator} {R R_inv w : ℂ}
    (hR1 : ‖R‖ < 1) (hprod : R * R_inv = d.multiplier)
    (hw : ¬ schottkyRepellingDisk d.attractor d.repeller R_inv w) :
    (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0 := by
  intro h0
  have hwa : (1 - d.multiplier) * (w - d.attractor) = d.repeller - d.attractor := by
    linear_combination h0
  have hwb : (1 - d.multiplier) * (w - d.repeller) = d.multiplier * (d.repeller - d.attractor) := by
    linear_combination h0
  have hn1 : ‖1 - d.multiplier‖ * ‖w - d.attractor‖ = ‖d.repeller - d.attractor‖ := by
    rw [← norm_mul, hwa]
  have hn2 : ‖1 - d.multiplier‖ * ‖w - d.repeller‖ =
      ‖d.multiplier‖ * ‖d.repeller - d.attractor‖ := by rw [← norm_mul, hwb, norm_mul]
  have hn_pos : 0 < ‖1 - d.multiplier‖ := norm_pos_iff.mpr d.one_sub_multiplier_ne_zero
  have hab_pos : 0 < ‖d.repeller - d.attractor‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr d.attractor_ne_repeller.symm)
  have hwa_pos : 0 < ‖w - d.attractor‖ :=
    pos_of_mul_pos_right (hn1 ▸ hab_pos) (le_of_lt hn_pos)
  have hnorm_eq : ‖1 - d.multiplier‖ * ‖w - d.repeller‖ =
      ‖R‖ * ‖R_inv‖ * (‖1 - d.multiplier‖ * ‖w - d.attractor‖) := by
    rw [hn2, ← hn1, ← hprod, norm_mul]
  have hcancel : ‖w - d.repeller‖ = ‖R‖ * (‖R_inv‖ * ‖w - d.attractor‖) :=
    mul_left_cancel₀ (ne_of_gt hn_pos) (by linarith)
  rw [schottkyRepellingDisk_iff, not_lt] at hw
  have hR_inv_pos : 0 < ‖R_inv‖ := norm_pos_iff.mpr fun h ↦
    d.multiplier_ne_zero (by rw [← hprod, h, mul_zero])
  have hlt : ‖R‖ * (‖R_inv‖ * ‖w - d.attractor‖) < ‖R_inv‖ * ‖w - d.attractor‖ :=
    mul_lt_of_lt_one_left (mul_pos hR_inv_pos hwa_pos) hR1
  linarith

private lemma norm_loxodromicMap_crossRatio {d : LoxodromicGenerator} {R R_inv w : ℂ}
    (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0) :
    ‖loxodromicMap d w - d.attractor‖ * ‖w - d.repeller‖ =
      ‖R‖ * ‖loxodromicMap d w - d.repeller‖ * (‖R_inv‖ * ‖w - d.attractor‖) := by
  have h := congrArg norm (loxodromicMap_crossRatio d hden)
  simp only [norm_mul, ← hprod] at h
  linarith

private lemma norm_sub_repeller_pos_of_le {d : LoxodromicGenerator} {R_inv w : ℂ}
    (hR_inv : R_inv ≠ 0) (hw : ‖R_inv‖ * ‖w - d.attractor‖ ≤ ‖w - d.repeller‖) :
    0 < ‖w - d.repeller‖ := by
  by_contra! hle
  have h0 : ‖w - d.repeller‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hwa0 : ‖w - d.attractor‖ = 0 := by
    rw [h0] at hw
    have hpos : 0 < ‖R_inv‖ := norm_pos_iff.mpr hR_inv
    nlinarith [norm_nonneg (w - d.attractor)]
  rw [norm_eq_zero, sub_eq_zero] at h0 hwa0
  exact d.attractor_ne_repeller (hwa0.symm.trans h0)

theorem loxodromicMap_mem_closedDisk_of_not_repellingDisk {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0)
    (hw : ¬ schottkyRepellingDisk d.attractor d.repeller R_inv w) :
    schottkyClosedDisk d.attractor d.repeller R (loxodromicMap d w) := by
  rw [schottkyRepellingDisk_iff, not_lt] at hw
  have hR_inv : R_inv ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ d.multiplier_ne_zero)
  have hwb := norm_sub_repeller_pos_of_le hR_inv hw
  have hcr := norm_loxodromicMap_crossRatio hprod hden
  have hle : ‖loxodromicMap d w - d.attractor‖ * ‖w - d.repeller‖ ≤
      (‖R‖ * ‖loxodromicMap d w - d.repeller‖) * ‖w - d.repeller‖ :=
    hcr ▸ mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact le_of_mul_le_mul_right hle hwb

theorem loxodromicMap_mem_openDisk_of_not_repellingClosedDisk {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0)
    (hw : ¬ schottkyRepellingClosedDisk d.attractor d.repeller R_inv w) :
    schottkyOpenDisk d.attractor d.repeller R (loxodromicMap d w) := by
  rw [schottkyRepellingClosedDisk_iff, not_le] at hw
  have hR : R ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ d.multiplier_ne_zero)
  have hwb_ne : w ≠ d.repeller := fun h ↦ by
    rw [h, sub_self, norm_zero] at hw
    exact not_lt_of_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw
  have hwb : 0 < ‖w - d.repeller‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwb_ne)
  have hLw_ne := loxodromicMap_ne_repeller d hwb_ne hden
  have hpos_coeff : 0 < ‖R‖ * ‖loxodromicMap d w - d.repeller‖ :=
    mul_pos (norm_pos_iff.mpr hR) (norm_pos_iff.mpr (sub_ne_zero.mpr hLw_ne))
  have hlt : ‖loxodromicMap d w - d.attractor‖ * ‖w - d.repeller‖ <
      (‖R‖ * ‖loxodromicMap d w - d.repeller‖) * ‖w - d.repeller‖ :=
    (norm_loxodromicMap_crossRatio hprod hden) ▸ mul_lt_mul_of_pos_left hw hpos_coeff
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hwb)

theorem loxodromicMap_mem_circle_of_repellingCircle {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.attractor - d.repeller) ≠ 0)
    (hw : schottkyCircle d.repeller d.attractor R_inv w) :
    schottkyCircle d.attractor d.repeller R (loxodromicMap d w) := by
  rw [schottkyCircle_iff] at hw ⊢
  have hR_inv : R_inv ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ d.multiplier_ne_zero)
  have hwb := norm_sub_repeller_pos_of_le hR_inv (le_of_eq hw.symm)
  have hcr := norm_loxodromicMap_crossRatio hprod hden
  rw [← hw] at hcr
  exact mul_right_cancel₀ (ne_of_gt hwb) hcr

theorem loxodromicMap_swap_mem_repellingClosedDisk_of_not_openDisk {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.repeller - d.attractor) ≠ 0)
    (hw : ¬ schottkyOpenDisk d.attractor d.repeller R w) :
    schottkyRepellingClosedDisk d.attractor d.repeller R_inv (loxodromicMap d.swap w) :=
  loxodromicMap_mem_closedDisk_of_not_repellingDisk
    (by rw [mul_comm, hprod, d.swap_multiplier]) hden hw

theorem loxodromicMap_swap_mem_repellingDisk_of_not_closedDisk {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.repeller - d.attractor) ≠ 0)
    (hw : ¬ schottkyClosedDisk d.attractor d.repeller R w) :
    schottkyRepellingDisk d.attractor d.repeller R_inv (loxodromicMap d.swap w) :=
  loxodromicMap_mem_openDisk_of_not_repellingClosedDisk
    (by rw [mul_comm, hprod, d.swap_multiplier]) hden hw

theorem loxodromicMap_swap_mem_repellingCircle_of_circle {d : LoxodromicGenerator}
    {R R_inv w : ℂ} (hprod : R * R_inv = d.multiplier)
    (hden : (1 - d.multiplier) * w + (d.multiplier * d.repeller - d.attractor) ≠ 0)
    (hw : schottkyCircle d.attractor d.repeller R w) :
    schottkyCircle d.repeller d.attractor R_inv (loxodromicMap d.swap w) :=
  loxodromicMap_mem_circle_of_repellingCircle
    (by rw [mul_comm, hprod, d.swap_multiplier]) hden hw

end SchottkyDisks

/-! ### 4. Ahlfors--Bers Rational Kernel -/

section BersKernel

/-- Ahlfors--Bers rational kernel $R(z', z) = \frac{1}{z' - z} + \frac{z - 1}{z'} -
\frac{z}{z' - 1}$ normalized at $\{0, 1, \infty\}$. -/
noncomputable def bersKernel (z' z : ℂ) : ℂ := 1 / (z' - z) + (z - 1) / z' - z / (z' - 1)

lemma bersKernel_def (z' z : ℂ) :
    bersKernel z' z = 1 / (z' - z) + (z - 1) / z' - z / (z' - 1) := (rfl)

/-- Partial-fraction identity for the Ahlfors--Bers kernel away from $z \in \{z', 0, 1\}$. -/
theorem bersKernel_eq_div {z' z : ℂ} (hz'z : z' ≠ z) (hz'0 : z' ≠ 0) (hz'1 : z' ≠ 1) :
    bersKernel z' z = z * (z - 1) / ((z' - z) * z' * (z' - 1)) := by
  rw [bersKernel_def]
  have h1 : z' - z ≠ 0 := sub_ne_zero.mpr hz'z
  have h2 : z' - 1 ≠ 0 := sub_ne_zero.mpr hz'1
  field_simp; ring

@[simp, grind =]
theorem bersKernel_zero (z' : ℂ) : bersKernel z' 0 = 0 := by rw [bersKernel_def]; ring

@[simp, grind =]
theorem bersKernel_one (z' : ℂ) : bersKernel z' 1 = 0 := by rw [bersKernel_def]; ring

end BersKernel

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete loxodromic generator with $a = 2$, $b = -2$, $\lambda = 1/4$,
$\sqrt{\lambda} = 1/2$. -/
noncomputable def canonicalLoxodromicGenerator : LoxodromicGenerator :=
  ⟨2, -2, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma canonicalLoxodromicGenerator_def :
    canonicalLoxodromicGenerator =
      ⟨2, -2, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩ := (rfl)

theorem loxodromicLowerLeft_canonicalLoxodromicGenerator :
    loxodromicLowerLeft canonicalLoxodromicGenerator = 3 / 8 := by
  rw [loxodromicLowerLeft_def, canonicalLoxodromicGenerator_def]; norm_num

theorem loxodromicMap_canonicalLoxodromicGenerator_zero :
    loxodromicMap canonicalLoxodromicGenerator 0 = 6 / 5 := by
  rw [loxodromicMap_eq_div, canonicalLoxodromicGenerator_def]; norm_num

theorem deriv_loxodromicMap_canonicalLoxodromicGenerator_zero :
    deriv (loxodromicMap canonicalLoxodromicGenerator) 0 = 16 / 25 := by
  have hden : (1 - canonicalLoxodromicGenerator.multiplier) * 0 +
      (canonicalLoxodromicGenerator.multiplier * canonicalLoxodromicGenerator.attractor -
        canonicalLoxodromicGenerator.repeller) ≠ 0 := by
    rw [canonicalLoxodromicGenerator_def]; norm_num
  rw [deriv_loxodromicMap_eq_div canonicalLoxodromicGenerator hden,
    canonicalLoxodromicGenerator_def]
  norm_num

theorem loxodromicMap_canonicalLoxodromicGenerator_six_mem_openDisk :
    schottkyOpenDisk 2 (-2) (1 / 2) (loxodromicMap canonicalLoxodromicGenerator 6) := by
  have hden : (1 - canonicalLoxodromicGenerator.multiplier) * 6 +
      (canonicalLoxodromicGenerator.multiplier * canonicalLoxodromicGenerator.attractor -
        canonicalLoxodromicGenerator.repeller) ≠ 0 := by
    rw [canonicalLoxodromicGenerator_def]; norm_num
  have hw : ¬ schottkyRepellingClosedDisk 2 (-2) (1 / 2) 6 := by
    rw [schottkyRepellingClosedDisk_iff, not_le]; norm_num
  exact loxodromicMap_mem_openDisk_of_not_repellingClosedDisk (R := 1 / 2) (R_inv := 1 / 2)
    (by rw [canonicalLoxodromicGenerator_def]; norm_num) hden hw

theorem bersKernel_canonical_witness : bersKernel 2 (-1) = 1 / 3 := by
  rw [bersKernel_eq_div (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem bersKernel_canonical_zero : bersKernel 2 0 = 0 := bersKernel_zero 2

end NonVacuityWitnesses

end Schottky
