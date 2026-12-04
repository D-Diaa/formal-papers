module

public import PaperLib.NumberTheory.Prime.Lucas
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# Goldwasser–Kilian Elliptic Curve Primality Certificates (ECPP)

This module formalizes projective short-Weierstrass arithmetic modulo `N` together with the
Goldwasser–Kilian / Atkin–Morain elliptic curve primality proving (ECPP) verifier
(`PaperLib.NumberTheory.Prime.EcppStep`, `PaperLib.NumberTheory.Prime.ecppChainCheck`) and proves
its complete soundness under standard Lean axioms using `TauCeti`'s `WeierstrassCurve.hasse_bound`
and `PaperLib.NumberTheory.Prime.BitTree` / `PaperLib.NumberTheory.Prime.PosTree` balanced-tree
scalar multiplication from `PaperLib.NumberTheory.Prime.Lucas`.

## Main definitions

* `PaperLib.NumberTheory.Prime.swCurve`: short Weierstrass curve `Y ^ 2 = X ^ 3 + A * X + B` over
  any commutative ring.
* `PaperLib.NumberTheory.Prime.ProjPoint`, `PaperLib.NumberTheory.Prime.swDbl`,
  `PaperLib.NumberTheory.Prime.swAdd`, `PaperLib.NumberTheory.Prime.BitTree.swFold`,
  `PaperLib.NumberTheory.Prime.PosTree.swMul`: projective short-Weierstrass point doubling,
  addition, and balanced-tree scalar multiplication modulo `N`, using an explicit reduction guard
  at internal tree nodes to keep kernel verification fast at cryptographic sizes.
* `PaperLib.NumberTheory.Prime.EcppStep`, `PaperLib.NumberTheory.Prime.EcppStep.check`,
  `PaperLib.NumberTheory.Prime.ecppChainCheck`, `PaperLib.NumberTheory.Prime.foldChunksVal`,
  `PaperLib.NumberTheory.Prime.checkSwChunks`, `PaperLib.NumberTheory.Prime.EcppChunkedStep`,
  `PaperLib.NumberTheory.Prime.EcppChunkedStep.check`: Goldwasser–Kilian single-step, chained,
  and checkpointed-chunk certificate structures and pure-`Nat` executable boolean verifiers (with
  modular inverses certifying coprimality cleanly in the Lean kernel).

## Main results

* `PaperLib.NumberTheory.Prime.swCurve_Δ`: `@[simp]` discriminant formula
  `-16 * (4 * A ^ 3 + 27 * B ^ 2)` for `swCurve A B`.
* `PaperLib.NumberTheory.Prime.prime_of_ecppStep`,
  `PaperLib.NumberTheory.Prime.prime_of_ecppChain`,
  `PaperLib.NumberTheory.Prime.prime_of_ecppChunkedStep`: soundness theorems proving `N.Prime`
  from a verified ECPP step, chain, or checkpointed step.
* `PaperLib.NumberTheory.Prime.prime_2464587001_ecpp`,
  `PaperLib.NumberTheory.Prime.ecpp_bound_sharpness_35`,
  `PaperLib.NumberTheory.Prime.ecpp_composite_q_sharpness_35`: two-step ECPP primality witness
  (`2464587001 → 943183 → 1999`) and Hasse-bound / prime-order hypothesis-sharpness witnesses.

## References

* S. Goldwasser, J. Kilian, *Primality Testing Using Elliptic Curves*, J. ACM 46(4) (1999),
  450–472. DOI: `10.1145/320211.320213`.
* A. O. L. Atkin, F. Morain, *Elliptic Curves and Primality Proving*, Math. Comp. 61(203) (1993),
  29–68. DOI: `10.1090/s0025-5718-1993-1199989-x`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993).
  DOI: `10.1007/978-3-662-02945-9`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Springer (2009).
  DOI: `10.1007/978-0-387-09494-6`.
-/

public section

namespace PaperLib.NumberTheory.Prime

open WeierstrassCurve (Affine)

/-! ### Short Weierstrass curves and field-level projective arithmetic -/

/-- Short Weierstrass curve `Y ^ 2 = X ^ 3 + A * X + B` over a ring `R`. -/
@[expose]
def swCurve {R : Type*} [Zero R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

@[simp]
theorem swCurve_a₁ {R : Type*} [Zero R] (A B : R) : (swCurve A B).a₁ = 0 := rfl

@[simp]
theorem swCurve_a₂ {R : Type*} [Zero R] (A B : R) : (swCurve A B).a₂ = 0 := rfl

@[simp]
theorem swCurve_a₃ {R : Type*} [Zero R] (A B : R) : (swCurve A B).a₃ = 0 := rfl

@[simp]
theorem swCurve_a₄ {R : Type*} [Zero R] (A B : R) : (swCurve A B).a₄ = A := rfl

@[simp]
theorem swCurve_a₆ {R : Type*} [Zero R] (A B : R) : (swCurve A B).a₆ = B := rfl

/-- Discriminant of the short Weierstrass curve `Y ^ 2 = X ^ 3 + A * X + B`. -/
@[simp]
theorem swCurve_Δ {R : Type*} [CommRing R] (A B : R) :
    (swCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, swCurve_a₁, swCurve_a₂, swCurve_a₃, swCurve_a₄, swCurve_a₆]
  ring

private lemma swCurve_isElliptic_of_ne_zero {F : Type*} [Field F] {A B : F}
    (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (swCurve A B).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [swCurve_Δ]
  have h16 : (-16 : F) ≠ 0 := by
    rw [show (-16 : F) = -(2 ^ 4) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  exact mul_ne_zero h16 hΔ

private def ValidTriple {R : Type*} [CommRing R] (A B X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + A * X * Z ^ 2 + B * Z ^ 3 ∧ ¬ (X = 0 ∧ Y = 0 ∧ Z = 0)

private noncomputable def swToAffine {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (X Y Z : F) : W.toAffine.Point := by
  classical
  exact if h : Z ≠ 0 ∧ W.toAffine.Equation (X / Z) (Y / Z) then
    .some _ _ (W.toAffine.equation_iff_nonsingular.mp h.2)
  else 0

private lemma equation_div_of_validTriple {F : Type*} [Field F] {A B X Y Z : F}
    (hZ : Z ≠ 0) (heq : Y ^ 2 * Z = X ^ 3 + A * X * Z ^ 2 + B * Z ^ 3) :
    (swCurve A B).toAffine.Equation (X / Z) (Y / Z) := by
  rw [Affine.equation_iff]
  simp only [swCurve_a₁, swCurve_a₂, swCurve_a₃, swCurve_a₄, swCurve_a₆]
  field_simp [hZ]
  linear_combination heq

private lemma swToAffine_of_Z_eq_zero {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (X Y : F) : swToAffine W X Y 0 = 0 := by
  classical
  unfold swToAffine
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

private lemma swToAffine_of_Z_ne_zero {F : Type*} [Field F] {A B X Y Z : F}
    [hEll : (swCurve A B).IsElliptic] (hZ : Z ≠ 0) (hv : ValidTriple A B X Y Z) :
    swToAffine (swCurve A B) X Y Z =
      .some _ _ ((swCurve A B).toAffine.equation_iff_nonsingular.mp
        (equation_div_of_validTriple hZ hv.1)) := by
  classical
  unfold swToAffine
  have heq : (swCurve A B).toAffine.Equation (X / Z) (Y / Z) :=
    equation_div_of_validTriple hZ hv.1
  split_ifs with h
  · rfl
  · exact absurd ⟨hZ, heq⟩ h

private def swDblR {R : Type*} [CommRing R] (A X Y Z : R) : R × R × R :=
  let W1 := 3 * X ^ 2 + A * Z ^ 2
  let S := Y * Z
  let B1 := X * Y * S
  let H := W1 ^ 2 - 8 * B1
  (2 * H * S, W1 * (4 * B1 - H) - 8 * Y ^ 2 * S ^ 2, 8 * S ^ 3)

private def swAddR {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let U1 := X1 * Z2
  let U2 := X2 * Z1
  let S1 := Y1 * Z2
  let S2 := Y2 * Z1
  let H := U2 - U1
  let Rdiff := S2 - S1
  let W0 := Z1 * Z2
  let Asum := Rdiff ^ 2 * W0 - H ^ 3 - 2 * U1 * H ^ 2
  (H * Asum, Rdiff * (U1 * H ^ 2 - Asum) - S1 * H ^ 3, H ^ 3 * W0)

private lemma swDblR_sound {F : Type*} [Field F] [DecidableEq F] {A B X Y Z : F}
    (h2 : (2 : F) ≠ 0) [hEll : (swCurve A B).IsElliptic]
    (hv : ValidTriple A B X Y Z) (hnz : swDblR A X Y Z ≠ (0, 0, 0)) :
    let R := swDblR A X Y Z
    ValidTriple A B R.1 R.2.1 R.2.2 ∧
      swToAffine (swCurve A B) R.1 R.2.1 R.2.2 =
        swToAffine (swCurve A B) X Y Z + swToAffine (swCurve A B) X Y Z := by
  have hZ : Z ≠ 0 := by
    intro hZ0
    subst hZ0
    have hX3 : X ^ 3 = 0 := by linear_combination -hv.1
    have hX0 : X = 0 := by
      by_contra hx
      exact pow_ne_zero 3 hx hX3
    subst hX0
    apply hnz
    simp [swDblR]
  by_cases hY : Y = 0
  · subst hY
    set W1 : F := 3 * X ^ 2 + A * Z ^ 2
    have hReq : swDblR A X 0 Z = (0, -W1 ^ 3, 0) := by
      simp only [swDblR, W1]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hW1 : W1 ≠ 0 := by
      intro hw
      apply hnz
      rw [hReq, hw]
      simp
    have hv' : ValidTriple A B 0 (-W1 ^ 3) 0 := by
      refine ⟨by ring, ?_⟩
      rintro ⟨_, hy0, _⟩
      exact hW1 (by by_contra hw; exact pow_ne_zero 3 hw (neg_eq_zero.mp hy0))
    refine ⟨by rw [hReq]; exact hv', ?_⟩
    rw [hReq, swToAffine_of_Z_eq_zero, swToAffine_of_Z_ne_zero hZ hv]
    have hnegY : (0 : F) / Z = (swCurve A B).toAffine.negY (X / Z) (0 / Z) := by
      simp [Affine.negY, swCurve_a₁, swCurve_a₃]
    exact (Affine.Point.add_self_of_Y_eq hnegY).symm
  · have hS : Y * Z ≠ 0 := mul_ne_zero hY hZ
    have h8 : (8 : F) ≠ 0 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num]
      exact pow_ne_zero 3 h2
    have hZ' : 8 * (Y * Z) ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hS)
    set W := swCurve A B
    set x := X / Z
    set y := Y / Z
    have hy0 : y ≠ 0 := div_ne_zero hY hZ
    have hne_negY : y ≠ W.toAffine.negY x y := by
      simp only [W, Affine.negY, swCurve_a₁, swCurve_a₃]
      intro h
      apply hy0
      apply mul_left_cancel₀ h2
      linear_combination h
    set ℓ := W.toAffine.slope x x y y
    have h2YZ : 2 * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY) hZ
    have h2y_ne : y - (-y - 0 * x - 0) ≠ 0 := by
      intro h
      apply hy0
      apply mul_left_cancel₀ h2
      linear_combination h
    have hℓ : ℓ = (3 * X ^ 2 + A * Z ^ 2) / (2 * Y * Z) := by
      rw [show ℓ = W.toAffine.slope x x y y from rfl, Affine.slope_of_Y_ne rfl hne_negY]
      simp only [W, Affine.negY, swCurve_a₁, swCurve_a₂, swCurve_a₃, swCurve_a₄]
      rw [div_eq_div_iff h2y_ne h2YZ]
      simp only [x, y]
      field_simp [hZ]
      ring
    set R := swDblR A X Y Z
    have hR22 : R.2.2 = 8 * (Y * Z) ^ 3 := rfl
    have hRX : R.1 / R.2.2 = W.toAffine.addX x x ℓ := by
      rw [hR22, Affine.addX, hℓ]
      simp only [R, swDblR, W, swCurve_a₁, swCurve_a₂, x]
      rw [div_eq_iff hZ']
      field_simp [h2, h2YZ, hZ]
      ring
    have hRY : R.2.1 / R.2.2 = W.toAffine.addY x x y ℓ := by
      rw [hR22, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hℓ]
      simp only [R, swDblR, W, swCurve_a₁, swCurve_a₂, swCurve_a₃, x, y]
      rw [div_eq_iff hZ']
      field_simp [h2, h2YZ, hZ]
      ring
    have heq_in : W.toAffine.Equation x y := equation_div_of_validTriple hZ hv.1
    have heq_out : W.toAffine.Equation (R.1 / R.2.2) (R.2.1 / R.2.2) := by
      rw [hRX, hRY]
      exact Affine.equation_add heq_in heq_in (fun hxy ↦ hne_negY hxy.2)
    have hpoly_out : R.2.1 ^ 2 * R.2.2 = R.1 ^ 3 + A * R.1 * R.2.2 ^ 2 + B * R.2.2 ^ 3 := by
      rw [Affine.equation_iff] at heq_out
      simp only [W, swCurve_a₁, swCurve_a₂, swCurve_a₃, swCurve_a₄, swCurve_a₆] at heq_out
      have hZ'0 : R.2.2 ≠ 0 := hR22 ▸ hZ'
      field_simp [hZ'0] at heq_out
      linear_combination heq_out
    have hv' : ValidTriple A B R.1 R.2.1 R.2.2 :=
      ⟨hpoly_out, fun ⟨_, _, hz0⟩ ↦ (hR22 ▸ hZ') hz0⟩
    refine ⟨hv', ?_⟩
    rw [swToAffine_of_Z_ne_zero (hR22 ▸ hZ') hv', swToAffine_of_Z_ne_zero hZ hv,
      Affine.Point.add_self_of_Y_ne hne_negY, Affine.Point.some.injEq]
    exact ⟨hRX, hRY⟩

private lemma swAddR_sound {F : Type*} [Field F] [DecidableEq F] {A B X1 Y1 Z1 X2 Y2 Z2 : F}
    [hEll : (swCurve A B).IsElliptic]
    (hv1 : ValidTriple A B X1 Y1 Z1) (hv2 : ValidTriple A B X2 Y2 Z2)
    (hnz : swAddR X1 Y1 Z1 X2 Y2 Z2 ≠ (0, 0, 0)) :
    let R := swAddR X1 Y1 Z1 X2 Y2 Z2
    ValidTriple A B R.1 R.2.1 R.2.2 ∧
      swToAffine (swCurve A B) R.1 R.2.1 R.2.2 =
        swToAffine (swCurve A B) X1 Y1 Z1 + swToAffine (swCurve A B) X2 Y2 Z2 := by
  have hZ1 : Z1 ≠ 0 := by
    intro h0
    subst h0
    have hX1 : X1 = 0 := by
      by_contra hx
      exact pow_ne_zero 3 hx (by linear_combination -hv1.1 : X1 ^ 3 = 0)
    subst hX1
    exact hnz (by simp [swAddR])
  have hZ2 : Z2 ≠ 0 := by
    intro h0
    subst h0
    have hX2 : X2 = 0 := by
      by_contra hx
      exact pow_ne_zero 3 hx (by linear_combination -hv2.1 : X2 ^ 3 = 0)
    subst hX2
    exact hnz (by simp [swAddR])
  set W := swCurve A B
  set x1 := X1 / Z1; set y1 := Y1 / Z1
  set x2 := X2 / Z2; set y2 := Y2 / Z2
  set H := X2 * Z1 - X1 * Z2
  set Rdiff := Y2 * Z1 - Y1 * Z2
  by_cases hH : H = 0
  · have hXeq : x1 = x2 := by
      have hsub : X2 * Z1 = X1 * Z2 := sub_eq_zero.mp hH
      simp only [x1, x2]
      field_simp [hZ1, hZ2]
      linear_combination -hsub
    have hRne : Rdiff ≠ 0 := by
      intro hR0
      apply hnz
      have hHeq : H = 0 := hH
      have hReq : Rdiff = 0 := hR0
      change (H * ((Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 - 2 * (X1 * Z2) * H ^ 2)),
        Rdiff * ((X1 * Z2) * H ^ 2 - (Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 -
          2 * (X1 * Z2) * H ^ 2)) - (Y1 * Z2) * H ^ 3,
        H ^ 3 * (Z1 * Z2)) = (0, 0, 0)
      rw [hHeq, hReq]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hy_ne : y1 ≠ y2 := by
      intro hy
      apply hRne
      simp only [Rdiff, y1, y2] at hy ⊢
      field_simp [hZ1, hZ2] at hy
      linear_combination -hy
    have heq1 := equation_div_of_validTriple hZ1 hv1.1
    have heq2 := equation_div_of_validTriple hZ2 hv2.1
    have hy_neg : y1 = W.toAffine.negY x2 y2 := by
      rcases Affine.Y_eq_of_X_eq heq1 heq2 hXeq with heq | hneg
      · exact absurd heq hy_ne
      · exact hneg
    set P := swAddR X1 Y1 Z1 X2 Y2 Z2
    have hPeq : P = (0, -Rdiff ^ 3 * (Z1 * Z2), 0) := by
      have hHeq : H = 0 := hH
      change (H * ((Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 - 2 * (X1 * Z2) * H ^ 2)),
        Rdiff * ((X1 * Z2) * H ^ 2 - (Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 -
          2 * (X1 * Z2) * H ^ 2)) - (Y1 * Z2) * H ^ 3,
        H ^ 3 * (Z1 * Z2)) = _
      rw [hHeq]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hYne : -Rdiff ^ 3 * (Z1 * Z2) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hRne)) (mul_ne_zero hZ1 hZ2)
    have hv' : ValidTriple A B P.1 P.2.1 P.2.2 := by
      rw [hPeq]
      exact ⟨by ring, fun ⟨_, hy0, _⟩ ↦ hYne hy0⟩
    refine ⟨hv', ?_⟩
    rw [hPeq, swToAffine_of_Z_eq_zero, swToAffine_of_Z_ne_zero hZ1 hv1,
      swToAffine_of_Z_ne_zero hZ2 hv2]
    exact (Affine.Point.add_of_Y_eq (h₁ := (W.toAffine.equation_iff_nonsingular.mp heq1))
      (h₂ := (W.toAffine.equation_iff_nonsingular.mp heq2)) hXeq hy_neg).symm
  · have hx_ne : x1 ≠ x2 := by
      intro hxeq
      apply hH
      simp only [H, x1, x2] at hxeq ⊢
      field_simp [hZ1, hZ2] at hxeq
      linear_combination -hxeq
    set P := swAddR X1 Y1 Z1 X2 Y2 Z2
    have hZ3 : P.2.2 ≠ 0 := by
      change H ^ 3 * (Z1 * Z2) ≠ 0
      exact mul_ne_zero (pow_ne_zero 3 hH) (mul_ne_zero hZ1 hZ2)
    set ℓ := W.toAffine.slope x1 x2 y1 y2
    have hℓ : ℓ = Rdiff / H := by
      rw [show ℓ = W.toAffine.slope x1 x2 y1 y2 from rfl, Affine.slope_of_X_ne hx_ne,
        div_eq_div_iff (sub_ne_zero.mpr hx_ne) hH]
      simp only [Rdiff, H, x1, x2, y1, y2]
      field_simp [hZ1, hZ2]
      ring
    have hZ3' : H ^ 3 * (Z1 * Z2) ≠ 0 := hZ3
    have hPX : P.1 / P.2.2 = W.toAffine.addX x1 x2 ℓ := by
      change (H * (Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 - 2 * (X1 * Z2) * H ^ 2)) /
        (H ^ 3 * (Z1 * Z2)) = W.toAffine.addX x1 x2 ℓ
      rw [Affine.addX, hℓ, div_eq_iff hZ3']
      simp only [W, swCurve_a₁, swCurve_a₂, x1, x2]
      field_simp [hZ1, hZ2, hH]
      simp only [H, Rdiff]
      ring
    have hPY : P.2.1 / P.2.2 = W.toAffine.addY x1 x2 y1 ℓ := by
      change (Rdiff * ((X1 * Z2) * H ^ 2 - (Rdiff ^ 2 * (Z1 * Z2) - H ^ 3 -
        2 * (X1 * Z2) * H ^ 2)) - (Y1 * Z2) * H ^ 3) / (H ^ 3 * (Z1 * Z2)) =
        W.toAffine.addY x1 x2 y1 ℓ
      rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hℓ, div_eq_iff hZ3']
      simp only [W, swCurve_a₁, swCurve_a₂, swCurve_a₃, x1, x2, y1]
      field_simp [hZ1, hZ2, hH]
      simp only [H, Rdiff]
      ring
    have heq1 := equation_div_of_validTriple hZ1 hv1.1
    have heq2 := equation_div_of_validTriple hZ2 hv2.1
    have heq_out : W.toAffine.Equation (P.1 / P.2.2) (P.2.1 / P.2.2) := by
      rw [hPX, hPY]
      exact Affine.equation_add heq1 heq2 (fun hxy ↦ hx_ne hxy.1)
    have hpoly_out : P.2.1 ^ 2 * P.2.2 = P.1 ^ 3 + A * P.1 * P.2.2 ^ 2 + B * P.2.2 ^ 3 := by
      rw [Affine.equation_iff] at heq_out
      simp only [W, swCurve_a₁, swCurve_a₂, swCurve_a₃, swCurve_a₄, swCurve_a₆] at heq_out
      field_simp [hZ3] at heq_out
      linear_combination heq_out
    have hv' : ValidTriple A B P.1 P.2.1 P.2.2 :=
      ⟨hpoly_out, fun ⟨_, _, hz0⟩ ↦ hZ3 hz0⟩
    refine ⟨hv', ?_⟩
    rw [swToAffine_of_Z_ne_zero hZ3 hv', swToAffine_of_Z_ne_zero hZ1 hv1,
      swToAffine_of_Z_ne_zero hZ2 hv2, Affine.Point.add_of_X_ne hx_ne,
      Affine.Point.some.injEq]
    exact ⟨hPX, hPY⟩

/-! ### Executable projective arithmetic modulo `N` and ECPP certificates -/

/-- Homogeneous projective point triple `(x, y, z)` in `ℕ ^ 3` representing `[x : y : z]`
modulo `N`. -/
@[ext]
structure ProjPoint : Type where
  /-- Projective `X`-coordinate. -/
  x : ℕ
  /-- Projective `Y`-coordinate. -/
  y : ℕ
  /-- Projective `Z`-coordinate. -/
  z : ℕ
  deriving DecidableEq, Repr

@[simp]
theorem ProjPoint.mk_x (x y z : ℕ) : (ProjPoint.mk x y z).x = x := rfl

@[simp]
theorem ProjPoint.mk_y (x y z : ℕ) : (ProjPoint.mk x y z).y = y := rfl

@[simp]
theorem ProjPoint.mk_z (x y z : ℕ) : (ProjPoint.mk x y z).z = z := rfl

/-- Projective doubling of `P` on `Y^2 = X^3 + A*X + B` modulo `N`. -/
@[expose]
def swDbl (N A : ℕ) (P : ProjPoint) : ProjPoint :=
  let X := P.x; let Y := P.y; let Z := P.z
  let W1 := (3 * X * X + A * (Z * Z)) % N
  let S := (Y * Z) % N
  let B1 := (X * Y * S) % N
  let H := (W1 * W1 + 8 * (N - B1 % N)) % N
  let X3 := (2 * H * S) % N
  let Y3 := (W1 * (4 * B1 + (N - H % N)) + 8 * (N - ((Y * Y % N) * (S * S % N)) % N)) % N
  let Z3 := (8 * (S * S % N) * S) % N
  ⟨X3, Y3, Z3⟩

/-- Projective addition of `P` and `Q` on `Y^2 = X^3 + A*X + B` modulo `N`. -/
@[expose]
def swAdd (N : ℕ) (P Q : ProjPoint) : ProjPoint :=
  let X1 := P.x; let Y1 := P.y; let Z1 := P.z
  let X2 := Q.x; let Y2 := Q.y; let Z2 := Q.z
  let U1 := (X1 * Z2) % N
  let U2 := (X2 * Z1) % N
  let S1 := (Y1 * Z2) % N
  let S2 := (Y2 * Z1) % N
  let H := (U2 + (N - U1 % N)) % N
  let R := (S2 + (N - S1 % N)) % N
  let W0 := (Z1 * Z2) % N
  let H2 := (H * H) % N
  let H3 := (H2 * H) % N
  let UH2 := (U1 * H2) % N
  let Asum := (R * R % N * W0 + (N - H3 % N) + 2 * (N - UH2 % N)) % N
  let X3 := (H * Asum) % N
  let Y3 := (R * (UH2 + (N - Asum % N)) + (N - (S1 * H3) % N)) % N
  let Z3 := (H3 * W0) % N
  ⟨X3, Y3, Z3⟩

/-- Folds double-and-add along a `BitTree` starting from accumulator `acc`, forcing reduction
of coordinates modulo `N` at every internal node. -/
@[expose]
def BitTree.swFold (N A : ℕ) (P acc : ProjPoint) : BitTree → ProjPoint
  | .leaf false => swDbl N A acc
  | .leaf true => swAdd N (swDbl N A acc) P
  | .node l r =>
    let mid := l.swFold N A P acc
    if mid.x < N && mid.y < N && mid.z < N then r.swFold N A P mid else r.swFold N A P mid

/-- Computes `t.val • P` on the short Weierstrass curve `Y^2 = X^3 + A*X + B` modulo `N`. -/
@[expose]
def PosTree.swMul (N A : ℕ) (P : ProjPoint) : PosTree → ProjPoint
  | .one => P
  | .bits t => t.swFold N A P P

@[simp]
theorem PosTree.swMul_one (N A : ℕ) (P : ProjPoint) : PosTree.one.swMul N A P = P := rfl

private lemma ring_natCast_mod_of_eq_zero {R : Type*} [Ring R] {N : ℕ} (hN0 : (N : R) = 0)
    (a : ℕ) : ((a % N : ℕ) : R) = (a : R) := by
  have hdiv := Nat.div_add_mod a N
  have heq : (a : R) = ((N * (a / N) + a % N : ℕ) : R) := congrArg Nat.cast hdiv.symm
  rw [heq]
  simp only [Nat.cast_add, Nat.cast_mul, hN0, zero_mul, zero_add]

private lemma ring_natCast_sub_mod_of_eq_zero {R : Type*} [Ring R] {N : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) (a : ℕ) : ((N - a % N : ℕ) : R) = -(a : R) := by
  have hle : a % N ≤ N := (Nat.mod_lt a hN).le
  rw [Nat.cast_sub hle, ring_natCast_mod_of_eq_zero hN0 a, hN0, zero_sub]

private lemma swDbl_cast_eq {R : Type*} [CommRing R] {N A : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) (P : ProjPoint) :
    ((swDbl N A P).x : R) = (swDblR (A : R) P.x P.y P.z).1 ∧
    ((swDbl N A P).y : R) = (swDblR (A : R) P.x P.y P.z).2.1 ∧
    ((swDbl N A P).z : R) = (swDblR (A : R) P.x P.y P.z).2.2 := by
  dsimp only [swDbl, swDblR]
  simp only [ring_natCast_mod_of_eq_zero hN0, ring_natCast_sub_mod_of_eq_zero hN hN0,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma swAdd_cast_eq {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) (P Q : ProjPoint) :
    ((swAdd N P Q).x : R) = (swAddR (P.x : R) P.y P.z Q.x Q.y Q.z).1 ∧
    ((swAdd N P Q).y : R) = (swAddR (P.x : R) P.y P.z Q.x Q.y Q.z).2.1 ∧
    ((swAdd N P Q).z : R) = (swAddR (P.x : R) P.y P.z Q.x Q.y Q.z).2.2 := by
  dsimp only [swAdd, swAddR]
  simp only [ring_natCast_mod_of_eq_zero hN0, ring_natCast_sub_mod_of_eq_zero hN hN0,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private def ProjPoint.IsZeroIn (R : Type*) [CommRing R] (P : ProjPoint) : Prop :=
  (P.x : R) = 0 ∧ (P.y : R) = 0 ∧ (P.z : R) = 0

private lemma swDbl_isZeroIn {R : Type*} [CommRing R] {N A : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) {P : ProjPoint} (hP : P.IsZeroIn R) : (swDbl N A P).IsZeroIn R := by
  obtain ⟨hx, hy, hz⟩ := hP
  obtain ⟨h1, h2, h3⟩ := swDbl_cast_eq (R := R) (A := A) hN hN0 P
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [h1, h2, h3, swDblR, hx, hy, hz] <;> ring

private lemma swAdd_isZeroIn_left {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) {P Q : ProjPoint} (hP : P.IsZeroIn R) : (swAdd N P Q).IsZeroIn R := by
  obtain ⟨hx, hy, hz⟩ := hP
  obtain ⟨h1, h2, h3⟩ := swAdd_cast_eq (R := R) hN hN0 P Q
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [h1, h2, h3, swAddR, hx, hy, hz] <;> ring

private lemma BitTree.swFold_isZeroIn {R : Type*} [CommRing R] {N A : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) (P : ProjPoint) :
    ∀ (t : BitTree) (acc : ProjPoint), acc.IsZeroIn R → (t.swFold N A P acc).IsZeroIn R
  | .leaf false, acc, hacc => swDbl_isZeroIn hN hN0 hacc
  | .leaf true, acc, hacc => swAdd_isZeroIn_left hN hN0 (swDbl_isZeroIn hN hN0 hacc)
  | .node l r, acc, hacc => by
    simp only [BitTree.swFold, ite_self]
    exact BitTree.swFold_isZeroIn hN hN0 P r _ (BitTree.swFold_isZeroIn hN hN0 P l acc hacc)

private lemma swFold_sound_field {F : Type*} [Field F] [DecidableEq F] {N A_nat : ℕ}
    (hN : 0 < N) (hN0 : (N : F) = 0) {B : F} (h2 : (2 : F) ≠ 0)
    [hEll : (swCurve (A_nat : F) B).IsElliptic]
    {P : ProjPoint} (hPv : ValidTriple (A_nat : F) B P.x P.y P.z)
    (t : BitTree) :
    ∀ (acc : ProjPoint) (k : ℕ),
      ValidTriple (A_nat : F) B acc.x acc.y acc.z →
      swToAffine (swCurve (A_nat : F) B) acc.x acc.y acc.z =
        k • swToAffine (swCurve (A_nat : F) B) P.x P.y P.z →
      ¬ (t.swFold N A_nat P acc).IsZeroIn F →
      ValidTriple (A_nat : F) B
          (t.swFold N A_nat P acc).x (t.swFold N A_nat P acc).y (t.swFold N A_nat P acc).z ∧
        swToAffine (swCurve (A_nat : F) B)
            (t.swFold N A_nat P acc).x (t.swFold N A_nat P acc).y
            (t.swFold N A_nat P acc).z =
          t.foldVal k • swToAffine (swCurve (A_nat : F) B) P.x P.y P.z := by
  induction t with
  | leaf b =>
    intro acc k hacc_v hacc_pt hnz
    cases b
    · have hc := swDbl_cast_eq (R := F) (A := A_nat) hN hN0 acc
      have hnzF : swDblR (A_nat : F) acc.x acc.y acc.z ≠ (0, 0, 0) := by
        intro h0
        apply hnz
        refine ⟨?_, ?_, ?_⟩
        · simp only [BitTree.swFold, hc.1, h0]
        · simp only [BitTree.swFold, hc.2.1, h0]
        · simp only [BitTree.swFold, hc.2.2, h0]
      obtain ⟨hvD, hptD⟩ := swDblR_sound h2 hacc_v hnzF
      simp only [BitTree.swFold, BitTree.foldVal_leaf_false]
      refine ⟨?_, ?_⟩
      · rwa [hc.1, hc.2.1, hc.2.2]
      · rw [hc.1, hc.2.1, hc.2.2, hptD, hacc_pt, ← two_smul ℕ, smul_smul]
    · set D := swDbl N A_nat acc
      have hDnz : ¬ D.IsZeroIn F := fun hz ↦ hnz (swAdd_isZeroIn_left hN hN0 hz)
      have hcD := swDbl_cast_eq (R := F) (A := A_nat) hN hN0 acc
      have hnzDF : swDblR (A_nat : F) acc.x acc.y acc.z ≠ (0, 0, 0) := by
        intro h0
        apply hDnz
        refine ⟨by rw [hcD.1, h0], by rw [hcD.2.1, h0], by rw [hcD.2.2, h0]⟩
      obtain ⟨hvD, hptD⟩ := swDblR_sound h2 hacc_v hnzDF
      have hvD' : ValidTriple (A_nat : F) B D.x D.y D.z := by
        rwa [hcD.1, hcD.2.1, hcD.2.2]
      have hcA := swAdd_cast_eq (R := F) hN hN0 D P
      have hnzAF : swAddR (D.x : F) D.y D.z P.x P.y P.z ≠ (0, 0, 0) := by
        intro h0
        apply hnz
        refine ⟨?_, ?_, ?_⟩
        · simp only [BitTree.swFold]; rw [hcA.1, h0]
        · simp only [BitTree.swFold]; rw [hcA.2.1, h0]
        · simp only [BitTree.swFold]; rw [hcA.2.2, h0]
      obtain ⟨hvA, hptA⟩ := swAddR_sound hvD' hPv hnzAF
      simp only [BitTree.swFold, BitTree.foldVal_leaf_true]
      refine ⟨?_, ?_⟩
      · rwa [hcA.1, hcA.2.1, hcA.2.2]
      · rw [hcA.1, hcA.2.1, hcA.2.2, hptA, hcD.1, hcD.2.1, hcD.2.2, hptD, hacc_pt, add_smul,
          one_smul, ← two_smul ℕ, smul_smul]
  | node l r ihl ihr =>
    intro acc k hacc_v hacc_pt hnz
    simp only [BitTree.swFold, ite_self] at hnz ⊢
    set mid := l.swFold N A_nat P acc
    have hmid_nz : ¬ mid.IsZeroIn F := fun hz ↦ hnz (BitTree.swFold_isZeroIn hN hN0 P r mid hz)
    obtain ⟨hv_mid, hpt_mid⟩ := ihl acc k hacc_v hacc_pt hmid_nz
    exact ihr mid (l.foldVal k) hv_mid hpt_mid hnz

private theorem swMul_sound_field {F : Type*} [Field F] [DecidableEq F] {N A_nat : ℕ}
    (hN : 0 < N) (hN0 : (N : F) = 0) {B : F} (h2 : (2 : F) ≠ 0)
    [hEll : (swCurve (A_nat : F) B).IsElliptic]
    {P : ProjPoint} (hPv : ValidTriple (A_nat : F) B P.x P.y P.z)
    (t : PosTree) (hnz : ¬ (t.swMul N A_nat P).IsZeroIn F) :
    ValidTriple (A_nat : F) B
        (t.swMul N A_nat P).x (t.swMul N A_nat P).y (t.swMul N A_nat P).z ∧
      swToAffine (swCurve (A_nat : F) B)
          (t.swMul N A_nat P).x (t.swMul N A_nat P).y (t.swMul N A_nat P).z =
        t.val • swToAffine (swCurve (A_nat : F) B) P.x P.y P.z := by
  cases t with
  | one =>
    exact ⟨hPv, by simp only [PosTree.swMul_one, PosTree.val_one, one_smul]⟩
  | bits bt =>
    rw [PosTree.val_bits]
    exact swFold_sound_field hN hN0 h2 hPv bt P 1 hPv (one_smul ℕ _).symm hnz

/-! ### ECPP step certificate, chained verifier, and soundness -/

/-- Single Goldwasser–Kilian ECPP primality step certificate, asserting `N.Prime` modulo
primality of `q`, using short Weierstrass curve `Y^2 = X^3 + A*X + B` over `ZMod N` (`A B : ℕ`),
base point `(x0, y0, 1)`, cofactor tree `tc`, prime-order tree `tq`, modular inverses
`invΔ`, `invQz`, `invRy` certifying coprimality modulo `N`, and Hasse bound parameter `r`
satisfying `N < r ^ 4` and `(r + 1) ^ 2 ≤ q`. -/
@[ext]
structure EcppStep : Type where
  /-- Candidate prime at this step. -/
  N : ℕ
  /-- Short Weierstrass `A` coefficient (`a₄`), normalized modulo `N`. -/
  A : ℕ
  /-- Short Weierstrass `B` coefficient (`a₆`), normalized modulo `N`. -/
  B : ℕ
  /-- Affine `x`-coordinate of the witness point `P`. -/
  x0 : ℕ
  /-- Affine `y`-coordinate of the witness point `P`. -/
  y0 : ℕ
  /-- Balanced scalar tree for cofactor `c`. -/
  tc : PosTree
  /-- Balanced scalar tree for candidate prime `q`. -/
  tq : PosTree
  /-- Next candidate prime `q`. -/
  q : ℕ
  /-- Quartic bound parameter `r` satisfying `N < r ^ 4` and `(r + 1) ^ 2 ≤ q`. -/
  r : ℕ
  /-- Witness inverse of `4 * A ^ 3 + 27 * B ^ 2` modulo `N`. -/
  invΔ : ℕ
  /-- Witness inverse of `Q.z` modulo `N` for `Q = [c]P`. -/
  invQz : ℕ
  /-- Witness inverse of `R.y` modulo `N` for `R = [q]Q`. -/
  invRy : ℕ
  deriving DecidableEq, Repr

/-- Pure-`Nat` executable boolean verifier for a single `EcppStep`. -/
@[expose]
def EcppStep.check (s : EcppStep) : Bool :=
  let disc : ℕ := 4 * s.A ^ 3 + 27 * s.B ^ 2
  let eqOk : Bool :=
    (s.y0 ^ 2) % s.N == (s.x0 ^ 3 + s.A * s.x0 + s.B) % s.N
  let P0 : ProjPoint := ⟨s.x0 % s.N, s.y0 % s.N, 1⟩
  let Q := s.tc.swMul s.N s.A P0
  let R := s.tq.swMul s.N s.A Q
  decide (1 < s.N) &&
    (s.N % 2 == 1) && (s.N % 3 != 0) &&
    ((s.invΔ * disc) % s.N == 1) &&
    decide (s.N < s.r ^ 4) &&
    decide ((s.r + 1) ^ 2 ≤ s.q) &&
    (s.tq.val == s.q) &&
    eqOk &&
    ((s.invQz * Q.z) % s.N == 1) &&
    (R.x % s.N == 0) &&
    (R.z % s.N == 0) &&
    ((s.invRy * R.y) % s.N == 1)

private lemma field_ne_zero_of_mul_mod_eq_one {F : Type*} [Field F] {N u a : ℕ}
    (hN0 : (N : F) = 0) (hmul : (u * a) % N = 1) : (a : F) ≠ 0 := by
  intro h0
  have hdiv := Nat.div_add_mod (u * a) N
  rw [hmul] at hdiv
  have hcast : ((u * a : ℕ) : F) = ((N * (u * a / N) + 1 : ℕ) : F) :=
    congrArg Nat.cast hdiv.symm
  simp only [Nat.cast_mul, h0, mul_zero, Nat.cast_add, hN0, zero_mul, zero_add, Nat.cast_one]
    at hcast
  exact zero_ne_one hcast

private lemma card_point_ge_of_ecppStep {F : Type*} [Field F] [Finite F]
    {s : EcppStep} (hq : s.q.Prime) (hN1 : 1 < s.N) (hN0 : (s.N : F) = 0) (h2 : (2 : F) ≠ 0)
    [hEll : (swCurve (s.A : F) (s.B : F)).IsElliptic]
    (htq_val : s.tq.val = s.q)
    (heq0 : s.y0 ^ 2 % s.N = (s.x0 ^ 3 + s.A * s.x0 + s.B) % s.N)
    (hQz : (s.invQz * (s.tc.swMul s.N s.A ⟨s.x0 % s.N, s.y0 % s.N, 1⟩).z) % s.N = 1)
    (hRz : (s.tq.swMul s.N s.A
      (s.tc.swMul s.N s.A ⟨s.x0 % s.N, s.y0 % s.N, 1⟩)).z % s.N = 0)
    (hRy : (s.invRy * (s.tq.swMul s.N s.A
      (s.tc.swMul s.N s.A ⟨s.x0 % s.N, s.y0 % s.N, 1⟩)).y) % s.N = 1) :
    s.q ≤ Nat.card (swCurve (s.A : F) (s.B : F)).toAffine.Point := by
  classical
  have : Fact s.q.Prime := ⟨hq⟩
  have hNpos : 0 < s.N := by omega
  set P0 : ProjPoint := ⟨s.x0 % s.N, s.y0 % s.N, 1⟩
  have hP0_eq :
      (P0.y : F) ^ 2 * P0.z = (P0.x : F) ^ 3 +
        (s.A : F) * P0.x * (P0.z : F) ^ 2 + (s.B : F) * (P0.z : F) ^ 3 := by
    simp only [P0, ring_natCast_mod_of_eq_zero hN0, Nat.cast_one, mul_one, one_pow]
    have hcast : ((s.y0 ^ 2 % s.N : ℕ) : F) =
        (((s.x0 ^ 3 + s.A * s.x0 + s.B) % s.N : ℕ) : F) := congrArg Nat.cast heq0
    simp only [ring_natCast_mod_of_eq_zero hN0, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcast
    exact hcast
  have hP0_v : ValidTriple (s.A : F) (s.B : F) P0.x P0.y P0.z :=
    ⟨hP0_eq, fun ⟨_, _, hz⟩ ↦ by simp [P0] at hz⟩
  set Q := s.tc.swMul s.N s.A P0
  have hQz_ne : (Q.z : F) ≠ 0 := field_ne_zero_of_mul_mod_eq_one hN0 hQz
  have hQ_nz : ¬ Q.IsZeroIn F := fun ⟨_, _, hz⟩ ↦ hQz_ne hz
  obtain ⟨hQv, _⟩ := swMul_sound_field hNpos hN0 h2 hP0_v s.tc hQ_nz
  set W := swCurve (s.A : F) (s.B : F)
  set Qpt := swToAffine W Q.x Q.y Q.z
  have hQpt_ne : Qpt ≠ 0 := by
    dsimp only [Qpt]
    rw [swToAffine_of_Z_ne_zero hQz_ne hQv]
    exact Affine.Point.some_ne_zero _
  set R := s.tq.swMul s.N s.A Q
  have hRy_ne : (R.y : F) ≠ 0 := field_ne_zero_of_mul_mod_eq_one hN0 hRy
  have hR_nz : ¬ R.IsZeroIn F := fun ⟨_, hy, _⟩ ↦ hRy_ne hy
  obtain ⟨_, hR_pt⟩ := swMul_sound_field hNpos hN0 h2 hQv s.tq hR_nz
  have hRz0 : (R.z : F) = 0 := by
    rw [← ring_natCast_mod_of_eq_zero hN0 R.z, hRz, Nat.cast_zero]
  have hqQ_eq0 : s.q • Qpt = 0 := by
    rw [← htq_val, ← hR_pt, show (R.z : F) = 0 from hRz0, swToAffine_of_Z_eq_zero]
  have hord : addOrderOf Qpt = s.q := addOrderOf_eq_prime hqQ_eq0 hQpt_ne
  have hq_dvd_card : s.q ∣ Nat.card W.toAffine.Point := hord ▸ addOrderOf_dvd_natCard Qpt
  have hpos : 0 < Nat.card W.toAffine.Point := by
    rw [Nat.card_congr W.toAffine.pointEquiv]
    change 0 < Nat.card (Option {xy : F × F // W.toAffine.Equation xy.1 xy.2})
    rw [Finite.card_option]
    exact Nat.succ_pos _
  exact Nat.le_of_dvd hpos hq_dvd_card

private lemma prime_of_ecpp_hasse_core {N A B q r invΔ : ℕ} (hN1 : 1 < N) (hN2 : N % 2 = 1)
    (hinvΔ : (invΔ * (4 * A ^ 3 + 27 * B ^ 2)) % N = 1) (hr4 : N < r ^ 4) (hrq : (r + 1) ^ 2 ≤ q)
    (hcard_fn : ∀ (p : ℕ) [Fact p.Prime], (N : ZMod p) = 0 → (2 : ZMod p) ≠ 0 →
      [(swCurve (A : ZMod p) (B : ZMod p)).IsElliptic] →
      q ≤ Nat.card (swCurve (A : ZMod p) (B : ZMod p)).toAffine.Point) :
    N.Prime := by
  have hNpos : 0 < N := by omega
  by_contra hnp
  set p := N.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hp_dvd
  have hp_sq : p ^ 2 ≤ N := by simpa [sq] using Nat.minFac_sq_le_self hNpos hnp
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hp2 : p = 2 := ((Nat.prime_two.dvd_iff_eq hp_prime.ne_one).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).symm
    have : 2 ∣ N := hp2 ▸ hp_dvd; omega
  have hΔ : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using field_ne_zero_of_mul_mod_eq_one hN0 hinvΔ
  have : (swCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    swCurve_isElliptic_of_ne_zero h2 hΔ
  have hq_le_card := hcard_fn p hN0 h2
  set W := swCurve (A : ZMod p) (B : ZMod p)
  have hhasse := WeierstrassCurve.hasse_bound W
  rw [show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card, ZMod.card p]] at hhasse
  have hp_lt_r2 : p < r ^ 2 := by
    by_contra hge; have := not_lt.mp hge; have : r ^ 4 ≤ p ^ 2 := by nlinarith
    omega
  have hsq_gt : 4 * (p : ℤ) < ((Nat.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1)) ^ 2 := by
    set M : ℤ := (Nat.card W.toAffine.Point : ℤ)
    have hM_ge : ((r : ℤ) + 1) ^ 2 ≤ M := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        Int.ofNat_le.mpr (le_trans hrq hq_le_card)
    have hp_lt_Z : (p : ℤ) < (r : ℤ) ^ 2 := by exact_mod_cast hp_lt_r2
    have hdiff_ge : 2 * (r : ℤ) + 1 ≤ M - ((p : ℤ) + 1) := by nlinarith [hM_ge, hp_lt_Z]
    have hr_nonneg : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    nlinarith [hdiff_ge, hp_lt_Z, hr_nonneg,
      mul_nonneg (by linarith : 0 ≤ M - ((p : ℤ) + 1) - (2 * (r : ℤ) + 1))
        (by linarith : 0 ≤ M - ((p : ℤ) + 1) + (2 * (r : ℤ) + 1))]
  omega

/-- Single-step ECPP soundness theorem: if `s.check = true` and `s.q.Prime`, then `s.N.Prime`. -/
theorem prime_of_ecppStep {s : EcppStep} (hq : s.q.Prime) (hchk : s.check = true) :
    s.N.Prime := by
  dsimp only [EcppStep.check] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, _⟩, hinvΔ⟩, hr4⟩, hrq⟩, htq_val⟩, heq0⟩, hQz⟩, _⟩, hRz⟩, hRy⟩
  exact prime_of_ecpp_hasse_core hN1 hN2 hinvΔ hr4 hrq fun p _ hN0 h2 _ ↦
    card_point_ge_of_ecppStep (F := ZMod p) hq hN1 hN0 h2 htq_val heq0 hQz hRz hRy

/-- Executable boolean verifier checking an ECPP certificate chain starting from `N`, verifying
`s.N == N` and `s.check = true` at each step down to `qBase`. -/
@[expose]
def ecppChainCheck (N : ℕ) : List EcppStep → ℕ → Bool
  | [], qBase => N == qBase
  | s :: rest, qBase => (s.N == N) && s.check && ecppChainCheck s.q rest qBase

@[simp]
theorem ecppChainCheck_nil (N qBase : ℕ) : ecppChainCheck N [] qBase = (N == qBase) := rfl

@[simp]
theorem ecppChainCheck_cons (N qBase : ℕ) (s : EcppStep) (rest : List EcppStep) :
    ecppChainCheck N (s :: rest) qBase =
      ((s.N == N) && s.check && ecppChainCheck s.q rest qBase) := rfl

/-- Chained ECPP soundness theorem: if `qBase.Prime` and `ecppChainCheck N steps qBase = true`,
then `N.Prime`. -/
theorem prime_of_ecppChain :
    ∀ {N : ℕ} (steps : List EcppStep) {qBase : ℕ},
      qBase.Prime → ecppChainCheck N steps qBase = true → N.Prime
  | N, [], qBase, hq, hchk => by
    simp only [ecppChainCheck_nil, beq_iff_eq] at hchk
    exact hchk ▸ hq
  | N, s :: rest, qBase, hq, hchk => by
    simp only [ecppChainCheck_cons, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, hs⟩, hrest⟩
    exact prime_of_ecppStep (prime_of_ecppChain rest hq hrest) hs

/-! ### Checkpointed Chunked ECPP Verifier for Multi-Hundred-Bit Moduli -/

/-- Folds scalar bit-chunks `(bt, nextPt)` over accumulator `acc` in logarithmic depth via
`bt.valPair`, forcing integer normalization at each chunk step. -/
@[expose]
def foldChunksVal : ℕ → List (BitTree × ProjPoint) → ℕ
  | acc, [] => acc
  | acc, (bt, _) :: rest =>
    let p := bt.valPair
    let next := acc * p.1 + p.2
    if 0 < next then foldChunksVal next rest else foldChunksVal next rest

@[simp]
theorem foldChunksVal_nil (acc : ℕ) : foldChunksVal acc [] = acc := rfl

@[simp]
theorem foldChunksVal_cons (acc : ℕ) (bt : BitTree) (pt : ProjPoint)
    (rest : List (BitTree × ProjPoint)) :
    foldChunksVal acc ((bt, pt) :: rest) = foldChunksVal (bt.foldVal acc) rest := by
  simp only [foldChunksVal, ite_self, BitTree.foldVal_eq_valPair]

/-- Verifies a sequence of scalar-multiplication chunks `(bt, nextPt)` starting from accumulator
`acc` with fixed base point `P`, comparing each chunk output to the literal checkpoint `nextPt` so
call-by-name kernel reduction never re-evaluates earlier chunks. -/
@[expose]
def checkSwChunks (N A : ℕ) (P : ProjPoint) :
    ProjPoint → List (BitTree × ProjPoint) → ProjPoint → Bool
  | acc, [], finalPt => acc == finalPt
  | acc, (bt, nextPt) :: rest, finalPt =>
    (bt.swFold N A P acc == nextPt) && checkSwChunks N A P nextPt rest finalPt

@[simp]
theorem checkSwChunks_nil (N A : ℕ) (P acc finalPt : ProjPoint) :
    checkSwChunks N A P acc [] finalPt = (acc == finalPt) := rfl

@[simp]
theorem checkSwChunks_cons (N A : ℕ) (P acc nextPt finalPt : ProjPoint) (bt : BitTree)
    (rest : List (BitTree × ProjPoint)) :
    checkSwChunks N A P acc ((bt, nextPt) :: rest) finalPt =
      ((bt.swFold N A P acc == nextPt) && checkSwChunks N A P nextPt rest finalPt) := rfl

private lemma checkSwChunks_isZeroIn {R : Type*} [CommRing R] {N A : ℕ} (hN : 0 < N)
    (hN0 : (N : R) = 0) (P : ProjPoint) :
    ∀ (chunks : List (BitTree × ProjPoint)) (acc finalPt : ProjPoint),
      checkSwChunks N A P acc chunks finalPt = true →
      acc.IsZeroIn R → finalPt.IsZeroIn R
  | [], acc, finalPt, hchk, hacc => by
    simp only [checkSwChunks_nil, beq_iff_eq] at hchk
    exact hchk ▸ hacc
  | (bt, nextPt) :: rest, acc, finalPt, hchk, hacc => by
    simp only [checkSwChunks_cons, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, hrest⟩
    exact checkSwChunks_isZeroIn hN hN0 P rest _ finalPt hrest
      (BitTree.swFold_isZeroIn hN hN0 P bt acc hacc)

private lemma checkSwChunks_sound_field {F : Type*} [Field F] [DecidableEq F] {N A_nat : ℕ}
    (hN : 0 < N) (hN0 : (N : F) = 0) {B : F} (h2 : (2 : F) ≠ 0)
    [hEll : (swCurve (A_nat : F) B).IsElliptic]
    {P : ProjPoint} (hPv : ValidTriple (A_nat : F) B P.x P.y P.z) :
    ∀ (chunks : List (BitTree × ProjPoint)) (acc finalPt : ProjPoint) (k : ℕ),
      checkSwChunks N A_nat P acc chunks finalPt = true →
      ValidTriple (A_nat : F) B acc.x acc.y acc.z →
      swToAffine (swCurve (A_nat : F) B) acc.x acc.y acc.z =
        k • swToAffine (swCurve (A_nat : F) B) P.x P.y P.z →
      ¬ finalPt.IsZeroIn F →
      ValidTriple (A_nat : F) B finalPt.x finalPt.y finalPt.z ∧
        swToAffine (swCurve (A_nat : F) B) finalPt.x finalPt.y finalPt.z =
          foldChunksVal k chunks • swToAffine (swCurve (A_nat : F) B) P.x P.y P.z
  | [], acc, finalPt, k, hchk, hv, hpt, _ => by
    simp only [checkSwChunks_nil, beq_iff_eq] at hchk
    subst hchk
    exact ⟨hv, hpt⟩
  | (bt, nextPt) :: rest, acc, finalPt, k, hchk, hv, hpt, hnz => by
    simp only [checkSwChunks_cons, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hbt, hrest⟩
    have hnext_nz : ¬ nextPt.IsZeroIn F :=
      fun hz ↦ hnz (checkSwChunks_isZeroIn hN hN0 P rest nextPt finalPt hrest hz)
    have hfold_nz : ¬ (bt.swFold N A_nat P acc).IsZeroIn F := hbt ▸ hnext_nz
    obtain ⟨hv_next, hpt_next⟩ := swFold_sound_field hN hN0 h2 hPv bt acc k hv hpt hfold_nz
    rw [hbt] at hv_next hpt_next
    rw [foldChunksVal_cons]
    exact checkSwChunks_sound_field hN hN0 h2 hPv rest nextPt finalPt (bt.foldVal k) hrest
      hv_next hpt_next hnz

/-- Checkpointed Goldwasser–Kilian ECPP step certificate storing literal intermediate projective
points `Q = [c]P0`, `R = [q]Q`, and short bit-tree chunks `cChunks`, `qChunks` so kernel `rfl`
verification avoids lazy re-evaluation at 300+-bit cryptographic moduli. -/
@[ext]
structure EcppChunkedStep : Type where
  /-- Candidate prime `N`, curve coefficients `A, B`, and witness coordinates `x0, y0`. -/
  (N A B x0 y0 : ℕ)
  /-- Literal projective checkpoints `Q = [c]P0` and `R = [q]Q`. -/
  (Q R : ProjPoint)
  /-- Chunked scalar-multiplication steps for `c` and `q`. -/
  (cChunks qChunks : List (BitTree × ProjPoint))
  /-- Next prime `q`, Hasse bound `r`, and modular inverses `invΔ, invQz, invRy`. -/
  (q r invΔ invQz invRy : ℕ)
  deriving DecidableEq, Repr

/-- Pure-`Nat` executable boolean verifier for a single `EcppChunkedStep`. -/
@[expose]
def EcppChunkedStep.check (s : EcppChunkedStep) : Bool :=
  let disc : ℕ := 4 * s.A ^ 3 + 27 * s.B ^ 2
  let eqOk : Bool := (s.y0 ^ 2) % s.N == (s.x0 ^ 3 + s.A * s.x0 + s.B) % s.N
  let P0 : ProjPoint := ⟨s.x0 % s.N, s.y0 % s.N, 1⟩
  decide (1 < s.N) && (s.N % 2 == 1) && (s.N % 3 != 0) && ((s.invΔ * disc) % s.N == 1) &&
    decide (s.N < s.r ^ 4) && decide ((s.r + 1) ^ 2 ≤ s.q) &&
    (foldChunksVal 1 s.qChunks == s.q) && eqOk &&
    checkSwChunks s.N s.A P0 P0 s.cChunks s.Q && ((s.invQz * s.Q.z) % s.N == 1) &&
    checkSwChunks s.N s.A s.Q s.Q s.qChunks s.R &&
    (s.R.x % s.N == 0) && (s.R.z % s.N == 0) && ((s.invRy * s.R.y) % s.N == 1)

/-- Soundness of `EcppChunkedStep`: if `s.check = true` and `s.q.Prime`, then `s.N.Prime`. -/
theorem prime_of_ecppChunkedStep {s : EcppChunkedStep} (hq : s.q.Prime)
    (hchk : s.check = true) : s.N.Prime := by
  dsimp only [EcppChunkedStep.check] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, _⟩, hinvΔ⟩, hr4⟩, hrq⟩, hq_val⟩, heq0⟩, hc_chk⟩, hQz⟩, hq_chk⟩, _⟩,
      hRz⟩, hRy⟩
  refine prime_of_ecpp_hasse_core hN1 hN2 hinvΔ hr4 hrq fun p _ hN0 h2 _ ↦ ?_
  classical
  have : Fact s.q.Prime := ⟨hq⟩
  have hNpos : 0 < s.N := by omega
  set P0 : ProjPoint := ⟨s.x0 % s.N, s.y0 % s.N, 1⟩
  have hP0_eq :
      (P0.y : ZMod p) ^ 2 * P0.z = (P0.x : ZMod p) ^ 3 +
        (s.A : ZMod p) * P0.x * (P0.z : ZMod p) ^ 2 + (s.B : ZMod p) * (P0.z : ZMod p) ^ 3 := by
    simp only [P0, ring_natCast_mod_of_eq_zero hN0, Nat.cast_one, mul_one, one_pow]
    have hcast : ((s.y0 ^ 2 % s.N : ℕ) : ZMod p) =
        (((s.x0 ^ 3 + s.A * s.x0 + s.B) % s.N : ℕ) : ZMod p) := congrArg Nat.cast heq0
    simpa only [ring_natCast_mod_of_eq_zero hN0, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      using hcast
  have hP0_v : ValidTriple (s.A : ZMod p) (s.B : ZMod p) P0.x P0.y P0.z :=
    ⟨hP0_eq, fun ⟨_, _, hz⟩ ↦ by simp [P0] at hz⟩
  have hQz_ne : (s.Q.z : ZMod p) ≠ 0 := field_ne_zero_of_mul_mod_eq_one hN0 hQz
  have hQ_nz : ¬ s.Q.IsZeroIn (ZMod p) := fun ⟨_, _, hz⟩ ↦ hQz_ne hz
  obtain ⟨hQv, _⟩ := checkSwChunks_sound_field hNpos hN0 h2 hP0_v s.cChunks P0 s.Q 1 hc_chk
    hP0_v (one_smul ℕ _).symm hQ_nz
  set W := swCurve (s.A : ZMod p) (s.B : ZMod p)
  set Qpt := swToAffine W s.Q.x s.Q.y s.Q.z
  have hQpt_ne : Qpt ≠ 0 := by
    dsimp only [Qpt]
    rw [swToAffine_of_Z_ne_zero hQz_ne hQv]
    exact Affine.Point.some_ne_zero _
  have hRy_ne : (s.R.y : ZMod p) ≠ 0 := field_ne_zero_of_mul_mod_eq_one hN0 hRy
  have hR_nz : ¬ s.R.IsZeroIn (ZMod p) := fun ⟨_, hy, _⟩ ↦ hRy_ne hy
  obtain ⟨_, hR_pt⟩ := checkSwChunks_sound_field hNpos hN0 h2 hQv s.qChunks s.Q s.R 1 hq_chk
    hQv (one_smul ℕ _).symm hR_nz
  have hRz0 : (s.R.z : ZMod p) = 0 := by
    rw [← ring_natCast_mod_of_eq_zero hN0 s.R.z, hRz, Nat.cast_zero]
  have hqQ_eq0 : s.q • Qpt = 0 := by
    rw [← hq_val, ← hR_pt, show (s.R.z : ZMod p) = 0 from hRz0, swToAffine_of_Z_eq_zero]
  have hord : addOrderOf Qpt = s.q := addOrderOf_eq_prime hqQ_eq0 hQpt_ne
  have hq_dvd_card : s.q ∣ Nat.card W.toAffine.Point := hord ▸ addOrderOf_dvd_natCard Qpt
  have hpos : 0 < Nat.card W.toAffine.Point := by
    rw [Nat.card_congr W.toAffine.pointEquiv]
    change 0 < Nat.card (Option {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2})
    rw [Finite.card_option]
    exact Nat.succ_pos _
  exact Nat.le_of_dvd hpos hq_dvd_card

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Positive witness: `2464587001` is certified prime under standard Lean axioms via a two-step
ECPP chain (`2464587001 → 943183 → 1999`). -/
theorem prime_2464587001_ecpp : Nat.Prime 2464587001 :=
  prime_of_ecppChain (qBase := 1999)
    [⟨2464587001, 0, 3, 1, 2, PosTree.ofBits 11 2613, PosTree.ofBits 19 943183, 943183, 223,
       811386667, 1687382731, 239894925⟩,
     ⟨943183, 0, 9, 3, 943177, PosTree.ofBits 8 471, PosTree.ofBits 10 1999, 1999, 32,
       426524, 581463, 801974⟩]
    (prime_of_isSmallPrimeCert rfl) rfl

/-- Sharpness witness: on composite `N = 35 = 5 * 7`, the curve `Y^2 = X^3 + 2`, point `(3, 8)`,
cofactor `c = 1`, and prime `q = 3` satisfy every ECPP condition except `(r + 1) ^ 2 ≤ q`
(`35 < 3 ^ 4`, `4 ^ 2 = 16 > 3`), confirming necessity of the Hasse bound threshold. -/
theorem ecpp_bound_sharpness_35 :
    let P0 : ProjPoint := ⟨3, 8, 1⟩
    let Q := PosTree.one.swMul 35 0 P0
    let R := (PosTree.bits (.leaf true)).swMul 35 0 Q
    Nat.Prime 3 ∧
      35 % 2 = 1 ∧ 35 % 3 ≠ 0 ∧
      Nat.gcd 35 (27 * 4) = 1 ∧
      Nat.gcd Q.z 35 = 1 ∧
      R.x % 35 = 0 ∧ R.z % 35 = 0 ∧ Nat.gcd R.y 35 = 1 ∧
      ¬ Nat.Prime 35 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide⟩

/-- Sharpness witness for `hq : s.q.Prime` in `prime_of_ecppStep`: on composite `N = 35 = 5 * 7`,
the curve `Y^2 = X^3 + 1`, point `(2, 3)`, cofactor `c = 1`, Hasse parameter `r = 3`
(`35 < 3 ^ 4 = 81`), and composite order multiple `q = 18` (`(3 + 1) ^ 2 = 16 ≤ 18`) satisfy
`s.check = true` while `¬ s.q.Prime` and `¬ s.N.Prime`. -/
theorem ecpp_composite_q_sharpness_35 :
    let s : EcppStep := ⟨35, 0, 1, 2, 3, .one, PosTree.ofBits 4 18, 18, 3, 13, 1, 8⟩
    s.check = true ∧ ¬ s.q.Prime ∧ ¬ s.N.Prime :=
  ⟨rfl, by decide, by decide⟩

end PaperLib.NumberTheory.Prime
