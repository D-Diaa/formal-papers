/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal

/-!
# Algebraic Kato Theta Functions, Division-Polynomial Covariance, and Composition Laws

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module establishes
the purely algebraic elliptic-curve foundations of K. Kato's theta function
${}_c \theta_E \in \mathcal{O}(E \setminus E[c])^\times$ (*Astérisque* **295**, 2004, §1.3,
Prop. 1.3) over arbitrary commutative rings:

1. **Homogeneous Scaling of Normalised EDS and Weierstrass Variable-Change Covariance**
   (`normEDS_scale_pow`, `evalEval_variableChange_ψ₂`, `eval_variableChange_preΨ₄`,
   `evalEval_variableChange_ψ`, `evalEval_ψ_map`, `evalEval_ψ_negY_of_odd`):
   proves the scaling identity `normEDS (α³ b) (α⁸ c) (α¹² d) n = α^(|n|² - 1) normEDS b c d n`
   and deduces the exact weight-$(n^2 - 1)$ covariance of every division polynomial $\psi_n$ under
   arbitrary Weierstrass changes of variables $C = (u, r, s, t)$ over any commutative ring $R$.
2. **Universal Division-Polynomial Composition Law**
   (`polyToField_ψ_mul`, `evalEval_ψ_mul`, `evalEval_ψ_mul_point`):
   proves $\psi_{m n}(P) = \psi_m(n \cdot P) \cdot \psi_n(P)^{m^2}$ over `Universal.Field` via
   elliptic-sequence uniqueness, then descends it along `Localization.Away` to arbitrary
   commutative rings and fields.
3. **Kato's Weight-$0$ Algebraic Theta Function**
   (`katoThetaSign`, `katoThetaSignUnit`, `katoTheta`, `katoTheta_def`,
   `coe_katoTheta_mul_evalEval_ψ`, `katoTheta_variableChange`, `katoTheta_map`, `katoTheta_negY`,
   `katoTheta_smoothing_compat`):
   constructs ${}_c \theta_W(x, y) = (-1)^{(c - 1)/2} \Delta^{(c^2 - 1)/12} \psi_c(x, y)^{-1} \in
   R^\times$ for any Weierstrass curve $W / R$ and affine point with $\Delta, \psi_c(x, y) \in
   R^\times$, proving exact weight-$0$ variable-change invariance, base-change functoriality,
   $[-1]$-invariance, and Kato's $(c_1, c_2)$-smoothing compatibility.
4. **Closed `0`-Binder Ground Witnesses and Sharpness**
   (`katoTheta_orderFour_five_eq`, `katoTheta_orderFive_vanishing_sharpness`):
   computes ${}_5 \theta = 289 \in \mathbb{Q}^\times$ on the order-$4$ Tate normal curve
   `tateNormalForm 1 (-1)` ($\Delta = 17$) before and after the variable change `C = (2, 1, 1, 1)`,
   and demonstrates vanishing of $\psi_5(0, 0)$ on the order-$5$ curve `tateNormalForm 0 (-1)`
   ($\Delta = -11$).
-/

public section

noncomputable section

open MvPolynomial Polynomial TauCeti WeierstrassCurve
open scoped Polynomial.Bivariate nonZeroDivisors

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

/-! ### 1. Homogeneous Scaling of Normalised EDS and Variable-Change Covariance of `W.ψ n` -/

section VariableChangeCovariance

private theorem natAbs_sq_sub_one_sum {p q r : ℤ}
    (hpq : p + q ≠ 0) (hpmq : p - q ≠ 0) (hr : r ≠ 0) :
    ((p + q).natAbs ^ 2 - 1) + ((p - q).natAbs ^ 2 - 1) + 2 * (r.natAbs ^ 2 - 1) =
      2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2) - 4 := by
  have h1 : 1 ≤ (p + q).natAbs ^ 2 := by
    have : 1 ≤ (p + q).natAbs := Int.natAbs_pos.mpr hpq
    nlinarith
  have h2 : 1 ≤ (p - q).natAbs ^ 2 := by
    have : 1 ≤ (p - q).natAbs := Int.natAbs_pos.mpr hpmq
    nlinarith
  have h3 : 1 ≤ r.natAbs ^ 2 := by
    have : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr
    nlinarith
  have hsq : ((p + q).natAbs ^ 2 : ℤ) + ((p - q).natAbs ^ 2 : ℤ) =
      2 * ((p.natAbs ^ 2 : ℤ) + (q.natAbs ^ 2 : ℤ)) := by
    simp only [Int.natAbs_sq]
    ring
  have hsq_nat : (p + q).natAbs ^ 2 + (p - q).natAbs ^ 2 = 2 * (p.natAbs ^ 2 + q.natAbs ^ 2) := by
    exact_mod_cast hsq
  omega

private theorem normEDS_scale_pow_mvPoly (n : ℤ) :
    let α : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let b : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let c : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let d : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    normEDS (α ^ 3 * b) (α ^ 8 * c) (α ^ 12 * d) n =
      α ^ (n.natAbs ^ 2 - 1) * normEDS b c d n := by
  intro α b c d
  let W : ℤ → MvPolynomial (Fin 4) ℤ := normEDS (α ^ 3 * b) (α ^ 8 * c) (α ^ 12 * d)
  let V : ℤ → MvPolynomial (Fin 4) ℤ := fun k ↦ α ^ (k.natAbs ^ 2 - 1) * normEDS b c d k
  have hV_seq : IsEllipticSequence V := by
    intro p q r
    simp only [IsEllipticNet.rel, add_zero]
    set E : ℕ := 2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2) - 4
    have hterm : ∀ x y z : ℤ,
        x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 =
          p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2 →
        V (x + y) * V (x - y) * V z * V z =
          α ^ E * (normEDS b c d (x + y) * normEDS b c d (x - y) *
            normEDS b c d z * normEDS b c d z) := by
      intro x y z hxyz
      by_cases hxy : x + y = 0
      · simp [V, hxy]
      by_cases hxmy : x - y = 0
      · simp [V, hxmy]
      by_cases hz : z = 0
      · simp [V, hz]
      have hexp : ((x + y).natAbs ^ 2 - 1) + ((x - y).natAbs ^ 2 - 1) +
          2 * (z.natAbs ^ 2 - 1) = E := by
        rw [natAbs_sq_sub_one_sum hxy hxmy hz, hxyz]
      dsimp only [V]
      rw [← hexp]
      ring
    have h1 := hterm p q r rfl
    have h2 := hterm p r q (by ring)
    have h3 := hterm q r p (by ring)
    rw [h1, h2, h3]
    have hrel := IsEllipticSequence.normEDS b c d p q r
    simp only [IsEllipticNet.rel, add_zero] at hrel
    linear_combination α ^ E * hrel
  have hW_seq : IsEllipticSequence W := IsEllipticSequence.normEDS _ _ _
  have hW1 : W 1 ∈ (MvPolynomial (Fin 4) ℤ)⁰ := by
    simp only [W, normEDS_one]
    exact one_mem _
  have hW2 : W 2 ∈ (MvPolynomial (Fin 4) ℤ)⁰ := by
    simp only [W, normEDS_two]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (pow_ne_zero 3 (MvPolynomial.X_ne_zero 0))
      (MvPolynomial.X_ne_zero 1))
  have hEq : W = V := hW_seq.ext hV_seq hW1 hW2
    (by simp [W, V])
    (by simp [W, V])
    (by simp [W, V])
    (by simp only [W, V, normEDS_four]; norm_num; ring)
  exact congrFun hEq n

/-- **Homogeneous Scaling Law for Normalised Elliptic Divisibility Sequences**: scaling the three
initial seeds `(b, c, d)` by `(α^3, α^8, α^12)` scales the `n`-th term by `α^(|n|^2 - 1)` over any
commutative ring. -/
theorem normEDS_scale_pow {R : Type*} [CommRing R] (α b c d : R) (n : ℤ) :
    normEDS (α ^ 3 * b) (α ^ 8 * c) (α ^ 12 * d) n =
      α ^ (n.natAbs ^ 2 - 1) * normEDS b c d n := by
  have h := congrArg (MvPolynomial.aeval ![α, b, c, d]) (normEDS_scale_pow_mvPoly n)
  simpa only [map_normEDS, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] using h

/-- Transformation of the `2`-division polynomial `ψ₂` under an admissible Weierstrass variable
change `C = (u, r, s, t)`. -/
theorem evalEval_variableChange_ψ₂ {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (C : VariableChange R) (x y : R) :
    ((C • W).ψ₂).evalEval x y =
      C.u⁻¹ ^ 3 * W.ψ₂.evalEval (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  simp only [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, variableChange_a₁,
    variableChange_a₃]
  have hu : (↑C.u⁻¹ : R) * (C.u : R) = 1 := C.u.inv_mul
  linear_combination -(2 * y) * (pow_mul_pow_eq_one 3 hu) -
    (W.a₁ * x + 2 * C.s * x) * ((↑C.u⁻¹ : R) * pow_mul_pow_eq_one 2 hu)

/-- Transformation of the auxiliary `4`-division polynomial `preΨ₄` under an admissible
Weierstrass variable change `C = (u, r, s, t)`. -/
theorem eval_variableChange_preΨ₄ {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (C : VariableChange R) (x : R) :
    ((C • W).preΨ₄).eval x = C.u⁻¹ ^ 12 * W.preΨ₄.eval (C.u ^ 2 * x + C.r) := by
  have hu : (↑C.u⁻¹ : R) * (C.u : R) = 1 := C.u.inv_mul
  have hx : x = (↑C.u⁻¹ : R) ^ 2 * ((C.u : R) ^ 2 * x) := by
    linear_combination -x * pow_mul_pow_eq_one 2 hu
  have hb : W.b₂ * W.b₆ - W.b₄ ^ 2 = 4 * W.b₈ := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  conv_lhs => rw [hx]
  simp only [WeierstrassCurve.preΨ₄, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, variableChange_b₈]
  linear_combination (↑C.u⁻¹ : R) ^ 12 * (2 * (↑C.u : R) ^ 2 * x * C.r + C.r ^ 2) * hb

/-- **Exact Weierstrass Variable-Change Covariance of All Division Polynomials**: over any
commutative ring `R`, for every `W : WeierstrassCurve R`, every `C : VariableChange R`, every
affine point `(x, y)`, and every integer `n : ℤ`, `((C • W).ψ n).evalEval x y` equals
`C.u⁻¹ ^ (|n|^2 - 1)` times `(W.ψ n).evalEval (u² x + r) (u³ y + u² s x + t)`. -/
theorem evalEval_variableChange_ψ {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (C : VariableChange R) (x y : R) (n : ℤ) :
    ((C • W).ψ n).evalEval x y =
      C.u⁻¹ ^ (n.natAbs ^ 2 - 1) *
        (W.ψ n).evalEval (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hmap : ∀ (U : WeierstrassCurve R) (a b : R),
      (U.ψ n).evalEval a b = normEDS (U.ψ₂.evalEval a b) (U.Ψ₃.eval a) (U.preΨ₄.eval a) n := by
    intro U a b
    change Polynomial.evalEvalRingHom a b (U.ψ n) = _
    rw [WeierstrassCurve.ψ, map_normEDS]
    change normEDS (U.ψ₂.evalEval a b) ((Polynomial.C U.Ψ₃).evalEval a b)
      ((Polynomial.C U.preΨ₄).evalEval a b) n = _
    simp only [Polynomial.evalEval_C]
  rw [hmap (C • W) x y, hmap W (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t),
    evalEval_variableChange_ψ₂, eval_variableChange_Ψ₃, eval_variableChange_preΨ₄]
  exact normEDS_scale_pow (↑C.u⁻¹ : R) _ _ _ n

/-- Base-change functoriality for evaluating division polynomials along any ring homomorphism
`φ : R →+* S`. -/
theorem evalEval_ψ_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (φ : R →+* S) (x y : R) (n : ℤ) :
    ((W.map φ).ψ n).evalEval (φ x) (φ y) = φ ((W.ψ n).evalEval x y) := by
  rw [WeierstrassCurve.map_ψ, Polynomial.map_mapRingHom_evalEval]

/-- For odd `n : ℤ` and any point `(x, y)` on `W`, `ψ_n` is invariant under affine negation
`(x, y) ↦ (x, -y - a₁ x - a₃)`. -/
theorem evalEval_ψ_negY_of_odd {R : Type*} [CommRing R] {W : WeierstrassCurve R} {x y : R}
    (hEq : W.toAffine.Equation x y) {n : ℤ} (hodd : ¬Even n) :
    (W.ψ n).evalEval x (W.toAffine.negY x y) = (W.ψ n).evalEval x y := by
  have hneg : W.toAffine.Equation x (W.toAffine.negY x y) := by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq ⊢
    rw [WeierstrassCurve.Affine.negY]
    linear_combination hEq
  rw [evalEval_ψ_eq_evalEval_Ψ W hneg n, evalEval_Ψ_odd W n hodd,
    evalEval_ψ_eq_evalEval_Ψ W hEq n, evalEval_Ψ_odd W n hodd]

end VariableChangeCovariance

/-! ### 2. Universal Division-Polynomial Composition Law `ψ (m * n)` -/

section CompositionLaw

private theorem natAbs_sq_sum_quad (p q r : ℤ) :
    (p + q).natAbs ^ 2 + (p - q).natAbs ^ 2 + 2 * r.natAbs ^ 2 =
      2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2) := by
  have hz : ((p + q).natAbs ^ 2 : ℤ) + ((p - q).natAbs ^ 2 : ℤ) + 2 * (r.natAbs ^ 2 : ℤ) =
      2 * ((p.natAbs ^ 2 : ℤ) + (q.natAbs ^ 2 : ℤ) + (r.natAbs ^ 2 : ℤ)) := by
    simp only [Int.natAbs_sq]
    ring
  exact_mod_cast hz

open scoped WeierstrassCurve.Jacobian in
private theorem smulX_two_mul_and_smulY_two_mul {n : ℤ} (hn : n ≠ 0) :
    let W := Universal.pointedCurve
    let x := Universal.Affine.smulX n
    let y := Universal.Affine.smulY n
    (W.φ 2).evalEval x y / ((W.ψ 2).evalEval x y) ^ 2 = Universal.Affine.smulX (2 * n) ∧
      (W.ω 2).evalEval x y / ((W.ψ 2).evalEval x y) ^ 3 = Universal.Affine.smulY (2 * n) := by
  intro W x y
  obtain ⟨hns, hPn⟩ := Universal.Affine.zsmul_point_eq_smulX_smulY hn
  have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hψ2_val : (W.ψ 2).evalEval x y =
      Universal.polyToField (Universal.curve.ψ (2 * n)) /
        Universal.polyToField (Universal.curve.ψ n) ^ 4 := by
    have hgap := Universal.Affine.smulY_sub_negY hn
    rw [WeierstrassCurve.Affine.negY] at hgap
    rw [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
    linear_combination hgap
  have hψ2_ne : (W.ψ 2).evalEval x y ≠ 0 := by
    rw [hψ2_val]
    exact div_ne_zero (Universal.polyToField_ψ_ne_zero h2n)
      (pow_ne_zero 4 (Universal.polyToField_ψ_ne_zero hn))
  have hjac : (2 : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some x y hns) =
      (2 * n) • Universal.Jacobian.point := by
    rw [← hPn, Universal.Jacobian.point_def]
    change (2 : ℤ) • (Jacobian.Point.toAffineAddEquiv W.toJacobian).symm
        (n • Universal.Affine.point) =
      (2 * n) • (Jacobian.Point.toAffineAddEquiv W.toJacobian).symm Universal.Affine.point
    rw [map_zsmul, ← mul_zsmul]
  have heq_cls := congrArg Jacobian.Point.point hjac
  rw [zsmul_point_eq_smulEval W hns 2, Universal.Jacobian.zsmul_point_eq_smulField] at heq_cls
  obtain ⟨u, hu⟩ := Quotient.exact heq_cls.symm
  dsimp only at hu
  rw [Units.smul_def, Jacobian.smul_fin3] at hu
  have hu0 : (u : Universal.Field) ^ 2 * (W.φ 2).evalEval x y =
      Universal.polyToField (Universal.curve.φ (2 * n)) :=
    congrFun hu 0
  have hu1 : (u : Universal.Field) ^ 3 * (W.ω 2).evalEval x y =
      Universal.polyToField (Universal.curve.ω (2 * n)) :=
    congrFun hu 1
  have hu2 : (u : Universal.Field) * (W.ψ 2).evalEval x y =
      Universal.polyToField (Universal.curve.ψ (2 * n)) :=
    congrFun hu 2
  have hu_ne : (u : Universal.Field) ≠ 0 := u.ne_zero
  constructor
  · rw [Universal.Affine.smulX_def, ← hu0, ← hu2]
    field_simp [hψ2_ne, hu_ne]
  · rw [Universal.Affine.smulY_def, ← hu1, ← hu2]
    field_simp [hψ2_ne, hu_ne]

/-- **Universal Division-Polynomial Composition Law over `Universal.Field`**: for all integers
`m, n : ℤ` with `n ≠ 0`,
`ψ_{m n}(X, Y) = ψ_m(smulX n, smulY n) * ψ_n(X, Y)^(m^2)`. -/
theorem polyToField_ψ_mul (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    Universal.polyToField (Universal.curve.ψ (m * n)) =
      (Universal.pointedCurve.ψ m).evalEval (Universal.Affine.smulX n) (Universal.Affine.smulY n) *
        Universal.polyToField (Universal.curve.ψ n) ^ (m.natAbs ^ 2) := by
  let W := Universal.pointedCurve
  let x := Universal.Affine.smulX n
  let y := Universal.Affine.smulY n
  have hψn_ne : Universal.polyToField (Universal.curve.ψ n) ≠ 0 :=
    Universal.polyToField_ψ_ne_zero hn
  let U : ℤ → Universal.Field := fun k ↦
    Universal.polyToField (Universal.curve.ψ (k * n)) /
      Universal.polyToField (Universal.curve.ψ n) ^ (k.natAbs ^ 2)
  let V : ℤ → Universal.Field := fun k ↦ (W.ψ k).evalEval x y
  have hU_seq : IsEllipticSequence U := by
    intro p q r
    simp only [IsEllipticNet.rel, add_zero]
    set D : Universal.Field :=
      Universal.polyToField (Universal.curve.ψ n) ^
        (2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2))
    have hterm : ∀ a b c : ℤ,
        a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 =
          p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2 →
        U (a + b) * U (a - b) * U c * U c =
          (Universal.polyToField (Universal.curve.ψ ((a + b) * n)) *
            Universal.polyToField (Universal.curve.ψ ((a - b) * n)) *
            Universal.polyToField (Universal.curve.ψ (c * n)) *
            Universal.polyToField (Universal.curve.ψ (c * n))) / D := by
      intro a b c habc
      dsimp only [U, D]
      have hexp : (a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 + 2 * c.natAbs ^ 2 =
          2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2) := by
        rw [natAbs_sq_sum_quad, habc]
      rw [← hexp]
      field_simp [hψn_ne]
      ring
    rw [hterm p q r rfl, hterm p r q (by ring), hterm q r p (by ring)]
    rw [← sub_div, ← add_div, div_eq_zero_iff]
    left
    have hnet := Universal.isEllipticNet_polyToField_ψ (p * n) (q * n) (r * n) 0
    simp only [IsEllipticNet.rel, add_zero] at hnet
    have h1 : (p + q) * n = p * n + q * n := add_mul p q n
    have h2 : (p - q) * n = p * n - q * n := sub_mul p q n
    have h3 : (p + r) * n = p * n + r * n := add_mul p r n
    have h4 : (p - r) * n = p * n - r * n := sub_mul p r n
    have h5 : (q + r) * n = q * n + r * n := add_mul q r n
    have h6 : (q - r) * n = q * n - r * n := sub_mul q r n
    rw [h1, h2, h3, h4, h5, h6]
    exact hnet
  have hV_seq : IsEllipticSequence V := by
    have hV_eq : V = normEDS (W.ψ₂.evalEval x y) (W.Ψ₃.eval x) (W.preΨ₄.eval x) := by
      funext k
      change Polynomial.evalEvalRingHom x y (W.ψ k) = _
      rw [WeierstrassCurve.ψ, map_normEDS]
      change normEDS (W.ψ₂.evalEval x y) ((Polynomial.C W.Ψ₃).evalEval x y)
        ((Polynomial.C W.preΨ₄).evalEval x y) k = _
      simp only [Polynomial.evalEval_C]
    rw [hV_eq]
    exact IsEllipticSequence.normEDS _ _ _
  have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  have hU1 : U 1 = 1 := by
    simp only [U, one_mul, Int.natAbs_one, one_pow, pow_one, div_self hψn_ne]
  have hV1 : V 1 = 1 := by simp [V]
  have h2sq : (2 : ℤ).natAbs ^ 2 = 4 := by norm_num
  have h3sq : (3 : ℤ).natAbs ^ 2 = 9 := by norm_num
  have h4sq : (4 : ℤ).natAbs ^ 2 = 16 := by norm_num
  have hU2_eq_V2 : U 2 = V 2 := by
    have hgap := Universal.Affine.smulY_sub_negY hn
    rw [WeierstrassCurve.Affine.negY] at hgap
    change Universal.polyToField (Universal.curve.ψ (2 * n)) /
        Universal.polyToField (Universal.curve.ψ n) ^ ((2 : ℤ).natAbs ^ 2) =
      (W.ψ 2).evalEval x y
    rw [h2sq, WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
    linear_combination -hgap
  have hU1_mem : U 1 ∈ (Universal.Field)⁰ := by
    rw [hU1]
    exact one_mem _
  have hU2_mem : U 2 ∈ (Universal.Field)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (div_ne_zero (Universal.polyToField_ψ_ne_zero h2n)
      (pow_ne_zero _ hψn_ne))
  obtain ⟨hns, -⟩ := Universal.Affine.zsmul_point_eq_smulX_smulY hn
  obtain ⟨hX2, hY2⟩ := smulX_two_mul_and_smulY_two_mul hn
  have hV2_ne : V 2 ≠ 0 := by
    rw [← hU2_eq_V2]
    exact nonZeroDivisors.ne_zero hU2_mem
  have hU3_eq_V3 : U 3 = V 3 := by
    have hΦ2 : (W.Φ 2).eval x = (W.φ 2).evalEval x y :=
      (evalEval_φ_eq_eval_Φ W hns.left 2).symm
    have hΨSq2 : (W.ΨSq 2).eval x = (V 2) ^ 2 := by
      rw [← evalEval_Ψ_sq_eq_eval_ΨSq W hns.left 2, ← evalEval_ψ_eq_evalEval_Ψ W hns.left 2]
    have hclear : Universal.Affine.smulX (2 * n) * (W.ΨSq 2).eval x = (W.Φ 2).eval x := by
      rw [← hX2, hΨSq2, hΦ2]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hV2_ne)
    have hΨ3 := (W.eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff (x := x)
      (x' := Universal.Affine.smulX (2 * n))).mpr hclear
    have hdiff := Universal.Affine.smulX_sub_smulX hn h2n
    have hV3 : V 3 = W.Ψ₃.eval x := by
      change (W.ψ 3).evalEval x y = _
      rw [WeierstrassCurve.ψ_three, Polynomial.evalEval_C]
    have hΨ2Sq_eq : W.Ψ₂Sq.eval x = (V 2) ^ 2 := by
      simpa [WeierstrassCurve.ΨSq_two] using hΨSq2
    have h3n : 2 * n + n = 3 * n := by ring
    have h1n : 2 * n - n = n := by ring
    rw [hV3, hΨ3, hΨ2Sq_eq, ← hU2_eq_V2, hdiff, h3n, h1n]
    dsimp only [U]
    rw [h2sq, h3sq]
    have hψ2n_ne : Universal.polyToField (Universal.curve.ψ (2 * n)) ≠ 0 :=
      Universal.polyToField_ψ_ne_zero h2n
    field_simp [hψn_ne, hψ2n_ne]
  have hU4_eq_V4 : U 4 = V 4 := by
    let ev : Universal.Field[X][Y] →+* Universal.Field := Polynomial.evalEvalRingHom x y
    have hspec := congrArg ev (W.ω_spec 2)
    have hmul := congrArg ev (W.ψ_mul_ψc 2)
    simp only [map_add, map_mul, map_pow, map_ofNat] at hspec hmul
    change 2 * (W.ω 2).evalEval x y +
        (Polynomial.C (Polynomial.C W.a₁)).evalEval x y * (W.φ 2).evalEval x y *
          (W.ψ 2).evalEval x y +
        (Polynomial.C (Polynomial.C W.a₃)).evalEval x y * (W.ψ 2).evalEval x y ^ 3 =
      (W.ψc 2).evalEval x y at hspec
    change (W.ψ 2).evalEval x y * (W.ψc 2).evalEval x y = (W.ψ (2 * 2)).evalEval x y at hmul
    simp only [Polynomial.evalEval_C, Polynomial.eval_C, show (2 * 2 : ℤ) = 4 by norm_num]
      at hspec hmul
    have hgap2n := Universal.Affine.smulY_sub_negY h2n
    rw [WeierstrassCurve.Affine.negY] at hgap2n
    have h4n : 2 * (2 * n) = 4 * n := by ring
    rw [h4n] at hgap2n
    have hψ2_at_2n : 2 * Universal.Affine.smulY (2 * n) +
        W.a₁ * Universal.Affine.smulX (2 * n) + W.a₃ =
        Universal.polyToField (Universal.curve.ψ (4 * n)) /
          Universal.polyToField (Universal.curve.ψ (2 * n)) ^ 4 := by
      linear_combination hgap2n
    rw [← hX2, ← hY2] at hψ2_at_2n
    change 2 * ((W.ω 2).evalEval x y / (W.ψ 2).evalEval x y ^ 3) +
        W.a₁ * ((W.φ 2).evalEval x y / (W.ψ 2).evalEval x y ^ 2) + W.a₃ = _ at hψ2_at_2n
    have hV4_div : V 4 / (V 2) ^ 4 =
        Universal.polyToField (Universal.curve.ψ (4 * n)) /
          Universal.polyToField (Universal.curve.ψ (2 * n)) ^ 4 := by
      rw [← hψ2_at_2n]
      change (W.ψ 4).evalEval x y / ((W.ψ 2).evalEval x y) ^ 4 = _
      have hV2_def : (W.ψ 2).evalEval x y ≠ 0 := hV2_ne
      field_simp [hV2_def]
      linear_combination -hmul - (W.ψ 2).evalEval x y * hspec
    have hψ2n_ne : Universal.polyToField (Universal.curve.ψ (2 * n)) ≠ 0 :=
      Universal.polyToField_ψ_ne_zero h2n
    have hV4 : V 4 = (Universal.polyToField (Universal.curve.ψ (4 * n)) /
        Universal.polyToField (Universal.curve.ψ (2 * n)) ^ 4) * (V 2) ^ 4 :=
      (div_eq_iff (pow_ne_zero 4 hV2_ne)).mp hV4_div
    rw [hV4, ← hU2_eq_V2]
    dsimp only [U]
    rw [h2sq, h4sq]
    field_simp [hψn_ne, hψ2n_ne]
  have hUV : U = V := hU_seq.ext hV_seq hU1_mem hU2_mem (hU1.trans hV1.symm)
    hU2_eq_V2 hU3_eq_V3 hU4_eq_V4
  have hm := congrFun hUV m
  exact (div_eq_iff (pow_ne_zero _ hψn_ne)).mp hm

/-- **Division-Polynomial Composition Law over Arbitrary Commutative Rings**: for any Weierstrass
curve `W` over any commutative ring `R`, any affine point `(x, y)` on `W`, and any `n : ℤ` such
that `ψ_n(x, y) = u` is a unit `u : Rˣ`, we have
`ψ_{m n}(x, y) = ψ_m(φ_n(x, y) u⁻², ω_n(x, y) u⁻³) · u^(m²)`. -/
theorem evalEval_ψ_mul {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
    (hEq : W.toAffine.Equation x y) (m n : ℤ) (u : Rˣ) (hu : (u : R) = (W.ψ n).evalEval x y) :
    (W.ψ (m * n)).evalEval x y =
      (W.ψ m).evalEval ((W.φ n).evalEval x y * (↑u⁻¹ : R) ^ 2)
          ((W.ω n).evalEval x y * (↑u⁻¹ : R) ^ 3) * (u : R) ^ (m.natAbs ^ 2) := by
  by_cases hn : n = 0
  · subst hn
    rw [WeierstrassCurve.ψ_zero, Polynomial.evalEval_zero] at hu
    have h01 : (0 : R) = 1 := by
      have h := u.mul_inv
      rw [hu, zero_mul] at h
      exact h
    have : Subsingleton R := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _
  let s : Universal.Ring := AdjoinRoot.mk _ (Universal.curve.ψ n)
  let A := Localization.Away s
  have hs_field : IsUnit (algebraMap Universal.Ring Universal.Field s) := by
    refine IsUnit.mk0 _ ?_
    rw [← Universal.polyToField_apply]
    exact Universal.polyToField_ψ_ne_zero hn
  let ι : A →+* Universal.Field := IsLocalization.Away.lift s hs_field
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
    let sk : Submonoid.powers s := ⟨s ^ k, k, rfl⟩
    have hmul := congrArg (· * algebraMap Universal.Ring Universal.Field sk.1) hz
    rw [zero_mul, ← IsLocalization.Away.lift_eq (S := A) s hs_field, ← map_mul,
      IsLocalization.mk'_spec (M := Submonoid.powers s) _ a sk,
      IsLocalization.Away.lift_eq (S := A) s hs_field] at hmul
    have ha0 : a = 0 := IsFractionRing.injective Universal.Ring Universal.Field
      (hmul.trans (map_zero _).symm)
    simp [ha0]
  let alg : Universal.Ring →+* A := algebraMap Universal.Ring A
  let WA : WeierstrassCurve A := Universal.curveRing.map alg
  let sUnit : Aˣ := (IsLocalization.Away.algebraMap_isUnit (S := A) s).unit
  have hsUnit : (sUnit : A) = alg s := rfl
  let xA : A := alg (AdjoinRoot.mk _ (Universal.curve.φ n)) * (↑sUnit⁻¹ : A) ^ 2
  let yA : A := alg (AdjoinRoot.mk _ (Universal.curve.ω n)) * (↑sUnit⁻¹ : A) ^ 3
  have hι_alg : ∀ r : Universal.Ring, ι (alg r) = algebraMap Universal.Ring Universal.Field r :=
    fun r ↦ IsLocalization.Away.lift_eq s hs_field r
  have hι_sInv : ι (↑sUnit⁻¹ : A) = (Universal.polyToField (Universal.curve.ψ n))⁻¹ := by
    have h1 : ι (sUnit : A) * ι (↑sUnit⁻¹ : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hsUnit, hι_alg, ← Universal.polyToField_apply] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hι_xA : ι xA = Universal.Affine.smulX n := by
    dsimp only [xA]
    rw [map_mul, map_pow, hι_alg, ← Universal.polyToField_apply, hι_sInv,
      Universal.Affine.smulX_def, div_eq_mul_inv, inv_pow]
  have hι_yA : ι yA = Universal.Affine.smulY n := by
    dsimp only [yA]
    rw [map_mul, map_pow, hι_alg, ← Universal.polyToField_apply, hι_sInv,
      Universal.Affine.smulY_def, div_eq_mul_inv, inv_pow]
  have hι_WA : WA.map ι = Universal.pointedCurve := by
    dsimp only [WA]
    rw [WeierstrassCurve.map_map]
    have hcomp : ι.comp alg = algebraMap Universal.Ring Universal.Field :=
      RingHom.ext hι_alg
    rw [hcomp]
    rfl
  have hIdA : alg (AdjoinRoot.mk _ (Universal.curve.ψ (m * n))) =
      (WA.ψ m).evalEval xA yA * (alg s) ^ (m.natAbs ^ 2) := by
    apply hι_inj
    rw [hι_alg, ← Universal.polyToField_apply, map_mul, map_pow, hι_alg,
      ← Universal.polyToField_apply, ← evalEval_ψ_map WA ι xA yA m, hι_WA, hι_xA, hι_yA]
    exact polyToField_ψ_mul m hn
  let evR : Universal.Ring →+* R := Universal.ringEval hEq
  have hs_R : IsUnit (evR s) := by
    rw [Universal.ringEval_mk, ← Universal.evalEval_ψ, ← hu]
    exact u.isUnit
  let f : A →+* R := IsLocalization.Away.lift s hs_R
  have hf_alg : ∀ r : Universal.Ring, f (alg r) = evR r :=
    fun r ↦ IsLocalization.Away.lift_eq s hs_R r
  have hf_sInv : f (↑sUnit⁻¹ : A) = (↑u⁻¹ : R) := by
    have h1 : f (sUnit : A) * f (↑sUnit⁻¹ : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hsUnit, hf_alg, Universal.ringEval_mk, ← Universal.evalEval_ψ, ← hu] at h1
    exact u.isUnit.mul_left_cancel (h1.trans u.mul_inv.symm)
  have hf_WA : WA.map f = W := by
    dsimp only [WA]
    rw [WeierstrassCurve.map_map]
    have hcomp : f.comp alg = evR := RingHom.ext hf_alg
    rw [hcomp]
    exact Universal.map_ringEval hEq
  have hres := congrArg f hIdA
  rw [hf_alg, Universal.ringEval_mk, ← Universal.evalEval_ψ, map_mul, map_pow, hf_alg,
    Universal.ringEval_mk, ← Universal.evalEval_ψ, ← hu, ← evalEval_ψ_map WA f xA yA m, hf_WA]
    at hres
  have hfx : f xA = (W.φ n).evalEval x y * (↑u⁻¹ : R) ^ 2 := by
    dsimp only [xA]
    rw [map_mul, map_pow, hf_alg, Universal.ringEval_mk, ← Universal.evalEval_φ, hf_sInv]
  have hfy : f yA = (W.ω n).evalEval x y * (↑u⁻¹ : R) ^ 3 := by
    dsimp only [yA]
    rw [map_mul, map_pow, hf_alg, Universal.ringEval_mk, ← Universal.evalEval_ω, hf_sInv]
  rwa [hfx, hfy] at hres

open scoped WeierstrassCurve.Jacobian in
/-- **Field-Point Composition Law**: for any Weierstrass curve `W` over a field `K` and any
nonsingular affine point `P = (x, y)` such that `n • P = (x', y')` is also affine,
`ψ_{m n}(x, y) = ψ_m(x', y') · ψ_n(x, y)^(m²)`. -/
theorem evalEval_ψ_mul_point {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    {x y x' y' : K} (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y')
    (m n : ℤ) (hnP : n • Affine.Point.some x y h = Affine.Point.some x' y' h') :
    (W.ψ (m * n)).evalEval x y =
      (W.ψ m).evalEval x' y' * ((W.ψ n).evalEval x y) ^ (m.natAbs ^ 2) := by
  have hψn_ne : (W.ψ n).evalEval x y ≠ 0 := by
    intro h0
    have hz := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W h n h0)
    rw [hnP] at hz
    cases hz
  have hpt_eq : n • Jacobian.Point.fromAffine (Affine.Point.some x y h) =
      Jacobian.Point.fromAffine (Affine.Point.some x' y' h') := by
    change n • (Jacobian.Point.toAffineAddEquiv W.toJacobian).symm (Affine.Point.some x y h) =
      (Jacobian.Point.toAffineAddEquiv W.toJacobian).symm (Affine.Point.some x' y' h')
    rw [← map_zsmul, hnP]
  have hjac := congrArg Jacobian.Point.point hpt_eq
  rw [zsmul_point_eq_smulEval W h n, Jacobian.Point.fromAffine_some] at hjac
  obtain ⟨v, hv⟩ := Quotient.exact hjac.symm
  dsimp only at hv
  rw [Units.smul_def, Jacobian.smul_fin3] at hv
  have hv0 : (v : K) ^ 2 * (W.φ n).evalEval x y = x' := congrFun hv 0
  have hv1 : (v : K) ^ 3 * (W.ω n).evalEval x y = y' := congrFun hv 1
  have hv2 : (v : K) * (W.ψ n).evalEval x y = 1 := congrFun hv 2
  let u : Kˣ := Units.mk0 ((W.ψ n).evalEval x y) hψn_ne
  have huv : (↑u⁻¹ : K) = (v : K) := by
    have h1 : (v : K) * (u : K) = 1 := hv2
    exact u.isUnit.mul_right_cancel (u.inv_mul.trans h1.symm)
  have hmul := evalEval_ψ_mul W h.left m n u rfl
  have hx' : (W.φ n).evalEval x y * (↑u⁻¹ : K) ^ 2 = x' := by
    rw [huv, mul_comm]
    exact hv0
  have hy' : (W.ω n).evalEval x y * (↑u⁻¹ : K) ^ 3 = y' := by
    rw [huv, mul_comm]
    exact hv1
  rwa [hx', hy'] at hmul

end CompositionLaw

/-! ### 3. Kato's Algebraic Theta Function `${}_c \theta_W(x, y) \in R^\times$` -/

section KatoTheta

/-- Kato's canonical sign factor `(-1)^((c - 1) / 2)` ensuring `N_a({}_c θ_E) = +{}_c θ_E` for all
integers `a` coprime to `c` (both even and odd). -/
@[expose] def katoThetaSign (c : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((c - 1) / 2)

/-- `katoThetaSign c` is a unit in `ℤ` (equal to `±1`). -/
theorem isUnit_katoThetaSign (c : ℕ) : IsUnit (katoThetaSign c) :=
  (isUnit_one.neg).pow ((c - 1) / 2)

/-- `katoThetaSign c` as a unit in any commutative ring `R`. -/
@[expose] def katoThetaSignUnit (R : Type*) [CommRing R] (c : ℕ) : Rˣ :=
  Units.map (Int.castRingHom R).toMonoidHom (isUnit_katoThetaSign c).unit

@[simp]
theorem coe_katoThetaSignUnit (R : Type*) [CommRing R] (c : ℕ) :
    (katoThetaSignUnit R c : R) = (-1 : R) ^ ((c - 1) / 2) := by
  change ((Int.castRingHom R) (katoThetaSign c)) = _
  simp [katoThetaSign]

/-- Any even power of `katoThetaSignUnit R c` equals `1`. -/
theorem katoThetaSignUnit_pow_even (R : Type*) [CommRing R] (c : ℕ) {k : ℕ} (hk : Even k) :
    (katoThetaSignUnit R c) ^ k = 1 := by
  ext
  obtain ⟨m, rfl⟩ := hk
  simp only [Units.val_pow_eq_pow_val, coe_katoThetaSignUnit, Units.val_one, ← pow_mul]
  rw [show (c - 1) / 2 * (m + m) = 2 * ((c - 1) / 2 * m) by ring, pow_mul]
  norm_num

/-- `katoThetaSignUnit` is functorial along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_katoThetaSignUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : ℕ) :
    Units.map (φ : R →* S) (katoThetaSignUnit R c) = katoThetaSignUnit S c := by
  ext
  simp

/-- Divisibility `12 * ((c ^ 2 - 1) / 12) = c ^ 2 - 1` for every natural number `c` coprime
to `6`. -/
theorem twelve_mul_div_twelve_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) :
    12 * ((c ^ 2 - 1) / 12) = c ^ 2 - 1 := by
  have hnot2 : ¬2 ∣ c := fun h2 ↦ by
    have hd : 2 ∣ Nat.gcd c 6 := Nat.dvd_gcd h2 (by norm_num)
    rw [hc.gcd_eq_one] at hd; omega
  have hnot3 : ¬3 ∣ c := fun h3 ↦ by
    have hd : 3 ∣ Nat.gcd c 6 := Nat.dvd_gcd h3 (by norm_num)
    rw [hc.gcd_eq_one] at hd; omega
  have hmod : c % 6 = 1 ∨ c % 6 = 5 := by omega
  set q : ℕ := c / 6
  have _hdiv : 6 * q + c % 6 = c := Nat.div_add_mod c 6
  have hdvd : 12 ∣ c ^ 2 - 1 := by
    rcases hmod with h1 | h5
    · refine ⟨3 * q ^ 2 + q, ?_⟩
      have hcq : c = 6 * q + 1 := by omega
      rw [hcq]
      have hge : 1 ≤ (6 * q + 1) ^ 2 := by nlinarith
      zify [hge]
      ring
    · refine ⟨3 * q ^ 2 + 5 * q + 2, ?_⟩
      have hcq : c = 6 * q + 5 := by omega
      rw [hcq]
      have hge : 1 ≤ (6 * q + 5) ^ 2 := by nlinarith
      zify [hge]
      ring
  exact Nat.mul_div_cancel' hdvd

/-- Any natural number coprime to `6` is odd as an integer. -/
theorem not_even_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) : ¬Even (c : ℤ) := by
  intro ⟨k, hk⟩
  have h2 : 2 ∣ c := by
    have : (2 : ℤ) ∣ (c : ℤ) := ⟨k, by linarith⟩
    exact_mod_cast this
  have hd : 2 ∣ Nat.gcd c 6 := Nat.dvd_gcd h2 (by norm_num)
  rw [hc.gcd_eq_one] at hd
  omega

/-- **Kato's Algebraic Theta Function** (*Astérisque* **295**, Prop. 1.3): for any Weierstrass curve
`W` over a commutative ring `R`, any `c : ℕ`, and any affine point `(x, y)` such that `W.Δ` and
`(W.ψ c).evalEval x y` are units in `R`,
`katoTheta W c x y hΔ hψ = (-1)^((c - 1) / 2) · Δ^((c² - 1) / 12) · ψ_c(x, y)⁻¹ ∈ Rˣ`.
(`Nat.Coprime c 6` is not a parameter of `katoTheta` itself, and is required by the weight-$0$
invariance, `[-1]`-invariance, and smoothing theorems below.) -/
@[expose] def katoTheta {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : ℕ) (x y : R)
    (hΔ : IsUnit W.Δ) (hψ : IsUnit ((W.ψ c).evalEval x y)) : Rˣ :=
  katoThetaSignUnit R c * hΔ.unit ^ ((c ^ 2 - 1) / 12) * hψ.unit⁻¹

/-- Unfolding formula for `katoTheta` in `Rˣ`. -/
theorem katoTheta_def {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : ℕ) (x y : R)
    (hΔ : IsUnit W.Δ) (hψ : IsUnit ((W.ψ c).evalEval x y)) :
    katoTheta W c x y hΔ hψ =
      katoThetaSignUnit R c * hΔ.unit ^ ((c ^ 2 - 1) / 12) * hψ.unit⁻¹ :=
  rfl

/-- Multiplicative defining equation of `katoTheta` in `R`:
`katoTheta * ψ_c(x, y) = (-1)^((c - 1) / 2) * Δ^((c² - 1) / 12)`. -/
theorem coe_katoTheta_mul_evalEval_ψ {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : ℕ)
    (x y : R) (hΔ : IsUnit W.Δ) (hψ : IsUnit ((W.ψ c).evalEval x y)) :
    (katoTheta W c x y hΔ hψ : R) * (W.ψ c).evalEval x y =
      (-1 : R) ^ ((c - 1) / 2) * W.Δ ^ ((c ^ 2 - 1) / 12) := by
  rw [katoTheta_def]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_katoThetaSignUnit, IsUnit.unit_spec]
  rw [mul_assoc, show (↑hψ.unit⁻¹ : R) * (W.ψ c).evalEval x y = 1 from by simp, mul_one]

/-- **Weight-$0$ Weierstrass Variable-Change Invariance of `katoTheta`**: for every
`C : VariableChange R` and every `c` coprime to `6`, `katoTheta` is strictly invariant under
simultaneous change of Weierstrass model and point coordinates. -/
theorem katoTheta_variableChange {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (C : VariableChange R) {c : ℕ} (hc : Nat.Coprime c 6) (x y : R)
    (hΔ : IsUnit W.Δ) (hΔ' : IsUnit (C • W).Δ)
    (hψ : IsUnit ((W.ψ c).evalEval (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)))
    (hψ' : IsUnit (((C • W).ψ c).evalEval x y)) :
    katoTheta (C • W) c x y hΔ' hψ' =
      katoTheta W c (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) hΔ hψ := by
  have h12 : 12 * ((c ^ 2 - 1) / 12) = c ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc
  have hΔ_eq : hΔ'.unit = C.u⁻¹ ^ 12 * hΔ.unit := by
    ext
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using WeierstrassCurve.variableChange_Δ W C
  have hψ_eq : hψ'.unit = C.u⁻¹ ^ (c ^ 2 - 1) * hψ.unit := by
    ext
    simpa [Units.val_mul, Units.val_pow_eq_pow_val, Int.natAbs_natCast] using
      evalEval_variableChange_ψ W C x y c
  rw [katoTheta_def, katoTheta_def, hΔ_eq, hψ_eq, mul_pow, ← pow_mul, h12, mul_inv]
  have hcancel : C.u⁻¹ ^ (c ^ 2 - 1) * hΔ.unit ^ ((c ^ 2 - 1) / 12) *
      ((C.u⁻¹ ^ (c ^ 2 - 1))⁻¹ * hψ.unit⁻¹) =
      hΔ.unit ^ ((c ^ 2 - 1) / 12) * hψ.unit⁻¹ := by
    calc C.u⁻¹ ^ (c ^ 2 - 1) * hΔ.unit ^ ((c ^ 2 - 1) / 12) *
          ((C.u⁻¹ ^ (c ^ 2 - 1))⁻¹ * hψ.unit⁻¹)
        = (C.u⁻¹ ^ (c ^ 2 - 1) * (C.u⁻¹ ^ (c ^ 2 - 1))⁻¹) *
            (hΔ.unit ^ ((c ^ 2 - 1) / 12) * hψ.unit⁻¹) := by ac_rfl
      _ = hΔ.unit ^ ((c ^ 2 - 1) / 12) * hψ.unit⁻¹ := by rw [mul_inv_cancel, one_mul]
  rw [mul_assoc (katoThetaSignUnit R c), hcancel, ← mul_assoc]

/-- **Base-Change Functoriality of `katoTheta`** along any ring homomorphism `φ : R →+* S`. -/
theorem katoTheta_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (φ : R →+* S) (c : ℕ) (x y : R) (hΔ : IsUnit W.Δ) (hΔ' : IsUnit (W.map φ).Δ)
    (hψ : IsUnit ((W.ψ c).evalEval x y))
    (hψ' : IsUnit (((W.map φ).ψ c).evalEval (φ x) (φ y))) :
    Units.map (φ : R →* S) (katoTheta W c x y hΔ hψ) =
      katoTheta (W.map φ) c (φ x) (φ y) hΔ' hψ' := by
  have h1 : Units.map (φ : R →* S) hΔ.unit = hΔ'.unit := by
    ext
    simp only [Units.coe_map, IsUnit.unit_spec]
    exact (WeierstrassCurve.map_Δ W φ).symm
  have h2 : Units.map (φ : R →* S) hψ.unit = hψ'.unit := by
    ext
    simp only [Units.coe_map, IsUnit.unit_spec]
    exact (evalEval_ψ_map W φ x y c).symm
  rw [katoTheta_def, katoTheta_def, map_mul, map_mul, map_pow, map_inv, map_katoThetaSignUnit,
    h1, h2]

/-- **Exact `[-1]`-Invariance of `katoTheta`**: for `c` coprime to `6` and any point `(x, y)` on
`W`, `katoTheta W c x (negY x y) = katoTheta W c x y`. -/
theorem katoTheta_negY {R : Type*} [CommRing R] {W : WeierstrassCurve R} {x y : R}
    (hEq : W.toAffine.Equation x y) {c : ℕ} (hc : Nat.Coprime c 6)
    (hΔ : IsUnit W.Δ) (hψ : IsUnit ((W.ψ c).evalEval x y))
    (hψ' : IsUnit ((W.ψ c).evalEval x (W.toAffine.negY x y))) :
    katoTheta W c x (W.toAffine.negY x y) hΔ hψ' = katoTheta W c x y hΔ hψ := by
  have heq : hψ'.unit = hψ.unit := by
    ext
    simpa [IsUnit.unit_spec] using evalEval_ψ_negY_of_odd hEq (not_even_of_coprime_six hc)
  rw [katoTheta_def, katoTheta_def, heq]

/-- **Kato's $(c_1, c_2)$-Smoothing Compatibility** (*Astérisque* **295**, Prop. 1.3 (3)):
over any commutative ring `R`, for any `c₁, c₂` coprime to `6`,
`{}_{c₁}θ(P)^(c₂²) · {}_{c₁}θ(c₂ P)⁻¹ = {}_{c₂}θ(P)^(c₁²) · {}_{c₂}θ(c₁ P)⁻¹`. -/
theorem katoTheta_smoothing_compat {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}
    (hEq : W.toAffine.Equation x y) {c₁ c₂ : ℕ} (hc₁ : Nat.Coprime c₁ 6) (hc₂ : Nat.Coprime c₂ 6)
    (hΔ : IsUnit W.Δ)
    (hψ₁ : IsUnit ((W.ψ c₁).evalEval x y)) (hψ₂ : IsUnit ((W.ψ c₂).evalEval x y))
    (hψ₁₂ : IsUnit ((W.ψ c₁).evalEval ((W.φ c₂).evalEval x y * (↑hψ₂.unit⁻¹ : R) ^ 2)
      ((W.ω c₂).evalEval x y * (↑hψ₂.unit⁻¹ : R) ^ 3)))
    (hψ₂₁ : IsUnit ((W.ψ c₂).evalEval ((W.φ c₁).evalEval x y * (↑hψ₁.unit⁻¹ : R) ^ 2)
      ((W.ω c₁).evalEval x y * (↑hψ₁.unit⁻¹ : R) ^ 3))) :
    katoTheta W c₁ x y hΔ hψ₁ ^ (c₂ ^ 2) *
        (katoTheta W c₁ ((W.φ c₂).evalEval x y * (↑hψ₂.unit⁻¹ : R) ^ 2)
          ((W.ω c₂).evalEval x y * (↑hψ₂.unit⁻¹ : R) ^ 3) hΔ hψ₁₂)⁻¹ =
      katoTheta W c₂ x y hΔ hψ₂ ^ (c₁ ^ 2) *
        (katoTheta W c₂ ((W.φ c₁).evalEval x y * (↑hψ₁.unit⁻¹ : R) ^ 2)
          ((W.ω c₁).evalEval x y * (↑hψ₁.unit⁻¹ : R) ^ 3) hΔ hψ₂₁)⁻¹ := by
  have hcomp₁ := evalEval_ψ_mul W hEq c₁ c₂ hψ₂.unit rfl
  have hcomp₂ := evalEval_ψ_mul W hEq c₂ c₁ hψ₁.unit rfl
  rw [show (c₂ : ℤ) * (c₁ : ℤ) = (c₁ : ℤ) * (c₂ : ℤ) by ring] at hcomp₂
  have hψ_rel : hψ₁₂.unit * hψ₂.unit ^ (c₁ ^ 2) = hψ₂₁.unit * hψ₁.unit ^ (c₂ ^ 2) := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hψ₁₂.unit_spec, hψ₂₁.unit_spec]
    simpa only [Int.natAbs_natCast] using hcomp₁.symm.trans hcomp₂
  have h12₁ : 12 * ((c₁ ^ 2 - 1) / 12) = c₁ ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc₁
  have h12₂ : 12 * ((c₂ ^ 2 - 1) / 12) = c₂ ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc₂
  have hΔ_exp : ((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1) = ((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1) := by
    have hmul : 12 * (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1)) =
        12 * (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by
      calc 12 * (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1))
          = (12 * ((c₁ ^ 2 - 1) / 12)) * (c₂ ^ 2 - 1) := by ring
        _ = (c₁ ^ 2 - 1) * (c₂ ^ 2 - 1) := by rw [h12₁]
        _ = (c₂ ^ 2 - 1) * (c₁ ^ 2 - 1) := by ring
        _ = (12 * ((c₂ ^ 2 - 1) / 12)) * (c₁ ^ 2 - 1) := by rw [h12₂]
        _ = 12 * (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by ring
    omega
  have hc₁_pos : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc₁; omega
  have hc₂_pos : 1 ≤ c₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc₂; omega
  have hc₁_sq : 1 ≤ c₁ ^ 2 := by nlinarith
  have hc₂_sq : 1 ≤ c₂ ^ 2 := by nlinarith
  have hev₁ : Even (c₁ ^ 2 - 1) :=
    even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 12) ⟨(c₁ ^ 2 - 1) / 12, h12₁.symm⟩)
  have hev₂ : Even (c₂ ^ 2 - 1) :=
    even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 12) ⟨(c₂ ^ 2 - 1) / 12, h12₂.symm⟩)
  have hsign₁ : katoThetaSignUnit R c₁ ^ (c₂ ^ 2) * (katoThetaSignUnit R c₁)⁻¹ = 1 := by
    rw [show c₂ ^ 2 = (c₂ ^ 2 - 1) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    exact katoThetaSignUnit_pow_even R c₁ hev₂
  have hsign₂ : katoThetaSignUnit R c₂ ^ (c₁ ^ 2) * (katoThetaSignUnit R c₂)⁻¹ = 1 := by
    rw [show c₁ ^ 2 = (c₁ ^ 2 - 1) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    exact katoThetaSignUnit_pow_even R c₂ hev₁
  have hΔ_pow₁ : (hΔ.unit ^ ((c₁ ^ 2 - 1) / 12)) ^ (c₂ ^ 2) *
      (hΔ.unit ^ ((c₁ ^ 2 - 1) / 12))⁻¹ = hΔ.unit ^ (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1)) := by
    conv_lhs => rw [show c₂ ^ 2 = (c₂ ^ 2 - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one, ← pow_mul]
  have hΔ_pow₂ : (hΔ.unit ^ ((c₂ ^ 2 - 1) / 12)) ^ (c₁ ^ 2) *
      (hΔ.unit ^ ((c₂ ^ 2 - 1) / 12))⁻¹ = hΔ.unit ^ (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by
    conv_lhs => rw [show c₁ ^ 2 = (c₁ ^ 2 - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one, ← pow_mul]
  have hψ_inv : (hψ₁.unit⁻¹) ^ (c₂ ^ 2) * hψ₁₂.unit = (hψ₂.unit⁻¹) ^ (c₁ ^ 2) * hψ₂₁.unit := by
    rw [inv_pow, inv_pow]
    have hmul : hψ₁.unit ^ (c₂ ^ 2) * ((hψ₁.unit ^ (c₂ ^ 2))⁻¹ * hψ₁₂.unit) * hψ₂.unit ^ (c₁ ^ 2) =
        hψ₁.unit ^ (c₂ ^ 2) * ((hψ₂.unit ^ (c₁ ^ 2))⁻¹ * hψ₂₁.unit) * hψ₂.unit ^ (c₁ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel, one_mul, hψ_rel]
      rw [mul_assoc (hψ₁.unit ^ (c₂ ^ 2)), mul_comm (hψ₂.unit ^ (c₁ ^ 2))⁻¹,
        mul_assoc hψ₂₁.unit, inv_mul_cancel, mul_one, mul_comm]
    exact mul_left_cancel (mul_right_cancel hmul)
  have hcomm_rearr : ∀ (a b c d : Rˣ) (n : ℕ),
      (a * b * c) ^ n * (a * b * d)⁻¹ = (a ^ n * a⁻¹) * (b ^ n * b⁻¹) * (c ^ n * d⁻¹) := by
    intro a b c d n
    rw [mul_pow, mul_pow, mul_inv, mul_inv]
    ac_rfl
  rw [katoTheta_def, katoTheta_def, katoTheta_def, katoTheta_def,
    hcomm_rearr, hcomm_rearr, hsign₁, hsign₂, hΔ_pow₁, hΔ_pow₂, hΔ_exp, inv_inv, inv_inv, hψ_inv]

end KatoTheta

/-! ### 4. Closed `0`-Binder Ground Witnesses and Sharpness -/

section ConcreteWitnesses

private theorem evalEval_ψ_five_tateNormalForm_zero {R : Type*} [CommRing R] (a b : R) :
    ((WeierstrassCurve.tateNormalForm a b).ψ 5).evalEval 0 0 = b ^ 8 * (a - 1 - b) := by
  have h5 : (5 : ℤ) = 2 * 2 + 1 := by norm_num
  have hEq : (WeierstrassCurve.tateNormalForm a b).toAffine.Equation 0 0 :=
    WeierstrassCurve.equation_tateNormalForm_zero a b
  rw [evalEval_ψ_eq_evalEval_Ψ _ hEq 5, evalEval_Ψ_odd _ 5 (by intro ⟨k, hk⟩; omega),
    h5, WeierstrassCurve.preΨ_odd]
  have hev2 : Even (2 : ℤ) := ⟨1, by norm_num⟩
  have hΨ2Sq : (WeierstrassCurve.tateNormalForm a b).Ψ₂Sq.eval 0 = b ^ 2 := by
    simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₆]
  have hΨ3 : (WeierstrassCurve.tateNormalForm a b).Ψ₃.eval 0 = b ^ 3 := by
    simp [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hpre4 : (WeierstrassCurve.tateNormalForm a b).preΨ₄.eval 0 = (a - 1) * b ^ 4 := by
    simp [WeierstrassCurve.preΨ₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  simp only [hev2, ↓reduceIte, show (2 + 2 : ℤ) = 4 by norm_num,
    show (2 - 1 : ℤ) = 1 by norm_num, show (2 + 1 : ℤ) = 3 by norm_num,
    WeierstrassCurve.preΨ_four, WeierstrassCurve.preΨ_two, WeierstrassCurve.preΨ_one,
    WeierstrassCurve.preΨ_three, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, one_pow, hpre4, hΨ2Sq, hΨ3]
  ring

private theorem tateNormalForm_one_neg_one_Δ :
    (WeierstrassCurve.tateNormalForm (1 : ℚ) (-1)).Δ = 17 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
    WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
    WeierstrassCurve.tateNormalForm_a₆]
  norm_num

private theorem tateNormalForm_zero_neg_one_Δ :
    (WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).Δ = -11 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
    WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
    WeierstrassCurve.tateNormalForm_a₆]
  norm_num

/-- **Closed `0`-Binder Ground Witness on the Order-$4$ Curve `tateNormalForm (1 : ℚ) (-1)`**:
its discriminant is `17` and `ψ_5(0, 0) = 1`, so Kato's algebraic theta value at `c = 5` is
strictly `289 ∈ ℚˣ`, and remains strictly `289` after the non-trivial Weierstrass variable change
`C = (2, 1, 1, 1)`. -/
theorem katoTheta_orderFour_five_eq :
    let W := WeierstrassCurve.tateNormalForm (1 : ℚ) (-1)
    have hΔ : IsUnit W.Δ := by rw [tateNormalForm_one_neg_one_Δ]; norm_num
    have hψ : IsUnit ((W.ψ (5 : ℕ)).evalEval 0 0) := by
      rw [Nat.cast_ofNat, evalEval_ψ_five_tateNormalForm_zero]; norm_num
    let C : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 1, 1, 1⟩
    have hΔ' : IsUnit (C • W).Δ := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact (C.u⁻¹.isUnit.pow 12).mul hΔ
    have hψ_pt : IsUnit ((W.ψ (5 : ℕ)).evalEval (C.u ^ 2 * (-1 / 4) + C.r)
        (C.u ^ 3 * 0 + C.u ^ 2 * C.s * (-1 / 4) + C.t)) := by
      have hx : (C.u : ℚ) ^ 2 * (-1 / 4) + C.r = 0 := by simp [C]; norm_num
      have hy : (C.u : ℚ) ^ 3 * 0 + (C.u : ℚ) ^ 2 * C.s * (-1 / 4) + C.t = 0 := by
        simp [C]; norm_num
      rwa [hx, hy]
    have hψ' : IsUnit (((C • W).ψ (5 : ℕ)).evalEval (-1 / 4) 0) := by
      rw [evalEval_variableChange_ψ]
      exact (C.u⁻¹.isUnit.pow _).mul hψ_pt
    (katoTheta W 5 0 0 hΔ hψ : ℚ) = 289 ∧
      (katoTheta (C • W) 5 (-1 / 4) 0 hΔ' hψ' : ℚ) = 289 := by
  intro W hΔ hψ C hΔ' hψ_pt hψ'
  have hval : (katoTheta W 5 0 0 hΔ hψ : ℚ) = 289 := by
    have hmul := coe_katoTheta_mul_evalEval_ψ W 5 0 0 hΔ hψ
    have hψ1 : (W.ψ (5 : ℕ)).evalEval 0 0 = 1 := by
      rw [Nat.cast_ofNat, evalEval_ψ_five_tateNormalForm_zero]; norm_num
    rw [hψ1, mul_one, tateNormalForm_one_neg_one_Δ] at hmul
    norm_num at hmul
    exact hmul
  refine ⟨hval, ?_⟩
  have hinv := katoTheta_variableChange W C (by norm_num : Nat.Coprime 5 6)
    (-1 / 4) 0 hΔ hΔ' hψ_pt hψ'
  rw [congrArg Units.val hinv]
  have hx : (C.u : ℚ) ^ 2 * (-1 / 4) + C.r = 0 := by simp [C]; norm_num
  have hy : (C.u : ℚ) ^ 3 * 0 + (C.u : ℚ) ^ 2 * C.s * (-1 / 4) + C.t = 0 := by
    simp [C]; norm_num
  have hpt : katoTheta W 5 ((C.u : ℚ) ^ 2 * (-1 / 4) + C.r)
      ((C.u : ℚ) ^ 3 * 0 + (C.u : ℚ) ^ 2 * C.s * (-1 / 4) + C.t) hΔ hψ_pt =
      katoTheta W 5 0 0 hΔ hψ := by
    simp only [hx, hy]
  rw [hpt]
  exact hval

/-- **Sharpness Witness for `Nat.Coprime c L`**: on the non-singular order-$5$ curve
`tateNormalForm (0 : ℚ) (-1)` ($\Delta = -11 \ne 0$), the $5$-division polynomial vanishes at
$(0, 0)$ (`¬IsUnit ((W.ψ 5).evalEval 0 0)`), demonstrating necessity of `Nat.Coprime c L`. -/
theorem katoTheta_orderFive_vanishing_sharpness :
    IsUnit (WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).Δ ∧
      ((WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).ψ (5 : ℕ)).evalEval 0 0 = 0 ∧
      ¬IsUnit (((WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).ψ (5 : ℕ)).evalEval 0 0) := by
  have hΔ : IsUnit (WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).Δ := by
    rw [tateNormalForm_zero_neg_one_Δ, isUnit_iff_ne_zero]; norm_num
  have hψ0 : ((WeierstrassCurve.tateNormalForm (0 : ℚ) (-1)).ψ (5 : ℕ)).evalEval 0 0 = 0 := by
    rw [Nat.cast_ofNat, evalEval_ψ_five_tateNormalForm_zero]; norm_num
  exact ⟨hΔ, hψ0, by rw [hψ0]; exact not_isUnit_zero⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
