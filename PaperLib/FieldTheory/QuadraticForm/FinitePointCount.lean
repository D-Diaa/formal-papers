module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Smooth Affine Conic Point Counting and Quadratic-Form Fiber Enumeration over Finite Fields

This module develops exact point-counting formulas for smooth affine conics and Lidl–Niederreiter's
fiber and isotropic-vector enumeration for finite-dimensional non-degenerate quadratic forms over
finite fields of odd characteristic under standard Lean axioms, building on the finite-field Witt
classification in `PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure`,
`TauCeti.hyperbolicPlane`, and `quadraticChar`.

## Main declarations

- `FiniteField.conicEval`, `FiniteField.conicEval_def`, `FiniteField.conicEval_apply`,
  `FiniteField.conicDiscr`, `FiniteField.conicDiscr_def`, `FiniteField.conicShiftedConst`,
  `FiniteField.conicShiftedConst_def`: affine conic polynomial evaluation, quadratic discriminant
  $b^2 - 4 a c$, and center-shifted constant term $f + (c d^2 - b d e + a e^2) / (b^2 - 4 a c)$.
- `FiniteField.three_le_natCard`, `FiniteField.natCard_conic_eq`,
  `FiniteField.natCard_conic_eq_one`, `FiniteField.natCard_conic_eq_sub_one`,
  `FiniteField.natCard_conic_eq_add_one`, `FiniteField.natCard_conic_eq_two_mul_sub_one`,
  `FiniteField.conic_nonempty`: exact four-regime point count ($1$, $q - 1$, $q + 1$, $2 q - 1$)
  and universal nonemptiness of smooth affine conics over finite fields with $2 \in K^\times$.
- `QuadraticForm.detSquareClass`, `QuadraticForm.detSquareClass_def`,
  `QuadraticForm.detSquareClass_eq_of_basis`, `QuadraticForm.detSquareClass_of_subsingleton`,
  `QuadraticForm.detSquareClass_of_finrank_eq_zero`,
  `QuadraticForm.detSquareClass_weightedSumSquares`, `QuadraticForm.Equivalent.detSquareClass_eq`,
  `QuadraticForm.detSquareClass_eq_one_or_neg_one`, `QuadraticForm.detSquareClass_ne_zero_iff`,
  `QuadraticForm.discr_formClass_eq_zero_iff_detSquareClass_eq_one`,
  `QuadraticForm.discr_formClass_eq_iff_detSquareClass_eq`,
  `QuadraticForm.equivalent_iff_finrank_eq_and_detSquareClass_eq`,
  `QuadraticForm.detSquareClass_prod`, `QuadraticForm.detSquareClass_hyperbolicPlane`:
  basis-independent Gram-determinant quadratic character invariant in $\{-1, 0, 1\}$, isometry
  classification bridge to `TauCeti.RegularFormClass.discr`, orthogonal-sum multiplicativity, and
  evaluation on `TauCeti.hyperbolicPlane`.
- `QuadraticForm.natCard_fiber_eq_of_nondegenerate`, `QuadraticForm.natCard_fiber_eq_of_odd`,
  `QuadraticForm.natCard_fiber_eq_of_odd_of_ne_zero`,
  `QuadraticForm.natCard_fiber_eq_of_even_of_ne_zero`,
  `QuadraticForm.natCard_fiber_zero_of_finrank_eq_zero`,
  `QuadraticForm.natCard_fiber_zero_of_odd`, `QuadraticForm.natCard_fiber_zero_of_even`,
  `QuadraticForm.natCard_ne_zero_isotropic_eq`,
  `QuadraticForm.natCard_ne_zero_isotropic_of_finrank_eq_zero`,
  `QuadraticForm.natCard_ne_zero_isotropic_of_odd`,
  `QuadraticForm.natCard_ne_zero_isotropic_of_even`: Lidl–Niederreiter exact fiber and nonzero
  isotropic-vector counts in all ranks and parities.
- `QuadraticForm.natCard_sum_two_sq_zmod_three`,
  `QuadraticForm.natCard_hyperbolicPlane_zmod_three`,
  `QuadraticForm.not_equivalent_sum_two_sq_hyperbolicPlane_zmod_three`,
  `QuadraticForm.equivalent_sum_two_sq_hyperbolicPlane_zmod_five`,
  `QuadraticForm.natCard_sum_two_sq_zmod_five`,
  `QuadraticForm.natCard_nonsplit_binary_zmod_five`: concrete witnesses over `ZMod 3` and `ZMod 5`.
-/

public section

/-! ### Smooth affine conic point counting over finite fields of odd characteristic -/

namespace FiniteField

section ConicDefs

section CommRing

variable {K : Type*} [CommRing K]

/-- Evaluation of the general inhomogeneous affine conic polynomial
$a x^2 + b x y + c y^2 + d x + e y + f$ at $p = (x, y) \in K \times K$. -/
def conicEval (a b c d e f : K) (p : K × K) : K :=
  a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + d * p.1 + e * p.2 + f

/-- Function-level expansion of `FiniteField.conicEval`. -/
theorem conicEval_def (a b c d e f : K) :
    conicEval a b c d e f =
      fun p : K × K ↦ a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + d * p.1 + e * p.2 + f := by
  ext p
  exact conicEval.eq_def a b c d e f p

@[simp, grind =]
theorem conicEval_apply (a b c d e f : K) (p : K × K) :
    conicEval a b c d e f p =
      a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + d * p.1 + e * p.2 + f :=
  conicEval.eq_def a b c d e f p

/-- The quadratic discriminant $b^2 - 4 a c$ of the quadratic part $a x^2 + b x y + c y^2$ of an
affine conic. -/
def conicDiscr (a b c : K) : K :=
  b ^ 2 - 4 * a * c

/-- Definitional expansion of `FiniteField.conicDiscr`. -/
theorem conicDiscr_def (a b c : K) :
    conicDiscr a b c = b ^ 2 - 4 * a * c :=
  conicDiscr.eq_def a b c

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The constant term $f + (c d^2 - b d e + a e^2) / (b^2 - 4 a c)$ obtained after translating an
affine conic with $b^2 - 4 a c \neq 0$ to its unique center. -/
def conicShiftedConst (a b c d e f : K) : K :=
  f + (c * d ^ 2 - b * d * e + a * e ^ 2) / conicDiscr a b c

/-- Definitional expansion of `FiniteField.conicShiftedConst`. -/
theorem conicShiftedConst_def (a b c d e f : K) :
    conicShiftedConst a b c d e f =
      f + (c * d ^ 2 - b * d * e + a * e ^ 2) / conicDiscr a b c :=
  conicShiftedConst.eq_def a b c d e f

end Field

end ConicDefs

section ConicCounting

private lemma ringChar_ne_two_of_invertible {K : Type*} [Field K] [Invertible (2 : K)] :
    ringChar K ≠ 2 :=
  fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd

private lemma four_ne_zero_of_invertible {K : Type*} [Field K] [Invertible (2 : K)] :
    (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

/-- Every finite field $K$ in which $2$ is invertible has odd cardinality strictly exceeding $1$,
hence satisfies $3 \le |K|$. -/
theorem three_le_natCard {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] :
    3 ≤ Nat.card K := by
  cases nonempty_fintype K
  have hgt : 1 < Fintype.card K := Fintype.one_lt_card
  have hodd : Fintype.card K % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_invertible (K := K))
  rw [Nat.card_eq_fintype_card]
  omega

private lemma natCard_units_eq {K : Type*} [Field K] [Finite K] :
    Nat.card Kˣ = Nat.card K - 1 := by
  cases nonempty_fintype K
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

private def mulEqNeZeroEquiv {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    Kˣ ≃ {p : K × K // p.1 * p.2 = c} where
  toFun u := ⟨(u.val, c / u.val), mul_div_cancel₀ c u.ne_zero⟩
  invFun p := Units.mk0 p.1.1 fun h0 ↦ hc (by rw [← p.2, h0, zero_mul])
  left_inv u := Units.ext rfl
  right_inv p := by
    have hp1 : p.1.1 ≠ 0 := fun h0 ↦ hc (by rw [← p.2, h0, zero_mul])
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp
    calc
      c / p.1.1 = (p.1.1 * p.1.2) / p.1.1 := congrArg (· / p.1.1) p.2.symm
      _ = p.1.2 := mul_div_cancel_left₀ p.1.2 hp1

private lemma natCard_mul_eq_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 0) :
    Nat.card {p : K × K // p.1 * p.2 = c} = Nat.card K - 1 := by
  rw [← Nat.card_congr (mulEqNeZeroEquiv hc), natCard_units_eq]

private def mulNeZeroEquiv {K : Type*} [Field K] :
    {p : K × K // ¬ p.1 * p.2 = 0} ≃ Kˣ × Kˣ where
  toFun p := (Units.mk0 p.1.1 (left_ne_zero_of_mul p.2),
    Units.mk0 p.1.2 (right_ne_zero_of_mul p.2))
  invFun u := ⟨(u.1.val, u.2.val), mul_ne_zero u.1.ne_zero u.2.ne_zero⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

private lemma natCard_mul_eq_zero {K : Type*} [Field K] [Finite K] :
    Nat.card {p : K × K // p.1 * p.2 = 0} = 2 * Nat.card K - 1 := by
  cases nonempty_fintype K
  classical
  have hsum : Nat.card {p : K × K // p.1 * p.2 = 0} +
      Nat.card {p : K × K // ¬ p.1 * p.2 = 0} = Nat.card (K × K) := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun p : K × K ↦ p.1 * p.2 = 0))]
  rw [Nat.card_congr mulNeZeroEquiv, Nat.card_prod, Nat.card_prod, natCard_units_eq] at hsum
  have hpos : 1 ≤ Nat.card K := Nat.card_pos
  have h2pos : 1 ≤ 2 * Nat.card K := by omega
  zify [hpos, h2pos] at hsum ⊢
  linear_combination hsum

private def splitNormEquiv {K : Type*} [Field K] [Invertible (2 : K)] {D r : K}
    (hr : D = r * r) (hr0 : r ≠ 0) (k : K) :
    {p : K × K // p.1 ^ 2 - D * p.2 ^ 2 = k} ≃ {p : K × K // p.1 * p.2 = k} where
  toFun p := ⟨(p.1.1 - r * p.1.2, p.1.1 + r * p.1.2), by
    linear_combination p.2 + p.1.2 ^ 2 * hr⟩
  invFun q := ⟨(⅟(2 : K) * (q.1.1 + q.1.2), ⅟(2 : K) * r⁻¹ * (q.1.2 - q.1.1)), by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    dsimp
    rw [hr, invOf_eq_inv]
    field_simp
    linear_combination 4 * q.2⟩
  left_inv p := by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    ext <;> dsimp <;> rw [invOf_eq_inv] <;> field_simp <;> ring
  right_inv q := by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    ext <;> dsimp <;> rw [invOf_eq_inv] <;> field_simp <;> ring

private lemma natCard_sq_sub_mul_sq_of_isSquare {K : Type*} [Field K] [Finite K] [DecidableEq K]
    [Invertible (2 : K)] {D : K} (hD : D ≠ 0) (hsq : IsSquare D) (k : K) :
    Nat.card {p : K × K // p.1 ^ 2 - D * p.2 ^ 2 = k} =
      if k = 0 then 2 * Nat.card K - 1 else Nat.card K - 1 := by
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := fun h0 ↦ hD (by rw [hr, h0, mul_zero])
  rw [Nat.card_congr (splitNormEquiv hr hr0 k)]
  split_ifs with hk
  · rw [hk]
    exact natCard_mul_eq_zero
  · exact natCard_mul_eq_of_ne_zero hk

private def mulD {K : Type*} [CommRing K] (D : K) (p q : K × K) : K × K :=
  (p.1 * q.1 + D * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def normD {K : Type*} [CommRing K] (D : K) (p : K × K) : K :=
  p.1 ^ 2 - D * p.2 ^ 2

private lemma normD_mulD {K : Type*} [CommRing K] (D : K) (p q : K × K) :
    normD D (mulD D p q) = normD D p * normD D q := by
  dsimp [normD, mulD]
  ring

private lemma mulD_assoc {K : Type*} [CommRing K] (D : K) (p q r : K × K) :
    mulD D (mulD D p q) r = mulD D p (mulD D q r) := by
  ext <;> dsimp [mulD] <;> ring

private lemma one_mulD {K : Type*} [CommRing K] (D : K) (p : K × K) :
    mulD D (1, 0) p = p := by
  ext <;> simp [mulD]

private lemma normD_eq_zero_iff {K : Type*} [Field K] {D : K} (hnsq : ¬ IsSquare D)
    (p : K × K) :
    normD D p = 0 ↔ p = (0, 0) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by rw [hp]; simp [normD]⟩
  dsimp [normD] at hp
  have hv : p.2 = 0 := by
    by_contra hv0
    refine hnsq ⟨p.1 / p.2, ?_⟩
    field_simp
    linear_combination -hp
  exact Prod.ext (sq_eq_zero_iff.mp (by simpa [hv] using hp)) hv

private def normDFiberEquiv {K : Type*} [Field K] {D : K} {p₀ : K × K} {u : Kˣ}
    (hp₀ : normD D p₀ = (u : K)) :
    {p : K × K // normD D p = 1} ≃ {p : K × K // normD D p = (u : K)} :=
  let inv₀ : K × K := (p₀.1 / (u : K), -p₀.2 / (u : K))
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hp₀_exp : p₀.1 ^ 2 - D * p₀.2 ^ 2 = (u : K) := hp₀
  have hinv_norm : normD D inv₀ = (u : K)⁻¹ := by
    dsimp [normD, inv₀]
    field_simp
    linear_combination hp₀_exp
  have hmul_left : mulD D inv₀ p₀ = (1, 0) := by
    ext <;> dsimp [mulD, inv₀]
    · field_simp; linear_combination hp₀_exp
    · ring
  have hmul_right : mulD D p₀ inv₀ = (1, 0) := by
    ext <;> dsimp [mulD, inv₀]
    · field_simp; linear_combination hp₀_exp
    · ring
  { toFun := fun p ↦ ⟨mulD D p₀ p.1, by rw [normD_mulD, hp₀, p.2, mul_one]⟩
    invFun := fun q ↦ ⟨mulD D inv₀ q.1, by rw [normD_mulD, hinv_norm, q.2, inv_mul_cancel₀ hu]⟩
    left_inv := fun p ↦ Subtype.ext (by dsimp; rw [← mulD_assoc, hmul_left, one_mulD])
    right_inv := fun q ↦ Subtype.ext (by dsimp; rw [← mulD_assoc, hmul_right, one_mulD]) }

private lemma natCard_sq_sub_mul_sq_of_not_isSquare {K : Type*} [Field K] [Finite K]
    [DecidableEq K] [Invertible (2 : K)] {D : K} (hnsq : ¬ IsSquare D) (k : K) :
    Nat.card {p : K × K // p.1 ^ 2 - D * p.2 ^ 2 = k} =
      if k = 0 then 1 else Nat.card K + 1 := by
  have hD : D ≠ 0 := fun h0 ↦ hnsq (h0 ▸ IsSquare.zero)
  change Nat.card {p : K × K // normD D p = k} = _
  split_ifs with hk
  · rw [hk]
    have _ : Unique {p : K × K // normD D p = 0} :=
      { default := ⟨(0, 0), (normD_eq_zero_iff hnsq (0, 0)).mpr rfl⟩
        uniq := fun p ↦ Subtype.ext ((normD_eq_zero_iff hnsq p.1).mp p.2) }
    exact Nat.card_unique
  · have hall_equiv : ∀ u : Kˣ,
        Nonempty ({p : K × K // normD D p = 1} ≃ {p : K × K // normD D p = (u : K)}) := fun u ↦ by
      obtain ⟨w₀, v₀, hwv⟩ :=
        FiniteField.exists_mul_sq_add_mul_sq_eq (1 : Kˣ)
          (Units.mk0 (-D) (neg_ne_zero.mpr hD)) (u : K)
      have hp₀ : normD D (w₀, v₀) = (u : K) := by
        dsimp [normD]
        simp only [Units.val_one, Units.val_mk0, one_mul, neg_mul] at hwv
        linear_combination hwv
      exact ⟨normDFiberEquiv hp₀⟩
    let f : {p : K × K // p ≠ (0, 0)} → Kˣ := fun p ↦
      Units.mk0 (normD D p.1) (mt (normD_eq_zero_iff hnsq p.1).mp p.2)
    have hsigma : Nat.card {p : K × K // p ≠ (0, 0)} =
        Nat.card (Σ u : Kˣ, {p : K × K // normD D p = (u : K)}) := by
      refine Nat.card_congr (((Equiv.sigmaFiberEquiv f).symm).trans
        (Equiv.sigmaCongrRight fun u ↦ ?_))
      exact
        { toFun := fun x ↦ ⟨x.1.1, congrArg Units.val x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, fun h0 ↦ u.ne_zero
            (by rw [← y.2, (normD_eq_zero_iff hnsq y.1).mpr h0])⟩, Units.ext y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hprod_card : Nat.card (Σ u : Kˣ, {p : K × K // normD D p = (u : K)}) =
        Nat.card Kˣ * Nat.card {p : K × K // normD D p = 1} := by
      refine (Nat.card_congr ((Equiv.sigmaCongrRight fun u ↦
        (Classical.choice (hall_equiv u)).symm).trans (Equiv.sigmaEquivProd _ _))).trans ?_
      exact Nat.card_prod _ _
    cases nonempty_fintype K
    have hcompl : Nat.card {p : K × K // p = (0, 0)} +
        Nat.card {p : K × K // p ≠ (0, 0)} = Nat.card (K × K) := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun p : K × K ↦ p = (0, 0)))
    have _ : Unique {p : K × K // p = (0, 0)} :=
      ⟨⟨(0, 0), rfl⟩, fun p ↦ Subtype.ext p.2⟩
    rw [Nat.card_unique, Nat.card_prod, hsigma, hprod_card, natCard_units_eq] at hcompl
    have hq3 : 3 ≤ Nat.card K := three_le_natCard (K := K)
    have hmul : (Nat.card K - 1) * Nat.card {p : K × K // normD D p = 1} =
        (Nat.card K - 1) * (Nat.card K + 1) := by
      zify [show 1 ≤ Nat.card K by omega] at hcompl ⊢
      linear_combination hcompl
    have hcard1 : Nat.card {p : K × K // normD D p = 1} = Nat.card K + 1 :=
      Nat.mul_left_cancel (by omega : 0 < Nat.card K - 1) hmul
    obtain ⟨e⟩ := hall_equiv (Units.mk0 k hk)
    simpa only [Units.val_mk0] using (Nat.card_congr e.symm).trans hcard1

private def shearQuadEquiv {K : Type*} [Field K] [Invertible (2 : K)] {a : K} (ha : a ≠ 0)
    (b c k : K) :
    {p : K × K // a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 = k} ≃
      {p : K × K // p.1 ^ 2 - conicDiscr a b c * p.2 ^ 2 = 4 * a * k} where
  toFun p := ⟨(2 * a * p.1.1 + b * p.1.2, p.1.2), by
    dsimp [conicDiscr]
    linear_combination 4 * a * p.2⟩
  invFun q := ⟨(⅟(2 : K) * a⁻¹ * (q.1.1 - b * q.1.2), q.1.2), by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    have hq : q.1.1 ^ 2 - (b ^ 2 - 4 * a * c) * q.1.2 ^ 2 = 4 * a * k := q.2
    dsimp
    rw [invOf_eq_inv]
    field_simp
    linear_combination hq⟩
  left_inv p := by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    ext
    · dsimp; rw [invOf_eq_inv]; field_simp; ring
    · rfl
  right_inv q := by
    have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    ext
    · dsimp; rw [invOf_eq_inv]; field_simp; ring
    · rfl

private lemma natCard_homog_conic_of_left_ne_zero {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {a : K} (ha : a ≠ 0) (b c f' : K)
    (hD : conicDiscr a b c ≠ 0) :
    Nat.card {p : K × K // a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + f' = 0} =
      if f' = 0 then
        if quadraticChar K (conicDiscr a b c) = 1 then 2 * Nat.card K - 1 else 1
      else
        if quadraticChar K (conicDiscr a b c) = 1 then Nat.card K - 1 else Nat.card K + 1 := by
  have heq : {p : K × K // a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + f' = 0} ≃
      {p : K × K // a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 = -f'} :=
    Equiv.subtypeEquivRight fun p ↦
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [Nat.card_congr (heq.trans (shearQuadEquiv ha b c (-f')))]
  have h4a : 4 * a ≠ 0 := mul_ne_zero four_ne_zero_of_invertible ha
  have hzero_iff : 4 * a * -f' = 0 ↔ f' = 0 := by
    rw [mul_eq_zero, neg_eq_zero, or_iff_right h4a]
  by_cases hsq : IsSquare (conicDiscr a b c)
  · rw [natCard_sq_sub_mul_sq_of_isSquare hD hsq, (quadraticChar_one_iff_isSquare hD).mpr hsq]
    simp only [hzero_iff, ↓reduceIte]
  · rw [natCard_sq_sub_mul_sq_of_not_isSquare hsq,
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
    simp only [hzero_iff, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]

private def conicShiftEquiv {K : Type*} [Field K] (a b c d e f : K)
    (hD : conicDiscr a b c ≠ 0) :
    {p : K × K // conicEval a b c d e f p = 0} ≃
      {p : K × K //
        a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + conicShiftedConst a b c d e f = 0} :=
  let D := conicDiscr a b c
  let x₀ := (2 * c * d - b * e) / D
  let y₀ := (-b * d + 2 * a * e) / D
  have hshift : ∀ u v : K,
      conicEval a b c d e f (x₀ + u, y₀ + v) =
        a * u ^ 2 + b * u * v + c * v ^ 2 + conicShiftedConst a b c d e f := fun u v ↦ by
    have hD_ne : D ≠ 0 := hD
    have hD_def : D = b ^ 2 - 4 * a * c := rfl
    rw [conicEval_apply, conicShiftedConst_def]
    change a * ((2 * c * d - b * e) / D + u) ^ 2 +
        b * ((2 * c * d - b * e) / D + u) * ((-b * d + 2 * a * e) / D + v) +
        c * ((-b * d + 2 * a * e) / D + v) ^ 2 +
        d * ((2 * c * d - b * e) / D + u) + e * ((-b * d + 2 * a * e) / D + v) + f =
      a * u ^ 2 + b * u * v + c * v ^ 2 + (f + (c * d ^ 2 - b * d * e + a * e ^ 2) / D)
    field_simp [hD_ne]
    rw [hD_def]
    ring
  { toFun := fun p ↦ ⟨(p.1.1 - x₀, p.1.2 - y₀), by
      have hp := p.2
      rw [show p.1 = (x₀ + (p.1.1 - x₀), y₀ + (p.1.2 - y₀)) by ext <;> dsimp <;> ring,
        hshift] at hp
      exact hp⟩
    invFun := fun q ↦ ⟨(x₀ + q.1.1, y₀ + q.1.2), by rw [hshift]; exact q.2⟩
    left_inv := fun p ↦ by ext <;> dsimp <;> ring
    right_inv := fun q ↦ by ext <;> dsimp <;> ring }

/-- **Smooth Affine Conic Point Counting**: Over a finite field $K$ with $2 \in K^\times$, let
$C$ be the affine conic $a x^2 + b x y + c y^2 + d x + e y + f = 0$ with nonzero quadratic
discriminant $D = b^2 - 4 a c \neq 0$ and shifted constant term
$f' = f + (c d^2 - b d e + a e^2) / D$. Then $|C(K)|$ equals $2 |K| - 1$ when $f' = 0$ and
$\eta(D) = 1$, $1$ when $f' = 0$ and $\eta(D) = -1$, $|K| - 1$ when $f' \neq 0$ and $\eta(D) = 1$,
and $|K| + 1$ when $f' \neq 0$ and $\eta(D) = -1$. -/
theorem natCard_conic_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (a b c d e f : K) (hD : conicDiscr a b c ≠ 0) :
    Nat.card {p : K × K // conicEval a b c d e f p = 0} =
      if conicShiftedConst a b c d e f = 0 then
        if quadraticChar K (conicDiscr a b c) = 1 then 2 * Nat.card K - 1 else 1
      else
        if quadraticChar K (conicDiscr a b c) = 1 then Nat.card K - 1 else Nat.card K + 1 := by
  rw [Nat.card_congr (conicShiftEquiv a b c d e f hD)]
  set f' := conicShiftedConst a b c d e f
  by_cases ha : a ≠ 0
  · exact natCard_homog_conic_of_left_ne_zero ha b c f' hD
  · push Not at ha
    subst ha
    by_cases hc : c ≠ 0
    · have hswap : {p : K × K // 0 * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + f' = 0} ≃
          {p : K × K // c * p.1 ^ 2 + b * p.1 * p.2 + 0 * p.2 ^ 2 + f' = 0} :=
        { toFun := fun p ↦ ⟨(p.1.2, p.1.1), by linear_combination p.2⟩
          invFun := fun q ↦ ⟨(q.1.2, q.1.1), by linear_combination q.2⟩
          left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun _ ↦ by ext <;> rfl }
      have hD_swap : conicDiscr c b 0 = conicDiscr 0 b c := by dsimp [conicDiscr]; ring
      rw [Nat.card_congr hswap,
        natCard_homog_conic_of_left_ne_zero hc b 0 f' (hD_swap.symm ▸ hD), hD_swap]
    · push Not at hc
      subst hc
      have hb2 : b ^ 2 ≠ 0 := by simpa [conicDiscr] using hD
      have hb : b ≠ 0 := fun h0 ↦ hb2 (by simp [h0])
      have hχ : quadraticChar K (conicDiscr 0 b 0) = 1 := by
        rw [conicDiscr_def]
        simpa using quadraticChar_sq_one' hb
      have hmul : {p : K × K // 0 * p.1 ^ 2 + b * p.1 * p.2 + 0 * p.2 ^ 2 + f' = 0} ≃
          {p : K × K // p.1 * p.2 = -f' / b} :=
        Equiv.subtypeEquivRight fun p ↦
          ⟨fun h ↦ by field_simp; linear_combination h,
           fun h ↦ by
             have h' : p.1 * p.2 * b = -f' := (eq_div_iff hb).mp h
             linear_combination h'⟩
      rw [Nat.card_congr hmul, hχ]
      simp only [↓reduceIte]
      by_cases hf0 : conicShiftedConst 0 b 0 d e f = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hf0 h, show f' = 0 from hf0, neg_zero, zero_div]
        exact natCard_mul_eq_zero
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf0]
        exact natCard_mul_eq_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hf0) hb)

/-- Degenerate anisotropic conic case: when the shifted constant vanishes and
$\eta(b^2 - 4 a c) = -1$, the conic has a unique $K$-rational point (its center). -/
theorem natCard_conic_eq_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {a b c d e f : K} (hf : conicShiftedConst a b c d e f = 0)
    (hχ : quadraticChar K (conicDiscr a b c) = -1) :
    Nat.card {p : K × K // conicEval a b c d e f p = 0} = 1 := by
  have hD : conicDiscr a b c ≠ 0 :=
    fun h0 ↦ by rw [h0, quadraticChar_zero] at hχ; norm_num at hχ
  rw [natCard_conic_eq a b c d e f hD, hf, hχ]
  simp

/-- Smooth split affine conic case: when the shifted constant is nonzero and
$\eta(b^2 - 4 a c) = 1$, the affine conic has $|K| - 1$ rational points (two points at infinity). -/
theorem natCard_conic_eq_sub_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {a b c d e f : K} (hf : conicShiftedConst a b c d e f ≠ 0)
    (hχ : quadraticChar K (conicDiscr a b c) = 1) :
    Nat.card {p : K × K // conicEval a b c d e f p = 0} = Nat.card K - 1 := by
  have hD : conicDiscr a b c ≠ 0 :=
    fun h0 ↦ by rw [h0, quadraticChar_zero] at hχ; norm_num at hχ
  rw [natCard_conic_eq a b c d e f hD]
  simp [hf, hχ]

/-- Smooth nonsplit affine conic case: when the shifted constant is nonzero and
$\eta(b^2 - 4 a c) = -1$, the affine conic has $|K| + 1$ rational points (no points at infinity). -/
theorem natCard_conic_eq_add_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {a b c d e f : K} (hf : conicShiftedConst a b c d e f ≠ 0)
    (hχ : quadraticChar K (conicDiscr a b c) = -1) :
    Nat.card {p : K × K // conicEval a b c d e f p = 0} = Nat.card K + 1 := by
  have hD : conicDiscr a b c ≠ 0 :=
    fun h0 ↦ by rw [h0, quadraticChar_zero] at hχ; norm_num at hχ
  rw [natCard_conic_eq a b c d e f hD, hχ]
  simp [hf]

/-- Degenerate split conic case: when the shifted constant vanishes and $\eta(b^2 - 4 a c) = 1$,
the conic is a union of two intersecting lines over $K$ with $2 |K| - 1$ rational points. -/
theorem natCard_conic_eq_two_mul_sub_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {a b c d e f : K} (hf : conicShiftedConst a b c d e f = 0)
    (hχ : quadraticChar K (conicDiscr a b c) = 1) :
    Nat.card {p : K × K // conicEval a b c d e f p = 0} = 2 * Nat.card K - 1 := by
  have hD : conicDiscr a b c ≠ 0 :=
    fun h0 ↦ by rw [h0, quadraticChar_zero] at hχ; norm_num at hχ
  rw [natCard_conic_eq a b c d e f hD]
  simp [hf, hχ]

/-- Over any finite field $K$ with $2 \in K^\times$, every affine conic with nonzero quadratic
discriminant $b^2 - 4 a c \neq 0$ admits at least one $K$-rational point. -/
theorem conic_nonempty {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    (a b c d e f : K) (hD : conicDiscr a b c ≠ 0) :
    Nonempty {p : K × K // conicEval a b c d e f p = 0} := by
  cases nonempty_fintype K
  classical
  have hq : 3 ≤ Nat.card K := three_le_natCard (K := K)
  refine (Nat.card_pos_iff.mp ?_).1
  rw [natCard_conic_eq a b c d e f hD]
  split_ifs <;> omega

end ConicCounting

end FiniteField

/-! ### Determinant quadratic character and Lidl–Niederreiter fiber enumeration -/

namespace QuadraticForm

section DetSquareClass

/-- **Determinant quadratic character of a finite-dimensional quadratic form**: for a quadratic
form $Q$ over a finite field $K$ with $2 \in K^\times$, `detSquareClass Q` is the value in
$\{-1, 0, 1\} \subseteq \mathbb{Z}$ of `quadraticChar K` at the Gram determinant of
`QuadraticMap.associated Q` in any basis of $V$ (equal to $1$ in rank $0$). -/
noncomputable def detSquareClass {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) : ℤ :=
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  quadraticChar K (Q.toMatrix (Module.finBasis K V)).det

/-- Definitional expansion of `QuadraticForm.detSquareClass` via `Module.finBasis`. -/
theorem detSquareClass_def {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) :
    Q.detSquareClass = quadraticChar K (Q.toMatrix (Module.finBasis K V)).det := by
  rw [detSquareClass.eq_def]
  simp only [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

/-- **Basis independence of `QuadraticForm.detSquareClass`**: in any finite basis $b$ of $V$,
`Q.detSquareClass` equals `quadraticChar K (Q.toMatrix b).det`. -/
theorem detSquareClass_eq_of_basis {K V ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype ι] [DecidableEq ι] (Q : QuadraticForm K V) (b : Module.Basis ι K V) :
    Q.detSquareClass = quadraticChar K (Q.toMatrix b).det := by
  rw [detSquareClass_def]
  set b₀ := Module.finBasis K V
  let e : ι ≃ Fin (Module.finrank K V) := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hre : (Q.toMatrix (b.reindex e)).det = (Q.toMatrix b).det := by
    have hM : Q.toMatrix (b.reindex e) = (Q.toMatrix b).submatrix e.symm e.symm := by
      ext i j
      simp [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]
    rw [hM, Matrix.det_submatrix_equiv_self]
  rw [← hre]
  have hqid : Q.comp LinearMap.id = Q := by ext; rfl
  have hcomp := QuadraticForm.discr_comp (b := b.reindex e) b₀ Q LinearMap.id
  rw [hqid] at hcomp
  dsimp only [QuadraticForm.discr] at hcomp
  set c := ((LinearMap.id : V →ₗ[K] V).toMatrix (b.reindex e) b₀).det
  have hc_ne : c ≠ 0 := by
    have hmul : (((LinearMap.id : V →ₗ[K] V).toMatrix (b.reindex e) b₀) *
        ((LinearMap.id : V →ₗ[K] V).toMatrix b₀ (b.reindex e))).det = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact left_ne_zero_of_mul_eq_one hmul
  rw [hcomp, show c * c * (Q.toMatrix b₀).det = c ^ 2 * (Q.toMatrix b₀).det by ring,
    map_mul, quadraticChar_sq_one' hc_ne, one_mul]

/-- On a zero-dimensional (subsingleton) space, `Q.detSquareClass = 1`. -/
@[simp]
theorem detSquareClass_of_subsingleton {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [Subsingleton V] (Q : QuadraticForm K V) :
    Q.detSquareClass = 1 := by
  cases nonempty_fintype K
  classical
  rw [detSquareClass_def]
  have : IsEmpty (Fin (Module.finrank K V)) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  rw [Matrix.det_isEmpty, map_one]

/-- When `Module.finrank K V = 0`, `Q.detSquareClass = 1`. -/
theorem detSquareClass_of_finrank_eq_zero {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hV : Module.finrank K V = 0) :
    Q.detSquareClass = 1 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hV
  exact detSquareClass_of_subsingleton Q

/-- On a diagonal quadratic form `weightedSumSquares K w`, `detSquareClass` is the quadratic
character of `∏ i, w i`. -/
@[simp]
theorem detSquareClass_weightedSumSquares {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (w : ι → K) :
    detSquareClass (QuadraticMap.weightedSumSquares K w) = quadraticChar K (∏ i, w i) := by
  classical
  rw [detSquareClass_eq_of_basis _ (Pi.basisFun K ι), toMatrix_eq_toMatrix',
    ← QuadraticForm.discr', QuadraticForm.discr'_weightedSumSquares]

/-- **Isometry invariance of `QuadraticForm.detSquareClass`**: isometric quadratic forms have equal
determinant quadratic characters. -/
theorem Equivalent.detSquareClass_eq {K V₁ V₂ : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (h : Q₁.Equivalent Q₂) :
    Q₁.detSquareClass = Q₂.detSquareClass := by
  cases nonempty_fintype K
  classical
  obtain ⟨e⟩ := h
  let b₂ := Module.finBasis K V₂
  let b₁ := b₂.map e.toLinearEquiv.symm
  rw [detSquareClass_eq_of_basis Q₁ b₁, detSquareClass_eq_of_basis Q₂ b₂]
  have hQ₁ : Q₁ = Q₂.comp e.toLinearEquiv.toLinearMap := by
    ext v
    exact (e.map_app v).symm
  have hM : Q₁.toMatrix b₁ = Q₂.toMatrix b₂ := by
    ext i j
    simp [hQ₁, b₁, QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply,
      QuadraticMap.associated_comp]
  rw [hM]

/-- `Q.detSquareClass` is nonzero if and only if `Q` is non-degenerate. -/
@[simp]
theorem detSquareClass_ne_zero_iff {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Q.detSquareClass ≠ 0 ↔ Q.Nondegenerate := by
  cases nonempty_fintype K
  classical
  rw [detSquareClass_def, Ne, quadraticChar_eq_zero_iff,
    ← QuadraticMap.nondegenerate_associated_iff,
    LinearMap.nondegenerate_iff_det_ne_zero (Module.finBasis K V), QuadraticForm.toMatrix]

/-- For a non-degenerate quadratic form `Q`, `Q.detSquareClass` is either `1` or `-1`. -/
theorem detSquareClass_eq_one_or_neg_one {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) :
    Q.detSquareClass = 1 ∨ Q.detSquareClass = -1 := by
  cases nonempty_fintype K
  classical
  have hne : (Q.toMatrix (Module.finBasis K V)).det ≠ 0 := by
    have hdet := (detSquareClass_ne_zero_iff Q).mpr hQ
    rwa [detSquareClass_def, Ne, quadraticChar_eq_zero_iff] at hdet
  rw [detSquareClass_def]
  exact quadraticChar_dichotomy hne

/-- The discriminant of `TauCeti.formClass Q hQ` in `TauCeti.SquareClassGroup K` vanishes if and
only if `Q.detSquareClass = 1`. -/
theorem discr_formClass_eq_zero_iff_detSquareClass_eq_one {K V : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass Q hQ) = 0 ↔ Q.detSquareClass = 1 := by
  cases nonempty_fintype K
  classical
  let b := Module.finBasis K V
  have hdet : Q.discr b ≠ 0 := by
    have hne := (detSquareClass_ne_zero_iff Q).mpr hQ
    rwa [detSquareClass_def, Ne, quadraticChar_eq_zero_iff] at hne
  let u : Kˣ := Units.mk0 (Q.discr b) hdet
  rw [TauCeti.discr_formClass_eq_squareClass Q hQ b (u := u) rfl, TauCeti.squareClass_eq_zero_iff,
    ← Units.isSquare_coe_iff, Units.val_mk0, ← quadraticChar_one_iff_isSquare hdet,
    detSquareClass_def]
  rfl

/-- Two regular quadratic forms have the same `TauCeti.RegularFormClass.discr` in
`TauCeti.SquareClassGroup K` if and only if their `detSquareClass` invariants agree. -/
theorem discr_formClass_eq_iff_detSquareClass_eq {K V₁ V₂ : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : QuadraticForm K V₂) (hQ₂ : Q₂.Nondegenerate) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass Q₁ hQ₁) =
        TauCeti.RegularFormClass.discr (TauCeti.formClass Q₂ hQ₂) ↔
      Q₁.detSquareClass = Q₂.detSquareClass := by
  cases nonempty_fintype K
  classical
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  have hdet₁ : Q₁.discr b₁ ≠ 0 := by
    have hne := (detSquareClass_ne_zero_iff Q₁).mpr hQ₁
    rwa [detSquareClass_def, Ne, quadraticChar_eq_zero_iff] at hne
  have hdet₂ : Q₂.discr b₂ ≠ 0 := by
    have hne := (detSquareClass_ne_zero_iff Q₂).mpr hQ₂
    rwa [detSquareClass_def, Ne, quadraticChar_eq_zero_iff] at hne
  let u₁ : Kˣ := Units.mk0 (Q₁.discr b₁) hdet₁
  let u₂ : Kˣ := Units.mk0 (Q₂.discr b₂) hdet₂
  rw [TauCeti.discr_formClass_eq_squareClass Q₁ hQ₁ b₁ (u := u₁) rfl,
    TauCeti.discr_formClass_eq_squareClass Q₂ hQ₂ b₂ (u := u₂) rfl,
    TauCeti.squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff,
    ← quadraticChar_one_iff_isSquare (u₁ * u₂).ne_zero, Units.val_mul, map_mul,
    detSquareClass_def, detSquareClass_def]
  change quadraticChar K (Q₁.discr b₁) * quadraticChar K (Q₂.discr b₂) = 1 ↔
    quadraticChar K (Q₁.discr b₁) = quadraticChar K (Q₂.discr b₂)
  rcases quadraticChar_dichotomy hdet₁ with h₁ | h₁ <;>
    rcases quadraticChar_dichotomy hdet₂ with h₂ | h₂ <;>
    rw [h₁, h₂] <;> decide

/-- **Isometry Classification via `detSquareClass`**: Over a finite field $K$ with
$2 \in K^\times$, two regular finite-dimensional quadratic forms are isometric if and only if they
have the same rank and the same `detSquareClass`. -/
theorem equivalent_iff_finrank_eq_and_detSquareClass_eq {K V₁ V₂ : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : QuadraticForm K V₂) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank K V₁ = Module.finrank K V₂ ∧ Q₁.detSquareClass = Q₂.detSquareClass := by
  rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite Q₁ hQ₁ Q₂ hQ₂,
    discr_formClass_eq_iff_detSquareClass_eq]

/-- **Multiplicativity of `detSquareClass` on orthogonal sums**:
`detSquareClass (Q₁.prod Q₂) = Q₁.detSquareClass * Q₂.detSquareClass`. -/
@[simp]
theorem detSquareClass_prod {K V₁ V₂ : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) :
    detSquareClass (Q₁.prod Q₂) = Q₁.detSquareClass * Q₂.detSquareClass := by
  cases nonempty_fintype K
  classical
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  rw [detSquareClass_eq_of_basis (Q₁.prod Q₂) (b₁.prod b₂),
    detSquareClass_eq_of_basis Q₁ b₁, detSquareClass_eq_of_basis Q₂ b₂]
  have hblock : QuadraticForm.toMatrix (b₁.prod b₂) (Q₁.prod Q₂) =
      Matrix.fromBlocks (Q₁.toMatrix b₁) 0 0 (Q₂.toMatrix b₂) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · rw [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, QuadraticMap.associated_prod]
        simp [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, map_mul]

private lemma hyperbolicPlane_eq_weightedSumSquares {R : Type*} [CommRing R] [Invertible (2 : R)] :
    TauCeti.hyperbolicPlane R = QuadraticMap.weightedSumSquares R ![(1 : R), -1] := by
  ext x
  rw [TauCeti.hyperbolicPlane_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_mul, neg_mul]
  ring

/-- The determinant quadratic character of `TauCeti.hyperbolicPlane K` is `quadraticChar K (-1)`. -/
@[simp]
theorem detSquareClass_hyperbolicPlane {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] :
    detSquareClass (TauCeti.hyperbolicPlane K) = quadraticChar K (-1) := by
  rw [hyperbolicPlane_eq_weightedSumSquares, detSquareClass_weightedSumSquares, Fin.prod_univ_two]
  simp

end DetSquareClass

/-! ### Lidl–Niederreiter exact fiber and isotropic-vector enumeration -/

section LidlNiederreiter

private def equivalentFiberEquiv {K V₁ V₂ : Type*} [CommSemiring K]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) (a : K) :
    {v : V₁ // Q₁ v = a} ≃ {w : V₂ // Q₂ w = a} where
  toFun v := ⟨e v.1, by rw [e.map_app, v.2]⟩
  invFun w := ⟨e.symm w.1, by rw [e.symm.map_app, w.2]⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

private def finTwoProdEquiv (K : Type*) : (Fin 2 → K) ≃ K × K where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private def hyperbolicNeZeroFiberEquiv {K : Type*} [Field K] [Invertible (2 : K)] {t : K}
    (ht : t ≠ 0) :
    {u : Fin 2 → K // TauCeti.hyperbolicPlane K u = t} ≃ Kˣ :=
  ((Equiv.subtypeEquiv (finTwoProdEquiv K) fun u ↦ by
      simp [finTwoProdEquiv, TauCeti.hyperbolicPlane_apply]).trans
    (FiniteField.splitNormEquiv (D := 1) (r := 1) (mul_one 1).symm one_ne_zero t)).trans
    (FiniteField.mulEqNeZeroEquiv ht).symm

private lemma natCard_hyperbolicPlane_zero {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] :
    Nat.card {u : Fin 2 → K // TauCeti.hyperbolicPlane K u = 0} = 2 * Nat.card K - 1 := by
  classical
  have heq : {u : Fin 2 → K // TauCeti.hyperbolicPlane K u = 0} ≃
      {p : K × K // p.1 ^ 2 - 1 * p.2 ^ 2 = 0} :=
    Equiv.subtypeEquiv (finTwoProdEquiv K) fun u ↦ by
      simp [finTwoProdEquiv, TauCeti.hyperbolicPlane_apply]
  rw [Nat.card_congr heq,
    FiniteField.natCard_sq_sub_mul_sq_of_isSquare one_ne_zero IsSquare.one 0]
  simp

private lemma natCard_fiber_hyperbolicPlane_prod {K W : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (Q : QuadraticForm K W) (c : K) :
    (Nat.card {z : (Fin 2 → K) × W // ((TauCeti.hyperbolicPlane K).prod Q) z = c} : ℤ) =
      (Nat.card K : ℤ) * (Nat.card {w : W // Q w = c} : ℤ) +
        ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ (Module.finrank K W) := by
  cases nonempty_fintype K
  have : Finite W := Module.finite_of_finite K
  cases nonempty_fintype W
  classical
  let S := {z : (Fin 2 → K) × W // ((TauCeti.hyperbolicPlane K).prod Q) z = c}
  have hsplit : Nat.card S =
      Nat.card {z : S // Q z.1.2 = c} + Nat.card {z : S // ¬ Q z.1.2 = c} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun z : S ↦ Q z.1.2 = c))).symm
  have heq1 : {z : S // Q z.1.2 = c} ≃
      {u : Fin 2 → K // TauCeti.hyperbolicPlane K u = 0} × {w : W // Q w = c} :=
    { toFun := fun z ↦ (⟨z.1.1.1, by
        have hz := z.1.2
        rw [QuadraticMap.prod_apply, z.2] at hz
        linear_combination hz⟩, ⟨z.1.1.2, z.2⟩)
      invFun := fun p ↦ ⟨⟨(p.1.1, p.2.1), by
        rw [QuadraticMap.prod_apply, p.1.2, p.2.2, zero_add]⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq2 : {z : S // ¬ Q z.1.2 = c} ≃ Kˣ × {w : W // ¬ Q w = c} :=
    { toFun := fun z ↦
        (hyperbolicNeZeroFiberEquiv (sub_ne_zero.mpr (Ne.symm z.2))
          ⟨z.1.1.1, by
            have hz := z.1.2
            rw [QuadraticMap.prod_apply] at hz
            linear_combination hz⟩,
         ⟨z.1.1.2, z.2⟩)
      invFun := fun p ↦
        let u := (hyperbolicNeZeroFiberEquiv (sub_ne_zero.mpr (Ne.symm p.2.2))).symm p.1
        ⟨⟨(u.1, p.2.1), by rw [QuadraticMap.prod_apply, u.2]; ring⟩, p.2.2⟩
      left_inv := fun z ↦ by
        ext1; ext1
        refine Prod.ext ?_ rfl
        have hz : TauCeti.hyperbolicPlane K z.1.1.1 = c - Q z.1.1.2 := by
          have h := z.1.2; rw [QuadraticMap.prod_apply] at h; linear_combination h
        exact congrArg Subtype.val
          ((hyperbolicNeZeroFiberEquiv (sub_ne_zero.mpr (Ne.symm z.2))).symm_apply_apply
            ⟨z.1.1.1, hz⟩)
      right_inv := fun p ↦ by
        refine Prod.ext ?_ rfl
        exact (hyperbolicNeZeroFiberEquiv (sub_ne_zero.mpr (Ne.symm p.2.2))).apply_symm_apply p.1 }
  have hW_split : Nat.card {w : W // Q w = c} + Nat.card {w : W // ¬ Q w = c} = Nat.card W := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun w : W ↦ Q w = c))
  have hW_card : Nat.card W = Nat.card K ^ Module.finrank K W := by
    rw [Nat.card_congr (Module.finBasis K W).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
  have hcard1 : Nat.card {z : S // Q z.1.2 = c} =
      (2 * Nat.card K - 1) * Nat.card {w : W // Q w = c} := by
    rw [Nat.card_congr heq1, Nat.card_prod, natCard_hyperbolicPlane_zero]
  have hcard2 : Nat.card {z : S // ¬ Q z.1.2 = c} =
      (Nat.card K - 1) * Nat.card {w : W // ¬ Q w = c} := by
    rw [Nat.card_congr heq2, Nat.card_prod, FiniteField.natCard_units_eq]
  change (Nat.card S : ℤ) = _
  rw [hsplit, hcard1, hcard2]
  have hq1 : 1 ≤ Nat.card K := Nat.card_pos
  have hleW : Nat.card {w : W // Q w = c} ≤ Nat.card K ^ Module.finrank K W := by
    rw [← hW_card, ← hW_split]
    exact Nat.le_add_right _ _
  have hcompW : Nat.card {w : W // ¬ Q w = c} =
      Nat.card K ^ Module.finrank K W - Nat.card {w : W // Q w = c} := by
    omega
  rw [hcompW]
  zify [hq1, show 1 ≤ 2 * Nat.card K by omega, hleW]
  ring

private lemma natCard_fiber_fin_odd_aux {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] :
    ∀ (r : ℕ) (Q : QuadraticForm K (Fin (2 * r + 1) → K)), Q.Nondegenerate → ∀ a : K,
      (Nat.card {x : Fin (2 * r + 1) → K // Q x = a} : ℤ) =
        (Nat.card K : ℤ) ^ (2 * r) +
          Q.detSquareClass * quadraticChar K (-1) ^ r * quadraticChar K a *
            (Nat.card K : ℤ) ^ r
  | 0, Q, hQ, a => by
    obtain ⟨⟨n, w⟩, ⟨e⟩⟩ := TauCeti.exists_presentedForm_equivalent Q hQ
    have hfr := e.toLinearEquiv.finrank_eq
    dsimp only at hfr
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    have hn : n = 1 := hfr.symm
    subst hn
    rw [Nat.card_congr (equivalentFiberEquiv e a),
      Equivalent.detSquareClass_eq ⟨e⟩, TauCeti.presentedForm_eq_weightedSumSquares_coe,
      detSquareClass_weightedSumSquares, Fin.prod_univ_one]
    have hw0 : (w 0 : K) ≠ 0 := (w 0).ne_zero
    have heq : {x : Fin 1 → K // QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) x = a} ≃
        {t : K // t ^ 2 = a / (w 0 : K)} :=
      { toFun := fun x ↦ ⟨x.1 0, by
          have hx := x.2
          rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, smul_eq_mul] at hx
          field_simp
          linear_combination hx⟩
        invFun := fun t ↦ ⟨fun _ ↦ t.1, by
          rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, smul_eq_mul]
          have ht : t.1 ^ 2 * (w 0 : K) = a := (eq_div_iff hw0).mp t.2
          linear_combination ht⟩
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hcard_finset : Nat.card {t : K // t ^ 2 = a / (w 0 : K)} =
        {t : K | t ^ 2 = a / (w 0 : K)}.toFinset.card := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    rw [Nat.card_congr heq, hcard_finset,
      quadraticChar_card_sqrts (FiniteField.ringChar_ne_two_of_invertible (K := K)),
      div_eq_mul_inv, map_mul]
    have hinv_char : quadraticChar K (w 0 : K)⁻¹ = quadraticChar K (w 0 : K) := by
      have hmul1 : quadraticChar K (w 0 : K) * quadraticChar K (w 0 : K)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
      rcases quadraticChar_dichotomy hw0 with h1 | h1 <;> rw [h1] at hmul1 ⊢ <;> omega
    rw [hinv_char]
    simp only [pow_zero, mul_one]
    ring
  | r + 1, Q, hQ, a => by
    have hiso : ¬ Q.Anisotropic :=
      QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three Q
        (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨⟨n, w⟩, hequiv⟩ := TauCeti.exists_hyperbolicPlane_prod_equivalent Q hQ hiso
    obtain ⟨e⟩ := hequiv
    have hn : n = 2 * r + 1 := by
      have hfr := e.toLinearEquiv.finrank_eq
      dsimp only at hfr
      rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun] at hfr
      omega
    subst hn
    let Q' : QuadraticForm K (Fin (2 * r + 1) → K) := TauCeti.presentedForm ⟨2 * r + 1, w⟩
    have hQ' : Q'.Nondegenerate := TauCeti.nondegenerate_presentedForm ⟨2 * r + 1, w⟩
    have hdet : Q.detSquareClass = quadraticChar K (-1) * Q'.detSquareClass := by
      rw [Equivalent.detSquareClass_eq ⟨e⟩, detSquareClass_prod, detSquareClass_hyperbolicPlane]
    have hε2 : quadraticChar K (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
    have hσ : Q.detSquareClass * quadraticChar K (-1) ^ (r + 1) =
        Q'.detSquareClass * quadraticChar K (-1) ^ r := by
      rw [hdet]
      linear_combination Q'.detSquareClass * quadraticChar K (-1) ^ r * hε2
    rw [Nat.card_congr (equivalentFiberEquiv e a)]
    change (Nat.card {z : (Fin 2 → K) × (Fin (2 * r + 1) → K) //
      ((TauCeti.hyperbolicPlane K).prod Q') z = a} : ℤ) = _
    rw [natCard_fiber_hyperbolicPlane_prod Q' a, Module.finrank_fin_fun,
      natCard_fiber_fin_odd_aux r Q' hQ' a, hσ]
    ring

private lemma natCard_fiber_fin_even_aux {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] :
    ∀ (k : ℕ) (Q : QuadraticForm K (Fin (2 * (k + 1)) → K)), Q.Nondegenerate → ∀ a : K,
      (Nat.card {x : Fin (2 * (k + 1)) → K // Q x = a} : ℤ) =
        let r := k + 1
        let q : ℤ := Nat.card K
        let σ : ℤ := Q.detSquareClass * quadraticChar K (-1) ^ r
        if a = 0 then
          q ^ (2 * r - 1) + σ * (q - 1) * q ^ (r - 1)
        else
          q ^ (2 * r - 1) - σ * q ^ (r - 1)
  | 0, Q, hQ, a => by
    obtain ⟨⟨n, w⟩, ⟨e⟩⟩ := TauCeti.exists_presentedForm_equivalent Q hQ
    have hfr := e.toLinearEquiv.finrank_eq
    dsimp only at hfr
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    have hn : n = 2 := hfr.symm
    subst hn
    rw [Nat.card_congr (equivalentFiberEquiv e a),
      Equivalent.detSquareClass_eq ⟨e⟩, TauCeti.presentedForm_eq_weightedSumSquares_coe,
      detSquareClass_weightedSumSquares, Fin.prod_univ_two]
    have heq_conic :
        {x : Fin 2 → K // QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K)) x = a} ≃
          {p : K × K // FiniteField.conicEval (w 0 : K) 0 (w 1 : K) 0 0 (-a) p = 0} :=
      Equiv.subtypeEquiv (finTwoProdEquiv K) fun x ↦ by
        rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, FiniteField.conicEval_apply]
        simp only [finTwoProdEquiv, Equiv.coe_fn_mk, smul_eq_mul]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have hD_eq : FiniteField.conicDiscr (w 0 : K) 0 (w 1 : K) = -4 * ((w 0 : K) * (w 1 : K)) := by
      dsimp [FiniteField.conicDiscr]; ring
    have hw01 : (w 0 : K) * (w 1 : K) ≠ 0 := mul_ne_zero (w 0).ne_zero (w 1).ne_zero
    have hD_ne : FiniteField.conicDiscr (w 0 : K) 0 (w 1 : K) ≠ 0 := by
      rw [hD_eq]
      exact mul_ne_zero (neg_ne_zero.mpr FiniteField.four_ne_zero_of_invertible) hw01
    have hχD : quadraticChar K (FiniteField.conicDiscr (w 0 : K) 0 (w 1 : K)) =
        quadraticChar K ((w 0 : K) * (w 1 : K)) * quadraticChar K (-1) := by
      rw [hD_eq, show (-4 : K) * ((w 0 : K) * (w 1 : K)) =
        (2 : K) ^ 2 * (-1) * ((w 0 : K) * (w 1 : K)) by ring,
        map_mul, map_mul, quadraticChar_sq_one' (isUnit_of_invertible (2 : K)).ne_zero, one_mul,
        mul_comm]
    have hshift : FiniteField.conicShiftedConst (w 0 : K) 0 (w 1 : K) 0 0 (-a) = -a := by
      simp [FiniteField.conicShiftedConst]
    rw [Nat.card_congr heq_conic, FiniteField.natCard_conic_eq _ _ _ _ _ _ hD_ne, hshift, hχD]
    have hσ_dich : quadraticChar K ((w 0 : K) * (w 1 : K)) * quadraticChar K (-1) = 1 ∨
        quadraticChar K ((w 0 : K) * (w 1 : K)) * quadraticChar K (-1) = -1 := by
      rw [← hχD]
      exact quadraticChar_dichotomy hD_ne
    have hq1 : 1 ≤ Nat.card K := Nat.card_pos
    have h2q1 : 1 ≤ 2 * Nat.card K := by omega
    dsimp only
    simp only [Nat.zero_add, Nat.sub_self, show 2 * 1 - 1 = 1 from rfl,
      pow_one, pow_zero, mul_one, neg_eq_zero]
    rcases hσ_dich with hσ | hσ <;> rw [hσ] <;> by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]; rw [Nat.cast_sub h2q1]; push_cast; ring
    · simp only [ha0, ↓reduceIte]; rw [Nat.cast_sub hq1]; push_cast; ring
    · simp only [ha0, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]; push_cast; ring
    · simp only [ha0, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]; push_cast; ring
  | k + 1, Q, hQ, a => by
    have hiso : ¬ Q.Anisotropic :=
      QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three Q
        (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨⟨n, w⟩, hequiv⟩ := TauCeti.exists_hyperbolicPlane_prod_equivalent Q hQ hiso
    obtain ⟨e⟩ := hequiv
    have hn : n = 2 * (k + 1) := by
      have hfr := e.toLinearEquiv.finrank_eq
      dsimp only at hfr
      rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun] at hfr
      omega
    subst hn
    let Q' : QuadraticForm K (Fin (2 * (k + 1)) → K) := TauCeti.presentedForm ⟨2 * (k + 1), w⟩
    have hQ' : Q'.Nondegenerate := TauCeti.nondegenerate_presentedForm ⟨2 * (k + 1), w⟩
    have hdet : Q.detSquareClass = quadraticChar K (-1) * Q'.detSquareClass := by
      rw [Equivalent.detSquareClass_eq ⟨e⟩, detSquareClass_prod, detSquareClass_hyperbolicPlane]
    have hε2 : quadraticChar K (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
    have hσ : Q.detSquareClass * quadraticChar K (-1) ^ (k + 2) =
        Q'.detSquareClass * quadraticChar K (-1) ^ (k + 1) := by
      rw [hdet]
      linear_combination Q'.detSquareClass * quadraticChar K (-1) ^ (k + 1) * hε2
    rw [Nat.card_congr (equivalentFiberEquiv e a)]
    change (Nat.card {z : (Fin 2 → K) × (Fin (2 * (k + 1)) → K) //
      ((TauCeti.hyperbolicPlane K).prod Q') z = a} : ℤ) = _
    rw [natCard_fiber_hyperbolicPlane_prod Q' a, Module.finrank_fin_fun,
      natCard_fiber_fin_even_aux k Q' hQ' a]
    dsimp only
    set c_det := Q'.detSquareClass
    rw [hσ, show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
      show (Nat.card K : ℤ) ^ (2 * (k + 1)) =
        (Nat.card K : ℤ) ^ (2 * (k + 1) - 1) * (Nat.card K : ℤ) by
          rw [← pow_succ, show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]]
    split_ifs <;> ring

/-- **Odd-rank fiber count**: for a regular quadratic form $Q$ of odd rank $m = 2 r + 1$ over a
finite field $K$ with $2 \in K^\times$ and any scalar $a \in K$ (both zero and nonzero),
$|\{v \in V : Q(v) = a\}| = q^{2 r} + \chi(Q) \eta(-1)^r \eta(a) q^r$. -/
theorem natCard_fiber_eq_of_odd {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {r : ℕ}
    (hm : Module.finrank K V = 2 * r + 1) (a : K) :
    (Nat.card {v : V // Q v = a} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * r) +
        Q.detSquareClass * quadraticChar K (-1) ^ r * quadraticChar K a * (Nat.card K : ℤ) ^ r := by
  let b := Module.finBasisOfFinrankEq K V hm
  let e : Q.IsometryEquiv (Q.comp b.equivFun.symm.toLinearMap) :=
    QuadraticMap.isometryEquivOfCompLinearEquiv Q b.equivFun.symm
  have hQ' : (Q.comp b.equivFun.symm.toLinearMap).Nondegenerate := e.nondegenerate_iff.mp hQ
  rw [Nat.card_congr (equivalentFiberEquiv e a), Equivalent.detSquareClass_eq ⟨e⟩]
  exact natCard_fiber_fin_odd_aux r _ hQ' a

/-- **Odd-rank nonzero fiber count**: specialization of `natCard_fiber_eq_of_odd` to $a \neq 0$. -/
theorem natCard_fiber_eq_of_odd_of_ne_zero {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {r : ℕ}
    (hm : Module.finrank K V = 2 * r + 1) {a : K} (_ha : a ≠ 0) :
    (Nat.card {v : V // Q v = a} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * r) +
        Q.detSquareClass * quadraticChar K (-1) ^ r * quadraticChar K a * (Nat.card K : ℤ) ^ r :=
  natCard_fiber_eq_of_odd Q hQ hm a

/-- **Even-rank nonzero fiber count**: for a regular quadratic form $Q$ of positive even rank
$m = 2 r$ ($r \ge 1$) over a finite field $K$ with $2 \in K^\times$ and any $a \neq 0$,
$|\{v \in V : Q(v) = a\}| = q^{2 r - 1} - \chi(Q) \eta(-1)^r q^{r - 1}$. -/
theorem natCard_fiber_eq_of_even_of_ne_zero {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {r : ℕ}
    (hm : Module.finrank K V = 2 * r) (hr : 1 ≤ r) {a : K} (ha : a ≠ 0) :
    (Nat.card {v : V // Q v = a} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * r - 1) -
        Q.detSquareClass * quadraticChar K (-1) ^ r * (Nat.card K : ℤ) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let b := Module.finBasisOfFinrankEq K V hm
  let e : Q.IsometryEquiv (Q.comp b.equivFun.symm.toLinearMap) :=
    QuadraticMap.isometryEquivOfCompLinearEquiv Q b.equivFun.symm
  have hQ' : (Q.comp b.equivFun.symm.toLinearMap).Nondegenerate := e.nondegenerate_iff.mp hQ
  rw [Nat.card_congr (equivalentFiberEquiv e a), Equivalent.detSquareClass_eq ⟨e⟩,
    natCard_fiber_fin_even_aux k _ hQ' a]
  simp [ha]

/-- In rank zero (`Module.finrank K V = 0`), the zero fiber `{v : V // Q v = 0}` has cardinality
$1$. -/
theorem natCard_fiber_zero_of_finrank_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) (hm : Module.finrank K V = 0) :
    Nat.card {v : V // Q v = 0} = 1 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hm
  have _ : Unique {v : V // Q v = 0} :=
    { default := ⟨0, map_zero Q⟩
      uniq := fun v ↦ Subtype.ext (Subsingleton.elim v.1 0) }
  exact Nat.card_unique

/-- **Odd-rank zero fiber count**: for a regular quadratic form $Q$ of odd rank $m$ over a finite
field $K$ with $2 \in K^\times$, $|\{v \in V : Q(v) = 0\}| = |K|^{m - 1}$. -/
theorem natCard_fiber_zero_of_odd {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hm : Odd (Module.finrank K V)) :
    Nat.card {v : V // Q v = 0} = Nat.card K ^ (Module.finrank K V - 1) := by
  cases nonempty_fintype K
  classical
  obtain ⟨r, hr⟩ := hm
  have hcard := natCard_fiber_eq_of_odd Q hQ hr 0
  rw [quadraticChar_zero, mul_zero, zero_mul, add_zero] at hcard
  rw [hr, Nat.add_sub_cancel]
  exact Int.ofNat.inj (by simpa using hcard)

/-- **Even-rank zero fiber count**: for a regular quadratic form $Q$ of positive even rank $m = 2 r$
($r \ge 1$) over a finite field $K$ with $2 \in K^\times$,
$|\{v \in V : Q(v) = 0\}| = q^{2 r - 1} + \chi(Q) \eta(-1)^r (q - 1) q^{r - 1}$. -/
theorem natCard_fiber_zero_of_even {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {r : ℕ}
    (hm : Module.finrank K V = 2 * r) (hr : 1 ≤ r) :
    (Nat.card {v : V // Q v = 0} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * r - 1) +
        Q.detSquareClass * quadraticChar K (-1) ^ r *
          ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let b := Module.finBasisOfFinrankEq K V hm
  let e : Q.IsometryEquiv (Q.comp b.equivFun.symm.toLinearMap) :=
    QuadraticMap.isometryEquivOfCompLinearEquiv Q b.equivFun.symm
  have hQ' : (Q.comp b.equivFun.symm.toLinearMap).Nondegenerate := e.nondegenerate_iff.mp hQ
  rw [Nat.card_congr (equivalentFiberEquiv e 0), Equivalent.detSquareClass_eq ⟨e⟩,
    natCard_fiber_fin_even_aux k _ hQ' 0]
  simp

/-- **Lidl–Niederreiter Exact Fiber Count**: unified exact cardinality of $\{v \in V : Q(v) = a\}$
for any finite-dimensional regular quadratic form $Q$ over a finite field $K$ with
$2 \in K^\times$ and any scalar $a \in K$. -/
theorem natCard_fiber_eq_of_nondegenerate {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (a : K) :
    (Nat.card {v : V // Q v = a} : ℤ) =
      let m := Module.finrank K V
      let r := m / 2
      let q : ℤ := Nat.card K
      let σ : ℤ := Q.detSquareClass * quadraticChar K (-1) ^ r
      if m = 0 then
        if a = 0 then 1 else 0
      else if m % 2 = 1 then
        q ^ (2 * r) + σ * quadraticChar K a * q ^ r
      else if a = 0 then
        q ^ (2 * r - 1) + σ * (q - 1) * q ^ (r - 1)
      else
        q ^ (2 * r - 1) - σ * q ^ (r - 1) := by
  dsimp only
  split_ifs with hm0 ha0 hmod ha0'
  · rw [ha0, natCard_fiber_zero_of_finrank_eq_zero Q hm0, Nat.cast_one]
  · have : Subsingleton V := Module.finrank_zero_iff.mp hm0
    have : IsEmpty {v : V // Q v = a} :=
      ⟨fun v ↦ ha0 (by rw [← v.2, Subsingleton.elim v.1 0, map_zero])⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · exact natCard_fiber_eq_of_odd Q hQ (by omega) a
  · rw [ha0']
    exact natCard_fiber_zero_of_even Q hQ (by omega) (by omega)
  · exact natCard_fiber_eq_of_even_of_ne_zero Q hQ (by omega) (by omega) ha0'

private lemma natCard_ne_zero_isotropic_add_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Nat.card {v : V // v ≠ 0 ∧ Q v = 0} + 1 = Nat.card {v : V // Q v = 0} := by
  have : Finite V := Module.finite_of_finite K
  cases nonempty_fintype V
  classical
  let Z := {v : V // Q v = 0}
  have hsplit : Nat.card {z : Z // z.1 ≠ 0} + Nat.card {z : Z // ¬ z.1 ≠ 0} = Nat.card Z := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun z : Z ↦ z.1 ≠ 0))
  have heq_ne : {z : Z // z.1 ≠ 0} ≃ {v : V // v ≠ 0 ∧ Q v = 0} :=
    { toFun := fun z ↦ ⟨z.1.1, ⟨z.2, z.1.2⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Unique {z : Z // ¬ z.1 ≠ 0} :=
    { default := ⟨⟨0, map_zero Q⟩, not_not.mpr rfl⟩
      uniq := fun z ↦ Subtype.ext (Subtype.ext (not_not.mp z.2)) }
  have h1_card : Nat.card {z : Z // ¬ z.1 ≠ 0} = 1 := Nat.card_unique
  rw [Nat.card_congr heq_ne, h1_card] at hsplit
  exact hsplit

/-- In rank zero (`Module.finrank K V = 0`), there are $0$ nonzero isotropic vectors. -/
theorem natCard_ne_zero_isotropic_of_finrank_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) (hm : Module.finrank K V = 0) :
    Nat.card {v : V // v ≠ 0 ∧ Q v = 0} = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hm
  have : IsEmpty {v : V // v ≠ 0 ∧ Q v = 0} := ⟨fun v ↦ v.2.1 (Subsingleton.elim v.1 0)⟩
  exact Nat.card_of_isEmpty

/-- **Odd-rank nonzero isotropic count**: for a regular quadratic form $Q$ of odd rank $m$ over a
finite field $K$ with $2 \in K^\times$,
$|\{v \in V \setminus \{0\} : Q(v) = 0\}| = |K|^{m - 1} - 1$. -/
theorem natCard_ne_zero_isotropic_of_odd {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hm : Odd (Module.finrank K V)) :
    Nat.card {v : V // v ≠ 0 ∧ Q v = 0} = Nat.card K ^ (Module.finrank K V - 1) - 1 := by
  have h := natCard_ne_zero_isotropic_add_one Q
  rw [natCard_fiber_zero_of_odd Q hQ hm] at h
  omega

/-- **Even-rank factored nonzero isotropic count**: for a regular quadratic form $Q$ of positive
even rank $m = 2 r$ ($r \ge 1$) over a finite field $K$ with $2 \in K^\times$,
$|\{v \in V \setminus \{0\} : Q(v) = 0\}| =
(q^r - \chi(Q) \eta(-1)^r)(q^{r - 1} + \chi(Q) \eta(-1)^r)$. -/
theorem natCard_ne_zero_isotropic_of_even {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {r : ℕ}
    (hm : Module.finrank K V = 2 * r) (hr : 1 ≤ r) :
    (Nat.card {v : V // v ≠ 0 ∧ Q v = 0} : ℤ) =
      ((Nat.card K : ℤ) ^ r - Q.detSquareClass * quadraticChar K (-1) ^ r) *
        ((Nat.card K : ℤ) ^ (r - 1) + Q.detSquareClass * quadraticChar K (-1) ^ r) := by
  have h1 : (Nat.card {v : V // v ≠ 0 ∧ Q v = 0} : ℤ) + 1 =
      (Nat.card {v : V // Q v = 0} : ℤ) := by
    exact_mod_cast natCard_ne_zero_isotropic_add_one Q
  rw [natCard_fiber_zero_of_even Q hQ hm hr] at h1
  set q : ℤ := (Nat.card K : ℤ)
  set σ : ℤ := Q.detSquareClass * quadraticChar K (-1) ^ r
  have hχ2 : Q.detSquareClass ^ 2 = 1 := by
    rcases detSquareClass_eq_one_or_neg_one hQ with h | h <;> rw [h] <;> rfl
  have hε2 : (quadraticChar K (-1) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_pow]
  have hσ2 : σ ^ 2 = 1 := by rw [show σ = _ from rfl, mul_pow, hχ2, hε2, mul_one]
  have h2r1 : q ^ (2 * r - 1) = q ^ r * q ^ (r - 1) := by
    rw [← pow_add, show r + (r - 1) = 2 * r - 1 by omega]
  have hqr : q ^ r = q * q ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
  rw [h2r1] at h1
  rw [hqr] at h1 ⊢
  linear_combination h1 + hσ2

/-- **Unified Nonzero Isotropic Vector Count**: exact cardinality of
$\{v \in V \setminus \{0\} : Q(v) = 0\}$ across rank $0$, odd ranks, and positive even ranks. -/
theorem natCard_ne_zero_isotropic_eq {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (Nat.card {v : V // v ≠ 0 ∧ Q v = 0} : ℤ) =
      let m := Module.finrank K V
      let r := m / 2
      let q : ℤ := Nat.card K
      let σ : ℤ := Q.detSquareClass * quadraticChar K (-1) ^ r
      if m = 0 then
        0
      else if m % 2 = 1 then
        q ^ (m - 1) - 1
      else
        (q ^ r - σ) * (q ^ (r - 1) + σ) := by
  dsimp only
  split_ifs with hm0 hmod
  · rw [natCard_ne_zero_isotropic_of_finrank_eq_zero Q hm0, Nat.cast_zero]
  · have hodd : Odd (Module.finrank K V) := ⟨Module.finrank K V / 2, by omega⟩
    have hle : 1 ≤ Nat.card K ^ (Module.finrank K V - 1) :=
      Nat.one_le_pow _ _ Nat.card_pos
    rw [natCard_ne_zero_isotropic_of_odd Q hQ hodd, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  · exact natCard_ne_zero_isotropic_of_even Q hQ (by omega) (by omega)

end LidlNiederreiter

/-! ### Concrete separating witnesses over `ZMod 3` and `ZMod 5` -/

section ConcreteWitnesses

private lemma binaryDiagonalStats {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (w₀ w₁ a : K) (ha : a ≠ 0) {χ : ℤ}
    (hχ : quadraticChar K (w₀ * w₁) = χ) (hχ_ne : χ ≠ 0) :
    let Q : QuadraticForm K (Fin 2 → K) := QuadraticMap.weightedSumSquares K ![w₀, w₁]
    Q.detSquareClass = χ ∧
      (Nat.card {x : Fin 2 → K // Q x = 0} : ℤ) =
        (Nat.card K : ℤ) + χ * quadraticChar K (-1) * ((Nat.card K : ℤ) - 1) ∧
      (Nat.card {x : Fin 2 → K // x ≠ 0 ∧ Q x = 0} : ℤ) =
        ((Nat.card K : ℤ) - χ * quadraticChar K (-1)) * (1 + χ * quadraticChar K (-1)) ∧
      (Nat.card {x : Fin 2 → K // Q x = a} : ℤ) =
        (Nat.card K : ℤ) - χ * quadraticChar K (-1) := by
  dsimp only
  let Q : QuadraticForm K (Fin 2 → K) := QuadraticMap.weightedSumSquares K ![w₀, w₁]
  have hdet : Q.detSquareClass = χ := by
    rw [show Q.detSquareClass = detSquareClass (QuadraticMap.weightedSumSquares K ![w₀, w₁])
      from rfl, detSquareClass_weightedSumSquares, Fin.prod_univ_two]
    simpa using hχ
  have hQ : Q.Nondegenerate := (detSquareClass_ne_zero_iff Q).mp (hdet ▸ hχ_ne)
  have h0 := natCard_fiber_zero_of_even Q hQ (r := 1) (by simp) le_rfl
  have hne0 := natCard_ne_zero_isotropic_of_even Q hQ (r := 1) (by simp) le_rfl
  have h1 := natCard_fiber_eq_of_even_of_ne_zero Q hQ (r := 1) (by simp) le_rfl ha
  simp only [hdet, show 2 * 1 - 1 = 1 from rfl, Nat.sub_self, pow_zero, pow_one, mul_one] at h0 h1
  simp only [hdet, Nat.sub_self, pow_zero, pow_one] at hne0
  exact ⟨hdet, h0, hne0, h1⟩

/-- Over $\mathbb{F}_3$, the anisotropic sum of two squares $x_0^2 + x_1^2$ has
`detSquareClass = 1`, $1$ isotropic vector ($0$ nonzero isotropic vectors), and $4$ solutions to
$x_0^2 + x_1^2 = 1$. -/
theorem natCard_sum_two_sq_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) :=
      QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3), 1]
    Q.detSquareClass = 1 ∧
      Nat.card {x : Fin 2 → ZMod 3 // Q x = 0} = 1 ∧
      Nat.card {x : Fin 2 → ZMod 3 // x ≠ 0 ∧ Q x = 0} = 0 ∧
      Nat.card {x : Fin 2 → ZMod 3 // Q x = 1} = 4 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  dsimp only
  obtain ⟨hdet, h0, hne0, h1⟩ :=
    binaryDiagonalStats (1 : ZMod 3) 1 1 (by decide) (χ := 1) (by decide) (by decide)
  have hχm1 : quadraticChar (ZMod 3) (-1) = -1 := by decide
  rw [hχm1, Nat.card_zmod] at h0 hne0 h1
  refine ⟨hdet, ?_, ?_, ?_⟩ <;> omega

/-- Over $\mathbb{F}_3$, the hyperbolic plane $x_0^2 - x_1^2$ has `detSquareClass = -1`, $5$
isotropic vectors ($4$ nonzero isotropic vectors), and $2$ solutions to $x_0^2 - x_1^2 = 1$. -/
theorem natCard_hyperbolicPlane_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let Q : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) := TauCeti.hyperbolicPlane (ZMod 3)
    Q.detSquareClass = -1 ∧
      Nat.card {x : Fin 2 → ZMod 3 // Q x = 0} = 5 ∧
      Nat.card {x : Fin 2 → ZMod 3 // x ≠ 0 ∧ Q x = 0} = 4 ∧
      Nat.card {x : Fin 2 → ZMod 3 // Q x = 1} = 2 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  dsimp only
  rw [hyperbolicPlane_eq_weightedSumSquares]
  obtain ⟨hdet, h0, hne0, h1⟩ :=
    binaryDiagonalStats (1 : ZMod 3) (-1) 1 (by decide) (χ := -1) (by decide) (by decide)
  have hχm1 : quadraticChar (ZMod 3) (-1) = -1 := by decide
  rw [hχm1, Nat.card_zmod] at h0 hne0 h1
  refine ⟨hdet, ?_, ?_, ?_⟩ <;> omega

/-- Over $\mathbb{F}_3$, $x_0^2 + x_1^2$ and $x_0^2 - x_1^2$ have distinct `detSquareClass` values
and are not isometric. -/
theorem not_equivalent_sum_two_sq_hyperbolicPlane_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    ¬ (QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3), 1]).Equivalent
        (TauCeti.hyperbolicPlane (ZMod 3)) := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  dsimp only
  intro h
  have heq := Equivalent.detSquareClass_eq
    (Q₁ := (QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3), 1] :
      QuadraticForm (ZMod 3) (Fin 2 → ZMod 3)))
    (Q₂ := (TauCeti.hyperbolicPlane (ZMod 3) : QuadraticForm (ZMod 3) (Fin 2 → ZMod 3))) h
  have h1 := natCard_sum_two_sq_zmod_three.1
  have h2 := natCard_hyperbolicPlane_zmod_three.1
  rw [h1, h2] at heq
  omega

/-- Over $\mathbb{F}_5$, since $-1 = 2^2$, $x_0^2 + x_1^2$ and $x_0^2 - x_1^2$ share
`detSquareClass = 1` and are isometric. -/
theorem equivalent_sum_two_sq_hyperbolicPlane_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    (QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), 1]).Equivalent
      (TauCeti.hyperbolicPlane (ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  let Q₁ : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), 1]
  let Q₂ : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) := TauCeti.hyperbolicPlane (ZMod 5)
  have hdet1 : Q₁.detSquareClass = 1 :=
    (binaryDiagonalStats (1 : ZMod 5) 1 1 (by decide) (χ := 1) (by decide) (by decide)).1
  have hdet2 : Q₂.detSquareClass = 1 := by
    change detSquareClass (TauCeti.hyperbolicPlane (ZMod 5)) = 1
    rw [detSquareClass_hyperbolicPlane]
    decide
  have hQ1 : Q₁.Nondegenerate := (detSquareClass_ne_zero_iff Q₁).mp (by rw [hdet1]; decide)
  exact (equivalent_iff_finrank_eq_and_detSquareClass_eq Q₁ hQ1 Q₂
    TauCeti.nondegenerate_hyperbolicPlane).mpr ⟨rfl, hdet1.trans hdet2.symm⟩

/-- Over $\mathbb{F}_5$, the split binary form $x_0^2 + x_1^2$ has $9$ isotropic vectors ($8$
nonzero isotropic vectors) and $4$ solutions to $x_0^2 + x_1^2 = 1$. -/
theorem natCard_sum_two_sq_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
      QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), 1]
    Nat.card {x : Fin 2 → ZMod 5 // Q x = 0} = 9 ∧
      Nat.card {x : Fin 2 → ZMod 5 // x ≠ 0 ∧ Q x = 0} = 8 ∧
      Nat.card {x : Fin 2 → ZMod 5 // Q x = 1} = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  obtain ⟨_, h0, hne0, h1⟩ :=
    binaryDiagonalStats (1 : ZMod 5) 1 1 (by decide) (χ := 1) (by decide) (by decide)
  have hχm1 : quadraticChar (ZMod 5) (-1) = 1 := by decide
  rw [hχm1, Nat.card_zmod] at h0 hne0 h1
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Over $\mathbb{F}_5$, the nonsplit binary form $x_0^2 - 2 x_1^2$ has `detSquareClass = -1`,
$1$ isotropic vector ($0$ nonzero isotropic vectors), and $6$ solutions to $x_0^2 - 2 x_1^2 = 1$. -/
theorem natCard_nonsplit_binary_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    let Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
      QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), -2]
    Q.detSquareClass = -1 ∧
      Nat.card {x : Fin 2 → ZMod 5 // Q x = 0} = 1 ∧
      Nat.card {x : Fin 2 → ZMod 5 // x ≠ 0 ∧ Q x = 0} = 0 ∧
      Nat.card {x : Fin 2 → ZMod 5 // Q x = 1} = 6 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  obtain ⟨hdet, h0, hne0, h1⟩ :=
    binaryDiagonalStats (1 : ZMod 5) (-2) 1 (by decide) (χ := -1) (by decide) (by decide)
  have hχm1 : quadraticChar (ZMod 5) (-1) = 1 := by decide
  rw [hχm1, Nat.card_zmod] at h0 hne0 h1
  refine ⟨hdet, ?_, ?_, ?_⟩ <;> omega

end ConcreteWitnesses

end QuadraticForm

end
