/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Ladder.Relations
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Limit
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralClosure
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.RingTheory.AdjoinRoot.Factors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Projective `x`-line pairs, Montgomery ladder heights, and Mordell–Weil scaling

This module bridges Montgomery `x`-only projective coordinates (`TauCeti.Montgomery.Pair`,
`TauCeti.Montgomery.double`, `TauCeti.Montgomery.coordinates`, and
`TauCeti.Montgomery.LadderRel`) with Mathlib's projective and naïve heights (`Height.logHeight`,
`Projectivization.logHeight`, `WeierstrassCurve.Affine.Point.naiveHeight`) and TauCeti's
canonical-height and Mordell–Weil pairing theory (`Point.canonicalHeight`,
`neronTatePairingModTorsion`, `WeierstrassCurve.Affine.regulator`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

In namespace `NumberTheory.MordellWeilMontgomeryInterop`:

* `montgomeryPairVecEquiv`: equivalence between raw Montgomery pairs `TauCeti.Montgomery.Pair R`
  and coordinate vectors `Fin 2 → R`.
* `montgomeryPair_vec_homogScaling_equiv`: projective equivalence on nonzero pairs via nonzero
  scalar multipliers and scaling invariance of `toProj`.
* `montgomeryPair_mulHeight_smul`, `montgomeryPair_logHeight_smul`, and
  `montgomeryPair_logHeight_eq_of_toProj_eq`: invariance of multiplicative and logarithmic heights
  under nonzero scaling and projective equivalence.
* `montgomeryDouble_vec_smul` and `montgomeryDouble_logHeight_smul`: degree-4 homogeneity of
  Montgomery doubling on coordinate vectors and logarithmic height invariance under nonzero
  scaling.
* `montgomeryCoordinates_logHeight_sub_naiveHeight_le` and
  `montgomeryCoordinates_logHeight_unitB_eq_naiveHeight`: bounded deviation `≤ Height.logHeight₁ B`
  between Montgomery projective `x`-height and the Weierstrass naïve height, with exact equality
  when `B = 1`.
* `montgomeryLadder_logHeight_eq_nsmul`: logarithmic height invariance along
  `TauCeti.Montgomery.LadderRel`.
* `tendsto_montgomeryCoordinates_two_pow_logHeight_div_four_pow`: dynamical limit recovery of the
  Néron–Tate canonical height from `2^n`-scaled Montgomery pairs.
* `neronTatePairing_quadraticallyDoubles_simp`: quadratic doubling and bilinearity scaling of
  `neronTatePairingModTorsion`.
* `rankZeroMontgomery_regulatorOne_witness`: unconditional explicit 2-descent verification that
  the Montgomery curve `y² = x³ + x² + x` over `ℚ` (`TauCeti.Montgomery.model 1 1`) is elliptic,
  has Mordell–Weil rank `0`, and has regulator `1`.
-/

public section

namespace NumberTheory.MordellWeilMontgomeryInterop

open Filter Height Module NumberField Polynomial TauCeti.Montgomery WeierstrassCurve
open scoped LinearAlgebra.Projectivization NumberField Topology

/-! ### 1. Projective `x`-line pairs and homogeneous scaling -/

section PairEquiv

/-- Equivalence identifying raw Montgomery pairs `(X, Z)` with coordinate vectors
`Fin 2 → R`. -/
@[expose]
def montgomeryPairVecEquiv (R : Type*) : Pair R ≃ (Fin 2 → R) where
  toFun := (Pair.vec : Pair R → Fin 2 → R)
  invFun v := ⟨v 0, v 1⟩
  left_inv p := Pair.ext (Pair.vec_apply_zero p) (Pair.vec_apply_one p)
  right_inv v := by
    ext i
    fin_cases i
    · exact Pair.vec_apply_zero ⟨v 0, v 1⟩
    · exact Pair.vec_apply_one ⟨v 0, v 1⟩

@[simp]
theorem montgomeryPairVecEquiv_apply (R : Type*) (p : Pair R) :
    montgomeryPairVecEquiv R p = p.vec :=
  rfl

@[simp]
theorem montgomeryPairVecEquiv_symm_apply (R : Type*) (v : Fin 2 → R) :
    (montgomeryPairVecEquiv R).symm v = ⟨v 0, v 1⟩ :=
  rfl

theorem montgomeryPairVecEquiv_zero (R : Type*) [Zero R] :
    montgomeryPairVecEquiv R 0 = 0 := by
  ext i
  fin_cases i
  · simp [montgomeryPairVecEquiv_apply]
  · simp [montgomeryPairVecEquiv_apply]

theorem montgomeryPairVecEquiv_smul (R : Type*) [Mul R] (c : R) (p : Pair R) :
    montgomeryPairVecEquiv R (c • p) = c • montgomeryPairVecEquiv R p := by
  simp only [montgomeryPairVecEquiv_apply, Pair.vec_smul]

end PairEquiv

section HomogScaling

variable {K : Type*} [Field K]

/-- Two nonzero raw Montgomery pairs determine the same point of `ℙ K (Fin 2 → K)` if and only
if their coordinate vectors differ by a unit scalar, and nonzero scaling acts compatibly on raw
vectors and projective classes. -/
theorem montgomeryPair_vec_homogScaling_equiv {p q : Pair K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p.toProj hp = q.toProj hq ↔ ∃ c : Kˣ, (c : K) • q.vec = p.vec) ∧
      ∀ {c : K} (hc : c ≠ 0),
        (c • p).vec = c • p.vec ∧
          (c • p).toProj (Pair.smul_eq_zero.not.mpr (not_or.mpr ⟨hc, hp⟩)) = p.toProj hp := by
  refine ⟨⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩, fun {c} hc ↦ ⟨Pair.vec_smul c p, ?_⟩⟩
  · rw [Pair.toProj_eq_toProj_iff, Pair.cross_eq_zero_iff_exists_smul hq] at h
    obtain ⟨c, hc⟩ := h
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hp
      rw [← hc]
      exact Pair.smul_eq_zero.mpr (.inl rfl)
    refine ⟨Units.mk0 c hc0, ?_⟩
    rw [Units.val_mk0, ← Pair.vec_smul, hc]
  · rw [Pair.toProj_eq_toProj_iff, Pair.cross_eq_zero_iff_exists_smul hq]
    refine ⟨(u : K), Pair.vec_injective ?_⟩
    rw [Pair.vec_smul, hu]
  · rw [Pair.toProj_eq_toProj_iff, Pair.smul_cross, Pair.cross_self, mul_zero]

section HeightScaling

variable [AdmissibleAbsValues K]

/-- Scaling a raw Montgomery pair by a nonzero field element preserves multiplicative height. -/
theorem montgomeryPair_mulHeight_smul {c : K} (hc : c ≠ 0) (p : Pair K) :
    mulHeight (c • p).vec = mulHeight p.vec := by
  rw [Pair.vec_smul, mulHeight_smul_eq_mulHeight p.vec hc]

/-- Scaling a raw Montgomery pair by a nonzero field element preserves logarithmic height. -/
theorem montgomeryPair_logHeight_smul {c : K} (hc : c ≠ 0) (p : Pair K) :
    logHeight (c • p).vec = logHeight p.vec := by
  rw [Pair.vec_smul, logHeight_smul_eq_logHeight p.vec hc]

/-- Nonzero raw Montgomery pairs representing the same projective point have equal logarithmic
heights. -/
theorem montgomeryPair_logHeight_eq_of_toProj_eq {p q : Pair K} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.toProj hp = q.toProj hq) :
    logHeight p.vec = logHeight q.vec := by
  rw [← Projectivization.logHeight_mk (Pair.vec_eq_zero_iff.not.mpr hp), ← Pair.toProj_def p hp,
    h, Pair.toProj_def q hq, Projectivization.logHeight_mk]

end HeightScaling

end HomogScaling

/-! ### 2. Degree-4 dynamical doubling and Montgomery ladder height bridge -/

section DoublingHeight

/-- Montgomery doubling acts on coordinate vectors homogeneously of degree four. -/
theorem montgomeryDouble_vec_smul {R : Type*} [CommRing R] (N D c : R) (p : Pair R) :
    (double N D (c • p)).vec = c ^ 4 • (double N D p).vec := by
  rw [double_smul, Pair.vec_smul]

/-- Nonzero scaling of the input pair preserves the logarithmic height of the doubled pair. -/
theorem montgomeryDouble_logHeight_smul {K : Type*} [Field K] [AdmissibleAbsValues K]
    (N D : K) {c : K} (hc : c ≠ 0) (p : Pair K) :
    logHeight (double N D (c • p)).vec = logHeight (double N D p).vec := by
  rw [montgomeryDouble_vec_smul, logHeight_smul_eq_logHeight _ (pow_ne_zero 4 hc)]

end DoublingHeight

section CoordinatesHeight

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- The coordinate pair of the point at infinity has logarithmic height zero. -/
theorem montgomeryCoordinates_logHeight_zero (A B : K) :
    logHeight (coordinates A B (0 : (model A B).toAffine.Point)).vec = 0 := by
  rw [coordinates_zero]
  have hv : (⟨1, 0⟩ : Pair K).vec = ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hv, ← logHeight₁_div_eq_logHeight 1 0, div_zero, logHeight₁_zero]

/-- On an affine point `(x, y)` of the monic Montgomery model, the coordinate pair has
logarithmic height `logHeight₁ (x / B)`. -/
theorem montgomeryCoordinates_logHeight_some {A B x y : K}
    (h : (model A B).toAffine.Nonsingular x y) :
    logHeight (coordinates A B (.some x y h)).vec = logHeight₁ (x / B) := by
  rw [coordinates_some]
  have hv : (⟨x, B⟩ : Pair K).vec = ![x, B] := by
    ext i
    fin_cases i <;> simp
  rw [hv, logHeight₁_div_eq_logHeight]

/-- On any nonzero point `P` of the monic Montgomery model, the coordinate pair has logarithmic
height `logHeight₁ (P.xRep 0 / B)`. -/
theorem montgomeryCoordinates_logHeight_eq_logHeight₁ {A B : K}
    {P : (model A B).toAffine.Point} (hP : P ≠ 0) :
    logHeight (coordinates A B P).vec = logHeight₁ (P.xRep 0 / B) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (hP Affine.Point.zero_def.symm).elim
  · rw [montgomeryCoordinates_logHeight_some, Affine.Point.xRep_some]
    rfl

/-- Case-free expression for the logarithmic height of `coordinates A B P` for every point `P`,
including infinity. -/
theorem montgomeryCoordinates_logHeight_eq_ite [DecidableEq K] (A B : K)
    (P : (model A B).toAffine.Point) :
    logHeight (coordinates A B P).vec = if P = 0 then 0 else logHeight₁ (P.xRep 0 / B) := by
  split_ifs with hP
  · subst hP
    exact montgomeryCoordinates_logHeight_zero A B
  · exact montgomeryCoordinates_logHeight_eq_logHeight₁ hP

/-- For `B ≠ 0`, the logarithmic height of the Montgomery coordinate pair differs from the
Weierstrass naïve height by at most `logHeight₁ B`. -/
theorem montgomeryCoordinates_logHeight_sub_naiveHeight_le {A B : K} (hB : B ≠ 0)
    (P : (model A B).toAffine.Point) :
    |logHeight (coordinates A B P).vec - P.naiveHeight| ≤ logHeight₁ B := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, montgomeryCoordinates_logHeight_zero,
      Affine.Point.naiveHeight_zero, sub_self, abs_zero]
    exact zero_le_logHeight₁ B
  · rw [montgomeryCoordinates_logHeight_some h, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have h1 : logHeight₁ (x / B) - logHeight₁ x ≤ logHeight₁ B := by
      have hm := logHeight₁_mul_le x B⁻¹
      rw [← div_eq_mul_inv, logHeight₁_inv] at hm
      linarith
    have h2 : logHeight₁ x - logHeight₁ (x / B) ≤ logHeight₁ B := by
      have hm := logHeight₁_mul_le (x / B) B
      rw [div_mul_cancel₀ _ hB] at hm
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- When `B = 1`, the Montgomery coordinate pair has logarithmic height exactly equal to the
Weierstrass naïve height of every point `P`. -/
theorem montgomeryCoordinates_logHeight_unitB_eq_naiveHeight (A : K)
    (P : (model A 1).toAffine.Point) :
    logHeight (coordinates A 1 P).vec = P.naiveHeight := by
  have h := montgomeryCoordinates_logHeight_sub_naiveHeight_le (A := A) (B := (1 : K))
    one_ne_zero P
  rw [logHeight₁_one, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- Doubling the Montgomery coordinate pair of `P` preserves the logarithmic height of the
coordinate pair of `P + P`. -/
theorem montgomeryDouble_coordinates_logHeight_eq [DecidableEq K] {A B N D : K}
    (hB : B ≠ 0) (hD : D ≠ 0) (hND : 4 * N = (A + 2) * D)
    (P : (model A B).toAffine.Point) :
    logHeight (double N D (coordinates A B P)).vec =
      logHeight (coordinates A B (P + P)).vec := by
  obtain ⟨h1, h2⟩ := double_coordinates hD hND P
  refine montgomeryPair_logHeight_eq_of_toProj_eq h1 (coordinates_ne_zero hB (P + P)) ?_
  exact (Pair.toProj_eq_toProj_iff h1 (coordinates_ne_zero hB (P + P))).mpr h2

/-- Along any derivation of the binary Montgomery-ladder relation `LadderRel N D S n U V`, the
logarithmic height of `U` equals that of `coordinates A B (n • P)`. -/
theorem montgomeryLadder_logHeight_eq_nsmul [DecidableEq K] {A B N D : K}
    {S U V : Pair K} {n : ℕ} (h : LadderRel N D S n U V) (h₂ : (2 : K) ≠ 0)
    (hB : B ≠ 0) (hD : D ≠ 0) (hND : 4 * N = (A + 2) * D)
    {P : (model A B).toAffine.Point} (hS : S ≠ 0)
    (hSP : S.cross (coordinates A B P) = 0) (hP : P ≠ 0)
    (hPT : P ≠ twoTorsionPoint A hB) :
    logHeight U.vec = logHeight (coordinates A B (n • P)).vec := by
  obtain ⟨hU, hUP, -, -⟩ := h.coordinates h₂ hB hD hND hS hSP hP hPT
  refine montgomeryPair_logHeight_eq_of_toProj_eq hU (coordinates_ne_zero hB (n • P)) ?_
  exact (Pair.toProj_eq_toProj_iff hU (coordinates_ne_zero hB (n • P))).mpr hUP

/-- Along any derivation of `LadderRel N D S n U V`, the logarithmic height of the companion pair
`V` equals that of `coordinates A B ((n + 1) • P)`. -/
theorem montgomeryLadder_succ_logHeight_eq_nsmul [DecidableEq K] {A B N D : K}
    {S U V : Pair K} {n : ℕ} (h : LadderRel N D S n U V) (h₂ : (2 : K) ≠ 0)
    (hB : B ≠ 0) (hD : D ≠ 0) (hND : 4 * N = (A + 2) * D)
    {P : (model A B).toAffine.Point} (hS : S ≠ 0)
    (hSP : S.cross (coordinates A B P) = 0) (hP : P ≠ 0)
    (hPT : P ≠ twoTorsionPoint A hB) :
    logHeight V.vec = logHeight (coordinates A B ((n + 1) • P)).vec := by
  obtain ⟨-, -, hV, hVP⟩ := h.coordinates h₂ hB hD hND hS hSP hP hPT
  refine montgomeryPair_logHeight_eq_of_toProj_eq hV (coordinates_ne_zero hB ((n + 1) • P)) ?_
  exact (Pair.toProj_eq_toProj_iff hV (coordinates_ne_zero hB ((n + 1) • P))).mpr hVP

/-- Dynamical limit recovery of the Néron–Tate canonical height from `2^n`-scaled Montgomery
coordinate pairs. -/
theorem tendsto_montgomeryCoordinates_two_pow_logHeight_div_four_pow [DecidableEq K]
    {A B : K} (P : (model A B).toAffine.Point) [hEll : (model A B).IsElliptic] :
    Tendsto
      (fun n : ℕ ↦ logHeight (coordinates A B ((2 ^ n) • P)).vec / 4 ^ n)
      atTop (𝓝 P.canonicalHeight) := by
  have hB : B ≠ 0 := (isElliptic_model_iff_ne_zero.mp hEll).2.1
  have hdiff :
      Tendsto
        (fun n : ℕ ↦
          logHeight (coordinates A B ((2 ^ n) • P)).vec / 4 ^ n -
            ((2 ^ n) • P).naiveHeight / 4 ^ n)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ logHeight₁ B / 4 ^ n) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
      exact div_le_div_of_nonneg_right
        (montgomeryCoordinates_logHeight_sub_naiveHeight_le hB ((2 ^ n) • P))
        (by positivity)
    · simpa using (tendsto_const_nhds (x := logHeight₁ B)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  have hmain := hdiff.add (Affine.Point.tendsto_naiveHeight_two_pow_nsmul_div_four_pow P)
  simpa using hmain

/-- Quadratic limit recovery of the canonical height along all multiples `n • P` of a Montgomery
point. -/
theorem tendsto_montgomeryCoordinates_nsmul_logHeight_div_sq [DecidableEq K]
    {A B : K} (P : (model A B).toAffine.Point) [hEll : (model A B).IsElliptic] :
    Tendsto
      (fun n : ℕ ↦ logHeight (coordinates A B (n • P)).vec / (n : ℝ) ^ 2)
      atTop (𝓝 P.canonicalHeight) := by
  have hB : B ≠ 0 := (isElliptic_model_iff_ne_zero.mp hEll).2.1
  have hdiff :
      Tendsto
        (fun n : ℕ ↦
          logHeight (coordinates A B (n • P)).vec / (n : ℝ) ^ 2 -
            (n • P).naiveHeight / (n : ℝ) ^ 2)
        atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        ‖logHeight (coordinates A B (n • P)).vec / (n : ℝ) ^ 2 -
          (n • P).naiveHeight / (n : ℝ) ^ 2‖ ≤ logHeight₁ B / (n : ℝ) ^ 2 := by
      intro n
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
      exact div_le_div_of_nonneg_right
        (montgomeryCoordinates_logHeight_sub_naiveHeight_le hB (n • P))
        (sq_nonneg (n : ℝ))
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ logHeight₁ B / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := logHeight₁ B)).div_atTop hpow
    exact squeeze_zero_norm hbound hlim
  have hmain := hdiff.add (Affine.Point.tendsto_naiveHeight_nsmul_div_sq P)
  simpa using hmain

end CoordinatesHeight

section PairingScaling

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]
variable (W : Affine F) [W.toAffine.IsElliptic]

/-- Doubling both arguments multiplies the Néron–Tate pairing modulo torsion by four. -/
theorem neronTatePairing_quadraticallyDoubles_simp (x y : Affine.PointModTorsion W) :
    Affine.neronTatePairingModTorsion W (2 • x) (2 • y) =
      4 * Affine.neronTatePairingModTorsion W x y := by
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  push_cast
  ring

/-- Diagonal quadratic doubling of the Néron–Tate pairing modulo torsion. -/
theorem neronTatePairingModTorsion_double_self (x : Affine.PointModTorsion W) :
    Affine.neronTatePairingModTorsion W (2 • x) (2 • x) =
      4 * Affine.neronTatePairingModTorsion W x x :=
  neronTatePairing_quadraticallyDoubles_simp W x x

/-- Bilinear natural-number scalar extraction for the Néron–Tate pairing modulo torsion. -/
theorem neronTatePairingModTorsion_nsmul_mul (m n : ℕ) (x y : Affine.PointModTorsion W) :
    Affine.neronTatePairingModTorsion W (m • x) (n • y) =
      (m : ℝ) * (n : ℝ) * Affine.neronTatePairingModTorsion W x y := by
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  ring

/-- Bilinear integer scalar extraction for the Néron–Tate pairing modulo torsion. -/
theorem neronTatePairingModTorsion_zsmul_mul (m n : ℤ) (x y : Affine.PointModTorsion W) :
    Affine.neronTatePairingModTorsion W (m • x) (n • y) =
      (m : ℝ) * (n : ℝ) * Affine.neronTatePairingModTorsion W x y := by
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
  ring

end PairingScaling

/-! ### 3. Rank-zero Montgomery `Reg = 1` witness and sharpness witnesses -/

section RankZeroWitness

/-- The Montgomery curve `y² = x³ + x² + x` over `ℚ` (`model 1 1`) is elliptic. -/
theorem rankZeroMontgomery_model_one_one_isElliptic : (model (1 : ℚ) 1).IsElliptic := by
  rw [isElliptic_model_iff_ne_zero]
  norm_num

private local instance instIsEllipticMontgomeryModelOneOne : (model (1 : ℚ) 1).IsElliptic :=
  rankZeroMontgomery_model_one_one_isElliptic

private local instance instIsCharNeTwoNFMontgomeryModelOneOne :
    (model (1 : ℚ) 1).IsCharNeTwoNF where
  a₁ := model_a₁ 1 1
  a₃ := model_a₃ 1 1

private theorem f_modelOneOne :
    (model (1 : ℚ) 1).toAffine.f = X ^ 3 + X ^ 2 + X := by
  calc
    (model (1 : ℚ) 1).toAffine.f =
        X ^ 3 + C (model (1 : ℚ) 1).toAffine.a₂ * X ^ 2 +
          C (model (1 : ℚ) 1).toAffine.a₄ * X + C (model (1 : ℚ) 1).toAffine.a₆ := rfl
    _ = X ^ 3 + X ^ 2 + X := by simp

private theorem f_modelOneOne_eq_mul :
    (model (1 : ℚ) 1).toAffine.f = X * (X ^ 2 + X + 1) := by
  rw [f_modelOneOne]
  ring

private theorem irreducible_X_sq_add_X_add_one_rat :
    Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  rw [← cyclotomic_three ℚ]
  exact cyclotomic.irreducible_rat (by norm_num)

private theorem monic_X_sq_add_X_add_one_rat :
    (X ^ 2 + X + 1 : ℚ[X]).Monic := by
  rw [← cyclotomic_three ℚ]
  exact cyclotomic.monic 3 ℚ

private theorem factors_modelOneOne_eq_or
    (p : (model (1 : ℚ) 1).toAffine.f.Factors) :
    (p : ℚ[X]) = X ∨ (p : ℚ[X]) = X ^ 2 + X + 1 := by
  have hdvd : (p : ℚ[X]) ∣ X * (X ^ 2 + X + 1) := by
    rw [← f_modelOneOne_eq_mul]
    exact p.dvd
  rcases p.prime.dvd_or_dvd hdvd with hX | hC
  · left
    exact eq_of_monic_of_associated p.monic monic_X
      (p.irreducible.associated_of_dvd irreducible_X hX)
  · right
    exact eq_of_monic_of_associated p.monic monic_X_sq_add_X_add_one_rat
      (p.irreducible.associated_of_dvd irreducible_X_sq_add_X_add_one_rat hC)

private lemma isCyclotomicExtension_three_of_eq
    {p : (model (1 : ℚ) 1).toAffine.f.Factors} (hp : (p : ℚ[X]) = X ^ 2 + X + 1) :
    IsCyclotomicExtension {3} ℚ (AdjoinRoot (p : ℚ[X])) := by
  set L := AdjoinRoot (p : ℚ[X])
  set ζ : L := AdjoinRoot.root (p : ℚ[X])
  have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
    have h0 : aeval ζ (X ^ 2 + X + 1 : ℚ[X]) = 0 := by
      rw [← hp]
      exact (AdjoinRoot.aeval_eq (p : ℚ[X])).trans AdjoinRoot.mk_self
    simpa [ζ] using h0
  have hζ3 : ζ ^ 3 = 1 := by
    linear_combination (ζ - 1) * hζ2
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [h] at hζ2
    norm_num at hζ2
  have hζ2ne : ζ ^ 2 ≠ 1 := by
    intro h
    have h1 : ζ = 1 := by linear_combination hζ3 - ζ * h
    exact hζ1 h1
  have hprim : IsPrimitiveRoot ζ 3 := by
    refine (IsPrimitiveRoot.iff_def ζ 3).mpr ⟨hζ3, fun l hl ↦ ?_⟩
    have hm : l % 3 < 3 := Nat.mod_lt l (by norm_num)
    have hmod : ζ ^ (l % 3) = 1 := by
      have hdiv := Nat.div_add_mod l 3
      calc
        ζ ^ (l % 3) = (ζ ^ 3) ^ (l / 3) * ζ ^ (l % 3) := by rw [hζ3, one_pow, one_mul]
        _ = ζ ^ (3 * (l / 3) + l % 3) := by rw [← pow_mul, ← pow_add]
        _ = ζ ^ l := by rw [hdiv]
        _ = 1 := hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm2 | hm2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hm1 | hm1
      · exact Nat.dvd_of_mod_eq_zero (Nat.lt_one_iff.mp hm1)
      · rw [hm1, pow_one] at hmod
        exact (hζ1 hmod).elim
    · rw [hm2] at hmod
      exact (hζ2ne hmod).elim
  rw [IsCyclotomicExtension.iff_singleton (n := 3)]
  refine ⟨⟨ζ, hprim⟩, fun x ↦ ?_⟩
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    induction q using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ a
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin hζ3)

private theorem factor_invariants (p : (model (1 : ℚ) 1).toAffine.f.Factors) :
    finrank ℤ (Additive ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 0 ∧
      Nat.card (ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) = 1 := by
  set L := AdjoinRoot (p : ℚ[X])
  have : NumberField L := .of_module_finite ℚ L
  rcases factors_modelOneOne_eq_or p with hp | hp
  · have hfin : finrank ℚ L = 1 := by
      calc
        finrank ℚ L = (AdjoinRoot.powerBasis p.ne_zero).dim :=
          (AdjoinRoot.powerBasis p.ne_zero).finrank
        _ = (p : ℚ[X]).natDegree := AdjoinRoot.powerBasis_dim p.ne_zero
        _ = 1 := by rw [hp, natDegree_X]
    have hrank : NumberField.Units.rank L = 0 :=
      NumberField.Units.rank_eq_zero_of_finrank_eq_one L hfin
    have hfin_eq : finrank ℚ ℚ = finrank ℚ L := by
      rw [hfin]
      exact Module.finrank_self ℚ
    have hbij : Function.Bijective (algebraMap ℚ L) :=
      ⟨(algebraMap ℚ L).injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq
          (f := Algebra.linearMap ℚ L)).mp (algebraMap ℚ L).injective⟩
    let e : ℚ ≃+* L := RingEquiv.ofBijective (algebraMap ℚ L) hbij
    let eO : 𝓞 ℚ ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv e
    have : IsPrincipalIdealRing (𝓞 L) :=
      IsPrincipalIdealRing.of_surjective eO.toRingHom eO.surjective
    have : IsPrincipalIdealRing ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
      (NumberField.isPrincipalIdealRing_integralClosure_iff ℚ L).mpr
        (NumberField.classNumber_eq_one_iff.mpr inferInstance)
    refine ⟨(NumberField.finrank_units_integralClosure ℚ L).trans hrank, ?_⟩
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  · have : IsCyclotomicExtension {3} ℚ L := isCyclotomicExtension_three_of_eq hp
    have hfin : finrank ℚ L = 2 :=
      (IsCyclotomicExtension.Rat.finrank (k := 3) (K := L)).trans (by decide)
    have : NumberField.IsTotallyComplex L :=
      IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) (K := L) (by norm_num)
    have hrank : NumberField.Units.rank L = 0 :=
      NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two L hfin
    have : IsPrincipalIdealRing (𝓞 L) := IsCyclotomicExtension.Rat.three_pid (K := L)
    have : IsPrincipalIdealRing ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
      (NumberField.isPrincipalIdealRing_integralClosure_iff ℚ L).mpr
        (NumberField.classNumber_eq_one_iff.mpr inferInstance)
    refine ⟨(NumberField.finrank_units_integralClosure ℚ L).trans hrank, ?_⟩
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]

private theorem two_torsion_ker_card_ge_two (d : DecidableEq ℚ) :
    2 ≤ Nat.card (@nsmulAddMonoidHom (model (1 : ℚ) 1).toAffine.Point
      (@AddCommGroup.toAddCommMonoid _
        (@Affine.Point.instAddCommGroup ℚ _ (model (1 : ℚ) 1).toAffine d)) 2).ker := by
  let : DecidableEq ℚ := d
  have hT : twoTorsionPoint (1 : ℚ) one_ne_zero ∈
      (nsmulAddMonoidHom (α := (model (1 : ℚ) 1).toAffine.Point) 2).ker := by
    change 2 • twoTorsionPoint (1 : ℚ) one_ne_zero = 0
    rw [two_nsmul]
    exact twoTorsionPoint_add_self (1 : ℚ) one_ne_zero
  have : Finite (nsmulAddMonoidHom (α := (model (1 : ℚ) 1).toAffine.Point) 2).ker := by
    have := Affine.finite_torsion (W := (model (1 : ℚ) 1).toAffine)
    refine Finite.of_injective
      (fun x : (nsmulAddMonoidHom (α := (model (1 : ℚ) 1).toAffine.Point) 2).ker ↦
        (⟨x.1, (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨2, by norm_num, x.2⟩)⟩ : AddCommGroup.torsion (model (1 : ℚ) 1).toAffine.Point))
      fun x y h ↦ Subtype.ext (congrArg (fun z : AddCommGroup.torsion _ ↦
        (z : (model (1 : ℚ) 1).toAffine.Point)) h)
  have : Nontrivial (nsmulAddMonoidHom (α := (model (1 : ℚ) 1).toAffine.Point) 2).ker :=
    ⟨⟨⟨twoTorsionPoint (1 : ℚ) one_ne_zero, hT⟩, 0, fun h0 ↦
      twoTorsionPoint_ne_zero (1 : ℚ) one_ne_zero (congrArg Subtype.val h0)⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance

private theorem rankZeroMontgomery_point_finrank_eq_zero_of_decidable (d : DecidableEq ℚ) :
    @finrank ℤ (model (1 : ℚ) 1).toAffine.Point _
      (@AddCommGroup.toAddCommMonoid _
        (@Affine.Point.instAddCommGroup ℚ _ (model (1 : ℚ) 1).toAffine d)) _ = 0 := by
  obtain rfl : d = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hdiscr : (model (1 : ℚ) 1).toAffine.f.discr = ((-3 : ℤ) : ℚ) := by
    rw [(model (1 : ℚ) 1).toAffine.discr_f]
    simp
    norm_num
  have hsq : Squarefree (-3 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 3).squarefree
  have : Finite (model (1 : ℚ) 1).toAffine.f.Factors :=
    Polynomial.Factors.finite (model (1 : ℚ) 1).toAffine.f_ne_zero
  let : Fintype (model (1 : ℚ) 1).toAffine.f.Factors := Fintype.ofFinite _
  have hbound := Affine.pow_rank_add_one_le_prod (model (1 : ℚ) 1).toAffine
    (fun v ↦ by simp) (fun v ↦ by simp) (fun v ↦ by simp)
    (fun v ↦ hdiscr ▸ Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq)
    fun h ↦ by linarith [h.nonneg]
  let p0 : (model (1 : ℚ) 1).toAffine.f.Factors :=
    ⟨X, irreducible_X, monic_X, f_modelOneOne_eq_mul ▸ dvd_mul_right _ _⟩
  let p1 : (model (1 : ℚ) 1).toAffine.f.Factors :=
    ⟨X ^ 2 + X + 1, irreducible_X_sq_add_X_add_one_rat, monic_X_sq_add_X_add_one_rat,
      f_modelOneOne_eq_mul ▸ dvd_mul_left _ _⟩
  have hp01 : p0 ≠ p1 := by
    intro h
    have hval := congrArg (fun p : (model (1 : ℚ) 1).toAffine.f.Factors ↦ (p : ℚ[X]).eval 0) h
    simp [p0, p1] at hval
  have huniv :
      (Finset.univ : Finset (model (1 : ℚ) 1).toAffine.f.Factors) = {p0, p1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases factors_modelOneOne_eq_or p with hp | hp
    · left; exact Subtype.ext hp
    · right; exact Subtype.ext hp
  have hprod :
      (∏ p : (model (1 : ℚ) 1).toAffine.f.Factors,
        2 ^ (finrank ℤ
          (Additive ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) + 1) *
          Nat.card (powMonoidHom 2 :
            ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
              ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker) ≤ 4 := by
    have hterm : ∀ p : (model (1 : ℚ) 1).toAffine.f.Factors,
        2 ^ (finrank ℤ
          (Additive ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) + 1) *
          Nat.card (powMonoidHom 2 :
            ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
              ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker ≤ 2 := by
      intro p
      obtain ⟨hu, hc⟩ := factor_invariants p
      rw [hu, zero_add, pow_one]
      have hker :
          Nat.card (powMonoidHom 2 :
            ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
              ClassGroup ((model (1 : ℚ) 1).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker ≤ 1 :=
        (Subgroup.card_le_card_group _).trans hc.le
      nlinarith
    calc
      (∏ p : (model (1 : ℚ) 1).toAffine.f.Factors, _)
          ≤ ∏ _p : (model (1 : ℚ) 1).toAffine.f.Factors, 2 :=
        Finset.prod_le_prod fun p _ ↦ hterm p
      _ = ∏ _p ∈ ({p0, p1} : Finset (model (1 : ℚ) 1).toAffine.f.Factors), 2 := by rw [huniv]
      _ = 4 := by rw [Finset.prod_pair hp01]; norm_num
  have hker2 := two_torsion_ker_card_ge_two (fun a b ↦ Classical.propDecidable (a = b))
  let acg := @Affine.Point.instAddCommGroup ℚ _ (model (1 : ℚ) 1).toAffine
    (fun a b ↦ Classical.propDecidable (a = b))
  let modZ := @AddCommGroup.toIntModule (model (1 : ℚ) 1).toAffine.Point acg
  have hle4 : 2 ^ (finrank ℤ (model (1 : ℚ) 1).toAffine.Point + 1) * 2 ≤ 4 :=
    (Nat.mul_le_mul_left _ hker2).trans (hbound.trans hprod)
  have hpow : 2 ^ (finrank ℤ (model (1 : ℚ) 1).toAffine.Point + 1) ≤ 2 ^ 1 := by omega
  have hrank_le : finrank ℤ (model (1 : ℚ) 1).toAffine.Point + 1 ≤ 1 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  omega

/-- The Mordell–Weil group of the Montgomery curve `y² = x³ + x² + x` over `ℚ` has rank `0`. -/
theorem rankZeroMontgomery_point_finrank_eq_zero :
    finrank ℤ (model (1 : ℚ) 1).toAffine.Point = 0 :=
  rankZeroMontgomery_point_finrank_eq_zero_of_decidable instDecidableEqRat

/-- Unconditional explicit 2-descent witness: the Montgomery curve `y² = x³ + x² + x` over `ℚ`
(`TauCeti.Montgomery.model 1 1`) is elliptic, its points modulo torsion have rank `0`, and its
regulator equals `1`. -/
theorem rankZeroMontgomery_regulatorOne_witness :
    let W : WeierstrassCurve ℚ := model (1 : ℚ) 1
    have : W.IsElliptic := rankZeroMontgomery_model_one_one_isElliptic
    W.IsElliptic ∧
      finrank ℤ (Affine.PointModTorsion W.toAffine) = 0 ∧
      Affine.regulator W.toAffine = 1 := by
  intro W _
  have hrank : finrank ℤ (Affine.PointModTorsion W.toAffine) = 0 :=
    (finrank_quotient_eq_of_le_torsion le_rfl).trans rankZeroMontgomery_point_finrank_eq_zero
  exact ⟨rankZeroMontgomery_model_one_one_isElliptic, hrank,
    Affine.regulator_eq_one_of_finrank_eq_zero W.toAffine hrank⟩

end RankZeroWitness

section SharpnessWitnesses

/-- Sharpness witness for nonzero raw pairs: `(0, 0)` vanishes under Montgomery doubling and has
vanishing cross difference with every raw pair, so `p ≠ 0` is essential for projective coordinates
`Pair.toProj` and `LadderRel.coordinates`. -/
theorem montgomeryPair_zero_double_sharpness {R : Type*} [CommRing R] (N D : R) (p : Pair R) :
    double N D (0 : Pair R) = 0 ∧ (0 : Pair R).cross p = 0 :=
  ⟨double_zero N D, Pair.zero_cross p⟩

/-- Sharpness witness for `B ≠ 0` in `montgomeryCoordinates_logHeight_sub_naiveHeight_le`: on the
singular cuspidal model `y² = x³` (`model 0 0`) over `ℚ`, the point `P = (4, 8)` is nonsingular
with positive Weierstrass naïve height `log 4`, whereas `coordinates 0 0 P` collapses to `⟨4, 0⟩`
and has projective logarithmic height `0`. -/
theorem montgomeryCoordinates_singular_cusp_sharpness :
    ∃ (h : (model (0 : ℚ) 0).toAffine.Nonsingular 4 8),
      let P : (model (0 : ℚ) 0).toAffine.Point := .some 4 8 h
      logHeight (coordinates (0 : ℚ) 0 P).vec = 0 ∧
        P.naiveHeight = Real.log 4 ∧
        logHeight₁ (0 : ℚ) < |logHeight (coordinates (0 : ℚ) 0 P).vec - P.naiveHeight| := by
  have hns : (model (0 : ℚ) 0).toAffine.Nonsingular 4 8 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    constructor
    · simp only [model_a₁, model_a₂, model_a₃, model_a₄, model_a₆]; norm_num
    · right; simp only [model_a₁, model_a₃]; norm_num
  refine ⟨hns, ?_⟩
  intro P
  have hcoord : logHeight (coordinates (0 : ℚ) 0 P).vec = 0 := by
    rw [montgomeryCoordinates_logHeight_some hns, div_zero, logHeight₁_zero]
  have hnaive : P.naiveHeight = Real.log 4 := by
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    exact_mod_cast Rat.logHeight₁_natCast 4
  refine ⟨hcoord, hnaive, ?_⟩
  rw [hcoord, hnaive, zero_sub, abs_neg, logHeight₁_zero,
    abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4))]
  exact Real.log_pos (by norm_num : (1 : ℝ) < 4)

end SharpnessWitnesses

end NumberTheory.MordellWeilMontgomeryInterop

end
