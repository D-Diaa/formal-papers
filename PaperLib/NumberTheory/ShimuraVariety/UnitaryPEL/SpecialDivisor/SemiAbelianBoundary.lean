module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import
  PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Semi-Abelian Boundary Degeneration Models, Faltings–Chai Extension, and Torus Lie Semi-Negativity

Unconditional formalization (standard Lean axioms) of Mumford–Raynaud boundary models, `GL_t(ℤ)`
invariance, blow-up pullback, smooth-cone chart recovery, Raynaud-model Faltings–Chai extension via
Cayley–Hamilton FG lattice stability, Raynaud cotangent cocycles and Hodge nefness, real `PosDef`
period metric, ground witnesses, and sharpness counterexamples (Faltings–Chai 1990; Lan 2013).
-/
public noncomputable section
open AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
open scoped Matrix Polynomial
namespace PaperLib.UnitaryPEL.SpecialDivisor
variable {r r' t t₁ g₁ t₂ g₂ t₃ g₃ gA m : ℕ}

/-! ## Section 1: Mumford–Raynaud Semi-Abelian Boundary Degeneration Models -/
section BoundaryDegenerationModel
open Finset (sum_congr sum_nonneg sum_comm sum_mul mul_sum single_le_sum mem_univ prod_congr)
open ToroidalMaximalCone (stdOrthant)
/-- Data-only Mumford–Raynaud degeneration on an `r`-ray cone with torus rank `t`, abelian `gA`. -/
structure SemiAbelianDegeneration (r t gA : ℕ) where
  /-- Underlying `r`-ray maximal toroidal boundary cone in `ℤ^r`. -/
  cone : ToroidalMaximalCone r
  /-- Integral polarization lattice homomorphism `φ : Y → X`. -/
  polarization : Matrix (Fin t) (Fin t) ℤ
  /-- Boundary divisor valuation matrices `B_k` encoding `ord_{D_k}(b(y, x)) = yᵀ B_k x`. -/
  periodVal : Fin r → Matrix (Fin t) (Fin t) ℤ
  /-- Integral Raynaud extension class matrix `c : X → A∨` of `0 → T → G̃ → A → 0`. -/
  raynaudClass : Matrix (Fin gA) (Fin t) ℤ
/-- Canonical alias `SemiAbelianBoundaryModel` for `SemiAbelianDegeneration`. -/
abbrev SemiAbelianBoundaryModel (r t gA : ℕ) : Type := SemiAbelianDegeneration r t gA
/-- Total relative dimension `gA + t` of `G → M̄_Σ`. -/
@[expose] def SemiAbelianDegeneration.totalDim (_G : SemiAbelianBoundaryModel r t gA) : ℕ := gA + t
/-- Polarization homomorphism `φ : Y → X` acting on `y : Fin t → ℤ`. -/
@[expose] def SemiAbelianDegeneration.charLatticeMap (G : SemiAbelianBoundaryModel r t gA)
    (y : Fin t → ℤ) : Fin t → ℤ := G.polarization.mulVec y
/-- Polarized period valuation matrix `Q_k = B_k * φ` along ray `k`. -/
@[expose] def SemiAbelianDegeneration.polarizedPeriodMat (G : SemiAbelianBoundaryModel r t gA)
    (k : Fin r) : Matrix (Fin t) (Fin t) ℤ := G.periodVal k * G.polarization
/-- Integral order of vanishing `ord_{D_k}(b(y, x)) = yᵀ B_k x` along ray `k`. -/
@[expose] def SemiAbelianDegeneration.periodValuation (G : SemiAbelianBoundaryModel r t gA)
    (k : Fin r) (y x : Fin t → ℤ) : ℤ := dotProduct y ((G.periodVal k).mulVec x)
/-- Polarized quadratic form `Q_k(y) = yᵀ (B_k φ) y` along ray `k`. -/
@[expose] def SemiAbelianDegeneration.polarizedQuadForm (G : SemiAbelianBoundaryModel r t gA)
    (k : Fin r) (y : Fin t → ℤ) : ℤ := G.periodValuation k y (G.charLatticeMap y)
/-- Radial evaluation `b_q(y, x) = ∏_k q_k^(yᵀ B_k x)` of Mumford's period pairing. -/
@[expose] def SemiAbelianDegeneration.periodPairing (G : SemiAbelianBoundaryModel r t gA)
    (q : Fin r → ℝ) (y x : Fin t → ℤ) : ℝ := ∏ k : Fin r, (q k) ^ (G.periodValuation k y x)
/-- Real symmetric Hodge period-imaginary matrix `Y_T(q) = ∑_k log(1 / q_k) • (B_k φ)_ℝ`. -/
@[expose] def SemiAbelianDegeneration.periodMetricMat (G : SemiAbelianBoundaryModel r t gA)
    (q : Fin r → ℝ) : Matrix (Fin t) (Fin t) ℝ :=
  ∑ k : Fin r, logInv (q k) • (G.polarizedPeriodMat k).map Int.cast
/-- Pullback of `G` along an integral monomial morphism `A` onto a refined cone `C'`. -/
@[expose] def SemiAbelianDegeneration.pullbackByMonomial (G : SemiAbelianBoundaryModel r t gA)
    (A : Matrix (Fin r') (Fin r) ℤ) (C' : ToroidalMaximalCone r') :
    SemiAbelianBoundaryModel r' t gA :=
  ⟨C', G.polarization, fun i => ∑ k : Fin r, A i k • G.periodVal k, G.raynaudClass⟩
/-- Torus change of basis by `U ∈ GL_t(ℤ)` (`φ ↦ U⁻¹ φ U`, `B_k ↦ Uᵀ B_k U`, `c ↦ c U`). -/
@[expose] def SemiAbelianDegeneration.changeTorusBasis (G : SemiAbelianBoundaryModel r t gA)
    (U : GL (Fin t) ℤ) : SemiAbelianBoundaryModel r t gA :=
  ⟨G.cone, U⁻¹.val * G.polarization * U.val, fun k => U.valᵀ * G.periodVal k * U.val,
    G.raynaudClass * U.val⟩
/-- Symmetry and non-degeneracy of the polarization (`det φ ≠ 0` and `(B_k φ)ᵀ = B_k φ`). -/
@[expose] def IsSymmetricPolarized (G : SemiAbelianBoundaryModel r t gA) : Prop :=
  G.polarization.det ≠ 0 ∧ ∀ k : Fin r, (G.polarizedPeriodMat k).IsSymm
/-- Mumford cone positivity: `Q_k(y) ≥ 0` on all rays, and `y ≠ 0 → ∃ k, Q_k(y) > 0`. -/
@[expose] def IsConePositivePeriod (G : SemiAbelianBoundaryModel r t gA) : Prop :=
  (∀ k : Fin r, ∀ y : Fin t → ℤ, 0 ≤ G.polarizedQuadForm k y) ∧
    (∀ y : Fin t → ℤ, y ≠ 0 → ∃ k : Fin r, 0 < G.polarizedQuadForm k y)
/-- Smoothness (unimodularity) of the underlying toroidal boundary cone of `G`. -/
@[expose] def IsSmoothBoundaryCone (G : SemiAbelianBoundaryModel r t gA) : Prop :=
  G.cone.IsUnimodular
open SemiAbelianDegeneration (totalDim charLatticeMap polarizedPeriodMat periodValuation
  polarizedQuadForm periodPairing periodMetricMat pullbackByMonomial changeTorusBasis)
private lemma logInv_eq_neg_log (x : ℝ) : logInv x = -Real.log x := by
  have h := logInv_inv x⁻¹; rwa [inv_inv, Real.log_inv] at h
private lemma bkkRadiusThreshold_eq : bkkRadiusThreshold = Real.exp (-Real.exp 1) := rfl
private lemma matrix_map_intCast_mul {R : Type*} [CommRing R] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ) :
    (M * N).map (Int.cast : ℤ → R) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)
private lemma int_unit_sq_eq_one (u : ℤˣ) : u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide
private lemma int_gl_det_sq_eq_one (U : GL (Fin t) ℤ) : U.val.det ^ 2 = 1 :=
  congrArg Units.val (int_unit_sq_eq_one (Matrix.GeneralLinearGroup.det U))
private lemma dotProduct_sum_smul_mulVec {R : Type*} [CommRing R]
    (c : Fin r → R) (M : Fin r → Matrix (Fin t) (Fin t) R) (y x : Fin t → R) :
    dotProduct y ((∑ k : Fin r, c k • M k).mulVec x) =
      ∑ k : Fin r, c k * dotProduct y ((M k).mulVec x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul,
    mul_sum]
  trans ∑ a : Fin t, ∑ k : Fin r, ∑ b : Fin t, y a * (c k * M k a b * x b)
  · exact sum_congr rfl fun _ _ => sum_comm
  · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
/-- Rewrites `polarizedQuadForm G k y` directly in terms of `polarizedPeriodMat G k`. -/
theorem polarizedQuadForm_eq_dotProduct (G : SemiAbelianBoundaryModel r t gA) (k : Fin r)
    (y : Fin t → ℤ) : G.polarizedQuadForm k y = dotProduct y ((G.polarizedPeriodMat k).mulVec y) :=
  by simp only [polarizedQuadForm, periodValuation, charLatticeMap, polarizedPeriodMat,
    Matrix.mulVec_mulVec]
/-- Bilinearity, positivity, inversion, and polarization symmetry of `G.periodPairing q`. -/
theorem periodPairing_bilinear_and_symm (G : SemiAbelianBoundaryModel r t gA) {q : Fin r → ℝ}
    (hq : ∀ k, 0 < q k) (y y₁ y₂ x x₁ x₂ : Fin t → ℤ) :
    0 < G.periodPairing q y x ∧ G.periodPairing q 0 x = 1 ∧ G.periodPairing q y 0 = 1 ∧
      G.periodPairing q (y₁ + y₂) x = G.periodPairing q y₁ x * G.periodPairing q y₂ x ∧
      G.periodPairing q y (x₁ + x₂) = G.periodPairing q y x₁ * G.periodPairing q y x₂ ∧
      G.periodPairing q (-y) x = (G.periodPairing q y x)⁻¹ ∧
      (IsSymmetricPolarized G →
        G.periodPairing q y₁ (G.charLatticeMap y₂) = G.periodPairing q y₂ (G.charLatticeMap y₁)) :=
  ⟨Finset.prod_pos fun k _ => zpow_pos (hq k) _, by simp [periodPairing, periodValuation],
   by simp [periodPairing, periodValuation],
   by simp only [periodPairing, periodValuation, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun k _ => by rw [add_dotProduct, zpow_add₀ (hq k).ne'],
   by simp only [periodPairing, periodValuation, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun k _ => by
        rw [Matrix.mulVec_add, dotProduct_add, zpow_add₀ (hq k).ne'],
   by simp only [periodPairing, periodValuation, ← Finset.prod_inv_distrib]
      exact prod_congr rfl fun k _ => by rw [neg_dotProduct, zpow_neg],
   fun hsymm => prod_congr rfl fun k _ => congrArg ((q k) ^ ·) (by
     simp only [periodValuation, charLatticeMap, Matrix.mulVec_mulVec]
     change dotProduct y₁ ((G.polarizedPeriodMat k).mulVec y₂) =
       dotProduct y₂ ((G.polarizedPeriodMat k).mulVec y₁)
     rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, (hsymm.2 k).eq])⟩
/-- Logarithmic evaluation of `periodPairing` and Mumford contraction on `(0, 1)^r` and BKK. -/
theorem periodPairing_logInv_and_contraction (G : SemiAbelianBoundaryModel r t gA) {q : Fin r → ℝ}
    (hq : ∀ k, 0 < q k) :
    (∀ y x : Fin t → ℤ, logInv (G.periodPairing q y x) =
        ∑ k : Fin r, (G.periodValuation k y x : ℝ) * logInv (q k)) ∧
      (IsConePositivePeriod G → (∀ k, q k < 1) →
        (∀ y : Fin t → ℤ, G.periodPairing q y (G.charLatticeMap y) ≤ 1) ∧
        (∀ y : Fin t → ℤ, y ≠ 0 → G.periodPairing q y (G.charLatticeMap y) < 1 ∧
            0 < logInv (G.periodPairing q y (G.charLatticeMap y)))) ∧
      (IsConePositivePeriod G → InBkkPolycylinder q → ∀ y : Fin t → ℤ, y ≠ 0 →
        Real.exp 1 ≤ logInv (G.periodPairing q y (G.charLatticeMap y)) ∧
          G.periodPairing q y (G.charLatticeMap y) ≤ bkkRadiusThreshold) := by
  have hlog : ∀ y x : Fin t → ℤ, logInv (G.periodPairing q y x) =
      ∑ k : Fin r, (G.periodValuation k y x : ℝ) * logInv (q k) := fun y x => by
    rw [logInv_eq_neg_log, periodPairing, Real.log_prod (fun k _ => (zpow_pos (hq k) _).ne'),
      ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [log_zpow_of_pos (hq k), logInv_eq_neg_log]; ring
  have hbp := fun y => (periodPairing_bilinear_and_symm G hq y 0 0 (G.charLatticeMap y) 0 0).1
  refine ⟨hlog, fun hpos hlt1 => ?_, fun hpos hbkk y hy => ?_⟩
  · have hlp := fun k => show 0 < logInv (q k) by
      rw [logInv_eq_neg_log]; linarith [Real.log_neg (hq k) (hlt1 k)]
    have htnn := fun y k => mul_nonneg (by exact_mod_cast hpos.1 k y : (0 : ℝ) ≤
      (G.periodValuation k y (G.charLatticeMap y) : ℝ)) (hlp k).le
    refine ⟨fun y => by
      have hnn : 0 ≤ logInv (G.periodPairing q y (G.charLatticeMap y)) :=
        (hlog _ _).symm ▸ sum_nonneg fun k _ => htnn y k
      rw [logInv_eq_neg_log] at hnn; rw [← Real.exp_log (hbp y), Real.exp_le_one_iff]; linarith,
      fun y hy => by
      obtain ⟨k₀, hk₀⟩ := hpos.2 y hy
      have hsum : 0 < logInv (G.periodPairing q y (G.charLatticeMap y)) :=
        (hlog _ _).symm ▸ lt_of_lt_of_le (mul_pos (by exact_mod_cast hk₀) (hlp k₀))
          (single_le_sum (fun k _ => htnn y k) (mem_univ k₀))
      exact ⟨by rw [logInv_eq_neg_log] at hsum; rw [← Real.exp_log (hbp y), Real.exp_lt_one_iff]
                linarith, hsum⟩⟩
  · obtain ⟨k₀, hk₀⟩ := hpos.2 y hy
    have hk₀_ge1 : (1 : ℝ) ≤ (G.periodValuation k₀ y (G.charLatticeMap y) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ G.polarizedQuadForm k₀ y by omega)
    have he_le : Real.exp 1 ≤ logInv (G.periodPairing q y (G.charLatticeMap y)) := by
      rw [hlog]; refine le_trans ?_ (single_le_sum (fun k _ =>
        mul_nonneg (by exact_mod_cast hpos.1 k y)
          (le_trans (Real.exp_pos 1).le (exp_one_le_logInv (hbkk k).1 (hbkk k).2))) (mem_univ k₀))
      nlinarith [exp_one_le_logInv (hbkk k₀).1 (hbkk k₀).2, Real.exp_pos 1]
    exact ⟨he_le, by rw [logInv_eq_neg_log] at he_le; rw [← Real.exp_log (hbp y),
      bkkRadiusThreshold_eq, Real.exp_le_exp]; linarith⟩
/-- Toroidal monomial blow-up functoriality and preservation of symmetry and cone positivity. -/
theorem pullbackByMonomial_period_and_positivity (G : SemiAbelianBoundaryModel r t gA)
    (A : Matrix (Fin r') (Fin r) ℤ) (C' : ToroidalMaximalCone r') :
    let G' := G.pullbackByMonomial A C'
    (∀ i y x, G'.periodValuation i y x = ∑ k : Fin r, A i k * G.periodValuation k y x) ∧
      (∀ {q' : Fin r' → ℝ}, (∀ i, 0 < q' i) → ∀ y x : Fin t → ℤ,
        G'.periodPairing q' y x = G.periodPairing (torusMonomialMap A q') y x) ∧
      (IsSymmetricPolarized G → IsSymmetricPolarized G') ∧
      (IsConePositivePeriod G → IsDominantBoundaryMatrix A → IsConePositivePeriod G') := by
  intro G'; have hval : ∀ i y x, G'.periodValuation i y x =
      ∑ k : Fin r, A i k * G.periodValuation k y x :=
    fun i y x => dotProduct_sum_smul_mulVec (A i) G.periodVal y x
  refine ⟨hval, fun {q'} hq' y x => ?_, fun hsymm => ⟨hsymm.1, fun i => ?_⟩,
    fun hpos hdom => ⟨fun i y => by
      change 0 ≤ G'.periodValuation i y (G'.charLatticeMap y); rw [hval]
      exact sum_nonneg fun k _ => mul_nonneg (hdom.1 i k) (hpos.1 k y), fun y hy => by
      obtain ⟨k₀, hk₀⟩ := hpos.2 y hy; obtain ⟨i₀, hi₀⟩ := hdom.2 k₀
      refine ⟨i₀, ?_⟩; change 0 < G'.periodValuation i₀ y (G'.charLatticeMap y); rw [hval]
      exact lt_of_lt_of_le (mul_pos (by omega) hk₀)
        (single_le_sum (fun k _ => mul_nonneg (hdom.1 i₀ k) (hpos.1 k y)) (mem_univ k₀))⟩⟩
  · have hqA := torusMonomialMap_pos A hq'
    rw [← Real.exp_log (periodPairing_bilinear_and_symm G' hq' y 0 0 x 0 0).1,
      ← Real.exp_log (periodPairing_bilinear_and_symm G hqA y 0 0 x 0 0).1]; congr 1
    have hL := (periodPairing_logInv_and_contraction G' hq').1 y x
    have hR := (periodPairing_logInv_and_contraction G hqA).1 y x; rw [logInv_eq_neg_log] at hL hR
    have hsum : ∑ i : Fin r', (G'.periodValuation i y x : ℝ) * logInv (q' i) =
        ∑ k : Fin r, (G.periodValuation k y x : ℝ) * logInv (torusMonomialMap A q' k) := by
      simp_rw [hval, Int.cast_sum, Int.cast_mul, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun k _ => by
        rw [logInv_torusMonomialMap A hq' k, mul_sum]; exact sum_congr rfl fun i _ => by ring
    linarith
  · rw [Matrix.IsSymm]; ext a b
    simp only [G', pullbackByMonomial, polarizedPeriodMat, Matrix.transpose_apply, sum_mul,
      Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => by
      have hk := congrFun (congrFun (hsymm.2 k).eq a) b
      simp only [polarizedPeriodMat, Matrix.transpose_apply] at hk; rw [hk]
/-- `GL_t(ℤ)` torus change-of-basis invariance of `Q_k`, `Y_T(q)`, `det Y_T(q)`, and positivity. -/
theorem changeTorusBasis_invariance (G : SemiAbelianBoundaryModel r t gA)
    (U : GL (Fin t) ℤ) (q : Fin r → ℝ) :
    let G' := G.changeTorusBasis U
    (∀ k : Fin r, G'.polarizedPeriodMat k = U.valᵀ * G.polarizedPeriodMat k * U.val) ∧
      (∀ (k : Fin r) (y : Fin t → ℤ),
        G'.polarizedQuadForm k y = G.polarizedQuadForm k (U.val.mulVec y)) ∧
      G'.periodMetricMat q =
        (U.val.map (Int.cast : ℤ → ℝ))ᵀ * G.periodMetricMat q * U.val.map (Int.cast : ℤ → ℝ) ∧
      (G'.periodMetricMat q).det = (G.periodMetricMat q).det ∧
      (IsSymmetricPolarized G → IsSymmetricPolarized G') ∧
      (IsConePositivePeriod G → IsConePositivePeriod G') := by
  intro G'; have hU : U.val * U⁻¹.val = 1 := by simp
  have hUi : U⁻¹.val * U.val = 1 := by simp
  have hQ : ∀ k, G'.polarizedPeriodMat k = U.valᵀ * G.polarizedPeriodMat k * U.val := fun k => by
    change (U.valᵀ * G.periodVal k * U.val) * (U⁻¹.val * G.polarization * U.val) = _
    unfold polarizedPeriodMat; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U⁻¹.val, hU, Matrix.one_mul]
  have hquad : ∀ k y, G'.polarizedQuadForm k y = G.polarizedQuadForm k (U.val.mulVec y) :=
    fun k y => by
      rw [polarizedQuadForm_eq_dotProduct, polarizedQuadForm_eq_dotProduct, hQ k, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
  have hY : G'.periodMetricMat q =
      (U.val.map (Int.cast : ℤ → ℝ))ᵀ * G.periodMetricMat q * U.val.map (Int.cast : ℤ → ℝ) := by
    unfold periodMetricMat; rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun k _ => by
      rw [hQ k, matrix_map_intCast_mul, matrix_map_intCast_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
  have hdetY : (G'.periodMetricMat q).det = (G.periodMetricMat q).det := by
    rw [hY, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (U.val.map (Int.cast : ℤ → ℝ)).det = (U.val.det : ℝ) by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) U.val).symm]
    have hsq : ((U.val.det : ℝ)) ^ 2 = 1 := by exact_mod_cast int_gl_det_sq_eq_one U
    rw [show (U.val.det : ℝ) * (G.periodMetricMat q).det * (U.val.det : ℝ) =
      (U.val.det : ℝ) ^ 2 * (G.periodMetricMat q).det by ring, hsq, one_mul]
  refine ⟨hQ, hquad, hY, hdetY, fun hsymm => ⟨by
    change (U⁻¹.val * G.polarization * U.val).det ≠ 0; rw [Matrix.det_mul, Matrix.det_mul]
    have h1 : U⁻¹.val.det * U.val.det = 1 := by rw [← Matrix.det_mul, hUi, Matrix.det_one]
    rw [show U⁻¹.val.det * G.polarization.det * U.val.det =
      (U⁻¹.val.det * U.val.det) * G.polarization.det by ring, h1, one_mul]; exact hsymm.1,
    fun k => by rw [Matrix.IsSymm, hQ k, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hsymm.2 k).eq, Matrix.mul_assoc]⟩,
    fun hpos => ⟨fun k y => by rw [hquad]; exact hpos.1 k _, fun y hy => by
      obtain ⟨k, hk⟩ := hpos.2 (U.val.mulVec y) (fun h0 => hy (by
        have := congrArg U⁻¹.val.mulVec h0
        rwa [Matrix.mulVec_mulVec, hUi, Matrix.one_mulVec, Matrix.mulVec_zero] at this))
      exact ⟨k, by rwa [hquad]⟩⟩⟩
/-- Smooth boundary-cone period factorization (coupling `G.cone` and `IsSmoothBoundaryCone G`). -/
theorem smoothBoundaryCone_chart_period_factorization (G : SemiAbelianBoundaryModel r t gA) :
    (IsSmoothBoundaryCone G ↔ Function.Surjective G.cone.rayMatrix.mulVec) ∧
      (IsSmoothBoundaryCone G →
        (∀ y x : Fin t → ℤ,
          ∃! c : Fin r → ℤ, G.cone.rayMatrix.mulVec c = fun k => G.periodValuation k y x) ∧
        (∀ {z : Fin r → ℝ}, (∀ k, 0 < z k) → ∀ y x : Fin t → ℤ,
          (G.pullbackByMonomial G.cone.rayMatrix (stdOrthant r)).periodPairing
            (boundaryChartCoords G.cone.rayMatrix z) y x = G.periodPairing z y x) ∧
        (∀ {z : Fin r → ℝ}, (∀ k, 0 < z k) → ∀ y x : Fin t → ℤ,
          (G.pullbackByMonomial (toroidalDualMatrix G.cone.rayMatrix) G.cone).periodPairing
            (torusMonomialMap G.cone.rayMatrix z) y x = G.periodPairing z y x)) :=
  let U := G.cone.rayMatrix
  ⟨isUnimodularCone_iff_mulVec_surjective U, fun hsmooth =>
    ⟨fun y x => let e := coneLatticeEquiv U hsmooth
      ⟨e.symm (fun k => G.periodValuation k y x), e.apply_symm_apply _,
        fun c hc => e.injective (hc.trans (e.apply_symm_apply _).symm)⟩,
     fun hz y x => by
       rw [(pullbackByMonomial_period_and_positivity G U (stdOrthant r)).2.1
         (boundaryChartCoords_pos U hz), boundaryChartCoords_leftInv U hsmooth hz],
     fun hz y x => by
       rw [(pullbackByMonomial_period_and_positivity G (toroidalDualMatrix U) G.cone).2.1
         (torusMonomialMap_pos U hz), torusMonomialMap_comp U (toroidalDualMatrix U) hz,
         mul_toroidalDualMatrix hsmooth, torusMonomialMap_one]⟩⟩
end BoundaryDegenerationModel
/-! ## Section 2: Faltings–Chai Homomorphism Extension over Normal Bases -/
section FaltingsChaiHomExtension
open SemiAbelianDegeneration (periodValuation)
/-- Data-only homomorphism `f : G₁ → G₂` between semi-abelian boundary models over `R`. -/
structure SemiAbelianBoundaryHom (R : Type*) (t₁ g₁ t₂ g₂ : ℕ) where
  /-- Contravariant character lattice homomorphism `F_X : X₂ → X₁`. -/
  charPullback : Matrix (Fin t₁) (Fin t₂) ℤ
  /-- Covariant cocharacter / period lattice homomorphism `F_Y : Y₁ → Y₂`. -/
  cocharPushforward : Matrix (Fin t₂) (Fin t₁) ℤ
  /-- Induced abelian-quotient dual Lie map `F_A : Lie(A₂)∨ → Lie(A₁)∨` over `R`. -/
  abelianCotangent : Matrix (Fin g₁) (Fin g₂) R
  /-- Raynaud extension cotangent block `F_ext : Lie(T₂)∨ → Lie(A₁)∨` over `R`. -/
  raynaudExtBlock : Matrix (Fin g₁) (Fin t₂) R
/-- Identity homomorphism on a semi-abelian boundary model over `R`. -/
@[expose] def SemiAbelianBoundaryHom.id (R : Type*) [Zero R] [One R] (t g : ℕ) :
    SemiAbelianBoundaryHom R t g t g := ⟨1, 1, 1, 0⟩
/-- Composition `g ∘ f : G₁ → G₃` of semi-abelian boundary homomorphisms over `R`. -/
@[expose] def SemiAbelianBoundaryHom.comp {R : Type*} [CommRing R]
    (g : SemiAbelianBoundaryHom R t₂ g₂ t₃ g₃) (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) :
    SemiAbelianBoundaryHom R t₁ g₁ t₃ g₃ :=
  ⟨f.charPullback * g.charPullback, g.cocharPushforward * f.cocharPushforward,
    f.abelianCotangent * g.abelianCotangent,
    f.abelianCotangent * g.raynaudExtBlock + f.raynaudExtBlock * g.charPullback.map Int.cast⟩
/-- Base change (restriction) of a homomorphism along `φ : R →+* S`. -/
@[expose] def SemiAbelianBoundaryHom.baseChange {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) :
    SemiAbelianBoundaryHom S t₁ g₁ t₂ g₂ :=
  ⟨f.charPullback, f.cocharPushforward, f.abelianCotangent.map φ, f.raynaudExtBlock.map φ⟩
/-- Block upper-triangular Raynaud cotangent matrix `Lie(f)∨ : Lie(G₂)∨ → Lie(G₁)∨` over `R`. -/
@[expose] def SemiAbelianBoundaryHom.cotangentMatrix {R : Type*} [CommRing R]
    (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) : Matrix (Fin g₁ ⊕ Fin t₁) (Fin g₂ ⊕ Fin t₂) R :=
  Matrix.fromBlocks f.abelianCotangent f.raynaudExtBlock 0 (f.charPullback.map Int.cast)
/-- Exact period-pairing compatibility `F_Yᵀ B_{2,k} = B_{1,k} F_X` across all boundary rays. -/
@[expose] def IsCompatiblePeriod {R : Type*} (G₁ : SemiAbelianBoundaryModel r t₁ g₁)
    (G₂ : SemiAbelianBoundaryModel r t₂ g₂) (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) : Prop :=
  ∀ k : Fin r, f.cocharPushforwardᵀ * G₂.periodVal k = G₁.periodVal k * f.charPullback
/-- Exact Raynaud extension coboundary compatibility `F_ext = F_A c₂ - c₁ F_X` over `R`. -/
@[expose] def IsCompatibleRaynaud (R : Type*) [CommRing R] (G₁ : SemiAbelianBoundaryModel r t₁ g₁)
    (G₂ : SemiAbelianBoundaryModel r t₂ g₂) (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) : Prop :=
  f.raynaudExtBlock = f.abelianCotangent * G₂.raynaudClass.map Int.cast -
    G₁.raynaudClass.map Int.cast * f.charPullback.map Int.cast
/-- Compatibility predicate for homomorphisms of semi-abelian boundary models over `R`. -/
@[expose] def IsSemiAbelianBoundaryHom (R : Type*) [CommRing R]
    (G₁ : SemiAbelianBoundaryModel r t₁ g₁) (G₂ : SemiAbelianBoundaryModel r t₂ g₂)
    (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) : Prop :=
  IsCompatiblePeriod G₁ G₂ f ∧ IsCompatibleRaynaud R G₁ G₂ f
/-- Structural FG `R`-lattice stability of `Lie(fK)∨` (finite birational graph closure over `R`). -/
@[expose] def PreservesFGLattice (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂) : Prop :=
  ∃ N : Submodule R K, N ≠ ⊥ ∧ N.FG ∧
    ∀ u : Fin g₂ ⊕ Fin t₂ → K, (∀ x, u x ∈ N) → ∀ y, (fK.cotangentMatrix.mulVec u) y ∈ N
open SemiAbelianBoundaryHom (cotangentMatrix baseChange comp)
private def trivialBoundaryModel (t g : ℕ) : SemiAbelianBoundaryModel 0 t g :=
  ⟨ToroidalMaximalCone.stdOrthant 0, 1, Fin.elim0, 0⟩
private lemma ne_bot_of_one_mem {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Nontrivial K] {N : Submodule R K} (h1 : (1 : K) ∈ N) : N ≠ ⊥ := fun h => by
  have h' : (1 : K) ∈ (⊥ : Submodule R K) := h ▸ h1
  rw [Submodule.mem_bot] at h'; exact one_ne_zero h'
/-- Extensionality lemma for `SemiAbelianBoundaryHom`. -/
theorem SemiAbelianBoundaryHom.ext_iff {R : Type*} (f g : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) :
    f = g ↔ f.charPullback = g.charPullback ∧ f.cocharPushforward = g.cocharPushforward ∧
      f.abelianCotangent = g.abelianCotangent ∧ f.raynaudExtBlock = g.raynaudExtBlock := by
  cases f; cases g; simp
/-- Period compatibility iff valuation compatibility; implies `b₂(F_Y y, x) = b₁(y, F_X x)`. -/
theorem isCompatiblePeriod_iff_valuation {R : Type*} (G₁ : SemiAbelianBoundaryModel r t₁ g₁)
    (G₂ : SemiAbelianBoundaryModel r t₂ g₂) (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) :
    (IsCompatiblePeriod G₁ G₂ f ↔ ∀ (k : Fin r) (y : Fin t₁ → ℤ) (x : Fin t₂ → ℤ),
      G₂.periodValuation k (f.cocharPushforward.mulVec y) x =
        G₁.periodValuation k y (f.charPullback.mulVec x)) ∧
      (IsCompatiblePeriod G₁ G₂ f → ∀ (q : Fin r → ℝ) (y : Fin t₁ → ℤ) (x : Fin t₂ → ℤ),
        G₂.periodPairing q (f.cocharPushforward.mulVec y) x =
          G₁.periodPairing q y (f.charPullback.mulVec x)) := by
  have hiff : IsCompatiblePeriod G₁ G₂ f ↔ ∀ k y x,
      G₂.periodValuation k (f.cocharPushforward.mulVec y) x =
        G₁.periodValuation k y (f.charPullback.mulVec x) := ⟨fun h k y x => by
      unfold periodValuation; rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h k, ← Matrix.mulVec_mulVec],
    fun h k => Matrix.ext fun i j => by
      have hij := h k (Pi.single i 1) (Pi.single j 1); unfold periodValuation at hij
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hij⟩
  exact ⟨hiff, fun h q y x => Finset.prod_congr rfl fun k _ => by rw [hiff.mp h k y x]⟩
/-- Raynaud coboundary compatibility iff unipotent intertwining `U_{c₁} Lie(f)∨ = diag U_{c₂}`. -/
theorem isCompatibleRaynaud_iff_unipotent_conj (R : Type*) [CommRing R]
    (G₁ : SemiAbelianBoundaryModel r t₁ g₁) (G₂ : SemiAbelianBoundaryModel r t₂ g₂)
    (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) :
    IsCompatibleRaynaud R G₁ G₂ f ↔
      Matrix.fromBlocks 1 (G₁.raynaudClass.map (Int.cast : ℤ → R)) 0 1 * f.cotangentMatrix =
        Matrix.fromBlocks f.abelianCotangent 0 0 (f.charPullback.map (Int.cast : ℤ → R)) *
          Matrix.fromBlocks 1 (G₂.raynaudClass.map (Int.cast : ℤ → R)) 0 1 := by
  unfold IsCompatibleRaynaud cotangentMatrix
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  refine ⟨fun h => by rw [h, sub_add_cancel], fun h => eq_sub_of_add_eq ?_⟩
  ext i j; simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
/-- Categorical, base-change, cotangent-matrix, and compatibility functoriality laws. -/
theorem semiAbelianBoundaryHom_cat_laws {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (G₁ : SemiAbelianBoundaryModel r t₁ g₁) (G₂ : SemiAbelianBoundaryModel r t₂ g₂)
    (G₃ : SemiAbelianBoundaryModel r t₃ g₃)
    (f : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) (g : SemiAbelianBoundaryHom R t₂ g₂ t₃ g₃) :
    (SemiAbelianBoundaryHom.id R t₁ g₁).cotangentMatrix = 1 ∧
      (g.comp f).cotangentMatrix = f.cotangentMatrix * g.cotangentMatrix ∧
      (f.baseChange φ).cotangentMatrix = f.cotangentMatrix.map φ ∧
      (SemiAbelianBoundaryHom.id R t₁ g₁).baseChange φ = SemiAbelianBoundaryHom.id S t₁ g₁ ∧
      (g.comp f).baseChange φ = (g.baseChange φ).comp (f.baseChange φ) ∧
      IsSemiAbelianBoundaryHom R G₁ G₁ (SemiAbelianBoundaryHom.id R t₁ g₁) ∧
      (IsSemiAbelianBoundaryHom R G₁ G₂ f → IsSemiAbelianBoundaryHom R G₂ G₃ g →
        IsSemiAbelianBoundaryHom R G₁ G₃ (g.comp f)) ∧
      (IsSemiAbelianBoundaryHom R G₁ G₂ f → IsSemiAbelianBoundaryHom S G₁ G₂ (f.baseChange φ)) := by
  have hInt : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ),
      (M.map (Int.cast : ℤ → R)).map φ = M.map (Int.cast : ℤ → S) := fun M => by ext i j; simp
  refine ⟨by simp [cotangentMatrix, SemiAbelianBoundaryHom.id, Matrix.map_one],
    by unfold cotangentMatrix comp; rw [Matrix.fromBlocks_multiply, matrix_map_intCast_mul]; simp,
    by unfold cotangentMatrix baseChange; ext i j; cases i <;> cases j <;> simp,
    (SemiAbelianBoundaryHom.ext_iff _ _).mpr ⟨rfl, rfl, Matrix.map_one φ (map_zero φ) (map_one φ),
      Matrix.ext fun i j => by simp [baseChange, SemiAbelianBoundaryHom.id]⟩,
    (SemiAbelianBoundaryHom.ext_iff _ _).mpr ⟨rfl, rfl, Matrix.map_mul (f := φ), by
      change (f.abelianCotangent * g.raynaudExtBlock +
        f.raynaudExtBlock * g.charPullback.map Int.cast).map φ = _
      rw [Matrix.map_add φ (map_add φ), Matrix.map_mul (f := φ), Matrix.map_mul (f := φ), hInt]
      rfl⟩,
    ⟨fun _ => by simp [SemiAbelianBoundaryHom.id], by
      simp [IsCompatibleRaynaud, SemiAbelianBoundaryHom.id, Matrix.map_one]⟩,
    fun hf hg => ⟨fun k => by
      change (g.cocharPushforward * f.cocharPushforward)ᵀ * G₃.periodVal k =
        G₁.periodVal k * (f.charPullback * g.charPullback)
      rw [Matrix.transpose_mul, Matrix.mul_assoc, hg.1 k, ← Matrix.mul_assoc, hf.1 k,
        Matrix.mul_assoc],
      by unfold IsCompatibleRaynaud comp; rw [hg.2, hf.2, matrix_map_intCast_mul, Matrix.mul_sub,
           Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel⟩,
    fun hf => ⟨hf.1, by
      unfold IsCompatibleRaynaud baseChange; have hEq := congrArg (Matrix.map · φ) hf.2
      rw [Matrix.map_sub φ (map_sub φ), Matrix.map_mul (f := φ), Matrix.map_mul (f := φ),
        hInt, hInt, hInt] at hEq; exact hEq⟩⟩
/-- Determinant factorization `det(Lie(f)∨) = det(F_A) * det((F_X)_R)` for endomorphisms. -/
@[simp] theorem SemiAbelianBoundaryHom.det_cotangentMatrix {R : Type*} [CommRing R] {g : ℕ}
    (f : SemiAbelianBoundaryHom R t g t g) :
    f.cotangentMatrix.det = f.abelianCotangent.det * (f.charPullback.map Int.cast).det :=
  Matrix.det_fromBlocks_zero₂₁ f.abelianCotangent f.raynaudExtBlock (f.charPullback.map Int.cast)
private lemma intMatrix_mulVec_mem_submodule {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Submodule R K) {v : Fin b → K}
    (hv : ∀ j, v j ∈ N) (i : Fin a) : ((M.map (Int.cast : ℤ → K)).mulVec v) i ∈ N := by
  change ∑ j : Fin b, (M i j : K) * v j ∈ N
  exact N.sum_mem fun j _ => by
    rw [show (M i j : K) * v j = (M i j : R) • v j by rw [Algebra.smul_def, map_intCast]]
    exact N.smul_mem _ (hv j)
/-- **Cayley–Hamilton Integrality Derivation**: `PreservesFGLattice` forces entrywise integrality
of `abelianCotangent` & `raynaudExtBlock`; under `IsCompatibleRaynaud`, abelian stability works. -/
theorem preservesFGLattice_implies_integral (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [IsDomain K] (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂) :
    (PreservesFGLattice R K fK →
      (∀ i j, IsIntegral R (fK.abelianCotangent i j)) ∧
        (∀ i j, IsIntegral R (fK.raynaudExtBlock i j))) ∧
      (∀ {r : ℕ} (G₁ : SemiAbelianBoundaryModel r t₁ g₁) (G₂ : SemiAbelianBoundaryModel r t₂ g₂),
        IsCompatibleRaynaud K G₁ G₂ fK →
        (∃ N : Submodule R K, N ≠ ⊥ ∧ N.FG ∧
          ∀ v : Fin g₂ → K, (∀ j, v j ∈ N) → ∀ i, (fK.abelianCotangent.mulVec v) i ∈ N) →
        PreservesFGLattice R K fK) := by
  refine ⟨fun ⟨N, hNne, hNfg, hstab⟩ => ?_,
    fun G₁ G₂ hRay ⟨N, hNne, hNfg, hAstab⟩ => ⟨N, hNne, hNfg, fun u hu y => ?_⟩⟩
  · have hEntry : ∀ x y, IsIntegral R (fK.cotangentMatrix y x) := fun x y =>
      isIntegral_of_smul_mem_submodule N hNne hNfg _ fun n hn => by
        have hm := hstab (Pi.single x n) (fun z => by
          simp only [Pi.single_apply]; split_ifs; exacts [hn, N.zero_mem]) y
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, smul_eq_mul] using hm
    exact ⟨fun i j => hEntry (Sum.inl j) (Sum.inl i), fun i j => hEntry (Sum.inr j) (Sum.inl i)⟩
  · cases y with
    | inl i =>
      rw [show (fK.cotangentMatrix.mulVec u) (Sum.inl i) =
          (fK.abelianCotangent.mulVec (u ∘ Sum.inl)) i +
            (fK.raynaudExtBlock.mulVec (u ∘ Sum.inr)) i by
        simp [cotangentMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type], hRay,
        Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact N.add_mem (hAstab _ (fun j => hu (Sum.inl j)) i) (N.sub_mem
        (hAstab _ (intMatrix_mulVec_mem_submodule G₂.raynaudClass N fun l => hu (Sum.inr l)) i)
        (intMatrix_mulVec_mem_submodule G₁.raynaudClass N
          (intMatrix_mulVec_mem_submodule fK.charPullback N fun l => hu (Sum.inr l)) i))
    | inr i =>
      rw [show (fK.cotangentMatrix.mulVec u) (Sum.inr i) =
          ((fK.charPullback.map (Int.cast : ℤ → K)).mulVec (u ∘ Sum.inr)) i by
        simp [cotangentMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]]
      exact intMatrix_mulVec_mem_submodule fK.charPullback N (fun l => hu (Sum.inr l)) i
private lemma mulVec_mem_mul_submodule {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {α β : Type*} [Fintype β] (M : Matrix α β K) (P Q : Submodule R K)
    (hP : ∀ v : β → K, (∀ j, v j ∈ P) → ∀ i, (M.mulVec v) i ∈ P)
    {u : β → K} (hu : ∀ j, u j ∈ P * Q) (i : α) : (M.mulVec u) i ∈ P * Q := by
  classical
  exact (P * Q).sum_mem fun j _ => Submodule.mul_induction_on (hu j) (fun p hp q hq => by
      have hp' : M i j * p ∈ P := by
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hP (Pi.single j p) (fun k => by
          simp only [Pi.single_apply]; split_ifs; exacts [hp, P.zero_mem]) i
      rw [← mul_assoc]; exact Submodule.mul_mem_mul hp' hq)
    (fun _ _ hx hy => by rw [mul_add]; exact (P * Q).add_mem hx hy)
/-- Closure of `PreservesFGLattice R K` under base change from `R`, identity, and composition. -/
theorem preservesFGLattice_laws (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [IsDomain K]
    (fR : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂)
    (gK : SemiAbelianBoundaryHom K t₂ g₂ t₃ g₃) :
    PreservesFGLattice R K (fR.baseChange (algebraMap R K)) ∧
      PreservesFGLattice R K (SemiAbelianBoundaryHom.id K t₁ g₁) ∧
      (PreservesFGLattice R K fK → PreservesFGLattice R K gK →
        PreservesFGLattice R K (gK.comp fK)) := by
  let N1 : Submodule R K := Submodule.span R {(1 : K)}; let M := trivialBoundaryModel
  have hN1 : N1 ≠ ⊥ ∧ N1.FG := ⟨ne_bot_of_one_mem (Submodule.subset_span (Set.mem_singleton 1)),
    Submodule.fg_span (Set.finite_singleton 1)⟩
  have hcat := semiAbelianBoundaryHom_cat_laws (algebraMap R K) (M t₁ g₁) (M t₂ g₂) (M t₂ g₂) fR
    (SemiAbelianBoundaryHom.id R t₂ g₂)
  have hcatK := semiAbelianBoundaryHom_cat_laws (RingHom.id K) (M t₁ g₁) (M t₂ g₂) (M t₃ g₃) fK gK
  refine ⟨⟨N1, hN1.1, hN1.2, fun u hu y => by
      rw [hcat.2.2.1]; change ∑ x, algebraMap R K (fR.cotangentMatrix y x) * u x ∈ N1
      exact N1.sum_mem fun x _ => by rw [← Algebra.smul_def]; exact N1.smul_mem _ (hu x)⟩,
    ⟨N1, hN1.1, hN1.2, fun u hu y => by rw [hcatK.1, Matrix.one_mulVec]; exact hu y⟩,
    fun ⟨M₁, hM₁ne, hM₁fg, hM₁⟩ ⟨M₂, hM₂ne, hM₂fg, hM₂⟩ =>
      ⟨M₁ * M₂, fun hbot => by
        obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM₁ne
        obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM₂ne
        have h0 : a * b ∈ (⊥ : Submodule R K) := hbot ▸ Submodule.mul_mem_mul ha hb
        rw [Submodule.mem_bot] at h0; exact mul_ne_zero ha0 hb0 h0, Submodule.FG.mul hM₁fg hM₂fg,
        fun u hu y => by
        rw [hcatK.2.1, ← Matrix.mulVec_mulVec]
        exact mulVec_mem_mul_submodule fK.cotangentMatrix M₁ M₂ hM₁ (fun z => by
          rw [mul_comm]; exact mulVec_mem_mul_submodule gK.cotangentMatrix M₂ M₁ hM₂
            (fun x => by rw [mul_comm]; exact hu x) z) y⟩⟩
/-- Canonical Faltings–Chai extension operator lifting `fK` over `K = Frac(R)` to normal `R`. -/
@[expose] def extendSemiAbelianHom (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [IsDomain K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂) (hlat : PreservesFGLattice R K fK) :
    SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂ :=
  let h := (preservesFGLattice_implies_integral R K fK).1 hlat
  let lift {x : K} (hx : IsIntegral R x) : R :=
    Classical.choose ((IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp hx)
  ⟨fK.charPullback, fK.cocharPushforward, fun i j => lift (h.1 i j), fun i j => lift (h.2 i j)⟩
private lemma extendSemiAbelianHom_baseChange (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] [IsDomain K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂) (hlat : PreservesFGLattice R K fK) :
    (extendSemiAbelianHom R K fK hlat).baseChange (algebraMap R K) = fK :=
  (SemiAbelianBoundaryHom.ext_iff _ _).mpr ⟨rfl, rfl,
    Matrix.ext fun i j => Classical.choose_spec ((IsIntegrallyClosed.isIntegral_iff (R := R)
      (K := K)).mp (((preservesFGLattice_implies_integral R K fK).1 hlat).1 i j)),
    Matrix.ext fun i j => Classical.choose_spec ((IsIntegrallyClosed.isIntegral_iff (R := R)
      (K := K)).mp (((preservesFGLattice_implies_integral R K fK).1 hlat).2 i j))⟩
private lemma baseChange_injective_of_fractionRing (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] [IsFractionRing R K] {u v : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂}
    (huv : u.baseChange (algebraMap R K) = v.baseChange (algebraMap R K)) : u = v := by
  have hinj := IsFractionRing.injective R K; have hEq := (SemiAbelianBoundaryHom.ext_iff _ _).mp huv
  exact (SemiAbelianBoundaryHom.ext_iff _ _).mpr ⟨hEq.1, hEq.2.1,
    Matrix.ext fun i j => hinj (congrFun (congrFun hEq.2.2.1 i) j),
    Matrix.ext fun i j => hinj (congrFun (congrFun hEq.2.2.2 i) j)⟩
/-- **Faltings–Chai Homomorphism Extension (Raynaud Model)** over normal `R ↪ K = Frac(R)`. -/
theorem semiAbelian_hom_extension (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [IsDomain K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (G₁ : SemiAbelianBoundaryModel r t₁ g₁) (G₂ : SemiAbelianBoundaryModel r t₂ g₂)
    (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂)
    (hK : IsSemiAbelianBoundaryHom K G₁ G₂ fK) (hlat : PreservesFGLattice R K fK) :
    let f := extendSemiAbelianHom R K fK hlat
    (∃! g : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂, g.baseChange (algebraMap R K) = fK) ∧
      f.baseChange (algebraMap R K) = fK ∧ IsSemiAbelianBoundaryHom R G₁ G₂ f ∧
      f.charPullback = fK.charPullback ∧ f.cocharPushforward = fK.cocharPushforward ∧
      f.abelianCotangent.map (algebraMap R K) = fK.abelianCotangent ∧
      f.raynaudExtBlock.map (algebraMap R K) = fK.raynaudExtBlock ∧
      f.cotangentMatrix.map (algebraMap R K) = fK.cotangentMatrix ∧
      (∀ (q : Fin r → ℝ) (y : Fin t₁ → ℤ) (x : Fin t₂ → ℤ),
        G₂.periodPairing q (f.cocharPushforward.mulVec y) x =
          G₁.periodPairing q y (f.charPullback.mulVec x)) := by
  intro f; have hbc : f.baseChange (algebraMap R K) = fK := extendSemiAbelianHom_baseChange R K _ _
  have hEq := (SemiAbelianBoundaryHom.ext_iff _ _).mp hbc; simp only [baseChange] at hEq
  have hraynaud : IsCompatibleRaynaud R G₁ G₂ f := by
    ext i j; apply IsFractionRing.injective R K
    have hRHS : (f.abelianCotangent * G₂.raynaudClass.map (Int.cast : ℤ → R) -
        G₁.raynaudClass.map (Int.cast : ℤ → R) * f.charPullback.map (Int.cast : ℤ → R)).map
          (algebraMap R K) = fK.abelianCotangent * G₂.raynaudClass.map (Int.cast : ℤ → K) -
          G₁.raynaudClass.map (Int.cast : ℤ → K) * fK.charPullback.map (Int.cast : ℤ → K) := by
      rw [Matrix.map_sub (algebraMap R K) (map_sub _), Matrix.map_mul (f := algebraMap R K),
        Matrix.map_mul (f := algebraMap R K), hEq.2.2.1]
      congr 1; · congr 1; ext a b; simp
      · congr 1 <;> (ext a b; simp [f, extendSemiAbelianHom])
    have hL := congrFun (congrFun hEq.2.2.2 i) j; have hR := congrFun (congrFun hRHS i) j
    simp only [Matrix.map_apply] at hL hR; rw [hL, hR]; exact congrFun (congrFun hK.2 i) j
  exact ⟨⟨f, hbc, fun g hg => baseChange_injective_of_fractionRing R K (hg.trans hbc.symm)⟩,
    hbc, ⟨hK.1, hraynaud⟩, rfl, rfl, hEq.2.2.1, hEq.2.2.2, by
      rw [← (semiAbelianBoundaryHom_cat_laws (algebraMap R K) G₁ G₂ G₂ f
        (SemiAbelianBoundaryHom.id R t₂ g₂)).2.2.1, hbc],
    (isCompatiblePeriod_iff_valuation G₁ G₂ f).2 hK.1⟩
/-- Functoriality and equivalence laws for `extendSemiAbelianHom` (`baseChange`, `id`, `comp`). -/
theorem semiAbelian_hom_extension_functorial (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [IsDomain K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (fR : SemiAbelianBoundaryHom R t₁ g₁ t₂ g₂) (fK : SemiAbelianBoundaryHom K t₁ g₁ t₂ g₂)
    (gK : SemiAbelianBoundaryHom K t₂ g₂ t₃ g₃)
    (hlatF : PreservesFGLattice R K fK) (hlatG : PreservesFGLattice R K gK) :
    extendSemiAbelianHom R K (fR.baseChange (algebraMap R K))
        (preservesFGLattice_laws R K fR fK gK).1 = fR ∧
      extendSemiAbelianHom R K (SemiAbelianBoundaryHom.id K t₁ g₁)
        (preservesFGLattice_laws R K fR fK gK).2.1 = SemiAbelianBoundaryHom.id R t₁ g₁ ∧
      extendSemiAbelianHom R K (gK.comp fK)
        ((preservesFGLattice_laws R K fR fK gK).2.2 hlatF hlatG) =
        (extendSemiAbelianHom R K gK hlatG).comp (extendSemiAbelianHom R K fK hlatF) := by
  let M := trivialBoundaryModel
  exact ⟨baseChange_injective_of_fractionRing R K (extendSemiAbelianHom_baseChange R K _ _),
    baseChange_injective_of_fractionRing R K (by rw [extendSemiAbelianHom_baseChange,
      (semiAbelianBoundaryHom_cat_laws (algebraMap R K) (M t₁ g₁) (M t₂ g₂) (M t₃ g₃) fR
        (extendSemiAbelianHom R K gK hlatG)).2.2.2.1]),
    baseChange_injective_of_fractionRing R K (by rw [extendSemiAbelianHom_baseChange,
      (semiAbelianBoundaryHom_cat_laws (algebraMap R K) (M t₁ g₁) (M t₂ g₂) (M t₃ g₃)
        (extendSemiAbelianHom R K fK hlatF) (extendSemiAbelianHom R K gK hlatG)).2.2.2.2.1,
      extendSemiAbelianHom_baseChange, extendSemiAbelianHom_baseChange])⟩
end FaltingsChaiHomExtension
/-! ## Section 3: Raynaud Dual Lie Splitting, Split-Torus Semi-Negativity, and Hodge Determinant -/
section TorusLieSemiNegativity
open SemiAbelianDegeneration (totalDim periodMetricMat)
open Finset (sum_congr sum_nonneg sum_comm sum_mul mul_sum single_le_sum mem_univ)
/-- Dual Lie module `Lie(A)∨ ≅ R^{gA}` of the abelian quotient `A`. -/
abbrev AbelianDualLie (R : Type*) (gA : ℕ) : Type _ := Fin gA → R
/-- Dual Lie module `Lie(T)∨ ≅ X ⊗_ℤ R ≅ R^t` of the split-torus boundary component `T`. -/
abbrev TorusDualLie (R : Type*) (t : ℕ) : Type _ := Fin t → R
/-- Dual Lie module `Lie(G)∨ ≅ R^{gA + t}` of the semi-abelian boundary model `G`. -/
abbrev SemiAbelianDualLie (R : Type*) (gA t : ℕ) : Type _ := Fin gA ⊕ Fin t → R
/-- Data-only Raynaud cotangent splitting `E ∈ M_{gA × t}(R)` of the Raynaud sequence. -/
structure RaynaudLieSplitting (R : Type*) (gA t : ℕ) where
  /-- Extension splitting matrix `E : Matrix (Fin gA) (Fin t) R`. -/
  extMatrix : Matrix (Fin gA) (Fin t) R
/-- Canonical Raynaud inclusion `ι : Lie(A)∨ ↪ Lie(G)∨`. -/
@[expose] def raynaudLieIncl (R : Type*) [CommRing R] (gA t : ℕ) :
    AbelianDualLie R gA →ₗ[R] SemiAbelianDualLie R gA t :=
  ⟨⟨fun v => Sum.elim v 0, fun _ _ => by ext x; cases x <;> simp⟩,
    fun _ _ => by ext x; cases x <;> simp⟩
/-- Canonical Raynaud projection `π : Lie(G)∨ ↠ Lie(T)∨`. -/
@[expose] def raynaudLieProj (R : Type*) [CommRing R] (gA t : ℕ) :
    SemiAbelianDualLie R gA t →ₗ[R] TorusDualLie R t :=
  ⟨⟨fun u j => u (Sum.inr j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
/-- Splitting section `s_E : Lie(T)∨ → Lie(G)∨` sending `w ↦ (E w, w)`. -/
@[expose] def RaynaudLieSplitting.sectionMap {R : Type*} [CommRing R]
    (S : RaynaudLieSplitting R gA t) : TorusDualLie R t →ₗ[R] SemiAbelianDualLie R gA t :=
  ⟨⟨fun w => Sum.elim (S.extMatrix.mulVec w) w,
    fun _ _ => by ext x; cases x <;> simp [Matrix.mulVec_add]⟩,
    fun _ _ => by ext x; cases x <;> simp [Matrix.mulVec_smul]⟩
/-- Explicit `R`-linear splitting equivalence `Lie(G)∨ ≃ₗ[R] Lie(A)∨ × Lie(T)∨` induced by `S`. -/
@[expose] def RaynaudLieSplitting.splittingEquiv {R : Type*} [CommRing R]
    (S : RaynaudLieSplitting R gA t) :
    SemiAbelianDualLie R gA t ≃ₗ[R] AbelianDualLie R gA × TorusDualLie R t where
  toFun u := (fun i => u (Sum.inl i) - (S.extMatrix.mulVec (u ∘ Sum.inr)) i, u ∘ Sum.inr)
  invFun p := Sum.elim (p.1 + S.extMatrix.mulVec p.2) p.2
  map_add' u v := Prod.ext (funext fun x => by
    have hm := congrFun (Matrix.mulVec_add S.extMatrix (u ∘ Sum.inr) (v ∘ Sum.inr)) x
    simp only [Pi.add_apply, Prod.fst_add] at hm ⊢
    change u (Sum.inl x) + v (Sum.inl x) - (S.extMatrix.mulVec (u ∘ Sum.inr + v ∘ Sum.inr)) x = _
    rw [hm]; ring) rfl
  map_smul' c u := Prod.ext (funext fun x => by
    have hm := congrFun (Matrix.mulVec_smul S.extMatrix c (u ∘ Sum.inr)) x
    simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, RingHom.id_apply] at hm ⊢
    change c * u (Sum.inl x) - (S.extMatrix.mulVec (c • (u ∘ Sum.inr))) x = _; rw [hm]; ring) rfl
  left_inv u := by ext x; cases x <;> simp
  right_inv p := by ext x <;> simp
/-- Unipotent block change-of-splitting matrix `U_E = [[I, E], [0, I]]` on `Lie(G)∨`. -/
@[expose] def RaynaudLieSplitting.unipotentMatrix {R : Type*} [CommRing R]
    (S : RaynaudLieSplitting R gA t) : Matrix (Fin gA ⊕ Fin t) (Fin gA ⊕ Fin t) R :=
  Matrix.fromBlocks 1 S.extMatrix 0 1
/-- Exactness, splitting, and block-triangular determinant for `0 → Lie(A)∨ → Lie(G)∨ → Lie(T)∨`. -/
theorem raynaud_dualLie_shortExact_and_split (R : Type*) [CommRing R]
    (S : RaynaudLieSplitting R gA t) (M_A : Matrix (Fin gA) (Fin gA) R)
    (M_ext : Matrix (Fin gA) (Fin t) R) (M_T : Matrix (Fin t) (Fin t) R) :
    Function.Injective (raynaudLieIncl R gA t) ∧ Function.Surjective (raynaudLieProj R gA t) ∧
      LinearMap.range (raynaudLieIncl R gA t) = LinearMap.ker (raynaudLieProj R gA t) ∧
      (raynaudLieProj R gA t).comp S.sectionMap = LinearMap.id ∧
      (∀ v : AbelianDualLie R gA, S.splittingEquiv (raynaudLieIncl R gA t v) = (v, 0)) ∧
      (∀ w : TorusDualLie R t, S.splittingEquiv (S.sectionMap w) = (0, w)) ∧
      S.unipotentMatrix.det = 1 ∧ (Matrix.fromBlocks M_A M_ext 0 M_T).det = M_A.det * M_T.det := by
  refine ⟨fun _ _ huv => funext fun i => congrFun huv (Sum.inl i), fun w => ⟨Sum.elim 0 w, rfl⟩,
    ?_, by ext w j; rfl,
    fun v => Prod.ext (funext fun i => by change v i - (S.extMatrix.mulVec 0) i = v i; simp) rfl,
    fun w => Prod.ext (funext fun i => sub_self _) rfl,
    by simp [RaynaudLieSplitting.unipotentMatrix], Matrix.det_fromBlocks_zero₂₁ M_A M_ext M_T⟩
  ext u; simp only [LinearMap.mem_range, LinearMap.mem_ker, raynaudLieIncl, raynaudLieProj,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨v, hv⟩ => by rw [← hv]; rfl, fun hu => ⟨fun i => u (Sum.inl i),
    funext fun x => by cases x with | inl _ => rfl | inr j => exact (congrFun hu j).symm⟩⟩
/-- Data-only Raynaud cotangent transition cocycle with `GL_t(ℤ)` torus monodromy `T_T(p)`. -/
structure RaynaudTransitionCocycle (R : Type*) [CommRing R] (m gA t : ℕ) where
  /-- Abelian-quotient Hodge transition matrices `T_A(p) ∈ GL_{gA}(R)`. -/
  abelianGluing : Fin m → GL (Fin gA) R
  /-- Integral character-lattice monodromy `T_T(p) ∈ GL_t(ℤ)` of `Lie(T)∨ ≅ X ⊗_ℤ 𝒪_C`. -/
  torusGluing : Fin m → GL (Fin t) ℤ
  /-- Raynaud extension gluing block `E(p) ∈ M_{gA × t}(R)`. -/
  extGluing : Fin m → Matrix (Fin gA) (Fin t) R
/-- Assembled invertible Raynaud gluing matrix `M_G(p) ∈ GL_{gA + t}(R)` on `Lie(G)∨`. -/
@[expose] def RaynaudTransitionCocycle.raynaudGluingGL {R : Type*} [CommRing R]
    (coc : RaynaudTransitionCocycle R m gA t) (p : Fin m) : GL (Fin gA ⊕ Fin t) R where
  val := Matrix.fromBlocks (coc.abelianGluing p).val (coc.extGluing p) 0
    ((coc.torusGluing p).val.map Int.cast)
  inv := Matrix.fromBlocks (coc.abelianGluing p)⁻¹.val
    (-((coc.abelianGluing p)⁻¹.val * coc.extGluing p * (coc.torusGluing p)⁻¹.val.map Int.cast)) 0
    ((coc.torusGluing p)⁻¹.val.map Int.cast)
  val_inv := by
    have hT : (coc.torusGluing p).val.map (Int.cast : ℤ → R) *
        (coc.torusGluing p)⁻¹.val.map Int.cast = 1 := by
      rw [← matrix_map_intCast_mul]; simp [Matrix.map_one]
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_neg, ← Matrix.mul_assoc, hT]; simp
  inv_val := by
    have hT : (coc.torusGluing p)⁻¹.val.map (Int.cast : ℤ → R) *
        (coc.torusGluing p).val.map Int.cast = 1 := by
      rw [← matrix_map_intCast_mul]; simp [Matrix.map_one]
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_assoc, hT]; simp
/-- `GL_t(ℤ)` torus change-of-basis action on a Raynaud transition cocycle. -/
@[expose] def RaynaudTransitionCocycle.changeTorusBasis {R : Type*} [CommRing R]
    (coc : RaynaudTransitionCocycle R m gA t) (U : GL (Fin t) ℤ) :
    RaynaudTransitionCocycle R m gA t :=
  ⟨coc.abelianGluing, fun p => U⁻¹ * coc.torusGluing p * U,
    fun p => coc.extGluing p * U.val.map Int.cast⟩
/-- Raynaud splitting coboundary conjugation `M_G(p) ↦ U_S⁻¹ M_G(p) U_S` on `coc`. -/
@[expose] def RaynaudTransitionCocycle.conjugateBySplitting {R : Type*} [CommRing R]
    (coc : RaynaudTransitionCocycle R m gA t) (S : RaynaudLieSplitting R gA t) :
    RaynaudTransitionCocycle R m gA t :=
  ⟨coc.abelianGluing, coc.torusGluing, fun p => (coc.abelianGluing p).val * S.extMatrix +
    coc.extGluing p - S.extMatrix * (coc.torusGluing p).val.map Int.cast⟩
/-- Degree `deg_C(ω_A)` of the abelian quotient Hodge bundle along `coc`. -/
@[expose] def abelianHodgeDeg {R : Type*} [CommRing R] (degHom : Rˣ →* Multiplicative ℝ)
    (coc : RaynaudTransitionCocycle R m gA t) : ℝ :=
  ∑ p : Fin m, Multiplicative.toAdd (degHom (coc.abelianGluing p).det)
/-- Degree `deg_C(Lie(T)∨)` of the torus dual Lie bundle along `coc`. -/
@[expose] def torusDualLieDeg {R : Type*} [CommRing R] (degHom : Rˣ →* Multiplicative ℝ)
    (coc : RaynaudTransitionCocycle R m gA t) : ℝ :=
  ∑ p : Fin m, Multiplicative.toAdd (degHom
    (Units.map (Int.castRingHom R).toMonoidHom (coc.torusGluing p).det))
/-- Degree `deg_C(Lie(T)) = -deg_C(Lie(T)∨)` of the torus Lie bundle along `coc`. -/
@[expose] def torusLieDeg {R : Type*} [CommRing R] (degHom : Rˣ →* Multiplicative ℝ)
    (coc : RaynaudTransitionCocycle R m gA t) : ℝ := -torusDualLieDeg degHom coc
/-- Total Hodge determinant degree `deg_C(ω_G)` computed directly from `coc.raynaudGluingGL p`. -/
@[expose] def hodgeDetDeg {R : Type*} [CommRing R] (degHom : Rˣ →* Multiplicative ℝ)
    (coc : RaynaudTransitionCocycle R m gA t) : ℝ :=
  ∑ p : Fin m, Multiplicative.toAdd (degHom (coc.raynaudGluingGL p).det)
/-- Average dual Lie slope `μ(Lie(A)∨) = deg_C(ω_A) / gA` along `coc`. -/
@[expose] def abelianDualLieSlope {R : Type*} [CommRing R] (degHom : Rˣ →* Multiplicative ℝ)
    (coc : RaynaudTransitionCocycle R m gA t) : ℝ := abelianHodgeDeg degHom coc / (gA : ℝ)
/-- Average Hodge slope `μ(Lie(G)∨) = deg_C(ω_G) / (gA + t)` along `coc`. -/
@[expose] def hodgeDualLieSlope {R : Type*} [CommRing R] (G : SemiAbelianBoundaryModel r t gA)
    (degHom : Rˣ →* Multiplicative ℝ) (coc : RaynaudTransitionCocycle R m gA t) : ℝ :=
  hodgeDetDeg degHom coc / (G.totalDim : ℝ)
/-- Data-only complete toroidal boundary curve `C` recording boundary intersections `(D_k · C)`. -/
structure ToroidalBoundaryCurve (r : ℕ) where
  /-- Intersection numbers `d_k = (D_k · C)` with the `r` toroidal boundary divisors. -/
  divisorIntersection : Fin r → ℝ
/-- Pushforward of a toroidal boundary curve `C'` along `A : Matrix (Fin r') (Fin r) ℤ`. -/
@[expose] def ToroidalBoundaryCurve.pushforward (C' : ToroidalBoundaryCurve r')
    (A : Matrix (Fin r') (Fin r) ℤ) : ToroidalBoundaryCurve r :=
  ⟨fun k => ∑ i : Fin r', (A i k : ℝ) * C'.divisorIntersection i⟩
/-- Effectiveness predicate: `C` meets every toroidal boundary divisor with `d_k ≥ 0`. -/
@[expose] def IsEffectiveBoundaryCurve (C : ToroidalBoundaryCurve r) : Prop :=
  ∀ k : Fin r, 0 ≤ C.divisorIntersection k
/-- Strict boundary-curve predicate: `C` meets every toroidal boundary divisor with `d_k > 0`. -/
@[expose] def IsStrictBoundaryCurve (C : ToroidalBoundaryCurve r) : Prop :=
  ∀ k : Fin r, 0 < C.divisorIntersection k
/-- Raynaud quadratic period-valuation intersection pairing `∑_k Q_k(y) (D_k · C)` along `C`. -/
@[expose] def periodValuationDeg (G : SemiAbelianBoundaryModel r t gA)
    (C : ToroidalBoundaryCurve r) (y : Fin t → ℤ) : ℝ :=
  ∑ k : Fin r, (G.polarizedQuadForm k y : ℝ) * C.divisorIntersection k
/-- Quadratic scaling, evenness, `GL_t(ℤ)` invariance, and projection of `periodValuationDeg`. -/
theorem periodValuationDeg_quadratic_and_invariant (G : SemiAbelianBoundaryModel r t gA)
    (A : Matrix (Fin r') (Fin r) ℤ) (cone' : ToroidalMaximalCone r')
    (C : ToroidalBoundaryCurve r) (C' : ToroidalBoundaryCurve r') (U : GL (Fin t) ℤ) :
    (∀ (n : ℤ) (y : Fin t → ℤ),
      periodValuationDeg G C (n • y) = (n : ℝ) ^ 2 * periodValuationDeg G C y) ∧
      (∀ y : Fin t → ℤ, periodValuationDeg G C (-y) = periodValuationDeg G C y) ∧
      (∀ y : Fin t → ℤ,
        periodValuationDeg (G.changeTorusBasis U) C y = periodValuationDeg G C (U.val.mulVec y)) ∧
      (∀ y : Fin t → ℤ,
        periodValuationDeg (G.changeTorusBasis U) C (U⁻¹.val.mulVec y) =
          periodValuationDeg G C y) ∧
      (∀ y : Fin t → ℤ,
        periodValuationDeg (G.pullbackByMonomial A cone') C' y =
          periodValuationDeg G (C'.pushforward A) y) ∧
      (HasNonnegEntries A → IsEffectiveBoundaryCurve C' →
        IsEffectiveBoundaryCurve (C'.pushforward A)) := by
  have hscale : ∀ (n : ℤ) (y : Fin t → ℤ),
      periodValuationDeg G C (n • y) = (n : ℝ) ^ 2 * periodValuationDeg G C y := fun n y => by
    unfold periodValuationDeg; rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [show G.polarizedQuadForm k (n • y) = n ^ 2 * G.polarizedQuadForm k y by
      rw [polarizedQuadForm_eq_dotProduct, polarizedQuadForm_eq_dotProduct, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring]; push_cast; ring
  have hGL : ∀ y, periodValuationDeg (G.changeTorusBasis U) C y =
      periodValuationDeg G C (U.val.mulVec y) := fun y =>
    sum_congr rfl fun k _ => by rw [(changeTorusBasis_invariance G U (fun _ => 1)).2.1 k y]
  refine ⟨hscale, fun y => by simpa [neg_one_smul] using hscale (-1) y, hGL, fun y => by
    rw [hGL, Matrix.mulVec_mulVec]; have hU : U.val * U⁻¹.val = 1 := by simp
    rw [hU, Matrix.one_mulVec], fun y => ?_, fun hA hC k => by
    change 0 ≤ ∑ i : Fin r', (A i k : ℝ) * C'.divisorIntersection i
    exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hA i k) (hC i)⟩
  unfold periodValuationDeg ToroidalBoundaryCurve.pushforward
  have hq : ∀ i, ((G.pullbackByMonomial A cone').polarizedQuadForm i y : ℝ) =
      ∑ k : Fin r, (A i k : ℝ) * (G.polarizedQuadForm k y : ℝ) := fun i => by
    change (((G.pullbackByMonomial A cone').periodValuation i y (G.charLatticeMap y) : ℤ) : ℝ) = _
    rw [(pullbackByMonomial_period_and_positivity G A cone').1 i y (G.charLatticeMap y)]
    push_cast; rfl
  simp_rw [hq, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
/-- **Split-Torus Dual Lie Semi-Negativity, Hodge Nefness, and Period-Valuation Positivity**
(Raynaud-cocycle formalization of Faltings–Chai Ch. V §2; Lan Ch. 6.4). -/
theorem semiAbelian_torus_lie_seminegative {R : Type*} [CommRing R]
    (G : SemiAbelianBoundaryModel r t gA) (hpos : IsConePositivePeriod G)
    (C : ToroidalBoundaryCurve r) (hC : IsEffectiveBoundaryCurve C)
    (S : RaynaudLieSplitting R gA t) (coc : RaynaudTransitionCocycle R m gA t)
    (degHom : Rˣ →* Multiplicative ℝ) :
    (Function.Injective (raynaudLieIncl R gA t) ∧ Function.Surjective (raynaudLieProj R gA t) ∧
      LinearMap.range (raynaudLieIncl R gA t) = LinearMap.ker (raynaudLieProj R gA t) ∧
      (raynaudLieProj R gA t).comp S.sectionMap = LinearMap.id) ∧
    (∀ p : Fin m, (coc.raynaudGluingGL p).det = (coc.abelianGluing p).det *
      Units.map (Int.castRingHom R).toMonoidHom (coc.torusGluing p).det) ∧
    torusDualLieDeg degHom coc = 0 ∧ torusDualLieDeg degHom coc ≤ 0 ∧
    0 ≤ torusLieDeg degHom coc ∧
    hodgeDetDeg degHom coc = abelianHodgeDeg degHom coc + torusDualLieDeg degHom coc ∧
    hodgeDetDeg degHom coc = abelianHodgeDeg degHom coc ∧
    (0 ≤ abelianHodgeDeg degHom coc → 0 ≤ hodgeDetDeg degHom coc) ∧
    (∀ U : GL (Fin t) ℤ,
      torusDualLieDeg degHom (coc.changeTorusBasis U) = torusDualLieDeg degHom coc ∧
        hodgeDetDeg degHom (coc.changeTorusBasis U) = hodgeDetDeg degHom coc) ∧
    hodgeDetDeg degHom (coc.conjugateBySplitting S) = hodgeDetDeg degHom coc ∧
    (0 < gA → 0 ≤ abelianHodgeDeg degHom coc →
      hodgeDualLieSlope G degHom coc ≤ abelianDualLieSlope degHom coc ∧
        (0 < t → 0 < abelianHodgeDeg degHom coc →
          hodgeDualLieSlope G degHom coc < abelianDualLieSlope degHom coc)) ∧
    (∀ y : Fin t → ℤ, 0 ≤ periodValuationDeg G C y) ∧
    (IsStrictBoundaryCurve C → ∀ y : Fin t → ℤ, y ≠ 0 → 0 < periodValuationDeg G C y) := by
  have hses := raynaud_dualLie_shortExact_and_split R S 1 0 1
  have hdet_split : ∀ (c : RaynaudTransitionCocycle R m gA t) (p : Fin m),
      (c.raynaudGluingGL p).det = (c.abelianGluing p).det *
        Units.map (Int.castRingHom R).toMonoidHom (c.torusGluing p).det := fun c p => by
    rw [Units.ext_iff]; simp only [Units.val_mul, Units.coe_map, Matrix.GeneralLinearGroup.det,
      MonoidHom.coe_mk, OneHom.coe_mk]
    have hmap : ((c.torusGluing p).val.map (Int.cast : ℤ → R)).det =
        Int.castRingHom R (c.torusGluing p).val.det :=
      (RingHom.map_det (Int.castRingHom R) (c.torusGluing p).val).symm
    exact (raynaud_dualLie_shortExact_and_split R S (c.abelianGluing p).val (c.extGluing p)
      ((c.torusGluing p).val.map Int.cast)).2.2.2.2.2.2.2.trans (by rw [hmap]; rfl)
  have htorus_zero : ∀ c : RaynaudTransitionCocycle R m gA t, torusDualLieDeg degHom c = 0 :=
    fun c => Finset.sum_eq_zero fun p _ => by
      let u := Units.map (Int.castRingHom R).toMonoidHom (c.torusGluing p).det
      have h2 : degHom u * degHom u = 1 := by
        rw [← map_mul, ← sq, show u ^ 2 = 1 by rw [← map_pow, int_unit_sq_eq_one, map_one], map_one]
      have hadd := congrArg Multiplicative.toAdd h2; rw [toAdd_mul, toAdd_one] at hadd; linarith
  have hhodge_add : ∀ c : RaynaudTransitionCocycle R m gA t,
      hodgeDetDeg degHom c = abelianHodgeDeg degHom c + torusDualLieDeg degHom c := fun c => by
    unfold hodgeDetDeg abelianHodgeDeg torusDualLieDeg; rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [hdet_split c p, map_mul, toAdd_mul]
  have htd0 := htorus_zero coc
  have hh_eq : hodgeDetDeg degHom coc = abelianHodgeDeg degHom coc := by
    rw [hhodge_add coc, htd0, add_zero]
  refine ⟨⟨hses.1, hses.2.1, hses.2.2.1, hses.2.2.2.1⟩, hdet_split coc, htd0, htd0.le,
    by unfold torusLieDeg; rw [htd0]; norm_num, hhodge_add coc, hh_eq, fun hA => by rwa [hh_eq],
    fun U => ⟨by rw [htorus_zero, htd0], by rw [hhodge_add, htorus_zero, add_zero, hh_eq]; rfl⟩,
    by rw [hhodge_add, htorus_zero, add_zero, hh_eq]; rfl, fun hgA hA => ⟨by
      unfold hodgeDualLieSlope abelianDualLieSlope totalDim; rw [hh_eq,
        div_le_div_iff₀ (by exact_mod_cast (show 0 < gA + t by omega)) (by exact_mod_cast hgA)]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t], fun ht hApos => by
      unfold hodgeDualLieSlope abelianDualLieSlope totalDim; rw [hh_eq,
        div_lt_div_iff₀ (by exact_mod_cast (show 0 < gA + t by omega)) (by exact_mod_cast hgA)]
      push_cast; nlinarith [(by exact_mod_cast ht : (0 : ℝ) < (t : ℝ))]⟩,
    fun y => sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hpos.1 k y) (hC k),
    fun hstrict y hy => by
      obtain ⟨k₀, hk₀⟩ := hpos.2 y hy
      exact lt_of_lt_of_le (mul_pos (by exact_mod_cast hk₀) (hstrict k₀))
        (single_le_sum (fun k _ => mul_nonneg (by exact_mod_cast hpos.1 k y) (hC k))
          (mem_univ k₀))⟩
private lemma posSemidef_of_int_quad_nonneg (M : Matrix (Fin t) (Fin t) ℤ) (hsym : M.IsSymm)
    (hnn : ∀ y : Fin t → ℤ, 0 ≤ dotProduct y (M.mulVec y)) :
    (M.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  let MR : Matrix (Fin t) (Fin t) ℝ := M.map Int.cast
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    simpa [Matrix.transpose_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hsym.eq i) j), fun v => ?_⟩
  simp only [star_trivial]
  have hcl : IsClosed {w : Fin t → ℝ | 0 ≤ dotProduct w (MR.mulVec w)} :=
    isClosed_le continuous_const (by simp only [Matrix.mulVec, dotProduct]; fun_prop)
  refine closure_minimal (Set.range_subset_iff.mpr fun q => ?_) hcl
    ((DenseRange.piMap fun _ : Fin t => Rat.denseRange_cast) v)
  let d : ℕ := ∏ i : Fin t, (q i).den
  let y : Fin t → ℤ := fun i => (q i).num * ((d / (q i).den : ℕ) : ℤ)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Finset.prod_pos fun i _ => (q i).den_pos
  have hq_eq : ∀ i, (q i : ℝ) = (y i : ℝ) / (d : ℝ) := fun i => by
    have hmul : ((q i).den : ℝ) * ((d / (q i).den : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun j => (q j).den) (mem_univ i))
    have hdi : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
    rw [Rat.cast_def, eq_div_iff hdpos.ne', ← hmul]
    simp only [y, Int.cast_mul, Int.cast_natCast]; field_simp [hdi]
  change 0 ≤ dotProduct (fun i => (q i : ℝ)) (MR.mulVec fun i => (q i : ℝ))
  rw [show dotProduct (fun i => (q i : ℝ)) (MR.mulVec fun i => (q i : ℝ)) =
      ((dotProduct y (M.mulVec y) : ℤ) : ℝ) * ((d : ℝ) ^ 2)⁻¹ by
    simp only [hq_eq, MR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring]
  exact mul_nonneg (by exact_mod_cast hnn y) (inv_nonneg.mpr (sq_nonneg _))
private lemma posDef_of_int_quad_pos (S : Matrix (Fin t) (Fin t) ℤ) (hsym : S.IsSymm)
    (hnn : ∀ y : Fin t → ℤ, 0 ≤ dotProduct y (S.mulVec y))
    (hpos : ∀ y : Fin t → ℤ, y ≠ 0 → 0 < dotProduct y (S.mulVec y)) :
    (S.map (Int.cast : ℤ → ℝ)).PosDef := by
  rw [(posSemidef_of_int_quad_nonneg S hsym hnn).posDef_iff_det_ne_zero]; intro hdet
  have hdetZ : S.det = 0 := by exact_mod_cast (show ((S.det : ℤ) : ℝ) = 0 by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) S).trans hdet)
  obtain ⟨y, hy, hSy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetZ
  have hqy := hpos y hy; rw [hSy, dotProduct_zero] at hqy; exact lt_irrefl 0 hqy
/-- Real `PosDef`, `det > 0`, `GL_t(ℤ)` volume invariance, BKK bound `≥ e`, and metric split. -/
theorem periodMetricMat_posDef_and_det_split (G : SemiAbelianBoundaryModel r t gA)
    (hsymm : IsSymmetricPolarized G) (hpos : IsConePositivePeriod G) {q : Fin r → ℝ}
    (hq : ∀ k, 0 < q k ∧ q k < 1) (H_A : Matrix (Fin gA) (Fin gA) ℝ) :
    (G.periodMetricMat q).PosDef ∧ 0 < (G.periodMetricMat q).det ∧
      (∀ U : GL (Fin t) ℤ, ((G.changeTorusBasis U).periodMetricMat q).det =
        (G.periodMetricMat q).det) ∧
      (∀ y : Fin t → ℤ,
        dotProduct (fun i => (y i : ℝ)) ((G.periodMetricMat q).mulVec (fun i => (y i : ℝ))) =
          logInv (G.periodPairing q y (G.charLatticeMap y))) ∧
      (InBkkPolycylinder q → ∀ y : Fin t → ℤ, y ≠ 0 →
        Real.exp 1 ≤ dotProduct (fun i => (y i : ℝ))
            ((G.periodMetricMat q).mulVec (fun i => (y i : ℝ)))) ∧
      (Matrix.fromBlocks H_A 0 0 (G.periodMetricMat q)).det =
        H_A.det * (G.periodMetricMat q).det := by
  have hpd : (G.periodMetricMat q).PosDef := by
    by_cases ht : t = 0
    · subst ht; exact Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨by rw [Matrix.IsHermitian]; ext i; exact Fin.elim0 i,
         fun v hv => (hv (funext fun i => Fin.elim0 i)).elim⟩
    · have hr_ne : (Finset.univ : Finset (Fin r)).Nonempty := by
        obtain ⟨k₀, _⟩ := hpos.2 (Pi.single ⟨0, Nat.pos_of_ne_zero ht⟩ 1) (fun h => by
          have := congrFun h ⟨0, Nat.pos_of_ne_zero ht⟩; simp at this)
        exact ⟨k₀, mem_univ k₀⟩
      let cmin := Finset.univ.inf' hr_ne (fun k => logInv (q k))
      let S : Matrix (Fin t) (Fin t) ℤ := ∑ k : Fin r, G.polarizedPeriodMat k
      have hS_quad : ∀ y, dotProduct y (S.mulVec y) = ∑ k : Fin r, G.polarizedQuadForm k y :=
        fun y => by simpa [S, polarizedQuadForm_eq_dotProduct] using
          dotProduct_sum_smul_mulVec (fun _ : Fin r => (1 : ℤ)) G.polarizedPeriodMat y y
      have hS_pd : (S.map (Int.cast : ℤ → ℝ)).PosDef := posDef_of_int_quad_pos S
        (by rw [Matrix.IsSymm]; ext a b; simp only [S, Matrix.transpose_apply, Matrix.sum_apply]
            exact sum_congr rfl fun k _ => by
              simpa [Matrix.transpose_apply] using congrFun (congrFun (hsymm.2 k).eq a) b)
        (fun y => (hS_quad y).symm ▸ sum_nonneg fun k _ => hpos.1 k y) (fun y hy => by
          rw [hS_quad]; obtain ⟨k₀, hk₀⟩ := hpos.2 y hy
          exact lt_of_lt_of_le hk₀ (single_le_sum (fun k _ => hpos.1 k y) (mem_univ k₀)))
      rw [show G.periodMetricMat q = cmin • S.map (Int.cast : ℤ → ℝ) +
          ∑ k : Fin r, (logInv (q k) - cmin) • (G.polarizedPeriodMat k).map Int.cast by
        ext a b; simp only [periodMetricMat, S, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, mul_sum,
          ← Finset.sum_add_distrib]; exact sum_congr rfl fun k _ => by ring]
      exact (hS_pd.smul ((Finset.lt_inf'_iff hr_ne).mpr fun k _ => by
          rw [logInv_eq_neg_log]; linarith [Real.log_neg (hq k).1 (hq k).2])).add_posSemidef
        (Matrix.posSemidef_sum Finset.univ fun k _ =>
          (posSemidef_of_int_quad_nonneg (G.polarizedPeriodMat k) (hsymm.2 k)
            (fun y => by rw [← polarizedQuadForm_eq_dotProduct]; exact hpos.1 k y)).smul
            (sub_nonneg.mpr (Finset.inf'_le _ (mem_univ k))))
  have hquad : ∀ y : Fin t → ℤ,
      dotProduct (fun i => (y i : ℝ)) ((G.periodMetricMat q).mulVec (fun i => (y i : ℝ))) =
        logInv (G.periodPairing q y (G.charLatticeMap y)) := fun y => by
    unfold periodMetricMat
    rw [dotProduct_sum_smul_mulVec (fun k => logInv (q k))
      (fun k => (G.polarizedPeriodMat k).map Int.cast),
      (periodPairing_logInv_and_contraction G (fun k => (hq k).1)).1 y (G.charLatticeMap y)]
    refine sum_congr rfl fun k _ => ?_; rw [mul_comm]; congr 1
    change _ = ((G.polarizedQuadForm k y : ℤ) : ℝ); rw [polarizedQuadForm_eq_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  exact ⟨hpd, hpd.det_pos, fun U => (changeTorusBasis_invariance G U q).2.2.2.1, hquad,
    fun hbkk y hy => hquad y ▸
      ((periodPairing_logInv_and_contraction G (fun k => (hq k).1)).2.2 hpos hbkk y hy).1,
    Matrix.det_fromBlocks_zero₂₁ H_A 0 (G.periodMetricMat q)⟩
end TorusLieSemiNegativity
/-! ## Section 4: Concrete Ground Witnesses and Sharpness Counterexamples -/
section GroundWitnessesAndSharpness
open SemiAbelianDegeneration (totalDim charLatticeMap polarizedPeriodMat periodValuation
  periodPairing periodMetricMat)
open SemiAbelianBoundaryHom (baseChange)
open ToroidalMaximalCone (stdOrthant)
private lemma fin2_ne_zero {y : Fin 2 → ℤ} (hy : y ≠ 0) : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
  by_contra h; push Not at h
  exact hy (funext fun i => by fin_cases i <;> first | exact h.1 | exact h.2)
/-- Concrete additive degree homomorphism `u ↦ log |u|` on `ℚˣ →* Multiplicative ℝ`. -/
@[expose] def ratAbsLogDeg : ℚˣ →* Multiplicative ℝ where
  toFun u := Multiplicative.ofAdd (Real.log |((u : ℚ) : ℝ)|)
  map_one' := by simp
  map_mul' u v := by
    have hu : |((u : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast u.ne_zero)
    have hv : |((v : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast v.ne_zero)
    simp only [Units.val_mul, Rat.cast_mul, abs_mul, Real.log_mul hu hv, ofAdd_add]
/-- Rank-`1` Tate elliptic curve degeneration `E_q = 𝔾_m / q^ℤ` (`r = 1`, `t = 1`, `gA = 0`). -/
@[expose] def tateEllipticModel : SemiAbelianBoundaryModel 1 1 0 := ⟨stdOrthant 1, 1, fun _ => 1, 0⟩
/-- Complete effective degree-`1` boundary curve datum for `tateEllipticModel`. -/
@[expose] def tateEllipticBoundaryCurve : ToroidalBoundaryCurve 1 := ⟨![1]⟩
/-- Split-torus Raynaud transition cocycle for `tateEllipticModel` (`gA = 0`, `t = 1`). -/
@[expose] def tateEllipticCocycle : RaynaudTransitionCocycle ℚ 1 0 1 := ⟨fun _ => 1, fun _ => 1, 0⟩
/-- **Zero-Binder Ground Witness 1 (Rank-1 Tate Elliptic Degeneration)**. -/
theorem tateElliptic_ground_realization :
    let q0 : Fin 1 → ℝ := fun _ => bkkRadiusThreshold
    let G := tateEllipticModel; let C := tateEllipticBoundaryCurve; let coc := tateEllipticCocycle
    IsSmoothBoundaryCone G ∧ IsSymmetricPolarized G ∧ IsConePositivePeriod G ∧
      G.periodPairing q0 ![1] (G.charLatticeMap ![1]) = bkkRadiusThreshold ∧
      G.periodPairing q0 ![1] (G.charLatticeMap ![1]) < 1 ∧
      (G.pullbackByMonomial G.cone.rayMatrix (stdOrthant 1)).periodPairing
        (boundaryChartCoords G.cone.rayMatrix q0) ![1] ![1] = G.periodPairing q0 ![1] ![1] ∧
      (G.periodMetricMat q0).PosDef ∧ (G.periodMetricMat q0).det = Real.exp 1 ∧
      0 < (G.periodMetricMat q0).det ∧ torusDualLieDeg ratAbsLogDeg coc = 0 ∧
      hodgeDetDeg ratAbsLogDeg coc = 0 ∧ 0 ≤ hodgeDetDeg ratAbsLogDeg coc ∧
      periodValuationDeg G C ![1] = 1 ∧ periodValuationDeg G C ((2 : ℤ) • ![1]) = 4 := by
  intro q0 G C coc
  have hsmooth : IsSmoothBoundaryCone G := ToroidalMaximalCone.isUnimodular_stdOrthant 1
  have hsymm : IsSymmetricPolarized G := ⟨by simp [G, tateEllipticModel], fun _ => by
    rw [Matrix.IsSymm]; ext i j; fin_cases i; fin_cases j
    simp [G, tateEllipticModel, polarizedPeriodMat]⟩
  have hpos : IsConePositivePeriod G := by
    have hq : ∀ (k : Fin 1) (y : Fin 1 → ℤ), G.polarizedQuadForm k y = y 0 * y 0 := fun _ y => by
      rw [polarizedQuadForm_eq_dotProduct]
      simp [G, tateEllipticModel, polarizedPeriodMat, Matrix.mulVec, dotProduct]
    exact ⟨fun k y => by rw [hq]; exact mul_self_nonneg _, fun y hy => ⟨0, by
      rw [hq]; exact mul_self_pos.mpr fun h0 => hy (funext fun i => by fin_cases i; exact h0)⟩⟩
  have hpair : G.periodPairing q0 ![1] (G.charLatticeMap ![1]) = bkkRadiusThreshold := by
    simp [G, q0, tateEllipticModel, periodPairing, periodValuation, charLatticeMap,
      Matrix.mulVec, dotProduct]
  have hpm := periodMetricMat_posDef_and_det_split G hsymm hpos
    (fun _ => ⟨bkkRadiusThreshold_pos, bkkRadiusThreshold_lt_one⟩) 0
  have hsn := semiAbelian_torus_lie_seminegative G hpos C
    (fun k => by fin_cases k; simp [C, tateEllipticBoundaryCurve]) ⟨0⟩ coc ratAbsLogDeg
  have hA0 : abelianHodgeDeg ratAbsLogDeg coc = 0 := by
    simp [abelianHodgeDeg, coc, tateEllipticCocycle, ratAbsLogDeg]
  have hpv1 : periodValuationDeg G C ![1] = 1 := by simp [G, C, tateEllipticModel,
    tateEllipticBoundaryCurve, periodValuationDeg, polarizedQuadForm_eq_dotProduct,
    polarizedPeriodMat, Matrix.mulVec, dotProduct]
  exact ⟨hsmooth, hsymm, hpos, hpair, hpair.symm ▸ bkkRadiusThreshold_lt_one,
    ((smoothBoundaryCone_chart_period_factorization G).2 hsmooth).2.1
      (fun _ => bkkRadiusThreshold_pos) ![1] ![1], hpm.1,
    by rw [Matrix.det_fin_one]; simp [G, q0, tateEllipticModel, periodMetricMat, polarizedPeriodMat,
      logInv_eq_neg_log, bkkRadiusThreshold_eq], hpm.2.1, hsn.2.2.1, hsn.2.2.2.2.2.2.1.trans hA0,
    (hsn.2.2.2.2.2.2.1.trans hA0).ge, hpv1, by
      rw [(periodValuationDeg_quadratic_and_invariant G 1 (stdOrthant 1) C C 1).1 2 ![1], hpv1]
      norm_num⟩
/-- Rank-`2` mixed unitary PEL model `0 → 𝔾_m² → G̃ → E → 0` over `hirzebruchMaximalConeOne`. -/
@[expose] def unitaryRankTwoModel : SemiAbelianBoundaryModel 2 2 1 :=
  ⟨hirzebruchMaximalConeOne, Matrix.of ![![1, 0], ![0, 2]],
    ![Matrix.of ![![2, 0], ![0, 1]], Matrix.of ![![2, 1], ![2, 2]]], Matrix.of ![![1, 1]]⟩
/-- Non-vacuous mixed endomorphism (`gA = 1`, `t = 2`, `F_A = (3)`, `F_ext = [1, 1]`). -/
@[expose] def unitaryRankTwoEndo (R : Type*) [CommRing R] : SemiAbelianBoundaryHom R 2 1 2 1 :=
  ⟨Matrix.of ![![2, 0], ![0, 2]], Matrix.of ![![2, 0], ![0, 2]],
    Matrix.of ![![3]], Matrix.of ![![1, 1]]⟩
/-- Complete effective toroidal boundary curve `C` for `unitaryRankTwoModel`. -/
@[expose] def unitaryRankTwoBoundaryCurve : ToroidalBoundaryCurve 2 := ⟨![1, 1]⟩
/-- Non-trivial shear matrix `U = [[1, 1], [0, 1]] ∈ GL₂(ℤ)` (`det = 1`). -/
@[expose] def unitaryShearGL : GL (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
/-- Raynaud transition cocycle with `T_A = (2)`, `T_T = [[0, 1], [1, 0]]`, `E = [1, -1]`. -/
@[expose] def unitaryRankTwoCocycle : RaynaudTransitionCocycle ℚ 1 1 2 :=
  ⟨fun _ => ⟨Matrix.of ![![(2 : ℚ)]], Matrix.of ![![(1 / 2 : ℚ)]],
    by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply],
    by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]⟩,
   fun _ => ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩,
   fun _ => Matrix.of ![![(1 : ℚ), (-1 : ℚ)]]⟩
private lemma unitaryRankTwoModel_quad_formulas (y : Fin 2 → ℤ) :
    unitaryRankTwoModel.polarizedQuadForm 0 y = 2 * y 0 * y 0 + 2 * y 1 * y 1 ∧
      unitaryRankTwoModel.polarizedQuadForm 1 y =
        2 * y 0 * y 0 + 4 * y 0 * y 1 + 4 * y 1 * y 1 := by
  constructor <;> (
    rw [polarizedQuadForm_eq_dotProduct]
    simp only [unitaryRankTwoModel, polarizedPeriodMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]; ring)
/-- **Zero-Binder Ground Witness 2 (Rank-2 Mixed Unitary PEL Semi-Abelian Degeneration)**
(`gA = 1`, `t = 2`, `F_ext = [1, 1] ≠ 0`, `det Y_T = 20 e²`, `hodgeDetDeg = log 2 > 0`). -/
theorem unitaryRankTwo_ground_realization :
    let q0 : Fin 2 → ℝ := fun _ => bkkRadiusThreshold
    let G := unitaryRankTwoModel; let C := unitaryRankTwoBoundaryCurve
    let fQ := unitaryRankTwoEndo ℚ; let fZ := unitaryRankTwoEndo ℤ; let coc := unitaryRankTwoCocycle
    let Gblow := G.pullbackByMonomial hirzebruchConeOne hirzebruchMaximalConeTwo
    IsSmoothBoundaryCone G ∧ G.polarization.det = 2 ∧ IsSymmetricPolarized G ∧
      IsConePositivePeriod G ∧
      (G.pullbackByMonomial G.cone.rayMatrix (stdOrthant 2)).periodPairing
        (boundaryChartCoords G.cone.rayMatrix q0) ![1, 0] ![0, 1] =
        G.periodPairing q0 ![1, 0] ![0, 1] ∧
      (G.periodMetricMat q0).PosDef ∧ (G.periodMetricMat q0).det = 20 * Real.exp 1 ^ 2 ∧
      0 < (G.periodMetricMat q0).det ∧
      ((G.changeTorusBasis unitaryShearGL).periodMetricMat q0).det = 20 * Real.exp 1 ^ 2 ∧
      PreservesFGLattice ℤ ℚ fQ ∧
      (∃! g : SemiAbelianBoundaryHom ℤ 2 1 2 1, g.baseChange (algebraMap ℤ ℚ) = fQ) ∧
      fZ.baseChange (algebraMap ℤ ℚ) = fQ ∧ IsSemiAbelianBoundaryHom ℤ G G fZ ∧
      fZ.raynaudExtBlock ≠ 0 ∧ fZ.cotangentMatrix.det = 12 ∧
      torusDualLieDeg ratAbsLogDeg coc = 0 ∧ hodgeDetDeg ratAbsLogDeg coc = Real.log 2 ∧
      0 < hodgeDetDeg ratAbsLogDeg coc ∧ hodgeDualLieSlope G ratAbsLogDeg coc = Real.log 2 / 3 ∧
      hodgeDualLieSlope G ratAbsLogDeg coc < abelianDualLieSlope ratAbsLogDeg coc ∧
      periodValuationDeg G C ![1, 0] = 4 ∧ periodValuationDeg G C ![0, 1] = 6 ∧
      periodValuationDeg G C ((2 : ℤ) • ![1, 0]) = 16 ∧
      periodValuationDeg (G.changeTorusBasis unitaryShearGL) C
        (unitaryShearGL⁻¹.val.mulVec ![0, 1]) = 6 ∧
      IsConePositivePeriod Gblow ∧
      periodValuationDeg Gblow C ![1, 0] =
        periodValuationDeg G (C.pushforward hirzebruchConeOne) ![1, 0] := by
  intro q0 G C fQ fZ coc Gblow
  have hsmooth : IsSmoothBoundaryCone G := isUnimodular_hirzebruchMaximalConeOne
  have hsymm : IsSymmetricPolarized G := ⟨by simp [G, unitaryRankTwoModel, Matrix.det_fin_two],
    fun k => by rw [Matrix.IsSymm]; fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, unitaryRankTwoModel, polarizedPeriodMat, Matrix.mul_apply, Fin.sum_univ_two])⟩
  have hpos : IsConePositivePeriod G := ⟨fun k y => by
    have ⟨h0, h1⟩ := unitaryRankTwoModel_quad_formulas y
    fin_cases k
    · change 0 ≤ unitaryRankTwoModel.polarizedQuadForm 0 y
      rw [h0]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    · change 0 ≤ unitaryRankTwoModel.polarizedQuadForm 1 y
      rw [h1]; nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 1)], fun y hy => ⟨0, by
    dsimp only [G]; rw [(unitaryRankTwoModel_quad_formulas y).1]
    rcases fin2_ne_zero hy with h | h <;>
      nlinarith [mul_self_pos.mpr h, mul_self_nonneg (y 0), mul_self_nonneg (y 1)]⟩⟩
  have hlog_bkk : logInv bkkRadiusThreshold = Real.exp 1 := by
    rw [logInv_eq_neg_log, bkkRadiusThreshold_eq, Real.log_exp, neg_neg]
  have hpm := periodMetricMat_posDef_and_det_split G hsymm hpos
    (fun _ => ⟨bkkRadiusThreshold_pos, bkkRadiusThreshold_lt_one⟩) 1
  have hmetric_det : (G.periodMetricMat q0).det = 20 * Real.exp 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    have hE : G.periodMetricMat q0 0 0 = 4 * Real.exp 1 ∧ G.periodMetricMat q0 0 1 = 2 * Real.exp 1
        ∧ G.periodMetricMat q0 1 0 = 2 * Real.exp 1 ∧ G.periodMetricMat q0 1 1 = 6 * Real.exp 1 :=
      by refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [G, q0, unitaryRankTwoModel, periodMetricMat,
        polarizedPeriodMat, Fin.sum_univ_two, Matrix.mul_apply, hlog_bkk]; ring)
    rw [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]; ring
  have hfQ_hom : IsSemiAbelianBoundaryHom ℚ G G fQ :=
    ⟨fun k => by fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, fQ, unitaryRankTwoModel, unitaryRankTwoEndo, Matrix.mul_apply, Fin.sum_univ_two]),
     by ext i j; fin_cases i; fin_cases j <;> (simp [G, fQ, unitaryRankTwoModel, unitaryRankTwoEndo,
       Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num)⟩
  have hfQ_lat : PreservesFGLattice ℤ ℚ fQ := by
    let N : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ), (1 / 2 : ℚ)}
    refine (preservesFGLattice_implies_integral ℤ ℚ fQ).2 G G hfQ_hom.2
      ⟨N, ne_bot_of_one_mem (Submodule.subset_span (by simp)), Submodule.fg_span (Set.toFinite _),
        fun v hv i => by
          fin_cases i; change (fQ.abelianCotangent.mulVec v) 0 ∈ N
          rw [show (fQ.abelianCotangent.mulVec v) 0 = (3 : ℤ) • v 0 by
            simp [fQ, unitaryRankTwoEndo, Matrix.mulVec, dotProduct, zsmul_eq_mul]]
          exact N.smul_mem 3 (hv 0)⟩
  have hext := semiAbelian_hom_extension ℤ ℚ G G fQ hfQ_hom hfQ_lat
  have hfZ_bc : fZ.baseChange (algebraMap ℤ ℚ) = fQ := (SemiAbelianBoundaryHom.ext_iff _ _).mpr
    ⟨rfl, rfl, by ext i j; fin_cases i; fin_cases j; simp [fZ, fQ, unitaryRankTwoEndo, baseChange],
      by ext i j; fin_cases i; fin_cases j <;> simp [fZ, fQ, unitaryRankTwoEndo, baseChange]⟩
  have hsn := semiAbelian_torus_lie_seminegative G hpos C
    (fun k => by fin_cases k <;> simp [C, unitaryRankTwoBoundaryCurve]) ⟨0⟩ coc ratAbsLogDeg
  have hAlog : abelianHodgeDeg ratAbsLogDeg coc = Real.log 2 := by
    simp [abelianHodgeDeg, ratAbsLogDeg, coc, unitaryRankTwoCocycle, Matrix.GeneralLinearGroup.det]
  have hhlog : hodgeDetDeg ratAbsLogDeg coc = Real.log 2 := by rw [hsn.2.2.2.2.2.2.1, hAlog]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpv : periodValuationDeg G C ![1, 0] = 4 ∧ periodValuationDeg G C ![0, 1] = 6 := by
    constructor <;> (
      unfold periodValuationDeg; rw [Fin.sum_univ_two]; dsimp only [G]
      rw [(unitaryRankTwoModel_quad_formulas _).1, (unitaryRankTwoModel_quad_formulas _).2]
      simp [C, unitaryRankTwoBoundaryCurve]; norm_num)
  have hqinv := periodValuationDeg_quadratic_and_invariant G hirzebruchConeOne
    hirzebruchMaximalConeTwo C C unitaryShearGL
  exact ⟨hsmooth, by simp [G, unitaryRankTwoModel, Matrix.det_fin_two], hsymm, hpos,
    ((smoothBoundaryCone_chart_period_factorization G).2 hsmooth).2.1
      (fun _ => bkkRadiusThreshold_pos) ![1, 0] ![0, 1],
    hpm.1, hmetric_det, hpm.2.1, by rw [hpm.2.2.1 unitaryShearGL, hmetric_det],
    hfQ_lat, hext.1, hfZ_bc, (hext.1.unique hfZ_bc hext.2.1) ▸ hext.2.2.1,
    fun h => by have h0 := congrFun (congrFun h 0) 0; simp [fZ, unitaryRankTwoEndo] at h0,
    by rw [SemiAbelianBoundaryHom.det_cotangentMatrix,
      show fZ.abelianCotangent.det = 3 by simp [fZ, unitaryRankTwoEndo],
      show (fZ.charPullback.map (Int.cast : ℤ → ℤ)).det = 4 by
        simp [fZ, unitaryRankTwoEndo, Matrix.det_fin_two]]; norm_num,
    hsn.2.2.1, hhlog, hhlog.symm ▸ hlog2_pos,
    by unfold hodgeDualLieSlope totalDim; rw [hhlog]; norm_num,
    (hsn.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (hAlog.symm ▸ hlog2_pos.le)).2
      (by norm_num) (hAlog.symm ▸ hlog2_pos),
    hpv.1, hpv.2, by rw [hqinv.1 2 ![1, 0], hpv.1]; norm_num, by rw [hqinv.2.2.2.1 ![0, 1], hpv.2],
    (pullbackByMonomial_period_and_positivity G hirzebruchConeOne
      hirzebruchMaximalConeTwo).2.2.2 hpos isDominantBoundaryMatrix_hirzebruchConeOne,
    hqinv.2.2.2.2.1 ![1, 0]⟩
/-! ### Sharpness Counterexamples: Non-Normality, Raynaud Coupling, Positivity, Unimodularity -/
/-- Coordinate subring `ℚ[X², X³] = {p ∈ ℚ[X] | p.coeff 1 = 0}` of the cuspidal cubic `y² = x³`. -/
@[expose] def cuspCurveSubring : Subring ℚ[X] where
  carrier := {p : ℚ[X] | p.coeff 1 = 0}
  mul_mem' {p q} hp hq := by
    change (p * q).coeff 1 = 0; rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [Set.mem_ofPred_eq.mp hp, Set.mem_ofPred_eq.mp hq]
  one_mem' := by change (1 : ℚ[X]).coeff 1 = 0; simp [Polynomial.coeff_one]
  add_mem' {p q} hp hq := by
    change (p + q).coeff 1 = 0; simp [Set.mem_ofPred_eq.mp hp, Set.mem_ofPred_eq.mp hq]
  zero_mem' := by change (0 : ℚ[X]).coeff 1 = 0; simp
  neg_mem' {p} hp := by change (-p).coeff 1 = 0; simp [Set.mem_ofPred_eq.mp hp]
/-- Non-normal cuspidal curve base ring `CuspCurveRing ≅ ℚ[X², X³]`. -/
abbrev CuspCurveRing : Type := ↥cuspCurveSubring
/-- The element `X² ∈ CuspCurveRing`. -/
@[expose] def cuspX2 : CuspCurveRing := ⟨Polynomial.X ^ 2, by change (_ : ℚ[X]).coeff 1 = 0; simp⟩
/-- The element `X³ ∈ CuspCurveRing`. -/
@[expose] def cuspX3 : CuspCurveRing := ⟨Polynomial.X ^ 3, by change (_ : ℚ[X]).coeff 1 = 0; simp⟩
/-- The integral element `t = X³ / X² ∈ Frac(CuspCurveRing)` satisfying `t² = X²`. -/
@[expose] def cuspLiftElem : FractionRing CuspCurveRing :=
  algebraMap CuspCurveRing (FractionRing CuspCurveRing) cuspX3 /
    algebraMap CuspCurveRing (FractionRing CuspCurveRing) cuspX2
/-- Simple mixed model (`r = 1`, `t = 1`, `gA = 1`, `c = 0`) over `CuspCurveRing`. -/
@[expose] def cuspBaseModel : SemiAbelianBoundaryModel 1 1 1 := ⟨stdOrthant 1, 1, fun _ => 1, 0⟩
/-- Open-locus endomorphism over `Frac(CuspCurveRing)` with `F_A = (X³ / X²)`. -/
@[expose] def cuspNonExtendableHom : SemiAbelianBoundaryHom (FractionRing CuspCurveRing) 1 1 1 1 :=
  ⟨0, 0, Matrix.of ![![cuspLiftElem]], 0⟩
/-- **Sharpness 1 (Failure of Extension Without Normality)** on `CuspCurveRing ≅ ℚ[X², X³]`. -/
theorem cuspCurve_not_normal_and_extension_fails :
    let K := FractionRing CuspCurveRing
    IsIntegral CuspCurveRing cuspLiftElem ∧ (¬ ∃ r : CuspCurveRing, algebraMap _ K r = cuspLiftElem)
      ∧ ¬ IsIntegrallyClosed CuspCurveRing ∧
      IsSemiAbelianBoundaryHom K cuspBaseModel cuspBaseModel cuspNonExtendableHom ∧
      PreservesFGLattice CuspCurveRing K cuspNonExtendableHom ∧
      ¬ ∃ f : SemiAbelianBoundaryHom CuspCurveRing 1 1 1 1,
        f.baseChange (algebraMap CuspCurveRing K) = cuspNonExtendableHom := by
  intro K; let φ := algebraMap CuspCurveRing K
  have hφX2_ne : φ cuspX2 ≠ 0 := fun h => by
    have h0 := IsFractionRing.injective CuspCurveRing K (h.trans (map_zero φ).symm)
    have hv := congrArg (fun p : CuspCurveRing => p.1.coeff 2) h0; simp [cuspX2] at hv
  have hsq : cuspLiftElem ^ 2 = φ cuspX2 := by
    have hX3_sq : cuspX3 * cuspX3 = cuspX2 * (cuspX2 * cuspX2) := Subtype.ext (by
      change (Polynomial.X ^ 3 : ℚ[X]) * Polynomial.X ^ 3 =
        Polynomial.X ^ 2 * (Polynomial.X ^ 2 * Polynomial.X ^ 2); ring)
    unfold cuspLiftElem; rw [div_pow, sq, sq, ← map_mul, hX3_sq, map_mul, map_mul,
      mul_div_cancel_right₀ _ (mul_ne_zero hφX2_ne hφX2_ne)]
  have hint_t : IsIntegral CuspCurveRing cuspLiftElem :=
    ⟨Polynomial.X ^ 2 - Polynomial.C cuspX2, Polynomial.monic_X_pow_sub_C cuspX2 (by norm_num), by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr hsq⟩
  have hnot_mem : ¬ ∃ r : CuspCurveRing, φ r = cuspLiftElem := fun ⟨r, hr⟩ => by
    have hpoly : r.1 * (Polynomial.X ^ 2 : ℚ[X]) = Polynomial.X ^ 3 := congrArg Subtype.val
      (IsFractionRing.injective CuspCurveRing K
        (by rw [map_mul, hr, cuspLiftElem, div_mul_cancel₀ _ hφX2_ne] : φ (r * cuspX2) = φ cuspX3))
    have h3 : (r.1 * (Polynomial.X ^ 2 : ℚ[X])).coeff 3 = 1 := by rw [hpoly]; simp
    rw [Polynomial.coeff_mul_X_pow] at h3; have hr1 : r.1.coeff 1 = 0 := r.2; linarith
  have hhomK : IsSemiAbelianBoundaryHom K cuspBaseModel cuspBaseModel cuspNonExtendableHom :=
    ⟨fun _ => by simp [cuspNonExtendableHom], by
      unfold IsCompatibleRaynaud cuspBaseModel cuspNonExtendableHom; ext i j; simp⟩
  have hlatK : PreservesFGLattice CuspCurveRing K cuspNonExtendableHom := by
    let N : Submodule CuspCurveRing K := Submodule.span CuspCurveRing {(1 : K), cuspLiftElem}
    have h1N : (1 : K) ∈ N := Submodule.subset_span (by simp)
    refine (preservesFGLattice_implies_integral CuspCurveRing K cuspNonExtendableHom).2
      cuspBaseModel cuspBaseModel hhomK.2
      ⟨N, ne_bot_of_one_mem h1N, Submodule.fg_span (Set.toFinite _), fun v hv i => by
        fin_cases i; dsimp only
        simpa [cuspNonExtendableHom, Matrix.mulVec, dotProduct] using
          Submodule.span_induction (p := fun z _ => cuspLiftElem * z ∈ N)
            (fun x hx => by
              rcases hx with rfl | rfl
              · simpa using Submodule.subset_span (R := CuspCurveRing) (by simp : cuspLiftElem ∈ _)
              · rw [show cuspLiftElem * cuspLiftElem = cuspX2 • (1 : K) by
                  rw [← sq, hsq, Algebra.smul_def, mul_one]]; exact N.smul_mem cuspX2 h1N)
            (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact N.add_mem ha hb)
            (fun r _ _ ha => by
              rw [Algebra.smul_def, ← mul_assoc, mul_comm cuspLiftElem _, mul_assoc,
                ← Algebra.smul_def]; exact N.smul_mem r ha) (hv 0)⟩
  exact ⟨hint_t, hnot_mem, fun _ => hnot_mem ((IsIntegrallyClosed.isIntegral_iff
      (R := CuspCurveRing) (K := K)).mp hint_t), hhomK, hlatK, fun ⟨f, hf⟩ =>
    hnot_mem ⟨f.abelianCotangent 0 0, by
      simpa [baseChange, cuspNonExtendableHom] using
        congrFun (congrFun ((SemiAbelianBoundaryHom.ext_iff _ _).mp hf).2.2.1 0) 0⟩⟩
/-- Candidate open-locus map over `ℚ` on `unitaryRankTwoModel` with `F_ext = [1/2, 0]`. -/
@[expose] def unconstrainedExtHom : SemiAbelianBoundaryHom ℚ 2 1 2 1 :=
  ⟨Matrix.of ![![2, 0], ![0, 2]], Matrix.of ![![2, 0], ![0, 2]],
    Matrix.of ![![3]], Matrix.of ![![(1 / 2 : ℚ), 0]]⟩
/-- Indefinite rank-`2` period model (`B₀ = diag(1, -1)`, `φ = I₂`) failing cone positivity. -/
@[expose] def indefinitePeriodModel : SemiAbelianBoundaryModel 1 2 1 :=
  ⟨stdOrthant 1, 1, fun _ => Matrix.of ![![1, 0], ![0, -1]], 0⟩
/-- Singular `A₁`-cone boundary model (`det = 2`) with `B₀ = diag(1, 0)`, `B₁ = diag(0, 1)`. -/
@[expose] def a1SingularConeModel : SemiAbelianBoundaryModel 2 2 1 :=
  ⟨⟨a1SingularCone⟩, 1, ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]]], 0⟩
/-- **Sharpness 2–4**: refutes `F_ext = [1/2, 0]`, indefinite periods, and singular `A₁` cone. -/
theorem semiAbelian_sharpness_ground_counterexamples :
    let q0 : Fin 1 → ℝ := fun _ => bkkRadiusThreshold; let C := tateEllipticBoundaryCurve
    let I := indefinitePeriodModel; let M := a1SingularConeModel
    IsCompatiblePeriod unitaryRankTwoModel unitaryRankTwoModel unconstrainedExtHom ∧
      ¬ IsCompatibleRaynaud ℚ unitaryRankTwoModel unitaryRankTwoModel unconstrainedExtHom ∧
      ¬ IsSemiAbelianBoundaryHom ℚ unitaryRankTwoModel unitaryRankTwoModel unconstrainedExtHom ∧
      ¬ PreservesFGLattice ℤ ℚ unconstrainedExtHom ∧ ¬ IsConePositivePeriod I ∧
      I.periodPairing q0 ![0, 1] (I.charLatticeMap ![0, 1]) = Real.exp (Real.exp 1) ∧
      1 < I.periodPairing q0 ![0, 1] (I.charLatticeMap ![0, 1]) ∧
      periodValuationDeg I C ![0, 1] = -1 ∧ ¬ (I.periodMetricMat q0).PosDef ∧
      IsSymmetricPolarized M ∧ IsConePositivePeriod M ∧ ¬ IsSmoothBoundaryCone M ∧
      (¬ ∃ c : Fin 2 → ℤ,
        M.cone.rayMatrix.mulVec c = fun k => M.periodValuation k ![0, 1] ![0, 1]) ∧
      (¬ ∃ D : Matrix (Fin 2) (Fin 2) ℤ, ∀ (z : Fin 2 → ℝ), (∀ k, 0 < z k) → ∀ y x : Fin 2 → ℤ,
        (M.pullbackByMonomial a1SingularCone (stdOrthant 2)).periodPairing
          (torusMonomialMap D z) y x = M.periodPairing z y x) := by
  intro q0 C I M
  have hun_not_ray : ¬ IsCompatibleRaynaud ℚ unitaryRankTwoModel unitaryRankTwoModel
      unconstrainedExtHom := fun h => by
    have h00 := congrFun (congrFun h 0) 0
    simp [unitaryRankTwoModel, unconstrainedExtHom, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] at h00; norm_num at h00
  have hind_q : I.polarizedQuadForm 0 ![0, 1] = -1 := by
    rw [polarizedQuadForm_eq_dotProduct]
    simp [I, indefinitePeriodModel, polarizedPeriodMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hind_pair : I.periodPairing q0 ![0, 1] (I.charLatticeMap ![0, 1]) = Real.exp (Real.exp 1) :=
    by unfold periodPairing; rw [Fin.prod_univ_one]
       change bkkRadiusThreshold ^ (I.polarizedQuadForm 0 ![0, 1]) = _
       rw [hind_q, zpow_neg_one, bkkRadiusThreshold_eq, ← Real.exp_neg, neg_neg]
  have ha1_quad : ∀ y : Fin 2 → ℤ, M.polarizedQuadForm 0 y = y 0 * y 0 ∧
      M.polarizedQuadForm 1 y = y 1 * y 1 := fun y => by
    constructor <;> (rw [polarizedQuadForm_eq_dotProduct]; simp [M, a1SingularConeModel,
      polarizedPeriodMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have ha1_symm : IsSymmetricPolarized M := ⟨by simp [M, a1SingularConeModel], fun k => by
    fin_cases k <;> (rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, a1SingularConeModel, polarizedPeriodMat])⟩
  have ha1_pos : IsConePositivePeriod M := ⟨fun k y => by
    fin_cases k <;> first
    | (change 0 ≤ M.polarizedQuadForm 0 y; rw [(ha1_quad y).1]; exact mul_self_nonneg _)
    | (change 0 ≤ M.polarizedQuadForm 1 y; rw [(ha1_quad y).2]; exact mul_self_nonneg _),
    fun y hy => by
      rcases fin2_ne_zero hy with h | h
      · exact ⟨0, by rw [(ha1_quad y).1]; exact mul_self_pos.mpr h⟩
      · exact ⟨1, by rw [(ha1_quad y).2]; exact mul_self_pos.mpr h⟩⟩
  have ha1_no_D : ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℤ, ∀ (z : Fin 2 → ℝ), (∀ k, 0 < z k) →
      ∀ y x : Fin 2 → ℤ, (M.pullbackByMonomial a1SingularCone (stdOrthant 2)).periodPairing
        (torusMonomialMap D z) y x = M.periodPairing z y x := by
    rintro ⟨D, hD⟩
    have hDU_eq : ∀ (z : Fin 2 → ℝ), (∀ k, 0 < z k) → ∀ j : Fin 2,
        torusMonomialMap (D * a1SingularCone) z j = z j := fun z hz j => by
      have hj := hD z hz (Pi.single j 1) (Pi.single j 1)
      rw [(pullbackByMonomial_period_and_positivity M a1SingularCone (stdOrthant 2)).2.1
        (torusMonomialMap_pos D hz), torusMonomialMap_comp D a1SingularCone hz] at hj
      fin_cases j <;> simpa [M, a1SingularConeModel, periodPairing, periodValuation, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.prod_univ_two] using hj
    have hDU1 : D * a1SingularCone = 1 := by
      let v : Fin 2 → Fin 2 → ℝ := ![ ![2, 1], ![1, 2] ]
      have hv : ∀ a k, 0 < v a k := fun a k => by fin_cases a <;> fin_cases k <;> norm_num [v]
      have hInt : ∀ (x y : ℤ), (x : ℝ) * Real.log 2 = (y : ℝ) * Real.log 2 → x = y := fun x y h =>
        by exact_mod_cast mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' h
      ext a b; have hl := congrArg Real.log (hDU_eq (v a) (hv a) b)
      rw [log_torusMonomialMap (D * a1SingularCone) (hv a), Fin.sum_univ_two] at hl
      fin_cases a <;> fin_cases b <;> (
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.log_one, mul_zero, add_zero, zero_add, Fin.mk_zero, Fin.mk_one] at hl ⊢
        exact hInt _ _ (by rw [hl]; simp))
    have hdet : D.det * a1SingularCone.det = 1 := by rw [← Matrix.det_mul, hDU1, Matrix.det_one]
    rw [det_a1SingularCone] at hdet; omega
  exact ⟨fun k => by fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [unitaryRankTwoModel, unconstrainedExtHom, Matrix.mul_apply, Fin.sum_univ_two]),
    hun_not_ray, fun h => hun_not_ray h.2, fun hlat => by
      obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp (by
        simpa [unconstrainedExtHom] using
          ((preservesFGLattice_implies_integral ℤ ℚ unconstrainedExtHom).1 hlat).2 0 0 :
          IsIntegral ℤ (1 / 2 : ℚ))
      have h2Z : 2 * m = 1 := by exact_mod_cast (show (2 : ℚ) * (m : ℚ) = 1 by
        rw [show (m : ℚ) = 1 / 2 by simpa using hm]; norm_num)
      omega,
    fun h => by have h0 := h.1 0 ![0, 1]; omega,
    hind_pair, by rw [hind_pair]; exact Real.one_lt_exp_iff.mpr (Real.exp_pos 1),
    by unfold periodValuationDeg; rw [Fin.sum_univ_one, hind_q]
       simp [C, tateEllipticBoundaryCurve],
    fun hpd => by
      have hpos_v := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := ![(0 : ℝ), 1])
        (fun h => by have := congrFun h 1; simp at this)
      rw [show dotProduct (star ![(0 : ℝ), 1]) ((I.periodMetricMat q0).mulVec ![(0 : ℝ), 1]) =
          -Real.exp 1 by simp [I, indefinitePeriodModel, q0, periodMetricMat, polarizedPeriodMat,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, logInv_eq_neg_log,
            bkkRadiusThreshold_eq]] at hpos_v
      linarith [Real.exp_pos 1],
    ha1_symm, ha1_pos, not_isUnimodularCone_a1SingularCone,
    by rw [show (fun k => M.periodValuation k ![0, 1] ![0, 1]) = ![0, 1] by
         ext k; fin_cases k <;> simp [M, a1SingularConeModel, periodValuation,
           Matrix.mulVec, dotProduct, Fin.sum_univ_two]]; exact a1SingularCone_misses_basis_vec,
    ha1_no_D⟩
end GroundWitnessesAndSharpness
end PaperLib.UnitaryPEL.SpecialDivisor
