module

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Laurent Moment Functionals, Conjugate Inversion, and the Szegő Bijection

This module develops formal Laurent moment functionals, Christoffel shifts, complex and unit-circle
evaluation of Laurent polynomials, the conjugate-inversion involution `sharp` (`p ↦ p♯`), Hermitian
and inversion-symmetric Laurent functionals, and both the algebraic moment-functional and
measure-theoretic Szegő bijections between `[-2, 2] ⊆ ℝ` and conjugation-invariant finite Borel
measures on `Circle` under standard Lean axioms.

## Main declarations

* Laurent moment functionals, shifts, and complex evaluation (`LaurentPolynomial`):
  `momentFunctional`, `eq_momentFunctional`, `linearMap_ext_T`, `shiftFunctional`,
  `evalComplex`, `evalComplex_mul`, `evalComplex_invert`, `evalComplex_toLaurent`,
  `evalComplex_eval₂_T_add_T_neg`.
* Conjugate inversion, Hermitian functionals, and circle Laurent functionals:
  `sharp`, `evalComplex_sharp`, `evalComplex_sharp_circle`, `T_mul_sharp_toLaurent`,
  `sharpFunctional`, `sharpFunctional_shiftFunctional`, `IsHermitianFunctional`,
  `isHermitianFunctional_iff_sharpFunctional_eq`, `MeasureTheory.circleLaurentFunctional`,
  `MeasureTheory.integrable_evalComplex_circle`,
  `MeasureTheory.circleLaurentFunctional_eq_integral`,
  `MeasureTheory.circleLaurentFunctional_toLaurent_mul_sharp`.
* Algebraic & measure-theoretic Szegő bijections (`LaurentPolynomial`, `MeasureTheory`):
  `IsSymmetricFunctional`, `eval₂_T_add_T_neg_injective`, `coeff_top_of_eval₂_T_add_T_neg`,
  `existsUnique_eval₂_T_add_T_neg_of_isSymmetric`, `szegoInvFunctional`, `szegoFunctional`,
  `szegoFunctionalEquiv`, `MeasureTheory.IsConjInvariantCircleMeasure`,
  `MeasureTheory.szegoInvMeasure`, `MeasureTheory.circleLiftPos`, `MeasureTheory.circleLiftNeg`,
  `MeasureTheory.szegoMeasure`, `MeasureTheory.szegoInvMeasure_szegoMeasure`,
  `MeasureTheory.momentFunctional_szegoInvMeasure`,
  `MeasureTheory.circleLaurentFunctional_szegoMeasure`,
  `MeasureTheory.szegoMeasure_szegoInvMeasure`.
* Witnesses: `LaurentPolynomial.exists_not_evalComplex_mul_at_zero`,
  `MeasureTheory.szegoMeasure_dirac_zero`, `MeasureTheory.szegoMeasure_dirac_two`,
  `MeasureTheory.szegoMeasure_dirac_zero_ne_dirac_two`,
  `MeasureTheory.not_isConjInvariantCircleMeasure_dirac_circleLiftPos_zero`,
  `MeasureTheory.szegoMeasure_szegoInvMeasure_dirac_circleLiftPos_zero_ne`,
  `MeasureTheory.szegoInvMeasure_szegoMeasure_dirac_three_ne`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset LaurentPolynomial MeasureTheory
open scoped ComplexConjugate ENNReal Polynomial

namespace LaurentPolynomial

/-! ### 1. Laurent Moment Functionals, Christoffel Shifts, and Complex Evaluation -/

section MomentAndShift
variable {R : Type*} [CommSemiring R]

/-- The `R`-linear moment functional on `R[T;T⁻¹]` associated with `c : ℤ → R`, uniquely
determined by `momentFunctional c (T (-k)) = c k` (i.e. `momentFunctional c (T k) = c (-k)`). -/
def momentFunctional (c : ℤ → R) : R[T;T⁻¹] →ₗ[R] R :=
  Finsupp.lsum R (fun k : ℤ ↦ LinearMap.mulRight R (c (-k))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem momentFunctional_def (c : ℤ → R) :
    momentFunctional c = Finsupp.lsum R (fun k : ℤ ↦ LinearMap.mulRight R (c (-k))) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := by rfl

theorem momentFunctional_apply (c : ℤ → R) (p : R[T;T⁻¹]) :
    momentFunctional c p = ∑ k ∈ p.coeff.support, p.coeff k * c (-k) := by rfl

@[simp, grind =] theorem momentFunctional_T (c : ℤ → R) (k : ℤ) :
    momentFunctional c (T k) = c (-k) := by
  rw [momentFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, T, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.mulRight_apply, one_mul]

@[grind =] theorem momentFunctional_T_neg (c : ℤ → R) (k : ℤ) :
    momentFunctional c (T (-k)) = c k := by rw [momentFunctional_T, neg_neg]

@[simp, grind =] theorem momentFunctional_C_mul_T (c : ℤ → R) (r : R) (k : ℤ) :
    momentFunctional c (C r * T k) = r * c (-k) := by
  rw [← smul_eq_C_mul, map_smul, momentFunctional_T, smul_eq_mul]

@[simp, grind =] theorem momentFunctional_C (c : ℤ → R) (r : R) :
    momentFunctional c (C r) = r * c 0 := by simpa using momentFunctional_C_mul_T c r 0

@[simp, grind =] theorem momentFunctional_one (c : ℤ → R) :
    momentFunctional c 1 = c 0 := by simpa using momentFunctional_T c 0

/-- Every `R`-linear functional `L : R[T;T⁻¹] →ₗ[R] R` is the Laurent moment functional of its
trigonometric moment sequence `k ↦ L (T (-k))`. -/
theorem eq_momentFunctional (L : R[T;T⁻¹] →ₗ[R] R) :
    L = momentFunctional (fun k ↦ L (T (-k))) := by
  apply DFunLike.ext; intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T k r => rw [momentFunctional_C_mul_T, neg_neg, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Pointwise form of `LaurentPolynomial.eq_momentFunctional`. -/
theorem apply_eq_momentFunctional (L : R[T;T⁻¹] →ₗ[R] R) (p : R[T;T⁻¹]) :
    L p = momentFunctional (fun k ↦ L (T (-k))) p := DFunLike.congr_fun (eq_momentFunctional L) p

/-- Two `R`-linear functionals on `R[T;T⁻¹]` coincide if and only if they agree on all `T k`. -/
theorem linearMap_ext_T {L₁ L₂ : R[T;T⁻¹] →ₗ[R] R} :
    L₁ = L₂ ↔ ∀ k : ℤ, L₁ (T k) = L₂ (T k) :=
  ⟨fun h k ↦ DFunLike.congr_fun h (T k), fun h ↦ by
    rw [eq_momentFunctional L₁, eq_momentFunctional L₂]; congr 1; ext k; exact h (-k)⟩

/-- The Christoffel shift of `L : R[T;T⁻¹] →ₗ[R] R` by `s : ℤ`, sending `p ↦ L (T s * p)`. -/
def shiftFunctional (s : ℤ) (L : R[T;T⁻¹] →ₗ[R] R) : R[T;T⁻¹] →ₗ[R] R :=
  L ∘ₗ LinearMap.mulLeft R (T s)

theorem shiftFunctional_def (s : ℤ) (L : R[T;T⁻¹] →ₗ[R] R) :
    shiftFunctional s L = L ∘ₗ LinearMap.mulLeft R (T s) := by rfl

@[simp, grind =] theorem shiftFunctional_apply (s : ℤ) (L : R[T;T⁻¹] →ₗ[R] R) (p : R[T;T⁻¹]) :
    shiftFunctional s L p = L (T s * p) := by rfl

@[simp] theorem shiftFunctional_zero (L : R[T;T⁻¹] →ₗ[R] R) :
    shiftFunctional 0 L = L := by apply DFunLike.ext; intro p; simp

/-- Iterated Christoffel shifts add exponents:
`shiftFunctional (s + t) L = shiftFunctional s (shiftFunctional t L)`. -/
theorem shiftFunctional_add (s t : ℤ) (L : R[T;T⁻¹] →ₗ[R] R) :
    shiftFunctional (s + t) L = shiftFunctional s (shiftFunctional t L) := by
  apply DFunLike.ext; intro p; simp only [shiftFunctional_apply, ← mul_assoc, ← T_add, add_comm]

end MomentAndShift

section EvalComplex
/-- Evaluation of `p : ℂ[T;T⁻¹]` at `z : ℂ`, defined by `∑ k ∈ p.coeff.support, p.coeff k * z ^ k`.
-/
def evalComplex (p : ℂ[T;T⁻¹]) (z : ℂ) : ℂ := p.coeff.sum fun k a ↦ a * z ^ k

theorem evalComplex_def (p : ℂ[T;T⁻¹]) (z : ℂ) :
    p.evalComplex z = p.coeff.sum fun k a ↦ a * z ^ k := by rfl

theorem evalComplex_eq_sum_support (p : ℂ[T;T⁻¹]) (z : ℂ) :
    p.evalComplex z = ∑ k ∈ p.coeff.support, p.coeff k * z ^ k := by rfl

@[simp, grind =] theorem evalComplex_zero (z : ℂ) : (0 : ℂ[T;T⁻¹]).evalComplex z = 0 := by
  simp [evalComplex_def]

@[simp, grind =] theorem evalComplex_C_mul_T (c : ℂ) (k : ℤ) (z : ℂ) :
    (C c * T k).evalComplex z = c * z ^ k := by
  rw [evalComplex_def, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =] theorem evalComplex_T (k : ℤ) (z : ℂ) :
    (T k : ℂ[T;T⁻¹]).evalComplex z = z ^ k := by simpa using evalComplex_C_mul_T 1 k z

@[simp, grind =] theorem evalComplex_C (c z : ℂ) :
    (C c : ℂ[T;T⁻¹]).evalComplex z = c := by simpa using evalComplex_C_mul_T c 0 z

@[simp, grind =] theorem evalComplex_one (z : ℂ) :
    (1 : ℂ[T;T⁻¹]).evalComplex z = 1 := by simpa using evalComplex_T 0 z

@[simp, grind =] theorem evalComplex_add (p q : ℂ[T;T⁻¹]) (z : ℂ) :
    (p + q).evalComplex z = p.evalComplex z + q.evalComplex z := by
  rw [evalComplex_def, evalComplex_def, evalComplex_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =] theorem evalComplex_smul (c : ℂ) (p : ℂ[T;T⁻¹]) (z : ℂ) :
    (c • p).evalComplex z = c * p.evalComplex z := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [smul_add, evalComplex_add, evalComplex_add, hp, hq, mul_add]
  | C_mul_T k a =>
    rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, evalComplex_C_mul_T, evalComplex_C_mul_T, mul_assoc]

@[simp, grind =] theorem evalComplex_neg (p : ℂ[T;T⁻¹]) (z : ℂ) :
    (-p).evalComplex z = -p.evalComplex z := by
  rw [← neg_one_smul ℂ p, evalComplex_smul, neg_one_mul]

@[simp, grind =] theorem evalComplex_sub (p q : ℂ[T;T⁻¹]) (z : ℂ) :
    (p - q).evalComplex z = p.evalComplex z - q.evalComplex z := by
  rw [sub_eq_add_neg, evalComplex_add, evalComplex_neg, ← sub_eq_add_neg]

private lemma evalComplex_eq_eval₂_mk0 {z : ℂ} (hz : z ≠ 0) (p : ℂ[T;T⁻¹]) :
    p.evalComplex z = eval₂ (RingHom.id ℂ) (Units.mk0 z hz) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T k a => simp [Units.val_zpow_eq_zpow_val]

/-- Away from `z = 0`, `evalComplex` is multiplicative:
`(p * q).evalComplex z = p.evalComplex z * q.evalComplex z`. -/
theorem evalComplex_mul {z : ℂ} (hz : z ≠ 0) (p q : ℂ[T;T⁻¹]) :
    (p * q).evalComplex z = p.evalComplex z * q.evalComplex z := by
  rw [evalComplex_eq_eval₂_mk0 hz, evalComplex_eq_eval₂_mk0 hz,
    evalComplex_eq_eval₂_mk0 hz, map_mul]

/-- Away from `z = 0`, `evalComplex` commutes with natural powers. -/
theorem evalComplex_pow {z : ℂ} (hz : z ≠ 0) (p : ℂ[T;T⁻¹]) (n : ℕ) :
    (p ^ n).evalComplex z = p.evalComplex z ^ n := by
  rw [evalComplex_eq_eval₂_mk0 hz, evalComplex_eq_eval₂_mk0 hz, map_pow]

@[simp, grind =] theorem evalComplex_invert (p : ℂ[T;T⁻¹]) (z : ℂ) :
    p.invert.evalComplex z = p.evalComplex z⁻¹ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T k a => simp [inv_zpow']

@[simp, grind =] theorem evalComplex_toLaurent (p : ℂ[X]) (z : ℂ) :
    p.toLaurent.evalComplex z = p.eval z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp

/-- Evaluating `q(T + T⁻¹)` at `z ≠ 0` equals `q.eval (z + z⁻¹)`. -/
theorem evalComplex_eval₂_T_add_T_neg {q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    (Polynomial.eval₂ C (T 1 + T (-1)) q).evalComplex z = q.eval (z + z⁻¹) := by
  rw [evalComplex_eq_eval₂_mk0 hz, Polynomial.hom_eval₂]
  have hcomp : (eval₂ (RingHom.id ℂ) (Units.mk0 z hz)).comp C = RingHom.id ℂ := by ext c; simp
  have hx : eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (T 1 + T (-1)) = z + z⁻¹ := by simp
  rw [hcomp, hx, Polynomial.eval₂_id]

end EvalComplex

/-! ### 2. Conjugate-Inversion `sharp`, `sharpFunctional`, and Hermitian Functionals -/

section Sharp
/-- Conjugate-inversion involution `p♯` on `ℂ[T;T⁻¹]`, sending `∑ a_k T^k` to
`∑ conj(a_k) T^{-k}`. -/
def sharp (p : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) p.invert

theorem sharp_def (p : ℂ[T;T⁻¹]) :
    p.sharp = AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) p.invert := by rfl

@[simp, grind =] theorem coeff_sharp (p : ℂ[T;T⁻¹]) (k : ℤ) :
    p.sharp.coeff k = starRingEnd ℂ (p.coeff (-k)) := by
  rw [sharp_def, AddMonoidAlgebra.coeff_mapRingHom, invert_apply]

@[simp, grind =] theorem sharp_zero : (0 : ℂ[T;T⁻¹]).sharp = 0 := by
  rw [sharp_def, map_zero, map_zero]

@[simp, grind =] theorem sharp_one : (1 : ℂ[T;T⁻¹]).sharp = 1 := by
  rw [sharp_def, map_one, map_one]

@[simp, grind =] theorem sharp_C (c : ℂ) : (C c : ℂ[T;T⁻¹]).sharp = C (starRingEnd ℂ c) := by
  ext k; rw [coeff_sharp, C_apply, C_apply]; by_cases hk : k = 0 <;> simp [hk]

@[simp, grind =] theorem sharp_T (k : ℤ) : (T k : ℂ[T;T⁻¹]).sharp = T (-k) := by
  ext m; rw [coeff_sharp, T_apply, T_apply]
  by_cases h : k = -m
  · subst h; simp
  · have h2 : -k ≠ m := by omega
    simp [h, h2]

@[simp, grind =] theorem sharp_add (p q : ℂ[T;T⁻¹]) : (p + q).sharp = p.sharp + q.sharp := by
  rw [sharp_def, map_add, map_add, ← sharp_def, ← sharp_def]

@[simp, grind =] theorem sharp_neg (p : ℂ[T;T⁻¹]) : (-p).sharp = -p.sharp := by
  rw [sharp_def, map_neg, map_neg, ← sharp_def]

@[simp, grind =] theorem sharp_sub (p q : ℂ[T;T⁻¹]) : (p - q).sharp = p.sharp - q.sharp := by
  rw [sharp_def, map_sub, map_sub, ← sharp_def, ← sharp_def]

@[simp, grind =] theorem sharp_mul (p q : ℂ[T;T⁻¹]) : (p * q).sharp = p.sharp * q.sharp := by
  rw [sharp_def, map_mul, map_mul, ← sharp_def, ← sharp_def]

@[simp, grind =] theorem sharp_smul (c : ℂ) (p : ℂ[T;T⁻¹]) :
    (c • p).sharp = starRingEnd ℂ c • p.sharp := by
  rw [smul_eq_C_mul, smul_eq_C_mul, sharp_mul, sharp_C]

@[simp, grind =] theorem sharp_sharp (p : ℂ[T;T⁻¹]) : p.sharp.sharp = p := by ext k; simp

/-- `sharp` commutes with `invert` on `ℂ[T;T⁻¹]`. -/
theorem sharp_invert (p : ℂ[T;T⁻¹]) : p.invert.sharp = p.sharp.invert := by ext k; simp

/-- Complex evaluation of `p.sharp` at `z : ℂ` equals `conj (p.evalComplex (conj z)⁻¹)`. -/
theorem evalComplex_sharp (p : ℂ[T;T⁻¹]) (z : ℂ) :
    p.sharp.evalComplex z = starRingEnd ℂ (p.evalComplex (starRingEnd ℂ z)⁻¹) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k a =>
    rw [sharp_mul, sharp_C, sharp_T, evalComplex_C_mul_T, evalComplex_C_mul_T,
      map_mul, map_zpow₀, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_zpow']

/-- On the unit circle `Circle`, `p.sharp.evalComplex z = conj (p.evalComplex z)`. -/
theorem evalComplex_sharp_circle (p : ℂ[T;T⁻¹]) (z : Circle) :
    p.sharp.evalComplex (z : ℂ) = starRingEnd ℂ (p.evalComplex (z : ℂ)) := by
  rw [evalComplex_sharp]
  have hz : (starRingEnd ℂ (z : ℂ))⁻¹ = (z : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  rw [hz]

private lemma coeff_toLaurent_int {R : Type*} [Semiring R] (q : R[X]) (k : ℤ) :
    q.toLaurent.coeff k = if 0 ≤ k then q.coeff k.toNat else 0 := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [ite_eq_left hk, Int.toNat_natCast, ← coeff_trunc, Polynomial.trunc_toLaurent]
  · rw [ite_eq_right hk]
    by_contra hne
    have hmem : k ∈ q.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr hne
    rw [support_coeff_toLaurent, Finset.mem_map] at hmem
    rcases hmem with ⟨m, _, rfl⟩
    exact hk (Int.natCast_nonneg m)

/-- For `p : ℂ[X]` with `p.degree ≤ n`, `T n * p.toLaurent.sharp = (p.circleStar n).toLaurent`. -/
theorem T_mul_sharp_toLaurent {p : ℂ[X]} {n : ℕ} (hp : p.degree ≤ (n : WithBot ℕ)) :
    T (n : ℤ) * p.toLaurent.sharp = (p.circleStar n).toLaurent := by
  ext k
  rw [coeff_T_mul, coeff_sharp, neg_sub, coeff_toLaurent_int, coeff_toLaurent_int]
  by_cases hk0 : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [ite_eq_left hk0, Int.toNat_natCast, Polynomial.coeff_circleStar]
    by_cases hkn : m ≤ n
    · have hsub : 0 ≤ (n : ℤ) - (m : ℤ) := by omega
      have hnat : ((n : ℤ) - (m : ℤ)).toNat = n - m := by omega
      rw [ite_eq_left hsub, ite_eq_left hkn, hnat]
    · have hsub : ¬ 0 ≤ (n : ℤ) - (m : ℤ) := by omega
      rw [ite_eq_right hsub, ite_eq_right hkn, map_zero]
  · have hsub : 0 ≤ (n : ℤ) - k := by omega
    have hgt : n < ((n : ℤ) - k).toNat := by omega
    have hc : p.coeff ((n : ℤ) - k).toNat = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (Nat.cast_lt.mpr hgt))
    rw [ite_eq_left hsub, ite_eq_right hk0, hc, map_zero]

/-- Conjugate-adjoint Laurent moment functional `L♯`, defined by `L♯(p) = conj(L(p♯))`. -/
def sharpFunctional (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ where
  toFun p := starRingEnd ℂ (L p.sharp)
  map_add' p q := by rw [sharp_add, map_add, map_add]
  map_smul' c p := by
    rw [RingHom.id_apply, sharp_smul, map_smul, smul_eq_mul, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← smul_eq_mul]

theorem sharpFunctional_def (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (p : ℂ[T;T⁻¹]) :
    sharpFunctional L p = starRingEnd ℂ (L p.sharp) := by rfl

@[simp, grind =] theorem sharpFunctional_apply (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (p : ℂ[T;T⁻¹]) :
    sharpFunctional L p = starRingEnd ℂ (L p.sharp) := by rfl

@[grind =] theorem sharpFunctional_T (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) :
    sharpFunctional L (T k) = starRingEnd ℂ (L (T (-k))) := by simp

@[grind =] theorem sharpFunctional_T_neg (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) :
    sharpFunctional L (T (-k)) = starRingEnd ℂ (L (T k)) := by simp

@[simp, grind =] theorem sharpFunctional_sharpFunctional (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    sharpFunctional (sharpFunctional L) = L := by apply DFunLike.ext; intro p; simp

/-- Compatibility of `sharpFunctional` with Christoffel shifts:
`(shiftFunctional s L)♯ = shiftFunctional (-s) (L♯)`. -/
theorem sharpFunctional_shiftFunctional (s : ℤ) (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    sharpFunctional (shiftFunctional s L) = shiftFunctional (-s) (sharpFunctional L) := by
  apply DFunLike.ext; intro p
  simp only [sharpFunctional_apply, shiftFunctional_apply, sharp_mul, sharp_T, neg_neg]

/-- A complex Laurent functional `L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ` is Hermitian if
`L (T (-k)) = conj (L (T k))` for every `k : ℤ`. -/
def IsHermitianFunctional (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) : Prop :=
  ∀ k : ℤ, L (T (-k)) = starRingEnd ℂ (L (T k))

theorem isHermitianFunctional_def (L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    IsHermitianFunctional L = ∀ k : ℤ, L (T (-k)) = starRingEnd ℂ (L (T k)) := by rfl

theorem isHermitianFunctional_iff {L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} :
    IsHermitianFunctional L ↔ ∀ k : ℤ, L (T (-k)) = starRingEnd ℂ (L (T k)) := by rfl

/-- A complex Laurent functional `L` is Hermitian if and only if `sharpFunctional L = L`. -/
theorem isHermitianFunctional_iff_sharpFunctional_eq {L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} :
    IsHermitianFunctional L ↔ sharpFunctional L = L := by
  rw [isHermitianFunctional_iff, linearMap_ext_T]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · rw [sharpFunctional_T, h k, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · have hk := congrArg (starRingEnd ℂ) (h k)
    simpa only [sharpFunctional_T, RingHomCompTriple.comp_apply, RingHom.id_apply] using hk

end Sharp
end LaurentPolynomial

namespace MeasureTheory

/-! ### 3. Unit-Circle Laurent Moment Functionals -/

section CircleLaurentFunctional
private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  (Isometry.of_dist_eq (fun (_ _ : Circle) ↦ rfl) : Isometry ((↑) : Circle → ℂ)).continuous

private lemma continuous_circle_zpow (k : ℤ) : Continuous fun w : Circle ↦ (w : ℂ) ^ k :=
  (continuous_circle_coe.comp (continuous_zpow (G := Circle) k)).congr fun w ↦ Circle.coe_zpow w k

/-- The Laurent moment functional on `ℂ[T;T⁻¹]` induced by a Borel measure `μ` on `Circle`, sending
`T k` to `∫ w : Circle, (w : ℂ) ^ k ∂μ`. -/
def circleLaurentFunctional (μ : Measure Circle) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  LaurentPolynomial.momentFunctional (fun k ↦ ∫ w : Circle, (w : ℂ) ^ (-k) ∂μ)

theorem circleLaurentFunctional_def (μ : Measure Circle) :
    circleLaurentFunctional μ =
      LaurentPolynomial.momentFunctional (fun k ↦ ∫ w : Circle, (w : ℂ) ^ (-k) ∂μ) := by rfl

@[simp, grind =] theorem circleLaurentFunctional_T (μ : Measure Circle) (k : ℤ) :
    circleLaurentFunctional μ (T k) = ∫ w : Circle, (w : ℂ) ^ k ∂μ := by
  rw [circleLaurentFunctional_def, LaurentPolynomial.momentFunctional_T, neg_neg]

@[grind =] theorem circleLaurentFunctional_T_neg (μ : Measure Circle) (k : ℤ) :
    circleLaurentFunctional μ (T (-k)) = ∫ w : Circle, (w : ℂ) ^ (-k) ∂μ := by
  rw [circleLaurentFunctional_T]

@[simp, grind =] theorem circleLaurentFunctional_one (μ : Measure Circle) :
    circleLaurentFunctional μ 1 = (μ.real Set.univ : ℂ) := by
  rw [circleLaurentFunctional_def, LaurentPolynomial.momentFunctional_one, neg_zero]
  simp [Complex.real_smul]

/-- For every Borel measure `μ` on `Circle`, `circleLaurentFunctional μ` is Hermitian. -/
theorem isHermitianFunctional_circleLaurentFunctional (μ : Measure Circle) :
    LaurentPolynomial.IsHermitianFunctional (circleLaurentFunctional μ) := by
  intro k
  rw [circleLaurentFunctional_T, circleLaurentFunctional_T, ← integral_conj]
  congr 1; ext w
  rw [← Circle.coe_zpow, zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow]

/-- Evaluation of any complex Laurent polynomial `p : ℂ[T;T⁻¹]` is continuous on `Circle`. -/
theorem continuous_evalComplex_circle (p : ℂ[T;T⁻¹]) :
    Continuous fun w : Circle ↦ p.evalComplex (w : ℂ) := by
  classical
  simp_rw [evalComplex_eq_sum_support]
  induction p.coeff.support using Finset.induction with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (continuous_const.mul (continuous_circle_zpow k)).add ih

/-- On a finite measure `μ` on `Circle`, `w ↦ p.evalComplex (w : ℂ)` is `μ`-integrable. -/
theorem integrable_evalComplex_circle (μ : Measure Circle) [IsFiniteMeasure μ] (p : ℂ[T;T⁻¹]) :
    Integrable (fun w : Circle ↦ p.evalComplex (w : ℂ)) μ :=
  (continuous_evalComplex_circle p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For a finite Borel measure `μ` on `Circle`, `circleLaurentFunctional μ p` equals the Bochner
integral `∫ w : Circle, p.evalComplex (w : ℂ) ∂μ`. -/
theorem circleLaurentFunctional_eq_integral (μ : Measure Circle) [IsFiniteMeasure μ]
    (p : ℂ[T;T⁻¹]) :
    circleLaurentFunctional μ p = ∫ w : Circle, p.evalComplex (w : ℂ) ∂μ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, evalComplex_add]
    rw [hp, hq, integral_add (integrable_evalComplex_circle μ p)
      (integrable_evalComplex_circle μ q)]
  | C_mul_T k a =>
    rw [← smul_eq_C_mul, map_smul, circleLaurentFunctional_T, smul_eq_mul, ← integral_const_mul]
    simp [smul_eq_C_mul]

/-- For finite `μ` on `Circle` and `f, g : ℂ[X]`,
`circleLaurentFunctional μ (f.toLaurent * g.toLaurent.sharp) = circlePolyInner μ f g`. -/
theorem circleLaurentFunctional_toLaurent_mul_sharp (μ : Measure Circle) [IsFiniteMeasure μ]
    (f g : ℂ[X]) :
    circleLaurentFunctional μ (f.toLaurent * g.toLaurent.sharp) = circlePolyInner μ f g := by
  rw [circleLaurentFunctional_eq_integral, circlePolyInner_def]
  congr 1; ext w
  rw [evalComplex_mul w.coe_ne_zero, evalComplex_toLaurent, evalComplex_sharp_circle,
    evalComplex_toLaurent]

end CircleLaurentFunctional
end MeasureTheory

namespace LaurentPolynomial

/-! ### 4. Algebraic Moment-Functional Szegő Bijection -/

section SymmetricFunctionalSemiring
variable {R : Type*} [CommSemiring R]
/-- An `R`-linear functional `L : R[T;T⁻¹] →ₗ[R] R` is inversion-symmetric if
`L (T (k : ℤ)) = L (T (-(k : ℤ)))` for every `k : ℕ`. -/
def IsSymmetricFunctional (L : R[T;T⁻¹] →ₗ[R] R) : Prop :=
  ∀ k : ℕ, L (T (k : ℤ)) = L (T (-(k : ℤ)))

theorem isSymmetricFunctional_def (L : R[T;T⁻¹] →ₗ[R] R) :
    IsSymmetricFunctional L = ∀ k : ℕ, L (T (k : ℤ)) = L (T (-(k : ℤ))) := by rfl

theorem isSymmetricFunctional_iff {L : R[T;T⁻¹] →ₗ[R] R} :
    IsSymmetricFunctional L ↔ ∀ k : ℕ, L (T (k : ℤ)) = L (T (-(k : ℤ))) := by rfl

/-- `IsSymmetricFunctional L` holds if and only if `L (T k) = L (T (-k))` for all `k : ℤ`. -/
theorem isSymmetricFunctional_iff_int {L : R[T;T⁻¹] →ₗ[R] R} :
    IsSymmetricFunctional L ↔ ∀ k : ℤ, L (T k) = L (T (-k)) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ isSymmetricFunctional_iff.mpr fun k ↦ h k⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact isSymmetricFunctional_iff.mp h n
  · rw [neg_neg]; exact (isSymmetricFunctional_iff.mp h n).symm

/-- `IsSymmetricFunctional L` holds if and only if `L` is invariant under `invert`. -/
theorem isSymmetricFunctional_iff_comp_invert {L : R[T;T⁻¹] →ₗ[R] R} :
    IsSymmetricFunctional L ↔ ∀ p : R[T;T⁻¹], L p.invert = L p := by
  rw [isSymmetricFunctional_iff_int]
  refine ⟨fun h p ↦ ?_, fun h k ↦ by simpa using (h (T k)).symm⟩
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T k r =>
    rw [map_mul, invert_C, invert_T, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, h k]

/-- The zero functional on `R[T;T⁻¹]` is symmetric. -/
theorem IsSymmetricFunctional.zero : IsSymmetricFunctional (0 : R[T;T⁻¹] →ₗ[R] R) :=
  isSymmetricFunctional_iff.mpr fun _ ↦ rfl

/-- Symmetric functionals on `R[T;T⁻¹]` are closed under addition. -/
theorem IsSymmetricFunctional.add {L₁ L₂ : R[T;T⁻¹] →ₗ[R] R}
    (h₁ : IsSymmetricFunctional L₁) (h₂ : IsSymmetricFunctional L₂) :
    IsSymmetricFunctional (L₁ + L₂) :=
  isSymmetricFunctional_iff.mpr fun k ↦ by
    simp [isSymmetricFunctional_iff.mp h₁ k, isSymmetricFunctional_iff.mp h₂ k]

/-- Symmetric functionals on `R[T;T⁻¹]` are closed under scalar multiplication by `R`. -/
theorem IsSymmetricFunctional.smul {L : R[T;T⁻¹] →ₗ[R] R}
    (h : IsSymmetricFunctional L) (r : R) : IsSymmetricFunctional (r • L) :=
  isSymmetricFunctional_iff.mpr fun k ↦ by simp [isSymmetricFunctional_iff.mp h k]

/-- Zero element on the subtype of inversion-symmetric Laurent functionals. -/
instance instZeroSubtypeIsSymmetricFunctional :
    Zero {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨⟨0, IsSymmetricFunctional.zero⟩⟩

/-- Addition on the subtype of inversion-symmetric Laurent functionals. -/
instance instAddSubtypeIsSymmetricFunctional :
    Add {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.1 + L₂.1, L₁.2.add L₂.2⟩⟩

/-- Natural-number scalar multiplication on inversion-symmetric Laurent functionals. -/
instance instSMulNatSubtypeIsSymmetricFunctional :
    SMul ℕ {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨fun n L ↦ ⟨n • L.1, isSymmetricFunctional_iff.mpr fun k ↦ by
    simp [isSymmetricFunctional_iff.mp L.2 k]⟩⟩

/-- `R`-scalar multiplication on inversion-symmetric Laurent functionals. -/
instance instSMulSubtypeIsSymmetricFunctional :
    SMul R {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨fun r L ↦ ⟨r • L.1, L.2.smul r⟩⟩

/-- Additive commutative monoid structure on inversion-symmetric Laurent functionals. -/
instance instAddCommMonoidSubtypeIsSymmetricFunctional :
    AddCommMonoid {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  Subtype.coe_injective.addCommMonoid Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on inversion-symmetric Laurent functionals. -/
instance instModuleSubtypeIsSymmetricFunctional :
    Module R {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  Subtype.coe_injective.module R ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp, grind =] theorem coe_zero_isSymmetricFunctional :
    ((0 : {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L}) : R[T;T⁻¹] →ₗ[R] R) = 0 := rfl

@[simp, grind =] theorem coe_add_isSymmetricFunctional
    (L₁ L₂ : {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L}) :
    ((L₁ + L₂ : {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L}) : R[T;T⁻¹] →ₗ[R] R) =
      L₁.1 + L₂.1 := rfl

@[simp, grind =] theorem coe_smul_isSymmetricFunctional (r : R)
    (L : {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L}) :
    ((r • L : {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L}) : R[T;T⁻¹] →ₗ[R] R) =
      r • L.1 := rfl

end SymmetricFunctionalSemiring

section SzegoRing
variable {R : Type*} [CommRing R]
/-- Symmetric functionals over a commutative ring are closed under negation. -/
theorem IsSymmetricFunctional.neg {L : R[T;T⁻¹] →ₗ[R] R} (h : IsSymmetricFunctional L) :
    IsSymmetricFunctional (-L) :=
  isSymmetricFunctional_iff.mpr fun k ↦ by simp [isSymmetricFunctional_iff.mp h k]

/-- Symmetric functionals over a commutative ring are closed under subtraction. -/
theorem IsSymmetricFunctional.sub {L₁ L₂ : R[T;T⁻¹] →ₗ[R] R}
    (h₁ : IsSymmetricFunctional L₁) (h₂ : IsSymmetricFunctional L₂) :
    IsSymmetricFunctional (L₁ - L₂) :=
  isSymmetricFunctional_iff.mpr fun k ↦ by
    simp [isSymmetricFunctional_iff.mp h₁ k, isSymmetricFunctional_iff.mp h₂ k]

/-- Negation on the subtype of inversion-symmetric Laurent functionals. -/
instance instNegSubtypeIsSymmetricFunctional :
    Neg {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} := ⟨fun L ↦ ⟨-L.1, L.2.neg⟩⟩

/-- Subtraction on the subtype of inversion-symmetric Laurent functionals. -/
instance instSubSubtypeIsSymmetricFunctional :
    Sub {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.1 - L₂.1, L₁.2.sub L₂.2⟩⟩

/-- Integer scalar multiplication on inversion-symmetric Laurent functionals. -/
instance instSMulIntSubtypeIsSymmetricFunctional :
    SMul ℤ {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  ⟨fun n L ↦ ⟨n • L.1, isSymmetricFunctional_iff.mpr fun k ↦ by
    simp [isSymmetricFunctional_iff.mp L.2 k]⟩⟩

/-- Additive commutative group structure on inversion-symmetric Laurent functionals. -/
instance instAddCommGroupSubtypeIsSymmetricFunctional :
    AddCommGroup {L : R[T;T⁻¹] →ₗ[R] R // IsSymmetricFunctional L} :=
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma T_add_T_neg_eq_T_add_C_mul_T_neg_add_C :
    (T 1 + T (-1) : R[T;T⁻¹]) = T 1 + C 1 * T (-1) + C 0 := by simp

/-- Substituting `T 1 + T (-1)` into `R[X] → R[T;T⁻¹]` is injective over any commutative ring. -/
theorem eval₂_T_add_T_neg_injective :
    Function.Injective (Polynomial.eval₂ C (T 1 + T (-1)) : R[X] → R[T;T⁻¹]) := by
  rw [T_add_T_neg_eq_T_add_C_mul_T_neg_add_C]
  exact eval₂_C_T_add_C_mul_T_neg_add_C_injective (R := R) 1 0

/-- Above `q.natDegree`, all Laurent coefficients of `q(T + T⁻¹)` vanish. -/
theorem coeff_eval₂_T_add_T_neg_eq_zero_of_natDegree_lt {q : R[X]} {k : ℤ}
    (hk : (q.natDegree : ℤ) < k) :
    (Polynomial.eval₂ C (T 1 + T (-1)) q).coeff k = 0 := by
  rw [T_add_T_neg_eq_T_add_C_mul_T_neg_add_C, Polynomial.eval₂_eq_sum_range,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : (i : ℤ) ≤ (q.natDegree : ℤ) :=
    Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [coeff_C_mul, coeff_pow_T_add_C_mul_T_neg_add_C_of_le 1 0 i k (hi_le.trans hk.le),
    ite_eq_right (by omega), mul_zero]

/-- If `q.natDegree ≤ N`, the `N`-th Laurent coefficient of `q(T + T⁻¹)` equals `q.coeff N`. -/
theorem coeff_top_of_eval₂_T_add_T_neg {q : R[X]} {N : ℕ} (hq : q.natDegree ≤ N) :
    (Polynomial.eval₂ C (T 1 + T (-1)) q).coeff (N : ℤ) = q.coeff N := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [T_add_T_neg_eq_T_add_C_mul_T_neg_add_C, coeff_eval₂_T_add_C_mul_T_neg_add_C,
      Polynomial.coeff_natDegree]
  · rw [coeff_eval₂_T_add_T_neg_eq_zero_of_natDegree_lt (Int.ofNat_lt.mpr hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Every symmetric `p : R[T;T⁻¹]` whose Laurent coefficients vanish strictly above `N : ℕ` admits
a unique `q : R[X]` of degree at most `N` satisfying `q(T + T⁻¹) = p`. -/
theorem existsUnique_eval₂_T_add_T_neg_of_isSymmetric {p : R[T;T⁻¹]} {N : ℕ}
    (hp : p.IsSymmetric) (hdeg : ∀ k : ℤ, (N : ℤ) < k → p.coeff k = 0) :
    ∃! q : R[X], q.degree ≤ (N : WithBot ℕ) ∧ Polynomial.eval₂ C (T 1 + T (-1)) q = p := by
  obtain ⟨q, hq_eq⟩ := (isSymmetric_iff_exists_eval₂ p).mp hp
  refine ⟨q, ⟨?_, hq_eq⟩, fun r hr ↦ eval₂_T_add_T_neg_injective (hr.2.trans hq_eq.symm)⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_le]
    by_contra hnot
    have hlt : (N : ℤ) < (q.natDegree : ℤ) := Int.ofNat_lt.mpr (Nat.lt_of_not_le hnot)
    have hlead : q.leadingCoeff = 0 := by
      rw [← coeff_eval₂_T_add_C_mul_T_neg_add_C q 1 0,
        ← T_add_T_neg_eq_T_add_C_mul_T_neg_add_C, hq_eq]
      exact hdeg (q.natDegree : ℤ) hlt
    exact hq0 (Polynomial.leadingCoeff_eq_zero.mp hlead)

/-- Inverse Szegő map pulling `L : R[T;T⁻¹] →ₗ[R] R` back to `R[X] →ₗ[R] R` along `T + T⁻¹`. -/
def szegoInvFunctional (L : R[T;T⁻¹] →ₗ[R] R) : R[X] →ₗ[R] R :=
  L ∘ₗ (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹])).toLinearMap

theorem szegoInvFunctional_def (L : R[T;T⁻¹] →ₗ[R] R) :
    szegoInvFunctional L = L ∘ₗ (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹])).toLinearMap := by rfl

@[simp, grind =] theorem szegoInvFunctional_apply (L : R[T;T⁻¹] →ₗ[R] R) (q : R[X]) :
    szegoInvFunctional L q = L (Polynomial.eval₂ C (T 1 + T (-1)) q) := by rfl

@[grind =] theorem szegoInvFunctional_X_pow (L : R[T;T⁻¹] →ₗ[R] R) (n : ℕ) :
    szegoInvFunctional L (Polynomial.X ^ n) = L ((T 1 + T (-1)) ^ n) := by simp

@[grind =] theorem szegoInvFunctional_one (L : R[T;T⁻¹] →ₗ[R] R) :
    szegoInvFunctional L 1 = L 1 := by simp

end SzegoRing

section SzegoField
variable {K : Type*} [Field K]
/-- Forward Szegő map over a field `K`, sending `M : K[X] →ₗ[K] K` to the Laurent functional
determined by `szegoFunctional M (T k) = 2⁻¹ * M (Chebyshev.C K k)`. -/
def szegoFunctional (M : K[X] →ₗ[K] K) : K[T;T⁻¹] →ₗ[K] K :=
  momentFunctional (fun k ↦ (2 : K)⁻¹ * M (Polynomial.Chebyshev.C K (-k)))

theorem szegoFunctional_def (M : K[X] →ₗ[K] K) :
    szegoFunctional M =
      momentFunctional (fun k ↦ (2 : K)⁻¹ * M (Polynomial.Chebyshev.C K (-k))) := by rfl

@[simp, grind =] theorem szegoFunctional_T (M : K[X] →ₗ[K] K) (k : ℤ) :
    szegoFunctional M (T k) = (2 : K)⁻¹ * M (Polynomial.Chebyshev.C K k) := by
  rw [szegoFunctional_def, momentFunctional_T, neg_neg]

@[grind =] theorem szegoFunctional_T_neg (M : K[X] →ₗ[K] K) (k : ℤ) :
    szegoFunctional M (T (-k)) = (2 : K)⁻¹ * M (Polynomial.Chebyshev.C K k) := by
  rw [szegoFunctional_T, Polynomial.Chebyshev.C_neg]

/-- For every linear functional `M : K[X] →ₗ[K] K`, `szegoFunctional M` is inversion-symmetric. -/
theorem isSymmetricFunctional_szegoFunctional (M : K[X] →ₗ[K] K) :
    IsSymmetricFunctional (szegoFunctional M) :=
  isSymmetricFunctional_iff.mpr fun k ↦ by rw [szegoFunctional_T, szegoFunctional_T_neg]
variable [CharZero K]
@[simp] theorem szegoFunctional_one (M : K[X] →ₗ[K] K) : szegoFunctional M 1 = M 1 := by
  rw [← T_zero, szegoFunctional_T, Polynomial.Chebyshev.C_zero,
    ← one_add_one_eq_two (R := K[X]), map_add, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

private lemma X_pow_mem_span_chebyshev_C (n : ℕ) :
    (Polynomial.X ^ n : K[X]) ∈ Submodule.span K (Set.range (Polynomial.Chebyshev.C K)) := by
  let S : Submodule K K[X] := Submodule.span K (Set.range (Polynomial.Chebyshev.C K))
  have hmul : ∀ p ∈ S, Polynomial.X * p ∈ S := fun p hp ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact S.smul_mem c ha) hp
    rintro _ ⟨k, rfl⟩
    have hrec : Polynomial.X * Polynomial.Chebyshev.C K k =
        Polynomial.Chebyshev.C K (k + 1) + Polynomial.Chebyshev.C K (k - 1) := by
      linear_combination -(Polynomial.Chebyshev.C_add_one (R := K) k)
    rw [hrec]
    exact S.add_mem (Submodule.subset_span ⟨k + 1, rfl⟩) (Submodule.subset_span ⟨k - 1, rfl⟩)
  induction n with
  | zero =>
    rw [pow_zero]
    have h0 : (1 : K[X]) = (2 : K)⁻¹ • Polynomial.Chebyshev.C K 0 := by
      rw [Polynomial.Chebyshev.C_zero, ← one_add_one_eq_two (R := K[X]), smul_add, ← add_smul,
        ← mul_two, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h0]; exact S.smul_mem (2 : K)⁻¹ (Submodule.subset_span ⟨0, rfl⟩)
  | succ m ih => rw [pow_succ']; exact hmul (Polynomial.X ^ m) ih

/-- Left-inverse identity for the algebraic Szegő map:
`szegoInvFunctional (szegoFunctional M) = M` for every `M : K[X] →ₗ[K] K`. -/
@[simp, grind =] theorem szegoInvFunctional_szegoFunctional (M : K[X] →ₗ[K] K) :
    szegoInvFunctional (szegoFunctional M) = M := by
  let S : Submodule K K[X] := Submodule.span K (Set.range (Polynomial.Chebyshev.C K))
  have hC : ∀ k : ℤ,
      szegoInvFunctional (szegoFunctional M) (Polynomial.Chebyshev.C K k) =
        M (Polynomial.Chebyshev.C K k) := fun k ↦ by
    rw [szegoInvFunctional_apply, Polynomial.Chebyshev.eval₂_C_add_T_neg, map_add,
      szegoFunctional_T, szegoFunctional_T_neg, ← add_mul, ← mul_two,
      inv_mul_cancel₀ two_ne_zero, one_mul]
  have hspan : ∀ p ∈ S, szegoInvFunctional (szegoFunctional M) p = M p := fun p hp ↦
    Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hC k) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun c a _ ha ↦ by rw [map_smul, map_smul, ha]) hp
  exact PaperLib.Polynomial.linearMap_ext_X_pow.mpr fun n ↦ hspan _ (X_pow_mem_span_chebyshev_C n)

/-- Right-inverse identity for the algebraic Szegő map:
`szegoFunctional (szegoInvFunctional L) = L` whenever `L` is inversion-symmetric. -/
theorem szegoFunctional_szegoInvFunctional {L : K[T;T⁻¹] →ₗ[K] K}
    (hL : IsSymmetricFunctional L) : szegoFunctional (szegoInvFunctional L) = L := by
  rw [linearMap_ext_T]; intro k
  rw [szegoFunctional_T, szegoInvFunctional_apply, Polynomial.Chebyshev.eval₂_C_add_T_neg,
    map_add, ← isSymmetricFunctional_iff_int.mp hL k, ← two_mul,
    inv_mul_cancel_left₀ two_ne_zero]

/-- The `K`-linear equivalence between polynomial moment functionals `K[X] →ₗ[K] K` and
inversion-symmetric Laurent moment functionals `{L : K[T;T⁻¹] →ₗ[K] K // IsSymmetricFunctional L}`
over a characteristic-zero field `K`. -/
def szegoFunctionalEquiv :
    (K[X] →ₗ[K] K) ≃ₗ[K] {L : K[T;T⁻¹] →ₗ[K] K // IsSymmetricFunctional L} where
  toFun M := ⟨szegoFunctional M, isSymmetricFunctional_szegoFunctional M⟩
  invFun L := szegoInvFunctional L.1
  left_inv M := szegoInvFunctional_szegoFunctional M
  right_inv L := Subtype.ext (szegoFunctional_szegoInvFunctional L.2)
  map_add' M₁ M₂ := by
    apply Subtype.ext; rw [coe_add_isSymmetricFunctional, linearMap_ext_T]; intro k; simp [mul_add]
  map_smul' c M := by
    apply Subtype.ext
    rw [RingHom.id_apply, coe_smul_isSymmetricFunctional, linearMap_ext_T]
    intro k; simp [mul_left_comm]

@[simp, grind =] theorem coe_szegoFunctionalEquiv_apply (M : K[X] →ₗ[K] K) :
    (szegoFunctionalEquiv M : K[T;T⁻¹] →ₗ[K] K) = szegoFunctional M := by rfl

@[simp, grind =] theorem szegoFunctionalEquiv_symm_apply
    (L : {L : K[T;T⁻¹] →ₗ[K] K // IsSymmetricFunctional L}) :
    szegoFunctionalEquiv.symm L = szegoInvFunctional L.1 := by rfl

end SzegoField
end LaurentPolynomial

namespace MeasureTheory

/-! ### 5. Measure-Theoretic Szegő Bijection Between `[-2, 2]` and `Circle` -/

section SzegoMeasure
/-- A Borel measure `μ` on `Circle` is conjugation-invariant if `μ.map Inv.inv = μ`. -/
def IsConjInvariantCircleMeasure (μ : Measure Circle) : Prop := μ.map Inv.inv = μ

theorem isConjInvariantCircleMeasure_def (μ : Measure Circle) :
    IsConjInvariantCircleMeasure μ = (μ.map Inv.inv = μ) := by rfl

@[simp, grind =] theorem isConjInvariantCircleMeasure_iff {μ : Measure Circle} :
    IsConjInvariantCircleMeasure μ ↔ μ.map Inv.inv = μ := by rfl

/-- Projection pushforward `μ ↦ μ.map (fun z : Circle ↦ 2 * (z : ℂ).re)` from `Circle` to `ℝ`. -/
def szegoInvMeasure (μ : Measure Circle) : Measure ℝ := μ.map (fun z : Circle ↦ 2 * (z : ℂ).re)

theorem szegoInvMeasure_def (μ : Measure Circle) :
    szegoInvMeasure μ = μ.map (fun z : Circle ↦ 2 * (z : ℂ).re) := by rfl

private lemma clampHalf_mem_Icc (x : ℝ) :
    max (-1 : ℝ) (min 1 (x / 2)) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 (x / 2))⟩

private lemma norm_circleLiftPos_aux (x : ℝ) :
    let t := max (-1 : ℝ) (min 1 (x / 2))
    ‖(⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
  intro t; obtain ⟨ht1, ht2⟩ := clampHalf_mem_Icc x
  have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt hnonneg]; ring_nf; exact Real.sqrt_one

/-- Continuous upper-semicircle lift `ℝ → Circle` clamping `x / 2` to `[-1, 1]` and mapping `x`
to `(t, √(1 - t²))` where `t = max (-1) (min 1 (x / 2))`. -/
def circleLiftPos (x : ℝ) : Circle :=
  let t := max (-1 : ℝ) (min 1 (x / 2))
  ⟨⟨t, Real.sqrt (1 - t ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (norm_circleLiftPos_aux x)⟩

theorem circleLiftPos_def (x : ℝ) :
    (circleLiftPos x : ℂ) =
      ⟨max (-1 : ℝ) (min 1 (x / 2)), Real.sqrt (1 - max (-1 : ℝ) (min 1 (x / 2)) ^ 2)⟩ := by rfl

/-- Continuous lower-semicircle lift `ℝ → Circle`, defined by `(circleLiftPos x)⁻¹`. -/
def circleLiftNeg (x : ℝ) : Circle := (circleLiftPos x)⁻¹

theorem circleLiftNeg_def (x : ℝ) : circleLiftNeg x = (circleLiftPos x)⁻¹ := by rfl

/-- `circleLiftPos : ℝ → Circle` is continuous on all of `ℝ`. -/
theorem continuous_circleLiftPos : Continuous circleLiftPos := by
  let t : ℝ → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (x / 2))
  have ht : Continuous t := continuous_const.max (continuous_const.min (continuous_id.div_const 2))
  have hcoe : Continuous fun x : ℝ ↦ (⟨t x, Real.sqrt (1 - t x ^ 2)⟩ : ℂ) := by
    have heq : (fun x : ℝ ↦ (⟨t x, Real.sqrt (1 - t x ^ 2)⟩ : ℂ)) =
        fun x : ℝ ↦ (t x : ℂ) + (Real.sqrt (1 - t x ^ 2) : ℂ) * Complex.I := by
      ext x; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp ht).add
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub (ht.pow 2)))).mul continuous_const)
  exact Continuous.subtype_mk hcoe fun x ↦ mem_sphere_zero_iff_norm.mpr (norm_circleLiftPos_aux x)

/-- `circleLiftNeg : ℝ → Circle` is continuous on all of `ℝ`. -/
theorem continuous_circleLiftNeg : Continuous circleLiftNeg :=
  continuous_inv.comp continuous_circleLiftPos

/-- For `x ∈ Set.Icc (-2 : ℝ) 2`, `2 * (circleLiftPos x : ℂ).re = x`. -/
theorem two_mul_re_circleLiftPos {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    2 * (circleLiftPos x : ℂ).re = x := by
  obtain ⟨hx1, hx2⟩ := hx
  have hmin : min (1 : ℝ) (x / 2) = x / 2 := min_eq_right (by linarith)
  have hmax : max (-1 : ℝ) (x / 2) = x / 2 := max_eq_right (by linarith)
  rw [circleLiftPos_def]; dsimp only; rw [hmin, hmax]; ring

/-- For `x ∈ Set.Icc (-2 : ℝ) 2`, `2 * (circleLiftNeg x : ℂ).re = x`. -/
theorem two_mul_re_circleLiftNeg {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    2 * (circleLiftNeg x : ℂ).re = x := by
  rw [circleLiftNeg_def, Circle.coe_inv_eq_conj, Complex.conj_re]; exact two_mul_re_circleLiftPos hx

/-- Forward Szegő map lifting `γ : Measure ℝ` symmetrically to `Circle`:
`szegoMeasure γ = (1 / 2) • (γ.map circleLiftPos + γ.map circleLiftNeg)`. -/
def szegoMeasure (γ : Measure ℝ) : Measure Circle :=
  ENNReal.ofReal (1 / 2 : ℝ) • (γ.map circleLiftPos + γ.map circleLiftNeg)

theorem szegoMeasure_def (γ : Measure ℝ) :
    szegoMeasure γ =
      ENNReal.ofReal (1 / 2 : ℝ) • (γ.map circleLiftPos + γ.map circleLiftNeg) := by rfl

private lemma map_smul_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ₁ μ₂ : Measure α) {f : α → β} (hf : Measurable f) :
    (c • (μ₁ + μ₂)).map f = c • (μ₁.map f + μ₂.map f) :=
  Measure.ext fun s hs ↦ by simp [Measure.map_apply hf hs]

/-- For every Borel measure `γ` on `ℝ`, `szegoMeasure γ` is conjugation-invariant on `Circle`. -/
theorem isConjInvariantCircleMeasure_szegoMeasure (γ : Measure ℝ) :
    IsConjInvariantCircleMeasure (szegoMeasure γ) := by
  rw [isConjInvariantCircleMeasure_iff, szegoMeasure_def, map_smul_add _ _ _
    continuous_inv.measurable,
    Measure.map_map continuous_inv.measurable continuous_circleLiftPos.measurable,
    Measure.map_map continuous_inv.measurable continuous_circleLiftNeg.measurable]
  have h1 : (Inv.inv : Circle → Circle) ∘ circleLiftPos = circleLiftNeg := rfl
  have h2 : (Inv.inv : Circle → Circle) ∘ circleLiftNeg = circleLiftPos := by
    ext x; simp [circleLiftNeg_def]
  rw [h1, h2, add_comm]

private lemma continuous_two_mul_re_circle : Continuous fun z : Circle ↦ 2 * (z : ℂ).re :=
  continuous_const.mul (Complex.continuous_re.comp continuous_circle_coe)

/-- Pushforward of a finite measure on `Circle` under `szegoInvMeasure` is finite. -/
instance instIsFiniteMeasureSzegoInvMeasure (μ : Measure Circle) [IsFiniteMeasure μ] :
    IsFiniteMeasure (szegoInvMeasure μ) := by rw [szegoInvMeasure_def]; infer_instance

/-- Pushforward of a probability measure on `Circle` under `szegoInvMeasure` is a probability
measure on `ℝ`. -/
instance instIsProbabilityMeasureSzegoInvMeasure (μ : Measure Circle) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (szegoInvMeasure μ) where
  measure_univ := by
    rw [szegoInvMeasure_def, Measure.map_apply continuous_two_mul_re_circle.measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The symmetric Szegő lift `szegoMeasure γ` of a finite measure `γ` on `ℝ` is finite. -/
instance instIsFiniteMeasureSzegoMeasure (γ : Measure ℝ) [IsFiniteMeasure γ] :
    IsFiniteMeasure (szegoMeasure γ) := by
  rw [szegoMeasure_def]; exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private lemma ofReal_half_mul_two : ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The symmetric Szegő lift `szegoMeasure γ` of a probability measure `γ` on `ℝ` is a probability
measure on `Circle`. -/
instance instIsProbabilityMeasureSzegoMeasure (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (szegoMeasure γ) where
  measure_univ := by
    rw [szegoMeasure_def, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.map_apply continuous_circleLiftPos.measurable MeasurableSet.univ,
      Measure.map_apply continuous_circleLiftNeg.measurable MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
      ofReal_half_mul_two]

/-- For every `μ : Measure Circle`, `szegoInvMeasure μ (Set.Icc (-2 : ℝ) 2)ᶜ = 0`. -/
theorem szegoInvMeasure_compl_Icc (μ : Measure Circle) :
    szegoInvMeasure μ (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [szegoInvMeasure_def,
    Measure.map_apply continuous_two_mul_re_circle.measurable isClosed_Icc.measurableSet.compl]
  have hemp : (fun z : Circle ↦ 2 * (z : ℂ).re) ⁻¹' (Set.Icc (-2 : ℝ) 2)ᶜ = ∅ := by
    ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_not]
    have hre : |(z : ℂ).re| ≤ 1 := by
      simpa [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
    obtain ⟨h1, h2⟩ := abs_le.mp hre; exact ⟨by linarith, by linarith⟩
  rw [hemp, measure_empty]

/-- For any Borel measure `γ` on `ℝ` supported on `[-2, 2]` (`γ (Set.Icc (-2) 2)ᶜ = 0`),
`szegoInvMeasure (szegoMeasure γ) = γ`. -/
theorem szegoInvMeasure_szegoMeasure {γ : Measure ℝ} (hγ : γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0) :
    szegoInvMeasure (szegoMeasure γ) = γ := by
  rw [szegoInvMeasure_def, szegoMeasure_def,
    map_smul_add _ _ _ continuous_two_mul_re_circle.measurable,
    Measure.map_map continuous_two_mul_re_circle.measurable continuous_circleLiftPos.measurable,
    Measure.map_map continuous_two_mul_re_circle.measurable continuous_circleLiftNeg.measurable]
  have hae_pos : ((fun z : Circle ↦ 2 * (z : ℂ).re) ∘ circleLiftPos) =ᵐ[γ] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Icc (-2 : ℝ) 2, mem_ae_iff.mpr hγ, fun _ hx ↦ two_mul_re_circleLiftPos hx⟩
  have hae_neg : ((fun z : Circle ↦ 2 * (z : ℂ).re) ∘ circleLiftNeg) =ᵐ[γ] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Icc (-2 : ℝ) 2, mem_ae_iff.mpr hγ, fun _ hx ↦ two_mul_re_circleLiftNeg hx⟩
  rw [Measure.map_congr hae_pos, Measure.map_congr hae_neg, Measure.map_id,
    ← two_smul ℝ≥0∞ γ, smul_smul, ofReal_half_mul_two, one_smul]

/-- Change-of-variables formula for `szegoMeasure γ`: whenever `γ (Set.Icc (-2) 2)ᶜ = 0` and
`g : ℝ → E` is `γ`-almost everywhere strongly measurable,
`∫ z : Circle, g (2 * (z : ℂ).re) ∂(szegoMeasure γ) = ∫ x : ℝ, g x ∂γ`. -/
theorem integral_comp_two_mul_re_szegoMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : Measure ℝ} (hγ : γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0)
    {g : ℝ → E} (hg : AEStronglyMeasurable g γ) :
    ∫ z : Circle, g (2 * (z : ℂ).re) ∂(szegoMeasure γ) = ∫ x : ℝ, g x ∂γ := by
  have hg' : AEStronglyMeasurable g ((szegoMeasure γ).map (fun z : Circle ↦ 2 * (z : ℂ).re)) := by
    rw [← szegoInvMeasure_def, szegoInvMeasure_szegoMeasure hγ]; exact hg
  rw [← integral_map continuous_two_mul_re_circle.aemeasurable hg',
    ← szegoInvMeasure_def, szegoInvMeasure_szegoMeasure hγ]

/-- Compatibility of `szegoInvMeasure` with formal moment functionals: for finite `μ` on `Circle`,
the polynomial moment functional of `szegoInvMeasure μ` equals
`szegoInvFunctional (circleLaurentFunctional μ)`. -/
theorem momentFunctional_szegoInvMeasure (μ : Measure Circle) [IsFiniteMeasure μ] :
    PaperLib.Polynomial.momentFunctional (fun k ↦ ∫ x : ℝ, (x : ℂ) ^ k ∂(szegoInvMeasure μ)) =
      LaurentPolynomial.szegoInvFunctional (circleLaurentFunctional μ) := by
  rw [PaperLib.Polynomial.linearMap_ext_X_pow]; intro k
  rw [PaperLib.Polynomial.momentFunctional_X_pow, szegoInvFunctional_apply,
    circleLaurentFunctional_eq_integral, szegoInvMeasure_def]
  have hcont : Continuous fun x : ℝ ↦ (x : ℂ) ^ k := Complex.continuous_ofReal.pow k
  rw [integral_map continuous_two_mul_re_circle.aemeasurable hcont.aestronglyMeasurable]
  congr 1; ext z
  rw [evalComplex_eval₂_T_add_T_neg z.coe_ne_zero, Polynomial.eval_pow, Polynomial.eval_X]
  have hz : (z : ℂ) + (z : ℂ)⁻¹ = ((2 * (z : ℂ).re : ℝ) : ℂ) := by
    simp [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.add_conj]
  rw [hz]

/-- If `μ : Measure Circle` is conjugation-invariant, then `circleLaurentFunctional μ` is
inversion-symmetric (`IsSymmetricFunctional`). -/
theorem isSymmetricFunctional_circleLaurentFunctional {μ : Measure Circle}
    (hμ : IsConjInvariantCircleMeasure μ) :
    LaurentPolynomial.IsSymmetricFunctional (circleLaurentFunctional μ) := by
  rw [LaurentPolynomial.isSymmetricFunctional_iff_int]; intro k
  rw [circleLaurentFunctional_T, circleLaurentFunctional_T]
  conv_lhs => rw [← isConjInvariantCircleMeasure_iff.mp hμ]
  rw [integral_map continuous_inv.aemeasurable (continuous_circle_zpow k).aestronglyMeasurable]
  congr 1; ext z; rw [Circle.coe_inv, inv_zpow, zpow_neg]

/-- If `μ : Measure Circle` is conjugation-invariant, every trigonometric moment
`circleLaurentFunctional μ (T k)` has zero imaginary part. -/
theorem im_circleLaurentFunctional_T_eq_zero {μ : Measure Circle}
    (hμ : IsConjInvariantCircleMeasure μ) (k : ℤ) :
    (circleLaurentFunctional μ (T k)).im = 0 := by
  have hsymm := LaurentPolynomial.isSymmetricFunctional_iff_int.mp
    (isSymmetricFunctional_circleLaurentFunctional hμ) k
  have hherm := isHermitianFunctional_circleLaurentFunctional μ k
  exact Complex.conj_eq_iff_im.mp (hherm.symm.trans hsymm.symm)

private lemma integrable_of_continuous_of_compl_Icc_zero {E : Type*} [NormedAddCommGroup E]
    {γ : Measure ℝ} [IsFiniteMeasure γ] (hγ : γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0)
    {f : ℝ → E} (hf : Continuous f) : Integrable f γ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hf.continuousOn
  have hae : ∀ᵐ x : ℝ ∂γ, x ∈ Set.Icc (-2 : ℝ) 2 := mem_ae_iff.mpr hγ
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono fun x hx ↦ hC x hx)

private lemma momentFunctional_real_eq_integral {γ : Measure ℝ} [IsFiniteMeasure γ]
    (hγ : γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0) (q : ℂ[X]) :
    PaperLib.Polynomial.momentFunctional (fun k ↦ ∫ x : ℝ, (x : ℂ) ^ k ∂γ) q =
      ∫ x : ℝ, q.eval (x : ℂ) ∂γ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    have hp_int : Integrable (fun x : ℝ ↦ p.eval (x : ℂ)) γ :=
      integrable_of_continuous_of_compl_Icc_zero hγ (p.continuous.comp Complex.continuous_ofReal)
    have hr_int : Integrable (fun x : ℝ ↦ r.eval (x : ℂ)) γ :=
      integrable_of_continuous_of_compl_Icc_zero hγ (r.continuous.comp Complex.continuous_ofReal)
    simp only [map_add, Polynomial.eval_add]; rw [hp, hr, integral_add hp_int hr_int]
  | monomial n c => rw [PaperLib.Polynomial.momentFunctional_monomial, ← integral_const_mul]; simp

/-- Compatibility of `szegoMeasure` with formal moment functionals: for finite `γ` on `ℝ`
supported on `[-2, 2]`, `circleLaurentFunctional (szegoMeasure γ)` equals `szegoFunctional` of the
polynomial moment functional of `γ`. -/
theorem circleLaurentFunctional_szegoMeasure {γ : Measure ℝ} [IsFiniteMeasure γ]
    (hγ : γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0) :
    circleLaurentFunctional (szegoMeasure γ) =
      LaurentPolynomial.szegoFunctional
        (PaperLib.Polynomial.momentFunctional (fun k ↦ ∫ x : ℝ, (x : ℂ) ^ k ∂γ)) := by
  rw [LaurentPolynomial.linearMap_ext_T]; intro k
  rw [LaurentPolynomial.szegoFunctional_T, momentFunctional_real_eq_integral hγ]
  have hcont : Continuous fun x : ℝ ↦ (Polynomial.Chebyshev.C ℂ k).eval (x : ℂ) :=
    (Polynomial.Chebyshev.C ℂ k).continuous.comp Complex.continuous_ofReal
  rw [← integral_comp_two_mul_re_szegoMeasure hγ hcont.aestronglyMeasurable]
  have heq : (fun z : Circle ↦ (Polynomial.Chebyshev.C ℂ k).eval ((2 * (z : ℂ).re : ℝ) : ℂ)) =
      fun z : Circle ↦ (T k + T (-k) : ℂ[T;T⁻¹]).evalComplex (z : ℂ) := by
    ext z
    have hz : ((2 * (z : ℂ).re : ℝ) : ℂ) = (z : ℂ) + (z : ℂ)⁻¹ := by
      simp [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.add_conj]
    rw [hz, ← evalComplex_eval₂_T_add_T_neg z.coe_ne_zero, Polynomial.Chebyshev.eval₂_C_add_T_neg]
  rw [heq, ← circleLaurentFunctional_eq_integral, map_add]
  have hsymm := LaurentPolynomial.isSymmetricFunctional_iff_int.mp
    (isSymmetricFunctional_circleLaurentFunctional (isConjInvariantCircleMeasure_szegoMeasure γ)) k
  rw [← hsymm, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- Inverse measure-theoretic Szegő bijection on `Circle`: for every finite conjugation-invariant
Borel measure `μ` on `Circle`, `szegoMeasure (szegoInvMeasure μ) = μ`. -/
theorem szegoMeasure_szegoInvMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsConjInvariantCircleMeasure μ) : szegoMeasure (szegoInvMeasure μ) = μ := by
  apply Measure.ext_of_forall_integral_zpow_eq; intro k
  rw [← circleLaurentFunctional_T, ← circleLaurentFunctional_T]
  refine DFunLike.congr_fun ?_ (T k)
  rw [circleLaurentFunctional_szegoMeasure (szegoInvMeasure_compl_Icc μ),
    momentFunctional_szegoInvMeasure,
    LaurentPolynomial.szegoFunctional_szegoInvFunctional
      (isSymmetricFunctional_circleLaurentFunctional hμ)]

end SzegoMeasure
end MeasureTheory

/-! ### 6. Sharpness Witnesses -/

section Witnesses
namespace LaurentPolynomial
/-- Sharpness witness for `LaurentPolynomial.evalComplex_mul`: at `z = 0`, `evalComplex` is not
multiplicative on `ℂ[T;T⁻¹]` (realized by `p = T 1` and `q = T (-1)`). -/
theorem exists_not_evalComplex_mul_at_zero :
    ∃ p q : ℂ[T;T⁻¹], (p * q).evalComplex 0 ≠ p.evalComplex 0 * q.evalComplex 0 := by
  refine ⟨T 1, T (-1), ?_⟩
  rw [← T_add, add_neg_cancel, T_zero, evalComplex_one, evalComplex_T, evalComplex_T]; norm_num

end LaurentPolynomial

namespace MeasureTheory
@[simp, grind =] theorem coe_circleLiftPos_zero : (circleLiftPos 0 : ℂ) = Complex.I := by
  rw [circleLiftPos_def]; apply Complex.ext <;> norm_num

@[simp, grind =] theorem coe_circleLiftNeg_zero : (circleLiftNeg 0 : ℂ) = -Complex.I := by
  rw [circleLiftNeg_def, Circle.coe_inv_eq_conj, coe_circleLiftPos_zero, Complex.conj_I]

/-- The interior point `0 ∈ (-2, 2)` lifts to two distinct points on `Circle`. -/
theorem circleLiftPos_zero_ne_circleLiftNeg_zero : circleLiftPos 0 ≠ circleLiftNeg 0 := by
  intro h; have hc := congrArg (fun z : Circle ↦ (z : ℂ).im) h; simp at hc; linarith

@[simp, grind =] theorem circleLiftPos_two : circleLiftPos 2 = 1 := by
  apply Circle.ext; rw [circleLiftPos_def, Circle.coe_one]; apply Complex.ext <;> norm_num

@[simp, grind =] theorem circleLiftNeg_two : circleLiftNeg 2 = 1 := by
  rw [circleLiftNeg_def, circleLiftPos_two, inv_one]

/-- Benchmark witness at `0 ∈ (-2, 2)`: `szegoMeasure (Measure.dirac 0)` splits equally between
`circleLiftPos 0` (`i`) and `circleLiftNeg 0` (`-i`). -/
theorem szegoMeasure_dirac_zero :
    szegoMeasure (Measure.dirac (0 : ℝ)) =
      ENNReal.ofReal (1 / 2 : ℝ) •
        (Measure.dirac (circleLiftPos 0) + Measure.dirac (circleLiftNeg 0)) := by
  rw [szegoMeasure_def, Measure.map_dirac' continuous_circleLiftPos.measurable,
    Measure.map_dirac' continuous_circleLiftNeg.measurable]

/-- Benchmark witness at `2 ∈ [-2, 2]`: `szegoMeasure (Measure.dirac 2) = Measure.dirac 1`. -/
theorem szegoMeasure_dirac_two :
    szegoMeasure (Measure.dirac (2 : ℝ)) = Measure.dirac (1 : Circle) := by
  rw [szegoMeasure_def, Measure.map_dirac' continuous_circleLiftPos.measurable,
    Measure.map_dirac' continuous_circleLiftNeg.measurable, circleLiftPos_two, circleLiftNeg_two,
    ← two_smul ℝ≥0∞ (Measure.dirac (1 : Circle)), smul_smul, ofReal_half_mul_two, one_smul]

/-- Distinctness witness: `szegoMeasure (Measure.dirac 0) ≠ szegoMeasure (Measure.dirac 2)`. -/
theorem szegoMeasure_dirac_zero_ne_dirac_two :
    szegoMeasure (Measure.dirac (0 : ℝ)) ≠ szegoMeasure (Measure.dirac (2 : ℝ)) := by
  intro h; have hinv := congrArg szegoInvMeasure h
  rw [szegoInvMeasure_szegoMeasure (by simp), szegoInvMeasure_szegoMeasure (by simp)] at hinv
  have hm := congrArg (fun ν : Measure ℝ ↦ ν {0}) hinv; simp at hm

/-- Negative witness: `Measure.dirac (circleLiftPos 0)` is not conjugation-invariant. -/
theorem not_isConjInvariantCircleMeasure_dirac_circleLiftPos_zero :
    ¬ IsConjInvariantCircleMeasure (Measure.dirac (circleLiftPos 0)) := by
  rw [isConjInvariantCircleMeasure_iff, Measure.map_dirac' continuous_inv.measurable]
  intro h; have hm := congrArg (fun ν : Measure Circle ↦ ν {circleLiftPos 0}) h
  have hne : circleLiftNeg 0 ≠ circleLiftPos 0 := circleLiftPos_zero_ne_circleLiftNeg_zero.symm
  rw [← circleLiftNeg_def, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at hm
  simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hm

/-- Sharpness witness: without `IsConjInvariantCircleMeasure μ`,
`szegoMeasure (szegoInvMeasure μ)` need not equal `μ` (realized by `μ = Measure.dirac i`). -/
theorem szegoMeasure_szegoInvMeasure_dirac_circleLiftPos_zero_ne :
    szegoMeasure (szegoInvMeasure (Measure.dirac (circleLiftPos 0))) ≠
      Measure.dirac (circleLiftPos 0) :=
  fun h ↦ not_isConjInvariantCircleMeasure_dirac_circleLiftPos_zero
    (h ▸ isConjInvariantCircleMeasure_szegoMeasure _)

/-- Sharpness witness: without `γ (Set.Icc (-2) 2)ᶜ = 0`, `szegoInvMeasure (szegoMeasure γ)`
need not equal `γ` (realized by `γ = Measure.dirac 3`). -/
theorem szegoInvMeasure_szegoMeasure_dirac_three_ne :
    szegoInvMeasure (szegoMeasure (Measure.dirac (3 : ℝ))) ≠ Measure.dirac (3 : ℝ) := by
  intro h; have hc := szegoInvMeasure_compl_Icc (szegoMeasure (Measure.dirac (3 : ℝ)))
  rw [h, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl] at hc
  have hmem : (3 : ℝ) ∈ (Set.Icc (-2 : ℝ) 2)ᶜ := by simp; norm_num
  simp [hmem] at hc

end MeasureTheory
end Witnesses
end
