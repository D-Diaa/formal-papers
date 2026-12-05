module

public import PaperLib.Algebra.CharP.Derivation
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Tensor

import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Algebraic Module Connections, Katz's `p`-Curvature, and Cartier's Formula

Let `R` be a commutative ring, let `A` be a commutative `R`-algebra, and let `E` be an `A`-module
forming a scalar tower over `R → A`. An algebraic `R`-connection on `E` over `A / R` is defined
directly as a `LieRinehartAlgebra.Connection` over `(A, Derivation R A A)`, assigning an
`R`-linear endomorphism `conn D : Module.End R E` to each derivation `D : Derivation R A A`,
`A`-linearly in `D` and satisfying the Leibniz rule on `A`-scalar multiples. In prime
characteristic `p`, Katz's `p`-curvature `(conn D) ^ p - conn (D.powExpChar p)` cancels all
Leibniz and Hochschild scalar correction terms to become unconditionally `A`-linear on `E` and
Frobenius-`p`-semilinear in `D`, pairwise commuting when `conn` is integrable and evaluating to
`(D x₀) ^ p • LinearMap.id` on exact `1`-form connections `d + d x₀`.

## Main declarations

* `AlgebraicGeometry.ModuleConnection`, `AlgebraicGeometry.ModuleConnection.IsIntegrable`,
  `AlgebraicGeometry.ModuleConnection.equivLieRinehartConnection`,
  `AlgebraicGeometry.ModuleConnection.isIntegrable_iff_isFlat`,
  `AlgebraicGeometry.ModuleConnection.ofLinearEquiv`,
  `AlgebraicGeometry.ModuleConnection.trivialConnection`,
  `AlgebraicGeometry.ModuleConnection.exactOneFormConnection`: algebraic `R`-connections,
  integrability, the Lie–Rinehart dictionary, transport along `A`-linear equivalences, and
  canonical rank-one models.
* `AlgebraicGeometry.ModuleConnection.rawPCurvature`,
  `AlgebraicGeometry.ModuleConnection.nabla_pow_prime_smul`,
  `AlgebraicGeometry.ModuleConnection.rawPCurvature_smul`,
  `AlgebraicGeometry.ModuleConnection.pCurvature`,
  `AlgebraicGeometry.ModuleConnection.pCurvature_smul`,
  `AlgebraicGeometry.ModuleConnection.pCurvature_add_of_lie_eq_zero`: Katz's `p`-curvature,
  iterated prime Leibniz rule, unconditional `A`-linearity, `p`-semilinearity, and additivity on
  commuting derivations.
* `AlgebraicGeometry.ModuleConnection.commute_rawPCurvature_nabla`,
  `AlgebraicGeometry.ModuleConnection.commute_pCurvature`,
  `AlgebraicGeometry.ModuleConnection.lie_pCurvature`,
  `AlgebraicGeometry.ModuleConnection.pCurvature_trivialConnection`,
  `AlgebraicGeometry.ModuleConnection.pCurvature_exactOneFormConnection`: integrable `p`-curvature
  commutativity and Cartier's exact-`1`-form `p`-curvature formula.
-/

@[expose] public section

namespace AlgebraicGeometry

section PrimeHelpers

open Polynomial

private theorem nsmul_prime_eq_zero_of_charP (A : Type*) {M : Type*} [Semiring A]
    [AddCommMonoid M] [Module A M] (p : ℕ) [CharP A p] (m : M) : p • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero A p, zero_smul]

private theorem add_pow_prime_of_commute {S : Type*} [Ring S] (p : ℕ) [hp : Fact p.Prime]
    (hpS : ∀ s : S, p • s = 0) {x y : S} (hxy : Commute x y) : (x + y) ^ p = x ^ p + y ^ p := by
  rw [hxy.add_pow', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases p with _ | p'
  · exact absurd rfl hp.out.ne_zero
  · rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, one_nsmul,
      Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero, one_nsmul]
    have hmid : ∑ i ∈ Finset.range p',
        (p' + 1).choose (i + 1) • (x ^ (i + 1) * y ^ (p' + 1 - (i + 1))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases hp.out.dvd_choose_self (Nat.succ_ne_zero i)
          (by rw [Finset.mem_range] at hi; omega) with ⟨q, hq⟩
        rw [hq, mul_comm, mul_nsmul, hpS]
    rw [hmid, zero_add, add_comm]

private theorem iterate_commutator_prime {S : Type*} [Ring S] (p : ℕ) [hp : Fact p.Prime]
    (hpS : ∀ s : S, p • s = 0) (x y : S) :
    ((fun z : S ↦ x * z - z * x)^[p]) y = x ^ p * y - y * x ^ p := by
  let Lx : Module.End ℤ S := LinearMap.mulLeft ℤ x
  let Rx : Module.End ℤ S := -LinearMap.mulRight ℤ x
  have hcomm : Commute Lx Rx := LinearMap.ext fun z ↦ by simp [Lx, Rx, mul_assoc]
  have hLx : ∀ (k : ℕ) (z : S), (Lx ^ k) z = x ^ k * z := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [pow_succ', _root_.mul_apply_eq_comp, ih]; simp [Lx, pow_succ', mul_assoc]
  have hRx : ∀ (k : ℕ) (z : S), (Rx ^ k) z = (-1 : ℤ) ^ k • (z * x ^ k) := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [pow_succ', _root_.mul_apply_eq_comp, ih]; simp [Rx, pow_succ, mul_assoc]
  rw [show (fun z : S ↦ x * z - z * x) = ⇑(Lx + Rx) from funext fun z ↦ by
      simp [Lx, Rx, sub_eq_add_neg], ← FunLike.coe_pow_eq_iterate,
    add_pow_prime_of_commute p (fun f ↦ LinearMap.ext fun z ↦ hpS (f z)) hcomm,
    LinearMap.add_apply, hLx p y, hRx p y]
  rcases hp.out.eq_two_or_odd' with hp2 | hodd
  · rw [hp2]; norm_num
    have h2 := hp2 ▸ hpS (y * x ^ 2)
    rw [two_nsmul] at h2; rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h2]
  · rw [Odd.neg_one_pow hodd, neg_one_zsmul, ← sub_eq_add_neg]

private theorem nsmul_eq_zero_of_lt_prime {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime]
    [CharP A p] {k : ℕ} (hk0 : 0 < k) (hkp : k < p) {a : A} (h : k • a = 0) : a = 0 := by
  have hcop : Nat.Coprime k p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
  have hbez := hcop.gcd_eq_one ▸ Nat.gcd_eq_gcd_ab k p
  have h1 : ((1 : ℤ) : A) * a = 0 := by
    rw [show (1 : ℤ) = (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p from by
        exact_mod_cast hbez]
    push_cast
    have hka : (k : A) * a = 0 := by rwa [← smul_eq_mul, Nat.cast_smul_eq_nsmul]
    linear_combination Nat.gcdA k p * hka + (a * (Nat.gcdB k p : A)) * CharP.cast_eq_zero A p
  simpa using h1

private noncomputable def mapCoeffsLinear {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Module.End R A[X] :=
  (PolynomialModule.equivPolynomial (R := R) (S := A)).toLinearMap ∘ₗ
    PolynomialModule.map R (D : A →ₗ[R] A) ∘ₗ
    (PolynomialModule.equivPolynomial (R := R) (S := A)).symm.toLinearMap

private theorem mapCoeffsLinear_monomial {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (a : A) :
    mapCoeffsLinear D (monomial n a) = monomial n (D a) := by simp [mapCoeffsLinear]

private theorem coeff_mapCoeffsLinear {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (P : A[X]) (n : ℕ) :
    (mapCoeffsLinear D P).coeff n = D (P.coeff n) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    rw [mapCoeffsLinear_monomial]; rcases eq_or_ne m n with rfl | hmn <;> simp [coeff_monomial, *]

private theorem eval_one_mapCoeffsLinear {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (P : A[X]) : (mapCoeffsLinear D P).eval 1 = D (P.eval 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, eval_add, hp, hq]
  | monomial n a => simp [mapCoeffsLinear_monomial]

private theorem mapCoeffsLinear_add_mulLeft_CX_pow_prime_one {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (u : A) :
    (((mapCoeffsLinear D + LinearMap.mulLeft R (C u * X) : Module.End R A[X]) ^ p) (1 : A[X])) =
      C ((D : A → A)^[p - 1] u) * X + C (u ^ p) * X ^ p := by
  set dCoeff : Module.End R A[X] := mapCoeffsLinear D
  set dPoly : Module.End R A[X] := (Polynomial.derivative' (R := A)).toLinearMap.restrictScalars R
  set M : Module.End R A[X] := dCoeff + LinearMap.mulLeft R (C u * X)
  have hcomm_d : dCoeff * dPoly = dPoly * dCoeff := by
    refine LinearMap.ext fun P ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [_root_.mul_apply_eq_comp, dCoeff, dPoly, coeff_mapCoeffsLinear,
      LinearMap.restrictScalars_apply, Derivation.coeFn_coe, Polynomial.derivative'_apply,
      coeff_derivative]
    rw [show (↑n : A) + 1 = ((n + 1 : ℕ) : A) by push_cast; ring, ← nsmul_eq_mul', map_nsmul,
      nsmul_eq_mul']
  have had_dPoly : M * dPoly - dPoly * M = -LinearMap.mulLeft R (C u) := LinearMap.ext fun P ↦ by
    have hcd : (dCoeff * dPoly) P = (dPoly * dCoeff) P := LinearMap.congr_fun hcomm_d P
    simp only [M, add_mul, mul_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      hcd]
    simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, dPoly,
      LinearMap.restrictScalars_apply, Derivation.coeFn_coe, Polynomial.derivative'_apply]
    rw [derivative_mul, derivative_C_mul, derivative_X, mul_one]; ring
  have had_C : ∀ a : A, M * LinearMap.mulLeft R (C a) - LinearMap.mulLeft R (C a) * M =
      LinearMap.mulLeft R (C (D a)) := fun a ↦ by
    refine LinearMap.ext fun P ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    simp only [M, add_mul, mul_add, LinearMap.sub_apply, LinearMap.add_apply,
      _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, dCoeff, coeff_sub, coeff_add,
      coeff_mapCoeffsLinear, coeff_C_mul, D.leibniz, smul_eq_mul]
    rw [show C u * X * (C a * P) = C a * (C u * X * P) by ring, coeff_C_mul]; ring
  have had_iter : ∀ k : ℕ, ((fun f : Module.End R A[X] ↦ M * f - f * M)^[k + 1]) dPoly =
      -LinearMap.mulLeft R (C ((D : A → A)^[k] u)) := fun k ↦ by
    induction k with
    | zero => simpa using had_dPoly
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ← had_C]
      refine LinearMap.ext fun P ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, _root_.mul_apply_eq_comp, map_neg]; abel
  have hpEnd : ∀ f : Module.End R A[X], p • f = 0 := fun f ↦ by
    refine LinearMap.ext fun P ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    rw [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, nsmul_prime_eq_zero_of_charP A p,
      LinearMap.zero_apply, coeff_zero]
  have had_p :
      M ^ p * dPoly - dPoly * M ^ p = -LinearMap.mulLeft R (C ((D : A → A)^[p - 1] u)) := by
    have h := iterate_commutator_prime p hpEnd M dPoly
    conv_lhs at h => rw [(Nat.sub_add_cancel hp.out.one_le).symm]
    rw [had_iter (p - 1)] at h; exact h.symm
  have hderivP : ((M ^ p) 1).derivative = C ((D : A → A)^[p - 1] u) := by
    simpa only [LinearMap.sub_apply, LinearMap.neg_apply, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply, dPoly, LinearMap.restrictScalars_apply, Derivation.coeFn_coe,
      Polynomial.derivative'_apply, derivative_one, map_zero, zero_sub, mul_one, neg_inj] using
        LinearMap.congr_fun had_p 1
  have hcoeff_top : ∀ k : ℕ, (∀ n : ℕ, k < n → ((M ^ k) 1).coeff n = 0) ∧
      ((M ^ k) 1).coeff k = u ^ k := fun k ↦ by
    induction k with
    | zero => exact ⟨fun n hn ↦ by simp [coeff_one, hn.ne'], by simp⟩
    | succ k ih =>
      have hsucc : (M ^ (k + 1)) 1 = dCoeff ((M ^ k) 1) + C u * X * (M ^ k) 1 := by
        rw [pow_succ', _root_.mul_apply_eq_comp]; rfl
      refine ⟨fun n hn ↦ ?_, ?_⟩
      · rcases n with _ | n
        · omega
        · rw [hsucc, coeff_add, coeff_mapCoeffsLinear, ih.1 (n + 1) (by omega), D.map_zero,
            zero_add, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, ih.1 n (by omega), mul_zero]
      · rw [hsucc, coeff_add, coeff_mapCoeffsLinear, ih.1 (k + 1) (Nat.lt_succ_self k), D.map_zero,
          zero_add, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, ih.2, pow_succ']
  have hcoeff0 : ((M ^ p) 1).coeff 0 = 0 := by
    have h0 : ∀ k : ℕ, 0 < k → ((M ^ k) 1).coeff 0 = 0 := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp]
        change (dCoeff ((M ^ k) 1) + C u * X * (M ^ k) 1).coeff 0 = 0
        rw [coeff_add, coeff_mapCoeffsLinear, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X_zero,
          mul_zero, add_zero]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [ih (Nat.pos_of_ne_zero hk0), D.map_zero]
    exact h0 p hp.out.pos
  ext n
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hcoeff0, hp.out.ne_zero.symm]
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hd0 := congrArg (fun Q : A[X] ↦ Q.coeff 0) hderivP
      simp only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, coeff_C_zero] at hd0
      simp [hd0, hp.out.ne_one.symm]
    · rcases lt_trichotomy n p with hnp | rfl | hpn
      · rcases n with _ | m
        · exact absurd rfl hn0
        · have hm0 : m ≠ 0 := by omega
          have hd := congrArg (fun Q : A[X] ↦ Q.coeff m) hderivP
          rw [coeff_derivative, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hm0] at hd
          have hd' : (m + 1) • ((M ^ p) 1).coeff (m + 1) = 0 := by
            rw [nsmul_eq_mul']; simpa only [Nat.cast_add, Nat.cast_one] using hd
          simp [nsmul_eq_zero_of_lt_prime p (Nat.succ_pos m) hnp hd', hm0, hnp.ne]
      · simp [(hcoeff_top n).2, hn1.symm]
      · simp [(hcoeff_top p).1 n hpn, hn1.symm, hpn.ne']

private theorem add_mulLeft_pow_prime_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (u : A) :
    (((D : Module.End R A) + LinearMap.mulLeft R u) ^ p) 1 = u ^ p + (D : A → A)^[p - 1] u := by
  set M : Module.End R A[X] := mapCoeffsLinear D + LinearMap.mulLeft R (C u * X)
  have heval : ∀ k : ℕ, ((M ^ k) 1).eval 1 =
      (((D : Module.End R A) + LinearMap.mulLeft R u) ^ k) 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ', _root_.mul_apply_eq_comp, ← ih]
      change (mapCoeffsLinear D ((M ^ k) 1) + C u * X * (M ^ k) 1).eval 1 =
        D (((M ^ k) 1).eval 1) + u * ((M ^ k) 1).eval 1
      rw [eval_add, eval_one_mapCoeffsLinear, eval_mul, eval_mul, eval_C, eval_X, mul_one]
  rw [← heval p, mapCoeffsLinear_add_mulLeft_CX_pow_prime_one p D u]; simp [add_comm]

private def smulEnd (R : Type*) {A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E] (a : A) : Module.End R E :=
  (LinearMap.lsmul A E a).restrictScalars R

private theorem hochschild_pow_prime_apply {R A E : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (L : Module.End R E)
    (hleib : ∀ (a : A) (e : E), L (a • e) = D a • e + a • L e) (c : A) (e : E) :
    (((smulEnd R c * L : Module.End R E) ^ p) e) =
      c ^ p • (L ^ p) e + (((c • D : Derivation R A A) : A → A)^[p - 1] c) • L e := by
  set M : Module.End R A[X] := mapCoeffsLinear (c • D) + LinearMap.mulLeft R (C c * X)
  let g : ℕ → A → E := fun n a ↦ a • (L ^ n) e
  have hadd : ∀ f₁ f₂ : A[X], (f₁ + f₂).sum g = f₁.sum g + f₂.sum g :=
    fun f₁ f₂ ↦
      sum_add_index f₁ f₂ g (fun _ ↦ zero_smul A _) (fun _ _ _ ↦ add_smul _ _ _)
  have hstep : ∀ P : A[X],
      (smulEnd R c * L : Module.End R E) (P.sum g) = (M P).sum g := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [hadd p q, map_add, hp, hq, map_add, hadd]
    | monomial n a =>
      rw [sum_monomial_index (hf := zero_smul A _), _root_.mul_apply_eq_comp, smulEnd,
        LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
      dsimp only [g]
      rw [hleib, smul_add, smul_smul, smul_smul,
        ← _root_.mul_apply_eq_comp (f := L) (g := L ^ n), ← pow_succ']
      simp only [M, LinearMap.add_apply, LinearMap.mulLeft_apply, mapCoeffsLinear_monomial,
        smul_apply, smul_eq_mul]
      rw [show C c * X * monomial n a = monomial (n + 1) (c * a) by
          rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul]; ring,
        hadd, sum_monomial_index (hf := zero_smul A _), sum_monomial_index (hf := zero_smul A _)]
  have hk : ∀ k : ℕ,
      (((smulEnd R c * L : Module.End R E) ^ k) e) = ((M ^ k) 1).sum g := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self, ← C_1,
        sum_C_index (zero_smul A _)]; simp [g]
    | succ k ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, hstep ((M ^ k) 1),
        ← _root_.mul_apply_eq_comp (f := M), ← pow_succ']
  rw [hk p, mapCoeffsLinear_add_mulLeft_CX_pow_prime_one p (c • D) c, hadd]
  rw [show C (((c • D : Derivation R A A) : A → A)^[p - 1] c) * X =
        monomial 1 (((c • D : Derivation R A A) : A → A)^[p - 1] c) by
      rw [← C_mul_X_pow_eq_monomial, pow_one],
    C_mul_X_pow_eq_monomial, sum_monomial_index (hf := zero_smul A _),
    sum_monomial_index (hf := zero_smul A _)]; simp [g, add_comm]
end PrimeHelpers

/-! ### Algebraic module connections, Lie–Rinehart dictionary, and canonical rank-one models -/

/-- An algebraic `R`-connection on an `A`-module `E` over a commutative `R`-algebra `A`,
defined directly as a `LieRinehartAlgebra.Connection` over the derivation Lie–Rinehart algebra
`(A, Derivation R A A)`. -/
abbrev ModuleConnection (R A E : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] : Type _ :=
  LieRinehartAlgebra.Connection R A (Derivation R A A) E

namespace ModuleConnection

section Basic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E]

/-- An algebraic `R`-connection `conn` is integrable (or flat) if
`conn ⁅D₁, D₂⁆ = ⁅conn D₁, conn D₂⁆` in `Module.End R E` for all
`D₁, D₂ : Derivation R A A`. -/
def IsIntegrable (conn : ModuleConnection R A E) : Prop :=
  ∀ D₁ D₂ : Derivation R A A, conn ⁅D₁, D₂⁆ = ⁅conn D₁, conn D₂⁆

/-- Definitional unfolding of `ModuleConnection.IsIntegrable`. -/
theorem isIntegrable_def (conn : ModuleConnection R A E) :
    conn.IsIntegrable =
      (∀ D₁ D₂ : Derivation R A A, conn ⁅D₁, D₂⁆ = ⁅conn D₁, conn D₂⁆) := rfl

/-- Characterization of `ModuleConnection.IsIntegrable` as preservation of Lie brackets. -/
@[grind =] theorem isIntegrable_iff (conn : ModuleConnection R A E) :
    conn.IsIntegrable ↔
      ∀ D₁ D₂ : Derivation R A A, conn ⁅D₁, D₂⁆ = ⁅conn D₁, conn D₂⁆ := Iff.rfl

variable (R A E) in
/-- Canonical bijection between algebraic `R`-connections on `E` over `A / R` and Lie–Rinehart
connections on `E` over `(A, Derivation R A A)`. -/
def equivLieRinehartConnection :
    ModuleConnection R A E ≃ LieRinehartAlgebra.Connection R A (Derivation R A A) E :=
  Equiv.refl _

/-- Evaluation of `ModuleConnection.equivLieRinehartConnection` on a derivation and section. -/
@[simp, grind =] theorem equivLieRinehartConnection_apply (conn : ModuleConnection R A E)
    (D : Derivation R A A) (e : E) : equivLieRinehartConnection R A E conn D e = conn D e := rfl

/-- Evaluation of `(ModuleConnection.equivLieRinehartConnection R A E).symm` on a derivation and
section. -/
@[simp, grind =] theorem equivLieRinehartConnection_symm_apply
    (conn : LieRinehartAlgebra.Connection R A (Derivation R A A) E) (D : Derivation R A A)
    (e : E) : (equivLieRinehartConnection R A E).symm conn D e = conn D e := rfl

/-- Integrability of `conn : ModuleConnection R A E` coincides with flatness of `conn` viewed as
a Lie–Rinehart connection over `(A, Derivation R A A)`. -/
@[grind =] theorem isIntegrable_iff_isFlat (conn : ModuleConnection R A E) :
    conn.IsIntegrable ↔ conn.IsFlat := by
  rw [isIntegrable_iff, LieRinehartAlgebra.Connection.isFlat_iff_map_lie]
  exact ⟨fun h D₁ D₂ e ↦ by simpa [Ring.lie_def] using LinearMap.congr_fun (h D₁ D₂) e,
    fun h D₁ D₂ ↦ LinearMap.ext fun e ↦ by simpa [Ring.lie_def] using h D₁ D₂ e⟩

variable [IsScalarTower R A E]

/-- Transport a `ModuleConnection R A E` along an `A`-linear equivalence `e : E ≃ₗ[A] E'`. -/
def ofLinearEquiv {E' : Type*} [AddCommGroup E'] [Module R E'] [Module A E']
    [IsScalarTower R A E'] (conn : ModuleConnection R A E) (e : E ≃ₗ[A] E') :
    ModuleConnection R A E' where
  toLinearMap := {
    toFun := fun D ↦
      (e.restrictScalars R).toLinearMap ∘ₗ conn D ∘ₗ (e.symm.restrictScalars R).toLinearMap
    map_add' := fun D₁ D₂ ↦ LinearMap.ext fun x ↦ by simp
    map_smul' := fun r D ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
        map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  map_smul_left' a D x := by simp
  leibniz' D a x := by simp [e.symm.map_smul, map_add, e.map_smul]

/-- Evaluation of `ModuleConnection.ofLinearEquiv` by conjugation along `e : E ≃ₗ[A] E'`. -/
@[simp, grind =] theorem ofLinearEquiv_apply {E' : Type*} [AddCommGroup E'] [Module R E']
    [Module A E'] [IsScalarTower R A E'] (conn : ModuleConnection R A E) (e : E ≃ₗ[A] E')
    (D : Derivation R A A) (x : E') : conn.ofLinearEquiv e D x = e (conn D (e.symm x)) := rfl

/-- Transport of a `ModuleConnection` along `LinearEquiv.refl A E` is the identity. -/
@[simp, grind =] theorem ofLinearEquiv_refl (conn : ModuleConnection R A E) :
    conn.ofLinearEquiv (LinearEquiv.refl A E) = conn := by ext D e; rfl

/-- Transport along a composite `A`-linear equivalence `e₁.trans e₂` equals iterated transport. -/
theorem ofLinearEquiv_trans {E' E'' : Type*} [AddCommGroup E'] [Module R E'] [Module A E']
    [IsScalarTower R A E'] [AddCommGroup E''] [Module R E''] [Module A E''] [IsScalarTower R A E'']
    (conn : ModuleConnection R A E) (e₁ : E ≃ₗ[A] E') (e₂ : E' ≃ₗ[A] E'') :
    conn.ofLinearEquiv (e₁.trans e₂) = (conn.ofLinearEquiv e₁).ofLinearEquiv e₂ := by
  ext D x; rfl

/-- Transport along `e : E ≃ₗ[A] E'` preserves and reflects `ModuleConnection.IsIntegrable`. -/
@[simp, grind =] theorem isIntegrable_ofLinearEquiv_iff {E' : Type*} [AddCommGroup E']
    [Module R E'] [Module A E'] [IsScalarTower R A E'] (conn : ModuleConnection R A E)
    (e : E ≃ₗ[A] E') : (conn.ofLinearEquiv e).IsIntegrable ↔ conn.IsIntegrable := by
  refine ⟨fun h D₁ D₂ ↦ LinearMap.ext fun x ↦ ?_,
    fun h D₁ D₂ ↦ LinearMap.ext fun y ↦ ?_⟩
  · have hlie := LinearMap.congr_fun (h D₁ D₂) (e x)
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, ofLinearEquiv_apply,
      e.symm_apply_apply, ← map_sub] at hlie
    exact e.injective hlie
  · have hlie := LinearMap.congr_fun (h D₁ D₂) (e.symm y)
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, ofLinearEquiv_apply,
      e.symm_apply_apply] at hlie ⊢
    rw [hlie, map_sub]

variable (R A) in
/-- The canonical trivial connection `D ↦ D` on the rank-one module `A` over `A / R`, realized as
`LieRinehartAlgebra.Connection.self`. -/
def trivialConnection : ModuleConnection R A A :=
  LieRinehartAlgebra.Connection.self

/-- Evaluation of `ModuleConnection.trivialConnection` on a derivation `D` and element `a`. -/
@[simp, grind =] theorem trivialConnection_apply (D : Derivation R A A) (a : A) :
    trivialConnection R A D a = D a := rfl

/-- The canonical trivial connection `trivialConnection R A` is integrable. -/
theorem isIntegrable_trivialConnection : (trivialConnection R A).IsIntegrable :=
  (isIntegrable_iff_isFlat _).mpr LieRinehartAlgebra.Connection.isFlat_self

variable (R) in
/-- The rank-one exact-`1`-form connection `d + d x₀` on `A` over `A / R`, acting by
`(D, a) ↦ D x₀ * a + D a`. -/
def exactOneFormConnection (x₀ : A) : ModuleConnection R A A where
  toLinearMap := {
    toFun := fun D ↦ LinearMap.mulLeft R (D x₀) + D.toLinearMap
    map_add' := fun D₁ D₂ ↦ LinearMap.ext fun a ↦ by
      simp only [add_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        add_mul]; abel
    map_smul' := fun r D ↦ LinearMap.ext fun a ↦ by simp [Algebra.smul_def, mul_add] }
  map_smul_left' a D b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, smul_apply, smul_eq_mul]; ring
  leibniz' D a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.bracket_eq_fun, smul_eq_mul, D.leibniz]; ring

/-- Evaluation of `ModuleConnection.exactOneFormConnection` on a derivation `D` and element `a`. -/
@[simp, grind =] theorem exactOneFormConnection_apply (x₀ : A) (D : Derivation R A A) (a : A) :
    exactOneFormConnection R x₀ D a = D x₀ * a + D a := rfl

/-- Every exact-`1`-form connection `exactOneFormConnection R x₀` (`d + d x₀`) on `A` is
integrable. -/
theorem isIntegrable_exactOneFormConnection (x₀ : A) :
    (exactOneFormConnection R x₀).IsIntegrable := fun D₁ D₂ ↦ LinearMap.ext fun a ↦ by
  simp only [exactOneFormConnection_apply, Ring.lie_def, LinearMap.sub_apply,
    _root_.mul_apply_eq_comp, Derivation.commutator_apply, map_add, D₁.leibniz, D₂.leibniz,
    smul_eq_mul]; ring

end Basic

/-! ### Katz's `p`-curvature, unconditional `A`-linearity, and `p`-semilinearity -/

section RawPCurvature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E]
  (p : ℕ) [Fact p.Prime] [CharP A p]

/-- Raw `R`-linear `p`-curvature `(conn D) ^ p - conn (D.powExpChar p)` of `conn` along `D`. -/
def rawPCurvature (conn : ModuleConnection R A E) (D : Derivation R A A) : Module.End R E :=
  conn D ^ p - conn (D.powExpChar p)

/-- Definitional unfolding of `ModuleConnection.rawPCurvature`. -/
theorem rawPCurvature_def (conn : ModuleConnection R A E) (D : Derivation R A A) :
    conn.rawPCurvature p D = conn D ^ p - conn (D.powExpChar p) := rfl

/-- Evaluation of `ModuleConnection.rawPCurvature` on a section `e : E`. -/
@[simp, grind =] theorem rawPCurvature_apply (conn : ModuleConnection R A E) (D : Derivation R A A)
    (e : E) : conn.rawPCurvature p D e = (conn D ^ p) e - conn (D.powExpChar p) e := rfl

end RawPCurvature

section PCurvature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
  (p : ℕ) [Fact p.Prime] [CharP A p]

/-- **Iterated Leibniz rule at a prime `p`**: for any (not necessarily integrable) connection
`conn : ModuleConnection R A E` in prime characteristic `p`,
`(conn D ^ p) (a • e) = a • (conn D ^ p) e + (D.powExpChar p a) • e`. -/
theorem nabla_pow_prime_smul (conn : ModuleConnection R A E) (D : Derivation R A A)
    (a : A) (e : E) : (conn D ^ p) (a • e) = a • (conn D ^ p) e + (D.powExpChar p a) • e := by
  have had_one : ∀ b : A, conn D * smulEnd R b - smulEnd R b * conn D = smulEnd R (D b) :=
    fun b ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.sub_apply, _root_.mul_apply_eq_comp, smulEnd,
        LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, conn.leibniz,
        Derivation.bracket_eq_fun]; abel
  have had_iter : ∀ (k : ℕ) (b : A),
      ((fun f : Module.End R E ↦ conn D * f - f * conn D)^[k]) (smulEnd R b) =
        smulEnd R ((D : A → A)^[k] b) := fun k ↦ by
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b; rw [Function.iterate_succ_apply', ih, had_one, Function.iterate_succ_apply']
  have hp := had_iter p a
  rw [iterate_commutator_prime p
      (fun f ↦ LinearMap.ext fun x ↦ nsmul_prime_eq_zero_of_charP A p (f x))
      (conn D) (smulEnd R a),
    ← D.powExpChar_apply p a] at hp
  have he := LinearMap.congr_fun hp e
  simp only [LinearMap.sub_apply, _root_.mul_apply_eq_comp, smulEnd,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] at he
  rw [sub_eq_iff_eq_add] at he; rw [he, add_comm]

/-- **Katz's unconditional `A`-linearity of raw `p`-curvature**: without any integrability
assumption on `conn`, `conn.rawPCurvature p D (a • e) = a • conn.rawPCurvature p D e`. -/
theorem rawPCurvature_smul (conn : ModuleConnection R A E) (D : Derivation R A A)
    (a : A) (e : E) : conn.rawPCurvature p D (a • e) = a • conn.rawPCurvature p D e := by
  rw [rawPCurvature_apply, rawPCurvature_apply, conn.nabla_pow_prime_smul p D a e,
    conn.leibniz (D.powExpChar p) a e, Derivation.bracket_eq_fun, smul_sub]; abel

/-- Bundled `A`-linear `p`-curvature `conn.pCurvature p D : Module.End A E` of `conn` in prime
characteristic `p`. -/
def pCurvature (conn : ModuleConnection R A E) (D : Derivation R A A) : Module.End A E :=
  ⟨⟨conn.rawPCurvature p D, (conn.rawPCurvature p D).map_add⟩, conn.rawPCurvature_smul p D⟩

/-- Restricting scalars of `ModuleConnection.pCurvature` from `A` to `R` recovers
`ModuleConnection.rawPCurvature`. -/
@[simp, grind =] theorem restrictScalars_pCurvature (conn : ModuleConnection R A E)
    (D : Derivation R A A) : (conn.pCurvature p D).restrictScalars R = conn.rawPCurvature p D := rfl

/-- Evaluation of `ModuleConnection.pCurvature` on a section `e : E`. -/
@[simp, grind =] theorem pCurvature_apply (conn : ModuleConnection R A E) (D : Derivation R A A)
    (e : E) : conn.pCurvature p D e = (conn D ^ p) e - conn (D.powExpChar p) e := rfl

/-- Transport of `ModuleConnection.pCurvature` along an `A`-linear equivalence
`e : E ≃ₗ[A] E'`. -/
@[simp, grind =] theorem pCurvature_ofLinearEquiv {E' : Type*} [AddCommGroup E'] [Module R E']
    [Module A E'] [IsScalarTower R A E'] (conn : ModuleConnection R A E) (e : E ≃ₗ[A] E')
    (D : Derivation R A A) :
    (conn.ofLinearEquiv e).pCurvature p D =
      e.toLinearMap ∘ₗ conn.pCurvature p D ∘ₗ e.symm.toLinearMap := by
  have hk : ∀ (k : ℕ) (x : E'),
      ((conn.ofLinearEquiv e D) ^ k) x = e ((conn D ^ k) (e.symm x)) :=
    fun k ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', _root_.mul_apply_eq_comp, ofLinearEquiv_apply, ih, e.symm_apply_apply,
          ← _root_.mul_apply_eq_comp, ← pow_succ']
  refine LinearMap.ext fun x ↦ ?_
  rw [pCurvature_apply, hk p x, ofLinearEquiv_apply, ← map_sub, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, pCurvature_apply]

/-- **Katz's unconditional `p`-semilinearity of `p`-curvature**: for every (not necessarily
integrable) connection `conn : ModuleConnection R A E`, every `c : A`, and every
`D : Derivation R A A`, `conn.pCurvature p (c • D) = c ^ p • conn.pCurvature p D`. -/
@[simp, grind =] theorem pCurvature_smul (conn : ModuleConnection R A E) (c : A)
    (D : Derivation R A A) : conn.pCurvature p (c • D) = c ^ p • conn.pCurvature p D := by
  have hpow_der : (c • D).powExpChar p =
      c ^ p • D.powExpChar p + (((c • D : Derivation R A A) : A → A)^[p - 1] c) • D := by
    ext a
    have hsmulA : ((c • D : Derivation R A A) : Module.End R A) =
        smulEnd R c * (D : Module.End R A) := LinearMap.ext fun _ ↦ rfl
    have hleibA : ∀ x y : A,
        (D : Module.End R A) (x • y) = D x • y + x • (D : Module.End R A) y :=
      fun x y ↦ by simp only [Derivation.coeFn_coe, smul_eq_mul, D.leibniz]; ring
    have hA := hochschild_pow_prime_apply p D (D : Module.End R A) hleibA c a
    rw [← hsmulA, ← Derivation.toLinearMap_powExpChar (c • D) p,
      ← Derivation.toLinearMap_powExpChar D p] at hA
    simpa only [Derivation.coeFn_coe, add_apply, smul_apply] using hA
  have hsmulE : conn (c • D) = smulEnd R c * conn D :=
    LinearMap.ext fun e ↦ conn.map_smul_left c D e
  refine LinearMap.ext fun e ↦ ?_
  rw [pCurvature_apply, LinearMap.smul_apply, pCurvature_apply, hsmulE,
    hochschild_pow_prime_apply p D (conn D) (conn.leibniz D) c e, hpow_der, map_add,
    LinearMap.add_apply, conn.map_smul_left, conn.map_smul_left, smul_sub]
  abel

/-- Additivity of `ModuleConnection.pCurvature` on commuting derivations for an integrable
connection. -/
theorem pCurvature_add_of_lie_eq_zero {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    {D₁ D₂ : Derivation R A A} (hlie : ⁅D₁, D₂⁆ = 0) :
    conn.pCurvature p (D₁ + D₂) = conn.pCurvature p D₁ + conn.pCurvature p D₂ := by
  have hc_nabla : Commute (conn D₁) (conn D₂) := by
    rw [commute_iff_eq, ← sub_eq_zero]
    have h := hconn D₁ D₂
    rw [hlie, map_zero, Ring.lie_def] at h; exact h.symm
  have hc_der : Commute (D₁ : Module.End R A) (D₂ : Module.End R A) := by
    rw [commute_iff_eq, ← sub_eq_zero]
    exact LinearMap.ext fun a ↦ by
      simpa [Ring.lie_def, Derivation.commutator_apply] using
        congrArg (fun D : Derivation R A A ↦ D a) hlie
  have hder_add : (D₁ + D₂).powExpChar p = D₁.powExpChar p + D₂.powExpChar p := by
    ext a
    have hlin : ((D₁ + D₂).powExpChar p : Module.End R A) =
        (D₁.powExpChar p : Module.End R A) + (D₂.powExpChar p : Module.End R A) := by
      rw [Derivation.toLinearMap_powExpChar, Derivation.toLinearMap_powExpChar,
        Derivation.toLinearMap_powExpChar]
      exact add_pow_prime_of_commute p
        (fun f ↦ LinearMap.ext fun x ↦ nsmul_prime_eq_zero_of_charP A p (f x)) hc_der
    exact LinearMap.congr_fun hlin a
  refine LinearMap.ext fun e ↦ ?_
  rw [pCurvature_apply, map_add, add_pow_prime_of_commute p
      (fun f ↦ LinearMap.ext fun x ↦ nsmul_prime_eq_zero_of_charP A p (f x)) hc_nabla,
    hder_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    pCurvature_apply, pCurvature_apply]; abel

omit [IsScalarTower R A E] in
/-- For an integrable connection `conn`, every raw `p`-curvature operator `conn.rawPCurvature p D₁`
commutes with every covariant derivative `conn D₂` in `Module.End R E`. -/
theorem commute_rawPCurvature_nabla {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    (D₁ D₂ : Derivation R A A) : Commute (conn.rawPCurvature p D₁) (conn D₂) := by
  have had_der : ∀ (k : ℕ) (D : Derivation R A A),
      (((fun D' : Derivation R A A ↦ ⁅D₁, D'⁆)^[k]) D : Module.End R A) =
        ((fun f : Module.End R A ↦ (D₁ : Module.End R A) * f - f * (D₁ : Module.End R A))^[k])
          (D : Module.End R A) := fun k ↦ by
    induction k with
    | zero => intro D; rfl
    | succ k ih =>
      intro D; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have had_der_p :
      ((fun D' : Derivation R A A ↦ ⁅D₁, D'⁆)^[p]) D₂ = ⁅D₁.powExpChar p, D₂⁆ := by
    ext a
    have h1 := had_der p D₂
    rw [iterate_commutator_prime p
        (fun f ↦ LinearMap.ext fun x ↦ nsmul_prime_eq_zero_of_charP A p (f x))
        (D₁ : Module.End R A) (D₂ : Module.End R A),
      ← Derivation.toLinearMap_powExpChar D₁ p] at h1
    exact LinearMap.congr_fun h1 a
  have had_nabla : ∀ (k : ℕ) (D : Derivation R A A),
      conn (((fun D' : Derivation R A A ↦ ⁅D₁, D'⁆)^[k]) D) =
        ((fun g : Module.End R E ↦ conn D₁ * g - g * conn D₁)^[k]) (conn D) := fun k ↦ by
    induction k with
    | zero => intro D; rfl
    | succ k ih =>
      intro D
      rw [Function.iterate_succ_apply', hconn, Ring.lie_def, ih, Function.iterate_succ_apply']
  have h1 := had_nabla p D₂
  have hpE : ∀ g : Module.End R E, p • g = 0 := fun g ↦
    LinearMap.ext fun e ↦ nsmul_prime_eq_zero_of_charP A p (g e)
  rw [had_der_p, hconn, Ring.lie_def, iterate_commutator_prime p hpE (conn D₁) (conn D₂)] at h1
  rw [commute_iff_eq, rawPCurvature_def, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h1.symm

/-- Pairwise commutativity of `p`-curvature operators `conn.pCurvature p D₁` and
`conn.pCurvature p D₂` in `Module.End A E` for an integrable connection `conn`. -/
theorem commute_pCurvature {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    (D₁ D₂ : Derivation R A A) : Commute (conn.pCurvature p D₁) (conn.pCurvature p D₂) := by
  have hc_raw : Commute (conn.rawPCurvature p D₁) (conn.rawPCurvature p D₂) :=
    ((conn.commute_rawPCurvature_nabla p hconn D₁ D₂).pow_right p).sub_right
      (conn.commute_rawPCurvature_nabla p hconn D₁ (D₂.powExpChar p))
  rw [commute_iff_eq] at hc_raw ⊢
  exact LinearMap.ext fun e ↦ LinearMap.congr_fun hc_raw e

/-- Commutator form `⁅conn.pCurvature p D₁, conn.pCurvature p D₂⁆ = 0` in `Module.End A E` for
an integrable connection `conn`. -/
theorem lie_pCurvature {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    (D₁ D₂ : Derivation R A A) : ⁅conn.pCurvature p D₁, conn.pCurvature p D₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]; exact conn.commute_pCurvature p hconn D₁ D₂

/-- The `p`-curvature of `trivialConnection R A` vanishes identically. -/
@[simp, grind =] theorem pCurvature_trivialConnection (D : Derivation R A A) :
    (trivialConnection R A).pCurvature p D = 0 := by
  refine LinearMap.ext fun a ↦ ?_
  have htriv : trivialConnection R A D = (D : Module.End R A) := rfl
  rw [pCurvature_apply, htriv, ← Derivation.toLinearMap_powExpChar D p, trivialConnection_apply,
    Derivation.coeFn_coe, sub_self, LinearMap.zero_apply]

/-- **Cartier's exact-`1`-form `p`-curvature formula (applied form)**: for every `x₀ : A`,
`D : Derivation R A A`, and `a : A` in prime characteristic `p`,
`(exactOneFormConnection R x₀).pCurvature p D a = (D x₀) ^ p * a`. -/
theorem pCurvature_exactOneFormConnection_apply (x₀ : A) (D : Derivation R A A) (a : A) :
    (exactOneFormConnection R x₀).pCurvature p D a = (D x₀) ^ p * a := by
  have h1 : (exactOneFormConnection R x₀).pCurvature p D 1 = (D x₀) ^ p := by
    have hnabla : exactOneFormConnection R x₀ D =
        (D : Module.End R A) + LinearMap.mulLeft R (D x₀) :=
      LinearMap.ext fun b ↦ by simp [exactOneFormConnection_apply, add_comm]
    have hd : (D.powExpChar p) x₀ = (D : A → A)^[p - 1] (D x₀) := by
      rw [Derivation.powExpChar_apply]
      conv_lhs =>
        rw [← Nat.sub_add_cancel (Fact.out : p.Prime).one_le, Function.iterate_succ_apply]
    rw [pCurvature_apply, hnabla, add_mulLeft_pow_prime_one p D (D x₀),
      exactOneFormConnection_apply, mul_one, (D.powExpChar p).map_one_eq_zero, add_zero, hd,
      add_sub_cancel_right]
  conv_lhs => rw [show a = a • (1 : A) from (mul_one a).symm]
  rw [LinearMap.map_smul, h1, smul_eq_mul, mul_comm]

/-- **Cartier's exact-`1`-form `p`-curvature formula**: over any commutative `R`-algebra `A` of
prime characteristic `p` and any `x₀ : A`,
`(exactOneFormConnection R x₀).pCurvature p D = (D x₀) ^ p • LinearMap.id` in
`Module.End A A`. -/
@[simp, grind =] theorem pCurvature_exactOneFormConnection (x₀ : A) (D : Derivation R A A) :
    (exactOneFormConnection R x₀).pCurvature p D = (D x₀) ^ p • LinearMap.id :=
  LinearMap.ext fun a ↦ by
    rw [pCurvature_exactOneFormConnection_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]

end PCurvature

end ModuleConnection

end AlgebraicGeometry
