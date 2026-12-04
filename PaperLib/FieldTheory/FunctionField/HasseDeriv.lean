module

public import PaperLib.Algebra.Polynomial.HasseWronskian
public import PaperLib.RingTheory.Etale.HigherDerivation
public import PaperLib.RingTheory.LaurentSeries.RingSubstitution
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative

import PaperLib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.ZMod.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Hasse--Schmidt Higher Derivations on Algebraic Function Fields

This module develops Hasse--Schmidt higher derivations `D = (D^(n))_{n ≥ 0}` on polynomial, formal
power-series, formal Laurent-series, and rational-function rings, constructs the canonical
Hasse--Schmidt higher derivation `Algebra.HigherDerivation.hasseDerivOfSeparating` with respect
to any separating element `x` of a field extension `F / k`, and establishes its local, kernel,
and Wronskian properties on algebraic function fields:

1. **Canonical Hasse--Schmidt derivations on series and rational functions**:
   `polynomialHasseDeriv`, `powerSeriesHasseDeriv`, `laurentSeriesHasseDeriv`,
   `ratFuncHasseDeriv`, and `restrictScalars` (in `Algebra.HigherDerivation`).
2. **Separating Hasse--Schmidt higher derivations on `F / k`**:
   `hasseDerivOfSeparating`, `eq_hasseDerivOfSeparating`, `algHom_hasseDerivOfSeparating`,
   `hasseDerivOfSeparating_algebraMap`, and `hasseDerivOfSeparating_one_eq_derivativeOfSeparating`.
3. **Local compatibility and order filtrations at places**:
   `TauCeti.Place.laurentSeriesExpansionResidueField_hasseDerivOfSeparating`,
   `TauCeti.Place.hasseDerivOfSeparating_mem_integers`,
   `TauCeti.Place.hasseDerivOfSeparating_mem_filtration`, and
   `TauCeti.Place.hasseDerivOfSeparating_mem_filtration_prime_pow`.
4. **Constant kernel, F. K. Schmidt's Wronskian criterion, and Stöhr--Voloch local order bounds**:
   `TauCeti.IsFunctionField.ker_hasseDerivOfSeparating`,
   `TauCeti.IsFunctionField.wronskianDet_hasseDerivOfSeparating_ne_zero_iff`,
   `TauCeti.IsFunctionField.exists_strictMono_ord_wronskianDet_hasseDerivOfSeparating_eq_zero`,
   `TauCeti.IsFunctionField.exists_localOrderSequence_le_degree`, and
   `TauCeti.IsFunctionField.exists_localOrderSequence_shift_le_degree`.
-/

@[expose] public section

open scoped IntermediateField LaurentSeries nonZeroDivisors Polynomial WithZero

/-! ### 1. Hasse--Schmidt Higher Derivations on Series, Rational Functions, and Fields -/

namespace Algebra
namespace HigherDerivation

section ScalarRestriction

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]

/-- Restrict a higher `A`-derivation on `B` along a scalar tower `R → A → B` to obtain a higher
`R`-derivation on `B`. -/
def restrictScalars (R : Type*) [CommSemiring R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] (D : HigherDerivation A B) : HigherDerivation R B where
  toFun n := (D n).restrictScalars R
  map_one' := D.map_one'
  leibniz' := D.leibniz'

@[simp, grind =] theorem restrictScalars_apply {R : Type*} [CommSemiring R] [Algebra R A]
    [Algebra R B] [IsScalarTower R A B] (D : HigherDerivation A B) (n : ℕ) (b : B) :
    D.restrictScalars R n b = D n b := rfl

/-- Scalar restriction preserves normalization of higher derivations. -/
theorem isNormalized_restrictScalars_iff {R : Type*} [CommSemiring R] [Algebra R A]
    [Algebra R B] [IsScalarTower R A B] (D : HigherDerivation A B) :
    (D.restrictScalars R).IsNormalized ↔ D.IsNormalized := by
  simp [isNormalized_iff, LinearMap.ext_iff]

/-- Scalar restriction preserves iterativity of higher derivations. -/
theorem isIterative_restrictScalars_iff {R : Type*} [CommSemiring R] [Algebra R A]
    [Algebra R B] [IsScalarTower R A B] (D : HigherDerivation A B) :
    (D.restrictScalars R).IsIterative ↔ D.IsIterative := by
  simp [isIterative_iff]

end ScalarRestriction

section CharPProduct

/-- In prime characteristic `p`, any normalized higher derivation `D` satisfies
`D n (a ^ p ^ e * b) = a ^ p ^ e * D n b` for all `n < p ^ e`. -/
theorem IsNormalized.apply_pow_char_pow_mul_of_lt {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {D : HigherDerivation R A} (hN : D.IsNormalized) {p : ℕ} [Fact p.Prime]
    [CharP A p] (a b : A) {e n : ℕ} (hn : n < p ^ e) :
    D n (a ^ p ^ e * b) = a ^ p ^ e * D n b := by
  rw [D.apply_mul_eq_sum_range, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range n, D (i + 1) (a ^ p ^ e) * D (n - (i + 1)) b = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [hN.apply_pow_char_pow_eq_zero a e (Nat.succ_pos i) (by omega), zero_mul]
  simp [htail, hN.apply_zero]

end CharPProduct

section PolynomialSeriesLaurent

/-- The canonical Hasse--Schmidt higher `R`-derivation on `R[X]`. -/
noncomputable def polynomialHasseDeriv (R : Type*) [CommSemiring R] :
    HigherDerivation R R[X] where
  toFun := Polynomial.hasseDeriv
  map_one' n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [← Polynomial.C_1, Polynomial.hasseDeriv_C (k := n + 1) 1 (Nat.succ_pos n)]
      simp
  leibniz' := Polynomial.hasseDeriv_mul

@[simp, grind =] theorem polynomialHasseDeriv_apply {R : Type*} [CommSemiring R] (n : ℕ)
    (p : R[X]) : polynomialHasseDeriv R n p = p.hasseDeriv n := rfl

/-- `polynomialHasseDeriv R` is normalized. -/
theorem isNormalized_polynomialHasseDeriv (R : Type*) [CommSemiring R] :
    (polynomialHasseDeriv R).IsNormalized := by
  rw [isNormalized_iff]
  exact Polynomial.hasseDeriv_zero

/-- `polynomialHasseDeriv R` is iterative. -/
theorem isIterative_polynomialHasseDeriv (R : Type*) [CommSemiring R] :
    (polynomialHasseDeriv R).IsIterative := fun i j p ↦ by
  simpa using LinearMap.congr_fun (Polynomial.hasseDeriv_comp i j) p

/-- On monomials `X ^ m`, `polynomialHasseDeriv R n (X ^ m) = C (m.choose n) * X ^ (m - n)`. -/
theorem polynomialHasseDeriv_X_pow (R : Type*) [CommSemiring R] (n m : ℕ) :
    polynomialHasseDeriv R n ((Polynomial.X : R[X]) ^ m) =
      Polynomial.C (m.choose n : R) * Polynomial.X ^ (m - n) :=
  Polynomial.hasseDeriv_X_pow n m

/-- The canonical Hasse--Schmidt higher `R`-derivation on `PowerSeries R`. -/
noncomputable def powerSeriesHasseDeriv (R : Type*) [CommSemiring R] :
    HigherDerivation R (PowerSeries R) where
  toFun := PowerSeries.hasseDeriv
  map_one' n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [← map_one PowerSeries.C, PowerSeries.hasseDeriv_C (Nat.succ_pos n)]
      simp
  leibniz' := PowerSeries.hasseDeriv_mul

@[simp, grind =] theorem powerSeriesHasseDeriv_apply {R : Type*} [CommSemiring R] (n : ℕ)
    (f : PowerSeries R) : powerSeriesHasseDeriv R n f = PowerSeries.hasseDeriv n f := rfl

/-- `powerSeriesHasseDeriv R` is normalized. -/
theorem isNormalized_powerSeriesHasseDeriv (R : Type*) [CommSemiring R] :
    (powerSeriesHasseDeriv R).IsNormalized := by
  rw [isNormalized_iff]
  exact PowerSeries.hasseDeriv_zero

/-- `powerSeriesHasseDeriv R` is iterative. -/
theorem isIterative_powerSeriesHasseDeriv (R : Type*) [CommSemiring R] :
    (powerSeriesHasseDeriv R).IsIterative := fun i j f ↦ by
  simpa using LinearMap.congr_fun (PowerSeries.hasseDeriv_comp i j) f

private theorem laurentSeries_hasseDeriv_comp {R : Type*} [CommRing R] (i j : ℕ)
    (f : LaurentSeries R) :
    LaurentSeries.hasseDeriv R i (LaurentSeries.hasseDeriv R j f) =
      (i + j).choose i • LaurentSeries.hasseDeriv R (i + j) f := by
  ext m
  simp only [LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_nsmul]
  rw [smul_smul, show m + (i : ℤ) + (j : ℤ) = m + ((i + j : ℕ) : ℤ) by push_cast; ring]
  have hbin := Ring.choose_add_smul_choose (m + i : ℤ) i j
  rw [Nat.add_comm i j, show (m + i : ℤ) + (j : ℤ) = m + ((i + j : ℕ) : ℤ) by push_cast; ring]
    at hbin
  rw [mul_comm, ← hbin, nsmul_eq_mul, mul_smul, Nat.add_comm j i, Nat.choose_symm_add]
  simp only [LaurentSeries.hasseDeriv_coeff, Pi.smul_apply, natCast_zsmul]

/-- The canonical Hasse--Schmidt higher `R`-derivation on `LaurentSeries R`. -/
noncomputable def laurentSeriesHasseDeriv (R : Type*) [CommRing R] :
    HigherDerivation R (LaurentSeries R) where
  toFun n :=
    @LinearMap.mk R R _ _ (RingHom.id R) (LaurentSeries R) (LaurentSeries R) _ _
      Algebra.toModule Algebra.toModule
      ⟨fun f ↦ LaurentSeries.hasseDeriv R n f,
        fun f g ↦ (LaurentSeries.hasseDeriv R n).map_add f g⟩
      (fun c f ↦ by
        change LaurentSeries.hasseDeriv R n (algebraMap R (LaurentSeries R) c * f) =
          algebraMap R (LaurentSeries R) c * LaurentSeries.hasseDeriv R n f
        rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          map_smul (LaurentSeries.hasseDeriv R n) c f])
  map_one' n := by
    cases n with
    | zero =>
      change LaurentSeries.hasseDeriv R 0 1 = 1
      simp
    | succ n =>
      change LaurentSeries.hasseDeriv R (n + 1) (HahnSeries.single 0 (1 : R)) = 0
      rw [LaurentSeries.hasseDeriv_single, Ring.choose_zero_succ, zero_smul, map_zero]
  leibniz' := LaurentSeries.hasseDeriv_mul

@[simp, grind =] theorem laurentSeriesHasseDeriv_apply {R : Type*} [CommRing R] (n : ℕ)
    (f : LaurentSeries R) : laurentSeriesHasseDeriv R n f = LaurentSeries.hasseDeriv R n f := rfl

/-- `laurentSeriesHasseDeriv R` is normalized. -/
theorem isNormalized_laurentSeriesHasseDeriv (R : Type*) [CommRing R] :
    (laurentSeriesHasseDeriv R).IsNormalized := by
  rw [isNormalized_iff]
  refine DFunLike.ext _ _ fun f ↦ ?_
  change LaurentSeries.hasseDeriv R 0 f = f
  simp

/-- `laurentSeriesHasseDeriv R` is iterative. -/
theorem isIterative_laurentSeriesHasseDeriv (R : Type*) [CommRing R] :
    (laurentSeriesHasseDeriv R).IsIterative := fun i j f ↦
  laurentSeries_hasseDeriv_comp i j f

/-- On coerced power series, `laurentSeriesHasseDeriv R` restricts to `powerSeriesHasseDeriv R`. -/
theorem laurentSeriesHasseDeriv_coe {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R) :
    laurentSeriesHasseDeriv R n (f : LaurentSeries R) =
      ((powerSeriesHasseDeriv R n f : PowerSeries R) : LaurentSeries R) := by
  simp [PowerSeries.coe_hasseDeriv]

end PolynomialSeriesLaurent

section RatFuncAndSeparating

/-- The canonical Hasse--Schmidt higher `k`-derivation on `RatFunc k`, defined as the unique
normalized formally étale extension of `polynomialHasseDeriv k` along `k[X] → RatFunc k`. -/
noncomputable def ratFuncHasseDeriv (k : Type*) [Field k] : HigherDerivation k (RatFunc k) :=
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  (polynomialHasseDeriv k).extendOfFormallyEtale (RatFunc k) (isNormalized_polynomialHasseDeriv k)

/-- `ratFuncHasseDeriv k` is normalized. -/
theorem isNormalized_ratFuncHasseDeriv (k : Type*) [Field k] :
    (ratFuncHasseDeriv k).IsNormalized := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  exact extendOfFormallyEtale_isNormalized (polynomialHasseDeriv k)
    (isNormalized_polynomialHasseDeriv k)

/-- `ratFuncHasseDeriv k` is iterative. -/
theorem isIterative_ratFuncHasseDeriv (k : Type*) [Field k] :
    (ratFuncHasseDeriv k).IsIterative := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  exact (isIterative_polynomialHasseDeriv k).extendOfFormallyEtale (RatFunc k)
    (isNormalized_polynomialHasseDeriv k)

/-- On polynomial elements of `RatFunc k`, `ratFuncHasseDeriv k` agrees with
`Polynomial.hasseDeriv`. -/
@[simp, grind =] theorem ratFuncHasseDeriv_algebraMap_polynomial {k : Type*} [Field k] (n : ℕ)
    (p : k[X]) :
    ratFuncHasseDeriv k n (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) (p.hasseDeriv n) := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  exact extendOfFormallyEtale_algebraMap (B := RatFunc k) (polynomialHasseDeriv k)
    (isNormalized_polynomialHasseDeriv k) n p

/-- `ratFuncHasseDeriv k` sends `RatFunc.X` to `1` in degree `1` and `0` in degrees `> 1`. -/
theorem ratFuncHasseDeriv_X {k : Type*} [Field k] (n : ℕ) :
    ratFuncHasseDeriv k n (RatFunc.X : RatFunc k) =
      if n = 0 then RatFunc.X else if n = 1 then 1 else 0 := by
  rw [← RatFunc.algebraMap_X, ratFuncHasseDeriv_algebraMap_polynomial]
  rcases n with _ | _ | n <;> simp [Polynomial.hasseDeriv_X]

/-- The Hasse--Schmidt higher `k`-derivation on a field extension `F / k` with respect to a
separating element `x` (`Transcendental k x` and `Algebra.IsSeparable k⟮x⟯ F`), obtained as the
unique normalized formally étale extension of `ratFuncHasseDeriv k` along `X ↦ x`. -/
noncomputable def hasseDerivOfSeparating {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] : HigherDerivation k F :=
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  (ratFuncHasseDeriv k).extendOfFormallyEtale F (isNormalized_ratFuncHasseDeriv k)

/-- `hasseDerivOfSeparating hx` is normalized. -/
theorem isNormalized_hasseDerivOfSeparating {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    (hasseDerivOfSeparating hx).IsNormalized :=
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  extendOfFormallyEtale_isNormalized (ratFuncHasseDeriv k) (isNormalized_ratFuncHasseDeriv k)

/-- `hasseDerivOfSeparating hx` is iterative. -/
theorem isIterative_hasseDerivOfSeparating {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    (hasseDerivOfSeparating hx).IsIterative :=
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  (isIterative_ratFuncHasseDeriv k).extendOfFormallyEtale F (isNormalized_ratFuncHasseDeriv k)

private theorem hasseDerivOfSeparating_algebraMap_ratFunc {k F : Type*} [Field k] [Field F]
    [Algebra k F] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (n : ℕ) (r : RatFunc k) :
    let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
    hasseDerivOfSeparating hx n (algebraMap (RatFunc k) F r) =
      algebraMap (RatFunc k) F (ratFuncHasseDeriv k n r) := by
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  exact extendOfFormallyEtale_algebraMap (B := F) (ratFuncHasseDeriv k)
    (isNormalized_ratFuncHasseDeriv k) n r

/-- `hasseDerivOfSeparating hx 1 x = 1`. -/
@[simp, grind =] theorem hasseDerivOfSeparating_self_one {k F : Type*} [Field k] [Field F]
    [Algebra k F] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    hasseDerivOfSeparating hx 1 x = 1 := by
  have h := hasseDerivOfSeparating_algebraMap_ratFunc hx 1 (RatFunc.X : RatFunc k)
  simpa [TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X, ratFuncHasseDeriv_X] using h

/-- `hasseDerivOfSeparating hx n x = 0` for all `n > 1`. -/
theorem hasseDerivOfSeparating_self_of_one_lt {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] {n : ℕ} (hn : 1 < n) :
    hasseDerivOfSeparating hx n x = 0 := by
  have h := hasseDerivOfSeparating_algebraMap_ratFunc hx n (RatFunc.X : RatFunc k)
  simpa [TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X, ratFuncHasseDeriv_X,
    show n ≠ 0 by omega, show n ≠ 1 by omega] using h

/-- On powers `x ^ m` of the separating element,
`hasseDerivOfSeparating hx n (x ^ m) = (m.choose n : F) * x ^ (m - n)`. -/
theorem hasseDerivOfSeparating_pow_self {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (n m : ℕ) :
    hasseDerivOfSeparating hx n (x ^ m) = (m.choose n : F) * x ^ (m - n) := by
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  have h := hasseDerivOfSeparating_algebraMap_ratFunc hx n
    (algebraMap k[X] (RatFunc k) (Polynomial.X ^ m))
  rw [ratFuncHasseDeriv_algebraMap_polynomial, Polynomial.hasseDeriv_X_pow] at h
  have hX : algebraMap (RatFunc k) F RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx
  have hC : ∀ a : k, algebraMap (RatFunc k) F (RatFunc.C a) = algebraMap k F a := fun a ↦ by
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C, hX, hC] using h

/-- The degree-`1` component of `hasseDerivOfSeparating hx` coincides with
`TauCeti.derivativeOfSeparating hx`. -/
@[simp, grind =] theorem hasseDerivOfSeparating_one_eq_derivativeOfSeparating {k F : Type*}
    [Field k] [Field F] [Algebra k F] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    hasseDerivOfSeparating hx 1 z = TauCeti.derivativeOfSeparating hx z := by
  have hd :=
    (isNormalized_hasseDerivOfSeparating hx).toDerivation.apply_eq_derivativeOfSeparating_smul
      hx z
  simpa using hd

private theorem intertwine_polynomialHasseDeriv_of_apply_one_of_apply_gt {k C : Type*}
    [Field k] [CommRing C] [Algebra k C] (D_C : HigherDerivation k C) (hNC : D_C.IsNormalized)
    (c : C) (h1 : D_C 1 c = 1) (hgt : ∀ n > 1, D_C n c = 0) (n : ℕ) (p : k[X]) :
    Polynomial.aeval c (p.hasseDeriv n) = D_C n (Polynomial.aeval c p) := by
  let ψ₀ : k[X] →ₐ[k] C := Polynomial.aeval c
  have hhom : (PowerSeries.mapAlgHom ψ₀).comp (polynomialHasseDeriv k).taylorAlgHom =
      D_C.taylorAlgHom.comp ψ₀ := by
    apply Polynomial.algHom_ext
    ext m
    simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
      coeff_taylorAlgHom, polynomialHasseDeriv_apply, ψ₀, Polynomial.aeval_X]
    rcases m with _ | _ | m
    · simp [hNC.apply_zero]
    · simp [h1]
    · simp [Polynomial.hasseDeriv_X, hgt (m + 2) (by omega)]
  have hcoeff := congr_arg (PowerSeries.coeff n) (AlgHom.congr_fun hhom p)
  simpa [PowerSeries.mapAlgHom_apply, ψ₀] using hcoeff

/-- Master intertwining law for `hasseDerivOfSeparating`: any `k`-algebra homomorphism
`ψ : F →ₐ[k] C` intertwines `hasseDerivOfSeparating hx` with any normalized higher `k`-derivation
`D_C` on `C` satisfying `D_C 1 (ψ x) = 1` and `∀ n > 1, D_C n (ψ x) = 0`. -/
theorem algHom_comp_hasseDerivOfSeparating {k F C : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing C] [Algebra k C] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (ψ : F →ₐ[k] C) (D_C : HigherDerivation k C) (hNC : D_C.IsNormalized)
    (h1 : D_C 1 (ψ x) = 1) (hgt : ∀ n > 1, D_C n (ψ x) = 0) (n : ℕ) (z : F) :
    ψ (hasseDerivOfSeparating hx n z) = D_C n (ψ z) := by
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  let ψ₁ : RatFunc k →ₐ[k] C := ψ.comp (IsScalarTower.toAlgHom k (RatFunc k) F)
  have hX : algebraMap (RatFunc k) F RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx
  have hC : ∀ a : k, algebraMap (RatFunc k) F (RatFunc.C a) = algebraMap k F a := fun a ↦ by
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  have hψ₁_poly (p : k[X]) :
      ψ₁ (algebraMap k[X] (RatFunc k) p) = Polynomial.aeval (ψ x) p := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ψ₁, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hX, hC]
  have hpoly (m : ℕ) (p : k[X]) :
      ψ₁ (ratFuncHasseDeriv k m (algebraMap k[X] (RatFunc k) p)) =
        D_C m (ψ₁ (algebraMap k[X] (RatFunc k) p)) := by
    rw [ratFuncHasseDeriv_algebraMap_polynomial, hψ₁_poly, hψ₁_poly]
    exact intertwine_polynomialHasseDeriv_of_apply_one_of_apply_gt D_C hNC (ψ x) h1 hgt m p
  have hrat (m : ℕ) (r : RatFunc k) : ψ₁ (ratFuncHasseDeriv k m r) = D_C m (ψ₁ r) :=
    intertwine_of_formallyUnramified (A := k[X]) ψ₁ (ratFuncHasseDeriv k) D_C
      (isNormalized_ratFuncHasseDeriv k) hNC hpoly m r
  have hrat' (m : ℕ) (r : RatFunc k) :
      ψ (hasseDerivOfSeparating hx m (algebraMap (RatFunc k) F r)) =
        D_C m (ψ (algebraMap (RatFunc k) F r)) := by
    rw [hasseDerivOfSeparating_algebraMap_ratFunc hx m r]
    exact hrat m r
  exact intertwine_of_formallyUnramified (A := RatFunc k) ψ (hasseDerivOfSeparating hx) D_C
    (isNormalized_hasseDerivOfSeparating hx) hNC hrat' n z

/-- Uniqueness of `hasseDerivOfSeparating hx`: any normalized higher `k`-derivation `E` on `F`
with `E 1 x = 1` and `∀ n > 1, E n x = 0` coincides with `hasseDerivOfSeparating hx`. -/
theorem eq_hasseDerivOfSeparating {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (E : HigherDerivation k F) (hNE : E.IsNormalized)
    (h1 : E 1 x = 1) (hgt : ∀ n > 1, E n x = 0) :
    E = hasseDerivOfSeparating hx := by
  ext n z
  exact (algHom_comp_hasseDerivOfSeparating hx (AlgHom.id k F) E hNE h1 hgt n z).symm

/-- Intertwining with Laurent-series embeddings: for any commutative `k`-algebra `A` and any
`k`-algebra homomorphism `e : F →ₐ[k] LaurentSeries A` sending `x` to `X = HahnSeries.single 1 1`,
`e` commutes with `hasseDerivOfSeparating hx` and `LaurentSeries.hasseDeriv A`. -/
theorem algHom_hasseDerivOfSeparating {k F A : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing A] [Algebra k A] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    {e : F →ₐ[k] LaurentSeries A} (he : e x = HahnSeries.single 1 1) (n : ℕ) (z : F) :
    e (hasseDerivOfSeparating hx n z) = LaurentSeries.hasseDeriv A n (e z) := by
  have _ : @IsScalarTower k A (LaurentSeries A)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun a ↦ by
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  let D_L : HigherDerivation k (LaurentSeries A) :=
    (laurentSeriesHasseDeriv A).restrictScalars k
  have hNL : D_L.IsNormalized :=
    (isNormalized_restrictScalars_iff _).mpr (isNormalized_laurentSeriesHasseDeriv A)
  have h1 : D_L 1 (e x) = 1 := by
    rw [he]
    change LaurentSeries.hasseDeriv A 1 (HahnSeries.single (1 : ℤ) (1 : A)) = 1
    rw [LaurentSeries.hasseDeriv_single, Ring.choose_one_right, one_smul]
    simp
  have hgt : ∀ m > 1, D_L m (e x) = 0 := by
    intro m hm
    rw [he]
    change LaurentSeries.hasseDeriv A m (HahnSeries.single (1 : ℤ) (1 : A)) = 0
    rw [LaurentSeries.hasseDeriv_single, ← Nat.cast_one (R := ℤ), Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_smul, map_zero]
  exact algHom_comp_hasseDerivOfSeparating hx e D_L hNL h1 hgt n z

/-- Base-change invariance of `hasseDerivOfSeparating` along an extension of field extensions
`F / k → F' / k'`. -/
theorem hasseDerivOfSeparating_algebraMap {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F'] (n : ℕ) (z : F) :
    hasseDerivOfSeparating hx' n (algebraMap F F' z) =
      algebraMap F F' (hasseDerivOfSeparating hx n z) := by
  let D' : HigherDerivation k F' := (hasseDerivOfSeparating hx').restrictScalars k
  have hN' : D'.IsNormalized :=
    (isNormalized_restrictScalars_iff _).mpr (isNormalized_hasseDerivOfSeparating hx')
  exact (algHom_comp_hasseDerivOfSeparating hx (IsScalarTower.toAlgHom k F F') D' hN'
    (hasseDerivOfSeparating_self_one hx')
    (fun _ hm ↦ hasseDerivOfSeparating_self_of_one_lt hx' hm) n z).symm

/-- The kernel subalgebra of `ratFuncHasseDeriv k` is `⊥` (the constants `k`). -/
theorem kerSubalgebra_ratFuncHasseDeriv (k : Type*) [Field k] :
    (ratFuncHasseDeriv k).kerSubalgebra (isNormalized_ratFuncHasseDeriv k) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [mem_kerSubalgebra_iff] at ha
  set P : k[X] := RatFunc.num a
  set Q : k[X] := RatFunc.denom a
  have hQ_monic : Q.Monic := RatFunc.monic_denom a
  have hcop : IsCoprime P Q := RatFunc.isCoprime_num_denom a
  have hQa : algebraMap k[X] (RatFunc k) Q * a = algebraMap k[X] (RatFunc k) P := by
    rw [← RatFunc.num_div_denom a, mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ_monic.ne_zero)]
  have hpoly_rel : ∀ n ≥ 1, P * Q.hasseDeriv n = Q * P.hasseDeriv n := by
    intro n hn
    have hD := congr_arg (ratFuncHasseDeriv k n) hQa
    rw [(ratFuncHasseDeriv k).apply_mul_eq_sum_range, Finset.sum_range_succ] at hD
    have htail : ∑ i ∈ Finset.range n,
        ratFuncHasseDeriv k i (algebraMap k[X] (RatFunc k) Q) *
          ratFuncHasseDeriv k (n - i) a = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' : i < n := Finset.mem_range.mp hi
        have hpos : 1 ≤ n - i := by omega
        rw [ha _ hpos, mul_zero]
    rw [htail, zero_add, Nat.sub_self, (isNormalized_ratFuncHasseDeriv k).apply_zero,
      ratFuncHasseDeriv_algebraMap_polynomial, ratFuncHasseDeriv_algebraMap_polynomial] at hD
    have hD' : algebraMap k[X] (RatFunc k) (P * Q.hasseDeriv n) =
        algebraMap k[X] (RatFunc k) (Q * P.hasseDeriv n) := by
      rw [map_mul, map_mul, ← hD, ← hQa]
      ring
    exact IsFractionRing.injective k[X] (RatFunc k) hD'
  have hQ_eq_one : Q = 1 := by
    by_cases hQd : Q.natDegree = 0
    · exact Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQd
    · have hQd_deriv : Q.hasseDeriv Q.natDegree = 1 := by
        ext m
        rw [Polynomial.hasseDeriv_coeff]
        rcases m with _ | m
        · simp [Polynomial.coeff_natDegree, hQ_monic.leadingCoeff]
        · have hlt : Q.natDegree < m + 1 + Q.natDegree := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          simp [Polynomial.coeff_one]
      have hdvd : Q ∣ P := ⟨P.hasseDeriv Q.natDegree, by
        simpa [hQd_deriv] using hpoly_rel Q.natDegree (by omega)⟩
      exact Polynomial.eq_one_of_monic_natDegree_zero hQ_monic
        (Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' hdvd dvd_rfl))
  have haP : a = algebraMap k[X] (RatFunc k) P := by
    rw [← RatFunc.num_div_denom a]
    change algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q = _
    rw [hQ_eq_one, map_one, div_one]
  have hP_deg : P.natDegree = 0 := by
    by_contra hPd
    have hd_pos : 0 < P.natDegree := Nat.pos_of_ne_zero hPd
    have h0 := ha P.natDegree (by omega)
    rw [haP, ratFuncHasseDeriv_algebraMap_polynomial] at h0
    have hP0 : P.hasseDeriv P.natDegree = 0 :=
      IsFractionRing.injective k[X] (RatFunc k) (by simpa using h0)
    have hc0 : (P.hasseDeriv P.natDegree).coeff 0 = 0 := by rw [hP0]; simp
    rw [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hd_pos) hc0
  rw [Algebra.mem_bot, Set.mem_range]
  refine ⟨P.coeff 0, ?_⟩
  rw [haP, Polynomial.eq_C_of_natDegree_eq_zero hP_deg, RatFunc.algebraMap_C]
  simp [RatFunc.algebraMap_eq_C]

/-- If `F` is algebraic over `k⟮x⟯` and `k` is integrally closed in `F`, then the kernel subalgebra
of `hasseDerivOfSeparating hx` is `⊥` (the constants `k`). -/
theorem kerSubalgebra_hasseDerivOfSeparating {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] [Algebra.IsAlgebraic k⟮x⟯ F] :
    (hasseDerivOfSeparating hx).kerSubalgebra (isNormalized_hasseDerivOfSeparating hx) = ⊥ := by
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  have halg_rat : Algebra.IsAlgebraic (RatFunc k) F := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) z
    let e : k⟮x⟯ ≃ₐ[k] RatFunc k := (RatFunc.algEquivOfTranscendental x hx).symm
    refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    have hcomp : (algebraMap (RatFunc k) F).comp e.toRingHom = algebraMap k⟮x⟯ F := by
      ext y
      obtain ⟨r, rfl⟩ := e.symm.surjective y
      simp [e, TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_apply]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpa
  rw [eq_bot_iff]
  intro z hz
  have hpow_ker : ∀ j : ℕ, ∀ n ≥ 1, hasseDerivOfSeparating hx n (z ^ j) = 0 :=
    fun j ↦ (mem_kerSubalgebra_iff _ _).mp (pow_mem hz j)
  let f : (RatFunc k)[X] := minpoly (RatFunc k) z
  have hf_monic : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hf_aeval : Polynomial.aeval z f = 0 := minpoly.aeval (RatFunc k) z
  have hcoeff_ker : ∀ j : ℕ, f.coeff j ∈
      (ratFuncHasseDeriv k).kerSubalgebra (isNormalized_ratFuncHasseDeriv k) := by
    intro j
    rw [mem_kerSubalgebra_iff]
    intro n hn
    let q : (RatFunc k)[X] := ∑ i ∈ Finset.range f.natDegree,
      Polynomial.monomial i (ratFuncHasseDeriv k n (f.coeff i))
    have hq_aeval : Polynomial.aeval z q = 0 := by
      have h0 : hasseDerivOfSeparating hx n (Polynomial.aeval z f) = 0 := by
        rw [hf_aeval, map_zero]
      rw [f.as_sum_range, map_sum, map_sum] at h0
      have hterm : ∀ i ∈ Finset.range (f.natDegree + 1),
          hasseDerivOfSeparating hx n (Polynomial.aeval z (Polynomial.monomial i (f.coeff i))) =
            if i = f.natDegree then 0 else
              Polynomial.aeval z (Polynomial.monomial i (ratFuncHasseDeriv k n (f.coeff i))) := by
        intro i _
        rw [Polynomial.aeval_monomial, (hasseDerivOfSeparating hx).apply_mul_eq_sum_range,
          Finset.sum_range_succ]
        have htail : ∑ m ∈ Finset.range n,
            hasseDerivOfSeparating hx m (algebraMap (RatFunc k) F (f.coeff i)) *
              hasseDerivOfSeparating hx (n - m) (z ^ i) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hm' : m < n := Finset.mem_range.mp hm
            have hpos : 1 ≤ n - m := by omega
            rw [hpow_ker i _ hpos, mul_zero]
        rw [htail, zero_add, Nat.sub_self, (isNormalized_hasseDerivOfSeparating hx).apply_zero,
          hasseDerivOfSeparating_algebraMap_ratFunc hx n (f.coeff i)]
        split_ifs with hid
        · subst hid
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          rw [hf_monic.coeff_natDegree, (ratFuncHasseDeriv k).apply_succ_one n', map_zero, zero_mul]
        · rw [Polynomial.aeval_monomial]
      rw [Finset.sum_congr rfl hterm, Finset.range_add_one,
        Finset.sum_insert Finset.notMem_range_self] at h0
      simp only [↓reduceIte, zero_add] at h0
      have hsum_q : (∑ x ∈ Finset.range f.natDegree,
          if x = f.natDegree then 0
          else Polynomial.aeval z (Polynomial.monomial x (ratFuncHasseDeriv k n (f.coeff x)))) =
          Polynomial.aeval z q := by
        dsimp [q]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
        have hne : x ≠ f.natDegree := ne_of_lt (Finset.mem_range.mp hx_mem)
        simp [hne]
      rwa [hsum_q] at h0
    have hq_zero : q = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.dvd (RatFunc k) z hq_aeval) ?_
      rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe f.natDegree)).mpr fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact (Polynomial.degree_monomial_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi)
    rcases lt_trichotomy j f.natDegree with hj | rfl | hj
    · have hc := congr_arg (fun p : (RatFunc k)[X] ↦ p.coeff j) hq_zero
      simpa [q, Polynomial.finsetSum_coeff, Finsupp.single_apply,
        Finset.mem_range.mpr hj] using hc
    · rw [hf_monic.coeff_natDegree]
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (ratFuncHasseDeriv k).apply_succ_one n'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  have hcoeff_k : ∀ j : ℕ, ∃ c : k, algebraMap k (RatFunc k) c = f.coeff j := by
    intro j
    have hm := hcoeff_ker j
    rw [kerSubalgebra_ratFuncHasseDeriv, Algebra.mem_bot, Set.mem_range] at hm
    exact hm
  choose c hc using hcoeff_k
  let g : k[X] := ∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial j (c j)
  have hmap : g.map (algebraMap k (RatFunc k)) = f := by
    ext j
    rw [Polynomial.coeff_map]
    dsimp [g]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < f.natDegree + 1
    · simpa [Finsupp.single_apply, Finset.mem_range.mpr hj, RatFunc.algebraMap_eq_C]
        using hc j
    · simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range, hj,
        ite_false, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j)).symm
  have hg_monic : g.Monic := Polynomial.monic_map_iff.mp (hmap ▸ hf_monic)
  have hg_aeval : Polynomial.aeval z g = 0 := by
    rw [← hf_aeval, ← hmap, Polynomial.aeval_map_algebraMap]
  rw [Algebra.mem_bot, Set.mem_range]
  exact IsIntegrallyClosedIn.isIntegral_iff.mp ⟨g, hg_monic, hg_aeval⟩

end RatFuncAndSeparating

end HigherDerivation
end Algebra

/-! ### 2. Local Compatibility at Places with Separable Residue Field -/

namespace TauCeti.Place

open Algebra.HigherDerivation

section ResidueFieldCompatibility

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
  [Algebra.IsSeparable k P.ResidueField] {t : F} (ht : P.ord t = 1)
  (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]

include ht in
/-- At a place `P` whose residue field is separable over `k`, the `k`-linear Laurent expansion in a
separating uniformizer `t` intertwines `hasseDerivOfSeparating htr` with
`LaurentSeries.hasseDeriv P.ResidueField`. -/
theorem laurentSeriesExpansionResidueField_hasseDerivOfSeparating (n : ℕ) (z : F) :
    P.laurentSeriesExpansionResidueField ht (hasseDerivOfSeparating htr n z) =
      LaurentSeries.hasseDeriv P.ResidueField n (P.laurentSeriesExpansionResidueField ht z) :=
  algHom_hasseDerivOfSeparating htr (P.laurentSeriesExpansionResidueField_uniformizer ht) n z

include ht in
/-- If `z` is integral at `P`, then `hasseDerivOfSeparating htr n z` is integral at `P` for every
`n : ℕ`. -/
theorem hasseDerivOfSeparating_mem_integers {z : F} (hz : z ∈ P.integers) (n : ℕ) :
    hasseDerivOfSeparating htr n z ∈ P.integers := by
  rw [P.mem_integers_iff, ← P.valuation_laurentSeriesExpansionResidueField ht,
    P.laurentSeriesExpansionResidueField_hasseDerivOfSeparating ht htr,
    LaurentSeries.valuation_le_one_iff]
  intro m hm
  rw [LaurentSeries.hasseDeriv_coeff,
    P.laurentSeriesExpansionResidueField_coe ht ⟨z, hz⟩, PowerSeries.coeff_coe]
  by_cases hmn : m + n < 0
  · rw [ite_eq_left hmn, smul_zero]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, m + n = j := ⟨(m + n).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hj, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

include ht in
/-- At a place `P` with separable residue field, the power-series expansion of
`hasseDerivOfSeparating htr n z` in a separating uniformizer `t` is the `n`-th Hasse derivative of
the power-series expansion of `z`. -/
theorem powerSeriesExpansionResidueField_hasseDerivOfSeparating (n : ℕ) (z : P.integers) :
    P.powerSeriesExpansionResidueField ht
        ⟨hasseDerivOfSeparating htr n z, P.hasseDerivOfSeparating_mem_integers ht htr z.2 n⟩ =
      PowerSeries.hasseDeriv n (P.powerSeriesExpansionResidueField ht z) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [← P.laurentSeriesExpansionResidueField_coe ht,
    P.laurentSeriesExpansionResidueField_hasseDerivOfSeparating ht htr,
    P.laurentSeriesExpansionResidueField_coe ht, PowerSeries.coe_hasseDeriv]

include ht in
/-- The value of `hasseDerivOfSeparating htr n z` at `P` for `z ∈ P.integers` equals the `n`-th
coefficient of the power-series expansion of `z`. -/
theorem residue_hasseDerivOfSeparating (n : ℕ) (z : P.integers) :
    IsLocalRing.residue P.integers
        ⟨hasseDerivOfSeparating htr n z, P.hasseDerivOfSeparating_mem_integers ht htr z.2 n⟩ =
      PowerSeries.coeff n (P.powerSeriesExpansionResidueField ht z) := by
  rw [← P.constantCoeff_powerSeriesExpansionResidueField ht,
    P.powerSeriesExpansionResidueField_hasseDerivOfSeparating ht htr,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_hasseDeriv]
  simp

include ht in
/-- For every `m : ℤ` and `n : ℕ`, `hasseDerivOfSeparating htr n` maps `P.filtration m` into
`P.filtration (m - n)`. -/
theorem hasseDerivOfSeparating_mem_filtration {m : ℤ} {z : F} (hz : z ∈ P.filtration m) (n : ℕ) :
    hasseDerivOfSeparating htr n z ∈ P.filtration (m - n) := by
  rw [P.mem_filtration_iff, ← P.valuation_laurentSeriesExpansionResidueField ht,
    P.laurentSeriesExpansionResidueField_hasseDerivOfSeparating ht htr,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro j hj
  rw [LaurentSeries.hasseDeriv_coeff,
    P.coeff_laurentSeriesExpansionResidueField_eq_zero_of_mem_filtration ht hz (by omega),
    smul_zero]

include ht in
/-- Order lower bound for `hasseDerivOfSeparating htr n`: if `hasseDerivOfSeparating htr n z ≠ 0`,
then `P.ord z - n ≤ P.ord (hasseDerivOfSeparating htr n z)`. -/
theorem hasseDerivOfSeparating_ord_lower_bound (z : F) (n : ℕ)
    (hDn : hasseDerivOfSeparating htr n z ≠ 0) :
    P.ord z - n ≤ P.ord (hasseDerivOfSeparating htr n z) :=
  (P.mem_filtration_iff_le_ord hDn).mp
    (P.hasseDerivOfSeparating_mem_filtration ht htr (P.mem_filtration_ord z) n)

include ht in
/-- Coefficient formula for `hasseDerivOfSeparating htr n`: for `n ≤ m`, the `(m - n)`-th
coefficient of the Laurent expansion of `hasseDerivOfSeparating htr n z` equals
`m.choose n` times the `m`-th coefficient of the Laurent expansion of `z`. -/
theorem coeff_laurentSeriesExpansionResidueField_hasseDerivOfSeparating
    (z : F) {m n : ℕ} (hnm : n ≤ m) :
    (P.laurentSeriesExpansionResidueField ht (hasseDerivOfSeparating htr n z)).coeff
        ((m - n : ℕ) : ℤ) =
      (m.choose n : P.ResidueField) * (P.laurentSeriesExpansionResidueField ht z).coeff m := by
  rw [P.laurentSeriesExpansionResidueField_hasseDerivOfSeparating ht htr,
    LaurentSeries.hasseDeriv_coeff, show ((m - n : ℕ) : ℤ) + n = (m : ℤ) by omega,
    Ring.choose_natCast, natCast_zsmul, nsmul_eq_mul]

include ht in
/-- In prime characteristic `p`, `hasseDerivOfSeparating htr n` preserves `P.filtration (p ^ e)` for
all `n < p ^ e`. -/
theorem hasseDerivOfSeparating_mem_filtration_prime_pow {p : ℕ} [Fact p.Prime] [CharP k p]
    {e n : ℕ} (hn : n < p ^ e) {z : F} (hz : z ∈ P.filtration ((p ^ e : ℕ) : ℤ)) :
    hasseDerivOfSeparating htr n z ∈ P.filtration ((p ^ e : ℕ) : ℤ) := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  have ht_pow : P.ord (t ^ (p ^ e)) = (p ^ e : ℕ) := by simp [ht]
  have ht_inv_pow : P.ord (t⁻¹ ^ (p ^ e)) = -((p ^ e : ℕ) : ℤ) := by simp [ht]
  have hu : t⁻¹ ^ (p ^ e) * z ∈ P.integers :=
    P.mul_mem_integers_of_mem_filtration ht_inv_pow hz
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hz_eq : z = t ^ (p ^ e) * (t⁻¹ ^ (p ^ e) * z) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
  rw [hz_eq, (isNormalized_hasseDerivOfSeparating htr).apply_pow_char_pow_mul_of_lt t _ hn]
  have hDu := P.hasseDerivOfSeparating_mem_integers ht htr hu n
  have hmul := P.mul_mem_filtration
    (ht_pow ▸ P.mem_filtration_ord (t ^ (p ^ e))) (P.mem_filtration_zero_iff.mpr hDu)
  rwa [add_zero, Nat.cast_pow] at hmul

end ResidueFieldCompatibility

end TauCeti.Place

/-! ### 3. Constant Kernel, F. K. Schmidt's Criterion, and Local Order Bounds -/

namespace TauCeti.IsFunctionField

open Algebra.HigherDerivation

section GreedyOrderSequence

private lemma linearIndependent_snoc {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {k : ℕ} {v : Fin k → V} (hli : LinearIndependent K v) {x : V}
    (hx : x ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v x) := by
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : a (Fin.last k) = 0 := by
    by_contra hne
    have hx_eq : x = ∑ i : Fin k, (-((a (Fin.last k))⁻¹ * a i.castSucc)) • v i := by
      have h1 : a (Fin.last k) • x = -∑ i : Fin k, a i.castSucc • v i :=
        eq_neg_of_add_eq_zero_right hsum
      calc x = (a (Fin.last k))⁻¹ • (a (Fin.last k) • x) := by rw [inv_smul_smul₀ hne]
        _ = (a (Fin.last k))⁻¹ • (-∑ i : Fin k, a i.castSucc • v i) := by rw [h1]
        _ = ∑ i : Fin k, (-((a (Fin.last k))⁻¹ * a i.castSucc)) • v i := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, neg_smul]
    exact hx (hx_eq ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [hlast, zero_smul, add_zero] at hsum
  intro i
  refine Fin.lastCases hlast (fun i' ↦ ?_) i
  exact Fintype.linearIndependent_iff.mp hli (fun j ↦ a j.castSucc) hsum i'

private lemma exists_dual_coord_of_notMem_span {K : Type*} [Field K] {m : ℕ}
    {W : Submodule K (Fin (m + 1) → K)} {w : Fin (m + 1) → K} (hw : w ∉ W) :
    ∃ v : Fin (m + 1) → K, v ≠ 0 ∧ (∑ c, v c * w c = 1) ∧ ∀ u ∈ W, ∑ c, v c * u c = 0 := by
  let b := Module.Free.chooseBasis K ((Fin (m + 1) → K) ⧸ W)
  have hq : Submodule.Quotient.mk (p := W) w ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero W).not.mpr hw
  have hrepr_ne : b.repr (Submodule.Quotient.mk w) ≠ 0 :=
    fun h0 ↦ hq (b.repr.injective (by simp [h0]))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne
  let c₀ : K := b.repr (Submodule.Quotient.mk w) idx
  let L : (Fin (m + 1) → K) →ₗ[K] K :=
    ((c₀⁻¹ • (Finsupp.lapply idx).comp b.repr.toLinearMap)).comp (Submodule.mkQ W)
  let v : Fin (m + 1) → K := fun c ↦ L (Pi.single c 1)
  have hL_eval : ∀ u : Fin (m + 1) → K, L u = ∑ c, v c * u c := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsingle : Pi.single c (u c) = u c • Pi.single c (1 : K) := by
      ext j; by_cases h : j = c <;> simp [h]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  have hLw : L w = 1 := inv_mul_cancel₀ hidx
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := hLw; rw [hL_eval] at h1; simp [h0] at h1
  refine ⟨v, hv_ne, hL_eval w ▸ hLw, fun u hu ↦ ?_⟩
  rw [← hL_eval]
  simp [L, (Submodule.Quotient.mk_eq_zero W).mpr hu]

private lemma exists_strictMono_det_ne_zero {K : Type*} [Field K] {m : ℕ}
    (row : ℕ → Fin (m + 1) → K)
    (hspan : Submodule.span K (Set.range row) = ⊤) :
    ∃ (j : Fin (m + 1) → ℕ),
      StrictMono j ∧
      (Matrix.of fun r c ↦ row (j r) c).det ≠ 0 ∧
      (∀ r : Fin (m + 1), ∀ n < j r,
        row n ∈ Submodule.span K (Set.range fun i : Fin r ↦ row (j ⟨i.1, by omega⟩))) := by
  classical
  have hex : ∀ k : ℕ, k ≤ m + 1 →
      ∃ (j : Fin k → ℕ),
        StrictMono j ∧
        LinearIndependent K (fun i : Fin k ↦ row (j i)) ∧
        (∀ r : Fin k, ∀ n < j r,
          row n ∈ Submodule.span K (Set.range fun i : Fin r ↦ row (j ⟨i.1, by omega⟩))) := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, fun r ↦ r.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨j₀, hmono₀, hli₀, hmin₀⟩ := ih (by omega)
      let S : Submodule K (Fin (m + 1) → K) :=
        Submodule.span K (Set.range fun i : Fin k ↦ row (j₀ i))
      have hS_ne : S ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank K S = k := by
          simpa [S] using finrank_span_eq_card hli₀
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfin
        omega
      have hex_n : ∃ n : ℕ, row n ∉ S := by
        by_contra hnot
        push Not at hnot
        exact hS_ne (top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hnot)))
      let n₀ := Nat.find hex_n
      have hn₀ : row n₀ ∉ S := Nat.find_spec hex_n
      have hn₀_min : ∀ n < n₀, row n ∈ S := fun n hn ↦ not_not.mp (Nat.find_min hex_n hn)
      have hjk_lt : ∀ i : Fin k, j₀ i < n₀ := by
        intro i
        by_contra hle
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hgt
        · exact hn₀ (heq ▸ Submodule.subset_span ⟨i, rfl⟩)
        · have hsub : (Set.range fun y : Fin i ↦ row (j₀ ⟨y.1, by omega⟩)) ⊆
              Set.range fun y : Fin k ↦ row (j₀ y) := fun _ ⟨y, hy⟩ ↦ ⟨⟨y.1, by omega⟩, hy⟩
          exact hn₀ (Submodule.span_mono hsub (hmin₀ i n₀ hgt))
      let j : Fin (k + 1) → ℕ := fun i ↦ if hi : i.1 < k then j₀ ⟨i.1, hi⟩ else n₀
      have hmono : StrictMono j := by
        intro a b hab
        by_cases hb : b.1 < k
        · have ha : a.1 < k := lt_trans hab hb
          simpa [j, ha, hb] using hmono₀ (show (⟨a.1, ha⟩ : Fin k) < ⟨b.1, hb⟩ from hab)
        · have ha : a.1 < k := by omega
          simpa [j, ha, hb] using hjk_lt ⟨a.1, ha⟩
      have hli : LinearIndependent K (fun i : Fin (k + 1) ↦ row (j i)) := by
        have hsnoc : (fun i : Fin (k + 1) ↦ row (j i)) =
            Fin.snoc (fun i : Fin k ↦ row (j₀ i)) (row n₀) := by
          ext i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [j]
          · simp [j, i'.2]
        exact hsnoc ▸ linearIndependent_snoc hli₀ hn₀
      refine ⟨j, hmono, hli, fun r n hn ↦ ?_⟩
      by_cases hr : r.1 < k
      · simp only [j, dite_eq_left hr] at hn
        have hrange : (Set.range fun i : Fin r ↦ row (j ⟨i.1, by omega⟩)) =
            Set.range fun i : Fin (⟨r.1, hr⟩ : Fin k) ↦ row (j₀ ⟨i.1, by omega⟩) := by
          ext x
          exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, y.2⟩, by simpa [j, lt_trans y.2 hr] using hy⟩,
            fun ⟨y, hy⟩ ↦ ⟨⟨y.1, y.2⟩, by simpa [j, lt_trans y.2 hr] using hy⟩⟩
        exact hrange ▸ hmin₀ ⟨r.1, hr⟩ n hn
      · have hrk : r.1 = k := by omega
        simp only [j, dite_eq_right hr] at hn
        have hrange : (Set.range fun i : Fin r ↦ row (j ⟨i.1, by omega⟩)) =
            Set.range fun i : Fin k ↦ row (j₀ i) := by
          ext x
          exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, by omega⟩, by simpa [j, show y.1 < k by omega] using hy⟩,
            fun ⟨y, hy⟩ ↦ ⟨⟨y.1, by omega⟩, by simpa [j, y.2] using hy⟩⟩
        exact hrange ▸ hn₀_min n hn
  obtain ⟨j, hmono, hli, hmin⟩ := hex (m + 1) (le_refl _)
  have hli' : LinearIndependent K (Matrix.of fun r c ↦ row (j r) c).row := hli
  exact ⟨j, hmono,
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli')).ne_zero,
    hmin⟩

private lemma exists_orderSequence_det_ne_zero {K : Type*} [Field K] {m : ℕ}
    (row : ℕ → Fin (m + 1) → K) (hrow0 : row 0 ≠ 0)
    (hspan : Submodule.span K (Set.range row) = ⊤) :
    ∃ (ε : Fin (m + 1) → ℕ), Fin.IsOrderSequence ε ∧ (Matrix.of fun r c ↦ row (ε r) c).det ≠ 0 := by
  obtain ⟨j, hmono, hdet, hmin⟩ := exists_strictMono_det_ne_zero row hspan
  refine ⟨j, ⟨by_contra fun hj0_ne ↦ hrow0 ?_, hmono⟩, hdet⟩
  have h0 := hmin 0 0 (Nat.pos_of_ne_zero hj0_ne)
  have : IsEmpty (Fin (0 : Fin (m + 1))) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
  rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h0

end GreedyOrderSequence

section ConstantKernelAndSchmidt

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Constant kernel of separating Hasse--Schmidt higher derivations**: if `F / k` is an
algebraic function field with `k` algebraically closed in `F` and `x ∈ F` is separating, then
`z ∈ F` satisfies `hasseDerivOfSeparating hx n z = 0` for all `n ≥ 1` if and only if
`z ∈ Set.range (algebraMap k F)`. -/
theorem ker_hasseDerivOfSeparating (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    (∀ n ≥ 1, hasseDerivOfSeparating hx n z = 0) ↔ z ∈ Set.range (algebraMap k F) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hker := kerSubalgebra_hasseDerivOfSeparating hex hx
  rw [← Algebra.mem_bot, ← hker, mem_kerSubalgebra_iff]

/-- **F. K. Schmidt's Wronskian linear independence criterion**: over an algebraic function field
`F / k` with `k` algebraically closed in `F` and separating element `x`, a tuple
`φ : Fin (m + 1) → F` is `k`-linearly independent if and only if there exists an order sequence
`ε : Fin (m + 1) → ℕ` (`ε 0 = 0` and `StrictMono ε`) whose Hasse--Schmidt Wronskian determinant
`Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating hx r z) ε φ` is nonzero. -/
theorem wronskianDet_hasseDerivOfSeparating_ne_zero_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] {m : ℕ} (φ : Fin (m + 1) → F) :
    LinearIndependent k φ ↔
      ∃ ε : Fin (m + 1) → ℕ, Fin.IsOrderSequence ε ∧
        Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating hx r z) ε φ ≠ 0 := by
  let D := hasseDerivOfSeparating hx
  have hND : D.IsNormalized := isNormalized_hasseDerivOfSeparating hx
  have hItD : D.IsIterative := isIterative_hasseDerivOfSeparating hx
  refine ⟨fun hli ↦ ?_, fun ⟨ε, _, hdet⟩ ↦ ?_⟩
  · let row : ℕ → Fin (m + 1) → F := fun n c ↦ D n (φ c)
    have hrow0 : row 0 ≠ 0 := fun h0 ↦
      hli.ne_zero 0 (by simpa [row, hND.apply_zero] using congr_fun h0 0)
    have hspan : Submodule.span F (Set.range row) = ⊤ := by
      by_contra hne_top
      have hnot : ¬ ∀ w, w ∈ Submodule.span F (Set.range row) :=
        fun hall ↦ hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      obtain ⟨u₀, hu₀_ne, _, hu₀_span⟩ := exists_dual_coord_of_notMem_span hw
      have hu₀_orth : ∀ n : ℕ, ∑ c, u₀ c * row n c = 0 :=
        fun n ↦ hu₀_span (row n) (Submodule.subset_span ⟨n, rfl⟩)
      classical
      let supp (g : Fin (m + 1) → F) : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun c ↦ g c ≠ 0)
      have hsupp_ne : ∀ g : Fin (m + 1) → F, g ≠ 0 → (supp g).Nonempty := by
        intro g hg
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      let P_supp : ℕ → Prop := fun s ↦
        ∃ u : Fin (m + 1) → F, u ≠ 0 ∧ (supp u).card = s ∧ ∀ n : ℕ, ∑ c, u c * row n c = 0
      have hex_s : ∃ s, P_supp s := ⟨(supp u₀).card, u₀, hu₀_ne, rfl, hu₀_orth⟩
      let s_min := Nat.find hex_s
      obtain ⟨u, hu_ne, hu_card, hu_orth⟩ := Nat.find_spec hex_s
      obtain ⟨j₀, hj₀⟩ := hsupp_ne u hu_ne
      have huj₀ : u j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
      let u' : Fin (m + 1) → F := fun c ↦ (u j₀)⁻¹ * u c
      have hu'_j₀ : u' j₀ = 1 := inv_mul_cancel₀ huj₀
      have hu'_supp : supp u' = supp u := by
        ext c
        simp [supp, u', inv_ne_zero huj₀]
      have hu'_orth : ∀ n : ℕ, ∑ c, u' c * row n c = 0 := fun n ↦ by
        simp only [u', mul_assoc, ← Finset.mul_sum, hu_orth n, mul_zero]
      have hu'_const : ∀ r ≥ 1, ∀ c, D r (u' c) = 0 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr
          let v : Fin (m + 1) → F := fun c ↦ D r (u' c)
          have hv_orth : ∀ n : ℕ, ∑ c, v c * row n c = 0 := by
            intro n
            have h0' := congr_arg (D r) (hu'_orth n)
            rw [map_sum, map_zero] at h0'
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            have hterm : ∀ c ∈ Finset.univ,
                D (r' + 1) (u' c * row n c) =
                  v c * row n c + u' c * ((r' + 1 + n).choose (r' + 1) • row (r' + 1 + n) c) := by
              intro c _
              rw [D.apply_mul_eq_sum_range, Finset.sum_range_succ', Finset.sum_range_succ]
              have hmid : ∑ i ∈ Finset.range r',
                  D (i + 1) (u' c) * D (r' + 1 - (i + 1)) (row n c) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  rw [Finset.mem_range] at hi
                  rw [ih (i + 1) (by omega) (Nat.succ_pos i) c, zero_mul]
              simp only [Nat.sub_zero, Nat.sub_self, hND.apply_zero, hmid, zero_add]
              rw [add_comm]
              have hstep : u' c * D (r' + 1) (row n c) =
                  u' c * ((r' + 1 + n).choose (r' + 1) • row (r' + 1 + n) c) := by
                change u' c * D (r' + 1) (D n (φ c)) =
                  u' c * ((r' + 1 + n).choose (r' + 1) • D (r' + 1 + n) (φ c))
                rw [hItD (r' + 1) n (φ c)]
              rw [hstep, add_comm]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h0'
            have hright : ∑ c, u' c * ((r' + 1 + n).choose (r' + 1) • row (r' + 1 + n) c) = 0 := by
              have hpull : ∑ c, u' c * ((r' + 1 + n).choose (r' + 1) • row (r' + 1 + n) c) =
                  ((r' + 1 + n).choose (r' + 1) : F) * ∑ c, u' c * row (r' + 1 + n) c := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [nsmul_eq_mul]; ring
              rw [hpull, hu'_orth (r' + 1 + n), mul_zero]
            rwa [hright, add_zero] at h0'
          by_contra hv_ne
          push Not at hv_ne
          have hv_ne' : v ≠ 0 := fun h0 ↦ by
            obtain ⟨c, hc⟩ := hv_ne; exact hc (congr_fun h0 c)
          have hv_sub : supp v ⊆ (supp u').erase j₀ := by
            intro c hc
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨?_, Finset.mem_univ c, ?_⟩
            · rintro rfl
              obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              have hj0 : v c = 0 := by dsimp [v]; rw [hu'_j₀]; exact D.apply_succ_one r'
              exact (Finset.mem_filter.mp hc).2 hj0
            · intro huc
              exact (Finset.mem_filter.mp hc).2 (by dsimp [v]; rw [huc, map_zero])
          have hv_lt : (supp v).card < s_min := by
            calc (supp v).card ≤ ((supp u').erase j₀).card := Finset.card_le_card hv_sub
              _ < (supp u').card := Finset.card_erase_lt_of_mem (by rw [hu'_supp]; exact hj₀)
              _ = s_min := by rw [hu'_supp]; exact hu_card
          exact Nat.find_min hex_s hv_lt ⟨v, hv_ne', rfl, hv_orth⟩
      have hu'_k : ∀ c, ∃ a : k, algebraMap k F a = u' c := fun c ↦
        (ker_hasseDerivOfSeparating hF hex (hx := hx) (u' c)).mp (fun r hr ↦ hu'_const r hr c)
      choose a ha using hu'_k
      have hrel : ∑ c : Fin (m + 1), a c • φ c = 0 :=
        calc ∑ c : Fin (m + 1), a c • φ c
            = ∑ c : Fin (m + 1), u' c * row 0 c :=
              Finset.sum_congr rfl fun c _ ↦ by simp [Algebra.smul_def, ha c, row, hND.apply_zero]
          _ = 0 := hu'_orth 0
      have ha_zero := Fintype.linearIndependent_iff.mp hli a hrel j₀
      exact one_ne_zero (by rw [← hu'_j₀, ← ha j₀, ha_zero, map_zero] : (1 : F) = 0)
    exact exists_orderSequence_det_ne_zero row hrow0 hspan
  · rw [Fintype.linearIndependent_iff]
    intro a hsum
    have hmul : (Matrix.wronskianMatrix (fun r z ↦ D r z) ε φ).mulVec
        (fun c ↦ algebraMap k F (a c)) = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.wronskianMatrix_apply]
      have hDr := congr_arg (D (ε r)) hsum
      rw [map_sum, map_zero] at hDr
      rw [← hDr]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Algebra.smul_def, D.apply_mul_eq_sum_range, Finset.sum_range_succ']
      have htail : ∑ i ∈ Finset.range (ε r),
          D (i + 1) (algebraMap k F (a c)) * D (ε r - (i + 1)) (φ c) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [D.apply_algebraMap]; simp
      rw [htail, zero_add, Nat.sub_zero, hND.apply_zero, mul_comm]
    have hvec0 : (fun c ↦ algebraMap k F (a c)) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    intro c
    exact (algebraMap k F).injective (by simpa using congr_fun hvec0 c)

/-- Existence of a Hasse--Schmidt order sequence with nonzero Wronskian determinant for any
`k`-linearly independent tuple in an algebraic function field with exact constant field. -/
theorem exists_orderSequence_hasseDerivOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] {m : ℕ} {φ : Fin (m + 1) → F} (hli : LinearIndependent k φ) :
    ∃ ε : Fin (m + 1) → ℕ, Fin.IsOrderSequence ε ∧
      Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating hx r z) ε φ ≠ 0 :=
  (wronskianDet_hasseDerivOfSeparating_ne_zero_iff hF hex hx φ).mp hli

end ConstantKernelAndSchmidt

section LocalOrderBounds

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma residueField_span_powerSeries_coeffs_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) [Algebra.IsSeparable k P.ResidueField]
    {t : F} (ht : P.ord t = 1) (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {m : ℕ} {φ : Fin (m + 1) → F} (hli : LinearIndependent k φ) (hφ_int : ∀ c, φ c ∈ P.integers) :
    Submodule.span P.ResidueField
      (Set.range fun n : ℕ ↦ fun c : Fin (m + 1) ↦
        PowerSeries.coeff n (P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩)) = ⊤ := by
  let f : Fin (m + 1) → PowerSeries P.ResidueField :=
    fun c ↦ P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩
  have hf_li : LinearIndependent P.ResidueField f := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    obtain ⟨ε, _, hdet⟩ := exists_orderSequence_hasseDerivOfSeparating hF hex htr hli
    let e := P.laurentSeriesExpansionResidueField ht
    have hdet_e : (Matrix.of fun r c ↦ LaurentSeries.hasseDeriv P.ResidueField (ε r)
        (e (φ c))).det ≠ 0 := by
      have hmap := Matrix.map_wronskianDet e.toRingHom
        (fun r z ↦ hasseDerivOfSeparating htr r z) ε φ
      have heq : (Matrix.of fun r c ↦ e.toRingHom (hasseDerivOfSeparating htr (ε r) (φ c))) =
          Matrix.of fun r c ↦ LaurentSeries.hasseDeriv P.ResidueField (ε r) (e (φ c)) :=
        Matrix.ext fun r c ↦
          P.laurentSeriesExpansionResidueField_hasseDerivOfSeparating ht htr (ε r) (φ c)
      rw [heq] at hmap
      rw [← hmap]
      exact (map_ne_zero_iff e.toRingHom e.injective).mpr hdet
    have hmul : (Matrix.of fun r c ↦ LaurentSeries.hasseDeriv P.ResidueField (ε r)
        (e (φ c))).mulVec (fun c ↦ algebraMap P.ResidueField P.ResidueField⸨X⸩ (v c)) = 0 := by
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
      have hDr : LaurentSeries.hasseDeriv P.ResidueField (ε r)
          (∑ c, v c • (f c : LaurentSeries P.ResidueField)) = 0 := by
        have hcoe : (∑ c, v c • (f c : LaurentSeries P.ResidueField)) =
            ((∑ c, v c • f c : PowerSeries P.ResidueField) : LaurentSeries P.ResidueField) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ext i
          simp [PowerSeries.coeff_coe]
        rw [hcoe, hv, map_zero, map_zero]
      rw [map_sum] at hDr
      rw [← hDr]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [LinearMap.map_smul, mul_comm, TauCeti.laurentSeries_algebraMap_mul_eq_smul,
        P.laurentSeriesExpansionResidueField_coe ht ⟨φ c, hφ_int c⟩]
    have hvec0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_e hmul
    intro c
    exact (algebraMap P.ResidueField P.ResidueField⸨X⸩).injective
      (by simpa using congr_fun hvec0 c)
  by_contra hne_top
  have hnot : ¬ ∀ w, w ∈ Submodule.span P.ResidueField
      (Set.range fun n : ℕ ↦ fun c : Fin (m + 1) ↦ PowerSeries.coeff n (f c)) :=
    fun hall ↦ hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  obtain ⟨v, hv_ne, _, hv_span⟩ := exists_dual_coord_of_notMem_span hw
  have hv_sum : ∑ c, v c • f c = 0 := by
    ext n
    rw [map_sum, map_zero]
    simpa [smul_eq_mul] using
      hv_span (fun c ↦ PowerSeries.coeff n (f c)) (Submodule.subset_span ⟨n, rfl⟩)
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hf_li v hv_sum))

private lemma wronskianDet_integers_ne_zero_and_ord_eq_zero (P : Place k F)
    [Algebra.IsSeparable k P.ResidueField] {t : F} (ht : P.ord t = 1)
    (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] {m : ℕ} {φ : Fin (m + 1) → F}
    (hφ_int : ∀ c, φ c ∈ P.integers) (j : Fin (m + 1) → ℕ)
    (hdet_res : (Matrix.of fun r c ↦ PowerSeries.coeff (j r)
      (P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩)).det ≠ 0) :
    Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ ≠ 0 ∧
      P.ord (Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ) = 0 := by
  let W_int : Matrix (Fin (m + 1)) (Fin (m + 1)) P.integers :=
    Matrix.of fun r c ↦ ⟨hasseDerivOfSeparating htr (j r) (φ c),
      P.hasseDerivOfSeparating_mem_integers ht htr (hφ_int c) (j r)⟩
  have hres_det : IsLocalRing.residue P.integers W_int.det =
      (Matrix.of fun r c ↦ PowerSeries.coeff (j r)
        (P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩)).det := by
    rw [RingHom.map_det]
    congr 1; ext r c
    exact P.residue_hasseDerivOfSeparating ht htr (j r) ⟨φ c, hφ_int c⟩
  have hW_coe : (W_int.det : F) =
      Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ := by
    rw [Matrix.wronskianDet_eq_det, ← Subring.coe_subtype, RingHom.map_det]; rfl
  have hW_ne : Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ ≠ 0 := by
    intro h0
    have hW0 : W_int.det = 0 := Subtype.ext (hW_coe.trans h0)
    rw [hW0, map_zero] at hres_det
    exact hdet_res hres_det.symm
  have hord0 : P.ord (Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ) = 0 := by
    rw [← hW_coe]
    by_contra hne0
    have hnonneg := P.mem_integers_iff_ord_nonneg.mp W_int.det.2
    have hpos : 0 < P.ord (W_int.det : F) := lt_of_le_of_ne hnonneg (Ne.symm hne0)
    have hres0 := (P.residue_eq_zero_iff_ord_pos (hW_coe ▸ hW_ne)).mpr hpos
    exact hdet_res (hres_det.symm.trans hres0)
  exact ⟨hW_ne, hord0⟩

/-- **Existence of unit-order Hasse--Schmidt Wronskians at places with separable residue field**:
if `φ : Fin (m + 1) → F` is `k`-linearly independent and each `φ c ∈ P.integers`, then there
exists a strictly increasing sequence `j : Fin (m + 1) → ℕ` such that
`P.ord (Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ) = 0`. -/
theorem exists_strictMono_ord_wronskianDet_hasseDerivOfSeparating_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) [Algebra.IsSeparable k P.ResidueField]
    {t : F} (ht : P.ord t = 1) (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {m : ℕ} {φ : Fin (m + 1) → F} (hli : LinearIndependent k φ) (hφ_int : ∀ c, φ c ∈ P.integers) :
    ∃ j : Fin (m + 1) → ℕ,
      StrictMono j ∧
      Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ ≠ 0 ∧
      P.ord (Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ) = 0 := by
  let row : ℕ → Fin (m + 1) → P.ResidueField := fun n c ↦
    PowerSeries.coeff n (P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩)
  obtain ⟨j, hmono, hdet_res, _⟩ :=
    exists_strictMono_det_ne_zero row
      (residueField_span_powerSeries_coeffs_eq_top hF hex P ht htr hli hφ_int)
  obtain ⟨hW_ne, hord0⟩ := wronskianDet_integers_ne_zero_and_ord_eq_zero P ht htr hφ_int j hdet_res
  exact ⟨j, hmono, hW_ne, hord0⟩

/-- **Stöhr--Voloch local order sequence bound** at a rational place `P` (`P.degree = 1`) for a
`k`-linearly independent tuple `φ : Fin (m + 1) → F` of regular functions at `P` contained in the
Riemann--Roch space `riemannRochSpace E`: there exists a strictly increasing sequence
`j : Fin (m + 1) → ℕ` with `(j (Fin.last m) : ℤ) + E.coeff P ≤ E.degree` and nonzero
Hasse--Schmidt Wronskian determinant
`Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ ≠ 0`. -/
theorem exists_localOrderSequence_le_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) (hP : P.degree = 1)
    {t : F} (ht : P.ord t = 1) (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {E : Divisor k F} {m : ℕ} {φ : Fin (m + 1) → F} (hli : LinearIndependent k φ)
    (hφ_int : ∀ c, φ c ∈ P.integers) (hφ_mem : ∀ c, φ c ∈ riemannRochSpace E) :
    ∃ j : Fin (m + 1) → ℕ,
      StrictMono j ∧
      (j (Fin.last m) : ℤ) + E.coeff P ≤ E.degree ∧
      Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j φ ≠ 0 := by
  classical
  let _ : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_degree_eq_one hP
  let row : ℕ → Fin (m + 1) → P.ResidueField := fun n c ↦
    PowerSeries.coeff n (P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩)
  obtain ⟨j, hmono, hdet_res, hmin⟩ :=
    exists_strictMono_det_ne_zero row
      (residueField_span_powerSeries_coeffs_eq_top hF hex P ht htr hli hφ_int)
  obtain ⟨hW_ne, _⟩ := wronskianDet_integers_ne_zero_and_ord_eq_zero P ht htr hφ_int j hdet_res
  let S_prev : Submodule P.ResidueField (Fin (m + 1) → P.ResidueField) :=
    Submodule.span P.ResidueField
      (Set.range fun i : Fin m ↦ row (j ⟨i.1, by omega⟩))
  have hnot_prev : row (j (Fin.last m)) ∉ S_prev := by
    intro hmem
    have hli_rows : LinearIndependent P.ResidueField (Matrix.of fun r c ↦ row (j r) c).row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_res))
    have h1 := Fintype.linearIndependent_iff.mp hli_rows
    obtain ⟨f, hf_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    let coeff : Fin (m + 1) → P.ResidueField :=
      Fin.snoc (fun i : Fin m ↦ f i) (-1)
    have hsum0 : ∑ r : Fin (m + 1), coeff r • row (j r) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
      have hcast : ∑ x : Fin m, f x • row (j x.castSucc) = row (j (Fin.last m)) := by
        rw [← hf_eq, Finsupp.sum_fintype f (fun i a ↦ a • row (j ⟨i.1, by omega⟩))
          (fun _ ↦ zero_smul _ _)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rfl
      rw [hcast, add_neg_cancel]
    have hlast0 : coeff (Fin.last m) = 0 := h1 coeff hsum0 (Fin.last m)
    simp [coeff] at hlast0
  obtain ⟨v, hv_ne, _, hv_span⟩ := exists_dual_coord_of_notMem_span hnot_prev
  have hsurj := P.degree_eq_one_iff_algebraMap_surjective.mp hP
  choose a ha using fun c ↦ hsurj (v c)
  have ha_ne : a ≠ 0 :=
    fun h0 ↦ hv_ne (funext fun c ↦ by rw [← ha c, h0, Pi.zero_apply, map_zero]; rfl)
  let ψ : F := ∑ c : Fin (m + 1), a c • φ c
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ ha_ne (funext (Fintype.linearIndependent_iff.mp hli a h0))
  have hψ_int : ψ ∈ P.integers := Subring.sum_mem P.integers.toSubring fun c _ ↦ by
    rw [Algebra.smul_def]
    exact Subring.mul_mem P.integers.toSubring (algebraMap k P.integers (a c)).2 (hφ_int c)
  have hψ_mem : ψ ∈ riemannRochSpace E :=
    Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ (a c) (hφ_mem c)
  have hψ_filt : ψ ∈ P.filtration (j (Fin.last m)) := by
    rw [P.mem_filtration_iff, ← P.valuation_laurentSeriesExpansionResidueField ht,
      P.laurentSeriesExpansionResidueField_coe ht ⟨ψ, hψ_int⟩,
      LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro r hr
    by_cases hr0 : r < 0
    · simp [PowerSeries.coeff_coe, hr0]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n : ℤ) := ⟨r.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      simp only [PowerSeries.coeff_coe, show ¬((n : ℤ) < 0) by omega, ite_false,
        Int.natAbs_natCast]
      have hL_row : ∑ c, v c * row n c = 0 :=
        hv_span (row n) (hmin (Fin.last m) n (Int.ofNat_lt.mp hr))
      have hsum_exp : P.powerSeriesExpansionResidueField ht ⟨ψ, hψ_int⟩ =
          ∑ c, algebraMap k P.ResidueField (a c) •
            P.powerSeriesExpansionResidueField ht ⟨φ c, hφ_int c⟩ := by
        have hsub : (⟨ψ, hψ_int⟩ : P.integers) =
            ∑ c, algebraMap k P.integers (a c) * ⟨φ c, hφ_int c⟩ := by
          ext; push_cast [ψ, Algebra.smul_def]; rfl
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_mul, (P.powerSeriesExpansionResidueField ht).commutes (a c),
          PowerSeries.algebraMap_apply]
        ext i
        simp [PowerSeries.coeff_C_mul, Algebra.smul_def]
      rw [hsum_exp, map_sum, ← hL_row]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, smul_eq_mul, ha c, mul_comm]
  have hsingle_le : Finsupp.single P (((j (Fin.last m) : ℕ) : ℤ) + E.coeff P) ≤
      Divisor.principal hF (Units.mk0 ψ hψ_ne) + E := by
    intro Q
    rw [Finsupp.single_apply, Finsupp.add_apply]
    change (if P = Q then ((j (Fin.last m) : ℕ) : ℤ) + E.coeff P else 0) ≤
      (Divisor.principal hF (Units.mk0 ψ hψ_ne)).coeff Q + E.coeff Q
    rw [Divisor.coeff_principal, Units.val_mk0]
    split_ifs with hPQ
    · subst hPQ
      have hord_j : ((j (Fin.last m) : ℕ) : ℤ) ≤ P.ord ψ :=
        (P.mem_filtration_iff_le_ord hψ_ne).mp hψ_filt
      omega
    · have hord_E : -E.coeff Q ≤ Q.ord ψ := (mem_riemannRochSpace_iff_neg_le_ord hψ_ne).mp hψ_mem Q
      omega
  have hdeg_le := Divisor.degree_le_of_le hsingle_le
  rw [Divisor.degree_single, hP, Nat.cast_one, mul_one,
    Divisor.degree_add, Divisor.degree_principal, zero_add] at hdeg_le
  exact ⟨j, hmono, hdeg_le, hW_ne⟩

/-- **Pole-shifted Stöhr--Voloch local order sequence bound** at a rational place `P`
(`P.degree = 1`) for an arbitrary divisor `E`: if `φ : Fin (m + 1) → F` is `k`-linearly
independent with each `φ c ∈ riemannRochSpace E`, then `ψ c := t ^ E.coeff P * φ c` satisfies
`j (Fin.last m) ≤ E.degree` for a strictly increasing order tuple `j` with nonzero Wronskian. -/
theorem exists_localOrderSequence_shift_le_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) (hP : P.degree = 1)
    {t : F} (ht : P.ord t = 1) (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {E : Divisor k F} {m : ℕ} {φ : Fin (m + 1) → F} (hli : LinearIndependent k φ)
    (hφ_mem : ∀ c, φ c ∈ riemannRochSpace E) :
    ∃ j : Fin (m + 1) → ℕ,
      StrictMono j ∧
      (j (Fin.last m) : ℤ) ≤ E.degree ∧
      Matrix.wronskianDet (fun r z ↦ hasseDerivOfSeparating htr r z) j
        (fun c ↦ t ^ E.coeff P * φ c) ≠ 0 := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have htp_ne : t ^ E.coeff P ≠ 0 := zpow_ne_zero _ ht0
  let tu : Fˣ := Units.mk0 (t ^ E.coeff P) htp_ne
  let E' : Divisor k F := E - Divisor.principal hF tu
  have hψ_li : LinearIndependent k (fun c ↦ t ^ E.coeff P * φ c) := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum c
    have hsum' : t ^ E.coeff P * ∑ i, a i • φ i = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    exact Fintype.linearIndependent_iff.mp hli a
      ((mul_eq_zero.mp hsum').resolve_left htp_ne) c
  have hψ_mem : ∀ c, t ^ E.coeff P * φ c ∈ riemannRochSpace E' := fun c ↦
    mul_mem_riemannRochSpace_sub_principal hF tu (hφ_mem c)
  have hψ_int : ∀ c, t ^ E.coeff P * φ c ∈ P.integers := by
    intro c
    rw [← P.mem_filtration_zero_iff]
    have h1 : t ^ E.coeff P ∈ P.filtration (E.coeff P) := by
      simpa [ht] using P.mem_filtration_ord (t ^ E.coeff P)
    have h2 : φ c ∈ P.filtration (-E.coeff P) := by
      rcases eq_or_ne (φ c) 0 with h0 | h0
      · simp [h0]
      · exact (P.mem_filtration_iff_le_ord h0).mpr
          ((mem_riemannRochSpace_iff_neg_le_ord h0).mp (hφ_mem c) P)
    simpa [add_neg_cancel] using P.mul_mem_filtration h1 h2
  obtain ⟨j, hmono, hdeg, hdet⟩ :=
    exists_localOrderSequence_le_degree hF hex P hP ht htr hψ_li hψ_int hψ_mem
  have hE'_coeff : E'.coeff P = 0 := by
    change (E - Divisor.principal hF tu) P = 0
    rw [Finsupp.sub_apply]
    change E.coeff P - (Divisor.principal hF tu).coeff P = 0
    rw [Divisor.coeff_principal]
    simp [tu, ht]
  have hE'_deg : E'.degree = E.degree := by
    simp [E', Divisor.degree_sub, Divisor.degree_principal]
  rw [hE'_coeff, add_zero, hE'_deg] at hdeg
  exact ⟨j, hmono, hdeg, hdet⟩

end LocalOrderBounds

end TauCeti.IsFunctionField

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Algebra
namespace HigherDerivation

section Witnesses

/-- Non-vacuity witness in characteristic `2`: on `RatFunc (ZMod 2)`, `ratFuncHasseDeriv (ZMod 2)`
satisfies `D 1 X = 1`, `D 1 (X ^ 2) = 0`, and `D 2 (X ^ 2) = 1`. -/
theorem ratFuncHasseDeriv_zmodTwo_witness :
    let D := ratFuncHasseDeriv (ZMod 2)
    D 1 (RatFunc.X : RatFunc (ZMod 2)) = 1 ∧
    D 1 ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) = 0 ∧
    D 2 ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) = 1 := by
  intro D
  have h1X : D 1 (RatFunc.X : RatFunc (ZMod 2)) = 1 := by simp [D, ratFuncHasseDeriv_X]
  have h1X2 : D 1 ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) = 0 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ratFuncHasseDeriv_algebraMap_polynomial,
      Polynomial.hasseDeriv_X_pow]
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  have h2X2 : D 2 ((RatFunc.X : RatFunc (ZMod 2)) ^ 2) = 1 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ratFuncHasseDeriv_algebraMap_polynomial,
      Polynomial.hasseDeriv_X_pow]
    simp
  exact ⟨h1X, h1X2, h2X2⟩

/-- Non-vacuity witness for F. K. Schmidt's Wronskian criterion: on `RatFunc k` over any field `k`,
the monomial tuple `(1, X, X ^ 2)` is `k`-linearly independent and has Hasse--Schmidt Wronskian
determinant equal to `1 ≠ 0` at the classical order sequence `(0, 1, 2)`. -/
theorem ratFunc_wronskianDet_monomialTuple_witness (k : Type*) [Field k] :
    let φ : Fin 3 → RatFunc k := fun i ↦ (RatFunc.X : RatFunc k) ^ (i : ℕ)
    let ε : Fin 3 → ℕ := fun i ↦ (i : ℕ)
    LinearIndependent k φ ∧
    Fin.IsOrderSequence ε ∧
    Matrix.wronskianDet (fun r z ↦ ratFuncHasseDeriv k r z) ε φ = 1 := by
  intro φ ε
  have hli : LinearIndependent k φ := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum i
    have hpoly : algebraMap k[X] (RatFunc k)
        (∑ j : Fin 3, Polynomial.monomial (j : ℕ) (a j)) = 0 := by
      rw [map_sum, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RatFunc.algebraMap_monomial, ← RatFunc.algebraMap_eq_C, ← Algebra.smul_def]
    have hp0 := IsFractionRing.injective k[X] (RatFunc k) (hpoly.trans (map_zero _).symm)
    have hc := congr_arg (fun p : k[X] ↦ p.coeff (i : ℕ)) hp0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    simpa [Finsupp.single_apply, Fin.val_inj] using hc
  have hdet : Matrix.wronskianDet (fun r z ↦ ratFuncHasseDeriv k r z) ε φ = 1 := by
    have hmat : Matrix.wronskianMatrix (fun r z ↦ ratFuncHasseDeriv k r z) ε φ =
        (Matrix.wronskianMatrix (fun r (f : k[X]) ↦ f.hasseDeriv r) ε
          (Polynomial.monomialTuple k 2)).map (algebraMap k[X] (RatFunc k)) := by
      ext r c
      simp only [Matrix.wronskianMatrix_apply, Matrix.map_apply, Polynomial.monomialTuple_apply, φ]
      rw [← RatFunc.algebraMap_X, ← map_pow, ratFuncHasseDeriv_algebraMap_polynomial]
    rw [Matrix.wronskianDet_eq_det, hmat]
    change ((algebraMap k[X] (RatFunc k)).mapMatrix _).det = 1
    rw [← RingHom.map_det]
    have h1 := Polynomial.wronskianDet_hasseDeriv_monomialTuple_eq_one (R := k) 2
    rw [Matrix.wronskianDet_eq_det] at h1
    rw [h1, map_one]
  exact ⟨hli, ⟨rfl, fun _ _ h ↦ h⟩, hdet⟩

end Witnesses

end HigherDerivation
end Algebra
