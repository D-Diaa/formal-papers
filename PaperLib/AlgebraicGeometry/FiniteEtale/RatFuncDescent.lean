module

public import PaperLib.AlgebraicGeometry.FiniteEtale.TorusCurveClassification

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Constant-Field Descent in Rational Function Fields and Laurent Integrality

Reusable algebraic infrastructure supporting higher-dimensional torus tame classification:

1. **Coefficientwise integrality on Laurent polynomials**
   (`isIntegral_coeff_of_isIntegral_laurent`): if `f ∈ Ω[U, U⁻¹]` is integral over `R[U, U⁻¹]`
   (`R`, `Ω` integral domains with `Algebra R Ω`), then every coefficient `f.coeff k` is integral
   over `R`.
2. **Constant-field descent in `RatFunc Ω / RatFunc E`**
   (`exists_constant_subextension_of_separable_ratFunc`): for any field `E` with algebraic closure
   `Ω := AlgebraicClosure E`, every finite separable intermediate field `F₂ / RatFunc E` inside
   `RatFunc Ω` is the rational-function field `RatFunc L₀` of a finite separable intermediate field
   `L₀ / E` inside `Ω`.
3. **Laurent coefficient membership from rational-function descent**
   (`coeff_mem_of_laurentToRatFunc_mem_ratFunc`): if `f ∈ Ω[U, U⁻¹]` maps under `laurentToRatFunc Ω`
   into the image of `RatFunc L₀`, then every coefficient `f.coeff k` lies in `L₀`.

## Main results

* `AlgebraicGeometry.FiniteEtale.laurentMapRingHom`
* `AlgebraicGeometry.FiniteEtale.isIntegral_coeff_of_isIntegral_laurent`
* `AlgebraicGeometry.FiniteEtale.ratFuncMapRingHom`
* `AlgebraicGeometry.FiniteEtale.exists_constant_subextension_of_separable_ratFunc`
* `AlgebraicGeometry.FiniteEtale.coeff_mem_of_laurentToRatFunc_mem_ratFunc`
-/

public section

open Polynomial
open scoped LaurentPolynomial

universe u

namespace AlgebraicGeometry.FiniteEtale

section ConstantFieldDescent

/-! ### 1. Coefficientwise Integrality on Laurent Polynomials -/

/-- Coefficientwise ring homomorphism `LaurentPolynomial R →+* LaurentPolynomial S` induced by
`f : R →+* S`. -/
noncomputable def laurentMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom ℤ f

@[simp]
theorem laurentMapRingHom_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    laurentMapRingHom f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) :=
  AddMonoidAlgebra.mapRingHom_single f (0 : ℤ) r

@[simp]
theorem laurentMapRingHom_T {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    laurentMapRingHom f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single n (1 : R)) =
    AddMonoidAlgebra.single n (1 : S)
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

@[simp]
theorem laurentMapRingHom_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : LaurentPolynomial R) (k : ℤ) :
    (laurentMapRingHom f p).coeff k = f (p.coeff k) :=
  AddMonoidAlgebra.coeff_mapRingHom f p k

@[simp]
theorem laurentMapRingHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (laurentMapRingHom g).comp (laurentMapRingHom f) = laurentMapRingHom (g.comp f) :=
  (AddMonoidAlgebra.mapRingHom_comp (M := ℤ) g f).symm

@[simp]
theorem laurentMapRingHom_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) (p : LaurentPolynomial R) :
    laurentMapRingHom g (laurentMapRingHom f p) = laurentMapRingHom (g.comp f) p :=
  RingHom.congr_fun (laurentMapRingHom_comp g f) p

theorem coeff_toLaurent_ofNat {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective
    (AddMonoidAlgebra.coeff p) n

theorem coeff_toLaurent_negSucc {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    p.toLaurent.coeff (Int.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range (f := (Nat.castEmbedding : ℕ → ℤ))
    (x := AddMonoidAlgebra.coeff p) (a := Int.negSucc n) ?_
  rintro ⟨m, hm⟩
  exact Int.noConfusion hm

private lemma coeff_mul_T_eq {R : Type*} [CommRing R] (f : LaurentPolynomial R) (m k : ℤ) :
    (f * LaurentPolynomial.T m).coeff k = f.coeff (k - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add x y ihx ihy =>
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihx, ihy]
  | C_mul_T n r =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (n + m) r) k = (Finsupp.single n r) (k - m)
    simp only [Finsupp.single_apply]
    by_cases h : n + m = k
    · have h' : n = k - m := by omega
      simp [h']
    · have h' : n ≠ k - m := by omega
      simp [h, h']

@[simp]
theorem laurentMapRingHom_toLaurent {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Polynomial R) :
    laurentMapRingHom f p.toLaurent = (p.map f).toLaurent := by
  ext k
  rw [laurentMapRingHom_coeff]
  cases k with
  | ofNat n =>
    change f (p.toLaurent.coeff (n : ℤ)) = (p.map f).toLaurent.coeff (n : ℤ)
    rw [coeff_toLaurent_ofNat, coeff_toLaurent_ofNat, Polynomial.coeff_map]
  | negSucc n =>
    rw [coeff_toLaurent_negSucc, coeff_toLaurent_negSucc, map_zero]

theorem laurentMapRingHom_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (laurentMapRingHom f) := by
  intro p q hpq
  ext k
  apply hf
  simpa only [laurentMapRingHom_coeff] using congrArg (fun x : LaurentPolynomial S ↦ x.coeff k) hpq

/-- If `f : LaurentPolynomial Ω` is integral over `LaurentPolynomial R` (via the coefficientwise
algebra map `R → Ω` for commutative rings `R` and `Ω`), then every Laurent coefficient `f.coeff k`
is integral over `R`. -/
theorem isIntegral_coeff_of_isIntegral_laurent {R Ω : Type u} [CommRing R]
    [CommRing Ω] [Algebra R Ω] (f : LaurentPolynomial Ω)
    (hf : let _ : Algebra (LaurentPolynomial R) (LaurentPolynomial Ω) :=
        (laurentMapRingHom (algebraMap R Ω)).toAlgebra
      _root_.IsIntegral (LaurentPolynomial R) f) (k : ℤ) :
    _root_.IsIntegral R (f.coeff k) := by
  let _ : Algebra (LaurentPolynomial R) (LaurentPolynomial Ω) :=
    (laurentMapRingHom (algebraMap R Ω)).toAlgebra
  let _ : Algebra (Polynomial R) (LaurentPolynomial Ω) :=
    ((laurentMapRingHom (algebraMap R Ω)).comp
      (algebraMap (Polynomial R) (LaurentPolynomial R))).toAlgebra
  have : IsScalarTower (Polynomial R) (LaurentPolynomial R) (LaurentPolynomial Ω) :=
    .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization
      (M := Submonoid.powers (Polynomial.X : Polynomial R)) (Rₘ := LaurentPolynomial R) f hf
  obtain ⟨n, p, hfp⟩ := f.exists_T_pow
  let M : ℕ := max m n
  have hM_ge_m : m ≤ M := le_max_left m n
  have hM_ge_n : n ≤ M := le_max_right m n
  have hmul_eq : (⟨Polynomial.X ^ m, m, rfl⟩ : Submonoid.powers (Polynomial.X : Polynomial R)) • f =
      LaurentPolynomial.T (m : ℤ) * f := by
    change algebraMap (Polynomial R) (LaurentPolynomial Ω) (Polynomial.X ^ m) * f = _
    change laurentMapRingHom (algebraMap R Ω) (Polynomial.X ^ m : Polynomial R).toLaurent * f = _
    rw [laurentMapRingHom_toLaurent, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.toLaurent_X_pow]
  rw [hmul_eq] at hm
  let q : Polynomial Ω := p * Polynomial.X ^ (M - n)
  have hq_eq : q.toLaurent = LaurentPolynomial.T ((M - m : ℕ) : ℤ) *
      (LaurentPolynomial.T (m : ℤ) * f) := by
    rw [show q = p * Polynomial.X ^ (M - n) from rfl, map_mul, Polynomial.toLaurent_X_pow, hfp]
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc (LaurentPolynomial.T ((M - m : ℕ) : ℤ)),
      ← LaurentPolynomial.T_add, mul_comm f]
    have hexp : (n : ℤ) + ((M - n : ℕ) : ℤ) = ((M - m : ℕ) : ℤ) + (m : ℤ) := by
      exact_mod_cast (Nat.add_sub_of_le hM_ge_n).trans (Nat.sub_add_cancel hM_ge_m).symm
    rw [hexp]
  have hTMm_int : _root_.IsIntegral (Polynomial R)
      (LaurentPolynomial.T ((M - m : ℕ) : ℤ) : LaurentPolynomial Ω) := by
    have hEq : (LaurentPolynomial.T ((M - m : ℕ) : ℤ) : LaurentPolynomial Ω) =
        algebraMap (Polynomial R) (LaurentPolynomial Ω) (Polynomial.X ^ (M - m)) := by
      change _ = laurentMapRingHom (algebraMap R Ω)
        (Polynomial.X ^ (M - m) : Polynomial R).toLaurent
      rw [laurentMapRingHom_toLaurent, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.toLaurent_X_pow]
    rw [hEq]
    exact isIntegral_algebraMap
  have hq_laur_int : _root_.IsIntegral (Polynomial R) q.toLaurent := by
    rw [hq_eq]
    exact hTMm_int.mul hm
  let _ : Algebra (Polynomial R) (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap R Ω)).toAlgebra
  have hq_int : _root_.IsIntegral (Polynomial R) q := by
    obtain ⟨P, hPmon, hPeval⟩ := hq_laur_int
    refine ⟨P, hPmon, ?_⟩
    apply Polynomial.toLaurent_injective
    rw [map_zero]
    have hcomp : ((Polynomial.toLaurent : Polynomial Ω →+* LaurentPolynomial Ω).comp
        (Polynomial.mapRingHom (algebraMap R Ω))) =
        algebraMap (Polynomial R) (LaurentPolynomial Ω) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
        change (Polynomial.C (algebraMap R Ω r)).toLaurent =
          laurentMapRingHom (algebraMap R Ω) (Polynomial.C r).toLaurent
        rw [laurentMapRingHom_toLaurent, Polynomial.map_C]
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
        change Polynomial.X.toLaurent = laurentMapRingHom (algebraMap R Ω) Polynomial.X.toLaurent
        rw [laurentMapRingHom_toLaurent, Polynomial.map_X]
    have hhom := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap R Ω))
      (Polynomial.toLaurent : Polynomial Ω →+* LaurentPolynomial Ω) q
    rw [hcomp] at hhom
    exact hhom.trans hPeval
  have hq_coeffs : ∀ j : ℕ, _root_.IsIntegral R (q.coeff j) :=
    (Polynomial.isIntegral_iff_isIntegral_coeff (R := R) (S := Ω)).mp hq_int
  have hq_eq_f : q.toLaurent = f * LaurentPolynomial.T (M : ℤ) := by
    rw [hq_eq, ← mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
    congr 2; omega
  by_cases hk : 0 ≤ k + (M : ℤ)
  · lift (k + (M : ℤ)) to ℕ using hk with j hj
    have hcoeff : f.coeff k = q.coeff j := by
      have h1 := congrArg (fun g : LaurentPolynomial Ω ↦ g.coeff (j : ℤ)) hq_eq_f
      rw [coeff_toLaurent_ofNat, coeff_mul_T_eq] at h1
      have hsub : (j : ℤ) - (M : ℤ) = k := by omega
      rw [hsub] at h1
      exact h1.symm
    rw [hcoeff]
    exact hq_coeffs j
  · have hcoeff0 : f.coeff k = 0 := by
      have h1 := congrArg (fun g : LaurentPolynomial Ω ↦ g.coeff (k + (M : ℤ))) hq_eq_f
      have hneg : ∃ m' : ℕ, k + (M : ℤ) = Int.negSucc m' := by
        cases h : k + (M : ℤ) with
        | ofNat a => exfalso; exact hk (by rw [h]; exact Int.natCast_nonneg a)
        | negSucc m' => exact ⟨m', rfl⟩
      obtain ⟨m', hm'⟩ := hneg
      rw [hm', coeff_toLaurent_negSucc, ← hm', coeff_mul_T_eq, add_sub_cancel_right] at h1
      exact h1.symm
    rw [hcoeff0]
    exact isIntegral_zero

/-! ### 2. Constant-Field Descent in `RatFunc (AlgebraicClosure E) / RatFunc E` -/

/-- Canonical embedding `RatFunc E →+* RatFunc F` induced by a field homomorphism `E →+* F`. -/
noncomputable def ratFuncMapRingHom {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    RatFunc E →+* RatFunc F :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective f f.injective))

theorem ratFuncMapRingHom_injective {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    Function.Injective (ratFuncMapRingHom f) :=
  (ratFuncMapRingHom f).injective

@[simp]
theorem ratFuncMapRingHom_algebraMap_poly {E F : Type*} [Field E] [Field F] (f : E →+* F)
    (p : Polynomial E) :
    ratFuncMapRingHom f (algebraMap (Polynomial E) (RatFunc E) p) =
      algebraMap (Polynomial F) (RatFunc F) (p.map f) := by
  have h1 : ratFuncMapRingHom f (algebraMap (Polynomial E) (RatFunc E) p) =
      RatFunc.map (Polynomial.mapRingHom f)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective f f.injective))
        (algebraMap (Polynomial E) (RatFunc E) p / algebraMap (Polynomial E) (RatFunc E) 1) := by
    rw [map_one, div_one]; rfl
  rw [h1, RatFunc.map_apply_div, map_one, map_one, div_one]
  rfl

@[simp]
theorem ratFuncMapRingHom_C {E F : Type*} [Field E] [Field F] (f : E →+* F) (a : E) :
    ratFuncMapRingHom f (RatFunc.C a) = RatFunc.C (f a) := by
  have h1 : RatFunc.C a = algebraMap (Polynomial E) (RatFunc E) (Polynomial.C a) := rfl
  have h2 : RatFunc.C (f a) = algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (f a)) := rfl
  rw [h1, h2, ratFuncMapRingHom_algebraMap_poly, Polynomial.map_C]

@[simp]
theorem ratFuncMapRingHom_X {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    ratFuncMapRingHom f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X, ratFuncMapRingHom_algebraMap_poly,
    Polynomial.map_X]

theorem ratFuncMapRingHom_comp {E F G : Type*} [Field E] [Field F] [Field G]
    (g : F →+* G) (f : E →+* F) :
    ratFuncMapRingHom (g.comp f) = (ratFuncMapRingHom g).comp (ratFuncMapRingHom f) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial E))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, ratFuncMapRingHom_algebraMap_poly, Polynomial.map_map]

theorem ratFuncMapRingHom_comp_apply {E F G : Type*} [Field E] [Field F] [Field G]
    (g : F →+* G) (f : E →+* F) (x : RatFunc E) :
    ratFuncMapRingHom g (ratFuncMapRingHom f x) = ratFuncMapRingHom (g.comp f) x :=
  (RingHom.congr_fun (ratFuncMapRingHom_comp g f) x).symm

theorem ratFuncMapRingHom_id {E : Type*} [Field E] :
    ratFuncMapRingHom (RingHom.id E) = RingHom.id (RatFunc E) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial E))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, RingHom.id_apply, ratFuncMapRingHom_algebraMap_poly,
    Polynomial.map_id]

private lemma laurentToRatFunc_T_nat {L : Type*} [Field L] (k : ℕ) :
    laurentToRatFunc L (LaurentPolynomial.T (k : ℤ)) = (RatFunc.X : RatFunc L) ^ k := by
  have hpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial L) ^ k =
      LaurentPolynomial.T (k : ℤ) := by
    rw [LaurentPolynomial.T_pow, mul_one]
  rw [← hpow, map_pow, laurentToRatFunc_T_one]

theorem ratFuncMapRingHom_laurent {E F : Type*} [Field E] [Field F] (f : E →+* F)
    (r : LaurentPolynomial E) :
    ratFuncMapRingHom f (laurentToRatFunc E r) = laurentToRatFunc F (laurentMapRingHom f r) := by
  obtain ⟨n, p, hfp⟩ := r.exists_T_pow
  have hmul : laurentToRatFunc E p.toLaurent =
      laurentToRatFunc E r * laurentToRatFunc E (LaurentPolynomial.T (n : ℤ)) := by
    rw [hfp, map_mul]
  have h1 := congrArg (ratFuncMapRingHom f) hmul
  rw [map_mul, laurentToRatFunc_toLaurent, ratFuncMapRingHom_algebraMap_poly,
    laurentToRatFunc_T_nat, map_pow, ratFuncMapRingHom_X] at h1
  have h2 : laurentToRatFunc F (laurentMapRingHom f p.toLaurent) =
      laurentToRatFunc F (laurentMapRingHom f r) * (RatFunc.X : RatFunc F) ^ n := by
    rw [hfp, map_mul, map_mul, laurentMapRingHom_T, laurentToRatFunc_T_nat]
  rw [laurentMapRingHom_toLaurent, laurentToRatFunc_toLaurent] at h2
  have hne : (RatFunc.X : RatFunc F) ^ n ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
  exact mul_right_cancel₀ hne (h1.symm.trans h2)

/-- Helper: lift an `E`-automorphism of a field `M` to a `RatFunc E`-automorphism of `RatFunc M`
fixing `X`. -/
private noncomputable def ratFuncAutOfAut {E M : Type u} [Field E] [Field M] [Algebra E M]
    (σ : M ≃ₐ[E] M) :
    let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
    RatFunc M ≃ₐ[RatFunc E] RatFunc M := by
  let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
  refine
    { toFun := ratFuncMapRingHom σ.toRingHom
      invFun := ratFuncMapRingHom σ.symm.toRingHom
      left_inv := fun x ↦ by
        rw [ratFuncMapRingHom_comp_apply]
        have hid : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id M := by
          ext a; exact σ.symm_apply_apply a
        rw [hid, ratFuncMapRingHom_id]; rfl
      right_inv := fun x ↦ by
        rw [ratFuncMapRingHom_comp_apply]
        have hid : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id M := by
          ext a; exact σ.apply_symm_apply a
        rw [hid, ratFuncMapRingHom_id]; rfl
      map_mul' := (ratFuncMapRingHom σ.toRingHom).map_mul
      map_add' := (ratFuncMapRingHom σ.toRingHom).map_add
      commutes' := fun r ↦ by
        change ratFuncMapRingHom σ.toRingHom (ratFuncMapRingHom (algebraMap E M) r) =
          ratFuncMapRingHom (algebraMap E M) r
        rw [ratFuncMapRingHom_comp_apply]
        have hcomp : σ.toRingHom.comp (algebraMap E M) = algebraMap E M := by
          ext a; exact σ.commutes a
        rw [hcomp] }

private lemma ratFuncAutOfAut_apply {E M : Type u} [Field E] [Field M] [Algebra E M]
    (σ : M ≃ₐ[E] M) (x : RatFunc M) :
    @DFunLike.coe _ _ _ _ (ratFuncAutOfAut (E := E) (M := M) σ) x =
      ratFuncMapRingHom σ.toRingHom x := rfl

/-- For a finite Galois extension `M / E`, `RatFunc M / RatFunc E` is finite Galois of the same
degree `[RatFunc M : RatFunc E] = [M : E]`, and `σ ↦ ratFuncAutOfAut σ` is a bijection
`Gal(M / E) ≃ Gal(RatFunc M / RatFunc E)`. -/
private theorem isGalois_ratFunc_of_isGalois (E M : Type u) [Field E] [Field M] [Algebra E M]
    [FiniteDimensional E M] [IsGalois E M] :
    let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
    FiniteDimensional (RatFunc E) (RatFunc M) ∧ IsGalois (RatFunc E) (RatFunc M) ∧
      Module.finrank (RatFunc E) (RatFunc M) = Module.finrank E M ∧
      Function.Bijective (ratFuncAutOfAut (E := E) (M := M)) := by
  classical
  let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
  have hnorm_in_E : ∀ q : Polynomial M, ∃ r : Polynomial E,
      ∏ σ : M ≃ₐ[E] M, q.map σ.toRingHom = r.map (algebraMap E M) := by
    intro q
    let P : Polynomial M := ∏ σ : M ≃ₐ[E] M, q.map σ.toRingHom
    have hfix : ∀ τ : M ≃ₐ[E] M, P.map τ.toRingHom = P := by
      intro τ
      simp only [P, Polynomial.map_prod]
      have hbi : Function.Bijective (fun σ : M ≃ₐ[E] M ↦ σ.trans τ) :=
        ⟨fun a b h ↦ by
          ext x
          exact τ.injective (AlgEquiv.congr_fun h x),
         fun σ ↦ ⟨σ.trans τ.symm, by ext x; simp⟩⟩
      calc ∏ σ : M ≃ₐ[E] M, (q.map σ.toRingHom).map τ.toRingHom
          = ∏ σ : M ≃ₐ[E] M, q.map (σ.trans τ).toRingHom := by
            refine Finset.prod_congr rfl fun σ _ ↦ ?_
            rw [Polynomial.map_map]; rfl
        _ = ∏ σ : M ≃ₐ[E] M, q.map σ.toRingHom :=
            Fintype.prod_bijective (fun σ : M ≃ₐ[E] M ↦ σ.trans τ) hbi
              (fun σ ↦ q.map (σ.trans τ).toRingHom) (fun σ ↦ q.map σ.toRingHom) (fun _ ↦ rfl)
    have hcoeff_mem : ∀ n : ℕ, P.coeff n ∈ (algebraMap E M).range := by
      intro n
      have hmem : P.coeff n ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[E] M)) := by
        intro ⟨τ, _⟩
        have h1 := congrArg (fun f : Polynomial M ↦ f.coeff n) (hfix τ)
        simpa [Polynomial.coeff_map] using h1
      rw [IsGalois.fixedField_top] at hmem
      exact hmem
    choose c hc using hcoeff_mem
    let r : Polynomial E := ∑ n ∈ P.support, Polynomial.monomial n (c n)
    refine ⟨r, ?_⟩
    ext n
    rw [Polynomial.coeff_map]
    change P.coeff n = (algebraMap E M) ((Polynomial.lcoeff E n) r)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with h0
    · exact (hc n).symm
    · push Not at h0; rw [h0, map_zero]
  let b := Module.finBasis E M
  let v : Fin (Module.finrank E M) → RatFunc M := fun i ↦ RatFunc.C (b i)
  have hspan : Submodule.span (RatFunc E) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial M) x
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
    obtain ⟨r, hr⟩ := hnorm_in_E q
    let q_rest : Polynomial M := ∏ σ ∈ Finset.univ.erase (AlgEquiv.refl : M ≃ₐ[E] M),
      q.map σ.toRingHom
    have hq_prod : q * q_rest = r.map (algebraMap E M) := by
      have h1 := Finset.mul_prod_erase Finset.univ (fun σ : M ≃ₐ[E] M ↦ q.map σ.toRingHom)
        (Finset.mem_univ (AlgEquiv.refl : M ≃ₐ[E] M))
      have hrefl : q.map (AlgEquiv.refl : M ≃ₐ[E] M).toRingHom = q := Polynomial.map_id
      rw [hrefl] at h1
      exact h1.trans hr
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0, Polynomial.map_zero] at hq_prod
      have hprod_ne : q * q_rest ≠ 0 := by
        refine mul_ne_zero hq_ne (Finset.prod_ne_zero_iff.mpr fun σ _ ↦ ?_)
        exact (Polynomial.map_ne_zero_iff σ.injective).mpr hq_ne
      exact hprod_ne hq_prod
    have hdiv_eq : algebraMap (Polynomial M) (RatFunc M) p /
        algebraMap (Polynomial M) (RatFunc M) q =
        algebraMap (RatFunc E) (RatFunc M) (algebraMap (Polynomial E) (RatFunc E) r)⁻¹ *
          algebraMap (Polynomial M) (RatFunc M) (p * q_rest) := by
      have hq_alg_ne : algebraMap (Polynomial M) (RatFunc M) q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial M) (RatFunc M))).mpr hq_ne
      have hr_alg_ne : algebraMap (RatFunc E) (RatFunc M)
          (algebraMap (Polynomial E) (RatFunc E) r) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (RatFunc E) (RatFunc M)).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) (RatFunc E))).mpr hr_ne)
      have hr_map : algebraMap (RatFunc E) (RatFunc M)
          (algebraMap (Polynomial E) (RatFunc E) r) =
          algebraMap (Polynomial M) (RatFunc M) (q * q_rest) := by
        rw [hq_prod]
        exact ratFuncMapRingHom_algebraMap_poly (algebraMap E M) r
      rw [map_inv₀, hr_map, inv_mul_eq_div, div_eq_div_iff hq_alg_ne
        (hr_map ▸ hr_alg_ne)]
      rw [map_mul, map_mul]
      ring
    rw [hdiv_eq]
    change (algebraMap (Polynomial E) (RatFunc E) r)⁻¹ •
      algebraMap (Polynomial M) (RatFunc M) (p * q_rest) ∈
        Submodule.span (RatFunc E) (Set.range v)
    refine Submodule.smul_mem _ _ ?_
    set f := p * q_rest
    rw [f.as_sum_support_C_mul_X_pow, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_X]
    have hc_span : RatFunc.C (f.coeff k) ∈ Submodule.span (RatFunc E) (Set.range v) := by
      have hrep := (b.sum_repr (f.coeff k)).symm
      rw [hrep, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      have hsmul : RatFunc.C (algebraMap E M (b.repr (f.coeff k) i)) * RatFunc.C (b i) =
          RatFunc.C (b.repr (f.coeff k) i) • v i := by
        rw [Algebra.smul_def]
        change RatFunc.C (algebraMap E M (b.repr (f.coeff k) i)) * v i =
          ratFuncMapRingHom (algebraMap E M) (RatFunc.C (b.repr (f.coeff k) i)) * v i
        rw [ratFuncMapRingHom_C]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmul_smul : algebraMap (Polynomial M) (RatFunc M) (Polynomial.C (f.coeff k)) *
        (RatFunc.X : RatFunc M) ^ k =
        ((RatFunc.X : RatFunc E) ^ k) • RatFunc.C (f.coeff k) := by
      rw [Algebra.smul_def, mul_comm]
      congr 1
      change (RatFunc.X : RatFunc M) ^ k =
        ratFuncMapRingHom (algebraMap E M) ((RatFunc.X : RatFunc E) ^ k)
      rw [map_pow, ratFuncMapRingHom_X]
    rw [hmul_smul]
    exact Submodule.smul_mem _ _ hc_span
  have hfd : FiniteDimensional (RatFunc E) (RatFunc M) :=
    Module.finite_def.mpr (hspan ▸ Submodule.fg_span (Set.finite_range v))
  have hle : Module.finrank (RatFunc E) (RatFunc M) ≤ Module.finrank E M := by
    simpa [Fintype.card_fin] using finrank_le_of_span_eq_top hspan
  have hinj_aut : Function.Injective (ratFuncAutOfAut (E := E) (M := M)) := by
    intro σ τ h
    ext a
    have hC := AlgEquiv.congr_fun h (RatFunc.C a)
    rw [ratFuncAutOfAut_apply, ratFuncAutOfAut_apply, ratFuncMapRingHom_C,
      ratFuncMapRingHom_C] at hC
    exact RatFunc.C_injective hC
  have hcard_ge : Module.finrank E M ≤ Fintype.card (RatFunc M ≃ₐ[RatFunc E] RatFunc M) := by
    have h1 : Module.finrank E M = Fintype.card (M ≃ₐ[E] M) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E M]
    rw [h1]
    exact Fintype.card_le_of_injective (ratFuncAutOfAut (E := E) (M := M)) hinj_aut
  have hcard_le : Fintype.card (RatFunc M ≃ₐ[RatFunc E] RatFunc M) ≤
      Module.finrank (RatFunc E) (RatFunc M) := AlgEquiv.card_le
  have hcard_eq : Nat.card (RatFunc M ≃ₐ[RatFunc E] RatFunc M) =
      Module.finrank (RatFunc E) (RatFunc M) := by
    rw [Nat.card_eq_fintype_card]; omega
  have hgal : IsGalois (RatFunc E) (RatFunc M) :=
    IsGalois.of_card_aut_eq_finrank (RatFunc E) (RatFunc M) hcard_eq
  have hfin_eq : Module.finrank (RatFunc E) (RatFunc M) = Module.finrank E M := by omega
  have hbij : Function.Bijective (ratFuncAutOfAut (E := E) (M := M)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj_aut, ?_⟩
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E M, ← hfin_eq, ← hcard_eq,
      Nat.card_eq_fintype_card]
  exact ⟨hfd, hgal, hfin_eq, hbij⟩

/-- Helper: if `Ω / L` is purely inseparable, then `RatFunc Ω / RatFunc L` is purely inseparable. -/
private theorem isPurelyInseparable_ratFunc_of_isPurelyInseparable (L Ω : Type u) [Field L]
    [Field Ω] [Algebra L Ω] [IsPurelyInseparable L Ω] :
    let _ : Algebra (RatFunc L) (RatFunc Ω) := (ratFuncMapRingHom (algebraMap L Ω)).toAlgebra
    IsPurelyInseparable (RatFunc L) (RatFunc Ω) := by
  let _ : Algebra (RatFunc L) (RatFunc Ω) := (ratFuncMapRingHom (algebraMap L Ω)).toAlgebra
  let q := ringExpChar L
  have : ExpChar L q := ringExpChar.expChar L
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap L Ω).injective q
  have : ExpChar (RatFunc L) q :=
    expChar_of_injective_algebraMap (algebraMap L (RatFunc L)).injective q
  have : ExpChar (RatFunc Ω) q :=
    expChar_of_injective_algebraMap (algebraMap Ω (RatFunc Ω)).injective q
  have : ExpChar (Polynomial Ω) q :=
    expChar_of_injective_algebraMap (algebraMap Ω (Polynomial Ω)).injective q
  rw [isPurelyInseparable_iff_pow_mem (RatFunc L) q]
  have hpoly : ∀ p : Polynomial Ω, ∃ n : ℕ, ∃ r : Polynomial L,
      p ^ q ^ n = r.map (algebraMap L Ω) := by
    intro p
    have hcoeff : ∀ k : ℕ, ∃ n : ℕ, (p.coeff k) ^ q ^ n ∈ (algebraMap L Ω).range := fun k ↦
      IsPurelyInseparable.pow_mem L q (p.coeff k)
    choose fn hfn using hcoeff
    let N : ℕ := p.support.sup fn
    have hN : ∀ k ∈ p.support, (p.coeff k) ^ q ^ N ∈ (algebraMap L Ω).range := by
      intro k hk
      obtain ⟨c, hc⟩ := hfn k
      have hle : fn k ≤ N := Finset.le_sup hk
      refine ⟨c ^ q ^ (N - fn k), ?_⟩
      rw [map_pow, hc, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    choose c hc using fun k : p.support ↦ hN k.1 k.2
    let r : Polynomial L :=
      ∑ k ∈ p.support.attach, Polynomial.C (c k) * Polynomial.X ^ (k.1 * q ^ N)
    refine ⟨N, r, ?_⟩
    rw [p.as_sum_support_C_mul_X_pow, sum_pow_char_pow]
    simp only [r, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    rw [← Finset.sum_attach (s := p.support)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc k]
  intro x
  obtain ⟨p, g, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) x
  obtain ⟨n₁, r₁, hr₁⟩ := hpoly p
  obtain ⟨n₂, r₂, hr₂⟩ := hpoly g
  let N := max n₁ n₂
  have liftPow : ∀ (f : Polynomial Ω) (n : ℕ) (r : Polynomial L),
      f ^ q ^ n = r.map (algebraMap L Ω) → n ≤ N →
      ∃ r' : Polynomial L, f ^ q ^ N = r'.map (algebraMap L Ω) := fun f n r hr hle ↦ by
    refine ⟨r ^ q ^ (N - n), ?_⟩
    rw [Polynomial.map_pow, ← hr, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  obtain ⟨r₁', hr₁'⟩ := liftPow p n₁ r₁ hr₁ (le_max_left n₁ n₂)
  obtain ⟨r₂', hr₂'⟩ := liftPow g n₂ r₂ hr₂ (le_max_right n₁ n₂)
  refine ⟨N, algebraMap (Polynomial L) (RatFunc L) r₁' /
      algebraMap (Polynomial L) (RatFunc L) r₂', ?_⟩
  change ratFuncMapRingHom (algebraMap L Ω)
      (algebraMap (Polynomial L) (RatFunc L) r₁' / algebraMap (Polynomial L) (RatFunc L) r₂') = _
  rw [map_div₀, ratFuncMapRingHom_algebraMap_poly, ratFuncMapRingHom_algebraMap_poly,
    ← hr₁', ← hr₂', map_pow, map_pow, div_pow]

/-- Helper: for a finite Galois extension `M / E`, every intermediate field `K₂` of
`RatFunc M / RatFunc E` is the image of `RatFunc L_M` for an intermediate field `L_M` of `M / E`. -/
private theorem exists_constant_subextension_of_galois_ratFunc (E M : Type u) [Field E] [Field M]
    [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (K₂ : let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
      IntermediateField (RatFunc E) (RatFunc M)) :
    ∃ L_M : IntermediateField E M,
      let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
      (K₂ : Set (RatFunc M)) = Set.range (ratFuncMapRingHom L_M.val.toRingHom) := by
  classical
  let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
  obtain ⟨hRM_fd, hRM_gal, _, hbij_aut⟩ := isGalois_ratFunc_of_isGalois E M
  let autHom : (M ≃ₐ[E] M) →* (RatFunc M ≃ₐ[RatFunc E] RatFunc M) :=
    { toFun := ratFuncAutOfAut
      map_one' := by
        ext x
        rw [ratFuncAutOfAut_apply]
        change ratFuncMapRingHom (RingHom.id M) x = x
        rw [ratFuncMapRingHom_id]; rfl
      map_mul' := fun σ τ ↦ by
        ext x
        change (ratFuncAutOfAut (E := E) (M := M) (σ * τ)) x =
          (ratFuncAutOfAut (E := E) (M := M) σ) ((ratFuncAutOfAut (E := E) (M := M) τ) x)
        rw [ratFuncAutOfAut_apply, ratFuncAutOfAut_apply, ratFuncAutOfAut_apply,
          ratFuncMapRingHom_comp_apply]
        rfl }
  let autEquiv : (M ≃ₐ[E] M) ≃* (RatFunc M ≃ₐ[RatFunc E] RatFunc M) :=
    MulEquiv.ofBijective autHom hbij_aut
  let H : Subgroup (M ≃ₐ[E] M) := K₂.fixingSubgroup.comap autEquiv.toMonoidHom
  let L_M : IntermediateField E M := IntermediateField.fixedField H
  let _ : Algebra (RatFunc E) (RatFunc L_M) := (ratFuncMapRingHom (algebraMap E L_M)).toAlgebra
  let jL : RatFunc L_M →ₐ[RatFunc E] RatFunc M :=
    { ratFuncMapRingHom L_M.val.toRingHom with
      commutes' := fun r ↦ by
        change ratFuncMapRingHom L_M.val.toRingHom (ratFuncMapRingHom (algebraMap E L_M) r) =
          ratFuncMapRingHom (algebraMap E M) r
        rw [ratFuncMapRingHom_comp_apply]; rfl }
  have hjL_le_K₂ : jL.fieldRange ≤ K₂ := by
    rw [← IsGalois.fixedField_fixingSubgroup K₂]
    rintro _ ⟨y, rfl⟩ ⟨τ, hτ⟩
    let σ : M ≃ₐ[E] M := autEquiv.symm τ
    have hσ_mem : σ ∈ H := by
      rw [Subgroup.mem_comap]
      simpa [σ] using hτ
    have hστ : τ = ratFuncAutOfAut σ := (autEquiv.apply_symm_apply τ).symm
    change τ (jL y) = jL y
    rw [hστ, ratFuncAutOfAut_apply]
    change ratFuncMapRingHom σ.toRingHom (ratFuncMapRingHom L_M.val.toRingHom y) =
      ratFuncMapRingHom L_M.val.toRingHom y
    rw [ratFuncMapRingHom_comp_apply]
    have hring : σ.toRingHom.comp L_M.val.toRingHom = L_M.val.toRingHom := by
      ext a
      exact a.2 ⟨σ, hσ_mem⟩
    rw [hring]
  have hM_gal_L : IsGalois L_M M := IsGalois.tower_top_of_isGalois E L_M M
  have hM_fd_L : FiniteDimensional L_M M := Module.Finite.of_restrictScalars_finite E L_M M
  obtain ⟨_, _, hdeg_L, _⟩ := isGalois_ratFunc_of_isGalois L_M M
  have hfin_K₂ : Module.finrank K₂ (RatFunc M) = Module.finrank L_M M := by
    rw [← IsGalois.card_fixingSubgroup_eq_finrank K₂]
    have hcard_H : Nat.card H = Nat.card K₂.fixingSubgroup := by
      refine Nat.card_congr
        { toFun := fun ⟨σ, hσ⟩ ↦ ⟨autEquiv σ, hσ⟩
          invFun := fun ⟨τ, hτ⟩ ↦
            ⟨autEquiv.symm τ, by
              rw [Subgroup.mem_comap]
              simpa using hτ⟩
          left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (autEquiv.symm_apply_apply σ)
          right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (autEquiv.apply_symm_apply τ) }
    rw [← hcard_H]
    exact (IntermediateField.finrank_fixedField_eq_card H).symm
  have hjL_eq_K₂ : jL.fieldRange = K₂ := by
    let _ : Algebra (RatFunc L_M) (RatFunc M) := (ratFuncMapRingHom (algebraMap L_M M)).toAlgebra
    have : IsScalarTower (RatFunc E) (RatFunc L_M) (RatFunc M) := .of_algebraMap_eq fun r ↦ by
      change ratFuncMapRingHom (algebraMap E M) r =
        ratFuncMapRingHom (algebraMap L_M M) (ratFuncMapRingHom (algebraMap E L_M) r)
      rw [ratFuncMapRingHom_comp_apply]; rfl
    have hmul1 : Module.finrank (RatFunc E) (RatFunc L_M) *
        Module.finrank (RatFunc L_M) (RatFunc M) = Module.finrank (RatFunc E) (RatFunc M) :=
      Module.finrank_mul_finrank (RatFunc E) (RatFunc L_M) (RatFunc M)
    have hmul2 : Module.finrank (RatFunc E) K₂ *
        Module.finrank K₂ (RatFunc M) = Module.finrank (RatFunc E) (RatFunc M) :=
      Module.finrank_mul_finrank (RatFunc E) K₂ (RatFunc M)
    rw [hdeg_L] at hmul1
    rw [hfin_K₂] at hmul2
    have hpos : 0 < Module.finrank L_M M := Module.finrank_pos
    have hfin_RL : Module.finrank (RatFunc E) (RatFunc L_M) = Module.finrank (RatFunc E) K₂ :=
      Nat.eq_of_mul_eq_mul_right hpos (hmul1.trans hmul2.symm)
    have hfin_jL : Module.finrank (RatFunc E) jL.fieldRange =
        Module.finrank (RatFunc E) (RatFunc L_M) :=
      (AlgEquiv.ofInjectiveField jL).toLinearEquiv.finrank_eq.symm
    have hsub_eq : jL.fieldRange.toSubalgebra.toSubmodule = K₂.toSubalgebra.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hjL_le_K₂ (hfin_jL.trans hfin_RL)
    ext x
    exact SetLike.ext_iff.mp hsub_eq x
  refine ⟨L_M, ?_⟩
  rw [← hjL_eq_K₂]
  rfl

/-- **Constant-field descent in `RatFunc Ω / RatFunc E`**: for any field `E` with algebraic closure
`Ω := AlgebraicClosure E`, every finite separable intermediate field `F₂` of `RatFunc Ω` over
`RatFunc E` is the rational-function field `RatFunc L₀` of a finite separable intermediate field
`L₀` of `Ω` over `E`. -/
theorem exists_constant_subextension_of_separable_ratFunc (E : Type u) [Field E]
    (F₂ : let _ : Algebra (RatFunc E) (RatFunc (AlgebraicClosure E)) :=
        (ratFuncMapRingHom (algebraMap E (AlgebraicClosure E))).toAlgebra
      IntermediateField (RatFunc E) (RatFunc (AlgebraicClosure E)))
    (hF₂_fd : let _ : Algebra (RatFunc E) (RatFunc (AlgebraicClosure E)) :=
        (ratFuncMapRingHom (algebraMap E (AlgebraicClosure E))).toAlgebra
      FiniteDimensional (RatFunc E) F₂)
    (hF₂_sep : let _ : Algebra (RatFunc E) (RatFunc (AlgebraicClosure E)) :=
        (ratFuncMapRingHom (algebraMap E (AlgebraicClosure E))).toAlgebra
      Algebra.IsSeparable (RatFunc E) F₂) :
    ∃ (L₀ : IntermediateField E (AlgebraicClosure E))
      (_ : FiniteDimensional E L₀) (_ : Algebra.IsSeparable E L₀),
      let _ : Algebra (RatFunc E) (RatFunc (AlgebraicClosure E)) :=
        (ratFuncMapRingHom (algebraMap E (AlgebraicClosure E))).toAlgebra
      (F₂ : Set (RatFunc (AlgebraicClosure E))) =
        Set.range (ratFuncMapRingHom L₀.val.toRingHom) := by
  classical
  let Ω := AlgebraicClosure E
  let _ : Algebra (RatFunc E) (RatFunc Ω) := (ratFuncMapRingHom (algebraMap E Ω)).toAlgebra
  -- Step 1: `F₂` lies inside `RatFunc (separableClosure E Ω)`.
  let Esep : IntermediateField E Ω := separableClosure E Ω
  have : IsPurelyInseparable Esep Ω := inferInstance
  let _ : Algebra (RatFunc Esep) (RatFunc Ω) := (ratFuncMapRingHom Esep.val.toRingHom).toAlgebra
  have hpi : IsPurelyInseparable (RatFunc Esep) (RatFunc Ω) :=
    isPurelyInseparable_ratFunc_of_isPurelyInseparable Esep Ω
  have hF₂_in_sep : ∀ x ∈ F₂, x ∈ (ratFuncMapRingHom Esep.val.toRingHom).range := by
    intro x hx
    have hsep_E : IsSeparable (RatFunc E) x := by
      have h1 : IsSeparable (RatFunc E) (⟨x, hx⟩ : F₂) :=
        Algebra.IsSeparable.isSeparable (RatFunc E) (⟨x, hx⟩ : F₂)
      have hmin : minpoly (RatFunc E) (F₂.val ⟨x, hx⟩) = minpoly (RatFunc E) (⟨x, hx⟩ : F₂) :=
        minpoly.algHom_eq F₂.val F₂.val.injective ⟨x, hx⟩
      change (minpoly (RatFunc E) x).Separable
      change (minpoly (RatFunc E) x) = _ at hmin
      rw [hmin]
      exact h1
    let _ : Algebra (RatFunc E) (RatFunc Esep) :=
      (ratFuncMapRingHom (algebraMap E Esep)).toAlgebra
    have : IsScalarTower (RatFunc E) (RatFunc Esep) (RatFunc Ω) :=
      .of_algebraMap_eq fun r ↦ by
        change ratFuncMapRingHom (algebraMap E Ω) r =
          ratFuncMapRingHom Esep.val.toRingHom (ratFuncMapRingHom (algebraMap E Esep) r)
        rw [ratFuncMapRingHom_comp_apply]
        rfl
    have hsep_Esep : IsSeparable (RatFunc Esep) x :=
      hsep_E.tower_top (RatFunc Esep)
    exact IsPurelyInseparable.inseparable (RatFunc Esep) x hsep_Esep
  -- Step 2: Primitive element `α` of `F₂ / RatFunc E` lies in `RatFunc L` for a finite
  -- separable `L / E` inside `Ω`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (RatFunc E) F₂
  obtain ⟨αsep, hαsep⟩ := hF₂_in_sep α.1 α.2
  obtain ⟨p, q, hq, hα_div⟩ := IsFractionRing.div_surjective (A := Polynomial Esep) αsep
  let S : Finset Ω := p.coeffs.image Esep.val ∪ q.coeffs.image Esep.val
  let L : IntermediateField E Ω := IntermediateField.adjoin E (S : Set Ω)
  have hS_sep : ∀ y ∈ (S : Set Ω), IsSeparable E y := by
    intro y hy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hp' | hq'
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp'
      exact a.2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq'
      exact a.2
  have hL_fd : FiniteDimensional E L :=
    IntermediateField.finiteDimensional_adjoin fun y hy ↦ (hS_sep y hy).isIntegral
  have hL_sep : Algebra.IsSeparable E L :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := E) (E := Ω) (S := (S : Set Ω))).mpr
      hS_sep
  -- Step 3: Pass to the finite Galois closure `M := normalClosure E L Ω`.
  let M : IntermediateField E Ω := IntermediateField.normalClosure E L Ω
  have hM_fd : FiniteDimensional E M := inferInstance
  have hM_gal : IsGalois E M := inferInstance
  have hL_le_M : L ≤ M := IntermediateField.le_normalClosure L
  have hα_in_M : α.1 ∈ (ratFuncMapRingHom M.val.toRingHom).range := by
    have hp_mem : ∀ k : ℕ, (p.coeff k : Ω) ∈ M := fun k ↦ by
      by_cases hk : p.coeff k = 0
      · rw [hk]; exact zero_mem M
      · exact hL_le_M (IntermediateField.subset_adjoin E (S : Set Ω)
          (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨p.coeff k, Polynomial.coeff_mem_coeffs hk, rfl⟩))))
    have hq_mem : ∀ k : ℕ, (q.coeff k : Ω) ∈ M := fun k ↦ by
      by_cases hk : q.coeff k = 0
      · rw [hk]; exact zero_mem M
      · exact hL_le_M (IntermediateField.subset_adjoin E (S : Set Ω)
          (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨q.coeff k, Polynomial.coeff_mem_coeffs hk, rfl⟩))))
    let pM : Polynomial M := ∑ k ∈ p.support, Polynomial.monomial k ⟨(p.coeff k : Ω), hp_mem k⟩
    let qM : Polynomial M := ∑ k ∈ q.support, Polynomial.monomial k ⟨(q.coeff k : Ω), hq_mem k⟩
    have hpM_map : pM.map M.val.toRingHom = p.map Esep.val.toRingHom := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      change M.val ((Polynomial.lcoeff M k) pM) = Esep.val (p.coeff k)
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h0
      · rfl
      · push Not at h0; rw [h0, map_zero, map_zero]
    have hqM_map : qM.map M.val.toRingHom = q.map Esep.val.toRingHom := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      change M.val ((Polynomial.lcoeff M k) qM) = Esep.val (q.coeff k)
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h0
      · rfl
      · push Not at h0; rw [h0, map_zero, map_zero]
    refine ⟨algebraMap (Polynomial M) (RatFunc M) pM /
        algebraMap (Polynomial M) (RatFunc M) qM, ?_⟩
    rw [map_div₀, ratFuncMapRingHom_algebraMap_poly, ratFuncMapRingHom_algebraMap_poly,
      hpM_map, hqM_map, ← ratFuncMapRingHom_algebraMap_poly, ← ratFuncMapRingHom_algebraMap_poly,
      ← map_div₀, hα_div, hαsep]
  let _ : Algebra (RatFunc E) (RatFunc M) := (ratFuncMapRingHom (algebraMap E M)).toAlgebra
  let jM : RatFunc M →ₐ[RatFunc E] RatFunc Ω :=
    { ratFuncMapRingHom M.val.toRingHom with
      commutes' := fun r ↦ by
        change ratFuncMapRingHom M.val.toRingHom (ratFuncMapRingHom (algebraMap E M) r) =
          ratFuncMapRingHom (algebraMap E Ω) r
        rw [ratFuncMapRingHom_comp_apply]; rfl }
  have hF₂_le_M : F₂ ≤ jM.fieldRange := by
    have hα_mem : α.1 ∈ jM.fieldRange := hα_in_M
    intro x hx
    have hx_adj : (⟨x, hx⟩ : F₂) ∈ IntermediateField.adjoin (RatFunc E) ({α} : Set F₂) := by
      rw [hα]; trivial
    have hmap : IntermediateField.map F₂.val (IntermediateField.adjoin (RatFunc E) ({α} : Set F₂)) =
        IntermediateField.adjoin (RatFunc E) ({α.1} : Set (RatFunc Ω)) := by
      rw [IntermediateField.adjoin_map]; simp
    have hx_in : x ∈ IntermediateField.adjoin (RatFunc E) ({α.1} : Set (RatFunc Ω)) := by
      rw [← hmap]; exact ⟨⟨x, hx⟩, hx_adj, rfl⟩
    exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)) hx_in
  let K₂ : IntermediateField (RatFunc E) (RatFunc M) :=
    { carrier := {y : RatFunc M | jM y ∈ F₂}
      add_mem' := fun ha hb ↦ by change jM (_ + _) ∈ F₂; rw [map_add]; exact add_mem ha hb
      zero_mem' := by change jM 0 ∈ F₂; rw [map_zero]; exact zero_mem F₂
      mul_mem' := fun ha hb ↦ by change jM (_ * _) ∈ F₂; rw [map_mul]; exact mul_mem ha hb
      one_mem' := by change jM 1 ∈ F₂; rw [map_one]; exact one_mem F₂
      inv_mem' := fun x hx ↦ by change jM x⁻¹ ∈ F₂; rw [map_inv₀]; exact inv_mem hx
      algebraMap_mem' := fun r ↦ by
        change jM (algebraMap (RatFunc E) (RatFunc M) r) ∈ F₂
        rw [jM.commutes]; exact F₂.algebraMap_mem r }
  -- Step 4: Descend `K₂` in `RatFunc M / RatFunc E` to `L_M ≤ M`, then push forward to `Ω`.
  obtain ⟨L_M, hK₂_eq⟩ := exists_constant_subextension_of_galois_ratFunc E M K₂
  let L₀ : IntermediateField E Ω := IntermediateField.map M.val L_M
  let eL : L_M ≃ₐ[E] L₀ := IntermediateField.equivMap L_M M.val
  have hL₀_fd : FiniteDimensional E L₀ :=
    Module.Finite.of_surjective eL.toLinearEquiv.toLinearMap eL.surjective
  have hL₀_sep : Algebra.IsSeparable E L₀ := by
    have : Algebra.IsSeparable E L_M := Algebra.isSeparable_tower_bot_of_isSeparable E L_M M
    exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl E) eL.toRingEquiv (by ext; rfl)
  refine ⟨L₀, hL₀_fd, hL₀_sep, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hF₂_le_M hx
    have hy' : jM y = x := hy
    have hyK₂ : y ∈ (K₂ : Set (RatFunc M)) := by change jM y ∈ F₂; rwa [hy']
    rw [hK₂_eq] at hyK₂
    obtain ⟨z, rfl⟩ := hyK₂
    refine ⟨ratFuncMapRingHom eL.toRingEquiv.toRingHom z, ?_⟩
    rw [← hy']
    change ratFuncMapRingHom L₀.val.toRingHom (ratFuncMapRingHom eL.toRingEquiv.toRingHom z) =
      ratFuncMapRingHom M.val.toRingHom (ratFuncMapRingHom L_M.val.toRingHom z)
    rw [ratFuncMapRingHom_comp_apply, ratFuncMapRingHom_comp_apply]
    rfl
  · rintro ⟨w, rfl⟩
    let z := ratFuncMapRingHom eL.symm.toRingEquiv.toRingHom w
    have hz : ratFuncMapRingHom L_M.val.toRingHom z ∈ (K₂ : Set (RatFunc M)) := by
      rw [hK₂_eq]; exact ⟨z, rfl⟩
    have hcomp_eq : ratFuncMapRingHom L₀.val.toRingHom w =
        jM (ratFuncMapRingHom L_M.val.toRingHom z) := by
      change ratFuncMapRingHom L₀.val.toRingHom w =
        ratFuncMapRingHom M.val.toRingHom
          (ratFuncMapRingHom L_M.val.toRingHom (ratFuncMapRingHom eL.symm.toRingEquiv.toRingHom w))
      rw [ratFuncMapRingHom_comp_apply, ratFuncMapRingHom_comp_apply]
      have hring : L₀.val.toRingHom =
          (M.val.toRingHom.comp L_M.val.toRingHom).comp eL.symm.toRingEquiv.toRingHom := by
        ext a
        exact congrArg Subtype.val (eL.apply_symm_apply a).symm
      rw [hring]
    rw [hcomp_eq]
    exact hz

/-! ### 3. Laurent Coefficient Membership from Rational-Function Descent -/

/-- Helper: given a subfield `L₀` of a field `Ω` and `v ∈ Ω \ L₀`, there exists an `L₀`-linear
functional `φ : Ω →ₗ[L₀] L₀` vanishing on `L₀` with `φ v = 1`. -/
private lemma exists_linear_functional_separating {L₀ Ω : Type u} [Field L₀] [Field Ω]
    [Algebra L₀ Ω] {v : Ω} (hv : v ∉ (algebraMap L₀ Ω).range) :
    ∃ φ : Ω →ₗ[L₀] L₀, (∀ a : L₀, φ (algebraMap L₀ Ω a) = 0) ∧ φ v = 1 := by
  let W : Submodule L₀ Ω := Submodule.span L₀ {(1 : Ω)}
  have hW_eq : ∀ x : Ω, x ∈ W ↔ x ∈ (algebraMap L₀ Ω).range := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, Algebra.smul_def, mul_one]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by rw [Algebra.smul_def, mul_one, ha]⟩⟩
  have hv_notW : v ∉ W := fun h ↦ hv ((hW_eq v).mp h)
  let qW : Ω →ₗ[L₀] (Ω ⧸ W) := W.mkQ
  let y : Ω ⧸ W := qW v
  have hy_ne : y ≠ 0 := fun hy0 ↦ hv_notW ((Submodule.Quotient.mk_eq_zero W).mp hy0)
  let L1 : Submodule L₀ (Ω ⧸ W) := Submodule.span L₀ {y}
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L1
  let projL1 : (Ω ⧸ W) →ₗ[L₀] L1 := Submodule.projectionOnto L1 Q hQ
  let e_span : L₀ ≃ₗ[L₀] L1 :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict L1 (LinearMap.toSpanSingleton L₀ (Ω ⧸ W) y)
        (fun a ↦ Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
      ⟨fun a b hab ↦ by
        by_contra hne
        have h1 : a • y = b • y := congrArg Subtype.val hab
        have h2 : (a - b) • y = 0 := by rw [sub_smul, h1, sub_self]
        have h3 : (a - b)⁻¹ • ((a - b) • y) = 0 := by rw [h2, smul_zero]
        rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h3
        exact hy_ne h3,
       fun ⟨z, hz⟩ ↦ by
         obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
         exact ⟨a, rfl⟩⟩
  refine ⟨e_span.symm.toLinearMap.comp (projL1.comp qW), fun a ↦ ?_, ?_⟩
  · have haW : algebraMap L₀ Ω a ∈ W := (hW_eq _).mpr ⟨a, rfl⟩
    have hq0 : qW (algebraMap L₀ Ω a) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr haW
    simp only [LinearMap.comp_apply, hq0, LinearMap.map_zero]
  · have hy_mem : y ∈ L1 := Submodule.subset_span (Set.mem_singleton y)
    have hp : projL1 y = ⟨y, hy_mem⟩ := Submodule.projectionOnto_apply_left hQ ⟨y, hy_mem⟩
    have h3 : e_span 1 = ⟨y, hy_mem⟩ := Subtype.ext (one_smul L₀ y)
    simp only [LinearMap.comp_apply]
    change e_span.symm (projL1 y) = 1
    rw [hp, ← h3, e_span.symm_apply_apply]

/-- If `L₀ ⊆ Ω = AlgebraicClosure E` is an intermediate field and `f ∈ Ω[U, U⁻¹]` maps under
`laurentToRatFunc Ω` into the image of `RatFunc L₀`, then every coefficient `f.coeff k` lies in
`L₀`. -/
theorem coeff_mem_of_laurentToRatFunc_mem_ratFunc {E : Type u} [Field E]
    (L₀ : IntermediateField E (AlgebraicClosure E)) (f : LaurentPolynomial (AlgebraicClosure E))
    (hf : laurentToRatFunc (AlgebraicClosure E) f ∈
      (ratFuncMapRingHom L₀.val.toRingHom).range) (k : ℤ) :
    f.coeff k ∈ L₀ := by
  classical
  let Ω := AlgebraicClosure E
  obtain ⟨r, hr⟩ := hf
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial L₀) r
  have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨m, g, hfg⟩ := f.exists_T_pow
  have hpoly_eq : q.map L₀.val.toRingHom * g = p.map L₀.val.toRingHom * Polynomial.X ^ m := by
    apply IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)
    have h1 : laurentToRatFunc Ω g.toLaurent =
        laurentToRatFunc Ω f * (RatFunc.X : RatFunc Ω) ^ m := by
      rw [hfg, map_mul, laurentToRatFunc_T_nat]
    rw [laurentToRatFunc_toLaurent] at h1
    rw [map_div₀, ratFuncMapRingHom_algebraMap_poly, ratFuncMapRingHom_algebraMap_poly] at hr
    have hq_alg_ne : algebraMap (Polynomial Ω) (RatFunc Ω) (q.map L₀.val.toRingHom) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr
        ((Polynomial.map_ne_zero_iff L₀.val.injective).mpr hq_ne)
    rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_X, h1, ← hr,
      ← mul_assoc, mul_div_cancel₀ _ hq_alg_ne]
  have hg_coeff : ∀ j : ℕ, g.coeff j ∈ L₀ := by
    intro j
    by_contra hj
    let _ : Algebra L₀ Ω := L₀.val.toRingHom.toAlgebra
    have hj_range : g.coeff j ∉ (algebraMap L₀ Ω).range := by
      rintro ⟨a, ha⟩
      exact hj (ha ▸ a.2)
    obtain ⟨φ, hφ_L₀, hφ_gj⟩ := exists_linear_functional_separating (L₀ := L₀) (Ω := Ω) hj_range
    let gφ : Polynomial L₀ := ∑ i ∈ g.support, Polynomial.monomial i (φ (g.coeff i))
    have hgφ_coeff : ∀ i : ℕ, gφ.coeff i = φ (g.coeff i) := fun i ↦ by
      change (Polynomial.lcoeff L₀ i) gφ = φ (g.coeff i)
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h0
      · rfl
      · push Not at h0; rw [h0, map_zero]
    have hprod_zero : q * gφ = 0 := by
      ext n
      rw [Polynomial.coeff_zero, Polynomial.coeff_mul]
      have h1 : ∑ x ∈ Finset.antidiagonal n, q.coeff x.1 * gφ.coeff x.2 =
          φ ((q.map L₀.val.toRingHom * g).coeff n) := by
        rw [Polynomial.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hgφ_coeff, Polynomial.coeff_map]
        change q.coeff x.1 * φ (g.coeff x.2) = φ (q.coeff x.1 • g.coeff x.2)
        rw [map_smul, smul_eq_mul]
      rw [h1, hpoly_eq]
      have hEq : p.map L₀.val.toRingHom * Polynomial.X ^ m =
          (p * Polynomial.X ^ m).map L₀.val.toRingHom := by
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      rw [hEq, Polynomial.coeff_map]
      exact congrArg Subtype.val (hφ_L₀ ((p * Polynomial.X ^ m).coeff n))
    have hgφ_zero : gφ = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hq_ne
    have h0 : gφ.coeff j = 0 := by rw [hgφ_zero, Polynomial.coeff_zero]
    rw [hgφ_coeff, hφ_gj] at h0
    exact one_ne_zero h0
  by_cases hk : 0 ≤ k + (m : ℤ)
  · lift (k + (m : ℤ)) to ℕ using hk with j hj
    have hcoeff : f.coeff k = g.coeff j := by
      have h1 := congrArg (fun h : LaurentPolynomial Ω ↦ h.coeff (j : ℤ)) hfg
      rw [coeff_toLaurent_ofNat, coeff_mul_T_eq] at h1
      have hsub : (j : ℤ) - (m : ℤ) = k := by omega
      rw [hsub] at h1
      exact h1.symm
    rw [hcoeff]
    exact hg_coeff j
  · have hcoeff0 : f.coeff k = 0 := by
      have h1 := congrArg (fun h : LaurentPolynomial Ω ↦ h.coeff (k + (m : ℤ))) hfg
      have hneg : ∃ m' : ℕ, k + (m : ℤ) = Int.negSucc m' := by
        cases h : k + (m : ℤ) with
        | ofNat a => exfalso; exact hk (by rw [h]; exact Int.natCast_nonneg a)
        | negSucc m' => exact ⟨m', rfl⟩
      obtain ⟨m', hm'⟩ := hneg
      rw [hm', coeff_toLaurent_negSucc, ← hm', coeff_mul_T_eq, add_sub_cancel_right] at h1
      exact h1.symm
    rw [hcoeff0]
    exact zero_mem L₀

end ConstantFieldDescent

end AlgebraicGeometry.FiniteEtale
