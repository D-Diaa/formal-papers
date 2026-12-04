module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup

import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Suslin Torsion Rigidity and Truncated Etale-Motivic Comparison with Finite Coefficients

Concrete algebraic, Galois-cohomological, and homological theory of Suslin torsion rigidity and
truncated etale-motivic comparison over fields and $\ell$-inverted rings of integers of number
fields with finite cyclic and odd prime-power coefficients:
- Polynomial homotopy invariance $\mu_m(R) \simeq \mu_m(R[X])$ over domains and integral descent
  $\mu_m(\mathcal{O}_F) \simeq \mu_m(\mathcal{O}_F[1/\ell]) \simeq \mu_m(F)$ over number fields.
- Suslin rigidity $\mu_m(F) \simeq \mu_m(E)$ and $m$-power quotient vanishing over separably
  closed extensions with $m \in F^\times$, plus rank-$n$ ($n \ge 2$) $\mathrm{GL}_n$ splitting.
- Modular cyclotomic characters $\chi_{\mathrm{cyc}, m}^i$, odd-weight vanishing over $\mathbb{Q}$
  at odd prime powers $\ell^r$, Hilbert 90, $\ell$-unit Kummer classes, and Steinberg vanishing.
- Canonical truncation $\tau_{\le i}$ in the Beilinson-Lichtenbaum range ($p \le i$), closed
  ground realizations, and four sharpness theorems.

## References

* A. Suslin, *On the $K$-theory of algebraically closed fields*, Invent. Math. 73 (1983), 241-245.
* A. Suslin and V. Voevodsky, *Bloch-Kato conjecture and motivic cohomology with finite
  coefficients*, NATO Sci. Ser. C 548, Kluwer, 2000, 117-189, Theorem 7.4.
* C. A. Weibel, *The $K$-Book: An Introduction to Algebraic $K$-Theory*, Grad. Stud. Math. 145,
  Amer. Math. Soc., 2013, Chapter VI, Sections 2 and 8 (Theorem 8.3 and Corollary 8.4).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField Polynomial

namespace Algebra.KTheory.SuslinRigidityMod

/-! ### 1. Polynomial Homotopy Rigidity and Number-Ring Integral Torsion Descent -/

section PolynomialAndNumberRingRigidity

/-- Constant-polynomial inclusion homomorphism $\mu_m(R) \to \mu_m(R[X])$ on $m$-th roots of
unity over a commutative ring $R$. -/
def polyConstRootsHom (R : Type*) [CommRing R] (m : ℕ) :
    rootsOfUnity m R →* rootsOfUnity m (Polynomial R) :=
  restrictRootsOfUnity Polynomial.C m

/-- Specialization homomorphism $\mathrm{ev}_t : \mu_m(R[X]) \to \mu_m(R)$ induced by evaluating
polynomials at $t \in R$. -/
def polyEvalRootsHom (R : Type*) [CommRing R] (m : ℕ) (t : R) :
    rootsOfUnity m (Polynomial R) →* rootsOfUnity m R :=
  restrictRootsOfUnity (Polynomial.evalRingHom t) m

/-- Evaluating a constant $m$-th root of unity at any specialization point $t \in R$ recovers
the original root of unity. -/
@[scoped simp]
theorem polyEvalRootsHom_polyConstRootsHom (R : Type*) [CommRing R] (m : ℕ) (t : R)
    (ζ : rootsOfUnity m R) :
    polyEvalRootsHom R m t (polyConstRootsHom R m ζ) = ζ := by
  apply Subtype.ext
  apply Units.ext
  change Polynomial.eval t (Polynomial.C ((ζ : Rˣ) : R)) = ((ζ : Rˣ) : R)
  exact Polynomial.eval_C

/-- Composition identity $\mathrm{ev}_t \circ C_* = \mathrm{id}$ on $\mu_m(R)$. -/
theorem polyEvalRootsHom_comp_polyConstRootsHom (R : Type*) [CommRing R] (m : ℕ) (t : R) :
    (polyEvalRootsHom R m t).comp (polyConstRootsHom R m) = MonoidHom.id (rootsOfUnity m R) := by
  ext ζ
  exact congrArg (fun x : rootsOfUnity m R ↦ ((x : Rˣ) : R))
    (polyEvalRootsHom_polyConstRootsHom R m t ζ)

/-- Constant-polynomial inclusion on $\mu_m(R)$ is injective over every commutative ring $R$. -/
theorem polyConstRootsHom_injective (R : Type*) [CommRing R] (m : ℕ) :
    Function.Injective (polyConstRootsHom R m) :=
  Function.LeftInverse.injective (polyEvalRootsHom_polyConstRootsHom R m 0)

/-- Polynomial evaluation at any point $t \in R$ is surjective onto $\mu_m(R)$. -/
theorem polyEvalRootsHom_surjective (R : Type*) [CommRing R] (m : ℕ) (t : R) :
    Function.Surjective (polyEvalRootsHom R m t) :=
  Function.RightInverse.surjective (polyEvalRootsHom_polyConstRootsHom R m t)

/-- Over an integral domain $R$, every $m$-th root of unity in $R[X]$ is a constant polynomial
root of unity from $\mu_m(R)$. -/
theorem exists_polyConstRootsHom_eq (R : Type*) [CommRing R] [IsDomain R] (m : ℕ)
    (u : rootsOfUnity m (Polynomial R)) :
    ∃ ζ : rootsOfUnity m R, polyConstRootsHom R m ζ = u := by
  have hu : IsUnit (((u : (Polynomial R)ˣ) : Polynomial R)) := (u : (Polynomial R)ˣ).isUnit
  obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨v, rfl⟩ := hr_unit
  have hv_mem : v ∈ rootsOfUnity m R := by
    rw [mem_rootsOfUnity]
    apply Units.ext
    apply Polynomial.C_injective
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, hr_eq]
    have hum : (u : (Polynomial R)ˣ) ^ m = 1 := (mem_rootsOfUnity m _).mp u.2
    exact congrArg Units.val hum
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  exact hr_eq

/-- $\mathbb{A}^1$-homotopy invariance of roots-of-unity torsion: over an integral domain $R$,
constant-polynomial inclusion $\mu_m(R) \to \mu_m(R[X])$ is bijective. -/
theorem polyConstRootsHom_bijective (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    Function.Bijective (polyConstRootsHom R m) :=
  ⟨polyConstRootsHom_injective R m, exists_polyConstRootsHom_eq R m⟩

/-- Canonical multiplicative isomorphism $\mu_m(R) \simeq^* \mu_m(R[X])$ expressing
$\mathbb{A}^1$-homotopy invariance of $m$-torsion units over an integral domain $R$. -/
def polyRootsEquiv (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    rootsOfUnity m R ≃* rootsOfUnity m (Polynomial R) :=
  MulEquiv.ofBijective (polyConstRootsHom R m) (polyConstRootsHom_bijective R m)

/-- The underlying map of `polyRootsEquiv` agrees with `polyConstRootsHom`. -/
@[scoped simp]
theorem polyRootsEquiv_apply (R : Type*) [CommRing R] [IsDomain R] (m : ℕ)
    (ζ : rootsOfUnity m R) :
    polyRootsEquiv R m ζ = polyConstRootsHom R m ζ :=
  rfl

/-- Bijectivity of `polyRootsEquiv` over an integral domain. -/
theorem polyRootsEquiv_bijective (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    Function.Bijective (polyRootsEquiv R m) :=
  (polyRootsEquiv R m).bijective

/-- Over an integral domain $R$, evaluating at any $t \in R$ is left-inverse to `polyRootsEquiv`. -/
@[scoped simp]
theorem polyEvalRootsHom_polyRootsEquiv (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) (t : R)
    (ζ : rootsOfUnity m R) :
    polyEvalRootsHom R m t (polyRootsEquiv R m ζ) = ζ :=
  polyEvalRootsHom_polyConstRootsHom R m t ζ

/-- Over an integral domain $R$, `polyConstRootsHom` after evaluation at any $t \in R$ is the
identity on $\mu_m(R[X])$. -/
theorem polyConstRootsHom_polyEvalRootsHom (R : Type*) [CommRing R] [IsDomain R] (m : ℕ)
    (t : R) (u : rootsOfUnity m (Polynomial R)) :
    polyConstRootsHom R m (polyEvalRootsHom R m t u) = u := by
  obtain ⟨ζ, rfl⟩ := exists_polyConstRootsHom_eq R m u
  rw [polyEvalRootsHom_polyConstRootsHom]

/-- Specialization at any point $t \in R$ of an integral domain $R$ is bijective on
$\mu_m(R[X])$. -/
theorem polyEvalRootsHom_bijective (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) (t : R) :
    Function.Bijective (polyEvalRootsHom R m t) := by
  refine ⟨?_, polyEvalRootsHom_surjective R m t⟩
  intro u v huv
  rw [← polyConstRootsHom_polyEvalRootsHom R m t u,
    ← polyConstRootsHom_polyEvalRootsHom R m t v, huv]

/-- Homotopy specialization rigidity over an integral domain $R$: any two evaluation maps
$\mathrm{ev}_s$ and $\mathrm{ev}_t$ agree identically on $\mu_m(R[X])$. -/
theorem polyEvalRootsHom_eq_of_isDomain (R : Type*) [CommRing R] [IsDomain R] (m : ℕ)
    (s t : R) :
    polyEvalRootsHom R m s = polyEvalRootsHom R m t := by
  ext u
  obtain ⟨ζ, rfl⟩ := exists_polyConstRootsHom_eq R m u
  rw [polyEvalRootsHom_polyConstRootsHom, polyEvalRootsHom_polyConstRootsHom]

/-- Specialization at $0$ and specialization at $1$ coincide on $\mu_m(R[X])$ for every integral
domain $R$ and every modulus $m \in \mathbb{N}$. -/
theorem polyEvalRootsHom_zero_eq_one (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    polyEvalRootsHom R m 0 = polyEvalRootsHom R m 1 :=
  polyEvalRootsHom_eq_of_isDomain R m 0 1

/-- The integer $\ell$ viewed as a canonical invertible unit in the localized ring of integers
$\mathcal{O}_F[1/\ell] = \mathrm{Localization.Away}(\ell)$ of a field $F$. -/
def primeAwayUnit (F : Type*) [Field F] (l : ℕ) :
    (Localization.Away (l : 𝓞 F))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : 𝓞 F)) (l : 𝓞 F)).unit

/-- Every power $\ell^r$ maps to an invertible element in $\mathcal{O}_F[1/\ell]$. -/
theorem isUnit_primePow_away (F : Type*) [Field F] (l : ℕ) (r : ℕ) :
    IsUnit (((l ^ r : ℕ) : Localization.Away (l : 𝓞 F))) := by
  have hu : IsUnit (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) (l : 𝓞 F)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : 𝓞 F)) (l : 𝓞 F)
  have hl : IsUnit (l : Localization.Away (l : 𝓞 F)) := by
    simpa using hu
  simpa [Nat.cast_pow] using hl.pow r

/-- Canonical ring homomorphism $\mathcal{O}_F[1/\ell] \to F$ extending the inclusion
$\mathcal{O}_F \hookrightarrow F$ of the ring of integers of a number field $F$. -/
def awayToFieldHom (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] :
    Localization.Away (l : 𝓞 F) →+* F :=
  IsLocalization.Away.lift (l : 𝓞 F) (g := algebraMap (𝓞 F) F)
    (isUnit_iff_ne_zero.mpr (by
      have hp : (l : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
      simpa using hp))

/-- `awayToFieldHom F l` restricts along `algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F))` to
`algebraMap (𝓞 F) F`. -/
@[scoped simp]
theorem awayToFieldHom_algebraMap (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    (x : 𝓞 F) :
    awayToFieldHom F l (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) x) =
      algebraMap (𝓞 F) F x :=
  IsLocalization.Away.lift_eq (x := (l : 𝓞 F)) _ x

/-- `awayToFieldHom F l` sends `primeAwayUnit F l` to $(\ell : F)^\times$. -/
theorem unitsMap_awayToFieldHom_primeAwayUnit (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] :
    ((Units.map (awayToFieldHom F l).toMonoidHom (primeAwayUnit F l) : Fˣ) : F) = (l : F) := by
  change awayToFieldHom F l ((primeAwayUnit F l : (Localization.Away (l : 𝓞 F))ˣ) :
    Localization.Away (l : 𝓞 F)) = (l : F)
  have hval : ((primeAwayUnit F l : (Localization.Away (l : 𝓞 F))ˣ) :
      Localization.Away (l : 𝓞 F)) =
        algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) (l : 𝓞 F) :=
    IsUnit.unit_spec _
  rw [hval, awayToFieldHom_algebraMap]
  simp

/-- The localization-to-field homomorphism $\mathcal{O}_F[1/\ell] \to F$ is injective for every
number field $F$ and every prime $\ell$. -/
theorem awayToFieldHom_injective (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] :
    Function.Injective (awayToFieldHom F l) := by
  intro x y hxy
  have hz : awayToFieldHom F l (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨n, a, hzn⟩ := IsLocalization.Away.surj (l : 𝓞 F) (x - y)
  have hmap := congrArg (awayToFieldHom F l) hzn
  rw [map_mul, hz, zero_mul, awayToFieldHom_algebraMap] at hmap
  have ha0 : a = 0 := RingOfIntegers.ext (by simpa using hmap.symm)
  have hunit : IsUnit ((algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) (l : 𝓞 F)) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : 𝓞 F)) (l : 𝓞 F)).pow n
  rw [ha0, map_zero] at hzn
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hzn)

/-- The localization map $\mathcal{O}_F \to \mathcal{O}_F[1/\ell]$ is injective. -/
theorem awayAlgebraMap_injective (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] :
    Function.Injective (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F))) := by
  intro x y hxy
  have hf := congrArg (awayToFieldHom F l) hxy
  rw [awayToFieldHom_algebraMap, awayToFieldHom_algebraMap] at hf
  exact RingOfIntegers.ext hf

/-- Integral descent of torsion in $F^\times$: for any field $F$ and positive exponent $m \ge 1$,
every $m$-th root of unity in $F$ lifts to an $m$-th root of unity in $\mathcal{O}_F$. -/
theorem exists_ringOfIntegers_root_of_field_root (F : Type*) [Field F] {m : ℕ}
    (hm : 1 ≤ m) (ζ : rootsOfUnity m F) :
    ∃ u : rootsOfUnity m (𝓞 F),
      restrictRootsOfUnity (algebraMap (𝓞 F) F) m u = ζ := by
  have hm0 : m ≠ 0 := by omega
  have hpow : (((ζ : Fˣ) : F)) ^ m = 1 :=
    congrArg Units.val ((mem_rootsOfUnity m (ζ : Fˣ)).mp ζ.2)
  have hpow_inv : ((((ζ : Fˣ)⁻¹ : Fˣ) : F)) ^ m = 1 :=
    congrArg Units.val ((mem_rootsOfUnity m ((ζ : Fˣ)⁻¹)).mp (Subgroup.inv_mem _ ζ.2))
  have hint1 : IsIntegral ℤ (((ζ : Fˣ) : F)) := by
    refine ⟨X ^ m - 1, monic_X_pow_sub_C (1 : ℤ) hm0, ?_⟩
    simp [hpow]
  have hint2 : IsIntegral ℤ ((((ζ : Fˣ)⁻¹ : Fˣ) : F)) := by
    refine ⟨X ^ m - 1, monic_X_pow_sub_C (1 : ℤ) hm0, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, hpow_inv, sub_self]
  let a : 𝓞 F := ⟨((ζ : Fˣ) : F), hint1⟩
  let b : 𝓞 F := ⟨(((ζ : Fˣ)⁻¹ : Fˣ) : F), hint2⟩
  have hab : a * b = 1 := RingOfIntegers.ext (Units.mul_inv (ζ : Fˣ))
  have hba : b * a = 1 := by rw [mul_comm, hab]
  let u0 : (𝓞 F)ˣ := ⟨a, b, hab, hba⟩
  have hu0 : u0 ∈ rootsOfUnity m (𝓞 F) := by
    rw [mem_rootsOfUnity]
    exact Units.ext (RingOfIntegers.ext hpow)
  exact ⟨⟨u0, hu0⟩, Subtype.ext (Units.ext rfl)⟩

/-- Bijectivity of $\mu_m(\mathcal{O}_F) \to \mu_m(F)$ for every field $F$ and $m \ge 1$. -/
theorem restrictRoots_ringOfIntegers_bijective (F : Type*) [Field F] {m : ℕ}
    (hm : 1 ≤ m) :
    Function.Bijective (restrictRootsOfUnity (algebraMap (𝓞 F) F) m) := by
  refine ⟨?_, exists_ringOfIntegers_root_of_field_root F hm⟩
  intro u v huv
  exact Subtype.ext (Units.ext (RingOfIntegers.ext
    (congrArg (fun z : rootsOfUnity m F ↦ ((z : Fˣ) : F)) huv)))

/-- Bijectivity of $\mu_m(\mathcal{O}_F) \to \mu_m(\mathcal{O}_F[1/\ell])$ for every number field
$F$, prime $\ell$, and positive modulus $m \ge 1$. -/
theorem restrictRoots_int_to_away_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective
      (restrictRootsOfUnity (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F))) m) := by
  refine ⟨fun u v huv ↦ Subtype.ext (Units.ext (awayAlgebraMap_injective F l
    (congrArg (fun z : rootsOfUnity m (Localization.Away (l : 𝓞 F)) ↦
      ((z : (Localization.Away (l : 𝓞 F))ˣ) : Localization.Away (l : 𝓞 F))) huv))), fun w ↦ ?_⟩
  let ζ : rootsOfUnity m F := restrictRootsOfUnity (awayToFieldHom F l) m w
  obtain ⟨u, hu⟩ := exists_ringOfIntegers_root_of_field_root F hm ζ
  refine ⟨u, Subtype.ext (Units.ext (awayToFieldHom_injective F l ?_))⟩
  change awayToFieldHom F l
    (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) ((u : (𝓞 F)ˣ) : 𝓞 F)) = _
  rw [awayToFieldHom_algebraMap]
  exact congrArg (fun z : rootsOfUnity m F ↦ ((z : Fˣ) : F)) hu

/-- Canonical group isomorphism $\mu_m(\mathcal{O}_F) \simeq^* \mu_m(\mathcal{O}_F[1/\ell])$
identifying integral roots of unity with $\ell$-localized integral roots of unity. -/
def intRootsEquivAway (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] {m : ℕ}
    (hm : 1 ≤ m) :
    rootsOfUnity m (𝓞 F) ≃* rootsOfUnity m (Localization.Away (l : 𝓞 F)) :=
  MulEquiv.ofBijective
    (restrictRootsOfUnity (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F))) m)
    (restrictRoots_int_to_away_bijective F l hm)

/-- Bijectivity of `intRootsEquivAway`. -/
theorem intRootsEquivAway_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (intRootsEquivAway F l hm) :=
  (intRootsEquivAway F l hm).bijective

/-- Bijectivity of $\mu_m(\mathcal{O}_F[1/\ell]) \to \mu_m(F)$ for every number field $F$, prime
$\ell$, and positive modulus $m \ge 1$. -/
theorem restrictRoots_away_to_field_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (restrictRootsOfUnity (awayToFieldHom F l) m) := by
  refine ⟨fun u v huv ↦ Subtype.ext (Units.ext (awayToFieldHom_injective F l
    (congrArg (fun z : rootsOfUnity m F ↦ ((z : Fˣ) : F)) huv))), fun ζ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ringOfIntegers_root_of_field_root F hm ζ
  refine ⟨intRootsEquivAway F l hm u, Subtype.ext (Units.ext ?_)⟩
  change awayToFieldHom F l
    (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) ((u : (𝓞 F)ˣ) : 𝓞 F)) = ((ζ : Fˣ) : F)
  rw [awayToFieldHom_algebraMap]
  exact congrArg (fun z : rootsOfUnity m F ↦ ((z : Fˣ) : F)) hu

/-- Canonical group isomorphism $\mu_m(\mathcal{O}_F[1/\ell]) \simeq^* \mu_m(F)$ between roots of
unity of the $\ell$-inverted ring of integers and roots of unity of the number field $F$. -/
def awayRootsEquivField (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] {m : ℕ}
    (hm : 1 ≤ m) :
    rootsOfUnity m (Localization.Away (l : 𝓞 F)) ≃* rootsOfUnity m F :=
  MulEquiv.ofBijective
    (restrictRootsOfUnity (awayToFieldHom F l) m)
    (restrictRoots_away_to_field_bijective F l hm)

/-- Bijectivity of `awayRootsEquivField`. -/
theorem awayRootsEquivField_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (awayRootsEquivField F l hm) :=
  (awayRootsEquivField F l hm).bijective

/-- Composing `intRootsEquivAway` with `awayRootsEquivField` agrees with direct restriction
along $\mathcal{O}_F \hookrightarrow F$. -/
@[scoped simp]
theorem awayRootsEquivField_intRootsEquivAway (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] {m : ℕ} (hm : 1 ≤ m) (u : rootsOfUnity m (𝓞 F)) :
    awayRootsEquivField F l hm (intRootsEquivAway F l hm u) =
      restrictRootsOfUnity (algebraMap (𝓞 F) F) m u :=
  Subtype.ext (Units.ext (awayToFieldHom_algebraMap F l ((u : (𝓞 F)ˣ) : 𝓞 F)))

/-- Odd prime-power torsion rigidity on $\mathcal{O}_F[1/\ell]$: for every number field $F$, odd
prime $\ell \ge 3$, and positive level $r \ge 1$, the inclusion $\mathcal{O}_F[1/\ell] \to F$
induces a bijection $\mu_{\ell^r}(\mathcal{O}_F[1/\ell]) \simeq \mu_{\ell^r}(F)$. -/
theorem awayRootsEquivField_primePow_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] (hl : 3 ≤ l) {r : ℕ} (hr : 1 ≤ r) :
    Function.Bijective
      (awayRootsEquivField F l (m := l ^ r)
        (le_trans (by omega : 1 ≤ l) (Nat.le_self_pow (Nat.ne_of_gt hr) l))) :=
  awayRootsEquivField_bijective F l
    (le_trans (by omega : 1 ≤ l) (Nat.le_self_pow (Nat.ne_of_gt hr) l))

end PolynomialAndNumberRingRigidity

/-! ### 2. Suslin Torsion Rigidity and Higher-Rank Matrix Determinant Splitting -/

section SuslinRigidityAndMatrixSplitting

/-- Base-change homomorphism $\mu_m(F) \to \mu_m(E)$ on $m$-th roots of unity along an arbitrary
extension of fields $F \to E$. -/
def suslinRootsMap (F E : Type*) [Field F] [Field E] [Algebra F E] (m : ℕ) :
    rootsOfUnity m F →* rootsOfUnity m E :=
  restrictRootsOfUnity (algebraMap F E) m

/-- Base change on $m$-th roots of unity is injective for every field extension $F \to E$. -/
theorem suslinRootsMap_injective (F E : Type*) [Field F] [Field E] [Algebra F E] (m : ℕ) :
    Function.Injective (suslinRootsMap F E m) := by
  intro x y hxy
  exact Subtype.ext (Units.ext ((algebraMap F E).injective
    (congrArg (fun z : rootsOfUnity m E ↦ ((z : Eˣ) : E)) hxy)))

/-- Functoriality of `suslinRootsMap` across a tower of field extensions $F \to E \to K$. -/
theorem suslinRootsMap_comp (F E K : Type*) [Field F] [Field E] [Field K] [Algebra F E]
    [Algebra E K] [Algebra F K] [IsScalarTower F E K] (m : ℕ) :
    (suslinRootsMap E K m).comp (suslinRootsMap F E m) = suslinRootsMap F K m := by
  ext ζ
  change (algebraMap E K) ((algebraMap F E) ((ζ : Fˣ) : F)) = (algebraMap F K) ((ζ : Fˣ) : F)
  exact (IsScalarTower.algebraMap_apply F E K ((ζ : Fˣ) : F)).symm

/-- Finiteness and exact cardinality $\lvert \mu_m(F) \rvert = m$ over a separably closed field
$F$ in which $m$ is invertible. -/
theorem natCard_rootsOfUnity_of_isSepClosed (F : Type*) [Field F] [IsSepClosed F] {m : ℕ}
    (hunit : IsUnit (m : F)) :
    Finite (rootsOfUnity m F) ∧ Nat.card (rootsOfUnity m F) = m := by
  have hm0 : m ≠ 0 := fun h0 ↦ hunit.ne_zero (by rw [h0, Nat.cast_zero])
  have hne : NeZero m := ⟨hm0⟩
  have hneF : NeZero (m : F) := ⟨hunit.ne_zero⟩
  have hcard : Nat.card (rootsOfUnity m F) = m :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity F m
  have hcard_ne : Nat.card (rootsOfUnity m F) ≠ 0 := by
    rw [hcard]
    exact hm0
  exact ⟨Nat.finite_of_card_ne_zero hcard_ne, hcard⟩

/-- **Suslin's weight-$1$ torsion rigidity theorem**: for any extension $F \to E$ of separably
closed fields and any modulus $m$ invertible in $F$, the base-change homomorphism
$\mu_m(F) \to \mu_m(E)$ is bijective. -/
theorem suslinRootsMap_bijective (F E : Type*) [Field F] [IsSepClosed F] [Field E]
    [IsSepClosed E] [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) :
    Function.Bijective (suslinRootsMap F E m) := by
  have hm_ne_F : (m : F) ≠ 0 := hunit.ne_zero
  have hm0 : m ≠ 0 := fun h0 ↦ hm_ne_F (by rw [h0, Nat.cast_zero])
  have hne : NeZero m := ⟨hm0⟩
  have hneF : NeZero (m : F) := ⟨hm_ne_F⟩
  have hunitE : IsUnit (m : E) := by simpa using hunit.map (algebraMap F E)
  have hneE : NeZero (m : E) := ⟨hunitE.ne_zero⟩
  have hinj : Function.Injective (suslinRootsMap F E m) := suslinRootsMap_injective F E m
  have hcardF : Nat.card (rootsOfUnity m F) = m :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity F m
  have hcardE : Nat.card (rootsOfUnity m E) = m :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity E m
  have hfinE : Finite (rootsOfUnity m E) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcardE]
      exact hm0)
  exact (Nat.bijective_iff_injective_and_card (suslinRootsMap F E m)).mpr
    ⟨hinj, hcardF.trans hcardE.symm⟩

/-- Suslin's canonical group isomorphism $\mu_m(F) \simeq^* \mu_m(E)$ for an extension $F \to E$
of separably closed fields with $m \in F^\times$. -/
def suslinRootsEquiv (F E : Type*) [Field F] [IsSepClosed F] [Field E] [IsSepClosed E]
    [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) :
    rootsOfUnity m F ≃* rootsOfUnity m E :=
  MulEquiv.ofBijective (suslinRootsMap F E m) (suslinRootsMap_bijective F E hunit)

/-- `suslinRootsEquiv` acts on elements via `suslinRootsMap`. -/
@[scoped simp]
theorem suslinRootsEquiv_apply (F E : Type*) [Field F] [IsSepClosed F] [Field E] [IsSepClosed E]
    [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) (ζ : rootsOfUnity m F) :
    suslinRootsEquiv F E hunit ζ = suslinRootsMap F E m ζ :=
  rfl

/-- Bijectivity of `suslinRootsEquiv`. -/
theorem suslinRootsEquiv_bijective (F E : Type*) [Field F] [IsSepClosed F] [Field E]
    [IsSepClosed E] [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) :
    Function.Bijective (suslinRootsEquiv F E hunit) :=
  (suslinRootsEquiv F E hunit).bijective

/-- Every root of unity in $\mu_m(E)$ equals `suslinRootsMap` of its inverse image under
`suslinRootsEquiv`. -/
theorem suslinRootsMap_symm_suslinRootsEquiv (F E : Type*) [Field F] [IsSepClosed F] [Field E]
    [IsSepClosed E] [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) (ξ : rootsOfUnity m E) :
    suslinRootsMap F E m ((suslinRootsEquiv F E hunit).symm ξ) = ξ :=
  (suslinRootsEquiv F E hunit).apply_symm_apply ξ

/-- Multiplicative $m$-divisibility of $F^\times$ over a separably closed field $F$ whenever $m$
is invertible in $F$: every unit $u \in F^\times$ admits $v \in F^\times$ with $v^m = u$. -/
theorem exists_pow_eq_unit_of_isSepClosed (F : Type*) [Field F] [IsSepClosed F] {m : ℕ}
    (hunit : IsUnit (m : F)) (u : Fˣ) :
    ∃ v : Fˣ, v ^ m = u := by
  have hm_ne_F : (m : F) ≠ 0 := hunit.ne_zero
  have hm0 : m ≠ 0 := fun h0 ↦ hm_ne_F (by rw [h0, Nat.cast_zero])
  have hsep : (X ^ m - C (u : F)).Separable :=
    separable_X_pow_sub_C (u : F) hm_ne_F u.ne_zero
  have hdeg : (X ^ m - C (u : F)).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hm0) (u : F)]
    exact Nat.cast_ne_zero.mpr hm0
  obtain ⟨r, hr⟩ := IsSepClosed.exists_aeval_eq_zero F (X ^ m - C (u : F)) hdeg hsep
  have hrm : r ^ m = (u : F) := by
    rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] at hr
    exact hr
  have hr0 : r ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hrm, h0, zero_pow hm0])
  exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hrm)⟩

/-- Vanishing of the $m$-power unit quotient $F^\times / (F^\times)^m$ over any separably closed
field $F$ in which $m$ is invertible. -/
theorem subsingleton_powerClassQuotient_of_isSepClosed (F : Type*) [Field F] [IsSepClosed F]
    {m : ℕ} (hunit : IsUnit (m : F)) :
    Subsingleton (TauCeti.powerClassQuotient Fˣ m) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  have hx1 : (QuotientGroup.mk u : TauCeti.powerClassQuotient Fˣ m) = 1 := by
    rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff]
    exact exists_pow_eq_unit_of_isSepClosed F hunit u
  have hy1 : (QuotientGroup.mk w : TauCeti.powerClassQuotient Fˣ m) = 1 := by
    rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff]
    exact exists_pow_eq_unit_of_isSepClosed F hunit w
  exact hx1.trans hy1.symm

/-- Suslin mod-$m$ rigidity predicate for a field extension $F \to E$: base change is bijective
on $m$-torsion roots of unity while both $m$-cotorsion unit power-class quotients vanish. -/
def SuslinRigid {F E : Type*} [Field F] [Field E] [Algebra F E] (m : ℕ) : Prop :=
  Function.Bijective (suslinRootsMap F E m) ∧
    Subsingleton (TauCeti.powerClassQuotient Fˣ m) ∧
    Subsingleton (TauCeti.powerClassQuotient Eˣ m)

/-- **Suslin's $K_1$-mod-$m$ rigidity theorem**: every extension $F \to E$ of separably closed
fields with $m \in F^\times$ satisfies `SuslinRigid` at modulus $m$. -/
theorem suslinRigid_of_isSepClosed (F E : Type*) [Field F] [IsSepClosed F] [Field E]
    [IsSepClosed E] [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F)) :
    SuslinRigid (F := F) (E := E) m := by
  have hunitE : IsUnit (m : E) := by simpa using hunit.map (algebraMap F E)
  exact ⟨suslinRootsMap_bijective F E hunit,
    subsingleton_powerClassQuotient_of_isSepClosed F hunit,
    subsingleton_powerClassQuotient_of_isSepClosed E hunitE⟩

/-- Prime-power Suslin rigidity in characteristic zero: for any extension $F \to E$ of separably
closed fields of characteristic zero, any $l \ge 3$, and any level $r \ge 1$, `SuslinRigid`
holds at modulus $l^r$. -/
theorem suslinRigid_primePow_of_isSepClosed (F E : Type*) [Field F] [CharZero F] [IsSepClosed F]
    [Field E] [IsSepClosed E] [Algebra F E] (l : ℕ) (hl : 3 ≤ l) {r : ℕ} (hr : 1 ≤ r) :
    SuslinRigid (F := F) (E := E) (l ^ r) := by
  have hlr : 3 ≤ l ^ r := le_trans hl (Nat.le_self_pow (Nat.ne_of_gt hr) l)
  have hne : (((l ^ r : ℕ) : F)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact suslinRigid_of_isSepClosed F E (isUnit_iff_ne_zero.mpr hne)

/-- Transitivity of `SuslinRigid` across towers of field extensions $F \to E \to K$. -/
theorem suslinRigid_trans {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E]
    [Algebra E K] [Algebra F K] [IsScalarTower F E K] {m : ℕ}
    (hFE : SuslinRigid (F := F) (E := E) m) (hEK : SuslinRigid (F := E) (E := K) m) :
    SuslinRigid (F := F) (E := K) m := by
  refine ⟨?_, hFE.2.1, hEK.2.2⟩
  have hcomp : Function.Bijective ((suslinRootsMap E K m).comp (suslinRootsMap F E m)) :=
    hEK.1.comp hFE.1
  rwa [suslinRootsMap_comp F E K m] at hcomp

/-- Higher-rank first-slot diagonal embedding $\mu_m(R) \to \mathrm{GL}_n(R)$ ($n \ge 2$) sending
$\zeta \in \mu_m(R)$ to $\mathrm{diag}(\zeta, 1, \dots, 1)$. -/
def glFirstSlotHom (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    rootsOfUnity m R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun ζ :=
    { val := Matrix.diagonal fun i : Fin n ↦
        if i = ⟨0, Nat.zero_lt_of_lt hn⟩ then (ζ : Rˣ).val else 1
      inv := Matrix.diagonal fun i : Fin n ↦
        if i = ⟨0, Nat.zero_lt_of_lt hn⟩ then (ζ : Rˣ).inv else 1
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          split_ifs
          · exact (ζ : Rˣ).val_inv
          · exact mul_one 1
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          split_ifs
          · exact (ζ : Rˣ).inv_val
          · exact mul_one 1
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] }
  map_one' := Units.ext (by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  map_mul' ζ ξ := Units.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · exact Units.val_mul (ζ : Rˣ) (ξ : Rˣ)
      · exact (mul_one 1).symm
    · simp [Matrix.diagonal_apply_ne _ hij])

/-- Explicit matrix underlying `glFirstSlotHom R hn m ζ`. -/
theorem coe_glFirstSlotHom (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i : Fin n ↦
        if i = ⟨0, Nat.zero_lt_of_lt hn⟩ then ((ζ : Rˣ) : R) else 1 :=
  rfl

/-- `glFirstSlotHom` splits the determinant homomorphism $\det : \mathrm{GL}_n(R) \to R^\times$
for every rank $n \ge 2$. -/
@[scoped simp]
theorem det_glFirstSlotHom (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    Matrix.GeneralLinearGroup.det (glFirstSlotHom R hn m ζ) = (ζ : Rˣ) := by
  apply Units.ext
  change (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R).det = ((ζ : Rˣ) : R)
  rw [coe_glFirstSlotHom, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

/-- Injectivity of the higher-rank root-of-unity embedding $\mu_m(R) \to \mathrm{GL}_n(R)$ for
every commutative ring $R$ and every rank $n \ge 2$. -/
theorem glFirstSlotHom_injective (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Function.Injective (glFirstSlotHom R hn m) := by
  intro ζ ξ h
  apply Subtype.ext
  have hdet := congrArg Matrix.GeneralLinearGroup.det h
  rwa [det_glFirstSlotHom, det_glFirstSlotHom] at hdet

/-- Every matrix in the image of `glFirstSlotHom R hn m` has multiplicative exponent dividing
$m$ in $\mathrm{GL}_n(R)$. -/
theorem glFirstSlotHom_pow_eq_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    (glFirstSlotHom R hn m ζ) ^ m = 1 := by
  rw [← map_pow]
  have hζ : ζ ^ m = 1 := Subtype.ext ((mem_rootsOfUnity m (ζ : Rˣ)).mp ζ.2)
  rw [hζ, map_one]

/-- Trace identity for `glFirstSlotHom` in rank $n \ge 2$:
$\mathrm{tr}(\mathrm{diag}(\zeta, 1, \dots, 1)) + 1 = \zeta + n$. -/
theorem trace_glFirstSlotHom_add_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    Matrix.trace (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R) + 1 =
      ((ζ : Rˣ) : R) + (n : R) := by
  let i0 : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  rw [coe_glFirstSlotHom, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ if i = i0 then ((ζ : Rˣ) : R) else (1 : R)) (Finset.mem_univ i0)
  rw [← hsum]
  have herase : ∑ i ∈ Finset.univ.erase i0,
      (if i = i0 then ((ζ : Rˣ) : R) else (1 : R)) =
      ∑ _i ∈ Finset.univ.erase i0, (1 : R) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    simp [hne]
  have hi0 : (if i0 = i0 then ((ζ : Rˣ) : R) else (1 : R)) = ((ζ : Rˣ) : R) := by simp
  rw [hi0, herase, Finset.sum_const, nsmul_one]
  have hcard : (Finset.univ.erase i0).card + 1 = n := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i0)
  calc
    (((ζ : Rˣ) : R) + (((Finset.univ.erase i0).card : ℕ) : R)) + 1
      = ((ζ : Rˣ) : R) + ((((Finset.univ.erase i0).card + 1 : ℕ) : R)) := by
        push_cast
        ring
    _ = ((ζ : Rˣ) : R) + (n : R) := by rw [hcard]

/-- Linear endomorphism of $R^n$ ($n \ge 2$) associated with `glFirstSlotHom R hn m ζ`, scaling
the first standard basis coordinate by $\zeta$ and fixing all remaining coordinates. -/
def rootFirstSlotLin (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    (Fin n → R) →ₗ[R] (Fin n → R) :=
  Matrix.toLin' (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R)

/-- `rootFirstSlotLin` is a bijective $R$-linear automorphism of $R^n$ for every $n \ge 2$. -/
theorem rootFirstSlotLin_bijective (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    Function.Bijective (rootFirstSlotLin R hn m ζ) := by
  let g : Matrix.GeneralLinearGroup (Fin n) R := glFirstSlotHom R hn m ζ
  let linInv : (Fin n → R) →ₗ[R] (Fin n → R) :=
    Matrix.toLin' ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hleft : Function.LeftInverse linInv (rootFirstSlotLin R hn m ζ) := by
    intro v
    change (Matrix.toLin' ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
      ∘ₗ Matrix.toLin' (g : Matrix (Fin n) (Fin n) R)) v = v
    rw [← Matrix.toLin'_mul]
    have hmul : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (g : Matrix (Fin n) (Fin n) R) = 1 :=
      congrArg Units.val (inv_mul_cancel g)
    rw [hmul, Matrix.toLin'_one, LinearMap.id_apply]
  have hright : Function.RightInverse linInv (rootFirstSlotLin R hn m ζ) := by
    intro v
    change (Matrix.toLin' (g : Matrix (Fin n) (Fin n) R) ∘ₗ
      Matrix.toLin' ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) v = v
    rw [← Matrix.toLin'_mul]
    have hmul : (g : Matrix (Fin n) (Fin n) R) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 :=
      congrArg Units.val (mul_inv_cancel g)
    rw [hmul, Matrix.toLin'_one, LinearMap.id_apply]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Determinant of the linear operator `rootFirstSlotLin R hn m ζ` equals $\zeta$. -/
theorem det_rootFirstSlotLin (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    LinearMap.det (rootFirstSlotLin R hn m ζ) = ((ζ : Rˣ) : R) := by
  rw [rootFirstSlotLin, LinearMap.det_toLin']
  exact congrArg Units.val (det_glFirstSlotHom R hn m ζ)

/-- Distinct action of `rootFirstSlotLin` on the first two standard basis vectors in rank
$n \ge 2$: coordinate $0$ is scaled by $\zeta$ whereas coordinate $1$ is fixed. -/
theorem rootFirstSlotLin_basis_zero_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (ζ : rootsOfUnity m R) :
    rootFirstSlotLin R hn m ζ (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1)
        ⟨0, Nat.zero_lt_of_lt hn⟩ = ((ζ : Rˣ) : R) ∧
      rootFirstSlotLin R hn m ζ (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩ = 1 := by
  rw [rootFirstSlotLin]
  change (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R).mulVec
      (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1) ⟨0, Nat.zero_lt_of_lt hn⟩ = ((ζ : Rˣ) : R) ∧
    (glFirstSlotHom R hn m ζ : Matrix (Fin n) (Fin n) R).mulVec
      (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩ = 1
  rw [coe_glFirstSlotHom]
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, Nat.zero_lt_of_lt hn⟩ := by
    intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  exact ⟨by simp [Matrix.mulVec_diagonal], by simp [Matrix.mulVec_diagonal, h10]⟩

/-- **Suslin higher-rank matrix determinant descent**: for any extension $F \to E$ of separably
closed fields with $m \in F^\times$, any rank $n \ge 2$, and any $m$-torsion matrix
$A \in \mathrm{GL}_n(E)$ ($A^m = 1$), there exists a unique $\zeta \in \mu_m(F)$ whose rank-$n$
matrix `glFirstSlotHom F hn m ζ` has determinant mapping under $F \to E$ to $\det A$. -/
theorem exists_unique_glFirstSlot_of_pow_eq_one (F E : Type*) [Field F] [IsSepClosed F]
    [Field E] [IsSepClosed E] [Algebra F E] {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (hunit : IsUnit (m : F)) (A : Matrix.GeneralLinearGroup (Fin n) E) (hA : A ^ m = 1) :
    ∃! ζ : rootsOfUnity m F,
      Units.map (algebraMap F E).toMonoidHom
        (Matrix.GeneralLinearGroup.det (glFirstSlotHom F hn m ζ)) =
          Matrix.GeneralLinearGroup.det A := by
  have hdet_mem : Matrix.GeneralLinearGroup.det A ∈ rootsOfUnity m E := by
    rw [mem_rootsOfUnity, ← map_pow, hA, map_one]
  let ξ : rootsOfUnity m E := ⟨Matrix.GeneralLinearGroup.det A, hdet_mem⟩
  refine ⟨(suslinRootsEquiv F E hunit).symm ξ, ?_, fun ζ hζ ↦ ?_⟩
  · dsimp only
    rw [det_glFirstSlotHom]
    exact congrArg Subtype.val (suslinRootsMap_symm_suslinRootsEquiv F E hunit ξ)
  · dsimp only at hζ
    rw [det_glFirstSlotHom] at hζ
    have hmap : suslinRootsMap F E m ζ = ξ := Subtype.ext hζ
    exact (suslinRootsEquiv F E hunit).injective
      (hmap.trans (suslinRootsMap_symm_suslinRootsEquiv F E hunit ξ).symm)

end SuslinRigidityAndMatrixSplitting

/-! ### 3. Modular Cyclotomic Twists and Galois-Fixed Submodules over Number Fields -/

section ModularCyclotomicTwists

/-- Weight-$i$ modular cyclotomic character $\chi_{\mathrm{cyc}, m}^i$ on the absolute Galois
group $\mathrm{Gal}(\overline{F}/F)$ into $(\mathbb{Z}/m\mathbb{Z})^\times$ for $m \in F^\times$. -/
def tateCyclotomicChar (F : Type*) [Field F] {m : ℕ} [NeZero m] (hunit : IsUnit (m : F))
    (i : ℕ) :
    Field.absoluteGaloisGroup F →* (ZMod m)ˣ :=
  let hunitAlg : IsUnit (m : AlgebraicClosure F) := by
    simpa using hunit.map (algebraMap F (AlgebraicClosure F))
  let hneAlg : NeZero (m : AlgebraicClosure F) := ⟨hunitAlg.ne_zero⟩
  let toRingAut : Field.absoluteGaloisGroup F →* (AlgebraicClosure F ≃+* AlgebraicClosure F) :=
    { toFun σ := AlgEquiv.toRingEquiv σ
      map_one' := rfl
      map_mul' _ _ := rfl }
  (powMonoidHom i).comp
    ((modularCyclotomicCharacter (AlgebraicClosure F)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure F) m)).comp toRingAut)

/-- Weight-$0$ modular cyclotomic character is identically $1$. -/
@[scoped simp]
theorem tateCyclotomicChar_zero (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) (σ : Field.absoluteGaloisGroup F) :
    tateCyclotomicChar F hunit 0 σ = 1 :=
  pow_zero _

/-- Multiplicativity of `tateCyclotomicChar` in the Tate weight $i + j$. -/
theorem tateCyclotomicChar_add (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) (i j : ℕ) (σ : Field.absoluteGaloisGroup F) :
    tateCyclotomicChar F hunit (i + j) σ =
      tateCyclotomicChar F hunit i σ * tateCyclotomicChar F hunit j σ :=
  pow_add _ i j

/-- Raising the weight-$1$ cyclotomic character to the $i$-th power recovers weight $i$. -/
theorem tateCyclotomicChar_eq_pow_one (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) (i : ℕ) (σ : Field.absoluteGaloisGroup F) :
    tateCyclotomicChar F hunit i σ = (tateCyclotomicChar F hunit 1 σ) ^ i := by
  induction i with
  | zero => simp
  | succ k ih => rw [tateCyclotomicChar_add, ih, pow_succ]

/-- Euler periodicity of the modular cyclotomic character at exponent
$\lvert (\mathbb{Z}/m\mathbb{Z})^\times \rvert$. -/
theorem tateCyclotomicChar_card_units (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) (σ : Field.absoluteGaloisGroup F) :
    tateCyclotomicChar F hunit (Fintype.card (ZMod m)ˣ) σ = 1 :=
  pow_card_eq_one

/-- Surjectivity of the weight-$1$ modular cyclotomic character
$\chi_{\mathrm{cyc}, m} : G_{\mathbb{Q}} \to (\mathbb{Z}/m\mathbb{Z})^\times$ over $\mathbb{Q}$. -/
theorem surjective_tateCyclotomicChar_one_rat (m : ℕ) [NeZero m] (hunit : IsUnit (m : ℚ)) :
    Function.Surjective (tateCyclotomicChar ℚ hunit 1) := by
  intro u
  obtain ⟨σ, hσ⟩ := TauCeti.surjective_modularCyclotomicCharacter_rat m u
  refine ⟨σ, ?_⟩
  change (modularCyclotomicCharacter (AlgebraicClosure ℚ) _ σ.toRingEquiv) ^ 1 = u
  rw [pow_one]
  exact hσ

/-- Concrete $i$-th power multiplicative character on $\mathbb{Z}/m\mathbb{Z}$. -/
def cyclotomicPowerChar (m : ℕ) [NeZero m] (i : ℕ) :
    MulChar (ZMod m) (ZMod m) where
  toFun x := if IsUnit x then x ^ i else 0
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        simp [hx, hy, hxy, mul_pow]
      · have hxy : ¬ IsUnit (x * y) := fun h ↦ hy (isUnit_of_mul_isUnit_right h)
        simp [hx, hy, hxy]
    · have hxy : ¬ IsUnit (x * y) := fun h ↦ hx (isUnit_of_mul_isUnit_left h)
      simp [hx, hxy]
  map_nonunit' x hx := by simp [hx]

/-- On units $u \in (\mathbb{Z}/m\mathbb{Z})^\times$, `cyclotomicPowerChar m i` evaluates to
$u^i$ and remains a unit. -/
theorem isUnit_cyclotomicPowerChar_unit (m : ℕ) [NeZero m] (i : ℕ) (u : (ZMod m)ˣ) :
    cyclotomicPowerChar m i (u : ZMod m) = ((u ^ i : (ZMod m)ˣ) : ZMod m) ∧
      IsUnit (cyclotomicPowerChar m i (u : ZMod m)) := by
  have hu : IsUnit (u : ZMod m) := u.isUnit
  have heval : cyclotomicPowerChar m i (u : ZMod m) = (u : ZMod m) ^ i := by
    simp [cyclotomicPowerChar, hu]
  rw [heval, Units.val_pow_eq_pow_val]
  exact ⟨rfl, (u ^ i).isUnit⟩

/-- Compatibility between `cyclotomicPowerChar` and `tateCyclotomicChar` at weight $i$. -/
theorem cyclotomicPowerChar_tateCyclotomicChar (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) (i : ℕ) (σ : Field.absoluteGaloisGroup F) :
    cyclotomicPowerChar m i ((tateCyclotomicChar F hunit 1 σ : (ZMod m)ˣ) : ZMod m) =
      ((tateCyclotomicChar F hunit i σ : (ZMod m)ˣ) : ZMod m) := by
  rw [tateCyclotomicChar_eq_pow_one F hunit i σ]
  exact (isUnit_cyclotomicPowerChar_unit m i (tateCyclotomicChar F hunit 1 σ)).1

/-- Weight-$i$ cyclotomic Galois-fixed submodule of $\mathbb{Z}/m\mathbb{Z}$, modeling
$H^0_{\mathrm{et}}(\mathrm{Spec}\,\mathcal{O}_F[1/\ell], \mu_m^{\otimes i})$. -/
def tateTwistFixedSubmodule (F : Type*) [Field F] {m : ℕ} [NeZero m] (hunit : IsUnit (m : F))
    (i : ℕ) :
    Submodule (ZMod m) (ZMod m) where
  carrier := { c : ZMod m | ∀ σ : Field.absoluteGaloisGroup F,
    ((tateCyclotomicChar F hunit i σ : (ZMod m)ˣ) : ZMod m) * c = c }
  zero_mem' σ := mul_zero _
  add_mem' {a b} ha hb σ := by rw [mul_add, ha σ, hb σ]
  smul_mem' r {a} ha σ := by
    change _ * (r * a) = r * a
    calc
      ((tateCyclotomicChar F hunit i σ : (ZMod m)ˣ) : ZMod m) * (r * a)
        = r * (((tateCyclotomicChar F hunit i σ : (ZMod m)ˣ) : ZMod m) * a) := by ring
      _ = r * a := by rw [ha σ]

/-- Every element of $\mathbb{Z}/m\mathbb{Z}$ lies in the weight-$0$ Galois-fixed submodule,
and in particular $1 \in H^0(G_F, \mathbb{Z}/m\mathbb{Z}(0))$. -/
theorem one_mem_tateTwistFixedSubmodule_zero (F : Type*) [Field F] {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : F)) :
    (1 : ZMod m) ∈ tateTwistFixedSubmodule F hunit 0 ∧
      tateTwistFixedSubmodule F hunit 0 = ⊤ := by
  have htop : tateTwistFixedSubmodule F hunit 0 = ⊤ := by
    ext c
    simp [tateTwistFixedSubmodule]
  refine ⟨?_, htop⟩
  rw [htop]
  exact Submodule.mem_top

/-- Over an algebraically closed field $F$, every automorphism of $\overline{F}/F$ is trivial and
the weight-$i$ fixed submodule equals all of $\mathbb{Z}/m\mathbb{Z}$ for every weight $i$. -/
theorem tateTwistFixedSubmodule_eq_top_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    {m : ℕ} [NeZero m] (hunit : IsUnit (m : F)) (i : ℕ) :
    tateTwistFixedSubmodule F hunit i = ⊤ := by
  ext c
  simp only [Submodule.mem_top, iff_true]
  intro σ
  have hσ : σ = 1 := AlgEquiv.ext fun x ↦ by
    obtain ⟨a, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := AlgebraicClosure F)).2 x
    exact σ.commutes a
  rw [hσ, map_one, Units.val_one, one_mul]

/-- Odd-weight vanishing over $\mathbb{Q}$ for odd prime-power moduli $\ell^r$ ($\ell \ge 3$,
$r \ge 1$): realizing $-1 \in (\mathbb{Z}/\ell^r\mathbb{Z})^\times$ via the surjective modular
cyclotomic character annihilates all Galois invariants in odd weight $2 k + 1$. -/
theorem tateTwistFixedSubmodule_rat_odd_eq_bot (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) {r : ℕ}
    (hr : 1 ≤ r) (hunit : IsUnit (((l ^ r : ℕ) : ℚ))) (k : ℕ) :
    tateTwistFixedSubmodule ℚ hunit (2 * k + 1) = ⊥ := by
  have hlr : 3 ≤ l ^ r := le_trans hl (Nat.le_self_pow (Nat.ne_of_gt hr) l)
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨σ, hσ⟩ := surjective_tateCyclotomicChar_one_rat (l ^ r) hunit (-1)
  have hpow : tateCyclotomicChar ℚ hunit (2 * k + 1) σ = (-1 : (ZMod (l ^ r))ˣ) ^ (2 * k + 1) := by
    rw [tateCyclotomicChar_eq_pow_one, hσ]
  have hneg : (-1 : (ZMod (l ^ r))ˣ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hfix : ((-1 : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * c = c := by
    have h := hc σ
    rwa [hpow, hneg] at h
  have htwo : (2 : ZMod (l ^ r)) * c = 0 := by
    calc
      (2 : ZMod (l ^ r)) * c = c + c := two_mul c
      _ = c - ((-1 : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * c := by
        rw [Units.val_neg, Units.val_one]
        ring
      _ = 0 := sub_eq_zero.mpr hfix.symm
  have hodd : ¬ (2 ∣ l) := by
    intro h2l
    have h2eq : l = 2 := ((Fact.out : l.Prime).dvd_iff_eq (by omega)).mp h2l
    omega
  have hcop : Nat.Coprime 2 (l ^ r) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.pow_right r
  have hunit2 : IsUnit (2 : ZMod (l ^ r)) := (ZMod.isUnit_iff_coprime 2 (l ^ r)).mpr hcop
  exact hunit2.mul_right_eq_zero.mp htwo

/-- Subsingleton characterization of odd-weight Galois invariants over $\mathbb{Q}$ at odd prime
powers $\ell^r$ ($\ell \ge 3$, $r \ge 1$). -/
theorem subsingleton_tateTwistFixed_rat_odd (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) {r : ℕ}
    (hr : 1 ≤ r) (hunit : IsUnit (((l ^ r : ℕ) : ℚ))) (k : ℕ) :
    Subsingleton (tateTwistFixedSubmodule ℚ hunit (2 * k + 1)) := by
  rw [tateTwistFixedSubmodule_rat_odd_eq_bot l hl hr hunit k]
  infer_instance

end ModularCyclotomicTwists

/-! ### 4. Hilbert 90, Integral Kummer Classes, and Steinberg Cup-Product Vanishing -/

section Hilbert90AndIntegralKummer

/-- Hilbert's Theorem 90 in continuous Galois cohomology: degree-$1$ cohomology of
$(F^{\mathrm{s}})^\times$ is a subsingleton for every field $F$. -/
theorem subsingleton_h1_units_hilbert90 (F : Type*) [Field F] :
    Subsingleton
      (continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F))) := by
  refine ⟨fun x y ↦ ?_⟩
  have hz := TauCeti.hilbert90 F
  have hhom : (0 : continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F)) ⟶
        continuousCohomology 1
          (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F))) =
      𝟙 _ := hz.eq_of_src _ _
  have hx0 : x = 0 := by simpa using (ConcreteCategory.congr_hom hhom x).symm
  have hy0 : y = 0 := by simpa using (ConcreteCategory.congr_hom hhom y).symm
  exact hx0.trans hy0.symm

/-- Positive-degree continuous Galois cohomology vanishes together with `SuslinRigid` across any
extension $F \to E$ of separably closed fields with $m \in F^\times$. -/
theorem galoisCohomology_succ_suslinRigid (F E : Type*) [Field F] [IsSepClosed F] [Field E]
    [IsSepClosed E] [Algebra F E] {m : ℕ} (hunit : IsUnit (m : F))
    (X : TopRep ℤ (TauCeti.AbsoluteGaloisGroup F))
    (Y : TopRep ℤ (TauCeti.AbsoluteGaloisGroup E)) (p : ℕ) :
    SuslinRigid (F := F) (E := E) m ∧
      Subsingleton (continuousCohomology (p + 1) X) ∧
      Subsingleton (continuousCohomology (p + 1) Y) := by
  refine ⟨suslinRigid_of_isSepClosed F E hunit, ?_, ?_⟩
  · exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_succ_of_subsingleton X p
  · exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_succ_of_subsingleton Y p

/-- Canonical weight-$1$ degree-$1$ Kummer comparison isomorphism
$\mathrm{Additive}(F^\times / (F^\times)^m) \simeq_+ H^1(G_F, \mu_m)$ when $m \in F^\times$. -/
def kummerMotivicEtaleEquiv (F : Type*) [Field F] {m : ℕ} (hunit : IsUnit (m : F)) :
    Additive (TauCeti.powerClassQuotient Fˣ m) ≃+
      TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  MulEquiv.toAdditive (TauCeti.kummerIso F m hunit)

/-- Bijectivity of the weight-$1$ Kummer motivic-to-etale comparison map. -/
theorem kummerMotivicEtaleEquiv_bijective (F : Type*) [Field F] {m : ℕ}
    (hunit : IsUnit (m : F)) :
    Function.Bijective (kummerMotivicEtaleEquiv F hunit) :=
  (kummerMotivicEtaleEquiv F hunit).bijective

/-- Over a separably closed field $F$ with $m \in F^\times$, $H^1(G_F, \mu_m)$ vanishes. -/
theorem subsingleton_h1_kummer_of_isSepClosed (F : Type*) [Field F] [IsSepClosed F] {m : ℕ}
    (hunit : IsUnit (m : F)) :
    Subsingleton
      (TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) := by
  have hsub : Subsingleton (Additive (TauCeti.powerClassQuotient Fˣ m)) :=
    ⟨fun a b ↦ Additive.toMul.injective
      (@Subsingleton.elim _ (subsingleton_powerClassQuotient_of_isSepClosed F hunit) _ _)⟩
  exact (kummerMotivicEtaleEquiv F hunit).symm.injective.subsingleton

/-- Integral $\ell$-unit Kummer homomorphism into $H^1(G_F, \mu_{\ell^r})$ on
$(\mathcal{O}_F[1/\ell])^\times$ for a number field $F$, prime $\ell$, and exponent $r$. -/
def awayUnitKummerHom (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (r : ℕ) :
    (Localization.Away (l : 𝓞 F))ˣ →*
      Multiplicative
        (TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup F)
          (TauCeti.KummerCoeff F (l ^ r))) :=
  have hunit : IsUnit (((l ^ r : ℕ) : F)) :=
    isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (pow_ne_zero r (Fact.out : l.Prime).ne_zero))
  (TauCeti.kummerMap F (l ^ r) hunit).comp (Units.map (awayToFieldHom F l).toMonoidHom)

/-- Exact kernel of `awayUnitKummerHom`: an $\ell$-unit $u \in (\mathcal{O}_F[1/\ell])^\times$
maps to $1$ in $H^1(G_F, \mu_{\ell^r})$ if and only if its image in $F^\times$ is an $\ell^r$-th
power. -/
theorem awayUnitKummerHom_eq_one_iff (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    (r : ℕ) (u : (Localization.Away (l : 𝓞 F))ˣ) :
    awayUnitKummerHom F l r u = 1 ↔
      ∃ x : Fˣ, x ^ (l ^ r) = Units.map (awayToFieldHom F l).toMonoidHom u :=
  TauCeti.kummerMap_eq_one_iff _ _

/-- Every $\ell$-unit Kummer class in the image of `awayUnitKummerHom F l r` is annihilated by
$\ell^r$. -/
theorem awayUnitKummerHom_pow_eq_one (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    (r : ℕ) (u : (Localization.Away (l : 𝓞 F))ˣ) :
    (awayUnitKummerHom F l r u) ^ (l ^ r) = 1 := by
  rw [← map_pow, awayUnitKummerHom_eq_one_iff]
  exact ⟨Units.map (awayToFieldHom F l).toMonoidHom u,
    (map_pow (Units.map (awayToFieldHom F l).toMonoidHom) u (l ^ r)).symm⟩

/-- **Tate-Steinberg relation for $\ell$-inverted integral units**: if $a, b$ in
$(\mathcal{O}_F[1/\ell])^\times$ satisfy $a + b = 1$, their Kummer classes cup to $0$ in
$H^2(G_F, P)$ along every equivariant biadditive pairing $\mu$. -/
theorem explicitCup11_awayUnitKummerHom_eq_zero (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] (r : ℕ) {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F (l ^ r) →+ TauCeti.KummerCoeff F (l ^ r) →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F (l ^ r)),
      μ (g • x) (g • y) = g • μ x y)
    {a b : (Localization.Away (l : 𝓞 F))ˣ}
    (hab : ((a : Localization.Away (l : 𝓞 F)) + (b : Localization.Away (l : 𝓞 F))) = 1) :
    TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F (l ^ r)) (TauCeti.KummerCoeff F (l ^ r)) P μ
      continuous_of_discreteTopology hμ
      (Multiplicative.toAdd (awayUnitKummerHom F l r a))
      (Multiplicative.toAdd (awayUnitKummerHom F l r b)) = 0 := by
  have habF : ((Units.map (awayToFieldHom F l).toMonoidHom a : Fˣ) : F) +
      ((Units.map (awayToFieldHom F l).toMonoidHom b : Fˣ) : F) = 1 := by
    change awayToFieldHom F l (a : Localization.Away (l : 𝓞 F)) +
      awayToFieldHom F l (b : Localization.Away (l : 𝓞 F)) = 1
    rw [← map_add, hab, map_one]
  exact TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ _ habF

/-- For every odd prime $\ell \ge 3$ and positive level $r \ge 1$, the Kummer class of the
canonical uniformizer unit $\ell \in \mathbb{Z}[1/\ell]^\times$ in
$H^1(G_{\mathbb{Q}}, \mu_{\ell^r})$ is nontrivial. -/
theorem awayUnitKummerHom_primeAwayUnit_rat_ne_one (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) {r : ℕ}
    (hr : 1 ≤ r) :
    awayUnitKummerHom ℚ l r (primeAwayUnit ℚ l) ≠ 1 := by
  intro h
  rw [awayUnitKummerHom_eq_one_iff] at h
  rcases h with ⟨x, hx⟩
  have hcoe : ((x : ℚ) ^ (l ^ r)) = (l : ℚ) := by
    have h1 := congrArg (fun u : ℚˣ ↦ (u : ℚ)) hx
    rw [Units.val_pow_eq_pow_val, unitsMap_awayToFieldHom_primeAwayUnit] at h1
    exact h1
  have hval := congrArg (padicValRat l) hcoe
  rw [padicValRat.pow (x : ℚ), padicValRat.self (by omega : 1 < l)] at hval
  have hlr : 3 ≤ l ^ r := le_trans hl (Nat.le_self_pow (Nat.ne_of_gt hr) l)
  have hdvd : ((l ^ r : ℕ) : ℤ) ∣ 1 := ⟨padicValRat l (x : ℚ), by simpa using hval.symm⟩
  have hle : ((l ^ r : ℕ) : ℤ) ≤ 1 := Int.le_of_dvd Int.one_pos hdvd
  omega

/-- Nontriviality of $H^1(G_{\mathbb{Q}}, \mu_{\ell^r})$ for every odd prime $\ell \ge 3$ and
level $r \ge 1$. -/
theorem nontrivial_h1_kummer_rat_primePow (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) {r : ℕ}
    (hr : 1 ≤ r) :
    Nontrivial
      (TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup ℚ)
        (TauCeti.KummerCoeff ℚ (l ^ r))) :=
  ⟨Multiplicative.toAdd (awayUnitKummerHom ℚ l r (primeAwayUnit ℚ l)), 0, fun h ↦
    awayUnitKummerHom_primeAwayUnit_rat_ne_one l hl hr (Multiplicative.toAdd.injective h)⟩

end Hilbert90AndIntegralKummer

/-! ### 5. Canonical Cohomological Truncation in the Beilinson-Lichtenbaum Range -/

section BeilinsonLichtenbaumTruncation

/-- Canonical weight-$i$ cohomological truncation $\tau_{\le i} \varphi$ of a morphism of cochain
complexes of $(\mathbb{Z}/m\mathbb{Z})$-modules. -/
def truncComparisonMap {m : ℕ} {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ} (φ : K ⟶ L)
    (i : ℕ) :
    K.truncLE (i : ℤ) ⟶ L.truncLE (i : ℤ) :=
  CochainComplex.truncLEMap φ (i : ℤ)

/-- `truncComparisonMap` preserves identity morphisms. -/
@[scoped simp]
theorem truncComparisonMap_id (m : ℕ) (K : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ) (i : ℕ) :
    truncComparisonMap (𝟙 K) i = 𝟙 (K.truncLE (i : ℤ)) :=
  HomologicalComplex.truncLEMap_id K (ComplexShape.embeddingUpIntLE (i : ℤ))

/-- Functoriality of `truncComparisonMap` under composition of cochain morphisms. -/
theorem truncComparisonMap_comp {m : ℕ} {K L M : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ}
    (φ : K ⟶ L) (ψ : L ⟶ M) (i : ℕ) :
    truncComparisonMap (φ ≫ ψ) i = truncComparisonMap φ i ≫ truncComparisonMap ψ i :=
  HomologicalComplex.truncLEMap_comp φ ψ (ComplexShape.embeddingUpIntLE (i : ℤ))

/-- Naturality of the canonical truncation inclusion $\iota_{\le i} : \tau_{\le i} \to \mathrm{id}$
with respect to `truncComparisonMap`. -/
theorem truncComparisonMap_naturality {m : ℕ} {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ}
    (φ : K ⟶ L) (i : ℕ) :
    truncComparisonMap φ i ≫ L.ιTruncLE (i : ℤ) = K.ιTruncLE (i : ℤ) ≫ φ :=
  CochainComplex.ιTruncLE_naturality φ (i : ℤ)

/-- Beilinson-Lichtenbaum truncated quasi-isomorphism predicate at weight $i$: $H^p(\varphi)$ is
an isomorphism for all $p \le i$ while $K^\bullet$ is supported in degrees $\le i$. -/
def LichtenbaumQuasiIso {m : ℕ} {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ} (φ : K ⟶ L)
    (i : ℕ) : Prop :=
  (∀ p : ℤ, p ≤ (i : ℤ) → QuasiIsoAt φ p) ∧ K.IsLE (i : ℤ)

/-- **Suslin-Voevodsky Theorem 7.4 homological truncation equivalence**: a comparison morphism
$\varphi : K^\bullet \to L^\bullet$ satisfies `LichtenbaumQuasiIso φ i` if and only if both
$\iota_{\le i} : \tau_{\le i} K^\bullet \to K^\bullet$ and
`truncComparisonMap φ i` are global quasi-isomorphisms. -/
theorem lichtenbaumQuasiIso_iff_trunc_quasiIso {m : ℕ}
    {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ} (φ : K ⟶ L) (i : ℕ) :
    LichtenbaumQuasiIso φ i ↔
      QuasiIso (K.ιTruncLE (i : ℤ)) ∧ QuasiIso (truncComparisonMap φ i) := by
  rw [LichtenbaumQuasiIso, CochainComplex.quasiIso_ιTruncLE_iff, truncComparisonMap,
    CochainComplex.quasiIso_truncLEMap_iff, and_comm]

/-- In the Beilinson-Lichtenbaum range $p \le i$, `LichtenbaumQuasiIso φ i` forces the induced
cohomology map $H^p(\varphi)$ to be an isomorphism in `ModuleCat (ZMod m)`. -/
theorem isIso_homologyMap_of_lichtenbaumQuasiIso {m : ℕ}
    {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ} {φ : K ⟶ L} {i : ℕ}
    (h : LichtenbaumQuasiIso φ i) {p : ℕ} (hp : p ≤ i) :
    IsIso (HomologicalComplex.homologyMap φ (p : ℤ)) := by
  have hqi : QuasiIsoAt φ (p : ℤ) := h.1 (p : ℤ) (Nat.cast_le.mpr hp)
  rwa [quasiIsoAt_iff_isIso_homologyMap] at hqi

/-- Above the Beilinson-Lichtenbaum weight bound ($i + 1 \le p$), both $H^p(K^\bullet)$ and
$H^p(\tau_{\le i} L^\bullet)$ vanish. -/
theorem isZero_homology_above_of_lichtenbaumQuasiIso {m : ℕ}
    {K L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ} {φ : K ⟶ L} {i : ℕ}
    (h : LichtenbaumQuasiIso φ i) {p : ℕ} (hp : i + 1 ≤ p) :
    IsZero (K.homology (p : ℤ)) ∧ IsZero ((L.truncLE (i : ℤ)).homology (p : ℤ)) := by
  have hlt : (i : ℤ) < (p : ℤ) := by omega
  have hK : K.IsLE (i : ℤ) := h.2
  have hL0 : IsZero ((L.truncLE (i : ℤ)).homology (p : ℤ)) :=
    ((L.truncLE (i : ℤ)).exactAt_of_isSupported (ComplexShape.embeddingUpIntLE (i : ℤ)) (p : ℤ)
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff (i : ℤ) (p : ℤ)).mpr hlt)).isZero_homology
  exact ⟨K.isZero_of_isLE (i : ℤ) (p : ℤ) hlt, hL0⟩

/-- Canonical universal producer: for every cochain complex $L^\bullet$ of
$(\mathbb{Z}/m\mathbb{Z})$-modules and every weight $i \in \mathbb{N}$, the truncation inclusion
$\iota_{\le i} : \tau_{\le i} L^\bullet \to L^\bullet$ satisfies `LichtenbaumQuasiIso` at weight
$i$, and `truncComparisonMap (L.ιTruncLE i) i` is a global quasi-isomorphism. -/
theorem lichtenbaumQuasiIso_inclTruncLE (m : ℕ) (L : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ)
    (i : ℕ) :
    LichtenbaumQuasiIso (L.ιTruncLE (i : ℤ)) i ∧
      QuasiIso (truncComparisonMap (L.ιTruncLE (i : ℤ)) i) := by
  have hrange : ∀ p : ℤ, p ≤ (i : ℤ) → QuasiIsoAt (L.ιTruncLE (i : ℤ)) p :=
    fun p hp ↦ L.quasiIsoAt_ιTruncLE (i : ℤ) p hp
  have hisle : (L.truncLE (i : ℤ)).IsLE (i : ℤ) := by
    rw [CochainComplex.isLE_iff]
    intro p hp
    exact (L.truncLE (i : ℤ)).exactAt_of_isSupported (ComplexShape.embeddingUpIntLE (i : ℤ)) p
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff (i : ℤ) p).mpr hp)
  have hlq : LichtenbaumQuasiIso (L.ιTruncLE (i : ℤ)) i := ⟨hrange, hisle⟩
  exact ⟨hlq, ((lichtenbaumQuasiIso_iff_trunc_quasiIso (L.ιTruncLE (i : ℤ)) i).mp hlq).2⟩

/-- Degree-$(i + 1)$ single-term $(\mathbb{Z}/m\mathbb{Z})$-cochain complex modeling a nontrivial
untruncated etale cohomology class above the Beilinson-Lichtenbaum weight $i$. -/
def etaleTailComplex (m : ℕ) (i : ℕ) : CochainComplex (ModuleCat.{0} (ZMod m)) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} (ZMod m)) (ComplexShape.up ℤ) ((i : ℤ) + 1)).obj
    (ModuleCat.of (ZMod m) (ZMod m))

/-- Canonical truncation on `etaleTailComplex m i` satisfies `LichtenbaumQuasiIso` at weight $i$
for every modulus $m$ and weight $i$. -/
theorem lichtenbaumQuasiIso_etaleTailComplex (m : ℕ) (i : ℕ) :
    LichtenbaumQuasiIso ((etaleTailComplex m i).ιTruncLE (i : ℤ)) i :=
  (lichtenbaumQuasiIso_inclTruncLE m (etaleTailComplex m i) i).1

end BeilinsonLichtenbaumTruncation

/-! ### 6. Closed Ground Realizations and Sharpness Obstruction Suite -/

section GroundRealizationsAndSharpness

/-- Explicit primitive $4$-th root of unity $2 \in \mu_4(\mathbb{Z}/5\mathbb{Z})$ over
$\mathbb{Z}/5\mathbb{Z}$. -/
def zmodFiveFourthRoot : rootsOfUnity 4 (ZMod 5) :=
  ⟨⟨(2 : ZMod 5), (3 : ZMod 5), by decide, by decide⟩, by
    rw [mem_rootsOfUnity]
    apply Units.ext
    decide⟩

/-- Concrete rank-$2$ determinant and polynomial realization of `zmodFiveFourthRoot` in
$\mathrm{GL}_2(\mathbb{Z}/5\mathbb{Z})$ and $\mu_2(\mathbb{Z}[X])$. -/
theorem ground_glFirstSlot_zmodFive :
    ((Matrix.GeneralLinearGroup.det
        (glFirstSlotHom (ZMod 5) (by decide : 2 ≤ 2) 4 zmodFiveFourthRoot) : (ZMod 5)ˣ) :
      ZMod 5) = 2 ∧
    LinearMap.det (rootFirstSlotLin (ZMod 5) (by decide : 2 ≤ 2) 4 zmodFiveFourthRoot) =
      (2 : ZMod 5) ∧
    polyEvalRootsHom ℤ 2 7 (polyRootsEquiv ℤ 2 1) = 1 := by
  refine ⟨?_, ?_, polyEvalRootsHom_polyRootsEquiv ℤ 2 7 1⟩
  · rw [det_glFirstSlotHom]
    rfl
  · rw [det_rootFirstSlotLin]
    rfl

/-- Closed $0$-binder Suslin rigidity realization at the odd prime $\ell = 3$ over
$\overline{\mathbb{Q}}$. -/
theorem ground_suslinRigid_algClosure_rat_three :
    SuslinRigid (F := AlgebraicClosure ℚ) (E := AlgebraicClosure ℚ) 3 ∧
      Function.Bijective
        (suslinRootsEquiv (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
          (by norm_num : IsUnit ((3 : ℕ) : AlgebraicClosure ℚ))) :=
  ⟨suslinRigid_of_isSepClosed (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
      (by norm_num : IsUnit ((3 : ℕ) : AlgebraicClosure ℚ)),
    suslinRootsEquiv_bijective (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
      (by norm_num : IsUnit ((3 : ℕ) : AlgebraicClosure ℚ))⟩

/-- Closed $0$-binder number-ring root-of-unity bijections on $\mathbb{Z}[1/3] \subset \mathbb{Q}$
at $\ell = 3$ and $m = 3$, together with the Kummer uniformizer torsion law. -/
theorem ground_intRoots_away_rat_three :
    Function.Bijective (@intRootsEquivAway ℚ _ _ 3 ⟨by decide⟩ 3 (by decide)) ∧
      Function.Bijective (@awayRootsEquivField ℚ _ _ 3 ⟨by decide⟩ 3 (by decide)) ∧
      (@awayUnitKummerHom ℚ _ _ 3 ⟨by decide⟩ 1 (primeAwayUnit ℚ 3)) ^ 3 = 1 :=
  ⟨@intRootsEquivAway_bijective ℚ _ _ 3 ⟨by decide⟩ 3 (by decide),
    @awayRootsEquivField_bijective ℚ _ _ 3 ⟨by decide⟩ 3 (by decide),
    @awayUnitKummerHom_pow_eq_one ℚ _ _ 3 ⟨by decide⟩ 1 (primeAwayUnit ℚ 3)⟩

/-- Closed $0$-binder weight-$2$ cyclotomic Galois-invariant contrast over $\mathbb{Q}$ between
$\ell = 3$ ($H^0(G_{\mathbb{Q}}, \mathbb{Z}/3\mathbb{Z}(2)) = \mathbb{Z}/3\mathbb{Z}$, matching
$3 \mid 24$) and $\ell = 5$ ($H^0(G_{\mathbb{Q}}, \mathbb{Z}/5\mathbb{Z}(2)) = 0$, matching
$5 \nmid 24$). -/
theorem ground_tateTwistFixed_rat_three_vs_five_weight_two :
    (1 : ZMod 3) ∈ tateTwistFixedSubmodule ℚ (by norm_num : IsUnit ((3 : ℕ) : ℚ)) 2 ∧
      tateTwistFixedSubmodule ℚ (by norm_num : IsUnit ((5 : ℕ) : ℚ)) 2 = ⊥ := by
  constructor
  · intro σ
    have hu : ∀ u : (ZMod 3)ˣ, u ^ 2 = 1 := by decide
    have hsq : tateCyclotomicChar ℚ (by norm_num : IsUnit ((3 : ℕ) : ℚ)) 2 σ = 1 := by
      rw [tateCyclotomicChar_eq_pow_one]
      exact hu _
    rw [hsq, Units.val_one, one_mul]
  · rw [Submodule.eq_bot_iff]
    intro c hc
    let u2 : (ZMod 5)ˣ := ⟨(2 : ZMod 5), (3 : ZMod 5), by decide, by decide⟩
    obtain ⟨σ, hσ⟩ := surjective_tateCyclotomicChar_one_rat 5
      (by norm_num : IsUnit ((5 : ℕ) : ℚ)) u2
    have hsq : tateCyclotomicChar ℚ (by norm_num : IsUnit ((5 : ℕ) : ℚ)) 2 σ = u2 ^ 2 := by
      rw [tateCyclotomicChar_eq_pow_one, hσ]
    have hfix : ((u2 ^ 2 : (ZMod 5)ˣ) : ZMod 5) * c = c := by
      have h := hc σ
      rwa [hsq] at h
    have h22 : ((u2 ^ 2 : (ZMod 5)ˣ) : ZMod 5) = 4 := by decide
    rw [h22] at hfix
    have h3 : (3 : ZMod 5) * c = 0 := by
      calc
        (3 : ZMod 5) * c = (4 : ZMod 5) * c - c := by ring
        _ = 0 := sub_eq_zero.mpr hfix
    have hu3 : IsUnit (3 : ZMod 5) := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
    exact hu3.mul_right_eq_zero.mp h3

/-- Closed $0$-binder Beilinson-Lichtenbaum truncation realization over $\mathbb{Z}/3\mathbb{Z}$
at weight $i = 2$. -/
theorem ground_lichtenbaumQuasiIso_three_two :
    LichtenbaumQuasiIso ((etaleTailComplex 3 2).ιTruncLE 2) 2 :=
  lichtenbaumQuasiIso_etaleTailComplex 3 2

/-- **Sharpness 1 (Inseparable $p$-torsion collapse in characteristic $\ell$)**: over any field
$F$ of prime characteristic $\ell$ (even when $F$ is separably closed), $\ell^r$ ($r \ge 1$) is
not a unit in $F$ and $\mu_{\ell^r}(F)$ collapses to the trivial group rather than having
cardinality $\ell^r$. -/
theorem char_eq_modulus_rootsOfUnity_sharpness (F : Type*) [Field F] (l : ℕ) [Fact l.Prime]
    [CharP F l] {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsUnit (((l ^ r : ℕ) : F)) ∧ Subsingleton (rootsOfUnity (l ^ r) F) := by
  have hl0 : (l : F) = 0 := CharP.cast_eq_zero F l
  have hlr0 : (((l ^ r : ℕ) : F)) = 0 := by
    rw [Nat.cast_pow, hl0, zero_pow (Nat.ne_of_gt hr)]
  have hnot_unit : ¬ IsUnit (((l ^ r : ℕ) : F)) := by
    rw [hlr0]
    exact not_isUnit_zero
  refine ⟨hnot_unit, ⟨fun ζ ξ ↦ ?_⟩⟩
  have hsub_pow : ∀ u : rootsOfUnity (l ^ r) F, (((u : Fˣ) : F) - 1) ^ (l ^ r) = 0 := by
    intro u
    have hu : (((u : Fˣ) : F)) ^ (l ^ r) = 1 :=
      congrArg Units.val ((mem_rootsOfUnity (l ^ r) (u : Fˣ)).mp u.2)
    rw [sub_pow_char_pow, one_pow, hu, sub_self]
  have hζ : ((ζ : Fˣ) : F) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hsub_pow ζ))
  have hξ : ((ξ : Fˣ) : F) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hsub_pow ξ))
  exact Subtype.ext (Units.ext (hζ.trans hξ.symm))

/-- **Sharpness 2 (Failure of $\mathbb{A}^1$-homotopy invariance over non-reduced rings)**: over
$R = \mathbb{Z}/9\mathbb{Z}$, the linear polynomial $1 + 3 X$ defines a $3$-rd root of unity in
$(\mathbb{Z}/9\mathbb{Z})[X]$ whose evaluations at $0$ and $1$ disagree, so
`polyConstRootsHom (ZMod 9) 3` is not surjective. -/
theorem a1_invariance_nilpotent_zmod_nine_sharpness :
    (∃ u : rootsOfUnity 3 (Polynomial (ZMod 9)),
      polyEvalRootsHom (ZMod 9) 3 0 u ≠ polyEvalRootsHom (ZMod 9) 3 1 u) ∧
      ¬ Function.Surjective (polyConstRootsHom (ZMod 9) 3) := by
  let p : Polynomial (ZMod 9) := 1 + C (3 : ZMod 9) * X
  let q : Polynomial (ZMod 9) := 1 + C (6 : ZMod 9) * X
  have hadd : C (3 : ZMod 9) + C (6 : ZMod 9) = 0 := by
    rw [← map_add, show (3 + 6 : ZMod 9) = 0 by decide, map_zero]
  have hmul36 : C (3 : ZMod 9) * C (6 : ZMod 9) = 0 := by
    rw [← map_mul, show (3 * 6 : ZMod 9) = 0 by decide, map_zero]
  have hmul33 : C (3 : ZMod 9) * C (3 : ZMod 9) = 0 := by
    rw [← map_mul, show (3 * 3 : ZMod 9) = 0 by decide, map_zero]
  have hpq : p * q = 1 := by
    calc
      p * q = 1 + (C (3 : ZMod 9) + C (6 : ZMod 9)) * X +
          (C (3 : ZMod 9) * C (6 : ZMod 9)) * X ^ 2 := by ring
      _ = 1 := by
        rw [hadd, hmul36]
        ring
  have hqp : q * p = 1 := by rw [mul_comm, hpq]
  let up : (Polynomial (ZMod 9))ˣ := ⟨p, q, hpq, hqp⟩
  have hp2 : p ^ 2 = q := by
    have h33 : C (3 : ZMod 9) + C (3 : ZMod 9) = C (6 : ZMod 9) := by
      rw [← map_add, show (3 + 3 : ZMod 9) = 6 by decide]
    calc
      p ^ 2 = 1 + (C (3 : ZMod 9) + C (3 : ZMod 9)) * X +
          (C (3 : ZMod 9) * C (3 : ZMod 9)) * X ^ 2 := by ring
      _ = q := by
        rw [h33, hmul33]
        ring
  have hp3 : p ^ 3 = 1 := by
    calc
      p ^ 3 = p ^ 2 * p := by ring
      _ = q * p := by rw [hp2]
      _ = 1 := hqp
  have hmem : up ∈ rootsOfUnity 3 (Polynomial (ZMod 9)) :=
    (mem_rootsOfUnity 3 up).mpr (Units.ext hp3)
  let u : rootsOfUnity 3 (Polynomial (ZMod 9)) := ⟨up, hmem⟩
  have hdiff : polyEvalRootsHom (ZMod 9) 3 0 u ≠ polyEvalRootsHom (ZMod 9) 3 1 u := by
    intro heq
    have hval := congrArg (fun z : rootsOfUnity 3 (ZMod 9) ↦ ((z : (ZMod 9)ˣ) : ZMod 9)) heq
    have hev0 : ((polyEvalRootsHom (ZMod 9) 3 0 u : (ZMod 9)ˣ) : ZMod 9) = 1 := by
      change Polynomial.eval 0 p = 1
      simp [p]
    have hev1 : ((polyEvalRootsHom (ZMod 9) 3 1 u : (ZMod 9)ˣ) : ZMod 9) = 4 := by
      have hp1 : Polynomial.eval 1 p = 1 + 3 * 1 := by simp [p]
      have h4 : (1 + 3 * 1 : ZMod 9) = 4 := by decide
      exact hp1.trans h4
    rw [hev0, hev1] at hval
    have h14 : (1 : ZMod 9) ≠ 4 := by decide
    exact h14 hval
  refine ⟨⟨u, hdiff⟩, fun hsurj ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := hsurj u
  apply hdiff
  rw [← hζ, polyEvalRootsHom_polyConstRootsHom, polyEvalRootsHom_polyConstRootsHom]

/-- **Sharpness 3 (Non-separably-closed source field obstruction to Suslin rigidity)**: over the
extension $\mathbb{Q} \hookrightarrow \mathbb{Q}^{\mathrm{s}}$ at the odd prime $\ell = 3$
(invertible in $\mathbb{Q}$), `suslinRootsMap` fails to be surjective and `SuslinRigid` fails. -/
theorem non_sepClosed_roots_baseChange_obstruction :
    ¬ Function.Surjective (suslinRootsMap ℚ (SeparableClosure ℚ) 3) ∧
      ¬ SuslinRigid (F := ℚ) (E := SeparableClosure ℚ) 3 := by
  have hsubQ : Subsingleton (rootsOfUnity 3 ℚ) := by
    refine ⟨fun a b ↦ ?_⟩
    have hroot : ∀ u : rootsOfUnity 3 ℚ, ((u : ℚˣ) : ℚ) = 1 := by
      intro u
      have hu3 : (((u : ℚˣ) : ℚ)) ^ 3 = 1 :=
        congrArg Units.val ((mem_rootsOfUnity 3 (u : ℚˣ)).mp u.2)
      nlinarith [sq_nonneg (((u : ℚˣ) : ℚ) + 1 / 2)]
    exact Subtype.ext (Units.ext ((hroot a).trans (hroot b).symm))
  have hnot_surj : ¬ Function.Surjective (suslinRootsMap ℚ (SeparableClosure ℚ) 3) := by
    intro hsurj
    have hsubS : Subsingleton (rootsOfUnity 3 (SeparableClosure ℚ)) := hsurj.subsingleton
    have hneS : NeZero (3 : SeparableClosure ℚ) := ⟨by norm_num⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) 3
    let uζ : rootsOfUnity 3 (SeparableClosure ℚ) := hζ.toRootsOfUnity
    have hu1 : uζ = 1 := Subsingleton.elim uζ 1
    have hval1 : ζ = 1 := congrArg (fun z : rootsOfUnity 3 (SeparableClosure ℚ) ↦
      ((z : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ)) hu1
    exact hζ.ne_one (by decide : 1 < 3) hval1
  exact ⟨hnot_surj, fun hrig ↦ hnot_surj hrig.1.2⟩

/-- **Sharpness 4 (Necessity of $\tau_{\le i}$ truncation above the Beilinson-Lichtenbaum bound)**:
for every modulus $m \ge 2$ and every positive weight $i \ge 2$, the canonical truncation map
$\iota_{\le i}$ on `etaleTailComplex m i` satisfies `LichtenbaumQuasiIso` in degrees $\le i$, yet
fails to be a quasi-isomorphism at degree $i + 1$ and fails to be a global quasi-isomorphism. -/
theorem truncation_degree_bound_sharpness (m : ℕ) (hm : 2 ≤ m) {i : ℕ} (hi : 2 ≤ i) :
    LichtenbaumQuasiIso ((etaleTailComplex m i).ιTruncLE (i : ℤ)) i ∧
      ¬ QuasiIsoAt ((etaleTailComplex m i).ιTruncLE (i : ℤ)) ((i : ℤ) + 1) ∧
      ¬ QuasiIso ((etaleTailComplex m i).ιTruncLE (i : ℤ)) := by
  have hi_pos : 0 < i := Nat.zero_lt_of_lt hi
  have hlq : LichtenbaumQuasiIso ((etaleTailComplex m i).ιTruncLE (i : ℤ)) i :=
    lichtenbaumQuasiIso_etaleTailComplex m i
  have hnot_at : ¬ QuasiIsoAt ((etaleTailComplex m i).ιTruncLE (i : ℤ)) ((i : ℤ) + 1) := by
    intro hqi
    rw [quasiIsoAt_iff_isIso_homologyMap] at hqi
    have hsrc0 : IsZero (((etaleTailComplex m i).truncLE (i : ℤ)).homology ((i : ℤ) + 1)) :=
      (((etaleTailComplex m i).truncLE (i : ℤ)).exactAt_of_isSupported
        (ComplexShape.embeddingUpIntLE (i : ℤ)) ((i : ℤ) + 1)
        ((ComplexShape.notMem_range_embeddingUpIntLE_iff (i : ℤ) ((i : ℤ) + 1)).mpr
          (by omega))).isZero_homology
    have htgt0 : IsZero ((etaleTailComplex m i).homology ((i : ℤ) + 1)) :=
      hsrc0.of_iso (asIso (HomologicalComplex.homologyMap
        ((etaleTailComplex m i).ιTruncLE (i : ℤ)) ((i : ℤ) + 1))).symm
    have hiso : (etaleTailComplex m i).homology ((i : ℤ) + 1) ≅ ModuleCat.of (ZMod m) (ZMod m) :=
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) ((i : ℤ) + 1)
        (ModuleCat.of (ZMod m) (ZMod m))
    have hmod0 : IsZero (ModuleCat.of (ZMod m) (ZMod m)) := htgt0.of_iso hiso.symm
    have hhom : (0 : ModuleCat.of (ZMod m) (ZMod m) ⟶ ModuleCat.of (ZMod m) (ZMod m)) =
        𝟙 (ModuleCat.of (ZMod m) (ZMod m)) := hmod0.eq_of_src _ _
    have h01 : (0 : ZMod m) = 1 := by
      simpa using ConcreteCategory.congr_hom hhom (1 : ZMod m)
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h01.symm)
    have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have hcontr : m + hi_pos.le.dest.choose < 2 := by omega
    omega
  refine ⟨hlq, hnot_at, fun hglobal ↦ ?_⟩
  rw [quasiIso_iff] at hglobal
  exact hnot_at (hglobal ((i : ℤ) + 1))

end GroundRealizationsAndSharpness

end Algebra.KTheory.SuslinRigidityMod
