module

public import PaperLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
public import TauCeti.RingTheory.SerreCondition.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Normal
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Depth-Two Reflexive Extension, Ambient `(S_2)` Hartogs Uniqueness, and Counterexample

Extension of module homomorphisms and sheaf sections across closed subsets of codimension at least
two under `Module.SatisfiesAmbientSerreS 2`, together with a sharp counterexample showing `(S_2)`
cannot be omitted even over a two-dimensional affine domain satisfying `(R_1)`.

## Main declarations

* Part 1 (codimension-two extension and ambient `(S_2)` Hartogs uniqueness):
  `PaperLib.LinearMap.bijective_of_localizedMap_bijective_of_height_lt_two`,
  `PaperLib.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_satisfiesAmbientSerreS_two`,
  `PaperLib.AlgebraicGeometry.tilde_toOpen_bijective_of_satisfiesAmbientSerreS_two`,
  `PaperLib.LinearEquiv.ofToOpenEquivOfSerreSTwo`,
  `PaperLib.LinearEquiv.toOpenₗ_ofToOpenEquivOfSerreSTwo`,
  `PaperLib.LinearEquiv.ofToOpenEquivOfSerreSTwo_unique`.
* Part 2 (projective permanence, normal rings, and converse Hartogs normality):
  `PaperLib.Module.SatisfiesAmbientSerreS.of_projective`,
  `PaperLib.Module.satisfiesAmbientSerreS_two_of_isIntegrallyClosed`,
  `PaperLib.Module.satisfiesAmbientSerreS_two_projective_of_isIntegrallyClosed`,
  `PaperLib.LinearEquiv.ofToOpenEquivOfIsIntegrallyClosed`,
  `PaperLib.LinearEquiv.toOpenₗ_ofToOpenEquivOfIsIntegrallyClosed`,
  `PaperLib.LinearEquiv.ofToOpenEquivOfIsIntegrallyClosed_unique`,
  `PaperLib.SerreCondition.isIntegrallyClosed_of_normal_of_toOpenₗ_bijective`,
  `PaperLib.SerreCondition.isIntegrallyClosed_of_satisfiesSerreR_one_of_toOpenₗ_bijective`.
* Part 3 (glued-two-points affine surface counterexample & `ℚ` witness):
  `PaperLib.SerreCondition.gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.gluedOriginIdeal`, `PaperLib.SerreCondition.gluedRegularOpen`,
  `PaperLib.SerreCondition.algebra_finiteType_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.isNoetherianRing_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.module_finite_mvPolynomial_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.not_isIntegrallyClosed_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.bijective_localizedMap_inclusion_of_ne_gluedOriginIdeal`,
  `PaperLib.SerreCondition.two_le_height_gluedOriginIdeal`,
  `PaperLib.SerreCondition.isRegularLocalRing_localization_atPrime_of_ne_gluedOriginIdeal`,
  `PaperLib.SerreCondition.isIntegrallyClosed_localization_atPrime_of_ne_gluedOriginIdeal`,
  `PaperLib.SerreCondition.satisfiesSerreR_one_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.satisfiesAmbientSerreS_two_mvPolynomial_over_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.isEmpty_linearEquiv_mvPolynomial_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.sectionsEquivOfLocallyBijective`,
  `PaperLib.SerreCondition.gluedRegularOpenSectionsEquiv`,
  `PaperLib.SerreCondition.bijective_toOpenₗ_mvPolynomial_gluedRegularOpen`,
  `PaperLib.SerreCondition.not_bijective_toOpenₗ_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.not_surjective_toOpenₗ_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.not_satisfiesAmbientSerreS_two_gluedTwoPointsSubalgebra`,
  `PaperLib.SerreCondition.gluedTwoPointsSubalgebra_rat_counterexample`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*,
  Cambridge Stud. Adv. Math. **39**, Cambridge Univ. Press, 1998.
  DOI: `10.1017/cbo9780511608681`.
* H. Matsumura, *Commutative Ring Theory*,
  Cambridge Stud. Adv. Math. **8**, Cambridge Univ. Press, 1987.
  DOI: `10.1017/cbo9781139171762`.
* D. Eisenbud, *Commutative Algebra*,
  Grad. Texts in Math. **150**, Springer, 1995.
  DOI: `10.1007/978-1-4612-5350-1`.
* N. Bourbaki, *Commutative Algebra, Chapters 1–7*,
  Springer, 1989. ISBN `3-540-19371-5`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace IsLocalRing RingTheory.Sequence
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.StructureSheaf

namespace PaperLib

/-! ### Part 1: Depth-two extension and ambient `(S_2)` Hartogs uniqueness -/

private lemma natCast_le_depth_of_satisfiesAmbientSerreS {n : ℕ} {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.SatisfiesAmbientSerreS n R M) {p : Ideal R} [p.IsPrime]
    (hp : (n : ℕ∞) ≤ p.height) :
    (n : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p)
      (LocalizedModule p.primeCompl M)) := by
  have h := (Module.satisfiesAmbientSerreS_iff_height.mp hM) p
  rw [min_eq_left (by exact_mod_cast hp)] at h
  exact_mod_cast h

namespace LinearMap

/-- **Codimension-two bijectivity criterion under ambient `(S_2)` and `(S_1)`.** Over a Noetherian
ring `R`, an `R`-linear map `f : M →ₗ[R] N` from a module `M` satisfying ambient `(S_2)` to a
module `N` satisfying ambient `(S_1)` is bijective if its localization at every prime of height
`< 2` is bijective. -/
theorem bijective_of_localizedMap_bijective_of_height_lt_two
    {R : Type u} {M : Type v} {N : Type w} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N)
    (hM : Module.SatisfiesAmbientSerreS 2 R M)
    (hN : Module.SatisfiesAmbientSerreS 1 R N)
    (hf : ∀ (p : Ideal R) [p.IsPrime], p.height < 2 →
      Function.Bijective (LocalizedModule.map p.primeCompl f)) :
    Function.Bijective f := by
  refine _root_.LinearMap.bijective_of_depth_of_addCommGroup f fun p _ ↦ ?_
  by_cases hp : p.height < 2
  · exact Or.inl (hf p hp)
  · right
    have h2 : (2 : ℕ∞) ≤ p.height := not_lt.mp hp
    refine ⟨natCast_le_depth_of_satisfiesAmbientSerreS hM h2, ?_⟩
    exact (TauCeti.one_le_depth_localizedModule_iff (p := p)).mp
      (natCast_le_depth_of_satisfiesAmbientSerreS hN (one_le_two.trans h2))

end LinearMap

namespace AlgebraicGeometry

/-- **Ambient `(S_2)` Hartogs principle for `structureSheafInType`.** Let `M` be a finite module
satisfying ambient `(S_2)` over a Noetherian ring `R`, and let `U ⊆ Spec R` be an open subset
containing every prime of height `< 2`. Then the canonical map `M → M~(U)` is bijective. -/
theorem StructureSheaf.toOpenₗ_bijective_of_satisfiesAmbientSerreS_two {R M : Type u} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U) :
    Function.Bijective (toOpenₗ R M U) :=
  TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_two_le_depth U fun p hpU ↦
    natCast_le_depth_of_satisfiesAmbientSerreS hM (not_lt.mp fun hlt ↦ hpU (hU p hlt))

/-- **Ambient `(S_2)` Hartogs principle for the quasi-coherent sheaf `M~` on `Spec R`.** Let `M`
be a finite module satisfying ambient `(S_2)` over a Noetherian ring `R`, and let `U` be an open
subset of `Spec R` containing every prime of height `< 2`. Then `M → M~(U)` is bijective. -/
theorem tilde_toOpen_bijective_of_satisfiesAmbientSerreS_two {R : CommRingCat.{u}}
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (U : (Spec R).Opens)
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U) :
    Function.Bijective (tilde.toOpen M U).hom :=
  TauCeti.AlgebraicGeometry.tilde_toOpen_bijective_of_two_le_depth M U fun p hpU ↦
    natCast_le_depth_of_satisfiesAmbientSerreS hM (not_lt.mp fun hlt ↦ hpU (hU p hlt))

end AlgebraicGeometry

namespace LinearEquiv

section HartogsEquiv

open PaperLib.AlgebraicGeometry.StructureSheaf

variable {R M N : Type u} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- **Global extension of `U`-section equivalences between ambient `(S_2)` modules.** Over a
Noetherian ring `R`, if `M` and `N` are finite modules both satisfying ambient `(S_2)` and
`U ⊆ Spec R` is an open subset containing all primes of height `< 2`, then any `R`-linear
equivalence `e : M~(U) ≃ₗ[R] N~(U)` extends to an explicit `R`-linear equivalence `M ≃ₗ[R] N`. -/
noncomputable def ofToOpenEquivOfSerreSTwo
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (hN : Module.SatisfiesAmbientSerreS 2 R N)
    (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R N).1.obj (op U)) :
    M ≃ₗ[R] N :=
  (_root_.LinearEquiv.ofBijective (toOpenₗ R M U)
    (toOpenₗ_bijective_of_satisfiesAmbientSerreS_two hM U hU)).trans <|
    e.trans (_root_.LinearEquiv.ofBijective (toOpenₗ R N U)
      (toOpenₗ_bijective_of_satisfiesAmbientSerreS_two hN U hU)).symm

/-- Compatibility of `PaperLib.LinearEquiv.ofToOpenEquivOfSerreSTwo` with restriction to sections
over `U`. -/
@[simp]
theorem toOpenₗ_ofToOpenEquivOfSerreSTwo
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (hN : Module.SatisfiesAmbientSerreS 2 R N)
    (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R N).1.obj (op U)) (m : M) :
    toOpenₗ R N U (ofToOpenEquivOfSerreSTwo hM hN U hU e m) = e (toOpenₗ R M U m) :=
  (_root_.LinearEquiv.ofBijective (toOpenₗ R N U)
    (toOpenₗ_bijective_of_satisfiesAmbientSerreS_two hN U hU)).apply_symm_apply _

/-- Uniqueness of the global extension `ofToOpenEquivOfSerreSTwo`. -/
theorem ofToOpenEquivOfSerreSTwo_unique
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (hN : Module.SatisfiesAmbientSerreS 2 R N)
    (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R N).1.obj (op U))
    {φ : M ≃ₗ[R] N} (hφ : ∀ m, toOpenₗ R N U (φ m) = e (toOpenₗ R M U m)) :
    φ = ofToOpenEquivOfSerreSTwo hM hN U hU e := by
  ext m
  exact (toOpenₗ_bijective_of_satisfiesAmbientSerreS_two hN U hU).1 ((hφ m).trans
    (toOpenₗ_ofToOpenEquivOfSerreSTwo hM hN U hU e m).symm)

end HartogsEquiv

end LinearEquiv

/-! ### Part 2: Projective permanence, normal rings, and converse Hartogs normality -/

namespace Module

open _root_.Module

/-- **Permanence of ambient `(S_n)` to finite projective modules.** If `R` satisfies ambient
`(S_n)` as a module over itself, then every finitely generated projective `R`-module `L`
satisfies ambient `(S_n)`, since each localization `L_p` is finite free over `R_p`. -/
theorem SatisfiesAmbientSerreS.of_projective {n : ℕ} {R : Type u} [CommRing R]
    {L : Type v} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Projective R L]
    (hR : SatisfiesAmbientSerreS n R R) :
    SatisfiesAmbientSerreS n R L := by
  intro p _
  have : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl L) :=
    Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl L)
  have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl L) :=
    Module.free_of_projective_of_isLocalRing
  rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl L) with _ | _
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  · rw [depth_eq_depth_self_of_free (LocalizedModule p.primeCompl L)]
    exact (satisfiesAmbientSerreS_self_iff.mp hR) p

/-- Every Noetherian integrally closed domain satisfies ambient `(S_2)` over itself. -/
theorem satisfiesAmbientSerreS_two_of_isIntegrallyClosed {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] :
    SatisfiesAmbientSerreS 2 R R :=
  satisfiesAmbientSerreS_self_iff_satisfiesSerreS.mpr <|
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨inferInstance,
        isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩

/-- Over a Noetherian integrally closed domain `R`, every finite projective `R`-module satisfies
ambient `(S_2)`. -/
theorem satisfiesAmbientSerreS_two_projective_of_isIntegrallyClosed {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    {L : Type v} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Projective R L] :
    SatisfiesAmbientSerreS 2 R L :=
  SatisfiesAmbientSerreS.of_projective satisfiesAmbientSerreS_two_of_isIntegrallyClosed

end Module

namespace LinearEquiv

section NormalHartogsEquiv

variable {R M L : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Projective R L]

/-- **Normal-ring specialization of reflexive extension.** Over a Noetherian integrally closed
domain `R`, if `M` is a finite ambient `(S_2)` module, `L` is a finite projective `R`-module,
and `U ⊆ Spec R` is an open subset containing every prime of height `< 2`, then any `R`-linear
equivalence `M~(U) ≃ₗ[R] L~(U)` extends to a global isomorphism `M ≃ₗ[R] L`. -/
noncomputable def ofToOpenEquivOfIsIntegrallyClosed
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R L).1.obj (op U)) :
    M ≃ₗ[R] L :=
  ofToOpenEquivOfSerreSTwo hM
    Module.satisfiesAmbientSerreS_two_projective_of_isIntegrallyClosed U hU e

/-- Compatibility of `ofToOpenEquivOfIsIntegrallyClosed` with restriction to `U`. -/
@[simp]
theorem toOpenₗ_ofToOpenEquivOfIsIntegrallyClosed
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R L).1.obj (op U)) (m : M) :
    toOpenₗ R L U (ofToOpenEquivOfIsIntegrallyClosed hM U hU e m) = e (toOpenₗ R M U m) :=
  toOpenₗ_ofToOpenEquivOfSerreSTwo hM
    Module.satisfiesAmbientSerreS_two_projective_of_isIntegrallyClosed U hU e m

/-- Uniqueness of `ofToOpenEquivOfIsIntegrallyClosed`. -/
theorem ofToOpenEquivOfIsIntegrallyClosed_unique
    (hM : Module.SatisfiesAmbientSerreS 2 R M) (U : Opens (PrimeSpectrum.Top R))
    (hU : ∀ p : PrimeSpectrum R, p.asIdeal.height < 2 → p ∈ U)
    (e : (structureSheafInType R M).1.obj (op U) ≃ₗ[R]
      (structureSheafInType R L).1.obj (op U))
    {φ : M ≃ₗ[R] L} (hφ : ∀ m, toOpenₗ R L U (φ m) = e (toOpenₗ R M U m)) :
    φ = ofToOpenEquivOfIsIntegrallyClosed hM U hU e :=
  ofToOpenEquivOfSerreSTwo_unique hM
    Module.satisfiesAmbientSerreS_two_projective_of_isIntegrallyClosed U hU e hφ

end NormalHartogsEquiv

end LinearEquiv

namespace SerreCondition

/-- **Converse Hartogs normality theorem (open normal locus).** If `U ⊆ Spec R` is an open subset
at every point of which `R_p` is an integrally closed domain and `toOpenₗ R R U` is bijective,
then `R` is integrally closed in its total ring of fractions. -/
theorem isIntegrallyClosed_of_normal_of_toOpenₗ_bijective {R : Type u} [CommRing R]
    (U : (Spec (.of R)).Opens)
    (hU : ∀ p : PrimeSpectrum R, p ∈ U →
      IsDomain (Localization.AtPrime p.asIdeal) ∧
        IsIntegrallyClosed (Localization.AtPrime p.asIdeal))
    (hbij : Function.Bijective (toOpenₗ R R U)) :
    IsIntegrallyClosed R :=
  TauCeti.AlgebraicGeometry.Spec.isIntegrallyClosed_of_presheaf_map_leTop_bijective U hU
    ((TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff U).mpr hbij)

/-- **Converse Hartogs normality theorem under `(R_1)`.** If `R` satisfies `(R_1)` and
`U ⊆ Spec R` is an open subset consisting of primes of height `≤ 1` such that `toOpenₗ R R U` is
bijective, then `R` is integrally closed. -/
theorem isIntegrallyClosed_of_satisfiesSerreR_one_of_toOpenₗ_bijective {R : Type u} [CommRing R]
    (hR : Ring.SatisfiesSerreR 1 R) (U : (Spec (.of R)).Opens)
    (hU : ∀ p : PrimeSpectrum R, p ∈ U → p.asIdeal.height ≤ 1)
    (hbij : Function.Bijective (toOpenₗ R R U)) :
    IsIntegrallyClosed R := by
  refine isIntegrallyClosed_of_normal_of_toOpenₗ_bijective U (fun p hp ↦ ?_) hbij
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    Ring.satisfiesSerreR_iff.mp hR p.asIdeal (hU p hp)
  have : IsRegularRing (Localization.AtPrime p.asIdeal) :=
    TauCeti.isRegularRing_of_isRegularLocalRing
  exact ⟨TauCeti.IsRegularLocalRing.isDomain, TauCeti.IsRegularRing.isIntegrallyClosed _⟩

/-! ### Part 3: The glued-two-points affine surface ring (sharp counterexample) -/

open MvPolynomial

section GluedTwoPoints

/-- The **glued-two-points affine surface subalgebra**
`R = {f ∈ k[x, y] | f(0, 0) = f(1, 0)}` of `k[x, y]` over a field `k`. Geometrically, `Spec R`
is obtained from the affine plane `𝔸²_k` by identifying `(0, 0)` and `(1, 0)` into a single
isolated non-normal point of codimension two. -/
def gluedTwoPointsSubalgebra (k : Type u) [Field k] : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {f | eval ![0, 0] f = eval ![1, 0] f}
  mul_mem' {a b} ha hb := by
    change eval ![0, 0] (a * b) = eval ![1, 0] (a * b)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change eval ![0, 0] (a + b) = eval ![1, 0] (a + b)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' c := by simp

/-- Definitional expansion of `gluedTwoPointsSubalgebra`. -/
theorem gluedTwoPointsSubalgebra_def (k : Type u) [Field k] :
    (gluedTwoPointsSubalgebra k : Set (MvPolynomial (Fin 2) k)) =
      {f | eval ![0, 0] f = eval ![1, 0] f} := by rfl

/-- Membership characterization for `gluedTwoPointsSubalgebra`. -/
@[simp]
theorem mem_gluedTwoPointsSubalgebra_iff {k : Type u} [Field k] {f : MvPolynomial (Fin 2) k} :
    f ∈ gluedTwoPointsSubalgebra k ↔ eval ![0, 0] f = eval ![1, 0] f := Iff.rfl

/-- The coordinate `X 0` does not lie in `gluedTwoPointsSubalgebra k`. -/
theorem X_zero_notMem_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    (X 0 : MvPolynomial (Fin 2) k) ∉ gluedTwoPointsSubalgebra k := by simp

private noncomputable def gluedU (k : Type u) [Field k] : gluedTwoPointsSubalgebra k :=
  ⟨X 0 * (X 0 - 1), by simp⟩

private noncomputable def gluedV (k : Type u) [Field k] : gluedTwoPointsSubalgebra k :=
  ⟨X 0 ^ 2 * (X 0 - 1), by simp⟩

private noncomputable def gluedY (k : Type u) [Field k] : gluedTwoPointsSubalgebra k :=
  ⟨X 1, by simp⟩

private noncomputable def gluedXY (k : Type u) [Field k] : gluedTwoPointsSubalgebra k :=
  ⟨X 0 * X 1, by simp⟩

/-- The isolated singular maximal ideal `m₀ = {f ∈ R | f(0, 0) = f(1, 0) = 0}` of
`gluedTwoPointsSubalgebra k`. -/
noncomputable def gluedOriginIdeal (k : Type u) [Field k] : Ideal (gluedTwoPointsSubalgebra k) :=
  RingHom.ker ((eval ![0, 0]).comp (gluedTwoPointsSubalgebra k).val.toRingHom)

/-- Membership characterization for `gluedOriginIdeal`. -/
@[simp]
theorem mem_gluedOriginIdeal_iff {k : Type u} [Field k] {f : gluedTwoPointsSubalgebra k} :
    f ∈ gluedOriginIdeal k ↔ eval ![0, 0] f.1 = 0 := Iff.rfl

/-- Multiplying any polynomial `g ∈ k[x, y]` by an element of `gluedOriginIdeal k` lands in
`gluedTwoPointsSubalgebra k`. -/
theorem mul_mem_gluedTwoPointsSubalgebra_of_mem_gluedOriginIdeal {k : Type u} [Field k]
    {s : gluedTwoPointsSubalgebra k} (hs : s ∈ gluedOriginIdeal k)
    (g : MvPolynomial (Fin 2) k) :
    s.1 * g ∈ gluedTwoPointsSubalgebra k := by
  have hs0 : eval ![0, 0] s.1 = 0 := mem_gluedOriginIdeal_iff.mp hs
  have hs1 : eval ![1, 0] s.1 = 0 := s.2.symm.trans hs0
  rw [mem_gluedTwoPointsSubalgebra_iff, map_mul, map_mul, hs0, hs1, zero_mul, zero_mul]

/-- The ideal `gluedOriginIdeal k` is maximal, with residue field `k`. -/
instance isMaximal_gluedOriginIdeal (k : Type u) [Field k] : (gluedOriginIdeal k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k _ c, by simp⟩

private noncomputable abbrev gluedGensSubalgebra (k : Type u) [Field k] :
    Subalgebra k (MvPolynomial (Fin 2) k) :=
  Algebra.adjoin k ({X 0 * (X 0 - 1), X 0 ^ 2 * (X 0 - 1), X 1, X 0 * X 1} :
    Set (MvPolynomial (Fin 2) k))

private lemma mem_adjoin_gluedGens_pow_mul_Y (k : Type u) [Field k] :
    ∀ n : ℕ, (X 0 ^ n * X 1 : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k := by
  intro n
  have hu : (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k :=
    Algebra.subset_adjoin (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simpa using (Algebra.subset_adjoin (by simp) :
      (X 1 : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k)
  | one => simpa using (Algebra.subset_adjoin (by simp) :
      (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k)
  | more n ih0 ih1 =>
    rw [show (X 0 ^ (n + 2) * X 1 : MvPolynomial (Fin 2) k) =
        (X 0 * (X 0 - 1)) * (X 0 ^ n * X 1) + X 0 ^ (n + 1) * X 1 by ring]
    exact (gluedGensSubalgebra k).add_mem ((gluedGensSubalgebra k).mul_mem hu ih0) ih1

private lemma mem_adjoin_gluedGens_pow_mul_sub_one (k : Type u) [Field k] :
    ∀ n : ℕ, (X 0 ^ (n + 1) * (X 0 - 1) : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k := by
  intro n
  have hu : (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k :=
    Algebra.subset_adjoin (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simpa using hu
  | one => simpa using (Algebra.subset_adjoin (by simp) :
      (X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k)
  | more n ih0 ih1 =>
    rw [show (X 0 ^ (n + 3) * (X 0 - 1) : MvPolynomial (Fin 2) k) =
        (X 0 * (X 0 - 1)) * (X 0 ^ (n + 1) * (X 0 - 1)) + X 0 ^ (n + 2) * (X 0 - 1) by ring]
    exact (gluedGensSubalgebra k).add_mem ((gluedGensSubalgebra k).mul_mem hu ih0) ih1

private lemma mem_adjoin_gluedGens_pow_sub_X_zero (k : Type u) [Field k] :
    ∀ n : ℕ, (X 0 ^ (n + 1) - X 0 : MvPolynomial (Fin 2) k) ∈ gluedGensSubalgebra k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (X 0 ^ (n + 2) - X 0 : MvPolynomial (Fin 2) k) =
        X 0 ^ (n + 1) * (X 0 - 1) + (X 0 ^ (n + 1) - X 0) by ring]
    exact (gluedGensSubalgebra k).add_mem (mem_adjoin_gluedGens_pow_mul_sub_one k n) ih

private lemma exists_sub_C_mul_X_zero_mem_adjoin (k : Type u) [Field k]
    (f : MvPolynomial (Fin 2) k) :
    f - C (eval ![1, 0] f - eval ![0, 0] f) * X 0 ∈ gluedGensSubalgebra k := by
  set A := gluedGensSubalgebra k
  have hAle : A ≤ gluedTwoPointsSubalgebra k :=
    Algebra.adjoin_le fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;> simp
  suffices ∃ c : k, f - C c * X 0 ∈ A by
    obtain ⟨c, hc⟩ := this
    have hmem : eval ![0, 0] (f - C c * X 0) = eval ![1, 0] (f - C c * X 0) := hAle hc
    simp only [map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, mul_zero, sub_zero,
      mul_one] at hmem
    rwa [show eval ![1, 0] f - eval ![0, 0] f = c by linear_combination -hmem]
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have hmon : monomial d a = C a * (X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    rw [hmon]
    rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1
    · rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
      · exact ⟨0, by simpa [hd0, hd1] using A.algebraMap_mem a⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
        refine ⟨a, ?_⟩
        have heq : C a * (X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1) - C a * X 0 =
            C a * (X 0 ^ (m + 1) - X 0) := by rw [hd1, hm]; simp [mul_sub]
        rw [heq]
        exact A.mul_mem (A.algebraMap_mem a) (mem_adjoin_gluedGens_pow_sub_X_zero k m)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd1.ne'
      refine ⟨0, ?_⟩
      have hy : (X 1 : MvPolynomial (Fin 2) k) ∈ A := Algebra.subset_adjoin (by simp)
      have heq : C a * (X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1) - C 0 * X 0 =
          C a * ((X 0 ^ d 0 * X 1) * X 1 ^ m) := by
        rw [hm, pow_succ', MvPolynomial.C.map_zero, zero_mul, sub_zero]; ring
      rw [heq]
      exact A.mul_mem (A.algebraMap_mem a)
        (A.mul_mem (mem_adjoin_gluedGens_pow_mul_Y k (d 0)) (A.pow_mem hy m))
  | add p q ihp ihq =>
    obtain ⟨cp, hcp⟩ := ihp; obtain ⟨cq, hcq⟩ := ihq
    refine ⟨cp + cq, ?_⟩
    rw [show p + q - C (cp + cq) * X 0 = (p - C cp * X 0) + (q - C cq * X 0) by rw [map_add]; ring]
    exact A.add_mem hcp hcq

/-- The glued-two-points subalgebra is generated over `k` by `x(x - 1)`, `x²(x - 1)`, `y`, `xy`,
and is therefore a finitely generated `k`-algebra. -/
instance algebra_finiteType_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    Algebra.FiniteType k (gluedTwoPointsSubalgebra k) := by
  classical
  refine ⟨⟨{gluedU k, gluedV k, gluedY k, gluedXY k}, eq_top_iff.mpr fun ⟨f, hf⟩ _ ↦ ?_⟩⟩
  have hfA := exists_sub_C_mul_X_zero_mem_adjoin k f
  rw [mem_gluedTwoPointsSubalgebra_iff.mp hf, sub_self, map_zero, zero_mul, sub_zero] at hfA
  have himg : (gluedTwoPointsSubalgebra k).val ''
      ({gluedU k, gluedV k, gluedY k, gluedXY k} : Set (gluedTwoPointsSubalgebra k)) =
      ({X 0 * (X 0 - 1), X 0 ^ 2 * (X 0 - 1), X 1, X 0 * X 1} :
        Set (MvPolynomial (Fin 2) k)) := by ext g; simp [gluedU, gluedV, gluedY, gluedXY]
  rw [gluedGensSubalgebra, ← himg, ← AlgHom.map_adjoin] at hfA
  obtain ⟨x, hx, hxf⟩ := hfA
  have hxeq : x = ⟨f, hf⟩ := Subtype.ext hxf
  rwa [← hxeq, Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]

/-- Because `gluedTwoPointsSubalgebra k` is a finitely generated `k`-algebra, it is Noetherian. -/
instance isNoetherianRing_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    IsNoetherianRing (gluedTwoPointsSubalgebra k) :=
  Algebra.FiniteType.isNoetherianRing k (gluedTwoPointsSubalgebra k)

/-- The polynomial ring `k[x, y]` is a finitely generated module over
`gluedTwoPointsSubalgebra k`, spanned by `{1, X 0}`. -/
instance module_finite_mvPolynomial_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    Module.Finite (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k) := by
  classical
  refine Module.Finite.of_fg_top ⟨{1, X 0}, ?_⟩
  rw [eq_top_iff]
  intro f _
  set c : k := eval ![1, 0] f - eval ![0, 0] f
  have hsub : f - C c * X 0 ∈ gluedTwoPointsSubalgebra k := by
    rw [mem_gluedTwoPointsSubalgebra_iff]; simp [c]
  have hdecomp : f = (⟨f - C c * X 0, hsub⟩ : gluedTwoPointsSubalgebra k) • (1 : MvPolynomial _ k) +
      (⟨C c, by simp⟩ : gluedTwoPointsSubalgebra k) • X 0 := by
    change f = (f - C c * X 0) * 1 + C c * X 0; ring
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma X_one_ne_zero (k : Type u) [Field k] : (X 1 : MvPolynomial (Fin 2) k) ≠ 0 :=
  fun h ↦ by have hev := congrArg (eval ![0, 1]) h; simp at hev

/-- The glued-two-points subalgebra is not integrally closed: the fraction `(x y) / y` satisfies
`t² - t - x(x - 1) = 0` over `R` yet equals `x ∉ R`. -/
theorem not_isIntegrallyClosed_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    ¬ IsIntegrallyClosed (gluedTwoPointsSubalgebra k) := by
  intro hic
  let R := gluedTwoPointsSubalgebra k
  let K := FractionRing R
  have hy0 : gluedY k ≠ 0 := fun h ↦ X_one_ne_zero k (congrArg Subtype.val h)
  have hynzd : gluedY k ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hy0
  set z : K := IsLocalization.mk' K (gluedXY k) ⟨gluedY k, hynzd⟩
  have hrel : gluedXY k ^ 2 - gluedY k * gluedXY k - gluedU k * gluedY k ^ 2 = 0 := by
    apply Subtype.ext
    change (X 0 * X 1 : MvPolynomial (Fin 2) k) ^ 2 - X 1 * (X 0 * X 1) -
      (X 0 * (X 0 - 1)) * X 1 ^ 2 = 0; ring
  have hz_eq : algebraMap R K (gluedY k) * z = algebraMap R K (gluedXY k) :=
    IsLocalization.mk'_spec' K (gluedXY k) ⟨gluedY k, hynzd⟩
  have hpoly : z ^ 2 - z - algebraMap R K (gluedU k) = 0 := by
    have hmul : algebraMap R K (gluedY k) ^ 2 * (z ^ 2 - z - algebraMap R K (gluedU k)) = 0 := by
      have h1 : algebraMap R K (gluedY k) ^ 2 * (z ^ 2 - z - algebraMap R K (gluedU k)) =
          (algebraMap R K (gluedY k) * z) ^ 2 -
            algebraMap R K (gluedY k) * (algebraMap R K (gluedY k) * z) -
            algebraMap R K (gluedU k) * algebraMap R K (gluedY k) ^ 2 := by ring
      rw [h1, hz_eq, ← map_pow, ← map_mul, ← map_pow, ← map_mul, ← map_sub, ← map_sub, hrel,
        map_zero]
    have hyK : algebraMap R K (gluedY k) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hy0
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hyK)
  have hint : IsIntegral R z := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (gluedU k)), ?_, ?_⟩
    · refine (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree ?_)
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
    · simpa [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_add_eq_sub_sub] using hpoly
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp hic hint
  have hry : r * gluedY k = gluedXY k :=
    IsFractionRing.injective R K (by rw [map_mul, hr, mul_comm, hz_eq])
  exact X_zero_notMem_gluedTwoPointsSubalgebra k
    (mul_right_cancel₀ (X_one_ne_zero k) (congrArg Subtype.val hry) ▸ r.2)

/-- Every prime ideal `p ≠ gluedOriginIdeal k` misses some element of `gluedOriginIdeal k`. -/
theorem exists_mem_gluedOriginIdeal_notMem {k : Type u} [Field k]
    {p : Ideal (gluedTwoPointsSubalgebra k)} [p.IsPrime] (hp : p ≠ gluedOriginIdeal k) :
    ∃ s ∈ gluedOriginIdeal k, s ∉ p :=
  IsConcreteLE.not_le_iff_exists.mp fun hle ↦
    hp (((isMaximal_gluedOriginIdeal k).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm)

/-- Away from `gluedOriginIdeal k`, the inclusion `R ↪ k[x, y]` localizes to a bijection. -/
theorem bijective_localizedMap_inclusion_of_ne_gluedOriginIdeal (k : Type u) [Field k]
    (p : Ideal (gluedTwoPointsSubalgebra k)) [p.IsPrime] (hp : p ≠ gluedOriginIdeal k) :
    Function.Bijective (LocalizedModule.map p.primeCompl
      (Algebra.linearMap (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k))) := by
  refine ⟨LocalizedModule.map_injective p.primeCompl _ Subtype.val_injective, fun x ↦ ?_⟩
  obtain ⟨s, hs0, hsp⟩ := exists_mem_gluedOriginIdeal_notMem hp
  induction x using LocalizedModule.induction_on with
  | h g t =>
    refine ⟨LocalizedModule.mk ⟨s.1 * g,
      mul_mem_gluedTwoPointsSubalgebra_of_mem_gluedOriginIdeal hs0 g⟩ (⟨s, hsp⟩ * t), ?_⟩
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, Algebra.linearMap_apply,
      Subalgebra.algebraMap_eq, Algebra.smul_def]
    change t.1 * (s.1 * g) = (s.1 * t.1) * g; ring

private lemma two_le_height_of_chain {A : Type u} [CommRing A] [IsDomain A]
    {q m : Ideal A} [q.IsPrime] [m.IsPrime] (h1 : (⊥ : Ideal A) < q) (h2 : q < m) :
    (2 : ℕ∞) ≤ m.height := by
  let s : LTSeries (PrimeSpectrum A) :=
    { length := 2
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, ‹_›⟩, ⟨m, ‹_›⟩]
      step := fun i ↦ by fin_cases i <;> assumption }
  have hht := Order.length_le_height (p := s) (x := ⟨m, ‹_›⟩) le_rfl
  rw [← PrimeSpectrum.height_eq_orderHeight] at hht
  simpa [s] using hht

private lemma eval_zero_of_aeval_X_zero (k : Type u) [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : aeval ![Polynomial.X, (0 : Polynomial k)] f = 0) :
    eval ![0, 0] f = 0 := by
  have hcomp : (Polynomial.aeval (0 : k)).comp (aeval ![Polynomial.X, (0 : Polynomial k)]) =
      aeval ![0, (0 : k)] := MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
  have hev := AlgHom.congr_fun hcomp f
  simpa [AlgHom.comp_apply, hf] using hev.symm

/-- The isolated singular maximal ideal `gluedOriginIdeal k` has height at least `2`. -/
theorem two_le_height_gluedOriginIdeal (k : Type u) [Field k] :
    (2 : ℕ∞) ≤ (gluedOriginIdeal k).height := by
  set φ : gluedTwoPointsSubalgebra k →+* Polynomial k :=
    (aeval ![Polynomial.X, 0]).toRingHom.comp (gluedTwoPointsSubalgebra k).val.toRingHom
  set q : Ideal (gluedTwoPointsSubalgebra k) := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime φ
  have hbot_lt_q : (⊥ : Ideal (gluedTwoPointsSubalgebra k)) < q := lt_of_le_of_ne bot_le fun h ↦ by
    have hyq : gluedY k ∈ q := by
      change aeval ![Polynomial.X, 0] (X 1 : MvPolynomial (Fin 2) k) = 0; simp
    rw [← h, Ideal.mem_bot] at hyq; exact X_one_ne_zero k (congrArg Subtype.val hyq)
  have hq_lt_m : q < gluedOriginIdeal k :=
    lt_of_le_of_ne (fun f hf ↦ eval_zero_of_aeval_X_zero k (RingHom.mem_ker.mp hf)) fun h ↦ by
      have hum : gluedU k ∈ gluedOriginIdeal k := by simp [gluedU]
      rw [← h] at hum
      have hu0 : (Polynomial.X * (Polynomial.X - 1) : Polynomial k) = 0 := by
        simpa [q, φ, gluedU] using RingHom.mem_ker.mp hum
      rcases mul_eq_zero.mp hu0 with hX | hX1
      · exact Polynomial.X_ne_zero hX
      · have hev := congrArg (Polynomial.eval 0) hX1; simp at hev
  exact two_le_height_of_chain hbot_lt_q hq_lt_m

private noncomputable def localizationEquivOfAlgebra {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (hinj : Function.Injective (algebraMap R S)) (p : Ideal R) [p.IsPrime]
    (hsurj : ∃ s : R, s ∉ p ∧ ∀ f : S, ∃ r : R, algebraMap R S r = algebraMap R S s * f) :
    Localization.AtPrime p ≃+* Localization (Algebra.algebraMapSubmonoid S p.primeCompl) := by
  let T := Algebra.algebraMapSubmonoid S p.primeCompl
  have hle : p.primeCompl ≤ T.comap (algebraMap R S) := fun r hr ↦ ⟨r, hr, rfl⟩
  let φ : Localization.AtPrime p →+* Localization T :=
    IsLocalization.map (Localization T) (algebraMap R S) hle
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    induction x using Localization.induction_on with | H a =>
    induction y using Localization.induction_on with | H b =>
    rcases a with ⟨r₁, s₁⟩; rcases b with ⟨r₂, s₂⟩
    rw [Localization.mk_eq_mk', IsLocalization.map_mk', IsLocalization.map_mk',
      IsLocalization.mk'_eq_iff_eq] at hxy
    obtain ⟨⟨_, c, hc, rfl⟩, heq⟩ := (IsLocalization.eq_iff_exists T (Localization T)).mp hxy
    have heqR : (⟨c, hc⟩ : p.primeCompl) * (s₂ * r₁) = (⟨c, hc⟩ : p.primeCompl) * (s₁ * r₂) :=
      hinj (by simpa only [map_mul] using heq)
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨⟨c, hc⟩, heqR⟩)
  · obtain ⟨s, hsp, hsf⟩ := hsurj
    intro z
    induction z using Localization.induction_on with | H g =>
    rcases g with ⟨f, t'⟩
    obtain ⟨t, ht, ht'⟩ := t'.2
    obtain ⟨r, hr⟩ := hsf f
    refine ⟨IsLocalization.mk' (Localization.AtPrime p) r (⟨s, hsp⟩ * ⟨t, ht⟩), ?_⟩
    rw [Localization.mk_eq_mk', IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq]
    refine (IsLocalization.eq_iff_exists T (Localization T)).mpr ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, map_mul, hr, ht']
    ring

/-- At every prime `p ≠ gluedOriginIdeal k`, the local ring `R_p` is regular. -/
theorem isRegularLocalRing_localization_atPrime_of_ne_gluedOriginIdeal (k : Type u) [Field k]
    (p : Ideal (gluedTwoPointsSubalgebra k)) [p.IsPrime] (hp : p ≠ gluedOriginIdeal k) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨s, hs0, hsp⟩ := exists_mem_gluedOriginIdeal_notMem hp
  let T := Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) k) p.primeCompl
  let e : Localization.AtPrime p ≃+* Localization T :=
    localizationEquivOfAlgebra (S := MvPolynomial (Fin 2) k) Subtype.val_injective p
      ⟨s, hsp, fun f ↦ ⟨⟨s.1 * f, mul_mem_gluedTwoPointsSubalgebra_of_mem_gluedOriginIdeal hs0 f⟩,
        rfl⟩⟩
  have : Nontrivial (Localization T) := e.injective.nontrivial
  have : IsLocalRing (Localization T) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have : IsRegularRing (MvPolynomial (Fin 2) k) := MvPolynomial.isRegularRing_of_isRegularRing k
  have : IsRegularRing (Localization T) := TauCeti.IsRegularRing.isRegularRing_localization T
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (Localization T)
  exact IsRegularLocalRing.of_ringEquiv e.symm

/-- At every prime `p ≠ gluedOriginIdeal k`, the local ring `R_p` is integrally closed. -/
theorem isIntegrallyClosed_localization_atPrime_of_ne_gluedOriginIdeal (k : Type u) [Field k]
    (p : Ideal (gluedTwoPointsSubalgebra k)) [p.IsPrime] (hp : p ≠ gluedOriginIdeal k) :
    IsIntegrallyClosed (Localization.AtPrime p) := by
  have := isRegularLocalRing_localization_atPrime_of_ne_gluedOriginIdeal k p hp
  have : IsRegularRing (Localization.AtPrime p) := TauCeti.isRegularRing_of_isRegularLocalRing
  exact TauCeti.IsRegularRing.isIntegrallyClosed _

/-- The glued-two-points subalgebra satisfies Serre's regularity condition `(R_1)`. -/
theorem satisfiesSerreR_one_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    Ring.SatisfiesSerreR 1 (gluedTwoPointsSubalgebra k) :=
  Ring.satisfiesSerreR_iff.mpr fun p _ hp ↦
    isRegularLocalRing_localization_atPrime_of_ne_gluedOriginIdeal k p fun heq ↦
      absurd ((two_le_height_gluedOriginIdeal k).trans (heq ▸ hp)) (by decide)

private lemma isWeaklyRegular_gluedU_gluedY (k : Type u) [Field k] :
    IsWeaklyRegular (MvPolynomial (Fin 2) k) [gluedU k, gluedY k] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · intro f g hfg
    change (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) k) * f = (X 0 * (X 0 - 1)) * g at hfg
    have hu0 : (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) k) ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp h with h0 | h1
      · have hev := congrArg (eval ![1, 0]) h0; simp at hev
      · have hev := congrArg (eval ![0, 0]) h1; simp at hev
    exact mul_left_cancel₀ hu0 hfg
  · rw [TauCeti.isSMulRegular_quotSMulTop_iff]
    intro g c hc
    change (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) k) * c = X 1 * g at hc
    let e : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 1) k) :=
      (renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv k 1)
    have heX1 : e (X 1) = Polynomial.X := by simp [e, finSuccEquiv_X_zero]
    have heX0 : e (X 0) = Polynomial.C (X 0) := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
      exact finSuccEquiv_X_succ (j := 0)
    have heU : e (X 0 * (X 0 - 1)) = Polynomial.C (X 0 * (X 0 - 1)) := by
      rw [map_mul, map_sub, map_one, heX0, ← map_one Polynomial.C, ← map_sub, ← map_mul]
    have hec : Polynomial.C (X 0 * (X 0 - 1)) * e c = Polynomial.X * e g := by
      rw [← heU, ← heX1, ← map_mul, ← map_mul, hc]
    have heg : e g = Polynomial.C (X 0 * (X 0 - 1)) * (e c).divX := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_divX, ← Polynomial.coeff_C_mul, hec,
        Polynomial.coeff_X_mul]
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨e.symm (e c).divX, trivial, ?_⟩
    apply e.injective
    change e ((X 0 * (X 0 - 1)) * e.symm (e c).divX) = e g
    rw [map_mul, heU, e.apply_symm_apply, heg]

private lemma two_le_depth_localizedModule_of_isWeaklyRegular {R M : Type u} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (p : Ideal R)
    [p.IsPrime] {a b : R} (hreg : IsWeaklyRegular M [a, b]) (ha : a ∈ p) (hb : b ∈ p) :
    (2 : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  have : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
  have hreg' := hreg.of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M)
  rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
  refine le_sSup ⟨_, hreg', fun r hr ↦ ?_, by simp⟩
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨x, rfl | rfl, rfl⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr ha
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr hb

/-- The polynomial ring `k[x, y]` satisfies ambient `(S_2)` over `gluedTwoPointsSubalgebra k`. -/
theorem satisfiesAmbientSerreS_two_mvPolynomial_over_gluedTwoPointsSubalgebra (k : Type u)
    [Field k] :
    Module.SatisfiesAmbientSerreS 2 (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k) := by
  intro p _
  by_cases hp : p = gluedOriginIdeal k
  · subst hp
    refine (min_le_left _ _).trans (WithBot.coe_le_coe.mpr ?_)
    exact two_le_depth_localizedModule_of_isWeaklyRegular (gluedOriginIdeal k)
      (isWeaklyRegular_gluedU_gluedY k) (by simp [gluedU]) (by simp [gluedY])
  · have hbij := bijective_localizedMap_inclusion_of_ne_gluedOriginIdeal k p hp
    have := isRegularLocalRing_localization_atPrime_of_ne_gluedOriginIdeal k p hp
    let e₁ := LinearEquiv.ofBijective
      (LocalizedModule.map p.primeCompl
        (Algebra.linearMap (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k))) hbij
    let e₂ : Localization.AtPrime p ≃ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl (MvPolynomial (Fin 2) k) :=
      (LocalizedModule.equivLocalization p.primeCompl).symm.trans e₁
    rw [← depth_eq_of_linearEquiv e₂]
    exact (min_le_right _ _).trans TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim.ge

private lemma linearEquiv_subalgebra_apply_eq_mul {K S : Type u} [Field K] [CommRing S]
    [IsDomain S] [Algebra K S] (R : Subalgebra K S) (e : S ≃ₗ[R] R)
    {y : R} (hy0 : (y : S) ≠ 0) (hy : ∀ g : S, (y : S) * g ∈ R) (g : S) :
    (e g : S) = g * (e 1 : S) := by
  let yg : R := ⟨(y : S) * g, hy g⟩
  have hsmul : y • g = yg • (1 : S) := by
    change (y : S) * g = ((y : S) * g) * 1
    exact (mul_one _).symm
  have heqR : y • e g = yg • e 1 := by rw [← e.map_smul, hsmul, e.map_smul]
  have heq : (y : S) * (e g : S) = ((y : S) * g) * (e 1 : S) := congrArg Subtype.val heqR
  rw [mul_assoc] at heq
  exact mul_left_cancel₀ hy0 heq

/-- There is no global `R`-linear isomorphism `k[x, y] ≃ₗ[R] R` over
`R = gluedTwoPointsSubalgebra k`. -/
theorem isEmpty_linearEquiv_mvPolynomial_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    IsEmpty (MvPolynomial (Fin 2) k ≃ₗ[gluedTwoPointsSubalgebra k] gluedTwoPointsSubalgebra k) := by
  refine ⟨fun e ↦ ?_⟩
  have hmul : ∀ g : MvPolynomial (Fin 2) k, (e g : MvPolynomial (Fin 2) k) = g * (e 1).1 :=
    linearEquiv_subalgebra_apply_eq_mul (gluedTwoPointsSubalgebra k) e (y := gluedY k)
      (X_one_ne_zero k)
      (mul_mem_gluedTwoPointsSubalgebra_of_mem_gluedOriginIdeal (by simp [gluedY]))
  have ha10 : eval ![1, 0] (e 1).1 = 0 := by
    have hX0a : X 0 * (e 1).1 ∈ gluedTwoPointsSubalgebra k := hmul (X 0) ▸ (e (X 0)).2
    simpa using (mem_gluedTwoPointsSubalgebra_iff.mp hX0a).symm
  have hunit : (e.symm 1) * (e 1).1 = 1 := by
    have h1 := hmul (e.symm 1); rw [e.apply_symm_apply] at h1; exact h1.symm
  have hcontra := congrArg (eval ![1, 0]) hunit
  simp [ha10] at hcontra

/-- The open regular locus `U = Spec R \ {m₀}` of `Spec (gluedTwoPointsSubalgebra k)`. -/
noncomputable def gluedRegularOpen (k : Type u) [Field k] :
    Opens (PrimeSpectrum.Top (gluedTwoPointsSubalgebra k)) :=
  ⟨{⟨gluedOriginIdeal k, (isMaximal_gluedOriginIdeal k).isPrime⟩}ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (isMaximal_gluedOriginIdeal k)).isOpen_compl⟩

/-- Membership characterization for `gluedRegularOpen`. -/
@[simp]
theorem mem_gluedRegularOpen_iff {k : Type u} [Field k]
    {p : PrimeSpectrum (gluedTwoPointsSubalgebra k)} :
    p ∈ gluedRegularOpen k ↔ p.asIdeal ≠ gluedOriginIdeal k := by
  change p ≠ ⟨gluedOriginIdeal k, _⟩ ↔ p.asIdeal ≠ gluedOriginIdeal k
  exact ⟨fun h heq ↦ h (PrimeSpectrum.ext heq), fun h heq ↦ h (congrArg PrimeSpectrum.asIdeal heq)⟩

/-- Every prime of height `< 2` lies in `gluedRegularOpen k`. -/
theorem mem_gluedRegularOpen_of_height_lt_two (k : Type u) [Field k]
    {p : PrimeSpectrum (gluedTwoPointsSubalgebra k)}
    (hp : p.asIdeal.height < 2) : p ∈ gluedRegularOpen k := by
  rw [mem_gluedRegularOpen_iff]
  rintro heq; rw [heq] at hp
  exact not_le.mpr hp (two_le_height_gluedOriginIdeal k)

/-- Over `U = Spec R \ {m₀}`, the canonical map `k[x, y] → k[x, y]~(U)` is bijective. -/
theorem bijective_toOpenₗ_mvPolynomial_gluedRegularOpen (k : Type u) [Field k] :
    Function.Bijective (toOpenₗ (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k)
      (gluedRegularOpen k)) :=
  PaperLib.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_satisfiesAmbientSerreS_two
    (satisfiesAmbientSerreS_two_mvPolynomial_over_gluedTwoPointsSubalgebra k)
    (gluedRegularOpen k) fun _ hp ↦ mem_gluedRegularOpen_of_height_lt_two k hp

/-- Stalkwise bijection and local denominator clearing induce an `R`-linear equivalence of
sections on an open subset `U ⊆ Spec R`. -/
noncomputable def sectionsEquivOfLocallyBijective {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ι : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R))
    (hbij : ∀ x : U, Function.Bijective (LocalizedModule.map x.1.asIdeal.primeCompl ι))
    (hlift : ∀ (x₀ : U) (f : N), ∃ s : R, s ∉ x₀.1.asIdeal ∧ ∃ m : M, ι m = s • f) :
    (structureSheafInType R M).1.obj (op U) ≃ₗ[R] (structureSheafInType R N).1.obj (op U) := by
  let fwd : (structureSheafInType R M).1.obj (op U) →ₗ[R]
      (structureSheafInType R N).1.obj (op U) :=
    { toFun := fun s ↦ ⟨fun x ↦ LocalizedModule.map x.1.asIdeal.primeCompl ι (s.1 x), fun x₀ ↦ by
        obtain ⟨V, hx₀V, i, r, t, hV⟩ := s.2 x₀
        refine ⟨V, hx₀V, i, ι r, t, fun x ↦ ?_⟩
        obtain ⟨ht, hst⟩ := hV x
        dsimp only at hst ⊢
        exact ⟨ht, by rw [hst, LocalizedModule.map_mk]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun r s ↦ Subtype.ext (funext fun x ↦ by
        dsimp only [RingHom.id_apply]
        exact (LocalizedModule.map x.1.asIdeal.primeCompl ι).map_smul_of_tower r (s.1 x)) }
  refine LinearEquiv.ofBijective fwd ⟨fun s₁ s₂ h ↦ Subtype.ext (funext fun x ↦
    (hbij x).1 (congrArg (fun t ↦ t.1 x) h)), fun t ↦ ?_⟩
  choose g hg using fun x : U ↦ (hbij x).2 (t.1 x)
  refine ⟨⟨g, fun x₀ ↦ ?_⟩, Subtype.ext (funext hg)⟩
  obtain ⟨V, hx₀V, i, f, a, hV⟩ := t.2 x₀
  obtain ⟨s, hsx₀, m, hm⟩ := hlift x₀ f
  refine ⟨V ⊓ PrimeSpectrum.basicOpen s, ⟨hx₀V, hsx₀⟩, homOfLE inf_le_left ≫ i, m, s * a,
    fun x ↦ ?_⟩
  have ⟨hxV, hxs⟩ := Opens.mem_inf.mp x.2
  obtain ⟨ha, htx⟩ := hV ⟨x.1, hxV⟩
  dsimp only at htx
  refine ⟨x.1.isPrime.mul_notMem hxs ha, ?_⟩
  apply (hbij ((homOfLE inf_le_left ≫ i) x)).1
  rw [hg ((homOfLE inf_le_left ≫ i) x), LocalizedModule.map_mk]
  refine htx.trans (LocalizedModule.mk_eq.mpr ⟨1, ?_⟩)
  simp only [one_smul, Submonoid.smul_def, hm, mul_smul, smul_comm s a]

/-- Over `U = Spec R \ {m₀}`, the sections of `R~` and `k[x, y]~` are isomorphic as `R`-modules
via the stalkwise localization of the inclusion `R ↪ k[x, y]`. -/
noncomputable def gluedRegularOpenSectionsEquiv (k : Type u) [Field k] :
    (structureSheafInType (gluedTwoPointsSubalgebra k) (gluedTwoPointsSubalgebra k)).1.obj
        (op (gluedRegularOpen k)) ≃ₗ[gluedTwoPointsSubalgebra k]
      (structureSheafInType (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k)).1.obj
        (op (gluedRegularOpen k)) :=
  sectionsEquivOfLocallyBijective
    (Algebra.linearMap (gluedTwoPointsSubalgebra k) (MvPolynomial (Fin 2) k)) (gluedRegularOpen k)
    (fun x ↦ bijective_localizedMap_inclusion_of_ne_gluedOriginIdeal k x.1.asIdeal
      (mem_gluedRegularOpen_iff.mp x.2))
    (fun x₀ f ↦ by
      obtain ⟨s, hs0, hsx₀⟩ := exists_mem_gluedOriginIdeal_notMem (mem_gluedRegularOpen_iff.mp x₀.2)
      exact ⟨s, hsx₀, ⟨s.1 * f, mul_mem_gluedTwoPointsSubalgebra_of_mem_gluedOriginIdeal hs0 f⟩,
        rfl⟩)

/-- Over `U = Spec R \ {m₀}`, the canonical restriction map `R → 𝒪_R(U)` is not bijective. -/
theorem not_bijective_toOpenₗ_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    ¬ Function.Bijective (toOpenₗ (gluedTwoPointsSubalgebra k) (gluedTwoPointsSubalgebra k)
      (gluedRegularOpen k)) := fun hbij ↦
  not_isIntegrallyClosed_gluedTwoPointsSubalgebra k <|
    isIntegrallyClosed_of_normal_of_toOpenₗ_bijective (gluedRegularOpen k)
      (fun p hp ↦ ⟨inferInstance, isIntegrallyClosed_localization_atPrime_of_ne_gluedOriginIdeal k
        p.asIdeal (mem_gluedRegularOpen_iff.mp hp)⟩) hbij

/-- Over `U = Spec R \ {m₀}`, the canonical restriction map `R → 𝒪_R(U)` is injective yet fails to
be surjective. -/
theorem not_surjective_toOpenₗ_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    ¬ Function.Surjective (toOpenₗ (gluedTwoPointsSubalgebra k) (gluedTwoPointsSubalgebra k)
      (gluedRegularOpen k)) := by
  intro hsurj
  apply not_bijective_toOpenₗ_gluedTwoPointsSubalgebra k
  refine ⟨?_, hsurj⟩
  have hyreg : IsSMulRegular (gluedTwoPointsSubalgebra k) (gluedY k) := fun a b hab ↦
    mul_left_cancel₀ (fun h ↦ X_one_ne_zero k (congrArg Subtype.val h)) hab
  have hDy : PrimeSpectrum.basicOpen (gluedY k) ≤ gluedRegularOpen k := fun p hp ↦ by
    rw [mem_gluedRegularOpen_iff]; rintro heq; exact hp (heq ▸ by simp [gluedY])
  exact TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_injective_of_isSMulRegular hyreg hDy

/-- The glued-two-points subalgebra fails ambient `(S_2)` over itself, witnessing that `(R_1)`
alone does not imply `(S_2)` or normality. -/
theorem not_satisfiesAmbientSerreS_two_gluedTwoPointsSubalgebra (k : Type u) [Field k] :
    ¬ Module.SatisfiesAmbientSerreS 2
        (gluedTwoPointsSubalgebra k) (gluedTwoPointsSubalgebra k) := fun hS2 ↦
  not_bijective_toOpenₗ_gluedTwoPointsSubalgebra k
    (PaperLib.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_satisfiesAmbientSerreS_two
      hS2 (gluedRegularOpen k) fun _ hp ↦ mem_gluedRegularOpen_of_height_lt_two k hp)

end GluedTwoPoints

section Witnesses

/-- **Concrete `[Nontrivial]` counterexample witness over `ℚ`**: `gluedTwoPointsSubalgebra ℚ` is a
nontrivial Noetherian `(R_1)` domain whose normalization `ℚ[x, y]` satisfies ambient `(S_2)` and
has isomorphic sections over `Spec R \ {m₀}`, yet `ℚ[x, y]` is not isomorphic to `R` as an
`R`-module and `R` fails `(S_2)`. -/
theorem gluedTwoPointsSubalgebra_rat_counterexample :
    Nontrivial (gluedTwoPointsSubalgebra ℚ) ∧
      Ring.SatisfiesSerreR 1 (gluedTwoPointsSubalgebra ℚ) ∧
      Module.SatisfiesAmbientSerreS 2 (gluedTwoPointsSubalgebra ℚ) (MvPolynomial (Fin 2) ℚ) ∧
      Nonempty ((structureSheafInType (gluedTwoPointsSubalgebra ℚ)
            (gluedTwoPointsSubalgebra ℚ)).1.obj (op (gluedRegularOpen ℚ)) ≃ₗ[
            gluedTwoPointsSubalgebra ℚ]
          (structureSheafInType (gluedTwoPointsSubalgebra ℚ)
            (MvPolynomial (Fin 2) ℚ)).1.obj (op (gluedRegularOpen ℚ))) ∧
      IsEmpty (MvPolynomial (Fin 2) ℚ ≃ₗ[gluedTwoPointsSubalgebra ℚ]
        gluedTwoPointsSubalgebra ℚ) ∧
      ¬ Module.SatisfiesAmbientSerreS 2 (gluedTwoPointsSubalgebra ℚ)
        (gluedTwoPointsSubalgebra ℚ) :=
  ⟨inferInstance, satisfiesSerreR_one_gluedTwoPointsSubalgebra ℚ,
    satisfiesAmbientSerreS_two_mvPolynomial_over_gluedTwoPointsSubalgebra ℚ,
    ⟨gluedRegularOpenSectionsEquiv ℚ⟩, isEmpty_linearEquiv_mvPolynomial_gluedTwoPointsSubalgebra ℚ,
    not_satisfiesAmbientSerreS_two_gluedTwoPointsSubalgebra ℚ⟩

/-- **Concrete `[Nontrivial]` positive witness over `ℚ`**: `ℚ[x, y]` is a nontrivial Noetherian
integrally closed domain satisfying ambient `(S_2)` over itself, and its global-section restriction
to the punctured plane `Spec ℚ[x, y] \ {(x, y)}` is bijective. -/
private theorem mvPolynomial_rat_hartogs_witness :
    Nontrivial (MvPolynomial (Fin 2) ℚ) ∧
      Module.SatisfiesAmbientSerreS 2 (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) ∧
      Function.Bijective (toOpenₗ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)
        ⟨{⟨RingHom.ker (eval ![0, 0]),
            (RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩).isPrime⟩}ᶜ,
          ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
            (RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩)).isOpen_compl⟩) := by
  have : IsRegularRing (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isRegularRing_of_isRegularRing ℚ
  have : IsIntegrallyClosed (MvPolynomial (Fin 2) ℚ) := TauCeti.IsRegularRing.isIntegrallyClosed _
  refine ⟨(inferInstance : Nontrivial (MvPolynomial (Fin 2) ℚ)),
    Module.satisfiesAmbientSerreS_two_of_isIntegrallyClosed, ?_⟩
  set m : Ideal (MvPolynomial (Fin 2) ℚ) := RingHom.ker (eval ![0, 0])
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩
  set q : Ideal (MvPolynomial (Fin 2) ℚ) := RingHom.ker (aeval ![Polynomial.X, (0 : Polynomial ℚ)])
  have : q.IsPrime := RingHom.ker_isPrime _
  have hbot_lt_q : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) < q := lt_of_le_of_ne bot_le fun h ↦
    X_one_ne_zero ℚ (Ideal.mem_bot.mp (h ▸ (by simp [q] : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ q)))
  have hq_lt_m : q < m :=
    lt_of_le_of_ne (fun f hf ↦ eval_zero_of_aeval_X_zero ℚ (RingHom.mem_ker.mp hf)) fun h ↦ by
      have hX0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ q := h ▸ (by simp [m])
      exact (Polynomial.X_ne_zero (R := ℚ)) (by simpa [q] using RingHom.mem_ker.mp hX0)
  have hm2 : (2 : ℕ∞) ≤ m.height := two_le_height_of_chain hbot_lt_q hq_lt_m
  refine PaperLib.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_satisfiesAmbientSerreS_two
    Module.satisfiesAmbientSerreS_two_of_isIntegrallyClosed _ fun p hp heq ↦ ?_
  have hp' : p.asIdeal = m := congrArg PrimeSpectrum.asIdeal heq
  rw [hp'] at hp; exact not_le.mpr hp hm2

end Witnesses

end SerreCondition

end PaperLib
