module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Geometric Points, Intrinsic Nullstellensatz, Zariski Density, and Range Dichotomy

For a `k`-algebra `A` and a target `k`-algebra `K`, the type `A →ₐ[k] K` of `K`-valued points
supports an intrinsic Galois connection between ideals of `A` and subsets of `A →ₐ[k] K` via
`PaperLib.AlgHom.zeroLocus` and `PaperLib.AlgHom.vanishingIdeal`. When `K` is an integral domain,
taking kernels defines a natural spectral map
`PaperLib.AlgHom.toPrimeSpectrum : (A →ₐ[k] K) → PrimeSpectrum A`.

When `k` is a field, `A` is of finite type over `k`, and `K` is an algebraically closed extension
of `k`, we establish:
1. The **intrinsic strong Nullstellensatz** (`PaperLib.AlgHom.vanishingIdeal_zeroLocus_eq_radical`),
   radical comparison equivalences, **unit and ideal-span reflection** without reducedness
   (`PaperLib.AlgHom.isUnit_iff_forall_apply_ne_zero`,
   `PaperLib.AlgHom.span_eq_top_iff_forall_exists_apply_ne_zero`),
   and the **nontriviality equivalence** (`PaperLib.AlgHom.nonempty_iff_nontrivial`).
2. **Zariski density** of `K`-valued points in `PrimeSpectrum A`
   (`PaperLib.AlgHom.denseRange_toPrimeSpectrum`)
   for arbitrary finite-type `k`-algebras (reduced or not), together with **morphism kernel and
   injectivity criteria** and **Yoneda point-determination** of morphisms into reduced finite-type
   algebras (`PaperLib.AlgHom.ext_of_forall_comp_eq`), complemented by a localization sharpness
   witness.
3. The **Chevalley constructible evaluation-range dichotomy and integrality criterion**:
   for every `a : A`, if `a` is not integral over `k`, the evaluation range
   `Set.range (fun f : A →ₐ[k] K ↦ f a)` contains the principal open `{c : K | aeval c g ≠ 0}` of a
   nonzero polynomial `g : Polynomial k` and hence has finite complement; consequently, the
   evaluation range is finite if and only if `a` is integral over `k`
   (`PaperLib.AlgHom.finite_range_eval_iff_isIntegral`), and is always either finite or cofinite in
   `K` (`PaperLib.AlgHom.finite_or_compl_finite_range_eval`). A non-algebraically-closed sharpness
   witness on `AdjoinRoot (X ^ 2 + 1 : Polynomial ℚ)` shows that `[IsAlgClosed k]` cannot be omitted
   when descending from integrality to scalar constancy.

## Main definitions

* `PaperLib.AlgHom.zeroLocus`: the set of `K`-valued `k`-algebra homomorphisms annihilating an ideal
  `I`.
* `PaperLib.AlgHom.vanishingIdeal`: the ideal of elements of `A` vanishing on a set of `K`-points.
* `PaperLib.AlgHom.toPrimeSpectrum`: the spectral map sending `f : A →ₐ[k] K` to `ker f` in
  `PrimeSpectrum A`.

## Main results

* `PaperLib.AlgHom.gc_zeroLocus_vanishingIdeal`: the antitone Galois connection between
  `PaperLib.AlgHom.zeroLocus` and `PaperLib.AlgHom.vanishingIdeal`.
* `PaperLib.AlgHom.vanishingIdeal_zeroLocus_eq_radical`: intrinsic strong Nullstellensatz.
* `PaperLib.AlgHom.zeroLocus_eq_empty_iff`: `PaperLib.AlgHom.zeroLocus k K I = ∅ ↔ I = ⊤`.
* `PaperLib.AlgHom.isUnit_iff_forall_apply_ne_zero`: an element of a finite-type `k`-algebra is a
  unit iff it is nonvanishing at every `K`-point.
* `PaperLib.AlgHom.span_eq_top_iff_forall_exists_apply_ne_zero`: `Ideal.span S = ⊤` iff `S` has no
  common `K`-point zero.
* `PaperLib.AlgHom.nonempty_iff_nontrivial`, `PaperLib.AlgHom.isEmpty_iff_subsingleton`:
  `Nonempty (A →ₐ[k] K) ↔ Nontrivial A` and `IsEmpty (A →ₐ[k] K) ↔ Subsingleton A`.
* `PaperLib.AlgHom.denseRange_toPrimeSpectrum`: `K`-valued points are Zariski dense in
  `PrimeSpectrum A`.
* `PaperLib.AlgHom.ker_le_nilradical_iff_forall_comp_apply_eq_zero`: nil-kernel criterion via
  `K`-points.
* `PaperLib.AlgHom.injective_iff_forall_ne_zero_exists_comp_apply_ne_zero`: injectivity criterion
  out of a reduced `k`-algebra via `K`-points.
* `PaperLib.AlgHom.ext_of_forall_comp_eq`: morphisms into a reduced finite-type `k`-algebra are
  determined by composition with `K`-points.
* `PaperLib.AlgHom.injective_comp_not_surjective_localizationAway_X`: localization sharpness witness
  showing injective precomposition on `K`-points does not imply surjectivity of a finite-type
  algebra map.
* `PaperLib.Polynomial.injective_aeval_of_not_isIntegral`: `aeval a` is injective over a field when
  `a` is not integral.
* `PaperLib.AlgHom.exists_ne_zero_setOf_aeval_ne_zero_subset_range_of_not_isIntegral`: non-integral
  elements attain all values in a nonempty principal open subset of `K`.
* `PaperLib.AlgHom.finite_range_eval_iff_isIntegral`: the `K`-point evaluation range of `a : A` is
  finite iff `a` is integral over `k`.
* `PaperLib.AlgHom.finite_or_compl_finite_range_eval`: the `K`-point evaluation range of `a : A` is
  either finite or cofinite in `K`.
* `PaperLib.AlgHom.forall_apply_eq_algebraMap_iff`: scalar constancy criterion on reduced
  finite-type `k`-algebras.
* `PaperLib.AlgHom.finite_range_eval_adjoinRoot_X_sq_add_one_not_mem_range_algebraMap`: sharpness
  witness on `AdjoinRoot (X ^ 2 + 1 : Polynomial ℚ)` showing finite `ℚ`-bar evaluation range does
  not imply scalar constancy when the base field is not algebraically closed.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995 (DOI: `10.1007/978-1-4612-5350-1`).
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.
-/

public section

namespace PaperLib

namespace Polynomial

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- Over a field `k`, polynomial evaluation `Polynomial.aeval a : Polynomial k →ₐ[k] A` is injective
whenever `a : A` is not integral over `k`. -/
theorem injective_aeval_of_not_isIntegral {a : A} (ha : ¬ IsIntegral k a) :
    Function.Injective (Polynomial.aeval a : Polynomial k →ₐ[k] A) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hp0
  exact ha ⟨p * Polynomial.C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hp0, by
    rw [← Polynomial.aeval_def, map_mul, hp, zero_mul]⟩

end Field

end Polynomial

namespace AlgHom

/-! ### Intrinsic Zero Locus, Vanishing Ideal, and Spectral Point Map -/

section GaloisConnection

variable {k A K : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

section SemiringTarget

variable [Semiring K] [Algebra k K]

variable (k K) in
/-- The intrinsic zero locus of an ideal `I : Ideal A` in the set of `K`-valued `k`-algebra points
`A →ₐ[k] K`, consisting of those homomorphisms vanishing on every element of `I`. -/
def zeroLocus (I : Ideal A) : Set (A →ₐ[k] K) :=
  { f | ∀ x ∈ I, f x = 0 }

/-- Explicit definitional unfolding of `AlgHom.zeroLocus`. -/
theorem zeroLocus_def (I : Ideal A) :
    AlgHom.zeroLocus k K I = { f : A →ₐ[k] K | ∀ x ∈ I, f x = 0 } := by
  rfl

/-- A homomorphism `f : A →ₐ[k] K` lies in `AlgHom.zeroLocus k K I` if and only if `f x = 0` for
every `x ∈ I`. -/
@[grind =]
theorem mem_zeroLocus_iff {I : Ideal A} {f : A →ₐ[k] K} :
    f ∈ AlgHom.zeroLocus k K I ↔ ∀ x ∈ I, f x = 0 :=
  Iff.rfl

/-- A homomorphism `f : A →ₐ[k] K` lies in `AlgHom.zeroLocus k K I` if and only if `I ≤ ker f`. -/
theorem mem_zeroLocus_iff_le_ker {I : Ideal A} {f : A →ₐ[k] K} :
    f ∈ AlgHom.zeroLocus k K I ↔ I ≤ RingHom.ker f := by
  simp [mem_zeroLocus_iff, IsConcreteLE.le_iff]

/-- The zero locus of the zero ideal `⊥ : Ideal A` is all of `Set.univ`. -/
@[simp]
theorem zeroLocus_bot : AlgHom.zeroLocus k K (⊥ : Ideal A) = Set.univ := by
  ext f
  simp [mem_zeroLocus_iff]

/-- When `K` is nontrivial, the zero locus of `⊤ : Ideal A` is empty. -/
@[simp]
theorem zeroLocus_top [Nontrivial K] : AlgHom.zeroLocus k K (⊤ : Ideal A) = ∅ := by
  ext f
  simp only [mem_zeroLocus_iff, Submodule.mem_top, forall_true_left, Set.mem_empty_iff_false,
    iff_false]
  intro h
  exact one_ne_zero (map_one f ▸ h 1)

/-- `AlgHom.zeroLocus k K` is antitone with respect to ideal inclusion. -/
theorem zeroLocus_antitone : Antitone (AlgHom.zeroLocus (A := A) k K) :=
  fun _ _ hIJ _ hf x hx ↦ hf x (hIJ hx)

/-- The intrinsic vanishing ideal of a set `Z` of `K`-valued `k`-algebra points `A →ₐ[k] K`,
consisting of all elements of `A` annihilated by every `f ∈ Z`. -/
def vanishingIdeal (Z : Set (A →ₐ[k] K)) : Ideal A where
  carrier := { x : A | ∀ f ∈ Z, f x = 0 }
  add_mem' {a b} ha hb f hf := by rw [map_add, ha f hf, hb f hf, add_zero]
  zero_mem' f _ := map_zero f
  smul_mem' c {x} hx f hf := by rw [smul_eq_mul, map_mul, hx f hf, mul_zero]

/-- Explicit definitional unfolding of the carrier of `AlgHom.vanishingIdeal`. -/
theorem vanishingIdeal_def (Z : Set (A →ₐ[k] K)) :
    (AlgHom.vanishingIdeal Z : Set A) = { x : A | ∀ f ∈ Z, f x = 0 } := by
  rfl

/-- An element `x : A` lies in `AlgHom.vanishingIdeal Z` if and only if `f x = 0` for every
`f ∈ Z`. -/
@[grind =]
theorem mem_vanishingIdeal_iff {Z : Set (A →ₐ[k] K)} {x : A} :
    x ∈ AlgHom.vanishingIdeal Z ↔ ∀ f ∈ Z, f x = 0 :=
  Iff.rfl

/-- A set of `K`-points `Z` lies in `AlgHom.zeroLocus k K I` if and only if `I` is contained in
`AlgHom.vanishingIdeal Z`. -/
theorem le_zeroLocus_iff_le_vanishingIdeal {I : Ideal A} {Z : Set (A →ₐ[k] K)} :
    Z ⊆ AlgHom.zeroLocus k K I ↔ I ≤ AlgHom.vanishingIdeal Z :=
  ⟨fun h _ hx _ hg ↦ h hg _ hx, fun h _ hg _ hx ↦ h hx _ hg⟩

/-- `AlgHom.zeroLocus k K` and `AlgHom.vanishingIdeal` form an antitone Galois connection between
ideals of `A` and subsets of `A →ₐ[k] K`. -/
theorem gc_zeroLocus_vanishingIdeal :
    GaloisConnection
      (OrderDual.toDual ∘ AlgHom.zeroLocus (A := A) k K)
      (AlgHom.vanishingIdeal ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_zeroLocus_iff_le_vanishingIdeal

/-- `AlgHom.zeroLocus k K` sends the join `I ⊔ J` of ideals to the intersection of their zero
loci. -/
@[simp]
theorem zeroLocus_sup (I J : Ideal A) :
    AlgHom.zeroLocus k K (I ⊔ J) = AlgHom.zeroLocus k K I ∩ AlgHom.zeroLocus k K J :=
  (gc_zeroLocus_vanishingIdeal (k := k) (A := A) (K := K)).l_sup

/-- `AlgHom.zeroLocus k K` sends a supremum of ideals to the intersection of their zero loci. -/
theorem zeroLocus_sSup (S : Set (Ideal A)) :
    AlgHom.zeroLocus k K (sSup S) = ⋂ I ∈ S, AlgHom.zeroLocus k K I :=
  (gc_zeroLocus_vanishingIdeal (k := k) (A := A) (K := K)).l_sSup

/-- The zero locus of `Ideal.span s` is the set of `K`-points vanishing on every element of `s`. -/
@[grind =]
theorem zeroLocus_span (s : Set A) :
    AlgHom.zeroLocus k K (Ideal.span s) = { f : A →ₐ[k] K | ∀ x ∈ s, f x = 0 } := by
  ext f
  rw [mem_zeroLocus_iff_le_ker, Ideal.span_le]
  simp [Set.subset_def]

/-- The vanishing ideal of the empty set of `K`-points is `⊤`. -/
@[simp]
theorem vanishingIdeal_empty :
    AlgHom.vanishingIdeal (∅ : Set (A →ₐ[k] K)) = ⊤ :=
  (gc_zeroLocus_vanishingIdeal (k := k) (A := A) (K := K)).u_top

/-- `AlgHom.vanishingIdeal` is antitone with respect to inclusion of point sets. -/
theorem vanishingIdeal_antitone :
    Antitone (AlgHom.vanishingIdeal (k := k) (A := A) (K := K)) :=
  fun _ _ hZ _ hx f hf ↦ hx f (hZ hf)

/-- The vanishing ideal of a union `Z₁ ∪ Z₂` of `K`-point sets is the infimum of their vanishing
ideals. -/
@[simp]
theorem vanishingIdeal_union (Z₁ Z₂ : Set (A →ₐ[k] K)) :
    AlgHom.vanishingIdeal (Z₁ ∪ Z₂) = AlgHom.vanishingIdeal Z₁ ⊓ AlgHom.vanishingIdeal Z₂ :=
  (gc_zeroLocus_vanishingIdeal (k := k) (A := A) (K := K)).u_inf

/-- The vanishing ideal of a singleton point `{f}` is `RingHom.ker f.toRingHom`. -/
@[simp]
theorem vanishingIdeal_singleton (f : A →ₐ[k] K) :
    AlgHom.vanishingIdeal ({f} : Set (A →ₐ[k] K)) = RingHom.ker f.toRingHom := by
  ext x
  simp [mem_vanishingIdeal_iff]

end SemiringTarget

section NoZeroDivisorsTarget

variable [Semiring K] [NoZeroDivisors K] [Algebra k K]

/-- Over a zero-divisor-free target `K`, the zero locus of `I.radical` equals that of `I`. -/
@[simp]
theorem zeroLocus_radical (I : Ideal A) :
    AlgHom.zeroLocus k K I.radical = AlgHom.zeroLocus k K I := by
  refine Set.Subset.antisymm (zeroLocus_antitone Ideal.le_radical) fun f hf x hx ↦ ?_
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  exact eq_zero_of_pow_eq_zero (map_pow f x n ▸ hf _ hn)

end NoZeroDivisorsTarget

section ReducedTarget

variable [Semiring K] [IsReduced K] [Algebra k K]

/-- When `K` is reduced, `AlgHom.vanishingIdeal Z` is a radical ideal for every `Z`. -/
theorem vanishingIdeal_isRadical (Z : Set (A →ₐ[k] K)) :
    (AlgHom.vanishingIdeal Z).IsRadical := by
  intro x ⟨n, hn⟩
  rw [mem_vanishingIdeal_iff] at hn ⊢
  intro f hf
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn f hf]⟩

end ReducedTarget

section SpectralMap

variable [Semiring K] [Nontrivial K] [NoZeroDivisors K] [Algebra k K]

/-- The spectral map sending a `K`-valued `k`-algebra homomorphism `f : A →ₐ[k] K` into a
nontrivial zero-divisor-free `k`-algebra `K` to its prime kernel in `PrimeSpectrum A`. -/
def toPrimeSpectrum (f : A →ₐ[k] K) : PrimeSpectrum A :=
  ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩

/-- Explicit definitional unfolding of `AlgHom.toPrimeSpectrum`. -/
theorem toPrimeSpectrum_def (f : A →ₐ[k] K) :
    AlgHom.toPrimeSpectrum f = ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩ := by
  rfl

/-- The prime ideal underlying `AlgHom.toPrimeSpectrum f` is `RingHom.ker f.toRingHom`. -/
@[simp, grind =]
theorem asIdeal_toPrimeSpectrum (f : A →ₐ[k] K) :
    (AlgHom.toPrimeSpectrum f).asIdeal = RingHom.ker f.toRingHom := by
  rfl

/-- An element `x : A` lies in the prime ideal `(AlgHom.toPrimeSpectrum f).asIdeal` if and only if
`f x = 0`. -/
@[grind =]
theorem mem_asIdeal_toPrimeSpectrum_iff (f : A →ₐ[k] K) (x : A) :
    x ∈ (AlgHom.toPrimeSpectrum f).asIdeal ↔ f x = 0 :=
  RingHom.mem_ker

/-- The prime point `AlgHom.toPrimeSpectrum f` lies in `PrimeSpectrum.basicOpen x` if and only if
`f x ≠ 0`. -/
theorem toPrimeSpectrum_mem_basicOpen_iff (f : A →ₐ[k] K) (x : A) :
    AlgHom.toPrimeSpectrum f ∈ PrimeSpectrum.basicOpen x ↔ f x ≠ 0 := by
  simp [PrimeSpectrum.mem_basicOpen]

/-- The preimage of `PrimeSpectrum.zeroLocus (I : Set A)` under `AlgHom.toPrimeSpectrum` is
`AlgHom.zeroLocus k K I`. -/
@[simp]
theorem preimage_zeroLocus_toPrimeSpectrum (I : Ideal A) :
    (AlgHom.toPrimeSpectrum (k := k) (K := K)) ⁻¹' PrimeSpectrum.zeroLocus (I : Set A) =
      AlgHom.zeroLocus k K I := by
  ext f
  simp [mem_zeroLocus_iff, PrimeSpectrum.mem_zeroLocus, Set.subset_def]

end SpectralMap

end GaloisConnection

/-! ### Intrinsic Strong Nullstellensatz, Unit Reflection, and Nontriviality -/

section Nullstellensatz

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Intrinsic strong Nullstellensatz**: for any ideal `I` of a finite-type `k`-algebra `A` and
any algebraically closed extension `K` of `k`, the vanishing ideal of the `K`-point zero locus of
`I` equals `I.radical`. -/
@[simp]
theorem vanishingIdeal_zeroLocus_eq_radical (I : Ideal A) :
    AlgHom.vanishingIdeal (AlgHom.zeroLocus k K I) = I.radical := by
  ext x
  rw [mem_vanishingIdeal_iff,
    TauCeti.mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := K)]
  simp_rw [mem_zeroLocus_iff_le_ker (k := k) (K := K)]

/-- The vanishing ideal of all `K`-valued points of a finite-type `k`-algebra `A` is
`nilradical A`. -/
@[simp]
theorem vanishingIdeal_univ :
    AlgHom.vanishingIdeal (Set.univ : Set (A →ₐ[k] K)) = nilradical A := by
  rw [← zeroLocus_bot (k := k) (A := A) (K := K), vanishingIdeal_zeroLocus_eq_radical, nilradical,
    Ideal.zero_eq_bot]

/-- When `A` is reduced, the vanishing ideal of all `K`-valued points of `A` is `⊥`. -/
theorem vanishingIdeal_univ_of_isReduced [IsReduced A] :
    AlgHom.vanishingIdeal (Set.univ : Set (A →ₐ[k] K)) = ⊥ := by
  rw [vanishingIdeal_univ, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- Radical inclusion `I.radical ≤ J.radical` holds if and only if the `K`-point zero locus of `J`
is contained in that of `I`. -/
theorem radical_le_radical_iff_zeroLocus_subset (I J : Ideal A) :
    I.radical ≤ J.radical ↔ AlgHom.zeroLocus k K J ⊆ AlgHom.zeroLocus k K I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← zeroLocus_radical (k := k) (K := K) I, ← zeroLocus_radical (k := k) (K := K) J]
    exact zeroLocus_antitone h
  · rw [← vanishingIdeal_zeroLocus_eq_radical (k := k) (K := K) I,
      ← vanishingIdeal_zeroLocus_eq_radical (k := k) (K := K) J]
    exact vanishingIdeal_antitone h

/-- Two ideals of a finite-type `k`-algebra have the same radical if and only if they cut out the
same `K`-point zero locus. -/
theorem radical_eq_radical_iff_zeroLocus_eq (I J : Ideal A) :
    I.radical = J.radical ↔ AlgHom.zeroLocus k K I = AlgHom.zeroLocus k K J := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff,
    radical_le_radical_iff_zeroLocus_subset (k := k) (K := K),
    radical_le_radical_iff_zeroLocus_subset (k := k) (K := K), and_comm]

/-- **Intrinsic weak Nullstellensatz**: the `K`-point zero locus of an ideal `I` of a finite-type
`k`-algebra is empty if and only if `I = ⊤`. -/
@[simp]
theorem zeroLocus_eq_empty_iff (I : Ideal A) :
    AlgHom.zeroLocus k K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zeroLocus_top⟩
  rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (k := k) (K := K), h,
    vanishingIdeal_empty]

/-- **Unit reflection by geometric points**: an element `a` of a finite-type `k`-algebra (with no
reducedness hypothesis) is a unit if and only if `f a ≠ 0` for every `f : A →ₐ[k] K`. -/
theorem isUnit_iff_forall_apply_ne_zero (a : A) :
    IsUnit a ↔ ∀ f : A →ₐ[k] K, f a ≠ 0 := by
  rw [← Ideal.span_singleton_eq_top, ← zeroLocus_eq_empty_iff (k := k) (K := K), zeroLocus_span]
  simp [Set.eq_empty_iff_forall_notMem]

/-- **Span reflection by geometric points**: a subset `S` of a finite-type `k`-algebra generates
the unit ideal if and only if the elements of `S` have no common zero in `A →ₐ[k] K`. -/
theorem span_eq_top_iff_forall_exists_apply_ne_zero (S : Set A) :
    Ideal.span S = ⊤ ↔ ∀ f : A →ₐ[k] K, ∃ s ∈ S, f s ≠ 0 := by
  rw [← zeroLocus_eq_empty_iff (k := k) (K := K), zeroLocus_span]
  simp [Set.eq_empty_iff_forall_notMem]

/-- A finite-type `k`-algebra `A` admits a `K`-valued point if and only if `A` is nontrivial. -/
theorem nonempty_iff_nontrivial :
    Nonempty (A →ₐ[k] K) ↔ Nontrivial A := by
  have hbot : Nontrivial A ↔ (⊥ : Ideal A) ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Submodule.mem_bot]
    exact ⟨fun _ ↦ one_ne_zero, fun h ↦ ⟨⟨1, 0, h⟩⟩⟩
  rw [hbot, ← not_iff_not, not_not, not_nonempty_iff, ← Set.univ_eq_empty_iff,
    ← zeroLocus_bot (k := k) (A := A) (K := K), zeroLocus_eq_empty_iff]

/-- A finite-type `k`-algebra `A` has no `K`-valued points if and only if `A` is a subsingleton. -/
theorem isEmpty_iff_subsingleton :
    IsEmpty (A →ₐ[k] K) ↔ Subsingleton A := by
  rw [← not_nonempty_iff, nonempty_iff_nontrivial, not_nontrivial_iff_subsingleton]

end Nullstellensatz

/-! ### Zariski Density of Geometric Points and Morphism Determination -/

section ZariskiDensityAndMorphisms

section Density

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Zariski density of geometric points**: for every finite-type `k`-algebra `A` (reduced or not)
and every algebraically closed extension `K` of `k`, the spectral image of `A →ₐ[k] K` is dense in
`PrimeSpectrum A`. -/
theorem denseRange_toPrimeSpectrum :
    DenseRange (AlgHom.toPrimeSpectrum : (A →ₐ[k] K) → PrimeSpectrum A) := by
  rw [DenseRange, PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  have hx : ¬ IsNilpotent x := by
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    intro hbot
    change p ∈ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum A)) at hp
    rw [hbot] at hp
    exact hp
  obtain ⟨f, hf⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := K) hx
  exact ⟨AlgHom.toPrimeSpectrum f, (toPrimeSpectrum_mem_basicOpen_iff f x).mpr hf, f, rfl⟩

end Density

section KernelAndInjectivity

variable {k R B K : Type*} [Field k] [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- For an arbitrary commutative `k`-algebra `R` (not necessarily of finite type) and a finite-type
commutative `k`-algebra `B`, a `k`-algebra homomorphism `φ : R →ₐ[k] B` has kernel contained in
`nilradical R` if and only if every `r : R` annihilated by all `q ∘ φ` (`q : B →ₐ[k] K`) is
nilpotent. -/
theorem ker_le_nilradical_iff_forall_comp_apply_eq_zero (φ : R →ₐ[k] B) :
    RingHom.ker φ ≤ nilradical R ↔
      ∀ r : R, (∀ q : B →ₐ[k] K, q (φ r) = 0) → IsNilpotent r := by
  simp_rw [TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K)]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ mem_nilradical.mpr (h r ?_)⟩
  · obtain ⟨n, hn⟩ := hr
    have hrn : r ^ n ∈ nilradical R := h (RingHom.mem_ker.mpr (by rw [map_pow, hn]))
    obtain ⟨m, hm⟩ := mem_nilradical.mp hrn
    exact ⟨n * m, by rwa [pow_mul]⟩
  · rw [RingHom.mem_ker] at hr
    exact hr ▸ IsNilpotent.zero

/-- When `R` is reduced (not necessarily of finite type) and `B` is of finite type over `k`, a
morphism `φ : R →ₐ[k] B` is injective if and only if every nonzero element of `R` is detected by
some `K`-point of `B`. -/
theorem injective_iff_forall_ne_zero_exists_comp_apply_ne_zero [IsReduced R] (φ : R →ₐ[k] B) :
    Function.Injective φ ↔ ∀ r : R, r ≠ 0 → ∃ q : B →ₐ[k] K, q (φ r) ≠ 0 := by
  have hker : Function.Injective φ ↔ RingHom.ker φ ≤ nilradical R := by
    rw [RingHom.injective_iff_ker_eq_bot, nilradical_eq_zero, Ideal.zero_eq_bot, le_bot_iff]
  rw [hker, ker_le_nilradical_iff_forall_comp_apply_eq_zero (K := K)]
  refine ⟨fun h r hr ↦ by_contra fun hq ↦ hr ?_, fun h r hr ↦ by_contra fun hn ↦ ?_⟩
  · push Not at hq
    exact (h r hq).eq_zero
  · have hr0 : r ≠ 0 := fun h0 ↦ hn (h0 ▸ IsNilpotent.zero)
    obtain ⟨q, hq⟩ := h r hr0
    exact hq (hr q)

end KernelAndInjectivity

section YonedaDetermination

variable {k R B K : Type*} [Field k] [Semiring R] [Algebra k R]
  [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Yoneda point-determination of morphisms**: two `k`-algebra homomorphisms `φ ψ : R →ₐ[k] B`
from an arbitrary `k`-algebra `R` into a reduced finite-type `k`-algebra `B` are equal whenever
`q.comp φ = q.comp ψ` for every `q : B →ₐ[k] K`. -/
theorem ext_of_forall_comp_eq {φ ψ : R →ₐ[k] B}
    (h : ∀ q : B →ₐ[k] K, q.comp φ = q.comp ψ) : φ = ψ := by
  ext r
  exact TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := K) fun q ↦
    DFunLike.congr_fun (h q) r

/-- Two `k`-algebra homomorphisms `φ ψ : R →ₐ[k] B` into a reduced finite-type `k`-algebra `B`
agree after composition with every `q : B →ₐ[k] K` if and only if `φ = ψ`. -/
theorem forall_comp_eq_iff {φ ψ : R →ₐ[k] B} :
    (∀ q : B →ₐ[k] K, q.comp φ = q.comp ψ) ↔ φ = ψ :=
  ⟨ext_of_forall_comp_eq, fun h _ ↦ h ▸ rfl⟩

/-- Postcomposition with `K`-valued points is injective on `R →ₐ[k] B` when `B` is reduced and of
finite type over `k`. -/
theorem postcomp_points_injective :
    Function.Injective (fun (φ : R →ₐ[k] B) (q : B →ₐ[k] K) ↦ q.comp φ) :=
  fun _ _ h ↦ ext_of_forall_comp_eq (congrFun h)

end YonedaDetermination

section LocalizationSharpness

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- **Sharpness witness for precomposition on geometric points**: for the open immersion
`Polynomial k →ₐ[k] Localization.Away Polynomial.X`, the space of `K`-points of the target is
nonempty and precomposition on `K`-points is injective, yet the algebra homomorphism itself is not
surjective. -/
theorem injective_comp_not_surjective_localizationAway_X :
    let ι := IsScalarTower.toAlgHom k (Polynomial k)
      (Localization.Away (Polynomial.X : Polynomial k))
    Nonempty (Localization.Away (Polynomial.X : Polynomial k) →ₐ[k] K) ∧
      Function.Injective (fun q : Localization.Away (Polynomial.X : Polynomial k) →ₐ[k] K ↦
        q.comp ι) ∧
      ¬ Function.Surjective ι := by
  intro ι
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial k)
      (f := Polynomial.aeval (1 : K)) ?_⟩
    simp
  · intro q₁ q₂ h
    exact AlgHom.toRingHom_injective <|
      IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k)) <|
        RingHom.ext fun p ↦ DFunLike.congr_fun h p
  · intro hsurj
    obtain ⟨p, hp⟩ := hsurj (IsLocalization.Away.invSelf (Polynomial.X : Polynomial k))
    have hmul : algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))
        (Polynomial.X * p) =
        algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) 1 := by
      have hp' : algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) p =
          IsLocalization.Away.invSelf (Polynomial.X : Polynomial k) := hp
      rw [map_mul, hp', IsLocalization.Away.mul_invSelf, map_one]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (Polynomial.X : Polynomial k) hmul
    have hXp : Polynomial.X * p = 1 :=
      mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero) (by simpa [mul_one] using hn)
    have h0 := congrArg (Polynomial.eval 0) hXp
    simp at h0

end LocalizationSharpness

end ZariskiDensityAndMorphisms

/-! ### Constructible Evaluation Range Dichotomy and Integrality Criterion -/

section EvaluationRange

section IntegralFiniteRange

variable {k A K : Type*} [CommRing k] [Ring A] [Algebra k A]
  [CommRing K] [IsDomain K] [Algebra k K]

/-- Over any commutative base ring `k` and domain `K`, an element `a : A` that is integral over `k`
attains only finitely many values across all `f : A →ₐ[k] K` (with no finite-type or algebraic
closure assumptions). -/
theorem finite_range_eval_of_isIntegral {a : A} (ha : IsIntegral k a) :
    (Set.range fun f : A →ₐ[k] K ↦ f a).Finite := by
  classical
  obtain ⟨p, hpmonic, hpeval⟩ := ha
  have hmap : p.map (algebraMap k K) ≠ 0 := (hpmonic.map (algebraMap k K)).ne_zero
  refine (p.map (algebraMap k K)).roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨f, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap, Polynomial.IsRoot.def,
    Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_def, hpeval, map_zero]

end IntegralFiniteRange

section ConstructibleDichotomy

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Principal-open evaluation range for non-integral elements**: if `a : A` is not integral over
`k`, there exists a nonzero polynomial `g : Polynomial k` such that every `c : K` with
`Polynomial.aeval c g ≠ 0` lies in `Set.range (fun f : A →ₐ[k] K ↦ f a)`. -/
theorem exists_ne_zero_setOf_aeval_ne_zero_subset_range_of_not_isIntegral
    {a : A} (ha : ¬ IsIntegral k a) :
    ∃ g : Polynomial k, g ≠ 0 ∧
      { c : K | Polynomial.aeval c g ≠ 0 } ⊆ Set.range (fun f : A →ₐ[k] K ↦ f a) := by
  set φ : Polynomial k →ₐ[k] A := Polynomial.aeval a
  have hinj : Function.Injective φ := Polynomial.injective_aeval_of_not_isIntegral ha
  have hft : φ.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k _) (g := φ.toRingHom)
      (φ.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  have hU := (PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior
      (RingHom.denseRange_comap_of_injective φ.toRingHom hinj)
  obtain ⟨P₀, hP₀⟩ := hU.nonempty
  obtain ⟨_, ⟨g, rfl⟩, hP₀g, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  refine ⟨g, fun hg0 ↦ hP₀g (by simp [hg0]), fun c hc ↦ ?_⟩
  let pc : Polynomial k →ₐ[k] K := Polynomial.aeval c
  have hcg : AlgHom.toPrimeSpectrum pc ∈ PrimeSpectrum.basicOpen g := by
    rwa [toPrimeSpectrum_mem_basicOpen_iff]
  obtain ⟨P, hP⟩ := interior_subset (hg hcg)
  obtain ⟨q, hq⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker φ hft pc P hP
  refine ⟨q, ?_⟩
  have hX := DFunLike.congr_fun hq Polynomial.X
  simpa [φ, pc] using hX

/-- If `a : A` is not integral over `k`, the complement of its `K`-point evaluation range in `K` is
finite. -/
theorem finite_compl_range_eval_of_not_isIntegral {a : A} (ha : ¬ IsIntegral k a) :
    (Set.range fun f : A →ₐ[k] K ↦ f a)ᶜ.Finite := by
  classical
  obtain ⟨g, hg0, hsub⟩ :=
    exists_ne_zero_setOf_aeval_ne_zero_subset_range_of_not_isIntegral (K := K) ha
  have hmap : g.map (algebraMap k K) ≠ 0 := Polynomial.map_ne_zero hg0
  refine (g.map (algebraMap k K)).roots.toFinset.finite_toSet.subset ?_
  intro c hc
  have hc0 : Polynomial.aeval c g = 0 := by
    by_contra hne
    exact hc (hsub hne)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap, Polynomial.IsRoot.def,
    Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hc0

/-- If `a : A` is not integral over `k`, its `K`-point evaluation range is infinite. -/
theorem infinite_range_eval_of_not_isIntegral {a : A} (ha : ¬ IsIntegral k a) :
    (Set.range fun f : A →ₐ[k] K ↦ f a).Infinite := by
  have hcompl := finite_compl_range_eval_of_not_isIntegral (K := K) ha
  intro hfin
  exact Set.infinite_univ (by simpa only [Set.union_compl_self] using hfin.union hcompl)

/-- **Geometric-point integrality criterion**: for any finite-type `k`-algebra `A` (with zero
reducedness, connectedness, or nontriviality hypotheses) and any algebraically closed extension `K`
of `k`, the `K`-point evaluation range of `a : A` is finite if and only if `a` is integral over
`k`. -/
theorem finite_range_eval_iff_isIntegral (a : A) :
    (Set.range fun f : A →ₐ[k] K ↦ f a).Finite ↔ IsIntegral k a :=
  ⟨fun hfin ↦ by_contra fun ha ↦ infinite_range_eval_of_not_isIntegral (K := K) ha hfin,
    finite_range_eval_of_isIntegral⟩

/-- **Constructible finite-or-cofinite evaluation-range dichotomy**: for every element `a` of a
finite-type `k`-algebra `A`, the set of values `Set.range (fun f : A →ₐ[k] K ↦ f a)` is either
finite or has finite complement in `K`. -/
theorem finite_or_compl_finite_range_eval (a : A) :
    (Set.range fun f : A →ₐ[k] K ↦ f a).Finite ∨
      (Set.range fun f : A →ₐ[k] K ↦ f a)ᶜ.Finite := by
  by_cases ha : IsIntegral k a
  · exact Or.inl (finite_range_eval_of_isIntegral ha)
  · exact Or.inr (finite_compl_range_eval_of_not_isIntegral ha)

/-- For a reduced finite-type `k`-algebra `A` and scalar `c : k`, an element `a : A` evaluates to
`algebraMap k K c` at every `K`-point if and only if `a = algebraMap k A c`. -/
theorem forall_apply_eq_algebraMap_iff [IsReduced A] (a : A) (c : k) :
    (∀ f : A →ₐ[k] K, f a = algebraMap k K c) ↔ a = algebraMap k A c := by
  refine ⟨fun h ↦ TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := K) fun f ↦ ?_,
    fun h f ↦ by rw [h, AlgHom.commutes]⟩
  rw [h f, AlgHom.commutes]

end ConstructibleDichotomy

section NonAlgClosedSharpness

/-- **Sharpness witness over a non-algebraically-closed base field**: the finite-type `ℚ`-algebra
`A = AdjoinRoot (X ^ 2 + 1 : Polynomial ℚ)` is a field (hence reduced with connected prime
spectrum), and its generator `AdjoinRoot.root (X ^ 2 + 1)` has nonempty finite evaluation range in
`AlgebraicClosure ℚ`, yet does not lie in `Set.range (algebraMap ℚ A)` — demonstrating that
`[IsAlgClosed k]` cannot be omitted when strengthening finite evaluation range from integrality to
scalar constancy. -/
theorem finite_range_eval_adjoinRoot_X_sq_add_one_not_mem_range_algebraMap :
    let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
    IsReduced (AdjoinRoot p) ∧
      ConnectedSpace (PrimeSpectrum (AdjoinRoot p)) ∧
      (Set.range fun f : AdjoinRoot p →ₐ[ℚ] AlgebraicClosure ℚ ↦ f (AdjoinRoot.root p)).Nonempty ∧
      (Set.range fun f : AdjoinRoot p →ₐ[ℚ] AlgebraicClosure ℚ ↦ f (AdjoinRoot.root p)).Finite ∧
      AdjoinRoot.root p ∉ Set.range (algebraMap ℚ (AdjoinRoot p)) := by
  intro p
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hirr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun q hroot ↦ ?_
    · rw [hdeg]
      decide
    · rw [Polynomial.IsRoot.def] at hroot
      simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hroot
      have hpos : (0 : ℚ) < q ^ 2 + 1 := by positivity
      exact hpos.ne' hroot
  let _ : Fact (Irreducible p) := ⟨hirr⟩
  have hmonic : p.Monic := by
    dsimp [p]
    monicity!
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨f⟩ :=
      (AlgHom.nonempty_iff_nontrivial (k := ℚ) (A := AdjoinRoot p)
        (K := AlgebraicClosure ℚ)).mpr inferInstance
    exact ⟨f (AdjoinRoot.root p), f, rfl⟩
  · exact finite_range_eval_of_isIntegral (AdjoinRoot.isIntegral_root' hmonic)
  · rintro ⟨q, hq⟩
    have hroot0 : (AdjoinRoot.root p) ^ 2 + 1 = 0 := by
      simpa [p] using AdjoinRoot.eval₂_root p
    rw [← hq, ← map_pow, ← map_one (algebraMap ℚ (AdjoinRoot p)), ← map_add] at hroot0
    have hq0 : q ^ 2 + 1 = 0 :=
      (RingHom.injective (algebraMap ℚ (AdjoinRoot p)))
        (hroot0.trans (map_zero (algebraMap ℚ (AdjoinRoot p))).symm)
    have hpos : (0 : ℚ) < q ^ 2 + 1 := by positivity
    exact hpos.ne' hq0

end NonAlgClosedSharpness

end EvaluationRange

end AlgHom

end PaperLib
