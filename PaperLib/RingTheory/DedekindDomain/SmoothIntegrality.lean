module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Smooth.Regular

/-!
# Smoothness over Perfect Fields and Power-Series Geometric Integrality

This module establishes two general commutative-algebraic and scheme-theoretic criteria over base
fields:
1. Over a perfect field $k$, a finitely generated commutative $k$-algebra $B$ is smooth over $k$
   (`Algebra.Smooth k B`) if and only if $B$ is a regular ring (`IsRegularRing B`). When $B$ is an
   integral domain of Krull dimension at most $1$, $B$ is a Dedekind domain if and only if $B$ is
   smooth over $k$; in particular, every finitely generated Dedekind domain over a perfect field is
   smooth.
2. For any commutative ring $k$ and commutative $k$-algebra $K$, the canonical $K$-algebra
   homomorphism `PowerSeries.tensorToPowerSeries`
   ($K \otimes_k k\llbracket X \rrbracket \to_K K\llbracket X \rrbracket$) is injective whenever $k$
   is a field, so any $k$-algebra $B$ embedding into $k\llbracket X \rrbracket$ remains an integral
   domain over every domain $k$-algebra $K$ and defines a geometrically integral affine scheme
   morphism $\mathrm{Spec}\, B \to \mathrm{Spec}\, k$.

## Main declarations

- `Algebra.smooth_iff_isRegularRing_of_perfectField`: equivalence between `Algebra.Smooth k B` and
  `IsRegularRing B` for finite-type commutative algebras over a perfect field $k$.
- `IsDedekindDomain.iff_smooth_of_perfectField`, `IsDedekindDomain.smooth_of_perfectField`:
  characterization and smoothness of finite-type Dedekind domains over perfect fields.
- `PowerSeries.tensorToPowerSeries`, `PowerSeries.tensorToPowerSeries_injective`: canonical
  coefficient-extension homomorphism
  $K \otimes_k k\llbracket X \rrbracket \to_K K\llbracket X \rrbracket$ and its injectivity over a
  field $k$.
- `PowerSeries.isDomain_tensorProduct_of_injective`,
  `AlgebraicGeometry.geometricallyIntegral_spec_of_injective_powerSeries`: domain preservation under
  base change and `AlgebraicGeometry.GeometricallyIntegral` for $\mathrm{Spec}\, B \to
  \mathrm{Spec}\, k$ whenever $B$ embeds into $k\llbracket X \rrbracket$.
-/

@[expose] public section

section PerfectFieldSmoothness

open Polynomial

/-- Over a perfect field $k$, a finitely generated commutative $k$-algebra $B$ is smooth over $k$
if and only if $B$ is a regular ring. -/
theorem Algebra.smooth_iff_isRegularRing_of_perfectField {k B : Type*} [Field k] [PerfectField k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] :
    Algebra.Smooth k B ↔ IsRegularRing B := by
  refine ⟨fun _ ↦ TauCeti.IsRegularRing.of_smooth (R := k), fun _ ↦ ?_⟩
  have hfp : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨(Algebra.smoothLocus_eq_univ_iff (R := k) (A := B)).mp
    (Set.eq_univ_iff_forall.mpr fun ⟨q, hqp⟩ ↦ ?_), hfp⟩
  have : Algebra.EssFiniteType k (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp k B (Localization.AtPrime q)
  exact TauCeti.formallySmooth_of_isRegularLocalRing (k := k) (S := Localization.AtPrime q)

/-- For a finitely generated commutative integral domain $B$ of Krull dimension at most $1$ over a
perfect field $k$, $B$ is a Dedekind domain if and only if $B$ is smooth over $k$. -/
theorem IsDedekindDomain.iff_smooth_of_perfectField {k B : Type*} [Field k] [PerfectField k]
    [CommRing B] [IsDomain B] [Ring.DimensionLEOne B] [Algebra k B] [Algebra.FiniteType k B] :
    IsDedekindDomain B ↔ Algebra.Smooth k B := by
  rw [Algebra.smooth_iff_isRegularRing_of_perfectField]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have : IsIntegrallyClosed B := inferInstance
  exact {}

/-- Every finitely generated commutative $k$-algebra $B$ over a perfect field $k$ that is a
Dedekind domain is smooth over $k$. -/
theorem IsDedekindDomain.smooth_of_perfectField {k B : Type*} [Field k] [PerfectField k]
    [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] :
    Algebra.Smooth k B :=
  IsDedekindDomain.iff_smooth_of_perfectField.mp ‹_›

/-- Positive witness: the polynomial ring $\mathbb{Q}[X]$ is smooth over $\mathbb{Q}$. -/
theorem Polynomial.smooth_rat : Algebra.Smooth ℚ (Polynomial ℚ) :=
  IsDedekindDomain.smooth_of_perfectField

/-- Non-vacuity witness: there exists a nontrivial finitely generated $\mathbb{Q}$-algebra that is
both a Dedekind domain and smooth over $\mathbb{Q}$. -/
theorem Algebra.exists_nontrivial_isDedekindDomain_smooth_rat :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra ℚ B)
      (_ : Algebra.FiniteType ℚ B), IsDedekindDomain B ∧ Algebra.Smooth ℚ B :=
  ⟨Polynomial ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Polynomial.smooth_rat⟩

private lemma nontrivial_quotient_span_X_sq_rat :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [ne_eq, Ideal.span_singleton_eq_top]
  exact Polynomial.not_isUnit_of_natDegree_pos _ (by simp)

/-- Negative witness: the dual-number quotient $\mathbb{Q}[X] / (X^2)$ is not a regular ring. -/
theorem Polynomial.not_isRegularRing_quotient_span_X_sq_rat :
    ¬ IsRegularRing (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) := by
  intro hreg
  let I : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
  let ε : Polynomial ℚ ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hε_sq : ε ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hdvd : (Polynomial.X : Polynomial ℚ) ^ 2 ∣ Polynomial.X :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero ε ⟨2, hε_sq⟩))
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  simp at hdeg

/-- Negative witness: $\mathbb{Q}[X] / (X^2)$ is a finitely generated $\mathbb{Q}$-algebra that is
not smooth over $\mathbb{Q}$. -/
theorem Polynomial.not_smooth_quotient_span_X_sq_rat :
    ¬ Algebra.Smooth ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
  mt Algebra.smooth_iff_isRegularRing_of_perfectField.mp
    Polynomial.not_isRegularRing_quotient_span_X_sq_rat

/-- Non-tautology witness: there exists a nontrivial finitely generated commutative
$\mathbb{Q}$-algebra that is neither regular nor smooth over $\mathbb{Q}$. -/
theorem Algebra.exists_nontrivial_finiteType_not_smooth_rat :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra ℚ B)
      (_ : Algebra.FiniteType ℚ B), ¬ IsRegularRing B ∧ ¬ Algebra.Smooth ℚ B :=
  ⟨Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2},
    inferInstance, nontrivial_quotient_span_X_sq_rat, inferInstance, inferInstance,
    Polynomial.not_isRegularRing_quotient_span_X_sq_rat,
    Polynomial.not_smooth_quotient_span_X_sq_rat⟩

end PerfectFieldSmoothness

section PowerSeriesIntegrality

open scoped PowerSeries TensorProduct
open CategoryTheory Limits

/-- Canonical $K$-algebra homomorphism
$K \otimes_k k\llbracket X \rrbracket \to_K K\llbracket X \rrbracket$ extending coefficients of
formal power series along $k \to K$. -/
noncomputable def PowerSeries.tensorToPowerSeries (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] :
    K ⊗[k] k⟦X⟧ →ₐ[K] K⟦X⟧ :=
  Algebra.TensorProduct.lift (Algebra.ofId K K⟦X⟧) (PowerSeries.mapAlgHom (Algebra.ofId k K))
    (fun _ _ ↦ Commute.all _ _)

/-- Explicit definition of `PowerSeries.tensorToPowerSeries` via `Algebra.TensorProduct.lift`. -/
theorem PowerSeries.tensorToPowerSeries_def (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] :
    PowerSeries.tensorToPowerSeries k K =
      Algebra.TensorProduct.lift (Algebra.ofId K K⟦X⟧)
        (PowerSeries.mapAlgHom (Algebra.ofId k K)) (fun _ _ ↦ Commute.all _ _) :=
  rfl

/-- `PowerSeries.tensorToPowerSeries` maps each pure tensor $c \otimes f$ to the product of the
constant series $C(c)$ and the coefficient-mapped series $f$ along $k \to K$. -/
@[simp, grind =]
theorem PowerSeries.tensorToPowerSeries_tmul (k K : Type*) [CommRing k] [CommRing K] [Algebra k K]
    (c : K) (f : k⟦X⟧) :
    PowerSeries.tensorToPowerSeries k K (c ⊗ₜ[k] f) =
      PowerSeries.C c * PowerSeries.map (algebraMap k K) f := by
  rw [PowerSeries.tensorToPowerSeries_def, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    PowerSeries.algebraMap_eq, PowerSeries.mapAlgHom_apply]
  rfl

/-- Composing `PowerSeries.tensorToPowerSeries` with the left $K$-algebra inclusion
$K \to_K K \otimes_k k\llbracket X \rrbracket$ yields the canonical $K$-algebra structure map
$K \to_K K\llbracket X \rrbracket$. -/
@[simp]
theorem PowerSeries.tensorToPowerSeries_comp_includeLeft (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] :
    (PowerSeries.tensorToPowerSeries k K).comp Algebra.TensorProduct.includeLeft =
      Algebra.ofId K K⟦X⟧ := by
  rw [PowerSeries.tensorToPowerSeries_def, Algebra.TensorProduct.lift_comp_includeLeft]

/-- Composing `PowerSeries.tensorToPowerSeries` (as a $k$-algebra homomorphism) with the right
inclusion $k\llbracket X \rrbracket \to_k K \otimes_k k\llbracket X \rrbracket$ yields coefficient
extension `PowerSeries.mapAlgHom (Algebra.ofId k K)`. -/
@[simp]
theorem PowerSeries.tensorToPowerSeries_comp_includeRight (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] :
    ((PowerSeries.tensorToPowerSeries k K).restrictScalars k).comp
      Algebra.TensorProduct.includeRight = PowerSeries.mapAlgHom (Algebra.ofId k K) := by
  rw [PowerSeries.tensorToPowerSeries_def, Algebra.TensorProduct.lift_comp_includeRight]

/-- `PowerSeries.tensorToPowerSeries` maps the left tensor inclusion $c \otimes 1$ (viewed as an
$S$-algebra homomorphism for any compatible scalar semiring $S$) of $c \in K$ to the constant power
series $C(c)$. -/
theorem PowerSeries.tensorToPowerSeries_includeLeft (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] {S : Type*} [CommSemiring S] [Algebra S K] [SMulCommClass k S K] (c : K) :
    PowerSeries.tensorToPowerSeries k K
      ((Algebra.TensorProduct.includeLeft : K →ₐ[S] K ⊗[k] k⟦X⟧) c) = PowerSeries.C c := by
  simp

/-- `PowerSeries.tensorToPowerSeries` maps `Algebra.TensorProduct.includeLeftRingHom c` ($c \otimes
1$) to the constant power series $C(c)$. -/
theorem PowerSeries.tensorToPowerSeries_includeLeftRingHom (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] (c : K) :
    PowerSeries.tensorToPowerSeries k K (Algebra.TensorProduct.includeLeftRingHom c) =
      PowerSeries.C c := by
  simp

/-- `PowerSeries.tensorToPowerSeries` maps the right tensor inclusion $1 \otimes f$ of
$f \in k\llbracket X \rrbracket$ to the coefficient-mapped series
`PowerSeries.map (algebraMap k K) f`. -/
theorem PowerSeries.tensorToPowerSeries_includeRight (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] (f : k⟦X⟧) :
    PowerSeries.tensorToPowerSeries k K (Algebra.TensorProduct.includeRight f) =
      PowerSeries.map (algebraMap k K) f := by
  simp

/-- Over any field $k$ and commutative $k$-algebra $K$, the canonical $K$-algebra homomorphism
`PowerSeries.tensorToPowerSeries`
($K \otimes_k k\llbracket X \rrbracket \to_K K\llbracket X \rrbracket$) is injective. -/
theorem PowerSeries.tensorToPowerSeries_injective (k K : Type*) [Field k] [CommRing K]
    [Algebra k K] :
    Function.Injective (PowerSeries.tensorToPowerSeries k K) := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  let coordMap (i : Module.Basis.ofVectorSpaceIndex k K) : K ⊗[k] k⟦X⟧ →ₗ[k] k⟦X⟧ :=
    (TensorProduct.lid k k⟦X⟧).toLinearMap ∘ₗ LinearMap.rTensor k⟦X⟧ (b.coord i)
  have hdecomp : ∀ z : K ⊗[k] k⟦X⟧, ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k K),
      ∀ t : Finset (Module.Basis.ofVectorSpaceIndex k K), s ⊆ t →
        z = ∑ i ∈ t, b i ⊗ₜ[k] coordMap i z := by
    intro z
    refine TensorProduct.inductionOn z (fun c f ↦ ⟨(b.repr c).support, fun t ht ↦ ?_⟩)
      (fun x y ⟨sx, hx⟩ ⟨sy, hy⟩ ↦ ⟨sx ∪ sy, fun t ht ↦ ?_⟩)
    · have hc : c = ∑ i ∈ t, (b.repr c i) • b i := by
        refine Eq.trans ?_ (Finset.sum_subset ht fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul])
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr c).symm
      conv_lhs => rw [hc]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [coordMap, TensorProduct.smul_tmul]
    · conv_lhs => rw [hx t (Finset.union_subset_iff.mp ht).1,
        hy t (Finset.union_subset_iff.mp ht).2]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  have hz0 : PowerSeries.tensorToPowerSeries k K z = 0 := hz
  obtain ⟨s, hs0⟩ := hdecomp z
  have hs := hs0 s Finset.Subset.rfl
  have hsum0 : ∑ i ∈ s, PowerSeries.C (b i) *
      PowerSeries.map (algebraMap k K) (coordMap i z) = 0 := by
    rw [hs, map_sum] at hz0
    simpa [PowerSeries.tensorToPowerSeries_tmul] using hz0
  have hcoord0 : ∀ i ∈ s, coordMap i z = 0 := fun i hi ↦ by
    ext n
    have hcn := congr_arg (PowerSeries.coeff n) hsum0
    rw [map_zero, map_sum] at hcn
    have hlin : ∑ j ∈ s, PowerSeries.coeff n (coordMap j z) • b j = 0 := by
      rw [← hcn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, Algebra.smul_def, mul_comm]
    exact linearIndependent_iff'.mp b.linearIndependent s
      (fun j ↦ PowerSeries.coeff n (coordMap j z)) hlin i hi
  rw [hs]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoord0 i hi, TensorProduct.tmul_zero]

/-- If a commutative $k$-algebra $B$ over a field $k$ admits an injective $k$-algebra homomorphism
into $k\llbracket X \rrbracket$, then $K \otimes_k B$ is an integral domain for every commutative
$k$-algebra $K$ that is an integral domain. -/
theorem PowerSeries.isDomain_tensorProduct_of_injective {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] {jet : B →ₐ[k] k⟦X⟧} (hjet : Function.Injective jet)
    (K : Type*) [CommRing K] [IsDomain K] [Algebra k K] :
    IsDomain (K ⊗[k] B) := by
  let emb : K ⊗[k] B →ₐ[K] K⟦X⟧ :=
    (PowerSeries.tensorToPowerSeries k K).comp
      (Algebra.TensorProduct.map (AlgHom.id K K) jet)
  have hemb_inj : Function.Injective emb :=
    (PowerSeries.tensorToPowerSeries_injective k K).comp
      (Module.Flat.lTensor_preserves_injective_linearMap jet.toLinearMap hjet)
  have : Nontrivial (K ⊗[k] B) := by
    refine ⟨⟨0, 1, fun h01 ↦ one_ne_zero (α := K⟦X⟧) ?_⟩⟩
    have h := congr_arg emb h01
    exact (map_one emb).symm.trans (h.symm.trans (map_zero emb))
  exact Function.Injective.isDomain emb.toRingHom hemb_inj

/-- If a commutative $k$-algebra $B$ in the same universe as a field $k$ admits an injective
$k$-algebra homomorphism into $k\llbracket X \rrbracket$, then
$\mathrm{Spec}\, B \to \mathrm{Spec}\, k$ is geometrically integral
(`AlgebraicGeometry.GeometricallyIntegral`). -/
theorem AlgebraicGeometry.geometricallyIntegral_spec_of_injective_powerSeries.{u} {k B : Type u}
    [Field k] [CommRing B] [Algebra k B] {jet : B →ₐ[k] k⟦X⟧} (hjet : Function.Injective jet) :
    AlgebraicGeometry.GeometricallyIntegral
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  let f := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k B))
  have hint : ∀ (K : Type u) [Field K] (y : AlgebraicGeometry.Spec (.of K) ⟶
      AlgebraicGeometry.Spec (.of k)),
      AlgebraicGeometry.IsIntegral (pullback f y) := by
    intro K _ y
    obtain ⟨φ, rfl⟩ := AlgebraicGeometry.Spec.map_surjective y
    algebraize [φ.hom]
    have hdom_KB : IsDomain (K ⊗[k] B) := PowerSeries.isDomain_tensorProduct_of_injective hjet K
    have : IsDomain (B ⊗[k] K) :=
      (Algebra.TensorProduct.comm k B K).toMulEquiv.isDomain (K ⊗[k] B)
    have : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.Spec (.of (B ⊗[k] K))) :=
      (AlgebraicGeometry.affine_isIntegral_iff (.of (B ⊗[k] K))).mpr inferInstance
    have : Nonempty ↥(pullback f (AlgebraicGeometry.Spec.map φ)) :=
      ⟨(AlgebraicGeometry.pullbackSpecIso k B K).inv (Nonempty.some inferInstance)⟩
    exact AlgebraicGeometry.isIntegral_of_isOpenImmersion
      (AlgebraicGeometry.pullbackSpecIso k B K).hom
  have : AlgebraicGeometry.GeometricallyReduced f :=
    ⟨AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ by
      have := hint K y; infer_instance⟩
  have : AlgebraicGeometry.GeometricallyIrreducible f :=
    ⟨AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ by
      have := hint K y; infer_instance⟩
  exact AlgebraicGeometry.GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible
    f

/-- Non-vacuity witness: the canonical $\mathbb{Q}$-algebra inclusion
$\mathbb{Q}[X] \hookrightarrow \mathbb{Q}\llbracket X \rrbracket$ establishes geometric integrality
of $\mathrm{Spec}\, \mathbb{Q}[X] \to \mathrm{Spec}\, \mathbb{Q}$. -/
theorem AlgebraicGeometry.geometricallyIntegral_spec_polynomial_rat :
    AlgebraicGeometry.GeometricallyIntegral
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) :=
  AlgebraicGeometry.geometricallyIntegral_spec_of_injective_powerSeries
    (jet := Polynomial.coeToPowerSeries.algHom ℚ)
    fun _ _ h ↦ Polynomial.coe_inj.mp (by simpa using h)

end PowerSeriesIntegrality
