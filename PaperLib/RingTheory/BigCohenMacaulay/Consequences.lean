module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.BigCohenMacaulay.Defs
public import PaperLib.RingTheory.Flat.Splinter
public import Mathlib.Algebra.Homology.LocalCohomology

import PaperLib.RingTheory.BigCohenMacaulay.Andre
import PaperLib.RingTheory.BigCohenMacaulay.Basic
import PaperLib.RingTheory.BigCohenMacaulay.Monomial
import PaperLib.RingTheory.CohenMacaulay.MiracleFlatness.HochsterEagon

/-!
# Hochster's Monomial Theorem and Homological Direct Summand Consequences

This module derives the unconditional `@[megatheorem_corollary]` consequences of Yves André's
Direct Summand Theorem (`IsRegularRing.isLinearlySplit_of_finite`) and Balanced Big Cohen–Macaulay
Algebra Existence Theorem (`IsLocalRing.exists_balancedBigCohenMacaulay_algebra`) by combining the
canonical megatheorems in `PaperLib.RingTheory.BigCohenMacaulay.Andre` with the (Lean with
standard axioms) colon-capture, domain torsion-freeness, `ULift` invariance, quotient/socle,
regular-sequence
descent, and homological transfer machinery in `PaperLib.RingTheory.BigCohenMacaulay.Monomial`,
`PaperLib.RingTheory.Flat.Splinter`, and `PaperLib.RingTheory.CohenMacaulay.MiracleFlatness`:

1. **Hochster's Monomial Theorem (André 2018)**: over every commutative Noetherian local ring `R`,
   every list or tuple system of parameters satisfies
   `x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1)))`
   (`IsLocalRing.prod_pow_notMem_ofList_map_pow_succ`,
   `IsLocalRing.finset_prod_pow_notMem_span_range_pow_succ`); over a regular local ring `R` and any
   injective module-finite commutative `R`-algebra `S`, the image of `(∏ i, s i) ^ t` remains
   outside the extended parameter-power ideal
   (`IsRegularLocalRing.algebraMap_prod_pow_notMem_map_ofList_pow_succ_of_finite`,
   `IsRegularLocalRing.algebraMap_finset_prod_pow_notMem_map_span_pow_succ_of_finite`).
2. **Injective, maximal-depth, and universe-polymorphic balanced big Cohen–Macaulay algebras and
   modules**: every commutative Noetherian local integral domain (not assumed complete) admits a
   torsion-free balanced big Cohen–Macaulay commutative algebra with injective structure
   homomorphism (`IsLocalRing.exists_injective_balancedBigCohenMacaulay_algebra_of_isDomain`);
   arbitrary Noetherian local rings admit balanced big Cohen–Macaulay algebras of maximal depth
   (`IsLocalRing.exists_balancedBigCohenMacaulay_algebra_and_hasMaximalDepth`), universe-lifted
   balanced big Cohen–Macaulay algebras and modules and maximal-depth modules
   (`IsLocalRing.exists_balancedBigCohenMacaulay_algebra_ulift`,
   `IsLocalRing.exists_isBalancedBigCohenMacaulay_ulift`,
   `IsLocalRing.exists_hasMaximalDepth_ulift`), and module witnesses for any prescribed list system
   of parameters (`IsLocalRing.exists_isBigCohenMacaulay_module`,
   `IsLocalRing.exists_isRegular_module_of_isListSystemOfParameters`).
3. **Full unconditional Direct Summand, purity, contraction, quotient/socle, regular-sequence
   descent, local cohomology, `Ext`, and depth transfer**: over any commutative regular ring `R`
   and injective module-finite commutative `R`-algebra `S`, we derive tensor retractions, left- and
   right-tensor injectivity, surjectivity of ideal contraction and injectivity of ideal extension,
   quotient and ideal-socle injectivity, regular-sequence descent, split monomorphisms on
   `Algebra.linearMap R S` and local cohomology `localCohomology I i`, injectivity on
   `CategoryTheory.Abelian.extFunctorObj N n`, universe-polymorphic ideal-depth bounds
   `I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R)`, and the full suite of regular local
   ring specializations including `IsRegularLocalRing.isSplinter`,
   `IsRegularLocalRing.depth_le_ringKrullDim_of_finite`, and
   `IsRegularLocalRing.localCohomology_maximalIdeal_map_injective_of_finite`.

## Main declarations

* `IsLocalRing.prod_pow_notMem_ofList_map_pow_succ`,
  `IsLocalRing.finset_prod_pow_notMem_span_range_pow_succ`,
  `IsRegularLocalRing.algebraMap_prod_pow_notMem_map_ofList_pow_succ_of_finite`,
  `IsRegularLocalRing.algebraMap_finset_prod_pow_notMem_map_span_pow_succ_of_finite`:
  Hochster's Monomial Theorem over arbitrary Noetherian local rings and injective module-finite
  extensions of regular local rings.
* `IsLocalRing.exists_injective_balancedBigCohenMacaulay_algebra_of_isDomain`,
  `IsLocalRing.exists_balancedBigCohenMacaulay_algebra_and_hasMaximalDepth`,
  `IsLocalRing.exists_balancedBigCohenMacaulay_algebra_ulift`,
  `IsLocalRing.exists_isBalancedBigCohenMacaulay_ulift`,
  `IsLocalRing.exists_hasMaximalDepth_ulift`, `IsLocalRing.exists_isBigCohenMacaulay_module`,
  `IsLocalRing.exists_isRegular_module_of_isListSystemOfParameters`: injective domain,
  maximal-depth, universe-polymorphic, and parameter-sequence big Cohen–Macaulay existence
  corollaries.
* `IsRegularRing.algebraMap_notMem_map_of_finite`,
  `IsRegularRing.exists_tensorRetraction_of_finite`,
  `IsRegularRing.lTensor_algebraLinearMap_injective_of_finite`,
  `IsRegularRing.rTensor_algebraLinearMap_injective_of_finite`,
  `IsRegularRing.comap_surjective_of_finite`, `IsRegularRing.map_injective_of_finite`,
  `IsRegularRing.mapAlgebraQuotient_injective_of_finite`,
  `IsRegularRing.socleMap_mapAlgebraQuotient_injective_of_finite`,
  `IsRegularRing.isRegular_of_map_of_finite`,
  `IsRegularRing.isSplitMono_algebraLinearMap_of_finite`,
  `IsRegularRing.isSplitMono_localCohomology_map_of_finite`,
  `IsRegularRing.localCohomology_map_injective_of_finite`,
  `IsRegularRing.ext_map_injective_of_finite`, `IsRegularRing.ideal_depth_le_of_finite`: purity,
  contraction, quotient/socle, regular-sequence descent, and homological transfer over commutative
  regular rings.
* `IsRegularLocalRing.isSplinter`, `IsRegularLocalRing.exists_retraction_of_finite`,
  `IsRegularLocalRing.exists_tensorRetraction_of_finite`,
  `IsRegularLocalRing.tmul_one_injective_of_finite`,
  `IsRegularLocalRing.comap_map_algebraMap_eq_of_finite`,
  `IsRegularLocalRing.map_algebraMap_ne_top_of_finite`,
  `IsRegularLocalRing.algebraMap_mem_map_iff_of_finite`,
  `IsRegularLocalRing.algebraMap_notMem_map_of_finite`,
  `IsRegularLocalRing.depth_le_ringKrullDim_of_finite`,
  `IsRegularLocalRing.localCohomology_maximalIdeal_map_injective_of_finite`: regular local ring
  specializations of André's Direct Summand Theorem.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-! ### Hochster's Monomial Theorem (André 2018) -/

section MonomialTheorem

/-- **Hochster's Monomial Theorem (list form, André 2018).** Over any commutative Noetherian local
ring `R`, for any list system of parameters `x : List R` and any `t : ℕ`,
`x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1)))`. -/
theorem IsLocalRing.prod_pow_notMem_ofList_map_pow_succ {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : List R} (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) :
    x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1))) := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra R
  exact hB.prod_pow_notMem_ofList_map_pow_succ hx t

/-- **Hochster's Monomial Theorem (tuple form, André 2018).** Over any commutative Noetherian local
ring `R`, for any tuple system of parameters `s : Fin d → R` and any `t : ℕ`,
`(∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1))`. -/
theorem IsLocalRing.finset_prod_pow_notMem_span_range_pow_succ {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) (t : ℕ) :
    (∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1)) := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra R
  exact hB.finset_prod_pow_notMem_span_range_pow_succ hs t

/-- **Monomial Theorem for finite extensions of regular local rings (list form, André 2018).**
For any regular local ring `R`, any injective module-finite commutative `R`-algebra `S`, any list
system of parameters `x : List R`, and any `t : ℕ`,
`algebraMap R S (x.prod ^ t) ∉ (Ideal.ofList (x.map (· ^ (t + 1)))).map (algebraMap R S)`. -/
theorem IsRegularLocalRing.algebraMap_prod_pow_notMem_map_ofList_pow_succ_of_finite {R : Type u}
    {S : Type v} [CommRing R] [IsRegularLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) :
    algebraMap R S (x.prod ^ t) ∉ (Ideal.ofList (x.map (· ^ (t + 1)))).map (algebraMap R S) :=
  (IsRegularLocalRing.isCyclicallyPure_algebraMap_of_finite hinj).notMem_map
    (IsRegularLocalRing.prod_pow_notMem_ofList_map_pow_succ hx t)

/-- **Monomial Theorem for finite extensions of regular local rings (tuple form, André 2018).**
For any regular local ring `R`, any injective module-finite commutative `R`-algebra `S`, any tuple
system of parameters `s : Fin d → R`, and any `t : ℕ`,
`algebraMap R S ((∏ i, s i) ^ t) ∉ (Ideal.span (Set.range fun i ↦ s i ^ (t + 1))).map
(algebraMap R S)`. -/
theorem IsRegularLocalRing.algebraMap_finset_prod_pow_notMem_map_span_pow_succ_of_finite
    {R : Type u} {S : Type v} [CommRing R] [IsRegularLocalRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) (t : ℕ) :
    algebraMap R S ((∏ i, s i) ^ t) ∉
      (Ideal.span (Set.range fun i ↦ s i ^ (t + 1))).map (algebraMap R S) :=
  (IsRegularLocalRing.isCyclicallyPure_algebraMap_of_finite hinj).notMem_map
    (IsRegularLocalRing.finset_prod_pow_notMem_span_range_pow_succ hs t)

end MonomialTheorem

/-! ### Injective, maximal-depth, and universe-polymorphic balanced big Cohen–Macaulay existence -/

section BigCohenMacaulayExistence

/-- Every commutative Noetherian local integral domain `R : Type u` (without completeness
assumptions) admits a commutative balanced big Cohen–Macaulay `R`-algebra `B : Type u` that is
torsion-free over `R` and has injective structure homomorphism `algebraMap R B`. -/
theorem IsLocalRing.exists_injective_balancedBigCohenMacaulay_algebra_of_isDomain (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B ∧ Module.IsTorsionFree R B ∧
        Function.Injective (algebraMap R B) := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra R
  exact ⟨B, inferInstance, inferInstance, hB, hB.isTorsionFree, hB.algebraMap_injective⟩

/-- Every commutative Noetherian local ring `R : Type u` admits a commutative `R`-algebra
`B : Type u` that is simultaneously balanced big Cohen–Macaulay and of maximal homological depth
`depth_R(B) = ringKrullDim R`. -/
theorem IsLocalRing.exists_balancedBigCohenMacaulay_algebra_and_hasMaximalDepth (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B ∧ Module.HasMaximalDepth R B := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra R
  exact ⟨B, inferInstance, inferInstance, hB, hB.hasMaximalDepth⟩

/-- Universe-polymorphic existence of balanced big Cohen–Macaulay algebras: every commutative
Noetherian local ring `R : Type u` admits a commutative balanced big Cohen–Macaulay `R`-algebra
`B : Type (max u v)` for any target universe `v`. -/
theorem IsLocalRing.exists_balancedBigCohenMacaulay_algebra_ulift (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra R
  exact ⟨ULift.{v} B, inferInstance, inferInstance,
    (Module.isBalancedBigCohenMacaulay_ulift_iff (R := R) (M := B)).mpr hB⟩

/-- Universe-polymorphic existence of balanced big Cohen–Macaulay modules: every commutative
Noetherian local ring `R : Type u` admits a balanced big Cohen–Macaulay `R`-module
`H : Type (max u v)` for any target universe `v`. -/
theorem IsLocalRing.exists_isBalancedBigCohenMacaulay_ulift (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ (H : Type (max u v)) (_ : AddCommGroup H) (_ : Module R H),
      Module.IsBalancedBigCohenMacaulay R H := by
  obtain ⟨B, _, _, hB⟩ := IsLocalRing.exists_balancedBigCohenMacaulay_algebra_ulift.{u, v} R
  exact ⟨B, inferInstance, inferInstance, hB⟩

/-- Universe-polymorphic existence of maximal-depth modules: every commutative Noetherian local
ring `R : Type u` admits an `R`-module `H : Type (max u v)` of maximal homological depth for any
target universe `v`. -/
theorem IsLocalRing.exists_hasMaximalDepth_ulift (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ (H : Type (max u v)) (_ : AddCommGroup H) (_ : Module R H),
      Module.HasMaximalDepth R H := by
  obtain ⟨H, _, _, hH⟩ := IsLocalRing.exists_hasMaximalDepth R
  exact ⟨ULift.{v} H, inferInstance, inferInstance,
    (Module.hasMaximalDepth_ulift_iff (R := R) (M := H)).mpr hH⟩

/-- For every commutative Noetherian local ring `R : Type u` and every list system of parameters
`x : List R`, there exists an `R`-module `H : Type u` that is big Cohen–Macaulay with respect to
`x`. -/
theorem IsLocalRing.exists_isBigCohenMacaulay_module (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) :
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : Module R H),
      Module.IsBigCohenMacaulay R H x := by
  obtain ⟨H, _, _, hH⟩ := IsLocalRing.exists_isBalancedBigCohenMacaulay R
  exact ⟨H, inferInstance, inferInstance, hH.isBigCohenMacaulay hx⟩

/-- For every commutative Noetherian local ring `R : Type u` and every list system of parameters
`x : List R`, there exists an `R`-module `H : Type u` on which `x` is a regular sequence. -/
theorem IsLocalRing.exists_isRegular_module_of_isListSystemOfParameters (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) :
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : Module R H),
      RingTheory.Sequence.IsRegular H x := by
  obtain ⟨H, _, _, hH⟩ := IsLocalRing.exists_isBalancedBigCohenMacaulay R
  exact ⟨H, inferInstance, inferInstance, hH.isRegular_of_isListSystemOfParameters hx⟩

end BigCohenMacaulayExistence

/-! ### Direct Summand, purity, contraction, quotient/socle, regular-sequence, and homological
corollaries over regular rings -/

section RegularRingConsequences

variable {R : Type u} {S : Type v} [CommRing R] [IsRegularRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S]

/-- Elementwise ideal non-membership preservation: over a commutative regular ring `R` and any
injective module-finite commutative `R`-algebra `S`, `r ∉ I` implies
`algebraMap R S r ∉ I.map (algebraMap R S)`. -/
theorem IsRegularRing.algebraMap_notMem_map_of_finite
    (hinj : Function.Injective (algebraMap R S)) {I : Ideal R} {r : R} (hr : r ∉ I) :
    algebraMap R S r ∉ I.map (algebraMap R S) :=
  (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj).notMem_map hr

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra `S`
and any `R`-module `M : Type w`, scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` admits an `R`-linear
retraction `ψ : (S ⊗[R] M) →ₗ[R] M`. -/
theorem IsRegularRing.exists_tensorRetraction_of_finite
    (hinj : Function.Injective (algebraMap R S)) (M : Type w) [AddCommGroup M] [Module R M] :
    ∃ ψ : (S ⊗[R] M) →ₗ[R] M, ∀ m : M, ψ ((1 : S) ⊗ₜ[R] m) = m :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  ⟨Algebra.IsLinearlySplit.tensorRetraction R S M,
    Algebra.IsLinearlySplit.tensorRetraction_one_tmul R S M⟩

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra `S`
and any `R`-module `M : Type w`, left-tensoring `Algebra.linearMap R S` with `M` is injective. -/
theorem IsRegularRing.lTensor_algebraLinearMap_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.lTensor M (Algebra.linearMap R S)) :=
  have := IsRegularRing.isPure_of_finite hinj
  Algebra.IsPure.lTensor_algebraLinearMap_injective R S M

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra `S`
and any `R`-module `M : Type w`, right-tensoring `Algebra.linearMap R S` with `M` is injective. -/
theorem IsRegularRing.rTensor_algebraLinearMap_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.rTensor M (Algebra.linearMap R S)) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.rTensor_algebraLinearMap_injective R S M

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra
`S`, ideal contraction `Ideal.comap (algebraMap R S)` is surjective. -/
theorem IsRegularRing.comap_surjective_of_finite
    (hinj : Function.Injective (algebraMap R S)) :
    Function.Surjective (Ideal.comap (algebraMap R S)) :=
  (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj).comap_surjective

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra
`S`, ideal extension `Ideal.map (algebraMap R S)` is injective. -/
theorem IsRegularRing.map_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (Ideal.map (algebraMap R S)) :=
  (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj).map_injective

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra `S`
and any ideal `I` of `R`, the induced quotient homomorphism `Ideal.Quotient.mapAlgebraQuotient S I`
is injective. -/
theorem IsRegularRing.mapAlgebraQuotient_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) :
    Function.Injective (Ideal.Quotient.mapAlgebraQuotient S I) :=
  Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj) I

/-- Over a commutative regular ring `R`, for any injective module-finite commutative `R`-algebra `S`
and any ideals `J` and `I` of `R`, the induced `J`-socle map
`J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)` is injective. -/
theorem IsRegularRing.socleMap_mapAlgebraQuotient_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (J I : Ideal R) :
    Function.Injective (J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)) :=
  Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj) J I

/-- Regular-sequence descent along injective module-finite extensions of commutative regular rings:
if `rs.map (algebraMap R S)` is `S`-regular on `S`, then `rs` is `R`-regular on `R`. -/
theorem IsRegularRing.isRegular_of_map_of_finite
    (hinj : Function.Injective (algebraMap R S)) {rs : List R}
    (hreg : RingTheory.Sequence.IsRegular S (rs.map (algebraMap R S))) :
    RingTheory.Sequence.IsRegular R rs :=
  (IsRegularRing.isCyclicallyPure_algebraMap_of_finite hinj).isRegular_of_map hreg

/-- Universe-polymorphic ideal-depth transfer along injective module-finite extensions of
commutative regular rings: `I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R)`. -/
theorem IsRegularRing.ideal_depth_le_of_finite [Small.{v} R]
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) :
    I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.ideal_depth_le R S I

end RegularRingConsequences

section RegularRingHomologicalTransfer

variable {R S : Type u} [CommRing R] [IsRegularRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S]

/-- Over a commutative regular ring `R`, for any same-universe injective module-finite commutative
`R`-algebra `S`, `ModuleCat.ofHom (Algebra.linearMap R S)` is a split monomorphism in
`ModuleCat R`. -/
theorem IsRegularRing.isSplitMono_algebraLinearMap_of_finite
    (hinj : Function.Injective (algebraMap R S)) :
    CategoryTheory.IsSplitMono (ModuleCat.ofHom (Algebra.linearMap R S)) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.isSplitMono_algebraLinearMap R S

/-- Over a commutative regular ring `R`, for any same-universe injective module-finite commutative
`R`-algebra `S`, every ideal `I`, and every degree `i : ℕ`, the induced morphism on local
cohomology `localCohomology I i` is a split monomorphism. -/
theorem IsRegularRing.isSplitMono_localCohomology_map_of_finite
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) (i : ℕ) :
    CategoryTheory.IsSplitMono
      ((localCohomology I i).map (ModuleCat.ofHom (Algebra.linearMap R S))) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.isSplitMono_localCohomology_map R S I i

/-- Over a commutative regular ring `R`, for any same-universe injective module-finite commutative
`R`-algebra `S`, every ideal `I`, and every degree `i : ℕ`, the induced map on local cohomology
`H^i_I(R) → H^i_I(S)` is injective. -/
theorem IsRegularRing.localCohomology_map_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) (i : ℕ) :
    Function.Injective
      ((localCohomology I i).map (ModuleCat.ofHom (Algebra.linearMap R S))) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.localCohomology_map_injective R S I i

/-- Over a commutative regular ring `R`, for any same-universe injective module-finite commutative
`R`-algebra `S`, every test module `N : ModuleCat R`, and every degree `n : ℕ`, the induced map
`Ext^n_R(N, R) → Ext^n_R(N, S)` is injective. -/
theorem IsRegularRing.ext_map_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (N : ModuleCat.{u} R) (n : ℕ) :
    Function.Injective
      ((CategoryTheory.Abelian.extFunctorObj N n).map
        (ModuleCat.ofHom (Algebra.linearMap R S))) :=
  have := IsRegularRing.isLinearlySplit_of_finite hinj
  Algebra.IsLinearlySplit.ext_map_injective R S N n

end RegularRingHomologicalTransfer

/-! ### Regular local ring specializations of André's Direct Summand Theorem -/

section RegularLocalRingConsequences

/-- Every regular local ring is a splinter (`Ring.IsSplinter R`). -/
theorem IsRegularLocalRing.isSplinter (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    Ring.IsSplinter R :=
  IsRegularRing.isSplinter R

section RegularLocalExtension

variable {R : Type u} {S : Type v} [CommRing R] [IsRegularLocalRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S]

/-- Over a regular local ring `R`, every injective module-finite commutative `R`-algebra `S` admits
an `R`-linear retraction `φ : S →ₗ[R] R` of `Algebra.linearMap R S`. -/
theorem IsRegularLocalRing.exists_retraction_of_finite
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ φ : S →ₗ[R] R, φ.comp (Algebra.linearMap R S) = LinearMap.id :=
  IsRegularRing.exists_retraction_of_finite hinj

/-- Over a regular local ring `R`, for any injective module-finite commutative `R`-algebra `S` and
any `R`-module `M : Type w`, scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` admits an `R`-linear
retraction `ψ : (S ⊗[R] M) →ₗ[R] M`. -/
theorem IsRegularLocalRing.exists_tensorRetraction_of_finite
    (hinj : Function.Injective (algebraMap R S)) (M : Type w) [AddCommGroup M] [Module R M] :
    ∃ ψ : (S ⊗[R] M) →ₗ[R] M, ∀ m : M, ψ ((1 : S) ⊗ₜ[R] m) = m :=
  IsRegularRing.exists_tensorRetraction_of_finite hinj M

/-- Over a regular local ring `R`, for any injective module-finite commutative `R`-algebra `S` and
any `R`-module `M : Type w`, scalar extension `m ↦ (1 : S) ⊗ₜ[R] m` is injective. -/
theorem IsRegularLocalRing.tmul_one_injective_of_finite
    (hinj : Function.Injective (algebraMap R S)) (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : S) ⊗ₜ[R] m) :=
  IsRegularRing.tmul_one_injective_of_finite hinj M

/-- Ideal contraction `(I.map (algebraMap R S)).comap (algebraMap R S) = I` for every ideal `I` of
a regular local ring `R` and every injective module-finite commutative `R`-algebra `S`. -/
theorem IsRegularLocalRing.comap_map_algebraMap_eq_of_finite
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I :=
  IsRegularRing.comap_map_algebraMap_eq_of_finite hinj I

/-- Every proper ideal `I ≠ ⊤` of a regular local ring `R` extends to a proper ideal
`I.map (algebraMap R S) ≠ ⊤` in any injective module-finite commutative `R`-algebra `S`. -/
theorem IsRegularLocalRing.map_algebraMap_ne_top_of_finite
    (hinj : Function.Injective (algebraMap R S)) {I : Ideal R} (hI : I ≠ ⊤) :
    I.map (algebraMap R S) ≠ ⊤ :=
  IsRegularRing.map_algebraMap_ne_top_of_finite hinj hI

/-- Elementwise ideal contraction `algebraMap R S r ∈ I.map (algebraMap R S) ↔ r ∈ I` for every
ideal `I` of a regular local ring `R` and every injective module-finite commutative `R`-algebra
`S`. -/
theorem IsRegularLocalRing.algebraMap_mem_map_iff_of_finite
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) (r : R) :
    algebraMap R S r ∈ I.map (algebraMap R S) ↔ r ∈ I :=
  IsRegularRing.algebraMap_mem_map_iff_of_finite hinj I r

/-- Elementwise ideal non-membership preservation: over a regular local ring `R` and any injective
module-finite commutative `R`-algebra `S`, `r ∉ I` implies
`algebraMap R S r ∉ I.map (algebraMap R S)`. -/
theorem IsRegularLocalRing.algebraMap_notMem_map_of_finite
    (hinj : Function.Injective (algebraMap R S)) {I : Ideal R} {r : R} (hr : r ∉ I) :
    algebraMap R S r ∉ I.map (algebraMap R S) :=
  IsRegularRing.algebraMap_notMem_map_of_finite hinj hr

/-- Over a regular local ring `R`, every injective module-finite commutative `R`-algebra `S`
satisfies `(IsLocalRing.depth (ModuleCat.of R S) : WithBot ℕ∞) ≤ ringKrullDim R`. -/
theorem IsRegularLocalRing.depth_le_ringKrullDim_of_finite [Small.{v} R]
    (hinj : Function.Injective (algebraMap R S)) :
    (IsLocalRing.depth (ModuleCat.of R S) : WithBot ℕ∞) ≤ ringKrullDim R := by
  have := IsRegularLocalRing.isLinearlySplit_of_finite hinj
  exact (WithBot.coe_le_coe.mpr (Algebra.IsLinearlySplit.depth_le R S)).trans_eq
    (IsRegularLocalRing.hasMaximalDepth_self (R := R)).depth_eq

end RegularLocalExtension

/-- Over a regular local ring `(R, 𝔪)`, for any same-universe injective module-finite commutative
`R`-algebra `S` and every degree `i : ℕ`, the induced map on local cohomology
`H^i_𝔪(R) → H^i_𝔪(S)` is injective. -/
theorem IsRegularLocalRing.localCohomology_maximalIdeal_map_injective_of_finite {R S : Type u}
    [CommRing R] [IsRegularLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) (i : ℕ) :
    Function.Injective
      ((localCohomology (IsLocalRing.maximalIdeal R) i).map
        (ModuleCat.ofHom (Algebra.linearMap R S))) :=
  IsRegularRing.localCohomology_map_injective_of_finite hinj (IsLocalRing.maximalIdeal R) i

end RegularLocalRingConsequences
