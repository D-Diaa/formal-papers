module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Zariski-Dense Classical Point Loci and Boundary Specialization on Eigenvarieties

In the construction of automorphic Galois representations via $p$-adic families and eigenvarieties,
local-global compatibility and polarization identities are first established at a Zariski-dense
collection of classical cohomological points and at a Chebotarev-dense collection of Frobenius
elements, and are then propagated algebraically across the reduced eigenvariety algebra to
arbitrary non-classical or boundary specializations.

This module develops the complete algebraic and topological foundation of that two-stage extension
principle under standard Lean axioms:

1. **Separating classical point families (`SeparatingPointFamily`)**: families of specialization
   homomorphisms `evalAt : ∀ z : ι, R →+* S z` whose kernels have trivial intersection
   `⨅ z, RingHom.ker (evalAt z) = ⊥`, equivalently separating elements of `R`, polynomials in
   `Polynomial R`, and matrices in `Matrix n n R`, and propagating universal identities to any
   boundary ring homomorphism `y : R →+* L`.
2. **Universal eigenvariety identity transfer**: propagation from classical points `z : ι` to `R`
   and to arbitrary boundary specializations `y : R →+* L` of trace centrality, determinant
   multiplicativity (packaged as genuine `MonoidHom` maps), the characteristic-free degree-two
   Frobenius-Amitsur three-variable trace identity, the essential conjugate-self-dual polarization
   identity `T (c g) = μ g * T g⁻¹`, degree-two characteristic polynomials, and matrix
   characteristic-polynomial and Cayley-Hamilton identities.
3. **Closure and reducedness**: superset monotonicity, composition along two-step specialization
   towers, pullback along injective homomorphisms, products, and the reducedness theorem asserting
   that any ring admitting a separating family into reduced rings is itself `IsReduced`.
4. **Concrete weight-space and continuous-function Zariski density**: zero-axiom proofs over any
   characteristic-zero integral domain `K` that dominant univariate integer weights `k ≥ k₀`
   separate `Polynomial K` (`dominantUnivariateLocus`), regular algebraic dominant weight pairs
   `w₁ > w₂ ≥ k₀` separate `Polynomial (Polynomial K)` (`regularDominantPairLocus`), and dense
   subsets `Z ⊆ X` separate `C(X, R)` into Hausdorff topological rings (`continuousDenseEval`).
5. **Chebotarev topological density (`ChebotarevDenseSet`) and two-axis synthesis**: continuous
   uniqueness and polarized trace extension from dense Frobenius loci on topological groups,
   together with combined Chebotarev-plus-Zariski transfer from classical Frobenius elements to
   all group elements at arbitrary boundary specializations.
6. **Sharpness counterexamples**: explicit failure of separation and determinant multiplicativity
   over any finite classical locus `Z : Finset ℤ` (`finite_classical_locus_not_separating`),
   non-existence of reduced separating loci on `DualNumber ℚ` (`ℚ[ε]/(ε²)`) together with an
   explicit nilpotent deformation breaking multiplicativity
   (`nilpotent_dual_numbers_no_reduced_separating_locus`), and non-uniqueness on non-dense subsets.

## Main declarations

* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.ext_of_forall_evalAt`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.poly_ext_of_forall_evalAt`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.boundaryMonoidHom`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.polarized_pseudorep2_transfer`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.cayley_hamilton_of_forall_evalAt`
* `GaloisRepresentations.ZariskiDenseLocus.SeparatingPointFamily.isReduced`
* `GaloisRepresentations.ZariskiDenseLocus.poly_eq_zero_of_eval_ge`
* `GaloisRepresentations.ZariskiDenseLocus.dominantUnivariateLocus`
* `GaloisRepresentations.ZariskiDenseLocus.bivariate_eq_zero_of_strict_dominant`
* `GaloisRepresentations.ZariskiDenseLocus.regularDominantPairLocus`
* `GaloisRepresentations.ZariskiDenseLocus.continuousDenseEval`
* `GaloisRepresentations.ZariskiDenseLocus.ChebotarevDenseSet`
* `ChebotarevDenseSet.continuous_trace_unique_of_eq_on_frobenius`
* `ChebotarevDenseSet.continuous_polarized_trace_of_eq_on_frobenius`
* `GaloisRepresentations.ZariskiDenseLocus.chebotarev_zariski_polarized_boundary_transfer`
* `GaloisRepresentations.ZariskiDenseLocus.finite_classical_locus_not_separating`
* `GaloisRepresentations.ZariskiDenseLocus.nilpotent_dual_numbers_no_reduced_separating_locus`

## Source correspondence

* G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Cambridge J. Math. 1, 53-73, Sections 2-4.
* G. Chenevier (2004), *Familles p-adiques de formes automorphes pour GL_n*,
  J. Reine Angew. Math. 570, 143-217.
* J. Bellaiche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Asterisque 324, Chapter 7.
-/

@[expose] public section

namespace GaloisRepresentations.ZariskiDenseLocus

/-! ### 1. Separating Classical Point Families and Kernel-Intersection Geometry -/

/-- A family of specialization homomorphisms `evalAt : ∀ z : ι, R →+* S z` on a commutative ring
`R` is *separating* (modeling a Zariski-dense classical locus on a reduced eigenvariety algebra)
if every element of `R` vanishing under `evalAt z` for all `z : ι` is zero in `R`. -/
structure SeparatingPointFamily (ι R : Type*) (S : ι → Type*)
    [CommRing R] [∀ z, CommRing (S z)] where
  /-- The specialization ring homomorphism at the classical index `z : ι`. -/
  evalAt : ∀ z : ι, R →+* S z
  /-- An element of `R` vanishing at every classical specialization `z : ι` must vanish in `R`. -/
  eq_zero_of_forall_evalAt : ∀ f : R, (∀ z : ι, evalAt z f = 0) → f = 0

/-- The intersection `⨅ z : ι, RingHom.ker (eval z)` of all specialization kernels associated to
a family of ring homomorphisms `eval : ∀ z : ι, R →+* S z`. -/
def classicalKernelInf {ι R : Type*} {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)]
    (eval : ∀ z : ι, R →+* S z) : Ideal R :=
  ⨅ z : ι, RingHom.ker (eval z)

/-- Membership in `classicalKernelInf eval` is equivalent to vanishing at every point `z : ι`. -/
theorem mem_classicalKernelInf_iff {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (eval : ∀ z : ι, R →+* S z) (f : R) :
    f ∈ classicalKernelInf eval ↔ ∀ z : ι, eval z f = 0 := by
  rw [classicalKernelInf, Ideal.mem_iInf]
  exact forall_congr' fun z ↦ RingHom.mem_ker

/-- Triviality of the intersection of specialization kernels `⨅ z, RingHom.ker (eval z) = ⊥` is
equivalent to the pointwise separation condition `∀ f, (∀ z, eval z f = 0) → f = 0`. -/
theorem classicalKernelInf_eq_bot_iff {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (eval : ∀ z : ι, R →+* S z) :
    classicalKernelInf eval = ⊥ ↔ ∀ f : R, (∀ z : ι, eval z f = 0) → f = 0 := by
  rw [eq_bot_iff]
  constructor
  · intro h f hf
    have hmem : f ∈ classicalKernelInf eval := (mem_classicalKernelInf_iff eval f).mpr hf
    exact Ideal.mem_bot.mp (h hmem)
  · intro h f hf
    exact Ideal.mem_bot.mpr (h f ((mem_classicalKernelInf_iff eval f).mp hf))

/-- For any `SeparatingPointFamily`, the infimum of all classical specialization kernels is the
zero ideal `⊥`. -/
theorem SeparatingPointFamily.ker_iInf_eq_bot {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) :
    (⨅ z : ι, RingHom.ker (F.evalAt z)) = ⊥ :=
  (classicalKernelInf_eq_bot_iff F.evalAt).mpr F.eq_zero_of_forall_evalAt

/-- Construct a `SeparatingPointFamily` from a family of ring homomorphisms whose kernel
intersection `(⨅ z, RingHom.ker (eval z))` equals `⊥`. -/
def SeparatingPointFamily.ofKerInfEqBot {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (eval : ∀ z : ι, R →+* S z)
    (hker : (⨅ z : ι, RingHom.ker (eval z)) = ⊥) : SeparatingPointFamily ι R S where
  evalAt := eval
  eq_zero_of_forall_evalAt := (classicalKernelInf_eq_bot_iff eval).mp hker

/-- Two elements of `R` whose specializations agree at every classical point `z : ι` are equal in
`R`. -/
theorem SeparatingPointFamily.ext_of_forall_evalAt {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) {f g : R}
    (h : ∀ z : ι, F.evalAt z f = F.evalAt z g) : f = g := by
  rw [← sub_eq_zero]
  refine F.eq_zero_of_forall_evalAt (f - g) (fun z ↦ ?_)
  rw [map_sub, h z, sub_self]

/-- Any element of `R` vanishing at every classical point `z : ι` also vanishes under every
non-classical or boundary ring homomorphism `y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_eq_zero_of_forall_evalAt {ι R L : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) {f : R}
    (h : ∀ z : ι, F.evalAt z f = 0) : y f = 0 := by
  rw [F.eq_zero_of_forall_evalAt f h, map_zero]

/-- Two elements of `R` agreeing at every classical point `z : ι` have equal images under every
non-classical or boundary ring homomorphism `y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_eq_of_forall_evalAt {ι R L : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) {f g : R}
    (h : ∀ z : ι, F.evalAt z f = F.evalAt z g) : y f = y g :=
  congrArg y (F.ext_of_forall_evalAt h)

/-- The bundled product evaluation homomorphism `R →+* ∀ z : ι, S z` sending `f` to the tuple of
all its classical specializations `z ↦ F.evalAt z f`. -/
def SeparatingPointFamily.evalPiRingHom {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) :
    R →+* ∀ z : ι, S z :=
  RingHom.pi F.evalAt

@[scoped simp]
theorem SeparatingPointFamily.evalPiRingHom_apply {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) (f : R) (z : ι) :
    F.evalPiRingHom f z = F.evalAt z f :=
  rfl

/-- A `SeparatingPointFamily` embeds `R` injectively into the product `∀ z : ι, S z` of its
classical residue rings. -/
theorem SeparatingPointFamily.evalPiRingHom_injective {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) :
    Function.Injective F.evalPiRingHom :=
  fun _ _ hfg ↦ F.ext_of_forall_evalAt (congrFun hfg)

/-- The kernel of the product evaluation homomorphism `F.evalPiRingHom` is `⊥`. -/
theorem SeparatingPointFamily.ker_evalPiRingHom {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) :
    RingHom.ker F.evalPiRingHom = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot F.evalPiRingHom).mp F.evalPiRingHom_injective

/-- Over any nontrivial commutative ring `R`, the index type `ι` of a `SeparatingPointFamily` is
necessarily nonempty. -/
theorem SeparatingPointFamily.nonempty_of_nontrivial {ι R : Type*} {S : ι → Type*}
    [CommRing R] [Nontrivial R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hone : (1 : R) = 0 :=
    F.eq_zero_of_forall_evalAt 1 (fun z ↦ False.elim (hemp.false z))
  exact one_ne_zero hone

/-! ### 2. Polynomial and Matrix Extensionality, Centrality, and Multiplicativity Transfer -/

/-- A polynomial `P : Polynomial R` whose coefficient-wise specialization vanishes at every
classical point `z : ι` must vanish identically in `Polynomial R`. -/
theorem SeparatingPointFamily.poly_eq_zero_of_forall_evalAt {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) {P : Polynomial R}
    (h : ∀ z : ι, Polynomial.map (F.evalAt z) P = 0) : P = 0 := by
  ext n
  rw [Polynomial.coeff_zero]
  refine F.eq_zero_of_forall_evalAt (P.coeff n) (fun z ↦ ?_)
  have hz : (Polynomial.map (F.evalAt z) P).coeff n = 0 := by
    rw [h z, Polynomial.coeff_zero]
  rwa [Polynomial.coeff_map] at hz

/-- Two polynomials `P Q : Polynomial R` whose specializations `Polynomial.map (F.evalAt z)` agree
at every classical point `z : ι` are equal in `Polynomial R`. -/
theorem SeparatingPointFamily.poly_ext_of_forall_evalAt {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) {P Q : Polynomial R}
    (h : ∀ z : ι, Polynomial.map (F.evalAt z) P = Polynomial.map (F.evalAt z) Q) : P = Q := by
  rw [← sub_eq_zero]
  refine F.poly_eq_zero_of_forall_evalAt (fun z ↦ ?_)
  rw [Polynomial.map_sub, h z, sub_self]

/-- Polynomial equality across all classical specializations `z : ι` propagates to any boundary
specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_poly_eq_of_forall_evalAt {ι R L : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) {P Q : Polynomial R}
    (h : ∀ z : ι, Polynomial.map (F.evalAt z) P = Polynomial.map (F.evalAt z) Q) :
    Polynomial.map y P = Polynomial.map y Q :=
  congrArg (Polynomial.map y) (F.poly_ext_of_forall_evalAt h)

/-- Lifting a `SeparatingPointFamily` from `R` to the univariate polynomial ring `Polynomial R`
via coefficient-wise specialization `Polynomial.mapRingHom (F.evalAt z)`. -/
noncomputable def SeparatingPointFamily.polynomialLift {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) :
    SeparatingPointFamily ι (Polynomial R) (fun z ↦ Polynomial (S z)) where
  evalAt z := Polynomial.mapRingHom (F.evalAt z)
  eq_zero_of_forall_evalAt _ hP := F.poly_eq_zero_of_forall_evalAt hP

@[scoped simp]
theorem SeparatingPointFamily.polynomialLift_evalAt {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] (F : SeparatingPointFamily ι R S) (z : ι) :
    F.polynomialLift.evalAt z = Polynomial.mapRingHom (F.evalAt z) :=
  rfl

/-- A matrix `M : Matrix m n R` whose entrywise specialization vanishes at every classical point
`z : ι` vanishes identically. -/
theorem SeparatingPointFamily.matrix_eq_zero_of_forall_evalAt {ι R m n : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) {M : Matrix m n R}
    (h : ∀ z : ι, M.map (F.evalAt z) = 0) : M = 0 := by
  ext i j
  refine F.eq_zero_of_forall_evalAt (M i j) (fun z ↦ ?_)
  have hz : (M.map (F.evalAt z)) i j = 0 := by
    rw [h z, Matrix.zero_apply]
  rwa [Matrix.map_apply] at hz

/-- Two matrices `M N : Matrix m n R` agreeing entrywise at every classical point `z : ι` are
equal in `Matrix m n R`. -/
theorem SeparatingPointFamily.matrix_ext_of_forall_evalAt {ι R m n : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) {M N : Matrix m n R}
    (h : ∀ z : ι, M.map (F.evalAt z) = N.map (F.evalAt z)) : M = N := by
  ext i j
  refine F.ext_of_forall_evalAt (fun z ↦ ?_)
  have hz := congrFun (congrFun (h z) i) j
  simpa only [Matrix.map_apply] using hz

/-- **Centrality transfer (global)**: if a trace-like map `T : G → R` is central after
specializing to every classical point `z : ι`, then `T (g * h) = T (h * g)` in `R`. -/
theorem SeparatingPointFamily.central_of_forall_evalAt {ι R G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [Mul G] (F : SeparatingPointFamily ι R S)
    (T : G → R) {g h : G}
    (hcent : ∀ z : ι, F.evalAt z (T (g * h)) = F.evalAt z (T (h * g))) :
    T (g * h) = T (h * g) :=
  F.ext_of_forall_evalAt hcent

/-- **Centrality transfer (boundary specialization)**: if `T : G → R` is central at every
classical point `z : ι`, then `y (T (g * h)) = y (T (h * g))` at every boundary specialization
`y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_central_of_forall_evalAt {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Mul G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (T : G → R) {g h : G}
    (hcent : ∀ z : ι, F.evalAt z (T (g * h)) = F.evalAt z (T (h * g))) :
    y (T (g * h)) = y (T (h * g)) :=
  congrArg y (F.central_of_forall_evalAt T hcent)

/-- **Conjugation invariance transfer**: on a group `G`, classical centrality of `T : G → R`
implies global conjugation invariance `T (x * g * x⁻¹) = T g` in `R` and at every boundary
specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.conj_invariant_of_forall_evalAt {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Group G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (T : G → R)
    (hcent : ∀ (z : ι) (a b : G), F.evalAt z (T (a * b)) = F.evalAt z (T (b * a)))
    (x g : G) :
    T (x * g * x⁻¹) = T g ∧ y (T (x * g * x⁻¹)) = y (T g) := by
  have hglobal : T (x * g * x⁻¹) = T g := by
    calc
      T (x * g * x⁻¹) = T ((x * g) * x⁻¹) := rfl
      _ = T (x⁻¹ * (x * g)) := F.central_of_forall_evalAt T (fun z ↦ hcent z (x * g) x⁻¹)
      _ = T g := by rw [inv_mul_cancel_left]
  exact ⟨hglobal, congrArg y hglobal⟩

/-- **Unit preservation transfer**: if `D : G → R` maps `1` to `1` at every classical point
`z : ι`, then `D 1 = 1` in `R`. -/
theorem SeparatingPointFamily.map_one_of_forall_evalAt {ι R G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [One G] (F : SeparatingPointFamily ι R S)
    (D : G → R) (h1 : ∀ z : ι, F.evalAt z (D 1) = 1) :
    D 1 = 1 :=
  F.ext_of_forall_evalAt (fun z ↦ by rw [h1 z, map_one])

/-- **Multiplicativity transfer**: if `D : G → R` is multiplicative on `(g, h)` at every classical
point `z : ι`, then `D (g * h) = D g * D h` in `R`. -/
theorem SeparatingPointFamily.map_mul_of_forall_evalAt {ι R G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [Mul G] (F : SeparatingPointFamily ι R S)
    (D : G → R) {g h : G}
    (hmul : ∀ z : ι, F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h)) :
    D (g * h) = D g * D h :=
  F.ext_of_forall_evalAt (fun z ↦ by rw [hmul z, map_mul])

/-- **Global determinant `MonoidHom` construction**: a map `D : G → R` on a monoid `G` that is
unital and multiplicative at every classical specialization `z : ι` lifts to a genuine monoid
homomorphism `G →* R`. -/
def SeparatingPointFamily.monoidHomOfClassical {ι R G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [Monoid G] (F : SeparatingPointFamily ι R S)
    (D : G → R) (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hmul : ∀ (z : ι) (g h : G), F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h)) :
    G →* R where
  toFun := D
  map_one' := F.map_one_of_forall_evalAt D h1
  map_mul' g h := F.map_mul_of_forall_evalAt D (fun z ↦ hmul z g h)

@[scoped simp]
theorem SeparatingPointFamily.monoidHomOfClassical_apply {ι R G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [Monoid G] (F : SeparatingPointFamily ι R S)
    (D : G → R) (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hmul : ∀ (z : ι) (g h : G), F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h))
    (g : G) :
    F.monoidHomOfClassical D h1 hmul g = D g :=
  rfl

/-- **Boundary determinant `MonoidHom` specialization**: for ANY non-classical or boundary ring
homomorphism `y : R →+* L`, classical multiplicativity of `D : G → R` across `z : ι` induces a
genuine monoid homomorphism `G →* L` sending `g` to `y (D g)`. -/
def SeparatingPointFamily.boundaryMonoidHom {ι R L G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Monoid G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (D : G → R)
    (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hmul : ∀ (z : ι) (g h : G), F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h)) :
    G →* L :=
  (RingHom.toMonoidHom y).comp (F.monoidHomOfClassical D h1 hmul)

@[scoped simp]
theorem SeparatingPointFamily.boundaryMonoidHom_apply {ι R L G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Monoid G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (D : G → R)
    (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hmul : ∀ (z : ι) (g h : G), F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h))
    (g : G) :
    F.boundaryMonoidHom y D h1 hmul g = y (D g) :=
  rfl

/-- On a group `G`, classical multiplicativity of `D : G → R` forces every boundary specialization
`y (D g)` to be invertible in `L` with inverse `y (D g⁻¹)`. -/
theorem SeparatingPointFamily.boundary_det_inv_mul {ι R L G : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Group G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (D : G → R)
    (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hmul : ∀ (z : ι) (g h : G), F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h))
    (g : G) :
    y (D g⁻¹) * y (D g) = 1 := by
  let ρ : G →* L := F.boundaryMonoidHom y D h1 hmul
  change ρ g⁻¹ * ρ g = 1
  rw [← map_mul, inv_mul_cancel, map_one]

/-! ### 3. Frobenius-Amitsur Trace Identity, Polarization, and Cayley-Hamilton Transfer -/

/-- The characteristic-free degree-two Frobenius-Amitsur three-variable trace defect
`T g₁ * T g₂ * T g₃ - T (g₁ * g₂) * T g₃ - T (g₁ * g₃) * T g₂ - T g₁ * T (g₂ * g₃)
  + T (g₁ * g₂ * g₃) + T (g₁ * g₃ * g₂)`
governing two-dimensional pseudorepresentations over arbitrary commutative rings. -/
def frobeniusTraceDefect2 {G R : Type*} [Mul G] [CommRing R]
    (T : G → R) (g₁ g₂ g₃ : G) : R :=
  T g₁ * T g₂ * T g₃
    - T (g₁ * g₂) * T g₃ - T (g₁ * g₃) * T g₂ - T g₁ * T (g₂ * g₃)
    + T (g₁ * g₂ * g₃) + T (g₁ * g₃ * g₂)

/-- Ring homomorphisms commute with the degree-two Frobenius-Amitsur trace defect. -/
theorem map_frobeniusTraceDefect2 {G R L : Type*} [Mul G] [CommRing R] [CommRing L]
    (φ : R →+* L) (T : G → R) (g₁ g₂ g₃ : G) :
    φ (frobeniusTraceDefect2 T g₁ g₂ g₃) =
      frobeniusTraceDefect2 (fun g ↦ φ (T g)) g₁ g₂ g₃ := by
  simp only [frobeniusTraceDefect2, map_add, map_sub, map_mul]

/-- **Genuine $2 \times 2$ matrix benchmark**: the matrix trace `Matrix.trace` on
`Matrix (Fin 2) (Fin 2) R` satisfies `frobeniusTraceDefect2 Matrix.trace A B C = 0` over every
commutative ring `R`, without any invertibility hypothesis on `2`. -/
theorem frobeniusTraceDefect2_matrix_trace {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 2) (Fin 2) R) :
    frobeniusTraceDefect2 Matrix.trace A B C = 0 := by
  simp only [frobeniusTraceDefect2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply]
  ring

/-- **Degree-two Frobenius-Amitsur trace identity transfer (global)**: if `T : G → R` satisfies
the three-variable trace identity at every classical specialization `z : ι`, then it satisfies the
three-variable trace identity identically in `R`. -/
theorem SeparatingPointFamily.frobenius_trace_id_of_forall_evalAt {ι R G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [Mul G]
    (F : SeparatingPointFamily ι R S) (T : G → R) {g₁ g₂ g₃ : G}
    (htrace : ∀ z : ι, frobeniusTraceDefect2 (fun g ↦ F.evalAt z (T g)) g₁ g₂ g₃ = 0) :
    frobeniusTraceDefect2 T g₁ g₂ g₃ = 0 := by
  refine F.eq_zero_of_forall_evalAt _ (fun z ↦ ?_)
  rw [map_frobeniusTraceDefect2, htrace z]

/-- **Degree-two Frobenius-Amitsur trace identity transfer (boundary specialization)**: classical
vanishing of the three-variable trace defect propagates to every boundary specialization
`y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_frobenius_trace_id_of_forall_evalAt {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Mul G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (T : G → R) {g₁ g₂ g₃ : G}
    (htrace : ∀ z : ι, frobeniusTraceDefect2 (fun g ↦ F.evalAt z (T g)) g₁ g₂ g₃ = 0) :
    frobeniusTraceDefect2 (fun g ↦ y (T g)) g₁ g₂ g₃ = 0 := by
  rw [← map_frobeniusTraceDefect2, F.frobenius_trace_id_of_forall_evalAt T htrace, map_zero]

/-- The essential conjugate-self-dual *polarization defect* `T (c g) - μ g * T g⁻¹` measuring
failure of the polarized trace law `T (c g) = μ g * T g⁻¹` with respect to an outer conjugation
`c : G → G` and multiplier `μ : G → R`. -/
def polarizedTraceDefect {G R : Type*} [Inv G] [CommRing R]
    (T μ : G → R) (c : G → G) (g : G) : R :=
  T (c g) - μ g * T g⁻¹

/-- Ring homomorphisms commute with `polarizedTraceDefect`. -/
theorem map_polarizedTraceDefect {G R L : Type*} [Inv G] [CommRing R] [CommRing L]
    (φ : R →+* L) (T μ : G → R) (c : G → G) (g : G) :
    φ (polarizedTraceDefect T μ c g) =
      polarizedTraceDefect (fun x ↦ φ (T x)) (fun x ↦ φ (μ x)) c g := by
  simp only [polarizedTraceDefect, map_sub, map_mul]

/-- **Polarization identity transfer (global)**: if `T (c g) = μ g * T g⁻¹` holds after
specializing to every classical point `z : ι`, then `T (c g) = μ g * T g⁻¹` holds in `R`. -/
theorem SeparatingPointFamily.polarized_trace_of_forall_evalAt {ι R G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [Inv G]
    (F : SeparatingPointFamily ι R S) (T μ : G → R) (c : G → G) {g : G}
    (hpol : ∀ z : ι, F.evalAt z (T (c g)) = F.evalAt z (μ g) * F.evalAt z (T g⁻¹)) :
    T (c g) = μ g * T g⁻¹ := by
  rw [← sub_eq_zero]
  refine F.eq_zero_of_forall_evalAt (polarizedTraceDefect T μ c g) (fun z ↦ ?_)
  rw [map_polarizedTraceDefect, polarizedTraceDefect, hpol z, sub_self]

/-- **Polarization identity transfer (boundary specialization)**: if `T (c g) = μ g * T g⁻¹` holds
at every classical point `z : ι`, then `y (T (c g)) = y (μ g) * y (T g⁻¹)` holds at every boundary
specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.boundary_polarized_trace_of_forall_evalAt {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Inv G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (T μ : G → R) (c : G → G) {g : G}
    (hpol : ∀ z : ι, F.evalAt z (T (c g)) = F.evalAt z (μ g) * F.evalAt z (T g⁻¹)) :
    y (T (c g)) = y (μ g) * y (T g⁻¹) := by
  have hglobal : T (c g) = μ g * T g⁻¹ := F.polarized_trace_of_forall_evalAt T μ c hpol
  simpa only [map_mul] using congrArg y hglobal

/-- **Joint Frobenius-Amitsur and polarization transfer**: if `(T, μ)` satisfies both the
degree-two three-variable Frobenius-Amitsur trace identity and the essential conjugate-self-dual
polarization law `T (c g) = μ g * T g⁻¹` at every classical point `z : ι`, then both identities
hold identically in `R` and at every boundary specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.polarized_pseudorep2_transfer {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L] [Group G]
    (F : SeparatingPointFamily ι R S) (y : R →+* L) (T μ : G → R) (c : G → G)
    (htrace : ∀ (z : ι) (g₁ g₂ g₃ : G),
      frobeniusTraceDefect2 (fun g ↦ F.evalAt z (T g)) g₁ g₂ g₃ = 0)
    (hpol : ∀ (z : ι) (g : G),
      F.evalAt z (T (c g)) = F.evalAt z (μ g) * F.evalAt z (T g⁻¹)) :
    (∀ g₁ g₂ g₃ : G, frobeniusTraceDefect2 T g₁ g₂ g₃ = 0) ∧
      (∀ g : G, T (c g) = μ g * T g⁻¹) ∧
      (∀ g₁ g₂ g₃ : G, frobeniusTraceDefect2 (fun g ↦ y (T g)) g₁ g₂ g₃ = 0) ∧
      (∀ g : G, y (T (c g)) = y (μ g) * y (T g⁻¹)) :=
  ⟨fun g₁ g₂ g₃ ↦ F.frobenius_trace_id_of_forall_evalAt T (fun z ↦ htrace z g₁ g₂ g₃),
    fun g ↦ F.polarized_trace_of_forall_evalAt T μ c (fun z ↦ hpol z g),
    fun g₁ g₂ g₃ ↦ F.boundary_frobenius_trace_id_of_forall_evalAt y T (fun z ↦ htrace z g₁ g₂ g₃),
    fun g ↦ F.boundary_polarized_trace_of_forall_evalAt y T μ c (fun z ↦ hpol z g)⟩

/-- The formal quadratic characteristic polynomial `X ^ 2 - C (T g) * X + C (D g) : Polynomial R`
associated to trace and determinant functions `T, D : G → R`. -/
noncomputable def degTwoCharPoly {G R : Type*} [CommRing R]
    (T D : G → R) (g : G) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C (T g) * Polynomial.X + Polynomial.C (D g)

/-- Specialization of `degTwoCharPoly` along any ring homomorphism `φ : R →+* L`. -/
theorem map_degTwoCharPoly {G R L : Type*} [CommRing R] [CommRing L]
    (φ : R →+* L) (T D : G → R) (g : G) :
    Polynomial.map φ (degTwoCharPoly T D g) =
      degTwoCharPoly (fun x ↦ φ (T x)) (fun x ↦ φ (D x)) g := by
  simp only [degTwoCharPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

/-- **Quadratic Hecke-Frobenius characteristic-polynomial transfer**: if a family of polynomials
`P : G → Polynomial R` specializes at every classical point `z : ι` to
`X ^ 2 - C (T_z g) * X + C (D_z g)`, then `P g = degTwoCharPoly T D g` in `Polynomial R` and at
every boundary specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.degTwoCharPoly_transfer {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    (F : SeparatingPointFamily ι R S) (y : R →+* L)
    (P : G → Polynomial R) (T D : G → R) {g : G}
    (hchar : ∀ z : ι,
      Polynomial.map (F.evalAt z) (P g) =
        degTwoCharPoly (fun x ↦ F.evalAt z (T x)) (fun x ↦ F.evalAt z (D x)) g) :
    P g = degTwoCharPoly T D g ∧
      Polynomial.map y (P g) = degTwoCharPoly (fun x ↦ y (T x)) (fun x ↦ y (D x)) g := by
  have hglobal : P g = degTwoCharPoly T D g := by
    refine F.poly_ext_of_forall_evalAt (fun z ↦ ?_)
    rw [hchar z, map_degTwoCharPoly]
  refine ⟨hglobal, ?_⟩
  rw [hglobal, map_degTwoCharPoly]

/-- Entrywise specialization `Matrix.map φ` commutes with polynomial evaluation `Polynomial.aeval`
on square matrices over commutative rings. -/
theorem aeval_matrix_map {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
    (φ : R →+* S) (P : Polynomial R) (M : Matrix n n R) :
    (Polynomial.aeval (M.map φ)) (Polynomial.map φ P) = (Polynomial.aeval M P).map φ := by
  have hcomp : φ.mapMatrix.comp (algebraMap R (Matrix n n R)) =
      (algebraMap S (Matrix n n S)).comp φ := by
    ext r i j
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one]
    · simp only [hij, ↓reduceIte, mul_zero, map_zero]
  calc
    (Polynomial.aeval (M.map φ)) (Polynomial.map φ P)
        = Polynomial.eval₂ ((algebraMap S (Matrix n n S)).comp φ) (φ.mapMatrix M) P := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.mapMatrix_apply]
    _ = Polynomial.eval₂ (φ.mapMatrix.comp (algebraMap R (Matrix n n R))) (φ.mapMatrix M) P := by
          rw [hcomp]
    _ = φ.mapMatrix (Polynomial.aeval M P) := by
          rw [Polynomial.aeval_def, ← Polynomial.hom_eval₂]
    _ = (Polynomial.aeval M P).map φ := rfl

/-- **Characteristic-polynomial identity transfer**: if `P : Polynomial R` matches the matrix
characteristic polynomial `(M.map (F.evalAt z)).charpoly` at every classical point `z : ι`, then
`P = M.charpoly` in `Polynomial R` and `Polynomial.map y P = (M.map y).charpoly` at every boundary
specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.charpoly_eq_of_forall_evalAt {ι R L n : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [Fintype n] [DecidableEq n]
    (F : SeparatingPointFamily ι R S) (y : R →+* L)
    (P : Polynomial R) (M : Matrix n n R)
    (hchar : ∀ z : ι, Polynomial.map (F.evalAt z) P = (M.map (F.evalAt z)).charpoly) :
    P = M.charpoly ∧ Polynomial.map y P = (M.map y).charpoly := by
  have hglobal : P = M.charpoly := by
    refine F.poly_ext_of_forall_evalAt (fun z ↦ ?_)
    rw [hchar z, Matrix.charpoly_map]
  refine ⟨hglobal, ?_⟩
  rw [hglobal, Matrix.charpoly_map]

/-- **Cayley-Hamilton polynomial annihilation transfer**: if a polynomial `P : Polynomial R`
annihilates `M.map (F.evalAt z)` at every classical point `z : ι`, then `Polynomial.aeval M P = 0`
in `Matrix n n R` and `(Polynomial.aeval (M.map y)) (Polynomial.map y P) = 0` at every boundary
specialization `y : R →+* L`. -/
theorem SeparatingPointFamily.cayley_hamilton_of_forall_evalAt {ι R L n : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [Fintype n] [DecidableEq n]
    (F : SeparatingPointFamily ι R S) (y : R →+* L)
    (P : Polynomial R) (M : Matrix n n R)
    (hann : ∀ z : ι, (Polynomial.aeval (M.map (F.evalAt z))) (Polynomial.map (F.evalAt z) P) = 0) :
    Polynomial.aeval M P = 0 ∧ (Polynomial.aeval (M.map y)) (Polynomial.map y P) = 0 := by
  have hglobal : Polynomial.aeval M P = 0 := by
    refine F.matrix_eq_zero_of_forall_evalAt (fun z ↦ ?_)
    rw [← aeval_matrix_map, hann z]
  refine ⟨hglobal, ?_⟩
  rw [aeval_matrix_map, hglobal, Matrix.map_zero _ (map_zero y)]

/-- **Combined characteristic-polynomial and Cayley-Hamilton transfer**: if an interpolated
polynomial `P : Polynomial R` agrees with `(M.map (F.evalAt z)).charpoly` at every classical point
`z : ι`, then `P = M.charpoly`, `Polynomial.aeval M P = 0`, and at every boundary specialization
`y : R →+* L` both `Polynomial.map y P = (M.map y).charpoly` and
`(Polynomial.aeval (M.map y)) (Polynomial.map y P) = 0` hold. -/
theorem SeparatingPointFamily.charpoly_and_cayley_hamilton_transfer {ι R L n : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [Fintype n] [DecidableEq n]
    (F : SeparatingPointFamily ι R S) (y : R →+* L)
    (P : Polynomial R) (M : Matrix n n R)
    (hchar : ∀ z : ι, Polynomial.map (F.evalAt z) P = (M.map (F.evalAt z)).charpoly) :
    P = M.charpoly ∧
      Polynomial.map y P = (M.map y).charpoly ∧
      Polynomial.aeval M P = 0 ∧
      (Polynomial.aeval (M.map y)) (Polynomial.map y P) = 0 := by
  rcases F.charpoly_eq_of_forall_evalAt y P M hchar with ⟨hP, hyP⟩
  have hann : ∀ z : ι,
      (Polynomial.aeval (M.map (F.evalAt z))) (Polynomial.map (F.evalAt z) P) = 0 := by
    intro z
    rw [hchar z]
    exact Matrix.aeval_self_charpoly (M.map (F.evalAt z))
  rcases F.cayley_hamilton_of_forall_evalAt y P M hann with ⟨hCH, hyCH⟩
  exact ⟨hP, hyP, hCH, hyCH⟩

/-! ### 4. Closure Operations and Reducedness Consequences -/

/-- The tautological singleton `SeparatingPointFamily` on any commutative ring `R`. -/
def SeparatingPointFamily.id (R : Type*) [CommRing R] :
    SeparatingPointFamily PUnit R (fun _ ↦ R) where
  evalAt _ := RingHom.id R
  eq_zero_of_forall_evalAt _ hf := hf PUnit.unit

/-- **Superset monotonicity along an index map**: if `e : ι → κ` embeds or maps a classical index
type `ι` into a larger index type `κ` compatibly with `evalκ : ∀ w : κ, R →+* T w`, then
separation transfers from `ι` to `κ`. -/
def SeparatingPointFamily.extendAlong {ι κ R : Type*} {T : κ → Type*}
    [CommRing R] [∀ w, CommRing (T w)] (e : ι → κ) (evalκ : ∀ w : κ, R →+* T w)
    (F : SeparatingPointFamily ι R (fun z ↦ T (e z)))
    (heval : ∀ z : ι, evalκ (e z) = F.evalAt z) :
    SeparatingPointFamily κ R T where
  evalAt := evalκ
  eq_zero_of_forall_evalAt f hf :=
    F.eq_zero_of_forall_evalAt f (fun z ↦ by rw [← heval z, hf (e z)])

/-- **Superset monotonicity along an embedding `ι ↪ κ`**: specialization separation is preserved
whenever a separating family `ι` is enlarged along an injection `e : ι ↪ κ`. -/
def SeparatingPointFamily.monoEmbedding {ι κ R : Type*} {T : κ → Type*}
    [CommRing R] [∀ w, CommRing (T w)] (e : ι ↪ κ) (evalκ : ∀ w : κ, R →+* T w)
    (F : SeparatingPointFamily ι R (fun z ↦ T (e z)))
    (heval : ∀ z : ι, evalκ (e z) = F.evalAt z) :
    SeparatingPointFamily κ R T :=
  SeparatingPointFamily.extendAlong e evalκ F heval

/-- **Subset-to-superset monotonicity**: if `Z₁ ⊆ Z₂` are subsets of an ambient weight or point
space `X` and `Z₁` already separates `R`, then `Z₂` also separates `R`. -/
def SeparatingPointFamily.monoSubset {X R : Type*} {S : X → Type*}
    [CommRing R] [∀ x, CommRing (S x)] {Z₁ Z₂ : Set X} (hsub : Z₁ ⊆ Z₂)
    (eval : ∀ x : X, R →+* S x)
    (F : SeparatingPointFamily Z₁ R (fun z ↦ S z.1))
    (heval : ∀ z : Z₁, eval z.1 = F.evalAt z) :
    SeparatingPointFamily Z₂ R (fun z ↦ S z.1) :=
  SeparatingPointFamily.extendAlong (Set.inclusion hsub) (fun z ↦ eval z.1) F heval

/-- **Composition of `SeparatingPointFamily` towers**: if `F` separates `R` via specializations into
`S z` (`z : ι`) and for each `z : ι` a family `G z` separates `S z` via specializations into
`T z w` (`w : κ z`), then the composite family indexed by `Σ z : ι, κ z` separates `R`. -/
def SeparatingPointFamily.comp {ι : Type*} {κ : ι → Type*} {R : Type*}
    {S : ι → Type*} {T : ∀ z : ι, κ z → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [∀ z w, CommRing (T z w)]
    (F : SeparatingPointFamily ι R S)
    (G : ∀ z : ι, SeparatingPointFamily (κ z) (S z) (T z)) :
    SeparatingPointFamily (Σ z : ι, κ z) R (fun p ↦ T p.1 p.2) where
  evalAt p := ((G p.1).evalAt p.2).comp (F.evalAt p.1)
  eq_zero_of_forall_evalAt f hf :=
    F.eq_zero_of_forall_evalAt f (fun z ↦
      (G z).eq_zero_of_forall_evalAt (F.evalAt z f) (fun w ↦ hf ⟨z, w⟩))

@[scoped simp]
theorem SeparatingPointFamily.comp_evalAt {ι : Type*} {κ : ι → Type*} {R : Type*}
    {S : ι → Type*} {T : ∀ z : ι, κ z → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [∀ z w, CommRing (T z w)]
    (F : SeparatingPointFamily ι R S)
    (G : ∀ z : ι, SeparatingPointFamily (κ z) (S z) (T z))
    (p : Σ z : ι, κ z) :
    (F.comp G).evalAt p = ((G p.1).evalAt p.2).comp (F.evalAt p.1) :=
  rfl

/-- **Pullback along an injective ring homomorphism**: if `φ : R₀ →+* R` is injective (for instance
a Hecke subalgebra inside an ambient reduced eigenvariety algebra `R`), any `SeparatingPointFamily`
on `R` pulls back to a `SeparatingPointFamily` on `R₀`. -/
def SeparatingPointFamily.comapOfInjective {ι R₀ R : Type*} {S : ι → Type*}
    [CommRing R₀] [CommRing R] [∀ z, CommRing (S z)]
    {φ : R₀ →+* R} (hφ : Function.Injective φ) (F : SeparatingPointFamily ι R S) :
    SeparatingPointFamily ι R₀ S where
  evalAt z := (F.evalAt z).comp φ
  eq_zero_of_forall_evalAt f hf := by
    apply hφ
    rw [map_zero]
    exact F.eq_zero_of_forall_evalAt (φ f) hf

/-- **Direct product of separating families**: separating point families on `R₁` and `R₂` valued
in a common residue ring `S` assemble into a separating point family on `R₁ × R₂` indexed by
`ι₁ ⊕ ι₂`. -/
def SeparatingPointFamily.prod {ι₁ ι₂ R₁ R₂ S : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing S]
    (F₁ : SeparatingPointFamily ι₁ R₁ (fun _ ↦ S))
    (F₂ : SeparatingPointFamily ι₂ R₂ (fun _ ↦ S)) :
    SeparatingPointFamily (ι₁ ⊕ ι₂) (R₁ × R₂) (fun _ ↦ S) where
  evalAt
    | Sum.inl z => (F₁.evalAt z).comp (RingHom.fst R₁ R₂)
    | Sum.inr w => (F₂.evalAt w).comp (RingHom.snd R₁ R₂)
  eq_zero_of_forall_evalAt f hf := by
    ext
    · exact F₁.eq_zero_of_forall_evalAt f.1 (fun z ↦ hf (Sum.inl z))
    · exact F₂.eq_zero_of_forall_evalAt f.2 (fun w ↦ hf (Sum.inr w))

/-- **Nilpotent vanishing under reduced specializations**: if every target ring `S z` is reduced
(`IsReduced (S z)`), then `f ^ n = 0` in `R` implies `f = 0`. -/
theorem SeparatingPointFamily.eq_zero_of_pow_eq_zero {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [∀ z, IsReduced (S z)]
    (F : SeparatingPointFamily ι R S) {f : R} {n : ℕ} (hpow : f ^ n = 0) :
    f = 0 := by
  refine F.eq_zero_of_forall_evalAt f (fun z ↦ ?_)
  have hzpow : (F.evalAt z f) ^ n = 0 := by
    rw [← map_pow, hpow, map_zero]
  exact IsNilpotent.eq_zero ⟨n, hzpow⟩

/-- Every nilpotent element of `R` vanishes whenever `R` admits a `SeparatingPointFamily` valued in
reduced commutative rings. -/
theorem SeparatingPointFamily.eq_zero_of_isNilpotent {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [∀ z, IsReduced (S z)]
    (F : SeparatingPointFamily ι R S) {f : R} (hnil : IsNilpotent f) :
    f = 0 := by
  rcases hnil with ⟨n, hn⟩
  exact F.eq_zero_of_pow_eq_zero hn

/-- **Reducedness consequence**: if `R` admits a `SeparatingPointFamily` into reduced rings `S z`
(such as residue fields at classical points), then `R` itself MUST be reduced (`IsReduced R`). -/
theorem SeparatingPointFamily.isReduced {ι R : Type*} {S : ι → Type*}
    [CommRing R] [∀ z, CommRing (S z)] [∀ z, IsReduced (S z)]
    (F : SeparatingPointFamily ι R S) :
    IsReduced R :=
  ⟨fun _ hnil ↦ F.eq_zero_of_isNilpotent hnil⟩

/-! ### 5. Concrete Weight-Space Zariski Density and Continuous-Function Producers -/

/-- **Infinite integer locus theorem**: over any characteristic-zero integral domain `K`, a
univariate polynomial `P : Polynomial K` vanishing at `(k : K)` for every `k` in an infinite set
`Z : Set ℤ` vanishes identically. -/
theorem poly_eq_zero_of_infinite_int_locus {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {Z : Set ℤ} (hZ : Z.Infinite) {P : Polynomial K}
    (hP : ∀ k ∈ Z, P.eval (k : K) = 0) :
    P = 0 := by
  by_contra hne
  rcases hZ.exists_subset_card_eq (P.natDegree + 1) with ⟨I, hIZ, hIcard⟩
  let S : Finset K := I.map ⟨Int.cast, Int.cast_injective⟩
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    have hxS : x ∈ S := hx
    rcases Finset.mem_map.mp hxS with ⟨k, hkI, rfl⟩
    exact (Polynomial.mem_roots hne).mpr (hP k (hIZ hkI))
  have hcard : S.card ≤ Multiset.card P.roots := Multiset.card_le_card hsub
  have hroots : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  have hScard : S.card = P.natDegree + 1 := by
    rw [Finset.card_map, hIcard]
  omega

/-- Any infinite set of integers `Z : Set ℤ` defines a `SeparatingPointFamily` on `Polynomial K`
over any characteristic-zero integral domain `K`. -/
noncomputable def infiniteIntLocusSeparating (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    {Z : Set ℤ} (hZ : Z.Infinite) :
    SeparatingPointFamily Z (Polynomial K) (fun _ ↦ K) where
  evalAt z := Polynomial.evalRingHom (z.1 : K)
  eq_zero_of_forall_evalAt _ hP :=
    poly_eq_zero_of_infinite_int_locus hZ (fun k hk ↦ hP ⟨k, hk⟩)

/-- **1D Infinite Dominant Weight Theorem**: for any integer threshold `k₀ : ℤ` and any
characteristic-zero integral domain `K`, if `P : Polynomial K` vanishes at `(k : K)` for every
dominant integer weight `k ≥ k₀`, then `P = 0`. -/
theorem poly_eq_zero_of_eval_ge {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (k₀ : ℤ) {P : Polynomial K} (hP : ∀ k : ℤ, k₀ ≤ k → P.eval (k : K) = 0) :
    P = 0 := by
  by_contra hne
  let I : Finset ℤ := Finset.Ico k₀ (k₀ + (P.natDegree : ℤ) + 1)
  let S : Finset K := I.map ⟨Int.cast, Int.cast_injective⟩
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    have hxS : x ∈ S := hx
    rcases Finset.mem_map.mp hxS with ⟨k, hkI, rfl⟩
    have hk₀ : k₀ ≤ k := (Finset.mem_Ico.mp hkI).1
    exact (Polynomial.mem_roots hne).mpr (hP k hk₀)
  have hcard : S.card ≤ Multiset.card P.roots := Multiset.card_le_card hsub
  have hroots : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  have hScard : S.card = P.natDegree + 1 := by
    rw [Finset.card_map, Int.card_Ico]
    omega
  omega

/-- Two polynomials `P Q : Polynomial K` over a characteristic-zero integral domain `K` agreeing at
all dominant integer weights `k ≥ k₀` are equal. -/
theorem poly_ext_of_eval_ge {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (k₀ : ℤ) {P Q : Polynomial K}
    (hPQ : ∀ k : ℤ, k₀ ≤ k → P.eval (k : K) = Q.eval (k : K)) :
    P = Q := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval_ge k₀ (fun k hk ↦ ?_)
  rw [Polynomial.eval_sub, hPQ k hk, sub_self]

/-- Evaluation homomorphism `Polynomial K →+* K` at a dominant integer weight `k ≥ k₀`. -/
noncomputable def dominantWeightEval {k₀ : ℤ} (K : Type*) [CommRing K]
    (k : {k : ℤ // k₀ ≤ k}) : Polynomial K →+* K :=
  Polynomial.evalRingHom (k.1 : K)

@[scoped simp]
theorem dominantWeightEval_apply {k₀ : ℤ} (K : Type*) [CommRing K]
    (k : {k : ℤ // k₀ ≤ k}) (P : Polynomial K) :
    dominantWeightEval K k P = P.eval (k.1 : K) :=
  rfl

/-- **Ground Producer 1 (`dominantUnivariateLocus`)**: the ray `{k : ℤ // k₀ ≤ k}` of dominant
integer weights forms a verified `SeparatingPointFamily` on `Polynomial K` over any
characteristic-zero integral domain `K` (in particular over any characteristic-zero field). -/
noncomputable def dominantUnivariateLocus (k₀ : ℤ) (K : Type*)
    [CommRing K] [IsDomain K] [CharZero K] :
    SeparatingPointFamily {k : ℤ // k₀ ≤ k} (Polynomial K) (fun _ ↦ K) where
  evalAt k := Polynomial.evalRingHom (k.1 : K)
  eq_zero_of_forall_evalAt _ hP := poly_eq_zero_of_eval_ge k₀ (fun k hk ↦ hP ⟨k, hk⟩)

/-- Bivariate specialization ring homomorphism `Polynomial (Polynomial R) →+* R` evaluating the
inner variable at `x₂` and the outer variable at `x₁`. -/
noncomputable def bivariateEvalRingHom {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Polynomial (Polynomial R) →+* R :=
  (Polynomial.evalRingHom x₁).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x₂))

@[scoped simp]
theorem bivariateEvalRingHom_apply {R : Type*} [CommRing R] (x₁ x₂ : R)
    (P : Polynomial (Polynomial R)) :
    bivariateEvalRingHom x₁ x₂ P = (P.map (Polynomial.evalRingHom x₂)).eval x₁ :=
  rfl

/-- **2D Regular Algebraic Cone Theorem (`bivariate_eq_zero_of_strict_dominant`)**: over any
characteristic-zero integral domain `K`, if a bivariate polynomial `P : Polynomial (Polynomial K)`
vanishes at `(w₁, w₂)` for all regular algebraic dominant integer pairs `w₁ > w₂ ≥ k₀`, then
`P = 0`. -/
theorem bivariate_eq_zero_of_strict_dominant {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] (k₀ : ℤ) {P : Polynomial (Polynomial K)}
    (hP : ∀ w₁ w₂ : ℤ, k₀ ≤ w₂ → w₂ < w₁ →
      (P.map (Polynomial.evalRingHom (w₂ : K))).eval (w₁ : K) = 0) :
    P = 0 := by
  refine (dominantUnivariateLocus k₀ K).poly_eq_zero_of_forall_evalAt (fun w₂ ↦ ?_)
  refine poly_eq_zero_of_eval_ge (w₂.1 + 1) (fun w₁ hw₁ ↦ ?_)
  exact hP w₁ w₂.1 w₂.2 (by omega)

/-- Two bivariate polynomials `P Q : Polynomial (Polynomial K)` agreeing on the entire regular
algebraic Weyl cone `w₁ > w₂ ≥ k₀` are equal. -/
theorem bivariate_ext_of_strict_dominant {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] (k₀ : ℤ) {P Q : Polynomial (Polynomial K)}
    (hPQ : ∀ w₁ w₂ : ℤ, k₀ ≤ w₂ → w₂ < w₁ →
      (P.map (Polynomial.evalRingHom (w₂ : K))).eval (w₁ : K) =
        (Q.map (Polynomial.evalRingHom (w₂ : K))).eval (w₁ : K)) :
    P = Q := by
  rw [← sub_eq_zero]
  refine bivariate_eq_zero_of_strict_dominant k₀ (fun w₁ w₂ hw₂ hw₁ ↦ ?_)
  rw [Polynomial.map_sub, Polynomial.eval_sub, hPQ w₁ w₂ hw₂ hw₁, sub_self]

/-- **Ground Producer 2 (`regularDominantPairLocus`)**: the two-dimensional regular algebraic
dominant weight cone `{w : ℤ × ℤ // k₀ ≤ w.2 ∧ w.2 < w.1}` forms a verified `SeparatingPointFamily`
on `Polynomial (Polynomial K)` over any characteristic-zero integral domain `K`. -/
noncomputable def regularDominantPairLocus (k₀ : ℤ) (K : Type*)
    [CommRing K] [IsDomain K] [CharZero K] :
    SeparatingPointFamily {w : ℤ × ℤ // k₀ ≤ w.2 ∧ w.2 < w.1}
      (Polynomial (Polynomial K)) (fun _ ↦ K) where
  evalAt w := bivariateEvalRingHom (w.1.1 : K) (w.1.2 : K)
  eq_zero_of_forall_evalAt _ hP :=
    bivariate_eq_zero_of_strict_dominant k₀ (fun w₁ w₂ hw₂ hw₁ ↦ hP ⟨(w₁, w₂), ⟨hw₂, hw₁⟩⟩)

/-- A continuous map `f : C(X, R)` into a Hausdorff space `R` with `0` that vanishes on a
topologically dense subset `Z ⊆ X` vanishes identically on `X`. -/
theorem continuousMap_eq_zero_of_eq_zero_on_dense {X R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [Zero R] [T2Space R]
    {Z : Set X} (hZ : Dense Z) {f : C(X, R)} (hf : ∀ z ∈ Z, f z = 0) :
    f = 0 := by
  ext x
  have heq : (f : X → R) = fun _ ↦ (0 : R) :=
    Continuous.ext_on hZ f.continuous continuous_const (fun z hz ↦ hf z hz)
  exact congrFun heq x

/-- **Ground Producer 3 (`continuousDenseEval`)**: evaluation of continuous functions `C(X, R)`
along any topologically `Dense` subset `Z ⊆ X` into a Hausdorff topological commutative ring `R`
forms a `SeparatingPointFamily`. -/
def continuousDenseEval {X R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [CommRing R] [IsTopologicalRing R] [T2Space R]
    {Z : Set X} (hZ : Dense Z) :
    SeparatingPointFamily Z C(X, R) (fun _ ↦ R) where
  evalAt z :=
    { toFun := fun f ↦ f z.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  eq_zero_of_forall_evalAt _ hf :=
    continuousMap_eq_zero_of_eq_zero_on_dense hZ (fun z hz ↦ hf ⟨z, hz⟩)

@[scoped simp]
theorem continuousDenseEval_evalAt_apply {X R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [CommRing R] [IsTopologicalRing R] [T2Space R]
    {Z : Set X} (hZ : Dense Z) (z : Z) (f : C(X, R)) :
    (continuousDenseEval hZ).evalAt z f = f z.1 :=
  rfl

/-! ### 6. Chebotarev Topological Density Uniqueness on Topological Groups -/

/-- A *Chebotarev-dense Frobenius locus* inside a topological space or topological group `G`,
packaging a subset `frobeniusSet : Set G` together with its topological density
`Dense frobeniusSet`. -/
structure ChebotarevDenseSet (G : Type*) [TopologicalSpace G] where
  /-- The subset of distinguished (for instance unramified Frobenius) elements in `G`. -/
  frobeniusSet : Set G
  /-- Topological density of `frobeniusSet` in `G`. -/
  dense : Dense frobeniusSet

/-- **Chebotarev Producer 1 (`univChebotarev`)**: the full ambient space `Set.univ` as a
`ChebotarevDenseSet`. -/
def univChebotarev (G : Type*) [TopologicalSpace G] : ChebotarevDenseSet G where
  frobeniusSet := Set.univ
  dense := dense_univ

@[scoped simp]
theorem univChebotarev_frobeniusSet (G : Type*) [TopologicalSpace G] :
    (univChebotarev G).frobeniusSet = Set.univ :=
  rfl

/-- **Chebotarev Producer 2 (`ratInReal`)**: the image `Set.range (Rat.cast : ℚ → ℝ)` of the
additive subgroup `ℚ` inside `ℝ` as a concrete `ChebotarevDenseSet ℝ`. -/
def ratInReal : ChebotarevDenseSet ℝ where
  frobeniusSet := Set.range (Rat.cast : ℚ → ℝ)
  dense := Rat.denseRange_cast

@[scoped simp]
theorem ratInReal_frobeniusSet :
    ratInReal.frobeniusSet = Set.range (Rat.cast : ℚ → ℝ) :=
  rfl

/-- **Chebotarev Producer 3 (`ofDenseRange`)**: any map `φ : α → G` with dense range (for example
the inclusion of a dense subgroup or Frobenius enumeration) induces a `ChebotarevDenseSet G`. -/
def ChebotarevDenseSet.ofDenseRange {α G : Type*} [TopologicalSpace G]
    (φ : α → G) (hφ : DenseRange φ) : ChebotarevDenseSet G where
  frobeniusSet := Set.range φ
  dense := hφ

/-- **Chebotarev Producer 4 (`mapOfDenseRange`)**: pushing forward a `ChebotarevDenseSet G` along
a continuous map `f : G → H` with dense range (such as a quotient or restriction homomorphism
between profinite Galois groups) yields a `ChebotarevDenseSet H`. -/
def ChebotarevDenseSet.mapOfDenseRange {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (C : ChebotarevDenseSet G) {f : G → H} (hf : Continuous f) (hd : DenseRange f) :
    ChebotarevDenseSet H where
  frobeniusSet := f '' C.frobeniusSet
  dense := hd.dense_image hf C.dense

/-- Direct product `C₁.frobeniusSet ×ˢ C₂.frobeniusSet` of two Chebotarev-dense sets. -/
def ChebotarevDenseSet.prod {G₁ G₂ : Type*} [TopologicalSpace G₁] [TopologicalSpace G₂]
    (C₁ : ChebotarevDenseSet G₁) (C₂ : ChebotarevDenseSet G₂) :
    ChebotarevDenseSet (G₁ × G₂) where
  frobeniusSet := C₁.frobeniusSet ×ˢ C₂.frobeniusSet
  dense := C₁.dense.prod C₂.dense

@[scoped simp]
theorem ChebotarevDenseSet.prod_frobeniusSet {G₁ G₂ : Type*}
    [TopologicalSpace G₁] [TopologicalSpace G₂]
    (C₁ : ChebotarevDenseSet G₁) (C₂ : ChebotarevDenseSet G₂) :
    (C₁.prod C₂).frobeniusSet = C₁.frobeniusSet ×ˢ C₂.frobeniusSet :=
  rfl

/-- **Chebotarev continuous trace uniqueness (`continuous_trace_unique_of_eq_on_frobenius`)**: two
continuous maps `T₁ T₂ : G → R` into a Hausdorff space `R` agreeing on `C.frobeniusSet` are equal
on all of `G`. -/
theorem ChebotarevDenseSet.continuous_trace_unique_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [TopologicalSpace R] [T2Space R]
    (C : ChebotarevDenseSet G) {T₁ T₂ : G → R}
    (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (heq : ∀ g ∈ C.frobeniusSet, T₁ g = T₂ g) :
    T₁ = T₂ :=
  Continuous.ext_on C.dense hT₁ hT₂ heq

/-- Pointwise form of Chebotarev continuous uniqueness on `G`. -/
theorem ChebotarevDenseSet.continuous_trace_eq_apply_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [TopologicalSpace R] [T2Space R]
    (C : ChebotarevDenseSet G) {T₁ T₂ : G → R}
    (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (heq : ∀ g ∈ C.frobeniusSet, T₁ g = T₂ g) (g : G) :
    T₁ g = T₂ g :=
  congrFun (C.continuous_trace_unique_of_eq_on_frobenius hT₁ hT₂ heq) g

/-- **Chebotarev polarized trace extension (`continuous_polarized_trace_of_eq_on_frobenius`)**:
on a topological group `G` and Hausdorff topological commutative ring `R`, if `c : G → G` and
`T, μ : G → R` are continuous and `T (c g) = μ g * T g⁻¹` holds for every `g ∈ C.frobeniusSet`,
then `T (c g) = μ g * T g⁻¹` holds for ALL `g : G`. -/
theorem ChebotarevDenseSet.continuous_polarized_trace_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace R] [CommRing R] [IsTopologicalRing R] [T2Space R]
    (C : ChebotarevDenseSet G) {c : G → G} {T μ : G → R}
    (hc : Continuous c) (hT : Continuous T) (hμ : Continuous μ)
    (hfrob : ∀ g ∈ C.frobeniusSet, T (c g) = μ g * T g⁻¹) :
    ∀ g : G, T (c g) = μ g * T g⁻¹ := by
  have hL : Continuous (fun g : G ↦ T (c g)) := hT.comp hc
  have hR : Continuous (fun g : G ↦ μ g * T g⁻¹) :=
    hμ.mul (hT.comp continuous_inv)
  exact C.continuous_trace_eq_apply_of_eq_on_frobenius hL hR hfrob

/-- **Chebotarev centrality extension**: on a topological monoid `G` with continuous multiplication,
a continuous function `T : G → R` into a Hausdorff space `R` satisfying `T (g * h) = T (h * g)` on
`C.frobeniusSet × C.frobeniusSet` is central on all of `G`. -/
theorem ChebotarevDenseSet.continuous_central_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [TopologicalSpace R] [T2Space R]
    (C : ChebotarevDenseSet G) {T : G → R} (hT : Continuous T)
    (hfrob : ∀ g ∈ C.frobeniusSet, ∀ h ∈ C.frobeniusSet, T (g * h) = T (h * g)) :
    ∀ g h : G, T (g * h) = T (h * g) := by
  intro g h
  have hL : Continuous (fun p : G × G ↦ T (p.1 * p.2)) := hT.comp continuous_mul
  have hR : Continuous (fun p : G × G ↦ T (p.2 * p.1)) :=
    hT.comp (continuous_snd.mul continuous_fst)
  exact (C.prod C).continuous_trace_eq_apply_of_eq_on_frobenius hL hR
    (fun p hp ↦ hfrob p.1 hp.1 p.2 hp.2) (g, h)

/-- **Chebotarev multiplicativity extension**: if `D : G → R` is continuous into a Hausdorff
topological commutative ring `R` and satisfies `D (g * h) = D g * D h` for all
`g, h ∈ C.frobeniusSet`, then `D (g * h) = D g * D h` holds for all `g, h : G`. -/
theorem ChebotarevDenseSet.continuous_mul_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [TopologicalSpace R] [CommRing R] [IsTopologicalRing R] [T2Space R]
    (C : ChebotarevDenseSet G) {D : G → R} (hD : Continuous D)
    (hfrob : ∀ g ∈ C.frobeniusSet, ∀ h ∈ C.frobeniusSet, D (g * h) = D g * D h) :
    ∀ g h : G, D (g * h) = D g * D h := by
  intro g h
  have hL : Continuous (fun p : G × G ↦ D (p.1 * p.2)) := hD.comp continuous_mul
  have hR : Continuous (fun p : G × G ↦ D p.1 * D p.2) :=
    (hD.comp continuous_fst).mul (hD.comp continuous_snd)
  exact (C.prod C).continuous_trace_eq_apply_of_eq_on_frobenius hL hR
    (fun p hp ↦ hfrob p.1 hp.1 p.2 hp.2) (g, h)

/-- **Chebotarev three-variable Frobenius-Amitsur trace extension**: if `T : G → R` is continuous
into a Hausdorff topological commutative ring `R` and `frobeniusTraceDefect2 T g₁ g₂ g₃ = 0` holds
for all `g₁, g₂, g₃ ∈ C.frobeniusSet`, then `frobeniusTraceDefect2 T g₁ g₂ g₃ = 0` holds on all of
`G × G × G`. -/
theorem ChebotarevDenseSet.continuous_frobenius_trace_id_of_eq_on_frobenius {G R : Type*}
    [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [TopologicalSpace R] [CommRing R] [IsTopologicalRing R] [T2Space R]
    (C : ChebotarevDenseSet G) {T : G → R} (hT : Continuous T)
    (hfrob : ∀ g₁ ∈ C.frobeniusSet, ∀ g₂ ∈ C.frobeniusSet, ∀ g₃ ∈ C.frobeniusSet,
      frobeniusTraceDefect2 T g₁ g₂ g₃ = 0) :
    ∀ g₁ g₂ g₃ : G, frobeniusTraceDefect2 T g₁ g₂ g₃ = 0 := by
  intro g₁ g₂ g₃
  let C₃ : ChebotarevDenseSet ((G × G) × G) := (C.prod C).prod C
  have hc1 : Continuous (fun p : (G × G) × G ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hc2 : Continuous (fun p : (G × G) × G ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hc3 : Continuous (fun p : (G × G) × G ↦ p.2) := continuous_snd
  have hdef : Continuous (fun p : (G × G) × G ↦ frobeniusTraceDefect2 T p.1.1 p.1.2 p.2) := by
    simp only [frobeniusTraceDefect2]
    exact (((((hT.comp hc1).mul (hT.comp hc2)).mul (hT.comp hc3)).sub
      ((hT.comp (hc1.mul hc2)).mul (hT.comp hc3))).sub
      ((hT.comp (hc1.mul hc3)).mul (hT.comp hc2))).sub
      ((hT.comp hc1).mul (hT.comp (hc2.mul hc3)))
      |>.add (hT.comp ((hc1.mul hc2).mul hc3))
      |>.add (hT.comp ((hc1.mul hc3).mul hc2))
  exact C₃.continuous_trace_eq_apply_of_eq_on_frobenius hdef continuous_const
    (fun p hp ↦ hfrob p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2) ((g₁, g₂), g₃)

/-! ### 7. Two-Axis Chebotarev-and-Zariski Synthesis to Boundary Specializations -/

/-- **Two-axis polarized trace extension to boundary points**: suppose `F` is a separating family
of classical specializations into Hausdorff topological commutative rings `S z`, `C` is a
Chebotarev-dense Frobenius locus in a topological group `G`, and at every classical point `z : ι`
the specialized functions `g ↦ F.evalAt z (T g)` and `g ↦ F.evalAt z (μ g)` are continuous and
satisfy `T_z (c g) = μ_z g * T_z g⁻¹` solely on `C.frobeniusSet`. Then `T (c g) = μ g * T g⁻¹`
holds for ALL `g : G` in `R` and at EVERY non-classical or boundary specialization `y : R →+* L`. -/
theorem chebotarev_zariski_polarized_boundary_transfer {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [∀ z, TopologicalSpace (S z)] [∀ z, IsTopologicalRing (S z)] [∀ z, T2Space (S z)]
    (F : SeparatingPointFamily ι R S) (C : ChebotarevDenseSet G) (y : R →+* L)
    {c : G → G} (hc : Continuous c) (T μ : G → R)
    (hT_cont : ∀ z : ι, Continuous (fun g ↦ F.evalAt z (T g)))
    (hμ_cont : ∀ z : ι, Continuous (fun g ↦ F.evalAt z (μ g)))
    (hfrob : ∀ z : ι, ∀ g ∈ C.frobeniusSet,
      F.evalAt z (T (c g)) = F.evalAt z (μ g) * F.evalAt z (T g⁻¹)) :
    (∀ g : G, T (c g) = μ g * T g⁻¹) ∧
      (∀ g : G, y (T (c g)) = y (μ g) * y (T g⁻¹)) := by
  have hclass : ∀ (z : ι) (g : G),
      F.evalAt z (T (c g)) = F.evalAt z (μ g) * F.evalAt z (T g⁻¹) :=
    fun z ↦ C.continuous_polarized_trace_of_eq_on_frobenius hc (hT_cont z) (hμ_cont z) (hfrob z)
  exact ⟨fun g ↦ F.polarized_trace_of_forall_evalAt T μ c (fun z ↦ hclass z g),
    fun g ↦ F.boundary_polarized_trace_of_forall_evalAt y T μ c (fun z ↦ hclass z g)⟩

/-- **Two-axis Frobenius-Amitsur pseudorepresentation extension to boundary points**: continuity at
classical points `z : ι` plus vanishing of `frobeniusTraceDefect2` on `C.frobeniusSet` at classical
points implies vanishing of `frobeniusTraceDefect2` on all of `G × G × G` in `R` and at every
boundary specialization `y : R →+* L`. -/
theorem chebotarev_zariski_frobenius_trace_boundary_transfer {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [∀ z, TopologicalSpace (S z)] [∀ z, IsTopologicalRing (S z)] [∀ z, T2Space (S z)]
    (F : SeparatingPointFamily ι R S) (C : ChebotarevDenseSet G) (y : R →+* L)
    (T : G → R) (hT_cont : ∀ z : ι, Continuous (fun g ↦ F.evalAt z (T g)))
    (hfrob : ∀ z : ι, ∀ g₁ ∈ C.frobeniusSet, ∀ g₂ ∈ C.frobeniusSet, ∀ g₃ ∈ C.frobeniusSet,
      frobeniusTraceDefect2 (fun g ↦ F.evalAt z (T g)) g₁ g₂ g₃ = 0) :
    (∀ g₁ g₂ g₃ : G, frobeniusTraceDefect2 T g₁ g₂ g₃ = 0) ∧
      (∀ g₁ g₂ g₃ : G, frobeniusTraceDefect2 (fun g ↦ y (T g)) g₁ g₂ g₃ = 0) := by
  have hclass : ∀ (z : ι) (g₁ g₂ g₃ : G),
      frobeniusTraceDefect2 (fun g ↦ F.evalAt z (T g)) g₁ g₂ g₃ = 0 :=
    fun z ↦ C.continuous_frobenius_trace_id_of_eq_on_frobenius (hT_cont z) (hfrob z)
  exact ⟨fun g₁ g₂ g₃ ↦ F.frobenius_trace_id_of_forall_evalAt T (fun z ↦ hclass z g₁ g₂ g₃),
    fun g₁ g₂ g₃ ↦ F.boundary_frobenius_trace_id_of_forall_evalAt y T (fun z ↦ hclass z g₁ g₂ g₃)⟩

/-- **Two-axis determinant `MonoidHom` extension to boundary points**: if `D : G → R` is continuous
at every classical point `z : ι`, maps `1` to `1` at `z`, and is multiplicative on
`C.frobeniusSet × C.frobeniusSet` at `z`, then any boundary specialization `y : R →+* L` promotes
`g ↦ y (D g)` to a global monoid homomorphism `G →* L`. -/
def chebotarevZariskiBoundaryMonoidHom {ι R L G : Type*}
    {S : ι → Type*} [CommRing R] [∀ z, CommRing (S z)] [CommRing L]
    [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [∀ z, TopologicalSpace (S z)] [∀ z, IsTopologicalRing (S z)] [∀ z, T2Space (S z)]
    (F : SeparatingPointFamily ι R S) (C : ChebotarevDenseSet G) (y : R →+* L)
    (D : G → R) (hD_cont : ∀ z : ι, Continuous (fun g ↦ F.evalAt z (D g)))
    (h1 : ∀ z : ι, F.evalAt z (D 1) = 1)
    (hfrob : ∀ z : ι, ∀ g ∈ C.frobeniusSet, ∀ h ∈ C.frobeniusSet,
      F.evalAt z (D (g * h)) = F.evalAt z (D g) * F.evalAt z (D h)) :
    G →* L :=
  F.boundaryMonoidHom y D h1
    (fun z ↦ C.continuous_mul_of_eq_on_frobenius (hD_cont z) (hfrob z))

/-! ### 8. Sharpness Counterexamples -/

/-- The explicit monic vanishing polynomial `∏ z ∈ Z, (X - C (z : ℚ))` attached to any finite
classical locus `Z : Finset ℤ`. -/
noncomputable def vanishingPoly (Z : Finset ℤ) : Polynomial ℚ :=
  ∏ z ∈ Z, (Polynomial.X - Polynomial.C (z : ℚ))

/-- `vanishingPoly Z` is monic for every finite set `Z : Finset ℤ`. -/
theorem vanishingPoly_monic (Z : Finset ℤ) : (vanishingPoly Z).Monic :=
  Polynomial.monic_prod_of_monic Z (fun z ↦ Polynomial.X - Polynomial.C (z : ℚ))
    (fun z _ ↦ Polynomial.monic_X_sub_C (z : ℚ))

/-- `vanishingPoly Z` is nonzero in `Polynomial ℚ` for every finite set `Z : Finset ℤ`. -/
theorem vanishingPoly_ne_zero (Z : Finset ℤ) : vanishingPoly Z ≠ 0 :=
  (vanishingPoly_monic Z).ne_zero

/-- `vanishingPoly Z` vanishes upon evaluation at `(z : ℚ)` for every `z ∈ Z`. -/
theorem vanishingPoly_eval_eq_zero_of_mem {Z : Finset ℤ} {z : ℤ} (hz : z ∈ Z) :
    (vanishingPoly Z).eval (z : ℚ) = 0 := by
  rw [vanishingPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero hz ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- `vanishingPoly Z` is nonzero upon evaluation at `(z₀ : ℚ)` for every integer `z₀ ∉ Z`. -/
theorem vanishingPoly_eval_ne_zero_of_notMem {Z : Finset ℤ} {z₀ : ℤ} (hz₀ : z₀ ∉ Z) :
    (vanishingPoly Z).eval (z₀ : ℚ) ≠ 0 := by
  rw [vanishingPoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro z hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  intro heq
  exact hz₀ (Int.cast_injective heq ▸ hz)

/-- Explicit deformed map `Multiplicative ℤ → Polynomial ℚ` defined by
`g ↦ 1 + C (m * (m - 1)) * vanishingPoly Z` where `m = Multiplicative.toAdd g : ℤ`, which reduces
to the trivial character `1` at every `z ∈ Z` yet fails multiplicativity outside `Z`. -/
noncomputable def deformedDetFake (Z : Finset ℤ) (g : Multiplicative ℤ) : Polynomial ℚ :=
  let m : ℚ := ((Multiplicative.toAdd g : ℤ) : ℚ)
  1 + Polynomial.C (m * (m - 1)) * vanishingPoly Z

/-- At every point `z ∈ Z` of a finite locus, `deformedDetFake Z` specializes identically to `1`. -/
theorem deformedDetFake_eval_mem_eq_one {Z : Finset ℤ} {z : ℤ} (hz : z ∈ Z)
    (g : Multiplicative ℤ) :
    (deformedDetFake Z g).eval (z : ℚ) = 1 := by
  simp only [deformedDetFake, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, vanishingPoly_eval_eq_zero_of_mem hz, mul_zero, add_zero]

/-- At every point `z ∈ Z`, the specialization of `deformedDetFake Z` is unital and strictly
multiplicative on `Multiplicative ℤ`. -/
theorem deformedDetFake_eval_mem_mul {Z : Finset ℤ} {z : ℤ} (hz : z ∈ Z)
    (g h : Multiplicative ℤ) :
    (deformedDetFake Z 1).eval (z : ℚ) = 1 ∧
      (deformedDetFake Z (g * h)).eval (z : ℚ) =
        (deformedDetFake Z g).eval (z : ℚ) * (deformedDetFake Z h).eval (z : ℚ) := by
  simp only [deformedDetFake_eval_mem_eq_one hz, mul_one, and_self]

/-- At any integer weight `z₀ ∉ Z`, `deformedDetFake Z` fails multiplicativity on
`Multiplicative.ofAdd (1 : ℤ)`. -/
theorem deformedDetFake_not_mul_at_outside {Z : Finset ℤ} {z₀ : ℤ} (hz₀ : z₀ ∉ Z) :
    (deformedDetFake Z (Multiplicative.ofAdd (1 + 1))).eval (z₀ : ℚ) ≠
      (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) *
        (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) := by
  have hne : (vanishingPoly Z).eval (z₀ : ℚ) ≠ 0 := vanishingPoly_eval_ne_zero_of_notMem hz₀
  simp only [deformedDetFake, toAdd_ofAdd, Int.cast_add, Int.cast_one, sub_self, mul_zero,
    map_zero, zero_mul, add_zero, Polynomial.eval_one, mul_one, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  intro h
  have hzero : (vanishingPoly Z).eval (z₀ : ℚ) = 0 := by
    norm_num at h
    exact h
  exact hne hzero

/-- **Sharpness Theorem 1 (`finite_classical_locus_not_separating`)**: for ANY finite set
`Z : Finset ℤ` and any `z₀ ∉ Z`, the monic polynomial `vanishingPoly Z` is nonzero yet vanishes on
`Z`, and the deformed determinant `deformedDetFake Z : Multiplicative ℤ → Polynomial ℚ` is unital
and multiplicative at every `z ∈ Z` yet fails multiplicativity both at `z₀` and globally in
`Polynomial ℚ`. -/
theorem finite_classical_locus_not_separating (Z : Finset ℤ) {z₀ : ℤ} (hz₀ : z₀ ∉ Z) :
    (vanishingPoly Z).Monic ∧
      vanishingPoly Z ≠ 0 ∧
      (∀ z ∈ Z, (vanishingPoly Z).eval (z : ℚ) = 0) ∧
      (∀ z ∈ Z, (deformedDetFake Z 1).eval (z : ℚ) = 1 ∧
        ∀ g h : Multiplicative ℤ,
          (deformedDetFake Z (g * h)).eval (z : ℚ) =
            (deformedDetFake Z g).eval (z : ℚ) * (deformedDetFake Z h).eval (z : ℚ)) ∧
      (deformedDetFake Z (Multiplicative.ofAdd (1 + 1))).eval (z₀ : ℚ) ≠
        (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) *
          (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) :=
  ⟨vanishingPoly_monic Z,
    vanishingPoly_ne_zero Z,
    fun _ hz ↦ vanishingPoly_eval_eq_zero_of_mem hz,
    fun _ hz ↦ ⟨(deformedDetFake_eval_mem_mul hz 1 1).1,
      fun g h ↦ (deformedDetFake_eval_mem_mul hz g h).2⟩,
    deformedDetFake_not_mul_at_outside hz₀⟩

/-- Unconditional existence of an integer `z₀ ∉ Z` witnessing failure of multiplicativity for
`deformedDetFake Z` outside any finite classical locus `Z : Finset ℤ`. -/
theorem exists_outside_finite_classical_locus_failure (Z : Finset ℤ) :
    ∃ z₀ : ℤ, z₀ ∉ Z ∧
      (deformedDetFake Z (Multiplicative.ofAdd (1 + 1))).eval (z₀ : ℚ) ≠
        (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) *
          (deformedDetFake Z (Multiplicative.ofAdd 1)).eval (z₀ : ℚ) := by
  rcases Infinite.exists_notMem_finset Z with ⟨z₀, hz₀⟩
  exact ⟨z₀, hz₀, deformedDetFake_not_mul_at_outside hz₀⟩

private theorem dualNumber_eps_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (DualNumber.eps : DualNumber R) ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg TrivSqZeroExt.snd h)

/-- Every ring homomorphism from `DualNumber R` into a reduced commutative ring `S` annihilates
`DualNumber.eps`. -/
theorem dualNumber_eval_eps_eq_zero_of_isReduced {R S : Type*}
    [CommRing R] [CommRing S] [IsReduced S] (φ : DualNumber R →+* S) :
    φ DualNumber.eps = 0 := by
  have hsq : (φ DualNumber.eps) ^ 2 = 0 := by
    rw [← map_pow, DualNumber.eps_pow_two, map_zero]
  exact IsNilpotent.eq_zero ⟨2, hsq⟩

/-- Over any nontrivial commutative ring `R`, `DualNumber R` admits no `SeparatingPointFamily`
valued in reduced commutative rings. -/
theorem dualNumber_no_reduced_separating_locus (R ι : Type*) (S : ι → Type*)
    [CommRing R] [Nontrivial R] [∀ z, CommRing (S z)] [∀ z, IsReduced (S z)] :
    IsEmpty (SeparatingPointFamily ι (DualNumber R) S) :=
  ⟨fun F ↦ dualNumber_eps_ne_zero R (F.eq_zero_of_forall_evalAt DualNumber.eps
    (fun z ↦ dualNumber_eval_eps_eq_zero_of_isReduced (F.evalAt z)))⟩

/-- **Sharpness Theorem 2 (`nilpotent_dual_numbers_no_reduced_separating_locus`)**: in the
non-reduced dual-number algebra `DualNumber ℚ` (`ℚ[ε]/(ε²)`), `ε ≠ 0` and `ε ^ 2 = 0`, so NO
`SeparatingPointFamily` valued in reduced commutative rings can exist on `DualNumber ℚ`. -/
theorem nilpotent_dual_numbers_no_reduced_separating_locus
    (ι : Type*) (S : ι → Type*) [∀ z, CommRing (S z)] [∀ z, IsReduced (S z)] :
    (DualNumber.eps : DualNumber ℚ) ≠ 0 ∧
      (DualNumber.eps : DualNumber ℚ) ^ 2 = 0 ∧
      IsEmpty (SeparatingPointFamily ι (DualNumber ℚ) S) :=
  ⟨dualNumber_eps_ne_zero ℚ, DualNumber.eps_pow_two,
    dualNumber_no_reduced_separating_locus ℚ ι S⟩

/-- Explicit nilpotent deformation `Multiplicative ℤ → DualNumber ℚ` sending `g` to
`1 + algebraMap ℚ (DualNumber ℚ) ((toAdd g)²) * ε`, invisible to every reduced specialization yet
non-multiplicative in `DualNumber ℚ`. -/
def dualNumberFakeDet (g : Multiplicative ℤ) : DualNumber ℚ :=
  let m : ℚ := ((Multiplicative.toAdd g : ℤ) : ℚ)
  1 + algebraMap ℚ (DualNumber ℚ) (m ^ 2) * (DualNumber.eps : DualNumber ℚ)

/-- Under EVERY ring homomorphism `φ : DualNumber ℚ →+* S` into ANY reduced commutative ring `S`,
`φ ∘ dualNumberFakeDet` equals the constant character `1` (hence is unital and multiplicative), yet
`dualNumberFakeDet` fails multiplicativity in `DualNumber ℚ`. -/
theorem dualNumberFakeDet_reduced_mul_yet_global_not_mul
    {S : Type*} [CommRing S] [IsReduced S] (φ : DualNumber ℚ →+* S) :
    φ (dualNumberFakeDet 1) = 1 ∧
      (∀ g h : Multiplicative ℤ,
        φ (dualNumberFakeDet (g * h)) =
          φ (dualNumberFakeDet g) * φ (dualNumberFakeDet h)) ∧
      dualNumberFakeDet (Multiplicative.ofAdd (1 + 1)) ≠
        dualNumberFakeDet (Multiplicative.ofAdd 1) *
          dualNumberFakeDet (Multiplicative.ofAdd 1) := by
  have hred : ∀ g : Multiplicative ℤ, φ (dualNumberFakeDet g) = 1 := by
    intro g
    simp only [dualNumberFakeDet, map_add, map_one, map_mul,
      dualNumber_eval_eps_eq_zero_of_isReduced φ, mul_zero, add_zero]
  refine ⟨hred 1, fun g h ↦ by rw [hred (g * h), hred g, hred h, mul_one], ?_⟩
  intro h
  have hsnd : (dualNumberFakeDet (Multiplicative.ofAdd (1 + 1))).snd =
      (dualNumberFakeDet (Multiplicative.ofAdd 1) *
        dualNumberFakeDet (Multiplicative.ofAdd 1)).snd :=
    congrArg TrivSqZeroExt.snd h
  have heps_fst : (DualNumber.eps : DualNumber ℚ).fst = 0 := rfl
  have heps_snd : (DualNumber.eps : DualNumber ℚ).snd = 1 := rfl
  simp only [dualNumberFakeDet, Algebra.algebraMap_eq_smul_one, toAdd_ofAdd, Int.cast_add,
    Int.cast_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_smul,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.fst_smul, heps_fst, heps_snd, smul_eq_mul] at hsnd
  norm_num at hsnd

/-- **Sharpness Theorem 3 (`non_dense_frobenius_trace_not_unique`)**: on a discrete group `ℤ` with
a non-dense subset `{(0 : ℤ)}`, two continuous maps `ℤ → ℝ` can agree on `{(0 : ℤ)}` while
disagreeing outside `{(0 : ℤ)}`, showing that topological density in `ChebotarevDenseSet` cannot be
dropped. -/
theorem non_dense_frobenius_trace_not_unique :
    ∃ (T₁ T₂ : ℤ → ℝ),
      Continuous T₁ ∧ Continuous T₂ ∧
      (∀ g ∈ ({(0 : ℤ)} : Set ℤ), T₁ g = T₂ g) ∧
      T₁ 1 ≠ T₂ 1 := by
  refine ⟨fun _ ↦ 0, fun n ↦ (n : ℝ), continuous_const, continuous_of_discreteTopology, ?_, ?_⟩
  · intro g hg
    have hg0 : g = 0 := Set.mem_singleton_iff.mp hg
    simp only [hg0, Int.cast_zero]
  · norm_num

/-- Concrete two-dimensional `ChebotarevDenseSet` given by `ℚ × ℚ` inside `ℝ × ℝ`. -/
def ratPlaneInRealPlane : ChebotarevDenseSet (ℝ × ℝ) :=
  ratInReal.prod ratInReal

/-- Concrete bivariate regular dominant weight cone separating `Polynomial (Polynomial ℚ)`. -/
noncomputable def ratDominantConeLocus :
    SeparatingPointFamily {w : ℤ × ℤ // (0 : ℤ) ≤ w.2 ∧ w.2 < w.1}
      (Polynomial (Polynomial ℚ)) (fun _ ↦ ℚ) :=
  regularDominantPairLocus 0 ℚ

/-- Concrete continuous evaluation locus on `C(ℝ × ℝ, ℝ)` at `ℚ × ℚ ⊆ ℝ × ℝ`. -/
def realPlaneDenseEvalLocus :
    SeparatingPointFamily ratPlaneInRealPlane.frobeniusSet C(ℝ × ℝ, ℝ) (fun _ ↦ ℝ) :=
  continuousDenseEval ratPlaneInRealPlane.dense

end GaloisRepresentations.ZariskiDenseLocus
