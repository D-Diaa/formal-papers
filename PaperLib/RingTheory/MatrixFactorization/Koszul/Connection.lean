module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Module Connections Along Derivations and Covariant Commutators

This module develops `D`-connections on modules along an `R`-derivation `D : Derivation R S S`,
establishes their existence on projective `S`-modules, and constructs the `S`-linear covariant
commutator of `S`-linear maps together with its scalar-identity and Leibniz composition laws and
non-vacuity witnesses on `ℤ[X]`.

## Main declarations

* `Derivation.IsConnection`, `Derivation.isConnection_def`, `Derivation.isConnection_iff`:
  `D`-connections on an `S`-module along an `R`-derivation `D : Derivation R S S`.
* `Derivation.isConnection_toLinearMap`, `Derivation.isConnection_zero_self_iff`,
  `Derivation.exists_isConnection_of_projective`: canonical connection on `S`, characterization of
  the zero connection, and existence of `D`-connections on projective `S`-modules.
* `Derivation.covariantCommutator`, `Derivation.covariantCommutator_def`,
  `Derivation.covariantCommutator_apply`, `Derivation.covariantCommutator_zero`,
  `Derivation.covariantCommutator_add`, `Derivation.covariantCommutator_neg`,
  `Derivation.covariantCommutator_sub`, `Derivation.covariantCommutator_smul`,
  `Derivation.covariantCommutator_id`, `Derivation.covariantCommutator_smul_id`,
  `Derivation.covariantCommutator_comp`: covariant commutator of `S`-linear maps and its algebraic
  calculus.
* `Derivation.isConnection_derivative_int`, `Derivation.not_isConnection_zero_derivative_int`:
  positive and negative witnesses on `ℤ[X]`.
-/

public section

namespace Derivation

/-! ### Module Connections Along a Derivation and Covariant Commutators -/

section ConnectionSemiring

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M]

/-- An `R`-linear endomorphism `conn : M →ₗ[R] M` on an `S`-module `M` is a `D`-connection along
an `R`-derivation `D : Derivation R S S` if `conn (s • m) = s • conn m + D s • m` for all
`s : S` and `m : M`. -/
def IsConnection (D : Derivation R S S) (conn : M →ₗ[R] M) : Prop :=
  ∀ (s : S) (m : M), conn (s • m) = s • conn m + D s • m

/-- Definitional unfolding of `IsConnection D conn`. -/
theorem isConnection_def (D : Derivation R S S) (conn : M →ₗ[R] M) :
    IsConnection D conn = ∀ (s : S) (m : M), conn (s • m) = s • conn m + D s • m := by
  unfold IsConnection; rfl

/-- Equational characterization of `IsConnection D conn` via the Leibniz rule for `S`-scalar
multiplication. -/
@[grind =] theorem isConnection_iff {D : Derivation R S S} {conn : M →ₗ[R] M} :
    IsConnection D conn ↔ ∀ (s : S) (m : M), conn (s • m) = s • conn m + D s • m := by
  rw [isConnection_def]

/-- Every derivation `D : Derivation R S S` is a `D`-connection on `S` itself via its underlying
`R`-linear map. -/
@[simp] theorem isConnection_toLinearMap (D : Derivation R S S) :
    IsConnection D D.toLinearMap := by
  rw [isConnection_iff]; intro s m
  simp only [coeFn_coe, smul_eq_mul, D.leibniz]; rw [mul_comm m (D s)]

/-- On `S`, the zero `R`-linear map is a `D`-connection if and only if `D = 0`. -/
@[simp] theorem isConnection_zero_self_iff (D : Derivation R S S) :
    IsConnection D (0 : S →ₗ[R] S) ↔ D = 0 := by
  rw [isConnection_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; intro s m; simp⟩
  ext s; simpa using (h s 1).symm

/-- Every projective `S`-module `M` (equipped with a compatible `R`-module action via
`[IsScalarTower R S M]`) admits a `D`-connection along any `R`-derivation `D`. -/
theorem exists_isConnection_of_projective [IsScalarTower R S M] (D : Derivation R S S)
    [Module.Projective S M] : ∃ conn : M →ₗ[R] M, IsConnection D conn := by
  obtain ⟨ι, hι⟩ := Module.projective_def.mp ‹Module.Projective S M›
  let πS : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  let πR : (M →₀ S) →ₗ[R] M := πS.restrictScalars R
  let ιR : M →ₗ[R] (M →₀ S) := ι.restrictScalars R
  let connF : (M →₀ S) →ₗ[R] (M →₀ S) := Finsupp.mapRange.linearMap D.toLinearMap
  refine ⟨πR ∘ₗ connF ∘ₗ ιR, isConnection_iff.mpr fun s x ↦ ?_⟩
  have hF (α : M →₀ S) : connF (s • α) = s • connF α + D s • α := by
    ext p
    simp only [connF, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_smul,
      Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, coeFn_coe, smul_eq_mul, D.leibniz]
    rw [mul_comm (α p) (D s)]
  have hπ (α : M →₀ S) (t : S) : πR (t • α) = t • πR α := πS.map_smul t α
  have hιs : ιR (s • x) = s • ιR x := ι.map_smul s x
  have hsec : πR (ιR x) = x := hι x
  calc
    (πR ∘ₗ connF ∘ₗ ιR) (s • x) = πR (connF (s • ιR x)) := by
      simp only [LinearMap.comp_apply, hιs]
    _ = πR (s • connF (ιR x) + D s • ιR x) := by rw [hF]
    _ = s • πR (connF (ιR x)) + D s • πR (ιR x) := by rw [map_add, hπ, hπ]
    _ = s • (πR ∘ₗ connF ∘ₗ ιR) x + D s • x := by rw [hsec]; rfl

end ConnectionSemiring

section CovariantCommutator

variable {R S M N L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M]
  [AddCommGroup N] [Module R N] [Module S N]
  [AddCommGroup L] [Module R L] [Module S L]

/-- Given `D`-connections `connM` on `M` and `connN` on `N`, the covariant commutator
`∂(f)(m) = connN (f m) - f (connM m)` of an `S`-linear map `f : M →ₗ[S] N` is `S`-linear. -/
def covariantCommutator {D : Derivation R S S} {connM : M →ₗ[R] M} {connN : N →ₗ[R] N}
    (hM : IsConnection D connM) (hN : IsConnection D connN) (f : M →ₗ[S] N) :
    M →ₗ[S] N where
  toFun m := connN (f m) - f (connM m)
  map_add' x y := by simp only [map_add]; abel
  map_smul' s x := by
    simp only [RingHom.id_apply, f.map_smul, isConnection_iff.mp hN s (f x),
      isConnection_iff.mp hM s x, map_add, smul_sub]
    abel

/-- Definitional unfolding of `covariantCommutator hM hN f` as a function `M → N`. -/
theorem covariantCommutator_def {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (f : M →ₗ[S] N) :
    ⇑(covariantCommutator hM hN f) = fun m ↦ connN (f m) - f (connM m) := by
  unfold covariantCommutator; rfl

/-- Evaluation formula for the covariant commutator:
`covariantCommutator hM hN f m = connN (f m) - f (connM m)`. -/
@[simp, grind =]
theorem covariantCommutator_apply {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (f : M →ₗ[S] N) (m : M) :
    covariantCommutator hM hN f m = connN (f m) - f (connM m) :=
  congrFun (covariantCommutator_def hM hN f) m

/-- The covariant commutator of the zero `S`-linear map is zero. -/
@[simp]
theorem covariantCommutator_zero {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN) :
    covariantCommutator hM hN (0 : M →ₗ[S] N) = 0 := by ext m; simp

/-- The covariant commutator is additive in the `S`-linear map `f`. -/
@[simp]
theorem covariantCommutator_add {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (f g : M →ₗ[S] N) :
    covariantCommutator hM hN (f + g) =
      covariantCommutator hM hN f + covariantCommutator hM hN g := by
  ext m; simp only [covariantCommutator_apply, LinearMap.add_apply, map_add]; abel

/-- The covariant commutator commutes with negation of an `S`-linear map. -/
@[simp]
theorem covariantCommutator_neg {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (f : M →ₗ[S] N) :
    covariantCommutator hM hN (-f) = -covariantCommutator hM hN f := by
  ext m; simp only [covariantCommutator_apply, LinearMap.neg_apply, map_neg]; abel

/-- The covariant commutator commutes with subtraction of `S`-linear maps. -/
@[simp]
theorem covariantCommutator_sub {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (f g : M →ₗ[S] N) :
    covariantCommutator hM hN (f - g) =
      covariantCommutator hM hN f - covariantCommutator hM hN g := by
  ext m; simp only [covariantCommutator_apply, LinearMap.sub_apply, map_sub]; abel

/-- The covariant commutator obeys the Leibniz rule for `S`-scalar multiplication:
`∂(s • f) = s • ∂(f) + D s • f`. -/
theorem covariantCommutator_smul {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} (hM : IsConnection D connM) (hN : IsConnection D connN)
    (s : S) (f : M →ₗ[S] N) :
    covariantCommutator hM hN (s • f) =
      s • covariantCommutator hM hN f + D s • f := by
  ext m
  simp only [covariantCommutator_apply, LinearMap.add_apply, LinearMap.smul_apply,
    isConnection_iff.mp hN s (f m), smul_sub]
  abel

/-- With respect to a single `D`-connection on `M`, the covariant commutator of `LinearMap.id` is
zero. -/
@[simp] theorem covariantCommutator_id {D : Derivation R S S} {connM : M →ₗ[R] M}
    (hM : IsConnection D connM) :
    covariantCommutator hM hM (LinearMap.id : M →ₗ[S] M) = 0 := by ext m; simp

/-- On scalar multiples `s • id_M`, the covariant commutator with respect to a single
`D`-connection evaluates to `D s • id_M`. -/
@[simp] theorem covariantCommutator_smul_id {D : Derivation R S S} {connM : M →ₗ[R] M}
    (hM : IsConnection D connM) (s : S) :
    covariantCommutator hM hM (s • (LinearMap.id : M →ₗ[S] M)) =
      D s • (LinearMap.id : M →ₗ[S] M) := by
  ext m; simp [isConnection_iff.mp hM s m]

/-- The covariant commutator satisfies the Leibniz rule across composition of `S`-linear maps:
`∂(g ∘ f) = ∂(g) ∘ f + g ∘ ∂(f)`. -/
theorem covariantCommutator_comp {D : Derivation R S S} {connM : M →ₗ[R] M}
    {connN : N →ₗ[R] N} {connL : L →ₗ[R] L} (hM : IsConnection D connM)
    (hN : IsConnection D connN) (hL : IsConnection D connL)
    (g : N →ₗ[S] L) (f : M →ₗ[S] N) :
    covariantCommutator hM hL (g ∘ₗ f) =
      covariantCommutator hN hL g ∘ₗ f + g ∘ₗ covariantCommutator hM hN f := by
  ext m
  simp only [covariantCommutator_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

end CovariantCommutator

section ConnectionWitnesses

open Polynomial

/-- Positive non-vacuity witness: `Polynomial.derivative'` is a connection on `ℤ[X]`. -/
theorem isConnection_derivative_int :
    IsConnection (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X])
      (Polynomial.derivative'.toLinearMap : ℤ[X] →ₗ[ℤ] ℤ[X]) :=
  isConnection_toLinearMap Polynomial.derivative'

/-- Negative non-tautology witness: the zero `ℤ`-linear endomorphism on `ℤ[X]` is not a
`Polynomial.derivative'`-connection. -/
theorem not_isConnection_zero_derivative_int :
    ¬IsConnection (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X])
      (0 : ℤ[X] →ₗ[ℤ] ℤ[X]) := by
  rw [isConnection_zero_self_iff]; intro h
  have hX : (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]) Polynomial.X = 0 := by
    rw [h]; rfl
  simp at hX

end ConnectionWitnesses

end Derivation
