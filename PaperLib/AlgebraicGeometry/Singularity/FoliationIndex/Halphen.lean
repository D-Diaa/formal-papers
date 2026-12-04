module

public import PaperLib.AlgebraicGeometry.Singularity.FoliationIndex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Primitive Branch Parametrizations, Halphen's Theorem, and the GSV--Tjurina Identity

This module develops the field-theoretic colength theory of formal plane branches and foliation
germs on `(𝕂², 0)` under standard Lean axioms. Over a field `𝕂`, a primitive formal branch
parametrization `γ : Fin 2 → PowerSeries 𝕂` identifies `𝕂⟦X₀, X₁⟧ / ⟨f⟩` with a finite-codimension
subalgebra `S = im(γ*) ⊆ 𝕂⟦t⟧`. Comparing the two exact sequences associated to multiplication by
`φ = u(γ)` cancels the `δ`-invariant `dim_𝕂(𝕂⟦t⟧ / S)` and proves Halphen's formula
`dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, u⟩) = ord_t u(γ)`. From this we deduce the coincidence of the branch and
algebraic GSV indices and the unit-multiplier GSV--Tjurina colength identity
`GSV(ℱ, f, γ) = τ(ℱ, f) - τ(f)`.

## Main definitions

* `MvPowerSeries.curveTjurinaIdeal`, `MvPowerSeries.curveTjurinaColength`: curve Tjurina ideal
  `⟨f, ∂₀ f, ∂₁ f⟩` and colength `τ(f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, ∂₀ f, ∂₁ f⟩)`.
* `MvPowerSeries.FoliationGerm.algebraicGSVIndex`: algebraic GSV index
  `GSV^alg(ℱ, f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, Q⟩) - dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, ∂₁ f⟩)`.
* `MvPowerSeries.FoliationGerm.relativeTjurinaColength`: relative Tjurina colength
  `τ(ℱ, f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨P, Q, f⟩)`.
* `MvPowerSeries.branchPullbackAlgHom`: `𝕂`-algebra pullback `γ* : 𝕂⟦X₀, X₁⟧ →ₐ[𝕂] 𝕂⟦t⟧`.
* `MvPowerSeries.IsPrimitiveBranchParam`: primitive formal branch parametrization predicate
  requiring `γ₀(0) = γ₁(0) = 0`, `ker(γ*) = ⟨f⟩`, and `Module.Finite 𝕂 (𝕂⟦t⟧ / im(γ*))`.

## Main results

* `MvPowerSeries.FoliationGerm.algebraicGSVIndex_hamiltonianFoliation`,
  `MvPowerSeries.FoliationGerm.relativeTjurinaColength_hamiltonianFoliation`: vanishing of
  `GSV^alg` and equality `τ(𝒢_f, f) = τ(f)` for Hamiltonian foliations.
* `PowerSeries.finiteDimensional_quotient_span_singleton`,
  `PowerSeries.finrank_quotient_span_singleton`: `dim_𝕂(𝕂⟦X⟧ / ⟨φ⟩) = ord_X(φ)` for nonzero `φ`.
* `MvPowerSeries.IsPrimitiveBranchParam.subst_self_eq_zero`,
  `MvPowerSeries.IsPrimitiveBranchParam.mem_span_of_mul_mem`: vanishing of `f(γ)` and regularity
  modulo `⟨f⟩` for elements `u` with `u(γ) ≠ 0`.
* `MvPowerSeries.IsPrimitiveBranchParam.finiteDimensional_quotient_span_pair`,
  `MvPowerSeries.IsPrimitiveBranchParam.finrank_quotient_span_pair`: Halphen's finiteness theorem
  and branch-order colength formula `dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, u⟩) = ord_t u(γ)`.
* `MvPowerSeries.IsPrimitiveBranchParam.branchGSVIndex_eq_algebraicGSVIndex`: coincidence
  `GSV(ℱ, f, γ) = GSV^alg(ℱ, f)` when `γ₀ ≠ 0`, `Q(γ) ≠ 0`, and `(∂₁ f)(γ) ≠ 0`.
* `MvPowerSeries.IsPrimitiveBranchParam.branchGSVIndex_eq_tjurina_sub`: unit-multiplier
  GSV--Tjurina identity `GSV(ℱ, f, γ) = τ(ℱ, f) - τ(f)` together with finiteness of `τ(ℱ, f)`.

## Notation

* `γ*` denotes `MvPowerSeries.branchPullbackAlgHom hγ`.
* `τ(f)` denotes `MvPowerSeries.curveTjurinaColength f` and `τ(ℱ, f)` denotes
  `ℱ.relativeTjurinaColength f`.
* `GSV^alg(ℱ, f)` denotes `ℱ.algebraicGSVIndex f`.

## Implementation notes

* All quotient dimensions are computed via `Module.finrank 𝕂` over an arbitrary field `𝕂` with no
  characteristic or algebraically closed hypotheses.
* The exact-sequence dimension cancellation in Halphen's theorem and the Tjurina colength identity
  is carried out via explicit `LinearEquiv`s and `Submodule.finrank_quotient_add_finrank`, keeping
  finite-dimensionality hypotheses explicit so `Module.finrank` is never used on infinite quotients.

## References

* X. Gómez-Mont, J. Seade, and A. Verjovsky, *The index of a holomorphic flow with an isolated
  singularity*, Math. Ann. 291 (1991), 737--751.
* M. Brunella, *Some remarks on indices of holomorphic vector fields*, Publ. Mat. 41 (1997),
  527--544.
* T. Suwa, *Indices of Vector Fields and Residues of Singular Holomorphic Foliations*, Hermann,
  Paris, 1998.
* E. Casas-Alvero, *Singularities of Plane Curves*, London Math. Soc. Lecture Note Ser. 276,
  Cambridge Univ. Press, 2000.
-/

@[expose] public section

namespace MvPowerSeries

section Field

variable {𝕂 : Type*} [Field 𝕂]

/-- The curve Tjurina ideal `⟨f, ∂₀ f, ∂₁ f⟩ ⊆ 𝕂⟦X₀, X₁⟧` of `f`. -/
noncomputable def curveTjurinaIdeal (f : MvPowerSeries (Fin 2) 𝕂) :
    Ideal (MvPowerSeries (Fin 2) 𝕂) :=
  Ideal.span {f, pderiv 0 f, pderiv 1 f}

/-- Definitional unfolding of `curveTjurinaIdeal f` as `Ideal.span {f, ∂₀ f, ∂₁ f}`. -/
theorem curveTjurinaIdeal_def (f : MvPowerSeries (Fin 2) 𝕂) :
    curveTjurinaIdeal f = Ideal.span {f, pderiv 0 f, pderiv 1 f} :=
  rfl

/-- The curve Tjurina colength `τ(f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, ∂₀ f, ∂₁ f⟩) ∈ ℕ` (meaningful when
`FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ curveTjurinaIdeal f)`). -/
noncomputable def curveTjurinaColength (f : MvPowerSeries (Fin 2) 𝕂) : ℕ :=
  Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ curveTjurinaIdeal f)

/-- Definitional unfolding of `curveTjurinaColength f` as the `𝕂`-vector space `finrank`. -/
theorem curveTjurinaColength_def (f : MvPowerSeries (Fin 2) 𝕂) :
    curveTjurinaColength f = Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ curveTjurinaIdeal f) :=
  rfl

namespace FoliationGerm

/-- The algebraic GSV index `GSV^alg(ℱ, f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, Q⟩) -
dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, ∂₁ f⟩) ∈ ℤ` over a field `𝕂`. -/
noncomputable def algebraicGSVIndex (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) : ℤ :=
  (Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, ℱ.Q}) : ℤ) -
    (Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, pderiv 1 f}) : ℤ)

/-- Definitional unfolding of the algebraic GSV index `ℱ.algebraicGSVIndex f`. -/
theorem algebraicGSVIndex_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.algebraicGSVIndex f =
      (Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, ℱ.Q}) : ℤ) -
        (Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, pderiv 1 f}) : ℤ) :=
  rfl

/-- The algebraic GSV index of the Hamiltonian foliation `hamiltonianFoliation f` is `0`. -/
@[simp]
theorem algebraicGSVIndex_hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).algebraicGSVIndex f = 0 := by
  rw [algebraicGSVIndex_def, hamiltonianFoliation_Q, sub_self]

/-- The relative Tjurina colength `τ(ℱ, f) = dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨P, Q, f⟩) ∈ ℕ`. -/
noncomputable def relativeTjurinaColength (ℱ : FoliationGerm 𝕂)
    (f : MvPowerSeries (Fin 2) 𝕂) : ℕ :=
  Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ ℱ.relativeTjurinaIdeal f)

/-- Definitional unfolding of the relative Tjurina colength `ℱ.relativeTjurinaColength f`. -/
theorem relativeTjurinaColength_def (ℱ : FoliationGerm 𝕂) (f : MvPowerSeries (Fin 2) 𝕂) :
    ℱ.relativeTjurinaColength f =
      Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ ℱ.relativeTjurinaIdeal f) :=
  rfl

/-- The relative Tjurina colength of the Hamiltonian foliation `hamiltonianFoliation f` equals the
curve Tjurina colength `curveTjurinaColength f`. -/
@[simp]
theorem relativeTjurinaColength_hamiltonianFoliation (f : MvPowerSeries (Fin 2) 𝕂) :
    (hamiltonianFoliation f).relativeTjurinaColength f = curveTjurinaColength f := by
  have hset : ({(hamiltonianFoliation f).P, (hamiltonianFoliation f).Q, f} :
      Set (MvPowerSeries (Fin 2) 𝕂)) = {f, pderiv 0 f, pderiv 1 f} := by
    ext x
    simp [hamiltonianFoliation_P, hamiltonianFoliation_Q, or_comm, or_left_comm]
  rw [relativeTjurinaColength_def, curveTjurinaColength_def, relativeTjurinaIdeal_def,
    curveTjurinaIdeal_def, hset]

end FoliationGerm

/-- The `𝕂`-algebra homomorphism `γ* : 𝕂⟦X₀, X₁⟧ →ₐ[𝕂] 𝕂⟦t⟧` attached to a formal branch
parametrization `γ` with `γ₀(0) = γ₁(0) = 0`. -/
noncomputable abbrev branchPullbackAlgHom {γ : Fin 2 → PowerSeries 𝕂}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) :
    MvPowerSeries (Fin 2) 𝕂 →ₐ[𝕂] PowerSeries 𝕂 :=
  substAlgHom (R := 𝕂) (hasSubst_of_branchParam hγ)

/-- A formal branch parametrization `γ : Fin 2 → PowerSeries 𝕂` is primitive for
`f ∈ 𝕂⟦X₀, X₁⟧` if `γ₀(0) = γ₁(0) = 0`, the pullback algebra map `γ* : 𝕂⟦X₀, X₁⟧ →ₐ[𝕂] 𝕂⟦t⟧`
has kernel `⟨f⟩`, and `𝕂⟦t⟧ / im(γ*)` is finite-dimensional over `𝕂`. -/
structure IsPrimitiveBranchParam (f : MvPowerSeries (Fin 2) 𝕂)
    (γ : Fin 2 → PowerSeries 𝕂) : Prop where
  /-- Both coordinates of `γ` have zero constant term. -/
  constantCoeff_zero : ∀ i, PowerSeries.constantCoeff (γ i) = 0
  /-- The kernel of `γ*` is the principal ideal `⟨f⟩`. -/
  ker_eq_span :
    RingHom.ker (branchPullbackAlgHom constantCoeff_zero).toRingHom = Ideal.span {f}
  /-- The normalization cokernel `𝕂⟦t⟧ / im(γ*)` is finite-dimensional over `𝕂`. -/
  finite_quotient_range :
    Module.Finite 𝕂
      (PowerSeries 𝕂 ⧸ (branchPullbackAlgHom constantCoeff_zero).range.toSubmodule)

/-- Characterization of `IsPrimitiveBranchParam f γ` by vanishing constant coefficients,
`ker(γ*) = ⟨f⟩`, and finite-dimensionality of `𝕂⟦t⟧ / im(γ*)`. -/
theorem isPrimitiveBranchParam_iff {f : MvPowerSeries (Fin 2) 𝕂} {γ : Fin 2 → PowerSeries 𝕂} :
    IsPrimitiveBranchParam f γ ↔
      ∃ hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0,
        RingHom.ker (branchPullbackAlgHom hγ).toRingHom = Ideal.span {f} ∧
        Module.Finite 𝕂 (PowerSeries 𝕂 ⧸ (branchPullbackAlgHom hγ).range.toSubmodule) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma span_eq_span_X_pow_powerSeries (φ : PowerSeries 𝕂) (hφ : φ ≠ 0) :
    Ideal.span {φ} = Ideal.span {(PowerSeries.X : PowerSeries 𝕂) ^ φ.order.toNat} := by
  have hmul : φ.divXPowOrder * PowerSeries.X ^ φ.order.toNat = φ := by
    rw [mul_comm, PowerSeries.X_pow_order_mul_divXPowOrder]
  have hu : IsUnit φ.divXPowOrder := PowerSeries.isUnit_divided_by_X_pow_order hφ
  conv_lhs => rw [← hmul]
  exact Ideal.span_singleton_mul_left_unit hu _

private noncomputable def quotXPowLinearEquiv (n : ℕ) :
    (PowerSeries 𝕂 ⧸ Ideal.span {(PowerSeries.X : PowerSeries 𝕂) ^ n}) ≃ₗ[𝕂] (Fin n → 𝕂) := by
  let L : PowerSeries 𝕂 →ₗ[𝕂] (Fin n → 𝕂) :=
    { toFun := fun φ i ↦ PowerSeries.coeff i.1 φ
      map_add' := fun φ ψ ↦ funext fun i ↦ map_add _ φ ψ
      map_smul' := fun c φ ↦ funext fun i ↦ by simp }
  have hsurj : Function.Surjective L := fun v ↦ by
    refine ⟨∑ i : Fin n, PowerSeries.monomial i.1 (v i), funext fun j ↦ ?_⟩
    simp [L, PowerSeries.coeff_monomial, Fin.val_inj]
  have hker : LinearMap.ker L =
      (Ideal.span {(PowerSeries.X : PowerSeries 𝕂) ^ n}).restrictScalars 𝕂 := by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff, L, funext_iff, Pi.zero_apply]
    exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h ⟨m, hm⟩ ↦ h m hm⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)

/-- For any nonzero `φ ∈ 𝕂⟦X⟧` over a field `𝕂`, `𝕂⟦X⟧ / ⟨φ⟩` is finite-dimensional over `𝕂`. -/
theorem _root_.PowerSeries.finiteDimensional_quotient_span_singleton
    {φ : PowerSeries 𝕂} (hφ : φ ≠ 0) :
    FiniteDimensional 𝕂 (PowerSeries 𝕂 ⧸ Ideal.span {φ}) := by
  let e : (PowerSeries 𝕂 ⧸ Ideal.span {φ}) ≃ₗ[𝕂] (Fin φ.order.toNat → 𝕂) :=
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars 𝕂)
      (span_eq_span_X_pow_powerSeries φ hφ))).trans (quotXPowLinearEquiv φ.order.toNat)
  exact Module.Finite.equiv e.symm

/-- For any nonzero `φ ∈ 𝕂⟦X⟧` over a field `𝕂`, `dim_𝕂(𝕂⟦X⟧ / ⟨φ⟩) = ord_X(φ)`. -/
theorem _root_.PowerSeries.finrank_quotient_span_singleton {φ : PowerSeries 𝕂} (hφ : φ ≠ 0) :
    Module.finrank 𝕂 (PowerSeries 𝕂 ⧸ Ideal.span {φ}) = φ.order.toNat := by
  let e : (PowerSeries 𝕂 ⧸ Ideal.span {φ}) ≃ₗ[𝕂] (Fin φ.order.toNat → 𝕂) :=
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars 𝕂)
      (span_eq_span_X_pow_powerSeries φ hφ))).trans (quotXPowLinearEquiv φ.order.toNat)
  rw [e.finrank_eq, Module.finrank_fin_fun]

private noncomputable def submoduleImageQuotEquiv {V : Type*} [AddCommGroup V] [Module 𝕂 V]
    {A B : Submodule 𝕂 V} :
    (B ⧸ A.comap B.subtype) ≃ₗ[𝕂] B.map A.mkQ := by
  let L : B →ₗ[𝕂] B.map A.mkQ := (A.mkQ.comp B.subtype).codRestrict (B.map A.mkQ)
    fun x ↦ ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective L := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker L = A.comap B.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero A
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)

private lemma subalgebra_quot_mul_finrank (S : Subalgebra 𝕂 (PowerSeries 𝕂))
    [Module.Finite 𝕂 (PowerSeries 𝕂 ⧸ S.toSubmodule)]
    (φ : PowerSeries 𝕂) (hφS : φ ∈ S) (hφ : φ ≠ 0) :
    let φS : Submodule 𝕂 (PowerSeries 𝕂) := S.toSubmodule.map (LinearMap.mulLeft 𝕂 φ)
    FiniteDimensional 𝕂 (S.toSubmodule ⧸ φS.comap S.toSubmodule.subtype) ∧
      Module.finrank 𝕂 (S.toSubmodule ⧸ φS.comap S.toSubmodule.subtype) = φ.order.toNat := by
  intro φS
  let I : Submodule 𝕂 (PowerSeries 𝕂) := (Ideal.span {φ}).restrictScalars 𝕂
  have : FiniteDimensional 𝕂 (PowerSeries 𝕂 ⧸ I) :=
    PowerSeries.finiteDimensional_quotient_span_singleton hφ
  have hI_fr : Module.finrank 𝕂 (PowerSeries 𝕂 ⧸ I) = φ.order.toNat :=
    PowerSeries.finrank_quotient_span_singleton hφ
  have hφS_le_S : φS ≤ S.toSubmodule := by
    rintro _ ⟨s, hs, rfl⟩; exact S.mul_mem hφS hs
  have hφS_le_I : φS ≤ I := by
    rintro _ ⟨s, _, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨s, rfl⟩
  let mulMap : PowerSeries 𝕂 →ₗ[𝕂] I.map φS.mkQ :=
    (φS.mkQ.comp (LinearMap.mulLeft 𝕂 φ)).codRestrict (I.map φS.mkQ) fun z ↦
      ⟨φ * z, Ideal.mem_span_singleton.mpr ⟨z, rfl⟩, rfl⟩
  have hmul_surj : Function.Surjective mulMap := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨z, rfl⟩
  have hmul_ker : LinearMap.ker mulMap = S.toSubmodule := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change φS.mkQ (φ * z) = 0 ↔ z ∈ S.toSubmodule
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨s, hs, hsz⟩ ↦ mul_left_cancel₀ hφ hsz ▸ hs, fun hz ↦ ⟨z, hz, rfl⟩⟩
  let eqvQI : (PowerSeries 𝕂 ⧸ S.toSubmodule) ≃ₗ[𝕂] I.map φS.mkQ :=
    (Submodule.quotEquivOfEq _ _ hmul_ker.symm).trans (mulMap.quotKerEquivOfSurjective hmul_surj)
  have : FiniteDimensional 𝕂 (I.map φS.mkQ) := Module.Finite.equiv eqvQI
  let eqvTopI : ((PowerSeries 𝕂 ⧸ φS) ⧸ I.map φS.mkQ) ≃ₗ[𝕂] (PowerSeries 𝕂 ⧸ I) :=
    Submodule.quotientQuotientEquivQuotient φS I hφS_le_I
  have : FiniteDimensional 𝕂 ((PowerSeries 𝕂 ⧸ φS) ⧸ I.map φS.mkQ) :=
    Module.Finite.equiv eqvTopI.symm
  have : FiniteDimensional 𝕂 (PowerSeries 𝕂 ⧸ φS) :=
    Module.Finite.of_submodule_quotient (I.map φS.mkQ)
  let eqvQS : (S.toSubmodule ⧸ φS.comap S.toSubmodule.subtype) ≃ₗ[𝕂] S.toSubmodule.map φS.mkQ :=
    submoduleImageQuotEquiv
  have : FiniteDimensional 𝕂 (S.toSubmodule ⧸ φS.comap S.toSubmodule.subtype) :=
    Module.Finite.equiv eqvQS.symm
  let eqvTopS : ((PowerSeries 𝕂 ⧸ φS) ⧸ S.toSubmodule.map φS.mkQ) ≃ₗ[𝕂]
      (PowerSeries 𝕂 ⧸ S.toSubmodule) :=
    Submodule.quotientQuotientEquivQuotient φS S.toSubmodule hφS_le_S
  have h1 := Submodule.finrank_quotient_add_finrank (I.map φS.mkQ)
  have h2 := Submodule.finrank_quotient_add_finrank (S.toSubmodule.map φS.mkQ)
  rw [eqvTopI.finrank_eq, hI_fr, eqvQI.symm.finrank_eq] at h1
  rw [eqvTopS.finrank_eq, ← eqvQS.finrank_eq] at h2
  exact ⟨inferInstance, by omega⟩

namespace IsPrimitiveBranchParam

/-- A primitive branch parametrization `γ` of `f` satisfies `f(γ) = 0`. -/
theorem subst_self_eq_zero {f : MvPowerSeries (Fin 2) 𝕂} {γ : Fin 2 → PowerSeries 𝕂}
    (hγ : IsPrimitiveBranchParam f γ) :
    subst γ f = 0 := by
  have hmem : f ∈ RingHom.ker (branchPullbackAlgHom hγ.constantCoeff_zero).toRingHom := by
    rw [hγ.ker_eq_span]
    exact Ideal.mem_span_singleton_self f
  rw [RingHom.mem_ker] at hmem
  exact (substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) f).symm.trans hmem

/-- Regularity modulo `⟨f⟩`: if `u(γ) ≠ 0` along a primitive branch parametrization `γ` of `f`,
then `u * z ∈ ⟨f⟩` implies `z ∈ ⟨f⟩`. -/
theorem mem_span_of_mul_mem {f u z : MvPowerSeries (Fin 2) 𝕂} {γ : Fin 2 → PowerSeries 𝕂}
    (hγ : IsPrimitiveBranchParam f γ) (hu : subst γ u ≠ 0)
    (hmul : u * z ∈ Ideal.span {f}) :
    z ∈ Ideal.span {f} := by
  let hsub := hasSubst_of_branchParam hγ.constantCoeff_zero
  let ψ := branchPullbackAlgHom hγ.constantCoeff_zero
  rw [← hγ.ker_eq_span, RingHom.mem_ker] at hmul ⊢
  have hmul' : subst γ u * subst γ z = 0 := by
    change ψ (u * z) = 0 at hmul
    rwa [map_mul, substAlgHom_apply hsub, substAlgHom_apply hsub] at hmul
  have hz0 : subst γ z = 0 := (mul_eq_zero.mp hmul').resolve_left hu
  exact (substAlgHom_apply hsub z).trans hz0

private noncomputable def quotSpanPairLinearEquiv {f u : MvPowerSeries (Fin 2) 𝕂}
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : IsPrimitiveBranchParam f γ) :
    let ψ := branchPullbackAlgHom hγ.constantCoeff_zero
    let S := ψ.range
    let φS := S.toSubmodule.map (LinearMap.mulLeft 𝕂 (subst γ u))
    (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, u}) ≃ₗ[𝕂]
      (S.toSubmodule ⧸ φS.comap S.toSubmodule.subtype) := by
  intro ψ S φS
  have hsub := hasSubst_of_branchParam hγ.constantCoeff_zero
  let J : Submodule 𝕂 (S.toSubmodule) := φS.comap S.toSubmodule.subtype
  let toRange : MvPowerSeries (Fin 2) 𝕂 →ₗ[𝕂] S.toSubmodule :=
    ψ.toLinearMap.codRestrict S.toSubmodule fun x ↦ ⟨x, rfl⟩
  let L : MvPowerSeries (Fin 2) 𝕂 →ₗ[𝕂] (S.toSubmodule ⧸ J) := J.mkQ.comp toRange
  have hsurj : Function.Surjective L := fun y ↦ by
    obtain ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective J y
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker L = (Ideal.span {f, u}).restrictScalars 𝕂 := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    change ψ x ∈ φS ↔ x ∈ Ideal.span {f, u}
    rw [Ideal.span_insert]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hwx⟩
      have hwx' : subst γ u * ψ w = ψ x := hwx
      have hsub_mem : x - u * w ∈ RingHom.ker ψ.toRingHom := by
        rw [RingHom.mem_ker]
        change ψ (x - u * w) = 0
        rw [map_sub, map_mul, substAlgHom_apply hsub u, hwx', sub_self]
      rw [hγ.ker_eq_span] at hsub_mem
      have hx : x = (x - u * w) + u * w := by ring
      rw [hx]
      exact Submodule.add_mem_sup hsub_mem (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [← hγ.ker_eq_span, RingHom.mem_ker] at ha
      have ha0 : ψ a = 0 := ha
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [map_add, ha0, zero_add, map_mul, substAlgHom_apply hsub u]
      exact ⟨ψ w, ⟨w, rfl⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)

/-- **Halphen's theorem (finiteness)**: if `γ` is a primitive branch parametrization of `f` over a
field `𝕂`, then for every `u ∈ 𝕂⟦X₀, X₁⟧` with `u(γ) ≠ 0`, `𝕂⟦X₀, X₁⟧ / ⟨f, u⟩` is
finite-dimensional over `𝕂`. -/
theorem finiteDimensional_quotient_span_pair {f : MvPowerSeries (Fin 2) 𝕂}
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : IsPrimitiveBranchParam f γ)
    {u : MvPowerSeries (Fin 2) 𝕂} (hu : subst γ u ≠ 0) :
    FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, u}) := by
  let ψ := branchPullbackAlgHom hγ.constantCoeff_zero
  have : Module.Finite 𝕂 (PowerSeries 𝕂 ⧸ ψ.range.toSubmodule) := hγ.finite_quotient_range
  have huS : subst γ u ∈ ψ.range :=
    ⟨u, substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) u⟩
  have : Module.Finite 𝕂
      (ψ.range.toSubmodule ⧸
        (ψ.range.toSubmodule.map (LinearMap.mulLeft 𝕂 (subst γ u))).comap
          ψ.range.toSubmodule.subtype) :=
    (subalgebra_quot_mul_finrank ψ.range (subst γ u) huS hu).1
  exact Module.Finite.equiv (hγ.quotSpanPairLinearEquiv (u := u)).symm

/-- **Halphen's formula**: if `γ` is a primitive branch parametrization of `f` over a field `𝕂`,
then for every `u ∈ 𝕂⟦X₀, X₁⟧` with `u(γ) ≠ 0`,
`dim_𝕂(𝕂⟦X₀, X₁⟧ / ⟨f, u⟩) = ord_t u(γ)`. -/
theorem finrank_quotient_span_pair {f : MvPowerSeries (Fin 2) 𝕂}
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : IsPrimitiveBranchParam f γ)
    {u : MvPowerSeries (Fin 2) 𝕂} (hu : subst γ u ≠ 0) :
    Module.finrank 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, u}) =
      (PowerSeries.order (subst γ u)).toNat := by
  let ψ := branchPullbackAlgHom hγ.constantCoeff_zero
  have : Module.Finite 𝕂 (PowerSeries 𝕂 ⧸ ψ.range.toSubmodule) := hγ.finite_quotient_range
  have huS : subst γ u ∈ ψ.range :=
    ⟨u, substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) u⟩
  rw [(hγ.quotSpanPairLinearEquiv (u := u)).finrank_eq]
  exact (subalgebra_quot_mul_finrank ψ.range (subst γ u) huS hu).2

/-- **Coincidence of branch and algebraic GSV indices**: for a primitive branch parametrization `γ`
of `f` with `γ₀ ≠ 0`, `Q(γ) ≠ 0`, and `(∂₁ f)(γ) ≠ 0`,
`GSV(ℱ, f, γ) = GSV^alg(ℱ, f)`. -/
theorem branchGSVIndex_eq_algebraicGSVIndex {f : MvPowerSeries (Fin 2) 𝕂}
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : IsPrimitiveBranchParam f γ) (ℱ : FoliationGerm 𝕂)
    (hγ0 : γ 0 ≠ 0) (hQ : subst γ ℱ.Q ≠ 0) (hp1 : subst γ (pderiv 1 f) ≠ 0) :
    ℱ.branchGSVIndex f γ = ℱ.algebraicGSVIndex f := by
  rw [FoliationGerm.branchGSVIndex_of_ne_zero ℱ f hγ0,
    PowerSeries.intOrder_of_ne_zero hQ, PowerSeries.intOrder_of_ne_zero hp1,
    FoliationGerm.algebraicGSVIndex_def, hγ.finrank_quotient_span_pair hQ,
    hγ.finrank_quotient_span_pair hp1]

private noncomputable def quotRestrictScalarsLinearEquiv {R : Type*} [CommRing R] [Algebra 𝕂 R]
    (I : Ideal R) : (R ⧸ I) ≃ₗ[𝕂] (R ⧸ I.restrictScalars 𝕂) where
  toFun := Quotient.map' id fun _ _ h ↦ h
  invFun := Quotient.map' id fun _ _ h ↦ h
  left_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  right_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  map_add' x y := Quotient.inductionOn₂' x y fun _ _ ↦ rfl
  map_smul' c x := Quotient.inductionOn' x fun r ↦ show Submodule.Quotient.mk (c • r) = _ from rfl

private lemma mulLeft_mapQ_span_triple {R : Type*} [CommRing R] [Algebra 𝕂 R]
    {f d₀ d₁ h : R} (hreg : ∀ z : R, h * z ∈ Ideal.span {f} → z ∈ Ideal.span {f}) :
    let J_tj : Submodule 𝕂 R := (Ideal.span {f, d₀, d₁}).restrictScalars 𝕂
    let J_rel : Submodule 𝕂 R := (Ideal.span {f, h * d₀, h * d₁}).restrictScalars 𝕂
    let J_fh : Submodule 𝕂 R := (Ideal.span {f, h}).restrictScalars 𝕂
    ∃ mulH : (R ⧸ J_tj) →ₗ[𝕂] (R ⧸ J_rel),
      J_rel ≤ J_fh ∧ Function.Injective mulH ∧ LinearMap.range mulH = J_fh.map J_rel.mkQ := by
  intro J_tj J_rel J_fh
  have hle : J_rel ≤ J_fh := by
    intro x hx
    change x ∈ Ideal.span {f, h}
    refine Ideal.span_le.mpr ?_ hx
    rintro y (rfl | rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hcomap_tj : J_tj ≤ J_rel.comap (LinearMap.mulLeft 𝕂 h) := by
    intro z hz
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    change h * z ∈ Ideal.span {f, h * d₀, h * d₁}
    have hz' : z ∈ Ideal.span {f, d₀, d₁} := hz
    rw [Ideal.span_insert, Ideal.span_insert] at hz'
    rcases Submodule.mem_sup.mp hz' with ⟨a, ha, bc, hbc, rfl⟩
    rcases Submodule.mem_sup.mp hbc with ⟨b, hb, c, hc, rfl⟩
    obtain ⟨ra, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨rb, rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨rc, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have hdecomp : h * (f * ra + (d₀ * rb + d₁ * rc)) =
        f * (h * ra) + (h * d₀) * rb + (h * d₁) * rc := by ring
    rw [hdecomp]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  let mulH : (R ⧸ J_tj) →ₗ[𝕂] (R ⧸ J_rel) :=
    Submodule.mapQ J_tj J_rel (LinearMap.mulLeft 𝕂 h) hcomap_tj
  refine ⟨mulH, hle, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J_tj q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk (p := J_rel) (h * z) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    have hmem : h * z ∈ Ideal.span {f, h * d₀, h * d₁} := hq
    rw [Ideal.span_insert, Ideal.span_insert] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, bc, hbc, habc⟩
    rcases Submodule.mem_sup.mp hbc with ⟨b, hb, c, hc, rfl⟩
    obtain ⟨rb, rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨rc, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have hdiff : h * (z - (d₀ * rb + d₁ * rc)) ∈ Ideal.span {f} := by
      have heq : h * (z - (d₀ * rb + d₁ * rc)) = a := by linear_combination -habc
      rwa [heq]
    have hz_sub : z - (d₀ * rb + d₁ * rc) ∈ Ideal.span {f} := hreg _ hdiff
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change z ∈ Ideal.span {f, d₀, d₁}
    have hz_eq : z = (z - (d₀ * rb + d₁ * rc)) + d₀ * rb + d₁ * rc := by ring
    rw [hz_eq]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.span_mono (by simp) hz_sub
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J_rel q
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J_tj y
      have hsub : h * z - x ∈ J_rel := (Submodule.Quotient.eq J_rel).mp hy
      refine ⟨x, ?_, rfl⟩
      change x ∈ Ideal.span {f, h}
      have hx : x = -(h * z - x) + h * z := by ring
      rw [hx]
      exact Ideal.add_mem _ (hle (J_rel.neg_mem hsub))
        (Ideal.mul_mem_right z _ (Ideal.subset_span (by simp)))
    · rintro ⟨w, hw, hwq⟩
      have hw' : w ∈ Ideal.span {f, h} := hw
      rw [Ideal.span_insert] at hw'
      rcases Submodule.mem_sup.mp hw' with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      have ha_rel : a ∈ J_rel := Ideal.span_mono (by simp) ha
      have ha0 : J_rel.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero J_rel).mpr ha_rel
      calc mulH (Submodule.Quotient.mk z) = J_rel.mkQ (h * z) := rfl
        _ = J_rel.mkQ (a + h * z) := by rw [map_add, ha0, zero_add]
        _ = Submodule.Quotient.mk x := hwq

private lemma finiteDimensional_and_finrank_span_mul_triple {R : Type*} [CommRing R] [Algebra 𝕂 R]
    {f d₀ d₁ h : R} (hreg : ∀ z : R, h * z ∈ Ideal.span {f} → z ∈ Ideal.span {f})
    [FiniteDimensional 𝕂 (R ⧸ Ideal.span {f, d₀, d₁})]
    [FiniteDimensional 𝕂 (R ⧸ Ideal.span {f, h})] :
    FiniteDimensional 𝕂 (R ⧸ Ideal.span {f, h * d₀, h * d₁}) ∧
      Module.finrank 𝕂 (R ⧸ Ideal.span {f, h * d₀, h * d₁}) =
        Module.finrank 𝕂 (R ⧸ Ideal.span {f, h}) +
          Module.finrank 𝕂 (R ⧸ Ideal.span {f, d₀, d₁}) := by
  obtain ⟨mulH, hle, hmulH_inj, hrange_eq⟩ := mulLeft_mapQ_span_triple (𝕂 := 𝕂)
    (d₀ := d₀) (d₁ := d₁) hreg
  let J_tj : Submodule 𝕂 R := (Ideal.span {f, d₀, d₁}).restrictScalars 𝕂
  let J_rel : Submodule 𝕂 R := (Ideal.span {f, h * d₀, h * d₁}).restrictScalars 𝕂
  let J_fh : Submodule 𝕂 R := (Ideal.span {f, h}).restrictScalars 𝕂
  let e_tj := quotRestrictScalarsLinearEquiv (𝕂 := 𝕂) (Ideal.span {f, d₀, d₁})
  let e_rel := quotRestrictScalarsLinearEquiv (𝕂 := 𝕂) (Ideal.span {f, h * d₀, h * d₁})
  let e_fh := quotRestrictScalarsLinearEquiv (𝕂 := 𝕂) (Ideal.span {f, h})
  have : FiniteDimensional 𝕂 (R ⧸ J_tj) := Module.Finite.equiv e_tj
  have : FiniteDimensional 𝕂 (R ⧸ J_fh) := Module.Finite.equiv e_fh
  let eqvRange : (R ⧸ J_tj) ≃ₗ[𝕂] LinearMap.range mulH :=
    LinearEquiv.ofInjective mulH hmulH_inj
  have : FiniteDimensional 𝕂 (LinearMap.range mulH) := Module.Finite.equiv eqvRange
  let eqvCok : ((R ⧸ J_rel) ⧸ LinearMap.range mulH) ≃ₗ[𝕂] (R ⧸ J_fh) :=
    (Submodule.quotEquivOfEq _ _ hrange_eq).trans
      (Submodule.quotientQuotientEquivQuotient J_rel J_fh hle)
  have : FiniteDimensional 𝕂 ((R ⧸ J_rel) ⧸ LinearMap.range mulH) :=
    Module.Finite.equiv eqvCok.symm
  have : FiniteDimensional 𝕂 (R ⧸ J_rel) :=
    Module.Finite.of_submodule_quotient (LinearMap.range mulH)
  have : FiniteDimensional 𝕂 (R ⧸ Ideal.span {f, h * d₀, h * d₁}) :=
    Module.Finite.equiv e_rel.symm
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range mulH)
  rw [eqvCok.finrank_eq, eqvRange.symm.finrank_eq, ← e_fh.finrank_eq, ← e_tj.finrank_eq,
    ← e_rel.finrank_eq] at hadd
  exact ⟨inferInstance, hadd.symm⟩

/-- **GSV--Tjurina colength identity**: for a primitive branch parametrization `γ` of `f` with
`γ₀ ≠ 0`, `Q(γ) ≠ 0`, finite curve Tjurina colength `τ(f) < ∞`, and a unit-multiplier GSV
decomposition `(1, h, A, B)` with `h(γ) ≠ 0`,
`GSV(ℱ, f, γ) = τ(ℱ, f) - τ(f)` (and `𝕂⟦X₀, X₁⟧ / I_τ(ℱ, f)` is finite-dimensional). -/
theorem branchGSVIndex_eq_tjurina_sub {f : MvPowerSeries (Fin 2) 𝕂}
    {γ : Fin 2 → PowerSeries 𝕂} (hγ : IsPrimitiveBranchParam f γ) {ℱ : FoliationGerm 𝕂}
    {h A B : MvPowerSeries (Fin 2) 𝕂} (hGSV : ℱ.IsGSVDecomposition f 1 h A B)
    (hγ0 : γ 0 ≠ 0) (hQ : subst γ ℱ.Q ≠ 0) (hh : subst γ h ≠ 0)
    [FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ curveTjurinaIdeal f)] :
    FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ ℱ.relativeTjurinaIdeal f) ∧
      ℱ.branchGSVIndex f γ =
        (ℱ.relativeTjurinaColength f : ℤ) - (curveTjurinaColength f : ℤ) := by
  have hrel_eq : ℱ.relativeTjurinaIdeal f = Ideal.span {f, h * pderiv 0 f, h * pderiv 1 f} :=
    hGSV.relativeTjurinaIdeal_eq_of_one
  have : FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, pderiv 0 f, pderiv 1 f}) :=
    inferInstanceAs (FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ curveTjurinaIdeal f))
  have : FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, h}) :=
    hγ.finiteDimensional_quotient_span_pair hh
  obtain ⟨hfin_mul, hfr_mul⟩ := finiteDimensional_and_finrank_span_mul_triple (𝕂 := 𝕂)
    (d₀ := pderiv 0 f) (d₁ := pderiv 1 f) (fun _ hz ↦ hγ.mem_span_of_mul_mem hh hz)
  let eqvRel : (MvPowerSeries (Fin 2) 𝕂 ⧸ ℱ.relativeTjurinaIdeal f) ≃ₗ[𝕂]
      (MvPowerSeries (Fin 2) 𝕂 ⧸ Ideal.span {f, h * pderiv 0 f, h * pderiv 1 f}) :=
    (quotRestrictScalarsLinearEquiv _).trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars 𝕂) hrel_eq)).trans
        (quotRestrictScalarsLinearEquiv _).symm
  have : FiniteDimensional 𝕂 (MvPowerSeries (Fin 2) 𝕂 ⧸ ℱ.relativeTjurinaIdeal f) :=
    Module.Finite.equiv eqvRel.symm
  refine ⟨inferInstance, ?_⟩
  have hg1 : subst γ (1 : MvPowerSeries (Fin 2) 𝕂) = 1 :=
    (substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) 1).symm.trans (map_one _)
  have hg1_ne : subst γ (1 : MvPowerSeries (Fin 2) 𝕂) ≠ 0 := by
    rw [hg1]; exact one_ne_zero
  rw [hGSV.branchGSVIndex_eq_intOrder_sub hγ.constantCoeff_zero hγ.subst_self_eq_zero
    hγ0 hQ hg1_ne hh, hg1, PowerSeries.intOrder_one, sub_zero, PowerSeries.intOrder_of_ne_zero hh,
    FoliationGerm.relativeTjurinaColength_def, curveTjurinaColength_def, curveTjurinaIdeal_def,
    eqvRel.finrank_eq, hfr_mul, hγ.finrank_quotient_span_pair hh]
  omega

end IsPrimitiveBranchParam

end Field

end MvPowerSeries
