module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.Commutator

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Basic

/-!
# Twisted Spectral Triples, Twisted One-Forms, and Gauge Transformations

Odd and even unbounded twisted spectral triples `(A, H, D, ρ)` and `(A, H, D, ρ, γ)` over real or
complex `⋆`-algebras `A` acting on a complex Hilbert space `H`, compactness and finite-dimensional
constructors, the extended twisted commutator calculus `[D, a]_ρ` and inverse-twist adjoint duality
`(A, H, D, ρ⁻¹)`, the bimodule of twisted differential one-forms `Ω¹_D(A, ρ)` and the twisted gauge
transformation cocycle law, permanence under unitary conjugation and bounded self-adjoint
perturbations, the faithful untwisted bridge from `TauCeti.SpectralTriple`, and non-degenerate
infinite-dimensional compact witnesses over both `ℂ` and `ℝ`.

## Main declarations

* `NoncommutativeGeometry.TwistedSpectralTriple`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple`,
  `NoncommutativeGeometry.TwistedSpectralTriple.IsCompact`
* `NoncommutativeGeometry.TwistedSpectralTriple.ofHasCompactResolvent`,
  `NoncommutativeGeometry.TwistedSpectralTriple.ofFiniteDimensional`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.ofFiniteDimensional`
* `NoncommutativeGeometry.TwistedSpectralTriple.twistedCommutator`,
  `NoncommutativeGeometry.TwistedSpectralTriple.symm`,
  `NoncommutativeGeometry.TwistedSpectralTriple.twistedCommutator_twist_symm_star`,
  `NoncommutativeGeometry.TwistedSpectralTriple.twistedCommutator_star_of_involutive`
* `NoncommutativeGeometry.TwistedSpectralTriple.twistedOneForms`,
  `NoncommutativeGeometry.TwistedSpectralTriple.gaugeTransformOneForm`,
  `NoncommutativeGeometry.TwistedSpectralTriple.gaugeTransformOneForm_comp`
* `NoncommutativeGeometry.TwistedSpectralTriple.conj`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.conj`,
  `NoncommutativeGeometry.TwistedSpectralTriple.perturb`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.perturb`
* `NoncommutativeGeometry.TwistedSpectralTriple.ofSpectralTriple`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.ofEvenSpectralTriple`
* `NoncommutativeGeometry.exists_isCompact_evenTwistedSpectralTriple_not_finiteDimensional`,
  `NoncommutativeGeometry.exists_isCompact_evenTwistedSpectralTriple_real_not_finiteDimensional`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule lp

namespace NoncommutativeGeometry

section Structures
variable (𝕜 A H : Type*) [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]

/-- An (odd) **twisted spectral triple** `(A, H, D, ρ)` over a `𝕜`-`⋆`-algebra `A` represented by
bounded operators on a complex Hilbert space `H` with `⋆`-automorphism twist `ρ : A ≃⋆ₐ[𝕜] A`. -/
@[ext] structure TwistedSpectralTriple where
  /-- The bounded `𝕜`-linear `⋆`-representation `π : A →⋆ₙₐ[𝕜] H →L[ℂ] H`. -/
  rep : A →⋆ₙₐ[𝕜] H →L[ℂ] H
  /-- The twisting `⋆`-automorphism `ρ : A ≃⋆ₐ[𝕜] A`. -/
  twist : A ≃⋆ₐ[𝕜] A
  /-- The unbounded Dirac operator `D : dom(D) ⊆ H → H`. -/
  dirac : H →ₗ.[ℂ] H
  /-- Self-adjointness of `dirac`. -/
  isSelfAdjoint_dirac : IsSelfAdjoint dirac
  /-- Every pair `(π a, π (ρ a))` is twisted `dirac`-Lipschitz. -/
  isTwistedOperatorLipschitz_rep (a : A) :
    dirac.IsTwistedOperatorLipschitz (rep a) (rep (twist a))
  /-- Local compactness of the resolvent: `π(a) (z I - D)⁻¹` is compact for nonreal `z`. -/
  isCompactOperator_rep_mul_resolvent (a : A) {z : ℂ} (hz : z.im ≠ 0) :
    IsCompactOperator ⇑(rep a * dirac.resolvent z)

/-- An **even twisted spectral triple** equips `TwistedSpectralTriple 𝕜 A H` with a self-adjoint
involutive `ℤ/2`-grading operator `γ` commuting with `rep` and anticommuting with `dirac`. -/
@[ext] structure EvenTwistedSpectralTriple extends TwistedSpectralTriple 𝕜 A H where
  /-- The `ℤ/2`-grading operator `γ : H →L[ℂ] H`. -/
  grading : H →L[ℂ] H
  /-- Self-adjointness of `grading`. -/
  isSelfAdjoint_grading : IsSelfAdjoint grading
  /-- Involution property `γ * γ = 1`. -/
  grading_mul_grading : grading * grading = 1
  /-- Evenness of the representation: `γ` commutes with `rep a`. -/
  commute_grading_rep (a : A) : Commute grading (rep a)
  /-- Domain invariance `γ(dom D) ⊆ dom D`. -/
  grading_mem_domain (x : dirac.domain) : grading x ∈ dirac.domain
  /-- Oddness of `dirac`: `D (γ x) = -γ (D x)` on `dom D`. -/
  dirac_grading (x : dirac.domain) : dirac ⟨grading x, grading_mem_domain x⟩ = -grading (dirac x)
end Structures

namespace TwistedSpectralTriple
section BasicAPI
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]
  (T : TwistedSpectralTriple 𝕜 A H)

/-- A twisted spectral triple is **compact** when `T.dirac` has compact resolvent. -/
@[expose] def IsCompact : Prop := T.dirac.HasCompactResolvent

/-- Definitional unfolding of `T.IsCompact` as `T.dirac.HasCompactResolvent`. -/
theorem isCompact_def : T.IsCompact = T.dirac.HasCompactResolvent := rfl

/-- Characterization of `T.IsCompact` as `T.dirac.HasCompactResolvent`. -/
@[simp, grind =] theorem isCompact_iff : T.IsCompact ↔ T.dirac.HasCompactResolvent := Iff.rfl

/-- Constructor for a compact twisted spectral triple from `D.HasCompactResolvent`. -/
@[expose] def ofHasCompactResolvent (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (hlip : ∀ a : A, D.IsTwistedOperatorLipschitz (π a) (π (ρ a)))
    (hc : D.HasCompactResolvent) : TwistedSpectralTriple 𝕜 A H where
  rep := π; twist := ρ; dirac := D; isSelfAdjoint_dirac := hD
  isTwistedOperatorLipschitz_rep := hlip
  isCompactOperator_rep_mul_resolvent a {_z} hz :=
    (hc.isCompactOperator_resolvent (hD.mem_resolventSet_of_im_ne_zero hz)).mul_left (π a)

/-- The representation of `ofHasCompactResolvent π ρ D hD hlip hc` is `π`. -/
@[simp, grind =] theorem ofHasCompactResolvent_rep (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A)
    (D : H →ₗ.[ℂ] H) (hD hlip hc) : (ofHasCompactResolvent π ρ D hD hlip hc).rep = π := rfl

/-- The twist of `ofHasCompactResolvent π ρ D hD hlip hc` is `ρ`. -/
@[simp, grind =] theorem ofHasCompactResolvent_twist (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A)
    (D : H →ₗ.[ℂ] H) (hD hlip hc) : (ofHasCompactResolvent π ρ D hD hlip hc).twist = ρ := rfl

/-- The Dirac operator of `ofHasCompactResolvent π ρ D hD hlip hc` is `D`. -/
@[simp, grind =] theorem ofHasCompactResolvent_dirac (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A)
    (D : H →ₗ.[ℂ] H) (hD hlip hc) : (ofHasCompactResolvent π ρ D hD hlip hc).dirac = D := rfl

/-- `ofHasCompactResolvent` produces a compact twisted spectral triple. -/
theorem isCompact_ofHasCompactResolvent (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hlip : ∀ a : A, D.IsTwistedOperatorLipschitz (π a) (π (ρ a)))
    (hc : D.HasCompactResolvent) : (ofHasCompactResolvent π ρ D hD hlip hc).IsCompact := hc

/-- Finite-dimensional constructor for a compact twisted spectral triple on domain `⊤`. -/
@[expose] def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) : TwistedSpectralTriple 𝕜 A H :=
  ofHasCompactResolvent π ρ ((D₀ : H →ₗ[ℂ] H).toPMap ⊤)
    (LinearPMap.isSelfAdjoint_toPMap_top hD₀)
    (fun a ↦ LinearPMap.IsTwistedOperatorLipschitz.toPMap_top D₀ (π a) (π (ρ a)))
    (.of_isCompactOperator_resolvent (LinearPMap.isSelfAdjoint_toPMap_top hD₀).I_mem_resolventSet
      (isCompactOperator_of_locallyCompactSpace_dom _))

/-- The representation of `ofFiniteDimensional π ρ D₀ hD₀` is `π`. -/
@[simp, grind =] theorem ofFiniteDimensional_rep [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀) :
    (ofFiniteDimensional π ρ D₀ hD₀).rep = π := rfl

/-- The twist of `ofFiniteDimensional π ρ D₀ hD₀` is `ρ`. -/
@[simp, grind =] theorem ofFiniteDimensional_twist [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀) :
    (ofFiniteDimensional π ρ D₀ hD₀).twist = ρ := rfl

/-- The Dirac operator of `ofFiniteDimensional π ρ D₀ hD₀` is `(D₀ : H →ₗ[ℂ] H).toPMap ⊤`. -/
@[simp, grind =] theorem ofFiniteDimensional_dirac [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀) :
    (ofFiniteDimensional π ρ D₀ hD₀).dirac = (D₀ : H →ₗ[ℂ] H).toPMap ⊤ := rfl

/-- `ofFiniteDimensional` produces a compact twisted spectral triple. -/
theorem isCompact_ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) :
    (ofFiniteDimensional π ρ D₀ hD₀).IsCompact :=
  .of_isCompactOperator_resolvent (LinearPMap.isSelfAdjoint_toPMap_top hD₀).I_mem_resolventSet
    (isCompactOperator_of_locallyCompactSpace_dom _)

/-- The domain of `T.dirac` is dense in `H`. -/
theorem dense_domain : Dense (T.dirac.domain : Set H) := S_dense where
  S_dense := T.isSelfAdjoint_dirac.dense_domain

/-- Every represented algebra element `T.rep a` preserves `T.dirac.domain`. -/
theorem rep_mem_domain (a : A) (x : T.dirac.domain) : T.rep a x ∈ T.dirac.domain :=
  (T.isTwistedOperatorLipschitz_rep a).map_mem_domain x

/-- Mirror compactness condition: `(z I - D)⁻¹ π(a)` is compact for every `a` and `z.im ≠ 0`. -/
theorem isCompactOperator_resolvent_mul_rep {A' : Type*} [NonUnitalNonAssocSemiring A']
    [Module 𝕜 A'] [InvolutiveStar A'] (T' : TwistedSpectralTriple 𝕜 A' H) (a : A') {z : ℂ}
    (hz : z.im ≠ 0) : IsCompactOperator ⇑(T'.dirac.resolvent z * T'.rep a) := by
  have hcz : (starRingEnd ℂ z).im ≠ 0 := by simpa using hz
  have hst := (T'.isCompactOperator_rep_mul_resolvent (star a) hcz).star
  rwa [star_mul, map_star, star_star, ContinuousLinearMap.star_eq_adjoint,
    T'.isSelfAdjoint_dirac.adjoint_resolvent
      (T'.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (hcz : RCLike.im _ ≠ 0)),
    RCLike.conj_conj] at hst
end BasicAPI

section TwistedCommutator
variable {𝕜 H : Type*} [CommSemiring 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]

/-- The bounded extended twisted commutator `[D, π(a)]_{π(ρ(a))} : H →L[ℂ] H` of `T`. -/
def twistedCommutator {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (a : A) : H →L[ℂ] H :=
  T.dirac.twistedCommutatorCLM T.dense_domain (T.isTwistedOperatorLipschitz_rep a)

/-- Definitional unfolding of `T.twistedCommutator a` as `T.dirac.twistedCommutatorCLM`. -/
theorem twistedCommutator_def {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (a : A) :
    T.twistedCommutator a =
      T.dirac.twistedCommutatorCLM T.dense_domain (T.isTwistedOperatorLipschitz_rep a) := by rfl

/-- On `x : T.dirac.domain`, `T.twistedCommutator a` acts by `D (π a x) - π (ρ a) (D x)`. -/
@[simp, grind =] theorem apply_twistedCommutator_domain {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (a : A) (x : T.dirac.domain) :
    T.twistedCommutator a (x : H) =
      T.dirac ⟨T.rep a x, T.rep_mem_domain a x⟩ - T.rep (T.twist a) (T.dirac x) :=
  T.dirac.twistedCommutatorCLM_apply_coe T.dense_domain (T.isTwistedOperatorLipschitz_rep a) x

/-- Uniqueness of `T.twistedCommutator a` from evaluation on `T.dirac.domain`. -/
theorem twistedCommutator_eq_of_domain {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a : A) {K : H →L[ℂ] H}
    (hK : ∀ x : T.dirac.domain,
      K (x : H) = T.dirac ⟨T.rep a x, T.rep_mem_domain a x⟩ - T.rep (T.twist a) (T.dirac x)) :
    T.twistedCommutator a = K :=
  T.dirac.twistedCommutatorCLM_unique T.dense_domain (T.isTwistedOperatorLipschitz_rep a) hK

/-- The extended twisted commutator vanishes at `0`. -/
@[simp] theorem twistedCommutator_zero {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) : T.twistedCommutator 0 = 0 := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    (LinearPMap.IsTwistedOperatorLipschitz.zero T.dirac) (map_zero T.rep)
    (by rw [map_zero, map_zero]), T.dirac.twistedCommutatorCLM_zero]

/-- Additivity of `T.twistedCommutator`: `[D, a + b]_ρ = [D, a]_ρ + [D, b]_ρ`. -/
@[simp] theorem twistedCommutator_add {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a b : A) :
    T.twistedCommutator (a + b) = T.twistedCommutator a + T.twistedCommutator b := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    ((T.isTwistedOperatorLipschitz_rep a).add (T.isTwistedOperatorLipschitz_rep b))
    (map_add T.rep a b) (by rw [map_add, map_add]),
    T.dirac.twistedCommutatorCLM_add T.dense_domain (T.isTwistedOperatorLipschitz_rep a)
      (T.isTwistedOperatorLipschitz_rep b),
    ← twistedCommutator_def, ← twistedCommutator_def]

/-- Negation rule for `T.twistedCommutator`: `[D, -a]_ρ = -[D, a]_ρ`. -/
@[simp] theorem twistedCommutator_neg {A : Type*} [NonUnitalNonAssocRing A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a : A) :
    T.twistedCommutator (-a) = -T.twistedCommutator a := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    (T.isTwistedOperatorLipschitz_rep a).neg (map_neg T.rep a) (by rw [map_neg, map_neg]),
    T.dirac.twistedCommutatorCLM_neg T.dense_domain (T.isTwistedOperatorLipschitz_rep a),
    ← twistedCommutator_def]

/-- Subtraction rule for `T.twistedCommutator`: `[D, a - b]_ρ = [D, a]_ρ - [D, b]_ρ`. -/
@[simp] theorem twistedCommutator_sub {A : Type*} [NonUnitalNonAssocRing A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a b : A) :
    T.twistedCommutator (a - b) = T.twistedCommutator a - T.twistedCommutator b := by
  rw [sub_eq_add_neg, twistedCommutator_add, twistedCommutator_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `T.twistedCommutator` over `𝕜`: `[D, c • a]_ρ = c • [D, a]_ρ`. -/
@[simp] theorem twistedCommutator_smul [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H)
    (c : 𝕜) (a : A) : T.twistedCommutator (c • a) = c • T.twistedCommutator a := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    ((T.isTwistedOperatorLipschitz_rep a).smul (c • (1 : ℂ)))
    (by rw [map_smul, ← smul_one_smul ℂ c (T.rep a)])
    (by rw [map_smul, map_smul, ← smul_one_smul ℂ c (T.rep (T.twist a))]),
    T.dirac.twistedCommutatorCLM_smul T.dense_domain (c • (1 : ℂ))
      (T.isTwistedOperatorLipschitz_rep a),
    smul_one_smul, ← twistedCommutator_def]

/-- **Twisted Leibniz rule**: `[D, a * b]_ρ = [D, a]_ρ * π(b) + π(ρ(a)) * [D, b]_ρ`. -/
@[simp] theorem twistedCommutator_mul {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a b : A) :
    T.twistedCommutator (a * b) =
      T.twistedCommutator a * T.rep b + T.rep (T.twist a) * T.twistedCommutator b := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    ((T.isTwistedOperatorLipschitz_rep a).mul (T.isTwistedOperatorLipschitz_rep b))
    (map_mul T.rep a b) (by rw [map_mul, map_mul]),
    T.dirac.twistedCommutatorCLM_mul T.dense_domain (T.isTwistedOperatorLipschitz_rep a)
      (T.isTwistedOperatorLipschitz_rep b),
    ← twistedCommutator_def, ← twistedCommutator_def]

/-- For a unital algebra `A` with unital representation `T.rep 1 = 1`, `[D, 1]_ρ = 0`. -/
theorem twistedCommutator_one {A : Type*} [NonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (h1 : T.rep 1 = 1) : T.twistedCommutator 1 = 0 := by
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    (LinearPMap.IsTwistedOperatorLipschitz.one T.dirac) h1 (by rw [map_one, h1]),
    T.dirac.twistedCommutatorCLM_one]

/-- Dual **inverse-twist spectral triple** `(A, H, D, ρ⁻¹)` induced by Hilbert-space adjoints. -/
@[expose] def symm {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [InvolutiveStar A]
    (T : TwistedSpectralTriple 𝕜 A H) : TwistedSpectralTriple 𝕜 A H where
  rep := T.rep; twist := T.twist.symm; dirac := T.dirac
  isSelfAdjoint_dirac := T.isSelfAdjoint_dirac
  isTwistedOperatorLipschitz_rep b := by
    have hst := (T.isTwistedOperatorLipschitz_rep (T.twist.symm (star b))).star
      T.isSelfAdjoint_dirac
    rwa [T.twist.apply_symm_apply, ← map_star T.rep (star b), star_star,
      ← map_star T.rep, ← map_star T.twist.symm, star_star] at hst
  isCompactOperator_rep_mul_resolvent := T.isCompactOperator_rep_mul_resolvent

/-- The representation of `T.symm` is `T.rep`. -/
@[simp, grind =] theorem symm_rep {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) : T.symm.rep = T.rep := rfl

/-- The twist of `T.symm` is `T.twist.symm`. -/
@[simp, grind =] theorem symm_twist {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) : T.symm.twist = T.twist.symm := rfl

/-- The Dirac operator of `T.symm` is `T.dirac`. -/
@[simp, grind =] theorem symm_dirac {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) : T.symm.dirac = T.dirac := rfl

/-- Taking `symm` twice recovers the original twisted spectral triple. -/
@[simp] theorem symm_symm {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) : T.symm.symm = T :=
  TwistedSpectralTriple.ext rfl rfl rfl

/-- Compactness is invariant under passing to the inverse twist `T.symm`. -/
@[grind =] theorem isCompact_symm_iff {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) : T.symm.IsCompact ↔ T.IsCompact :=
  Iff.rfl

/-- When `T.twist` is involutive, `T.symm = T`. -/
theorem symm_eq_self_of_involutive {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) (hρ : Function.Involutive T.twist) :
    T.symm = T :=
  TwistedSpectralTriple.ext rfl (by ext a; exact T.twist.symm_apply_eq.mpr (hρ a).symm) rfl

/-- **Adjoint rule for twisted commutators**: `[D, ρ⁻¹(star a)]_ρ = -star ([D, a]_{ρ⁻¹})`. -/
theorem twistedCommutator_twist_symm_star {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) (a : A) :
    T.twistedCommutator (T.twist.symm (star a)) = -star (T.symm.twistedCommutator a) := by
  have ha := T.symm.isTwistedOperatorLipschitz_rep a
  rw [twistedCommutator_def, LinearPMap.twistedCommutatorCLM_congr T.dense_domain _
    (ha.star T.isSelfAdjoint_dirac)
    (by rw [symm_rep, symm_twist, ← map_star T.rep, ← map_star T.twist.symm])
    (by rw [T.twist.apply_symm_apply, symm_rep, map_star]),
    T.dirac.twistedCommutatorCLM_star T.isSelfAdjoint_dirac ha, T.symm.twistedCommutator_def a]
  rfl

/-- Taking the Hilbert-space adjoint of `[D, a]_ρ` yields `-[D, ρ(star a)]_{ρ⁻¹}`. -/
theorem star_twistedCommutator {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
    [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) (a : A) :
    star (T.twistedCommutator a) = -T.symm.twistedCommutator (T.twist (star a)) := by
  have h := T.symm.twistedCommutator_twist_symm_star a
  rw [symm_twist, StarAlgEquiv.symm_symm, symm_symm] at h
  rw [h, neg_neg]

/-- Norm identity `‖[D, ρ⁻¹(star a)]_ρ‖ = ‖[D, a]_{ρ⁻¹}‖`. -/
theorem norm_twistedCommutator_twist_symm_star {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H) (a : A) :
    ‖T.twistedCommutator (T.twist.symm (star a))‖ = ‖T.symm.twistedCommutator a‖ := by
  rw [twistedCommutator_twist_symm_star, norm_neg, norm_star]

/-- For an involutive twist `ρ`, `[D, star a]_ρ = -star ([D, ρ a]_ρ)`. -/
theorem twistedCommutator_star_of_involutive {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H)
    (hρ : Function.Involutive T.twist) (a : A) :
    T.twistedCommutator (star a) = -star (T.twistedCommutator (T.twist a)) := by
  have h := T.twistedCommutator_twist_symm_star (T.twist a)
  rwa [T.symm_eq_self_of_involutive hρ, map_star, T.twist.symm_apply_apply] at h

/-- For an involutive twist `ρ`, `star ([D, a]_ρ) = -[D, ρ(star a)]_ρ`. -/
theorem star_twistedCommutator_of_involutive {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [InvolutiveStar A] (T : TwistedSpectralTriple 𝕜 A H)
    (hρ : Function.Involutive T.twist) (a : A) :
    star (T.twistedCommutator a) = -T.twistedCommutator (T.twist (star a)) := by
  rw [T.star_twistedCommutator a, T.symm_eq_self_of_involutive hρ]
end TwistedCommutator

section TwistedOneFormsAndGauge
variable {𝕜 H : Type*} [CommSemiring 𝕜] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]

/-- The `𝕜`-submodule of **twisted differential one-forms**
`Ω¹_D(A, ρ) = span_𝕜 {π(a) [D, π(b)]_{π(ρ(b))}}`. -/
def twistedOneForms {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) : Submodule 𝕜 (H →L[ℂ] H) :=
  Submodule.span 𝕜 {ω : H →L[ℂ] H | ∃ a b : A, ω = T.rep a * T.twistedCommutator b}

/-- Definitional unfolding of `T.twistedOneForms` as a `Submodule.span` over `𝕜`. -/
theorem twistedOneForms_def {A : Type*} [NonUnitalSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) :
    T.twistedOneForms =
      Submodule.span 𝕜 {ω : H →L[ℂ] H | ∃ a b : A, ω = T.rep a * T.twistedCommutator b} := by rfl

/-- Generators `π(a) [D, b]_ρ` belong to `T.twistedOneForms`. -/
theorem rep_mul_twistedCommutator_mem_twistedOneForms {A : Type*} [NonUnitalSemiring A]
    [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H) (a b : A) :
    T.rep a * T.twistedCommutator b ∈ T.twistedOneForms :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- When `A` is unital with `T.rep 1 = 1`, every `[D, b]_ρ` belongs to `T.twistedOneForms`. -/
theorem twistedCommutator_mem_twistedOneForms {A : Type*} [Semiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (h1 : T.rep 1 = 1) (b : A) :
    T.twistedCommutator b ∈ T.twistedOneForms := by
  rw [← one_mul (T.twistedCommutator b), ← h1]
  exact T.rep_mul_twistedCommutator_mem_twistedOneForms 1 b

/-- Left `π(A)`-module closure of `Ω¹_D(A, ρ)`. -/
theorem mul_mem_twistedOneForms_left [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*}
    [NonUnitalSemiring A] [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H) (x : A)
    {ω : H →L[ℂ] H} (hω : ω ∈ T.twistedOneForms) : T.rep x * ω ∈ T.twistedOneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact T.twistedOneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [mul_smul_comm]; exact T.twistedOneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩; rw [← mul_assoc, ← map_mul]
  exact T.rep_mul_twistedCommutator_mem_twistedOneForms (x * a) b

/-- Right `π(A)`-module closure of `Ω¹_D(A, ρ)` via the twisted Leibniz rule. -/
theorem mul_mem_twistedOneForms_right [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*}
    [NonUnitalRing A] [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H) (x : A)
    {ω : H →L[ℂ] H} (hω : ω ∈ T.twistedOneForms) : ω * T.rep x ∈ T.twistedOneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [add_mul]; exact T.twistedOneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact T.twistedOneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩
  rw [show T.rep a * T.twistedCommutator b * T.rep x =
      T.rep a * T.twistedCommutator (b * x) + T.rep (-(a * T.twist b)) * T.twistedCommutator x by
    rw [T.twistedCommutator_mul b x, map_neg, map_mul, mul_add]
    simp only [mul_assoc, neg_mul]; abel]
  exact T.twistedOneForms.add_mem (T.rep_mul_twistedCommutator_mem_twistedOneForms _ _)
    (T.rep_mul_twistedCommutator_mem_twistedOneForms _ _)

/-- **Twisted gauge transformation** of a gauge potential `Aρ : H →L[ℂ] H` by `u : A`:
`Aρ^u = π(ρ(u)) [D, u^*]_ρ + π(ρ(u)) Aρ π(u^*)`. -/
def gaugeTransformOneForm {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (u : A) (Aρ : H →L[ℂ] H) : H →L[ℂ] H :=
  T.rep (T.twist u) * T.twistedCommutator (star u) + T.rep (T.twist u) * Aρ * T.rep (star u)

/-- Definitional formula for `T.gaugeTransformOneForm u Aρ`. -/
theorem gaugeTransformOneForm_def {A : Type*} [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (u : A) (Aρ : H →L[ℂ] H) :
    T.gaugeTransformOneForm u Aρ =
      T.rep (T.twist u) * T.twistedCommutator (star u) +
        T.rep (T.twist u) * Aρ * T.rep (star u) := by rfl

/-- Pointwise evaluation of `T.gaugeTransformOneForm u Aρ` on `x : H`. -/
@[simp, grind =] theorem gaugeTransformOneForm_apply {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H) (u : A) (Aρ : H →L[ℂ] H) (x : H) :
    T.gaugeTransformOneForm u Aρ x =
      T.rep (T.twist u) (T.twistedCommutator (star u) x) +
        T.rep (T.twist u) (Aρ (T.rep (star u) x)) := by rfl

/-- Pure-gauge potential `T.gaugeTransformOneForm u 0 = π(ρ(u)) [D, u^*]_ρ`. -/
@[simp, grind =] theorem gaugeTransformOneForm_zero_right {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A] (T : TwistedSpectralTriple 𝕜 A H)
    (u : A) : T.gaugeTransformOneForm u 0 = T.rep (T.twist u) * T.twistedCommutator (star u) := by
  simp [gaugeTransformOneForm_def]

/-- Identity gauge transformation law: when `T.rep 1 = 1`, `Aρ^1 = Aρ`. -/
@[simp] theorem gaugeTransformOneForm_one {A : Type*} [Semiring A] [Module 𝕜 A] [StarRing A]
    (T : TwistedSpectralTriple 𝕜 A H) (h1 : T.rep 1 = 1) (Aρ : H →L[ℂ] H) :
    T.gaugeTransformOneForm 1 Aρ = Aρ := by
  rw [gaugeTransformOneForm_def, map_one, star_one, T.twistedCommutator_one h1, h1, mul_zero,
    zero_add, one_mul, mul_one]

/-- Twisted gauge transformations preserve the twisted one-form submodule `T.twistedOneForms`. -/
theorem gaugeTransformOneForm_mem_twistedOneForms [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
    [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {A : Type*} [NonUnitalRing A] [Module 𝕜 A] [Star A]
    (T : TwistedSpectralTriple 𝕜 A H) (u : A) {Aρ : H →L[ℂ] H} (hA : Aρ ∈ T.twistedOneForms) :
    T.gaugeTransformOneForm u Aρ ∈ T.twistedOneForms := by
  rw [gaugeTransformOneForm_def]
  exact T.twistedOneForms.add_mem
    (T.rep_mul_twistedCommutator_mem_twistedOneForms (T.twist u) (star u))
    (T.mul_mem_twistedOneForms_right (star u) (T.mul_mem_twistedOneForms_left (T.twist u) hA))

/-- **Twisted gauge cocycle law**: when `T.rep 1 = 1` and `v * star v = 1`,
`(Aρ^v)^u = Aρ^{u * v}`. -/
theorem gaugeTransformOneForm_comp {A : Type*} [Semiring A] [Module 𝕜 A] [StarRing A]
    (T : TwistedSpectralTriple 𝕜 A H) (h1 : T.rep 1 = 1) (u : A) {v : A} (hv : v * star v = 1)
    (Aρ : H →L[ℂ] H) :
    T.gaugeTransformOneForm u (T.gaugeTransformOneForm v Aρ) =
      T.gaugeTransformOneForm (u * v) Aρ := by
  have hvρ : T.rep (T.twist v) * T.rep (T.twist (star v)) = 1 := by
    rw [← map_mul T.rep, ← map_mul T.twist, hv, map_one, h1]
  rw [gaugeTransformOneForm_def, gaugeTransformOneForm_def, gaugeTransformOneForm_def,
    star_mul, T.twistedCommutator_mul (star v) (star u), map_mul T.twist u v,
    map_mul T.rep (T.twist u) (T.twist v), map_mul T.rep (star v) (star u), mul_add, mul_add,
    add_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (T.rep (T.twist v)) (T.rep (T.twist (star v))), hvρ, one_mul]
  abel
end TwistedOneFormsAndGauge

section PermanenceAndBridge
variable {𝕜 A H H' : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Module 𝕜 (H' →L[ℂ] H')]

/-- **Unitary conjugation** of a twisted spectral triple along `U : H ≃ₗᵢ[ℂ] H'`. -/
@[expose] def conj [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')]
    (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') : TwistedSpectralTriple 𝕜 A H' where
  rep :=
    { toFun a := U.conjStarAlgEquiv (T.rep a)
      map_smul' c a := by
        simp only [MonoidHom.id_apply]
        rw [map_smul, ← smul_one_smul ℂ c (T.rep a), map_smul, smul_one_smul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' a b := by rw [map_add, map_add]
      map_mul' a b := by rw [map_mul, map_mul]
      map_star' a := by rw [map_star, map_star] }
  twist := T.twist; dirac := LinearPMap.unitaryConj U T.dirac
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_unitaryConj T.isSelfAdjoint_dirac
  isTwistedOperatorLipschitz_rep a := (T.isTwistedOperatorLipschitz_rep a).unitaryConj U
  isCompactOperator_rep_mul_resolvent a {z} hz := by
    change IsCompactOperator
      ⇑(U.conjStarAlgEquiv (T.rep a) * (LinearPMap.unitaryConj U T.dirac).resolvent z)
    rw [LinearPMap.resolvent_unitaryConj U
      (T.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (z := z) hz), ← map_mul]
    exact (T.isCompactOperator_rep_mul_resolvent a hz).conjStarAlgEquiv U

/-- The representation of `T.conj U` is `T.rep` conjugated by `U.conjStarAlgEquiv`. -/
@[simp, grind =] theorem conj_rep_apply [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H')
    (a : A) : (T.conj U).rep a = U.conjStarAlgEquiv (T.rep a) := rfl

/-- Unitary conjugation leaves the twist `T.twist` unchanged. -/
@[simp, grind =] theorem conj_twist [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    (T.conj U).twist = T.twist := rfl

/-- The Dirac operator of `T.conj U` is `LinearPMap.unitaryConj U T.dirac`. -/
@[simp, grind =] theorem conj_dirac [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    (T.conj U).dirac = LinearPMap.unitaryConj U T.dirac := rfl

/-- Unitary conjugation transports `T.twistedCommutator a` via `U.conjStarAlgEquiv`. -/
@[simp] theorem conj_twistedCommutator [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H')
    (a : A) : (T.conj U).twistedCommutator a = U.conjStarAlgEquiv (T.twistedCommutator a) := by
  rw [twistedCommutator_def, twistedCommutator_def]
  exact LinearPMap.twistedCommutatorCLM_unitaryConj U T.dense_domain (T.conj U).dense_domain
    (T.isTwistedOperatorLipschitz_rep a) _

/-- Unitary conjugation preserves compactness of a twisted spectral triple. -/
theorem isCompact_conj_iff [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (T : TwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    (T.conj U).IsCompact ↔ T.IsCompact := by
  rw [isCompact_iff, isCompact_iff, conj_dirac,
    (LinearPMap.isSelfAdjoint_unitaryConj T.isSelfAdjoint_dirac)
      |>.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    T.isSelfAdjoint_dirac.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    LinearPMap.resolvent_unitaryConj U T.isSelfAdjoint_dirac.I_mem_resolventSet]
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjStarAlgEquiv U⟩
  have h' := h.conjStarAlgEquiv U.symm
  rwa [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] at h'

/-- **Bounded self-adjoint perturbation** `(V : H →ₗ[ℂ] H) +ᵥ T.dirac` of `T`. -/
@[expose] def perturb (T : TwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H) (hV : IsSelfAdjoint V) :
    TwistedSpectralTriple 𝕜 A H where
  rep := T.rep; twist := T.twist; dirac := (V : H →ₗ[ℂ] H) +ᵥ T.dirac
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_perturb_bounded T.isSelfAdjoint_dirac hV
  isTwistedOperatorLipschitz_rep a := (T.isTwistedOperatorLipschitz_rep a).vadd V
  isCompactOperator_rep_mul_resolvent a {z} hz := by
    have hD' := LinearPMap.isSelfAdjoint_perturb_bounded T.isSelfAdjoint_dirac hV
    rw [LinearPMap.resolvent_vadd_eq_resolvent_mul V
      (T.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (z := z) hz)
      (hD'.mem_resolventSet_of_im_ne_zero (z := z) hz), ← mul_assoc]
    exact (T.isCompactOperator_rep_mul_resolvent a hz).mul_right _

/-- Bounded perturbation leaves `T.rep` unchanged. -/
@[simp, grind =] theorem perturb_rep (T : TwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H) (hV) :
    (T.perturb V hV).rep = T.rep := rfl

/-- Bounded perturbation leaves `T.twist` unchanged. -/
@[simp, grind =] theorem perturb_twist (T : TwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H) (hV) :
    (T.perturb V hV).twist = T.twist := rfl

/-- The Dirac operator of `T.perturb V hV` is `(V : H →ₗ[ℂ] H) +ᵥ T.dirac`. -/
@[simp, grind =] theorem perturb_dirac (T : TwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H) (hV) :
    (T.perturb V hV).dirac = (V : H →ₗ[ℂ] H) +ᵥ T.dirac := rfl

/-- Perturbation formula: `[V + D, a]_ρ = [D, a]_ρ + (V * π(a) - π(ρ(a)) * V)`. -/
@[simp] theorem perturb_twistedCommutator (T : TwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H)
    (hV : IsSelfAdjoint V) (a : A) :
    (T.perturb V hV).twistedCommutator a =
      T.twistedCommutator a + (V * T.rep a - T.rep (T.twist a) * V) := by
  rw [twistedCommutator_def, twistedCommutator_def]
  exact LinearPMap.twistedCommutatorCLM_vadd V T.dense_domain (T.isTwistedOperatorLipschitz_rep a) _

/-- Compactness is preserved under bounded self-adjoint perturbations. -/
theorem IsCompact.perturb {T : TwistedSpectralTriple 𝕜 A H} (hT : T.IsCompact) (V : H →L[ℂ] H)
    (hV : IsSelfAdjoint V) : (T.perturb V hV).IsCompact := by
  have hD' := LinearPMap.isSelfAdjoint_perturb_bounded T.isSelfAdjoint_dirac hV
  rw [isCompact_iff, perturb_dirac,
    hD'.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    LinearPMap.resolvent_vadd_eq_resolvent_mul V
      T.isSelfAdjoint_dirac.I_mem_resolventSet hD'.I_mem_resolventSet]
  exact (hT.isCompactOperator_resolvent T.isSelfAdjoint_dirac.I_mem_resolventSet).mul_right _

/-- **Untwisted bridge**: every untwisted `TauCeti.SpectralTriple B H` embeds into
`TwistedSpectralTriple ℂ B H` with identity twist `StarAlgEquiv.refl ℂ B`. -/
@[expose] def ofSpectralTriple {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (S : TauCeti.SpectralTriple B H) : TwistedSpectralTriple ℂ B H where
  rep := S.rep; twist := StarAlgEquiv.refl ℂ B; dirac := S.dirac
  isSelfAdjoint_dirac := S.isSelfAdjoint_dirac
  isTwistedOperatorLipschitz_rep a :=
    LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr (S.isOperatorLipschitz_rep a)
  isCompactOperator_rep_mul_resolvent := S.isCompactOperator_rep_mul_resolvent

/-- The representation of `ofSpectralTriple S` is `S.rep`. -/
@[simp, grind =] theorem ofSpectralTriple_rep {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (S : TauCeti.SpectralTriple B H) :
    (ofSpectralTriple S).rep = S.rep := rfl

/-- The twist of `ofSpectralTriple S` is `StarAlgEquiv.refl ℂ B`. -/
@[simp, grind =] theorem ofSpectralTriple_twist {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (S : TauCeti.SpectralTriple B H) :
    (ofSpectralTriple S).twist = StarAlgEquiv.refl ℂ B := rfl

/-- The Dirac operator of `ofSpectralTriple S` is `S.dirac`. -/
@[simp, grind =] theorem ofSpectralTriple_dirac {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (S : TauCeti.SpectralTriple B H) :
    (ofSpectralTriple S).dirac = S.dirac := rfl

/-- `ofSpectralTriple S` is compact iff `S` is compact. -/
@[grind =] theorem isCompact_ofSpectralTriple_iff {B : Type*}
    [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B] (S : TauCeti.SpectralTriple B H) :
    (ofSpectralTriple S).IsCompact ↔ S.IsCompact := Iff.rfl

/-- The twisted commutator of `ofSpectralTriple S` coincides with `S.commutator`. -/
@[simp] theorem ofSpectralTriple_twistedCommutator {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (S : TauCeti.SpectralTriple B H) (b : B) :
    (ofSpectralTriple S).twistedCommutator b = S.commutator b := by
  rw [twistedCommutator_def]
  exact S.dirac.twistedCommutatorCLM_self S.dense_domain _

/-- The twisted one-forms of `ofSpectralTriple S` coincide with `S.oneForms`. -/
@[simp] theorem ofSpectralTriple_twistedOneForms {B : Type*} [NonUnitalSemiring B] [Module ℂ B]
    [Star B] (S : TauCeti.SpectralTriple B H) :
    (ofSpectralTriple S).twistedOneForms = S.oneForms := by
  rw [twistedOneForms_def]
  change Submodule.span ℂ _ =
    Submodule.span ℂ {ω : H →L[ℂ] H | ∃ a b : B, ω = S.rep a * S.commutator b}
  congr 1; ext ω; simp
end PermanenceAndBridge
end TwistedSpectralTriple

namespace EvenTwistedSpectralTriple
variable {𝕜 A H H' : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Module 𝕜 (H' →L[ℂ] H')]

/-- An even twisted spectral triple is **compact** when its underlying triple is compact. -/
@[expose] def IsCompact (E : EvenTwistedSpectralTriple 𝕜 A H) : Prop :=
  E.toTwistedSpectralTriple.IsCompact

/-- Definitional unfolding of `E.IsCompact`. -/
theorem isCompact_def (E : EvenTwistedSpectralTriple 𝕜 A H) :
    E.IsCompact = E.toTwistedSpectralTriple.IsCompact := rfl

/-- Characterization of `E.IsCompact` via `E.dirac.HasCompactResolvent`. -/
@[simp, grind =] theorem isCompact_iff (E : EvenTwistedSpectralTriple 𝕜 A H) :
    E.IsCompact ↔ E.dirac.HasCompactResolvent := Iff.rfl

/-- The grading operator of an even twisted spectral triple is self-adjoint under `star`. -/
@[simp] theorem star_grading (E : EvenTwistedSpectralTriple 𝕜 A H) :
    star E.grading = E.grading := E.isSelfAdjoint_grading.star_eq

/-- Finite-dimensional constructor for a compact even twisted spectral triple. -/
@[expose] def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) (γ : H →L[ℂ] H)
    (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1) (hγπ : ∀ a, Commute γ (π a))
    (hγD : γ * D₀ = -(D₀ * γ)) : EvenTwistedSpectralTriple 𝕜 A H where
  toTwistedSpectralTriple := TwistedSpectralTriple.ofFiniteDimensional π ρ D₀ hD₀
  grading := γ; isSelfAdjoint_grading := hγ; grading_mul_grading := hγγ; commute_grading_rep := hγπ
  grading_mem_domain _ := Submodule.mem_top
  dirac_grading := fun ⟨x, _⟩ ↦ by
    have h := congrArg (fun L : H →L[ℂ] H ↦ L x) hγD
    simp only [_root_.neg_apply, mul_apply_eq_comp] at h
    exact neg_eq_iff_eq_neg.mp h.symm

/-- Underlying twisted spectral triple of `EvenTwistedSpectralTriple.ofFiniteDimensional`. -/
@[simp, grind =] theorem ofFiniteDimensional_toTwistedSpectralTriple [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀) (γ : H →L[ℂ] H)
    (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π ρ D₀ hD₀ γ hγ hγγ hγπ hγD).toTwistedSpectralTriple =
      TwistedSpectralTriple.ofFiniteDimensional π ρ D₀ hD₀ := rfl

/-- Grading operator of `EvenTwistedSpectralTriple.ofFiniteDimensional`. -/
@[simp, grind =] theorem ofFiniteDimensional_grading [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀) (γ : H →L[ℂ] H)
    (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π ρ D₀ hD₀ γ hγ hγγ hγπ hγD).grading = γ := rfl

/-- `EvenTwistedSpectralTriple.ofFiniteDimensional` produces a compact triple. -/
theorem isCompact_ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (ρ : A ≃⋆ₐ[𝕜] A) (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) (γ : H →L[ℂ] H)
    (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1) (hγπ : ∀ a, Commute γ (π a))
    (hγD : γ * D₀ = -(D₀ * γ)) :
    (ofFiniteDimensional π ρ D₀ hD₀ γ hγ hγγ hγπ hγD).IsCompact :=
  TwistedSpectralTriple.isCompact_ofFiniteDimensional π ρ D₀ hD₀

/-- **Unitary conjugation** of an even twisted spectral triple along `U : H ≃ₗᵢ[ℂ] H'`. -/
@[expose] def conj [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')]
    (E : EvenTwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    EvenTwistedSpectralTriple 𝕜 A H' where
  toTwistedSpectralTriple := E.toTwistedSpectralTriple.conj U
  grading := U.conjStarAlgEquiv E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading.map U.conjStarAlgEquiv
  grading_mul_grading := by rw [← map_mul, E.grading_mul_grading, map_one]
  commute_grading_rep a := (E.commute_grading_rep a).map U.conjStarAlgEquiv
  grading_mem_domain x := by
    change U.conjStarAlgEquiv E.grading x ∈ (LinearPMap.unitaryConj U E.dirac).domain
    rw [LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
    exact E.grading_mem_domain ⟨U.symm x, (LinearPMap.mem_unitaryConj_domain_iff).mp x.2⟩
  dirac_grading := fun ⟨x, hx⟩ ↦ by
    let y : E.dirac.domain := ⟨U.symm x, (LinearPMap.mem_unitaryConj_domain_iff).mp hx⟩
    have hxdom : U.conjStarAlgEquiv E.grading x ∈ (LinearPMap.unitaryConj U E.dirac).domain := by
      rw [LinearPMap.mem_unitaryConj_domain_iff,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
      exact E.grading_mem_domain y
    change LinearPMap.unitaryConj U E.dirac ⟨U.conjStarAlgEquiv E.grading x, hxdom⟩ =
      -(U.conjStarAlgEquiv E.grading) (LinearPMap.unitaryConj U E.dirac ⟨x, hx⟩)
    rw [LinearPMap.unitaryConj_apply,
      show (⟨U.symm (U.conjStarAlgEquiv E.grading x), _⟩ : E.dirac.domain) =
        ⟨E.grading y, E.grading_mem_domain y⟩ from Subtype.ext (by simp [y]),
      LinearPMap.unitaryConj_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply, E.dirac_grading y, map_neg]

/-- Underlying twisted spectral triple of `E.conj U`. -/
@[simp, grind =] theorem conj_toTwistedSpectralTriple [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (E : EvenTwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    (E.conj U).toTwistedSpectralTriple = E.toTwistedSpectralTriple.conj U := rfl

/-- Grading operator of `E.conj U`. -/
@[simp, grind =] theorem conj_grading [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    [IsScalarTower 𝕜 ℂ (H' →L[ℂ] H')] (E : EvenTwistedSpectralTriple 𝕜 A H) (U : H ≃ₗᵢ[ℂ] H') :
    (E.conj U).grading = U.conjStarAlgEquiv E.grading := rfl

/-- **Bounded odd self-adjoint perturbation** of an even twisted spectral triple. -/
@[expose] def perturb (E : EvenTwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H) (hV : IsSelfAdjoint V)
    (hγV : E.grading * V = -(V * E.grading)) : EvenTwistedSpectralTriple 𝕜 A H where
  toTwistedSpectralTriple := E.toTwistedSpectralTriple.perturb V hV
  grading := E.grading; isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading; commute_grading_rep := E.commute_grading_rep
  grading_mem_domain := fun ⟨x, hx⟩ ↦ E.grading_mem_domain ⟨x, hx⟩
  dirac_grading := fun ⟨x, hx⟩ ↦ by
    let y : E.dirac.domain := ⟨x, hx⟩
    change ((V : H →ₗ[ℂ] H) +ᵥ E.dirac) ⟨E.grading y, E.grading_mem_domain y⟩ =
      -E.grading (((V : H →ₗ[ℂ] H) +ᵥ E.dirac) y)
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) E.dirac ⟨E.grading y, E.grading_mem_domain y⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) E.dirac y, E.dirac_grading y, E.grading.map_add,
      neg_add]; simp only [ContinuousLinearMap.coe_coe]
    have h := congrArg (fun L : H →L[ℂ] H ↦ L y) hγV
    simp only [_root_.neg_apply, mul_apply_eq_comp] at h; rw [neg_eq_iff_eq_neg.mp h.symm]

/-- Underlying twisted spectral triple of `E.perturb V hV hγV`. -/
@[simp, grind =] theorem perturb_toTwistedSpectralTriple (E : EvenTwistedSpectralTriple 𝕜 A H)
    (V : H →L[ℂ] H) (hV hγV) :
    (E.perturb V hV hγV).toTwistedSpectralTriple = E.toTwistedSpectralTriple.perturb V hV := rfl

/-- Bounded odd perturbation leaves `E.grading` unchanged. -/
@[simp, grind =] theorem perturb_grading (E : EvenTwistedSpectralTriple 𝕜 A H) (V : H →L[ℂ] H)
    (hV hγV) : (E.perturb V hV hγV).grading = E.grading := rfl

/-- **Untwisted bridge**: every `TauCeti.EvenSpectralTriple B H` embeds into
`EvenTwistedSpectralTriple ℂ B H` with identity twist `StarAlgEquiv.refl ℂ B`. -/
@[expose] def ofEvenSpectralTriple {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (E : TauCeti.EvenSpectralTriple B H) : EvenTwistedSpectralTriple ℂ B H where
  toTwistedSpectralTriple := TwistedSpectralTriple.ofSpectralTriple E.toSpectralTriple
  grading := E.grading; isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading; commute_grading_rep := E.commute_grading_rep
  grading_mem_domain := E.grading_mem_domain; dirac_grading := E.dirac_grading

/-- Underlying twisted spectral triple of `ofEvenSpectralTriple E`. -/
@[simp, grind =] theorem ofEvenSpectralTriple_toTwistedSpectralTriple {B : Type*}
    [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B] (E : TauCeti.EvenSpectralTriple B H) :
    (ofEvenSpectralTriple E).toTwistedSpectralTriple =
      TwistedSpectralTriple.ofSpectralTriple E.toSpectralTriple := rfl

/-- Grading operator of `ofEvenSpectralTriple E`. -/
@[simp, grind =] theorem ofEvenSpectralTriple_grading {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (E : TauCeti.EvenSpectralTriple B H) :
    (ofEvenSpectralTriple E).grading = E.grading := rfl
end EvenTwistedSpectralTriple

section InfiniteDimensionalWitness
open TauCeti.SmoothNoncommutativeTorus

private def spinorPairRep (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 ℂ]
    [Module 𝕜 (SpinorHilbert →L[ℂ] SpinorHilbert)]
    [IsScalarTower 𝕜 ℂ (SpinorHilbert →L[ℂ] SpinorHilbert)] :
    (ℂ × ℂ) →⋆ₙₐ[𝕜] SpinorHilbert →L[ℂ] SpinorHilbert where
  toFun p := (p.1 • ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ)).withLpProdMap 2
    (p.2 • ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ))
  map_smul' c p := by
    simp only [MonoidHom.id_apply]
    rw [← algebraMap_smul ℂ c]
    ext ξ; refine spinor_ext ?_ ?_
    · simp only [ContinuousLinearMap.withLpProdMap_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, WithLp.toLp_fst]
      rw [Prod.smul_fst, ← algebraMap_smul ℂ c, smul_assoc, _root_.smul_apply, WithLp.smul_fst,
        ContinuousLinearMap.withLpProdMap_apply]
      rfl
    · simp only [ContinuousLinearMap.withLpProdMap_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, WithLp.toLp_snd]
      rw [Prod.smul_snd, ← algebraMap_smul ℂ c, smul_assoc, _root_.smul_apply, WithLp.smul_snd,
        ContinuousLinearMap.withLpProdMap_apply]
      rfl
  map_zero' := by ext ξ; refine spinor_ext ?_ ?_ <;> simp
  map_add' p q := by
    ext ξ; refine spinor_ext ?_ ?_ <;> simp [ContinuousLinearMap.withLpProdMap_apply, add_smul]
  map_mul' p q := by
    ext ξ; refine spinor_ext ?_ ?_ <;>
      simp [ContinuousLinearMap.withLpProdMap_apply, mul_apply_eq_comp, smul_smul, mul_comm]
  map_star' p := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp [WithLp.prod_inner_apply, ContinuousLinearMap.withLpProdMap_apply, inner_smul_left,
      inner_smul_right]

private def pairFlipEquiv (𝕜 : Type*) [CommSemiring 𝕜] [Module 𝕜 ℂ] :
    (ℂ × ℂ) ≃⋆ₐ[𝕜] (ℂ × ℂ) where
  toFun := Prod.swap; invFun := Prod.swap
  left_inv := Prod.swap_swap; right_inv := Prod.swap_swap
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_star' _ := rfl; map_smul' _ _ := rfl

private theorem spinorPairRep_eq_linear_comb (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 ℂ]
    [Module 𝕜 (SpinorHilbert →L[ℂ] SpinorHilbert)]
    [IsScalarTower 𝕜 ℂ (SpinorHilbert →L[ℂ] SpinorHilbert)] (p : ℂ × ℂ) :
    spinorPairRep 𝕜 p = ((p.1 + p.2) / 2) • (1 : SpinorHilbert →L[ℂ] SpinorHilbert) +
      ((p.1 - p.2) / 2) • spinorGrading := by
  ext ξ; refine spinor_ext ?_ ?_
  · simp only [spinorPairRep, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      ContinuousLinearMap.withLpProdMap_apply, _root_.add_apply, _root_.smul_apply,
      one_apply_eq_self, ContinuousLinearMap.id_apply, WithLp.add_fst, WithLp.smul_fst,
      WithLp.toLp_fst, spinorGrading_fst]
    rw [← add_smul]; congr 1; ring
  · simp only [spinorPairRep, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      ContinuousLinearMap.withLpProdMap_apply, _root_.add_apply, _root_.smul_apply,
      one_apply_eq_self, ContinuousLinearMap.id_apply, WithLp.add_snd, WithLp.smul_snd,
      WithLp.toLp_snd, spinorGrading_snd, smul_neg, ← sub_eq_add_neg]
    rw [← sub_smul]; congr 1; ring

private def spinorEvenTwistedWitness (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 ℂ]
    [Module 𝕜 (SpinorHilbert →L[ℂ] SpinorHilbert)]
    [IsScalarTower 𝕜 ℂ (SpinorHilbert →L[ℂ] SpinorHilbert)] :
    EvenTwistedSpectralTriple 𝕜 (ℂ × ℂ) SpinorHilbert where
  toTwistedSpectralTriple :=
    TwistedSpectralTriple.ofHasCompactResolvent (spinorPairRep 𝕜) (pairFlipEquiv 𝕜) flatDirac
      isSelfAdjoint_flatDirac
      (fun p ↦ by
        have hγ : flatDirac.IsTwistedOperatorLipschitz spinorGrading (-spinorGrading) :=
          LinearPMap.IsTwistedOperatorLipschitz.of_intertwines grading_mem_flatDirac_domain
            fun ξ ↦ by rw [flatDirac_spinorGrading, _root_.neg_apply]
        have hsum := ((LinearPMap.IsTwistedOperatorLipschitz.one flatDirac).smul
          ((p.1 + p.2) / 2)).add (hγ.smul ((p.1 - p.2) / 2))
        rwa [← spinorPairRep_eq_linear_comb 𝕜 p, smul_neg,
          show ((p.1 + p.2) / 2) • (1 : SpinorHilbert →L[ℂ] SpinorHilbert) +
              -(((p.1 - p.2) / 2) • spinorGrading) = spinorPairRep 𝕜 (pairFlipEquiv 𝕜 p) by
            rw [spinorPairRep_eq_linear_comb 𝕜 (pairFlipEquiv 𝕜 p)]
            change _ = ((p.2 + p.1) / 2) • (1 : SpinorHilbert →L[ℂ] SpinorHilbert) +
              ((p.2 - p.1) / 2) • spinorGrading
            rw [add_comm p.2 p.1, show (p.2 - p.1) / 2 = -((p.1 - p.2) / 2) by ring, neg_smul]]
          at hsum)
      hasCompactResolvent_flatDirac
  grading := spinorGrading
  isSelfAdjoint_grading := isSelfAdjoint_spinorGrading
  grading_mul_grading := spinorGrading_mul_spinorGrading
  commute_grading_rep p := by
    change Commute spinorGrading (spinorPairRep 𝕜 p)
    rw [spinorPairRep_eq_linear_comb]
    exact ((Commute.one_right spinorGrading).smul_right _).add_right
      ((Commute.refl spinorGrading).smul_right _)
  grading_mem_domain := grading_mem_flatDirac_domain
  dirac_grading := flatDirac_spinorGrading

private def witnessPosMode (n : ℕ) : SpinorHilbert :=
  WithLp.toLp 2 (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 ((n : ℤ), (0 : ℤ)) (1 : ℂ), 0)

private lemma not_finiteDimensional_spinorHilbert : ¬ FiniteDimensional ℂ SpinorHilbert := by
  intro hfin
  have hli : LinearIndependent ℂ witnessPosMode := by
    refine linearIndependent_iff'.2 fun s g hsum n hn ↦ ?_
    have h0 := congr_arg (fun ξ : SpinorHilbert ↦ ξ.fst ((n : ℤ), (0 : ℤ))) hsum
    rw [WithLp.zero_fst, lp.coeFn_zero, Pi.zero_apply] at h0
    have hsum_eval : (∑ k ∈ s, g k • witnessPosMode k).fst ((n : ℤ), (0 : ℤ)) = g n := by
      change ((WithLp.fstL 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)) (∑ k ∈ s, g k • witnessPosMode k))
          ((n : ℤ), (0 : ℤ)) = g n
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
      · simp [witnessPosMode]
      · intro k _ hk
        have hne : ((n : ℤ), (0 : ℤ)) ≠ ((k : ℤ), (0 : ℤ)) := fun h ↦
          hk (Int.natCast_inj.mp (congrArg Prod.fst h)).symm
        simp [witnessPosMode, hne]
      · intro hn'; exact False.elim (hn' hn)
    exact hsum_eval ▸ h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma not_isOperatorLipschitz_spinorGrading :
    ¬ flatDirac.IsOperatorLipschitz spinorGrading := by
  intro hlip
  obtain ⟨C, _, hC⟩ := hlip.exists_norm_sub_le
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (4 * Real.pi))
  have hdom : witnessPosMode n ∈ flatDirac.domain := by
    rw [mem_flatDirac_domain_iff]
    refine summable_of_ne_finset_zero (s := {((n : ℤ), (0 : ℤ))}) fun p hp ↦ ?_
    have hne : p ≠ ((n : ℤ), (0 : ℤ)) := by simpa using hp
    simp [witnessPosMode, hne]
  have hbound := hC ⟨witnessPosMode n, hdom⟩
  have hcomm : flatDirac ⟨spinorGrading (witnessPosMode n),
        hlip.map_mem_domain ⟨witnessPosMode n, hdom⟩⟩ -
      spinorGrading (flatDirac ⟨witnessPosMode n, hdom⟩) =
      -((2 : ℂ) • spinorGrading (flatDirac ⟨witnessPosMode n, hdom⟩)) := by
    have hsg := flatDirac_spinorGrading ⟨witnessPosMode n, hdom⟩
    dsimp only at hsg
    rw [show (⟨spinorGrading (witnessPosMode n),
          hlip.map_mem_domain ⟨witnessPosMode n, hdom⟩⟩ : flatDirac.domain) =
        ⟨spinorGrading (witnessPosMode n), grading_mem_flatDirac_domain ⟨witnessPosMode n, hdom⟩⟩
          from rfl, hsg, two_smul]; abel
  have hcoeff : ‖(spinorGrading (flatDirac ⟨witnessPosMode n, hdom⟩)).snd ((n : ℤ), (0 : ℤ))‖ =
      2 * Real.pi * (n : ℝ) := by
    rw [spinorGrading_snd, lp.coeFn_neg, Pi.neg_apply, norm_neg, flatDirac_apply_snd]
    simp [witnessPosMode, abs_of_nonneg Real.pi_pos.le]
  have hle1 : 2 * (2 * Real.pi * (n : ℝ)) ≤
      ‖-((2 : ℂ) • spinorGrading (flatDirac ⟨witnessPosMode n, hdom⟩))‖ := by
    rw [norm_neg, norm_smul, Complex.norm_ofNat, ← hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (WithLp.norm_snd_le (x := _))
  have hnorm : ‖witnessPosMode n‖ ≤ 1 :=
    (WithLp.prod_norm_le_norm_fst_add_norm_snd (witnessPosMode n)).trans
      (by simp [witnessPosMode, lp.norm_single])
  have hle2 : ‖-((2 : ℂ) • spinorGrading (flatDirac ⟨witnessPosMode n, hdom⟩))‖ ≤ C := by
    rw [← hcomm]; exact hbound.trans (mul_le_of_le_one_right (by positivity) hnorm)
  have hpi : 0 < 4 * Real.pi := by positivity
  have hlt : C < 4 * Real.pi * (n : ℝ) := by
    calc C = (4 * Real.pi) * (C / (4 * Real.pi)) := by field_simp
      _ < (4 * Real.pi) * (n : ℝ) := mul_lt_mul_of_pos_left hn hpi
      _ = 4 * Real.pi * (n : ℝ) := by ring
  linarith

/-- **Non-degenerate infinite-dimensional witness (`𝕜 = ℂ`)**: there exists an
infinite-dimensional complex Hilbert space carrying a compact `EvenTwistedSpectralTriple` over
`ℂ × ℂ` with non-identity flip twist whose representation fails untwisted `D`-Lipschitzness. -/
theorem exists_isCompact_evenTwistedSpectralTriple_not_finiteDimensional :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : EvenTwistedSpectralTriple ℂ (ℂ × ℂ) H),
      ¬ FiniteDimensional ℂ H ∧ E.IsCompact ∧ E.twist ≠ StarAlgEquiv.refl ℂ (ℂ × ℂ) ∧
        (∃ a : ℂ × ℂ, ¬ E.dirac.IsOperatorLipschitz (E.rep a)) := by
  have hne : (spinorEvenTwistedWitness ℂ).twist ≠ StarAlgEquiv.refl ℂ (ℂ × ℂ) := fun h ↦
    zero_ne_one (congrArg Prod.fst (congrArg (fun φ ↦ φ (1, 0)) h))
  have hnlip : ¬ (spinorEvenTwistedWitness ℂ).dirac.IsOperatorLipschitz
      ((spinorEvenTwistedWitness ℂ).rep (1, -1)) := by
    have hrep : spinorPairRep ℂ (1, -1) = spinorGrading := by
      rw [spinorPairRep_eq_linear_comb]; norm_num
    change ¬ flatDirac.IsOperatorLipschitz (spinorPairRep ℂ (1, -1))
    rw [hrep]; exact not_isOperatorLipschitz_spinorGrading
  exact ⟨SpinorHilbert, inferInstance, inferInstance, inferInstance, spinorEvenTwistedWitness ℂ,
    not_finiteDimensional_spinorHilbert, hasCompactResolvent_flatDirac, hne, ⟨(1, -1), hnlip⟩⟩

/-- **Non-degenerate infinite-dimensional witness (`𝕜 = ℝ`)**: the same flat-torus spinor triple
instantiates `EvenTwistedSpectralTriple ℝ (ℂ × ℂ) H` with all real scalar typeclasses synthesized
automatically. -/
theorem exists_isCompact_evenTwistedSpectralTriple_real_not_finiteDimensional :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : EvenTwistedSpectralTriple ℝ (ℂ × ℂ) H),
      ¬ FiniteDimensional ℂ H ∧ E.IsCompact ∧ E.twist ≠ StarAlgEquiv.refl ℝ (ℂ × ℂ) ∧
        (∃ a : ℂ × ℂ, ¬ E.dirac.IsOperatorLipschitz (E.rep a)) := by
  let E : @EvenTwistedSpectralTriple ℝ (ℂ × ℂ) SpinorHilbert _ _ _ _
      inferInstance inferInstance inferInstance NormedSpace.complexToReal.toModule :=
    spinorEvenTwistedWitness ℝ
  have hne : E.twist ≠ StarAlgEquiv.refl ℝ (ℂ × ℂ) := fun h ↦
    zero_ne_one (congrArg Prod.fst (congrArg (fun φ ↦ φ (1, 0)) h))
  have hnlip : ¬ E.dirac.IsOperatorLipschitz (E.rep (1, -1)) := by
    have hrep : spinorPairRep ℝ (1, -1) = spinorGrading := by
      rw [spinorPairRep_eq_linear_comb]; norm_num
    change ¬ flatDirac.IsOperatorLipschitz (spinorPairRep ℝ (1, -1))
    rw [hrep]; exact not_isOperatorLipschitz_spinorGrading
  exact ⟨SpinorHilbert, inferInstance, inferInstance, inferInstance, E,
    not_finiteDimensional_spinorHilbert, hasCompactResolvent_flatDirac, hne, ⟨(1, -1), hnlip⟩⟩

end InfiniteDimensionalWitness
end NoncommutativeGeometry
end
