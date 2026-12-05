/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.IsOpenUnits

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.Topology.Algebra.Ring.MaximalIdeals
import TauCeti.Topology.Instances.Matrix

/-!
# Kaplansky Q-Algebras, Non-Normed Spectral Compactness, and the Arens--Żelazko Theorem

Following Kaplansky, Arens, and Żelazko, the topological-algebraic core of Banach spectral theory
depends not on a submultiplicative norm or completeness, but solely on openness of the unit group
(`IsOpenUnits`) and continuity of ring operations and scalar multiplication. All results in this
module are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Open-units calculus and closedness of the Jacobson radical**: openness of `{x | IsUnit x}`,
   continuity of `Ring.inverse` on units, closedness of `Ring.jacobson R` and
   `TwoSidedIdeal.jacobson ⊥`, and Hausdorff separation (`T2Space`) of
   `R ⧸ (Ring.jacobson R).toAddSubgroup` and `R ⧸ Ring.jacobson R` whenever `{r : R | IsUnit r}` is
   open.
2. **Resolvent calculus and non-normed spectral compactness**: cancellation and zero-point
   identities for Mathlib's `resolvent a μ`, openness of `resolventSet 𝕜 a`, closedness and
   boundedness of `spectrum 𝕜 a`, finiteness `spectralRadius 𝕜 a < ⊤`, compactness of
   `spectrum 𝕜 a` over proper fields, and vanishing of `resolvent a` along `cobounded 𝕜` and
   `cocompact 𝕜`.
3. **Holomorphic scalar resolvents, non-empty spectrum, and Arens--Żelazko**: complex derivative
   `-φ (resolvent a z₀ ^ 2)` of `z ↦ φ (resolvent a z)`, non-emptiness of `spectrum ℂ a` under a
   single nonzero `φ : A →L[ℂ] ℂ`, and explicit `ℂ ≃ₐ[ℂ] A`, `ℂ ≃L[ℂ] A`, and `ℂ ≃ₜ A`
   isomorphisms for division `ℂ`-algebras with open units.
4. **Sharpness on coefficientwise `ℂ[X]` and noncommutative witness**:
   `PaperLib.CoeffwisePolynomial ℂ` satisfies `T2Space`, `IsTopologicalRing`, `ContinuousSMul ℂ`,
   and `SeparatingDual ℂ`, yet fails `IsOpenUnits` and has unbounded non-compact spectrum
   `spectrum ℂ X = Set.univ`, while `Matrix (Fin 2) (Fin 2) ℂ` witnesses a nontrivial
   noncommutative Hausdorff `Q`-algebra.

## Main definitions

* `PaperLib.CoeffwisePolynomial`, `PaperLib.CoeffwisePolynomial.equivPoly`,
  `PaperLib.CoeffwisePolynomial.ringEquivPoly`, `PaperLib.CoeffwisePolynomial.algEquivPoly`,
  `PaperLib.CoeffwisePolynomial.coeffFn`, `PaperLib.CoeffwisePolynomial.coeffCLM`
* `PaperLib.IsOpenUnits.algEquivComplexOfContinuousLinearMapNeZero`,
  `PaperLib.IsOpenUnits.continuousLinearEquivComplexOfContinuousLinearMapNeZero`,
  `PaperLib.IsOpenUnits.homeomorphComplexOfContinuousLinearMapNeZero`,
  `PaperLib.IsOpenUnits.algEquivComplex`,
  `PaperLib.IsOpenUnits.continuousLinearEquivComplex`,
  `PaperLib.IsOpenUnits.homeomorphComplex`

## Main results

* `PaperLib.IsOpenUnits.isOpen_isUnit`, `PaperLib.IsOpenUnits.eventually_isUnit_nhds_one`,
  `PaperLib.IsOpenUnits.isOpen_preimage_isUnit`, `PaperLib.IsOpenUnits.continuousOn_ringInverse`
* `PaperLib.Ring.isClosed_jacobson_of_isOpen_isUnit`,
  `PaperLib.Ring.isClosed_twoSidedIdeal_jacobson_of_isOpen_isUnit`,
  `PaperLib.Ring.t2Space_addSubgroup_quotient_jacobson_of_isOpen_isUnit`,
  `PaperLib.Ring.t2Space_quotient_jacobson_of_isOpen_isUnit`,
  `PaperLib.IsOpenUnits.isClosed_jacobson`,
  `PaperLib.IsOpenUnits.t2Space_addSubgroup_quotient_jacobson`,
  `PaperLib.IsOpenUnits.t2Space_quotient_jacobson`
* `PaperLib.spectrum.mul_resolvent`, `PaperLib.spectrum.resolvent_mul`,
  `PaperLib.spectrum.resolvent_zero_right`
* `PaperLib.IsOpenUnits.mem_resolventSet_and_resolvent_eq_of_isUnit_one_sub_inv_smul`,
  `PaperLib.IsOpenUnits.isOpen_resolventSet`, `PaperLib.IsOpenUnits.isClosed_spectrum`,
  `PaperLib.IsOpenUnits.continuousAt_resolvent`, `PaperLib.IsOpenUnits.continuousOn_resolvent`,
  `PaperLib.IsOpenUnits.exists_pos_forall_norm_lt_isUnit_one_sub_smul`,
  `PaperLib.IsOpenUnits.tendsto_resolvent_cobounded`,
  `PaperLib.IsOpenUnits.tendsto_resolvent_cocompact`, `PaperLib.IsOpenUnits.isBounded_spectrum`,
  `PaperLib.IsOpenUnits.spectralRadius_lt_top`, `PaperLib.IsOpenUnits.isCompact_spectrum`
* `PaperLib.IsOpenUnits.hasDerivAt_comp_resolvent`,
  `PaperLib.IsOpenUnits.spectrum_nonempty_of_continuousLinearMap_ne_zero`,
  `PaperLib.IsOpenUnits.spectrum_nonempty`
* `PaperLib.IsOpenUnits.bijective_algebraMap_of_continuousLinearMap_ne_zero`,
  `PaperLib.IsOpenUnits.bijective_algebraMap_of_separatingDual`
* `PaperLib.CoeffwisePolynomial.not_isOpenUnits_complex`,
  `PaperLib.CoeffwisePolynomial.spectrum_X_complex`,
  `PaperLib.CoeffwisePolynomial.not_isBounded_spectrum_X_complex`,
  `PaperLib.CoeffwisePolynomial.not_isCompact_spectrum_X_complex`

## References

* [R. Arens, *Linear topological division algebras*][arens_1947], Bull. Amer. Math. Soc. **53**
  (1947), 623--630, doi:10.1090/s0002-9904-1947-08857-1.
* [N. Bourbaki, *Topological Vector Spaces. Chapters 1--5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [I. Kaplansky, *Topological Rings*][kaplansky_topological_1947], Amer. J. Math. **69** (1947),
  153--183, doi:10.2307/2371662.
* [S. Kowalski and Z. Słodkowski, *A characterization of multiplicative linear functionals in Banach
  algebras*][kowalski_slodkowski_1980], Studia Math. **67** (1980), 215--223,
  doi:10.4064/sm-67-3-215-223.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [W. Żelazko, *A characterization of multiplicative linear functionals in complex Banach
  algebras*][zelazko_1968], Studia Math. **30** (1968), 83--85, doi:10.4064/sm-30-1-83-85.

## Tags

Q-algebra, open units, Jacobson radical, resolvent, spectrum, Gelfand-Mazur, Arens-Zelazko
-/

public section

open Filter Topology Bornology Polynomial
open scoped ENNReal NNReal

namespace PaperLib

/-! ### 1. Open-units calculus and closedness of the Jacobson radical -/

namespace IsOpenUnits

section Monoid

variable {M : Type*} [Monoid M] [TopologicalSpace M] [_root_.IsOpenUnits M]

/-- In a topological monoid with open units, `{x : M | IsUnit x}` is open. -/
theorem isOpen_isUnit : IsOpen {x : M | IsUnit x} := by
  have hrange : {x : M | IsUnit x} = Set.range (Units.val : Mˣ → M) :=
    Set.ext fun _ ↦ Iff.symm Iff.rfl
  exact hrange ▸ _root_.IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

/-- In a topological monoid with open units, elements sufficiently close to `1` are invertible. -/
theorem eventually_isUnit_nhds_one : ∀ᶠ x in 𝓝 (1 : M), IsUnit x :=
  isOpen_isUnit.mem_nhds isUnit_one

/-- Preimage of the unit locus under a continuous map into a topological monoid with open units is
open. -/
theorem isOpen_preimage_isUnit {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f) :
    IsOpen {x : X | IsUnit (f x)} :=
  isOpen_isUnit.preimage hf

end Monoid

section MonoidWithZero

variable {R : Type*} [MonoidWithZero R] [TopologicalSpace R] [_root_.IsOpenUnits R]

/-- In a topological monoid with zero and open units, totalized inversion `Ring.inverse` is
continuous on the open set `{x : R | IsUnit x}` of units. -/
theorem continuousOn_ringInverse : ContinuousOn Ring.inverse {x : R | IsUnit x} := by
  rintro _ ⟨u, rfl⟩
  exact (_root_.IsOpenUnits.continuousAt_ringInverse u).continuousWithinAt

end MonoidWithZero

end IsOpenUnits

namespace Ring

section ClosedJacobson

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- **Closedness of the Jacobson radical under an open unit set**: in any (not necessarily
commutative) topological ring `R` whose set of units `{r : R | IsUnit r}` is open, the Jacobson
radical `Ring.jacobson R` is closed in `R`. -/
theorem isClosed_jacobson_of_isOpen_isUnit (hU : IsOpen {r : R | IsUnit r}) :
    IsClosed (_root_.Ring.jacobson R : Set R) := by
  rw [_root_.Ring.jacobson_eq_sInf_isMaximal, Submodule.coe_sInf]
  refine isClosed_biInter fun (I : Ideal R) hI ↦ ?_
  have : Ideal.IsMaximal I := hI
  exact Ideal.isClosed_of_isMaximal_of_isOpen_isUnit hU I

/-- In any topological ring `R` whose set of units is open, the Jacobson radical viewed as a
two-sided ideal `TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal R)` is closed in `R`. -/
theorem isClosed_twoSidedIdeal_jacobson_of_isOpen_isUnit (hU : IsOpen {r : R | IsUnit r}) :
    IsClosed ((TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal R) : TwoSidedIdeal R) : Set R) := by
  have hcoe : ((TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal R) : TwoSidedIdeal R) : Set R) =
      (_root_.Ring.jacobson R : Set R) := by
    ext x
    rw [SetLike.mem_coe, ← TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot, SetLike.mem_coe]
  rw [hcoe]
  exact isClosed_jacobson_of_isOpen_isUnit hU

/-- In any (not necessarily commutative) topological ring `R` whose set of units is open, the
additive quotient group `R ⧸ (Ring.jacobson R).toAddSubgroup` is Hausdorff (`T2Space`). -/
theorem t2Space_addSubgroup_quotient_jacobson_of_isOpen_isUnit (hU : IsOpen {r : R | IsUnit r}) :
    T2Space (R ⧸ (_root_.Ring.jacobson R).toAddSubgroup) := by
  have : IsClosed ((_root_.Ring.jacobson R).toAddSubgroup : Set R) :=
    isClosed_jacobson_of_isOpen_isUnit hU
  infer_instance

/-- **Hausdorff radical quotient ring**: in any (not necessarily commutative) topological ring `R`
whose set of units is open, the topological quotient ring `R ⧸ Ring.jacobson R` is Hausdorff
(`T2Space`). -/
theorem t2Space_quotient_jacobson_of_isOpen_isUnit (hU : IsOpen {r : R | IsUnit r}) :
    T2Space (R ⧸ _root_.Ring.jacobson R) := by
  have : T1Space (R ⧸ _root_.Ring.jacobson R) :=
    (QuotientAddGroup.t1Space_iff (N := (_root_.Ring.jacobson R).toAddSubgroup)).mpr
      (isClosed_jacobson_of_isOpen_isUnit hU)
  infer_instance

end ClosedJacobson

end Ring

namespace IsOpenUnits

section ClosedJacobson

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [_root_.IsOpenUnits R]

/-- In any topological ring `R` with open units, `Ring.jacobson R` is closed in `R`. -/
theorem isClosed_jacobson : IsClosed (_root_.Ring.jacobson R : Set R) :=
  Ring.isClosed_jacobson_of_isOpen_isUnit isOpen_isUnit

/-- In any topological ring `R` with open units, `R ⧸ (Ring.jacobson R).toAddSubgroup` is
Hausdorff (`T2Space`). -/
scoped instance t2Space_addSubgroup_quotient_jacobson :
    T2Space (R ⧸ (_root_.Ring.jacobson R).toAddSubgroup) :=
  Ring.t2Space_addSubgroup_quotient_jacobson_of_isOpen_isUnit isOpen_isUnit

/-- In any topological ring `R` with open units, the topological quotient ring `R ⧸ Ring.jacobson R`
is Hausdorff (`T2Space`). -/
scoped instance t2Space_quotient_jacobson : T2Space (R ⧸ _root_.Ring.jacobson R) :=
  Ring.t2Space_quotient_jacobson_of_isOpen_isUnit isOpen_isUnit

end ClosedJacobson

end IsOpenUnits

/-! ### 2. Resolvent calculus and non-normed spectral compactness -/

namespace spectrum

section Resolvent

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Left cancellation `(algebraMap 𝕜 A μ - a) * resolvent a μ = 1` on `resolventSet 𝕜 a`. -/
theorem mul_resolvent {a : A} {μ : 𝕜} (hμ : μ ∈ resolventSet 𝕜 a) :
    (algebraMap 𝕜 A μ - a) * resolvent a μ = 1 :=
  _root_.Ring.mul_inverse_cancel _ (_root_.spectrum.mem_resolventSet_iff.mp hμ)

/-- Right cancellation `resolvent a μ * (algebraMap 𝕜 A μ - a) = 1` on `resolventSet 𝕜 a`. -/
theorem resolvent_mul {a : A} {μ : 𝕜} (hμ : μ ∈ resolventSet 𝕜 a) :
    resolvent a μ * (algebraMap 𝕜 A μ - a) = 1 :=
  _root_.Ring.inverse_mul_cancel _ (_root_.spectrum.mem_resolventSet_iff.mp hμ)

/-- Evaluation of `resolvent a` at `0`: `resolvent a 0 = -Ring.inverse a`. -/
theorem resolvent_zero_right (a : A) :
    resolvent a (0 : 𝕜) = -_root_.Ring.inverse a := by
  change _root_.Ring.inverse (algebraMap 𝕜 A 0 - a) = -_root_.Ring.inverse a
  rw [map_zero, zero_sub]
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    let nu : Aˣ := ⟨-u, -↑u⁻¹, by simp, by simp⟩
    have hnu : (nu : A) = -(u : A) := rfl
    have hnu_inv : (↑nu⁻¹ : A) = -(↑u⁻¹ : A) := rfl
    rw [← hnu, _root_.Ring.inverse_unit nu, _root_.Ring.inverse_unit u, hnu_inv]
  · have hna : ¬ IsUnit (-a) := fun h ↦ ha (neg_neg a ▸ h.neg)
    rw [_root_.Ring.inverse_non_unit _ hna, _root_.Ring.inverse_non_unit _ ha, neg_zero]

attribute [scoped simp, scoped grind =] mul_resolvent resolvent_mul resolvent_zero_right

end Resolvent

end spectrum

namespace IsOpenUnits

section FieldScaling

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- **Scaling factorization of the resolvent**: for any nonzero scalar `μ ≠ 0` over a field `𝕜`
such that `1 - μ⁻¹ • a` is invertible in `A`, `μ` belongs to `resolventSet 𝕜 a` and
`resolvent a μ = μ⁻¹ • Ring.inverse (1 - μ⁻¹ • a)`. -/
theorem mem_resolventSet_and_resolvent_eq_of_isUnit_one_sub_inv_smul {a : A} {μ : 𝕜}
    (hμ : μ ≠ 0) (hu : IsUnit (1 - μ⁻¹ • a)) :
    μ ∈ resolventSet 𝕜 a ∧
      resolvent a μ = μ⁻¹ • _root_.Ring.inverse (1 - μ⁻¹ • a) := by
  let uμ : 𝕜ˣ := Units.mk0 μ hμ
  obtain ⟨v, hv⟩ := hu
  have hfac : algebraMap 𝕜 A μ - a = algebraMap 𝕜 A μ * (1 - μ⁻¹ • a) := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_inv_smul₀ hμ]
  let w : Aˣ := Units.map (algebraMap 𝕜 A).toMonoidHom uμ * v
  have hw : (w : A) = algebraMap 𝕜 A μ - a := by simp [w, uμ, hv, hfac]
  refine ⟨_root_.spectrum.mem_resolventSet_iff.mpr (hw ▸ w.isUnit), ?_⟩
  change _root_.Ring.inverse (algebraMap 𝕜 A μ - a) = μ⁻¹ • _root_.Ring.inverse (1 - μ⁻¹ • a)
  rw [← hw, _root_.Ring.inverse_unit, ← hv, _root_.Ring.inverse_unit]
  simp [w, mul_inv_rev, uμ, Algebra.algebraMap_eq_smul_one]

end FieldScaling

section NormedFieldSpectrum

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [Ring A] [TopologicalSpace A]
  [IsTopologicalRing A] [Algebra 𝕜 A] [ContinuousSMul 𝕜 A] [_root_.IsOpenUnits A]

/-- In a Kaplansky `Q`-algebra `A` over `𝕜`, `resolventSet 𝕜 a` is open in `𝕜`. -/
theorem isOpen_resolventSet (a : A) : IsOpen (resolventSet 𝕜 a) :=
  isOpen_preimage_isUnit (by fun_prop)

/-- In a Kaplansky `Q`-algebra `A` over `𝕜`, `spectrum 𝕜 a` is closed in `𝕜`. -/
theorem isClosed_spectrum (a : A) : IsClosed (_root_.spectrum 𝕜 a) :=
  (isOpen_resolventSet a).isClosed_compl

/-- In a Kaplansky `Q`-algebra `A` over `𝕜`, `resolvent a` is continuous at every point
`lam ∈ resolventSet 𝕜 a`. -/
theorem continuousAt_resolvent {a : A} {lam : 𝕜} (hlam : lam ∈ resolventSet 𝕜 a) :
    ContinuousAt (resolvent a : 𝕜 → A) lam := by
  obtain ⟨u, hu⟩ := _root_.spectrum.mem_resolventSet_iff.mp hlam
  have hcont : ContinuousAt (fun μ : 𝕜 ↦ algebraMap 𝕜 A μ - a) lam :=
    (show Continuous (fun μ : 𝕜 ↦ algebraMap 𝕜 A μ - a) by fun_prop).continuousAt
  have hinv : ContinuousAt _root_.Ring.inverse (algebraMap 𝕜 A lam - a) :=
    hu ▸ _root_.IsOpenUnits.continuousAt_ringInverse u
  exact ContinuousAt.comp (g := _root_.Ring.inverse) (f := fun μ : 𝕜 ↦ algebraMap 𝕜 A μ - a)
    hinv hcont

/-- In a Kaplansky `Q`-algebra `A` over `𝕜`, `resolvent a` is continuous on `resolventSet 𝕜 a`. -/
theorem continuousOn_resolvent (a : A) :
    ContinuousOn (resolvent a : 𝕜 → A) (resolventSet 𝕜 a) := fun _ hlam ↦
  (continuousAt_resolvent hlam).continuousWithinAt

/-- **Small-scalar perturbation of the identity**: in a Kaplansky `Q`-algebra `A` over `𝕜`, for
every `a : A` there exists `δ > 0` such that `1 - t • a` is invertible whenever `‖t‖ < δ`. -/
theorem exists_pos_forall_norm_lt_isUnit_one_sub_smul (a : A) :
    ∃ δ > (0 : ℝ), ∀ t : 𝕜, ‖t‖ < δ → IsUnit (1 - t • a) := by
  have hcont : Continuous (fun t : 𝕜 ↦ (1 : A) - t • a) := by fun_prop
  have hev : ∀ᶠ t : 𝕜 in 𝓝 0, IsUnit ((1 : A) - t • a) := by
    have h0 : (1 : A) - (0 : 𝕜) • a = 1 := by simp
    exact hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ eventually_isUnit_nhds_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun t ht ↦ hball (by simpa using ht)⟩

/-- **Vanishing of the resolvent at infinity**: in a Kaplansky `Q`-algebra `A` over a nontrivially
normed field `𝕜`, `resolvent a` tends to `0` along `Bornology.cobounded 𝕜`. -/
theorem tendsto_resolvent_cobounded (a : A) :
    Tendsto (resolvent a : 𝕜 → A) (cobounded 𝕜) (𝓝 0) := by
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_forall_norm_lt_isUnit_one_sub_smul (𝕜 := 𝕜) a
  have hinv0 : Tendsto (fun μ : 𝕜 ↦ μ⁻¹) (cobounded 𝕜) (𝓝 0) := tendsto_inv₀_cobounded
  have h1sub : Tendsto (fun μ : 𝕜 ↦ (1 : A) - μ⁻¹ • a) (cobounded 𝕜) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv0.smul_const a)
  have hrinv : Tendsto (fun μ : 𝕜 ↦ _root_.Ring.inverse ((1 : A) - μ⁻¹ • a))
      (cobounded 𝕜) (𝓝 1) := by
    have hc : Tendsto _root_.Ring.inverse (𝓝 (1 : A)) (𝓝 1) := by
      simpa using (_root_.IsOpenUnits.continuousAt_ringInverse (1 : Aˣ)).tendsto
    exact hc.comp h1sub
  have hprod : Tendsto (fun μ : 𝕜 ↦ μ⁻¹ • _root_.Ring.inverse ((1 : A) - μ⁻¹ • a))
      (cobounded 𝕜) (𝓝 0) := by
    simpa using hinv0.smul hrinv
  refine hprod.congr' ?_
  have hev : ∀ᶠ μ : 𝕜 in cobounded 𝕜, δ⁻¹ < ‖μ‖ :=
    (tendsto_norm_cobounded_atTop (E := 𝕜)).eventually (eventually_gt_atTop δ⁻¹)
  filter_upwards [hev] with μ hμ
  have hne : μ ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hδ) hμ)
  have hlt : ‖μ⁻¹‖ < δ := by
    rw [norm_inv]
    exact inv_lt_of_inv_lt₀ hδ hμ
  exact (mem_resolventSet_and_resolvent_eq_of_isUnit_one_sub_inv_smul hne (hpert μ⁻¹ hlt)).2.symm

/-- When `𝕜` is a proper normed field, `resolvent a` tends to `0` along `Filter.cocompact 𝕜`. -/
theorem tendsto_resolvent_cocompact [ProperSpace 𝕜] (a : A) :
    Tendsto (resolvent a : 𝕜 → A) (cocompact 𝕜) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_resolvent_cobounded a

/-- **Boundedness of the spectrum without norms**: in a Kaplansky `Q`-algebra `A` over a
nontrivially normed field `𝕜`, `spectrum 𝕜 a` is bounded in `𝕜` for every `a : A`. -/
theorem isBounded_spectrum (a : A) : IsBounded (_root_.spectrum 𝕜 a) := by
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_forall_norm_lt_isUnit_one_sub_smul (𝕜 := 𝕜) a
  refine (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := δ⁻¹)).subset fun μ hμ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  have hne : μ ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hδ) hgt)
  have hlt : ‖μ⁻¹‖ < δ := by
    rw [norm_inv]
    exact inv_lt_of_inv_lt₀ hδ hgt
  exact hμ (mem_resolventSet_and_resolvent_eq_of_isUnit_one_sub_inv_smul hne (hpert μ⁻¹ hlt)).1

/-- **Finiteness of the spectral radius without norms**: in a Kaplansky `Q`-algebra `A` over a
nontrivially normed field `𝕜`, `spectralRadius 𝕜 a < ⊤` for every `a : A`. -/
theorem spectralRadius_lt_top (a : A) : spectralRadius 𝕜 a < ⊤ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isBounded_spectrum (𝕜 := 𝕜) a)
  let B : ℝ≥0 := Real.toNNReal (max R 0)
  rw [spectralRadius_eq_of_unital]
  refine lt_of_le_of_lt (iSup₂_le fun μ hμ ↦ ?_) (ENNReal.coe_lt_top (r := B))
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact (hR μ hμ).trans ((le_max_left R 0).trans (Real.le_coe_toNNReal _))

/-- **Compactness of the spectrum without norms or completeness**: in a Kaplansky `Q`-algebra `A`
over a proper nontrivially normed field `𝕜`, `spectrum 𝕜 a` is compact in `𝕜` for every `a : A`. -/
theorem isCompact_spectrum [ProperSpace 𝕜] (a : A) : IsCompact (_root_.spectrum 𝕜 a) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_spectrum a) (isBounded_spectrum a)

end NormedFieldSpectrum

/-! ### 3. Holomorphic scalar resolvents, non-empty spectrum, and Arens--Żelazko -/

section ComplexSpectrum

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [Algebra ℂ A] [ContinuousSMul ℂ A] [_root_.IsOpenUnits A]

private def mulLeftCLM (x : A) : A →L[ℂ] A where
  toFun y := x * y
  map_add' := mul_add x
  map_smul' c y := mul_smul_comm c x y
  cont := continuous_const_mul x

/-- **Complex differentiability of scalar-composed resolvents**: for any `a : A`, any continuous
`ℂ`-linear functional `φ : A →L[ℂ] ℂ`, and any `z₀ ∈ resolventSet ℂ a`, the scalar function
`z ↦ φ (resolvent a z)` has complex derivative `-φ (resolvent a z₀ ^ 2)` at `z₀`. -/
theorem hasDerivAt_comp_resolvent (a : A) (φ : A →L[ℂ] ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ resolventSet ℂ a) :
    HasDerivAt (fun z : ℂ ↦ φ (resolvent a z))
      (-φ (resolvent a z₀ ^ 2)) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto
      (fun z : ℂ ↦ -φ (resolvent a z * resolvent a z₀))
      (𝓝[≠] z₀) (𝓝 (-φ (resolvent a z₀ ^ 2))) := by
    have hm : ContinuousAt (fun z : ℂ ↦ resolvent a z * resolvent a z₀) z₀ :=
      (continuousAt_resolvent hz₀).mul continuousAt_const
    have hc : ContinuousAt (fun z : ℂ ↦ -φ (resolvent a z * resolvent a z₀)) z₀ :=
      (ContinuousAt.comp (g := φ) (f := fun z : ℂ ↦ resolvent a z * resolvent a z₀)
        φ.continuous.continuousAt hm).neg
    simpa [sq] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, z ∈ resolventSet ℂ a ∧ z ≠ z₀ :=
    Eventually.and (nhdsWithin_le_nhds ((isOpen_resolventSet a).mem_nhds hz₀)) self_mem_nhdsWithin
  filter_upwards [hev] with z ⟨hz, hzne⟩
  have hres : resolvent a z - resolvent a z₀ =
      -(z - z₀) • (resolvent a z * resolvent a z₀) := by
    rw [_root_.spectrum.resolvent_sub_resolvent_eq_smul_mul hz hz₀, ← neg_sub z z₀, neg_smul]
  rw [slope_def_module, ← map_sub, hres, map_smul, smul_eq_mul, smul_eq_mul, neg_mul, mul_neg,
    ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hzne), one_mul]

/-- **Kaplansky--Żelazko non-empty spectrum theorem (single-functional form)**: if a unital
topological `ℂ`-algebra `A` with continuous scalar multiplication and open units admits at least
one nonzero continuous `ℂ`-linear functional `φ : A →L[ℂ] ℂ`, then `(spectrum ℂ a).Nonempty` for
every `a : A`. -/
theorem spectrum_nonempty_of_continuousLinearMap_ne_zero {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) (a : A) :
    (_root_.spectrum ℂ a).Nonempty := by
  by_contra! hemp
  have hres : resolventSet ℂ a = Set.univ := by
    rwa [_root_.spectrum, Set.compl_empty_iff] at hemp
  have hmem : ∀ z : ℂ, z ∈ resolventSet ℂ a := fun z ↦ hres ▸ Set.mem_univ z
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : A, φ x₀ ≠ 0 := by
    by_contra! hall
    exact hφ (ContinuousLinearMap.ext hall)
  let ψ : A →L[ℂ] ℂ := φ.comp (mulLeftCLM (x₀ * (-a)))
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ ψ (resolvent a z)) :=
    fun z ↦ (hasDerivAt_comp_resolvent a ψ (hmem z)).differentiableAt
  have htend : Tendsto (fun z : ℂ ↦ ψ (resolvent a z)) (cocompact ℂ) (𝓝 0) := by
    have hψ0 : Tendsto ψ (𝓝 (0 : A)) (𝓝 0) := by simpa using ψ.continuous.tendsto 0
    exact hψ0.comp (tendsto_resolvent_cocompact a)
  have hzero : ψ (resolvent a (0 : ℂ)) = 0 :=
    hdiff.apply_eq_of_tendsto_cocompact 0 htend
  have hinv0 : (-a) * resolvent a (0 : ℂ) = 1 := by
    simpa using spectrum.mul_resolvent (hmem 0)
  have hψ0 : ψ (resolvent a (0 : ℂ)) = φ x₀ := by
    change φ (x₀ * (-a) * resolvent a (0 : ℂ)) = φ x₀
    rw [mul_assoc, hinv0, mul_one]
  exact hx₀ (hψ0 ▸ hzero)

/-- **Kaplansky--Żelazko non-empty spectrum theorem (separating-dual form)**: in any nontrivial
Kaplansky `Q`-algebra `A` over `ℂ` whose continuous `ℂ`-linear dual separates points, every element
`a : A` has nonempty spectrum `(spectrum ℂ a).Nonempty`. -/
theorem spectrum_nonempty [Nontrivial A] [SeparatingDual ℂ A] (a : A) :
    (_root_.spectrum ℂ a).Nonempty := by
  obtain ⟨φ, hφ1⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (one_ne_zero : (1 : A) ≠ 0)
  exact spectrum_nonempty_of_continuousLinearMap_ne_zero (φ := φ)
    (fun h0 ↦ hφ1 (by rw [h0]; rfl)) a

end ComplexSpectrum

section DivisionAlgebra

variable {A : Type*} [DivisionRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Algebra ℂ A] [ContinuousSMul ℂ A] [_root_.IsOpenUnits A]

/-- **Arens--Żelazko topological Gelfand--Mazur theorem (bijectivity of `algebraMap`)**: if a
topological division `ℂ`-algebra `A` with continuous scalar multiplication and open units admits a
nonzero continuous `ℂ`-linear functional `φ : A →L[ℂ] ℂ`, then `algebraMap ℂ A` is bijective. -/
theorem bijective_algebraMap_of_continuousLinearMap_ne_zero {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) :
    Function.Bijective (algebraMap ℂ A) := by
  refine ⟨(algebraMap ℂ A).injective, fun a ↦ ?_⟩
  obtain ⟨z, hz⟩ := spectrum_nonempty_of_continuousLinearMap_ne_zero hφ a
  rw [_root_.spectrum.mem_iff, isUnit_iff_ne_zero, Classical.not_not, sub_eq_zero] at hz
  exact ⟨z, hz⟩

private lemma apply_one_ne_zero_of_clm_ne_zero {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) : φ 1 ≠ 0 := by
  have hbij := bijective_algebraMap_of_continuousLinearMap_ne_zero hφ
  intro h1
  apply hφ
  ext a
  obtain ⟨z, rfl⟩ := hbij.2 a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, zero_apply]

/-- **Arens--Żelazko `ℂ`-algebra isomorphism** `ℂ ≃ₐ[ℂ] A` for a topological division `ℂ`-algebra
with open units and a nonzero continuous linear functional `φ : A →L[ℂ] ℂ`, with explicit inverse
`a ↦ (φ 1)⁻¹ * φ a`. -/
noncomputable def algEquivComplexOfContinuousLinearMapNeZero {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) :
    ℂ ≃ₐ[ℂ] A where
  toFun := algebraMap ℂ A
  invFun a := (φ 1)⁻¹ * φ a
  left_inv z := by
    change (φ 1)⁻¹ * φ (algebraMap ℂ A z) = z
    have hφ1 := apply_one_ne_zero_of_clm_ne_zero hφ
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
      ← mul_assoc, mul_comm _ z, mul_assoc, inv_mul_cancel₀ hφ1, mul_one]
  right_inv a := by
    change algebraMap ℂ A ((φ 1)⁻¹ * φ a) = a
    have hbij := bijective_algebraMap_of_continuousLinearMap_ne_zero hφ
    have hφ1 := apply_one_ne_zero_of_clm_ne_zero hφ
    obtain ⟨z, rfl⟩ := hbij.2 a
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
      ← mul_assoc, mul_comm _ z, mul_assoc, inv_mul_cancel₀ hφ1, mul_one]
  map_mul' := map_mul (algebraMap ℂ A)
  map_add' := map_add (algebraMap ℂ A)
  commutes' _ := rfl

@[simp, grind =]
theorem algEquivComplexOfContinuousLinearMapNeZero_apply {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) (z : ℂ) :
    algEquivComplexOfContinuousLinearMapNeZero hφ z = algebraMap ℂ A z := by
  rw [algEquivComplexOfContinuousLinearMapNeZero]
  rfl

@[simp, grind =]
theorem algEquivComplexOfContinuousLinearMapNeZero_symm_apply {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0)
    (a : A) :
    (algEquivComplexOfContinuousLinearMapNeZero hφ).symm a = (φ 1)⁻¹ * φ a := by
  rw [algEquivComplexOfContinuousLinearMapNeZero]
  rfl

/-- **Arens--Żelazko continuous `ℂ`-linear equivalence** `ℂ ≃L[ℂ] A` for a topological division
`ℂ`-algebra with open units and a nonzero continuous linear functional `φ : A →L[ℂ] ℂ`, sending
`z ↦ algebraMap ℂ A z` with explicit continuous inverse `a ↦ (φ 1)⁻¹ * φ a`. -/
noncomputable def continuousLinearEquivComplexOfContinuousLinearMapNeZero {φ : A →L[ℂ] ℂ}
    (hφ : φ ≠ 0) : ℂ ≃L[ℂ] A where
  toLinearEquiv := (algEquivComplexOfContinuousLinearMapNeZero hφ).toLinearEquiv
  continuous_toFun := by
    change Continuous (fun z : ℂ ↦ algebraMap ℂ A z)
    have h : (fun z : ℂ ↦ algebraMap ℂ A z) = fun z : ℂ ↦ z • (1 : A) :=
      funext fun z ↦ Algebra.algebraMap_eq_smul_one z
    rw [h]
    fun_prop
  continuous_invFun := by
    change Continuous (fun a : A ↦ (φ 1)⁻¹ * φ a)
    exact continuous_const.mul φ.continuous

@[simp, grind =]
theorem continuousLinearEquivComplexOfContinuousLinearMapNeZero_apply {φ : A →L[ℂ] ℂ}
    (hφ : φ ≠ 0) (z : ℂ) :
    continuousLinearEquivComplexOfContinuousLinearMapNeZero hφ z = algebraMap ℂ A z := by
  rw [continuousLinearEquivComplexOfContinuousLinearMapNeZero]
  simp

@[simp, grind =]
theorem continuousLinearEquivComplexOfContinuousLinearMapNeZero_symm_apply {φ : A →L[ℂ] ℂ}
    (hφ : φ ≠ 0) (a : A) :
    (continuousLinearEquivComplexOfContinuousLinearMapNeZero hφ).symm a = (φ 1)⁻¹ * φ a := by
  dsimp [continuousLinearEquivComplexOfContinuousLinearMapNeZero,
    algEquivComplexOfContinuousLinearMapNeZero]
  rfl

/-- **Arens--Żelazko homeomorphism** `ℂ ≃ₜ A` for a topological division `ℂ`-algebra with open
units and a nonzero continuous linear functional `φ : A →L[ℂ] ℂ`. -/
noncomputable def homeomorphComplexOfContinuousLinearMapNeZero {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) :
    ℂ ≃ₜ A :=
  (continuousLinearEquivComplexOfContinuousLinearMapNeZero hφ).toHomeomorph

@[simp, grind =]
theorem homeomorphComplexOfContinuousLinearMapNeZero_apply {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0) (z : ℂ) :
    homeomorphComplexOfContinuousLinearMapNeZero hφ z = algebraMap ℂ A z := by
  rw [homeomorphComplexOfContinuousLinearMapNeZero]
  simp

@[simp, grind =]
theorem homeomorphComplexOfContinuousLinearMapNeZero_symm_apply {φ : A →L[ℂ] ℂ} (hφ : φ ≠ 0)
    (a : A) :
    (homeomorphComplexOfContinuousLinearMapNeZero hφ).symm a = (φ 1)⁻¹ * φ a := by
  rw [homeomorphComplexOfContinuousLinearMapNeZero]
  simp

/-- **Arens--Żelazko bijectivity of `algebraMap` under `[SeparatingDual ℂ A]`**: in any topological
division `ℂ`-algebra `A` with continuous scalar multiplication, open units, and point-separating
continuous `ℂ`-linear dual, `algebraMap ℂ A` is bijective. -/
theorem bijective_algebraMap_of_separatingDual [SeparatingDual ℂ A] :
    Function.Bijective (algebraMap ℂ A) := by
  obtain ⟨φ, hφ1⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (one_ne_zero : (1 : A) ≠ 0)
  exact bijective_algebraMap_of_continuousLinearMap_ne_zero (φ := φ)
    (fun h0 ↦ hφ1 (by rw [h0]; rfl))

variable (A) in
/-- **Arens--Żelazko `ℂ`-algebra isomorphism** `ℂ ≃ₐ[ℂ] A` under `[SeparatingDual ℂ A]`. -/
noncomputable def algEquivComplex [SeparatingDual ℂ A] : ℂ ≃ₐ[ℂ] A :=
  let h := SeparatingDual.exists_ne_zero (R := ℂ) (one_ne_zero : (1 : A) ≠ 0)
  algEquivComplexOfContinuousLinearMapNeZero (φ := h.choose)
    (fun h0 ↦ h.choose_spec (by rw [h0]; rfl))

@[simp, grind =] theorem algEquivComplex_apply [SeparatingDual ℂ A] (z : ℂ) :
    algEquivComplex A z = algebraMap ℂ A z := by
  rw [algEquivComplex]
  simp

variable (A) in
/-- **Arens--Żelazko continuous `ℂ`-linear equivalence** `ℂ ≃L[ℂ] A` with separating dual. -/
noncomputable def continuousLinearEquivComplex [SeparatingDual ℂ A] : ℂ ≃L[ℂ] A :=
  let h := SeparatingDual.exists_ne_zero (R := ℂ) (one_ne_zero : (1 : A) ≠ 0)
  continuousLinearEquivComplexOfContinuousLinearMapNeZero (φ := h.choose)
    (fun h0 ↦ h.choose_spec (by rw [h0]; rfl))

@[simp, grind =] theorem continuousLinearEquivComplex_apply [SeparatingDual ℂ A] (z : ℂ) :
    continuousLinearEquivComplex A z = algebraMap ℂ A z := by
  rw [continuousLinearEquivComplex]
  simp

variable (A) in
/-- **Arens--Żelazko homeomorphism** `ℂ ≃ₜ A` under `[SeparatingDual ℂ A]`. -/
noncomputable def homeomorphComplex [SeparatingDual ℂ A] : ℂ ≃ₜ A :=
  (continuousLinearEquivComplex A).toHomeomorph

@[simp, grind =] theorem homeomorphComplex_apply [SeparatingDual ℂ A] (z : ℂ) :
    homeomorphComplex A z = algebraMap ℂ A z := by
  rw [homeomorphComplex]
  simp

end DivisionAlgebra

end IsOpenUnits

/-! ### 4. Sharpness on coefficientwise `ℂ[X]` and noncommutative `Q`-algebra witness -/

/-- Univariate polynomials `R[X]` equipped with the topology of coefficientwise convergence induced
from the Cartesian product `ℕ → R` along `p ↦ p.toPoly.coeff`. Wrapped as a dedicated carrier so
its topology never conflicts with other topologies on `R[X]`. -/
structure CoeffwisePolynomial (R : Type*) [Semiring R] where
  /-- The underlying polynomial in `R[X]`. -/
  toPoly : R[X]

namespace CoeffwisePolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Two elements of `CoeffwisePolynomial R` are equal if their underlying polynomials in `R[X]`
coincide. -/
@[ext]
theorem ext {p q : CoeffwisePolynomial R} (h : p.toPoly = q.toPoly) : p = q := by
  cases p; cases q; simpa using h

variable (R) in
/-- Underlying bijection between `CoeffwisePolynomial R` and `R[X]`. -/
@[expose]
def equivPoly : CoeffwisePolynomial R ≃ R[X] where
  toFun := toPoly
  invFun p := ⟨p⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivPoly_apply (p : CoeffwisePolynomial R) : equivPoly R p = p.toPoly := rfl

@[simp, grind =]
theorem equivPoly_symm_apply (p : R[X]) : (equivPoly R).symm p = ⟨p⟩ := rfl

/-- Semiring structure on `CoeffwisePolynomial R` transported from `R[X]`. -/
noncomputable instance instSemiring : Semiring (CoeffwisePolynomial R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add p q := ⟨p.toPoly + q.toPoly⟩
  mul p q := ⟨p.toPoly * q.toPoly⟩
  nsmul n p := ⟨n • p.toPoly⟩
  npow n p := ⟨p.toPoly ^ n⟩
  natCast n := ⟨n⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  add_comm _ _ := ext (add_comm _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)

@[simp, grind =] theorem toPoly_zero : (0 : CoeffwisePolynomial R).toPoly = 0 := rfl

@[simp, grind =] theorem toPoly_one : (1 : CoeffwisePolynomial R).toPoly = 1 := rfl

@[simp, grind =]
theorem toPoly_add (p q : CoeffwisePolynomial R) : (p + q).toPoly = p.toPoly + q.toPoly := rfl

@[simp, grind =]
theorem toPoly_mul (p q : CoeffwisePolynomial R) : (p * q).toPoly = p.toPoly * q.toPoly := rfl

@[simp, grind =]
theorem toPoly_pow (p : CoeffwisePolynomial R) (n : ℕ) : (p ^ n).toPoly = p.toPoly ^ n := rfl

variable (R) in
/-- Ring equivalence `CoeffwisePolynomial R ≃+* R[X]`. -/
noncomputable def ringEquivPoly : CoeffwisePolynomial R ≃+* R[X] where
  __ := equivPoly R
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem ringEquivPoly_apply (p : CoeffwisePolynomial R) : ringEquivPoly R p = p.toPoly := by
  rw [ringEquivPoly]
  rfl

@[simp, grind =]
theorem ringEquivPoly_symm_apply (p : R[X]) : (ringEquivPoly R).symm p = ⟨p⟩ := by
  rw [ringEquivPoly]
  rfl

/-- Indeterminate `X` in `CoeffwisePolynomial R`. -/
@[expose] noncomputable def X : CoeffwisePolynomial R := ⟨Polynomial.X⟩

@[simp, grind =] theorem toPoly_X : (X : CoeffwisePolynomial R).toPoly = Polynomial.X := rfl

/-- Constant polynomial `C r` in `CoeffwisePolynomial R`. -/
@[expose] noncomputable def C (r : R) : CoeffwisePolynomial R := ⟨Polynomial.C r⟩

@[simp, grind =]
theorem toPoly_C (r : R) : (C r : CoeffwisePolynomial R).toPoly = Polynomial.C r := rfl

/-- Coefficient sequence map `CoeffwisePolynomial R → (ℕ → R)` sending `p` to
`n ↦ p.toPoly.coeff n`. -/
@[expose]
def coeffFn (p : CoeffwisePolynomial R) : ℕ → R := fun n ↦ p.toPoly.coeff n

@[simp, grind =]
theorem coeffFn_apply (p : CoeffwisePolynomial R) (n : ℕ) : p.coeffFn n = p.toPoly.coeff n := rfl

/-- Topology of coefficientwise convergence on `CoeffwisePolynomial R`, induced from `ℕ → R` via
`coeffFn`. -/
instance instTopologicalSpace [TopologicalSpace R] : TopologicalSpace (CoeffwisePolynomial R) :=
  TopologicalSpace.induced coeffFn inferInstance

/-- The coefficient map `coeffFn` is a topological inducing map. -/
theorem isInducing_coeffFn [TopologicalSpace R] :
    IsInducing (coeffFn : CoeffwisePolynomial R → (ℕ → R)) := ⟨rfl⟩

/-- Continuity of the full coefficient map `coeffFn : CoeffwisePolynomial R → (ℕ → R)`. -/
@[fun_prop]
theorem continuous_coeffFn [TopologicalSpace R] :
    Continuous (coeffFn : CoeffwisePolynomial R → (ℕ → R)) := continuous_induced_dom

/-- Continuity of the `n`-th coefficient evaluation `p ↦ p.coeffFn n`. -/
@[fun_prop]
theorem continuous_coeff [TopologicalSpace R] (n : ℕ) :
    Continuous (fun p : CoeffwisePolynomial R ↦ p.coeffFn n) :=
  (continuous_apply n).comp continuous_coeffFn

/-- Injectivity of the coefficient map `coeffFn : CoeffwisePolynomial R → (ℕ → R)`. -/
theorem injective_coeffFn : Function.Injective (coeffFn : CoeffwisePolynomial R → (ℕ → R)) :=
  fun _ _ h ↦ ext (AddMonoidAlgebra.ext (Finsupp.ext (congrFun h)))

/-- `CoeffwisePolynomial R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (CoeffwisePolynomial R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R[X]) (congrArg toPoly h)⟩⟩

/-- `CoeffwisePolynomial R` is Hausdorff (`T2Space`) whenever `R` is Hausdorff. -/
instance instT2Space [TopologicalSpace R] [T2Space R] : T2Space (CoeffwisePolynomial R) :=
  (IsEmbedding.mk isInducing_coeffFn injective_coeffFn).t2Space

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `CoeffwisePolynomial R` transported from `R[X]`. -/
noncomputable instance instCommRing : CommRing (CoeffwisePolynomial R) where
  __ := instSemiring
  neg p := ⟨-p.toPoly⟩
  sub p q := ⟨p.toPoly - q.toPoly⟩
  zsmul z p := ⟨z • p.toPoly⟩
  intCast z := ⟨z⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  intCast_ofNat _ := ext (Int.cast_natCast _)
  intCast_negSucc _ := ext (Int.cast_negSucc _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  mul_comm _ _ := ext (mul_comm _ _)

@[simp, grind =] theorem toPoly_neg (p : CoeffwisePolynomial R) : (-p).toPoly = -p.toPoly := rfl

@[simp, grind =]
theorem toPoly_sub (p q : CoeffwisePolynomial R) : (p - q).toPoly = p.toPoly - q.toPoly := rfl

/-- Canonical `R`-algebra structure on `CoeffwisePolynomial R`. -/
noncomputable instance instAlgebra : Algebra R (CoeffwisePolynomial R) where
  smul r p := ⟨r • p.toPoly⟩
  algebraMap :=
    { toFun := C
      map_one' := ext Polynomial.C_1
      map_mul' := fun _ _ ↦ ext Polynomial.C_mul
      map_zero' := ext Polynomial.C_0
      map_add' := fun _ _ ↦ ext Polynomial.C_add }
  commutes' _ _ := mul_comm _ _
  smul_def' r p := ext (Algebra.smul_def r p.toPoly)

@[simp, grind =]
theorem toPoly_smul (r : R) (p : CoeffwisePolynomial R) : (r • p).toPoly = r • p.toPoly := rfl

@[simp, grind =] theorem toPoly_algebraMap (r : R) :
    (algebraMap R (CoeffwisePolynomial R) r).toPoly = Polynomial.C r := rfl

variable (R) in
/-- Canonical `R`-algebra isomorphism `CoeffwisePolynomial R ≃ₐ[R] R[X]`. -/
noncomputable def algEquivPoly : CoeffwisePolynomial R ≃ₐ[R] R[X] where
  __ := ringEquivPoly R
  commutes' _ := rfl

@[simp, grind =]
theorem algEquivPoly_apply (p : CoeffwisePolynomial R) : algEquivPoly R p = p.toPoly := by
  rw [algEquivPoly]
  simp

@[simp, grind =]
theorem algEquivPoly_symm_apply (p : R[X]) : (algEquivPoly R).symm p = ⟨p⟩ := by
  dsimp [algEquivPoly, ringEquivPoly]
  rfl

/-- Under coefficientwise convergence, `CoeffwisePolynomial R` is a topological ring whenever `R`
is a topological ring. -/
instance instIsTopologicalRing [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing (CoeffwisePolynomial R) where
  continuous_add := by
    rw [isInducing_coeffFn.continuous_iff, continuous_pi_iff]
    intro n
    have h : (fun pq : CoeffwisePolynomial R × CoeffwisePolynomial R ↦
        (coeffFn ∘ fun x : CoeffwisePolynomial R × CoeffwisePolynomial R ↦ x.1 + x.2) pq n) =
        fun pq ↦ pq.1.coeffFn n + pq.2.coeffFn n := funext fun _ ↦ by simp
    exact h ▸ ((continuous_coeff n).comp continuous_fst).add
      ((continuous_coeff n).comp continuous_snd)
  continuous_mul := by
    rw [isInducing_coeffFn.continuous_iff, continuous_pi_iff]
    intro n
    have h : (fun pq : CoeffwisePolynomial R × CoeffwisePolynomial R ↦
        (coeffFn ∘ fun x : CoeffwisePolynomial R × CoeffwisePolynomial R ↦ x.1 * x.2) pq n) =
        fun pq ↦ ∑ ij ∈ Finset.antidiagonal n, pq.1.coeffFn ij.1 * pq.2.coeffFn ij.2 :=
      funext fun _ ↦ by simp [Polynomial.coeff_mul]
    exact h ▸ continuous_finsetSum _ fun ij _ ↦
      ((continuous_coeff ij.1).comp continuous_fst).mul
        ((continuous_coeff ij.2).comp continuous_snd)
  continuous_neg := by
    rw [isInducing_coeffFn.continuous_iff, continuous_pi_iff]
    intro n
    have h : (fun p : CoeffwisePolynomial R ↦ (coeffFn ∘ Neg.neg) p n) =
        fun p ↦ -(p.coeffFn n) := funext fun _ ↦ by simp
    exact h ▸ (continuous_coeff n).neg

/-- Scalar multiplication `R × CoeffwisePolynomial R → CoeffwisePolynomial R` is jointly continuous
whenever multiplication on `R` is continuous. -/
instance instContinuousSMul [TopologicalSpace R] [ContinuousMul R] :
    ContinuousSMul R (CoeffwisePolynomial R) where
  continuous_smul := by
    rw [isInducing_coeffFn.continuous_iff, continuous_pi_iff]
    intro n
    have h : (fun rp : R × CoeffwisePolynomial R ↦
        (coeffFn ∘ fun x : R × CoeffwisePolynomial R ↦ x.1 • x.2) rp n) =
        fun rp ↦ rp.1 * rp.2.coeffFn n := funext fun _ ↦ by simp
    exact h ▸ continuous_fst.mul ((continuous_coeff n).comp continuous_snd)

variable (R) in
/-- The `n`-th coefficient evaluation as a continuous `R`-linear functional on
`CoeffwisePolynomial R`. -/
noncomputable def coeffCLM [TopologicalSpace R] (n : ℕ) : CoeffwisePolynomial R →L[R] R where
  toFun p := p.coeffFn n
  map_add' p q := by simp
  map_smul' r p := by simp
  cont := continuous_coeff n

@[simp, grind =]
theorem coeffCLM_apply [TopologicalSpace R] (n : ℕ) (p : CoeffwisePolynomial R) :
    coeffCLM R n p = p.toPoly.coeff n := by
  rw [coeffCLM]
  rfl

/-- Continuous coordinate functionals `coeffCLM R n` separate all points of
`CoeffwisePolynomial R`. -/
instance instSeparatingDual [TopologicalSpace R] : SeparatingDual R (CoeffwisePolynomial R) where
  exists_ne_zero' p hp := by
    have hp' : p.toPoly ≠ 0 := fun h ↦ hp (ext h)
    obtain ⟨n, hn⟩ : ∃ n, p.toPoly.coeff n ≠ 0 := by
      by_contra! hall
      exact hp' (AddMonoidAlgebra.ext
        (Finsupp.ext fun n ↦ (hall n).trans (Polynomial.coeff_zero n).symm))
    exact ⟨coeffCLM R n, hn⟩

end CommRing

section ComplexCounterexample

private lemma not_isUnit_one_sub_smul_X {c : ℂ} (hc : c ≠ 0) :
    ¬ IsUnit ((1 : CoeffwisePolynomial ℂ) - c • X) := by
  intro hu
  have hu' : IsUnit ((1 : ℂ[X]) - c • Polynomial.X) := by
    simpa using hu.map (algEquivPoly ℂ).toRingHom
  have hdeg0 : ((1 : ℂ[X]) - c • Polynomial.X).degree = 0 :=
    Polynomial.degree_eq_zero_of_isUnit hu'
  have hdeg1 : ((1 : ℂ[X]) - c • Polynomial.X).degree = 1 := by compute_degree!
  exact one_ne_zero (hdeg1 ▸ hdeg0)

/-- **Failure of open units on coefficientwise `ℂ[X]`**: the sequence `q_k = 1 - (k + 1)⁻¹ • X`
consists of non-units (degree `1` polynomials) yet converges coefficientwise to `1`. -/
theorem not_isOpenUnits_complex : ¬ _root_.IsOpenUnits (CoeffwisePolynomial ℂ) := by
  intro hopen
  let q : ℕ → CoeffwisePolynomial ℂ := fun k ↦ 1 - ((k : ℂ) + 1)⁻¹ • X
  have htend : Tendsto q atTop (𝓝 1) := by
    rw [isInducing_coeffFn.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    rcases n with _ | _ | n
    · have h0 : (fun k : ℕ ↦ (coeffFn ∘ q) k 0) = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [q]
      rw [h0]; simp
    · have h1 : (fun k : ℕ ↦ (coeffFn ∘ q) k 1) = fun k : ℕ ↦ -(((k : ℂ) + 1)⁻¹) :=
        funext fun _ ↦ by simp [q, Polynomial.coeff_one]
      have hc0 : (1 : CoeffwisePolynomial ℂ).coeffFn 1 = 0 := by simp [Polynomial.coeff_one]
      rw [h1, hc0]
      have hreal : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).neg
      have hof : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
      exact (hof.comp hreal).congr fun _ ↦ by simp
    · have hn : (fun k : ℕ ↦ (coeffFn ∘ q) k (n + 2)) = fun _ ↦ (0 : ℂ) :=
        funext fun _ ↦ by simp [q, Polynomial.coeff_one, Polynomial.coeff_X]
      have hc0 : (1 : CoeffwisePolynomial ℂ).coeffFn (n + 2) = 0 := by simp [Polynomial.coeff_one]
      rw [hn, hc0]; exact tendsto_const_nhds
  have hu1 : IsOpen {p : CoeffwisePolynomial ℂ | IsUnit p} :=
    @IsOpenUnits.isOpen_isUnit _ _ _ hopen
  obtain ⟨k, hk⟩ := (htend.eventually (hu1.mem_nhds isUnit_one)).exists
  exact not_isUnit_one_sub_smul_X (inv_ne_zero (by norm_cast)) hk

/-- In `CoeffwisePolynomial ℂ`, the spectrum of the indeterminate `X` is all of `ℂ`. -/
@[simp, grind =]
theorem spectrum_X_complex : _root_.spectrum ℂ (X : CoeffwisePolynomial ℂ) = Set.univ := by
  rw [← AlgEquiv.spectrum_eq (algEquivPoly ℂ) X]
  change _root_.spectrum ℂ (Polynomial.X : ℂ[X]) = Set.univ
  ext z
  simp only [Set.mem_univ, iff_true, _root_.spectrum.mem_iff, Polynomial.algebraMap_eq]
  intro hu
  have hdeg0 : (Polynomial.C z - Polynomial.X).degree = 0 :=
    Polynomial.degree_eq_zero_of_isUnit hu
  have hdeg1 : (Polynomial.C z - Polynomial.X).degree = 1 := by compute_degree!
  exact one_ne_zero (hdeg1 ▸ hdeg0)

/-- **Sharpness of `IsOpenUnits` for spectral boundedness**: in the commutative Hausdorff
topological `ℂ`-algebra `CoeffwisePolynomial ℂ` (which satisfies `SeparatingDual ℂ` and
`ContinuousSMul ℂ`), `spectrum ℂ X` is not bounded in `ℂ`. -/
theorem not_isBounded_spectrum_X_complex :
    ¬ IsBounded (_root_.spectrum ℂ (X : CoeffwisePolynomial ℂ)) := by
  rw [spectrum_X_complex]
  exact NormedSpace.unbounded_univ ℂ ℂ

/-- **Sharpness of `IsOpenUnits` for spectral compactness**: in `CoeffwisePolynomial ℂ`,
`spectrum ℂ X` is not compact in `ℂ`. -/
theorem not_isCompact_spectrum_X_complex :
    ¬ IsCompact (_root_.spectrum ℂ (X : CoeffwisePolynomial ℂ)) :=
  fun hc ↦ not_isBounded_spectrum_X_complex hc.isBounded

end ComplexCounterexample

end CoeffwisePolynomial

section MatrixWitness

private def matrixEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

private lemma separatingDual_matrix_fin_two_complex :
    SeparatingDual ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  exists_ne_zero' M hM := by
    obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! hall
      exact hM (Matrix.ext hall)
    exact ⟨matrixEntryCLM i j, hij⟩

-- Positive noncommutative Kaplansky Q-algebra witness: `Matrix (Fin 2) (Fin 2) ℂ` has open units,
-- separating dual, noncommuting elements, and compact nonempty complex spectra.
example :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℂ) ∧
      T2Space (Matrix (Fin 2) (Fin 2) ℂ) ∧
      _root_.IsOpenUnits (Matrix (Fin 2) (Fin 2) ℂ) ∧
      SeparatingDual ℂ (Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ, M₁ * M₂ ≠ M₂ * M₁) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        IsCompact (_root_.spectrum ℂ M) ∧ (_root_.spectrum ℂ M).Nonempty := by
  have : SeparatingDual ℂ (Matrix (Fin 2) (Fin 2) ℂ) := separatingDual_matrix_fin_two_complex
  refine ⟨inferInstance, inferInstance, inferInstance, this,
    ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩,
    fun M ↦ ⟨IsOpenUnits.isCompact_spectrum M, IsOpenUnits.spectrum_nonempty M⟩⟩
  intro hcomm
  have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 0) hcomm
  simp at h00

end MatrixWitness

end PaperLib
