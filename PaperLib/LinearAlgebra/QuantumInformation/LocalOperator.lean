module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Operator Norm, Unitary Endomorphisms, Rayleigh Bounds, and Multi-Qubit Local Lifting

This module develops the operator norm (`PaperLib.QuantumInformation.opNorm`), linear isometries
and unitary endomorphisms (`PaperLib.QuantumInformation.IsUnitaryOp`,
`PaperLib.QuantumInformation.IsUnitaryEndo`), Loewner positivity and Rayleigh-quotient
operator-norm bounds (`PaperLib.QuantumInformation.opNorm_le_of_isSymmetric_of_bound`), bitstring
coordinate patching (`PaperLib.QuantumInformation.patchBits`), and multi-qubit local operator
lifting (`PaperLib.QuantumInformation.liftLocalOp`) on `QuantumInformation.QubitSpace n` under
standard Lean axioms.

## Main definitions

* `PaperLib.QuantumInformation.opNorm`: operator norm `‖A.toContinuousLinearMap‖` on a
  finite-dimensional complex inner product space.
* `PaperLib.QuantumInformation.IsUnitaryOp`: inner-product-preserving linear endomorphisms (linear
  isometries), coinciding with `IsUnitaryEndo` in finite dimension, together with
  `PaperLib.QuantumInformation.IsUnitaryOp.toLinearIsometryEquiv`.
* `PaperLib.QuantumInformation.IsUnitaryEndo`: unitary linear endomorphisms (inner-product
  preserving and surjective on arbitrary complex inner product spaces), together with the bundled
  linear isometry equivalence `PaperLib.QuantumInformation.IsUnitaryEndo.toLinearIsometryEquiv`.
* `PaperLib.QuantumInformation.patchBits`: coordinate patching along `ι : Fin k ↪ Fin n` on
  `Fin n → Bool`.
* `PaperLib.QuantumInformation.liftLocalOp`: lifting of a `k`-qubit operator along
  `ι : Fin k ↪ Fin n` to `QuantumInformation.QubitSpace n`.

## Main results

* `PaperLib.QuantumInformation.isUnitaryEndo_iff_isUnitaryOp`,
  `PaperLib.QuantumInformation.IsUnitaryOp.adjoint_comp_self`,
  `PaperLib.QuantumInformation.IsUnitaryOp.self_comp_adjoint`: equivalence of linear isometries
  and unitary endomorphisms in finite dimension, together with adjoint-inverse identities.
* `PaperLib.QuantumInformation.opNorm_le_of_isSymmetric_of_bound`: spectral Rayleigh-quotient
  operator-norm bound for symmetric operators.
* `PaperLib.QuantumInformation.liftLocalOp_isPositive`,
  `PaperLib.QuantumInformation.opNorm_liftLocalOp`,
  `PaperLib.QuantumInformation.opNorm_liftLocalOp_le`,
  `PaperLib.QuantumInformation.commute_liftLocalOp_of_disjoint`: positivity, exact operator-norm
  preservation, and disjoint-support commutativity for lifted local operators.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  doi:10.1017/9781316848142, ISBN 978-1-107-18056-7.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics 68, Springer,
  1980, doi:10.1007/978-1-4612-6027-1, ISBN 0-387-90427-1.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace PaperLib.QuantumInformation

section OpNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The operator norm `‖A.toContinuousLinearMap‖` of `A : H →ₗ[ℂ] H`. -/
noncomputable def opNorm (A : H →ₗ[ℂ] H) : ℝ := ‖A.toContinuousLinearMap‖

/-- Non-negativity of `opNorm`. -/
theorem opNorm_nonneg (A : H →ₗ[ℂ] H) : 0 ≤ opNorm A := norm_nonneg A.toContinuousLinearMap

/-- Fundamental bound `‖A ψ‖ ≤ opNorm A * ‖ψ‖`. -/
theorem norm_apply_le_opNorm (A : H →ₗ[ℂ] H) (ψ : H) : ‖A ψ‖ ≤ opNorm A * ‖ψ‖ :=
  A.toContinuousLinearMap.le_opNorm ψ

/-- Characterization of `opNorm A ≤ C` for `0 ≤ C` by uniform vector norm bounds. -/
theorem opNorm_le_iff {A : H →ₗ[ℂ] H} {C : ℝ} (hC : 0 ≤ C) :
    opNorm A ≤ C ↔ ∀ ψ : H, ‖A ψ‖ ≤ C * ‖ψ‖ :=
  A.toContinuousLinearMap.opNorm_le_iff hC

/-- The operator norm of `0` vanishes. -/
@[simp]
theorem opNorm_zero : opNorm (0 : H →ₗ[ℂ] H) = 0 := by simp [opNorm]

/-- The operator norm of `LinearMap.id` is at most `1`. -/
theorem opNorm_id_le_one : opNorm (LinearMap.id : H →ₗ[ℂ] H) ≤ 1 :=
  (opNorm_le_iff zero_le_one).mpr fun _ ↦ by simp

/-- On a nontrivial space, `opNorm LinearMap.id = 1`. -/
@[simp]
theorem opNorm_id [Nontrivial H] : opNorm (LinearMap.id : H →ₗ[ℂ] H) = 1 := by
  have hid : (LinearMap.id : H →ₗ[ℂ] H).toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by
    ext
    rfl
  rw [opNorm, hid, ContinuousLinearMap.norm_id]

/-- Triangle inequality for `opNorm`. -/
theorem opNorm_add_le (A B : H →ₗ[ℂ] H) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  simpa [opNorm] using norm_add_le A.toContinuousLinearMap B.toContinuousLinearMap

/-- Subtraction triangle inequality for `opNorm`. -/
theorem opNorm_sub_le (A B : H →ₗ[ℂ] H) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  simpa [opNorm] using norm_sub_le A.toContinuousLinearMap B.toContinuousLinearMap

/-- Negation invariance of `opNorm`. -/
@[simp]
theorem opNorm_neg (A : H →ₗ[ℂ] H) : opNorm (-A) = opNorm A := by simp [opNorm]

/-- Scalar homogeneity of `opNorm`. -/
@[simp]
theorem opNorm_smul (c : ℂ) (A : H →ₗ[ℂ] H) : opNorm (c • A) = ‖c‖ * opNorm A := by
  simp [opNorm, norm_smul]

/-- Submultiplicativity of `opNorm` under composition. -/
theorem opNorm_comp_le (A B : H →ₗ[ℂ] H) : opNorm (A ∘ₗ B) ≤ opNorm A * opNorm B := by
  have hcomp : (A ∘ₗ B).toContinuousLinearMap =
      A.toContinuousLinearMap.comp B.toContinuousLinearMap := by
    ext
    rfl
  rw [opNorm, hcomp]
  exact A.toContinuousLinearMap.opNorm_comp_le B.toContinuousLinearMap

/-- Cauchy–Schwarz matrix-element bound `‖⟪φ, A ψ⟫_ℂ‖ ≤ opNorm A * ‖φ‖ * ‖ψ‖`. -/
theorem abs_inner_le_opNorm (A : H →ₗ[ℂ] H) (φ ψ : H) : ‖⟪φ, A ψ⟫_ℂ‖ ≤ opNorm A * ‖φ‖ * ‖ψ‖ :=
  (norm_inner_le_norm φ (A ψ)).trans <|
    (mul_le_mul_of_nonneg_left (norm_apply_le_opNorm A ψ) (norm_nonneg φ)).trans_eq (by ring)

/-- Every orthogonal projection `S.starProjection` onto `S ≤ H` has `opNorm ≤ 1`. -/
theorem opNorm_starProjection_le_one (S : Submodule ℂ H) :
    opNorm S.starProjection.toLinearMap ≤ 1 := by
  have heq : S.starProjection.toLinearMap.toContinuousLinearMap = S.starProjection := by
    ext
    rfl
  rw [opNorm, heq]
  exact S.starProjection_norm_le

end OpNorm

section Unitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An inner-product-preserving linear endomorphism `U : H →ₗ[ℂ] H` (i.e., a linear isometry).
On a finite-dimensional complex inner product space, this is equivalent to genuine unitarity
`IsUnitaryEndo U` (which also requires surjectivity). -/
@[expose]
def IsUnitaryOp (U : H →ₗ[ℂ] H) : Prop := ∀ ψ φ : H, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ

/-- Characterization of `IsUnitaryOp` by inner-product preservation. -/
theorem isUnitaryOp_iff (U : H →ₗ[ℂ] H) :
    IsUnitaryOp U ↔ ∀ ψ φ : H, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  Iff.rfl

/-- Every inner-product-preserving linear endomorphism preserves vector norms. -/
theorem IsUnitaryOp.norm_map {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) (ψ : H) : ‖U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hU ψ ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Every inner-product-preserving linear endomorphism is injective. -/
theorem IsUnitaryOp.injective {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) : Function.Injective U :=
  fun ψ φ h ↦ by
    have h0 : ‖U (ψ - φ)‖ = 0 := by simp [map_sub, h]
    rwa [hU.norm_map, norm_eq_zero, sub_eq_zero] at h0

/-- The identity operator preserves inner products. -/
theorem IsUnitaryOp.id : IsUnitaryOp (LinearMap.id : H →ₗ[ℂ] H) := fun _ _ ↦ rfl

/-- The composition of two inner-product-preserving endomorphisms preserves inner products. -/
theorem IsUnitaryOp.comp {U V : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) (hV : IsUnitaryOp V) :
    IsUnitaryOp (U ∘ₗ V) :=
  fun ψ φ ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hU, hV]

/-- A linear endomorphism `U : H →ₗ[ℂ] H` is unitary if it preserves inner products and is
surjective. On infinite-dimensional spaces, surjectivity excludes proper linear isometries such as
the unilateral shift. -/
@[expose]
def IsUnitaryEndo (U : H →ₗ[ℂ] H) : Prop :=
  (∀ ψ φ : H, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧ Function.Surjective U

/-- Characterization of `IsUnitaryEndo` by inner-product preservation and surjectivity. -/
theorem isUnitaryEndo_iff (U : H →ₗ[ℂ] H) :
    IsUnitaryEndo U ↔ (∀ ψ φ : H, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧ Function.Surjective U :=
  Iff.rfl

/-- Every unitary endomorphism preserves inner products. -/
theorem IsUnitaryEndo.isUnitaryOp {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) : IsUnitaryOp U :=
  hU.1

/-- Every unitary endomorphism is surjective. -/
theorem IsUnitaryEndo.surjective {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) :
    Function.Surjective U :=
  hU.2

/-- Every unitary endomorphism preserves vector norms. -/
theorem IsUnitaryEndo.norm_map {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) (ψ : H) : ‖U ψ‖ = ‖ψ‖ :=
  hU.isUnitaryOp.norm_map ψ

/-- Every unitary endomorphism is injective. -/
theorem IsUnitaryEndo.injective {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) : Function.Injective U :=
  hU.isUnitaryOp.injective

/-- Every unitary endomorphism is bijective. -/
theorem IsUnitaryEndo.bijective {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) : Function.Bijective U :=
  ⟨hU.injective, hU.surjective⟩

/-- Bundle a unitary endomorphism on any complex inner product space as `H ≃ₗᵢ[ℂ] H`. -/
noncomputable def IsUnitaryEndo.toLinearIsometryEquiv {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) :
    H ≃ₗᵢ[ℂ] H :=
  { LinearEquiv.ofBijective U hU.bijective with
    norm_map' := hU.norm_map }

/-- Evaluation of `IsUnitaryEndo.toLinearIsometryEquiv` agrees with `U`. -/
@[simp]
theorem IsUnitaryEndo.toLinearIsometryEquiv_apply {U : H →ₗ[ℂ] H}
    (hU : IsUnitaryEndo U) (ψ : H) : hU.toLinearIsometryEquiv ψ = U ψ := by
  unfold IsUnitaryEndo.toLinearIsometryEquiv
  rfl

/-- The identity operator is a unitary endomorphism. -/
theorem IsUnitaryEndo.id : IsUnitaryEndo (LinearMap.id : H →ₗ[ℂ] H) :=
  ⟨IsUnitaryOp.id, Function.surjective_id⟩

/-- The composition of two unitary endomorphisms is a unitary endomorphism. -/
theorem IsUnitaryEndo.comp {U V : H →ₗ[ℂ] H}
    (hU : IsUnitaryEndo U) (hV : IsUnitaryEndo V) : IsUnitaryEndo (U ∘ₗ V) :=
  ⟨hU.isUnitaryOp.comp hV.isUnitaryOp, hU.surjective.comp hV.surjective⟩

section FiniteDimensionalUnitary

variable [FiniteDimensional ℂ H]

/-- On a finite-dimensional complex inner product space, every inner-product-preserving
endomorphism is surjective and hence a unitary endomorphism. -/
theorem IsUnitaryOp.isUnitaryEndo {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) : IsUnitaryEndo U :=
  ⟨hU, LinearMap.injective_iff_surjective.mp hU.injective⟩

/-- On a finite-dimensional complex inner product space, `IsUnitaryEndo` coincides with
`IsUnitaryOp`. -/
theorem isUnitaryEndo_iff_isUnitaryOp {U : H →ₗ[ℂ] H} : IsUnitaryEndo U ↔ IsUnitaryOp U :=
  ⟨IsUnitaryEndo.isUnitaryOp, IsUnitaryOp.isUnitaryEndo⟩

/-- Bundle an inner-product-preserving endomorphism on a finite-dimensional space as
`H ≃ₗᵢ[ℂ] H`. -/
noncomputable def IsUnitaryOp.toLinearIsometryEquiv {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) :
    H ≃ₗᵢ[ℂ] H :=
  hU.isUnitaryEndo.toLinearIsometryEquiv

/-- Evaluation of `IsUnitaryOp.toLinearIsometryEquiv` agrees with `U`. -/
@[simp]
theorem IsUnitaryOp.toLinearIsometryEquiv_apply {U : H →ₗ[ℂ] H}
    (hU : IsUnitaryOp U) (ψ : H) : hU.toLinearIsometryEquiv ψ = U ψ :=
  hU.isUnitaryEndo.toLinearIsometryEquiv_apply ψ

/-- Every inner-product-preserving operator on a finite-dimensional space has `opNorm ≤ 1`. -/
theorem IsUnitaryOp.opNorm_le_one {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) : opNorm U ≤ 1 :=
  (opNorm_le_iff zero_le_one).mpr fun ψ ↦ by rw [hU.norm_map, one_mul]

/-- Left adjoint-inverse identity `U† ∘ₗ U = id` on a finite-dimensional space. -/
theorem IsUnitaryOp.adjoint_comp_self {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) :
    U.adjoint ∘ₗ U = LinearMap.id :=
  LinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hU ψ φ, LinearMap.id_apply]

/-- Right adjoint-inverse identity `U ∘ₗ U† = id` on a finite-dimensional space. -/
theorem IsUnitaryOp.self_comp_adjoint {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) :
    U ∘ₗ U.adjoint = LinearMap.id := by
  ext ψ
  obtain ⟨φ, rfl⟩ := hU.toLinearIsometryEquiv.surjective ψ
  change U ((U.adjoint ∘ₗ U) φ) = U φ
  rw [hU.adjoint_comp_self, LinearMap.id_apply]

/-- On a finite-dimensional space, the adjoint of an `IsUnitaryOp` map is `IsUnitaryOp`. -/
theorem IsUnitaryOp.adjoint {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) : IsUnitaryOp U.adjoint :=
  fun ψ φ ↦ by
    calc ⟪U.adjoint ψ, U.adjoint φ⟫_ℂ = ⟪ψ, (U ∘ₗ U.adjoint) φ⟫_ℂ := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      _ = ⟪ψ, φ⟫_ℂ := by rw [hU.self_comp_adjoint, LinearMap.id_apply]

/-- Every unitary endomorphism on a finite-dimensional space has `opNorm ≤ 1`. -/
theorem IsUnitaryEndo.opNorm_le_one {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) : opNorm U ≤ 1 :=
  hU.isUnitaryOp.opNorm_le_one

/-- Left adjoint-inverse identity `U† ∘ₗ U = id` for unitary endomorphisms. -/
theorem IsUnitaryEndo.adjoint_comp_self {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) :
    U.adjoint ∘ₗ U = LinearMap.id :=
  hU.isUnitaryOp.adjoint_comp_self

/-- Right adjoint-inverse identity `U ∘ₗ U† = id` for unitary endomorphisms. -/
theorem IsUnitaryEndo.self_comp_adjoint {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) :
    U ∘ₗ U.adjoint = LinearMap.id :=
  hU.isUnitaryOp.self_comp_adjoint

/-- The adjoint of a unitary endomorphism on a finite-dimensional space is unitary. -/
theorem IsUnitaryEndo.adjoint {U : H →ₗ[ℂ] H} (hU : IsUnitaryEndo U) :
    IsUnitaryEndo U.adjoint :=
  hU.isUnitaryOp.adjoint.isUnitaryEndo

end FiniteDimensionalUnitary

example : IsUnitaryOp (LinearMap.id : QubitSpace 2 →ₗ[ℂ] QubitSpace 2) := IsUnitaryOp.id

example : ¬ IsUnitaryOp (0 : QubitSpace 2 →ₗ[ℂ] QubitSpace 2) := by
  intro h0
  have h1 := h0 (ket fun _ ↦ false) (ket fun _ ↦ false)
  rw [LinearMap.zero_apply, inner_zero_left, inner_ket_self] at h1
  exact zero_ne_one h1

end Unitary

section ExpectationAndRayleigh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every positive operator has non-negative real expectation value in all states. -/
theorem expectationValue_nonneg_of_isPositive {A : H →ₗ[ℂ] H} (hA : A.IsPositive) (ψ : H) :
    0 ≤ expectationValue A ψ :=
  hA.re_inner_nonneg_right ψ

/-- An operator `A` is positive iff it is symmetric and has non-negative expectation values. -/
theorem isPositive_iff_isSymmetric_and_expectationValue_nonneg (A : H →ₗ[ℂ] H) :
    A.IsPositive ↔ A.IsSymmetric ∧ ∀ ψ : H, 0 ≤ expectationValue A ψ :=
  ⟨fun hA ↦ ⟨hA.isSymmetric, expectationValue_nonneg_of_isPositive hA⟩,
   fun ⟨hSym, hpos⟩ ↦ ⟨hSym, fun ψ ↦ by
     have h := hpos ψ
     rwa [expectationValue_apply, ← hSym] at h⟩⟩

/-- Homogeneous extension of a unit-vector lower bound on `expectationValue`. -/
theorem expectationValue_ge_of_forall_norm_eq_one {A : H →ₗ[ℂ] H} {β : ℝ}
    (h : ∀ ψ : H, ‖ψ‖ = 1 → β ≤ expectationValue A ψ) (v : H) :
    β * ‖v‖ ^ 2 ≤ expectationValue A v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hAu := h ((‖v‖⁻¹ : ℝ) • v) hunit
    have hexp : expectationValue A ((‖v‖⁻¹ : ℝ) • v) = ‖v‖⁻¹ ^ 2 * expectationValue A v := by
      rw [← Complex.coe_smul, expectationValue_apply, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← expectationValue_apply]
    rw [hexp] at hAu
    have hmul := mul_le_mul_of_nonneg_left hAu (sq_pos_of_pos hnorm).le
    have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * expectationValue A v) = expectationValue A v := by
      field_simp [hnorm.ne']
    linarith

/-- If a symmetric operator `A` has expectation at least `β` on all unit vectors, then
`A - β • id` is positive semidefinite. -/
theorem isPositive_sub_smul_id_of_forall_norm_eq_one {A : H →ₗ[ℂ] H} {β : ℝ}
    (hSym : A.IsSymmetric) (h : ∀ ψ : H, ‖ψ‖ = 1 → β ≤ expectationValue A ψ) :
    (A - (β : ℂ) • LinearMap.id).IsPositive := by
  rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
  refine ⟨hSym.sub (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal β)), fun v ↦ ?_⟩
  rw [expectationValue_sub, expectationValue_ofReal_smul_id, sub_nonneg]
  exact expectationValue_ge_of_forall_norm_eq_one h v

section FiniteDimensionalRayleigh

variable [FiniteDimensional ℂ H]

/-- **Spectral Rayleigh-Quotient Bound**: if `A : H →ₗ[ℂ] H` is symmetric and satisfies
`|expectationValue A ψ| ≤ C * ‖ψ‖ ^ 2` for all `ψ` with `0 ≤ C`, then `opNorm A ≤ C`. -/
theorem opNorm_le_of_isSymmetric_of_bound {A : H →ₗ[ℂ] H} {C : ℝ} (hSym : A.IsSymmetric)
    (hC : 0 ≤ C) (hbound : ∀ ψ : H, |expectationValue A ψ| ≤ C * ‖ψ‖ ^ 2) : opNorm A ≤ C := by
  refine (opNorm_le_iff hC).mpr fun ψ ↦ ?_
  let d := Module.finrank ℂ H
  let b := hSym.eigenvectorBasis (rfl : Module.finrank ℂ H = d)
  have heig : ∀ i : Fin d, |hSym.eigenvalues rfl i| ≤ C := fun i ↦ by
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbi := hbound (b i)
    have hexp : expectationValue A (b i) = hSym.eigenvalues rfl i := by
      change (⟪b i, A (hSym.eigenvectorBasis rfl i)⟫_ℂ).re = hSym.eigenvalues rfl i
      rw [hSym.apply_eigenvectorBasis, inner_smul_right]
      have hinner : ⟪b i, hSym.eigenvectorBasis rfl i⟫_ℂ = 1 := by
        change ⟪b i, b i⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, hb_norm]
        simp
      rw [hinner, mul_one]
      exact Complex.ofReal_re _
    rwa [hexp, hb_norm, one_pow, mul_one] at hbi
  have hsq : ‖A ψ‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    rw [← b.repr.norm_map (A ψ), EuclideanSpace.norm_sq_eq, mul_pow, ← b.repr.norm_map ψ,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hSym.eigenvectorBasis_apply_self_apply rfl ψ i, norm_mul, RCLike.norm_ofReal, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hC]; exact heig i)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg ψ))

/-- If `0 ≤ A` and `0 ≤ id - A` in the Loewner order, then `opNorm A ≤ 1`. -/
theorem opNorm_le_one_of_isPositive_of_sub_isPositive {A : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hI : (LinearMap.id - A).IsPositive) : opNorm A ≤ 1 := by
  refine opNorm_le_of_isSymmetric_of_bound hA.isSymmetric zero_le_one fun ψ ↦ ?_
  have hsub := expectationValue_nonneg_of_isPositive hI ψ
  rw [expectationValue_sub, expectationValue_id] at hsub
  rw [abs_of_nonneg (expectationValue_nonneg_of_isPositive hA ψ), one_mul]
  linarith

/-- If `0 ≤ A ≤ id` and `0 ≤ B ≤ id`, then `opNorm (A - B) ≤ 1`. -/
theorem opNorm_sub_le_one_of_isPositive_of_le_id {A B : H →ₗ[ℂ] H}
    (hA0 : A.IsPositive) (hA1 : (LinearMap.id - A).IsPositive)
    (hB0 : B.IsPositive) (hB1 : (LinearMap.id - B).IsPositive) : opNorm (A - B) ≤ 1 := by
  refine opNorm_le_of_isSymmetric_of_bound (hA0.isSymmetric.sub hB0.isSymmetric) zero_le_one
    fun ψ ↦ ?_
  have hA_nn := expectationValue_nonneg_of_isPositive hA0 ψ
  have hB_nn := expectationValue_nonneg_of_isPositive hB0 ψ
  have hA_le := expectationValue_nonneg_of_isPositive hA1 ψ
  have hB_le := expectationValue_nonneg_of_isPositive hB1 ψ
  rw [expectationValue_sub, expectationValue_id] at hA_le hB_le
  rw [expectationValue_sub, one_mul, abs_le]
  constructor <;> linarith

/-- If `0 ≤ A ≤ id` and `0 ≤ B ≤ id`, then `opNorm (A + B) ≤ 2`. -/
theorem opNorm_add_le_two_of_isPositive_of_le_id {A B : H →ₗ[ℂ] H}
    (hA0 : A.IsPositive) (hA1 : (LinearMap.id - A).IsPositive)
    (hB0 : B.IsPositive) (hB1 : (LinearMap.id - B).IsPositive) : opNorm (A + B) ≤ 2 :=
  (opNorm_add_le A B).trans <| by
    linarith [opNorm_le_one_of_isPositive_of_sub_isPositive hA0 hA1,
      opNorm_le_one_of_isPositive_of_sub_isPositive hB0 hB1]

end FiniteDimensionalRayleigh

end ExpectationAndRayleigh

section LiftLocalOp

/-- Replace coordinates of `x : Fin n → Bool` along `ι : Fin k ↪ Fin n` by `y : Fin k → Bool`. -/
def patchBits {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool)
    (y : Fin k → Bool) : Fin n → Bool :=
  fun r ↦ if h : ∃ j : Fin k, ι j = r then y (Finset.min' (Finset.univ.filter fun j ↦ ι j = r)
    (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)) else x r

/-- Evaluating `patchBits ι x y` at `ι j` yields `y j`. -/
@[simp]
theorem patchBits_apply_emb {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool)
    (y : Fin k → Bool) (j : Fin k) : patchBits ι x y (ι j) = y j := by
  have hex : ∃ j' : Fin k, ι j' = ι j := ⟨j, rfl⟩
  dsimp only [patchBits]
  simp only [hex, ↓reduceDIte]
  have hmem := Finset.min'_mem (Finset.univ.filter fun j' ↦ ι j' = ι j)
    (let ⟨j', hj'⟩ := hex; ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩⟩)
  exact congrArg y (ι.injective (Finset.mem_filter.mp hmem).2)

/-- Restricting `patchBits ι x y` back along `ι` recovers `y`. -/
@[simp]
theorem patchBits_comp_emb {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool)
    (y : Fin k → Bool) : patchBits ι x y ∘ ι = y :=
  funext (patchBits_apply_emb ι x y)

/-- Outside `Set.range ι`, `patchBits ι x y` leaves `x` unchanged. -/
theorem patchBits_apply_of_notMem_range {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool)
    (y : Fin k → Bool) {r : Fin n} (hr : r ∉ Set.range ι) : patchBits ι x y r = x r := by
  have hne : ¬∃ j : Fin k, ι j = r := fun ⟨j, hj⟩ ↦ hr ⟨j, hj⟩
  dsimp only [patchBits]
  simp only [hne, ↓reduceDIte]

/-- Patching `x` with its own `ι`-coordinates returns `x`. -/
@[simp]
theorem patchBits_self {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool) :
    patchBits ι x (x ∘ ι) = x := by
  ext r
  by_cases hr : r ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hr
    exact patchBits_apply_emb ι x (x ∘ ι) j
  · exact patchBits_apply_of_notMem_range ι x (x ∘ ι) hr

/-- Consecutive `patchBits` along the same embedding overwrite with the outer patch. -/
@[simp]
theorem patchBits_patchBits {n k : ℕ} (ι : Fin k ↪ Fin n) (x : Fin n → Bool)
    (y z : Fin k → Bool) : patchBits ι (patchBits ι x y) z = patchBits ι x z := by
  ext r
  by_cases hr : r ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hr
    simp
  · rw [patchBits_apply_of_notMem_range ι _ z hr, patchBits_apply_of_notMem_range ι x y hr,
      patchBits_apply_of_notMem_range ι x z hr]

/-- `patchBits ι x y` depends on `x` only through coordinates outside `Set.range ι`. -/
theorem patchBits_eq_of_eq_outside {n k : ℕ} (ι : Fin k ↪ Fin n) {x x' : Fin n → Bool}
    (y : Fin k → Bool) (h : ∀ r ∉ Set.range ι, x r = x' r) :
    patchBits ι x y = patchBits ι x' y := by
  ext r
  by_cases hr : r ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hr
    simp
  · rw [patchBits_apply_of_notMem_range ι x y hr, patchBits_apply_of_notMem_range ι x' y hr,
      h r hr]

/-- Coordinate patches along disjoint embeddings commute. -/
theorem patchBits_comm_of_disjoint {n k₁ k₂ : ℕ} {ι₁ : Fin k₁ ↪ Fin n} {ι₂ : Fin k₂ ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.image ι₁) (Finset.univ.image ι₂))
    (x : Fin n → Bool) (y₁ : Fin k₁ → Bool) (y₂ : Fin k₂ → Bool) :
    patchBits ι₁ (patchBits ι₂ x y₂) y₁ = patchBits ι₂ (patchBits ι₁ x y₁) y₂ := by
  ext r
  by_cases hr₁ : r ∈ Set.range ι₁
  · obtain ⟨j₁, rfl⟩ := hr₁
    have hr₂ : ι₁ j₁ ∉ Set.range ι₂ := fun ⟨j₂, hj₂⟩ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
        (hj₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
    rw [patchBits_apply_emb, patchBits_apply_of_notMem_range ι₂ _ y₂ hr₂, patchBits_apply_emb]
  · by_cases hr₂ : r ∈ Set.range ι₂
    · obtain ⟨j₂, rfl⟩ := hr₂
      rw [patchBits_apply_of_notMem_range ι₁ _ y₁ hr₁, patchBits_apply_emb, patchBits_apply_emb]
    · rw [patchBits_apply_of_notMem_range ι₁ _ y₁ hr₁,
        patchBits_apply_of_notMem_range ι₂ x y₂ hr₂,
        patchBits_apply_of_notMem_range ι₂ _ y₂ hr₂,
        patchBits_apply_of_notMem_range ι₁ x y₁ hr₁]

/-- Patching along `ι₁` leaves coordinates along a disjoint embedding `ι₂` invariant. -/
theorem patchBits_comp_emb_of_disjoint {n k₁ k₂ : ℕ} {ι₁ : Fin k₁ ↪ Fin n} {ι₂ : Fin k₂ ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.image ι₁) (Finset.univ.image ι₂))
    (x : Fin n → Bool) (y₁ : Fin k₁ → Bool) : patchBits ι₁ x y₁ ∘ ι₂ = x ∘ ι₂ :=
  funext fun j₂ ↦ patchBits_apply_of_notMem_range ι₁ x y₁ fun ⟨j₁, hj₁⟩ ↦
    Finset.disjoint_left.mp hdisj (hj₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))

private def fiberEquiv {n k : ℕ} (ι : Fin k ↪ Fin n) :
    (Fin n → Bool) ≃ ((Fin k → Bool) × ({r : Fin n // r ∉ Finset.univ.image ι} → Bool)) where
  toFun x := (x ∘ ι, fun r ↦ x r.1)
  invFun p :=
    patchBits ι (fun r ↦ if hr : r ∈ Finset.univ.image ι then false else p.2 ⟨r, hr⟩) p.1
  left_inv x := by
    ext r
    dsimp only
    by_cases hr : r ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hr
      simp
    · have hr' : r ∉ Finset.univ.image ι := by simpa [Finset.mem_image] using hr
      rw [patchBits_apply_of_notMem_range ι _ _ hr]
      simp only [hr', ↓reduceDIte]
  right_inv := fun ⟨y, w⟩ ↦ by
    ext j
    · dsimp only
      simp
    · dsimp only
      have hj : j.1 ∉ Set.range ι := fun ⟨i, hi⟩ ↦
        j.2 (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [patchBits_apply_of_notMem_range ι _ y hj]
      simp only [j.2, ↓reduceDIte]

private lemma fiberEquiv_symm_fst {n k : ℕ} (ι : Fin k ↪ Fin n) (y : Fin k → Bool)
    (w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool) :
    (fiberEquiv ι).symm (y, w) ∘ ι = y := by
  change ((fiberEquiv ι) ((fiberEquiv ι).symm (y, w))).1 = y
  simp

private lemma fiberEquiv_symm_patchBits {n k : ℕ} (ι : Fin k ↪ Fin n)
    (y z : Fin k → Bool) (w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool) :
    patchBits ι ((fiberEquiv ι).symm (y, w)) z = (fiberEquiv ι).symm (z, w) := by
  simp [fiberEquiv]

private lemma ket_sum_repr {k : ℕ} (v : QubitSpace k) :
    ∑ y : Fin k → Bool, ⟪ket y, v⟫_ℂ • ket y = v := by
  ext z
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, inner_ket_left,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma apply_ofLp_eq_sum_ket {k : ℕ} (L : QubitSpace k →ₗ[ℂ] QubitSpace k)
    (v : QubitSpace k) (y : Fin k → Bool) :
    (L v).ofLp y = ∑ z : Fin k → Bool, ⟪ket y, L (ket z)⟫_ℂ * v.ofLp z := by
  rw [← inner_ket_left]
  conv_lhs => rw [← ket_sum_repr v]
  simp [map_sum, map_smul, inner_sum, inner_smul_right, inner_ket_left, mul_comm]

/-- Lift a `k`-qubit operator `L` along `ι : Fin k ↪ Fin n` to `QubitSpace n`. -/
noncomputable def liftLocalOp {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ∑ y : Fin k → Bool, ⟪ket (x ∘ ι), L (ket y)⟫_ℂ * ψ.ofLp (patchBits ι x y)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinatewise evaluation of `liftLocalOp ι L`. -/
theorem liftLocalOp_apply {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (liftLocalOp ι L ψ).ofLp x =
      ∑ y : Fin k → Bool, ⟪ket (x ∘ ι), L (ket y)⟫_ℂ * ψ.ofLp (patchBits ι x y) := by
  unfold liftLocalOp
  rfl

/-- Action of `liftLocalOp ι L` on a computational basis ket `|z⟩`. -/
theorem liftLocalOp_ket {n k : ℕ} (ι : Fin k ↪ Fin n) (L : QubitSpace k →ₗ[ℂ] QubitSpace k)
    (z : Fin n → Bool) : liftLocalOp ι L (ket z) =
      ∑ y : Fin k → Bool, ⟪ket y, L (ket (z ∘ ι))⟫_ℂ • ket (patchBits ι z y) := by
  ext x
  simp only [liftLocalOp_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hout : ∀ r ∉ Set.range ι, x r = z r
  · have hpatch : patchBits ι z (x ∘ ι) = x := by
      rw [patchBits_eq_of_eq_outside ι (x ∘ ι) (fun r hr ↦ (hout r hr).symm), patchBits_self]
    have hlhs : ∀ y, patchBits ι x y = z ↔ y = z ∘ ι := fun y ↦
      ⟨fun h ↦ by rw [← h, patchBits_comp_emb],
       fun h ↦ by rw [h, patchBits_eq_of_eq_outside ι (z ∘ ι) hout, patchBits_self]⟩
    have hrhs : ∀ y, x = patchBits ι z y ↔ y = x ∘ ι := fun y ↦
      ⟨fun h ↦ by rw [h, patchBits_comp_emb], fun h ↦ by rw [h, hpatch]⟩
    simp [hlhs, hrhs]
  · push Not at hout
    obtain ⟨r, hr, hxz⟩ := hout
    simp [show ∀ y, patchBits ι x y ≠ z from fun y h ↦
        hxz ((patchBits_apply_of_notMem_range ι x y hr).symm.trans (congrFun h r)),
      show ∀ y, x ≠ patchBits ι z y from fun y h ↦
        hxz ((congrFun h r).trans (patchBits_apply_of_notMem_range ι z y hr))]

/-- Computational-basis matrix elements of `liftLocalOp ι L`. -/
theorem inner_ket_liftLocalOp_ket {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) (x z : Fin n → Bool) :
    ⟪ket x, liftLocalOp ι L (ket z)⟫_ℂ =
      if patchBits ι x (z ∘ ι) = z then ⟪ket (x ∘ ι), L (ket (z ∘ ι))⟫_ℂ else 0 := by
  rw [inner_ket_left, liftLocalOp_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero]
  by_cases h : patchBits ι x (z ∘ ι) = z
  · simp [h, show ∀ y, patchBits ι x y = z ↔ y = z ∘ ι from fun y ↦
      ⟨fun hy ↦ by rw [← hy, patchBits_comp_emb], fun hy ↦ hy ▸ h⟩]
  · simp [h, show ∀ y, patchBits ι x y ≠ z from fun y hy ↦
      h ((show y = z ∘ ι by rw [← hy, patchBits_comp_emb]) ▸ hy)]

/-- Lifting `0` yields `0`. -/
@[simp]
theorem liftLocalOp_zero {n k : ℕ} (ι : Fin k ↪ Fin n) :
    liftLocalOp ι (0 : QubitSpace k →ₗ[ℂ] QubitSpace k) = 0 := by
  ext
  simp [liftLocalOp_apply]

/-- Lifting `LinearMap.id` yields `LinearMap.id`. -/
@[simp]
theorem liftLocalOp_id {n k : ℕ} (ι : Fin k ↪ Fin n) :
    liftLocalOp ι (LinearMap.id : QubitSpace k →ₗ[ℂ] QubitSpace k) = LinearMap.id := by
  ext
  simp [liftLocalOp_apply, inner_ket_left]

/-- Additivity of `liftLocalOp`. -/
theorem liftLocalOp_add {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L₁ L₂ : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    liftLocalOp ι (L₁ + L₂) = liftLocalOp ι L₁ + liftLocalOp ι L₂ := by
  ext
  simp [liftLocalOp_apply, inner_add_right, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `liftLocalOp`. -/
theorem liftLocalOp_sub {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L₁ L₂ : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    liftLocalOp ι (L₁ - L₂) = liftLocalOp ι L₁ - liftLocalOp ι L₂ := by
  ext
  simp [liftLocalOp_apply, inner_sub_right, sub_mul, Finset.sum_sub_distrib]

/-- Scalar linearity of `liftLocalOp`. -/
theorem liftLocalOp_smul {n k : ℕ} (ι : Fin k ↪ Fin n) (c : ℂ)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    liftLocalOp ι (c • L) = c • liftLocalOp ι L := by
  ext
  simp [liftLocalOp_apply, inner_smul_right, mul_assoc, Finset.mul_sum]

/-- Multiplicativity of `liftLocalOp` under operator composition. -/
theorem liftLocalOp_comp {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L₁ L₂ : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    liftLocalOp ι (L₁ ∘ₗ L₂) = liftLocalOp ι L₁ ∘ₗ liftLocalOp ι L₂ := by
  ext ψ x
  simp only [LinearMap.comp_apply, liftLocalOp_apply, patchBits_comp_emb, patchBits_patchBits]
  calc ∑ z, ⟪ket (x ∘ ι), L₁ (L₂ (ket z))⟫_ℂ * ψ.ofLp (patchBits ι x z)
      = ∑ z, (∑ y, ⟪ket (x ∘ ι), L₁ (ket y)⟫_ℂ * ⟪ket y, L₂ (ket z)⟫_ℂ) *
          ψ.ofLp (patchBits ι x z) := Finset.sum_congr rfl fun z _ ↦ congrArg (· * _) (by
        conv_lhs => rw [← ket_sum_repr (L₂ (ket z))]
        simp [map_sum, map_smul, inner_sum, inner_smul_right, inner_ket_left, mul_comm])
    _ = ∑ y, ⟪ket (x ∘ ι), L₁ (ket y)⟫_ℂ *
          ∑ z, ⟪ket y, L₂ (ket z)⟫_ℂ * ψ.ofLp (patchBits ι x z) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-- Adjoint equivariance `(liftLocalOp ι L)† = liftLocalOp ι L†`. -/
@[simp]
theorem liftLocalOp_adjoint {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    (liftLocalOp ι L).adjoint = liftLocalOp ι L.adjoint := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [liftLocalOp_apply, RCLike.inner_apply, map_sum, map_mul, LinearMap.adjoint_inner_right]
  rw [← (fiberEquiv ι).symm.sum_comp, ← (fiberEquiv ι).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [fiberEquiv_symm_fst, fiberEquiv_symm_fst, fiberEquiv_symm_patchBits,
    fiberEquiv_symm_patchBits, inner_conj_symm (ket y)]
  ring

/-- `liftLocalOp` preserves symmetry (Hermiticity). -/
theorem liftLocalOp_isSymmetric {n k : ℕ} (ι : Fin k ↪ Fin n)
    {L : QubitSpace k →ₗ[ℂ] QubitSpace k} (hL : L.IsSymmetric) :
    (liftLocalOp ι L).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', liftLocalOp_adjoint]
  have hSA : L.adjoint = L := (LinearMap.isSymmetric_iff_isSelfAdjoint L).mp hL
  rw [hSA]

/-- `liftLocalOp` preserves Loewner positivity. -/
theorem liftLocalOp_isPositive {n k : ℕ} (ι : Fin k ↪ Fin n)
    {L : QubitSpace k →ₗ[ℂ] QubitSpace k} (hL : L.IsPositive) :
    (liftLocalOp ι L).IsPositive := by
  refine ⟨liftLocalOp_isSymmetric ι hL.isSymmetric, fun ψ ↦ ?_⟩
  have hinner : ⟪liftLocalOp ι L ψ, ψ⟫_ℂ =
      ∑ w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool,
        ⟪L (WithLp.toLp 2 fun y ↦ ψ.ofLp ((fiberEquiv ι).symm (y, w))),
          WithLp.toLp 2 fun y ↦ ψ.ofLp ((fiberEquiv ι).symm (y, w))⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp only [liftLocalOp_apply, RCLike.inner_apply]
    rw [← (fiberEquiv ι).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [RCLike.inner_apply]
    refine congrArg (ψ.ofLp ((fiberEquiv ι).symm (y, w)) * ·) ?_
    rw [fiberEquiv_symm_fst, apply_ofLp_eq_sum_ket L _ y]
    simp only [fiberEquiv_symm_patchBits, map_sum, map_mul]
  rw [hinner, map_sum]
  exact Finset.sum_nonneg fun w _ ↦ hL.re_inner_nonneg_left _

private lemma liftLocalOp_fiber_apply {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) (ψ : QubitSpace n)
    (w : {r : Fin n // r ∉ Finset.univ.image ι} → Bool) (y : Fin k → Bool) :
    (liftLocalOp ι L ψ).ofLp ((fiberEquiv ι).symm (y, w)) =
      (L (WithLp.toLp 2 fun z ↦ ψ.ofLp ((fiberEquiv ι).symm (z, w)))).ofLp y := by
  rw [liftLocalOp_apply, fiberEquiv_symm_fst, apply_ofLp_eq_sum_ket L _ y]
  simp [fiberEquiv_symm_patchBits]

/-- `liftLocalOp` preserves inner-product-preserving endomorphisms. -/
theorem liftLocalOp_isUnitaryOp {n k : ℕ} (ι : Fin k ↪ Fin n)
    {U : QubitSpace k →ₗ[ℂ] QubitSpace k} (hU : IsUnitaryOp U) :
    IsUnitaryOp (liftLocalOp ι U) := fun ψ φ ↦ by
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, liftLocalOp_adjoint,
    ← liftLocalOp_comp, hU.adjoint_comp_self, liftLocalOp_id, LinearMap.id_apply]

/-- `liftLocalOp` preserves unitary endomorphisms. -/
theorem liftLocalOp_isUnitaryEndo {n k : ℕ} (ι : Fin k ↪ Fin n)
    {U : QubitSpace k →ₗ[ℂ] QubitSpace k} (hU : IsUnitaryEndo U) :
    IsUnitaryEndo (liftLocalOp ι U) :=
  (liftLocalOp_isUnitaryOp ι hU.isUnitaryOp).isUnitaryEndo

/-- Lifting a local operator does not increase the operator norm. -/
theorem opNorm_liftLocalOp_le {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) : opNorm (liftLocalOp ι L) ≤ opNorm L := by
  refine (opNorm_le_iff (opNorm_nonneg L)).mpr fun ψ ↦ ?_
  have hsq : ‖liftLocalOp ι L ψ‖ ^ 2 ≤ (opNorm L * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      ← (fiberEquiv ι).symm.sum_comp, ← (fiberEquiv ι).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    let ψw : QubitSpace k := WithLp.toLp 2 fun y ↦ ψ.ofLp ((fiberEquiv ι).symm (y, w))
    have hcoord : ∀ y, (liftLocalOp ι L ψ).ofLp ((fiberEquiv ι).symm (y, w)) = (L ψw).ofLp y :=
      liftLocalOp_fiber_apply ι L ψ w
    simp_rw [hcoord, ← EuclideanSpace.norm_sq_eq (L ψw)]
    have hψw : ∑ y, ‖ψ.ofLp ((fiberEquiv ι).symm (y, w))‖ ^ 2 = ‖ψw‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq ψw).symm
    rw [hψw, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_opNorm L ψw) 2
  exact le_of_sq_le_sq hsq (mul_nonneg (opNorm_nonneg L) (norm_nonneg ψ))

/-- Lifting a local operator preserves the operator norm exactly. -/
theorem opNorm_liftLocalOp {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : QubitSpace k →ₗ[ℂ] QubitSpace k) : opNorm (liftLocalOp ι L) = opNorm L := by
  refine le_antisymm (opNorm_liftLocalOp_le ι L) ?_
  refine (opNorm_le_iff (opNorm_nonneg (liftLocalOp ι L))).mpr fun v ↦ ?_
  let w₀ : {r : Fin n // r ∉ Finset.univ.image ι} → Bool := fun _ ↦ false
  let ψ : QubitSpace n :=
    WithLp.toLp 2 fun x ↦ if (fiberEquiv ι x).2 = w₀ then v.ofLp (x ∘ ι) else 0
  have hψ_coord : ∀ y w, ψ.ofLp ((fiberEquiv ι).symm (y, w)) =
      if w = w₀ then v.ofLp y else 0 := fun y w ↦ by
    simp [ψ, fiberEquiv_symm_fst]
  have hψ_norm : ‖ψ‖ = ‖v‖ := by
    have hsq : ‖ψ‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← (fiberEquiv ι).symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner : ∀ w, ∑ y : Fin k → Bool, ‖ψ.ofLp ((fiberEquiv ι).symm (y, w))‖ ^ 2 =
          if w = w₀ then ∑ y : Fin k → Bool, ‖v.ofLp y‖ ^ 2 else 0 := fun w ↦ by
        by_cases hw : w = w₀ <;> simp [hψ_coord, hw]
      simp [hinner]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg v))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg ψ))
  have hLv_le : ‖L v‖ ≤ ‖liftLocalOp ι L ψ‖ := by
    have hsq : ‖L v‖ ^ 2 ≤ ‖liftLocalOp ι L ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← (fiberEquiv ι).symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hv_eq : (WithLp.toLp 2 fun z ↦ ψ.ofLp ((fiberEquiv ι).symm (z, w₀))) = v := by
        ext z
        simp [hψ_coord]
      have hw₀ :
          ∑ y : Fin k → Bool, ‖(liftLocalOp ι L ψ).ofLp ((fiberEquiv ι).symm (y, w₀))‖ ^ 2 =
            ∑ y : Fin k → Bool, ‖(L v).ofLp y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [liftLocalOp_fiber_apply, hv_eq]
      rw [← hw₀]
      exact Finset.single_le_sum
        (f := fun w ↦
          ∑ y : Fin k → Bool, ‖(liftLocalOp ι L ψ).ofLp ((fiberEquiv ι).symm (y, w))‖ ^ 2)
        (fun w _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _) (Finset.mem_univ w₀)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  calc ‖L v‖ ≤ ‖liftLocalOp ι L ψ‖ := hLv_le
    _ ≤ opNorm (liftLocalOp ι L) * ‖ψ‖ := norm_apply_le_opNorm (liftLocalOp ι L) ψ
    _ = opNorm (liftLocalOp ι L) * ‖v‖ := by rw [hψ_norm]

/-- Local operators lifted onto disjoint qubit subsets commute. -/
theorem commute_liftLocalOp_of_disjoint {n k₁ k₂ : ℕ}
    {ι₁ : Fin k₁ ↪ Fin n} {ι₂ : Fin k₂ ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.image ι₁) (Finset.univ.image ι₂))
    (L₁ : QubitSpace k₁ →ₗ[ℂ] QubitSpace k₁) (L₂ : QubitSpace k₂ →ₗ[ℂ] QubitSpace k₂) :
    Commute (liftLocalOp ι₁ L₁) (liftLocalOp ι₂ L₂) := by
  change liftLocalOp ι₁ L₁ ∘ₗ liftLocalOp ι₂ L₂ = liftLocalOp ι₂ L₂ ∘ₗ liftLocalOp ι₁ L₁
  ext ψ x
  simp only [LinearMap.comp_apply, liftLocalOp_apply,
    patchBits_comp_emb_of_disjoint hdisj, patchBits_comp_emb_of_disjoint hdisj.symm]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [patchBits_comm_of_disjoint hdisj]
  ring

/-- Lifting `diagBasisOp f` along `ι` composes `f` with restriction along `ι`. -/
theorem liftLocalOp_diagBasisOp {n k : ℕ} (ι : Fin k ↪ Fin n) (f : (Fin k → Bool) → ℝ) :
    liftLocalOp ι (diagBasisOp f) = diagBasisOp (fun x ↦ f (x ∘ ι)) := by
  ext ψ z
  conv_lhs => rw [← ket_sum_repr ψ]
  conv_rhs => rw [← ket_sum_repr ψ]
  simp only [map_sum, map_smul, liftLocalOp_ket, diagBasisOp_ket, inner_smul_right, inner_ket_ket,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, patchBits_self]

end LiftLocalOp

end PaperLib.QuantumInformation
