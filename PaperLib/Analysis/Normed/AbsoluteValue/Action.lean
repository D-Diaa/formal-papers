module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.NumberTheory.Ostrowski
public import TauCeti.Analysis.AbsoluteValue.Action
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

import Mathlib.Tactic.NormNum.IsSquare

/-!
# Algebra Automorphism Actions on Absolute Values, Isometric Lifts, and Conjugate Orbits

Building on `TauCeti.Analysis.AbsoluteValue.Action`, which defines the left action
`(σ • w) x = w (σ.symm x)` of `F ≃ₐ[R] F` on `AbsoluteValue F S` together with
`AbsoluteValue.under_smul` and `AbsoluteValue.liesOver_smul_iff`, this module develops the
normed-algebra lifts, completion isometries, structural orbit invariants, conjugacy equivalence
relation, stabilizer characterizations, and concrete stabilizer and separation witnesses for
automorphism actions on absolute values:

1. **Normed-algebra and completion lifts**: `PaperLib.WithAbs.algEquivSmul` lifts each
   `σ : F ≃ₐ[R] F` to an `R`-algebra isomorphism `WithAbs w ≃ₐ[R] WithAbs (σ • w)` that is
   norm-preserving and isometric when `F` is a ring and `S = ℝ`
   (`PaperLib.WithAbs.norm_algEquivSmul`, `PaperLib.WithAbs.isometry_algEquivSmul`). Over a field
   `F`, uniform functoriality induces an isometric ring isomorphism
   `PaperLib.AbsoluteValue.Completion.ringEquivSmul` and bundled isometry equivalence
   `PaperLib.AbsoluteValue.Completion.isometryEquivSmul` between `w.Completion` and
   `(σ • w).Completion`.
2. **Base invariance, orbit invariants, and conjugacy**: `PaperLib.AbsoluteValue.IsConjugate`
   packages the orbit relation `∃ σ : F ≃ₐ[R] F, σ • v = w` as an equivalence relation
   (`PaperLib.AbsoluteValue.equivalence_isConjugate`). Automorphism actions fix values on
   `algebraMap R F` without faithfulness assumptions
   (`PaperLib.AbsoluteValue.smul_apply_algebraMap`), preserve `AbsoluteValue.IsNontrivial`,
   `AbsoluteValue.trivial`, `IsNonarchimedean`, `AbsoluteValue.IsEquiv`, and
   `AbsoluteValue.nonarchRpow`, characterize stabilizers pointwise
   (`PaperLib.AbsoluteValue.smul_eq_self_iff`, `PaperLib.AbsoluteValue.mem_stabilizer_iff`), and
   have finite orbits when `F ≃ₐ[R] F` is finite (`PaperLib.AbsoluteValue.finite_orbit`).
3. **Stabilizer and Galois separation witnesses**: Complex conjugation `Complex.conjAe` is a
   non-identity `ℝ`-automorphism fixing `NormedField.toAbsoluteValue ℂ`
   (`PaperLib.Complex.conjAe_ne_one`, `PaperLib.AbsoluteValue.smul_conjAe_toAbsoluteValue`),
   whereas on the quadratic field `QuadraticAlgebra ℚ 2 0` the Galois involution
   `QuadraticAlgebra.starAlgEquiv` swaps two archimedean nontrivial absolute values lying over
   `Rat.AbsoluteValue.real` that are neither equal nor equivalent
   (`PaperLib.QuadraticAlgebra.ratSqrtTwoPosAbs`, `PaperLib.QuadraticAlgebra.ratSqrtTwoNegAbs`,
   `PaperLib.AbsoluteValue.exists_field_aut_smul_ne_and_not_isEquiv`).

## Main declarations

* `PaperLib.WithAbs.algEquivSmul`, `PaperLib.WithAbs.norm_algEquivSmul`,
  `PaperLib.WithAbs.isometry_algEquivSmul`: equivariant `R`-algebra isomorphism
  `WithAbs w ≃ₐ[R] WithAbs (σ • w)` and its norm/isometry laws.
* `PaperLib.AbsoluteValue.Completion.ringEquivSmul`,
  `PaperLib.AbsoluteValue.Completion.isometryEquivSmul`,
  `PaperLib.AbsoluteValue.Completion.isometry_ringEquivSmul`: isometric ring and metric
  equivalences between `w.Completion` and `(σ • w).Completion`.
* `PaperLib.AbsoluteValue.IsConjugate`, `PaperLib.AbsoluteValue.equivalence_isConjugate`,
  `PaperLib.AbsoluteValue.isConjugate_iff_mem_orbit`: `R`-conjugacy of absolute values and its
  equivalence and orbit characterizations.
* `PaperLib.AbsoluteValue.smul_apply_algebraMap`,
  `PaperLib.AbsoluteValue.isNontrivial_smul_iff`, `PaperLib.AbsoluteValue.smul_trivial`,
  `PaperLib.AbsoluteValue.isNonarchimedean_smul_iff`,
  `PaperLib.AbsoluteValue.isEquiv_smul_smul_iff`, `PaperLib.AbsoluteValue.isEquiv_smul_left_iff`,
  `PaperLib.AbsoluteValue.smul_nonarchRpow`, `PaperLib.AbsoluteValue.smul_eq_self_iff`,
  `PaperLib.AbsoluteValue.mem_stabilizer_iff`, `PaperLib.AbsoluteValue.finite_orbit`: structural
  invariance, stabilizer, and finiteness laws.
* `PaperLib.Complex.conjAe_ne_one`, `PaperLib.AbsoluteValue.smul_conjAe_toAbsoluteValue`,
  `PaperLib.AbsoluteValue.conjAe_ne_one_and_smul_toAbsoluteValue`: complex conjugation stabilizer
  witness.
* `PaperLib.QuadraticAlgebra.ratSqrtTwoPosAbs`, `PaperLib.QuadraticAlgebra.ratSqrtTwoNegAbs`,
  `PaperLib.AbsoluteValue.exists_field_aut_smul_ne_and_not_isEquiv`,
  `PaperLib.AbsoluteValue.not_isConjugate_real_padic`: Galois permutation of inequivalent
  archimedean places on `QuadraticAlgebra ℚ 2 0` and non-conjugacy witness on `ℚ`.

## References

* J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts, Vol. 3,
  Cambridge University Press, Cambridge, 1986.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, Vol. 322,
  Springer-Verlag, Berlin, 1999.
-/

public section

namespace PaperLib

namespace WithAbs

section Semiring

variable {R F S : Type*} [CommSemiring R] [Semiring F] [Algebra R F] [Semiring S] [PartialOrder S]

/-- For an `R`-algebra automorphism `σ : F ≃ₐ[R] F` and an absolute value `w : AbsoluteValue F S`,
the `R`-algebra isomorphism `WithAbs w ≃ₐ[R] WithAbs (σ • w)` sending `x` to
`toAbs (σ • w) (σ x.ofAbs)`. -/
def algEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    WithAbs w ≃ₐ[R] WithAbs (σ • w) :=
  (_root_.WithAbs.algEquiv R w).trans (σ.trans (_root_.WithAbs.algEquiv R (σ • w)).symm)

/-- Explicit decomposition of `WithAbs.algEquivSmul` via `WithAbs.algEquiv`. -/
theorem algEquivSmul_def (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    algEquivSmul σ w =
      (_root_.WithAbs.algEquiv R w).trans (σ.trans (_root_.WithAbs.algEquiv R (σ • w)).symm) := by
  rfl

/-- Evaluation of `WithAbs.algEquivSmul σ w` on `x : WithAbs w`. -/
@[simp, grind =]
theorem algEquivSmul_apply (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) (x : WithAbs w) :
    algEquivSmul σ w x = _root_.WithAbs.toAbs (σ • w) (σ x.ofAbs) := by
  rfl

/-- Evaluation of `(WithAbs.algEquivSmul σ w).symm` on `y : WithAbs (σ • w)`. -/
@[simp, grind =]
theorem algEquivSmul_symm_apply (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) (y : WithAbs (σ • w)) :
    (algEquivSmul σ w).symm y = _root_.WithAbs.toAbs w (σ.symm y.ofAbs) := by
  rfl

/-- The identity automorphism induces `AlgEquiv.refl` on `WithAbs w`. -/
@[simp]
theorem algEquivSmul_one (w : AbsoluteValue F S) :
    algEquivSmul (1 : F ≃ₐ[R] F) w = AlgEquiv.refl := by
  ext x
  rfl

/-- Compatibility of `WithAbs.algEquivSmul` with composition in `F ≃ₐ[R] F`. -/
theorem algEquivSmul_mul (σ τ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    algEquivSmul (σ * τ) w = (algEquivSmul τ w).trans (algEquivSmul σ (τ • w)) := by
  ext x
  rfl

end Semiring

section Ring

variable {R F : Type*} [CommSemiring R] [Ring F] [Algebra R F]

/-- `WithAbs.algEquivSmul σ w` preserves norms for any real-valued absolute value `w` on a ring
`F`. -/
@[grind =]
theorem norm_algEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (x : WithAbs w) :
    ‖algEquivSmul σ w x‖ = ‖x‖ := by
  rw [_root_.WithAbs.norm_eq_apply_ofAbs, _root_.WithAbs.norm_eq_apply_ofAbs, algEquivSmul_apply,
    _root_.WithAbs.ofAbs_toAbs, _root_.AbsoluteValue.smul_apply, AlgEquiv.symm_apply_apply]

/-- `(WithAbs.algEquivSmul σ w).symm` preserves norms for any real-valued absolute value `w` on a
ring `F`. -/
@[grind =]
theorem norm_algEquivSmul_symm (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (y : WithAbs (σ • w)) :
    ‖(algEquivSmul σ w).symm y‖ = ‖y‖ := by
  rw [_root_.WithAbs.norm_eq_apply_ofAbs, _root_.WithAbs.norm_eq_apply_ofAbs,
    algEquivSmul_symm_apply, _root_.WithAbs.ofAbs_toAbs, _root_.AbsoluteValue.smul_apply]

/-- For a real-valued absolute value `w` on a ring `F`, `WithAbs.algEquivSmul σ w` is an
isometry. -/
theorem isometry_algEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    Isometry (algEquivSmul σ w) :=
  (AddMonoidHomClass.isometry_iff_norm (algEquivSmul σ w)).mpr (norm_algEquivSmul σ w)

/-- For a real-valued absolute value `w` on a ring `F`, `(WithAbs.algEquivSmul σ w).symm` is an
isometry. -/
theorem isometry_algEquivSmul_symm (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    Isometry (algEquivSmul σ w).symm :=
  (AddMonoidHomClass.isometry_iff_norm (algEquivSmul σ w).symm).mpr (norm_algEquivSmul_symm σ w)

end Ring

end WithAbs

namespace AbsoluteValue.Completion

variable {R F : Type*} [CommSemiring R] [Field F] [Algebra R F]

/-- The isometric ring isomorphism `w.Completion ≃+* (σ • w).Completion` induced on Cauchy
completions by an `R`-algebra automorphism `σ : F ≃ₐ[R] F`. -/
noncomputable def ringEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    w.Completion ≃+* (σ • w).Completion :=
  (_root_.AbsoluteValue.Completion.equiv w).trans <|
    (UniformSpace.Completion.mapRingEquiv (WithAbs.algEquivSmul σ w).toRingEquiv
      (WithAbs.isometry_algEquivSmul σ w).continuous
      (WithAbs.isometry_algEquivSmul_symm σ w).continuous).trans
      (_root_.AbsoluteValue.Completion.equiv (σ • w)).symm

/-- Explicit characterization of `AbsoluteValue.Completion.ringEquivSmul` via
`UniformSpace.Completion.mapRingEquiv`. -/
theorem ringEquivSmul_def (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    ringEquivSmul σ w =
      (_root_.AbsoluteValue.Completion.equiv w).trans
        ((UniformSpace.Completion.mapRingEquiv (WithAbs.algEquivSmul σ w).toRingEquiv
          (WithAbs.isometry_algEquivSmul σ w).continuous
          (WithAbs.isometry_algEquivSmul_symm σ w).continuous).trans
          (_root_.AbsoluteValue.Completion.equiv (σ • w)).symm) := by
  rfl

/-- `AbsoluteValue.Completion.ringEquivSmul σ w` preserves norms on `w.Completion`. -/
@[simp]
theorem norm_ringEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (x : w.Completion) :
    ‖ringEquivSmul σ w x‖ = ‖x‖ := by
  have hf_iso : Isometry (WithAbs.algEquivSmul σ w).toRingEquiv.toRingHom :=
    WithAbs.isometry_algEquivSmul σ w
  rw [ringEquivSmul_def, RingEquiv.trans_apply, RingEquiv.trans_apply,
    _root_.AbsoluteValue.Completion.equiv_apply, _root_.AbsoluteValue.Completion.equiv_symm_apply,
    _root_.AbsoluteValue.Completion.norm_ofCompletion]
  change ‖UniformSpace.Completion.mapRingHom (WithAbs.algEquivSmul σ w).toRingEquiv.toRingHom
    hf_iso.continuous x.toCompletion‖ = ‖x‖
  rw [(AddMonoidHomClass.isometry_iff_norm _).mp
    (UniformSpace.Completion.isometry_mapRingHom hf_iso),
    _root_.AbsoluteValue.Completion.norm_toCompletion]

/-- `(AbsoluteValue.Completion.ringEquivSmul σ w).symm` preserves norms on `(σ • w).Completion`. -/
@[simp]
theorem norm_ringEquivSmul_symm (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ)
    (y : (σ • w).Completion) :
    ‖(ringEquivSmul σ w).symm y‖ = ‖y‖ := by
  have hfs_iso : Isometry (WithAbs.algEquivSmul σ w).toRingEquiv.symm.toRingHom :=
    WithAbs.isometry_algEquivSmul_symm σ w
  rw [ringEquivSmul_def, RingEquiv.symm_trans_apply, RingEquiv.symm_trans_apply,
    RingEquiv.symm_symm, _root_.AbsoluteValue.Completion.equiv_apply,
    _root_.AbsoluteValue.Completion.equiv_symm_apply,
    _root_.AbsoluteValue.Completion.norm_ofCompletion]
  change ‖UniformSpace.Completion.mapRingHom (WithAbs.algEquivSmul σ w).toRingEquiv.symm.toRingHom
    hfs_iso.continuous y.toCompletion‖ = ‖y‖
  rw [(AddMonoidHomClass.isometry_iff_norm _).mp
    (UniformSpace.Completion.isometry_mapRingHom hfs_iso),
    _root_.AbsoluteValue.Completion.norm_toCompletion]

/-- The completion ring equivalence `AbsoluteValue.Completion.ringEquivSmul σ w` is an isometry. -/
theorem isometry_ringEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    Isometry (ringEquivSmul σ w) :=
  (AddMonoidHomClass.isometry_iff_norm (ringEquivSmul σ w)).mpr (norm_ringEquivSmul σ w)

/-- The inverse completion ring equivalence `(AbsoluteValue.Completion.ringEquivSmul σ w).symm` is
an isometry. -/
theorem isometry_ringEquivSmul_symm (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    Isometry (ringEquivSmul σ w).symm :=
  (AddMonoidHomClass.isometry_iff_norm (ringEquivSmul σ w).symm).mpr (norm_ringEquivSmul_symm σ w)

/-- On elements coerced from `WithAbs w`, `AbsoluteValue.Completion.ringEquivSmul σ w` agrees with
`WithAbs.algEquivSmul σ w`. -/
@[simp, grind =]
theorem ringEquivSmul_coe (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (x : WithAbs w) :
    ringEquivSmul σ w (x : w.Completion) = (WithAbs.algEquivSmul σ w x : (σ • w).Completion) := by
  have hf_iso : Isometry (WithAbs.algEquivSmul σ w).toRingEquiv.toRingHom :=
    WithAbs.isometry_algEquivSmul σ w
  apply _root_.AbsoluteValue.Completion.toCompletion_injective (σ • w)
  rw [ringEquivSmul_def, RingEquiv.trans_apply, RingEquiv.trans_apply,
    _root_.AbsoluteValue.Completion.equiv_apply, _root_.AbsoluteValue.Completion.equiv_symm_apply,
    _root_.AbsoluteValue.Completion.toCompletion_ofCompletion,
    _root_.AbsoluteValue.Completion.toCompletion_coe,
    _root_.AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.mapRingHom_coe hf_iso.continuous x

/-- On elements coerced from `WithAbs (σ • w)`, `(AbsoluteValue.Completion.ringEquivSmul σ w).symm`
agrees with `(WithAbs.algEquivSmul σ w).symm`. -/
@[simp, grind =]
theorem ringEquivSmul_symm_coe (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (y : WithAbs (σ • w)) :
    (ringEquivSmul σ w).symm (y : (σ • w).Completion) =
      ((WithAbs.algEquivSmul σ w).symm y : w.Completion) := by
  have hfs_iso : Isometry (WithAbs.algEquivSmul σ w).toRingEquiv.symm.toRingHom :=
    WithAbs.isometry_algEquivSmul_symm σ w
  apply _root_.AbsoluteValue.Completion.toCompletion_injective w
  rw [ringEquivSmul_def, RingEquiv.symm_trans_apply, RingEquiv.symm_trans_apply,
    RingEquiv.symm_symm, _root_.AbsoluteValue.Completion.equiv_apply,
    _root_.AbsoluteValue.Completion.equiv_symm_apply,
    _root_.AbsoluteValue.Completion.toCompletion_ofCompletion,
    _root_.AbsoluteValue.Completion.toCompletion_coe,
    _root_.AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.mapRingHom_coe hfs_iso.continuous y

/-- The identity automorphism induces `RingEquiv.refl w.Completion` on completions. -/
@[simp]
theorem ringEquivSmul_one (w : AbsoluteValue F ℝ) :
    ringEquivSmul (1 : F ≃ₐ[R] F) w = RingEquiv.refl w.Completion := by
  apply DFunLike.ext'
  refine _root_.AbsoluteValue.Completion.ext
    (isometry_ringEquivSmul (1 : F ≃ₐ[R] F) w).continuous continuous_id fun x ↦ ?_
  rw [ringEquivSmul_coe]
  rfl

/-- Compatibility of `AbsoluteValue.Completion.ringEquivSmul` with automorphism multiplication. -/
theorem ringEquivSmul_mul (σ τ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    ringEquivSmul (σ * τ) w = (ringEquivSmul τ w).trans (ringEquivSmul σ (τ • w)) := by
  apply DFunLike.ext'
  refine _root_.AbsoluteValue.Completion.ext (isometry_ringEquivSmul (σ * τ) w).continuous
    ((isometry_ringEquivSmul σ (τ • w)).continuous.comp (isometry_ringEquivSmul τ w).continuous)
    fun x ↦ ?_
  change ringEquivSmul (σ * τ) w x = ringEquivSmul σ (τ • w) (ringEquivSmul τ w x)
  rw [ringEquivSmul_coe, ringEquivSmul_coe, ringEquivSmul_coe]
  rfl

/-- The bundled isometry equivalence `w.Completion ≃ᵢ (σ • w).Completion` induced by an
`R`-algebra automorphism `σ : F ≃ₐ[R] F`. -/
noncomputable def isometryEquivSmul (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    w.Completion ≃ᵢ (σ • w).Completion where
  toEquiv := ringEquivSmul σ w
  isometry_toFun := isometry_ringEquivSmul σ w

/-- Explicit characterization of `AbsoluteValue.Completion.isometryEquivSmul`. -/
theorem isometryEquivSmul_def (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    (isometryEquivSmul σ w).toEquiv = (ringEquivSmul σ w).toEquiv := by
  rfl

/-- Evaluation of `AbsoluteValue.Completion.isometryEquivSmul σ w` agrees with
`AbsoluteValue.Completion.ringEquivSmul σ w`. -/
@[simp, grind =]
theorem isometryEquivSmul_apply (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (x : w.Completion) :
    isometryEquivSmul σ w x = ringEquivSmul σ w x := by
  rfl

/-- Evaluation of `(AbsoluteValue.Completion.isometryEquivSmul σ w).symm` agrees with
`(AbsoluteValue.Completion.ringEquivSmul σ w).symm`. -/
@[simp, grind =]
theorem isometryEquivSmul_symm_apply (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ)
    (y : (σ • w).Completion) :
    (isometryEquivSmul σ w).symm y = (ringEquivSmul σ w).symm y := by
  rfl

/-- The identity automorphism induces `IsometryEquiv.refl w.Completion` on completions. -/
@[simp]
theorem isometryEquivSmul_one (w : AbsoluteValue F ℝ) :
    isometryEquivSmul (1 : F ≃ₐ[R] F) w = IsometryEquiv.refl w.Completion := by
  ext x
  change ringEquivSmul (1 : F ≃ₐ[R] F) w x = x
  rw [ringEquivSmul_one]
  rfl

/-- Compatibility of `AbsoluteValue.Completion.isometryEquivSmul` with automorphism
multiplication. -/
theorem isometryEquivSmul_mul (σ τ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) :
    isometryEquivSmul (σ * τ) w =
      (isometryEquivSmul τ w).trans (isometryEquivSmul σ (τ • w)) := by
  ext x
  change ringEquivSmul (σ * τ) w x = ringEquivSmul σ (τ • w) (ringEquivSmul τ w x)
  rw [ringEquivSmul_mul]
  rfl

end AbsoluteValue.Completion

namespace AbsoluteValue

/-- Two `S`-valued absolute values `v` and `w` on an `R`-algebra `F` are `R`-conjugate if there
exists an `R`-algebra automorphism `σ : F ≃ₐ[R] F` sending `v` to `w` (`σ • v = w`). -/
def IsConjugate (R : Type*) [CommSemiring R] {F S : Type*} [Semiring F] [Algebra R F]
    [Semiring S] [PartialOrder S] (v w : AbsoluteValue F S) : Prop :=
  ∃ σ : F ≃ₐ[R] F, σ • v = w

section ConjugacyAndInvariants

variable {R F S : Type*} [CommSemiring R] [Semiring F] [Algebra R F] [Semiring S] [PartialOrder S]

/-- Explicit definition of `AbsoluteValue.IsConjugate`. -/
theorem isConjugate_def (v w : AbsoluteValue F S) :
    IsConjugate R v w = (∃ σ : F ≃ₐ[R] F, σ • v = w) := by
  rfl

/-- Characterization of `R`-conjugacy of absolute values: `v` and `w` are `R`-conjugate if and
only if there exists an `R`-algebra automorphism `σ : F ≃ₐ[R] F` with `σ • v = w`. -/
@[grind =]
theorem isConjugate_iff {v w : AbsoluteValue F S} :
    IsConjugate R v w ↔ ∃ σ : F ≃ₐ[R] F, σ • v = w :=
  Iff.rfl

/-- `v` and `w` are `R`-conjugate if and only if `w` belongs to the `(F ≃ₐ[R] F)`-orbit of `v`. -/
theorem isConjugate_iff_mem_orbit {v w : AbsoluteValue F S} :
    IsConjugate R v w ↔ w ∈ MulAction.orbit (F ≃ₐ[R] F) v :=
  MulAction.mem_orbit_iff.symm

/-- `R`-conjugacy of absolute values is reflexive. -/
@[refl]
theorem IsConjugate.refl (v : AbsoluteValue F S) : IsConjugate R v v :=
  ⟨1, one_smul _ v⟩

/-- `R`-conjugacy of absolute values is symmetric. -/
@[symm]
theorem IsConjugate.symm {v w : AbsoluteValue F S} (h : IsConjugate R v w) :
    IsConjugate R w v := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ⁻¹, inv_smul_smul σ v⟩

/-- `R`-conjugacy of absolute values is transitive. -/
@[trans]
theorem IsConjugate.trans {u v w : AbsoluteValue F S} (h₁ : IsConjugate R u v)
    (h₂ : IsConjugate R v w) : IsConjugate R u w := by
  obtain ⟨σ, rfl⟩ := h₁
  obtain ⟨τ, rfl⟩ := h₂
  exact ⟨τ * σ, mul_smul τ σ u⟩

variable (R F S) in
/-- `R`-conjugacy is an equivalence relation on `AbsoluteValue F S`. -/
theorem equivalence_isConjugate : Equivalence (IsConjugate R (F := F) (S := S)) :=
  ⟨IsConjugate.refl, IsConjugate.symm, IsConjugate.trans⟩

/-- Every `R`-algebra automorphism fixes the values of an absolute value on `algebraMap R F`,
without requiring injectivity of `algebraMap R F`. -/
theorem smul_apply_algebraMap (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) (r : R) :
    (σ • w) (algebraMap R F r) = w (algebraMap R F r) := by
  simp

/-- `R`-conjugate absolute values have identical restrictions to a faithful base `R`. -/
theorem IsConjugate.under_eq [FaithfulSMul R F] {v w : AbsoluteValue F S}
    (h : IsConjugate R v w) : v.under R = w.under R := by
  obtain ⟨σ, rfl⟩ := h
  exact (_root_.AbsoluteValue.under_smul σ v).symm

/-- `R`-conjugate absolute values lie over the same absolute values on a faithful base `R`. -/
theorem IsConjugate.liesOver_iff [FaithfulSMul R F] {v w : AbsoluteValue F S}
    (h : IsConjugate R v w) {u : AbsoluteValue R S} : v.LiesOver u ↔ w.LiesOver u := by
  obtain ⟨σ, rfl⟩ := h
  exact _root_.AbsoluteValue.liesOver_smul_iff.symm

/-- Automorphism action preserves nontriviality of absolute values: `σ • w` is nontrivial if and
only if `w` is nontrivial. -/
theorem isNontrivial_smul_iff (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    (σ • w).IsNontrivial ↔ w.IsNontrivial :=
  ⟨fun ⟨x, hx0, hx1⟩ ↦ ⟨σ.symm x, by simpa using hx0, hx1⟩,
    fun ⟨y, hy0, hy1⟩ ↦ ⟨σ y, by simpa using hy0, by simpa using hy1⟩⟩

/-- Automorphism action fixes the trivial absolute value on a semiring without zero divisors. -/
theorem smul_trivial [NoZeroDivisors F] [IsOrderedRing S] [Nontrivial S]
    [DecidablePred fun x : F ↦ x = 0] (σ : F ≃ₐ[R] F) :
    σ • (_root_.AbsoluteValue.trivial : AbsoluteValue F S) = _root_.AbsoluteValue.trivial := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [hx]

/-- `R`-conjugacy preserves nontriviality of absolute values. -/
theorem IsConjugate.isNontrivial_iff {v w : AbsoluteValue F S} (h : IsConjugate R v w) :
    v.IsNontrivial ↔ w.IsNontrivial := by
  obtain ⟨σ, rfl⟩ := h
  exact (isNontrivial_smul_iff σ v).symm

/-- Automorphism action preserves equivalence of absolute values: `σ • v` is equivalent to `σ • w`
if and only if `v` is equivalent to `w`. -/
theorem isEquiv_smul_smul_iff (σ : F ≃ₐ[R] F) (v w : AbsoluteValue F S) :
    (σ • v).IsEquiv (σ • w) ↔ v.IsEquiv w :=
  ⟨fun h x y ↦ by simpa using h (σ x) (σ y), fun h x y ↦ h (σ.symm x) (σ.symm y)⟩

/-- `σ • v` is equivalent to `w` if and only if `v` is equivalent to `σ⁻¹ • w`. -/
theorem isEquiv_smul_left_iff (σ : F ≃ₐ[R] F) (v w : AbsoluteValue F S) :
    (σ • v).IsEquiv w ↔ v.IsEquiv (σ⁻¹ • w) := by
  rw [← isEquiv_smul_smul_iff σ⁻¹, inv_smul_smul]

/-- `v` is equivalent to `σ • w` if and only if `σ⁻¹ • v` is equivalent to `w`. -/
theorem isEquiv_smul_right_iff (σ : F ≃ₐ[R] F) (v w : AbsoluteValue F S) :
    v.IsEquiv (σ • w) ↔ (σ⁻¹ • v).IsEquiv w := by
  rw [← isEquiv_smul_smul_iff σ⁻¹, inv_smul_smul]

/-- An automorphism `σ : F ≃ₐ[R] F` fixes `w` (`σ • w = w`) if and only if `w (σ x) = w x` for
all `x : F`. -/
theorem smul_eq_self_iff {σ : F ≃ₐ[R] F} {w : AbsoluteValue F S} :
    σ • w = w ↔ ∀ x : F, w (σ x) = w x := by
  rw [_root_.AbsoluteValue.ext_iff]
  exact ⟨fun h x ↦ by simpa using (h (σ x)).symm, fun h y ↦ by simpa using (h (σ.symm y)).symm⟩

/-- An automorphism `σ : F ≃ₐ[R] F` stabilizes `w` if and only if `w (σ x) = w x` for all `x`. -/
theorem mem_stabilizer_iff (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    σ ∈ MulAction.stabilizer (F ≃ₐ[R] F) w ↔ ∀ x : F, w (σ x) = w x := by
  rw [MulAction.mem_stabilizer_iff, smul_eq_self_iff]

/-- When `F ≃ₐ[R] F` is finite, every automorphism orbit in `AbsoluteValue F S` is finite. -/
theorem finite_orbit [Finite (F ≃ₐ[R] F)] (w : AbsoluteValue F S) :
    (MulAction.orbit (F ≃ₐ[R] F) w).Finite :=
  Set.finite_range _

end ConjugacyAndInvariants

section LinearOrder

variable {R F S : Type*} [CommSemiring R] [Semiring F] [Algebra R F] [Semiring S] [LinearOrder S]

/-- Automorphism action preserves the nonarchimedean property: `σ • w` is nonarchimedean if and
only if `w` is nonarchimedean. -/
theorem isNonarchimedean_smul_iff (σ : F ≃ₐ[R] F) (w : AbsoluteValue F S) :
    IsNonarchimedean (σ • w) ↔ IsNonarchimedean w :=
  ⟨fun h x y ↦ by simpa [← map_add] using h (σ x) (σ y),
    fun h x y ↦ by
      simpa only [_root_.AbsoluteValue.smul_apply, map_add] using h (σ.symm x) (σ.symm y)⟩

/-- `R`-conjugacy preserves the nonarchimedean property. -/
theorem IsConjugate.isNonarchimedean_iff {v w : AbsoluteValue F S} (h : IsConjugate R v w) :
    IsNonarchimedean v ↔ IsNonarchimedean w := by
  obtain ⟨σ, rfl⟩ := h
  exact (isNonarchimedean_smul_iff σ v).symm

end LinearOrder

section NonarchRpow

variable {R F : Type*} [CommSemiring R] [Semiring F] [Algebra R F]

/-- Automorphism action commutes with positive real powers of nonarchimedean absolute values. -/
theorem smul_nonarchRpow (σ : F ≃ₐ[R] F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {t : ℝ} (ht : 0 < t) :
    σ • w.nonarchRpow hw ht = (σ • w).nonarchRpow ((isNonarchimedean_smul_iff σ w).mpr hw) ht := by
  ext x
  simp

end NonarchRpow

end AbsoluteValue

/-! ### Stabilizer and Galois Separation Witnesses -/

namespace Complex

/-- Complex conjugation `Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ` is distinct from the identity automorphism. -/
theorem conjAe_ne_one : _root_.Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
  intro h
  have hI : _root_.Complex.conjAe _root_.Complex.I = (1 : ℂ ≃ₐ[ℝ] ℂ) _root_.Complex.I :=
    congr($h _root_.Complex.I)
  simp [_root_.Complex.ext_iff] at hI
  norm_num at hI

end Complex

namespace AbsoluteValue

/-- Complex conjugation fixes the standard Euclidean absolute value `NormedField.toAbsoluteValue ℂ`
on `ℂ` over `ℝ`. -/
theorem smul_conjAe_toAbsoluteValue :
    _root_.Complex.conjAe • NormedField.toAbsoluteValue ℂ = NormedField.toAbsoluteValue ℂ := by
  ext z
  simp [_root_.Complex.conjAe]

/-- Complex conjugation is a non-identity `ℝ`-algebra automorphism stabilizing the Euclidean
absolute value on `ℂ`. -/
theorem conjAe_ne_one_and_smul_toAbsoluteValue :
    _root_.Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) ∧
      _root_.Complex.conjAe • NormedField.toAbsoluteValue ℂ = NormedField.toAbsoluteValue ℂ :=
  ⟨Complex.conjAe_ne_one, smul_conjAe_toAbsoluteValue⟩

/-- On `ℚ`, the real archimedean absolute value and any `p`-adic absolute value are not
`ℚ`-conjugate. -/
theorem not_isConjugate_real_padic (p : ℕ) [Fact p.Prime] :
    ¬ IsConjugate ℚ Rat.AbsoluteValue.real (Rat.AbsoluteValue.padic p) := by
  rintro ⟨σ, hσ⟩
  have h2 : (σ • Rat.AbsoluteValue.real) (2 : ℚ) = Rat.AbsoluteValue.padic p (2 : ℚ) :=
    congr($hσ 2)
  have hreal : (σ • Rat.AbsoluteValue.real) (2 : ℚ) = 2 := by
    simp
  have hle : Rat.AbsoluteValue.padic p (2 : ℚ) ≤ 1 := by
    simpa using Rat.AbsoluteValue.padic_le_one p 2
  linarith

end AbsoluteValue

namespace QuadraticAlgebra

/-- `(2 : ℚ)` is not a square in `ℚ`, equipping `QuadraticAlgebra ℚ 2 0` with its canonical `Field`
structure. -/
scoped instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by norm_num⟩

/-- The positive real embedding `QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ` sending `a + b ω` to
`a + b √2`. -/
noncomputable def ratSqrtTwoPosAlgHom : QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ :=
  _root_.QuadraticAlgebra.lift
    ⟨Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩

/-- Explicit definition of `QuadraticAlgebra.ratSqrtTwoPosAlgHom` via `QuadraticAlgebra.lift`. -/
theorem ratSqrtTwoPosAlgHom_def :
    ratSqrtTwoPosAlgHom =
      _root_.QuadraticAlgebra.lift
        ⟨Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩ := by
  rfl

/-- Evaluation of `QuadraticAlgebra.ratSqrtTwoPosAlgHom` in coordinates. -/
@[simp, grind =]
theorem ratSqrtTwoPosAlgHom_apply (z : QuadraticAlgebra ℚ 2 0) :
    ratSqrtTwoPosAlgHom z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [ratSqrtTwoPosAlgHom_def, Algebra.smul_def]

/-- The negative real embedding `QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ` sending `a + b ω` to
`a - b √2`. -/
noncomputable def ratSqrtTwoNegAlgHom : QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ :=
  _root_.QuadraticAlgebra.lift
    ⟨-Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩

/-- Explicit definition of `QuadraticAlgebra.ratSqrtTwoNegAlgHom` via `QuadraticAlgebra.lift`. -/
theorem ratSqrtTwoNegAlgHom_def :
    ratSqrtTwoNegAlgHom =
      _root_.QuadraticAlgebra.lift
        ⟨-Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩ := by
  rfl

/-- Evaluation of `QuadraticAlgebra.ratSqrtTwoNegAlgHom` in coordinates. -/
@[simp, grind =]
theorem ratSqrtTwoNegAlgHom_apply (z : QuadraticAlgebra ℚ 2 0) :
    ratSqrtTwoNegAlgHom z = (z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2 := by
  simp [ratSqrtTwoNegAlgHom_def, Algebra.smul_def, sub_eq_add_neg]

/-- The archimedean absolute value `z ↦ |z.re + z.im √2|` on `QuadraticAlgebra ℚ 2 0`. -/
noncomputable def ratSqrtTwoPosAbs : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ :=
  (_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp ratSqrtTwoPosAlgHom.toRingHom.injective

/-- Explicit definition of `QuadraticAlgebra.ratSqrtTwoPosAbs`. -/
theorem ratSqrtTwoPosAbs_def :
    ratSqrtTwoPosAbs =
      (_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp
        ratSqrtTwoPosAlgHom.toRingHom.injective := by
  rfl

/-- Evaluation of `QuadraticAlgebra.ratSqrtTwoPosAbs` in coordinates. -/
@[simp, grind =]
theorem ratSqrtTwoPosAbs_apply (z : QuadraticAlgebra ℚ 2 0) :
    ratSqrtTwoPosAbs z = |(z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2| := by
  simp [ratSqrtTwoPosAbs_def]

/-- The conjugate archimedean absolute value `z ↦ |z.re - z.im √2|` on
`QuadraticAlgebra ℚ 2 0`. -/
noncomputable def ratSqrtTwoNegAbs : AbsoluteValue (QuadraticAlgebra ℚ 2 0) ℝ :=
  (_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp ratSqrtTwoNegAlgHom.toRingHom.injective

/-- Explicit definition of `QuadraticAlgebra.ratSqrtTwoNegAbs`. -/
theorem ratSqrtTwoNegAbs_def :
    ratSqrtTwoNegAbs =
      (_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp
        ratSqrtTwoNegAlgHom.toRingHom.injective := by
  rfl

/-- Evaluation of `QuadraticAlgebra.ratSqrtTwoNegAbs` in coordinates. -/
@[simp, grind =]
theorem ratSqrtTwoNegAbs_apply (z : QuadraticAlgebra ℚ 2 0) :
    ratSqrtTwoNegAbs z = |(z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2| := by
  simp [ratSqrtTwoNegAbs_def]

/-- The Galois involution `QuadraticAlgebra.starAlgEquiv` sends `ratSqrtTwoPosAbs` to
`ratSqrtTwoNegAbs`. -/
@[simp]
theorem starAlgEquiv_smul_ratSqrtTwoPosAbs :
    (_root_.QuadraticAlgebra.starAlgEquiv :
      QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0) • ratSqrtTwoPosAbs =
      ratSqrtTwoNegAbs := by
  ext z
  simp [sub_eq_add_neg]

/-- `QuadraticAlgebra.ratSqrtTwoPosAbs` lies over `Rat.AbsoluteValue.real`. -/
instance instLiesOverRatSqrtTwoPosAbs : ratSqrtTwoPosAbs.LiesOver Rat.AbsoluteValue.real := by
  refine ⟨_root_.AbsoluteValue.ext fun q ↦ ?_⟩
  simp [_root_.AbsoluteValue.under_apply]

/-- `QuadraticAlgebra.ratSqrtTwoNegAbs` lies over `Rat.AbsoluteValue.real`. -/
instance instLiesOverRatSqrtTwoNegAbs : ratSqrtTwoNegAbs.LiesOver Rat.AbsoluteValue.real := by
  rw [← starAlgEquiv_smul_ratSqrtTwoPosAbs]
  infer_instance

/-- `QuadraticAlgebra.ratSqrtTwoPosAbs` is nontrivial. -/
theorem isNontrivial_ratSqrtTwoPosAbs : ratSqrtTwoPosAbs.IsNontrivial :=
  ⟨2, two_ne_zero, by
    norm_num [ratSqrtTwoPosAbs_apply, _root_.QuadraticAlgebra.re_ofNat,
      _root_.QuadraticAlgebra.im_ofNat]⟩

/-- `QuadraticAlgebra.ratSqrtTwoNegAbs` is nontrivial. -/
theorem isNontrivial_ratSqrtTwoNegAbs : ratSqrtTwoNegAbs.IsNontrivial := by
  rw [← starAlgEquiv_smul_ratSqrtTwoPosAbs, AbsoluteValue.isNontrivial_smul_iff]
  exact isNontrivial_ratSqrtTwoPosAbs

/-- `QuadraticAlgebra.ratSqrtTwoPosAbs` is archimedean (`¬ IsNonarchimedean`). -/
theorem not_isNonarchimedean_ratSqrtTwoPosAbs : ¬ IsNonarchimedean ratSqrtTwoPosAbs := by
  intro h
  have h11 := h 1 1
  norm_num [ratSqrtTwoPosAbs_apply, _root_.QuadraticAlgebra.re_ofNat,
    _root_.QuadraticAlgebra.im_ofNat] at h11

/-- `QuadraticAlgebra.ratSqrtTwoNegAbs` is archimedean (`¬ IsNonarchimedean`). -/
theorem not_isNonarchimedean_ratSqrtTwoNegAbs : ¬ IsNonarchimedean ratSqrtTwoNegAbs := by
  rw [← starAlgEquiv_smul_ratSqrtTwoPosAbs, AbsoluteValue.isNonarchimedean_smul_iff]
  exact not_isNonarchimedean_ratSqrtTwoPosAbs

/-- The two real places `ratSqrtTwoPosAbs` and `ratSqrtTwoNegAbs` on `QuadraticAlgebra ℚ 2 0` are
not equivalent. -/
theorem not_isEquiv_ratSqrtTwoPosAbs_ratSqrtTwoNegAbs :
    ¬ ratSqrtTwoPosAbs.IsEquiv ratSqrtTwoNegAbs := by
  intro h
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt_lt_two : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hpos : 1 < ratSqrtTwoPosAbs ⟨1, 1⟩ := by
    rw [ratSqrtTwoPosAbs_apply]
    simp only [Rat.cast_one, one_mul]
    rw [abs_of_pos (by linarith)]
    linarith
  have hneg : ratSqrtTwoNegAbs ⟨1, 1⟩ < 1 := by
    rw [ratSqrtTwoNegAbs_apply]
    simp only [Rat.cast_one, one_mul]
    rw [abs_lt]
    constructor <;> linarith
  exact hneg.not_gt (h.one_lt_iff.mp hpos)

/-- The two real places `ratSqrtTwoPosAbs` and `ratSqrtTwoNegAbs` on `QuadraticAlgebra ℚ 2 0` are
distinct. -/
theorem ratSqrtTwoPosAbs_ne_ratSqrtTwoNegAbs : ratSqrtTwoPosAbs ≠ ratSqrtTwoNegAbs := by
  rintro h
  exact not_isEquiv_ratSqrtTwoPosAbs_ratSqrtTwoNegAbs (h ▸ _root_.AbsoluteValue.IsEquiv.rfl)

end QuadraticAlgebra

namespace AbsoluteValue

section QuadraticWitness

open scoped _root_.PaperLib.QuadraticAlgebra

/-- There exists a field extension `F` of `ℚ` equipped with a `ℚ`-algebra automorphism `σ` and two
nontrivial archimedean absolute values `v₊, v₋` lying over `Rat.AbsoluteValue.real` such that
`σ • v₊ = v₋`, `v₊ ≠ v₋`, and `¬ v₊.IsEquiv v₋`. -/
theorem exists_field_aut_smul_ne_and_not_isEquiv :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ F) (_ : FaithfulSMul ℚ F)
      (σ : F ≃ₐ[ℚ] F) (vPos vNeg : AbsoluteValue F ℝ),
      vPos.IsNontrivial ∧ vNeg.IsNontrivial ∧
      ¬ IsNonarchimedean vPos ∧ ¬ IsNonarchimedean vNeg ∧
      vPos.LiesOver Rat.AbsoluteValue.real ∧ vNeg.LiesOver Rat.AbsoluteValue.real ∧
      σ • vPos = vNeg ∧ vPos ≠ vNeg ∧ ¬ vPos.IsEquiv vNeg :=
  ⟨QuadraticAlgebra ℚ 2 0, inferInstance, inferInstance, inferInstance,
    _root_.QuadraticAlgebra.starAlgEquiv, QuadraticAlgebra.ratSqrtTwoPosAbs,
    QuadraticAlgebra.ratSqrtTwoNegAbs,
    QuadraticAlgebra.isNontrivial_ratSqrtTwoPosAbs,
    QuadraticAlgebra.isNontrivial_ratSqrtTwoNegAbs,
    QuadraticAlgebra.not_isNonarchimedean_ratSqrtTwoPosAbs,
    QuadraticAlgebra.not_isNonarchimedean_ratSqrtTwoNegAbs,
    inferInstance, inferInstance,
    QuadraticAlgebra.starAlgEquiv_smul_ratSqrtTwoPosAbs,
    QuadraticAlgebra.ratSqrtTwoPosAbs_ne_ratSqrtTwoNegAbs,
    QuadraticAlgebra.not_isEquiv_ratSqrtTwoPosAbs_ratSqrtTwoNegAbs⟩

end QuadraticWitness

end AbsoluteValue

end PaperLib
