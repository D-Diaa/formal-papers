module

public import PaperLib.RingTheory.Derivation.PartialDerivation.JacobianGroupoid
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import PaperLib.FieldTheory.DifferentialGalois.System
import PaperLib.RingTheory.Derivation.Ideal

/-!
# Moving Frames, Canonical Representatives, and Transcendence Degree for the Jacobian Groupoid

This module develops abstract moving-frame theory for algebraic anti-representations of the product
groupoid `GL(κ, F) × GL^∂(ι, F)` over commuting partial derivation systems
`d : ι → Derivation R F F`.

## Main definitions

* **Groupoid anti-representations and equivalence**: `PaperLib.Derivation.IsGroupoidAntiRep`,
  `PaperLib.Derivation.IsGroupoidEquiv`.
* **Moving frames and canonical representatives**: `PaperLib.Derivation.IsMovingFrameOn`,
  `PaperLib.Derivation.canonicalDeriv`, `PaperLib.Derivation.canonicalRep`.
* **Constant tuples and invariants**: `PaperLib.Derivation.IsConstantTuple`,
  `PaperLib.Derivation.IsGroupoidInvariant`, `PaperLib.Derivation.IsRelativeGroupoidInvariant`.

## Main results

* **Equivalence relation and canonical classification**:
  `PaperLib.Derivation.isGroupoidEquiv_refl`, `PaperLib.Derivation.IsGroupoidEquiv.symm`,
  `PaperLib.Derivation.IsGroupoidEquiv.trans`,
  `PaperLib.Derivation.stabilizer_eq_one_of_isMovingFrameOn`,
  `PaperLib.Derivation.canonicalDeriv_tau_eq`, `PaperLib.Derivation.canonicalRep_tau_eq`,
  `PaperLib.Derivation.isGroupoidEquiv_iff_canonicalRep_eq`.
* **Constant-tuple reducibility**:
  `PaperLib.Derivation.isGroupoidEquiv_const_iff_canonicalRep_const`.
* **Replacement principle, reconstruction, orbit surjectivity, and transcendence degree**:
  `PaperLib.Derivation.canonicalRep_isGroupoidInvariant`,
  `PaperLib.Derivation.isGroupoidInvariant_eq_canonicalRep`,
  `PaperLib.Derivation.isCommutingSystem_canonicalDeriv`,
  `PaperLib.Derivation.isGroupoidInvariant_canonicalDeriv`,
  `PaperLib.Derivation.deriv_eq_mul_canonicalDeriv`,
  `PaperLib.Derivation.eq_tau_inv_canonicalRep`,
  `PaperLib.Derivation.exists_equivariant_frame_eq`,
  `PaperLib.Derivation.vanishing_on_coordJacobianMatrix_of_orbit_vanishing`,
  `PaperLib.Derivation.vanishing_on_coordJacobian_of_orbit_vanishing`,
  `PaperLib.Derivation.mvPolynomial_eq_zero_of_orbit_vanishing`,
  `PaperLib.Derivation.trdeg_adjoin_add_eq`, `PaperLib.Derivation.trdeg_adjoin_eq`,
  `PaperLib.Derivation.trdeg_invariant_add_eq`, `PaperLib.Derivation.trdeg_invariant_eq`.

## References

- M. Fels and P. J. Olver, *Moving Coframes: I. A Practical Algorithm*,
  Acta Applicandae Mathematica (1998), doi:10.1023/a:1005878210297.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Applicandae Mathematica (1999), doi:10.1023/a:1006195823000.
- M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Grundlehren der mathematischen Wissenschaften, Springer Berlin Heidelberg, 2003,
  doi:10.1007/978-3-642-55750-7.
-/

public section

open scoped Matrix

namespace PaperLib.Derivation

/-! ### Groupoid anti-representations and equivalence -/

section GroupoidAction

variable {R F ι κ X : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A fibered action `τ` of the product groupoid `GL(κ, F) × GL^∂(ι, F)` on a family of admissible
subsets `W : (ι → Derivation R F F) → Set X` is a groupoid anti-representation if it fixes the
identity, preserves `W`, and satisfies the anti-representation cocycle law
`τ (g⁻¹ d) h₁ g₁ (τ d h g v) = τ d (h * h₁) (g * g₁) v` for composable Jacobian-compatible
transformations on commuting linearly independent derivation systems. -/
def IsGroupoidAntiRep (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X) : Prop :=
  (∀ d v, v ∈ W d → τ d 1 1 v = v) ∧
  (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
    τ d h g v ∈ W (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
  (∀ d h (g : GL ι F) h₁ (g₁ : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) →
    IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (g₁ : Matrix ι ι F) →
    v ∈ W d →
    τ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) h₁ g₁ (τ d h g v) =
      τ d (h * h₁) (g * g₁) v)

/-- Definitional unfolding of `PaperLib.Derivation.IsGroupoidAntiRep`. -/
theorem isGroupoidAntiRep_def (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X) :
    IsGroupoidAntiRep W τ =
      ((∀ d v, v ∈ W d → τ d 1 1 v = v) ∧
        (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
          IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
          τ d h g v ∈ W (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
        (∀ d h (g : GL ι F) h₁ (g₁ : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
          IsJacobianCompatible d (g : Matrix ι ι F) →
          IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)
            (g₁ : Matrix ι ι F) → v ∈ W d →
          τ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) h₁ g₁ (τ d h g v) =
            τ d (h * h₁) (g * g₁) v)) := by rfl

variable {W : (ι → Derivation R F F) → Set X}
  {τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X}

theorem isGroupoidAntiRep_iff :
    IsGroupoidAntiRep W τ ↔
      (∀ d v, v ∈ W d → τ d 1 1 v = v) ∧
      (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
        τ d h g v ∈ W (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
      (∀ d h (g : GL ι F) h₁ (g₁ : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) →
        IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (g₁ : Matrix ι ι F) →
        v ∈ W d →
        τ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) h₁ g₁ (τ d h g v) =
          τ d (h * h₁) (g * g₁) v) := Iff.rfl

/-- Two pairs `(d₁, v₁)` and `(d₂, v₂)` are `G`-equivalent under `τ` if there exist
`h : GL κ F` and a `d₁`-Jacobian-compatible `g : GL ι F` with `d₂ = g⁻¹ d₁` and
`v₂ = τ d₁ h g v₁`. -/
def IsGroupoidEquiv (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X)
    (d₁ : ι → Derivation R F F) (v₁ : X) (d₂ : ι → Derivation R F F) (v₂ : X) : Prop :=
  ∃ (h : GL κ F) (g : GL ι F), IsJacobianCompatible d₁ (g : Matrix ι ι F) ∧
    d₂ = transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d₁ ∧ v₂ = τ d₁ h g v₁

/-- Definitional unfolding of `PaperLib.Derivation.IsGroupoidEquiv`. -/
theorem isGroupoidEquiv_def (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X)
    (d₁ : ι → Derivation R F F) (v₁ : X) (d₂ : ι → Derivation R F F) (v₂ : X) :
    IsGroupoidEquiv τ d₁ v₁ d₂ v₂ =
      (∃ (h : GL κ F) (g : GL ι F), IsJacobianCompatible d₁ (g : Matrix ι ι F) ∧
        d₂ = transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d₁ ∧ v₂ = τ d₁ h g v₁) := by rfl

theorem isGroupoidEquiv_iff {d₁ : ι → Derivation R F F} {v₁ : X}
    {d₂ : ι → Derivation R F F} {v₂ : X} :
    IsGroupoidEquiv τ d₁ v₁ d₂ v₂ ↔
      ∃ (h : GL κ F) (g : GL ι F), IsJacobianCompatible d₁ (g : Matrix ι ι F) ∧
        d₂ = transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d₁ ∧ v₂ = τ d₁ h g v₁ := Iff.rfl

/-- Reflexivity of `IsGroupoidEquiv` on admissible pairs `v ∈ W d`. -/
theorem isGroupoidEquiv_refl (hτ : IsGroupoidAntiRep W τ)
    {d : ι → Derivation R F F} {v : X} (hv : v ∈ W d) :
    IsGroupoidEquiv τ d v d v :=
  ⟨1, 1, isJacobianCompatible_one d, by simp, (hτ.1 d v hv).symm⟩

/-- Symmetry of `IsGroupoidEquiv` on admissible pairs with commuting linearly independent
derivations. -/
theorem IsGroupoidEquiv.symm (hτ : IsGroupoidAntiRep W τ)
    {d₁ d₂ : ι → Derivation R F F} {v₁ v₂ : X}
    (hd₁ : IsCommutingSystem d₁) (hlin₁ : LinearIndependent F d₁) (hv₁ : v₁ ∈ W d₁)
    (heq : IsGroupoidEquiv τ d₁ v₁ d₂ v₂) :
    IsGroupoidEquiv τ d₂ v₂ d₁ v₁ := by
  obtain ⟨h, g, hg, rfl, rfl⟩ := heq
  have hg_inv : IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d₁)
      (↑g⁻¹ : Matrix ι ι F) :=
    isJacobianCompatible_inv hd₁ hlin₁ hg
  refine ⟨h⁻¹, g⁻¹, hg_inv, ?_, ?_⟩
  · rw [inv_inv, transformDerivSystem_inv_cancel]
  · rw [hτ.2.2 d₁ h g h⁻¹ g⁻¹ v₁ hd₁ hlin₁ hg hg_inv hv₁, mul_inv_cancel, mul_inv_cancel,
      hτ.1 d₁ v₁ hv₁]

/-- Transitivity of `IsGroupoidEquiv` on admissible pairs with commuting linearly independent
derivations. -/
theorem IsGroupoidEquiv.trans (hτ : IsGroupoidAntiRep W τ)
    {d₁ d₂ d₃ : ι → Derivation R F F} {v₁ v₂ v₃ : X}
    (hd₁ : IsCommutingSystem d₁) (hlin₁ : LinearIndependent F d₁) (hv₁ : v₁ ∈ W d₁)
    (h₁₂ : IsGroupoidEquiv τ d₁ v₁ d₂ v₂) (h₂₃ : IsGroupoidEquiv τ d₂ v₂ d₃ v₃) :
    IsGroupoidEquiv τ d₁ v₁ d₃ v₃ := by
  obtain ⟨h, g, hg, rfl, rfl⟩ := h₁₂
  obtain ⟨h₁, g₁, hg₁, rfl, rfl⟩ := h₂₃
  refine ⟨h * h₁, g * g₁, isJacobianCompatible_mul hd₁ hlin₁ hg hg₁, ?_, ?_⟩
  · rw [← transformDerivSystem_mul, mul_inv_rev, Units.val_mul]
  · exact hτ.2.2 d₁ h g h₁ g₁ v₁ hd₁ hlin₁ hg hg₁ hv₁

end GroupoidAction

/-! ### Moving frames and canonical classification -/

section MovingFrame

variable {R F ι κ X : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A moving frame `(P₀, P₁)` on a `G`-invariant admissible family `W₀ ⊆ W` assigns to every
`(d, v)` a pair `(P₀ d v, P₁ d v) ∈ GL(κ, F) × GL^d(ι, F)` satisfying the left-inverse
equivariance laws `P₀ (g⁻¹ d) (τ d h g v) = h⁻¹ * P₀ d v` and
`P₁ (g⁻¹ d) (τ d h g v) = g⁻¹ * P₁ d v`. -/
def IsMovingFrameOn (W₀ : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X)
    (P₀ : (ι → Derivation R F F) → X → GL κ F)
    (P₁ : (ι → Derivation R F F) → X → GL ι F) : Prop :=
  (∀ d v, IsCommutingSystem d → LinearIndependent F d → v ∈ W₀ d →
    IsJacobianCompatible d (P₁ d v : Matrix ι ι F)) ∧
  (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
    τ d h g v ∈ W₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
  (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
    P₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = h⁻¹ * P₀ d v ∧
    P₁ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = g⁻¹ * P₁ d v)

/-- Definitional unfolding of `PaperLib.Derivation.IsMovingFrameOn`. -/
theorem isMovingFrameOn_def (W₀ : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X)
    (P₀ : (ι → Derivation R F F) → X → GL κ F)
    (P₁ : (ι → Derivation R F F) → X → GL ι F) :
    IsMovingFrameOn W₀ τ P₀ P₁ =
      ((∀ d v, IsCommutingSystem d → LinearIndependent F d → v ∈ W₀ d →
          IsJacobianCompatible d (P₁ d v : Matrix ι ι F)) ∧
        (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
          IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
          τ d h g v ∈ W₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
        (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
          IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
          P₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = h⁻¹ * P₀ d v ∧
          P₁ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = g⁻¹ * P₁ d v)) := by rfl

variable {W W₀ : (ι → Derivation R F F) → Set X}
  {τ : (ι → Derivation R F F) → GL κ F → GL ι F → X → X}
  {P₀ : (ι → Derivation R F F) → X → GL κ F}
  {P₁ : (ι → Derivation R F F) → X → GL ι F}

@[grind =]
theorem isMovingFrameOn_iff :
    IsMovingFrameOn W₀ τ P₀ P₁ ↔
      (∀ d v, IsCommutingSystem d → LinearIndependent F d → v ∈ W₀ d →
        IsJacobianCompatible d (P₁ d v : Matrix ι ι F)) ∧
      (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
        τ d h g v ∈ W₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)) ∧
      (∀ d h (g : GL ι F) v, IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W₀ d →
        P₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = h⁻¹ * P₀ d v ∧
        P₁ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = g⁻¹ * P₁ d v) := Iff.rfl

/-- The canonical derivation system `(P₁ d v)⁻¹ d` associated to a moving frame `(P₀, P₁)`. -/
def canonicalDeriv
    (P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : X) : ι → Derivation R F F :=
  transformDerivSystem (↑(P₁ d v)⁻¹ : Matrix ι ι F) d

/-- Definitional unfolding of `PaperLib.Derivation.canonicalDeriv`. -/
theorem canonicalDeriv_def
    (P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : X) :
    canonicalDeriv P₁ d v = transformDerivSystem (↑(P₁ d v)⁻¹ : Matrix ι ι F) d := by rfl

/-- The canonical representative `τ d (P₀ d v) (P₁ d v) v` associated to a moving frame
`(P₀, P₁)`. -/
def canonicalRep
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (P₀ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup κ F)
    (P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : X) : X :=
  τ d (P₀ d v) (P₁ d v) v

/-- Definitional unfolding of `PaperLib.Derivation.canonicalRep`. -/
theorem canonicalRep_def
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (P₀ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup κ F)
    (P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : X) :
    canonicalRep τ P₀ P₁ d v = τ d (P₀ d v) (P₁ d v) v := by rfl

/-- **Trivial stabilizer under a moving frame**: if `(P₀, P₁)` is a moving frame on `W₀`, then any
element `(h, g) ∈ GL(κ, F) × GL^d(ι, F)` fixing `(d, v)` for `v ∈ W₀ d` must be `(1, 1)`. -/
theorem stabilizer_eq_one_of_isMovingFrameOn
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    {h : Matrix.GeneralLinearGroup κ F} {g : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F))
    (hd_fix : transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d = d)
    (hv_fix : τ d h g v = v) :
    h = 1 ∧ g = 1 := by
  have heq := hP.2.2 d h g v hd hlin hg hv
  rw [hd_fix, hv_fix] at heq
  exact ⟨inv_eq_one.mp (mul_eq_right.mp heq.1.symm), inv_eq_one.mp (mul_eq_right.mp heq.2.symm)⟩

/-- Invariance of `canonicalDeriv` under the groupoid action on `W₀`. -/
theorem canonicalDeriv_tau_eq
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    (h : Matrix.GeneralLinearGroup κ F) {g : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F)) :
    canonicalDeriv P₁ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) =
      canonicalDeriv P₁ d v := by
  have hP1 := (hP.2.2 d h g v hd hlin hg hv).2
  rw [canonicalDeriv_def, canonicalDeriv_def, hP1, mul_inv_rev, inv_inv,
    ← transformDerivSystem_mul, Units.val_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Invariance of `canonicalRep` under the groupoid action on `W₀`. -/
theorem canonicalRep_tau_eq
    (hτ : IsGroupoidAntiRep W τ) (hsub : ∀ d, W₀ d ⊆ W d)
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    (h : Matrix.GeneralLinearGroup κ F) {g : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F)) :
    canonicalRep τ P₀ P₁ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) =
      canonicalRep τ P₀ P₁ d v := by
  have hPeq := hP.2.2 d h g v hd hlin hg hv
  have hmem : τ d h g v ∈ W₀ (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) :=
    hP.2.1 d h g v hd hlin hg hv
  have hδ : IsCommutingSystem (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) :=
    (isCommutingSystem_transformDerivSystem_inv_iff hd hlin g).mpr hg
  have hδlin : LinearIndependent F (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) :=
    (linearIndependent_transformDerivSystem_iff g⁻¹ d).mpr hlin
  have hP1_jac :
      IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)
        (↑(g⁻¹ * P₁ d v) : Matrix ι ι F) := by
    rw [← hPeq.2]
    exact hP.1 _ _ hδ hδlin hmem
  rw [canonicalRep_def, canonicalRep_def, hPeq.1, hPeq.2,
    hτ.2.2 d h g (h⁻¹ * P₀ d v) (g⁻¹ * P₁ d v) v hd hlin hg hP1_jac (hsub d hv),
    mul_inv_cancel_left, mul_inv_cancel_left]

/-- **Canonical classification theorem**: two admissible pairs `(d₁, u)` and `(d₂, v)` in `W₀`
with commuting linearly independent derivation systems are `G`-equivalent if and only if they have
the same canonical derivation system and the same canonical representative. -/
theorem isGroupoidEquiv_iff_canonicalRep_eq
    (hτ : IsGroupoidAntiRep W τ) (hsub : ∀ d, W₀ d ⊆ W d)
    (hP : IsMovingFrameOn W₀ τ P₀ P₁)
    {d₁ d₂ : ι → Derivation R F F} {u v : X}
    (hd₁ : IsCommutingSystem d₁) (hlin₁ : LinearIndependent F d₁) (hu : u ∈ W₀ d₁)
    (hd₂ : IsCommutingSystem d₂) (hlin₂ : LinearIndependent F d₂) (hv : v ∈ W₀ d₂) :
    IsGroupoidEquiv τ d₁ u d₂ v ↔
      canonicalDeriv P₁ d₁ u = canonicalDeriv P₁ d₂ v ∧
        canonicalRep τ P₀ P₁ d₁ u = canonicalRep τ P₀ P₁ d₂ v := by
  constructor
  · rintro ⟨h, g, hg, rfl, rfl⟩
    exact ⟨(canonicalDeriv_tau_eq hP hd₁ hlin₁ hu h hg).symm,
      (canonicalRep_tau_eq hτ hsub hP hd₁ hlin₁ hu h hg).symm⟩
  · rintro ⟨hcd, hcr⟩
    have hP1u : IsJacobianCompatible d₁ (P₁ d₁ u : Matrix ι ι F) := hP.1 d₁ u hd₁ hlin₁ hu
    have hP1v : IsJacobianCompatible d₂ (P₁ d₂ v : Matrix ι ι F) := hP.1 d₂ v hd₂ hlin₂ hv
    have hP1v_inv :
        IsJacobianCompatible (canonicalDeriv P₁ d₂ v) (↑(P₁ d₂ v)⁻¹ : Matrix ι ι F) :=
      isJacobianCompatible_inv hd₂ hlin₂ hP1v
    have hP1v_inv' :
        IsJacobianCompatible (canonicalDeriv P₁ d₁ u) (↑(P₁ d₂ v)⁻¹ : Matrix ι ι F) := by
      rwa [hcd]
    let h : Matrix.GeneralLinearGroup κ F := P₀ d₁ u * (P₀ d₂ v)⁻¹
    let g : Matrix.GeneralLinearGroup ι F := P₁ d₁ u * (P₁ d₂ v)⁻¹
    have hg : IsJacobianCompatible d₁ (g : Matrix ι ι F) :=
      isJacobianCompatible_mul hd₁ hlin₁ hP1u hP1v_inv'
    refine ⟨h, g, hg, ?_, ?_⟩
    · have h1 : transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d₁ =
          transformDerivSystem (P₁ d₂ v : Matrix ι ι F) (canonicalDeriv P₁ d₁ u) := by
        rw [canonicalDeriv_def, ← transformDerivSystem_mul]
        simp [g, mul_inv_rev]
      rw [h1, hcd, canonicalDeriv_def, transformDerivSystem_inv_cancel]
    · have hstep1 :
          τ d₁ h g u =
            τ (canonicalDeriv P₁ d₁ u) (P₀ d₂ v)⁻¹ (P₁ d₂ v)⁻¹ (canonicalRep τ P₀ P₁ d₁ u) :=
        (hτ.2.2 d₁ (P₀ d₁ u) (P₁ d₁ u) (P₀ d₂ v)⁻¹ (P₁ d₂ v)⁻¹ u
          hd₁ hlin₁ hP1u hP1v_inv' (hsub d₁ hu)).symm
      have hstep2 :
          τ (canonicalDeriv P₁ d₂ v) (P₀ d₂ v)⁻¹ (P₁ d₂ v)⁻¹ (canonicalRep τ P₀ P₁ d₂ v) = v := by
        rw [canonicalRep_def, canonicalDeriv_def,
          hτ.2.2 d₂ (P₀ d₂ v) (P₁ d₂ v) (P₀ d₂ v)⁻¹ (P₁ d₂ v)⁻¹ v
            hd₂ hlin₂ hP1v hP1v_inv (hsub d₂ hv),
          mul_inv_cancel, mul_inv_cancel, hτ.1 d₂ v (hsub d₂ hv)]
      rw [hstep1, hcd, hcr, hstep2]

end MovingFrame

/-! ### Constant-tuple reducibility criterion -/

section ConstantTupleBasic

variable {R F ι σ : Type*} [CommSemiring R] [Field F] [Algebra R F]

/-- A tuple `v : σ → F` is constant with respect to `d : ι → Derivation R F F` if every entry
`v s` lies in `jointConstantSubfield d`. -/
def IsConstantTuple (d : ι → Derivation R F F) (v : σ → F) : Prop :=
  ∀ s, v s ∈ jointConstantSubfield d

/-- Definitional unfolding of `PaperLib.Derivation.IsConstantTuple`. -/
theorem isConstantTuple_def (d : ι → Derivation R F F) (v : σ → F) :
    IsConstantTuple d v = (∀ s, v s ∈ jointConstantSubfield d) := by rfl

@[grind =]
theorem isConstantTuple_iff {d : ι → Derivation R F F} {v : σ → F} :
    IsConstantTuple d v ↔ ∀ s, v s ∈ jointConstantSubfield d := Iff.rfl

end ConstantTupleBasic

section ConstantReducibility

variable {R F ι κ σ : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `IsConstantTuple` is invariant under invertible matrix transformations of the derivation
system. -/
theorem isConstantTuple_transformDerivSystem_iff (g : Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : σ → F) :
    IsConstantTuple (transformDerivSystem (g : Matrix ι ι F) d) v ↔ IsConstantTuple d v := by
  simp [isConstantTuple_iff, jointConstantSubfield_transformDerivSystem]

/-- **Constant-tuple reducibility criterion**: suppose `(τ, P₀, P₁)` is a moving frame on `W₀ ⊆ W`
such that (i) `P₀ d v` and `P₁ d v` have constant entries whenever `v` is a `d`-constant tuple in
`W₀ d`, and (ii) constant invertible matrices `(h₀, g₀)` preserve constant tuples under `τ`. Then
`(d, u) ∈ W₀` is `G`-equivalent to a constant tuple `(δ, v)` in `W₀` if and only if
`canonicalRep τ P₀ P₁ d u` is a `d`-constant tuple. -/
theorem isGroupoidEquiv_const_iff_canonicalRep_const
    {W W₀ : (ι → Derivation R F F) → Set (σ → F)}
    {τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → (σ → F) → (σ → F)}
    {P₀ : (ι → Derivation R F F) → (σ → F) → Matrix.GeneralLinearGroup κ F}
    {P₁ : (ι → Derivation R F F) → (σ → F) → Matrix.GeneralLinearGroup ι F}
    (hτ : IsGroupoidAntiRep W τ) (hsub : ∀ d, W₀ d ⊆ W d)
    (hP : IsMovingFrameOn W₀ τ P₀ P₁)
    (hP_const : ∀ d v, IsCommutingSystem d → LinearIndependent F d → v ∈ W₀ d →
      IsConstantTuple d v →
      (∀ r s, (P₀ d v : Matrix κ κ F) r s ∈ jointConstantSubfield d) ∧
      (∀ r s, (P₁ d v : Matrix ι ι F) r s ∈ jointConstantSubfield d))
    (hτ_const : ∀ (d : ι → Derivation R F F) (h₀ : Matrix.GeneralLinearGroup κ F)
      (g₀ : Matrix.GeneralLinearGroup ι F) (v : σ → F),
      IsCommutingSystem d → LinearIndependent F d → v ∈ W₀ d →
      IsConstantTuple d v →
      (∀ r s, (h₀ : Matrix κ κ F) r s ∈ jointConstantSubfield d) →
      (∀ r s, (g₀ : Matrix ι ι F) r s ∈ jointConstantSubfield d) →
      IsConstantTuple d (τ d h₀ g₀ v))
    {d : ι → Derivation R F F} {u : σ → F}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hu : u ∈ W₀ d) :
    (∃ (δ : ι → Derivation R F F) (v : σ → F),
        v ∈ W₀ δ ∧ IsConstantTuple δ v ∧ IsGroupoidEquiv τ d u δ v) ↔
      IsConstantTuple d (canonicalRep τ P₀ P₁ d u) := by
  constructor
  · rintro ⟨δ, v, hvW₀, hv_const, ⟨h, g, hg, rfl, rfl⟩⟩
    set δ' := transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d
    have hδ' : IsCommutingSystem δ' :=
      (isCommutingSystem_transformDerivSystem_inv_iff hd hlin g).mpr hg
    have hδ'lin : LinearIndependent F δ' :=
      (linearIndependent_transformDerivSystem_iff g⁻¹ d).mpr hlin
    have hP01_const := hP_const δ' (τ d h g u) hδ' hδ'lin hvW₀ hv_const
    have hcr_eq : canonicalRep τ P₀ P₁ δ' (τ d h g u) = canonicalRep τ P₀ P₁ d u :=
      canonicalRep_tau_eq hτ hsub hP hd hlin hu h hg
    have hcr_const_δ' : IsConstantTuple δ' (canonicalRep τ P₀ P₁ δ' (τ d h g u)) :=
      hτ_const δ' (P₀ δ' (τ d h g u)) (P₁ δ' (τ d h g u)) (τ d h g u)
        hδ' hδ'lin hvW₀ hv_const hP01_const.1 hP01_const.2
    rw [hcr_eq] at hcr_const_δ'
    exact (isConstantTuple_transformDerivSystem_iff g⁻¹ d _).mp hcr_const_δ'
  · intro hcr_const
    have hP1u : IsJacobianCompatible d (P₁ d u : Matrix ι ι F) := hP.1 d u hd hlin hu
    refine ⟨canonicalDeriv P₁ d u, canonicalRep τ P₀ P₁ d u,
      hP.2.1 d (P₀ d u) (P₁ d u) u hd hlin hP1u hu, ?_,
      ⟨P₀ d u, P₁ d u, hP1u, rfl, rfl⟩⟩
    exact (isConstantTuple_transformDerivSystem_iff (P₁ d u)⁻¹ d _).mpr hcr_const

end ConstantReducibility

/-! ### Invariants, replacement principle, reconstruction, and orbit surjectivity -/

section Invariants

variable {R F ι κ X Y : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A fibered function `f : (ι → Derivation R F F) → X → Y` is a `G`-invariant on `W` if
`f (g⁻¹ d) (τ d h g v) = f d v` for every admissible `(d, v)` and every
`(h, g) ∈ GL(κ, F) × GL^d(ι, F)`. -/
def IsGroupoidInvariant
    (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (f : (ι → Derivation R F F) → X → Y) : Prop :=
  ∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
    (g : Matrix.GeneralLinearGroup ι F) (v : X),
    IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
    f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = f d v

/-- Definitional unfolding of `PaperLib.Derivation.IsGroupoidInvariant`. -/
theorem isGroupoidInvariant_def
    (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (f : (ι → Derivation R F F) → X → Y) :
    IsGroupoidInvariant W τ f =
      (∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
        (g : Matrix.GeneralLinearGroup ι F) (v : X),
        IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
        f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = f d v) := by rfl

variable {W W₀ : (ι → Derivation R F F) → Set X}
  {τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
    Matrix.GeneralLinearGroup ι F → X → X}
  {P₀ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup κ F}
  {P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F}

@[grind =]
theorem isGroupoidInvariant_iff {f : (ι → Derivation R F F) → X → Y} :
    IsGroupoidInvariant W τ f ↔
      ∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
        (g : Matrix.GeneralLinearGroup ι F) (v : X),
        IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
        f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) = f d v := Iff.rfl

/-- A scalar-valued fibered function `f : (ι → Derivation R F F) → X → F` is a relative
`G`-invariant of weights `(k, l) : ℤ × ℤ` on `W` if
`f (g⁻¹ d) (τ d h g v) = (det h)^k * (det g)^l * f d v` for all admissible `(d, v)` and
`(h, g) ∈ GL(κ, F) × GL^d(ι, F)`. -/
def IsRelativeGroupoidInvariant
    (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (k l : ℤ) (f : (ι → Derivation R F F) → X → F) : Prop :=
  ∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
    (g : Matrix.GeneralLinearGroup ι F) (v : X),
    IsCommutingSystem d → LinearIndependent F d →
    IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
    f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) =
      (h : Matrix κ κ F).det ^ k * (g : Matrix ι ι F).det ^ l * f d v

/-- Definitional unfolding of `PaperLib.Derivation.IsRelativeGroupoidInvariant`. -/
theorem isRelativeGroupoidInvariant_def
    (W : (ι → Derivation R F F) → Set X)
    (τ : (ι → Derivation R F F) → Matrix.GeneralLinearGroup κ F →
      Matrix.GeneralLinearGroup ι F → X → X)
    (k l : ℤ) (f : (ι → Derivation R F F) → X → F) :
    IsRelativeGroupoidInvariant W τ k l f =
      (∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
        (g : Matrix.GeneralLinearGroup ι F) (v : X),
        IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
        f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) =
          (h : Matrix κ κ F).det ^ k * (g : Matrix ι ι F).det ^ l * f d v) := by rfl

@[grind =]
theorem isRelativeGroupoidInvariant_iff {k l : ℤ} {f : (ι → Derivation R F F) → X → F} :
    IsRelativeGroupoidInvariant W τ k l f ↔
      ∀ (d : ι → Derivation R F F) (h : Matrix.GeneralLinearGroup κ F)
        (g : Matrix.GeneralLinearGroup ι F) (v : X),
        IsCommutingSystem d → LinearIndependent F d →
        IsJacobianCompatible d (g : Matrix ι ι F) → v ∈ W d →
        f (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (τ d h g v) =
          (h : Matrix κ κ F).det ^ k * (g : Matrix ι ι F).det ^ l * f d v := Iff.rfl

/-- A relative groupoid invariant of weights `(0, 0)` is an ordinary groupoid invariant. -/
theorem isRelativeGroupoidInvariant_zero_iff {f : (ι → Derivation R F F) → X → F} :
    IsRelativeGroupoidInvariant W τ 0 0 f ↔ IsGroupoidInvariant W τ f := by
  simp [isRelativeGroupoidInvariant_iff, isGroupoidInvariant_iff]

/-- The canonical representative map `(d, v) ↦ canonicalRep τ P₀ P₁ d v` is a `G`-invariant on
`W₀`. -/
theorem canonicalRep_isGroupoidInvariant
    (hτ : IsGroupoidAntiRep W τ) (hsub : ∀ d, W₀ d ⊆ W d)
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) :
    IsGroupoidInvariant W₀ τ (canonicalRep τ P₀ P₁) :=
  fun _ h _ _ hd hlin hg hv ↦ canonicalRep_tau_eq hτ hsub hP hd hlin hv h hg

/-- **Replacement principle**: every `G`-invariant `f` on `W₀` is determined by its evaluation on
the canonical pair `(canonicalDeriv P₁ d v, canonicalRep τ P₀ P₁ d v)`. -/
theorem isGroupoidInvariant_eq_canonicalRep
    {f : (ι → Derivation R F F) → X → Y}
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) (hf : IsGroupoidInvariant W₀ τ f)
    {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d) :
    f d v = f (canonicalDeriv P₁ d v) (canonicalRep τ P₀ P₁ d v) :=
  (hf d (P₀ d v) (P₁ d v) v hd hlin (hP.1 d v hd hlin hv) hv).symm

/-- The canonical derivation system `canonicalDeriv P₁ d v` of any moving frame on `W₀` is
commuting. -/
theorem isCommutingSystem_canonicalDeriv
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d) :
    IsCommutingSystem (canonicalDeriv P₁ d v) :=
  (isCommutingSystem_transformDerivSystem_inv_iff hd hlin (P₁ d v)).mpr (hP.1 d v hd hlin hv)

/-- Applying any canonical derivation `canonicalDeriv P₁ d v i` to a scalar `G`-invariant `f`
produces another scalar `G`-invariant on `W₀`. -/
theorem isGroupoidInvariant_canonicalDeriv
    {f : (ι → Derivation R F F) → X → F}
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) (hf : IsGroupoidInvariant W₀ τ f) (i : ι) :
    IsGroupoidInvariant W₀ τ (fun d v ↦ canonicalDeriv P₁ d v i (f d v)) :=
  fun d h g v hd hlin hg hv ↦ by
    dsimp only; rw [canonicalDeriv_tau_eq hP hd hlin hv h hg, hf d h g v hd hlin hg hv]

/-- **Reconstruction of derivations**: `d` is recovered from the canonical derivation system by
left multiplication with `P₁ d v`. -/
theorem deriv_eq_mul_canonicalDeriv
    (P₁ : (ι → Derivation R F F) → X → Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) (v : X) :
    d = transformDerivSystem (P₁ d v : Matrix ι ι F) (canonicalDeriv P₁ d v) :=
  (transformDerivSystem_inv_cancel (P₁ d v) d).symm

/-- **Reconstruction of points**: `v ∈ W₀ d` is recovered from its canonical representative by
acting with `((P₀ d v)⁻¹, (P₁ d v)⁻¹)` at `canonicalDeriv P₁ d v`. -/
theorem eq_tau_inv_canonicalRep
    (hτ : IsGroupoidAntiRep W τ) (hsub : ∀ d, W₀ d ⊆ W d)
    (hP : IsMovingFrameOn W₀ τ P₀ P₁)
    {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d) :
    v = τ (canonicalDeriv P₁ d v) (P₀ d v)⁻¹ (P₁ d v)⁻¹ (canonicalRep τ P₀ P₁ d v) := by
  have hP1 : IsJacobianCompatible d (P₁ d v : Matrix ι ι F) := hP.1 d v hd hlin hv
  have hP1_inv : IsJacobianCompatible (canonicalDeriv P₁ d v) (↑(P₁ d v)⁻¹ : Matrix ι ι F) :=
    isJacobianCompatible_inv hd hlin hP1
  rw [canonicalRep_def, canonicalDeriv_def,
    hτ.2.2 d (P₀ d v) (P₁ d v) (P₀ d v)⁻¹ (P₁ d v)⁻¹ v hd hlin hP1 hP1_inv (hsub d hv),
    mul_inv_cancel, mul_inv_cancel, hτ.1 d v (hsub d hv)]

/-- **Orbit surjectivity of a moving frame**: for any `(d, v) ∈ W₀` with commuting linearly
independent `d`, and any `h₀ : GL(κ, F)` and `gBar : GL^{δ_v}(ι, F)` (where
`δ_v = canonicalDeriv P₁ d v`), there exist `h : GL(κ, F)` and `g : GL^d(ι, F)` such that
`h⁻¹ * P₀ d v = h₀` and `(g⁻¹ * P₁ d v)⁻¹ = gBar` (equivalently `g = P₁ d v * gBar`). -/
theorem exists_equivariant_frame_eq
    (hP : IsMovingFrameOn W₀ τ P₀ P₁)
    {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    (h₀ : Matrix.GeneralLinearGroup κ F) (gBar : Matrix.GeneralLinearGroup ι F)
    (hgBar : IsJacobianCompatible (canonicalDeriv P₁ d v) (gBar : Matrix ι ι F)) :
    ∃ (h : Matrix.GeneralLinearGroup κ F) (g : Matrix.GeneralLinearGroup ι F),
      IsJacobianCompatible d (g : Matrix ι ι F) ∧
      h⁻¹ * P₀ d v = h₀ ∧ (g⁻¹ * P₁ d v)⁻¹ = gBar := by
  have hP1 : IsJacobianCompatible d (P₁ d v : Matrix ι ι F) := hP.1 d v hd hlin hv
  have hg : IsJacobianCompatible d (↑(P₁ d v * gBar) : Matrix ι ι F) :=
    isJacobianCompatible_mul hd hlin hP1 hgBar
  refine ⟨P₀ d v * h₀⁻¹, P₁ d v * gBar, hg, ?_, ?_⟩ <;> simp [mul_inv_rev]

/-- **Coordinate-Jacobian specialization of orbit vanishing**: if a predicate `R` on
`GL(κ, F) × (ι → F)` holds for `(h⁻¹ * P₀ d v, fun j ↦ ((g⁻¹ * P₁ d v)⁻¹ : Matrix ι ι F) i₀ j)`
along the entire groupoid orbit `(h, g) ∈ GL(κ, F) × GL^d(ι, F)` of `(d, v) ∈ W₀`, then `R`
holds on `(h₀, fun j ↦ canonicalDeriv P₁ d v i₀ (u j))` for every `h₀ ∈ GL(κ, F)` and every
coordinate tuple `u : ι → F` whose `δ_v`-Jacobian matrix `(δ_v i (u j))` has nonzero determinant. -/
theorem vanishing_on_coordJacobian_of_orbit_vanishing
    (hP : IsMovingFrameOn W₀ τ P₀ P₁)
    {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    (i₀ : ι) (Rel : Matrix.GeneralLinearGroup κ F → (ι → F) → Prop)
    (horbit : ∀ (h : Matrix.GeneralLinearGroup κ F) (g : Matrix.GeneralLinearGroup ι F),
      IsJacobianCompatible d (g : Matrix ι ι F) →
      Rel (h⁻¹ * P₀ d v) (fun j ↦ (↑(g⁻¹ * P₁ d v)⁻¹ : Matrix ι ι F) i₀ j))
    (h₀ : Matrix.GeneralLinearGroup κ F) (u : ι → F)
    (hdet : (Matrix.of fun i j ↦ canonicalDeriv P₁ d v i (u j)).det ≠ 0) :
    Rel h₀ (fun j ↦ canonicalDeriv P₁ d v i₀ (u j)) := by
  have hP1 : IsJacobianCompatible d (P₁ d v : Matrix ι ι F) := hP.1 d v hd hlin hv
  have hδ : IsCommutingSystem (canonicalDeriv P₁ d v) :=
    (isCommutingSystem_transformDerivSystem_inv_iff hd hlin (P₁ d v)).mpr hP1
  let gBar := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j ↦ canonicalDeriv P₁ d v i (u j)) hdet
  obtain ⟨h, g, hg, hh, hginv⟩ := exists_equivariant_frame_eq hP hd hlin hv h₀ gBar
    (isJacobianCompatible_coordMatrix hδ u)
  have hrel := horbit h g hg; rw [hh, hginv] at hrel; simpa [gBar] using hrel

/-- **Polynomial annihilation along a moving-frame orbit**: when the joint constant subfield of `d`
is infinite, any multivariate polynomial `p : MvPolynomial ((κ × κ) ⊕ (ι × ι)) F` that vanishes on
`(h⁻¹ * P₀ d v, (g⁻¹ * P₁ d v)⁻¹)` for all `(h, g) ∈ GL(κ, F) × GL^d(ι, F)` is identically zero. -/
theorem mvPolynomial_eq_zero_of_orbit_vanishing
    (hP : IsMovingFrameOn W₀ τ P₀ P₁) {d : ι → Derivation R F F} {v : X}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d) (hv : v ∈ W₀ d)
    (hinf : (jointConstantSubfield d : Set F).Infinite)
    (p : MvPolynomial ((κ × κ) ⊕ (ι × ι)) F)
    (horbit : ∀ (h : Matrix.GeneralLinearGroup κ F) (g : Matrix.GeneralLinearGroup ι F),
      IsJacobianCompatible d (g : Matrix ι ι F) →
      MvPolynomial.eval (Sum.elim (fun ij ↦ (↑(h⁻¹ * P₀ d v) : Matrix κ κ F) ij.1 ij.2)
        (fun ij ↦ (↑(g⁻¹ * P₁ d v)⁻¹ : Matrix ι ι F) ij.1 ij.2)) p = 0) : p = 0 := by
  let detκ : MvPolynomial ((κ × κ) ⊕ (ι × ι)) F :=
    (Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))).det
  let detι : MvPolynomial ((κ × κ) ⊕ (ι × ι)) F :=
    (Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))).det
  have hevκ : ∀ x, MvPolynomial.eval x detκ = (Matrix.of fun i j ↦ x (Sum.inl (i, j))).det :=
    fun x ↦ by rw [RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)
  have hevι : ∀ x, MvPolynomial.eval x detι = (Matrix.of fun i j ↦ x (Sum.inr (i, j))).det :=
    fun x ↦ by rw [RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)
  have hprod : p * detκ * detι = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ (jointConstantSubfield d : Set F))
      (fun _ ↦ hinf) fun x hx ↦ ?_
    simp only [map_mul, map_zero, hevκ, hevι]
    let A : Matrix κ κ F := Matrix.of fun i j ↦ x (Sum.inl (i, j))
    let B : Matrix ι ι F := Matrix.of fun i j ↦ x (Sum.inr (i, j))
    by_cases hA : A.det = 0
    · simp [A, hA]
    · by_cases hB : B.det = 0
      · simp [B, hB]
      · let h₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero A hA
        let gBar := Matrix.GeneralLinearGroup.mkOfDetNeZero B hB
        have hgBar : IsJacobianCompatible (canonicalDeriv P₁ d v) (gBar : Matrix ι ι F) := by
          rw [isJacobianCompatible_iff]
          intro i j k
          have hmem : ∀ a b, B a b ∈ jointConstantSubfield (canonicalDeriv P₁ d v) := fun a b ↦ by
            rw [canonicalDeriv_def, jointConstantSubfield_transformDerivSystem]
            exact hx (Sum.inr (a, b)) trivial
          simp [gBar, mem_jointConstantSubfield_iff.mp (hmem j k) i,
            mem_jointConstantSubfield_iff.mp (hmem i k) j]
        obtain ⟨h, g, hg, hh, hginv⟩ := exists_equivariant_frame_eq hP hd hlin hv h₀ gBar hgBar
        have hev := horbit h g hg
        have hfun : Sum.elim (fun ij ↦ (↑(h⁻¹ * P₀ d v) : Matrix κ κ F) ij.1 ij.2)
            (fun ij ↦ (↑(g⁻¹ * P₁ d v)⁻¹ : Matrix ι ι F) ij.1 ij.2) = x := by
          funext s; cases s <;> simp [hh, hginv, h₀, gBar, A, B]
        rw [hfun] at hev; simp [hev]
  let oneX := Sum.elim (fun ij : κ × κ ↦ (1 : Matrix κ κ F) ij.1 ij.2)
    (fun ij : ι × ι ↦ (1 : Matrix ι ι F) ij.1 ij.2)
  have hdetκ_ne : detκ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval oneX) h0
    rw [hevκ, map_zero] at h1
    have hI : (Matrix.of fun i j ↦ oneX (Sum.inl (i, j))) = 1 := Matrix.ext fun _ _ ↦ rfl
    rw [hI, Matrix.det_one] at h1; exact one_ne_zero h1
  have hdetι_ne : detι ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (MvPolynomial.eval oneX) h0
    rw [hevι, map_zero] at h1
    have hI : (Matrix.of fun i j ↦ oneX (Sum.inr (i, j))) = 1 := Matrix.ext fun _ _ ↦ rfl
    rw [hI, Matrix.det_one] at h1; exact one_ne_zero h1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hdetι_ne)).resolve_right hdetκ_ne

end Invariants

/-! ### Genuine transcendence-degree tower law -/

section TranscendenceDegree

universe u

variable {K₀ I E : Type u} [Field K₀] [Field I] [Field E]
  [Algebra K₀ I] [Algebra I E] [Algebra K₀ E] [IsScalarTower K₀ I E]

/-- **Transcendence-degree tower additivity for a moving-frame generator family**: in a tower of
fields `K₀ → I → E`, if `f : (κ × κ) ⊕ ι → E` is algebraically independent over `I` and `E` is
algebraic over `IntermediateField.adjoin I (Set.range f)`, then
`Algebra.trdeg K₀ I + (Fintype.card κ * Fintype.card κ + Fintype.card ι : Cardinal)` equals
`Algebra.trdeg K₀ E`. -/
theorem trdeg_invariant_add_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (f : (κ × κ) ⊕ ι → E) (hind : AlgebraicIndependent I f)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin I (Set.range f)) E) :
    Algebra.trdeg K₀ I +
        ((Fintype.card κ * Fintype.card κ + Fintype.card ι : ℕ) : Cardinal.{u}) =
      Algebra.trdeg K₀ E := by
  open IntermediateField.algebraAdjoinAdjoin in
  have halg_sub : Algebra.IsAlgebraic (Algebra.adjoin I (Set.range f)) E :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin I (Set.range f))
      (IntermediateField.adjoin I (Set.range f)) E
  have htb : IsTranscendenceBasis I f :=
    hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg_sub
  have htr_IE : Algebra.trdeg I E =
      ((Fintype.card κ * Fintype.card κ + Fintype.card ι : ℕ) : Cardinal.{u}) := by
    have hlift := htb.lift_cardinalMk_eq_trdeg
    have hcard : Cardinal.mk ((κ × κ) ⊕ ι) =
        ((Fintype.card κ * Fintype.card κ + Fintype.card ι : ℕ) : Cardinal) := by
      simp [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_prod]
    rw [hcard, Cardinal.lift_natCast] at hlift
    apply Cardinal.lift_injective
    rw [Cardinal.lift_natCast]
    exact hlift.symm
  rw [← htr_IE]
  exact trdeg_add_eq K₀ I

/-- **Finite transcendence-degree formula**: in the setting of `trdeg_invariant_add_eq`, if
`Algebra.trdeg K₀ E = (d : Cardinal)`, then
`(Algebra.trdeg K₀ I).toNat = d - (Fintype.card κ ^ 2 + Fintype.card ι)`. -/
theorem trdeg_invariant_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (f : (κ × κ) ⊕ ι → E) (hind : AlgebraicIndependent I f)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin I (Set.range f)) E)
    {d : ℕ} (hd : Algebra.trdeg K₀ E = (d : Cardinal.{u})) :
    (Algebra.trdeg K₀ I).toNat = d - (Fintype.card κ ^ 2 + Fintype.card ι) := by
  have hadd := trdeg_invariant_add_eq (K₀ := K₀) f hind halg
  rw [hd] at hadd
  have hle : Algebra.trdeg K₀ I ≤ (d : Cardinal.{u}) := by
    rw [← hadd]
    exact le_self_add
  have hfin : Algebra.trdeg K₀ I < Cardinal.aleph0 :=
    lt_of_le_of_lt hle (Cardinal.natCast_lt_aleph0 (n := d))
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hm] at hadd ⊢
  rw [Cardinal.toNat_natCast]
  have hnat : m + (Fintype.card κ * Fintype.card κ + Fintype.card ι) = d := by
    exact_mod_cast (by simpa [Nat.cast_add] using hadd :
      ((m + (Fintype.card κ * Fintype.card κ + Fintype.card ι) : ℕ) : Cardinal.{u}) =
        (d : Cardinal.{u}))
  rw [sq]
  omega

end TranscendenceDegree

/-! ### Nontrivial concrete witnesses on `FractionRing (MvPolynomial (Fin 2) ℚ)` -/

section Witnesses

private noncomputable def witnessMFPDerivFrac :
    Fin 2 →
      Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
        (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  fun i ↦ (MvPolynomial.pderiv (R := ℚ) i).localization
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ))

private theorem witnessMFPDerivFrac_def (i : Fin 2) :
    witnessMFPDerivFrac i =
      (MvPolynomial.pderiv (R := ℚ) i).localization
        (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
        (FractionRing (MvPolynomial (Fin 2) ℚ)) := by rfl

private theorem witnessMFPDerivFrac_algebraMap (i : Fin 2) (p : MvPolynomial (Fin 2) ℚ) :
    witnessMFPDerivFrac i (algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) p) =
      algebraMap (MvPolynomial (Fin 2) ℚ)
        (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.pderiv i p) :=
  (MvPolynomial.pderiv (R := ℚ) i).localization_algebraMap
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ)) p

private theorem isCommutingSystem_witnessMFPDerivFrac :
    IsCommutingSystem witnessMFPDerivFrac := by
  rw [isCommutingSystem_iff]; intro i j x
  have hlie : ⁅witnessMFPDerivFrac i, witnessMFPDerivFrac j⁆ = 0 := by
    rw [witnessMFPDerivFrac_def, witnessMFPDerivFrac_def, ← _root_.Derivation.localization_lie]
    have hzero : ⁅MvPolynomial.pderiv (R := ℚ) i, MvPolynomial.pderiv (R := ℚ) j⁆ = 0 := by
      apply _root_.Derivation.ext
      intro p
      simp only [_root_.Derivation.commutator_apply, zero_apply]
      rw [MvPolynomial.pderiv_comm, sub_self]
    rw [hzero, _root_.Derivation.localization_zero]
  have hx := congrArg (fun D : Derivation ℚ _ _ ↦ D x) hlie
  exact sub_eq_zero.mp (by simpa [_root_.Derivation.commutator_apply] using hx)

private theorem linearIndependent_witnessMFPDerivFrac :
    LinearIndependent (FractionRing (MvPolynomial (Fin 2) ℚ)) witnessMFPDerivFrac := by
  rw [linearIndependent_deriv_iff]
  intro c hc
  ext j
  have hx := hc (algebraMap (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X j))
  fin_cases j
  · simpa [Fin.sum_univ_two, witnessMFPDerivFrac_algebraMap] using hx
  · simpa [Fin.sum_univ_two, witnessMFPDerivFrac_algebraMap] using hx

private noncomputable def witnessMFJacobianMat :
    Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  let x₁ : FractionRing (MvPolynomial (Fin 2) ℚ) :=
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
      else (if j = 0 then x₁ else 1))
    (by simp [Matrix.det_fin_two])

private theorem witnessMFJacobianMat_coe :
    (witnessMFJacobianMat :
      Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
        else (if j = 0 then
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) else 1) := by rfl

private theorem isJacobianCompatible_witnessMFJacobianMat :
    IsJacobianCompatible witnessMFPDerivFrac
      (witnessMFJacobianMat :
        Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) := by
  rw [isJacobianCompatible_iff]; intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [witnessMFJacobianMat_coe, witnessMFPDerivFrac_algebraMap]

private theorem witnessMFJacobianMat_not_const :
    witnessMFPDerivFrac 1 ((witnessMFJacobianMat :
      Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) 1 0) ≠ 0 := by
  simp [witnessMFJacobianMat_coe, witnessMFPDerivFrac_algebraMap]

private def witnessRegularW
    (d : Fin 2 → Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ))) :
    Set (Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) :=
  {p | IsJacobianCompatible d
    (p.2 : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)))}

private theorem witnessRegularW_def
    (d : Fin 2 → Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ))) :
    witnessRegularW d =
      {p | IsJacobianCompatible d
        (p.2 : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)))} := by rfl

private theorem mem_witnessRegularW_iff
    {d : Fin 2 → Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ))}
    {p : Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))} :
    p ∈ witnessRegularW d ↔
      IsJacobianCompatible d
        (p.2 : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) := Iff.rfl

private noncomputable def witnessRegularTau
    (_d : Fin 2 → Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (h : Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (g : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (p : Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) :
    Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  (h⁻¹ * p.1, g⁻¹ * p.2)

private theorem witnessRegularTau_def
    (d : Fin 2 → Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (h : Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (g : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)))
    (p : Matrix.GeneralLinearGroup (Fin 1) (FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) :
    witnessRegularTau d h g p = (h⁻¹ * p.1, g⁻¹ * p.2) := by rfl

private theorem isGroupoidAntiRep_witnessRegular :
    IsGroupoidAntiRep witnessRegularW witnessRegularTau := by
  refine ⟨fun _ _ _ ↦ by simp [witnessRegularTau_def], ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [witnessRegularTau_def, mul_inv_rev, mul_assoc]⟩
  intro d h g p hd hlin hg hp
  rw [mem_witnessRegularW_iff, witnessRegularTau_def]
  exact (isJacobianCompatible_inv_mul_iff hd hlin hg (g⁻¹ * p.2)).mpr (by
    simpa [mul_inv_cancel_left] using mem_witnessRegularW_iff.mp hp)

private theorem isMovingFrameOn_witnessRegular :
    IsMovingFrameOn witnessRegularW witnessRegularTau (fun _ p ↦ p.1) (fun _ p ↦ p.2) :=
  ⟨fun _ _ _ _ hp ↦ mem_witnessRegularW_iff.mp hp, isGroupoidAntiRep_witnessRegular.2.1,
    fun _ _ _ _ _ _ _ _ ↦ by simp [witnessRegularTau_def]⟩

private theorem witnessRegular_equiv_canonical :
    IsGroupoidEquiv witnessRegularTau
      witnessMFPDerivFrac (1, witnessMFJacobianMat)
      (canonicalDeriv (fun _ p ↦ p.2) witnessMFPDerivFrac (1, witnessMFJacobianMat))
      (1, 1) := by
  have hδ : IsCommutingSystem
      (canonicalDeriv (fun _ p ↦ p.2) witnessMFPDerivFrac (1, witnessMFJacobianMat)) :=
    (isCommutingSystem_transformDerivSystem_inv_iff isCommutingSystem_witnessMFPDerivFrac
      linearIndependent_witnessMFPDerivFrac witnessMFJacobianMat).mpr
      isJacobianCompatible_witnessMFJacobianMat
  have hδlin : LinearIndependent (FractionRing (MvPolynomial (Fin 2) ℚ))
      (canonicalDeriv (fun _ p ↦ p.2) witnessMFPDerivFrac (1, witnessMFJacobianMat)) :=
    (linearIndependent_transformDerivSystem_iff witnessMFJacobianMat⁻¹ witnessMFPDerivFrac).mpr
      linearIndependent_witnessMFPDerivFrac
  rw [isGroupoidEquiv_iff_canonicalRep_eq isGroupoidAntiRep_witnessRegular (fun _ ↦ Set.Subset.rfl)
    isMovingFrameOn_witnessRegular isCommutingSystem_witnessMFPDerivFrac
    linearIndependent_witnessMFPDerivFrac isJacobianCompatible_witnessMFJacobianMat hδ hδlin
    (isJacobianCompatible_one _)]
  simp [canonicalDeriv_def, canonicalRep_def, witnessRegularTau_def]

private theorem witnessTuple_const_reducible :
    let F := FractionRing (MvPolynomial (Fin 2) ℚ)
    let W₀ : (Fin 2 → Derivation ℚ F F) → Set (Bool × Fin 2 × Fin 2 → F) := fun d ↦
      {v | (Matrix.of fun i j ↦ v (false, i, j)).det ≠ 0 ∧
        (Matrix.of fun i j ↦ v (true, i, j)).det ≠ 0 ∧
        IsJacobianCompatible d (Matrix.of fun i j ↦ v (true, i, j))}
    let τ : (Fin 2 → Derivation ℚ F F) → Matrix.GeneralLinearGroup (Fin 2) F →
        Matrix.GeneralLinearGroup (Fin 2) F →
        (Bool × Fin 2 × Fin 2 → F) → (Bool × Fin 2 × Fin 2 → F) :=
      fun _ h g v p ↦ match p with
        | (false, i, j) => ((↑h⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            Matrix.of fun a b ↦ v (false, a, b)) i j
        | (true, i, j) => ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            Matrix.of fun a b ↦ v (true, a, b)) i j
    let u : Bool × Fin 2 × Fin 2 → F := fun p ↦ match p with
      | (false, i, j) => (1 : Matrix (Fin 2) (Fin 2) F) i j
      | (true, i, j) => (witnessMFJacobianMat : Matrix (Fin 2) (Fin 2) F) i j
    ¬ IsConstantTuple witnessMFPDerivFrac u ∧
      ∃ (δ : Fin 2 → Derivation ℚ F F) (v : Bool × Fin 2 × Fin 2 → F),
        v ∈ W₀ δ ∧ IsConstantTuple δ v ∧ IsGroupoidEquiv τ witnessMFPDerivFrac u δ v := by
  dsimp only
  set F := FractionRing (MvPolynomial (Fin 2) ℚ)
  let toMat : Bool → (Bool × Fin 2 × Fin 2 → F) → Matrix (Fin 2) (Fin 2) F :=
    fun b v ↦ Matrix.of fun i j ↦ v (b, i, j)
  let W₀ : (Fin 2 → Derivation ℚ F F) → Set (Bool × Fin 2 × Fin 2 → F) := fun d ↦
    {v | (toMat false v).det ≠ 0 ∧ (toMat true v).det ≠ 0 ∧ IsJacobianCompatible d (toMat true v)}
  let τ : (Fin 2 → Derivation ℚ F F) → Matrix.GeneralLinearGroup (Fin 2) F →
      Matrix.GeneralLinearGroup (Fin 2) F →
      (Bool × Fin 2 × Fin 2 → F) → (Bool × Fin 2 × Fin 2 → F) := fun _ h g v p ↦ match p with
    | (false, i, j) => ((↑h⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat false v) i j
    | (true, i, j) => ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true v) i j
  let mkP : Bool → (Fin 2 → Derivation ℚ F F) → (Bool × Fin 2 × Fin 2 → F) →
      Matrix.GeneralLinearGroup (Fin 2) F := fun b _ v ↦
    if hv : (toMat b v).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero (toMat b v) hv else 1
  have hmkP : ∀ b (d : Fin 2 → Derivation ℚ F F) {v}, (toMat b v).det ≠ 0 →
      (mkP b d v : Matrix (Fin 2) (Fin 2) F) = toMat b v := fun _ _ _ hv ↦ by simp [mkP, hv]
  have hτ : IsGroupoidAntiRep W₀ τ := by
    refine ⟨fun _ _ _ ↦ by ext ⟨b, i, j⟩; cases b <;> simp [τ, toMat], ?_, ?_⟩
    · intro d h g v hd hlin hg ⟨hd0, hd1, hjac⟩
      refine ⟨?_, ?_, ?_⟩
      · change ((↑h⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat false v).det ≠ 0
        rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero h⁻¹) hd0
      · change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true v).det ≠ 0
        rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g⁻¹) hd1
      · change IsJacobianCompatible _ ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true v)
        exact (isJacobianCompatible_inv_mul_iff hd hlin hg
          (g⁻¹ * Matrix.GeneralLinearGroup.mkOfDetNeZero (toMat true v) hd1)).mpr
          (by simpa [mul_inv_cancel_left] using hjac)
    · intro _ h g h₁ g₁ v _ _ _ _ _
      ext ⟨b, i, j⟩; cases b
      · change ((↑h₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            ((↑h⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat false v)) i j =
          ((↑(h * h₁)⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat false v) i j
        rw [← Matrix.mul_assoc, mul_inv_rev, Units.val_mul]
      · change ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true v)) i j =
          ((↑(g * g₁)⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true v) i j
        rw [← Matrix.mul_assoc, mul_inv_rev, Units.val_mul]
  have hP : IsMovingFrameOn W₀ τ (mkP false) (mkP true) :=
    ⟨fun d v _ _ hv ↦ by rw [hmkP true d hv.2.1]; exact hv.2.2, hτ.2.1,
      fun d h g v hd hlin hg hv ↦ by
        have hmem := hτ.2.1 d h g v hd hlin hg hv
        exact ⟨Units.ext (by
            rw [hmkP false (transformDerivSystem (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) d) hmem.1,
              Units.val_mul, hmkP false d hv.1]; rfl),
          Units.ext (by
            rw [hmkP true (transformDerivSystem (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) d) hmem.2.1,
              Units.val_mul, hmkP true d hv.2.1]; rfl)⟩⟩
  have hinv_const : ∀ (d : Fin 2 → Derivation ℚ F F) (g₀ : Matrix.GeneralLinearGroup (Fin 2) F),
      (∀ r s, (g₀ : Matrix (Fin 2) (Fin 2) F) r s ∈ jointConstantSubfield d) →
      ∀ r s, (↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) F) r s ∈ jointConstantSubfield d := by
    intro d g₀ hg₀ r s; rw [mem_jointConstantSubfield_iff]; intro k
    have hmap0 : (g₀ : Matrix (Fin 2) (Fin 2) F).map (d k) = 0 := by
      ext a b; exact (mem_jointConstantSubfield_iff.mp (hg₀ a b)) k
    have hinv0 := _root_.Derivation.map_generalLinearGroup_inv (d k) g₀
    rw [hmap0, Matrix.mul_zero, Matrix.zero_mul] at hinv0; exact congrFun (congrFun hinv0 r) s
  let u : Bool × Fin 2 × Fin 2 → F := fun p ↦ match p with
    | (false, i, j) => (1 : Matrix (Fin 2) (Fin 2) F) i j
    | (true, i, j) => (witnessMFJacobianMat : Matrix (Fin 2) (Fin 2) F) i j
  have hu_mem : u ∈ W₀ witnessMFPDerivFrac :=
    ⟨by change (1 : Matrix (Fin 2) (Fin 2) F).det ≠ 0; simp,
      Matrix.GeneralLinearGroup.det_ne_zero witnessMFJacobianMat,
      isJacobianCompatible_witnessMFJacobianMat⟩
  refine ⟨fun hconst ↦ witnessMFJacobianMat_not_const
      (mem_jointConstantSubfield_iff.mp (hconst (true, 1, 0)) 1), ?_⟩
  rw [isGroupoidEquiv_const_iff_canonicalRep_const hτ (fun _ ↦ Set.Subset.rfl) hP
    (fun d v _ _ hv hvc ↦ ⟨fun r s ↦ by rw [hmkP false d hv.1]; exact hvc (false, r, s),
      fun r s ↦ by rw [hmkP true d hv.2.1]; exact hvc (true, r, s)⟩)
    (fun d h₀ g₀ v _ _ _ hvc hh₀ hg₀ ⟨b, r, s⟩ ↦ by
      cases b
      · change ∑ t : Fin 2, (↑h₀⁻¹ : Matrix (Fin 2) (Fin 2) F) r t * v (false, t, s) ∈ _
        exact sum_mem fun t _ ↦ mul_mem (hinv_const d h₀ hh₀ r t) (hvc (false, t, s))
      · change ∑ t : Fin 2, (↑g₀⁻¹ : Matrix (Fin 2) (Fin 2) F) r t * v (true, t, s) ∈ _
        exact sum_mem fun t _ ↦ mul_mem (hinv_const d g₀ hg₀ r t) (hvc (true, t, s)))
    isCommutingSystem_witnessMFPDerivFrac linearIndependent_witnessMFPDerivFrac hu_mem]
  intro ⟨b, r, s⟩
  have hcr : canonicalRep τ (mkP false) (mkP true) witnessMFPDerivFrac u (b, r, s) =
      (1 : Matrix (Fin 2) (Fin 2) F) r s := by
    cases b
    · change ((↑(mkP false witnessMFPDerivFrac u)⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat false u)
        r s = _; rw [← hmkP false witnessMFPDerivFrac hu_mem.1]
      exact congrFun (congrFun (Units.inv_mul (mkP false witnessMFPDerivFrac u)) r) s
    · change ((↑(mkP true witnessMFPDerivFrac u)⁻¹ : Matrix (Fin 2) (Fin 2) F) * toMat true u)
        r s = _; rw [← hmkP true witnessMFPDerivFrac hu_mem.2.1]
      exact congrFun (congrFun (Units.inv_mul (mkP true witnessMFPDerivFrac u)) r) s
  rw [hcr]; by_cases hrs : r = s
  · subst hrs; simp [one_mem]
  · simp [Matrix.one_apply_ne hrs, zero_mem]

end Witnesses

end PaperLib.Derivation
