/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.QuasiSplitPair
public import Mathlib.Algebra.Lie.Loop
public import Mathlib.Algebra.Lie.UniversalEnveloping

import Mathlib.Algebra.Lie.OfAssociative

/-!
# Twisted loop Lie algebras, current subalgebras, and finite-difference generators

This module develops twisted loop and twisted current subalgebras of polynomial loop Lie algebras
`LieAlgebra.loopAlgebra R A L = AddMonoidAlgebra R A ⊗[R] L`, together with their finite-difference
and quasi-split Serre-algebra specializations:

1. **Pure-degree loop elements**: `LieAlgebra.loopElem R g k` representing `t^k ⊗ g` in
   `loopAlgebra R A L`, with linearity, Lie-bracket, and `LoopAlgebra.toFinsupp` APIs.
2. **Twisted loop and current involutions**: for any Lie algebra automorphism `ω₀ : L ≃ₗ⁅R⁆ L`,
   the twisted loop involution `LieAlgebra.twistedLoopInvolution ω₀` on `loopAlgebra R ℤ L`
   sending `t^k ⊗ g ↦ t^{-k} ⊗ ω₀(g)`, the twisted current involution
   `LieAlgebra.twistedCurrentInvolution ω₀` on `loopAlgebra R ℕ L` sending
   `t^r ⊗ g ↦ (-1)^r t^r ⊗ ω₀(g)`, and their fixed-point subalgebras
   `LieAlgebra.twistedLoopSubalgebra ω₀` and `LieAlgebra.twistedCurrentSubalgebra ω₀`.
3. **Finite-difference loop elements**: `LieAlgebra.loopDiffElem R g r k` representing
   `(t - 1)^r t^k ⊗ g` in `loopAlgebra R ℤ L`, with Pascal-recurrence and linearity identities.
4. **Quasi-split Serre specialization**: on `Matrix.ToLieAlgebra R C` with a diagram involution
   `hτ : IsDiagramInvolution C τ`, the fixed subalgebras `quasiSplitLoopSubalgebra` and
   `quasiSplitCurrentSubalgebra`, the twisted loop generators `twistedLoopTheta` and
   `twistedLoopFlat`, their finite-difference counterparts `twistedLoopThetaDiff` and
   `twistedLoopFlatDiff`, and the twisted current generators `twistedCurrentXi` and
   `twistedCurrentX` with their Cartan commutation relations.
5. **Compiled witnesses**: positive and negative witnesses on type `AIII₃` over `ℚ`.

## Main declarations

* `LieAlgebra.loopElem`, `LieAlgebra.loopElem_bracket`
* `LieAlgebra.twistedLoopInvolution`, `LieAlgebra.twistedLoopSubalgebra`
* `LieAlgebra.twistedCurrentInvolution`, `LieAlgebra.twistedCurrentSubalgebra`
* `LieAlgebra.loopDiffElem`, `LieAlgebra.loopDiffElem_succ`
* `LieAlgebra.quasiSplitLoopSubalgebra`, `LieAlgebra.quasiSplitCurrentSubalgebra`
* `LieAlgebra.twistedLoopTheta`, `LieAlgebra.twistedLoopFlat`
* `LieAlgebra.twistedLoopThetaDiff`, `LieAlgebra.twistedLoopFlatDiff`
* `LieAlgebra.twistedCurrentXi`, `LieAlgebra.twistedCurrentX`
* `LieAlgebra.lie_twistedCurrentXi_twistedCurrentX`
* `LieAlgebra.typeAIII_three_current_witness`,
  `LieAlgebra.loopElem_serreE_one_notMem_quasiSplitLoopSubalgebra`
-/

public section

namespace LieAlgebra

open scoped TensorProduct

/-! ### Pure-degree loop elements -/

section LoopElem

variable (R : Type*) [CommRing R] {A L : Type*} [LieRing L] [LieAlgebra R L]

/-- The pure-degree loop element `t^k ⊗ g` in `loopAlgebra R A L`. -/
@[expose] noncomputable def loopElem (g : L) (k : A) : loopAlgebra R A L :=
  AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] g

/-- Unfolding lemma for `LieAlgebra.loopElem`. -/
theorem loopElem_def (g : L) (k : A) :
    loopElem R g k = AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] g := rfl

/-- `loopElem R 0 k = 0`. -/
@[simp] theorem loopElem_zero (k : A) : loopElem R (0 : L) k = 0 := by
  simp [loopElem]

/-- Additivity of `loopElem` in the Lie algebra argument. -/
theorem loopElem_add (g h : L) (k : A) :
    loopElem R (g + h) k = loopElem R g k + loopElem R h k := by
  simp [loopElem, TensorProduct.tmul_add]

/-- Subtractivity of `loopElem` in the Lie algebra argument. -/
theorem loopElem_sub (g h : L) (k : A) :
    loopElem R (g - h) k = loopElem R g k - loopElem R h k := by
  simp [loopElem, TensorProduct.tmul_sub]

/-- Negation of `loopElem` in the Lie algebra argument. -/
@[simp] theorem loopElem_neg (g : L) (k : A) :
    loopElem R (-g) k = -loopElem R g k := by
  simp [loopElem, TensorProduct.tmul_neg]

/-- Scalar multiplication of `loopElem` in the Lie algebra argument. -/
@[simp] theorem loopElem_smul (c : R) (g : L) (k : A) :
    loopElem R (c • g) k = c • loopElem R g k := by
  simp [loopElem]

/-- Lie bracket of two pure-degree loop elements. -/
@[simp] theorem loopElem_bracket [AddCommMonoid A] (g h : L) (k l : A) :
    ⁅loopElem R g k, loopElem R h l⁆ = loopElem R ⁅g, h⁆ (k + l) := by
  simp [loopElem, ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single]

/-- Action of `LoopAlgebra.toFinsupp` on `loopElem R g k`. -/
@[simp] theorem toFinsupp_loopElem (g : L) (k : A) :
    LoopAlgebra.toFinsupp R A L (loopElem R g k) = Finsupp.single k g :=
  LoopAlgebra.toFinsupp_single_tmul R A L k g

end LoopElem

/-! ### General twisted loop and current involutions -/

section TwistedLoop

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The twisted loop Lie algebra automorphism of `loopAlgebra R ℤ L` induced by `ω₀ : L ≃ₗ⁅R⁆ L`
and inversion `k ↦ -k` on the loop degree. -/
@[expose] noncomputable def twistedLoopInvolution (ω₀ : L ≃ₗ⁅R⁆ L) :
    loopAlgebra R ℤ L ≃ₗ⁅R⁆ loopAlgebra R ℤ L :=
  let φ := AddMonoidAlgebra.mapDomainAlgHom R R (AddEquiv.neg ℤ).toAddMonoidHom
  { ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L) with
    invFun := ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)
    left_inv := fun x => by
      have hcomp : φ.comp φ = AlgHom.id R (AddMonoidAlgebra R ℤ) := by
        refine AddMonoidAlgebra.algHom_ext (fun k => ?_) (Subsingleton.elim _ _)
        rw [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.mapDomain_single]
        change AddMonoidAlgebra.single (-(-k)) (1 : R) = AddMonoidAlgebra.single k (1 : R)
        rw [neg_neg]
      refine x.inductionOn ?_ ?_
      · intro a g
        have ha : φ (φ a) = a := AlgHom.congr_fun hcomp a
        change ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)
          (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L) (a ⊗ₜ[R] g)) = a ⊗ₜ[R] g
        rw [ExtendScalars.map_apply_tmul, ExtendScalars.map_apply_tmul, ha]
        simp
      · intro u v hu hv
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) (u + v)) = u + v
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) u) = u at hu
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) v) = v at hv
        rw [map_add, map_add, hu, hv]
    right_inv := fun x => by
      have hcomp : φ.comp φ = AlgHom.id R (AddMonoidAlgebra R ℤ) := by
        refine AddMonoidAlgebra.algHom_ext (fun k => ?_) (Subsingleton.elim _ _)
        rw [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.mapDomain_single]
        change AddMonoidAlgebra.single (-(-k)) (1 : R) = AddMonoidAlgebra.single k (1 : R)
        rw [neg_neg]
      refine x.inductionOn ?_ ?_
      · intro a g
        have ha : φ (φ a) = a := AlgHom.congr_fun hcomp a
        change ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)
          (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L) (a ⊗ₜ[R] g)) = a ⊗ₜ[R] g
        rw [ExtendScalars.map_apply_tmul, ExtendScalars.map_apply_tmul, ha]
        simp
      · intro u v hu hv
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) (u + v)) = u + v
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) u) = u at hu
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) v) = v at hv
        rw [map_add, map_add, hu, hv] }

/-- Unfolding lemma for `LieAlgebra.twistedLoopInvolution`. -/
theorem twistedLoopInvolution_def (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedLoopInvolution ω₀ : loopAlgebra R ℤ L →ₗ⁅R⁆ loopAlgebra R ℤ L) =
      ExtendScalars.map
        (AddMonoidAlgebra.mapDomainAlgHom R R (AddEquiv.neg ℤ).toAddMonoidHom)
        (ω₀ : L →ₗ⁅R⁆ L) := rfl

/-- Action of `twistedLoopInvolution ω₀` on pure-degree loop elements. -/
@[simp] theorem twistedLoopInvolution_loopElem (ω₀ : L ≃ₗ⁅R⁆ L) (g : L) (k : ℤ) :
    twistedLoopInvolution ω₀ (loopElem R g k) = loopElem R (ω₀ g) (-k) := by
  rw [loopElem_def]
  change ExtendScalars.map
    (AddMonoidAlgebra.mapDomainAlgHom R R (AddEquiv.neg ℤ).toAddMonoidHom)
    (ω₀ : L →ₗ⁅R⁆ L) (AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] g) = _
  rw [ExtendScalars.map_apply_tmul, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The inverse of `twistedLoopInvolution ω₀` is `twistedLoopInvolution ω₀.symm`. -/
@[simp] theorem twistedLoopInvolution_symm_eq (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedLoopInvolution ω₀).symm = twistedLoopInvolution ω₀.symm := rfl

/-- `twistedLoopInvolution ω₀` is its own inverse when `ω₀` is involutive. -/
theorem twistedLoopInvolution_symm {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀) :
    (twistedLoopInvolution ω₀).symm = twistedLoopInvolution ω₀ := by
  have hsymm : ω₀.symm = ω₀ := LieEquiv.ext fun x => (LieEquiv.symm_apply_eq _).2 (hω x).symm
  rw [twistedLoopInvolution_symm_eq, hsymm]

/-- Applying `twistedLoopInvolution ω₀` twice is the identity when `ω₀` is involutive. -/
@[simp] theorem twistedLoopInvolution_sq {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀)
    (x : loopAlgebra R ℤ L) :
    twistedLoopInvolution ω₀ (twistedLoopInvolution ω₀ x) = x := by
  conv_lhs => rhs; rw [← twistedLoopInvolution_symm hω]
  exact (twistedLoopInvolution ω₀).apply_symm_apply x

/-- `twistedLoopInvolution ω₀` is involutive whenever `ω₀` is involutive. -/
theorem twistedLoopInvolution_involutive {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀) :
    Function.Involutive (twistedLoopInvolution ω₀) :=
  twistedLoopInvolution_sq hω

/-- The twisted loop Lie subalgebra of `loopAlgebra R ℤ L`, defined as the fixed-point
subalgebra of `twistedLoopInvolution ω₀`. -/
@[expose] noncomputable def twistedLoopSubalgebra (ω₀ : L ≃ₗ⁅R⁆ L) :
    LieSubalgebra R (loopAlgebra R ℤ L) :=
  LieHom.fixedSubalgebra (twistedLoopInvolution ω₀ :
    loopAlgebra R ℤ L →ₗ⁅R⁆ loopAlgebra R ℤ L)

/-- Unfolding lemma for `LieAlgebra.twistedLoopSubalgebra`. -/
theorem twistedLoopSubalgebra_def (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedLoopSubalgebra ω₀ : Set (loopAlgebra R ℤ L)) =
      {x | twistedLoopInvolution ω₀ x = x} := by
  ext x
  exact LieHom.mem_fixedSubalgebra

/-- Membership characterization for `LieAlgebra.twistedLoopSubalgebra`. -/
@[simp] theorem mem_twistedLoopSubalgebra_iff (ω₀ : L ≃ₗ⁅R⁆ L) (x : loopAlgebra R ℤ L) :
    x ∈ twistedLoopSubalgebra ω₀ ↔ twistedLoopInvolution ω₀ x = x :=
  LieHom.mem_fixedSubalgebra

end TwistedLoop

section TwistedCurrent

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The twisted current Lie algebra automorphism of `loopAlgebra R ℕ L` induced by
`ω₀ : L ≃ₗ⁅R⁆ L` and the sign twist `t^r ↦ (-1)^r t^r`. -/
@[expose] noncomputable def twistedCurrentInvolution (ω₀ : L ≃ₗ⁅R⁆ L) :
    loopAlgebra R ℕ L ≃ₗ⁅R⁆ loopAlgebra R ℕ L :=
  let φ : AddMonoidAlgebra R ℕ →ₐ[R] AddMonoidAlgebra R ℕ :=
    AddMonoidAlgebra.lift R (AddMonoidAlgebra R ℕ) ℕ
      { toFun := fun n => (-1 : R) ^ n.toAdd • AddMonoidAlgebra.single n.toAdd (1 : R)
        map_one' := by simp [AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by
          simp only [toAdd_mul, pow_add, AddMonoidAlgebra.single_mul_single, mul_one,
            Algebra.mul_smul_comm, smul_smul, mul_comm] }
  { ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L) with
    invFun := ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)
    left_inv := fun x => by
      have hcomp : φ.comp φ = AlgHom.id R (AddMonoidAlgebra R ℕ) := by
        refine AddMonoidAlgebra.algHom_ext (fun r => ?_) (Subsingleton.elim _ _)
        simp [φ, AddMonoidAlgebra.lift_single, ← mul_pow]
      refine x.inductionOn ?_ ?_
      · intro a g
        have ha : φ (φ a) = a := AlgHom.congr_fun hcomp a
        change ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)
          (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L) (a ⊗ₜ[R] g)) = a ⊗ₜ[R] g
        rw [ExtendScalars.map_apply_tmul, ExtendScalars.map_apply_tmul, ha]
        simp
      · intro u v hu hv
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) (u + v)) = u + v
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) u) = u at hu
        change (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)) v) = v at hv
        rw [map_add, map_add, hu, hv]
    right_inv := fun x => by
      have hcomp : φ.comp φ = AlgHom.id R (AddMonoidAlgebra R ℕ) := by
        refine AddMonoidAlgebra.algHom_ext (fun r => ?_) (Subsingleton.elim _ _)
        simp [φ, AddMonoidAlgebra.lift_single, ← mul_pow]
      refine x.inductionOn ?_ ?_
      · intro a g
        have ha : φ (φ a) = a := AlgHom.congr_fun hcomp a
        change ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L)
          (ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L) (a ⊗ₜ[R] g)) = a ⊗ₜ[R] g
        rw [ExtendScalars.map_apply_tmul, ExtendScalars.map_apply_tmul, ha]
        simp
      · intro u v hu hv
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) (u + v)) = u + v
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) u) = u at hu
        change (ExtendScalars.map φ (ω₀ : L →ₗ⁅R⁆ L))
          ((ExtendScalars.map φ (ω₀.symm : L →ₗ⁅R⁆ L)) v) = v at hv
        rw [map_add, map_add, hu, hv] }

/-- Unfolding lemma for `LieAlgebra.twistedCurrentInvolution`. -/
theorem twistedCurrentInvolution_def (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedCurrentInvolution ω₀ : loopAlgebra R ℕ L →ₗ⁅R⁆ loopAlgebra R ℕ L) =
      ExtendScalars.map
        (AddMonoidAlgebra.lift R (AddMonoidAlgebra R ℕ) ℕ
          { toFun := fun n => (-1 : R) ^ n.toAdd • AddMonoidAlgebra.single n.toAdd (1 : R)
            map_one' := by simp [AddMonoidAlgebra.one_def]
            map_mul' := fun a b => by
              simp only [toAdd_mul, pow_add, AddMonoidAlgebra.single_mul_single, mul_one,
                Algebra.mul_smul_comm, smul_smul, mul_comm] })
        (ω₀ : L →ₗ⁅R⁆ L) := rfl

/-- Action of `twistedCurrentInvolution ω₀` on pure-degree current elements. -/
@[simp] theorem twistedCurrentInvolution_loopElem (ω₀ : L ≃ₗ⁅R⁆ L) (g : L) (r : ℕ) :
    twistedCurrentInvolution ω₀ (loopElem R g r) = (-1 : R) ^ r • loopElem R (ω₀ g) r := by
  rw [loopElem_def, twistedCurrentInvolution]
  change ExtendScalars.map _ (ω₀ : L →ₗ⁅R⁆ L)
    (AddMonoidAlgebra.single r (1 : R) ⊗ₜ[R] g) = _
  rw [ExtendScalars.map_apply_tmul, AddMonoidAlgebra.lift_single, one_smul]
  change ((-1 : R) ^ r • AddMonoidAlgebra.single r (1 : R)) ⊗ₜ[R] ω₀ g = _
  rw [← TensorProduct.smul_tmul']
  rfl

/-- The inverse of `twistedCurrentInvolution ω₀` is `twistedCurrentInvolution ω₀.symm`. -/
@[simp] theorem twistedCurrentInvolution_symm_eq (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedCurrentInvolution ω₀).symm = twistedCurrentInvolution ω₀.symm := rfl

/-- `twistedCurrentInvolution ω₀` is its own inverse when `ω₀` is involutive. -/
theorem twistedCurrentInvolution_symm {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀) :
    (twistedCurrentInvolution ω₀).symm = twistedCurrentInvolution ω₀ := by
  have hsymm : ω₀.symm = ω₀ := LieEquiv.ext fun x => (LieEquiv.symm_apply_eq _).2 (hω x).symm
  rw [twistedCurrentInvolution_symm_eq, hsymm]

/-- Applying `twistedCurrentInvolution ω₀` twice is the identity when `ω₀` is involutive. -/
@[simp] theorem twistedCurrentInvolution_sq {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀)
    (x : loopAlgebra R ℕ L) :
    twistedCurrentInvolution ω₀ (twistedCurrentInvolution ω₀ x) = x := by
  conv_lhs => rhs; rw [← twistedCurrentInvolution_symm hω]
  exact (twistedCurrentInvolution ω₀).apply_symm_apply x

/-- `twistedCurrentInvolution ω₀` is involutive whenever `ω₀` is involutive. -/
theorem twistedCurrentInvolution_involutive {ω₀ : L ≃ₗ⁅R⁆ L} (hω : Function.Involutive ω₀) :
    Function.Involutive (twistedCurrentInvolution ω₀) :=
  twistedCurrentInvolution_sq hω

/-- The twisted current Lie subalgebra of `loopAlgebra R ℕ L`, defined as the fixed-point
subalgebra of `twistedCurrentInvolution ω₀`. -/
@[expose] noncomputable def twistedCurrentSubalgebra (ω₀ : L ≃ₗ⁅R⁆ L) :
    LieSubalgebra R (loopAlgebra R ℕ L) :=
  LieHom.fixedSubalgebra (twistedCurrentInvolution ω₀ :
    loopAlgebra R ℕ L →ₗ⁅R⁆ loopAlgebra R ℕ L)

/-- Unfolding lemma for `LieAlgebra.twistedCurrentSubalgebra`. -/
theorem twistedCurrentSubalgebra_def (ω₀ : L ≃ₗ⁅R⁆ L) :
    (twistedCurrentSubalgebra ω₀ : Set (loopAlgebra R ℕ L)) =
      {x | twistedCurrentInvolution ω₀ x = x} := by
  ext x
  exact LieHom.mem_fixedSubalgebra

/-- Membership characterization for `LieAlgebra.twistedCurrentSubalgebra`. -/
@[simp] theorem mem_twistedCurrentSubalgebra_iff (ω₀ : L ≃ₗ⁅R⁆ L) (x : loopAlgebra R ℕ L) :
    x ∈ twistedCurrentSubalgebra ω₀ ↔ twistedCurrentInvolution ω₀ x = x :=
  LieHom.mem_fixedSubalgebra

end TwistedCurrent

/-! ### Finite-difference loop elements -/

section FiniteDiff

private lemma finDiff_succ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : ℤ → M) (r : ℕ) (k : ℤ) :
    (∑ s ∈ Finset.range (r + 2),
        ((-1 : R) ^ (r + 1 - s) * (Nat.choose (r + 1) s : R)) • f ((s : ℤ) + k)) =
      (∑ s ∈ Finset.range (r + 1),
          ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f ((s : ℤ) + (k + 1))) -
        (∑ s ∈ Finset.range (r + 1),
          ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f ((s : ℤ) + k)) := by
  have hlhs :
      (∑ s ∈ Finset.range (r + 2),
          ((-1 : R) ^ (r + 1 - s) * (Nat.choose (r + 1) s : R)) • f ((s : ℤ) + k)) =
        (∑ s ∈ Finset.range r,
            ((-1 : R) ^ (r - s) * (Nat.choose (r + 1) (s + 1) : R)) •
              f (((s + 1 : ℕ) : ℤ) + k)) +
          ((-1 : R) ^ (r + 1) • f k) + f (((r + 1 : ℕ) : ℤ) + k) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp [Nat.choose_self]
  have hrhs1 :
      (∑ s ∈ Finset.range (r + 1),
          ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f ((s : ℤ) + (k + 1))) =
        (∑ s ∈ Finset.range r,
          ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f (((s + 1 : ℕ) : ℤ) + k)) +
          f (((r + 1 : ℕ) : ℤ) + k) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ) k]
    · rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ) k]
  have hrhs2 :
      (∑ s ∈ Finset.range (r + 1),
          ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f ((s : ℤ) + k)) =
        (∑ s ∈ Finset.range r,
            ((-1 : R) ^ (r - (s + 1)) * (Nat.choose r (s + 1) : R)) •
              f (((s + 1 : ℕ) : ℤ) + k)) +
          ((-1 : R) ^ r • f k) := by
    rw [Finset.sum_range_succ']
    simp
  have hmid :
      (∑ s ∈ Finset.range r,
          ((-1 : R) ^ (r - s) * (Nat.choose (r + 1) (s + 1) : R)) •
            f (((s + 1 : ℕ) : ℤ) + k)) =
        (∑ s ∈ Finset.range r,
            ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • f (((s + 1 : ℕ) : ℤ) + k)) -
          (∑ s ∈ Finset.range r,
            ((-1 : R) ^ (r - (s + 1)) * (Nat.choose r (s + 1) : R)) •
              f (((s + 1 : ℕ) : ℤ) + k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt : s < r := Finset.mem_range.mp hs
    have hsub : r - s = (r - (s + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_smul, sub_eq_add_neg]
    congr 1
    rw [hsub, pow_succ, mul_neg_one, neg_mul, neg_smul]
  rw [hlhs, hrhs1, hrhs2, hmid]
  rw [pow_succ, mul_neg_one, neg_smul]
  abel

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The `r`-th finite-difference loop element `(t - 1)^r t^k ⊗ g` in `loopAlgebra R ℤ L`. -/
@[expose] noncomputable def loopDiffElem (g : L) (r : ℕ) (k : ℤ) : loopAlgebra R ℤ L :=
  ∑ s ∈ Finset.range (r + 1), ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • loopElem R g (s + k)

/-- Unfolding lemma for `LieAlgebra.loopDiffElem`. -/
theorem loopDiffElem_def (g : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R g r k =
      ∑ s ∈ Finset.range (r + 1),
        ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • loopElem R g (s + k) := rfl

/-- Zero-order finite-difference loop element reduces to `loopElem R g k`. -/
@[simp] theorem loopDiffElem_zero (g : L) (k : ℤ) :
    loopDiffElem R g 0 k = loopElem R g k := by
  simp [loopDiffElem]

/-- Pascal recurrence for finite-difference loop elements. -/
theorem loopDiffElem_succ (g : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R g (r + 1) k = loopDiffElem R g r (k + 1) - loopDiffElem R g r k :=
  finDiff_succ (fun n => loopElem R g n) r k

/-- `loopDiffElem R 0 r k = 0`. -/
@[simp] theorem loopDiffElem_zero_left (r : ℕ) (k : ℤ) :
    loopDiffElem R (0 : L) r k = 0 := by
  simp [loopDiffElem]

/-- Additivity of `loopDiffElem` in the Lie algebra argument. -/
theorem loopDiffElem_add (g h : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R (g + h) r k = loopDiffElem R g r k + loopDiffElem R h r k := by
  simp [loopDiffElem, loopElem_add, smul_add, Finset.sum_add_distrib]

/-- Scalar multiplication of `loopDiffElem` in the Lie algebra argument. -/
@[simp] theorem loopDiffElem_smul (c : R) (g : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R (c • g) r k = c • loopDiffElem R g r k := by
  simp only [loopDiffElem, loopElem_smul, Finset.smul_sum, smul_smul, mul_comm]

/-- Negation of `loopDiffElem` in the Lie algebra argument. -/
@[simp] theorem loopDiffElem_neg (g : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R (-g) r k = -loopDiffElem R g r k := by
  simp [loopDiffElem, Finset.sum_neg_distrib]

/-- Subtractivity of `loopDiffElem` in the Lie algebra argument. -/
theorem loopDiffElem_sub (g h : L) (r : ℕ) (k : ℤ) :
    loopDiffElem R (g - h) r k = loopDiffElem R g r k - loopDiffElem R h r k := by
  rw [sub_eq_add_neg, loopDiffElem_add, loopDiffElem_neg, ← sub_eq_add_neg]

end FiniteDiff

/-! ### Quasi-split Serre-algebra specialization -/

section QuasiSplit

variable {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R]
variable (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι)

/-- The quasi-split twisted loop subalgebra of `loopAlgebra R ℤ (Matrix.ToLieAlgebra R C)`. -/
@[expose] noncomputable def quasiSplitLoopSubalgebra (hτ : IsDiagramInvolution C τ) :
    LieSubalgebra R (loopAlgebra R ℤ (Matrix.ToLieAlgebra R C)) :=
  twistedLoopSubalgebra (chevalleyInvolution R C τ hτ)

/-- Unfolding lemma for `LieAlgebra.quasiSplitLoopSubalgebra`. -/
theorem quasiSplitLoopSubalgebra_def (hτ : IsDiagramInvolution C τ) :
    quasiSplitLoopSubalgebra R C τ hτ =
      twistedLoopSubalgebra (chevalleyInvolution R C τ hτ) := rfl

/-- Membership characterization for `LieAlgebra.quasiSplitLoopSubalgebra`. -/
@[simp] theorem mem_quasiSplitLoopSubalgebra_iff (hτ : IsDiagramInvolution C τ)
    (x : loopAlgebra R ℤ (Matrix.ToLieAlgebra R C)) :
    x ∈ quasiSplitLoopSubalgebra R C τ hτ ↔
      twistedLoopInvolution (chevalleyInvolution R C τ hτ) x = x :=
  mem_twistedLoopSubalgebra_iff _ x

/-- The quasi-split twisted current subalgebra of `loopAlgebra R ℕ (Matrix.ToLieAlgebra R C)`. -/
@[expose] noncomputable def quasiSplitCurrentSubalgebra (hτ : IsDiagramInvolution C τ) :
    LieSubalgebra R (loopAlgebra R ℕ (Matrix.ToLieAlgebra R C)) :=
  twistedCurrentSubalgebra (chevalleyInvolution R C τ hτ)

/-- Unfolding lemma for `LieAlgebra.quasiSplitCurrentSubalgebra`. -/
theorem quasiSplitCurrentSubalgebra_def (hτ : IsDiagramInvolution C τ) :
    quasiSplitCurrentSubalgebra R C τ hτ =
      twistedCurrentSubalgebra (chevalleyInvolution R C τ hτ) := rfl

/-- Membership characterization for `LieAlgebra.quasiSplitCurrentSubalgebra`. -/
@[simp] theorem mem_quasiSplitCurrentSubalgebra_iff (hτ : IsDiagramInvolution C τ)
    (x : loopAlgebra R ℕ (Matrix.ToLieAlgebra R C)) :
    x ∈ quasiSplitCurrentSubalgebra R C τ hτ ↔
      twistedCurrentInvolution (chevalleyInvolution R C τ hτ) x = x :=
  mem_twistedCurrentSubalgebra_iff _ x

/-- The twisted loop Cartan generator `t^k ⊗ H_{τ i} - t^{-k} ⊗ H_i`. -/
@[expose] noncomputable def twistedLoopTheta (i : ι) (k : ℤ) :
    loopAlgebra R ℤ (Matrix.ToLieAlgebra R C) :=
  loopElem R (TauCeti.serreH R C (τ i)) k - loopElem R (TauCeti.serreH R C i) (-k)

/-- Unfolding lemma for `LieAlgebra.twistedLoopTheta`. -/
theorem twistedLoopTheta_def (i : ι) (k : ℤ) :
    twistedLoopTheta R C τ i k =
      loopElem R (TauCeti.serreH R C (τ i)) k - loopElem R (TauCeti.serreH R C i) (-k) := rfl

/-- At degree `0`, `twistedLoopTheta` equals `loopElem R (thetaGen R C τ i) 0`. -/
theorem twistedLoopTheta_zero (i : ι) :
    twistedLoopTheta R C τ i 0 = loopElem R (thetaGen R C τ i) 0 := by
  rw [twistedLoopTheta_def, thetaGen_def]
  simp [loopElem_sub]

/-- `twistedLoopTheta R C τ i k` belongs to `quasiSplitLoopSubalgebra R C τ hτ`. -/
theorem twistedLoopTheta_mem_quasiSplitLoopSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (k : ℤ) :
    twistedLoopTheta R C τ i k ∈ quasiSplitLoopSubalgebra R C τ hτ := by
  rw [mem_quasiSplitLoopSubalgebra_iff, twistedLoopTheta]
  simp only [map_sub, twistedLoopInvolution_loopElem, chevalleyInvolution_serreH,
    hτ.tau_apply_tau, neg_neg, loopElem_neg]
  abel

/-- Symmetry of `twistedLoopTheta` under `i ↦ τ i` and `k ↦ -k`. -/
theorem twistedLoopTheta_tau (hτ : IsDiagramInvolution C τ) (i : ι) (k : ℤ) :
    twistedLoopTheta R C τ (τ i) k = -twistedLoopTheta R C τ i (-k) := by
  simp [twistedLoopTheta, hτ.tau_apply_tau, neg_sub]

/-- The twisted loop root generator `t^{-k} ⊗ F_i - t^k ⊗ E_{τ i}`. -/
@[expose] noncomputable def twistedLoopFlat (i : ι) (k : ℤ) :
    loopAlgebra R ℤ (Matrix.ToLieAlgebra R C) :=
  loopElem R (TauCeti.serreF R C i) (-k) - loopElem R (TauCeti.serreE R C (τ i)) k

/-- Unfolding lemma for `LieAlgebra.twistedLoopFlat`. -/
theorem twistedLoopFlat_def (i : ι) (k : ℤ) :
    twistedLoopFlat R C τ i k =
      loopElem R (TauCeti.serreF R C i) (-k) - loopElem R (TauCeti.serreE R C (τ i)) k := rfl

/-- At degree `0`, `twistedLoopFlat` equals `loopElem R (flatGen R C τ i) 0`. -/
theorem twistedLoopFlat_zero (i : ι) :
    twistedLoopFlat R C τ i 0 = loopElem R (flatGen R C τ i) 0 := by
  rw [twistedLoopFlat_def, flatGen_def]
  simp [loopElem_sub]

/-- `twistedLoopFlat R C τ i k` belongs to `quasiSplitLoopSubalgebra R C τ hτ`. -/
theorem twistedLoopFlat_mem_quasiSplitLoopSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (k : ℤ) :
    twistedLoopFlat R C τ i k ∈ quasiSplitLoopSubalgebra R C τ hτ := by
  rw [mem_quasiSplitLoopSubalgebra_iff, twistedLoopFlat]
  simp only [map_sub, twistedLoopInvolution_loopElem, chevalleyInvolution_serreF,
    chevalleyInvolution_serreE, hτ.tau_apply_tau, neg_neg, loopElem_neg]
  abel

/-- Finite-difference twisted loop Cartan generator. -/
@[expose] noncomputable def twistedLoopThetaDiff (i : ι) (r : ℕ) (k : ℤ) :
    loopAlgebra R ℤ (Matrix.ToLieAlgebra R C) :=
  ∑ s ∈ Finset.range (r + 1),
    ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • twistedLoopTheta R C τ i (s + k)

/-- Unfolding lemma for `LieAlgebra.twistedLoopThetaDiff`. -/
theorem twistedLoopThetaDiff_def (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopThetaDiff R C τ i r k =
      ∑ s ∈ Finset.range (r + 1),
        ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • twistedLoopTheta R C τ i (s + k) := rfl

/-- Zero-order `twistedLoopThetaDiff` reduces to `twistedLoopTheta`. -/
@[simp] theorem twistedLoopThetaDiff_zero (i : ι) (k : ℤ) :
    twistedLoopThetaDiff R C τ i 0 k = twistedLoopTheta R C τ i k := by
  simp [twistedLoopThetaDiff]

/-- Pascal recurrence for `twistedLoopThetaDiff`. -/
theorem twistedLoopThetaDiff_succ (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopThetaDiff R C τ i (r + 1) k =
      twistedLoopThetaDiff R C τ i r (k + 1) - twistedLoopThetaDiff R C τ i r k :=
  finDiff_succ (fun n => twistedLoopTheta R C τ i n) r k

/-- `twistedLoopThetaDiff R C τ i r k` belongs to `quasiSplitLoopSubalgebra R C τ hτ`. -/
theorem twistedLoopThetaDiff_mem_quasiSplitLoopSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopThetaDiff R C τ i r k ∈ quasiSplitLoopSubalgebra R C τ hτ := by
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  exact twistedLoopTheta_mem_quasiSplitLoopSubalgebra R C τ hτ i (s + k)

/-- Finite-difference twisted loop root generator. -/
@[expose] noncomputable def twistedLoopFlatDiff (i : ι) (r : ℕ) (k : ℤ) :
    loopAlgebra R ℤ (Matrix.ToLieAlgebra R C) :=
  ∑ s ∈ Finset.range (r + 1),
    ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • twistedLoopFlat R C τ i (s + k)

/-- Unfolding lemma for `LieAlgebra.twistedLoopFlatDiff`. -/
theorem twistedLoopFlatDiff_def (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopFlatDiff R C τ i r k =
      ∑ s ∈ Finset.range (r + 1),
        ((-1 : R) ^ (r - s) * (Nat.choose r s : R)) • twistedLoopFlat R C τ i (s + k) := rfl

/-- Zero-order `twistedLoopFlatDiff` reduces to `twistedLoopFlat`. -/
@[simp] theorem twistedLoopFlatDiff_zero (i : ι) (k : ℤ) :
    twistedLoopFlatDiff R C τ i 0 k = twistedLoopFlat R C τ i k := by
  simp [twistedLoopFlatDiff]

/-- Pascal recurrence for `twistedLoopFlatDiff`. -/
theorem twistedLoopFlatDiff_succ (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopFlatDiff R C τ i (r + 1) k =
      twistedLoopFlatDiff R C τ i r (k + 1) - twistedLoopFlatDiff R C τ i r k :=
  finDiff_succ (fun n => twistedLoopFlat R C τ i n) r k

/-- `twistedLoopFlatDiff R C τ i r k` belongs to `quasiSplitLoopSubalgebra R C τ hτ`. -/
theorem twistedLoopFlatDiff_mem_quasiSplitLoopSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (r : ℕ) (k : ℤ) :
    twistedLoopFlatDiff R C τ i r k ∈ quasiSplitLoopSubalgebra R C τ hτ := by
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  exact twistedLoopFlat_mem_quasiSplitLoopSubalgebra R C τ hτ i (s + k)

/-- The twisted current Cartan generator `t^r ⊗ (H_{τ i} - (-1)^r H_i)`. -/
@[expose] noncomputable def twistedCurrentXi (i : ι) (r : ℕ) :
    loopAlgebra R ℕ (Matrix.ToLieAlgebra R C) :=
  loopElem R (TauCeti.serreH R C (τ i) - (-1 : R) ^ r • TauCeti.serreH R C i) r

/-- Unfolding lemma for `LieAlgebra.twistedCurrentXi`. -/
theorem twistedCurrentXi_def (i : ι) (r : ℕ) :
    twistedCurrentXi R C τ i r =
      loopElem R (TauCeti.serreH R C (τ i) - (-1 : R) ^ r • TauCeti.serreH R C i) r := rfl

/-- At degree `0`, `twistedCurrentXi` equals `loopElem R (thetaGen R C τ i) 0`. -/
theorem twistedCurrentXi_zero (i : ι) :
    twistedCurrentXi R C τ i 0 = loopElem R (thetaGen R C τ i) 0 := by
  rw [twistedCurrentXi_def, thetaGen_def]
  simp

/-- `twistedCurrentXi R C τ i r` belongs to `quasiSplitCurrentSubalgebra R C τ hτ`. -/
theorem twistedCurrentXi_mem_quasiSplitCurrentSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (r : ℕ) :
    twistedCurrentXi R C τ i r ∈ quasiSplitCurrentSubalgebra R C τ hτ := by
  rw [mem_quasiSplitCurrentSubalgebra_iff, twistedCurrentXi, twistedCurrentInvolution_loopElem,
    ← loopElem_smul]
  congr 1
  simp only [map_sub, map_smul, chevalleyInvolution_serreH, hτ.tau_apply_tau, smul_sub,
    smul_neg, neg_neg, smul_smul, ← mul_pow, mul_neg_one, one_pow, one_smul]
  abel

/-- Symmetry of `twistedCurrentXi` under `i ↦ τ i`. -/
theorem twistedCurrentXi_tau (hτ : IsDiagramInvolution C τ) (i : ι) (r : ℕ) :
    twistedCurrentXi R C τ (τ i) r = -((-1 : R) ^ r • twistedCurrentXi R C τ i r) := by
  rw [twistedCurrentXi, twistedCurrentXi, ← loopElem_smul, ← loopElem_neg, hτ.tau_apply_tau]
  congr 1
  simp only [smul_sub, smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul, neg_sub]

/-- The twisted current root generator `t^r ⊗ ((-1)^r F_i - E_{τ i})`. -/
@[expose] noncomputable def twistedCurrentX (i : ι) (r : ℕ) :
    loopAlgebra R ℕ (Matrix.ToLieAlgebra R C) :=
  loopElem R ((-1 : R) ^ r • TauCeti.serreF R C i - TauCeti.serreE R C (τ i)) r

/-- Unfolding lemma for `LieAlgebra.twistedCurrentX`. -/
theorem twistedCurrentX_def (i : ι) (r : ℕ) :
    twistedCurrentX R C τ i r =
      loopElem R ((-1 : R) ^ r • TauCeti.serreF R C i - TauCeti.serreE R C (τ i)) r := rfl

/-- At degree `0`, `twistedCurrentX` equals `loopElem R (flatGen R C τ i) 0`. -/
theorem twistedCurrentX_zero (i : ι) :
    twistedCurrentX R C τ i 0 = loopElem R (flatGen R C τ i) 0 := by
  rw [twistedCurrentX_def, flatGen_def]
  simp

/-- `twistedCurrentX R C τ i r` belongs to `quasiSplitCurrentSubalgebra R C τ hτ`. -/
theorem twistedCurrentX_mem_quasiSplitCurrentSubalgebra (hτ : IsDiagramInvolution C τ)
    (i : ι) (r : ℕ) :
    twistedCurrentX R C τ i r ∈ quasiSplitCurrentSubalgebra R C τ hτ := by
  rw [mem_quasiSplitCurrentSubalgebra_iff, twistedCurrentX, twistedCurrentInvolution_loopElem,
    ← loopElem_smul]
  congr 1
  simp only [map_sub, map_smul, chevalleyInvolution_serreF, chevalleyInvolution_serreE,
    hτ.tau_apply_tau, smul_sub, smul_neg, neg_neg, smul_smul, ← mul_pow, mul_neg_one, one_pow,
    one_smul]
  abel

/-- Twisted current Cartan generators commute pairwise. -/
@[simp] theorem lie_twistedCurrentXi_twistedCurrentXi (i j : ι) (r s : ℕ) :
    ⁅twistedCurrentXi R C τ i r, twistedCurrentXi R C τ j s⁆ = 0 := by
  simp [twistedCurrentXi, lie_sub, sub_lie, TauCeti.lie_serreH_serreH]

/-- Lie bracket between `twistedCurrentXi R C τ i r` and `twistedCurrentX R C τ j s`. -/
theorem lie_twistedCurrentXi_twistedCurrentX (hτ : IsDiagramInvolution C τ)
    (i j : ι) (r s : ℕ) :
    ⁅twistedCurrentXi R C τ i r, twistedCurrentX R C τ j s⁆ =
      ((C i j : R) - (-1 : R) ^ r * (C (τ i) j : R)) • twistedCurrentX R C τ j (r + s) := by
  rw [twistedCurrentXi, twistedCurrentX, loopElem_bracket, twistedCurrentX, ← loopElem_smul]
  congr 1
  have hsq : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  simp only [lie_sub, sub_lie, lie_smul, smul_lie, TauCeti.lie_serreH_serreF,
    TauCeti.lie_serreH_serreE, ← Int.cast_smul_eq_zsmul R, hτ.cartan_tau_apply,
    ← hτ.cartan_tau_left, smul_neg, smul_sub, sub_smul, smul_smul, pow_add]
  have hF :
      -(((-1 : R) ^ s * (C (τ i) j : R)) • TauCeti.serreF R C j) -
          -(((-1 : R) ^ s * ((-1 : R) ^ r * (C i j : R))) • TauCeti.serreF R C j) =
        (((C i j : R) - (-1 : R) ^ r * (C (τ i) j : R)) * ((-1 : R) ^ r * (-1 : R) ^ s)) •
          TauCeti.serreF R C j := by
    rw [sub_neg_eq_add, ← neg_smul, ← add_smul]
    congr 1
    calc
      -((-1 : R) ^ s * (C (τ i) j : R)) + (-1 : R) ^ s * ((-1 : R) ^ r * (C i j : R))
          = (C i j : R) * ((-1 : R) ^ r * (-1 : R) ^ s) -
              ((-1 : R) ^ r * (-1 : R) ^ r) * ((-1 : R) ^ s * (C (τ i) j : R)) := by
            rw [hsq, one_mul]; ring
      _ = ((C i j : R) - (-1 : R) ^ r * (C (τ i) j : R)) * ((-1 : R) ^ r * (-1 : R) ^ s) := by
            ring
  rw [hF, ← sub_smul, ← smul_smul, ← smul_sub]

end QuasiSplit

/-! ### Compiled positive and negative witnesses -/

section Witnesses

private def eMat (p q : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun a b => if a = p ∧ b = q then 1 else 0

private lemma eMat_mul (p q r s : Fin 4) :
    eMat p q * eMat r s = if q = r then eMat p s else 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hqr : q = r <;> by_cases hap : a = p <;> by_cases hbs : b = s <;>
      simp [eMat, hqr, hap, hbs]
  · intro k _ hkq; simp [eMat, hkq]
  · intro h; exact absurd (Finset.mem_univ q) h

private def sl4E (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := eMat i.castSucc i.succ

private def sl4F (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := eMat i.succ i.castSucc

private def sl4H (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ :=
  eMat i.castSucc i.castSucc - eMat i.succ i.succ

private lemma sl4_isSerreSystem :
    let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
    TauCeti.IsSerreSystem ℚ (CartanMatrix.A 3) sl4H sl4E sl4F := by
  let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
  refine
    { lie_H_H := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [LieRing.of_associative_ring_bracket, sl4H, sub_mul, mul_sub, eMat_mul]
      lie_E_F_self := fun i => by
        fin_cases i <;>
          simp [LieRing.of_associative_ring_bracket, sl4E, sl4F, sl4H, eMat_mul]
      lie_E_F_of_ne := fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp_all [LieRing.of_associative_ring_bracket, sl4E, sl4F, eMat_mul]
      lie_H_E := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [LieRing.of_associative_ring_bracket, sl4H, sl4E, CartanMatrix.A,
            sub_mul, mul_sub, eMat_mul, ← two_smul ℤ]
      lie_H_F := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [LieRing.of_associative_ring_bracket, sl4H, sl4F, CartanMatrix.A,
            sub_mul, mul_sub, eMat_mul, two_smul] <;> abel
      ad_pow_lie_E_E := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [CartanMatrix.A, ad_apply, LieRing.of_associative_ring_bracket, sl4E, eMat_mul]
      ad_pow_lie_F_F := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [CartanMatrix.A, ad_apply, LieRing.of_associative_ring_bracket, sl4F, eMat_mul] }

/-- Positive witness on type `AIII₃` over `ℚ`: `twistedCurrentX` at node `0` and degree `0`
belongs to `quasiSplitCurrentSubalgebra` and is nonzero. -/
theorem typeAIII_three_current_witness :
    twistedCurrentX ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) 0 0 ∈
        quasiSplitCurrentSubalgebra ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3)
          (typeAIII_isDiagramInvolution 3) ∧
      twistedCurrentX ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) 0 0 ≠ 0 := by
  refine ⟨twistedCurrentX_mem_quasiSplitCurrentSubalgebra ℚ _ _ _ 0 0, ?_⟩
  intro hzero
  rw [twistedCurrentX_zero] at hzero
  have hfin := congrArg (LoopAlgebra.toFinsupp ℚ ℕ (Matrix.ToLieAlgebra ℚ (CartanMatrix.A 3))) hzero
  rw [toFinsupp_loopElem, map_zero] at hfin
  have heval := congrArg (fun f : ℕ →₀ Matrix.ToLieAlgebra ℚ (CartanMatrix.A 3) => f 0) hfin
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at heval
  exact typeAIII_three_witness.2.2.2.2.2 heval

/-- Negative witness on type `AIII₃` over `ℚ`: the pure-degree raising generator `t^1 ⊗ E_0`
does not lie in `quasiSplitLoopSubalgebra`. -/
theorem loopElem_serreE_one_notMem_quasiSplitLoopSubalgebra :
    loopElem ℚ (TauCeti.serreE ℚ (CartanMatrix.A 3) 0) (1 : ℤ) ∉
      quasiSplitLoopSubalgebra ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3)
        (typeAIII_isDiagramInvolution 3) := by
  intro hmem
  rw [mem_quasiSplitLoopSubalgebra_iff, twistedLoopInvolution_loopElem] at hmem
  have hfin := congrArg (LoopAlgebra.toFinsupp ℚ ℤ (Matrix.ToLieAlgebra ℚ (CartanMatrix.A 3))) hmem
  simp only [toFinsupp_loopElem] at hfin
  have heval := congrArg (fun f : ℤ →₀ Matrix.ToLieAlgebra ℚ (CartanMatrix.A 3) => f (1 : ℤ)) hfin
  simp only [Finsupp.single_apply] at heval
  have hne : (-1 : ℤ) ≠ 1 := by decide
  simp only [hne, ↓reduceIte] at heval
  let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
  have hne0 : sl4E 0 ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [sl4E, eMat] at h01
  exact TauCeti.serreE_ne_zero sl4_isSerreSystem hne0 heval.symm

end Witnesses

end LieAlgebra
