/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.IndefiniteUnitaryGroup
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Bargmann–Fock Realization for $(\mathrm{U}(p, q), \mathrm{U}(r, s))$

This module constructs the algebraic Bargmann–Fock oscillator realization of the reductive dual
pair $(\mathrm{U}(p, q), \mathrm{U}(r, s))$ inside `WeylAlgebra ℂ (ModeIndex p q r s)` and on
the canonical Fischer–Fock space `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ` under standard
Lean axioms:

1. **Bogoliubov mode-swap equivalence, Weyl adjoint, and Fischer–Fock representation**:
   `UnitaryHoweDuality.ModeIndex`, `UnitaryHoweDuality.modeIsPositive`,
   `UnitaryHoweDuality.bogoliubovDualPairEquiv`, the conjugate-linear Weyl adjoint
   `UnitaryHoweDuality.weylAdjoint`, the faithful representation `UnitaryHoweDuality.fockRep`
   on `MvPolynomial.FischerSpace`, and `UnitaryHoweDuality.fockUnitaryEquiv`.
2. **Commuting dual-pair Lie homomorphisms and Hermiticity**:
   `UnitaryHoweDuality.weilLieHomPQ` and `UnitaryHoweDuality.weilLieHomRS`, explicit block matrix
   unit formulas, mutual commutativity `UnitaryHoweDuality.commute_weilLieHomPQ_weilLieHomRS`,
   and contravariant Hermiticity with respect to `UnitaryHoweDuality.sigConjLieInvolution`
   (`UnitaryHoweDuality.weilLieHomPQ_sigConjLieInvolution`,
   `UnitaryHoweDuality.inner_fockRep_weilLieHomPQ_contravariant`).
3. **Central and Capelli–Casimir identity**: equality of central elements
   `UnitaryHoweDuality.centralPQ_eq_centralRS` and the exact quadratic Casimir difference
   `UnitaryHoweDuality.casimirPQ_sub_casimirRS`:
   $\Omega_{\mathrm{PQ}} - \Omega_{\mathrm{RS}} =
   \frac{(p + q)(r + s)((r + s) - (p + q))}{4} \cdot 1$.
4. **Compact unitary group action**: the unitary Fock action
   `UnitaryHoweDuality.compactDualPairFockAction` of
   $(\mathrm{U}(p) \times \mathrm{U}(q)) \times (\mathrm{U}(r) \times \mathrm{U}(s))$
   preserving particle-number sectors `UnitaryHoweDuality.particleSector`.

## Main declarations

* `UnitaryHoweDuality.ModeIndex`, `UnitaryHoweDuality.modeIsPositive`,
  `UnitaryHoweDuality.bogoliubovDualPairEquiv`, `UnitaryHoweDuality.weylAdjoint`,
  `UnitaryHoweDuality.fockRep`, `UnitaryHoweDuality.fockUnitaryEquiv`,
  `UnitaryHoweDuality.totalNumberOp`, `UnitaryHoweDuality.particleSector`.
* `UnitaryHoweDuality.weilLieHomPQ`, `UnitaryHoweDuality.weilLieHomRS`,
  `UnitaryHoweDuality.commute_weilLieHomPQ_weilLieHomRS`,
  `UnitaryHoweDuality.weilLieHomPQ_sigConjLieInvolution`,
  `UnitaryHoweDuality.weilLieHomRS_sigConjLieInvolution`,
  `UnitaryHoweDuality.inner_fockRep_weilLieHomPQ_contravariant`,
  `UnitaryHoweDuality.inner_fockRep_weilLieHomRS_contravariant`.
* `UnitaryHoweDuality.centralPQ`, `UnitaryHoweDuality.centralRS`,
  `UnitaryHoweDuality.centralPQ_eq_centralRS`, `UnitaryHoweDuality.casimirPQ`,
  `UnitaryHoweDuality.casimirRS`, `UnitaryHoweDuality.casimirPQ_sub_casimirRS`.
* `UnitaryHoweDuality.compactDualPairMatrix`, `UnitaryHoweDuality.compactDualPairFockAction`.
* `UnitaryHoweDuality.witness_oscillator_casimir_u21_u10`.
-/

public section

open Matrix LieAlgebra WeylAlgebra
open scoped ComplexConjugate InnerProductSpace Matrix

namespace UnitaryHoweDuality

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Mode Index and Bogoliubov Dual-Pair Automorphism -/

section Bogoliubov

/-- Mode index set `(Fin p ⊕ Fin q) × (Fin r ⊕ Fin s)` for the Bargmann–Fock realization of
$(\mathrm{U}(p, q), \mathrm{U}(r, s))$. -/
abbrev ModeIndex (p q r s : ℕ) : Type := (Fin p ⊕ Fin q) × (Fin r ⊕ Fin s)

/-- Signature parity indicator on `ModeIndex p q r s`: `true` on `(+, +)` and `(-, -)` blocks,
`false` on `(+, -)` and `(-, +)` blocks. -/
def modeIsPositive (p q r s : ℕ) (m : ModeIndex p q r s) : Bool :=
  match m.1, m.2 with
  | .inl _, .inl _ => true
  | .inr _, .inr _ => true
  | _, _ => false

/-- Definitional unfolding of `UnitaryHoweDuality.modeIsPositive`. -/
theorem modeIsPositive_def (p q r s : ℕ) (m : ModeIndex p q r s) :
    modeIsPositive p q r s m = match m.1, m.2 with
      | .inl _, .inl _ => true
      | .inr _, .inr _ => true
      | _, _ => false := by
  rfl

@[simp, grind =] theorem modeIsPositive_inl_inl {p q r s : ℕ} (i : Fin p) (α : Fin r) :
    modeIsPositive p q r s (.inl i, .inl α) = true := by rfl

@[simp, grind =] theorem modeIsPositive_inr_inr {p q r s : ℕ} (j : Fin q) (β : Fin s) :
    modeIsPositive p q r s (.inr j, .inr β) = true := by rfl

@[simp, grind =] theorem modeIsPositive_inl_inr {p q r s : ℕ} (i : Fin p) (β : Fin s) :
    modeIsPositive p q r s (.inl i, .inr β) = false := by rfl

@[simp, grind =] theorem modeIsPositive_inr_inl {p q r s : ℕ} (j : Fin q) (α : Fin r) :
    modeIsPositive p q r s (.inr j, .inl α) = false := by rfl

private lemma weyl_comm_of_ne {σ : Type*} {m₁ m₂ : σ} (hne : m₁ ≠ m₂) :
    X ℂ m₁ * X ℂ m₂ = X ℂ m₂ * X ℂ m₁ ∧
    D ℂ m₁ * D ℂ m₂ = D ℂ m₂ * D ℂ m₁ ∧
    D ℂ m₁ * X ℂ m₂ = X ℂ m₂ * D ℂ m₁ ∧
    X ℂ m₁ * D ℂ m₂ = D ℂ m₂ * X ℂ m₁ :=
  ⟨X_mul_X m₁ m₂, D_mul_D m₁ m₂, D_mul_X_of_ne hne, (D_mul_X_of_ne hne.symm).symm⟩

private theorem isWeylPair_bogoliubov (p q r s : ℕ) (sgn : ℂ) (hsgn : sgn * sgn = 1) :
    IsWeylPair
      (fun m : ModeIndex p q r s ↦ if modeIsPositive p q r s m then X ℂ m else sgn • D ℂ m)
      (fun m : ModeIndex p q r s ↦ if modeIsPositive p q r s m then D ℂ m else (-sgn) • X ℂ m) := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m₁ m₂ ↦ ?_, fun m₁ m₂ hne ↦ ?_, fun m ↦ ?_⟩
  · by_cases heq : m₁ = m₂
    · subst heq; rfl
    · obtain ⟨hXX, hDD, hDX, hXD⟩ := weyl_comm_of_ne heq
      cases h₁ : modeIsPositive p q r s m₁ <;> cases h₂ : modeIsPositive p q r s m₂ <;>
        simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, smul_mul_assoc, mul_smul_comm,
          smul_smul, hXX, hDD, hDX, hXD]
  · by_cases heq : m₁ = m₂
    · subst heq; rfl
    · obtain ⟨hXX, hDD, hDX, hXD⟩ := weyl_comm_of_ne heq
      cases h₁ : modeIsPositive p q r s m₁ <;> cases h₂ : modeIsPositive p q r s m₂ <;>
        simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, smul_mul_assoc, mul_smul_comm,
          smul_smul, neg_mul, mul_neg, neg_neg, hXX, hDD, hDX, hXD]
  · obtain ⟨hXX, hDD, hDX, hXD⟩ := weyl_comm_of_ne hne
    cases h₁ : modeIsPositive p q r s m₁ <;> cases h₂ : modeIsPositive p q r s m₂ <;>
      simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, smul_mul_assoc, mul_smul_comm,
        smul_smul, neg_mul, mul_neg, hsgn, hXX, hDD, hDX, hXD]
  · cases hm : modeIsPositive p q r s m
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul,
        neg_mul, mul_neg, hsgn, neg_one_smul]
      rw [D_mul_X_self, neg_add, neg_add_cancel_right]
    · simp only [hm, ↓reduceIte]; exact eq_add_of_sub_eq' (D_mul_X_sub_X_mul_D_self m)

private noncomputable def bogoliubovFwdHom (p q r s : ℕ) :
    WeylAlgebra ℂ (ModeIndex p q r s) →ₐ[ℂ] WeylAlgebra ℂ (ModeIndex p q r s) :=
  lift ℂ ⟨(fun m ↦ if modeIsPositive p q r s m then X ℂ m else D ℂ m,
      fun m ↦ if modeIsPositive p q r s m then D ℂ m else -X ℂ m), by
    simpa [one_smul, neg_smul] using isWeylPair_bogoliubov p q r s 1 (mul_one 1)⟩

private noncomputable def bogoliubovBwdHom (p q r s : ℕ) :
    WeylAlgebra ℂ (ModeIndex p q r s) →ₐ[ℂ] WeylAlgebra ℂ (ModeIndex p q r s) :=
  lift ℂ ⟨(fun m ↦ if modeIsPositive p q r s m then X ℂ m else -D ℂ m,
      fun m ↦ if modeIsPositive p q r s m then D ℂ m else X ℂ m), by
    simpa [neg_smul, one_smul] using isWeylPair_bogoliubov p q r s (-1) (by ring)⟩

/-- The Bogoliubov dual-pair automorphism on `WeylAlgebra ℂ (ModeIndex p q r s)` sending
$(X_m, D_m) \mapsto (D_m, -X_m)$ on negative-signature modes `(+, -)` and `(-, +)` while
fixing `(+, +)` and `(-, -)` modes. -/
noncomputable def bogoliubovDualPairEquiv (p q r s : ℕ) :
    WeylAlgebra ℂ (ModeIndex p q r s) ≃ₐ[ℂ] WeylAlgebra ℂ (ModeIndex p q r s) :=
  AlgEquiv.ofAlgHom (bogoliubovFwdHom p q r s) (bogoliubovBwdHom p q r s)
    (algHom_ext
      (fun m ↦ by
        cases h : modeIsPositive p q r s m <;> simp [bogoliubovFwdHom, bogoliubovBwdHom, h])
      (fun m ↦ by
        cases h : modeIsPositive p q r s m <;> simp [bogoliubovFwdHom, bogoliubovBwdHom, h]))
    (algHom_ext
      (fun m ↦ by
        cases h : modeIsPositive p q r s m <;> simp [bogoliubovFwdHom, bogoliubovBwdHom, h])
      (fun m ↦ by
        cases h : modeIsPositive p q r s m <;> simp [bogoliubovFwdHom, bogoliubovBwdHom, h]))

@[simp] theorem bogoliubovDualPairEquiv_X (p q r s : ℕ) (m : ModeIndex p q r s) :
    bogoliubovDualPairEquiv p q r s (X ℂ m) =
      if modeIsPositive p q r s m then X ℂ m else D ℂ m := by
  simp [bogoliubovDualPairEquiv, bogoliubovFwdHom]

@[simp] theorem bogoliubovDualPairEquiv_D (p q r s : ℕ) (m : ModeIndex p q r s) :
    bogoliubovDualPairEquiv p q r s (D ℂ m) =
      if modeIsPositive p q r s m then D ℂ m else -X ℂ m := by
  simp [bogoliubovDualPairEquiv, bogoliubovFwdHom]

@[simp] theorem bogoliubovDualPairEquiv_symm_X (p q r s : ℕ) (m : ModeIndex p q r s) :
    (bogoliubovDualPairEquiv p q r s).symm (X ℂ m) =
      if modeIsPositive p q r s m then X ℂ m else -D ℂ m := by
  simp [bogoliubovDualPairEquiv, bogoliubovBwdHom]

@[simp] theorem bogoliubovDualPairEquiv_symm_D (p q r s : ℕ) (m : ModeIndex p q r s) :
    (bogoliubovDualPairEquiv p q r s).symm (D ℂ m) =
      if modeIsPositive p q r s m then D ℂ m else X ℂ m := by
  simp [bogoliubovDualPairEquiv, bogoliubovBwdHom]

end Bogoliubov

/-! ### 1b. Weyl Adjoint, Fischer–Fock Representation, and Unitary Action -/

section WeylAdjointAndFock

private def weylAdjointF (σ : Type*) : ℂ →+* (WeylAlgebra ℂ σ)ᵐᵒᵖ where
  toFun c := MulOpposite.op (algebraMap ℂ (WeylAlgebra ℂ σ) (star c))
  map_one' := by simp
  map_mul' a b := by rw [← MulOpposite.op_mul, ← map_mul, ← star_mul]
  map_zero' := by simp
  map_add' a b := by simp

private noncomputable def weylAdjointG (σ : Type*) :
    FreeMonoid (σ ⊕ σ) →* (WeylAlgebra ℂ σ)ᵐᵒᵖ :=
  FreeMonoid.lift (Sum.elim (fun m ↦ MulOpposite.op (D ℂ m)) (fun m ↦ MulOpposite.op (X ℂ m)))

private lemma weylAdjointComm (σ : Type*) (c : ℂ) (y : FreeMonoid (σ ⊕ σ)) :
    Commute (weylAdjointF σ c) (weylAdjointG σ y) :=
  MulOpposite.commute_op.mpr (Algebra.commutes (star c) (weylAdjointG σ y).unop)

private noncomputable def weylAdjointBase (σ : Type*) :
    FreeAlgebra ℂ (σ ⊕ σ) →+* (WeylAlgebra ℂ σ)ᵐᵒᵖ :=
  (MonoidAlgebra.liftNCRingHom (weylAdjointF σ) (weylAdjointG σ) (weylAdjointComm σ)).comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := σ ⊕ σ)).toRingEquiv.toRingHom

private lemma weylAdjointBase_ι (σ : Type*) (s : σ ⊕ σ) :
    weylAdjointBase σ (FreeAlgebra.ι ℂ s) = weylAdjointG σ (FreeMonoid.of s) := by
  change MonoidAlgebra.liftNCRingHom (weylAdjointF σ) (weylAdjointG σ) (weylAdjointComm σ)
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := σ ⊕ σ) (FreeAlgebra.ι ℂ s)) = _
  erw [FreeAlgebra.lift_ι_apply]
  change MonoidAlgebra.liftNCRingHom (weylAdjointF σ) (weylAdjointG σ) (weylAdjointComm σ)
      (MonoidAlgebra.single (FreeMonoid.of s) (1 : ℂ)) = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]

private lemma weylAdjointAux_rel (σ : Type*) ⦃u v : FreeAlgebra ℂ (σ ⊕ σ)⦄
    (h : WeylAlgebra.Rel ℂ σ u v) : weylAdjointBase σ u = weylAdjointBase σ v := by
  induction h with
  | x_comm i j =>
    simp only [map_mul, weylAdjointBase_ι]; dsimp only [weylAdjointG]
    simp only [FreeMonoid.lift_eval_of, Sum.elim_inl]
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, D_mul_D]
  | d_comm i j =>
    simp only [map_mul, weylAdjointBase_ι]; dsimp only [weylAdjointG]
    simp only [FreeMonoid.lift_eval_of, Sum.elim_inr]
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, X_mul_X]
  | d_x_comm hij =>
    simp only [map_mul, weylAdjointBase_ι]; dsimp only [weylAdjointG]
    simp only [FreeMonoid.lift_eval_of, Sum.elim_inr, Sum.elim_inl]
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, D_mul_X_of_ne hij.symm]
  | d_x_self i =>
    simp only [map_add, map_mul, map_one, weylAdjointBase_ι]; dsimp only [weylAdjointG]
    simp only [FreeMonoid.lift_eval_of, Sum.elim_inr, Sum.elim_inl]
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, D_mul_X_self, MulOpposite.op_add,
      MulOpposite.op_one, add_comm]

private noncomputable def weylAdjointAux (σ : Type*) :
    WeylAlgebra ℂ σ →+* (WeylAlgebra ℂ σ)ᵐᵒᵖ :=
  RingQuot.lift ⟨weylAdjointBase σ, @weylAdjointAux_rel σ⟩

private lemma weylAdjointAux_mk (σ : Type*) (x : FreeAlgebra ℂ (σ ⊕ σ)) :
    weylAdjointAux σ (RingQuot.mkAlgHom ℂ (WeylAlgebra.Rel ℂ σ) x) = weylAdjointBase σ x := by
  erw [RingHom.congr_fun (RingQuot.mkAlgHom_coe ℂ (WeylAlgebra.Rel ℂ σ)) x]
  change (RingQuot.lift ⟨weylAdjointBase σ, @weylAdjointAux_rel σ⟩)
      (RingQuot.mkRingHom (WeylAlgebra.Rel ℂ σ) x) = _
  rw [RingQuot.lift_mkRingHom_apply]

private lemma weylAdjointAux_smul (σ : Type*) (c : ℂ) (w : WeylAlgebra ℂ σ) :
    weylAdjointAux σ (c • w) = MulOpposite.op (algebraMap ℂ (WeylAlgebra ℂ σ) (star c)) *
      weylAdjointAux σ w := by
  rw [Algebra.smul_def, map_mul]; congr 1
  have halg : algebraMap ℂ (WeylAlgebra ℂ σ) c =
      RingQuot.mkAlgHom ℂ (WeylAlgebra.Rel ℂ σ) (algebraMap ℂ _ c) :=
    (AlgHom.commutes (RingQuot.mkAlgHom ℂ (WeylAlgebra.Rel ℂ σ)) c).symm
  rw [halg, weylAdjointAux_mk]
  change MonoidAlgebra.liftNCRingHom (weylAdjointF σ) (weylAdjointG σ) (weylAdjointComm σ)
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := σ ⊕ σ) (algebraMap ℂ _ c)) = _
  rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  change (MonoidAlgebra.liftNCRingHom (weylAdjointF σ) (weylAdjointG σ) (weylAdjointComm σ))
      (c • (MonoidAlgebra.lsingle (R := ℂ) (1 : FreeMonoid (σ ⊕ σ)) (1 : ℂ))) = _
  rw [← map_smul, smul_eq_mul, mul_one, MonoidAlgebra.lsingle_apply,
    MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]; rfl

/-- Canonical conjugate-linear involutive anti-automorphism `w ↦ w*` on `WeylAlgebra ℂ σ`
exchanging `X ℂ m` and `D ℂ m`, defined as a `starRingEnd ℂ`-semilinear map without
polluting global `Star` typeclasses. -/
noncomputable def weylAdjoint (σ : Type*) :
    WeylAlgebra ℂ σ →ₛₗ[starRingEnd ℂ] WeylAlgebra ℂ σ where
  toFun w := (weylAdjointAux σ w).unop
  map_add' a b := by rw [map_add, MulOpposite.unop_add]
  map_smul' c w := by
    rw [weylAdjointAux_smul, MulOpposite.unop_mul, MulOpposite.unop_op,
      Complex.star_def, ← Algebra.commutes, ← Algebra.smul_def]

@[simp, grind =] theorem weylAdjoint_X (σ : Type*) (m : σ) :
    weylAdjoint σ (X ℂ m) = D ℂ m := by
  change (weylAdjointAux σ (X ℂ m)).unop = D ℂ m
  rw [X_def, weylAdjointAux_mk, weylAdjointBase_ι]
  dsimp only [weylAdjointG]; simp [FreeMonoid.lift_eval_of]

@[simp, grind =] theorem weylAdjoint_D (σ : Type*) (m : σ) :
    weylAdjoint σ (D ℂ m) = X ℂ m := by
  change (weylAdjointAux σ (D ℂ m)).unop = X ℂ m
  rw [D_def, weylAdjointAux_mk, weylAdjointBase_ι]
  dsimp only [weylAdjointG]; simp [FreeMonoid.lift_eval_of]

@[simp] theorem weylAdjoint_one (σ : Type*) : weylAdjoint σ 1 = 1 := by
  change (weylAdjointAux σ 1).unop = 1; rw [map_one, MulOpposite.unop_one]

@[simp] theorem weylAdjoint_mul (σ : Type*) (a b : WeylAlgebra ℂ σ) :
    weylAdjoint σ (a * b) = weylAdjoint σ b * weylAdjoint σ a := by
  change (weylAdjointAux σ (a * b)).unop = (weylAdjointAux σ b).unop * (weylAdjointAux σ a).unop
  rw [map_mul, MulOpposite.unop_mul]

@[simp] theorem weylAdjoint_algebraMap (σ : Type*) (c : ℂ) :
    weylAdjoint σ (algebraMap ℂ (WeylAlgebra ℂ σ) c) =
      algebraMap ℂ (WeylAlgebra ℂ σ) (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, (weylAdjoint σ).map_smulₛₗ, weylAdjoint_one,
    Algebra.algebraMap_eq_smul_one, Complex.star_def]

@[simp] theorem weylAdjoint_involutive (σ : Type*) (w : WeylAlgebra ℂ σ) :
    weylAdjoint σ (weylAdjoint σ w) = w := by
  induction w using induction_on with
  | halg _ => simp
  | hX _ => simp
  | hD _ => simp
  | hadd _ _ ha hb => simp [map_add, ha, hb]
  | hmul _ _ ha hb => simp [weylAdjoint_mul, ha, hb]

/-- The Bargmann–Fock representation of `WeylAlgebra ℂ σ` on the canonical
`MvPolynomial.FischerSpace σ ℂ` carrier. -/
noncomputable def fockRep (σ : Type*) :
    WeylAlgebra ℂ σ →ₐ[ℂ] (MvPolynomial.FischerSpace σ ℂ →ₗ[ℂ] MvPolynomial.FischerSpace σ ℂ) where
  toFun w :=
    MvPolynomial.FischerSpace.equiv.toLinearMap.comp
      ((toPolynomialEndAlgHom ℂ σ w).comp MvPolynomial.FischerSpace.equiv.symm.toLinearMap)
  map_one' := by
    ext P; simp [map_one, MvPolynomial.FischerSpace.equiv_apply,
      MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.toFischer_ofFischer]
  map_mul' a b := by
    ext P; simp [map_mul, MvPolynomial.FischerSpace.equiv_apply,
      MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.ofFischer_toFischer]
  map_zero' := by ext P; simp
  map_add' a b := by ext P; simp [map_add]
  commutes' c := by
    ext P; simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.FischerSpace.equiv_apply,
      MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.toFischer_ofFischer]

theorem ofFischer_fockRep (σ : Type*) (w : WeylAlgebra ℂ σ)
    (P : MvPolynomial.FischerSpace σ ℂ) :
    (fockRep σ w P).ofFischer = toPolynomialEndAlgHom ℂ σ w P.ofFischer := by
  simp [fockRep, MvPolynomial.FischerSpace.equiv_apply, MvPolynomial.FischerSpace.equiv_symm_apply,
    MvPolynomial.FischerSpace.ofFischer_toFischer]

@[simp] theorem fockRep_X (σ : Type*) (i : σ) (P : MvPolynomial.FischerSpace σ ℂ) :
    fockRep σ (X ℂ i) P = MvPolynomial.FischerSpace.toFischer (MvPolynomial.X i * P.ofFischer) := by
  apply MvPolynomial.FischerSpace.ofFischer_injective
  rw [ofFischer_fockRep, MvPolynomial.FischerSpace.ofFischer_toFischer,
    ← ofMvPolynomialX_X, toPolynomialEndAlgHom_ofMvPolynomialX, LinearMap.mulLeft_apply]

@[simp] theorem fockRep_D (σ : Type*) (i : σ) (P : MvPolynomial.FischerSpace σ ℂ) :
    fockRep σ (D ℂ i) P =
      MvPolynomial.FischerSpace.toFischer (MvPolynomial.pderiv i P.ofFischer) := by
  apply MvPolynomial.FischerSpace.ofFischer_injective
  rw [ofFischer_fockRep, MvPolynomial.FischerSpace.ofFischer_toFischer,
    toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply]

theorem fockRep_injective (σ : Type*) : Function.Injective (fockRep σ) := by
  intro w₁ w₂ h
  apply toPolynomialEndAlgHom_injective ℂ σ
  refine LinearMap.ext fun p ↦ ?_
  have hp := congrArg (fun f ↦ (f (MvPolynomial.FischerSpace.toFischer p)).ofFischer) h
  simpa [ofFischer_fockRep, MvPolynomial.FischerSpace.ofFischer_toFischer] using hp

private lemma fischerInner_X_mul_left (σ : Type*) (i : σ) (p q : MvPolynomial σ ℂ) :
    MvPolynomial.fischerInner (MvPolynomial.X i * p) q =
      MvPolynomial.fischerInner p (MvPolynomial.pderiv i q) := by
  rw [MvPolynomial.fischerInner_eq_fischerBilin_map_conj,
    MvPolynomial.fischerInner_eq_fischerBilin_map_conj,
    ← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin,
    ← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin,
    map_mul, MvPolynomial.map_X, mul_comm (MvPolynomial.X i), MvPolynomial.diffOp_mul]
  change MvPolynomial.constantCoeff ((MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) p))
      (MvPolynomial.diffOp (MvPolynomial.X i) q)) = _
  rw [MvPolynomial.diffOp_X]; rfl

theorem inner_fockRep_left (σ : Type*) (w : WeylAlgebra ℂ σ)
    (P Q : MvPolynomial.FischerSpace σ ℂ) :
    ⟪fockRep σ w P, Q⟫_ℂ = ⟪P, fockRep σ (weylAdjoint σ w) Q⟫_ℂ := by
  induction w using induction_on generalizing P Q with
  | halg c =>
    rw [weylAdjoint_algebraMap, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, inner_smul_left, inner_smul_right, Complex.star_def]
  | hX i =>
    rw [fockRep_X, weylAdjoint_X, fockRep_D, ← MvPolynomial.FischerSpace.toFischer_ofFischer Q,
      ← MvPolynomial.FischerSpace.toFischer_ofFischer P]
    simp only [MvPolynomial.FischerSpace.inner_toFischer,
      MvPolynomial.FischerSpace.ofFischer_toFischer]
    exact fischerInner_X_mul_left σ i P.ofFischer Q.ofFischer
  | hD i =>
    rw [fockRep_D, weylAdjoint_D, fockRep_X, ← MvPolynomial.FischerSpace.toFischer_ofFischer Q,
      ← MvPolynomial.FischerSpace.toFischer_ofFischer P]
    simp only [MvPolynomial.FischerSpace.inner_toFischer,
      MvPolynomial.FischerSpace.ofFischer_toFischer]
    rw [← MvPolynomial.fischerInner_conj_symm (MvPolynomial.pderiv i P.ofFischer) Q.ofFischer,
      ← MvPolynomial.fischerInner_conj_symm P.ofFischer (MvPolynomial.X i * Q.ofFischer),
      fischerInner_X_mul_left]
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, ha, hb]
  | hmul a b ha hb =>
    simp only [map_mul, mul_apply_eq_comp, weylAdjoint_mul, ha, hb]

theorem inner_fockRep_right (σ : Type*) (w : WeylAlgebra ℂ σ)
    (P Q : MvPolynomial.FischerSpace σ ℂ) :
    ⟪P, fockRep σ w Q⟫_ℂ = ⟪fockRep σ (weylAdjoint σ w) P, Q⟫_ℂ := by
  rw [inner_fockRep_left, weylAdjoint_involutive]

private lemma isWeylPair_unitary {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) :
    IsWeylPair (fun j : σ ↦ ∑ i : σ, U i j • X ℂ i)
      (fun j : σ ↦ ∑ i : σ, star (U i j) • D ℂ i) := by
  have hcomm : ∀ a b : σ,
      (∑ i : σ, star (U i a) • D ℂ i) * (∑ l : σ, U l b • X ℂ l) =
      (∑ l : σ, U l b • X ℂ l) * (∑ i : σ, star (U i a) • D ℂ i) +
        ((Uᴴ * U) a b) • (1 : WeylAlgebra ℂ σ) := fun a b ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hterm : ∀ i l : σ,
        (star (U i a) * U l b) • (D ℂ i * X ℂ l) =
        (U l b * star (U i a)) • (X ℂ l * D ℂ i) +
          if i = l then (star (U i a) * U i b) • (1 : WeylAlgebra ℂ σ) else 0 := fun i l ↦ by
      by_cases hil : i = l
      · subst hil; simp [D_mul_X_self, smul_add, mul_comm]
      · rw [D_mul_X_of_ne hil, mul_comm (U l b), ite_eq_right_iff.mpr fun h ↦ absurd h hil,
          add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]; rw [Finset.sum_comm]; congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i _ fun hi ↦ absurd (Finset.mem_univ i) hi]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [X_mul_X, smul_comm]
  · simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [D_mul_D, smul_comm]
  · rw [hcomm j k, hU₁, Matrix.one_apply_ne hjk, zero_smul, add_zero]
  · rw [hcomm j j, hU₁, Matrix.one_apply_eq, one_smul]

private noncomputable def weylUnitaryHom {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) :
    WeylAlgebra ℂ σ →ₐ[ℂ] WeylAlgebra ℂ σ :=
  lift ℂ ⟨(fun j ↦ ∑ i, U i j • X ℂ i, fun j ↦ ∑ i, star (U i j) • D ℂ i),
    isWeylPair_unitary U hU₁⟩

private lemma weylUnitaryHom_comp_eq_id {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U V : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hV₁ : Vᴴ * V = 1) (hUV : V * U = 1) :
    (weylUnitaryHom V hV₁).comp (weylUnitaryHom U hU₁) = AlgHom.id ℂ (WeylAlgebra ℂ σ) := by
  refine algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, weylUnitaryHom, lift_X, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum : ∀ k : σ, (∑ i : σ, (U i j * V k i) • X ℂ k) = ((V * U) k j) • X ℂ k :=
      fun k ↦ by rw [← Finset.sum_smul]; congr 1; simp only [Matrix.mul_apply, mul_comm]
    simp_rw [hsum, hUV, Matrix.one_apply]
    rw [Finset.sum_eq_single j _ fun hj ↦ absurd (Finset.mem_univ j) hj]
    · simp
    · intro k _ hkj; simp [hkj]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, weylUnitaryHom, lift_D, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum : ∀ k : σ, (∑ i : σ, (star (U i j) * star (V k i)) • D ℂ k) =
        (star ((V * U) k j)) • D ℂ k := fun k ↦ by
      rw [← Finset.sum_smul]; congr 1; simp only [Matrix.mul_apply, star_sum, star_mul, mul_comm]
    simp_rw [hsum, hUV, Matrix.one_apply]
    rw [Finset.sum_eq_single j _ fun hj ↦ absurd (Finset.mem_univ j) hj]
    · simp
    · intro k _ hkj; simp [hkj]

/-- Weyl algebra automorphism induced by a unitary matrix `U : Matrix σ σ ℂ`. -/
noncomputable def weylUnitaryAlgEquiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    WeylAlgebra ℂ σ ≃ₐ[ℂ] WeylAlgebra ℂ σ :=
  have hU₁' : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hU₂
  AlgEquiv.ofAlgHom (weylUnitaryHom U hU₁) (weylUnitaryHom Uᴴ hU₁')
    (weylUnitaryHom_comp_eq_id Uᴴ U hU₁' hU₁ hU₂)
    (weylUnitaryHom_comp_eq_id U Uᴴ hU₁ hU₁' hU₁)

@[simp] theorem weylUnitaryAlgEquiv_X {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (j : σ) :
    weylUnitaryAlgEquiv U hU₁ hU₂ (X ℂ j) = ∑ i : σ, U i j • X ℂ i := by
  simp [weylUnitaryAlgEquiv, weylUnitaryHom]

@[simp] theorem weylUnitaryAlgEquiv_D {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (j : σ) :
    weylUnitaryAlgEquiv U hU₁ hU₂ (D ℂ j) = ∑ i : σ, star (U i j) • D ℂ i := by
  simp [weylUnitaryAlgEquiv, weylUnitaryHom]

private lemma pderiv_unitary_polynomialAction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (j : σ) (q : MvPolynomial σ ℂ) :
    ∑ i : σ, star (U i j) • MvPolynomial.pderiv i (TauCeti.polynomialAction U q) =
      TauCeti.polynomialAction U (MvPolynomial.pderiv j q) := by
  rw [TauCeti.polynomialAction_eq_linearSubst_transpose]
  simp_rw [MvPolynomial.pderiv_linearSubst, Matrix.transpose_apply, Finset.smul_sum,
    ← MvPolynomial.smul_eq_C_mul, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ l : σ,
      (∑ i : σ, (star (U i j) * U i l) •
        MvPolynomial.linearSubst Uᵀ (MvPolynomial.pderiv l q)) =
      ((Uᴴ * U) j l) • MvPolynomial.linearSubst Uᵀ (MvPolynomial.pderiv l q) := fun l ↦ by
    rw [← Finset.sum_smul]; congr 1
  simp_rw [hterm, hU₁, Matrix.one_apply]
  rw [Finset.sum_eq_single j _ fun hj ↦ absurd (Finset.mem_univ j) hj]
  · simp
  · intro l _ hlj; simp [hlj.symm]

private lemma fischerInner_sum_left {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) (q : MvPolynomial σ ℂ) :
    MvPolynomial.fischerInner (∑ i ∈ s, f i) q = ∑ i ∈ s, MvPolynomial.fischerInner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.fischerInner_zero_left]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, MvPolynomial.fischerInner_add_left, ih]

private lemma fischerInner_sum_right {σ ι : Type*} (s : Finset ι)
    (p : MvPolynomial σ ℂ) (g : ι → MvPolynomial σ ℂ) :
    MvPolynomial.fischerInner p (∑ i ∈ s, g i) = ∑ i ∈ s, MvPolynomial.fischerInner p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.fischerInner_zero_right]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, MvPolynomial.fischerInner_add_right, ih]

private lemma fischerInner_polynomialAction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (p q : MvPolynomial σ ℂ) :
    MvPolynomial.fischerInner (TauCeti.polynomialAction U p) (TauCeti.polynomialAction U q) =
      MvPolynomial.fischerInner p q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.fischerInner_C_left, MvPolynomial.fischerInner_C_left]
    congr 1
    have hev : ∀ r : MvPolynomial σ ℂ, MvPolynomial.constantCoeff r = MvPolynomial.eval 0 r :=
      fun r ↦ congrArg (· r) MvPolynomial.eval_zero.symm
    rw [hev, hev, TauCeti.polynomialAction_eq_linearSubst_transpose,
      MvPolynomial.eval_linearSubst, Matrix.mulVec_zero]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, MvPolynomial.fischerInner_add_left, h₁, h₂]
  | mul_X p j hp =>
    rw [map_mul, TauCeti.polynomialAction_X, Finset.mul_sum, fischerInner_sum_left]
    have hterm : ∀ i : σ,
        MvPolynomial.fischerInner
          (TauCeti.polynomialAction U p * (MvPolynomial.C (U i j) * MvPolynomial.X i))
          (TauCeti.polynomialAction U q) =
        star (U i j) * MvPolynomial.fischerInner (TauCeti.polynomialAction U p)
          (MvPolynomial.pderiv i (TauCeti.polynomialAction U q)) := fun i ↦ by
      rw [← MvPolynomial.smul_eq_C_mul, mul_smul_comm, mul_comm (TauCeti.polynomialAction U p),
        MvPolynomial.fischerInner_smul_left, fischerInner_X_mul_left]
    simp_rw [hterm, ← MvPolynomial.fischerInner_smul_right, ← fischerInner_sum_right,
      pderiv_unitary_polynomialAction U hU₁ j q, hp, ← fischerInner_X_mul_left,
      mul_comm (MvPolynomial.X j)]

/-- Unitary Bargmann–Fock linear isometry equivalence induced by a unitary matrix
`U : Matrix σ σ ℂ`. -/
noncomputable def fockUnitaryEquiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    MvPolynomial.FischerSpace σ ℂ ≃ₗᵢ[ℂ] MvPolynomial.FischerSpace σ ℂ :=
  let mkLin (A : Matrix σ σ ℂ) :
      MvPolynomial.FischerSpace σ ℂ →ₗ[ℂ] MvPolynomial.FischerSpace σ ℂ :=
    MvPolynomial.FischerSpace.equiv.toLinearMap.comp
      ((TauCeti.polynomialAction A).toLinearMap.comp
        MvPolynomial.FischerSpace.equiv.symm.toLinearMap)
  have hinv : ∀ (A B : Matrix σ σ ℂ), B * A = 1 → ∀ P, mkLin B (mkLin A P) = P := by
    intro A B hBA P
    apply MvPolynomial.FischerSpace.ofFischer_injective
    simp only [mkLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MvPolynomial.FischerSpace.equiv_apply, MvPolynomial.FischerSpace.equiv_symm_apply,
      MvPolynomial.FischerSpace.ofFischer_toFischer, AlgHom.toLinearMap_apply,
      ← TauCeti.polynomialAction_mul_apply, hBA, TauCeti.polynomialAction_one, AlgHom.id_apply]
  let e : MvPolynomial.FischerSpace σ ℂ ≃ₗ[ℂ] MvPolynomial.FischerSpace σ ℂ :=
    LinearEquiv.ofLinearMap (mkLin U) (mkLin Uᴴ)
      (LinearMap.ext (hinv Uᴴ U hU₂)) (LinearMap.ext (hinv U Uᴴ hU₁))
  { e with
    norm_map' := fun P ↦ by
      change ‖mkLin U P‖ = ‖P‖
      have hof : (mkLin U P).ofFischer = TauCeti.polynomialAction U P.ofFischer := by
        simp [mkLin, MvPolynomial.FischerSpace.equiv_apply,
          MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.ofFischer_toFischer]
      have hinner : ⟪mkLin U P, mkLin U P⟫_ℂ = ⟪P, P⟫_ℂ := by
        calc ⟪mkLin U P, mkLin U P⟫_ℂ
            = ⟪MvPolynomial.FischerSpace.toFischer (mkLin U P).ofFischer,
                MvPolynomial.FischerSpace.toFischer (mkLin U P).ofFischer⟫_ℂ := by
              rw [MvPolynomial.FischerSpace.toFischer_ofFischer]
          _ = MvPolynomial.fischerInner P.ofFischer P.ofFischer := by
              rw [MvPolynomial.FischerSpace.inner_toFischer, hof,
                fischerInner_polynomialAction U hU₁]
          _ = ⟪P, P⟫_ℂ := by
              rw [← MvPolynomial.FischerSpace.inner_toFischer,
                MvPolynomial.FischerSpace.toFischer_ofFischer]
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner] }

theorem ofFischer_fockUnitaryEquiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (P : MvPolynomial.FischerSpace σ ℂ) :
    (fockUnitaryEquiv U hU₁ hU₂ P).ofFischer = TauCeti.polynomialAction U P.ofFischer := by
  simp [fockUnitaryEquiv, MvPolynomial.FischerSpace.equiv_apply,
    MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.ofFischer_toFischer]

theorem fockUnitaryEquiv_intertwine_fockRep {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : Matrix σ σ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (w : WeylAlgebra ℂ σ)
    (P : MvPolynomial.FischerSpace σ ℂ) :
    fockRep σ (weylUnitaryAlgEquiv U hU₁ hU₂ w) (fockUnitaryEquiv U hU₁ hU₂ P) =
      fockUnitaryEquiv U hU₁ hU₂ (fockRep σ w P) := by
  induction w using induction_on generalizing P with
  | halg c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
      one_apply_eq_self]
  | hX j =>
    apply MvPolynomial.FischerSpace.ofFischer_injective
    rw [weylUnitaryAlgEquiv_X, map_sum, LinearMap.sum_apply, ofFischer_fockUnitaryEquiv,
      fockRep_X, MvPolynomial.FischerSpace.ofFischer_toFischer, map_mul,
      TauCeti.polynomialAction_X, Finset.sum_mul,
      ← MvPolynomial.FischerSpace.equiv_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.FischerSpace.equiv_symm_apply, map_smul, LinearMap.smul_apply, fockRep_X,
      ofFischer_fockUnitaryEquiv, ← MvPolynomial.FischerSpace.equiv_symm_apply, map_smul,
      MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.ofFischer_toFischer,
      MvPolynomial.smul_eq_C_mul, mul_assoc]
  | hD j =>
    apply MvPolynomial.FischerSpace.ofFischer_injective
    rw [weylUnitaryAlgEquiv_D, map_sum, LinearMap.sum_apply, ofFischer_fockUnitaryEquiv,
      fockRep_D, MvPolynomial.FischerSpace.ofFischer_toFischer,
      ← pderiv_unitary_polynomialAction U hU₁ j P.ofFischer,
      ← MvPolynomial.FischerSpace.equiv_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.FischerSpace.equiv_symm_apply, map_smul, LinearMap.smul_apply, fockRep_D,
      ofFischer_fockUnitaryEquiv, ← MvPolynomial.FischerSpace.equiv_symm_apply, map_smul,
      MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.ofFischer_toFischer]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- The total particle-number operator $\sum_i X_i D_i$ in `WeylAlgebra ℂ σ`. -/
noncomputable def totalNumberOp (σ : Type*) [Fintype σ] : WeylAlgebra ℂ σ :=
  ∑ i : σ, X ℂ i * D ℂ i

/-- The degree-`n` homogeneous particle-number subspace of `MvPolynomial.FischerSpace σ ℂ`. -/
noncomputable def particleSector (σ : Type*) (n : ℕ) :
    Submodule ℂ (MvPolynomial.FischerSpace σ ℂ) :=
  (MvPolynomial.homogeneousSubmodule σ ℂ n).map MvPolynomial.FischerSpace.equiv.toLinearMap

theorem mem_particleSector_iff {σ : Type*} {n : ℕ} {P : MvPolynomial.FischerSpace σ ℂ} :
    P ∈ particleSector σ n ↔ P.ofFischer.IsHomogeneous n := by
  simp only [particleSector, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [MvPolynomial.FischerSpace.equiv_apply,
      MvPolynomial.FischerSpace.ofFischer_toFischer] using hp
  · intro h
    refine ⟨P.ofFischer, h, ?_⟩
    simp [MvPolynomial.FischerSpace.equiv_apply, MvPolynomial.FischerSpace.toFischer_ofFischer]

theorem fockRep_totalNumberOp_of_mem_particleSector {σ : Type*} [Fintype σ] {n : ℕ}
    {P : MvPolynomial.FischerSpace σ ℂ} (hP : P ∈ particleSector σ n) :
    fockRep σ (totalNumberOp σ) P = (n : ℂ) • P := by
  apply MvPolynomial.FischerSpace.ofFischer_injective
  rw [totalNumberOp, map_sum, LinearMap.sum_apply,
    ← MvPolynomial.FischerSpace.equiv_symm_apply, map_sum]
  have hsum : (∑ x : σ, MvPolynomial.FischerSpace.equiv.symm (fockRep σ (X ℂ x * D ℂ x) P)) =
      ∑ x : σ, MvPolynomial.X x * MvPolynomial.pderiv x P.ofFischer :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [MvPolynomial.FischerSpace.equiv_symm_apply, map_mul, mul_apply_eq_comp,
        fockRep_D, fockRep_X]
      simp only [MvPolynomial.FischerSpace.ofFischer_toFischer]
  rw [hsum, MvPolynomial.IsHomogeneous.sum_X_mul_pderiv (mem_particleSector_iff.mp hP),
    ← Nat.cast_smul_eq_nsmul ℂ]
  change (n : ℂ) • P.ofFischer = MvPolynomial.FischerSpace.equiv.symm ((n : ℂ) • P)
  rw [map_smul, MvPolynomial.FischerSpace.equiv_symm_apply]

end WeylAdjointAndFock

/-! ### 2. Unshifted Oscillator Dual Pair and Capelli–Casimir Identity -/

section UnshiftedOscillator

private lemma xd_comm_ite {R : Type*} [Ring R] {p q : Prop} [Decidable p] [Decidable q]
    (x1 d1 x2 d2 : R) (hXX : x1 * x2 = x2 * x1) (hDD : d1 * d2 = d2 * d1)
    (h1 : d1 * x2 = x2 * d1 + if p then 1 else 0)
    (h2 : d2 * x1 = x1 * d2 + if q then 1 else 0) :
    x1 * d1 * (x2 * d2) - x2 * d2 * (x1 * d1) =
      (if p then x1 * d2 else 0) - (if q then x2 * d1 else 0) := by
  calc x1 * d1 * (x2 * d2) - x2 * d2 * (x1 * d1)
      = x1 * (d1 * x2) * d2 - x2 * (d2 * x1) * d1 := by noncomm_ring
    _ = x1 * (x2 * d1 + if p then 1 else 0) * d2 -
          x2 * (x1 * d2 + if q then 1 else 0) * d1 := by rw [h1, h2]
    _ = _ := by
      by_cases hp : p <;> by_cases hq : q <;>
        simp only [hp, hq, ↓reduceIte, mul_add, add_mul, mul_one, add_zero, sub_zero, zero_sub,
          sub_self] <;>
        rw [show x1 * (x2 * d1) * d2 = (x1 * x2) * (d1 * d2) by noncomm_ring, hXX, hDD] <;>
        noncomm_ring

private lemma comm_XD_single_left {α β : Type*} [Fintype β] [DecidableEq α] (a b a' b' : α) :
    (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) * (∑ c' : β, X ℂ (a', c') * D ℂ (b', c')) -
      (∑ c' : β, X ℂ (a', c') * D ℂ (b', c')) * (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) =
    (if b = a' then ∑ c : β, X ℂ (a, c) * D ℂ (b', c) else 0) -
      (if b' = a then ∑ c : β, X ℂ (a', c) * D ℂ (b, c) else 0) := by
  classical
  rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => lhs; simp only [Finset.mul_sum]
  conv_lhs => rhs; simp only [Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ c : β,
      (∑ c' : β, X ℂ (a, c) * D ℂ (b, c) * (X ℂ (a', c') * D ℂ (b', c'))) -
        (∑ c' : β, X ℂ (a', c') * D ℂ (b', c') * (X ℂ (a, c) * D ℂ (b, c))) =
      (if b = a' then X ℂ (a, c) * D ℂ (b', c) else 0) -
        (if b' = a then X ℂ (a', c) * D ℂ (b, c) else 0) := fun c ↦ by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ c' : β,
        X ℂ (a, c) * D ℂ (b, c) * (X ℂ (a', c') * D ℂ (b', c')) -
          X ℂ (a', c') * D ℂ (b', c') * (X ℂ (a, c) * D ℂ (b, c)) =
        if c' = c then
          (if b = a' then X ℂ (a, c) * D ℂ (b', c) else 0) -
            (if b' = a then X ℂ (a', c) * D ℂ (b, c) else 0)
        else 0 := fun c' ↦ by
      by_cases hcc : c' = c
      · subst hcc; simp only [↓reduceIte]
        refine xd_comm_ite _ _ _ _ (X_mul_X _ _) (D_mul_D _ _) ?_ ?_
        · by_cases h : b = a'
          · subst h; simp [D_mul_X_self]
          · have hne : (b, c') ≠ (a', c') := fun heq ↦ h (congrArg Prod.fst heq)
            simp [h, D_mul_X_of_ne hne]
        · by_cases h : b' = a
          · subst h; simp [D_mul_X_self]
          · have hne : (b', c') ≠ (a, c') := fun heq ↦ h (congrArg Prod.fst heq)
            simp [h, D_mul_X_of_ne hne]
      · simp only [hcc, ↓reduceIte]
        have hne1 : (b, c) ≠ (a', c') := fun heq ↦ hcc (congrArg Prod.snd heq).symm
        have hne2 : (b', c') ≠ (a, c) := fun heq ↦ hcc (congrArg Prod.snd heq)
        simpa using xd_comm_ite (p := False) (q := False) (X ℂ (a, c)) (D ℂ (b, c))
          (X ℂ (a', c')) (D ℂ (b', c')) (X_mul_X _ _) (D_mul_D _ _)
          (by simpa using D_mul_X_of_ne hne1) (by simpa using D_mul_X_of_ne hne2)
    simp_rw [hinner]
    rw [Finset.sum_eq_single c _ fun hc ↦ absurd (Finset.mem_univ c) hc]
    · simp
    · intro c' _ hcc; simp [hcc]
  simp_rw [hterm, Finset.sum_sub_distrib]
  by_cases h1 : b = a' <;> by_cases h2 : b' = a <;> simp [h1, h2]

private lemma comm_XD_left_right {α β : Type*} [Fintype α] [Fintype β] (a b : α) (c d : β) :
    Commute (∑ x : β, X ℂ (a, x) * D ℂ (b, x)) (∑ y : α, X ℂ (y, c) * D ℂ (y, d)) := by
  classical
  rw [commute_iff_eq, ← sub_eq_zero, Finset.sum_mul]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hrow : ∀ x : β,
      (∑ y : α, X ℂ (a, x) * D ℂ (b, x) * (X ℂ (y, c) * D ℂ (y, d)) -
        ∑ y : α, X ℂ (y, c) * D ℂ (y, d) * (X ℂ (a, x) * D ℂ (b, x))) =
      (if x = c then X ℂ (a, c) * D ℂ (b, d) else 0) -
        (if x = d then X ℂ (a, c) * D ℂ (b, d) else 0) := fun x ↦ by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ y : α,
        X ℂ (a, x) * D ℂ (b, x) * (X ℂ (y, c) * D ℂ (y, d)) -
          X ℂ (y, c) * D ℂ (y, d) * (X ℂ (a, x) * D ℂ (b, x)) =
        (if y = b ∧ x = c then X ℂ (a, x) * D ℂ (y, d) else 0) -
          (if y = a ∧ x = d then X ℂ (y, c) * D ℂ (b, x) else 0) := fun y ↦ by
      refine xd_comm_ite (p := y = b ∧ x = c) (q := y = a ∧ x = d)
        (X ℂ (a, x)) (D ℂ (b, x)) (X ℂ (y, c)) (D ℂ (y, d)) (X_mul_X _ _) (D_mul_D _ _) ?_ ?_
      · by_cases h : y = b ∧ x = c
        · rcases h with ⟨rfl, rfl⟩; simp [D_mul_X_self]
        · have hne : (b, x) ≠ (y, c) :=
            fun heq ↦ h ⟨(congrArg Prod.fst heq).symm, congrArg Prod.snd heq⟩
          simp [h, D_mul_X_of_ne hne]
      · by_cases h : y = a ∧ x = d
        · rcases h with ⟨rfl, rfl⟩; simp [D_mul_X_self]
        · have hne : (y, d) ≠ (a, x) :=
            fun heq ↦ h ⟨congrArg Prod.fst heq, (congrArg Prod.snd heq).symm⟩
          simp [h, D_mul_X_of_ne hne]
    simp_rw [hterm, Finset.sum_sub_distrib]
    by_cases hxc : x = c <;> by_cases hxd : x = d
    · subst hxc; simp [hxd]
    · subst hxc; simp [hxd]
    · subst hxd; simp [hxc]
    · simp [hxc, hxd]
  simp_rw [hrow, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c _ fun hc ↦ absurd (Finset.mem_univ c) hc,
    Finset.sum_eq_single d _ fun hd ↦ absurd (Finset.mem_univ d) hd]
  · simp
  · intro x _ hxd; simp [hxd]
  · intro x _ hxc; simp [hxc]

private noncomputable def bareLeftLin (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α α ℂ →ₗ[ℂ] WeylAlgebra ℂ (α × β) where
  toFun A := ∑ a : α, ∑ b : α, A a b • (∑ c : β, X ℂ (a, c) * D ℂ (b, c))
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma bareLeftLin_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a b : α) (r : ℂ) :
    bareLeftLin α β (Matrix.single a b r) = r • (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) := by
  classical
  dsimp only [bareLeftLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a _ fun ha ↦ absurd (Finset.mem_univ a) ha]
  · rw [Finset.sum_eq_single b _ fun hb ↦ absurd (Finset.mem_univ b) hb]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha']

private lemma bareLeftLin_map_lie {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    bareLeftLin α β ⁅A, B⁆ = ⁅bareLeftLin α β A, bareLeftLin α β B⁆ := by
  classical
  rw [Matrix.matrix_eq_sum_single A, Matrix.matrix_eq_sum_single B]
  simp_rw [map_sum]; rw [sum_lie]; simp_rw [sum_lie, lie_sum, map_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hs1 : Matrix.single a₁ b₁ (A a₁ b₁) = A a₁ b₁ • Matrix.single a₁ b₁ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hs2 : Matrix.single a₂ b₂ (B a₂ b₂) = B a₂ b₂ • Matrix.single a₂ b₂ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs1, hs2, smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, smul_lie, lie_smul]
  congr 2
  rw [Matrix.lie_single_single a₁ b₁ a₂ b₂ 1 1, map_sub, LieRing.of_associative_ring_bracket]
  by_cases h1 : b₁ = a₂ <;> by_cases h2 : b₂ = a₁ <;>
    simp [h1, h2, bareLeftLin_single, comm_XD_single_left]

private noncomputable def shiftedLeftLieHom (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] :
    Matrix α α ℂ →ₗ⁅ℂ⁆ WeylAlgebra ℂ (α × β) where
  toFun A :=
    bareLeftLin α β A + (((Fintype.card β : ℂ) / 2) * A.trace) • (1 : WeylAlgebra ℂ (α × β))
  map_add' A B := by rw [map_add, Matrix.trace_add, mul_add, add_smul]; abel
  map_smul' r A := by
    simp only [map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2; ring
  map_lie' {A B} := by
    have htr : ⁅A, B⁆.trace = 0 := by
      change (A * B - B * A).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [bareLeftLin_map_lie, htr, mul_zero, zero_smul, add_zero,
      LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
    simp_rw [Algebra.smul_def, mul_one]
    noncomm_ring [Algebra.commutes (((Fintype.card β : ℂ) / 2) * A.trace) (bareLeftLin α β B),
      Algebra.commutes (((Fintype.card β : ℂ) / 2) * B.trace) (bareLeftLin α β A),
      Algebra.commutes (((Fintype.card β : ℂ) / 2) * A.trace)
        (algebraMap ℂ (WeylAlgebra ℂ (α × β)) (((Fintype.card β : ℂ) / 2) * B.trace))]

private lemma isWeylPair_swap (u v : Type*) :
    IsWeylPair (fun m : u × v ↦ X ℂ m.swap) (fun m : u × v ↦ D ℂ m.swap) :=
  ⟨fun _ _ ↦ X_mul_X _ _, fun _ _ ↦ D_mul_D _ _,
    fun _ _ h ↦ D_mul_X_of_ne (Prod.swap_injective.ne h), fun m ↦ D_mul_X_self m.swap⟩

private noncomputable def weylSwapEquiv (α β : Type*) :
    WeylAlgebra ℂ (α × β) ≃ₐ[ℂ] WeylAlgebra ℂ (β × α) :=
  let fwd := lift ℂ ⟨(fun m : α × β ↦ X ℂ m.swap, fun m ↦ D ℂ m.swap), isWeylPair_swap α β⟩
  let bwd := lift ℂ ⟨(fun m : β × α ↦ X ℂ m.swap, fun m ↦ D ℂ m.swap), isWeylPair_swap β α⟩
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (fun m ↦ by simp [fwd, bwd]) (fun m ↦ by simp [fwd, bwd]))
    (algHom_ext (fun m ↦ by simp [fwd, bwd]) (fun m ↦ by simp [fwd, bwd]))

private lemma weylSwapEquiv_X {α β : Type*} (m : α × β) :
    weylSwapEquiv α β (X ℂ m) = X ℂ m.swap := by simp [weylSwapEquiv]

private lemma weylSwapEquiv_D {α β : Type*} (m : α × β) :
    weylSwapEquiv α β (D ℂ m) = D ℂ m.swap := by simp [weylSwapEquiv]

private noncomputable def bareRightLin (α β : Type*) [Fintype α] [Fintype β] :
    Matrix β β ℂ →ₗ[ℂ] WeylAlgebra ℂ (α × β) where
  toFun B := ∑ c : β, ∑ d : β, B c d • (∑ a : α, X ℂ (a, c) * D ℂ (a, d))
  map_add' B₁ B₂ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r B := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma bareRightLin_eq_swap {α β : Type*} [Fintype α] [Fintype β] (B : Matrix β β ℂ) :
    bareRightLin α β B = weylSwapEquiv β α (bareLeftLin β α B) := by
  dsimp only [bareRightLin, bareLeftLin, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_sum, map_smul, map_mul, weylSwapEquiv_X, weylSwapEquiv_D, Prod.swap_prod_mk]

private lemma bareRightLin_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (c d : β) (r : ℂ) :
    bareRightLin α β (Matrix.single c d r) = r • (∑ a : α, X ℂ (a, c) * D ℂ (a, d)) := by
  rw [bareRightLin_eq_swap, bareLeftLin_single, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [map_mul, weylSwapEquiv_X, weylSwapEquiv_D, Prod.swap_prod_mk]

private noncomputable def shiftedRightLieHom (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq β] :
    Matrix β β ℂ →ₗ⁅ℂ⁆ WeylAlgebra ℂ (α × β) where
  toFun B :=
    bareRightLin α β B + (((Fintype.card α : ℂ) / 2) * B.trace) • (1 : WeylAlgebra ℂ (α × β))
  map_add' B₁ B₂ := by rw [map_add, Matrix.trace_add, mul_add, add_smul]; abel
  map_smul' r B := by
    simp only [map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2; ring
  map_lie' {C D} := by
    have hL : ∀ B : Matrix β β ℂ,
        bareRightLin α β B + (((Fintype.card α : ℂ) / 2) * B.trace) • (1 : WeylAlgebra ℂ (α × β)) =
          weylSwapEquiv β α (shiftedLeftLieHom β α B) := fun B ↦ by
      dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
      rw [map_add, map_smul, map_one, bareRightLin_eq_swap]
    change _ = ⁅_, _⁆
    rw [hL ⁅C, D⁆, hL C, hL D, (shiftedLeftLieHom β α).map_lie,
      LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul]

private lemma unshifted_casimir_left (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] :
    (∑ a : α, ∑ b : α,
        shiftedLeftLieHom α β (Matrix.single a b 1) *
          shiftedLeftLieHom α β (Matrix.single b a 1)) =
      (∑ a : α, ∑ b : α, ∑ c : β, ∑ c' : β,
        X ℂ (a, c) * X ℂ (b, c') * D ℂ (b, c) * D ℂ (a, c')) +
      (((Fintype.card α : ℂ) + (Fintype.card β : ℂ)) •
        (∑ a : α, ∑ c : β, X ℂ (a, c) * D ℂ (a, c))) +
      (((Fintype.card α : ℂ) * ((Fintype.card β : ℂ) / 2) ^ 2) •
        (1 : WeylAlgebra ℂ (α × β))) := by
  classical
  let M : ℂ := Fintype.card α; let N : ℂ := Fintype.card β
  let E : WeylAlgebra ℂ (α × β) := ∑ a : α, ∑ c : β, X ℂ (a, c) * D ℂ (a, c)
  have hCL0 :
      (∑ a : α, ∑ b : α, (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) *
          (∑ c' : β, X ℂ (b, c') * D ℂ (a, c'))) =
      (∑ a : α, ∑ b : α, ∑ c : β, ∑ c' : β,
        X ℂ (a, c) * X ℂ (b, c') * D ℂ (b, c) * D ℂ (a, c')) + M • E := by
    have hterm : ∀ a b : α,
        (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) * (∑ c' : β, X ℂ (b, c') * D ℂ (a, c')) =
        (∑ c : β, ∑ c' : β, X ℂ (a, c) * X ℂ (b, c') * D ℂ (b, c) * D ℂ (a, c')) +
          ∑ c : β, X ℂ (a, c) * D ℂ (a, c) := fun a b ↦ by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hsub : ∀ c c' : β,
          X ℂ (a, c) * D ℂ (b, c) * (X ℂ (b, c') * D ℂ (a, c')) =
          X ℂ (a, c) * X ℂ (b, c') * D ℂ (b, c) * D ℂ (a, c') +
            if c = c' then X ℂ (a, c) * D ℂ (a, c) else 0 := fun c c' ↦ by
        by_cases hcc : c = c'
        · subst hcc; simp only [↓reduceIte]
          rw [show X ℂ (a, c) * D ℂ (b, c) * (X ℂ (b, c) * D ℂ (a, c)) =
            X ℂ (a, c) * (D ℂ (b, c) * X ℂ (b, c)) * D ℂ (a, c) by noncomm_ring, D_mul_X_self]
          noncomm_ring
        · have hDX := D_mul_X_of_ne (k := ℂ) (fun h : (b, c) = (b, c') ↦ hcc (congrArg Prod.snd h))
          simp only [hcc, ↓reduceIte, add_zero]
          rw [show X ℂ (a, c) * D ℂ (b, c) * (X ℂ (b, c') * D ℂ (a, c')) =
            X ℂ (a, c) * (D ℂ (b, c) * X ℂ (b, c')) * D ℂ (a, c') by noncomm_ring, hDX]
          noncomm_ring
      simp_rw [hsub, Finset.sum_add_distrib]; congr 1; simp
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    simp only [E, M, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hshiftL :
      (∑ a : α, ∑ b : α,
        shiftedLeftLieHom α β (Matrix.single a b 1) *
          shiftedLeftLieHom α β (Matrix.single b a 1)) =
      (∑ a : α, ∑ b : α, (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) *
          (∑ c' : β, X ℂ (b, c') * D ℂ (a, c'))) +
        N • E + (M * (N / 2) ^ 2) • (1 : WeylAlgebra ℂ (α × β)) := by
    have hterm : ∀ a b : α,
        shiftedLeftLieHom α β (Matrix.single a b 1) *
          shiftedLeftLieHom α β (Matrix.single b a 1) =
        (∑ c : β, X ℂ (a, c) * D ℂ (b, c)) * (∑ c' : β, X ℂ (b, c') * D ℂ (a, c')) +
          if a = b then N • (∑ c : β, X ℂ (a, c) * D ℂ (a, c)) +
            ((N / 2) ^ 2) • (1 : WeylAlgebra ℂ (α × β)) else 0 := fun a b ↦ by
      dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
      rw [bareLeftLin_single, bareLeftLin_single, one_smul, one_smul]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.trace_single_eq_same, ↓reduceIte, mul_one]
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
          smul_mul_assoc, one_mul, smul_smul,
          show (N / 2) * ((Fintype.card β : ℂ) / 2) = (N / 2) ^ 2 by dsimp [N]; ring,
          add_assoc, ← add_assoc ((N / 2) • _), ← add_smul, show N / 2 + N / 2 = N by ring]
      · simp [hab, Matrix.trace_single_eq_of_ne _ _ _ hab,
          Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hab)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm ((N / 2) ^ 2)]
    dsimp only [M, N, E]; rw [add_assoc]
  rw [hshiftL, hCL0, add_assoc, add_assoc, ← add_assoc (M • E), ← add_smul]
  dsimp only [M, N, E]; rw [add_assoc]

private lemma unshifted_casimir_diff (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    (∑ a : α, ∑ b : α,
        shiftedLeftLieHom α β (Matrix.single a b 1) *
          shiftedLeftLieHom α β (Matrix.single b a 1)) -
      (∑ c : β, ∑ d : β,
        shiftedRightLieHom α β (Matrix.single c d 1) *
          shiftedRightLieHom α β (Matrix.single d c 1)) =
    ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) *
      ((Fintype.card β : ℂ) - (Fintype.card α : ℂ)) / 4) •
      (1 : WeylAlgebra ℂ (α × β)) := by
  let M : ℂ := Fintype.card α; let N : ℂ := Fintype.card β
  let E : WeylAlgebra ℂ (α × β) := ∑ a : α, ∑ c : β, X ℂ (a, c) * D ℂ (a, c)
  let S4 : WeylAlgebra ℂ (α × β) := ∑ a : α, ∑ b : α, ∑ c : β, ∑ c' : β,
    X ℂ (a, c) * X ℂ (b, c') * D ℂ (b, c) * D ℂ (a, c')
  have hR_eq : (∑ c : β, ∑ d : β,
        shiftedRightLieHom α β (Matrix.single c d 1) *
          shiftedRightLieHom α β (Matrix.single d c 1)) =
      weylSwapEquiv β α (∑ c : β, ∑ d : β,
        shiftedLeftLieHom β α (Matrix.single c d 1) *
          shiftedLeftLieHom β α (Matrix.single d c 1)) := by
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hsw : ∀ B : Matrix β β ℂ,
        shiftedRightLieHom α β B = weylSwapEquiv β α (shiftedLeftLieHom β α B) := fun B ↦ by
      dsimp only [shiftedRightLieHom, shiftedLeftLieHom, LieHom.coe_mk]
      rw [map_add, map_smul, map_one, bareRightLin_eq_swap]
    rw [hsw, hsw]
  rw [unshifted_casimir_left α β, hR_eq, unshifted_casimir_left β α,
    map_add, map_add, map_smul, map_smul, map_one]
  have hS4 : weylSwapEquiv β α
      (∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α,
        X ℂ (c, a) * X ℂ (d, b) * D ℂ (d, a) * D ℂ (c, b)) = S4 := by
    simp only [map_sum, map_mul, weylSwapEquiv_X, weylSwapEquiv_D, Prod.swap_prod_mk]
    have hDcomm : (∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α,
          X ℂ (a, c) * X ℂ (b, d) * D ℂ (a, d) * D ℂ (b, c)) =
        ∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α,
          X ℂ (a, c) * X ℂ (b, d) * D ℂ (b, c) * D ℂ (a, d) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_assoc (X ℂ _ * X ℂ _), D_mul_D, ← mul_assoc]
    have hswap1 : ∀ c : β, (∑ d : β, ∑ a : α, ∑ b : α,
          X ℂ (a, c) * X ℂ (b, d) * D ℂ (b, c) * D ℂ (a, d)) =
        ∑ a : α, ∑ b : α, ∑ d : β, X ℂ (a, c) * X ℂ (b, d) * D ℂ (b, c) * D ℂ (a, d) := fun c ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    rw [hDcomm]; simp_rw [hswap1]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hE : weylSwapEquiv β α (∑ c : β, ∑ a : α, X ℂ (c, a) * D ℂ (c, a)) = E := by
    simp only [map_sum, map_mul, weylSwapEquiv_X, weylSwapEquiv_D, Prod.swap_prod_mk]
    exact Finset.sum_comm
  rw [hS4, hE]
  change (S4 + (M + N) • E + (M * (N / 2) ^ 2) • (1 : WeylAlgebra ℂ (α × β))) -
      (S4 + (N + M) • E + (N * (M / 2) ^ 2) • (1 : WeylAlgebra ℂ (α × β))) =
    (M * N * (N - M) / 4) • (1 : WeylAlgebra ℂ (α × β))
  have hconst : M * (N / 2) ^ 2 - N * (M / 2) ^ 2 = M * N * (N - M) / 4 := by ring
  rw [add_comm N M, ← hconst, sub_smul]; abel

end UnshiftedOscillator

/-! ### 3. Dual-Pair Weil Lie Homomorphisms, Hermiticity, and Casimir Matching -/

section WeilDualPair

private noncomputable def algEquivToLieHom {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) : A →ₗ⁅ℂ⁆ B where
  toLinearMap := e.toLinearMap
  map_lie' {x y} := by
    change e (x * y - y * x) = e x * e y - e y * e x; rw [map_sub, map_mul, map_mul]

/-- The Bargmann–Fock oscillator Lie algebra homomorphism
$\omega_{p,q} : \mathfrak{gl}_{p+q}(\mathbb{C}) \to
\mathrm{WeylAlgebra}\,\mathbb{C}\,(\mathrm{ModeIndex}\,p\,q\,r\,s)$
for the left member $\mathrm{U}(p, q)$ of the dual pair $(\mathrm{U}(p, q), \mathrm{U}(r, s))$. -/
noncomputable def weilLieHomPQ (p q r s : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ →ₗ⁅ℂ⁆ WeylAlgebra ℂ (ModeIndex p q r s) :=
  (algEquivToLieHom (bogoliubovDualPairEquiv p q r s)).comp
    (shiftedLeftLieHom (Fin p ⊕ Fin q) (Fin r ⊕ Fin s))

/-- The Bargmann–Fock oscillator Lie algebra homomorphism
$\omega_{r,s} : \mathfrak{gl}_{r+s}(\mathbb{C}) \to
\mathrm{WeylAlgebra}\,\mathbb{C}\,(\mathrm{ModeIndex}\,p\,q\,r\,s)$
for the right member $\mathrm{U}(r, s)$ of the dual pair $(\mathrm{U}(p, q), \mathrm{U}(r, s))$. -/
noncomputable def weilLieHomRS (p q r s : ℕ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ →ₗ⁅ℂ⁆ WeylAlgebra ℂ (ModeIndex p q r s) :=
  (algEquivToLieHom (bogoliubovDualPairEquiv p q r s)).comp
    (shiftedRightLieHom (Fin p ⊕ Fin q) (Fin r ⊕ Fin s))

/-- Definitional expansion of `UnitaryHoweDuality.weilLieHomPQ`. -/
theorem weilLieHomPQ_def (p q r s : ℕ) (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    weilLieHomPQ p q r s A =
      bogoliubovDualPairEquiv p q r s
        ((∑ a : Fin p ⊕ Fin q, ∑ b : Fin p ⊕ Fin q,
            A a b • (∑ c : Fin r ⊕ Fin s, X ℂ (a, c) * D ℂ (b, c))) +
          ((((Fintype.card (Fin r ⊕ Fin s) : ℂ) / 2) * A.trace) •
            (1 : WeylAlgebra ℂ (ModeIndex p q r s)))) := by rfl

/-- Definitional expansion of `UnitaryHoweDuality.weilLieHomRS`. -/
theorem weilLieHomRS_def (p q r s : ℕ) (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    weilLieHomRS p q r s B =
      bogoliubovDualPairEquiv p q r s
        ((∑ c : Fin r ⊕ Fin s, ∑ d : Fin r ⊕ Fin s,
            B c d • (∑ a : Fin p ⊕ Fin q, X ℂ (a, c) * D ℂ (a, d))) +
          ((((Fintype.card (Fin p ⊕ Fin q) : ℂ) / 2) * B.trace) •
            (1 : WeylAlgebra ℂ (ModeIndex p q r s)))) := by rfl

/-- Explicit matrix-unit action of $\mathfrak{gl}_p$ on `weilLieHomPQ`. -/
theorem weilLieHomPQ_single_inl_inl (p q r s : ℕ) (i i' : Fin p) :
    weilLieHomPQ p q r s (Matrix.single (.inl i) (.inl i') 1) =
      (∑ α : Fin r, X ℂ (.inl i, .inl α) * D ℂ (.inl i', .inl α)) -
        (∑ β : Fin s, D ℂ (.inl i, .inr β) * X ℂ (.inl i', .inr β)) +
        (if i = i' then (((r + s : ℂ) / 2) • (1 : WeylAlgebra ℂ (ModeIndex p q r s))) else 0) := by
  change bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ (Matrix.single _ _ 1)) = _
  dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
  rw [bareLeftLin_single, one_smul, map_add, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inl_inl, modeIsPositive_inl_inr, ↓reduceIte, Bool.false_eq_true, mul_neg,
    Finset.sum_neg_distrib, map_smul, map_one]
  split_ifs with h
  · subst h; simp [Matrix.trace_single_eq_same, sub_eq_add_neg, add_assoc]
  · simp [Matrix.trace_single_eq_of_ne _ _ _ (fun heq ↦ h (Sum.inl.inj heq)), sub_eq_add_neg]

/-- Explicit matrix-unit action of $\mathfrak{gl}_q$ on `weilLieHomPQ`. -/
theorem weilLieHomPQ_single_inr_inr (p q r s : ℕ) (j j' : Fin q) :
    weilLieHomPQ p q r s (Matrix.single (.inr j) (.inr j') 1) =
      -(∑ α : Fin r, D ℂ (.inr j, .inl α) * X ℂ (.inr j', .inl α)) +
        (∑ β : Fin s, X ℂ (.inr j, .inr β) * D ℂ (.inr j', .inr β)) +
        (if j = j' then (((r + s : ℂ) / 2) • (1 : WeylAlgebra ℂ (ModeIndex p q r s))) else 0) := by
  change bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ (Matrix.single _ _ 1)) = _
  dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
  rw [bareLeftLin_single, one_smul, map_add, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inr_inl, modeIsPositive_inr_inr, ↓reduceIte, Bool.false_eq_true, mul_neg,
    Finset.sum_neg_distrib, map_smul, map_one]
  split_ifs with h
  · subst h; simp [Matrix.trace_single_eq_same, add_assoc]
  · simp [Matrix.trace_single_eq_of_ne _ _ _ (fun heq ↦ h (Sum.inr.inj heq))]

/-- Explicit matrix-unit action of $\mathfrak{p}^+_{p,q}$ on `weilLieHomPQ`. -/
theorem weilLieHomPQ_single_inl_inr (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weilLieHomPQ p q r s (Matrix.single (.inl i) (.inr j) 1) =
      -(∑ α : Fin r, X ℂ (.inl i, .inl α) * X ℂ (.inr j, .inl α)) +
        (∑ β : Fin s, D ℂ (.inl i, .inr β) * D ℂ (.inr j, .inr β)) := by
  change bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ (Matrix.single _ _ 1)) = _
  dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
  rw [bareLeftLin_single, one_smul,
    Matrix.trace_single_eq_of_ne (.inl i : Fin p ⊕ Fin q) (.inr j) 1 Sum.inl_ne_inr,
    mul_zero, zero_smul, add_zero, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inl_inl, modeIsPositive_inr_inl, modeIsPositive_inl_inr,
    modeIsPositive_inr_inr, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib]

/-- Explicit matrix-unit action of $\mathfrak{p}^-_{p,q}$ on `weilLieHomPQ`. -/
theorem weilLieHomPQ_single_inr_inl (p q r s : ℕ) (j : Fin q) (i : Fin p) :
    weilLieHomPQ p q r s (Matrix.single (.inr j) (.inl i) 1) =
      (∑ α : Fin r, D ℂ (.inr j, .inl α) * D ℂ (.inl i, .inl α)) -
        (∑ β : Fin s, X ℂ (.inr j, .inr β) * X ℂ (.inl i, .inr β)) := by
  change bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ (Matrix.single _ _ 1)) = _
  dsimp only [shiftedLeftLieHom, LieHom.coe_mk]
  rw [bareLeftLin_single, one_smul,
    Matrix.trace_single_eq_of_ne (.inr j : Fin p ⊕ Fin q) (.inl i) 1 Sum.inr_ne_inl,
    mul_zero, zero_smul, add_zero, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inl_inl, modeIsPositive_inr_inl, modeIsPositive_inl_inr,
    modeIsPositive_inr_inr, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- **Mutual commutativity of the reductive dual pair $(\mathfrak{gl}_{p+q}, \mathfrak{gl}_{r+s})$**
inside `WeylAlgebra ℂ (ModeIndex p q r s)`. -/
theorem commute_weilLieHomPQ_weilLieHomRS (p q r s : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    Commute (weilLieHomPQ p q r s A) (weilLieHomRS p q r s B) := by
  change Commute (bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ A))
    (bogoliubovDualPairEquiv p q r s (shiftedRightLieHom _ _ B))
  refine Commute.map ?_ (bogoliubovDualPairEquiv p q r s)
  rw [Matrix.matrix_eq_sum_single A, Matrix.matrix_eq_sum_single B]; simp_rw [map_sum]
  refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
    Commute.sum_right _ _ _ fun c _ ↦ Commute.sum_right _ _ _ fun d _ ↦ ?_
  rw [show Matrix.single a b (A a b) = A a b • Matrix.single a b (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one],
    show Matrix.single c d (B c d) = B c d • Matrix.single c d (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  dsimp only [shiftedLeftLieHom, shiftedRightLieHom, LieHom.coe_mk]
  rw [bareLeftLin_single, bareRightLin_single, one_smul, one_smul]
  refine (Commute.add_right (Commute.add_left (comm_XD_left_right a b c d)
    (Commute.smul_left (Commute.one_left _) _)) ?_)
  exact Commute.smul_right (Commute.add_left (Commute.one_right _) (Commute.one_right _)) _

/-- **Contravariant $*$-compatibility of `weilLieHomPQ`**:
$\omega_{p,q}(\theta_{p,q}(A)) = -\omega_{p,q}(A)^*$. -/
theorem weilLieHomPQ_sigConjLieInvolution (p q r s : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    weilLieHomPQ p q r s (sigConjLieInvolution p q A) =
      -weylAdjoint (ModeIndex p q r s) (weilLieHomPQ p q r s A) := by
  rw [Matrix.matrix_eq_sum_single A]; simp_rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hs : Matrix.single a b (A a b) = A a b • Matrix.single a b (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, LinearMap.map_smulₛₗ, map_smul, map_smul,
    (weylAdjoint (ModeIndex p q r s)).map_smulₛₗ, ← smul_neg]
  congr 1; rw [sigConjLieInvolution_single, star_one, mul_one, map_smul, neg_smul, neg_inj]
  rcases a with i | j <;> rcases b with i' | j'
  · simp only [PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl, mul_one, one_smul,
      weilLieHomPQ_single_inl_inl, map_add, map_sub, map_sum, weylAdjoint_mul,
      weylAdjoint_X, weylAdjoint_D]
    congr 1; by_cases h : i = i'
    · subst h; simp [(weylAdjoint _).map_smulₛₗ, map_div₀, map_add, map_natCast, map_ofNat]
    · simp [h, Ne.symm h]
  · simp only [PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr, mul_neg, mul_one, neg_smul, one_smul,
      weilLieHomPQ_single_inr_inl, weilLieHomPQ_single_inl_inr, map_add, map_neg, map_sum,
      weylAdjoint_mul, weylAdjoint_X, weylAdjoint_D, neg_sub]
    abel
  · simp only [PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inl,
      PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr, neg_mul, one_mul, neg_smul, one_smul,
      weilLieHomPQ_single_inl_inr, weilLieHomPQ_single_inr_inl, map_sub, map_sum, weylAdjoint_mul,
      weylAdjoint_X, weylAdjoint_D]
    abel
  · simp only [PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign_inr, mul_neg, neg_mul, neg_neg,
      one_mul, one_smul, weilLieHomPQ_single_inr_inr, map_add, map_neg, map_sum, weylAdjoint_mul,
      weylAdjoint_X, weylAdjoint_D]
    congr 1; by_cases h : j = j'
    · subst h; simp [(weylAdjoint _).map_smulₛₗ, map_div₀, map_add, map_natCast, map_ofNat]
    · simp [h, Ne.symm h]

/-- **Contravariant $*$-compatibility of `weilLieHomRS`**:
$\omega_{r,s}(\theta_{r,s}(B)) = -\omega_{r,s}(B)^*$. -/
theorem weilLieHomRS_sigConjLieInvolution (p q r s : ℕ)
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    weilLieHomRS p q r s (sigConjLieInvolution r s B) =
      -weylAdjoint (ModeIndex p q r s) (weilLieHomRS p q r s B) := by
  let e : WeylAlgebra ℂ (ModeIndex r s p q) ≃ₐ[ℂ] WeylAlgebra ℂ (ModeIndex p q r s) :=
    weylSwapEquiv (Fin r ⊕ Fin s) (Fin p ⊕ Fin q)
  have he_adj : ∀ w, e (weylAdjoint (ModeIndex r s p q) w) =
      weylAdjoint (ModeIndex p q r s) (e w) := fun w ↦ by
    induction w using induction_on with
    | halg z => simp only [weylAdjoint_algebraMap, AlgEquiv.commutes]
    | hX m => simp [e, weylSwapEquiv_X, weylSwapEquiv_D]
    | hD m => simp [e, weylSwapEquiv_X, weylSwapEquiv_D]
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hmul a b ha hb => simp [map_mul, weylAdjoint_mul, ha, hb]
  have he_comm : ∀ C : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ,
      weilLieHomRS p q r s C = e (weilLieHomPQ r s p q C) := fun C ↦ by
    rw [Matrix.matrix_eq_sum_single C]; simp_rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hs : Matrix.single c d (C c d) = C c d • Matrix.single c d (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul]; congr 1
    change bogoliubovDualPairEquiv p q r s (shiftedRightLieHom _ _ _) =
      e (bogoliubovDualPairEquiv r s p q (shiftedLeftLieHom _ _ _))
    dsimp only [shiftedRightLieHom, shiftedLeftLieHom, LieHom.coe_mk]
    rw [bareRightLin_single, bareLeftLin_single, one_smul, one_smul]
    simp only [map_add, map_sum, map_mul, map_smul, map_one, bogoliubovDualPairEquiv_X,
      bogoliubovDualPairEquiv_D]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpos : modeIsPositive p q r s (a, c) = modeIsPositive r s p q (c, a) ∧
        modeIsPositive p q r s (a, d) = modeIsPositive r s p q (d, a) := by
      rcases a with i | j <;> rcases c with α | β <;> rcases d with α' | β' <;> simp
    rw [hpos.1, hpos.2]
    cases modeIsPositive r s p q (c, a) <;> cases modeIsPositive r s p q (d, a) <;>
      simp [e, weylSwapEquiv_X, weylSwapEquiv_D]
  rw [he_comm, weilLieHomPQ_sigConjLieInvolution, map_neg, he_adj, ← he_comm]

/-- Contravariant Hermiticity of the `weilLieHomPQ` action on
`MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
theorem inner_fockRep_weilLieHomPQ_contravariant (p q r s : ℕ)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (P Q : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    ⟪fockRep (ModeIndex p q r s) (weilLieHomPQ p q r s (sigConjLieInvolution p q A)) P, Q⟫_ℂ +
      ⟪P, fockRep (ModeIndex p q r s) (weilLieHomPQ p q r s A) Q⟫_ℂ = 0 := by
  rw [weilLieHomPQ_sigConjLieInvolution, map_neg, LinearMap.neg_apply, inner_neg_left,
    inner_fockRep_left, weylAdjoint_involutive, neg_add_cancel]

/-- Contravariant Hermiticity of the `weilLieHomRS` action on
`MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
theorem inner_fockRep_weilLieHomRS_contravariant (p q r s : ℕ)
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (P Q : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    ⟪fockRep (ModeIndex p q r s) (weilLieHomRS p q r s (sigConjLieInvolution r s B)) P, Q⟫_ℂ +
      ⟪P, fockRep (ModeIndex p q r s) (weilLieHomRS p q r s B) Q⟫_ℂ = 0 := by
  rw [weilLieHomRS_sigConjLieInvolution, map_neg, LinearMap.neg_apply, inner_neg_left,
    inner_fockRep_left, weylAdjoint_involutive, neg_add_cancel]

/-- Central element of $\mathfrak{gl}_{p+q}(\mathbb{C})$ under `weilLieHomPQ`. -/
noncomputable def centralPQ (p q r s : ℕ) : WeylAlgebra ℂ (ModeIndex p q r s) :=
  weilLieHomPQ p q r s 1

theorem centralPQ_def (p q r s : ℕ) :
    centralPQ p q r s = weilLieHomPQ p q r s 1 := by rfl

/-- Central element of $\mathfrak{gl}_{r+s}(\mathbb{C})$ under `weilLieHomRS`. -/
noncomputable def centralRS (p q r s : ℕ) : WeylAlgebra ℂ (ModeIndex p q r s) :=
  weilLieHomRS p q r s 1

theorem centralRS_def (p q r s : ℕ) :
    centralRS p q r s = weilLieHomRS p q r s 1 := by rfl

/-- Exact central element equality `centralPQ = centralRS`. -/
theorem centralPQ_eq_centralRS (p q r s : ℕ) : centralPQ p q r s = centralRS p q r s := by
  change bogoliubovDualPairEquiv p q r s (shiftedLeftLieHom _ _ 1) =
    bogoliubovDualPairEquiv p q r s (shiftedRightLieHom _ _ 1)
  congr 1; dsimp only [shiftedLeftLieHom, shiftedRightLieHom, LieHom.coe_mk]
  have h1L : bareLeftLin (Fin p ⊕ Fin q) (Fin r ⊕ Fin s) 1 =
      ∑ a : Fin p ⊕ Fin q, ∑ c : Fin r ⊕ Fin s, X ℂ (a, c) * D ℂ (a, c) := by
    dsimp only [bareLeftLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Matrix.one_apply_ne hba.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  have h1R : bareRightLin (Fin p ⊕ Fin q) (Fin r ⊕ Fin s) 1 =
      ∑ a : Fin p ⊕ Fin q, ∑ c : Fin r ⊕ Fin s, X ℂ (a, c) * D ℂ (a, c) := by
    dsimp only [bareRightLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [Matrix.one_apply_ne hdc.symm])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]; simp
  rw [h1L, h1R, Matrix.trace_one, Matrix.trace_one]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]; congr 2; ring

/-- Trace-form quadratic Casimir element of $\mathfrak{gl}_{p+q}(\mathbb{C})$ inside
`WeylAlgebra ℂ (ModeIndex p q r s)`. -/
noncomputable def casimirPQ (p q r s : ℕ) : WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ a : Fin p ⊕ Fin q, ∑ b : Fin p ⊕ Fin q,
    weilLieHomPQ p q r s (Matrix.single a b 1) * weilLieHomPQ p q r s (Matrix.single b a 1)

theorem casimirPQ_def (p q r s : ℕ) :
    casimirPQ p q r s = ∑ a : Fin p ⊕ Fin q, ∑ b : Fin p ⊕ Fin q,
      weilLieHomPQ p q r s (Matrix.single a b 1) *
        weilLieHomPQ p q r s (Matrix.single b a 1) := by rfl

/-- Trace-form quadratic Casimir element of $\mathfrak{gl}_{r+s}(\mathbb{C})$ inside
`WeylAlgebra ℂ (ModeIndex p q r s)`. -/
noncomputable def casimirRS (p q r s : ℕ) : WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ c : Fin r ⊕ Fin s, ∑ d : Fin r ⊕ Fin s,
    weilLieHomRS p q r s (Matrix.single c d 1) * weilLieHomRS p q r s (Matrix.single d c 1)

theorem casimirRS_def (p q r s : ℕ) :
    casimirRS p q r s = ∑ c : Fin r ⊕ Fin s, ∑ d : Fin r ⊕ Fin s,
      weilLieHomRS p q r s (Matrix.single c d 1) *
        weilLieHomRS p q r s (Matrix.single d c 1) := by rfl

/-- **Exact Capelli–Casimir identity**:
$\Omega_{\mathrm{PQ}} - \Omega_{\mathrm{RS}} =
\frac{(p + q)(r + s)((r + s) - (p + q))}{4} \cdot 1$. -/
theorem casimirPQ_sub_casimirRS (p q r s : ℕ) :
    casimirPQ p q r s - casimirRS p q r s =
      ((((p + q : ℂ) * (r + s : ℂ) * ((r + s : ℂ) - (p + q : ℂ))) / 4) •
        (1 : WeylAlgebra ℂ (ModeIndex p q r s))) := by
  have hL : casimirPQ p q r s = bogoliubovDualPairEquiv p q r s
      (∑ a, ∑ b, shiftedLeftLieHom _ _ (Matrix.single a b 1) *
        shiftedLeftLieHom _ _ (Matrix.single b a 1)) := by
    change (∑ a, ∑ b, bogoliubovDualPairEquiv p q r s _ * bogoliubovDualPairEquiv p q r s _) = _
    simp_rw [← map_mul, ← map_sum]; rfl
  have hR : casimirRS p q r s = bogoliubovDualPairEquiv p q r s
      (∑ c, ∑ d, shiftedRightLieHom _ _ (Matrix.single c d 1) *
        shiftedRightLieHom _ _ (Matrix.single d c 1)) := by
    change (∑ c, ∑ d, bogoliubovDualPairEquiv p q r s _ * bogoliubovDualPairEquiv p q r s _) = _
    simp_rw [← map_mul, ← map_sum]; rfl
  rw [hL, hR, ← map_sub, unshifted_casimir_diff, map_smul, map_one]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]

/-- On `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`, the Casimir difference acts by the
scalar `(p + q)(r + s)((r + s) - (p + q)) / 4`. -/
theorem fockRep_casimirPQ_sub_fockRep_casimirRS (p q r s : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    fockRep (ModeIndex p q r s) (casimirPQ p q r s) P -
      fockRep (ModeIndex p q r s) (casimirRS p q r s) P =
      ((((p + q : ℂ) * (r + s : ℂ) * ((r + s : ℂ) - (p + q : ℂ))) / 4) • P) := by
  rw [← LinearMap.sub_apply, ← map_sub, casimirPQ_sub_casimirRS, map_smul, map_one,
    LinearMap.smul_apply, one_apply_eq_self]

end WeilDualPair

/-! ### 4. Compact Unitary Group Action on Fock Space -/

section CompactAction

/-- The unitary mode-mixing matrix on `ModeIndex p q r s` associated to
`((u, v), (u', v')) : (U(p) × U(q)) × (U(r) × U(s))`. -/
def compactDualPairMatrix (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    Matrix (ModeIndex p q r s) (ModeIndex p q r s) ℂ :=
  Matrix.of fun m₁ m₂ ↦
    match m₁.1, m₁.2, m₂.1, m₂.2 with
    | .inl i₁, .inl α₁, .inl i₂, .inl α₂ => k.1.1.1 i₁ i₂ * k.2.1.1 α₁ α₂
    | .inl i₁, .inr β₁, .inl i₂, .inr β₂ => star (k.1.1.1 i₁ i₂) * star (k.2.2.1 β₁ β₂)
    | .inr j₁, .inl α₁, .inr j₂, .inl α₂ => star (k.1.2.1 j₁ j₂) * star (k.2.1.1 α₁ α₂)
    | .inr j₁, .inr β₁, .inr j₂, .inr β₂ => k.1.2.1 j₁ j₂ * k.2.2.1 β₁ β₂
    | _, _, _, _ => 0

theorem compactDualPairMatrix_def (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (m₁ m₂ : ModeIndex p q r s) :
    compactDualPairMatrix p q r s k m₁ m₂ =
      match m₁.1, m₁.2, m₂.1, m₂.2 with
      | .inl i₁, .inl α₁, .inl i₂, .inl α₂ => k.1.1.1 i₁ i₂ * k.2.1.1 α₁ α₂
      | .inl i₁, .inr β₁, .inl i₂, .inr β₂ => star (k.1.1.1 i₁ i₂) * star (k.2.2.1 β₁ β₂)
      | .inr j₁, .inl α₁, .inr j₂, .inl α₂ => star (k.1.2.1 j₁ j₂) * star (k.2.1.1 α₁ α₂)
      | .inr j₁, .inr β₁, .inr j₂, .inr β₂ => k.1.2.1 j₁ j₂ * k.2.2.1 β₁ β₂
      | _, _, _, _ => 0 := by rfl

private lemma sum_modeIndex (p q r s : ℕ) (f : ModeIndex p q r s → ℂ) :
    (∑ m : ModeIndex p q r s, f m) =
      (∑ i : Fin p, ∑ α : Fin r, f (.inl i, .inl α)) +
      (∑ i : Fin p, ∑ β : Fin s, f (.inl i, .inr β)) +
      (∑ j : Fin q, ∑ α : Fin r, f (.inr j, .inl α)) +
      (∑ j : Fin q, ∑ β : Fin s, f (.inr j, .inr β)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring

private lemma unitary_col_inner {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    (∑ k : Fin n, star (U.1 k a) * U.1 k b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) a) b

private lemma unitary_col_inner_symm {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    (∑ k : Fin n, U.1 k a * star (U.1 k b)) = if a = b then 1 else 0 := by
  have h := congrArg star (unitary_col_inner U a b)
  simp only [star_sum, star_mul, star_star, mul_comm, apply_ite star, star_one, star_zero] at h
  exact h

private lemma unitary_row_inner {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    (∑ k : Fin n, U.1 a k * star (U.1 b k)) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) a) b

private lemma unitary_row_inner_symm {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    (∑ k : Fin n, star (U.1 a k) * U.1 b k) = if a = b then 1 else 0 := by
  have h := congrArg star (unitary_row_inner U a b)
  simp only [star_sum, star_mul, star_star, mul_comm, apply_ite star, star_one, star_zero] at h
  exact h

private lemma compact_block_entry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {x₁ x₂ : α} {y₁ y₂ : β} (f : α → ℂ) (g : β → ℂ)
    (h : α → β → ℂ) (hf : ∑ a : α, f a = if x₁ = x₂ then 1 else 0)
    (hg : ∑ b : β, g b = if y₁ = y₂ then 1 else 0) (hh : ∀ a b, h a b = f a * g b) :
    (∑ a : α, ∑ b : β, h a b) = if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  simp_rw [hh]; rw [← Finset.sum_mul_sum, hf, hg]; split_ifs <;> simp_all

theorem compactDualPairMatrix_conjTranspose_mul (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    (compactDualPairMatrix p q r s k)ᴴ * compactDualPairMatrix p q r s k = 1 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, sum_modeIndex]; simp only [Matrix.conjTranspose_apply]
  rcases a₁ with i₁ | j₁ <;> rcases c₁ with α₁ | β₁ <;>
    rcases a₂ with i₂ | j₂ <;> rcases c₂ with α₂ | β₂ <;>
    simp only [compactDualPairMatrix, Matrix.of_apply, star_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, star_mul, star_star, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, ↓reduceIte]
  · exact compact_block_entry _ _ _ (unitary_col_inner k.1.1 i₁ i₂)
      (unitary_col_inner k.2.1 α₁ α₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_col_inner_symm k.1.1 i₁ i₂)
      (unitary_col_inner_symm k.2.2 β₁ β₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_col_inner_symm k.1.2 j₁ j₂)
      (unitary_col_inner_symm k.2.1 α₁ α₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_col_inner k.1.2 j₁ j₂)
      (unitary_col_inner k.2.2 β₁ β₂) fun _ _ ↦ by ring

theorem compactDualPairMatrix_mul_conjTranspose (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    compactDualPairMatrix p q r s k * (compactDualPairMatrix p q r s k)ᴴ = 1 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, sum_modeIndex]; simp only [Matrix.conjTranspose_apply]
  rcases a₁ with i₁ | j₁ <;> rcases c₁ with α₁ | β₁ <;>
    rcases a₂ with i₂ | j₂ <;> rcases c₂ with α₂ | β₂ <;>
    simp only [compactDualPairMatrix, Matrix.of_apply, star_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, star_mul, star_star, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, ↓reduceIte]
  · exact compact_block_entry _ _ _ (unitary_row_inner k.1.1 i₁ i₂)
      (unitary_row_inner k.2.1 α₁ α₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_row_inner_symm k.1.1 i₁ i₂)
      (unitary_row_inner_symm k.2.2 β₁ β₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_row_inner_symm k.1.2 j₁ j₂)
      (unitary_row_inner_symm k.2.1 α₁ α₂) fun _ _ ↦ by ring
  · exact compact_block_entry _ _ _ (unitary_row_inner k.1.2 j₁ j₂)
      (unitary_row_inner k.2.2 β₁ β₂) fun _ _ ↦ by ring

/-- Unitary Fock action of $K_{p,q} \times K_{r,s} \simeq
(\mathrm{U}(p) \times \mathrm{U}(q)) \times (\mathrm{U}(r) \times \mathrm{U}(s))$
on `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
noncomputable def compactDualPairFockAction (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ ≃ₗᵢ[ℂ]
      MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ :=
  fockUnitaryEquiv (compactDualPairMatrix p q r s k)
    (compactDualPairMatrix_conjTranspose_mul p q r s k)
    (compactDualPairMatrix_mul_conjTranspose p q r s k)

theorem compactDualPairFockAction_def (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    compactDualPairFockAction p q r s k = fockUnitaryEquiv (compactDualPairMatrix p q r s k)
      (compactDualPairMatrix_conjTranspose_mul p q r s k)
      (compactDualPairMatrix_mul_conjTranspose p q r s k) := by rfl

end CompactAction

/-! ### 5. Non-Vacuity Witness -/
section Witness

/-- Non-vacuity witness for `UnitaryHoweDuality.casimirPQ_sub_casimirRS` and
`UnitaryHoweDuality.fockRep_casimirPQ_sub_fockRep_casimirRS` on `U(2, 1) × U(1, 0)`:
$(2 + 1)(1 + 0)((1 + 0) - (2 + 1)) / 4 = -3 / 2$, and the vacuum is nonzero. -/
theorem witness_oscillator_casimir_u21_u10 :
    let vac : MvPolynomial.FischerSpace (ModeIndex 2 1 1 0) ℂ :=
      MvPolynomial.FischerSpace.toFischer 1
    vac ≠ 0 ∧ fockRep (ModeIndex 2 1 1 0) (casimirPQ 2 1 1 0) vac -
      fockRep (ModeIndex 2 1 1 0) (casimirRS 2 1 1 0) vac = (-3 / 2 : ℂ) • vac := by
  refine ⟨fun h ↦ ?_, by rw [fockRep_casimirPQ_sub_fockRep_casimirRS]; norm_num⟩
  have ht := congrArg MvPolynomial.FischerSpace.ofFischer h
  rw [MvPolynomial.FischerSpace.ofFischer_toFischer] at ht; exact one_ne_zero ht

end Witness
end UnitaryHoweDuality
