/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitHeckeTrace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spherical Hecke Algebras, Satake Isomorphism, and Unramified Base-Change Homomorphisms

Spherical Hecke algebras in Satake Laurent-polynomial and Weyl-orbit evaluation models for
$\mathrm{GL}_n$ and unramified unitary groups $\mathrm{U}_n$, with split- and inert-place
unramified base-change homomorphisms:
1. **$\mathrm{GL}_n$ Satake algebra**: `GLSatakeAlg n`, `glSatakeEvalAlgebra n`, involutions
   $f^\vee, f^*, F^\theta$, generators `glHeckeGen q n r`, unit `glHeckeDetUnit q n`, Hecke
   polynomial identity, contragredient duality, and $\mathfrak{S}_n$-orbit separation.
2. **Split base change**: `splitBaseChangeHom n`, surjectivity, twisted-swap invariance, Satake-pair
   and Hecke-polynomial compatibility, and exact ideal kernel $\ker b_{\mathrm{split}}$.
3. **Inert base change**: hyperoctahedral Weyl group `UnitaryWeylElem m`, `UnitarySatakeAlg n`,
   `inertBaseChangeHom n η`, contragredient invariance, Hecke-polynomial pullback, closed formulas
   for $T_{n, n}, T_{n, 1}, T_{n, 2}$, and surjectivity (Clozel 1990; Labesse 2011 §4.4).
4. **Low-rank formulas ($n = 1, 2, 3$) and sharpness**: Rogawski's $\mathrm{U}(3)$ formulas and
   sharpness counterexamples (non-injectivity, rank-$2$ kernel, $\eta = 2$, untwisted split).

## References

- Satake (1963), IHÉS **18**; Macdonald (1971); Gross (1998); Rogawski (1990), Ch. 4;
  Clozel (1990); Labesse (1999), Astérisque **257**; Labesse (2011), Astérisque **336**, §§4.2–4.4;
  Mínguez (2011).

## Tags

spherical Hecke algebra, Satake isomorphism, base change homomorphism, unitary group
-/

public noncomputable section

open Complex Polynomial
open MvPolynomial (esymm)
open AddMonoidAlgebra (single)
open PaperLib.AutomorphicForm (unramifiedSatakeInvPoly unramifiedSatakeInvPoly_def
  coeff_unramifiedSatakeInvPoly)
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Abstract Spherical Hecke Algebra and Satake Laurent-Polynomial Model -/

section GLSatakeAlgebraModel

private lemma laurentAlgHom_ext {n : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ₁ φ₂ : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] A}
    (h : ∀ e : Fin n → ℤ, φ₁ (single e 1) = φ₂ (single e 1)) : φ₁ = φ₂ :=
  AlgHom.ext fun f ↦ by
    rw [AddMonoidAlgebra.lift_unique φ₁ f, AddMonoidAlgebra.lift_unique φ₂ f]
    exact Finsupp.sum_congr fun e _ ↦ by rw [h e]

private lemma laurentRingHom_ext {n : ℕ} {A : Type*} [Semiring A]
    {φ₁ φ₂ : AddMonoidAlgebra ℂ (Fin n → ℤ) →+* A}
    (h : ∀ (e : Fin n → ℤ) (c : ℂ), φ₁ (single e c) = φ₂ (single e c)) : φ₁ = φ₂ :=
  RingHom.ext fun f ↦ by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    rw [map_finsuppSum, map_finsuppSum]; exact Finsupp.sum_congr fun e _ ↦ h e (f.coeff e)

/-- Evaluation homomorphism from $\mathbb{C}[X_0^{\pm 1}, \dots, X_{n - 1}^{\pm 1}]$ to
$\mathbb{C}$ at $\alpha \in (\mathbb{C}^\times)^n$. -/
@[expose]
def laurentSatakeEval {n : ℕ} (α : Fin n → ℂˣ) : AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ)
    { toFun := fun e ↦ ((∏ i : Fin n, (α i) ^ (Multiplicative.toAdd e i) : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul] }

private lemma laurentSatakeEval_single {n : ℕ} (α : Fin n → ℂˣ) (e : Fin n → ℤ) (c : ℂ) :
    laurentSatakeEval α (single e c) = c * ((∏ i : Fin n, (α i) ^ (e i) : ℂˣ) : ℂ) := by
  simp [laurentSatakeEval, smul_eq_mul]

/-- Coordinatewise conjugate-inverse involution $\alpha \mapsto \bar{\alpha}^{-1}$. -/
@[expose]
def satakeConjInv {n : ℕ} (α : Fin n → ℂˣ) : Fin n → ℂˣ :=
  fun i ↦ (Units.map (starRingEnd ℂ).toMonoidHom (α i))⁻¹

/-- `satakeConjInv` is involutive on $(\mathbb{C}^\times)^n$. -/
theorem satakeConjInv_involutive (n : ℕ) :
    Function.Involutive (satakeConjInv (n := n)) := fun α ↦ by ext i; simp [satakeConjInv]

private def laurentNegMonoidHom (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* AddMonoidAlgebra ℂ (Fin n → ℤ) where
  toFun e := single (-Multiplicative.toAdd e) 1
  map_one' := by change single (-(0 : Fin n → ℤ)) (1 : ℂ) = 1; rw [neg_zero]; rfl
  map_mul' _ _ := by rw [AddMonoidAlgebra.single_mul_single, one_mul, toAdd_mul, neg_add]

private def laurentNegHom (n : ℕ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) (Fin n → ℤ) (laurentNegMonoidHom n)

private lemma laurentSatakeEval_negHom {n : ℕ} (α : Fin n → ℂˣ)
    (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentSatakeEval α (laurentNegHom n p) = laurentSatakeEval (fun i ↦ (α i)⁻¹) p :=
  congrArg (fun φ ↦ φ p) (show (laurentSatakeEval α).comp (laurentNegHom n) =
      laurentSatakeEval (fun i ↦ (α i)⁻¹) from laurentAlgHom_ext fun e ↦ by
    simp only [AlgHom.comp_apply, laurentNegHom, laurentNegMonoidHom, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul, laurentSatakeEval_single, one_mul,
      Pi.neg_apply, zpow_neg, inv_zpow])

private def laurentConjDualHom (n : ℕ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →+* AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  AddMonoidAlgebra.liftNCRingHom
    ((AddMonoidAlgebra.singleZeroRingHom (R := ℂ) (M := Fin n → ℤ)).comp (starRingEnd ℂ))
    (laurentNegMonoidHom n) (fun _ _ ↦ Commute.all _ _)

private lemma laurentSatakeEval_conjDualHom {n : ℕ} (α : Fin n → ℂˣ)
    (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentSatakeEval α (laurentConjDualHom n p) = star (laurentSatakeEval (satakeConjInv α) p) :=
  congrArg (fun φ ↦ φ p) (show (laurentSatakeEval α).toRingHom.comp (laurentConjDualHom n) =
      (starRingEnd ℂ).comp (laurentSatakeEval (satakeConjInv α)).toRingHom from
    laurentRingHom_ext fun e c ↦ by
      have hsingle : laurentConjDualHom n (single e c) = single (-e) (star c) := by
        rw [laurentConjDualHom, AddMonoidAlgebra.liftNCRingHom_single]
        change single (0 : Fin n → ℤ) (star c) * single (-e) (1 : ℂ) = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsingle,
        laurentSatakeEval_single, map_mul, starRingEnd_apply]
      congr 1; rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_prod, map_prod, star_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [satakeConjInv, Units.val_zpow_eq_zpow_val])

private def mvPolyToLaurent (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  MvPolynomial.aeval (fun i : Fin n ↦ single (Pi.single i (1 : ℤ)) (1 : ℂ))

private lemma laurentSatakeEval_mvPolyToLaurent {n : ℕ} (α : Fin n → ℂˣ)
    (p : MvPolynomial (Fin n) ℂ) :
    laurentSatakeEval α (mvPolyToLaurent n p) =
      MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) p :=
  congrArg (fun φ ↦ φ p) (show (laurentSatakeEval α).comp (mvPolyToLaurent n) =
      MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) from MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, mvPolyToLaurent, MvPolynomial.aeval_X, laurentSatakeEval_single,
      one_mul]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)

/-- **Weyl-Invariant Satake Laurent-Polynomial Algebra**: Laurent-polynomial functions on
$(\mathbb{C}^\times)^m$ invariant under `act : G → (Fin m → ℂˣ) → (Fin m → ℂˣ)`. -/
@[ext]
structure SatakeInvariantLaurentAlg (m : ℕ) {G : Type*}
    (act : G → (Fin m → ℂˣ) → (Fin m → ℂˣ)) where
  /-- Satake evaluation function $(\mathbb{C}^\times)^m \to \mathbb{C}$. -/
  toFun : (Fin m → ℂˣ) → ℂ
  /-- Invariance under `act`. -/
  inv : ∀ (g : G) (z : Fin m → ℂˣ), toFun (act g z) = toFun z
  /-- Realization as a multivariate Laurent polynomial. -/
  is_laurent : ∃ p : AddMonoidAlgebra ℂ (Fin m → ℤ),
    ∀ z : Fin m → ℂˣ, toFun z = laurentSatakeEval z p

/-- Commutative ring structure on `SatakeInvariantLaurentAlg m act`. -/
instance instCommRingSatakeInvariantLaurentAlg (m : ℕ) {G : Type*}
    (act : G → (Fin m → ℂˣ) → (Fin m → ℂˣ)) : CommRing (SatakeInvariantLaurentAlg m act) :=
  { add := fun f g ↦ ⟨fun z ↦ f.toFun z + g.toFun z, fun w z ↦ by rw [f.inv w z, g.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; obtain ⟨q, hq⟩ := g.is_laurent
      exact ⟨p + q, fun z ↦ by simp [hp z, hq z]⟩⟩
    zero := ⟨fun _ ↦ 0, fun _ _ ↦ rfl, ⟨0, fun z ↦ by simp⟩⟩
    neg := fun f ↦ ⟨fun z ↦ -f.toFun z, fun w z ↦ by rw [f.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; exact ⟨-p, fun z ↦ by simp [hp z]⟩⟩
    mul := fun f g ↦ ⟨fun z ↦ f.toFun z * g.toFun z, fun w z ↦ by rw [f.inv w z, g.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; obtain ⟨q, hq⟩ := g.is_laurent
      exact ⟨p * q, fun z ↦ by simp [hp z, hq z]⟩⟩
    one := ⟨fun _ ↦ 1, fun _ _ ↦ rfl, ⟨1, fun z ↦ by simp⟩⟩
    nsmul := fun k f ↦ ⟨fun z ↦ k • f.toFun z, fun w z ↦ by rw [f.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; exact ⟨k • p, fun z ↦ by simp [hp z]⟩⟩
    zsmul := fun k f ↦ ⟨fun z ↦ k • f.toFun z, fun w z ↦ by rw [f.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; exact ⟨k • p, fun z ↦ by simp [hp z]⟩⟩
    nsmul_zero := fun _ ↦ by ext; exact zero_nsmul _
    nsmul_succ := fun _ _ ↦ by ext; exact succ_nsmul _ _
    zsmul_zero' := fun _ ↦ by ext; exact zero_zsmul _
    zsmul_succ' := fun _ _ ↦ by ext; change (_ : ℤ) • _ = _ • _ + _; simp [zsmul_eq_mul]; ring
    zsmul_neg' := fun _ _ ↦ by ext; change Int.negSucc _ • _ = -(_ • _); simp [zsmul_eq_mul]; ring
    add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext; exact zero_add _, add_zero := fun _ ↦ by ext; exact add_zero _
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    mul_assoc := fun _ _ _ ↦ by ext; exact mul_assoc _ _ _
    mul_comm := fun _ _ ↦ by ext; exact mul_comm _ _
    one_mul := fun _ ↦ by ext; exact one_mul _, mul_one := fun _ ↦ by ext; exact mul_one _
    left_distrib := fun _ _ _ ↦ by ext; exact left_distrib _ _ _
    right_distrib := fun _ _ _ ↦ by ext; exact right_distrib _ _ _
    zero_mul := fun _ ↦ by ext; exact zero_mul _, mul_zero := fun _ ↦ by ext; exact mul_zero _ }

/-- $\mathbb{C}$-algebra structure on `SatakeInvariantLaurentAlg m act`. -/
instance instAlgebraComplexSatakeInvariantLaurentAlg (m : ℕ) {G : Type*}
    (act : G → (Fin m → ℂˣ) → (Fin m → ℂˣ)) : Algebra ℂ (SatakeInvariantLaurentAlg m act) :=
  { smul := fun c f ↦ ⟨fun z ↦ c * f.toFun z, fun w z ↦ by rw [f.inv w z], by
      obtain ⟨p, hp⟩ := f.is_laurent; exact ⟨c • p, fun z ↦ by simp [hp z, smul_eq_mul]⟩⟩
    algebraMap :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl,
          ⟨algebraMap ℂ _ c, fun z ↦ (AlgHom.commutes (laurentSatakeEval z) c).symm⟩⟩
        map_one' := by ext z; rfl, map_mul' := fun _ _ ↦ by ext z; rfl
        map_zero' := by ext z; rfl, map_add' := fun _ _ ↦ by ext z; rfl }
    commutes' := fun _ _ ↦ by ext z; exact mul_comm _ _
    smul_def' := fun _ _ ↦ by ext z; rfl }

/-- Pointwise evaluation homomorphism on `SatakeInvariantLaurentAlg m act`. -/
@[expose]
def satakeInvariantEvalHom {m : ℕ} {G : Type*} {act : G → (Fin m → ℂˣ) → (Fin m → ℂˣ)}
    (z : Fin m → ℂˣ) : SatakeInvariantLaurentAlg m act →ₐ[ℂ] ℂ :=
  { toFun := fun f ↦ f.toFun z, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- **Spherical Hecke / Satake Laurent-Polynomial Algebra** for $\mathrm{GL}_n$. -/
abbrev GLSatakeAlg (n : ℕ) :=
  SatakeInvariantLaurentAlg n (fun (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) ↦ α ∘ σ)

/-- Evaluation homomorphism $\mathrm{ev}_\alpha : \mathcal{H}_n^{\mathrm{Sat}} \to \mathbb{C}$. -/
@[expose]
def glSatakeEvalHom {n : ℕ} (α : Fin n → ℂˣ) : GLSatakeAlg n →ₐ[ℂ] ℂ := satakeInvariantEvalHom α

/-- Weyl $\mathfrak{S}_n$-invariance of Satake evaluation on `GLSatakeAlg n`. -/
theorem glSatakeEvalHom_comp_perm {n : ℕ} (α : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n))
    (f : GLSatakeAlg n) : glSatakeEvalHom (α ∘ σ) f = glSatakeEvalHom α f := f.inv σ α

/-- Extensionality for `GLSatakeAlg n` via pointwise Satake evaluation. -/
theorem glSatakeAlg_ext_eval {n : ℕ} {f₁ f₂ : GLSatakeAlg n}
    (h : ∀ α : Fin n → ℂˣ, glSatakeEvalHom α f₁ = glSatakeEvalHom α f₂) : f₁ = f₂ :=
  SatakeInvariantLaurentAlg.ext (funext h)

/-- **Satake Evaluation Function Algebra**: $\mathfrak{S}_n$-invariant functions on
$(\mathbb{C}^\times)^n$. -/
def glSatakeEvalAlgebra (n : ℕ) : Subalgebra ℂ ((Fin n → ℂˣ) → ℂ) :=
  { carrier := { F | ∀ (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ), F (α ∘ σ) = F α },
    mul_mem' := fun ha hb σ α ↦ by simp [ha σ α, hb σ α], one_mem' := fun _ _ ↦ rfl,
    add_mem' := fun ha hb σ α ↦ by simp [ha σ α, hb σ α], zero_mem' := fun _ _ ↦ rfl,
    algebraMap_mem' := fun _ _ _ ↦ rfl }

/-- Canonical faithful inclusion `GLSatakeAlg n →ₐ[ℂ] glSatakeEvalAlgebra n`. -/
def glSatakeToEvalAlgHom (n : ℕ) : GLSatakeAlg n →ₐ[ℂ] glSatakeEvalAlgebra n :=
  { toFun := fun f ↦ ⟨f.toFun, f.inv⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- `glSatakeToEvalAlgHom n` is injective. -/
theorem glSatakeToEvalAlgHom_injective (n : ℕ) : Function.Injective (glSatakeToEvalAlgHom n) :=
  fun _ _ h ↦ glSatakeAlg_ext_eval fun α ↦ congrArg (fun F : glSatakeEvalAlgebra n ↦ F.1 α) h

/-- Contragredient involution $f^\vee(\alpha) = f(\alpha^{-1})$ on `GLSatakeAlg n`. -/
def glSatakeContragredient (n : ℕ) : GLSatakeAlg n ≃ₐ[ℂ] GLSatakeAlg n :=
  let fn : GLSatakeAlg n → GLSatakeAlg n := fun f ↦
    ⟨fun α ↦ f.toFun (fun i ↦ (α i)⁻¹), fun σ α ↦ f.inv σ (fun i ↦ (α i)⁻¹), by
      obtain ⟨p, hp⟩ := f.is_laurent
      exact ⟨laurentNegHom n p, fun α ↦ by rw [laurentSatakeEval_negHom, hp]⟩⟩
  have hinv : Function.Involutive fn := fun f ↦ glSatakeAlg_ext_eval fun α ↦ by
    change f.toFun (fun i ↦ ((α i)⁻¹)⁻¹) = f.toFun α; simp
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- `glSatakeContragredient n` is involutive: $(f^\vee)^\vee = f$. -/
theorem glSatakeContragredient_involutive (n : ℕ) :
    Function.Involutive (glSatakeContragredient n) := fun f ↦
  glSatakeAlg_ext_eval fun α ↦ by change f.toFun (fun i ↦ ((α i)⁻¹)⁻¹) = f.toFun α; simp

/-- Contragredient evaluation: $\mathrm{ev}_\alpha(f^\vee) = \mathrm{ev}_{\alpha^{-1}}(f)$. -/
theorem glSatakeEvalHom_contragredient {n : ℕ} (α : Fin n → ℂˣ) (f : GLSatakeAlg n) :
    glSatakeEvalHom α (glSatakeContragredient n f) = glSatakeEvalHom (fun i ↦ (α i)⁻¹) f := by rfl

/-- Semilinear conjugate-dual ring involution $f^*(\alpha) = \overline{f(\bar{\alpha}^{-1})}$. -/
def glSatakeConjDual (n : ℕ) : GLSatakeAlg n ≃+* GLSatakeAlg n :=
  let fn : GLSatakeAlg n → GLSatakeAlg n := fun f ↦
    ⟨fun α ↦ star (f.toFun (satakeConjInv α)), fun σ α ↦ congrArg star (f.inv σ (satakeConjInv α)),
      by obtain ⟨p, hp⟩ := f.is_laurent
         exact ⟨laurentConjDualHom n p, fun α ↦ by rw [laurentSatakeEval_conjDualHom, hp]⟩⟩
  have hinv : Function.Involutive fn := fun f ↦ glSatakeAlg_ext_eval fun α ↦ by
    change star (star (f.toFun (satakeConjInv (satakeConjInv α)))) = f.toFun α
    rw [satakeConjInv_involutive n α, star_star]
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv,
    map_mul' := fun _ _ ↦ glSatakeAlg_ext_eval fun _ ↦ star_mul' _ _,
    map_add' := fun _ _ ↦ glSatakeAlg_ext_eval fun _ ↦ star_add _ _ }

/-- Evaluation of `glSatakeConjDual n`: $\mathrm{ev}_\alpha(f^*) =
\overline{\mathrm{ev}_{\bar{\alpha}^{-1}}(f)}$. -/
theorem glSatakeEvalHom_conjDual {n : ℕ} (α : Fin n → ℂˣ) (f : GLSatakeAlg n) :
    glSatakeEvalHom α (glSatakeConjDual n f) = star (glSatakeEvalHom (satakeConjInv α) f) := by rfl

/-- Conjugate-dual $\mathbb{C}$-algebra involution $F^\theta(\alpha) = F(\bar{\alpha}^{-1})$. -/
def glSatakeEvalConjDual (n : ℕ) : glSatakeEvalAlgebra n ≃ₐ[ℂ] glSatakeEvalAlgebra n :=
  let fn : glSatakeEvalAlgebra n → glSatakeEvalAlgebra n :=
    fun F ↦ ⟨fun α ↦ F.1 (satakeConjInv α), fun σ α ↦ F.2 σ (satakeConjInv α)⟩
  have hinv : Function.Involutive fn := fun F ↦ by ext α; simp [fn, satakeConjInv_involutive n α]
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv,
    map_mul' := fun _ _ ↦ by ext α; rfl, map_add' := fun _ _ ↦ by ext α; rfl,
    commutes' := fun _ ↦ by ext α; rfl }

/-- `glSatakeEvalConjDual n` is involutive: $(F^\theta)^\theta = F$. -/
theorem glSatakeEvalConjDual_involutive (n : ℕ) : Function.Involutive (glSatakeEvalConjDual n) :=
  fun F ↦ by ext α; exact congrArg F.1 (satakeConjInv_involutive n α)

/-- Elementary symmetric Satake element $e_r \in \mathcal{H}_n^{\mathrm{Sat}}$. -/
def glSatakeEsymm (n r : ℕ) : GLSatakeAlg n where
  toFun α := MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ r)
  inv σ α := by
    change MvPolynomial.aeval ((fun i : Fin n ↦ (α i : ℂ)) ∘ σ) _ = _
    rw [← MvPolynomial.aeval_rename, MvPolynomial.esymm_isSymmetric (Fin n) ℂ r σ]
  is_laurent := ⟨mvPolyToLaurent n (esymm (Fin n) ℂ r),
    fun α ↦ (laurentSatakeEval_mvPolyToLaurent α _).symm⟩

/-- Evaluation of `glSatakeEsymm n r` at $\alpha$ equals $e_r(\alpha_0, \dots, \alpha_{n - 1})$. -/
theorem glSatakeEvalHom_glSatakeEsymm {n : ℕ} (r : ℕ) (α : Fin n → ℂˣ) :
    glSatakeEvalHom α (glSatakeEsymm n r) =
      MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ r) := by rfl

/-- Normalized spherical Hecke generator $T_{n, r} = q^{r(n - r)/2} e_r$. -/
def glHeckeGen (q n r : ℕ) : GLSatakeAlg n :=
  ((q : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) • glSatakeEsymm n r

/-- Evaluation of `glHeckeGen q n r` at $\alpha$ matches `sphericalHeckeScalar q n r α`. -/
theorem glSatakeEvalHom_glHeckeGen (q n r : ℕ) (α : Fin n → ℂˣ) :
    glSatakeEvalHom α (glHeckeGen q n r) =
      sphericalHeckeScalar q n r (fun i : Fin n ↦ (α i : ℂ)) := by
  rw [sphericalHeckeScalar_eq_cpow_mul_sign_coeff, coeff_unramifiedSatakeInvPoly, glHeckeGen,
    map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm]
  have hs : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination -((q : ℂ) ^ ((((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℂ) *
    MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ r)) * hs

/-- Boundary values: `glHeckeGen q n 0 = 1` and `glHeckeGen q n r = 0` for $n < r$. -/
theorem glHeckeGen_zero_and_of_gt (q n : ℕ) :
    glHeckeGen q n 0 = 1 ∧ ∀ {r : ℕ}, n < r → glHeckeGen q n r = 0 :=
  ⟨glSatakeAlg_ext_eval fun α ↦ by
      rw [glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_zero, map_one],
    fun hr ↦ glSatakeAlg_ext_eval fun α ↦ by
      rw [glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_of_gt q hr, map_zero]⟩

/-- Determinant unit $T_{n, n}^{\pm 1} \in (\mathcal{H}_n^{\mathrm{Sat}})^\times$. -/
def glHeckeDetUnit (q n : ℕ) : (GLSatakeAlg n)ˣ where
  val := glHeckeGen q n n
  inv := ⟨fun α ↦ (∏ i : Fin n, (α i : ℂ))⁻¹,
    fun σ α ↦ by simp only [Function.comp_apply]; rw [Equiv.prod_comp σ (fun i ↦ (α i : ℂ))],
    ⟨single (fun _ : Fin n ↦ (-1 : ℤ)) (1 : ℂ), fun α ↦ by
      rw [laurentSatakeEval_single, one_mul, ← Units.coeHom_apply, map_prod]
      simp [Units.val_inv_eq_inv_val]⟩⟩
  val_inv := glSatakeAlg_ext_eval fun α ↦ by
    rw [map_mul, map_one, glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_self]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero)
  inv_val := glSatakeAlg_ext_eval fun α ↦ by
    rw [map_mul, map_one, glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_self]
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero)

/-- Evaluation of `(glHeckeDetUnit q n).val` and `((glHeckeDetUnit q n)⁻¹).val` at $\alpha$. -/
theorem glSatakeEvalHom_glHeckeDetUnit (q n : ℕ) (α : Fin n → ℂˣ) :
    glSatakeEvalHom α (glHeckeDetUnit q n : GLSatakeAlg n) = (∏ i : Fin n, (α i : ℂ)) ∧
    glSatakeEvalHom α (((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) =
      (∏ i : Fin n, (α i : ℂ))⁻¹ := by
  have hval : glSatakeEvalHom α (glHeckeDetUnit q n : GLSatakeAlg n) = ∏ i : Fin n, (α i : ℂ) := by
    change glSatakeEvalHom α (glHeckeGen q n n) = _
    rw [glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_self]
  exact ⟨hval, eq_inv_of_mul_eq_one_right (by rw [← hval, ← map_mul, Units.mul_inv, map_one])⟩

/-- **Contragredient Duality**: for $r \le n$, $T_{n, r}^\vee = T_{n, n}^{-1} T_{n, n - r}$. -/
theorem glSatakeContragredient_glHeckeGen (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    glSatakeContragredient n (glHeckeGen q n r) =
      (((glHeckeDetUnit q n)⁻¹ : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) *
        glHeckeGen q n (n - r) := glSatakeAlg_ext_eval fun α ↦ by
  rw [glSatakeEvalHom_contragredient, map_mul, (glSatakeEvalHom_glHeckeDetUnit q n α).2,
    glHeckeGen, glHeckeGen, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    glSatakeEvalHom_glSatakeEsymm, glSatakeEvalHom_glSatakeEsymm]
  rw [show (((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) =
      ((((n - r : ℕ) : ℝ) * ((n - (n - r) : ℕ) : ℝ)) / 2 : ℝ) by rw [Nat.sub_sub_self hr, mul_comm]]
  have hesymm : MvPolynomial.aeval (fun i : Fin n ↦ (((α i)⁻¹ : ℂˣ) : ℂ)) (esymm (Fin n) ℂ r) =
      (∏ i : Fin n, (α i : ℂ))⁻¹ *
        MvPolynomial.aeval (fun i ↦ (α i : ℂ)) (esymm (Fin n) ℂ (n - r)) := by
    rw [eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero)]
    simp only [esymm, map_sum, map_prod, MvPolynomial.aeval_X, Units.val_inv_eq_inv_val,
      Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ sᶜ)
      (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hs).2]⟩)
      (fun _ _ _ _ h ↦ compl_injective h)
      (fun t ht ↦ ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp ht).2,
          Nat.sub_sub_self hr]⟩, compl_compl t⟩) fun s _ ↦ by
      rw [← Finset.prod_mul_prod_compl s (fun i : Fin n ↦ (α i : ℂ)), mul_assoc,
        mul_comm (∏ i ∈ sᶜ, (α i : ℂ)), ← mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (α i).ne_zero, one_mul]
  rw [hesymm]; ring

/-- Pointwise contragredient duality:
$T_{n, r}(\alpha^{-1}) = T_{n, n}(\alpha)^{-1} T_{n, n - r}(\alpha)$. -/
theorem glSatakeEvalHom_glHeckeGen_inv (q : ℕ) {n r : ℕ} (hr : r ≤ n) (α : Fin n → ℂˣ) :
    glSatakeEvalHom (fun i ↦ (α i)⁻¹) (glHeckeGen q n r) =
      (glSatakeEvalHom α (glHeckeGen q n n))⁻¹ * glSatakeEvalHom α (glHeckeGen q n (n - r)) := by
  rw [← glSatakeEvalHom_contragredient, glSatakeContragredient_glHeckeGen q hr, map_mul,
    (glSatakeEvalHom_glHeckeDetUnit q n α).2, glSatakeEvalHom_glHeckeGen q n n,
    sphericalHeckeScalar_self]

/-- **Tamagawa–Satake–Hecke Polynomial** $H_n(X) = \sum_{r = 0}^n (-1)^r q^{-r(n - r)/2}
T_{n, r} X^r$. -/
def glHeckePoly (q n : ℕ) : Polynomial (GLSatakeAlg n) :=
  ∑ r ∈ Finset.range (n + 1),
    C (((-1 : ℂ) ^ r *
      (q : ℂ) ^ (-((((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) : ℂ))) • glHeckeGen q n r) * X ^ r

/-- **Hecke Polynomial Generating Identity**: for $q \neq 0$, evaluating `glHeckePoly q n` at
$\alpha$ yields $\prod_{i = 0}^{n - 1} (1 - \alpha_i X)$. -/
theorem glHeckePoly_generating_identity {q : ℕ} (hq : q ≠ 0) (n : ℕ) (α : Fin n → ℂˣ) :
    (glHeckePoly q n).map (glSatakeEvalHom α).toRingHom =
      ∏ i : Fin n, (1 - C (α i : ℂ) * X) := by
  rw [← unramifiedSatakeInvPoly_def]; ext k; rw [coeff_map, glHeckePoly]
  change (glSatakeEvalHom α).toRingHom ((lcoeff (GLSatakeAlg n) k) _) = _
  rw [map_sum, Finset.sum_congr rfl fun r _ ↦ by
      change (C _ * X ^ r).coeff k = _; rw [coeff_C_mul_X_pow], Finset.sum_ite_eq]
  by_cases hk : k ∈ Finset.range (n + 1)
  · simp only [hk, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul,
      glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_eq_cpow_mul_sign_coeff]
    have hq_c : (q : ℂ) ^ (-((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) *
        (q : ℂ) ^ ((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hq), neg_add_cancel, Complex.cpow_zero]
    have hs : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff k *
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k * hq_c + hs)
  · simp only [hk, ↓reduceIte, map_zero, coeff_unramifiedSatakeInvPoly]
    rw [esymm, Finset.powersetCard_eq_empty.mpr (by
      rw [Finset.card_univ, Fintype.card_fin]; rw [Finset.mem_range] at hk; omega)]; simp

/-- **Orbit Separation**: `glSatakeEvalHom α₁ = glSatakeEvalHom α₂` iff $\alpha_1, \alpha_2$ lie in
the same $\mathfrak{S}_n$-orbit. -/
theorem glSatakeEvalHom_eq_iff_exists_perm {n : ℕ} (α₁ α₂ : Fin n → ℂˣ) :
    glSatakeEvalHom α₁ = glSatakeEvalHom α₂ ↔ ∃ σ : Equiv.Perm (Fin n), α₁ = α₂ ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ AlgHom.ext fun f ↦ glSatakeEvalHom_comp_perm α₂ σ f⟩
  have hpoly : unramifiedSatakeInvPoly (fun i ↦ (α₁ i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (α₂ i : ℂ)) := by
    rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
      ← glHeckePoly_generating_identity one_ne_zero n α₁,
      ← glHeckePoly_generating_identity one_ne_zero n α₂, h]
  obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly)
  exact ⟨σ, funext fun i ↦ Units.ext (congrFun hσ i)⟩

end GLSatakeAlgebraModel

/-! ### 2. Split-Place Base-Change Algebra Homomorphism -/

section SplitBaseChangeAlgebraHom

/-- **Split Base-Change Homomorphism** $b_{\mathrm{split}}(f_1 \otimes f_2) = f_1 f_2^\vee$. -/
@[expose]
def splitBaseChangeHom (n : ℕ) : (GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) →ₐ[ℂ] GLSatakeAlg n :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ (GLSatakeAlg n)) (glSatakeContragredient n).toAlgHom
    (fun _ _ ↦ Commute.all _ _)

/-- Action of `splitBaseChangeHom n` on pure tensors. -/
@[simp]
theorem splitBaseChangeHom_tmul {n : ℕ} (f₁ f₂ : GLSatakeAlg n) :
    splitBaseChangeHom n (f₁ ⊗ₜ[ℂ] f₂) = f₁ * glSatakeContragredient n f₂ := by rfl

/-- Evaluation formula $(b_{\mathrm{split}}(f_1 \otimes f_2))(\alpha) =
f_1(\alpha) f_2(\alpha^{-1})$. -/
theorem glSatakeEvalHom_splitBaseChangeHom_tmul {n : ℕ} (α : Fin n → ℂˣ) (f₁ f₂ : GLSatakeAlg n) :
    glSatakeEvalHom α (splitBaseChangeHom n (f₁ ⊗ₜ[ℂ] f₂)) =
      glSatakeEvalHom α f₁ * glSatakeEvalHom (fun i ↦ (α i)⁻¹) f₂ := by
  rw [splitBaseChangeHom_tmul, map_mul, glSatakeEvalHom_contragredient]

/-- **Surjectivity and Left Section**: `includeLeft` splits `splitBaseChangeHom n`. -/
theorem splitBaseChangeHom_surjective (n : ℕ) :
    (splitBaseChangeHom n).comp Algebra.TensorProduct.includeLeft = AlgHom.id ℂ (GLSatakeAlg n) ∧
      Function.Surjective (splitBaseChangeHom n) :=
  ⟨by ext f; simp [splitBaseChangeHom], fun f ↦ ⟨f ⊗ₜ[ℂ] 1, by simp [splitBaseChangeHom_tmul]⟩⟩

/-- Twisted swap automorphism $(f_1 \otimes f_2) \mapsto (f_2^\vee \otimes f_1^\vee)$. -/
def splitTwistedSwap (n : ℕ) :
    (GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) ≃ₐ[ℂ] (GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) :=
  (Algebra.TensorProduct.congr (glSatakeContragredient n) (glSatakeContragredient n)).trans
    (Algebra.TensorProduct.comm ℂ (GLSatakeAlg n) (GLSatakeAlg n))

/-- Action of `splitTwistedSwap n` on pure tensors. -/
@[simp]
theorem splitTwistedSwap_tmul {n : ℕ} (f₁ f₂ : GLSatakeAlg n) :
    splitTwistedSwap n (f₁ ⊗ₜ[ℂ] f₂) =
      glSatakeContragredient n f₂ ⊗ₜ[ℂ] glSatakeContragredient n f₁ := by rfl

/-- `splitTwistedSwap n` is an involution. -/
theorem splitTwistedSwap_involutive (n : ℕ) : Function.Involutive (splitTwistedSwap n) := fun x ↦
  congrArg (fun φ ↦ φ x)
    (show (splitTwistedSwap n).toAlgHom.comp (splitTwistedSwap n).toAlgHom = AlgHom.id ℂ _ from
      Algebra.TensorProduct.ext' fun f₁ f₂ ↦ by
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitTwistedSwap_tmul, AlgHom.id_apply]
        rw [glSatakeContragredient_involutive n f₁, glSatakeContragredient_involutive n f₂])

/-- **Twisted-Swap Invariance**: $b_{\mathrm{split}} \circ \tau^\vee = b_{\mathrm{split}}$. -/
theorem splitBaseChangeHom_comp_splitTwistedSwap (n : ℕ) :
    (splitBaseChangeHom n).comp (splitTwistedSwap n).toAlgHom = splitBaseChangeHom n :=
  Algebra.TensorProduct.ext' fun f₁ f₂ ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitTwistedSwap_tmul,
      splitBaseChangeHom_tmul]
    rw [glSatakeContragredient_involutive n f₁, mul_comm]

/-- Pairwise Satake evaluation $\mathrm{ev}_{(\beta_1, \beta_2)}$. -/
@[expose]
def glSatakePairEvalHom {n : ℕ} (p : (Fin n → ℂˣ) × (Fin n → ℂˣ)) :
    (GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (glSatakeEvalHom p.1) (glSatakeEvalHom p.2) (fun _ _ ↦ Commute.all _ _)

/-- **Split Evaluation Compatibility**: `splitBaseChangeHom n` at $\alpha_U$ equals evaluation at
$(\alpha_U, \alpha_U^{-1})$. -/
theorem glSatakeEvalHom_comp_splitBaseChangeHom {n : ℕ} (α_U : Fin n → ℂˣ) :
    (glSatakeEvalHom α_U).comp (splitBaseChangeHom n) =
      glSatakePairEvalHom (α_U, fun i ↦ (α_U i)⁻¹) :=
  Algebra.TensorProduct.ext' fun f₁ f₂ ↦ by
    simp only [AlgHom.comp_apply, glSatakeEvalHom_splitBaseChangeHom_tmul, glSatakePairEvalHom,
      Algebra.TensorProduct.lift_tmul]

/-- Hecke-polynomial compatibility under `splitBaseChangeHom n`. -/
theorem glHeckePoly_splitBaseChangeHom_compat {q : ℕ} (hq : q ≠ 0) (n : ℕ) (α_U : Fin n → ℂˣ) :
    ((glHeckePoly q n).map
        ((splitBaseChangeHom n).comp Algebra.TensorProduct.includeLeft).toRingHom *
      (glHeckePoly q n).map
        ((splitBaseChangeHom n).comp Algebra.TensorProduct.includeRight).toRingHom).map
        (glSatakeEvalHom α_U).toRingHom =
      unramifiedSatakeInvPoly (fun i ↦ ((splitSatakeBaseChange α_U).1 i : ℂ)) *
        unramifiedSatakeInvPoly (fun i ↦ ((splitSatakeBaseChange α_U).2 i : ℂ)) := by
  have hL : (glSatakeEvalHom α_U).toRingHom.comp
      ((splitBaseChangeHom n).comp Algebra.TensorProduct.includeLeft).toRingHom =
      (glSatakeEvalHom α_U).toRingHom := by ext f; simp [splitBaseChangeHom]
  have hR : (glSatakeEvalHom α_U).toRingHom.comp
      ((splitBaseChangeHom n).comp Algebra.TensorProduct.includeRight).toRingHom =
      (glSatakeEvalHom (fun i ↦ (α_U i)⁻¹)).toRingHom := by
    ext f; simp [splitBaseChangeHom, glSatakeEvalHom_contragredient]
  rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map,
    splitSatakeBaseChange_prod_invPoly, hL, hR, glHeckePoly_generating_identity hq n α_U,
    glHeckePoly_generating_identity hq n (fun i ↦ (α_U i)⁻¹), ← Finset.prod_mul_distrib]

/-- Pure-tensor kernel criterion: $f_1 \otimes f_2 \in \ker b_{\mathrm{split}} \iff
f_1 f_2^\vee = 0$. -/
theorem mem_ker_splitBaseChangeHom_tmul_iff {n : ℕ} (f₁ f₂ : GLSatakeAlg n) :
    f₁ ⊗ₜ[ℂ] f₂ ∈ RingHom.ker (splitBaseChangeHom n) ↔ f₁ * glSatakeContragredient n f₂ = 0 := by
  simp [RingHom.mem_ker, splitBaseChangeHom_tmul]

/-- Elementary generator difference $T_{n, r} \otimes 1 - 1 \otimes T_{n, r}^\vee \in
\ker b_{\mathrm{split}}$. -/
theorem glHeckeGen_sub_mem_ker_splitBaseChangeHom (q n r : ℕ) :
    glHeckeGen q n r ⊗ₜ[ℂ] (1 : GLSatakeAlg n) -
      (1 : GLSatakeAlg n) ⊗ₜ[ℂ] glSatakeContragredient n (glHeckeGen q n r) ∈
      RingHom.ker (splitBaseChangeHom n) := by
  rw [RingHom.mem_ker, map_sub, splitBaseChangeHom_tmul, splitBaseChangeHom_tmul, map_one,
    mul_one, one_mul, glSatakeContragredient_involutive n (glHeckeGen q n r), sub_self]

/-- **Exact Ideal Characterization**: $\ker b_{\mathrm{split}} =
\langle f \otimes 1 - 1 \otimes f^\vee \rangle$. -/
theorem ker_splitBaseChangeHom_eq_span (n : ℕ) :
    RingHom.ker (splitBaseChangeHom n) =
      Ideal.span { x : GLSatakeAlg n ⊗[ℂ] GLSatakeAlg n | ∃ f : GLSatakeAlg n,
        x = f ⊗ₜ[ℂ] (1 : GLSatakeAlg n) -
          (1 : GLSatakeAlg n) ⊗ₜ[ℂ] glSatakeContragredient n f } := by
  let R := GLSatakeAlg n
  let S : Set (R ⊗[ℂ] R) :=
    { x | ∃ f : R, x = f ⊗ₜ[ℂ] (1 : R) - (1 : R) ⊗ₜ[ℂ] glSatakeContragredient n f }
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr fun x ⟨f, hf⟩ ↦ hf ▸ by
    simp [RingHom.mem_ker, glSatakeContragredient_involutive n f])
  have hdiff : ∀ z : R ⊗[ℂ] R, z - (splitBaseChangeHom n z) ⊗ₜ[ℂ] (1 : R) ∈ Ideal.span S := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul f₁ f₂ =>
        rw [splitBaseChangeHom_tmul, show f₁ ⊗ₜ[ℂ] f₂ -
            (f₁ * glSatakeContragredient n f₂) ⊗ₜ[ℂ] (1 : R) = ((-f₁) ⊗ₜ[ℂ] (1 : R)) *
              (glSatakeContragredient n f₂ ⊗ₜ[ℂ] (1 : R) -
                (1 : R) ⊗ₜ[ℂ] glSatakeContragredient n (glSatakeContragredient n f₂)) by
          rw [glSatakeContragredient_involutive n f₂, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul, neg_mul,
            TensorProduct.neg_tmul, TensorProduct.neg_tmul]; abel]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (s := S) ⟨glSatakeContragredient n f₂, rfl⟩)
    | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, TensorProduct.add_tmul, ← sub_add_sub_comm]; exact Ideal.add_mem _ hz₁ hz₂
  have hx0 : splitBaseChangeHom n x = 0 := hx; simpa [hx0] using hdiff x

end SplitBaseChangeAlgebraHom

/-! ### 3. Inert-Place Unramified Base-Change Homomorphism and Surjectivity -/

section InertBaseChangeAlgebraHom

/-- Elements of the hyperoctahedral Weyl group $W(\mathrm{U}_n) = (\mathbb{Z}/2\mathbb{Z})^m
\rtimes \mathfrak{S}_m$. -/
@[ext]
structure UnitaryWeylElem (m : ℕ) where
  /-- Coordinate permutation component in $\mathfrak{S}_m$. -/
  perm : Equiv.Perm (Fin m)
  /-- Coordinate inversion flags in $(\mathbb{Z}/2\mathbb{Z})^m$. -/
  sign : Fin m → Bool

/-- Semidirect-product group structure on `UnitaryWeylElem m`. -/
instance instGroupUnitaryWeylElem (m : ℕ) : Group (UnitaryWeylElem m) where
  one := ⟨1, fun _ ↦ false⟩
  mul w₁ w₂ := ⟨w₁.perm * w₂.perm, fun k ↦ xor (w₁.sign k) (w₂.sign (w₁.perm.symm k))⟩
  inv w := ⟨w.perm⁻¹, fun k ↦ w.sign (w.perm k)⟩
  mul_assoc w₁ w₂ w₃ := UnitaryWeylElem.ext (mul_assoc w₁.perm w₂.perm w₃.perm)
    (funext fun k ↦ Bool.xor_assoc (w₁.sign k) (w₂.sign (w₁.perm.symm k))
      (w₃.sign (w₂.perm.symm (w₁.perm.symm k))))
  one_mul w := UnitaryWeylElem.ext (one_mul w.perm) (funext fun k ↦ Bool.false_xor (w.sign k))
  mul_one w := UnitaryWeylElem.ext (mul_one w.perm) (funext fun k ↦ Bool.xor_false (w.sign k))
  inv_mul_cancel w := UnitaryWeylElem.ext (inv_mul_cancel w.perm)
    (funext fun k ↦ Bool.xor_self (w.sign (w.perm k)))

/-- Action of $W(\mathrm{U}_n)$ on $(\mathbb{C}^\times)^m$ by signed permutations. -/
def unitaryWeylActTorus {m : ℕ} (w : UnitaryWeylElem m) (z : Fin m → ℂˣ) : Fin m → ℂˣ :=
  fun k ↦ if w.sign k then (z (w.perm.symm k))⁻¹ else z (w.perm.symm k)

/-- Group-action compatibility of `unitaryWeylActTorus`. -/
theorem unitaryWeylActTorus_mul {m : ℕ} (w₁ w₂ : UnitaryWeylElem m) (z : Fin m → ℂˣ) :
    unitaryWeylActTorus (w₁ * w₂) z = unitaryWeylActTorus w₁ (unitaryWeylActTorus w₂ z) := by
  funext k; dsimp only [unitaryWeylActTorus]
  change (if xor (w₁.sign k) (w₂.sign (w₁.perm.symm k))
      then (z (w₂.perm.symm (w₁.perm.symm k)))⁻¹ else z (w₂.perm.symm (w₁.perm.symm k))) = _
  cases w₁.sign k <;> cases w₂.sign (w₁.perm.symm k) <;> simp

/-- **Unitary Satake Algebra** $\mathcal{H}(\mathrm{U}_n)^{\mathrm{Sat}}$. -/
abbrev UnitarySatakeAlg (n : ℕ) := SatakeInvariantLaurentAlg (n / 2) unitaryWeylActTorus

/-- Evaluation homomorphism on `UnitarySatakeAlg n`. -/
@[expose]
def unitarySatakeEvalHom {n : ℕ} (z : Fin (n / 2) → ℂˣ) : UnitarySatakeAlg n →ₐ[ℂ] ℂ :=
  satakeInvariantEvalHom z

/-- Extensionality for `UnitarySatakeAlg n` via pointwise evaluation. -/
theorem unitarySatakeAlg_ext_eval {n : ℕ} {g₁ g₂ : UnitarySatakeAlg n}
    (h : ∀ z : Fin (n / 2) → ℂˣ, unitarySatakeEvalHom z g₁ = unitarySatakeEvalHom z g₂) :
    g₁ = g₂ := SatakeInvariantLaurentAlg.ext (funext h)

/-- Hyperoctahedral $W(\mathrm{U}_n)$-invariance of `unitarySatakeEvalHom`. -/
theorem unitarySatakeEvalHom_weyl_invariant {n : ℕ} (w : UnitaryWeylElem (n / 2))
    (z : Fin (n / 2) → ℂˣ) (g : UnitarySatakeAlg n) :
    unitarySatakeEvalHom (unitaryWeylActTorus w z) g = unitarySatakeEvalHom z g := g.inv w z

/-- Coordinate-permutation and single-coordinate inversion invariance of `unitarySatakeEvalHom`. -/
theorem unitarySatakeEvalHom_perm_and_inv {n : ℕ} (z : Fin (n / 2) → ℂˣ) (g : UnitarySatakeAlg n) :
    (∀ σ : Equiv.Perm (Fin (n / 2)), unitarySatakeEvalHom (z ∘ σ) g = unitarySatakeEvalHom z g) ∧
    (∀ k₀ : Fin (n / 2), unitarySatakeEvalHom (fun k ↦ if k = k₀ then (z k)⁻¹ else z k) g =
        unitarySatakeEvalHom z g) :=
  ⟨fun σ ↦ by
      simpa [show unitaryWeylActTorus ⟨σ.symm, fun _ ↦ false⟩ z = z ∘ σ by
        funext k; simp [unitaryWeylActTorus]] using
        unitarySatakeEvalHom_weyl_invariant ⟨σ.symm, fun _ ↦ false⟩ z g,
    fun k₀ ↦ by
      have h := unitarySatakeEvalHom_weyl_invariant ⟨1, fun k ↦ if k = k₀ then true else false⟩ z g
      rwa [show unitaryWeylActTorus ⟨1, fun k ↦ if k = k₀ then true else false⟩ z =
          fun k ↦ if k = k₀ then (z k)⁻¹ else z k by
        funext k; dsimp only [unitaryWeylActTorus]
        rw [show (1 : Equiv.Perm (Fin (n / 2))).symm k = k from rfl]
        by_cases hk : k = k₀ <;> simp [hk]] at h⟩

private lemma zpow_finset_sum {ι G : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

private def inertIdxEquiv (n : ℕ) : Fin n ≃ (Fin (n / 2) ⊕ Fin (n / 2)) ⊕ Fin (n % 2) :=
  (finCongr (by omega : n = (n / 2 + n / 2) + n % 2)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))

private lemma prod_inertIdxEquiv {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin n → M) :
    (∏ i : Fin n, f i) =
      (∏ k : Fin (n / 2), f ((inertIdxEquiv n).symm (.inl (.inl k))) *
          f ((inertIdxEquiv n).symm (.inl (.inr k)))) *
        (∏ j : Fin (n % 2), f ((inertIdxEquiv n).symm (.inr j))) := by
  rw [Fintype.prod_equiv (inertIdxEquiv n) f (fun x ↦ f ((inertIdxEquiv n).symm x))
    (fun i ↦ by simp), Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]

private def inertSatakeEmbed (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) : ℂˣ :=
  match inertIdxEquiv n i with
  | .inl (.inl k) => η * z k | .inl (.inr k) => η * (z k)⁻¹ | .inr _ => η

private lemma inertSatakeEmbed_perm_eq (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    ∃ σ : Equiv.Perm (Fin n), inertTwistedSatakeTuple η z = inertSatakeEmbed n η z ∘ σ := by
  have hpoly : unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (inertSatakeEmbed n η z i : ℂ)) := by
    rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
    conv_rhs => rw [unramifiedSatakeInvPoly_def, prod_inertIdxEquiv (M := Polynomial ℂ)]
    simp only [inertSatakeEmbed, Equiv.apply_symm_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.odd_iff, h]
  obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
    ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly)
  exact ⟨σ, funext fun i ↦ Units.ext (congrFun hσ i)⟩

private def inertPullbackRaw (n : ℕ) (η : ℂˣ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin (n / 2) → ℤ) :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (Fin (n / 2) → ℤ)) (Fin n → ℤ)
    { toFun := fun e ↦
        let v := Multiplicative.toAdd e
        single (fun k : Fin (n / 2) ↦
          v ((inertIdxEquiv n).symm (.inl (.inl k))) - v ((inertIdxEquiv n).symm (.inl (.inr k))))
          ((η ^ (∑ i : Fin n, v i) : ℂˣ) : ℂ)
      map_one' := by
        change single (fun _ ↦ (0 : ℤ) - 0) ((η ^ (∑ _ : Fin n, (0 : ℤ)) : ℂˣ) : ℂ) = 1
        simp only [sub_self, Finset.sum_const_zero, zpow_zero, Units.val_one]; rfl
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, zpow_add, Units.val_mul,
          AddMonoidAlgebra.single_mul_single]
        congr 1; funext k; dsimp only [Pi.add_apply]; ring }

private lemma laurentSatakeEval_inertPullbackRaw (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ)
    (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentSatakeEval z (inertPullbackRaw n η p) =
      laurentSatakeEval (inertSatakeEmbed n η z) p :=
  congrArg (fun φ ↦ φ p) (show (laurentSatakeEval z).comp (inertPullbackRaw n η) =
      laurentSatakeEval (inertSatakeEmbed n η z) from laurentAlgHom_ext fun e ↦ by
    simp only [AlgHom.comp_apply, inertPullbackRaw, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, one_smul, laurentSatakeEval_single, one_mul]
    rw [← Units.val_mul]; congr 1
    rw [prod_inertIdxEquiv (M := ℂˣ) n (fun i ↦ (inertSatakeEmbed n η z i) ^ (e i)),
      zpow_finset_sum, prod_inertIdxEquiv (M := ℂˣ) n (fun i ↦ η ^ (e i)),
      mul_assoc, mul_comm (∏ j : Fin (n % 2), _), ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [inertSatakeEmbed, Equiv.apply_symm_apply]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
      rw [mul_zpow, mul_zpow, inv_zpow, zpow_sub, mul_mul_mul_comm])

/-- **Inert-Place Base-Change Homomorphism** $b_{\mathrm{inert}}^{(\eta)} :
\mathcal{H}(\mathrm{GL}_n)^{\mathrm{Sat}} \to \mathcal{H}(\mathrm{U}_n)^{\mathrm{Sat}}$. -/
def inertBaseChangeHom (n : ℕ) (η : ℂˣ) : GLSatakeAlg n →ₐ[ℂ] UnitarySatakeAlg n :=
  { toFun := fun f ↦ ⟨fun z ↦ f.toFun (inertTwistedSatakeTuple η z), fun w z ↦ by
      have hsp := unramifiedSatakeInvPoly_inertTwistedSatakeTuple_signedPerm η w.perm.symm w.sign z
      change unramifiedSatakeInvPoly
          (fun i ↦ (inertTwistedSatakeTuple η (unitaryWeylActTorus w z) i : ℂ)) = _ at hsp
      obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
        ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hsp)
      rw [show inertTwistedSatakeTuple η (unitaryWeylActTorus w z) =
          inertTwistedSatakeTuple η z ∘ σ from funext fun i ↦ Units.ext (congrFun hσ i), f.inv σ],
      by
        obtain ⟨p, hp⟩ := f.is_laurent; refine ⟨inertPullbackRaw n η p, fun z ↦ ?_⟩
        obtain ⟨σ, hσ⟩ := inertSatakeEmbed_perm_eq n η z
        rw [hσ, f.inv σ, hp, laurentSatakeEval_inertPullbackRaw]⟩,
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    commutes' := fun _ ↦ rfl }

/-- Standard ($\eta = 1$) unramified inert base-change homomorphism. -/
@[expose]
def inertBaseChangeStdHom (n : ℕ) : GLSatakeAlg n →ₐ[ℂ] UnitarySatakeAlg n := inertBaseChangeHom n 1

/-- Twisted ($\eta = -1$) unramified inert base-change homomorphism. -/
@[expose]
def inertBaseChangeTwistedHom (n : ℕ) : GLSatakeAlg n →ₐ[ℂ] UnitarySatakeAlg n :=
  inertBaseChangeHom n (-1)

/-- Evaluation compatibility of `inertBaseChangeHom n η` with `inertTwistedSatakeTuple η z`. -/
theorem unitarySatakeEvalHom_inertBaseChangeHom {n : ℕ} (η : ℂˣ) (z : Fin (n / 2) → ℂˣ)
    (f : GLSatakeAlg n) :
    unitarySatakeEvalHom z (inertBaseChangeHom n η f) =
      glSatakeEvalHom (inertTwistedSatakeTuple η z) f := by rfl

/-- **Contragredient Invariance**: for $\eta^2 = 1$, $b_{\mathrm{inert}}^{(\eta)}(f^\vee) =
b_{\mathrm{inert}}^{(\eta)}(f)$. -/
theorem inertBaseChangeHom_contragredient {n : ℕ} {η : ℂˣ} (hη : η ^ 2 = 1) (f : GLSatakeAlg n) :
    inertBaseChangeHom n η (glSatakeContragredient n f) = inertBaseChangeHom n η f :=
  unitarySatakeAlg_ext_eval fun z ↦ by
    rw [unitarySatakeEvalHom_inertBaseChangeHom, unitarySatakeEvalHom_inertBaseChangeHom,
      glSatakeEvalHom_contragredient]
    obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
      ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr
        (unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple hη z))
    rw [show (fun i ↦ (inertTwistedSatakeTuple η z i)⁻¹) = inertTwistedSatakeTuple η z ∘ σ from
      funext fun i ↦ Units.ext (congrFun hσ i), glSatakeEvalHom_comp_perm]

/-- For $\eta^2 = 1$, every $f - f^\vee$ lies in $\ker b_{\mathrm{inert}}^{(\eta)}$. -/
theorem sub_contragredient_mem_ker_inertBaseChangeHom {n : ℕ} {η : ℂˣ} (hη : η ^ 2 = 1)
    (f : GLSatakeAlg n) : f - glSatakeContragredient n f ∈ RingHom.ker (inertBaseChangeHom n η) :=
  by simp [RingHom.mem_ker, map_sub, inertBaseChangeHom_contragredient hη f]

private lemma unramifiedSatakeInvPoly_inert_quad (n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) =
      (∏ k : Fin (n / 2), (1 - C ((η : ℂ) * ((z k : ℂ) + (z k : ℂ)⁻¹)) * X + X ^ 2)) *
        (1 - C (η : ℂ) * X) ^ (n % 2) := by
  rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
  have hηsq : (η : ℂ) * (η : ℂ) = 1 := by simpa [sq] using congrArg (Units.val : ℂˣ → ℂ) hη
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    have hc : C ((η : ℂ) * (z k : ℂ)) * C ((η : ℂ) * (z k : ℂ)⁻¹) = 1 := by
      rw [← map_mul, show (η : ℂ) * (z k : ℂ) * ((η : ℂ) * (z k : ℂ)⁻¹) =
        ((η : ℂ) * (η : ℂ)) * ((z k : ℂ) * (z k : ℂ)⁻¹) by ring,
        hηsq, mul_inv_cancel₀ (z k).ne_zero, one_mul, map_one]
    have hs : C ((η : ℂ) * (z k : ℂ)) + C ((η : ℂ) * (z k : ℂ)⁻¹) =
        C ((η : ℂ) * ((z k : ℂ) + (z k : ℂ)⁻¹)) := by rw [← map_add]; congr 1; ring
    linear_combination -X * hs + X ^ 2 * hc
  · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.odd_iff, h]

/-- **Hecke-Polynomial Pullback Formula at Inert Places**: for $q \neq 0$ and $\eta^2 = 1$,
$b_{\mathrm{inert}}^{(\eta)}(H_n)(z; X) = \bigl(\prod_{k} (1 - \eta (z_k + z_k^{-1}) X + X^2)\bigr)
(1 - \eta X)^{n \bmod 2}$. -/
theorem glHeckePoly_inertBaseChangeHom {q : ℕ} (hq : q ≠ 0) (n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    ((glHeckePoly q n).map (inertBaseChangeHom n η).toRingHom).map
        (unitarySatakeEvalHom z).toRingHom =
      (∏ k : Fin (n / 2), (1 - C ((η : ℂ) * ((z k : ℂ) + (z k : ℂ)⁻¹)) * X + X ^ 2)) *
        (1 - C (η : ℂ) * X) ^ (n % 2) := by
  rw [Polynomial.map_map,
    show (unitarySatakeEvalHom z).toRingHom.comp (inertBaseChangeHom n η).toRingHom =
        (glSatakeEvalHom (inertTwistedSatakeTuple η z)).toRingHom from
      RingHom.ext fun f ↦ unitarySatakeEvalHom_inertBaseChangeHom η z f,
    glHeckePoly_generating_identity hq n, ← unramifiedSatakeInvPoly_def,
    unramifiedSatakeInvPoly_inert_quad n hη z]

/-- **Explicit Determinant Formula**: for $\eta^2 = 1$,
$b_{\mathrm{inert}}^{(\eta)}(T_{n, n}) = \eta^n$. -/
theorem inertBaseChangeHom_glHeckeGen_det (q n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) :
    inertBaseChangeHom n η (glHeckeGen q n n) =
      algebraMap ℂ (UnitarySatakeAlg n) ((η : ℂ) ^ n) :=
  unitarySatakeAlg_ext_eval fun z ↦ by
    rw [unitarySatakeEvalHom_inertBaseChangeHom, AlgHom.commutes, glSatakeEvalHom_glHeckeGen,
      sphericalHeckeScalar_self]
    have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg (Units.val : ℂˣ → ℂ) hη
    obtain ⟨σ, hσ⟩ := inertSatakeEmbed_perm_eq n η z
    rw [hσ]; simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i ↦ (inertSatakeEmbed n η z i : ℂ)), prod_inertIdxEquiv (M := ℂ)]
    simp only [inertSatakeEmbed, Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.prod_eq_one fun k _ ↦ by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        linear_combination (z k : ℂ) * (z k : ℂ)⁻¹ * hηsq + mul_inv_cancel₀ (z k).ne_zero,
      one_mul, show (η : ℂ) ^ n = (η : ℂ) ^ (2 * (n / 2) + n % 2) by congr 1; omega,
      pow_add, pow_mul, hηsq, one_pow, one_mul]; rfl

/-- Even/odd parity specialization of `inertBaseChangeHom_glHeckeGen_det`. -/
theorem inertBaseChangeHom_glHeckeGen_det_parity (q : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) :
    (∀ m : ℕ, inertBaseChangeHom (2 * m) η (glHeckeGen q (2 * m) (2 * m)) = 1) ∧
    (∀ m : ℕ, inertBaseChangeHom (2 * m + 1) η (glHeckeGen q (2 * m + 1) (2 * m + 1)) =
      algebraMap ℂ (UnitarySatakeAlg (2 * m + 1)) (η : ℂ)) := by
  have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg (Units.val : ℂˣ → ℂ) hη
  exact ⟨fun m ↦ by rw [inertBaseChangeHom_glHeckeGen_det q _ hη, pow_mul, hηsq, one_pow, map_one],
    fun m ↦ by rw [inertBaseChangeHom_glHeckeGen_det q _ hη, pow_succ, pow_mul, hηsq, one_pow,
      one_mul]⟩

private lemma prod_quad_eq_sum_esymm {m : ℕ} (η : ℂ) (w : Fin m → ℂ) :
    (∏ k : Fin m, (1 - C (η * w k) * X + X ^ 2)) =
      ∑ j ∈ Finset.range (m + 1), C ((-η) ^ j * MvPolynomial.aeval w (esymm (Fin m) ℂ j)) *
        X ^ j * (1 + X ^ 2) ^ (m - j) := by
  let A : Polynomial ℂ := 1 + X ^ 2; let B : Polynomial ℂ := -(C η * X)
  simp_rw [show ∀ k : Fin m, 1 - C (η * w k) * X + X ^ 2 = B * C (w k) + A from fun k ↦ by
    simp only [A, B, map_mul]; ring]
  rw [Finset.prod_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.pairwise_disjoint_powersetCard _ hij,
    show (Finset.univ : Finset (Fin m)).card = m by simp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      (∏ k ∈ t, B * C (w k)) * (∏ _k ∈ Finset.univ \ t, A) =
        (B ^ j * A ^ (m - j)) * C (∏ k ∈ t, w k) := fun t ht ↦ by
    have htc := (Finset.mem_powersetCard.mp ht).2
    have hsc : (Finset.univ \ t).card = m - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, htc, hsc, map_prod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum,
    show (∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ∏ k ∈ t, w k) =
        MvPolynomial.aeval w (esymm (Fin m) ℂ j) by simp [esymm, map_sum, map_prod],
    show B ^ j = C ((-η) ^ j) * X ^ j by
      rw [show B = C (-η) * X by simp [B], mul_pow, map_pow], map_mul]; ring

private lemma coeff_prod_quad_eq_sum {m : ℕ} (η : ℂ) (w : Fin m → ℂ) (d : ℕ) :
    (∏ k : Fin m, (1 - C (η * w k) * X + X ^ 2)).coeff d =
      ∑ j ∈ Finset.range (d + 1), (-η) ^ j * MvPolynomial.aeval w (esymm (Fin m) ℂ j) *
        ((1 + X ^ 2 : Polynomial ℂ) ^ (m - j)).coeff (d - j) := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff d) (prod_quad_eq_sum_esymm η w)
  change _ = (lcoeff ℂ d) _ at h; rw [map_sum] at h
  have hterm : ∀ j, (lcoeff ℂ d) (C ((-η) ^ j * MvPolynomial.aeval w (esymm (Fin m) ℂ j)) * X ^ j *
      (1 + X ^ 2) ^ (m - j)) = if j ≤ d then (-η) ^ j * MvPolynomial.aeval w (esymm (Fin m) ℂ j) *
        ((1 + X ^ 2 : Polynomial ℂ) ^ (m - j)).coeff (d - j) else 0 := fun j ↦ by
    change (C _ * X ^ j * (1 + X ^ 2) ^ (m - j)).coeff d = _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']; by_cases hjd : j ≤ d <;> simp [hjd]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j] at h; rw [h]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j) (fun j _ hne ↦ Finset.mem_range.mpr (by
      have : j ≤ d := by by_contra hc; exact hne (by simp [hc])
      omega)) (fun _ _ _ _ _ _ heq ↦ heq) (fun j hj hne ↦ ⟨j, Finset.mem_range.mpr (by
      have : j ≤ m := by by_contra hc; exact hne (by
        rw [esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega)]; simp)
      omega), by simpa [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)] using hne, rfl⟩)
    (fun j _ hne ↦ by
      have : j ≤ d := by by_contra hc; exact hne (by simp [hc])
      simp [this])

private lemma coeff_one_add_X_sq_pow : ∀ k : ℕ,
    ((1 + X ^ 2 : Polynomial ℂ) ^ k).coeff 0 = 1 ∧
    ((1 + X ^ 2 : Polynomial ℂ) ^ k).coeff 1 = 0 ∧
    ((1 + X ^ 2 : Polynomial ℂ) ^ k).coeff 2 = (k : ℂ)
  | 0 => by simp [coeff_one]
  | k + 1 => by
      obtain ⟨h0, h1, h2⟩ := coeff_one_add_X_sq_pow k; rw [pow_succ, mul_add, mul_one]
      exact ⟨by rw [coeff_add, coeff_mul_X_pow', h0]; simp,
        by rw [coeff_add, coeff_mul_X_pow', h1]; simp,
        by rw [coeff_add, coeff_mul_X_pow', h2, h0]; simp⟩

private lemma coeff_mul_one_sub_C_mul_X (Q : Polynomial ℂ) (c : ℂ) (d : ℕ) :
    (Q * (1 - C c * X)).coeff (d + 1) = Q.coeff (d + 1) - c * Q.coeff d := by
  rw [show Q * (1 - C c * X) = Q - C c * (Q * X) by ring, coeff_sub, coeff_C_mul, coeff_mul_X]

private lemma sum_pow_coeff_mul_one_sub (Q : Polynomial ℂ) (c : ℂ) : ∀ d : ℕ,
    ∑ j ∈ Finset.range (d + 1), c ^ (d - j) * (Q * (1 - C c * X)).coeff j = Q.coeff d
  | 0 => by simp
  | d + 1 => by
      have hshift : ∑ j ∈ Finset.range (d + 1), c ^ (d + 1 - j) * (Q * (1 - C c * X)).coeff j =
          c * ∑ j ∈ Finset.range (d + 1), c ^ (d - j) * (Q * (1 - C c * X)).coeff j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show d + 1 - j = (d - j) + 1 by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega, pow_succ]; ring
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, coeff_mul_one_sub_C_mul_X,
        hshift, sum_pow_coeff_mul_one_sub Q c d]; ring

private lemma prod_quad_coeff_zero_one_two {m : ℕ} (η : ℂ) (w : Fin m → ℂ) :
    (∏ k : Fin m, (1 - C (η * w k) * X + X ^ 2)).coeff 0 = 1 ∧
    (∏ k : Fin m, (1 - C (η * w k) * X + X ^ 2)).coeff 1 = -η * ∑ k : Fin m, w k ∧
    (∏ k : Fin m, (1 - C (η * w k) * X + X ^ 2)).coeff 2 =
      η ^ 2 * MvPolynomial.aeval w (esymm (Fin m) ℂ 2) + (m : ℂ) :=
  ⟨by rw [coeff_prod_quad_eq_sum]; simp [(coeff_one_add_X_sq_pow _).1],
   by rw [coeff_prod_quad_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
      simp [(coeff_one_add_X_sq_pow _).1, (coeff_one_add_X_sq_pow _).2.1],
   by rw [coeff_prod_quad_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [(coeff_one_add_X_sq_pow _).1, (coeff_one_add_X_sq_pow _).2.1,
        (coeff_one_add_X_sq_pow _).2.2]; ring⟩

/-- **Explicit Formula for $b_{\mathrm{inert}}^{(\eta)}(T_{n, 1})$**: for $\eta^2 = 1$,
$b_{\mathrm{inert}}^{(\eta)}(T_{n, 1})(z) = q^{(n - 1)/2} \eta (\sum_k (z_k + z_k^{-1}) +
(n \bmod 2))$. -/
theorem unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_one (q n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertBaseChangeHom n η (glHeckeGen q n 1)) =
      (q : ℂ) ^ ((((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) *
        ((η : ℂ) * ((∑ k : Fin (n / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) + ((n % 2 : ℕ) : ℂ))) := by
  rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glHeckeGen,
    sphericalHeckeScalar_eq_cpow_mul_sign_coeff,
    show (((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2 = ((n - 1 : ℕ) : ℝ) / 2 by simp]; congr 1
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (unramifiedSatakeInvPoly_inert_quad n hη z)
  have ⟨hq0, hq1, _⟩ := prod_quad_coeff_zero_one_two (η : ℂ)
    (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹)
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [hmod, pow_zero, mul_one, hq1] at hc; rw [hc, hmod]; simp
  · rw [hmod, pow_one, coeff_mul_one_sub_C_mul_X _ _ 0, hq0, hq1] at hc; rw [hc, hmod]; simp; ring

/-- **Explicit Formula for $b_{\mathrm{inert}}^{(\eta)}(T_{n, 2})$**: for $\eta^2 = 1$,
$b_{\mathrm{inert}}^{(\eta)}(T_{n, 2})(z) = q^{n - 2} (e_2(w) + (n \bmod 2) e_1(w) +
\lfloor n / 2 \rfloor)$ with $w_k = z_k + z_k^{-1}$. -/
theorem unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_two (q n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertBaseChangeHom n η (glHeckeGen q n 2)) =
      (q : ℂ) ^ ((((n - 2 : ℕ) : ℝ)) : ℂ) *
        (MvPolynomial.aeval (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹)
            (esymm (Fin (n / 2)) ℂ 2) +
          ((n % 2 : ℕ) : ℂ) * (∑ k : Fin (n / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) +
          ((n / 2 : ℕ) : ℂ)) := by
  rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glHeckeGen,
    sphericalHeckeScalar_eq_cpow_mul_sign_coeff,
    show (((2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / 2 = ((n - 2 : ℕ) : ℝ) by norm_num]; congr 1
  have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg (Units.val : ℂˣ → ℂ) hη
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) (unramifiedSatakeInvPoly_inert_quad n hη z)
  have ⟨_, hq1, hq2⟩ := prod_quad_coeff_zero_one_two (η : ℂ)
    (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹)
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [hmod, pow_zero, mul_one, hq2, hηsq] at hc; rw [hc, hmod]; simp
  · rw [hmod, pow_one, coeff_mul_one_sub_C_mul_X _ _ 1, hq1, hq2, hηsq] at hc
    rw [hc, hmod]; simp only [Nat.cast_one, one_mul, neg_sq, one_pow]
    linear_combination (∑ k : Fin (n / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) * hηsq

private def traceCoordPolyHom (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin m → ℤ) :=
  MvPolynomial.aeval fun k : Fin m ↦
    single (Pi.single k (1 : ℤ)) (1 : ℂ) + single (Pi.single k (-1 : ℤ)) (1 : ℂ)

private lemma laurentSatakeEval_traceCoordPolyHom {m : ℕ} (z : Fin m → ℂˣ)
    (P : MvPolynomial (Fin m) ℂ) :
    laurentSatakeEval z (traceCoordPolyHom m P) =
      MvPolynomial.aeval (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) P :=
  congrArg (fun φ ↦ φ P) (show (laurentSatakeEval z).comp (traceCoordPolyHom m) =
      MvPolynomial.aeval (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) from
    MvPolynomial.algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, traceCoordPolyHom, MvPolynomial.aeval_X, map_add,
        laurentSatakeEval_single, one_mul]
      have hp : ∀ a : ℤ, (∏ j : Fin m, (z j) ^ ((Pi.single k a : Fin m → ℤ) j)) = (z k) ^ a :=
        fun a ↦ by
          rw [Finset.prod_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
      rw [hp 1, hp (-1), zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val])

/-- Realization of symmetric polynomials in $w_k = z_k + z_k^{-1}$ inside `UnitarySatakeAlg n`. -/
def symmTraceToUnitarySatake (n : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin (n / 2)) ℂ →ₐ[ℂ] UnitarySatakeAlg n :=
  let ev (z : Fin (n / 2) → ℂˣ) : MvPolynomial (Fin (n / 2)) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹
  { toFun := fun P ↦ ⟨fun z ↦ ev z P.1, fun w z ↦ by
      change MvPolynomial.aeval _ P.1 = _
      rw [show (fun k : Fin (n / 2) ↦
          (unitaryWeylActTorus w z k : ℂ) + (unitaryWeylActTorus w z k : ℂ)⁻¹) =
          (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹) ∘ w.perm.symm by
        funext k; dsimp only [unitaryWeylActTorus, Function.comp_apply]
        cases w.sign k <;> simp [add_comm], ← MvPolynomial.aeval_rename, P.2 w.perm.symm],
      ⟨traceCoordPolyHom (n / 2) P.1, fun z ↦ (laurentSatakeEval_traceCoordPolyHom z P.1).symm⟩⟩
    map_one' := unitarySatakeAlg_ext_eval fun z ↦ map_one (ev z)
    map_mul' := fun _ _ ↦ unitarySatakeAlg_ext_eval fun z ↦ map_mul (ev z) _ _
    map_zero' := unitarySatakeAlg_ext_eval fun z ↦ map_zero (ev z)
    map_add' := fun _ _ ↦ unitarySatakeAlg_ext_eval fun z ↦ map_add (ev z) _ _
    commutes' := fun c ↦ unitarySatakeAlg_ext_eval fun z ↦ MvPolynomial.aeval_C _ c }

/-- Evaluation of `symmTraceToUnitarySatake n P` at $z$. -/
@[simp]
theorem unitarySatakeEvalHom_symmTraceToUnitarySatake {n : ℕ} (z : Fin (n / 2) → ℂˣ)
    (P : MvPolynomial.symmetricSubalgebra (Fin (n / 2)) ℂ) :
    unitarySatakeEvalHom z (symmTraceToUnitarySatake n P) =
      MvPolynomial.aeval (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹) P.1 := by rfl

/-- **Elementary Symmetric Generators in the Image of $b_{\mathrm{inert}}^{(\eta)}$**: for every
$n, r \in \mathbb{N}$ and $\eta^2 = 1$, $e_r(z_k + z_k^{-1}) \in \mathrm{im}\,
b_{\mathrm{inert}}^{(\eta)}$. -/
theorem symmTraceToUnitarySatake_esymm_mem_range (n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) (r : ℕ) :
    symmTraceToUnitarySatake n
        ⟨esymm (Fin (n / 2)) ℂ r, MvPolynomial.esymm_isSymmetric _ _ _⟩ ∈
      (inertBaseChangeHom n η).range := by
  let m := n / 2
  let Q (z : Fin m → ℂˣ) : Polynomial ℂ :=
    ∏ k : Fin m, (1 - C ((η : ℂ) * ((z k : ℂ) + (z k : ℂ)⁻¹)) * X + X ^ 2)
  have hQ_mem : ∀ d : ℕ, ∃ g ∈ (inertBaseChangeHom n η).range,
      ∀ z : Fin m → ℂˣ, unitarySatakeEvalHom z g = (Q z).coeff d := fun d ↦ by
    let cH (j : ℕ) := ((-1 : ℂ) ^ j) • inertBaseChangeHom n η (glSatakeEsymm n j)
    have hcH_mem : ∀ j, cH j ∈ (inertBaseChangeHom n η).range := fun j ↦
      Subalgebra.smul_mem _ (show inertBaseChangeHom n η (glSatakeEsymm n j) ∈
        (inertBaseChangeHom n η).range from ⟨_, rfl⟩) _
    have hcH_eval : ∀ j (z : Fin m → ℂˣ),
        unitarySatakeEvalHom z (cH j) = (Q z * (1 - C (η : ℂ) * X) ^ (n % 2)).coeff j :=
      fun j z ↦ by
        rw [← unramifiedSatakeInvPoly_inert_quad n hη z, coeff_unramifiedSatakeInvPoly]
        simp [cH, unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glSatakeEsymm]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · exact ⟨cH d, hcH_mem d, fun z ↦ by rw [hcH_eval d z, hmod, pow_zero, mul_one]⟩
    · refine ⟨∑ j ∈ Finset.range (d + 1), ((η : ℂ) ^ (d - j)) • cH j,
        Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _ (hcH_mem j) _, fun z ↦ by
          rw [map_sum]; simp_rw [map_smul, smul_eq_mul, hcH_eval _ z, hmod, pow_one]
          exact sum_pow_coeff_mul_one_sub (Q z) (η : ℂ) d⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      obtain ⟨gQ, hgQ_mem, hgQ_eval⟩ := hQ_mem r
      let coeffC (j : ℕ) : ℂ := ((1 + X ^ 2 : Polynomial ℂ) ^ (m - j)).coeff (r - j)
      let eElem (j : ℕ) : UnitarySatakeAlg n :=
        symmTraceToUnitarySatake n ⟨esymm (Fin (n / 2)) ℂ j, MvPolynomial.esymm_isSymmetric _ _ _⟩
      let rhs : UnitarySatakeAlg n :=
        ((-(η : ℂ)) ^ r) • (gQ - ∑ j ∈ Finset.range r, ((-(η : ℂ)) ^ j * coeffC j) • eElem j)
      have hrhs_mem : rhs ∈ (inertBaseChangeHom n η).range := Subalgebra.smul_mem _
        (Subalgebra.sub_mem _ hgQ_mem (Subalgebra.sum_mem _ fun j hj ↦
          Subalgebra.smul_mem _ (ih j (Finset.mem_range.mp hj)) _)) _
      suffices heq : eElem r = rhs by change eElem r ∈ _; rw [heq]; exact hrhs_mem
      apply unitarySatakeAlg_ext_eval; intro z
      rw [map_smul, map_sub, map_sum, hgQ_eval z]; simp_rw [map_smul, smul_eq_mul]
      have hQc := coeff_prod_quad_eq_sum (η : ℂ) (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) r
      rw [Finset.sum_range_succ, Nat.sub_self, (coeff_one_add_X_sq_pow (m - r)).1, mul_one] at hQc
      have hηinv : (-(η : ℂ)) ^ r * (-(η : ℂ)) ^ r = 1 := by
        rw [← mul_pow, neg_mul_neg, ← sq,
          show (η : ℂ) ^ 2 = 1 by simpa using congrArg (Units.val : ℂˣ → ℂ) hη, one_pow]
      change unitarySatakeEvalHom z (eElem r) = (-(η : ℂ)) ^ r * ((Q z).coeff r - _)
      rw [show (Q z).coeff r = _ from hQc, show ∑ j ∈ Finset.range r, (-(η : ℂ)) ^ j *
          MvPolynomial.aeval (fun k : Fin m ↦ (z k : ℂ) + (z k : ℂ)⁻¹) (esymm (Fin m) ℂ j) *
            ((1 + X ^ 2 : Polynomial ℂ) ^ (m - j)).coeff (r - j) =
          ∑ j ∈ Finset.range r, (-(η : ℂ)) ^ j * coeffC j * unitarySatakeEvalHom z (eElem j) from
        Finset.sum_congr rfl fun j _ ↦ by simp [coeffC, eElem]; ring, add_sub_cancel_left]
      change unitarySatakeEvalHom z (eElem r) = (-(η : ℂ)) ^ r *
        ((-(η : ℂ)) ^ r * unitarySatakeEvalHom z (eElem r))
      linear_combination -(unitarySatakeEvalHom z (eElem r)) * hηinv

private def chebPoly : ℕ → Polynomial ℂ
  | 0 => 2 | 1 => X | d + 2 => X * chebPoly (d + 1) - chebPoly d

private lemma chebPoly_aeval (d : ℕ) (z : ℂˣ) :
    Polynomial.aeval ((z : ℂ) + (z : ℂ)⁻¹) (chebPoly d) =
      (z : ℂ) ^ (d : ℤ) + (z : ℂ) ^ (-(d : ℤ)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih => match d with
    | 0 => simp [chebPoly]; ring | 1 => simp [chebPoly]
    | d + 2 =>
        simp only [chebPoly, map_sub, map_mul, Polynomial.aeval_X,
          ih (d + 1) (by omega), ih d (by omega), zpow_neg, zpow_natCast]
        have hz : (z : ℂ) ≠ 0 := z.ne_zero; field_simp [hz]; ring

/-- **Surjectivity of `symmTraceToUnitarySatake n`**: every $W(\mathrm{U}_n)$-invariant Laurent
polynomial is a symmetric polynomial in $Z_k + Z_k^{-1}$. -/
theorem symmTraceToUnitarySatake_surjective (n : ℕ) :
    Function.Surjective (symmTraceToUnitarySatake n) := fun g ↦ by
  let m := n / 2; obtain ⟨p, hp⟩ := g.is_laurent
  let w (z : Fin m → ℂˣ) (k : Fin m) : ℂ := (z k : ℂ) + (z k : ℂ)⁻¹
  let t (e : Fin m → ℤ) (z : Fin m → ℂˣ) (k : Fin m) : ℂ :=
    (z k : ℂ) ^ ((e k).natAbs : ℤ) + (z k : ℂ) ^ (-((e k).natAbs : ℤ))
  let P : MvPolynomial (Fin m) ℂ := (((2 ^ m : ℕ) : ℂ)⁻¹) • ∑ e ∈ p.coeff.support,
    p.coeff e • ∏ k : Fin m, Polynomial.aeval (MvPolynomial.X k) (chebPoly (e k).natAbs)
  have hP : ∀ z : Fin m → ℂˣ, MvPolynomial.aeval (w z) P = g.toFun z := fun z ↦ by
    have havg : ((2 ^ m : ℕ) : ℂ) * g.toFun z =
        ∑ ε : Fin m → Bool, laurentSatakeEval (unitaryWeylActTorus ⟨1, ε⟩ z) p := by
      simp_rw [show ∀ ε, laurentSatakeEval (unitaryWeylActTorus ⟨1, ε⟩ z) p = g.toFun z from
        fun ε ↦ by rw [← hp, g.inv ⟨1, ε⟩ z], Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∑ ε : Fin m → Bool, laurentSatakeEval (unitaryWeylActTorus ⟨1, ε⟩ z) p =
        ∑ e ∈ p.coeff.support, p.coeff e * ∏ k : Fin m, t e z k := by
      simp_rw [show ∀ ε, laurentSatakeEval (unitaryWeylActTorus ⟨1, ε⟩ z) p = ∑ e ∈ p.coeff.support,
          p.coeff e * ∏ k : Fin m, ((unitaryWeylActTorus ⟨1, ε⟩ z k : ℂ) ^ (e k)) from fun ε ↦ by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
        rw [map_finsuppSum, Finsupp.sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [laurentSatakeEval_single, ← Units.coeHom_apply, map_prod]
        congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp [Units.val_zpow_eq_zpow_val]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
      simp_rw [show ∀ k : Fin m,
          t e z k = ∑ b : Bool, ((if b then (z k)⁻¹ else z k : ℂˣ) : ℂ) ^ (e k) from fun k ↦ by
        rw [Fintype.sum_bool]; simp only [t, ↓reduceIte, Bool.false_eq_true,
          Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
        rcases Int.natAbs_eq (e k) with hpos | hneg
        · rw [← hpos, add_comm]
        · rw [show -((e k).natAbs : ℤ) = e k by omega, show ((e k).natAbs : ℤ) = -(e k) by omega],
        Fintype.prod_sum]
      exact Finset.sum_congr rfl fun ε _ ↦ Finset.prod_congr rfl fun k _ ↦ rfl
    have hP_eval : MvPolynomial.aeval (w z) P =
        (((2 ^ m : ℕ) : ℂ)⁻¹) * ∑ e ∈ p.coeff.support, p.coeff e * ∏ k : Fin m, t e z k := by
      simp only [P, map_smul, map_sum, map_prod, smul_eq_mul]; congr 1
      refine Finset.sum_congr rfl fun e _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; exact chebPoly_aeval _ (z k))
    rw [hP_eval, ← hsum, ← havg, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity : 2 ^ m ≠ 0)), one_mul]
  let Psymm : MvPolynomial (Fin (n / 2)) ℂ :=
    (((m.factorial : ℕ) : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin (n / 2)), MvPolynomial.rename σ P
  refine ⟨⟨Psymm, fun τ ↦ by
    simp only [Psymm, map_smul, map_sum, MvPolynomial.rename_rename]; congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ MvPolynomial.rename σ P)⟩,
    unitarySatakeAlg_ext_eval fun z ↦ ?_⟩
  rw [unitarySatakeEvalHom_symmTraceToUnitarySatake]
  simp only [Psymm, map_smul, map_sum, smul_eq_mul, MvPolynomial.aeval_rename]
  simp_rw [show ∀ σ : Equiv.Perm (Fin (n / 2)),
      MvPolynomial.aeval ((fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹) ∘ σ) P = g.toFun z from
    fun σ ↦ by
      rw [show (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹) ∘ σ =
          w (unitaryWeylActTorus ⟨σ.symm, fun _ ↦ false⟩ z) by
        funext k; simp [w, unitaryWeylActTorus], hP, g.inv ⟨σ.symm, fun _ ↦ false⟩ z],
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]; rfl

/-- **Surjectivity of Inert Base Change** (Clozel 1990; Labesse 2011 §4.4): for every $n \in
\mathbb{N}$ and $\eta^2 = 1$, $b_{\mathrm{inert}}^{(\eta)}$ is surjective. -/
theorem inertBaseChangeHom_surjective (n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) :
    Function.Surjective (inertBaseChangeHom n η) := fun g ↦ by
  obtain ⟨P, rfl⟩ := symmTraceToUnitarySatake_surjective n g
  obtain ⟨Q, rfl⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin (n / 2)) ℂ
    (le_of_eq (Fintype.card_fin (n / 2))) P
  change symmTraceToUnitarySatake n (MvPolynomial.esymmAlgHom (Fin (n / 2)) ℂ (n / 2) Q) ∈
    (inertBaseChangeHom n η).range
  induction Q using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
           exact Subalgebra.algebraMap_mem _ c
  | add _ _ h₁ h₂ => rw [map_add, map_add]; exact Subalgebra.add_mem _ h₁ h₂
  | mul_X _ i hp => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hp (by
      simpa [MvPolynomial.esymmAlgHom] using
        symmTraceToUnitarySatake_esymm_mem_range n hη (i.1 + 1))

end InertBaseChangeAlgebraHom

/-! ### 4. Low-Rank Computations ($n = 1, 2, 3$) and Hypothesis-Sharpness Counterexamples -/

section LowRankAndSharpness

/-- Explicit rank-$1$ split and inert base-change formulas ($\eta^2 = 1$). -/
theorem baseChange_fin_one (q : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) (α : Fin 1 → ℂˣ) :
    glSatakeEvalHom α (splitBaseChangeHom 1 (glHeckeGen q 1 1 ⊗ₜ[ℂ] 1)) = (α 0 : ℂ) ∧
    glSatakeEvalHom α (splitBaseChangeHom 1 (1 ⊗ₜ[ℂ] glHeckeGen q 1 1)) = (α 0 : ℂ)⁻¹ ∧
    glSatakeEvalHom α (splitBaseChangeHom 1 (glHeckeGen q 1 1 ⊗ₜ[ℂ] glHeckeGen q 1 1)) = 1 ∧
    inertBaseChangeHom 1 η (glHeckeGen q 1 1) = algebraMap ℂ (UnitarySatakeAlg 1) (η : ℂ) := by
  have h1 : ∀ β : Fin 1 → ℂˣ, glSatakeEvalHom β (glHeckeGen q 1 1) = (β 0 : ℂ) := fun β ↦ by
    rw [glSatakeEvalHom_glHeckeGen, sphericalHeckeScalar_self]; simp
  exact ⟨by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one, h1],
    by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, one_mul, h1]; simp,
    by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, h1, h1]; simp [(α 0).ne_zero],
    by simpa using inertBaseChangeHom_glHeckeGen_det q 1 hη⟩

/-- Explicit rank-$2$ split and inert base-change formulas ($\eta^2 = 1$). -/
theorem baseChange_fin_two (q : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) (α : Fin 2 → ℂˣ) (z : Fin 1 → ℂˣ) :
    glSatakeEvalHom α (splitBaseChangeHom 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1)) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) ∧
    glSatakeEvalHom α (splitBaseChangeHom 2 (1 ⊗ₜ[ℂ] glHeckeGen q 2 1)) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom 2 η (glHeckeGen q 2 1)) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((η : ℂ) * ((z 0 : ℂ) + (z 0 : ℂ)⁻¹)) ∧
    inertBaseChangeHom 2 η (glHeckeGen q 2 2) = 1 := by
  have h21 : ∀ β : Fin 2 → ℂˣ, glSatakeEvalHom β (glHeckeGen q 2 1) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((β 0 : ℂ) + (β 1 : ℂ)) := fun β ↦ by
    rw [glHeckeGen, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm,
      show (((1 : ℕ) : ℝ) * ((2 - 1 : ℕ) : ℝ) / 2 : ℝ) = 1 / 2 by norm_num]
    simp [esymm, Finset.powersetCard_one, Fin.sum_univ_two]
  exact ⟨by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, mul_one, h21],
    by rw [glSatakeEvalHom_splitBaseChangeHom_tmul, map_one, one_mul, h21]; simp,
    by simpa [Fin.sum_univ_one] using
        unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_one q 2 hη z,
    by rw [inertBaseChangeHom_glHeckeGen_det q 2 hη,
        show (η : ℂ) ^ 2 = 1 by simpa using congrArg (Units.val : ℂˣ → ℂ) hη, map_one]⟩

/-- Explicit rank-$3$ split base-change formulas on $T_{3, 1}$ and $T_{3, 2}$. -/
theorem splitBaseChangeHom_fin_three (q : ℕ) (α : Fin 3 → ℂˣ) :
    glSatakeEvalHom α (splitBaseChangeHom 3 (glHeckeGen q 3 1 ⊗ₜ[ℂ] 1)) =
      (q : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ) + (α 2 : ℂ)) ∧
    glSatakeEvalHom α (splitBaseChangeHom 3 (1 ⊗ₜ[ℂ] glHeckeGen q 3 1)) =
      (q : ℂ) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹ + (α 2 : ℂ)⁻¹) ∧
    glSatakeEvalHom α (splitBaseChangeHom 3 (glHeckeGen q 3 2 ⊗ₜ[ℂ] 1)) =
      (q : ℂ) * ((α 0 : ℂ) * (α 1 : ℂ) + (α 0 : ℂ) * (α 2 : ℂ) + (α 1 : ℂ) * (α 2 : ℂ)) ∧
    glSatakeEvalHom α (splitBaseChangeHom 3 (1 ⊗ₜ[ℂ] glHeckeGen q 3 2)) =
      (q : ℂ) * ((α 0 : ℂ)⁻¹ * (α 1 : ℂ)⁻¹ + (α 0 : ℂ)⁻¹ * (α 2 : ℂ)⁻¹ +
        (α 1 : ℂ)⁻¹ * (α 2 : ℂ)⁻¹) := by
  have hev : ∀ (r : ℕ), (((r : ℕ) : ℝ) * ((3 - r : ℕ) : ℝ) / 2 : ℝ) = 1 → ∀ β : Fin 3 → ℂˣ,
      glSatakeEvalHom β (glHeckeGen q 3 r) =
        (q : ℂ) * MvPolynomial.aeval (fun i ↦ (β i : ℂ)) (esymm (Fin 3) ℂ r) := fun r hr β ↦ by
    rw [glHeckeGen, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm, hr, Complex.ofReal_one,
      Complex.cpow_one]
  have he1 : ∀ β : Fin 3 → ℂ, MvPolynomial.aeval β (esymm (Fin 3) ℂ 1) = β 0 + β 1 + β 2 :=
    fun β ↦ by simp [esymm, Finset.powersetCard_one, Fin.sum_univ_three]
  have he2 : ∀ β : Fin 3 → ℂ, MvPolynomial.aeval β (esymm (Fin 3) ℂ 2) =
      β 0 * β 1 + β 0 * β 2 + β 1 * β 2 := fun β ↦ by
    have hc := coeff_unramifiedSatakeInvPoly β 2
    rw [show unramifiedSatakeInvPoly β = 1 - C (β 0 + β 1 + β 2) * X +
        C (β 0 * β 1 + β 0 * β 2 + β 1 * β 2) * X ^ 2 - C (β 0 * β 1 * β 2) * X ^ 3 by
      rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_three]; simp only [map_add, map_mul]; ring,
      coeff_sub, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow] at hc
    simpa using hc.symm
  have hs := glSatakeEvalHom_splitBaseChangeHom_tmul α
  exact ⟨by rw [hs, map_one, mul_one, hev 1 (by norm_num), he1],
    by rw [hs, map_one, one_mul, hev 1 (by norm_num), he1]; simp,
    by rw [hs, map_one, mul_one, hev 2 (by norm_num), he2],
    by rw [hs, map_one, one_mul, hev 2 (by norm_num), he2]; simp⟩

/-- **Explicit Rank-$3$ Inert Base-Change Formulas (Rogawski 1990 Ch. 4 for $\mathrm{U}(3)$)**:
directly at $z$, $T_{3, 1}(z) = q \eta (z + z^{-1} + 1)$, $T_{3, 2}(z) = q (z + z^{-1} + 1)$,
$T_{3, 3}(z) = \eta$; under $z \mapsto \eta z$, $T_{3, 1} \mapsto q (z + z^{-1} + \eta)$ and
$T_{3, 2} \mapsto q (\eta (z + z^{-1}) + 1)$. -/
theorem inertBaseChangeHom_fin_three_rogawski (q : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1) (z : ℂˣ) :
    unitarySatakeEvalHom (fun _ : Fin 1 ↦ z) (inertBaseChangeHom 3 η (glHeckeGen q 3 1)) =
      (q : ℂ) * ((η : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ + 1)) ∧
    unitarySatakeEvalHom (fun _ : Fin 1 ↦ z) (inertBaseChangeHom 3 η (glHeckeGen q 3 2)) =
      (q : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ + 1) ∧
    unitarySatakeEvalHom (fun _ : Fin 1 ↦ η * z) (inertBaseChangeHom 3 η (glHeckeGen q 3 1)) =
      (q : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ + (η : ℂ)) ∧
    unitarySatakeEvalHom (fun _ : Fin 1 ↦ η * z) (inertBaseChangeHom 3 η (glHeckeGen q 3 2)) =
      (q : ℂ) * ((η : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹) + 1) ∧
    inertBaseChangeHom 3 η (glHeckeGen q 3 3) = algebraMap ℂ (UnitarySatakeAlg 3) (η : ℂ) := by
  have hηsq : (η : ℂ) * (η : ℂ) = 1 := by simpa [sq] using congrArg (Units.val : ℂˣ → ℂ) hη
  have hηinv : (η : ℂ)⁻¹ = (η : ℂ) := inv_eq_of_mul_eq_one_left hηsq
  have he2 : ∀ w : Fin (3 / 2) → ℂ, MvPolynomial.aeval w (esymm (Fin (3 / 2)) ℂ 2) = 0 :=
    fun _ ↦ by rw [esymm, Finset.powersetCard_eq_empty.mpr (by
      rw [Finset.card_univ, Fintype.card_fin]; omega)]; simp
  have hq1 : (q : ℂ) ^ ((((3 - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = (q : ℂ) := by norm_num
  have hq2 : (q : ℂ) ^ ((((3 - 2 : ℕ) : ℝ)) : ℂ) = (q : ℂ) := by norm_num
  have hsum1 : ∀ c : ℂ, (∑ _k : Fin (3 / 2), c) = c := fun c ↦ by simp
  have h1 := unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_one q 3 hη
  have h2 := unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_two q 3 hη
  refine ⟨by simpa [hq1] using h1 (fun _ : Fin 1 ↦ z),
    by simpa [hq2, he2] using h2 (fun _ : Fin 1 ↦ z), ?_, ?_,
    by rw [inertBaseChangeHom_glHeckeGen_det q 3 hη, pow_succ,
      show (η : ℂ) ^ 2 = 1 by simpa [sq] using hηsq, one_mul]⟩
  · have h := h1 (fun _ : Fin 1 ↦ η * z); rw [hq1, hsum1] at h
    rw [h]; simp only [Units.val_mul, mul_inv_rev, hηinv, show ((3 % 2 : ℕ) : ℂ) = 1 by norm_num]
    linear_combination (q : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹) * hηsq
  · have h := h2 (fun _ : Fin 1 ↦ η * z); rw [hq2, he2, hsum1] at h
    rw [h]; simp only [zero_add, Units.val_mul, mul_inv_rev, hηinv,
      show ((3 % 2 : ℕ) : ℂ) = 1 by norm_num]; ring

/-- **Sharpness (Non-Injectivity of $b_{\mathrm{inert}}^{(\eta)}$ for $n \ge 1$)**:
$T_{n, n} \neq T_{n, n}^\vee$, yet they have the same image under $b_{\mathrm{inert}}^{(\eta)}$. -/
theorem inertBaseChangeHom_not_injective {n : ℕ} (hn : 1 ≤ n) {η : ℂˣ} (hη : η ^ 2 = 1) :
    ¬ Function.Injective (inertBaseChangeHom n η) := fun hinj ↦ by
  let α : Fin n → ℂˣ := fun i ↦ if i.1 = 0 then Units.mk0 2 two_ne_zero else 1
  have hev := congrArg (fun f ↦ glSatakeEvalHom α f)
    (hinj (inertBaseChangeHom_contragredient hη (glHeckeGen 1 n n)))
  rw [glSatakeEvalHom_contragredient, glSatakeEvalHom_glHeckeGen, glSatakeEvalHom_glHeckeGen,
    sphericalHeckeScalar_self, sphericalHeckeScalar_self] at hev
  have hprod : (∏ i : Fin n, (α i : ℂ)) = 2 := by
    rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)
      (fun i _ hi ↦ by simp [α, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]; simp [α]
  simp only [Units.val_inv_eq_inv_val, Finset.prod_inv_distrib, hprod] at hev; norm_num at hev

/-- **Sharpness (Rank-$2$ Non-Self-Dual Kernel Witness)**: for $q \neq 0$ and $\eta^2 = 1$,
$T_{2, 1} - T_{2, 2}^{-1} T_{2, 1} \neq 0$ yet lies in $\ker b_{\mathrm{inert}}^{(\eta)}$. -/
theorem inertBaseChangeHom_sharpness_rankTwo_ker {q : ℕ} (hq : q ≠ 0) {η : ℂˣ} (hη : η ^ 2 = 1) :
    glHeckeGen q 2 1 - (((glHeckeDetUnit q 2)⁻¹ : (GLSatakeAlg 2)ˣ) : GLSatakeAlg 2) *
        glHeckeGen q 2 1 ≠ 0 ∧
      glHeckeGen q 2 1 - (((glHeckeDetUnit q 2)⁻¹ : (GLSatakeAlg 2)ˣ) : GLSatakeAlg 2) *
        glHeckeGen q 2 1 ∈ RingHom.ker (inertBaseChangeHom 2 η) := by
  refine ⟨fun h0 ↦ ?_, by
    rw [← glSatakeContragredient_glHeckeGen q (n := 2) (r := 1) (by omega)]
    exact sub_contragredient_mem_ker_inertBaseChangeHom hη (glHeckeGen q 2 1)⟩
  let α : Fin 2 → ℂˣ := ![Units.mk0 2 two_ne_zero, 1]
  have hev := congrArg (fun f ↦ glSatakeEvalHom α f) h0
  rw [map_sub, map_zero, map_mul, (glSatakeEvalHom_glHeckeDetUnit q 2 α).2,
    glHeckeGen, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm,
    show MvPolynomial.aeval (fun i : Fin 2 ↦ (α i : ℂ)) (esymm (Fin 2) ℂ 1) = 3 by
      simp [esymm, Finset.powersetCard_one, Fin.sum_univ_two, α]; norm_num,
    show (∏ i : Fin 2, (α i : ℂ)) = 2 by simp [Fin.prod_univ_two, α],
    show ∀ c : ℂ, c * 3 - (2 : ℂ)⁻¹ * (c * 3) = c * (3 / 2 : ℂ) by intro c; ring] at hev
  exact mul_ne_zero (sphericalHeckeScalar_modulus_ne_zero hq 2 1) (by norm_num) hev

/-- **Sharpness (Dropping $\eta = \pm 1$)**: at $\eta = 2$,
$b_{\mathrm{inert}}^{(2)}(T_{n, n}^\vee) \neq b_{\mathrm{inert}}^{(2)}(T_{n, n})$ for $n \ge 1$. -/
theorem inertBaseChangeHom_sharpness_nonInvolutive_twist {n : ℕ} (hn : 1 ≤ n) :
    inertBaseChangeHom n (Units.mk0 2 two_ne_zero)
        (glSatakeContragredient n (glHeckeGen 1 n n)) ≠
      inertBaseChangeHom n (Units.mk0 2 two_ne_zero) (glHeckeGen 1 n n) := fun hEq ↦ by
  let η : ℂˣ := Units.mk0 2 two_ne_zero; let z : Fin (n / 2) → ℂˣ := fun _ ↦ 1
  have hev := congrArg (fun g ↦ unitarySatakeEvalHom z g) hEq
  rw [unitarySatakeEvalHom_inertBaseChangeHom, unitarySatakeEvalHom_inertBaseChangeHom,
    glSatakeEvalHom_contragredient, glSatakeEvalHom_glHeckeGen, glSatakeEvalHom_glHeckeGen,
    sphericalHeckeScalar_self, sphericalHeckeScalar_self] at hev
  obtain ⟨σ, hσ⟩ := inertSatakeEmbed_perm_eq n η z
  have hval : (∏ i : Fin n, (inertTwistedSatakeTuple η z i : ℂ)) = (2 : ℂ) ^ n := by
    rw [hσ]; simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i ↦ (inertSatakeEmbed n η z i : ℂ))]
    simp [show ∀ i : Fin n, (inertSatakeEmbed n η z i : ℂ) = 2 from fun i ↦ by
      unfold inertSatakeEmbed; cases inertIdxEquiv n i with
      | inl s => cases s <;> simp [η, z] | inr _ => simp [η]]
  change (∏ i : Fin n, (((inertTwistedSatakeTuple η z i)⁻¹ : ℂˣ) : ℂ)) =
    ∏ i : Fin n, (inertTwistedSatakeTuple η z i : ℂ) at hev
  simp only [Units.val_inv_eq_inv_val, Finset.prod_inv_distrib, hval] at hev
  have hpow : (2 : ℂ) ^ (2 * n) = 1 := by
    have hmul := congrArg (fun x : ℂ ↦ (2 : ℂ) ^ n * x) hev
    rw [mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), ← pow_add, ← two_mul] at hmul; exact hmul.symm
  have hnat : 2 ^ (2 * n) = 1 := by exact_mod_cast hpow
  have : 2 ^ 2 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega); omega

/-- **Sharpness (Contragredient Twist in $b_{\mathrm{split}}$)**: for $q \neq 0$,
$T_{2, 1} \otimes 1 - 1 \otimes T_{2, 1} \notin \ker b_{\mathrm{split}}$. -/
theorem splitBaseChangeHom_sharpness_untwisted_not_mem_ker {q : ℕ} (hq : q ≠ 0) :
    glHeckeGen q 2 1 ⊗ₜ[ℂ] (1 : GLSatakeAlg 2) - (1 : GLSatakeAlg 2) ⊗ₜ[ℂ] glHeckeGen q 2 1 ∉
      RingHom.ker (splitBaseChangeHom 2) := fun hker ↦ by
  have h0 : splitBaseChangeHom 2 (glHeckeGen q 2 1 ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] glHeckeGen q 2 1) = 0 := hker
  rw [map_sub] at h0; let α : Fin 2 → ℂˣ := fun _ ↦ Units.mk0 2 two_ne_zero
  have hev := congrArg (fun f ↦ glSatakeEvalHom α f) h0
  rw [map_sub, map_zero, (baseChange_fin_two q (one_pow 2) α (fun _ ↦ 1)).1,
    (baseChange_fin_two q (one_pow 2) α (fun _ ↦ 1)).2.1,
    show (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) -
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((α 0 : ℂ)⁻¹ + (α 1 : ℂ)⁻¹) =
      (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * 3 by simp only [α, Units.val_mk0]; ring] at hev
  exact mul_ne_zero (sphericalHeckeScalar_cpow_ne_zero hq _) (by norm_num) hev

end LowRankAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
