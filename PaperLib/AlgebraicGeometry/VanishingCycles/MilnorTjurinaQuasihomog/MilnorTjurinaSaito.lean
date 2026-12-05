/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.SebastianiThom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Milnor and Tjurina Algebras, Saito Quasihomogeneity, and ADE Singularities

This module develops the commutative-algebraic theory of isolated hypersurface singularities:
Milnor and Tjurina algebras, right- and contact-equivalence invariance, Saito's quasihomogeneous
equality $\mu(f) = \tau(f)$, the Milnor--Orlik weighted-homogeneous product formula via graded
Hilbert--Poincaré power series, Sebastiani--Thom quadratic suspension, and exact computations for
the Arnold--Brieskorn simple ($A_k, D_k, E_6, E_7, E_8$) plane-curve and surface singularities.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.MilnorMumfordCongruence

/-! ### Section 1: Canonical Milnor and Tjurina Algebras, Numbers, and Monotonicity -/

section CanonicalAPI
variable {σ k : Type*}

section CommRingAPI
variable [CommRing k]
/-- The Jacobian ideal $J(f) = (\partial_i f : i \in \sigma) \subseteq k[x]$. -/
noncomputable def jacobianIdeal (f : MvPolynomial σ k) : Ideal (MvPolynomial σ k) :=
  MvPolynomial.jacobianIdeal f

/-- Definitional unfolding of `jacobianIdeal`. -/
theorem jacobianIdeal_def (f : MvPolynomial σ k) :
    jacobianIdeal f = MvPolynomial.jacobianIdeal f := by rfl

/-- The Tjurina ideal $I^{\mathrm{Tj}}(f) = (f) + J(f) \subseteq k[x]$. -/
noncomputable def tjurinaIdeal (f : MvPolynomial σ k) : Ideal (MvPolynomial σ k) :=
  MvPolynomial.tjurinaIdeal f

/-- Definitional unfolding of `tjurinaIdeal`. -/
theorem tjurinaIdeal_def (f : MvPolynomial σ k) :
    tjurinaIdeal f = MvPolynomial.tjurinaIdeal f := by rfl

/-- The polynomial Milnor algebra $M(f) = k[x] / J(f)$. -/
abbrev MilnorAlgebra (f : MvPolynomial σ k) : Type _ := MvPolynomial.MilnorAlgebra f

/-- The polynomial Tjurina algebra $T(f) = k[x] / I^{\mathrm{Tj}}(f)$. -/
abbrev TjurinaAlgebra (f : MvPolynomial σ k) : Type _ := MvPolynomial.TjurinaAlgebra f

/-- The formal Jacobian ideal $J(f) \subseteq k\llbracket x \rrbracket$. -/
noncomputable def formalJacobianIdeal (f : MvPowerSeries σ k) : Ideal (MvPowerSeries σ k) :=
  MvPowerSeries.jacobianIdeal f

/-- Definitional unfolding of `formalJacobianIdeal`. -/
theorem formalJacobianIdeal_def (f : MvPowerSeries σ k) :
    formalJacobianIdeal f = MvPowerSeries.jacobianIdeal f := by rfl

/-- The formal Tjurina ideal $I^{\mathrm{Tj}}(f) \subseteq k\llbracket x \rrbracket$. -/
noncomputable def formalTjurinaIdeal (f : MvPowerSeries σ k) : Ideal (MvPowerSeries σ k) :=
  MvPowerSeries.tjurinaIdeal f

/-- Definitional unfolding of `formalTjurinaIdeal`. -/
theorem formalTjurinaIdeal_def (f : MvPowerSeries σ k) :
    formalTjurinaIdeal f = MvPowerSeries.tjurinaIdeal f := by rfl

/-- Monotonicity: the polynomial Jacobian ideal is contained in the Tjurina ideal. -/
theorem jacobianIdeal_le_tjurinaIdeal (f : MvPolynomial σ k) :
    jacobianIdeal f ≤ tjurinaIdeal f := RingTheory.jacobianIdeal_le_tjurinaIdeal _ f

/-- Monotonicity: the formal Jacobian ideal is contained in the formal Tjurina ideal. -/
theorem formalJacobianIdeal_le_formalTjurinaIdeal (f : MvPowerSeries σ k) :
    formalJacobianIdeal f ≤ formalTjurinaIdeal f := RingTheory.jacobianIdeal_le_tjurinaIdeal _ f
end CommRingAPI

section FieldAPI
variable [Field k]
/-- The polynomial Milnor number $\mu(f) = \mathrm{length}_k(M(f))$. -/
noncomputable def milnorNumber (f : MvPolynomial σ k) : ℕ∞ := MvPolynomial.milnorNumber f

/-- Definitional unfolding of `milnorNumber`. -/
theorem milnorNumber_def (f : MvPolynomial σ k) :
    milnorNumber f = MvPolynomial.milnorNumber f := by rfl

/-- The polynomial Tjurina number $\tau(f) = \mathrm{length}_k(T(f))$. -/
noncomputable def tjurinaNumber (f : MvPolynomial σ k) : ℕ∞ := MvPolynomial.tjurinaNumber f

/-- Definitional unfolding of `tjurinaNumber`. -/
theorem tjurinaNumber_def (f : MvPolynomial σ k) :
    tjurinaNumber f = MvPolynomial.tjurinaNumber f := by rfl

/-- Finiteness predicate $\mu(f) < \infty$ for a polynomial singularity. -/
def HasFiniteMilnorNumber (f : MvPolynomial σ k) : Prop := MvPolynomial.HasFiniteMilnorNumber f

/-- Definitional unfolding of `HasFiniteMilnorNumber`. -/
theorem hasFiniteMilnorNumber_def (f : MvPolynomial σ k) :
    HasFiniteMilnorNumber f ↔ MvPolynomial.HasFiniteMilnorNumber f := by rfl

/-- The formal Milnor number $\mu(f)$ in $k\llbracket x \rrbracket$. -/
noncomputable def formalMilnorNumber (f : MvPowerSeries σ k) : ℕ∞ := MvPowerSeries.milnorNumber f

/-- Definitional unfolding of `formalMilnorNumber`. -/
theorem formalMilnorNumber_def (f : MvPowerSeries σ k) :
    formalMilnorNumber f = MvPowerSeries.milnorNumber f := by rfl

/-- The formal Tjurina number $\tau(f)$ in $k\llbracket x \rrbracket$. -/
noncomputable def formalTjurinaNumber (f : MvPowerSeries σ k) : ℕ∞ := MvPowerSeries.tjurinaNumber f

/-- Definitional unfolding of `formalTjurinaNumber`. -/
theorem formalTjurinaNumber_def (f : MvPowerSeries σ k) :
    formalTjurinaNumber f = MvPowerSeries.tjurinaNumber f := by rfl

/-- The Tjurina number never exceeds the Milnor number: $\tau(f) \le \mu(f)$. -/
theorem tjurinaNumber_le_milnorNumber (f : MvPolynomial σ k) :
    tjurinaNumber f ≤ milnorNumber f := RingTheory.tjurinaNumber_le_milnorNumber _ f

/-- In $k\llbracket x \rrbracket$, the formal Tjurina number never exceeds the Milnor number. -/
theorem formalTjurinaNumber_le_formalMilnorNumber (f : MvPowerSeries σ k) :
    formalTjurinaNumber f ≤ formalMilnorNumber f := RingTheory.tjurinaNumber_le_milnorNumber _ f

/-- Finite Milnor number is equivalent to finite dimensionality of `MilnorAlgebra f`. -/
theorem hasFiniteMilnorNumber_iff_finite (f : MvPolynomial σ k) :
    HasFiniteMilnorNumber f ↔ Module.Finite k (MilnorAlgebra f) :=
  RingTheory.hasFiniteMilnorNumber_iff_finite _ f

/-- When `MilnorAlgebra f` is finite-dimensional, $\mu(f) = \dim_k M(f)$. -/
theorem milnorNumber_eq_finrank_of_finite (f : MvPolynomial σ k)
    [Module.Finite k (MilnorAlgebra f)] :
    milnorNumber f = (Module.finrank k (MilnorAlgebra f) : ℕ∞) := by
  rw [milnorNumber_def, MvPolynomial.milnorNumber_def, Module.length_eq_finrank]
end FieldAPI

private noncomputable def milnorAlgebraEquivQuot {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f : A) :
    (A ⧸ RingTheory.jacobianIdeal D f) ≃ₐ[k] RingTheory.MilnorAlgebra D f :=
  (Ideal.quotientEquivAlgOfEq k (RingTheory.ker_mkMilnor D f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (RingTheory.mkMilnor_surjective D f))

private lemma milnorAlgebraEquivQuot_mk {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f x : A) :
    milnorAlgebraEquivQuot D f (Ideal.Quotient.mk _ x) = RingTheory.mkMilnor D f x := rfl

private noncomputable def tjurinaAlgebraEquivQuot {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f : A) :
    (A ⧸ RingTheory.tjurinaIdeal D f) ≃ₐ[k] RingTheory.TjurinaAlgebra D f :=
  (Ideal.quotientEquivAlgOfEq k (RingTheory.ker_mkTjurina D f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (RingTheory.mkTjurina_surjective D f))

private lemma tjurinaAlgebraEquivQuot_mk {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f x : A) :
    tjurinaAlgebraEquivQuot D f (Ideal.Quotient.mk _ x) = RingTheory.mkTjurina D f x := rfl
end CanonicalAPI

/-! ### Section 2: Multivariate Chain Rule, Right-Equivalence, and Contact-Equivalence -/

section EquivalenceInvariance
open MvPolynomial (X C pderiv)

/-- Multivariate polynomial chain rule for $\varphi : k[x] \to k[y]$:
$\partial_j(\varphi(f)) = \sum_i \varphi(\partial_i f)\,\partial_j(\varphi(x_i))$. -/
theorem pderiv_algHom_apply {σ τ k : Type*} [Fintype σ] [CommRing k]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (f : MvPolynomial σ k) (j : τ) :
    pderiv j (φ f) = ∑ i : σ, φ (pderiv i f) * pderiv j (φ (X i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]; simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.pderiv_mul, hp, Finset.sum_mul, map_add, add_mul,
      Finset.sum_add_distrib]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_eq_single a]
      · simp [MvPolynomial.pderiv_X]
      · intro i _ hia; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne' hia]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha

/-- Multivariate chain rule specialized to a $k$-algebra automorphism of $k[x]$. -/
theorem pderiv_algEquiv_apply {σ k : Type*} [Fintype σ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (f : MvPolynomial σ k) (j : σ) :
    pderiv j (φ f) = ∑ i : σ, φ (pderiv i f) * pderiv j (φ (X i)) :=
  pderiv_algHom_apply φ.toAlgHom f j

private lemma jacobianIdeal_algEquiv_le_gen {σ τ k : Type*} [Finite σ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (f : MvPolynomial σ k) :
    jacobianIdeal (φ f) ≤ (jacobianIdeal f).map φ.toRingHom := by
  have := Fintype.ofFinite σ; rw [jacobianIdeal_def, RingTheory.jacobianIdeal_le_iff]; intro j
  change pderiv j (φ.toAlgHom f) ∈ (jacobianIdeal f).map φ.toRingHom; rw [pderiv_algHom_apply]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem φ.toRingHom (RingTheory.derivation_mem_jacobianIdeal _ f i))

private lemma jacobianIdeal_algEquiv_gen {σ τ k : Type*} [Finite σ] [Finite τ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (f : MvPolynomial σ k) :
    jacobianIdeal (φ f) = (jacobianIdeal f).map φ.toRingHom := by
  refine le_antisymm (jacobianIdeal_algEquiv_le_gen φ f) ?_
  have hmap := Ideal.map_mono (f := φ.toRingHom) (jacobianIdeal_algEquiv_le_gen φ.symm (φ f))
  rw [φ.symm_apply_apply, Ideal.map_map] at hmap
  rwa [show φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ from
    RingHom.ext fun x ↦ φ.apply_symm_apply x, Ideal.map_id] at hmap

/-- Under right-equivalence $f \mapsto \varphi(f)$, $J(\varphi(f)) = \varphi(J(f))$. -/
theorem jacobianIdeal_algEquiv {σ k : Type*} [Finite σ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (f : MvPolynomial σ k) :
    jacobianIdeal (φ f) = (jacobianIdeal f).map φ.toRingHom := jacobianIdeal_algEquiv_gen φ f

private noncomputable def milnorAlgebraEquivOfAlgEquivGen {σ τ k : Type*} [Finite σ] [Finite τ]
    [CommRing k] (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (f : MvPolynomial σ k) :
    MilnorAlgebra f ≃ₐ[k] MilnorAlgebra (φ f) :=
  (milnorAlgebraEquivQuot _ f).symm.trans <| (Ideal.quotientEquivAlg (MvPolynomial.jacobianIdeal f)
    (MvPolynomial.jacobianIdeal (φ f)) φ (jacobianIdeal_algEquiv_gen φ f)).trans
      (milnorAlgebraEquivQuot _ (φ f))

/-- Canonical $k$-algebra isomorphism $M(f) \simeq_k M(\varphi(f))$ under right-equivalence. -/
noncomputable def milnorAlgebraEquivOfAlgEquiv {σ k : Type*} [Finite σ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (f : MvPolynomial σ k) :
    MilnorAlgebra f ≃ₐ[k] MilnorAlgebra (φ f) := milnorAlgebraEquivOfAlgEquivGen φ f

/-- Action of `milnorAlgebraEquivOfAlgEquiv` on canonical quotient generators. -/
@[simp] theorem milnorAlgebraEquivOfAlgEquiv_apply {σ k : Type*} [Finite σ] [CommRing k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (f p : MvPolynomial σ k) :
    milnorAlgebraEquivOfAlgEquiv φ f (MvPolynomial.mkMilnor f p) =
      MvPolynomial.mkMilnor (φ f) (φ p) := by
  simp only [milnorAlgebraEquivOfAlgEquiv, milnorAlgebraEquivOfAlgEquivGen, AlgEquiv.trans_apply]
  rw [← milnorAlgebraEquivQuot_mk pderiv f p, AlgEquiv.symm_apply_apply]
  exact milnorAlgebraEquivQuot_mk pderiv (φ f) (φ p)

/-- Right-equivalence invariance of the polynomial Milnor number: $\mu(\varphi(f)) = \mu(f)$. -/
theorem milnorNumber_algEquiv {σ k : Type*} [Finite σ] [Field k]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (f : MvPolynomial σ k) :
    milnorNumber (φ f) = milnorNumber f := by
  simpa [milnorNumber_def, MvPolynomial.milnorNumber_def] using
    (milnorAlgebraEquivOfAlgEquiv φ f).toLinearEquiv.symm.length_eq

private lemma ringTheory_tjurinaIdeal_unit_mul {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (u : Aˣ) (f : A) :
    RingTheory.tjurinaIdeal D ((u : A) * f) = RingTheory.tjurinaIdeal D f := by
  have hle : ∀ (v : Aˣ) (g : A),
      RingTheory.tjurinaIdeal D ((v : A) * g) ≤ RingTheory.tjurinaIdeal D g := fun v g ↦ by
    rw [RingTheory.tjurinaIdeal_le_iff]
    refine ⟨Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal D g), fun i ↦ ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal D g i))
      (Ideal.mul_mem_right _ _ (RingTheory.self_mem_tjurinaIdeal D g))
  exact le_antisymm (hle u f) (by simpa [← mul_assoc] using hle u⁻¹ ((u : A) * f))

/-- Multiplying $f$ by a unit in $k[x]$ leaves its Tjurina ideal unchanged. -/
theorem tjurinaIdeal_unit_mul {σ k : Type*} [CommRing k]
    (u : (MvPolynomial σ k)ˣ) (f : MvPolynomial σ k) :
    tjurinaIdeal ((u : MvPolynomial σ k) * f) = tjurinaIdeal f :=
  ringTheory_tjurinaIdeal_unit_mul _ u f

/-- Contact-equivalence transformation:
$I^{\mathrm{Tj}}(u \cdot \varphi(f)) = \varphi(I^{\mathrm{Tj}}(f))$. -/
theorem tjurinaIdeal_contactEquiv {σ k : Type*} [Finite σ] [CommRing k]
    (u : (MvPolynomial σ k)ˣ) (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (f : MvPolynomial σ k) :
    tjurinaIdeal ((u : MvPolynomial σ k) * φ f) = (tjurinaIdeal f).map φ.toRingHom := by
  rw [tjurinaIdeal_unit_mul, tjurinaIdeal_def, tjurinaIdeal_def]
  change RingTheory.tjurinaIdeal _ (φ f) = (RingTheory.tjurinaIdeal _ f).map φ.toRingHom
  rw [RingTheory.tjurinaIdeal_def, RingTheory.tjurinaIdeal_def, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, show RingTheory.jacobianIdeal pderiv (φ f) =
      (RingTheory.jacobianIdeal pderiv f).map φ.toRingHom from jacobianIdeal_algEquiv φ f]; rfl

/-- Canonical $k$-algebra isomorphism $T(f) \simeq_k T(u \cdot \varphi(f))$ under contact
equivalence. -/
noncomputable def tjurinaAlgebraEquivOfContactEquiv {σ k : Type*} [Finite σ] [CommRing k]
    (u : (MvPolynomial σ k)ˣ) (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (f : MvPolynomial σ k) :
    TjurinaAlgebra f ≃ₐ[k] TjurinaAlgebra ((u : MvPolynomial σ k) * φ f) :=
  (tjurinaAlgebraEquivQuot _ f).symm.trans <| (Ideal.quotientEquivAlg (MvPolynomial.tjurinaIdeal f)
    (MvPolynomial.tjurinaIdeal ((u : MvPolynomial σ k) * φ f)) φ
    (tjurinaIdeal_contactEquiv u φ f)).trans
      (tjurinaAlgebraEquivQuot _ ((u : MvPolynomial σ k) * φ f))

/-- Action of `tjurinaAlgebraEquivOfContactEquiv` on canonical quotient generators. -/
@[simp] theorem tjurinaAlgebraEquivOfContactEquiv_apply {σ k : Type*} [Finite σ] [CommRing k]
    (u : (MvPolynomial σ k)ˣ) (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (f p : MvPolynomial σ k) :
    tjurinaAlgebraEquivOfContactEquiv u φ f (MvPolynomial.mkTjurina f p) =
      MvPolynomial.mkTjurina ((u : MvPolynomial σ k) * φ f) (φ p) := by
  simp only [tjurinaAlgebraEquivOfContactEquiv, AlgEquiv.trans_apply]
  rw [← tjurinaAlgebraEquivQuot_mk pderiv f p, AlgEquiv.symm_apply_apply]
  exact tjurinaAlgebraEquivQuot_mk pderiv ((u : MvPolynomial σ k) * φ f) (φ p)

/-- Contact-equivalence invariance of the polynomial Tjurina number:
$\tau(u \cdot \varphi(f)) = \tau(f)$. -/
theorem tjurinaNumber_contactEquiv {σ k : Type*} [Finite σ] [Field k]
    (u : (MvPolynomial σ k)ˣ) (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (f : MvPolynomial σ k) :
    tjurinaNumber ((u : MvPolynomial σ k) * φ f) = tjurinaNumber f := by
  simpa [tjurinaNumber_def, MvPolynomial.tjurinaNumber_def] using
    (tjurinaAlgebraEquivOfContactEquiv u φ f).toLinearEquiv.symm.length_eq

/-- Multiplying $f \in k\llbracket x \rrbracket$ by a unit leaves its formal Tjurina ideal
unchanged. -/
theorem formalTjurinaIdeal_unit_mul {σ k : Type*} [CommRing k]
    (u : (MvPowerSeries σ k)ˣ) (f : MvPowerSeries σ k) :
    formalTjurinaIdeal ((u : MvPowerSeries σ k) * f) = formalTjurinaIdeal f :=
  ringTheory_tjurinaIdeal_unit_mul _ u f

/-- Canonical $k$-algebra isomorphism $T(f) \simeq_k T(u \cdot f)$ in $k\llbracket x \rrbracket$. -/
noncomputable def formalTjurinaAlgebraEquivOfUnitMul {σ k : Type*} [CommRing k]
    (u : (MvPowerSeries σ k)ˣ) (f : MvPowerSeries σ k) :
    MvPowerSeries.TjurinaAlgebra f ≃ₐ[k]
      MvPowerSeries.TjurinaAlgebra ((u : MvPowerSeries σ k) * f) :=
  (tjurinaAlgebraEquivQuot _ f).symm.trans <|
    (Ideal.quotientEquivAlgOfEq k (ringTheory_tjurinaIdeal_unit_mul _ u f).symm).trans
      (tjurinaAlgebraEquivQuot _ ((u : MvPowerSeries σ k) * f))

private lemma quotientEquivAlgOfEq_mk {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {I J : Ideal A} (h : I = J) (x : A) :
    Ideal.quotientEquivAlgOfEq k h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  subst h; rfl

private lemma tjurinaAlgebraEquivOfUnitMul_mk {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (u : Aˣ) (f p : A) :
    ((tjurinaAlgebraEquivQuot D f).symm.trans <|
      (Ideal.quotientEquivAlgOfEq k (ringTheory_tjurinaIdeal_unit_mul D u f).symm).trans
        (tjurinaAlgebraEquivQuot D ((u : A) * f))) (RingTheory.mkTjurina D f p) =
      RingTheory.mkTjurina D ((u : A) * f) p := by
  simp only [AlgEquiv.trans_apply]
  rw [← tjurinaAlgebraEquivQuot_mk D f p, AlgEquiv.symm_apply_apply, quotientEquivAlgOfEq_mk,
    tjurinaAlgebraEquivQuot_mk]

/-- Action of `formalTjurinaAlgebraEquivOfUnitMul` on canonical quotient generators. -/
@[simp] theorem formalTjurinaAlgebraEquivOfUnitMul_apply {σ k : Type*} [CommRing k]
    (u : (MvPowerSeries σ k)ˣ) (f p : MvPowerSeries σ k) :
    formalTjurinaAlgebraEquivOfUnitMul u f (MvPowerSeries.mkTjurina f p) =
      MvPowerSeries.mkTjurina ((u : MvPowerSeries σ k) * f) p :=
  tjurinaAlgebraEquivOfUnitMul_mk _ u f p

/-- Unit-multiplication invariance of the formal Tjurina number in $k\llbracket x \rrbracket$. -/
theorem formalTjurinaNumber_unit_mul {σ k : Type*} [Field k]
    (u : (MvPowerSeries σ k)ˣ) (f : MvPowerSeries σ k) :
    formalTjurinaNumber ((u : MvPowerSeries σ k) * f) = formalTjurinaNumber f := by
  simpa [formalTjurinaNumber_def, MvPowerSeries.tjurinaNumber_def] using
    (formalTjurinaAlgebraEquivOfUnitMul u f).toLinearEquiv.symm.length_eq
end EquivalenceInvariance

/-! ### Section 3: Weighted Euler Identity, Hilbert--Poincaré Series, and Milnor--Orlik Formula -/

section WeightedEulerAndHilbertPoincare
open MvPolynomial (pderiv IsWeightedHomogeneous weightedHomogeneousComponent
  weightedHomogeneousSubmodule)

/-- Weighted Euler identity: $\sum_i w_i x_i \partial_i f = d f$ for $w$-homogeneous $f$. -/
theorem weighted_euler_identity {σ k : Type*} [Fintype σ] [CommSemiring k]
    {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) :
    ∑ i : σ, MvPolynomial.C (w i : k) * MvPolynomial.X i * pderiv i f =
      MvPolynomial.C (d : k) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp_rw [fun i : σ ↦ show w i • (MvPolynomial.X i * pderiv i f) =
    MvPolynomial.C (w i : k) * MvPolynomial.X i * pderiv i f by
    rw [nsmul_eq_mul, MvPolynomial.C_eq_natCast, mul_assoc],
    nsmul_eq_mul, MvPolynomial.C_eq_natCast] at h; exact h

/-- Saito's quasihomogeneous equality $\tau(f) = \mu(f)$ when $(d : k) \neq 0$. -/
theorem tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous {σ k : Type*} [Finite σ] [Field k]
    {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hd : (d : k) ≠ 0) : tjurinaNumber f = milnorNumber f :=
  MvPolynomial.tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hf hd

/-- Graded Hilbert--Poincaré power series $P_M(t) = \sum_{m \ge 0} (\dim_k M_m) t^m$. -/
noncomputable def hilbertPoincareSeries (k : Type*) [Field k]
    (M : ℕ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ (Module.finrank k (M m) : ℤ)

/-- Definitional unfolding of `hilbertPoincareSeries`. -/
theorem hilbertPoincareSeries_def (k : Type*) [Field k]
    (M : ℕ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] :
    hilbertPoincareSeries k M = PowerSeries.mk fun m ↦ (Module.finrank k (M m) : ℤ) := by rfl

/-- Coefficient extraction for `hilbertPoincareSeries`. -/
@[simp] theorem coeff_hilbertPoincareSeries (k : Type*) [Field k]
    (M : ℕ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] (m : ℕ) :
    PowerSeries.coeff m (hilbertPoincareSeries k M) = (Module.finrank k (M m) : ℤ) := by
  simp [hilbertPoincareSeries_def]

/-- Congruence of Hilbert--Poincaré series under degreewise $k$-linear equivalences. -/
theorem hilbertPoincareSeries_congr {k : Type*} [Field k]
    {M N : ℕ → Type*} [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)]
    [∀ m, AddCommGroup (N m)] [∀ m, Module k (N m)] (e : ∀ m, M m ≃ₗ[k] N m) :
    hilbertPoincareSeries k M = hilbertPoincareSeries k N := by ext m; simp [(e m).finrank_eq]

/-- An ideal $I \subseteq k[x]$ is $w$-homogeneous if it contains all $w$-homogeneous components
of its elements. -/
def IsWeightedHomogeneousIdeal {σ k : Type*} [CommSemiring k]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ p ∈ I, ∀ m : ℕ, weightedHomogeneousComponent w m p ∈ I

/-- Definitional unfolding of `IsWeightedHomogeneousIdeal`. -/
theorem isWeightedHomogeneousIdeal_def {σ k : Type*} [CommSemiring k]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) :
    IsWeightedHomogeneousIdeal w I ↔
      ∀ p ∈ I, ∀ m : ℕ, weightedHomogeneousComponent w m p ∈ I := by rfl

/-- The degree-$m$ weighted graded piece of $k[x]/I$ as a $k$-submodule. -/
noncomputable def weightedQuotientPiece {σ k : Type*} [CommRing k]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ k I).toLinearMap (weightedHomogeneousSubmodule k w m)

/-- Definitional unfolding of `weightedQuotientPiece`. -/
theorem weightedQuotientPiece_def {σ k : Type*} [CommRing k]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    weightedQuotientPiece w I m =
      Submodule.map (Ideal.Quotient.mkₐ k I).toLinearMap
        (weightedHomogeneousSubmodule k w m) := by rfl

private lemma coeff_X_pow_mul (a m : ℕ) (g : PowerSeries ℤ) :
    PowerSeries.coeff m (PowerSeries.X ^ a * g) =
      if a ≤ m then PowerSeries.coeff (m - a) g else 0 := by
  rw [PowerSeries.coeff_mul]; split_ifs with h
  · rw [Finset.sum_eq_single (a, m - a)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne; rw [PowerSeries.coeff_X_pow]; split_ifs with h1
      · exact False.elim (hne (Prod.ext h1 (by have := Finset.mem_antidiagonal.mp hp; omega)))
      · simp
    · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le h)) hmem
  · refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [PowerSeries.coeff_X_pow]
    have := Finset.mem_antidiagonal.mp hp; simp [show p.1 ≠ a by omega]

/-- Abstract exact graded regular-element step: $P_Q(t) = (1 - t^e) P_M(t)$. -/
theorem hilbertPoincareSeries_quotient_of_graded_exact {k : Type*} [Field k]
    {M Q : ℕ → Type*} [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)]
    [∀ m, Module.Finite k (M m)] [∀ m, AddCommGroup (Q m)] [∀ m, Module k (Q m)]
    (e : ℕ) (hlow : ∀ m < e, Nonempty (M m ≃ₗ[k] Q m))
    (hstep : ∀ n : ℕ, ∃ (μ : M n →ₗ[k] M (n + e)) (π : M (n + e) →ₗ[k] Q (n + e)),
      Function.Injective μ ∧ Function.Surjective π ∧ LinearMap.range μ = LinearMap.ker π) :
    hilbertPoincareSeries k Q = (1 - PowerSeries.X ^ e) * hilbertPoincareSeries k M := by
  ext m; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, coeff_hilbertPoincareSeries,
    coeff_hilbertPoincareSeries]
  split_ifs with hm
  · rw [coeff_hilbertPoincareSeries]; have hne : m - e + e = m := Nat.sub_add_cancel hm
    obtain ⟨μ, π, hμ, hπ, hex⟩ := hstep (m - e)
    have hfin := LinearMap.finrank_range_add_finrank_ker π
    rw [(LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hπ)).finrank_eq, ← hex,
      (LinearEquiv.ofInjective μ hμ).symm.finrank_eq, hne] at hfin; omega
  · rw [sub_zero]; obtain ⟨eqv⟩ := hlow m (Nat.lt_of_not_ge hm)
    exact congrArg Nat.cast eqv.symm.finrank_eq

private lemma finite_weightedHomogeneousSubmodule {σ k : Type*} [Finite σ] [Field k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    Module.Finite k (weightedHomogeneousSubmodule k w m) := by
  classical
  have := Fintype.ofFinite σ
  let S := {d : σ →₀ ℕ // Finsupp.weight w d = m}
  let f : S → (σ → Fin (m + 1)) := fun d i ↦ ⟨d.1 i, by
    have hwt : ∑ j : σ, d.1 j * w j = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using d.2
    have := Finset.single_le_sum (f := fun j ↦ d.1 j * w j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have := Nat.le_mul_of_pos_right (d.1 i) (hw i); omega⟩
  have : Finite S := Finite.of_injective f fun _ _ h ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun h i)
  let φ : weightedHomogeneousSubmodule k w m →ₗ[k] (S → k) :=
    { toFun := fun p d ↦ p.1.coeff d.1
      map_add' := fun p q ↦ funext fun d ↦ by
        change (p.1 + q.1).coeff d.1 = _; rw [AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ MvPolynomial.coeff_smul _ _ _ }
  refine Module.Finite.of_injective φ fun p₁ p₂ hEq ↦
    Subtype.ext (MvPolynomial.ext p₁.1 p₂.1 fun d ↦ ?_)
  by_cases hd : Finsupp.weight w d = m
  · exact congrFun hEq ⟨d, hd⟩
  · rw [p₁.2.coeff_eq_zero d hd, p₂.2.coeff_eq_zero d hd]

private lemma weightedHomogeneousComponent_mul_of_isWeightedHomogeneous {σ k : Type*}
    [CommSemiring k] {w : σ → ℕ} {e : ℕ} {g : MvPolynomial σ k}
    (hg : g.IsWeightedHomogeneous w e) (b : MvPolynomial σ k) (m : ℕ) :
    weightedHomogeneousComponent w m (b * g) =
      if e ≤ m then weightedHomogeneousComponent w (m - e) b * g else 0 := by
  classical
  ext d; rw [MvPolynomial.coeff_weightedHomogeneousComponent]; by_cases hm : e ≤ m
  · simp only [hm, ↓reduceIte]; by_cases hwd : Finsupp.weight w d = m
    · simp only [hwd, ↓reduceIte, MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      have hxd : Finsupp.weight w x.1 + Finsupp.weight w x.2 = m := by
        rw [← map_add, Finset.mem_antidiagonal.mp hx, hwd]
      by_cases hgx : g.coeff x.2 = 0; · simp [hgx]
      · simp [show Finsupp.weight w x.1 = m - e by have := hg hgx; omega]
    · simp only [hwd, ↓reduceIte, MvPolynomial.coeff_mul]; symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hgx : g.coeff x.2 = 0; · simp [hgx]
      · have hxd : Finsupp.weight w x.1 + e = Finsupp.weight w d := by
          rw [← hg hgx, ← map_add, Finset.mem_antidiagonal.mp hx]
        simp [show Finsupp.weight w x.1 ≠ m - e by omega]
  · simp only [hm, ↓reduceIte, AddMonoidAlgebra.coeff_zero]; split_ifs with hwd
    · rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hgx : g.coeff x.2 = 0; · simp [hgx]
      · have hge := hg hgx
        have hadd := congrArg (Finsupp.weight w) (Finset.mem_antidiagonal.mp hx)
        rw [map_add, hwd, hge] at hadd; omega
    · rfl

private lemma isWeightedHomogeneousIdeal_ofList {σ k : Type*} [CommRing k]
    {w : σ → ℕ} {gs : List (MvPolynomial σ k)}
    (hgs : ∀ g ∈ gs, ∃ e : ℕ, g.IsWeightedHomogeneous w e) :
    IsWeightedHomogeneousIdeal w (Ideal.ofList gs) := by
  induction gs with
  | nil => intro p hp m; rw [Ideal.ofList_nil, Ideal.mem_bot] at hp ⊢; rw [hp, map_zero]
  | cons g gs ih =>
    rw [Ideal.ofList_cons, sup_comm]; obtain ⟨e, hg⟩ := hgs g List.mem_cons_self
    have hI := ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg')
    intro p hp m; obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_add, mul_comm g b, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous hg]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (hI a ha m)) ?_; split_ifs
    · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.zero_mem _

private lemma finite_weightedQuotientPiece {σ k : Type*} [Finite σ] [Field k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    Module.Finite k (weightedQuotientPiece w I m) :=
  have := finite_weightedHomogeneousSubmodule (k := k) w hw m
  Module.Finite.map _ (Ideal.Quotient.mkₐ k I).toLinearMap

private noncomputable def weightedQuotientPieceBotEquiv {σ k : Type*} [CommRing k]
    (w : σ → ℕ) (m : ℕ) :
    weightedQuotientPiece w (⊥ : Ideal (MvPolynomial σ k)) m ≃ₗ[k]
      weightedHomogeneousSubmodule k w m := by
  let f : weightedHomogeneousSubmodule k w m →ₗ[k]
      weightedQuotientPiece w (⊥ : Ideal (MvPolynomial σ k)) m :=
    LinearMap.codRestrict _ ((Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial σ k))).toLinearMap.comp
      (weightedHomogeneousSubmodule k w m).subtype) fun ⟨p, hp⟩ ↦ ⟨p, hp, rfl⟩
  refine (LinearEquiv.ofBijective f ⟨fun ⟨p₁, _⟩ ⟨p₂, _⟩ hEq ↦ Subtype.ext <| by
      simpa [f, Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] using congrArg Subtype.val hEq,
    fun ⟨_, p, hp, hy⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hy⟩⟩).symm

/-- Graded regular-element Hilbert--Poincaré step for polynomial quotients:
$P_{k[x]/(I,g)}(t) = (1 - t^e) P_{k[x]/I}(t)$. -/
theorem hilbertPoincareSeries_quotient_sup_span_singleton {σ k : Type*} [Finite σ] [Field k]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {I : Ideal (MvPolynomial σ k)}
    (hI : IsWeightedHomogeneousIdeal w I) {e : ℕ} {g : MvPolynomial σ k}
    (hg : g.IsWeightedHomogeneous w e) (hreg : IsSMulRegular (MvPolynomial σ k ⧸ I) g) :
    hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w (I ⊔ Ideal.span {g}) m) =
      (1 - PowerSeries.X ^ e) * hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w I m) := by
  have : ∀ m, Module.Finite k (weightedQuotientPiece w I m) :=
    fun m ↦ finite_weightedQuotientPiece w hw I m
  let J := I ⊔ Ideal.span {g}
  let qMap : MvPolynomial σ k ⧸ I →ₗ[k] MvPolynomial σ k ⧸ J :=
    (Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ k J) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha)).toLinearMap
  let πm : ∀ m : ℕ, weightedQuotientPiece w I m →ₗ[k] weightedQuotientPiece w J m := fun m ↦
    LinearMap.codRestrict (weightedQuotientPiece w J m)
      (qMap.comp (weightedQuotientPiece w I m).subtype) fun ⟨_, p, hp, hp_eq⟩ ↦
      ⟨p, hp, congrArg qMap hp_eq⟩
  have hπm_surj : ∀ m, Function.Surjective (πm m) := fun m ⟨_, p, hp, hy⟩ ↦
    ⟨⟨Ideal.Quotient.mkₐ k I p, ⟨p, hp, rfl⟩⟩, Subtype.ext hy⟩
  refine hilbertPoincareSeries_quotient_of_graded_exact e ?_ ?_
  · intro m hm; refine ⟨LinearEquiv.ofBijective (πm m) ⟨?_, hπm_surj m⟩⟩
    intro ⟨x₁, p₁, hp₁, hEq₁⟩ ⟨x₂, p₂, hp₂, hEq₂⟩ hEq
    have hv : qMap x₁ = qMap x₂ := congrArg Subtype.val hEq; rw [← hEq₁, ← hEq₂] at hv
    have hsub : Ideal.Quotient.mkₐ k J (p₁ - p₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
    obtain ⟨a, ha, c, hc, hp_sum⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have hcomp :=
      IsWeightedHomogeneous.weightedHomogeneousComponent_same (Submodule.sub_mem _ hp₁ hp₂)
    rw [← hp_sum, map_add, mul_comm g b,
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous hg] at hcomp
    simp only [Nat.not_le_of_gt hm, ↓reduceIte, add_zero] at hcomp
    refine Subtype.ext (Eq.trans hEq₁.symm (Eq.trans ?_ hEq₂))
    change (Ideal.Quotient.mkₐ k I) p₁ = (Ideal.Quotient.mkₐ k I) p₂
    rw [← sub_eq_zero, ← map_sub (Ideal.Quotient.mkₐ k I)]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [← hp_sum, show a + g * b = a + b * g by ring, ← hcomp]; exact hI a ha m
  · intro n
    let μ : weightedQuotientPiece w I n →ₗ[k] weightedQuotientPiece w I (n + e) :=
      { toFun := fun x ↦ ⟨g • x.1, by
          obtain ⟨p, hp, hp_eq⟩ := x.2; refine ⟨g * p, by rw [add_comm]; exact hg.mul hp, ?_⟩
          rw [← hp_eq]; change Ideal.Quotient.mk I (g * p) =
            Ideal.Quotient.mk I g * Ideal.Quotient.mk I p; rw [map_mul]⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add g x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (by
          change (Ideal.Quotient.mk I g) * (c • x.1) = c • ((Ideal.Quotient.mk I g) * x.1)
          exact mul_smul_comm c (Ideal.Quotient.mk I g) x.1) }
    refine ⟨μ, πm (n + e), fun _ _ hEq ↦ Subtype.ext (hreg (congrArg Subtype.val hEq)),
      hπm_surj (n + e), ?_⟩
    ext ⟨x, hx⟩; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨⟨_, p, _, rfl⟩, hEq⟩
      have hx_eq : Ideal.Quotient.mkₐ k I (g * p) = x := by
        have hmul : g • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (g * p) := by
          change Ideal.Quotient.mk I g * Ideal.Quotient.mk I p = _; rw [← map_mul]
        simpa [μ, hmul] using congrArg Subtype.val hEq
      apply Subtype.ext; change qMap x = 0; rw [← hx_eq]; change Ideal.Quotient.mkₐ k J (g * p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    · intro hker; obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hker))
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
      have hcomp := IsWeightedHomogeneous.weightedHomogeneousComponent_same hp
      rw [map_add, mul_comm g b,
        weightedHomogeneousComponent_mul_of_isWeightedHomogeneous hg] at hcomp
      simp only [Nat.le_add_left e n, ↓reduceIte, Nat.add_sub_cancel] at hcomp
      let bn := weightedHomogeneousComponent w n b
      refine ⟨⟨Ideal.Quotient.mkₐ k I bn, ⟨bn,
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n b, rfl⟩⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk I g * Ideal.Quotient.mk I bn = Ideal.Quotient.mk I (a + g * b)
      rw [← map_mul, Ideal.Quotient.eq, show g * bn - (a + g * b) =
        -(weightedHomogeneousComponent w (n + e) a) by linear_combination hcomp]
      exact neg_mem (hI a ha (n + e))

private lemma mem_span_X_finset_iff {σ k : Type*} [CommRing k] (s : Finset σ)
    (p : MvPolynomial σ k) :
    p ∈ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' (s : Set σ)) ↔
      ∀ d : σ →₀ ℕ, (∀ i ∈ s, d i = 0) → p.coeff d = 0 := by
  classical
  constructor
  · intro hp; refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
      (fun _ _ _ _ hx hy d hd ↦ by simp [hx d hd, hy d hd]) ?_ hp
    · rintro _ ⟨j, hj, rfl⟩ d hd; rw [MvPolynomial.coeff_X]; split_ifs with h1
      · exact False.elim (by have := congrArg (fun f : σ →₀ ℕ ↦ f j) h1; simp [hd j hj] at this)
      · rfl
    · intro a x _ hx d hd; rw [smul_eq_mul, MvPolynomial.coeff_mul]
      exact Finset.sum_eq_zero fun pq hpq ↦ by
        rw [hx pq.2 fun i hi ↦ by
          have := Finset.mem_antidiagonal.mp hpq
          have hdi : pq.1 i + pq.2 i = 0 := by rw [← Finsupp.add_apply, this, hd i hi]
          omega, mul_zero]
  · intro hp; rw [p.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    obtain ⟨i, his, hdi⟩ : ∃ i ∈ s, d i ≠ 0 := by
      by_contra h; push Not at h; exact MvPolynomial.mem_support_iff.mp hd (hp d h)
    rw [show MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) * MvPolynomial.X i by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi))]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, his, rfl⟩)

/-- Hilbert--Poincaré series identity for $k[x]$:
$P_{k[x]}(t) \cdot \prod_{i \in \sigma} (1 - t^{w_i}) =
  1$ in $\mathbb{Z}\llbracket t \rrbracket$. -/
theorem hilbertPoincareSeries_mvPolynomial_mul_prod {σ k : Type*} [Fintype σ] [Field k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    hilbertPoincareSeries k (fun m ↦ weightedHomogeneousSubmodule k w m) *
      ∏ i : σ, (1 - PowerSeries.X ^ w i) = 1 := by
  classical
  let Is : Finset σ → Ideal (MvPolynomial σ k) :=
    fun s ↦ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' (s : Set σ))
  have hIs_hom : ∀ s, IsWeightedHomogeneousIdeal w (Is s) := fun s p hp m ↦ by
    rw [mem_span_X_finset_iff] at hp ⊢; intro d hd
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]; split_ifs <;> [exact hp d hd; rfl]
  have hstep : ∀ s : Finset σ,
      hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w (Is s) m) =
        (∏ i ∈ s, (1 - PowerSeries.X ^ w i)) *
          hilbertPoincareSeries k (fun m ↦ weightedHomogeneousSubmodule k w m) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_mul, show Is ∅ = ⊥ by simp [Is]]
      exact hilbertPoincareSeries_congr (weightedQuotientPieceBotEquiv w)
    | @insert a s has ih =>
      have hsup : Is (insert a s) = Is s ⊔ Ideal.span {MvPolynomial.X a} := by
        simp [Is, Set.image_insert_eq, Ideal.span_insert, sup_comm]
      have hreg :
          IsSMulRegular (MvPolynomial σ k ⧸ Is s) (MvPolynomial.X a : MvPolynomial σ k) := by
        intro x y hxy; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hmem : (p - q) * MvPolynomial.X a ∈ Is s := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change Ideal.Quotient.mk (Is s) ((p - q) * MvPolynomial.X a) = 0
          rw [show (p - q) * MvPolynomial.X a = MvPolynomial.X a * p - MvPolynomial.X a * q by ring,
            map_sub]; exact sub_eq_zero.mpr hxy
        rw [mem_span_X_finset_iff] at hmem; rw [Ideal.Quotient.eq, mem_span_X_finset_iff]
        intro d hd; have hz := hmem (d + Finsupp.single a 1) fun i hi ↦ by
          simp [show i ≠ a from fun h ↦ has (h ▸ hi), hd i hi]
        rwa [MvPolynomial.X, MvPolynomial.coeff_mul_monomial, mul_one] at hz
      rw [hsup, hilbertPoincareSeries_quotient_sup_span_singleton hw (hIs_hom s)
        (MvPolynomial.isWeightedHomogeneous_X k w a) hreg, ih, Finset.prod_insert has, mul_assoc]
  have huniv :
      hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w (Is Finset.univ) m) = 1 := by
    ext m; rw [coeff_hilbertPoincareSeries, PowerSeries.coeff_one]; split_ifs with hm
    · subst hm
      have hpiece0 : weightedQuotientPiece w (Is Finset.univ) 0 ≃ₗ[k] k := by
        let g : k →ₗ[k] weightedQuotientPiece w (Is Finset.univ) 0 := LinearMap.codRestrict _
          ((Ideal.Quotient.mkₐ k (Is Finset.univ)).toLinearMap.comp
            (Algebra.linearMap k (MvPolynomial σ k))) fun c ↦
          ⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C w c, rfl⟩
        refine (LinearEquiv.ofBijective g ⟨fun c₁ c₂ hEq ↦ ?_, fun ⟨_, p, _, hy⟩ ↦ ?_⟩).symm
        · have hmem : MvPolynomial.C (c₁ - c₂) ∈ Is Finset.univ := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
            exact sub_eq_zero.mpr (congrArg Subtype.val hEq)
          rw [mem_span_X_finset_iff] at hmem; simpa [sub_eq_zero] using hmem 0 (fun _ _ ↦ rfl)
        · refine ⟨p.coeff 0, Subtype.ext (Eq.trans ?_ hy)⟩
          change Ideal.Quotient.mk (Is Finset.univ) (MvPolynomial.C (p.coeff 0)) =
            Ideal.Quotient.mk (Is Finset.univ) p
          rw [Ideal.Quotient.eq, mem_span_X_finset_iff]; intro d hd
          rw [show d = 0 from Finsupp.ext fun i ↦ hd i (Finset.mem_univ i)]; simp
      rw [hpiece0.finrank_eq, Module.finrank_self]; rfl
    · have hbot : weightedQuotientPiece w (Is Finset.univ) m = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro y ⟨p, hp, hy⟩; rw [← hy]
        change Ideal.Quotient.mk (Is Finset.univ) p = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_finset_iff]; intro d hd; by_contra hne
        have hwt := hp hne
        rw [show d = 0 from Finsupp.ext fun i ↦ hd i (Finset.mem_univ i), map_zero] at hwt
        exact hm hwt.symm
      rw [hbot]; simp
  rw [mul_comm, ← hstep Finset.univ, huniv]

/-- Graded Poincaré polynomial identity for a $w$-homogeneous weakly regular sequence:
$P_{k[x]/(g_1,\dots,g_r)}(t)\,\prod_{i \in \sigma}(1 - t^{w_i}) = \prod_{j=1}^r (1 - t^{e_j})$. -/
theorem hilbertPoincareSeries_quotient_regularSequence_mul_prod {σ k : Type*} [Fintype σ]
    [Field k] {w : σ → ℕ} (hw : ∀ i, 0 < w i) (gs : List (MvPolynomial σ k)) (es : List ℕ)
    (hlen : gs.length = es.length)
    (hhom : ∀ (j : Fin gs.length), gs[j].IsWeightedHomogeneous w (es[j]'(hlen ▸ j.2)))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) gs) :
    hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w (Ideal.ofList gs) m) *
      ∏ i : σ, (1 - PowerSeries.X ^ w i) =
      (es.map fun e ↦ 1 - PowerSeries.X ^ e).prod := by
  induction gs using List.reverseRecOn generalizing es with
  | nil =>
    cases es with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      rw [show Ideal.ofList ([] : List (MvPolynomial σ k)) = ⊥ from Ideal.ofList_nil,
        hilbertPoincareSeries_congr (weightedQuotientPieceBotEquiv w)]
      exact hilbertPoincareSeries_mvPolynomial_mul_prod w hw
    | cons _ _ => simp at hlen
  | append_singleton gs g ih =>
    cases es using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton es e =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hreg
      have hhom_init : ∀ j : Fin gs.length,
          gs[j].IsWeightedHomogeneous w (es[j]'(hlen ▸ j.2)) := fun j ↦ by
        have hj1 : j.1 < (gs ++ [g]).length := by simp [Nat.lt_succ_of_lt j.2]
        have hj2 : j.1 < es.length := hlen ▸ j.2
        simpa [List.getElem_append_left j.2, List.getElem_append_left hj2] using hhom ⟨j.1, hj1⟩
      have hI : IsWeightedHomogeneousIdeal w (Ideal.ofList gs) :=
        isWeightedHomogeneousIdeal_ofList fun g' hg' ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
          exact ⟨es[j]'(hlen ▸ hj), hhom_init ⟨j, hj⟩⟩
      let eqv := Submodule.quotEquivOfEq _ _ (by
        simp : Ideal.ofList gs • (⊤ : Submodule (MvPolynomial σ k) _) = Ideal.ofList gs)
      have hreg_last : IsSMulRegular (MvPolynomial σ k ⧸ Ideal.ofList gs) g := fun x y hxy ↦
        eqv.symm.injective (hreg.2 (eqv.injective (by simpa [map_smul] using hxy)))
      have hstep := hilbertPoincareSeries_quotient_sup_span_singleton hw hI
        (by simpa [hlen] using hhom ⟨gs.length, by simp⟩) hreg_last
      rw [show Ideal.ofList (gs ++ [g]) = Ideal.ofList gs ⊔ Ideal.span {g} by
          rw [Ideal.ofList_append, Ideal.ofList_singleton],
        hstep, mul_assoc, ih es hlen hhom_init hreg.1, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, mul_comm]

private lemma exists_deg_bound_of_finite_quotient {σ k : Type*} [Field k]
    {w : σ → ℕ} {I : Ideal (MvPolynomial σ k)} [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    ∃ N : ℕ, ∀ y : MvPolynomial σ k ⧸ I,
      y ∈ ⨆ j : Fin (N + 1), weightedQuotientPiece w I j := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := MvPolynomial σ k ⧸ I)
  choose lift hlift_eq using Ideal.Quotient.mk_surjective (I := I)
  let N : ℕ := s.sup fun x ↦ (lift x).weightedTotalDegree w
  refine ⟨N, fun y ↦ Submodule.span_le.mpr (fun x hx ↦ ?_) (by rw [hs]; trivial)⟩
  have hsupp : Function.support (fun m ↦ weightedHomogeneousComponent w m (lift x)) ⊆
      Finset.range (N + 1) := fun m hm ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <| by
    by_contra hge; exact hm (MvPolynomial.weightedHomogeneousComponent_eq_zero (w := w)
      (φ := lift x) (n := m) (lt_of_le_of_lt (Finset.le_sup
        (f := fun z ↦ (lift z).weightedTotalDegree w) hx) (by omega)))
  have hsum : ∑ m ∈ Finset.range (N + 1),
      weightedHomogeneousComponent w m (lift x) = lift x := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp]
    exact MvPolynomial.sum_weightedHomogeneousComponent w _
  rw [show x = ∑ m ∈ Finset.range (N + 1),
      Ideal.Quotient.mkₐ k I (weightedHomogeneousComponent w m (lift x)) by
    rw [← map_sum (Ideal.Quotient.mkₐ k I), hsum]; exact (hlift_eq x).symm]
  exact Submodule.sum_mem _ fun m hm ↦ Submodule.mem_iSup_of_mem ⟨m, Finset.mem_range.mp hm⟩
    ⟨weightedHomogeneousComponent w m (lift x),
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m (lift x), rfl⟩

private lemma dfinsupp_lsum_subtype_eq {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (p : ι → Submodule R M) (f : Π₀ i, p i) :
    DFinsupp.lsum ℕ (fun i ↦ (p i).subtype) f = ∑ i : ι, (f i : M) := by
  classical
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
    ← Finset.sum_subset (Finset.subset_univ f.support)
      (fun i _ hi ↦ by simp [DFinsupp.notMem_support_iff.mp hi])]; rfl

private lemma weightedQuotientPiece_eq_bot_of_gt {σ k : Type*} [Field k]
    {w : σ → ℕ} {I : Ideal (MvPolynomial σ k)} (hI : IsWeightedHomogeneousIdeal w I) {N : ℕ}
    (hspan : ∀ y : MvPolynomial σ k ⧸ I, y ∈ ⨆ j : Fin (N + 1), weightedQuotientPiece w I j)
    {m : ℕ} (hm : N < m) : weightedQuotientPiece w I m = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro y ⟨p, hp, hy⟩; rw [← hy]
  obtain ⟨f, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp
    (fun j : Fin (N + 1) ↦ weightedQuotientPiece w I j.1) _).mp (hspan (Ideal.Quotient.mkₐ k I p))
  choose q hq hq_eq using fun j : Fin (N + 1) ↦ (f j).2
  have hmemI : p - ∑ j : Fin (N + 1), q j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; change Ideal.Quotient.mkₐ k I (p - ∑ j, q j) = 0
    rw [map_sub, map_sum, sub_eq_zero, ← hf_sum, dfinsupp_lsum_subtype_eq]
    exact Finset.sum_congr rfl fun j _ ↦ (hq_eq j).symm
  have hcompI := hI _ hmemI m
  rw [map_sub, map_sum, IsWeightedHomogeneous.weightedHomogeneousComponent_same hp,
    Finset.sum_eq_zero fun j _ ↦ IsWeightedHomogeneous.weightedHomogeneousComponent_ne m (hq j)
      (by omega), sub_zero] at hcompI
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hcompI

private noncomputable def weightedQuotientEquivPi {σ k : Type*} [Field k]
    {w : σ → ℕ} {I : Ideal (MvPolynomial σ k)} (hI : IsWeightedHomogeneousIdeal w I) {N : ℕ}
    (hspan : ∀ y : MvPolynomial σ k ⧸ I, y ∈ ⨆ j : Fin (N + 1), weightedQuotientPiece w I j) :
    (∀ j : Fin (N + 1), weightedQuotientPiece w I j) ≃ₗ[k] (MvPolynomial σ k ⧸ I) := by
  classical
  let Φ : (∀ j : Fin (N + 1), weightedQuotientPiece w I j) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
    { toFun := fun f ↦ ∑ j : Fin (N + 1), (f j : MvPolynomial σ k ⧸ I)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  refine LinearEquiv.ofBijective Φ ⟨fun f₁ f₂ hEq ↦ ?_, fun y ↦ ?_⟩
  · have hsub : ∑ j : Fin (N + 1),
        ((f₁ j - f₂ j : weightedQuotientPiece w I j) : MvPolynomial σ k ⧸ I) = 0 := by
      simpa [Φ, Finset.sum_sub_distrib] using sub_eq_zero.mpr hEq
    choose q hq hq_eq using fun j : Fin (N + 1) ↦ (f₁ j - f₂ j).2
    have hmemI : ∑ j : Fin (N + 1), q j ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change Ideal.Quotient.mkₐ k I (∑ j, q j) = 0
      rw [map_sum]; exact (Finset.sum_congr rfl fun j _ ↦ hq_eq j).trans hsub
    funext j; have hcompI := hI _ hmemI j.1; rw [map_sum, Finset.sum_eq_single j] at hcompI
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same (hq j)] at hcompI
      exact sub_eq_zero.mp (Subtype.ext (by
        rw [← hq_eq j]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hcompI))
    · exact fun j' _ hne ↦ IsWeightedHomogeneous.weightedHomogeneousComponent_ne j.1 (hq j')
        fun h ↦ hne (Fin.ext h.symm)
    · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
  · obtain ⟨f, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp
      (fun j : Fin (N + 1) ↦ weightedQuotientPiece w I j.1) _).mp (hspan y)
    exact ⟨fun j ↦ f j, (dfinsupp_lsum_subtype_eq _ f).symm.trans hf_sum⟩

private lemma polynomial_eval_one_of_finite_quotient {σ k : Type*} [Finite σ] [Field k]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {I : Ideal (MvPolynomial σ k)}
    (hI : IsWeightedHomogeneousIdeal w I) [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) =
        hilbertPoincareSeries k (fun m ↦ weightedQuotientPiece w I m) ∧
      p.eval 1 = (Module.finrank k (MvPolynomial σ k ⧸ I) : ℤ) := by
  have : ∀ m, Module.Finite k (weightedQuotientPiece w I m) :=
    fun m ↦ finite_weightedQuotientPiece w hw I m
  obtain ⟨N, hspan⟩ := exists_deg_bound_of_finite_quotient (w := w) (I := I)
  have hfin_eq : Module.finrank k (MvPolynomial σ k ⧸ I) =
      ∑ m ∈ Finset.range (N + 1), Module.finrank k (weightedQuotientPiece w I m) := by
    rw [← (weightedQuotientEquivPi hI hspan).finrank_eq, Module.finrank_pi_fintype]
    exact Fin.sum_univ_eq_sum_range (fun m ↦ Module.finrank k (weightedQuotientPiece w I m)) (N + 1)
  let p : Polynomial ℤ := ∑ m ∈ Finset.range (N + 1),
    Polynomial.monomial m (Module.finrank k (weightedQuotientPiece w I m) : ℤ)
  refine ⟨p, ?_, ?_⟩
  · ext m; rw [Polynomial.coeff_coe, coeff_hilbertPoincareSeries,
      show p.coeff m = ∑ n ∈ Finset.range (N + 1), (Polynomial.monomial n
        (Module.finrank k (weightedQuotientPiece w I n) : ℤ)).coeff m from
        map_sum (Polynomial.lcoeff ℤ m) _ _]
    by_cases hm : m ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single m]
      · simp
      · exact fun n _ hne ↦ by simp [Polynomial.coeff_monomial, hne]
      · exact fun hnot ↦ absurd hm hnot
    · rw [Finset.sum_eq_zero, weightedQuotientPiece_eq_bot_of_gt hI hspan
        (by rw [Finset.mem_range] at hm; omega)]; · simp
      · exact fun n hn ↦ by simp [Polynomial.coeff_monomial, show n ≠ m from fun h ↦ hm (h ▸ hn)]
  · change Polynomial.evalRingHom (1 : ℤ) p = _
    rw [map_sum, hfin_eq, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Saito's Quasihomogeneous Theorem & Milnor--Orlik Weighted-Homogeneous Formula**:
For a $w$-homogeneous polynomial $f \in k[x]$ of degree $d > w_i > 0$ with $(d : k) \neq 0$,
finite Milnor number, and weakly regular partial derivatives $(\partial_i f)_{i \in \sigma}$:
$\tau(f) = \mu(f) = \dim_k M(f)$, $\dim_k M(f) \cdot \prod_i w_i = \prod_i (d - w_i)$ in
$\mathbb{N}$, and $\dim_k M(f) = \prod_i (d / w_i - 1)$ in $\mathbb{Q}$. -/
theorem saito_quasihomogeneous_milnor_eq_tjurina_product {σ k : Type*} [Fintype σ] [Field k]
    {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ k}
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i < d) (hf : f.IsWeightedHomogeneous w d)
    (hd : (d : k) ≠ 0) (hfin : HasFiniteMilnorNumber f)
    (l : List σ) (hl_nodup : l.Nodup) (hl_mem : ∀ i : σ, i ∈ l)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (l.map fun i ↦ pderiv i f)) :
    tjurinaNumber f = milnorNumber f ∧
    milnorNumber f = (Module.finrank k (MilnorAlgebra f) : ℕ∞) ∧
    Module.finrank k (MilnorAlgebra f) * ∏ i : σ, w i = ∏ i : σ, (d - w i) ∧
    (Module.finrank k (MilnorAlgebra f) : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) := by
  classical
  have hτμ := tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hf hd
  have : Module.Finite k (MilnorAlgebra f) := (hasFiniteMilnorNumber_iff_finite f).mp hfin
  have hμfin := milnorNumber_eq_finrank_of_finite f
  let gs : List (MvPolynomial σ k) := l.map fun i ↦ pderiv i f
  let es : List ℕ := l.map fun i ↦ d - w i
  have hofList : Ideal.ofList gs = MvPolynomial.jacobianIdeal f := by
    change Ideal.ofList gs = RingTheory.jacobianIdeal MvPolynomial.pderiv f
    rw [Ideal.ofList, RingTheory.jacobianIdeal_def]; congr 1; ext x
    simp only [gs, List.mem_map, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hl_mem i, hi⟩⟩
  have hlen : gs.length = es.length := by simp [gs, es]
  have hhom : ∀ j : Fin gs.length, gs[j].IsWeightedHomogeneous w (es[j]'(hlen ▸ j.2)) := fun j ↦ by
    have hj : j.1 < l.length := by simpa [gs] using j.2
    change gs[j.1]'j.2 |>.IsWeightedHomogeneous w (es[j.1]'(hlen ▸ j.2))
    rw [show gs[j.1]'j.2 = pderiv l[j.1] f from List.getElem_map _,
      show es[j.1]'(hlen ▸ j.2) = d - w l[j.1] from List.getElem_map _]
    exact hf.pderiv (Nat.sub_add_cancel (Nat.le_of_lt (hwd l[j.1])))
  have hI : IsWeightedHomogeneousIdeal w (Ideal.ofList gs) :=
    isWeightedHomogeneousIdeal_ofList fun g' hg' ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'; exact ⟨es[j]'(hlen ▸ hj), hhom ⟨j, hj⟩⟩
  have hPS := hilbertPoincareSeries_quotient_regularSequence_mul_prod hw gs es hlen hhom hreg
  rw [show (es.map fun e ↦ (1 : PowerSeries ℤ) - PowerSeries.X ^ e).prod =
      ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) by
    rw [← show l.toFinset = Finset.univ by ext i; simp [hl_mem i], List.prod_toFinset _ hl_nodup]
    simp only [es, List.map_map]; rfl] at hPS
  let eMilnor : (MvPolynomial σ k ⧸ Ideal.ofList gs) ≃ₐ[k] MilnorAlgebra f :=
    (Ideal.quotientEquivAlgOfEq k hofList).trans (milnorAlgebraEquivQuot _ f)
  have : Module.Finite k (MvPolynomial σ k ⧸ Ideal.ofList gs) :=
    Module.Finite.equiv eMilnor.toLinearEquiv.symm
  obtain ⟨p, hp_coe, hp_eval⟩ := polynomial_eval_one_of_finite_quotient hw hI
  rw [← hp_coe] at hPS
  have hpoly : p * ∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ w i) =
      ∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ (d - w i)) := by
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hPS
    have hlhs : ((p * ∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ w i) : Polynomial ℤ) :
        PowerSeries ℤ) = (p : PowerSeries ℤ) * ∏ i : σ, (1 - PowerSeries.X ^ w i) := by
      change Polynomial.coeToPowerSeries.ringHom _ = _; rw [map_mul, map_prod]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp
    have hrhs : ((∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ (d - w i)) : Polynomial ℤ) :
        PowerSeries ℤ) = ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) := by
      change Polynomial.coeToPowerSeries.ringHom _ = _; rw [map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [← Polynomial.coeff_coe (R := ℤ) (p * ∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ w i)),
      ← Polynomial.coeff_coe (R := ℤ) (∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ (d - w i))),
      hlhs, hrhs]; exact hcoeff
  have hfac : ∀ g : σ → ℕ, ∏ i : σ, ((1 : Polynomial ℤ) - Polynomial.X ^ g i) =
      (1 - Polynomial.X) ^ Fintype.card σ *
        ∏ i : σ, ∑ r ∈ Finset.range (g i), Polynomial.X ^ r := fun g ↦ by
    simp_rw [fun i : σ ↦ show (1 : Polynomial ℤ) - Polynomial.X ^ g i =
      (1 - Polynomial.X) * ∑ r ∈ Finset.range (g i), Polynomial.X ^ r by
        rw [mul_comm, geom_sum_mul_neg], Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ]
  rw [hfac w, hfac (fun i ↦ d - w i), ← mul_assoc, mul_comm p, mul_assoc] at hpoly
  have hne : ((1 : Polynomial ℤ) - Polynomial.X) ^ Fintype.card σ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  have heval := congrArg (Polynomial.evalRingHom (1 : ℤ))
    (mul_left_cancel₀ hne (by simpa [mul_comm p] using hpoly))
  have heval_sum : ∀ n : ℕ,
      Polynomial.evalRingHom (1 : ℤ) (∑ r ∈ Finset.range n, Polynomial.X ^ r) = (n : ℤ) :=
    fun n ↦ by rw [map_sum]; simp
  rw [map_mul, map_prod, map_prod] at heval; simp_rw [heval_sum] at heval
  change (∏ i : σ, (w i : ℤ)) * p.eval 1 = ∏ i : σ, ((d - w i : ℕ) : ℤ) at heval
  rw [hp_eval, eMilnor.toLinearEquiv.finrank_eq, mul_comm] at heval
  have hnat : Module.finrank k (MilnorAlgebra f) * ∏ i : σ, w i = ∏ i : σ, (d - w i) :=
    Int.ofNat.inj (by simpa [Nat.cast_mul, Nat.cast_prod] using heval)
  have hrat : (Module.finrank k (MilnorAlgebra f) : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) := by
    have hq : (Module.finrank k (MilnorAlgebra f) : ℚ) * ∏ i : σ, (w i : ℚ) =
        ∏ i : σ, ((d - w i : ℕ) : ℚ) := by exact_mod_cast hnat
    have hprod_ne : (∏ i : σ, (w i : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hw i).ne'
    rw [eq_div_of_mul_eq hprod_ne hq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.le_of_lt (hwd i)), sub_div, div_self (Nat.cast_ne_zero.mpr (hw i).ne')]
  exact ⟨hτμ, hμfin, hnat, hrat⟩
end WeightedEulerAndHilbertPoincare

/-! ### Section 4: Sebastiani--Thom Multiplicativity and Quadratic Suspension -/

section SebastianiThomSuspension

/-- Polynomial Sebastiani--Thom multiplicativity: $\mu(f \oplus g) = \mu(f)\,\mu(g)$. -/
theorem milnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k]
    (f : MvPolynomial σ₁ k) (g : MvPolynomial σ₂ k) :
    milnorNumber (MvPolynomial.sebastianiThomJoin f g) = milnorNumber f * milnorNumber g :=
  MvPolynomial.milnorNumber_sebastianiThomJoin f g

/-- Formal power series Sebastiani--Thom multiplicativity for isolated singularities. -/
theorem formalMilnorNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k]
    [Finite σ₁] [Finite σ₂] {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k}
    (hf : MvPowerSeries.HasFiniteMilnorNumber f) (hg : MvPowerSeries.HasFiniteMilnorNumber g) :
    formalMilnorNumber (MvPowerSeries.sebastianiThomJoin f g) =
      formalMilnorNumber f * formalMilnorNumber g :=
  MvPowerSeries.milnorNumber_sebastianiThomJoin hf hg

/-- The one-variable Morse quadratic $z^2$ has Milnor number $1$ when $\mathrm{char}(k) \neq 2$. -/
theorem milnorNumber_quadratic_one_var {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    milnorNumber ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2) = 1 := by
  have heq : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2 =
      MvPolynomial.brieskornPham (fun _ : Fin 1 ↦ 2) := by rw [MvPolynomial.brieskornPham_def]; simp
  rw [heq, milnorNumber_def, MvPolynomial.milnorNumber_brieskornPham] <;> simp [h2]

/-- Quadratic suspension invariance: $\mu(f(x) + z^2) = \mu(f(x))$ for $\mathrm{char}(k) \neq 2$. -/
theorem milnorNumber_quadraticSuspension {σ k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (f : MvPolynomial σ k) :
    milnorNumber (MvPolynomial.sebastianiThomJoin f
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2)) = milnorNumber f := by
  rw [milnorNumber_sebastianiThomJoin, milnorNumber_quadratic_one_var h2, mul_one]

private def fin2SumFin1EquivFin3 : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ 2)
  invFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr 0
  left_inv x := by rcases x with i | j <;> [fin_cases i <;> rfl; (fin_cases j; rfl)]
  right_inv i := by fin_cases i <;> rfl

/-- Three-variable quadratic suspension: adding $z^2$ to $f(x, y)$ preserves $\mu(f)$. -/
theorem milnorNumber_add_sq_fin3 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (f : MvPolynomial (Fin 2) k) :
    milnorNumber (MvPolynomial.rename Fin.castSucc f + MvPolynomial.X 2 ^ 2) =
      milnorNumber f := by
  let φ := MvPolynomial.renameEquiv k fin2SumFin1EquivFin3
  let g := MvPolynomial.sebastianiThomJoin f
    ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2)
  have hjoin : φ g = MvPolynomial.rename Fin.castSucc f + MvPolynomial.X 2 ^ 2 := by
    dsimp only [g]; rw [MvPolynomial.sebastianiThomJoin_def, map_add]; congr 1
    · change MvPolynomial.rename fin2SumFin1EquivFin3 (MvPolynomial.rename Sum.inl f) = _
      rw [MvPolynomial.rename_rename]; rfl
    · change MvPolynomial.rename fin2SumFin1EquivFin3
        (MvPolynomial.rename Sum.inr (MvPolynomial.X (0 : Fin 1) ^ 2)) = _
      rw [map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X]; rfl
  rw [← hjoin, milnorNumber_def, MvPolynomial.milnorNumber_def,
    (milnorAlgebraEquivOfAlgEquivGen φ g).toLinearEquiv.symm.length_eq,
    ← MvPolynomial.milnorNumber_def, ← milnorNumber_def]
  exact milnorNumber_quadraticSuspension h2 f
end SebastianiThomSuspension

/-! ### Section 5: Exact ADE Arnold--Brieskorn Simple Singularity Computations -/

section ADESingularities
open MvPolynomial (X C pderiv IsWeightedHomogeneous)

section ADEDefs
variable {k : Type*} [CommRing k]
/-- Plane curve singularity $A_n$: $x^{n+1} + y^2$. -/
noncomputable def adePolyA (n : ℕ) : MvPolynomial (Fin 2) k := X 0 ^ (n + 1) + X 1 ^ 2

/-- Definitional unfolding of `adePolyA`. -/
theorem adePolyA_def (n : ℕ) :
    (adePolyA n : MvPolynomial (Fin 2) k) = X 0 ^ (n + 1) + X 1 ^ 2 := by rfl

/-- Plane curve singularity $D_n$ ($n \ge 4$): $x^2 y + y^{n-1}$. -/
noncomputable def adePolyD (n : ℕ) : MvPolynomial (Fin 2) k := X 0 ^ 2 * X 1 + X 1 ^ (n - 1)

/-- Definitional unfolding of `adePolyD`. -/
theorem adePolyD_def (n : ℕ) :
    (adePolyD n : MvPolynomial (Fin 2) k) = X 0 ^ 2 * X 1 + X 1 ^ (n - 1) := by rfl

/-- Plane curve singularity $E_6$: $x^3 + y^4$. -/
noncomputable def adePolyE6 : MvPolynomial (Fin 2) k := X 0 ^ 3 + X 1 ^ 4

/-- Definitional unfolding of `adePolyE6`. -/
theorem adePolyE6_def : (adePolyE6 : MvPolynomial (Fin 2) k) = X 0 ^ 3 + X 1 ^ 4 := by rfl

/-- Plane curve singularity $E_7$: $x^3 + x y^3$. -/
noncomputable def adePolyE7 : MvPolynomial (Fin 2) k := X 0 ^ 3 + X 0 * X 1 ^ 3

/-- Definitional unfolding of `adePolyE7`. -/
theorem adePolyE7_def :
    (adePolyE7 : MvPolynomial (Fin 2) k) = X 0 ^ 3 + X 0 * X 1 ^ 3 := by rfl

/-- Plane curve singularity $E_8$: $x^3 + y^5$. -/
noncomputable def adePolyE8 : MvPolynomial (Fin 2) k := X 0 ^ 3 + X 1 ^ 5

/-- Definitional unfolding of `adePolyE8`. -/
theorem adePolyE8_def : (adePolyE8 : MvPolynomial (Fin 2) k) = X 0 ^ 3 + X 1 ^ 5 := by rfl

/-- Three-variable surface singularity $A_n$: $x^{n+1} + y^2 + z^2$. -/
noncomputable def adeSurfaceA (n : ℕ) : MvPolynomial (Fin 3) k := X 0 ^ (n + 1) + X 1 ^ 2 + X 2 ^ 2

/-- Definitional unfolding of `adeSurfaceA`. -/
theorem adeSurfaceA_def (n : ℕ) :
    (adeSurfaceA n : MvPolynomial (Fin 3) k) = X 0 ^ (n + 1) + X 1 ^ 2 + X 2 ^ 2 := by rfl

/-- Three-variable surface singularity $D_n$ ($n \ge 4$): $x^2 y + y^{n-1} + z^2$. -/
noncomputable def adeSurfaceD (n : ℕ) : MvPolynomial (Fin 3) k :=
  X 0 ^ 2 * X 1 + X 1 ^ (n - 1) + X 2 ^ 2

/-- Definitional unfolding of `adeSurfaceD`. -/
theorem adeSurfaceD_def (n : ℕ) :
    (adeSurfaceD n : MvPolynomial (Fin 3) k) = X 0 ^ 2 * X 1 + X 1 ^ (n - 1) + X 2 ^ 2 := by rfl

/-- Three-variable surface singularity $E_6$: $x^3 + y^4 + z^2$. -/
noncomputable def adeSurfaceE6 : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 1 ^ 4 + X 2 ^ 2

/-- Definitional unfolding of `adeSurfaceE6`. -/
theorem adeSurfaceE6_def :
    (adeSurfaceE6 : MvPolynomial (Fin 3) k) = X 0 ^ 3 + X 1 ^ 4 + X 2 ^ 2 := by rfl

/-- Three-variable surface singularity $E_7$: $x^3 + x y^3 + z^2$. -/
noncomputable def adeSurfaceE7 : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 0 * X 1 ^ 3 + X 2 ^ 2

/-- Definitional unfolding of `adeSurfaceE7`. -/
theorem adeSurfaceE7_def :
    (adeSurfaceE7 : MvPolynomial (Fin 3) k) = X 0 ^ 3 + X 0 * X 1 ^ 3 + X 2 ^ 2 := by rfl

/-- Three-variable surface singularity $E_8$: $x^3 + y^5 + z^2$. -/
noncomputable def adeSurfaceE8 : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 1 ^ 5 + X 2 ^ 2

/-- Definitional unfolding of `adeSurfaceE8`. -/
theorem adeSurfaceE8_def :
    (adeSurfaceE8 : MvPolynomial (Fin 3) k) = X 0 ^ 3 + X 1 ^ 5 + X 2 ^ 2 := by rfl
end ADEDefs

section ADEHelpers

private lemma mem_span_monomial_fin2_iff {k : Type*} [CommRing k] (r s : ℕ)
    (p : MvPolynomial (Fin 2) k) :
    p ∈ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ r * X 1 ^ s} ↔
      ∀ m : Fin 2 →₀ ℕ, m 0 < r ∨ m 1 < s → p.coeff m = 0 := by
  classical
  set d := Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s
  have hmono : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ r * X 1 ^ s =
      MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [Ideal.mem_span_singleton, hmono]; constructor
  · rintro ⟨q, rfl⟩ m hm; rw [mul_comm, MvPolynomial.coeff_mul_monomial']
    simp [show ¬ d ≤ m from fun hle ↦ by
      have h0 : r ≤ m 0 := (by simp [d] : d 0 = r) ▸ hle 0
      have h1 : s ≤ m 1 := (by simp [d] : d 1 = s) ▸ hle 1; omega]
  · intro hzero; refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - d) (p.coeff m), ?_⟩
    rw [Finset.mul_sum]; conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne := MvPolynomial.mem_support_iff.mp hm
    have hle : d ≤ m := fun i ↦ by
      fin_cases i
      · change d 0 ≤ m 0; rw [show d 0 = r by simp [d]]
        by_contra hlt; exact hne (hzero m (Or.inl (by omega)))
      · change d 1 ≤ m 1; rw [show d 1 = s by simp [d]]
        by_contra hlt; exact hne (hzero m (Or.inr (by omega)))
    rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]

private lemma isWeaklyRegular_monomial_binomial_fin2 {k : Type*} [Field k]
    {r s p q : ℕ} {c₀ c₁ c₂ : k} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp : r ≤ p) (hq : s ≤ q) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) k)
      [C c₀ * X (0 : Fin 2) ^ r * X 1 ^ s, C c₁ * X (0 : Fin 2) ^ p + C c₂ * X 1 ^ q] := by
  let g₀ : MvPolynomial (Fin 2) k := C c₀ * X (0 : Fin 2) ^ r * X 1 ^ s
  let g₁ : MvPolynomial (Fin 2) k := C c₁ * X (0 : Fin 2) ^ p + C c₂ * X 1 ^ q
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · have hg0_ne : g₀ ≠ 0 := fun h0 ↦ hc₀ <| by
      have hc := congrArg (fun t : MvPolynomial (Fin 2) k ↦
        t.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)) h0
      rw [show g₀ = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s) c₀
          by simp only [g₀, mul_assoc, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one],
        MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        AddMonoidAlgebra.coeff_zero] at hc; exact hc
    exact mul_left_cancel₀ hg0_ne (by simpa [g₀, smul_eq_mul] using hab)
  · have hspan_eq : Ideal.span {g₀} =
        Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ r * X 1 ^ s} := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, show g₀ = C c₀ * (X (0 : Fin 2) ^ r * X 1 ^ s) by
          simp only [g₀, mul_assoc]]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem,
          show (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ r * X 1 ^ s = C c₀⁻¹ * g₀ by
            simp only [g₀, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have hquot : IsSMulRegular (MvPolynomial (Fin 2) k ⧸ Ideal.span {g₀}) g₁ := by
      intro x y hxy; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : (a - b) * g₁ ∈ Ideal.span {g₀} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : Ideal.Quotient.mk (Ideal.span {g₀}) ((a - b) * g₁) =
            Ideal.Quotient.mk _ g₁ * Ideal.Quotient.mk _ a -
              Ideal.Quotient.mk _ g₁ * Ideal.Quotient.mk _ b := by
          rw [← map_mul, ← map_mul, ← map_sub]; congr 1; ring
        exact h1 ▸ sub_eq_zero.mpr hxy
      rw [hspan_eq, mem_span_monomial_fin2_iff] at hmem
      rw [Ideal.Quotient.eq, hspan_eq, mem_span_monomial_fin2_iff]
      have hg1_mono : g₁ = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) p) c₁ +
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) q) c₂ := by
        simp only [g₁, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      intro m hm; rcases hm with hm0 | hm1
      · have hz := hmem (m + Finsupp.single (1 : Fin 2) q) (Or.inl (by simp [hm0]))
        rw [hg1_mono, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial] at hz
        have hnot : ¬ Finsupp.single (0 : Fin 2) p ≤ m + Finsupp.single (1 : Fin 2) q := fun h ↦ by
          have := h 0; simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, add_zero] at this; omega
        simp only [hnot, ↓reduceIte, zero_add] at hz; exact (mul_eq_zero.mp hz).resolve_right hc₂
      · have hz := hmem (m + Finsupp.single (0 : Fin 2) p) (Or.inr (by simp [hm1]))
        rw [hg1_mono, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_mul_monomial, MvPolynomial.coeff_mul_monomial'] at hz
        have hnot : ¬ Finsupp.single (1 : Fin 2) q ≤ m + Finsupp.single (0 : Fin 2) p := fun h ↦ by
          have := h 1; simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
            show (0 : Fin 2) ≠ 1 by decide] at this; omega
        simp only [hnot, ↓reduceIte, add_zero] at hz; exact (mul_eq_zero.mp hz).resolve_right hc₁
    let eQuot : QuotSMulTop g₀ (MvPolynomial (Fin 2) k) ≃ₗ[MvPolynomial (Fin 2) k]
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {g₀}) := Submodule.quotEquivOfEq _ _ (by
      rw [← Submodule.ideal_span_singleton_smul g₀ ⊤, Ideal.smul_eq_mul, Ideal.mul_top])
    intro x y hxy; exact eQuot.injective (hquot (by simpa only [map_smul] using congrArg eQuot hxy))

private lemma hasFiniteMilnorNumber_of_X_pow_mem_fin2 {k : Type*} [Field k] [CharZero k]
    {f : MvPolynomial (Fin 2) k} {a b : ℕ}
    (ha : X 0 ^ a ∈ jacobianIdeal f) (hb : X 1 ^ b ∈ jacobianIdeal f) :
    HasFiniteMilnorNumber f := by
  let g : MvPolynomial (Fin 2) k := MvPolynomial.brieskornPham ![a + 1, b + 1]
  have hne : ∀ i : Fin 2, ((![a + 1, b + 1] i : ℕ) : k) ≠ 0 :=
    fun i ↦ by fin_cases i <;> exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hle : MvPolynomial.jacobianIdeal g ≤ MvPolynomial.jacobianIdeal f := by
    rw [MvPolynomial.jacobianIdeal_brieskornPham hne, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> [simpa [← jacobianIdeal_def] using ha; simpa [← jacobianIdeal_def] using hb]
  have : Module.Finite k (MvPolynomial.MilnorAlgebra g) :=
    (RingTheory.hasFiniteMilnorNumber_iff_finite _ g).mp <| by
      change MvPolynomial.HasFiniteMilnorNumber g
      rw [MvPolynomial.hasFiniteMilnorNumber_def, MvPolynomial.milnorNumber_brieskornPham _ hne]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
      exact WithTop.mul_lt_top (ENat.natCast_lt_top a) (ENat.natCast_lt_top b)
  let qHom : MvPolynomial.MilnorAlgebra g →ₐ[k] MilnorAlgebra f :=
    (milnorAlgebraEquivQuot _ f).toAlgHom.comp <| (Ideal.Quotient.liftₐ
      (MvPolynomial.jacobianIdeal g) (Ideal.Quotient.mkₐ k (MvPolynomial.jacobianIdeal f))
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)).comp
      (milnorAlgebraEquivQuot _ g).symm.toAlgHom
  have : Module.Finite k (MilnorAlgebra f) :=
    Module.Finite.of_surjective qHom.toLinearMap fun y ↦ by
    obtain ⟨x, rfl⟩ := (milnorAlgebraEquivQuot _ f).surjective y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨milnorAlgebraEquivQuot _ g (Ideal.Quotient.mk _ p),
      by dsimp [qHom]; rw [AlgEquiv.symm_apply_apply]; rfl⟩
  exact (hasFiniteMilnorNumber_iff_finite f).mpr inferInstance

private lemma milnor_tjurina_brieskorn2 {k : Type*} [Field k] [CharZero k] (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    milnorNumber ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ a + X 1 ^ b) =
      ((a - 1) * (b - 1) : ℕ) ∧
    tjurinaNumber ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ a + X 1 ^ b) =
      ((a - 1) * (b - 1) : ℕ) := by
  have heq : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ a + X 1 ^ b =
      MvPolynomial.brieskornPham ![a, b] := by
        rw [MvPolynomial.brieskornPham_def, Fin.sum_univ_two]; rfl
  have ha0 : ∀ i : Fin 2, ((![a, b] i : ℕ) : k) ≠ 0 :=
    fun i ↦ by fin_cases i <;> exact Nat.cast_ne_zero.mpr (by simp; omega)
  have ha1 : ∀ i : Fin 2, 1 ≤ (![a, b] i : ℕ) := fun i ↦ by fin_cases i <;> simp <;> omega
  rw [heq, milnorNumber_def, tjurinaNumber_def, MvPolynomial.milnorNumber_brieskornPham _ ha0,
    MvPolynomial.tjurinaNumber_brieskornPham _ ha1 ha0]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, and_self]

private lemma isWH_X_pow {σ k : Type*} [CommSemiring k] (w : σ → ℕ) (i : σ) (r d : ℕ)
    (h : r * w i = d) : ((X i : MvPolynomial σ k) ^ r).IsWeightedHomogeneous w d := by
  have h1 := (MvPolynomial.isWeightedHomogeneous_X k w i).pow r; rwa [smul_eq_mul, h] at h1

private lemma surface_milnor_tjurina_of_wh {k : Type*} [Field k] [CharZero k]
    {f : MvPolynomial (Fin 2) k} {s : MvPolynomial (Fin 3) k} {μ : ℕ∞}
    (hs : s = MvPolynomial.rename Fin.castSucc f + X 2 ^ 2) (hμ : milnorNumber f = μ)
    {w : Fin 3 → ℕ} {d : ℕ} (hwh : s.IsWeightedHomogeneous w d) (hd : (d : k) ≠ 0) :
    milnorNumber s = μ ∧ tjurinaNumber s = μ := by
  have hm : milnorNumber s = μ := by rw [hs, milnorNumber_add_sq_fin3 two_ne_zero, hμ]
  exact ⟨hm, by rw [tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hwh hd, hm]⟩

private lemma milnor_tjurina_fin2_of_saito {k : Type*} [Field k]
    {f : MvPolynomial (Fin 2) k} {w : Fin 2 → ℕ} {d μ : ℕ}
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i < d) (hf : f.IsWeightedHomogeneous w d)
    (hd : (d : k) ≠ 0) (hfin : HasFiniteMilnorNumber f) (l : List (Fin 2)) (hln : l.Nodup)
    (hlm : ∀ i : Fin 2, i ∈ l) (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) k)
      (l.map fun i ↦ pderiv i f)) (hmul : (d - w 0) * (d - w 1) = μ * (w 0 * w 1)) :
    milnorNumber f = μ ∧ tjurinaNumber f = μ := by
  have hs := saito_quasihomogeneous_milnor_eq_tjurina_product hw hwd hf hd hfin l hln hlm hreg
  have hnat := hs.2.2.1; simp only [Fin.prod_univ_two] at hnat
  have hfin_val : Module.finrank k (MilnorAlgebra f) = μ :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hw 0) (hw 1)) (hnat.trans hmul)
  have hμ : milnorNumber f = μ := by rw [hs.2.1, hfin_val]
  exact ⟨hμ, by rw [hs.1, hμ]⟩
end ADEHelpers

section ADEComputations
variable {k : Type*} [Field k] [CharZero k]

/-- Exact Milnor and Tjurina numbers of $A_n$ ($n \ge 1$): $\mu(A_n) = \tau(A_n) = n$. -/
theorem milnor_tjurina_adePolyA (n : ℕ) (hn : 1 ≤ n) :
    milnorNumber (adePolyA (k := k) n) = n ∧ tjurinaNumber (adePolyA (k := k) n) = n := by
  simpa [adePolyA_def] using milnor_tjurina_brieskorn2 (k := k) (n + 1) 2 (by omega) (by decide)

/-- Exact Milnor and Tjurina numbers of $E_6$: $\mu(E_6) = \tau(E_6) = 6$. -/
theorem milnor_tjurina_adePolyE6 :
    milnorNumber (adePolyE6 (k := k)) = 6 ∧ tjurinaNumber (adePolyE6 (k := k)) = 6 := by
  simpa [adePolyE6_def] using milnor_tjurina_brieskorn2 (k := k) 3 4 (by decide) (by decide)

/-- Exact Milnor and Tjurina numbers of $E_8$: $\mu(E_8) = \tau(E_8) = 8$. -/
theorem milnor_tjurina_adePolyE8 :
    milnorNumber (adePolyE8 (k := k)) = 8 ∧ tjurinaNumber (adePolyE8 (k := k)) = 8 := by
  simpa [adePolyE8_def] using milnor_tjurina_brieskorn2 (k := k) 3 5 (by decide) (by decide)

/-- Exact Milnor and Tjurina numbers of $D_n$ ($n \ge 4$) via weighted homogeneity, regularity of
$(\partial_x f, \partial_y f)$, and the Milnor--Orlik formula: $\mu(D_n) = \tau(D_n) = n$. -/
theorem milnor_tjurina_adePolyD (n : ℕ) (hn : 4 ≤ n) :
    milnorNumber (adePolyD (k := k) n) = n ∧ tjurinaNumber (adePolyD (k := k) n) = n := by
  let f : MvPolynomial (Fin 2) k := adePolyD n
  change milnorNumber f = n ∧ tjurinaNumber f = n
  let w : Fin 2 → ℕ := ![n - 2, 2]; let d : ℕ := 2 * (n - 1)
  have hf : f.IsWeightedHomogeneous w d := by
    refine IsWeightedHomogeneous.add ?_ (isWH_X_pow w 1 (n - 1) d (by simp [w, d]; ring))
    have h1 := (isWH_X_pow (k := k) w 0 2 (2 * w 0) rfl).mul
      (MvPolynomial.isWeightedHomogeneous_X k w 1)
    rwa [show 2 * w 0 + w 1 = d by simp [w, d]; omega] at h1
  have hg0 : pderiv 0 f = C (2 : k) * X 0 ^ 1 * X 1 ^ 1 := by
    simp only [f, adePolyD_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, add_zero, mul_one, pow_one, map_ofNat]; ring
  have hg1 : pderiv 1 f = C (1 : k) * X 0 ^ 2 + C ((n - 1 : ℕ) : k) * X 1 ^ (n - 2) := by
    have hsub : n - 1 - 1 = n - 2 := by omega
    simp only [f, adePolyD_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_mul, zero_add, mul_one, hsub, map_one, one_mul, map_natCast]
  have hfin : HasFiniteMilnorNumber f := by
    have hm0 := RingTheory.derivation_mem_jacobianIdeal pderiv f 0
    have hm1 := RingTheory.derivation_mem_jacobianIdeal pderiv f 1
    have hC2 : C ((2 : k)⁻¹) * C (2 : k) = (1 : MvPolynomial (Fin 2) k) := by
      rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    have hCn : C (((n - 1 : ℕ) : k)⁻¹) * C ((n - 1 : ℕ) : k) = (1 : MvPolynomial (Fin 2) k) := by
      rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
    refine hasFiniteMilnorNumber_of_X_pow_mem_fin2 (a := 3) (b := n - 1) ?_ ?_
    · have hpow : (X 1 : MvPolynomial (Fin 2) k) ^ (n - 3) * X 1 = X 1 ^ (n - 2) := by
        rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
      rw [show (X 0 : MvPolynomial (Fin 2) k) ^ 3 = X 0 * pderiv 1 f -
          C ((n - 1 : ℕ) : k) * C (2 : k)⁻¹ * X 1 ^ (n - 3) * pderiv 0 f by
        rw [hg0, hg1, map_one, one_mul, pow_one, pow_one, ← hpow]
        linear_combination C ((n - 1 : ℕ) : k) * X 0 * X 1 ^ (n - 3) * X 1 * hC2]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hm0)
    · have hpow : (X 1 : MvPolynomial (Fin 2) k) * X 1 ^ (n - 2) = X 1 ^ (n - 1) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      rw [show (X 1 : MvPolynomial (Fin 2) k) ^ (n - 1) = C (((n - 1 : ℕ) : k)⁻¹) *
          (X 1 * pderiv 1 f - C ((2 : k)⁻¹) * X 0 * pderiv 0 f) by
        rw [hg0, hg1, map_one, one_mul, pow_one, pow_one, ← hpow]
        linear_combination -X 1 * X 1 ^ (n - 2) * hCn +
          C (((n - 1 : ℕ) : k)⁻¹) * X 0 ^ 2 * X 1 * hC2]
      exact Ideal.mul_mem_left _ _
        (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hm0))
  refine milnor_tjurina_fin2_of_saito (fun i ↦ by fin_cases i <;> (dsimp [w]; omega))
    (fun i ↦ by fin_cases i <;> (dsimp [w, d]; omega)) hf (Nat.cast_ne_zero.mpr (by omega)) hfin
    [0, 1] (by decide) (fun i ↦ by fin_cases i <;> decide) ?_ ?_
  · simp only [List.map_cons, List.map_nil, hg0, hg1]
    exact isWeaklyRegular_monomial_binomial_fin2 (k := k) two_ne_zero one_ne_zero
      (Nat.cast_ne_zero.mpr (by omega)) (by omega) (by omega)
  · simp only [w, d, Matrix.cons_val_zero, Matrix.cons_val_one]
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega,
      show n - 2 ≤ 2 * (n - 1) by omega, show 2 ≤ 2 * (n - 1) by omega]; ring

/-- Exact Milnor and Tjurina numbers of $E_7$ via weighted homogeneity, regularity of
$(\partial_y f, \partial_x f)$, and the Milnor--Orlik formula: $\mu(E_7) = \tau(E_7) = 7$. -/
theorem milnor_tjurina_adePolyE7 :
    milnorNumber (adePolyE7 (k := k)) = 7 ∧ tjurinaNumber (adePolyE7 (k := k)) = 7 := by
  let f : MvPolynomial (Fin 2) k := adePolyE7
  change milnorNumber f = 7 ∧ tjurinaNumber f = 7
  have hf : f.IsWeightedHomogeneous ![3, 2] 9 :=
    (isWH_X_pow ![3, 2] 0 3 9 rfl).add ((MvPolynomial.isWeightedHomogeneous_X k ![3, 2] 0).mul
      (isWH_X_pow ![3, 2] 1 3 6 rfl))
  have hg0 : pderiv 0 f = C (3 : k) * X 0 ^ 2 + C (1 : k) * X 1 ^ 3 := by
    simp only [f, adePolyE7_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, add_zero, mul_one, map_one, one_mul, map_ofNat, Nat.cast_ofNat]
  have hg1 : pderiv 1 f = C (3 : k) * X 0 ^ 1 * X 1 ^ 2 := by
    simp only [f, adePolyE7_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_mul, zero_add, mul_one, pow_one, map_ofNat, Nat.cast_ofNat]; ring
  have hfin : HasFiniteMilnorNumber f := by
    have hm0 := RingTheory.derivation_mem_jacobianIdeal pderiv f 0
    have hm1 := RingTheory.derivation_mem_jacobianIdeal pderiv f 1
    have hC3 : C ((3 : k)⁻¹) * C (3 : k) = (1 : MvPolynomial (Fin 2) k) := by
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    refine hasFiniteMilnorNumber_of_X_pow_mem_fin2 (a := 3) (b := 5) ?_ ?_
    · rw [show (X 0 : MvPolynomial (Fin 2) k) ^ 3 =
          C ((3 : k)⁻¹) * (X 0 * pderiv 0 f - C ((3 : k)⁻¹) * X 1 * pderiv 1 f) by
        rw [hg0, hg1, map_one, one_mul, pow_one]
        linear_combination -X 0 ^ 3 * hC3 + C ((3 : k)⁻¹) * X 0 * X 1 ^ 3 * hC3]
      exact Ideal.mul_mem_left _ _
        (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1))
    · rw [show (X 1 : MvPolynomial (Fin 2) k) ^ 5 = X 1 ^ 2 * pderiv 0 f - X 0 * pderiv 1 f by
        rw [hg0, hg1, map_one, one_mul, pow_one]; ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1)
  refine milnor_tjurina_fin2_of_saito (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) hf (by norm_num) hfin
    [1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide) ?_ (by norm_num)
  simp only [List.map_cons, List.map_nil, hg1, hg0]
  exact isWeaklyRegular_monomial_binomial_fin2 (k := k) (by norm_num) (by norm_num) one_ne_zero
    (by decide) (by decide)

/-- **Exact Arnold--Brieskorn ADE Simple Singularity Computation**: over any field of
characteristic zero, the five canonical ADE plane curve singularities satisfy
$\mu = \tau = n, m, 6, 7, 8$ respectively. -/
theorem adeSimpleSingularity_milnorNumber_compute (n m : ℕ) (hn : 1 ≤ n) (hm : 4 ≤ m) :
    (milnorNumber (adePolyA (k := k) n) = n ∧ tjurinaNumber (adePolyA (k := k) n) = n) ∧
    (milnorNumber (adePolyD (k := k) m) = m ∧ tjurinaNumber (adePolyD (k := k) m) = m) ∧
    (milnorNumber (adePolyE6 (k := k)) = 6 ∧ tjurinaNumber (adePolyE6 (k := k)) = 6) ∧
    (milnorNumber (adePolyE7 (k := k)) = 7 ∧ tjurinaNumber (adePolyE7 (k := k)) = 7) ∧
    (milnorNumber (adePolyE8 (k := k)) = 8 ∧ tjurinaNumber (adePolyE8 (k := k)) = 8) :=
  ⟨milnor_tjurina_adePolyA n hn, milnor_tjurina_adePolyD m hm,
    milnor_tjurina_adePolyE6, milnor_tjurina_adePolyE7, milnor_tjurina_adePolyE8⟩

/-- Three-variable ADE surface singularity computations via Sebastiani--Thom suspension and
weighted homogeneity: $\mu = \tau = n, m, 6, 7, 8$. -/
theorem adeSimpleSurface_milnorNumber_compute (n m : ℕ) (hn : 1 ≤ n) (hm : 4 ≤ m) :
    (milnorNumber (adeSurfaceA (k := k) n) = n ∧ tjurinaNumber (adeSurfaceA (k := k) n) = n) ∧
    (milnorNumber (adeSurfaceD (k := k) m) = m ∧ tjurinaNumber (adeSurfaceD (k := k) m) = m) ∧
    (milnorNumber (adeSurfaceE6 (k := k)) = 6 ∧ tjurinaNumber (adeSurfaceE6 (k := k)) = 6) ∧
    (milnorNumber (adeSurfaceE7 (k := k)) = 7 ∧ tjurinaNumber (adeSurfaceE7 (k := k)) = 7) ∧
    (milnorNumber (adeSurfaceE8 (k := k)) = 8 ∧ tjurinaNumber (adeSurfaceE8 (k := k)) = 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine surface_milnor_tjurina_of_wh (by simp [adeSurfaceA_def, adePolyA_def])
      (milnor_tjurina_adePolyA n hn).1 (w := ![2, n + 1, n + 1]) (d := 2 * (n + 1))
      (((isWH_X_pow _ 0 (n + 1) _ (by simp; ring)).add (isWH_X_pow _ 1 2 _ (by simp))).add
        (isWH_X_pow _ 2 2 _ (by simp))) (Nat.cast_ne_zero.mpr (by omega))
  · refine surface_milnor_tjurina_of_wh (by simp [adeSurfaceD_def, adePolyD_def])
      (milnor_tjurina_adePolyD m hm).1 (w := ![m - 2, 2, m - 1]) (d := 2 * (m - 1)) ?_
      (Nat.cast_ne_zero.mpr (by omega))
    rw [adeSurfaceD_def]; refine IsWeightedHomogeneous.add (IsWeightedHomogeneous.add ?_ ?_) ?_
    · have h1 := (isWH_X_pow (k := k) ![m - 2, 2, m - 1] 0 2 (2 * (m - 2)) (by simp)).mul
        (MvPolynomial.isWeightedHomogeneous_X k ![m - 2, 2, m - 1] 1)
      rwa [show 2 * (m - 2) + ![m - 2, 2, m - 1] 1 = 2 * (m - 1) by simp; omega] at h1
    · exact isWH_X_pow _ 1 (m - 1) _ (by simp; ring)
    · exact isWH_X_pow _ 2 2 _ (by simp)
  · refine surface_milnor_tjurina_of_wh (by simp [adeSurfaceE6_def, adePolyE6_def])
      milnor_tjurina_adePolyE6.1 (w := ![4, 3, 6]) (d := 12) (((isWH_X_pow _ 0 3 12 rfl).add
        (isWH_X_pow _ 1 4 12 rfl)).add (isWH_X_pow _ 2 2 12 rfl)) (by norm_num)
  · refine surface_milnor_tjurina_of_wh (by simp [adeSurfaceE7_def, adePolyE7_def])
      milnor_tjurina_adePolyE7.1 (w := ![6, 4, 9]) (d := 18) (((isWH_X_pow _ 0 3 18 rfl).add
        ((MvPolynomial.isWeightedHomogeneous_X k ![6, 4, 9] 0).mul
          (isWH_X_pow _ 1 3 12 rfl))).add (isWH_X_pow _ 2 2 18 rfl)) (by norm_num)
  · refine surface_milnor_tjurina_of_wh (by simp [adeSurfaceE8_def, adePolyE8_def])
      milnor_tjurina_adePolyE8.1 (w := ![10, 6, 15]) (d := 30) (((isWH_X_pow _ 0 3 30 rfl).add
        (isWH_X_pow _ 1 5 30 rfl)).add (isWH_X_pow _ 2 2 30 rfl)) (by norm_num)

/-- Concrete non-vacuity witness over $\mathbb{Q}$ realizing the ADE plane-curve and surface
Milnor and Tjurina computations for $A_3, D_4, E_6, E_7, E_8$. -/
private theorem exists_quasihomogeneous_saito_ade_witness :
    ∃ (fA fD fE6 fE7 fE8 : MvPolynomial (Fin 2) ℚ) (sD : MvPolynomial (Fin 3) ℚ),
      milnorNumber fA = 3 ∧ tjurinaNumber fA = 3 ∧ milnorNumber fD = 4 ∧ tjurinaNumber fD = 4 ∧
      milnorNumber fE6 = 6 ∧ tjurinaNumber fE6 = 6 ∧ milnorNumber fE7 = 7 ∧ tjurinaNumber fE7 = 7 ∧
      milnorNumber fE8 = 8 ∧ tjurinaNumber fE8 = 8 ∧
      milnorNumber sD = 4 ∧ tjurinaNumber sD = 4 := by
  refine ⟨adePolyA 3, adePolyD 4, adePolyE6, adePolyE7, adePolyE8, adeSurfaceD 4, ?_⟩
  have h1 := adeSimpleSingularity_milnorNumber_compute (k := ℚ) 3 4 (by norm_num) (by norm_num)
  have h2 := adeSimpleSurface_milnorNumber_compute (k := ℚ) 3 4 (by norm_num) (by norm_num)
  exact ⟨h1.1.1, h1.1.2, h1.2.1.1, h1.2.1.2, h1.2.2.1.1, h1.2.2.1.2,
    h1.2.2.2.1.1, h1.2.2.2.1.2, h1.2.2.2.2.1, h1.2.2.2.2.2, h2.2.1.1, h2.2.1.2⟩
end ADEComputations
end ADESingularities
end PaperLib.AlgebraicGeometry.MilnorMumfordCongruence
