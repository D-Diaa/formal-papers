/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.DoubleOreExtension.Basic
public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.AlgebraicGeometry.Noncommutative.GeometricAlgebra
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.Algebra.Field.Opposite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Carvalho–Lopes–Matczuk Iterated Ore Criteria and Quadratic Plane Algebras

Formalizes the Carvalho–Lopes–Matczuk criteria separating genuine double Ore extensions from
iterated Ore extensions in both natural variable orders `(y₁, y₂)` and `(y₂, y₁)` without
Noetherian hypotheses, together with the connected `ℤ`-graded quadratic plane algebras
`k_Q[x₁, x₂]` bridging `GradedAlgebra.QuadraticQuotient` to `TauCeti.QuantumPlane`, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.DoubleOreExtension.IsIteratedOreOrder12`,
  `PaperLib.DoubleOreExtension.IsIteratedOreOrder21`.
* `PaperLib.DoubleOreExtension.planeRelElem`, `PaperLib.DoubleOreExtension.planeRelSubmodule`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra`, `PaperLib.DoubleOreExtension.planePiece`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.x₁`, `PaperLib.DoubleOreExtension.PlaneAlgebra.x₂`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.lift`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.quantumPlaneEquiv`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.quantumBasis`.

## Main results

* `PaperLib.DoubleOreExtension.isIteratedOreOrder12_iff`,
  `PaperLib.DoubleOreExtension.isDoubleExtension_iff_of_sigmaAlgHom_zero_one`,
  `PaperLib.DoubleOreExtension.isRightDoubleExtension_swap_of_p11_eq_zero`,
  `PaperLib.DoubleOreExtension.isDoubleExtension_swap_of_p11_eq_zero`,
  `PaperLib.DoubleOreExtension.isIteratedOreOrder21_iff`,
  `PaperLib.DoubleOreExtension.isDoubleExtension_iff_of_sigmaAlgHom_one_zero`.
* `PaperLib.DoubleOreExtension.PlaneAlgebra.x₂_mul_x₁`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.algHom_ext`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.not_isDomain_zero_zero`,
  `PaperLib.DoubleOreExtension.PlaneAlgebra.isDomain_of_ne_zero`.

## References

* P. A. A. B. Carvalho, S. A. Lopes, and J. Matczuk, *Double Ore extensions versus iterated Ore
  extensions*, Comm. Algebra **39** (2011), 2838–2848, doi:10.1080/00927872.2010.489532.
* J. J. Zhang and J. Zhang, *Double Ore extensions*, J. Pure Appl. Algebra **212** (2008),
  2668–2690, doi:10.1016/j.jpaa.2008.05.008.
* C. Kassel, *Quantum Groups*, GTM 155, Springer, 1995, doi:10.1007/978-1-4612-0783-2.
-/

public section

noncomputable section

open scoped BigOperators DirectSum Matrix TensorProduct

namespace PaperLib.DoubleOreExtension

/-! ### 1. Carvalho–Lopes–Matczuk iterated Ore criteria (`CLM11 Theorems 2.2 & 2.4`) -/

section IteratedOre

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]

/-- `(R, y₁, y₂)` admits an iterated Ore presentation `R[X₁; σ₁, d₁][X₂; σ₂, d₂] ≃ₐ[k] B` in
order `(y₁, y₂)`. -/
def IsIteratedOreOrder12 (R : Subalgebra k B) (y₁ y₂ : B) : Prop :=
  ∃ (σ₁ : R →ₐ[k] R) (d₁ : TauCeti.SigmaDerivation σ₁)
    (σ₂ : TauCeti.OreExtension σ₁ d₁ →ₐ[k] TauCeti.OreExtension σ₁ d₁)
    (d₂ : TauCeti.SigmaDerivation σ₂) (e : TauCeti.OreExtension σ₂ d₂ ≃ₐ[k] B),
    (∀ r : R, e (TauCeti.OreExtension.C (TauCeti.OreExtension.C r)) = (r : B)) ∧
      e (TauCeti.OreExtension.C TauCeti.OreExtension.X) = y₁ ∧ e TauCeti.OreExtension.X = y₂

/-- Definitional unfolding of `IsIteratedOreOrder12`. -/
theorem isIteratedOreOrder12_def (R : Subalgebra k B) (y₁ y₂ : B) :
    IsIteratedOreOrder12 R y₁ y₂ =
      (∃ (σ₁ : R →ₐ[k] R) (d₁ : TauCeti.SigmaDerivation σ₁)
        (σ₂ : TauCeti.OreExtension σ₁ d₁ →ₐ[k] TauCeti.OreExtension σ₁ d₁)
        (d₂ : TauCeti.SigmaDerivation σ₂) (e : TauCeti.OreExtension σ₂ d₂ ≃ₐ[k] B),
        (∀ r : R, e (TauCeti.OreExtension.C (TauCeti.OreExtension.C r)) = (r : B)) ∧
          e (TauCeti.OreExtension.C TauCeti.OreExtension.X) = y₁ ∧
          e TauCeti.OreExtension.X = y₂) := by rfl

/-- `(R, y₁, y₂)` admits an iterated Ore presentation `R[X₂; σ₂', d₂'][X₁; σ₁', d₁'] ≃ₐ[k] B` in
order `(y₂, y₁)`. -/
def IsIteratedOreOrder21 (R : Subalgebra k B) (y₁ y₂ : B) : Prop := IsIteratedOreOrder12 R y₂ y₁

/-- Definitional unfolding of `IsIteratedOreOrder21`. -/
theorem isIteratedOreOrder21_def (R : Subalgebra k B) (y₁ y₂ : B) :
    IsIteratedOreOrder21 R y₁ y₂ = IsIteratedOreOrder12 R y₂ y₁ := by rfl

section Order12

variable {R : Subalgebra k B} {y₁ y₂ : B} {p₁₂ p₁₁ : k} {τ₀ τ₁ τ₂ : R}

private theorem repr_leftGenSpan_eq
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (s₁ s₂ s₀ : R) :
    h.leftBasis.repr ((s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B)) =
      Finsupp.single (1, 0) s₁ + Finsupp.single (0, 1) s₂ + Finsupp.single (0, 0) s₀ := by
  have hy1 : h.leftBasis.repr ((s₁ : B) * y₁) = Finsupp.single (1, 0) s₁ := by
    simpa [leftMonomial_apply] using h.leftBasis_repr_coe_mul_leftMonomial s₁ (1, 0)
  have hy2 : h.leftBasis.repr ((s₂ : B) * y₂) = Finsupp.single (0, 1) s₂ := by
    simpa [leftMonomial_apply] using h.leftBasis_repr_coe_mul_leftMonomial s₂ (0, 1)
  rw [map_add, map_add, hy1, hy2, h.leftBasis_repr_coe]

private theorem leftGen_unique (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    {a₁ a₂ a₀ b₁ b₂ b₀ : R}
    (heq : (a₁ : B) * y₁ + (a₂ : B) * y₂ + (a₀ : B) =
      (b₁ : B) * y₁ + (b₂ : B) * y₂ + (b₀ : B)) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₀ = b₀ := by
  have hrepr := congrArg h.leftBasis.repr heq
  rw [repr_leftGenSpan_eq, repr_leftGenSpan_eq] at hrepr
  exact ⟨by simpa using congrArg (fun f ↦ f (1, 0)) hrepr,
    by simpa using congrArg (fun f ↦ f (0, 1)) hrepr,
    by simpa using congrArg (fun f ↦ f (0, 0)) hrepr⟩

private def diagEnd00 (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) : R →ₐ[k] R :=
  AlgHom.ofLinearMap
    { toFun := fun r ↦ sigmaAlgHom h r 0 0
      map_add' := fun r s ↦ by simp [map_add (sigmaAlgHom h)]
      map_smul' := fun _ _ ↦ by simp }
    (by simp [map_one (sigmaAlgHom h)])
    (fun r s ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two, h01 r])

private def diagEnd11 (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) : R →ₐ[k] R :=
  AlgHom.ofLinearMap
    { toFun := fun r ↦ sigmaAlgHom h r 1 1
      map_add' := fun r s ↦ by simp [map_add (sigmaAlgHom h)]
      map_smul' := fun _ _ ↦ by simp }
    (by simp [map_one (sigmaAlgHom h)])
    (fun r s ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two, h01 s])

private def deriv0 (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) : TauCeti.SigmaDerivation (diagEnd00 h h01) where
  toFun r := deltaLinearMap h r 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  leibniz' r s := by simpa [Fin.sum_univ_two, h01 r, diagEnd00] using deltaLinearMap_mul h r s 0
  map_one' := by simp

private def baseLift12 (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) →ₐ[k] B :=
  TauCeti.OreExtension.liftAlgHom R.val y₁ fun r ↦ by
    change y₁ * (r : B) = (sigmaAlgHom h r 0 0 : B) * y₁ + (deltaLinearMap h r 0 : B)
    rw [y₁_mul_coe h r, h01 r]; simp

private def iterLeftMap (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    (ℕ →₀ TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) →ₗ[k] B :=
  Finsupp.lsum k fun j ↦ (LinearMap.mulRight k (y₂ ^ j)).comp (baseLift12 h h01).toLinearMap

private def prodToIterEquiv (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    ((ℕ × ℕ) →₀ R) ≃ₗ[k] (ℕ →₀ TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :=
  (Finsupp.domLCongr (Equiv.prodComm ℕ ℕ)).trans
    ((Finsupp.curryLinearEquiv k).trans
      (Finsupp.mapRange.linearEquiv
        ((TauCeti.OreExtension.leftCoeffLinearEquiv
          (σ := diagEnd00 h h01) (δ := deriv0 h h01)).restrictScalars k).symm))

private theorem bijective_iterLeftMap (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    Function.Bijective (iterLeftMap h h01) := by
  have hcomp : (iterLeftMap h h01).comp (prodToIterEquiv h h01).toLinearMap =
      leftCoeffMap R y₁ y₂ := by
    ext ⟨i, j⟩ r
    have hmon : ((TauCeti.OreExtension.leftCoeffLinearEquiv
        (σ := diagEnd00 h h01) (δ := deriv0 h h01)).restrictScalars k).symm
        (Finsupp.single i r) = TauCeti.OreExtension.monomial i r := by
      ext n; simp [TauCeti.OreExtension.coeff_def]
    have hsingle : prodToIterEquiv h h01 (Finsupp.single (i, j) r) =
        Finsupp.single j (TauCeti.OreExtension.monomial i r) := by
      simp [prodToIterEquiv, hmon]
    change iterLeftMap h h01 (prodToIterEquiv h h01 (Finsupp.single (i, j) r)) = _
    rw [hsingle]
    simp [iterLeftMap, baseLift12, ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
      TauCeti.OreExtension.liftAlgHom_C, TauCeti.OreExtension.liftAlgHom_X, mul_assoc]
  have hbij_comp :
      Function.Bijective ((iterLeftMap h h01).comp (prodToIterEquiv h h01).toLinearMap) := by
    rw [hcomp]; exact ((isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h).2.2.1
  exact (Function.Bijective.of_comp_iff (iterLeftMap h h01)
    (prodToIterEquiv h h01).bijective).mp hbij_comp

private theorem exists_y₂_mul_baseLift12 (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (f : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    ∃ u v : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01),
      y₂ * baseLift12 h h01 f = baseLift12 h h01 u * y₂ + baseLift12 h h01 v := by
  let ι := baseLift12 h h01
  have hstep : ∀ {a : B} {u v g u' v'},
      y₂ * a = ι u * y₂ + ι v → y₂ * ι g = ι u' * y₂ + ι v' →
        y₂ * (a * ι g) = ι (u * u') * y₂ + ι (u * v' + v * g) := fun ha hg ↦ by
    calc y₂ * (_ * _) = (y₂ * _) * _ := (mul_assoc _ _ _).symm
      _ = (ι _ * y₂ + ι _) * _ := by rw [ha]
      _ = ι _ * (y₂ * _) + ι _ * _ := by rw [add_mul, mul_assoc]
      _ = _ := by simp only [hg, map_add, map_mul, mul_add, ← mul_assoc, add_assoc]
  have hpow : ∀ i : ℕ, ∃ u v, y₂ * ι (TauCeti.OreExtension.X ^ i) = ι u * y₂ + ι v := fun i ↦ by
    induction i with
    | zero => exact ⟨1, 0, by simp⟩
    | succ i ih =>
      obtain ⟨u, v, huv⟩ := ih
      let u' : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) :=
        p₁₂ • TauCeti.OreExtension.X + TauCeti.OreExtension.C τ₂
      let v' : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) :=
        p₁₁ • TauCeti.OreExtension.X ^ 2 +
          TauCeti.OreExtension.C τ₁ * TauCeti.OreExtension.X + TauCeti.OreExtension.C τ₀
      have hX : y₂ * ι TauCeti.OreExtension.X = ι u' * y₂ + ι v' := by
        simp only [ι, u', v', baseLift12, map_add, map_smul, map_mul, map_pow,
          TauCeti.OreExtension.liftAlgHom_X, TauCeti.OreExtension.liftAlgHom_C,
          Subalgebra.coe_val, add_mul, Algebra.smul_mul_assoc]
        rw [((isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h).2.1]; abel
      exact ⟨u * u', u * v' + v * TauCeti.OreExtension.X,
        by simpa [pow_succ, map_mul] using hstep huv hX⟩
  rw [← TauCeti.OreExtension.sum_monomial_eq f]
  refine Finset.sum_induction _ (fun p ↦ ∃ u v, y₂ * ι p = ι u * y₂ + ι v)
    (fun _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
      ⟨u₁ + u₂, v₁ + v₂, by rw [map_add, mul_add, h₁, h₂, map_add, map_add, add_mul]; abel⟩)
    ⟨0, 0, by simp⟩ fun i _ ↦ ?_
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul]
  let r := TauCeti.OreExtension.coeff f i
  have hC : y₂ * ι (TauCeti.OreExtension.C r) =
      ι (TauCeti.OreExtension.C (sigmaAlgHom h r 1 1)) * y₂ +
        ι (TauCeti.OreExtension.C (sigmaAlgHom h r 1 0) * TauCeti.OreExtension.X +
          TauCeti.OreExtension.C (deltaLinearMap h r 1)) := by
    simp only [ι, baseLift12, map_add, map_mul, TauCeti.OreExtension.liftAlgHom_C,
      TauCeti.OreExtension.liftAlgHom_X, Subalgebra.coe_val]
    rw [y₂_mul_coe h r]; abel
  obtain ⟨u', v', hi⟩ := hpow i
  exact ⟨_, _, hstep hC hi⟩

private theorem iterLeft_unique (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    {u₁ v₁ u₂ v₂ : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)}
    (heq : baseLift12 h h01 u₁ * y₂ + baseLift12 h h01 v₁ =
      baseLift12 h h01 u₂ * y₂ + baseLift12 h h01 v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hmap : iterLeftMap h h01 (Finsupp.single 1 u₁ + Finsupp.single 0 v₁) =
      iterLeftMap h h01 (Finsupp.single 1 u₂ + Finsupp.single 0 v₂) := by
    simp only [iterLeftMap, map_add, Finsupp.lsum_single, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, pow_one, pow_zero, mul_one]
    exact heq
  have hinj := (bijective_iterLeftMap h h01).1 hmap
  exact ⟨by simpa using congrArg (fun g ↦ g 1) hinj, by simpa using congrArg (fun g ↦ g 0) hinj⟩

private def step2Pair (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (f : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) ×
      TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) :=
  ((exists_y₂_mul_baseLift12 h h01 f).choose,
    (exists_y₂_mul_baseLift12 h h01 f).choose_spec.choose)

private theorem step2Pair_spec (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (f : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    y₂ * baseLift12 h h01 f =
      baseLift12 h h01 (step2Pair h h01 f).1 * y₂ + baseLift12 h h01 (step2Pair h h01 f).2 :=
  (exists_y₂_mul_baseLift12 h h01 f).choose_spec.choose_spec

private theorem step2Pair_one (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    (step2Pair h h01 1).1 = 1 ∧ (step2Pair h h01 1).2 = 0 :=
  iterLeft_unique h h01 (u₂ := 1) (v₂ := 0) (by simpa using (step2Pair_spec h h01 1).symm)

private theorem step2Pair_add (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (f g : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    (step2Pair h h01 (f + g)).1 = (step2Pair h h01 f).1 + (step2Pair h h01 g).1 ∧
      (step2Pair h h01 (f + g)).2 = (step2Pair h h01 f).2 + (step2Pair h h01 g).2 :=
  iterLeft_unique h h01 <| by
    rw [← step2Pair_spec, map_add, mul_add, step2Pair_spec, step2Pair_spec, map_add, map_add,
      add_mul]; abel

private theorem step2Pair_smul (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) (c : k)
    (f : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    (step2Pair h h01 (c • f)).1 = c • (step2Pair h h01 f).1 ∧
      (step2Pair h h01 (c • f)).2 = c • (step2Pair h h01 f).2 :=
  iterLeft_unique h h01 <| by
    rw [← step2Pair_spec, map_smul, mul_smul_comm, step2Pair_spec, smul_add, map_smul, map_smul,
      smul_mul_assoc]

private theorem step2Pair_mul (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (f g : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    (step2Pair h h01 (f * g)).1 = (step2Pair h h01 f).1 * (step2Pair h h01 g).1 ∧
      (step2Pair h h01 (f * g)).2 =
        (step2Pair h h01 f).1 * (step2Pair h h01 g).2 + (step2Pair h h01 f).2 * g :=
  iterLeft_unique h h01 <| by
    rw [← step2Pair_spec, map_mul, ← mul_assoc, step2Pair_spec, add_mul, mul_assoc,
      step2Pair_spec, map_add, map_mul, map_mul, map_mul]
    noncomm_ring

private def step2AlgHom (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) →ₐ[k]
      TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ (step2Pair h h01 f).1
      map_add' := fun f g ↦ (step2Pair_add h h01 f g).1
      map_smul' := fun c f ↦ (step2Pair_smul h h01 c f).1 }
    (step2Pair_one h h01).1 (fun f g ↦ (step2Pair_mul h h01 f g).1)

private def step2Deriv (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    TauCeti.SigmaDerivation (step2AlgHom h h01) where
  toFun f := (step2Pair h h01 f).2
  map_add' f g := (step2Pair_add h h01 f g).2
  map_smul' c f := (step2Pair_smul h h01 c f).2
  leibniz' f g := (step2Pair_mul h h01 f g).2
  map_one' := (step2Pair_one h h01).2

private theorem step2_leibniz (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    (a : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)) :
    y₂ * baseLift12 h h01 a =
      baseLift12 h h01 (step2AlgHom h h01 a) * y₂ +
        baseLift12 h h01 (step2Deriv h h01 a) :=
  step2Pair_spec h h01 a

private def iterOrder12Equiv (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    TauCeti.OreExtension (step2AlgHom h h01) (step2Deriv h h01) ≃ₐ[k] B :=
  AlgEquiv.ofBijective
    (TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01))
    (by
      let eL := (TauCeti.OreExtension.leftCoeffLinearEquiv
        (σ := step2AlgHom h h01) (δ := step2Deriv h h01)).restrictScalars k
      have heq : ⇑(TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01)) =
          ⇑(iterLeftMap h h01) ∘ ⇑eL := by
        ext p
        conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq p, map_sum]
        simp only [eL, iterLeftMap, Function.comp_apply, LinearEquiv.restrictScalars_apply,
          TauCeti.OreExtension.leftCoeffLinearEquiv_apply, Finsupp.lsum_apply, Finsupp.sum,
          LinearMap.coe_comp, AlgHom.toLinearMap_apply,
          LinearMap.mulRight_apply, TauCeti.OreExtension.coeff_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          TauCeti.OreExtension.liftAlgHom_C, TauCeti.OreExtension.liftAlgHom_X]
      rw [heq]; exact (bijective_iterLeftMap h h01).comp eL.bijective)

/-- **Carvalho–Lopes–Matczuk Iterated-Ore Criterion, Order `(y₁, y₂)`, Part (a)**
(Carvalho–Lopes–Matczuk 2011, Theorem 2.2): a right double extension admits an iterated Ore
presentation `R[y₁; σ₁, d₁][y₂; σ₂, d₂]` if and only if `σ₁₂ = 0`. -/
theorem isIteratedOreOrder12_iff (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    IsIteratedOreOrder12 R y₁ y₂ ↔ ∀ r : R, sigmaAlgHom h r 0 1 = 0 := by
  constructor
  · rintro ⟨σ₁, d₁, σ₂, d₂, e, heR, hey₁, -⟩ r
    have hrel := congrArg (fun p ↦ e (TauCeti.OreExtension.C p))
      (TauCeti.OreExtension.X_mul_C (σ := σ₁) (δ := d₁) r)
    simp only [TauCeti.OreExtension.C_mul, map_add, map_mul, hey₁, heR] at hrel
    exact (leftGen_unique h ((y₁_mul_coe h r).symm.trans
      (show y₁ * (r : B) = (σ₁ r : B) * y₁ + ((0 : R) : B) * y₂ + (d₁ r : B) by
        simpa using hrel))).2.1
  · intro h01
    refine ⟨diagEnd00 h h01, deriv0 h h01, step2AlgHom h h01, step2Deriv h h01,
      iterOrder12Equiv h h01, fun r ↦ ?_, ?_, ?_⟩
    · change TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01)
        (TauCeti.OreExtension.C (TauCeti.OreExtension.C r)) = (r : B)
      simp [baseLift12]
    · change TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01)
        (TauCeti.OreExtension.C TauCeti.OreExtension.X) = y₁
      simp [baseLift12]
    · change TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01)
        TauCeti.OreExtension.X = y₂
      exact TauCeti.OreExtension.liftAlgHom_X (baseLift12 h h01) y₂ (step2_leibniz h h01)

private theorem step2AlgHom_C (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) (r : R) :
    step2AlgHom h h01 (TauCeti.OreExtension.C r) =
      TauCeti.OreExtension.C (sigmaAlgHom h r 1 1) := by
  refine (iterLeft_unique h h01 (v₁ := step2Deriv h h01 (TauCeti.OreExtension.C r))
    (v₂ := TauCeti.OreExtension.C (sigmaAlgHom h r 1 0) * TauCeti.OreExtension.X +
      TauCeti.OreExtension.C (deltaLinearMap h r 1)) ?_).1
  change baseLift12 h h01 (step2Pair h h01 _).1 * y₂ +
    baseLift12 h h01 (step2Pair h h01 _).2 = _
  rw [← step2Pair_spec]
  simp only [baseLift12, map_add, map_mul, TauCeti.OreExtension.liftAlgHom_C,
    TauCeti.OreExtension.liftAlgHom_X, Subalgebra.coe_val]
  rw [y₂_mul_coe h r]; abel

private theorem step2AlgHom_X (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    step2AlgHom h h01 TauCeti.OreExtension.X =
      p₁₂ • TauCeti.OreExtension.X + TauCeti.OreExtension.C τ₂ := by
  refine (iterLeft_unique h h01 (v₁ := step2Deriv h h01 TauCeti.OreExtension.X)
    (v₂ := p₁₁ • TauCeti.OreExtension.X ^ 2 +
      TauCeti.OreExtension.C τ₁ * TauCeti.OreExtension.X + TauCeti.OreExtension.C τ₀) ?_).1
  change baseLift12 h h01 (step2Pair h h01 _).1 * y₂ +
    baseLift12 h h01 (step2Pair h h01 _).2 = _
  rw [← step2Pair_spec]
  simp only [baseLift12, map_add, map_smul, map_mul, map_pow,
    TauCeti.OreExtension.liftAlgHom_X, TauCeti.OreExtension.liftAlgHom_C, Subalgebra.coe_val,
    add_mul, Algebra.smul_mul_assoc]
  rw [((isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h).2.1]; abel

private theorem coeff_C_zero {S : Type*} [Semiring S] [Algebra k S] {σ : S →ₐ[k] S}
    {δ : TauCeti.SigmaDerivation σ} (r : S) :
    TauCeti.OreExtension.coeff (TauCeti.OreExtension.C (σ := σ) (δ := δ) r) 0 = r := by
  rw [← TauCeti.OreExtension.monomial_zero_left, TauCeti.OreExtension.coeff_monomial,
    ite_eq_left rfl]

private theorem coeff_C_succ {S : Type*} [Semiring S] [Algebra k S] {σ : S →ₐ[k] S}
    {δ : TauCeti.SigmaDerivation σ} (r : S) (n : ℕ) :
    TauCeti.OreExtension.coeff (TauCeti.OreExtension.C (σ := σ) (δ := δ) r) (n + 1) = 0 := by
  rw [← TauCeti.OreExtension.monomial_zero_left, TauCeti.OreExtension.coeff_monomial,
    ite_eq_right (Nat.zero_ne_add_one n)]

private theorem step2AlgHom_X_pow_deg_and_coeff
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) (m : ℕ) :
    ((step2AlgHom h h01 TauCeti.OreExtension.X) ^ m).natDegree ≤ m ∧
      TauCeti.OreExtension.coeff ((step2AlgHom h h01 TauCeti.OreExtension.X) ^ m) m =
        p₁₂ ^ m • (1 : R) := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [pow_zero, ← TauCeti.OreExtension.C_one, coeff_C_zero, pow_zero, one_smul]
  | succ m ih =>
    have hdeg1 : (step2AlgHom h h01 TauCeti.OreExtension.X).natDegree ≤ 1 := by
      rw [step2AlgHom_X]
      refine (TauCeti.OreExtension.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      rw [TauCeti.OreExtension.X_eq_monomial, TauCeti.OreExtension.smul_monomial]
      exact TauCeti.OreExtension.natDegree_monomial_le 1 _
    have hc1 : TauCeti.OreExtension.coeff (step2AlgHom h h01 TauCeti.OreExtension.X) 1 =
        p₁₂ • (1 : R) := by
      rw [step2AlgHom_X, TauCeti.OreExtension.coeff_add, coeff_C_succ τ₂ 0, add_zero,
        TauCeti.OreExtension.X_eq_monomial, TauCeti.OreExtension.smul_monomial,
        TauCeti.OreExtension.coeff_monomial, ite_eq_left rfl]
    refine ⟨(pow_succ' (step2AlgHom h h01 TauCeti.OreExtension.X) m).symm ▸
      (TauCeti.OreExtension.natDegree_mul_le _ _).trans (by omega), ?_⟩
    rw [pow_succ', Nat.add_comm m 1,
      TauCeti.OreExtension.coeff_mul_add_eq_of_natDegree_le hdeg1 ih.1, hc1, ih.2]
    have hmap : ((diagEnd00 h h01 : R → R)^[1]) (p₁₂ ^ m • (1 : R)) = p₁₂ ^ m • (1 : R) := by
      simp [map_smul, map_one]
    rw [hmap, smul_mul_smul_comm, mul_one, ← pow_succ', Nat.add_comm 1 m]

private theorem step2AlgHom_deg_and_top_coeff
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0)
    {f : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01)} {N : ℕ} (hf : f.natDegree ≤ N) :
    (step2AlgHom h h01 f).natDegree ≤ N ∧
      TauCeti.OreExtension.coeff (step2AlgHom h h01 f) N =
        p₁₂ ^ N • sigmaAlgHom h (TauCeti.OreExtension.coeff f N) 1 1 := by
  let mTerm (i : ℕ) := TauCeti.OreExtension.monomial
    (σ := diagEnd00 h h01) (δ := deriv0 h h01) i (TauCeti.OreExtension.coeff f i)
  have hterm : ∀ i : ℕ, (step2AlgHom h h01 (mTerm i)).natDegree ≤ i ∧
      TauCeti.OreExtension.coeff (step2AlgHom h h01 (mTerm i)) i =
        p₁₂ ^ i • sigmaAlgHom h (TauCeti.OreExtension.coeff f i) 1 1 := fun i ↦ by
    dsimp only [mTerm]
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, step2AlgHom_C]
    have hpow := step2AlgHom_X_pow_deg_and_coeff h h01 i
    have hCdeg : (TauCeti.OreExtension.C
        (σ := diagEnd00 h h01) (δ := deriv0 h h01)
        (sigmaAlgHom h (TauCeti.OreExtension.coeff f i) 1 1)).natDegree ≤ 0 := by simp
    refine ⟨(TauCeti.OreExtension.natDegree_mul_le _ _).trans (by omega), ?_⟩
    have hmul := TauCeti.OreExtension.coeff_mul_add_eq_of_natDegree_le hCdeg hpow.1
    rw [zero_add] at hmul
    rw [hmul, hpow.2, coeff_C_zero]
    simp [Algebra.mul_smul_comm]
  have hdeg : (step2AlgHom h h01 f).natDegree ≤ N := by
    conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq f, map_sum]
    refine Finset.sum_induction _
      (fun q : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01) ↦ q.natDegree ≤ N)
      (fun _ _ h₁ h₂ ↦ (TauCeti.OreExtension.natDegree_add_le _ _).trans (max_le h₁ h₂))
      (by simp) fun i hi ↦ ?_
    have hiN : i ≤ N := (TauCeti.OreExtension.le_natDegree_of_ne_zero
      (by simpa [TauCeti.OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi)).trans hf
    exact (hterm i).1.trans hiN
  refine ⟨hdeg, ?_⟩
  conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq f, map_sum,
    TauCeti.OreExtension.finsetSum_coeff]
  refine (Finset.sum_eq_single N (fun i hi hiN ↦ ?_) (fun hN ↦ ?_)).trans (hterm N).2
  · have hi_le : i ≤ N := (TauCeti.OreExtension.le_natDegree_of_ne_zero
      (by simpa [TauCeti.OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi)).trans hf
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
      ((hterm i).1.trans_lt (lt_of_le_of_ne hi_le hiN))
  · have hc0 : TauCeti.OreExtension.coeff f N = 0 := by
      simpa [TauCeti.OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hN
    simp [hc0]

private theorem bijective_step2AlgHom (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) (hp₁₂ : p₁₂ ≠ 0)
    (h22 : Function.Bijective (fun r : R ↦ sigmaAlgHom h r 1 1)) :
    Function.Bijective (step2AlgHom h h01) := by
  have hinj : Function.Injective (step2AlgHom h h01) := by
    rw [injective_iff_map_eq_zero]
    intro f hf0; by_contra hfne
    have htop := (step2AlgHom_deg_and_top_coeff h h01 (f := f) le_rfl).2
    rw [hf0, TauCeti.OreExtension.coeff_zero, ← TauCeti.OreExtension.leadingCoeff_def] at htop
    have hsmul0 : sigmaAlgHom h f.leadingCoeff 1 1 = 0 :=
      (smul_eq_zero.mp htop.symm).resolve_left (pow_ne_zero _ hp₁₂)
    exact hfne (TauCeti.OreExtension.leadingCoeff_eq_zero.mp
      (h22.1 (hsmul0.trans (by simp [map_zero (sigmaAlgHom h)]))))
  refine ⟨hinj, ?_⟩
  suffices hdeg : ∀ N : ℕ, ∀ g : TauCeti.OreExtension (diagEnd00 h h01) (deriv0 h h01),
      g.natDegree ≤ N → g ∈ Set.range (step2AlgHom h h01) from fun g ↦ hdeg g.natDegree g le_rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g hg
    obtain ⟨r, hr⟩ := h22.2 ((p₁₂ ^ N)⁻¹ • TauCeti.OreExtension.coeff g N)
    let m := TauCeti.OreExtension.monomial (σ := diagEnd00 h h01) (δ := deriv0 h h01) N r
    let g' := g + (-1 : k) • step2AlgHom h h01 m
    have hm := step2AlgHom_deg_and_top_coeff h h01
      (f := m) (N := N) (TauCeti.OreExtension.natDegree_monomial_le N r)
    have hcoeffN : TauCeti.OreExtension.coeff g' N = 0 := by
      simp [g', m, hm.2, hr, smul_inv_smul₀ (pow_ne_zero N hp₁₂)]
    have hneg_deg : ((-1 : k) • step2AlgHom h h01 m).natDegree ≤ N :=
      TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ by
        simp [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (hm.1.trans_lt hi)]
    by_cases hN0 : N = 0
    · subst hN0
      have hg'0 : g' = 0 := by
        ext n; cases n with
        | zero => simpa using hcoeffN
        | succ n =>
          have hlt : g'.natDegree < n + 1 := lt_of_le_of_lt
            ((TauCeti.OreExtension.natDegree_add_le g ((-1 : k) • step2AlgHom h h01 m)).trans
              (max_le hg hneg_deg)) (Nat.zero_lt_succ n)
          simp [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt]
      exact ⟨m, by
        have hg_sub : g - step2AlgHom h h01 m = 0 := by
          simpa [g', neg_smul, one_smul, sub_eq_add_neg] using hg'0
        exact (sub_eq_zero.mp hg_sub).symm⟩
    · have hg'_le : g'.natDegree ≤ N - 1 := by
        refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
        by_cases hiN : i = N
        · subst hiN; exact hcoeffN
        · exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt <| lt_of_le_of_lt
            ((TauCeti.OreExtension.natDegree_add_le g ((-1 : k) • step2AlgHom h h01 m)).trans
              (max_le hg hneg_deg)) (by omega)
      obtain ⟨f', hf'⟩ := ih (N - 1) (by omega) g' hg'_le
      exact ⟨m + f', by rw [map_add, hf']; simp [g']⟩

private theorem sigma_comm_identities_of_zero_one
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) (r : R) :
    p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 =
      p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 1 1) 0 0 ∧
      sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 + p₁₁ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 =
        p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 1 0) 0 0 +
          p₁₁ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 0 0 := by
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h
  let a₁ : R := sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 +
    p₁₁ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1
  let b₁ : R := p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1
  let w₁ : B := (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 * τ₁ + deltaLinearMap h
      (sigmaAlgHom h r 0 0) 1 + sigmaAlgHom h (deltaLinearMap h r 0) 1 0 : R) * y₁ +
    (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 * τ₂ +
      sigmaAlgHom h (deltaLinearMap h r 0) 1 1 : R) * y₂ +
    (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 * τ₀ +
      deltaLinearMap h (deltaLinearMap h r 0) 1 : R)
  have hway1 : (y₂ * y₁) * (r : B) = (a₁ : B) * y₁ ^ 2 + (b₁ : B) * (y₁ * y₂) + w₁ := by
    calc (y₂ * y₁) * (r : B) = y₂ * (y₁ * (r : B)) := mul_assoc _ _ _
      _ = y₂ * ((sigmaAlgHom h r 0 0 : B) * y₁ + (deltaLinearMap h r 0 : B)) := by
          rw [y₁_mul_coe h r, h01 r]; simp
      _ = (y₂ * (sigmaAlgHom h r 0 0 : B)) * y₁ + y₂ * (deltaLinearMap h r 0 : B) := by
          noncomm_ring
      _ = _ := by
          rw [y₂_mul_coe h (sigmaAlgHom h r 0 0), y₂_mul_coe h (deltaLinearMap h r 0)]
          have hy21 : (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 : B) * y₂ * y₁ =
              (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 : B) * (y₂ * y₁) := mul_assoc _ _ _
          simp only [add_mul, hy21, hR.2.1]
          dsimp only [a₁, b₁, w₁]
          push_cast; simp only [Algebra.smul_mul_assoc, sq]; noncomm_ring
  let a₂ : R := p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 1 0) 0 0 +
    p₁₁ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 0 0
  let b₂ : R := p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 1 1) 0 0
  let w₂ : B := (p₁₂ • deltaLinearMap h (sigmaAlgHom h r 1 0) 0 +
      p₁₂ • sigmaAlgHom h (deltaLinearMap h r 1) 0 0 +
      p₁₁ • deltaLinearMap h (sigmaAlgHom h r 0 0) 0 +
      p₁₁ • sigmaAlgHom h (deltaLinearMap h r 0) 0 0 +
      τ₁ * sigmaAlgHom h r 0 0 + τ₂ * sigmaAlgHom h r 1 0 : R) * y₁ +
    (p₁₂ • deltaLinearMap h (sigmaAlgHom h r 1 1) 0 + τ₂ * sigmaAlgHom h r 1 1 : R) * y₂ +
    (p₁₂ • deltaLinearMap h (deltaLinearMap h r 1) 0 +
      p₁₁ • deltaLinearMap h (deltaLinearMap h r 0) 0 +
      τ₁ * deltaLinearMap h r 0 + τ₂ * deltaLinearMap h r 1 + τ₀ * r : R)
  have hway2 : (y₂ * y₁) * (r : B) = (a₂ : B) * y₁ ^ 2 + (b₂ : B) * (y₁ * y₂) + w₂ := by
    calc (y₂ * y₁) * (r : B)
        = (p₁₂ • (y₁ * y₂) + p₁₁ • y₁ ^ 2 + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B)) * (r : B) :=
          by rw [hR.2.1]
      _ = p₁₂ • (y₁ * (y₂ * (r : B))) + p₁₁ • (y₁ * (y₁ * (r : B))) +
            (τ₁ : B) * (y₁ * (r : B)) + (τ₂ : B) * (y₂ * (r : B)) + (τ₀ : B) * (r : B) := by
          simp only [add_mul, smul_mul_assoc, sq, mul_assoc]
      _ = _ := by
          rw [y₂_mul_coe h r, y₁_mul_coe h r, h01 r]
          simp only [ZeroMemClass.coe_zero, zero_mul, add_zero, mul_add, ← mul_assoc y₁]
          rw [y₁_mul_coe h (sigmaAlgHom h r 1 0), h01 (sigmaAlgHom h r 1 0),
            y₁_mul_coe h (sigmaAlgHom h r 1 1), h01 (sigmaAlgHom h r 1 1),
            y₁_mul_coe h (deltaLinearMap h r 1), h01 (deltaLinearMap h r 1),
            y₁_mul_coe h (sigmaAlgHom h r 0 0), h01 (sigmaAlgHom h r 0 0),
            y₁_mul_coe h (deltaLinearMap h r 0), h01 (deltaLinearMap h r 0)]
          dsimp only [a₂, b₂, w₂]
          push_cast
          simp only [zero_mul, add_zero, add_mul, mul_assoc, smul_add, Algebra.smul_mul_assoc, sq]
          abel
  have hrepr := congrArg h.leftBasis.repr (hway1.symm.trans hway2)
  have hw₁ : h.leftBasis.repr w₁ (2, 0) = 0 ∧ h.leftBasis.repr w₁ (1, 1) = 0 := by
    dsimp only [w₁]; rw [repr_leftGenSpan_eq]; simp
  have hw₂ : h.leftBasis.repr w₂ (2, 0) = 0 ∧ h.leftBasis.repr w₂ (1, 1) = 0 := by
    dsimp only [w₂]; rw [repr_leftGenSpan_eq]; simp
  have hsq : ∀ s : R, h.leftBasis.repr ((s : B) * y₁ ^ 2) = Finsupp.single (2, 0) s := fun s ↦ by
    simpa [leftMonomial_apply] using h.leftBasis_repr_coe_mul_leftMonomial s (2, 0)
  have h12 : ∀ s : R, h.leftBasis.repr ((s : B) * (y₁ * y₂)) = Finsupp.single (1, 1) s := fun s ↦ by
    simpa [leftMonomial_apply] using h.leftBasis_repr_coe_mul_leftMonomial s (1, 1)
  simp only [map_add, hsq, h12] at hrepr
  have hc11 := congrArg (fun f ↦ f (1, 1)) hrepr
  have hc20 := congrArg (fun f ↦ f (2, 0)) hrepr
  simp only [Finsupp.add_apply, hw₁.1, hw₁.2, hw₂.1, hw₂.2, add_zero] at hc11 hc20
  exact ⟨by simpa using hc11, by simpa using hc20⟩

private theorem rightGen_eq_zero_of_bijective
    (hbij : Function.Bijective (rightCoeffMap R y₁ y₂)) {u v w : R}
    (h0 : y₁ * (u : B) + y₂ * (v : B) + (w : B) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hmap : rightCoeffMap R y₁ y₂
      (Finsupp.single (0, 1) u + Finsupp.single (1, 0) v + Finsupp.single (0, 0) w) = 0 := by
    simpa [rightMonomial_apply] using h0
  have hf0 := hbij.1 (hmap.trans (map_zero _).symm)
  exact ⟨by simpa using congrArg (fun f ↦ f (0, 1)) hf0,
    by simpa using congrArg (fun f ↦ f (1, 0)) hf0,
    by simpa using congrArg (fun f ↦ f (0, 0)) hf0⟩

/-- **Carvalho–Lopes–Matczuk Iterated-Ore Criterion, Order `(y₁, y₂)`, Part (b)**
(Carvalho–Lopes–Matczuk 2011, Lemma 2.1 & Theorem 2.2): when `σ₁₂ = 0`, a right double extension
is a two-sided double extension if and only if `p₁₂ ≠ 0` and both `σ₁₁` and `σ₂₂` are bijective. -/
theorem isDoubleExtension_iff_of_sigmaAlgHom_zero_one
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (h01 : ∀ r : R, sigmaAlgHom h r 0 1 = 0) :
    IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ↔
      p₁₂ ≠ 0 ∧ Function.Bijective (fun r : R ↦ sigmaAlgHom h r 0 0) ∧
        Function.Bijective (fun r : R ↦ sigmaAlgHom h r 1 1) := by
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h
  constructor
  · intro hD
    have hD' := (isDoubleExtension_iff _ _ _ _ _ _ _ _).mp hD
    have hp₁₂ := hD'.2.1
    have hinj00 : Function.Injective (diagEnd00 h h01) := by
      rw [injective_iff_map_eq_zero]; intro r hr0
      have hy : y₁ * (r : B) + y₂ * ((0 : R) : B) + ((-deltaLinearMap h r 0 : R) : B) = 0 := by
        have h1 := y₁_mul_coe h r
        change sigmaAlgHom h r 0 0 = 0 at hr0
        rw [hr0, h01 r] at h1
        simp only [ZeroMemClass.coe_zero, mul_zero, zero_mul, add_zero, Fin.isValue,
          NegMemClass.coe_neg] at h1 ⊢
        rw [h1]; abel
      exact (rightGen_eq_zero_of_bijective hD'.2.2.1 hy).1
    have hsurj11 : Function.Surjective (diagEnd11 h h01) := by
      intro s
      have hmem : (s : B) * y₂ ∈ rightGenSpan R y₁ y₂ := by
        rw [hD'.2.2.2, mem_leftGenSpan_iff]; exact ⟨0, s, 0, by simp⟩
      obtain ⟨r₁, r₂, r₀, hr⟩ := mem_rightGenSpan_iff.mp hmem
      have hexp : ((0 : R) : B) * y₁ + (s : B) * y₂ + ((0 : R) : B) =
          ((sigmaAlgHom h r₁ 0 0 + sigmaAlgHom h r₂ 1 0 : R) : B) * y₁ +
            (sigmaAlgHom h r₂ 1 1 : B) * y₂ +
            ((deltaLinearMap h r₁ 0 + deltaLinearMap h r₂ 1 + r₀ : R) : B) := by
        simp only [ZeroMemClass.coe_zero, zero_mul, zero_add, add_zero]
        rw [hr, y₁_mul_coe h r₁, y₂_mul_coe h r₂, h01 r₁]; push_cast; noncomm_ring
      exact ⟨r₂, (leftGen_unique h hexp).2.1.symm⟩
    have hinj11 : Function.Injective (diagEnd11 h h01) := by
      rw [injective_iff_map_eq_zero]; intro r hr0
      change sigmaAlgHom h r 1 1 = 0 at hr0
      obtain ⟨hc1, hc2⟩ := sigma_comm_identities_of_zero_one h h01 r
      rw [hr0, show sigmaAlgHom h 0 0 0 = 0 from by simp [map_zero (sigmaAlgHom h)],
        smul_zero] at hc1
      have hr00_11 : sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 1 = 0 :=
        (smul_eq_zero.mp hc1).resolve_left hp₁₂
      rw [hr00_11, smul_zero, add_zero] at hc2
      let u : R := -(p₁₂ • sigmaAlgHom h r 1 0 + p₁₁ • sigmaAlgHom h r 0 0)
      have hu_map : sigmaAlgHom h u 0 0 =
          -(p₁₂ • sigmaAlgHom h (sigmaAlgHom h r 1 0) 0 0 +
            p₁₁ • sigmaAlgHom h (sigmaAlgHom h r 0 0) 0 0) := by
        change diagEnd00 h h01 u = _
        rw [map_neg, map_add, map_smul, map_smul]; rfl
      have hu0 : sigmaAlgHom h u 0 0 + sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 = 0 := by
        rw [hu_map, hc2]; abel
      have hy : y₁ * (u : B) + y₂ * (sigmaAlgHom h r 0 0 : B) +
          ((-(deltaLinearMap h u 0 + deltaLinearMap h (sigmaAlgHom h r 0 0) 1) : R) : B) = 0 := by
        rw [y₁_mul_coe h u, y₂_mul_coe h (sigmaAlgHom h r 0 0), h01 u, hr00_11]
        have hu0' : (sigmaAlgHom h u 0 0 : B) + (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 : B) =
            0 := by exact_mod_cast hu0
        calc (sigmaAlgHom h u 0 0 : B) * y₁ + ((0 : R) : B) * y₂ + (deltaLinearMap h u 0 : B) +
              ((sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 : B) * y₁ + ((0 : R) : B) * y₂ +
                (deltaLinearMap h (sigmaAlgHom h r 0 0) 1 : B)) +
              ((-(deltaLinearMap h u 0 + deltaLinearMap h (sigmaAlgHom h r 0 0) 1) : R) : B)
            = ((sigmaAlgHom h u 0 0 : B) + (sigmaAlgHom h (sigmaAlgHom h r 0 0) 1 0 : B)) * y₁ := by
              push_cast; noncomm_ring
          _ = 0 := by rw [hu0', zero_mul]
      exact hinj00 ((rightGen_eq_zero_of_bijective hD'.2.2.1 hy).2.1.trans (map_zero _).symm)
    have hsurj00 : Function.Surjective (diagEnd00 h h01) := by
      intro s
      have hmem : (s : B) * y₁ ∈ rightGenSpan R y₁ y₂ := by
        rw [hD'.2.2.2, mem_leftGenSpan_iff]; exact ⟨s, 0, 0, by simp⟩
      obtain ⟨r₁, r₂, r₀, hr⟩ := mem_rightGenSpan_iff.mp hmem
      have hexp : (s : B) * y₁ + ((0 : R) : B) * y₂ + ((0 : R) : B) =
          ((sigmaAlgHom h r₁ 0 0 + sigmaAlgHom h r₂ 1 0 : R) : B) * y₁ +
            (sigmaAlgHom h r₂ 1 1 : B) * y₂ +
            ((deltaLinearMap h r₁ 0 + deltaLinearMap h r₂ 1 + r₀ : R) : B) := by
        simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
        rw [hr, y₁_mul_coe h r₁, y₂_mul_coe h r₂, h01 r₁]; push_cast; noncomm_ring
      have hu := leftGen_unique h hexp
      have hr₂ : r₂ = 0 := hinj11 (hu.2.1.symm.trans (map_zero _).symm)
      refine ⟨r₁, ?_⟩; subst hr₂
      change sigmaAlgHom h r₁ 0 0 = s
      simpa [map_zero (sigmaAlgHom h)] using hu.1.symm
    exact ⟨hp₁₂, ⟨hinj00, hsurj00⟩, ⟨hinj11, hsurj11⟩⟩
  · rintro ⟨hp₁₂, h00, h11⟩
    refine (isDoubleExtension_iff _ _ _ _ _ _ _ _).mpr ⟨h, hp₁₂, ?_, ?_⟩
    · have hbij2 : Function.Bijective (step2AlgHom h h01) := bijective_step2AlgHom h h01 hp₁₂ h11
      let e₂ := TauCeti.OreExtension.rightCoeffLinearEquiv (δ := step2Deriv h h01) hbij2
      let h00' : Function.Bijective (diagEnd00 h h01) := h00
      let e₁ := TauCeti.OreExtension.rightCoeffLinearEquiv (δ := deriv0 h h01) h00'
      let eTot : B ≃ₗ[k] ((ℕ × ℕ) →₀ R) :=
        (iterOrder12Equiv h h01).symm.toLinearEquiv.trans
          (e₂.trans ((Finsupp.mapRange.linearEquiv e₁).trans (Finsupp.curryLinearEquiv k).symm))
      have hsymm : eTot.symm.toLinearMap = rightCoeffMap R y₁ y₂ := by
        ext ⟨i, j⟩ r
        have hcur : (Finsupp.curryLinearEquiv k) (Finsupp.single (i, j) r) =
            Finsupp.single i (Finsupp.single j r) := by simp
        change iterOrder12Equiv h h01 (e₂.symm ((Finsupp.mapRange.linearEquiv e₁).symm
          ((Finsupp.curryLinearEquiv k) (Finsupp.single (i, j) r)))) = _
        rw [hcur]
        dsimp only [iterOrder12Equiv, AlgEquiv.coe_ofBijective]
        rw [Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply,
          Finsupp.mapRange_single]
        change (TauCeti.OreExtension.liftAlgHom (baseLift12 h h01) y₂ (step2_leibniz h h01))
          ((TauCeti.OreExtension.rightCoeffLinearEquiv (δ := step2Deriv h h01) hbij2).symm
            (Finsupp.single i
              ((TauCeti.OreExtension.rightCoeffLinearEquiv (δ := deriv0 h h01) h00').symm
                (Finsupp.single j r)))) = _
        rw [TauCeti.OreExtension.rightCoeffLinearEquiv_symm_apply,
          TauCeti.OreExtension.ofRightCoeff_single, map_mul, map_pow,
          TauCeti.OreExtension.liftAlgHom_X, TauCeti.OreExtension.liftAlgHom_C,
          TauCeti.OreExtension.rightCoeffLinearEquiv_symm_apply,
          TauCeti.OreExtension.ofRightCoeff_single,
          baseLift12, map_mul, map_pow,
          TauCeti.OreExtension.liftAlgHom_X, TauCeti.OreExtension.liftAlgHom_C]
        simp [mul_assoc]
      rw [← hsymm]; exact eTot.symm.bijective
    · refine le_antisymm hR.2.2.2 ?_
      intro x hx
      obtain ⟨s₁, s₂, s₀, rfl⟩ := mem_leftGenSpan_iff.mp hx
      obtain ⟨r₂, hr₂⟩ := h11.2 s₂
      obtain ⟨r₁, hr₁⟩ := h00.2 (s₁ - sigmaAlgHom h r₂ 1 0)
      change sigmaAlgHom h r₂ 1 1 = s₂ at hr₂
      change sigmaAlgHom h r₁ 0 0 = s₁ - sigmaAlgHom h r₂ 1 0 at hr₁
      rw [mem_rightGenSpan_iff]
      refine ⟨r₁, r₂, s₀ - deltaLinearMap h r₁ 0 - deltaLinearMap h r₂ 1, ?_⟩
      rw [y₁_mul_coe h r₁, y₂_mul_coe h r₂, h01 r₁, hr₁, hr₂]; push_cast; noncomm_ring

end Order12

section Order21

variable {R : Subalgebra k B} {y₁ y₂ : B} {p₁₂ p₁₁ : k} {τ₀ τ₁ τ₂ : R}

private theorem bijective_of_swap_triangular
    {Φ Ψ : ((ℕ × ℕ) →₀ R) →ₗ[k] B} (hΦ : Function.Bijective Φ) {q : k} (hq : q ≠ 0)
    (htri : ∀ (i j : ℕ) (r : R), ∃ g : (ℕ × ℕ) →₀ R,
      (∀ ab ∈ g.support, ab.1 + ab.2 < i + j) ∧
        Ψ (Finsupp.single (i, j) r) = Φ (Finsupp.single (j, i) (q ^ (i * j) • r) + g)) :
    Function.Bijective Ψ := by
  let eΦ := LinearEquiv.ofBijective Φ hΦ
  let T : ((ℕ × ℕ) →₀ R) →ₗ[k] ((ℕ × ℕ) →₀ R) := eΦ.symm.toLinearMap.comp Ψ
  have hT_single : ∀ (i j : ℕ) (r : R), ∃ g : (ℕ × ℕ) →₀ R,
      (∀ ab ∈ g.support, ab.1 + ab.2 < i + j) ∧
        T (Finsupp.single (i, j) r) = Finsupp.single (j, i) (q ^ (i * j) • r) + g := fun i j r ↦ by
    obtain ⟨g, hg, heq⟩ := htri i j r
    exact ⟨g, hg, by simpa [T, eΦ] using congrArg eΦ.symm heq⟩
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro f hf0; by_contra hfne
    obtain ⟨⟨i₀, j₀⟩, hij₀, hmax⟩ := Finset.exists_mem_eq_sup f.support
      (Finsupp.support_nonempty_iff.mpr hfne) (fun ab ↦ ab.1 + ab.2)
    have hsum : f = ∑ ab ∈ f.support, Finsupp.single ab (f ab) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum]
    let evalAt : ((ℕ × ℕ) →₀ R) →+ R := Finsupp.applyAddHom (j₀, i₀)
    have heval := congrArg evalAt (hsum ▸ hf0)
    rw [map_sum, map_zero] at heval
    have hterm : ∑ ab ∈ f.support, T (Finsupp.single ab (f ab)) (j₀, i₀) =
        q ^ (i₀ * j₀) • f (i₀, j₀) := by
      refine (Finset.sum_eq_single (i₀, j₀) (fun ab hij hne ↦ ?_)
        (fun hnot ↦ absurd hij₀ hnot)).trans ?_
      · obtain ⟨i, j⟩ := ab
        obtain ⟨g, hg, hTg⟩ := hT_single i j (f (i, j))
        have hle : i + j ≤ i₀ + j₀ := hmax ▸ Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hij
        have hg0 : g (j₀, i₀) = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ by have := hg _ hm; omega
        have hs0 : (Finsupp.single (j, i) (q ^ (i * j) • f (i, j)) : (ℕ × ℕ) →₀ R)
            (j₀, i₀) = 0 := by
          rw [Finsupp.single_eq_of_ne]; intro heq; apply hne; cases heq; rfl
        rw [hTg, Finsupp.add_apply, hs0, hg0, add_zero]
      · obtain ⟨g, hg, hTg⟩ := hT_single i₀ j₀ (f (i₀, j₀))
        have hg0 : g (j₀, i₀) = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ by have := hg _ hm; omega
        rw [hTg, Finsupp.add_apply, Finsupp.single_eq_same, hg0, add_zero]
    simp only [evalAt, Finsupp.applyAddHom_apply, Finsupp.finsetSum_apply] at heval
    rw [hterm] at heval
    exact Finsupp.mem_support_iff.mp hij₀
      ((smul_eq_zero.mp heval).resolve_left (pow_ne_zero _ hq))
  have hsurj : Function.Surjective T := by
    suffices hdeg : ∀ (n : ℕ) (a b : ℕ) (s : R), a + b = n →
        Finsupp.single (a, b) s ∈ LinearMap.range T by
      intro f; rw [← LinearMap.mem_range, ← Finsupp.sum_single f]
      exact Submodule.sum_mem _ fun ⟨a, b⟩ _ ↦ hdeg (a + b) a b (f (a, b)) rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b s hab
      obtain ⟨g, hg, hTg⟩ := hT_single b a ((q ^ (b * a))⁻¹ • s)
      rw [smul_inv_smul₀ (pow_ne_zero _ hq)] at hTg
      have hg_mem : g ∈ LinearMap.range T := by
        rw [← Finsupp.sum_single g]
        exact Submodule.sum_mem _ fun ⟨u, v⟩ huv ↦
          ih (u + v) (by have := hg _ huv; omega) u v (g (u, v)) rfl
      obtain ⟨w, hw⟩ := hg_mem
      exact ⟨Finsupp.single (b, a) ((q ^ (b * a))⁻¹ • s) - w,
        by rw [map_sub, hTg, hw, add_sub_cancel_right]⟩
  have hΨ : Ψ = eΦ.toLinearMap.comp T := by ext ij r; simp [T, eΦ]
  rw [hΨ]; exact eΦ.bijective.comp ⟨hinj, hsurj⟩

private def leftDegSubmodule (R : Subalgebra k B) (y₁ y₂ : B) (n : ℕ) : Submodule k B :=
  (Submodule.span k {f : (ℕ × ℕ) →₀ R | ∀ ab ∈ f.support, ab.1 + ab.2 ≤ n}).map
    (leftCoeffMap R y₁ y₂)

private theorem coe_mul_leftMonomial_mem_leftDegSubmodule {a b n : ℕ} (r : R) (hab : a + b ≤ n) :
    (r : B) * leftMonomial y₁ y₂ (a, b) ∈ leftDegSubmodule R y₁ y₂ n := by
  refine ⟨Finsupp.single (a, b) r, Submodule.subset_span fun uv huv ↦ ?_, by simp⟩
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset huv) with rfl; exact hab

private theorem leftDegSubmodule_mono {m n : ℕ} (hmn : m ≤ n) :
    leftDegSubmodule R y₁ y₂ m ≤ leftDegSubmodule R y₁ y₂ n :=
  Submodule.map_mono (Submodule.span_mono fun _ hf ab hab ↦ (hf ab hab).trans hmn)

private theorem left_mul_coe_mem_leftDegSubmodule {n : ℕ} (s : R) {x : B}
    (hx : x ∈ leftDegSubmodule R y₁ y₂ n) : (s : B) * x ∈ leftDegSubmodule R y₁ y₂ n := by
  rcases hx with ⟨f, hf, rfl⟩
  refine Submodule.span_induction (p := fun g _ ↦
      (s : B) * leftCoeffMap R y₁ y₂ g ∈ leftDegSubmodule R y₁ y₂ n)
    (fun g hg ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, mul_add]; exact add_mem h₁ h₂)
    (fun c _ _ hg ↦ by rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hg) hf
  rw [← Finsupp.sum_single g, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun ⟨a, b⟩ hab ↦ ?_
  rw [leftCoeffMap_single, ← mul_assoc]
  exact coe_mul_leftMonomial_mem_leftDegSubmodule (s * g (a, b)) (hg _ hab)

private theorem left_filtration_step
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂) :
    ∀ n : ℕ,
      (∀ a b : ℕ, a + b = n →
        y₂ * leftMonomial y₁ y₂ (a, b) - p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1) ∈
          leftDegSubmodule R y₁ y₂ n) ∧
      (∀ x ∈ leftDegSubmodule R y₁ y₂ n,
        y₁ * x ∈ leftDegSubmodule R y₁ y₂ (n + 1) ∧
          y₂ * x ∈ leftDegSubmodule R y₁ y₂ (n + 1)) := by
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcomm : ∀ a b : ℕ, a + b = n →
        y₂ * leftMonomial y₁ y₂ (a, b) - p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1) ∈
          leftDegSubmodule R y₁ y₂ n := by
      intro a; induction a with
      | zero =>
        intro b _
        rw [show y₂ * leftMonomial y₁ y₂ (0, b) - p₁₂ ^ 0 • leftMonomial y₁ y₂ (0, b + 1) = 0 by
          simp [leftMonomial_apply, pow_succ']]
        exact zero_mem _
      | succ a _ =>
        intro b hab
        have hprev := ih (a + b) (by omega)
        let u := y₂ * leftMonomial y₁ y₂ (a, b) - p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1)
        have hu : u ∈ leftDegSubmodule R y₁ y₂ (a + b) := hprev.1 a b rfl
        have hy2_ab : y₂ * leftMonomial y₁ y₂ (a, b) =
            p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1) + u := by simp [u]
        have hy2_mem : y₂ * leftMonomial y₁ y₂ (a, b) ∈ leftDegSubmodule R y₁ y₂ n := by
          rw [hy2_ab]
          refine add_mem (Submodule.smul_mem _ _ ?_) (leftDegSubmodule_mono (by omega) hu)
          simpa using coe_mul_leftMonomial_mem_leftDegSubmodule (1 : R)
            (y₁ := y₁) (y₂ := y₂) (by omega : a + (b + 1) ≤ n)
        have hexp : y₂ * leftMonomial y₁ y₂ (a + 1, b) -
            p₁₂ ^ (a + 1) • leftMonomial y₁ y₂ (a + 1, b + 1) =
            p₁₂ • (y₁ * u) + (τ₁ : B) * leftMonomial y₁ y₂ (a + 1, b) +
              (τ₂ : B) * (y₂ * leftMonomial y₁ y₂ (a, b)) +
              (τ₀ : B) * leftMonomial y₁ y₂ (a, b) := by
          have hrel0 : y₂ * y₁ = p₁₂ • (y₁ * y₂) + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) := by
            simpa using hR.2.1
          have hlhs : y₂ * leftMonomial y₁ y₂ (a + 1, b) =
              (y₂ * y₁) * leftMonomial y₁ y₂ (a, b) := by
            simp [leftMonomial_apply, pow_succ', mul_assoc]
          have hy1m : y₁ * leftMonomial y₁ y₂ (a, b + 1) = leftMonomial y₁ y₂ (a + 1, b + 1) := by
            simp [leftMonomial_apply, pow_succ', mul_assoc]
          have htau1 : (τ₁ : B) * y₁ * leftMonomial y₁ y₂ (a, b) =
              (τ₁ : B) * leftMonomial y₁ y₂ (a + 1, b) := by
            simp [leftMonomial_apply, pow_succ', mul_assoc]
          rw [hlhs, hrel0]
          simp only [add_mul, smul_mul_assoc, mul_assoc y₁, mul_assoc (τ₂ : B), htau1]
          rw [show y₁ * (y₂ * leftMonomial y₁ y₂ (a, b)) =
              p₁₂ ^ a • leftMonomial y₁ y₂ (a + 1, b + 1) + y₁ * u by
            rw [hy2_ab, mul_add, mul_smul_comm, hy1m]]
          simp only [smul_add, smul_smul, ← pow_succ']; abel
        rw [hexp]
        exact add_mem (add_mem (add_mem
          (Submodule.smul_mem _ p₁₂ (leftDegSubmodule_mono (by omega) ((hprev.2 u hu).1)))
          (coe_mul_leftMonomial_mem_leftDegSubmodule τ₁ (by omega)))
          (left_mul_coe_mem_leftDegSubmodule τ₂ hy2_mem))
          (coe_mul_leftMonomial_mem_leftDegSubmodule τ₀ (by omega))
    refine ⟨hcomm, fun x hx ↦ ?_⟩
    have hmon : ∀ a b : ℕ, a + b ≤ n → ∀ r : R,
        y₁ * ((r : B) * leftMonomial y₁ y₂ (a, b)) ∈ leftDegSubmodule R y₁ y₂ (n + 1) ∧
          y₂ * ((r : B) * leftMonomial y₁ y₂ (a, b)) ∈ leftDegSubmodule R y₁ y₂ (n + 1) := by
      intro a b hab r
      have hy2_ab : y₂ * leftMonomial y₁ y₂ (a, b) ∈ leftDegSubmodule R y₁ y₂ (n + 1) := by
        have hc : y₂ * leftMonomial y₁ y₂ (a, b) - p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1) ∈
            leftDegSubmodule R y₁ y₂ (a + b) := by
          by_cases heq : a + b = n
          · rw [heq]; exact hcomm a b heq
          · exact (ih (a + b) (by omega)).1 a b rfl
        have hlead : p₁₂ ^ a • leftMonomial y₁ y₂ (a, b + 1) ∈
            leftDegSubmodule R y₁ y₂ (n + 1) := by
          simpa using Submodule.smul_mem _ (p₁₂ ^ a)
            (coe_mul_leftMonomial_mem_leftDegSubmodule (1 : R)
              (y₁ := y₁) (y₂ := y₂) (by omega : a + (b + 1) ≤ n + 1))
        simpa using add_mem (leftDegSubmodule_mono (by omega) hc) hlead
      have hy1_ab : y₁ * leftMonomial y₁ y₂ (a, b) ∈ leftDegSubmodule R y₁ y₂ (n + 1) := by
        simpa [leftMonomial_apply, pow_succ', mul_assoc] using
          coe_mul_leftMonomial_mem_leftDegSubmodule (1 : R)
            (y₁ := y₁) (y₂ := y₂) (by omega : a + 1 + b ≤ n + 1)
      have hgen : ∀ s₁ s₂ s₀ : R,
          ((s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B)) * leftMonomial y₁ y₂ (a, b) ∈
            leftDegSubmodule R y₁ y₂ (n + 1) := fun s₁ s₂ s₀ ↦ by
        rw [add_mul, add_mul, mul_assoc, mul_assoc]
        exact add_mem (add_mem (left_mul_coe_mem_leftDegSubmodule s₁ hy1_ab)
          (left_mul_coe_mem_leftDegSubmodule s₂ hy2_ab))
          (coe_mul_leftMonomial_mem_leftDegSubmodule s₀ (by omega))
      exact ⟨by rw [← mul_assoc, y₁_mul_coe h r]; exact hgen _ _ _,
        by rw [← mul_assoc, y₂_mul_coe h r]; exact hgen _ _ _⟩
    rcases hx with ⟨f, hf, rfl⟩
    refine Submodule.span_induction (p := fun g _ ↦
        y₁ * leftCoeffMap R y₁ y₂ g ∈ leftDegSubmodule R y₁ y₂ (n + 1) ∧
          y₂ * leftCoeffMap R y₁ y₂ g ∈ leftDegSubmodule R y₁ y₂ (n + 1))
      (fun g hg ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ ⟨by rw [map_add, mul_add]; exact add_mem h₁.1 h₂.1,
        by rw [map_add, mul_add]; exact add_mem h₁.2 h₂.2⟩)
      (fun c _ _ hg ↦ ⟨by rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hg.1,
        by rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hg.2⟩) hf
    rw [← Finsupp.sum_single g, Finsupp.sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Submodule.sum_mem _ fun ⟨a, b⟩ hab ↦ by
        rw [leftCoeffMap_single]; exact (hmon a b (hg _ hab) (g (a, b))).1,
      Submodule.sum_mem _ fun ⟨a, b⟩ hab ↦ by
        rw [leftCoeffMap_single]; exact (hmon a b (hg _ hab) (g (a, b))).2⟩

private theorem y₂_pow_mul_y₁_pow_sub_mem
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂) (i j : ℕ) (hij : 1 ≤ i + j) :
    y₂ ^ i * y₁ ^ j - p₁₂ ^ (i * j) • leftMonomial y₁ y₂ (j, i) ∈
      leftDegSubmodule R y₁ y₂ (i + j - 1) := by
  induction i with
  | zero =>
    rw [show y₂ ^ 0 * y₁ ^ j - p₁₂ ^ (0 * j) • leftMonomial y₁ y₂ (j, 0) = 0 by
      simp [leftMonomial_apply]]
    exact zero_mem _
  | succ i ih =>
    by_cases h0 : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      rw [show y₂ ^ 1 * y₁ ^ 0 - p₁₂ ^ (1 * 0) • leftMonomial y₁ y₂ (0, 1) = 0 by
        simp [leftMonomial_apply]]
      exact zero_mem _
    · let u := y₂ ^ i * y₁ ^ j - p₁₂ ^ (i * j) • leftMonomial y₁ y₂ (j, i)
      have hu : u ∈ leftDegSubmodule R y₁ y₂ (i + j - 1) := ih (by omega)
      have hy2u : y₂ * u ∈ leftDegSubmodule R y₁ y₂ (i + 1 + j - 1) := by
        have hstep := ((left_filtration_step h (i + j - 1)).2 u hu).2
        rwa [show i + j - 1 + 1 = i + 1 + j - 1 by omega] at hstep
      have hcomm : y₂ * leftMonomial y₁ y₂ (j, i) - p₁₂ ^ j • leftMonomial y₁ y₂ (j, i + 1) ∈
          leftDegSubmodule R y₁ y₂ (i + 1 + j - 1) := by
        have hc := (left_filtration_step h (j + i)).1 j i rfl
        rwa [show j + i = i + 1 + j - 1 by omega] at hc
      have hexp : y₂ ^ (i + 1) * y₁ ^ j - p₁₂ ^ ((i + 1) * j) • leftMonomial y₁ y₂ (j, i + 1) =
          y₂ * u + p₁₂ ^ (i * j) •
            (y₂ * leftMonomial y₁ y₂ (j, i) - p₁₂ ^ j • leftMonomial y₁ y₂ (j, i + 1)) := by
        have huv : y₂ ^ i * y₁ ^ j = p₁₂ ^ (i * j) • leftMonomial y₁ y₂ (j, i) + u := by simp [u]
        rw [pow_succ', mul_assoc, huv, mul_add, mul_smul_comm, smul_sub, smul_smul, ← pow_add,
          Nat.succ_mul]; abel
      rw [hexp]; exact add_mem hy2u (Submodule.smul_mem _ _ hcomm)

private theorem exists_f_of_mem_leftDegSubmodule {n : ℕ} {x : B}
    (hx : x ∈ leftDegSubmodule R y₁ y₂ n) :
    ∃ g : (ℕ × ℕ) →₀ R, (∀ ab ∈ g.support, ab.1 + ab.2 ≤ n) ∧ leftCoeffMap R y₁ y₂ g = x := by
  rcases hx with ⟨f, hf, rfl⟩
  refine Submodule.span_induction (p := fun f _ ↦
      ∃ g : (ℕ × ℕ) →₀ R, (∀ ab ∈ g.support, ab.1 + ab.2 ≤ n) ∧
        leftCoeffMap R y₁ y₂ g = leftCoeffMap R y₁ y₂ f)
    (fun f hf ↦ ⟨f, hf, rfl⟩) ⟨0, by simp, by simp⟩
    (fun _ _ _ _ ⟨g₁, hg₁, he₁⟩ ⟨g₂, hg₂, he₂⟩ ↦
      ⟨g₁ + g₂, fun ab hab ↦ (Finset.mem_union.mp (Finsupp.support_add hab)).elim
        (hg₁ ab) (hg₂ ab), by rw [map_add, map_add, he₁, he₂]⟩)
    (fun c _ _ ⟨g, hg, he⟩ ↦ ⟨c • g, fun ab hab ↦ hg ab (Finsupp.support_smul hab),
      by rw [map_smul, map_smul, he]⟩) hf

/-- Swapping `(y₁, y₂)` at `p₁₁ = 0` and `p₁₂ ≠ 0` preserves `IsRightDoubleExtension`. -/
theorem isRightDoubleExtension_swap_of_p11_eq_zero
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂) (hp₁₂ : p₁₂ ≠ 0) :
    IsRightDoubleExtension R y₂ y₁ p₁₂⁻¹ 0 (-(p₁₂⁻¹ • τ₀)) (-(p₁₂⁻¹ • τ₂)) (-(p₁₂⁻¹ • τ₁)) := by
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h
  refine (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mpr
    ⟨Set.pair_comm y₂ y₁ ▸ hR.1, ?_, ?_, ?_⟩
  · have hrel0 : y₂ * y₁ = p₁₂ • (y₁ * y₂) + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) := by
      simpa using hR.2.1
    have hsmul := congrArg (fun b : B ↦ p₁₂⁻¹ • b) hrel0
    simp only [smul_add, inv_smul_smul₀ hp₁₂] at hsmul
    push_cast; simp only [neg_mul, smul_mul_assoc, zero_smul, add_zero]
    rw [← sub_eq_zero] at hsmul ⊢; convert neg_eq_zero.mpr hsmul using 1; abel
  · refine bijective_of_swap_triangular hR.2.2.1 hp₁₂ fun i j r ↦ ?_
    by_cases hij0 : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨g, hg, hgeq⟩ := exists_f_of_mem_leftDegSubmodule
        (left_mul_coe_mem_leftDegSubmodule r (y₂_pow_mul_y₁_pow_sub_mem h i j (by omega)))
      refine ⟨g, fun ab hab ↦ by have := hg ab hab; omega, ?_⟩
      rw [map_add, leftCoeffMap_single, leftCoeffMap_single, hgeq, mul_sub, mul_smul_comm]
      simp [leftMonomial_apply, Algebra.smul_mul_assoc]
  · rw [rightGenSpan_comm, leftGenSpan_comm]; exact hR.2.2.2

private def opSubalgebra (R : Subalgebra k B) : Subalgebra k Bᵐᵒᵖ where
  carrier := {x | x.unop ∈ R}
  mul_mem' ha hb := R.mul_mem hb ha
  one_mem' := R.one_mem
  add_mem' ha hb := R.add_mem ha hb
  zero_mem' := R.zero_mem
  algebraMap_mem' c := R.algebraMap_mem c

private def opSubEquiv (R : Subalgebra k B) : R ≃ₗ[k] opSubalgebra R where
  toFun r := ⟨MulOpposite.op (r : B), r.2⟩
  invFun r := ⟨r.1.unop, r.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def opCoeffEquiv (R : Subalgebra k B) :
    ((ℕ × ℕ) →₀ R) ≃ₗ[k] ((ℕ × ℕ) →₀ opSubalgebra R) :=
  (Finsupp.domLCongr (Equiv.prodComm ℕ ℕ)).trans (Finsupp.mapRange.linearEquiv (opSubEquiv R))

private theorem leftCoeffMap_opSubalgebra_comp (R : Subalgebra k B) (y₁ y₂ : B) :
    (leftCoeffMap (opSubalgebra R) (MulOpposite.op y₁) (MulOpposite.op y₂)).comp
        (opCoeffEquiv R).toLinearMap =
      (MulOpposite.opLinearEquiv k).toLinearMap.comp (rightCoeffMap R y₁ y₂) := by
  ext ij r; rcases ij with ⟨i, j⟩
  have hs : opCoeffEquiv R (Finsupp.single (i, j) r) = Finsupp.single (j, i) (opSubEquiv R r) := by
    simp [opCoeffEquiv]
  change leftCoeffMap (opSubalgebra R) (MulOpposite.op y₁) (MulOpposite.op y₂)
    (opCoeffEquiv R (Finsupp.single (i, j) r)) = _
  rw [hs, leftCoeffMap_single]
  have hsub_val : ((opSubEquiv R r : opSubalgebra R) : Bᵐᵒᵖ) = MulOpposite.op (r : B) := rfl
  rw [hsub_val]
  simp [leftMonomial_apply, rightMonomial_apply, ← MulOpposite.op_pow, ← MulOpposite.op_mul]

/-- Swapping `(y₁, y₂)` at `p₁₁ = 0` and `p₁₂ ≠ 0` preserves `IsDoubleExtension`. -/
theorem isDoubleExtension_swap_of_p11_eq_zero
    (hD : IsDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂) :
    IsDoubleExtension R y₂ y₁ p₁₂⁻¹ 0 (-(p₁₂⁻¹ • τ₀)) (-(p₁₂⁻¹ • τ₂)) (-(p₁₂⁻¹ • τ₁)) := by
  have hD' := (isDoubleExtension_iff _ _ _ _ _ _ _ _).mp hD
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp hD'.1
  have hp₁₂ := hD'.2.1
  refine (isDoubleExtension_iff _ _ _ _ _ _ _ _).mpr
    ⟨isRightDoubleExtension_swap_of_p11_eq_zero hD'.1 hp₁₂, inv_ne_zero hp₁₂, ?_, ?_⟩
  · have hmemc : (-(p₁₂⁻¹ • τ₁) : R) * y₁ + (-(p₁₂⁻¹ • τ₂) : R) * y₂ + (-(p₁₂⁻¹ • τ₀) : R) ∈
        rightGenSpan R y₁ y₂ := by
      rw [hD'.2.2.2, mem_leftGenSpan_iff]; exact ⟨_, _, _, rfl⟩
    obtain ⟨c₁, c₂, c₀, hc⟩ := mem_rightGenSpan_iff.mp hmemc
    have hop : IsRightDoubleExtension (opSubalgebra R) (MulOpposite.op y₁) (MulOpposite.op y₂)
        p₁₂⁻¹ 0 ⟨MulOpposite.op (c₀ : B), c₀.2⟩ ⟨MulOpposite.op (c₁ : B), c₁.2⟩
        ⟨MulOpposite.op (c₂ : B), c₂.2⟩ := by
      refine (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [eq_top_iff]; rintro ⟨x⟩ _
        have hx : x ∈ Algebra.adjoin k ((R : Set B) ∪ {y₁, y₂}) := by rw [hR.1]; trivial
        refine Algebra.adjoin_induction (fun b hb ↦ ?_) (fun a ↦ Subalgebra.algebraMap_mem _ a)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem hb ha) hx
        rcases hb with hbR | (rfl | rfl)
        · exact Algebra.subset_adjoin (Or.inl hbR)
        · exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
        · exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      · have hrel0 : y₂ * y₁ = p₁₂ • (y₁ * y₂) + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) := by
          simpa using hR.2.1
        have hs := congrArg (fun b : B ↦ p₁₂⁻¹ • b) hrel0
        simp only [smul_add, inv_smul_smul₀ hp₁₂] at hs
        have hy12 : y₁ * y₂ = p₁₂⁻¹ • (y₂ * y₁) +
            ((-(p₁₂⁻¹ • τ₁) : R) * y₁ + (-(p₁₂⁻¹ • τ₂) : R) * y₂ + (-(p₁₂⁻¹ • τ₀) : R)) := by
          push_cast; simp only [neg_mul, smul_mul_assoc]
          rw [← sub_eq_zero] at hs ⊢; convert neg_eq_zero.mpr hs using 1; abel
        rw [hc] at hy12
        simpa [← MulOpposite.op_mul, ← MulOpposite.op_smul, ← MulOpposite.op_add, add_assoc] using
          congrArg MulOpposite.op hy12
      · have hfn : ⇑(leftCoeffMap (opSubalgebra R) (MulOpposite.op y₁) (MulOpposite.op y₂)) ∘
            ⇑(opCoeffEquiv R) = ⇑(MulOpposite.opLinearEquiv k) ∘ ⇑(rightCoeffMap R y₁ y₂) :=
          funext fun f ↦ LinearMap.congr_fun (leftCoeffMap_opSubalgebra_comp R y₁ y₂) f
        exact (Function.Bijective.of_comp_iff _ (opCoeffEquiv R).bijective).mp
          (hfn.symm ▸ (MulOpposite.opLinearEquiv k).bijective.comp hD'.2.2.1)
      · intro b hb
        obtain ⟨r₁, r₂, r₀, rfl⟩ := mem_rightGenSpan_iff.mp hb
        have hmems : (r₁.1.unop : B) * y₁ + (r₂.1.unop : B) * y₂ +
            (r₀.1.unop : B) ∈ rightGenSpan R y₁ y₂ := by
          rw [hD'.2.2.2, mem_leftGenSpan_iff]; exact ⟨⟨_, r₁.2⟩, ⟨_, r₂.2⟩, ⟨_, r₀.2⟩, rfl⟩
        obtain ⟨s₁, s₂, s₀, hs⟩ := mem_rightGenSpan_iff.mp hmems
        rw [mem_leftGenSpan_iff]
        refine ⟨⟨MulOpposite.op (s₁ : B), s₁.2⟩, ⟨MulOpposite.op (s₂ : B), s₂.2⟩,
          ⟨MulOpposite.op (s₀ : B), s₀.2⟩, ?_⟩
        apply MulOpposite.unop_injective
        simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op]
        exact hs
    have hop_swap := isRightDoubleExtension_swap_of_p11_eq_zero hop (inv_ne_zero hp₁₂)
    have hop_swap' := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp hop_swap
    have hfn2 : ⇑(MulOpposite.opLinearEquiv k) ∘ ⇑(rightCoeffMap R y₂ y₁) =
        ⇑(leftCoeffMap (opSubalgebra R) (MulOpposite.op y₂) (MulOpposite.op y₁)) ∘
          ⇑(opCoeffEquiv R) :=
      funext fun f ↦ (LinearMap.congr_fun (leftCoeffMap_opSubalgebra_comp R y₂ y₁) f).symm
    exact (Function.Bijective.of_comp_iff' (MulOpposite.opLinearEquiv k).bijective _).mp
      (hfn2 ▸ hop_swap'.2.2.1.comp (opCoeffEquiv R).bijective)
  · rw [rightGenSpan_comm, leftGenSpan_comm]; exact hD'.2.2.2

private theorem sigmaAlgHom_swap_of_p11_eq_zero
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂) (hp₁₂ : p₁₂ ≠ 0) (r : R) :
    sigmaAlgHom (isRightDoubleExtension_swap_of_p11_eq_zero h hp₁₂) r =
      Matrix.of ![![sigmaAlgHom h r 1 1, sigmaAlgHom h r 1 0],
        ![sigmaAlgHom h r 0 1, sigmaAlgHom h r 0 0]] := by
  refine ((eq_sigmaAlgHom_and_deltaLinearMap_iff
    (isRightDoubleExtension_swap_of_p11_eq_zero h hp₁₂) r _
    ![deltaLinearMap h r 1, deltaLinearMap h r 0]).mpr ?_).1.symm
  exact ⟨by simpa [add_comm ((sigmaAlgHom h r 1 0 : B) * y₁)] using y₂_mul_coe h r,
    by simpa [add_comm ((sigmaAlgHom h r 0 0 : B) * y₁)] using y₁_mul_coe h r⟩

/-- **Carvalho–Lopes–Matczuk Iterated-Ore Criterion, Order `(y₂, y₁)`, Part (a)**
(Carvalho–Lopes–Matczuk 2011, Theorem 2.4): for nontrivial `B`, a right double extension admits an
iterated Ore presentation `R[y₂; σ₂', d₂'][y₁; σ₁', d₁']` if and only if `σ₂₁ = 0`, `p₁₂ ≠ 0`, and
`p₁₁ = 0`. -/
theorem isIteratedOreOrder21_iff [Nontrivial B]
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    IsIteratedOreOrder21 R y₁ y₂ ↔
      (∀ r : R, sigmaAlgHom h r 1 0 = 0) ∧ p₁₂ ≠ 0 ∧ p₁₁ = 0 := by
  have hR := (isRightDoubleExtension_iff _ _ _ _ _ _ _ _).mp h
  constructor
  · rintro ⟨σ₂', d₂', σ₁', d₁', e, heR, hey₂, hey₁⟩
    have : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩⟩
    have h10 : ∀ r : R, sigmaAlgHom h r 1 0 = 0 := fun r ↦ by
      have hrel := congrArg (fun p ↦ e (TauCeti.OreExtension.C p))
        (TauCeti.OreExtension.X_mul_C (σ := σ₂') (δ := d₂') r)
      simp only [TauCeti.OreExtension.C_mul, map_add, map_mul, hey₂, heR] at hrel
      exact (leftGen_unique h ((y₂_mul_coe h r).symm.trans
        (show y₂ * (r : B) = ((0 : R) : B) * y₁ + (σ₂' r : B) * y₂ + (d₂' r : B) by
          simpa using hrel))).1
    have hCX : ∀ g : TauCeti.OreExtension σ₂' d₂',
        TauCeti.OreExtension.C (σ := σ₁') (δ := d₁') g * TauCeti.OreExtension.X =
          TauCeti.OreExtension.monomial 1 g := fun g ↦ by
      simpa using TauCeti.OreExtension.C_mul_X_pow_eq_monomial (σ := σ₁') (δ := d₁') g 1
    have hy1' : e.symm y₁ = TauCeti.OreExtension.X := e.injective (by simp [hey₁])
    have hy2' : e.symm y₂ = TauCeti.OreExtension.C TauCeti.OreExtension.X :=
      e.injective (by simp [hey₂])
    have hR' : ∀ r : R, e.symm (r : B) = TauCeti.OreExtension.C (TauCeti.OreExtension.C r) :=
      fun r ↦ e.injective (by simp [heR])
    let P2 : TauCeti.OreExtension σ₁' d₁' →ₗ[k] R :=
      { toFun := fun q ↦ TauCeti.OreExtension.coeff (TauCeti.OreExtension.coeff q 2) 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hP2_C_mul_X : ∀ f, P2 (TauCeti.OreExtension.C f * TauCeti.OreExtension.X) = 0 := fun f ↦ by
      rw [hCX]; simp [P2]
    have hP2_C : ∀ f, P2 (TauCeti.OreExtension.C f) = 0 := fun f ↦ by
      rw [← TauCeti.OreExtension.monomial_zero_left]; simp [P2]
    have hy1y2 : P2 (e.symm (y₁ * y₂)) = 0 := by
      rw [map_mul, hy1', hy2', TauCeti.OreExtension.X_mul_C, map_add, hP2_C_mul_X, hP2_C, add_zero]
    have hy2y1 : P2 (e.symm (y₂ * y₁)) = 0 := by rw [map_mul, hy2', hy1', hP2_C_mul_X]
    have hy1sq : P2 (e.symm (y₁ ^ 2)) = 1 := by
      rw [map_pow, hy1', TauCeti.OreExtension.X_pow_eq_monomial]
      change TauCeti.OreExtension.coeff (TauCeti.OreExtension.coeff
        (TauCeti.OreExtension.monomial 2 1) 2) 0 = 1
      rw [TauCeti.OreExtension.coeff_monomial, ite_eq_left rfl, ← TauCeti.OreExtension.C_one,
        coeff_C_zero]
    have hlin : ∀ r : R, P2 (e.symm ((r : B) * y₁)) = 0 ∧ P2 (e.symm ((r : B) * y₂)) = 0 ∧
        P2 (e.symm (r : B)) = 0 := fun r ↦
      ⟨by rw [map_mul, hR', hy1', hP2_C_mul_X],
        by rw [map_mul, hR', hy2', ← TauCeti.OreExtension.C_mul, hP2_C],
        by rw [hR', hP2_C]⟩
    have hp11_zero : p₁₁ = 0 := by
      have hrel := congrArg (fun b ↦ P2 (e.symm b)) hR.2.1
      simp only [map_add, map_smul, hy2y1, hy1y2, hy1sq, (hlin τ₁).1, (hlin τ₂).2.1,
        (hlin τ₀).2.2, smul_zero, add_zero, zero_add] at hrel
      by_contra hne
      exact one_ne_zero ((smul_eq_zero.mp hrel.symm).resolve_left hne)
    have hp12_ne : p₁₂ ≠ 0 := by
      intro hp12_zero
      let P11 : TauCeti.OreExtension σ₁' d₁' →ₗ[k] R :=
        { toFun := fun q ↦ TauCeti.OreExtension.coeff (TauCeti.OreExtension.coeff q 1) 1
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      have hrel := congrArg (fun b ↦ P11 (e.symm b)) hR.2.1
      rw [hp12_zero, hp11_zero] at hrel
      simp only [zero_smul, zero_add, map_add] at hrel
      have hlhs : P11 (e.symm (y₂ * y₁)) = 1 := by
        rw [map_mul, hy2', hy1', hCX]; simp [P11, TauCeti.OreExtension.X_eq_monomial]
      have hr1 : P11 (e.symm ((τ₁ : B) * y₁)) = 0 := by
        rw [map_mul, hR', hy1', hCX]
        change TauCeti.OreExtension.coeff (TauCeti.OreExtension.coeff
          (TauCeti.OreExtension.monomial 1 (TauCeti.OreExtension.C τ₁)) 1) 1 = 0
        rw [TauCeti.OreExtension.coeff_monomial, ite_eq_left rfl, coeff_C_succ τ₁ 0]
      have hr2 : P11 (e.symm ((τ₂ : B) * y₂)) = 0 := by
        rw [map_mul, hR', hy2', ← TauCeti.OreExtension.C_mul]
        change TauCeti.OreExtension.coeff (TauCeti.OreExtension.coeff
          (TauCeti.OreExtension.C (TauCeti.OreExtension.C τ₂ * TauCeti.OreExtension.X)) 1) 1 = 0
        rw [coeff_C_succ _ 0]; simp
      have hr0 : P11 (e.symm (τ₀ : B)) = 0 := by rw [hR']; simp [P11]
      rw [hlhs, hr1, hr2, hr0, add_zero, add_zero] at hrel
      exact one_ne_zero hrel
    exact ⟨h10, hp12_ne, hp11_zero⟩
  · rintro ⟨h10, hp₁₂, rfl⟩
    let hswap := isRightDoubleExtension_swap_of_p11_eq_zero h hp₁₂
    rw [isIteratedOreOrder21_def, isIteratedOreOrder12_iff hswap]
    intro r; rw [sigmaAlgHom_swap_of_p11_eq_zero h hp₁₂ r]; exact h10 r

/-- **Carvalho–Lopes–Matczuk Iterated-Ore Criterion, Order `(y₂, y₁)`, Part (b)**
(Carvalho–Lopes–Matczuk 2011, Theorem 2.4): under `σ₂₁ = 0`, `p₁₂ ≠ 0`, and `p₁₁ = 0`, a right
double extension is a two-sided double extension if and only if both `σ₁₁` and `σ₂₂` are
bijective. -/
theorem isDoubleExtension_iff_of_sigmaAlgHom_one_zero
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂)
    (h10 : ∀ r : R, sigmaAlgHom h r 1 0 = 0) (hp₁₂ : p₁₂ ≠ 0) :
    IsDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂ ↔
      Function.Bijective (fun r : R ↦ sigmaAlgHom h r 0 0) ∧
        Function.Bijective (fun r : R ↦ sigmaAlgHom h r 1 1) := by
  let hswap := isRightDoubleExtension_swap_of_p11_eq_zero h hp₁₂
  have hswap01 : ∀ r : R, sigmaAlgHom hswap r 0 1 = 0 := fun r ↦ by
    rw [sigmaAlgHom_swap_of_p11_eq_zero h hp₁₂ r]; exact h10 r
  have hiff_swap : IsDoubleExtension R y₁ y₂ p₁₂ 0 τ₀ τ₁ τ₂ ↔
      IsDoubleExtension R y₂ y₁ p₁₂⁻¹ 0 (-(p₁₂⁻¹ • τ₀)) (-(p₁₂⁻¹ • τ₂)) (-(p₁₂⁻¹ • τ₁)) := by
    refine ⟨isDoubleExtension_swap_of_p11_eq_zero, fun hDs ↦ ?_⟩
    have hD2 := isDoubleExtension_swap_of_p11_eq_zero hDs
    rw [inv_inv] at hD2; simpa [smul_inv_smul₀ hp₁₂] using hD2
  rw [hiff_swap, isDoubleExtension_iff_of_sigmaAlgHom_zero_one hswap hswap01]
  have hdiag : (∀ r : R, sigmaAlgHom hswap r 0 0 = sigmaAlgHom h r 1 1) ∧
      (∀ r : R, sigmaAlgHom hswap r 1 1 = sigmaAlgHom h r 0 0) :=
    ⟨fun r ↦ by rw [sigmaAlgHom_swap_of_p11_eq_zero h hp₁₂ r]; rfl,
      fun r ↦ by rw [sigmaAlgHom_swap_of_p11_eq_zero h hp₁₂ r]; rfl⟩
  simp only [funext hdiag.1, funext hdiag.2]
  exact ⟨fun ⟨_, h11, h00⟩ ↦ ⟨h00, h11⟩, fun ⟨h00, h11⟩ ↦ ⟨inv_ne_zero hp₁₂, h11, h00⟩⟩

end Order21

end IteratedOre

/-! ### 2. Quadratic plane algebras `k_Q[x₁, x₂]` and quantum plane bridge -/

section PlaneAlgebra

variable {k : Type*} [CommRing k]

/-- Defining tensor relation `e₂ ⊗ e₁ - q₁₂ • (e₁ ⊗ e₂) - q₁₁ • (e₁ ⊗ e₁)` of `k_Q[x₁, x₂]`. -/
def planeRelElem (q₁₂ q₁₁ : k) : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  Pi.single 1 (1 : k) ⊗ₜ[k] Pi.single 0 (1 : k) -
    q₁₂ • (Pi.single 0 (1 : k) ⊗ₜ[k] Pi.single 1 (1 : k)) -
    q₁₁ • (Pi.single 0 (1 : k) ⊗ₜ[k] Pi.single 0 (1 : k))

/-- Relation submodule `k · planeRelElem q₁₂ q₁₁ ≤ (Fin 2 → k) ⊗[k] (Fin 2 → k)`. -/
def planeRelSubmodule (q₁₂ q₁₁ : k) : Submodule k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  Submodule.span k {planeRelElem q₁₂ q₁₁}

/-- The quadratic plane algebra `k_Q[x₁, x₂] = T_k(k²) / (x₂ x₁ - q₁₂ x₁ x₂ - q₁₁ x₁²)`. -/
abbrev PlaneAlgebra (q₁₂ q₁₁ : k) : Type _ :=
  GradedAlgebra.QuadraticQuotient (planeRelSubmodule q₁₂ q₁₁)

/-- Canonical `ℤ`-graded homogeneous pieces of `PlaneAlgebra q₁₂ q₁₁`. -/
abbrev planePiece (q₁₂ q₁₁ : k) : ℤ → Submodule k (PlaneAlgebra q₁₂ q₁₁) :=
  GradedAlgebra.quadraticQuotientPiece (planeRelSubmodule q₁₂ q₁₁)

namespace PlaneAlgebra

/-- First degree-`1` generator `x₁` of `PlaneAlgebra q₁₂ q₁₁`. -/
def x₁ (q₁₂ q₁₁ : k) : PlaneAlgebra q₁₂ q₁₁ :=
  GradedAlgebra.QuadraticQuotient.ι (planeRelSubmodule q₁₂ q₁₁) (Pi.single 0 1)

/-- Second degree-`1` generator `x₂` of `PlaneAlgebra q₁₂ q₁₁`. -/
def x₂ (q₁₂ q₁₁ : k) : PlaneAlgebra q₁₂ q₁₁ :=
  GradedAlgebra.QuadraticQuotient.ι (planeRelSubmodule q₁₂ q₁₁) (Pi.single 1 1)

/-- Degree-`1` membership of `x₁`. -/
theorem x₁_mem_piece_one (q₁₂ q₁₁ : k) : x₁ q₁₂ q₁₁ ∈ planePiece q₁₂ q₁₁ 1 :=
  GradedAlgebra.QuadraticQuotient.ι_mem_piece_one _ _

/-- Degree-`1` membership of `x₂`. -/
theorem x₂_mem_piece_one (q₁₂ q₁₁ : k) : x₂ q₁₂ q₁₁ ∈ planePiece q₁₂ q₁₁ 1 :=
  GradedAlgebra.QuadraticQuotient.ι_mem_piece_one _ _

/-- Defining quadratic commutation relation `x₂ * x₁ = q₁₂ • (x₁ * x₂) + q₁₁ • x₁ ^ 2`. -/
theorem x₂_mul_x₁ (q₁₂ q₁₁ : k) :
    x₂ q₁₂ q₁₁ * x₁ q₁₂ q₁₁ = q₁₂ • (x₁ q₁₂ q₁₁ * x₂ q₁₂ q₁₁) + q₁₁ • x₁ q₁₂ q₁₁ ^ 2 := by
  have h0 := GradedAlgebra.QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero
    (R := planeRelSubmodule q₁₂ q₁₁) (Submodule.subset_span rfl)
  simp only [planeRelElem, map_sub, map_smul, GradedAlgebra.tensorSquareToTensorAlgebra_tmul,
    map_mul, GradedAlgebra.QuadraticQuotient.mkAlgHom_ι] at h0
  change x₂ q₁₂ q₁₁ * x₁ q₁₂ q₁₁ - q₁₂ • (x₁ q₁₂ q₁₁ * x₂ q₁₂ q₁₁) -
    q₁₁ • (x₁ q₁₂ q₁₁ * x₁ q₁₂ q₁₁) = 0 at h0
  have h1 := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h0)
  rw [sq, add_comm]
  exact h1

/-- Universal `k`-algebra homomorphism out of `PlaneAlgebra q₁₂ q₁₁`. -/
def lift {q₁₂ q₁₁ : k} {A : Type*} [Ring A] [Algebra k A] (a₁ a₂ : A)
    (ha : a₂ * a₁ = q₁₂ • (a₁ * a₂) + q₁₁ • a₁ ^ 2) : PlaneAlgebra q₁₂ q₁₁ →ₐ[k] A :=
  GradedAlgebra.QuadraticQuotient.liftAlgHom (planeRelSubmodule q₁₂ q₁₁)
    ((LinearMap.proj (0 : Fin 2)).smulRight a₁ + (LinearMap.proj (1 : Fin 2)).smulRight a₂)
    fun r hr ↦ by
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ hx ↦ by simp [hx]) hr
      rcases Set.mem_singleton_iff.mp hx with rfl
      simp only [planeRelElem, map_sub, map_smul, GradedAlgebra.tensorSquareToTensorAlgebra_tmul,
        map_mul, TensorAlgebra.lift_ι_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_smul, zero_smul, add_zero, zero_add]
      rw [ha, ← sq]; abel

@[simp] theorem lift_x₁ {q₁₂ q₁₁ : k} {A : Type*} [Ring A] [Algebra k A] (a₁ a₂ : A)
    (ha : a₂ * a₁ = q₁₂ • (a₁ * a₂) + q₁₁ • a₁ ^ 2) :
    lift a₁ a₂ ha (x₁ q₁₂ q₁₁) = a₁ := by
  simp [lift, x₁]

@[simp] theorem lift_x₂ {q₁₂ q₁₁ : k} {A : Type*} [Ring A] [Algebra k A] (a₁ a₂ : A)
    (ha : a₂ * a₁ = q₁₂ • (a₁ * a₂) + q₁₁ • a₁ ^ 2) :
    lift a₁ a₂ ha (x₂ q₁₂ q₁₁) = a₂ := by
  simp [lift, x₂]

/-- Two `k`-algebra homomorphisms out of `PlaneAlgebra q₁₂ q₁₁` agree iff they agree on `x₁, x₂`. -/
@[ext] theorem algHom_ext {q₁₂ q₁₁ : k} {A : Type*} [Ring A] [Algebra k A]
    {f g : PlaneAlgebra q₁₂ q₁₁ →ₐ[k] A}
    (h₁ : f (x₁ q₁₂ q₁₁) = g (x₁ q₁₂ q₁₁)) (h₂ : f (x₂ q₁₂ q₁₁) = g (x₂ q₁₂ q₁₁)) : f = g := by
  refine GradedAlgebra.QuadraticQuotient.algHom_ext fun v ↦ ?_
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
  calc f (GradedAlgebra.QuadraticQuotient.ι (planeRelSubmodule q₁₂ q₁₁) v)
      = v 0 • f (x₁ q₁₂ q₁₁) + v 1 • f (x₂ q₁₂ q₁₁) := by
          conv_lhs => rw [hv]
          simp [x₁, x₂]
    _ = v 0 • g (x₁ q₁₂ q₁₁) + v 1 • g (x₂ q₁₂ q₁₁) := by rw [h₁, h₂]
    _ = g (GradedAlgebra.QuadraticQuotient.ι (planeRelSubmodule q₁₂ q₁₁) v) := by
          conv_rhs => rw [hv]
          simp [x₁, x₂]

/-- Canonical `k`-algebra isomorphism `TauCeti.QuantumPlane q₁₂ ≃ₐ[k] PlaneAlgebra q₁₂ 0` sending
`x ↦ x₂` and `y ↦ x₁`. -/
def quantumPlaneEquiv (q₁₂ : k) : TauCeti.QuantumPlane q₁₂ ≃ₐ[k] PlaneAlgebra q₁₂ 0 :=
  AlgEquiv.ofAlgHom
    (TauCeti.QuantumPlane.lift (x₂ q₁₂ 0) (x₁ q₁₂ 0) (by simpa using x₂_mul_x₁ q₁₂ 0))
    (lift (TauCeti.QuantumPlane.y q₁₂) (TauCeti.QuantumPlane.x q₁₂)
      (by simpa using TauCeti.QuantumPlane.x_mul_y q₁₂))
    (algHom_ext (by simp) (by simp))
    (TauCeti.QuantumPlane.algHom_ext (by simp) (by simp))

@[simp] theorem quantumPlaneEquiv_x (q₁₂ : k) :
    quantumPlaneEquiv q₁₂ (TauCeti.QuantumPlane.x q₁₂) = x₂ q₁₂ 0 := by
  simp [quantumPlaneEquiv]

@[simp] theorem quantumPlaneEquiv_y (q₁₂ : k) :
    quantumPlaneEquiv q₁₂ (TauCeti.QuantumPlane.y q₁₂) = x₁ q₁₂ 0 := by
  simp [quantumPlaneEquiv]

/-- Ordered monomial `k`-basis `{x₁ ^ i * x₂ ^ j}` of `PlaneAlgebra q₁₂ 0`. -/
def quantumBasis (q₁₂ : k) : Module.Basis (ℕ × ℕ) k (PlaneAlgebra q₁₂ 0) :=
  (TauCeti.QuantumPlane.basis q₁₂).map (quantumPlaneEquiv q₁₂).toLinearEquiv

@[simp] theorem quantumBasis_apply (q₁₂ : k) (i j : ℕ) :
    quantumBasis q₁₂ (i, j) = x₁ q₁₂ 0 ^ i * x₂ q₁₂ 0 ^ j := by
  simp [quantumBasis, TauCeti.QuantumPlane.basis_apply]

/-- Over any nontrivial commutative ring `k`, `PlaneAlgebra 0 0` has nonzero zero divisors
`x₂ * x₁ = 0`, hence is not a domain. -/
theorem not_isDomain_zero_zero [Nontrivial k] : ¬ IsDomain (PlaneAlgebra (0 : k) 0) := by
  intro hdom
  have hx1 : x₁ (0 : k) 0 ≠ 0 := by
    have hb : quantumBasis (0 : k) (1, 0) = x₁ (0 : k) 0 := by simp
    rw [← hb]; exact (quantumBasis (0 : k)).ne_zero (1, 0)
  have hx2 : x₂ (0 : k) 0 ≠ 0 := by
    have hb : quantumBasis (0 : k) (0, 1) = x₂ (0 : k) 0 := by simp
    rw [← hb]; exact (quantumBasis (0 : k)).ne_zero (0, 1)
  have hprod : x₂ (0 : k) 0 * x₁ (0 : k) 0 = 0 := by simpa using x₂_mul_x₁ (0 : k) 0
  exact (mul_eq_zero.mp hprod).elim hx2 hx1

private theorem coeff_quantumPlane_twist (q₁₂ : k) (p : Polynomial k) (n : ℕ) :
    (TauCeti.QuantumPlane.twist q₁₂ p).coeff n = q₁₂ ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      ← Polynomial.algebraMap_eq, AlgHom.commutes (TauCeti.QuantumPlane.twist q₁₂) a,
      Polynomial.algebraMap_eq,
      TauCeti.QuantumPlane.twist_X, smul_pow,
      Algebra.smul_def, ← mul_assoc, mul_comm (Polynomial.C a), mul_assoc,
      Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_eq_algebraMap,
      Polynomial.C_mul_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with hmn
    · subst hmn; ring
    · simp

/-- Over an integral domain `k`, `PlaneAlgebra q₁₂ 0` is a domain whenever `q₁₂ ≠ 0`. -/
theorem isDomain_of_ne_zero [IsDomain k] {q₁₂ : k} (hq : q₁₂ ≠ 0) :
    IsDomain (PlaneAlgebra q₁₂ 0) := by
  have hinj : Function.Injective (TauCeti.QuantumPlane.twist q₁₂) := by
    rw [injective_iff_map_eq_zero]; intro p hp
    ext n
    have hc := congrArg (fun f : Polynomial k ↦ f.coeff n) hp
    rw [coeff_quantumPlane_twist, Polynomial.coeff_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero n hq)
  have : IsDomain (TauCeti.QuantumPlane q₁₂) := TauCeti.OreExtension.isDomain hinj
  exact (quantumPlaneEquiv q₁₂).symm.toRingEquiv.isDomain

end PlaneAlgebra

end PlaneAlgebra

end PaperLib.DoubleOreExtension
