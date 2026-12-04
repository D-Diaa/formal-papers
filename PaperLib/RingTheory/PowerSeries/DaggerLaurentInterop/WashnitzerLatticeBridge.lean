/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Dagger.WashnitzerAlgebra
public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Level.Basis

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.RingTheory.Huber.WeightedEval.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Convergence
import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Bridge Between Monsky–Washnitzer Algebras, Laurent Lattices, and Ramified Levels

This module establishes the interoperability bridge connecting Monsky–Washnitzer overconvergent
power series algebras, the filtration of formal Laurent series by valuation lattices, and finite
ramified extensions of formal Laurent series.

## Main definitions and results

* `RingTheory.DaggerKaehlerInterop.washnitzerOverconvergentEvalHom`: evaluation of overconvergent
  power series in `k` variables at points of norm at most `1` in a complete ultrametric normed
  commutative ring, together with its `R`-algebra variant `washnitzerOverconvergentEvalAlgHom`,
  Gauss-norm contractivity, unit preservation, variable-renaming functoriality, radius-restriction
  compatibility, and uniqueness via polynomial density in the unit-radius Tate algebra.
* `RingTheory.DaggerKaehlerInterop.laurentLattice_filtration_quotientFinrank`: the `K`-dimension
  `(b - a).toNat` of the finite-jet quotient `U_a / (U_a ∩ U_b)` of Laurent-series lattices,
  together with the free-module dimension formula, exhaustive and separated filtration properties,
  strict antitonicity, multiplicativity, valuation-ball characterization, shift equivalences,
  short exact sequences for `a ≤ b ≤ c`, and clopen neighborhood-basis topology.
* `RingTheory.DaggerKaehlerInterop.laurentLevel_frobeniusShift_compat`: compatibility of the
  level-`d` ramified extension `t ↦ t^{1/d}` with the lattice filtration (`U_a` maps into
  `U_{d a}`), the tower transition homomorphisms `laurentLevelTransitionHom`, Puiseux
  compatibility, composition functoriality, finite-field Frobenius identity, induced injective maps
  on lattice quotients, and the univariate Monsky–Washnitzer embedding into `U_0` and its level-`d`
  images.
* Explicit non-vacuity witnesses over `ℚ_[2]` and `ℚ` under standard Lean axioms.
-/

public section

namespace RingTheory.DaggerKaehlerInterop

open Filter HahnSeries LaurentSeries Topology
open scoped LaurentSeries PowerSeries

section WashnitzerEvaluation

private theorem washnitzer_toTate_renameEquiv {σ τ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (e : σ ≃ τ) (f : TauCeti.Dagger.washnitzerAlgebra σ R) :
    TauCeti.Dagger.washnitzerAlgebra.toTate τ R
        (TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e f) =
      MvPowerSeries.IsRestricted.renameAlgEquiv e (fun _ : τ ↦ (1 : ℝ))
        (TauCeti.Dagger.washnitzerAlgebra.toTate σ R f) :=
  Subtype.ext (by simp)

private theorem washnitzer_toTate_ofMvPolynomial {σ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (p : MvPolynomial σ R) :
    TauCeti.Dagger.washnitzerAlgebra.toTate σ R
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial σ R p) =
      ⟨(p : MvPowerSeries σ R), p.isRestricted _⟩ :=
  Subtype.ext (by simp)

/-- Overconvergent evaluation ring homomorphism `R⟨X₁, ..., Xₖ⟩† →+* S` at arguments `aᵢ ∈ S`
satisfying `‖aᵢ‖ ≤ 1`, extending a norm-nonincreasing ring homomorphism `φ : R →+* S` into a
complete ultrametric normed commutative ring `S`. -/
noncomputable def washnitzerOverconvergentEvalHom
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1) :
    TauCeti.Dagger.washnitzerAlgebra (Fin k) R →+* S :=
  (MvPowerSeries.restrictedEval₂ φ a hφ ha).comp
    (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R).toRingHom

private theorem washnitzer_overconvergent_evalHom_eq
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    washnitzerOverconvergentEvalHom φ hφ a ha f =
      MvPowerSeries.restrictedEval₂ φ a hφ ha
        (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f) :=
  rfl

section EvalHomAPI

variable {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)

/-- Overconvergent evaluation extends `φ` on constants. -/
@[simp]
theorem washnitzer_overconvergent_evalHom_algebraMap (r : R) :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (algebraMap R (TauCeti.Dagger.washnitzerAlgebra (Fin k) R) r) =
      φ r := by
  rw [washnitzer_overconvergent_evalHom_eq, AlgHom.commutes]
  exact MvPowerSeries.restrictedEval₂_algebraMap φ a hφ ha r

/-- Overconvergent evaluation sends the coordinate variable `Xᵢ` to `aᵢ`. -/
@[simp]
theorem washnitzer_overconvergent_evalHom_X (i : Fin k) :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.X (Fin k) R i) =
      a i := by
  rw [washnitzer_overconvergent_evalHom_eq, TauCeti.Dagger.washnitzerAlgebra.toTate_X]
  exact MvPowerSeries.restrictedEval₂_X φ a hφ ha i

/-- Overconvergent evaluation agrees with polynomial evaluation `MvPolynomial.eval₂` on
polynomials. -/
@[simp]
theorem washnitzer_overconvergent_evalHom_ofMvPolynomial (p : MvPolynomial (Fin k) R) :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p) =
      MvPolynomial.eval₂ φ a p := by
  rw [washnitzer_overconvergent_evalHom_eq, washnitzer_toTate_ofMvPolynomial]
  exact MvPowerSeries.restrictedEval₂_polynomial φ a hφ ha p

/-- The overconvergent evaluation `f(a)` is the sum of the monomial values `φ(fₜ) aᵗ`. -/
theorem washnitzer_hasSum_overconvergent_evalHom
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    HasSum
      (fun t : Fin k →₀ ℕ ↦
        φ (MvPowerSeries.coeff t (f : MvPowerSeries (Fin k) R)) * ∏ i, a i ^ t i)
      (washnitzerOverconvergentEvalHom φ hφ a ha f) := by
  have hs := MvPowerSeries.hasSum_restrictedEval₂ φ a hφ ha
    (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f)
  have hcoe : ((TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f :
      MvPowerSeries (Fin k) R)) = f := TauCeti.Dagger.washnitzerAlgebra.coe_toTate f
  have hterm : TauCeti.Huber.weightedEvalTerm φ a (f : MvPowerSeries (Fin k) R) =
      fun t : Fin k →₀ ℕ ↦
        φ (MvPowerSeries.coeff t (f : MvPowerSeries (Fin k) R)) * ∏ i, a i ^ t i :=
    funext fun t ↦ TauCeti.Huber.weightedEvalTerm_def φ a (f : MvPowerSeries (Fin k) R) t
  rw [hcoe, hterm] at hs
  exact hs

/-- Overconvergent evaluation is contractive for the unit-radius Gauss norm. -/
theorem washnitzer_norm_overconvergent_evalHom_le
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    ‖washnitzerOverconvergentEvalHom φ hφ a ha f‖ ≤
      ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f‖ :=
  MvPowerSeries.norm_restrictedEval₂_le φ a hφ ha
    (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f)

/-- Overconvergent evaluation preserves units. -/
theorem washnitzer_isUnit_overconvergent_evalHom
    {f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R} (hf : IsUnit f) :
    IsUnit (washnitzerOverconvergentEvalHom φ hφ a ha f) :=
  hf.map (washnitzerOverconvergentEvalHom φ hφ a ha)

/-- Universal characterization of overconvergent evaluation: `washnitzerOverconvergentEvalHom`
extends `φ` on constants, maps `X i` to `a i`, agrees with `MvPolynomial.eval₂ φ a` on
polynomials, and is contractive for the unit-radius Gauss norm. -/
theorem washnitzer_overconvergent_evalHom :
    (∀ r : R, washnitzerOverconvergentEvalHom φ hφ a ha (algebraMap R _ r) = φ r) ∧
      (∀ i : Fin k, washnitzerOverconvergentEvalHom φ hφ a ha
          (TauCeti.Dagger.washnitzerAlgebra.X (Fin k) R i) = a i) ∧
      (∀ p : MvPolynomial (Fin k) R, washnitzerOverconvergentEvalHom φ hφ a ha
          (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p) =
        MvPolynomial.eval₂ φ a p) ∧
      (∀ f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R,
        ‖washnitzerOverconvergentEvalHom φ hφ a ha f‖ ≤
          ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f‖) :=
  ⟨washnitzer_overconvergent_evalHom_algebraMap φ hφ a ha,
    washnitzer_overconvergent_evalHom_X φ hφ a ha,
    washnitzer_overconvergent_evalHom_ofMvPolynomial φ hφ a ha,
    washnitzer_norm_overconvergent_evalHom_le φ hφ a ha⟩

end EvalHomAPI

/-- Renaming variables along the identity equivalence is the identity algebra equivalence. -/
theorem washnitzer_renameEquiv_refl (σ R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv (R := R) (Equiv.refl σ) = AlgEquiv.refl :=
  AlgEquiv.ext fun _ ↦ Subtype.ext (by simp)

/-- Renaming variables along `e₁` and then `e₂` agrees with renaming along `e₁.trans e₂`. -/
theorem washnitzer_renameEquiv_trans {σ τ υ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (e₁ : σ ≃ τ) (e₂ : τ ≃ υ) :
    (TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv (R := R) e₁).trans
        (TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e₂) =
      TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv (e₁.trans e₂) :=
  AlgEquiv.ext fun _ ↦ Subtype.ext (by simp [TauCeti.Dagger.washnitzerAlgebra.coe_renameAlgEquiv])

/-- The inverse of renaming variables along `e` is renaming along `e.symm`. -/
theorem washnitzer_renameEquiv_symm {σ τ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (e : σ ≃ τ) :
    (TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv (R := R) e).symm =
      TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e.symm :=
  AlgEquiv.ext fun _ ↦ by
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [← MvPowerSeries.renameEquiv_symm])

/-- Renaming variables sends `X i` to `X (e i)`. -/
theorem washnitzer_renameEquiv_X {σ τ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (e : σ ≃ τ) (i : σ) :
    TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e
        (TauCeti.Dagger.washnitzerAlgebra.X σ R i) =
      TauCeti.Dagger.washnitzerAlgebra.X τ R (e i) :=
  Subtype.ext (by simp [MvPowerSeries.rename_X])

/-- Renaming variables commutes with the inclusion of multivariate polynomials. -/
theorem washnitzer_renameEquiv_ofMvPolynomial {σ τ R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (e : σ ≃ τ) (p : MvPolynomial σ R) :
    TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial σ R p) =
      TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial τ R (MvPolynomial.rename e p) :=
  TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv_ofMvPolynomial e p

/-- Overconvergent evaluation is functorial under variable renaming. -/
theorem washnitzer_overconvergent_evalHom_renameEquiv
    {k m : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (e : Fin k ≃ Fin m)
    (a : Fin m → S) (ha : ∀ j, ‖a j‖ ≤ 1)
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.renameAlgEquiv e f) =
      washnitzerOverconvergentEvalHom φ hφ (a ∘ e) (fun i ↦ ha (e i)) f := by
  rw [washnitzer_overconvergent_evalHom_eq, washnitzer_toTate_renameEquiv]
  let rMap : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ)) ≃ₐ[R]
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin m ↦ (1 : ℝ)) :=
    MvPowerSeries.IsRestricted.renameAlgEquiv e (fun _ : Fin m ↦ (1 : ℝ))
  let ψ : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ)) →+* S :=
    (MvPowerSeries.restrictedEval₂ φ a hφ ha).comp rMap.toRingHom
  have hrIsom : Isometry rMap :=
    AddMonoidHomClass.isometry_of_norm rMap.toAddMonoidHom fun g ↦
      MvPowerSeries.IsRestricted.norm_renameAlgEquiv e (fun _ : Fin m ↦ (1 : ℝ)) g
  have hψ : Continuous ψ :=
    (MvPowerSeries.continuous_restrictedEval₂ φ a hφ ha).comp hrIsom.continuous
  have hC : ∀ r, ψ (algebraMap R
      (MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ))) r) = φ r := by
    intro r
    change MvPowerSeries.restrictedEval₂ φ a hφ ha (rMap (algebraMap R _ r)) = φ r
    rw [AlgEquiv.commutes]
    exact MvPowerSeries.restrictedEval₂_algebraMap φ a hφ ha r
  have hX : ∀ i, ψ ⟨MvPowerSeries.X i,
      MvPowerSeries.isRestricted_monomial _ (Finsupp.single i 1) 1⟩ = a (e i) := by
    intro i
    have hxi : rMap ⟨MvPowerSeries.X i,
        MvPowerSeries.isRestricted_monomial (fun _ : Fin k ↦ (1 : ℝ))
          (Finsupp.single i 1) 1⟩ =
        ⟨MvPowerSeries.X (e i),
          MvPowerSeries.isRestricted_monomial (fun _ : Fin m ↦ (1 : ℝ))
            (Finsupp.single (e i) 1) 1⟩ :=
      MvPowerSeries.IsRestricted.renameAlgEquiv_X e (fun _ : Fin m ↦ (1 : ℝ)) i
    change MvPowerSeries.restrictedEval₂ φ a hφ ha (rMap _) = a (e i)
    rw [hxi]
    exact MvPowerSeries.restrictedEval₂_X φ a hφ ha (e i)
  exact DFunLike.congr_fun
    (MvPowerSeries.eq_restrictedEval₂ φ (a ∘ e) hφ (fun i ↦ ha (e i)) ψ hψ hC hX)
    (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f)

/-- Mapping `ofRestricted` into the unit-radius Tate algebra coincides with radius restriction. -/
theorem washnitzer_toTate_ofRestricted
    {k : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {c : Fin k → ℝ} {ρ : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R
        (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc f) =
      TauCeti.MvPowerSeries.restrictedRadiusHom
        (fun _ ↦ zero_le_one) (fun i ↦ hρ.le.trans (hc i)) f :=
  Subtype.ext (by simp)

/-- Overconvergent evaluation on series restricted at polyradii `c ≥ ρ > 1` is contractive for
the `c`-Gauss norm. -/
theorem washnitzer_norm_overconvergent_evalHom_ofRestricted_le
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    {c : Fin k → ℝ} [∀ i, Fact (0 < c i)] {ρ : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    ‖washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc f)‖ ≤ ‖f‖ := by
  refine (washnitzer_norm_overconvergent_evalHom_le φ hφ a ha _).trans ?_
  rw [washnitzer_toTate_ofRestricted]
  exact TauCeti.MvPowerSeries.norm_restrictedRadiusHom_le
    (fun _ ↦ zero_le_one) (fun i ↦ hρ.le.trans (hc i)) f

/-- `ofRestricted` commutes with radius restriction between nested polyradii above `1`. -/
theorem washnitzer_ofRestricted_restrictedRadiusHom
    {k : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {c c' : Fin k → ℝ} {ρ ρ' : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (hρ' : 1 < ρ') (hc' : ∀ i, ρ' ≤ c' i) (hc0 : ∀ i, 0 ≤ c i) (hcc' : c ≤ c')
    (f : MvPowerSeries.IsRestricted.subring (R := R) c') :
    TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc
        (TauCeti.MvPowerSeries.restrictedRadiusHom hc0 hcc' f) =
      TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ' hc' f := by
  apply Subtype.ext
  rw [TauCeti.Dagger.washnitzerAlgebra.coe_ofRestricted,
    TauCeti.MvPowerSeries.coe_restrictedRadiusHom,
    TauCeti.Dagger.washnitzerAlgebra.coe_ofRestricted]

/-- Overconvergent evaluation composed with `ofRestricted` commutes with radius restriction between
nested polyradii above `1`. -/
theorem washnitzer_overconvergent_evalHom_ofRestricted_restrictedRadiusHom
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    {c c' : Fin k → ℝ} {ρ ρ' : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (hρ' : 1 < ρ') (hc' : ∀ i, ρ' ≤ c' i) (hc0 : ∀ i, 0 ≤ c i) (hcc' : c ≤ c')
    (f : MvPowerSeries.IsRestricted.subring (R := R) c') :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc
          (TauCeti.MvPowerSeries.restrictedRadiusHom hc0 hcc' f)) =
      washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ' hc' f) := by
  rw [washnitzer_ofRestricted_restrictedRadiusHom hρ hc hρ' hc' hc0 hcc' f]

/-- On `IsRestricted.subring c` (with `c ≥ ρ > 1`), overconvergent evaluation agrees with any
continuous ring homomorphism sending constants to `φ r` and variables to `a i`. -/
theorem washnitzer_overconvergent_evalHom_ofRestricted_eq_of_continuous
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    {c : Fin k → ℝ} [∀ i, Fact (0 < c i)] {ρ : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (ψ : MvPowerSeries.IsRestricted.subring (R := R) c →+* S) (hψ : Continuous ψ)
    (hC : ∀ r, ψ (algebraMap R _ r) = φ r)
    (hX : ∀ i, ψ ⟨MvPowerSeries.X i,
      MvPowerSeries.isRestricted_monomial c (Finsupp.single i 1) 1⟩ = a i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    washnitzerOverconvergentEvalHom φ hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc f) = ψ f := by
  have ha' : ∀ i, ‖a i‖ ≤ c i := fun i ↦ (ha i).trans (hρ.le.trans (hc i))
  rw [MvPowerSeries.eq_restrictedEval₂ φ a hφ ha' ψ hψ hC hX]
  have hs1 := washnitzer_hasSum_overconvergent_evalHom φ hφ a ha
    (TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc f)
  have hcoe : ((TauCeti.Dagger.washnitzerAlgebra.ofRestricted hρ hc f :
      MvPowerSeries (Fin k) R)) = f := TauCeti.Dagger.washnitzerAlgebra.coe_ofRestricted hρ hc f
  rw [hcoe] at hs1
  have hs2 := MvPowerSeries.hasSum_restrictedEval₂ φ a hφ ha' f
  have hterm : TauCeti.Huber.weightedEvalTerm φ a (f : MvPowerSeries (Fin k) R) =
      fun t : Fin k →₀ ℕ ↦
        φ (MvPowerSeries.coeff t (f : MvPowerSeries (Fin k) R)) * ∏ i, a i ^ t i :=
    funext fun t ↦ TauCeti.Huber.weightedEvalTerm_def φ a (f : MvPowerSeries (Fin k) R) t
  rw [hterm] at hs2
  exact hs1.unique hs2

/-- Over a complete ultrametric field `K`, an overconvergent series whose image in the Tate
algebra is a unit evaluates to a unit in `S`. -/
theorem washnitzer_isUnit_overconvergent_evalHom_of_isUnit_toTate
    {k : ℕ} {K S : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : K →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    {f : TauCeti.Dagger.washnitzerAlgebra (Fin k) K}
    (hf : IsUnit (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) K f)) :
    IsUnit (washnitzerOverconvergentEvalHom φ hφ a ha f) :=
  washnitzer_isUnit_overconvergent_evalHom φ hφ a ha
    ((TauCeti.Dagger.washnitzerAlgebra.isUnit_toTate_iff f).1 hf)

/-- Overconvergent evaluation `R⟨X₁, ..., Xₖ⟩† →ₐ[R] S` as an `R`-algebra homomorphism when `S`
is an `R`-algebra whose structure map is norm-nonincreasing. -/
noncomputable def washnitzerOverconvergentEvalAlgHom
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    (hφ : ∀ r : R, ‖algebraMap R S r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1) :
    TauCeti.Dagger.washnitzerAlgebra (Fin k) R →ₐ[R] S where
  __ := washnitzerOverconvergentEvalHom (algebraMap R S) hφ a ha
  commutes' r := washnitzer_overconvergent_evalHom_algebraMap (algebraMap R S) hφ a ha r

/-- The `R`-algebra evaluation homomorphism agrees with the ring evaluation homomorphism. -/
@[simp]
theorem washnitzer_overconvergent_evalAlgHom_apply
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    (hφ : ∀ r : R, ‖algebraMap R S r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    washnitzerOverconvergentEvalAlgHom hφ a ha f =
      washnitzerOverconvergentEvalHom (algebraMap R S) hφ a ha f := by
  rfl

/-- The `R`-algebra evaluation sends `Xᵢ` to `aᵢ`. -/
theorem washnitzer_overconvergent_evalAlgHom_X
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    (hφ : ∀ r : R, ‖algebraMap R S r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (i : Fin k) :
    washnitzerOverconvergentEvalAlgHom hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.X (Fin k) R i) = a i :=
  washnitzer_overconvergent_evalHom_X (algebraMap R S) hφ a ha i

/-- The `R`-algebra evaluation agrees with `MvPolynomial.aeval` on polynomials. -/
theorem washnitzer_overconvergent_evalAlgHom_ofMvPolynomial
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    (hφ : ∀ r : R, ‖algebraMap R S r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin k) R) :
    washnitzerOverconvergentEvalAlgHom hφ a ha
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p) =
      MvPolynomial.aeval a p :=
  washnitzer_overconvergent_evalHom_ofMvPolynomial (algebraMap R S) hφ a ha p

/-- The `R`-algebra evaluation is contractive for the unit-radius Gauss norm. -/
theorem washnitzer_norm_overconvergent_evalAlgHom_le
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    (hφ : ∀ r : R, ‖algebraMap R S r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (f : TauCeti.Dagger.washnitzerAlgebra (Fin k) R) :
    ‖washnitzerOverconvergentEvalAlgHom hφ a ha f‖ ≤
      ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f‖ :=
  washnitzer_norm_overconvergent_evalHom_le (algebraMap R S) hφ a ha f

/-- Polynomials have dense image in the unit-radius Tate algebra `R{X/1}` via `toTate`. -/
theorem washnitzer_toTate_comp_ofMvPolynomial_denseRange
    (σ R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    DenseRange
      ((TauCeti.Dagger.washnitzerAlgebra.toTate σ R).comp
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial σ R)) := by
  refine (MvPowerSeries.dense_closure_monomial (σ := σ) (R := R)
    (c := fun _ : σ ↦ (1 : ℝ)) (s := Set.univ) dense_univ).mono ?_
  refine (AddSubgroup.closure_le
    ((TauCeti.Dagger.washnitzerAlgebra.toTate σ R).comp
      (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial σ R)).range.toSubring.toAddSubgroup).mpr ?_
  rintro _ ⟨⟨t, r⟩, -, rfl⟩
  exact ⟨MvPolynomial.monomial t r, Subtype.ext (by simp)⟩

/-- Univariate polynomials have dense image in the univariate unit-radius Tate algebra via
`toTate`. -/
theorem washnitzer_ofPolynomial_denseRange_toTate
    (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    DenseRange
      ((TauCeti.Dagger.washnitzerAlgebra.toTate Unit R).comp
        (TauCeti.Dagger.washnitzerAlgebra.ofPolynomial R)) := by
  refine (MvPowerSeries.dense_closure_monomial (σ := Unit) (R := R)
    (c := fun _ : Unit ↦ (1 : ℝ)) (s := Set.univ) dense_univ).mono ?_
  refine (AddSubgroup.closure_le
    ((TauCeti.Dagger.washnitzerAlgebra.toTate Unit R).comp
      (TauCeti.Dagger.washnitzerAlgebra.ofPolynomial R)).range.toSubring.toAddSubgroup).mpr ?_
  rintro _ ⟨⟨t, r⟩, -, rfl⟩
  refine ⟨Polynomial.monomial (t ()) r, Subtype.ext ?_⟩
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
  rw [TauCeti.Dagger.washnitzerAlgebra.coe_toTate,
    TauCeti.Dagger.washnitzerAlgebra.coe_ofPolynomial, Polynomial.coe_monomial]
  have ht : Finsupp.single () (t ()) = t := (Finsupp.unique_single t).symm
  conv_rhs => rw [← ht]
  rfl

/-- Two continuous ring homomorphisms out of the unit-radius Tate algebra that agree on all
polynomials are equal. -/
theorem washnitzer_tate_ringHom_ext_of_continuous
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [TopologicalSpace S] [Semiring S] [T2Space S]
    {ψ₁ ψ₂ : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ)) →+* S}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    (hp : ∀ p : MvPolynomial (Fin k) R,
      ψ₁ (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p)) =
      ψ₂ (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R
        (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p))) :
    ψ₁ = ψ₂ :=
  DFunLike.coe_injective <| hψ₁.ext_on
    (washnitzer_toTate_comp_ofMvPolynomial_denseRange (Fin k) R) hψ₂
    (Set.forall_mem_range.mpr hp)

/-- Uniqueness of overconvergent evaluation: any Gauss-norm-bounded ring homomorphism
`R⟨X₁, ..., Xₖ⟩† →+* S` agreeing with `φ` on constants and `aᵢ` on `Xᵢ` equals
`washnitzerOverconvergentEvalHom`. -/
theorem washnitzer_overconvergent_evalHom_unique_of_bound
    {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (a : Fin k → S) (ha : ∀ i, ‖a i‖ ≤ 1)
    (ψ : TauCeti.Dagger.washnitzerAlgebra (Fin k) R →+* S)
    {C : ℝ}
    (hC_bound : ∀ f, ‖ψ f‖ ≤ C * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f‖)
    (hC : ∀ r, ψ (algebraMap R _ r) = φ r)
    (hX : ∀ i, ψ (TauCeti.Dagger.washnitzerAlgebra.X (Fin k) R i) = a i) :
    ψ = washnitzerOverconvergentEvalHom φ hφ a ha := by
  have hpoly : ∀ p : MvPolynomial (Fin k) R,
      ψ (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p) =
        washnitzerOverconvergentEvalHom φ hφ a ha
          (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial t r =>
      have hmon : TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R
          (MvPolynomial.monomial t r) =
          algebraMap R _ r *
            ∏ i : Fin k, TauCeti.Dagger.washnitzerAlgebra.X (Fin k) R i ^ t i := by
        apply Subtype.ext
        rw [TauCeti.Dagger.washnitzerAlgebra.coe_ofMvPolynomial, Subalgebra.coe_mul,
          Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]
        push_cast
        rw [MvPowerSeries.monomial_eq', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp
      rw [hmon, map_mul, map_mul, map_prod, map_prod]
      simp [hC, hX]
  ext f
  by_contra hne
  set δ := ‖ψ f - washnitzerOverconvergentEvalHom φ hφ a ha f‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set M := max C 0 + 1
  have hM : 0 < M := by positivity
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp
    (washnitzer_toTate_comp_ofMvPolynomial_denseRange (Fin k) R)
    (TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R f) (δ / M) (div_pos hδ hM)
  set g := f - TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin k) R p
  have hdiff : ψ f - washnitzerOverconvergentEvalHom φ hφ a ha f =
      ψ g - washnitzerOverconvergentEvalHom φ hφ a ha g := by
    simp only [g, map_sub, hpoly p]
    ring
  have hnorm_g : ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ < δ / M := by
    simpa [g, dist_eq_norm, map_sub, norm_sub_rev] using hp
  have hle : δ ≤ M * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ := by
    calc δ = ‖ψ g - washnitzerOverconvergentEvalHom φ hφ a ha g‖ := by rw [← hdiff]
      _ ≤ ‖ψ g‖ + ‖washnitzerOverconvergentEvalHom φ hφ a ha g‖ := norm_sub_le _ _
      _ ≤ C * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ +
            1 * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ :=
          add_le_add (hC_bound g)
            (by simpa using washnitzer_norm_overconvergent_evalHom_le φ hφ a ha g)
      _ ≤ max C 0 * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ +
            1 * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ := by
          gcongr
          exact le_max_left C 0
      _ = M * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ := by ring
  have hlt : M * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ < δ := by
    calc M * ‖TauCeti.Dagger.washnitzerAlgebra.toTate (Fin k) R g‖ < M * (δ / M) :=
          mul_lt_mul_of_pos_left hnorm_g hM
      _ = δ := mul_div_cancel₀ δ hM.ne'
  exact hlt.not_ge hle

end WashnitzerEvaluation

section LaurentLattices

/-- The `K`-dimension of the finite-jet quotient `U_a / (U_a ∩ U_b)` equals `(b - a).toNat`. -/
theorem laurentLattice_filtration_quotientFinrank (K : Type*) [Field K] (a b : ℤ) :
    Module.finrank K (TauCeti.LaurentSeries.latticeQuotient K K a b) = (b - a).toNat := by
  simpa using TauCeti.LaurentSeries.finrank_latticeQuotient K K a b

/-- When `a ≤ b`, the `K`-dimension of `U_a / (U_a ∩ U_b)` cast to `ℤ` equals `b - a`. -/
theorem laurentLattice_filtration_quotientFinrank_intCast (K : Type*) [Field K]
    {a b : ℤ} (hab : a ≤ b) :
    (Module.finrank K (TauCeti.LaurentSeries.latticeQuotient K K a b) : ℤ) = b - a := by
  rw [laurentLattice_filtration_quotientFinrank, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]

/-- For a free `R`-module `V` over a ring `R` satisfying the strong rank condition, the finite-jet
quotient `U_a(V) / (U_a(V) ∩ U_b(V))` has `finrank` equal to `(b - a).toNat * finrank R V`. -/
theorem laurentLattice_moduleQuotientFinrank (R V : Type*) [Ring R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] (a b : ℤ) :
    Module.finrank R (TauCeti.LaurentSeries.latticeQuotient R V a b) =
      (b - a).toNat * Module.finrank R V :=
  TauCeti.LaurentSeries.finrank_latticeQuotient R V a b

/-- The lattice filtration is exhaustive (`⨆ a, U_a = ⊤`) and separated (`⨅ a, U_a = ⊥`). -/
theorem laurentLattice_exhaustive_and_separated (R V : Type*) [Semiring R] [AddCommMonoid V]
    [Module R V] :
    (⨆ a : ℤ, TauCeti.LaurentSeries.lattice R V a = ⊤) ∧
      (⨅ a : ℤ, TauCeti.LaurentSeries.lattice R V a = ⊥) :=
  ⟨TauCeti.LaurentSeries.iSup_lattice, TauCeti.LaurentSeries.iInf_lattice⟩

/-- For a nontrivial module `V`, `U_b(V) ≤ U_a(V)` if and only if `a ≤ b`. -/
theorem laurentLattice_le_iff {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Nontrivial V] {a b : ℤ} :
    TauCeti.LaurentSeries.lattice R V b ≤ TauCeti.LaurentSeries.lattice R V a ↔ a ≤ b :=
  TauCeti.LaurentSeries.lattice_le_lattice_iff

/-- For a nontrivial module `V`, the lattice filtration is strictly antitone. -/
theorem laurentLattice_strictAnti (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
    [Nontrivial V] :
    StrictAnti (TauCeti.LaurentSeries.lattice R V) :=
  fun _ _ hab ↦ lt_of_le_not_ge (TauCeti.LaurentSeries.lattice_antitone hab.le)
    (fun h ↦ hab.not_ge (laurentLattice_le_iff.mp h))

/-- For a nontrivial module `V`, `U_b(V) < U_a(V)` if and only if `a < b`. -/
theorem laurentLattice_lt_iff {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Nontrivial V] {a b : ℤ} :
    TauCeti.LaurentSeries.lattice R V b < TauCeti.LaurentSeries.lattice R V a ↔ a < b :=
  (laurentLattice_strictAnti R V).lt_iff_gt

/-- The lattice filtration is multiplicative: `U_a * U_b ⊆ U_{a + b}`. -/
theorem laurentLattice_mul_mem {R : Type*} [Semiring R] {a b : ℤ} {f g : R⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R a)
    (hg : g ∈ TauCeti.LaurentSeries.lattice R R b) :
    f * g ∈ TauCeti.LaurentSeries.lattice R R (a + b) :=
  TauCeti.LaurentSeries.mul_mem_lattice hf hg

/-- Over a field `K`, `U_a` is the closed valuation ball `{f | Valued.v f ≤ WithZero.exp (-a)}`. -/
theorem laurentLattice_mem_iff_valuation_le {K : Type*} [Field K] {a : ℤ} {f : K⸨X⸩} :
    f ∈ TauCeti.LaurentSeries.lattice K K a ↔ Valued.v f ≤ WithZero.exp (-a) :=
  TauCeti.LaurentSeries.mem_lattice_iff_valuation_le

/-- The lattice `U_0` coincides with the image of formal power series `R⟦X⟧` in `R⸨X⸩`. -/
theorem laurentLattice_zero_eq_powerSeriesRange (R : Type*) [Semiring R] :
    (TauCeti.LaurentSeries.lattice R R 0 : Set R⸨X⸩) =
      Set.range (HahnSeries.ofPowerSeries ℤ R) :=
  Set.ext fun _ ↦ TauCeti.LaurentSeries.mem_lattice_zero_iff

private theorem embDomain_addRight_mem_lattice_iff {V : Type*} [Zero V] (a k : ℤ)
    (f : HahnSeries ℤ V) :
    (∀ n < a + k, (embDomain (OrderEmbedding.addRight k) f).coeff n = 0) ↔
      ∀ n < a, f.coeff n = 0 := by
  constructor
  · intro h n hn
    have h1 := h (n + k) (by omega)
    have hcoeff : (embDomain (OrderEmbedding.addRight k) f).coeff
        (OrderEmbedding.addRight k n) = f.coeff n := embDomain_coeff
    change (embDomain (OrderEmbedding.addRight k) f).coeff (n + k) = f.coeff n at hcoeff
    rwa [← hcoeff]
  · intro h n hn
    have h1 := h (n - k) (by omega)
    have hcoeff : (embDomain (OrderEmbedding.addRight k) f).coeff
        (OrderEmbedding.addRight k (n - k)) = f.coeff (n - k) := embDomain_coeff
    have hnk : OrderEmbedding.addRight k (n - k) = n := sub_add_cancel n k
    rw [hnk] at hcoeff
    rwa [hcoeff]

private theorem embDomain_addRight_smul {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (k : ℤ) (r : R) (x : HahnSeries ℤ V) :
    embDomain (OrderEmbedding.addRight k) (r • x) =
      r • embDomain (OrderEmbedding.addRight k) x := by
  ext m
  have hm : m = OrderEmbedding.addRight k (m - k) := (sub_add_cancel m k).symm
  rw [hm, coeff_smul, embDomain_coeff, embDomain_coeff, coeff_smul]

/-- Shifting exponents by `k` gives an `R`-linear isomorphism `U_a(V) ≃ₗ[R] U_{a + k}(V)`. -/
noncomputable def laurentLatticeShiftEquiv (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    (a k : ℤ) :
    TauCeti.LaurentSeries.lattice R V a ≃ₗ[R] TauCeti.LaurentSeries.lattice R V (a + k) where
  toFun f := ⟨embDomain (OrderEmbedding.addRight k) f.1,
    (TauCeti.LaurentSeries.mem_lattice_iff).mpr
      ((embDomain_addRight_mem_lattice_iff a k f.1).mpr
        ((TauCeti.LaurentSeries.mem_lattice_iff).mp f.2))⟩
  invFun g := ⟨embDomain (OrderEmbedding.addRight (-k)) g.1,
    (TauCeti.LaurentSeries.mem_lattice_iff).mpr
      (by
        have hg := (embDomain_addRight_mem_lattice_iff (a + k) (-k) g.1).mpr
          ((TauCeti.LaurentSeries.mem_lattice_iff).mp g.2)
        simpa [add_assoc] using hg)⟩
  left_inv f := Subtype.ext <| by
    ext n
    have h1 : (embDomain (OrderEmbedding.addRight (-k))
        (embDomain (OrderEmbedding.addRight k) f.1)).coeff
        (OrderEmbedding.addRight (-k) (OrderEmbedding.addRight k n)) =
        (embDomain (OrderEmbedding.addRight k) f.1).coeff (OrderEmbedding.addRight k n) :=
      embDomain_coeff
    have h2 : (embDomain (OrderEmbedding.addRight k) f.1).coeff
        (OrderEmbedding.addRight k n) = f.1.coeff n := embDomain_coeff
    rw [show OrderEmbedding.addRight (-k) (OrderEmbedding.addRight k n) = n from
      add_neg_cancel_right n k] at h1
    exact h1.trans h2
  right_inv g := Subtype.ext <| by
    ext n
    have h1 : (embDomain (OrderEmbedding.addRight k)
        (embDomain (OrderEmbedding.addRight (-k)) g.1)).coeff
        (OrderEmbedding.addRight k (OrderEmbedding.addRight (-k) n)) =
        (embDomain (OrderEmbedding.addRight (-k)) g.1).coeff
          (OrderEmbedding.addRight (-k) n) := embDomain_coeff
    have h2 : (embDomain (OrderEmbedding.addRight (-k)) g.1).coeff
        (OrderEmbedding.addRight (-k) n) = g.1.coeff n := embDomain_coeff
    rw [show OrderEmbedding.addRight k (OrderEmbedding.addRight (-k) n) = n from
      neg_add_cancel_right n k] at h1
    exact h1.trans h2
  map_add' f g := Subtype.ext (embDomain_add _ _ _)
  map_smul' r f := Subtype.ext (embDomain_addRight_smul k r f.1)

/-- The shift isomorphism acts on underlying Laurent series by shifting exponents by `k`. -/
@[simp]
theorem laurentLattice_coe_shiftEquiv (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    (a k : ℤ) (f : TauCeti.LaurentSeries.lattice R V a) :
    ((laurentLatticeShiftEquiv R V a k f : TauCeti.LaurentSeries.lattice R V (a + k)) :
        HahnSeries ℤ V) =
      embDomain (OrderEmbedding.addRight k) (f : HahnSeries ℤ V) := by
  rfl

/-- On scalar Laurent series `K⸨X⸩`, the shift isomorphism acts as multiplication by `X ^ k`. -/
theorem laurentLattice_shiftEquiv_eq_single_mul (K : Type*) [Field K] (a k : ℤ)
    (f : TauCeti.LaurentSeries.lattice K K a) :
    ((laurentLatticeShiftEquiv K K a k f : TauCeti.LaurentSeries.lattice K K (a + k)) : K⸨X⸩) =
      HahnSeries.single k (1 : K) * (f : K⸨X⸩) := by
  ext n
  have h1 : (embDomain (OrderEmbedding.addRight k) (f : K⸨X⸩)).coeff n =
      (f : K⸨X⸩).coeff (n - k) := by
    have hcoeff : (embDomain (OrderEmbedding.addRight k) (f : K⸨X⸩)).coeff
        (OrderEmbedding.addRight k (n - k)) = (f : K⸨X⸩).coeff (n - k) := embDomain_coeff
    rwa [show OrderEmbedding.addRight k (n - k) = n from sub_add_cancel n k] at hcoeff
  have h2 : (HahnSeries.single k (1 : K) * (f : K⸨X⸩)).coeff n =
      (f : K⸨X⸩).coeff (n - k) := by
    have hc : (HahnSeries.single k (1 : K) * (f : K⸨X⸩)).coeff ((n - k) + k) =
        (1 : K) * (f : K⸨X⸩).coeff (n - k) := coeff_single_mul_add (b := k) (a := n - k)
    rwa [sub_add_cancel n k, one_mul] at hc
  rw [laurentLattice_coe_shiftEquiv, h1, h2]

/-- Shifting exponents by `k` induces an `R`-linear isomorphism on finite-jet quotients
`U_a(V) / (U_a(V) ∩ U_b(V)) ≃ₗ[R] U_{a + k}(V) / (U_{a + k}(V) ∩ U_{b + k}(V))`. -/
noncomputable def laurentLatticeQuotientShiftEquiv (R V : Type*) [Ring R] [AddCommGroup V]
    [Module R V] (a b k : ℤ) :
    TauCeti.LaurentSeries.latticeQuotient R V a b ≃ₗ[R]
      TauCeti.LaurentSeries.latticeQuotient R V (a + k) (b + k) :=
  Submodule.Quotient.equiv _ _ (laurentLatticeShiftEquiv R V a k) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext f
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.subtype_apply,
      TauCeti.LaurentSeries.mem_lattice_iff]
    have h : ((laurentLatticeShiftEquiv R V a k).symm f : HahnSeries ℤ V) =
        embDomain (OrderEmbedding.addRight (-k)) (f : HahnSeries ℤ V) := rfl
    rw [h]
    have heq := embDomain_addRight_mem_lattice_iff (b + k) (-k) f.1
    rwa [add_neg_cancel_right] at heq)

/-- The quotient shift isomorphism maps `mk f` to `mk (shift f)`. -/
@[simp]
theorem laurentLattice_quotientShiftEquiv_mk (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    (a b k : ℤ) (f : TauCeti.LaurentSeries.lattice R V a) :
    laurentLatticeQuotientShiftEquiv R V a b k (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (laurentLatticeShiftEquiv R V a k f) := by
  rw [laurentLatticeQuotientShiftEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

/-- For `a ≤ b ≤ c`, the canonical `R`-linear inclusion
`U_b(V) / (U_b(V) ∩ U_c(V)) →ₗ[R] U_a(V) / (U_a(V) ∩ U_c(V))`. -/
noncomputable def laurentLatticeQuotientIncl (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    {a b c : ℤ} (hab : a ≤ b) (_hbc : b ≤ c) :
    TauCeti.LaurentSeries.latticeQuotient R V b c →ₗ[R]
      TauCeti.LaurentSeries.latticeQuotient R V a c :=
  Submodule.liftQ _
    ((Submodule.mkQ _).comp (Submodule.inclusion (TauCeti.LaurentSeries.lattice_antitone hab)))
    (fun f hf ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.inclusion_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hf)

/-- The inclusion map on quotients sends `mk f` to `mk f`. -/
@[simp]
theorem laurentLattice_quotientIncl_mk (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : TauCeti.LaurentSeries.lattice R V b) :
    laurentLatticeQuotientIncl R V hab hbc (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨f.1, TauCeti.LaurentSeries.lattice_antitone hab f.2⟩ := by
  rfl

/-- The inclusion map `U_b / U_c →ₗ[R] U_a / U_c` is injective. -/
theorem laurentLattice_quotientIncl_injective (R V : Type*) [Ring R] [AddCommGroup V]
    [Module R V] {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Function.Injective (laurentLatticeQuotientIncl R V hab hbc) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, laurentLattice_quotientIncl_mk, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact hq

/-- For `a ≤ b ≤ c`, the canonical surjective `R`-linear projection
`U_a(V) / (U_a(V) ∩ U_c(V)) →ₗ[R] U_a(V) / (U_a(V) ∩ U_b(V))`. -/
noncomputable def laurentLatticeQuotientProj (R V : Type*) [Ring R] [AddCommGroup V]
    [Module R V] {a b c : ℤ} (_hab : a ≤ b) (hbc : b ≤ c) :
    TauCeti.LaurentSeries.latticeQuotient R V a c →ₗ[R]
      TauCeti.LaurentSeries.latticeQuotient R V a b :=
  Submodule.factor (fun _ hx ↦ TauCeti.LaurentSeries.lattice_antitone hbc hx)

/-- The projection map on quotients sends `mk f` to `mk f`. -/
@[simp]
theorem laurentLattice_quotientProj_mk (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : TauCeti.LaurentSeries.lattice R V a) :
    laurentLatticeQuotientProj R V hab hbc (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk f := by
  rfl

/-- The projection map `U_a / U_c →ₗ[R] U_a / U_b` is surjective. -/
theorem laurentLattice_quotientProj_surjective (R V : Type*) [Ring R] [AddCommGroup V]
    [Module R V] {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Function.Surjective (laurentLatticeQuotientProj R V hab hbc) :=
  Submodule.factor_surjective (fun _ hx ↦ TauCeti.LaurentSeries.lattice_antitone hbc hx)

/-- Short exactness at the middle term: for `a ≤ b ≤ c`, the image of `U_b / U_c → U_a / U_c`
equals the kernel of `U_a / U_c → U_a / U_b`. -/
theorem laurentLattice_quotient_exact (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    LinearMap.range (laurentLatticeQuotientIncl R V hab hbc) =
      LinearMap.ker (laurentLatticeQuotientProj R V hab hbc) := by
  ext q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_range, LinearMap.mem_ker, laurentLattice_quotientProj_mk,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [laurentLattice_quotientIncl_mk, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply] at hq'
    simpa using sub_mem g.2 (TauCeti.LaurentSeries.lattice_antitone hbc hq')
  · intro hf
    exact ⟨Submodule.Quotient.mk ⟨f.1, hf⟩, laurentLattice_quotientIncl_mk R V hab hbc _⟩

/-- Additivity of `finrank` along the short exact sequence `0 → U_b/U_c → U_a/U_c → U_a/U_b → 0`
for `a ≤ b ≤ c`. -/
theorem laurentLattice_quotientFinrank_add (R V : Type*) [Ring R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Module.finrank R (TauCeti.LaurentSeries.latticeQuotient R V a b) +
        Module.finrank R (TauCeti.LaurentSeries.latticeQuotient R V b c) =
      Module.finrank R (TauCeti.LaurentSeries.latticeQuotient R V a c) := by
  rw [laurentLattice_moduleQuotientFinrank, laurentLattice_moduleQuotientFinrank,
    laurentLattice_moduleQuotientFinrank, ← add_mul]
  congr 1
  omega

/-- Over a field `K`, the lattices `U_a` form a neighborhood basis of `0` in `K⸨X⸩`. -/
theorem laurentLattice_hasBasis_nhds_zero (K : Type*) [Field K] :
    (nhds (0 : K⸨X⸩)).HasBasis (fun _ : ℤ ↦ True)
      (fun a ↦ (TauCeti.LaurentSeries.lattice K K a : Set K⸨X⸩)) :=
  TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice

/-- Over a field `K`, every lattice `U_a` is a neighborhood of `0` in `K⸨X⸩`. -/
theorem laurentLattice_mem_nhds_zero (K : Type*) [Field K] (a : ℤ) :
    (TauCeti.LaurentSeries.lattice K K a : Set K⸨X⸩) ∈ nhds (0 : K⸨X⸩) :=
  (laurentLattice_hasBasis_nhds_zero K).mem_of_mem trivial

/-- Over a field `K`, every lattice `U_a` is open in `K⸨X⸩`. -/
theorem laurentLattice_isOpen (K : Type*) [Field K] (a : ℤ) :
    IsOpen (TauCeti.LaurentSeries.lattice K K a : Set K⸨X⸩) :=
  (TauCeti.LaurentSeries.lattice K K a).toAddSubgroup.isOpen_of_mem_nhds
    (laurentLattice_mem_nhds_zero K a)

/-- Over a field `K`, every lattice `U_a` is closed in `K⸨X⸩`. -/
theorem laurentLattice_isClosed (K : Type*) [Field K] (a : ℤ) :
    IsClosed (TauCeti.LaurentSeries.lattice K K a : Set K⸨X⸩) :=
  (TauCeti.LaurentSeries.lattice K K a).toAddSubgroup.isClosed_of_isOpen
    (laurentLattice_isOpen K a)

/-- Over a field `K`, every lattice `U_a` is clopen in `K⸨X⸩`. -/
theorem laurentLattice_isClopen (K : Type*) [Field K] (a : ℤ) :
    IsClopen (TauCeti.LaurentSeries.lattice K K a : Set K⸨X⸩) :=
  ⟨laurentLattice_isClosed K a, laurentLattice_isOpen K a⟩

/-- Over a field `K`, the translates `f + U_a` form a neighborhood basis of any `f ∈ K⸨X⸩`. -/
theorem laurentLattice_hasBasis_nhds (K : Type*) [Field K] (f : K⸨X⸩) :
    (nhds f).HasBasis (fun _ : ℤ ↦ True)
      (fun a ↦ {g : K⸨X⸩ | g - f ∈ TauCeti.LaurentSeries.lattice K K a}) := by
  have hcomap : nhds f = Filter.comap (fun g : K⸨X⸩ ↦ g - f) (nhds 0) := by
    apply le_antisymm
    · exact Filter.Tendsto.le_comap (sub_self f ▸ (continuous_sub_right f).tendsto f)
    · intro U hU
      rw [Filter.mem_comap]
      have h0 : Filter.Tendsto (fun x : K⸨X⸩ ↦ x + f) (nhds 0) (nhds f) := by
        have ht := (continuous_id.add (continuous_const (y := f))).tendsto 0
        change Filter.Tendsto (fun x : K⸨X⸩ ↦ x + f) (nhds 0) (nhds (0 + f)) at ht
        rwa [zero_add] at ht
      refine ⟨(fun x : K⸨X⸩ ↦ x + f) ⁻¹' U, h0 hU, fun g hg ↦ ?_⟩
      simpa using hg
  rw [hcomap]
  exact (laurentLattice_hasBasis_nhds_zero K).comap (fun g : K⸨X⸩ ↦ g - f)

end LaurentLattices

section RamifiedLevels

private theorem expand_mem_lattice_iff (K : Type*) [Field K] (d : ℕ+) (a : ℤ) (f : K⸨X⸩) :
    LaurentSeries.expand K d f ∈ TauCeti.LaurentSeries.lattice K K ((d : ℤ) * a) ↔
      f ∈ TauCeti.LaurentSeries.lattice K K a := by
  simp only [TauCeti.LaurentSeries.mem_lattice_iff]
  have hd : (0 : ℤ) < d := by exact_mod_cast d.pos
  constructor
  · intro h n hn
    rw [← LaurentSeries.coeff_expand_mul d f n]
    exact h ((d : ℤ) * n) (mul_lt_mul_of_pos_left hn hd)
  · intro h m hm
    by_cases hdvd : (d : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hdvd
      rw [LaurentSeries.coeff_expand_mul]
      exact h n (lt_of_mul_lt_mul_left hm hd.le)
    · exact LaurentSeries.coeff_expand_of_not_dvd d f hdvd

/-- Compatibility of the level-`d` ramified extension `t ↦ t^{1/d}` with the lattice filtration:
the base inclusion of `f ∈ K⸨X⸩` into level `d` lies in `U_{d a}` if and only if `f ∈ U_a`. -/
theorem laurentLevel_frobeniusShift_compat (K : Type*) [Field K] (d : ℕ+) (a : ℤ) (f : K⸨X⸩) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
        (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d) f) ∈
      TauCeti.LaurentSeries.lattice K K ((d : ℤ) * a) ↔
    f ∈ TauCeti.LaurentSeries.lattice K K a := by
  rw [TauCeti.LaurentSeries.Level.algebraMap_apply]
  exact expand_mem_lattice_iff K d a f

/-- On underlying Laurent series, the base inclusion into level `d` raises valuations to the `d`-th
power. -/
theorem laurentLevel_valuation_algebraMap (K : Type*) [Field K] (d : ℕ+) (f : K⸨X⸩) :
    Valued.v (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
        (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d) f)) =
      Valued.v f ^ (d : ℕ) := by
  rw [TauCeti.LaurentSeries.Level.algebraMap_apply]
  exact LaurentSeries.valuation_expand d f

/-- The tower transition `K⸨X⸩`-algebra homomorphism from level `d` to level `d * e`, sending the
level-`d` parameter `t^{1/d}` to `(t^{1/(d e)})^e`. -/
noncomputable def laurentLevelTransitionHom (K : Type*) [Field K] (d e : ℕ+) :
    TauCeti.LaurentSeries.Level K d →ₐ[K⸨X⸩] TauCeti.LaurentSeries.Level K (d * e) where
  toFun f := (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)).symm
    (LaurentSeries.expand K e (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d f))
  map_one' := by simp
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp
  commutes' g := by
    apply (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)).injective
    simp only [RingEquiv.apply_symm_apply, TauCeti.LaurentSeries.Level.algebraMap_apply,
      LaurentSeries.expand_expand, mul_comm e d]

private theorem laurentLevel_ringEquiv_transitionHom (K : Type*) [Field K] (d e : ℕ+)
    (f : TauCeti.LaurentSeries.Level K d) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)
        (laurentLevelTransitionHom K d e f) =
      LaurentSeries.expand K e (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d f) :=
  (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)).apply_symm_apply _

/-- The tower transition homomorphism sends the level-`d` parameter to the `e`-th power of the
level-`(d * e)` parameter. -/
@[simp]
theorem laurentLevel_transitionHom_parameter (K : Type*) [Field K] (d e : ℕ+) :
    laurentLevelTransitionHom K d e (TauCeti.LaurentSeries.Level.parameter K d) =
      TauCeti.LaurentSeries.Level.parameter K (d * e) ^ (e : ℕ) := by
  apply (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)).injective
  rw [laurentLevel_ringEquiv_transitionHom, TauCeti.LaurentSeries.Level.ringEquiv_parameter,
    LaurentSeries.expand_single, mul_one, map_pow, TauCeti.LaurentSeries.Level.ringEquiv_parameter,
    HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]

/-- The tower transition homomorphism is injective. -/
theorem laurentLevel_transitionHom_injective (K : Type*) [Field K] (d e : ℕ+) :
    Function.Injective (laurentLevelTransitionHom K d e) := by
  intro f g h
  have h' := congrArg (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)) h
  rw [laurentLevel_ringEquiv_transitionHom, laurentLevel_ringEquiv_transitionHom] at h'
  exact (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d).injective
    (LaurentSeries.expand_injective e h')

/-- The tower transition homomorphism commutes with the embeddings into the Puiseux field. -/
theorem laurentLevel_toPuiseux_transitionHom (K : Type*) [Field K] (d e : ℕ+)
    (f : TauCeti.LaurentSeries.Level K d) :
    TauCeti.LaurentSeries.Level.toPuiseux K (d * e) (laurentLevelTransitionHom K d e f) =
      TauCeti.LaurentSeries.Level.toPuiseux K d f := by
  apply Subtype.ext
  rw [TauCeti.LaurentSeries.Level.coe_toPuiseux, TauCeti.LaurentSeries.Level.coe_toPuiseux,
    laurentLevel_ringEquiv_transitionHom, LaurentSeries.ramifiedEmbedding_expand]

/-- As `K⸨X⸩`-algebra homomorphisms, `(toPuiseux K (d * e)).comp (transitionHom K d e)` equals
`toPuiseux K d`. -/
theorem laurentLevel_toPuiseux_comp_transitionHom (K : Type*) [Field K] (d e : ℕ+) :
    (TauCeti.LaurentSeries.Level.toPuiseux K (d * e)).comp (laurentLevelTransitionHom K d e) =
      TauCeti.LaurentSeries.Level.toPuiseux K d :=
  AlgHom.ext (laurentLevel_toPuiseux_transitionHom K d e)

/-- Transporting a ramified level along an equality of positive integer levels. -/
noncomputable def laurentLevelCastEquiv (K : Type*) [Field K] {d₁ d₂ : ℕ+} (h : d₁ = d₂) :
    TauCeti.LaurentSeries.Level K d₁ ≃ₐ[K⸨X⸩] TauCeti.LaurentSeries.Level K d₂ := by
  subst h
  exact AlgEquiv.refl

private theorem laurentLevel_ringEquiv_castEquiv (K : Type*) [Field K] {m n : ℕ+} (h : m = n)
    (x : TauCeti.LaurentSeries.Level K m) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K n (laurentLevelCastEquiv K h x) =
      TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K m x := by
  subst h
  rfl

/-- Composition functoriality of the level tower transition homomorphisms. -/
theorem laurentLevel_transitionHom_comp (K : Type*) [Field K] (d e₁ e₂ : ℕ+) :
    ((laurentLevelCastEquiv K (mul_assoc d e₁ e₂)).toAlgHom.comp
        (laurentLevelTransitionHom K (d * e₁) e₂)).comp
      (laurentLevelTransitionHom K d e₁) =
    laurentLevelTransitionHom K d (e₁ * e₂) := by
  refine AlgHom.ext fun f ↦ ?_
  apply (TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * (e₁ * e₂))).injective
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [laurentLevel_ringEquiv_castEquiv K (mul_assoc d e₁ e₂),
    laurentLevel_ringEquiv_transitionHom, laurentLevel_ringEquiv_transitionHom,
    laurentLevel_ringEquiv_transitionHom, LaurentSeries.expand_expand, mul_comm e₂ e₁]

/-- On underlying Laurent series, composing two tower transitions agrees with the single
composite transition. -/
theorem laurentLevel_ringEquiv_transitionHom_comp (K : Type*) [Field K] (d e₁ e₂ : ℕ+)
    (f : TauCeti.LaurentSeries.Level K d) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K ((d * e₁) * e₂)
        (laurentLevelTransitionHom K (d * e₁) e₂ (laurentLevelTransitionHom K d e₁ f)) =
      TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * (e₁ * e₂))
        (laurentLevelTransitionHom K d (e₁ * e₂) f) := by
  rw [laurentLevel_ringEquiv_transitionHom, laurentLevel_ringEquiv_transitionHom,
    laurentLevel_ringEquiv_transitionHom, LaurentSeries.expand_expand, mul_comm e₂ e₁]

/-- Lattice scaling along the tower transition from level `d` to level `d * e`: an element lies in
`U_{e a}` at level `d * e` if and only if it lies in `U_a` at level `d`. -/
theorem laurentLevel_transitionHom_mem_lattice_iff (K : Type*) [Field K] (d e : ℕ+) (a : ℤ)
    (f : TauCeti.LaurentSeries.Level K d) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K (d * e)
        (laurentLevelTransitionHom K d e f) ∈
      TauCeti.LaurentSeries.lattice K K ((e : ℤ) * a) ↔
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d f ∈
      TauCeti.LaurentSeries.lattice K K a := by
  rw [laurentLevel_ringEquiv_transitionHom]
  exact expand_mem_lattice_iff K e a _

/-- Finite-field Frobenius identity: when `K` is a finite field of cardinality `d`, the base
inclusion into level `d` acts on underlying Laurent series as `f ↦ f ^ Fintype.card K`. -/
theorem laurentLevel_frobenius_expand_card (K : Type*) [Field K] [Fintype K]
    (d : ℕ+) (hd : (d : ℕ) = Fintype.card K) (f : K⸨X⸩) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
        (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d) f) =
      f ^ Fintype.card K := by
  rw [TauCeti.LaurentSeries.Level.algebraMap_apply]
  exact FiniteField.LaurentSeries.expand_card d hd f

/-- Over a finite field `K` of cardinality `q`, raising to the `q`-th power scales the lattice
filtration by `q`. -/
theorem laurentLevel_frobenius_pow_mem_lattice_iff (K : Type*) [Field K] [Fintype K]
    (a : ℤ) (f : K⸨X⸩) :
    f ^ Fintype.card K ∈ TauCeti.LaurentSeries.lattice K K ((Fintype.card K : ℤ) * a) ↔
      f ∈ TauCeti.LaurentSeries.lattice K K a := by
  let d : ℕ+ := ⟨Fintype.card K, Fintype.card_pos⟩
  have hd : (d : ℕ) = Fintype.card K := rfl
  rw [← laurentLevel_frobenius_expand_card K d hd f]
  exact laurentLevel_frobeniusShift_compat K d a f

/-- The `K`-linear map on lattice quotients `U_a / U_b →ₗ[K] U_{d a} / U_{d b}` induced by the
level-`d` ramified extension `t ↦ t^{1/d}`. -/
noncomputable def laurentLevelQuotientMap (K : Type*) [Field K] (d : ℕ+) (a b : ℤ) :
    TauCeti.LaurentSeries.latticeQuotient K K a b →ₗ[K]
      TauCeti.LaurentSeries.latticeQuotient K K ((d : ℤ) * a) ((d : ℤ) * b) :=
  Submodule.mapQ _ _
    { toFun := fun f ↦
        ⟨TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
            (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d) f.1),
          (laurentLevel_frobeniusShift_compat K d a f.1).mpr f.2⟩
      map_add' := fun f g ↦ Subtype.ext (by simp)
      map_smul' := fun c f ↦ Subtype.ext (by
        simp only [TauCeti.LaurentSeries.Level.algebraMap_apply, SetLike.val_smul,
          RingHom.id_apply]
        rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgHom.commutes]) }
    (fun f hf ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap, Submodule.subtype_apply]
      exact (laurentLevel_frobeniusShift_compat K d b f.1).mpr hf)

/-- The level-`d` quotient map acts on `mk f` by applying the level-`d` base inclusion. -/
@[simp]
theorem laurentLevel_quotientMap_mk (K : Type*) [Field K] (d : ℕ+) (a b : ℤ)
    (f : TauCeti.LaurentSeries.lattice K K a) :
    laurentLevelQuotientMap K d a b (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk
        ⟨TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
            (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d) f.1),
          (laurentLevel_frobeniusShift_compat K d a f.1).mpr f.2⟩ := by
  rfl

/-- The level-`d` map on finite-jet quotients is injective. -/
theorem laurentLevel_quotientMap_injective (K : Type*) [Field K] (d : ℕ+) (a b : ℤ) :
    Function.Injective (laurentLevelQuotientMap K d a b) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, laurentLevel_quotientMap_mk, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact (laurentLevel_frobeniusShift_compat K d b f.1).mp hq

/-- The canonical embedding of the univariate Monsky–Washnitzer algebra `R⟨X⟩†` into the formal
Laurent series algebra `R⸨X⸩`. -/
noncomputable def washnitzerToLaurentSeries (R : Type*) [NormedCommRing R]
    [IsUltrametricDist R] :
    TauCeti.Dagger.washnitzerAlgebra Unit R →ₐ[R] R⸨X⸩ where
  toFun f := HahnSeries.ofPowerSeries ℤ R (f : PowerSeries R)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' r := (HahnSeries.algebraMap_apply' ℤ r).symm

private theorem washnitzer_toLaurentSeries_apply (R : Type*) [NormedCommRing R]
    [IsUltrametricDist R] (f : TauCeti.Dagger.washnitzerAlgebra Unit R) :
    washnitzerToLaurentSeries R f = HahnSeries.ofPowerSeries ℤ R (f : PowerSeries R) :=
  rfl

/-- The embedding of the univariate Monsky–Washnitzer algebra into `R⸨X⸩` is injective. -/
theorem washnitzer_toLaurentSeries_injective (R : Type*) [NormedCommRing R]
    [IsUltrametricDist R] :
    Function.Injective (washnitzerToLaurentSeries R) :=
  fun _ _ h ↦ Subtype.ext (HahnSeries.ofPowerSeries_injective h)

/-- Every univariate overconvergent series embeds into the lattice `U_0` of formal Laurent
series. -/
theorem washnitzer_toLaurentSeries_mem_lattice_zero (R : Type*) [NormedCommRing R]
    [IsUltrametricDist R] (f : TauCeti.Dagger.washnitzerAlgebra Unit R) :
    washnitzerToLaurentSeries R f ∈ TauCeti.LaurentSeries.lattice R R 0 := by
  rw [washnitzer_toLaurentSeries_apply]
  exact TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (f : PowerSeries R)

/-- The univariate Monsky–Washnitzer embedding sends the variable `X` to `single 1 1`. -/
@[simp]
theorem washnitzer_toLaurentSeries_X (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    washnitzerToLaurentSeries R (TauCeti.Dagger.washnitzerAlgebra.X Unit R ()) =
      HahnSeries.single 1 1 := by
  have h1 : (TauCeti.Dagger.washnitzerAlgebra.X Unit R () : PowerSeries R) = PowerSeries.X := by
    ext n
    rw [TauCeti.Dagger.washnitzerAlgebra.coe_X, PowerSeries.coeff_X]
    simp [PowerSeries.coeff, MvPowerSeries.coeff_X]
  rw [washnitzer_toLaurentSeries_apply, h1, HahnSeries.ofPowerSeries_X]

/-- The univariate Monsky–Washnitzer embedding sends `ofPolynomial p` to `(p : PowerSeries R)`. -/
@[simp]
theorem washnitzer_toLaurentSeries_ofPolynomial (R : Type*) [NormedCommRing R]
    [IsUltrametricDist R] (p : Polynomial R) :
    washnitzerToLaurentSeries R (TauCeti.Dagger.washnitzerAlgebra.ofPolynomial R p) =
      ((p : PowerSeries R) : R⸨X⸩) := by
  rw [washnitzer_toLaurentSeries_apply, TauCeti.Dagger.washnitzerAlgebra.coe_ofPolynomial]

/-- Over a field `K`, the level-`d` image of a univariate overconvergent series lies in `U_0`. -/
theorem laurentLevel_washnitzer_mem_lattice_zero (K : Type*) [NormedField K]
    [IsUltrametricDist K] (d : ℕ+) (f : TauCeti.Dagger.washnitzerAlgebra Unit K) :
    TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
        (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d)
          (washnitzerToLaurentSeries K f)) ∈
      TauCeti.LaurentSeries.lattice K K 0 := by
  have h0 : (d : ℤ) * 0 = 0 := mul_zero _
  rw [← h0, laurentLevel_frobeniusShift_compat]
  exact washnitzer_toLaurentSeries_mem_lattice_zero K f

/-- Overconvergent power series in one variable are closed under `PowerSeries.expand d`: if `f`
is restricted at radius `ρ > 1`, then `expand d f` is restricted at `ρ ^ (1 / d) > 1`. -/
theorem laurentLevel_washnitzer_expand_mem (K : Type*) [NormedField K] [IsUltrametricDist K]
    (d : ℕ+) (f : TauCeti.Dagger.washnitzerAlgebra Unit K) :
    (PowerSeries.expand (d : ℕ) d.ne_zero (f : PowerSeries K) : MvPowerSeries Unit K) ∈
      TauCeti.Dagger.washnitzerAlgebra Unit K := by
  obtain ⟨ρ, hρ, hf⟩ := TauCeti.Dagger.mem_washnitzerAlgebra.mp f.2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hρ' : 1 < ρ ^ ((d : ℝ)⁻¹) := Real.one_lt_rpow hρ (inv_pos.mpr hdpos)
  rw [TauCeti.Dagger.mem_washnitzerAlgebra]
  refine ⟨ρ ^ ((d : ℝ)⁻¹), hρ', ?_⟩
  rw [MvPowerSeries.isRestricted_const_iff] at hf ⊢
  have hpow : (ρ ^ ((d : ℝ)⁻¹)) ^ (d : ℕ) = ρ :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hρ.le) d.ne_zero
  refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun t ↦
    hb.trans_le (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hρ'.le) _)),
    fun ε hε ↦ ?_⟩
  have hfin : {u : Unit →₀ ℕ | ε ≤ ‖MvPowerSeries.coeff u (f : MvPowerSeries Unit K)‖ *
      ρ ^ u.degree}.Finite := by
    simpa [Filter.eventually_cofinite, not_lt] using hf.eventually (gt_mem_nhds hε)
  let N := hfin.toFinset
  simp only [Filter.eventually_cofinite, not_lt]
  have hsub : {t : Unit →₀ ℕ | ε ≤ ‖MvPowerSeries.coeff t
      (PowerSeries.expand (d : ℕ) d.ne_zero (f : PowerSeries K) : MvPowerSeries Unit K)‖ *
      (ρ ^ ((d : ℝ)⁻¹)) ^ t.degree} ⊆
      (Finset.image (fun m : ℕ ↦ Finsupp.single () ((d : ℕ) * m))
        (Finset.image (fun u : Unit →₀ ℕ ↦ u ()) N)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have ht_single : Finsupp.single () (t ()) = t := (Finsupp.unique_single t).symm
    have hcoeff : MvPowerSeries.coeff t
        (PowerSeries.expand (d : ℕ) d.ne_zero (f : PowerSeries K) : MvPowerSeries Unit K) =
        (PowerSeries.expand (d : ℕ) d.ne_zero (f : PowerSeries K)).coeff (t ()) := by
      conv_lhs => rw [← ht_single]
      rfl
    rw [hcoeff, PowerSeries.coeff_expand] at ht
    split_ifs at ht with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm_mem : Finsupp.single () m ∈ N := by
        dsimp only [N]
        rw [hfin.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_single]
        have hdeg : t.degree = (d : ℕ) * m := by
          rw [← ht_single, Finsupp.degree_single, hm]
        rw [hdeg, pow_mul, hpow, hm, Nat.mul_div_cancel_left m d.pos] at ht
        exact ht
      rw [Finset.coe_image, Finset.coe_image]
      refine ⟨m, ⟨Finsupp.single () m, hm_mem, Finsupp.single_eq_same⟩, ?_⟩
      dsimp only
      rw [← hm, ht_single]
    · simp only [norm_zero, zero_mul] at ht
      exact absurd ht (not_le.mpr hε)
  exact (Finset.finite_toSet _).subset hsub

/-- Under the level-`d` base inclusion, the image of a univariate overconvergent series equals the
Laurent series of `PowerSeries.expand d f`. -/
theorem laurentLevel_washnitzer_expand_toLaurentSeries (K : Type*) [NormedField K]
    [IsUltrametricDist K] (d : ℕ+) (f : TauCeti.Dagger.washnitzerAlgebra Unit K) :
    washnitzerToLaurentSeries K
        ⟨(PowerSeries.expand (d : ℕ) d.ne_zero (f : PowerSeries K) : MvPowerSeries Unit K),
          laurentLevel_washnitzer_expand_mem K d f⟩ =
      TauCeti.LaurentSeries.Level.ringEquivLaurentSeries K d
        (algebraMap K⸨X⸩ (TauCeti.LaurentSeries.Level K d)
          (washnitzerToLaurentSeries K f)) := by
  rw [TauCeti.LaurentSeries.Level.algebraMap_apply, washnitzer_toLaurentSeries_apply,
    washnitzer_toLaurentSeries_apply]
  exact (LaurentSeries.expand_coe d (f : PowerSeries K)).symm

end RamifiedLevels

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for overconvergent evaluation over `ℚ_[2]`: evaluating
`X₀ + 1` in `ℚ_[2]⟨X₀⟩†` at the unit-norm `2`-adic point `3` yields `4 ≠ 0`. -/
theorem washnitzer_padicTwo_eval_witness :
    ∃ (a : Fin 1 → ℚ_[2]) (ha : ∀ i, ‖a i‖ ≤ 1),
      washnitzerOverconvergentEvalHom (RingHom.id ℚ_[2]) (fun _ ↦ le_rfl) a ha
          (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin 1) ℚ_[2]
            (MvPolynomial.X 0 + MvPolynomial.C 1)) = 4 ∧
        washnitzerOverconvergentEvalHom (RingHom.id ℚ_[2]) (fun _ ↦ le_rfl) a ha
          (TauCeti.Dagger.washnitzerAlgebra.ofMvPolynomial (Fin 1) ℚ_[2]
            (MvPolynomial.X 0 + MvPolynomial.C 1)) ≠ 0 := by
  let a : Fin 1 → ℚ_[2] := fun _ ↦ (3 : ℚ_[2])
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun _ ↦ by simpa [a] using Padic.norm_int_le_one (p := 2) 3
  refine ⟨a, ha, ?_⟩
  rw [washnitzer_overconvergent_evalHom_ofMvPolynomial]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    RingHom.id_apply, a]
  constructor <;> norm_num

/-- Concrete non-vacuity witness for `ℚ⸨X⸩` lattices: the finite-jet quotient
`U_{-2} / (U_{-2} ∩ U_3)` has dimension `5`, and `single (-1) 1` lies in `U_{-2}` but not in
`U_0`. -/
theorem laurentLattice_rat_quotient_witness :
    Module.finrank ℚ (TauCeti.LaurentSeries.latticeQuotient ℚ ℚ (-2) 3) = 5 ∧
      HahnSeries.single (-1) (1 : ℚ) ∈ TauCeti.LaurentSeries.lattice ℚ ℚ (-2) ∧
      HahnSeries.single (-1) (1 : ℚ) ∉ TauCeti.LaurentSeries.lattice ℚ ℚ 0 := by
  refine ⟨?_, TauCeti.LaurentSeries.single_mem_lattice (by omega) 1, ?_⟩
  · rw [laurentLattice_filtration_quotientFinrank ℚ (-2) 3]
    norm_num
  · rw [TauCeti.LaurentSeries.single_mem_lattice_iff]
    norm_num

/-- Concrete non-vacuity witness for ramified Laurent level `d = 2` over `ℚ`: `parameter ℚ 2 ^ 2`
equals `algebraMap ℚ⸨X⸩ (Level ℚ 2) (single 1 1)`, and `single (-1) 1 ∈ U_{-1}` maps into
`U_{-2} \ U_{-1}`. -/
theorem laurentLevel_rat_degTwo_witness :
    TauCeti.LaurentSeries.Level.parameter ℚ 2 ^ 2 =
        algebraMap ℚ⸨X⸩ (TauCeti.LaurentSeries.Level ℚ 2) (HahnSeries.single 1 1) ∧
      TauCeti.LaurentSeries.Level.ringEquivLaurentSeries ℚ 2
          (algebraMap ℚ⸨X⸩ (TauCeti.LaurentSeries.Level ℚ 2) (HahnSeries.single (-1) 1)) ∈
        TauCeti.LaurentSeries.lattice ℚ ℚ (-2) ∧
      TauCeti.LaurentSeries.Level.ringEquivLaurentSeries ℚ 2
          (algebraMap ℚ⸨X⸩ (TauCeti.LaurentSeries.Level ℚ 2) (HahnSeries.single (-1) 1)) ∉
        TauCeti.LaurentSeries.lattice ℚ ℚ (-1) := by
  refine ⟨TauCeti.LaurentSeries.Level.parameter_pow ℚ 2, ?_, ?_⟩
  · have h2 : ((2 : ℕ+) : ℤ) * (-1 : ℤ) = -2 := by norm_num
    rw [← h2, laurentLevel_frobeniusShift_compat]
    exact TauCeti.LaurentSeries.single_mem_lattice le_rfl 1
  · rw [TauCeti.LaurentSeries.Level.algebraMap_apply, LaurentSeries.expand_single]
    change HahnSeries.single (-2 : ℤ) (1 : ℚ) ∉ TauCeti.LaurentSeries.lattice ℚ ℚ (-1)
    rw [TauCeti.LaurentSeries.single_mem_lattice_iff]
    norm_num

end NonVacuityWitnesses

end RingTheory.DaggerKaehlerInterop
