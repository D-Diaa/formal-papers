/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Kaehler.Colimit
public import PaperLib.RingTheory.Kaehler.DeRham
public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Basic

import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Colimit.DirectLimit
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.HahnSeries.Derivation
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.ContinuousDerivation
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Map
import TauCeti.RingTheory.LaurentSeries.Level.KaehlerDifferential
import TauCeti.RingTheory.LaurentSeries.Primitive
import TauCeti.RingTheory.LaurentSeries.ResiduePairing
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# Laurent Series Residues, Continuous Kähler Differentials, and Exterior de Rham Colimits

This module establishes the interoperability bridge between:
- algebraic Kähler differentials `Ω[K⸨X⸩⁄K]` and continuous Kähler differentials
  `TauCeti.ContinuousKaehlerDifferential K` over formal Laurent series `K⸨X⸩`,
- the Tate formal residue functional `formalResidueContinuousKaehler` on
  `TauCeti.ContinuousKaehlerDifferential K`, its residue-pairing, parameter-substitution,
  exactness, and logarithmic-derivative formulas, and the characteristic-zero isomorphism
  `H^1_{cont, dR}(K⸨X⸩/K) ≃ₗ[K] K`,
- filtered-colimit compatibility of the algebraic exterior de Rham complex and cohomology across
  directed systems of commutative algebras, and
- concrete examples over `ℚ`, `ZMod 2`, and polynomial colimits.

## Main declarations

* `RingTheory.DaggerKaehlerInterop.algebraicToContinuousKaehlerComparison`: the universal
  `K⸨X⸩`-linear comparison map `Ω[K⸨X⸩⁄K] →ₗ[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K`,
  together with `algebraicToContinuousKaehler_comparison_eq_mk`, surjectivity, kernel
  characterization, factorization of continuous derivations, naturality under parameter
  substitution, and compatibility with degree-1 algebraic de Rham exterior differentiation.
* `RingTheory.DaggerKaehlerInterop.formalResidueContinuousKaehler`: the Tate formal residue
  `K`-linear functional `TauCeti.ContinuousKaehlerDifferential K →ₗ[K] K`, its residue-pairing
  identity, vanishing on `K⟦X⟧ • dX`, and general/coordinate-change substitution laws.
* `RingTheory.DaggerKaehlerInterop.formalResidue_exact_eq_zero`: vanishing of the formal residue
  on exact continuous differentials and algebraic pullbacks, together with the characteristic-zero
  exactness converse `formalResidue_eq_zero_iff_exact` and `continuousDeRhamH1Equiv`.
* `RingTheory.DaggerKaehlerInterop.formalResidue_dlog_eq_intValuation`: logarithmic derivative
  residue `Res(f⁻¹ df) = (f.order : K)` for `f ≠ 0`, unit, multiplicative, power, substitution,
  and valuation identities.
* `RingTheory.DaggerKaehlerInterop.kaehlerDeRham_colimit_functorialBridge`: filtered-colimit
  functoriality and commutativity of `KaehlerDifferential.deRhamDiff` and `DeRhamCohomology`
  along directed systems of commutative algebras, with colimit maps `deRhamColimitExteriorMap` and
  `deRhamColimitCohomologyMap`.
-/

public section

namespace RingTheory.DaggerKaehlerInterop

open Filter HahnSeries LaurentSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### 1. Algebraic-to-Continuous Kähler Comparison for Formal Laurent Series -/

section AlgebraicToContinuousKaehler

variable (K : Type*) [Field K]

/-- The universal `K⸨X⸩`-linear comparison homomorphism
`Ω[K⸨X⸩⁄K] →ₗ[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K` induced by the universal continuous
derivation `TauCeti.ContinuousKaehlerDifferential.D K`. -/
noncomputable def algebraicToContinuousKaehlerComparison :
    Ω[K⸨X⸩⁄K] →ₗ[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K :=
  (TauCeti.ContinuousKaehlerDifferential.D K).liftKaehlerDifferential

/-- Evaluating `algebraicToContinuousKaehlerComparison K` on `KaehlerDifferential.D K K⸨X⸩ f`
yields `TauCeti.ContinuousKaehlerDifferential.D K f`. -/
@[simp]
theorem algebraicToContinuousKaehler_comparison_D (f : K⸨X⸩) :
    algebraicToContinuousKaehlerComparison K (KaehlerDifferential.D K K⸨X⸩ f) =
      TauCeti.ContinuousKaehlerDifferential.D K f :=
  (TauCeti.ContinuousKaehlerDifferential.D K).liftKaehlerDifferential_comp_D f

/-- The universal comparison map agrees with `TauCeti.ContinuousKaehlerDifferential.mk`. -/
theorem algebraicToContinuousKaehler_comparison_eq_mk :
    algebraicToContinuousKaehlerComparison K = TauCeti.ContinuousKaehlerDifferential.mk K := by
  refine Derivation.liftKaehlerDifferential_unique _ _ ?_
  ext f
  change algebraicToContinuousKaehlerComparison K (KaehlerDifferential.D K K⸨X⸩ f) =
    TauCeti.ContinuousKaehlerDifferential.mk K (KaehlerDifferential.D K K⸨X⸩ f)
  rw [algebraicToContinuousKaehler_comparison_D, TauCeti.ContinuousKaehlerDifferential.D_apply]

/-- Evaluating `algebraicToContinuousKaehlerComparison K` agrees pointwise with `mk K`. -/
theorem algebraicToContinuousKaehler_comparison_apply (ω : Ω[K⸨X⸩⁄K]) :
    algebraicToContinuousKaehlerComparison K ω = TauCeti.ContinuousKaehlerDifferential.mk K ω := by
  rw [algebraicToContinuousKaehler_comparison_eq_mk]

/-- The algebraic-to-continuous comparison map `algebraicToContinuousKaehlerComparison K` is
surjective. -/
theorem algebraicToContinuousKaehler_comparison_surjective :
    Function.Surjective (algebraicToContinuousKaehlerComparison K) := by
  rw [algebraicToContinuousKaehler_comparison_eq_mk]
  exact TauCeti.ContinuousKaehlerDifferential.mk_surjective K

/-- Universal comparison summary: `algebraicToContinuousKaehlerComparison K` equals `mk K`,
intertwines `KaehlerDifferential.D` with `TauCeti.ContinuousKaehlerDifferential.D`, and is
surjective onto `TauCeti.ContinuousKaehlerDifferential K`. -/
theorem algebraicToContinuousKaehler_comparison :
    algebraicToContinuousKaehlerComparison K = TauCeti.ContinuousKaehlerDifferential.mk K ∧
      (∀ f : K⸨X⸩, algebraicToContinuousKaehlerComparison K (KaehlerDifferential.D K K⸨X⸩ f) =
        TauCeti.ContinuousKaehlerDifferential.D K f) ∧
      Function.Surjective (algebraicToContinuousKaehlerComparison K) :=
  ⟨algebraicToContinuousKaehler_comparison_eq_mk K,
    algebraicToContinuousKaehler_comparison_D K,
    algebraicToContinuousKaehler_comparison_surjective K⟩

/-- Kernel characterization of `algebraicToContinuousKaehlerComparison K`: an algebraic
differential `ω` lies in the kernel iff `equivLaurentSeries K (comparison K ω) = 0`, equivalently
`(TauCeti.laurentSeriesDerivation K).liftKaehlerDifferential ω = 0`. -/
theorem algebraicToContinuousKaehler_comparison_eq_zero_iff (ω : Ω[K⸨X⸩⁄K]) :
    algebraicToContinuousKaehlerComparison K ω = 0 ↔
      TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K
        (algebraicToContinuousKaehlerComparison K ω) = 0 := by
  rw [(TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).map_eq_zero_iff]

/-- Kernel characterization of `algebraicToContinuousKaehlerComparison K` via the formal
Laurent derivation lift. -/
theorem algebraicToContinuousKaehler_mem_ker_iff (ω : Ω[K⸨X⸩⁄K]) :
    ω ∈ LinearMap.ker (algebraicToContinuousKaehlerComparison K) ↔
      (TauCeti.laurentSeriesDerivation K).liftKaehlerDifferential ω = 0 := by
  rw [LinearMap.mem_ker, algebraicToContinuousKaehler_comparison_apply,
    TauCeti.ContinuousKaehlerDifferential.mk_eq_zero_iff]

variable {K}

/-- Universal factorization of any continuous `K`-derivation `δ : Derivation K K⸨X⸩ M` into a
Hausdorff `K⸨X⸩`-module with continuous scalar multiplication through
`algebraicToContinuousKaehlerComparison K`: the algebraic lift `δ.liftKaehlerDifferential`
factors as `(TauCeti.ContinuousKaehlerDifferential.lift δ hδ) ∘ₗ comparison K`. -/
theorem algebraicToContinuousKaehler_lift_comp_comparison
    {M : Type*} [AddCommGroup M] [Module K⸨X⸩ M] [Module K M]
    [IsScalarTower K K⸨X⸩ M] [TopologicalSpace M] [ContinuousSMul K⸨X⸩ M] [T2Space M]
    (δ : Derivation K K⸨X⸩ M) (hδ : Continuous δ) :
    (TauCeti.ContinuousKaehlerDifferential.lift δ hδ).comp
        (algebraicToContinuousKaehlerComparison K) =
      δ.liftKaehlerDifferential :=
  LinearMap.ext fun ω ↦ by
    rw [LinearMap.comp_apply, algebraicToContinuousKaehler_comparison_apply,
      TauCeti.ContinuousKaehlerDifferential.lift_mk]

/-- Pointwise factorization of `δ.liftKaehlerDifferential` through
`algebraicToContinuousKaehlerComparison K` for a continuous derivation `δ`. -/
theorem algebraicToContinuousKaehler_lift_comparison_apply
    {M : Type*} [AddCommGroup M] [Module K⸨X⸩ M] [Module K M]
    [IsScalarTower K K⸨X⸩ M] [TopologicalSpace M] [ContinuousSMul K⸨X⸩ M] [T2Space M]
    (δ : Derivation K K⸨X⸩ M) (hδ : Continuous δ) (ω : Ω[K⸨X⸩⁄K]) :
    TauCeti.ContinuousKaehlerDifferential.lift δ hδ
        (algebraicToContinuousKaehlerComparison K ω) =
      δ.liftKaehlerDifferential ω := by
  rw [algebraicToContinuousKaehler_comparison_apply,
    TauCeti.ContinuousKaehlerDifferential.lift_mk]

/-- Naturality of `algebraicToContinuousKaehlerComparison` under parameter substitution
`substAlgHom hφ hφ₀ : K⸨X⸩ →ₐ[K] K⸨X⸩`: substituting on `Ω[K⸨X⸩⁄K]` via
`KaehlerDifferential.mapSemilinear` intertwines `comparison K` with
`TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀`. -/
theorem algebraicToContinuousKaehler_comparison_mapSemilinear_subst
    {φ : K⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (ω : Ω[K⸨X⸩⁄K]) :
    algebraicToContinuousKaehlerComparison K
        (KaehlerDifferential.mapSemilinear
          (TauCeti.LaurentSeries.substAlgHom hφ hφ₀) ω) =
      TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀
        (algebraicToContinuousKaehlerComparison K ω) := by
  induction (KaehlerDifferential.span_range_derivation K K⸨X⸩ ▸ Submodule.mem_top :
      ω ∈ Submodule.span K⸨X⸩ (Set.range (KaehlerDifferential.D K K⸨X⸩)))
      using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨f, rfl⟩ := hω
    rw [KaehlerDifferential.mapSemilinear_D, algebraicToContinuousKaehler_comparison_D,
      algebraicToContinuousKaehler_comparison_D,
      TauCeti.ContinuousKaehlerDifferential.subst_D]
  | zero => simp only [map_zero]
  | add ω₁ ω₂ _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | smul a ω _ ih =>
    rw [KaehlerDifferential.mapSemilinear_smul, map_smul,
      algebraicToContinuousKaehler_comparison_apply,
      algebraicToContinuousKaehler_comparison_apply, map_smul]
    have hsmul : TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀
        (a • TauCeti.ContinuousKaehlerDifferential.mk K ω) =
        TauCeti.LaurentSeries.substAlgHom hφ hφ₀ a •
          TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀
            (TauCeti.ContinuousKaehlerDifferential.mk K ω) :=
      (TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀).map_smulₛₗ a _
    rw [hsmul, ← algebraicToContinuousKaehler_comparison_apply, ih,
      ← algebraicToContinuousKaehler_comparison_apply]

/-- Compatibility of `algebraicToContinuousKaehlerComparison K` with algebraic de Rham exact
`1`-forms: for `f : K⸨X⸩`, `KaehlerDifferential.deRhamDiff K K⸨X⸩ (algebraMap K⸨X⸩ _ f)` equals
`ExteriorAlgebra.ι K⸨X⸩ (KaehlerDifferential.D K K⸨X⸩ f)`, whose image under
`algebraicToContinuousKaehlerComparison K` is `TauCeti.ContinuousKaehlerDifferential.D K f` and
satisfies `equivLaurentSeries K (comparison K ω) = LaurentSeries.derivative K f`. -/
theorem algebraicToContinuousKaehler_deRhamDiff_algebraMap_compat (f : K⸨X⸩) :
    KaehlerDifferential.deRhamDiff K K⸨X⸩
        (algebraMap K⸨X⸩ (ExteriorAlgebra K⸨X⸩ Ω[K⸨X⸩⁄K]) f) =
      ExteriorAlgebra.ι K⸨X⸩ (KaehlerDifferential.D K K⸨X⸩ f) ∧
      TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K
        (algebraicToContinuousKaehlerComparison K (KaehlerDifferential.D K K⸨X⸩ f)) =
        LaurentSeries.derivative K f := by
  refine ⟨KaehlerDifferential.deRhamDiff_algebraMap f, ?_⟩
  rw [algebraicToContinuousKaehler_comparison_D,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D]

end AlgebraicToContinuousKaehler

/-! ### 2. Tate Formal Residue on Continuous Kähler Differentials -/

section FormalResidue

variable (K : Type*) [Field K]

/-- The Tate formal residue `K`-linear functional on continuous Kähler differentials
`TauCeti.ContinuousKaehlerDifferential K →ₗ[K] K`, sending `ω` to the `X⁻¹`-coefficient of
`TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K ω`. -/
@[expose] noncomputable def formalResidueContinuousKaehler :
    TauCeti.ContinuousKaehlerDifferential K →ₗ[K] K :=
  (HahnSeries.coeff.linearMap (-1 : ℤ)).comp
    ((TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).toLinearMap.restrictScalars K)

/-- Evaluative formula for `formalResidueContinuousKaehler K ω`. -/
@[simp]
theorem formalResidue_continuousKaehler_apply (ω : TauCeti.ContinuousKaehlerDifferential K) :
    formalResidueContinuousKaehler K ω =
      (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K ω).coeff (-1) :=
  rfl

/-- Formal residue of `f • D K (single 1 1)` (`f dX`) is `f.coeff (-1)`. -/
theorem formalResidue_smul_D_single_one (f : K⸨X⸩) :
    formalResidueContinuousKaehler K
        (f • TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1)) =
      f.coeff (-1) := by
  rw [formalResidue_continuousKaehler_apply,
    ← TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Formal residue of `single n c • D K (single 1 1)` (`c X^n dX`) is `c` if `n = -1` and `0`
otherwise. -/
theorem formalResidue_single_smul_D_single_one (n : ℤ) (c : K) :
    formalResidueContinuousKaehler K
        (HahnSeries.single n c •
          TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1)) =
      if n = -1 then c else 0 := by
  rw [formalResidue_smul_D_single_one, HahnSeries.coeff_single]
  simp only [eq_comm]

/-- The formal residue functional `formalResidueContinuousKaehler K` is surjective onto `K`. -/
theorem formalResidue_surjective :
    Function.Surjective (formalResidueContinuousKaehler K) := by
  intro c
  refine ⟨HahnSeries.single (-1) c •
    TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1), ?_⟩
  rw [formalResidue_smul_D_single_one, HahnSeries.coeff_single_same]

/-- Regular `1`-forms `f • D K (single 1 1)` with `f ∈ K⟦X⟧` have vanishing formal residue. -/
theorem formalResidue_coe_powerSeries_smul_D_single_one (f : K⟦X⟧) :
    formalResidueContinuousKaehler K
        ((f : K⸨X⸩) • TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1)) = 0 := by
  rw [formalResidue_smul_D_single_one, PowerSeries.coeff_coe]
  simp

/-- For any `f, g : K⸨X⸩`,
`formalResidueContinuousKaehler K (f • D K g) = (f * LaurentSeries.derivative K g).coeff (-1)`,
agreeing with `LaurentSeries.residuePairing K f g`. -/
theorem formalResidue_smul_D (f g : K⸨X⸩) :
    formalResidueContinuousKaehler K (f • TauCeti.ContinuousKaehlerDifferential.D K g) =
      (f * LaurentSeries.derivative K g).coeff (-1) := by
  rw [formalResidue_continuousKaehler_apply, map_smul,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D, smul_eq_mul]

/-- General ramified substitution scaling law: for any nonzero power series `φ : K⟦X⟧` with
`constantCoeff φ = 0`, `Res(subst hφ hφ₀ ω) = φ.order.toNat • Res(ω)`. -/
theorem formalResidue_subst {φ : K⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (ω : TauCeti.ContinuousKaehlerDifferential K) :
    formalResidueContinuousKaehler K (TauCeti.ContinuousKaehlerDifferential.subst hφ hφ₀ ω) =
      φ.order.toNat • formalResidueContinuousKaehler K ω := by
  rw [formalResidue_continuousKaehler_apply, formalResidue_continuousKaehler_apply,
    TauCeti.ContinuousKaehlerDifferential.coeff_neg_one_equivLaurentSeries_subst]

/-- Uniformizer-change invariance of the formal residue: for any formal coordinate
`φ : TauCeti.FormalCoordinate K`, `Res(substEquiv φ ω) = Res(ω)`. -/
theorem formalResidue_substEquiv (φ : TauCeti.FormalCoordinate K)
    (ω : TauCeti.ContinuousKaehlerDifferential K) :
    formalResidueContinuousKaehler K
        (TauCeti.ContinuousKaehlerDifferential.substEquiv φ ω) =
      formalResidueContinuousKaehler K ω := by
  rw [formalResidue_continuousKaehler_apply, formalResidue_continuousKaehler_apply,
    TauCeti.ContinuousKaehlerDifferential.coeff_neg_one_equivLaurentSeries_substEquiv]

/-- Characterization of the Tate formal residue on continuous Kähler differentials:
`formalResidueContinuousKaehler K` evaluates `f • D K (single 1 1)` to `f.coeff (-1)`, is
surjective onto `K`, and is invariant under formal coordinate changes `substEquiv φ`. -/
theorem formalResidue_continuousKaehler :
    (∀ f : K⸨X⸩, formalResidueContinuousKaehler K
        (f • TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1)) = f.coeff (-1)) ∧
      Function.Surjective (formalResidueContinuousKaehler K) ∧
      (∀ (φ : TauCeti.FormalCoordinate K)
          (ω : TauCeti.ContinuousKaehlerDifferential K),
        formalResidueContinuousKaehler K
            (TauCeti.ContinuousKaehlerDifferential.substEquiv φ ω) =
          formalResidueContinuousKaehler K ω) :=
  ⟨formalResidue_smul_D_single_one K, formalResidue_surjective K, formalResidue_substEquiv K⟩

end FormalResidue

/-! ### 3. Vanishing on Exact Differentials and Characteristic-Zero Exactness -/

section ExactnessAndCohomology

variable (K : Type*) [Field K]

/-- The `K`-linear submodule of exact continuous differentials
`LinearMap.range (TauCeti.ContinuousKaehlerDifferential.D K).toLinearMap`. -/
@[expose] noncomputable def continuousDeRhamExactSubmodule :
    Submodule K (TauCeti.ContinuousKaehlerDifferential K) :=
  @LinearMap.range K K K⸨X⸩ (TauCeti.ContinuousKaehlerDifferential K) _ _ _ _
    Algebra.toModule _ (RingHom.id K) _ (TauCeti.ContinuousKaehlerDifferential.D K).toLinearMap

/-- Membership in `continuousDeRhamExactSubmodule K` is exactness `∃ f : K⸨X⸩, D K f = ω`. -/
@[simp]
theorem continuousDeRham_mem_exactSubmodule_iff
    (ω : TauCeti.ContinuousKaehlerDifferential K) :
    ω ∈ continuousDeRhamExactSubmodule K ↔
      ∃ f : K⸨X⸩, TauCeti.ContinuousKaehlerDifferential.D K f = ω :=
  @LinearMap.mem_range K K K⸨X⸩ (TauCeti.ContinuousKaehlerDifferential K) _ _ _ _
    Algebra.toModule _ (RingHom.id K) _
    (TauCeti.ContinuousKaehlerDifferential.D K).toLinearMap ω

/-- Vanishing of the formal residue on exact continuous differentials: for any field `K` and
`f : K⸨X⸩`, `formalResidueContinuousKaehler K (TauCeti.ContinuousKaehlerDifferential.D K f) =
  0`. -/
theorem formalResidue_exact_eq_zero (f : K⸨X⸩) :
    formalResidueContinuousKaehler K (TauCeti.ContinuousKaehlerDifferential.D K f) = 0 := by
  rw [formalResidue_continuousKaehler_apply,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D,
    LaurentSeries.coeff_neg_one_derivative]

/-- Algebraic pullback version of exact residue vanishing: for any `f : K⸨X⸩`,
`formalResidueContinuousKaehler K (comparison K (KaehlerDifferential.D K K⸨X⸩ f)) = 0`. -/
theorem formalResidue_comparison_D_eq_zero (f : K⸨X⸩) :
    formalResidueContinuousKaehler K
        (algebraicToContinuousKaehlerComparison K (KaehlerDifferential.D K K⸨X⸩ f)) = 0 := by
  rw [algebraicToContinuousKaehler_comparison_D, formalResidue_exact_eq_zero]

/-- The exact continuous differentials are contained in the kernel of
`formalResidueContinuousKaehler K` over any field `K`. -/
theorem continuousDeRham_exactSubmodule_le_ker_formalResidue :
    continuousDeRhamExactSubmodule K ≤
      LinearMap.ker (formalResidueContinuousKaehler K) := by
  rintro ω hω
  rw [continuousDeRham_mem_exactSubmodule_iff] at hω
  obtain ⟨f, rfl⟩ := hω
  exact formalResidue_exact_eq_zero K f

section CharZero

variable [CharZero K]

/-- Over a field `K` of characteristic zero, a continuous differential `ω` has vanishing formal
residue if and only if it is exact (`ω = D K f` for some `f : K⸨X⸩`). -/
theorem formalResidue_eq_zero_iff_exact (ω : TauCeti.ContinuousKaehlerDifferential K) :
    formalResidueContinuousKaehler K ω = 0 ↔
      ∃ f : K⸨X⸩, TauCeti.ContinuousKaehlerDifferential.D K f = ω := by
  constructor
  · intro hω
    rw [formalResidue_continuousKaehler_apply] at hω
    refine ⟨TauCeti.laurentSeriesPrimitive K
      (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K ω), ?_⟩
    apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
    rw [TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D,
      TauCeti.derivative_laurentSeriesPrimitive_of_coeff_neg_one_eq_zero K hω]
  · rintro ⟨f, rfl⟩
    exact formalResidue_exact_eq_zero K f

/-- Over a field `K` of characteristic zero, `continuousDeRhamExactSubmodule K` equals
`LinearMap.ker (formalResidueContinuousKaehler K)`. -/
theorem continuousDeRham_exactSubmodule_eq_ker_formalResidue :
    continuousDeRhamExactSubmodule K =
      LinearMap.ker (formalResidueContinuousKaehler K) := by
  ext ω
  rw [continuousDeRham_mem_exactSubmodule_iff, LinearMap.mem_ker,
    formalResidue_eq_zero_iff_exact]

/-- First continuous de Rham cohomology isomorphism in characteristic zero:
`H^1_{cont, dR}(K⸨X⸩/K) := Ω¹_{cont}(K⸨X⸩/K) ⧸ range(D K) ≃ₗ[K] K`, induced by
`formalResidueContinuousKaehler K`. -/
noncomputable def continuousDeRhamH1Equiv :
    (TauCeti.ContinuousKaehlerDifferential K ⧸ continuousDeRhamExactSubmodule K) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (continuousDeRham_exactSubmodule_eq_ker_formalResidue K)).trans
    ((formalResidueContinuousKaehler K).quotKerEquivOfSurjective
      (formalResidue_surjective K))

/-- Evaluating `continuousDeRhamH1Equiv K` on a quotient class `Submodule.Quotient.mk ω` yields
`formalResidueContinuousKaehler K ω`. -/
@[simp]
theorem continuousDeRham_h1Equiv_mk (ω : TauCeti.ContinuousKaehlerDifferential K) :
    continuousDeRhamH1Equiv K (Submodule.Quotient.mk ω) =
      formalResidueContinuousKaehler K ω := by
  change (((continuousDeRhamExactSubmodule K).quotEquivOfEq _
      (continuousDeRham_exactSubmodule_eq_ker_formalResidue K)).trans
    ((formalResidueContinuousKaehler K).quotKerEquivOfSurjective
      (formalResidue_surjective K))) (Submodule.Quotient.mk ω) = _
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Evaluating the inverse `(continuousDeRhamH1Equiv K).symm` on `c : K` yields the class of
`single (-1) c • D K (single 1 1)`. -/
@[simp]
theorem continuousDeRham_h1Equiv_symm_apply (c : K) :
    (continuousDeRhamH1Equiv K).symm c =
      Submodule.Quotient.mk
        (HahnSeries.single (-1) c •
          TauCeti.ContinuousKaehlerDifferential.D K (HahnSeries.single 1 1)) := by
  apply (continuousDeRhamH1Equiv K).injective
  rw [LinearEquiv.apply_symm_apply, continuousDeRham_h1Equiv_mk,
    formalResidue_smul_D_single_one, HahnSeries.coeff_single_same]

/-- Over a field `K` of characteristic zero, the first continuous de Rham cohomology space has
`K`-dimension `1`. -/
theorem continuousDeRham_h1_finrank :
    Module.finrank K
        (TauCeti.ContinuousKaehlerDifferential K ⧸ continuousDeRhamExactSubmodule K) = 1 :=
  (continuousDeRhamH1Equiv K).finrank_eq.trans (Module.finrank_self K)

end CharZero

end ExactnessAndCohomology

/-! ### 4. Logarithmic Derivative Residue and Valuation Formula -/

section LogarithmicDerivative

variable (K : Type*) [Field K]

/-- Logarithmic derivative residue equals integer order/valuation: for any field `K` and nonzero
`f : K⸨X⸩`, `formalResidueContinuousKaehler K (f⁻¹ • D K f) = (f.order : K)`.
The hypothesis `f ≠ 0` is kept for mathematical clarity (the equality holds at `f = 0` only via the
junk values `0⁻¹ = 0` and `(0 : K⸨X⸩).order = 0`). -/
theorem formalResidue_dlog_eq_intValuation {f : K⸨X⸩} (_hf : f ≠ 0) :
    formalResidueContinuousKaehler K
        (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) =
      (f.order : K) := by
  rw [formalResidue_smul_D, mul_comm, LaurentSeries.coeff_neg_one_derivative_mul_inv]

/-- Unit version of the logarithmic derivative residue formula: for `u : (K⸨X⸩)ˣ`,
`Res((u⁻¹ : K⸨X⸩) • D K u) = ((u : K⸨X⸩).order : K)`. -/
theorem formalResidue_dlog_units (u : (K⸨X⸩)ˣ) :
    formalResidueContinuousKaehler K
        (((u⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) •
          TauCeti.ContinuousKaehlerDifferential.D K (u : K⸨X⸩)) =
      ((u : K⸨X⸩).order : K) := by
  rw [Units.val_inv_eq_inv_val]
  exact formalResidue_dlog_eq_intValuation K u.ne_zero

/-- Multiplicative-to-additive homomorphism property of logarithmic derivatives in
`TauCeti.ContinuousKaehlerDifferential K`: for nonzero `f, g : K⸨X⸩`,
`(f * g)⁻¹ • D K (f * g) = f⁻¹ • D K f + g⁻¹ • D K g`. -/
theorem continuousDeRham_dlog_mul {f g : K⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g)⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K (f * g) =
      f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f +
        g⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K g := by
  rw [Derivation.leibniz, mul_inv, smul_add,
    add_comm ((f⁻¹ * g⁻¹) • (f • TauCeti.ContinuousKaehlerDifferential.D K g)),
    smul_smul, smul_smul]
  congr 1 <;> congr 1
  · rw [mul_assoc, inv_mul_cancel₀ hg, mul_one]
  · rw [mul_right_comm f⁻¹ g⁻¹ f, inv_mul_cancel₀ hf, one_mul]

/-- Multiplicative-to-additive residue law for logarithmic derivatives: for nonzero `f, g : K⸨X⸩`,
`Res((f * g)⁻¹ • D K (f * g)) = Res(f⁻¹ • D K f) + Res(g⁻¹ • D K g)`. -/
theorem formalResidue_dlog_mul {f g : K⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) :
    formalResidueContinuousKaehler K
        ((f * g)⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K (f * g)) =
      formalResidueContinuousKaehler K (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) +
        formalResidueContinuousKaehler K (g⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K g) := by
  rw [continuousDeRham_dlog_mul K hf hg, map_add]

/-- Natural-number power law for logarithmic derivative residues: for nonzero `f : K⸨X⸩` and
`n : ℕ`, `Res((f ^ n)⁻¹ • D K (f ^ n)) = n • Res(f⁻¹ • D K f)`. -/
theorem formalResidue_dlog_pow {f : K⸨X⸩} (hf : f ≠ 0) (n : ℕ) :
    formalResidueContinuousKaehler K
        ((f ^ n)⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K (f ^ n)) =
      n • formalResidueContinuousKaehler K
        (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, formalResidue_dlog_mul K (pow_ne_zero m hf) hf, ih, succ_nsmul]

/-- Integer power law for logarithmic derivative residues: for nonzero `f : K⸨X⸩` and `n : ℤ`,
`Res((f ^ n)⁻¹ • D K (f ^ n)) = n • Res(f⁻¹ • D K f)`. -/
theorem formalResidue_dlog_zpow {f : K⸨X⸩} (hf : f ≠ 0) (n : ℤ) :
    formalResidueContinuousKaehler K
        ((f ^ n)⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K (f ^ n)) =
      n • formalResidueContinuousKaehler K
        (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) := by
  rcases n with m | m
  · simpa using formalResidue_dlog_pow K hf m
  · have hpow : f ^ Int.negSucc m = (f ^ (m + 1))⁻¹ := zpow_negSucc f m
    have hinv : (f ^ (m + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero (m + 1) hf)
    have hmul := formalResidue_dlog_mul K hinv (pow_ne_zero (m + 1) hf)
    rw [inv_mul_cancel₀ (pow_ne_zero (m + 1) hf), inv_one, Derivation.map_one_eq_zero, smul_zero,
      map_zero, formalResidue_dlog_pow K hf (m + 1)] at hmul
    have hneg : formalResidueContinuousKaehler K
        ((f ^ (m + 1))⁻¹⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K (f ^ (m + 1))⁻¹) =
        -((m + 1 : ℕ) • formalResidueContinuousKaehler K
          (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f)) :=
      eq_neg_of_add_eq_zero_left hmul.symm
    rw [hpow, hneg, Int.negSucc_eq, neg_smul]
    norm_cast

/-- Uniformizer-change invariance of logarithmic derivative residues: for any formal coordinate
`φ : TauCeti.FormalCoordinate K` and nonzero `f : K⸨X⸩`, substituting `φ` preserves the
logarithmic derivative residue. The hypothesis `f ≠ 0` is kept for mathematical clarity (the
equality holds at `f = 0` only via the junk value `0⁻¹ = 0`). -/
theorem formalResidue_dlog_substEquiv (φ : TauCeti.FormalCoordinate K)
    {f : K⸨X⸩} (_hf : f ≠ 0) :
    formalResidueContinuousKaehler K
        ((TauCeti.LaurentSeries.substAlgEquiv φ f)⁻¹ •
          TauCeti.ContinuousKaehlerDifferential.D K
            (TauCeti.LaurentSeries.substAlgEquiv φ f)) =
      formalResidueContinuousKaehler K (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) := by
  have hcoe : (TauCeti.LaurentSeries.substAlgEquiv φ) f =
      TauCeti.LaurentSeries.substAlgHom φ.constantCoeff_toPowerSeries
        φ.toPowerSeries_ne_zero f := by
    rw [TauCeti.LaurentSeries.coe_substAlgEquiv]
  have hsub : ((TauCeti.LaurentSeries.substAlgEquiv φ f)⁻¹ •
        TauCeti.ContinuousKaehlerDifferential.D K
          (TauCeti.LaurentSeries.substAlgEquiv φ f)) =
      TauCeti.ContinuousKaehlerDifferential.substEquiv φ
        (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) := by
    rw [TauCeti.ContinuousKaehlerDifferential.substEquiv_apply, map_smulₛₗ, RingHom.coe_coe,
      hcoe, map_inv₀, TauCeti.ContinuousKaehlerDifferential.subst_D]
  rw [hsub, formalResidue_substEquiv]

/-- Explicit valuation and logarithmic derivative residue relation: for any nonzero `f : K⸨X⸩`,
`Valued.v f = WithZero.exp (-f.order)` and
`formalResidueContinuousKaehler K (f⁻¹ • D K f) = (f.order : K)`. -/
theorem formalResidue_dlog_and_valuation {f : K⸨X⸩} (hf : f ≠ 0) :
    Valued.v f = WithZero.exp (-f.order) ∧
      formalResidueContinuousKaehler K
          (f⁻¹ • TauCeti.ContinuousKaehlerDifferential.D K f) =
        (f.order : K) :=
  ⟨TauCeti.LaurentSeries.valuation_eq_exp_neg_order hf,
    formalResidue_dlog_eq_intValuation K hf⟩

end LogarithmicDerivative

/-! ### 5. Filtered-Colimit Compatibility of Algebraic Exterior de Rham Complex -/

section DeRhamColimitBridge

section ColimitCommutativity

variable {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  {f : ∀ i j, i ≤ j → A i →ₐ[R] A j} [DirectedSystem A (fun i j h ↦ f i j h)]

/-- Filtered-colimit compatibility of algebraic exterior de Rham differentials: for `hij : i ≤ j`
and `x : ExteriorAlgebra (A i) Ω[A i⁄R]`, pushing forward to `A j` via `mapExterior (f i j hij)`,
applying `deRhamDiff R (A j)`, and pushing forward to `DirectLimit A f` equals applying
`deRhamDiff R (DirectLimit A f)` to the image of `x` in `DirectLimit A f`. -/
theorem kaehlerDeRham_colimit_functorialBridge
    {i j : ι} (hij : i ≤ j) (x : ExteriorAlgebra (A i) Ω[A i⁄R]) :
    KaehlerDifferential.mapExterior (_root_.DirectLimit.Algebra.of A f j)
        (KaehlerDifferential.deRhamDiff R (A j)
          (KaehlerDifferential.mapExterior (f i j hij) x)) =
      KaehlerDifferential.deRhamDiff R (_root_.DirectLimit A f)
        (KaehlerDifferential.mapExterior (_root_.DirectLimit.Algebra.of A f i) x) := by
  rw [← KaehlerDifferential.mapExterior_deRhamDiff,
    ← KaehlerDifferential.mapExterior_comp_apply,
    TauCeti.DirectLimit.Algebra.of_comp_f,
    KaehlerDifferential.mapExterior_deRhamDiff]

end ColimitCommutativity

section StageTransitions

variable (R : Type*) [CommRing R] {ι : Type*} [Preorder ι]
  (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (f : ∀ i j, i ≤ j → A i →ₐ[R] A j)

/-- Stagewise transition map on exterior algebras `ExteriorAlgebra (A i) Ω[A i⁄R] →ₗ[R]
ExteriorAlgebra (A j) Ω[A j⁄R]` along `hij : i ≤ j`. -/
@[expose] noncomputable def deRhamColimitExteriorTransition (i j : ι) (hij : i ≤ j) :
    ExteriorAlgebra (A i) Ω[A i⁄R] →ₗ[R] ExteriorAlgebra (A j) Ω[A j⁄R] :=
  (KaehlerDifferential.mapExterior (f i j hij)).toLinearMap

/-- Evaluation of `deRhamColimitExteriorTransition`. -/
@[simp]
theorem deRhamColimit_exteriorTransition_apply (i j : ι) (hij : i ≤ j)
    (x : ExteriorAlgebra (A i) Ω[A i⁄R]) :
    deRhamColimitExteriorTransition R A f i j hij x =
      KaehlerDifferential.mapExterior (f i j hij) x :=
  rfl

/-- Intertwining of `deRhamColimitExteriorTransition` with
`KaehlerDifferential.DirectLimit.transitionMap` on degree-1 forms `ExteriorAlgebra.ι (A i) ω`. -/
theorem deRhamColimit_exteriorTransition_ι (i j : ι) (hij : i ≤ j) (ω : Ω[A i⁄R]) :
    deRhamColimitExteriorTransition R A f i j hij (ExteriorAlgebra.ι (A i) ω) =
      ExteriorAlgebra.ι (A j) (KaehlerDifferential.DirectLimit.transitionMap R A f i j hij ω) :=
  KaehlerDifferential.mapExterior_ι (f i j hij) ω

/-- Stagewise transition map on graded exterior powers `↥(⋀[A i]^p Ω[A i⁄R]) →ₗ[R]
↥(⋀[A j]^p Ω[A j⁄R])`. -/
@[expose] noncomputable def deRhamColimitGradedTransition (p : ℕ) (i j : ι) (hij : i ≤ j) :
    ↥(⋀[A i]^p Ω[A i⁄R]) →ₗ[R] ↥(⋀[A j]^p Ω[A j⁄R]) :=
  KaehlerDifferential.mapExteriorGraded (f i j hij) p

/-- Evaluation of `deRhamColimitGradedTransition`. -/
@[simp]
theorem deRhamColimit_gradedTransition_apply (p : ℕ) (i j : ι) (hij : i ≤ j)
    (x : ↥(⋀[A i]^p Ω[A i⁄R])) :
    deRhamColimitGradedTransition R A f p i j hij x =
      KaehlerDifferential.mapExteriorGraded (f i j hij) p x :=
  rfl

/-- Stagewise transition map on algebraic de Rham cohomology
`DeRhamCohomology R (A i) p →ₗ[R] DeRhamCohomology R (A j) p`. -/
@[expose] noncomputable def deRhamColimitCohomologyTransition (p : ℕ) (i j : ι) (hij : i ≤ j) :
    KaehlerDifferential.DeRhamCohomology R (A i) p →ₗ[R]
      KaehlerDifferential.DeRhamCohomology R (A j) p :=
  KaehlerDifferential.mapDeRhamCohomology (f i j hij) p

/-- Evaluation of `deRhamColimitCohomologyTransition`. -/
@[simp]
theorem deRhamColimit_cohomologyTransition_apply (p : ℕ) (i j : ι) (hij : i ≤ j)
    (c : KaehlerDifferential.DeRhamCohomology R (A i) p) :
    deRhamColimitCohomologyTransition R A f p i j hij c =
      KaehlerDifferential.mapDeRhamCohomology (f i j hij) p c :=
  rfl

section DirectedSystemLaws

variable [DirectedSystem A (fun i j h ↦ f i j h)]

/-- Reflexive transition on exterior algebras is the identity. -/
theorem deRhamColimit_exteriorTransition_self (i : ι) :
    deRhamColimitExteriorTransition R A f i i le_rfl = LinearMap.id := by
  ext1 x
  have hf : f i i le_rfl = AlgHom.id R (A i) := AlgHom.ext fun a ↦ DirectedSystem.map_self' f a
  rw [deRhamColimit_exteriorTransition_apply, hf, KaehlerDifferential.mapExterior_id_apply,
    LinearMap.id_apply]

/-- Composition of transition maps on exterior algebras. -/
theorem deRhamColimit_exteriorTransition_comp {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (deRhamColimitExteriorTransition R A f j k hjk).comp
        (deRhamColimitExteriorTransition R A f i j hij) =
      deRhamColimitExteriorTransition R A f i k (hij.trans hjk) := by
  ext1 x
  have hf : (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
    AlgHom.ext fun a ↦ DirectedSystem.map_map' f hij hjk a
  rw [LinearMap.comp_apply, deRhamColimit_exteriorTransition_apply,
    deRhamColimit_exteriorTransition_apply, deRhamColimit_exteriorTransition_apply,
    ← KaehlerDifferential.mapExterior_comp_apply, hf]

/-- Directed system of exterior algebras `(ExteriorAlgebra (A i) Ω[A i⁄R])` along `f`. -/
noncomputable instance deRhamColimit_instDirectedSystemExterior :
    DirectedSystem (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R])
      (fun i j h ↦ deRhamColimitExteriorTransition R A f i j h) where
  map_self i x := DFunLike.congr_fun (deRhamColimit_exteriorTransition_self R A f i) x
  map_map := fun {_ _ _} hij hjk x ↦
    DFunLike.congr_fun (deRhamColimit_exteriorTransition_comp R A f hij hjk) x

/-- Reflexive transition on graded exterior powers is the identity. -/
theorem deRhamColimit_gradedTransition_self (p : ℕ) (i : ι) :
    deRhamColimitGradedTransition R A f p i i le_rfl = LinearMap.id := by
  ext1 x
  apply Subtype.ext
  exact DFunLike.congr_fun (deRhamColimit_exteriorTransition_self R A f i) x.1

/-- Composition of transition maps on graded exterior powers. -/
theorem deRhamColimit_gradedTransition_comp (p : ℕ) {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (deRhamColimitGradedTransition R A f p j k hjk).comp
        (deRhamColimitGradedTransition R A f p i j hij) =
      deRhamColimitGradedTransition R A f p i k (hij.trans hjk) := by
  ext1 x
  apply Subtype.ext
  exact DFunLike.congr_fun (deRhamColimit_exteriorTransition_comp R A f hij hjk) x.1

/-- Directed system of graded exterior powers `(⋀[A i]^p Ω[A i⁄R])` along `f`. -/
noncomputable instance deRhamColimit_instDirectedSystemGraded (p : ℕ) :
    DirectedSystem (fun i ↦ ↥(⋀[A i]^p Ω[A i⁄R]))
      (fun i j h ↦ deRhamColimitGradedTransition R A f p i j h) where
  map_self i x := DFunLike.congr_fun (deRhamColimit_gradedTransition_self R A f p i) x
  map_map := fun {_ _ _} hij hjk x ↦
    DFunLike.congr_fun (deRhamColimit_gradedTransition_comp R A f p hij hjk) x

/-- Reflexive transition on de Rham cohomology is the identity. -/
theorem deRhamColimit_cohomologyTransition_self (p : ℕ) (i : ι) :
    deRhamColimitCohomologyTransition R A f p i i le_rfl = LinearMap.id := by
  have hf : f i i le_rfl = AlgHom.id R (A i) := AlgHom.ext fun a ↦ DirectedSystem.map_self' f a
  rw [deRhamColimitCohomologyTransition, hf, KaehlerDifferential.mapDeRhamCohomology_id]

/-- Composition of transition maps on de Rham cohomology. -/
theorem deRhamColimit_cohomologyTransition_comp (p : ℕ) {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (deRhamColimitCohomologyTransition R A f p j k hjk).comp
        (deRhamColimitCohomologyTransition R A f p i j hij) =
      deRhamColimitCohomologyTransition R A f p i k (hij.trans hjk) := by
  have hf : (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
    AlgHom.ext fun a ↦ DirectedSystem.map_map' f hij hjk a
  rw [deRhamColimitCohomologyTransition, deRhamColimitCohomologyTransition,
    deRhamColimitCohomologyTransition, ← hf, KaehlerDifferential.mapDeRhamCohomology_comp]

/-- Directed system of algebraic de Rham cohomology modules `(DeRhamCohomology R (A i) p)`. -/
noncomputable instance deRhamColimit_instDirectedSystemCohomology (p : ℕ) :
    DirectedSystem (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
      (fun i j h ↦ deRhamColimitCohomologyTransition R A f p i j h) where
  map_self i c := DFunLike.congr_fun (deRhamColimit_cohomologyTransition_self R A f p i) c
  map_map := fun {_ _ _} hij hjk c ↦
    DFunLike.congr_fun (deRhamColimit_cohomologyTransition_comp R A f p hij hjk) c

end DirectedSystemLaws

end StageTransitions

section ColimitMaps

variable (R : Type*) [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  (f : ∀ i j, i ≤ j → A i →ₐ[R] A j) [DirectedSystem A (fun i j h ↦ f i j h)]

/-- Canonical `R`-linear colimit map from the directed limit of exterior algebras
`DirectLimit (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R]) (deRhamColimitExteriorTransition R A f)`
to `ExteriorAlgebra (DirectLimit A f) Ω[(DirectLimit A f)⁄R]`. -/
@[expose] noncomputable def deRhamColimitExteriorMap :
    _root_.DirectLimit (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R])
        (deRhamColimitExteriorTransition R A f) →ₗ[R]
      ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R] :=
  let g : (i : ι) → ExteriorAlgebra (A i) Ω[A i⁄R] →ₗ[R]
      ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R] :=
    fun i ↦ (KaehlerDifferential.mapExterior (_root_.DirectLimit.Algebra.of A f i)).toLinearMap
  have hg : ∀ (i j : ι) (hij : i ≤ j) (x : ExteriorAlgebra (A i) Ω[A i⁄R]),
      g i x = g j (deRhamColimitExteriorTransition R A f i j hij x) := fun i j hij x ↦ by
    simp only [g, AlgHom.toLinearMap_apply, deRhamColimit_exteriorTransition_apply,
      ← KaehlerDifferential.mapExterior_comp_apply, TauCeti.DirectLimit.Algebra.of_comp_f]
  { toFun := @_root_.DirectLimit.lift ι _ (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R])
      (fun ⦃_ _⦄ _ ↦ ExteriorAlgebra (A _) Ω[A _⁄R] →ₗ[R] ExteriorAlgebra (A _) Ω[A _⁄R])
      (deRhamColimitExteriorTransition R A f) (fun _ _ _ ↦ LinearMap.instFunLike)
      (deRhamColimit_instDirectedSystemExterior R A f) _
      (ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R])
      (fun i x ↦ g i x) hg
    map_add' := @_root_.DirectLimit.lift_add ι _ (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R])
      (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R] →ₗ[R]
        ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R])
      (ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R])
      (fun ⦃_ _⦄ _ ↦ ExteriorAlgebra (A _) Ω[A _⁄R] →ₗ[R] ExteriorAlgebra (A _) Ω[A _⁄R])
      (deRhamColimitExteriorTransition R A f) (fun _ _ _ ↦ LinearMap.instFunLike)
      (fun _ ↦ LinearMap.instFunLike) (deRhamColimit_instDirectedSystemExterior R A f) _ _ _
      (fun _ _ _ ↦ LinearMap.semilinearMapClass.toAddHomClass)
      (fun _ ↦ LinearMap.semilinearMapClass.toAddHomClass) g hg
    map_smul' := @_root_.DirectLimit.lift_smul R ι _ (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R])
      (fun i ↦ ExteriorAlgebra (A i) Ω[A i⁄R] →ₗ[R]
        ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R])
      (ExteriorAlgebra (_root_.DirectLimit A f) Ω[(_root_.DirectLimit A f)⁄R])
      (fun ⦃_ _⦄ _ ↦ ExteriorAlgebra (A _) Ω[A _⁄R] →ₗ[R] ExteriorAlgebra (A _) Ω[A _⁄R])
      (deRhamColimitExteriorTransition R A f) (fun _ _ _ ↦ LinearMap.instFunLike)
      (fun _ ↦ LinearMap.instFunLike) (deRhamColimit_instDirectedSystemExterior R A f) _
      (fun _ ↦ inferInstance) inferInstance
      (fun _ _ _ ↦ LinearMap.semilinearMapClass.toMulActionSemiHomClass)
      (fun _ ↦ LinearMap.semilinearMapClass.toMulActionSemiHomClass) g hg }

/-- Evaluating `deRhamColimitExteriorMap R A f` on a stage element. -/
@[simp]
theorem deRhamColimit_exteriorMap_of (i : ι) (x : ExteriorAlgebra (A i) Ω[A i⁄R]) :
    deRhamColimitExteriorMap R A f
        (_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
          (deRhamColimitExteriorTransition R A f) i x) =
      KaehlerDifferential.mapExterior (_root_.DirectLimit.Algebra.of A f i) x :=
  rfl

/-- `deRhamColimitExteriorMap R A f` commutes with the algebraic de Rham differential
`KaehlerDifferential.deRhamDiff`. -/
theorem deRhamColimit_exteriorMap_deRhamDiff (i : ι) (x : ExteriorAlgebra (A i) Ω[A i⁄R]) :
    deRhamColimitExteriorMap R A f
        (_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
          (deRhamColimitExteriorTransition R A f) i (KaehlerDifferential.deRhamDiff R (A i) x)) =
      KaehlerDifferential.deRhamDiff R (_root_.DirectLimit A f)
        (deRhamColimitExteriorMap R A f
          (_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
            (deRhamColimitExteriorTransition R A f) i x)) := by
  rw [deRhamColimit_exteriorMap_of, deRhamColimit_exteriorMap_of,
    KaehlerDifferential.mapExterior_deRhamDiff]

/-- Compatibility of `deRhamColimitExteriorMap R A f` with
`KaehlerDifferential.DirectLimit.directLimitEquiv` on degree-1 forms. -/
theorem deRhamColimit_exteriorMap_directLimitEquiv_symm (i : ι) (ω : Ω[A i⁄R]) :
    deRhamColimitExteriorMap R A f
        (_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
          (deRhamColimitExteriorTransition R A f) i (ExteriorAlgebra.ι (A i) ω)) =
      ExteriorAlgebra.ι (_root_.DirectLimit A f)
        ((KaehlerDifferential.DirectLimit.directLimitEquiv R A f).symm
          (_root_.DirectLimit.Module.of R ι (fun j ↦ Ω[A j⁄R])
            (KaehlerDifferential.DirectLimit.transitionMap R A f) i ω)) := by
  rw [deRhamColimit_exteriorMap_of, KaehlerDifferential.mapExterior_ι,
    KaehlerDifferential.DirectLimit.directLimitEquiv_symm_of]

/-- Surjectivity of `deRhamColimitExteriorMap R A f`. -/
theorem deRhamColimit_exteriorMap_surjective :
    Function.Surjective (deRhamColimitExteriorMap R A f) := by
  intro y
  induction y using ExteriorAlgebra.induction with
  | algebraMap z =>
    induction z using _root_.DirectLimit.induction with | _ i a =>
    refine ⟨_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
      (deRhamColimitExteriorTransition R A f) i
      (algebraMap (A i) (ExteriorAlgebra (A i) Ω[A i⁄R]) a), ?_⟩
    rw [deRhamColimit_exteriorMap_of, KaehlerDifferential.mapExterior_algebraMap]
    rfl
  | ι η =>
    obtain ⟨i, ω, rfl⟩ := KaehlerDifferential.DirectLimit.exists_mapSemilinear_of η
    refine ⟨_root_.DirectLimit.Module.of R ι (fun j ↦ ExteriorAlgebra (A j) Ω[A j⁄R])
      (deRhamColimitExteriorTransition R A f) i (ExteriorAlgebra.ι (A i) ω), ?_⟩
    rw [deRhamColimit_exteriorMap_of, KaehlerDifferential.mapExterior_ι]
  | mul u v ihu ihv =>
    obtain ⟨u', rfl⟩ := ihu
    obtain ⟨v', rfl⟩ := ihv
    obtain ⟨i, x₁, rfl⟩ := _root_.DirectLimit.exists_eq_mk
      (deRhamColimitExteriorTransition R A f) u'
    obtain ⟨j, x₂, rfl⟩ := _root_.DirectLimit.exists_eq_mk
      (deRhamColimitExteriorTransition R A f) v'
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    set T := deRhamColimitExteriorTransition R A f
    set x₁' : ExteriorAlgebra (A k) Ω[A k⁄R] := T i k hik x₁
    set x₂' : ExteriorAlgebra (A k) Ω[A k⁄R] := T j k hjk x₂
    refine ⟨_root_.DirectLimit.Module.of R ι (fun m ↦ ExteriorAlgebra (A m) Ω[A m⁄R])
      T k (x₁' * x₂'), ?_⟩
    rw [deRhamColimit_exteriorMap_of, map_mul]
    congr 1
    · rw [_root_.DirectLimit.eq_of_le (f := T) ⟨i, x₁⟩ k hik]
      exact deRhamColimit_exteriorMap_of R A f k x₁'
    · rw [_root_.DirectLimit.eq_of_le (f := T) ⟨j, x₂⟩ k hjk]
      exact deRhamColimit_exteriorMap_of R A f k x₂'
  | add u v ihu ihv =>
    obtain ⟨u', rfl⟩ := ihu
    obtain ⟨v', rfl⟩ := ihv
    exact ⟨u' + v', map_add _ u' v'⟩

/-- Canonical `R`-linear colimit map from the directed limit of de Rham cohomology modules
`DirectLimit (fun i ↦ DeRhamCohomology R (A i) p) (deRhamColimitCohomologyTransition R A f p)`
to `DeRhamCohomology R (DirectLimit A f) p`. -/
@[expose] noncomputable def deRhamColimitCohomologyMap (p : ℕ) :
    _root_.DirectLimit (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
        (deRhamColimitCohomologyTransition R A f p) →ₗ[R]
      KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p :=
  let g : (i : ι) → KaehlerDifferential.DeRhamCohomology R (A i) p →ₗ[R]
      KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p :=
    fun i ↦ KaehlerDifferential.mapDeRhamCohomology (_root_.DirectLimit.Algebra.of A f i) p
  have hg : ∀ (i j : ι) (hij : i ≤ j) (c : KaehlerDifferential.DeRhamCohomology R (A i) p),
      g i c = g j (deRhamColimitCohomologyTransition R A f p i j hij c) := fun i j hij c ↦
    ((congrArg (fun h ↦ KaehlerDifferential.mapDeRhamCohomology h p c)
      (AlgHom.ext fun x ↦ _root_.DirectLimit.Algebra.of_f hij x)).symm.trans
      (DFunLike.congr_fun (KaehlerDifferential.mapDeRhamCohomology_comp
        (_root_.DirectLimit.Algebra.of A f j) (f i j hij) p) c))
  { toFun := @_root_.DirectLimit.lift ι _
      (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
      (fun ⦃_ _⦄ _ ↦ KaehlerDifferential.DeRhamCohomology R (A _) p →ₗ[R]
        KaehlerDifferential.DeRhamCohomology R (A _) p)
      (deRhamColimitCohomologyTransition R A f p) (fun _ _ _ ↦ LinearMap.instFunLike)
      (deRhamColimit_instDirectedSystemCohomology R A f p) _
      (KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p)
      (fun i c ↦ g i c) hg
    map_add' := @_root_.DirectLimit.lift_add ι _
      (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
      (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p →ₗ[R]
        KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p)
      (KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p)
      (fun ⦃_ _⦄ _ ↦ KaehlerDifferential.DeRhamCohomology R (A _) p →ₗ[R]
        KaehlerDifferential.DeRhamCohomology R (A _) p)
      (deRhamColimitCohomologyTransition R A f p) (fun _ _ _ ↦ LinearMap.instFunLike)
      (fun _ ↦ LinearMap.instFunLike) (deRhamColimit_instDirectedSystemCohomology R A f p) _ _ _
      (fun _ _ _ ↦ LinearMap.semilinearMapClass.toAddHomClass)
      (fun _ ↦ LinearMap.semilinearMapClass.toAddHomClass) g hg
    map_smul' := @_root_.DirectLimit.lift_smul R ι _
      (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
      (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p →ₗ[R]
        KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p)
      (KaehlerDifferential.DeRhamCohomology R (_root_.DirectLimit A f) p)
      (fun ⦃_ _⦄ _ ↦ KaehlerDifferential.DeRhamCohomology R (A _) p →ₗ[R]
        KaehlerDifferential.DeRhamCohomology R (A _) p)
      (deRhamColimitCohomologyTransition R A f p) (fun _ _ _ ↦ LinearMap.instFunLike)
      (fun _ ↦ LinearMap.instFunLike) (deRhamColimit_instDirectedSystemCohomology R A f p) _
      (fun _ ↦ inferInstance) inferInstance
      (fun _ _ _ ↦ LinearMap.semilinearMapClass.toMulActionSemiHomClass)
      (fun _ ↦ LinearMap.semilinearMapClass.toMulActionSemiHomClass) g hg }

/-- Evaluating `deRhamColimitCohomologyMap R A f p` on a stage cohomology class. -/
@[simp]
theorem deRhamColimit_cohomologyMap_of (p : ℕ) (i : ι)
    (c : KaehlerDifferential.DeRhamCohomology R (A i) p) :
    deRhamColimitCohomologyMap R A f p
        (_root_.DirectLimit.Module.of R ι
          (fun j ↦ KaehlerDifferential.DeRhamCohomology R (A j) p)
          (deRhamColimitCohomologyTransition R A f p) i c) =
      KaehlerDifferential.mapDeRhamCohomology (_root_.DirectLimit.Algebra.of A f i) p c :=
  rfl

/-- Compatibility of `deRhamColimitCohomologyMap R A f p` with `deRhamCohomologyMk`. -/
theorem deRhamColimit_cohomologyMap_mk (p : ℕ) (i : ι)
    (z : ↥(KaehlerDifferential.deRhamCocycle R (A i) p)) :
    deRhamColimitCohomologyMap R A f p
        (_root_.DirectLimit.Module.of R ι
          (fun j ↦ KaehlerDifferential.DeRhamCohomology R (A j) p)
          (deRhamColimitCohomologyTransition R A f p) i
          (KaehlerDifferential.deRhamCohomologyMk R (A i) p z)) =
      KaehlerDifferential.deRhamCohomologyMk R (_root_.DirectLimit A f) p
        (KaehlerDifferential.mapDeRhamCocycle (_root_.DirectLimit.Algebra.of A f i) p z) :=
  (deRhamColimit_cohomologyMap_of R A f p i
    (KaehlerDifferential.deRhamCohomologyMk R (A i) p z)).trans
    (KaehlerDifferential.mapDeRhamCohomology_mk (_root_.DirectLimit.Algebra.of A f i) p z)

/-- Stage-vanishing descent for de Rham cohomology: if every stage cohomology module
`DeRhamCohomology R (A i) p` is a subsingleton, then the colimit of cohomology modules is a
subsingleton. -/
theorem deRhamColimit_subsingleton_of_stage_subsingleton (p : ℕ)
    (hstage : ∀ i : ι, Subsingleton (KaehlerDifferential.DeRhamCohomology R (A i) p)) :
    Subsingleton
      (_root_.DirectLimit (fun i ↦ KaehlerDifferential.DeRhamCohomology R (A i) p)
        (deRhamColimitCohomologyTransition R A f p)) := by
  rw [subsingleton_iff_forall_eq 0]
  intro x
  induction x using _root_.DirectLimit.induction with | _ i c =>
  have hc : c = 0 := (hstage i).elim c 0
  rw [hc]
  exact map_zero
    (_root_.DirectLimit.Module.of R ι (fun j ↦ KaehlerDifferential.DeRhamCohomology R (A j) p)
      (deRhamColimitCohomologyTransition R A f p) i)

/-- Stage-vanishing descent into `DeRhamCohomology R (DirectLimit A f) p`: if a stage cocycle
`z` maps to zero in `DeRhamCohomology R (DirectLimit A f) p`, then its underlying exterior
algebra element is a coboundary in `DirectLimit A f`. -/
theorem deRhamColimit_cohomologyMap_eq_zero_iff (p : ℕ) (i : ι)
    (z : ↥(KaehlerDifferential.deRhamCocycle R (A i) p)) :
    deRhamColimitCohomologyMap R A f p
        (_root_.DirectLimit.Module.of R ι
          (fun j ↦ KaehlerDifferential.DeRhamCohomology R (A j) p)
          (deRhamColimitCohomologyTransition R A f p) i
          (KaehlerDifferential.deRhamCohomologyMk R (A i) p z)) = 0 ↔
      KaehlerDifferential.mapExteriorGraded (_root_.DirectLimit.Algebra.of A f i) p z.1 ∈
        KaehlerDifferential.deRhamCoboundary R (_root_.DirectLimit A f) p := by
  rw [deRhamColimit_cohomologyMap_mk, KaehlerDifferential.deRhamCohomologyMk_eq_zero_iff,
    KaehlerDifferential.coe_mapDeRhamCocycle_apply]

end ColimitMaps

end DeRhamColimitBridge

/-! ### 6. Concrete Examples -/

section NonVacuityAndSharpness

/-- Concrete evaluation over `ℚ`:
1. `Res(t⁻¹ dt) = 1 ≠ 0`
2. `Res(d(t⁻³)) = 0`
3. `Res(d(t⁵) / t⁵) = 5`
4. `H^1_{cont, dR}(ℚ⸨X⸩/ℚ)` has `ℚ`-dimension `1` (`Nontrivial`). -/
theorem continuousDeRham_rat_nonVacuity_witness :
    formalResidueContinuousKaehler ℚ
        (HahnSeries.single (-1) (1 : ℚ) •
          TauCeti.ContinuousKaehlerDifferential.D ℚ (HahnSeries.single 1 1)) = 1 ∧
      formalResidueContinuousKaehler ℚ
        (HahnSeries.single (-1) (1 : ℚ) •
          TauCeti.ContinuousKaehlerDifferential.D ℚ (HahnSeries.single 1 1)) ≠ 0 ∧
      formalResidueContinuousKaehler ℚ
        (TauCeti.ContinuousKaehlerDifferential.D ℚ (HahnSeries.single (-3) (1 : ℚ))) = 0 ∧
      formalResidueContinuousKaehler ℚ
        (((HahnSeries.single 5 (1 : ℚ) : LaurentSeries ℚ)⁻¹) •
          TauCeti.ContinuousKaehlerDifferential.D ℚ (HahnSeries.single 5 1)) = 5 ∧
      Module.finrank ℚ
        (TauCeti.ContinuousKaehlerDifferential ℚ ⧸
          @LinearMap.range ℚ ℚ ℚ⸨X⸩ (TauCeti.ContinuousKaehlerDifferential ℚ) _ _ _ _
            Algebra.toModule _ (RingHom.id ℚ) _
            (TauCeti.ContinuousKaehlerDifferential.D ℚ).toLinearMap) = 1 := by
  refine ⟨?_, ?_, formalResidue_exact_eq_zero ℚ _, ?_, continuousDeRham_h1_finrank ℚ⟩
  · rw [formalResidue_smul_D_single_one, HahnSeries.coeff_single_same]
  · rw [formalResidue_smul_D_single_one, HahnSeries.coeff_single_same]
    exact one_ne_zero
  · have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
    have hne : (HahnSeries.single (5 : ℤ) (1 : ℚ) : LaurentSeries ℚ) ≠ 0 :=
      HahnSeries.single_ne_zero h1
    have hord : (HahnSeries.single (5 : ℤ) (1 : ℚ)).order = (5 : ℤ) :=
      HahnSeries.order_single h1
    rw [formalResidue_dlog_eq_intValuation ℚ hne, hord]
    norm_num

/-- Sharpness of characteristic zero for `formalResidue_eq_zero_iff_exact`: over `ZMod 2`,
the continuous `1`-form `X dX = single 1 1 • D (ZMod 2) (single 1 1)` has formal residue `0`,
yet is NOT in the range of `D (ZMod 2)`. -/
theorem continuousDeRham_zmod2_charZero_sharpness_witness :
    let ω : TauCeti.ContinuousKaehlerDifferential (ZMod 2) :=
      (HahnSeries.single 1 (1 : ZMod 2) : LaurentSeries (ZMod 2)) •
        TauCeti.ContinuousKaehlerDifferential.D (ZMod 2) (HahnSeries.single 1 1)
    formalResidueContinuousKaehler (ZMod 2) ω = 0 ∧
      ω ∉ @LinearMap.range (ZMod 2) (ZMod 2) (ZMod 2)⸨X⸩
        (TauCeti.ContinuousKaehlerDifferential (ZMod 2)) _ _ _ _
        Algebra.toModule _ (RingHom.id (ZMod 2)) _
        (TauCeti.ContinuousKaehlerDifferential.D (ZMod 2)).toLinearMap := by
  intro ω
  refine ⟨?_, ?_⟩
  · rw [formalResidue_smul_D_single_one, HahnSeries.coeff_single_of_ne (by decide)]
  · change ω ∉ continuousDeRhamExactSubmodule (ZMod 2)
    rw [continuousDeRham_mem_exactSubmodule_iff]
    rintro ⟨f, hf⟩
    have h1 := congrArg (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries (ZMod 2)) hf
    rw [TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D] at h1
    have h2 : LaurentSeries.derivative (ZMod 2) f = HahnSeries.single 1 (1 : ZMod 2) := by
      simpa [ω] using h1
    have hcoeff := congrArg (fun g : (ZMod 2)⸨X⸩ ↦ g.coeff 1) h2
    rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_single_same] at hcoeff
    have htwo : (1 : ℤ) + 1 = (2 : ℤ) := rfl
    have hzero : (2 : ℤ) • f.coeff 2 = (0 : ZMod 2) := by
      rw [zsmul_eq_mul]
      have h2eq0 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2eq0, zero_mul]
    rw [htwo, hzero] at hcoeff
    exact zero_ne_one hcoeff

/-- Concrete colimit witness using `KaehlerDifferential.DirectLimit.polyTransition`: pushing
forward `d_dR(X₀) = ι(d X₀)` from stage `1` to stage `2` and then to the colimit equals
`d_dR` of the stage-`1` variable `X₀` in the colimit, and is nonzero. -/
theorem kaehlerDeRham_colimit_polyTransition_witness :
    let x : ExteriorAlgebra (MvPolynomial (Fin 1) ℤ) Ω[(MvPolynomial (Fin 1) ℤ)⁄ℤ] :=
      algebraMap (MvPolynomial (Fin 1) ℤ) _ (MvPolynomial.X 0)
    KaehlerDifferential.mapExterior
        (_root_.DirectLimit.Algebra.of (fun n ↦ MvPolynomial (Fin n) ℤ)
          KaehlerDifferential.DirectLimit.polyTransition 2)
        (KaehlerDifferential.deRhamDiff ℤ (MvPolynomial (Fin 2) ℤ)
          (KaehlerDifferential.mapExterior
            (KaehlerDifferential.DirectLimit.polyTransition 1 2 (by decide)) x)) =
      KaehlerDifferential.deRhamDiff ℤ
        (_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ)
          KaehlerDifferential.DirectLimit.polyTransition)
        (KaehlerDifferential.mapExterior
          (_root_.DirectLimit.Algebra.of (fun n ↦ MvPolynomial (Fin n) ℤ)
            KaehlerDifferential.DirectLimit.polyTransition 1) x) ∧
      KaehlerDifferential.deRhamDiff ℤ
        (_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ)
          KaehlerDifferential.DirectLimit.polyTransition)
        (KaehlerDifferential.mapExterior
          (_root_.DirectLimit.Algebra.of (fun n ↦ MvPolynomial (Fin n) ℤ)
            KaehlerDifferential.DirectLimit.polyTransition 1) x) ≠ 0 :=
  let x : ExteriorAlgebra (MvPolynomial (Fin 1) ℤ) Ω[(MvPolynomial (Fin 1) ℤ)⁄ℤ] :=
    algebraMap (MvPolynomial (Fin 1) ℤ) _ (MvPolynomial.X 0)
  ⟨kaehlerDeRham_colimit_functorialBridge (A := fun n ↦ MvPolynomial (Fin n) ℤ)
      (f := KaehlerDifferential.DirectLimit.polyTransition) (by decide : 1 ≤ 2) x, by
    rw [KaehlerDifferential.mapExterior_algebraMap, KaehlerDifferential.deRhamDiff_algebraMap]
    intro h0
    have h1 := (ExteriorAlgebra.ι_inj
      (_root_.DirectLimit (fun n ↦ MvPolynomial (Fin n) ℤ)
        KaehlerDifferential.DirectLimit.polyTransition) _ 0).mp
      (h0.trans (map_zero _).symm)
    exact KaehlerDifferential.DirectLimit.D_of_X_zero_ne_zero_polyTransition h1⟩

end NonVacuityAndSharpness

end RingTheory.DaggerKaehlerInterop
