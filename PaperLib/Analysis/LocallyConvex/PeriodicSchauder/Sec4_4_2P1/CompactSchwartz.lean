/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.DiscreteSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.QuotientMeasure
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic
public import TauCeti.RepresentationTheory.Compact.Circle

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Bruhat–Schwartz Space $S(K) = C^\infty(K)$ on Compact Abelian Groups

This module defines the Bruhat–Schwartz space `CompactSchwartz K` ($S(K) = C^\infty(K)$) on a
compact Hausdorff abelian group $K$ via rapid decay of Fourier coefficients in
`DiscreteSchwartz (PontryaginDual K)`, proves Fourier inversion and the topological linear
isomorphism $S(K) \simeq_L S(\widehat{K})$, establishes the canonical character absolute Schauder
basis, left-translation equivariance, and functoriality under topological group isomorphisms, and
proves the exact canonical topological linear isomorphism
`CompactSchwartz (Multiplicative (AddCircle L)) ≃L[ℂ] SmoothPeriodic L`.

## Main declarations

* `LocallyConvex.PeriodicSchauder.compactFourierCoeff`,
  `LocallyConvex.PeriodicSchauder.compactFourierCoeff_character`,
  `LocallyConvex.PeriodicSchauder.eq_of_compactFourierCoeff_eq`: Fourier coefficients on a compact
  abelian group $K$ with respect to `TauCeti.haarProb K`, character orthogonality, and Fourier
  uniqueness for continuous functions.
* `LocallyConvex.PeriodicSchauder.IsCompactSchwartz`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz`,
  `LocallyConvex.PeriodicSchauder.fourierSynthesisFun`,
  `LocallyConvex.PeriodicSchauder.compactFourierEquiv`,
  `LocallyConvex.PeriodicSchauder.compactFourierCLE`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.continuous_toContinuousMap`: the locally convex
  space $S(K)$, Fourier synthesis/inversion, topological linear isomorphism
  $S(K) \simeq_L S(\widehat{K})$, and continuity of the inclusion $S(K) \to C(K, \mathbb{C})$.
* `LocallyConvex.PeriodicSchauder.CompactSchwartz.charElem`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.hasSum_charElem_smul`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.isDiscreteMultiplier_seminorm_charElem`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.summable_norm_compactFourierCoeff_mul_seminorm`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.compactAbsSeminorm`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.le_compactAbsSeminorm`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.continuous_compactAbsSeminorm`: unconditional
  and absolute character Schauder basis of $S(K)$ and polynomial-growth seminorm domination.
* `LocallyConvex.PeriodicSchauder.CompactSchwartz.translateCLM`,
  `LocallyConvex.PeriodicSchauder.CompactSchwartz.congrCLE`: continuous left translation action
  and functoriality under topological group isomorphisms.
* `LocallyConvex.PeriodicSchauder.addCirclePontryaginDualEquivInt`,
  `LocallyConvex.PeriodicSchauder.discreteSchwartzIntCLE`,
  `LocallyConvex.PeriodicSchauder.compactSchwartzAddCircleCLE`: Pontryagin dual of
  `Multiplicative (AddCircle L)`, collapse of `DiscreteSchwartz (Multiplicative ℤ)` to the
  Fréchet Köthe space `KotheSeqSpace ℂ rapidDecayIntMatrix 1`, and exact coincidence
  `CompactSchwartz (Multiplicative (AddCircle L)) ≃L[ℂ] SmoothPeriodic L`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace LocallyConvex.PeriodicSchauder

/-! ### Fourier Coefficients and Uniqueness on Compact Abelian Groups -/

section CompactFourier

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The Fourier coefficient of `φ : K → ℂ` at a continuous unitary character
`ω : PontryaginDual K`, computed against the normalized Haar measure `TauCeti.haarProb K`. -/
def compactFourierCoeff (φ : K → ℂ) (ω : PontryaginDual K) : ℂ :=
  ∫ x : K, φ x * star (ω x : ℂ) ∂(TauCeti.haarProb K)

/-- Definitional unfolding of `compactFourierCoeff`. -/
theorem compactFourierCoeff_def (φ : K → ℂ) (ω : PontryaginDual K) :
    compactFourierCoeff φ ω = ∫ x : K, φ x * star (ω x : ℂ) ∂(TauCeti.haarProb K) :=
  rfl

/-- Fourier coefficients of the zero function vanish. -/
@[simp]
theorem compactFourierCoeff_zero (ω : PontryaginDual K) :
    compactFourierCoeff (0 : K → ℂ) ω = 0 := by
  simp [compactFourierCoeff]

/-- Additivity of `compactFourierCoeff` for continuous functions. -/
theorem compactFourierCoeff_add {φ ψ : K → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (ω : PontryaginDual K) :
    compactFourierCoeff (φ + ψ) ω = compactFourierCoeff φ ω + compactFourierCoeff ψ ω := by
  have hω : Continuous (fun x : K ↦ star (ω x : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp ω.continuous)
  have hiφ : Integrable (fun x : K ↦ φ x * star (ω x : ℂ)) (TauCeti.haarProb K) :=
    (hφ.mul hω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiψ : Integrable (fun x : K ↦ ψ x * star (ω x : ℂ)) (TauCeti.haarProb K) :=
    (hψ.mul hω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [compactFourierCoeff, Pi.add_apply, add_mul]
  exact integral_add hiφ hiψ

/-- `ℂ`-homogeneity of `compactFourierCoeff`. -/
@[simp]
theorem compactFourierCoeff_smul (c : ℂ) (φ : K → ℂ) (ω : PontryaginDual K) :
    compactFourierCoeff (c • φ) ω = c * compactFourierCoeff φ ω := by
  simp only [compactFourierCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Uniform bound on `‖compactFourierCoeff φ ω‖` for a uniformly bounded function `φ`. -/
theorem norm_compactFourierCoeff_le {φ : K → ℂ} {M : ℝ} (hφ : ∀ x : K, ‖φ x‖ ≤ M)
    (ω : PontryaginDual K) :
    ‖compactFourierCoeff φ ω‖ ≤ M := by
  rw [compactFourierCoeff]
  refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
  · exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
      exact hφ x
  · simp [Measure.real, measure_univ]

/-- Character orthogonality expressed via `compactFourierCoeff`. -/
theorem compactFourierCoeff_character (ω₁ ω₂ : PontryaginDual K)
    [Decidable (ω₁ = ω₂)] :
    compactFourierCoeff (fun x : K ↦ (ω₁ x : ℂ)) ω₂ = if ω₁ = ω₂ then 1 else 0 :=
  integral_mul_star_pontryaginDual_compact ω₁ ω₂

/-- Diagonal character Fourier coefficient: `compactFourierCoeff ω ω = 1`. -/
@[simp]
theorem compactFourierCoeff_character_self (ω : PontryaginDual K) :
    compactFourierCoeff (fun x : K ↦ (ω x : ℂ)) ω = 1 := by
  classical
  simp [compactFourierCoeff_character]

/-- Off-diagonal character Fourier coefficient: `compactFourierCoeff ω₁ ω₂ = 0` for `ω₁ ≠ ω₂`. -/
theorem compactFourierCoeff_character_of_ne {ω₁ ω₂ : PontryaginDual K} (hne : ω₁ ≠ ω₂) :
    compactFourierCoeff (fun x : K ↦ (ω₁ x : ℂ)) ω₂ = 0 := by
  classical
  simp [compactFourierCoeff_character, hne]

/-- **Fourier uniqueness for continuous functions**: two continuous functions on a compact
abelian group with identical Fourier coefficients are equal everywhere. -/
theorem eq_of_compactFourierCoeff_eq {φ ψ : K → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ ω : PontryaginDual K, compactFourierCoeff φ ω = compactFourierCoeff ψ ω) :
    φ = ψ := by
  let f : C(K, ℂ) := ⟨φ - ψ, hφ.sub hψ⟩
  let fL2 : Lp ℂ 2 (TauCeti.haarProb K) := ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ f
  have horth : fL2 ∈ (Submodule.span ℂ (Set.range fun η : PontryaginDual K ↦
      ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ (pontryaginDualContinuousMap η)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, fL2⟫_ℂ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨η, rfl⟩
      rw [ContinuousMap.inner_toLp]
      have hdiff : ∫ x : K, f x * (starRingEnd ℂ) (pontryaginDualContinuousMap η x)
          ∂(TauCeti.haarProb K) =
          compactFourierCoeff φ η - compactFourierCoeff ψ η := by
        have hη : Continuous (fun x : K ↦ star (η x : ℂ)) :=
          continuous_star.comp (continuous_subtype_val.comp η.continuous)
        have hiφ : Integrable (fun x : K ↦ φ x * star (η x : ℂ)) (TauCeti.haarProb K) :=
          (hφ.mul hη).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiψ : Integrable (fun x : K ↦ ψ x * star (η x : ℂ)) (TauCeti.haarProb K) :=
          (hψ.mul hη).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have heq : (fun x : K ↦ f x * (starRingEnd ℂ) (pontryaginDualContinuousMap η x)) =
            fun x : K ↦ φ x * star (η x : ℂ) - ψ x * star (η x : ℂ) := funext fun x ↦ by
          change (φ x - ψ x) * star (η x : ℂ) = _
          rw [sub_mul]
        rw [heq]
        exact integral_sub hiφ hiψ
      rw [hdiff, h η, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  rw [orthogonal_span_pontryaginDual_eq_bot, Submodule.mem_bot] at horth
  have hae : (φ - ψ) =ᵐ[TauCeti.haarProb K] (0 : K → ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb K) f,
      Lp.coeFn_zero ℂ 2 (TauCeti.haarProb K)] with x h1 h2
    have h1' : (fL2 : K → ℂ) x = f x := h1
    have hx : f x = (0 : ℂ) := by rw [← h1', horth, h2]; rfl
    exact hx
  exact sub_eq_zero.mp (((hφ.sub hψ).ae_eq_iff_eq (TauCeti.haarProb K) continuous_const).mp hae)

/-- Predicate characterizing Bruhat–Schwartz (smooth) functions on a compact abelian group `K`:
continuous functions whose Fourier coefficients lie in `DiscreteSchwartz (PontryaginDual K)`. -/
def IsCompactSchwartz (φ : K → ℂ) : Prop :=
  Continuous φ ∧ IsDiscreteSchwartz (compactFourierCoeff φ)

/-- Definitional unfolding of `IsCompactSchwartz`. -/
theorem isCompactSchwartz_def (φ : K → ℂ) :
    IsCompactSchwartz φ = (Continuous φ ∧ IsDiscreteSchwartz (compactFourierCoeff φ)) :=
  rfl

/-- Membership characterization for `IsCompactSchwartz`. -/
@[simp]
theorem isCompactSchwartz_iff {φ : K → ℂ} :
    IsCompactSchwartz φ ↔ Continuous φ ∧ IsDiscreteSchwartz (compactFourierCoeff φ) :=
  Iff.rfl

end CompactFourier

/-! ### Bruhat–Schwartz Space `CompactSchwartz K` and Fourier Isomorphism -/

section CompactSchwartzSpace

/-- The Bruhat–Schwartz space $S(K) = C^\infty(K)$ on a compact Hausdorff abelian group $K$. -/
@[ext]
structure CompactSchwartz (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] where
  /-- The underlying continuous function `K → ℂ`. -/
  toFun : K → ℂ
  /-- Proof of continuity and discrete Schwartz decay of Fourier coefficients. -/
  isCompactSchwartz : IsCompactSchwartz toFun

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

namespace CompactSchwartz

/-- Coercion of `CompactSchwartz K` to `K → ℂ`. -/
instance instCoeFun : CoeFun (CompactSchwartz K) (fun _ ↦ K → ℂ) :=
  ⟨CompactSchwartz.toFun⟩

@[simp]
theorem coe_mk (φ : K → ℂ) (hφ : IsCompactSchwartz φ) :
    ⇑(CompactSchwartz.mk φ hφ : CompactSchwartz K) = φ :=
  rfl

/-- Pointwise extensionality for `CompactSchwartz K`. -/
theorem ext_of_forall {φ ψ : CompactSchwartz K} (h : ∀ x : K, φ x = ψ x) : φ = ψ :=
  CompactSchwartz.ext (funext h)

/-- Every element of `CompactSchwartz K` is continuous. -/
theorem continuous (φ : CompactSchwartz K) : Continuous (φ : K → ℂ) :=
  φ.isCompactSchwartz.1

/-- Underlying continuous map `C(K, ℂ)` of a Bruhat–Schwartz function on `K`. -/
def toContinuousMap (φ : CompactSchwartz K) : C(K, ℂ) :=
  ⟨φ.toFun, φ.continuous⟩

@[simp]
theorem toContinuousMap_apply (φ : CompactSchwartz K) (x : K) :
    φ.toContinuousMap x = φ x :=
  rfl

/-- Zero element of `CompactSchwartz K`. -/
instance instZero : Zero (CompactSchwartz K) :=
  ⟨⟨0, continuous_const, by
    have h0 : compactFourierCoeff (0 : K → ℂ) = (0 : DiscreteSchwartz (PontryaginDual K)) :=
      funext compactFourierCoeff_zero
    rw [h0]
    exact (0 : DiscreteSchwartz (PontryaginDual K)).isSchwartz⟩⟩

/-- Inhabited instance for `CompactSchwartz K`. -/
instance instInhabited : Inhabited (CompactSchwartz K) := ⟨0⟩

@[simp]
theorem coe_zero (x : K) : (0 : CompactSchwartz K) x = 0 := rfl

/-- Pointwise addition on `CompactSchwartz K`. -/
instance instAdd : Add (CompactSchwartz K) where
  add φ ψ := ⟨φ.toFun + ψ.toFun, φ.continuous.add ψ.continuous, by
    let a : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩
    let b : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff ψ, ψ.isCompactSchwartz.2⟩
    have hadd : compactFourierCoeff (φ.toFun + ψ.toFun) = ⇑(a + b) :=
      funext fun ω ↦ compactFourierCoeff_add φ.continuous ψ.continuous ω
    rw [hadd]
    exact (a + b).isSchwartz⟩

@[simp]
theorem coe_add (φ ψ : CompactSchwartz K) (x : K) : (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise negation on `CompactSchwartz K`. -/
instance instNeg : Neg (CompactSchwartz K) where
  neg φ := ⟨-φ.toFun, φ.continuous.neg, by
    let a : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩
    have hneg : compactFourierCoeff (-φ.toFun) = ⇑(-a) :=
      funext fun ω ↦ by
        simpa [neg_one_smul] using compactFourierCoeff_smul (-1 : ℂ) φ.toFun ω
    rw [hneg]
    exact (-a).isSchwartz⟩

@[simp]
theorem coe_neg (φ : CompactSchwartz K) (x : K) : (-φ) x = -φ x := rfl

/-- Pointwise subtraction on `CompactSchwartz K`. -/
instance instSub : Sub (CompactSchwartz K) where
  sub φ ψ := ⟨φ.toFun - ψ.toFun, φ.continuous.sub ψ.continuous, by
    let a : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩
    let b : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff ψ, ψ.isCompactSchwartz.2⟩
    have hsub : compactFourierCoeff (φ.toFun - ψ.toFun) = ⇑(a - b) :=
      funext fun ω ↦ by
        have hneg : compactFourierCoeff (-ψ.toFun) ω = -compactFourierCoeff ψ ω := by
          simpa [neg_one_smul] using compactFourierCoeff_smul (-1 : ℂ) ψ.toFun ω
        rw [sub_eq_add_neg, compactFourierCoeff_add φ.continuous ψ.continuous.neg ω, hneg,
          ← sub_eq_add_neg]
        rfl
    rw [hsub]
    exact (a - b).isSchwartz⟩

@[simp]
theorem coe_sub (φ ψ : CompactSchwartz K) (x : K) : (φ - ψ) x = φ x - ψ x := rfl

/-- Pointwise scalar multiplication on `CompactSchwartz K` for any compatible scalar ring `R`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (CompactSchwartz K) where
  smul r φ := ⟨fun x ↦ r • φ.toFun x, by
    have heq : (fun x ↦ r • φ.toFun x) = fun x ↦ (r • (1 : ℂ)) * φ.toFun x := funext fun x ↦ by
      rw [smul_mul_assoc, one_mul]
    rw [heq]
    exact continuous_const.mul φ.continuous, by
    let a : DiscreteSchwartz (PontryaginDual K) := ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩
    have hsmul : compactFourierCoeff (fun x ↦ r • φ.toFun x) = ⇑(r • a) :=
      funext fun ω ↦ by
        have heq : (fun x ↦ r • φ.toFun x) = (r • (1 : ℂ)) • φ.toFun := funext fun x ↦ by
          simp [smul_mul_assoc]
        rw [heq, compactFourierCoeff_smul]
        change (r • (1 : ℂ)) * compactFourierCoeff φ ω = r • compactFourierCoeff φ ω
        rw [smul_mul_assoc, one_mul]
    rw [hsmul]
    exact (r • a).isSchwartz⟩

@[simp]
theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (φ : CompactSchwartz K) (x : K) : (r • φ) x = r • φ x :=
  rfl

/-- Additive commutative group structure on `CompactSchwartz K`. -/
instance instAddCommGroup : AddCommGroup (CompactSchwartz K) :=
  Function.Injective.addCommGroup (fun φ : CompactSchwartz K ↦ (φ : K → ℂ))
    (fun _ _ h ↦ CompactSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `CompactSchwartz K` over any `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (CompactSchwartz K) :=
  Function.Injective.module R
    { toFun := fun φ : CompactSchwartz K ↦ (φ : K → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CompactSchwartz.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower instance on `CompactSchwartz K`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (CompactSchwartz K) where
  smul_assoc r₁ r₂ φ := ext_of_forall fun x ↦ smul_assoc r₁ r₂ (φ x)

end CompactSchwartz

end CompactSchwartzSpace

section FourierSynthesis

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

/-- Fourier synthesis function `x ↦ ∑' ω, a ω * ω x` associated to
`a : DiscreteSchwartz (PontryaginDual K)`. -/
def fourierSynthesisFun (a : DiscreteSchwartz (PontryaginDual K)) (x : K) : ℂ :=
  ∑' ω : PontryaginDual K, a ω * (ω x : ℂ)

/-- Definitional unfolding of `fourierSynthesisFun`. -/
theorem fourierSynthesisFun_def (a : DiscreteSchwartz (PontryaginDual K)) (x : K) :
    fourierSynthesisFun a x = ∑' ω : PontryaginDual K, a ω * (ω x : ℂ) :=
  rfl

/-- `fourierSynthesisFun a` is continuous on `K`. -/
theorem continuous_fourierSynthesisFun (a : DiscreteSchwartz (PontryaginDual K)) :
    Continuous (fourierSynthesisFun a) :=
  continuous_tsum
    (fun ω ↦ continuous_const.mul (continuous_subtype_val.comp ω.continuous))
    a.summable_norm
    (fun ω x ↦ by rw [norm_mul, Circle.norm_coe, mul_one])

end FourierSynthesis

section CompactFourierEquivSection

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- Auxiliary lemma: `fgSubgroup S` is countable for every finite set `S` in an abelian group. -/
private lemma countable_fgSubgroup {Γ : Type*} [CommGroup Γ] (S : Finset Γ) :
    Countable (fgSubgroup S) := by
  refine Set.countable_univ_iff.mp ?_
  have huniv : (Set.univ : Set (fgSubgroup S)) =
      ⋃ R : ℕ, {γ : fgSubgroup S | wordLen S (γ : Γ) ≤ R} := by
    ext γ
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨wordLen S (γ : Γ), le_rfl⟩
  rw [huniv]
  exact Set.countable_iUnion fun R ↦ (finite_wordLen_le S R).countable

omit [T2Space K] in
/-- Fourier coefficients of `fourierSynthesisFun a` recover `a`. -/
theorem compactFourierCoeff_fourierSynthesisFun (a : DiscreteSchwartz (PontryaginDual K))
    (ω : PontryaginDual K) :
    compactFourierCoeff (fourierSynthesisFun a) ω = a ω := by
  classical
  obtain ⟨S, hS⟩ := a.isSchwartz
  have : Countable (fgSubgroup S) := countable_fgSubgroup S
  have hsupp_pt : ∀ x : K,
      Function.support (fun η : PontryaginDual K ↦ a η * (η x : ℂ) * star (ω x : ℂ)) ⊆
        (fgSubgroup S : Set (PontryaginDual K)) := fun x η hη ↦ by
    by_contra hnot
    exact hη (by change a η * (η x : ℂ) * star (ω x : ℂ) = 0; rw [hS.1 η hnot, zero_mul, zero_mul])
  have hfn : ∀ x : K, fourierSynthesisFun a x * star (ω x : ℂ) =
      ∑' η : fgSubgroup S, a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) *
        star (ω x : ℂ) := fun x ↦ by
    rw [fourierSynthesisFun, ← tsum_mul_right, ← tsum_subtype_eq_of_support_subset (hsupp_pt x)]
    rfl
  rw [compactFourierCoeff]
  simp_rw [hfn]
  have hint : ∀ η : fgSubgroup S,
      Integrable (fun x : K ↦
        a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ))
        (TauCeti.haarProb K) := fun η ↦
    ((continuous_const.mul
        (continuous_subtype_val.comp (η : PontryaginDual K).continuous)).mul
      (continuous_star.comp
        (continuous_subtype_val.comp ω.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_sum : Summable (fun η : fgSubgroup S ↦
      ∫ x : K, ‖a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)‖
        ∂(TauCeti.haarProb K)) := by
    have hconst : (fun η : fgSubgroup S ↦
        ∫ x : K, ‖a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)‖
          ∂(TauCeti.haarProb K)) = fun η : fgSubgroup S ↦ ‖a (η : PontryaginDual K)‖ := by
      funext η
      have hpt : (fun x : K ↦
          ‖a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)‖) =
          fun _ ↦ ‖a (η : PontryaginDual K)‖ := funext fun x ↦ by
        rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
      rw [hpt]
      simp
    rw [hconst]
    exact a.summable_norm.subtype _
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have heval : ∀ η : fgSubgroup S,
      ∫ x : K, a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)
        ∂(TauCeti.haarProb K) =
      if (η : PontryaginDual K) = ω then a ω else 0 := fun η ↦ by
    have hmul : (fun x : K ↦
        a (η : PontryaginDual K) * ((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)) =
        fun x : K ↦ a (η : PontryaginDual K) *
          (((η : PontryaginDual K) x : ℂ) * star (ω x : ℂ)) :=
      funext fun x ↦ mul_assoc _ _ _
    rw [hmul, integral_const_mul, integral_mul_star_pontryaginDual_compact]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp_rw [heval]
  by_cases hω : ω ∈ fgSubgroup S
  · rw [tsum_eq_single (⟨ω, hω⟩ : fgSubgroup S)]
    · simp
    · intro η hη
      have hne : (η : PontryaginDual K) ≠ ω := fun h ↦ hη (Subtype.ext h)
      simp [hne]
  · have hzero : ∀ η : fgSubgroup S, (if (η : PontryaginDual K) = ω then a ω else 0) = 0 :=
      fun η ↦ by
        have hne : (η : PontryaginDual K) ≠ ω := fun h ↦ hω (h ▸ η.2)
        simp [hne]
    simp_rw [hzero, tsum_zero]
    exact (hS.1 ω hω).symm

/-- Linear isomorphism `CompactSchwartz K ≃ₗ[ℂ] DiscreteSchwartz (PontryaginDual K)` given by
the Fourier transform and Fourier synthesis. -/
def compactFourierEquiv :
    CompactSchwartz K ≃ₗ[ℂ] DiscreteSchwartz (PontryaginDual K) where
  toFun φ := ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩
  invFun a := ⟨fourierSynthesisFun a, continuous_fourierSynthesisFun a, by
    have hcoeff : compactFourierCoeff (fourierSynthesisFun a) = a :=
      funext (compactFourierCoeff_fourierSynthesisFun a)
    rw [hcoeff]
    exact a.isSchwartz⟩
  map_add' φ ψ := DiscreteSchwartz.ext_of_forall fun ω ↦
    compactFourierCoeff_add φ.continuous ψ.continuous ω
  map_smul' c φ := DiscreteSchwartz.ext_of_forall fun ω ↦
    compactFourierCoeff_smul c φ.toFun ω
  left_inv φ := CompactSchwartz.ext <|
    eq_of_compactFourierCoeff_eq (continuous_fourierSynthesisFun _) φ.continuous fun ω ↦
      compactFourierCoeff_fourierSynthesisFun ⟨compactFourierCoeff φ, φ.isCompactSchwartz.2⟩ ω
  right_inv a := DiscreteSchwartz.ext_of_forall fun ω ↦
    compactFourierCoeff_fourierSynthesisFun a ω

@[simp]
theorem compactFourierEquiv_apply (φ : CompactSchwartz K) (ω : PontryaginDual K) :
    compactFourierEquiv φ ω = compactFourierCoeff φ ω :=
  rfl

@[simp]
theorem compactFourierEquiv_symm_apply (a : DiscreteSchwartz (PontryaginDual K)) (x : K) :
    compactFourierEquiv.symm a x = fourierSynthesisFun a x :=
  rfl

namespace CompactSchwartz

/-- Locally convex topology on `CompactSchwartz K` induced from
`DiscreteSchwartz (PontryaginDual K)` via `compactFourierEquiv`. -/
instance instTopologicalSpace : TopologicalSpace (CompactSchwartz K) :=
  TopologicalSpace.induced (compactFourierEquiv (K := K)) inferInstance

/-- `CompactSchwartz K` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (CompactSchwartz K) where
  continuous_add := by
    rw [continuous_induced_rng]
    have hcomp : ((compactFourierEquiv (K := K)) ∘ fun p : CompactSchwartz K × CompactSchwartz K ↦
        p.1 + p.2) = fun p ↦ compactFourierEquiv p.1 + compactFourierEquiv p.2 :=
      funext fun p ↦ map_add compactFourierEquiv p.1 p.2
    rw [hcomp]
    exact (continuous_induced_dom.comp continuous_fst).add
      (continuous_induced_dom.comp continuous_snd)
  continuous_neg := by
    rw [continuous_induced_rng]
    have hcomp : ((compactFourierEquiv (K := K)) ∘ fun φ : CompactSchwartz K ↦ -φ) =
        fun φ ↦ -compactFourierEquiv φ :=
      funext fun φ ↦ map_neg compactFourierEquiv φ
    rw [hcomp]
    exact continuous_induced_dom.neg

/-- `CompactSchwartz K` is polynormable over `ℝ`. -/
instance instPolynormableSpaceReal : PolynormableSpace ℝ (CompactSchwartz K) :=
  let f : CompactSchwartz K →ₗ[ℝ] DiscreteSchwartz (PontryaginDual K) :=
    { toFun := compactFourierEquiv
      map_add' := fun _ _ ↦ map_add compactFourierEquiv _ _
      map_smul' := fun r φ ↦ by
        have h : r • φ = (r : ℂ) • φ := ext_of_forall fun x ↦ by
          change r • φ x = (r : ℂ) • φ x; rw [Complex.coe_smul]
        have h2 : r • compactFourierEquiv φ = (r : ℂ) • compactFourierEquiv φ :=
          DiscreteSchwartz.ext_of_forall fun ω ↦ by
            change r • compactFourierEquiv φ ω = (r : ℂ) • compactFourierEquiv φ ω
            rw [Complex.coe_smul]
        rw [h, map_smul, ← h2]; rfl }
  PolynormableSpace.induced f

/-- `CompactSchwartz K` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (CompactSchwartz K) :=
  (PolynormableSpace.withSeminorms ℝ (CompactSchwartz K)).toLocallyConvexSpace

/-- Real scalar multiplication is continuous on `CompactSchwartz K`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (CompactSchwartz K) where
  continuous_smul := by
    rw [continuous_induced_rng]
    have hcomp : ((compactFourierEquiv (K := K)) ∘ fun p : ℝ × CompactSchwartz K ↦ p.1 • p.2) =
        fun p : ℝ × CompactSchwartz K ↦ p.1 • compactFourierEquiv p.2 := funext fun p ↦ by
      have h : p.1 • p.2 = (p.1 : ℂ) • p.2 := ext_of_forall fun x ↦ by
        change p.1 • p.2 x = (p.1 : ℂ) • p.2 x; rw [Complex.coe_smul]
      have h2 : p.1 • compactFourierEquiv p.2 = (p.1 : ℂ) • compactFourierEquiv p.2 :=
        DiscreteSchwartz.ext_of_forall fun ω ↦ by
          change p.1 • compactFourierEquiv p.2 ω = (p.1 : ℂ) • compactFourierEquiv p.2 ω
          rw [Complex.coe_smul]
      change compactFourierEquiv (p.1 • p.2) = _
      rw [h, map_smul, ← h2]
    rw [hcomp]
    exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd)

/-- Complex scalar multiplication is continuous on `CompactSchwartz K`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (CompactSchwartz K) where
  continuous_smul := by
    rw [continuous_induced_rng]
    have hcomp : ((compactFourierEquiv (K := K)) ∘ fun p : ℂ × CompactSchwartz K ↦ p.1 • p.2) =
        fun p : ℂ × CompactSchwartz K ↦ p.1 • compactFourierEquiv p.2 :=
      funext fun p ↦ map_smul compactFourierEquiv p.1 p.2
    rw [hcomp]
    exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd)

/-- `CompactSchwartz K` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (CompactSchwartz K) :=
  (IsEmbedding.mk (⟨rfl⟩ : IsInducing (compactFourierEquiv (K := K)))
    (compactFourierEquiv (K := K)).injective).t2Space

end CompactSchwartz

/-- **Fourier topological linear isomorphism** $S(K) \simeq_L S(\widehat{K})$. -/
def compactFourierCLE :
    CompactSchwartz K ≃L[ℂ] DiscreteSchwartz (PontryaginDual K) where
  toLinearEquiv := compactFourierEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <|
    (continuous_id : Continuous (id : DiscreteSchwartz (PontryaginDual K) → _)).congr fun a ↦
      (compactFourierEquiv.apply_symm_apply a).symm

@[simp]
theorem compactFourierCLE_apply (φ : CompactSchwartz K) (ω : PontryaginDual K) :
    compactFourierCLE φ ω = compactFourierCoeff φ ω :=
  rfl

@[simp]
theorem compactFourierCLE_symm_apply (a : DiscreteSchwartz (PontryaginDual K)) (x : K) :
    compactFourierCLE.symm a x = fourierSynthesisFun a x :=
  rfl

/-- The canonical inclusion `CompactSchwartz.toContinuousMap : CompactSchwartz K → C(K, ℂ)` is
continuous for the supremum norm topology on `C(K, ℂ)`. -/
theorem CompactSchwartz.continuous_toContinuousMap :
    Continuous (CompactSchwartz.toContinuousMap (K := K)) := by
  let f : DiscreteSchwartz (PontryaginDual K) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun a ↦ (compactFourierCLE.symm a).toContinuousMap
      map_add' := fun a b ↦ ContinuousMap.ext fun x ↦ by
        change (compactFourierCLE.symm (a + b)) x =
          (compactFourierCLE.symm a) x + (compactFourierCLE.symm b) x
        rw [map_add]; rfl
      map_smul' := fun c a ↦ ContinuousMap.ext fun x ↦ by
        change (compactFourierCLE.symm (c • a)) x = c * (compactFourierCLE.symm a) x
        rw [map_smul]; rfl }
  have hf_cont : Continuous f :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset (PontryaginDual K) ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ) f).mpr
      fun S ↦ by
        refine (DiscreteSchwartzStep.withSeminorms_stepL1Seminorm S).continuous_of_isBounded
          (norm_withSeminorms ℂ C(K, ℂ)) (f.comp (DiscreteSchwartz.ofStep S)) fun _ ↦ ?_
        refine ⟨{0}, 1, fun a ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change ‖f (DiscreteSchwartz.ofStep S a)‖ ≤ stepL1Seminorm S 0 a
        rw [ContinuousMap.norm_le _ (apply_nonneg _ _)]
        intro x
        change ‖fourierSynthesisFun (DiscreteSchwartz.ofStep S a) x‖ ≤ stepL1Seminorm S 0 a
        rw [fourierSynthesisFun, stepL1Seminorm_apply]
        have hsupp : Function.support (fun ω : PontryaginDual K ↦
            (DiscreteSchwartz.ofStep S a) ω * (ω x : ℂ)) ⊆
            (fgSubgroup S : Set (PontryaginDual K)) := fun ω hω ↦ by
          by_contra hnot
          exact hω (by
            change a ω * (ω x : ℂ) = 0
            rw [a.apply_eq_zero_of_notMem hnot, zero_mul])
        rw [← tsum_subtype_eq_of_support_subset hsupp]
        have hsum_norm : Summable (fun ω : fgSubgroup S ↦
            ‖(DiscreteSchwartz.ofStep S a) (ω : PontryaginDual K) *
              ((ω : PontryaginDual K) x : ℂ)‖) :=
          (a.summable_weight_mul_norm 0).congr fun ω ↦ by
            simp [Circle.norm_coe]
        refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq ?_
        refine tsum_congr fun ω ↦ ?_
        simp [Circle.norm_coe]
  exact (hf_cont.comp compactFourierCLE.continuous).congr fun φ ↦ by
    change (compactFourierCLE.symm (compactFourierCLE φ)).toContinuousMap = φ.toContinuousMap
    rw [ContinuousLinearEquiv.symm_apply_apply]

end CompactFourierEquivSection

/-! ### Character Absolute Schauder Basis, Translation Action, and Functoriality -/

section CharacterBasisAndAction

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

namespace CompactSchwartz

/-- The character `ω : PontryaginDual K` viewed as an element of `CompactSchwartz K`. -/
def charElem (ω : PontryaginDual K) : CompactSchwartz K :=
  compactFourierCLE.symm (DiscreteSchwartz.delta ω)

/-- Pointwise evaluation of `charElem ω` is `x ↦ (ω x : ℂ)`. -/
@[simp]
theorem charElem_apply (ω : PontryaginDual K) (x : K) :
    charElem ω x = (ω x : ℂ) := by
  classical
  change ∑' η : PontryaginDual K, DiscreteSchwartz.delta ω η * (η x : ℂ) = (ω x : ℂ)
  rw [tsum_eq_single ω]
  · simp [DiscreteSchwartz.delta_apply]
  · intro η hη; simp [DiscreteSchwartz.delta_apply, hη]

/-- `compactFourierCLE` maps `charElem ω` to `DiscreteSchwartz.delta ω`. -/
@[simp]
theorem compactFourierCLE_charElem (ω : PontryaginDual K) :
    compactFourierCLE (charElem ω) = DiscreteSchwartz.delta ω :=
  compactFourierCLE.apply_symm_apply _

/-- **Unconditional character Schauder basis**: every `φ : CompactSchwartz K` is the
unconditional sum of its Fourier series `∑' ω, compactFourierCoeff φ ω • charElem ω`. -/
theorem hasSum_charElem_smul (φ : CompactSchwartz K) :
    HasSum (fun ω : PontryaginDual K ↦ compactFourierCoeff φ ω • charElem ω) φ := by
  have h := compactFourierCLE.symm.toContinuousLinearMap.hasSum
    (DiscreteSchwartz.hasSum_delta_smul (compactFourierCLE φ))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.congr_fun fun ω ↦
    (map_smul compactFourierCLE.symm (compactFourierCoeff φ ω) (DiscreteSchwartz.delta ω)).symm

/-- Pullback of a continuous `ℂ`-seminorm from `CompactSchwartz K` to
`DiscreteSchwartz (PontryaginDual K)`. -/
private def pullbackSeminorm (q : Seminorm ℂ (CompactSchwartz K)) :
    Seminorm ℂ (DiscreteSchwartz (PontryaginDual K)) :=
  q.comp compactFourierCLE.symm.toLinearMap

private lemma continuous_pullbackSeminorm {q : Seminorm ℂ (CompactSchwartz K)}
    (hq : Continuous q) : Continuous (pullbackSeminorm q) :=
  hq.comp compactFourierCLE.symm.continuous

/-- **Seminorm-on-character multiplier theorem**: for every continuous `ℂ`-seminorm `q` on
`CompactSchwartz K`, the function `ω ↦ (q (charElem ω) : ℂ)` lies in $O_M(\widehat{K})$. -/
theorem isDiscreteMultiplier_seminorm_charElem {q : Seminorm ℂ (CompactSchwartz K)}
    (hq : Continuous q) :
    IsDiscreteMultiplier (fun ω : PontryaginDual K ↦ (q (charElem ω) : ℂ)) :=
  isDiscreteMultiplier_seminorm_delta (continuous_pullbackSeminorm hq)

/-- **Absolute character Schauder basis**: for every continuous `ℂ`-seminorm `q` on
`CompactSchwartz K` and every `φ : CompactSchwartz K`, the series
`∑' ω, ‖compactFourierCoeff φ ω‖ * q (charElem ω)` is summable. -/
theorem summable_norm_compactFourierCoeff_mul_seminorm {q : Seminorm ℂ (CompactSchwartz K)}
    (hq : Continuous q) (φ : CompactSchwartz K) :
    Summable (fun ω : PontryaginDual K ↦ ‖compactFourierCoeff φ ω‖ * q (charElem ω)) :=
  summable_norm_mul_seminorm_delta (continuous_pullbackSeminorm hq) (compactFourierCLE φ)

/-- The absolute character-basis majorant seminorm
`φ ↦ ∑' ω, ‖compactFourierCoeff φ ω‖ * q (charElem ω)` on `CompactSchwartz K`. -/
def compactAbsSeminorm (q : Seminorm ℂ (CompactSchwartz K)) (hq : Continuous q) :
    Seminorm ℂ (CompactSchwartz K) :=
  (absSeminorm (q.comp compactFourierCLE.symm.toLinearMap)
    (hq.comp compactFourierCLE.symm.continuous)).comp compactFourierCLE.toLinearMap

/-- Exact series formula for `compactAbsSeminorm`. -/
theorem compactAbsSeminorm_apply (q : Seminorm ℂ (CompactSchwartz K)) (hq : Continuous q)
    (φ : CompactSchwartz K) :
    compactAbsSeminorm q hq φ =
      ∑' ω : PontryaginDual K, ‖compactFourierCoeff φ ω‖ * q (charElem ω) :=
  absSeminorm_apply (q.comp compactFourierCLE.symm.toLinearMap)
    (hq.comp compactFourierCLE.symm.continuous) (compactFourierCLE φ)

/-- Every continuous seminorm `q` on `CompactSchwartz K` is dominated by
`compactAbsSeminorm q hq`. -/
theorem le_compactAbsSeminorm (q : Seminorm ℂ (CompactSchwartz K)) (hq : Continuous q) :
    q ≤ compactAbsSeminorm q hq := fun φ ↦ by
  have h := le_absSeminorm (q.comp compactFourierCLE.symm.toLinearMap)
    (hq.comp compactFourierCLE.symm.continuous) (compactFourierCLE φ)
  change q (compactFourierCLE.symm (compactFourierCLE φ)) ≤ compactAbsSeminorm q hq φ at h
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

/-- The absolute character-basis majorant `compactAbsSeminorm q hq` is continuous. -/
theorem continuous_compactAbsSeminorm (q : Seminorm ℂ (CompactSchwartz K)) (hq : Continuous q) :
    Continuous (compactAbsSeminorm q hq) :=
  (continuous_absSeminorm (q.comp compactFourierCLE.symm.toLinearMap)
    (hq.comp compactFourierCLE.symm.continuous)).comp compactFourierCLE.continuous

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] in
/-- Evaluation at `h : K` defines a multiplier `ω ↦ (ω h : ℂ)` in `O_M(PontryaginDual K)`. -/
theorem isDiscreteMultiplier_eval (h : K) :
    IsDiscreteMultiplier (fun ω : PontryaginDual K ↦ (ω h : ℂ)) :=
  isDiscreteMultiplier_iff_polyGrowth.mpr fun S ↦
    ⟨0, 1, fun ω _ ↦ by rw [pow_zero, mul_one, Circle.norm_coe]⟩

/-- Continuous left translation operator `φ ↦ (x ↦ φ (h * x))` on `CompactSchwartz K`. -/
def translateCLM (h : K) : CompactSchwartz K →L[ℂ] CompactSchwartz K :=
  compactFourierCLE.symm.toContinuousLinearMap.comp <|
    (mulByMultiplierCLM (isDiscreteMultiplier_eval h)).comp
      compactFourierCLE.toContinuousLinearMap

/-- Fourier coefficient transformation under `translateCLM h`. -/
@[simp]
theorem compactFourierCoeff_translateCLM (h : K) (φ : CompactSchwartz K) (ω : PontryaginDual K) :
    compactFourierCoeff (translateCLM h φ) ω = (ω h : ℂ) * compactFourierCoeff φ ω := by
  change compactFourierCLE (translateCLM h φ) ω = _
  simp only [translateCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, mulByMultiplierCLM_apply, compactFourierCLE_apply]

/-- Pointwise evaluation of `translateCLM h φ` is `x ↦ φ (h * x)`. -/
@[simp]
theorem translateCLM_apply (h : K) (φ : CompactSchwartz K) (x : K) :
    translateCLM h φ x = φ (h * x) := by
  have hcoeff : ∀ ω : PontryaginDual K,
      compactFourierCoeff (fun y : K ↦ φ (h * y)) ω = (ω h : ℂ) * compactFourierCoeff φ ω := by
    intro ω
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (μ := TauCeti.haarProb K) (fun y : K ↦ φ y * star (ω y : ℂ)) h
    rw [compactFourierCoeff, compactFourierCoeff, ← hinv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hmul : (ω (h * y) : ℂ) = (ω h : ℂ) * (ω y : ℂ) := by
      rw [map_mul]; exact Circle.coe_mul (ω h) (ω y)
    have hunit : (ω h : ℂ) * star (ω h : ℂ) = 1 := by
      change (ω h : ℂ) * (starRingEnd ℂ) (ω h : ℂ) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [hmul, star_mul']
    calc φ (h * y) * star (ω y : ℂ)
        = ((ω h : ℂ) * star (ω h : ℂ)) * (φ (h * y) * star (ω y : ℂ)) := by rw [hunit, one_mul]
      _ = (ω h : ℂ) * (φ (h * y) * (star (ω h : ℂ) * star (ω y : ℂ))) := by ring
  have hfun_eq : (translateCLM h φ : K → ℂ) = fun y : K ↦ φ (h * y) := by
    refine eq_of_compactFourierCoeff_eq (translateCLM h φ).continuous
      (φ.continuous.comp (continuous_const_mul h)) fun ω ↦ ?_
    rw [hcoeff ω, compactFourierCoeff_translateCLM]
  exact congrFun hfun_eq x

/-- Characters are eigenfunctions of `translateCLM h`. -/
@[simp]
theorem translateCLM_charElem (h : K) (ω : PontryaginDual K) :
    translateCLM h (charElem ω) = (ω h : ℂ) • charElem ω := by
  refine ext_of_forall fun x ↦ ?_
  rw [translateCLM_apply, coe_smul, smul_eq_mul, charElem_apply, charElem_apply, map_mul]
  exact Circle.coe_mul (ω h) (ω x)

/-- Functoriality of `DiscreteSchwartz` under group isomorphisms `e : Γ₁ ≃* Γ₂`, sending
`a ↦ a ∘ e.symm`. -/
def discreteSchwartzCongrCLE {Γ₁ Γ₂ : Type*} [CommGroup Γ₁] [CommGroup Γ₂]
    (e : Γ₁ ≃* Γ₂) : DiscreteSchwartz Γ₁ ≃L[ℂ] DiscreteSchwartz Γ₂ := by
  classical
  have hfg : ∀ (S : Finset Γ₁) (γ : Γ₁),
      e γ ∈ fgSubgroup (S.image e) ↔ γ ∈ fgSubgroup S := fun S γ ↦ by
    rw [mem_fgSubgroup_iff, mem_fgSubgroup_iff, Finset.coe_image]
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.closure (S : Set Γ₁)) =
        Subgroup.closure (e '' (S : Set Γ₁)) :=
      MonoidHom.map_closure e.toMonoidHom (S : Set Γ₁)
    rw [← hmap, Subgroup.mem_map]
    exact ⟨fun ⟨x, hx, hxe⟩ ↦ e.injective hxe ▸ hx, fun hγ ↦ ⟨γ, hγ, rfl⟩⟩
  have hwl : ∀ (S : Finset Γ₁) (γ : Γ₁), wordLen (S.image e) (e γ) = wordLen S γ := fun S γ ↦ by
    rw [wordLen_def, wordLen_def]
    congr 1; ext m
    let eS : S ≃ S.image e :=
      { toFun := fun s ↦ ⟨e s.1, Finset.mem_image_of_mem e s.2⟩
        invFun := fun t ↦ ⟨e.symm t.1, by
          obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp t.2
          rwa [← hst, e.symm_apply_apply]⟩
        left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
        right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1) }
    constructor
    · rintro ⟨n, hprod, hsum⟩
      refine ⟨fun s : S ↦ n (eS s), ?_, ?_⟩
      · apply e.injective
        rw [map_prod]
        have h1 : (∏ s : S, e ((s : Γ₁) ^ n (eS s))) = ∏ t : S.image e, (t : Γ₂) ^ n t := by
          refine Fintype.prod_equiv eS _ _ fun s ↦ ?_
          rw [map_zpow]; rfl
        exact h1.trans hprod
      · exact (Fintype.sum_equiv eS _ _ fun _ ↦ rfl).trans hsum
    · rintro ⟨n, hprod, hsum⟩
      refine ⟨fun t : S.image e ↦ n (eS.symm t), ?_, ?_⟩
      · have h1 : (∏ t : S.image e, (t : Γ₂) ^ n (eS.symm t)) =
            ∏ s : S, e ((s : Γ₁) ^ n s) := by
          refine (Fintype.prod_equiv eS _ _ fun s ↦ ?_).symm
          rw [map_zpow, Equiv.symm_apply_apply]; rfl
        rw [h1, ← map_prod, hprod]
      · exact ((Fintype.sum_equiv eS _ _ fun s ↦ by
          change (n s).natAbs = (n (eS.symm (eS s))).natAbs
          rw [eS.symm_apply_apply]).symm).trans hsum
  have hstep_map : ∀ (S : Finset Γ₁) (a : DiscreteSchwartzStep S),
      IsRapidDecayOn (S.image e) (fun g : Γ₂ ↦ a (e.symm g)) := fun S a ↦
    ⟨fun g hg ↦ a.apply_eq_zero_of_notMem fun hmem ↦
      hg (by simpa [e.apply_symm_apply] using (hfg S (e.symm g)).mpr hmem),
    fun k ↦ let ⟨C, hC⟩ := a.rapidDecay.2 k
      ⟨C, fun g hg ↦ by
        have hmem : e.symm g ∈ fgSubgroup S :=
          (hfg S (e.symm g)).mp (by simpa [e.apply_symm_apply] using hg)
        have hlen : wordLen (S.image e) g = wordLen S (e.symm g) := by
          simpa [e.apply_symm_apply] using hwl S (e.symm g)
        rw [hlen]; exact hC (e.symm g) hmem⟩⟩
  let toStep : ∀ S : Finset Γ₁,
      DiscreteSchwartzStep S →L[ℂ] DiscreteSchwartzStep (S.image e) := fun S ↦
    let f : DiscreteSchwartzStep S →ₗ[ℂ] DiscreteSchwartzStep (S.image e) :=
      { toFun := fun a ↦ ⟨fun g ↦ a (e.symm g), hstep_map S a⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
    { __ := f
      cont := (DiscreteSchwartzStep.withSeminorms_stepSeminorm S).continuous_of_isBounded
        (DiscreteSchwartzStep.withSeminorms_stepSeminorm (S.image e)) f fun k ↦
        ⟨{k}, 1, fun a ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          change stepSeminorm (S.image e) k (f a) ≤ stepSeminorm S k a
          rw [stepSeminorm_apply]; refine ciSup_le fun g ↦ ?_
          have hmem : e.symm (g : Γ₂) ∈ fgSubgroup S :=
            (hfg S (e.symm g.1)).mp (by simp [e.apply_symm_apply, g.2])
          have hlen : wordLen (S.image e) (g : Γ₂) = wordLen S (e.symm g.1) := by
            simpa [e.apply_symm_apply] using hwl S (e.symm g.1)
          rw [hlen]
          exact weight_mul_norm_le_stepSeminorm S k a ⟨e.symm g.1, hmem⟩⟩ }
  let fwd : DiscreteSchwartz Γ₁ →L[ℂ] DiscreteSchwartz Γ₂ :=
    let f : DiscreteSchwartz Γ₁ →ₗ[ℂ] DiscreteSchwartz Γ₂ :=
      { toFun := fun a ↦ ⟨fun g ↦ a (e.symm g),
          let ⟨S, hS⟩ := a.isSchwartz; ⟨S.image e, hstep_map S ⟨a.toFun, hS⟩⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ DiscreteSchwartz.ext_of_forall fun _ ↦ rfl }
    { __ := f
      cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset Γ₁ ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ) f).mpr fun S ↦
        (DiscreteSchwartz.ofStepCLM (S.image e)).continuous.comp (toStep S).continuous }
  have hstep_inv : ∀ (S : Finset Γ₂) (b : DiscreteSchwartzStep S),
      IsRapidDecayOn (S.image e.symm) (fun g : Γ₁ ↦ b (e g)) := fun S b ↦ by
    have himg : (S.image e.symm).image e = S := by ext x; simp [Finset.mem_image]
    have hfg' : ∀ γ : Γ₁, γ ∈ fgSubgroup (S.image e.symm) ↔ e γ ∈ fgSubgroup S := fun γ ↦ by
      simpa [himg] using (hfg (S.image e.symm) γ).symm
    have hwl' : ∀ γ : Γ₁, wordLen (S.image e.symm) γ = wordLen S (e γ) := fun γ ↦ by
      simpa [himg] using (hwl (S.image e.symm) γ).symm
    refine ⟨fun g hg ↦ b.apply_eq_zero_of_notMem fun hmem ↦ hg ((hfg' g).mpr hmem),
      fun k ↦ let ⟨C, hC⟩ := b.rapidDecay.2 k
        ⟨C, fun g hg ↦ by rw [hwl' g]; exact hC (e g) ((hfg' g).mp hg)⟩⟩
  let invStep : ∀ S : Finset Γ₂,
      DiscreteSchwartzStep S →L[ℂ] DiscreteSchwartzStep (S.image e.symm) := fun S ↦
    let f : DiscreteSchwartzStep S →ₗ[ℂ] DiscreteSchwartzStep (S.image e.symm) :=
      { toFun := fun b ↦ ⟨fun g ↦ b (e g), hstep_inv S b⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
    { __ := f
      cont := (DiscreteSchwartzStep.withSeminorms_stepSeminorm S).continuous_of_isBounded
        (DiscreteSchwartzStep.withSeminorms_stepSeminorm (S.image e.symm)) f fun k ↦
        ⟨{k}, 1, fun b ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          change stepSeminorm (S.image e.symm) k (f b) ≤ stepSeminorm S k b
          rw [stepSeminorm_apply]; refine ciSup_le fun g ↦ ?_
          have himg : (S.image e.symm).image e = S := by ext x; simp [Finset.mem_image]
          have hmem : e (g : Γ₁) ∈ fgSubgroup S := by
            simpa [himg] using (hfg (S.image e.symm) g.1).mpr g.2
          have hlen : wordLen (S.image e.symm) (g : Γ₁) = wordLen S (e g.1) := by
            simpa [himg] using (hwl (S.image e.symm) g.1).symm
          rw [hlen]
          exact weight_mul_norm_le_stepSeminorm S k b ⟨e g.1, hmem⟩⟩ }
  let bwd : DiscreteSchwartz Γ₂ →L[ℂ] DiscreteSchwartz Γ₁ :=
    let f : DiscreteSchwartz Γ₂ →ₗ[ℂ] DiscreteSchwartz Γ₁ :=
      { toFun := fun b ↦ ⟨fun g ↦ b (e g),
          let ⟨S, hS⟩ := b.isSchwartz; ⟨S.image e.symm, hstep_inv S ⟨b.toFun, hS⟩⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ DiscreteSchwartz.ext_of_forall fun _ ↦ rfl }
    { __ := f
      cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset Γ₂ ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ) f).mpr fun S ↦
        (DiscreteSchwartz.ofStepCLM (S.image e.symm)).continuous.comp (invStep S).continuous }
  exact
    { toLinearEquiv :=
        { toFun := fwd
          invFun := bwd
          map_add' := fwd.map_add
          map_smul' := fwd.map_smul
          left_inv := fun a ↦ DiscreteSchwartz.ext_of_forall fun g ↦ by
            change a (e.symm (e g)) = a g; rw [e.symm_apply_apply]
          right_inv := fun b ↦ DiscreteSchwartz.ext_of_forall fun g ↦ by
            change b (e (e.symm g)) = b g; rw [e.apply_symm_apply] }
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }

@[simp]
theorem discreteSchwartzCongrCLE_apply {Γ₁ Γ₂ : Type*} [CommGroup Γ₁] [CommGroup Γ₂]
    (e : Γ₁ ≃* Γ₂) (a : DiscreteSchwartz Γ₁) (g : Γ₂) :
    discreteSchwartzCongrCLE e a g = a (e.symm g) :=
  rfl

/-- **Functoriality of `CompactSchwartz`**: a topological group isomorphism `e : K₁ ≃ₜ* K₂`
induces a topological linear isomorphism `CompactSchwartz K₁ ≃L[ℂ] CompactSchwartz K₂` via
pushforward `φ ↦ φ ∘ e.symm`. -/
def congrCLE {K₁ K₂ : Type*} [CommGroup K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁]
    [CompactSpace K₁] [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [CommGroup K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂]
    [CompactSpace K₂] [T2Space K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    (e : K₁ ≃ₜ* K₂) : CompactSchwartz K₁ ≃L[ℂ] CompactSchwartz K₂ :=
  let eHom : K₁ →ₜ* K₂ := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let eSymmHom : K₂ →ₜ* K₁ := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  let dualEquiv : PontryaginDual K₁ ≃* PontryaginDual K₂ :=
    { toFun := PontryaginDual.map eSymmHom
      invFun := PontryaginDual.map eHom
      left_inv := fun ω ↦ PontryaginDual.ext fun x ↦ by
        simp [PontryaginDual.map_apply, eHom, eSymmHom]
      right_inv := fun η ↦ PontryaginDual.ext fun y ↦ by
        simp [PontryaginDual.map_apply, eHom, eSymmHom]
      map_mul' := fun ω₁ ω₂ ↦ PontryaginDual.ext fun y ↦ by
        simp [PontryaginDual.map_apply, PontryaginDual.mul_apply] }
  (compactFourierCLE.trans (discreteSchwartzCongrCLE dualEquiv)).trans compactFourierCLE.symm

@[simp]
theorem congrCLE_apply {K₁ K₂ : Type*} [CommGroup K₁] [TopologicalSpace K₁]
    [IsTopologicalGroup K₁] [CompactSpace K₁] [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [CommGroup K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂]
    [CompactSpace K₂] [T2Space K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    (e : K₁ ≃ₜ* K₂) (φ : CompactSchwartz K₁) (y : K₂) :
    congrCLE e φ y = φ (e.symm y) := by
  have hmap_haar : Measure.map e (TauCeti.haarProb K₁) = TauCeti.haarProb K₂ := by
    have : (Measure.map e (TauCeti.haarProb K₁)).IsHaarMeasure :=
      e.isHaarMeasure_map (TauCeti.haarProb K₁)
    have : IsProbabilityMeasure (Measure.map e (TauCeti.haarProb K₁)) :=
      (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure
      (Measure.map e (TauCeti.haarProb K₁)) (TauCeti.haarProb K₂)
  let eHom : K₁ →ₜ* K₂ := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  have hfun_eq : (congrCLE e φ : K₂ → ℂ) = fun z ↦ φ (e.symm z) := by
    refine eq_of_compactFourierCoeff_eq (congrCLE e φ).continuous
      (φ.continuous.comp e.symm.continuous) fun η ↦ ?_
    change compactFourierCLE (congrCLE e φ) η = _
    have hlhs : compactFourierCLE (congrCLE e φ) η =
        compactFourierCoeff φ (PontryaginDual.map eHom η) := by
      simp [congrCLE, discreteSchwartzCongrCLE_apply, eHom]
    rw [hlhs, compactFourierCoeff, compactFourierCoeff, ← hmap_haar]
    have hmap_int : ∫ z : K₂, φ (e.symm z) * star (η z : ℂ)
        ∂(Measure.map e (TauCeti.haarProb K₁)) =
        ∫ x : K₁, φ (e.symm (e x)) * star (η (e x) : ℂ) ∂(TauCeti.haarProb K₁) :=
      integral_map_equiv e.toHomeomorph.toMeasurableEquiv _
    rw [hmap_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hpt : PontryaginDual.map eHom η x = η (e x) := PontryaginDual.map_apply eHom η x
    rw [hpt, e.symm_apply_apply]
  exact congrFun hfun_eq y

end CompactSchwartz

end CharacterBasisAndAction

/-! ### Exact Coincidence with `SmoothPeriodic L` on `Multiplicative (AddCircle L)` -/

section AddCircleCoincidence

variable (L : ℝ)

/-- Explicit continuous unitary character on `Multiplicative (AddCircle L)` attached to `n : ℤ`. -/
def addCircleChar (n : ℤ) : PontryaginDual (Multiplicative (AddCircle L)) where
  toMonoidHom :=
    { toFun := fun x ↦ AddCircle.toCircle (n • Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, smul_add, AddCircle.toCircle_add] }
  continuous_toFun :=
    AddCircle.continuous_toCircle.comp ((continuous_zsmul n).comp continuous_toAdd)

@[simp]
theorem addCircleChar_apply (n : ℤ) (x : Multiplicative (AddCircle L)) :
    (addCircleChar L n x : ℂ) = fourier n (Multiplicative.toAdd x) :=
  (fourier_apply (T := L) (n := n) (x := Multiplicative.toAdd x)).symm

/-- **Pontryagin dual of the circle group**: canonical group isomorphism
`Multiplicative ℤ ≃* PontryaginDual (Multiplicative (AddCircle L))`. -/
def addCirclePontryaginDualEquivInt [hL : Fact (0 < L)] :
    Multiplicative ℤ ≃* PontryaginDual (Multiplicative (AddCircle L)) :=
  let toHom : Multiplicative ℤ →* PontryaginDual (Multiplicative (AddCircle L)) :=
    { toFun := fun n ↦ addCircleChar L (Multiplicative.toAdd n)
      map_one' := PontryaginDual.ext fun x ↦ by
        apply Circle.ext
        simp [addCircleChar_apply]
      map_mul' := fun m n ↦ PontryaginDual.ext fun x ↦ by
        apply Circle.ext
        rw [PontryaginDual.mul_apply, Circle.coe_mul, addCircleChar_apply, addCircleChar_apply,
          addCircleChar_apply, toAdd_mul, fourier_add] }
  MulEquiv.ofBijective toHom
    ⟨by
      intro m n h
      apply Multiplicative.toAdd.injective
      by_contra hne
      have hint : ∫ x : AddCircle L,
          fourier (Multiplicative.toAdd m) x * star (fourier (Multiplicative.toAdd n) x)
          ∂AddCircle.haarAddCircle = 1 := by
        have h1 : (fun x : AddCircle L ↦
            fourier (Multiplicative.toAdd m) x * star (fourier (Multiplicative.toAdd n) x)) =
            fun _ ↦ (1 : ℂ) := funext fun x ↦ by
          have hx : fourier (Multiplicative.toAdd m) x = fourier (Multiplicative.toAdd n) x := by
            have := congrArg (fun χ : PontryaginDual (Multiplicative (AddCircle L)) ↦
              (χ (Multiplicative.ofAdd x) : ℂ)) h
            simpa [toHom, addCircleChar_apply] using this
          rw [hx, fourier_apply]
          change ((AddCircle.toCircle (Multiplicative.toAdd n • x) : ℂ)) *
            (starRingEnd ℂ) (AddCircle.toCircle (Multiplicative.toAdd n • x) : ℂ) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
          norm_num
        rw [h1]
        simp
      have hzero : ∫ x : AddCircle L,
          fourier (Multiplicative.toAdd m) x * star (fourier (Multiplicative.toAdd n) x)
          ∂AddCircle.haarAddCircle = 0 := by
        have hinner : ∫ x : AddCircle L,
            fourier (Multiplicative.toAdd m) x * star (fourier (Multiplicative.toAdd n) x)
            ∂AddCircle.haarAddCircle =
            ⟪ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
                (fourier (Multiplicative.toAdd n)),
              ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
                (fourier (Multiplicative.toAdd m))⟫_ℂ :=
          (ContinuousMap.inner_toLp AddCircle.haarAddCircle _ _).symm
        rw [hinner]
        have hortho := (orthonormal_fourier (T := L)).2 (Ne.symm hne)
        simpa [fourierLp] using hortho
      exact one_ne_zero (hint.symm.trans hzero),
    by
      intro χ
      let ψ : AddChar (AddCircle L) ℂ :=
        { toFun := fun x : AddCircle L ↦ (χ (Multiplicative.ofAdd x) : ℂ)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by
            rw [ofAdd_add, map_mul, Circle.coe_mul] }
      have hψ_cont : Continuous ψ :=
        continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)
      obtain ⟨n, hn⟩ := AddChar.exists_fourierAddChar_eq (T := L) ψ hψ_cont
      refine ⟨Multiplicative.ofAdd n, PontryaginDual.ext fun x ↦ Circle.ext ?_⟩
      change (addCircleChar L n x : ℂ) = (χ x : ℂ)
      rw [addCircleChar_apply]
      simpa [ψ] using DFunLike.congr_fun hn (Multiplicative.toAdd x)⟩

@[simp]
theorem addCirclePontryaginDualEquivInt_apply [Fact (0 < L)] (n : ℤ)
    (x : Multiplicative (AddCircle L)) :
    (addCirclePontryaginDualEquivInt L (Multiplicative.ofAdd n) x : ℂ) =
      fourier n (Multiplicative.toAdd x) :=
  addCircleChar_apply L n x

/-- `fgSubgroup {Multiplicative.ofAdd (1 : ℤ)} = ⊤` in `Multiplicative ℤ`. -/
theorem fgSubgroup_singleton_one_int_eq_top :
    fgSubgroup ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [hg]
  exact Subgroup.zpow_mem _ (subset_fgSubgroup (Finset.mem_singleton_self _)) _

/-- The word length with respect to `{Multiplicative.ofAdd (1 : ℤ)}` in `Multiplicative ℤ`
equals `n.natAbs`. -/
theorem wordLen_singleton_one_int (n : ℤ) :
    wordLen ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ))
      (Multiplicative.ofAdd n) = n.natAbs := by
  set S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let s₀ : S := ⟨Multiplicative.ofAdd (1 : ℤ), Finset.mem_singleton_self _⟩
  have huniq : ∀ s : S, s = s₀ := fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2)
  apply le_antisymm
  · let c : S → ℤ := fun _ ↦ n
    have hprod : (∏ s : S, (s : Multiplicative ℤ) ^ c s) = Multiplicative.ofAdd n := by
      rw [Finset.prod_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs)
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]
      apply Multiplicative.toAdd.injective; simp [c, s₀]
    have hsum : ∑ s : S, (c s).natAbs = n.natAbs := by
      rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs)
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]
    exact (wordLen_le_of_eq c hprod).trans_eq hsum
  · obtain ⟨c, hprod, hsum⟩ := exists_coeff_wordLen (S := S) (γ := Multiplicative.ofAdd n)
      (by rw [fgSubgroup_singleton_one_int_eq_top]; trivial)
    have hprod' : (∏ s : S, (s : Multiplicative ℤ) ^ c s) = Multiplicative.ofAdd (c s₀) := by
      rw [Finset.prod_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs)
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]
      apply Multiplicative.toAdd.injective; simp [s₀]
    have hc : c s₀ = n := Multiplicative.ofAdd.injective (hprod'.symm.trans hprod)
    have hsum' : ∑ s : S, (c s).natAbs = n.natAbs := by
      rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs)
        (fun h ↦ absurd (Finset.mem_univ s₀) h), hc]
    exact (hsum'.symm.trans hsum).le

/-- **Collapse of the inductive limit on `ℤ`**: `DiscreteSchwartz (Multiplicative ℤ)` is
topologically linearly isomorphic to the Fréchet Köthe sequence space
`KotheSeqSpace ℂ rapidDecayIntMatrix 1`. -/
def discreteSchwartzIntCLE :
    DiscreteSchwartz (Multiplicative ℤ) ≃L[ℂ] KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
  let S₀ : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hS₀_top : fgSubgroup S₀ = ⊤ := fgSubgroup_singleton_one_int_eq_top
  let eIdx : fgSubgroup S₀ ≃ ℤ :=
    { toFun := fun g ↦ Multiplicative.toAdd (g : Multiplicative ℤ)
      invFun := fun n ↦ ⟨Multiplicative.ofAdd n, by rw [hS₀_top]; trivial⟩
      left_inv := fun g ↦ Subtype.ext (by simp)
      right_inv := fun n ↦ by simp }
  have hmat : ∀ (g : fgSubgroup S₀) (k : ℕ),
      stepKotheMatrix S₀ g k = rapidDecayIntMatrix (eIdx g) k := fun g k ↦ by
    rw [stepKotheMatrix_apply, rapidDecayIntMatrix_apply]
    have hwl := wordLen_singleton_one_int (eIdx g)
    simpa [eIdx, S₀] using congrArg (fun m : ℕ ↦ (1 + (m : ℝ)) ^ k) hwl
  let kotheIso : KotheSeqSpace ℂ (stepKotheMatrix S₀) 1 ≃L[ℂ]
      KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
    let lin : KotheSeqSpace ℂ (stepKotheMatrix S₀) 1 ≃ₗ[ℂ]
        KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
      { toFun := fun x ↦ ⟨fun n ↦ x (eIdx.symm n),
          (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr fun k ↦
            ((eIdx.symm.summable_iff).mpr
              ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k)).congr fun n ↦ by
                simp only [Function.comp_apply, Real.rpow_one, hmat, eIdx.apply_symm_apply]⟩
        invFun := fun y ↦ ⟨fun g ↦ y (eIdx g),
          (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr fun k ↦
            ((eIdx.summable_iff).mpr
              ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp y.mem k)).congr fun g ↦ by
                simp only [Function.comp_apply, Real.rpow_one, hmat]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ KotheSeqSpace.ext_of_forall fun g ↦ by simp
        right_inv := fun y ↦ KotheSeqSpace.ext_of_forall fun n ↦ by simp }
    have hnorm : ∀ k (x : KotheSeqSpace ℂ (stepKotheMatrix S₀) 1),
        KotheSeqSpace.seminorm ℂ rapidDecayIntMatrix 1 k (lin x) =
          KotheSeqSpace.seminorm ℂ (stepKotheMatrix S₀) 1 k x := fun k x ↦ by
      rw [KotheSeqSpace.seminorm_eq_tsum le_rfl, KotheSeqSpace.seminorm_eq_tsum le_rfl]
      simp only [Real.rpow_one, one_div, inv_one]
      rw [← eIdx.symm.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      change ‖x (eIdx.symm n)‖ * rapidDecayIntMatrix n k =
        ‖x (eIdx.symm n)‖ * stepKotheMatrix S₀ (eIdx.symm n) k
      rw [hmat (eIdx.symm n) k, eIdx.apply_symm_apply]
    { toLinearEquiv := lin
      continuous_toFun :=
        (KotheSeqSpace.withSeminorms ℂ (stepKotheMatrix S₀) 1).continuous_of_isBounded
          (KotheSeqSpace.withSeminorms ℂ rapidDecayIntMatrix 1) lin.toLinearMap fun k ↦
          ⟨{k}, 1, fun x ↦ by simp [Finset.sup_singleton, hnorm k x]⟩
      continuous_invFun :=
        (KotheSeqSpace.withSeminorms ℂ rapidDecayIntMatrix 1).continuous_of_isBounded
          (KotheSeqSpace.withSeminorms ℂ (stepKotheMatrix S₀) 1) lin.symm.toLinearMap fun k ↦
          ⟨{k}, 1, fun y ↦ by
            have h := hnorm k (lin.symm y); simp only [LinearEquiv.apply_symm_apply] at h
            simp [Finset.sup_singleton, h]⟩ }
  let stepToFull : DiscreteSchwartzStep S₀ ≃L[ℂ] DiscreteSchwartz (Multiplicative ℤ) :=
    let invLin : DiscreteSchwartz (Multiplicative ℤ) →ₗ[ℂ] DiscreteSchwartzStep S₀ :=
      { toFun := fun a ↦
          let S := a.isSchwartz.choose
          let hS := a.isSchwartz.choose_spec
          stepInclCLM (by rw [hS₀_top]; exact le_top) (⟨a.toFun, hS⟩ : DiscreteSchwartzStep S)
        map_add' := fun a b ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl
        map_smul' := fun c a ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
    have hinv_cont : Continuous invLin :=
      (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset (Multiplicative ℤ) ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ)
        invLin).mpr fun S ↦
        (stepInclCLM (S₁ := S) (S₂ := S₀) (by rw [hS₀_top]; exact le_top)).continuous.congr
          fun a ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl
    { toLinearEquiv :=
        { toFun := DiscreteSchwartz.ofStep S₀
          invFun := invLin
          map_add' := (DiscreteSchwartz.ofStep S₀).map_add
          map_smul' := (DiscreteSchwartz.ofStep S₀).map_smul
          left_inv := fun a ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl
          right_inv := fun a ↦ DiscreteSchwartz.ext_of_forall fun _ ↦ rfl }
      continuous_toFun := (DiscreteSchwartz.ofStepCLM S₀).continuous
      continuous_invFun := hinv_cont }
  (stepToFull.symm.trans (stepEquivKothe S₀)).trans kotheIso

@[simp]
theorem discreteSchwartzIntCLE_apply (a : DiscreteSchwartz (Multiplicative ℤ)) (n : ℤ) :
    discreteSchwartzIntCLE a n = a (Multiplicative.ofAdd n) :=
  rfl

/-- **Exact coincidence $S(\mathbb{R} / L\mathbb{Z}) \simeq_L C^\infty(\mathrm{AddCircle}\;L,
\mathbb{C})$**: canonical topological linear isomorphism between
`CompactSchwartz (Multiplicative (AddCircle L))` and `SmoothPeriodic L`. -/
def compactSchwartzAddCircleCLE [Fact (0 < L)] :
    CompactSchwartz (Multiplicative (AddCircle L)) ≃L[ℂ] SmoothPeriodic L :=
  ((compactFourierCLE.trans
    (CompactSchwartz.discreteSchwartzCongrCLE (addCirclePontryaginDualEquivInt L).symm)).trans
    discreteSchwartzIntCLE).trans (smoothPeriodicFourierCLE L).symm

/-- Pointwise evaluation of `compactSchwartzAddCircleCLE L φ` is
`x ↦ φ (Multiplicative.ofAdd x)`. -/
@[simp]
theorem compactSchwartzAddCircleCLE_apply [Fact (0 < L)]
    (φ : CompactSchwartz (Multiplicative (AddCircle L))) (x : AddCircle L) :
    compactSchwartzAddCircleCLE L φ x = φ (Multiplicative.ofAdd x) := by
  have hcoeff : ∀ n : ℤ,
      fourierCoeff (fun y : AddCircle L ↦ φ (Multiplicative.ofAdd y)) n =
        compactFourierCoeff φ (addCirclePontryaginDualEquivInt L (Multiplicative.ofAdd n)) := by
    intro n
    rw [fourierCoeff, compactFourierCoeff, TauCeti.haarProb_eq_haarAddCircle]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change fourier (-n) y * φ (Multiplicative.ofAdd y) =
      φ (Multiplicative.ofAdd y) *
        star (addCirclePontryaginDualEquivInt L (Multiplicative.ofAdd n) (Multiplicative.ofAdd y) :
          ℂ)
    rw [addCirclePontryaginDualEquivInt_apply, toAdd_ofAdd, fourier_neg, mul_comm]
    rfl
  have hsymm : compactSchwartzAddCircleCLE L φ x =
      ∑' n : ℤ, fourierCoeff (fun y : AddCircle L ↦ φ (Multiplicative.ofAdd y)) n *
        fourier n x := by
    change (smoothPeriodicFourierCLE L).symm _ x = _
    rw [smoothPeriodicFourierCLE_symm_apply]
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff n]
    rfl
  rw [hsymm]
  let f : C(AddCircle L, ℂ) :=
    ⟨fun y : AddCircle L ↦ φ (Multiplicative.ofAdd y), φ.continuous.comp continuous_ofAdd⟩
  have hsum : Summable (fourierCoeff f) := by
    have h1 : Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖) := by
      have hc : (fun n : ℤ ↦ ‖fourierCoeff f n‖) =
          fun n : ℤ ↦ ‖compactFourierCoeff φ
            (addCirclePontryaginDualEquivInt L (Multiplicative.ofAdd n))‖ :=
        funext fun n ↦ congrArg norm (hcoeff n)
      rw [hc]
      exact (compactFourierCLE φ).summable_norm.comp_injective
        ((addCirclePontryaginDualEquivInt L).injective.comp Multiplicative.ofAdd.injective)
    exact .of_norm h1
  simpa [f, smul_eq_mul] using (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq

end AddCircleCoincidence

end LocallyConvex.PeriodicSchauder
