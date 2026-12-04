/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Adelic Periodic Fourier Series and Archimedean Integration by Parts

Under standard Lean axioms, building on `PaperLib.NumberTheory.AdelicTheta.AdelicFourier` and
`PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv`, this module establishes
the invariant
probability Haar measure on $F \backslash \mathbb{A}_F$ together with the absolutely convergent
Fourier series expansion and archimedean derivative identity for smooth $F$-periodic functions on
$\mathbb{A}_F$:

1. **Additive quotient probability measure and smooth $F$-periodic functions**:
   `AutomorphicForm.AdelicAddQuotient`, `AutomorphicForm.adelicAddQuotientProbMeasure`,
   `AutomorphicForm.isProbabilityMeasure_adelicAddQuotientProbMeasure`,
   `AutomorphicForm.IsSmoothAdelicPeriodic`, `AutomorphicForm.adelicPeriodicFourierCoeff`, and
   `AutomorphicForm.adelicPeriodicFourierCoeff_zero`.
2. **Fourier series expansion and archimedean derivative formula**:
   `AutomorphicForm.adelicPeriodic_fourier_hasSum`, `AutomorphicForm.adelicArchDirDeriv`,
   `AutomorphicForm.isSmoothAdelicPeriodic_adelicArchDirDeriv`, and
   `AutomorphicForm.adelicPeriodicFourierCoeff_deriv`.

## Main declarations

- `AutomorphicForm.AdelicAddQuotient`, `AutomorphicForm.adelicAddQuotientProbMeasure`,
  `AutomorphicForm.isProbabilityMeasure_adelicAddQuotientProbMeasure`,
  `AutomorphicForm.isAddHaarMeasure_adelicAddQuotientProbMeasure`,
  `AutomorphicForm.IsSmoothAdelicPeriodic`, `AutomorphicForm.adelicPeriodicFourierCoeff`,
  `AutomorphicForm.adelicPeriodicFourierCoeff_zero_fun`,
  `AutomorphicForm.adelicPeriodicFourierCoeff_zero`.
- `AutomorphicForm.adelicPeriodic_fourier_hasSum`, `AutomorphicForm.adelicArchDirDeriv`,
  `AutomorphicForm.adelicArchDirDeriv_zero_vec`,
  `AutomorphicForm.isSmoothAdelicPeriodic_adelicArchDirDeriv`,
  `AutomorphicForm.adelicPeriodicFourierCoeff_deriv`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise
open scoped Real SchwartzMap nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

/-! ### 1. Additive Quotient Probability Measure and Smooth $F$-Periodic Functions -/

section PeriodicDefs

/-- The compact additive adele quotient $F \backslash \mathbb{A}_F$. -/
abbrev AdelicAddQuotient (F : Type*) [Field F] [NumberField F] : Type _ :=
  AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F

private lemma secondCountableTopology_adelicAddQuotient (F : Type*) [Field F] [NumberField F] :
    SecondCountableTopology (AdelicAddQuotient F) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
  exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology

/-- Normalized translation-invariant Borel Haar probability measure on
$F \backslash \mathbb{A}_F$. -/
def adelicAddQuotientProbMeasure (F : Type*) [Field F] [NumberField F] :
    @Measure (AdelicAddQuotient F) (borel (AdelicAddQuotient F)) := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  let Ktop : TopologicalSpace.PositiveCompacts (AdelicAddQuotient F) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by
        rw [interior_univ]
        exact ⟨0, Set.mem_univ 0⟩ }
  exact Measure.addHaarMeasure Ktop

/-- `adelicAddQuotientProbMeasure F` is a probability measure on $F \backslash \mathbb{A}_F$. -/
theorem isProbabilityMeasure_adelicAddQuotientProbMeasure (F : Type*) [Field F] [NumberField F] :
    @IsProbabilityMeasure (AdelicAddQuotient F) (borel (AdelicAddQuotient F))
      (adelicAddQuotientProbMeasure F) := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  refine ⟨?_⟩
  let Ktop : TopologicalSpace.PositiveCompacts (AdelicAddQuotient F) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by
        rw [interior_univ]
        exact ⟨0, Set.mem_univ 0⟩ }
  exact Measure.addHaarMeasure_self (K₀ := Ktop)

/-- `adelicAddQuotientProbMeasure F` is an additive Haar measure on $F \backslash \mathbb{A}_F$. -/
theorem isAddHaarMeasure_adelicAddQuotientProbMeasure (F : Type*) [Field F] [NumberField F] :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    Measure.IsAddHaarMeasure (adelicAddQuotientProbMeasure F) := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  let Ktop : TopologicalSpace.PositiveCompacts (AdelicAddQuotient F) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by
        rw [interior_univ]
        exact ⟨0, Set.mem_univ 0⟩ }
  exact Measure.isAddHaarMeasure_addHaarMeasure Ktop

/-- Smoothness and $F$-periodicity of $h : \mathbb{A}_F \to \mathbb{C}$ with invariance fractional
ideal $I$. -/
@[expose] def IsSmoothAdelicPeriodic {F : Type*} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (h : AdeleRing (𝓞 F) F → ℂ) : Prop :=
  (∀ (x : AdeleRing (𝓞 F) F) (q : F), h (x + algebraMap F (AdeleRing (𝓞 F) F) q) = h x) ∧
  (∀ (x_inf : InfiniteAdeleRing F) (x_f y_f : FiniteAdeleRing (𝓞 F) F),
    y_f ∈ finiteIdealSubgroup F I → h (x_inf, x_f + y_f) = h (x_inf, x_f)) ∧
  (∀ x_f : FiniteAdeleRing (𝓞 F) F,
    ContDiff ℝ (⊤ : ℕ∞) (fun u : mixedSpace F ↦
      h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u, x_f)))

private def periodicTwistedQuotFun {F : Type*} [Field F] [NumberField F]
    (h : AdeleRing (𝓞 F) F → ℂ) (ξ : F) : AdelicAddQuotient F → ℂ :=
  if hper : ∀ (x : AdeleRing (𝓞 F) F) (q : F),
      h (x + algebraMap F (AdeleRing (𝓞 F) F) q) = h x then
    Quotient.lift (fun x : AdeleRing (𝓞 F) F ↦
        h x * adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)))
      (fun a b hab ↦ by
        have hsub : -a + b ∈ AdeleRing.principalSubgroup (𝓞 F) F :=
          QuotientAddGroup.leftRel_apply.mp hab
        obtain ⟨q, hq⟩ := hsub
        have hb : b = a + algebraMap F (AdeleRing (𝓞 F) F) q := by
          calc b = a + (-a + b) := by abel
            _ = a + algebraMap F (AdeleRing (𝓞 F) F) q := by rw [← hq]
        rw [hb, hper a q]
        congr 1
        have hmul : -(algebraMap F (AdeleRing (𝓞 F) F) ξ *
            (a + algebraMap F (AdeleRing (𝓞 F) F) q)) =
            -(algebraMap F (AdeleRing (𝓞 F) F) ξ * a) +
              algebraMap F (AdeleRing (𝓞 F) F) (-(ξ * q)) := by
          rw [map_neg, map_mul]
          ring
        rw [hmul, adelicChar_add, adelicChar_algebraMap, mul_one])
  else 0

private lemma periodicTwistedQuotFun_mk {F : Type*} [Field F] [NumberField F]
    {h : AdeleRing (𝓞 F) F → ℂ}
    (hper : ∀ (x : AdeleRing (𝓞 F) F) (q : F),
      h (x + algebraMap F (AdeleRing (𝓞 F) F) q) = h x)
    (ξ : F) (x : AdeleRing (𝓞 F) F) :
    periodicTwistedQuotFun h ξ (QuotientAddGroup.mk x) =
      h x * adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) := by
  dsimp only [periodicTwistedQuotFun]
  rw [dite_eq_left_of_eq_true (eq_true hper)]
  rfl

/-- The $\xi$-th global Fourier coefficient $c_\xi(h) = \int_{F \backslash \mathbb{A}_F}
\widetilde{h}(q)\,\psi_F(-\xi q)\,d\mu_{F \backslash \mathbb{A}_F}(q)$. -/
def adelicPeriodicFourierCoeff {F : Type*} [Field F] [NumberField F]
    (h : AdeleRing (𝓞 F) F → ℂ) (ξ : F) : ℂ := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  exact ∫ q : AdelicAddQuotient F, periodicTwistedQuotFun h ξ q ∂adelicAddQuotientProbMeasure F

@[simp, grind =]
theorem adelicPeriodicFourierCoeff_zero_fun {F : Type*} [Field F] [NumberField F] (ξ : F) :
    adelicPeriodicFourierCoeff (0 : AdeleRing (𝓞 F) F → ℂ) ξ = 0 := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  change (∫ q : AdelicAddQuotient F,
    periodicTwistedQuotFun 0 ξ q ∂adelicAddQuotientProbMeasure F) = 0
  have h0 : ∀ q : AdelicAddQuotient F, periodicTwistedQuotFun 0 ξ q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [periodicTwistedQuotFun_mk (fun _ _ ↦ rfl) ξ x, Pi.zero_apply, zero_mul]
  simp_rw [h0]
  exact integral_zero _ _

/-- At $\xi = 0$, `adelicPeriodicFourierCoeff h 0` agrees with the invariant probability integral
of $\widetilde{h}$ over $F \backslash \mathbb{A}_F$. -/
theorem adelicPeriodicFourierCoeff_zero {F : Type*} [Field F] [NumberField F]
    {h : AdeleRing (𝓞 F) F → ℂ}
    (hper : ∀ (x : AdeleRing (𝓞 F) F) (q : F),
      h (x + algebraMap F (AdeleRing (𝓞 F) F) q) = h x) :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    adelicPeriodicFourierCoeff h 0 =
      ∫ q : AdelicAddQuotient F,
        Quotient.lift h (fun a b hab ↦ by
          obtain ⟨r, hr⟩ := QuotientAddGroup.leftRel_apply.mp hab
          have hb : b = a + algebraMap F (AdeleRing (𝓞 F) F) r := by
            calc b = a + (-a + b) := by abel
              _ = a + algebraMap F (AdeleRing (𝓞 F) F) r := by rw [← hr]
          rw [hb, hper a r]) q ∂adelicAddQuotientProbMeasure F := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  change ∫ q : AdelicAddQuotient F, periodicTwistedQuotFun h 0 q ∂adelicAddQuotientProbMeasure F = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [periodicTwistedQuotFun_mk hper 0 x, map_zero, zero_mul, neg_zero, adelicChar_zero, mul_one]
  rfl

end PeriodicDefs

/-! ### 2. Fourier Series Expansion and Archimedean Derivative Identity -/

section FourierSeries

private local instance instMeasAdelicAddQuotient {F : Type*} [Field F] [NumberField F] :
    MeasurableSpace (AdelicAddQuotient F) :=
  borel (AdelicAddQuotient F)

private local instance instBorelAdelicAddQuotient {F : Type*} [Field F] [NumberField F] :
    BorelSpace (AdelicAddQuotient F) :=
  ⟨rfl⟩

private local instance instSCAdelicAddQuotient {F : Type*} [Field F] [NumberField F] :
    SecondCountableTopology (AdelicAddQuotient F) :=
  secondCountableTopology_adelicAddQuotient F

private local instance instProbAdelicAddQuotient {F : Type*} [Field F] [NumberField F] :
    IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
  isProbabilityMeasure_adelicAddQuotientProbMeasure F

private local instance instHaarAdelicAddQuotient {F : Type*} [Field F] [NumberField F] :
    Measure.IsAddHaarMeasure (adelicAddQuotientProbMeasure F) :=
  isAddHaarMeasure_adelicAddQuotientProbMeasure F

private lemma continuous_of_isSmoothAdelicPeriodic {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) :
    Continuous h := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let U : Set (AdeleRing (𝓞 F) F) :=
    Set.univ ×ˢ (x₀.2 +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)))
  have hU_open : IsOpen U :=
    isOpen_univ.prod ((isOpen_finiteIdealSubgroup F I).vadd x₀.2)
  have hx₀_U : x₀ ∈ U :=
    ⟨Set.mem_univ _, 0, (finiteIdealSubgroup F I).zero_mem, add_zero x₀.2⟩
  let g : AdeleRing (𝓞 F) F → ℂ := fun x ↦
    h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1), x₀.2)
  have hg_cont : Continuous g :=
    (hh.2.2 x₀.2).continuous.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_fst)
  have heq : h =ᶠ[𝓝 x₀] g :=
    Filter.mem_of_superset (hU_open.mem_nhds hx₀_U) fun x ⟨_, y_f, hy_f, hy_eq⟩ ↦ by
      change h (x.1, x.2) = g x
      dsimp only [g]
      rw [RingEquiv.symm_apply_apply, ← hy_eq]
      exact hh.2.1 x.1 x₀.2 y_f hy_f
  exact hg_cont.continuousAt.congr heq.symm

private lemma continuous_periodicTwistedQuotFun {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) (ξ : F) :
    Continuous (periodicTwistedQuotFun h ξ) := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
  have heq : periodicTwistedQuotFun h ξ ∘ QuotientAddGroup.mk =
      fun x : AdeleRing (𝓞 F) F ↦
        h x * adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) :=
    funext fun x ↦ periodicTwistedQuotFun_mk hh.1 ξ x
  rw [heq]
  exact (continuous_of_isSmoothAdelicPeriodic hh).mul
    ((continuous_adelicChar F).comp (continuous_neg.comp (continuous_const.mul continuous_id)))

private def infToAdele {F : Type*} [Field F] [NumberField F]
    (u : InfiniteAdeleRing F) : AdeleRing (𝓞 F) F :=
  (u, 0)

private lemma exists_adelicChar_ne_one (F : Type*) [Field F] [NumberField F] :
    ∃ x₀ : AdeleRing (𝓞 F) F, adelicChar F x₀ ≠ 1 := by
  let e_euc := euclidean.toMixed F
  let v : euclidean.mixedSpace F := e_euc.symm (traceToEuclidean F 1)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : traceToEuclidean F (1 : mixedSpace F) = 0 := by
      calc traceToEuclidean F (1 : mixedSpace F) = e_euc v := (e_euc.apply_symm_apply _).symm
        _ = 0 := by rw [hv0, map_zero]
    exact one_ne_zero ((traceToEuclidean F).injective (h1.trans (map_zero _).symm))
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let u_euc : euclidean.mixedSpace F := ((2 * ‖v‖ ^ 2)⁻¹ : ℝ) • v
  let u : mixedSpace F := e_euc u_euc
  let x_inf : InfiniteAdeleRing F := (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u
  refine ⟨infToAdele x_inf, ?_⟩
  have hinner : mixedInner F u (traceToEuclidean F 1) = (1 / 2 : ℝ) := by
    have hv_eq : traceToEuclidean F 1 = e_euc v := (e_euc.apply_symm_apply _).symm
    rw [hv_eq, mixedInner_toMixed, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have hval : adelicChar F (infToAdele x_inf) = (Real.fourierChar (1 / 2 : ℝ) : ℂ) := by
    change infAdeleChar F x_inf * finAdeleChar F 0 = _
    rw [finAdeleChar_zero, mul_one, ← mul_one x_inf, infAdeleChar_mul, map_one,
      RingEquiv.apply_symm_apply, hinner]
  rw [hval, Real.fourierChar_apply]
  have hexp : cexp ((((2 * Real.pi * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) = -1 := by
    have harg : ((((2 * Real.pi * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hexp]
  norm_num

private lemma integral_quotient_adelicChar_mul {F : Type*} [Field F] [NumberField F] (ζ : F) :
    (∫ q : AdelicAddQuotient F,
      periodicTwistedQuotFun (fun _ ↦ 1) (-ζ) q ∂adelicAddQuotientProbMeasure F) =
      if ζ = 0 then 1 else 0 := by
  have h1_sm : IsSmoothAdelicPeriodic (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (fun _ ↦ (1 : ℂ)) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ contDiff_const⟩
  by_cases hζ : ζ = 0
  · subst hζ
    simp only [↓reduceIte]
    have hconst : ∀ q : AdelicAddQuotient F, periodicTwistedQuotFun (fun _ ↦ 1) (-0) q = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [periodicTwistedQuotFun_mk (h := fun _ ↦ 1) h1_sm.1 (-0) x, neg_zero, map_zero, zero_mul,
        neg_zero, adelicChar_zero, mul_one]
    simp_rw [hconst]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  · simp only [hζ, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := exists_adelicChar_ne_one F
    let y₀ : AdeleRing (𝓞 F) F := algebraMap F (AdeleRing (𝓞 F) F) ζ⁻¹ * x₀
    have hy₀_char : adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ζ * y₀) ≠ 1 := by
      have hmul : algebraMap F (AdeleRing (𝓞 F) F) ζ * y₀ = x₀ := by
        dsimp only [y₀]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hζ, map_one, one_mul]
      rwa [hmul]
    let q₀ : AdelicAddQuotient F := QuotientAddGroup.mk y₀
    let χ : AdelicAddQuotient F → ℂ := periodicTwistedQuotFun (fun _ ↦ 1) (-ζ)
    have hshift : ∀ q : AdelicAddQuotient F,
        χ (q + q₀) = adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ζ * y₀) * χ q := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      change periodicTwistedQuotFun (fun _ ↦ 1) (-ζ) (QuotientAddGroup.mk (x + y₀)) =
        _ * periodicTwistedQuotFun (fun _ ↦ 1) (-ζ) (QuotientAddGroup.mk x)
      rw [periodicTwistedQuotFun_mk (h := fun _ ↦ 1) h1_sm.1 (-ζ) (x + y₀),
        periodicTwistedQuotFun_mk (h := fun _ ↦ 1) h1_sm.1 (-ζ) x, one_mul, one_mul]
      have hlin : -(algebraMap F (AdeleRing (𝓞 F) F) (-ζ) * (x + y₀)) =
          algebraMap F (AdeleRing (𝓞 F) F) ζ * y₀ +
            -(algebraMap F (AdeleRing (𝓞 F) F) (-ζ) * x) := by
        rw [map_neg]
        ring
      rw [hlin, adelicChar_add]
    have hint_eq : (∫ q, χ (q + q₀) ∂adelicAddQuotientProbMeasure F) =
        ∫ q, χ q ∂adelicAddQuotientProbMeasure F :=
      integral_add_right_eq_self χ q₀
    simp_rw [hshift] at hint_eq
    rw [integral_const_mul] at hint_eq
    have hsub : (adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ζ * y₀) - 1) *
        (∫ q, χ q ∂adelicAddQuotientProbMeasure F) = 0 := by
      linear_combination hint_eq
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hy₀_char)

private lemma exists_nonzero_scalar_mem_ideal {F : Type*} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ c : F, c ≠ 0 ∧ ∀ z : 𝓞 F, c * algebraMap (𝓞 F) F z ∈ (I : Set F) := by
  obtain ⟨b, hb⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (R := 𝓞 F) (K := F) I⁻¹
  obtain ⟨d, hd0, hbd⟩ :=
    FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles (b : FiniteAdeleRing (𝓞 F) F)
  have hd_ne : algebraMap (𝓞 F) F d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0
  refine ⟨algebraMap (𝓞 F) F d, hd_ne, fun z ↦ ?_⟩
  rw [← algebraMap_mem_finiteIdealSubgroup_iff F _ I]
  have hz_mem : algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F z) ∈
      FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F (FiniteAdeleRing (𝓞 F) F)]
    exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).algebraMap_mem z
  have hd_mem : (b : FiniteAdeleRing (𝓞 F) F) *
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d) ∈
      FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rwa [← IsScalarTower.algebraMap_apply (𝓞 F) F (FiniteAdeleRing (𝓞 F) F)]
  intro v
  have hval_b : Valued.v ((b : FiniteAdeleRing (𝓞 F) F) v) =
      WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) := by
    have hb_raw : Valued.v ((b : FiniteAdeleRing (𝓞 F) F) v) =
        WithZero.exp (-FractionalIdeal.count F v
          (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 F)⁰ F)) := by
      rw [FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_def, neg_neg,
        WithZero.exp_log (FiniteAdeleRing.valued_coe_units_apply_ne_zero b v)]
    rw [hb_raw, hb, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, neg_neg]
  have hbd_v : Valued.v (((b : FiniteAdeleRing (𝓞 F) F) *
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d)) v) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
      (FiniteAdeleRing.mem_integralAdeles.mp hd_mem v)
  have hz_v : Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F z) v) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
      (FiniteAdeleRing.mem_integralAdeles.mp hz_mem v)
  rw [FiniteAdeleRing.mul_apply, map_mul, hval_b] at hbd_v
  rw [map_mul, FiniteAdeleRing.mul_apply, map_mul]
  have hpos : (0 : WithZero (Multiplicative ℤ)) <
      WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) :=
    WithZero.exp_pos
  have hd_le : Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d) v) ≤
      WithZero.exp (-FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) := by
    rw [WithZero.exp_neg]
    calc Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d) v)
        = (WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)))⁻¹ *
            (WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) *
              Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d) v)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)))⁻¹ * 1 :=
          mul_le_mul_right hbd_v _
      _ = (WithZero.exp (FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)))⁻¹ := mul_one _
  calc Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F d) v) *
        Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F z) v)
      ≤ WithZero.exp (-FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) * 1 :=
        mul_le_mul' hd_le hz_v
    _ = WithZero.exp (-FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) := mul_one _

private lemma exists_smooth_cutoff_idealLattice {F : Type*} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ θ : mixedSpace F → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧
      HasCompactSupport θ ∧
      ∀ u : mixedSpace F, HasSum (fun ℓ : idealLattice F I ↦ θ (u + ℓ.1)) 1 := by
  let L := idealLattice F I
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_nonzero_scalar_mem_ideal I
  let K_par : Set (mixedSpace F) :=
    (fun v ↦ mixedEmbedding F c * v) '' parallelepiped (latticeBasis F)
  have hK_comp : IsCompact K_par :=
    (latticeBasis F).parallelepiped.isCompact.image (continuous_const.mul continuous_id)
  obtain ⟨R₀, hR₀_sub⟩ := hK_comp.isBounded.subset_ball (0 : mixedSpace F)
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcov : ∀ u : mixedSpace F, ∃ ℓ : L, u + ℓ.1 ∈ Metric.ball (0 : mixedSpace F) R₁ := by
    intro u
    let c_inv_inf : InfiniteAdeleRing F :=
      algebraMap F (InfiniteAdeleRing F) c⁻¹ * (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u
    obtain ⟨y, hy⟩ := InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F c_inv_inf
    let q : F := -(c * algebraMap (𝓞 F) F y)
    have hq_mem : q ∈ (I : Set F) := by
      dsimp only [q]
      exact (I : Submodule (𝓞 F) F).neg_mem (hc_mem y)
    let ℓ : L := ⟨mixedEmbedding F q, (mem_idealLattice F I).mpr ⟨q, hq_mem, rfl⟩⟩
    refine ⟨ℓ, Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀_sub ?_)⟩
    refine ⟨InfiniteAdeleRing.ringEquiv_mixedSpace F
      (c_inv_inf - algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F y)), hy, ?_⟩
    have hc_inv_eq : InfiniteAdeleRing.ringEquiv_mixedSpace F
        (algebraMap F (InfiniteAdeleRing F) c⁻¹) = mixedEmbedding F c⁻¹ := by
      rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    have hy_eq : InfiniteAdeleRing.ringEquiv_mixedSpace F
        (algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F y)) =
        mixedEmbedding F (algebraMap (𝓞 F) F y) := by
      rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    dsimp only [c_inv_inf, ℓ, q]
    rw [map_sub, map_mul, RingEquiv.apply_symm_apply, hc_inv_eq, hy_eq, mul_sub, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, ← map_mul, map_neg]
    abel
  let χ₀ : ContDiffBump (0 : mixedSpace F) := ⟨R₁, R₁ + 1, hR₁_pos, lt_add_one R₁⟩
  have hχ₀_cd : ContDiff ℝ (⊤ : ℕ∞) χ₀ := χ₀.contDiff
  have hχ₀_cs : HasCompactSupport (χ₀ : mixedSpace F → ℝ) := χ₀.hasCompactSupport
  have hfin_ball : ∀ u₀ : mixedSpace F,
      ∃ s : Finset L, ∀ u ∈ Metric.ball u₀ 1, ∀ ℓ : L, ℓ ∉ s → χ₀ (u + ℓ.1) = 0 := by
    intro u₀
    have hbdd : Bornology.IsBounded (tsupport (χ₀ : mixedSpace F → ℝ) -
        Metric.closedBall u₀ 1) :=
      hχ₀_cs.isBounded.sub Metric.isBounded_closedBall
    have hL_disc : IsDiscrete (L : Set (mixedSpace F)) := by
      have _ : DiscreteTopology L := inferInstance
      exact DiscreteTopology.isDiscrete
    have _ : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    have hL_cl : IsClosed (L : Set (mixedSpace F)) :=
      L.toAddSubgroup.isClosed_of_discreteTopology
    have hfin_set : ((tsupport (χ₀ : mixedSpace F → ℝ) - Metric.closedBall u₀ 1) ∩
        (L : Set (mixedSpace F))).Finite :=
      Metric.finite_isBounded_inter_isClosed hL_disc hbdd hL_cl
    have hfin_pre : {ℓ : L | ℓ.1 ∈ tsupport (χ₀ : mixedSpace F → ℝ) -
        Metric.closedBall u₀ 1}.Finite :=
      (hfin_set.preimage Subtype.coe_injective.injOn).subset fun ℓ hℓ ↦ ⟨hℓ, ℓ.2⟩
    refine ⟨hfin_pre.toFinset, fun u hu ℓ hℓ_not ↦ ?_⟩
    by_contra hne
    apply hℓ_not
    rw [hfin_pre.mem_toFinset]
    refine ⟨u + ℓ.1, subset_tsupport _ hne, u, Metric.ball_subset_closedBall hu, ?_⟩
    abel_nf
  let S : mixedSpace F → ℝ := fun u ↦ ∑' ℓ : L, χ₀ (u + ℓ.1)
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := by
    rw [contDiff_iff_contDiffAt]
    intro u₀
    obtain ⟨s, hs⟩ := hfin_ball u₀
    have heq : S =ᶠ[𝓝 u₀] fun u ↦ ∑ ℓ ∈ s, (χ₀ : mixedSpace F → ℝ) (u + ℓ.1) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
        (hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ hs u hu ℓ hℓ).tsum_eq
    have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∑ ℓ ∈ s, (χ₀ : mixedSpace F → ℝ) (u + ℓ.1)) :=
      ContDiff.sum fun ℓ _ ↦ hχ₀_cd.comp (contDiff_id.add contDiff_const)
    exact hsum_cd.contDiffAt.congr_of_eventuallyEq heq
  have hS_ge_one : ∀ u : mixedSpace F, 1 ≤ S u := by
    intro u
    obtain ⟨s, hs⟩ := hfin_ball u
    have hsum_u : HasSum (fun ℓ : L ↦ (χ₀ : mixedSpace F → ℝ) (u + ℓ.1))
        (∑ ℓ ∈ s, (χ₀ : mixedSpace F → ℝ) (u + ℓ.1)) :=
      hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦
        hs u (Metric.mem_ball_self zero_lt_one) ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀⟩ := hcov u
    have h1_val : χ₀ (u + ℓ₀.1) = 1 :=
      χ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hℓ₀)
    have hℓ₀_s : ℓ₀ ∈ s := by
      by_contra hnot
      have h0 := hs u (Metric.mem_ball_self zero_lt_one) ℓ₀ hnot
      linarith
    rw [show S u = ∑' ℓ : L, χ₀ (u + ℓ.1) from rfl, hsum_u.tsum_eq]
    calc (1 : ℝ) = χ₀ (u + ℓ₀.1) := h1_val.symm
      _ ≤ ∑ ℓ ∈ s, χ₀ (u + ℓ.1) :=
          Finset.single_le_sum (f := fun ℓ : L ↦ (χ₀ : mixedSpace F → ℝ) (u + ℓ.1))
            (fun _ _ ↦ χ₀.nonneg) hℓ₀_s
  have hS_per : ∀ (u : mixedSpace F) (m : L), S (u + m.1) = S u := by
    intro u m
    dsimp only [S]
    conv_rhs => rw [← (Equiv.addLeft m).tsum_eq]
    refine tsum_congr fun ℓ ↦ ?_
    change χ₀ (u + m.1 + ℓ.1) = χ₀ (u + (m + ℓ).1)
    rw [Submodule.coe_add, add_assoc]
  let θ : mixedSpace F → ℝ := fun u ↦ χ₀ u / S u
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ :=
    hχ₀_cd.div hS_cd fun u ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (hS_ge_one u))
  have htsupp_θ : tsupport θ ⊆ tsupport (χ₀ : mixedSpace F → ℝ) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro u hu
    refine subset_tsupport _ fun h0 ↦ hu ?_
    change χ₀ u / S u = 0
    rw [h0, zero_div]
  have hθ_cs : HasCompactSupport θ :=
    IsCompact.of_isClosed_subset hχ₀_cs (isClosed_tsupport _) htsupp_θ
  refine ⟨θ, hθ_cd, hθ_cs, fun u ↦ ?_⟩
  obtain ⟨s, hs⟩ := hfin_ball u
  have hsum_χ : HasSum (fun ℓ : L ↦ (χ₀ : mixedSpace F → ℝ) (u + ℓ.1)) (S u) := by
    have hfin_sum : HasSum (fun ℓ : L ↦ (χ₀ : mixedSpace F → ℝ) (u + ℓ.1))
        (∑ ℓ ∈ s, (χ₀ : mixedSpace F → ℝ) (u + ℓ.1)) :=
      hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦
        hs u (Metric.mem_ball_self zero_lt_one) ℓ hℓ
    rwa [← hfin_sum.tsum_eq] at hfin_sum
  have hterm : (fun ℓ : L ↦ θ (u + ℓ.1)) = fun ℓ ↦ χ₀ (u + ℓ.1) * (S u)⁻¹ := by
    funext ℓ
    dsimp only [θ]
    rw [hS_per u ℓ, div_eq_mul_inv]
  rw [hterm]
  have hS_ne : S u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hS_ge_one u))
  simpa only [mul_inv_cancel₀ hS_ne] using hsum_χ.mul_right (S u)⁻¹

/-- **Fourier Series Expansion on $F \backslash \mathbb{A}_F$**: every smooth $F$-periodic function
$h$ with invariance fractional ideal $I$ has Fourier coefficients supported on $I^\vee$, absolutely
summable over $F$, and converging pointwise to $h(x) = \sum_{\xi \in F} c_\xi(h)\,\psi_F(\xi x)$. -/
theorem adelicPeriodic_fourier_hasSum {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) :
    (∀ ξ : F, ξ ∉ (traceDualIdeal F I : Set F) → adelicPeriodicFourierCoeff h ξ = 0) ∧
    Summable (fun ξ : F ↦ ‖adelicPeriodicFourierCoeff h ξ‖) ∧
    ∀ x : AdeleRing (𝓞 F) F,
      HasSum (fun ξ : F ↦
        adelicPeriodicFourierCoeff h ξ *
          adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) (h x) := by
  obtain ⟨θ, hθ_cd, hθ_cs, hθ_sum⟩ := exists_smooth_cutoff_idealLattice I
  let L := idealLattice F I
  let e_inf := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let g_u : mixedSpace F → 𝓢(mixedSpace F, ℂ) := fun u₀ ↦
    have hcs_u : HasCompactSupport (fun v : mixedSpace F ↦
        (θ (u₀ + v) : ℂ) * h (e_inf.symm (u₀ + v), 0)) := by
      have hcs_shift : HasCompactSupport (fun v : mixedSpace F ↦ (θ (u₀ + v) : ℂ)) := by
        have h1 : HasCompactSupport (fun v : mixedSpace F ↦ θ (u₀ + v)) :=
          hθ_cs.comp_homeomorph (Homeomorph.addLeft u₀)
        exact h1.comp_left Complex.ofReal_zero
      exact hcs_shift.mul_right
    have hcd_u : ContDiff ℝ (⊤ : ℕ∞) (fun v : mixedSpace F ↦
        (θ (u₀ + v) : ℂ) * h (e_inf.symm (u₀ + v), 0)) :=
      (Complex.ofRealCLM.contDiff.comp (hθ_cd.comp (contDiff_const.add contDiff_id))).mul
        ((hh.2.2 0).comp (contDiff_const.add contDiff_id))
    hcs_u.toSchwartzMap hcd_u
  let f₀ : AdelicSchwartz F := AdelicSchwartz.pureTensorZero (g_u 0) I
  let b : F → ℂ := fun ξ ↦ adelicFourier f₀ (algebraMap F (AdeleRing (𝓞 F) F) ξ)
  have hb_supp : ∀ ξ : F, ξ ∉ (traceDualIdeal F I : Set F) → b ξ = 0 := by
    intro ξ hξ
    dsimp only [b, f₀]
    rw [AdelicSchwartz.pureTensorZero_def, adelicFourier_pureTensor]
    have hnot : (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 ∉
        (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) := by
      rw [AdeleRing.algebraMap_snd_def, SetLike.mem_coe, algebraMap_mem_finiteIdealSubgroup_iff]
      exact hξ
    rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]
  have hb_sum_norm : Summable (fun ξ : F ↦ ‖b ξ‖) := by
    simpa only [b, Units.val_one, mul_one] using
      summable_norm_adelicSchwartz_mul (adelicFourier f₀) 1
  have hb_hasSum : ∀ x : AdeleRing (𝓞 F) F,
      HasSum (fun ξ : F ↦ b ξ * adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) (h x) := by
    intro x
    obtain ⟨q₀, z_f, hz_f, hza⟩ :=
      (FiniteAdeleRing.denseRange_algebraMap (𝓞 F) F).exists_mem_open
        ((isOpen_finiteIdealSubgroup F I).vadd (-x.2))
        ⟨-x.2, 0, (finiteIdealSubgroup F I).zero_mem, by simp⟩
    have hx'_mem : (x + algebraMap F (AdeleRing (𝓞 F) F) q₀).2 ∈ finiteIdealSubgroup F I := by
      have heq_f : (x + algebraMap F (AdeleRing (𝓞 F) F) q₀).2 = z_f := by
        have hza' : -x.2 + z_f = algebraMap F (FiniteAdeleRing (𝓞 F) F) q₀ := hza
        change x.2 + algebraMap F (FiniteAdeleRing (𝓞 F) F) q₀ = z_f
        rw [← hza']
        abel
      rw [heq_f]
      exact SetLike.mem_coe.mp hz_f
    let x' : AdeleRing (𝓞 F) F := x + algebraMap F (AdeleRing (𝓞 F) F) q₀
    let u₀ : mixedSpace F := e_inf x'.1
    have hx'_h : h x' = h (infToAdele x'.1) := by
      have hx'2 : x' = (x'.1, 0 + x'.2) := Prod.ext rfl (zero_add x'.2).symm
      calc h x' = h (x'.1, 0 + x'.2) := congrArg h hx'2
        _ = h (infToAdele x'.1) := hh.2.1 x'.1 0 x'.2 hx'_mem
    have hh_x' : h x' = h x := hh.1 x q₀
    let f_u : AdelicSchwartz F := AdelicSchwartz.pureTensorZero (g_u u₀) I
    have hlhs_eq : (∑' r : F, f_u (algebraMap F (AdeleRing (𝓞 F) F) r)) = h x := by
      have hterm_r : ∀ r : F, f_u (algebraMap F (AdeleRing (𝓞 F) F) r) =
          (I : Set F).indicator
            (fun r' ↦ (θ (u₀ + mixedEmbedding F r') : ℂ) * h x) r := by
        intro r
        dsimp only [f_u]
        rw [AdelicSchwartz.pureTensorZero_apply]
        have hmem_iff : (algebraMap F (AdeleRing (𝓞 F) F) r).2 ∈
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) ↔ r ∈ (I : Set F) := by
          rw [AdeleRing.algebraMap_snd_def, SetLike.mem_coe,
            algebraMap_mem_finiteIdealSubgroup_iff]
        by_cases hr : r ∈ (I : Set F)
        · rw [Set.indicator_of_mem (hmem_iff.mpr hr), Pi.one_apply, mul_one,
            Set.indicator_of_mem hr]
          have hr_inf : e_inf (algebraMap F (AdeleRing (𝓞 F) F) r).1 = mixedEmbedding F r := by
            rw [AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
          change (θ (u₀ + e_inf (algebraMap F (AdeleRing (𝓞 F) F) r).1) : ℂ) *
            h (e_inf.symm (u₀ + e_inf (algebraMap F (AdeleRing (𝓞 F) F) r).1), 0) = _
          rw [hr_inf]
          congr 1
          have hsym : e_inf.symm (u₀ + mixedEmbedding F r) =
              x'.1 + (algebraMap F (AdeleRing (𝓞 F) F) r).1 := by
            dsimp only [u₀]
            rw [← hr_inf, ← map_add, RingEquiv.symm_apply_apply]
          have hr_fin : (algebraMap F (AdeleRing (𝓞 F) F) r).2 ∈ finiteIdealSubgroup F I :=
            SetLike.mem_coe.mp (hmem_iff.mpr hr)
          calc h (e_inf.symm (u₀ + mixedEmbedding F r), 0)
              = h (x'.1 + (algebraMap F (AdeleRing (𝓞 F) F) r).1, 0) := by rw [hsym]
            _ = h (x'.1 + (algebraMap F (AdeleRing (𝓞 F) F) r).1,
                  0 + (algebraMap F (AdeleRing (𝓞 F) F) r).2) :=
                (hh.2.1 _ 0 _ hr_fin).symm
            _ = h (infToAdele x'.1 + algebraMap F (AdeleRing (𝓞 F) F) r) := rfl
            _ = h (infToAdele x'.1) := hh.1 (infToAdele x'.1) r
            _ = h x := hx'_h.symm.trans hh_x'
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hr), mul_zero, Set.indicator_of_notMem hr]
      simp_rw [hterm_r]
      rw [← tsum_subtype (I : Set F) (fun r' ↦ (θ (u₀ + mixedEmbedding F r') : ℂ) * h x)]
      let eqv : (I : Set F) ≃ L :=
        Equiv.ofBijective
          (fun a ↦ ⟨mixedEmbedding F a.1, (mem_idealLattice F I).mpr ⟨a.1, a.2, rfl⟩⟩)
          ⟨fun _ _ heq ↦ Subtype.ext (mixedEmbedding_injective F (congrArg Subtype.val heq)),
            fun y ↦ by
              obtain ⟨a, ha, hya⟩ := (mem_idealLattice F I).mp y.2
              exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩
      rw [← eqv.symm.tsum_eq]
      have hsub_eq : (fun ℓ : L ↦
          (θ (u₀ + mixedEmbedding F (eqv.symm ℓ).1) : ℂ) * h x) =
          fun ℓ : L ↦ (θ (u₀ + ℓ.1) : ℂ) * h x := by
        funext ℓ
        have hℓ : mixedEmbedding F (eqv.symm ℓ).1 = ℓ.1 :=
          congrArg Subtype.val (eqv.apply_symm_apply ℓ)
        rw [hℓ]
      rw [hsub_eq, tsum_mul_right]
      have h1_c : HasSum (fun ℓ : L ↦ (θ (u₀ + ℓ.1) : ℂ)) (1 : ℂ) := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
          Complex.ofRealCLM.hasSum (hθ_sum u₀)
      rw [h1_c.tsum_eq, one_mul]
    have hrhs_term : ∀ ξ : F,
        adelicFourier f_u (algebraMap F (AdeleRing (𝓞 F) F) ξ) =
          b ξ * adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) := by
      intro ξ
      have hchar_q₀ : adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x') =
          adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) := by
        dsimp only [x']
        rw [mul_add, adelicChar_add, ← map_mul, adelicChar_algebraMap, mul_one]
      rw [← hchar_q₀]
      by_cases hξ : ξ ∈ (traceDualIdeal F I : Set F)
      · have hmem_dual : (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 ∈
            (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) := by
          rw [AdeleRing.algebraMap_snd_def, SetLike.mem_coe,
            algebraMap_mem_finiteIdealSubgroup_iff]
          exact hξ
        have hfin_one : finAdeleChar F ((algebraMap F (AdeleRing (𝓞 F) F) ξ * x').2) = 1 := by
          refine finAdeleChar_eq_one_of_mem F ?_
          have hmul := mul_mem_finiteIdealSubgroup
            (SetLike.mem_coe.mp hmem_dual) hx'_mem
          have hid : traceDualIdeal F I * I = differentInv F := by
            rw [traceDualIdeal_eq_differentInv_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
          rwa [hid] at hmul
        have hadel_x' : adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x') =
            infAdeleChar F ((algebraMap F (AdeleRing (𝓞 F) F) ξ).1 * x'.1) := by
          change infAdeleChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x').1 *
            finAdeleChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x').2 = _
          rw [hfin_one, mul_one, AdeleRing.fst_mul]
        rw [hadel_x']
        dsimp only [f_u, b, f₀]
        rw [AdelicSchwartz.pureTensorZero_def, AdelicSchwartz.pureTensorZero_def,
          adelicFourier_pureTensor, adelicFourier_pureTensor]
        have hshift_arch : archFourierCLM F (g_u u₀)
            (e_inf (algebraMap F (AdeleRing (𝓞 F) F) ξ).1) =
            archFourierCLM F (g_u 0) (e_inf (algebraMap F (AdeleRing (𝓞 F) F) ξ).1) *
              infAdeleChar F ((algebraMap F (AdeleRing (𝓞 F) F) ξ).1 * x'.1) := by
          rw [archFourierCLM_apply, archFourierCLM_apply, mixedFourier_apply, mixedFourier_apply]
          set w_ξ := traceToEuclidean F (e_inf (algebraMap F (AdeleRing (𝓞 F) F) ξ).1)
          have hsub_int : (∫ v : mixedSpace F,
              Real.fourierChar (-mixedInner F v w_ξ) • g_u u₀ v) =
              ∫ w : mixedSpace F,
                Real.fourierChar (-mixedInner F (w - u₀) w_ξ) • g_u u₀ (w - u₀) := by
            simpa only [sub_eq_add_neg] using
              (integral_add_right_eq_self
                (fun v : mixedSpace F ↦ Real.fourierChar (-mixedInner F v w_ξ) • g_u u₀ v)
                (-u₀)).symm
          rw [hsub_int]
          have hint_eq : ∀ w : mixedSpace F,
              Real.fourierChar (-mixedInner F (w - u₀) w_ξ) • g_u u₀ (w - u₀) =
                infAdeleChar F ((algebraMap F (AdeleRing (𝓞 F) F) ξ).1 * x'.1) *
                  (Real.fourierChar (-mixedInner F w w_ξ) • g_u 0 w) := by
            intro w
            have hgu_eq : g_u u₀ (w - u₀) = g_u 0 w := by
              change (θ (u₀ + (w - u₀)) : ℂ) * h (e_inf.symm (u₀ + (w - u₀)), 0) =
                (θ (0 + w) : ℂ) * h (e_inf.symm (0 + w), 0)
              have hw_add : u₀ + (w - u₀) = 0 + w := by abel
              rw [hw_add]
            have hlin_in : -mixedInner F (w - u₀) w_ξ =
                mixedInner F u₀ w_ξ + -mixedInner F w w_ξ := by
              rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← mixedInnerBilin_apply,
                map_sub, LinearMap.sub_apply]
              ring
            have hinf_val : (Real.fourierChar (mixedInner F u₀ w_ξ) : ℂ) =
                infAdeleChar F ((algebraMap F (AdeleRing (𝓞 F) F) ξ).1 * x'.1) := by
              rw [mul_comm _ x'.1, infAdeleChar_mul]
            rw [hgu_eq, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, hlin_in,
              AddChar.map_add_eq_mul, Circle.coe_mul, hinf_val]
            ring
          simp_rw [hint_eq]
          rw [integral_const_mul]
          ring
        rw [hshift_arch]
        ring
      · have hnot : (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 ∉
            (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) := by
          rw [AdeleRing.algebraMap_snd_def, SetLike.mem_coe,
            algebraMap_mem_finiteIdealSubgroup_iff]
          exact hξ
        rw [hb_supp ξ hξ, zero_mul]
        dsimp only [f_u]
        rw [AdelicSchwartz.pureTensorZero_def, adelicFourier_pureTensor,
          Set.indicator_of_notMem hnot, mul_zero, mul_zero]
    have hsum_x : Summable (fun ξ : F ↦
        b ξ * adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) := by
      refine Summable.of_norm ?_
      refine hb_sum_norm.congr fun ξ ↦ ?_
      rw [norm_mul, norm_adelicChar, mul_one]
    have htsum_eq : (∑' ξ : F,
        b ξ * adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) = h x := by
      simp_rw [← hrhs_term]
      rw [← adelic_poisson_summation_one f_u, hlhs_eq]
    exact htsum_eq ▸ hsum_x.hasSum
  have hb_eq_c : ∀ η : F, adelicPeriodicFourierCoeff h η = b η := by
    intro η
    have h1_sm : IsSmoothAdelicPeriodic (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (fun _ ↦ (1 : ℂ)) :=
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ contDiff_const⟩
    let fn : F → AdelicAddQuotient F → ℂ := fun ξ q ↦
      b ξ * periodicTwistedQuotFun (fun _ ↦ 1) (-(ξ - η)) q
    have hfn_meas : ∀ ξ : F, AEStronglyMeasurable (fn ξ) (adelicAddQuotientProbMeasure F) :=
      fun ξ ↦ (continuous_const.mul
        (continuous_periodicTwistedQuotFun h1_sm (-(ξ - η)))).aestronglyMeasurable
    have hfn_sum_int : Summable (fun ξ : F ↦
        ∫ q, ‖fn ξ q‖ ∂adelicAddQuotientProbMeasure F) := by
      refine hb_sum_norm.of_nonneg_of_le (fun ξ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun ξ ↦ ?_
      have hnorm_le : ∀ q : AdelicAddQuotient F, ‖fn ξ q‖ ≤ ‖b ξ‖ := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        dsimp only [fn]
        rw [periodicTwistedQuotFun_mk (h := fun _ ↦ 1) h1_sm.1 (-(ξ - η)) x, one_mul, norm_mul,
          norm_adelicChar, mul_one]
      have hcont_n : Continuous (fun q ↦ ‖fn ξ q‖) :=
        continuous_norm.comp (continuous_const.mul
          (continuous_periodicTwistedQuotFun h1_sm (-(ξ - η))))
      calc (∫ q, ‖fn ξ q‖ ∂adelicAddQuotientProbMeasure F)
          ≤ ∫ _, ‖b ξ‖ ∂adelicAddQuotientProbMeasure F :=
            integral_mono (hcont_n.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _) hnorm_le
        _ = ‖b ξ‖ := by
            rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hpt_eq : ∀ q : AdelicAddQuotient F,
        periodicTwistedQuotFun h η q = ∑' ξ : F, fn ξ q := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [periodicTwistedQuotFun_mk hh.1 η x]
      have hmul_hs := (hb_hasSum x).mul_right
        (adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) η * x)))
      rw [← hmul_hs.tsum_eq]
      refine tsum_congr fun ξ ↦ ?_
      dsimp only [fn]
      rw [periodicTwistedQuotFun_mk (h := fun _ ↦ 1) h1_sm.1 (-(ξ - η)) x, one_mul, mul_assoc,
        ← adelicChar_add]
      congr 2
      rw [map_neg, map_sub]
      ring
    have hfn_int : ∀ ξ : F, Integrable (fn ξ) (adelicAddQuotientProbMeasure F) :=
      fun ξ ↦ (continuous_const.mul
        (continuous_periodicTwistedQuotFun h1_sm (-(ξ - η)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have _ : Countable F :=
      (Module.finBasis ℚ F).equivFun.toEquiv.countable_iff.mpr inferInstance
    change (∫ q, periodicTwistedQuotFun h η q ∂adelicAddQuotientProbMeasure F) = b η
    simp_rw [hpt_eq]
    rw [integral_tsum hfn_meas (by
      have hl_eq : (fun ξ : F ↦
          ∫⁻ a : AdelicAddQuotient F, ‖fn ξ a‖ₑ ∂adelicAddQuotientProbMeasure F) =
          fun ξ : F ↦ ENNReal.ofReal (∫ q, ‖fn ξ q‖ ∂adelicAddQuotientProbMeasure F) :=
        funext fun ξ ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hfn_int ξ)).symm
      rw [hl_eq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun ξ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hfn_sum_int]
      exact ENNReal.ofReal_ne_top)]
    have hterm_eval : ∀ ξ : F,
        (∫ q, fn ξ q ∂adelicAddQuotientProbMeasure F) = if ξ = η then b η else 0 := by
      intro ξ
      dsimp only [fn]
      rw [integral_const_mul, integral_quotient_adelicChar_mul (ξ - η)]
      by_cases hξη : ξ = η
      · subst hξη
        simp
      · have hsub_ne : ξ - η ≠ 0 := sub_ne_zero.mpr hξη
        simp [hsub_ne, hξη]
    simp_rw [hterm_eval]
    simp only [tsum_ite_eq]
  simp_rw [hb_eq_c]
  exact ⟨hb_supp, hb_sum_norm, hb_hasSum⟩

/-- Archimedean directional derivative $(\partial_w h)(x_\infty, x_f)$ along a tangent vector
$w \in E_F$. -/
@[expose] def adelicArchDirDeriv {F : Type*} [Field F] [NumberField F]
    (w : mixedSpace F) (h : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) : ℂ :=
  (fderiv ℝ (fun u : mixedSpace F ↦
    h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u, x.2))
    (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)) w

theorem adelicArchDirDeriv_apply {F : Type*} [Field F] [NumberField F]
    (w : mixedSpace F) (h : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicArchDirDeriv w h x =
      (fderiv ℝ (fun u : mixedSpace F ↦
        h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u, x.2))
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)) w :=
  rfl

@[simp, grind =]
theorem adelicArchDirDeriv_zero_vec {F : Type*} [Field F] [NumberField F]
    (h : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicArchDirDeriv 0 h x = 0 :=
  map_zero _

/-- `adelicArchDirDeriv w h` preserves `IsSmoothAdelicPeriodic I`. -/
theorem isSmoothAdelicPeriodic_adelicArchDirDeriv {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) (w : mixedSpace F) :
    IsSmoothAdelicPeriodic I (adelicArchDirDeriv w h) := by
  let e_inf := InfiniteAdeleRing.ringEquiv_mixedSpace F
  refine ⟨fun x q ↦ ?_, fun x_inf x_f y_f hy_f ↦ ?_, fun x_f ↦ ?_⟩
  · let q_u : mixedSpace F := e_inf (algebraMap F (AdeleRing (𝓞 F) F) q).1
    let g₁ : mixedSpace F → ℂ := fun u ↦ h (e_inf.symm u, (x + algebraMap F _ q).2)
    let g₂ : mixedSpace F → ℂ := fun u ↦ h (e_inf.symm u, x.2)
    have hg_shift : ∀ u : mixedSpace F, g₁ (u + q_u) = g₂ u := by
      intro u
      dsimp only [g₁, g₂, q_u]
      have hsym : e_inf.symm (u + e_inf (algebraMap F (AdeleRing (𝓞 F) F) q).1) =
          e_inf.symm u + (algebraMap F (AdeleRing (𝓞 F) F) q).1 := by
        rw [map_add, RingEquiv.symm_apply_apply]
      rw [hsym]
      exact hh.1 (e_inf.symm u, x.2) q
    have hfd_shift : fderiv ℝ g₁ (e_inf x.1 + q_u) = fderiv ℝ g₂ (e_inf x.1) := by
      have hc : fderiv ℝ (fun u ↦ g₁ (u + q_u)) (e_inf x.1) = fderiv ℝ g₁ (e_inf x.1 + q_u) :=
        fderiv_comp_add_right q_u
      have hfun : (fun u ↦ g₁ (u + q_u)) = g₂ := funext hg_shift
      rw [hfun] at hc
      exact hc.symm
    change (fderiv ℝ g₁ (e_inf (x + algebraMap F (AdeleRing (𝓞 F) F) q).1)) w =
      (fderiv ℝ g₂ (e_inf x.1)) w
    have hx_add : e_inf (x + algebraMap F (AdeleRing (𝓞 F) F) q).1 = e_inf x.1 + q_u :=
      map_add e_inf x.1 _
    rw [hx_add, hfd_shift]
  · have hfun_eq : (fun u : mixedSpace F ↦ h (e_inf.symm u, x_f + y_f)) =
        fun u : mixedSpace F ↦ h (e_inf.symm u, x_f) :=
      funext fun u ↦ hh.2.1 (e_inf.symm u) x_f y_f hy_f
    change (fderiv ℝ (fun u ↦ h (e_inf.symm u, x_f + y_f)) (e_inf x_inf)) w =
      (fderiv ℝ (fun u ↦ h (e_inf.symm u, x_f)) (e_inf x_inf)) w
    rw [hfun_eq]
  · obtain ⟨_, hfderiv_cd⟩ := contDiff_infty_iff_fderiv.mp (hh.2.2 x_f)
    have hfun : (fun u : mixedSpace F ↦
        adelicArchDirDeriv w h (e_inf.symm u, x_f)) =
        fun u : mixedSpace F ↦
          (ContinuousLinearMap.apply ℝ ℂ w)
            (fderiv ℝ (fun v ↦ h (e_inf.symm v, x_f)) u) := by
      funext u
      dsimp only [adelicArchDirDeriv]
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp hfderiv_cd

private lemma periodicTwistedQuotFun_shift_inf {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) (w : mixedSpace F) (ξ : F)
    (t : ℝ) (x : AdeleRing (𝓞 F) F) :
    periodicTwistedQuotFun h ξ
        (QuotientAddGroup.mk x +
          QuotientAddGroup.mk
            (infToAdele ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t • w)))) *
      adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ *
        infToAdele ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t • w))) =
      h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1 + t • w), x.2) *
        adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) := by
  let e_inf := InfiniteAdeleRing.ringEquiv_mixedSpace F
  change periodicTwistedQuotFun h ξ
    (QuotientAddGroup.mk (x + infToAdele (e_inf.symm (t • w)))) * _ = _
  rw [periodicTwistedQuotFun_mk hh.1 ξ (x + infToAdele (e_inf.symm (t • w)))]
  have hx_shift : x + infToAdele (e_inf.symm (t • w)) =
      ((e_inf.symm (e_inf x.1 + t • w), x.2) : AdeleRing (𝓞 F) F) := by
    refine Prod.ext ?_ (add_zero x.2)
    change x.1 + e_inf.symm (t • w) = e_inf.symm (e_inf x.1 + t • w)
    rw [map_add, RingEquiv.symm_apply_apply]
  have hmul_ch : adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ *
      (x + infToAdele (e_inf.symm (t • w))))) *
      adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (t • w))) =
      adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)) := by
    rw [← adelicChar_add]
    congr 1
    ring
  rw [mul_assoc, hmul_ch, hx_shift]

/-- **Archimedean Integration by Parts for Fourier Coefficients**:
$c_\xi(\partial_w h) = 2\pi i\,\langle w, \iota_{\mathrm{tr}}(\xi) \rangle_{\mathbb{R}} \cdot
c_\xi(h)$. -/
theorem adelicPeriodicFourierCoeff_deriv {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) (w : mixedSpace F) (ξ : F) :
    adelicPeriodicFourierCoeff (adelicArchDirDeriv w h) ξ =
      (2 * ↑Real.pi * Complex.I *
        ((mixedInner F w (traceToEuclidean F (mixedEmbedding F ξ)) : ℝ) : ℂ)) *
        adelicPeriodicFourierCoeff h ξ := by
  let e_inf := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let α : ℝ := mixedInner F w (traceToEuclidean F (mixedEmbedding F ξ))
  let shiftQ : ℝ → AdelicAddQuotient F := fun t ↦
    QuotientAddGroup.mk (infToAdele (e_inf.symm (t • w)))
  let Φ : ℝ → ℂ := fun t ↦
    ∫ q : AdelicAddQuotient F,
      periodicTwistedQuotFun h ξ (q + shiftQ t) *
        adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (t • w)))
      ∂adelicAddQuotientProbMeasure F
  have hchar_tw : ∀ t : ℝ,
      adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (t • w))) =
        cexp (2 * ↑Real.pi * Complex.I * ((t * α : ℝ) : ℂ)) := by
    intro t
    change infAdeleChar F ((algebraMap F (InfiniteAdeleRing F) ξ) * e_inf.symm (t • w)) *
      finAdeleChar F (_ * 0) = _
    rw [mul_zero, finAdeleChar_zero, mul_one, mul_comm _ (e_inf.symm (t • w)), infAdeleChar_mul,
      RingEquiv.apply_symm_apply]
    have hξ_eq : e_inf (algebraMap F (InfiniteAdeleRing F) ξ) = mixedEmbedding F ξ := by
      rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    have hsmul : mixedInner F (t • w) (traceToEuclidean F (mixedEmbedding F ξ)) = t * α := by
      dsimp only [α]
      rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
    rw [hξ_eq, hsmul, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have hΦ_closed : ∀ t : ℝ,
      Φ t = cexp (2 * ↑Real.pi * Complex.I * ((t * α : ℝ) : ℂ)) *
        adelicPeriodicFourierCoeff h ξ := by
    intro t
    dsimp only [Φ]
    rw [hchar_tw t, integral_mul_const]
    have htr := integral_add_right_eq_self (μ := adelicAddQuotientProbMeasure F)
      (periodicTwistedQuotFun h ξ) (shiftQ t)
    change (∫ q, periodicTwistedQuotFun h ξ (q + shiftQ t) ∂adelicAddQuotientProbMeasure F) * _ =
      _ * (∫ q, periodicTwistedQuotFun h ξ q ∂adelicAddQuotientProbMeasure F)
    rw [htr, mul_comm]
  obtain ⟨D_F, hD_comp, hD_cov⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem F
  have hD2_comp : IsCompact (Prod.snd '' D_F) := hD_comp.image continuous_snd
  have hcov_I : Prod.snd '' D_F ⊆
      ⋃ x_f ∈ Prod.snd '' D_F, x_f +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) :=
    fun x_f hx_f ↦ Set.mem_biUnion hx_f ⟨0, (finiteIdealSubgroup F I).zero_mem, add_zero x_f⟩
  obtain ⟨R_f, _, hRf_fin, hRf_cov⟩ := hD2_comp.elim_finite_subcover_image
    (fun x_f _ ↦ (isOpen_finiteIdealSubgroup F I).vadd x_f) hcov_I
  let K_arch : Set (mixedSpace F) :=
    (e_inf '' (Prod.fst '' D_F)) + (Metric.closedBall (0 : ℝ) 1) • ({w} : Set (mixedSpace F))
  have hK_arch_comp : IsCompact K_arch :=
    ((hD_comp.image continuous_fst).image
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F)).add
      ((isCompact_closedBall (0 : ℝ) 1).smul_set isCompact_singleton)
  let h_dh : IsSmoothAdelicPeriodic I (adelicArchDirDeriv w h) :=
    isSmoothAdelicPeriodic_adelicArchDirDeriv hh w
  have hderiv_lhs : HasDerivAt Φ (adelicPeriodicFourierCoeff (adelicArchDirDeriv w h) ξ) 0 := by
    have hbound_fin : ∀ x_f ∈ R_f, ∃ B_f : ℝ, 0 ≤ B_f ∧
        ∀ u ∈ K_arch, ‖adelicArchDirDeriv w h (e_inf.symm u, x_f)‖ ≤ B_f := by
      intro x_f _
      have hcont_u : Continuous (fun u : mixedSpace F ↦
          ‖adelicArchDirDeriv w h (e_inf.symm u, x_f)‖) :=
        continuous_norm.comp ((h_dh.2.2 x_f).continuous)
      obtain ⟨B_f, hB_f⟩ := hK_arch_comp.bddAbove_image hcont_u.continuousOn
      exact ⟨max B_f 0, le_max_right _ _,
        fun u hu ↦ (hB_f ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
    choose B_f hBf_nn hBf_le using hbound_fin
    let B_all : ℝ := ∑ x_f ∈ hRf_fin.toFinset.attach,
      B_f x_f.1 (hRf_fin.mem_toFinset.mp x_f.2)
    have hpt_deriv : ∀ (q : AdelicAddQuotient F) (t : ℝ),
        HasDerivAt (fun τ : ℝ ↦
          periodicTwistedQuotFun h ξ (q + shiftQ τ) *
            adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (τ • w))))
          (periodicTwistedQuotFun (adelicArchDirDeriv w h) ξ (q + shiftQ t) *
            adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (t • w))))
          t := by
      intro q t
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      dsimp only [shiftQ, e_inf]
      simp_rw [periodicTwistedQuotFun_shift_inf hh w ξ _ x]
      have hd_slice : HasDerivAt
          (fun τ : ℝ ↦ h (e_inf.symm (e_inf x.1 + τ • w), x.2))
          (adelicArchDirDeriv w h (e_inf.symm (e_inf x.1 + t • w), x.2)) t := by
        have hdiff_u := (contDiff_infty_iff_fderiv.mp (hh.2.2 x.2)).1 (e_inf x.1 + t • w)
        have hcurve : HasDerivAt (fun τ : ℝ ↦ e_inf x.1 + τ • w) w t := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id t).smul_const w).const_add (e_inf x.1)
        dsimp only [adelicArchDirDeriv, e_inf]
        rw [RingEquiv.apply_symm_apply]
        exact hdiff_u.hasFDerivAt.comp_hasDerivAt t hcurve
      rw [periodicTwistedQuotFun_shift_inf h_dh w ξ t x]
      exact hd_slice.mul_const _
    have hpt_bnd : ∀ q : AdelicAddQuotient F, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        ‖periodicTwistedQuotFun (adelicArchDirDeriv w h) ξ (q + shiftQ t) *
          adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (t • w)))‖ ≤
          B_all := by
      intro q t ht
      obtain ⟨x_raw, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨r₀, hr₀⟩ := hD_cov x_raw
      let x : AdeleRing (𝓞 F) F := x_raw - algebraMap F (AdeleRing (𝓞 F) F) r₀
      have hq_eq : (QuotientAddGroup.mk x_raw : AdelicAddQuotient F) = QuotientAddGroup.mk x := by
        rw [QuotientAddGroup.eq]
        refine ⟨-r₀, ?_⟩
        rw [map_neg]
        dsimp only [x]
        abel
      dsimp only [shiftQ, e_inf]
      rw [hq_eq, periodicTwistedQuotFun_shift_inf h_dh w ξ t x]
      rw [norm_mul, norm_adelicChar, mul_one]
      have hx2_mem : x.2 ∈ Prod.snd '' D_F := ⟨x, hr₀, rfl⟩
      obtain ⟨x_f₀, hxf₀_R, y_f, hy_f, hy_eq⟩ := Set.mem_iUnion₂.mp (hRf_cov hx2_mem)
      have hfin_eq : adelicArchDirDeriv w h (e_inf.symm (e_inf x.1 + t • w), x.2) =
          adelicArchDirDeriv w h (e_inf.symm (e_inf x.1 + t • w), x_f₀) := by
        rw [← hy_eq]
        exact h_dh.2.1 _ x_f₀ y_f hy_f
      rw [hfin_eq]
      have hu_K : e_inf x.1 + t • w ∈ K_arch := by
        refine ⟨e_inf x.1, ⟨x.1, ⟨x, hr₀, rfl⟩, rfl⟩, t • w, ?_, rfl⟩
        exact ⟨t, Metric.ball_subset_closedBall ht, w, rfl, rfl⟩
      let idx : hRf_fin.toFinset := ⟨x_f₀, hRf_fin.mem_toFinset.mpr hxf₀_R⟩
      calc ‖adelicArchDirDeriv w h (e_inf.symm (e_inf x.1 + t • w), x_f₀)‖
          ≤ B_f idx.1 (hRf_fin.mem_toFinset.mp idx.2) := hBf_le _ _ _ hu_K
        _ ≤ B_all :=
            Finset.single_le_sum (f := fun i : {z // z ∈ hRf_fin.toFinset} ↦
              B_f i.1 (hRf_fin.mem_toFinset.mp i.2))
              (fun _ _ ↦ hBf_nn _ _) (Finset.mem_attach _ idx)
    have hshift0 : shiftQ 0 = 0 := by
      dsimp only [shiftQ, infToAdele]
      rw [zero_smul, map_zero]
      exact QuotientAddGroup.mk_zero _
    have hrhs_zero : adelicPeriodicFourierCoeff (adelicArchDirDeriv w h) ξ =
        ∫ q : AdelicAddQuotient F,
          periodicTwistedQuotFun (adelicArchDirDeriv w h) ξ (q + shiftQ 0) *
            adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ *
              infToAdele (e_inf.symm ((0 : ℝ) • w)))
          ∂adelicAddQuotientProbMeasure F := by
      rw [hshift0, zero_smul, map_zero]
      have h0_ch : adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele 0) = 1 := by
        change adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * 0) = 1
        rw [mul_zero, adelicChar_zero]
      simp_rw [add_zero, h0_ch, mul_one]
      rfl
    dsimp only [Φ]
    rw [hrhs_zero]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ q ↦
        periodicTwistedQuotFun h ξ (q + shiftQ τ) *
          adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (τ • w))))
      (F' := fun τ q ↦
        periodicTwistedQuotFun (adelicArchDirDeriv w h) ξ (q + shiftQ τ) *
          adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * infToAdele (e_inf.symm (τ • w))))
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_
      (integrable_const B_all) ?_).2
    · exact Filter.Eventually.of_forall fun τ ↦
        ((continuous_periodicTwistedQuotFun hh ξ).comp
          (continuous_id.add continuous_const) |>.mul continuous_const).aestronglyMeasurable
    · exact ((continuous_periodicTwistedQuotFun hh ξ).comp
        (continuous_id.add continuous_const) |>.mul
        continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((continuous_periodicTwistedQuotFun h_dh ξ).comp
        (continuous_id.add continuous_const) |>.mul continuous_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun q τ hτ ↦ hpt_bnd q τ hτ
    · exact Filter.Eventually.of_forall fun q τ _ ↦ hpt_deriv q τ
  have hderiv_rhs : HasDerivAt Φ
      ((2 * ↑Real.pi * Complex.I * (α : ℂ)) * adelicPeriodicFourierCoeff h ξ) 0 := by
    have hfun : Φ = fun t : ℝ ↦
        cexp ((t : ℂ) * (2 * ↑Real.pi * Complex.I * (α : ℂ))) *
          adelicPeriodicFourierCoeff h ξ := by
      funext t
      rw [hΦ_closed t]
      congr 2
      push_cast
      ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (2 * ↑Real.pi * Complex.I * (α : ℂ)))
        (2 * ↑Real.pi * Complex.I * (α : ℂ)) 0 := by
      simpa only [id_eq, Complex.real_smul, one_smul] using
        (hasDerivAt_id (0 : ℝ)).smul_const (2 * ↑Real.pi * Complex.I * (α : ℂ))
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      (hlin.cexp).mul_const (adelicPeriodicFourierCoeff h ξ)
  exact hderiv_lhs.unique hderiv_rhs

end FourierSeries

end AutomorphicForm.RankinSelberg

end PaperLib
