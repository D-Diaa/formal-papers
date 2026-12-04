module

public import PaperLib.Analysis.NormedSpace.EuclideanDual
public import PaperLib.MeasureTheory.Integral.WeakStarSobolev

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak-$*$ Conservation-Law ODEs and Distributional/Weak Equivalence

Develops Banach-space weak-$*$ ODE solutions `MeasureTheory.IsWeakStarODESolOn` to `U' + G = 0`,
their scalar and vector-valued $L^1(\Omega)$ Hölder regularity via `measureIota` and
`NormedSpace.euclideanDualLinearIsometryEquiv`, admissible spacetime test curves
`MeasureTheory.IsSpacetimeTestOn`, and the equivalence between weak-$*$ conservation-law solutions
`MeasureTheory.IsWeakStarConservationLawSolOn`, spacetime distributional solutions
`MeasureTheory.IsDistributionalConservationSolOn`, and weak solutions
`MeasureTheory.IsWeakConservationSolOn`.

## Main declarations

- `MeasureTheory.IsWeakStarODESolOn`, `MeasureTheory.IsWeakStarODESolOn.barU_init`,
  `MeasureTheory.IsWeakStarODESolOn.holderOnWith`,
  `MeasureTheory.IsWeakStarODESolOn.continuousOn`,
  `MeasureTheory.IsWeakStarODESolOn.holderOnWith_measureIota`,
  `MeasureTheory.IsWeakStarODESolOn.holderOnWith_measureIota_piLp`.
- `MeasureTheory.IsSpacetimeTestOn`, `MeasureTheory.isSpacetimeTestOn_mul`,
  `MeasureTheory.IsWeakStarConservationLawSolOn`,
  `MeasureTheory.IsDistributionalConservationSolOn`,
  `MeasureTheory.IsWeakConservationSolOn`.
- `MeasureTheory.IsWeakStarConservationLawSolOn.isDistributionalConservationSolOn`,
  `MeasureTheory.IsDistributionalConservationSolOn.isWeakStarConservationLawSolOn`,
  `MeasureTheory.IsWeakStarConservationLawSolOn.isWeakConservationSolOn`.
- `[Nontrivial]` witness: `MeasureTheory.exists_isWeakStarODESolOn_and_not`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Weak-$*$ ODE solutions and $L^1$ Hölder regularity -/

section ConservationLaw

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A weak-$*$ ODE solution to `U' + G = 0` on `(a, b)` with target `Y ⊆ X*` and initial data
`U₀ ∈ X*`: `U ∈ W^{1,q}_{w*}(a, b; Y, X*)` has continuous representative
`barU = gelfandPrimitive a U₀ U'` agreeing weak-$*$ a.e. with `U`, and `U' + G = 0` weak-$*$ a.e. -/
def IsWeakStarODESolOn (a b : ℝ) (q : ℝ≥0∞) (Y : Set (StrongDual ℝ X))
    (U₀ : StrongDual ℝ X) (U U' barU G : ℝ → StrongDual ℝ X) : Prop :=
  MemWeakStarSobolevTargetOn a b q Y U U' ∧
  WeakStarAEEq (volume.restrict (Ioo a b)) U barU ∧
  (∀ t ∈ Icc a b, barU t = gelfandPrimitive a U₀ U' t) ∧
  WeakStarAEEq (volume.restrict (Ioo a b)) (U' + G) 0

@[simp, grind =] theorem isWeakStarODESolOn_iff {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)}
    {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X} :
    IsWeakStarODESolOn a b q Y U₀ U U' barU G ↔
      MemWeakStarSobolevTargetOn a b q Y U U' ∧
      WeakStarAEEq (volume.restrict (Ioo a b)) U barU ∧
      (∀ t ∈ Icc a b, barU t = gelfandPrimitive a U₀ U' t) ∧
      WeakStarAEEq (volume.restrict (Ioo a b)) (U' + G) 0 := Iff.rfl

theorem IsWeakStarODESolOn.memWeakStarSobolevTargetOn {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) :
    MemWeakStarSobolevTargetOn a b q Y U U' := h.1

theorem IsWeakStarODESolOn.ae_eq_barU {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) :
    WeakStarAEEq (volume.restrict (Ioo a b)) U barU := h.2.1

theorem IsWeakStarODESolOn.barU_eq_gelfandPrimitive {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) {t : ℝ} (ht : t ∈ Icc a b) :
    barU t = gelfandPrimitive a U₀ U' t := h.2.2.1 t ht

theorem IsWeakStarODESolOn.ode_ae_eq {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) :
    WeakStarAEEq (volume.restrict (Ioo a b)) (U' + G) 0 := h.2.2.2

theorem IsWeakStarODESolOn.barU_init {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)}
    {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) (hab : a ≤ b) : barU a = U₀ := by
  rw [h.barU_eq_gelfandPrimitive (left_mem_Icc.mpr hab), gelfandPrimitive_self]

/-- Every weak-$*$ ODE solution's continuous representative `barU` is `(1 - 1/q)`-Hölder continuous
on `[a, b]` into `X*` for `1 ≤ q ≤ ∞`. -/
theorem IsWeakStarODESolOn.holderOnWith {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)}
    {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (hq : 1 ≤ q) (hab : a ≤ b) (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) :
    ∃ C : ℝ≥0, HolderOnWith C (weakStarHolderExp q) barU (Icc a b) := by
  obtain ⟨C, hC⟩ := holderOnWith_gelfandPrimitive hq
    h.memWeakStarSobolevTargetOn.memWeakStarSobolevOn.deriv_memWeakStarLpOn
    (left_mem_Icc.mpr hab) (x₀ := U₀)
  exact ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [h.barU_eq_gelfandPrimitive ht₁, h.barU_eq_gelfandPrimitive ht₂]; exact hC t₁ ht₁ t₂ ht₂⟩

/-- Every weak-$*$ ODE solution's continuous representative `barU` is continuous on `[a, b]`
for every `1 ≤ q ≤ ∞`. -/
theorem IsWeakStarODESolOn.continuousOn {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)}
    {U₀ : StrongDual ℝ X} {U U' barU G : ℝ → StrongDual ℝ X}
    (hq : 1 ≤ q) (hab : a ≤ b) (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G) :
    ContinuousOn barU (Icc a b) :=
  (continuousOn_gelfandPrimitive hq
    h.memWeakStarSobolevTargetOn.memWeakStarSobolevOn.deriv_memWeakStarLpOn
    (left_mem_Icc.mpr hab) (x₀ := U₀)).congr fun _ ht ↦ h.barU_eq_gelfandPrimitive ht

/-- **$L^1(\Omega)$ Hölder regularity of weak-$*$ ODE solutions**: when `X = C₀(ℝ, ℝ)` and `barU t`
is represented by `u t ∈ L¹(Ω)` via `measureIota` and `SignedMeasure.toC0DualCLM`, `t ↦ u t` is
`(1 - 1/q)`-Hölder continuous in `L¹(Ω)` norm on `[a, b]`. -/
theorem IsWeakStarODESolOn.holderOnWith_measureIota {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ C₀(ℝ, ℝ))} {U₀ : StrongDual ℝ C₀(ℝ, ℝ)}
    {U U' barU G : ℝ → StrongDual ℝ C₀(ℝ, ℝ)} {Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hq : 1 ≤ q) (hab : a ≤ b) (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G)
    (hu_int : ∀ t ∈ Icc a b, IntegrableOn (u t) Ω volume)
    (hu_rep : ∀ t ∈ Icc a b, barU t = (measureIota (volume.restrict Ω) (u t)).toC0DualCLM) :
    ∃ C : ℝ≥0, ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      ∫ x in Ω, |u t₂ x - u t₁ x| ≤ C * |t₂ - t₁| ^ (1 - 1 / q.toReal) := by
  obtain ⟨C, hC⟩ := h.holderOnWith hq hab
  refine ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hdiff : barU t₂ - barU t₁ =
      (measureIota (volume.restrict Ω) (u t₂ - u t₁)).toC0DualCLM := by
    rw [hu_rep t₂ ht₂, hu_rep t₁ ht₁, ← map_sub, sub_eq_add_neg,
      ← measureIota_neg, ← measureIota_add (hu_int t₂ ht₂) (hu_int t₁ ht₁).neg, sub_eq_add_neg]
  have hnorm_eq : ∫ x in Ω, |u t₂ x - u t₁ x| = ‖barU t₂ - barU t₁‖ := by
    rw [hdiff, SignedMeasure.norm_toC0DualCLM,
      radonNorm_measureIota_eq_integral_abs ((hu_int t₂ ht₂).sub (hu_int t₁ ht₁))]
    rfl
  rw [hnorm_eq]
  have hed := hC t₂ ht₂ t₁ ht₁
  have hrpow : ENNReal.ofReal |t₂ - t₁| ^ (weakStarHolderExp q : ℝ) =
      ENNReal.ofReal (|t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (weakStarHolderExp q).2
  have hmul : ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (|t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) =
      ENNReal.ofReal ((C : ℝ) * |t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) :=
    (ENNReal.ofReal_mul (NNReal.coe_nonneg C)).symm
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, hrpow,
    ← ENNReal.ofReal_coe_nnreal, hmul] at hed
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.2 (Real.rpow_nonneg (abs_nonneg _) _))).mp
    hed
  simpa [coe_weakStarHolderExp hq] using hle

/-- **Vector-valued $L^1(\Omega)^n$ Hölder regularity** via
`NormedSpace.euclideanDualLinearIsometryEquiv`: for `X = PiLp 2 (fun _ : Fin n ↦ C₀(ℝ, ℝ))`,
a weak-$*$ ODE solution represented componentwise by `u t i ∈ L¹(Ω)` is `(1 - 1/q)`-Hölder
continuous in the Euclidean `L¹(Ω)^n` norm on `[a, b]`. -/
theorem IsWeakStarODESolOn.holderOnWith_measureIota_piLp {n : ℕ} {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ C₀(ℝ, ℝ))))}
    {U₀ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ C₀(ℝ, ℝ)))}
    {U U' barU G : ℝ → StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ C₀(ℝ, ℝ)))}
    {Ω : Set ℝ} {u : ℝ → Fin n → ℝ → ℝ}
    (hq : 1 ≤ q) (hab : a ≤ b) (h : IsWeakStarODESolOn a b q Y U₀ U U' barU G)
    (hu_int : ∀ t ∈ Icc a b, ∀ i : Fin n, IntegrableOn (u t i) Ω volume)
    (hu_rep : ∀ t ∈ Icc a b,
      barU t = NormedSpace.euclideanDualLinearIsometryEquiv C₀(ℝ, ℝ) n
        (WithLp.toLp 2 fun i ↦ (measureIota (volume.restrict Ω) (u t i)).toC0DualCLM)) :
    ∃ C : ℝ≥0, ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      √(∑ i : Fin n, (∫ x in Ω, |u t₂ i x - u t₁ i x|) ^ 2) ≤
        C * |t₂ - t₁| ^ (1 - 1 / q.toReal) := by
  obtain ⟨C, hC⟩ := h.holderOnWith hq hab
  refine ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hnorm_sq : ‖barU t₂ - barU t₁‖ ^ 2 =
      ∑ i : Fin n, (∫ x in Ω, |u t₂ i x - u t₁ i x|) ^ 2 := by
    rw [hu_rep t₂ ht₂, hu_rep t₁ ht₁, ← map_sub,
      NormedSpace.norm_sq_euclideanDualLinearIsometryEquiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp :
        ((WithLp.toLp 2 fun j ↦ (measureIota (volume.restrict Ω) (u t₂ j)).toC0DualCLM) -
          (WithLp.toLp 2 fun j ↦ (measureIota (volume.restrict Ω) (u t₁ j)).toC0DualCLM)) i =
        (measureIota (volume.restrict Ω) (u t₂ i - u t₁ i)).toC0DualCLM := by
      change (measureIota (volume.restrict Ω) (u t₂ i)).toC0DualCLM -
          (measureIota (volume.restrict Ω) (u t₁ i)).toC0DualCLM = _
      rw [← map_sub, sub_eq_add_neg, ← measureIota_neg,
        ← measureIota_add (hu_int t₂ ht₂ i) (hu_int t₁ ht₁ i).neg, sub_eq_add_neg]
    rw [hcomp, SignedMeasure.norm_toC0DualCLM,
      radonNorm_measureIota_eq_integral_abs ((hu_int t₂ ht₂ i).sub (hu_int t₁ ht₁ i))]
    rfl
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hed := hC t₂ ht₂ t₁ ht₁
  have hrpow : ENNReal.ofReal |t₂ - t₁| ^ (weakStarHolderExp q : ℝ) =
      ENNReal.ofReal (|t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (weakStarHolderExp q).2
  have hmul : ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (|t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) =
      ENNReal.ofReal ((C : ℝ) * |t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) :=
    (ENNReal.ofReal_mul (NNReal.coe_nonneg C)).symm
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, hrpow,
    ← ENNReal.ofReal_coe_nnreal, hmul] at hed
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.2 (Real.rpow_nonneg (abs_nonneg _) _))).mp
    hed
  simpa [coe_weakStarHolderExp hq] using hle

/-! ### 2. Spacetime test curves and conservation-law equivalences -/

/-- Admissible spacetime test curve `(φ, φ_t)` on `[a, b] × Ω` with values embedded in `X` via `ιX`:
at each `t ∈ [a, b]`, `φ t` and `φ_t t` lie in `C_c^∞(Ω)`, `φ b = 0` with `ιX (φ b) = 0`, and
`t ↦ ιX (φ t)` is the Bochner primitive of `t ↦ ιX (φ_t t)` on `[a, b]`. -/
def IsSpacetimeTestOn (a b : ℝ) (Ω : Set ℝ) (ιX : (ℝ → ℝ) → X)
    (φ φ_t : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc a b, IsSmoothCompactSupportOn (φ t) Ω) ∧
  (∀ t ∈ Icc a b, IsSmoothCompactSupportOn (φ_t t) Ω) ∧
  φ b = 0 ∧
  ιX (φ b) = 0 ∧
  IntegrableOn (fun t ↦ ιX (φ_t t)) (Ioo a b) volume ∧
  ∀ t ∈ Icc a b, ιX (φ t) = ιX (φ a) + ∫ s in a..t, ιX (φ_t s)

omit [CompleteSpace X] in
@[simp, grind =] theorem isSpacetimeTestOn_iff {a b : ℝ} {Ω : Set ℝ} {ιX : (ℝ → ℝ) → X}
    {φ φ_t : ℝ → ℝ → ℝ} :
    IsSpacetimeTestOn a b Ω ιX φ φ_t ↔
      (∀ t ∈ Icc a b, IsSmoothCompactSupportOn (φ t) Ω) ∧
      (∀ t ∈ Icc a b, IsSmoothCompactSupportOn (φ_t t) Ω) ∧
      φ b = 0 ∧
      ιX (φ b) = 0 ∧
      IntegrableOn (fun t ↦ ιX (φ_t t)) (Ioo a b) volume ∧
      ∀ t ∈ Icc a b, ιX (φ t) = ιX (φ a) + ∫ s in a..t, ιX (φ_t s) := Iff.rfl

/-- Tensor-product spacetime test functions `φ(t, x) = η(t) ψ(x)` satisfy `IsSpacetimeTestOn`
whenever `ιX` is homogeneous on `C_c^∞(Ω)`, `η` is smooth with `η b = 0`, and `ψ ∈ C_c^∞(Ω)`. -/
theorem isSpacetimeTestOn_mul {a b : ℝ} {Ω : Set ℝ} {ιX : (ℝ → ℝ) → X}
    (hι_smul : ∀ (c : ℝ) ψ, IsSmoothCompactSupportOn ψ Ω → ιX (c • ψ) = c • ιX ψ)
    {η ψ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηb : η b = 0)
    (hψ : IsSmoothCompactSupportOn ψ Ω) :
    IsSpacetimeTestOn a b Ω ιX (fun t ↦ η t • ψ) (fun t ↦ deriv η t • ψ) := by
  have hη'_cont : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
  refine ⟨fun t _ ↦ hψ.smul (η t), fun t _ ↦ hψ.smul (deriv η t), by simp [hηb],
    by rw [hι_smul (η b) ψ hψ, hηb, zero_smul], ?_, fun t _ ↦ ?_⟩
  · have hcont : Continuous fun t ↦ ιX (deriv η t • ψ) := by
      have : (fun t ↦ ιX (deriv η t • ψ)) = fun t ↦ deriv η t • ιX ψ :=
        funext fun t ↦ hι_smul (deriv η t) ψ hψ
      rw [this]; exact hη'_cont.smul continuous_const
    exact (hcont.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  · have hfun : (fun s ↦ ιX (deriv η s • ψ)) = fun s ↦ deriv η s • ιX ψ :=
      funext fun s ↦ hι_smul (deriv η s) ψ hψ
    rw [hι_smul (η t) ψ hψ, hι_smul (η a) ψ hψ, hfun, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hη.differentiable (by simp) s)
        (hη'_cont.intervalIntegrable _ _), sub_smul, add_sub_cancel]

/-- A weak-$*$ conservation-law solution `∂_t U + ∂_x F(U) = 0` on `(a, b) × Ω` with initial data
`U₀`: a weak-$*$ ODE solution `U' + G = 0` whose flux term `G(t)` is the `X*`-valued distributional
spatial derivative of `F(t)` on `Ω` for a.e. `t ∈ (a, b)`. -/
def IsWeakStarConservationLawSolOn (a b : ℝ) (q : ℝ≥0∞) (Y : Set (StrongDual ℝ X))
    (ιX : (ℝ → ℝ) → X) (Ω : Set ℝ) (U₀ : StrongDual ℝ X)
    (U U' barU F G : ℝ → StrongDual ℝ X) : Prop :=
  IsWeakStarODESolOn a b q Y U₀ U U' barU G ∧
  ∀ᵐ t ∂volume.restrict (Ioo a b), IsDistributionalDerivOn (F t) ιX Ω (G t)

@[simp, grind =] theorem isWeakStarConservationLawSolOn_iff {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ} {U₀ : StrongDual ℝ X}
    {U U' barU F G : ℝ → StrongDual ℝ X} :
    IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U U' barU F G ↔
      IsWeakStarODESolOn a b q Y U₀ U U' barU G ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), IsDistributionalDerivOn (F t) ιX Ω (G t) := Iff.rfl

theorem IsWeakStarConservationLawSolOn.isWeakStarODESolOn {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ} {U₀ : StrongDual ℝ X}
    {U U' barU F G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U U' barU F G) :
    IsWeakStarODESolOn a b q Y U₀ U U' barU G := h.1

theorem IsWeakStarConservationLawSolOn.ae_isDistributionalDerivOn {a b : ℝ} {q : ℝ≥0∞}
    {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ} {U₀ : StrongDual ℝ X}
    {U U' barU F G : ℝ → StrongDual ℝ X}
    (h : IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U U' barU F G) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), IsDistributionalDerivOn (F t) ιX Ω (G t) := h.2

/-- Spacetime distributional solution of `∂_t U + ∂_x F(U) = 0` with initial datum `U₀`:
`(∫_a^b (⟨U(t), ιX(φ_t(t))⟩ + ⟨F(t), ιX(∂_x φ(t))⟩) dt) + ⟨U₀, ιX(φ(a))⟩ = 0`
for every admissible spacetime test curve `(φ, φ_t)`. -/
def IsDistributionalConservationSolOn (a b : ℝ) (ιX : (ℝ → ℝ) → X) (Ω : Set ℝ)
    (U₀ : StrongDual ℝ X) (U F : ℝ → StrongDual ℝ X) : Prop :=
  ∀ φ φ_t : ℝ → ℝ → ℝ, IsSpacetimeTestOn a b Ω ιX φ φ_t →
    (∫ t in a..b, (U t (ιX (φ_t t)) + F t (ιX (deriv (φ t))))) + U₀ (ιX (φ a)) = 0

omit [CompleteSpace X] in
@[simp, grind =] theorem isDistributionalConservationSolOn_iff {a b : ℝ} {ιX : (ℝ → ℝ) → X}
    {Ω : Set ℝ} {U₀ : StrongDual ℝ X} {U F : ℝ → StrongDual ℝ X} :
    IsDistributionalConservationSolOn a b ιX Ω U₀ U F ↔
      ∀ φ φ_t : ℝ → ℝ → ℝ, IsSpacetimeTestOn a b Ω ιX φ φ_t →
        (∫ t in a..b, (U t (ιX (φ_t t)) + F t (ιX (deriv (φ t))))) + U₀ (ιX (φ a)) = 0 := Iff.rfl

/-- A weak conservation-law solution is a distributional conservation-law solution that is also
in $L^\infty_{w*}(a, b; X^*)$. -/
def IsWeakConservationSolOn (a b : ℝ) (ιX : (ℝ → ℝ) → X) (Ω : Set ℝ)
    (U₀ : StrongDual ℝ X) (U F : ℝ → StrongDual ℝ X) : Prop :=
  IsDistributionalConservationSolOn a b ιX Ω U₀ U F ∧ MemWeakStarLpOn a b ⊤ U

omit [CompleteSpace X] in
@[simp, grind =] theorem isWeakConservationSolOn_iff {a b : ℝ} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ}
    {U₀ : StrongDual ℝ X} {U F : ℝ → StrongDual ℝ X} :
    IsWeakConservationSolOn a b ιX Ω U₀ U F ↔
      IsDistributionalConservationSolOn a b ιX Ω U₀ U F ∧ MemWeakStarLpOn a b ⊤ U := Iff.rfl

omit [CompleteSpace X] in
theorem IsDistributionalConservationSolOn.congr_weakStarAEEq {a b : ℝ} {ιX : (ℝ → ℝ) → X}
    {Ω : Set ℝ} {U₀ : StrongDual ℝ X} {U₁ U₂ F : ℝ → StrongDual ℝ X}
    (hab : a ≤ b) (hU : WeakStarAEEq (volume.restrict (Ioo a b)) U₁ U₂)
    (h : IsDistributionalConservationSolOn a b ιX Ω U₀ U₁ F) :
    IsDistributionalConservationSolOn a b ιX Ω U₀ U₂ F := fun φ φ_t hφ ↦ by
  have heq : ∫ t in a..b, (U₂ t (ιX (φ_t t)) + F t (ιX (deriv (φ t)))) =
      ∫ t in a..b, (U₁ t (ιX (φ_t t)) + F t (ιX (deriv (φ t)))) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ((hU.symm.eval_ae_eq hφ.2.2.2.2.1.aestronglyMeasurable).mono
      fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  rw [heq]; exact h φ φ_t hφ

/-- **Weak-$*$ solutions are distributional solutions**: if `(U, U', barU, F, G)` is a weak-$*$
conservation-law solution on `(a, b) × Ω` (`a ≤ b`, `1 ≤ q`), then `barU` (and `U`) satisfies the
spacetime distributional conservation law. -/
theorem IsWeakStarConservationLawSolOn.isDistributionalConservationSolOn
    {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ}
    {U₀ : StrongDual ℝ X} {U U' barU F G : ℝ → StrongDual ℝ X}
    (hq : 1 ≤ q) (hab : a ≤ b)
    (h : IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U U' barU F G) :
    IsDistributionalConservationSolOn a b ιX Ω U₀ barU F := by
  have hU'_lp : MemWeakStarLpOn a b q U' :=
    h.isWeakStarODESolOn.memWeakStarSobolevTargetOn.memWeakStarSobolevOn.deriv_memWeakStarLpOn
  have hU_dist : IsDistributionalConservationSolOn a b ιX Ω U₀ U F := fun φ φ_t hφ ↦ by
    have hUbar : WeakStarAEEq (volume.restrict (Ioo a b)) U (gelfandPrimitive a U₀ U') := fun x ↦ by
      filter_upwards [h.isWeakStarODESolOn.ae_eq_barU x, ae_restrict_mem measurableSet_Ioo] with
        t ht htmem
      exact ht.trans (congrArg (· x)
        (h.isWeakStarODESolOn.barU_eq_gelfandPrimitive (Ioo_subset_Icc_self htmem)))
    have hibp := weakStar_integral_by_parts hq hU'_lp hUbar (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab hφ.2.2.2.2.1 hφ.2.2.2.2.2
    rw [hφ.2.2.2.1, map_zero, gelfandPrimitive_self] at hibp
    have hα_cont : ContinuousOn (fun t ↦ ιX (φ t)) (Icc a b) := by
      have hint_uIcc : IntegrableOn (fun t ↦ ιX (φ_t t)) (uIcc a b) volume := by
        rw [uIcc_of_le hab]
        exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr hφ.2.2.2.2.1
      have hprim_cont : ContinuousOn (fun t ↦ ∫ s in a..t, ιX (φ_t s)) (Icc a b) := by
        simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
      exact (continuousOn_const.add hprim_cont).congr hφ.2.2.2.2.2
    have hα_meas : AEStronglyMeasurable (fun t ↦ ιX (φ t)) (volume.restrict (Ioo a b)) :=
      (hα_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hU'_F : (fun t ↦ U' t (ιX (φ t))) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ F t (ιX (deriv (φ t))) := by
      filter_upwards [h.isWeakStarODESolOn.ode_ae_eq.eval_ae_eq hα_meas,
        h.ae_isDistributionalDerivOn, ae_restrict_mem measurableSet_Ioo] with t hsum hdist htmem
      have h1 : U' t (ιX (φ t)) + G t (ιX (φ t)) = 0 := hsum
      have h2 : G t (ιX (φ t)) = -F t (ιX (deriv (φ t))) :=
        hdist (φ t) (hφ.1 t (Ioo_subset_Icc_self htmem))
      linarith
    have hbar_int : IntegrableOn (fun t ↦ U t (ιX (φ_t t))) (Ioo a b) volume := by
      have hcont_p := continuousOn_gelfandPrimitive hq hU'_lp (left_mem_Icc.mpr hab) (x₀ := U₀)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_p
      have hp_int :
          IntegrableOn (fun t ↦ gelfandPrimitive a U₀ U' t (ιX (φ_t t))) (Ioo a b) volume := by
        refine (hφ.2.2.2.2.1.norm.const_mul M).mono'
          (aestronglyMeasurable_eval_of_weakStar
            (fun x ↦ ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
              (hcont_p.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
            hφ.2.2.2.2.1.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hop : |gelfandPrimitive a U₀ U' t (ιX (φ_t t))| ≤
            ‖gelfandPrimitive a U₀ U' t‖ * ‖ιX (φ_t t)‖ := by
          simpa [Real.norm_eq_abs] using (gelfandPrimitive a U₀ U' t).le_opNorm _
        rw [Real.norm_eq_abs]
        exact hop.trans
          (mul_le_mul_of_nonneg_right (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
      exact hp_int.congr (hUbar.symm.eval_ae_eq hφ.2.2.2.2.1.aestronglyMeasurable)
    have hU'_int : IntegrableOn (fun t ↦ U' t (ιX (φ t))) (Ioo a b) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨g', hg'⟩ := hU'_lp.exists_majorant
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
      refine ((memLp_one_iff_integrable.mp (hg'.memLp.mono_exponent hq)).mul_const M).mono'
        (aestronglyMeasurable_eval_of_weakStar
          (fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable
            hU'_lp.isWeakStarScalarlyIntegrable x).aestronglyMeasurable) hα_meas) ?_
      filter_upwards [ae_abs_eval_le_of_dom hg'.ae_abs_le hα_meas,
        ae_restrict_mem measurableSet_Ioo, hg'.ae_nonneg] with t ht_le ht_mem htnn
      rw [Real.norm_eq_abs]
      exact ht_le.trans (mul_le_mul_of_nonneg_left (hM t (Ioo_subset_Icc_self ht_mem)) htnn)
    have hF_int : IntegrableOn (fun t ↦ F t (ιX (deriv (φ t)))) (Ioo a b) volume :=
      hU'_int.congr hU'_F
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_add hbar_int hF_int, ← integral_congr_ae hU'_F, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, hibp]
    ring
  exact hU_dist.congr_weakStarAEEq hab h.isWeakStarODESolOn.ae_eq_barU

/-- **Converse: bounded distributional solutions are weak-$*$ solutions**: if `ιX` is linear on
`C_c^∞(Ω)` with dense image in `X`, `U, G ∈ L^q_{w*}(a, b; X*)` (`1 ≤ q`, `a < b`), `U ∈ Y` a.e.,
`G(t)` is the distributional spatial derivative of `F(t)` a.e., and `(U, F)` satisfies the
spacetime distributional conservation law with initial data `U₀`, then `U` is a weak-$*$
conservation-law solution with `U' = -G` and `barU = gelfandPrimitive a U₀ (-G)`. -/
theorem IsDistributionalConservationSolOn.isWeakStarConservationLawSolOn
    {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ}
    {U₀ : StrongDual ℝ X} {U F G : ℝ → StrongDual ℝ X}
    (hab : a < b) (hq : 1 ≤ q)
    (hι_smul : ∀ (c : ℝ) ψ, IsSmoothCompactSupportOn ψ Ω → ιX (c • ψ) = c • ιX ψ)
    (hdense : Dense (ιX '' {ψ | IsSmoothCompactSupportOn ψ Ω}))
    (hU_lp : MemWeakStarLpOn a b q U) (hU_Y : ∀ᵐ t ∂volume.restrict (Ioo a b), U t ∈ Y)
    (hG_lp : MemWeakStarLpOn a b q G)
    (hFG : ∀ᵐ t ∂volume.restrict (Ioo a b), IsDistributionalDerivOn (F t) ιX Ω (G t))
    (hdist : IsDistributionalConservationSolOn a b ιX Ω U₀ U F) :
    IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U (-G) (gelfandPrimitive a U₀ (-G)) F G := by
  have hsmul_int (h : ℝ → StrongDual ℝ X)
      (hh : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (h t))
        (volume.restrict (Ioo a b)))
      {η : ℝ → ℝ} (hη : IsSmoothCompactSupportOn η (Ioo a b)) :
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (η t • h t))
        (volume.restrict (Ioo a b)) := fun x ↦ by
    change IntegrableOn (fun t ↦ η t * h t x) (Ioo a b) volume
    exact (integrableOn_eval_mul_of_isSmoothCompactSupportOn hh hη x).congr_fun
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioo
  have hwd : HasWeakStarDerivOn a b U (-G) := by
    refine (hasWeakStarDerivOn_iff_gelfandIntegralOn hU_lp.isWeakStarScalarlyIntegrable
      hG_lp.neg.isWeakStarScalarlyIntegrable).mpr fun η hη ↦ ?_
    have hη0 : ∀ t ∉ Ioo a b, η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη.2.2 hm)
    let L : StrongDual ℝ X :=
      gelfandIntegralOn volume (Ioo a b) (fun t ↦ deriv η t • U t) +
        gelfandIntegralOn volume (Ioo a b) (fun t ↦ η t • ((-G) t))
    suffices hL : L = 0 by exact eq_neg_of_add_eq_zero_left hL
    have hsub : ιX '' {ψ | IsSmoothCompactSupportOn ψ Ω} ⊆ {x : X | L x = 0} := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have htest := isSpacetimeTestOn_mul (a := a) (b := b) hι_smul hη.1 (hη0 b (by simp)) hψ
      have heq := hdist _ _ htest
      rw [hι_smul (η a) ψ hψ, hη0 a (by simp), zero_smul, map_zero, add_zero,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at heq
      have hF_ae : (fun t ↦ F t (ιX (deriv (η t • ψ)))) =ᵐ[volume.restrict (Ioo a b)]
          fun t ↦ ((-G) t) (ιX ψ) * η t := by
        filter_upwards [hFG] with t ht
        have hderiv : deriv (η t • ψ) = η t • deriv ψ := funext fun x ↦
          deriv_const_smul (η t) (hψ.1.differentiable (by simp) x)
        rw [hderiv, hι_smul (η t) (deriv ψ) hψ.deriv, map_smul, smul_eq_mul,
          show F t (ιX (deriv ψ)) = -G t (ιX ψ) by linarith [ht ψ hψ]]
        simp [mul_comm]
      have hU_eq : ∀ t, U t (ιX (deriv η t • ψ)) = U t (ιX ψ) * deriv η t := fun t ↦ by
        rw [hι_smul (deriv η t) ψ hψ, map_smul, smul_eq_mul, mul_comm]
      have hi1 := integrableOn_eval_mul_of_isSmoothCompactSupportOn
        hU_lp.isWeakStarScalarlyIntegrable hη.deriv (ιX ψ)
      have hi2 := integrableOn_eval_mul_of_isSmoothCompactSupportOn
        hG_lp.neg.isWeakStarScalarlyIntegrable hη (ιX ψ)
      have hsum : ∫ t in Ioo a b, (U t (ιX (deriv η t • ψ)) + F t (ιX (deriv (η t • ψ)))) =
          (∫ t in Ioo a b, U t (ιX ψ) * deriv η t) + ∫ t in Ioo a b, ((-G) t) (ιX ψ) * η t := by
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (hF_ae.mono fun t ht ↦ ?_)
        dsimp only at ht ⊢; rw [hU_eq t, ht]
      rw [hsum] at heq
      change gelfandIntegralOn volume (Ioo a b) (fun t ↦ deriv η t • U t) (ιX ψ) +
          gelfandIntegralOn volume (Ioo a b) (fun t ↦ η t • ((-G) t)) (ιX ψ) = 0
      rw [gelfandIntegralOn_apply (hsmul_int U hU_lp.isWeakStarScalarlyIntegrable hη.deriv) (ιX ψ),
        gelfandIntegralOn_apply (hsmul_int (-G) hG_lp.neg.isWeakStarScalarlyIntegrable hη) (ιX ψ)]
      simpa [mul_comm] using heq
    have hcl := (isClosed_eq L.continuous continuous_const).closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at hcl
    ext x; exact hcl (mem_univ x)
  have hsob : MemWeakStarSobolevOn a b q U (-G) := ⟨hU_lp, hG_lp.neg, hwd⟩
  obtain ⟨x₀, ⟨hae_x₀, _⟩, _⟩ := existsUnique_initial_of_hasWeakStarDerivOn hab hwd
  -- Identify `x₀ = U₀` using the affine cutoff `η(t) = (b - t) / (b - a)`.
  have hx₀_eq : x₀ = U₀ := by
    let η : ℝ → ℝ := fun t ↦ (b - t) / (b - a)
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hη_sm : ContDiff ℝ ∞ η := (contDiff_const.sub contDiff_id).div_const (b - a)
    have hηa : η a = 1 := div_self hba_ne
    have hηb : η b = 0 := by simp [η]
    have hsub : ιX '' {ψ | IsSmoothCompactSupportOn ψ Ω} ⊆ {x : X | x₀ x = U₀ x} := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have htest := isSpacetimeTestOn_mul (a := a) (b := b) hι_smul hη_sm hηb hψ
      have h1 := hdist _ _ htest
      have hsol_x₀ : IsWeakStarConservationLawSolOn a b q Y ιX Ω x₀ U (-G)
          (gelfandPrimitive a x₀ (-G)) F G :=
        ⟨⟨⟨hsob, hU_Y⟩, hae_x₀, fun _ _ ↦ rfl, by simp⟩, hFG⟩
      have h2 := (hsol_x₀.isDistributionalConservationSolOn hq hab.le).congr_weakStarAEEq
        hab.le hae_x₀.symm _ _ htest
      rw [hι_smul (η a) ψ hψ, hηa, one_smul] at h1 h2
      change x₀ (ιX ψ) = U₀ (ιX ψ)
      linarith
    have hcl := (isClosed_eq x₀.continuous U₀.continuous).closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at hcl
    ext x; exact hcl (mem_univ x)
  subst hx₀_eq
  exact ⟨⟨⟨hsob, hU_Y⟩, hae_x₀, fun _ _ ↦ rfl, by simp⟩, hFG⟩

/-- **Bounded weak-$*$ solutions are weak solutions**: if `(U, U', barU, F, G)` is a weak-$*$
conservation-law solution and additionally `U ∈ L^\infty_{w*}(a, b; X*)`, then `barU` is a weak
conservation-law solution on `(a, b) × Ω`. -/
theorem IsWeakStarConservationLawSolOn.isWeakConservationSolOn
    {a b : ℝ} {q : ℝ≥0∞} {Y : Set (StrongDual ℝ X)} {ιX : (ℝ → ℝ) → X} {Ω : Set ℝ}
    {U₀ : StrongDual ℝ X} {U U' barU F G : ℝ → StrongDual ℝ X}
    (hq : 1 ≤ q) (hab : a ≤ b)
    (h : IsWeakStarConservationLawSolOn a b q Y ιX Ω U₀ U U' barU F G)
    (hU_top : MemWeakStarLpOn a b ⊤ U) :
    IsWeakConservationSolOn a b ιX Ω U₀ barU F :=
  ⟨h.isDistributionalConservationSolOn hq hab,
    hU_top.congr_weakStarAEEq h.isWeakStarODESolOn.ae_eq_barU⟩

end ConservationLaw

/-! ### 3. Nontrivial positive and negative witness -/

section Witnesses

/-- Positive & negative `[Nontrivial]` witnesses for `IsWeakStarODESolOn`: `U(t) = t • id_ℝ` solves
`U' + (-id_ℝ) = 0` with `U₀ = 0` on `(0, 1)` (with `barU 1 ≠ 0`), and fails when `U₀ = id_ℝ`. -/
theorem exists_isWeakStarODESolOn_and_not (q : ℝ≥0∞) :
    ∃ (U U' barU G : ℝ → StrongDual ℝ ℝ),
      barU 1 ≠ 0 ∧
      IsWeakStarODESolOn 0 1 q Set.univ 0 U U' barU G ∧
      ¬IsWeakStarODESolOn 0 1 q Set.univ (ContinuousLinearMap.id ℝ ℝ) U U' barU G := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let U : ℝ → StrongDual ℝ ℝ := fun t ↦ t • idR
  let U' : ℝ → StrongDual ℝ ℝ := fun _ ↦ idR
  let G : ℝ → StrongDual ℝ ℝ := fun _ ↦ -idR
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hU_lp : MemWeakStarLpOn 0 1 q U := by
    refine ⟨fun x ↦ (continuous_id.mul continuous_const).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self,
      fun _ ↦ (1 : ℝ), ae_of_all _ fun _ ↦ zero_le_one, memLp_const 1, fun x ↦ ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [U, idR, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)
  have hwd : HasWeakStarDerivOn 0 1 U U' := by
    refine ⟨hU_lp.isWeakStarScalarlyIntegrable,
      (memWeakStarLpOn_const 0 1 q idR).isWeakStarScalarlyIntegrable, fun x η hη ↦ ?_⟩
    have hη0 : ∀ t ∉ Ioo (0 : ℝ) 1, η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη.2.2 hm)
    have hderiv_mul : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ s * η s) (1 * η t + t * deriv η t) t := fun t _ ↦
      (hasDerivAt_id t).mul (hη.1.differentiable (by simp) t).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_mul
      (((continuous_const.mul hη.1.continuous).add
        (continuous_id.mul hη.deriv.1.continuous)).intervalIntegrable 0 1)
    have hi_a : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * η t) (Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul hη.1.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_b : IntegrableOn (fun t : ℝ ↦ t * deriv η t) (Ioo (0 : ℝ) 1) volume :=
      (continuous_id.mul hη.deriv.1.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hη0 1 (by simp), hη0 0 (by simp), mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_add hi_a hi_b] at hftc
    have h1 : ∫ t in Ioo (0 : ℝ) 1, U t x * deriv η t =
        x * ∫ t in Ioo (0 : ℝ) 1, t * deriv η t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [U, idR]; ring
    have h2 : ∫ t in Ioo (0 : ℝ) 1, U' t x * η t = x * ∫ t in Ioo (0 : ℝ) 1, 1 * η t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [U', idR]
    rw [h1, h2, show ∫ t in Ioo (0 : ℝ) 1, t * deriv η t =
        -∫ t in Ioo (0 : ℝ) 1, (1 : ℝ) * η t by linarith, mul_neg]
  have hsob : MemWeakStarSobolevOn 0 1 q U U' := ⟨hU_lp, memWeakStarLpOn_const 0 1 q idR, hwd⟩
  have hprim : ∀ t ∈ Icc (0 : ℝ) 1, U t = gelfandPrimitive 0 0 U' t := fun t ht ↦ by
    ext
    rw [gelfandPrimitive_apply_eq_intervalIntegral
      (memWeakStarLpOn_const 0 1 q idR).isWeakStarScalarlyIntegrable
      (left_mem_Icc.mpr zero_le_one) ht 1]
    simp [U, idR]
  refine ⟨U, U', U, G, fun h0 ↦ by simpa [U, idR] using congrArg (· (1 : ℝ)) h0,
    ⟨⟨hsob, ae_of_all _ fun _ ↦ mem_univ _⟩, WeakStarAEEq.refl U, hprim,
      by simp [U', G]⟩, fun hbad ↦ ?_⟩
  have hinit := hbad.barU_init zero_le_one
  have := congrArg (· (1 : ℝ)) hinit
  simp [U, idR] at this

end Witnesses

end MeasureTheory

end
