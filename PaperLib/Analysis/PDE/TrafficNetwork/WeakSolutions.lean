/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.TrafficNetwork.NetworkRiemann
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Conservation, Kružkov Entropy, Kirchhoff Balance, and Global Network Solutions

This module develops the weak distributional formulation of scalar conservation laws on directed
road networks: `C¹` compactly supported spacetime test functions (`IsSpacetimeTestFunOn`), weak
interior conservation (`SatisfiesRoadConservationWeakOn`), Kružkov entropy inequalities
(`SatisfiesRoadKruzkovEntropyOn`), junction test families (`IsJunctionTestFamilyOn`),
distributional junction conservation (`SatisfiesJunctionConservationWeakOn`) and its equivalence
with Kirchhoff flux balance for stationary states, Bardos–le Roux–Nédélec boundary conditions
(`SatisfiesBLNLeft`, `SatisfiesBLNRight`), and global weak entropic CGP network solutions
(`IsWeakEntropicNetworkSolution`). All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- `TrafficNetwork.IsSpacetimeTestFunOn`,
  `TrafficNetwork.SatisfiesRoadConservationWeakOn`,
  `TrafficNetwork.SatisfiesRoadKruzkovEntropyOn`
- `TrafficNetwork.satisfiesRoadConservationWeakOn_const`,
  `TrafficNetwork.satisfiesRoadKruzkovEntropyOn_const`,
  `TrafficNetwork.satisfiesRoadConservationWeakOn_of_classical`
- `TrafficNetwork.IsJunctionTestFamilyOn`,
  `TrafficNetwork.SatisfiesJunctionConservationWeakOn`,
  `TrafficNetwork.kirchhoff_iff_satisfiesJunctionConservationWeakOn_const`
- `TrafficNetwork.HasRightTraceAt`, `TrafficNetwork.HasLeftTraceAt`,
  `TrafficNetwork.SatisfiesBLNLeft`, `TrafficNetwork.SatisfiesBLNRight`,
  `TrafficNetwork.IsWeakEntropicNetworkSolution`,
  `TrafficNetwork.IsWeakEntropicNetworkSolution.tendsto_init`,
  `TrafficNetwork.IsWeakEntropicNetworkSolution.kirchhoff_ae`
-/

@[expose] public section

noncomputable section

namespace TrafficNetwork

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal Matrix

/-- A function `φ : ℝ → ℝ → ℝ` is a `C¹` compactly supported test function on `U ⊆ ℝ × ℝ`. -/
def IsSpacetimeTestFunOn (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧
    HasCompactSupport (Function.uncurry φ) ∧
    tsupport (Function.uncurry φ) ⊆ U

/-- Definitional characterization of `IsSpacetimeTestFunOn`. -/
@[grind =]
theorem isSpacetimeTestFunOn_iff {U : Set (ℝ × ℝ)} {φ : ℝ → ℝ → ℝ} :
    IsSpacetimeTestFunOn U φ ↔
      ContDiff ℝ 1 (Function.uncurry φ) ∧
        HasCompactSupport (Function.uncurry φ) ∧
        tsupport (Function.uncurry φ) ⊆ U :=
  Iff.rfl

/-- Weak distributional conservation law on a single road `(0, ∞) × (a, b)`. -/
def SatisfiesRoadConservationWeakOn (f : ℝ → ℝ) (a b : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, IsSpacetimeTestFunOn (Ioi (0 : ℝ) ×ˢ Ioo a b) φ →
    ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
      (ρ t x * deriv (fun s ↦ φ s x) t + f (ρ t x) * deriv (φ t) x) = 0

/-- Definitional characterization of `SatisfiesRoadConservationWeakOn`. -/
@[grind =]
theorem satisfiesRoadConservationWeakOn_iff {f : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ → ℝ} :
    SatisfiesRoadConservationWeakOn f a b ρ ↔
      ∀ φ : ℝ → ℝ → ℝ, IsSpacetimeTestFunOn (Ioi (0 : ℝ) ×ˢ Ioo a b) φ →
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
          (ρ t x * deriv (fun s ↦ φ s x) t + f (ρ t x) * deriv (φ t) x) = 0 :=
  Iff.rfl

/-- Kružkov distributional entropy inequality on a single road `(0, ∞) × (a, b)`. -/
def SatisfiesRoadKruzkovEntropyOn (f : ℝ → ℝ) (a b : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℝ, ∀ φ : ℝ → ℝ → ℝ,
    IsSpacetimeTestFunOn (Ioi (0 : ℝ) ×ˢ Ioo a b) φ →
    (∀ t x, 0 ≤ φ t x) →
    0 ≤ ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
      (TauCeti.PDE.kruzkovEntropy k (ρ t x) * deriv (fun s ↦ φ s x) t +
        TauCeti.PDE.kruzkovFlux f k (ρ t x) * deriv (φ t) x)

/-- Definitional characterization of `SatisfiesRoadKruzkovEntropyOn`. -/
@[grind =]
theorem satisfiesRoadKruzkovEntropyOn_iff {f : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ → ℝ} :
    SatisfiesRoadKruzkovEntropyOn f a b ρ ↔
      ∀ k : ℝ, ∀ φ : ℝ → ℝ → ℝ,
        IsSpacetimeTestFunOn (Ioi (0 : ℝ) ×ˢ Ioo a b) φ →
        (∀ t x, 0 ≤ φ t x) →
        0 ≤ ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
          (TauCeti.PDE.kruzkovEntropy k (ρ t x) * deriv (fun s ↦ φ s x) t +
            TauCeti.PDE.kruzkovFlux f k (ρ t x) * deriv (φ t) x) :=
  Iff.rfl

private lemma hasDerivAt_time_slice {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (t x : ℝ) :
    HasDerivAt (fun s ↦ φ s x) (fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)) t :=
  ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) :
    HasDerivAt (Function.uncurry φ ∘ fun s ↦ (s, x)) _ t)

private lemma hasDerivAt_space_slice {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (t x : ℝ) :
    HasDerivAt (φ t) (fderiv ℝ (Function.uncurry φ) (t, x) (0, 1)) x :=
  ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)) :
    HasDerivAt (Function.uncurry φ ∘ fun y ↦ (t, y)) _ x)

private lemma deriv_time_eq_fderiv {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (t x : ℝ) :
    deriv (fun s ↦ φ s x) t = fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) :=
  (hasDerivAt_time_slice hφ t x).deriv

private lemma deriv_space_eq_fderiv {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (t x : ℝ) :
    deriv (φ t) x = fderiv ℝ (Function.uncurry φ) (t, x) (0, 1) :=
  (hasDerivAt_space_slice hφ t x).deriv

private lemma deriv_time_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hnot : (t, x) ∉ tsupport (Function.uncurry φ)) :
    deriv (fun s ↦ φ s x) t = 0 := by
  have hev : Function.uncurry φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev_t : (fun s ↦ φ s x) =ᶠ[𝓝 t] 0 :=
    ((continuous_id.prodMk continuous_const).tendsto t).eventually hev
  rw [hev_t.deriv_eq]; simp

private lemma deriv_space_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hnot : (t, x) ∉ tsupport (Function.uncurry φ)) :
    deriv (φ t) x = 0 := by
  have hev : Function.uncurry φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev_x : (φ t) =ᶠ[𝓝 x] 0 :=
    ((continuous_const.prodMk continuous_id).tendsto x).eventually hev
  rw [hev_x.deriv_eq]; simp

private lemma integral_Ioi_deriv_time_eq_zero {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_cs : HasCompactSupport (Function.uncurry φ))
    (hφ_sub : tsupport (Function.uncurry φ) ⊆ Ioi (0 : ℝ) ×ˢ Set.univ) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), deriv (fun s ↦ φ s x) t = 0 := by
  obtain ⟨T, hT⟩ := (hφ_cs.image continuous_fst).isBounded.subset_ball (0 : ℝ)
  let R : ℝ := max T 0 + 1
  have hR_pos : 0 < R := by positivity
  have hzero_ge : ∀ t ≥ R, (t, x) ∉ tsupport (Function.uncurry φ) := fun t ht hmem ↦ by
    have hball : dist t 0 < T := Metric.mem_ball.mp (hT ⟨(t, x), hmem, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hball
    linarith [le_abs_self t, le_max_left T 0]
  have hzero_0 : (0, x) ∉ tsupport (Function.uncurry φ) := fun hmem ↦
    lt_irrefl (0 : ℝ) (hφ_sub hmem).1
  have hset : ∫ t in Ioi (0 : ℝ), deriv (fun s ↦ φ s x) t =
      ∫ t in Ioc (0 : ℝ) R, deriv (fun s ↦ φ s x) t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self ?_
    filter_upwards with t ht
    have hgt : R ≤ t := (not_le.mp (fun hle ↦ ht.2 ⟨ht.1, hle⟩)).le
    exact deriv_time_eq_zero_of_notMem_tsupport (hzero_ge t hgt)
  rw [hset, ← intervalIntegral.integral_of_le hR_pos.le]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun s ↦ φ s x) (deriv (fun s ↦ φ s x) t) t :=
    fun t _ ↦ by rw [deriv_time_eq_fderiv hφ_c1 t x]; exact hasDerivAt_time_slice hφ_c1 t x
  have hcont_dt : Continuous (fun t ↦ deriv (fun s ↦ φ s x) t) := by
    have heq : (fun t ↦ deriv (fun s ↦ φ s x) t) =
        fun t ↦ fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) :=
      funext fun t ↦ deriv_time_eq_fderiv hφ_c1 t x
    rw [heq]
    exact ((hφ_c1.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_dt.intervalIntegrable 0 R),
    show φ R x = Function.uncurry φ (R, x) from rfl,
    show φ 0 x = Function.uncurry φ (0, x) from rfl,
    image_eq_zero_of_notMem_tsupport (hzero_ge R le_rfl),
    image_eq_zero_of_notMem_tsupport hzero_0, sub_self]

private lemma integral_Ioo_deriv_space_eq_sub {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ)) {a b : ℝ} (hab : a < b) (t : ℝ) :
    ∫ x in Ioo a b, deriv (φ t) x = φ t b - φ t a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (φ t) (deriv (φ t) x) x := fun x _ ↦ by
    rw [deriv_space_eq_fderiv hφ_c1 t x]; exact hasDerivAt_space_slice hφ_c1 t x
  have hcont_dx : Continuous (fun x ↦ deriv (φ t) x) := by
    have heq : (fun x ↦ deriv (φ t) x) =
        fun x ↦ fderiv ℝ (Function.uncurry φ) (t, x) (0, 1) :=
      funext fun x ↦ deriv_space_eq_fderiv hφ_c1 t x
    rw [heq]
    exact ((hφ_c1.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_dx.intervalIntegrable a b)

private lemma integrableOn_prod_of_testFun {F : ℝ × ℝ → ℝ} {s t : Set ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ_cs : HasCompactSupport (Function.uncurry φ))
    (hφ_sub : tsupport (Function.uncurry φ) ⊆ s ×ˢ t)
    (hF_cont : ContinuousOn F (s ×ˢ t))
    (hF_zero : ∀ p, p ∉ tsupport (Function.uncurry φ) → F p = 0) :
    Integrable F ((volume.restrict s).prod (volume.restrict t)) := by
  rw [Measure.prod_restrict]
  have hK_int : IntegrableOn F (tsupport (Function.uncurry φ)) :=
    (hF_cont.mono hφ_sub).integrableOn_compact hφ_cs
  have hae : F =ᵐ[volume.restrict (s ×ˢ t)] (tsupport (Function.uncurry φ)).indicator F := by
    filter_upwards with p
    by_cases hp : p ∈ tsupport (Function.uncurry φ)
    · simp [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp, hF_zero p hp]
  exact ((hK_int.integrable_indicator hφ_cs.isClosed.measurableSet).integrableOn).congr hae.symm

private lemma integral_const_pair_eq_zero {a b c₁ c₂ : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsSpacetimeTestFunOn (Ioi (0 : ℝ) ×ˢ Ioo a b) φ) :
    ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
      (c₁ * deriv (fun s ↦ φ s x) t + c₂ * deriv (φ t) x) = 0 := by
  by_cases hab : a < b
  · obtain ⟨hφ_c1, hφ_cs, hφ_sub⟩ := hφ
    have hcont_t : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) := by
      have : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) =
          fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) :=
        funext fun p ↦ deriv_time_eq_fderiv hφ_c1 p.1 p.2
      rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont_x : Continuous (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) := by
      have : (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) :=
        funext fun p ↦ deriv_space_eq_fderiv hφ_c1 p.1 p.2
      rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_t : Integrable (fun p : ℝ × ℝ ↦ c₁ * deriv (fun s ↦ φ s p.2) p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) :=
      integrableOn_prod_of_testFun hφ_cs hφ_sub (continuous_const.mul hcont_t).continuousOn
        fun p hp ↦ by simp [deriv_time_eq_zero_of_notMem_tsupport hp]
    have hint_x : Integrable (fun p : ℝ × ℝ ↦ c₂ * deriv (φ p.1) p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) :=
      integrableOn_prod_of_testFun hφ_cs hφ_sub (continuous_const.mul hcont_x).continuousOn
        fun p hp ↦ by simp [deriv_space_eq_zero_of_notMem_tsupport hp]
    have hsplit :
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
          (c₁ * deriv (fun s ↦ φ s x) t + c₂ * deriv (φ t) x) =
        (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₁ * deriv (fun s ↦ φ s x) t) +
        (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₂ * deriv (φ t) x) := by
      have h := integral_add hint_t hint_x
      have h1 :
          ∫ z, (c₁ * deriv (fun s ↦ φ s z.2) z.1 + c₂ * deriv (φ z.1) z.2)
            ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
          ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
            (c₁ * deriv (fun s ↦ φ s x) t + c₂ * deriv (φ t) x) :=
        integral_prod _ (hint_t.add hint_x)
      have h2 :
          ∫ z, c₁ * deriv (fun s ↦ φ s z.2) z.1
            ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
          ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₁ * deriv (fun s ↦ φ s x) t :=
        integral_prod _ hint_t
      have h3 :
          ∫ z, c₂ * deriv (φ z.1) z.2
            ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
          ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₂ * deriv (φ t) x :=
        integral_prod _ hint_x
      change (∫ z, (c₁ * deriv (fun s ↦ φ s z.2) z.1 + c₂ * deriv (φ z.1) z.2)
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) = _ at h
      linarith
    rw [hsplit]
    have hterm1 : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₁ * deriv (fun s ↦ φ s x) t = 0 := by
      rw [integral_integral_swap hint_t]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      rw [integral_const_mul,
        integral_Ioi_deriv_time_eq_zero hφ_c1 hφ_cs
          (hφ_sub.trans (Set.prod_mono Subset.rfl (subset_univ _))) x,
        mul_zero]
    have hterm2 : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c₂ * deriv (φ t) x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      rw [integral_const_mul, integral_Ioo_deriv_space_eq_sub hφ_c1 hab t]
      have ha0 : φ t a = 0 := by
        change Function.uncurry φ (t, a) = 0
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl a (hφ_sub hmem).2.1
      have hb0 : φ t b = 0 := by
        change Function.uncurry φ (t, b) = 0
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl b (hφ_sub hmem).2.2
      rw [ha0, hb0, sub_self, mul_zero]
    rw [hterm1, hterm2, add_zero]
  · simp [Ioo_eq_empty hab]

/-- Every constant density profile satisfies `SatisfiesRoadConservationWeakOn`. -/
theorem satisfiesRoadConservationWeakOn_const (f : ℝ → ℝ) (a b c : ℝ) :
    SatisfiesRoadConservationWeakOn f a b (fun _ _ ↦ c) :=
  fun _ hφ ↦ integral_const_pair_eq_zero hφ

/-- Every constant density profile satisfies `SatisfiesRoadKruzkovEntropyOn`. -/
theorem satisfiesRoadKruzkovEntropyOn_const (f : ℝ → ℝ) (a b c : ℝ) :
    SatisfiesRoadKruzkovEntropyOn f a b (fun _ _ ↦ c) :=
  fun _ _ hφ _ ↦ (integral_const_pair_eq_zero hφ).ge

/-- Every classical `C¹` solution of `∂_t ρ + ∂_x (f(ρ)) = 0` on `(0, ∞) × (a, b)` satisfies
`SatisfiesRoadConservationWeakOn`. -/
theorem satisfiesRoadConservationWeakOn_of_classical {f : ℝ → ℝ} {a b : ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ Ioo a b))
    (hfρ_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (ρ p.1 p.2)) (Ioi (0 : ℝ) ×ˢ Ioo a b))
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f (Ioi (0 : ℝ)) (Ioo a b)
      (Function.uncurry ρ)) :
    SatisfiesRoadConservationWeakOn f a b ρ := by
  intro φ hφ
  obtain ⟨hφ_c1, hφ_cs, hφ_sub⟩ := hφ
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo a b) := isOpen_Ioi.prod isOpen_Ioo
  let g1 : ℝ × ℝ → ℝ := fun p ↦ ρ p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1
  let g2 : ℝ × ℝ → ℝ := fun p ↦ f (ρ p.1 p.2) * deriv (φ p.1) p.2
  let h1 : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ρ s p.2) p.1 * φ p.1 p.2
  let h2 : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ f (ρ p.1 y)) p.2 * φ p.1 p.2
  have hcont_dtφ : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) := by
    have : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) :=
      funext fun p ↦ deriv_time_eq_fderiv hφ_c1 p.1 p.2
    rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_dxφ : Continuous (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) := by
    have : (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) :=
      funext fun p ↦ deriv_space_eq_fderiv hφ_c1 p.1 p.2
    rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdtρ_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo a b,
      deriv (fun s ↦ ρ s p.2) p.1 =
        fderivWithin ℝ (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ Ioo a b) p (1, 0) := by
    intro p hp
    have hd := (hρ_c1.differentiableOn one_ne_zero p hp).differentiableAt (hopen.mem_nhds hp)
    rw [fderivWithin_of_isOpen hopen hp]
    exact (hd.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hdxρ_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo a b,
      deriv (fun y ↦ f (ρ p.1 y)) p.2 =
        fderivWithin ℝ (fun q : ℝ × ℝ ↦ f (ρ q.1 q.2)) (Ioi (0 : ℝ) ×ˢ Ioo a b) p (0, 1) := by
    intro p hp
    have hd := (hfρ_c1.differentiableOn one_ne_zero p hp).differentiableAt (hopen.mem_nhds hp)
    rw [fderivWithin_of_isOpen hopen hp]
    exact (hd.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hg1_int :
      Integrable g1 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) :=
    integrableOn_prod_of_testFun hφ_cs hφ_sub (hρ_c1.continuousOn.mul hcont_dtφ.continuousOn)
      fun p hp ↦ by simp [g1, deriv_time_eq_zero_of_notMem_tsupport hp]
  have hg2_int :
      Integrable g2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) :=
    integrableOn_prod_of_testFun hφ_cs hφ_sub (hfρ_c1.continuousOn.mul hcont_dxφ.continuousOn)
      fun p hp ↦ by simp [g2, deriv_space_eq_zero_of_notMem_tsupport hp]
  have hh1_int :
      Integrable h1 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) := by
    refine integrableOn_prod_of_testFun hφ_cs hφ_sub ?_ fun p hp ↦ by
      dsimp only [h1]
      have hφ0 : φ p.1 p.2 = 0 := by
        change Function.uncurry φ p = 0
        exact image_eq_zero_of_notMem_tsupport hp
      rw [hφ0, mul_zero]
    exact (((hρ_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).clm_apply
      continuousOn_const).congr fun p hp ↦ hdtρ_eq p hp).mul hφ_c1.continuous.continuousOn
  have hh2_int :
      Integrable h2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) := by
    refine integrableOn_prod_of_testFun hφ_cs hφ_sub ?_ fun p hp ↦ by
      dsimp only [h2]
      have hφ0 : φ p.1 p.2 = 0 := by
        change Function.uncurry φ p = 0
        exact image_eq_zero_of_notMem_tsupport hp
      rw [hφ0, mul_zero]
    exact (((hfρ_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).clm_apply
      continuousOn_const).congr fun p hp ↦ hdxρ_eq p hp).mul hφ_c1.continuous.continuousOn
  have hsplit :
      ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (g1 (t, x) + g2 (t, x)) =
        (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g1 (t, x)) +
        (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g2 (t, x)) := by
    have h := integral_add hg1_int hg2_int
    have h1' :
        ∫ z, (g1 z + g2 z)
          ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (g1 (t, x) + g2 (t, x)) :=
      integral_prod _ (hg1_int.add hg2_int)
    have h2' :
        ∫ z, g1 z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g1 (t, x) :=
      integral_prod _ hg1_int
    have h3' :
        ∫ z, g2 z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g2 (t, x) :=
      integral_prod _ hg2_int
    change (∫ z, (g1 z + g2 z)
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) = _ at h
    linarith
  have h1_ibp : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g1 (t, x) =
      -(∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h1 (t, x)) := by
    rw [integral_integral_swap hg1_int]
    have hswap1 : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h1 (t, x) =
        ∫ x in Ioo a b, ∫ t in Ioi (0 : ℝ), h1 (t, x) :=
      integral_integral_swap hh1_int
    rw [hswap1, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hcomp_t : IsCompact (Prod.fst '' tsupport (Function.uncurry φ)) :=
      hφ_cs.image continuous_fst
    by_cases hne : (Prod.fst '' tsupport (Function.uncurry φ)).Nonempty
    · obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hcomp_t.exists_isMinOn hne continuousOn_id
      obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := hcomp_t.exists_isMaxOn hne continuousOn_id
      have ht₁_pos : 0 < t₁ := by obtain ⟨p, hp, rfl⟩ := ht₁_mem; exact (hφ_sub hp).1
      let A : ℝ := t₁ / 2
      let B : ℝ := t₂ + 1
      have hA_pos : 0 < A := half_pos ht₁_pos
      have hAB : A < B := by
        have h12 : t₁ ≤ t₂ := ht₁_min ht₂_mem
        dsimp only [A, B]; linarith
      have hzero_out : ∀ t, t ∉ Ioo A B → (t, x) ∉ tsupport (Function.uncurry φ) := fun t ht hmem ↦
        ht ⟨by
          have hm : t₁ ≤ t := ht₁_min ⟨(t, x), hmem, rfl⟩
          dsimp only [A]; linarith, by
          have hM : t ≤ t₂ := ht₂_max ⟨(t, x), hmem, rfl⟩
          dsimp only [B]; linarith⟩
      have hIoi_g : ∫ t in Ioi (0 : ℝ), g1 (t, x) = ∫ t in Ioc A B, g1 (t, x) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun t ht ↦ lt_trans hA_pos ht.1) ?_
        filter_upwards with t ht
        simp [g1, deriv_time_eq_zero_of_notMem_tsupport (hzero_out t fun h ↦ ht.2 ⟨h.1, h.2.le⟩)]
      have hIoi_h : ∫ t in Ioi (0 : ℝ), h1 (t, x) = ∫ t in Ioc A B, h1 (t, x) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun t ht ↦ lt_trans hA_pos ht.1) ?_
        filter_upwards with t ht
        rw [show h1 (t, x) = 0 from by
          dsimp only [h1]
          rw [show φ t x = Function.uncurry φ (t, x) from rfl,
            image_eq_zero_of_notMem_tsupport (hzero_out t fun h ↦ ht.2 ⟨h.1, h.2.le⟩), mul_zero]]
      rw [hIoi_g, hIoi_h, ← intervalIntegral.integral_of_le hAB.le,
        ← intervalIntegral.integral_of_le hAB.le]
      have hderiv_prod : ∀ t ∈ uIcc A B,
          HasDerivAt (fun s ↦ ρ s x * φ s x) (h1 (t, x) + g1 (t, x)) t := fun t ht ↦ by
        rw [uIcc_of_le hAB.le] at ht
        have ht' : t ∈ Icc A B := ht
        have hp : (t, x) ∈ Ioi (0 : ℝ) ×ˢ Ioo a b := ⟨lt_of_lt_of_le hA_pos ht'.1, hx⟩
        have hdρ : HasDerivAt (fun s ↦ ρ s x) (deriv (fun s ↦ ρ s x) t) t := by
          have hsol' := hsol
          rw [TauCeti.PDE.isClassicalConservationSolution_iff] at hsol'
          exact ((hsol' t hp.1 x hp.2).1 : DifferentiableAt ℝ (fun s ↦ ρ s x) t).hasDerivAt
        have hdφ : HasDerivAt (fun s ↦ φ s x) (deriv (fun s ↦ φ s x) t) t := by
          rw [deriv_time_eq_fderiv hφ_c1 t x]; exact hasDerivAt_time_slice hφ_c1 t x
        exact hdρ.mul hdφ
      have hcont_g : ContinuousOn (fun t ↦ g1 (t, x)) (uIcc A B) := by
        rw [uIcc_of_le hAB.le]
        exact (hρ_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨lt_of_lt_of_le hA_pos (ht : t ∈ Icc A B).1, hx⟩).mul
          (hcont_dtφ.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hcont_h : ContinuousOn (fun t ↦ h1 (t, x)) (uIcc A B) := by
        rw [uIcc_of_le hAB.le]
        have hd : ContinuousOn (fun t ↦ deriv (fun s ↦ ρ s x) t) (Icc A B) :=
          (((hρ_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).clm_apply
            continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨lt_of_lt_of_le hA_pos (ht : t ∈ Icc A B).1, hx⟩).congr
            fun t ht ↦ hdtρ_eq (t, x) ⟨lt_of_lt_of_le hA_pos (ht : t ∈ Icc A B).1, hx⟩
        exact hd.mul (hφ_c1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
        (hcont_h.intervalIntegrable.add hcont_g.intervalIntegrable)
      rw [intervalIntegral.integral_add hcont_h.intervalIntegrable hcont_g.intervalIntegrable,
        show φ A x = Function.uncurry φ (A, x) from rfl,
        show φ B x = Function.uncurry φ (B, x) from rfl,
        image_eq_zero_of_notMem_tsupport (hzero_out A fun h ↦ lt_irrefl A h.1),
        image_eq_zero_of_notMem_tsupport (hzero_out B fun h ↦ lt_irrefl B h.2),
        mul_zero, mul_zero, sub_self] at hftc
      linarith
    · have hempty : tsupport (Function.uncurry φ) = ∅ := by
        by_contra hne'; exact hne ((Set.nonempty_iff_ne_empty.mpr hne').image Prod.fst)
      have hg0 : ∀ t, g1 (t, x) = 0 := fun t ↦ by
        simp [g1, deriv_time_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty _)]
      have hh0 : ∀ t, h1 (t, x) = 0 := fun t ↦ by
        dsimp only [h1]
        have hφ0 : φ t x = 0 := by
          change Function.uncurry φ (t, x) = 0
          exact image_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty _)
        rw [hφ0, mul_zero]
      simp [hg0, hh0]
  have h2_ibp : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, g2 (t, x) =
      -(∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h2 (t, x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hcomp_x : IsCompact (Prod.snd '' tsupport (Function.uncurry φ)) :=
      hφ_cs.image continuous_snd
    by_cases hne : (Prod.snd '' tsupport (Function.uncurry φ)).Nonempty
    · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := hcomp_x.exists_isMinOn hne continuousOn_id
      obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := hcomp_x.exists_isMaxOn hne continuousOn_id
      have hx₁_gt : a < x₁ := by obtain ⟨p, hp, rfl⟩ := hx₁_mem; exact (hφ_sub hp).2.1
      have hx₂_lt : x₂ < b := by obtain ⟨p, hp, rfl⟩ := hx₂_mem; exact (hφ_sub hp).2.2
      let A : ℝ := (a + x₁) / 2
      let B : ℝ := (x₂ + b) / 2
      have haA : a < A := by dsimp only [A]; linarith
      have hBb : B < b := by dsimp only [B]; linarith
      have hAB : A < B := by
        have h12 : x₁ ≤ x₂ := hx₁_min hx₂_mem
        dsimp only [A, B]; linarith
      have hzero_out : ∀ x, x ∉ Ioo A B → (t, x) ∉ tsupport (Function.uncurry φ) := fun x hx hmem ↦
        hx ⟨by
          have hm : x₁ ≤ x := hx₁_min ⟨(t, x), hmem, rfl⟩
          dsimp only [A]; linarith, by
          have hM : x ≤ x₂ := hx₂_max ⟨(t, x), hmem, rfl⟩
          dsimp only [B]; linarith⟩
      have hIoo_g : ∫ x in Ioo a b, g2 (t, x) = ∫ x in Ioc A B, g2 (t, x) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
          (fun x hx ↦ ⟨lt_trans haA hx.1, lt_of_le_of_lt hx.2 hBb⟩) ?_
        filter_upwards with x hx
        simp [g2, deriv_space_eq_zero_of_notMem_tsupport (hzero_out x fun h ↦ hx.2 ⟨h.1, h.2.le⟩)]
      have hIoo_h : ∫ x in Ioo a b, h2 (t, x) = ∫ x in Ioc A B, h2 (t, x) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
          (fun x hx ↦ ⟨lt_trans haA hx.1, lt_of_le_of_lt hx.2 hBb⟩) ?_
        filter_upwards with x hx
        dsimp only [h2]
        have hφ0 : φ t x = 0 := by
          change Function.uncurry φ (t, x) = 0
          exact image_eq_zero_of_notMem_tsupport (hzero_out x fun h ↦ hx.2 ⟨h.1, h.2.le⟩)
        rw [hφ0, mul_zero]
      rw [hIoo_g, hIoo_h, ← intervalIntegral.integral_of_le hAB.le,
        ← intervalIntegral.integral_of_le hAB.le]
      have hderiv_prod : ∀ x ∈ uIcc A B,
          HasDerivAt (fun y ↦ f (ρ t y) * φ t y) (h2 (t, x) + g2 (t, x)) x := fun x hx ↦ by
        rw [uIcc_of_le hAB.le] at hx
        have hx' : x ∈ Icc A B := hx
        have hp : (t, x) ∈ Ioi (0 : ℝ) ×ˢ Ioo a b :=
          ⟨ht, lt_of_lt_of_le haA hx'.1, lt_of_le_of_lt hx'.2 hBb⟩
        have hdfρ : HasDerivAt (fun y ↦ f (ρ t y)) (deriv (fun y ↦ f (ρ t y)) x) x := by
          have hd : DifferentiableAt ℝ (fun y ↦ f (ρ t y)) x :=
            ((hfρ_c1.differentiableOn one_ne_zero (t, x) hp).differentiableAt
              (hopen.mem_nhds hp)).comp x ((differentiableAt_const t).prodMk differentiableAt_id)
          exact hd.hasDerivAt
        have hdφ : HasDerivAt (φ t) (deriv (φ t) x) x := by
          rw [deriv_space_eq_fderiv hφ_c1 t x]; exact hasDerivAt_space_slice hφ_c1 t x
        exact hdfρ.mul hdφ
      have hcont_g : ContinuousOn (fun x ↦ g2 (t, x)) (uIcc A B) := by
        rw [uIcc_of_le hAB.le]
        exact (hfρ_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, lt_of_lt_of_le haA (hx : x ∈ Icc A B).1,
            lt_of_le_of_lt (hx : x ∈ Icc A B).2 hBb⟩).mul
          (hcont_dxφ.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hcont_h : ContinuousOn (fun x ↦ h2 (t, x)) (uIcc A B) := by
        rw [uIcc_of_le hAB.le]
        have hd : ContinuousOn (fun x ↦ deriv (fun y ↦ f (ρ t y)) x) (Icc A B) :=
          (((hfρ_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).clm_apply
            continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨ht, lt_of_lt_of_le haA (hx : x ∈ Icc A B).1,
              lt_of_le_of_lt (hx : x ∈ Icc A B).2 hBb⟩).congr
            fun x hx ↦ hdxρ_eq (t, x)
              ⟨ht, lt_of_lt_of_le haA (hx : x ∈ Icc A B).1,
                lt_of_le_of_lt (hx : x ∈ Icc A B).2 hBb⟩
        exact hd.mul (hφ_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
        (hcont_h.intervalIntegrable.add hcont_g.intervalIntegrable)
      rw [intervalIntegral.integral_add hcont_h.intervalIntegrable hcont_g.intervalIntegrable,
        show φ t A = Function.uncurry φ (t, A) from rfl,
        show φ t B = Function.uncurry φ (t, B) from rfl,
        image_eq_zero_of_notMem_tsupport (hzero_out A fun h ↦ lt_irrefl A h.1),
        image_eq_zero_of_notMem_tsupport (hzero_out B fun h ↦ lt_irrefl B h.2),
        mul_zero, mul_zero, sub_self] at hftc
      linarith
    · have hempty : tsupport (Function.uncurry φ) = ∅ := by
        by_contra hne'; exact hne ((Set.nonempty_iff_ne_empty.mpr hne').image Prod.snd)
      have hg0 : ∀ x, g2 (t, x) = 0 := fun x ↦ by
        simp [g2, deriv_space_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty _)]
      have hh0 : ∀ x, h2 (t, x) = 0 := fun x ↦ by
        dsimp only [h2]
        have hφ0 : φ t x = 0 := by
          change Function.uncurry φ (t, x) = 0
          exact image_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty _)
        rw [hφ0, mul_zero]
      simp [hg0, hh0]
  have hsum_h :
      (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h1 (t, x)) +
        (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h2 (t, x)) =
      ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (h1 (t, x) + h2 (t, x)) := by
    have h := integral_add hh1_int hh2_int
    have h1' :
        ∫ z, (h1 z + h2 z)
          ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (h1 (t, x) + h2 (t, x)) :=
      integral_prod _ (hh1_int.add hh2_int)
    have h2' :
        ∫ z, h1 z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h1 (t, x) :=
      integral_prod _ hh1_int
    have h3' :
        ∫ z, h2 z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, h2 (t, x) :=
      integral_prod _ hh2_int
    change (∫ z, (h1 z + h2 z)
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) = _ at h
    linarith
  have hzero_h : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (h1 (t, x) + h2 (t, x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [TauCeti.PDE.isClassicalConservationSolution_iff] at hsol
    have hpde := (hsol t ht x hx).2.2
    dsimp only [Function.uncurry] at hpde
    dsimp only [h1, h2]
    linear_combination hpde * φ t x
  change ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (g1 (t, x) + g2 (t, x)) = 0
  rw [hsplit, h1_ibp, h2_ibp]
  linarith [hsum_h, hzero_h]

/-- A smooth junction test family on `n` incoming roads and `m` outgoing roads. -/
def IsJunctionTestFamilyOn {n m : ℕ} (aIn bIn : Fin n → ℝ) (aOut bOut : Fin m → ℝ)
    (φIn : Fin n → ℝ → ℝ → ℝ) (φOut : Fin m → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (Function.uncurry (φIn i)) ∧
      HasCompactSupport (Function.uncurry (φIn i)) ∧
      tsupport (Function.uncurry (φIn i)) ⊆ Ioi (0 : ℝ) ×ˢ Set.univ ∧
      ∀ t, φIn i t (aIn i) = 0) ∧
    (∀ j, ContDiff ℝ 1 (Function.uncurry (φOut j)) ∧
      HasCompactSupport (Function.uncurry (φOut j)) ∧
      tsupport (Function.uncurry (φOut j)) ⊆ Ioi (0 : ℝ) ×ˢ Set.univ ∧
      ∀ t, φOut j t (bOut j) = 0) ∧
    ∃ ψ : ℝ → ℝ, (∀ i t, φIn i t (bIn i) = ψ t) ∧ (∀ j t, φOut j t (aOut j) = ψ t)

/-- Distributional conservation across a junction against smooth junction test families. -/
def SatisfiesJunctionConservationWeakOn {n m : ℕ} (f : ℝ → ℝ)
    (aIn bIn : Fin n → ℝ) (aOut bOut : Fin m → ℝ)
    (ρIn : Fin n → ℝ → ℝ → ℝ) (ρOut : Fin m → ℝ → ℝ → ℝ) : Prop :=
  ∀ φIn φOut, IsJunctionTestFamilyOn aIn bIn aOut bOut φIn φOut →
    (∑ i : Fin n, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aIn i) (bIn i),
      (ρIn i t x * deriv (fun s ↦ φIn i s x) t + f (ρIn i t x) * deriv (φIn i t) x)) +
    (∑ j : Fin m, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aOut j) (bOut j),
      (ρOut j t x * deriv (fun s ↦ φOut j s x) t + f (ρOut j t x) * deriv (φOut j t) x)) = 0

private lemma integral_const_junction_road {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    {φ : ℝ → ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_cs : HasCompactSupport (Function.uncurry φ))
    (hφ_sub : tsupport (Function.uncurry φ) ⊆ Ioi (0 : ℝ) ×ˢ Set.univ) :
    ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b,
      (c * deriv (fun s ↦ φ s x) t + f c * deriv (φ t) x) =
      f c * ∫ t in Ioi (0 : ℝ), (φ t b - φ t a) := by
  have hcont_t : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) := by
    have : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) :=
      funext fun p ↦ deriv_time_eq_fderiv hφ_c1 p.1 p.2
    rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_x : Continuous (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) := by
    have : (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) :=
      funext fun p ↦ deriv_space_eq_fderiv hφ_c1 p.1 p.2
    rw [this]; exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_prod : ∀ G : ℝ × ℝ → ℝ, Continuous G →
      (∀ p, p ∉ tsupport (Function.uncurry φ) → G p = 0) →
      Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) := by
    intro G hG_cont hG_zero
    have hG_cs : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact hφ_cs
      fun p hp ↦ by by_contra hnot; exact hp (hG_zero p hnot)
    rw [Measure.prod_restrict]
    exact (hG_cont.integrable_of_hasCompactSupport hG_cs).integrableOn
  have hint_t := hint_prod (fun p ↦ c * deriv (fun s ↦ φ s p.2) p.1)
    (continuous_const.mul hcont_t) fun p hp ↦ by simp [deriv_time_eq_zero_of_notMem_tsupport hp]
  have hint_x := hint_prod (fun p ↦ f c * deriv (φ p.1) p.2)
    (continuous_const.mul hcont_x) fun p hp ↦ by simp [deriv_space_eq_zero_of_notMem_tsupport hp]
  have hsplit :
      ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (c * deriv (fun s ↦ φ s x) t + f c * deriv (φ t) x) =
      (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c * deriv (fun s ↦ φ s x) t) +
      (∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, f c * deriv (φ t) x) := by
    have h := integral_add hint_t hint_x
    have h1' :
        ∫ z, (c * deriv (fun s ↦ φ s z.2) z.1 + f c * deriv (φ z.1) z.2)
          ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, (c * deriv (fun s ↦ φ s x) t + f c * deriv (φ t) x) :=
      integral_prod _ (hint_t.add hint_x)
    have h2' :
        ∫ z, c * deriv (fun s ↦ φ s z.2) z.1
          ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c * deriv (fun s ↦ φ s x) t :=
      integral_prod _ hint_t
    have h3' :
        ∫ z, f c * deriv (φ z.1) z.2
          ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b)) =
        ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, f c * deriv (φ t) x :=
      integral_prod _ hint_x
    change (∫ z, (c * deriv (fun s ↦ φ s z.2) z.1 + f c * deriv (φ z.1) z.2)
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) = _ at h
    linarith
  rw [hsplit]
  have hterm1 : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, c * deriv (fun s ↦ φ s x) t = 0 := by
    rw [integral_integral_swap hint_t]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [integral_const_mul, integral_Ioi_deriv_time_eq_zero hφ_c1 hφ_cs hφ_sub x, mul_zero]
  rw [hterm1, zero_add]
  have hterm2 : ∫ t in Ioi (0 : ℝ), ∫ x in Ioo a b, f c * deriv (φ t) x =
      ∫ t in Ioi (0 : ℝ), f c * (φ t b - φ t a) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [integral_const_mul, integral_Ioo_deriv_space_eq_sub hφ_c1 hab t]
  rw [hterm2, integral_const_mul]

/-- **Rankine–Hugoniot / Kirchhoff flux balance at a junction** (Holden–Risebro 1995;
Coclite–Garavello–Piccoli 2005): stationary constant road densities satisfy distributional junction
conservation if and only if total incoming flux equals total outgoing flux. -/
theorem kirchhoff_iff_satisfiesJunctionConservationWeakOn_const {n m : ℕ} (f : ℝ → ℝ)
    {aIn bIn : Fin n → ℝ} {aOut bOut : Fin m → ℝ}
    (hIn : ∀ i, aIn i < bIn i) (hOut : ∀ j, aOut j < bOut j)
    (ρIn : Fin n → ℝ) (ρOut : Fin m → ℝ) :
    SatisfiesJunctionConservationWeakOn f aIn bIn aOut bOut
        (fun i _ _ ↦ ρIn i) (fun j _ _ ↦ ρOut j) ↔
      ∑ i : Fin n, f (ρIn i) = ∑ j : Fin m, f (ρOut j) := by
  constructor
  · intro hcons
    let ψb : ContDiffBump (2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let χIn : Fin n → ContDiffBump (0 : ℝ) := fun i ↦
      ⟨(bIn i - aIn i) / 4, (bIn i - aIn i) / 2, by linarith [hIn i], by linarith [hIn i]⟩
    let χOut : Fin m → ContDiffBump (0 : ℝ) := fun j ↦
      ⟨(bOut j - aOut j) / 4, (bOut j - aOut j) / 2, by linarith [hOut j], by linarith [hOut j]⟩
    let φIn : Fin n → ℝ → ℝ → ℝ := fun i t x ↦ ψb t * (χIn i) (x - bIn i)
    let φOut : Fin m → ℝ → ℝ → ℝ := fun j t x ↦ ψb t * (χOut j) (x - aOut j)
    have hψb_sub : ∀ p : ℝ × ℝ, p.1 ≤ 0 → (fun q : ℝ × ℝ ↦ ψb q.1) =ᶠ[𝓝 p] 0 := by
      intro p hp
      have hopen : IsOpen (Iio (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨by change p.1 < 1; linarith, trivial⟩] with q hq
      have hnot : q.1 ∉ Metric.ball (2 : ℝ) (1 / 2) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        intro hlt
        have hq1 : q.1 < 1 := hq.1
        linarith [hlt.1]
      by_contra hne
      rw [← ψb.support_eq] at hnot
      exact hnot hne
    have hfam : IsJunctionTestFamilyOn aIn bIn aOut bOut φIn φOut := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, ψb, fun i t ↦ ?_, fun j t ↦ ?_⟩
      · refine ⟨?_, ?_, ?_, fun t ↦ ?_⟩
        · exact ((ψb.contDiff (n := 1)).comp contDiff_fst).mul
            (((χIn i).contDiff (n := 1)).comp (contDiff_snd.sub contDiff_const))
        · refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc.prod (isCompact_Icc (a := bIn i - (χIn i).rOut)
              (b := bIn i + (χIn i).rOut)) :
              IsCompact (Icc (3 / 2 : ℝ) (5 / 2) ×ˢ
                Icc (bIn i - (χIn i).rOut) (bIn i + (χIn i).rOut))) fun p hp ↦ ?_
          rw [Function.mem_support, Function.uncurry_apply_pair] at hp
          have hp' : ψb p.1 ≠ 0 ∧ (χIn i) (p.2 - bIn i) ≠ 0 :=
            ⟨fun h ↦ hp (by simp [φIn, h]), fun h ↦ hp (by simp [φIn, h])⟩
          have h1 : p.1 ∈ Metric.ball (2 : ℝ) (1 / 2) := by rw [← ψb.support_eq]; exact hp'.1
          have h2 : p.2 - bIn i ∈ Metric.ball (0 : ℝ) (χIn i).rOut := by
            rw [← (χIn i).support_eq]; exact hp'.2
          rw [Metric.mem_ball, Real.dist_eq] at h1 h2
          exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
            ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
        · intro p hp
          refine ⟨?_, trivial⟩
          by_contra hle
          have hev : Function.uncurry (φIn i) =ᶠ[𝓝 p] 0 :=
            (hψb_sub p (not_lt.mp hle)).mono fun q hq ↦ by
              have hq0 : ψb q.1 = 0 := hq
              change ψb q.1 * (χIn i) (q.2 - bIn i) = 0
              rw [hq0, zero_mul]
          exact notMem_tsupport_iff_eventuallyEq.mpr hev hp
        · have hnot : aIn i - bIn i ∉ Metric.ball (0 : ℝ) (χIn i).rOut := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr (hIn i))]
            dsimp only [χIn]; linarith [hIn i]
          have h0 : (χIn i) (aIn i - bIn i) = 0 := by
            by_contra hne; rw [← (χIn i).support_eq] at hnot; exact hnot hne
          simp [φIn, h0]
      · refine ⟨?_, ?_, ?_, fun t ↦ ?_⟩
        · exact ((ψb.contDiff (n := 1)).comp contDiff_fst).mul
            (((χOut j).contDiff (n := 1)).comp (contDiff_snd.sub contDiff_const))
        · refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc.prod (isCompact_Icc (a := aOut j - (χOut j).rOut)
              (b := aOut j + (χOut j).rOut)) :
              IsCompact (Icc (3 / 2 : ℝ) (5 / 2) ×ˢ
                Icc (aOut j - (χOut j).rOut) (aOut j + (χOut j).rOut))) fun p hp ↦ ?_
          rw [Function.mem_support, Function.uncurry_apply_pair] at hp
          have hp' : ψb p.1 ≠ 0 ∧ (χOut j) (p.2 - aOut j) ≠ 0 :=
            ⟨fun h ↦ hp (by simp [φOut, h]), fun h ↦ hp (by simp [φOut, h])⟩
          have h1 : p.1 ∈ Metric.ball (2 : ℝ) (1 / 2) := by rw [← ψb.support_eq]; exact hp'.1
          have h2 : p.2 - aOut j ∈ Metric.ball (0 : ℝ) (χOut j).rOut := by
            rw [← (χOut j).support_eq]; exact hp'.2
          rw [Metric.mem_ball, Real.dist_eq] at h1 h2
          exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
            ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
        · intro p hp
          refine ⟨?_, trivial⟩
          by_contra hle
          have hev : Function.uncurry (φOut j) =ᶠ[𝓝 p] 0 :=
            (hψb_sub p (not_lt.mp hle)).mono fun q hq ↦ by
              have hq0 : ψb q.1 = 0 := hq
              change ψb q.1 * (χOut j) (q.2 - aOut j) = 0
              rw [hq0, zero_mul]
          exact notMem_tsupport_iff_eventuallyEq.mpr hev hp
        · have hnot : bOut j - aOut j ∉ Metric.ball (0 : ℝ) (χOut j).rOut := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr (hOut j))]
            dsimp only [χOut]; linarith [hOut j]
          have h0 : (χOut j) (bOut j - aOut j) = 0 := by
            by_contra hne; rw [← (χOut j).support_eq] at hnot; exact hnot hne
          simp [φOut, h0]
      · simp [φIn, (χIn i).one_of_mem_closedBall (Metric.mem_closedBall_self (χIn i).rIn_pos.le)]
      · simp [φOut, (χOut j).one_of_mem_closedBall (Metric.mem_closedBall_self (χOut j).rIn_pos.le)]
    have h0 := hcons φIn φOut hfam
    obtain ⟨hInF, hOutF, ψ, hψIn, hψOut⟩ := hfam
    have hsum_in :
        ∑ i : Fin n, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aIn i) (bIn i),
          (ρIn i * deriv (fun s ↦ φIn i s x) t + f (ρIn i) * deriv (φIn i t) x) =
        (∑ i : Fin n, f (ρIn i)) * ∫ t in Ioi (0 : ℝ), ψ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_junction_road (hIn i) (hInF i).1 (hInF i).2.1 (hInF i).2.2.1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [hψIn i t, (hInF i).2.2.2 t, sub_zero]
    have hsum_out :
        ∑ j : Fin m, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aOut j) (bOut j),
          (ρOut j * deriv (fun s ↦ φOut j s x) t + f (ρOut j) * deriv (φOut j t) x) =
        -((∑ j : Fin m, f (ρOut j)) * ∫ t in Ioi (0 : ℝ), ψ t) := by
      rw [← neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_junction_road (hOut j) (hOutF j).1 (hOutF j).2.1 (hOutF j).2.2.1]
      have hint_eq : ∫ t in Ioi (0 : ℝ), (φOut j t (bOut j) - φOut j t (aOut j)) =
          -(∫ t in Ioi (0 : ℝ), ψ t) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hψOut j t, (hOutF j).2.2.2 t, zero_sub]
      rw [hint_eq, mul_neg, neg_mul]
    rw [hsum_in, hsum_out] at h0
    by_cases hnm : n = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hnm; simp
    · have hψ_eq' : ∀ t, ψ t = ψb t := fun t ↦ by
        rcases not_and_or.mp hnm with hn0 | hm0
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          rw [← hψIn ⟨0, hn_pos⟩ t]
          simp [φIn, (χIn ⟨0, hn_pos⟩).one_of_mem_closedBall
            (Metric.mem_closedBall_self (χIn ⟨0, hn_pos⟩).rIn_pos.le)]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          rw [← hψOut ⟨0, hm_pos⟩ t]
          simp [φOut, (χOut ⟨0, hm_pos⟩).one_of_mem_closedBall
            (Metric.mem_closedBall_self (χOut ⟨0, hm_pos⟩).rIn_pos.le)]
      have hint_pos : 0 < ∫ t in Ioi (0 : ℝ), ψ t := by
        have hcongr : ∫ t in Ioi (0 : ℝ), ψ t = ∫ t in Ioi (0 : ℝ), ψb t :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hψ_eq' t
        rw [hcongr]
        have hint_ψb : IntegrableOn ψb (Ioi (0 : ℝ)) :=
          (ψb.continuous.integrable_of_hasCompactSupport ψb.hasCompactSupport).integrableOn
        have hsub : Icc (7 / 4 : ℝ) (9 / 4) ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
          have h1 : (7 / 4 : ℝ) ≤ t := ht.1
          change (0 : ℝ) < t; linarith
        have hle : ∫ t in Icc (7 / 4 : ℝ) (9 / 4), ψb t ≤ ∫ t in Ioi (0 : ℝ), ψb t :=
          setIntegral_mono_set hint_ψb (Eventually.of_forall fun _ ↦ ψb.nonneg)
            (Eventually.of_forall hsub)
        have hone : ∫ t in Icc (7 / 4 : ℝ) (9 / 4), ψb t =
            ∫ _ in Icc (7 / 4 : ℝ) (9 / 4), (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ψb.one_of_mem_closedBall ?_
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          have hrIn : ψb.rIn = 1 / 4 := rfl
          rw [hrIn]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hone, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by norm_num)] at hle
        linarith
      have hfac : ((∑ i : Fin n, f (ρIn i)) - ∑ j : Fin m, f (ρOut j)) *
          ∫ t in Ioi (0 : ℝ), ψ t = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hint_pos.ne')
  · intro hkirch φIn φOut hfam
    obtain ⟨hInF, hOutF, ψ, hψIn, hψOut⟩ := hfam
    have hsum_in :
        ∑ i : Fin n, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aIn i) (bIn i),
          (ρIn i * deriv (fun s ↦ φIn i s x) t + f (ρIn i) * deriv (φIn i t) x) =
        (∑ i : Fin n, f (ρIn i)) * ∫ t in Ioi (0 : ℝ), ψ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_junction_road (hIn i) (hInF i).1 (hInF i).2.1 (hInF i).2.2.1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [hψIn i t, (hInF i).2.2.2 t, sub_zero]
    have hsum_out :
        ∑ j : Fin m, ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (aOut j) (bOut j),
          (ρOut j * deriv (fun s ↦ φOut j s x) t + f (ρOut j) * deriv (φOut j t) x) =
        -((∑ j : Fin m, f (ρOut j)) * ∫ t in Ioi (0 : ℝ), ψ t) := by
      rw [← neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_junction_road (hOut j) (hOutF j).1 (hOutF j).2.1 (hOutF j).2.2.1]
      have hint_eq : ∫ t in Ioi (0 : ℝ), (φOut j t (bOut j) - φOut j t (aOut j)) =
          -(∫ t in Ioi (0 : ℝ), ψ t) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hψOut j t, (hOutF j).2.2.2 t, zero_sub]
      rw [hint_eq, mul_neg, neg_mul]
    rw [hsum_in, hsum_out, hkirch]
    ring

/-- Right-hand spatial trace `lim_{x → a⁺} g x = v`. -/
def HasRightTraceAt (g : ℝ → ℝ) (a v : ℝ) : Prop := Tendsto g (𝓝[Ioi a] a) (𝓝 v)

/-- Left-hand spatial trace `lim_{x → b⁻} g x = v`. -/
def HasLeftTraceAt (g : ℝ → ℝ) (b v : ℝ) : Prop := Tendsto g (𝓝[Iio b] b) (𝓝 v)

/-- Definitional unfolding of `HasRightTraceAt`. -/
@[grind =]
theorem hasRightTraceAt_iff {g : ℝ → ℝ} {a v : ℝ} :
    HasRightTraceAt g a v ↔ Tendsto g (𝓝[Ioi a] a) (𝓝 v) := Iff.rfl

/-- Definitional unfolding of `HasLeftTraceAt`. -/
@[grind =]
theorem hasLeftTraceAt_iff {g : ℝ → ℝ} {b v : ℝ} :
    HasLeftTraceAt g b v ↔ Tendsto g (𝓝[Iio b] b) (𝓝 v) := Iff.rfl

/-- Constant functions have their constant value as right trace. -/
theorem hasRightTraceAt_const (a c : ℝ) : HasRightTraceAt (fun _ ↦ c) a c := tendsto_const_nhds

/-- Constant functions have their constant value as left trace. -/
theorem hasLeftTraceAt_const (b c : ℝ) : HasLeftTraceAt (fun _ ↦ c) b c := tendsto_const_nhds

/-- Bardos–le Roux–Nédélec boundary entropy condition at a left external endpoint `x = a_i`. -/
def SatisfiesBLNLeft (f : ℝ → ℝ) (ρTrace ρBdry : ℝ) : Prop :=
  ∀ k ∈ uIcc ρTrace ρBdry, (ρTrace - ρBdry) * (f ρTrace - f k) ≤ 0

/-- Bardos–le Roux–Nédélec boundary entropy condition at a right external endpoint `x = b_i`. -/
def SatisfiesBLNRight (f : ℝ → ℝ) (ρTrace ρBdry : ℝ) : Prop :=
  ∀ k ∈ uIcc ρTrace ρBdry, 0 ≤ (ρTrace - ρBdry) * (f ρTrace - f k)

/-- Definitional unfolding of `SatisfiesBLNLeft`. -/
@[grind =]
theorem satisfiesBLNLeft_iff {f : ℝ → ℝ} {ρTrace ρBdry : ℝ} :
    SatisfiesBLNLeft f ρTrace ρBdry ↔
      ∀ k ∈ uIcc ρTrace ρBdry, (ρTrace - ρBdry) * (f ρTrace - f k) ≤ 0 := Iff.rfl

/-- Definitional unfolding of `SatisfiesBLNRight`. -/
@[grind =]
theorem satisfiesBLNRight_iff {f : ℝ → ℝ} {ρTrace ρBdry : ℝ} :
    SatisfiesBLNRight f ρTrace ρBdry ↔
      ∀ k ∈ uIcc ρTrace ρBdry, 0 ≤ (ρTrace - ρBdry) * (f ρTrace - f k) := Iff.rfl

/-- Reflexivity of `SatisfiesBLNLeft`. -/
@[simp]
theorem satisfiesBLNLeft_refl (f : ℝ → ℝ) (c : ℝ) : SatisfiesBLNLeft f c c := by
  intro _ _; simp

/-- Reflexivity of `SatisfiesBLNRight`. -/
@[simp]
theorem satisfiesBLNRight_refl (f : ℝ → ℝ) (c : ℝ) : SatisfiesBLNRight f c c := by
  intro _ _; simp

/-- Global $C([0, \infty); L^1)$ weak entropic Coclite–Garavello–Piccoli network solution on `G`.
In addition to boundedness in `[0, ρmax]`, spacetime measurability, spatial integrability and `BV`
flux regularity, interior weak conservation, interior Kružkov entropy, BLN external boundary
conditions, and CGP junction Riemann balance for a.e. `t > 0`, a solution attains its initial datum
`ρ₀` a.e. at `t = 0` and is continuous in $L^1([a_i, b_i])$ at every `t₀ ≥ 0`. -/
def IsWeakEntropicNetworkSolution {nRoads nJunc : ℕ} (G : RoadNetwork nRoads nJunc)
    (ρmax : ℝ) (f : ℝ → ℝ)
    (A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ)
    (ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ)
    (ρ : Fin nRoads → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc (G.a i) (G.b i), ρ i t x ∈ Icc 0 ρmax) ∧
    (∀ i, AEStronglyMeasurable (Function.uncurry (ρ i))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (G.a i) (G.b i)))) ∧
    (∀ i, ∀ t ≥ (0 : ℝ), IntegrableOn (ρ i t) (Icc (G.a i) (G.b i))) ∧
    (∀ i, ∀ t ≥ (0 : ℝ), BoundedVariationOn (fun x ↦ f (ρ i t x)) (Icc (G.a i) (G.b i))) ∧
    (∀ i, ∀ᵐ x ∂(volume.restrict (Icc (G.a i) (G.b i))), ρ i 0 x = ρ₀ i x) ∧
    (∀ i, ∀ t₀ ≥ (0 : ℝ), Tendsto (fun t ↦ ∫ x in Icc (G.a i) (G.b i), |ρ i t x - ρ i t₀ x|)
      (𝓝[Ici (0 : ℝ)] t₀) (𝓝 0)) ∧
    (∀ i, SatisfiesRoadConservationWeakOn f (G.a i) (G.b i) (ρ i)) ∧
    (∀ i, SatisfiesRoadKruzkovEntropyOn f (G.a i) (G.b i) (ρ i)) ∧
    ∃ ρL ρR : Fin nRoads → ℝ → ℝ,
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        (∀ i, HasRightTraceAt (ρ i t) (G.a i) (ρL i t) ∧
          HasLeftTraceAt (ρ i t) (G.b i) (ρR i t)) ∧
        (∀ i, G.srcJunc i = none → SatisfiesBLNLeft f (ρL i t) (ρLeftBdry i t)) ∧
        (∀ i, G.dstJunc i = none → SatisfiesBLNRight f (ρR i t) (ρRightBdry i t)) ∧
        (∀ J : Fin nJunc,
          (fun k ↦ f (ρR (G.inRoad J k) t)) =
            cgpJunctionFlux (A J)
              (fun k ↦ incomingFluxCap f ρmax (ρR (G.inRoad J k) t))
              (fun l ↦ outgoingFluxCap f ρmax (ρL (G.outRoad J l) t)) ∧
          (fun l ↦ f (ρL (G.outRoad J l) t)) =
            (A J).mulVec (fun k ↦ f (ρR (G.inRoad J k) t)))

/-- Definitional characterization of `IsWeakEntropicNetworkSolution`. -/
@[grind =]
theorem isWeakEntropicNetworkSolution_iff {nRoads nJunc : ℕ} {G : RoadNetwork nRoads nJunc}
    {ρmax : ℝ} {f : ℝ → ℝ}
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    {ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ}
    {ρ : Fin nRoads → ℝ → ℝ → ℝ} :
    IsWeakEntropicNetworkSolution G ρmax f A ρ₀ ρLeftBdry ρRightBdry ρ ↔
      (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc (G.a i) (G.b i), ρ i t x ∈ Icc 0 ρmax) ∧
        (∀ i, AEStronglyMeasurable (Function.uncurry (ρ i))
          (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (G.a i) (G.b i)))) ∧
        (∀ i, ∀ t ≥ (0 : ℝ), IntegrableOn (ρ i t) (Icc (G.a i) (G.b i))) ∧
        (∀ i, ∀ t ≥ (0 : ℝ), BoundedVariationOn (fun x ↦ f (ρ i t x)) (Icc (G.a i) (G.b i))) ∧
        (∀ i, ∀ᵐ x ∂(volume.restrict (Icc (G.a i) (G.b i))), ρ i 0 x = ρ₀ i x) ∧
        (∀ i, ∀ t₀ ≥ (0 : ℝ), Tendsto (fun t ↦ ∫ x in Icc (G.a i) (G.b i), |ρ i t x - ρ i t₀ x|)
          (𝓝[Ici (0 : ℝ)] t₀) (𝓝 0)) ∧
        (∀ i, SatisfiesRoadConservationWeakOn f (G.a i) (G.b i) (ρ i)) ∧
        (∀ i, SatisfiesRoadKruzkovEntropyOn f (G.a i) (G.b i) (ρ i)) ∧
        ∃ ρL ρR : Fin nRoads → ℝ → ℝ,
          ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
            (∀ i, HasRightTraceAt (ρ i t) (G.a i) (ρL i t) ∧
              HasLeftTraceAt (ρ i t) (G.b i) (ρR i t)) ∧
            (∀ i, G.srcJunc i = none → SatisfiesBLNLeft f (ρL i t) (ρLeftBdry i t)) ∧
            (∀ i, G.dstJunc i = none → SatisfiesBLNRight f (ρR i t) (ρRightBdry i t)) ∧
            (∀ J : Fin nJunc,
              (fun k ↦ f (ρR (G.inRoad J k) t)) =
                cgpJunctionFlux (A J)
                  (fun k ↦ incomingFluxCap f ρmax (ρR (G.inRoad J k) t))
                  (fun l ↦ outgoingFluxCap f ρmax (ρL (G.outRoad J l) t)) ∧
              (fun l ↦ f (ρL (G.outRoad J l) t)) =
                (A J).mulVec (fun k ↦ f (ρR (G.inRoad J k) t))) :=
  Iff.rfl

/-- Every weak entropic network solution converges in $L^1([a_i, b_i])$ to its initial datum `ρ₀`
as `t → 0⁺`. -/
theorem IsWeakEntropicNetworkSolution.tendsto_init {nRoads nJunc : ℕ}
    {G : RoadNetwork nRoads nJunc} {ρmax : ℝ} {f : ℝ → ℝ}
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    {ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ} {ρ : Fin nRoads → ℝ → ℝ → ℝ}
    (hsol : IsWeakEntropicNetworkSolution G ρmax f A ρ₀ ρLeftBdry ρRightBdry ρ)
    (i : Fin nRoads) :
    Tendsto (fun t ↦ ∫ x in Icc (G.a i) (G.b i), |ρ i t x - ρ₀ i x|)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  obtain ⟨_, _, _, _, hinit, hcont, _⟩ := hsol
  have h0 : Tendsto (fun t ↦ ∫ x in Icc (G.a i) (G.b i), |ρ i t x - ρ i 0 x|)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) :=
    (hcont i 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine h0.congr fun t ↦ integral_congr_ae ?_
  filter_upwards [hinit i] with x hx
  rw [hx]

/-- Every weak entropic network solution satisfies Kirchhoff flux balance at every junction for
`a.e.` `t > 0`. -/
theorem IsWeakEntropicNetworkSolution.kirchhoff_ae {nRoads nJunc : ℕ}
    {G : RoadNetwork nRoads nJunc} {ρmax : ℝ} {f : ℝ → ℝ}
    {A : ∀ J : Fin nJunc, Matrix (Fin (G.outDeg J)) (Fin (G.inDeg J)) ℝ}
    {ρ₀ ρLeftBdry ρRightBdry : Fin nRoads → ℝ → ℝ} {ρ : Fin nRoads → ℝ → ℝ → ℝ}
    (hA : ∀ J, IsCGPDistributionMatrix (A J))
    (hsol : IsWeakEntropicNetworkSolution G ρmax f A ρ₀ ρLeftBdry ρRightBdry ρ) :
    ∃ ρL ρR : Fin nRoads → ℝ → ℝ,
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        (∀ i, HasRightTraceAt (ρ i t) (G.a i) (ρL i t) ∧
          HasLeftTraceAt (ρ i t) (G.b i) (ρR i t)) ∧
        ∀ J : Fin nJunc,
          ∑ k : Fin (G.inDeg J), f (ρR (G.inRoad J k) t) =
            ∑ l : Fin (G.outDeg J), f (ρL (G.outRoad J l) t) := by
  obtain ⟨_, _, _, _, _, _, _, _, ρL, ρR, htr⟩ := hsol
  refine ⟨ρL, ρR, htr.mono fun t ht ↦ ⟨ht.1, fun J ↦ ?_⟩⟩
  have heq := (ht.2.2.2 J).2
  have hsum : ∑ l : Fin (G.outDeg J), f (ρL (G.outRoad J l) t) =
      ∑ l : Fin (G.outDeg J), ((A J).mulVec (fun k ↦ f (ρR (G.inRoad J k) t))) l :=
    Finset.sum_congr rfl fun l _ ↦ congrFun heq l
  rw [hsum, (hA J).mulVec_sum_eq]

end TrafficNetwork
