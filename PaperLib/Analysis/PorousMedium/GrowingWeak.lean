/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.GrowingCauchy
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Classical, Weak, and BCP Solution Predicates and Bridges (under standard Lean axioms)

Standard Lean axioms classical pressure, distributional weak density, and Bénilan–Crandall–Pierre
(BCP)
strong-weak Cauchy solution predicates for the porous medium equation `u_t = Δ(u^m)` (`m > 1`),
together with integration-by-parts classical-to-weak bridges, quadratic-growth BCP bridges,
base-case solutions, and sharpness counterexamples.

## Main declarations

- Solution and distributional predicates: `PorousMedium.IsClassicalPressureSolOn`,
  `PorousMedium.IsWeakDensitySolOn`, `PorousMedium.IsBCPSolutionOn`,
  `PorousMedium.IsDistributionalLaplacianLowerBound`, plus `.mono` and `.timeShift` invariance.
- Bridges (under standard Lean axioms) from classical `C²` / smooth positive solutions to
  distributional / BCP forms:
  `PorousMedium.isDistributionalLaplacianLowerBound_of_laplacian_rpow_ge`,
  `PorousMedium.isWeakDensitySolOn_of_pointwise_pde`,
  `PorousMedium.IsClassicalPressureSolOn.isWeakDensitySolOn`,
  `PorousMedium.IsClassicalPressureSolOn.isBCPSolutionOn_of_quadratic_growth`.
- Base-case (under standard Lean axioms) equilibrium solutions:
  `PorousMedium.isBCPSolutionOn_const`, `PorousMedium.isBCPSolutionOn_zero`.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Real Set
open TauCeti.PDE (hessianMatrix hessianMatrix_def hessianMatrix_apply hessianMatrix_const
  hessianMatrix_add hessianMatrix_smul hessianMatrix_neg hessianMatrix_isSymm
  sum_diag_hessianMatrix_eq_laplacian trace_hessianMatrix_eq_laplacian)
open scoped ContDiff Distributions ENNReal Matrix NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Classical, Weak, BCP, and Distributional Solution Predicates -/

section SolutionPredicates

/-- Classical smooth positive solution of the porous-medium pressure PDE
`v_t = v Δ v + (1 / (m - 1)) |∇ v|²` on `ℝ^d × [0, T)` (with PDE satisfied on `ℝ^d × (0, T)`). -/
def IsClassicalPressureSolOn (d : ℕ) (m T : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
    (∀ x, ∀ t ∈ Set.Ico 0 T, 0 < v x t) ∧
    (∀ x, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s ↦ v x s) t =
        v x t * Δ (fun y ↦ v y t) x + (1 / (m - 1)) * gradNormSq (fun y ↦ v y t) x)

theorem isClassicalPressureSolOn_def (d : ℕ) (m T : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalPressureSolOn d m T v =
      (ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ x, ∀ t ∈ Set.Ico 0 T, 0 < v x t) ∧
        (∀ x, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ v x s) t =
            v x t * Δ (fun y ↦ v y t) x + (1 / (m - 1)) * gradNormSq (fun y ↦ v y t) x)) := rfl

@[simp, grind =]
theorem isClassicalPressureSolOn_iff {d : ℕ} {m T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalPressureSolOn d m T v ↔
      ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ x, ∀ t ∈ Set.Ico 0 T, 0 < v x t) ∧
        (∀ x, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ v x s) t =
            v x t * Δ (fun y ↦ v y t) x + (1 / (m - 1)) * gradNormSq (fun y ↦ v y t) x) :=
  Iff.rfl

/-- Restriction of a classical pressure solution to a subhorizon `T' ≤ T`. -/
theorem IsClassicalPressureSolOn.mono {d : ℕ} {m T T' : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsClassicalPressureSolOn d m T v) (hT : T' ≤ T) :
    IsClassicalPressureSolOn d m T' v :=
  ⟨hv.1.mono (Set.prod_mono Subset.rfl fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩),
    fun x t ht ↦ hv.2.1 x t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩,
    fun x t ht ↦ hv.2.2 x t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩⟩

/-- Time-shift invariance of classical pressure solutions on `[0, T - s)`. -/
theorem IsClassicalPressureSolOn.timeShift {d : ℕ} {m T s : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hs : s ∈ Set.Ico 0 T) (hv : IsClassicalPressureSolOn d m T v) :
    IsClassicalPressureSolOn d m (T - s) (fun x t ↦ v x (s + t)) := by
  have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, s + p.2))
      (Set.univ ×ˢ Set.Ico 0 (T - s)) (Set.univ ×ˢ Set.Ico 0 T) := fun p hp ↦
    ⟨Set.mem_univ p.1, by linarith [hs.1, hp.2.1], by linarith [hp.2.2]⟩
  have hmap_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, s + p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  refine ⟨hv.1.comp hmap_cd.contDiffOn hmaps,
    fun x t ht ↦ hv.2.1 x (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩,
    fun x t ht ↦ ?_⟩
  have hcomp : deriv (fun u ↦ v x (s + u)) t = deriv (fun u ↦ v x u) (s + t) := by
    simpa [Function.comp_def] using deriv_comp_const_add (f := fun u ↦ v x u) s t
  rw [hcomp]
  exact hv.2.2 x (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩

/-- Distributional weak solution of the porous medium density equation `u_t = Δ(u^m)` on
`ℝ^d × (0, T)` with local integrability of `u` and `u^m` against `C_c^∞(ℝ^d × (0, T))` test
functions. -/
def IsWeakDensitySolOn (d : ℕ) (m T : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
    LocallyIntegrableOn (fun p ↦ (u p.1 p.2) ^ m) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Set.Ioo 0 T →
        ∫ p in Set.univ ×ˢ Set.Ioo 0 T, u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 =
          -∫ p in Set.univ ×ˢ Set.Ioo 0 T, (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1

theorem isWeakDensitySolOn_def (d : ℕ) (m T : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsWeakDensitySolOn d m T u =
      (LocallyIntegrableOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
        LocallyIntegrableOn (fun p ↦ (u p.1 p.2) ^ m) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
          ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Set.Ioo 0 T →
            ∫ p in Set.univ ×ˢ Set.Ioo 0 T, u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 =
              -∫ p in Set.univ ×ˢ Set.Ioo 0 T,
                (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1) := rfl

@[simp, grind =]
theorem isWeakDensitySolOn_iff {d : ℕ} {m T : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsWeakDensitySolOn d m T u ↔
      LocallyIntegrableOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
        LocallyIntegrableOn (fun p ↦ (u p.1 p.2) ^ m) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
          ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Set.Ioo 0 T →
            ∫ p in Set.univ ×ˢ Set.Ioo 0 T, u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 =
              -∫ p in Set.univ ×ˢ Set.Ioo 0 T,
                (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1 := Iff.rfl

/-- Restriction of a distributional weak density solution to `T' ≤ T`. -/
theorem IsWeakDensitySolOn.mono {d : ℕ} {m T T' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : IsWeakDensitySolOn d m T u) (hT : T' ≤ T) :
    IsWeakDensitySolOn d m T' u := by
  by_cases hT' : 0 < T'
  · have hsub :
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T' ⊆
          Set.univ ×ˢ Set.Ioo 0 T :=
      Set.prod_mono Subset.rfl fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩
    refine ⟨hu.1.mono_set hsub, hu.2.1.mono_set hsub, fun φ hφ_cd hφ_supp hφ_tsupp ↦ ?_⟩
    have hzero₁ : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        p ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T' →
        u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 = 0 := fun p hp ↦ by
      have hpK : p ∉ tsupport (Function.uncurry φ) := fun hmem ↦ hp (hφ_tsupp hmem)
      have hev : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hpK).comp_tendsto
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun s ↦ (p.1, s)) p.2)
      simp [hev.deriv_eq]
    have hzero₂ : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        p ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T' →
        (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1 = 0 := fun p hp ↦ by
      have hpK : p ∉ tsupport (Function.uncurry φ) := fun hmem ↦ hp (hφ_tsupp hmem)
      have hev : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hpK).comp_tendsto
          (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun y ↦ (y, p.2)) p.1)
      have hlap0 : Δ (fun y ↦ φ y p.2) p.1 = 0 := by
        rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_congr_of_eventuallyEq hev]
        change ∑ i, hessianMatrix (fun _ ↦ (0 : ℝ)) p.1 i i = 0; simp
      simp [hlap0]
    have h1 : ∫ p in Set.univ ×ˢ Set.Ioo 0 T', u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 =
        ∫ p in Set.univ ×ˢ Set.Ioo 0 T, u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero₁,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
          hzero₁ p (fun hm ↦ hp (hsub hm))]
    have h2 : ∫ p in Set.univ ×ˢ Set.Ioo 0 T', (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1 =
        ∫ p in Set.univ ×ˢ Set.Ioo 0 T, (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero₂,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
          hzero₂ p (fun hm ↦ hp (hsub hm))]
    rw [h1, h2]
    exact hu.2.2 φ hφ_cd hφ_supp (hφ_tsupp.trans hsub)
  · have hempty : Set.Ioo (0 : ℝ) T' = ∅ := Set.Ioo_eq_empty_of_le (not_lt.mp hT')
    refine ⟨?_, ?_, fun φ _ _ _ ↦ ?_⟩ <;> simp [hempty, LocallyIntegrableOn]

/-- **Bénilan–Crandall–Pierre strong-weak Cauchy solution** on `[0, T)` (`0 < T`):
a nonnegative spatio-temporal function `u : ℝ^d × ℝ → ℝ` with locally integrable spatial slices
such that:
1. `u ∈ C([0, T); L¹_loc(ℝ^d))` (continuity in `L¹(B_R)` at every `t₀ ∈ [0, T)` and `R > 0`);
2. `u ∈ L^∞_loc([0, T); X)` (on each `[0, τ] ⊂ [0, T)` some BCP seminorm `‖u(t)‖_r` is uniformly
   finite);
3. `u ∈ L^∞_loc(ℝ^d × (0, T))` (locally bounded away from `t = 0`, matching the BCP/Pierre
   uniqueness class);
4. `u_t = Δ(u^m)` in `𝒟'(ℝ^d × (0, T))` (`IsWeakDensitySolOn d m T u`); and
5. `u(·, 0) = u₀` almost everywhere on `ℝ^d` (hence `u(·, t) → u₀` in `L¹_loc(ℝ^d)` as `t → 0⁺`).
-/
def IsBCPSolutionOn (d : ℕ) (m T : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
    (∀ t ∈ Set.Ico 0 T, LocallyIntegrable (fun x ↦ u x t) volume) ∧
    (∀ R > 0, ∀ t₀ ∈ Set.Ico 0 T,
      Tendsto (fun t ↦ ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀|)
        (𝓝[Set.Ico 0 T] t₀) (𝓝 0)) ∧
    (∀ τ ∈ Set.Ico 0 T, ∃ r ≥ 1, ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ t ∈ Set.Icc 0 τ, bcpNorm d m r (fun x ↦ u x t) ≤ M) ∧
    (∀ R > 0, ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
      ∃ M ≥ 0, ∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc t₁ t₂, u x t ≤ M) ∧
    IsWeakDensitySolOn d m T u ∧
    (fun x ↦ u x 0) =ᵐ[volume] u₀

theorem isBCPSolutionOn_def (d : ℕ) (m T : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBCPSolutionOn d m T u u₀ =
      ((∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
        (∀ t ∈ Set.Ico 0 T, LocallyIntegrable (fun x ↦ u x t) volume) ∧
        (∀ R > 0, ∀ t₀ ∈ Set.Ico 0 T,
          Tendsto (fun t ↦ ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀|)
            (𝓝[Set.Ico 0 T] t₀) (𝓝 0)) ∧
        (∀ τ ∈ Set.Ico 0 T, ∃ r ≥ 1, ∃ M : ℝ≥0∞, M < ⊤ ∧
          ∀ t ∈ Set.Icc 0 τ, bcpNorm d m r (fun x ↦ u x t) ≤ M) ∧
        (∀ R > 0, ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
          ∃ M ≥ 0, ∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc t₁ t₂, u x t ≤ M) ∧
        IsWeakDensitySolOn d m T u ∧
        (fun x ↦ u x 0) =ᵐ[volume] u₀) := rfl

@[simp, grind =]
theorem isBCPSolutionOn_iff {d : ℕ} {m T : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBCPSolutionOn d m T u u₀ ↔
      (∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
        (∀ t ∈ Set.Ico 0 T, LocallyIntegrable (fun x ↦ u x t) volume) ∧
        (∀ R > 0, ∀ t₀ ∈ Set.Ico 0 T,
          Tendsto (fun t ↦ ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀|)
            (𝓝[Set.Ico 0 T] t₀) (𝓝 0)) ∧
        (∀ τ ∈ Set.Ico 0 T, ∃ r ≥ 1, ∃ M : ℝ≥0∞, M < ⊤ ∧
          ∀ t ∈ Set.Icc 0 τ, bcpNorm d m r (fun x ↦ u x t) ≤ M) ∧
        (∀ R > 0, ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
          ∃ M ≥ 0, ∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc t₁ t₂, u x t ≤ M) ∧
        IsWeakDensitySolOn d m T u ∧
        (fun x ↦ u x 0) =ᵐ[volume] u₀ := Iff.rfl

/-- Restriction of a BCP solution from `[0, T)` to `[0, T')` (`T' ≤ T`). -/
theorem IsBCPSolutionOn.mono {d : ℕ} {m T T' : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsBCPSolutionOn d m T u u₀) (hT : T' ≤ T) :
    IsBCPSolutionOn d m T' u u₀ := by
  obtain ⟨hnonneg, hloc, hcont, hbcp, hlinf, hweak, hinit⟩ := hu
  refine ⟨fun x t ht ↦ hnonneg x t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩,
    fun t ht ↦ hloc t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩,
    fun R hR t₀ ht₀ ↦ (hcont R hR t₀ ⟨ht₀.1, lt_of_lt_of_le ht₀.2 hT⟩).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩),
    fun τ hτ ↦ hbcp τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hT⟩,
    fun R hR t₁ t₂ ht₁ ht₁₂ ht₂ ↦ hlinf R hR t₁ t₂ ht₁ ht₁₂ (lt_of_lt_of_le ht₂ hT),
    hweak.mono hT, hinit⟩

/-- Time-shift invariance of distributional weak density solutions: if `u` solves `u_t = Δ(u^m)`
on `ℝ^d × (0, T)` and `s ∈ [0, T)`, then `(x, t) ↦ u x (s + t)` solves `u_t = Δ(u^m)` on
`ℝ^d × (0, T - s)`. -/
theorem IsWeakDensitySolOn.timeShift {d : ℕ} {m T s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hs : s ∈ Set.Ico 0 T) (hu : IsWeakDensitySolOn d m T u) :
    IsWeakDensitySolOn d m (T - s) (fun x t ↦ u x (s + t)) := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin d) × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.addLeft s)
  have he_apply : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, e p = (p.1, s + p.2) := fun _ ↦ rfl
  have he_mp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_left volume s)
  have he_cont : Continuous e := continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmaps : Set.MapsTo e
      ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) (T - s))
      ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T) := by
    intro p hp
    rw [he_apply]
    exact ⟨trivial, by linarith [hs.1, hp.2.1], by linarith [hp.2.2]⟩
  have hloc_shift : ∀ {F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ},
      LocallyIntegrableOn F (Set.univ ×ˢ Set.Ioo 0 T) volume →
      LocallyIntegrableOn (fun p ↦ F (e p)) (Set.univ ×ˢ Set.Ioo 0 (T - s)) volume := by
    intro F hF
    rw [locallyIntegrableOn_iff (isOpen_univ.prod isOpen_Ioo).isLocallyClosed] at hF
    rw [locallyIntegrableOn_iff (isOpen_univ.prod isOpen_Ioo).isLocallyClosed]
    intro K hK_sub hK_comp
    have heK_sub : e '' K ⊆ Set.univ ×ˢ Set.Ioo 0 T := Set.image_subset_iff.mpr (hK_sub.trans hmaps)
    have heK_comp : IsCompact (e '' K) := hK_comp.image he_cont
    have hint_img : IntegrableOn F (e '' K) volume := hF (e '' K) heK_sub heK_comp
    have hpre : e ⁻¹' (e '' K) = K := Set.preimage_image_eq K e.injective
    have hm_img : MeasurableSet (e '' K) := heK_comp.isClosed.measurableSet
    have hpull :=
      (he_mp.restrict_preimage hm_img).integrable_comp_emb e.measurableEmbedding (g := F)
    rw [hpre] at hpull
    exact hpull.mpr hint_img
  refine ⟨hloc_shift hu.1, hloc_shift hu.2.1, fun φ hφ_cd hφ_supp hφ_tsupp ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ φ x (t - s)
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    hφ_cd.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have htsupp_eq : tsupport (Function.uncurry ψ) = e '' tsupport (Function.uncurry φ) := by
    let hhomeo : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin d) × ℝ) :=
      { toFun := e
        invFun := fun q ↦ (q.1, q.2 - s)
        left_inv := fun q ↦ by ext <;> simp [he_apply]
        right_inv := fun q ↦ by ext <;> simp [he_apply]
        continuous_toFun := he_cont
        continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
    have hsupp_img : Function.support (Function.uncurry ψ) =
        hhomeo '' Function.support (Function.uncurry φ) := by
      ext q
      constructor
      · intro hne
        refine ⟨(q.1, q.2 - s), ?_, by change e (q.1, q.2 - s) = q; ext <;> simp [he_apply]⟩
        simpa [Function.mem_support, Function.uncurry, ψ] using hne
      · rintro ⟨p, hp, rfl⟩
        change Function.uncurry ψ (e p) ≠ 0
        rw [he_apply]
        simpa [Function.mem_support, Function.uncurry, ψ] using hp
    change closure (Function.support (Function.uncurry ψ)) = _
    rw [hsupp_img, ← hhomeo.image_closure]
    rfl
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := by
    rw [hasCompactSupport_def]
    change IsCompact (tsupport (Function.uncurry ψ))
    rw [htsupp_eq]
    exact hφ_supp.image he_cont
  have hψ_tsupp : tsupport (Function.uncurry ψ) ⊆ Set.univ ×ˢ Set.Ioo 0 T := by
    rw [htsupp_eq]
    exact Set.image_subset_iff.mpr (hφ_tsupp.trans hmaps)
  have heq := hu.2.2 ψ hψ_cd hψ_supp hψ_tsupp
  have hzero_lhs_φ : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      p ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) (T - s) →
      u p.1 (s + p.2) * deriv (fun r ↦ φ p.1 r) p.2 = 0 := fun p hp ↦ by
    have hpK : p ∉ tsupport (Function.uncurry φ) := fun hm ↦ hp (hφ_tsupp hm)
    have hev : (fun r ↦ φ p.1 r) =ᶠ[𝓝 p.2] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hpK).comp_tendsto
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun r ↦ (p.1, r)) p.2)
    simp [hev.deriv_eq]
  have hzero_lhs_ψ : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      q ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T →
      u q.1 q.2 * deriv (fun r ↦ ψ q.1 r) q.2 = 0 := fun q hq ↦ by
    have hqK : q ∉ tsupport (Function.uncurry ψ) := fun hm ↦ hq (hψ_tsupp hm)
    have hev : (fun r ↦ ψ q.1 r) =ᶠ[𝓝 q.2] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hqK).comp_tendsto
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun r ↦ (q.1, r)) q.2)
    simp [hev.deriv_eq]
  have hzero_rhs_φ : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      p ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) (T - s) →
      (u p.1 (s + p.2)) ^ m * Δ (fun y ↦ φ y p.2) p.1 = 0 := fun p hp ↦ by
    have hpK : p ∉ tsupport (Function.uncurry φ) := fun hm ↦ hp (hφ_tsupp hm)
    have hev : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hpK).comp_tendsto
        (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun y ↦ (y, p.2)) p.1)
    have hlap0 : Δ (fun y ↦ φ y p.2) p.1 = 0 := by
      rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_congr_of_eventuallyEq hev]
      change ∑ i, hessianMatrix (fun _ ↦ (0 : ℝ)) p.1 i i = 0; simp
    simp [hlap0]
  have hzero_rhs_ψ : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      q ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T →
      (u q.1 q.2) ^ m * Δ (fun y ↦ ψ y q.2) q.1 = 0 := fun q hq ↦ by
    have hqK : q ∉ tsupport (Function.uncurry ψ) := fun hm ↦ hq (hψ_tsupp hm)
    have hev : (fun y ↦ ψ y q.2) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hqK).comp_tendsto
        (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun y ↦ (y, q.2)) q.1)
    have hlap0 : Δ (fun y ↦ ψ y q.2) q.1 = 0 := by
      rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_congr_of_eventuallyEq hev]
      change ∑ i, hessianMatrix (fun _ ↦ (0 : ℝ)) q.1 i i = 0; simp
    simp [hlap0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_lhs_φ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_rhs_φ]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_lhs_ψ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_rhs_ψ] at heq
  have hlhs_change : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      u p.1 (s + p.2) * deriv (fun r ↦ φ p.1 r) p.2) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, u q.1 q.2 * deriv (fun r ↦ ψ q.1 r) q.2 := by
    rw [← he_mp.integral_comp e.measurableEmbedding
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ u q.1 q.2 * deriv (fun r ↦ ψ q.1 r) q.2)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hderiv : deriv (fun r ↦ ψ p.1 r) (s + p.2) = deriv (fun r ↦ φ p.1 r) p.2 := by
      have hd : deriv (fun r ↦ φ p.1 (r + (-s))) (s + p.2) = deriv (fun r ↦ φ p.1 r) p.2 := by
        simpa [add_assoc] using deriv_comp_add_const (f := fun r ↦ φ p.1 r) (-s) (s + p.2)
      simpa [ψ, sub_eq_add_neg] using hd
    simp [he_apply, hderiv]
  have hrhs_change : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (u p.1 (s + p.2)) ^ m * Δ (fun y ↦ φ y p.2) p.1) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, (u q.1 q.2) ^ m * Δ (fun y ↦ ψ y q.2) q.1 := by
    rw [← he_mp.integral_comp e.measurableEmbedding
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (u q.1 q.2) ^ m * Δ (fun y ↦ ψ y q.2) q.1)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp [he_apply, ψ]
  rw [hlhs_change, hrhs_change, heq]

/-- Time-shift invariance of BCP solutions: if `u` is a BCP solution on `[0, T)` and `s ∈ [0, T)`,
then `(x, t) ↦ u x (s + t)` is a BCP solution on `[0, T - s)` starting at `u · s`. -/
theorem IsBCPSolutionOn.timeShift {d : ℕ} {m T s : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : s ∈ Set.Ico 0 T) (hu : IsBCPSolutionOn d m T u u₀) :
    IsBCPSolutionOn d m (T - s) (fun x t ↦ u x (s + t)) (fun x ↦ u x s) := by
  obtain ⟨hnonneg, hloc, hcont, hbcp, hlinf, hweak, _⟩ := hu
  refine ⟨fun x t ht ↦ hnonneg x (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩,
    fun t ht ↦ hloc (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩,
    fun R hR t₀ ht₀ ↦ ?_,
    fun τ hτ ↦ ?_,
    fun R hR t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_,
    hweak.timeShift hs, Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)⟩
  · have hs_t₀ : s + t₀ ∈ Set.Ico 0 T := ⟨by linarith [hs.1, ht₀.1], by linarith [ht₀.2]⟩
    have hcont_add : Continuous (fun t : ℝ ↦ s + t) := continuous_const.add continuous_id
    have hmem_add : ∀ᶠ t in 𝓝[Set.Ico 0 (T - s)] t₀, s + t ∈ Set.Ico 0 T :=
      Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦
        ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
    have hmap : Tendsto (fun t ↦ s + t) (𝓝[Set.Ico 0 (T - s)] t₀) (𝓝[Set.Ico 0 T] (s + t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont_add.continuousWithinAt.tendsto) hmem_add
    exact (hcont R hR (s + t₀) hs_t₀).comp hmap
  · obtain ⟨r, hr, M, hM, hb⟩ := hbcp (s + τ) ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩
    exact ⟨r, hr, M, hM, fun t ht ↦ hb (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩⟩
  · obtain ⟨M, hM0, hb⟩ := hlinf R hR (s + t₁) (s + t₂)
      (by linarith [hs.1, ht₁]) (by linarith) (by linarith [ht₂])
    exact ⟨M, hM0, fun x hx t ht ↦ hb x hx (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- Distributional Laplacian lower bound `Δ(u^(m - 1)) ≥ -C` in `𝒟'(ℝ^d)` with
`u^(m - 1) ∈ L¹_loc(ℝ^d)`: `∫ u^(m - 1) Δ φ ≥ -∫ C φ` for all nonnegative `φ ∈ C_c^∞(ℝ^d)`. -/
def IsDistributionalLaplacianLowerBound (d : ℕ) (m C : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrable (fun x ↦ (u x) ^ (m - 1)) volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        -∫ x, C * φ x ≤ ∫ x, (u x) ^ (m - 1) * Δ φ x

theorem isDistributionalLaplacianLowerBound_def (d : ℕ) (m C : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDistributionalLaplacianLowerBound d m C u =
      (LocallyIntegrable (fun x ↦ (u x) ^ (m - 1)) volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            -∫ x, C * φ x ≤ ∫ x, (u x) ^ (m - 1) * Δ φ x) := rfl

@[simp, grind =]
theorem isDistributionalLaplacianLowerBound_iff {d : ℕ} {m C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDistributionalLaplacianLowerBound d m C u ↔
      LocallyIntegrable (fun x ↦ (u x) ^ (m - 1)) volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            -∫ x, C * φ x ≤ ∫ x, (u x) ^ (m - 1) * Δ φ x := Iff.rfl

end SolutionPredicates

/-! ### 2. Integration-by-Parts Bridges (under standard Lean axioms)-/

section ClassicalBridges

/-- Any `u` for which `x ↦ (u x) ^ (m - 1)` is `C²` on `ℝ^d` with classical pointwise lower bound
`-C ≤ Δ (u ^ (m - 1))` satisfies `IsDistributionalLaplacianLowerBound d m C u`. -/
theorem isDistributionalLaplacianLowerBound_of_laplacian_rpow_ge {d : ℕ} {m C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ 2 (fun x ↦ (u x) ^ (m - 1)))
    (hlb : ∀ x, -C ≤ Δ (fun y ↦ (u y) ^ (m - 1)) x) :
    IsDistributionalLaplacianLowerBound d m C u := by
  refine ⟨hcd.continuous.locallyIntegrable, fun φ hφ hφ_supp hφ_nonneg ↦ ?_⟩
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨φ, hφ.of_le (by simp), hφ_supp, Set.subset_univ _⟩
  have hgreen : ∫ x, Δ φ x * (u x) ^ (m - 1) =
      ∫ x, φ x * Δ (fun y ↦ (u y) ^ (m - 1)) x := by
    simpa [ψ, smul_eq_mul] using
      hcd.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have hInt1 : Integrable (fun x ↦ C * φ x) volume :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
  have hInt2 : Integrable (fun x ↦ φ x * Δ (fun y ↦ (u y) ^ (m - 1)) x) volume :=
    (hφ.continuous.mul hcd.continuous_laplacian).integrable_of_hasCompactSupport
      hφ_supp.mul_right
  have hmono : ∫ x, -(C * φ x) ≤ ∫ x, φ x * Δ (fun y ↦ (u y) ^ (m - 1)) x := by
    refine integral_mono hInt1.neg hInt2 fun x ↦ ?_
    have hmul : φ x * (-C) ≤ φ x * Δ (fun y ↦ (u y) ^ (m - 1)) x :=
      mul_le_mul_of_nonneg_left (hlb x) (hφ_nonneg x)
    linarith
  rw [integral_neg] at hmono
  calc -∫ x, C * φ x
      ≤ ∫ x, φ x * Δ (fun y ↦ (u y) ^ (m - 1)) x := hmono
    _ = ∫ x, Δ φ x * (u x) ^ (m - 1) := hgreen.symm
    _ = ∫ x, (u x) ^ (m - 1) * Δ φ x :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma continuous_of_continuousOn_open_of_eq_zero_outside {E : Type*} [TopologicalSpace E]
    {U K : Set E} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {f : E → ℝ}
    (hfU : ContinuousOn f U) (hfK : ∀ p ∉ K, f p = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ U
  · exact hfU.continuousAt (hU.mem_nhds hp)
  · have hev : f =ᶠ[𝓝 p] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds (fun hmem ↦ hp (hKU hmem))] with q hq
      exact hfK q hq
    exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) p).congr hev.symm

private lemma continuous_deriv_time_test {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry φ) q (0, 1) := by
    ext q
    have hfd : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) q) q :=
      (hφ_cd.differentiable (by simp) q).hasFDerivAt
    have hd : HasDerivAt (fun s ↦ (q.1, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hfd.comp_hasDerivAt q.2 hd).deriv
  rw [heq]
  exact (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_laplacian_space_test {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ Δ (fun y ↦ φ y q.2) q.1) := by
  let g : Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun i q ↦ fderiv ℝ (Function.uncurry φ) q (EuclideanSpace.single i 1, 0)
  have hg_cd : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦
    ((hφ_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ Δ (fun y ↦ φ y q.2) q.1) =
      fun q ↦ ∑ i : Fin d, fderiv ℝ (g i) q (EuclideanSpace.single i 1, 0) := by
    ext q
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφ_y : ContDiff ℝ 2 (fun y ↦ φ y q.2) :=
      (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hfd_y : (fun y ↦ pDeriv i (fun z ↦ φ z q.2) y) = fun y ↦ g i (y, q.2) := by
      ext y
      have hfd := (hφ_cd.differentiable (by simp) (y, q.2)).hasFDerivAt
      have hcomp :=
        hfd.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2 y))
      change HasFDerivAt (fun z ↦ φ z q.2) _ y at hcomp
      rw [pDeriv_def, hcomp.fderiv]
      simp [g]
    have hdf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ φ y q.2)) q.1 :=
      (hφ_y.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hessianMatrix_eq_pDeriv_pDeriv hdf i i]
    simp_rw [hfd_y]
    have hfdg := ((hg_cd i).differentiable one_ne_zero q).hasFDerivAt
    have hcomp :=
      hfdg.comp q.1 ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1))
    change HasFDerivAt (fun y ↦ g i (y, q.2)) _ q.1 at hcomp
    rw [pDeriv_def, hcomp.fderiv]
    simp
  rw [heq]
  fun_prop

private lemma integral_time_ibp_of_tsupport_subset {d : ℕ} {T : ℝ}
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφ_supp : IsCompact (tsupport (Function.uncurry φ)))
    (hφ_tsupp : tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Set.Ioo 0 T)
    (hu_diff_t : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hF₁_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2)
    (hF₃_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun s ↦ u p.1 s) p.2 * φ p.1 p.2)
    (hdt_zero : ∀ p ∉ tsupport (Function.uncurry φ), deriv (fun s ↦ φ p.1 s) p.2 = 0)
    (hφ_zero : ∀ p ∉ tsupport (Function.uncurry φ), φ p.1 p.2 = 0)
    (hK_ne : (tsupport (Function.uncurry φ)).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t : ℝ, u x t * deriv (fun s ↦ φ x s) t =
      -∫ t : ℝ, deriv (fun s ↦ u x s) t * φ x t := by
  set K := tsupport (Function.uncurry φ)
  have hKt_compact : IsCompact (Prod.snd '' K) := hφ_supp.image continuous_snd
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hKt_compact.exists_isMinOn (hK_ne.image Prod.snd)
    continuousOn_id
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := hKt_compact.exists_isMaxOn (hK_ne.image Prod.snd)
    continuousOn_id
  have ht_min_pos : 0 < t_min := by
    obtain ⟨p, hpK, rfl⟩ := ht_min_mem; exact (hφ_tsupp hpK).2.1
  have ht_max_lt : t_max < T := by
    obtain ⟨p, hpK, rfl⟩ := ht_max_mem; exact (hφ_tsupp hpK).2.2
  have ht_min_le_max : t_min ≤ t_max := ht_max_ge ht_min_mem
  set a : ℝ := t_min / 2
  set b : ℝ := (t_max + T) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_lt_T : b < T := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hout : ∀ t ∉ Set.Icc a b, (x, t) ∉ K := fun t ht hpK ↦ by
    have h1 : t_min ≤ t := ht_min_le (Set.mem_image_of_mem Prod.snd hpK)
    have h2 : t ≤ t_max := ht_max_ge (Set.mem_image_of_mem Prod.snd hpK)
    exact ht ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hint_eq₁ :
      (∫ t : ℝ, u x t * deriv (fun s ↦ φ x s) t) =
        ∫ t in a..b, u x t * deriv (fun s ↦ φ x s) t := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [hdt_zero _ (hout t ht)]).symm
  have hint_eq₃ :
      (∫ t : ℝ, deriv (fun s ↦ u x s) t * φ x t) =
        ∫ t in a..b, deriv (fun s ↦ u x s) t * φ x t := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [hφ_zero _ (hout t ht)]).symm
  have hftc :
      (∫ t in a..b, deriv (fun s ↦ u x s) t * φ x t + u x t * deriv (fun s ↦ φ x s) t) =
        u x b * φ x b - u x a * φ x a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ u x s * φ x s) (fun t ht ↦ ?_)
      ((hF₃_cont.add hF₁_cont).comp (continuous_const.prodMk continuous_id)
        |>.intervalIntegrable a b)
    rw [Set.uIcc_of_le hab] at ht
    have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt_T⟩
    have hφ_diff : DifferentiableAt ℝ (fun s ↦ φ x s) t :=
      (hφ_cd.differentiable (by simp) (x, t)).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)
    exact (hu_diff_t x t ht_Ioo).hasDerivAt.mul hφ_diff.hasDerivAt
  have ha_out : (x, a) ∉ K := fun hxK ↦ by
    have h1 : t_min ≤ a := ht_min_le (Set.mem_image_of_mem Prod.snd hxK)
    dsimp [a] at h1; linarith
  have hb_out : (x, b) ∉ K := fun hxK ↦ by
    have h2 : b ≤ t_max := ht_max_ge (Set.mem_image_of_mem Prod.snd hxK)
    dsimp [b] at h2; linarith
  rw [hφ_zero (x, b) hb_out, hφ_zero (x, a) ha_out, mul_zero, mul_zero, sub_zero] at hftc
  have hadd := intervalIntegral.integral_add
    (f := fun t ↦ deriv (fun s ↦ u x s) t * φ x t)
    (g := fun t ↦ u x t * deriv (fun s ↦ φ x s) t)
    ((hF₃_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) a b)
    ((hF₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) a b)
  rw [hftc] at hadd
  rw [hint_eq₁, hint_eq₃]; linarith

/-- General integration-by-parts bridge: if `u` is continuous on `ℝ^d × (0, T)`, differentiable in
time on `ℝ^d × (0, T)` with jointly continuous `∂_t u`, `x ↦ (u x t)^m` is `C²` on `ℝ^d` for each
`t ∈ (0, T)` with `(x, t) ↦ (u x t)^m` continuous on `ℝ^d × (0, T)`, and `∂_t u = Δ(u^m)` holds
pointwise on `ℝ^d × (0, T)`, then `IsWeakDensitySolOn d m T u` holds. -/
theorem isWeakDensitySolOn_of_pointwise_pde {d : ℕ} {m T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T))
    (hupow_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (u p.1 p.2) ^ m)
      (Set.univ ×ˢ Set.Ioo 0 T))
    (hu_diff_t : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hdt_u_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2)
      (Set.univ ×ˢ Set.Ioo 0 T))
    (hpow_cd2 : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun y ↦ (u y t) ^ m))
    (hpde : ∀ x, ∀ t ∈ Set.Ioo 0 T, deriv (fun s ↦ u x s) t = Δ (fun y ↦ (u y t) ^ m) x) :
    IsWeakDensitySolOn d m T u := by
  have hU_open : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T) :=
    isOpen_univ.prod isOpen_Ioo
  have hU_meas : MeasurableSet (Set.univ ×ˢ Set.Ioo (0 : ℝ) T) := hU_open.measurableSet
  refine ⟨hu_cont.locallyIntegrableOn hU_meas, hupow_cont.locallyIntegrableOn hU_meas,
    fun φ hφ_cd hφ_supp hφ_tsupp ↦ ?_⟩
  by_cases hT : 0 < T
  swap
  · simp [Set.Ioo_eq_empty_of_le (not_lt.mp hT)]
  set K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := tsupport (Function.uncurry φ)
  have hK_closed : IsClosed K := isClosed_tsupport _
  have hdt_zero_outside : ∀ p ∉ K, deriv (fun s ↦ φ p.1 s) p.2 = 0 := fun p hp ↦ by
    have hev : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun s ↦ (p.1, s)) p.2)
    simpa using hev.deriv_eq
  have hlap_zero_outside : ∀ p ∉ K, Δ (fun y ↦ φ y p.2) p.1 = 0 := fun p hp ↦ by
    have hev : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun y ↦ (y, p.2)) p.1)
    rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_congr_of_eventuallyEq hev]
    change ∑ i, hessianMatrix (fun _ ↦ (0 : ℝ)) p.1 i i = 0
    simp
  have hφ_zero_outside : ∀ p ∉ K, φ p.1 p.2 = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hp
  let F₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2
  let F₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ (u p.1 p.2) ^ m * Δ (fun y ↦ φ y p.2) p.1
  let F₃ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u p.1 s) p.2 * φ p.1 p.2
  have hF₁_cont : Continuous F₁ :=
    continuous_of_continuousOn_open_of_eq_zero_outside hU_open hK_closed hφ_tsupp
      (hu_cont.mul (continuous_deriv_time_test hφ_cd).continuousOn)
      fun p hp ↦ by simp [F₁, hdt_zero_outside p hp]
  have hF₂_cont : Continuous F₂ :=
    continuous_of_continuousOn_open_of_eq_zero_outside hU_open hK_closed hφ_tsupp
      (hupow_cont.mul (continuous_laplacian_space_test hφ_cd).continuousOn)
      fun p hp ↦ by simp [F₂, hlap_zero_outside p hp]
  have hF₃_cont : Continuous F₃ :=
    continuous_of_continuousOn_open_of_eq_zero_outside hU_open hK_closed hφ_tsupp
      (hdt_u_cont.mul hφ_cd.continuous.continuousOn) fun p hp ↦ by simp [F₃, hφ_zero_outside p hp]
  have hF₁_int : Integrable F₁ volume := hF₁_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hpK; exact hp (by simp [F₁, hdt_zero_outside p hpK]))
  have hF₂_int : Integrable F₂ volume := hF₂_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hpK; exact hp (by simp [F₂, hlap_zero_outside p hpK]))
  have hF₃_int : Integrable F₃ volume := hF₃_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hpK; exact hp (by simp [F₃, hφ_zero_outside p hpK]))
  have hset₁ : ∫ p in Set.univ ×ˢ Set.Ioo 0 T, F₁ p = ∫ p, F₁ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      simp [F₁, hdt_zero_outside p (fun hmem ↦ hp (hφ_tsupp hmem))]
  have hset₂ : ∫ p in Set.univ ×ˢ Set.Ioo 0 T, F₂ p = ∫ p, F₂ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      simp [F₂, hlap_zero_outside p (fun hmem ↦ hp (hφ_tsupp hmem))]
  change (∫ p in Set.univ ×ˢ Set.Ioo 0 T, F₁ p) = -∫ p in Set.univ ×ˢ Set.Ioo 0 T, F₂ p
  rw [hset₁, hset₂]
  by_cases hK_ne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    simp [show ∀ p, F₁ p = 0 from fun p ↦ by simp [F₁, hdt_zero_outside p (by simp [hK_ne])],
      show ∀ p, F₂ p = 0 from fun p ↦ by simp [F₂, hlap_zero_outside p (by simp [hK_ne])]]
  have hibp_x : ∀ x : EuclideanSpace ℝ (Fin d), ∫ t : ℝ, F₁ (x, t) = -∫ t : ℝ, F₃ (x, t) :=
    integral_time_ibp_of_tsupport_subset hφ_cd hφ_supp hφ_tsupp hu_diff_t hF₁_cont hF₃_cont
      hdt_zero_outside hφ_zero_outside hK_ne
  have hslice_t : ∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin d), F₃ (x, t) =
      ∫ x : EuclideanSpace ℝ (Fin d), F₂ (x, t) := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 T
    · let ψ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
        ⟨fun y ↦ φ y t, (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
          HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst)
            fun y hy ↦ ⟨(y, t), subset_tsupport _ hy, rfl⟩, Set.subset_univ _⟩
      have hgreen := (hpow_cd2 t ht).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := volume) ψ
      simp only [ψ, smul_eq_mul] at hgreen
      calc ∫ x, F₃ (x, t)
          = ∫ x, φ x t * Δ (fun y ↦ (u y t) ^ m) x :=
              integral_congr_ae (ae_of_all _ fun x ↦ by
                dsimp only [F₃]; rw [hpde x t ht, mul_comm])
        _ = ∫ x, Δ (fun y ↦ φ y t) x * (u x t) ^ m := hgreen.symm
        _ = ∫ x, F₂ (x, t) := integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    · have ht_out : ∀ x, (x, t) ∉ K := fun x hxK ↦ ht (hφ_tsupp hxK).2
      simp [show ∀ x, F₃ (x, t) = 0 from fun x ↦ by simp [F₃, hφ_zero_outside _ (ht_out x)],
        show ∀ x, F₂ (x, t) = 0 from fun x ↦ by simp [F₂, hlap_zero_outside _ (ht_out x)]]
  rw [Measure.volume_eq_prod,
    integral_prod F₁ (by simpa [Measure.volume_eq_prod] using hF₁_int)]
  simp_rw [hibp_x]
  rw [integral_neg,
    ← integral_prod F₃ (by simpa [Measure.volume_eq_prod] using hF₃_int),
    integral_prod_symm F₃ (by simpa [Measure.volume_eq_prod] using hF₃_int),
    integral_prod_symm F₂ (by simpa [Measure.volume_eq_prod] using hF₂_int)]
  congr 1
  exact integral_congr_ae (ae_of_all _ hslice_t)

private lemma pDeriv_rpow_div {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m r : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) (hpos : 0 < f y / m)
    (hm0 : m ≠ 0) (i : Fin d) :
    pDeriv i (fun z ↦ (f z / m) ^ r) y =
      r * (f y / m) ^ (r - 1) / m * pDeriv i f y := by
  have hbase : HasFDerivAt (fun z ↦ f z / m) ((1 / m) • fderiv ℝ f y) y := by
    simpa [div_eq_inv_mul] using hf.hasFDerivAt.const_mul (1 / m)
  rw [pDeriv_def, (hbase.rpow_const (Or.inl hpos.ne')).fderiv, smul_apply,
    smul_eq_mul, smul_apply, smul_eq_mul, ← pDeriv_def]
  field_simp [hm0]

private lemma classicalPressure_density_pde_pointwise {d : ℕ} {m T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hv : IsClassicalPressureSolOn d m T v)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s ↦ scaledDensity m (v x s)) t =
      Δ (fun y ↦ (scaledDensity m (v y t)) ^ m) x := by
  set u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ scaledDensity m (v y s)
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hU_open : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T) :=
    isOpen_univ.prod isOpen_Ioo
  have hv_cd_U : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ioo 0 T) :=
    hv.1.mono fun _ hp ↦ ⟨hp.1, Set.Ioo_subset_Ico_self hp.2⟩
  have hv_pos : ∀ y, 0 < v y t := fun y ↦ hv.2.1 y t (Set.Ioo_subset_Ico_self ht)
  have hvt_cd : ContDiff ℝ 2 (fun y ↦ v y t) :=
    (contDiff_iff_contDiffAt.mpr fun y ↦
      (hv_cd_U.contDiffAt (hU_open.mem_nhds ⟨trivial, ht⟩)).comp y
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have hv_time : ContDiffAt ℝ 2 (fun s ↦ v x s) t :=
    ((hv_cd_U.contDiffAt (hU_open.mem_nhds ⟨trivial, ht⟩)).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hut_cd : ContDiff ℝ 2 (fun y ↦ u y t) := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    exact (Real.contDiffAt_rpow_const (Or.inl (div_pos (hv_pos y) hm0).ne')).comp y
      (hvt_cd.contDiffAt.div_const m)
  have hpow_eq : (fun y ↦ (u y t) ^ m) = fun y ↦ (v y t / m) ^ (m / (m - 1)) := by
    ext y
    rw [show u y t = (v y t / m) ^ (1 / (m - 1)) from scaledDensity_def m (v y t),
      ← Real.rpow_mul (div_pos (hv_pos y) hm0).le]
    ring_nf
  have hpDeriv_u : ∀ y (i : Fin d),
      pDeriv i (fun z ↦ u z t) y =
        (1 / (m - 1)) * (u y t / v y t) * pDeriv i (fun z ↦ v z t) y := by
    intro y i
    have h := pDeriv_rpow_div (r := 1 / (m - 1)) (hvt_cd.differentiable (by norm_num) y)
      (div_pos (hv_pos y) hm0) hm0.ne' i
    change pDeriv i (fun z ↦ (v z t / m) ^ (1 / (m - 1))) y = _ at h
    have hexp : (v y t / m) ^ (1 / (m - 1) - 1) = u y t * (m / v y t) := by
      rw [Real.rpow_sub (div_pos (hv_pos y) hm0), Real.rpow_one]
      change u y t / (v y t / m) = u y t * (m / v y t)
      field_simp [(hv_pos y).ne', hm0.ne']
    rw [show (fun z ↦ u z t) = fun z ↦ (v z t / m) ^ (1 / (m - 1)) from rfl, h, hexp]
    field_simp [(hv_pos y).ne', hm0.ne', hm1.ne']
  have hpDeriv_pow : ∀ y (i : Fin d),
      pDeriv i (fun z ↦ (u z t) ^ m) y =
        (1 / (m - 1)) * u y t * pDeriv i (fun z ↦ v z t) y := by
    intro y i
    have h := pDeriv_rpow_div (r := m / (m - 1)) (hvt_cd.differentiable (by norm_num) y)
      (div_pos (hv_pos y) hm0) hm0.ne' i
    have hexp : (v y t / m) ^ (m / (m - 1) - 1) = u y t := by
      have hsub : m / (m - 1) - 1 = 1 / (m - 1) := by field_simp [hm1.ne']; ring
      rw [hsub]; rfl
    rw [hpow_eq, h, hexp]
    field_simp [hm0.ne', hm1.ne']
  have hpow_cd : ContDiff ℝ 2 (fun y ↦ (u y t) ^ m) := by
    rw [hpow_eq]
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    exact (Real.contDiffAt_rpow_const (Or.inl (div_pos (hv_pos y) hm0).ne')).comp y
      (hvt_cd.contDiffAt.div_const m)
  have hdiag_pow : ∀ i : Fin d,
      hessianMatrix (fun z ↦ (u z t) ^ m) x i i =
        (u x t / ((m - 1) * v x t)) *
          (v x t * hessianMatrix (fun z ↦ v z t) x i i +
            (1 / (m - 1)) * (pDeriv i (fun z ↦ v z t) x) ^ 2) := by
    intro i
    have hdf_pow : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ (u z t) ^ m)) x :=
      (hpow_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdf_v : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ v z t)) x :=
      (hvt_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfun : (fun y ↦ pDeriv i (fun z ↦ (u z t) ^ m) y) =
        fun y ↦ (1 / (m - 1)) * (u y t * pDeriv i (fun z ↦ v z t) y) := by
      ext y; rw [hpDeriv_pow y i]; ring
    have hu_diff : DifferentiableAt ℝ (fun z ↦ u z t) x := hut_cd.differentiable (by norm_num) x
    have hv_p_diff : DifferentiableAt ℝ (fun z ↦ pDeriv i (fun z ↦ v z t) z) x :=
      hdf_v.clm_apply (differentiableAt_const _)
    rw [hessianMatrix_eq_pDeriv_pDeriv hdf_pow i i, hfun,
      pDeriv_const_mul i _ (hu_diff.fun_mul hv_p_diff), pDeriv_mul i hu_diff hv_p_diff,
      hpDeriv_u x i, ← hessianMatrix_eq_pDeriv_pDeriv hdf_v i i]
    field_simp [(hv_pos x).ne', hm1.ne']; ring
  have hlap_pow : Δ (fun y ↦ (u y t) ^ m) x =
      (u x t / ((m - 1) * v x t)) *
        (v x t * Δ (fun y ↦ v y t) x + (1 / (m - 1)) * gradNormSq (fun y ↦ v y t) x) := by
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    simp_rw [hdiag_pow]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_diag_hessianMatrix_eq_laplacian, gradNormSq_def]
  have hdt_u : deriv (fun s ↦ u x s) t =
      (u x t / ((m - 1) * v x t)) * deriv (fun s ↦ v x s) t := by
    have hv_div : HasDerivAt (fun s ↦ v x s / m) (deriv (fun s ↦ v x s) t / m) t :=
      (((hv_time.differentiableAt (by norm_num)).hasDerivAt)).div_const m
    have hrpow := hv_div.rpow_const (p := 1 / (m - 1)) (Or.inl (div_pos (hv_pos x) hm0).ne')
    have hexp : (v x t / m) ^ (1 / (m - 1) - 1) = u x t * (m / v x t) := by
      rw [Real.rpow_sub (div_pos (hv_pos x) hm0), Real.rpow_one]
      change u x t / (v x t / m) = u x t * (m / v x t)
      field_simp [(hv_pos x).ne', hm0.ne']
    rw [show (fun s ↦ u x s) = fun s ↦ (v x s / m) ^ (1 / (m - 1)) from rfl, hrpow.deriv, hexp]
    field_simp [(hv_pos x).ne', hm0.ne', hm1.ne']
  rw [hdt_u, hlap_pow, hv.2.2 x t ht]

/-- Any classical smooth positive solution `v` of the pressure PDE
`v_t = v Δ v + (1 / (m - 1)) |∇ v|²` on `ℝ^d × [0, T)` (`m > 1`) induces a distributional weak
solution `u(x, t) = scaledDensity m (v(x, t))` of `u_t = Δ(u^m)` on `ℝ^d × (0, T)`. -/
theorem IsClassicalPressureSolOn.isWeakDensitySolOn {d : ℕ} {m T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hv : IsClassicalPressureSolOn d m T v) :
    IsWeakDensitySolOn d m T (fun x t ↦ scaledDensity m (v x t)) := by
  set u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ scaledDensity m (v x t)
  have hm0 : 0 < m := by linarith
  have hU_open : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo (0 : ℝ) T) :=
    isOpen_univ.prod isOpen_Ioo
  have hv_cd_U : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ioo 0 T) :=
    hv.1.mono fun _ hp ↦ ⟨hp.1, Set.Ioo_subset_Ico_self hp.2⟩
  have hu_cd_U : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T) := by
    change ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Function.uncurry v p / m) ^ (1 / (m - 1))) (Set.univ ×ˢ Set.Ioo 0 T)
    exact (hv_cd_U.div_const m).rpow_const_of_ne fun p hp ↦
      (div_pos (hv.2.1 p.1 p.2 (Set.Ioo_subset_Ico_self hp.2)) hm0).ne'
  have hupow_cd_U : ContDiffOn ℝ ∞ (fun p ↦ (u p.1 p.2) ^ m) (Set.univ ×ˢ Set.Ioo 0 T) :=
    hu_cd_U.rpow_const_of_ne fun p hp ↦
      (scaledDensity_pos hm (hv.2.1 p.1 p.2 (Set.Ioo_subset_Ico_self hp.2))).ne'
  have hu_diff_t : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t := fun x t ht ↦
    ((hu_cd_U.differentiableOn (by simp)).differentiableAt
      (hU_open.mem_nhds ⟨trivial, ht⟩)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hdt_u_contOn : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun s ↦ u q.1 s) q.2) (Set.univ ×ˢ Set.Ioo 0 T) := by
    have heq : Set.EqOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ u q.1 s) q.2)
        (fun q ↦ fderiv ℝ (Function.uncurry u) q (0, 1)) (Set.univ ×ˢ Set.Ioo 0 T) := by
      intro q hq
      have hfd : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) q) q :=
        ((hu_cd_U.differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds hq)).hasFDerivAt
      have hd : HasDerivAt (fun s ↦ (q.1, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hfd.comp_hasDerivAt q.2 hd).deriv
    exact (((hu_cd_U.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).fderiv_of_isOpen (m := 1)
      hU_open (by norm_num)).continuousOn.clm_apply continuousOn_const).congr heq
  exact isWeakDensitySolOn_of_pointwise_pde hu_cd_U.continuousOn hupow_cd_U.continuousOn
    hu_diff_t hdt_u_contOn
    (fun t ht ↦ (contDiff_iff_contDiffAt.mpr fun y ↦
      (hupow_cd_U.contDiffAt (hU_open.mem_nhds ⟨trivial, ht⟩)).comp y
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp))
    (fun _ _ ht ↦ classicalPressure_density_pde_pointwise hm hv ht)

/-- Joint continuity on `ℝ^d × [0, T)` implies `C([0, T); L¹_loc(ℝ^d))` (`L¹(B_R)` continuity at
every `t₀ ∈ [0, T)`). -/
theorem tendsto_setLIntegral_closedBall_of_continuousOn {d : ℕ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T))
    {R : ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T) :
    Tendsto (fun t ↦ ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀|)
      (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
  let τ : ℝ := (t₀ + T) / 2
  have hτ_gt : t₀ < τ := by dsimp [τ]; linarith [ht₀.2]
  have hτ_lt : τ < T := by dsimp [τ]; linarith [ht₀.2]
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc 0 τ
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ico 0 T := fun p hp ↦
    ⟨trivial, hp.2.1, lt_of_le_of_lt hp.2.2 hτ_lt⟩
  have huc : UniformContinuousOn (Function.uncurry u) K :=
    hK_comp.uniformContinuousOn_of_continuous (hu_cont.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  have hV_fin : V < ⊤ := MeasureTheory.measure_closedBall_lt_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · exact Filter.Eventually.of_forall fun _ ↦ by simp [hε_top]
  by_cases hV0 : V = 0
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have h0 : ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀| = 0 := by
      rw [setLIntegral_measure_zero _ _ hV0]
    simp [h0]
  have hV_real_pos : 0 < V.toReal := ENNReal.toReal_pos hV0 hV_fin.ne
  have hε_real_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε.toReal / V.toReal) (div_pos hε_real_pos hV_real_pos)
  have hmem_Iio : Set.Iio τ ∈ 𝓝 t₀ := Iio_mem_nhds hτ_gt
  have hmem_ball : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ_pos
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball t₀ δ ∩ Set.Iio τ, Filter.inter_mem hmem_ball hmem_Iio, fun t ht ↦ ?_⟩
  rcases ht with ⟨⟨ht_ball, ht_lt_τ⟩, ht_Ico⟩
  have ht_Icc : t ∈ Set.Icc 0 τ := ⟨ht_Ico.1, le_of_lt ht_lt_τ⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 τ := ⟨ht₀.1, le_of_lt hτ_gt⟩
  have hpt : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |u x t - u x t₀| ≤ ε.toReal / V.toReal := by
    intro x hx
    have hdist : dist (x, t) (x, t₀) < δ := by
      simpa [Prod.dist_eq, dist_self] using ht_ball
    exact le_of_lt (by
      simpa [Real.dist_eq] using hδ (x, t) ⟨hx, ht_Icc⟩ (x, t₀) ⟨hx, ht₀_Icc⟩ hdist)
  calc ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x t - u x t₀|
      ≤ ∫⁻ _ in Metric.closedBall 0 R, ENNReal.ofReal (ε.toReal / V.toReal) :=
        setLIntegral_mono_ae measurable_const.aemeasurable
          (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx))
    _ = ENNReal.ofReal (ε.toReal / V.toReal) * V := setLIntegral_const _ _
    _ = ENNReal.ofReal (ε.toReal / V.toReal) * ENNReal.ofReal V.toReal := by
        rw [ENNReal.ofReal_toReal hV_fin.ne]
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_mul (div_nonneg hε_real_pos.le hV_real_pos.le),
          div_mul_cancel₀ _ hV_real_pos.ne']
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Every classical smooth positive pressure solution `v` on `[0, T)` (`m > 1`) with local-in-time
quadratic upper growth `v(x, t) ≤ C (‖x‖² + 1)` induces a genuine BCP solution
`u = scaledDensity m ∘ v` on `[0, T)`. -/
theorem IsClassicalPressureSolOn.isBCPSolutionOn_of_quadratic_growth {d : ℕ} {m T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hv : IsClassicalPressureSolOn d m T v)
    (hgrowth : ∀ τ ∈ Set.Ico 0 T, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, v x t ≤ C * (‖x‖ ^ 2 + 1)) :
    IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
      (fun x ↦ scaledDensity m (v x 0)) := by
  set u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ scaledDensity m (v x t)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) :=
    (hv.1.continuousOn.div_const m).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  have hu_slice : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ u x t) := fun t ht ↦
    continuousOn_univ.mp (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, ht⟩)
  refine ⟨fun x t ht ↦ scaledDensity_nonneg hm (hv.2.1 x t ht).le,
    fun t ht ↦ (hu_slice t ht).locallyIntegrable,
    fun R _ t₀ ht₀ ↦ tendsto_setLIntegral_closedBall_of_continuousOn hu_cont ht₀,
    fun τ hτ ↦ ?_, fun R hR t₁ t₂ ht₁ _ ht₂ ↦ ?_, hv.isWeakDensitySolOn hm, EventuallyEq.rfl⟩
  · obtain ⟨C, hC0, hC⟩ := hgrowth τ hτ
    refine ⟨1, le_rfl, ENNReal.ofReal ((2 * C / m) ^ (1 / (m - 1)) *
        ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1))), ENNReal.ofReal_lt_top,
      fun t ht ↦ bcpNorm_le_of_pressure_quadratic_growth hm hC0
        (fun x ↦ (hv.2.1 x t ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩).le) (hC t ht)⟩
  · obtain ⟨C, hC0, hC⟩ := hgrowth t₂ ⟨by linarith, ht₂⟩
    refine ⟨scaledDensity m (C * (R ^ 2 + 1)), scaledDensity_nonneg hm (by positivity),
      fun x hx t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith [ht₁, ht.1]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hv_le : v x t ≤ C * (R ^ 2 + 1) :=
      (hC t ⟨ht0, ht.2⟩ x).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    exact (scaledDensity_le_scaledDensity hm (hv.2.1 x t ⟨ht0, lt_of_le_of_lt ht.2 ht₂⟩).le
      (by positivity)).mpr hv_le
end ClassicalBridges

/-! ### 3. Constant Equilibrium Base Cases (under standard Lean axioms)-/

section BaseCases
/-- Every nonnegative spatially and temporally constant density `u(x, t) = c` (`c ≥ 0`, `m > 1`)
is a BCP solution on `[0, T)`. -/
theorem isBCPSolutionOn_const {d : ℕ} {m T c : ℝ} (hm : 1 < m) (hc : 0 ≤ c) :
    IsBCPSolutionOn d m T (fun _ _ ↦ c) (fun _ ↦ c) := by
  have hbcp : bcpNorm d m 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) < ⊤ :=
    (bcpNorm_lt_top_of_memLp_top hm one_pos (memLp_top_const c)).1
  refine ⟨fun _ _ _ ↦ hc, fun _ _ ↦ continuous_const.locallyIntegrable,
    fun _ _ _ _ ↦ by simpa using tendsto_const_nhds,
    fun _ _ ↦ ⟨1, le_rfl, bcpNorm d m 1 (fun _ ↦ c), hbcp, fun _ _ ↦ le_rfl⟩,
    fun _ _ _ _ _ _ _ ↦ ⟨c, hc, fun _ _ _ _ ↦ le_rfl⟩,
    isWeakDensitySolOn_of_pointwise_pde continuousOn_const continuousOn_const
      (fun _ _ _ ↦ differentiableAt_const c)
      (by simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _))
      (fun _ _ ↦ contDiff_const)
      (fun _ _ _ ↦ by rw [deriv_const, ← sum_diag_hessianMatrix_eq_laplacian]; simp),
    Filter.EventuallyEq.rfl⟩

/-- The identically zero density `u ≡ 0` is a BCP solution on `[0, T)` for any `m > 1`. -/
theorem isBCPSolutionOn_zero {d : ℕ} {m T : ℝ} (hm : 1 < m) :
    IsBCPSolutionOn d m T (fun _ _ ↦ 0) (fun _ ↦ 0) :=
  isBCPSolutionOn_const hm le_rfl
end BaseCases
end PorousMedium
