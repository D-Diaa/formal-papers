/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.AubinVariation
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ChernLuTrace
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.MoserIteration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TianAlpha
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.VerticalPositivity

import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Uniform `C⁰` Estimate Along Aubin's Continuity Path

Proves the uniform `C⁰` a priori estimate for smooth solutions `φ` of the Aubin continuity-path
Monge–Ampère equation `(σ₁ + i∂∂̄ φ)^n = exp(-t φ) σ₁^n` (`0 < t ≤ 1`) on a compact connected
Kähler–Einstein manifold `(M, σ₁)` with `Ric(σ₁) = σ₁` and bounded Aubin functional
`J_{σ₁}(0, φ) ≤ B_J`:

1. **Volume preservation, sign crossing, and elementary Jensen bound**:
   - `kahlerVolume_eq_of_perturbedForm`,
   - `exists_le_zero_and_exists_ge_zero_of_continuity_mongeAmpere`,
   - `integral_le_zero_of_continuity_mongeAmpere`.
2. **Aubin `I`-`J` relation and uniform `sSup φ` bound** (`archimedeanAubinI_zero_eq_sub_integral`,
   `exists_sSup_bound_of_continuity_mongeAmpere`).
3. **Ricci lower bounds** on `KahlerSpace hσ₁` and `KahlerSpace hτ` via
   `ricciForm_of_continuity_mongeAmpere`.
4. **Two-regime Moser lower bound** on `φ` (bounding `u = sSup φ - φ + 1 ≥ 1`):
   - **Regime 1 (`0 < t ≤ α / (4 n)`)**: weighted Stokes energy inequality + Tian's α-invariant +
     Moser Version 2 on the fixed metric `KahlerSpace hσ₁`.
   - **Regime 2 (`α / (4 n) ≤ t ≤ 1`)**: `Δ_τ u = tr_τ g_{σ₁} - 2 n ≥ -2 n` + uniform Ricci
     lower bound `Ric_τ ≥ t₀ g_τ` + Moser Version 1 on the perturbed metric `KahlerSpace hτ`.
5. **Main theorem**: `exists_uniform_c0_bound_of_continuity_mongeAmpere`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Complex (IsKahlerEinstein isKahlerEinstein_iff_ricciTensor_eq)
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section UniformC0

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### 1. Algebraic telescoping, top-form helpers, volume preservation, sign crossing, Jensen -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem sSup_range_eq_max [CompactSpace M] [Nonempty M]
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ xmax : M, (∀ x, φ x ≤ φ xmax) ∧ sSup (Set.range φ) = φ xmax := by
  obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hle : ∀ x : M, φ x ≤ φ xmax := fun x ↦ isMaxOn_iff.1 hmax x (mem_univ x)
  refine ⟨xmax, hle, le_antisymm ?_ ?_⟩
  · refine csSup_le (Set.range_nonempty φ) ?_
    rintro _ ⟨x, rfl⟩; exact hle x
  · exact le_csSup ⟨φ xmax, by rintro _ ⟨x, rfl⟩; exact hle x⟩ (Set.mem_range_self xmax)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem sInf_range_eq_min [CompactSpace M] [Nonempty M]
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ xmin : M, (∀ x, φ xmin ≤ φ x) ∧ sInf (Set.range φ) = φ xmin := by
  obtain ⟨xmin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hge : ∀ x : M, φ xmin ≤ φ x := fun x ↦ isMinOn_iff.1 hmin x (mem_univ x)
  refine ⟨xmin, hge, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨φ xmin, by rintro _ ⟨x, rfl⟩; exact hge x⟩ (Set.mem_range_self xmin)
  · refine le_csInf (Set.range_nonempty φ) ?_
    rintro _ ⟨x, rfl⟩; exact hge x

private theorem integralTopForm_sub_compact [CompactSpace M] {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)))
    {α β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)} :
    integralTopForm o (α.1 - β.1) = integralTopForm o α.1 - integralTopForm o β.1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hneg : integralTopForm o (-β.1) = -integralTopForm o β.1 := by
    rw [← neg_one_smul ℝ β.1, integralTopForm_smul, neg_one_mul]
  rw [sub_eq_add_neg, ← Submodule.coe_neg,
    integralTopForm_add_of_compactSpace o (α.isSmoothForm.of_le bot_le)
      ((-β).isSmoothForm.of_le bot_le),
    Submodule.coe_neg, hneg, sub_eq_add_neg]

omit [FiniteDimensional ℂ E] in
private theorem telescoping_wedgePow_sub {σ : SmoothTwoForm 𝓘(ℝ, E) M} {m : ℕ}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1) =
      ∑ k : Fin (m + 1),
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (realIDelDelBar E φ)
            (SmoothTwoForm.wedgeProd (fun i : Fin m ↦
              if i.val < k.val then σ else σ.perturbedForm φ))) := by
  set τ := σ.perturbedForm φ
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  let Θ (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    SmoothTwoForm.wedgeProd (fun i : Fin m ↦ if i.val < k.val then σ else τ)
  have hdiff : τ - σ = realIDelDelBar E φ := by
    dsimp only [τ]; rw [SmoothTwoForm.perturbedForm_def, add_sub_cancel_left]
  let W (j : ℕ) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
    SmoothTwoForm.wedgeProd (fun i : Fin (m + 1) ↦ if i.val < j then σ else τ)
  have hstep (k : Fin (m + 1)) :
      W k.val - W (k.val + 1) = L (SmoothForm.wedge (realIDelDelBar E φ) (Θ k)) := by
    let base : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun i ↦ if i.val < k.val then σ else τ
    have hW_k : W k.val = SmoothTwoForm.wedgeProd (Function.update base k τ) := by
      dsimp only [W]; congr 1; funext i
      by_cases hik : i = k
      · subst hik; simp [base]
      · simp [Function.update_of_ne hik, base]
    have hW_k1 : W (k.val + 1) = SmoothTwoForm.wedgeProd (Function.update base k σ) := by
      dsimp only [W]; congr 1; funext i
      by_cases hik : i = k
      · subst hik; simp [base]
      · simp only [Function.update_of_ne hik, base]
        have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
        by_cases hlt : i.val < k.val
        · have : i.val < k.val + 1 := by omega
          simp [hlt, this]
        · have : ¬ i.val < k.val + 1 := by omega
          simp [hlt, this]
    rw [hW_k, hW_k1]
    have hsub := SmoothTwoForm.wedgeProd_update_add base k σ (τ - σ)
    rw [add_sub_cancel] at hsub
    rw [hsub, add_sub_cancel_left, hdiff]
    have hperm := SmoothTwoForm.wedgeProd_comp_perm
      (Function.update base k (realIDelDelBar E φ)) (Equiv.swap (0 : Fin (m + 1)) k)
    rw [← hperm]
    have hcons : (Function.update base k (realIDelDelBar E φ)) ∘
        Equiv.swap (0 : Fin (m + 1)) k =
        Fin.cons (realIDelDelBar E φ) (fun i : Fin m ↦ if i.val < k.val then σ else τ) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have h0 : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
        by_cases hjk : j.succ = k
        · subst hjk
          simp [Equiv.swap_apply_right, Function.update_of_ne h0.symm, base]
        · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 hjk,
            Function.update_of_ne hjk, Fin.cons_succ, base]
          have hne : j.val + 1 ≠ k.val := fun h ↦ hjk (Fin.ext h)
          by_cases hlt : j.val < k.val
          · have hlt' : j.succ.val < k.val := by simp; omega
            simp only [hlt, hlt', ↓reduceIte]
          · have hlt' : ¬ j.succ.val < k.val := by simp; omega
            simp only [hlt, hlt', ↓reduceIte]
    rw [hcons, SmoothTwoForm.wedgeProd_cons]
  have hW0 : W 0 = τ.wedgePow (m + 1) := by
    have h0 : (fun i : Fin (m + 1) ↦ if i.val < 0 then σ else τ) = fun _ ↦ τ :=
      funext fun _ ↦ by simp
    dsimp only [W]; rw [h0, SmoothTwoForm.wedgeProd_const]
  have hWlast : W (m + 1) = σ.wedgePow (m + 1) := by
    have hall : (fun i : Fin (m + 1) ↦ if i.val < m + 1 then σ else τ) = fun _ ↦ σ :=
      funext fun i ↦ by simp [i.isLt]
    dsimp only [W]; rw [hall, SmoothTwoForm.wedgeProd_const]
  have hsum_tel : ∑ k : Fin (m + 1), (W k.val - W (k.val + 1)) =
      τ.wedgePow (m + 1) - σ.wedgePow (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ W j - W (j + 1)) (m + 1)]
    have htel := congrArg Neg.neg (Finset.sum_range_sub W (m + 1))
    rw [neg_sub, ← Finset.sum_neg_distrib] at htel
    simpa only [neg_sub, hW0, hWlast] using htel
  rw [← hsum_tel]
  exact Finset.sum_congr rfl fun k _ ↦ hstep k

/-- Volume preservation along a Kähler perturbation: `Vol(KahlerSpace hτ) = Vol(KahlerSpace hσ)`. -/
theorem kahlerVolume_eq_of_perturbedForm [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    (kahlerVolume hτ).real univ = (kahlerVolume hσ).real univ := by
  intro _
  rw [← riemannianTotalVolume_def, ← riemannianTotalVolume_def,
    ← mongeAmpereTotalVolume_eq_riemannianTotalVolume hτ hn,
    ← mongeAmpereTotalVolume_eq_riemannianTotalVolume hσ hn,
    SmoothTwoForm.mongeAmpereTotalVolume_def, SmoothTwoForm.mongeAmpereTotalVolume_def]
  congr 1
  cases n with
  | zero =>
    congr 1; funext x; ext v
    rw [SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.wedgePow_zero_apply,
      ContinuousAlternatingMap.wedgePow_zero_apply]
  | succ m =>
    set o := complexOrientationFin E M hn
    have hdiff_zero : integralTopForm o
        (((σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1))).1 = 0 := by
      have hex : (σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
        rw [telescoping_wedgePow_sub φ]
        refine Submodule.sum_mem _ fun k _ ↦ cast_mem_exactForms _ ?_
        let Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) := SmoothTwoForm.wedgeProd
          (fun i : Fin m ↦ if i.val < k.val then σ else σ.perturbedForm φ)
        have hΘ_closed : Θ.IsClosed :=
          SmoothTwoForm.wedgeProd_isClosed fun i ↦ by
            split_ifs
            · exact hσ.isClosed
            · exact hτ.isClosed
        exact SmoothForm.wedge_mem_exactForms_of_left_mem (realIDelDelBar_mem_exactForms φ)
          ((mem_closedForms 𝓘(ℝ, E) Θ).mpr (Θ.isClosed_def.mp hΘ_closed))
      exact integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex
    rw [Submodule.coe_sub, integralTopForm_sub_compact o] at hdiff_zero
    linarith

/-- Integral of `exp (-t * φ)` against `kahlerVolume hσ₁` equals the total volume `V`. -/
theorem integral_exp_neg_mul_eq_vol_of_continuity_mongeAmpere [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {t : ℝ} (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) :
    ∫ x : KahlerSpace hσ₁, Real.exp (-t * φ x.ofWithMetric) ∂kahlerVolume hσ₁ =
      (kahlerVolume hσ₁).real univ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h1 := integral_withMetric_eq_integral_volumeRatioFun_mul hσ₁ hτ hn
    (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [mul_one, integral_const, smul_eq_mul] at h1
  rw [kahlerVolume_eq_of_perturbedForm hσ₁ hn φ hτ] at h1
  rw [h1]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hMA x.ofWithMetric).symm)

/-- Sign crossing along the continuity path: for `t > 0`, `φ` takes both nonpositive and
nonnegative values on a compact nonempty manifold. -/
theorem exists_le_zero_and_exists_ge_zero_of_continuity_mongeAmpere [CompactSpace M] [Nonempty M]
    [T2Space M] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {t : ℝ} (ht : 0 < t)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) :
    (∃ x₁ : M, φ x₁ ≤ 0) ∧ (∃ x₂ : M, 0 ≤ φ x₂) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : Nonempty (KahlerSpace hσ₁) :=
    Nonempty.map (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric) inferInstance
  set V := (kahlerVolume hσ₁).real univ
  have hV : 0 < V := by
    rw [show V = riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ₁) from
      (riemannianTotalVolume_def (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ₁)).symm]
    exact riemannianTotalVolume_pos
  have hint_exp := integral_exp_neg_mul_eq_vol_of_continuity_mongeAmpere hσ₁ hn φ hτ hMA
  have hexp_cont : Continuous (fun x : KahlerSpace hσ₁ ↦ Real.exp (-t * φ x.ofWithMetric)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric))
  have hexp_int : Integrable (fun x : KahlerSpace hσ₁ ↦ Real.exp (-t * φ x.ofWithMetric))
      (kahlerVolume hσ₁) :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · obtain ⟨xmin, hmin, _⟩ := sInf_range_eq_min φ
    by_contra hall
    push Not at hall
    have hpos : 0 < φ xmin := hall xmin
    have hlt1 : Real.exp (-t * φ xmin) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    have hle : ∫ x : KahlerSpace hσ₁, Real.exp (-t * φ x.ofWithMetric) ∂kahlerVolume hσ₁ ≤
        Real.exp (-t * φ xmin) * V := by
      calc ∫ x : KahlerSpace hσ₁, Real.exp (-t * φ x.ofWithMetric) ∂kahlerVolume hσ₁
          ≤ ∫ _ : KahlerSpace hσ₁, Real.exp (-t * φ xmin) ∂kahlerVolume hσ₁ :=
            integral_mono hexp_int (integrable_const _) fun x ↦
              Real.exp_le_exp.mpr (by nlinarith [hmin x.ofWithMetric])
        _ = Real.exp (-t * φ xmin) * V := by rw [integral_const, smul_eq_mul, mul_comm]
    have : V ≤ Real.exp (-t * φ xmin) * V := by rwa [hint_exp] at hle
    nlinarith
  · obtain ⟨xmax, hmax, _⟩ := sSup_range_eq_max φ
    by_contra hall
    push Not at hall
    have hneg : φ xmax < 0 := hall xmax
    have hgt1 : 1 < Real.exp (-t * φ xmax) := by
      rw [Real.one_lt_exp_iff]; nlinarith
    have hge : Real.exp (-t * φ xmax) * V ≤
        ∫ x : KahlerSpace hσ₁, Real.exp (-t * φ x.ofWithMetric) ∂kahlerVolume hσ₁ := by
      calc Real.exp (-t * φ xmax) * V
          = ∫ _ : KahlerSpace hσ₁, Real.exp (-t * φ xmax) ∂kahlerVolume hσ₁ := by
            rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x : KahlerSpace hσ₁, Real.exp (-t * φ x.ofWithMetric) ∂kahlerVolume hσ₁ :=
            integral_mono (integrable_const _) hexp_int fun x ↦
              Real.exp_le_exp.mpr (by nlinarith [hmax x.ofWithMetric])
    have : Real.exp (-t * φ xmax) * V ≤ V := by rwa [hint_exp] at hge
    nlinarith

/-- Elementary Jensen bound along the continuity path: for `t > 0`, `∫_{τ} φ dV_τ ≤ 0`. -/
theorem integral_le_zero_of_continuity_mongeAmpere [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {t : ℝ} (ht : 0 < t) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) :
    ∫ x : KahlerSpace hτ, φ x.ofWithMetric ∂kahlerVolume hτ ≤ 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hφ_cont : Continuous (fun x : KahlerSpace hτ ↦ φ x.ofWithMetric) :=
    φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric
  have hφ_int : Integrable (fun x : KahlerSpace hτ ↦ φ x.ofWithMetric) (kahlerVolume hτ) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_cont : Continuous (fun x : M ↦ Real.exp (t * φ x)) :=
    Real.continuous_exp.comp (continuous_const.mul φ.contMDiff.continuous)
  have hexp_int : Integrable (fun x : KahlerSpace hτ ↦ Real.exp (t * φ x.ofWithMetric))
      (kahlerVolume hτ) :=
    (hexp_cont.comp WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp_eq : ∫ x : KahlerSpace hτ, Real.exp (t * φ x.ofWithMetric) ∂kahlerVolume hτ =
      (kahlerVolume hσ₁).real univ := by
    rw [integral_withMetric_eq_integral_volumeRatioFun_mul hσ₁ hτ hn hexp_cont]
    have hpt : ∀ x : KahlerSpace hσ₁,
        volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x.ofWithMetric *
          Real.exp (t * φ x.ofWithMetric) = 1 := fun x ↦ by
      rw [hMA x.ofWithMetric, ← Real.exp_add, show -t * φ x.ofWithMetric + t * φ x.ofWithMetric = 0
        by ring, Real.exp_zero]
    simp_rw [hpt, integral_const, smul_eq_mul, mul_one]
  have hle : ∫ x : KahlerSpace hτ, (t * φ x.ofWithMetric + 1) ∂kahlerVolume hτ ≤
      ∫ x : KahlerSpace hτ, Real.exp (t * φ x.ofWithMetric) ∂kahlerVolume hτ :=
    integral_mono ((hφ_int.const_mul t).add (integrable_const 1)) hexp_int fun x ↦
      Real.add_one_le_exp (t * φ x.ofWithMetric)
  rw [integral_add (hφ_int.const_mul t) (integrable_const 1), integral_const_mul, integral_const,
    smul_eq_mul, mul_one, kahlerVolume_eq_of_perturbedForm hσ₁ hn φ hτ, hexp_eq] at hle
  nlinarith

/-- Explicit integral formula for `I_{σ₁}(0, φ)`:
`σ₁.archimedeanAubinI hn 0 φ = ∫_{σ₁} φ dV_{σ₁} - ∫_τ φ dV_τ`. -/
theorem archimedeanAubinI_zero_eq_sub_integral [CompactSpace M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E) :
    σ₁.archimedeanAubinI hn 0 φ =
      ∫ x : KahlerSpace hσ₁, φ x.ofWithMetric ∂kahlerVolume hσ₁ -
        ∫ x : KahlerSpace hτ, φ x.ofWithMetric ∂kahlerVolume hτ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [SmoothTwoForm.archimedeanAubinI_def, SmoothTwoForm.perturbedForm_zero, zero_sub,
    ← integralTopForm_funSMul_volumeForm_eq_integral_withMetric hσ₁ hn φ,
    ← integralTopForm_funSMul_volumeForm_eq_integral_withMetric hτ hn φ]
  set o := complexOrientationFin E M hn
  have hform : (n.factorial : ℝ)⁻¹ •
        (SmoothForm.funSMulₗ (-φ) ((σ₁.perturbedForm φ).wedgePow n - σ₁.wedgePow n)).1 =
      (SmoothForm.funSMulₗ φ (σ₁.volumeForm n)).1 -
        (SmoothForm.funSMulₗ φ ((σ₁.perturbedForm φ).volumeForm n)).1 := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, SmoothForm.coe_funSMulₗ, ContMDiffMap.coe_neg,
      Pi.neg_apply, Submodule.coe_sub, SmoothForm.wedgePow_apply, SmoothTwoForm.volumeForm_apply]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      smul_eq_mul]
    ring
  rw [← integralTopForm_smul, hform]
  exact integralTopForm_sub_compact o

/-- Uniform upper bound on `sSup (Set.range φ)` for all `t > 0` under bounded `J_{σ₁}(0, φ)`. -/
theorem exists_sSup_bound_of_continuity_mongeAmpere [CompactSpace M] [ConnectedSpace M]
    [Nonempty M] [T2Space M] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (B_J : ℝ) :
    ∃ B_top : ℝ, 0 < B_top ∧
      ∀ (t : ℝ), 0 < t →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (_hτ : (σ₁.perturbedForm φ).IsKahler E),
          (∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          σ₁.archimedeanAubinJ hn 0 φ ≤ B_J →
          sSup (Set.range φ) ≤ B_top := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : Nonempty (KahlerSpace hσ₁) :=
    Nonempty.map (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric) inferInstance
  obtain ⟨C_Green, hCG, hgreen⟩ := exists_sSup_sub_avg_le_of_isKahler hσ₁
  set V := riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ₁)
  have hV : 0 < V := riemannianTotalVolume_pos
  set B_top := V⁻¹ * (((n : ℝ) + 1) * max B_J 0) + C_Green
  have hBtop_pos : 0 < B_top := by
    have hnn : 0 ≤ V⁻¹ * (((n : ℝ) + 1) * max B_J 0) := by positivity
    linarith
  refine ⟨B_top, hBtop_pos, fun t ht φ hτ hMA hJ ↦ ?_⟩
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ₁.kahlerPotentials :=
    (hσ₁.isKahler_perturbedForm_iff 0).mp (by rwa [SmoothTwoForm.perturbedForm_zero])
  have hφ_mem : φ ∈ σ₁.kahlerPotentials := (hσ₁.isKahler_perturbedForm_iff φ).mp hτ
  have hIJ := SmoothTwoForm.one_div_succ_mul_archimedeanAubinI_le_archimedeanAubinJ
    hσ₁.isClosed hσ₁.invariant hn (isArchimedeanVerticallySemipositive_kahlerPotentials hσ₁ hn)
    h0_mem hφ_mem
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hI_le : σ₁.archimedeanAubinI hn 0 φ ≤ ((n : ℝ) + 1) * max B_J 0 := by
    have h1 : σ₁.archimedeanAubinI hn 0 φ ≤ ((n : ℝ) + 1) * σ₁.archimedeanAubinJ hn 0 φ := by
      have hmul := mul_le_mul_of_nonneg_left hIJ hn1_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn1_pos.ne', one_mul] at hmul
    exact h1.trans (mul_le_mul_of_nonneg_left (hJ.trans (le_max_left B_J 0)) hn1_pos.le)
  have hτ_le := integral_le_zero_of_continuity_mongeAmpere hσ₁ hn ht φ hτ hMA
  have hI_eq := archimedeanAubinI_zero_eq_sub_integral hσ₁ hn φ hτ
  have havg_le : V⁻¹ * ∫ x : KahlerSpace hσ₁, φ x.ofWithMetric ∂kahlerVolume hσ₁ ≤
      V⁻¹ * (((n : ℝ) + 1) * max B_J 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hV.le)
  have hsup_sub := hgreen φ hφ_mem
  dsimp only [B_top]
  linarith

/-! ### 2. Ricci curvature lower bounds on `KahlerSpace hσ₁` and `KahlerSpace hτ` -/

private theorem leviCivitaConnection_ricciTensor_kahlerSpace_eq [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : T2Space (KahlerSpace hσ) :=
      (WithMetric.homeomorph hσ.toContMDiffRiemannianMetric).isEmbedding.t2Space
    ∀ (x₀ : M) (w : TangentSpace 𝓘(ℝ, E) x₀),
      (leviCivitaConnection 𝓘(ℝ, E) (KahlerSpace hσ)).ricciTensor
          (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x₀) w w =
        hσ.ricciTensor x₀ w w := by
  intro _ _ x₀ w
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E)
      (WithMetric.ofWithMetric : KahlerSpace hσ → M) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [← WithMetric.coe_diffeomorph (g := g) ∞]
        exact (WithMetric.diffeomorph g ∞).isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y a b ↦ by rw [WithMetric.inner_def]; rfl }
  rw [hσ.ricciTensor_eq_leviCivitaConnection x₀ w w]
  let w' : TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric g x₀) := w
  have h := hisom.ricciTensor_mfderiv (WithMetric.toWithMetric g x₀) w' w'
  rw [WithMetric.mfderiv_ofWithMetric_apply] at h
  exact h.symm

private theorem ricciTensor_ge_on_kahlerSpace_of_KE [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : T2Space (KahlerSpace hσ₁) :=
      (WithMetric.homeomorph hσ₁.toContMDiffRiemannianMetric).isEmbedding.t2Space
    ∀ (x : KahlerSpace hσ₁) (w : TangentSpace 𝓘(ℝ, E) x),
      ‖w‖ ^ 2 ≤ (leviCivitaConnection 𝓘(ℝ, E) (KahlerSpace hσ₁)).ricciTensor x w w := by
  intro _ _ x w
  rcases x with ⟨x₀⟩
  have hR := (isKahlerEinstein_iff_ricciTensor_eq hσ₁ 1).mp hKE₁ x₀ w w
  rw [one_mul] at hR
  have hnorm : ‖w‖ ^ 2 = hσ₁.toContMDiffRiemannianMetric.inner x₀ w w := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
  rw [leviCivitaConnection_ricciTensor_kahlerSpace_eq hσ₁ x₀ w, hR, hnorm]

private theorem ricciTensor_ge_on_kahlerSpace_of_continuity [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {t : ℝ} (ht1 : t ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : T2Space (KahlerSpace hτ) :=
      (WithMetric.homeomorph hτ.toContMDiffRiemannianMetric).isEmbedding.t2Space
    ∀ (x : KahlerSpace hτ) (w : TangentSpace 𝓘(ℝ, E) x),
      t * ‖w‖ ^ 2 ≤ (leviCivitaConnection 𝓘(ℝ, E) (KahlerSpace hτ)).ricciTensor x w w := by
  intro _ _ x w
  rcases x with ⟨x₀⟩
  have hφ_mem : φ ∈ σ₁.kahlerPotentials := (hσ₁.isKahler_perturbedForm_iff φ).mp hτ
  have hricF : hτ.ricciForm = t • σ₁.perturbedForm φ + (1 - t) • σ₁ :=
    ricciForm_of_continuity_mongeAmpere hσ₁ hn hKE₁ hφ_mem hMA
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let w₀ : TangentSpace 𝓘(ℝ, E) x₀ := w
  have heval := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.eval₂ x₀ w₀ (J x₀ w₀)) hricF
  rw [hτ.ricciForm_eval₂, hτ.ricciTensor_apply_apply, SmoothBundleForm.eval₂_add,
    SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul,
    ← hτ.toContMDiffRiemannianMetric_inner, ← hσ₁.toContMDiffRiemannianMetric_inner] at heval
  have hσ₁_nn : 0 ≤ hσ₁.toContMDiffRiemannianMetric.inner x₀ w₀ w₀ := by
    let y₁ : KahlerSpace hσ₁ := WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x₀
    let w₁ : TangentSpace 𝓘(ℝ, E) y₁ := w₀
    have hnn : 0 ≤ ⟪w₁, w₁⟫_ℝ := real_inner_self_nonneg
    rwa [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply] at hnn
  have hnorm : ‖w‖ ^ 2 = hτ.toContMDiffRiemannianMetric.inner x₀ w₀ w₀ := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
  rw [leviCivitaConnection_ricciTensor_kahlerSpace_eq hτ x₀ w₀, heval, hnorm]
  nlinarith

/-! ### 3. Weighted Stokes energy inequality for Regime 1 (Moser Version 2) -/

private def smoothRpowOfPos (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hu_pos : ∀ x, 0 < u x)
    (α : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ u x ^ α, fun x ↦
    (contMDiffAt_iff_contDiffAt.mpr
      (Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne')).comp x (u.contMDiff x)⟩

omit [FiniteDimensional ℂ E] in
private theorem mextDeriv_ofFunction_smoothRpow (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hu_pos : ∀ x, 0 < u x) (α : ℝ) :
    mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (smoothRpowOfPos u hu_pos α)) =
      SmoothForm.funSMulₗ (α • smoothRpowOfPos u hu_pos (α - 1))
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) := by
  ext x v
  have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * u x ^ (α - 1)) (u x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')
  have h1 := mextDeriv_ofFunction_comp_of_hasDerivAt (I := 𝓘(ℝ, E)) (f := u)
    (u.contMDiff.mdifferentiableAt (by simp)) hderiv
  simp only [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, SmoothForm.coe_ofFunction,
    ContMDiffMap.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h1v := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ ↦ A v) h1
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1v
  exact h1v

private theorem stokes_rpow_wedge [CompactSpace M] [T2Space M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {φ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hu_pos : ∀ x, 0 < u x)
    (hdd_u : realIDelDelBar E u = -realIDelDelBar E φ) (q : ℝ)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)} (hΘ : Θ.IsClosed) :
    integralTopForm (complexOrientationFin E M hm)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge
            (SmoothForm.funSMulₗ ((q - 1) • smoothRpowOfPos u hu_pos (q - 2))
              (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
                (realHalfDC E u))) Θ)).1 =
      integralTopForm (complexOrientationFin E M hm)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge
            (SmoothForm.funSMulₗ (smoothRpowOfPos u hu_pos (q - 1))
              (realIDelDelBar E φ)) Θ)).1 := by
  set o := complexOrientationFin E M hm
  set fq := smoothRpowOfPos u hu_pos (q - 1)
  set gq : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (q - 1) • smoothRpowOfPos u hu_pos (q - 2)
  set W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  have hdfq_wedge :
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction fq)) (realHalfDC E u) =
        SmoothForm.funSMulₗ gq W₁ := by
    have hsub : q - 1 - 1 = q - 2 := by ring
    ext x v
    have h1 := mextDeriv_ofFunction_smoothRpow u hu_pos (q - 1)
    rw [hsub] at h1
    rw [h1]
    change formAt (SmoothForm.wedge
        (SmoothForm.funSMulₗ gq (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)))
        (realHalfDC E u)) x v = formAt (SmoothForm.funSMulₗ gq W₁) x v
    rw [formAt_wedge, formAt_funSMul, formAt_funSMul, formAt_wedge,
      ContinuousAlternatingMap.wedge_smul_left]
  have hex : SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) Θ +
      SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E u)) Θ ∈
      exactForms 𝓘(ℝ, E) M (2 + 2 * m) := by
    rw [← LinearMap.map_add₂, ← hdfq_wedge, ← funSMul_realHalfDC_mextDeriv fq u]
    exact SmoothForm.wedge_mem_exactForms_of_left_mem
      (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
      ((mem_closedForms 𝓘(ℝ, E) Θ).mpr (Θ.isClosed_def.mp hΘ))
  have hcast_ex : L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) Θ) +
      L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E u)) Θ) ∈
      exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
    rw [← map_add]; exact cast_mem_exactForms _ hex
  have hint_ex := integralTopForm_eq_zero_of_mem_exactForms (by omega) o hcast_ex
  have hsum_int : integralTopForm o (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) Θ)).1 +
      integralTopForm o
        (L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E u)) Θ)).1 = 0 := by
    rw [← integralTopForm_add_of_compactSpace o
      ((L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) Θ)).isSmoothForm.of_le bot_le)
      ((L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E u))
        Θ)).isSmoothForm.of_le bot_le), ← Submodule.coe_add, hint_ex]
  have hneg : L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E u)) Θ) =
      -L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E φ)) Θ) := by
    rw [hdd_u, map_neg, LinearMap.map_neg₂, map_neg]
  rw [hneg, Submodule.coe_neg] at hsum_int
  have hneg_int : integralTopForm o
      (-(L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E φ)) Θ)).1) =
      -integralTopForm o
        (L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E φ)) Θ)).1 := by
    rw [← neg_one_smul ℝ _, integralTopForm_smul, neg_one_mul]
  rw [hneg_int] at hsum_int
  linarith

private theorem integralTopForm_rpow_wedge_last [CompactSpace M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) {u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hu_pos : ∀ x, 0 < u x) (q : ℝ) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    integralTopForm (complexOrientationFin E M hm)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge
            (SmoothForm.funSMulₗ ((q - 1) • smoothRpowOfPos u hu_pos (q - 2))
              (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
                (realHalfDC E u))) (σ₁.wedgePow m))).1 =
      (m.factorial : ℝ) * (2⁻¹ : ℝ) * (q - 1) *
        ∫ x : KahlerSpace hσ₁,
          u x.ofWithMetric ^ (q - 2) *
            ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂kahlerVolume hσ₁ := by
  intro _
  set gq : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (q - 1) • smoothRpowOfPos u hu_pos (q - 2)
  set W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  have hfun : (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (σ₁.wedgePow m))).1 =
      fun x : M ↦ (gq x * ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
        ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)‖ ^ 2)) •
        (σ₁.volumeForm (m + 1)).1 x := by
    funext x
    have h1 : (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (σ₁.wedgePow m))).1 x =
        gq x • (L (SmoothForm.wedge W₁ (σ₁.wedgePow m))).1 x := by
      ext v
      let v' : Fin (2 * (m + 1)) → E := v
      change formAt (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (σ₁.wedgePow m))) x v' =
        gq x * formAt (L (SmoothForm.wedge W₁ (σ₁.wedgePow m))) x v'
      dsimp only [L]
      simp only [formAt_cast_apply, formAt_wedge, formAt_funSMul,
        ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
    rw [h1, wedge_du_realHalfDC_wedgePow_eq hm hσ₁ u x, smul_smul]
  have hcont : Continuous (fun x : M ↦ gq x * ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
      ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)‖ ^ 2)) := by
    have hnorm : Continuous (fun y : KahlerSpace hσ₁ ↦
        ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
      Manifold.continuous_norm_sq_mgradient
        ((u.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp))
    exact gq.contMDiff.continuous.mul (continuous_const.mul
      (hnorm.comp WithMetric.continuous_toWithMetric))
  rw [hfun, integralTopForm_smul_volumeForm_eq_integral_withMetric hσ₁ hm hcont]
  have hrew : (fun x : KahlerSpace hσ₁ ↦
        gq x.ofWithMetric * ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
          ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x.ofWithMetric)‖ ^ 2)) =
      fun x : KahlerSpace hσ₁ ↦
        ((m.factorial : ℝ) * (2⁻¹ : ℝ) * (q - 1)) *
          (u x.ofWithMetric ^ (q - 2) *
            ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x‖ ^ 2) := by
    funext x
    rcases x with ⟨x₀⟩
    change ((q - 1) * u x₀ ^ (q - 2)) * ((m.factorial : ℝ) * (2⁻¹ : ℝ) * _) = _
    ring
  rw [hrew, integral_const_mul]

private theorem integralTopForm_rpow_rhs_le [CompactSpace M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) {t : ℝ}
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hm x = Real.exp (-t * φ x))
    {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf_nn : ∀ x, 0 ≤ f x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ((m + 1).factorial : ℝ)⁻¹ *
        integralTopForm (complexOrientationFin E M hm)
          (SmoothForm.funSMulₗ f
            ((σ₁.perturbedForm φ).wedgePow (m + 1) - σ₁.wedgePow (m + 1))).1 ≤
      ∫ x : KahlerSpace hσ₁, f x.ofWithMetric * Real.exp (-t * φ x.ofWithMetric)
        ∂kahlerVolume hσ₁ := by
  intro _
  set τ := σ₁.perturbedForm φ
  set o := complexOrientationFin E M hm
  have hform : ((m + 1).factorial : ℝ)⁻¹ •
        (SmoothForm.funSMulₗ f (τ.wedgePow (m + 1) - σ₁.wedgePow (m + 1))).1 =
      (SmoothForm.funSMulₗ f (τ.volumeForm (m + 1))).1 -
        (SmoothForm.funSMulₗ f (σ₁.volumeForm (m + 1))).1 := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, SmoothForm.coe_funSMulₗ, Submodule.coe_sub,
      SmoothForm.wedgePow_apply, SmoothTwoForm.volumeForm_apply]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
    ring
  rw [← integralTopForm_smul, hform, integralTopForm_sub_compact o,
    integralTopForm_funSMul_volumeForm_eq_integral_withMetric hτ hm f,
    integralTopForm_funSMul_volumeForm_eq_integral_withMetric hσ₁ hm f,
    integral_withMetric_eq_integral_volumeRatioFun_mul hσ₁ hτ hm f.contMDiff.continuous]
  have hnn_sub : 0 ≤ ∫ x : KahlerSpace hσ₁, f x.ofWithMetric ∂kahlerVolume hσ₁ :=
    integral_nonneg fun x ↦ hf_nn x.ofWithMetric
  have hrew : ∫ x : KahlerSpace hσ₁,
        volumeRatioFun σ₁ τ hm x.ofWithMetric * f x.ofWithMetric ∂kahlerVolume hσ₁ =
      ∫ x : KahlerSpace hσ₁, f x.ofWithMetric * Real.exp (-t * φ x.ofWithMetric)
        ∂kahlerVolume hσ₁ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hMA x.ofWithMetric, mul_comm]
  linarith

/-- Stokes energy inequality for `u = c - φ ≥ 1` on `KahlerSpace hσ₁`:
`(1 / (2 n)) * (q - 1) * ∫ u^{q-2} ‖∇_{σ₁} u‖² dV_{σ₁} ≤ ∫ u^{q-1} exp(-t φ) dV_{σ₁}`. -/
private theorem weighted_dirichlet_le_of_continuity_mongeAmpere [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) {t : ℝ}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hm x = Real.exp (-t * φ x))
    {c : ℝ} (hc : ∀ x, 1 ≤ c - φ x) {q : ℝ} (hq : 2 ≤ q) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    (2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1) *
        ∫ x : KahlerSpace hσ₁,
          (c - φ x.ofWithMetric) ^ (q - 2) *
            ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric)
              x‖ ^ 2 ∂kahlerVolume hσ₁ ≤
      ∫ x : KahlerSpace hσ₁,
        (c - φ x.ofWithMetric) ^ (q - 1) * Real.exp (-t * φ x.ofWithMetric)
        ∂kahlerVolume hσ₁ := by
  intro _
  set τ := σ₁.perturbedForm φ
  set u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const c - φ
  have hu_pos : ∀ x : M, 0 < u x := fun x ↦ by
    change 0 < c - φ x; linarith [hc x]
  have hdd_u : realIDelDelBar E u = -realIDelDelBar E φ := by
    change realIDelDelBar E (ContMDiffMap.const c - φ) = -realIDelDelBar E φ
    rw [map_sub, realIDelDelBar_const, zero_sub]
  set fq := smoothRpowOfPos u hu_pos (q - 1)
  set gq : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (q - 1) • smoothRpowOfPos u hu_pos (q - 2)
  have hgq_nn : ∀ x : M, 0 ≤ gq x := fun x ↦
    mul_nonneg (by linarith) (Real.rpow_nonneg (hu_pos x).le _)
  set o := complexOrientationFin E M hm
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  let W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  let Θ (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    SmoothTwoForm.wedgeProd (fun i : Fin m ↦ if i.val < k.val then σ₁ else τ)
  have hΘ_closed (k : Fin (m + 1)) : (Θ k).IsClosed :=
    SmoothTwoForm.wedgeProd_isClosed fun i ↦ by
      split_ifs
      · exact hσ₁.isClosed
      · exact hτ.isClosed
  let rhsTerm (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
    L (SmoothForm.wedge (SmoothForm.funSMulₗ fq (realIDelDelBar E φ)) (Θ k))
  have hsum_eq :
      ∑ k : Fin (m + 1),
          integralTopForm o (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (Θ k))).1 =
        integralTopForm o
          (SmoothForm.funSMulₗ fq (τ.wedgePow (m + 1) - σ₁.wedgePow (m + 1))).1 := by
    have hcoef : SmoothForm.funSMulₗ fq (τ.wedgePow (m + 1) - σ₁.wedgePow (m + 1)) =
        ∑ k : Fin (m + 1), rhsTerm k := by
      rw [telescoping_wedgePow_sub φ, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext x v
      let v' : Fin (2 * (m + 1)) → E := v
      change formAt (SmoothForm.funSMulₗ fq (L (SmoothForm.wedge (realIDelDelBar E φ) (Θ k)))) x
          v' = formAt (rhsTerm k) x v'
      rw [formAt_funSMul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        formAt_cast_apply, formAt_wedge]
      dsimp only [rhsTerm]
      rw [formAt_cast_apply, formAt_wedge, formAt_funSMul,
        ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hcoef]
    have hcoe_sum : (∑ k : Fin (m + 1), rhsTerm k).1 = ∑ k : Fin (m + 1), (rhsTerm k).1 :=
      map_sum (Submodule.subtype _) rhsTerm Finset.univ
    rw [hcoe_sum]
    let b_ref : Module.Basis (Fin (2 * (m + 1))) ℝ E :=
      unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hm)
    rw [integralTopForm_sum o (fun k ↦ (rhsTerm k).1) Finset.univ (fun k _ ↦
      ((rhsTerm k).isSmoothForm.of_le bot_le).integrableTopForm
        (isClosed_tsupport _).isCompact b_ref)]
    exact Finset.sum_congr rfl fun k _ ↦ stokes_rpow_wedge hm hu_pos hdd_u q (hΘ_closed k)
  have hterm_nn (k : Fin (m + 1)) :
      0 ≤ integralTopForm o (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (Θ k))).1 := by
    have : NeZero (2 * (m + 1)) := ⟨by omega⟩
    refine integralTopForm_nonneg o fun x b hb ↦ ?_
    have hpt : (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (Θ k))).1 x b =
        gq x * (L (SmoothForm.wedge W₁ (Θ k))).1 x b := by
      let b' : Fin (2 * (m + 1)) → E := b
      change formAt (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (Θ k))) x b' =
        gq x * formAt (L (SmoothForm.wedge W₁ (Θ k))) x b'
      dsimp only [L]
      simp only [formAt_cast_apply, formAt_wedge, formAt_funSMul,
        ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
    rw [hpt]
    exact mul_nonneg (hgq_nn x) (wedge_du_realHalfDC_wedgeProd_nonneg hm u
      (fun i : Fin m ↦ if i.val < k.val then σ₁ else τ)
      (fun i ↦ by
        split_ifs
        · exact hσ₁
        · exact hτ) x b hb)
  have hsingle : integralTopForm o
        (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁) (Θ (Fin.last m)))).1 ≤
      integralTopForm o (SmoothForm.funSMulₗ fq (τ.wedgePow (m + 1) - σ₁.wedgePow (m + 1))).1 := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ (Fin.last m))
  have hΘ_last : Θ (Fin.last m) = σ₁.wedgePow m := by
    have hall : (fun i : Fin m ↦ if i.val < (Fin.last m).val then σ₁ else τ) = fun _ ↦ σ₁ :=
      funext fun i ↦ by simp [i.isLt]
    dsimp only [Θ]; rw [hall, SmoothTwoForm.wedgeProd_const]
  have hfac_inv : ((m + 1).factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * (2⁻¹ : ℝ) * (q - 1)) =
      (2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [h1, h2]
  have hlast := integralTopForm_rpow_wedge_last hσ₁ hm hu_pos q
  have hrhs := integralTopForm_rpow_rhs_le hσ₁ hm hτ hMA (f := fq)
    (fun x ↦ Real.rpow_nonneg (hu_pos x).le _)
  have hu_comp : (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) = u ∘ WithMetric.ofWithMetric :=
    rfl
  calc (2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1) * _
      = ((m + 1).factorial : ℝ)⁻¹ *
          integralTopForm o (L (SmoothForm.wedge (SmoothForm.funSMulₗ gq W₁)
            (Θ (Fin.last m)))).1 := by
        rw [hΘ_last, hlast, ← mul_assoc, hfac_inv, hu_comp]; rfl
    _ ≤ ((m + 1).factorial : ℝ)⁻¹ *
          integralTopForm o
            (SmoothForm.funSMulₗ fq (τ.wedgePow (m + 1) - σ₁.wedgePow (m + 1))).1 :=
        mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ _ := hrhs

/-- **Weighted energy inequality** for `u = c - φ ≥ 1` on `KahlerSpace hσ₁`:
for every `q ≥ 2`, `∫ ‖∇_{σ₁} (u^{q/2})‖² dV_{σ₁} ≤ n * q * ∫ u^{q-1} * exp(-t φ) dV_{σ₁}`. -/
private theorem weighted_energy_of_continuity_mongeAmpere [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) {t : ℝ}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ₁.perturbedForm φ).IsKahler E)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hm x = Real.exp (-t * φ x))
    {c : ℝ} (hc : ∀ x, 1 ≤ c - φ x) {q : ℝ} (hq : 2 ≤ q) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ∫ x : KahlerSpace hσ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ (c - φ y.ofWithMetric) ^ (q / 2))
          x‖ ^ 2 ∂kahlerVolume hσ₁ ≤
      ((m + 1 : ℕ) : ℝ) * q *
        ∫ x : KahlerSpace hσ₁,
          (c - φ x.ofWithMetric) ^ (q - 1) * Real.exp (-t * φ x.ofWithMetric)
          ∂kahlerVolume hσ₁ := by
  intro _
  set u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const c - φ
  have hu_pos : ∀ x : M, 0 < u x := fun x ↦ by
    change 0 < c - φ x; linarith [hc x]
  have hmain_le := weighted_dirichlet_le_of_continuity_mongeAmpere hσ₁ hm φ hτ hMA hc hq
  have hgrad_rpow : ∀ x : KahlerSpace hσ₁,
      ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ (c - φ y.ofWithMetric) ^ (q / 2))
          x‖ ^ 2 =
        (q ^ 2 / 4) * ((c - φ x.ofWithMetric) ^ (q - 2) *
          ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x‖ ^ 2) :=
    fun x ↦ by
      have hu_cmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1
          (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) :=
        (contMDiff_const.sub (φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric)).of_le (by simp)
      have hgrad_eq : Manifold.mgradient 𝓘(ℝ, E)
            (fun y : KahlerSpace hσ₁ ↦ (c - φ y.ofWithMetric) ^ (q / 2)) x =
          ((q / 2) * (c - φ x.ofWithMetric) ^ (q / 2 - 1)) •
            Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x := by
        refine ext_inner_right ℝ fun v ↦ ?_
        have hpos : 0 < c - φ x.ofWithMetric := hu_pos x.ofWithMetric
        have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ (q / 2))
            ((q / 2) * (c - φ x.ofWithMetric) ^ (q / 2 - 1)) (c - φ x.ofWithMetric) :=
          Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
        have hu_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
            (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x :=
          hu_cmd.mdifferentiable (by simp) x
        have hfun_eq : (fun y : KahlerSpace hσ₁ ↦ (c - φ y.ofWithMetric) ^ (q / 2)) =
            (fun s : ℝ ↦ s ^ (q / 2)) ∘ (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) := rfl
        have hcomp := mvfderiv_comp_apply_of_differentiableAt
          (g := fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) hderiv.differentiableAt hu_diff v
        rw [hfun_eq, Manifold.inner_mgradient, real_inner_smul_left, Manifold.inner_mgradient,
          hcomp, hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          mul_comm]
      rw [hgrad_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        ← Real.rpow_natCast ((c - φ x.ofWithMetric) ^ (q / 2 - 1)),
        ← Real.rpow_mul (show 0 ≤ c - φ x.ofWithMetric by linarith [hc x.ofWithMetric]),
        show (q / 2 - 1) * (2 : ℕ) = q - 2 by push_cast; ring]
      ring
  simp_rw [hgrad_rpow, integral_const_mul]
  have hint_nn : 0 ≤ ∫ x : KahlerSpace hσ₁,
      (c - φ x.ofWithMetric) ^ (q - 2) *
        ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x‖ ^ 2
      ∂kahlerVolume hσ₁ :=
    integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (hu_pos x.ofWithMetric).le _) (sq_nonneg _)
  have hcoeff : q ^ 2 / 4 ≤ ((m + 1 : ℕ) : ℝ) * q * ((2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1)) := by
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) * q * ((2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1)) =
      q * (q - 1) / 2 by field_simp [hm1.ne']]
    linarith [show 0 ≤ q * (q - 2) by nlinarith]
  calc (q ^ 2 / 4) * ∫ x : KahlerSpace hσ₁,
          (c - φ x.ofWithMetric) ^ (q - 2) *
            ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x‖ ^ 2
          ∂kahlerVolume hσ₁
      ≤ (((m + 1 : ℕ) : ℝ) * q * ((2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1))) *
          ∫ x : KahlerSpace hσ₁,
            (c - φ x.ofWithMetric) ^ (q - 2) *
              ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x‖ ^ 2
              ∂kahlerVolume hσ₁ :=
        mul_le_mul_of_nonneg_right hcoeff hint_nn
    _ = ((m + 1 : ℕ) : ℝ) * q * ((2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (q - 1) *
          ∫ x : KahlerSpace hσ₁,
            (c - φ x.ofWithMetric) ^ (q - 2) *
              ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : KahlerSpace hσ₁ ↦ c - φ y.ofWithMetric) x‖ ^ 2
              ∂kahlerVolume hσ₁) := by ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * q *
          ∫ x : KahlerSpace hσ₁,
            (c - φ x.ofWithMetric) ^ (q - 1) * Real.exp (-t * φ x.ofWithMetric)
            ∂kahlerVolume hσ₁ :=
        mul_le_mul_of_nonneg_left hmain_le (by positivity)

/-! ### 4. Main uniform `C⁰` theorem (two-regime Moser iteration) -/

/-- **Uniform `C⁰` bound along Aubin's continuity path** (Bando–Mabuchi):
on a compact connected Hausdorff complex manifold `M` of complex dimension `n ≥ 1` equipped with
a Kähler–Einstein form `σ₁` (`Ric(σ₁) = σ₁`), there exists a uniform constant `B₀ > 0` depending
only on `(M, σ₁, B_J)` such that every smooth solution `φ` of
`(σ₁ + i∂∂̄ φ)^n = exp(-t φ) σ₁^n` (`0 < t ≤ 1`) with `J_{σ₁}(0, φ) ≤ B_J` satisfies
`|φ x| ≤ B₀` for all `x : M`. -/
theorem exists_uniform_c0_bound_of_continuity_mongeAmpere
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (B_J : ℝ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (_hτ : (σ₁.perturbedForm φ).IsKahler E),
          (∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          σ₁.archimedeanAubinJ hn 0 φ ≤ B_J →
          ∀ x : M, |φ x| ≤ B₀ := by
  by_cases hne : Nonempty M
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ x ↦ (hne ⟨x⟩).elim⟩
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hdim_eq : Module.finrank ℝ E = 2 * (m + 1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]
  have hdim : 2 ≤ Module.finrank ℝ E := by omega
  set d := Module.finrank ℝ E
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have : Nonempty (KahlerSpace hσ₁) :=
    Nonempty.map (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric) hne
  set V := (kahlerVolume hσ₁).real univ
  have hV_eq : V = riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ₁) :=
    (riemannianTotalVolume_def (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ₁)).symm
  have hV : 0 < V := hV_eq ▸ riemannianTotalVolume_pos
  obtain ⟨α, C_Tian, hα, hCT, hTian⟩ := exists_tian_alpha_invariant hσ₁
  obtain ⟨C_Green, hCG, hgreen⟩ := exists_sSup_sub_avg_le_of_isKahler hσ₁
  set B_top := V⁻¹ * ((((m + 1 : ℕ) : ℝ) + 1) * max B_J 0) + C_Green
  have hBtop_pos : 0 < B_top := by
    have : 0 ≤ V⁻¹ * ((((m + 1 : ℕ) : ℝ) + 1) * max B_J 0) := by positivity
    linarith
  set t₀ := α / (2 * (d : ℝ))
  have ht₀ : 0 < t₀ := div_pos hα (by linarith)
  set K₁ := ((d : ℝ) - 1)⁻¹
  have hK₁ : 0 < K₁ := inv_pos.mpr hd1_pos
  set K₂ := t₀ / ((d : ℝ) - 1)
  have hK₂ : 0 < K₂ := div_pos ht₀ hd1_pos
  set M_r := C_Tian ^ (1 / (2 * (d : ℝ)))
  have hMr_pos : 0 < M_r := Real.rpow_pos_of_pos hCT _
  set L₁ := V * (C_Green + 1)
  set L₂ := V * (C_Green + 1) + ((((m + 1 : ℕ) : ℝ) + 1) * max B_J 0)
  set B₁ := Manifold.moserV2Const d (Manifold.sobolevConst d K₁ V) V ((m + 1 : ℕ) : ℝ) M_r * L₁
  set B₂ := Manifold.moserV1Const d K₂ V (2 * ((m + 1 : ℕ) : ℝ)) * L₂
  set B₀ := max B_top (max B₁ B₂)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hBtop_pos (le_max_left _ _)
  refine ⟨B₀, hB₀_pos, fun t ht ht1 φ hτ hMA hJ x ↦ ?_⟩
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ₁.kahlerPotentials :=
    (hσ₁.isKahler_perturbedForm_iff 0).mp (by rwa [SmoothTwoForm.perturbedForm_zero])
  have hφ_mem : φ ∈ σ₁.kahlerPotentials := (hσ₁.isKahler_perturbedForm_iff φ).mp hτ
  obtain ⟨xmax, hmax, hsup_eq⟩ := sSup_range_eq_max φ
  have hle_sup : ∀ y : M, φ y ≤ sSup (Set.range φ) := fun y ↦ hsup_eq ▸ hmax y
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ :=
    exists_le_zero_and_exists_ge_zero_of_continuity_mongeAmpere hσ₁ hn ht φ hτ hMA
  have hsup_nn : 0 ≤ sSup (Set.range φ) := hx₂.trans (hle_sup x₂)
  have hIJ := SmoothTwoForm.one_div_succ_mul_archimedeanAubinI_le_archimedeanAubinJ
    hσ₁.isClosed hσ₁.invariant hn (isArchimedeanVerticallySemipositive_kahlerPotentials hσ₁ hn)
    h0_mem hφ_mem
  have hm2_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1) := by positivity
  have hI_le : σ₁.archimedeanAubinI hn 0 φ ≤ (((m + 1 : ℕ) : ℝ) + 1) * max B_J 0 := by
    have h1 : σ₁.archimedeanAubinI hn 0 φ ≤
        (((m + 1 : ℕ) : ℝ) + 1) * σ₁.archimedeanAubinJ hn 0 φ := by
      have hmul := mul_le_mul_of_nonneg_left hIJ hm2_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hm2_pos.ne', one_mul] at hmul
    exact h1.trans (mul_le_mul_of_nonneg_left (hJ.trans (le_max_left B_J 0)) hm2_pos.le)
  have hτ_le := integral_le_zero_of_continuity_mongeAmpere hσ₁ hn ht φ hτ hMA
  have hI_eq := archimedeanAubinI_zero_eq_sub_integral hσ₁ hn φ hτ
  have hgreen_φ := hgreen φ hφ_mem
  rw [← hV_eq] at hgreen_φ
  have hsup_le_Btop : sSup (Set.range φ) ≤ B_top := by
    have havg_le : V⁻¹ * ∫ y : KahlerSpace hσ₁, φ y.ofWithMetric ∂kahlerVolume hσ₁ ≤
        V⁻¹ * ((((m + 1 : ℕ) : ℝ) + 1) * max B_J 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hV.le)
    dsimp only [B_top]; linarith
  set c := sSup (Set.range φ) + 1
  have hc_ge : ∀ y : M, 1 ≤ c - φ y := fun y ↦ by linarith [hle_sup y]
  have hL1_σ₁ : ∫ y : KahlerSpace hσ₁, (c - φ y.ofWithMetric) ∂kahlerVolume hσ₁ ≤ L₁ := by
    have hφ_cont : Continuous (fun y : KahlerSpace hσ₁ ↦ φ y.ofWithMetric) :=
      φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric
    have hφ_int : Integrable (fun y : KahlerSpace hσ₁ ↦ φ y.ofWithMetric) (kahlerVolume hσ₁) :=
      hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const c) hφ_int, integral_const, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hgreen_φ hV.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hmul
    dsimp only [c, L₁]; linarith
  have hu_bound : c - φ x ≤ max B₁ B₂ := by
    by_cases ht_small : t ≤ t₀
    · -- Regime 1 (`0 < t ≤ t₀`): Moser Version 2 on the fixed metric `KahlerSpace hσ₁`.
      let hhomeo := WithMetric.homeomorph hσ₁.toContMDiffRiemannianMetric
      let _ : T2Space (KahlerSpace hσ₁) := hhomeo.isEmbedding.t2Space
      let _ : T3Space (KahlerSpace hσ₁) := hhomeo.symm.t3Space
      let _ : ConnectedSpace (KahlerSpace hσ₁) :=
        hhomeo.symm.surjective.connectedSpace hhomeo.symm.continuous
      let _ : MetricSpace (KahlerSpace hσ₁) :=
        MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (KahlerSpace hσ₁)
      let _ : IsRiemannianManifold 𝓘(ℝ, E) (KahlerSpace hσ₁) := ⟨fun _ _ ↦ rfl⟩
      have hRic₁ : ∀ (y : KahlerSpace hσ₁) (w : TangentSpace 𝓘(ℝ, E) y),
          ((Module.finrank ℝ E : ℝ) - 1) * K₁ * ‖w‖ ^ 2 ≤
            (leviCivitaConnection 𝓘(ℝ, E) (KahlerSpace hσ₁)).ricciTensor y w w := fun y w ↦ by
        rw [show ((Module.finrank ℝ E : ℝ) - 1) * K₁ = 1 from mul_inv_cancel₀ hd1_pos.ne', one_mul]
        exact ricciTensor_ge_on_kahlerSpace_of_KE hσ₁ hKE₁ y w
      let w : KahlerSpace hσ₁ → ℝ := fun y ↦ Real.exp (-t * φ y.ofWithMetric)
      have hw_cont : Continuous w :=
        Real.continuous_exp.comp (continuous_const.mul
          (φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric))
      have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ (Real.exp_pos _).le
      have hw_Lr : (∫ y : KahlerSpace hσ₁, w y ^ (2 * (d : ℝ)) ∂kahlerVolume hσ₁) ^
          (1 / (2 * (d : ℝ))) ≤ M_r := by
        have hint_w : Integrable (fun y : KahlerSpace hσ₁ ↦ w y ^ (2 * (d : ℝ)))
            (kahlerVolume hσ₁) :=
          (hw_cont.rpow_const fun y ↦ Or.inl (Real.exp_pos _).ne').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_T : Integrable (fun y : KahlerSpace hσ₁ ↦
            Real.exp (-α * (φ y.ofWithMetric - sSup (Set.range φ)))) (kahlerVolume hσ₁) :=
          (Real.continuous_exp.comp (continuous_const.mul
            ((φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric).sub
              continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt : ∀ y : KahlerSpace hσ₁,
            w y ^ (2 * (d : ℝ)) ≤ Real.exp (-α * (φ y.ofWithMetric - sSup (Set.range φ))) :=
          fun y ↦ by
            change (Real.exp (-t * φ y.ofWithMetric)) ^ (2 * (d : ℝ)) ≤ _
            rw [← Real.exp_mul]
            refine Real.exp_le_exp.mpr ?_
            have h2dt : 2 * (d : ℝ) * t ≤ α := by
              have := (le_div_iff₀ (show (0 : ℝ) < 2 * (d : ℝ) by linarith)).mp ht_small
              linarith
            have hdiff : 0 ≤ sSup (Set.range φ) - φ y.ofWithMetric :=
              sub_nonneg.mpr (hle_sup y.ofWithMetric)
            have h1 : 2 * (d : ℝ) * t * (sSup (Set.range φ) - φ y.ofWithMetric) ≤
                α * (sSup (Set.range φ) - φ y.ofWithMetric) :=
              mul_le_mul_of_nonneg_right h2dt hdiff
            have h2 : 0 ≤ 2 * (d : ℝ) * t * sSup (Set.range φ) := by positivity
            linarith
        have hle_CT : ∫ y : KahlerSpace hσ₁, w y ^ (2 * (d : ℝ)) ∂kahlerVolume hσ₁ ≤ C_Tian :=
          (integral_mono hint_w hint_T hpt).trans (hTian φ hφ_mem)
        exact Real.rpow_le_rpow
          (integral_nonneg fun y ↦ Real.rpow_nonneg (hw_nn y) _) hle_CT (by positivity)
      let u₁ : KahlerSpace hσ₁ → ℝ := fun y ↦ c - φ y.ofWithMetric
      have hu₁_cmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u₁ :=
        (contMDiff_const.sub (φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric)).of_le (by simp)
      have hmoser := Manifold.moser_sup_le_of_weighted_energy_of_ricci_ge
        (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ₁) hdim hK₁
        (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) hMr_pos.le hRic₁ hw_cont hw_nn hw_Lr
        hu₁_cmd (fun y ↦ hc_ge y.ofWithMetric)
        (fun q hq ↦ weighted_energy_of_continuity_mongeAmpere hσ₁ hn φ hτ hMA hc_ge hq)
        (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)
      dsimp only [u₁] at hmoser
      have hB₁_le : Manifold.moserV2Const d (Manifold.sobolevConst d K₁ V) V
            ((m + 1 : ℕ) : ℝ) M_r *
            ∫ y : KahlerSpace hσ₁, (c - φ y.ofWithMetric) ∂kahlerVolume hσ₁ ≤ B₁ :=
        mul_le_mul_of_nonneg_left hL1_σ₁ (Manifold.moserV2Const_pos hdim _ _ _ _).le
      exact (hmoser.trans hB₁_le).trans (le_max_left B₁ B₂)
    · -- Regime 2 (`t₀ ≤ t ≤ 1`): Moser Version 1 on the perturbed metric `KahlerSpace hτ`.
      push Not at ht_small
      let hhomeo := WithMetric.homeomorph hτ.toContMDiffRiemannianMetric
      let _ : T2Space (KahlerSpace hτ) := hhomeo.isEmbedding.t2Space
      let _ : T3Space (KahlerSpace hτ) := hhomeo.symm.t3Space
      let _ : ConnectedSpace (KahlerSpace hτ) :=
        hhomeo.symm.surjective.connectedSpace hhomeo.symm.continuous
      let _ : MetricSpace (KahlerSpace hτ) :=
        MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (KahlerSpace hτ)
      let _ : IsRiemannianManifold 𝓘(ℝ, E) (KahlerSpace hτ) := ⟨fun _ _ ↦ rfl⟩
      have hRic₂ : ∀ (y : KahlerSpace hτ) (w : TangentSpace 𝓘(ℝ, E) y),
          ((Module.finrank ℝ E : ℝ) - 1) * K₂ * ‖w‖ ^ 2 ≤
            (leviCivitaConnection 𝓘(ℝ, E) (KahlerSpace hτ)).ricciTensor y w w := fun y w ↦ by
        rw [show ((Module.finrank ℝ E : ℝ) - 1) * K₂ = t₀ from
          mul_div_cancel₀ t₀ hd1_pos.ne']
        exact (mul_le_mul_of_nonneg_right ht_small.le (sq_nonneg _)).trans
          (ricciTensor_ge_on_kahlerSpace_of_continuity hσ₁ hn hKE₁ ht1 φ hτ hMA y w)
      let u₂ : KahlerSpace hτ → ℝ := fun y ↦ c - φ y.ofWithMetric
      have hu₂_cmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u₂ :=
        (contMDiff_const.sub (φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric)).of_le (by simp)
      have hlap_ge : ∀ y : KahlerSpace hτ,
          -(2 * ((m + 1 : ℕ) : ℝ)) ≤ Manifold.laplaceBeltrami 𝓘(ℝ, E) u₂ y := fun y ↦ by
        rcases y with ⟨y₀⟩
        have hu₂_eq : u₂ = (fun _ : KahlerSpace hτ ↦ c) +
            ((fun z : M ↦ -φ z) ∘ WithMetric.ofWithMetric) := by
          funext z; simp [u₂, sub_eq_add_neg]
        have hneg_cmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2
            ((fun z : M ↦ -φ z) ∘ WithMetric.ofWithMetric : KahlerSpace hτ → ℝ) :=
          ((φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric).neg).of_le (by simp)
        rw [hu₂_eq, Manifold.laplaceBeltrami_add 𝓘(ℝ, E) contMDiff_const hneg_cmd _,
          Manifold.laplaceBeltrami_const 𝓘(ℝ, E) c _, zero_add]
        have hkl : Manifold.laplaceBeltrami 𝓘(ℝ, E)
              ((fun z : M ↦ -φ z) ∘ WithMetric.ofWithMetric)
              (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric y₀) =
            kahlerLaplacian hτ (fun z ↦ -φ z) y₀ := rfl
        rw [hkl, kahlerLaplacian_neg_potential_eq_kahlerMetricTrace_sub hσ₁ hn φ hτ y₀]
        linarith [kahlerMetricTrace_nonneg hσ₁ hτ y₀]
      have hL1_τ : ∫ y : KahlerSpace hτ, u₂ y ∂kahlerVolume hτ ≤ L₂ := by
        have hφ_cont : Continuous (fun y : KahlerSpace hτ ↦ φ y.ofWithMetric) :=
          φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric
        have hφ_int : Integrable (fun y : KahlerSpace hτ ↦ φ y.ofWithMetric) (kahlerVolume hτ) :=
          hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        dsimp only [u₂]
        rw [integral_sub (integrable_const c) hφ_int, integral_const, smul_eq_mul,
          kahlerVolume_eq_of_perturbedForm hσ₁ hn φ hτ]
        have hmul := mul_le_mul_of_nonneg_left hgreen_φ hV.le
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hmul
        dsimp only [c, L₂]; linarith [hI_eq, hI_le]
      have hmoser := Manifold.moser_sup_le_of_laplace_ge
        (I := 𝓘(ℝ, E)) (M := KahlerSpace hτ) hdim hK₂
        (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ))
        hRic₂ hu₂_cmd (fun y ↦ hc_ge y.ofWithMetric) hlap_ge
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)
      dsimp only [u₂] at hmoser
      rw [kahlerVolume_eq_of_perturbedForm hσ₁ hn φ hτ] at hmoser
      have hB₂_le : Manifold.moserV1Const d K₂ V (2 * ((m + 1 : ℕ) : ℝ)) *
            ∫ y : KahlerSpace hτ, (c - φ y.ofWithMetric) ∂kahlerVolume hτ ≤ B₂ :=
        mul_le_mul_of_nonneg_left hL1_τ (Manifold.moserV1Const_pos hdim _ _ _).le
      exact (hmoser.trans hB₂_le).trans (le_max_right B₁ B₂)
  rw [abs_le]
  have h1 : φ x ≤ B₀ := (hle_sup x).trans (hsup_le_Btop.trans (le_max_left _ _))
  have h2 : -B₀ ≤ φ x := by
    have hmax_le : max B₁ B₂ ≤ B₀ := le_max_right _ _
    dsimp only [c] at hu_bound
    linarith
  exact ⟨h2, h1⟩

end UniformC0

end BandoMabuchi
end TauCeti
