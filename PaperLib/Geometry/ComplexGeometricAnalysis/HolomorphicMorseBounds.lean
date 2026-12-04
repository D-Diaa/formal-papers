/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.HolomorphicMorse

import Mathlib.Analysis.MeanInequalities
import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Trace-Balancing, AM–GM Monge–Ampère Bounds, and Algebraic Morse Inequalities

Under standard Lean axioms, analytic and algebraic upper bounds complementing
`PaperLib.Geometry.ComplexGeometricAnalysis.HolomorphicMorse`:

1. Laplace trace-balancing (`kahlerTrace_avg_eq_integralTopForm_div`,
   `exists_perturbedForm_kahlerTrace_eq_const`), AM–GM Monge–Ampère bound
   (`morseIntegral_zero_add_le_pow_mul_volume`), and dimension-`1` exactness
   (`eq_smul_of_kahlerTrace_eq_const_dim_one`).
2. Lower-bound mass domination (`abs_prod_le_prod_add_two_mul`,
   `abs_morseTopDensity_le_add_two_smul`) and pointwise weak/strong algebraic Morse inequalities
   (`algebraic_morse_weak_pointwise`, `algebraic_morse_strong_pointwise`).

## Main declarations

* `TauCeti.kahlerTrace_avg_eq_integralTopForm_div`,
  `TauCeti.exists_perturbedForm_kahlerTrace_eq_const`,
  `TauCeti.morseIntegral_zero_add_le_pow_mul_volume`,
  `TauCeti.eq_smul_of_kahlerTrace_eq_const_dim_one`
* `TauCeti.abs_prod_le_prod_add_two_mul`, `TauCeti.abs_morseTopDensity_le_add_two_smul`,
  `TauCeti.algebraic_morse_weak_pointwise`, `TauCeti.algebraic_morse_strong_pointwise`
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure (ofComplexManifold)
open SmoothBundleForm (eval₂_apply eval₂_add eval₂_neg eval₂_swap
  eval₂_add_left eval₂_smul_left eval₂_add_right eval₂_smul_right)

/-! ### Laplace trace-balancing and AM–GM Monge–Ampère bound -/

section TraceBalancing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {β : SmoothTwoForm 𝓘(ℝ, E) M}

private abbrev kahlerMeasure [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hβ : β.IsKahler E) : Measure M :=
  let _ := kahlerRiemannianBundle hβ
  let _ := Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  riemannianVolume 𝓘(ℝ, E) M

private lemma integrable_of_continuous_kahlerMeasure [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hβ : β.IsKahler E) {f : M → ℝ} (hf : Continuous f) :
    Integrable f (kahlerMeasure hβ) := by
  let _ := kahlerRiemannianBundle hβ
  let _ := Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integralTopForm_eq_integral_topFormRatio_kahler [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    let _ := kahlerRiemannianBundle hβ
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    integralTopForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) η.1 =
      ∫ x, topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        η.1 x ∂kahlerMeasure hβ := by
  let _ := kahlerRiemannianBundle hβ
  let _ := Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact integralTopForm_eq_integral_topFormRatio _ (η.isSmoothForm.of_le bot_le)

private lemma kahlerTrace_self (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    kahlerTrace hβ β x = (n : ℝ) := by
  obtain ⟨b, _, hbJ, hβdiag, _, _⟩ := exists_unitaryBasis_isDiag hβ hn hβ.invariant x
  rw [kahlerTrace_eq_sum_unitary hβ hβ.invariant x b hbJ]
  have hterm (i : Fin n) : β.eval₂ x (b (i, 0)) (b (i, 1)) = 1 := by
    rw [eval₂_apply]; simpa only [↓reduceIte, OrthonormalBasis.coe_toBasis] using hβdiag.2.2 i i
  simp_rw [hterm]; simp

private lemma integralTopForm_wedgePow_self_eq [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (β.wedgePow n).1 =
      (n.factorial : ℝ) * ∫ _ : M, (1 : ℝ) ∂kahlerMeasure hβ := by
  have h1 := integralTopForm_funSMul_wedgePow_eq_factorial_mul_integral hβ hn
    (ContMDiffMap.const (1 : ℝ))
  have hfun : (SmoothForm.funSMulₗ (ContMDiffMap.const (1 : ℝ)) (β.wedgePow n)).1 =
      (β.wedgePow n).1 := by
    funext x; rw [SmoothForm.coe_funSMulₗ]; change (1 : ℝ) • _ = _; rw [one_smul]
  have hfn : (fun x : M ↦ (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x) =
      fun _ ↦ (1 : ℝ) := rfl
  simpa only [hfun, hfn] using h1

/-- **Trace-average identity**: `(1/n)(∫ tr_β v₀)/(∫ 1) = (∫ v₀ ∧ β^{n-1})/(∫ β^n)`. -/
theorem kahlerTrace_avg_eq_integralTopForm_div [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {v₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hv₀ : v₀.Invariant (ofComplexManifold E M)) :
    let _ := kahlerRiemannianBundle hβ
    let _ := Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    (n : ℝ)⁻¹ * (∫ x, kahlerTrace hβ v₀ x ∂riemannianVolume 𝓘(ℝ, E) M) /
        (∫ _ : M, (1 : ℝ) ∂riemannianVolume 𝓘(ℝ, E) M) =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge v₀ (β.wedgePow (n - 1)))).1 /
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (β.wedgePow n).1 := by
  dsimp only; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hnum : integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge v₀ (β.wedgePow m))).1 =
      (m.factorial : ℝ) * ∫ x, kahlerTrace hβ v₀ x ∂kahlerMeasure hβ := by
    rw [integralTopForm_eq_integral_topFormRatio_kahler hβ hn]
    have hpt (x : M) := topFormRatio_wedge_wedgePow_eq hβ hn hv₀ x
    dsimp only at hpt; simp_rw [hpt]; exact integral_const_mul _ _
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  change ((m + 1 : ℕ) : ℝ)⁻¹ * (∫ x, kahlerTrace hβ v₀ x ∂kahlerMeasure hβ) /
      (∫ _ : M, (1 : ℝ) ∂kahlerMeasure hβ) = _
  rw [show LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (m + 1 - 1) = 2 * (m + 1))
        (SmoothForm.wedge v₀ (β.wedgePow (m + 1 - 1))) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge v₀ (β.wedgePow m)) from rfl,
    hnum, integralTopForm_wedgePow_self_eq hβ hn,
    show ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; rfl]
  field_simp [hmfac, hne]

/-- **Laplace trace-balancing**: on a compact connected Hausdorff Kähler manifold `(M, β)` of
complex dimension `n ≥ 1`, every `J_M`-invariant `2`-form `v₀` admits `ψ` with
`kahlerTrace hβ (v₀.perturbedForm ψ) x = n * (∫ v₀ ∧ β^{n-1}) / (∫ β^n)`. -/
theorem exists_perturbedForm_kahlerTrace_eq_const [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {v₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hv₀ : v₀.Invariant (ofComplexManifold E M)) :
    let δ := integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge v₀ (β.wedgePow (n - 1)))).1 /
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (β.wedgePow n).1
    ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, kahlerTrace hβ (v₀.perturbedForm ψ) x = (n : ℝ) * δ := by
  intro δ
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hβ
  let _ := Bundle.instIsContMDiffRiemannianBundle hβ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hvol_pos : 0 < ∫ _ : M, (1 : ℝ) ∂kahlerMeasure hβ :=
    (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp <|
      (integralTopForm_wedgePow_self_eq hβ hn) ▸ hβ.mongeAmpereVolume_pos hn hn1
  have htr_eq : (n : ℝ) * δ * (∫ _ : M, (1 : ℝ) ∂kahlerMeasure hβ) =
      ∫ x, kahlerTrace hβ v₀ x ∂kahlerMeasure hβ := by
    dsimp only [δ]; rw [← kahlerTrace_avg_eq_integralTopForm_div hβ hn hn1 hv₀]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hvol_pos.ne']
  let f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨fun x ↦ 2 * ((n : ℝ) * δ - kahlerTrace hβ v₀ x),
      contMDiff_const.mul (contMDiff_const.sub (contMDiff_kahlerTrace hβ v₀))⟩
  have hf_int : ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    change ∫ x, 2 * ((n : ℝ) * δ - kahlerTrace hβ v₀ x) ∂kahlerMeasure hβ = 0
    rw [integral_const_mul, integral_sub
      (integrable_of_continuous_kahlerMeasure hβ continuous_const)
      (integrable_of_continuous_kahlerMeasure hβ (contMDiff_kahlerTrace hβ v₀).continuous),
      show (fun _ : M ↦ (n : ℝ) * δ) = fun _ : M ↦ ((n : ℝ) * δ) * 1 by ext; ring,
      integral_const_mul, htr_eq, sub_self, mul_zero]
  obtain ⟨w, ⟨_, hw_pde⟩, _⟩ :=
    TauCeti.Manifold.existsUnique_smooth_laplaceBeltrami_eq (I := 𝓘(ℝ, E)) f hf_int
  refine ⟨w, fun x ↦ ?_⟩
  rw [SmoothTwoForm.perturbedForm_def, kahlerTrace_add, kahlerTrace_realIDelDelBar hβ w x,
    show TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) w x =
      2 * ((n : ℝ) * δ - kahlerTrace hβ v₀ x) from hw_pde x]; ring

/-- **AM–GM Monge–Ampère bound**: if `kahlerTrace hβ v x = n * δ` and `0 ≤ 1 + δ`, then
`morseIntegral hβ hn (v + β) 0 ≤ (1 + δ)^n * ∫_M β^n`. -/
theorem morseIntegral_zero_add_le_pow_mul_volume [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hβ : β.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {v : SmoothTwoForm 𝓘(ℝ, E) M} (hv : v.Invariant (ofComplexManifold E M))
    {δ : ℝ} (htr : ∀ x : M, kahlerTrace hβ v x = (n : ℝ) * δ) (hδ : 0 ≤ 1 + δ) :
    morseIntegral hβ hn (v + β) 0 ≤
      (1 + δ) ^ n * integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (β.wedgePow n).1 := by
  have hpt : ∀ x ∈ morseIndexSet E (v + β) 0,
      morseTopDensity hβ hn (v + β) x ≤ (n.factorial : ℝ) * (1 + δ) ^ n := by
    let _ := kahlerRiemannianBundle hβ; intro x hx
    obtain ⟨b, lam, hbJ, _, hdiag, hor⟩ := exists_unitaryBasis_isDiag hβ hn (hv.add hβ.invariant) x
    rw [morseTopDensity_eq_factorial_mul_prod hβ hn b (by simpa using hdiag) hor]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have ⟨hne, hcard0⟩ := (mem_morseIndexSet_iff_eigenvalues hn b.toBasis hbJ hdiag 0).mp hx
    have hlam_pos (i : Fin n) : 0 < lam i := (lt_or_gt_of_ne (hne i)).resolve_left fun hlt ↦ by
      have hm : i ∈ Finset.univ.filter (fun j : Fin n ↦ lam j < 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [Finset.card_eq_zero.mp hcard0] at hm; exact Finset.notMem_empty i hm
    have hsum : ∑ i : Fin n, lam i = (n : ℝ) * (1 + δ) := by
      have h1 := kahlerTrace_eq_sum_unitary hβ (hv.add hβ.invariant) x b hbJ
      have hterm (i : Fin n) : (v + β).eval₂ x (b (i, 0)) (b (i, 1)) = lam i := by
        rw [eval₂_apply]; simpa only [↓reduceIte, OrthonormalBasis.coe_toBasis] using hdiag.2.2 i i
      simp_rw [hterm] at h1; rw [← h1, kahlerTrace_add, htr x, kahlerTrace_self hβ hn x]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ ↦ (n : ℝ)⁻¹) lam (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by simp [hn_pos.ne']) (fun i _ ↦ (hlam_pos i).le)
    rw [← Finset.mul_sum, hsum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hamgm
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hlam_pos i).le _) hamgm n
    rwa [show (∏ i : Fin n, lam i ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, lam i by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_pos i).le, inv_mul_cancel₀ hn_pos.ne',
          Real.rpow_one]] at hpow
  rw [morseIntegral_def]
  simp only [pow_zero, one_mul]
  have hint_c := integrable_of_continuous_kahlerMeasure hβ
    (continuous_const : Continuous fun _ : M ↦ (n.factorial : ℝ) * (1 + δ) ^ n)
  calc ∫ x in morseIndexSet E (v + β) 0, morseTopDensity hβ hn (v + β) x ∂kahlerMeasure hβ
      ≤ ∫ _ in morseIndexSet E (v + β) 0, ((n.factorial : ℝ) * (1 + δ) ^ n) ∂kahlerMeasure hβ :=
        setIntegral_mono_on (integrable_of_continuous_kahlerMeasure hβ
            (continuous_morseTopDensity hβ hn (v + β))).integrableOn
          hint_c.integrableOn (measurableSet_morseIndexSet (v + β) 0) hpt
    _ ≤ ∫ _ : M, ((n.factorial : ℝ) * (1 + δ) ^ n) ∂kahlerMeasure hβ :=
        setIntegral_le_integral hint_c (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ n))
    _ = (1 + δ) ^ n * integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (β.wedgePow n).1 := by
        rw [integralTopForm_wedgePow_self_eq hβ hn,
          show (fun _ : M ↦ (n.factorial : ℝ) * (1 + δ) ^ n) =
            fun _ : M ↦ ((n.factorial : ℝ) * (1 + δ) ^ n) * 1 by ext; ring,
          integral_const_mul]; ring

/-- **Dimension-`1` exactness**: on a complex curve (`finrank ℂ E = 1`), any `J_M`-invariant
`2`-form `v` with constant Kähler trace `δ` satisfies `v = δ • β`. -/
theorem eq_smul_of_kahlerTrace_eq_const_dim_one (hβ : β.IsKahler E)
    (hn : Module.finrank ℂ E = 1) {v : SmoothTwoForm 𝓘(ℝ, E) M}
    (hv : v.Invariant (ofComplexManifold E M))
    {δ : ℝ} (htr : ∀ x : M, kahlerTrace hβ v x = δ) :
    v = δ • β := by
  let _ := kahlerRiemannianBundle hβ; set w := v - δ • β
  have hw_inv : w.Invariant (ofComplexManifold E M) := hv.add (hβ.invariant.smul δ).neg
  suffices hw0 : w = 0 from sub_eq_zero.mp hw0
  refine SmoothBundleForm.ext_eval₂ fun x u₁ u₂ ↦ ?_
  obtain ⟨b, lam, hbJ, _, hwdiag, _⟩ := exists_unitaryBasis_isDiag hβ hn hw_inv x
  have hlam0 (i : Fin 1) : lam i = 0 := by
    fin_cases i
    have ht : kahlerTrace hβ w x = 0 := by
      rw [kahlerTrace_sub, kahlerTrace_smul, htr x, kahlerTrace_self hβ hn x]; ring
    rw [kahlerTrace_eq_sum_unitary hβ hw_inv x b hbJ, Fin.sum_univ_one, eval₂_apply] at ht
    rwa [show (w.1 x) ![b (0, 0), b (0, 1)] = lam 0 by
      simpa only [↓reduceIte, OrthonormalBasis.coe_toBasis] using hwdiag.2.2 0 0] at ht
  let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun y z ↦ w.eval₂ x y z)
      (eval₂_add_left w x) (eval₂_smul_left w x) (eval₂_add_right w x) (eval₂_smul_right w x)
  have hlin : B = 0 := b.toBasis.ext fun ⟨i, a⟩ ↦ b.toBasis.ext fun ⟨j, c⟩ ↦ by
    change w.eval₂ x (b (i, a)) (b (j, c)) = 0
    fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [eval₂_apply]; simpa using hwdiag.1 i j
    · rw [eval₂_apply]; simpa [hlam0] using hwdiag.2.2 i j
    · rw [eval₂_swap, eval₂_apply]; simpa [hlam0] using hwdiag.2.2 j i
    · rw [eval₂_apply]; simpa using hwdiag.2.1 i j
  rw [show w.eval₂ x u₁ u₂ = 0 from LinearMap.congr_fun (LinearMap.congr_fun hlin u₁) u₂,
    eval₂_apply]; rfl

end TraceBalancing

/-! ### Mass domination and pointwise algebraic Morse inequalities -/

section AlgebraicMorse

/-- **Scalar lower-bound domination**: if `c ≥ 0` and `-c ≤ lam i` for every `i`, then
`|∏ i, lam i| ≤ ∏ i, (lam i + 2 * c)`. -/
theorem abs_prod_le_prod_add_two_mul {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hlam : ∀ i, -c ≤ lam i) :
    |∏ i, lam i| ≤ ∏ i, (lam i + 2 * c) := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    abs_le.mpr ⟨by linarith [hlam i], by linarith [hlam i]⟩

section MassDomination

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Lower-bound mass domination**: if `-(c • τ) ≤ u` (`c ≥ 0`, `τ` Kähler, `u` `J_M`-invariant),
then `|u^n / dVol_σ| ≤ (u + 2c τ)^n / dVol_σ` pointwise. -/
theorem abs_morseTopDensity_le_add_two_smul (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {u : SmoothTwoForm 𝓘(ℝ, E) M}
    (hu : u.Invariant (ofComplexManifold E M))
    {c : ℝ} (hc : 0 ≤ c) (hge : (-(c • τ)).HermLE u) (x : M) :
    |morseTopDensity hσ hn u x| ≤ morseTopDensity hσ hn (u + (2 * c) • τ) x := by
  let _ := kahlerRiemannianBundle hσ; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  obtain ⟨b, lam, hbJ, hτdiag, hudiag, _⟩ := exists_unitaryBasis_isDiag hτ hn hu x
  have hlam : ∀ i : Fin n, -c ≤ lam i := fun i ↦ by
    have h := hge x (b (i, 0))
    rw [eval₂_neg, SmoothForm.eval₂_smul, smul_eq_mul, ← hbJ i, eval₂_apply, eval₂_apply] at h
    have h1 := hτdiag.2.2 i i; have h2 := hudiag.2.2 i i
    simp only [↓reduceIte, OrthonormalBasis.coe_toBasis] at h1 h2; rw [h1, h2] at h; linarith
  have hadd_diag : IsDiagTwoForm (fun p ↦ b p) ((u + (2 * c) • τ).1 x) (fun i ↦ lam i + 2 * c) := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp only [Submodule.coe_add, Pi.add_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    · rw [show (u.1 x) ![b (i, 0), b (j, 0)] = 0 by simpa using hudiag.1 i j,
        show (τ.1 x) ![b (i, 0), b (j, 0)] = 0 by simpa using hτdiag.1 i j]; ring
    · rw [show (u.1 x) ![b (i, 1), b (j, 1)] = 0 by simpa using hudiag.2.1 i j,
        show (τ.1 x) ![b (i, 1), b (j, 1)] = 0 by simpa using hτdiag.2.1 i j]; ring
    · rw [show (u.1 x) ![b (i, 0), b (j, 1)] = if i = j then lam i else 0 by
          simpa using hudiag.2.2 i j,
        show (τ.1 x) ![b (i, 0), b (j, 1)] = if i = j then 1 else 0 by
          simpa using hτdiag.2.2 i j]; split_ifs <;> ring
  have hxτ : x ∈ morseIndexSet E τ 0 := by rw [morseIndexSet_zero_of_tames hτ.tames]; trivial
  have hvol_pos : 0 < riemannianVolumeForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) x (interleave b) :=
    (mul_pos_iff_of_pos_left
      (by simpa using morseTopDensity_pos_of_mem_morseIndexSet hσ hn hτ.invariant hxτ)).mp
      (by
        rw [← morseTopDensity_mul_vol hσ hn τ b, SmoothForm.wedgePow_apply,
          wedgePow_apply_interleave_of_isDiag b (by simpa using hτdiag)]
        simpa using Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n))
  exact le_of_mul_le_mul_right (by
    conv_lhs => rw [← abs_of_pos hvol_pos, ← abs_mul]
    rw [← morseTopDensity_mul_vol hσ hn u b, ← morseTopDensity_mul_vol hσ hn (u + (2 * c) • τ) b,
      SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
      wedgePow_apply_interleave_of_isDiag b (by simpa using hudiag),
      wedgePow_apply_interleave_of_isDiag (fun p ↦ b p) hadd_diag,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_prod_le_prod_add_two_mul hc hlam) (Nat.cast_nonneg _))
    hvol_pos

end MassDomination

/-- **Pointwise weak algebraic Morse inequality**: for nonnegative `a b : Fin n → ℝ` with
exactly `q` indices satisfying `a i < b i`,
`(-1)^q * ∏ i, (a i - b i) ≤ ∑_{|s| = q} (∏_{i ∉ s} a i) * (∏_{i ∈ s} b i)`. -/
theorem algebraic_morse_weak_pointwise {n q : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hq : (Finset.univ.filter (fun i ↦ a i < b i)).card = q) :
    (-1 : ℝ) ^ q * ∏ i, (a i - b i) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        (∏ i ∈ Finset.univ \ s, a i) * (∏ i ∈ s, b i) := by
  let s₀ := Finset.univ.filter (fun i : Fin n ↦ a i < b i)
  have hlhs : (-1 : ℝ) ^ q * ∏ i : Fin n, (a i - b i) =
      (∏ i ∈ Finset.univ \ s₀, (a i - b i)) * (∏ i ∈ s₀, (b i - a i)) := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset (Finset.subset_univ s₀),
      Finset.prod_union disjoint_sdiff_self_left]
    rw [mul_left_comm]; congr 1
    rw [← hq, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hlhs]
  refine le_trans (mul_le_mul
    (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (not_lt.mp (by simpa [s₀] using hi)))
      fun i _ ↦ by linarith [hb i])
    (Finset.prod_le_prod₀ (fun i hi ↦ by linarith [(Finset.mem_filter.mp hi).2])
      fun i _ ↦ by linarith [ha i])
    (Finset.prod_nonneg fun i hi ↦ by linarith [(Finset.mem_filter.mp hi).2])
    (Finset.prod_nonneg fun i _ ↦ ha i))
    (Finset.single_le_sum (f := fun s ↦ (∏ i ∈ Finset.univ \ s, a i) * (∏ i ∈ s, b i))
      (fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ ha i) (Finset.prod_nonneg fun i _ ↦ hb i))
      (Finset.mem_powersetCard.mpr ⟨subset_univ _, hq⟩))

private def elemSymmPair {n : ℕ} (a b : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    (∏ i ∈ Finset.univ \ s, a i) * (∏ i ∈ s, b i)

private lemma elemSymmPair_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) :
    elemSymmPair a b 0 = a 0 * elemSymmPair (a ∘ Fin.succ) (b ∘ Fin.succ) 0 := by
  simp only [elemSymmPair, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
    Finset.prod_empty, mul_one, Fin.prod_univ_succ, Function.comp_apply]

private lemma elemSymmPair_succ {m : ℕ} (a b : Fin (m + 1) → ℝ) (k : ℕ) :
    elemSymmPair a b (k + 1) =
      a 0 * elemSymmPair (a ∘ Fin.succ) (b ∘ Fin.succ) (k + 1) +
        b 0 * elemSymmPair (a ∘ Fin.succ) (b ∘ Fin.succ) k := by
  dsimp only [elemSymmPair]; set S : Finset (Fin (m + 1)) := Finset.univ.image Fin.succ
  have h0S : (0 : Fin (m + 1)) ∉ S := by simp [S]
  have huniv : Finset.univ = insert (0 : Fin (m + 1)) S := by
    ext i; cases i using Fin.cases <;> simp [S]
  have hmap (j : ℕ) : S.powersetCard j =
      ((Finset.univ : Finset (Fin m)).powersetCard j).image (Finset.image Fin.succ) := by
    ext s; simp only [Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hsS, hcard⟩
      have himg : (s.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ = s := by
        ext i; cases i using Fin.cases with
        | zero => simp [show (0 : Fin (m + 1)) ∉ s from fun h0 ↦ h0S (hsS h0)] | succ _ => simp
      exact ⟨s.preimage Fin.succ (Fin.succ_injective m).injOn,
        ⟨Finset.subset_univ _,
          by rw [← Finset.card_image_of_injective _ (Fin.succ_injective m), himg, hcard]⟩,
        himg⟩
    · rintro ⟨t, ⟨_, ht⟩, rfl⟩
      exact ⟨Finset.image_subset_image (Finset.subset_univ t),
        by rw [Finset.card_image_of_injective _ (Fin.succ_injective m), ht]⟩
  have hinj : Function.Injective (Finset.image (Fin.succ : Fin m → Fin (m + 1))) :=
    fun _ _ h ↦ by ext j; simpa using Finset.ext_iff.mp h j.succ
  have hdisj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert 0)) :=
    Finset.disjoint_left.mpr fun _ hs1 hs2 ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact h0S ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self 0 t))
  conv_lhs => rw [huniv, Finset.powersetCard_succ_insert h0S, Finset.sum_union hdisj]
  rw [Finset.mul_sum, Finset.mul_sum]; refine congrArg₂ (· + ·) ?_ ?_
  · rw [hmap (k + 1), Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show insert 0 S \ t.image Fin.succ = insert 0 ((Finset.univ \ t).image Fin.succ) by
        ext i; cases i using Fin.cases <;> simp [S],
      Finset.prod_insert (by simp), Finset.prod_image (Fin.succ_injective m).injOn,
      Finset.prod_image (Fin.succ_injective m).injOn, mul_assoc]; rfl
  · rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h ↦ by
        simpa [Finset.erase_insert (fun h0 ↦ h0S ((Finset.mem_powersetCard.mp hs₁).1 h0)),
          Finset.erase_insert (fun h0 ↦ h0S ((Finset.mem_powersetCard.mp hs₂).1 h0))] using
          congrArg (Finset.erase · 0) h),
      hmap k, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show insert 0 S \ insert 0 (t.image Fin.succ) = (Finset.univ \ t).image Fin.succ by
        ext i; cases i using Fin.cases <;> simp [S],
      Finset.prod_insert (by simp), Finset.prod_image (Fin.succ_injective m).injOn,
      Finset.prod_image (Fin.succ_injective m).injOn]
    change (∏ x ∈ Finset.univ \ t, a x.succ) * (b 0 * ∏ x ∈ t, b x.succ) =
      b 0 * ((∏ x ∈ Finset.univ \ t, a x.succ) * ∏ x ∈ t, b x.succ); ring

private def morseSignTerm {n : ℕ} (a b : Fin n → ℝ) (q : ℕ) : ℝ :=
  (-1 : ℝ) ^ q *
    if (Finset.univ.filter (fun i ↦ a i < b i)).card ≤ q ∧ ∀ i, a i ≠ b i then
      ∏ i, (a i - b i)
    else 0

private lemma morseSignTerm_succ_zero {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    morseSignTerm a b 0 ≤ a 0 * morseSignTerm (a ∘ Fin.succ) (b ∘ Fin.succ) 0 := by
  dsimp only [morseSignTerm]
  simp only [pow_zero, one_mul, Nat.le_zero, Finset.card_eq_zero, Function.comp_apply]
  split_ifs with h1 h2 h2
  · rw [Fin.prod_univ_succ]
    have hge (i : Fin (m + 1)) : b i ≤ a i := not_lt.mp fun hlt ↦ by
      have hm : i ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ a j < b j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [h1.1] at hm; exact Finset.notMem_empty i hm
    have hprod : 0 ≤ ∏ i : Fin m, (a i.succ - b i.succ) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hge i.succ)
    nlinarith [hb 0]
  · exfalso; refine h2 ⟨?_, fun i ↦ h1.2 i.succ⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hlt
    have hm : i.succ ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ a j < b j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i.succ, hlt⟩
    rw [h1.1] at hm; exact Finset.notMem_empty i.succ hm
  · exact mul_nonneg (ha 0) <| Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr <| not_lt.mp fun hlt ↦ by
      have hm : i ∈ Finset.univ.filter (fun j : Fin m ↦ a j.succ < b j.succ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [h2.1] at hm; exact Finset.notMem_empty i hm
  · simp

private lemma morseSignTerm_succ_succ {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (r : ℕ) :
    morseSignTerm a b (r + 1) ≤
      a 0 * morseSignTerm (a ∘ Fin.succ) (b ∘ Fin.succ) (r + 1) +
        b 0 * morseSignTerm (a ∘ Fin.succ) (b ∘ Fin.succ) r := by
  let a' := a ∘ Fin.succ; let b' := b ∘ Fin.succ
  set k' := (Finset.univ.filter (fun i : Fin m ↦ a' i < b' i)).card
  have hcard_eq : (Finset.univ.filter (fun i : Fin (m + 1) ↦ a i < b i)).card =
      k' + if a 0 < b 0 then 1 else 0 := by
    have h1 : Finset.univ.filter (fun i : Fin (m + 1) ↦ a i < b i) =
        (if a 0 < b 0 then {(0 : Fin (m + 1))} else ∅) ∪
          (Finset.univ.filter (fun i : Fin m ↦ a' i < b' i)).image Fin.succ := by
      ext i; cases i using Fin.cases with
      | zero => split_ifs with h <;> simp [h] | succ _ => split_ifs <;> simp [a', b']
    rw [h1, Finset.card_union_of_disjoint (by split_ifs <;> simp),
      Finset.card_image_of_injective _ (Fin.succ_injective m)]; split_ifs <;> simp [k', add_comm]
  change morseSignTerm a b (r + 1) ≤ a 0 * morseSignTerm a' b' (r + 1) + b 0 * morseSignTerm a' b' r
  by_cases hne' : ∀ i : Fin m, a' i ≠ b' i
  · have hP'_pos : 0 < (-1 : ℝ) ^ k' * ∏ i : Fin m, (a' i - b' i) := by
      simpa only [sub_lt_zero] using neg_one_pow_neg_card_mul_prod_pos (lam := fun i ↦ a' i - b' i)
        (fun i ↦ sub_ne_zero.mpr (hne' i))
    have hP'_eq (q : ℕ) : morseSignTerm a' b' q =
        if k' ≤ q then (-1 : ℝ) ^ q * ∏ i : Fin m, (a' i - b' i) else 0 := by
      dsimp only [morseSignTerm]; split_ifs with h1 h2 h2 <;> [rfl; exact (h2 h1.1).elim;
        exact (h1 ⟨h2, hne'⟩).elim; ring]
    have hcomb : a 0 * ((-1 : ℝ) ^ (r + 1) * ∏ i : Fin m, (a' i - b' i)) +
        b 0 * ((-1 : ℝ) ^ r * ∏ i : Fin m, (a' i - b' i)) =
        (-1 : ℝ) ^ (r + 1) * ∏ i : Fin (m + 1), (a i - b i) := by
      rw [Fin.prod_univ_succ, pow_succ]
      change _ = (-1 : ℝ) ^ r * -1 * ((a 0 - b 0) * ∏ i : Fin m, (a' i - b' i)); ring
    rw [hP'_eq (r + 1), hP'_eq r]; dsimp only [morseSignTerm]; rw [hcard_eq]
    by_cases h1 : k' ≤ r
    · have h1s : k' ≤ r + 1 := by omega
      simp only [h1s, h1, ↓reduceIte]
      rcases lt_trichotomy (a 0) (b 0) with hlt | heq | hgt
      · have hcond : (k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i :=
          ⟨by simp [hlt]; omega, fun i ↦ Fin.cases hlt.ne hne' i⟩
        rw [ite_eq_left hcond]; exact hcomb.ge
      · have hcond : ¬ ((k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i) :=
          fun h ↦ h.2 0 heq
        rw [ite_eq_right hcond]; simp only [mul_zero, heq, pow_succ]; linarith
      · have hcond : (k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i :=
          ⟨by simp [not_lt_of_gt hgt]; omega, fun i ↦ Fin.cases hgt.ne' hne' i⟩
        rw [ite_eq_left hcond]; exact hcomb.ge
    · by_cases h2 : k' = r + 1
      · simp only [show k' ≤ r + 1 by omega, h1, ↓reduceIte, mul_zero, add_zero]
        rcases lt_trichotomy (a 0) (b 0) with hlt | heq | hgt
        · have hcond : ¬ ((k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i) := by
            simp [hlt]; omega
          rw [ite_eq_right hcond, mul_zero, ← h2]; exact mul_nonneg (ha 0) hP'_pos.le
        · have hcond : ¬ ((k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i) :=
            fun h ↦ h.2 0 heq
          rw [ite_eq_right hcond, mul_zero, ← h2]; exact mul_nonneg (ha 0) hP'_pos.le
        · have hcond : (k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i :=
            ⟨by simp [not_lt_of_gt hgt]; omega, fun i ↦ Fin.cases hgt.ne' hne' i⟩
          rw [ite_eq_left hcond, ← h2, Fin.prod_univ_succ]
          change (-1 : ℝ) ^ k' * ((a 0 - b 0) * ∏ i : Fin m, (a' i - b' i)) ≤
            a 0 * ((-1 : ℝ) ^ k' * ∏ i : Fin m, (a' i - b' i))
          nlinarith [hb 0, hP'_pos]
      · have hcond : ¬ ((k' + if a 0 < b 0 then 1 else 0) ≤ r + 1 ∧ ∀ i, a i ≠ b i) := fun h ↦ by
          have := h.1; omega
        rw [ite_eq_right hcond, ite_eq_right (show ¬ k' ≤ r + 1 by omega), ite_eq_right h1]; simp
  · dsimp only [morseSignTerm]
    have h0 : ¬ ((Finset.univ.filter (fun i : Fin (m + 1) ↦ a i < b i)).card ≤ r + 1 ∧
        ∀ i : Fin (m + 1), a i ≠ b i) := fun h ↦ hne' fun i ↦ h.2 i.succ
    have h1 : ¬ ((Finset.univ.filter (fun i : Fin m ↦ a' i < b' i)).card ≤ r + 1 ∧
        ∀ i : Fin m, a' i ≠ b' i) := fun h ↦ hne' h.2
    have h2 : ¬ ((Finset.univ.filter (fun i : Fin m ↦ a' i < b' i)).card ≤ r ∧
        ∀ i : Fin m, a' i ≠ b' i) := fun h ↦ hne' h.2
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; simp

/-- **Pointwise strong algebraic Morse inequality**: for all nonnegative `a b : Fin n → ℝ` and
every `q : ℕ`,
`(-1)^q * (if #{i | a i < b i} ≤ q ∧ ∀ i, a i ≠ b i then ∏ i, (a i - b i) else 0)` is bounded
above by `∑_{j=0}^q (-1)^(q - j) ∑_{|s| = j} (∏_{i ∉ s} a i) (∏_{i ∈ s} b i)`. -/
theorem algebraic_morse_strong_pointwise {n : ℕ} (q : ℕ) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (-1 : ℝ) ^ q *
        (if (Finset.univ.filter (fun i ↦ a i < b i)).card ≤ q ∧ ∀ i, a i ≠ b i then
          ∏ i, (a i - b i)
        else 0) ≤
      ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (∏ i ∈ Finset.univ \ s, a i) * (∏ i ∈ s, b i) := by
  change morseSignTerm a b q ≤ ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * elemSymmPair a b j
  induction n generalizing q with
  | zero =>
    simp only [morseSignTerm, elemSymmPair, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, Nat.zero_le, IsEmpty.forall_iff, and_self, ↓reduceIte, Finset.prod_empty,
      mul_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [show (∅ : Finset (Fin 0)).powersetCard j = ∅ by
        ext s; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; simp [hj.symm], Finset.sum_empty, mul_zero]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos q))).elim
  | succ m ih =>
    let a' := a ∘ Fin.succ; let b' := b ∘ Fin.succ
    have ha' : ∀ i, 0 ≤ a' i := fun i ↦ ha i.succ
    have hb' : ∀ i, 0 ≤ b' i := fun i ↦ hb i.succ
    cases q with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
        one_mul, elemSymmPair_zero]
      have h0 := ih 0 ha' hb'
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
        one_mul] at h0
      exact (morseSignTerm_succ_zero ha hb).trans (mul_le_mul_of_nonneg_left h0 (ha 0))
    | succ r =>
      have hrhs : ∑ j ∈ Finset.range (r + 1 + 1), (-1 : ℝ) ^ (r + 1 - j) * elemSymmPair a b j =
          a 0 * (∑ j ∈ Finset.range (r + 1 + 1), (-1 : ℝ) ^ (r + 1 - j) * elemSymmPair a' b' j) +
            b 0 * (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - j) * elemSymmPair a' b' j) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun j ↦
            (-1 : ℝ) ^ (r + 1 - j) * elemSymmPair a' b' j)]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, elemSymmPair_zero, elemSymmPair_succ,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        simp_rw [mul_left_comm (a 0), mul_left_comm (b 0)]; ring
      rw [hrhs]
      exact (morseSignTerm_succ_succ ha hb r).trans
        (add_le_add (mul_le_mul_of_nonneg_left (ih (r + 1) ha' hb') (ha 0))
          (mul_le_mul_of_nonneg_left (ih r ha' hb') (hb 0)))

end AlgebraicMorse

end TauCeti
end
