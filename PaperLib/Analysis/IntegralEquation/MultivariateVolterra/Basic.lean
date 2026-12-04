/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HalfRange
public import PaperLib.Analysis.IntegralEquation.Compact
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# One-Dimensional Volterra Operator on $L^2((0, 1])$ and Its Singular Value Decomposition

This module constructs the canonical one-dimensional Volterra integration operator
$(V u)(s) = \int_0^s u(t)\,dt$ as a Hilbert--Schmidt integral operator
`MeasureTheory.unitVolterraCLM` on $L^2((0, 1], ds; \mathbb{R})$ (`unitIocMeasure`), proves
compactness and the adjoint formula
$(V^* v)(t) = \int_t^1 v(s)\,ds$, establishes its exact half-range cosine/sine singular-value
diagonalization
$V c_k = \bigl((k + \tfrac{1}{2})\pi\bigr)^{-1} s_k$ and
$V^* s_k = \bigl((k + \tfrac{1}{2})\pi\bigr)^{-1} c_k$,
computes all approximation/singular numbers $\sigma_k(V) = \bigl((k + \tfrac{1}{2})\pi\bigr)^{-1}$
along with the asymptotic equivalence $\sigma_{j-1}(V) \sim (\pi j)^{-1}$ and the exact
Hilbert--Schmidt norm $\|V\|_{\mathrm{HS}} = \sqrt{1/2}$, and provides concrete witnesses on
$(0, 1]$.

## Main declarations

- `MeasureTheory.unitIocMeasure`, `MeasureTheory.unitIocMeasure_def`,
  `MeasureTheory.unitIocMeasure_eq_unitIccMeasure`, `MeasureTheory.unitIocMeasure_real_univ`:
  restricted Lebesgue measure on $(0, 1]$, its equality with `MeasureTheory.unitIccMeasure`, and
  unit total mass.
- `MeasureTheory.unitVolterraKernelFun`, `MeasureTheory.unitVolterraKernelFun_def`,
  `MeasureTheory.unitVolterraKernelFun_of_le`, `MeasureTheory.unitVolterraKernelFun_of_lt`,
  `MeasureTheory.memLp_unitVolterraKernelFun`, `MeasureTheory.unitVolterraKernel`,
  `MeasureTheory.unitVolterraKernel_def`, `MeasureTheory.coeFn_unitVolterraKernel`,
  `MeasureTheory.unitVolterraCLM`, `MeasureTheory.unitVolterraCLM_def`: the indicator Volterra
  kernel $K(s, t) = \mathbf{1}_{t \le s}$, its $L^2((0, 1]^2)$ class, and the bundled
  Hilbert--Schmidt integral operator `unitVolterraCLM`.
- `MeasureTheory.coeFn_unitVolterraCLM`, `MeasureTheory.isCompactOperator_unitVolterraCLM`,
  `MeasureTheory.coeFn_adjoint_unitVolterraCLM`: almost-everywhere action as $\int_0^s u(t)\,dt$,
  compactness, and almost-everywhere adjoint action as $\int_t^1 v(s)\,ds$.
- `MeasureTheory.unitVolterraCLM_cosHalfShiftLp`,
  `MeasureTheory.adjoint_unitVolterraCLM_sinHalfShiftLp`,
  `MeasureTheory.unitVolterraCLM_injective`,
  `MeasureTheory.not_finiteDimensional_lp_unitIocMeasure`,
  `MeasureTheory.unitVolterraCLM_singularValue`,
  `MeasureTheory.unitVolterraCLM_singularValue_isEquivalent`,
  `MeasureTheory.hilbertSchmidtNorm_unitVolterraCLM`: half-range singular-system action,
  injectivity, infinite-dimensionality of $L^2((0, 1])$, exact singular values, $\sim (\pi j)^{-1}$
  asymptotics, and exact Hilbert--Schmidt norm $\sqrt{1/2}$.
- `MeasureTheory.coeFn_unitVolterraCLM_const_one`, `MeasureTheory.unitVolterraCLM_ne_zero`,
  `MeasureTheory.unitVolterraCLM_singularValue_zero`,
  `MeasureTheory.not_isCompactOperator_id_lp_unitIocMeasure`: concrete positive and negative
  witnesses on $L^2((0, 1])$.
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Asymptotics ENNReal InnerProductSpace NNReal Real Topology

namespace MeasureTheory

/-! ### Unit-interval measure and Volterra kernel -/

section Definitions

/-- Restricted Lebesgue measure on the half-open unit interval `(0, 1] ⊂ ℝ`. -/
noncomputable abbrev unitIocMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Definitional expansion of `MeasureTheory.unitIocMeasure`. -/
theorem unitIocMeasure_def : unitIocMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  rfl

/-- Restricted Lebesgue measure on `(0, 1]` agrees with restricted Lebesgue measure on `[0, 1]`. -/
theorem unitIocMeasure_eq_unitIccMeasure : unitIocMeasure = unitIccMeasure := by
  rw [unitIocMeasure_def]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- The total mass of `MeasureTheory.unitIocMeasure` is `1`. -/
theorem unitIocMeasure_real_univ : unitIocMeasure.real Set.univ = 1 := by
  rw [unitIocMeasure_def, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Raw 1D Volterra kernel `K(s, t) = 1` for `t ≤ s` and `0` otherwise. -/
noncomputable def unitVolterraKernelFun (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then 1 else 0

/-- Definitional expansion of `MeasureTheory.unitVolterraKernelFun`. -/
theorem unitVolterraKernelFun_def (p : ℝ × ℝ) :
    unitVolterraKernelFun p = if p.2 ≤ p.1 then 1 else 0 :=
  rfl

/-- Evaluation of `MeasureTheory.unitVolterraKernelFun` on the lower triangle `t ≤ s`. -/
@[simp, grind =]
theorem unitVolterraKernelFun_of_le {s t : ℝ} (h : t ≤ s) :
    unitVolterraKernelFun (s, t) = 1 := by
  rw [unitVolterraKernelFun_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Evaluation of `MeasureTheory.unitVolterraKernelFun` strictly above the diagonal `s < t`. -/
@[simp, grind =]
theorem unitVolterraKernelFun_of_lt {s t : ℝ} (h : s < t) :
    unitVolterraKernelFun (s, t) = 0 := by
  rw [unitVolterraKernelFun_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))

/-- The raw Volterra kernel belongs to `L²((0, 1] × (0, 1])`. -/
theorem memLp_unitVolterraKernelFun :
    MemLp unitVolterraKernelFun 2 (unitIocMeasure.prod unitIocMeasure) := by
  have hmeas : Measurable unitVolterraKernelFun :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [unitVolterraKernelFun_def, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Square-integrable Volterra kernel in `Lp ℝ 2 (unitIocMeasure.prod unitIocMeasure)`. -/
noncomputable def unitVolterraKernel : Lp ℝ 2 (unitIocMeasure.prod unitIocMeasure) :=
  memLp_unitVolterraKernelFun.toLp unitVolterraKernelFun

/-- Definitional expansion of `MeasureTheory.unitVolterraKernel`. -/
theorem unitVolterraKernel_def :
    unitVolterraKernel = memLp_unitVolterraKernelFun.toLp unitVolterraKernelFun :=
  rfl

/-- Almost-everywhere representative of `MeasureTheory.unitVolterraKernel`. -/
theorem coeFn_unitVolterraKernel :
    ⇑unitVolterraKernel =ᵐ[unitIocMeasure.prod unitIocMeasure] unitVolterraKernelFun :=
  memLp_unitVolterraKernelFun.coeFn_toLp

/-- One-dimensional Volterra integration operator on `Lp ℝ 2 unitIocMeasure` induced by
`MeasureTheory.unitVolterraKernel`. -/
noncomputable def unitVolterraCLM :
    Lp ℝ 2 unitIocMeasure →L[ℝ] Lp ℝ 2 unitIocMeasure :=
  hilbertSchmidtIntegralCLM unitVolterraKernel

/-- Definitional expansion of `MeasureTheory.unitVolterraCLM`. -/
theorem unitVolterraCLM_def :
    unitVolterraCLM = hilbertSchmidtIntegralCLM unitVolterraKernel :=
  rfl

end Definitions

/-! ### Pointwise action, compactness, and adjoint -/

section ActionAndAdjoint

private theorem integral_unitVolterraKernelFun_mul {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (g : ℝ → ℝ) :
    ∫ t, unitVolterraKernelFun (s, t) * g t ∂unitIocMeasure = ∫ t in (0 : ℝ)..s, g t := by
  have hind : (fun t ↦ unitVolterraKernelFun (s, t) * g t) = (Set.Iic s).indicator g := by
    ext t
    by_cases ht : t ≤ s
    · simp [unitVolterraKernelFun_of_le ht, ht]
    · simp [unitVolterraKernelFun_of_lt (lt_of_not_ge ht), ht]
  have hinter : Set.Iic s ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 s := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩⟩
  rw [hind, unitIocMeasure_def, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hinter, intervalIntegral.integral_of_le hs.1.le]

private theorem integral_unitVolterraKernelFun_swap_mul {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (g : ℝ → ℝ) :
    ∫ s, unitVolterraKernelFun (s, t) * g s ∂unitIocMeasure = ∫ s in t..1, g s := by
  have hind : (fun s ↦ unitVolterraKernelFun (s, t) * g s) = (Set.Ici t).indicator g := by
    ext s
    by_cases hs : t ≤ s
    · simp [unitVolterraKernelFun_of_le hs, hs]
    · simp [unitVolterraKernelFun_of_lt (lt_of_not_ge hs), hs]
  have hinter : Set.Ici t ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc t 1 := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ht.1.trans_le h.1, h.2⟩⟩
  rw [hind, unitIocMeasure_def, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, hinter, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    intervalIntegral.integral_of_le ht.2]

/-- Pointwise almost-everywhere action of `MeasureTheory.unitVolterraCLM`: for `u` in
`Lp ℝ 2 unitIocMeasure`, `unitVolterraCLM u s = ∫ t in 0..s, u t` for almost every `s ∈ (0, 1]`. -/
theorem coeFn_unitVolterraCLM (u : Lp ℝ 2 unitIocMeasure) :
    ⇑(unitVolterraCLM u) =ᵐ[unitIocMeasure] fun s ↦ ∫ t in (0 : ℝ)..s, u t := by
  have hs_mem : ∀ᵐ s ∂unitIocMeasure, s ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIocMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM unitVolterraKernel u,
    Measure.ae_ae_of_ae_prod coeFn_unitVolterraKernel, hs_mem] with s hs_int hs_k hs_ioc
  rw [unitVolterraCLM_def, hs_int, ← integral_unitVolterraKernelFun_mul hs_ioc u]
  exact integral_congr_ae (hs_k.mono fun t ht ↦ by dsimp only; rw [ht])

/-- `MeasureTheory.unitVolterraCLM` is a compact linear operator on `Lp ℝ 2 unitIocMeasure`. -/
theorem isCompactOperator_unitVolterraCLM : IsCompactOperator unitVolterraCLM := by
  rw [unitVolterraCLM_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM unitVolterraKernel

/-- Pointwise almost-everywhere action of the Hilbert-space adjoint of
`MeasureTheory.unitVolterraCLM`: `(unitVolterraCLM† v) t = ∫ s in t..1, v s` for almost every
`t ∈ (0, 1]`. -/
theorem coeFn_adjoint_unitVolterraCLM (v : Lp ℝ 2 unitIocMeasure) :
    ⇑(ContinuousLinearMap.adjoint unitVolterraCLM v) =ᵐ[unitIocMeasure]
      fun t ↦ ∫ s in t..1, v s := by
  have ht_mem : ∀ᵐ t ∂unitIocMeasure, t ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIocMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  have hswap : (fun q : ℝ × ℝ ↦ unitVolterraKernel q.swap) =ᵐ[unitIocMeasure.prod unitIocMeasure]
      fun q : ℝ × ℝ ↦ unitVolterraKernelFun q.swap :=
    (Measure.measurePreserving_swap (μ := unitIocMeasure)
      (ν := unitIocMeasure)).quasiMeasurePreserving.ae_eq_comp coeFn_unitVolterraKernel
  have hadj : ContinuousLinearMap.adjoint unitVolterraCLM =
      hilbertSchmidtIntegralCLM (adjointKernelL2 unitVolterraKernel) := by
    rw [unitVolterraCLM_def, adjoint_hilbertSchmidtIntegralCLM]
  filter_upwards [hadj ▸ coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 unitVolterraKernel) v,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 unitVolterraKernel),
    Measure.ae_ae_of_ae_prod hswap, ht_mem] with t ht_int ht_adj ht_k ht_ioc
  rw [ht_int, ← integral_unitVolterraKernelFun_swap_mul ht_ioc v]
  refine integral_congr_ae ((ht_adj.and ht_k).mono fun s ⟨hs_adj, hs_k⟩ ↦ ?_)
  have hs_adj' : adjointKernelL2 unitVolterraKernel (t, s) = unitVolterraKernel (s, t) := by
    simpa only [Prod.swap_prod_mk, conj_trivial] using hs_adj
  have hs_k' : unitVolterraKernel (s, t) = unitVolterraKernelFun (s, t) := hs_k
  dsimp only
  rw [hs_adj', hs_k']

end ActionAndAdjoint

/-! ### Half-range spectral and singular-value diagonalization -/

section SingularValueDecomposition

private theorem inv_halfShift_freq_pos (k : ℕ) : 0 < (((k : ℝ) + 1 / 2) * π)⁻¹ :=
  inv_pos.mpr (mul_pos (by positivity) Real.pi_pos)

/-- `MeasureTheory.unitVolterraCLM` maps the `k`-th normalized half-range shifted cosine mode
`MeasureTheory.cosHalfShiftLp zero_lt_one k` to
`(((k + 1 / 2) * π)⁻¹) • MeasureTheory.sinHalfShiftLp zero_lt_one k`. -/
theorem unitVolterraCLM_cosHalfShiftLp (k : ℕ) :
    unitVolterraCLM (MeasureTheory.cosHalfShiftLp zero_lt_one k) =
      ((((k : ℝ) + 1 / 2) * π)⁻¹) • MeasureTheory.sinHalfShiftLp zero_lt_one k := by
  refine Lp.ext ?_
  have hs_mem : ∀ᵐ s ∂unitIocMeasure, s ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIocMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_unitVolterraCLM (MeasureTheory.cosHalfShiftLp zero_lt_one k), hs_mem,
    Lp.coeFn_smul ((((k : ℝ) + 1 / 2) * π)⁻¹) (MeasureTheory.sinHalfShiftLp zero_lt_one k),
    MeasureTheory.coeFn_sinHalfShiftLp zero_lt_one k] with s hs_v hs_ioc hs_smul hs_sin
  have hcos_ae :
      (MeasureTheory.cosHalfShiftLp zero_lt_one k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 s)]
      fun t ↦ Real.sqrt (2 / (1 - 0)) * MeasureTheory.cosHalfShift 0 1 k t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs_ioc.2)
      (MeasureTheory.coeFn_cosHalfShiftLp zero_lt_one k)
  have hint_eq : ∫ t in (0 : ℝ)..s, MeasureTheory.cosHalfShiftLp zero_lt_one k t =
      ∫ t in (0 : ℝ)..s, Real.sqrt (2 / (1 - 0)) * MeasureTheory.cosHalfShift 0 1 k t := by
    rw [intervalIntegral.integral_of_le hs_ioc.1.le, intervalIntegral.integral_of_le hs_ioc.1.le]
    exact integral_congr_ae hcos_ae
  rw [hs_v, hint_eq, intervalIntegral.integral_const_mul,
    MeasureTheory.integral_cosHalfShift_eq zero_ne_one k s]
  have hs_sin' : MeasureTheory.sinHalfShiftLp zero_lt_one k s =
      Real.sqrt (2 / (1 - 0)) * MeasureTheory.sinHalfShift 0 1 k s := hs_sin
  rw [hs_smul, Pi.smul_apply, smul_eq_mul, hs_sin']
  ring

/-- The adjoint of `MeasureTheory.unitVolterraCLM` maps the `k`-th normalized half-range shifted
sine mode `MeasureTheory.sinHalfShiftLp zero_lt_one k` to
`(((k + 1 / 2) * π)⁻¹) • MeasureTheory.cosHalfShiftLp zero_lt_one k`. -/
theorem adjoint_unitVolterraCLM_sinHalfShiftLp (k : ℕ) :
    ContinuousLinearMap.adjoint unitVolterraCLM (MeasureTheory.sinHalfShiftLp zero_lt_one k) =
      ((((k : ℝ) + 1 / 2) * π)⁻¹) • MeasureTheory.cosHalfShiftLp zero_lt_one k := by
  refine Lp.ext ?_
  have ht_mem : ∀ᵐ t ∂unitIocMeasure, t ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIocMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_adjoint_unitVolterraCLM (MeasureTheory.sinHalfShiftLp zero_lt_one k),
    ht_mem,
    Lp.coeFn_smul ((((k : ℝ) + 1 / 2) * π)⁻¹) (MeasureTheory.cosHalfShiftLp zero_lt_one k),
    MeasureTheory.coeFn_cosHalfShiftLp zero_lt_one k] with t ht_adj ht_ioc ht_smul ht_cos
  have hsin_ae :
      (MeasureTheory.sinHalfShiftLp zero_lt_one k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc t 1)]
      fun s ↦ Real.sqrt (2 / (1 - 0)) * MeasureTheory.sinHalfShift 0 1 k s :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left ht_ioc.1.le)
      (MeasureTheory.coeFn_sinHalfShiftLp zero_lt_one k)
  have hint_eq : ∫ s in t..1, MeasureTheory.sinHalfShiftLp zero_lt_one k s =
      ∫ s in t..1, Real.sqrt (2 / (1 - 0)) * MeasureTheory.sinHalfShift 0 1 k s := by
    rw [intervalIntegral.integral_of_le ht_ioc.2, intervalIntegral.integral_of_le ht_ioc.2]
    exact integral_congr_ae hsin_ae
  rw [ht_adj, hint_eq, intervalIntegral.integral_const_mul,
    MeasureTheory.integral_sinHalfShift_right_eq zero_ne_one k t]
  have ht_cos' : MeasureTheory.cosHalfShiftLp zero_lt_one k t =
      Real.sqrt (2 / (1 - 0)) * MeasureTheory.cosHalfShift 0 1 k t := ht_cos
  rw [ht_smul, Pi.smul_apply, smul_eq_mul, ht_cos']
  ring

/-- `MeasureTheory.unitVolterraCLM` is injective on `Lp ℝ 2 unitIocMeasure`. -/
theorem unitVolterraCLM_injective : Function.Injective unitVolterraCLM := by
  refine (injective_iff_map_eq_zero unitVolterraCLM).2 fun u hu ↦ ?_
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIocMeasure) := MeasureTheory.cosHalfShiftBasis zero_lt_one
  refine b.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hk0 : (((k : ℝ) + 1 / 2) * π)⁻¹ ≠ 0 := (inv_halfShift_freq_pos k).ne'
  have hinner : (((k : ℝ) + 1 / 2) * π)⁻¹ * ⟪b k, u⟫_ℝ = 0 := by
    calc (((k : ℝ) + 1 / 2) * π)⁻¹ * ⟪b k, u⟫_ℝ
        = ⟪((((k : ℝ) + 1 / 2) * π)⁻¹) • MeasureTheory.cosHalfShiftLp zero_lt_one k, u⟫_ℝ := by
          dsimp only [b]
          rw [MeasureTheory.cosHalfShiftBasis_apply, ← real_inner_smul_left]
      _ = ⟪ContinuousLinearMap.adjoint unitVolterraCLM
            (MeasureTheory.sinHalfShiftLp zero_lt_one k), u⟫_ℝ := by
          rw [adjoint_unitVolterraCLM_sinHalfShiftLp]
      _ = ⟪MeasureTheory.sinHalfShiftLp zero_lt_one k, unitVolterraCLM u⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = 0 := by rw [hu, inner_zero_right]
  exact (mul_eq_zero.1 hinner).resolve_left hk0

/-- `Lp ℝ 2 unitIocMeasure` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_unitIocMeasure :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 unitIocMeasure) := by
  rw [unitIocMeasure_eq_unitIccMeasure]
  exact not_finiteDimensional_Lp_unitIccMeasure ℝ

/-- Exact singular values (approximation numbers) of `MeasureTheory.unitVolterraCLM`: for every
`k : ℕ`, `(unitVolterraCLM.singularValue k : ℝ) = (((k : ℝ) + 1 / 2) * π)⁻¹`. -/
theorem unitVolterraCLM_singularValue (k : ℕ) :
    (unitVolterraCLM.singularValue k : ℝ) = (((k : ℝ) + 1 / 2) * π)⁻¹ := by
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIocMeasure) := MeasureTheory.cosHalfShiftBasis zero_lt_one
  have hpair : Pairwise fun i j ↦
      ⟪unitVolterraCLM (b i), unitVolterraCLM (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    change ⟪unitVolterraCLM (MeasureTheory.cosHalfShiftBasis zero_lt_one i),
      unitVolterraCLM (MeasureTheory.cosHalfShiftBasis zero_lt_one j)⟫_ℝ = 0
    rw [MeasureTheory.cosHalfShiftBasis_apply, MeasureTheory.cosHalfShiftBasis_apply,
      unitVolterraCLM_cosHalfShiftLp, unitVolterraCLM_cosHalfShiftLp,
      inner_smul_left, inner_smul_right,
      (MeasureTheory.orthonormal_sinHalfShiftLp zero_lt_one).inner_eq_zero hij]
    ring
  have hnorm : ∀ i : ℕ, ‖unitVolterraCLM (b i)‖ = (((i : ℝ) + 1 / 2) * π)⁻¹ := fun i ↦ by
    change ‖unitVolterraCLM (MeasureTheory.cosHalfShiftBasis zero_lt_one i)‖ = _
    rw [MeasureTheory.cosHalfShiftBasis_apply, unitVolterraCLM_cosHalfShiftLp, norm_smul,
      (MeasureTheory.orthonormal_sinHalfShiftLp zero_lt_one).norm_eq_one i, mul_one,
      Real.norm_of_nonneg (inv_halfShift_freq_pos i).le]
  let r : ℕ → ℝ := fun i ↦ (((i : ℝ) + 1 / 2) * π)⁻¹
  have hr_anti : Antitone r := fun m n hmn ↦ by
    refine inv_anti₀ (mul_pos (by positivity) Real.pi_pos) ?_
    gcongr
  have hr_bdd : BddAbove (Set.range r) :=
    ⟨r 0, Set.forall_mem_range.2 fun i ↦ hr_anti (Nat.zero_le i)⟩
  rw [b.singularValue_eq_decreasingRearrangement hpair k]
  simp_rw [hnorm]
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (inv_halfShift_freq_pos k).le
      (s := Finset.range k) (Finset.card_range k).le fun i hi ↦ ?_
    exact hr_anti (not_lt.1 (Finset.mem_range.not.1 hi))
  · refine TauCeti.le_decreasingRearrangement hr_bdd (s := Finset.range (k + 1))
      (Finset.card_range (k + 1)) fun i hi ↦ ?_
    exact hr_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- Asymptotic equivalence of the one-indexed singular values of `MeasureTheory.unitVolterraCLM`:
`σ_{j - 1}(V) ~ (π * j)⁻¹` as `j → ∞`. -/
theorem unitVolterraCLM_singularValue_isEquivalent :
    (fun j : ℕ ↦ (unitVolterraCLM.singularValue (j - 1) : ℝ)) ~[Filter.atTop]
      fun j ↦ (π * (j : ℝ))⁻¹ := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun j : ℕ ↦ (1 - (2 * (j : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ ↦ (2 * (j : ℝ))⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop
        (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).inv₀ (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [Pi.div_apply, unitVolterraCLM_singularValue]
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hhalf : ((j - 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
    ring
  rw [hhalf]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hden : (j : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hden2 : 1 - (2 * (j : ℝ))⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
  field_simp [hpi, hjpos.ne', hden, hden2]

/-- Exact Hilbert--Schmidt norm of `MeasureTheory.unitVolterraCLM`:
`‖unitVolterraCLM‖_HS = √(1 / 2)`. -/
theorem hilbertSchmidtNorm_unitVolterraCLM :
    unitVolterraCLM.hilbertSchmidtNorm = Real.sqrt (1 / 2) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hnorm_sq : ‖unitVolterraKernel‖ ^ 2 = 1 / 2 := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ unitVolterraKernelFun p ^ 2)
        (unitIocMeasure.prod unitIocMeasure) :=
      ((Lp.memLp unitVolterraKernel).integrable_sq).congr <| by
        filter_upwards [coeFn_unitVolterraKernel] with p hp
        rw [hp]
    calc ‖unitVolterraKernel‖ ^ 2
        = ⟪unitVolterraKernel, unitVolterraKernel⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ p, unitVolterraKernel p * unitVolterraKernel p ∂(unitIocMeasure.prod unitIocMeasure) :=
          L2.inner_def _ _
      _ = ∫ p, unitVolterraKernelFun p ^ 2 ∂(unitIocMeasure.prod unitIocMeasure) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_unitVolterraKernel] with p hp
          rw [hp, sq]
      _ = ∫ s, (∫ t, unitVolterraKernelFun (s, t) ^ 2 ∂unitIocMeasure) ∂unitIocMeasure :=
          integral_prod _ hprod_int
      _ = ∫ s, s ∂unitIocMeasure := by
          refine integral_congr_ae ?_
          have hs_mem : ∀ᵐ s ∂unitIocMeasure, s ∈ Set.Ioc (0 : ℝ) 1 := by
            rw [unitIocMeasure_def]
            exact ae_restrict_mem measurableSet_Ioc
          filter_upwards [hs_mem] with s hs
          have hsq : (fun t ↦ unitVolterraKernelFun (s, t) ^ 2) =
              fun t ↦ unitVolterraKernelFun (s, t) * (1 : ℝ) := by
            ext t
            rw [unitVolterraKernelFun_def]
            split_ifs <;> norm_num
          rw [hsq, integral_unitVolterraKernelFun_mul hs (fun _ ↦ 1),
            intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      _ = ∫ s in (0 : ℝ)..1, s := by
          rw [unitIocMeasure_def, intervalIntegral.integral_of_le zero_le_one]
      _ = 1 / 2 := by
          rw [integral_id]
          norm_num
  rw [unitVolterraCLM_def, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
    ← Real.sqrt_sq (norm_nonneg unitVolterraKernel), hnorm_sq]

end SingularValueDecomposition

/-! ### Concrete nontrivial witnesses on `(0, 1]` -/

section Witnesses

/-- Concrete action witness: `MeasureTheory.unitVolterraCLM` maps the constant function `1` on
`(0, 1]` almost everywhere to `s ↦ s`. -/
theorem coeFn_unitVolterraCLM_const_one :
    ⇑(unitVolterraCLM (Lp.const 2 unitIocMeasure (1 : ℝ))) =ᵐ[unitIocMeasure] fun s ↦ s := by
  have hs_mem : ∀ᵐ s ∂unitIocMeasure, s ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIocMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_unitVolterraCLM (Lp.const 2 unitIocMeasure (1 : ℝ)), hs_mem]
    with s hs hs_ioc
  have hconst_ae : (Lp.const 2 unitIocMeasure (1 : ℝ) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 s)]
      fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs_ioc.2)
      (Lp.coeFn_const 2 unitIocMeasure (1 : ℝ))
  have hint_eq : ∫ t in (0 : ℝ)..s, Lp.const 2 unitIocMeasure (1 : ℝ) t =
      ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hs_ioc.1.le, intervalIntegral.integral_of_le hs_ioc.1.le]
    exact integral_congr_ae hconst_ae
  rw [hs, hint_eq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- Non-degeneracy witness: `MeasureTheory.unitVolterraCLM` is nonzero. -/
theorem unitVolterraCLM_ne_zero : unitVolterraCLM ≠ 0 := by
  intro h0
  have hnorm : unitVolterraCLM.hilbertSchmidtNorm = 0 := by
    rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
  rw [hilbertSchmidtNorm_unitVolterraCLM] at hnorm
  have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  exact hpos.ne' hnorm

/-- Top singular value witness: the zeroth singular value (and operator norm) of
`MeasureTheory.unitVolterraCLM` is `2 / π`. -/
theorem unitVolterraCLM_singularValue_zero :
    (unitVolterraCLM.singularValue 0 : ℝ) = 2 / π := by
  rw [unitVolterraCLM_singularValue 0]
  norm_num
  ring

/-- Negative compactness witness: the identity operator on `Lp ℝ 2 unitIocMeasure` is not
compact. -/
theorem not_isCompactOperator_id_lp_unitIocMeasure :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (Lp ℝ 2 unitIocMeasure)) := fun h ↦
  not_finiteDimensional_lp_unitIocMeasure (FiniteDimensional.of_isCompactOperator_id h)

end Witnesses

end MeasureTheory
