/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.BoxApproximation
public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.SlabBdg

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Predictable Box-CondExp Projection and Clamped Slab-Grid Approximation

Constructs the backward-time dyadic-box conditional-expectation projection
`boxCondExpApprox μ ℱ T n H` and its bounded clamped `WalshSlabGrid ℱ μ T` realization
`approxSlabGrid ℱ hT n M H` for any `IsLinePredictableWalshIntegrand μ ℱ T H`.

Because `H ∈ lineWalshPredictableSubspace μ ℱ T`, each past-slab box average
`boxAvg T n (k - 1) j H` is already a.e. `ℱ t_k`-measurable (`condExp_boxAvg_eq_of_predictable`).
Consequently clamping yields a `WalshSlabGrid` whose quadratic variation contracts pointwise a.e.
in `ω` while converging to `H` in `L²(posHalfLineSpaceTimeMeasure.prod μ)`
(`exists_slabGrid_seq_tendsto`).

## Main declarations

* `ProbabilityTheory.SheCore.ae_zero_of_nonpos_horizon`
* `ProbabilityTheory.SheCore.exists_slabGrid_seq_tendsto`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma ae_zero_of_nonpos_horizon {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    (hT : T ≤ 0) {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] 0 := by
  have hbot : lineWalshPredictableSubspace μ ℱ T = ⊥ := by
    have hclosed : IsClosed ((⊥ : Submodule ℝ (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))) :
        Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))) := by simp [Submodule.bot_coe]
    refine eq_bot_iff.2
      (Submodule.topologicalClosure_minimal (s := _) (t := ⊥) (Submodule.span_le.2 ?_) hclosed)
    rintro u (⟨ψ, _, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hb, _, _, _, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_bot, Lp.ext_iff]
      filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)]
        with p hp1 hp2
      rw [hp1, hp2, Pi.zero_apply]
      exact hsupp p.1 fun hm ↦ absurd (hm.1.trans_le hm.2) (by linarith)
    · simp only [SetLike.mem_coe, Submodule.mem_bot, Lp.ext_iff]
      filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)]
        with p hp1 hp2
      rw [hp1, hp2, Pi.zero_apply]
      have ha0 : a = 0 := le_antisymm (hab.trans (hb.trans hT)) ha
      have hb0 : b = 0 := le_antisymm (hb.trans hT) (ha.trans hab)
      subst ha0; subst hb0
      simp [show ∀ x : ℝ, ¬ (0 < x ∧ x ≤ 0) from fun x hx ↦ not_lt_of_ge hx.2 hx.1]
  have hmem := hH.2
  rw [hbot, Submodule.mem_bot] at hmem
  filter_upwards [hH.1.coeFn_toLp, Lp.ext_iff.1 hmem,
    Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)] with p h1 h2 h3
  exact h1.symm.trans (h2.trans h3)

private noncomputable def clampFun (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_clampFun_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampFun M x| ≤ |x| := by
  dsimp [clampFun]; rw [abs_le]
  by_cases h1 : x ≤ M <;> by_cases h2 : -M ≤ x
  · simp [min_eq_right h1, max_eq_right h2, neg_abs_le x, le_abs_self x]
  · simp only [min_eq_right (le_trans (by linarith) hM), max_eq_left (by linarith : x ≤ -M)]
    exact ⟨by linarith [neg_abs_le x], by linarith [abs_nonneg x]⟩
  · have h1' : M ≤ x := (not_le.mp h1).le
    simp only [min_eq_left h1', max_eq_right (by linarith : -M ≤ M)]
    exact ⟨by linarith [abs_nonneg x], h1'.trans (le_abs_self x)⟩
  · exfalso; linarith

private lemma abs_clampFun_le_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampFun M x| ≤ M := by
  dsimp [clampFun]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampFun_tendsto {x : ℝ} :
    Tendsto (fun M : ℕ ↦ clampFun (M : ℝ) x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with M hM
  have hxM : |x| ≤ (M : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hM)
  simp [clampFun, min_eq_right ((le_abs_self x).trans hxM),
    max_eq_right (by linarith [neg_abs_le x] : -(M : ℝ) ≤ x)]

private noncomputable def boxAvg (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    (H : ℝ × ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (boxArea T n)⁻¹ * ∫ z in boxSet T n k j, H z ω ∂posHalfLineSpaceTimeMeasure

private lemma integrableOn_boxSet_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    Integrable (Function.uncurry H)
      ((posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)).prod μ) := by
  have : IsFiniteMeasure (posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_boxSet hT.le]; exact ENNReal.ofReal_lt_top⟩
  exact (hH.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integrable
    (by norm_num)

private lemma aestronglyMeasurable_boxAvg {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    AEStronglyMeasurable (boxAvg T n k j H) μ :=
  ((integrableOn_boxSet_of_memLp hT n k j hH).integral_prod_right).aestronglyMeasurable.const_mul _

private lemma boxAvg_congr_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    boxAvg T n k j H₁ =ᵐ[μ] boxAvg T n k j H₂ := by
  have hswap :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [hswap] with ω hω
  dsimp [boxAvg]; congr 1
  exact setIntegral_congr_ae (measurableSet_boxSet T n k j)
    (hω.mono fun z hz _ ↦ hz)

private lemma boxAvg_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h1 : MemLp (Function.uncurry H₁) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (h2 : MemLp (Function.uncurry H₂) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    boxAvg T n k j (H₁ + H₂) =ᵐ[μ] boxAvg T n k j H₁ + boxAvg T n k j H₂ := by
  filter_upwards [(integrableOn_boxSet_of_memLp hT n k j h1).prod_left_ae,
    (integrableOn_boxSet_of_memLp hT n k j h2).prod_left_ae] with ω hω1 hω2
  simp only [boxAvg, Pi.add_apply]
  have hadd : (∫ z in boxSet T n k j, (H₁ z ω + H₂ z ω) ∂posHalfLineSpaceTimeMeasure) =
      (∫ z in boxSet T n k j, H₁ z ω ∂posHalfLineSpaceTimeMeasure) +
      (∫ z in boxSet T n k j, H₂ z ω ∂posHalfLineSpaceTimeMeasure) :=
    integral_add hω1 hω2
  rw [hadd, mul_add]

omit mΩ in
private lemma boxAvg_smul (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    (r : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    boxAvg T n k j (r • H) = r • boxAvg T n k j H := by
  ext ω; simp only [boxAvg, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

private lemma boxAvg_sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h1 : MemLp (Function.uncurry H₁) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (h2 : MemLp (Function.uncurry H₂) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    boxAvg T n k j (H₁ - H₂) =ᵐ[μ] boxAvg T n k j H₁ - boxAvg T n k j H₂ := by
  have hsm_lp : MemLp (Function.uncurry ((-1 : ℝ) • H₂)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [show Function.uncurry ((-1 : ℝ) • H₂) = (-1 : ℝ) • Function.uncurry H₂ from rfl]
    exact h2.const_smul (-1 : ℝ)
  have h := boxAvg_add hT n k j h1 hsm_lp
  filter_upwards [h] with ω hω
  have hsm := congrFun (boxAvg_smul T n k j (-1 : ℝ) H₂) ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hω hsm
  have heq : H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ := by ext z ω; simp [sub_eq_add_neg]
  rw [heq, hω, hsm]; simp [sub_eq_add_neg]

private lemma lintegral_boxAvg_sq_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H : ℝ × ℝ → Ω → ℝ} (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    ENNReal.ofReal (boxArea T n) * ∫⁻ ω, ‖boxAvg T n k j H ω‖ₑ ^ 2 ∂μ ≤
      ∫⁻ zω in boxSet T n k j ×ˢ (univ : Set Ω), ‖H zω.1 zω.2‖ₑ ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  have hmeas_prod : AEMeasurable (Function.uncurry H)
      ((posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)).prod μ) :=
    hH.aestronglyMeasurable.aemeasurable.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmeas_slice : ∀ᵐ ω ∂μ, AEMeasurable (fun z ↦ H z ω)
      (posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)) := by
    rcases hmeas_prod with ⟨g, hg, hge⟩
    have hsw : ∀ᵐ ω ∂μ, ∀ᵐ z ∂(posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)),
        H z ω = g (z, ω) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hge)
    exact hsw.mono fun ω hω ↦ ⟨fun z ↦ g (z, ω), hg.comp measurable_prodMk_right, hω⟩
  have htoReal : (posHalfLineSpaceTimeMeasure (boxSet T n k j)).toReal = boxArea T n := by
    rw [measure_boxSet hT.le, ENNReal.toReal_ofReal (boxArea_pos hT n).le]
  calc ENNReal.ofReal (boxArea T n) * ∫⁻ ω, ‖boxAvg T n k j H ω‖ₑ ^ 2 ∂μ
      = ∫⁻ ω, ENNReal.ofReal (boxArea T n) * ‖boxAvg T n k j H ω‖ₑ ^ 2 ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ω, ∫⁻ z in boxSet T n k j, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ := by
        refine lintegral_mono_ae (hmeas_slice.mono fun ω hω ↦ ?_)
        rw [← measure_boxSet hT.le n k j, boxAvg, ← htoReal]
        exact enorm_boxAvg_sq_le hω (htoReal.symm ▸ boxArea_pos hT n)
          (by rw [measure_boxSet hT.le]; exact ENNReal.ofReal_ne_top)
    _ = ∫⁻ zω in boxSet T n k j ×ˢ (univ : Set Ω), ‖H zω.1 zω.2‖ₑ ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
        rw [← Measure.restrict_prod_eq_prod_univ (boxSet T n k j)]
        have hm : AEMeasurable (fun zω : (ℝ × ℝ) × Ω ↦ ‖H zω.1 zω.2‖ₑ ^ 2)
            ((posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)).prod μ) :=
          hmeas_prod.eNorm.pow_const 2
        exact (lintegral_prod_symm (fun zω : (ℝ × ℝ) × Ω ↦ ‖H zω.1 zω.2‖ₑ ^ 2) hm).symm

private lemma memLp_boxAvg {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    {H : ℝ × ℝ → Ω → ℝ} (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    MemLp (boxAvg T n k j H) 2 μ ∧
      eLpNorm (boxAvg T n k j H) 2 μ ≤
        ENNReal.ofReal ((boxArea T n)⁻¹) ^ (1 / (2 : ℝ)) *
          eLpNorm (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hle := lintegral_boxAvg_sq_le hT n k j hH
  have harea_pos : 0 < boxArea T n := boxArea_pos hT n
  have hlin : ∫⁻ ω, ‖boxAvg T n k j H ω‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (boxArea T n)⁻¹ *
        ∫⁻ zω, ‖Function.uncurry H zω‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    have hmul := mul_le_mul_of_nonneg_left hle
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (boxArea T n)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le),
      inv_mul_cancel₀ harea_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
    simp only [ENNReal.rpow_two]
    exact hmul.trans (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le)
  have help_le : eLpNorm (boxAvg T n k j H) 2 μ ≤
      ENNReal.ofReal ((boxArea T n)⁻¹) ^ (1 / (2 : ℝ)) *
        eLpNorm (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (aestronglyMeasurable_boxAvg hT n k j hH),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ ω, ‖boxAvg T n k j H ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (boxArea T n)⁻¹ *
            ∫⁻ zω, ‖Function.uncurry H zω‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ)) ^
              (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlin (by positivity)
      _ = ENNReal.ofReal ((boxArea T n)⁻¹) ^ (1 / (2 : ℝ)) *
            (∫⁻ zω, ‖Function.uncurry H zω‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ)) ^
              (1 / (2 : ℝ)) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hlt : eLpNorm (boxAvg T n k j H) 2 μ < ⊤ :=
    help_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hH.eLpNorm_lt_top)
  exact ⟨hlt, help_le⟩

private lemma condExp_boxAvg_eq_of_predictable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n))
    (j : Fin (2 * n * 2 ^ n)) {t : ℝ} (hbt : dyadicTime T n k.succ ≤ t)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    μ[boxAvg T n k j H | ℱ t] =ᵐ[μ] boxAvg T n k j H := by
  let νμ := posHalfLineSpaceTimeMeasure.prod μ
  let K : Submodule ℝ (Lp ℝ 2 νμ) :=
    { carrier := {u | μ[boxAvg T n k j (Function.curry (⇑u)) | ℱ t] =ᵐ[μ]
        boxAvg T n k j (Function.curry (⇑u))}
      zero_mem' := by
        have h0 : boxAvg T n k j (Function.curry (⇑(0 : Lp ℝ 2 νμ))) =ᵐ[μ] 0 := by
          have hz := boxAvg_congr_ae T n k j (H₁ := Function.curry (⇑(0 : Lp ℝ 2 νμ)))
            (H₂ := (0 : ℝ × ℝ → Ω → ℝ)) (Lp.coeFn_zero ℝ 2 νμ)
          refine hz.trans (.of_forall fun ω ↦ ?_); simp [boxAvg]
        exact (condExp_congr_ae h0).trans ((EventuallyEq.of_eq condExp_zero).trans h0.symm)
      add_mem' := fun {u v} hu hv ↦ by
        have hu_mem : MemLp (Function.uncurry (Function.curry (⇑u))) 2 νμ := Lp.memLp u
        have hv_mem : MemLp (Function.uncurry (Function.curry (⇑v))) 2 νμ := Lp.memLp v
        have hadd : boxAvg T n k j (Function.curry (⇑(u + v))) =ᵐ[μ]
            boxAvg T n k j (Function.curry (⇑u)) + boxAvg T n k j (Function.curry (⇑v)) :=
          (boxAvg_congr_ae T n k j (Lp.coeFn_add u v)).trans
            (boxAvg_add hT n k j hu_mem hv_mem)
        have hi1 := ((memLp_boxAvg hT n k j hu_mem).1).integrable (by norm_num)
        have hi2 := ((memLp_boxAvg hT n k j hv_mem).1).integrable (by norm_num)
        exact (condExp_congr_ae hadd).trans ((condExp_add hi1 hi2 _).trans
          ((hu.add hv).trans hadd.symm))
      smul_mem' := fun r {u} hu ↦ by
        have hsm : boxAvg T n k j (Function.curry (⇑(r • u))) =ᵐ[μ]
            r • boxAvg T n k j (Function.curry (⇑u)) :=
          (boxAvg_congr_ae T n k j (Lp.coeFn_smul r u)).trans
            (.of_forall (congrFun (boxAvg_smul T n k j r (Function.curry (⇑u)))))
        exact (condExp_congr_ae hsm).trans ((condExp_smul r _ _).trans
          ((hu.const_smul r).trans hsm.symm)) }
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 νμ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq v hseq hv_lim
    let C : ℝ≥0∞ := 2 * ENNReal.ofReal ((boxArea T n)⁻¹) ^ (1 / (2 : ℝ))
    have hC_ne_top : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have hdiff_bound : ∀ m : ℕ, eLpNorm (μ[boxAvg T n k j (Function.curry (⇑v)) | ℱ t] -
        boxAvg T n k j (Function.curry (⇑v))) 2 μ ≤ C * eLpNorm (⇑(v - seq m)) 2 νμ := by
      intro m
      have hv_mem : MemLp (Function.uncurry (Function.curry (⇑v))) 2 νμ := Lp.memLp v
      have hsm_mem : MemLp (Function.uncurry (Function.curry (⇑(seq m)))) 2 νμ := Lp.memLp (seq m)
      have hsub_lp : MemLp (Function.uncurry (Function.curry (⇑(v - seq m)))) 2 νμ :=
        Lp.memLp (v - seq m)
      have hsub : boxAvg T n k j (Function.curry (⇑(v - seq m))) =ᵐ[μ]
          boxAvg T n k j (Function.curry (⇑v)) -
            boxAvg T n k j (Function.curry (⇑(seq m))) :=
        (boxAvg_congr_ae T n k j (Lp.coeFn_sub v (seq m))).trans
          (boxAvg_sub hT n k j hv_mem hsm_mem)
      have hce := (condExp_congr_ae (m := ℱ t) hsub).trans (condExp_sub
        ((memLp_boxAvg hT n k j hv_mem).1.integrable (by norm_num))
        ((memLp_boxAvg hT n k j hsm_mem).1.integrable (by norm_num)) (ℱ t))
      have hdiff_eq : μ[boxAvg T n k j (Function.curry (⇑v)) | ℱ t] -
          boxAvg T n k j (Function.curry (⇑v)) =ᵐ[μ]
          μ[boxAvg T n k j (Function.curry (⇑(v - seq m))) | ℱ t] -
            boxAvg T n k j (Function.curry (⇑(v - seq m))) := by
        filter_upwards [hce, hsub, hseq m] with ω h1 h2 h3
        simp only [Pi.sub_apply] at h1 h2 ⊢; rw [h1, h2, h3]; ring
      rw [eLpNorm_congr_ae hdiff_eq]
      have htri := eLpNorm_sub_le (μ := μ)
        (f := μ[boxAvg T n k j (Function.curry (⇑(v - seq m))) | ℱ t])
        (g := boxAvg T n k j (Function.curry (⇑(v - seq m)))) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hce_le := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := ℱ t)
        (boxAvg T n k j (Function.curry (⇑(v - seq m)))) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hba_le := (memLp_boxAvg hT n k j hsub_lp).2
      calc eLpNorm (μ[boxAvg T n k j (Function.curry (⇑(v - seq m))) | ℱ t] -
            boxAvg T n k j (Function.curry (⇑(v - seq m)))) 2 μ
          ≤ eLpNorm (μ[boxAvg T n k j (Function.curry (⇑(v - seq m))) | ℱ t]) 2 μ +
              eLpNorm (boxAvg T n k j (Function.curry (⇑(v - seq m)))) 2 μ := htri
        _ ≤ 2 * eLpNorm (boxAvg T n k j (Function.curry (⇑(v - seq m)))) 2 μ := by
              rw [two_mul]; exact add_le_add hce_le le_rfl
        _ ≤ C * eLpNorm (⇑(v - seq m)) 2 νμ := by
              dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hba_le bot_le
    have hnorm_tend : Tendsto (fun m ↦ eLpNorm (⇑(v - seq m)) 2 νμ) atTop (𝓝 0) := by
      have hdist_tend : Tendsto (fun m ↦ ENNReal.ofReal (dist v (seq m))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        have h0 := (tendsto_iff_dist_tendsto_zero.mp hv_lim).congr fun m ↦ dist_comm (seq m) v
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      refine hdist_tend.congr fun m ↦ ?_
      rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hzero : eLpNorm (μ[boxAvg T n k j (Function.curry (⇑v)) | ℱ t] -
        boxAvg T n k j (Function.curry (⇑v))) 2 μ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa [mul_zero] using ENNReal.Tendsto.const_mul hnorm_tend (Or.inr hC_ne_top))
        hdiff_bound) bot_le
    filter_upwards [(eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp hzero] with ω hω
    exact sub_eq_zero.mp hω
  have hle : lineWalshPredictableSubspace μ ℱ T ≤ K := by
    refine Submodule.topologicalClosure_minimal (s := _) (t := K) (Submodule.span_le.mpr ?_)
      hK_closed
    rintro u (⟨ψ, _, h_lp, _, rfl⟩ | ⟨a, b, φ, Y, h_lp, _, _, _, _, hY_meas, hY_top, rfl⟩)
    · have hconst : boxAvg T n k j (Function.curry (⇑(h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1))))
          =ᵐ[μ] fun _ ↦ detBoxAvg T n k j ψ :=
        (boxAvg_congr_ae T n k j h_lp.coeFn_toLp).trans (Eventually.of_forall fun _ ↦ rfl)
      have hce_c : μ[fun _ : Ω ↦ detBoxAvg T n k j ψ | ℱ t] =ᵐ[μ] fun _ ↦ detBoxAvg T n k j ψ :=
        EventuallyEq.of_eq (condExp_const (ℱ.le t) (detBoxAvg T n k j ψ))
      exact (condExp_congr_ae hconst).trans (hce_c.trans hconst.symm)
    · let G : ℝ × ℝ → Ω → ℝ := fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0
      have hG_eq : boxAvg T n k j (Function.curry (⇑(h_lp.toLp (Function.uncurry G)))) =ᵐ[μ]
          boxAvg T n k j G := boxAvg_congr_ae T n k j h_lp.coeFn_toLp
      refine (condExp_congr_ae hG_eq).trans ?_
      have hce_G : μ[boxAvg T n k j G | ℱ t] =ᵐ[μ] boxAvg T n k j G := by
        by_cases hab : a < dyadicTime T n k.succ
        · have hpull : boxAvg T n k j G =
              fun ω ↦ (detBoxAvg T n k j (slabKernel a b φ)) * Y ω := by
            ext ω; rw [boxAvg, detBoxAvg_def]
            have hfn : (fun z : ℝ × ℝ ↦ G z ω) = fun z ↦ slabKernel a b φ z * Y ω := by
              ext z; by_cases hz : a < z.1 ∧ z.1 ≤ b
              · simp [G, hz]
              · simp [G, hz]
            rw [hfn, integral_mul_const]; ring
          have hY_meas_t : Measurable[ℱ t] Y := hY_meas.mono (ℱ.mono (hab.le.trans hbt)) le_rfl
          have hsm : StronglyMeasurable[ℱ t] (boxAvg T n k j G) := by
            rw [hpull]; exact (measurable_const.mul hY_meas_t).stronglyMeasurable
          have hint : Integrable (boxAvg T n k j G) μ := by
            rw [hpull]; exact (hY_top.integrable le_top).const_mul _
          exact Eventually.of_forall (congrFun (condExp_of_stronglyMeasurable (ℱ.le t) hsm hint))
        · have h0 : boxAvg T n k j G = 0 := by
            ext ω; simp only [boxAvg, Pi.zero_apply]
            have hz0 : ∀ z ∈ boxSet T n k j, G z ω = 0 := fun z hz ↦ by
              have : ¬ (a < z.1 ∧ z.1 ≤ b) := fun h ↦ hab (h.1.trans_le hz.1.2)
              simp [G, this]
            rw [setIntegral_eq_zero_of_forall_eq_zero hz0, mul_zero]
          rw [h0]; exact EventuallyEq.of_eq condExp_zero
      exact hce_G.trans hG_eq.symm
  have hmem : hH.1.toLp (Function.uncurry H) ∈ K := hle hH.2
  have hba_eq : boxAvg T n k j (Function.curry (⇑(hH.1.toLp (Function.uncurry H)))) =ᵐ[μ]
      boxAvg T n k j H := boxAvg_congr_ae T n k j hH.1.coeFn_toLp
  exact (condExp_congr_ae hba_eq.symm).trans (hmem.trans hba_eq)

private noncomputable def boxCondExpCoeff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (n : ℕ) (H : ℝ × ℝ → Ω → ℝ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)) (ω : Ω) : ℝ :=
  if hk : 0 < (k : ℕ) then
    (μ[boxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j H | ℱ (dyadicTime T n k.castSucc)]) ω
  else 0

private noncomputable def boxCondExpApprox (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (n : ℕ) (H : ℝ × ℝ → Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin (2 ^ n), slabIntegrand (dyadicTime T n k.castSucc) (dyadicTime T n k.succ)
    (spatialBoxInd n) (boxCondExpCoeff μ ℱ T n H k) z ω

private noncomputable def approxSlabGrid {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T) (n : ℕ) (M : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    WalshSlabGrid ℱ μ T where
  K := 2 ^ n
  t := dyadicTime T n
  t_nonneg := dyadicTime_nonneg hT.le n 0
  t_mono := dyadicTime_mono hT.le n
  t_le := dyadicTime_le hT.le n (Fin.last (2 ^ n))
  m _ := 2 * n * 2 ^ n
  φ _ j := spatialBoxInd n j
  hφ _ j := memLp_spatialBoxInd n j
  Y k j ω := clampFun M (boxCondExpCoeff μ ℱ T n H k j ω)
  hY_meas k j := by
    by_cases hk : 0 < (k : ℕ)
    · simp only [boxCondExpCoeff, dite_eq_left hk]
      exact (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
        stronglyMeasurable_condExp.measurable
    · simp only [boxCondExpCoeff, dite_eq_right hk]; exact measurable_const
  hY_top k j := by
    by_cases hM : 0 ≤ M
    · refine memLp_top_of_bound ?_ M (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_clampFun_le_bound hM _)
      by_cases hk : 0 < (k : ℕ)
      · simp only [boxCondExpCoeff, dite_eq_left hk]
        exact ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
          (stronglyMeasurable_condExp.mono (ℱ.le _)).measurable).aestronglyMeasurable
      · simp only [boxCondExpCoeff, dite_eq_right hk]; exact aestronglyMeasurable_const
    · have hconst : ∀ ω, clampFun M (boxCondExpCoeff μ ℱ T n H k j ω) = -M := fun ω ↦ by
        dsimp [clampFun]; rw [max_eq_left]; exact (min_le_left _ _).trans (by linarith)
      simp_rw [hconst]; exact memLp_const (-M)

private lemma boxCondExpApprox_apply_of_mem {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (H : ℝ × ℝ → Ω → ℝ)
    {k : Fin (2 ^ n)} {j : Fin (2 * n * 2 ^ n)} {z : ℝ × ℝ}
    (hz : z ∈ boxSet T n k j) (ω : Ω) :
    boxCondExpApprox μ ℱ T n H z ω = boxCondExpCoeff μ ℱ T n H k j ω := by
  rw [boxCondExpApprox, Finset.sum_eq_single k]
  · rw [slabIntegrand_def, ite_eq_left (mem_Ioc.mp hz.1), Finset.sum_eq_single j]
    · rw [spatialBoxInd_of_mem hz.2, one_mul]
    · intro j' _ hne
      have hnot : z.2 ∉ Ioc (spatialBoxLeft n j') (spatialBoxRight n j') :=
        Set.disjoint_left.mp (spatialBox_pairwiseDisjoint n (mem_univ j) (mem_univ j') hne.symm)
          hz.2
      rw [spatialBoxInd_of_notMem hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k' _ hne
    have hnot : z.1 ∉ Ioc (dyadicTime T n k'.castSucc) (dyadicTime T n k'.succ) :=
      Set.disjoint_left.mp (dyadicTime_pairwiseDisjoint hT n (mem_univ k) (mem_univ k') hne.symm)
        hz.1
    rw [slabIntegrand_def, ite_eq_right (fun h ↦ hnot (mem_Ioc.mpr h))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma boxCondExpApprox_apply_of_notMem {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    (T : ℝ) (n : ℕ) (H : ℝ × ℝ → Ω → ℝ) {z : ℝ × ℝ}
    (hz : ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)), z ∉ boxSet T n k j) (ω : Ω) :
    boxCondExpApprox μ ℱ T n H z ω = 0 := by
  rw [boxCondExpApprox]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hsk : dyadicTime T n k.castSucc < z.1 ∧ z.1 ≤ dyadicTime T n k.succ
  · rw [slabIntegrand_def, ite_eq_left hsk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (spatialBoxLeft n j < z.2 ∧ z.2 ≤ spatialBoxRight n j) :=
      fun hxj ↦ hz k j ⟨hsk, hxj⟩
    rw [spatialBoxInd_of_notMem hnot, zero_mul]
  · rw [slabIntegrand_def, ite_eq_right hsk]

private lemma approxSlabGrid_integrand_apply_of_mem {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) (n : ℕ) (M : ℝ) (H : ℝ × ℝ → Ω → ℝ)
    {k : Fin (2 ^ n)} {j : Fin (2 * n * 2 ^ n)} {z : ℝ × ℝ}
    (hz : z ∈ boxSet T n k j) (ω : Ω) :
    (approxSlabGrid (μ := μ) ℱ hT n M H).integrand z ω =
      clampFun M (boxCondExpCoeff μ ℱ T n H k j ω) := by
  rw [WalshSlabGrid.integrand_def]
  change (∑ k' : Fin (2 ^ n), slabIntegrand (dyadicTime T n k'.castSucc) (dyadicTime T n k'.succ)
    (spatialBoxInd n) (fun j' ω' ↦ clampFun M (boxCondExpCoeff μ ℱ T n H k' j' ω')) z ω) = _
  rw [Finset.sum_eq_single k]
  · rw [slabIntegrand_def, ite_eq_left (mem_Ioc.mp hz.1), Finset.sum_eq_single j]
    · rw [spatialBoxInd_of_mem hz.2, one_mul]
    · intro j' _ hne
      have hnot : z.2 ∉ Ioc (spatialBoxLeft n j') (spatialBoxRight n j') :=
        Set.disjoint_left.mp (spatialBox_pairwiseDisjoint n (mem_univ j) (mem_univ j') hne.symm)
          hz.2
      rw [spatialBoxInd_of_notMem hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k' _ hne
    have hnot : z.1 ∉ Ioc (dyadicTime T n k'.castSucc) (dyadicTime T n k'.succ) :=
      Set.disjoint_left.mp (dyadicTime_pairwiseDisjoint hT.le n (mem_univ k) (mem_univ k') hne.symm)
        hz.1
    rw [slabIntegrand_def, ite_eq_right (fun h ↦ hnot (mem_Ioc.mpr h))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma approxSlabGrid_integrand_apply_of_notMem {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) (n : ℕ) (M : ℝ) (H : ℝ × ℝ → Ω → ℝ)
    {z : ℝ × ℝ} (hz : ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)), z ∉ boxSet T n k j)
    (ω : Ω) :
    (approxSlabGrid (μ := μ) ℱ hT n M H).integrand z ω = 0 := by
  rw [WalshSlabGrid.integrand_def]
  change (∑ k : Fin (2 ^ n), slabIntegrand (dyadicTime T n k.castSucc) (dyadicTime T n k.succ)
    (spatialBoxInd n) (fun j' ω' ↦ clampFun M (boxCondExpCoeff μ ℱ T n H k j' ω')) z ω) = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hsk : dyadicTime T n k.castSucc < z.1 ∧ z.1 ≤ dyadicTime T n k.succ
  · rw [slabIntegrand_def, ite_eq_left hsk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (spatialBoxLeft n j < z.2 ∧ z.2 ≤ spatialBoxRight n j) :=
      fun hxj ↦ hz k j ⟨hsk, hxj⟩
    rw [spatialBoxInd_of_notMem hnot, zero_mul]
  · rw [slabIntegrand_def, ite_eq_right hsk]

private lemma boxCondExpApprox_memLp_and_contraction {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T) (n : ℕ) {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    MemLp (Function.uncurry (boxCondExpApprox μ ℱ T n H)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) ∧
      eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n H)) 2
          (posHalfLineSpaceTimeMeasure.prod μ) ≤
        eLpNorm (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hcoeff_lp : ∀ k j, MemLp (boxCondExpCoeff μ ℱ T n H k j) 2 μ := fun k j ↦ by
    by_cases hk : 0 < (k : ℕ)
    · rw [show boxCondExpCoeff μ ℱ T n H k j =
          μ[boxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j H | ℱ (dyadicTime T n k.castSucc)] from
          funext fun ω ↦ dite_eq_left hk]
      exact (memLp_boxAvg hT n ⟨(k : ℕ) - 1, by omega⟩ j hH).1.condExp (by norm_num)
    · rw [show boxCondExpCoeff μ ℱ T n H k j = 0 from funext fun ω ↦ dite_eq_right hk]
      exact MemLp.zero
  have hmeas_tot : AEStronglyMeasurable (Function.uncurry (boxCondExpApprox μ ℱ T n H))
      (posHalfLineSpaceTimeMeasure.prod μ) := by
    have hfn : Function.uncurry (boxCondExpApprox μ ℱ T n H) = fun zω ↦
        ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
          ((boxSet T n p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) zω.1) *
            boxCondExpCoeff μ ℱ T n H p.1 p.2 zω.2 := by
      ext ⟨z, ω⟩
      by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
      · rcases hmem with ⟨⟨k, j⟩, hz⟩
        rw [Function.uncurry_apply_pair, boxCondExpApprox_apply_of_mem hT.le n H hz ω,
          Finset.sum_eq_single (k, j)]
        · simp [indicator_of_mem hz]
        · intro p _ hne
          have hnot : z ∉ boxSet T n p.1 p.2 :=
            Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
              hne.symm) hz
          simp [indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hmem
        rw [Function.uncurry_apply_pair,
          boxCondExpApprox_apply_of_notMem T n H (fun k j ↦ hmem (k, j)) ω]
        symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp [indicator_of_notMem (hmem p)]
    rw [hfn]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ ↦ ?_
    exact (aestronglyMeasurable_const.indicator
      (measurableSet_boxSet T n p.1 p.2)).comp_fst.mul
      (hcoeff_lp p.1 p.2).aestronglyMeasurable.comp_snd
  have hsq_pt : ∀ zω : (ℝ × ℝ) × Ω,
      ‖Function.uncurry (boxCondExpApprox μ ℱ T n H) zω‖ₑ ^ (2 : ℝ) =
        ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
          ((boxSet T n p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) zω.1) *
            ‖boxCondExpCoeff μ ℱ T n H p.1 p.2 zω.2‖ₑ ^ 2 := fun ⟨z, ω⟩ ↦ by
    rw [ENNReal.rpow_two]
    by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
    · rcases hmem with ⟨⟨k, j⟩, hz⟩
      rw [Function.uncurry_apply_pair, boxCondExpApprox_apply_of_mem hT.le n H hz ω,
        Finset.sum_eq_single (k, j)]
      · simp [indicator_of_mem hz]
      · intro p _ hne
        have hnot : z ∉ boxSet T n p.1 p.2 :=
          Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
            hne.symm) hz
        simp [indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hmem
      rw [Function.uncurry_apply_pair,
        boxCondExpApprox_apply_of_notMem T n H (fun k j ↦ hmem (k, j)) ω]
      symm; simp only [eNorm_zero, zero_pow two_ne_zero]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [indicator_of_notMem (hmem p)]
  have hlin : ∫⁻ zω, ‖Function.uncurry (boxCondExpApprox μ ℱ T n H) zω‖ₑ ^ (2 : ℝ)
      ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
      ∫⁻ zω, ‖Function.uncurry H zω‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    simp_rw [hsq_pt]
    rw [lintegral_finsetSum' Finset.univ fun p _ ↦
      ((aemeasurable_const.indicator (measurableSet_boxSet T n p.1 p.2)).comp_fst).mul
        (((hcoeff_lp p.1 p.2).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2).comp_snd)]
    let S := Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ 0 < (p.1 : ℕ))
    have hterm : ∀ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
        ∫⁻ zω : (ℝ × ℝ) × Ω,
          ((boxSet T n p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) zω.1) *
            ‖boxCondExpCoeff μ ℱ T n H p.1 p.2 zω.2‖ₑ ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
        if p ∈ S then
          ∫⁻ zω in boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ×ˢ (univ : Set Ω),
            ‖H zω.1 zω.2‖ₑ ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)
        else 0 := fun p ↦ by
      rw [lintegral_prod_mul (aemeasurable_const.indicator (measurableSet_boxSet T n p.1 p.2))
          ((hcoeff_lp p.1 p.2).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2),
        lintegral_indicator (measurableSet_boxSet T n p.1 p.2), setLIntegral_one,
        measure_boxSet hT.le]
      by_cases hk : 0 < (p.1 : ℕ)
      · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hk⟩
        rw [ite_eq_left hpS]
        have hce_le : ∫⁻ ω, ‖boxCondExpCoeff μ ℱ T n H p.1 p.2 ω‖ₑ ^ 2 ∂μ ≤
            ∫⁻ ω, ‖boxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 H ω‖ₑ ^ 2 ∂μ := by
          have h1 := eLpNorm_condExp_le_eLpNorm (μ := μ)
            (m := ℱ (dyadicTime T n p.1.castSucc))
            (boxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 H) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          have hpow := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
              (stronglyMeasurable_condExp.mono (ℱ.le _)).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
              (aestronglyMeasurable_boxAvg hT n _ _ hH)] at hpow
          simp only [ENNReal.toReal_ofNat] at hpow
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one]
            at hpow
          simpa only [boxCondExpCoeff, dite_eq_left hk, ENNReal.rpow_two] using hpow
        exact (mul_le_mul_of_nonneg_left hce_le bot_le).trans
          (lintegral_boxAvg_sq_le hT n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 hH)
      · have hpS : p ∉ S := fun h ↦ hk (Finset.mem_filter.mp h).2
        rw [ite_eq_right hpS]
        have h0 : ∫⁻ ω, ‖boxCondExpCoeff μ ℱ T n H p.1 p.2 ω‖ₑ ^ 2 ∂μ = 0 := by
          simp [boxCondExpCoeff, dite_eq_right hk]
        rw [h0, mul_zero]
    calc ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
          ∫⁻ zω : (ℝ × ℝ) × Ω,
            ((boxSet T n p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) zω.1) *
              ‖boxCondExpCoeff μ ℱ T n H p.1 p.2 zω.2‖ₑ ^ 2
            ∂(posHalfLineSpaceTimeMeasure.prod μ)
        ≤ ∑ p ∈ S, ∫⁻ zω in boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ×ˢ (univ : Set Ω),
            ‖H zω.1 zω.2‖ₑ ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
          refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
          rw [← Finset.sum_filter]; simp [S]
      _ ≤ ∑ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
            ∫⁻ zω in boxSet T n q.1 q.2 ×ˢ (univ : Set Ω), ‖H zω.1 zω.2‖ₑ ^ 2
              ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
          sum_shift_box_le n fun q ↦
            ∫⁻ zω in boxSet T n q.1 q.2 ×ˢ (univ : Set Ω), ‖H zω.1 zω.2‖ₑ ^ 2
              ∂(posHalfLineSpaceTimeMeasure.prod μ)
      _ = ∫⁻ zω in ⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 * n * 2 ^ n))),
            boxSet T n q.1 q.2 ×ˢ (univ : Set Ω), ‖H zω.1 zω.2‖ₑ ^ 2
              ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
          rw [lintegral_biUnion_finset
            (fun q₁ _ q₂ _ hne ↦ Set.disjoint_left.mpr fun zω h1 h2 ↦
              Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ q₁) (mem_univ q₂) hne)
                (mem_prod.mp h1).1 (mem_prod.mp h2).1)
            (fun q _ ↦ (measurableSet_boxSet T n q.1 q.2).prod MeasurableSet.univ)]
      _ ≤ ∫⁻ zω, ‖Function.uncurry H zω‖ₑ ^ (2 : ℝ) ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
          refine (setLIntegral_le_lintegral _ _).trans_eq ?_
          simp only [ENNReal.rpow_two]; rfl
  have help_le : eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n H)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) ≤
      eLpNorm (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_tot,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hlin (by positivity)
  have hlt : eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n H)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) < ⊤ := help_le.trans_lt hH.eLpNorm_lt_top
  exact ⟨hlt, help_le⟩

private lemma approxSlabGrid_quadVar_le_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∀ᵐ ω ∂μ, ‖(approxSlabGrid (μ := μ) ℱ hT n M H).quadVar ω‖ₑ ≤
      ∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  have hall_ce : ∀ᵐ ω ∂μ, ∀ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
      (hk : 0 < (p.1 : ℕ)) →
        boxCondExpCoeff μ ℱ T n H p.1 p.2 ω =
          boxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 H ω := by
    rw [ae_all_iff]; rintro ⟨k, j⟩
    by_cases hk : 0 < (k : ℕ)
    · let kprev : Fin (2 ^ n) := ⟨(k : ℕ) - 1, by omega⟩
      have hbt : dyadicTime T n kprev.succ ≤ dyadicTime T n k.castSucc :=
        le_of_eq (dyadicTime_prev_succ T n hk)
      filter_upwards [condExp_boxAvg_eq_of_predictable hT n kprev j hbt hH] with ω hω _
      simpa only [boxCondExpCoeff, dite_eq_left hk] using hω
    · exact .of_forall fun _ h ↦ absurd h hk
  have hmeas_slice : ∀ᵐ ω ∂μ, AEMeasurable (fun z ↦ H z ω) posHalfLineSpaceTimeMeasure := by
    rcases hH.1.aestronglyMeasurable.aemeasurable with ⟨f, hf, hfe⟩
    have hsw : ∀ᵐ ω ∂μ, ∀ᵐ z ∂posHalfLineSpaceTimeMeasure, H z ω = f (z, ω) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfe)
    exact hsw.mono fun ω hω ↦ ⟨fun z ↦ f (z, ω), hf.comp measurable_prodMk_right, hω⟩
  let S := Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ 0 < (p.1 : ℕ))
  filter_upwards [hall_ce, hmeas_slice] with ω hce hω_meas
  let g := approxSlabGrid (μ := μ) ℱ hT n M H
  have hqv_eq : ‖g.quadVar ω‖ₑ =
      ∑ p ∈ S, ENNReal.ofReal (boxArea T n) *
        ‖clampFun M (boxCondExpCoeff μ ℱ T n H p.1 p.2 ω)‖ₑ ^ 2 := by
    rw [g.quadVar_eq_integral_sq ω, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hint_g : Integrable (fun z ↦ g.integrand z ω ^ 2) posHalfLineSpaceTimeMeasure := by
      have hsq : (fun z ↦ g.integrand z ω ^ 2) = fun z ↦
          ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
            (boxSet T n p.1 p.2).indicator
              (fun _ ↦ clampFun M (boxCondExpCoeff μ ℱ T n H p.1 p.2 ω) ^ 2) z := by
        ext z
        by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
        · rcases hmem with ⟨⟨k, j⟩, hz⟩
          rw [approxSlabGrid_integrand_apply_of_mem hT n M H hz ω, Finset.sum_eq_single (k, j)]
          · simp [indicator_of_mem hz]
          · intro p _ hne
            have hnot : z ∉ boxSet T n p.1 p.2 :=
              Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
                hne.symm) hz
            simp [indicator_of_notMem hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hmem
          rw [approxSlabGrid_integrand_apply_of_notMem hT n M H (fun k j ↦ hmem (k, j)) ω,
            zero_pow two_ne_zero]
          symm; exact Finset.sum_eq_zero fun p _ ↦ by simp [indicator_of_notMem (hmem p)]
      rw [hsq]
      refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
      exact (integrableOn_const
        (by rw [measure_boxSet hT.le]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        (measurableSet_boxSet T n p.1 p.2)
    rw [ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ sq_nonneg _)]
    have hpt_enorm : ∀ z : ℝ × ℝ, ENNReal.ofReal (g.integrand z ω ^ 2) =
        ∑ p ∈ S, (boxSet T n p.1 p.2).indicator
          (fun _ ↦ ‖clampFun M (boxCondExpCoeff μ ℱ T n H p.1 p.2 ω)‖ₑ ^ 2) z := fun z ↦ by
      by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
      · rcases hmem with ⟨⟨k, j⟩, hz⟩
        rw [approxSlabGrid_integrand_apply_of_mem hT n M H hz ω]
        by_cases hk : 0 < (k : ℕ)
        · have hpS : (k, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [Finset.sum_eq_single (k, j)]
          · rw [indicator_of_mem hz, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          · intro p _ hne
            have hnot : z ∉ boxSet T n p.1 p.2 :=
              Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
                hne.symm) hz
            exact indicator_of_notMem hnot _
          · intro h; exact absurd hpS h
        · have hc0 : boxCondExpCoeff μ ℱ T n H k j ω = 0 := by
            simp [boxCondExpCoeff, dite_eq_right hk]
          have hcl0 : clampFun M 0 = 0 := by
            simp [clampFun, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
          rw [hc0, hcl0, zero_pow two_ne_zero, ENNReal.ofReal_zero]
          symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hne : p ≠ (k, j) := fun heq ↦ hk (by
            have hp0 : 0 < (p.1 : ℕ) := (Finset.mem_filter.mp hp).2
            rwa [heq] at hp0)
          have hnot : z ∉ boxSet T n p.1 p.2 :=
            Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
              hne.symm) hz
          exact indicator_of_notMem hnot _
      · push Not at hmem
        rw [approxSlabGrid_integrand_apply_of_notMem hT n M H (fun k j ↦ hmem (k, j)) ω,
          zero_pow two_ne_zero, ENNReal.ofReal_zero]
        symm; exact Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (hmem p) _
    simp_rw [hpt_enorm]
    rw [lintegral_finsetSum' S fun p _ ↦
      aemeasurable_const.indicator (measurableSet_boxSet T n p.1 p.2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [lintegral_indicator (measurableSet_boxSet T n p.1 p.2), setLIntegral_const,
      measure_boxSet hT.le, mul_comm]
  rw [hqv_eq]
  calc ∑ p ∈ S, ENNReal.ofReal (boxArea T n) *
          ‖clampFun M (boxCondExpCoeff μ ℱ T n H p.1 p.2 ω)‖ₑ ^ 2
      ≤ ∑ p ∈ S, ENNReal.ofReal (boxArea T n) *
          ‖boxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 H ω‖ₑ ^ 2 := by
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ bot_le
        have hk : 0 < (p.1 : ℕ) := (Finset.mem_filter.mp hp).2
        rw [hce p hk]
        refine pow_le_pow_left' ?_ 2
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_clampFun_le hM _)
    _ ≤ ∑ p ∈ S, ∫⁻ z in boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2, ‖H z ω‖ₑ ^ 2
          ∂posHalfLineSpaceTimeMeasure := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have htoReal : (posHalfLineSpaceTimeMeasure
            (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2)).toReal = boxArea T n := by
          rw [measure_boxSet hT.le, ENNReal.toReal_ofReal (boxArea_pos hT n).le]
        rw [← measure_boxSet hT.le n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2, boxAvg, ← htoReal]
        exact enorm_boxAvg_sq_le (hω_meas.mono_measure Measure.restrict_le_self)
          (htoReal.symm ▸ boxArea_pos hT n)
          (by rw [measure_boxSet hT.le]; exact ENNReal.ofReal_ne_top)
    _ ≤ ∑ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
          ∫⁻ z in boxSet T n q.1 q.2, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure :=
        sum_shift_box_le n fun q ↦
          ∫⁻ z in boxSet T n q.1 q.2, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure
    _ = ∫⁻ z in ⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 * n * 2 ^ n))),
          boxSet T n q.1 q.2, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
        rw [lintegral_biUnion_finset
          (fun q₁ _ q₂ _ hne ↦ boxSet_pairwiseDisjoint hT.le n (mem_univ q₁) (mem_univ q₂) hne)
          (fun q _ ↦ measurableSet_boxSet T n q.1 q.2)]
    _ ≤ ∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure := setLIntegral_le_lintegral _ _

private lemma boxCondExpApprox_congr_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (n : ℕ)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    Function.uncurry (boxCondExpApprox μ ℱ T n H₁) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (boxCondExpApprox μ ℱ T n H₂) := by
  have hall : ∀ᵐ ω ∂μ, ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)),
      boxCondExpCoeff μ ℱ T n H₁ k j ω = boxCondExpCoeff μ ℱ T n H₂ k j ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
    by_cases hk : 0 < (k : ℕ)
    · filter_upwards [condExp_congr_ae (boxAvg_congr_ae T n ⟨(k : ℕ) - 1, by omega⟩ j h)] with ω hω
      simpa only [boxCondExpCoeff, dite_eq_left hk] using hω
    · exact .of_forall fun _ ↦ by
        rw [show boxCondExpCoeff μ ℱ T n H₁ k j _ = 0 from dite_eq_right hk,
          show boxCondExpCoeff μ ℱ T n H₂ k j _ = 0 from dite_eq_right hk]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with ⟨z, ω⟩ hω
  simp only [Function.uncurry_apply_pair, boxCondExpApprox, slabIntegrand_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hz : dyadicTime T n k.castSucc < z.1 ∧ z.1 ≤ dyadicTime T n k.succ
  · rw [ite_eq_left hz, ite_eq_left hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω k j]
  · rw [ite_eq_right hz, ite_eq_right hz]

private lemma boxCondExpApprox_add_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) (n : ℕ)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h1 : MemLp (Function.uncurry H₁) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (h2 : MemLp (Function.uncurry H₂) 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    Function.uncurry (boxCondExpApprox μ ℱ T n (H₁ + H₂)) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (boxCondExpApprox μ ℱ T n H₁) +
        Function.uncurry (boxCondExpApprox μ ℱ T n H₂) := by
  have hall : ∀ᵐ ω ∂μ, ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)),
      boxCondExpCoeff μ ℱ T n (H₁ + H₂) k j ω =
        boxCondExpCoeff μ ℱ T n H₁ k j ω + boxCondExpCoeff μ ℱ T n H₂ k j ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
    by_cases hk : 0 < (k : ℕ)
    · let kprev : Fin (2 ^ n) := ⟨(k : ℕ) - 1, by omega⟩
      have hce := (condExp_congr_ae (m := ℱ (dyadicTime T n k.castSucc))
          (boxAvg_add hT n kprev j h1 h2)).trans
        (condExp_add ((memLp_boxAvg hT n kprev j h1).1.integrable (by norm_num))
          ((memLp_boxAvg hT n kprev j h2).1.integrable (by norm_num)) _)
      filter_upwards [hce] with ω hω
      rw [boxCondExpCoeff, dite_eq_left hk, boxCondExpCoeff, dite_eq_left hk,
        boxCondExpCoeff, dite_eq_left hk]
      exact hω
    · exact .of_forall fun _ ↦ by
        rw [show boxCondExpCoeff μ ℱ T n (H₁ + H₂) k j _ = 0 from dite_eq_right hk,
          show boxCondExpCoeff μ ℱ T n H₁ k j _ = 0 from dite_eq_right hk,
          show boxCondExpCoeff μ ℱ T n H₂ k j _ = 0 from dite_eq_right hk, add_zero]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with ⟨z, ω⟩ hω
  simp only [Function.uncurry_apply_pair, Pi.add_apply, boxCondExpApprox, slabIntegrand_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hz : dyadicTime T n k.castSucc < z.1 ∧ z.1 ≤ dyadicTime T n k.succ
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω k j, mul_add]
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, add_zero]

private lemma boxCondExpApprox_smul_ae {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (n : ℕ) (r : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    Function.uncurry (boxCondExpApprox μ ℱ T n (r • H)) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      r • Function.uncurry (boxCondExpApprox μ ℱ T n H) := by
  have hall : ∀ᵐ ω ∂μ, ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)),
      boxCondExpCoeff μ ℱ T n (r • H) k j ω = r * boxCondExpCoeff μ ℱ T n H k j ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
    by_cases hk : 0 < (k : ℕ)
    · let kprev : Fin (2 ^ n) := ⟨(k : ℕ) - 1, by omega⟩
      have hce : μ[boxAvg T n kprev j (r • H) | ℱ (dyadicTime T n k.castSucc)] =ᵐ[μ]
          r • μ[boxAvg T n kprev j H | ℱ (dyadicTime T n k.castSucc)] := by
        rw [boxAvg_smul]; exact condExp_smul r _ _
      filter_upwards [hce] with ω hω
      simpa only [boxCondExpCoeff, dite_eq_left hk, Pi.smul_apply, smul_eq_mul] using hω
    · exact .of_forall fun _ ↦ by
        rw [show boxCondExpCoeff μ ℱ T n (r • H) k j _ = 0 from dite_eq_right hk,
          show boxCondExpCoeff μ ℱ T n H k j _ = 0 from dite_eq_right hk, mul_zero]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with ⟨z, ω⟩ hω
  simp only [Function.uncurry_apply_pair, Pi.smul_apply, smul_eq_mul, boxCondExpApprox,
    slabIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hz : dyadicTime T n k.castSucc < z.1 ∧ z.1 ≤ dyadicTime T n k.succ
  · rw [ite_eq_left hz, ite_eq_left hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω k j]; ring
  · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]

private lemma tendsto_eLpNorm_boxCondExpApprox {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    Tendsto (fun n : ℕ ↦
        eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n H) - Function.uncurry H) 2
          (posHalfLineSpaceTimeMeasure.prod μ))
      atTop (𝓝 0) := by
  let νμ := posHalfLineSpaceTimeMeasure.prod μ
  let S : Submodule ℝ (Lp ℝ 2 νμ) :=
    { carrier := {u | Tendsto (fun n : ℕ ↦
        eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑u))) - ⇑u) 2 νμ)
        atTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun n : ℕ ↦ eLpNorm
          (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(0 : Lp ℝ 2 νμ)))) -
            ⇑(0 : Lp ℝ 2 νμ)) 2 νμ) atTop (𝓝 0)
        have h0 : ∀ n, eLpNorm
            (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(0 : Lp ℝ 2 νμ)))) -
              ⇑(0 : Lp ℝ 2 νμ)) 2 νμ = 0 := fun n ↦ by
          have h1 := boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
            (H₁ := Function.curry (⇑(0 : Lp ℝ 2 νμ))) (H₂ := (0 : ℝ × ℝ → Ω → ℝ))
            (Lp.coeFn_zero ℝ 2 νμ)
          have hce0 : ∀ᵐ ω ∂μ, ∀ k j, boxCondExpCoeff μ ℱ T n (0 : ℝ × ℝ → Ω → ℝ) k j ω = 0 := by
            rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
            by_cases hk : 0 < (k : ℕ)
            · have hba0 : boxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j (0 : ℝ × ℝ → Ω → ℝ) = 0 := by
                ext ω; simp [boxAvg]
              filter_upwards [show μ[boxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j 0 |
                  ℱ (dyadicTime T n k.castSucc)] =ᵐ[μ] 0 from by
                rw [hba0]; exact EventuallyEq.of_eq condExp_zero] with ω hω
              rw [boxCondExpCoeff, dite_eq_left hk]; exact hω
            · exact .of_forall fun _ ↦ dite_eq_right hk
          have hae : Function.uncurry
                (boxCondExpApprox μ ℱ T n (Function.curry (⇑(0 : Lp ℝ 2 νμ)))) -
              ⇑(0 : Lp ℝ 2 νμ) =ᵐ[νμ] 0 := by
            filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae hce0,
              Lp.coeFn_zero ℝ 2 νμ] with ⟨z, ω⟩ hp1 hω hp3
            simp only [Pi.sub_apply, Function.uncurry_apply_pair] at hp1 ⊢
            rw [hp1, hp3, Pi.zero_apply, sub_zero, boxCondExpApprox]
            exact Finset.sum_eq_zero fun k _ ↦ by
              rw [slabIntegrand_def]; split_ifs
              · exact Finset.sum_eq_zero fun j _ ↦ by rw [hω k j, mul_zero]
              · rfl
          rw [eLpNorm_congr_ae hae, eLpNorm_zero]
        simp_rw [h0]; exact tendsto_const_nhds
      add_mem' := fun {u v} hu hv ↦ by
        change Tendsto _ atTop (𝓝 0)
        change Tendsto _ atTop (𝓝 0) at hu hv
        rw [ENNReal.tendsto_nhds_zero] at hu hv ⊢
        intro ε hε
        filter_upwards [hu (ε / 2) (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top),
          hv (ε / 2) (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)] with n hnu hnv
        have hdecomp : Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(u + v)))) -
            ⇑(u + v) =ᵐ[νμ]
            (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑u))) - ⇑u) +
              (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑v))) - ⇑v) := by
          have h1 := (boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
            (H₁ := Function.curry (⇑(u + v)))
            (H₂ := Function.curry (⇑u) + Function.curry (⇑v)) (Lp.coeFn_add u v)).trans
            (boxCondExpApprox_add_ae hT n (Lp.memLp u) (Lp.memLp v))
          filter_upwards [h1, Lp.coeFn_add u v] with p hp1 hp2
          simp only [Pi.sub_apply, Pi.add_apply] at hp1 hp2 ⊢; rw [hp1, hp2]; ring
        rw [eLpNorm_congr_ae hdecomp]
        exact (eLpNorm_add_le (by norm_num)).trans
          ((add_le_add hnu hnv).trans_eq (ENNReal.add_halves ε))
      smul_mem' := fun r {u} hu ↦ by
        change Tendsto _ atTop (𝓝 0)
        change Tendsto _ atTop (𝓝 0) at hu
        have hsm : ∀ n, eLpNorm
            (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(r • u)))) - ⇑(r • u))
              2 νμ =
            ‖r‖ₑ * eLpNorm
              (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑u))) - ⇑u) 2 νμ :=
          fun n ↦ by
          have hae : Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(r • u)))) -
              ⇑(r • u) =ᵐ[νμ]
              r • (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑u))) - ⇑u) := by
            have h1 := (boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
              (H₁ := Function.curry (⇑(r • u))) (H₂ := r • Function.curry (⇑u))
              (Lp.coeFn_smul r u)).trans
              (boxCondExpApprox_smul_ae n r (Function.curry (⇑u)))
            filter_upwards [h1, Lp.coeFn_smul r u] with p hp1 hp2
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
            rw [hp1, hp2]; ring
          rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
        simp_rw [hsm]
        simpa [mul_zero] using ENNReal.Tendsto.const_mul hu (Or.inr eNorm_ne_top) }
  have hS_closed : IsClosed (S : Set (Lp ℝ 2 νμ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq v hseq hv_lim
    change Tendsto _ atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hnorm_tend : Tendsto (fun m ↦ eLpNorm (⇑(v - seq m)) 2 νμ) atTop (𝓝 0) := by
      have hdist_tend : Tendsto (fun m ↦ ENNReal.ofReal (dist v (seq m))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        have h0 := (tendsto_iff_dist_tendsto_zero.mp hv_lim).congr fun m ↦ dist_comm (seq m) v
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      refine hdist_tend.congr fun m ↦ ?_
      rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp hnorm_tend) (ε / 4)
      (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)).exists
    have hsm : Tendsto (fun n : ℕ ↦
        eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) -
          ⇑(seq m)) 2 νμ) atTop (𝓝 0) := hseq m
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hsm) (ε / 2)
      (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)] with n hnm
    have hdecomp : Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑v))) - ⇑v =ᵐ[νμ]
        Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(v - seq m)))) +
          (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) - ⇑(seq m)) +
          (⇑(seq m) - ⇑v) := by
      have hsub : Function.uncurry (Function.curry (⇑(v - seq m))) =ᵐ[νμ]
          Function.uncurry (Function.curry (⇑v) + (-1 : ℝ) • Function.curry (⇑(seq m))) := by
        filter_upwards [Lp.coeFn_sub v (seq m)] with ⟨z, ω⟩ hp
        change ⇑(v - seq m) (z, ω) = ⇑v (z, ω) + (-1 : ℝ) * ⇑(seq m) (z, ω)
        rw [hp, Pi.sub_apply]; ring
      have hsm_lp : MemLp (Function.uncurry ((-1 : ℝ) • Function.curry (⇑(seq m)))) 2 νμ := by
        rw [show Function.uncurry ((-1 : ℝ) • Function.curry (⇑(seq m))) =
            (-1 : ℝ) • Function.uncurry (Function.curry (⇑(seq m))) from rfl]
        exact (Lp.memLp (seq m)).const_smul (-1 : ℝ)
      have h2 := (boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n hsub).trans
        (boxCondExpApprox_add_ae hT n (Lp.memLp v) hsm_lp)
      filter_upwards [h2, boxCondExpApprox_smul_ae n (-1 : ℝ) (Function.curry (⇑(seq m)))]
        with p hp1 hp2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hp1 hp2 ⊢
      rw [hp1, hp2]; ring
    rw [eLpNorm_congr_ae hdecomp]
    have hvm : MemLp (Function.uncurry (Function.curry (⇑(v - seq m)))) 2 νμ := Lp.memLp (v - seq m)
    have h1 := (boxCondExpApprox_memLp_and_contraction ℱ hT n hvm).2.trans hm
    have h3 : eLpNorm (⇑(seq m) - ⇑v) 2 νμ ≤ ε / 4 := by
      rw [show (⇑(seq m) - ⇑v) = -(⇑v - ⇑(seq m)) by
          ext p; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
        eLpNorm_neg, eLpNorm_congr_ae (Lp.coeFn_sub v (seq m)).symm]
      exact hm
    have hq : ε / 4 + ε / 4 + ε / 2 = ε := by
      have h42 : ε / 4 + ε / 4 = ε / 2 := by
        have hdiv : (ε / 2) / 2 = ε / 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv] <;>
            norm_num
        rw [← hdiv, ENNReal.add_halves]
      rw [h42, ENNReal.add_halves]
    have hadd1 := eLpNorm_add_le (μ := νμ)
      (f := Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(v - seq m)))) +
        (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) - ⇑(seq m)))
      (g := ⇑(seq m) - ⇑v) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hadd2 := eLpNorm_add_le (μ := νμ)
      (f := Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(v - seq m)))))
      (g := Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) - ⇑(seq m))
      (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    calc eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(v - seq m)))) +
            (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) - ⇑(seq m)) +
            (⇑(seq m) - ⇑v)) 2 νμ
        ≤ eLpNorm (Function.uncurry
              (boxCondExpApprox μ ℱ T n (Function.curry (⇑(v - seq m))))) 2 νμ +
            eLpNorm (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(seq m)))) -
              ⇑(seq m)) 2 νμ +
            eLpNorm (⇑(seq m) - ⇑v) 2 νμ := hadd1.trans (add_le_add hadd2 le_rfl)
      _ ≤ ε / 4 + ε / 2 + ε / 4 := add_le_add (add_le_add h1 hnm) h3
      _ = ε := by rw [add_right_comm]; exact hq
  have hle : lineWalshPredictableSubspace μ ℱ T ≤ S := by
    refine Submodule.topologicalClosure_minimal (s := _) (t := S) (Submodule.span_le.mpr ?_)
      hS_closed
    rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hb, hφ, hY_meas, hY_top, rfl⟩)
    · have hnorm_eq : ∀ n, eLpNorm
          (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(h_lp.toLp _)))) -
            ⇑(h_lp.toLp _)) 2 νμ =
          eLpNorm (detBoxApprox T n ψ - ψ) 2 posHalfLineSpaceTimeMeasure := fun n ↦ by
        have hae : Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(h_lp.toLp _)))) -
            ⇑(h_lp.toLp _) =ᵐ[νμ] fun p ↦ (detBoxApprox T n ψ - ψ) p.1 := by
          have h1 := boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
            (H₁ := Function.curry (⇑(h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1))))
            (H₂ := fun z _ ↦ ψ z) h_lp.coeFn_toLp
          have hdet : Function.uncurry (boxCondExpApprox μ ℱ T n (fun z _ ↦ ψ z)) =
              fun p ↦ detBoxApprox T n ψ p.1 := by
            ext ⟨z, ω⟩
            by_cases hmem : ∃ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n q.1 q.2
            · rcases hmem with ⟨⟨k, j⟩, hz⟩
              rw [Function.uncurry_apply_pair, boxCondExpApprox_apply_of_mem hT.le n _ hz ω]
              by_cases hk : 0 < (k : ℕ)
              · rw [detBoxApprox_apply_of_mem hT.le n ψ hk hz]
                simp only [boxCondExpCoeff, dite_eq_left hk]
                exact congrFun
                  (condExp_const (ℱ.le _) (detBoxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j ψ)) ω
              · rw [detBoxApprox_apply_of_notMem T n ψ (fun k' hk' j' hz' ↦ by
                  have hne : (k, j) ≠ (k', j') := fun h ↦ by
                    have h1 : k = k' := congrArg Prod.fst h
                    exact hk (h1 ▸ hk')
                  exact Set.disjoint_left.mp
                    (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ (k', j')) hne)
                    hz hz')]
                exact dite_eq_right hk
            · push Not at hmem
              rw [Function.uncurry_apply_pair,
                boxCondExpApprox_apply_of_notMem T n _ (fun k j ↦ hmem (k, j)) ω,
                detBoxApprox_apply_of_notMem T n ψ (fun k _ j ↦ hmem (k, j))]
          filter_upwards [h1, h_lp.coeFn_toLp] with p hp1 hp2
          simp only [Pi.sub_apply] at hp1 hp2 ⊢; rw [hp1, hdet, hp2]
        rw [eLpNorm_congr_ae hae]
        have hcomp := eLpNorm_comp_measurePreserving (p := 2)
          ((measurable_detBoxApprox T n ψ).aestronglyMeasurable.sub hψ.aestronglyMeasurable)
          (MeasureTheory.measurePreserving_fst (μ := posHalfLineSpaceTimeMeasure) (ν := μ))
        exact hcomp
      change Tendsto _ atTop (𝓝 0)
      simp_rw [hnorm_eq]
      exact tendsto_eLpNorm_detBoxApprox hT hψ hsupp
    · let G : ℝ × ℝ → Ω → ℝ := fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0
      have hG_pred : IsLinePredictableWalshIntegrand μ ℱ T G :=
        ⟨h_lp, Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
          ⟨a, b, φ, Y, h_lp, ha, hab, hb, hφ, hY_meas, hY_top, rfl⟩))⟩
      have hnorm_le : ∀ n, eLpNorm
          (Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(h_lp.toLp _)))) -
            ⇑(h_lp.toLp _)) 2 νμ ≤
          eLpNorm Y ⊤ μ *
            eLpNorm (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) 2
              posHalfLineSpaceTimeMeasure := fun n ↦ by
        have hall_ce : ∀ᵐ ω ∂μ, ∀ (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)),
            (hk : 0 < (k : ℕ)) →
              boxCondExpCoeff μ ℱ T n G k j ω =
                detBoxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j (slabKernel a b φ) * Y ω := by
          rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
          by_cases hk : 0 < (k : ℕ)
          · let kprev : Fin (2 ^ n) := ⟨(k : ℕ) - 1, by omega⟩
            have hbt : dyadicTime T n kprev.succ ≤ dyadicTime T n k.castSucc :=
              le_of_eq (dyadicTime_prev_succ T n hk)
            filter_upwards [condExp_boxAvg_eq_of_predictable hT n kprev j hbt hG_pred]
              with ω hω _
            have hpull : boxAvg T n kprev j G ω =
                detBoxAvg T n kprev j (slabKernel a b φ) * Y ω := by
              rw [boxAvg, detBoxAvg_def]
              have hfn : (fun z : ℝ × ℝ ↦ G z ω) = fun z ↦ slabKernel a b φ z * Y ω := by
                ext z; by_cases hz : a < z.1 ∧ z.1 ≤ b
                · simp [G, hz]
                · simp [G, hz]
              rw [hfn, integral_mul_const]; ring
            simpa only [boxCondExpCoeff, dite_eq_left hk, hpull] using hω
          · exact .of_forall fun _ h ↦ absurd h hk
        have hae : Function.uncurry (boxCondExpApprox μ ℱ T n (Function.curry (⇑(h_lp.toLp _)))) -
            ⇑(h_lp.toLp _) =ᵐ[νμ]
            fun p ↦ (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1 * Y p.2 := by
          have h1 := boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
            (H₁ := Function.curry (⇑(h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0))))
            (H₂ := G) h_lp.coeFn_toLp
          filter_upwards [h1, h_lp.coeFn_toLp, Measure.quasiMeasurePreserving_snd.ae hall_ce]
            with ⟨z, ω⟩ hp1 hp2 hce
          simp only [Pi.sub_apply] at hp1 hp2 ⊢
          rw [hp1, hp2]
          have hG_eq : G z ω = slabKernel a b φ z * Y ω := by
            by_cases hz : a < z.1 ∧ z.1 ≤ b
            · simp [G, hz]
            · simp [G, hz]
          have hba_eq : boxCondExpApprox μ ℱ T n G z ω =
              detBoxApprox T n (slabKernel a b φ) z * Y ω := by
            by_cases hmem : ∃ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n q.1 q.2
            · rcases hmem with ⟨⟨k, j⟩, hz⟩
              rw [boxCondExpApprox_apply_of_mem hT.le n G hz ω]
              by_cases hk : 0 < (k : ℕ)
              · rw [detBoxApprox_apply_of_mem hT.le n _ hk hz, hce k j hk]
              · rw [detBoxApprox_apply_of_notMem T n _ (fun k' hk' j' hz' ↦ by
                  have hne : (k, j) ≠ (k', j') := fun h ↦ by
                    have h1 : k = k' := congrArg Prod.fst h
                    exact hk (h1 ▸ hk')
                  exact Set.disjoint_left.mp
                    (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ (k', j')) hne)
                    hz hz')]
                rw [show boxCondExpCoeff μ ℱ T n G k j ω = 0 from dite_eq_right hk, zero_mul]
            · push Not at hmem
              rw [boxCondExpApprox_apply_of_notMem T n G (fun k j ↦ hmem (k, j)) ω,
                detBoxApprox_apply_of_notMem T n _ (fun k _ j ↦ hmem (k, j)), zero_mul]
          change boxCondExpApprox μ ℱ T n G z ω - G z ω = _
          rw [hba_eq, hG_eq]; ring
        rw [eLpNorm_congr_ae hae]
        have hY_ae : ∀ᵐ p : (ℝ × ℝ) × Ω ∂νμ, ‖Y p.2‖ₑ ≤ eLpNorm Y ⊤ μ :=
          Measure.quasiMeasurePreserving_snd.ae
            (ae_le_eLpNormEssSup.mono fun ω hω ↦ hω.trans eLpNormEssSup_le_eLpNorm_top)
        have hmeas_prod : AEStronglyMeasurable
            (fun p : (ℝ × ℝ) × Ω ↦
              (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1 * Y p.2) νμ :=
          (((measurable_detBoxApprox T n _).aestronglyMeasurable.sub
            (memLp_slabKernel ha hφ).aestronglyMeasurable).comp_fst).mul
            hY_top.aestronglyMeasurable.comp_snd
        have hmono : eLpNorm (fun p : (ℝ × ℝ) × Ω ↦
            (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1 * Y p.2) 2 νμ ≤
            eLpNorm (fun p : (ℝ × ℝ) × Ω ↦
              (eLpNorm Y ⊤ μ).toReal •
                (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1) 2 νμ := by
          refine eLpNorm_mono_eNorm_ae hmeas_prod (hY_ae.mono fun p hp ↦ ?_)
          simp only [eNorm_mul, eNorm_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hY_top.eLpNorm_lt_top.ne]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.eNorm_eq_ofReal_abs] using hp) bot_le
        refine hmono.trans ?_
        rw [show (fun p : (ℝ × ℝ) × Ω ↦ (eLpNorm Y ⊤ μ).toReal •
            (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1) =
            (eLpNorm Y ⊤ μ).toReal • fun p : (ℝ × ℝ) × Ω ↦
              (detBoxApprox T n (slabKernel a b φ) - slabKernel a b φ) p.1 from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hY_top.eLpNorm_lt_top.ne]
        have hcomp := eLpNorm_comp_measurePreserving (p := 2)
          ((measurable_detBoxApprox T n (slabKernel a b φ)).aestronglyMeasurable.sub
            (memLp_slabKernel (b := b) ha hφ).aestronglyMeasurable)
          (MeasureTheory.measurePreserving_fst (μ := posHalfLineSpaceTimeMeasure) (ν := μ))
        exact le_of_eq (congrArg (eLpNorm Y ⊤ μ * ·) hcomp)
      have hsupp_kern : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → slabKernel a b φ z = 0 := fun z hz ↦
        slabKernel_of_notMem φ fun h ↦ hz ⟨ha.trans_lt h.1, h.2.trans hb⟩
      have hdet_tend := tendsto_eLpNorm_detBoxApprox hT (memLp_slabKernel (b := b) ha hφ) hsupp_kern
      change Tendsto _ atTop (𝓝 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ bot_le) hnorm_le
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hdet_tend
        (Or.inr hY_top.eLpNorm_lt_top.ne)
  have hmem : hH.1.toLp (Function.uncurry H) ∈ S := hle hH.2
  change Tendsto _ atTop (𝓝 0) at hmem
  refine hmem.congr fun n ↦ eLpNorm_congr_ae ?_
  have h1 := boxCondExpApprox_congr_ae (ℱ := ℱ) (T := T) n
    (H₁ := Function.curry (⇑(hH.1.toLp (Function.uncurry H)))) (H₂ := H) hH.1.coeFn_toLp
  filter_upwards [h1, hH.1.coeFn_toLp] with p hp1 hp2
  simp only [Pi.sub_apply]; rw [hp1, hp2]

lemma exists_slabGrid_seq_tendsto {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∃ g : ℕ → WalshSlabGrid ℱ μ T,
      Tendsto (fun n ↦ eLpNorm (Function.uncurry (g n).integrand - Function.uncurry H) 2
          (posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ ω ∂μ, ‖(g n).quadVar ω‖ₑ ≤ ∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  let νμ := posHalfLineSpaceTimeMeasure.prod μ
  have hclamp : ∀ n : ℕ, ∃ M : ℕ,
      eLpNorm (Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand -
          Function.uncurry (boxCondExpApprox μ ℱ T n H)) 2 νμ ≤
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := fun n ↦ by
    let f : ℝ × ℝ → Ω → ℝ := boxCondExpApprox μ ℱ T n H
    have hf_lp := (boxCondExpApprox_memLp_and_contraction ℱ hT n hH.1).1
    have hfn_tend : Tendsto (fun M : ℕ ↦
        ∫ zω, (Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand zω -
          Function.uncurry f zω) ^ 2 ∂νμ) atTop (𝓝 0) := by
      have h0 : ∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂νμ = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun zω ↦ 4 * Function.uncurry f zω ^ 2)
        (fun M ↦
          (((approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).isPredictable.1.aestronglyMeasurable.sub
            hf_lp.aestronglyMeasurable).pow 2))
        (((memLp_two_iff_integrable_sq hf_lp.aestronglyMeasurable).mp hf_lp).const_mul 4)
        (fun M ↦ .of_forall fun ⟨z, ω⟩ ↦ ?_) (.of_forall fun ⟨z, ω⟩ ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |(approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω| ≤ |f z ω| := by
          by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
          · rcases hmem with ⟨⟨k, j⟩, hz⟩
            rw [approxSlabGrid_integrand_apply_of_mem hT n (M : ℝ) H hz ω]
            dsimp [f]; rw [boxCondExpApprox_apply_of_mem hT.le n H hz ω]
            exact abs_clampFun_le (Nat.cast_nonneg M) _
          · push Not at hmem
            rw [approxSlabGrid_integrand_apply_of_notMem hT n (M : ℝ) H (fun k j ↦ hmem (k, j)) ω]
            dsimp [f]; rw [boxCondExpApprox_apply_of_notMem T n H (fun k j ↦ hmem (k, j)) ω]
        have htri : |(approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω - f z ω| ≤
            2 * |f z ω| :=
          (abs_sub _ _).trans (by linarith)
        have hsq : ((approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω - f z ω) ^ 2 ≤
            (2 * |f z ω|) ^ 2 := by
          rw [← sq_abs ((approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω - f z ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) htri 2
        change ((approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω - f z ω) ^ 2 ≤
          4 * f z ω ^ 2
        refine hsq.trans_eq ?_; rw [mul_pow, sq_abs]; norm_num
      · have hpt_lim : Tendsto (fun M : ℕ ↦
            (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω) atTop (𝓝 (f z ω)) := by
          by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), z ∈ boxSet T n p.1 p.2
          · rcases hmem with ⟨⟨k, j⟩, hz⟩
            simp_rw [approxSlabGrid_integrand_apply_of_mem hT n _ H hz ω]
            dsimp [f]; rw [boxCondExpApprox_apply_of_mem hT.le n H hz ω]
            exact clampFun_tendsto
          · push Not at hmem
            simp_rw [approxSlabGrid_integrand_apply_of_notMem hT n _ H
              (fun k j ↦ hmem (k, j)) ω]
            dsimp [f]; rw [boxCondExpApprox_apply_of_notMem T n H (fun k j ↦ hmem (k, j)) ω]
            exact tendsto_const_nhds
        change Tendsto (fun M : ℕ ↦
          ((approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand z ω - f z ω) ^ 2) atTop (𝓝 0)
        simpa only [sub_self, zero_pow two_ne_zero] using
          (hpt_lim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f z ω) atTop (𝓝 (f z ω)))).pow 2
    have hpos : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) ^ 2 := by positivity
    obtain ⟨M, hM⟩ := (hfn_tend.eventually (gt_mem_nhds hpos)).exists
    refine ⟨M, ?_⟩
    have hdiff_lp : MemLp (Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand -
        Function.uncurry f) 2 νμ :=
      (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).isPredictable.1.sub hf_lp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hdiff_lp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlin_eq : ∫⁻ zω, ‖(Function.uncurry
        (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand -
        Function.uncurry f) zω‖ₑ ^ (2 : ℝ) ∂νμ =
        ENNReal.ofReal (∫ zω, (Function.uncurry
          (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand zω -
          Function.uncurry f zω) ^ 2 ∂νμ) := by
      have h_or := ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp)
        (.of_forall fun _ ↦ sq_nonneg _)
      change ∫⁻ zω, ‖(Function.uncurry
          (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand -
          Function.uncurry f) zω‖ₑ ^ (2 : ℝ) ∂νμ =
        ENNReal.ofReal (∫ zω, (Function.uncurry
          (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand -
          Function.uncurry f) zω ^ 2 ∂νμ)
      rw [h_or]; refine lintegral_congr fun zω ↦ ?_
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlin_eq]
    calc (ENNReal.ofReal (∫ zω, (Function.uncurry
            (approxSlabGrid (μ := μ) ℱ hT n (M : ℝ) H).integrand zω -
            Function.uncurry f zω) ^ 2 ∂νμ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (((n + 1 : ℝ)⁻¹) ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hM.le) (by positivity)
      _ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  choose M hM using hclamp
  refine ⟨fun n ↦ approxSlabGrid (μ := μ) ℱ hT n (M n : ℝ) H, ?_,
    fun n ↦ approxSlabGrid_quadVar_le_ae hT n (Nat.cast_nonneg (M n)) hH⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h1 := (ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_boxCondExpApprox hT hH)) (ε / 2)
    (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _)
  have h2' := (ENNReal.tendsto_nhds_zero.mp h2) (ε / 2)
    (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  filter_upwards [h1, h2'] with n hn1 hn2
  have hdecomp : Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M n : ℝ) H).integrand -
      Function.uncurry H =
      (Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M n : ℝ) H).integrand -
        Function.uncurry (boxCondExpApprox μ ℱ T n H)) +
      (Function.uncurry (boxCondExpApprox μ ℱ T n H) - Function.uncurry H) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hdecomp]
  have hadd := eLpNorm_add_le (μ := νμ)
    (f := Function.uncurry (approxSlabGrid (μ := μ) ℱ hT n (M n : ℝ) H).integrand -
      Function.uncurry (boxCondExpApprox μ ℱ T n H))
    (g := Function.uncurry (boxCondExpApprox μ ℱ T n H) - Function.uncurry H)
    (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact hadd.trans ((add_le_add ((hM n).trans hn2) hn1).trans_eq (ENNReal.add_halves ε))

end ProbabilityTheory.SheCore
