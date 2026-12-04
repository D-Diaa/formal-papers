/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Bogoliubov Periodic Averaging for Carathéodory Linear Systems

This module develops Banach-space and finite-dimensional Hurwitz periodic averaging for rapidly
oscillating linear inhomogeneous Carathéodory differential equations
`x'(t) = (A + Atilde (ω * t)) x(t) + g(t) + δtilde (ω * t)` on `[t₀, ∞)` via the Bogoliubov
near-identity coordinate transformation:

1. **Zero-mean periodic primitives** (`ODE.periodicPrimitive`): exact primitive
   `τ ↦ ∫ s in 0..τ, f s`, fundamental-theorem-of-calculus derivative and `C¹` regularity on Banach
   spaces (`ODE.hasDerivAt_periodicPrimitive`, `ODE.contDiff_one_periodicPrimitive`), preservation
   of `T₀`-periodicity under the zero-mean condition `∫ s in 0..T₀, f s = 0`
   (`ODE.periodic_periodicPrimitive`), and the uniform global norm bound `T₀ * M`
   (`ODE.norm_periodicPrimitive_le`).
2. **Oscillatory linear Carathéodory ODEs and Bogoliubov reduction**: half-line Carathéodory
   solution predicate (`ODE.IsOscillatoryLinearCaratheodorySolFrom`) with basepoint shifting,
   countable-switching right-derivative lift
   (`ODE.IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivWithinAt_off_countable`), and classical
   lift (`ODE.IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt`), together with the Bogoliubov
   transformed coordinate `ODE.bogoliubovCoord`, the non-autonomous remainder
   `ODE.bogoliubovRemainder`, and the exact Banach-space Carathéodory reduction theorem
   (`ODE.isLinearCaratheodorySolFrom_bogoliubovCoord`) eliminating the `O(1)` oscillatory terms
   `Atilde (ω * s) (x s)` and `δtilde (ω * s)`.
3. **Infinite-horizon uniform `O(1 / ω)` tracking bounds**: compact-interval `[0, T]` supremum
   bootstrap combining `ODE.isLinearCaratheodorySolFrom_bogoliubovCoord` with
   `ODE.norm_le_iss_of_exp_decay` to establish uniform infinite-horizon `O(1 / ω)` tracking on
   Banach spaces under exponential semigroup decay
   (`ODE.exists_freq_threshold_norm_sub_le_of_exp_decay`,
   `ODE.exists_freq_threshold_norm_sub_le_div_of_exp_decay`), finite-dimensional Hurwitz
   specializations (`ODE.exists_freq_threshold_norm_sub_le_of_isHurwitzStable`,
   `ODE.exists_freq_threshold_norm_sub_le_div_of_isHurwitzStable`), and planar positive and
   nonzero-mean sharpness witnesses (`ODE.exists_periodicAveraging_witness_and_sharpness`).

## Main declarations

* `ODE.periodicPrimitive`, `ODE.periodicPrimitive_def`, `ODE.periodicPrimitive_zero`,
  `ODE.hasDerivAt_periodicPrimitive`, `ODE.contDiff_one_periodicPrimitive`,
  `ODE.periodic_periodicPrimitive`, `ODE.norm_periodicPrimitive_le`.
* `ODE.IsOscillatoryLinearCaratheodorySolFrom`, `ODE.isOscillatoryLinearCaratheodorySolFrom_def`,
  `ODE.isOscillatoryLinearCaratheodorySolFrom_iff`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.continuousOn`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.intervalIntegrable`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.intervalIntegrable_rhs`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.eq_add_intervalIntegral`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.shift`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivWithinAt_off_countable`,
  `ODE.IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt`.
* `ODE.bogoliubovCoord`, `ODE.bogoliubovCoord_def`, `ODE.bogoliubovCoord_apply`,
  `ODE.bogoliubovCoord_zero_time`, `ODE.bogoliubovCoord_zero_freq`,
  `ODE.bogoliubovRemainder`, `ODE.bogoliubovRemainder_def`, `ODE.bogoliubovRemainder_apply`,
  `ODE.isLinearCaratheodorySolFrom_bogoliubovCoord`.
* `ODE.exists_freq_threshold_norm_sub_le_of_exp_decay`,
  `ODE.exists_freq_threshold_norm_sub_le_div_of_exp_decay`,
  `ODE.exists_freq_threshold_norm_sub_le_of_isHurwitzStable`,
  `ODE.exists_freq_threshold_norm_sub_le_div_of_isHurwitzStable`,
  `ODE.exists_periodicAveraging_witness_and_sharpness`.
-/

@[expose] public section

open Filter Function MeasureTheory NormedSpace Set Topology

namespace ODE

/-! ### 1. Zero-Mean Periodic Primitives on Normed and Banach Spaces -/

section PeriodicPrimitive

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The zero-anchored primitive `τ ↦ ∫ s in 0..τ, f s` of a vector-valued profile `f : ℝ → F`. -/
noncomputable def periodicPrimitive (f : ℝ → F) (τ : ℝ) : F :=
  ∫ s in (0 : ℝ)..τ, f s

/-- Definitional unfolding of `ODE.periodicPrimitive`. -/
theorem periodicPrimitive_def (f : ℝ → F) (τ : ℝ) :
    periodicPrimitive f τ = ∫ s in (0 : ℝ)..τ, f s := rfl

@[simp, grind =]
theorem periodicPrimitive_zero (f : ℝ → F) :
    periodicPrimitive f 0 = 0 := by
  simp [periodicPrimitive]

/-- If `f : ℝ → F` is continuous, `T₀`-periodic, and has zero integral over `[0, T₀]`, then its
primitive `ODE.periodicPrimitive f` is also `T₀`-periodic. -/
theorem periodic_periodicPrimitive {f : ℝ → F} {T₀ : ℝ} (hf : Continuous f)
    (hper : Periodic f T₀) (hmean : ∫ s in (0 : ℝ)..T₀, f s = 0) :
    Periodic (periodicPrimitive f) T₀ := by
  intro τ
  rw [periodicPrimitive_def, periodicPrimitive_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 τ)
      (hf.intervalIntegrable τ (τ + T₀)),
    hper.intervalIntegral_add_eq τ 0, zero_add, hmean, add_zero]

/-- **Uniform bound on zero-mean periodic primitives.**
If `f : ℝ → F` is continuous, `T₀`-periodic with `T₀ > 0`, has zero mean over `[0, T₀]`, and
satisfies `‖f s‖ ≤ M` on `[0, T₀]` with `0 ≤ M`, then `‖periodicPrimitive f τ‖ ≤ T₀ * M` for
every `τ ∈ ℝ`. -/
theorem norm_periodicPrimitive_le {f : ℝ → F} {T₀ M : ℝ} (hT₀ : 0 < T₀) (hf : Continuous f)
    (hper : Periodic f T₀) (hmean : ∫ s in (0 : ℝ)..T₀, f s = 0) (hM : 0 ≤ M)
    (hbdd : ∀ s ∈ Icc 0 T₀, ‖f s‖ ≤ M) (τ : ℝ) :
    ‖periodicPrimitive f τ‖ ≤ T₀ * M := by
  obtain ⟨r, hr, hτr⟩ := (periodic_periodicPrimitive hf hper hmean).exists_mem_Ico₀ hT₀ τ
  rw [hτr, periodicPrimitive_def]
  have h1 : ‖∫ s in (0 : ℝ)..r, f s‖ ≤ M * |r - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hr.1] at hs
      exact hbdd s ⟨hs.1.le, hs.2.trans hr.2.le⟩
  rw [sub_zero, abs_of_nonneg hr.1] at h1
  exact h1.trans ((mul_comm M r).trans_le (mul_le_mul_of_nonneg_right hr.2.le hM))

end Normed

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- On a Banach space, the primitive `ODE.periodicPrimitive f` of a continuous profile `f : ℝ → F`
has derivative `f τ` at every `τ ∈ ℝ`. -/
theorem hasDerivAt_periodicPrimitive {f : ℝ → F} (hf : Continuous f) (τ : ℝ) :
    HasDerivAt (periodicPrimitive f) (f τ) τ :=
  (hf.integral_hasStrictDerivAt 0 τ).hasDerivAt

/-- On a Banach space, the primitive `ODE.periodicPrimitive f` of a continuous profile `f : ℝ → F`
is continuously differentiable of class `C¹` on `ℝ`. -/
theorem contDiff_one_periodicPrimitive {f : ℝ → F} (hf : Continuous f) :
    ContDiff ℝ 1 (periodicPrimitive f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun τ ↦ (hasDerivAt_periodicPrimitive hf τ).differentiableAt, ?_⟩
  have hderiv : deriv (periodicPrimitive f) = f :=
    funext fun τ ↦ (hasDerivAt_periodicPrimitive hf τ).deriv
  rwa [hderiv]

end Banach

end PeriodicPrimitive

/-! ### 2. Countable-Switching Right-Derivative Fundamental Theorem of Calculus -/

section RightDerivOffCountableFTC

private lemma sub_le_integral_of_hasDeriv_right_off_countable_of_le {g g' : ℝ → ℝ} {a b : ℝ}
    {S : Set ℝ} (hab : a ≤ b) (hS : S.Countable) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b \ S, HasDerivWithinAt g (g' x) (Ici x) x)
    (hg' : IntegrableOn g' (Icc a b)) :
    g b - g a ≤ ∫ y in a..b, g' y := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨G', f_lt_G', G'cont, G'int₀, G'lt_top, hG'⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt g' hg' hε
  have G'int : IntegrableOn (fun x ↦ (G' x).toReal) (Icc a b) := G'int₀
  let P : ℝ → ℝ := fun t ↦ ∫ u in a..t, (G' u).toReal
  let Φ : ℝ → ℝ := fun t ↦ P t - (g t - g a)
  have hP_cont : ContinuousOn P (Icc a b) := by
    have hG'_uIcc : IntegrableOn (fun u ↦ (G' u).toReal) (uIcc a b) := by
      rwa [uIcc_of_le hab]
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hG'_uIcc
  have hΦ_cont : ContinuousOn Φ (Icc a b) := hP_cont.sub (hcont.sub continuousOn_const)
  let E_exc : Set ℝ := S ∪ {a, b}
  have hE_exc : E_exc.Countable := hS.union (Set.toFinite _).countable
  have hmono : MonotoneOn Φ (Icc a b) := by
    refine Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Icc a b) hΦ_cont hE_exc
      fun t ht ↦ ?_
    have ht_a : t ≠ a := fun h ↦ ht.2 (Or.inr (by simp [h]))
    have ht_b : t ≠ b := fun h ↦ ht.2 (Or.inr (by simp [h]))
    have ht_Ioo : t ∈ Ioo a b := ⟨ht.1.1.lt_of_ne' ht_a, ht.1.2.lt_of_ne ht_b⟩
    have htS : t ∉ S := fun h ↦ ht.2 (Or.inl h)
    obtain ⟨y, g'_lt_y', y_lt_G'⟩ : ∃ y : ℝ, (g' t : EReal) < y ∧ (y : EReal) < G' t :=
      EReal.lt_iff_exists_real_btwn.1 (f_lt_G' t)
    have g'_lt_y : g' t < y := EReal.coe_lt_coe_iff.1 g'_lt_y'
    have hI1 : ∀ᶠ u in 𝓝[>] t, (u - t) * y ≤ ∫ w in t..u, (G' w).toReal := by
      have hB : ∀ᶠ u in 𝓝 t, (y : EReal) < G' u := G'cont.lowerSemicontinuousAt _ _ y_lt_G'
      obtain ⟨m, M, ⟨hm, hM⟩, hH⟩ := mem_nhds_iff_exists_Ioo_subset.1 hB
      filter_upwards [Ioo_mem_nhdsGT (lt_min hM ht_Ioo.2)] with u hu
      have hIsub : Icc t u ⊆ Icc a b := Icc_subset_Icc ht.1.1 (hu.2.le.trans (min_le_right _ _))
      calc (u - t) * y = ∫ _ in Icc t u, y := by
            simp [hu.1.le]
        _ ≤ ∫ w in t..u, (G' w).toReal := by
            rw [intervalIntegral.integral_of_le hu.1.le, ← integral_Icc_eq_integral_Ioc]
            refine setIntegral_mono_ae_restrict (by simp) (G'int.mono_set hIsub) ?_
            filter_upwards [ae_mono (Measure.restrict_mono hIsub le_rfl) G'lt_top,
              ae_restrict_mem measurableSet_Icc] with x hGx hx
            refine EReal.coe_le_coe_iff.1 ((hH ⟨hm.trans_le hx.1,
              (hx.2.trans_lt hu.2).trans_le (min_le_left _ _)⟩).out.le.trans_eq ?_)
            exact (EReal.coe_toReal hGx.ne (f_lt_G' x).ne_bot).symm
    have hI2 : ∀ᶠ u in 𝓝[>] t, g u - g t ≤ (u - t) * y := by
      filter_upwards [((hderiv t ⟨ht_Ioo, htS⟩).Ioi_of_Ici).limsup_slope_le'
        (notMem_Ioi.2 le_rfl) g'_lt_y, self_mem_nhdsWithin] with u hu htu
      have hmul := mul_le_mul_of_nonneg_left hu.le (sub_pos.2 htu.out).le
      rwa [← smul_eq_mul, sub_smul_slope] at hmul
    have hslope_nonneg : ∀ᶠ u in 𝓝[>] t, (0 : EReal) ≤ ((slope Φ t u : ℝ) : EReal) := by
      filter_upwards [hI1, hI2, Ioo_mem_nhdsGT ht_Ioo.2] with u hu1 hu2 hub
      have hP_sub : P u - P t = ∫ w in t..u, (G' w).toReal := by
        have hi1 : IntervalIntegrable (fun w ↦ (G' w).toReal) volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.1).mpr
            (G'int.mono_set (Icc_subset_Icc le_rfl ht.1.2))
        have hi2 : IntervalIntegrable (fun w ↦ (G' w).toReal) volume t u :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hub.1.le).mpr
            (G'int.mono_set (Icc_subset_Icc ht.1.1 hub.2.le))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        dsimp only [P]; linarith
      have hΦ_diff : 0 ≤ Φ u - Φ t := by dsimp only [Φ]; linarith
      exact EReal.coe_nonneg.mpr (by
        rw [slope_def_field]
        exact div_nonneg hΦ_diff (sub_nonneg.mpr hub.1.le))
    have hliminf : (0 : EReal) ≤ Real.lowerRightDini Φ t := by
      rw [Real.lowerRightDini_def]
      exact Filter.le_liminf_of_le (by isBoundedDefault) hslope_nonneg
    exact hliminf.trans (Real.lowerRightDini_le_upperRightDini Φ t)
  have hab_Φ : Φ a ≤ Φ b := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hΦa : Φ a = 0 := by simp [Φ, P]
  have hPb : g b - g a ≤ P b := by dsimp only [Φ] at hab_Φ; linarith
  have hPb_eq : P b = ∫ x in Icc a b, (G' x).toReal := by
    dsimp only [P]
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hg'_eq : (∫ x in Icc a b, g' x) = ∫ y in a..b, g' y := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  linarith

private lemma integral_eq_sub_of_hasDeriv_right_off_countable_of_le_real {g g' : ℝ → ℝ}
    {a b : ℝ} {S : Set ℝ} (hab : a ≤ b) (hS : S.Countable) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b \ S, HasDerivWithinAt g (g' x) (Ici x) x)
    (hg' : IntegrableOn g' (Icc a b)) :
    ∫ y in a..b, g' y = g b - g a := by
  refine le_antisymm ?_
    (sub_le_integral_of_hasDeriv_right_off_countable_of_le hab hS hcont hderiv hg')
  have hneg := sub_le_integral_of_hasDeriv_right_off_countable_of_le hab hS hcont.neg
    (fun x hx ↦ (hderiv x hx).neg) hg'.neg
  rw [intervalIntegral.integral_neg] at hneg
  simp only [Pi.neg_apply] at hneg
  linarith

private lemma integral_eq_sub_of_hasDeriv_right_off_countable_of_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    {S : Set ℝ} (hab : a ≤ b) (hS : S.Countable) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b \ S, HasDerivWithinAt f (f' x) (Ici x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  rw [← L.intervalIntegral_comp_comm hf', L.map_sub]
  exact integral_eq_sub_of_hasDeriv_right_off_countable_of_le_real hab hS
    (L.continuous.comp_continuousOn hcont)
    (fun x hx ↦ L.hasFDerivAt.comp_hasDerivWithinAt x (hderiv x hx))
    (L.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf'))

end RightDerivOffCountableFTC

/-! ### 3. Oscillatory Linear Carathéodory ODEs and Bogoliubov Reduction -/

section OscillatoryCaratheodory

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory solution** of the oscillatory linear inhomogeneous ODE
`x'(t) = (A + Atilde (ω * t)) (x t) + g t + δtilde (ω * t)` on `[t₀, ∞)` if `x` is continuous on
`[t₀, ∞)`, `g` is interval-integrable on `[t₀, T]` for every `T > t₀`, and
`x t = x t₀ + ∫ s in t₀..t, ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s))` on `[t₀, T]`. -/
def IsOscillatoryLinearCaratheodorySolFrom (A : E →L[ℝ] E) (Atilde : ℝ → E →L[ℝ] E)
    (g δtilde : ℝ → E) (ω t₀ : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧
    ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
      ∀ t ∈ Icc t₀ T,
        x t = x t₀ + ∫ s in t₀..t, ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s))

/-- Definitional unfolding of `ODE.IsOscillatoryLinearCaratheodorySolFrom`. -/
theorem isOscillatoryLinearCaratheodorySolFrom_def (A : E →L[ℝ] E) (Atilde : ℝ → E →L[ℝ] E)
    (g δtilde : ℝ → E) (ω t₀ : ℝ) (x : ℝ → E) :
    IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x =
      (ContinuousOn x (Ici t₀) ∧
        ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
          ∀ t ∈ Icc t₀ T,
            x t = x t₀ + ∫ s in t₀..t, ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s))) :=
  rfl

@[simp, grind =]
theorem isOscillatoryLinearCaratheodorySolFrom_iff {A : E →L[ℝ] E} {Atilde : ℝ → E →L[ℝ] E}
    {g δtilde : ℝ → E} {ω t₀ : ℝ} {x : ℝ → E} :
    IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x ↔
      ContinuousOn x (Ici t₀) ∧
        ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
          ∀ t ∈ Icc t₀ T,
            x t = x t₀ + ∫ s in t₀..t, ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)) :=
  Iff.rfl

section Accessors

variable {A : E →L[ℝ] E} {Atilde : ℝ → E →L[ℝ] E} {g δtilde : ℝ → E} {ω t₀ : ℝ} {x : ℝ → E}

/-- Continuity of an oscillatory linear Carathéodory solution on `[t₀, ∞)`. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.continuousOn
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x) :
    ContinuousOn x (Ici t₀) := hx.1

/-- Interval integrability of the non-oscillatory forcing `g` on `[t₀, T]` for `T ≥ t₀`. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.intervalIntegrable
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable g volume t₀ T := by
  rcases hT.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · exact (hx.2 T hlt).1

/-- Interval integrability of the full oscillatory right-hand side on `[t₀, T]` for `T ≥ t₀` when
`Atilde` and `δtilde` are continuous. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.intervalIntegrable_rhs
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x)
    (hAtilde : Continuous Atilde) (hδtilde : Continuous δtilde) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable (fun s ↦ (A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)) volume t₀ T := by
  have hlin_cont : ContinuousOn (fun s ↦ (A + Atilde (ω * s)) (x s)) (Icc t₀ T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuous_const.add
        (hAtilde.comp (continuous_const.mul continuous_id))).continuousOn.prodMk
        (hx.continuousOn.mono Icc_subset_Ici_self))
  have hδ_int : IntervalIntegrable (fun s ↦ δtilde (ω * s)) volume t₀ T :=
    (hδtilde.comp (continuous_const.mul continuous_id)).intervalIntegrable t₀ T
  exact ((hlin_cont.intervalIntegrable_of_Icc hT).add (hx.intervalIntegrable hT)).add hδ_int

/-- Pointwise integral identity on `[t₀, ∞)` for an oscillatory linear Carathéodory solution. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.eq_add_intervalIntegral
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    x t = x t₀ + ∫ s in t₀..t, ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · exact (hx.2 t hlt).2 t ⟨hlt.le, le_rfl⟩

/-- Shifting the basepoint of an oscillatory linear Carathéodory solution forward from `t₀` to any
`t₁ ≥ t₀`. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.shift
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x)
    (hAtilde : Continuous Atilde) (hδtilde : Continuous δtilde) {t₁ : ℝ} (ht₁ : t₀ ≤ t₁) :
    IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₁ x := by
  refine ⟨hx.continuousOn.mono (Ici_subset_Ici.mpr ht₁), fun T hT ↦ ?_⟩
  have ht₀T : t₀ < T := ht₁.trans_lt hT
  have hgT : IntervalIntegrable g volume t₀ T := (hx.2 T ht₀T).1
  refine ⟨hgT.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht₁ hT.le) right_mem_uIcc), fun t ht ↦ ?_⟩
  have h1 := hx.eq_add_intervalIntegral ht₁
  have h2 := hx.eq_add_intervalIntegral (ht₁.trans ht.1)
  have hrhs := hx.intervalIntegrable_rhs hAtilde hδtilde (ht₁.trans ht.1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hrhs.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₁ ht.1)))
    (hrhs.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht₁ ht.1) right_mem_uIcc))
  rw [h2, h1, ← hsplit, add_assoc]

end Accessors

/-- **Bogoliubov near-identity transformed coordinate**
`y(t) = x(t) - ω⁻¹ • (Φ_A(ω t) x(t) + Φ_δ(ω t))`, where `Φ_A = periodicPrimitive Atilde` and
`Φ_δ = periodicPrimitive δtilde`. -/
noncomputable def bogoliubovCoord (Atilde : ℝ → E →L[ℝ] E) (δtilde : ℝ → E) (ω : ℝ)
    (x : ℝ → E) (t : ℝ) : E :=
  x t - ω⁻¹ • ((periodicPrimitive Atilde (ω * t)) (x t) + periodicPrimitive δtilde (ω * t))

/-- Function-level definitional unfolding of `ODE.bogoliubovCoord`. -/
theorem bogoliubovCoord_def (Atilde : ℝ → E →L[ℝ] E) (δtilde : ℝ → E) (ω : ℝ) (x : ℝ → E) :
    bogoliubovCoord Atilde δtilde ω x = fun t ↦
      x t - ω⁻¹ • ((periodicPrimitive Atilde (ω * t)) (x t) + periodicPrimitive δtilde (ω * t)) :=
  rfl

@[grind =]
theorem bogoliubovCoord_apply (Atilde : ℝ → E →L[ℝ] E) (δtilde : ℝ → E) (ω : ℝ)
    (x : ℝ → E) (t : ℝ) :
    bogoliubovCoord Atilde δtilde ω x t =
      x t - ω⁻¹ • ((periodicPrimitive Atilde (ω * t)) (x t) + periodicPrimitive δtilde (ω * t)) :=
  rfl

@[simp, grind =]
theorem bogoliubovCoord_zero_time (Atilde : ℝ → E →L[ℝ] E) (δtilde : ℝ → E) (ω : ℝ) (x : ℝ → E) :
    bogoliubovCoord Atilde δtilde ω x 0 = x 0 := by
  simp [bogoliubovCoord]

@[simp, grind =]
theorem bogoliubovCoord_zero_freq (Atilde : ℝ → E →L[ℝ] E) (δtilde : ℝ → E) (x : ℝ → E) (t : ℝ) :
    bogoliubovCoord Atilde δtilde 0 x t = x t := by
  simp [bogoliubovCoord]

/-- **Bogoliubov transformed ODE remainder**
`R(s) = A (Φ_A(ω s) x(s) + Φ_δ(ω s)) - Φ_A(ω s) ((A + Atilde (ω s)) x(s) + g(s) + δtilde (ω s))`.
In the transformed coordinate `y = bogoliubovCoord Atilde δtilde ω x`, this enters scaled by
`ω⁻¹`. -/
noncomputable def bogoliubovRemainder (A : E →L[ℝ] E) (Atilde : ℝ → E →L[ℝ] E)
    (g δtilde : ℝ → E) (ω : ℝ) (x : ℝ → E) (s : ℝ) : E :=
  A ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)) -
    (periodicPrimitive Atilde (ω * s)) ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s))

/-- Function-level definitional unfolding of `ODE.bogoliubovRemainder`. -/
theorem bogoliubovRemainder_def (A : E →L[ℝ] E) (Atilde : ℝ → E →L[ℝ] E)
    (g δtilde : ℝ → E) (ω : ℝ) (x : ℝ → E) :
    bogoliubovRemainder A Atilde g δtilde ω x = fun s ↦
      A ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)) -
        (periodicPrimitive Atilde (ω * s))
          ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)) :=
  rfl

@[simp, grind =]
theorem bogoliubovRemainder_apply (A : E →L[ℝ] E) (Atilde : ℝ → E →L[ℝ] E)
    (g δtilde : ℝ → E) (ω : ℝ) (x : ℝ → E) (s : ℝ) :
    bogoliubovRemainder A Atilde g δtilde ω x s =
      A ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)) -
        (periodicPrimitive Atilde (ω * s))
          ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)) :=
  rfl

private lemma integrableOn_clm_apply_of_continuous (L : ℝ → E →L[ℝ] E) (hL : Continuous L)
    {h : ℝ → E} {a b : ℝ} (hh : IntegrableOn h (Icc a b)) :
    IntegrableOn (fun s ↦ (L s) (h s)) (Icc a b) := by
  have hmeas : AEStronglyMeasurable (fun s ↦ (L s) (h s)) (volume.restrict (Icc a b)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hL.aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuousOn
  refine (hh.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖(L s) (h s)‖
    _ ≤ ‖L s‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * ‖h s‖ :=
        mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)

end Normed

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Countable-switching right-derivative lift** to `ODE.IsOscillatoryLinearCaratheodorySolFrom`:
if `x` is continuous on `[t₀, ∞)`, has right derivative `(A + Atilde (ω * t)) (x t) + g t +
δtilde (ω * t)` outside a countable set `S`, and `g` is locally integrable on `[t₀, ∞)`, then `x`
is an oscillatory Carathéodory solution from `t₀`. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivWithinAt_off_countable {A : E →L[ℝ] E}
    {Atilde : ℝ → E →L[ℝ] E} {g δtilde : ℝ → E} {ω t₀ : ℝ} {x : ℝ → E} {S : Set ℝ}
    (hAtilde : Continuous Atilde) (hδtilde : Continuous δtilde) (hS : S.Countable)
    (hcont : ContinuousOn x (Ici t₀))
    (hx : ∀ t ∈ Ici t₀ \ S,
      HasDerivWithinAt x ((A + Atilde (ω * t)) (x t) + g t + δtilde (ω * t)) (Ici t) t)
    (hg : ∀ T > t₀, IntervalIntegrable g volume t₀ T) :
    IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x := by
  refine ⟨hcont, fun T hT ↦ ⟨hg T hT, fun t ht ↦ ?_⟩⟩
  have hlin_int : IntervalIntegrable (fun s ↦ (A + Atilde (ω * s)) (x s)) volume t₀ t :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuous_const.add
        (hAtilde.comp (continuous_const.mul continuous_id))).continuousOn.prodMk
        (hcont.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht.1
  have hg_int : IntervalIntegrable g volume t₀ t :=
    (hg T hT).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hδ_int : IntervalIntegrable (fun s ↦ δtilde (ω * s)) volume t₀ t :=
    (hδtilde.comp (continuous_const.mul continuous_id)).intervalIntegrable t₀ t
  have hftc := integral_eq_sub_of_hasDeriv_right_off_countable_of_le ht.1 hS
    (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx s ⟨hs.1.1.le, hs.2⟩) ((hlin_int.add hg_int).add hδ_int)
  rw [hftc, add_sub_cancel]

/-- **Classical-to-Carathéodory lift** for oscillatory linear ODEs on `[t₀, ∞)`. -/
theorem IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt {A : E →L[ℝ] E}
    {Atilde : ℝ → E →L[ℝ] E} {g δtilde : ℝ → E} {ω t₀ : ℝ} {x : ℝ → E}
    (hAtilde : Continuous Atilde) (hδtilde : Continuous δtilde)
    (hx : ∀ t ≥ t₀, HasDerivAt x ((A + Atilde (ω * t)) (x t) + g t + δtilde (ω * t)) t)
    (hg : ∀ T > t₀, IntervalIntegrable g volume t₀ T) :
    IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω t₀ x :=
  IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivWithinAt_off_countable (S := ∅)
    hAtilde hδtilde countable_empty (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hx t ht.1).hasDerivWithinAt) hg

/-- **Bogoliubov Carathéodory Reduction Theorem.**
For `ω ≠ 0`, continuous profiles `Atilde : ℝ → E →L[ℝ] E` and `δtilde : ℝ → E`, and any
oscillatory Carathéodory solution `x` of
`x'(t) = (A + Atilde (ω * t)) x(t) + g(t) + δtilde (ω * t)` on `[0, ∞)`, the transformed curve
`bogoliubovCoord Atilde δtilde ω x` is a Carathéodory solution of
`y'(t) = A y(t) + g(t) + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x t` on `[0, ∞)`. -/
theorem isLinearCaratheodorySolFrom_bogoliubovCoord {A : E →L[ℝ] E} {Atilde : ℝ → E →L[ℝ] E}
    {g δtilde : ℝ → E} {ω : ℝ} {x : ℝ → E} (hω : ω ≠ 0) (hAtilde : Continuous Atilde)
    (hδtilde : Continuous δtilde)
    (hx : IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω 0 x) :
    IsLinearCaratheodorySolFrom A
      (fun s ↦ g s + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s) 0
      (bogoliubovCoord Atilde δtilde ω x) := by
  let ΦA : ℝ → E →L[ℝ] E := periodicPrimitive Atilde
  let Φδ : ℝ → E := periodicPrimitive δtilde
  let rhs : ℝ → E := fun s ↦ (A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)
  have hΦA_cd : ContDiff ℝ 1 (fun s : ℝ ↦ ΦA (ω * s)) :=
    (contDiff_one_periodicPrimitive hAtilde).comp (contDiff_const.mul contDiff_id)
  have hΦδ_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Φδ (ω * s)) :=
    (contDiff_one_periodicPrimitive hδtilde).comp (contDiff_const.mul contDiff_id)
  have hΦAx_cont : ContinuousOn (fun s ↦ (ΦA (ω * s)) (x s)) (Ici 0) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hΦA_cd.continuous.continuousOn.prodMk hx.continuousOn)
  have hy_cont : ContinuousOn (bogoliubovCoord Atilde δtilde ω x) (Ici 0) := by
    rw [bogoliubovCoord_def]
    exact hx.continuousOn.sub
      ((hΦAx_cont.add hΦδ_cd.continuous.continuousOn).const_smul ω⁻¹)
  have hR_int : ∀ {T : ℝ}, 0 ≤ T →
      IntervalIntegrable (bogoliubovRemainder A Atilde g δtilde ω x) volume 0 T := by
    intro T hT
    have h1 : IntervalIntegrable (fun s ↦ A ((ΦA (ω * s)) (x s) + Φδ (ω * s))) volume 0 T :=
      (A.continuous.comp_continuousOn
        ((hΦAx_cont.add hΦδ_cd.continuous.continuousOn).mono
          Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
    have hrhs_i : IntegrableOn rhs (Icc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        (hx.intervalIntegrable_rhs hAtilde hδtilde hT)
    have h2 : IntervalIntegrable (fun s ↦ (ΦA (ω * s)) (rhs s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (integrableOn_clm_apply_of_continuous (fun s ↦ ΦA (ω * s)) hΦA_cd.continuous hrhs_i)
    rw [bogoliubovRemainder_def]
    exact h1.sub h2
  refine isLinearCaratheodorySolFrom_iff.mpr ⟨hy_cont, fun T hT ↦ ?_⟩
  refine ⟨(hx.intervalIntegrable hT.le).add ((hR_int hT.le).smul ω⁻¹), fun t ht ↦ ?_⟩
  have hrhs_t : IntegrableOn rhs (Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp
      (hx.intervalIntegrable_rhs hAtilde hδtilde ht.1)
  have hx_ac_deriv :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.1 hrhs_t).mpr
      fun s hs ↦ hx.eq_add_intervalIntegral hs.1
  let ψ : ℝ × E → E := fun p ↦ p.2 - ω⁻¹ • ((ΦA (ω * p.1)) p.2 + Φδ (ω * p.1))
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_snd.sub (contDiff_const.smul
      ((((contDiff_one_periodicPrimitive hAtilde).comp
        (contDiff_const.mul contDiff_fst)).clm_apply contDiff_snd).add
        ((contDiff_one_periodicPrimitive hδtilde).comp (contDiff_const.mul contDiff_fst))))
  have hy_ac : AbsolutelyContinuousOnInterval (bogoliubovCoord Atilde δtilde ω x) 0 t := by
    rw [bogoliubovCoord_def]
    exact ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      hx_ac_deriv.1).comp_of_contDiffAt (φ := ψ) fun _ _ ↦ hψ_cd.contDiffAt
  have hy_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt (bogoliubovCoord Atilde δtilde ω x)
        (A (bogoliubovCoord Atilde δtilde ω x s) +
          (g s + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s)) s := by
    filter_upwards [hx_ac_deriv.2] with s hxs
    have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hdΦA : HasDerivAt (fun r : ℝ ↦ ΦA (ω * r)) (ω • Atilde (ω * s)) s :=
      (hasDerivAt_periodicPrimitive hAtilde (ω * s)).scomp s hlin
    have hdΦδ : HasDerivAt (fun r : ℝ ↦ Φδ (ω * r)) (ω • δtilde (ω * s)) s :=
      (hasDerivAt_periodicPrimitive hδtilde (ω * s)).scomp s hlin
    have hd_corr : HasDerivAt
        (fun r : ℝ ↦ ω⁻¹ • ((ΦA (ω * r)) (x r) + Φδ (ω * r)))
        (ω⁻¹ • (((ω • Atilde (ω * s)) (x s) + (ΦA (ω * s)) (rhs s)) + ω • δtilde (ω * s))) s :=
      ((hdΦA.clm_apply hxs).fun_add hdΦδ).const_smul ω⁻¹
    rw [bogoliubovCoord_def]
    refine (hxs.sub hd_corr).congr_deriv ?_
    simp only [rhs, ΦA, bogoliubovRemainder_apply, add_apply, smul_apply, map_sub, map_add,
      map_smul, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hω, one_smul]
    abel
  have hy_rhs_int : IntegrableOn
      (fun s ↦ A (bogoliubovCoord Atilde δtilde ω x s) +
        (g s + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s)) (Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp
      (((A.continuous.comp_continuousOn
        (hy_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.1).add
        ((hx.intervalIntegrable ht.1).add ((hR_int ht.1).smul ω⁻¹)))
  exact ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.1 hy_rhs_int).mp ⟨hy_ac, hy_deriv⟩) t ⟨ht.1, le_rfl⟩

end Banach

end OscillatoryCaratheodory

/-! ### 4. Infinite-Horizon Uniform `O(1 / ω)` Tracking Theorems -/

section TrackingBounds

private lemma exists_global_norm_le_of_periodic {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {T₀ : ℝ} (hT₀ : 0 < T₀) (hf : Continuous f)
    (hper : Periodic f T₀) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s ∈ Icc 0 T₀, ‖f s‖ ≤ B) ∧ ∀ τ : ℝ, ‖f τ‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T₀) hf.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun s hs ↦ (hB₀ s hs).trans (le_max_left _ _), fun τ ↦ ?_⟩
  obtain ⟨r, hr, hτr⟩ := hper.exists_mem_Ico₀ hT₀ τ
  rw [hτr]
  exact (hB₀ r (Ico_subset_Icc_self hr)).trans (le_max_left _ _)

private lemma norm_sub_le_of_bogoliubovCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Atilde : ℝ → E →L[ℝ] E} {δtilde : ℝ → E} {P_A P_δ M_x ω : ℝ}
    (hP_A_bdd : ∀ τ : ℝ, ‖periodicPrimitive Atilde τ‖ ≤ P_A)
    (hP_δ_bdd : ∀ τ : ℝ, ‖periodicPrimitive δtilde τ‖ ≤ P_δ)
    (hω_pos : 0 < ω) (hω_PA : 4 * P_A ≤ ω)
    {x x_av : ℝ → E} {s : ℝ} (hx_av_s : ‖x_av s‖ ≤ M_x) :
    ‖x s - x_av s‖ ≤
      (4 / 3 : ℝ) * ‖bogoliubovCoord Atilde δtilde ω x s - x_av s‖ +
        2 * (P_A * M_x + P_δ) / ω := by
  set y_s : E := bogoliubovCoord Atilde δtilde ω x s
  have hxy : x s - y_s =
      ω⁻¹ • ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)) := by
    simp only [y_s, bogoliubovCoord_apply, sub_sub_cancel]
  have hxs_le : ‖x s‖ ≤ ‖x s - x_av s‖ + M_x := by
    calc ‖x s‖ = ‖(x s - x_av s) + x_av s‖ := by rw [sub_add_cancel]
      _ ≤ ‖x s - x_av s‖ + ‖x_av s‖ := norm_add_le _ _
      _ ≤ ‖x s - x_av s‖ + M_x := add_le_add_right hx_av_s _
  have hP_A_nonneg : 0 ≤ P_A := (norm_nonneg _).trans (hP_A_bdd 0)
  have hxy_norm : ‖x s - y_s‖ ≤ (P_A / ω) * ‖x s - x_av s‖ + (P_A * M_x + P_δ) / ω := by
    rw [hxy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le)]
    have hsum : ‖(periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)‖ ≤
        P_A * (‖x s - x_av s‖ + M_x) + P_δ := by
      calc ‖(periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)‖
        _ ≤ ‖(periodicPrimitive Atilde (ω * s)) (x s)‖ +
            ‖periodicPrimitive δtilde (ω * s)‖ := norm_add_le _ _
        _ ≤ ‖periodicPrimitive Atilde (ω * s)‖ * ‖x s‖ + P_δ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hP_δ_bdd _)
        _ ≤ P_A * (‖x s - x_av s‖ + M_x) + P_δ :=
            add_le_add (mul_le_mul (hP_A_bdd _) hxs_le (norm_nonneg _) hP_A_nonneg) le_rfl
    calc ω⁻¹ * ‖(periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)‖
      _ ≤ ω⁻¹ * (P_A * (‖x s - x_av s‖ + M_x) + P_δ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hω_pos.le)
      _ = (P_A / ω) * ‖x s - x_av s‖ + (P_A * M_x + P_δ) / ω := by ring
  have hPA_div : P_A / ω ≤ 1 / 4 := by
    rw [div_le_iff₀ hω_pos]; linarith
  have htri : ‖x s - x_av s‖ ≤ ‖y_s - x_av s‖ + ‖x s - y_s‖ := by
    calc ‖x s - x_av s‖ = ‖(y_s - x_av s) + (x s - y_s)‖ := by abel_nf
      _ ≤ ‖y_s - x_av s‖ + ‖x s - y_s‖ := norm_add_le _ _
  have hquarter : (P_A / ω) * ‖x s - x_av s‖ ≤ (1 / 4) * ‖x s - x_av s‖ :=
    mul_le_mul_of_nonneg_right hPA_div (norm_nonneg _)
  have hPAMx_nonneg : 0 ≤ (P_A * M_x + P_δ) / ω := by
    have hMx : 0 ≤ M_x := (norm_nonneg _).trans hx_av_s
    have hPδ : 0 ≤ P_δ := (norm_nonneg _).trans (hP_δ_bdd 0)
    positivity
  have hdiv2 : 2 * (P_A * M_x + P_δ) / ω = 2 * ((P_A * M_x + P_δ) / ω) := by ring
  linarith

private lemma norm_bogoliubovRemainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {Atilde : ℝ → E →L[ℝ] E} {g δtilde : ℝ → E}
    {B_A B_δ P_A P_δ M_x M_g η ω : ℝ}
    (hB_A : ∀ τ : ℝ, ‖Atilde τ‖ ≤ B_A) (hB_δ : ∀ τ : ℝ, ‖δtilde τ‖ ≤ B_δ)
    (hP_A : ∀ τ : ℝ, ‖periodicPrimitive Atilde τ‖ ≤ P_A)
    (hP_δ : ∀ τ : ℝ, ‖periodicPrimitive δtilde τ‖ ≤ P_δ)
    {x x_av g_av : ℝ → E} {s : ℝ}
    (hx_av_s : ‖x_av s‖ ≤ M_x) (hg_av_s : ‖g_av s‖ ≤ M_g) (hg_diff_s : ‖g s - g_av s‖ ≤ η) :
    ‖bogoliubovRemainder A Atilde g δtilde ω x s‖ ≤
      P_A * (2 * ‖A‖ + B_A) * ‖x s - x_av s‖ + P_A * η +
        (‖A‖ * (P_A * M_x + P_δ) + P_A * ((‖A‖ + B_A) * M_x + M_g + B_δ)) := by
  have hP_A0 : 0 ≤ P_A := (norm_nonneg _).trans (hP_A 0)
  have hB_A0 : 0 ≤ B_A := (norm_nonneg _).trans (hB_A 0)
  have hxs : ‖x s‖ ≤ ‖x s - x_av s‖ + M_x := by
    have h1 := norm_add_le (x s - x_av s) (x_av s)
    rw [sub_add_cancel] at h1
    linarith
  have hgs : ‖g s‖ ≤ M_g + η := by
    have h1 := norm_add_le (g s - g_av s) (g_av s)
    rw [sub_add_cancel] at h1
    linarith
  have hΦAx : ‖(periodicPrimitive Atilde (ω * s)) (x s)‖ ≤ P_A * (‖x s - x_av s‖ + M_x) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hP_A _) hxs (norm_nonneg _) hP_A0)
  have hΦsum : ‖(periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)‖ ≤
      P_A * (‖x s - x_av s‖ + M_x) + P_δ := by
    have h1 := norm_add_le ((periodicPrimitive Atilde (ω * s)) (x s))
      (periodicPrimitive δtilde (ω * s))
    have h2 := hP_δ (ω * s)
    linarith
  have hterm1 : ‖A ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s))‖ ≤
      ‖A‖ * (P_A * (‖x s - x_av s‖ + M_x) + P_δ) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hΦsum (norm_nonneg A))
  have hA_op : ‖A + Atilde (ω * s)‖ ≤ ‖A‖ + B_A := by
    have h1 := norm_add_le A (Atilde (ω * s))
    have h2 := hB_A (ω * s)
    linarith
  have hAx_norm : ‖(A + Atilde (ω * s)) (x s)‖ ≤ (‖A‖ + B_A) * (‖x s - x_av s‖ + M_x) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hA_op hxs (norm_nonneg _) (add_nonneg (norm_nonneg A) hB_A0))
  have hrhs_norm : ‖(A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)‖ ≤
      (‖A‖ + B_A) * (‖x s - x_av s‖ + M_x) + (M_g + η) + B_δ := by
    have h1 := norm_add_le ((A + Atilde (ω * s)) (x s) + g s) (δtilde (ω * s))
    have h2 := norm_add_le ((A + Atilde (ω * s)) (x s)) (g s)
    have h3 := hB_δ (ω * s)
    linarith
  have hterm2 :
      ‖(periodicPrimitive Atilde (ω * s)) ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s))‖ ≤
        P_A * ((‖A‖ + B_A) * (‖x s - x_av s‖ + M_x) + (M_g + η) + B_δ) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hP_A _) hrhs_norm (norm_nonneg _) hP_A0)
  rw [bogoliubovRemainder_apply]
  have hsub := norm_sub_le
    (A ((periodicPrimitive Atilde (ω * s)) (x s) + periodicPrimitive δtilde (ω * s)))
    ((periodicPrimitive Atilde (ω * s)) ((A + Atilde (ω * s)) (x s) + g s + δtilde (ω * s)))
  have hexpand : ‖A‖ * (P_A * (‖x s - x_av s‖ + M_x) + P_δ) +
      P_A * ((‖A‖ + B_A) * (‖x s - x_av s‖ + M_x) + (M_g + η) + B_δ) =
      P_A * (2 * ‖A‖ + B_A) * ‖x s - x_av s‖ + P_A * η +
        (‖A‖ * (P_A * M_x + P_δ) + P_A * ((‖A‖ + B_A) * M_x + M_g + B_δ)) := by ring
  linarith

section BanachTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space infinite-horizon uniform `O(1 / ω)` Bogoliubov periodic averaging bound.**
Assume `A : E →L[ℝ] E` has exponential semigroup decay `‖exp (r • A)‖ ≤ K_A * exp (-α * r)` for
`r ≥ 0` (`K_A > 0`, `α > 0`), and `Atilde : ℝ → E →L[ℝ] E` and `δtilde : ℝ → E` are continuous,
`T₀`-periodic (`T₀ > 0`), and have zero mean over `[0, T₀]`. Given uniform bounds `M_x ≥ 0` and
`M_g ≥ 0` on the averaged trajectory `x_av` and averaged forcing `g_av`, there exist a frequency
threshold `ω_star > 0` and a tracking constant `C_track ≥ 0` (independent of `x`, `x_av`, `g`,
`g_av`, `η`, `ω`, and `t`) such that every oscillatory Carathéodory solution `x` with
`‖g - g_av‖ ≤ η` a.e. on `[0, ∞)` satisfies
`‖x t - x_av t‖ ≤ 2 * K_A * ‖x 0 - x_av 0‖ + (4 * K_A / α) * η + C_track / ω` for all `t ≥ 0` and
`ω ≥ ω_star`. -/
theorem exists_freq_threshold_norm_sub_le_of_exp_decay {A : E →L[ℝ] E} {Atilde : ℝ → E →L[ℝ] E}
    {δtilde : ℝ → E} {K_A α T₀ M_x M_g : ℝ} (hK_A : 0 < K_A) (hα : 0 < α)
    (hdecay : ∀ r ≥ 0, ‖exp (r • A)‖ ≤ K_A * Real.exp (-α * r)) (hT₀ : 0 < T₀)
    (hAtilde_cont : Continuous Atilde) (hAtilde_per : Periodic Atilde T₀)
    (hAtilde_mean : ∫ s in (0 : ℝ)..T₀, Atilde s = 0)
    (hδtilde_cont : Continuous δtilde) (hδtilde_per : Periodic δtilde T₀)
    (hδtilde_mean : ∫ s in (0 : ℝ)..T₀, δtilde s = 0)
    (hM_x : 0 ≤ M_x) (hM_g : 0 ≤ M_g) :
    ∃ ω_star > 0, ∃ C_track ≥ 0,
      ∀ (x_av g_av : ℝ → E),
        IsLinearCaratheodorySolFrom A g_av 0 x_av →
        (∀ t ≥ 0, ‖x_av t‖ ≤ M_x) →
        (∀ᵐ s ∂volume.restrict (Ici 0), ‖g_av s‖ ≤ M_g) →
        ∀ ω ≥ ω_star, ∀ η ≥ 0, ∀ (x g : ℝ → E),
          IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω 0 x →
          (∀ᵐ s ∂volume.restrict (Ici 0), ‖g s - g_av s‖ ≤ η) →
          ∀ t ≥ 0,
            ‖x t - x_av t‖ ≤ 2 * K_A * ‖x 0 - x_av 0‖ + (4 * K_A / α) * η + C_track / ω := by
  obtain ⟨B_A, hB_A0, hB_A_Icc, hB_A⟩ :=
    exists_global_norm_le_of_periodic hT₀ hAtilde_cont hAtilde_per
  obtain ⟨B_δ, hB_δ0, hB_δ_Icc, hB_δ⟩ :=
    exists_global_norm_le_of_periodic hT₀ hδtilde_cont hδtilde_per
  let P_A : ℝ := T₀ * B_A
  let P_δ : ℝ := T₀ * B_δ
  have hP_A_bdd : ∀ τ : ℝ, ‖periodicPrimitive Atilde τ‖ ≤ P_A :=
    norm_periodicPrimitive_le hT₀ hAtilde_cont hAtilde_per hAtilde_mean hB_A0 hB_A_Icc
  have hP_δ_bdd : ∀ τ : ℝ, ‖periodicPrimitive δtilde τ‖ ≤ P_δ :=
    norm_periodicPrimitive_le hT₀ hδtilde_cont hδtilde_per hδtilde_mean hB_δ0 hB_δ_Icc
  let L_R : ℝ := P_A * (2 * ‖A‖ + B_A)
  let C_R : ℝ := ‖A‖ * (P_A * M_x + P_δ) + P_A * ((‖A‖ + B_A) * M_x + M_g + B_δ)
  let C₀ : ℝ := 2 * (P_A * M_x + P_δ)
  let C₂ : ℝ := C_R + L_R * C₀
  let ω_star : ℝ := max 1 (max (4 * P_A) ((8 * K_A * L_R) / α))
  let C_track : ℝ := (16 / 9) * (K_A / α) * C₂ + C₀
  have hω_star_pos : 0 < ω_star := zero_lt_one.trans_le (le_max_left _ _)
  have hC_track_nonneg : 0 ≤ C_track := by positivity
  refine ⟨ω_star, hω_star_pos, C_track, hC_track_nonneg,
    fun x_av g_av hx_av hx_av_bdd hg_av_bdd ω hω η hη x g hx hg_diff t ht ↦ ?_⟩
  have hω1 : 1 ≤ ω := (le_max_left _ _).trans hω
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω1
  have hω_PA : 4 * P_A ≤ ω := ((le_max_left _ _).trans (le_max_right _ _)).trans hω
  have hω_LR : (8 * K_A * L_R) / α ≤ ω := ((le_max_right _ _).trans (le_max_right _ _)).trans hω
  let u : ℝ → E := bogoliubovCoord Atilde δtilde ω x - x_av
  let F_u : ℝ → E :=
    (fun s ↦ g s + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s) - g_av
  have hu_sol : IsLinearCaratheodorySolFrom A F_u 0 u :=
    (isLinearCaratheodorySolFrom_bogoliubovCoord hω_pos.ne' hAtilde_cont hδtilde_cont hx).sub hx_av
  have hu0 : u 0 = x 0 - x_av 0 := by simp [u]
  have hcomp : IsCompact ((fun s ↦ ‖u s‖) '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hu_sol.continuousOn.mono Icc_subset_Ici_self))
  let S_t : ℝ := sSup ((fun s ↦ ‖u s‖) '' Icc 0 t)
  have hS_bdd : BddAbove ((fun s ↦ ‖u s‖) '' Icc 0 t) := hcomp.bddAbove
  have hu_le_S : ∀ s ∈ Icc 0 t, ‖u s‖ ≤ S_t :=
    fun s hs ↦ le_csSup hS_bdd (mem_image_of_mem _ hs)
  have hS_nonneg : 0 ≤ S_t := (norm_nonneg _).trans (hu_le_S 0 ⟨le_rfl, ht⟩)
  let M_t : ℝ := (3 / 2) * η + (2 * L_R / ω) * S_t + C₂ / ω
  have hM_t_nonneg : 0 ≤ M_t := by positivity
  have hFu_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖F_u s‖ ≤ M_t := by
    have hsub_t : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
    have hg_av_t := ae_restrict_of_ae_restrict_of_subset hsub_t hg_av_bdd
    have hg_diff_t := ae_restrict_of_ae_restrict_of_subset hsub_t hg_diff
    filter_upwards [ae_restrict_mem measurableSet_Icc, hg_av_t, hg_diff_t] with s hs hg_av_s hgd_s
    have he_bo :=
      norm_sub_le_of_bogoliubovCoord (x := x) hP_A_bdd hP_δ_bdd hω_pos hω_PA (hx_av_bdd s hs.1)
    have hus_le : ‖bogoliubovCoord Atilde δtilde ω x s - x_av s‖ ≤ S_t := hu_le_S s hs
    have he_le : ‖x s - x_av s‖ ≤ (4 / 3 : ℝ) * S_t + C₀ / ω := by
      dsimp only [C₀]; linarith
    have hR_raw := norm_bogoliubovRemainder_le (A := A) (ω := ω) (x := x) hB_A hB_δ hP_A_bdd
      hP_δ_bdd (hx_av_bdd s hs.1) hg_av_s hgd_s
    have hLR_mul : L_R * ‖x s - x_av s‖ ≤ L_R * ((4 / 3 : ℝ) * S_t + C₀ / ω) :=
      mul_le_mul_of_nonneg_left he_le (by positivity)
    have hR_le : ‖bogoliubovRemainder A Atilde g δtilde ω x s‖ ≤
        L_R * ((4 / 3 : ℝ) * S_t + C₀ / ω) + P_A * η + C_R := by
      dsimp only [L_R, C_R] at hR_raw ⊢; linarith
    have hPA_div : P_A / ω ≤ 1 / 4 := (div_le_iff₀ hω_pos).mpr (by linarith)
    have hPA_η : (P_A / ω) * η ≤ (1 / 2) * η :=
      (mul_le_mul_of_nonneg_right hPA_div hη).trans (by linarith)
    have hC0_sq : (L_R * C₀) / (ω * ω) ≤ (L_R * C₀) / ω := by
      have hLC0 : 0 ≤ L_R * C₀ := by positivity
      have hω_sq : ω ≤ ω * ω := le_mul_of_one_le_left hω_pos.le hω1
      exact div_le_div_of_nonneg_left hLC0 hω_pos hω_sq
    have hFu_eq : F_u s = (g s - g_av s) + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s := by
      simp only [F_u, Pi.sub_apply]; abel
    rw [hFu_eq]
    calc ‖(g s - g_av s) + ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s‖
      _ ≤ ‖g s - g_av s‖ + ‖ω⁻¹ • bogoliubovRemainder A Atilde g δtilde ω x s‖ := norm_add_le _ _
      _ ≤ η + ω⁻¹ * (L_R * ((4 / 3 : ℝ) * S_t + C₀ / ω) + P_A * η + C_R) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le)]
          exact add_le_add hgd_s (mul_le_mul_of_nonneg_left hR_le (inv_nonneg.mpr hω_pos.le))
      _ = (η + (P_A / ω) * η) + ((4 / 3 : ℝ) * ((L_R / ω) * S_t)) +
          (C_R / ω + (L_R * C₀) / (ω * ω)) := by ring
      _ ≤ M_t := by
          have hLR_nonneg : 0 ≤ (L_R / ω) * S_t := by positivity
          have hMt_eq : M_t = (3 / 2 : ℝ) * η + 2 * ((L_R / ω) * S_t) +
              (C_R / ω + (L_R * C₀) / ω) := by dsimp only [M_t, C₂]; ring
          linarith
  have hS_boot : S_t ≤ K_A * ‖u 0‖ + (K_A / α) * M_t := by
    refine csSup_le ⟨‖u 0‖, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hiss := norm_le_iss_of_exp_decay hK_A.le hα hdecay hu_sol hr.1 hM_t_nonneg
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hr.2) hFu_ae)
    have hexp_le : Real.exp (-α * (r - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.1, hα])
    have hinit : K_A * Real.exp (-α * (r - 0)) * ‖u 0‖ ≤ K_A * ‖u 0‖ := by
      calc K_A * Real.exp (-α * (r - 0)) * ‖u 0‖
        _ ≤ K_A * 1 * ‖u 0‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le hK_A.le) (norm_nonneg _)
        _ = K_A * ‖u 0‖ := by ring
    linarith
  have hcoef_quarter : (K_A / α) * (2 * L_R / ω) ≤ 1 / 4 := by
    have hpos_αω : 0 < α * ω := mul_pos hα hω_pos
    have h1 : 8 * K_A * L_R ≤ α * ω := by
      have := (div_le_iff₀ hα).mp hω_LR; linarith
    have h2 : (K_A / α) * (2 * L_R / ω) = (2 * K_A * L_R) / (α * ω) := by ring
    rw [h2, div_le_iff₀ hpos_αω]; linarith
  have hS_quarter : (K_A / α) * ((2 * L_R / ω) * S_t) ≤ (1 / 4) * S_t := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef_quarter hS_nonneg
  have hS_closed : S_t ≤
      (4 / 3 : ℝ) * K_A * ‖u 0‖ + 2 * (K_A / α) * η + (4 / 3 : ℝ) * (((K_A / α) * C₂) / ω) := by
    have hMt_expand : (K_A / α) * M_t =
        (3 / 2 : ℝ) * (K_A / α) * η + (K_A / α) * ((2 * L_R / ω) * S_t) +
          ((K_A / α) * C₂) / ω := by
      dsimp only [M_t]; ring
    rw [hMt_expand] at hS_boot
    linarith
  have het_bo :=
    norm_sub_le_of_bogoliubovCoord (x := x) hP_A_bdd hP_δ_bdd hω_pos hω_PA (hx_av_bdd t ht)
  have hut_le : ‖bogoliubovCoord Atilde δtilde ω x t - x_av t‖ ≤ S_t := hu_le_S t ⟨ht, le_rfl⟩
  have het : ‖x t - x_av t‖ ≤ (4 / 3 : ℝ) * S_t + C₀ / ω := by
    dsimp only [C₀]; linarith
  have hKA_u0_nonneg : 0 ≤ K_A * ‖x 0 - x_av 0‖ := mul_nonneg hK_A.le (norm_nonneg _)
  have hKA_η_nonneg : 0 ≤ (K_A / α) * η := by positivity
  rw [hu0] at hS_closed
  have hCtrack_div : C_track / ω =
      (16 / 9 : ℝ) * (((K_A / α) * C₂) / ω) + C₀ / ω := by
    dsimp only [C_track]; ring
  have h4a_eq : (4 * K_A / α) * η = 4 * ((K_A / α) * η) := by ring
  linarith

/-- **Matched-forcing, matched-initial-state Banach-space periodic averaging corollary.**
When `x 0 = x_av 0` and `g = g_av`, the oscillatory Carathéodory trajectory tracks the averaged
trajectory within `C_track / ω` uniformly for all `t ≥ 0` and `ω ≥ ω_star`. -/
theorem exists_freq_threshold_norm_sub_le_div_of_exp_decay {A : E →L[ℝ] E}
    {Atilde : ℝ → E →L[ℝ] E} {δtilde : ℝ → E} {K_A α T₀ M_x M_g : ℝ}
    (hK_A : 0 < K_A) (hα : 0 < α)
    (hdecay : ∀ r ≥ 0, ‖exp (r • A)‖ ≤ K_A * Real.exp (-α * r)) (hT₀ : 0 < T₀)
    (hAtilde_cont : Continuous Atilde) (hAtilde_per : Periodic Atilde T₀)
    (hAtilde_mean : ∫ s in (0 : ℝ)..T₀, Atilde s = 0)
    (hδtilde_cont : Continuous δtilde) (hδtilde_per : Periodic δtilde T₀)
    (hδtilde_mean : ∫ s in (0 : ℝ)..T₀, δtilde s = 0)
    (hM_x : 0 ≤ M_x) (hM_g : 0 ≤ M_g) :
    ∃ ω_star > 0, ∃ C_track ≥ 0,
      ∀ (x_av g_av : ℝ → E),
        IsLinearCaratheodorySolFrom A g_av 0 x_av →
        (∀ t ≥ 0, ‖x_av t‖ ≤ M_x) →
        (∀ᵐ s ∂volume.restrict (Ici 0), ‖g_av s‖ ≤ M_g) →
        ∀ ω ≥ ω_star, ∀ x : ℝ → E,
          IsOscillatoryLinearCaratheodorySolFrom A Atilde g_av δtilde ω 0 x →
          x 0 = x_av 0 →
          ∀ t ≥ 0, ‖x t - x_av t‖ ≤ C_track / ω := by
  obtain ⟨ω_star, hω_star, C_track, hC_track, htrack⟩ :=
    exists_freq_threshold_norm_sub_le_of_exp_decay hK_A hα hdecay hT₀
      hAtilde_cont hAtilde_per hAtilde_mean hδtilde_cont hδtilde_per hδtilde_mean hM_x hM_g
  refine ⟨ω_star, hω_star, C_track, hC_track,
    fun x_av g_av hx_av hx_av_bdd hg_av_bdd ω hω x hx hx0 t ht ↦ ?_⟩
  have h := htrack x_av g_av hx_av hx_av_bdd hg_av_bdd ω hω 0 le_rfl x g_av hx
    (Filter.Eventually.of_forall fun s ↦ by simp) t ht
  simpa [hx0] using h

end BanachTracking

section HurwitzTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-dimensional Hurwitz periodic averaging theorem.**
If `A : E →L[ℝ] E` is Hurwitz stable on a finite-dimensional real normed space `E`, and `Atilde`
and `δtilde` are continuous, `T₀`-periodic (`T₀ > 0`), and zero-mean over `[0, T₀]`, then there
exist `K_u > 0`, `ω_star > 0`, and `C_track ≥ 0` such that every oscillatory Carathéodory solution
`x` with `‖g - g_av‖ ≤ η` a.e. on `[0, ∞)` satisfies
`‖x t - x_av t‖ ≤ K_u * ‖x 0 - x_av 0‖ + K_u * η + C_track / ω` for all `t ≥ 0` and `ω ≥ ω_star`. -/
theorem exists_freq_threshold_norm_sub_le_of_isHurwitzStable {A : E →L[ℝ] E}
    {Atilde : ℝ → E →L[ℝ] E} {δtilde : ℝ → E} {T₀ M_x M_g : ℝ}
    (hA : A.IsHurwitzStable) (hT₀ : 0 < T₀)
    (hAtilde_cont : Continuous Atilde) (hAtilde_per : Periodic Atilde T₀)
    (hAtilde_mean : ∫ s in (0 : ℝ)..T₀, Atilde s = 0)
    (hδtilde_cont : Continuous δtilde) (hδtilde_per : Periodic δtilde T₀)
    (hδtilde_mean : ∫ s in (0 : ℝ)..T₀, δtilde s = 0)
    (hM_x : 0 ≤ M_x) (hM_g : 0 ≤ M_g) :
    ∃ K_u > 0, ∃ ω_star > 0, ∃ C_track ≥ 0,
      ∀ (x_av g_av : ℝ → E),
        IsLinearCaratheodorySolFrom A g_av 0 x_av →
        (∀ t ≥ 0, ‖x_av t‖ ≤ M_x) →
        (∀ᵐ s ∂volume.restrict (Ici 0), ‖g_av s‖ ≤ M_g) →
        ∀ ω ≥ ω_star, ∀ η ≥ 0, ∀ (x g : ℝ → E),
          IsOscillatoryLinearCaratheodorySolFrom A Atilde g δtilde ω 0 x →
          (∀ᵐ s ∂volume.restrict (Ici 0), ‖g s - g_av s‖ ≤ η) →
          ∀ t ≥ 0, ‖x t - x_av t‖ ≤ K_u * ‖x 0 - x_av 0‖ + K_u * η + C_track / ω := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K_A, α, hK_A, hα, hdecay⟩ := hA.exists_exp_decay
  obtain ⟨ω_star, hω_star, C_track, hC_track, htrack⟩ :=
    exists_freq_threshold_norm_sub_le_of_exp_decay hK_A hα hdecay hT₀
      hAtilde_cont hAtilde_per hAtilde_mean hδtilde_cont hδtilde_per hδtilde_mean hM_x hM_g
  let K_u : ℝ := max (2 * K_A) (4 * K_A / α)
  have hK_u : 0 < K_u := ( by positivity : 0 < 2 * K_A ).trans_le (le_max_left _ _)
  refine ⟨K_u, hK_u, ω_star, hω_star, C_track, hC_track,
    fun x_av g_av hx_av hx_av_bdd hg_av_bdd ω hω η hη x g hx hg_diff t ht ↦ ?_⟩
  have hb := htrack x_av g_av hx_av hx_av_bdd hg_av_bdd ω hω η hη x g hx hg_diff t ht
  have h1 : 2 * K_A * ‖x 0 - x_av 0‖ ≤ K_u * ‖x 0 - x_av 0‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : (4 * K_A / α) * η ≤ K_u * η :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  linarith

/-- **Matched-forcing, matched-initial-state Hurwitz periodic averaging corollary.**
Under `A.IsHurwitzStable`, when `x 0 = x_av 0` and `g = g_av`, the oscillatory Carathéodory
trajectory satisfies `‖x t - x_av t‖ ≤ C_track / ω` uniformly for all `t ≥ 0` and `ω ≥ ω_star`. -/
theorem exists_freq_threshold_norm_sub_le_div_of_isHurwitzStable {A : E →L[ℝ] E}
    {Atilde : ℝ → E →L[ℝ] E} {δtilde : ℝ → E} {T₀ M_x M_g : ℝ}
    (hA : A.IsHurwitzStable) (hT₀ : 0 < T₀)
    (hAtilde_cont : Continuous Atilde) (hAtilde_per : Periodic Atilde T₀)
    (hAtilde_mean : ∫ s in (0 : ℝ)..T₀, Atilde s = 0)
    (hδtilde_cont : Continuous δtilde) (hδtilde_per : Periodic δtilde T₀)
    (hδtilde_mean : ∫ s in (0 : ℝ)..T₀, δtilde s = 0)
    (hM_x : 0 ≤ M_x) (hM_g : 0 ≤ M_g) :
    ∃ ω_star > 0, ∃ C_track ≥ 0,
      ∀ (x_av g_av : ℝ → E),
        IsLinearCaratheodorySolFrom A g_av 0 x_av →
        (∀ t ≥ 0, ‖x_av t‖ ≤ M_x) →
        (∀ᵐ s ∂volume.restrict (Ici 0), ‖g_av s‖ ≤ M_g) →
        ∀ ω ≥ ω_star, ∀ x : ℝ → E,
          IsOscillatoryLinearCaratheodorySolFrom A Atilde g_av δtilde ω 0 x →
          x 0 = x_av 0 →
          ∀ t ≥ 0, ‖x t - x_av t‖ ≤ C_track / ω := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K_A, α, hK_A, hα, hdecay⟩ := hA.exists_exp_decay
  exact exists_freq_threshold_norm_sub_le_div_of_exp_decay hK_A hα hdecay hT₀
    hAtilde_cont hAtilde_per hAtilde_mean hδtilde_cont hδtilde_per hδtilde_mean hM_x hM_g

end HurwitzTracking

end TrackingBounds

/-! ### 5. Planar Non-Vacuity Witnesses and Zero-Mean Sharpness Counterexamples -/

section Witnesses

/-- **Planar non-vacuity witness and zero-mean sharpness counterexample** on
`EuclideanSpace ℝ (Fin 2)`:
1. *Positive oscillatory averaging witness*: for `A = -id`, `Atilde τ = sin τ • id` (nonzero,
   `2π`-periodic, zero-mean), and `δtilde τ = cos τ • e₀` (nonzero, `2π`-periodic, zero-mean),
   there exist `ω_star > 0`, `C_track ≥ 0`, and an explicit active oscillatory trajectory family
   `x_fam ω` solving `x' = (A + Atilde (ω * t)) x + δtilde (ω * t)` with `x_fam ω 0 = 0` and
   `‖x_fam ω t‖ ≤ C_track / ω` for all `ω ≥ ω_star` and `t ≥ 0`.
2. *Sharpness of zero-mean forcing*: for `A = -id`, `Atilde = 0`, and constant nonzero `2π`-periodic
   forcing `δtilde τ = e₀` (`∫_0^{2π} δtilde ≠ 0`) with averaged equilibrium `x_av = 0`, the
   stationary solution `x_stat(t) = e₀` satisfies `‖x_stat t - x_av t‖ = ‖e₀‖ > 0` for all `ω > 0`
   and `t ≥ 0`, and the zero-initial-data solution `x_zero(t) = (1 - exp (-t)) • e₀`
   (`x_zero 0 = 0`) refutes any uniform `O(1 / ω)` bound `‖x_zero t - x_av t‖ ≤ C_track / ω`. -/
theorem exists_periodicAveraging_witness_and_sharpness :
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Atilde : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (δtilde : ℝ → EuclideanSpace ℝ (Fin 2)) (T₀ ω_star C_track : ℝ)
      (x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      A.IsHurwitzStable ∧ 0 < T₀ ∧ 0 < ω_star ∧ 0 ≤ C_track ∧
      Atilde (Real.pi / 2) ≠ 0 ∧ δtilde 0 ≠ 0 ∧
      Continuous Atilde ∧ Periodic Atilde T₀ ∧ (∫ s in (0 : ℝ)..T₀, Atilde s = 0) ∧
      Continuous δtilde ∧ Periodic δtilde T₀ ∧ (∫ s in (0 : ℝ)..T₀, δtilde s = 0) ∧
      ∀ ω ≥ ω_star,
        IsOscillatoryLinearCaratheodorySolFrom A Atilde 0 δtilde ω 0 (x_fam ω) ∧
        x_fam ω 0 = 0 ∧ ∀ t ≥ 0, ‖x_fam ω t‖ ≤ C_track / ω) ∧
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (δtilde : ℝ → EuclideanSpace ℝ (Fin 2)) (T₀ : ℝ)
      (x_stat x_zero : ℝ → EuclideanSpace ℝ (Fin 2)),
      A.IsHurwitzStable ∧ 0 < T₀ ∧ Continuous δtilde ∧ Periodic δtilde T₀ ∧
      (∫ s in (0 : ℝ)..T₀, δtilde s ≠ 0) ∧
      (∀ ω > 0, IsOscillatoryLinearCaratheodorySolFrom A 0 0 δtilde ω 0 x_stat ∧
        ∀ t ≥ 0, 0 < ‖x_stat t‖) ∧
      (∀ ω > 0, IsOscillatoryLinearCaratheodorySolFrom A 0 0 δtilde ω 0 x_zero ∧ x_zero 0 = 0) ∧
      ¬ ∃ ω_star > 0, ∃ C_track ≥ 0, ∀ ω ≥ ω_star, ∀ t ≥ 0, ‖x_zero t‖ ≤ C_track / ω) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let v : E := EuclideanSpace.single 0 (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : E ↦ u 0) h
    simp [v] at h0
  let A : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  have hA : A.IsHurwitzStable := ContinuousLinearMap.isHurwitzStable_neg_id
  let T₀ : ℝ := 2 * Real.pi
  have hT₀ : 0 < T₀ := by positivity
  constructor
  · let Atilde : ℝ → E →L[ℝ] E := fun τ ↦ Real.sin τ • ContinuousLinearMap.id ℝ E
    let δtilde : ℝ → E := fun τ ↦ Real.cos τ • v
    have hAtilde_ne : Atilde (Real.pi / 2) ≠ 0 := by
      intro h
      have hv0 := congrArg (fun L : E →L[ℝ] E ↦ L v) h
      simp [Atilde, hv] at hv0
    have hδtilde_ne : δtilde 0 ≠ 0 := by simp [δtilde, hv]
    have hAtilde_cont : Continuous Atilde := Real.continuous_sin.smul continuous_const
    have hδtilde_cont : Continuous δtilde := Real.continuous_cos.smul continuous_const
    have hAtilde_per : Periodic Atilde T₀ := fun τ ↦ by simp [Atilde, T₀, Real.sin_add_two_pi]
    have hδtilde_per : Periodic δtilde T₀ := fun τ ↦ by simp [δtilde, T₀, Real.cos_add_two_pi]
    have hsin_int : ∫ s in (0 : ℝ)..T₀, Real.sin s = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) T₀, HasDerivAt (fun u : ℝ ↦ -Real.cos u) (Real.sin s) s :=
        fun s _ ↦ by simpa using (Real.hasDerivAt_cos s).fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_sin.intervalIntegrable 0 T₀)]
      simp [T₀]
    have hcos_int : ∫ s in (0 : ℝ)..T₀, Real.cos s = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) T₀, HasDerivAt Real.sin (Real.cos s) s :=
        fun s _ ↦ Real.hasDerivAt_sin s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_cos.intervalIntegrable 0 T₀)]
      simp [T₀]
    have hAtilde_mean : ∫ s in (0 : ℝ)..T₀, Atilde s = 0 := by
      simp [Atilde, intervalIntegral.integral_smul_const, hsin_int]
    have hδtilde_mean : ∫ s in (0 : ℝ)..T₀, δtilde s = 0 := by
      simp [δtilde, intervalIntegral.integral_smul_const, hcos_int]
    obtain ⟨ω_star, hω_star, C_track, hC_track, htrack⟩ :=
      exists_freq_threshold_norm_sub_le_div_of_isHurwitzStable hA hT₀
        hAtilde_cont hAtilde_per hAtilde_mean hδtilde_cont hδtilde_per hδtilde_mean
        (M_x := 0) (M_g := 0) le_rfl le_rfl
    let φ : ℝ → ℝ → ℝ := fun ω t ↦ -t + (1 - Real.cos (ω * t)) / ω
    let x_fam : ℝ → ℝ → E := fun ω t ↦
      (Real.exp (φ ω t) * ∫ u in (0 : ℝ)..t, Real.exp (-φ ω u) * Real.cos (ω * u)) • v
    refine ⟨A, Atilde, δtilde, T₀, ω_star, C_track, x_fam, hA, hT₀, hω_star, hC_track,
      hAtilde_ne, hδtilde_ne, hAtilde_cont, hAtilde_per, hAtilde_mean,
      hδtilde_cont, hδtilde_per, hδtilde_mean, fun ω hω ↦ ?_⟩
    have hω_pos : 0 < ω := hω_star.trans_le hω
    have hφ_deriv : ∀ t : ℝ, HasDerivAt (φ ω) (-1 + Real.sin (ω * t)) t := by
      intro t
      have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hcos : HasDerivAt (fun r : ℝ ↦ 1 - Real.cos (ω * r)) (ω * Real.sin (ω * t)) t := by
        simpa using ((Real.hasDerivAt_cos (ω * t)).scomp t hlin).const_sub 1
      refine ((hasDerivAt_neg t).add (hcos.div_const ω)).congr_deriv ?_
      field_simp [hω_pos.ne']
    have hintegrand_cont : Continuous (fun u : ℝ ↦ Real.exp (-φ ω u) * Real.cos (ω * u)) :=
      (Real.continuous_exp.comp
        ((continuous_neg.add
          ((continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).div_const ω)).neg)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hx_deriv : ∀ t ≥ (0 : ℝ),
        HasDerivAt (x_fam ω) ((A + Atilde (ω * t)) (x_fam ω t) + 0 + δtilde (ω * t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (φ ω r))
          (Real.exp (φ ω t) * (-1 + Real.sin (ω * t))) t :=
        (hφ_deriv t).exp
      have hd2 : HasDerivAt
          (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, Real.exp (-φ ω u) * Real.cos (ω * u))
          (Real.exp (-φ ω t) * Real.cos (ω * t)) t :=
        (hintegrand_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
      refine ((hd1.mul hd2).smul_const v).congr_deriv ?_
      have hexp_cancel : Real.exp (φ ω t) * (Real.exp (-φ ω t) * Real.cos (ω * t)) =
          Real.cos (ω * t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      simp only [A, Atilde, δtilde, x_fam, add_apply, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, add_zero, hexp_cancel, ← neg_smul, smul_smul, ← add_smul]
      congr 1; ring
    have hx_sol : IsOscillatoryLinearCaratheodorySolFrom A Atilde 0 δtilde ω 0 (x_fam ω) :=
      IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt hAtilde_cont hδtilde_cont hx_deriv
        fun _ _ ↦ intervalIntegrable_const
    have hx0 : x_fam ω 0 = 0 := by simp [x_fam]
    refine ⟨hx_sol, hx0, fun t ht ↦ ?_⟩
    have hb := htrack 0 0 (isLinearCaratheodorySolFrom_zero A 0)
      (fun _ _ ↦ by simp) (Filter.Eventually.of_forall fun _ ↦ by simp) ω hω (x_fam ω) hx_sol
      hx0 t ht
    simpa using hb
  · let δtilde : ℝ → E := fun _ ↦ v
    let x_stat : ℝ → E := fun _ ↦ v
    let x_zero : ℝ → E := fun t ↦ (1 - Real.exp (-t)) • v
    have hδ_mean_ne : ∫ s in (0 : ℝ)..T₀, δtilde s ≠ 0 := by
      simp only [δtilde, intervalIntegral.integral_const, sub_zero]
      exact smul_ne_zero hT₀.ne' hv
    have hx_stat : ∀ ω > 0, IsOscillatoryLinearCaratheodorySolFrom A 0 0 δtilde ω 0 x_stat ∧
        ∀ t ≥ 0, 0 < ‖x_stat t‖ := by
      intro ω _
      refine ⟨IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt continuous_const
        continuous_const (fun t _ ↦ ?_) (fun _ _ ↦ intervalIntegrable_const),
        fun _ _ ↦ norm_pos_iff.mpr hv⟩
      simpa [A, δtilde, x_stat] using hasDerivAt_const t v
    have hx_zero : ∀ ω > 0,
        IsOscillatoryLinearCaratheodorySolFrom A 0 0 δtilde ω 0 x_zero ∧ x_zero 0 = 0 := by
      intro ω _
      refine ⟨IsOscillatoryLinearCaratheodorySolFrom.of_hasDerivAt continuous_const
        continuous_const (fun t _ ↦ ?_) (fun _ _ ↦ intervalIntegrable_const), by simp [x_zero]⟩
      have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r)) (Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp.const_sub 1
      refine (hd.smul_const v).congr_deriv ?_
      simp only [A, δtilde, x_zero, Pi.zero_apply, add_zero, neg_apply,
        ContinuousLinearMap.id_apply]
      module
    have hrefute : ¬ ∃ ω_star > 0, ∃ C_track ≥ 0,
        ∀ ω ≥ ω_star, ∀ t ≥ 0, ‖x_zero t‖ ≤ C_track / ω := by
      rintro ⟨ω_star, hω_star, C_track, hC_track, hbound⟩
      have hpos_x1 : 0 < ‖x_zero 1‖ := by
        have h1 : 0 < 1 - Real.exp (-1 : ℝ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
        rw [norm_smul, Real.norm_of_nonneg h1.le]
        exact mul_pos h1 (norm_pos_iff.mpr hv)
      let ω_test : ℝ := max ω_star ((C_track + 1) / ‖x_zero 1‖)
      have hω_test_pos : 0 < ω_test := hω_star.trans_le (le_max_left _ _)
      have hb := hbound ω_test (le_max_left _ _) 1 zero_le_one
      have hmul : ‖x_zero 1‖ * ω_test ≤ C_track := ( le_div_iff₀ hω_test_pos ).mp hb
      have hge : C_track + 1 ≤ ‖x_zero 1‖ * ω_test := by
        have := mul_le_mul_of_nonneg_left (le_max_right ω_star ((C_track + 1) / ‖x_zero 1‖))
          hpos_x1.le
        rwa [mul_div_cancel₀ _ hpos_x1.ne'] at this
      linarith
    exact ⟨A, δtilde, T₀, x_stat, x_zero, hA, hT₀, continuous_const, fun _ ↦ rfl,
      hδ_mean_ne, hx_stat, hx_zero, hrefute⟩

end Witnesses

end ODE

end
