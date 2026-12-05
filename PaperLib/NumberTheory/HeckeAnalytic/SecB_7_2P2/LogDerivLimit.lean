/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckePNT
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.HeckeEulerLog
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.OscillatoryTail
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.NumberField.DedekindZeta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.SumCoeff
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Basic

/-!
# Uniform 1-Line Convergence of Hecke Logarithmic Derivatives

This module establishes the canonical continuation of finite Hecke `L`-functions and the uniform
1-line convergence of the von Mangoldt partial sums `∑_{N(A) ≤ x} χ(A) Λ_K(A) / N(A)^{1 + it}`
(Theorem B.7.1.2) for every number field `K` and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`):

1. **Canonical finite Hecke L-function continuation `unitaryHeckeLFunction`** on `{s | 0 < s.re}`
   (for `χ|_{C_K¹} ≠ 1`) and `{s | 1 - 1/[K:ℚ] < s.re} \ {1 + i t₀}` (for `χ = |·|^{-i t₀}`),
   nonvanishing on `{s | 1 ≤ s.re}` (resp. `{s | 1 ≤ s.re} \ {1 + i t₀}`).
2. **Holomorphic continuation of the logarithmic derivative**:
   - When `χ` is nontrivial on `C_K¹`, `-L_f'/L_f` is holomorphic on an open neighborhood of
     `{s | 1 ≤ s.re}` (`exists_isOpen_differentiableOn_neg_logDeriv_unitaryHeckeLFunction`).
   - For the Dedekind zeta function `ζ_K`, `-ζ_K'/ζ_K - 1/(s - 1)` extends holomorphically to an
     open neighborhood of `{s | 1 ≤ s.re}`
     (`exists_isOpen_differentiableOn_neg_logDeriv_dedekindZeta_sub`).
3. **Uniform 1-line von Mangoldt convergence** on compact subsets of `ℝ` (resp. `ℝ \ {0}` for
   `ζ_K`) via `UniformNewman.tendstoUniformlyOn_newmanLaplace_integral` and
   `UnitaryHeckePNT.isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight` /
   `TauCeti.primeIdealTheorem`
   (`tendstoUniformlyOn_vonMangoldt_one_add_mul_I_of_nontrivial`,
   `tendstoUniformlyOn_vonMangoldt_dedekindZeta_one_add_mul_I`).
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField
  PaperLib.LSeries Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LSeries Topology
open scoped BigOperators Interval NumberField Real nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Canonical L-function Continuation on `Re s ≥ 1` -/

/-- The canonical finite Hecke `L`-function `L_f(s, χ)` of a unitary Hecke character `χ`
(`χ.shift = 0`), defined on `{s | 0 < s.re}` (away from `s = 1 + i t₀` when `χ = |·|^{-i t₀}`):
- if `∀ t : ℝ, χ ≠ normPow K (I * t)` (equivalently `χ|_{C_K¹} ≠ 1`), it is the unique analytic
  continuation of `LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)` to
  `{s | 0 < s.re}` given by `exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter`;
- if `∃ t₀ : ℝ, χ = normPow K (-(I * t₀))` (equivalently `χ|_{C_K¹} = 1`), it is the meromorphic
  continuation `ζ_K(s - i t₀)` constructed from `exists_differentiableOn_eq_dedekindZeta_sub`. -/
def unitaryHeckeLFunction {χ : HeckeCharacter K} (hχ : χ.shift = 0) (s : ℂ) : ℂ := by
  classical
  exact
    if hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)) then
      (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt).choose s
    else
      let t₀ : ℝ := -Classical.choose (not_forall.mp hnt)
      let G : ℂ → ℂ := (exists_differentiableOn_eq_dedekindZeta_sub K).choose
      G (s - Complex.I * (t₀ : ℂ)) +
        (dedekindZeta_residue K : ℂ) / (s - Complex.I * (t₀ : ℂ) - 1)

/-- For a unitary character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunction hχ` is analytic on
`{s | 0 < s.re}`. -/
theorem analyticOnNhd_unitaryHeckeLFunction_of_nontrivial {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    AnalyticOnNhd ℂ (unitaryHeckeLFunction hχ) {s : ℂ | 0 < s.re} := by
  have heq : unitaryHeckeLFunction hχ =
      (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt).choose := by
    funext s; unfold unitaryHeckeLFunction; simp [hnt]
  rw [heq]
  exact (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt).choose_spec.1

/-- For a unitary character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunction hχ` agrees with the
Dirichlet series `LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)` on
`{s | 1 < s.re}`. -/
theorem eqOn_unitaryHeckeLFunction_LSeries_of_nontrivial {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    Set.EqOn (unitaryHeckeLFunction hχ)
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := by
  intro s hs
  unfold unitaryHeckeLFunction
  simp only [dite_eq_left hnt]
  exact (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt).choose_spec.2 hs

/-- For a unitary character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunction hχ s ≠ 0` for all
`s` with `1 ≤ s.re`. -/
theorem unitaryHeckeLFunction_ne_zero_of_nontrivial {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {s : ℂ} (hs : 1 ≤ s.re) :
    unitaryHeckeLFunction hχ s ≠ 0 :=
  unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt
    (analyticOnNhd_unitaryHeckeLFunction_of_nontrivial hχ hnt)
    (eqOn_unitaryHeckeLFunction_LSeries_of_nontrivial hχ hnt) hs

/-- For `χ = HeckeCharacter.normPow K (-(I * t₀))`, the unitary Hecke weight is the norm twist
of the trivial weight by `-(I * t₀)`. -/
theorem unitaryHeckeWeight_normPow_neg_I_mul (t₀ : ℝ) :
    unitaryHeckeWeight (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
        (by rw [HeckeCharacter.shift_normPow]; simp) =
      UnitaryIdealWeight.normTwist (-(Complex.I * (t₀ : ℂ))) (by simp) 1 := by
  have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
  have h1 := unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K) HeckeCharacter.shift_one (-t₀)
  apply Subtype.ext
  have hval := congrArg Subtype.val h1
  rw [val_unitaryHeckeWeight, one_mul, UnitaryIdealWeight.val_normTwist,
    unitaryHeckeWeight_one] at hval
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist, hcast]
  exact hval

/-- For `χ = HeckeCharacter.normPow K (-(I * t₀))`, the L-series of `unitaryHeckeWeight χ hχ`
equals `dedekindZeta K (s - I * t₀)` on `{s | 1 < s.re}` (in fact for all `s`). -/
theorem LSeries_unitaryHeckeWeight_normPow_neg_I_mul (t₀ : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
        (by rw [HeckeCharacter.shift_normPow]; simp)).toIdealArithmeticFunction) s =
      dedekindZeta K (s - Complex.I * (t₀ : ℂ)) := by
  rw [unitaryHeckeWeight_normPow_neg_I_mul t₀,
    funext (UnitaryIdealWeight.normCoeff_normTwist (-(Complex.I * (t₀ : ℂ))) (by simp) 1),
    LSeries.LSeries_mul_natCast_cpow_neg, UnitaryIdealWeight.toIdealArithmeticFunction_one,
    dedekindZeta_eq_LSeries_normCoeff_one, sub_eq_add_neg]

/-- For `χ = HeckeCharacter.normPow K (-(I * t₀))`, `unitaryHeckeLFunction hχ s` agrees with
the meromorphic continuation `G (s - I * t₀) + κ_K / (s - I * t₀ - 1)` of `ζ_K(s - I * t₀)`. -/
theorem unitaryHeckeLFunction_eq_dedekindZeta_shift {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) (s : ℂ) :
    unitaryHeckeLFunction hχ s =
      (exists_differentiableOn_eq_dedekindZeta_sub K).choose (s - Complex.I * (t₀ : ℂ)) +
        (dedekindZeta_residue K : ℂ) / (s - Complex.I * (t₀ : ℂ) - 1) := by
  have hnot : ¬ ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)) := by
    intro h
    have hneg := h (-t₀)
    apply hneg
    rw [ht₀]
    congr 1; push_cast; ring
  unfold unitaryHeckeLFunction
  rw [dite_eq_right hnot]
  dsimp only
  set t₁ : ℝ := Classical.choose (not_forall.mp hnot)
  have ht₁ : χ = HeckeCharacter.normPow K (Complex.I * (t₁ : ℂ)) :=
    not_ne_iff.mp (Classical.choose_spec (not_forall.mp hnot))
  have ht_eq : -t₁ = t₀ := by
    apply normPow_neg_I_mul_injective (K := K)
    change HeckeCharacter.normPow K (-(Complex.I * ((-t₁ : ℝ) : ℂ))) =
      HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))
    rw [← ht₀, ht₁]
    congr 1; push_cast; ring
  rw [ht_eq]

/-- For `χ = HeckeCharacter.normPow K (-(I * t₀))`, `unitaryHeckeLFunction hχ` agrees with
`dedekindZeta K (s - I * t₀)` and with `LSeries (normCoeff K (unitaryHeckeWeight χ hχ)...)` on
`{s | 1 < s.re}`. -/
theorem eqOn_unitaryHeckeLFunction_LSeries_of_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    Set.EqOn (unitaryHeckeLFunction hχ)
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := by
  intro s hs
  rw [unitaryHeckeLFunction_eq_dedekindZeta_shift hχ ht₀ s]
  have hs' : 1 < (s - Complex.I * (t₀ : ℂ)).re := by simpa using hs
  rw [(exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.2 _ hs', sub_add_cancel]
  subst ht₀
  exact (LSeries_unitaryHeckeWeight_normPow_neg_I_mul t₀ s).symm

/-- For `χ = HeckeCharacter.normPow K (-(I * t₀))`, `unitaryHeckeLFunction hχ` is differentiable
on `{s | 1 - 1/[K:ℚ] < s.re} \ {1 + I * t₀}` and nonvanishing on `{s | 1 ≤ s.re} \ {1 + I * t₀}`. -/
theorem differentiableOn_and_ne_zero_unitaryHeckeLFunction_of_normPow {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    DifferentiableOn ℂ (unitaryHeckeLFunction hχ)
        ({s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} \ {1 + Complex.I * (t₀ : ℂ)}) ∧
      ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 + Complex.I * (t₀ : ℂ) → unitaryHeckeLFunction hχ s ≠ 0 := by
  set G := (exists_differentiableOn_eq_dedekindZeta_sub K).choose
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    (exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.1
  have hG_eq : ∀ z : ℂ, 1 < z.re →
      G z = dedekindZeta K z - (dedekindZeta_residue K : ℂ) / (z - 1) :=
    (exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.2
  have hfun : unitaryHeckeLFunction hχ = fun s ↦ G (s - Complex.I * (t₀ : ℂ)) +
      (dedekindZeta_residue K : ℂ) / (s - Complex.I * (t₀ : ℂ) - 1) :=
    funext (unitaryHeckeLFunction_eq_dedekindZeta_shift hχ ht₀)
  rw [hfun]
  constructor
  · refine (hG_diff.comp (differentiable_id.sub_const _).differentiableOn ?_).add ?_
    · intro s hs; simpa using hs.1
    · refine differentiableOn_const _ |>.div
        ((differentiableOn_id.sub_const _).sub_const _) fun s hs h0 ↦ hs.2 ?_
      rw [Set.mem_singleton_iff]
      linear_combination h0
  · intro s hs hne
    dsimp only
    set z : ℂ := s - Complex.I * (t₀ : ℂ)
    have hz_re : 1 ≤ z.re := by simpa [z] using hs
    have hz_ne1 : z ≠ 1 := fun h ↦ hne (by linear_combination h)
    rcases hz_re.lt_or_eq with hz_gt | hz_eq
    · rw [hG_eq z hz_gt, sub_add_cancel]
      exact dedekindZeta_ne_zero_of_one_lt_re hz_gt
    · have hU : IsOpen {w : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hz_mem : z ∈ {w : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < w.re} :=
        setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hz_re
      have hdiff_at : DifferentiableAt ℂ
          (fun w ↦ G w + (dedekindZeta_residue K : ℂ) / (w - 1)) z :=
        (hG_diff.differentiableAt (hU.mem_nhds hz_mem)).add
          ((differentiableAt_const _).div (differentiableAt_id.sub_const 1)
            (sub_ne_zero.mpr hz_ne1))
      exact ne_zero_of_eqOn_dedekindZeta (K := K)
        (f := fun w ↦ G w + (dedekindZeta_residue K : ℂ) / (w - 1))
        hz_eq.symm hz_ne1 hdiff_at
        (fun w (hw : 1 < w.re) ↦ by dsimp only; rw [hG_eq w hw, sub_add_cancel])

section DedekindLogDeriv

variable (K)

/-- **Holomorphic continuation of `-ζ_K'/ζ_K - 1/(s - 1)`** to an open neighborhood of
`{s | 1 ≤ s.re}`. -/
theorem exists_isOpen_differentiableOn_neg_logDeriv_dedekindZeta_sub :
    ∃ (Ω : Set ℂ) (R : ℂ → ℂ), IsOpen Ω ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω ∧
      DifferentiableOn ℂ R Ω ∧
      ∀ s : ℂ, 1 < s.re → R s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  set U := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hcoverU : {s : ℂ | 1 ≤ s.re} ⊆ U :=
    setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K
  set ρ : ℂ := (dedekindZeta_residue K : ℂ)
  set H : ℂ → ℂ := fun s ↦ (s - 1) * G s + ρ
  have hH : DifferentiableOn ℂ H U := ((differentiableOn_id.sub_const 1).mul hG).add_const ρ
  have hsub {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hHζ {s : ℂ} (hs : 1 < s.re) : H s = (s - 1) * dedekindZeta K s := by
    simp only [H, hGζ s hs]; field_simp [hsub hs]; ring
  have hH0 {s : ℂ} (hs : 1 ≤ s.re) : H s ≠ 0 := by
    rcases hs.lt_or_eq with hs | hs
    · rw [hHζ hs]; exact mul_ne_zero (hsub hs) (dedekindZeta_ne_zero_of_one_lt_re hs)
    rcases eq_or_ne s 1 with rfl | hs1
    · simpa [H, ρ] using dedekindZeta_residue_ne_zero K
    have hne := ne_zero_of_eqOn_dedekindZeta (K := K) (f := fun z ↦ H z / (z - 1)) hs.symm hs1
      ((hH.differentiableAt (hU.mem_nhds (hcoverU hs.le))).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1))
      fun z (hz : 1 < z.re) ↦ by simp only [hHζ hz, mul_div_cancel_left₀ _ (hsub hz)]
    exact fun h ↦ hne (by simp [h])
  set Ω : Set ℂ := U ∩ {s : ℂ | H s ≠ 0}
  have hΩ_open : IsOpen Ω :=
    hH.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hcover : {s : ℂ | 1 ≤ s.re} ⊆ Ω := fun s hs ↦ ⟨hcoverU hs, hH0 hs⟩
  refine ⟨Ω, fun s ↦ -deriv H s / H s, hΩ_open, hcover, ?_, fun s hs ↦ ?_⟩
  · exact (((hH.deriv hU).mono inter_subset_left).neg).div (hH.mono inter_subset_left)
      (fun _ h ↦ h.2)
  · dsimp only
    have hL : logDeriv (dedekindZeta K) s = logDeriv (H / fun z ↦ z - 1) s :=
      (logDeriv_congr_nhds <| eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun z (hz : 1 < z.re) ↦ by
          simp only [Pi.div_apply, hHζ hz, mul_div_cancel_left₀ _ (hsub hz)]).eq_of_nhds
    have hdiv := logDeriv_div (g := fun z ↦ z - 1) s (hH0 hs.le) (hsub hs)
      (hH.differentiableAt (hU.mem_nhds (hcoverU hs.le))) (differentiableAt_id.sub_const 1)
    rw [← hL, logDeriv_apply (· - 1), deriv_sub_const, deriv_id''] at hdiv
    rw [neg_div, neg_div, ← logDeriv_apply, ← logDeriv_apply]
    linear_combination hdiv

end DedekindLogDeriv

/-- **Holomorphic continuation of `-L_f'/L_f`** to an open neighborhood of `{s | 1 ≤ s.re}` when
`χ` is nontrivial on `C_K¹`. -/
theorem exists_isOpen_differentiableOn_neg_logDeriv_unitaryHeckeLFunction
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω ∧
      DifferentiableOn ℂ
        (fun s ↦ -deriv (unitaryHeckeLFunction hχ) s / unitaryHeckeLFunction hχ s) Ω := by
  set U := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han := analyticOnNhd_unitaryHeckeLFunction_of_nontrivial hχ hnt
  have hdiffU : DifferentiableOn ℂ (unitaryHeckeLFunction hχ) U := han.differentiableOn
  set Ω := U ∩ {s : ℂ | unitaryHeckeLFunction hχ s ≠ 0}
  refine ⟨Ω, hdiffU.continuousOn.isOpen_inter_preimage hU isOpen_ne,
    fun s (hs : 1 ≤ s.re) ↦ ⟨zero_lt_one.trans_le hs,
      unitaryHeckeLFunction_ne_zero_of_nontrivial hχ hnt hs⟩,
    ?_⟩
  exact (((hdiffU.deriv hU).mono inter_subset_left).neg).div
    (hdiffU.mono inter_subset_left) (fun _ h ↦ h.2)

/-! ### 2. Laplace Transform & Uniform 1-Line Convergence of von Mangoldt Sums -/

/-- **Substitution `t = exp u` on `[1, exp T]`** for `A(t) = ∑_{1 ≤ k ≤ ⌊t⌋₊} a k`:
`∫ u in 0..T, (e^{-u} A(e^u)) * e^{-z u} du = ∫ t in 1..exp T, t^{-z - 2} A(t) dt`. -/
private lemma intervalIntegral_exp_neg_mul_sum_eq (a : ℕ → ℂ) (T : ℝ) (hT : 0 ≤ T) (z : ℂ) :
    ∫ u in (0 : ℝ)..T,
        (cexp (-(u : ℂ)) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k)) * cexp (-z * u) =
      ∫ t in (1 : ℝ)..Real.exp T,
        ((t : ℂ) ^ (-z - 2)) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) := by
  set N : ℕ := ⌊Real.exp T⌋₊
  have h1le : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using h1le)
  have hN_le : (N : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos T).le
  have hlt_succ : Real.exp T < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp T)
  have hstep_eq (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (c : ℂ) :
      ∫ s in Real.log u..Real.log v, (cexp (-(s : ℂ)) * c) * cexp (-z * (s : ℂ)) =
        ∫ t in u..v, ((t : ℂ) ^ (-z - 2)) * c := by
    have hv : 0 < v := hu.trans_le huv
    have hsub := intervalIntegral_ofReal_cpow_neg_sub_one hu hv (z + 1)
    have hlhs : ∫ s in Real.log u..Real.log v, (cexp (-(s : ℂ)) * c) * cexp (-z * (s : ℂ)) =
        c * ∫ s in Real.log u..Real.log v, cexp (-(z + 1) * (s : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [mul_comm (cexp (-(s : ℂ))) c, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hrhs : ∫ t in u..v, ((t : ℂ) ^ (-z - 2)) * c =
        c * ∫ t in u..v, (t : ℂ) ^ (-(z + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [mul_comm]; congr 2; ring
    rw [hlhs, hrhs, hsub]
  have hpiece_eq (u v : ℝ) (m : ℕ) (hu : (m : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (m : ℝ) + 1)
      (hm : 1 ≤ m) :
      ∫ s in Real.log u..Real.log v,
          (cexp (-(s : ℂ)) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k)) * cexp (-z * (s : ℂ)) =
        ∫ t in u..v, ((t : ℂ) ^ (-z - 2)) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) := by
    have hu0 : 0 < u := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < m)) hu
    have hlog_le : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
    have hL : ∫ s in Real.log u..Real.log v,
        (cexp (-(s : ℂ)) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k)) * cexp (-z * (s : ℂ)) =
        ∫ s in Real.log u..Real.log v,
          (cexp (-(s : ℂ)) * (∑ k ∈ Finset.Icc 1 m, a k)) * cexp (-z * (s : ℂ)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlog_le fun s hs ↦ ?_
      have hs1 : (m : ℝ) < Real.exp s := hu.trans_lt (by
        rw [← Real.exp_log hu0]; exact Real.exp_lt_exp.mpr hs.1)
      have hs2 : Real.exp s < (m : ℝ) + 1 :=
        ((by rw [← Real.exp_log (hu0.trans_le huv)]; exact Real.exp_lt_exp.mpr hs.2 :
          Real.exp s < v).trans_le hv)
      rw [Nat.floor_eq_iff (by linarith : 0 ≤ Real.exp s) |>.mpr ⟨hs1.le, hs2⟩]
    have hR : ∫ t in u..v, ((t : ℂ) ^ (-z - 2)) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) =
        ∫ t in u..v, ((t : ℂ) ^ (-z - 2)) * (∑ k ∈ Finset.Icc 1 m, a k) := by
      refine intervalIntegral.integral_congr_Ioo_of_le huv fun t ht ↦ ?_
      have ht1 : (m : ℝ) ≤ t := hu.trans ht.1.le
      have ht2 : t < (m : ℝ) + 1 := ht.2.trans_le hv
      rw [Nat.floor_eq_iff (by linarith : 0 ≤ t) |>.mpr ⟨ht1, ht2⟩]
    rw [hL, hR, hstep_eq u v hu0 huv]
  have hlogN_le : Real.log (N : ℝ) ≤ T := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hint_u (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun s : ℝ ↦
          (cexp (-(s : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k) * cexp (-z * (s : ℂ)))
        volume u v := by
    set K := ⌊Real.exp v⌋₊
    set B : ℝ := ∑ k ∈ Finset.Icc 1 K, ‖a k‖
    have hmeas : Measurable fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k :=
      (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
        Real.measurable_exp.nat_floor
    have hint_on : IntegrableOn (fun s : ℝ ↦
          (cexp (-(s : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k) * cexp (-z * (s : ℂ)))
        (Set.Icc u v) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ ‖cexp (-(s : ℂ))‖ * ‖cexp (-z * (s : ℂ))‖ * B)
          (Set.Icc u v) := by fun_prop
      refine hcont.integrableOn_Icc.mono' ?_ ?_
      · have hm1 : Measurable fun s : ℝ ↦ cexp (-(s : ℂ)) :=
          (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).measurable
        have hm2 : Measurable fun s : ℝ ↦ cexp (-z * (s : ℂ)) :=
          (by fun_prop : Continuous fun s : ℝ ↦ cexp (-z * (s : ℂ))).measurable
        exact ((hm1.mul hmeas).mul hm2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, norm_mul]
        have hfl : ⌊Real.exp s⌋₊ ≤ K := Nat.floor_le_floor (Real.exp_le_exp.mpr hs.2)
        have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k‖ ≤ B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right hfl) (fun _ _ _ ↦ norm_nonneg _))
        calc ‖cexp (-(s : ℂ))‖ * ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k‖ * ‖cexp (-z * (s : ℂ))‖
            ≤ ‖cexp (-(s : ℂ))‖ * B * ‖cexp (-z * (s : ℂ))‖ := by gcongr
          _ = ‖cexp (-(s : ℂ))‖ * ‖cexp (-z * (s : ℂ))‖ * B := by ring
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr hint_on
  have hint_t (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) ^ (-z - 2)) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k)
        volume u v := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-z - 2)) (Set.Icc u v) := fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (-z - 2)
        (Or.inr (by linarith [hu, ht.1]))).continuousWithinAt
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (integrableOn_mul_sum_Icc a (by linarith) hcont.integrableOn_Icc)
  have hnat_eq (m : ℕ) (hm : 1 ≤ m) :
      ∫ s in (0 : ℝ)..Real.log (m : ℝ),
          (cexp (-(s : ℂ)) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp s⌋₊, a k)) * cexp (-z * (s : ℂ)) =
        ∫ t in (1 : ℝ)..(m : ℝ),
          ((t : ℂ) ^ (-z - 2)) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      have hm1 : 1 ≤ m := by omega
      have hlog_m : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast Nat.le_succ m)
      have hL := intervalIntegral.integral_add_adjacent_intervals
        (hint_u 0 (Real.log (m : ℝ)) le_rfl hlog_m)
        (hint_u (Real.log (m : ℝ)) (Real.log ((m + 1 : ℕ) : ℝ)) hlog_m hlog_le)
      have hR := intervalIntegral.integral_add_adjacent_intervals
        (hint_t 1 (m : ℝ) le_rfl (by exact_mod_cast hm1))
        (hint_t (m : ℝ) ((m + 1 : ℕ) : ℝ) (by exact_mod_cast hm1) (by exact_mod_cast Nat.le_succ m))
      rw [← hL, ← hR, ih hm1]
      congr 1
      have hpc := hpiece_eq (m : ℝ) ((m + 1 : ℕ) : ℝ) m le_rfl (by exact_mod_cast Nat.le_succ m)
        (by push_cast; rfl) hm1
      exact hpc
  have hL := intervalIntegral.integral_add_adjacent_intervals
    (hint_u 0 (Real.log (N : ℝ)) le_rfl hlogN_nn)
    (hint_u (Real.log (N : ℝ)) T hlogN_nn hlogN_le)
  have hR := intervalIntegral.integral_add_adjacent_intervals
    (hint_t 1 (N : ℝ) le_rfl (by exact_mod_cast hN1))
    (hint_t (N : ℝ) (Real.exp T) (by exact_mod_cast hN1) hN_le)
  rw [← hL, ← hR, hnat_eq N hN1]
  congr 1
  have htail := hpiece_eq (N : ℝ) (Real.exp T) N le_rfl hN_le hlt_succ.le hN1
  rwa [Real.log_exp] at htail

/-- **Laplace transform of `u ↦ e^{-u} A(e^u)` on `Re z > 0`**:
if `A(t) = ∑_{1 ≤ k ≤ ⌊t⌋₊} a k = O(t)` and `LSeries a (z + 1)` converges, then
`∫_{u ≥ 0} (e^{-u} A(e^u)) e^{-z u} du = (z + 1)⁻¹ * LSeries a (z + 1)`. -/
private lemma laplace_exp_neg_mul_sum_Icc {a : ℕ → ℂ} {M : ℝ}
    (hbound : ∀ u ∈ Ici (0 : ℝ), ‖cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ ≤ M)
    {z : ℂ} (hz : 0 < z.re)
    (hsum : LSeriesSummable a (z + 1)) :
    ∫ u in Ici (0 : ℝ),
        (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) * cexp (-z * u) =
      (z + 1)⁻¹ * LSeries a (z + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 le_rfl)
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h1 := hbound (Real.log n) hlog_nonneg
    rw [Real.exp_log hn_pos, Nat.floor_natCast, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re, Real.exp_neg, Real.exp_log hn_pos] at h1
    rw [Real.rpow_one, Real.norm_of_nonneg hn_pos.le]
    rwa [inv_mul_le_iff₀ hn_pos, mul_comm (n : ℝ) M] at h1
  have hL := LSeries_eq_mul_integral a zero_le_one (s := z + 1) (by simpa using hz) hsum hO
  have hz1_ne : z + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hL' : (z + 1)⁻¹ * LSeries a (z + 1) =
      ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-z - 2)) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k := by
    rw [hL, inv_mul_cancel_left₀ hz1_ne]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_comm]
    congr 2; ring
  have hmeas_sum : Measurable fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k :=
    (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
      Real.measurable_exp.nat_floor
  have hf_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k)
      (volume.restrict (Ici (0 : ℝ))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).measurable.mul
      hmeas_sum).aestronglyMeasurable
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) * cexp (-z * u))
      (Ici (0 : ℝ)) :=
    integrableOn_mul_cexp_neg_mul hf_meas hbound hz
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ (-z - 2)) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k)
      (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ M * t ^ (-(z.re + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M
    have hmeas_t : AEStronglyMeasurable
        (fun t : ℝ ↦ ((t : ℂ) ^ (-z - 2)) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k)
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine AEStronglyMeasurable.mul ?_
        ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
          measurable_id.nat_floor).aestronglyMeasurable
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const t (-z - 2)
        (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
    refine hdom.mono' hmeas_t ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-z - 2).re = -z.re - 2 := by simp
    rw [hre]
    have hA_le : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k‖ ≤ M * t := by
      have h1 := hbound (Real.log t) (Real.log_nonneg ht.le)
      rw [Real.exp_log ht0, norm_mul, Complex.norm_exp,
        Complex.neg_re, Complex.ofReal_re, Real.exp_neg, Real.exp_log ht0,
        inv_mul_le_iff₀ ht0, mul_comm t M] at h1
      exact h1
    calc t ^ (-z.re - 2) * ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k‖
        ≤ t ^ (-z.re - 2) * (M * t) :=
          mul_le_mul_of_nonneg_left hA_le (Real.rpow_nonneg ht0.le _)
      _ = M * (t ^ (-z.re - 2) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = M * t ^ (-(z.re + 1)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  rw [hL', integral_Ici_eq_integral_Ioi]
  have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint_u) tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_t Real.tendsto_exp_atTop
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (intervalIntegral_exp_neg_mul_sum_eq a T hT z).symm

/-- **Integration by parts on `[1, x]`** relating `∑_{1 ≤ n ≤ ⌊x⌋₊} a n / n^{1 + it}` to the
truncated Laplace integral `∫_0^{log x} (e^{-u} A(e^u)) e^{-i t u} du`. -/
private lemma sum_Icc_div_cpow_one_add_mul_I_eq (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k / (k : ℂ) ^ (1 + Complex.I * (t : ℂ))) =
      ((x : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) +
        (1 + Complex.I * (t : ℂ)) *
          ∫ u in (0 : ℝ)..Real.log x,
            (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
              cexp (-(Complex.I * (t : ℂ)) * (u : ℂ)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set s : ℂ := 1 + Complex.I * (t : ℂ)
  have hs_ne : s ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [s] at hre
  have habel := sum_mul_eq_sub_sub_integral_mul a zero_le_one hx
    (f := fun y : ℝ ↦ (y : ℂ) ^ (-s))
    (fun y hy ↦ (hasDerivAt_ofReal_cpow_const (by linarith [hy.1])
      (neg_ne_zero.mpr hs_ne)).differentiableAt)
    (by
      refine (ContinuousOn.integrableOn_Icc fun y hy ↦ ?_).congr_fun
        (fun y hy ↦ (Complex.deriv_ofReal_cpow_const (-s) (by linarith [hy.1])).symm)
        measurableSet_Icc
      exact continuousWithinAt_const.mul
        (Complex.continuousAt_ofReal_cpow_const y (-s - 1)
          (Or.inr (by linarith [hy.1]))).continuousWithinAt)
  have hIoc : ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, ((k : ℝ) : ℂ) ^ (-s) * a k =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k / (k : ℂ) ^ s) - a 1 := by
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hset : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Complex.one_cpow, div_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm]
    push_cast; rfl
  have hsum_zero (y : ℝ) (hy : 1 ≤ y) :
      ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, a k = a 0 + ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k := by
    have hset : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have hsum_one : ∑ k ∈ Finset.Icc 0 1, a k = a 0 + a 1 := by
    rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hint_deriv : ∫ y in Set.Ioc (1 : ℝ) x,
      deriv (fun y : ℝ ↦ (y : ℂ) ^ (-s)) y * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, a k =
      -s * ∫ y in Set.Ioc (1 : ℝ) x,
        ((y : ℂ) ^ (-s - 1)) * (a 0 + ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [Complex.deriv_ofReal_cpow_const (-s) (by linarith [hy.1]),
      hsum_zero y hy.1.le, mul_assoc]
  have hcont_pow : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (-s - 1)) (Set.Icc 1 x) := fun y hy ↦
    (Complex.continuousAt_ofReal_cpow_const y (-s - 1)
      (Or.inr (by linarith [hy.1]))).continuousWithinAt
  have hint_a0 : ∫ y in Set.Ioc (1 : ℝ) x, ((y : ℂ) ^ (-s - 1)) * a 0 =
      ((x : ℂ) ^ (-s) - 1) / (-s) * a 0 := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hx]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ ((y : ℂ) ^ (-s)) / (-s))
      (f' := fun y : ℝ ↦ (y : ℂ) ^ (-s - 1))
      (a := (1 : ℝ)) (b := x)
      (fun y hy ↦ by
        rw [Set.uIcc_of_le hx] at hy
        have hd := (hasDerivAt_ofReal_cpow_const (x := y) (by linarith [hy.1])
          (neg_ne_zero.mpr hs_ne)).div_const (-s)
        rwa [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hs_ne)] at hd)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont_pow.integrableOn_Icc)
    rw [hftc, Complex.ofReal_one, Complex.one_cpow, sub_div]
  have hint_split : ∫ y in Set.Ioc (1 : ℝ) x,
      ((y : ℂ) ^ (-s - 1)) * (a 0 + ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k) =
      (∫ y in Set.Ioc (1 : ℝ) x, ((y : ℂ) ^ (-s - 1)) * a 0) +
        ∫ y in Set.Ioc (1 : ℝ) x, ((y : ℂ) ^ (-s - 1)) * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k := by
    have h1 : IntegrableOn (fun y : ℝ ↦ ((y : ℂ) ^ (-s - 1)) * a 0) (Set.Ioc 1 x) :=
      (hcont_pow.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const _
    have h2 : IntegrableOn (fun y : ℝ ↦ ((y : ℂ) ^ (-s - 1)) * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k)
        (Set.Ioc 1 x) :=
      (integrableOn_mul_sum_Icc a zero_le_one hcont_pow.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    simpa [mul_add] using integral_add h1 h2
  have hsub_u := intervalIntegral_exp_neg_mul_sum_eq a (Real.log x) (Real.log_nonneg hx)
    (Complex.I * (t : ℂ))
  rw [Real.exp_log hx0, intervalIntegral.integral_of_le hx] at hsub_u
  have hexp_eq : -(Complex.I * (t : ℂ)) - 2 = -s - 1 := by dsimp only [s]; ring
  rw [hexp_eq] at hsub_u
  rw [Nat.floor_one, hIoc, hsum_zero x hx, hsum_one, Complex.ofReal_one, Complex.one_cpow,
    hint_deriv, hint_split, hint_a0, ← hsub_u] at habel
  have hcancel : -s * (((x : ℂ) ^ (-s) - 1) / (-s) * a 0) = ((x : ℂ) ^ (-s) - 1) * a 0 := by
    rw [← mul_assoc, mul_div_cancel₀ _ (neg_ne_zero.mpr hs_ne)]
  rw [mul_add (-s), hcancel] at habel
  linear_combination habel

/-- **Uniform 1-line convergence of the von Mangoldt partial sums for unitary Hecke characters
nontrivial on `C_K¹`** (Theorem B.7.1.2 (2)):
for every compact `S ⊆ ℝ`,
`∑_{N(A) ≤ x} χ(A) Λ_K(A) / N(A)^{1 + it} → -L_f'(1 + it, χ) / L_f(1 + it, χ)`
as `x → ∞`, **uniformly for `t ∈ S`**. -/
theorem tendstoUniformlyOn_vonMangoldt_one_add_mul_I_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        idealSummatory K
          (fun I ↦ (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x)
      (fun t : ℝ ↦
        -deriv (unitaryHeckeLFunction hχ) (1 + Complex.I * (t : ℂ)) /
          unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      atTop S := by
  set w := unitaryHeckeWeight χ hχ
  set a : ℕ → ℂ := ⇑(normCoeff K w.toIdealArithmeticFunction.vonMangoldtTransform)
  set L : ℂ → ℂ := unitaryHeckeLFunction hχ
  have hlo := isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight hχ hnt
  have hA_eq (y : ℝ) :
      ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k =
        idealSummatory K w.toIdealArithmeticFunction.vonMangoldtTransform y :=
    (idealSummatory_eq_sum_Icc_normCoeff K _ y).symm
  have hlim_zero : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖idealSummatory K
        w.toIdealArithmeticFunction.vonMangoldtTransform x‖ / x) atTop (𝓝 0) :=
      ((Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0; linarith)).mp
        (Asymptotics.isLittleO_norm_left.mpr hlo))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hnorm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hA_eq x, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le,
      inv_mul_eq_div]
  let f : ℝ → ℂ := fun u ↦ cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k
  have hf_tendsto0 : Tendsto f atTop (𝓝 0) := by
    have h1 := hlim_zero.comp Real.tendsto_exp_atTop
    refine h1.congr fun u ↦ ?_
    simp only [Function.comp_apply, f, Complex.ofReal_exp, Complex.exp_neg]
  have hf_bdd : ∃ M : ℝ, ∀ u ∈ Ici (0 : ℝ), ‖f u‖ ≤ M := by
    obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp hf_tendsto0 1 one_pos
    set N₀ : ℕ := ⌊Real.exp (max U 0)⌋₊
    set B₀ : ℝ := ∑ k ∈ Finset.Icc 1 N₀, ‖a k‖
    refine ⟨max 1 B₀, fun u hu ↦ ?_⟩
    rcases le_or_gt (max U 0) u with hge | hlt
    · have h1 := hU u ((le_max_left U 0).trans hge)
      rw [dist_zero_right] at h1
      exact h1.le.trans (le_max_left _ _)
    · have hnorm_exp : ‖cexp (-(u : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, show (-(u : ℂ)).re = -u by simp, Real.exp_le_one_iff]
        linarith [Set.mem_Ici.mp hu]
      have hfloor_le : ⌊Real.exp u⌋₊ ≤ N₀ :=
        Nat.floor_le_floor (Real.exp_le_exp.mpr hlt.le)
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ ≤ B₀ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hfloor_le) (fun _ _ _ ↦ norm_nonneg _))
      calc ‖f u‖ = ‖cexp (-(u : ℂ))‖ * ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ := norm_mul _ _
        _ ≤ 1 * B₀ := mul_le_mul hnorm_exp hsum_le (norm_nonneg _) zero_le_one
        _ = B₀ := one_mul _
        _ ≤ max 1 B₀ := le_max_right _ _
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨Ω₀, hΩ₀_open, hΩ₀_cov, hlog_diff⟩ :=
    exists_isOpen_differentiableOn_neg_logDeriv_unitaryHeckeLFunction hχ hnt
  let G : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ * (-deriv L (z + 1) / L (z + 1))
  let Ω : Set ℂ := (fun z : ℂ ↦ z + 1) ⁻¹' Ω₀ ∩ {z : ℂ | -1 < z.re}
  have hΩ_open : IsOpen Ω :=
    (hΩ₀_open.preimage (continuous_id.add continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hΩ_cov : {z : ℂ | 0 ≤ z.re} ⊆ Ω := fun z (hz : 0 ≤ z.re) ↦
    ⟨hΩ₀_cov (by simpa using hz), by change -1 < z.re; linarith⟩
  have hG_diff : DifferentiableOn ℂ G Ω := by
    refine ((differentiableOn_id.add_const 1).inv fun z hz ↦ ?_).mul ?_
    · intro h0
      have hre := congrArg Complex.re h0
      have hz2 : -1 < z.re := hz.2
      simp at hre
      linarith
    · exact hlog_diff.comp (differentiable_id.add_const 1).differentiableOn fun _ h ↦ h.1
  have hLap : ∀ z : ℂ, 0 < z.re → G z = ∫ u in Ici (0 : ℝ), f u * cexp (-z * u) := by
    intro z hz
    have hz1 : 1 < (z + 1).re := by simpa using hz
    have habs : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < (z + 1).re :=
      idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
        simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I) hz1
    have hsum_id := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
    have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform
      w.1 habs
    have hf_eq := eqOn_unitaryHeckeLFunction_LSeries_of_nontrivial hχ hnt
    have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (z + 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1
    have hderiv_eq : deriv L (z + 1) =
        deriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) (z + 1) :=
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hopen] with s hs
        dsimp only [L]
        rw [hf_eq hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val])
    have hval_eq : L (z + 1) = LSeries (normCoeff K w.1.toIdealArithmeticFunction) (z + 1) := by
      dsimp only [L]
      rw [hf_eq hz1, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    have hhasSum_id : HasSum (idealTerm K w.toIdealArithmeticFunction.vonMangoldtTransform (z + 1))
        (-deriv L (z + 1) / L (z + 1)) := by
      rw [hderiv_eq, hval_eq, neg_div, ← logDeriv_apply, hlog, neg_neg,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact hsum_id.hasSum
    have hLhasSum : LSeriesHasSum a (z + 1) (-deriv L (z + 1) / L (z + 1)) :=
      regroupByNorm K hhasSum_id
    rw [laplace_exp_neg_mul_sum_Icc hM hz hLhasSum.LSeriesSummable, hLhasSum.LSeries_eq]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).measurable.mul
      ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
        Real.measurable_exp.nat_floor)).aestronglyMeasurable
  have hnewman :=
    tendstoUniformlyOn_newmanLaplace_integral hf_meas hM hΩ_open hΩ_cov hG_diff hLap hS
  have hnewman_log : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u)))
      (fun t : ℝ ↦ G (Complex.I * t)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
    intro ε hε
    exact Real.tendsto_log_atTop.eventually (hnewman ε hε)
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ C := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨0, le_rfl, fun t ht ↦ (by rw [hSe] at ht; exact ht.elim)⟩
    · have hcont : ContinuousOn (fun t : ℝ ↦ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖) S :=
        (continuous_norm.comp (continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn
      obtain ⟨t₁, -, ht₁⟩ := hS.exists_isMaxOn hSne hcont
      exact ⟨‖(1 : ℂ) + Complex.I * (t₁ : ℂ)‖, norm_nonneg _, fun t ht ↦ ht₁ ht⟩
  have hmul : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ((1 : ℂ) + Complex.I * (t : ℂ)) *
        ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u)))
      (fun t : ℝ ↦ -deriv L (1 + Complex.I * (t : ℂ)) / L (1 + Complex.I * (t : ℂ))) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hnewman_log ⊢
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    filter_upwards [hnewman_log (ε / (C + 1)) (div_pos hε hC1)] with x hx t ht
    have ht_ne : (Complex.I * (t : ℂ) + 1) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    have hGt : ((1 : ℂ) + Complex.I * (t : ℂ)) * G (Complex.I * (t : ℂ)) =
        -deriv L (1 + Complex.I * (t : ℂ)) / L (1 + Complex.I * (t : ℂ)) := by
      dsimp only [G]
      rw [add_comm (1 : ℂ) (Complex.I * (t : ℂ)), mul_inv_cancel_left₀ ht_ne,
        add_comm (Complex.I * (t : ℂ)) 1]
    rw [dist_eq_norm, ← hGt, ← mul_sub, norm_mul]
    have hdx := hx t ht
    rw [dist_eq_norm] at hdx
    calc ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ *
            ‖G (Complex.I * t) - ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u))‖
        ≤ C * (ε / (C + 1)) :=
          mul_le_mul (hC t ht) hdx.le (norm_nonneg _) hC0
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC1)
      _ = ε := mul_div_cancel₀ _ hC1.ne'
  have hbdry : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ((x : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) *
        ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k)
      (fun _ ↦ (0 : ℂ)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ x : ℝ in atTop,
        dist ((x : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) 0 < ε :=
      Metric.tendsto_nhds.mp hlim_zero ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx hlt t _
    rw [dist_zero_left, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show (-(1 + Complex.I * (t : ℂ))).re = -1 by simp, Real.rpow_neg_one]
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le] at hlt
    exact hlt
  have htot := hbdry.add hmul
  refine (htot.congr_right fun t _ ↦ by simp).congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx t _
  change ((x : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) +
      ((1 : ℂ) + Complex.I * (t : ℂ)) *
        ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) =
    idealSummatory K
      (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x
  have hsum_eq : idealSummatory K
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k / (k : ℂ) ^ (1 + Complex.I * (t : ℂ)) := by
    rw [idealSummatory_eq_sum_Icc_normCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, normCoeff_eq_sum_normFiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(mem_normFiber K).mp hI]
  rw [hsum_eq, sum_Icc_div_cpow_one_add_mul_I_eq a hx t]
  congr 2
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [f]
  congr 2; ring

/-- **Uniform 1-line convergence of the Dedekind von Mangoldt partial sums minus the polar
oscillation** (Theorem B.7.1.2 (1) for `ζ_K`, i.e., `t₀ = 0`):
for every compact `S ⊆ ℝ` with `0 ∉ S`,
`∑_{N(A) ≤ x} Λ_K(A) / N(A)^{1 + it} - (1 - x^{-it}) / (it)` converges uniformly on `S` to
`-ζ_K'(1 + it) / ζ_K(1 + it) - 1 / (it)` as `x → ∞` (where `-ζ_K'/ζ_K - 1/(s - 1)` is the
holomorphic extension from `exists_isOpen_differentiableOn_neg_logDeriv_dedekindZeta_sub`). -/
theorem tendstoUniformlyOn_vonMangoldt_dedekindZeta_one_add_mul_I
    {R : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hcov : {s : ℂ | 1 ≤ s.re} ⊆ Ω)
    (hR_diff : DifferentiableOn ℂ R Ω)
    (hR_eq : ∀ s : ℂ, 1 < s.re →
      R s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1))
    {S : Set ℝ} (hS : IsCompact S) (h0 : (0 : ℝ) ∉ S) :
    TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        idealSummatory K
          (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x -
        (1 - (x : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ R (1 + Complex.I * (t : ℂ)))
      atTop S := by
  set a : ℕ → ℂ := ⇑(normCoeff K IdealArithmeticFunction.vonMangoldt)
  have hpsi_eq (y : ℝ) :
      ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, a k = (primePsi K Set.univ y : ℂ) := by
    rw [← idealSummatory_eq_sum_Icc_normCoeff, primePsi_eq_sum_range,
      idealSummatory_eq_sum_Icc_normCoeff, Nat.range_succ_eq_Icc_zero,
      ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
      primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow (K := K) Set.univ (n := 0)
        not_isPrimePow_zero, zero_add, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ normCoeff_vonMangoldt n
  have hpit : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - 1)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x⁻¹ * primePsi K Set.univ x - 1) atTop (𝓝 0) := by
      have h := (TauCeti.primeIdealTheorem K).1
      rw [Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')] at h
      have h2 := h.sub_const (1 : ℝ)
      rw [sub_self] at h2
      exact h2.congr fun x ↦ by
        change primePsi K Set.univ x / x - 1 = x⁻¹ * primePsi K Set.univ x - 1
        rw [div_eq_inv_mul]
    have h1c : Tendsto (fun x : ℝ ↦ ((x⁻¹ * primePsi K Set.univ x - 1 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h0
      exact h0
    refine h1c.congr fun x ↦ ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_one, hpsi_eq x]
  let f : ℝ → ℂ := fun u ↦ cexp (-(u : ℂ)) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) - 1
  have hf_tendsto0 : Tendsto f atTop (𝓝 0) := by
    have h1 := hpit.comp Real.tendsto_exp_atTop
    refine h1.congr fun u ↦ ?_
    simp only [Function.comp_apply, f, Complex.ofReal_exp, Complex.exp_neg]
  have hf_bdd : ∃ M : ℝ, ∀ u ∈ Ici (0 : ℝ), ‖f u‖ ≤ M := by
    obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp hf_tendsto0 1 one_pos
    set N₀ : ℕ := ⌊Real.exp (max U 0)⌋₊
    set B₀ : ℝ := (∑ k ∈ Finset.Icc 1 N₀, ‖a k‖) + 1
    refine ⟨max 1 B₀, fun u hu ↦ ?_⟩
    rcases le_or_gt (max U 0) u with hge | hlt
    · have h1 := hU u ((le_max_left U 0).trans hge)
      rw [dist_zero_right] at h1
      exact h1.le.trans (le_max_left _ _)
    · have hnorm_exp : ‖cexp (-(u : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, show (-(u : ℂ)).re = -u by simp, Real.exp_le_one_iff]
        linarith [Set.mem_Ici.mp hu]
      have hfloor_le : ⌊Real.exp u⌋₊ ≤ N₀ :=
        Nat.floor_le_floor (Real.exp_le_exp.mpr hlt.le)
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ ≤ ∑ k ∈ Finset.Icc 1 N₀, ‖a k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hfloor_le) (fun _ _ _ ↦ norm_nonneg _))
      calc ‖f u‖ ≤ ‖cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = ‖cexp (-(u : ℂ))‖ * ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ + 1 := by
            rw [norm_mul, norm_one]
        _ ≤ 1 * (∑ k ∈ Finset.Icc 1 N₀, ‖a k‖) + 1 := by
            linarith [mul_le_mul hnorm_exp hsum_le (norm_nonneg _) zero_le_one]
        _ = B₀ := by dsimp only [B₀]; ring
        _ ≤ max 1 B₀ := le_max_right _ _
  obtain ⟨M, hM⟩ := hf_bdd
  let G : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ * (R (z + 1) - 1)
  let Ω' : Set ℂ := (fun z : ℂ ↦ z + 1) ⁻¹' Ω ∩ {z : ℂ | -1 < z.re}
  have hΩ'_open : IsOpen Ω' :=
    (hΩ.preimage (continuous_id.add continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hΩ'_cov : {z : ℂ | 0 ≤ z.re} ⊆ Ω' := fun z (hz : 0 ≤ z.re) ↦
    ⟨hcov (by simpa using hz), by change -1 < z.re; linarith⟩
  have hG_diff : DifferentiableOn ℂ G Ω' := by
    refine ((differentiableOn_id.add_const 1).inv fun z hz ↦ ?_).mul ?_
    · intro h0
      have hre := congrArg Complex.re h0
      have hz2 : -1 < z.re := hz.2
      simp at hre
      linarith
    · exact (hR_diff.comp (differentiable_id.add_const 1).differentiableOn
        (fun _ (h : _ ∈ Ω') ↦ h.1)).sub_const 1
  have hLap : ∀ z : ℂ, 0 < z.re → G z = ∫ u in Ici (0 : ℝ), f u * cexp (-z * u) := by
    intro z hz
    have hz1 : 1 < (z + 1).re := by simpa using hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hz1_ne : z + 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have hM1 : ∀ u ∈ Ici (0 : ℝ), ‖cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ ≤
        M + 1 := fun u hu ↦ by
      have h1 := hM u hu
      have h2 : cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k = f u + 1 := by
        dsimp only [f]; ring
      rw [h2]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hLhasSum : LSeriesHasSum a (z + 1)
        (-deriv (dedekindZeta K) (z + 1) / dedekindZeta K (z + 1)) := by
      have h := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hz1
      rwa [show (fun n ↦ (primeVonMangoldtCoeff K Set.univ n : ℂ)) = a from
        funext fun n ↦ (normCoeff_vonMangoldt n).symm] at h
    have hI1 := laplace_exp_neg_mul_sum_Icc hM1 hz hLhasSum.LSeriesSummable
    rw [hLhasSum.LSeries_eq] at hI1
    have hI2 : ∫ u in Ici (0 : ℝ), (1 : ℂ) * cexp (-z * u) = z⁻¹ := by
      have hint : IntegrableOn (fun u : ℝ ↦ cexp (-z * u)) (Ici (0 : ℝ)) := by
        simpa using integrableOn_mul_cexp_neg_mul
          (aestronglyMeasurable_const (b := (1 : ℂ))) (fun _ _ ↦ by rw [norm_one]) hz
      rw [integral_Ici_eq_integral_Ioi]
      have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint) tendsto_id
      have hcalc (T : ℝ) : ∫ u in (0 : ℝ)..T, cexp (-z * u) = (1 - cexp (-z * T)) / z := by
        have hcontz : Continuous fun u : ℝ ↦ cexp (-z * u) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ -cexp (-z * u) / z)
          (f' := fun u : ℝ ↦ cexp (-z * u))
          (a := (0 : ℝ)) (b := T)
          (fun u _ ↦ by
            have hd1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
            have hd2 := (hd1.cexp.neg).div_const z
            have hsimp : -(cexp (-z * (u : ℂ)) * -z) / z = cexp (-z * (u : ℂ)) := by
              rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz_ne]
            rw [hsimp] at hd2
            exact hd2)
          (hcontz.intervalIntegrable _ _)
        rw [hftc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        ring
      have hlim2 : Tendsto (fun T : ℝ ↦ (1 - cexp (-z * T)) / z) atTop (𝓝 z⁻¹) := by
        have hexp0 : Tendsto (fun T : ℝ ↦ cexp (-z * (T : ℂ))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hre (T : ℝ) : ‖cexp (-z * (T : ℂ))‖ = Real.exp (-z.re * T) := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          simp_rw [hre]
          exact Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))
        have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub hexp0
        rw [sub_zero] at hsub
        simpa [one_div] using hsub.div_const z
      have hres := tendsto_nhds_unique hlim (hlim2.congr fun T ↦ (hcalc T).symm)
      simpa using hres
    have hf1_int : IntegrableOn (fun u : ℝ ↦
        (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) * cexp (-z * u)) (Ici (0 : ℝ)) :=
      integrableOn_mul_cexp_neg_mul
        ((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).measurable.mul
          ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
            Real.measurable_exp.nat_floor)).aestronglyMeasurable hM1 hz
    have hf2_int : IntegrableOn (fun u : ℝ ↦ (1 : ℂ) * cexp (-z * u)) (Ici (0 : ℝ)) :=
      integrableOn_mul_cexp_neg_mul aestronglyMeasurable_const (fun _ _ ↦ by rw [norm_one]) hz
    have hsplit : ∫ u in Ici (0 : ℝ), f u * cexp (-z * u) =
        (∫ u in Ici (0 : ℝ), (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
          cexp (-z * u)) -
        ∫ u in Ici (0 : ℝ), (1 : ℂ) * cexp (-z * u) := by
      rw [← integral_sub hf1_int hf2_int]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      dsimp only [f]; ring
    rw [hsplit, hI1, hI2]
    dsimp only [G]
    rw [hR_eq (z + 1) hz1, add_sub_cancel_right]
    field_simp [hz_ne, hz1_ne]
    ring
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    (((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).measurable.mul
      ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
        Real.measurable_exp.nat_floor)).sub
      measurable_const).aestronglyMeasurable
  have hnewman :=
    tendstoUniformlyOn_newmanLaplace_integral hf_meas hM hΩ'_open hΩ'_cov hG_diff hLap hS
  have hnewman_log : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u)))
      (fun t : ℝ ↦ G (Complex.I * t)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
    intro ε hε
    exact Real.tendsto_log_atTop.eventually (hnewman ε hε)
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ C := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨0, le_rfl, fun t ht ↦ (by rw [hSe] at ht; exact ht.elim)⟩
    · have hcont : ContinuousOn (fun t : ℝ ↦ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖) S :=
        (continuous_norm.comp (continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn
      obtain ⟨t₁, -, ht₁⟩ := hS.exists_isMaxOn hSne hcont
      exact ⟨‖(1 : ℂ) + Complex.I * (t₁ : ℂ)‖, norm_nonneg _, fun t ht ↦ ht₁ ht⟩
  have hmul : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ((1 : ℂ) + Complex.I * (t : ℂ)) *
        ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u)))
      (fun t : ℝ ↦ R (1 + Complex.I * (t : ℂ)) - 1) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hnewman_log ⊢
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    filter_upwards [hnewman_log (ε / (C + 1)) (div_pos hε hC1)] with x hx t ht
    have ht_ne : (Complex.I * (t : ℂ) + 1) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    have hGt : ((1 : ℂ) + Complex.I * (t : ℂ)) * G (Complex.I * (t : ℂ)) =
        R (1 + Complex.I * (t : ℂ)) - 1 := by
      dsimp only [G]
      rw [add_comm (1 : ℂ) (Complex.I * (t : ℂ)), mul_inv_cancel_left₀ ht_ne,
        add_comm (Complex.I * (t : ℂ)) 1]
    rw [dist_eq_norm, ← hGt, ← mul_sub, norm_mul]
    have hdx := hx t ht
    rw [dist_eq_norm] at hdx
    calc ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ *
            ‖G (Complex.I * t) - ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * t * u))‖
        ≤ C * (ε / (C + 1)) :=
          mul_le_mul (hC t ht) hdx.le (norm_nonneg _) hC0
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC1)
      _ = ε := mul_div_cancel₀ _ hC1.ne'
  have hbdry : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ ((x : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
        ((x : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - 1))
      (fun _ ↦ (0 : ℂ)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ x : ℝ in atTop,
        dist ((x : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - 1) 0 < ε :=
      Metric.tendsto_nhds.mp hpit ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx hlt t _
    rw [dist_zero_left, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show (-(Complex.I * (t : ℂ))).re = 0 by simp, Real.rpow_zero, one_mul]
    rwa [dist_zero_right] at hlt
  have hconst1 : TendstoUniformlyOn (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) atTop S :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa
  have htot := (hbdry.add hmul).add hconst1
  refine (htot.congr_right fun t _ ↦ by simp).congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx t ht
  change (((x : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
        ((x : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - 1) +
      ((1 : ℂ) + Complex.I * (t : ℂ)) *
        ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))) + 1 =
    idealSummatory K
      (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x -
      (1 - (x : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (Complex.I * (t : ℂ))
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ht_ne : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
  have hIt_ne : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_ne)
  have hsum_eq : idealSummatory K
        (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k / (k : ℂ) ^ (1 + Complex.I * (t : ℂ)) := by
    rw [idealSummatory_eq_sum_Icc_normCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, normCoeff_eq_sum_normFiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(mem_normFiber K).mp hI]
  have hint_one : ∫ u in (0 : ℝ)..Real.log x, (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) =
      (1 - (x : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (Complex.I * (t : ℂ)) := by
    have hcont1 : Continuous fun u : ℝ ↦ (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) / (Complex.I * (t : ℂ)))
      (f' := fun u : ℝ ↦ (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))))
      (a := (0 : ℝ)) (b := Real.log x)
      (fun u _ ↦ by
        have hd1 : HasDerivAt (fun y : ℝ ↦ -(Complex.I * (t : ℂ) * (y : ℂ)))
            (-(Complex.I * (t : ℂ))) u := by
          have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(Complex.I * (t : ℂ)))
          simpa [neg_mul] using this
        have hd2 := (hd1.cexp.neg).div_const (Complex.I * (t : ℂ))
        have hsimp : -(cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) * -(Complex.I * (t : ℂ))) /
            (Complex.I * (t : ℂ)) =
            (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) := by
          rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hIt_ne, one_mul]
        rw [hsimp] at hd2
        exact hd2)
      (hcont1.intervalIntegrable _ _)
    rw [hftc, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    have harg : (Real.log x : ℂ) * -(Complex.I * (t : ℂ)) =
        -(Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by ring
    rw [harg]
    ring
  have hint_split : ∫ u in (0 : ℝ)..Real.log x, f u * cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) =
      (∫ u in (0 : ℝ)..Real.log x,
        (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
          cexp (-(Complex.I * (t : ℂ)) * (u : ℂ))) -
      (1 - (x : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (Complex.I * (t : ℂ)) := by
    rw [← hint_one]
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
          cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))) volume 0 (Real.log x) := by
      have h_int : IntegrableOn
          (fun u : ℝ ↦ (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
            cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))) (Set.Icc 0 (Real.log x)) := by
        have hM1 : ∀ u ∈ Ici (0 : ℝ),
            ‖cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k‖ ≤ M + 1 := fun u hu ↦ by
          have h2 : cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k = f u + 1 := by
            dsimp only [f]; ring
          rw [h2]
          exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hM u hu])
        refine (integrableOn_const (C := M + 1) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
        · exact (((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).measurable.mul
            ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
              Real.measurable_exp.nat_floor)).mul
            (by fun_prop : Continuous fun u : ℝ ↦
              cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))).measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          rw [norm_mul, Complex.norm_exp,
            show (-(Complex.I * (t : ℂ) * (u : ℂ))).re = 0 by simp [Complex.mul_re],
            Real.exp_zero, mul_one]
          exact hM1 u hu.1
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (Real.log_nonneg hx)).mpr h_int
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))) volume 0 (Real.log x) :=
      (by fun_prop : Continuous fun u : ℝ ↦
        (1 : ℂ) * cexp (-(Complex.I * (t : ℂ) * (u : ℂ)))).intervalIntegrable _ _
    have hrearg : (∫ u in (0 : ℝ)..Real.log x,
        (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
          cexp (-(Complex.I * (t : ℂ)) * (u : ℂ))) =
        ∫ u in (0 : ℝ)..Real.log x,
          (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
            cexp (-(Complex.I * (t : ℂ) * (u : ℂ))) :=
      intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring
    rw [hrearg, ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f]; ring
  have hcpow_split : (x : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
      (x : ℂ) ^ (-(Complex.I * (t : ℂ))) * (x : ℂ)⁻¹ := by
    rw [neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
      Complex.cpow_neg_one, mul_comm]
  rw [hsum_eq, sum_Icc_div_cpow_one_add_mul_I_eq a hx t, hint_split, hcpow_split]
  set E : ℂ := (x : ℂ) ^ (-(Complex.I * (t : ℂ)))
  set S_A : ℂ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k
  set J : ℂ := ∫ u in (0 : ℝ)..Real.log x,
    (cexp (-(u : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a k) *
      cexp (-(Complex.I * (t : ℂ)) * (u : ℂ))
  have hcancel_It : (Complex.I * (t : ℂ)) * ((1 - E) / (Complex.I * (t : ℂ))) = 1 - E :=
    mul_div_cancel₀ _ hIt_ne
  linear_combination -hcancel_It

end TauCeti.LFunctions

