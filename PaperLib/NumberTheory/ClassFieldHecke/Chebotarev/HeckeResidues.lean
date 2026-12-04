/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeZeroDensity
public import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Von Mangoldt coefficients and residues of `-L'/L(s, ψ) * g(s)`

This module defines the twisted ideal von Mangoldt function `heckeVonMangoldt` and establishes the
meromorphicity and simple-pole residues of `-logDeriv (heckeL ψ) s * g s` at `s = 1`, `s = 0`, and
every nontrivial zero `ρ` of `entireHeckeL ψ` for any entire function `g`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 2. Von Mangoldt coefficients and residues of `-L'/L(s, ψ) * pairKernel(s)` -/

/-- The twisted ideal von Mangoldt coefficient `Λ_ψ(A)` of a primitive ray class character `ψ`. -/
def heckeVonMangoldt (ψ : PrimitiveRayClassCharacter K) (A : (Ideal (𝓞 K))⁰) : ℂ :=
  ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform A

theorem heckeVonMangoldt_def (ψ : PrimitiveRayClassCharacter K) (A : (Ideal (𝓞 K))⁰) :
    heckeVonMangoldt ψ A =
      ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform A := by rfl

/-- The residue coefficient `c₀(ψ)` of `-L'/L(s, ψ)` at `s = 0`. -/
def heckeZeroOrderAtZero (ψ : PrimitiveRayClassCharacter K) : ℂ :=
  (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
    ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) -
    (nrComplexPlaces K : ℂ)

theorem norm_heckeZeroOrderAtZero_le (ψ : PrimitiveRayClassCharacter K) :
    ‖heckeZeroOrderAtZero ψ‖ ≤ (Module.finrank ℚ K : ℝ) + 1 := by
  have hS_le : ψ.conductor.infinitePart.card ≤ nrRealPlaces K := by
    classical
    convert Finset.card_le_univ ψ.conductor.infinitePart
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hle : ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
      (nrComplexPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (by omega : nrRealPlaces K - ψ.conductor.infinitePart.card +
      nrComplexPlaces K ≤ Module.finrank ℚ K)
  have h1 : ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0‖ ≤ 1 := by split_ifs <;> simp
  unfold heckeZeroOrderAtZero
  calc ‖(@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
          ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) -
          (nrComplexPlaces K : ℂ)‖
      ≤ ‖(@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
          ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ)‖ +
          ‖(nrComplexPlaces K : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0‖ +
          ‖((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ)‖ +
          ‖(nrComplexPlaces K : ℂ)‖ := by gcongr; exact norm_sub_le _ _
    _ = ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0‖ +
          ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
          (nrComplexPlaces K : ℝ) := by simp
    _ ≤ (Module.finrank ℚ K : ℝ) + 1 := by linarith

/-- Helper: any `s : ℂ` with `-1 < s.re` and `s ≠ 0` avoids all non-positive integers `-n`. -/
private theorem ne_neg_nat_of_gt_neg_one {s : ℂ} (hre : -1 < s.re) (hs0 : s ≠ 0) (n : ℕ) :
    s ≠ -(n : ℂ) := fun hn ↦ by
  cases n with
  | zero => exact hs0 (by simpa using hn)
  | succ k =>
    have := congrArg Complex.re hn
    simp only [Complex.neg_re, Nat.cast_add, Nat.cast_one, Complex.add_re,
      Complex.natCast_re, Complex.one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Helper: away from `{0, 1}` and zeros of `entireHeckeL ψ` in `Re s > -1`,
`logDeriv (heckeL ψ)` is complex differentiable. -/
theorem differentiableAt_logDeriv_heckeL (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hre : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hξ : entireHeckeL ψ s ≠ 0) :
    DifferentiableAt ℂ (logDeriv (heckeL ψ)) s := by
  have hs_nat := ne_neg_nat_of_gt_neg_one hre hs0
  have hΓ_ne : heckeGammaFactor ψ s ≠ 0 := heckeGammaFactor_ne_zero_of_ne_neg_nat ψ hs_nat
  have hL_ne : heckeL ψ s ≠ 0 := by
    have hD_ne : (analyticConductor ψ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne'
    have hDpow_ne : (analyticConductor ψ : ℂ) ^ (-(s / 2)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hD_ne h.1
    rw [heckeL_def]
    by_cases h1 : ψ = 1
    · subst h1
      have hΛ_ne : completedHeckeL (1 : PrimitiveRayClassCharacter K) s ≠ 0 := fun h0 ↦ by
        rw [entireHeckeL_one_eq_mul_completedHeckeL hs0 hs1, h0, mul_zero] at hξ
        exact hξ rfl
      exact mul_ne_zero (mul_ne_zero hΛ_ne hDpow_ne) (inv_ne_zero hΓ_ne)
    · rw [← entireHeckeL_of_ne_one h1]
      exact mul_ne_zero (mul_ne_zero hξ hDpow_ne) (inv_ne_zero hΓ_ne)
  have hU_open : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) :=
    isOpen_ne.inter isOpen_ne
  have hL_diffOn : DifferentiableOn ℂ (heckeL ψ) ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := by
    intro z ⟨hz0, hz1⟩
    by_cases h1 : ψ = 1
    · subst h1; exact (differentiableAt_heckeL_one hz0 hz1).differentiableWithinAt
    · exact (differentiable_heckeL_of_ne_one h1 z).differentiableWithinAt
  have hL_an : AnalyticAt ℂ (heckeL ψ) s := (hL_diffOn.analyticOnNhd hU_open) s ⟨hs0, hs1⟩
  have hdiv : DifferentiableAt ℂ (fun z ↦ deriv (heckeL ψ) z / heckeL ψ z) s :=
    hL_an.deriv.differentiableAt.div hL_an.differentiableAt hL_ne
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ logDeriv_apply _ z)

/-- Helper: on `Re s > -1` away from `{0, 1}` and zeros of `entireHeckeL ψ`,
`-logDeriv (heckeL ψ) s` decomposes via `logDeriv (entireHeckeL ψ)`, poles at `0, 1`, `log D_ψ / 2`,
and `logDeriv (heckeGammaFactor ψ)`. -/
theorem neg_logDeriv_heckeL_eq_of_gt_neg_one (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hre : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hξ : entireHeckeL ψ s ≠ 0) :
    -logDeriv (heckeL ψ) s =
      -logDeriv (entireHeckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
        (Real.log (analyticConductor ψ) : ℂ) / 2 +
        logDeriv (heckeGammaFactor ψ) s := by
  have hs_nat := ne_neg_nat_of_gt_neg_one hre hs0
  have hrel := logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hξ hs_nat (Or.inr hs1)
  linear_combination hrel

/-- Helper: in a punctured neighborhood of any `s₀ : ℂ`, `entireHeckeL ψ` is nonzero. -/
private theorem eventually_entireHeckeL_ne_zero (ψ : PrimitiveRayClassCharacter K) (s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, entireHeckeL ψ s ≠ 0 := by
  have han : AnalyticAt ℂ (entireHeckeL ψ) s₀ := (differentiable_entireHeckeL ψ).analyticAt s₀
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have hanOn : AnalyticOnNhd ℂ (entireHeckeL ψ) univ :=
      fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
    have heq : EqOn (entireHeckeL ψ) 0 univ :=
      hanOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isConnected_univ.isPreconnected (mem_univ s₀) h0
    exact entireHeckeL_zero_ne_zero ψ (heq (mem_univ 0))
  · exact hne

/-- Helper: `logDeriv (heckeGammaFactor ψ)` is continuous at any `s₀` with `-1 < s₀.re` and
`s₀ ≠ 0`. -/
private theorem continuousAt_logDeriv_heckeGammaFactor (ψ : PrimitiveRayClassCharacter K) {s₀ : ℂ}
    (hre : -1 < s₀.re) (hs0 : s₀ ≠ 0) :
    ContinuousAt (logDeriv (heckeGammaFactor ψ)) s₀ := by
  have hs_nat := ne_neg_nat_of_gt_neg_one hre hs0
  have hΓ_ne : heckeGammaFactor ψ s₀ ≠ 0 := heckeGammaFactor_ne_zero_of_ne_neg_nat ψ hs_nat
  have hΓ_an : AnalyticAt ℂ (heckeGammaFactor ψ) s₀ := by
    have h := ((differentiable_inv_heckeGammaFactor ψ).analyticAt s₀).inv (inv_ne_zero hΓ_ne)
    rwa [show (fun z ↦ (heckeGammaFactor ψ z)⁻¹)⁻¹ = heckeGammaFactor ψ from
      funext fun z ↦ inv_inv _] at h
  have hd : DifferentiableAt ℂ (fun z ↦ deriv (heckeGammaFactor ψ) z / heckeGammaFactor ψ z) s₀ :=
    hΓ_an.deriv.differentiableAt.div hΓ_an.differentiableAt hΓ_ne
  exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ logDeriv_apply _ z)).continuousAt

/-- Helper: `s * logDeriv (heckeGammaFactor ψ) s → -((r₁ - #S_∞) + r₂)` as `s → 0` (`s ≠ 0`). -/
private theorem tendsto_mul_logDeriv_heckeGammaFactor_zero (ψ : PrimitiveRayClassCharacter K) :
    Tendsto (fun s : ℂ ↦ s * logDeriv (heckeGammaFactor ψ) s) (𝓝[≠] 0)
      (𝓝 (-(((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) +
        (nrComplexPlaces K : ℂ)))) := by
  have hopen : IsOpen ({z : ℂ | -(1 / 2 : ℝ) < z.re}) :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : {z : ℂ | -(1 / 2 : ℝ) < z.re} ∈ 𝓝 (0 : ℂ) := hopen.mem_nhds (by simp)
  have hdig1 : ContinuousAt (fun z : ℂ ↦ Complex.digamma (z / 2 + 1)) 0 := by
    have hev : (fun z : ℂ ↦ Complex.digamma (z / 2 + 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ logDeriv Gammaℂ (z / 2 + 1) + (Real.log (2 * Real.pi) : ℂ) := by
      filter_upwards [hmem] with z hz
      have hzn : ∀ n : ℕ, z / 2 + 1 ≠ -(n : ℂ) := fun n h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
          Complex.natCast_re] at this
        linarith [show -(1 / 2 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      rw [Complex.logDeriv_Gammaℂ hzn]; ring
    have hc : ContinuousAt (fun z : ℂ ↦ logDeriv Gammaℂ (z / 2 + 1) +
        (Real.log (2 * Real.pi) : ℂ)) 0 :=
      ((Complex.analyticAt_logDeriv_Gammaℂ
        (Complex.Gammaℂ_ne_zero_of_re_pos (by simp))).continuousAt.comp
        (continuousAt_id.div_const 2 |>.add continuousAt_const)).add continuousAt_const
    exact hc.congr hev.symm
  have hdig2 : ContinuousAt (fun z : ℂ ↦ Complex.digamma ((z + 1) / 2)) 0 := by
    have hev : (fun z : ℂ ↦ Complex.digamma ((z + 1) / 2)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ logDeriv Gammaℂ ((z + 1) / 2) + (Real.log (2 * Real.pi) : ℂ) := by
      filter_upwards [hmem] with z hz
      have hzn : ∀ n : ℕ, (z + 1) / 2 ≠ -(n : ℂ) := fun n h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.neg_re,
          Complex.natCast_re] at this
        linarith [show -(1 / 2 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      rw [Complex.logDeriv_Gammaℂ hzn]; ring
    have hc : ContinuousAt (fun z : ℂ ↦ logDeriv Gammaℂ ((z + 1) / 2) +
        (Real.log (2 * Real.pi) : ℂ)) 0 :=
      ((Complex.analyticAt_logDeriv_Gammaℂ
        (Complex.Gammaℂ_ne_zero_of_re_pos (by simp))).continuousAt.comp
        ((continuousAt_id.add continuousAt_const).div_const 2)).add continuousAt_const
    exact hc.congr hev.symm
  have hdig3 : ContinuousAt (fun z : ℂ ↦ Complex.digamma (z + 1)) 0 := by
    have hev : (fun z : ℂ ↦ Complex.digamma (z + 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ logDeriv Gammaℂ (z + 1) + (Real.log (2 * Real.pi) : ℂ) := by
      filter_upwards [hmem] with z hz
      have hzn : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := fun n h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
        linarith [show -(1 / 2 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      rw [Complex.logDeriv_Gammaℂ hzn]; ring
    have hc : ContinuousAt (fun z : ℂ ↦ logDeriv Gammaℂ (z + 1) +
        (Real.log (2 * Real.pi) : ℂ)) 0 :=
      ((Complex.analyticAt_logDeriv_Gammaℂ
        (Complex.Gammaℂ_ne_zero_of_re_pos (by simp))).continuousAt.comp
        (continuousAt_id.add continuousAt_const)).add continuousAt_const
    exact hc.congr hev.symm
  have hcont_reg : ContinuousAt (fun s : ℂ ↦
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) *
        (Complex.digamma (s / 2 + 1) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (ψ.conductor.infinitePart.card : ℂ) *
        (Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (nrComplexPlaces K : ℂ) *
        (Complex.digamma (s + 1) - (Real.log (2 * Real.pi) : ℂ))) 0 := by
    refine ((continuousAt_const.mul ((hdig1.div_const 2).sub continuousAt_const)).add
      (continuousAt_const.mul ((hdig2.div_const 2).sub continuousAt_const))).add
      (continuousAt_const.mul (hdig3.sub continuousAt_const))
  have htend0 : Tendsto (fun s : ℂ ↦
      s * (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) *
          (Complex.digamma (s / 2 + 1) / 2 - (Real.log Real.pi : ℂ) / 2) +
        (ψ.conductor.infinitePart.card : ℂ) *
          (Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
        (nrComplexPlaces K : ℂ) *
          (Complex.digamma (s + 1) - (Real.log (2 * Real.pi) : ℂ))) -
      (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) +
        (nrComplexPlaces K : ℂ))) (𝓝[≠] 0)
      (𝓝 (-(((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) +
        (nrComplexPlaces K : ℂ)))) := by
    have hid0 : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 0) (𝓝 0) :=
      (continuousAt_id (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have hr0 : Tendsto (fun s : ℂ ↦
        ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) *
            (Complex.digamma (s / 2 + 1) / 2 - (Real.log Real.pi : ℂ) / 2) +
          (ψ.conductor.infinitePart.card : ℂ) *
            (Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
          (nrComplexPlaces K : ℂ) *
            (Complex.digamma (s + 1) - (Real.log (2 * Real.pi) : ℂ))) (𝓝[≠] 0) _ :=
      hcont_reg.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := (hid0.mul hr0).sub (tendsto_const_nhds (x :=
      (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) + (nrComplexPlaces K : ℂ))))
    simpa using h1
  refine htend0.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_re hs0
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ k =>
      have := congrArg Complex.re hn
      simp only [Complex.neg_re, Nat.cast_add, Nat.cast_one, Complex.add_re,
        Complex.natCast_re, Complex.one_re] at this
      linarith [show -(1 / 2 : ℝ) < s.re from hs_re, Nat.cast_nonneg (α := ℝ) k]
  have hs2 : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ hs_nat (2 * n) (by push_cast; exact h)
  have hsh : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := fun n h ↦ hs2 n (by linear_combination 2 * h)
  have hs1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦
    hs_nat (2 * n + 1) (by push_cast; linear_combination h)
  rw [logDeriv_heckeGammaFactor ψ hs_nat, Complex.logDeriv_Gammaℝ hs2,
    Complex.logDeriv_Gammaℝ hs1, Complex.logDeriv_Gammaℂ hs_nat]
  have hr1 : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
    linear_combination -(Complex.digamma_apply_add_one (s / 2) hsh)
  have hr2 : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
    linear_combination -(Complex.digamma_apply_add_one s hs_nat)
  rw [hr1, hr2]
  have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hs_half : s * (s / 2)⁻¹ = 2 := by rw [inv_div, mul_div_cancel₀ _ hs0]
  linear_combination
    (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) / 2) * hs_half +
      (nrComplexPlaces K : ℂ) * hs_inv

/-- Meromorphicity and residue of `f(s) = -logDeriv (heckeL ψ) s * g s` at `s = 1`, `s = 0`,
and any nontrivial zero `ρ`, for any entire function `g`. -/
theorem meromorphicAt_and_residue_at_one (ψ : PrimitiveRayClassCharacter K)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    let f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
    MeromorphicAt f 1 ∧
      TauCeti.Contour.residue f 1 = @ite ℂ (ψ = 1) (Classical.propDecidable _) (g 1) 0 := by
  intro f
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem_nhds : {z : ℂ | -1 < z.re} ∩ {z : ℂ | z ≠ 0} ∈ 𝓝 (1 : ℂ) :=
    Filter.inter_mem (hopen.mem_nhds (by simp)) (isOpen_ne.mem_nhds one_ne_zero)
  have hdiff : ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ f s := by
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin,
      eventually_entireHeckeL_ne_zero ψ 1] with s ⟨hsre, hs0⟩ hs1 hξ
    exact (differentiableAt_logDeriv_heckeL ψ hsre hs0 hs1 hξ).neg.mul (hg s)
  have hξ_cont : ContinuousAt (logDeriv (entireHeckeL ψ)) 1 := by
    have han := (differentiable_entireHeckeL ψ).analyticAt 1
    have hd : DifferentiableAt ℂ (fun z ↦ deriv (entireHeckeL ψ) z / entireHeckeL ψ z) 1 :=
      han.deriv.differentiableAt.div han.differentiableAt (entireHeckeL_one_ne_zero ψ)
    exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ logDeriv_apply _ z)).continuousAt
  have hΓ_cont := continuousAt_logDeriv_heckeGammaFactor ψ (s₀ := 1) (by simp) one_ne_zero
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * f s) (𝓝[≠] 1)
      (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (g 1) 0)) := by
    have hsub0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa using ((continuous_sub_right (1 : ℂ)).continuousAt (x := (1 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hinv0 : ContinuousAt (fun s : ℂ ↦ s⁻¹) (1 : ℂ) :=
      continuousAt_id.inv₀ one_ne_zero
    have hreg : Tendsto (fun s : ℂ ↦
        (s - 1) * (-logDeriv (entireHeckeL ψ) s +
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) s⁻¹ 0) +
          (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s) * g s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (g s) 0)) (𝓝[≠] 1)
        (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (g 1) 0)) := by
      have hc1 : ContinuousAt (fun s : ℂ ↦
          -logDeriv (entireHeckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) s⁻¹ 0) +
            (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s) 1 := by
        refine ((hξ_cont.neg.add ?_).add continuousAt_const).add hΓ_cont
        split_ifs
        · exact hinv0
        · exact continuousAt_const
      have ht1 := (hsub0.mul (hc1.tendsto.mono_left nhdsWithin_le_nhds)).mul
        (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have ht2 : Tendsto (fun s : ℂ ↦ @ite ℂ (ψ = 1) (Classical.propDecidable _) (g s) 0)
          (𝓝[≠] 1) (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (g 1) 0)) := by
        split_ifs
        · exact hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · exact tendsto_const_nhds
      simpa using ht1.add ht2
    refine hreg.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin,
      eventually_entireHeckeL_ne_zero ψ 1] with s ⟨hsre, hs0⟩ hs1 hξ
    dsimp only [f]
    rw [neg_logDeriv_heckeL_eq_of_gt_neg_one ψ hsre hs0 hs1 hξ]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    split_ifs <;> field_simp [hs1'] <;> ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

theorem meromorphicAt_and_residue_at_zero (ψ : PrimitiveRayClassCharacter K)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    let f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
    MeromorphicAt f 0 ∧ TauCeti.Contour.residue f 0 = heckeZeroOrderAtZero ψ * g 0 := by
  intro f
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem_nhds : {z : ℂ | -1 < z.re} ∩ {z : ℂ | z ≠ 1} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (hopen.mem_nhds (by simp)) (isOpen_ne.mem_nhds zero_ne_one)
  have hdiff : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f s := by
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin,
      eventually_entireHeckeL_ne_zero ψ 0] with s ⟨hsre, hs1⟩ hs0 hξ
    exact (differentiableAt_logDeriv_heckeL ψ hsre hs0 hs1 hξ).neg.mul (hg s)
  have hξ_cont : ContinuousAt (logDeriv (entireHeckeL ψ)) 0 := by
    have han := (differentiable_entireHeckeL ψ).analyticAt 0
    have hd : DifferentiableAt ℂ (fun z ↦ deriv (entireHeckeL ψ) z / entireHeckeL ψ z) 0 :=
      han.deriv.differentiableAt.div han.differentiableAt (entireHeckeL_zero_ne_zero ψ)
    exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ logDeriv_apply _ z)).continuousAt
  have htend : Tendsto (fun s : ℂ ↦ (s - 0) * f s) (𝓝[≠] 0)
      (𝓝 (heckeZeroOrderAtZero ψ * g 0)) := by
    have hid0 : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hc1 : ContinuousAt (fun s : ℂ ↦
        -logDeriv (entireHeckeL ψ) s +
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s - 1)⁻¹ 0) +
          (Real.log (analyticConductor ψ) : ℂ) / 2) 0 := by
      refine (hξ_cont.neg.add ?_).add continuousAt_const
      split_ifs
      · exact (continuousAt_id.sub continuousAt_const).inv₀ (by norm_num)
      · exact continuousAt_const
    have hΓ := tendsto_mul_logDeriv_heckeGammaFactor_zero ψ
    have ht_inner : Tendsto (fun s : ℂ ↦
        s * (-logDeriv (entireHeckeL ψ) s +
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s - 1)⁻¹ 0) +
          (Real.log (analyticConductor ψ) : ℂ) / 2) +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) +
        s * logDeriv (heckeGammaFactor ψ) s) (𝓝[≠] 0) (𝓝 (heckeZeroOrderAtZero ψ)) := by
      have h1 := ((hid0.mul (hc1.tendsto.mono_left nhdsWithin_le_nhds)).add
        (tendsto_const_nhds (x := @ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0))).add hΓ
      convert h1 using 2
      unfold heckeZeroOrderAtZero; ring
    have ht_all := ht_inner.mul (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine ht_all.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin,
      eventually_entireHeckeL_ne_zero ψ 0] with s ⟨hsre, hs1⟩ hs0 hξ
    dsimp only [f]
    rw [sub_zero, neg_logDeriv_heckeL_eq_of_gt_neg_one ψ hsre hs0 hs1 hξ]
    have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    split_ifs
    · linear_combination -(g s) * hs_inv
    · ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

theorem meromorphicAt_and_residue_at_nontrivial_zero (ψ : PrimitiveRayClassCharacter K)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ρ : ℂ} (hρ : heckeZeroMult ψ ρ ≠ 0) :
    let f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
    MeromorphicAt f ρ ∧
      TauCeti.Contour.residue f ρ = -(heckeZeroMult ψ ρ : ℂ) * g ρ := by
  intro f
  have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hρ
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem_nhds : {z : ℂ | -1 < z.re} ∩ ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) ∈ 𝓝 ρ :=
    Filter.inter_mem (hopen.mem_nhds (show -1 < ρ.re by linarith [hre.1]))
      (Filter.inter_mem (isOpen_ne.mem_nhds hρ0) (isOpen_ne.mem_nhds hρ1))
  have hdiff : ∀ᶠ s in 𝓝[≠] ρ, DifferentiableAt ℂ f s := by
    filter_upwards [nhdsWithin_le_nhds hmem_nhds,
      eventually_entireHeckeL_ne_zero ψ ρ] with s ⟨hsre, hs0, hs1⟩ hξ
    exact (differentiableAt_logDeriv_heckeL ψ hsre hs0 hs1 hξ).neg.mul (hg s)
  -- Factor `entireHeckeL ψ s = (s - ρ)^n * h s` near `ρ` with `h ρ ≠ 0`.
  set n : ℕ := heckeZeroMult ψ ρ
  have hord : analyticOrderAt (entireHeckeL ψ) ρ = (n : ℕ∞) := by
    have hne : analyticOrderAt (entireHeckeL ψ) ρ ≠ ⊤ := by
      have han : AnalyticOnNhd ℂ (entireHeckeL ψ) univ :=
        fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
      have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
        ⟨0, mem_univ 0, entireHeckeL_zero_ne_zero ψ⟩ (mem_univ ρ)
      rw [((differentiable_entireHeckeL ψ).analyticAt ρ).meromorphicOrderAt_eq] at hm
      intro h; exact hm (by simp [h])
    dsimp only [n]; rw [heckeZeroMult_def]; dsimp only [analyticOrderNatAt]
    exact (ENat.natCast_toNat hne).symm
  obtain ⟨h, hh_an, hh_ne, hfev⟩ :=
    (((differentiable_entireHeckeL ψ).analyticAt ρ).analyticOrderAt_eq_natCast).mp hord
  have hh_ld_cont : ContinuousAt (logDeriv h) ρ := by
    have hd : DifferentiableAt ℂ (fun z ↦ deriv h z / h z) ρ :=
      hh_an.deriv.differentiableAt.div hh_an.differentiableAt hh_ne
    exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ logDeriv_apply _ z)).continuousAt
  have hΓ_cont := continuousAt_logDeriv_heckeGammaFactor ψ (by linarith) hρ0
  have hpole_cont : ContinuousAt (fun s : ℂ ↦
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
        (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s) ρ := by
    have h1 : ContinuousAt
        (fun s : ℂ ↦ @ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) ρ := by
      split_ifs
      · exact (continuousAt_id.inv₀ hρ0).add
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hρ1))
      · exact continuousAt_const
    exact (h1.add continuousAt_const).add hΓ_cont
  have htend : Tendsto (fun s : ℂ ↦ (s - ρ) * f s) (𝓝[≠] ρ) (𝓝 (-(n : ℂ) * g ρ)) := by
    have hsub0 : Tendsto (fun s : ℂ ↦ s - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      simpa using ((continuous_sub_right ρ).continuousAt (x := ρ)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht_inner : Tendsto (fun s : ℂ ↦
        -(n : ℂ) + (s - ρ) * (-logDeriv h s +
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
          (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s))
        (𝓝[≠] ρ) (𝓝 (-(n : ℂ))) := by
      have hc : ContinuousAt (fun s : ℂ ↦
          -logDeriv h s +
            ((@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
              (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s)) ρ :=
        hh_ld_cont.neg.add hpole_cont
      have h1 := (tendsto_const_nhds (x := -(n : ℂ))).add
        (hsub0.mul (hc.tendsto.mono_left nhdsWithin_le_nhds))
      simpa [add_assoc] using h1
    have ht_all := ht_inner.mul (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine ht_all.congr' ?_
    have hopen_h : {s : ℂ | DifferentiableAt ℂ h s ∧ h s ≠ 0} ∈ 𝓝 ρ := by
      have h1 : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ h s := hh_an.eventually_analyticAt
      have h2 : ∀ᶠ s in 𝓝 ρ, h s ≠ 0 := hh_an.continuousAt.eventually_ne hh_ne
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1.differentiableAt, hs2⟩
    have hopen_eq : {s : ℂ | entireHeckeL ψ =ᶠ[𝓝 s] fun z ↦ (z - ρ) ^ n * h z} ∈ 𝓝 ρ := by
      obtain ⟨U, hU_sub, hU_open, hρU⟩ := _root_.mem_nhds_iff.mp hfev
      refine Filter.mem_of_superset (hU_open.mem_nhds hρU) fun s hs ↦ ?_
      filter_upwards [hU_open.mem_nhds hs] with z hz
      simpa [smul_eq_mul] using hU_sub hz
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, nhdsWithin_le_nhds hopen_h,
      nhdsWithin_le_nhds hopen_eq, self_mem_nhdsWithin,
      eventually_entireHeckeL_ne_zero ψ ρ] with s ⟨hsre, hs0, hs1⟩ ⟨hhd, hhn⟩ heq hsρ hξ
    dsimp only [f]
    rw [neg_logDeriv_heckeL_eq_of_gt_neg_one ψ hsre hs0 hs1 hξ]
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hld_ξ : logDeriv (entireHeckeL ψ) s = (n : ℂ) * (s - ρ)⁻¹ + logDeriv h s := by
      rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
      rw [logDeriv_fun_mul (f := fun z : ℂ ↦ (z - ρ) ^ n) (g := h) s (pow_ne_zero n hsρ') hhn
        ((differentiableAt_id.sub_const ρ).pow n) hhd]
      congr 1
      have hhd_pow : HasDerivAt (fun z : ℂ ↦ (z - ρ) ^ n) ((n : ℂ) * (s - ρ) ^ (n - 1)) s := by
        have h1 := ((hasDerivAt_id s).sub_const ρ).fun_pow n
        simpa using h1
      rw [logDeriv_apply, hhd_pow.deriv]
      have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hρ
      have hpow : (s - ρ) ^ n = (s - ρ) ^ (n - 1) * (s - ρ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      rw [hpow]; field_simp [hsρ', pow_ne_zero (n - 1) hsρ']
    rw [hld_ξ]; field_simp [hsρ']; ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩


end TauCeti.LFunctions

end
