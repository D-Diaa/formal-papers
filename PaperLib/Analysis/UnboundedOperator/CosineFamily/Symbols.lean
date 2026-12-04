/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Upper-Semibounded Operators and Spectral Cosine/Sine Symbols

This module lays the foundation for `PaperLib.Analysis.UnboundedOperator.CosineFamily`:

1. **Upper-semiboundedness (`HasUpperBound`, `IsNonpositive`, `spectralUpperBound`)**:
   definition and API over general `RCLike` spaces, negation duality with `HasLowerBound`,
   real-axis resolvent existence and norm bound `‖A.resolvent (λ : ℂ)‖ ≤ (λ - μ)⁻¹` for `λ > μ`,
   real-spectrum containment `Complex.ofReal ⁻¹' A.spectrum ⊆ (-∞, μ]`, PVM spectral support
   `P_A((μ, ∞)) = 0`, and optimality of `spectralUpperBound A`.
2. **Bounded Borel cosine and sine symbols (`cosSymbol`, `sinSymbol`, `cosBorelSymbol`,
   `sincBorelSymbol`, `sinBorelSymbol`)**:
   explicit piecewise real-analytic symbols cut off at `r > μ`, uniform exponential growth bounds
   `Real.cosh (|t| * √(max μ 0))` and `|t| * Real.cosh (|t| * √(max μ 0))`, and time-integration
   and Laplace-transform identities.
3. **Bochner/PVM swap helpers**: Fubini and polarization utilities for strongly continuous families
   of spectral integrals over bounded intervals and `(0, ∞)`.

## Main declarations

* `LinearPMap.HasUpperBound`, `LinearPMap.IsNonpositive`, `LinearPMap.spectralUpperBound`,
  `LinearPMap.hasUpperBound_iff_neg_hasLowerBound`,
  `LinearPMap.isNonpositive_iff_neg_isNonnegative`,
  `LinearPMap.isSelfAdjoint_neg`, `LinearPMap.HasUpperBound.ofReal_mem_resolventSet`,
  `LinearPMap.HasUpperBound.norm_resolvent_ofReal_le`,
  `IsSelfAdjoint.realSpectrum_subset_Iic_of_hasUpperBound`,
  `IsSelfAdjoint.realSpectralPVM_proj_Ioi_eq_zero_of_hasUpperBound`,
  `IsSelfAdjoint.realSpectralPVM_ae_le_of_hasUpperBound`,
  `LinearPMap.HasUpperBound.hasUpperBound_spectralUpperBound`.
* `LinearPMap.cosSymbol`, `LinearPMap.sinSymbol`, `LinearPMap.cosBorelSymbol`,
  `LinearPMap.sincBorelSymbol`, `LinearPMap.sinBorelSymbol`,
  `LinearPMap.norm_cosSymbol_apply_le`, `LinearPMap.norm_cosSymbol_apply_le_one_of_nonpos`,
  `LinearPMap.norm_sinSymbol_apply_le`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

/-! ### 1. Upper-Semibounded Operators, Resolvent Bounds, and Spectral Support -/

section UpperBound

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear map `A : H →ₗ.[𝕜] H` is **bounded above** by `μ : ℝ` if
`RCLike.re ⟪x, A x⟫_𝕜 ≤ μ * ‖x‖ ^ 2` for every `x ∈ A.domain`. -/
def HasUpperBound (A : H →ₗ.[𝕜] H) (μ : ℝ) : Prop :=
  ∀ x : A.domain, RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ μ * ‖(x : H)‖ ^ 2

theorem hasUpperBound_def (A : H →ₗ.[𝕜] H) (μ : ℝ) :
    A.HasUpperBound μ ↔ ∀ x : A.domain, RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ μ * ‖(x : H)‖ ^ 2 :=
  Iff.rfl

/-- Extraction lemma for `LinearPMap.HasUpperBound`. -/
theorem HasUpperBound.re_inner_le {A : H →ₗ.[𝕜] H} {μ : ℝ} (hA : A.HasUpperBound μ)
    (x : A.domain) : RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ μ * ‖(x : H)‖ ^ 2 :=
  hA x

/-- An upper bound holds at any larger real constant. -/
theorem HasUpperBound.mono {A : H →ₗ.[𝕜] H} {μ μ' : ℝ} (hA : A.HasUpperBound μ) (hμ : μ ≤ μ') :
    A.HasUpperBound μ' := fun x ↦ (hA x).trans (mul_le_mul_of_nonneg_right hμ (sq_nonneg _))

/-- A partial linear map `A : H →ₗ.[𝕜] H` is **nonpositive** if `A.HasUpperBound 0`. -/
def IsNonpositive (A : H →ₗ.[𝕜] H) : Prop := A.HasUpperBound 0

theorem isNonpositive_def (A : H →ₗ.[𝕜] H) : A.IsNonpositive ↔ A.HasUpperBound 0 :=
  Iff.rfl

@[simp]
theorem isNonpositive_iff (A : H →ₗ.[𝕜] H) :
    A.IsNonpositive ↔ ∀ x : A.domain, RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ 0 := by
  simp only [isNonpositive_def, hasUpperBound_def, zero_mul]

/-- Every nonpositive operator satisfies `RCLike.re ⟪x, A x⟫_𝕜 ≤ 0` on its domain. -/
theorem IsNonpositive.re_inner_nonpos {A : H →ₗ.[𝕜] H} (hA : A.IsNonpositive) (x : A.domain) :
    RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ 0 :=
  (isNonpositive_iff A).mp hA x

/-- Every operator with a nonpositive upper bound is nonpositive. -/
theorem HasUpperBound.isNonpositive {A : H →ₗ.[𝕜] H} {μ : ℝ} (hA : A.HasUpperBound μ)
    (hμ : μ ≤ 0) : A.IsNonpositive :=
  hA.mono hμ

/-- Upper-semiboundedness of `A` by `μ` is equivalent to lower-semiboundedness of `-A` by `-μ`. -/
theorem hasUpperBound_iff_neg_hasLowerBound (A : H →ₗ.[𝕜] H) (μ : ℝ) :
    A.HasUpperBound μ ↔ (-A).HasLowerBound (-μ) := by
  simp only [hasUpperBound_def, hasLowerBound_def]
  constructor
  · intro h x
    have hx := h ⟨(x : H), x.2⟩
    change (-μ) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), -A ⟨(x : H), x.2⟩⟫_𝕜
    rw [inner_neg_right, _root_.map_neg, neg_mul]
    exact neg_le_neg hx
  · intro h x
    have hx := h ⟨(x : H), x.2⟩
    change (-μ) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), -A x⟫_𝕜 at hx
    rw [inner_neg_right, _root_.map_neg, neg_mul] at hx
    exact neg_le_neg_iff.mp hx

/-- Nonpositivity of `A` is equivalent to nonnegativity of `-A`. -/
theorem isNonpositive_iff_neg_isNonnegative (A : H →ₗ.[𝕜] H) :
    A.IsNonpositive ↔ (-A).IsNonnegative := by
  simpa only [isNonpositive_def, isNonnegative_def, neg_zero] using
    hasUpperBound_iff_neg_hasLowerBound A 0

/-- Upper bounds are inherited by restrictions to smaller operators. -/
theorem HasUpperBound.of_le {T S : H →ₗ.[𝕜] H} {μ : ℝ} (hS : S.HasUpperBound μ) (hTS : T ≤ S) :
    T.HasUpperBound μ := fun x ↦ by
  rw [hTS.2 (y := ⟨x, hTS.1 x.2⟩) rfl]; exact hS ⟨x, hTS.1 x.2⟩

end UpperBound

section UpperBoundComplete

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Negating a self-adjoint partial linear map preserves self-adjointness. -/
theorem isSelfAdjoint_neg {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) : IsSelfAdjoint (-A) := by
  have hneg : (-A) = (-1 : 𝕜) • A :=
    LinearPMap.ext rfl fun _ _ _ ↦ (neg_one_smul 𝕜 _).symm
  rw [hneg, LinearPMap.isSelfAdjoint_def,
    LinearPMap.adjoint_smul A (c := (-1 : 𝕜)) (by norm_num),
    _root_.map_neg, map_one, LinearPMap.isSelfAdjoint_def.mp hA]

/-- Negating a partial linear map preserves and reflects self-adjointness. -/
theorem isSelfAdjoint_neg_iff (A : H →ₗ.[𝕜] H) : IsSelfAdjoint (-A) ↔ IsSelfAdjoint A :=
  ⟨fun h ↦ by simpa only [neg_neg] using isSelfAdjoint_neg h, isSelfAdjoint_neg⟩

omit [CompleteSpace H] in
/-- Coercivity of real shifts `lam • x - A x` above an upper bound `μ` of `A`. -/
theorem HasUpperBound.mul_norm_le_norm_smul_sub {A : H →ₗ.[𝕜] H} {μ : ℝ}
    (hA : A.HasUpperBound μ) (lam : ℝ) (x : A.domain) :
    (lam - μ) * ‖(x : H)‖ ≤ ‖(lam : 𝕜) • (x : H) - A x‖ := by
  have hlb := (hasUpperBound_iff_neg_hasLowerBound A μ).mp hA
  have h := hlb.mul_norm_le_norm_sub_smul (-lam) ⟨(x : H), x.2⟩
  have heq : (-A) ⟨(x : H), x.2⟩ - ((-lam : ℝ) : 𝕜) • (x : H) =
      (lam : 𝕜) • (x : H) - A x := by
    change -A x - ((-lam : ℝ) : 𝕜) • (x : H) = (lam : 𝕜) • (x : H) - A x
    rw [RCLike.ofReal_neg, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rw [heq] at h
  simpa only [sub_neg_eq_add, add_comm (-μ) lam, ← sub_eq_add_neg] using h

/-- Every real scalar `lam > μ` strictly above an upper bound `μ` of a self-adjoint operator `A`
lies in `A.resolventSet`. -/
theorem HasUpperBound.ofReal_mem_resolventSet {A : H →ₗ.[𝕜] H} {μ lam : ℝ}
    (hA_ub : A.HasUpperBound μ) (hA : IsSelfAdjoint A) (hlam : μ < lam) :
    (lam : 𝕜) ∈ A.resolventSet :=
  hA.mem_resolventSet_of_norm_le (sub_pos.mpr hlam) (hA_ub.mul_norm_le_norm_smul_sub lam)

/-- Resolvent norm estimate above an upper bound: if `A.HasUpperBound μ` and `μ < lam`, then
`‖A.resolvent (lam : 𝕜)‖ ≤ (lam - μ)⁻¹`. -/
theorem HasUpperBound.norm_resolvent_ofReal_le {A : H →ₗ.[𝕜] H} {μ lam : ℝ}
    (hA_ub : A.HasUpperBound μ) (hA : IsSelfAdjoint A) (hlam : μ < lam) :
    ‖A.resolvent (lam : 𝕜)‖ ≤ (lam - μ)⁻¹ :=
  hA.norm_resolvent_le_of_norm_le (sub_pos.mpr hlam) (hA_ub.mul_norm_le_norm_smul_sub lam)

end UpperBoundComplete

section ComplexUpperBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **spectral upper bound** `λ_A := sSup (Complex.ofReal ⁻¹' A.spectrum)` of an operator
`A : H →ₗ.[ℂ] H` (equal to `0` by totalization when the real spectrum is empty or unbounded
above). -/
@[expose] def spectralUpperBound (A : H →ₗ.[ℂ] H) : ℝ :=
  sSup (Complex.ofReal ⁻¹' A.spectrum)

theorem spectralUpperBound_def (A : H →ₗ.[ℂ] H) :
    A.spectralUpperBound = sSup (Complex.ofReal ⁻¹' A.spectrum) :=
  rfl

variable [CompleteSpace H]

/-- For a self-adjoint operator `A` with upper bound `μ`, every real spectral point lies in
`(-∞, μ]`. -/
theorem _root_.IsSelfAdjoint.realSpectrum_subset_Iic_of_hasUpperBound {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : A.HasUpperBound μ) :
    Complex.ofReal ⁻¹' A.spectrum ⊆ Set.Iic μ := by
  intro r hr
  by_contra hlt
  rw [Set.mem_Iic, not_le] at hlt
  exact (A.mem_spectrum_iff (r : ℂ)).mp hr (hμ.ofReal_mem_resolventSet hA hlt)

/-- For a self-adjoint operator `A` with upper bound `μ`, the spectral projection of `(μ, ∞)`
vanishes. -/
theorem _root_.IsSelfAdjoint.realSpectralPVM_proj_Ioi_eq_zero_of_hasUpperBound {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : A.HasUpperBound μ) :
    (A.realSpectralPVM hA).proj (Set.Ioi μ) measurableSet_Ioi = 0 :=
  realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Ioi
    (Set.disjoint_left.mpr fun _ hr hspec ↦
      not_le_of_gt (Set.mem_Ioi.mp hr) (hA.realSpectrum_subset_Iic_of_hasUpperBound hμ hspec))

/-- For a self-adjoint operator `A` with upper bound `μ`, `λ ≤ μ` holds `realSpectralPVM`-almost
everywhere. -/
theorem _root_.IsSelfAdjoint.realSpectralPVM_ae_le_of_hasUpperBound {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : A.HasUpperBound μ) :
    ∀ᶠ r in (A.realSpectralPVM hA).ae, r ≤ μ := by
  have hmem := ((A.realSpectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Set.Ioi μ)
    measurableSet_Ioi).mp (hA.realSpectralPVM_proj_Ioi_eq_zero_of_hasUpperBound hμ)
  rwa [Set.compl_Ioi] at hmem

/-- On a nontrivial complex Hilbert space, every self-adjoint operator has nonempty real
spectrum. -/
theorem _root_.IsSelfAdjoint.nonempty_realSpectrum [Nontrivial H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : (Complex.ofReal ⁻¹' A.spectrum).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : (A.realSpectralPVM hA).proj Set.univ MeasurableSet.univ = 0 :=
    realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA MeasurableSet.univ
      (by rw [hemp]; exact disjoint_empty _)
  rw [(A.realSpectralPVM hA).proj_univ] at h0
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h0)

/-- On a nontrivial Hilbert space, `spectralUpperBound A` is bounded above by any upper bound `μ`
of a self-adjoint operator `A`. -/
theorem HasUpperBound.spectralUpperBound_le [Nontrivial H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : A.HasUpperBound μ) : A.spectralUpperBound ≤ μ :=
  csSup_le hA.nonempty_realSpectrum (hA.realSpectrum_subset_Iic_of_hasUpperBound hμ)

/-- Every real spectral point of an upper-semibounded self-adjoint operator is at most
`A.spectralUpperBound`. -/
theorem _root_.IsSelfAdjoint.le_spectralUpperBound {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {μ : ℝ} (hμ : A.HasUpperBound μ) {r : ℝ} (hr : (r : ℂ) ∈ A.spectrum) :
    r ≤ A.spectralUpperBound :=
  le_csSup ⟨μ, hA.realSpectrum_subset_Iic_of_hasUpperBound hμ⟩ hr

/-- Every upper-semibounded self-adjoint operator `A` has `A.spectralUpperBound` as an upper
bound. -/
theorem HasUpperBound.hasUpperBound_spectralUpperBound {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {μ : ℝ} (hμ : A.HasUpperBound μ) : A.HasUpperBound A.spectralUpperBound := by
  by_cases hne : (Complex.ofReal ⁻¹' A.spectrum).Nonempty
  · have hsub : Complex.ofReal ⁻¹' A.spectrum ⊆ Set.Iic A.spectralUpperBound :=
      fun _ hr ↦ hA.le_spectralUpperBound hμ hr
    have hdisj : Disjoint (Set.Ioi A.spectralUpperBound) (Complex.ofReal ⁻¹' A.spectrum) :=
      Set.disjoint_left.mpr fun r hr hs ↦ not_le_of_gt (Set.mem_Ioi.mp hr) (hsub hs)
    have hae : ∀ᶠ r in (A.realSpectralPVM hA).ae, r ≤ A.spectralUpperBound := by
      have h0 := realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Ioi hdisj
      have hmem := ((A.realSpectralPVM hA).proj_eq_zero_iff_compl_mem_ae
        (Set.Ioi A.spectralUpperBound) measurableSet_Ioi).mp h0
      rwa [Set.compl_Ioi] at hmem
    intro x
    rw [inner_self_apply_eq_integral_realSpectralPVM hA x, RCLike.re_to_complex,
      integral_complex_ofReal, Complex.ofReal_re]
    have hint1 : Integrable (fun t : ℝ ↦ t) ((A.realSpectralPVM hA).diag (x : H)) := by
      have hint_sq := (mem_domain_iff_integrable_sq_realSpectralPVM hA (x : H)).mp x.2
      refine ((integrable_const (1 : ℝ)).add hint_sq).mono' measurable_id.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    refine (integral_mono_ae hint1 (integrable_const A.spectralUpperBound)
      ((A.realSpectralPVM hA).ae_diag_of_ae (x : H) hae)).trans_eq ?_
    rw [integral_const, smul_eq_mul, (A.realSpectralPVM hA).diag_real_univ, mul_comm]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : (A.realSpectralPVM hA).proj Set.univ MeasurableSet.univ = 0 :=
      realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA MeasurableSet.univ
        (by rw [hne]; exact disjoint_empty _)
    rw [(A.realSpectralPVM hA).proj_univ] at h0
    intro x
    have hx0 : (x : H) = 0 := by simpa using congrArg (fun T : H →L[ℂ] H ↦ T (x : H)) h0
    have hAx0 : A x = 0 := by
      have hx_sub : x = 0 := Subtype.ext hx0
      rw [hx_sub, LinearPMap.map_zero]
    rw [hx0, hAx0, inner_zero_left, _root_.map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]

end ComplexUpperBound

/-! ### 2. Bounded Borel Cosine and Sine Symbols -/

section Symbols

private lemma real_sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let f : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (s * Real.sinh s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.cosh u)
        (1 * Real.cosh s + s * Real.sinh s) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    exact (h1.sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonneg (interior_subset hs) (Real.sinh_nonneg_iff.mpr (interior_subset hs)))
  have h0 : f 0 ≤ f x := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma real_cosh_le_exp {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

/-- Pointwise real value of the truncated cosine symbol. -/
private def cosSymbolVal (μ t r : ℝ) : ℝ :=
  if μ < r then 0
  else if r ≤ 0 then Real.cos (t * Real.sqrt (-r))
  else Real.cosh (t * Real.sqrt r)

/-- Pointwise real value of the truncated sine symbol. -/
private def sinSymbolVal (μ t r : ℝ) : ℝ :=
  if μ < r then 0
  else if r ≤ 0 then t * Real.sinc (t * Real.sqrt (-r))
  else Real.sinh (t * Real.sqrt r) / Real.sqrt r

private lemma cosSymbolVal_neg_time (μ t r : ℝ) :
    cosSymbolVal μ (-t) r = cosSymbolVal μ t r := by
  simp only [cosSymbolVal, neg_mul, Real.cos_neg, Real.cosh_neg]

private lemma sinSymbolVal_neg_time (μ t r : ℝ) :
    sinSymbolVal μ (-t) r = -sinSymbolVal μ t r := by
  simp only [sinSymbolVal, neg_mul, Real.sinc_neg, Real.sinh_neg, neg_div]
  split_ifs <;> ring

private lemma abs_cosSymbolVal_le (μ t r : ℝ) :
    |cosSymbolVal μ t r| ≤ Real.cosh (|t| * Real.sqrt (max μ 0)) := by
  simp only [cosSymbolVal]
  split_ifs with h1 h2
  · rw [abs_zero]; exact (Real.cosh_pos _).le
  · exact (Real.abs_cos_le_one _).trans (Real.one_le_cosh _)
  · push Not at h1 h2
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h1.trans (le_max_left _ _)))
      (abs_nonneg t)

private lemma abs_cosSymbolVal_le_one_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) (t r : ℝ) :
    |cosSymbolVal μ t r| ≤ 1 := by
  simp only [cosSymbolVal]
  split_ifs with h1 h2
  · rw [abs_zero]; exact zero_le_one
  · exact Real.abs_cos_le_one _
  · push Not at h1 h2; linarith

private lemma abs_sinSymbolVal_le (μ t r : ℝ) :
    |sinSymbolVal μ t r| ≤ |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) := by
  simp only [sinSymbolVal]
  split_ifs with h1 h2
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Real.abs_sinc_le_one _).trans (Real.one_le_cosh _)) (abs_nonneg _)
  · push Not at h1 h2
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr h2
    rw [abs_div, abs_of_pos hsq_pos, Real.abs_sinh, abs_mul, abs_of_pos hsq_pos]
    have h1' := real_sinh_le_mul_cosh (mul_nonneg (abs_nonneg t) hsq_pos.le)
    have h2' : Real.sinh (|t| * Real.sqrt r) / Real.sqrt r ≤ |t| * Real.cosh (|t| * Real.sqrt r) :=
      (div_le_iff₀ hsq_pos).mpr (by linarith)
    refine h2'.trans (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (abs_nonneg _))
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg t) hsq_pos.le),
      abs_of_nonneg (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h1.trans (le_max_left _ _)))
      (abs_nonneg t)

@[fun_prop]
private lemma measurable_cosSymbolVal (μ t : ℝ) : Measurable (cosSymbolVal μ t) := by
  unfold cosSymbolVal
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iic
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_neg.sqrt))
      (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id.sqrt)))

@[fun_prop]
private lemma measurable_sinSymbolVal (μ t : ℝ) : Measurable (sinSymbolVal μ t) := by
  unfold sinSymbolVal
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iic
      (measurable_const.mul
        (Real.continuous_sinc.measurable.comp (measurable_const.mul measurable_neg.sqrt)))
      ((Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id.sqrt)).div
        measurable_id.sqrt))

private lemma continuous_cosSymbolVal_time (μ r : ℝ) : Continuous (fun t ↦ cosSymbolVal μ t r) := by
  unfold cosSymbolVal; split_ifs <;> fun_prop

private lemma continuous_sinSymbolVal_time (μ r : ℝ) : Continuous (fun t ↦ sinSymbolVal μ t r) := by
  unfold sinSymbolVal; split_ifs <;> fun_prop

private lemma measurable_uncurry_cosSymbolVal (μ : ℝ) :
    Measurable (Function.uncurry fun s r ↦ cosSymbolVal μ s r) := by
  change Measurable (fun p : ℝ × ℝ ↦ cosSymbolVal μ p.1 p.2)
  unfold cosSymbolVal
  exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd) measurable_const
    (Measurable.ite (measurableSet_Iic.preimage measurable_snd)
      (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd.neg.sqrt))
      (Real.continuous_cosh.measurable.comp (measurable_fst.mul measurable_snd.sqrt)))

private lemma measurable_uncurry_sinSymbolVal (μ : ℝ) :
    Measurable (Function.uncurry fun s r ↦ sinSymbolVal μ s r) := by
  change Measurable (fun p : ℝ × ℝ ↦ sinSymbolVal μ p.1 p.2)
  unfold sinSymbolVal
  exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd) measurable_const
    (Measurable.ite (measurableSet_Iic.preimage measurable_snd)
      (measurable_fst.mul
        (Real.continuous_sinc.measurable.comp (measurable_fst.mul measurable_snd.neg.sqrt)))
      ((Real.continuous_sinh.measurable.comp (measurable_fst.mul measurable_snd.sqrt)).div
        measurable_snd.sqrt))

private lemma hasDerivAt_sinSymbolVal {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    HasDerivAt (fun s ↦ sinSymbolVal μ s r) (cosSymbolVal μ t r) t := by
  have hnot : ¬ μ < r := not_lt.mpr hr
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr0)
    have hfun : (fun s ↦ sinSymbolVal μ s r) =
        fun s ↦ Real.sin (s * Real.sqrt (-r)) / Real.sqrt (-r) := by
      ext s; simp only [sinSymbolVal, hnot, ↓reduceIte, hr0.le]
      by_cases hs : s = 0
      · simp [hs]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hs hsq_pos.ne')]; field_simp [hs, hsq_pos.ne']
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ Real.sin (s * Real.sqrt (-r)))
        (Real.cos (t * Real.sqrt (-r)) * Real.sqrt (-r)) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt (-r))).sin
    simpa [cosSymbolVal, hnot, hr0.le, hsq_pos.ne'] using hd.div_const (Real.sqrt (-r))
  · have hfun : (fun s ↦ sinSymbolVal μ s 0) = id := by ext s; simp [sinSymbolVal, hnot]
    rw [hfun]; simpa [cosSymbolVal, hnot] using hasDerivAt_id t
  · have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hfun : (fun s ↦ sinSymbolVal μ s r) =
        fun s ↦ Real.sinh (s * Real.sqrt r) / Real.sqrt r := by
      ext s; simp [sinSymbolVal, hnot, not_le.mpr hr0]
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ Real.sinh (s * Real.sqrt r))
        (Real.cosh (t * Real.sqrt r) * Real.sqrt r) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt r)).sinh
    simpa [cosSymbolVal, hnot, not_le.mpr hr0, hsq_pos.ne'] using hd.div_const (Real.sqrt r)

private lemma hasDerivAt_cosSymbolVal {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    HasDerivAt (fun s ↦ cosSymbolVal μ s r) (r * sinSymbolVal μ t r) t := by
  have hnot : ¬ μ < r := not_lt.mpr hr
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr0)
    have hfun : (fun s ↦ cosSymbolVal μ s r) = fun s ↦ Real.cos (s * Real.sqrt (-r)) := by
      ext s; simp [cosSymbolVal, hnot, hr0.le]
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ Real.cos (s * Real.sqrt (-r)))
        (-Real.sin (t * Real.sqrt (-r)) * Real.sqrt (-r)) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt (-r))).cos
    refine hd.congr_deriv ?_
    simp only [sinSymbolVal, hnot, ↓reduceIte, hr0.le]
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsq_pos.ne')]
      have hdiv : r * (t * (Real.sin (t * Real.sqrt (-r)) / (t * Real.sqrt (-r)))) =
          r * Real.sin (t * Real.sqrt (-r)) / Real.sqrt (-r) := by
        field_simp [ht, hsq_pos.ne']
      rw [hdiv, eq_div_iff hsq_pos.ne', mul_assoc (-Real.sin (t * Real.sqrt (-r))),
        Real.mul_self_sqrt (neg_pos.mpr hr0).le]; ring
  · have hfun : (fun s ↦ cosSymbolVal μ s 0) = fun _ ↦ 1 := by ext s; simp [cosSymbolVal, hnot]
    rw [hfun]; simpa [zero_mul] using hasDerivAt_const t (1 : ℝ)
  · have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hfun : (fun s ↦ cosSymbolVal μ s r) = fun s ↦ Real.cosh (s * Real.sqrt r) := by
      ext s; simp [cosSymbolVal, hnot, not_le.mpr hr0]
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ Real.cosh (s * Real.sqrt r))
        (Real.sinh (t * Real.sqrt r) * Real.sqrt r) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt r)).cosh
    refine hd.congr_deriv ?_
    simp only [sinSymbolVal, hnot, ↓reduceIte, not_le.mpr hr0]
    rw [mul_div_assoc', eq_div_iff hsq_pos.ne', mul_assoc (Real.sinh (t * Real.sqrt r)),
      Real.mul_self_sqrt hr0.le]; ring

/-- Bounded Borel cosine symbol `cosSymbol μ t` on `ℝ`, equal to `cos(t √(-r))` for `r ≤ 0`,
`cosh(t √r)` for `0 < r ≤ μ`, and cut off to `0` for `r > μ`. -/
def cosSymbol (μ t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((cosSymbolVal μ t r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_cosSymbolVal μ t))
    ⟨Real.cosh (|t| * Real.sqrt (max μ 0)), (Real.cosh_pos _).le, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cosSymbolVal_le μ t r⟩

/-- Bounded Borel sine symbol `sinSymbol μ t` on `ℝ`, equal to `t * Real.sinc (t √(-r))`
for `r ≤ 0`, `sinh(t √r) / √r` for `0 < r ≤ μ`, and cut off to `0` for `r > μ`. -/
def sinSymbol (μ t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((sinSymbolVal μ t r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_sinSymbolVal μ t))
    ⟨|t| * Real.cosh (|t| * Real.sqrt (max μ 0)),
      mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sinSymbolVal_le μ t r⟩

private lemma cosSymbol_apply (μ t r : ℝ) :
    cosSymbol μ t r = ((cosSymbolVal μ t r : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma sinSymbol_apply (μ t r : ℝ) :
    sinSymbol μ t r = ((sinSymbolVal μ t r : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

@[simp]
theorem cosSymbol_apply_gt {μ t r : ℝ} (h : μ < r) : cosSymbol μ t r = 0 := by
  rw [cosSymbol_apply, cosSymbolVal]; simp only [h, ↓reduceIte, Complex.ofReal_zero]

theorem cosSymbol_apply_nonpos {μ t r : ℝ} (hr : r ≤ 0) (hμ : r ≤ μ) :
    cosSymbol μ t r = (Real.cos (t * Real.sqrt (-r)) : ℂ) := by
  rw [cosSymbol_apply, cosSymbolVal]; simp only [not_lt.mpr hμ, ↓reduceIte, hr]

theorem cosSymbol_apply_pos_le {μ t r : ℝ} (hr : 0 < r) (hμ : r ≤ μ) :
    cosSymbol μ t r = (Real.cosh (t * Real.sqrt r) : ℂ) := by
  rw [cosSymbol_apply, cosSymbolVal]; simp only [not_lt.mpr hμ, ↓reduceIte, not_le.mpr hr]

@[simp]
theorem sinSymbol_apply_gt {μ t r : ℝ} (h : μ < r) : sinSymbol μ t r = 0 := by
  rw [sinSymbol_apply, sinSymbolVal]; simp only [h, ↓reduceIte, Complex.ofReal_zero]

theorem sinSymbol_apply_nonpos {μ t r : ℝ} (hr : r ≤ 0) (hμ : r ≤ μ) :
    sinSymbol μ t r = ((t * Real.sinc (t * Real.sqrt (-r)) : ℝ) : ℂ) := by
  rw [sinSymbol_apply, sinSymbolVal]; simp only [not_lt.mpr hμ, ↓reduceIte, hr]

theorem sinSymbol_apply_neg {μ t r : ℝ} (hr : r < 0) (hμ : r ≤ μ) :
    sinSymbol μ t r = ((Real.sin (t * Real.sqrt (-r)) / Real.sqrt (-r) : ℝ) : ℂ) := by
  rw [sinSymbol_apply_nonpos hr.le hμ]; congr 1
  have hsq : Real.sqrt (-r) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne'
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsq)]; field_simp [ht, hsq]

theorem sinSymbol_apply_at_zero {μ t : ℝ} (hμ : 0 ≤ μ) : sinSymbol μ t 0 = (t : ℂ) := by
  simp [sinSymbol_apply_nonpos le_rfl hμ]

theorem sinSymbol_apply_pos_le {μ t r : ℝ} (hr : 0 < r) (hμ : r ≤ μ) :
    sinSymbol μ t r = ((Real.sinh (t * Real.sqrt r) / Real.sqrt r : ℝ) : ℂ) := by
  rw [sinSymbol_apply, sinSymbolVal]; simp only [not_lt.mpr hμ, ↓reduceIte, not_le.mpr hr]

theorem cosSymbol_zero_time_apply {μ r : ℝ} (hμ : r ≤ μ) : cosSymbol μ 0 r = 1 := by
  rw [cosSymbol_apply, cosSymbolVal]; simp only [not_lt.mpr hμ, ↓reduceIte]; split_ifs <;> simp

@[simp]
theorem sinSymbol_zero_time (μ : ℝ) : sinSymbol μ 0 = 0 := by
  ext r; rw [sinSymbol_apply, sinSymbolVal, BoundedBorelFunction.zero_apply]
  split_ifs <;> simp

@[simp]
theorem cosSymbol_neg_time (μ t : ℝ) : cosSymbol μ (-t) = cosSymbol μ t := by
  ext r; rw [cosSymbol_apply, cosSymbol_apply, cosSymbolVal_neg_time]

@[simp]
theorem sinSymbol_neg_time (μ t : ℝ) : sinSymbol μ (-t) = -sinSymbol μ t := by
  ext r; rw [sinSymbol_apply, BoundedBorelFunction.neg_apply, sinSymbol_apply,
    sinSymbolVal_neg_time, Complex.ofReal_neg]

@[simp]
theorem star_cosSymbol (μ t : ℝ) : star (cosSymbol μ t) = cosSymbol μ t := by
  ext r; rw [BoundedBorelFunction.star_apply, cosSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

@[simp]
theorem star_sinSymbol (μ t : ℝ) : star (sinSymbol μ t) = sinSymbol μ t := by
  ext r; rw [BoundedBorelFunction.star_apply, sinSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

/-- Uniform pointwise bound on `cosSymbol μ t r` over `r ∈ ℝ`. -/
theorem norm_cosSymbol_apply_le (μ t r : ℝ) :
    ‖cosSymbol μ t r‖ ≤ Real.cosh (|t| * Real.sqrt (max μ 0)) := by
  rw [cosSymbol_apply, Complex.norm_real, Real.norm_eq_abs]; exact abs_cosSymbolVal_le μ t r

/-- When `μ ≤ 0`, `‖cosSymbol μ t r‖ ≤ 1` everywhere on `ℝ`. -/
theorem norm_cosSymbol_apply_le_one_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) (t r : ℝ) :
    ‖cosSymbol μ t r‖ ≤ 1 := by
  rw [cosSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_cosSymbolVal_le_one_of_nonpos hμ t r

/-- Uniform pointwise bound on `sinSymbol μ t r` over `r ∈ ℝ`. -/
theorem norm_sinSymbol_apply_le (μ t r : ℝ) :
    ‖sinSymbol μ t r‖ ≤ |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) := by
  rw [sinSymbol_apply, Complex.norm_real, Real.norm_eq_abs]; exact abs_sinSymbolVal_le μ t r

theorem norm_cosSymbol_le (μ t : ℝ) :
    ‖cosSymbol μ t‖ ≤ Real.cosh (|t| * Real.sqrt (max μ 0)) :=
  (BoundedBorelFunction.norm_le (Real.cosh_pos _).le).mpr (norm_cosSymbol_apply_le μ t)

theorem norm_sinSymbol_le (μ t : ℝ) :
    ‖sinSymbol μ t‖ ≤ |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) :=
  (BoundedBorelFunction.norm_le (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)).mpr
    (norm_sinSymbol_apply_le μ t)

/-- Bounded cosine symbol `r ↦ (Real.cos (t * r) : ℂ)` for functional calculus. -/
def cosBorelSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (Real.cos (t * r) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp
      (continuous_const.mul continuous_id).measurable))
    ⟨1, zero_le_one, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩

@[simp]
theorem cosBorelSymbol_apply (t r : ℝ) : cosBorelSymbol t r = (Real.cos (t * r) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Bounded sinc symbol `r ↦ ((t * Real.sinc (t * r) : ℝ) : ℂ)` for functional calculus. -/
def sincBorelSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((t * Real.sinc (t * r) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      (Real.continuous_sinc.measurable.comp (continuous_const.mul continuous_id).measurable)))
    ⟨|t|, abs_nonneg t, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)⟩

@[simp]
theorem sincBorelSymbol_apply (t r : ℝ) :
    sincBorelSymbol t r = ((t * Real.sinc (t * r) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Bounded sine symbol `r ↦ (Real.sin (t * r) : ℂ)` for functional calculus. -/
def sinBorelSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (Real.sin (t * r) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp
      (continuous_const.mul continuous_id).measurable))
    ⟨1, zero_le_one, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩

@[simp]
theorem sinBorelSymbol_apply (t r : ℝ) : sinBorelSymbol t r = (Real.sin (t * r) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

end Symbols

/-! ### 3. Symbol Calculus and PVM/Bochner Integration Utilities -/

section SymbolCalculus

lemma continuous_cosSymbol_time (μ r : ℝ) :
    Continuous (fun t ↦ cosSymbol μ t r) := by
  have heq : (fun t ↦ cosSymbol μ t r) = fun t ↦ ((cosSymbolVal μ t r : ℝ) : ℂ) :=
    funext fun t ↦ cosSymbol_apply μ t r
  rw [heq]; exact Complex.continuous_ofReal.comp (continuous_cosSymbolVal_time μ r)

lemma continuous_sinSymbol_time (μ r : ℝ) :
    Continuous (fun t ↦ sinSymbol μ t r) := by
  have heq : (fun t ↦ sinSymbol μ t r) = fun t ↦ ((sinSymbolVal μ t r : ℝ) : ℂ) :=
    funext fun t ↦ sinSymbol_apply μ t r
  rw [heq]; exact Complex.continuous_ofReal.comp (continuous_sinSymbolVal_time μ r)

lemma cosSymbol_eq_re (μ t r : ℝ) :
    cosSymbol μ t r = (((cosSymbol μ t r).re : ℝ) : ℂ) := by
  rw [cosSymbol_apply, Complex.ofReal_re]

lemma sinSymbol_eq_re (μ t r : ℝ) :
    sinSymbol μ t r = (((sinSymbol μ t r).re : ℝ) : ℂ) := by
  rw [sinSymbol_apply, Complex.ofReal_re]

lemma measurable_uncurry_cosSymbol (μ : ℝ) :
    Measurable (Function.uncurry fun s r : ℝ ↦ cosSymbol μ s r) := by
  have heq : (Function.uncurry fun s r : ℝ ↦ cosSymbol μ s r) =
      fun p : ℝ × ℝ ↦ ((cosSymbolVal μ p.1 p.2 : ℝ) : ℂ) :=
    funext fun p ↦ cosSymbol_apply μ p.1 p.2
  rw [heq]; exact Complex.continuous_ofReal.measurable.comp (measurable_uncurry_cosSymbolVal μ)

lemma measurable_uncurry_sinSymbol (μ : ℝ) :
    Measurable (Function.uncurry fun s r : ℝ ↦ sinSymbol μ s r) := by
  have heq : (Function.uncurry fun s r : ℝ ↦ sinSymbol μ s r) =
      fun p : ℝ × ℝ ↦ ((sinSymbolVal μ p.1 p.2 : ℝ) : ℂ) :=
    funext fun p ↦ sinSymbol_apply μ p.1 p.2
  rw [heq]; exact Complex.continuous_ofReal.measurable.comp (measurable_uncurry_sinSymbolVal μ)

lemma integral_cosSymbol_apply {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, cosSymbol μ s r = sinSymbol μ t r := by
  simp_rw [cosSymbol_apply, sinSymbol_apply, intervalIntegral.integral_ofReal]
  have hint : IntervalIntegrable (fun s ↦ cosSymbolVal μ s r) volume 0 t :=
    (continuous_cosSymbolVal_time μ r).intervalIntegrable 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_sinSymbolVal hr s) hint
  have h0 : sinSymbolVal μ 0 r = 0 := by
    simp only [sinSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  rw [h, h0, sub_zero]

lemma integral_sub_mul_cosSymbol_apply {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    (r : ℂ) * ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * cosSymbol μ s r = cosSymbol μ t r - 1 := by
  simp_rw [cosSymbol_apply, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  have hint : IntervalIntegrable (fun s ↦ (t - s) * (r * cosSymbolVal μ s r)) volume 0 t :=
    ((continuous_const.sub continuous_id).mul
      (continuous_const.mul (continuous_cosSymbolVal_time μ r))).intervalIntegrable 0 t
  have hd : ∀ s ∈ [[0, t]], HasDerivAt (fun u ↦ (t - u) * (r * sinSymbolVal μ u r) +
      cosSymbolVal μ u r) ((t - s) * (r * cosSymbolVal μ s r)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ t - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun u ↦ r * sinSymbolVal μ u r) (r * cosSymbolVal μ s r) s :=
      (hasDerivAt_sinSymbolVal hr s).const_mul r
    exact ((h1.mul h2).add (hasDerivAt_cosSymbolVal hr s)).congr_deriv (by ring)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h0 : cosSymbolVal μ 0 r = 1 := by
    simp only [cosSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  have hs0 : sinSymbolVal μ 0 r = 0 := by
    simp only [sinSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  simp only [sub_self, zero_mul, zero_add, sub_zero, hs0, mul_zero, h0] at heq
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_congr fun s _ ↦ by ring).trans heq

lemma integral_sub_mul_sinSymbol_apply {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    (r : ℂ) * ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * sinSymbol μ s r =
      sinSymbol μ t r - (t : ℂ) := by
  simp_rw [sinSymbol_apply, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have hint : IntervalIntegrable (fun s ↦ (t - s) * (r * sinSymbolVal μ s r)) volume 0 t :=
    ((continuous_const.sub continuous_id).mul
      (continuous_const.mul (continuous_sinSymbolVal_time μ r))).intervalIntegrable 0 t
  have hd : ∀ s ∈ [[0, t]], HasDerivAt (fun u ↦ (t - u) * cosSymbolVal μ u r +
      sinSymbolVal μ u r) ((t - s) * (r * sinSymbolVal μ s r)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ t - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    exact ((h1.mul (hasDerivAt_cosSymbolVal hr s)).add (hasDerivAt_sinSymbolVal hr s)).congr_deriv
      (by ring)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h0 : cosSymbolVal μ 0 r = 1 := by
    simp only [cosSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  have hs0 : sinSymbolVal μ 0 r = 0 := by
    simp only [sinSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  simp only [sub_self, zero_mul, zero_add, sub_zero, h0, mul_one, hs0, add_zero] at heq
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_congr fun s _ ↦ by ring).trans heq

lemma integral_r_mul_sinSymbol_re {μ r : ℝ} (hr : r ≤ μ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, r * (sinSymbol μ s r).re = (cosSymbol μ t r).re - 1 := by
  have heq1 : (fun s ↦ r * (sinSymbol μ s r).re) = fun s ↦ r * sinSymbolVal μ s r := by
    ext s; rw [sinSymbol_apply, Complex.ofReal_re]
  rw [heq1, cosSymbol_apply, Complex.ofReal_re]
  have hint : IntervalIntegrable (fun s ↦ r * sinSymbolVal μ s r) volume 0 t :=
    ((continuous_sinSymbolVal_time μ r).const_mul r).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_cosSymbolVal hr s) hint
  have h0 : cosSymbolVal μ 0 r = 1 := by
    simp only [cosSymbolVal, not_lt.mpr hr, ↓reduceIte]; split_ifs <;> simp
  rw [hftc, h0]

lemma integrableOn_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Set.Ioi 0) := by
  have h2 : IntegrableOn (fun t : ℝ ↦ (2 / α) * Real.exp (-(α / 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) 0).const_mul (2 / α)
  refine h2.mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-α * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  have hexp : (α / 2) * t ≤ Real.exp ((α / 2) * t) := by
    linarith [Real.add_one_le_exp ((α / 2) * t)]
  calc t * Real.exp (-α * t)
      = (2 / α) * ((α / 2) * t) * Real.exp (-α * t) := by field_simp [hα.ne']
    _ ≤ (2 / α) * Real.exp ((α / 2) * t) * Real.exp (-α * t) := by gcongr
    _ = (2 / α) * Real.exp (-(α / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_mul_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-α * t) = (α ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -(α⁻¹ * t + (α ^ 2)⁻¹) * Real.exp (-α * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-α * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(α⁻¹ * u + (α ^ 2)⁻¹)) (-α⁻¹) t :=
      (((hasDerivAt_id t).const_mul α⁻¹).add_const (α ^ 2)⁻¹).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    refine (h1.mul h2).congr_deriv ?_; field_simp [hα.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbd : ∀ t ≥ (0 : ℝ), ‖F t‖ ≤ (2 * α⁻¹ * α⁻¹ + (α ^ 2)⁻¹) * Real.exp (-(α / 2) * t) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      have hexp : (α / 2) * t ≤ Real.exp ((α / 2) * t) := by
        linarith [Real.add_one_le_exp ((α / 2) * t)]
      have h1 : α⁻¹ * t * Real.exp (-α * t) ≤ 2 * α⁻¹ * α⁻¹ * Real.exp (-(α / 2) * t) := by
        calc α⁻¹ * t * Real.exp (-α * t)
            = 2 * α⁻¹ * α⁻¹ * ((α / 2) * t) * Real.exp (-α * t) := by field_simp [hα.ne']
          _ ≤ 2 * α⁻¹ * α⁻¹ * Real.exp ((α / 2) * t) * Real.exp (-α * t) := by gcongr
          _ = 2 * α⁻¹ * α⁻¹ * Real.exp (-(α / 2) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : (α ^ 2)⁻¹ * Real.exp (-α * t) ≤ (α ^ 2)⁻¹ * Real.exp (-(α / 2) * t) := by
        gcongr; linarith
      rw [add_mul, add_mul]; linarith
    refine squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) hbd) ?_
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (by linarith : -(α / 2) < 0) tendsto_id)).const_mul (2 * α⁻¹ * α⁻¹ + (α ^ 2)⁻¹)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_exp_neg_mul_Ioi hα) htend

lemma integral_exp_neg_mul_cosSymbol {μ α r : ℝ} (hα : Real.sqrt (max μ 0) < α)
    (hr : r ≤ μ) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * cosSymbol μ t r =
      ((α / (α ^ 2 - r) : ℝ) : ℂ) := by
  have hα_pos : 0 < α := (Real.sqrt_nonneg _).trans_lt hα
  have hnot : ¬ μ < r := not_lt.mpr hr
  simp_rw [cosSymbol_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
  congr 1
  have hfun : EqOn (fun t : ℝ ↦ Real.exp (-α * t) * cosSymbolVal μ t r)
      (fun t : ℝ ↦ Real.exp (-α * t) *
        (if r ≤ 0 then Real.cos (t * Real.sqrt (-r)) else Real.cosh (t * Real.sqrt r)))
      (Set.Ioi 0) := fun t _ ↦ by simp [cosSymbolVal, hnot]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · simp only [hr0.le, ↓reduceIte]
    set ω : ℝ := Real.sqrt (-r)
    have hω_sq : ω ^ 2 = -r := Real.sq_sqrt (neg_pos.mpr hr0).le
    let a : ℂ := -(α : ℂ) + Complex.I * (ω : ℂ)
    have ha_re : a.re < 0 := by simpa [a] using hα_pos
    have hre_eq (t : ℝ) :
        (Complex.exp (a * (t : ℂ))).re = Real.exp (-α * t) * Real.cos (t * ω) := by
      have ha_t : a * (t : ℂ) = ((-(α * t) : ℝ) : ℂ) + ((t * ω : ℝ) : ℂ) * Complex.I := by
        simp only [a]; push_cast; ring
      rw [ha_t, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      ring_nf
    have hI := congrArg Complex.re (integral_exp_mul_complex_Ioi ha_re 0)
    rw [← RCLike.re_to_complex, ← integral_re (integrableOn_exp_mul_complex_Ioi ha_re 0)] at hI
    have hI' : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * Real.cos (t * ω) =
        (-Complex.exp (a * ((0 : ℝ) : ℂ)) / a).re := by
      simpa only [RCLike.re_to_complex, hre_eq] using hI
    rw [hI', Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, Complex.neg_re,
      Complex.div_re, Complex.one_re, Complex.one_im]
    have ha_norm : Complex.normSq a = α ^ 2 - r := by
      simp only [a, Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.neg_im, Complex.mul_im]
      nlinarith [hω_sq]
    have ha_re' : a.re = -α := by simp [a]
    rw [ha_norm, ha_re']; ring
  · simp only [le_rfl, ↓reduceIte, neg_zero, Real.sqrt_zero, mul_zero, Real.cos_zero, mul_one,
      sub_zero]
    rw [integral_exp_mul_Ioi (by linarith : -α < 0) 0, mul_zero, Real.exp_zero, neg_div, div_neg,
      neg_neg]
    field_simp [hα_pos.ne']
  · simp only [not_le.mpr hr0, ↓reduceIte]
    set ω : ℝ := Real.sqrt r
    have hω_sq : ω ^ 2 = r := Real.sq_sqrt hr0.le
    have hω_lt : ω < α := (Real.sqrt_le_sqrt (hr.trans (le_max_left _ _))).trans_lt hα
    have hm1 : -(α - ω) < 0 := by linarith
    have hm2 : -(α + ω) < 0 := by linarith [Real.sqrt_nonneg r]
    have hsplit (t : ℝ) : Real.exp (-α * t) * Real.cosh (t * ω) =
        ((1 / 2 : ℝ) * Real.exp (-(α - ω) * t)) + ((1 / 2 : ℝ) * Real.exp (-(α + ω) * t)) := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, add_div, div_eq_mul_inv, div_eq_mul_inv,
        ← Real.exp_add, ← Real.exp_add]
      rw [show -α * t + t * ω = -(α - ω) * t by ring,
        show -α * t + -(t * ω) = -(α + ω) * t by ring]
      ring
    simp_rw [hsplit]
    rw [integral_add ((integrableOn_exp_mul_Ioi hm1 0).const_mul _)
        ((integrableOn_exp_mul_Ioi hm2 0).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi hm1 0, integral_exp_mul_Ioi hm2 0]
    simp only [mul_zero, Real.exp_zero]
    have hne1 : α - ω ≠ 0 := by linarith
    have hne2 : α + ω ≠ 0 := by linarith [Real.sqrt_nonneg r]
    have hne3 : α ^ 2 - r ≠ 0 := by nlinarith [hω_sq]
    field_simp [hne1, hne2, hne3]; nlinarith [hω_sq]

lemma integral_exp_neg_mul_sinSymbol {μ α r : ℝ} (hα : Real.sqrt (max μ 0) < α)
    (hr : r ≤ μ) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * sinSymbol μ t r =
      ((1 / (α ^ 2 - r) : ℝ) : ℂ) := by
  have hα_pos : 0 < α := (Real.sqrt_nonneg _).trans_lt hα
  have hnot : ¬ μ < r := not_lt.mpr hr
  simp_rw [sinSymbol_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
  congr 1
  have hfun : EqOn (fun t : ℝ ↦ Real.exp (-α * t) * sinSymbolVal μ t r)
      (fun t : ℝ ↦ Real.exp (-α * t) *
        (if r ≤ 0 then t * Real.sinc (t * Real.sqrt (-r)) else Real.sinh (t * Real.sqrt r) /
          Real.sqrt r))
      (Set.Ioi 0) := fun t _ ↦ by simp [sinSymbolVal, hnot]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · simp only [hr0.le, ↓reduceIte]
    set ω : ℝ := Real.sqrt (-r)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hr0)
    have hω_sq : ω ^ 2 = -r := Real.sq_sqrt (neg_pos.mpr hr0).le
    let a : ℂ := -(α : ℂ) + Complex.I * (ω : ℂ)
    have ha_re : a.re < 0 := by simpa [a] using hα_pos
    have him_eq (t : ℝ) :
        (Complex.exp (a * (t : ℂ))).im = Real.exp (-α * t) * Real.sin (t * ω) := by
      have ha_t : a * (t : ℂ) = ((-(α * t) : ℝ) : ℂ) + ((t * ω : ℝ) : ℂ) * Complex.I := by
        simp only [a]; push_cast; ring
      rw [ha_t, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      ring_nf
    have hI := congrArg Complex.im (integral_exp_mul_complex_Ioi ha_re 0)
    rw [← RCLike.im_to_complex, ← integral_im (integrableOn_exp_mul_complex_Ioi ha_re 0)] at hI
    have hI' : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * Real.sin (t * ω) =
        (-Complex.exp (a * ((0 : ℝ) : ℂ)) / a).im := by
      simpa only [RCLike.im_to_complex, him_eq] using hI
    have hsin_eq : EqOn (fun t : ℝ ↦ Real.exp (-α * t) * (t * Real.sinc (t * ω)))
        (fun t : ℝ ↦ ω⁻¹ * (Real.exp (-α * t) * Real.sin (t * ω))) (Set.Ioi 0) :=
      fun t (ht : 0 < t) ↦ by
        dsimp only; rw [Real.sinc_of_ne_zero (mul_ne_zero ht.ne' hω_pos.ne')]
        field_simp [ht.ne', hω_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hsin_eq, integral_const_mul, hI',
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, Complex.neg_im,
      Complex.div_im, Complex.one_re, Complex.one_im]
    have ha_norm : Complex.normSq a = α ^ 2 - r := by
      simp only [a, Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.neg_im, Complex.mul_im]
      nlinarith [hω_sq]
    have ha_im' : a.im = ω := by simp [a]
    rw [ha_norm, ha_im']; field_simp [hω_pos.ne']; ring
  · simp only [le_rfl, ↓reduceIte, neg_zero, Real.sqrt_zero, mul_zero, Real.sinc_zero, mul_one,
      sub_zero]
    rw [show (fun t : ℝ ↦ Real.exp (-α * t) * t) = fun t : ℝ ↦ t * Real.exp (-α * t) from
        funext fun t ↦ mul_comm _ _,
      integral_mul_exp_neg_mul_Ioi hα_pos, one_div]
  · simp only [not_le.mpr hr0, ↓reduceIte]
    set ω : ℝ := Real.sqrt r
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hr0
    have hω_sq : ω ^ 2 = r := Real.sq_sqrt hr0.le
    have hω_lt : ω < α := (Real.sqrt_le_sqrt (hr.trans (le_max_left _ _))).trans_lt hα
    have hm1 : -(α - ω) < 0 := by linarith
    have hm2 : -(α + ω) < 0 := by linarith [Real.sqrt_nonneg r]
    have hsplit (t : ℝ) : Real.exp (-α * t) * (Real.sinh (t * ω) / ω) =
        ((2 * ω)⁻¹ * Real.exp (-(α - ω) * t)) - ((2 * ω)⁻¹ * Real.exp (-(α + ω) * t)) := by
      rw [Real.sinh_eq, div_div, mul_div_assoc', mul_sub, sub_div, ← Real.exp_add, ← Real.exp_add]
      rw [show -α * t + t * ω = -(α - ω) * t by ring,
        show -α * t + -(t * ω) = -(α + ω) * t by ring]
      ring
    simp_rw [hsplit]
    rw [integral_sub ((integrableOn_exp_mul_Ioi hm1 0).const_mul _)
        ((integrableOn_exp_mul_Ioi hm2 0).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi hm1 0, integral_exp_mul_Ioi hm2 0]
    simp only [mul_zero, Real.exp_zero]
    have hne1 : α - ω ≠ 0 := by linarith
    have hne2 : α + ω ≠ 0 := by linarith [Real.sqrt_nonneg r]
    have hne3 : α ^ 2 - r ≠ 0 := by nlinarith [hω_sq]
    field_simp [hω_pos.ne', hne1, hne2, hne3]; nlinarith [hω_sq]

end SymbolCalculus

end LinearPMap

end
