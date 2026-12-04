/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.CompanionReduction
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import PaperLib.Analysis.PseudodifferentialHyperbolic.KreissEnergy
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hyperbolic Pseudodifferential Evolution, `H^s` Energy Bounds, and Cauchy Uniqueness

This module combines the skew-adjoint commutator calculus and cutoff Lagrange–Kreiss quantized
energy functional with an integrating-factor Grönwall inequality and Bessel-potential commutators
to establish a priori `L²` and `H^s` (`s ∈ ℝ`) energy bounds without loss of derivatives and Cauchy
uniqueness for first-order hyperbolic pseudodifferential evolution equations on Schwartz curves,
proved under standard Lean axioms.

## Main results

* `PaperLib.Symbol.norm_toLp_sq_le_exp_mul_add_integral_of_skewAdjoint`: `L²` Grönwall stability
  estimate for a first-order pseudodifferential evolution `u'(t) = Op(L)(u(t)) + f(t)` with
  skew-adjoint principal part.
* `PaperLib.Symbol.eq_zero_of_skewAdjoint_cauchy`: `L²` Cauchy uniqueness for a homogeneous
  first-order pseudodifferential evolution with skew-adjoint principal part.
* `PaperLib.HomogeneousSymbol.exists_strictly_hyperbolic_L2_energy_bound`: `L²` a priori energy
  estimate for classical order-one systems with compact spatial support and spatially localized
  strictly hyperbolic principal symbol.
* `PaperLib.HomogeneousSymbol.exists_strictly_hyperbolic_Hs_energy_bound`: `H^s` (`s ∈ ℝ`) a priori
  energy estimate without loss of derivatives for strictly hyperbolic classical order-one systems.
* `PaperLib.HomogeneousSymbol.eq_zero_of_strictly_hyperbolic_Hs_cauchy`: `H^s` Cauchy uniqueness
  for homogeneous first-order strictly hyperbolic classical systems.
* `PaperLib.HomogeneousSymbol.exists_selfAdjoint_unbounded_L2_commutator`: sharpness
  counterexample showing that an order-one compactly supported classical symbol with self-adjoint
  principal symbol fails the `L²` commutator bound.

## Implementation notes

An internal helper constructs the cutoff Lagrange–Kreiss quantized energy operators and factors the
integrating-factor Grönwall stability step shared by the `L²` and `H^s` strictly hyperbolic energy
estimates. A private non-vacuity theorem checks joint satisfiability of the hypotheses of
`PaperLib.HomogeneousSymbol.exists_strictly_hyperbolic_Hs_energy_bound` on `CoordinateSpace 1`
with fiber `EuclideanSpace ℂ (Fin 2)`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory and
  Fourier Analysis*][hormander2003] (2003), Classics in Mathematics, Ch. 7,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [M. E. Taylor, *Partial Differential Equations I. Basic Theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Ch. 4–6, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

pseudodifferential operator, hyperbolic PDE, energy estimate, Sobolev space, Cauchy uniqueness,
Kreiss symmetrizer, Grönwall inequality
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap BesselPotentialSpace
  ENNReal Topology LineDeriv

open TauCeti

namespace PaperLib

/-! ### Integrating-factor Grönwall inequality and Hilbert inner-product calculus -/

section EvolutionHelpers

private lemma hasDerivWithinAt_norm_sq_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {w : ℝ → H} {w' : H} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun τ ↦ ‖w τ‖ ^ 2) (2 * (⟪w', w t⟫_ℂ).re) s t := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  refine hw.norm_sq.congr_deriv ?_
  change 2 * (⟪w t, w'⟫_ℂ).re = 2 * (⟪w', w t⟫_ℂ).re
  rw [← inner_conj_symm w' (w t), Complex.conj_re]

private lemma two_mul_re_inner_le_norm_sq_add_opNorm_sq_mul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] (T : H₁ →L[ℂ] H₂) (x y : H₁) :
    2 * (⟪T x, T y⟫_ℂ).re ≤ ‖T y‖ ^ 2 + ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
  have h1 : 2 * (⟪T x, T y⟫_ℂ).re ≤ 2 * (‖T‖ * ‖x‖ * ‖T y‖) := by
    have hcs : (⟪T x, T y⟫_ℂ).re ≤ ‖T x‖ * ‖T y‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hop : ‖T x‖ * ‖T y‖ ≤ ‖T‖ * ‖x‖ * ‖T y‖ :=
      mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
    linarith
  have h2 : 0 ≤ (‖T y‖ - ‖T‖ * ‖x‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma gronwall_exp_integral_of_hasDerivWithinAt {E f E' : ℝ → ℝ} {K T : ℝ} (hK : 0 ≤ K)
    (hE_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt E (E' τ) (Icc 0 T) τ)
    (hf_nonneg : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ f τ)
    (hf_int : IntegrableOn f (Icc 0 T) volume)
    (hineq : ∀ τ ∈ Icc (0 : ℝ) T, E' τ ≤ K * E τ + f τ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    E t ≤ Real.exp (K * t) * (E 0 + ∫ τ in (0 : ℝ)..t, f τ) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * E τ
  let g' : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * (E' τ - K * E τ)
  have hE_cont : ContinuousOn E (Icc 0 T) := fun τ hτ ↦ (hE_deriv τ hτ).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hE_cont.mono hsub)
  have hg_right : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivWithinAt g (g' τ) (Ioi τ) τ := fun τ hτ ↦ by
    have hmem : τ ∈ Icc (0 : ℝ) T := hsub ⟨hτ.1.le, hτ.2.le⟩
    have hnhds : Icc (0 : ℝ) T ∈ 𝓝[>] τ :=
      mem_nhdsWithin.2 ⟨Ioo (-1) t, isOpen_Ioo, ⟨by linarith [hτ.1], hτ.2⟩,
        fun s hs ↦ ⟨le_of_lt (lt_of_le_of_lt hτ.1.le (mem_Ioi.1 hs.2)), hs.1.2.le.trans htT⟩⟩
    have hEd : HasDerivWithinAt E (E' τ) (Ioi τ) τ :=
      (hE_deriv τ hmem).mono_of_mem_nhdsWithin hnhds
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-K * s))
        (-K * Real.exp (-K * τ)) (Ioi τ) τ :=
      ((((hasDerivAt_id τ).const_mul (-K)).exp).congr_deriv
        (by simp only [id]; ring)).hasDerivWithinAt
    exact (hexp.mul hEd).congr_deriv (by dsimp only [g']; ring)
  have hf_sub : IntegrableOn f (Icc 0 t) volume := hf_int.mono_set hsub
  have hg_le : ∀ τ ∈ Ioo (0 : ℝ) t, g' τ ≤ f τ := fun τ hτ ↦ by
    have hmem : τ ∈ Icc (0 : ℝ) T := hsub ⟨hτ.1.le, hτ.2.le⟩
    have hdiff : E' τ - K * E τ ≤ f τ := by linarith [hineq τ hmem]
    have hexp_le : Real.exp (-K * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
    calc Real.exp (-K * τ) * (E' τ - K * E τ)
        ≤ Real.exp (-K * τ) * f τ := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ ≤ 1 * f τ := mul_le_mul_of_nonneg_right hexp_le (hf_nonneg τ hmem)
      _ = f τ := one_mul _
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht0 hg_cont hg_right
    hf_sub hg_le
  have hg0 : g 0 = E 0 := by simp [g]
  have hmul : Real.exp (K * t) * g t = E t := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul]
  calc E t = Real.exp (K * t) * g t := hmul.symm
    _ ≤ Real.exp (K * t) * (E 0 + ∫ y in (0 : ℝ)..t, f y) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

end EvolutionHelpers

/-! ### Skew-adjoint `L²` Grönwall stability and Cauchy uniqueness -/

namespace Symbol

open TauCeti.Symbol

section SkewAdjointEvolution

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `L²` Grönwall stability estimate for a first-order pseudodifferential evolution
`u'(t) = Op(L)(u(t)) + f(t)` with skew-adjoint principal part. -/
theorem norm_toLp_sq_le_exp_mul_add_integral_of_skewAdjoint {L : TauCeti.Symbol n V V 1}
    (hL : L.HasCompactSpatialSupport) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcomm : ∀ w : 𝓢(CoordinateSpace n, V),
      |2 * (∫ x, ⟪quantizeSchwartzValue L.coefficient w x, w x⟫_ℂ).re| ≤
        C₀ * ‖w.toLp 2 volume‖ ^ 2)
    {T : ℝ} {u u' f : ℝ → 𝓢(CoordinateSpace n, V)}
    (heq : ∀ τ ∈ Icc (0 : ℝ) T, u' τ = L.quantizeUniformCLM hL.isUniform (u τ) + f τ)
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ (u s).toLp 2 (volume : Measure (CoordinateSpace n)))
        ((u' τ).toLp 2 volume) (Icc 0 T) τ)
    (hf_int : IntegrableOn (fun τ ↦ ‖(f τ).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2)
      (Icc 0 T) volume)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖(u t).toLp 2 volume‖ ^ 2 ≤
      Real.exp ((C₀ + 1) * t) *
        (‖(u 0).toLp 2 volume‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖(f τ).toLp 2 volume‖ ^ 2) := by
  let E : ℝ → ℝ := fun τ ↦ ‖(u τ).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2
  let E' : ℝ → ℝ := fun τ ↦ 2 * (⟪(u' τ).toLp 2 volume, (u τ).toLp 2 volume⟫_ℂ).re
  have hE_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt E (E' τ) (Icc 0 T) τ :=
    fun τ hτ ↦ hasDerivWithinAt_norm_sq_complex (hderiv τ hτ)
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T,
      E' τ ≤ (C₀ + 1) * E τ + ‖(f τ).toLp 2 volume‖ ^ 2 := fun τ hτ ↦ by
    have hsplit : (u' τ).toLp 2 (volume : Measure (CoordinateSpace n)) =
        (L.quantizeUniformCLM hL.isUniform (u τ)).toLp 2 volume + (f τ).toLp 2 volume := by
      rw [heq τ hτ]; exact ContinuousLinearMap.map_add (SchwartzMap.toLpCLM ℂ V 2 volume) _ _
    have hinner : E' τ =
        2 * (∫ x, ⟪quantizeSchwartzValue L.coefficient (u τ) x, u τ x⟫_ℂ).re +
          2 * (⟪(f τ).toLp 2 volume, (u τ).toLp 2 volume⟫_ℂ).re := by
      dsimp only [E']
      rw [hsplit, inner_add_left, Complex.add_re, mul_add,
        SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
      simp only [quantizeUniformCLM_apply]
    have hL_bd : 2 * (∫ x, ⟪quantizeSchwartzValue L.coefficient (u τ) x, u τ x⟫_ℂ).re ≤
        C₀ * E τ := (le_abs_self _).trans (hcomm (u τ))
    have hf_bd : 2 * (⟪(f τ).toLp 2 volume, (u τ).toLp 2 volume⟫_ℂ).re ≤
        E τ + ‖(f τ).toLp 2 volume‖ ^ 2 := by
      have hcs : 2 * (⟪(f τ).toLp 2 volume, (u τ).toLp 2 volume⟫_ℂ).re ≤
          2 * (‖(f τ).toLp 2 volume‖ * ‖(u τ).toLp 2 volume‖) := by
        have h1 := (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans
            (norm_inner_le_norm ((f τ).toLp 2 volume) ((u τ).toLp 2 volume)))
        linarith
      have hsq : 0 ≤ (‖(u τ).toLp 2 (volume : Measure (CoordinateSpace n))‖ -
          ‖(f τ).toLp 2 (volume : Measure (CoordinateSpace n))‖) ^ 2 := sq_nonneg _
      dsimp only [E]; nlinarith
    linarith
  exact gronwall_exp_integral_of_hasDerivWithinAt (by positivity) hE_deriv
    (fun _ _ ↦ sq_nonneg _) hf_int hineq ht0 htT

/-- Cauchy uniqueness for a homogeneous first-order pseudodifferential evolution with skew-adjoint
principal part: if `u'(t) = Op(L)(u(t))` on `[0, T]` and `u(0) = 0`, then `u(t) = 0` on `[0, T]`. -/
theorem eq_zero_of_skewAdjoint_cauchy [CompleteSpace V] {L : TauCeti.Symbol n V V 1}
    (hL : L.HasCompactSpatialSupport) {b : TauCeti.Symbol n V V 0}
    (hb : ∀ p, b.coefficient p = L.coefficient p + (L.coefficient p).adjoint)
    {T : ℝ} {u u' : ℝ → 𝓢(CoordinateSpace n, V)}
    (heq : ∀ τ ∈ Icc (0 : ℝ) T, u' τ = L.quantizeUniformCLM hL.isUniform (u τ))
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ (u s).toLp 2 (volume : Measure (CoordinateSpace n)))
        ((u' τ).toLp 2 volume) (Icc 0 T) τ)
    (hu0 : u 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) : u t = 0 := by
  obtain ⟨C₀, hC₀, hcomm⟩ := exists_abs_two_mul_re_integral_inner_quantize_le hL hb
  have hbd := norm_toLp_sq_le_exp_mul_add_integral_of_skewAdjoint hL hC₀ hcomm
    (f := fun _ ↦ 0) (fun τ hτ ↦ by simp [heq τ hτ]) hderiv (by simp) ht0 htT
  have hz_lp : (0 : 𝓢(CoordinateSpace n, V)).toLp 2 (volume : Measure (CoordinateSpace n)) = 0 := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := V) (p := 2) (μ := volume), map_zero]
  rw [hu0, hz_lp] at hbd
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, add_zero, mul_zero] at hbd
  have hnorm0 : ‖(u t).toLp 2 (volume : Measure (CoordinateSpace n))‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm hbd (sq_nonneg _))
  exact SchwartzMap.injective_toLp 2 volume ((norm_eq_zero.1 hnorm0).trans hz_lp.symm)

end SkewAdjointEvolution

end Symbol

/-! ### Strictly hyperbolic `L²` and `H^s` energy estimates, Cauchy uniqueness, and sharpness -/

namespace HomogeneousSymbol

open TauCeti.HomogeneousSymbol

section StrictlyHyperbolicEvolution

private lemma exists_spatial_cutoff_one_on_support {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {L : TauCeti.Symbol n V V 1}
    (hL : L.HasCompactSpatialSupport) :
    ∃ φ : CoordinateSpace n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ξ, (1 - φ x) • L.coefficient (x, ξ) = 0 := by
  obtain ⟨K, hK, hKL⟩ := TauCeti.Symbol.hasCompactSpatialSupport_iff.1 hL
  obtain ⟨R, hRK⟩ := hK.isBounded.subset_closedBall (0 : CoordinateSpace n)
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := by positivity
  let b : ContDiffBump (0 : CoordinateSpace n) := ⟨R₀, R₀ + 1, hR₀, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x ξ ↦ ?_⟩
  by_cases hx : x ∈ K
  · have hb1 : b x = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hRK hx)).trans (le_max_left R 1)))
    simp [hb1]
  · simp [hKL x hx ξ]

variable {n m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma kreiss_norm_sq_add_sum_le
    {T₀ : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {Tk : Fin m → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {M : ℝ} (hM : ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 ≤ M)
    (y : Lp V 2 (volume : Measure (CoordinateSpace n))) :
    ‖T₀ y‖ ^ 2 + ∑ k : Fin m, ‖Tk k y‖ ^ 2 ≤ M * ‖y‖ ^ 2 := by
  calc ‖T₀ y‖ ^ 2 + ∑ k : Fin m, ‖Tk k y‖ ^ 2
      ≤ ‖T₀‖ ^ 2 * ‖y‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 * ‖y‖ ^ 2 := add_le_add
        (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T₀.le_opNorm _) 2)
        (Finset.sum_le_sum fun k _ ↦ by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((Tk k).le_opNorm _) 2)
    _ = (‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2) * ‖y‖ ^ 2 := by
        rw [← Finset.sum_mul, ← add_mul]
    _ ≤ M * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)

private lemma kreiss_pair_re_inner_le
    {T₀ : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {Tk : Fin m → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {M : ℝ} (hM : ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 ≤ M)
    (z y : Lp V 2 (volume : Measure (CoordinateSpace n))) :
    2 * (⟪T₀ z, T₀ y⟫_ℂ).re + ∑ k : Fin m, 2 * (⟪Tk k z, Tk k y⟫_ℂ).re ≤
      (‖T₀ y‖ ^ 2 + ∑ k : Fin m, ‖Tk k y‖ ^ 2) + M * ‖z‖ ^ 2 := by
  have hb0 := two_mul_re_inner_le_norm_sq_add_opNorm_sq_mul T₀ z y
  have hbk : ∀ k : Fin m,
      2 * (⟪Tk k z, Tk k y⟫_ℂ).re ≤ ‖Tk k y‖ ^ 2 + ‖Tk k‖ ^ 2 * ‖z‖ ^ 2 :=
    fun k ↦ two_mul_re_inner_le_norm_sq_add_opNorm_sq_mul (Tk k) z y
  have hsum_b := add_le_add hb0 (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hbk k)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_b
  have hmul_le : (‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2) * ‖z‖ ^ 2 ≤ M * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  linarith

private lemma hasDerivWithinAt_kreissQuantizedEnergy
    {A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1}
    {lam : Fin m → TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1}
    {hA₁ : A₁.IsStrictlyHyperbolicWith lam}
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n))
    {T₀ : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {Tk : Fin m → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    (h0_eq : ∀ v : 𝓢(CoordinateSpace n, V),
      ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
        (isUniform_kreissResidualSymbol hφ hφ_supp χ) v).toLp 2 volume = T₀ (v.toLp 2 volume))
    (hk_eq : ∀ (k : Fin m) (v : 𝓢(CoordinateSpace n, V)),
      ((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
        (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
        v).toLp 2 volume = Tk k (v.toLp 2 volume))
    {T : ℝ} {w w' : ℝ → 𝓢(CoordinateSpace n, V)}
    (hw_deriv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ (w r).toLp 2 (volume : Measure (CoordinateSpace n)))
        ((w' τ).toLp 2 volume) (Icc 0 T) τ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun r ↦ kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w r))
      (2 * (⟪T₀ ((w' τ).toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
        ∑ k : Fin m, 2 * (⟪Tk k ((w' τ).toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re)
      (Icc 0 T) τ := by
  have hE_eq : ∀ r : ℝ, kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w r) =
      ‖T₀ ((w r).toLp 2 volume)‖ ^ 2 + ∑ k : Fin m, ‖Tk k ((w r).toLp 2 volume)‖ ^ 2 :=
    fun r ↦ by
      rw [kreissQuantizedEnergy_def, h0_eq]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k])
  have hd0 : HasDerivWithinAt (fun r ↦ ‖T₀ ((w r).toLp 2 volume)‖ ^ 2)
      (2 * (⟪T₀ ((w' τ).toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re) (Icc 0 T) τ :=
    hasDerivWithinAt_norm_sq_complex
      ((T₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hw_deriv τ hτ))
  have hdk : ∀ k : Fin m, HasDerivWithinAt (fun r ↦ ‖Tk k ((w r).toLp 2 volume)‖ ^ 2)
      (2 * (⟪Tk k ((w' τ).toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re) (Icc 0 T) τ :=
    fun k ↦ hasDerivWithinAt_norm_sq_complex
      (((Tk k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hw_deriv τ hτ))
  exact (hd0.fun_add (HasDerivWithinAt.fun_sum fun k _ ↦ hdk k)).congr
    (fun r _ ↦ hE_eq r) (hE_eq τ)

variable [CompleteSpace V]

private lemma norm_sq_toLp_le_of_kreissQuantizedEnergy_gronwall
    {A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1}
    {lam : Fin m → TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1}
    {hA₁ : A₁.IsStrictlyHyperbolicWith lam}
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n))
    {T₀ : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    {Tk : Fin m → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n))}
    (h0_eq : ∀ v : 𝓢(CoordinateSpace n, V),
      ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
        (isUniform_kreissResidualSymbol hφ hφ_supp χ) v).toLp 2 volume = T₀ (v.toLp 2 volume))
    (hk_eq : ∀ (k : Fin m) (v : 𝓢(CoordinateSpace n, V)),
      ((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
        (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
        v).toLp 2 volume = Tk k (v.toLp 2 volume))
    {M K : ℝ} (hM_pos : 0 < M) (hM : ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 ≤ M) (hK : 0 ≤ K)
    {T : ℝ} {w w' : ℝ → 𝓢(CoordinateSpace n, V)} {F : ℝ → ℝ}
    (hw_deriv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ (w r).toLp 2 (volume : Measure (CoordinateSpace n)))
        ((w' τ).toLp 2 volume) (Icc 0 T) τ)
    (hF_nonneg : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ F τ)
    (hF_int : IntegrableOn F (Icc 0 T) volume)
    (hineq : ∀ τ ∈ Icc (0 : ℝ) T,
      2 * (⟪T₀ ((w' τ).toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
        ∑ k : Fin m, 2 * (⟪Tk k ((w' τ).toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re ≤
        K * kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w τ) + M * F τ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖(w t).toLp 2 volume‖ ^ 2 ≤
      ((m : ℝ) + 1) * M * Real.exp (K * t) *
        (‖(w 0).toLp 2 volume‖ ^ 2 + ∫ τ in (0 : ℝ)..t, F τ) := by
  let E_fn : ℝ → ℝ := fun τ ↦ kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w τ)
  have hgron := gronwall_exp_integral_of_hasDerivWithinAt hK
    (fun τ hτ ↦ hasDerivWithinAt_kreissQuantizedEnergy hφ hφ_supp χ h0_eq hk_eq hw_deriv hτ)
    (fun τ hτ ↦ mul_nonneg hM_pos.le (hF_nonneg τ hτ)) (hF_int.const_mul M) hineq ht0 htT
  rw [intervalIntegral.integral_const_mul] at hgron
  have hlow := inv_succ_mul_norm_sq_le_kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w t)
  rw [inv_mul_le_iff₀ (by positivity)] at hlow
  have h0_up : E_fn 0 ≤ M * ‖(w 0).toLp 2 volume‖ ^ 2 := by
    dsimp only [E_fn]
    rw [kreissQuantizedEnergy_def, h0_eq,
      Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k]]
    exact kreiss_norm_sq_add_sum_le hM ((w 0).toLp 2 volume)
  calc ‖(w t).toLp 2 volume‖ ^ 2
      ≤ ((m : ℝ) + 1) * E_fn t := hlow
    _ ≤ ((m : ℝ) + 1) * (Real.exp (K * t) *
          (M * ‖(w 0).toLp 2 volume‖ ^ 2 + M * ∫ τ in (0 : ℝ)..t, F τ)) := by
        refine mul_le_mul_of_nonneg_left (hgron.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add_left h0_up _) (Real.exp_pos _).le
    _ = ((m : ℝ) + 1) * M * Real.exp (K * t) *
          (‖(w 0).toLp 2 volume‖ ^ 2 + ∫ τ in (0 : ℝ)..t, F τ) := by ring

/-- **Strictly hyperbolic `L²` a priori energy estimate**: for every classical order-one symbol `L`
with compact spatial support and spatially localized strictly hyperbolic principal symbol
`ψ(x) i A₁`, solutions on `[0, T]` satisfy
`‖u(t)‖_{L²}² ≤ C₀ e^{K₀ t} (‖u(0)‖_{L²}² + ∫_0^t ‖f(τ)‖_{L²}² dτ)`. -/
theorem exists_strictly_hyperbolic_L2_energy_bound
    (A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (L : ClassicalSymbol n V V 1) (hL : L.toSymbol.HasCompactSpatialSupport)
    (hprinc : L.principal = realSpatialSmul ψ hψ (Complex.I • A₁)) :
    ∃ C₀ K₀ : ℝ, 0 < C₀ ∧ 0 ≤ K₀ ∧
      ∀ {T : ℝ} {u u' f : ℝ → 𝓢(CoordinateSpace n, V)},
        (∀ τ ∈ Icc (0 : ℝ) T, u' τ = L.toSymbol.quantizeUniformCLM hL.isUniform (u τ) + f τ) →
        (∀ τ ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt (fun r ↦ (u r).toLp 2 (volume : Measure (CoordinateSpace n)))
            ((u' τ).toLp 2 volume) (Icc 0 T) τ) →
        IntegrableOn (fun τ ↦ ‖(f τ).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2)
          (Icc 0 T) volume →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ T →
          ‖(u t).toLp 2 volume‖ ^ 2 ≤
            C₀ * Real.exp (K₀ * t) *
              (‖(u 0).toLp 2 volume‖ ^ 2 +
                ∫ τ in (0 : ℝ)..t, ‖(f τ).toLp 2 volume‖ ^ 2) := by
  -- Step 1: Construct cutoff, Calderón–Vaillancourt Kreiss operators, and commutator constants.
  obtain ⟨φ, hφ, hφ_supp, hφL⟩ := exists_spatial_cutoff_one_on_support hL
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨T₀, hT₀⟩ := (kreissResidualSymbol V φ hφ χ).exists_quantizeUniformOrderZeroLp
    (isUniform_kreissResidualSymbol hφ hφ_supp χ)
  choose Tk hTk using fun k : Fin m ↦
    (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).exists_quantizeUniformOrderZeroLp
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
  obtain ⟨C₁, hC₁_0, hC₁⟩ := exists_abs_two_mul_re_kreiss_commutator_le A₁ lam hA₁ hφ hφ_supp χ
    hψ L hL hprinc hφL
  let M : ℝ := max (((m : ℝ) + 1)⁻¹) (‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hleM : ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 ≤ M := le_max_right _ _
  let K₀ : ℝ := ((m : ℝ) + 1) * C₁ + 1
  refine ⟨((m : ℝ) + 1) * M, K₀, mul_pos (by positivity) hM_pos, by positivity,
    fun {T u u' f} heq hderiv hf_int {t} ht0 htT ↦ ?_⟩
  have h0_eq : ∀ v : 𝓢(CoordinateSpace n, V),
      ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
        (isUniform_kreissResidualSymbol hφ hφ_supp χ) v).toLp 2 volume = T₀ (v.toLp 2 volume) :=
    fun v ↦ TauCeti.Symbol.toLp_quantizeUniformCLM_eq_of_ae
      (isUniform_kreissResidualSymbol hφ hφ_supp χ) (hT₀ v)
  have hk_eq : ∀ (k : Fin m) (v : 𝓢(CoordinateSpace n, V)),
      ((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
        (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
        v).toLp 2 volume = Tk k (v.toLp 2 volume) := fun k v ↦
    TauCeti.Symbol.toLp_quantizeUniformCLM_eq_of_ae
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
      (hTk k v)
  -- Step 2: Establish the Kreiss energy differential inequality on `[0, T]`.
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T,
      2 * (⟪T₀ ((u' τ).toLp 2 volume), T₀ ((u τ).toLp 2 volume)⟫_ℂ).re +
        ∑ k : Fin m, 2 * (⟪Tk k ((u' τ).toLp 2 volume), Tk k ((u τ).toLp 2 volume)⟫_ℂ).re ≤
        K₀ * kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (u τ) +
          M * ‖(f τ).toLp 2 volume‖ ^ 2 := fun τ hτ ↦ by
    let E_τ : ℝ := kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (u τ)
    have hE_eq : E_τ =
        ‖T₀ ((u τ).toLp 2 volume)‖ ^ 2 + ∑ k : Fin m, ‖Tk k ((u τ).toLp 2 volume)‖ ^ 2 := by
      dsimp only [E_τ]
      rw [kreissQuantizedEnergy_def, h0_eq]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k])
    have hsplit : (u' τ).toLp 2 (volume : Measure (CoordinateSpace n)) =
        (L.toSymbol.quantizeUniformCLM hL.isUniform (u τ)).toLp 2 volume + (f τ).toLp 2 volume := by
      rw [heq τ hτ]; exact ContinuousLinearMap.map_add (SchwartzMap.toLpCLM ℂ V 2 volume) _ _
    let Lu := L.toSymbol.quantizeUniformCLM hL.isUniform (u τ)
    have hE'_split :
        2 * (⟪T₀ ((u' τ).toLp 2 volume), T₀ ((u τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k ((u' τ).toLp 2 volume), Tk k ((u τ).toLp 2 volume)⟫_ℂ).re =
        2 * ((⟪T₀ (Lu.toLp 2 volume), T₀ ((u τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, (⟪Tk k (Lu.toLp 2 volume), Tk k ((u τ).toLp 2 volume)⟫_ℂ).re) +
        (2 * (⟪T₀ ((f τ).toLp 2 volume), T₀ ((u τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k ((f τ).toLp 2 volume), Tk k ((u τ).toLp 2 volume)⟫_ℂ).re) := by
      simp only [hsplit, map_add, inner_add_left, Complex.add_re, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring
    have hcomm_bd : 2 * ((⟪T₀ (Lu.toLp 2 volume), T₀ ((u τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, (⟪Tk k (Lu.toLp 2 volume), Tk k ((u τ).toLp 2 volume)⟫_ℂ).re) ≤
        ((m : ℝ) + 1) * C₁ * E_τ := by
      have hc := (le_abs_self _).trans (hC₁ (u τ))
      simp only [h0_eq, hk_eq] at hc
      have hcoerc := inv_succ_mul_norm_sq_le_kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (u τ)
      rw [inv_mul_le_iff₀ (by positivity)] at hcoerc
      exact hc.trans (by
        calc C₁ * ‖(u τ).toLp 2 volume‖ ^ 2
            ≤ C₁ * (((m : ℝ) + 1) * E_τ) := mul_le_mul_of_nonneg_left hcoerc hC₁_0
          _ = ((m : ℝ) + 1) * C₁ * E_τ := by ring)
    have hf_bd := kreiss_pair_re_inner_le hleM ((f τ).toLp 2 volume) ((u τ).toLp 2 volume)
    rw [← hE_eq] at hf_bd
    dsimp only [K₀, E_τ] at *; linarith
  -- Step 3: Conclude by the Kreiss Grönwall estimate.
  exact norm_sq_toLp_le_of_kreissQuantizedEnergy_gronwall hφ hφ_supp χ h0_eq hk_eq
    hM_pos hleM (by positivity) hderiv (fun _ _ ↦ sq_nonneg _) hf_int hineq ht0 htT

/-- **Strictly hyperbolic `H^s` (`s ∈ ℝ`) a priori energy estimate**: for every classical order-one
symbol `L` with compact spatial support and spatially localized strictly hyperbolic principal symbol
`ψ(x) i A₁` and every real Sobolev exponent `s ∈ ℝ`, solutions on `[0, T]` satisfy
`‖u(t)‖_{H^s}² ≤ C_s e^{K_s t} (‖u(0)‖_{H^s}² + ∫_0^t ‖f(τ)‖_{H^s}² dτ)` without loss of
derivatives. -/
theorem exists_strictly_hyperbolic_Hs_energy_bound
    (A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (L : ClassicalSymbol n V V 1) (hL : L.toSymbol.HasCompactSpatialSupport)
    (hprinc : L.principal = realSpatialSmul ψ hψ (Complex.I • A₁)) (s : ℝ) :
    ∃ C_s K_s : ℝ, 0 < C_s ∧ 0 ≤ K_s ∧
      ∀ {T : ℝ} {u u' f : ℝ → 𝓢(CoordinateSpace n, V)},
        (∀ τ ∈ Icc (0 : ℝ) T, u' τ = L.toSymbol.quantizeUniformCLM hL.isUniform (u τ) + f τ) →
        (∀ τ ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt
            (fun r ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (u r))
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 (u' τ)) (Icc 0 T) τ) →
        IntegrableOn
          (fun τ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2)
          (Icc 0 T) volume →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ T →
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (u t)‖ ^ 2 ≤
            C_s * Real.exp (K_s * t) *
              (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (u 0)‖ ^ 2 +
                ∫ τ in (0 : ℝ)..t,
                  ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2) := by
  -- Step 1: Construct Kreiss operators and Bessel-potential commutator constants.
  obtain ⟨φ, hφ, hφ_supp, hφL⟩ := exists_spatial_cutoff_one_on_support hL
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨T₀, hT₀⟩ := (kreissResidualSymbol V φ hφ χ).exists_quantizeUniformOrderZeroLp
    (isUniform_kreissResidualSymbol hφ hφ_supp χ)
  choose Tk hTk using fun k : Fin m ↦
    (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).exists_quantizeUniformOrderZeroLp
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
  obtain ⟨C₁, hC₁_0, hC₁⟩ := exists_abs_two_mul_re_kreiss_commutator_le A₁ lam hA₁ hφ hφ_supp χ
    hψ L hL hprinc hφL
  obtain ⟨C_com, _, hC_com⟩ :=
    TauCeti.Symbol.exists_norm_besselPotential_commutator_le s 1 L.toSymbol hL
  let M : ℝ := max (((m : ℝ) + 1)⁻¹) (‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hleM : ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2 ≤ M := le_max_right _ _
  let K_s : ℝ := ((m : ℝ) + 1) * C₁ + 2 + ((m : ℝ) + 1) * M * C_com ^ 2
  refine ⟨((m : ℝ) + 1) * M, K_s, mul_pos (by positivity) hM_pos, by positivity,
    fun {T u u' f} heq hderiv hf_int {t} ht0 htT ↦ ?_⟩
  -- Step 2: Pull back `H^s` curves along the Bessel potential `J^s` into `L²`.
  let Js : 𝓢(CoordinateSpace n, V) →L[ℂ] 𝓢(CoordinateSpace n, V) :=
    (TauCeti.Symbol.besselPotential s).quantizeUniformCLM
      (TauCeti.Symbol.isUniform_besselPotential s)
  let iso_s : H^{s}(CoordinateSpace n, V) →L[ℂ] Lp V 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V s 2).toContinuousLinearEquiv
  have hJs_eq_fm : ∀ v : 𝓢(CoordinateSpace n, V),
      Js v = SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) v := fun v ↦ by
    ext x
    rw [TauCeti.Symbol.quantizeUniformCLM_apply,
      TauCeti.Symbol.quantizeSchwartzValue_besselPotential]
  have hiso_apply : ∀ v : 𝓢(CoordinateSpace n, V),
      iso_s (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) = (Js v).toLp 2 volume := fun v ↦ by
    change (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V s 2)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) = (Js v).toLp 2 volume
    rw [BesselPotentialSpace.toLpₗᵢ_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM, hJs_eq_fm]
  have hnorm_Js : ∀ v : 𝓢(CoordinateSpace n, V),
      ‖(Js v).toLp 2 volume‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 v‖ := fun v ↦ by
    rw [← hiso_apply v]
    exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V s 2).norm_map _
  let w : ℝ → 𝓢(CoordinateSpace n, V) := fun τ ↦ Js (u τ)
  let w' : ℝ → 𝓢(CoordinateSpace n, V) := fun τ ↦ Js (u' τ)
  have hw_deriv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ (w r).toLp 2 (volume : Measure (CoordinateSpace n)))
        ((w' τ).toLp 2 volume) (Icc 0 T) τ := fun τ hτ ↦ by
    have hd := (iso_s.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hderiv τ hτ)
    exact (hd.congr (fun r _ ↦ (hiso_apply (u r)).symm) (hiso_apply (u τ)).symm).congr_deriv
      (hiso_apply (u' τ))
  have h0_eq : ∀ v : 𝓢(CoordinateSpace n, V),
      ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
        (isUniform_kreissResidualSymbol hφ hφ_supp χ) v).toLp 2 volume = T₀ (v.toLp 2 volume) :=
    fun v ↦ TauCeti.Symbol.toLp_quantizeUniformCLM_eq_of_ae
      (isUniform_kreissResidualSymbol hφ hφ_supp χ) (hT₀ v)
  have hk_eq : ∀ (k : Fin m) (v : 𝓢(CoordinateSpace n, V)),
      ((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
        (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
        v).toLp 2 volume = Tk k (v.toLp 2 volume) := fun k v ↦
    TauCeti.Symbol.toLp_quantizeUniformCLM_eq_of_ae
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
      (hTk k v)
  -- Step 3: Split `w' = Op(L) w + [J^s, Op(L)] u + J^s f` and bound each Kreiss pairing term.
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T,
      2 * (⟪T₀ ((w' τ).toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
        ∑ k : Fin m, 2 * (⟪Tk k ((w' τ).toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re ≤
        K_s * kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w τ) +
          M * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2 := fun τ hτ ↦ by
    let E_τ : ℝ := kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w τ)
    have hE_eq : E_τ =
        ‖T₀ ((w τ).toLp 2 volume)‖ ^ 2 + ∑ k : Fin m, ‖Tk k ((w τ).toLp 2 volume)‖ ^ 2 := by
      dsimp only [E_τ]
      rw [kreissQuantizedEnergy_def, h0_eq]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k])
    let com_u := Js (L.toSymbol.quantizeUniformCLM hL.isUniform (u τ)) -
      L.toSymbol.quantizeUniformCLM hL.isUniform (w τ)
    let Lw := L.toSymbol.quantizeUniformCLM hL.isUniform (w τ)
    let Jf := Js (f τ)
    have hw'_eq : w' τ = Lw + com_u + Jf := by
      dsimp only [w', Lw, com_u, Jf, w]
      rw [heq τ hτ, map_add]; abel
    have hw'_lp : (w' τ).toLp 2 (volume : Measure (CoordinateSpace n)) =
        Lw.toLp 2 volume + com_u.toLp 2 volume + Jf.toLp 2 volume := by
      let toLpL := SchwartzMap.toLpCLM ℂ V 2 (volume : Measure (CoordinateSpace n))
      change toLpL (w' τ) = toLpL Lw + toLpL com_u + toLpL Jf
      rw [hw'_eq, map_add, map_add]
    have hE'_split :
        2 * (⟪T₀ ((w' τ).toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k ((w' τ).toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re =
        2 * ((⟪T₀ (Lw.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, (⟪Tk k (Lw.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re) +
        (2 * (⟪T₀ (com_u.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k (com_u.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re) +
        (2 * (⟪T₀ (Jf.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k (Jf.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re) := by
      simp only [hw'_lp, map_add, inner_add_left, Complex.add_re, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring
    have hcoerc := inv_succ_mul_norm_sq_le_kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ (w τ)
    rw [inv_mul_le_iff₀ (by positivity)] at hcoerc
    have hcomm_Lw : 2 * ((⟪T₀ (Lw.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, (⟪Tk k (Lw.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re) ≤
        ((m : ℝ) + 1) * C₁ * E_τ := by
      have hc := (le_abs_self _).trans (hC₁ (w τ))
      simp only [h0_eq, hk_eq] at hc
      exact hc.trans (by
        calc C₁ * ‖(w τ).toLp 2 volume‖ ^ 2
            ≤ C₁ * (((m : ℝ) + 1) * E_τ) := mul_le_mul_of_nonneg_left hcoerc hC₁_0
          _ = ((m : ℝ) + 1) * C₁ * E_τ := by ring)
    have hcom_norm : ‖com_u.toLp 2 volume‖ ^ 2 ≤
        C_com ^ 2 * ‖(w τ).toLp 2 volume‖ ^ 2 := by
      have h1 : ‖com_u.toLp 2 volume‖ ≤
          C_com * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1 - 1) 2 (u τ)‖ := hC_com (u τ)
      rw [add_sub_cancel_right, ← hnorm_Js (u τ)] at h1
      simpa only [mul_pow, w] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcom_pair :
        2 * (⟪T₀ (com_u.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k (com_u.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re ≤
        (1 + ((m : ℝ) + 1) * M * C_com ^ 2) * E_τ := by
      have hp := kreiss_pair_re_inner_le hleM (com_u.toLp 2 volume) ((w τ).toLp 2 volume)
      rw [← hE_eq] at hp
      have h2 : M * ‖com_u.toLp 2 volume‖ ^ 2 ≤ ((m : ℝ) + 1) * M * C_com ^ 2 * E_τ := by
        calc M * ‖com_u.toLp 2 volume‖ ^ 2
            ≤ M * (C_com ^ 2 * ‖(w τ).toLp 2 volume‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcom_norm hM_pos.le
          _ ≤ M * (C_com ^ 2 * (((m : ℝ) + 1) * E_τ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcoerc (sq_nonneg _)) hM_pos.le
          _ = ((m : ℝ) + 1) * M * C_com ^ 2 * E_τ := by ring
      linarith
    have hJf_pair :
        2 * (⟪T₀ (Jf.toLp 2 volume), T₀ ((w τ).toLp 2 volume)⟫_ℂ).re +
          ∑ k : Fin m, 2 * (⟪Tk k (Jf.toLp 2 volume), Tk k ((w τ).toLp 2 volume)⟫_ℂ).re ≤
        E_τ + M * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2 := by
      have hp := kreiss_pair_re_inner_le hleM (Jf.toLp 2 volume) ((w τ).toLp 2 volume)
      rw [← hE_eq] at hp
      simpa only [Jf, hnorm_Js (f τ)] using hp
    dsimp only [K_s, E_τ] at *; linarith
  -- Step 4: Apply the Kreiss Grönwall estimate to `w` and transfer back via `‖w‖_{L²} = ‖u‖_{H^s}`.
  have hgron := norm_sq_toLp_le_of_kreissQuantizedEnergy_gronwall hφ hφ_supp χ h0_eq hk_eq
    hM_pos hleM (by positivity) hw_deriv (fun _ _ ↦ sq_nonneg _) hf_int hineq ht0 htT
  simpa only [w, hnorm_Js] using hgron

/-- **Strictly hyperbolic `H^s` Cauchy uniqueness**: if `u'(t) = Op(L)(u(t))` on `[0, T]` with
`t ↦ u(t)` differentiable within `[0, T]` in `H^s(ℝⁿ; V)` and `u(0) = 0`, then `u(t) = 0` for all
`t ∈ [0, T]`. -/
theorem eq_zero_of_strictly_hyperbolic_Hs_cauchy
    (A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → TauCeti.HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (L : ClassicalSymbol n V V 1) (hL : L.toSymbol.HasCompactSpatialSupport)
    (hprinc : L.principal = realSpatialSmul ψ hψ (Complex.I • A₁)) (s : ℝ)
    {T : ℝ} {u u' : ℝ → 𝓢(CoordinateSpace n, V)}
    (heq : ∀ τ ∈ Icc (0 : ℝ) T, u' τ = L.toSymbol.quantizeUniformCLM hL.isUniform (u τ))
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt
        (fun r ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (u r))
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 (u' τ)) (Icc 0 T) τ)
    (hu0 : u 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) : u t = 0 := by
  obtain ⟨C_s, K_s, _, _, hbd_fn⟩ :=
    exists_strictly_hyperbolic_Hs_energy_bound A₁ lam hA₁ hψ L hL hprinc s
  have hbd := hbd_fn (f := fun _ ↦ 0) (fun τ hτ ↦ by simp [heq τ hτ]) hderiv (by simp) ht0 htT
  simp only [hu0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, add_zero, mul_zero] at hbd
  have hHs0 : SchwartzMap.toBesselPotentialSpaceCLM s 2 (u t) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hbd (sq_nonneg _)))
  have hJs_lp : (SchwartzMap.fourierMultiplierCLM V
      (fun ζ : CoordinateSpace n ↦
        (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (u t)).toLp 2 volume = 0 := by
    rw [← SchwartzMap.toLp_toBesselPotentialSpaceCLM, hHs0, BesselPotentialSpace.toLp_zero]
  have hJs0 : SchwartzMap.fourierMultiplierCLM V
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (u t) = 0 :=
    SchwartzMap.injective_toLp 2 volume
      (hJs_lp.trans (map_zero (SchwartzMap.toLpCLM ℂ V 2 volume)).symm)
  have hinv := SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg
    (-s) (u t)
  simp only [neg_div, neg_neg] at hinv
  rw [← hinv, hJs0, map_zero]

end StrictlyHyperbolicEvolution

/-! ### Non-vacuity check and self-adjoint commutator sharpness counterexample -/

section EvolutionSharpness

/-- Internal non-vacuity check for `exists_strictly_hyperbolic_Hs_energy_bound`: on
`CoordinateSpace 1` with fiber `EuclideanSpace ℂ (Fin 2)`, there exist a strictly hyperbolic
non-skew-adjoint principal symbol `A₁`, a compactly supported classical symbol `L` with
`L.principal = ψ(x) i A₁` not skew-adjoint, and a nonzero Schwartz evolution satisfying all
hypotheses at every `s ∈ ℝ`. -/
private theorem exists_active_strictly_hyperbolic_Hs_evolution_witness (s : ℝ) :
    ∃ (A₁ : TauCeti.HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1)
          (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1)
      (lam : Fin 2 → TauCeti.HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ 1)
      (_ : A₁.IsStrictlyHyperbolicWith lam)
      (ψ : CoordinateSpace 1 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (L : ClassicalSymbol 1 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1)
      (hL : L.toSymbol.HasCompactSpatialSupport),
      L.principal = realSpatialSmul ψ hψ (Complex.I • A₁) ∧
      ¬L.principal.IsSkewAdjoint ∧
      ∃ u u' f : ℝ → 𝓢(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)),
        u 1 ≠ 0 ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, u' τ = L.toSymbol.quantizeUniformCLM hL.isUniform (u τ) + f τ) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt
            (fun r ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (u r))
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 (u' τ)) (Icc 0 1) τ) ∧
        IntegrableOn
          (fun τ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2)
          (Icc 0 1) volume := by
  let A₁ := upperTriangularHyperbolicSymbol (CoordinateSpace 1) (CoordinateSpace 1)
  let lam := upperTriangularRoots (CoordinateSpace 1) (CoordinateSpace 1)
  have hA₁ := isStrictlyHyperbolicWith_upperTriangularHyperbolicSymbol
    (CoordinateSpace 1) (CoordinateSpace 1)
  let b : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb_zero : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  let χ : FrequencyCutoff (CoordinateSpace 1) := default
  let L : ClassicalSymbol 1 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1 :=
    ClassicalSymbol.ofHomogeneous χ (realSpatialSmul b b.contDiff (Complex.I • A₁))
  have hL_supp : L.toSymbol.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKb⟩ := exists_compact_iff_hasCompactSupport.2 b.hasCompactSupport
    exact TauCeti.Symbol.hasCompactSpatialSupport_iff.2
      ⟨K, hK, fun x hx ξ ↦ by simp [L, hKb x hx]⟩
  have hprinc : L.principal = realSpatialSmul b b.contDiff (Complex.I • A₁) :=
    ClassicalSymbol.principal_ofHomogeneous χ _
  have hnot_skew : ¬L.principal.IsSkewAdjoint := by
    rw [hprinc, isSkewAdjoint_iff_re_inner_eq_zero]
    intro h
    let ξ₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
    have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀]
    let v : EuclideanSpace ℂ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 Complex.I
    have hv0 : v 0 = 1 := by simp [v]
    have hv1 : v 1 = Complex.I := by simp [v]
    have hval := h 0 ξ₀ v
    rw [coefficient_realSpatialSmul, hb_zero, one_smul] at hval
    let w := (Complex.I • A₁).coefficient (0, ξ₀) v
    have hw0 : w 0 = Complex.I * (1 + Complex.I) := by
      change Complex.I * (A₁.coefficient (0, ξ₀) v 0) = _
      simp [A₁, hv0, hv1, hξ₀]
    have hw1 : w 1 = Complex.I * (-Complex.I) := by
      change Complex.I * (A₁.coefficient (0, ξ₀) v 1) = _
      simp [A₁, hv1, hξ₀]
    have hinner : ⟪w, v⟫_ℂ = -1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, hv0, hv1, hw0, hw1, map_mul, map_add, map_neg,
        Complex.conj_I, map_one]
      linear_combination (1 - Complex.I) * Complex.I_sq
    change (⟪w, v⟫_ℂ).re = 0 at hval
    rw [hinner, Complex.neg_re, Complex.one_re] at hval
    linarith
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let scale_e₀ : ℝ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let φ_sch : 𝓢(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
    (b.hasCompactSupport.comp_left (map_zero scale_e₀)).toSchwartzMap
      (scale_e₀.contDiff.comp b.contDiff)
  have hφ_ne : φ_sch ≠ 0 := fun h0 ↦ by
    have hval : φ_sch 0 0 = 0 := by simp [h0]
    have hfun : φ_sch 0 = scale_e₀ (b 0) := HasCompactSupport.toSchwartzMap_toFun _ _ 0
    rw [hfun, hb_zero] at hval
    simp [scale_e₀, e₀] at hval
  let u : ℝ → 𝓢(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) := fun τ ↦ (τ : ℂ) • φ_sch
  let u' : ℝ → 𝓢(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) := fun _ ↦ φ_sch
  let f : ℝ → 𝓢(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
    fun τ ↦ φ_sch - L.toSymbol.quantizeUniformCLM hL_supp.isUniform (u τ)
  let H_vec : H^{s}(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
    SchwartzMap.toBesselPotentialSpaceCLM s 2 φ_sch
  let scale_H : ℝ →L[ℝ] H^{s}(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight H_vec
  have hu_Hs : ∀ r : ℝ, SchwartzMap.toBesselPotentialSpaceCLM s 2 (u r) = scale_H r := fun r ↦ by
    dsimp only [u, scale_H, H_vec]
    rw [ContinuousLinearMap.map_smul (SchwartzMap.toBesselPotentialSpaceCLM s 2),
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
  refine ⟨A₁, lam, hA₁, b, b.contDiff, L, hL_supp, hprinc, hnot_skew, u, u', f, ?_, ?_, ?_, ?_⟩
  · simpa [u] using hφ_ne
  · intro τ _; simp [u', f]
  · intro τ _
    have hd : HasDerivWithinAt scale_H (scale_H 1) (Icc 0 1) τ := by
      simpa using scale_H.hasFDerivAt.hasDerivAt.hasDerivWithinAt
    have hd1 : scale_H 1 = SchwartzMap.toBesselPotentialSpaceCLM s 2 (u' τ) := by
      simp [scale_H, H_vec, u']
    exact (hd.congr (fun r _ ↦ hu_Hs r) (hu_Hs τ)).congr_deriv hd1
  · have hcont : Continuous fun τ : ℝ ↦
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2 := by
      let Lφ_Hs : H^{s}(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
        SchwartzMap.toBesselPotentialSpaceCLM s 2
          (L.toSymbol.quantizeUniformCLM hL_supp.isUniform φ_sch)
      let scale_Lφ : ℝ →L[ℝ] H^{s}(CoordinateSpace 1, EuclideanSpace ℂ (Fin 2)) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight Lφ_Hs
      have hf_Hs : ∀ τ : ℝ, SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ) =
          H_vec - scale_Lφ τ := fun τ ↦ by
        dsimp only [f, u, H_vec, scale_Lφ, Lφ_Hs]
        rw [map_sub, ContinuousLinearMap.map_smul (L.toSymbol.quantizeUniformCLM hL_supp.isUniform),
          ContinuousLinearMap.map_smul (SchwartzMap.toBesselPotentialSpaceCLM s 2),
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
      have hfn_eq : (fun τ : ℝ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (f τ)‖ ^ 2) =
          fun τ : ℝ ↦ ‖H_vec - scale_Lφ τ‖ ^ 2 := funext fun τ ↦ by rw [hf_Hs τ]
      rw [hfn_eq]
      exact ((continuous_const.sub scale_Lφ.continuous).norm).pow 2
    exact hcont.continuousOn.integrableOn_Icc

/-- **Self-adjoint principal symbol commutator sharpness**: on `CoordinateSpace 1`, a compactly
supported classical symbol of order `1` whose principal symbol is self-adjoint
(`b(x) (-i)(i ⟪ξ, e₀⟫) = b(x) ⟪ξ, e₀⟫`) fails the order-zero `L²` commutator bound
`∃ C₀ ≥ 0, ∀ u, |2 Re ∫ ⟪Op(L) u, u⟫| ≤ C₀ ‖u‖_{L²}²`. -/
theorem exists_selfAdjoint_unbounded_L2_commutator :
    ∃ (L : ClassicalSymbol 1 ℂ ℂ 1),
      L.toSymbol.HasCompactSpatialSupport ∧
      L.principal.IsSelfAdjoint ∧
      ¬ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : 𝓢(CoordinateSpace 1, ℂ),
        |2 * (∫ x, ⟪quantizeSchwartzValue L.toSymbol.coefficient u x, u x⟫_ℂ).re| ≤
          C₀ * ‖u.toLp 2 volume‖ ^ 2 := by
  -- Step 1: Build the self-adjoint cutoff symbol `L` and assume an `L²` commutator bound `C₀`.
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let b : ContDiffBump (0 : CoordinateSpace 1) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : FrequencyCutoff (CoordinateSpace 1) := default
  let P₁ : TauCeti.HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ 1 :=
    realSpatialSmul b b.contDiff
      ((-Complex.I) • advectionSymbol (CoordinateSpace 1) ℂ e₀)
  let L : ClassicalSymbol 1 ℂ ℂ 1 := ClassicalSymbol.ofHomogeneous χ P₁
  have hL_supp : L.toSymbol.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKb⟩ := exists_compact_iff_hasCompactSupport.2 b.hasCompactSupport
    exact TauCeti.Symbol.hasCompactSpatialSupport_iff.2
      ⟨K, hK, fun x hx ξ ↦ by simp [L, P₁, hKb x hx]⟩
  have hP₁_sa : L.principal.IsSelfAdjoint := by
    rw [ClassicalSymbol.principal_ofHomogeneous]
    have h1 : ((-Complex.I) • advectionSymbol (CoordinateSpace 1) ℂ e₀).IsSelfAdjoint := by
      rw [neg_smul, ← smul_neg, isSelfAdjoint_I_smul_iff]
      exact (isSkewAdjoint_advectionSymbol (CoordinateSpace 1) ℂ e₀).neg
    exact h1.realSpatialSmul b b.contDiff
  refine ⟨L, hL_supp, hP₁_sa, ?_⟩
  rintro ⟨C₀, _, hbd⟩
  -- Step 2: Isolate the low-frequency compactly supported remainder `r_diff ∈ S⁰`.
  let diff_fn : CoordinateSpace 1 × CoordinateSpace 1 → ℂ →L[ℂ] ℂ := fun p ↦
    (((b p.1 * (χ p.2 - 1) * ⟪p.2, e₀⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  have hdiff_smooth : ContDiff ℝ ∞ diff_fn :=
    ((Complex.ofRealCLM.contDiff.comp
      (((b.contDiff.comp contDiff_fst).mul
        ((χ.contDiff.comp contDiff_snd).sub contDiff_const)).mul
        (contDiff_snd.inner ℝ contDiff_const))).smul contDiff_const)
  let r_diff : TauCeti.Symbol 1 ℂ ℂ 0 :=
    TauCeti.Symbol.ofBoundedFrequencySupport diff_fn hdiff_smooth 2 fun x ξ hξ ↦ by
      simp [diff_fn, χ.apply_eq_one_of_two_le_norm hξ]
  have hr_diff_supp : r_diff.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKb⟩ := exists_compact_iff_hasCompactSupport.2 b.hasCompactSupport
    exact TauCeti.Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      simp [r_diff, diff_fn, hKb x hx]⟩
  obtain ⟨Cr, _, hCr⟩ :=
    hr_diff_supp.isUniform.exists_abs_re_integral_inner_quantize_order_zero_le
  -- Step 3: Form the high-frequency oscillatory wavepacket family `u_k(x) = exp(i ⟪x, k e₀⟫) φ(x)`.
  let b_f : ContDiffBump (0 : CoordinateSpace 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓢(CoordinateSpace 1, ℂ) :=
    (b_f.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b_f.contDiff)
  have hφ_apply : ∀ x, φ x = (b_f x : ℂ) := fun x ↦ HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hv : φ 0 = 0 := by simp [h0]
    rw [hφ_apply, Complex.ofReal_eq_zero] at hv
    linarith [b_f.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  have hφ_pos : 0 < ‖φ.toLp 2 volume‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 ↦ hφ_ne (SchwartzMap.injective_toLp 2 volume
      (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)).symm))) 2
  let u : ℝ → 𝓢(CoordinateSpace 1, ℂ) := fun k ↦ φ.cutoffExponential 1 (k • e₀) 1
  have hu_apply : ∀ k x, u k x = Complex.exp (⟪x, k • e₀⟫ * Complex.I) * φ x := fun k x ↦ by
    rw [SchwartzMap.cutoffExponential_apply φ one_ne_zero (k • e₀) (1 : ℂ) x]; simp
  have hu_L2 : ∀ k, ‖(u k).toLp 2 volume‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(u k).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with x h₁ h₂
    rw [h₁, h₂, hu_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hderiv_uk : ∀ (k : ℝ) (x : CoordinateSpace 1),
      -Complex.I • ∂_{e₀} (u k) x =
        (k : ℂ) * u k x - Complex.I * (Complex.exp (⟪x, k • e₀⟫ * Complex.I) * ∂_{e₀} φ x) :=
    fun k x ↦ by
      set g : CoordinateSpace 1 → ℂ := fun y ↦ Complex.exp (⟪y, k • e₀⟫ * Complex.I)
      have h_lin : HasDerivAt (fun t : ℝ ↦ (⟪x + t • e₀, k • e₀⟫ : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) 0 := by
        have heq_fn : (fun t : ℝ ↦ (⟪x + t • e₀, k • e₀⟫ : ℂ) * Complex.I) =
            fun t : ℝ ↦ (⟪x, k • e₀⟫ : ℂ) * Complex.I + (t : ℂ) * ((k : ℂ) * Complex.I) := by
          funext t
          rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
          push_cast; ring
        rw [heq_fn]
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_id 0)).mul_const ((k : ℂ) * Complex.I)).const_add
            ((⟪x, k • e₀⟫ : ℂ) * Complex.I)
      have hd_g : HasDerivAt (fun t : ℝ ↦ g (x + t • e₀)) (g x * ((k : ℂ) * Complex.I)) 0 := by
        simpa [g] using h_lin.cexp
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • e₀) e₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x
      have hd_φ : HasDerivAt (fun t : ℝ ↦ φ (x + t • e₀)) (∂_{e₀} φ x) 0 := by
        have hc := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
          φ.differentiableAt.hasFDerivAt hline
        simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hc
      have hd_uk : HasDerivAt (fun t : ℝ ↦ u k (x + t • e₀)) (∂_{e₀} (u k) x) 0 := by
        have hc := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
          (u k).differentiableAt.hasFDerivAt hline
        simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hc
      have hd_prod : HasDerivAt (fun t : ℝ ↦ g (x + t • e₀) * φ (x + t • e₀))
          (g x * ((k : ℂ) * Complex.I) * φ x + g x * ∂_{e₀} φ x) 0 := by
        have hm := hd_g.mul hd_φ
        rw [zero_smul, add_zero] at hm
        exact hm
      have heq_deriv : ∂_{e₀} (u k) x =
          g x * ((k : ℂ) * Complex.I) * φ x + g x * ∂_{e₀} φ x :=
        hd_uk.unique (hd_prod.congr_of_eventuallyEq (.of_forall fun t ↦ by
          dsimp only [g]; exact hu_apply k (x + t • e₀)))
      rw [heq_deriv, hu_apply]
      dsimp only [g, smul_eq_mul]
      linear_combination -(Complex.exp (↑⟪x, k • e₀⟫ * Complex.I) * ↑k * φ x) * Complex.I_sq
  -- Step 4: Evaluate the quadratic form along `u k` and derive a contradiction for large `k`.
  have hpoint_split : ∀ (k : ℝ) (x : CoordinateSpace 1),
      ⟪quantizeSchwartzValue L.toSymbol.coefficient (u k) x, u k x⟫_ℂ =
        ⟪-Complex.I • ∂_{e₀} (u k) x, u k x⟫_ℂ +
          ⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ := fun k x ↦ by
    rcases le_or_gt 1 ‖x‖ with hx1 | hx1
    · have hφ0 : φ x = 0 := by
        rw [hφ_apply, b_f.zero_of_le_dist (by simpa [b_f] using hx1), Complex.ofReal_zero]
      have huk0 : u k x = 0 := by rw [hu_apply, hφ0, mul_zero]
      simp [huk0]
    · have hbx1 : b x = 1 := b.one_of_mem_closedBall
        (mem_closedBall_zero_iff.2 (by linarith : ‖x‖ ≤ 2))
      let r_diff_1 : TauCeti.Symbol 1 ℂ ℂ 1 := TauCeti.Symbol.inclusion zero_le_one r_diff
      have hsym_eq : ∀ ξ : CoordinateSpace 1,
          L.toSymbol.coefficient (x, ξ) =
            ((TauCeti.Symbol.ofInner (V := ℂ) e₀) + r_diff_1).coefficient (x, ξ) :=
        fun ξ ↦ by
          rw [TauCeti.Symbol.coefficient_add, Pi.add_apply]
          dsimp only [r_diff_1]
          rw [TauCeti.Symbol.coefficient_inclusion]
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp [L, r_diff, diff_fn, TauCeti.Symbol.coefficient_ofBoundedFrequencySupport,
              TauCeti.Symbol.coefficient_ofInner]
          · apply ContinuousLinearMap.ext; intro w
            simp only [L, P₁, ClassicalSymbol.toSymbol_ofHomogeneous, coefficient_cutoffSymbol,
              coefficient_realSpatialSmul, TauCeti.HomogeneousSymbol.coefficient_smul,
              Pi.smul_apply, coefficient_advectionSymbol_of_ne_zero e₀ x hξ, r_diff,
              TauCeti.Symbol.coefficient_ofBoundedFrequencySupport, diff_fn,
              TauCeti.Symbol.coefficient_ofInner, add_apply, smul_apply,
              ContinuousLinearMap.id_apply, hbx1, one_smul, one_mul, smul_eq_mul,
              ← Complex.coe_smul]
            push_cast
            linear_combination -((χ ξ : ℂ) * (⟪ξ, e₀⟫ : ℂ) * w) * Complex.I_sq
      obtain ⟨C₁, -, hC₁_sl⟩ :=
        (TauCeti.Symbol.ofInner (V := ℂ) e₀).exists_bound_coefficient_slice x
      obtain ⟨C₂, -, hC₂_sl⟩ := r_diff_1.exists_bound_coefficient_slice x
      have hsum_coeff : ((TauCeti.Symbol.ofInner (V := ℂ) e₀) + r_diff_1).coefficient =
          (TauCeti.Symbol.ofInner (V := ℂ) e₀).coefficient + r_diff_1.coefficient :=
        TauCeti.Symbol.coefficient_add _ _
      rw [quantizeSchwartzValue_congr_left hsym_eq (u k), hsum_coeff,
        quantizeSchwartzValue_add_left
          ((TauCeti.Symbol.ofInner (V := ℂ) e₀).continuous_coefficient_slice x).aestronglyMeasurable
          hC₁_sl (r_diff_1.continuous_coefficient_slice x).aestronglyMeasurable hC₂_sl (u k),
        TauCeti.Symbol.quantizeSchwartzValue_ofInner e₀ (u k) x]
      dsimp only [r_diff_1]
      rw [TauCeti.Symbol.coefficient_inclusion, inner_add_left]
  have hre_deriv : ∀ (k : ℝ) (x : CoordinateSpace 1),
      (⟪-Complex.I • ∂_{e₀} (u k) x, u k x⟫_ℂ).re =
        k * ‖φ x‖ ^ 2 + (Complex.I * ⟪∂_{e₀} φ x, φ x⟫_ℂ).re := fun k x ↦ by
    rw [hderiv_uk k x]
    have hexp_conj : starRingEnd ℂ (Complex.exp ((⟪x, k • e₀⟫ : ℂ) * Complex.I)) *
        Complex.exp ((⟪x, k • e₀⟫ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    have h1 : ⟪(k : ℂ) * u k x - Complex.I * (Complex.exp (⟪x, k • e₀⟫ * Complex.I) * ∂_{e₀} φ x),
        u k x⟫_ℂ =
        (k : ℂ) * ⟪u k x, u k x⟫_ℂ + Complex.I * ⟪∂_{e₀} φ x, φ x⟫_ℂ := by
      rw [inner_sub_left, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
        RCLike.inner_apply, hu_apply]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination (Complex.I * (starRingEnd ℂ) (∂_{e₀} φ x) * φ x) * hexp_conj
    rw [h1, Complex.add_re, inner_self_eq_norm_sq_to_K]
    have hnorm_uk : ‖u k x‖ = ‖φ x‖ := by
      rw [hu_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_uk]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  let D_φ : ℝ := ∫ x, (Complex.I * ⟪∂_{e₀} φ x, φ x⟫_ℂ).re
  have hint_φ_sq : Integrable (fun x : CoordinateSpace 1 ↦ ‖φ x‖ ^ 2) volume := by
    simpa using φ.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hint_D : Integrable (fun x : CoordinateSpace 1 ↦
      (Complex.I * ⟪∂_{e₀} φ x, φ x⟫_ℂ).re) volume := by
    have h_inner_int := (L2.integrable_inner (𝕜 := ℂ) ((∂_{e₀} φ).toLp 2 volume)
      (φ.toLp 2 volume)).congr (by
        filter_upwards [(∂_{e₀} φ).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with x h₁ h₂
        rw [h₁, h₂])
    exact Complex.reCLM.integrable_comp (h_inner_int.const_mul Complex.I)
  have hint_r_c : ∀ k : ℝ,
      Integrable (fun x : CoordinateSpace 1 ↦
        ⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ) volume := fun k ↦ by
    let ruk := r_diff.quantizeUniformCLM hr_diff_supp.isUniform (u k)
    exact (L2.integrable_inner (𝕜 := ℂ) (ruk.toLp 2 volume)
      ((u k).toLp 2 volume)).congr (by
        filter_upwards [ruk.coeFn_toLp 2 volume, (u k).coeFn_toLp 2 volume] with x h₁ h₂
        rw [h₁, h₂, TauCeti.Symbol.quantizeUniformCLM_apply])
  have hint_r : ∀ k : ℝ,
      Integrable (fun x : CoordinateSpace 1 ↦
        (⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ).re) volume :=
    fun k ↦ Complex.reCLM.integrable_comp (hint_r_c k)
  have hint_L : ∀ k : ℝ,
      (∫ x, ⟪quantizeSchwartzValue L.toSymbol.coefficient (u k) x, u k x⟫_ℂ).re =
        k * ‖φ.toLp 2 volume‖ ^ 2 + D_φ +
          (∫ x, ⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ).re := fun k ↦ by
    let Luk := L.toSymbol.quantizeUniformCLM hL_supp.isUniform (u k)
    have hL_in : Integrable (fun x : CoordinateSpace 1 ↦
        ⟪quantizeSchwartzValue L.toSymbol.coefficient (u k) x, u k x⟫_ℂ) volume :=
      (L2.integrable_inner (𝕜 := ℂ) (Luk.toLp 2 volume)
        ((u k).toLp 2 volume)).congr (by
          filter_upwards [Luk.coeFn_toLp 2 volume, (u k).coeFn_toLp 2 volume] with x h₁ h₂
          rw [h₁, h₂, TauCeti.Symbol.quantizeUniformCLM_apply])
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hL_in]
    simp only [Complex.reCLM_apply]
    have hcongr : (fun x ↦ (⟪quantizeSchwartzValue L.toSymbol.coefficient (u k) x, u k x⟫_ℂ).re) =
        fun x ↦ (k * ‖φ x‖ ^ 2 + (Complex.I * ⟪∂_{e₀} φ x, φ x⟫_ℂ).re) +
          (⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ).re := by
      funext x; rw [hpoint_split k x, Complex.add_re, hre_deriv k x]
    have hsum1 := integral_add ((hint_φ_sq.const_mul k).add hint_D) (hint_r k)
    have hsum2 := integral_add (hint_φ_sq.const_mul k) hint_D
    dsimp only [Pi.add_apply] at hsum1 hsum2
    rw [hcongr, hsum1, hsum2, integral_const_mul]
    have hnorm_eq : ∫ x, ‖φ x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 :=
      (φ.memLp 2 volume).norm_toLp_sq.symm
    have hr_re : ∫ x, (⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ).re =
        (∫ x, ⟪quantizeSchwartzValue r_diff.coefficient (u k) x, u k x⟫_ℂ).re := by
      simpa [Function.comp_def] using (Complex.reCLM.integral_comp_comm (hint_r_c k))
    rw [hnorm_eq, hr_re]
  let M_φ : ℝ := ‖φ.toLp 2 volume‖ ^ 2
  let k_bad : ℝ := (C₀ * M_φ + 2 * |D_φ| + 2 * Cr * M_φ + 1) / (2 * M_φ)
  have h_test := (le_abs_self _).trans (hbd (u k_bad))
  rw [hint_L k_bad, hu_L2 k_bad] at h_test
  have hr_bad : -(∫ x, ⟪quantizeSchwartzValue r_diff.coefficient (u k_bad) x, u k_bad x⟫_ℂ).re ≤
      Cr * M_φ := by
    have h1 := (neg_le_abs _).trans (hCr (u k_bad))
    simpa [hu_L2 k_bad, M_φ] using h1
  have hD_bad : -D_φ ≤ |D_φ| := neg_le_abs D_φ
  have hk_eq : 2 * k_bad * M_φ = C₀ * M_φ + 2 * |D_φ| + 2 * Cr * M_φ + 1 := by
    dsimp only [k_bad]
    have h2M : 2 * M_φ ≠ 0 := mul_ne_zero two_ne_zero (by positivity : 0 < M_φ).ne'
    calc 2 * ((C₀ * M_φ + 2 * |D_φ| + 2 * Cr * M_φ + 1) / (2 * M_φ)) * M_φ
        = ((C₀ * M_φ + 2 * |D_φ| + 2 * Cr * M_φ + 1) / (2 * M_φ)) * (2 * M_φ) := by ring
      _ = C₀ * M_φ + 2 * |D_φ| + 2 * Cr * M_φ + 1 := div_mul_cancel₀ _ h2M
  dsimp only [M_φ] at hk_eq hr_bad h_test
  linarith

end EvolutionSharpness

end HomogeneousSymbol

end PaperLib
