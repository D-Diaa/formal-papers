/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.IsometricNesting
public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.PiecewiseRankOne

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# De Branges Chain Ordering, Paley-Wiener Scaling, and Rank-One Staircase Systems

This module completes the finite-interval de Branges–Remling chain ordering theory for canonical
systems on `[a, b]` and pairs it with concrete textbook instantiations:

1. **Full chain ordering**: Characterization of strict contraction (`∃ F, ‖ι F‖ < ‖F‖`) by
   indivisibility around the intermediate endpoint (`IsIndivisibleAround H a x₂ x₁`), together with
   the complete contractive/isometric/strict-contractive/injective/transitive ordering theorem.
2. **General-$L > 0$ Paley–Wiener spaces**: Kernel triviality and unitary equivalence of the Weyl
   transform for the constant identity Hamiltonian `H ≡ 1` on `[0, L]`, scaling unitary equivalence
   `PW_L ≃ₗᵢ[ℂ] PW_1`, isometric nesting `PW_{L₁} ⊆ PW_{L₂}`, reproducing kernel formula, and
   general-$L$ Whittaker–Shannon sampling.
3. **Piecewise rank-one alternating canonical systems and Christoffel–Darboux spaces**: Explicit
   Hamiltonian staircase `alternatingRankOneHamiltonian` exhibiting isometric jumps at integer
   nodes and strict contraction inside each open rank-one step, two-step polynomial spaces
   `ℋ(1 - i x z)` and `ℋ(1 - z^2 - i z)`, and exact-dimension Christoffel–Darboux spaces.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.DeBranges.deBrangesSpaceCongr`: Linear isometric equivalence between de Branges spaces
  associated to pointwise-equal Hermite–Biehler functions.
* `PaperLib.DeBranges.scalePWEquiv`: Unitary scaling equivalence from `ℋ(e^{-i L z})` (`L > 0`)
  onto `ℋ(e^{-i z})`.
* `PaperLib.CanonicalSystem.paleyWienerWeylUnitary`: Unitary Weyl transform from
  `L²([0, L], dx/π; ℂ²)` onto `ℋ(e^{-i L z})`.
* `PaperLib.CanonicalSystem.alternatingRankOneHamiltonian`: Piecewise-constant alternating
  rank-one projection Hamiltonian taking `angleProj 0` on `[2k, 2k+1)` and `angleProj (π/2)` on
  `[2k+1, 2k+2)`.

## Main results

* `PaperLib.CanonicalSystem.deBrangesSpace_strictly_contractive_iff`: Equivalence between strict
  contraction of `ℋ(E(x₁)) → ℋ(E(x₂))` and `IsIndivisibleAround H a x₂ x₁`.
* `PaperLib.CanonicalSystem.deBrangesSpace_chain_ordering`: Combined contractive, isometric,
  strict-contractive, injective, and transitive chain ordering theorem for canonical systems.
* `PaperLib.CanonicalSystem.ker_weylTransform_const_one`,
  `PaperLib.CanonicalSystem.isIsometricSubspace_const_one`: Trivial kernel and isometric nesting
  for constant identity Hamiltonians.
* `PaperLib.DeBranges.deBrangesKernel_exp_neg_mul`, `PaperLib.DeBranges.hasSum_expNegMul_sampling`:
  Reproducing kernel and Whittaker–Shannon sampling expansion in `ℋ(e^{-i L z})`.
* `PaperLib.CanonicalSystem.deBrangesSpace_alternating_isometric_nat`,
  `PaperLib.CanonicalSystem.deBrangesSpace_alternating_strictly_contractive`: Isometric integer
  nesting and strict interior contraction for `alternatingRankOneHamiltonian`.
* `PaperLib.DeBranges.finrank_deBrangesSpace_christoffelDarboux_const_one`: Exact dimension `m`
  for the Legendre-weight Christoffel–Darboux de Branges spaces on `(0, 1)`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice-Hall, Englewood Cliffs, NJ, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70,
  De Gruyter, Berlin, 2018.
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

open CanonicalSystem

namespace PaperLib

namespace DeBranges

public section

/-- Linear isometric equivalence between de Branges spaces associated with pointwise-equal
Hermite–Biehler functions. -/
noncomputable def deBrangesSpaceCongr {E₁ E₂ : ℂ → ℂ} (h : ∀ z : ℂ, E₁ z = E₂ z)
    (hE₁ : IsHermiteBiehler E₁) (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0)
    (hE₂ : IsHermiteBiehler E₂) (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) :
    DeBrangesSpace hE₁ hE₁0 ≃ₗᵢ[ℂ] DeBrangesSpace hE₂ hE₂0 := by
  have hEq : E₁ = E₂ := funext h
  subst hEq
  exact LinearIsometryEquiv.refl ℂ _

/-- Pointwise evaluation of the congruence equivalence `deBrangesSpaceCongr`. -/
@[simp]
theorem deBrangesSpaceCongr_apply {E₁ E₂ : ℂ → ℂ} (h : ∀ z : ℂ, E₁ z = E₂ z)
    (hE₁ : IsHermiteBiehler E₁) (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0)
    (hE₂ : IsHermiteBiehler E₂) (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0)
    (F : DeBrangesSpace hE₁ hE₁0) (z : ℂ) :
    deBrangesSpaceCongr h hE₁ hE₁0 hE₂ hE₂0 F z = F z := by
  have hEq : E₁ = E₂ := funext h
  subst hEq
  rfl

/-- Composition of contractive inclusions in a nested de Branges chain equals the direct
contractive inclusion. -/
theorem IsContractiveSubspace.comp_toContinuousLinearMap {E₁ E₂ E₃ : ℂ → ℂ}
    {hE₁ : IsHermiteBiehler E₁} {hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0}
    {hE₂ : IsHermiteBiehler E₂} {hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0}
    {hE₃ : IsHermiteBiehler E₃} {hE₃0 : ∀ x : ℝ, E₃ (x : ℂ) ≠ 0}
    (h₁₂ : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0)
    (h₂₃ : IsContractiveSubspace hE₂ hE₂0 hE₃ hE₃0)
    (h₁₃ : IsContractiveSubspace hE₁ hE₁0 hE₃ hE₃0) :
    h₂₃.toContinuousLinearMap.comp h₁₂.toContinuousLinearMap = h₁₃.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro F
  apply deBrangesSpace_ext_apply
  intro z
  rw [ContinuousLinearMap.comp_apply, IsContractiveSubspace.toContinuousLinearMap_apply,
    IsContractiveSubspace.toContinuousLinearMap_apply,
    IsContractiveSubspace.toContinuousLinearMap_apply]

/-- For a contractive inclusion `ℋ(E₁) → ℋ(E₂)`, failure of isometric inclusion is equivalent
to existence of a vector whose norm strictly decreases. -/
theorem IsContractiveSubspace.not_isIsometricSubspace_iff {E₁ E₂ : ℂ → ℂ}
    {hE₁ : IsHermiteBiehler E₁} {hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0}
    {hE₂ : IsHermiteBiehler E₂} {hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0}
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) :
    ¬ IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0 ↔
      ∃ F : DeBrangesSpace hE₁ hE₁0, ‖h.toContinuousLinearMap F‖ < ‖F‖ := by
  constructor
  · intro hnot
    by_contra! hge
    apply hnot
    rw [isIsometricSubspace_iff]
    intro F
    refine ⟨h.toContinuousLinearMap F, h.toContinuousLinearMap_apply F, ?_⟩
    exact le_antisymm (h.norm_toContinuousLinearMap_le F) (hge F)
  · rintro ⟨F, hlt⟩ hiso
    rw [isIsometricSubspace_iff] at hiso
    obtain ⟨G, hGF, hnorm⟩ := hiso F
    have hGeq : G = h.toContinuousLinearMap F := by
      apply deBrangesSpace_ext_apply
      intro z
      rw [hGF z, h.toContinuousLinearMap_apply F z]
    rw [hGeq] at hnorm
    linarith

/-- Positive real dilations `z ↦ F (c * z)` preserve the upper half-plane Hardy space `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.comp_mul_pos {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F)
    {c : ℝ} (hc : 0 < c) :
    IsInUpperHalfPlaneHardy (fun z : ℂ ↦ F ((c : ℂ) * z)) := by
  rw [isInUpperHalfPlaneHardy_def]
  refine ⟨?_, ?_⟩
  · have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ F ((c : ℂ) * z)) openUpperHalfPlane := by
      refine hF.differentiableOn.comp ((differentiableOn_const (c : ℂ)).mul differentiableOn_id) ?_
      intro z hz
      rw [mem_openUpperHalfPlane] at hz ⊢
      simpa [Complex.mul_im] using mul_pos hc hz
    exact hcomp
  · obtain ⟨M, hM0, hM⟩ := hF.exists_bound
    refine ⟨c⁻¹ * M, mul_nonneg (inv_nonneg.mpr hc.le) hM0, ?_⟩
    intro y hy
    have hcy : 0 < c * y := mul_pos hc hy
    obtain ⟨hint, hbd⟩ := hM (c * y) hcy
    have hfun :
        (fun x : ℝ ↦ ‖F ((c : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))‖ ^ 2) =
          fun x : ℝ ↦ ‖F (((c * x : ℝ) : ℂ) + Complex.I * ((c * y : ℝ) : ℂ))‖ ^ 2 := by
      funext x
      have harg :
          (c : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) =
            ((c * x : ℝ) : ℂ) + Complex.I * ((c * y : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg]
    rw [hfun]
    have hint' :
        Integrable (fun x : ℝ ↦ ‖F (((c * x : ℝ) : ℂ) + Complex.I * ((c * y : ℝ) : ℂ))‖ ^ 2)
          volume := by
      simpa using hint.comp_mul_left' hc.ne'
    refine ⟨hint', ?_⟩
    have hscale :
        ∫ x : ℝ, ‖F (((c * x : ℝ) : ℂ) + Complex.I * ((c * y : ℝ) : ℂ))‖ ^ 2 =
          c⁻¹ * ∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * ((c * y : ℝ) : ℂ))‖ ^ 2 := by
      have hsm :=
        Measure.integral_comp_smul (volume : Measure ℝ)
          (fun x : ℝ ↦ ‖F ((x : ℂ) + Complex.I * ((c * y : ℝ) : ℂ))‖ ^ 2) c
      simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv,
        abs_of_nonneg hc.le] at hsm
      exact hsm
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hc.le)

private lemma deBrangesKernel_const_one (w z : ℂ) :
    deBrangesKernel (fun _ : ℂ ↦ (1 : ℂ)) w z = 0 := by
  rw [deBrangesKernel_def]
  have hfun :
      (fun u : ℂ ↦
          ((1 : ℂ) * Complex.conjMirror (fun _ : ℂ ↦ (1 : ℂ)) u -
            (1 : ℂ) * Complex.conjMirror (fun _ : ℂ ↦ (1 : ℂ)) (starRingEnd ℂ w)) /
            (2 * (Real.pi : ℂ) * Complex.I)) =
        fun _ : ℂ ↦ (0 : ℂ) := by
    funext u
    simp [Complex.conjMirror_apply]
  rw [hfun]
  by_cases hz : z = starRingEnd ℂ w
  · subst hz
    simp [dslope_same]
  · simp [dslope_of_ne _ hz, slope_def_field]

/-- Scaling formula for the reproducing kernel of `ℋ(e^{-i a z})` in terms of `ℋ(e^{-i z})`. -/
theorem deBrangesKernel_exp_neg_mul_eq_scale (a : ℝ) (w z : ℂ) :
    deBrangesKernel (fun u : ℂ ↦ Complex.exp (-Complex.I * (a : ℂ) * u)) w z =
      (a : ℂ) *
        deBrangesKernel (fun u : ℂ ↦ Complex.exp (-Complex.I * u))
          ((a : ℂ) * w) ((a : ℂ) * z) := by
  by_cases ha : a = 0
  · subst ha
    simp only [Complex.ofReal_zero, zero_mul, neg_mul, mul_zero, Complex.exp_zero]
    exact deBrangesKernel_const_one w z
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    let E₁ : ℂ → ℂ := fun u ↦ Complex.exp (-Complex.I * u)
    let Ea : ℂ → ℂ := fun u ↦ Complex.exp (-Complex.I * (a : ℂ) * u)
    have hEa : ∀ u : ℂ, Ea u = E₁ ((a : ℂ) * u) := fun u ↦ by
      simp only [E₁, Ea]
      congr 1
      ring
    have hconj : ∀ u : ℂ, Complex.conjMirror Ea u = Complex.conjMirror E₁ ((a : ℂ) * u) :=
      fun u ↦ by simp only [Complex.conjMirror_apply, hEa, map_mul, Complex.conj_ofReal]
    have hstar : starRingEnd ℂ ((a : ℂ) * w) = (a : ℂ) * starRingEnd ℂ w := by
      simp [map_mul, Complex.conj_ofReal]
    let g : ℂ → ℂ := fun u ↦
      (E₁ ((a : ℂ) * starRingEnd ℂ w) * Complex.conjMirror E₁ u -
        E₁ u * Complex.conjMirror E₁ ((a : ℂ) * starRingEnd ℂ w)) /
        (2 * (Real.pi : ℂ) * Complex.I)
    have hfg :
        (fun u : ℂ ↦
            (Ea (starRingEnd ℂ w) * Complex.conjMirror Ea u -
              Ea u * Complex.conjMirror Ea (starRingEnd ℂ w)) /
              (2 * (Real.pi : ℂ) * Complex.I)) =
          fun u : ℂ ↦ g ((a : ℂ) * u) := by
      funext u
      simp only [g, hEa, hconj]
    have hRHS :
        (fun u : ℂ ↦
            (E₁ (starRingEnd ℂ ((a : ℂ) * w)) * Complex.conjMirror E₁ u -
              E₁ u * Complex.conjMirror E₁ (starRingEnd ℂ ((a : ℂ) * w))) /
              (2 * (Real.pi : ℂ) * Complex.I)) = g := by
      funext u
      simp only [g, hstar]
    rw [deBrangesKernel_def, deBrangesKernel_def]
    change dslope (fun u ↦ (Ea (starRingEnd ℂ w) * Complex.conjMirror Ea u -
        Ea u * Complex.conjMirror Ea (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * Complex.I))
        (starRingEnd ℂ w) z =
      (a : ℂ) * dslope (fun u ↦ (E₁ (starRingEnd ℂ ((a : ℂ) * w)) * Complex.conjMirror E₁ u -
        E₁ u * Complex.conjMirror E₁ (starRingEnd ℂ ((a : ℂ) * w))) /
        (2 * (Real.pi : ℂ) * Complex.I)) (starRingEnd ℂ ((a : ℂ) * w)) ((a : ℂ) * z)
    rw [hfg, hRHS, hstar]
    by_cases hz : z = starRingEnd ℂ w
    · subst hz
      rw [dslope_same, dslope_same]
      have hg_diff : Differentiable ℂ g := by
        have hE1 : Differentiable ℂ E₁ := (differentiable_id.const_mul (-Complex.I)).cexp
        have hcE1 : Differentiable ℂ (Complex.conjMirror E₁) := by
          have hc : Complex.conjMirror E₁ = fun u ↦ Complex.exp (Complex.I * u) := by
            funext u
            simp only [E₁, Complex.conjMirror_apply, ← Complex.exp_conj, map_mul, map_neg,
              Complex.conj_I, neg_neg, Complex.conj_conj]
          rw [hc]
          exact (differentiable_id.const_mul Complex.I).cexp
        exact ((hcE1.const_mul _).sub (hE1.mul_const _)).div_const _
      have h1 :
          HasDerivAt g (deriv g ((a : ℂ) * starRingEnd ℂ w)) ((a : ℂ) * starRingEnd ℂ w) :=
        (hg_diff ((a : ℂ) * starRingEnd ℂ w)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℂ ↦ (a : ℂ) * u) (a : ℂ) (starRingEnd ℂ w) := by
        simpa using (hasDerivAt_id (starRingEnd ℂ w)).const_mul (a : ℂ)
      simpa [Function.comp_def, mul_comm] using (h1.comp (starRingEnd ℂ w) h2).deriv
    · have haz : (a : ℂ) * z ≠ (a : ℂ) * starRingEnd ℂ w := fun h ↦ hz (mul_left_cancel₀ haC h)
      rw [dslope_of_ne _ hz, dslope_of_ne _ haz, slope_def_field, slope_def_field]
      have hsub : (a : ℂ) * z - (a : ℂ) * starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr haz
      field_simp [haC, hsub]

/-- Explicit `dslope` formula for the reproducing kernel of `ℋ(e^{-i L z})`. -/
theorem deBrangesKernel_exp_neg_mul (L : ℝ) (w z : ℂ) :
    deBrangesKernel (fun u : ℂ ↦ Complex.exp (-Complex.I * (L : ℂ) * u)) w z =
      (L : ℂ) *
        dslope (fun u : ℂ ↦ Complex.sin (u - (L : ℂ) * starRingEnd ℂ w))
          ((L : ℂ) * starRingEnd ℂ w) ((L : ℂ) * z) / (Real.pi : ℂ) := by
  rw [deBrangesKernel_exp_neg_mul_eq_scale, deBrangesKernel_exp_neg_I]
  have hstar : starRingEnd ℂ ((L : ℂ) * w) = (L : ℂ) * starRingEnd ℂ w := by
    simp [map_mul, Complex.conj_ofReal]
  rw [hstar]
  ring

private lemma scale_mem_deBrangesSpace_unit {L : ℝ} (hL : 0 < L)
    (F : DeBrangesSpace (isHermiteBiehler_exp_neg_I_mul hL) (fun _ ↦ Complex.exp_ne_zero _)) :
    IsInDeBrangesSpace (fun z : ℂ ↦ Complex.exp (-Complex.I * z))
      (fun z : ℂ ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z)) := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z)) := by
    have hF : Differentiable ℂ (fun z : ℂ ↦ F z) := by
      simpa only [DeBrangesSpace.coe_apply] using F.mem.differentiable
    exact (hF.comp ((differentiable_const ((L⁻¹ : ℝ) : ℂ)).mul differentiable_id)).const_mul _
  have hEL :
      ∀ z : ℂ,
        Complex.exp (-Complex.I * (L : ℂ) * (((L⁻¹ : ℝ) : ℂ) * z)) =
          Complex.exp (-Complex.I * z) := by
    intro z
    congr 1
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast
    field_simp [hL0]
  have h1 :
      IsInUpperHalfPlaneHardy
        (fun z : ℂ ↦
          ((Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z)) / Complex.exp (-Complex.I * z)) := by
    have hEq :
        (fun z : ℂ ↦
            ((Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z)) / Complex.exp (-Complex.I * z)) =
          fun z : ℂ ↦
            (Real.sqrt L : ℂ)⁻¹ *
              (F.toFun (((L⁻¹ : ℝ) : ℂ) * z) /
                Complex.exp (-Complex.I * (L : ℂ) * (((L⁻¹ : ℝ) : ℂ) * z))) := by
      funext z
      rw [hEL z, DeBrangesSpace.coe_apply]
      ring
    rw [hEq]
    exact (F.mem.div_mem.comp_mul_pos (inv_pos.mpr hL)).smul _
  have h2 :
      IsInUpperHalfPlaneHardy
        (fun z : ℂ ↦
          Complex.conjMirror (fun w : ℂ ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * w)) z /
            Complex.exp (-Complex.I * z)) := by
    have hEq :
        (fun z : ℂ ↦
            Complex.conjMirror (fun w : ℂ ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * w)) z /
              Complex.exp (-Complex.I * z)) =
          fun z : ℂ ↦
            (Real.sqrt L : ℂ)⁻¹ *
              (Complex.conjMirror F.toFun (((L⁻¹ : ℝ) : ℂ) * z) /
                Complex.exp (-Complex.I * (L : ℂ) * (((L⁻¹ : ℝ) : ℂ) * z))) := by
      funext z
      simp only [Complex.conjMirror_apply, map_mul, map_inv₀, Complex.conj_ofReal,
        DeBrangesSpace.coe_apply]
      rw [hEL z]
      ring
    rw [hEq]
    exact (F.mem.conjMirror_div_mem.comp_mul_pos (inv_pos.mpr hL)).smul _
  rw [isInDeBrangesSpace_def]
  exact ⟨hdiff, h1, h2⟩

private lemma scale_mem_deBrangesSpace_L {L : ℝ} (hL : 0 < L)
    (G : DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _)) :
    IsInDeBrangesSpace (fun z : ℂ ↦ Complex.exp (-Complex.I * (L : ℂ) * z))
      (fun z : ℂ ↦ (Real.sqrt L : ℂ) * G ((L : ℂ) * z)) := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (Real.sqrt L : ℂ) * G ((L : ℂ) * z)) := by
    have hG : Differentiable ℂ (fun z : ℂ ↦ G z) := by
      simpa only [DeBrangesSpace.coe_apply] using G.mem.differentiable
    exact (hG.comp ((differentiable_const (L : ℂ)).mul differentiable_id)).const_mul _
  have h1 :
      IsInUpperHalfPlaneHardy
        (fun z : ℂ ↦
          ((Real.sqrt L : ℂ) * G ((L : ℂ) * z)) / Complex.exp (-Complex.I * (L : ℂ) * z)) := by
    have hEq :
        (fun z : ℂ ↦
            ((Real.sqrt L : ℂ) * G ((L : ℂ) * z)) / Complex.exp (-Complex.I * (L : ℂ) * z)) =
          fun z : ℂ ↦
            (Real.sqrt L : ℂ) *
              (G.toFun ((L : ℂ) * z) / Complex.exp (-Complex.I * ((L : ℂ) * z))) := by
      funext z
      rw [DeBrangesSpace.coe_apply]
      ring_nf
    rw [hEq]
    exact (G.mem.div_mem.comp_mul_pos hL).smul _
  have h2 :
      IsInUpperHalfPlaneHardy
        (fun z : ℂ ↦
          Complex.conjMirror (fun w : ℂ ↦ (Real.sqrt L : ℂ) * G ((L : ℂ) * w)) z /
            Complex.exp (-Complex.I * (L : ℂ) * z)) := by
    have hEq :
        (fun z : ℂ ↦
            Complex.conjMirror (fun w : ℂ ↦ (Real.sqrt L : ℂ) * G ((L : ℂ) * w)) z /
              Complex.exp (-Complex.I * (L : ℂ) * z)) =
          fun z : ℂ ↦
            (Real.sqrt L : ℂ) *
              (Complex.conjMirror G.toFun ((L : ℂ) * z) /
                Complex.exp (-Complex.I * ((L : ℂ) * z))) := by
      funext z
      simp only [Complex.conjMirror_apply, map_mul, Complex.conj_ofReal, DeBrangesSpace.coe_apply]
      ring_nf
    rw [hEq]
    exact (G.mem.conjMirror_div_mem.comp_mul_pos hL).smul _
  rw [isInDeBrangesSpace_def]
  exact ⟨hdiff, h1, h2⟩

/-- Unitary scaling equivalence between `ℋ(e^{-i L z})` (`L > 0`) and `ℋ(e^{-i z})`. -/
noncomputable def scalePWEquiv {L : ℝ} (hL : 0 < L) :
    DeBrangesSpace (isHermiteBiehler_exp_neg_I_mul hL) (fun _ ↦ Complex.exp_ne_zero _) ≃ₗᵢ[ℂ]
      DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _) :=
  { toFun := fun F ↦ ⟨fun z ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z),
      scale_mem_deBrangesSpace_unit hL F⟩
    invFun := fun G ↦ ⟨fun z ↦ (Real.sqrt L : ℂ) * G ((L : ℂ) * z),
      scale_mem_deBrangesSpace_L hL G⟩
    left_inv := fun F ↦ by
      apply DeBrangesSpace.ext_toFun
      funext z
      have hsq : (Real.sqrt L : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
      have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      simp only [DeBrangesSpace.coe_apply]
      have harg : ((L⁻¹ : ℝ) : ℂ) * ((L : ℂ) * z) = z := by
        push_cast
        field_simp [hL0]
      rw [harg, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    right_inv := fun G ↦ by
      apply DeBrangesSpace.ext_toFun
      funext z
      have hsq : (Real.sqrt L : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
      have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      simp only [DeBrangesSpace.coe_apply]
      have harg : (L : ℂ) * (((L⁻¹ : ℝ) : ℂ) * z) = z := by
        push_cast
        field_simp [hL0]
      rw [harg, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
    map_add' := fun F₁ F₂ ↦ by
      apply DeBrangesSpace.ext_toFun
      funext z
      simp only [DeBrangesSpace.add_toFun, Pi.add_apply, DeBrangesSpace.coe_apply]
      ring
    map_smul' := fun c F ↦ by
      apply DeBrangesSpace.ext_toFun
      funext z
      simp only [DeBrangesSpace.smul_toFun, Pi.smul_apply, smul_eq_mul, DeBrangesSpace.coe_apply,
        RingHom.id_apply]
      ring
    norm_map' := fun F ↦ by
      let G : DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _) :=
        ⟨fun z ↦ (Real.sqrt L : ℂ)⁻¹ * F ((L⁻¹ : ℝ) * z), scale_mem_deBrangesSpace_unit hL F⟩
      have hsq_eq : ‖G‖ ^ 2 = ‖F‖ ^ 2 := by
        rw [DeBrangesSpace.norm_sq_eq_integral_toFun, DeBrangesSpace.norm_sq_eq_integral_toFun]
        have hpt :
            (fun x : ℝ ↦
                ‖G.toFun (x : ℂ) / Complex.exp (-Complex.I * (x : ℂ))‖ ^ 2) =
              fun x : ℝ ↦
                L⁻¹ *
                  ‖F.toFun (((L⁻¹ * x : ℝ) : ℂ)) /
                      Complex.exp (-Complex.I * (L : ℂ) * ((L⁻¹ * x : ℝ) : ℂ))‖ ^ 2 := by
          funext x
          have hnormE₁ : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
            rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (-x)
          have hnormEL :
              ‖Complex.exp (-Complex.I * (L : ℂ) * ((L⁻¹ * x : ℝ) : ℂ))‖ = 1 := by
            rw [show -Complex.I * (L : ℂ) * ((L⁻¹ * x : ℝ) : ℂ) =
                ((-(L * (L⁻¹ * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          simp only [G, norm_div, hnormE₁, hnormEL, div_one, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L), DeBrangesSpace.coe_apply]
          have hcast : ((L⁻¹ : ℝ) : ℂ) * (x : ℂ) = ((L⁻¹ * x : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, mul_pow, inv_pow, Real.sq_sqrt hL.le]
        rw [hpt, MeasureTheory.integral_const_mul]
        have hsm :=
          Measure.integral_comp_smul (volume : Measure ℝ)
            (fun y : ℝ ↦
              ‖F.toFun (y : ℂ) / Complex.exp (-Complex.I * (L : ℂ) * (y : ℂ))‖ ^ 2) L⁻¹
        simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, abs_of_nonneg hL.le] at hsm
        rw [hsm]
        have hL0 : L ≠ 0 := hL.ne'
        field_simp [hL0]
      change ‖G‖ = ‖F‖
      nlinarith [norm_nonneg G, norm_nonneg F] }

/-- Pointwise evaluation of the Paley–Wiener scaling equivalence `scalePWEquiv`. -/
@[simp]
theorem scalePWEquiv_apply {L : ℝ} (hL : 0 < L)
    (F : DeBrangesSpace (isHermiteBiehler_exp_neg_I_mul hL) (fun _ ↦ Complex.exp_ne_zero _))
    (z : ℂ) :
    scalePWEquiv hL F z = (Real.sqrt L : ℂ)⁻¹ * F (((L⁻¹ : ℝ) : ℂ) * z) := by
  dsimp [scalePWEquiv]
  rw [DeBrangesSpace.coe_apply]

/-- Pointwise evaluation of the inverse Paley–Wiener scaling equivalence
`(scalePWEquiv hL).symm`. -/
@[simp]
theorem scalePWEquiv_symm_apply {L : ℝ} (hL : 0 < L)
    (G : DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _))
    (z : ℂ) :
    (scalePWEquiv hL).symm G z = (Real.sqrt L : ℂ) * G ((L : ℂ) * z) := by
  rw [DeBrangesSpace.coe_apply]
  dsimp [scalePWEquiv, LinearIsometryEquiv.symm, LinearEquiv.symm]

/-- General-`L > 0` Whittaker–Shannon cardinal series sampling expansion in `ℋ(e^{-i L z})`. -/
theorem hasSum_expNegMul_sampling {L : ℝ} (hL : 0 < L)
    (F : DeBrangesSpace (isHermiteBiehler_exp_neg_I_mul hL) (fun _ ↦ Complex.exp_ne_zero _))
    (z : ℂ) :
    HasSum
      (fun k : ℤ ↦
        F (((2 * (k : ℝ) + 1) * Real.pi / (2 * L) : ℝ) : ℂ) *
          dslope
            (fun u : ℂ ↦ Complex.sin (u - (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)))
            (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ((L : ℂ) * z))
      (F z) := by
  have hs := hasSum_expNegI_sampling (scalePWEquiv hL F) ((L : ℂ) * z)
  have hmul := hs.mul_left (Real.sqrt L : ℂ)
  have hsq : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hrhs : (Real.sqrt L : ℂ) * scalePWEquiv hL F ((L : ℂ) * z) = F z := by
    rw [scalePWEquiv_apply]
    have harg : ((L⁻¹ : ℝ) : ℂ) * ((L : ℂ) * z) = z := by
      push_cast
      field_simp [hL0]
    rw [harg, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  have hlhs :
      (fun k : ℤ ↦
          (Real.sqrt L : ℂ) *
            (scalePWEquiv hL F (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) *
              dslope
                (fun u : ℂ ↦ Complex.sin (u - (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)))
                (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ((L : ℂ) * z))) =
        fun k : ℤ ↦
          F (((2 * (k : ℝ) + 1) * Real.pi / (2 * L) : ℝ) : ℂ) *
            dslope
              (fun u : ℂ ↦ Complex.sin (u - (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)))
              (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ((L : ℂ) * z) := by
    funext k
    rw [scalePWEquiv_apply]
    have hnode :
        ((L⁻¹ : ℝ) : ℂ) * (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) =
          (((2 * (k : ℝ) + 1) * Real.pi / (2 * L) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hnode, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  rwa [hrhs, hlhs] at hmul

/-- Exact dimension `m` of the Legendre-weight Christoffel–Darboux de Branges space on `(0, 1)`. -/
theorem finrank_deBrangesSpace_christoffelDarboux_const_one {m : ℕ} (hm : 0 < m) :
    Module.finrank ℂ
      (DeBrangesSpace
        (christoffelDarboux_isHermiteBiehler Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one
          hm).1
        (christoffelDarboux_isHermiteBiehler Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one
          hm).2) = m :=
  finrank_deBrangesSpace_christoffelDarboux Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one hm

end

end DeBranges

namespace CanonicalSystem

public section

/-- Equivalence between strict contraction of `ℋ(E(x₁)) → ℋ(E(x₂))` and indivisibility around
`x₁` inside `[a, x₂]`. -/
theorem deBrangesSpace_strictly_contractive_iff {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b x₁ x₂ : ℝ} (hH : IsCanonicalHamiltonianOn H a b)
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂)
    (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    (∃ F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁)
        (deBrangesE_ne_zero_ofReal hH hx₁),
      ‖(deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁).toContinuousLinearMap F‖ < ‖F‖) ↔
      IsIndivisibleAround H a x₂ x₁ := by
  have hc := deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  rw [← hc.not_isIsometricSubspace_iff, deBrangesSpace_isometric_iff hH hx₁ hx₂ hx₁₂ hpos₁,
    not_not]

/-- Full finite-interval de Branges–Remling chain ordering theorem: contractive nesting,
isometric characterization, strict contraction characterization, injectivity, and transitive
composition along `a ≤ x₁ ≤ x₂ ≤ x₃ ≤ b`. -/
theorem deBrangesSpace_chain_ordering {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b x₁ x₂ x₃ : ℝ} (hH : IsCanonicalHamiltonianOn H a b)
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) (hx₃ : x₃ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    let hpos₂ := integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁
    let ι₁₂ := deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁
    let ι₂₃ := deBrangesSpace_contractive_of_le hH hx₂ hx₃ hx₂₃ hpos₂
    let ι₁₃ := deBrangesSpace_contractive_of_le hH hx₁ hx₃ (hx₁₂.trans hx₂₃) hpos₁
    (DeBranges.IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr hpos₂) (deBrangesE_ne_zero_ofReal hH hx₂) ↔
      ¬ IsIndivisibleAround H a x₂ x₁) ∧
    ((∃ F, ‖ι₁₂.toContinuousLinearMap F‖ < ‖F‖) ↔ IsIndivisibleAround H a x₂ x₁) ∧
    Function.Injective ι₁₂.toContinuousLinearMap ∧
    ι₂₃.toContinuousLinearMap.comp ι₁₂.toContinuousLinearMap = ι₁₃.toContinuousLinearMap := by
  intro hpos₂ ι₁₂ ι₂₃ ι₁₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact deBrangesSpace_isometric_iff hH hx₁ hx₂ hx₁₂ hpos₁
  · exact deBrangesSpace_strictly_contractive_iff hH hx₁ hx₂ hx₁₂ hpos₁
  · exact ι₁₂.toContinuousLinearMap_injective
  · exact DeBranges.IsContractiveSubspace.comp_toContinuousLinearMap ι₁₂ ι₂₃ ι₁₃

/-- The Weyl transform for the constant identity Hamiltonian `H ≡ 1` on `[0, L]` (`L > 0`) has
trivial kernel. -/
theorem ker_weylTransform_const_one {L : ℝ} (hL : 0 < L) :
    LinearMap.ker
        (weylTransform (isCanonicalHamiltonianOn_one hL.le) (right_mem_Icc.mpr hL.le)
          (by simpa using hL :
            0 < ∫ t in (0 : ℝ)..L, (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0) :
          WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L →ₗ[ℂ]
            DeBranges.DeBrangesSpace
              ((isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one hL.le)
                (right_mem_Icc.mpr hL.le)).mpr (by simpa using hL))
              (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one hL.le)
                (right_mem_Icc.mpr hL.le))) = ⊥ := by
  apply ker_weylTransform_eq_bot_of_ae_det_ne_zero
  exact Filter.Eventually.of_forall (fun _ ↦ by simp)

private noncomputable def topLinearIsometryEquiv (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] : E ≃ₗᵢ[ℂ] ↥(⊤ : Submodule ℂ E) :=
  { toLinearEquiv := Submodule.topEquiv.symm
    norm_map' := fun _ ↦ rfl }

/-- Unitary Weyl transform from `L²([0, L], dx/π; ℂ²)` onto the Paley–Wiener space
`ℋ(e^{-i L z})` for `L > 0`. -/
noncomputable def paleyWienerWeylUnitary {L : ℝ} (hL : 0 < L) :
    Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure 0 L) ≃ₗᵢ[ℂ]
      DeBranges.DeBrangesSpace (DeBranges.isHermiteBiehler_exp_neg_I_mul hL)
        (fun _ ↦ Complex.exp_ne_zero _) :=
  let hpos :
      0 < ∫ t in (0 : ℝ)..L, (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0 := by
    simpa using hL
  let E_L := Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure 0 L)
  let htop : E_L ≃ₗᵢ[ℂ] WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L :=
    (topLinearIsometryEquiv E_L).trans
      (LinearIsometryEquiv.ofEq ⊤ (WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L)
        (weightedL2H_const_one_eq_top L).symm)
  let hker :
      WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L ≃ₗᵢ[ℂ]
        ↥(LinearMap.ker
          (weylTransform (isCanonicalHamiltonianOn_one hL.le) (right_mem_Icc.mpr hL.le) hpos :
            WeightedL2H (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 L →ₗ[ℂ]
              DeBranges.DeBrangesSpace
                ((isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one hL.le)
                  (right_mem_Icc.mpr hL.le)).mpr hpos)
                (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one hL.le)
                  (right_mem_Icc.mpr hL.le))))ᗮ :=
    (topLinearIsometryEquiv _).trans
      (LinearIsometryEquiv.ofEq ⊤ _
        (by
          rw [ker_weylTransform_const_one hL]
          exact Submodule.bot_orthogonal_eq_top.symm))
  let hcongr :=
    DeBranges.deBrangesSpaceCongr (deBrangesE_const_one L)
      ((isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one hL.le)
        (right_mem_Icc.mpr hL.le)).mpr hpos)
      (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one hL.le) (right_mem_Icc.mpr hL.le))
      (DeBranges.isHermiteBiehler_exp_neg_I_mul hL) (fun _ ↦ Complex.exp_ne_zero _)
  (htop.trans hker).trans
    ((weylTransformEquiv (isCanonicalHamiltonianOn_one hL.le)
      (right_mem_Icc.mpr hL.le) hpos).trans hcongr)

/-- Pointwise evaluation of the unitary Paley–Wiener Weyl transform `paleyWienerWeylUnitary`. -/
@[simp]
theorem paleyWienerWeylUnitary_apply {L : ℝ} (hL : 0 < L)
    (u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure 0 L)) (z : ℂ) :
    paleyWienerWeylUnitary hL u z =
      weylTransform (isCanonicalHamiltonianOn_one hL.le) (right_mem_Icc.mpr hL.le)
        (by simpa using hL :
          0 < ∫ t in (0 : ℝ)..L, (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0)
        ⟨u, by rw [weightedL2H_const_one_eq_top]; trivial⟩ z := by
  dsimp only [paleyWienerWeylUnitary, LinearIsometryEquiv.trans_apply]
  rw [DeBranges.deBrangesSpaceCongr_apply, weylTransformEquiv_apply]
  congr 1

/-- Isometric nesting of de Branges spaces for the constant identity Hamiltonian `H ≡ 1` on
`0 < x₁ ≤ x₂`. -/
theorem isIsometricSubspace_const_one {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) :
    DeBranges.IsIsometricSubspace
      ((isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one (hx₁.le.trans hx₁₂))
        (mem_Icc.mpr ⟨hx₁.le, hx₁₂⟩)).mpr
          (by simpa using hx₁ :
            0 < ∫ t in (0 : ℝ)..x₁, (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0))
      (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one (hx₁.le.trans hx₁₂))
        (mem_Icc.mpr ⟨hx₁.le, hx₁₂⟩))
      ((isHermiteBiehler_deBrangesE_iff (isCanonicalHamiltonianOn_one (hx₁.le.trans hx₁₂))
        (right_mem_Icc.mpr (hx₁.le.trans hx₁₂))).mpr
          (by simpa using lt_of_lt_of_le hx₁ hx₁₂ :
            0 < ∫ t in (0 : ℝ)..x₂, (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0))
      (deBrangesE_ne_zero_ofReal (isCanonicalHamiltonianOn_one (hx₁.le.trans hx₁₂))
        (right_mem_Icc.mpr (hx₁.le.trans hx₁₂))) := by
  have hx₂ : 0 ≤ x₂ := hx₁.le.trans hx₁₂
  rw [deBrangesSpace_isometric_iff (isCanonicalHamiltonianOn_one hx₂)
    (mem_Icc.mpr ⟨hx₁.le, hx₁₂⟩) (right_mem_Icc.mpr hx₂) hx₁₂ (by simpa using hx₁)]
  rw [isIndivisibleAround_iff]
  rintro ⟨c, d, -, -, -, -, hind, -⟩
  exact not_isIndivisibleOn_one c d hind

end

end CanonicalSystem

namespace DeBranges

public section

/-- Isometric embedding of Paley–Wiener spaces `ℋ(e^{-i L₁ z}) ⊆ ℋ(e^{-i L₂ z})` for
`0 < L₁ ≤ L₂`. -/
theorem isIsometricSubspace_exp_neg_I_mul {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂) :
    IsIsometricSubspace
      (isHermiteBiehler_exp_neg_I_mul hL₁) (fun _ ↦ Complex.exp_ne_zero _)
      (isHermiteBiehler_exp_neg_I_mul (lt_of_lt_of_le hL₁ hL₁₂))
      (fun _ ↦ Complex.exp_ne_zero _) := by
  have hiso := CanonicalSystem.isIsometricSubspace_const_one hL₁ hL₁₂
  rw [isIsometricSubspace_iff] at hiso ⊢
  intro F
  let hH := CanonicalSystem.isCanonicalHamiltonianOn_one (hL₁.le.trans hL₁₂)
  let hx₁ : L₁ ∈ Icc 0 L₂ := mem_Icc.mpr ⟨hL₁.le, hL₁₂⟩
  let hx₂ : L₂ ∈ Icc 0 L₂ := right_mem_Icc.mpr (hL₁.le.trans hL₁₂)
  let h₁ := (CanonicalSystem.isHermiteBiehler_deBrangesE_iff hH hx₁).mpr (by simpa using hL₁)
  let h₂ := (CanonicalSystem.isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
    (by simpa using lt_of_lt_of_le hL₁ hL₁₂)
  let e₁ := deBrangesSpaceCongr (fun z ↦ (CanonicalSystem.deBrangesE_const_one L₁ z).symm)
    (isHermiteBiehler_exp_neg_I_mul hL₁) (fun _ ↦ Complex.exp_ne_zero _) h₁
    (CanonicalSystem.deBrangesE_ne_zero_ofReal hH hx₁)
  let e₂ := deBrangesSpaceCongr (CanonicalSystem.deBrangesE_const_one L₂) h₂
    (CanonicalSystem.deBrangesE_ne_zero_ofReal hH hx₂)
    (isHermiteBiehler_exp_neg_I_mul (lt_of_lt_of_le hL₁ hL₁₂)) (fun _ ↦ Complex.exp_ne_zero _)
  obtain ⟨G, hGF, hnorm⟩ := hiso (e₁ F)
  refine ⟨e₂ G, ?_, ?_⟩
  · intro z
    rw [deBrangesSpaceCongr_apply, hGF z, deBrangesSpaceCongr_apply]
  · rw [e₂.norm_map, hnorm, e₁.norm_map]

end

end DeBranges

namespace CanonicalSystem

public section

/-- Alternating rank-one projection staircase Hamiltonian taking `angleProj 0` on `[2k, 2k+1)`
and `angleProj (π/2)` on `[2k+1, 2k+2)`. -/
noncomputable def alternatingRankOneHamiltonian (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even ⌊t⌋ then angleProj 0 else angleProj (Real.pi / 2)

/-- `alternatingRankOneHamiltonian t` equals `angleProj 0` when `⌊t⌋` is even. -/
theorem alternatingRankOneHamiltonian_of_even_floor {t : ℝ} (ht : Even ⌊t⌋) :
    alternatingRankOneHamiltonian t = angleProj 0 := by
  simp only [alternatingRankOneHamiltonian, ht, ↓reduceIte]

/-- `alternatingRankOneHamiltonian t` equals `angleProj (π / 2)` when `⌊t⌋` is odd. -/
theorem alternatingRankOneHamiltonian_of_odd_floor {t : ℝ} (ht : ¬ Even ⌊t⌋) :
    alternatingRankOneHamiltonian t = angleProj (Real.pi / 2) := by
  simp only [alternatingRankOneHamiltonian, ht, ↓reduceIte]

/-- On `[k, k + 1)`, `alternatingRankOneHamiltonian` equals `angleProj 0` for even `k` and
`angleProj (π / 2)` for odd `k`. -/
theorem alternatingRankOneHamiltonian_mem_Ico {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    alternatingRankOneHamiltonian t = if Even k then angleProj 0 else angleProj (Real.pi / 2) := by
  have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨ht.1, by simpa using ht.2⟩
  simp only [alternatingRankOneHamiltonian, hfl, Int.even_natCast]

/-- At every point `t : ℝ`, `alternatingRankOneHamiltonian t` is a rank-one orthogonal
projection. -/
theorem isRankOneProj_alternatingRankOneHamiltonian (t : ℝ) :
    IsRankOneProj (alternatingRankOneHamiltonian t) := by
  by_cases ht : Even ⌊t⌋
  · rw [alternatingRankOneHamiltonian_of_even_floor ht]
    exact isRankOneProj_angleProj 0
  · rw [alternatingRankOneHamiltonian_of_odd_floor ht]
    exact isRankOneProj_angleProj (Real.pi / 2)

/-- At every point `t : ℝ`, `alternatingRankOneHamiltonian t` has trace `1`. -/
@[simp]
theorem trace_alternatingRankOneHamiltonian (t : ℝ) :
    (alternatingRankOneHamiltonian t).trace = 1 :=
  ((isRankOneProj_iff _).mp (isRankOneProj_alternatingRankOneHamiltonian t)).2.2

/-- `alternatingRankOneHamiltonian` is trace-normalized on every interval `[a, b]`. -/
theorem isTraceNormalizedOn_alternatingRankOneHamiltonian (a b : ℝ) :
    IsTraceNormalizedOn alternatingRankOneHamiltonian a b := by
  rw [isTraceNormalizedOn_iff]
  exact Filter.Eventually.of_forall (fun t ↦ trace_alternatingRankOneHamiltonian t)

/-- `alternatingRankOneHamiltonian` is a canonical Hamiltonian on every `[a, b]` with
`a ≤ b`. -/
theorem isCanonicalHamiltonianOn_alternatingRankOneHamiltonian {a b : ℝ} (hab : a ≤ b) :
    IsCanonicalHamiltonianOn alternatingRankOneHamiltonian a b := by
  rw [isCanonicalHamiltonianOn_iff_trace]
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro i j
    let g : ℤ → ℝ :=
      fun k ↦ (if Even k then angleProj 0 else angleProj (Real.pi / 2)) i j
    have hm : Measurable (fun t : ℝ ↦ alternatingRankOneHamiltonian t i j) := by
      have hfun :
          (fun t : ℝ ↦ alternatingRankOneHamiltonian t i j) = fun t : ℝ ↦ g ⌊t⌋ := by
        funext t
        by_cases ht : Even ⌊t⌋ <;> simp [alternatingRankOneHamiltonian, g, ht]
      rw [hfun]
      exact (Measurable.of_discrete (f := g)).comp Int.floor_mono.measurable
    exact hm.aestronglyMeasurable
  · have htr :
        (fun t : ℝ ↦ (alternatingRankOneHamiltonian t).trace) = fun _ : ℝ ↦ (1 : ℝ) :=
      funext trace_alternatingRankOneHamiltonian
    rw [htr]
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · intro t _
    exact (isCanonicalHamiltonianOn_of_isRankOneProj (le_refl (0 : ℝ))
      (isRankOneProj_alternatingRankOneHamiltonian t)).posSemidef (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

private lemma intervalIntegrable_entry_zero_zero {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b u v : ℝ} (hH : IsCanonicalHamiltonianOn H a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hb : ∀ t ∈ Ioc u v, ‖H t 0 0‖ ≤ 1) :
    IntervalIntegrable (fun t ↦ H t 0 0) volume u v := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr ?_
  have hsub : Ioc u v ⊆ Icc a b := fun t ht ↦ ⟨hau.trans ht.1.le, ht.2.trans hvb⟩
  have hmeas : AEStronglyMeasurable (fun t ↦ H t 0 0) (volume.restrict (Ioc u v)) :=
    ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 0 0).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  refine Integrable.mono'
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hb))

/-- The `(0, 0)`-entry integral of `alternatingRankOneHamiltonian` on `[0, x]` is strictly
positive for all `x > 0`. -/
theorem alternatingRankOneHamiltonian_pos_integral_zero_zero {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in (0 : ℝ)..x, alternatingRankOneHamiltonian t 0 0 := by
  have hx0 : (0 : ℝ) ≤ x := hx.le
  have hH := isCanonicalHamiltonianOn_alternatingRankOneHamiltonian hx0
  let c : ℝ := min x 1
  have hc_pos : 0 < c := lt_min hx zero_lt_one
  have hc_le_x : c ≤ x := min_le_left x 1
  have hc_le_one : c ≤ 1 := min_le_right x 1
  have hbd : ∀ t : ℝ, ‖alternatingRankOneHamiltonian t 0 0‖ ≤ 1 := by
    intro t
    by_cases ht : Even ⌊t⌋ <;>
      simp [alternatingRankOneHamiltonian, ht, angleProj_zero_zero, Real.cos_zero,
        Real.cos_pi_div_two]
  have hint_c :
      ∫ t in (0 : ℝ)..c, alternatingRankOneHamiltonian t 0 0 = c := by
    have hae :
        ∀ᵐ t ∂volume.restrict (Ioc 0 c), alternatingRankOneHamiltonian t 0 0 = 1 := by
      have hs :
          ∀ t ∈ Ico (0 : ℝ) c, alternatingRankOneHamiltonian t 0 0 = 1 := by
        intro t ht
        have ht1 : t ∈ Ico ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) := by
          refine ⟨by simpa using ht.1, lt_of_lt_of_le ht.2 ?_⟩
          norm_num
          exact hc_le_one
        rw [alternatingRankOneHamiltonian_mem_Ico ht1]
        simp [angleProj_zero_zero, Real.cos_zero]
      have hres : volume.restrict (Ioc 0 c) = volume.restrict (Ico 0 c) :=
        Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)
      rw [hres]
      exact (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall hs)
    rw [intervalIntegral.integral_of_le hc_pos.le,
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae)]
    simp [hc_pos.le]
  have hint_cx : 0 ≤ ∫ t in c..x, alternatingRankOneHamiltonian t 0 0 := by
    apply intervalIntegral.integral_nonneg hc_le_x
    intro t ht
    exact ((hH.posSemidef (mem_Icc.mpr ⟨hc_pos.le.trans ht.1, ht.2⟩)).diag_nonneg)
  have hi1 : IntervalIntegrable (fun t ↦ alternatingRankOneHamiltonian t 0 0) volume 0 c :=
    intervalIntegrable_entry_zero_zero hH le_rfl hc_pos.le hc_le_x (fun t _ ↦ hbd t)
  have hi2 : IntervalIntegrable (fun t ↦ alternatingRankOneHamiltonian t 0 0) volume c x :=
    intervalIntegrable_entry_zero_zero hH hc_pos.le hc_le_x le_rfl (fun t _ ↦ hbd t)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  nlinarith [hsplit, hint_c, hint_cx, hc_pos]

private lemma angleProj_zero_ne_pi_div_two :
    angleProj 0 ≠ angleProj (Real.pi / 2) := by
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [angleProj_zero_zero, Real.cos_zero, one_pow, Real.cos_pi_div_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h00
  norm_num at h00

/-- Monodromy matrix of `alternatingRankOneHamiltonian` on `[0, m]` for `m : ℕ`. -/
theorem transferMatrix_alternatingRankOneHamiltonian_nat (m : ℕ) (z : ℂ) :
    transferMatrix alternatingRankOneHamiltonian 0 (m : ℝ) z =
      orderedLinearSingularProduct m (fun k : ℕ ↦ (k : ℝ))
        (fun k : ℕ ↦ if Even k then angleProj 0 else angleProj (Real.pi / 2)) z := by
  have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm0 : ((fun k : ℕ ↦ (k : ℝ)) 0) = 0 := by simp
  conv_lhs => rw [← hm0]
  refine transferMatrix_piecewise_isRankOneProj m (fun k : ℕ ↦ (k : ℝ))
    (fun k : ℕ ↦ if Even k then angleProj 0 else angleProj (Real.pi / 2))
    (fun k _ ↦ Nat.cast_le.mpr (Nat.le_succ k))
    (fun k _ ↦ by
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte]
        exact isRankOneProj_angleProj 0
      · simp only [hk, ↓reduceIte]
        exact isRankOneProj_angleProj (Real.pi / 2))
    (by simpa [hm0] using isCanonicalHamiltonianOn_alternatingRankOneHamiltonian h0m) ?_ z
  intro k _
  have hres :
      volume.restrict (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) =
        volume.restrict (Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [hres]
  refine (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall ?_)
  intro s hs
  exact alternatingRankOneHamiltonian_mem_Ico hs

/-- Isometric nesting between integer nodes `1 ≤ k ≤ m` of `alternatingRankOneHamiltonian`. -/
theorem deBrangesSpace_alternating_isometric_nat {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    DeBranges.IsIsometricSubspace
      ((isHermiteBiehler_deBrangesE_iff
        (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg m))
        (mem_Icc.mpr ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hkm⟩)).mpr
        (alternatingRankOneHamiltonian_pos_integral_zero_zero (Nat.cast_pos.mpr hk)))
      (deBrangesE_ne_zero_ofReal
        (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg m))
        (mem_Icc.mpr ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hkm⟩))
      ((isHermiteBiehler_deBrangesE_iff
        (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg m))
        (right_mem_Icc.mpr (Nat.cast_nonneg m))).mpr
        (alternatingRankOneHamiltonian_pos_integral_zero_zero
          (Nat.cast_pos.mpr (lt_of_lt_of_le hk hkm))))
      (deBrangesE_ne_zero_ofReal
        (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg m))
        (right_mem_Icc.mpr (Nat.cast_nonneg m))) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkmR : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hposk := alternatingRankOneHamiltonian_pos_integral_zero_zero (Nat.cast_pos.mpr hk)
  rw [deBrangesSpace_isometric_iff
    (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian hm0)
    (mem_Icc.mpr ⟨hk0, hkmR⟩) (right_mem_Icc.mpr hm0) hkmR hposk]
  rw [isIndivisibleAround_iff]
  rintro ⟨c, d, -, hck, hkd, -, hind, -, -⟩
  rw [isIndivisibleOn_iff] at hind
  obtain ⟨-, P, -, hae⟩ := hind
  have haeP : ∀ᵐ t ∂volume.restrict (Icc c d), alternatingRankOneHamiltonian t = P := by
    filter_upwards [hae] with t ht
    simpa [trace_alternatingRankOneHamiltonian] using ht
  have h0 : volume (Icc c d ∩ {t | alternatingRankOneHamiltonian t ≠ P}) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at haeP
    convert haeP using 2
    ext t
    simp [Set.mem_Icc, Set.mem_inter_iff, and_assoc]
  have hksub : ((k - 1 : ℕ) : ℝ) < (k : ℝ) :=
    Nat.cast_lt.mpr (Nat.sub_lt hk one_pos)
  let u₁ := max c ((k - 1 : ℕ) : ℝ)
  have hu₁ : u₁ < (k : ℝ) := max_lt hck hksub
  have hvol₁ : 0 < volume (Ioo u₁ (k : ℝ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu₁)
  have hIoo₁_sub : Ioo u₁ (k : ℝ) ⊆ Icc c d :=
    fun t ht ↦ ⟨(le_max_left c _).trans ht.1.le, ht.2.le.trans hkd.le⟩
  have hIoo₁_step : Ioo u₁ (k : ℝ) ⊆ Ico ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
    fun t ht ↦ ⟨(le_max_right c _).trans ht.1.le, ht.2⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ : ∃ t₁ ∈ Ioo u₁ (k : ℝ), alternatingRankOneHamiltonian t₁ = P := by
    have hnull : volume (Ioo u₁ (k : ℝ) ∩ {t | alternatingRankOneHamiltonian t ≠ P}) = 0 :=
      measure_mono_null (inter_subset_inter_left _ hIoo₁_sub) h0
    by_contra hnone
    push Not at hnone
    have hsub : Ioo u₁ (k : ℝ) ⊆ Ioo u₁ (k : ℝ) ∩ {t | alternatingRankOneHamiltonian t ≠ P} :=
      fun t ht ↦ ⟨ht, hnone t ht⟩
    exact hvol₁.ne' (measure_mono_null hsub hnull)
  let v₂ := min d ((k + 1 : ℕ) : ℝ)
  have hv₂ : (k : ℝ) < v₂ := lt_min hkd (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have hvol₂ : 0 < volume (Ioo (k : ℝ) v₂) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hv₂)
  have hIoo₂_sub : Ioo (k : ℝ) v₂ ⊆ Icc c d :=
    fun t ht ↦ ⟨hck.le.trans ht.1.le, ht.2.le.trans (min_le_left d _)⟩
  have hIoo₂_step : Ioo (k : ℝ) v₂ ⊆ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    fun t ht ↦ ⟨ht.1.le, lt_of_lt_of_le ht.2 (min_le_right d _)⟩
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ : ∃ t₂ ∈ Ioo (k : ℝ) v₂, alternatingRankOneHamiltonian t₂ = P := by
    have hnull : volume (Ioo (k : ℝ) v₂ ∩ {t | alternatingRankOneHamiltonian t ≠ P}) = 0 :=
      measure_mono_null (inter_subset_inter_left _ hIoo₂_sub) h0
    by_contra hnone
    push Not at hnone
    have hsub : Ioo (k : ℝ) v₂ ⊆ Ioo (k : ℝ) v₂ ∩ {t | alternatingRankOneHamiltonian t ≠ P} :=
      fun t ht ↦ ⟨ht, hnone t ht⟩
    exact hvol₂.ne' (measure_mono_null hsub hnull)
  have ht₁_ico : t₁ ∈ Ico ((k - 1 : ℕ) : ℝ) (((k - 1) + 1 : ℕ) : ℝ) := by
    have hmem := hIoo₁_step ht₁_mem
    rwa [show ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk]
  have hs₁ := alternatingRankOneHamiltonian_mem_Ico ht₁_ico
  have hs₂ := alternatingRankOneHamiltonian_mem_Ico (hIoo₂_step ht₂_mem)
  have hpar : Even (k - 1) ↔ ¬ Even k := by
    have h := Nat.even_add_one (n := k - 1)
    rw [Nat.sub_add_cancel hk] at h
    tauto
  rw [ht₁_eq] at hs₁
  rw [ht₂_eq] at hs₂
  by_cases hev : Even k
  · have hodd : ¬ Even (k - 1) := mt hpar.mp (not_not.mpr hev)
    simp only [hodd, ↓reduceIte] at hs₁
    simp only [hev, ↓reduceIte] at hs₂
    exact angleProj_zero_ne_pi_div_two (hs₂.symm.trans hs₁)
  · have hev1 : Even (k - 1) := hpar.mpr hev
    simp only [hev1, ↓reduceIte] at hs₁
    simp only [hev, ↓reduceIte] at hs₂
    exact angleProj_zero_ne_pi_div_two (hs₁.symm.trans hs₂)

/-- Strict contraction inside any open rank-one step `(k, k + 1)` of
`alternatingRankOneHamiltonian`. -/
theorem deBrangesSpace_alternating_strictly_contractive {k m : ℕ} {x₁ x₂ : ℝ}
    (hx₁_gt : (k : ℝ) < x₁) (hx₁_lt : x₁ < x₂) (hx₂_le : x₂ ≤ ((k + 1 : ℕ) : ℝ))
    (hkm : k + 1 ≤ m) :
    let hH := isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg m)
    have hx₁_pos : 0 < x₁ := lt_of_le_of_lt (Nat.cast_nonneg k) hx₁_gt
    have hx₂_mem : x₂ ∈ Icc (0 : ℝ) (m : ℝ) :=
      ⟨hx₁_pos.le.trans hx₁_lt.le, hx₂_le.trans (Nat.cast_le.mpr hkm)⟩
    have hx₁_mem : x₁ ∈ Icc (0 : ℝ) (m : ℝ) := ⟨hx₁_pos.le, hx₁_lt.le.trans hx₂_mem.2⟩
    let hpos₁ := alternatingRankOneHamiltonian_pos_integral_zero_zero hx₁_pos
    ∃ F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₁_mem).mpr hpos₁)
        (deBrangesE_ne_zero_ofReal hH hx₁_mem),
      ‖(deBrangesSpace_contractive_of_le hH hx₁_mem hx₂_mem hx₁_lt.le hpos₁).toContinuousLinearMap
          F‖ < ‖F‖ := by
  intro hH hx₁_pos hx₂_mem hx₁_mem hpos₁
  rw [deBrangesSpace_strictly_contractive_iff hH hx₁_mem hx₂_mem hx₁_lt.le hpos₁]
  rw [isIndivisibleAround_iff]
  refine ⟨(k : ℝ), x₂, Nat.cast_nonneg k, hx₁_gt, hx₁_lt, le_rfl, ?_, ?_, ?_⟩
  · rw [isIndivisibleOn_iff]
    refine ⟨hx₁_gt.trans hx₁_lt,
      if Even k then angleProj 0 else angleProj (Real.pi / 2), ?_, ?_⟩
    · by_cases hk : Even k
      · simp only [hk, ↓reduceIte]
        exact isRankOneProj_angleProj 0
      · simp only [hk, ↓reduceIte]
        exact isRankOneProj_angleProj (Real.pi / 2)
    · have hsub : Ico (k : ℝ) x₂ ⊆ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        fun t ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hx₂_le⟩
      have hres : volume.restrict (Icc (k : ℝ) x₂) = volume.restrict (Ico (k : ℝ) x₂) :=
        Measure.restrict_congr_set Ico_ae_eq_Icc.symm
      rw [hres]
      refine (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall ?_)
      intro t ht
      rw [trace_alternatingRankOneHamiltonian, one_smul,
        alternatingRankOneHamiltonian_mem_Ico (hsub ht)]
  · simp [trace_alternatingRankOneHamiltonian, hx₁_gt]
  · simp [trace_alternatingRankOneHamiltonian, hx₁_lt]

private lemma twoStep_eval_le_one {x : ℝ} (hx : x ≤ 1) :
    twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2)) x = angleProj 0 := by
  rw [twoStepRankOneHamiltonian_def]
  simp only [hx, ↓reduceIte]

private lemma twoStep_eval_gt_one {x : ℝ} (hx : 1 < x) :
    twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2)) x =
      angleProj (Real.pi / 2) := by
  rw [twoStepRankOneHamiltonian_def]
  simp only [not_le.mpr hx, ↓reduceIte]

/-- The `(0, 0)`-entry integral of the two-step switching Hamiltonian on `[0, x]` is strictly
positive for all `x > 0`. -/
theorem twoStepRankOneHamiltonian_pos_integral_zero_zero {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in (0 : ℝ)..x,
      twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2)) t 0 0 := by
  let H := twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2))
  have hbd : ∀ t : ℝ, ‖H t 0 0‖ ≤ 1 := by
    intro t
    by_cases ht1 : t ≤ 1
    · simp [H, twoStep_eval_le_one ht1, angleProj_zero_zero, Real.cos_zero]
    · simp [H, twoStep_eval_gt_one (not_le.mp ht1), angleProj_zero_zero, Real.cos_pi_div_two]
  by_cases hx1 : x ≤ 1
  · have heq :
        ∫ t in (0 : ℝ)..x, H t 0 0 = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro t ht
      have ht1 : t ≤ 1 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, htx⟩ | ⟨_, ht0⟩
        · exact htx.trans hx1
        · exact ht0.trans zero_le_one
      simp [H, twoStep_eval_le_one ht1, angleProj_zero_zero, Real.cos_zero]
    rw [heq]
    simpa using hx
  · push Not at hx1
    have hH := isCanonicalHamiltonianOn_twoStepRankOneHamiltonian zero_le_one hx1.le
      (isRankOneProj_angleProj 0) (isRankOneProj_angleProj (Real.pi / 2))
    have h01 : ∫ t in (0 : ℝ)..1, H t 0 0 = 1 := by
      have heq : ∫ t in (0 : ℝ)..1, H t 0 0 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr ?_
        intro t ht
        have ht1 : t ≤ 1 := by
          rcases Set.mem_uIcc.mp ht with ⟨_, htx⟩ | ⟨_, ht0⟩
          · exact htx
          · exact ht0.trans zero_le_one
        simp [H, twoStep_eval_le_one ht1, angleProj_zero_zero, Real.cos_zero]
      rw [heq]
      simp
    have h1x : 0 ≤ ∫ t in (1 : ℝ)..x, H t 0 0 := by
      apply intervalIntegral.integral_nonneg hx1.le
      intro t ht
      exact (hH.posSemidef ⟨zero_le_one.trans ht.1, ht.2⟩).diag_nonneg
    have hi1 : IntervalIntegrable (fun t ↦ H t 0 0) volume 0 1 :=
      intervalIntegrable_entry_zero_zero hH le_rfl zero_le_one hx1.le (fun t _ ↦ hbd t)
    have hi2 : IntervalIntegrable (fun t ↦ H t 0 0) volume 1 x :=
      intervalIntegrable_entry_zero_zero hH zero_le_one hx1.le le_rfl (fun t _ ↦ hbd t)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith

private lemma linearSingularFactor_angleProj_zero (x : ℝ) (z : ℂ) :
    linearSingularFactor x (angleProj 0) z =
      Matrix.of ![![(1 : ℂ), 0], ![(x : ℂ) * z, 1]] := by
  rw [linearSingularFactor_def, symplecticJ_def, liftRealMatrix_def, angleProj_def]
  have hP :
      (!![Real.cos 0 ^ 2, Real.sin 0 * Real.cos 0;
          Real.sin 0 * Real.cos 0, Real.sin 0 ^ 2].map Complex.ofReal) =
        !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cos_zero, Real.sin_zero]
  rw [hP, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma linearSingularFactor_angleProj_pi_div_two (x : ℝ) (z : ℂ) :
    linearSingularFactor x (angleProj (Real.pi / 2)) z =
      Matrix.of ![![(1 : ℂ), -(x : ℂ) * z], ![0, 1]] := by
  rw [linearSingularFactor_def, symplecticJ_def, liftRealMatrix_def, angleProj_def]
  have hP :
      (!![Real.cos (Real.pi / 2) ^ 2, Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2);
          Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2), Real.sin (Real.pi / 2) ^ 2].map
          Complex.ofReal) =
        !![(0 : ℂ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hP, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `E`-function `E_x(z) = 1 - i x z` for the first step `x ∈ [0, 1]` of the two-step
rank-one canonical system. -/
theorem deBrangesE_twoStepRankOne_first {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (z : ℂ) :
    deBrangesE (twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2))) 0 x z =
      1 - Complex.I * (x : ℂ) * z := by
  have hae :
      ∀ᵐ t ∂volume.restrict (Icc 0 x),
        twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2)) t = angleProj 0 :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall (fun t ht ↦ twoStep_eval_le_one (ht.2.trans hx1)))
  rw [deBrangesE_def, transferMatrix_congr_ae hae (right_mem_Icc.mpr hx0) z,
    transferMatrix_const_isRankOneProj (isRankOneProj_angleProj 0) 0 x z, sub_zero,
    linearSingularFactor_angleProj_zero]
  simp [mul_assoc]

/-- Explicit `E`-function `E_2(z) = 1 - z^2 - i z` at `x = 2` for the two-step rank-one canonical
system. -/
theorem deBrangesE_twoStepRankOne_two (z : ℂ) :
    deBrangesE (twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2))) 0 2 z =
      1 - z ^ 2 - Complex.I * z := by
  rw [deBrangesE_def,
    transferMatrix_twoStepRankOneHamiltonian zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
      (isRankOneProj_angleProj 0) (isRankOneProj_angleProj (Real.pi / 2)) z,
    sub_zero, show (2 - 1 : ℝ) = 1 by norm_num,
    linearSingularFactor_angleProj_pi_div_two, linearSingularFactor_angleProj_zero,
    Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
    neg_mul, one_mul, mul_one, mul_zero, zero_add]
  ring

/-- Strict contraction inside `(0, 1]` for the two-step alternating rank-one Hamiltonian. -/
theorem deBrangesSpace_twoStepRankOne_strictly_contractive {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ ≤ 1) :
    let hH := isCanonicalHamiltonianOn_twoStepRankOneHamiltonian zero_le_one one_le_two
      (isRankOneProj_angleProj 0) (isRankOneProj_angleProj (Real.pi / 2))
    have hx₁_mem : x₁ ∈ Icc (0 : ℝ) 2 := ⟨hx₁.le, hx₁₂.le.trans (hx₂.trans one_le_two)⟩
    have hx₂_mem : x₂ ∈ Icc (0 : ℝ) 2 := ⟨hx₁.le.trans hx₁₂.le, hx₂.trans one_le_two⟩
    let hpos₁ := twoStepRankOneHamiltonian_pos_integral_zero_zero hx₁
    ∃ F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₁_mem).mpr hpos₁)
        (deBrangesE_ne_zero_ofReal hH hx₁_mem),
      ‖(deBrangesSpace_contractive_of_le hH hx₁_mem hx₂_mem hx₁₂.le hpos₁).toContinuousLinearMap
          F‖ < ‖F‖ := by
  intro hH hx₁_mem hx₂_mem hpos₁
  let H := twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2))
  rw [deBrangesSpace_strictly_contractive_iff hH hx₁_mem hx₂_mem hx₁₂.le hpos₁]
  rw [isIndivisibleAround_iff]
  refine ⟨0, x₂, le_rfl, hx₁, hx₁₂, le_rfl, ?_, ?_, ?_⟩
  · rw [isIndivisibleOn_iff]
    refine ⟨hx₁.trans hx₁₂, angleProj 0, isRankOneProj_angleProj 0, ?_⟩
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have htr : (H t).trace = 1 :=
      ((isRankOneProj_iff _).mp
        (by
          by_cases ht1 : t ≤ 1
          · simpa [H, twoStep_eval_le_one ht1] using isRankOneProj_angleProj 0
          · simpa [H, twoStep_eval_gt_one (not_le.mp ht1)] using
              isRankOneProj_angleProj (Real.pi / 2))).2.2
    change H t = (H t).trace • angleProj 0
    rw [htr, one_smul]
    exact twoStep_eval_le_one (ht.2.trans hx₂)
  · have htr1 :
        ∫ t in (0 : ℝ)..x₁, (H t).trace = ∫ _ in (0 : ℝ)..x₁, (1 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro t ht
      have ht1 : t ≤ 1 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, htx⟩ | ⟨_, ht0⟩
        · exact htx.trans (hx₁₂.le.trans hx₂)
        · exact ht0.trans zero_le_one
      simp [H, twoStep_eval_le_one ht1, ((isRankOneProj_iff _).mp (isRankOneProj_angleProj 0)).2.2]
    change 0 < ∫ t in (0 : ℝ)..x₁, (H t).trace
    rw [htr1]
    simpa using hx₁
  · have htr2 :
        ∫ t in x₁..x₂, (H t).trace = ∫ _ in x₁..x₂, (1 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro t ht
      have ht1 : t ≤ 1 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, htx⟩ | ⟨_, htx⟩
        · exact htx.trans hx₂
        · exact htx.trans (hx₁₂.le.trans hx₂)
      simp [H, twoStep_eval_le_one ht1, ((isRankOneProj_iff _).mp (isRankOneProj_angleProj 0)).2.2]
    change 0 < ∫ t in x₁..x₂, (H t).trace
    rw [htr2]
    simpa using sub_pos.mpr hx₁₂

/-- Isometric nesting from `x₁ = 1` to `x₂ = 2` for the two-step alternating rank-one
Hamiltonian. -/
theorem deBrangesSpace_twoStepRankOne_isometric :
    let hH := isCanonicalHamiltonianOn_twoStepRankOneHamiltonian zero_le_one one_le_two
      (isRankOneProj_angleProj 0) (isRankOneProj_angleProj (Real.pi / 2))
    have hx₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one, one_le_two⟩
    have hx₂ : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := right_mem_Icc.mpr (by norm_num)
    DeBranges.IsIsometricSubspace
      ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr
        (twoStepRankOneHamiltonian_pos_integral_zero_zero zero_lt_one))
      (deBrangesE_ne_zero_ofReal hH hx₁)
      ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
        (twoStepRankOneHamiltonian_pos_integral_zero_zero (by norm_num)))
      (deBrangesE_ne_zero_ofReal hH hx₂) := by
  intro hH hx₁ hx₂
  let H := twoStepRankOneHamiltonian 1 (angleProj 0) (angleProj (Real.pi / 2))
  rw [deBrangesSpace_isometric_iff hH hx₁ hx₂ one_le_two
    (twoStepRankOneHamiltonian_pos_integral_zero_zero zero_lt_one)]
  rw [isIndivisibleAround_iff]
  rintro ⟨c, d, -, hc1, hd1, -, hind, -, -⟩
  rw [isIndivisibleOn_iff] at hind
  obtain ⟨-, P, -, hae⟩ := hind
  have haeP : ∀ᵐ t ∂volume.restrict (Icc c d), H t = P := by
    filter_upwards [hae] with t ht
    have htr : (H t).trace = 1 := by
      by_cases ht1 : t ≤ 1
      · simp [H, twoStep_eval_le_one ht1,
          ((isRankOneProj_iff _).mp (isRankOneProj_angleProj 0)).2.2]
      · simp [H, twoStep_eval_gt_one (not_le.mp ht1),
          ((isRankOneProj_iff _).mp (isRankOneProj_angleProj (Real.pi / 2))).2.2]
    change H t = (H t).trace • P at ht
    rw [ht, htr, one_smul]
  have h0 : volume (Icc c d ∩ {t | H t ≠ P}) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at haeP
    convert haeP using 2
    ext t
    simp [Set.mem_Icc, Set.mem_inter_iff, and_assoc]
  have hvol₁ : 0 < volume (Ioo c (1 : ℝ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)
  have hvol₂ : 0 < volume (Ioo (1 : ℝ) d) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hd1)
  have hnull₁ : volume (Ioo c (1 : ℝ) ∩ {t | H t ≠ P}) = 0 :=
    measure_mono_null
      (inter_subset_inter_left _
        (show Ioo c (1 : ℝ) ⊆ Icc c d from fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hd1.le⟩))
      h0
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ : ∃ t₁ ∈ Ioo c (1 : ℝ), H t₁ = P := by
    by_contra hnone
    push Not at hnone
    have hsub : Ioo c (1 : ℝ) ⊆ Ioo c (1 : ℝ) ∩ {t | H t ≠ P} :=
      fun t ht ↦ ⟨ht, hnone t ht⟩
    exact hvol₁.ne' (measure_mono_null hsub hnull₁)
  have hnull₂ : volume (Ioo (1 : ℝ) d ∩ {t | H t ≠ P}) = 0 :=
    measure_mono_null
      (inter_subset_inter_left _
        (show Ioo (1 : ℝ) d ⊆ Icc c d from fun t ht ↦ ⟨hc1.le.trans ht.1.le, ht.2.le⟩))
      h0
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ : ∃ t₂ ∈ Ioo (1 : ℝ) d, H t₂ = P := by
    by_contra hnone
    push Not at hnone
    have hsub : Ioo (1 : ℝ) d ⊆ Ioo (1 : ℝ) d ∩ {t | H t ≠ P} :=
      fun t ht ↦ ⟨ht, hnone t ht⟩
    exact hvol₂.ne' (measure_mono_null hsub hnull₂)
  have hP0 : P = angleProj 0 := by
    rw [← ht₁_eq]
    exact twoStep_eval_le_one ht₁_mem.2.le
  have hP1 : P = angleProj (Real.pi / 2) := by
    rw [← ht₂_eq]
    exact twoStep_eval_gt_one ht₂_mem.1
  exact angleProj_zero_ne_pi_div_two (hP0.symm.trans hP1)

end

end CanonicalSystem

end PaperLib

/-! ### Non-degenerate concrete witnesses -/

section Examples

open PaperLib PaperLib.DeBranges PaperLib.CanonicalSystem

/-- Non-degenerate Paley–Wiener `PW_2` scaling witness and Whittaker–Shannon sampling identity. -/
example (F : DeBrangesSpace (isHermiteBiehler_exp_neg_I_mul (by norm_num : (0 : ℝ) < 2))
    (fun _ ↦ Complex.exp_ne_zero _)) :
    ‖scalePWEquiv (by norm_num : (0 : ℝ) < 2) F‖ = ‖F‖ ∧
      IsIsometricSubspace
        (isHermiteBiehler_exp_neg_I_mul (by norm_num : (0 : ℝ) < 2))
        (fun _ ↦ Complex.exp_ne_zero _)
        (isHermiteBiehler_exp_neg_I_mul (by norm_num : (0 : ℝ) < 3))
        (fun _ ↦ Complex.exp_ne_zero _) :=
  ⟨(scalePWEquiv (by norm_num : (0 : ℝ) < 2)).norm_map F,
    isIsometricSubspace_exp_neg_I_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)⟩

/-- Non-degenerate alternating rank-one staircase witness: strict contraction on `(1/4, 3/4)` and
isometric nesting at integer boundary `(1, 3)`. -/
example :
    (∃ F, ‖(deBrangesSpace_contractive_of_le
        (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (by norm_num : (0 : ℝ) ≤ 3))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
        (alternatingRankOneHamiltonian_pos_integral_zero_zero (by norm_num))).toContinuousLinearMap
        F‖ < ‖F‖) ∧
      IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff
          (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg 3))
          (mem_Icc.mpr ⟨Nat.cast_nonneg 1, Nat.cast_le.mpr (by norm_num : 1 ≤ 3)⟩)).mpr
          (alternatingRankOneHamiltonian_pos_integral_zero_zero (Nat.cast_pos.mpr Nat.one_pos)))
        (deBrangesE_ne_zero_ofReal
          (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg 3))
          (mem_Icc.mpr ⟨Nat.cast_nonneg 1, Nat.cast_le.mpr (by norm_num : 1 ≤ 3)⟩))
        ((isHermiteBiehler_deBrangesE_iff
          (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg 3))
          (right_mem_Icc.mpr (Nat.cast_nonneg 3))).mpr
          (alternatingRankOneHamiltonian_pos_integral_zero_zero
            (Nat.cast_pos.mpr (by norm_num : 0 < 3))))
        (deBrangesE_ne_zero_ofReal
          (isCanonicalHamiltonianOn_alternatingRankOneHamiltonian (Nat.cast_nonneg 3))
          (right_mem_Icc.mpr (Nat.cast_nonneg 3))) :=
  ⟨deBrangesSpace_alternating_strictly_contractive (k := 0) (m := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    deBrangesSpace_alternating_isometric_nat (k := 1) (m := 3) le_rfl (by norm_num)⟩

/-- Exact-dimension Christoffel–Darboux de Branges space witness of dimension `3`. -/
example :
    Module.finrank ℂ
      (DeBrangesSpace
        (christoffelDarboux_isHermiteBiehler Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one
          (by norm_num : (0 : ℕ) < 3)).1
        (christoffelDarboux_isHermiteBiehler Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one
          (by norm_num : (0 : ℕ) < 3)).2) = 3 :=
  finrank_deBrangesSpace_christoffelDarboux_const_one (by norm_num)

end Examples
