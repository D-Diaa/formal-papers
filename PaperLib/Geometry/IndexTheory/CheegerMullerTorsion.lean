/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cellular.ReidemeisterTorsion.CochainScaling
public import PaperLib.Geometry.IndexTheory.SpectralZetaDeterminant
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology

/-!
# Combinatorial Reidemeister Torsion and Circle Analytic Torsion Witness

Pairs the spectral zeta and Ray–Singer analytic torsion framework of
`PaperLib.Geometry.IndexTheory.SpectralZetaDeterminant` with combinatorial chain and cochain
Reidemeister torsion norms, establishing under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the exact flat unitary circle equality
`T_RS(S¹, F_θ) = 2 sin(πθ) = ‖1 - e^{2πiθ}‖ = τ_Reid(S¹, F_θ)` and unimodularity sharpness.

## Main definitions

- `PaperLib.Geometry.IndexTheory.combinatorialReidemeisterTorsion`: combinatorial chain
  Reidemeister torsion norm `‖C.reidemeisterTorsionWithHomology c h‖⁻¹`.
- `PaperLib.Geometry.IndexTheory.combinatorialCochainTorsion`: combinatorial cochain Reidemeister
  torsion norm `‖PaperLib.CochainComplex.reidemeisterTorsion K c‖`.
- `PaperLib.Geometry.IndexTheory.circleHolonomyDiffUnit`: nonzero holonomy difference
  `1 - exp(2πiθ) ∈ ℂˣ` for `θ ∈ (0, 1)`.

## Main results

- `PaperLib.Geometry.IndexTheory.combinatorialReidemeisterTorsion_of_acyclic`: acyclic reduction to
  `‖C.reidemeisterTorsion c‖⁻¹`.
- `PaperLib.Geometry.IndexTheory.ray_singer_circle_torsion_eq_combinatorial`: exact equality
  `T_RS(S¹, F_θ) = 2 sin(πθ) = ‖1 - e^{2πiθ}‖ = τ_Reid(S¹, F_θ)` for flat unitary bundles on `S¹`.
- `PaperLib.Geometry.IndexTheory.cheeger_mueller_non_unimodular_sharpness`: unimodularity sharpness
  under non-unit holonomy rescaling.

## References

- D. B. Ray and I. M. Singer (1971), *R-torsion and the Laplacian on Riemannian manifolds*,
  Adv. Math. 7, 145–210.
- J. Cheeger (1979), *Analytic torsion and the heat equation*, Ann. of Math. 109, 259–322.
- W. Müller (1978), *Analytic torsion and R-torsion of Riemannian manifolds*,
  Adv. Math. 28, 233–305.
- J.-M. Bismut and W. Zhang (1992), *An extension of a theorem by Cheeger and Müller*,
  Astérisque 205.
-/

public section

noncomputable section

open CategoryTheory Complex Function Module Set

namespace PaperLib.Geometry.IndexTheory

/-! ### 1. Combinatorial Chain and Cochain Reidemeister Torsion Norms -/

section CombinatorialTorsionDefs

/-- Combinatorial Reidemeister torsion norm `‖C.reidemeisterTorsionWithHomology c h‖⁻¹` of a based
cellular chain complex `(C, c)` with homology bases `h` (inverted to match the nonnegative chain
degree convention where `0 → C₁ → C₀ → 0` has `C.reidemeisterTorsion c = (det ∂₁)⁻¹`). -/
def combinatorialReidemeisterTorsion {𝕜 : Type*} [NormedField 𝕜]
    (C : ChainComplex (ModuleCat 𝕜) ℤ) {rk hrk : ℤ → ℕ}
    (c : ∀ i : ℤ, Basis (Fin (rk i)) 𝕜 (C.X i))
    (h : ∀ i : ℤ, Basis (Fin (hrk i)) 𝕜 (C.homology i)) : ℝ :=
  ‖C.reidemeisterTorsionWithHomology c h‖⁻¹

/-- Definitional unfolding of `combinatorialReidemeisterTorsion`. -/
theorem combinatorialReidemeisterTorsion_def {𝕜 : Type*} [NormedField 𝕜]
    (C : ChainComplex (ModuleCat 𝕜) ℤ) {rk hrk : ℤ → ℕ}
    (c : ∀ i : ℤ, Basis (Fin (rk i)) 𝕜 (C.X i))
    (h : ∀ i : ℤ, Basis (Fin (hrk i)) 𝕜 (C.homology i)) :
    combinatorialReidemeisterTorsion C c h = ‖C.reidemeisterTorsionWithHomology c h‖⁻¹ := by
  rfl

/-- When `C` is acyclic, `combinatorialReidemeisterTorsion C c h` reduces to
`‖C.reidemeisterTorsion c‖⁻¹`. -/
theorem combinatorialReidemeisterTorsion_of_acyclic {𝕜 : Type*} [NormedField 𝕜]
    {C : ChainComplex (ModuleCat 𝕜) ℤ} {rk hrk : ℤ → ℕ}
    (c : ∀ i : ℤ, Basis (Fin (rk i)) 𝕜 (C.X i))
    (h : ∀ i : ℤ, Basis (Fin (hrk i)) 𝕜 (C.homology i)) (hC : C.Acyclic) :
    combinatorialReidemeisterTorsion C c h = ‖C.reidemeisterTorsion c‖⁻¹ := by
  rw [combinatorialReidemeisterTorsion_def,
    HomologicalComplex.reidemeisterTorsionWithHomology_eq_reidemeisterTorsion hC]

/-- Combinatorial cochain Reidemeister torsion norm
`‖PaperLib.CochainComplex.reidemeisterTorsion K c‖` of a based cellular cochain complex
`(K, c)`. -/
def combinatorialCochainTorsion {𝕜 : Type*} [NormedField 𝕜]
    (K : CochainComplex (ModuleCat 𝕜) ℤ) {rk : ℤ → ℕ}
    (c : ∀ k : ℤ, Basis (Fin (rk k)) 𝕜 (K.X k)) : ℝ :=
  ‖PaperLib.CochainComplex.reidemeisterTorsion K c‖

/-- Definitional unfolding of `combinatorialCochainTorsion`. -/
theorem combinatorialCochainTorsion_def {𝕜 : Type*} [NormedField 𝕜]
    (K : CochainComplex (ModuleCat 𝕜) ℤ) {rk : ℤ → ℕ}
    (c : ∀ k : ℤ, Basis (Fin (rk k)) 𝕜 (K.X k)) :
    combinatorialCochainTorsion K c = ‖PaperLib.CochainComplex.reidemeisterTorsion K c‖ := by
  rfl


end CombinatorialTorsionDefs

/-! ### 2. Flat Unitary Circle Witness and Non-Unimodular Sharpness -/

section CircleTorsionWitness

/-- Chord-length norm identity `‖1 - exp(2πiθ)‖ = 2 sin(πθ)` for `θ ∈ (0, 1)`. -/
theorem norm_one_sub_exp_two_pi_mul_I {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)‖ =
      2 * Real.sin (Real.pi * θ) := by
  let α : ℝ := Real.pi * θ
  have hα_pos : 0 < α := mul_pos Real.pi_pos hθ.1
  have hα_lt : α < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hθ.2
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hprod1 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) = 1 := by
    have hzero_arg : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
    rw [← Complex.exp_add, hzero_arg, Complex.exp_zero]
  have hprod2 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [α]
    push_cast
    ring
  have hdiff : Complex.exp (-(α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      (-2 : ℂ) * ((Real.sin α : ℝ) : ℂ) * Complex.I := by
    have hneg_arg : -(α : ℂ) * Complex.I = (-(α : ℂ)) * Complex.I := by ring
    rw [hneg_arg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have hfac : (1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * ((-2 : ℂ) * ((Real.sin α : ℝ) : ℂ) * Complex.I) := by
    rw [← hprod1, ← hprod2, ← mul_sub, hdiff]
  have hexp_norm : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hfac, norm_mul, hexp_norm, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos, Complex.norm_I, mul_one]

/-- Nonvanishing of the twisted circle cellular differential `1 - exp(2πiθ)` for `θ ∈ (0, 1)`. -/
theorem one_sub_exp_two_pi_mul_I_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have hn := norm_one_sub_exp_two_pi_mul_I hθ
  rw [h0, norm_zero] at hn
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
      (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  linarith

/-- Nonzero holonomy-difference unit `1 - exp(2πiθ) ∈ ℂˣ` for `θ ∈ (0, 1)`. -/
def circleHolonomyDiffUnit (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) : ℂˣ :=
  Units.mk0 ((1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I))
    (one_sub_exp_two_pi_mul_I_ne_zero hθ)

/-- Underlying complex value of `circleHolonomyDiffUnit θ hθ`. -/
@[simp, grind =]
theorem circleHolonomyDiffUnit_val (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleHolonomyDiffUnit θ hθ : ℂ) =
      1 - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) := by
  rfl

/-- **Exact Analytic–Combinatorial Torsion Identity for Flat Unitary Bundles on `S¹`**
(proved under standard Lean axioms): for `θ ∈ (0, 1)`, the flat unitary bundle `F_θ` satisfies
1. `raySingerLogTorsion 1 (circleLaplacianSpectrum θ hθ) = Real.log (2 * Real.sin (Real.pi * θ))`;
2. `raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) = 2 * Real.sin (Real.pi * θ)`;
3. Both equal `‖1 - Complex.exp (2 * Real.pi * θ * Complex.I)‖`;
4. Both match the exact combinatorial chain Reidemeister torsion norm
   `‖(PaperLib.ChainComplex.twoTermScaleWitness u_θ).reidemeisterTorsion ...‖⁻¹` and the cochain
   Reidemeister torsion norm
   `combinatorialCochainTorsion (PaperLib.CochainComplex.twoTermScaleWitness u_θ)`
   of the `1`-cell CW decomposition of `S¹`. -/
theorem ray_singer_circle_torsion_eq_combinatorial {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    let uθ := circleHolonomyDiffUnit θ hθ
    raySingerLogTorsion 1 (circleLaplacianSpectrum θ hθ) =
        Real.log (2 * Real.sin (Real.pi * θ)) ∧
      raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) =
        2 * Real.sin (Real.pi * θ) ∧
      raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) =
        ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)‖ ∧
      ‖(PaperLib.ChainComplex.twoTermScaleWitness (uθ : ℂ)).reidemeisterTorsion
          (PaperLib.ChainComplex.twoTermScaleWitnessBasis (uθ : ℂ))‖⁻¹ =
        raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) ∧
      combinatorialCochainTorsion (PaperLib.CochainComplex.twoTermScaleWitness (uθ : ℂ))
          (PaperLib.CochainComplex.twoTermScaleWitnessBasis (uθ : ℂ)) =
        raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) := by
  let uθ := circleHolonomyDiffUnit θ hθ
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * θ) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
      (mul_lt_of_lt_one_right Real.pi_pos hθ.2))
  have hlog : raySingerLogTorsion 1 (circleLaplacianSpectrum θ hθ) =
      Real.log (2 * Real.sin (Real.pi * θ)) := by
    rw [raySingerLogTorsion_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hc1 : circleLaplacianSpectrum θ hθ 1 = circleModeLaplacianSpectrum θ hθ := by
      simp [circleLaplacianSpectrum_apply]
    rw [hc1, spectralZetaDerivZero_circleModeLaplacianSpectrum hθ]
    ring
  have htor : raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) =
      2 * Real.sin (Real.pi * θ) := by
    rw [raySingerAnalyticTorsion_def, hlog, Real.exp_log hsin_pos]
  have hnorm_diff : ‖(uθ : ℂ)‖ = 2 * Real.sin (Real.pi * θ) :=
    norm_one_sub_exp_two_pi_mul_I hθ
  have hchain : ‖(PaperLib.ChainComplex.twoTermScaleWitness (uθ : ℂ)).reidemeisterTorsion
      (PaperLib.ChainComplex.twoTermScaleWitnessBasis (uθ : ℂ))‖⁻¹ =
      raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) := by
    rw [PaperLib.ChainComplex.reidemeisterTorsion_twoTermScaleWitness uθ, norm_inv, inv_inv,
      hnorm_diff, htor]
  have hcochain :
      combinatorialCochainTorsion (PaperLib.CochainComplex.twoTermScaleWitness (uθ : ℂ))
        (PaperLib.CochainComplex.twoTermScaleWitnessBasis (uθ : ℂ)) =
      raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) := by
    rw [combinatorialCochainTorsion_def,
      PaperLib.CochainComplex.reidemeisterTorsion_twoTermScaleWitness uθ, hnorm_diff, htor]
  exact ⟨hlog, htor, htor.trans (norm_one_sub_exp_two_pi_mul_I hθ).symm, hchain, hcochain⟩

/-- **Necessity of Unimodularity `|det ρ| = 1`**: when a flat holonomy has non-unit determinant
modulus `exp α ≠ 1` (`α ≠ 0`), translating the cellular `0`-cell lift across the deck transformation
rescales the degree-`0` basis of `PaperLib.ChainComplex.twoTermScaleWitness a` by `exp α`, scaling
`‖reidemeisterTorsion‖⁻¹` by `exp (-α) ≠ 1` and demonstrating that combinatorial Reidemeister
torsion is not well-defined without unimodularity. -/
theorem cheeger_mueller_non_unimodular_sharpness (a : ℂˣ) {α : ℝ} (hα : α ≠ 0) :
    let w : ∀ i : ℤ, Fin (PaperLib.ChainComplex.twoTermDim i) → ℂˣ := fun i _ ↦
      if i = 0 then Units.mk0 ((Real.exp α : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero α))
      else 1
    ‖(PaperLib.ChainComplex.twoTermScaleWitness (a : ℂ)).reidemeisterTorsion
        (fun i ↦ (PaperLib.ChainComplex.twoTermScaleWitnessBasis (a : ℂ) i).unitsSMul (w i))‖⁻¹ =
      Real.exp (-α) *
        ‖(PaperLib.ChainComplex.twoTermScaleWitness (a : ℂ)).reidemeisterTorsion
          (PaperLib.ChainComplex.twoTermScaleWitnessBasis (a : ℂ))‖⁻¹ ∧
    Real.exp (-α) ≠ 1 := by
  intro w
  have hexp_ne : Real.exp (-α) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff, neg_eq_zero]
    exact hα
  refine ⟨?_, hexp_ne⟩
  rw [HomologicalComplex.reidemeisterTorsion_unitsSMul]
  have hsupp : Function.mulSupport
      (fun i : ℤ ↦
        (∏ k : Fin (PaperLib.ChainComplex.twoTermDim i), (w i k : ℂ)) ^ (i.negOnePow : ℤ)) ⊆
      ({0} : Set ℤ) := by
    intro i hi
    rw [Function.mem_mulSupport] at hi
    by_contra hi0
    have hi_ne : i ≠ 0 := by simpa using hi0
    have h1 : (∏ k : Fin (PaperLib.ChainComplex.twoTermDim i), (w i k : ℂ)) ^
        (i.negOnePow : ℤ) = 1 := by
      have hw1 : ∀ k : Fin (PaperLib.ChainComplex.twoTermDim i), (w i k : ℂ) = 1 := fun k ↦ by
        simp [w, hi_ne]
      simp [hw1]
    exact hi h1
  rw [finprod_eq_single _ (0 : ℤ) (fun i hi ↦ Function.notMem_mulSupport.mp fun hm ↦ hi (hsupp hm)),
    show ((0 : ℤ).negOnePow : ℤ) = 1 by decide, zpow_one]
  have hprod0 : (∏ k : Fin (PaperLib.ChainComplex.twoTermDim 0), (w 0 k : ℂ)) =
      ((Real.exp α : ℝ) : ℂ) := by
    have hd0 : PaperLib.ChainComplex.twoTermDim 0 = 1 := by decide
    have hcard : Fintype.card (Fin (PaperLib.ChainComplex.twoTermDim 0)) = 1 := by simp [hd0]
    simp [w, Finset.prod_const, hcard]
  rw [hprod0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos α),
    mul_inv, ← Real.exp_neg, mul_comm]

-- Non-degenerate witness at `θ = 1 / 2` (`T_RS(S¹, F_{1/2}) = 2 sin(π / 2) = 2`) and `α = 1`.
example :
    let hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos zero_lt_one two_pos, (div_lt_one two_pos).mpr one_lt_two⟩
    let uθ := circleHolonomyDiffUnit (1 / 2) hθ
    raySingerAnalyticTorsion 1 (circleLaplacianSpectrum (1 / 2) hθ) =
        2 * Real.sin (Real.pi * (1 / 2)) ∧
      combinatorialCochainTorsion (PaperLib.CochainComplex.twoTermScaleWitness (uθ : ℂ))
          (PaperLib.CochainComplex.twoTermScaleWitnessBasis (uθ : ℂ)) =
        raySingerAnalyticTorsion 1 (circleLaplacianSpectrum (1 / 2) hθ) ∧
      Real.exp (-(1 : ℝ)) ≠ 1 := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one two_pos, (div_lt_one two_pos).mpr one_lt_two⟩
  have hcircle := ray_singer_circle_torsion_eq_combinatorial hθ
  have hsharp := cheeger_mueller_non_unimodular_sharpness (circleHolonomyDiffUnit (1 / 2) hθ)
    (α := (1 : ℝ)) one_ne_zero
  exact ⟨hcircle.2.1, hcircle.2.2.2.2, hsharp.2⟩

end CircleTorsionWitness

end PaperLib.Geometry.IndexTheory
