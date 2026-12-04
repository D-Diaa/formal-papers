/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.Basic

import PaperLib.Analysis.GammaRadonifying.GaussianKahane
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Gaussian Type, Gaussian Cotype, and Kwapień–Hoffmann-Jørgensen Coincidence

This module defines complex Gaussian type and cotype predicates (`TauCeti.HasGaussianType` and
`TauCeti.HasGaussianCotype`), establishes Hilbert-space and general normed-space witnesses, and
proves the Kwapień–Hoffmann-Jørgensen coincidence theorem identifying finite-`γ_∞`-gauge operators
with `γ`-radonifying operators whenever the target Banach space has finite Gaussian cotype.

## Main declarations

* `TauCeti.HasGaussianType`, `TauCeti.HasGaussianCotype`: complex Gaussian type `p` and Gaussian
  cotype `q` predicates with constant `C`, together with Hilbert-space `2`-witnesses,
  normed-space `1`-witness, non-vacuity witnesses, and `Fintype` transfer lemmas.
* `TauCeti.GammaRadonifying.carrier`, `TauCeti.GammaRadonifying.mem_carrier_iff`: the `ℂ`-submodule
  of bounded operators `H →L[ℂ] E` realized by `TauCeti.GammaRadonifying H E`.
* `TauCeti.mem_gammaRadonifying_of_hasGaussianCotype`,
  `TauCeti.exists_gammaRadonifying_of_gammaInftyGauge_lt_top`: Kwapień–Hoffmann-Jørgensen
  coincidence `γ_∞(H, E) = γ(H, E)` under `HasGaussianCotype E q C` (`2 ≤ q`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti

/-! ### Section 1: Complex Gaussian Type and Cotype Predicates -/

section TypeCotypeDefs

/-- A complex normed space `E` has **Gaussian type `p` with constant `C`** when `0 ≤ C` and every
finite family `x : Fin n → E` satisfies
`complexGaussianSecondMoment x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)`. -/
def HasGaussianType (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (p C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
    complexGaussianSecondMoment x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)

/-- A complex normed space `E` has **Gaussian cotype `q` with constant `C`** when `0 ≤ C` and every
finite family `x : Fin n → E` satisfies
`(∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q) ≤ C * complexGaussianSecondMoment x`. -/
def HasGaussianCotype (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (q C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
    (∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q) ≤ C * complexGaussianSecondMoment x

section PredAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p q C C' : ℝ}

theorem hasGaussianType_def :
    HasGaussianType E p C =
      (0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        complexGaussianSecondMoment x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) := (rfl)

@[simp, grind =]
theorem hasGaussianType_iff :
    HasGaussianType E p C ↔
      0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        complexGaussianSecondMoment x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := Iff.rfl

theorem hasGaussianCotype_def :
    HasGaussianCotype E q C =
      (0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        (∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q) ≤ C * complexGaussianSecondMoment x) := (rfl)

@[simp, grind =]
theorem hasGaussianCotype_iff :
    HasGaussianCotype E q C ↔
      0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        (∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q) ≤ C * complexGaussianSecondMoment x := Iff.rfl

/-- Increasing the constant preserves `HasGaussianType`. -/
theorem HasGaussianType.mono_const (h : HasGaussianType E p C) (hCC' : C ≤ C') :
    HasGaussianType E p C' :=
  ⟨h.1.trans hCC', fun n x ↦ (h.2 n x).trans <| mul_le_mul_of_nonneg_right hCC' <|
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p) _⟩

/-- Increasing the constant preserves `HasGaussianCotype`. -/
theorem HasGaussianCotype.mono_const (h : HasGaussianCotype E q C) (hCC' : C ≤ C') :
    HasGaussianCotype E q C' :=
  ⟨h.1.trans hCC', fun n x ↦ (h.2 n x).trans <|
    mul_le_mul_of_nonneg_right hCC' (complexGaussianSecondMoment_nonneg x)⟩

/-- Lowering a positive exponent `0 < p₁ ≤ p₂` preserves `HasGaussianType` with the same constant
by `ℓ^{p₁} ↪ ℓ^{p₂}` monotonicity. -/
theorem HasGaussianType.mono_exp {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (h : HasGaussianType E p₂ C) : HasGaussianType E p₁ C :=
  ⟨h.1, fun n x ↦ (h.2 n x).trans <| mul_le_mul_of_nonneg_left
    (Real.Lq_le_Lp_of_nonneg Finset.univ (fun i _ ↦ norm_nonneg (x i)) hp₁ hp₁₂) h.1⟩

/-- Raising a positive exponent `0 < q₁ ≤ q₂` preserves `HasGaussianCotype` with the same constant
by `ℓ^{q₁} ↪ ℓ^{q₂}` monotonicity. -/
theorem HasGaussianCotype.mono_exp {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    (h : HasGaussianCotype E q₁ C) : HasGaussianCotype E q₂ C :=
  ⟨h.1, fun n x ↦ (Real.Lq_le_Lp_of_nonneg Finset.univ
    (fun i _ ↦ norm_nonneg (x i)) hq₁ hq₁₂).trans (h.2 n x)⟩

/-- **Gaussian type bound over arbitrary `Fintype` index sets.** -/
theorem complexGaussianSecondMoment_le_of_hasGaussianType {ι : Type*} [Fintype ι]
    (h : HasGaussianType E p C) (hp : 0 < p) (x : ι → E) :
    complexGaussianSecondMoment x ≤ C * (∑ i : ι, ‖x i‖ ^ p) ^ (1 / p) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  calc complexGaussianSecondMoment x
      = complexGaussianSecondMoment (x ∘ σ) := (complexGaussianSecondMoment_comp_equiv σ x).symm
    _ ≤ C * (∑ k : Fin (Fintype.card ι), ‖x (σ k)‖ ^ p) ^ (1 / p) := h.2 _ (x ∘ σ)
    _ = C * (∑ i : ι, ‖x i‖ ^ p) ^ (1 / p) := by
        have hp_nn : 0 ≤ 1 / p := one_div_nonneg.2 hp.le
        exact congrArg (C * ·) (le_antisymm
          (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (Equiv.sum_comp σ fun i ↦ ‖x i‖ ^ p).le hp_nn)
          (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (Equiv.sum_comp σ fun i ↦ ‖x i‖ ^ p).ge hp_nn))

/-- **Gaussian cotype bound over arbitrary `Fintype` index sets.** -/
theorem rpow_sum_norm_le_of_hasGaussianCotype {ι : Type*} [Fintype ι]
    (h : HasGaussianCotype E q C) (hq : 0 < q) (x : ι → E) :
    (∑ i : ι, ‖x i‖ ^ q) ^ (1 / q) ≤ C * complexGaussianSecondMoment x := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  calc (∑ i : ι, ‖x i‖ ^ q) ^ (1 / q)
      ≤ (∑ k : Fin (Fintype.card ι), ‖x (σ k)‖ ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
          (Equiv.sum_comp σ fun i ↦ ‖x i‖ ^ q).ge (one_div_nonneg.2 hq.le)
    _ ≤ C * complexGaussianSecondMoment (x ∘ σ) := h.2 _ (x ∘ σ)
    _ = C * complexGaussianSecondMoment x := by rw [complexGaussianSecondMoment_comp_equiv σ x]

end PredAPI

section HilbertWitnesses

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every complex inner product space has Gaussian type `2` with sharp constant `1`. -/
theorem innerProductSpace_hasGaussianType_two : HasGaussianType H 2 1 := by
  refine ⟨zero_le_one, fun n x ↦ ?_⟩
  rw [complexGaussianSecondMoment_innerProductSpace, one_mul, Real.sqrt_eq_rpow]
  exact le_of_eq <| congrArg (· ^ (1 / (2 : ℝ))) <|
    Finset.sum_congr rfl fun i _ ↦ (Real.rpow_natCast ‖x i‖ 2).symm

/-- Every complex inner product space has Gaussian cotype `2` with sharp constant `1`. -/
theorem innerProductSpace_hasGaussianCotype_two : HasGaussianCotype H 2 1 := by
  refine ⟨zero_le_one, fun n x ↦ ?_⟩
  rw [complexGaussianSecondMoment_innerProductSpace, one_mul, Real.sqrt_eq_rpow]
  exact le_of_eq <| congrArg (· ^ (1 / (2 : ℝ))) <|
    Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast ‖x i‖ 2

/-- Every complex normed space has Gaussian type `1` with constant `1` by the triangle
inequality. -/
theorem normedSpace_hasGaussianType_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    HasGaussianType E 1 1 := by
  refine ⟨zero_le_one, fun n x ↦ ?_⟩
  have h1 : complexGaussianSecondMoment x ≤ ∑ i : Fin n, ‖x i‖ := by
    have hsingle (i : Fin n) : complexGaussianSecondMoment (Pi.single i (x i)) ≤ ‖x i‖ := by
      rw [← complexGaussianSecondMoment_singleton (x i)]
      simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le
        (Pi.single i (x i)) (fun _ : Unit ↦ x i) zero_le_one fun φ ↦ by
          simp only [one_pow, one_mul, Fintype.sum_unique]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum_le (s : Finset (Fin n)) (f : Fin n → (Fin n → E)) :
        complexGaussianSecondMoment (∑ i ∈ s, f i) ≤
          ∑ i ∈ s, complexGaussianSecondMoment (f i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (complexGaussianSecondMoment_add_le _ _).trans (add_le_add_right ih _)
    calc complexGaussianSecondMoment x
        = complexGaussianSecondMoment (∑ i : Fin n, Pi.single i (x i)) := by congr 1; ext j; simp
      _ ≤ ∑ i : Fin n, complexGaussianSecondMoment (Pi.single i (x i)) := hsum_le _ _
      _ ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_le_sum fun i _ ↦ hsingle i
  simpa [Real.rpow_one] using h1

/-- Non-vacuity and non-tautology witnesses for `HasGaussianType` and `HasGaussianCotype` on the
nontrivial complex Hilbert space `ℂ`: `ℂ` has Gaussian type `2` and cotype `2` with constant `1`,
while Gaussian type `3` with constant `1` and Gaussian cotype `1` with constant `1` fail. -/
theorem exists_hasGaussianType_and_not :
    HasGaussianType ℂ 2 1 ∧ ¬ HasGaussianType ℂ 3 1 ∧
      HasGaussianCotype ℂ 2 1 ∧ ¬ HasGaussianCotype ℂ 1 1 := by
  refine ⟨innerProductSpace_hasGaussianType_two ℂ, ?_,
    innerProductSpace_hasGaussianCotype_two ℂ, ?_⟩
  · intro h
    have h2 := h.2 2 (fun _ ↦ (1 : ℂ))
    rw [complexGaussianSecondMoment_innerProductSpace] at h2
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, Real.one_rpow, one_mul, Real.sqrt_eq_rpow] at h2
    have hlt : (2 : ℝ) ^ (1 / (3 : ℝ)) < (2 : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    linarith
  · intro h
    have h2 := h.2 2 (fun _ ↦ (1 : ℂ))
    rw [complexGaussianSecondMoment_innerProductSpace] at h2
    simp only [norm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, div_one, Real.rpow_one, one_pow, one_mul] at h2
    have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h2
    rw [Real.mul_self_sqrt (by norm_num)] at hsq
    norm_num at hsq

end HilbertWitnesses

end TypeCotypeDefs

/-! ### Section 2: Kwapień–Hoffmann-Jørgensen Finite-Cotype Coincidence (`γ_∞ = γ`) -/

section KwapienHoffmannJorgensen

namespace GammaRadonifying

variable (H E : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `ℂ`-submodule of bounded operators `H →L[ℂ] E` realized by `γ`-radonifying operators
`TauCeti.GammaRadonifying H E`. -/
def carrier : Submodule ℂ (H →L[ℂ] E) :=
  (toContinuousLinearMapCLM H E).toLinearMap.range

variable {H E}

theorem carrier_def :
    carrier H E = (toContinuousLinearMapCLM H E).toLinearMap.range := (rfl)

@[simp, grind =]
theorem mem_carrier_iff {T : H →L[ℂ] E} :
    T ∈ carrier H E ↔ ∃ S : GammaRadonifying H E, S.toContinuousLinearMap = T := by
  simp [carrier_def]

/-- Every `γ`-radonifying operator maps into `GammaRadonifying.carrier H E`. -/
theorem toContinuousLinearMap_mem_carrier (S : GammaRadonifying H E) :
    S.toContinuousLinearMap ∈ carrier H E :=
  mem_carrier_iff.2 ⟨S, rfl⟩

/-- Every operator in `GammaRadonifying.carrier H E` has finite `γ_∞`-gauge. -/
theorem gammaInftyGauge_lt_top_of_mem_carrier {T : H →L[ℂ] E} (hT : T ∈ carrier H E) :
    gammaInftyGauge H E T < ∞ := by
  obtain ⟨S, rfl⟩ := mem_carrier_iff.1 hT
  rw [← GammaRadonifying.enorm_eq_gauge]
  exact eNorm_lt_top

end GammaRadonifying

section CotypeCoincidenceProof

/-- Complex Gaussian multiplier contraction: multiplying a circular complex Gaussian family by
bounded complex scalars `‖α i‖ ≤ R` (`0 ≤ R`) scales `complexGaussianSecondMoment` by `≤ R`. -/
private lemma complexGaussianSecondMoment_smul_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ι → E) (α : ι → ℂ) {R : ℝ} (hR : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R) :
    complexGaussianSecondMoment (fun i ↦ α i • x i) ≤ R * complexGaussianSecondMoment x := by
  refine complexGaussianSecondMoment_le_of_weakTwo_le _ _ hR fun φ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hα i) 2) (sq_nonneg _)

/-- Pointwise integral rewrite of `complexGaussianSecondMoment_smul_le` in terms of `circGauss`. -/
private lemma integral_norm_sq_circGauss_mul_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ι → E) (α : ι → ℂ) {R : ℝ} (hR : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R) :
    (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, (α i * circGauss g i) • x i‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ≤
      R ^ 2 * complexGaussianSecondMoment x ^ 2 := by
  have h1 := complexGaussianSecondMoment_smul_le x α hR hα
  have hsq := pow_le_pow_left₀ (complexGaussianSecondMoment_nonneg _) h1 2
  rw [mul_pow, complexGaussianSecondMoment_sq] at hsq
  refine (le_of_eq ?_).trans hsq
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← circGauss_def, mul_comm (α i), mul_smul]

/-- Continuity of `g ↦ circGauss g i` on `EuclideanSpace ℝ (ι × Fin 2)`. -/
private lemma continuous_circGauss {ι : Type*} [Finite ι] (i : ι) :
    Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i := by
  let _ := Fintype.ofFinite ι
  have h0 : Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (i, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, 0)).continuous
  have h1 : Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (i, 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, 1)).continuous
  simp_rw [circGauss_def]
  exact ((Complex.continuous_ofReal.comp h0).add
    (continuous_const.mul (Complex.continuous_ofReal.comp h1))).div_const _

/-- Every finite-dimensional orthogonal projection composition `T ∘L W.starProjection` lies in
`GammaRadonifying.carrier H E`. -/
private lemma comp_starProjection_mem_carrier {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : H →L[ℂ] E)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] :
    T ∘L W.starProjection ∈ GammaRadonifying.carrier H E := by
  let b := stdOrthonormalBasis ℂ W
  let w : Fin (Module.finrank ℂ W) → H := fun i ↦ (b i : H)
  let S : GammaRadonifying H E := ∑ i, GammaRadonifying.rankOne (w i) (T (w i))
  rw [GammaRadonifying.mem_carrier_iff]
  refine ⟨S, ?_⟩
  ext u
  rw [GammaRadonifying.coe_toContinuousLinearMap, GammaRadonifying.sum_apply, comp_apply]
  have hproj : W.starProjection u = ∑ i, ⟪w i, u⟫_ℂ • w i := by
    have hrepr := congrArg Subtype.val (b.sum_repr (W.orthogonalProjectionOnto u)).symm
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_sum] at hrepr
    rw [hrepr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, b.repr_apply_apply]
    have hinner : ⟪(b i : W), W.orthogonalProjectionOnto u⟫_ℂ = ⟪w i, u⟫_ℂ := by
      rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
      have hsub := W.starProjection_inner_eq_zero u (w i) (b i).2
      rw [inner_sub_left, sub_eq_zero] at hsub
      calc ⟪w i, W.starProjection u⟫_ℂ
          = star ⟪W.starProjection u, w i⟫_ℂ := (inner_conj_symm _ _).symm
        _ = star ⟪u, w i⟫_ℂ := congrArg star hsub.symm
        _ = ⟪w i, u⟫_ℂ := inner_conj_symm _ _
    rw [hinner]
  rw [hproj, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, GammaRadonifying.rankOne_apply]

/-- Bessel / Parseval identity on a finite orthonormal family `e`:
`‖∑ j, star (c j) • e j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2`. -/
private lemma norm_sq_sum_star_smul_orthonormal {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : ι → H} (he : Orthonormal ℂ e)
    (c : ι → ℂ) :
    ‖∑ j : ι, star (c j) • e j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, map_sum, Finset.sum_eq_single j]
  · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 he j j]
    simp [Complex.sq_norm, Complex.normSq_apply]
  · intro k _ hkj; rw [inner_smul_left, inner_smul_right, he.2 hkj.symm]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Single orthogonal step: if `T` is separated by `δ` from `GammaRadonifying.carrier H E` in
`gammaInftyGauge`, then for any finite-dimensional `W : Submodule ℂ H` there exist a
finite-dimensional subspace `U ≤ Wᗮ` and an orthonormal family `f` in `U` on which `T` has
Gaussian second moment strictly larger than `δ`. -/
private lemma exists_orthogonal_orthonormal_gt_of_notMem_carrier {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : H →L[ℂ] E} {δ : ℝ}
    (hsep : ∀ F ∈ GammaRadonifying.carrier H E, ENNReal.ofReal δ < gammaInftyGauge H E (T - F))
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] :
    ∃ (U : Submodule ℂ H) (_ : FiniteDimensional ℂ U) (d : ℕ) (f : Fin d → H),
      U ≤ Wᗮ ∧ (∀ s, f s ∈ U) ∧ Orthonormal ℂ f ∧
        δ < complexGaussianSecondMoment (fun s ↦ T (f s)) := by
  have hlt := hsep (T ∘L W.starProjection) (comp_starProjection_mem_carrier T W)
  rw [gammaInftyGauge_def, lt_iSup_iff] at hlt
  obtain ⟨r, hlt'⟩ := hlt
  rw [lt_iSup_iff] at hlt'
  obtain ⟨⟨e, he⟩, he_gt⟩ := hlt'
  have hmom_pos : 0 < complexGaussianSecondMoment (fun j ↦ (T - T ∘L W.starProjection) (e j)) := by
    by_contra hle
    rw [le_antisymm (not_lt.1 hle) (complexGaussianSecondMoment_nonneg _),
      ENNReal.ofReal_zero] at he_gt
    exact not_lt_bot he_gt
  have hmom_gt : δ < complexGaussianSecondMoment (fun j ↦ (T - T ∘L W.starProjection) (e j)) :=
    (ENNReal.ofReal_lt_ofReal_iff hmom_pos).1 he_gt
  let Q : H →L[ℂ] H := Wᗮ.starProjection
  have hQ_norm : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v ↦ by
    simpa only [Q, one_mul] using Wᗮ.norm_starProjection_apply_le v
  have hTQ (j : Fin r) : (T - T ∘L W.starProjection) (e j) = T (Q (e j)) := by
    rw [sub_apply, comp_apply, ← map_sub]
    exact congrArg T (W.starProjection_orthogonal_val (e j)).symm
  simp_rw [hTQ] at hmom_gt
  set U : Submodule ℂ H := Submodule.span ℂ (Set.range fun j ↦ Q (e j))
  have hU_fd : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hU_le : U ≤ Wᗮ := Submodule.span_le.2 <| by
    rintro _ ⟨j, rfl⟩; exact Wᗮ.starProjection_apply_mem (e j)
  let b := stdOrthonormalBasis ℂ U
  let f : Fin (Module.finrank ℂ U) → H := fun s ↦ (b s : H)
  have hf_orth : Orthonormal ℂ f := ⟨fun s ↦ b.orthonormal.1 s, fun _ _ h ↦ b.orthonormal.2 h⟩
  have hdom : complexGaussianSecondMoment (fun j ↦ T (Q (e j))) ≤
      ‖Q‖ * complexGaussianSecondMoment (fun s ↦ T (f s)) := by
    refine complexGaussianSecondMoment_le_of_weakTwo_le _ _ (norm_nonneg Q) fun φ ↦ ?_
    set z : H := ∑ s, star (φ (T (f s))) • f s
    have hQe (j : Fin r) : Q (e j) = ∑ s, ⟪f s, Q (e j)⟫_ℂ • f s := by
      simpa [f, b.repr_apply_apply] using
        congrArg Subtype.val (b.sum_repr ⟨Q (e j), Submodule.subset_span ⟨j, rfl⟩⟩).symm
    set ψ : StrongDual ℂ H := (innerSL ℂ z).comp Q
    have hφ (j : Fin r) : φ (T (Q (e j))) = ψ (e j) := by
      conv_lhs => rw [hQe j]
      rw [map_sum, map_sum]; change _ = ⟪z, Q (e j)⟫_ℂ; rw [sum_inner]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [map_smul, map_smul, smul_eq_mul, inner_smul_left]; simp [mul_comm]
    set u : H := ∑ j : Fin r, star (ψ (e j)) • e j
    have hu : ‖u‖ ^ 2 = ∑ j : Fin r, ‖ψ (e j)‖ ^ 2 :=
      norm_sq_sum_star_smul_orthonormal he (fun j ↦ ψ (e j))
    have hψu : (ψ u).re = ∑ j : Fin r, ‖ψ (e j)‖ ^ 2 := by
      rw [map_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_eq_mul]; simp [Complex.sq_norm, Complex.normSq_apply]
    have hsum_le : ∑ j : Fin r, ‖ψ (e j)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      have hle : ‖u‖ ^ 2 ≤ ‖ψ‖ * ‖u‖ := by
        rw [hu, ← hψu]; exact (Complex.re_le_norm _).trans (ψ.le_opNorm u)
      by_cases h0 : ‖u‖ = 0
      · rw [← hu, h0, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [← hu]; exact pow_le_pow_left₀ (norm_nonneg u)
          (le_of_mul_le_mul_right (by simpa only [sq] using hle)
            (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0))) 2
    calc ∑ j : Fin r, ‖φ (T (Q (e j)))‖ ^ 2
        = ∑ j : Fin r, ‖ψ (e j)‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hφ]
      _ ≤ ‖ψ‖ ^ 2 := hsum_le
      _ ≤ (‖Q‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ψ)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
            (by rw [innerSL_apply_norm, mul_comm])) 2
      _ = ‖Q‖ ^ 2 * ∑ s, ‖φ (T (f s))‖ ^ 2 := by
          rw [mul_pow, norm_sq_sum_star_smul_orthonormal hf_orth]
  refine ⟨U, hU_fd, Module.finrank ℂ U, f, hU_le, fun s ↦ (b s).2, hf_orth, ?_⟩
  calc δ < complexGaussianSecondMoment (fun j ↦ T (Q (e j))) := hmom_gt
    _ ≤ ‖Q‖ * complexGaussianSecondMoment (fun s ↦ T (f s)) := hdom
    _ ≤ 1 * complexGaussianSecondMoment (fun s ↦ T (f s)) :=
        mul_le_mul_of_nonneg_right hQ_norm (complexGaussianSecondMoment_nonneg _)
    _ = complexGaussianSecondMoment (fun s ↦ T (f s)) := one_mul _

/-- Inductive extraction of `N` pairwise orthogonal finite orthonormal blocks in `H` on each of
which `T` has Gaussian second moment strictly larger than `δ`. -/
private lemma exists_pairwise_orthogonal_blocks_gt {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : H →L[ℂ] E} {δ : ℝ}
    (hsep : ∀ F ∈ GammaRadonifying.carrier H E, ENNReal.ofReal δ < gammaInftyGauge H E (T - F))
    (N : ℕ) :
    ∃ (U : Fin N → Submodule ℂ H) (_ : ∀ k, FiniteDimensional ℂ (U k))
      (d : Fin N → ℕ) (f : ∀ k : Fin N, Fin (d k) → H),
      Pairwise (fun k l ↦ U k ⟂ U l) ∧ (∀ k s, f k s ∈ U k) ∧
        (∀ k, Orthonormal ℂ (f k)) ∧
        (∀ k, δ < complexGaussianSecondMoment (fun s ↦ T (f k s))) := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, Fin.elim0, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ N ih =>
    obtain ⟨U₀, hU₀_fd, d₀, f₀, hU₀_orth, hf₀_mem, hf₀_orth, hf₀_gt⟩ := ih
    let W : Submodule ℂ H := ⨆ k : Fin N, U₀ k
    have hW_fd : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup U₀
    obtain ⟨U_last, hU_last_fd, d_last, f_last, hU_last_le, hf_last_mem, hf_last_orth,
      hf_last_gt⟩ := exists_orthogonal_orthonormal_gt_of_notMem_carrier hsep W
    let U : Fin (N + 1) → Submodule ℂ H := Fin.snoc U₀ U_last
    have hU_last : U (Fin.last N) = U_last := by simp [U]
    have hU_cast (k : Fin N) : U k.castSucc = U₀ k := by simp [U]
    have hU_fd : ∀ k : Fin (N + 1), FiniteDimensional ℂ (U k) := fun k ↦
      Fin.lastCases (by rw [hU_last]; exact hU_last_fd)
        (fun k' ↦ by rw [hU_cast k']; exact hU₀_fd k') k
    let d : Fin (N + 1) → ℕ := Fin.snoc d₀ d_last
    have hd_last : d (Fin.last N) = d_last := by simp [d]
    have hd_cast (k : Fin N) : d k.castSucc = d₀ k := by simp [d]
    let f : ∀ k : Fin (N + 1), Fin (d k) → H :=
      Fin.lastCases
        (fun s ↦ f_last (Fin.cast hd_last s))
        (fun k s ↦ f₀ k (Fin.cast (hd_cast k) s))
    have hf_cast (k : Fin N) (s : Fin (d k.castSucc)) :
        f k.castSucc s = f₀ k (Fin.cast (hd_cast k) s) := by simp [f]
    have hf_last_eq (s : Fin (d (Fin.last N))) :
        f (Fin.last N) s = f_last (Fin.cast hd_last s) := by simp [f]
    have hlast_orth (k : Fin N) : U₀ k ⟂ U_last := Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv ↦
      (Submodule.mem_orthogonal W v).1 (hU_last_le hv) u (le_iSup U₀ k hu)
    have hU_orth : Pairwise fun k l : Fin (N + 1) ↦ U k ⟂ U l := by
      intro k l
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun l' _ ↦ ?_) l
        dsimp only; rw [hU_last, hU_cast l']
        exact (hlast_orth l').symm
      · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
        · intro _; rw [hU_cast k', hU_last]; exact hlast_orth k'
        · intro hne; rw [hU_cast k', hU_cast l']
          exact hU₀_orth fun h ↦ hne (congrArg Fin.castSucc h)
    refine ⟨U, hU_fd, d, f, hU_orth, ?_, ?_, ?_⟩
    · intro k
      refine Fin.lastCases
        (fun s ↦ by rw [hf_last_eq, hU_last]; exact hf_last_mem _)
        (fun k' s ↦ by rw [hf_cast, hU_cast k']; exact hf₀_mem k' _) k
    · intro k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · rw [show f (Fin.last N) = f_last ∘ Fin.cast hd_last from funext hf_last_eq]
        exact hf_last_orth.comp _ (Fin.castOrderIso hd_last).injective
      · rw [show f k'.castSucc = f₀ k' ∘ Fin.cast (hd_cast k') from funext (hf_cast k')]
        exact (hf₀_orth k').comp _ (Fin.castOrderIso (hd_cast k')).injective
    · intro k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · rw [show (fun s ↦ T (f (Fin.last N) s)) =
            (fun s ↦ T (f_last s)) ∘ (finCongr hd_last) from
          funext fun s ↦ congrArg T (hf_last_eq s), complexGaussianSecondMoment_comp_equiv]
        exact hf_last_gt
      · rw [show (fun s ↦ T (f k'.castSucc s)) =
            (fun s ↦ T (f₀ k' s)) ∘ (finCongr (hd_cast k')) from
          funext fun s ↦ congrArg T (hf_cast k' s), complexGaussianSecondMoment_comp_equiv]
        exact hf₀_gt k'

/-- Marginal equality along a single block `k`: the circular Gaussian sum over the slice
`s : Fin (d k)` inside the sigma space `Σ j, Fin (d j)` has expected squared norm equal to
`complexGaussianSecondMoment (v k) ^ 2`. -/
private lemma integral_block_slice_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} {d : Fin N → ℕ} (v : ∀ k : Fin N, Fin (d k) → E) (k : Fin N) :
    (∫ g : EuclideanSpace ℝ ((Σ j : Fin N, Fin (d j)) × Fin 2),
        ‖∑ s : Fin (d k), circGauss g ⟨k, s⟩ • v k s‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ((Σ j : Fin N, Fin (d j)) × Fin 2))) =
      complexGaussianSecondMoment (v k) ^ 2 := by
  let w : (Σ j : Fin N, Fin (d j)) → E := fun p ↦
    if h : p.1 = k then v k (Fin.cast (congrArg d h) p.2) else 0
  have hsum (g : EuclideanSpace ℝ ((Σ j : Fin N, Fin (d j)) × Fin 2)) :
      (∑ s : Fin (d k), circGauss g ⟨k, s⟩ • v k s) =
        ∑ p : Σ j : Fin N, Fin (d j), circGauss g p • w p := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun s _ ↦ by simp [w]
    · exact fun j _ hjk ↦ Finset.sum_eq_zero fun s _ ↦ by simp [w, hjk]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  simp_rw [hsum]
  rw [show (∫ g : EuclideanSpace ℝ ((Σ j : Fin N, Fin (d j)) × Fin 2),
        ‖∑ p : Σ j : Fin N, Fin (d j), circGauss g p • w p‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ((Σ j : Fin N, Fin (d j)) × Fin 2))) =
      complexGaussianSecondMoment w ^ 2 from by
    rw [complexGaussianSecondMoment_sq]
    exact integral_congr_ae (.of_forall fun g ↦ by simp_rw [circGauss_def])]
  congr 1
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le w (v k) zero_le_one
      fun φ ↦ by
        rw [one_pow, one_mul, Fintype.sum_sigma, Finset.sum_eq_single k]
        · exact (Finset.sum_congr rfl fun s _ ↦ by simp [w]).le
        · exact fun j _ hjk ↦ Finset.sum_eq_zero fun s _ ↦ by simp [w, hjk]
        · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  · simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le (v k) w zero_le_one
      fun φ ↦ by
        rw [one_pow, one_mul, Fintype.sum_sigma, Finset.sum_eq_single k]
        · exact (Finset.sum_congr rfl fun s _ ↦ by simp [w]).ge
        · exact fun j _ hjk ↦ Finset.sum_eq_zero fun s _ ↦ by simp [w, hjk]
        · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

/-- Finite-sum Minkowski inequality in `L^r` (`1 ≤ r`):
`(∑ k, (∫ g, f k g ∂μ) ^ r) ^ (1 / r) ≤ ∫ g, (∑ k, f k g ^ r) ^ (1 / r) ∂μ`. -/
private lemma rpow_sum_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {N : ℕ} {f : Fin N → Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf_nn : ∀ k g, 0 ≤ f k g) (hf_meas : ∀ k, Measurable (f k))
    (hf_int : ∀ k, Integrable (f k) μ)
    (hsum_int : Integrable (fun g ↦ (∑ k : Fin N, f k g ^ r) ^ (1 / r)) μ) :
    (∑ k : Fin N, (∫ g, f k g ∂μ) ^ r) ^ (1 / r) ≤
      ∫ g, (∑ k : Fin N, f k g ^ r) ^ (1 / r) ∂μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let F : Fin N → Ω → ℝ≥0∞ := fun k g ↦ ENNReal.ofReal (f k g)
  have hF_meas : AEMeasurable (Function.uncurry F) ((Measure.count : Measure (Fin N)).prod μ) :=
    (measurable_from_prod_countable_right fun k ↦
      ENNReal.measurable_ofReal.comp (hf_meas k)).aemeasurable
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin N))) (ν := μ) (f := F) hF_meas hr
  rw [lintegral_count, tsum_fintype] at hmink
  have hLHS : (∑ k : Fin N, (∫⁻ g, F k g ∂μ) ^ r) ^ (1 / r) =
      ENNReal.ofReal ((∑ k : Fin N, (∫ g, f k g ∂μ) ^ r) ^ (1 / r)) := by
    have hterm (k : Fin N) : (∫⁻ g, F k g ∂μ) ^ r = ENNReal.ofReal ((∫ g, f k g ∂μ) ^ r) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int k) (.of_forall (hf_nn k)),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hf_nn k)) hr_pos.le]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        Real.rpow_nonneg (integral_nonneg (hf_nn k)) r,
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (integral_nonneg (hf_nn k)) r)
        (one_div_nonneg.2 hr_pos.le)]
  have hRHS : (∫⁻ g, (∫⁻ k, F k g ^ r ∂Measure.count) ^ (1 / r) ∂μ) =
      ENNReal.ofReal (∫ g, (∑ k : Fin N, f k g ^ r) ^ (1 / r) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int
      (.of_forall fun g ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k g) r) _)]
    refine lintegral_congr fun g ↦ ?_
    rw [lintegral_count, tsum_fintype]
    have hsum_eq : ∑ k : Fin N, F k g ^ r = ∑ k : Fin N, ENNReal.ofReal (f k g ^ r) :=
      Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_rpow_of_nonneg (hf_nn k g) hr_pos.le
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k g) r,
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k g) r)
        (one_div_nonneg.2 hr_pos.le)]
  rw [hLHS, hRHS] at hmink
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun g ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k g) r) _)).1 hmink

/-- Concave-power expectation bound for the `2m`-th power sum of independent standard circular
complex Gaussians (`1 ≤ m`):
`𝔼_h [(∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ^ (1 / m)] ≤ N ^ (1 / m) * K_m ^ 2`,
together with integrability of the integrand. -/
private lemma integrable_and_integral_rpow_sum_circGauss_le {N m : ℕ} (hm : 1 ≤ m) :
    let Ωh := EuclideanSpace ℝ (Fin N × Fin 2)
    let μh := stdGaussian Ωh
    let S : Ωh → ℝ := fun h ↦ (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ^ (1 / (m : ℝ))
    Integrable S μh ∧
      ∫ h : Ωh, S h ∂μh ≤
        (N : ℝ) ^ (1 / (m : ℝ)) * ((gaussianKahaneConst m) ^ (2 * m)) ^ (1 / (m : ℝ)) := by
  intro Ωh μh S
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcirc_int (k : Fin N) : Integrable (fun h : Ωh ↦ ‖circGauss h k‖ ^ (2 * m)) μh :=
    (memLp_circGauss k (2 * m : ℕ) (ENNReal.natCast_ne_top _)).integrable_norm_pow (by omega)
  have hcirc_le (k : Fin N) :
      ∫ h : Ωh, ‖circGauss h k‖ ^ (2 * m) ∂μh ≤ (gaussianKahaneConst m) ^ (2 * m) := by
    have hk := (complexGaussian_kahane_even (fun i : Fin N ↦ if i = k then (1 : ℂ) else 0) hm).2
    have hmom1 :
        complexGaussianSecondMoment (fun i : Fin N ↦ if i = k then (1 : ℂ) else 0) = 1 := by
      rw [complexGaussianSecondMoment_innerProductSpace, Finset.sum_eq_single k]
      · simp
      · exact fun j _ hjk ↦ by simp [hjk]
      · exact fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim
    have hsum1 (h : Ωh) :
        (∑ i : Fin N, circGauss h i • (if i = k then (1 : ℂ) else 0)) = circGauss h k := by
      rw [Finset.sum_eq_single k]
      · simp
      · exact fun j _ hjk ↦ by simp [hjk]
      · exact fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim
    simp_rw [hsum1, hmom1, mul_one] at hk
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hnn : 0 ≤ ∫ h : Ωh, ‖circGauss h k‖ ^ (2 * m) ∂μh :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hk (2 * m)
    rwa [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul hnn,
      Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel h2m_pos.ne', Real.rpow_one] at hp
  have hsum_int : Integrable (fun h : Ωh ↦ ∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) μh :=
    integrable_finsetSum _ fun k _ ↦ hcirc_int k
  have hS_int : Integrable S μh := by
    refine ((integrable_const (1 : ℝ)).add hsum_int).mono' ?_ (.of_forall fun h ↦ ?_)
    · refine (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
      exact continuous_finsetSum _ fun k _ ↦ (continuous_norm.comp (continuous_circGauss k)).pow _
    · have S_nn : 0 ≤ ∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      dsimp only [S, Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg S_nn _)]
      rcases le_or_gt (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) 1 with hle1 | hgt1
      · exact (Real.rpow_le_one S_nn hle1 (by positivity)).trans (by linarith)
      · exact ((Real.rpow_le_rpow_of_exponent_le hgt1.le
          (div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le)).trans_eq
          (Real.rpow_one _)).trans (by linarith)
  refine ⟨hS_int, ?_⟩
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 / (m : ℝ))) :=
    Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le)
  have hj := hconc.le_map_integral
    (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
    (.of_forall fun h ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    hsum_int hS_int
  refine hj.trans ?_
  have hS_integral_le : ∫ h : Ωh, (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ∂μh ≤
      (N : ℝ) * (gaussianKahaneConst m) ^ (2 * m) := by
    rw [integral_finsetSum _ fun k _ ↦ hcirc_int k]
    exact (Finset.sum_le_sum fun k _ ↦ hcirc_le k).trans_eq (by simp)
  calc (∫ h : Ωh, (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ∂μh) ^ (1 / (m : ℝ))
      ≤ ((N : ℝ) * (gaussianKahaneConst m) ^ (2 * m)) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
          hS_integral_le (by positivity)
    _ = (N : ℝ) ^ (1 / (m : ℝ)) * ((gaussianKahaneConst m) ^ (2 * m)) ^ (1 / (m : ℝ)) :=
        Real.mul_rpow (Nat.cast_nonneg N) (pow_nonneg (gaussianKahaneConst_pos hm).le _)

/-- **Kwapień–Hoffmann-Jørgensen finite-cotype coincidence (`γ_∞(H, E) = γ(H, E)`).**
Let `H` be a complex inner product space and `E` a complete complex Banach space satisfying
`HasGaussianCotype E q C` for some `2 ≤ q < ∞`. Then every bounded operator `T : H →L[ℂ] E` with
`gammaInftyGauge H E T < ∞` belongs to `GammaRadonifying.carrier H E` (that is, lies in the
`γ`-norm closure of finite-rank operators). -/
theorem mem_gammaRadonifying_of_hasGaussianCotype {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {q C : ℝ} (hq : 2 ≤ q) (hcotype : HasGaussianCotype E q C)
    {T : H →L[ℂ] E} (hT : gammaInftyGauge H E T < ∞) :
    T ∈ GammaRadonifying.carrier H E := by
  by_contra hnotMem
  have hq_pos : 0 < q := by linarith
  -- Step 1: Uniform positive separation `δ > 0` from `GammaRadonifying.carrier H E`.
  let T_car : (gammaInftyGauge H E).Carrier := ⟨T, OperatorGauge.mem_finiteSubmodule.2 hT⟩
  let V : Set (gammaInftyGauge H E).Carrier :=
    {C | C.toContinuousLinearMap ∈ GammaRadonifying.carrier H E}
  have hV_closed : IsClosed V := isClosed_of_closure_subset fun C hC ↦ by
    have hseq (n : ℕ) := Metric.mem_closure_iff.1 hC (1 / ((n : ℝ) + 1)) (by positivity)
    choose D hD_mem hD_dist using hseq
    have hD_car (n : ℕ) : ∃ S : GammaRadonifying H E,
        S.toContinuousLinearMap = (D n).toContinuousLinearMap :=
      GammaRadonifying.mem_carrier_iff.1 (hD_mem n)
    choose S hS_eq using hD_car
    have hS_cauchy : CauchySeq S := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd_m : dist (D m) C < ε / 2 := by
        rw [dist_comm]
        exact (hD_dist m).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hN)
      have hd_n : dist C (D n) < ε / 2 :=
        (hD_dist n).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
      have hnorm_eq : ‖S m - S n‖ = ‖D m - D n‖ := by
        rw [← toReal_eNorm, ← toReal_eNorm, GammaRadonifying.enorm_eq_gauge,
          GammaRadonifying.toContinuousLinearMap_sub, hS_eq m, hS_eq n,
          OperatorGauge.Carrier.enorm_eq_gauge, OperatorGauge.Carrier.toContinuousLinearMap_sub]
      rw [dist_eq_norm, hnorm_eq, ← dist_eq_norm]
      exact (dist_triangle (D m) C (D n)).trans_lt (by linarith)
    obtain ⟨S_lim, hS_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
    have h1 : Tendsto (fun n ↦ (S n).toContinuousLinearMap) atTop
        (𝓝 S_lim.toContinuousLinearMap) := by
      have hc : Continuous (GammaRadonifying.toContinuousLinearMap (H := H) (X := E)) := by
        rw [show GammaRadonifying.toContinuousLinearMap (H := H) (X := E) =
            GammaRadonifying.toContinuousLinearMapCLM H E from
          funext fun R ↦ (GammaRadonifying.toContinuousLinearMapCLM_apply R).symm]
        exact (GammaRadonifying.toContinuousLinearMapCLM H E).continuous
      exact (hc.tendsto S_lim).comp hS_lim
    have h2 : Tendsto (fun n ↦ (D n).toContinuousLinearMap) atTop (𝓝 C.toContinuousLinearMap) := by
      have hd_tend : Tendsto D atTop (𝓝 C) := Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm]
        exact (hD_dist n).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
      have hc2 : Continuous
          (OperatorGauge.Carrier.toContinuousLinearMap (g := gammaInftyGauge H E)) := by
        rw [show OperatorGauge.Carrier.toContinuousLinearMap (g := gammaInftyGauge H E) =
            OperatorGauge.Carrier.toContinuousLinearMapL (gammaInftyGauge H E) from
          funext fun R ↦ (OperatorGauge.Carrier.toContinuousLinearMapL_apply R).symm]
        exact (OperatorGauge.Carrier.toContinuousLinearMapL (gammaInftyGauge H E)).continuous
      exact (hc2.tendsto C).comp hd_tend
    simp_rw [hS_eq] at h1
    exact GammaRadonifying.mem_carrier_iff.2 ⟨S_lim, tendsto_nhds_unique h1 h2⟩
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.1 hV_closed.isOpen_compl T_car hnotMem
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hsep : ∀ F ∈ GammaRadonifying.carrier H E,
      ENNReal.ofReal δ < gammaInftyGauge H E (T - F) := by
    intro F hF
    let F_car : (gammaInftyGauge H E).Carrier := ⟨F, OperatorGauge.mem_finiteSubmodule.2
      (GammaRadonifying.gammaInftyGauge_lt_top_of_mem_carrier hF)⟩
    have hnot_ball : F_car ∉ Metric.ball T_car δ₀ := fun hb ↦ hball hb hF
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hnot_ball
    have hgt : δ < ‖T_car - F_car‖ := (half_lt_self hδ₀_pos).trans_le hnot_ball
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub] at hgt
    have hfin : gammaInftyGauge H E (T - F) < ∞ := (T_car - F_car).gauge_lt_top
    rwa [← ENNReal.ofReal_lt_ofReal_iff (hδ_pos.trans hgt), ENNReal.ofReal_toReal hfin.ne] at hgt
  -- Step 2: Parameters `m = ⌈q⌉₊ ≥ 2`, `M = (gammaInftyGauge H E T).toReal`, and moment constant.
  set m : ℕ := ⌈q⌉₊
  have hq_le_m : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm_pos : (0 : ℝ) < m := hq_pos.trans_le hq_le_m
  have hm_ge1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  set M : ℝ := (gammaInftyGauge H E T).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  set μ1 : ℝ := (gaussianKahaneConst m) ^ (2 * m)
  set K_const : ℝ := C ^ 2 * M ^ 2 * μ1 ^ (1 / (m : ℝ))
  -- Step 3: Prove `(N : ℝ) ^ (2 / q) * δ ^ 2 ≤ K_const * (N : ℝ) ^ (1 / m)` for every `N`.
  have hN_bound (N : ℕ) :
      (N : ℝ) ^ (2 / q) * δ ^ 2 ≤ K_const * (N : ℝ) ^ (1 / (m : ℝ)) := by
    obtain ⟨U, _, d, f, hU_orth, hf_mem, hf_orth, hf_gt⟩ :=
      exists_pairwise_orthogonal_blocks_gt hsep N
    let Ι := Σ k : Fin N, Fin (d k)
    let f_tot : Ι → H := fun p ↦ f p.1 p.2
    have hf_tot_orth : Orthonormal ℂ f_tot := by
      refine ⟨fun p ↦ (hf_orth p.1).1 p.2, fun p₁ p₂ hne ↦ ?_⟩
      by_cases hk : p₁.1 = p₂.1
      · cases p₁ with | mk k₁ s₁ =>
        cases p₂ with | mk k₂ s₂ =>
        dsimp only at hk; subst hk
        exact (hf_orth k₁).2 fun hs ↦ hne (congrArg (Sigma.mk k₁) hs)
      · exact Submodule.isOrtho_iff_inner_eq.1 (hU_orth hk)
          _ (hf_mem p₁.1 p₁.2) _ (hf_mem p₂.1 p₂.2)
    have htot_moment : complexGaussianSecondMoment (fun p : Ι ↦ T (f_tot p)) ≤ M := by
      let σ : Fin (Fintype.card Ι) ≃ Ι := (Fintype.equivFin Ι).symm
      rw [← complexGaussianSecondMoment_comp_equiv σ (fun p ↦ T (f_tot p))]
      let e_tot : {g : Fin (Fintype.card Ι) → H // Orthonormal ℂ g} :=
        ⟨f_tot ∘ σ, hf_tot_orth.comp σ σ.injective⟩
      have hle_gauge :
          ENNReal.ofReal (complexGaussianSecondMoment (fun i ↦ T (e_tot.1 i))) ≤
            gammaInftyGauge H E T := by
        rw [gammaInftyGauge_def]
        exact le_iSup₂_of_le (Fintype.card Ι) e_tot le_rfl
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).1
        (hle_gauge.trans_eq (ENNReal.ofReal_toReal hT.ne).symm)
    set Ωg := EuclideanSpace ℝ (Ι × Fin 2)
    set μg := stdGaussian Ωg
    set Ωh := EuclideanSpace ℝ (Fin N × Fin 2)
    set μh := stdGaussian Ωh
    let X : Fin N → Ωg → E := fun k g ↦ ∑ s : Fin (d k), circGauss g ⟨k, s⟩ • T (f k s)
    let X_clm (k : Fin N) : Ωg →L[ℝ] E :=
      ∑ s : Fin (d k),
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨k, s⟩, 0)).smulRight (((1 / √2 : ℝ) : ℂ) • T (f k s)) +
         (EuclideanSpace.proj (𝕜 := ℝ) (⟨k, s⟩, 1)).smulRight ((Complex.I / √2) • T (f k s)))
    have hX_eq (k : Fin N) (g : Ωg) : X k g = X_clm k g := by
      simp only [X, X_clm, sum_apply, add_apply, smulRight_apply, circGauss_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change ((↑(g (⟨k, s⟩, 0)) + Complex.I * ↑(g (⟨k, s⟩, 1))) / ↑√2) • T (f k s) =
        g (⟨k, s⟩, 0) • (((1 / √2 : ℝ) : ℂ) • T (f k s)) +
          g (⟨k, s⟩, 1) • ((Complex.I / ↑√2) • T (f k s))
      rw [← Complex.coe_smul (g (⟨k, s⟩, 0)), ← Complex.coe_smul (g (⟨k, s⟩, 1)),
        smul_smul, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have hX_sq_meas (k : Fin N) : Measurable (fun g ↦ ‖X k g‖ ^ 2) := by
      simp_rw [hX_eq k]; exact ((continuous_norm.comp (X_clm k).continuous).pow 2).measurable
    have hX_sq_int (k : Fin N) : Integrable (fun g ↦ ‖X k g‖ ^ 2) μg := by
      simp_rw [hX_eq k]
      exact ((X_clm k).comp_memLp' (IsGaussian.memLp_id μg 2 (by simp))).integrable_norm_pow
        two_ne_zero
    have hX_sum_int : Integrable (fun g ↦ (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q)) μg := by
      have hmeas : AEStronglyMeasurable (fun g ↦ (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q)) μg := by
        have hcont : Continuous (fun g : Ωg ↦ (∑ k : Fin N, ‖X_clm k g‖ ^ q) ^ (2 / q)) :=
          (continuous_finsetSum _ fun k _ ↦
            (continuous_norm.comp (X_clm k).continuous).rpow_const
              fun _ ↦ Or.inr hq_pos.le).rpow_const fun _ ↦ Or.inr (by positivity)
        simpa only [← hX_eq] using hcont.aestronglyMeasurable
      refine (integrable_finsetSum Finset.univ fun k _ ↦ hX_sq_int k).mono' hmeas
        (.of_forall fun g ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _)]
      have hsq := pow_le_pow_left₀
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _)
        (Real.Lq_le_Lp_of_nonneg Finset.univ (fun (k : Fin N) _ ↦ norm_nonneg (X k g)) two_pos hq)
        2
      have hLHS_rew : ((∑ k : Fin N, ‖X k g‖ ^ q) ^ (1 / q)) ^ 2 =
          (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        congr 1; ring
      have hRHS_rew : ((∑ k : Fin N, ‖X k g‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
          ∑ k : Fin N, ‖X k g‖ ^ 2 := by
        rw [show ∑ k : Fin N, ‖X k g‖ ^ (2 : ℝ) = ∑ k : Fin N, ‖X k g‖ ^ 2 from
          Finset.sum_congr rfl fun k _ ↦ Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        norm_num
      rwa [hLHS_rew, hRHS_rew] at hsq
    -- Step 3a: Lower bound via `L^{q/2}` Minkowski inequality.
    have hmink : (N : ℝ) ^ (2 / q) * δ ^ 2 ≤
        ∫ g, (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) ∂μg := by
      have hstep1 : (N : ℝ) ^ (2 / q) * δ ^ 2 ≤
          (∑ k : Fin N, (∫ g, ‖X k g‖ ^ 2 ∂μg) ^ (q / 2)) ^ (1 / (q / 2)) := by
        have hblock (k : Fin N) : δ ^ 2 ≤ ∫ g, ‖X k g‖ ^ 2 ∂μg := by
          rw [show (∫ g, ‖X k g‖ ^ 2 ∂μg) =
            complexGaussianSecondMoment (fun s ↦ T (f k s)) ^ 2 from
              integral_block_slice_norm_sq (fun k s ↦ T (f k s)) k]
          exact pow_le_pow_left₀ hδ_pos.le (hf_gt k).le 2
        calc (N : ℝ) ^ (2 / q) * δ ^ 2
            = (∑ _k : Fin N, (δ ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) := by
                rw [Real.Lp_const_of_nonneg Finset.univ (sq_nonneg δ) (by positivity)]
                simp
          _ ≤ (∑ k : Fin N, (∫ g, ‖X k g‖ ^ 2 ∂μg) ^ (q / 2)) ^ (1 / (q / 2)) :=
                Real.rpow_le_rpow
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg δ) _)
                  (Finset.sum_le_sum fun k _ ↦
                    Real.rpow_le_rpow (sq_nonneg δ) (hblock k) (by positivity))
                  (by positivity)
      refine hstep1.trans ?_
      have hmink_raw := rpow_sum_integral_rpow_le (μ := μg) (f := fun k g ↦ ‖X k g‖ ^ 2)
        (by linarith : 1 ≤ q / 2) (fun _ _ ↦ sq_nonneg _) hX_sq_meas hX_sq_int
      have hpow_eq (g : Ωg) : (∑ k : Fin N, (‖X k g‖ ^ 2) ^ (q / 2)) ^ (1 / (q / 2)) =
          (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) := by
        rw [one_div_div]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.rpow_natCast ‖X k g‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      simp_rw [hpow_eq] at hmink_raw
      exact hmink_raw hX_sum_int
    -- Step 3b: Doubly Gaussian sum `Z' (g, h)` and multiplier contraction in `g` for fixed `h`.
    let Z' : Ωg × Ωh → E := fun gh ↦ ∑ k : Fin N, circGauss gh.2 k • X k gh.1
    have hZ_cont : Continuous Z' := by
      refine continuous_finsetSum _ fun k _ ↦ ?_
      have h1 : Continuous fun gh : Ωg × Ωh ↦ circGauss gh.2 k :=
        (continuous_circGauss k).comp continuous_snd
      have h2 : Continuous fun gh : Ωg × Ωh ↦ X k gh.1 := by
        simp_rw [hX_eq k]; exact (X_clm k).continuous.comp continuous_fst
      exact h1.smul h2
    let R_h : Ωh → ℝ := fun h ↦ (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))
    have hR_nn (h : Ωh) : 0 ≤ R_h h :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) _
    have hZ_rew (g : Ωg) (h : Ωh) :
        Z' (g, h) = ∑ p : Ι, (circGauss h p.1 * circGauss g p) • T (f_tot p) := by
      dsimp only [Z', X, Ι, f_tot]
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ (mul_smul _ _ _).symm
    have hZ_slice_int (h : Ωh) : Integrable (fun g : Ωg ↦ ‖Z' (g, h)‖ ^ 2) μg := by
      let U_h : Ωg →L[ℝ] E :=
        ∑ p : Ι,
          ((EuclideanSpace.proj (𝕜 := ℝ) (p, 0)).smulRight
              (((1 / √2 : ℝ) : ℂ) • (circGauss h p.1 • T (f_tot p))) +
           (EuclideanSpace.proj (𝕜 := ℝ) (p, 1)).smulRight
              ((Complex.I / √2) • (circGauss h p.1 • T (f_tot p))))
      have hU_eq (g : Ωg) : Z' (g, h) = U_h g := by
        rw [hZ_rew g h]
        simp only [U_h, sum_apply, add_apply, smulRight_apply, circGauss_def]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change (((↑(h (p.1, 0)) + Complex.I * ↑(h (p.1, 1))) / ↑√2) *
            ((↑(g (p, 0)) + Complex.I * ↑(g (p, 1))) / ↑√2)) • T (f_tot p) =
          g (p, 0) • (((1 / √2 : ℝ) : ℂ) •
              (((↑(h (p.1, 0)) + Complex.I * ↑(h (p.1, 1))) / ↑√2) • T (f_tot p))) +
            g (p, 1) • ((Complex.I / ↑√2) •
              (((↑(h (p.1, 0)) + Complex.I * ↑(h (p.1, 1))) / ↑√2) • T (f_tot p)))
        rw [← Complex.coe_smul (g (p, 0)), ← Complex.coe_smul (g (p, 1)),
          smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      simp_rw [hU_eq]
      exact (U_h.comp_memLp' (IsGaussian.memLp_id μg 2 (by simp))).integrable_norm_pow two_ne_zero
    have hslice_h (h : Ωh) :
        (∫ g : Ωg, ‖Z' (g, h)‖ ^ 2 ∂μg) ≤ R_h h ^ 2 * M ^ 2 := by
      simp_rw [fun g ↦ hZ_rew g h]
      have hα_le (p : Ι) : ‖circGauss h p.1‖ ≤ R_h h := by
        have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
        calc ‖circGauss h p.1‖
            = (‖circGauss h p.1‖ ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                  Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel h2m_pos.ne', Real.rpow_one]
          _ ≤ R_h h := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _)
                (Finset.single_le_sum (fun k _ ↦ pow_nonneg (norm_nonneg _) _)
                  (Finset.mem_univ p.1))
                (one_div_nonneg.2 h2m_pos.le)
      exact (integral_norm_sq_circGauss_mul_le (fun p : Ι ↦ T (f_tot p))
        (fun p : Ι ↦ circGauss h p.1) (hR_nn h) hα_le).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (complexGaussianSecondMoment_nonneg _) htot_moment 2)
          (sq_nonneg _))
    have hR_sq_eq (h : Ωh) :
        R_h h ^ 2 = (∑ k : Fin N, ‖circGauss h k‖ ^ (2 * m)) ^ (1 / (m : ℝ)) := by
      dsimp only [R_h]
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
      congr 1; push_cast; field_simp [hm_pos.ne']
    obtain ⟨hS_int, hS_bound⟩ := integrable_and_integral_rpow_sum_circGauss_le (N := N) hm_ge1
    have hR_sq_int : Integrable (fun h : Ωh ↦ R_h h ^ 2) μh := by
      simpa only [← hR_sq_eq] using hS_int
    have hR_sq_bound : ∫ h : Ωh, R_h h ^ 2 ∂μh ≤ (N : ℝ) ^ (1 / (m : ℝ)) * μ1 ^ (1 / (m : ℝ)) := by
      simpa only [← hR_sq_eq, μ1] using hS_bound
    have hZ_prod_int : Integrable (fun gh : Ωg × Ωh ↦ ‖Z' gh‖ ^ 2) (μg.prod μh) := by
      have hmeas : AEStronglyMeasurable (fun gh : Ωg × Ωh ↦ ‖Z' gh‖ ^ 2) (μg.prod μh) :=
        ((continuous_norm.comp hZ_cont).pow 2).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
      have hslice_enorm (h : Ωh) :
          ∫⁻ g : Ωg, ‖‖Z' (g, h)‖ ^ 2‖ₑ ∂μg ≤ ENNReal.ofReal (R_h h ^ 2 * M ^ 2) := by
        rw [show ∫⁻ g : Ωg, ‖‖Z' (g, h)‖ ^ 2‖ₑ ∂μg =
            ENNReal.ofReal (∫ g : Ωg, ‖Z' (g, h)‖ ^ 2 ∂μg) from by
          rw [ofReal_integral_eq_lintegral_ofReal (hZ_slice_int h) (.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun g ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]]
        exact ENNReal.ofReal_le_ofReal (hslice_h h)
      refine (lintegral_mono hslice_enorm).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hR_sq_int.mul_const (M ^ 2))
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    -- Step 3c: Combine Minkowski + pointwise Gaussian cotype + Fubini + contraction + Jensen.
    have hcotype_pt (g : Ωg) :
        (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) ≤ C ^ 2 * ∫ h : Ωh, ‖Z' (g, h)‖ ^ 2 ∂μh := by
      have hsq := pow_le_pow_left₀
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _)
        (hcotype.2 N (fun k ↦ X k g)) 2
      have hLHS_rew : ((∑ k : Fin N, ‖X k g‖ ^ q) ^ (1 / q)) ^ 2 =
          (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        congr 1; ring
      rw [hLHS_rew, mul_pow, complexGaussianSecondMoment_sq] at hsq
      exact hsq.trans_eq <| congrArg (C ^ 2 * ·) <|
        integral_congr_ae (.of_forall fun h ↦ by simp_rw [Z', circGauss_def])
    calc (N : ℝ) ^ (2 / q) * δ ^ 2
        ≤ ∫ g : Ωg, (∑ k : Fin N, ‖X k g‖ ^ q) ^ (2 / q) ∂μg := hmink
      _ ≤ ∫ g : Ωg, C ^ 2 * ∫ h : Ωh, ‖Z' (g, h)‖ ^ 2 ∂μh ∂μg :=
          integral_mono hX_sum_int (hZ_prod_int.integral_prod_left.const_mul _) hcotype_pt
      _ = C ^ 2 * ∫ g : Ωg, ∫ h : Ωh, ‖Z' (g, h)‖ ^ 2 ∂μh ∂μg := integral_const_mul _ _
      _ = C ^ 2 * ∫ h : Ωh, ∫ g : Ωg, ‖Z' (g, h)‖ ^ 2 ∂μg ∂μh := by
          rw [integral_integral_swap hZ_prod_int]
      _ ≤ C ^ 2 * ∫ h : Ωh, R_h h ^ 2 * M ^ 2 ∂μh :=
          mul_le_mul_of_nonneg_left
            (integral_mono hZ_prod_int.integral_prod_right (hR_sq_int.mul_const _) hslice_h)
            (sq_nonneg C)
      _ = C ^ 2 * M ^ 2 * ∫ h : Ωh, R_h h ^ 2 ∂μh := by rw [integral_mul_const]; ring
      _ ≤ C ^ 2 * M ^ 2 * ((N : ℝ) ^ (1 / (m : ℝ)) * μ1 ^ (1 / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hR_sq_bound (by positivity)
      _ = K_const * (N : ℝ) ^ (1 / (m : ℝ)) := by dsimp only [K_const]; ring
  -- Step 4: Contradiction as `N → ∞` because `2 / q - 1 / m ≥ 1 / q > 0`.
  have hexp_pos : 0 < 2 / q - 1 / (m : ℝ) := by
    have h1m : 1 / (m : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hq_pos hq_le_m
    have h1q : 0 < 1 / q := one_div_pos.2 hq_pos
    have h2q : 2 / q = 1 / q + 1 / q := by ring
    linarith
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (2 / q - 1 / (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN_gt⟩ := (htend.eventually (eventually_gt_atTop (max (K_const / δ ^ 2) 1))).exists
  have hN_pos : (0 : ℝ) < N := by
    by_contra hle
    have hN0 : N = 0 := by exact_mod_cast le_antisymm (not_lt.1 hle) (Nat.cast_nonneg N)
    rw [hN0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne'] at hN_gt
    linarith [le_max_right (K_const / δ ^ 2) 1]
  have hdiv : (N : ℝ) ^ (2 / q - 1 / (m : ℝ)) ≤ K_const / δ ^ 2 := by
    rw [Real.rpow_sub hN_pos,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (sq_pos_of_pos hδ_pos)]
    exact hN_bound N
  linarith [lt_of_le_of_lt (le_max_left (K_const / δ ^ 2) 1) hN_gt]

/-- **Existence and uniqueness of a `γ`-radonifying lift under finite Gaussian cotype.**
Under `HasGaussianCotype E q C` (`2 ≤ q`), every `T : H →L[ℂ] E` with `gammaInftyGauge H E T < ∞`
arises from a unique `S : GammaRadonifying H E` with `S.toContinuousLinearMap = T` and
`‖S‖ = (gammaInftyGauge H E T).toReal`. -/
theorem exists_gammaRadonifying_of_gammaInftyGauge_lt_top {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {q C : ℝ} (hq : 2 ≤ q) (hcotype : HasGaussianCotype E q C)
    {T : H →L[ℂ] E} (hT : gammaInftyGauge H E T < ∞) :
    ∃! S : GammaRadonifying H E,
      S.toContinuousLinearMap = T ∧ ‖S‖ = (gammaInftyGauge H E T).toReal := by
  obtain ⟨S, hS⟩ := GammaRadonifying.mem_carrier_iff.1
    (mem_gammaRadonifying_of_hasGaussianCotype hq hcotype hT)
  have hS_norm : ‖S‖ = (gammaInftyGauge H E T).toReal := by
    rw [← toReal_eNorm, GammaRadonifying.enorm_eq_gauge, hS]
  exact ⟨S, ⟨hS, hS_norm⟩, fun S' hS' ↦
    GammaRadonifying.toContinuousLinearMap_injective (hS'.1.trans hS.symm)⟩

end CotypeCoincidenceProof

end KwapienHoffmannJorgensen

end TauCeti
