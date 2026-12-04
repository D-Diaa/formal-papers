/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.WhitenedGramCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definite Unitary Seesaw Frames, Gram Decorrelation, and Span Share Bounds

Core constructions and Hilbert–Schmidt spectral inequalities for multi-translate definite unitary
seesaw frames in `valueMetric`-whitened Euclidean coordinates:

1. `valueMetric`-whitened coordinate isometries (`valueMetricWhitenEquiv`, `valueMetricFinEquiv`),
   exact unitary right-translation (`levelTranslate`), unramified split-place Hecke operators
   (`levelHeckeSplit`), and seesaw frame constructors (`whitenedOperatorSeesawFrame`,
   `whitenedSeesawFrame`).
2. Explicit off-diagonal Hilbert–Schmidt Gram decorrelation bounds (`gramOffDiagDefectSq T ≤ η₀²`)
   from local unramified spherical matrix-coefficient and Hecke-eigenvalue decay, plus the
   dimension-free Schur-test upper frame bound (`re_inner_gramFrameOp_le_of_schur_decorr`).
3. Uniform orthogonal-complement trace-share bounds (`spanOrthComplShare T W ≤ δ < 1`) from
   lower frame bounds on `gramFrameOp T = ∑_i T_i T_i^*` and congruence-cover corank bounds.

## References

* S. Rallis, *Injectivity properties of liftings associated to Weil representations*,
  Compositio Math. **52** (1984), no. 2, 139–169.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* P. Michel and A. Venkatesh, *The subconvexity problem for $\mathrm{GL}_2$*,
  Publ. Math. Inst. Hautes Études Sci. **111** (2010), 171–271.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013.
-/

noncomputable section
public section

open Finset Fintype LinearMap Matrix Module NumberField Real
open FiniteDimensional (completeSpace)
open Submodule (finrank_add_finrank_orthogonal finrank_le top_orthogonal_eq_bot mem_bot)
open PaperLib PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace PaperLib.SiegelWeil

/-! ### Section 1: `valueMetric`-Whitened Coordinates, Adelic Translates & Seesaw Frames -/


section SeesawFrameConstructors


private lemma linearIsometryEquiv_adjoint_eq_symm {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) : U.toLinearMap.adjoint = U.symm.toLinearMap := by
  refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  simpa using U.inner_map_map x (U.symm y)

private lemma hsNormSq_conj_linearIsometryEquiv {𝕜 H₁ H₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (U : F₁ ≃ₗᵢ[𝕜] F₂) (V : H₁ ≃ₗᵢ[𝕜] H₂) (A : H₁ →ₗ[𝕜] F₁) :
    hsNormSq (U.toLinearMap ∘ₗ A ∘ₗ V.symm.toLinearMap) = hsNormSq A := by
  classical
  let b := stdOrthonormalBasis 𝕜 H₁
  let b₂ : OrthonormalBasis (Fin (finrank 𝕜 H₁)) 𝕜 H₂ := b.map V
  rw [hsNormSq_eq_sum_norm_sq b₂, hsNormSq_eq_sum_norm_sq b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖U (A (V.symm (V (b k))))‖ ^ 2 = ‖A (b k)‖ ^ 2
  rw [V.symm_apply_apply, U.norm_map]

private lemma conj_crossGram_eq {𝕜 H₁ H₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (eSrc : H₁ ≃ₗᵢ[𝕜] H₂) (eTgt : F₁ ≃ₗᵢ[𝕜] F₂) (L : H₁ →ₗ[𝕜] F₁) (A₁ A₂ : F₁ →ₗ[𝕜] F₁) :
    (eTgt.toLinearMap ∘ₗ A₁ ∘ₗ L ∘ₗ eSrc.symm.toLinearMap).adjoint ∘ₗ
        (eTgt.toLinearMap ∘ₗ A₂ ∘ₗ L ∘ₗ eSrc.symm.toLinearMap) =
      eSrc.toLinearMap ∘ₗ (L.adjoint ∘ₗ A₁.adjoint ∘ₗ A₂ ∘ₗ L) ∘ₗ eSrc.symm.toLinearMap := by
  have hSrc : eSrc.symm.toLinearMap.adjoint = eSrc.toLinearMap := by
    simpa using linearIsometryEquiv_adjoint_eq_symm eSrc.symm
  have hTgt : eTgt.toLinearMap.adjoint = eTgt.symm.toLinearMap :=
    linearIsometryEquiv_adjoint_eq_symm eTgt
  have hTgt_comp : eTgt.symm.toLinearMap ∘ₗ eTgt.toLinearMap = LinearMap.id :=
    LinearMap.ext fun y ↦ eTgt.symm_apply_apply y
  simp only [LinearMap.adjoint_comp, hSrc, hTgt, LinearMap.comp_assoc]
  rw [show eTgt.symm.toLinearMap ∘ₗ eTgt.toLinearMap ∘ₗ A₂ ∘ₗ L ∘ₗ eSrc.symm.toLinearMap =
      A₂ ∘ₗ L ∘ₗ eSrc.symm.toLinearMap by rw [← LinearMap.comp_assoc, hTgt_comp, LinearMap.id_comp]]


private lemma conj_crossGram_mid_congr {𝕜 H₁ H₂ F₁ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    (eSrc : H₁ ≃ₗᵢ[𝕜] H₂) (L : H₁ →ₗ[𝕜] F₁) {B₁ B₂ B₃ : F₁ →ₗ[𝕜] F₁} (h : B₁ ∘ₗ B₂ = B₃) :
    eSrc.toLinearMap ∘ₗ (L.adjoint ∘ₗ B₁ ∘ₗ B₂ ∘ₗ L) ∘ₗ eSrc.symm.toLinearMap =
      eSrc.toLinearMap ∘ₗ (L.adjoint ∘ₗ B₃ ∘ₗ L) ∘ₗ eSrc.symm.toLinearMap := by
  rw [← h]; simp only [LinearMap.comp_assoc]


end SeesawFrameConstructors

/-! ### Section 2: Gram Hilbert–Schmidt Off-Diagonal Decorrelation Bounds -/

section HilbertSchmidtDecorrelation

/-- **Single-Pair Cross-Gram Hilbert–Schmidt Decorrelation Bound**: if `‖L φ‖ ≤ M_L * ‖φ‖` and
`‖⟪L φ, B (L ψ)⟫‖ ≤ ε * ‖L φ‖ * ‖L ψ‖`, then
`hsNormSq (L^* ∘ B ∘ L) ≤ ε ^ 2 * M_L ^ 2 * hsNormSq L ≤ ε ^ 2 * M_L ^ 4 * finrank ℂ H`,
and for injective `L`, `hsNormSq ((whitenMap L)^* ∘ B ∘ whitenMap L) ≤ ε ^ 2 * finrank ℂ H`. -/
theorem hsNormSq_crossGram_le_of_matrixCoeff_bound {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : H →ₗ[ℂ] F) (B : F →ₗ[ℂ] F) {M_L ε : ℝ} (hM : 0 ≤ M_L) (hε : 0 ≤ ε)
    (hL_up : ∀ φ : H, ‖L φ‖ ≤ M_L * ‖φ‖)
    (hB : ∀ φ ψ : H, ‖inner ℂ (L φ) (B (L ψ))‖ ≤ ε * ‖L φ‖ * ‖L ψ‖) :
    hsNormSq (L.adjoint ∘ₗ B ∘ₗ L) ≤ ε ^ 2 * M_L ^ 2 * hsNormSq L ∧
      hsNormSq (L.adjoint ∘ₗ B ∘ₗ L) ≤ ε ^ 2 * M_L ^ 4 * (finrank ℂ H : ℝ) ∧
      (Function.Injective L →
        hsNormSq ((whitenMap L).adjoint ∘ₗ B ∘ₗ whitenMap L) ≤ ε ^ 2 * (finrank ℂ H : ℝ)) := by
  classical
  let b := stdOrthonormalBasis ℂ H
  have hvec : ∀ ψ : H, ‖(L.adjoint ∘ₗ B ∘ₗ L) ψ‖ ≤ ε * M_L * ‖L ψ‖ := fun ψ ↦ by
    let u := (L.adjoint ∘ₗ B ∘ₗ L) ψ
    have hsq : ‖u‖ ^ 2 ≤ ε * M_L * ‖L ψ‖ * ‖u‖ := by
      have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ (L u) (B (L ψ))) := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
        change RCLike.re (inner ℂ u (L.adjoint (B (L ψ)))) = _
        rw [LinearMap.adjoint_inner_right]
      calc ‖u‖ ^ 2 = RCLike.re (inner ℂ (L u) (B (L ψ))) := h1
        _ ≤ ‖inner ℂ (L u) (B (L ψ))‖ := RCLike.re_le_norm _
        _ ≤ ε * ‖L u‖ * ‖L ψ‖ := hB u ψ
        _ ≤ ε * (M_L * ‖u‖) * ‖L ψ‖ := by gcongr; exact hL_up u
        _ = ε * M_L * ‖L ψ‖ * ‖u‖ := by ring
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  have hhs1 : hsNormSq (L.adjoint ∘ₗ B ∘ₗ L) ≤ ε ^ 2 * M_L ^ 2 * hsNormSq L := by
    rw [hsNormSq_eq_sum_norm_sq b, hsNormSq_eq_sum_norm_sq b, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := pow_le_pow_left₀ (norm_nonneg _) (hvec (b k)) 2
    linarith [show (ε * M_L * ‖L (b k)‖) ^ 2 = ε ^ 2 * M_L ^ 2 * ‖L (b k)‖ ^ 2 by ring]
  have hhsL : hsNormSq L ≤ M_L ^ 2 * (finrank ℂ H : ℝ) := by
    rw [hsNormSq_eq_sum_norm_sq b]
    calc ∑ k : Fin (finrank ℂ H), ‖L (b k)‖ ^ 2
        ≤ ∑ k : Fin (finrank ℂ H), (M_L * ‖b k‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hL_up (b k)) 2
      _ = M_L ^ 2 * (finrank ℂ H : ℝ) := by
          simp [b.orthonormal.1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hhs2 : hsNormSq (L.adjoint ∘ₗ B ∘ₗ L) ≤ ε ^ 2 * M_L ^ 4 * (finrank ℂ H : ℝ) := by
    have := mul_le_mul_of_nonneg_left hhsL (mul_nonneg (sq_nonneg ε) (sq_nonneg M_L))
    linarith [show ε ^ 2 * M_L ^ 2 * (M_L ^ 2 * (finrank ℂ H : ℝ)) =
      ε ^ 2 * M_L ^ 4 * (finrank ℂ H : ℝ) by ring]
  refine ⟨hhs1, hhs2, fun hinj ↦ ?_⟩
  have hW_norm : ∀ x : H, ‖whitenMap L x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), inner_whitenMap_eq_of_injective L hinj]
  have hW_vec : ∀ x : H, ‖((whitenMap L).adjoint ∘ₗ B ∘ₗ whitenMap L) x‖ ≤ ε * ‖x‖ := fun x ↦ by
    let u := ((whitenMap L).adjoint ∘ₗ B ∘ₗ whitenMap L) x
    obtain ⟨φ, hφ⟩ : ∃ φ : H, L φ = whitenMap L u := ⟨gramInvSqrt L u, rfl⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : H, L ψ = whitenMap L x := ⟨gramInvSqrt L x, rfl⟩
    have hsq : ‖u‖ ^ 2 ≤ ε * ‖x‖ * ‖u‖ := by
      have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ (whitenMap L u) (B (whitenMap L x))) := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
        change RCLike.re (inner ℂ u ((whitenMap L).adjoint (B (whitenMap L x)))) = _
        rw [LinearMap.adjoint_inner_right]
      calc ‖u‖ ^ 2 = RCLike.re (inner ℂ (L φ) (B (L ψ))) := by rw [h1, hφ, hψ]
        _ ≤ ‖inner ℂ (L φ) (B (L ψ))‖ := RCLike.re_le_norm _
        _ ≤ ε * ‖L φ‖ * ‖L ψ‖ := hB φ ψ
        _ = ε * ‖u‖ * ‖x‖ := by rw [hφ, hψ, hW_norm u, hW_norm x]
        _ = ε * ‖x‖ * ‖u‖ := by ring
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  rw [hsNormSq_eq_sum_norm_sq b]
  calc ∑ k : Fin (finrank ℂ H), ‖((whitenMap L).adjoint ∘ₗ B ∘ₗ whitenMap L) (b k)‖ ^ 2
      ≤ ∑ k : Fin (finrank ℂ H), (ε * ‖b k‖) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hW_vec (b k)) 2
    _ = ε ^ 2 * (finrank ℂ H : ℝ) := by
        simp [b.orthonormal.1, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abstract_seesaw_gramOffDiagDefectSq_le {ι H₀ H F₀ F : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [FiniteDimensional ℂ H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (eSrc : H₀ ≃ₗᵢ[ℂ] H) (eTgt : F₀ ≃ₗᵢ[ℂ] F) (L : H₀ →ₗ[ℂ] F₀) (A : ι → F₀ →ₗ[ℂ] F₀)
    {M_L r_src r_tgt : ℝ} (hM : 0 ≤ M_L) (hL_up : ∀ φ : H₀, ‖L φ‖ ≤ M_L * ‖φ‖)
    (hr_src : (finrank ℂ H₀ : ℝ) = r_src) (hr_tgt : (finrank ℂ F : ℝ) = r_tgt)
    (β : ι → ι → ℝ) (hβ0 : ∀ i j, i ≠ j → 0 ≤ β i j)
    (hdecay : ∀ i j, i ≠ j → ∀ φ ψ : H₀,
      ‖inner ℂ (L φ) (((A i).adjoint ∘ₗ A j) (L ψ))‖ ≤ β i j * ‖L φ‖ * ‖L ψ‖) :
    let T : ι → H →ₗ[ℂ] F := fun i ↦ eTgt.toLinearMap ∘ₗ A i ∘ₗ L ∘ₗ eSrc.symm.toLinearMap
    gramOffDiagDefectSq T ≤
        (M_L ^ 2 * hsNormSq L / r_tgt) * ∑ i : ι, ∑ j ∈ univ.erase i, β i j ^ 2 ∧
      gramOffDiagDefectSq T ≤
        (r_src * M_L ^ 4 / r_tgt) * ∑ i : ι, ∑ j ∈ univ.erase i, β i j ^ 2 := by
  intro T
  have hcross_eq : ∀ i j, hsNormSq ((T i).adjoint ∘ₗ T j) =
      hsNormSq (L.adjoint ∘ₗ ((A i).adjoint ∘ₗ A j) ∘ₗ L) := fun i j ↦ by
    rw [conj_crossGram_eq eSrc eTgt L (A i) (A j),
      show L.adjoint ∘ₗ (A i).adjoint ∘ₗ A j ∘ₗ L = L.adjoint ∘ₗ ((A i).adjoint ∘ₗ A j) ∘ₗ L by
        simp only [LinearMap.comp_assoc]]
    exact hsNormSq_conj_linearIsometryEquiv eSrc eSrc _
  have hgen : ∀ {C_fac : ℝ},
      (∀ i j, i ≠ j → hsNormSq ((T i).adjoint ∘ₗ T j) ≤ C_fac * β i j ^ 2) →
      gramOffDiagDefectSq T ≤ (C_fac / r_tgt) * ∑ i : ι, ∑ j ∈ univ.erase i, β i j ^ 2 :=
    fun {C_fac} hcr ↦ by
      rw [gramOffDiagDefectSq_eq_sum, hr_tgt, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (hr_tgt ▸ Nat.cast_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hcr i j (Finset.ne_of_mem_erase hj).symm
  refine ⟨hgen fun i j hij ↦ ?_, hgen fun i j hij ↦ ?_⟩
  · rw [hcross_eq i j]
    have hb := (hsNormSq_crossGram_le_of_matrixCoeff_bound L ((A i).adjoint ∘ₗ A j) hM
      (hβ0 i j hij) hL_up (hdecay i j hij)).1
    linarith [show β i j ^ 2 * M_L ^ 2 * hsNormSq L = M_L ^ 2 * hsNormSq L * β i j ^ 2 by ring]
  · rw [hcross_eq i j]
    have hb := (hsNormSq_crossGram_le_of_matrixCoeff_bound L ((A i).adjoint ∘ₗ A j) hM
      (hβ0 i j hij) hL_up (hdecay i j hij)).2.1
    rw [hr_src] at hb
    linarith [show β i j ^ 2 * M_L ^ 4 * r_src = r_src * M_L ^ 4 * β i j ^ 2 by ring]

private lemma eigenbasis_inner_and_decay {H F Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype Ω]
    (L : H →ₗ[ℂ] F) (A₁ A₂ : F →ₗ[ℂ] F) (b : OrthonormalBasis Ω ℂ F) (lam₁ lam₂ : Ω → ℂ)
    (heig₁ : ∀ α, A₁.adjoint (b α) = star (lam₁ α) • b α)
    (heig₂ : ∀ α, A₂.adjoint (b α) = star (lam₂ α) • b α) :
    (∀ φ ψ, inner ℂ (A₁ (L φ)) (A₂ (L ψ)) =
        ∑ α : Ω, star (lam₁ α) * lam₂ α * inner ℂ (L φ) (b α) * inner ℂ (b α) (L ψ)) ∧
      (∀ {β : ℝ}, 0 ≤ β → (∀ α : Ω, (∀ φ : H, inner ℂ (b α) (L φ) = 0) ∨
          ‖star (lam₁ α) * lam₂ α‖ ≤ β) →
        ∀ φ ψ : H, ‖inner ℂ (L φ) ((A₁.adjoint ∘ₗ A₂) (L ψ))‖ ≤ β * ‖L φ‖ * ‖L ψ‖) := by
  have hinner : ∀ φ ψ, inner ℂ (A₁ (L φ)) (A₂ (L ψ)) =
      ∑ α : Ω, star (lam₁ α) * lam₂ α * inner ℂ (L φ) (b α) * inner ℂ (b α) (L ψ) := fun φ ψ ↦ by
    rw [← b.sum_inner_mul_inner (A₁ (L φ)) (A₂ (L ψ))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h1 : inner ℂ (A₁ (L φ)) (b α) = star (lam₁ α) * inner ℂ (L φ) (b α) := by
      rw [← LinearMap.adjoint_inner_right, heig₁ α, inner_smul_right]
    have h2 : inner ℂ (b α) (A₂ (L ψ)) = lam₂ α * inner ℂ (b α) (L ψ) := by
      rw [← LinearMap.adjoint_inner_left, heig₂ α, inner_smul_left]; simp
    rw [h1, h2]; ring
  refine ⟨hinner, fun {β} hβ hspec φ ψ ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hinner φ ψ]
  have hterm : ∀ α : Ω,
      ‖star (lam₁ α) * lam₂ α * inner ℂ (L φ) (b α) * inner ℂ (b α) (L ψ)‖ ≤
        β * (‖inner ℂ (b α) (L φ)‖ * ‖inner ℂ (b α) (L ψ)‖) := fun α ↦ by
    rcases hspec α with h0 | hle
    · have h0' : inner ℂ (L φ) (b α) = 0 := by rw [← inner_conj_symm, h0, map_zero]
      simp [h0, h0']
    · rw [norm_mul, norm_mul, show ‖inner ℂ (L φ) (b α)‖ = ‖inner ℂ (b α) (L φ)‖ by
        rw [← inner_conj_symm, RCLike.norm_conj], mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs : ∑ α : Ω, ‖inner ℂ (b α) (L φ)‖ * ‖inner ℂ (b α) (L ψ)‖ ≤ ‖L φ‖ * ‖L ψ‖ := by
    have hsq := sum_mul_sq_le_sq_mul_sq univ (fun α : Ω ↦ ‖inner ℂ (b α) (L φ)‖)
      (fun α : Ω ↦ ‖inner ℂ (b α) (L ψ)‖)
    rw [b.sum_sq_norm_inner_right (L φ), b.sum_sq_norm_inner_right (L ψ)] at hsq
    exact (le_sqrt_of_sq_le hsq).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)])
  calc ‖∑ α : Ω, star (lam₁ α) * lam₂ α * inner ℂ (L φ) (b α) * inner ℂ (b α) (L ψ)‖
      ≤ ∑ α : Ω, ‖star (lam₁ α) * lam₂ α * inner ℂ (L φ) (b α) * inner ℂ (b α) (L ψ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α : Ω, β * (‖inner ℂ (b α) (L φ)‖ * ‖inner ℂ (b α) (L ψ)‖) :=
        Finset.sum_le_sum fun α _ ↦ hterm α
    _ = β * ∑ α : Ω, ‖inner ℂ (b α) (L φ)‖ * ‖inner ℂ (b α) (L ψ)‖ := (Finset.mul_sum ..).symm
    _ ≤ β * (‖L φ‖ * ‖L ψ‖) := mul_le_mul_of_nonneg_left hcs hβ
    _ = β * ‖L φ‖ * ‖L ψ‖ := by ring


private lemma gramFrameOp_eq {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F) :
    gramFrameOp T = ∑ i : ι, T i ∘ₗ (T i).adjoint := rfl

private lemma spanOrthComplShare_eq {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) :
    spanOrthComplShare T M =
      have _ := completeSpace 𝕜 Mᗮ; have _ := completeSpace 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ
      hsNormSq (Mᗮ.starProjection.toLinearMap ∘ₗ
        (⨆ i : ι, LinearMap.range (T i))ᗮ.starProjection.toLinearMap) / (finrank 𝕜 Mᗮ : ℝ) := rfl

/-- **Dimension-Free Schur-Test Upper Frame Bound**: if every block satisfies `‖T i x‖ ≤ M * ‖x‖`
and off-diagonal inner products obey `‖⟪T i x, T j y⟫‖ ≤ ε i j * ‖T i x‖ * ‖T j y‖`
(`0 ≤ ε i j`) with symmetrized row sums `∑_{j ≠ i} (ε i j + ε j i) / 2 ≤ ρ`, then the frame
operator `gramFrameOp T = ∑_i T_i T_i^*` obeys
`Re ⟪y, gramFrameOp T y⟫ ≤ M ^ 2 * (1 + ρ) * ‖y‖ ^ 2`. -/
theorem re_inner_gramFrameOp_le_of_schur_decorr {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F) {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (hup : ∀ i (x : H i), ‖T i x‖ ≤ M * ‖x‖) (ε : ι → ι → ℝ)
    (hε0 : ∀ i j, i ≠ j → 0 ≤ ε i j)
    (hcross : ∀ i j, i ≠ j → ∀ (x : H i) (y : H j),
      ‖inner 𝕜 (T i x) (T j y)‖ ≤ ε i j * ‖T i x‖ * ‖T j y‖)
    (hrow : ∀ i : ι, ∑ j ∈ univ.erase i, (ε i j + ε j i) / 2 ≤ ρ) (y : F) :
    RCLike.re (inner 𝕜 y (gramFrameOp T y)) ≤ M ^ 2 * (1 + ρ) * ‖y‖ ^ 2 := by
  let u : ∀ i, H i := fun i ↦ (T i).adjoint y
  have hS_eq : RCLike.re (inner 𝕜 y (gramFrameOp T y)) = ∑ i : ι, ‖u i‖ ^ 2 := by
    simp only [gramFrameOp_eq, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hsum_norm_sq :
      ‖∑ i : ι, T i (u i)‖ ^ 2 ≤ (1 + ρ) * ∑ i : ι, ‖T i (u i)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum, map_sum]
    have hsplit : (∑ i : ι, ∑ j : ι, RCLike.re (inner 𝕜 (T i (u i)) (T j (u j)))) =
        (∑ i : ι, ‖T i (u i)‖ ^ 2) +
          ∑ i : ι, ∑ j ∈ univ.erase i, RCLike.re (inner 𝕜 (T i (u i)) (T j (u j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), norm_sq_eq_re_inner (𝕜 := 𝕜)]
    rw [hsplit]
    have hpt : ∀ i : ι, ∀ j ∈ univ.erase i,
        RCLike.re (inner 𝕜 (T i (u i)) (T j (u j))) ≤
          (ε i j / 2) * ‖T i (u i)‖ ^ 2 + (ε i j / 2) * ‖T j (u j)‖ ^ 2 := fun i j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hc := (RCLike.re_le_norm _).trans (hcross i j hij (u i) (u j))
      have ham : ‖T i (u i)‖ * ‖T j (u j)‖ ≤ (‖T i (u i)‖ ^ 2 + ‖T j (u j)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖T i (u i)‖ - ‖T j (u j)‖)]
      have hmul := mul_le_mul_of_nonneg_left ham (hε0 i j hij)
      linarith
    have hswap : (∑ i : ι, ∑ j ∈ univ.erase i, (ε i j / 2) * ‖T j (u j)‖ ^ 2) =
        ∑ i : ι, ∑ j ∈ univ.erase i, (ε j i / 2) * ‖T i (u i)‖ ^ 2 := by
      have hite : ∀ f : ι → ι → ℝ,
          (∑ i : ι, ∑ j ∈ univ.erase i, f i j) =
            ∑ i : ι, ∑ j : ι, if j = i then 0 else f i j := fun f ↦
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
      rw [hite, hite, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hji : i = j <;> simp [hji, eq_comm]
    have hoff : (∑ i : ι, ∑ j ∈ univ.erase i, RCLike.re (inner 𝕜 (T i (u i)) (T j (u j)))) ≤
        ρ * ∑ i : ι, ‖T i (u i)‖ ^ 2 := by
      calc ∑ i : ι, ∑ j ∈ univ.erase i, RCLike.re (inner 𝕜 (T i (u i)) (T j (u j)))
          ≤ ∑ i : ι, ∑ j ∈ univ.erase i,
              ((ε i j / 2) * ‖T i (u i)‖ ^ 2 + (ε i j / 2) * ‖T j (u j)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hpt i j hj
        _ = (∑ i : ι, ∑ j ∈ univ.erase i, (ε i j / 2) * ‖T i (u i)‖ ^ 2) +
              (∑ i : ι, ∑ j ∈ univ.erase i, (ε i j / 2) * ‖T j (u j)‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
        _ = ∑ i : ι, (∑ j ∈ univ.erase i, (ε i j + ε j i) / 2) * ‖T i (u i)‖ ^ 2 := by
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i : ι, ρ * ‖T i (u i)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
        _ = ρ * ∑ i : ι, ‖T i (u i)‖ ^ 2 := (Finset.mul_sum ..).symm
    linarith
  have hT_le_M : ∑ i : ι, ‖T i (u i)‖ ^ 2 ≤ M ^ 2 * ∑ i : ι, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hup i (u i)) 2
    rwa [mul_pow] at hi
  have hcs_y : (∑ i : ι, ‖u i‖ ^ 2) ^ 2 ≤ ‖y‖ ^ 2 * ‖∑ i : ι, T i (u i)‖ ^ 2 := by
    have hinner_y : ∑ i : ι, ‖u i‖ ^ 2 = RCLike.re (inner 𝕜 y (∑ i : ι, T i (u i))) := by
      rw [inner_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := 𝕜)]
    have hle : ∑ i : ι, ‖u i‖ ^ 2 ≤ ‖y‖ * ‖∑ i : ι, T i (u i)‖ :=
      hinner_y ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle 2
    rwa [mul_pow] at hsq
  rw [hS_eq]
  have hsum_nn : 0 ≤ ∑ i : ι, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hcomb : (∑ i : ι, ‖u i‖ ^ 2) ^ 2 ≤
        M ^ 2 * (1 + ρ) * ‖y‖ ^ 2 * ∑ i : ι, ‖u i‖ ^ 2 := by
      have h1 : ‖∑ i : ι, T i (u i)‖ ^ 2 ≤ (1 + ρ) * (M ^ 2 * ∑ i : ι, ‖u i‖ ^ 2) :=
        hsum_norm_sq.trans (mul_le_mul_of_nonneg_left hT_le_M (by linarith))
      have h2 := hcs_y.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      linarith [show ‖y‖ ^ 2 * ((1 + ρ) * (M ^ 2 * ∑ i : ι, ‖u i‖ ^ 2)) =
        M ^ 2 * (1 + ρ) * ‖y‖ ^ 2 * ∑ i : ι, ‖u i‖ ^ 2 by ring]
    nlinarith

end HilbertSchmidtDecorrelation

/-! ### Section 3: Uniform Orthogonal-Complement Share Bounds from `∑_i T_i T_i^*` -/

section FrameSpanOrthComplShare

variable {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, FiniteDimensional 𝕜 (H i)]

private abbrev projLM (S : Submodule 𝕜 F) [CompleteSpace S] : F →ₗ[𝕜] F :=
  S.starProjection.toLinearMap

private lemma adjoint_projLM (S : Submodule 𝕜 F) [CompleteSpace S] :
    (projLM S).adjoint = projLM S :=
  LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
    rw [LinearMap.adjoint_inner_right]; exact S.inner_starProjection_left_eq_right x y

omit [FiniteDimensional 𝕜 F] in
private lemma projLM_comp_self (S : Submodule 𝕜 F) [CompleteSpace S] :
    projLM S ∘ₗ projLM S = projLM S :=
  LinearMap.ext fun x ↦ S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)

private lemma re_trace_adj_comp_eq_hsNormSq (L : F →ₗ[𝕜] F) :
    RCLike.re (LinearMap.trace 𝕜 F (L.adjoint ∘ₗ L)) = hsNormSq L := by
  classical
  let b := stdOrthonormalBasis 𝕜 F
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, Matrix.trace, map_sum,
    hsNormSq_eq_sum_norm_sq b L]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    norm_sq_eq_re_inner (𝕜 := 𝕜)]

private lemma re_trace_projLM_comp_eq_sum (S : Submodule 𝕜 F) [CompleteSpace S]
    (A : F →ₗ[𝕜] F) :
    RCLike.re (LinearMap.trace 𝕜 F (projLM S ∘ₗ A)) =
      ∑ k : Fin (finrank 𝕜 S),
        RCLike.re (inner 𝕜 ((stdOrthonormalBasis 𝕜 S k : S) : F)
          (A ((stdOrthonormalBasis 𝕜 S k : S) : F))) := by
  classical
  let b := stdOrthonormalBasis 𝕜 S
  have hdecomp : projLM S ∘ₗ A =
      S.subtype ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ A) := rfl
  rw [hdecomp, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change RCLike.re (inner 𝕜 (b k : F) (S.starProjection (A (b k : F)))) = _
  rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr (b k).2]

private lemma re_trace_projLM_eq_finrank (S : Submodule 𝕜 F) [CompleteSpace S] :
    RCLike.re (LinearMap.trace 𝕜 F (projLM S)) = (finrank 𝕜 S : ℝ) := by
  rw [show projLM S = S.subtype.comp S.orthogonalProjectionOnto.toLinearMap from rfl,
    LinearMap.trace_comp_comm',
    show S.orthogonalProjectionOnto.toLinearMap.comp S.subtype = LinearMap.id from
      LinearMap.ext fun u ↦ Subtype.ext (S.starProjection_eq_self_iff.mpr u.2),
    LinearMap.trace_id, RCLike.natCast_re]

private lemma gramFrameOp_comp_projSpan (T : ∀ i, H i →ₗ[𝕜] F) :
    let U := ⨆ i : ι, LinearMap.range (T i)
    have _ := completeSpace 𝕜 U
    projLM U ∘ₗ gramFrameOp T = gramFrameOp T ∧ gramFrameOp T ∘ₗ projLM U = gramFrameOp T := by
  let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 U
  have hL : projLM U ∘ₗ gramFrameOp T = gramFrameOp T := LinearMap.ext fun x ↦ by
    simp only [gramFrameOp_eq, projLM, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ U.starProjection_eq_self_iff.mpr
      (le_iSup (fun j ↦ LinearMap.range (T j)) i ⟨(T i).adjoint x, rfl⟩)
  have hS_adj : (gramFrameOp T).adjoint = gramFrameOp T := by
    simp only [gramFrameOp_eq, map_sum, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have hR : gramFrameOp T ∘ₗ projLM U = gramFrameOp T := by
    rw [← LinearMap.adjoint_adjoint (gramFrameOp T ∘ₗ projLM U), LinearMap.adjoint_comp,
      adjoint_projLM, hS_adj, hL, hS_adj]
  exact ⟨hL, hR⟩

/-- **Trace Comparison Between `gramFrameOp T` and Span Projection `P_U`**: whenever
`Re ⟪y, gramFrameOp T y⟫ ≤ B * ‖y‖ ^ 2`, projecting onto any `Wᗮ` gives
`Re tr(P_{Wᗮ} ∘ gramFrameOp T) ≤ B * Re tr(P_{Wᗮ} ∘ P_U)`. -/
theorem re_trace_proj_gramFrameOp_le_mul_proj_span (T : ∀ i, H i →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    {B : ℝ} (hup : ∀ y : F, RCLike.re (inner 𝕜 y (gramFrameOp T y)) ≤ B * ‖y‖ ^ 2) :
    have _ : CompleteSpace Wᗮ := completeSpace 𝕜 _
    have _ : CompleteSpace (⨆ i : ι, LinearMap.range (T i) : Submodule 𝕜 F) := completeSpace 𝕜 _
    RCLike.re (LinearMap.trace 𝕜 F (Wᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp T)) ≤
      B * RCLike.re (LinearMap.trace 𝕜 F
        (Wᗮ.starProjection.toLinearMap ∘ₗ
          (⨆ i : ι, LinearMap.range (T i)).starProjection.toLinearMap)) := by
  classical
  let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 Wᗮ; have _ := completeSpace 𝕜 U
  obtain ⟨hLU, hRU⟩ := gramFrameOp_comp_projSpan T
  dsimp only
  rw [re_trace_projLM_comp_eq_sum Wᗮ (gramFrameOp T),
    re_trace_projLM_comp_eq_sum Wᗮ (projLM U), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let v : F := (stdOrthonormalBasis 𝕜 Wᗮ k : Wᗮ)
  have h1 : inner 𝕜 v (gramFrameOp T v) = inner 𝕜 (projLM U v) (gramFrameOp T (projLM U v)) := by
    have hcomp : gramFrameOp T v = projLM U (gramFrameOp T (projLM U v)) := by
      rw [← LinearMap.congr_fun hRU v]
      exact (LinearMap.congr_fun hLU (projLM U v)).symm
    rw [hcomp, ← LinearMap.adjoint_inner_left, adjoint_projLM]
  have h2 : ‖projLM U v‖ ^ 2 = RCLike.re (inner 𝕜 v (projLM U v)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right, adjoint_projLM,
      show projLM U (projLM U v) = projLM U v from LinearMap.congr_fun (projLM_comp_self U) v]
  rw [h1, ← h2]
  exact hup (projLM U v)

/-- **Uniform Orthogonal-Complement Share Bound from Trace Lower Frame Bound**: if
`gramFrameOp T = ∑_i T_i T_i^*` has upper frame bound `B > 0` on `F` and trace lower frame bound
`A * dim Wᗮ ≤ Re tr(P_{Wᗮ} ∘ gramFrameOp T)` (`0 ≤ A ≤ B`), then
`spanOrthComplShare T W ≤ 1 - A / B` (strictly `< 1` whenever `0 < A`). -/
theorem spanOrthComplShare_le_of_frameOp_trace_lower (T : ∀ i, H i →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    {A B : ℝ} (hB : 0 < B) (hAB : A ≤ B)
    (hup : ∀ y : F, RCLike.re (inner 𝕜 y (gramFrameOp T y)) ≤ B * ‖y‖ ^ 2)
    (hlow_tr : have _ : CompleteSpace Wᗮ := completeSpace 𝕜 _
      A * (finrank 𝕜 Wᗮ : ℝ) ≤
        RCLike.re (LinearMap.trace 𝕜 F (Wᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp T))) :
    spanOrthComplShare T W ≤ 1 - A / B := by
  let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 Wᗮ; have _ := completeSpace 𝕜 U; have _ := completeSpace 𝕜 Uᗮ
  rcases Nat.eq_zero_or_pos (finrank 𝕜 Wᗮ) with hk0 | hk_pos
  · rw [spanOrthComplShare_eq, hk0, Nat.cast_zero, div_zero]
    rw [sub_nonneg, div_le_one hB]; exact hAB
  · have hk_r : (0 : ℝ) < (finrank 𝕜 Wᗮ : ℝ) := Nat.cast_pos.mpr hk_pos
    have hsplit : (finrank 𝕜 Wᗮ : ℝ) =
        RCLike.re (LinearMap.trace 𝕜 F (projLM Wᗮ ∘ₗ projLM U)) +
          hsNormSq (projLM Wᗮ ∘ₗ projLM Uᗮ) := by
      conv_lhs =>
        rw [← re_trace_projLM_eq_finrank (𝕜 := 𝕜) Wᗮ,
          show projLM Wᗮ = projLM Wᗮ ∘ₗ projLM U + projLM Wᗮ ∘ₗ projLM Uᗮ from
            LinearMap.ext fun x ↦ by
              simp only [LinearMap.add_apply, LinearMap.comp_apply, projLM,
                ContinuousLinearMap.coe_coe, U.starProjection_orthogonal_val, map_sub,
                add_sub_cancel],
          map_add, map_add]
      congr 1
      rw [← re_trace_adj_comp_eq_hsNormSq, LinearMap.adjoint_comp, adjoint_projLM, adjoint_projLM,
        LinearMap.comp_assoc, show projLM Wᗮ ∘ₗ projLM Wᗮ ∘ₗ projLM Uᗮ = projLM Wᗮ ∘ₗ projLM Uᗮ by
          rw [← LinearMap.comp_assoc, projLM_comp_self],
        LinearMap.trace_comp_comm' (projLM Wᗮ ∘ₗ projLM Uᗮ), LinearMap.comp_assoc, projLM_comp_self]
    have htr_le := re_trace_proj_gramFrameOp_le_mul_proj_span T W hup
    have hlow_U : A * (finrank 𝕜 Wᗮ : ℝ) ≤
        B * RCLike.re (LinearMap.trace 𝕜 F (projLM Wᗮ ∘ₗ projLM U)) :=
      hlow_tr.trans htr_le
    rw [spanOrthComplShare_eq, div_le_iff₀ hk_r]
    have hmul : B * hsNormSq (projLM Wᗮ ∘ₗ projLM Uᗮ) ≤ (B - A) * (finrank 𝕜 Wᗮ : ℝ) := by
      nlinarith
    have hdiv : hsNormSq (projLM Wᗮ ∘ₗ projLM Uᗮ) ≤ (1 - A / B) * (finrank 𝕜 Wᗮ : ℝ) := by
      have h1 : B * ((1 - A / B) * (finrank 𝕜 Wᗮ : ℝ)) = (B - A) * (finrank 𝕜 Wᗮ : ℝ) := by
        field_simp [hB.ne']
      nlinarith
    exact hdiv

/-- **Uniform Orthogonal-Complement Share Bound from Pointwise Lower Frame Bound on `Wᗮ`**:
if `∀ y, Re ⟪y, gramFrameOp T y⟫ ≤ B * ‖y‖ ^ 2` (`0 < B`) and
`∀ y ∈ Wᗮ, A * ‖y‖ ^ 2 ≤ Re ⟪y, gramFrameOp T y⟫` (`A ≤ B`), then
`spanOrthComplShare T W ≤ 1 - A / B`. -/
theorem spanOrthComplShare_le_of_frameOp_lower (T : ∀ i, H i →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    {A B : ℝ} (hB : 0 < B) (hAB : A ≤ B)
    (hup : ∀ y : F, RCLike.re (inner 𝕜 y (gramFrameOp T y)) ≤ B * ‖y‖ ^ 2)
    (hlow : ∀ y ∈ Wᗮ, A * ‖y‖ ^ 2 ≤ RCLike.re (inner 𝕜 y (gramFrameOp T y))) :
    spanOrthComplShare T W ≤ 1 - A / B := by
  classical
  have _ := completeSpace 𝕜 Wᗮ
  refine spanOrthComplShare_le_of_frameOp_trace_lower T W hB hAB hup ?_
  rw [re_trace_projLM_comp_eq_sum Wᗮ (gramFrameOp T)]
  let b := stdOrthonormalBasis 𝕜 Wᗮ
  calc A * (finrank 𝕜 Wᗮ : ℝ) = ∑ _k : Fin (finrank 𝕜 Wᗮ), A * 1 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k : Fin (finrank 𝕜 Wᗮ),
          RCLike.re (inner 𝕜 ((b k : Wᗮ) : F) (gramFrameOp T ((b k : Wᗮ) : F))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnorm : ‖((b k : Wᗮ) : F)‖ ^ 2 = 1 := by
          change ‖b k‖ ^ 2 = 1; rw [b.orthonormal.1 k, one_pow]
        simpa only [hnorm] using hlow ((b k : Wᗮ) : F) (b k).2

/-- **Global Frame Lower Bound Implies Exact Spanning (`spanOrthComplShare = 0`)**: if
`gramFrameOp T` satisfies a strict global lower frame bound `A * ‖y‖ ^ 2 ≤ Re ⟪y, gramFrameOp T y⟫`
(`0 < A`), then the frame spans all of `F` and `spanOrthComplShare T W = 0` for every `W`. -/
theorem spanOrthComplShare_eq_zero_of_global_frameOp_lower (T : ∀ i, H i →ₗ[𝕜] F) {A : ℝ}
    (hA : 0 < A) (hlow : ∀ y : F, A * ‖y‖ ^ 2 ≤ RCLike.re (inner 𝕜 y (gramFrameOp T y))) :
    (⨆ i : ι, LinearMap.range (T i)) = ⊤ ∧ ∀ W : Submodule 𝕜 F, spanOrthComplShare T W = 0 := by
  let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 U
  have hU_bot : Uᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hSy : gramFrameOp T y = 0 := by
      simp only [gramFrameOp_eq, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hTi : (T i).adjoint y = 0 := ext_inner_left 𝕜 fun x ↦ by
        rw [LinearMap.adjoint_inner_right, inner_zero_right]
        exact (Submodule.mem_orthogonal U y).mp hy (T i x)
          (le_iSup (fun j ↦ LinearMap.range (T j)) i ⟨x, rfl⟩)
      rw [hTi, map_zero]
    have hle := hlow y
    rw [hSy, inner_zero_right, map_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have htop : U = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal U, hU_bot, Submodule.bot_orthogonal_eq_top]
  exact ⟨htop, fun W ↦ spanOrthComplShare_eq_zero_of_span_eq_top T htop W⟩

/-- **Combined Schur-Test Decorrelation and Lower Frame Bound**: deduces
`spanOrthComplShare T W ≤ 1 - A / (M ^ 2 * (1 + ρ)) < 1` directly from blockwise upper bound `M`,
off-diagonal Schur row sum `ρ`, and lower frame bound `A > 0` on `Wᗮ`. -/
theorem spanOrthComplShare_le_of_schur_decorr_and_frameOp_lower [DecidableEq ι]
    (T : ∀ i, H i →ₗ[𝕜] F) (W : Submodule 𝕜 F) {M ρ A : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ)
    (hA : 0 < A) (hAB : A ≤ M ^ 2 * (1 + ρ))
    (hup : ∀ i (x : H i), ‖T i x‖ ≤ M * ‖x‖) (ε : ι → ι → ℝ)
    (hε0 : ∀ i j, i ≠ j → 0 ≤ ε i j)
    (hcross : ∀ i j, i ≠ j → ∀ (x : H i) (y : H j),
      ‖inner 𝕜 (T i x) (T j y)‖ ≤ ε i j * ‖T i x‖ * ‖T j y‖)
    (hrow : ∀ i : ι, ∑ j ∈ univ.erase i, (ε i j + ε j i) / 2 ≤ ρ)
    (hlow : ∀ y ∈ Wᗮ, A * ‖y‖ ^ 2 ≤ RCLike.re (inner 𝕜 y (gramFrameOp T y))) :
    spanOrthComplShare T W ≤ 1 - A / (M ^ 2 * (1 + ρ)) ∧
      1 - A / (M ^ 2 * (1 + ρ)) < 1 := by
  have hB : 0 < M ^ 2 * (1 + ρ) := mul_pos (sq_pos_of_pos hM) (by linarith)
  refine ⟨spanOrthComplShare_le_of_frameOp_lower T W hB hAB
    (re_inner_gramFrameOp_le_of_schur_decorr T hρ hup ε hε0 hcross hrow) hlow, ?_⟩
  linarith [div_pos hA hB]

/-- **Congruence/Hecke Cover Corank Bound**: if the orthogonal complement of the frame span has
dimension at most `c_cov`, then `spanOrthComplShare T W ≤ c_cov / finrank 𝕜 Wᗮ` for every `W`. -/
theorem spanOrthComplShare_le_of_corank_cover (T : ∀ i, H i →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    {c_cov : ℕ} (hcov : finrank 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ ≤ c_cov) :
    spanOrthComplShare T W ≤ (c_cov : ℝ) / (finrank 𝕜 Wᗮ : ℝ) := by
  let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 Wᗮ; have _ := completeSpace 𝕜 Uᗮ
  rw [spanOrthComplShare_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hhs : hsNormSq (projLM Wᗮ ∘ₗ projLM Uᗮ) ≤ 1 ^ 2 * hsNormSq (projLM Uᗮ) :=
    hsNormSq_comp_le_of_opNorm_left (projLM Wᗮ) (projLM Uᗮ)
      fun x ↦ (Wᗮ.norm_starProjection_apply_le x).trans_eq (one_mul _).symm
  have hU_hs : hsNormSq (projLM Uᗮ) = (finrank 𝕜 Uᗮ : ℝ) := by
    rw [← re_trace_adj_comp_eq_hsNormSq, adjoint_projLM, projLM_comp_self,
      re_trace_projLM_eq_finrank]
  rw [one_pow, one_mul, hU_hs] at hhs
  exact hhs.trans (Nat.cast_le.mpr hcov)

end FrameSpanOrthComplShare


end PaperLib.SiegelWeil
