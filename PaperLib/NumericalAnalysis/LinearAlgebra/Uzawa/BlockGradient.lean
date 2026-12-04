module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.Defs
public import TauCeti.Analysis.InnerProductSpace.Complexification

import PaperLib.Analysis.Complex.UnitDiskStability
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# One-Step Block-Gradient Double Ritz Convergence

Convergence analysis for the coupled one-step block-gradient Double Ritz iteration solving
minimal-residual mixed saddle-point systems in real Hilbert spaces:

1. **Resolvent decay criterion on real Hilbert spaces**: a bounded operator `T : E →L[ℝ] E` whose
   complexification `T.complexifyL2` has invertible resolvent `lam • 1 - T.complexifyL2` for every
   `1 ≤ ‖lam‖` obeys exponential power decay `‖T ^ k‖ ≤ C * η ^ k` for some `C > 0` and
   `η ∈ (0, 1)`, hence `‖T ^ k‖ → 0` and `(T ^ k) x → 0` for every `x : E`.
2. **Coupled block-gradient operator and error recurrence**: `uzawaBlockOp b α ω τ` on
   `WithLp 2 (V × U)` with `τTilde := τ * ω / (1 + ω)` governs the coupled error pairs
   `WithLp.toLp 2 (r k - rStar, u (k + 1) - uStar) = (b.uzawaBlockOp α ω τ ^ k) e₀`.
3. **Spectral localization and Aitken–Schur unit criterion**: the complexified normal Gram
   operator `b.uzawaGram.complexifyL2` has real quadratic form valued in `[m ^ 2, M ^ 2]` on unit
   vectors under `b.IsInfSupBounded m M`, making `b.uzawaGram.complexifyL2 - μ • 1` invertible off
   `Complex.ofReal '' Set.Icc (m ^ 2) (M ^ 2)`. Conjugating `(b.uzawaBlockOp α ω τ).complexifyL2`
   by `complexificationProdEquiv V U`, the Aitken lower-right Schur complement reduces invertibility
   of `lam • 1 - (b.uzawaBlockOp α ω τ).complexifyL2` for `1 ≤ ‖lam‖` to a quadratic Jury /
   Schur–Cohn check.
4. **Global geometric convergence and realizability witnesses**: `exists_norm_pow_le_uzawaBlockOp`,
   `tendsto_of_blockGradientUzawa`, recurrence realizability `exists_blockGradientUzawa_seq`, and a
   concrete `[Nontrivial]` witness using `diagInfSupWitness`.

## Main definitions

- `PaperLib.ContinuousLinearMap.uzawaBlockOp`,
  `PaperLib.ContinuousLinearMap.complexificationProdEquiv`.

## Main results

- `PaperLib.ContinuousLinearMap.exists_norm_pow_le_of_isUnit_sub_complexifyL2`,
  `PaperLib.ContinuousLinearMap.tendsto_opNorm_pow_zero_of_isUnit_sub_complexifyL2`,
  `PaperLib.ContinuousLinearMap.tendsto_pow_apply_zero_of_isUnit_sub_complexifyL2`.
- `PaperLib.ContinuousLinearMap.uzawaBlockOp_def`,
  `PaperLib.ContinuousLinearMap.uzawaBlockOp_apply`,
  `PaperLib.ContinuousLinearMap.uzawaBlockOp_error_step`,
  `PaperLib.ContinuousLinearMap.uzawaBlockOp_pow_error`.
- `PaperLib.ContinuousLinearMap.re_inner_uzawaGram_complexifyL2`,
  `PaperLib.ContinuousLinearMap.im_inner_uzawaGram_complexifyL2`,
  `PaperLib.ContinuousLinearMap.isUnit_uzawaGram_complexifyL2_sub_smul`,
  `PaperLib.ContinuousLinearMap.complexificationProdEquiv_apply`,
  `PaperLib.ContinuousLinearMap.complexificationProdEquiv_symm_apply`,
  `PaperLib.ContinuousLinearMap.conjStarAlgEquiv_complexificationProdEquiv_complexifyL2_blockOp`,
  `PaperLib.ContinuousLinearMap.isUnit_sub_uzawaBlockOp_complexifyL2`.
- `PaperLib.ContinuousLinearMap.exists_norm_pow_le_uzawaBlockOp`,
  `PaperLib.ContinuousLinearMap.tendsto_of_blockGradientUzawa`,
  `PaperLib.ContinuousLinearMap.exists_blockGradientUzawa_seq`.

## References

- H. C. Elman and G. H. Golub, *Inexact and preconditioned Uzawa algorithms for saddle point
  problems*, SIAM J. Numer. Anal. 31 (1994), 1645--1661, `doi:10.1137/0731085`.
- J. H. Bramble, J. E. Pasciak, and A. T. Vassilev, *Analysis of the inexact Uzawa algorithm for
  saddle point problems*, SIAM J. Numer. Anal. 34 (1997), 1072--1092,
  `doi:10.1137/s0036142994273343`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991.
-/

public section

noncomputable section

open Filter TauCeti
open scoped InnerProductSpace Topology

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Spectral Radius Decay via Complexified Resolvent -/

section ResolventDecay

private lemma nontrivial_complexificationL2 {E : Type*} [Zero E] [Nontrivial E] :
    Nontrivial (WithLp 2 (Complexification E)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  refine ⟨⟨WithLp.toLp 2 (Complexification.ofReal x),
    WithLp.toLp 2 (Complexification.ofReal y), fun h ↦ hxy ?_⟩⟩
  have hre := congrArg (fun z : WithLp 2 (Complexification E) ↦ z.ofLp.re) h
  simpa only [WithLp.ofLp_toLp, Complexification.ofReal_re] using hre

private lemma nontrivial_clm_complexificationL2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    Nontrivial (WithLp 2 (Complexification E) →L[ℂ] WithLp 2 (Complexification E)) := by
  have hnt : Nontrivial (WithLp 2 (Complexification E)) := nontrivial_complexificationL2
  obtain ⟨z, hz⟩ := exists_ne (0 : WithLp 2 (Complexification E))
  refine ⟨⟨1, 0, fun h ↦ hz ?_⟩⟩
  simpa only [one_apply_eq_self, zero_apply] using DFunLike.congr_fun h z

/-- **Spectral Radius Decay via Complexified Resolvent:** if `T : E →L[ℝ] E` on a real Hilbert
space satisfies `IsUnit (lam • 1 - T.complexifyL2)` for every `lam : ℂ` with `1 ≤ ‖lam‖`, then
there exist `C > 0` and `η ∈ Set.Ioo 0 1` such that `‖T ^ k‖ ≤ C * η ^ k` for all `k : ℕ`. -/
theorem exists_norm_pow_le_of_isUnit_sub_complexifyL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E)
    (hres : ∀ lam : ℂ, 1 ≤ ‖lam‖ → IsUnit (lam • 1 - T.complexifyL2)) :
    ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖T ^ k‖ ≤ C * η ^ k := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    have hzero : T ^ k = 0 := ext fun x ↦ hsub.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hntAlg : Nontrivial
        (WithLp 2 (Complexification E) →L[ℂ] WithLp 2 (Complexification E)) :=
      nontrivial_clm_complexificationL2
    have hlt : spectralRadius ℂ T.complexifyL2 < (1 : NNReal) := by
      refine spectrum.spectralRadius_lt_of_forall_lt T.complexifyL2 (r := 1) fun lam hlam ↦ ?_
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
      change ‖lam‖₊ < (1 : NNReal)
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      exact lt_of_not_ge fun hge ↦ hlam (hres lam hge)
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius T.complexifyL2 < 1 :=
      ENNReal.ofReal_lt_one.mp (by simpa only [ENNReal.coe_one] using hlt)
    have hgr0 : 0 ≤ gelfandRadius T.complexifyL2 := gelfandRadius_nonneg T.complexifyL2
    let η : ℝ := (gelfandRadius T.complexifyL2 + 1) / 2
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
    have hη_gt : gelfandRadius T.complexifyL2 < η := by dsimp [η]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T.complexifyL2 hη_gt
    refine ⟨C, hC, η, hη_mem, fun k ↦ ?_⟩
    have hcomp : (T ^ k).complexifyL2 = T.complexifyL2 ^ k := by
      simpa only [complexifyL2StarAlgHom_apply] using map_pow (complexifyL2StarAlgHom E) T k
    calc ‖T ^ k‖ = ‖(T ^ k).complexifyL2‖ := (norm_complexifyL2 (T ^ k)).symm
      _ = ‖T.complexifyL2 ^ k‖ := by rw [hcomp]
      _ ≤ C * η ^ k := hpow k

/-- Under the complexified exterior-unit-disk resolvent hypothesis on `T : E →L[ℝ] E`, the
operator-norm sequence `k ↦ ‖T ^ k‖` converges to `0`. -/
theorem tendsto_opNorm_pow_zero_of_isUnit_sub_complexifyL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E)
    (hres : ∀ lam : ℂ, 1 ≤ ‖lam‖ → IsUnit (lam • 1 - T.complexifyL2)) :
    Tendsto (fun k : ℕ ↦ ‖T ^ k‖) atTop (𝓝 0) := by
  obtain ⟨C, _, η, hη, hpow⟩ := exists_norm_pow_le_of_isUnit_sub_complexifyL2 T hres
  have hη_tend : Tendsto (fun k : ℕ ↦ C * η ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1.le hη.2).const_mul C
  exact squeeze_zero (fun k ↦ norm_nonneg (T ^ k)) hpow hη_tend

/-- Under the complexified exterior-unit-disk resolvent hypothesis on `T : E →L[ℝ] E`, `(T ^ k) x`
converges to `0` for every `x : E`. -/
theorem tendsto_pow_apply_zero_of_isUnit_sub_complexifyL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E)
    (hres : ∀ lam : ℂ, 1 ≤ ‖lam‖ → IsUnit (lam • 1 - T.complexifyL2))
    (x : E) :
    Tendsto (fun k : ℕ ↦ (T ^ k) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖T ^ k‖ * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_opNorm_pow_zero_of_isUnit_sub_complexifyL2 T hres).mul_const ‖x‖
  exact squeeze_zero (fun k ↦ norm_nonneg ((T ^ k) x))
    (fun k ↦ (T ^ k).le_opNorm x) hnorm_tend

end ResolventDecay

/-! ### 2. One-Step Block-Gradient Operator and Error Recurrence -/

section BlockOperator

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- One-step block-gradient Double Ritz error-propagation operator on `WithLp 2 (V × U)` with
effective primal step `τTilde := τ * ω / (1 + ω)`. -/
def uzawaBlockOp (b : U →L[ℝ] StrongDual ℝ V) (α ω τ : ℝ) :
    WithLp 2 (V × U) →L[ℝ] WithLp 2 (V × U) :=
  let τTilde : ℝ := τ * ω / (1 + ω)
  blockOp ((1 - α) • .id ℝ V) (-α • uzawaForward b)
    ((τTilde * (1 - α)) • uzawaAdjoint b) (.id ℝ U - (τTilde * α) • uzawaGram b)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.uzawaBlockOp`. -/
lemma uzawaBlockOp_def (b : U →L[ℝ] StrongDual ℝ V) (α ω τ : ℝ) :
    uzawaBlockOp b α ω τ =
      blockOp ((1 - α) • .id ℝ V) (-α • uzawaForward b)
        (((τ * ω / (1 + ω)) * (1 - α)) • uzawaAdjoint b)
        (.id ℝ U - ((τ * ω / (1 + ω)) * α) • uzawaGram b) := by
  rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.uzawaBlockOp`. -/
@[simp, grind =]
lemma uzawaBlockOp_apply (b : U →L[ℝ] StrongDual ℝ V) (α ω τ : ℝ)
    (x : WithLp 2 (V × U)) :
    uzawaBlockOp b α ω τ x =
      WithLp.toLp 2
        ((1 - α) • x.fst - α • uzawaForward b x.snd,
         ((τ * ω / (1 + ω)) * (1 - α)) • uzawaAdjoint b x.fst +
           (x.snd - ((τ * ω / (1 + ω)) * α) • uzawaGram b x.snd)) := by
  rw [uzawaBlockOp_def, blockOp_apply]
  simp only [sub_apply, smul_apply, neg_apply, neg_smul, id_apply]
  rw [← sub_eq_add_neg]

/-- Single-step coupled error propagation: subtracting a mixed residual saddle point
`(rStar, uStar)` from one coupled block-gradient Double Ritz update transforms the error vector by
`uzawaBlockOp b α ω τ` whenever `1 + ω ≠ 0`. -/
theorem uzawaBlockOp_error_step {b : U →L[ℝ] StrongDual ℝ V}
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hsaddle : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {α ω τ : ℝ} (hω : 1 + ω ≠ 0)
    {rPrev rCurr : V} {uCurr uNext : U}
    (hr : rCurr = rPrev - α • (rPrev - (InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr)))
    (hu : uNext = uCurr - ω • (uNext - uCurr - τ • uzawaAdjoint b rCurr)) :
    WithLp.toLp 2 (rCurr - rStar, uNext - uStar) =
      uzawaBlockOp b α ω τ (WithLp.toLp 2 (rPrev - rStar, uCurr - uStar)) := by
  have hrStar : rStar = (InnerProductSpace.toDual ℝ V).symm (ℓ - b uStar) :=
    hsaddle.eq_toDual_symm
  have hadjStar : uzawaAdjoint b rStar = 0 := hsaddle.uzawaAdjoint_eq_zero
  have hres_diff :
      (InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr) - rStar =
        -uzawaForward b (uCurr - uStar) := by
    rw [hrStar, ← map_sub, uzawaForward_apply b, ← map_neg]
    congr 1
    ext v
    simp only [neg_apply, sub_apply, map_sub]
    abel
  have hr_err :
      rCurr - rStar =
        (1 - α) • (rPrev - rStar) - α • uzawaForward b (uCurr - uStar) := by
    have hinner :
        rPrev - (InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr) =
          (rPrev - rStar) + uzawaForward b (uCurr - uStar) := by
      have h1 :
          rPrev - (InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr) =
            (rPrev - rStar) - ((InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr) - rStar) := by
        abel
      rw [h1, hres_diff, sub_neg_eq_add]
    calc rCurr - rStar
        = (rPrev - rStar) -
            α • (rPrev - (InnerProductSpace.toDual ℝ V).symm (ℓ - b uCurr)) := by
          rw [hr]; abel
      _ = (rPrev - rStar) - α • ((rPrev - rStar) + uzawaForward b (uCurr - uStar)) := by
          rw [hinner]
      _ = (1 - α) • (rPrev - rStar) - α • uzawaForward b (uCurr - uStar) := by
          rw [smul_add, sub_smul, one_smul]
          abel
  have hadj_err : uzawaAdjoint b rCurr = uzawaAdjoint b (rCurr - rStar) := by
    rw [map_sub, hadjStar, sub_zero]
  have hu_step : uNext - uCurr = (τ * ω / (1 + ω)) • uzawaAdjoint b (rCurr - rStar) := by
    have hmul : (1 + ω) • (uNext - uCurr) = (ω * τ) • uzawaAdjoint b (rCurr - rStar) := by
      have hsub : uNext - uCurr = (-ω) • (uNext - uCurr - τ • uzawaAdjoint b rCurr) := by
        nth_rw 1 [hu]
        rw [sub_sub_cancel_left, neg_smul]
      calc (1 + ω) • (uNext - uCurr)
          = (uNext - uCurr) + ω • (uNext - uCurr) := by rw [add_smul, one_smul]
        _ = (-ω) • (uNext - uCurr - τ • uzawaAdjoint b rCurr) + ω • (uNext - uCurr) := by
            nth_rw 1 [hsub]
        _ = (ω * τ) • uzawaAdjoint b rCurr := by module
        _ = (ω * τ) • uzawaAdjoint b (rCurr - rStar) := by rw [hadj_err]
    calc uNext - uCurr
        = (1 + ω)⁻¹ • ((1 + ω) • (uNext - uCurr)) := by
          rw [smul_smul, inv_mul_cancel₀ hω, one_smul]
      _ = (1 + ω)⁻¹ • ((ω * τ) • uzawaAdjoint b (rCurr - rStar)) := by rw [hmul]
      _ = (τ * ω / (1 + ω)) • uzawaAdjoint b (rCurr - rStar) := by
          rw [smul_smul]
          congr 1
          ring
  have hu_err :
      uNext - uStar =
        ((τ * ω / (1 + ω)) * (1 - α)) • uzawaAdjoint b (rPrev - rStar) +
          ((uCurr - uStar) - ((τ * ω / (1 + ω)) * α) • uzawaGram b (uCurr - uStar)) := by
    calc uNext - uStar
        = (uCurr - uStar) + (uNext - uCurr) := by abel
      _ = (uCurr - uStar) + (τ * ω / (1 + ω)) • uzawaAdjoint b (rCurr - rStar) := by
          rw [hu_step]
      _ = (uCurr - uStar) +
            (τ * ω / (1 + ω)) • ((1 - α) • uzawaAdjoint b (rPrev - rStar) -
              α • uzawaGram b (uCurr - uStar)) := by
          rw [hr_err, map_sub, map_smul, map_smul, uzawaGram_apply b]
      _ = ((τ * ω / (1 + ω)) * (1 - α)) • uzawaAdjoint b (rPrev - rStar) +
            ((uCurr - uStar) - ((τ * ω / (1 + ω)) * α) • uzawaGram b (uCurr - uStar)) := by
          rw [smul_sub, smul_smul, smul_smul]
          abel
  rw [uzawaBlockOp_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact WithLp.ofLp_injective 2 <| Prod.ext hr_err hu_err

/-- Iterated error representation `E k = (uzawaBlockOp b α ω τ ^ k) E 0` along any sequence
satisfying the coupled one-step block-gradient Double Ritz recurrence for all `1 ≤ k`. -/
theorem uzawaBlockOp_pow_error {b : U →L[ℝ] StrongDual ℝ V}
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hsaddle : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {α ω τ : ℝ} (hω : 1 + ω ≠ 0)
    {r : ℕ → V} {u : ℕ → U}
    (hrec : ∀ k : ℕ, 1 ≤ k →
      r k = r (k - 1) - α • (r (k - 1) - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (u k))) ∧
      u (k + 1) = u k - ω • (u (k + 1) - u k - τ • uzawaAdjoint b (r k)))
    (k : ℕ) :
    WithLp.toLp 2 (r k - rStar, u (k + 1) - uStar) =
      (uzawaBlockOp b α ω τ ^ k) (WithLp.toLp 2 (r 0 - rStar, u 1 - uStar)) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
      obtain ⟨hrk, huk⟩ := hrec (k + 1) (Nat.succ_pos k)
      have hrk' :
          r (k + 1) = r k - α • (r k - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (u (k + 1)))) :=
        by simpa only [Nat.add_sub_cancel] using hrk
      have hstep := uzawaBlockOp_error_step hsaddle hω hrk' huk
      rw [pow_succ', mul_apply_eq_comp, ← ih]
      exact hstep

end BlockOperator

/-! ### 3. Spectral Localization of the Gram Operator and Schur-Complement Criterion -/

section SpectralLocalization

section GramQuadraticForm

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Real part of the complexified normal Gram quadratic form:
`(⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re = ⟪uzawaGram b z.ofLp.re, z.ofLp.re⟫_ℝ +
⟪uzawaGram b z.ofLp.im, z.ofLp.im⟫_ℝ`. -/
theorem re_inner_uzawaGram_complexifyL2 (b : U →L[ℝ] StrongDual ℝ V)
    (z : WithLp 2 (Complexification U)) :
    (⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re =
      ⟪uzawaGram b z.ofLp.re, z.ofLp.re⟫_ℝ + ⟪uzawaGram b z.ofLp.im, z.ofLp.im⟫_ℝ := by
  rw [WithLp.complexification_re_inner, ofLp_complexifyL2_apply,
    complexify_apply_re, complexify_apply_im]

/-- Imaginary part of the complexified normal Gram quadratic form vanishes identically because
`uzawaGram b` is symmetric. -/
theorem im_inner_uzawaGram_complexifyL2 (b : U →L[ℝ] StrongDual ℝ V)
    (z : WithLp 2 (Complexification U)) :
    (⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).im = 0 := by
  rw [WithLp.complexification_im_inner, ofLp_complexifyL2_apply,
    complexify_apply_re, complexify_apply_im, inner_uzawaGram_comm b, real_inner_comm]
  exact sub_self _

private lemma isUnit_of_isUnit_smul_complex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : ℂ} {N : E →L[ℂ] E} (hN : IsUnit (s • N)) : IsUnit N := by
  obtain ⟨u, hu⟩ := hN
  have h1 : N * (s • (u⁻¹ : (E →L[ℂ] E)ˣ)) = 1 := by
    calc N * (s • (u⁻¹ : (E →L[ℂ] E)ˣ))
        = (s • N) * (u⁻¹ : (E →L[ℂ] E)ˣ) := by
          ext x
          rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, smul_apply, map_smul]
      _ = (u : E →L[ℂ] E) * (u⁻¹ : (E →L[ℂ] E)ˣ) := by rw [hu]
      _ = 1 := u.mul_inv
  have h2 : (s • (u⁻¹ : (E →L[ℂ] E)ˣ)) * N = 1 := by
    calc (s • (u⁻¹ : (E →L[ℂ] E)ˣ)) * N
        = (u⁻¹ : (E →L[ℂ] E)ˣ) * (s • N) := by
          ext x
          rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, smul_apply, map_smul]
      _ = (u⁻¹ : (E →L[ℂ] E)ˣ) * (u : E →L[ℂ] E) := by rw [hu]
      _ = 1 := u.inv_mul
  exact ⟨⟨N, s • (u⁻¹ : (E →L[ℂ] E)ˣ), h1, h2⟩, rfl⟩

/-- Under `IsInfSupBounded b m M`, the shifted complexified Gram operator
`(uzawaGram b).complexifyL2 - μ • 1` is invertible whenever
`μ ∉ Complex.ofReal '' Set.Icc (m ^ 2) (M ^ 2)`. -/
theorem isUnit_uzawaGram_complexifyL2_sub_smul
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {μ : ℂ} (hμ : μ ∉ Complex.ofReal '' Set.Icc (m ^ 2) (M ^ 2)) :
    IsUnit ((uzawaGram b).complexifyL2 - μ • 1) := by
  have hbound : ∀ z : WithLp 2 (Complexification U),
      m ^ 2 * ‖z‖ ^ 2 ≤ (⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re ∧
        (⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re ≤ M ^ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [re_inner_uzawaGram_complexifyL2, WithLp.complexification_norm_sq_eq, mul_add, mul_add]
    exact ⟨add_le_add (hb.sq_mul_norm_sq_le_inner_uzawaGram z.ofLp.re)
        (hb.sq_mul_norm_sq_le_inner_uzawaGram z.ofLp.im),
      add_le_add (hb.inner_uzawaGram_le_sq_mul_norm_sq z.ofLp.re)
        (hb.inner_uzawaGram_le_sq_mul_norm_sq z.ofLp.im)⟩
  have hinner (z : WithLp 2 (Complexification U)) :
      ⟪((uzawaGram b).complexifyL2 - μ • 1) z, z⟫_ℂ =
        ((⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re : ℂ) -
          starRingEnd ℂ μ * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hre : ⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ =
        ((⟪(uzawaGram b).complexifyL2 z, z⟫_ℂ).re : ℂ) := by
      refine Complex.ext rfl ?_
      simp only [Complex.ofReal_im, im_inner_uzawaGram_complexifyL2]
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    conv_lhs => rw [hre]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
  rcases ne_or_eq μ.im 0 with him | him
  · rcases lt_or_gt_of_ne him with him_neg | him_pos
    · have hcoer : IsUnit ((-Complex.I) • ((uzawaGram b).complexifyL2 - μ • 1)) := by
        refine isUnit_of_coercive _ (neg_pos.mpr him_neg) fun z ↦ ?_
        rw [smul_apply, inner_smul_left, hinner]
        simp only [RCLike.re_to_complex, map_neg, Complex.conj_I, neg_neg, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        linarith
      exact isUnit_of_isUnit_smul_complex hcoer
    · have hcoer : IsUnit (Complex.I • ((uzawaGram b).complexifyL2 - μ • 1)) := by
        refine isUnit_of_coercive _ him_pos fun z ↦ ?_
        rw [smul_apply, inner_smul_left, hinner]
        simp only [RCLike.re_to_complex, Complex.conj_I, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        linarith
      exact isUnit_of_isUnit_smul_complex hcoer
  · have hμ_eq : (μ.re : ℂ) = μ := Complex.ext rfl him.symm
    have hnot_mem : μ.re ∉ Set.Icc (m ^ 2) (M ^ 2) := fun hm ↦
      hμ ⟨μ.re, hm, hμ_eq⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_mem
    rcases hnot_mem with hlt | hgt
    · refine isUnit_of_coercive _ (sub_pos.mpr hlt) fun z ↦ ?_
      rw [hinner]
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [(hbound z).1]
    · have hneg : IsUnit (-((uzawaGram b).complexifyL2 - μ • 1)) := by
        refine isUnit_of_coercive _ (sub_pos.mpr hgt) fun z ↦ ?_
        rw [neg_apply, inner_neg_left, hinner]
        simp only [RCLike.re_to_complex, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [(hbound z).2]
      simpa only [neg_neg] using hneg.neg

end GramQuadraticForm

section ComplexificationProd

variable (V U : Type*)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Canonical unitary equivalence `WithLp 2 (Complexification (WithLp 2 (V × U))) ≃ₗᵢ[ℂ]
WithLp 2 (WithLp 2 (Complexification V) × WithLp 2 (Complexification U))` commuting complexification
and `L²` direct sums. -/
@[expose] def complexificationProdEquiv :
    WithLp 2 (Complexification (WithLp 2 (V × U))) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (Complexification V) × WithLp 2 (Complexification U)) where
  toFun z := WithLp.toLp 2
    (WithLp.toLp 2 ⟨z.ofLp.re.fst, z.ofLp.im.fst⟩,
     WithLp.toLp 2 ⟨z.ofLp.re.snd, z.ofLp.im.snd⟩)
  invFun p := WithLp.toLp 2
    ⟨WithLp.toLp 2 (p.fst.ofLp.re, p.snd.ofLp.re),
     WithLp.toLp 2 (p.fst.ofLp.im, p.snd.ofLp.im)⟩
  map_add' _ _ := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;> rfl
    · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;> rfl
  map_smul' c z := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;> rfl
    · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;> rfl
  left_inv z := by
    refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;>
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      simp only [WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd] <;>
      rfl
  right_inv p := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_ <;>
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] <;>
      rfl
  norm_map' z := by
    change ‖WithLp.toLp 2
      (WithLp.toLp 2 (⟨z.ofLp.re.fst, z.ofLp.im.fst⟩ : Complexification V),
       WithLp.toLp 2 (⟨z.ofLp.re.snd, z.ofLp.im.snd⟩ : Complexification U))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]
    ring

variable {V U}

/-- Forward evaluation formula for `PaperLib.ContinuousLinearMap.complexificationProdEquiv`. -/
@[simp, grind =]
lemma complexificationProdEquiv_apply
    (z : WithLp 2 (Complexification (WithLp 2 (V × U)))) :
    complexificationProdEquiv V U z = WithLp.toLp 2
      (WithLp.toLp 2 ⟨z.ofLp.re.fst, z.ofLp.im.fst⟩,
       WithLp.toLp 2 ⟨z.ofLp.re.snd, z.ofLp.im.snd⟩) := rfl

/-- Inverse evaluation formula for `PaperLib.ContinuousLinearMap.complexificationProdEquiv`. -/
@[simp, grind =]
lemma complexificationProdEquiv_symm_apply
    (p : WithLp 2 (WithLp 2 (Complexification V) × WithLp 2 (Complexification U))) :
    (complexificationProdEquiv V U).symm p = WithLp.toLp 2
      ⟨WithLp.toLp 2 (p.fst.ofLp.re, p.snd.ofLp.re),
       WithLp.toLp 2 (p.fst.ofLp.im, p.snd.ofLp.im)⟩ := rfl

/-- Conjugating `(blockOp A B C D).complexifyL2` by `complexificationProdEquiv V U` produces the
`2 × 2` complexified block operator `blockOp A.complexifyL2 B.complexifyL2 C.complexifyL2
D.complexifyL2`. -/
theorem conjStarAlgEquiv_complexificationProdEquiv_complexifyL2_blockOp
    [CompleteSpace V] [CompleteSpace U]
    (A : V →L[ℝ] V) (B : U →L[ℝ] V) (C : V →L[ℝ] U) (D : U →L[ℝ] U) :
    (complexificationProdEquiv V U).conjStarAlgEquiv (blockOp A B C D).complexifyL2 =
      blockOp A.complexifyL2 B.complexifyL2 C.complexifyL2 D.complexifyL2 := by
  ext p
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, complexificationProdEquiv_symm_apply,
    complexificationProdEquiv_apply, blockOp_apply]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_add,
        Complexification.add_re, ofLp_complexifyL2_apply, complexify_apply_re, blockOp_apply]
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_add,
        Complexification.add_im, ofLp_complexifyL2_apply, complexify_apply_im, blockOp_apply]
  · refine WithLp.ofLp_injective 2 <| Complexification.ext ?_ ?_
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_add,
        Complexification.add_re, ofLp_complexifyL2_apply, complexify_apply_re, blockOp_apply]
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_add,
        Complexification.add_im, ofLp_complexifyL2_apply, complexify_apply_im, blockOp_apply]

end ComplexificationProd

section BlockSchurUnit

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma isUnit_smul_one_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : ℂ} (hs : s ≠ 0) : IsUnit (s • (1 : E →L[ℂ] E)) := by
  refine ⟨⟨s • 1, s⁻¹ • 1, ?_, ?_⟩, rfl⟩
  · ext x
    change s • (s⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  · ext x
    change s⁻¹ • (s • x) = x
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]

private lemma smul_one_mul_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ℂ) (T : E →L[ℂ] E) : (s • (1 : E →L[ℂ] E)) * T = s • T := by
  ext x
  change s • T x = (s • T) x
  rfl

private lemma real_smul_eq_ofReal_smul_complex {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (r : ℝ) (T : WithLp 2 (Complexification X) →L[ℂ] WithLp 2 (Complexification Y)) :
    r • T = ((r : ℂ) • T) := by
  rw [← algebraMap_smul ℂ r T, Complex.coe_algebraMap]

private lemma complexifyL2_real_smul_apply {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (r : ℝ) (T : X →L[ℝ] Y) (x : WithLp 2 (Complexification X)) :
    (r • T).complexifyL2 x = (r : ℂ) • T.complexifyL2 x := by
  rw [complexifyL2_smul, real_smul_eq_ofReal_smul_complex, smul_apply]

private lemma uzawaBlockOp_complexifyL2_resolvent_block
    {b : U →L[ℝ] StrongDual ℝ V} {α ω τ : ℝ} (lam : ℂ) :
    (complexificationProdEquiv V U).conjStarAlgEquiv
        (lam • 1 - (uzawaBlockOp b α ω τ).complexifyL2) =
      blockOp ((lam - ((1 - α : ℝ) : ℂ)) •
          (1 : WithLp 2 (Complexification V) →L[ℂ] WithLp 2 (Complexification V)))
        ((α : ℂ) • (uzawaForward b).complexifyL2)
        ((-(τ * ω / (1 + ω) * (1 - α) : ℝ) : ℂ) • (uzawaAdjoint b).complexifyL2)
        ((lam - 1) • (1 : WithLp 2 (Complexification U) →L[ℂ] WithLp 2 (Complexification U)) +
          ((τ * ω / (1 + ω) * α : ℝ) : ℂ) • (uzawaGram b).complexifyL2) := by
  let Vℂ := WithLp 2 (Complexification V)
  let Uℂ := WithLp 2 (Complexification U)
  let e := complexificationProdEquiv V U
  have hmap :
      e.conjStarAlgEquiv (lam • 1 - (uzawaBlockOp b α ω τ).complexifyL2) =
        lam • (1 : WithLp 2 (Vℂ × Uℂ) →L[ℂ] WithLp 2 (Vℂ × Uℂ)) -
          e.conjStarAlgEquiv (uzawaBlockOp b α ω τ).complexifyL2 := by
    ext p
    have hsub : (lam • (1 : WithLp 2 (Complexification (WithLp 2 (V × U))) →L[ℂ]
          WithLp 2 (Complexification (WithLp 2 (V × U)))) -
          (uzawaBlockOp b α ω τ).complexifyL2) (e.symm p) =
        lam • e.symm p - (uzawaBlockOp b α ω τ).complexifyL2 (e.symm p) := by
      rfl
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hsub, map_sub, map_smul,
      e.apply_symm_apply]
    rfl
  rw [hmap, uzawaBlockOp_def, conjStarAlgEquiv_complexificationProdEquiv_complexifyL2_blockOp,
    ← blockOp_one, ← blockOp_smul, ← blockOp_sub]
  rw [blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    rw [sub_apply, smul_apply, one_apply_eq_self, complexifyL2_real_smul_apply, complexifyL2_id]
    change lam • v - ((1 - α : ℝ) : ℂ) • v = (lam - ((1 - α : ℝ) : ℂ)) • v
    rw [sub_smul]
  · ext u
    rw [sub_apply, smul_apply, zero_apply, smul_zero, zero_sub,
      complexifyL2_real_smul_apply, Complex.ofReal_neg, neg_smul, neg_neg, smul_apply]
  · ext v
    rw [sub_apply, smul_apply, zero_apply, smul_zero, zero_sub,
      complexifyL2_real_smul_apply, smul_apply, neg_smul]
  · ext u
    have hid : (_root_.ContinuousLinearMap.id ℝ U -
          (τ * ω / (1 + ω) * α) • uzawaGram b) =
        _root_.ContinuousLinearMap.id ℝ U +
          (-(τ * ω / (1 + ω) * α)) • uzawaGram b := by
      rw [sub_eq_add_neg, neg_smul]
    rw [sub_apply, smul_apply, add_apply, one_apply_eq_self, hid, complexifyL2_add, add_apply,
      complexifyL2_id, complexifyL2_real_smul_apply, Complex.ofReal_neg, neg_smul, smul_apply]
    change lam • u - (u + -(((τ * ω / (1 + ω) * α : ℝ) : ℂ) • (uzawaGram b).complexifyL2 u)) =
      (lam - 1) • u + ((τ * ω / (1 + ω) * α : ℝ) : ℂ) • (uzawaGram b).complexifyL2 u
    rw [sub_smul, one_smul]
    abel

private lemma uzawaBlockOp_norm_lt_one_of_quad {m M α τTilde t : ℝ} {lam : ℂ}
    (hm_pos : 0 < m) (hM_pos : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    (hτTilde_pos : 0 < τTilde) (hτTilde_lt : τTilde < 2 / M ^ 2)
    (ht_mem : t ∈ Set.Icc (m ^ 2) (M ^ 2))
    (hquad_eq : lam ^ 2 + ((-(2 - α - τTilde * α * t) : ℝ) : ℂ) * lam +
      ((1 - α : ℝ) : ℂ) = 0) :
    ‖lam‖ < 1 := by
  let a₁ : ℝ := -(2 - α - τTilde * α * t)
  let a₀ : ℝ := 1 - α
  have hroots :
      (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).HasRootsInUnitDisk := by
    rw [Polynomial.hasRootsInUnitDisk_quadratic_iff]
    have hm_sq_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    have ht_pos : 0 < t := hm_sq_pos.trans_le ht_mem.1
    have hτTilde_mul_t : τTilde * t < 2 := by
      have h1 : τTilde * t ≤ τTilde * M ^ 2 := mul_le_mul_of_nonneg_left ht_mem.2 hτTilde_pos.le
      have h2 : τTilde * M ^ 2 < (2 / M ^ 2) * M ^ 2 :=
        mul_lt_mul_of_pos_right hτTilde_lt hM_sq_pos
      have h3 : (2 / M ^ 2) * M ^ 2 = 2 := div_mul_cancel₀ 2 hM_sq_pos.ne'
      linarith
    have h1 : 0 < 1 + a₁ + a₀ := by
      dsimp [a₁, a₀]
      nlinarith [mul_pos hτTilde_pos hα0]
    have h2 : 0 < 1 - a₁ + a₀ := by
      dsimp [a₁, a₀]
      have hlt : τTilde * α * t < 2 * α := by
        calc τTilde * α * t = α * (τTilde * t) := by ring
          _ < α * 2 := mul_lt_mul_of_pos_left hτTilde_mul_t hα0
          _ = 2 * α := by ring
      linarith
    have h3 : |a₀| < 1 := by
      dsimp [a₀]
      rw [abs_lt]
      constructor <;> linarith
    exact ⟨h1, h2, h3⟩
  have haeval :
      Polynomial.aeval lam
        (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) = 0 := by
    simpa only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap] using hquad_eq
  exact hroots lam haeval

/-- **Exterior-Disk Resolvent Invertibility for `uzawaBlockOp`:** under `IsInfSupBounded b m M`,
`0 < α < 1`, `0 < ω`, and `0 < τ < 2 / M ^ 2`, the operator
`lam • 1 - (uzawaBlockOp b α ω τ).complexifyL2` is invertible for every `lam : ℂ` with
`1 ≤ ‖lam‖`. -/
theorem isUnit_sub_uzawaBlockOp_complexifyL2
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {α ω τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    IsUnit (lam • 1 - (uzawaBlockOp b α ω τ).complexifyL2) := by
  let τTilde : ℝ := τ * ω / (1 + ω)
  have hω1 : 0 < 1 + ω := by linarith
  have hτTilde_pos : 0 < τTilde := div_pos (mul_pos hτ0 hω) hω1
  have hτTilde_lt_τ : τTilde < τ := by
    have hlt : τ * ω < τ * (1 + ω) := by nlinarith
    exact (div_lt_iff₀ hω1).mpr hlt
  have hτTilde_lt : τTilde < 2 / M ^ 2 := hτTilde_lt_τ.trans hτM
  let Vℂ := WithLp 2 (Complexification V)
  let Uℂ := WithLp 2 (Complexification U)
  let e := complexificationProdEquiv V U
  rw [← MulEquiv.isUnit_map (f := e.conjStarAlgEquiv.toMulEquiv)]
  change IsUnit (e.conjStarAlgEquiv (lam • 1 - (uzawaBlockOp b α ω τ).complexifyL2))
  rw [uzawaBlockOp_complexifyL2_resolvent_block lam]
  let Sℂ : Uℂ →L[ℂ] Vℂ := (uzawaForward b).complexifyL2
  let SStarℂ : Vℂ →L[ℂ] Uℂ := (uzawaAdjoint b).complexifyL2
  let Gℂ : Uℂ →L[ℂ] Uℂ := (uzawaGram b).complexifyL2
  have hGℂ : Gℂ = SStarℂ ∘L Sℂ := by
    dsimp [Gℂ, SStarℂ, Sℂ]
    rw [uzawaGram_def, complexifyL2_comp]
  let δ : ℂ := lam - ((1 - α : ℝ) : ℂ)
  have hδ : δ ≠ 0 := by
    intro h0
    have hlam_eq : lam = ((1 - α : ℝ) : ℂ) := sub_eq_zero.mp h0
    have hnorm_lt : ‖lam‖ < 1 := by
      rw [hlam_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    linarith
  have hA1 : (δ • (1 : Vℂ →L[ℂ] Vℂ)) ∘L (δ⁻¹ • (1 : Vℂ →L[ℂ] Vℂ)) = 1 := by
    rw [smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hδ, one_smul, one_def, id_comp]
  have hA2 : (δ⁻¹ • (1 : Vℂ →L[ℂ] Vℂ)) ∘L (δ • (1 : Vℂ →L[ℂ] Vℂ)) = 1 := by
    rw [smul_comp, comp_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul, one_def, id_comp]
  rw [isUnit_blockOp_iff_of_inverse11 _ _ _ hA1 hA2]
  set C_schur := opSchurComplement11 (δ⁻¹ • (1 : Vℂ →L[ℂ] Vℂ)) ((α : ℂ) • Sℂ)
    ((-(τTilde * (1 - α) : ℝ) : ℂ) • SStarℂ)
    ((lam - 1) • (1 : Uℂ →L[ℂ] Uℂ) + ((τTilde * α : ℝ) : ℂ) • Gℂ)
  have hC_mul :
      δ • C_schur =
        (lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ)) • (1 : Uℂ →L[ℂ] Uℂ) +
          (lam * ((τTilde * α : ℝ) : ℂ)) • Gℂ := by
    ext z
    have hGℂ_apply : SStarℂ (Sℂ z) = Gℂ z := by rw [hGℂ, comp_apply]
    simp only [C_schur, smul_apply, opSchurComplement11_apply, add_apply,
      one_apply_eq_self, map_smul]
    simp only [smul_add, smul_sub, smul_smul, hGℂ_apply]
    have hcoef1 : δ * (lam - 1) = lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ) := by
      dsimp [δ]; push_cast; ring
    have hcoef2 :
        δ * ((τTilde * α : ℝ) : ℂ) -
            δ * ((α : ℂ) * (δ⁻¹ * (-(τTilde * (1 - α) : ℝ) : ℂ))) =
          lam * ((τTilde * α : ℝ) : ℂ) := by
      dsimp [δ]
      have htmp :
          δ * ((α : ℂ) * (δ⁻¹ * (-(τTilde * (1 - α) : ℝ) : ℂ))) =
            (δ * δ⁻¹) * (-((τTilde * (1 - α) : ℝ) : ℂ) * (α : ℂ)) := by ring
      rw [htmp, mul_inv_cancel₀ hδ, one_mul]
      push_cast; ring
    rw [hcoef1, add_sub_assoc, ← sub_smul, hcoef2]
  have hC_unit_iff : IsUnit C_schur ↔ IsUnit (δ • C_schur) :=
    ⟨fun h ↦ by
      rw [← smul_one_mul_complex δ C_schur]
      exact (isUnit_smul_one_complex hδ).mul h,
    isUnit_of_isUnit_smul_complex⟩
  rw [hC_unit_iff, hC_mul]
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; linarith
  have hτα_pos : 0 < τTilde * α := mul_pos hτTilde_pos hα0
  have hc_ne : lam * ((τTilde * α : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hlam_ne (Complex.ofReal_ne_zero.mpr hτα_pos.ne')
  set c : ℂ := lam * ((τTilde * α : ℝ) : ℂ)
  set μ : ℂ := -(lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ)) / c
  have hfactor :
      (lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ)) • (1 : Uℂ →L[ℂ] Uℂ) + c • Gℂ =
        c • (Gℂ - μ • (1 : Uℂ →L[ℂ] Uℂ)) := by
    have hcμ : c * μ = -(lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ)) := by
      dsimp [μ]; exact mul_div_cancel₀ _ hc_ne
    ext z
    simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self]
    rw [smul_sub, smul_smul, hcμ, neg_smul, sub_neg_eq_add, add_comm]
  rw [hfactor]
  by_contra hnot_unit
  have hnot_G : ¬ IsUnit (Gℂ - μ • (1 : Uℂ →L[ℂ] Uℂ)) :=
    fun hG ↦ hnot_unit (by
      rw [← smul_one_mul_complex c (Gℂ - μ • (1 : Uℂ →L[ℂ] Uℂ))]
      exact (isUnit_smul_one_complex hc_ne).mul hG)
  have hμ_mem : μ ∈ Complex.ofReal '' Set.Icc (m ^ 2) (M ^ 2) := by
    by_contra hnot_mem
    exact hnot_G (isUnit_uzawaGram_complexifyL2_sub_smul hb hnot_mem)
  obtain ⟨t, ht_mem, ht_eq⟩ := hμ_mem
  have hquad_eq :
      lam ^ 2 + ((-(2 - α - τTilde * α * t) : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ) = 0 := by
    have hmul : (t : ℂ) * c = -(lam ^ 2 - ((2 - α : ℝ) : ℂ) * lam + ((1 - α : ℝ) : ℂ)) := by
      rw [ht_eq]
      dsimp [μ]
      exact div_mul_cancel₀ _ hc_ne
    dsimp [c] at hmul
    push_cast at hmul ⊢
    linear_combination hmul
  have hlt_one : ‖lam‖ < 1 :=
    uzawaBlockOp_norm_lt_one_of_quad hb.pos_left hb.pos_right hα0 hα1
      hτTilde_pos hτTilde_lt ht_mem hquad_eq
  linarith

end BlockSchurUnit

end SpectralLocalization

/-! ### 4. Convergence of the One-Step Block-Gradient Double Ritz Method -/

section Convergence

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Geometric operator-norm power decay for `uzawaBlockOp b α ω τ` under `IsInfSupBounded b m M`,
`0 < α < 1`, `0 < ω`, and `0 < τ < 2 / M ^ 2`. -/
theorem exists_norm_pow_le_uzawaBlockOp
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {α ω τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) :
    ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖uzawaBlockOp b α ω τ ^ k‖ ≤ C * η ^ k :=
  exists_norm_pow_le_of_isUnit_sub_complexifyL2 (uzawaBlockOp b α ω τ)
    fun _ hlam ↦ isUnit_sub_uzawaBlockOp_complexifyL2 hb hα0 hα1 hω hτ0 hτM hlam

/-- **Convergence of the One-Step Block-Gradient Double Ritz Method:** if
`IsInfSupBounded b m M`, `(rStar, uStar)` is a mixed residual saddle point for `(b, ℓ)`,
`0 < α < 1`, `0 < ω`, `0 < τ < 2 / M ^ 2`, and `(r, u)` satisfies the coupled one-step
block-gradient Double Ritz recurrence for all `k ≥ 1`, then `r k → rStar` in `V` and
`u k → uStar` in `U`. -/
theorem tendsto_of_blockGradientUzawa
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hsaddle : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {α ω τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    {r : ℕ → V} {u : ℕ → U}
    (hrec : ∀ k : ℕ, 1 ≤ k →
      r k = r (k - 1) - α • (r (k - 1) - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (u k))) ∧
      u (k + 1) = u k - ω • (u (k + 1) - u k - τ • uzawaAdjoint b (r k))) :
    Tendsto r atTop (𝓝 rStar) ∧ Tendsto u atTop (𝓝 uStar) := by
  have hω1 : 1 + ω ≠ 0 := by linarith
  let e₀ : WithLp 2 (V × U) := WithLp.toLp 2 (r 0 - rStar, u 1 - uStar)
  have he_pow :
      Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (r k - rStar, u (k + 1) - uStar)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_apply_zero_of_isUnit_sub_complexifyL2 (uzawaBlockOp b α ω τ)
      (fun _ hlam ↦ isUnit_sub_uzawaBlockOp_complexifyL2 hb hα0 hα1 hω hτ0 hτM hlam) e₀
    exact hpow.congr fun k ↦ (uzawaBlockOp_pow_error hsaddle hω1 hrec k).symm
  have hr_sub : Tendsto (fun k : ℕ ↦ r k - rStar) atTop (𝓝 0) := by
    have hfst := (WithLp.fstL 2 ℝ V U).continuous.continuousAt.tendsto.comp he_pow
    simpa only [Function.comp_def, WithLp.fstL_apply, WithLp.toLp_fst, map_zero] using hfst
  have hu_sub : Tendsto (fun k : ℕ ↦ u (k + 1) - uStar) atTop (𝓝 0) := by
    have hsnd := (WithLp.sndL 2 ℝ V U).continuous.continuousAt.tendsto.comp he_pow
    simpa only [Function.comp_def, WithLp.sndL_apply, WithLp.toLp_snd, map_zero] using hsnd
  have hr_tend : Tendsto r atTop (𝓝 rStar) := by
    simpa only [sub_add_cancel, zero_add] using hr_sub.add_const rStar
  have hu_shift : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 uStar) := by
    simpa only [sub_add_cancel, zero_add] using hu_sub.add_const uStar
  have hu_tend : Tendsto u atTop (𝓝 uStar) := (tendsto_add_atTop_iff_nat 1).mp hu_shift
  exact ⟨hr_tend, hu_tend⟩

end Convergence

/-! ### 5. Recurrence Realizability and Concrete Non-Vacuity Witness -/

section Witnesses

/-- Existence of a sequence `(r, u)` realizing the coupled one-step block-gradient Double Ritz
recurrence from arbitrary initial data `(r₀, u₀, u₁)` whenever `1 + ω ≠ 0`. -/
theorem exists_blockGradientUzawa_seq
    {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (α ω τ : ℝ) (hω : 1 + ω ≠ 0) (r₀ : V) (u₀ u₁ : U) :
    ∃ (r : ℕ → V) (u : ℕ → U),
      r 0 = r₀ ∧ u 0 = u₀ ∧ u 1 = u₁ ∧
        ∀ k : ℕ, 1 ≤ k →
          r k = r (k - 1) - α • (r (k - 1) - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (u k))) ∧
          u (k + 1) = u k - ω • (u (k + 1) - u k - τ • uzawaAdjoint b (r k)) := by
  let step : V × U → V × U := fun p ↦
    let rNext := p.1 - α • (p.1 - (InnerProductSpace.toDual ℝ V).symm (ℓ - b p.2))
    let uNext := p.2 + (τ * ω / (1 + ω)) • uzawaAdjoint b rNext
    (rNext, uNext)
  let seq : ℕ → V × U := fun k ↦ Nat.rec (r₀, u₁) (fun _ p ↦ step p) k
  let r : ℕ → V := fun k ↦ (seq k).1
  let u : ℕ → U := fun k ↦ match k with
    | 0 => u₀
    | k + 1 => (seq k).2
  refine ⟨r, u, rfl, rfl, rfl, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  change (seq (m + 1)).1 =
      (seq m).1 - α • ((seq m).1 - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (seq m).2)) ∧
    (seq (m + 1)).2 =
      (seq m).2 - ω • ((seq (m + 1)).2 - (seq m).2 - τ • uzawaAdjoint b (seq (m + 1)).1)
  have h1 : (seq (m + 1)).1 =
      (seq m).1 - α • ((seq m).1 - (InnerProductSpace.toDual ℝ V).symm (ℓ - b (seq m).2)) := rfl
  have h2_expl : (seq (m + 1)).2 =
      (seq m).2 + (τ * ω / (1 + ω)) • uzawaAdjoint b (seq (m + 1)).1 := rfl
  refine ⟨h1, ?_⟩
  rw [h2_expl]
  have hmul : ω * (τ * ω / (1 + ω)) - ω * τ = -(τ * ω / (1 + ω)) := by
    field_simp [hω]
    ring
  calc (seq m).2 + (τ * ω / (1 + ω)) • uzawaAdjoint b (seq (m + 1)).1
      = (seq m).2 - (-(τ * ω / (1 + ω))) • uzawaAdjoint b (seq (m + 1)).1 := by
        rw [neg_smul, sub_neg_eq_add]
    _ = (seq m).2 - (ω * (τ * ω / (1 + ω)) - ω * τ) • uzawaAdjoint b (seq (m + 1)).1 := by
        rw [hmul]
    _ = (seq m).2 - ω • ((seq m).2 + (τ * ω / (1 + ω)) • uzawaAdjoint b (seq (m + 1)).1 -
          (seq m).2 - τ • uzawaAdjoint b (seq (m + 1)).1) := by
        rw [add_sub_cancel_left, smul_sub, smul_smul, smul_smul, sub_smul]

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using
`diagInfSupWitness`: with `m = 1 < 2 = M`, `α = 1 / 2`, `ω = 1 / 2`, `τ = 1 / 4 < 2 / 2 ^ 2`, and
nonzero initial errors, the coupled block-gradient recurrence exists and converges to the unique
mixed residual saddle point. -/
private theorem exists_tendsto_blockGradientUzawa_witness :
    ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (rStar uStar : EuclideanSpace ℝ (Fin 2))
      (r u : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsMixedResidualSaddlePoint diagInfSupWitness ℓ rStar uStar ∧
      r 0 ≠ rStar ∧ u 1 ≠ uStar ∧
      (∀ k : ℕ, 1 ≤ k →
        r k = r (k - 1) - (1 / 2 : ℝ) •
          (r (k - 1) - (InnerProductSpace.toDual ℝ _).symm (ℓ - diagInfSupWitness (u k))) ∧
        u (k + 1) = u k - (1 / 2 : ℝ) •
          (u (k + 1) - u k - (1 / 4 : ℝ) • uzawaAdjoint diagInfSupWitness (r k))) ∧
      Tendsto r atTop (𝓝 rStar) ∧ Tendsto u atTop (𝓝 uStar) := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  obtain ⟨⟨rStar, uStar⟩, hsaddle, _⟩ :=
    existsUnique_isMixedResidualSaddlePoint diagInfSupWitness
      diagInfSupWitness_isInfSupBounded ℓ
  dsimp only at hsaddle
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x ↦ x 0) h
    simp [e₀] at h0
  obtain ⟨r, u, hr0, _, hu1, hrec⟩ :=
    exists_blockGradientUzawa_seq diagInfSupWitness ℓ (1 / 2) (1 / 2) (1 / 4) (by norm_num)
      (rStar + e₀) 0 (uStar + e₀)
  have hr_ne : r 0 ≠ rStar := by
    rw [hr0]
    intro h
    exact he₀ (add_eq_left.mp h)
  have hu_ne : u 1 ≠ uStar := by
    rw [hu1]
    intro h
    exact he₀ (add_eq_left.mp h)
  obtain ⟨hr_tend, hu_tend⟩ := tendsto_of_blockGradientUzawa diagInfSupWitness_isInfSupBounded
    hsaddle (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 2 / (2 : ℝ) ^ 2) hrec
  exact ⟨ℓ, rStar, uStar, r, u, hsaddle, hr_ne, hu_ne, hrec, hr_tend, hu_tend⟩

end Witnesses

end PaperLib.ContinuousLinearMap

end
