/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Vector-Valued Sequence Spaces: Canonical Instances and Duality

Convenience `Fact` instances for canonical sequence spaces (`ℓ^p`, `c_0`, and Köthe duals)
together with the operator-space duality identifications for `SequenceSpace.WeakStarSeqSpace`
and `SequenceSpace.WeakSeqSpace`, the AK-property of reflexive Köthe duals, and the equality
$\lambda^w(X^*) = \lambda^{w^*}(X^*)$.

## Main declarations

* **Canonical `Fact` instances**: `SequenceSpace.instFactIsBKSpaceOfIsAKSpace`,
  `SequenceSpace.instFactHasFinSpanSeqOfIsAKSpace`, `SequenceSpace.instFactIsBKSpaceLp`,
  `SequenceSpace.instFactIsAKSpaceLp`, `SequenceSpace.instFactIsNormalSeqSpaceLp`,
  `SequenceSpace.instFactIsMonotoneSeqNormLp`, `SequenceSpace.instFactIsKSymmetricSeqNormLp`,
  `SequenceSpace.instFactIsSymmetricSeqSpaceLp`, `SequenceSpace.instFactHasFinSpanSeqLp`,
  `SequenceSpace.instFactIsKoethePerfectLp`, `SequenceSpace.instFactIsBKSpaceC0`,
  `SequenceSpace.instFactIsAKSpaceC0`, `SequenceSpace.instFactIsNormalSeqSpaceC0`,
  `SequenceSpace.instFactIsMonotoneSeqNormC0`, `SequenceSpace.instFactIsKSymmetricSeqNormC0`,
  `SequenceSpace.instFactIsSymmetricSeqSpaceC0`, `SequenceSpace.instFactHasFinSpanSeqC0`,
  `SequenceSpace.isSymmetricSeqSpace_koetheDualSpace`,
  `SequenceSpace.instFactIsSymmetricSeqSpaceKoetheDualSpace`,
  `SequenceSpace.isKoethePerfect_koetheDualSpace`,
  `SequenceSpace.instFactIsKoethePerfectKoetheDualSpace`,
  `SequenceSpace.instFactIsNormalSeqSpaceKoetheDualSpace`,
  `SequenceSpace.instFactIsMonotoneSeqNormKoetheDualSpace`,
  `SequenceSpace.instFactIsAKSpaceKoetheDualSpace`.
* **Duality identifications**: `SequenceSpace.weakStarSeqSpaceEquivCLM`,
  `SequenceSpace.strongDualEquivKoetheDual`, `SequenceSpace.koetheDual_isAKSpace_of_reflexive`,
  `SequenceSpace.weakSeqSpaceEquivCLM`, `SequenceSpace.hasSum_weakSeqSpaceEquivCLM`,
  `SequenceSpace.weakSeqSpaceEquivCLM_apply`,
  `SequenceSpace.weakSeqSpaceStrongDualEquivWeakStarSeqSpace`,
  `SequenceSpace.norm_weakSeqSpace_strongDual_eq`,
  `SequenceSpace.weakSeqSpace_eq_weakStarSeqSpace`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Convenience `Fact` instances for canonical sequence spaces -/

section CanonicalFactInstances

/-- An AK-space is in particular a BK-space. -/
instance (priority := 50) instFactIsBKSpaceOfIsAKSpace {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsAKSpace ι)] : Fact (IsBKSpace ι) :=
  ⟨(Fact.out : IsAKSpace ι).isBKSpace⟩

/-- An AK-space contains all standard unit coordinate sequences. -/
instance (priority := 50) instFactHasFinSpanSeqOfIsAKSpace {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsAKSpace ι)] : Fact (HasFinSpanSeq ι) :=
  ⟨(Fact.out : IsAKSpace ι).hasFinSpanSeq⟩

section LpAndC0Facts

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `Fact` instance for `IsBKSpace (lpToSeqLM 𝕜 p)`. -/
instance instFactIsBKSpaceLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Fact (IsBKSpace (lpToSeqLM 𝕜 p)) :=
  ⟨isBKSpace_lp 𝕜 p⟩

/-- `Fact` instance for `IsAKSpace (lpToSeqLM 𝕜 p)` (`1 ≤ p < ∞`). -/
instance instFactIsAKSpaceLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    Fact (IsAKSpace (lpToSeqLM 𝕜 p)) := ⟨isAKSpace_lp 𝕜 p Fact.out⟩

/-- `Fact` instance for `IsNormalSeqSpace (lpToSeqLM 𝕜 p)`. -/
instance instFactIsNormalSeqSpaceLp (p : ℝ≥0∞) : Fact (IsNormalSeqSpace (lpToSeqLM 𝕜 p)) :=
  ⟨isNormalSeqSpace_lp 𝕜 p⟩

/-- `Fact` instance for `IsMonotoneSeqNorm (lpToSeqLM 𝕜 p)`. -/
instance instFactIsMonotoneSeqNormLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsMonotoneSeqNorm (lpToSeqLM 𝕜 p)) := ⟨isMonotoneSeqNorm_lp 𝕜 p⟩

/-- `Fact` instance for `IsKSymmetricSeqNorm (lpToSeqLM 𝕜 p)`. -/
instance instFactIsKSymmetricSeqNormLp (p : ℝ≥0∞) : Fact (IsKSymmetricSeqNorm (lpToSeqLM 𝕜 p)) :=
  ⟨isKSymmetricSeqNorm_lp 𝕜 p⟩

/-- `Fact` instance for `IsSymmetricSeqSpace (lpToSeqLM 𝕜 p)`. -/
instance instFactIsSymmetricSeqSpaceLp (p : ℝ≥0∞) : Fact (IsSymmetricSeqSpace (lpToSeqLM 𝕜 p)) :=
  ⟨(isKSymmetricSeqNorm_lp 𝕜 p).isSymmetricSeqSpace⟩

/-- `Fact` instance for `HasFinSpanSeq (lpToSeqLM 𝕜 p)`. -/
instance instFactHasFinSpanSeqLp (p : ℝ≥0∞) : Fact (HasFinSpanSeq (lpToSeqLM 𝕜 p)) :=
  ⟨hasFinSpanSeq_lp 𝕜 p⟩

/-- `Fact` instance for `IsKoethePerfect (lpToSeqLM 𝕜 p)`. -/
instance instFactIsKoethePerfectLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsKoethePerfect (lpToSeqLM 𝕜 p)) := ⟨isKoethePerfect_lp 𝕜 p⟩

/-- `Fact` instance for `IsBKSpace (c0ToSeqLM 𝕜)`. -/
instance instFactIsBKSpaceC0 : Fact (IsBKSpace (c0ToSeqLM 𝕜)) := ⟨isBKSpace_c0 𝕜⟩

/-- `Fact` instance for `IsAKSpace (c0ToSeqLM 𝕜)`. -/
instance instFactIsAKSpaceC0 : Fact (IsAKSpace (c0ToSeqLM 𝕜)) := ⟨isAKSpace_c0 𝕜⟩

/-- `Fact` instance for `IsNormalSeqSpace (c0ToSeqLM 𝕜)`. -/
instance instFactIsNormalSeqSpaceC0 : Fact (IsNormalSeqSpace (c0ToSeqLM 𝕜)) :=
  ⟨isNormalSeqSpace_c0 𝕜⟩

/-- `Fact` instance for `IsMonotoneSeqNorm (c0ToSeqLM 𝕜)`. -/
instance instFactIsMonotoneSeqNormC0 : Fact (IsMonotoneSeqNorm (c0ToSeqLM 𝕜)) :=
  ⟨isMonotoneSeqNorm_c0 𝕜⟩

/-- `Fact` instance for `IsKSymmetricSeqNorm (c0ToSeqLM 𝕜)`. -/
instance instFactIsKSymmetricSeqNormC0 : Fact (IsKSymmetricSeqNorm (c0ToSeqLM 𝕜)) :=
  ⟨isKSymmetricSeqNorm_c0 𝕜⟩

/-- `Fact` instance for `IsSymmetricSeqSpace (c0ToSeqLM 𝕜)`. -/
instance instFactIsSymmetricSeqSpaceC0 : Fact (IsSymmetricSeqSpace (c0ToSeqLM 𝕜)) :=
  ⟨(isKSymmetricSeqNorm_c0 𝕜).isSymmetricSeqSpace⟩

/-- `Fact` instance for `HasFinSpanSeq (c0ToSeqLM 𝕜)`. -/
instance instFactHasFinSpanSeqC0 : Fact (HasFinSpanSeq (c0ToSeqLM 𝕜)) := ⟨hasFinSpanSeq_c0 𝕜⟩

end LpAndC0Facts

section KoetheDualFacts

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `(E, ι)` is a symmetric sequence space, then so is `KoetheDualSpace ι`. -/
theorem isSymmetricSeqSpace_koetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hSym : IsSymmetricSeqSpace ι) : IsSymmetricSeqSpace (koetheDualToSeqLM ι) := by
  rw [isSymmetricSeqSpace_def]; intro π α hα; rw [range_koetheDualToSeqLM] at hα ⊢
  exact koetheDual_symmetric (fun σ _ h ↦ hSym.comp_perm_mem_range σ h) π hα

/-- `Fact` instance for `IsSymmetricSeqSpace (koetheDualToSeqLM ι)`. -/
instance instFactIsSymmetricSeqSpaceKoetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsSymmetricSeqSpace ι)] : Fact (IsSymmetricSeqSpace (koetheDualToSeqLM ι)) :=
  ⟨isSymmetricSeqSpace_koetheDualSpace Fact.out⟩

/-- Every Köthe dual space `KoetheDualSpace ι` is a Köthe-perfect sequence space. -/
theorem isKoethePerfect_koetheDualSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsKoethePerfect (koetheDualToSeqLM ι) := by
  rw [isKoethePerfect_def, range_koetheDualToSeqLM]
  exact le_antisymm (koetheDual_antitone (subset_koetheDual_koetheDual (Set.range ι)))
    (subset_koetheDual_koetheDual (koetheDual (Set.range ι)))

/-- `Fact` instance for `IsKoethePerfect (koetheDualToSeqLM ι)`. -/
instance instFactIsKoethePerfectKoetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    Fact (IsKoethePerfect (koetheDualToSeqLM ι)) := ⟨isKoethePerfect_koetheDualSpace ι⟩

/-- `Fact` instance for `IsNormalSeqSpace (koetheDualToSeqLM ι)`. -/
instance instFactIsNormalSeqSpaceKoetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    Fact (IsNormalSeqSpace (koetheDualToSeqLM ι)) := ⟨isNormalSeqSpace_koetheDualSpace ι⟩

/-- `Fact` instance for `IsMonotoneSeqNorm (koetheDualToSeqLM ι)`. -/
instance instFactIsMonotoneSeqNormKoetheDualSpace [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] : Fact (IsMonotoneSeqNorm (koetheDualToSeqLM ι)) :=
  ⟨isMonotoneSeqNorm_koetheDualSpace Fact.out⟩

end KoetheDualFacts

end CanonicalFactInstances

/-! ### Private shared helpers -/

private theorem unitSeq_ne' {𝕜 : Type*} [Semiring 𝕜] {n k : ℕ} (h : k ≠ n) :
    (unitSeq n : ℕ → 𝕜) k = 0 := unitSeq_ne h

private theorem unitVec_koetheDual_toSeq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (k n : ℕ) :
    ((hasFinSpanSeq_koetheDualSpace ι).unitVec k).toSeq n = unitSeq k n := by
  rw [← koetheDualToSeqLM_apply, (hasFinSpanSeq_koetheDualSpace ι).apply_unitVec k]

private theorem summable_mul_koetheDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (b : KoetheDualSpace ι) (x : E) : Summable fun n ↦ ι x n * b.toSeq n :=
  ((mem_koetheDual_iff.1 b.mem_koetheDual (ι x) ⟨x, rfl⟩).congr
    fun _ ↦ (norm_mul _ _).symm).of_norm

/-! ### Section 2: Duality identifications and equality of weak and weak-* dual spaces -/

section DualityIdentifications

section WeakStarEquivCLM

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Isometric linear equivalence `WeakStarSeqSpace ι X ≃ₗᵢ[𝕜] (X →L[𝕜] E)` identifying
weak-* sequences in `X^*` with bounded linear operators `X →L[𝕜] E`. -/
noncomputable def weakStarSeqSpaceEquivCLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Fact (IsBKSpace ι)] :
    WeakStarSeqSpace ι X ≃ₗᵢ[𝕜] (X →L[𝕜] E) where
  toFun F := F.evalCLM
  invFun T := ⟨fun n ↦ ((Fact.out : IsBKSpace ι).coordCLM n).comp T,
    fun x ↦ ⟨T x, funext fun n ↦ by simp⟩⟩
  left_inv F := WeakStarSeqSpace.ext (funext fun n ↦ ContinuousLinearMap.ext fun x ↦ by simp)
  right_inv T := ContinuousLinearMap.ext fun x ↦
    (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp)
  map_add' F G := WeakStarSeqSpace.evalCLM_add F G
  map_smul' c F := WeakStarSeqSpace.evalCLM_smul c F
  norm_map' _ := rfl

@[simp] theorem weakStarSeqSpaceEquivCLM_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Fact (IsBKSpace ι)]
    (F : WeakStarSeqSpace ι X) : weakStarSeqSpaceEquivCLM ι X F = F.evalCLM := (rfl)

@[simp] theorem weakStarSeqSpaceEquivCLM_symm_apply_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Fact (IsBKSpace ι)]
    (T : X →L[𝕜] E) (n : ℕ) :
    ((weakStarSeqSpaceEquivCLM ι X).symm T).toSeq n =
      ((Fact.out : IsBKSpace ι).coordCLM n).comp T := (rfl)

end WeakStarEquivCLM

section StrongDualEquivKoetheDualSec

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem sum_range_norm_mul_unitVec_le (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] (f : StrongDual 𝕜 E) (x : E) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖ι x n‖ * ‖f ((Fact.out : IsAKSpace ι).unitVec n)‖ ≤ ‖f‖ * ‖x‖ := by
  have hAK : IsAKSpace ι := Fact.out
  let θ : ℕ → 𝕜 := fun n ↦
    if f (hAK.unitVec n) = 0 then 0 else (‖f (hAK.unitVec n)‖ : 𝕜) / f (hAK.unitVec n)
  have hθ_mul (n : ℕ) : θ n * f (hAK.unitVec n) = (‖f (hAK.unitVec n)‖ : 𝕜) := by
    by_cases hn : f (hAK.unitVec n) = 0
    · simp [θ, hn]
    · simp only [θ, hn, ↓reduceIte]; exact div_mul_cancel₀ _ hn
  have hθ_norm (n : ℕ) : ‖θ n‖ ≤ 1 := by
    by_cases hn : f (hAK.unitVec n) = 0
    · simp [θ, hn]
    · simp only [θ, hn, ↓reduceIte, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      exact (div_self (norm_ne_zero_iff.2 hn)).le
  let s : E := ∑ n ∈ Finset.range N, ((‖ι x n‖ : 𝕜) * θ n) • hAK.unitVec n
  have hfs : ‖f s‖ = ∑ n ∈ Finset.range N, ‖ι x n‖ * ‖f (hAK.unitVec n)‖ := by
    have heq : f s = ((∑ n ∈ Finset.range N, ‖ι x n‖ * ‖f (hAK.unitVec n)‖ : ℝ) : 𝕜) := by
      simp only [s, map_sum, map_smul, smul_eq_mul, mul_assoc, hθ_mul, RCLike.ofReal_mul]
    rw [heq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hs_le : ‖s‖ ≤ ‖x‖ := by
    refine (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le fun k ↦ ?_
    simp only [s, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hAK.apply_unitVec,
      smul_eq_mul]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp [norm_mul, mul_le_of_le_one_right (norm_nonneg _) (hθ_norm k)]
      · intro n _ hnk; rw [unitSeq_ne' hnk.symm, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.2 hk)).elim
    · rw [Finset.sum_eq_zero]; · simp
      · intro n hn; have := Finset.mem_range.1 hn; rw [unitSeq_ne' (by omega), mul_zero]
  rw [← hfs]; exact (f.le_opNorm s).trans (mul_le_mul_of_nonneg_left hs_le (norm_nonneg f))

private noncomputable def strongDualToKoetheDualLM (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] :
    StrongDual 𝕜 E →ₗ[𝕜] KoetheDualSpace ι where
  toFun f := ⟨fun n ↦ f ((Fact.out : IsAKSpace ι).unitVec n),
    mem_koetheDual_iff.2 fun _ ⟨x, hx⟩ ↦ hx ▸ summable_of_sum_range_le (c := ‖f‖ * ‖x‖)
      (fun _ ↦ by positivity) (sum_range_norm_mul_unitVec_le ι f x)⟩
  map_add' _ _ := KoetheDualSpace.ext (funext fun _ ↦ by simp)
  map_smul' _ _ := KoetheDualSpace.ext (funext fun _ ↦ by simp)

private theorem norm_tsum_mul_koetheDual_le (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    (hBK : IsBKSpace ι) (b : KoetheDualSpace ι) (x : E) :
    ‖∑' n, ι x n * b.toSeq n‖ ≤ koetheDualNorm ι b.toSeq * ‖x‖ := by
  calc ‖∑' n, ι x n * b.toSeq n‖
      ≤ ∑' n, ‖ι x n * b.toSeq n‖ := norm_tsum_le_tsum_norm (summable_mul_koetheDual b x).norm
    _ = ∑' n, ‖ι x n‖ * ‖b.toSeq n‖ := tsum_congr fun _ ↦ norm_mul _ _
    _ ≤ ‖x‖ * koetheDualNorm ι b.toSeq :=
        sum_norm_mul_le_norm_mul_koetheDualNorm hBK b.mem_koetheDual x
    _ = koetheDualNorm ι b.toSeq * ‖x‖ := mul_comm _ _

private noncomputable def koetheDualToStrongDualLM (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] : KoetheDualSpace ι →ₗ[𝕜] StrongDual 𝕜 E where
  toFun b := LinearMap.mkContinuous
    { toFun x := ∑' n, ι x n * b.toSeq n
      map_add' x y := by
        simp_rw [map_add, Pi.add_apply, add_mul]
        exact (summable_mul_koetheDual b x).tsum_add (summable_mul_koetheDual b y)
      map_smul' c x := by
        simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    (koetheDualNorm ι b.toSeq)
    (norm_tsum_mul_koetheDual_le ι (Fact.out : IsAKSpace ι).isBKSpace b)
  map_add' b₁ b₂ := ContinuousLinearMap.ext fun x ↦ by
    simp_rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      KoetheDualSpace.toSeq_add, Pi.add_apply, mul_add]
    exact (summable_mul_koetheDual b₁ x).tsum_add (summable_mul_koetheDual b₂ x)
  map_smul' c b := ContinuousLinearMap.ext fun x ↦ by
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      KoetheDualSpace.toSeq_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply]
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

private theorem koetheDualToStrongDual_left_inv (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] (f : StrongDual 𝕜 E) :
    koetheDualToStrongDualLM ι (strongDualToKoetheDualLM ι f) = f :=
  ContinuousLinearMap.ext fun x ↦ by
    have hAK : IsAKSpace ι := Fact.out
    have h1 := (summable_mul_koetheDual (strongDualToKoetheDualLM ι f) x).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ι x n * f (hAK.unitVec n))
        atTop (𝓝 (f x)) := by
      have heq : (fun N ↦ ∑ n ∈ Finset.range N, ι x n * f (hAK.unitVec n)) =
          fun N ↦ f (∑ n ∈ Finset.range N, ι x n • hAK.unitVec n) :=
        funext fun N ↦ by simp [map_sum, map_smul, smul_eq_mul]
      rw [heq]; exact (f.continuous.tendsto x).comp (hAK.tendsto_sum_unitVec x)
    exact tendsto_nhds_unique h1 h2

/-- Isometric linear equivalence `StrongDual 𝕜 E ≃ₗᵢ[𝕜] KoetheDualSpace ι` for a normal
AK-BK sequence space `(E, ι)` with monotone norm. -/
noncomputable def strongDualEquivKoetheDual (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] KoetheDualSpace ι where
  toLinearEquiv :=
    { toLinearMap := strongDualToKoetheDualLM ι
      invFun := koetheDualToStrongDualLM ι
      left_inv := koetheDualToStrongDual_left_inv ι
      right_inv b := KoetheDualSpace.ext (funext fun n ↦ by
        have hAK : IsAKSpace ι := Fact.out
        simp only [strongDualToKoetheDualLM, koetheDualToStrongDualLM, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.mkContinuous_apply, hAK.apply_unitVec]
        rw [tsum_eq_single n (fun k hkn ↦ by rw [unitSeq_ne' hkn, zero_mul])]; simp) }
  norm_map' f := by
    have h_to : ‖strongDualToKoetheDualLM ι f‖ ≤ ‖f‖ := by
      rw [KoetheDualSpace.norm_def]
      refine koetheDualNorm_le_of_forall fun x hx ↦ ?_
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hs := summable_of_sum_range_le (c := ‖f‖ * ‖x‖) (fun _ ↦ by positivity)
        (sum_range_norm_mul_unitVec_le ι f x)
      exact hs.tsum_le_of_sum_range_le fun N ↦
        (sum_range_norm_mul_unitVec_le ι f x N).trans
          ((mul_le_mul_of_nonneg_left hx1 (norm_nonneg f)).trans_eq (mul_one _))
    refine le_antisymm h_to ?_
    have h_inv : ‖koetheDualToStrongDualLM ι (strongDualToKoetheDualLM ι f)‖ ≤
        ‖strongDualToKoetheDualLM ι f‖ := by
      rw [KoetheDualSpace.norm_def]
      exact LinearMap.mkContinuous_norm_le _
        (koetheDualNorm_nonneg ι (strongDualToKoetheDualLM ι f).toSeq)
        (norm_tsum_mul_koetheDual_le ι (Fact.out : IsAKSpace ι).isBKSpace _)
    rwa [koetheDualToStrongDual_left_inv ι f] at h_inv

@[simp] theorem strongDualEquivKoetheDual_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] (f : StrongDual 𝕜 E) (n : ℕ) :
    (strongDualEquivKoetheDual ι f).toSeq n =
      f ((Fact.out : IsAKSpace ι).unitVec n) := (rfl)

@[simp] theorem strongDualEquivKoetheDual_symm_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)] (b : KoetheDualSpace ι) (x : E) :
    (strongDualEquivKoetheDual ι).symm b x = ∑' n, ι x n * b.toSeq n := (rfl)

end StrongDualEquivKoetheDualSec

section KoetheDualAK

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- For a reflexive normal AK-BK sequence space `(E, ι)` with monotone norm,
`KoetheDualSpace ι` has the AK-property. -/
theorem koetheDual_isAKSpace_of_reflexive {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    IsAKSpace (koetheDualToSeqLM ι) where
  isBKSpace := isBKSpace_koetheDualSpace
  unitSeq_mem_range := (hasFinSpanSeq_def (koetheDualToSeqLM ι)).1 (hasFinSpanSeq_koetheDualSpace ι)
  tendsto_section b e' he' := by
    have hAK : IsAKSpace ι := Fact.out
    have he'_seq (k n : ℕ) : (e' k).toSeq n = unitSeq k n := by
      rw [← koetheDualToSeqLM_apply, he' k]
    let S : Submodule 𝕜 (KoetheDualSpace ι) := Submodule.span 𝕜 (Set.range e')
    have hb_mem : b ∈ S.topologicalClosure := by
      by_contra hb_not
      obtain ⟨Φ, hΦ_ker, hΦ_b⟩ :=
        Submodule.exists_dual_forall_mem_eq_zero_eq_one S.isClosed_topologicalClosure hb_not
      let Θ := strongDualEquivKoetheDual ι
      let Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) :=
        Φ.comp Θ.toContinuousLinearEquiv.toContinuousLinearMap
      obtain ⟨x, hx⟩ := hRefl Ψ
      have hx0 : x = 0 := hAK.isBKSpace.injective (funext fun k ↦ by
        have hek : Θ.symm (e' k) x = ι x k := by
          rw [strongDualEquivKoetheDual_symm_apply]; simp_rw [he'_seq k]
          rw [tsum_eq_single k (fun n hnk ↦ by rw [unitSeq_ne' hnk, mul_zero])]; simp
        have hzero : Θ.symm (e' k) x = 0 := by
          have h1 : Θ.symm (e' k) x = Ψ (Θ.symm (e' k)) := by rw [← hx, NormedSpace.dual_def]
          rw [h1]; change Φ (Θ (Θ.symm (e' k))) = 0; rw [Θ.apply_symm_apply]
          exact hΦ_ker (e' k) (Submodule.le_topologicalClosure S (Submodule.subset_span ⟨k, rfl⟩))
        rw [← hek, hzero, map_zero, Pi.zero_apply])
      have hΦ0 : Φ b = 0 := by
        have h1 : Φ b = Ψ (Θ.symm b) := by change Φ b = Φ (Θ (Θ.symm b)); rw [Θ.apply_symm_apply]
        rw [h1, ← hx, hx0, map_zero, zero_apply]
      exact one_ne_zero (hΦ_b.symm.trans hΦ0)
    let P : ℕ → KoetheDualSpace ι →ₗ[𝕜] KoetheDualSpace ι := fun N ↦
      { toFun y := ∑ k ∈ Finset.range N, y.toSeq k • e' k
        map_add' y z := by
          simp only [KoetheDualSpace.toSeq_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' c y := by
          simp only [KoetheDualSpace.toSeq_smul, Pi.smul_apply, smul_eq_mul, smul_smul,
            Finset.smul_sum, RingHom.id_apply] }
    have hP_apply (N n : ℕ) (y : KoetheDualSpace ι) :
        (P N y).toSeq n = if n < N then y.toSeq n else 0 := by
      change (∑ k ∈ Finset.range N, y.toSeq k • e' k).toSeq n = _
      have hseq : ∀ s : Finset ℕ, (∑ k ∈ s, y.toSeq k • e' k).toSeq n =
          ∑ k ∈ s, y.toSeq k * (e' k).toSeq n := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, KoetheDualSpace.toSeq_add,
            Pi.add_apply, KoetheDualSpace.toSeq_smul, Pi.smul_apply, smul_eq_mul, ih]
      rw [hseq]
      by_cases hn : n < N
      · rw [ite_eq_left hn, Finset.sum_eq_single n]
        · simp [he'_seq n n]
        · intro k _ hkn; rw [he'_seq k n, unitSeq_ne' hkn.symm, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_range.2 hn)).elim
      · rw [ite_eq_right hn, Finset.sum_eq_zero]
        intro k hk; have := Finset.mem_range.1 hk
        rw [he'_seq k n, unitSeq_ne' (by omega), mul_zero]
    have hP_norm (N : ℕ) (y : KoetheDualSpace ι) : ‖P N y‖ ≤ ‖y‖ := by
      have hle : ∀ n, ‖koetheDualToSeqLM ι (P N y) n‖ ≤ ‖koetheDualToSeqLM ι y n‖ := fun n ↦ by
        rw [koetheDualToSeqLM_apply, koetheDualToSeqLM_apply, hP_apply]; split_ifs <;> simp
      exact (isMonotoneSeqNorm_koetheDualSpace hAK.isBKSpace).norm_le_of_forall_le hle
    have hP_unit (j N : ℕ) (hj : j < N) : P N (e' j) = e' j := by
      ext n; rw [hP_apply]; by_cases hn : n < N
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn, he'_seq j n, unitSeq_ne' (by omega)]
    have hP_span (z : KoetheDualSpace ι) (hz : z ∈ S) : ∃ N₀ : ℕ, ∀ N ≥ N₀, P N z = z := by
      induction hz using Submodule.span_induction with
      | mem _ hmem => obtain ⟨j, rfl⟩ := hmem; exact ⟨j + 1, fun N hN ↦ hP_unit j N (by omega)⟩
      | zero => exact ⟨0, fun N _ ↦ map_zero (P N)⟩
      | add u v _ _ ihu ihv =>
        obtain ⟨N₁, hN₁⟩ := ihu; obtain ⟨N₂, hN₂⟩ := ihv
        exact ⟨max N₁ N₂, fun N hN ↦ by
          rw [map_add, hN₁ N ((le_max_left _ _).trans hN), hN₂ N ((le_max_right _ _).trans hN)]⟩
      | smul c u _ ihu =>
        obtain ⟨N₁, hN₁⟩ := ihu; exact ⟨N₁, fun N hN ↦ by rw [map_smul, hN₁ N hN]⟩
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨z, hzS, hbz⟩ := Metric.mem_closure_iff.1 hb_mem (ε / 3) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hP_span z hzS; refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm] at hbz ⊢; simp only [koetheDualToSeqLM_apply]
    have htri : ‖P N b - b‖ ≤ ‖P N (b - z)‖ + ‖z - b‖ := by
      have heq : P N b - b = P N (b - z) + (z - b) := by rw [map_sub, hN₀ N hN]; abel
      rw [heq]; exact norm_add_le _ _
    calc ‖P N b - b‖ ≤ ‖P N (b - z)‖ + ‖z - b‖ := htri
      _ ≤ ‖b - z‖ + ‖z - b‖ := add_le_add (hP_norm N (b - z)) le_rfl
      _ = ‖b - z‖ + ‖b - z‖ := by rw [norm_sub_rev z b]
      _ < ε / 3 + ε / 3 := add_lt_add hbz hbz
      _ < ε := by linarith

/-- `Fact` instance for `IsAKSpace (koetheDualToSeqLM ι)` when `(E, ι)` is reflexive. -/
instance instFactIsAKSpaceKoetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))] :
    Fact (IsAKSpace (koetheDualToSeqLM ι)) :=
  ⟨koetheDual_isAKSpace_of_reflexive Fact.out⟩

end KoetheDualAK

section WeakSeqEquivCLM

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

private theorem dual_sum_koetheDual_le (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsBKSpace ι)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) (s : Finset ℕ) (f : StrongDual 𝕜 X) :
    ‖f (∑ n ∈ s, b.toSeq n • x.toSeq n)‖ ≤ (‖x‖ * ‖b‖) * ‖f‖ := by
  calc ‖f (∑ n ∈ s, b.toSeq n • x.toSeq n)‖
      = ‖∑ n ∈ s, b.toSeq n * f (x.toSeq n)‖ := by simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ n ∈ s, ‖ι (x.evalCLM f) n‖ * ‖b.toSeq n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [WeakSeqSpace.ι_evalCLM, norm_mul, mul_comm])
    _ ≤ ∑' n, ‖ι (x.evalCLM f) n‖ * ‖b.toSeq n‖ :=
        ((mem_koetheDual_iff.1 b.mem_koetheDual (ι (x.evalCLM f)) ⟨_, rfl⟩).sum_le_tsum
          s fun _ _ ↦ by positivity)
    _ ≤ ‖x.evalCLM f‖ * ‖b‖ :=
        sum_norm_mul_le_norm_mul_koetheDualNorm Fact.out b.mem_koetheDual _
    _ ≤ (‖x‖ * ‖b‖) * ‖f‖ := by
        rw [KoetheDualSpace.norm_def]
        exact (mul_le_mul_of_nonneg_right (x.norm_eval_le f)
          (koetheDualNorm_nonneg ι b.toSeq)).trans_eq (by ring)

private theorem koetheDual_tail_bound (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ s : Finset ℕ, (∀ n ∈ s, m ≤ n) →
      ‖∑ n ∈ s, b.toSeq n • x.toSeq n‖ < ε := by
  have hAK : IsAKSpace ι := Fact.out
  have hAK_dual : IsAKSpace (koetheDualToSeqLM ι) := koetheDual_isAKSpace_of_reflexive hRefl
  let hSpan_dual : HasFinSpanSeq (koetheDualToSeqLM ι) := hasFinSpanSeq_koetheDualSpace ι
  let tail : ℕ → KoetheDualSpace ι :=
    fun M ↦ b - ∑ k ∈ Finset.range M, b.toSeq k • hSpan_dual.unitVec k
  have htail_seq (M n : ℕ) : (tail M).toSeq n = if n < M then 0 else b.toSeq n := by
    simp only [tail, KoetheDualSpace.toSeq_sub, Pi.sub_apply]
    have hsum : (∑ k ∈ Finset.range M, b.toSeq k • hSpan_dual.unitVec k).toSeq n =
        if n < M then b.toSeq n else 0 := by
      simpa only [koetheDualToSeqLM_apply] using hSpan_dual.apply_sum_unitVec b.toSeq M n
    rw [hsum]; split_ifs <;> simp
  have htail_mono {m M : ℕ} (hmM : M ≤ m) : ‖tail m‖ ≤ ‖tail M‖ := by
    have hle : ∀ n, ‖koetheDualToSeqLM ι (tail m) n‖ ≤ ‖koetheDualToSeqLM ι (tail M) n‖ :=
      fun n ↦ by
        rw [koetheDualToSeqLM_apply, koetheDualToSeqLM_apply, htail_seq m n, htail_seq M n]
        by_cases hnM : n < M
        · simp [hnM, lt_of_lt_of_le hnM hmM]
        · by_cases hnm : n < m <;> simp [hnM, hnm]
    exact (isMonotoneSeqNorm_koetheDualSpace hAK.isBKSpace).norm_le_of_forall_le hle
  have htail_lim : Tendsto (fun M ↦ ‖tail M‖) atTop (𝓝 0) := by
    have hsub : Tendsto tail atTop (𝓝 (b - b)) :=
      tendsto_const_nhds.sub (by
        simpa only [koetheDualToSeqLM_apply] using
          hAK_dual.tendsto_section b hSpan_dual.unitVec hSpan_dual.apply_unitVec)
    rw [sub_self] at hsub
    refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hsub δ hδ
    refine ⟨M, fun m hm ↦ ?_⟩; have hm' := hM m hm; rw [dist_eq_norm, sub_zero] at hm'
    rw [Real.dist_eq, sub_zero, KoetheDualSpace.norm_def,
      abs_of_nonneg (koetheDualNorm_nonneg ι (tail m).toSeq)]; exact hm'
  have hmul_lim : Tendsto (fun M ↦ ‖x‖ * ‖tail M‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htail_lim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hmul_lim ε hε
  simp_rw [Real.dist_eq, sub_zero] at hM
  have hM_lt : ‖x‖ * ‖tail M‖ < ε := by
    have hle := hM M le_rfl; rw [KoetheDualSpace.norm_def] at hle ⊢
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg x) (koetheDualNorm_nonneg ι (tail M).toSeq))] at hle
  refine ⟨M, fun m hm s hs ↦ ?_⟩
  have hs_le : ‖∑ n ∈ s, b.toSeq n • x.toSeq n‖ ≤ ‖x‖ * ‖tail m‖ := by
    rw [KoetheDualSpace.norm_def]
    refine NormedSpace.norm_le_dual_bound 𝕜 _
      (mul_nonneg (norm_nonneg x) (koetheDualNorm_nonneg ι (tail m).toSeq)) fun f ↦ ?_
    have heq : ∑ n ∈ s, b.toSeq n • x.toSeq n = ∑ n ∈ s, (tail m).toSeq n • x.toSeq n :=
      Finset.sum_congr rfl fun n hn ↦ by rw [htail_seq m n, ite_eq_right (not_lt.2 (hs n hn))]
    rw [heq, ← KoetheDualSpace.norm_def]; exact dual_sum_koetheDual_le ι x (tail m) s f
  exact hs_le.trans_lt ((mul_le_mul_of_nonneg_left (htail_mono hm) (norm_nonneg x)).trans_lt hM_lt)

private noncomputable def weakSeqSeriesLim (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) : X :=
  limUnder atTop fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n

private theorem tendsto_weakSeqSeriesLim (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n)
      atTop (𝓝 (weakSeqSeriesLim ι X x b)) := by
  have hcauchy : CauchySeq fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := koetheDual_tail_bound ι X hRefl x b hε
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hmn]
      exact hM m hm (Finset.Ico m n) fun k hk ↦ (Finset.mem_Ico.1 hk).1
    · rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hnm]
      exact hM n hn (Finset.Ico n m) fun k hk ↦ (Finset.mem_Ico.1 hk).1
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

private theorem weakSeqToCLM_bound (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) :
    ‖weakSeqSeriesLim ι X x b‖ ≤ ‖x‖ * ‖b‖ :=
  le_of_tendsto (tendsto_weakSeqSeriesLim ι X hRefl x b).norm
    (Eventually.of_forall fun N ↦ by
      rw [KoetheDualSpace.norm_def]
      refine NormedSpace.norm_le_dual_bound 𝕜 _
        (mul_nonneg (norm_nonneg x) (koetheDualNorm_nonneg ι b.toSeq)) fun f ↦ ?_
      rw [← KoetheDualSpace.norm_def]; exact dual_sum_koetheDual_le ι x b (Finset.range N) f)

private noncomputable def weakSeqToCLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) : KoetheDualSpace ι →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := weakSeqSeriesLim ι X x
      map_add' b₁ b₂ := by
        have hsum : (fun N ↦ ∑ n ∈ Finset.range N, (b₁ + b₂).toSeq n • x.toSeq n) =
            (fun N ↦ ∑ n ∈ Finset.range N, b₁.toSeq n • x.toSeq n) +
              (fun N ↦ ∑ n ∈ Finset.range N, b₂.toSeq n • x.toSeq n) :=
          funext fun N ↦ by simp [add_smul, Finset.sum_add_distrib]
        have h12 := tendsto_weakSeqSeriesLim ι X hRefl x (b₁ + b₂)
        rw [hsum] at h12
        exact tendsto_nhds_unique h12
          ((tendsto_weakSeqSeriesLim ι X hRefl x b₁).add
            (tendsto_weakSeqSeriesLim ι X hRefl x b₂))
      map_smul' c b := by
        have hsm : (fun N ↦ ∑ n ∈ Finset.range N, (c • b).toSeq n • x.toSeq n) =
            fun N ↦ c • ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n :=
          funext fun N ↦ by simp [smul_smul, Finset.smul_sum]
        have hc := tendsto_weakSeqSeriesLim ι X hRefl x (c • b)
        rw [hsm] at hc
        exact tendsto_nhds_unique hc
          ((tendsto_weakSeqSeriesLim ι X hRefl x b).const_smul c) }
    ‖x‖ (weakSeqToCLM_bound ι X hRefl x)

private theorem weakSeqToCLM_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) :
    weakSeqToCLM ι X hRefl x b = weakSeqSeriesLim ι X x b := by
  dsimp only [weakSeqToCLM]; rw [LinearMap.mkContinuous_apply]; rfl

private theorem clm_unitVec_dual_eq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (T : KoetheDualSpace ι →L[𝕜] X) (f : StrongDual 𝕜 X) :
    ∃ y : E, NormedSpace.inclusionInDoubleDual 𝕜 E y = (f.comp T).comp
      (strongDualEquivKoetheDual ι).toContinuousLinearEquiv.toContinuousLinearMap ∧
      ∀ k : ℕ, ι y k = f (T ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)) := by
  let Θ := strongDualEquivKoetheDual ι
  let Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) :=
    (f.comp T).comp Θ.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨y, hy⟩ := hRefl Ψ; refine ⟨y, hy, fun k ↦ ?_⟩
  have hek : Θ.symm ((hasFinSpanSeq_koetheDualSpace ι).unitVec k) y = ι y k := by
    rw [strongDualEquivKoetheDual_symm_apply]; simp_rw [unitVec_koetheDual_toSeq ι k]
    rw [tsum_eq_single k (fun n hnk ↦ by rw [unitSeq_ne' hnk, mul_zero])]; simp
  have hval : Θ.symm ((hasFinSpanSeq_koetheDualSpace ι).unitVec k) y =
      f (T ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)) := by
    have h1 : Θ.symm ((hasFinSpanSeq_koetheDualSpace ι).unitVec k) y =
        Ψ (Θ.symm ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)) := by
      rw [← hy, NormedSpace.dual_def]
    rw [h1]
    change (f.comp T) (Θ (Θ.symm ((hasFinSpanSeq_koetheDualSpace ι).unitVec k))) =
      f (T ((hasFinSpanSeq_koetheDualSpace ι).unitVec k))
    rw [Θ.apply_symm_apply, ContinuousLinearMap.comp_apply]
  exact hek.symm.trans hval

private noncomputable def clmToWeakSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (T : KoetheDualSpace ι →L[𝕜] X) : WeakSeqSpace ι X where
  toSeq k := T ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)
  mem_weakSeq f := by obtain ⟨y, _, hy⟩ := clm_unitVec_dual_eq ι hRefl T f; exact ⟨y, funext hy⟩

private theorem norm_clmToWeakSeq_le (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (T : KoetheDualSpace ι →L[𝕜] X) : ‖clmToWeakSeq ι X hRefl T‖ ≤ ‖T‖ := by
  have hAK : IsAKSpace ι := Fact.out; rw [WeakSeqSpace.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ ?_
  obtain ⟨y, hy, hy_coord⟩ := clm_unitVec_dual_eq ι hRefl T f
  have hy_eval : (clmToWeakSeq ι X hRefl T).evalCLM f = y :=
    hAK.isBKSpace.injective (funext fun k ↦ by rw [WeakSeqSpace.ι_evalCLM, hy_coord k]; rfl)
  rw [hy_eval, ← (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_map y]
  change ‖NormedSpace.inclusionInDoubleDual 𝕜 E y‖ ≤ ‖T‖ * ‖f‖; rw [hy]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))
    fun g ↦ ?_
  change ‖f (T (strongDualEquivKoetheDual ι g))‖ ≤ ‖T‖ * ‖f‖ * ‖g‖
  calc ‖f (T (strongDualEquivKoetheDual ι g))‖
      ≤ ‖f‖ * ‖T (strongDualEquivKoetheDual ι g)‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖T‖ * ‖strongDualEquivKoetheDual ι g‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg f)
    _ = ‖T‖ * ‖f‖ * ‖g‖ := by rw [(strongDualEquivKoetheDual ι).norm_map]; ring

private theorem clmToWeakSeq_left_inv (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) : clmToWeakSeq ι X hRefl (weakSeqToCLM ι X hRefl x) = x :=
  WeakSeqSpace.ext (funext fun k ↦ by
    dsimp only [clmToWeakSeq]; rw [weakSeqToCLM_apply]
    have hlim := tendsto_weakSeqSeriesLim ι X hRefl x
      ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)
    have hev : (fun N ↦ ∑ n ∈ Finset.range N,
        ((hasFinSpanSeq_koetheDualSpace ι).unitVec k).toSeq n • x.toSeq n) =ᶠ[atTop]
        fun _ ↦ x.toSeq k := by
      filter_upwards [eventually_gt_atTop k] with N hN
      simp_rw [unitVec_koetheDual_toSeq ι k]
      rw [Finset.sum_eq_single k (fun n _ hnk ↦ by rw [unitSeq_ne' hnk, zero_smul])
        (fun hk ↦ (hk (Finset.mem_range.2 hN)).elim)]
      simp
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm))

/-- Isometric linear equivalence `WeakSeqSpace ι X ≃ₗᵢ[𝕜] (KoetheDualSpace ι →L[𝕜] X)`
for a reflexive AK-BK sequence space `(E, ι)` with monotone norm. -/
noncomputable def weakSeqSpaceEquivCLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    WeakSeqSpace ι X ≃ₗᵢ[𝕜] (KoetheDualSpace ι →L[𝕜] X) where
  toFun := weakSeqToCLM ι X hRefl
  invFun := clmToWeakSeq ι X hRefl
  map_add' x y := ContinuousLinearMap.ext fun b ↦ by
    rw [add_apply, weakSeqToCLM_apply, weakSeqToCLM_apply, weakSeqToCLM_apply]
    have hsum : (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • (x + y).toSeq n) =
        (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n) +
          (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • y.toSeq n) :=
      funext fun N ↦ by
        simp only [WeakSeqSpace.toSeq_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    have hxy := tendsto_weakSeqSeriesLim ι X hRefl (x + y) b
    rw [hsum] at hxy
    exact tendsto_nhds_unique hxy
      ((tendsto_weakSeqSeriesLim ι X hRefl x b).add (tendsto_weakSeqSeriesLim ι X hRefl y b))
  map_smul' c x := ContinuousLinearMap.ext fun b ↦ by
    rw [RingHom.id_apply, smul_apply, weakSeqToCLM_apply, weakSeqToCLM_apply]
    have hsm : (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • (c • x).toSeq n) =
        fun N ↦ c • ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n :=
      funext fun N ↦ by
        simp only [WeakSeqSpace.toSeq_smul, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]
    have hcx := tendsto_weakSeqSeriesLim ι X hRefl (c • x) b
    rw [hsm] at hcx
    exact tendsto_nhds_unique hcx ((tendsto_weakSeqSeriesLim ι X hRefl x b).const_smul c)
  left_inv := clmToWeakSeq_left_inv ι X hRefl
  right_inv T := ContinuousLinearMap.ext fun b ↦ by
    have hAK_dual : IsAKSpace (koetheDualToSeqLM ι) := koetheDual_isAKSpace_of_reflexive hRefl
    rw [weakSeqToCLM_apply]
    have h1 := tendsto_weakSeqSeriesLim ι X hRefl (clmToWeakSeq ι X hRefl T) b
    have hseq (n : ℕ) : (clmToWeakSeq ι X hRefl T).toSeq n =
        T ((hasFinSpanSeq_koetheDualSpace ι).unitVec n) := by change T _ = T _; rfl
    simp_rw [hseq] at h1
    have h2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        b.toSeq n • T ((hasFinSpanSeq_koetheDualSpace ι).unitVec n)) atTop (𝓝 (T b)) := by
      have heq : (fun N ↦ ∑ n ∈ Finset.range N,
          b.toSeq n • T ((hasFinSpanSeq_koetheDualSpace ι).unitVec n)) =
          fun N ↦ T (∑ n ∈ Finset.range N,
            koetheDualToSeqLM ι b n • (hasFinSpanSeq_koetheDualSpace ι).unitVec n) :=
        funext fun N ↦ by simp only [koetheDualToSeqLM_apply, map_sum, map_smul]
      rw [heq]
      exact (T.continuous.tendsto b).comp (hAK_dual.tendsto_section b
        (hasFinSpanSeq_koetheDualSpace ι).unitVec
        (hasFinSpanSeq_koetheDualSpace ι).apply_unitVec)
    exact tendsto_nhds_unique h1 h2
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · change ‖LinearMap.mkContinuous _ ‖x‖ (weakSeqToCLM_bound ι X hRefl x)‖ ≤ ‖x‖
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (weakSeqToCLM_bound ι X hRefl x)
    · have h2 := norm_clmToWeakSeq_le ι X hRefl (weakSeqToCLM ι X hRefl x)
      rwa [clmToWeakSeq_left_inv ι X hRefl x] at h2

@[simp] theorem weakSeqSpaceEquivCLM_symm_apply_toSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (T : KoetheDualSpace ι →L[𝕜] X) (k : ℕ) :
    ((weakSeqSpaceEquivCLM ι X hRefl).symm T).toSeq k =
      T ((hasFinSpanSeq_koetheDualSpace ι).unitVec k) := (rfl)

/-- Series convergence `HasSum (fun n ↦ b.toSeq n • x.toSeq n) (weakSeqSpaceEquivCLM ι X hRefl x b)`
for `x : WeakSeqSpace ι X` and `b : KoetheDualSpace ι`. -/
theorem hasSum_weakSeqSpaceEquivCLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) :
    HasSum (fun n ↦ b.toSeq n • x.toSeq n) (weakSeqSpaceEquivCLM ι X hRefl x b) := by
  have hsum : Summable fun n ↦ b.toSeq n • x.toSeq n := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := koetheDual_tail_bound ι X hRefl x b hε
    exact ⟨Finset.range M, fun t ht ↦ hM M le_rfl t fun n hn ↦
      not_lt.1 fun h ↦ Finset.disjoint_left.1 ht hn (Finset.mem_range.2 h)⟩
  have hlim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x.toSeq n)
      atTop (𝓝 (weakSeqSpaceEquivCLM ι X hRefl x b)) := by
    change Tendsto _ atTop (𝓝 (weakSeqToCLM ι X hRefl x b))
    rw [weakSeqToCLM_apply]; exact tendsto_weakSeqSeriesLim ι X hRefl x b
  exact (tendsto_nhds_unique hlim hsum.hasSum.tendsto_sum_nat) ▸ hsum.hasSum

/-- Formula `weakSeqSpaceEquivCLM ι X hRefl x b = ∑' n, b.toSeq n • x.toSeq n`. -/
theorem weakSeqSpaceEquivCLM_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (x : WeakSeqSpace ι X) (b : KoetheDualSpace ι) :
    weakSeqSpaceEquivCLM ι X hRefl x b = ∑' n, b.toSeq n • x.toSeq n :=
  (hasSum_weakSeqSpaceEquivCLM ι X hRefl x b).tsum_eq.symm

end WeakSeqEquivCLM

section WeakSeqEqWeakStarSeq

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

private noncomputable def dualPullbackCLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (F : WeakStarSeqSpace ι X) : KoetheDualSpace ι →L[𝕜] StrongDual 𝕜 X :=
  let Θ := strongDualEquivKoetheDual ι
  LinearMap.mkContinuous
    { toFun b := (Θ.symm b).comp F.evalCLM
      map_add' b₁ b₂ := ContinuousLinearMap.ext fun x ↦ by
        rw [ContinuousLinearMap.comp_apply, map_add, add_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      map_smul' c b := ContinuousLinearMap.ext fun x ↦ by
        rw [RingHom.id_apply, ContinuousLinearMap.comp_apply, map_smul, smul_apply, smul_apply,
          ContinuousLinearMap.comp_apply] }
    ‖F‖
    fun b ↦ by
      rw [KoetheDualSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg F) (koetheDualNorm_nonneg ι b.toSeq)) fun x ↦ ?_
      change ‖(Θ.symm b) (F.evalCLM x)‖ ≤ ‖F‖ * koetheDualNorm ι b.toSeq * ‖x‖
      calc ‖(Θ.symm b) (F.evalCLM x)‖
          ≤ ‖Θ.symm b‖ * ‖F.evalCLM x‖ := (Θ.symm b).le_opNorm _
        _ ≤ koetheDualNorm ι b.toSeq * (‖F‖ * ‖x‖) := by
            rw [Θ.symm.norm_map, KoetheDualSpace.norm_def]
            exact mul_le_mul_of_nonneg_left (F.norm_eval_le x) (koetheDualNorm_nonneg ι b.toSeq)
        _ = (‖F‖ * koetheDualNorm ι b.toSeq) * ‖x‖ := by ring

private theorem dualPullbackCLM_unitVec (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (F : WeakStarSeqSpace ι X) (k : ℕ) :
    dualPullbackCLM ι X F ((hasFinSpanSeq_koetheDualSpace ι).unitVec k) = F.toSeq k := by
  ext x
  change ((strongDualEquivKoetheDual ι).symm
    ((hasFinSpanSeq_koetheDualSpace ι).unitVec k)) (F.evalCLM x) = F.toSeq k x
  rw [strongDualEquivKoetheDual_symm_apply]; simp_rw [unitVec_koetheDual_toSeq ι k]
  rw [tsum_eq_single k (fun n hnk ↦ by rw [unitSeq_ne' hnk, mul_zero])]; simp

/-- Isometric linear equivalence `WeakSeqSpace ι (StrongDual 𝕜 X) ≃ₗᵢ[𝕜] WeakStarSeqSpace ι X`
for a reflexive AK-BK sequence space `(E, ι)` with monotone norm. -/
noncomputable def weakSeqSpaceStrongDualEquivWeakStarSeqSpace
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    WeakSeqSpace ι (StrongDual 𝕜 X) ≃ₗᵢ[𝕜] WeakStarSeqSpace ι X where
  toFun G := ⟨G.toSeq, fun x ↦ by
    simpa only [NormedSpace.dual_def] using
      G.mem_weakSeq (NormedSpace.inclusionInDoubleDual 𝕜 X x)⟩
  invFun F := ⟨F.toSeq, fun Φ ↦ by
    have hmem := ((weakSeqSpaceEquivCLM ι (StrongDual 𝕜 X) hRefl).symm
      (dualPullbackCLM ι X F)).mem_weakSeq Φ
    have heq : ((weakSeqSpaceEquivCLM ι (StrongDual 𝕜 X) hRefl).symm
        (dualPullbackCLM ι X F)).toSeq = F.toSeq := by
      ext k; rw [weakSeqSpaceEquivCLM_symm_apply_toSeq, dualPullbackCLM_unitVec]
    rwa [heq] at hmem⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' G := by
    have hAK : IsAKSpace ι := Fact.out
    let F : WeakStarSeqSpace ι X := ⟨G.toSeq, fun x ↦ by
      simpa only [NormedSpace.dual_def] using
        G.mem_weakSeq (NormedSpace.inclusionInDoubleDual 𝕜 X x)⟩
    have hle1 : ‖F‖ ≤ ‖G‖ := by
      rw [WeakStarSeqSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun x ↦ ?_
      have heval : F.evalCLM x = G.evalCLM (NormedSpace.inclusionInDoubleDual 𝕜 X x) :=
        hAK.isBKSpace.injective (funext fun n ↦ by simp [F])
      rw [heval]
      exact (G.norm_eval_le _).trans (mul_le_mul_of_nonneg_left
        ((NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x).le (norm_nonneg G))
    have hle2 : ‖G‖ ≤ ‖F‖ := by
      have heq_G : G = (weakSeqSpaceEquivCLM ι (StrongDual 𝕜 X) hRefl).symm
          (dualPullbackCLM ι X F) := by
        ext k; rw [weakSeqSpaceEquivCLM_symm_apply_toSeq, dualPullbackCLM_unitVec]
      have hnorm_symm :
          ‖(weakSeqSpaceEquivCLM ι (StrongDual 𝕜 X) hRefl).symm (dualPullbackCLM ι X F)‖ =
          ‖dualPullbackCLM ι X F‖ :=
        (weakSeqSpaceEquivCLM ι (StrongDual 𝕜 X) hRefl).symm.norm_map _
      rw [heq_G, hnorm_symm]; dsimp only [dualPullbackCLM]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg F) _
    exact le_antisymm hle1 hle2

@[simp] theorem weakSeqSpaceStrongDualEquivWeakStarSeqSpace_apply
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (G : WeakSeqSpace ι (StrongDual 𝕜 X)) (n : ℕ) :
    (weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl G).toSeq n = G.toSeq n := (rfl)

@[simp] theorem weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (F : WeakStarSeqSpace ι X) (n : ℕ) :
    ((weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl).symm F).toSeq n = F.toSeq n := (rfl)

/-- Norm equality between `WeakSeqSpace ι (StrongDual 𝕜 X)` and `WeakStarSeqSpace ι X`. -/
theorem norm_weakSeqSpace_strongDual_eq (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (G : WeakSeqSpace ι (StrongDual 𝕜 X)) (F : WeakStarSeqSpace ι X)
    (hGF : G.toSeq = F.toSeq) : ‖G‖ = ‖F‖ := by
  have hF : F = weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl G :=
    WeakStarSeqSpace.ext hGF.symm
  rw [hF, (weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl).norm_map]

/-- Coincidence of $\lambda^w(X^*)$ and $\lambda^{w^*}(X^*)$ for a reflexive AK-BK
sequence space `(E, ι)` with monotone norm: a sequence `(f_n)` in `StrongDual 𝕜 X` lies in
`WeakSeqSpace ι (StrongDual 𝕜 X)` if and only if it lies in `WeakStarSeqSpace ι X`. -/
theorem weakSeqSpace_eq_weakStarSeqSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsAKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (f : ℕ → StrongDual 𝕜 X) :
    (∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), (fun n ↦ Φ (f n)) ∈ Set.range ι) ↔
      (∀ x : X, (fun n ↦ f n x) ∈ Set.range ι) := by
  refine ⟨fun h x ↦ ?_, fun h Φ ↦ ?_⟩
  · simpa only [NormedSpace.dual_def] using h (NormedSpace.inclusionInDoubleDual 𝕜 X x)
  · simpa only [weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply] using
      ((weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl).symm ⟨f, h⟩).mem_weakSeq Φ

end WeakSeqEqWeakStarSeq

end DualityIdentifications

end SequenceSpace
