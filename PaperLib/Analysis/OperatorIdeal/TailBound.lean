module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Hilbert–Schmidt Tail Bounds, Polynomial Decay Extraction, and Degree of Ill-Posedness

This module develops three reusable components connecting Hilbert–Schmidt orthonormal-basis
truncation tails, polynomial singular-value decay, and the asymptotic degree of ill-posedness:

1. **Hilbert–Schmidt orthonormal-basis tail inequality** (`ContinuousLinearMap.basisPrefixProj`,
   `ContinuousLinearMap.tsum_singularValue_sq_drop_le_hilbertSchmidtEnergy`,
   `ContinuousLinearMap.hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj`,
   `ContinuousLinearMap.tsum_singularValue_sq_drop_le_sq_hilbertSchmidtNorm`,
   `ContinuousLinearMap.sq_hilbertSchmidtNorm_comp_id_sub_basisPrefixProj`,
   `IsCompactOperator.tsum_singularValue_sq_drop_eq_sq_hilbertSchmidtNorm`): projecting onto the
   first $n$ vectors of a countable Hilbert basis $(b_k)_{k \in \mathbb{N}}$ yields an operator of
   rank at most $n$ whose complementary Hilbert–Schmidt energy equals
   $\sum_{k=0}^\infty \|T b_{n+k}\|^2$ and bounds the singular-value tail
   $\sum_{k=0}^\infty a_{n+k}(T)^2$, with equality when $(u_k)_{k \in \mathbb{N}}$ is chosen as
   an orthonormal sequence of right singular vectors of a compact Hilbert–Schmidt operator.
2. **Antitone tail-to-pointwise polynomial decay extraction**
   (`Real.sq_le_of_antitone_tsum_sq_le`, `Real.sq_le_of_antitone_tsum_sq_le_of_total`,
   `Real.sq_le_of_antitone_tsum_sq_le_oneBased`): dyadic block averaging turns an $O(n^{-2\omega})$
   squared-tail bound on a nonnegative antitone sequence into a pointwise
   $O((i + 1)^{-(1 + 2\omega)})$ squared-entry bound.
3. **Interval and degree of ill-posedness** (`ContinuousLinearMap.illPosednessExponentSeq`,
   `ContinuousLinearMap.lowerIllPosednessIndex`, `ContinuousLinearMap.upperIllPosednessIndex`,
   `ContinuousLinearMap.illPosednessInterval`, `ContinuousLinearMap.IsIllPosedOfDegree`,
   `ContinuousLinearMap.le_lowerIllPosednessIndex_of_eventually_le`,
   `ContinuousLinearMap.upperIllPosednessIndex_le_of_eventually_le`,
   `ContinuousLinearMap.isIllPosedOfDegree_of_asymp`,
   `ContinuousLinearMap.lowerIllPosednessIndex_le_comp`): asymptotic logarithmic decay indices
   of singular values, two-sided power-law degree extraction, monotonicity under composition with a
   nonzero bounded operator, and benchmark witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `ContinuousLinearMap.basisPrefixProj`, `ContinuousLinearMap.rank_comp_basisPrefixProj_le`,
  `ContinuousLinearMap.tsum_singularValue_sq_drop_le_hilbertSchmidtEnergy`,
  `ContinuousLinearMap.hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj`,
  `ContinuousLinearMap.tsum_singularValue_sq_drop_le_sq_hilbertSchmidtNorm`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_comp_id_sub_basisPrefixProj`,
  `ContinuousLinearMap.summable_singularValue_sq_drop`,
  `ContinuousLinearMap.summable_norm_apply_drop`,
  `IsCompactOperator.tsum_singularValue_sq_drop_eq_sq_hilbertSchmidtNorm`.
- `Real.sq_le_of_antitone_tsum_sq_le`, `Real.sq_le_of_antitone_tsum_sq_le_of_total`,
  `Real.sq_le_of_antitone_tsum_sq_le_oneBased`.
- `ContinuousLinearMap.illPosednessExponentSeq`,
  `ContinuousLinearMap.lowerIllPosednessIndex`, `ContinuousLinearMap.upperIllPosednessIndex`,
  `ContinuousLinearMap.illPosednessInterval`, `ContinuousLinearMap.IsIllPosedOfDegree`,
  `ContinuousLinearMap.lowerIllPosednessIndex_nonneg`,
  `ContinuousLinearMap.lowerIllPosednessIndex_le_upperIllPosednessIndex`,
  `ContinuousLinearMap.illPosednessInterval_subset_Icc_zero_top`,
  `ContinuousLinearMap.le_lowerIllPosednessIndex_of_eventually_le`,
  `ContinuousLinearMap.upperIllPosednessIndex_le_of_eventually_le`,
  `ContinuousLinearMap.isIllPosedOfDegree_of_asymp`,
  `ContinuousLinearMap.lowerIllPosednessIndex_le_comp`.
-/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Hilbert–Schmidt orthonormal-basis tail inequality -/

section BasisPrefixProj

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem starProjection_congr {K₁ K₂ : Submodule 𝕜 E}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  ext x
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h ▸ Submodule.starProjection_apply_mem K₁ x)
    fun y hy ↦ Submodule.starProjection_inner_eq_zero x y (h.symm ▸ hy)

/-- Orthogonal projection onto the linear span of the first `n` vectors `b 0, ..., b (n - 1)`
of a countable Hilbert basis `b : HilbertBasis ℕ 𝕜 E`. -/
noncomputable def basisPrefixProj (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) : E →L[𝕜] E :=
  let _ := Classical.decEq E
  Submodule.starProjection (Submodule.span 𝕜 ((Finset.range n).image b : Set E))

omit [CompleteSpace E] in
/-- Definitional characterization of `ContinuousLinearMap.basisPrefixProj`. -/
theorem basisPrefixProj_def (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    basisPrefixProj b n =
      let _ := Classical.decEq E
      Submodule.starProjection (Submodule.span 𝕜 ((Finset.range n).image b : Set E)) := by
  rw [basisPrefixProj]

omit [CompleteSpace E] in
/-- Characterization of `ContinuousLinearMap.basisPrefixProj` using any `DecidableEq E`
instance. -/
theorem basisPrefixProj_eq_starProjection_image [DecidableEq E]
    (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    basisPrefixProj b n =
      Submodule.starProjection (Submodule.span 𝕜 ((Finset.range n).image b : Set E)) := by
  rw [basisPrefixProj_def]
  exact starProjection_congr (by simp [Finset.coe_image])

omit [CompleteSpace E] in
/-- `basisPrefixProj b n` fixes `b k` whenever `k < n`. -/
@[simp]
theorem basisPrefixProj_apply_lt (b : HilbertBasis ℕ 𝕜 E) {n k : ℕ} (hk : k < n) :
    basisPrefixProj b n (b k) = b k := by
  classical
  rw [basisPrefixProj_eq_starProjection_image, Submodule.starProjection_eq_self_iff]
  exact Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_range.mpr hk)))

omit [CompleteSpace E] in
/-- `basisPrefixProj b n` annihilates `b k` whenever `n ≤ k`. -/
@[simp]
theorem basisPrefixProj_apply_le (b : HilbertBasis ℕ 𝕜 E) {n k : ℕ} (hk : n ≤ k) :
    basisPrefixProj b n (b k) = 0 := by
  classical
  rw [basisPrefixProj_eq_starProjection_image, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal]
  have hle : Submodule.span 𝕜 ((Finset.range n).image b : Set E) ≤
      LinearMap.ker ((innerSL 𝕜 (b k)) : E →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    exact b.orthonormal.inner_eq_zero (by have := Finset.mem_range.mp hj; omega)
  intro z hz
  exact inner_eq_zero_symm.mpr (hle hz)

omit [CompleteSpace E] in
/-- Action of `id - basisPrefixProj b n` on the basis vector `b k`. -/
theorem id_sub_basisPrefixProj_apply (b : HilbertBasis ℕ 𝕜 E) (n k : ℕ) :
    (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n) (b k) =
      if k < n then 0 else b k := by
  rw [sub_apply, id_apply]
  split_ifs with hk
  · rw [basisPrefixProj_apply_lt b hk, sub_self]
  · rw [basisPrefixProj_apply_le b (not_lt.mp hk), sub_zero]

omit [CompleteSpace E] in
/-- `id - basisPrefixProj b n` annihilates `b k` for `k < n`. -/
theorem id_sub_basisPrefixProj_apply_lt (b : HilbertBasis ℕ 𝕜 E) {n k : ℕ} (hk : k < n) :
    (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n) (b k) = 0 := by
  rw [id_sub_basisPrefixProj_apply]
  split_ifs
  rfl

omit [CompleteSpace E] in
/-- `id - basisPrefixProj b n` fixes `b k` for `n ≤ k`. -/
theorem id_sub_basisPrefixProj_apply_le (b : HilbertBasis ℕ 𝕜 E) {n k : ℕ} (hk : n ≤ k) :
    (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n) (b k) = b k := by
  rw [id_sub_basisPrefixProj_apply]
  split_ifs with h
  · omega
  · rfl

end BasisPrefixProj

private theorem tsum_ite_lt_eq_tsum_nat_add (n : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, if i < n then (0 : ℝ≥0∞) else g i) = ∑' k : ℕ, g (n + k) := by
  let f : ℕ → ℝ≥0∞ := fun i ↦ if i < n then 0 else g i
  have hsum : HasSum (fun k : ℕ ↦ f (k + n)) (∑' k : ℕ, g (n + k)) := by
    refine CompleteLattice.summable.hasSum.congr_fun fun k ↦ ?_
    simp only [f, add_comm k n]
    split_ifs with h
    · omega
    · rfl
  have hfull := hsum.sum_range_add
  have hhead : ∑ i ∈ Finset.range n, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [f]
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mp hi) h
  rw [hhead, zero_add] at hfull
  exact hfull.tsum_eq

section HilbertSchmidtTail

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Composing `T` on the right with `basisPrefixProj b n` has rank at most `n`. -/
theorem rank_comp_basisPrefixProj_le (T : E →L[𝕜] F) (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    Module.rank 𝕜 (LinearMap.range ((T.comp (basisPrefixProj b n) : E →L[𝕜] F) : E →ₗ[𝕜] F)) ≤
      n := by
  classical
  rw [← LinearMap.rank, basisPrefixProj_eq_starProjection_image]
  refine T.rank_comp_starProjection_le ?_
  exact (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans (by simp))

omit [CompleteSpace E] [CompleteSpace F] in
/-- Extended-nonnegative singular-value tail inequality: the tail sum $\sum_{k=0}^\infty
a_{n+k}(T)^2$ is bounded above by the Hilbert–Schmidt energy of $T \circ (\mathrm{id}_E - P_n)$. -/
theorem tsum_singularValue_sq_drop_le_hilbertSchmidtEnergy (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    ∑' k : ℕ, (T.singularValue (n + k) : ℝ≥0∞) ^ 2 ≤
      (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtEnergy b := by
  have hle (k : ℕ) : T.singularValue (n + k) ≤
      (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).singularValue k := by
    have hadd := singularValue_add_index_le
      (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n))
      (T.comp (basisPrefixProj b n)) k n
    have hsum_op : T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n) +
        T.comp (basisPrefixProj b n) = T := by
      ext x
      simp
    rw [hsum_op, add_comm k n,
      singularValue_eq_zero_of_rank_le (T.rank_comp_basisPrefixProj_le b n), add_zero] at hadd
    exact hadd
  calc ∑' k : ℕ, (T.singularValue (n + k) : ℝ≥0∞) ^ 2
      ≤ ∑' k : ℕ, ((T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).singularValue k :
          ℝ≥0∞) ^ 2 :=
        tsum_le_tsum fun k ↦ pow_le_pow_left₀ zero_le (ENNReal.coe_le_coe.mpr (hle k)) 2
    _ = (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtEnergy b :=
        tsum_singularValue_sq_eq_hilbertSchmidtEnergy _ b

omit [CompleteSpace E] [CompleteSpace F] in
/-- Exact Hilbert–Schmidt energy of $T \circ (\mathrm{id}_E - P_n)$ in the basis `b`:
$\sum_{k=0}^\infty \|T b_{n+k}\|_e^2$. -/
theorem hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtEnergy b =
      ∑' k : ℕ, ‖T (b (n + k))‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_def]
  have hterm (i : ℕ) :
      ‖(T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)) (b i)‖ₑ ^ 2 =
        if i < n then 0 else ‖T (b i)‖ₑ ^ 2 := by
    rw [comp_apply, id_sub_basisPrefixProj_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  exact tsum_ite_lt_eq_tsum_nat_add n (fun i ↦ ‖T (b i)‖ₑ ^ 2)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj_le (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (n : ℕ) :
    (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtEnergy b ≤
      T.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj, hilbertSchmidtEnergy_def]
  exact tsum_comp_le_tsum_of_injective (add_right_injective n)
    (fun i : ℕ ↦ ‖T (b i)‖ₑ ^ 2)

omit [CompleteSpace E] [CompleteSpace F] in
/-- For an operator of finite Hilbert–Schmidt energy, the shifted squared approximation numbers
$k \mapsto a_{n+k}(T)^2$ are summable. -/
theorem summable_singularValue_sq_drop (T : E →L[𝕜] F) {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    (hT : T.hilbertSchmidtEnergy b ≠ ⊤) (n : ℕ) :
    Summable fun k : ℕ ↦ (T.singularValue (n + k) : ℝ) ^ 2 := by
  have hsum : Summable fun k : ℕ ↦ (T.singularValue k : ℝ) ^ 2 :=
    (T.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp hT
  exact hsum.comp_injective (add_right_injective n)

omit [CompleteSpace E] [CompleteSpace F] in
/-- For an operator of finite Hilbert–Schmidt energy in `b : HilbertBasis ℕ 𝕜 E`, the shifted
squared column norms $k \mapsto \|T (b (n + k))\|^2$ are summable. -/
theorem summable_norm_apply_drop (T : E →L[𝕜] F) (b : HilbertBasis ℕ 𝕜 E)
    (hT : T.hilbertSchmidtEnergy b ≠ ⊤) (n : ℕ) :
    Summable fun k : ℕ ↦ ‖T (b (n + k))‖ ^ 2 := by
  have hne : (∑' k : ℕ, ‖T (b (n + k))‖ₑ ^ 2) ≠ ⊤ := by
    rw [← T.hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj b n]
    exact ne_top_of_le_ne_top hT (T.hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj_le b n)
  have hnn : Summable fun k : ℕ ↦ ‖T (b (n + k))‖₊ ^ 2 := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa [eNorm_eq_nnNorm] using hne
  simpa [NNReal.coe_pow] using NNReal.summable_coe.mpr hnn

omit [CompleteSpace F] in
/-- Real-valued squared Hilbert–Schmidt norm of $T \circ (\mathrm{id}_E - P_n)$:
$\|T \circ (\mathrm{id}_E - P_n)\|_{\mathrm{HS}}^2 = \sum_{k=0}^\infty \|T b_{n+k}\|^2$. -/
theorem sq_hilbertSchmidtNorm_comp_id_sub_basisPrefixProj (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (_hT : T.hilbertSchmidtEnergy b ≠ ⊤) (n : ℕ) :
    (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtNorm ^ 2 =
      ∑' k : ℕ, ‖T (b (n + k))‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm _ b, hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_lt_top.ne]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

omit [CompleteSpace F] in
/-- Real-valued Hilbert–Schmidt orthonormal-basis tail inequality: when `T` has finite
Hilbert–Schmidt energy in `b`, $\sum_{k=0}^\infty a_{n+k}(T)^2 \le
\|T \circ (\mathrm{id}_E - P_n)\|_{\mathrm{HS}}^2$. -/
theorem tsum_singularValue_sq_drop_le_sq_hilbertSchmidtNorm (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) (n : ℕ) :
    ∑' k : ℕ, (T.singularValue (n + k) : ℝ) ^ 2 ≤
      (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtNorm ^ 2 := by
  rw [sq_hilbertSchmidtNorm _ b]
  have hne :
      (T.comp (ContinuousLinearMap.id 𝕜 E - basisPrefixProj b n)).hilbertSchmidtEnergy b ≠ ⊤ :=
    ne_top_of_le_ne_top hT (T.hilbertSchmidtEnergy_comp_id_sub_basisPrefixProj_le b n)
  have hle := ENNReal.toReal_mono hne (T.tsum_singularValue_sq_drop_le_hilbertSchmidtEnergy b n)
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top ENNReal.coe_ne_top] at hle
  refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hle
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]

omit [CompleteSpace F] in
/-- Combined orthonormal-basis singular-value tail bound:
$\sum_{k=0}^\infty a_{n+k}(T)^2 \le \sum_{k=0}^\infty \|T b_{n+k}\|^2$. -/
theorem tsum_singularValue_sq_drop_le_tsum_norm_apply (T : E →L[𝕜] F)
    (b : HilbertBasis ℕ 𝕜 E) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) (n : ℕ) :
    ∑' k : ℕ, (T.singularValue (n + k) : ℝ) ^ 2 ≤ ∑' k : ℕ, ‖T (b (n + k))‖ ^ 2 :=
  (T.tsum_singularValue_sq_drop_le_sq_hilbertSchmidtNorm b hT n).trans_eq
    (T.sq_hilbertSchmidtNorm_comp_id_sub_basisPrefixProj b hT n)

end HilbertSchmidtTail

section CompactSingularVectorEquality

private noncomputable def greedyRearrangePrefix {ι : Type*} [DecidableEq ι]
    (σ : ι → ℝ) (hσ_pos : ∀ i, 0 < σ i)
    (hσ_lim : Tendsto σ cofinite (𝓝 0)) (bound : ℕ → Prop)
    (hbound : ∀ ⦃a b⦄, a ≤ b → bound b → bound a)
    (hstep : ∀ m, bound m → ∀ s : Finset ι, s.card ≤ m → ∃ i, i ∉ s) :
    ∀ m : ℕ, (m = 0 ∨ bound (m - 1)) → {f : Fin m ↪ ι //
      (∀ j : Fin m, σ (f j) = TauCeti.decreasingRearrangement σ j) ∧
      (∀ i ∉ Finset.univ.image f, ∀ j : Fin m, σ i ≤ σ (f j))}
  | 0, _ =>
    ⟨⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a⟩, fun a ↦ Fin.elim0 a, fun _ _ a ↦ Fin.elim0 a⟩
  | m + 1, hm_bd => by
    have hm : bound m := by
      rcases hm_bd with h | h
      · omega
      · simpa using h
    have hprev_bd : m = 0 ∨ bound (m - 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact Or.inl rfl
      · exact Or.inr (hbound (Nat.sub_le m 1) hm)
    let prev := greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep m hprev_bd
    let f := prev.1
    let hf_eq := prev.2.1
    let hf_le := prev.2.2
    let s : Finset ι := Finset.univ.image f
    have hs_card : s.card = m := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    let i₂ := (hstep m hm s hs_card.le).choose
    have hi₂s : i₂ ∉ s := (hstep m hm s hs_card.le).choose_spec
    have hfin : {j : ι | σ i₂ ≤ σ j}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using
        hσ_lim.eventually_lt_const (hσ_pos i₂)
    let u : Finset ι := hfin.toFinset \ s
    have hu : u.Nonempty :=
      ⟨i₂, Finset.mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr (le_rfl : σ i₂ ≤ σ i₂), hi₂s⟩⟩
    let i₁ := (Finset.exists_max_image u σ hu).choose
    have hi₁u : i₁ ∈ u := (Finset.exists_max_image u σ hu).choose_spec.1
    have hi₁_max : ∀ i ∈ u, σ i ≤ σ i₁ := (Finset.exists_max_image u σ hu).choose_spec.2
    have hi₁s : i₁ ∉ s := (Finset.mem_sdiff.mp hi₁u).2
    have hi₁_ge : ∀ i ∉ s, σ i ≤ σ i₁ := fun i his ↦ by
      by_cases hi : σ i₂ ≤ σ i
      · exact hi₁_max i (Finset.mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr hi, his⟩)
      · exact (not_le.mp hi).le.trans
          (hi₁_max i₂ (Finset.mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr (le_rfl : σ i₂ ≤ σ i₂), hi₂s⟩))
    have hr₁ : σ i₁ = TauCeti.decreasingRearrangement σ m := by
      refine le_antisymm ?_
        (TauCeti.decreasingRearrangement_le_of_card_le (hσ_pos i₁).le (by omega : s.card ≤ m)
          hi₁_ge)
      refine TauCeti.le_decreasingRearrangement hσ_lim.bddAbove_range_of_cofinite
        (s := insert i₁ s) (by rw [Finset.card_insert_of_notMem hi₁s, hs_card]) fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_rfl
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp his
        exact hf_le i₁ hi₁s j
    let f' : Fin (m + 1) ↪ ι :=
      ⟨Fin.snoc f i₁, fun a b hab ↦ by
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => rfl
          | cast j =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (hab.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hi₁s
        | cast i =>
          induction b using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (hab ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi₁s
          | cast j =>
            simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (f.injective hab)⟩
    refine ⟨f', fun j ↦ ?_, fun i hi j ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        change σ (Fin.snoc (α := fun _ ↦ ι) f i₁ (Fin.last m)) =
          TauCeti.decreasingRearrangement σ m
        rw [Fin.snoc_last, hr₁]
      | cast j₀ =>
        change σ (Fin.snoc (α := fun _ ↦ ι) f i₁ j₀.castSucc) =
          TauCeti.decreasingRearrangement σ j₀.1
        rw [Fin.snoc_castSucc, hf_eq j₀]
    · have his : i ∉ s := fun h ↦ hi <| by
        obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨j₀.castSucc, Finset.mem_univ _, by
          change Fin.snoc (α := fun _ ↦ ι) f i₁ j₀.castSucc = i
          rw [Fin.snoc_castSucc, hj₀]⟩
      induction j using Fin.lastCases with
      | last =>
        change σ i ≤ σ (Fin.snoc (α := fun _ ↦ ι) f i₁ (Fin.last m))
        rw [Fin.snoc_last]
        exact hi₁_ge i his
      | cast j₀ =>
        change σ i ≤ σ (Fin.snoc (α := fun _ ↦ ι) f i₁ j₀.castSucc)
        rw [Fin.snoc_castSucc]
        exact hf_le i his j₀

private theorem greedyRearrangePrefix_cast {ι : Type*} [DecidableEq ι]
    (σ : ι → ℝ) (hσ_pos : ∀ i, 0 < σ i)
    (hσ_lim : Tendsto σ cofinite (𝓝 0)) (bound : ℕ → Prop)
    (hbound : ∀ ⦃a b⦄, a ≤ b → bound b → bound a)
    (hstep : ∀ m, bound m → ∀ s : Finset ι, s.card ≤ m → ∃ i, i ∉ s)
    {a b : ℕ} (hab : a ≤ b) (hb : bound b) :
    (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (b + 1) (Or.inr hb)).1
        ⟨a, Nat.lt_succ_of_le hab⟩ =
      (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (a + 1)
        (Or.inr (hbound hab hb))).1 (Fin.last a) := by
  induction hab with
  | refl => rfl
  | @step m hm ih =>
    have hm_bd : bound m := hbound (Nat.le_succ m) hb
    have hcast : (⟨a, Nat.lt_succ_of_le (Nat.le_succ_of_le hm)⟩ : Fin (m + 2)) =
        (⟨a, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast]
    change Fin.snoc (α := fun _ ↦ ι)
      (⇑(greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (m + 1) (Or.inr hm_bd)).1) _
      (⟨a, Nat.lt_succ_of_le hm⟩ : Fin (m + 1)).castSucc = _
    rw [Fin.snoc_castSucc]
    exact ih hm_bd

private theorem exists_bijection_decreasingRearrangement_of_infinite {ι : Type*} [Infinite ι]
    (σ : ι → ℝ) (hσ_pos : ∀ i, 0 < σ i) (hσ_lim : Tendsto σ cofinite (𝓝 0)) :
    ∃ φ : ℕ ≃ ι, ∀ m : ℕ, σ (φ m) = TauCeti.decreasingRearrangement σ m := by
  classical
  let bound : ℕ → Prop := fun _ ↦ True
  have hbound : ∀ ⦃a b⦄, a ≤ b → bound b → bound a := fun _ _ _ _ ↦ trivial
  have hstep : ∀ m, bound m → ∀ s : Finset ι, s.card ≤ m → ∃ i, i ∉ s := fun _ _ s _ ↦
    (Set.Finite.infinite_compl s.finite_toSet).nonempty
  let seq : ℕ → ι := fun m ↦
    (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (m + 1) (Or.inr trivial)).1
      (Fin.last m)
  have hseq_eq (m : ℕ) : σ (seq m) = TauCeti.decreasingRearrangement σ m :=
    (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (m + 1) (Or.inr trivial)).2.1
      (Fin.last m)
  have hinj : Function.Injective seq := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge hle)).symm
    have hcast := greedyRearrangePrefix_cast σ hσ_pos hσ_lim bound hbound hstep hle trivial
    have hinj_b := (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (b + 1)
      (Or.inr trivial)).1.injective
    have hfin : (⟨a, Nat.lt_succ_of_le hle⟩ : Fin (b + 1)) = Fin.last b :=
      hinj_b (hcast.trans hab)
    exact Fin.val_eq_of_eq hfin
  have hsurj : Function.Surjective seq := by
    intro j
    by_contra hj_not
    have hfin : {i : ι | σ j ≤ σ i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using
        hσ_lim.eventually_lt_const (hσ_pos j)
    let M : ℕ := hfin.toFinset.card + 1
    let fM :=
      (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep M (Or.inr trivial)).1
    have hfM_eq (k : Fin M) : fM k = seq k.1 := by
      have hk_le : k.1 ≤ hfin.toFinset.card := Nat.le_of_lt_succ k.2
      have hcast := greedyRearrangePrefix_cast σ hσ_pos hσ_lim bound hbound hstep hk_le trivial
      have hfin_eq : (⟨k.1, Nat.lt_succ_of_le hk_le⟩ : Fin M) = k := Fin.eta k _
      rw [hfin_eq] at hcast
      exact hcast
    have hsub : Finset.univ.image fM ⊆ hfin.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hfM_eq k, hfin.mem_toFinset]
      have hnot_mem : j ∉ Finset.univ.image
          (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (k.1 + 1)
            (Or.inr trivial)).1 := by
        intro hmem
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        have hr_le : r.1 ≤ k.1 := Nat.le_of_lt_succ r.2
        have hcast := greedyRearrangePrefix_cast σ hσ_pos hσ_lim bound hbound hstep hr_le trivial
        have hfin_eq : (⟨r.1, Nat.lt_succ_of_le hr_le⟩ : Fin (k.1 + 1)) = r := Fin.eta r _
        rw [hfin_eq] at hcast
        exact hj_not ⟨r.1, hcast.symm.trans hr⟩
      exact (greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (k.1 + 1)
        (Or.inr trivial)).2.2 j hnot_mem (Fin.last k.1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fM.injective, Finset.card_fin] at hcard
    omega
  exact ⟨Equiv.ofBijective seq ⟨hinj, hsurj⟩, hseq_eq⟩

private theorem exists_finite_bijection_decreasingRearrangement {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (hσ_pos : ∀ i, 0 < σ i) (hσ_lim : Tendsto σ cofinite (𝓝 0)) :
    ∃ φ : Fin (Fintype.card ι) ≃ ι,
      ∀ j : Fin (Fintype.card ι), σ (φ j) = TauCeti.decreasingRearrangement σ j := by
  classical
  let bound : ℕ → Prop := fun m ↦ m < Fintype.card ι
  have hbound : ∀ ⦃a b⦄, a ≤ b → bound b → bound a := fun _ _ hab hb ↦ lt_of_le_of_lt hab hb
  have hstep : ∀ m, bound m → ∀ s : Finset ι, s.card ≤ m → ∃ i, i ∉ s := fun m hm s hs ↦ by
    by_contra! hall
    have hcard : Fintype.card ι ≤ s.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun i _ ↦ hall i
    omega
  have hbd : Fintype.card ι = 0 ∨ bound (Fintype.card ι - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (Nat.sub_lt hpos zero_lt_one)
  let res := greedyRearrangePrefix σ hσ_pos hσ_lim bound hbound hstep (Fintype.card ι) hbd
  exact ⟨Equiv.ofBijective res.1 ((Fintype.bijective_iff_injective_and_card res.1).mpr
    ⟨res.1.injective, by simp⟩), res.2.1⟩

private theorem not_finiteDimensional_of_hilbertBasis_nat
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b₀ : HilbertBasis ℕ 𝕜 E) : ¬ FiniteDimensional 𝕜 E := by
  intro hfd
  have hfin : Finite ℕ := b₀.orthonormal.linearIndependent.finite
  exact not_finite ℕ

private theorem not_finiteDimensional_orthogonal_of_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    ¬ FiniteDimensional 𝕜 Vᗮ := by
  intro hVorth
  have hsup : V ⊔ Vᗮ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = V.starProjection x + Vᗮ.starProjection x := by
      have hid := congrArg (fun f : E →L[𝕜] E ↦ f x)
        (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := V))
      simpa only [add_apply, ContinuousLinearMap.id_apply] using hid
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem Vᗮ x)
  have hfd_sup : FiniteDimensional 𝕜 (V ⊔ Vᗮ : Submodule 𝕜 E) :=
    Submodule.finiteDimensional_sup V Vᗮ
  rw [hsup] at hfd_sup
  exact hE (Submodule.topEquiv (R := 𝕜) (M := E)).finiteDimensional

private theorem exists_orthonormal_seq_of_not_finiteDimensional
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ w : ℕ → H, Orthonormal 𝕜 w := by
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis 𝕜 H
  have hκ_inf : Infinite κ := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have := Fintype.ofFinite κ
    exact hH (Module.Finite.of_basis c.toOrthonormalBasis.toBasis)
  exact ⟨c ∘ Infinite.natEmbedding κ, c.orthonormal.comp _ (Infinite.natEmbedding κ).injective⟩

/-- **Compact singular-vector tail equality**: for a compact operator `T : E →L[𝕜] F` with
finite Hilbert–Schmidt energy in `b₀ : HilbertBasis ℕ 𝕜 E`, there exists an orthonormal sequence
`u : ℕ → E` of right singular vectors whose finite-prefix orthogonal projections
`S_n := Submodule.starProjection (Submodule.span 𝕜 ((Finset.range n).image u : Set E))`
attain exact equality $\sum_{k=0}^\infty a_{n+k}(T)^2 =
\|T \circ (\mathrm{id}_E - S_n)\|_{\mathrm{HS}}^2$ for every $n \in \mathbb{N}$. -/
theorem _root_.IsCompactOperator.tsum_singularValue_sq_drop_eq_sq_hilbertSchmidtNorm
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) (b₀ : HilbertBasis ℕ 𝕜 E)
    (hHS : T.hilbertSchmidtEnergy b₀ ≠ ⊤) :
    ∃ u : ℕ → E, Orthonormal 𝕜 u ∧ ∀ n : ℕ,
      let _ := Classical.decEq E
      ∑' k : ℕ, (T.singularValue (n + k) : ℝ) ^ 2 =
        (T.comp (ContinuousLinearMap.id 𝕜 E -
          Submodule.starProjection
            (Submodule.span 𝕜 ((Finset.range n).image u : Set E)))).hilbertSchmidtNorm ^ 2 := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_lim, hsum, hsing⟩ :=
    hT.exists_orthonormal_hasSum_rankOne
  have hTe (i : ι) : T (e i) = (σ i : 𝕜) • f i := by
    have hmap := hsum.mapL (ContinuousLinearMap.apply 𝕜 F (e i))
    have hite : HasSum (fun j : ι ↦ if j = i then (σ i : 𝕜) • f i else 0)
        ((σ i : 𝕜) • f i) := hasSum_ite_eq i ((σ i : 𝕜) • f i)
    refine hmap.unique (hite.congr_fun fun j ↦ ?_)
    change ((σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) (e i) = _
    split_ifs with hji
    · subst hji
      simp [inner_self_eq_norm_sq_to_K, he.1 j]
    · simp [he.inner_eq_zero hji]
  have hnorm_Te (i : ι) : ‖T (e i)‖ = σ i := by
    rw [hTe i, norm_smul, hf.1 i, mul_one, RCLike.norm_ofReal, abs_of_pos (hσ_pos i)]
  have hT_orth (y : E) (hy : y ∈ (Submodule.span 𝕜 (Set.range e))ᗮ) : T y = 0 := by
    have hmap := hsum.mapL (ContinuousLinearMap.apply 𝕜 F y)
    refine hmap.unique (hasSum_zero.congr_fun fun j ↦ ?_)
    change ((σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) y = 0
    have hjy : ⟪e j, y⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy (e j) (Submodule.subset_span ⟨j, rfl⟩)
    simp [hjy]
  have h_exists_u : ∃ u : ℕ → E, Orthonormal 𝕜 u ∧
      (∀ m : ℕ, ‖T (u m)‖ = (T.singularValue m : ℝ)) ∧
      (∀ y ∈ (Submodule.span 𝕜 (Set.range u))ᗮ, T y = 0) := by
    by_cases hfin : Finite ι
    · have := Fintype.ofFinite ι
      let N := Fintype.card ι
      obtain ⟨φ, hφ⟩ := exists_finite_bijection_decreasingRearrangement σ hσ_pos hσ_lim
      let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
      have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
      have hVorth_nfd : ¬ FiniteDimensional 𝕜 Vᗮ :=
        not_finiteDimensional_orthogonal_of_finiteDimensional
          (not_finiteDimensional_of_hilbertBasis_nat b₀) V
      obtain ⟨w, hw⟩ := exists_orthonormal_seq_of_not_finiteDimensional hVorth_nfd
      let u : ℕ → E := fun m ↦ if hm : m < N then e (φ ⟨m, hm⟩) else (w (m - N) : E)
      have hu_orth : Orthonormal 𝕜 u := by
        refine ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
        · dsimp only [u]
          split_ifs
          · exact he.1 _
          · exact hw.1 _
        · dsimp only [u]
          split_ifs with h1 h2 h2
          · have hne : φ ⟨m₁, h1⟩ ≠ φ ⟨m₂, h2⟩ := fun h ↦
              hm (Fin.val_eq_of_eq (φ.injective h))
            exact he.inner_eq_zero hne
          · exact (Submodule.mem_orthogonal V _).mp (w (m₂ - N)).2 (e (φ ⟨m₁, h1⟩))
              (Submodule.subset_span ⟨_, rfl⟩)
          · rw [← inner_conj_symm]
            have h0 : ⟪e (φ ⟨m₂, h2⟩), (w (m₁ - N) : E)⟫_𝕜 = 0 :=
              (Submodule.mem_orthogonal V _).mp (w (m₁ - N)).2 (e (φ ⟨m₂, h2⟩))
                (Submodule.subset_span ⟨_, rfl⟩)
            rw [h0, map_zero]
          · exact hw.inner_eq_zero (by omega)
      have hu_norm (m : ℕ) : ‖T (u m)‖ = (T.singularValue m : ℝ) := by
        dsimp only [u]
        split_ifs with hm
        · rw [hnorm_Te, hφ ⟨m, hm⟩, hsing m]
        · rw [hT_orth _ (w (m - N)).2, norm_zero, hsing m]
          refine le_antisymm
            (TauCeti.decreasingRearrangement_nonneg m)
            (TauCeti.decreasingRearrangement_le_of_card_le (r := σ) le_rfl (s := Finset.univ)
              (by simpa [N] using not_lt.mp hm) (by simp))
      have hu_orth_ker (y : E) (hy : y ∈ (Submodule.span 𝕜 (Set.range u))ᗮ) : T y = 0 := by
        refine hT_orth y ?_
        rw [Submodule.mem_orthogonal]
        intro z hz
        refine (Submodule.mem_orthogonal _ _).mp hy z (Submodule.span_mono ?_ hz)
        rintro _ ⟨i, rfl⟩
        obtain ⟨⟨m, hm⟩, rfl⟩ := φ.surjective i
        refine ⟨m, ?_⟩
        dsimp only [u]
        split_ifs with h
        · rfl
        · dsimp only [N] at h
          omega
      exact ⟨u, hu_orth, hu_norm, hu_orth_ker⟩
    · have := not_finite_iff_infinite.mp hfin
      obtain ⟨φ, hφ⟩ := exists_bijection_decreasingRearrangement_of_infinite σ hσ_pos hσ_lim
      let u : ℕ → E := e ∘ φ
      have hu_orth : Orthonormal 𝕜 u := he.comp φ φ.injective
      have hu_norm (m : ℕ) : ‖T (u m)‖ = (T.singularValue m : ℝ) := by
        simp [u, hnorm_Te, hφ m, hsing m]
      have hu_orth_ker (y : E) (hy : y ∈ (Submodule.span 𝕜 (Set.range u))ᗮ) : T y = 0 := by
        refine hT_orth y ?_
        have hrange : Set.range u = Set.range e := φ.surjective.range_comp e
        rwa [← hrange]
      exact ⟨u, hu_orth, hu_norm, hu_orth_ker⟩
  obtain ⟨u, hu_orth, hu_norm, hu_ker⟩ := h_exists_u
  refine ⟨u, hu_orth, fun n ↦ ?_⟩
  dsimp only
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range u)
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis 𝕜 Uᗮ
  let v : ℕ ⊕ κ → E := Sum.elim u (fun j ↦ (c j : E))
  have hv_orth : Orthonormal 𝕜 v := by
    refine ⟨?_, ?_⟩
    · rintro (m | j)
      · exact hu_orth.1 m
      · exact c.orthonormal.1 j
    · rintro (m₁ | j₁) (m₂ | j₂) hij
      · exact hu_orth.inner_eq_zero (fun h ↦ hij (congrArg Sum.inl h))
      · exact (Submodule.mem_orthogonal U _).mp (c j₂).2 (u m₁) (Submodule.subset_span ⟨m₁, rfl⟩)
      · simp only [v, Sum.elim_inr, Sum.elim_inl]
        rw [← inner_conj_symm]
        have h0 : ⟪u m₂, (c j₁ : E)⟫_𝕜 = 0 :=
          (Submodule.mem_orthogonal U _).mp (c j₁).2 (u m₂) (Submodule.subset_span ⟨m₂, rfl⟩)
        rw [h0, map_zero]
      · exact c.orthonormal.inner_eq_zero (fun h ↦ hij (congrArg Sum.inr h))
  have hv_bot : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxU : x ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine (Submodule.mem_orthogonal _ _).mp hx z (Submodule.span_mono ?_ hz)
      rintro _ ⟨m, rfl⟩
      exact ⟨Sum.inl m, rfl⟩
    let x' : Uᗮ := ⟨x, hxU⟩
    have hx'_zero : x' = 0 := by
      have hsum_c := c.hasSum_repr x'
      have hcoord (j : κ) : c.repr x' j = 0 := by
        rw [c.repr_apply_apply]
        exact (Submodule.mem_orthogonal _ _).mp hx (c j : E)
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      have hzero : HasSum (fun j : κ ↦ c.repr x' j • c j) 0 :=
        hasSum_zero.congr_fun fun j ↦ by rw [hcoord j, zero_smul]
      exact hsum_c.unique hzero
    exact congrArg Subtype.val hx'_zero
  let b : HilbertBasis (ℕ ⊕ κ) 𝕜 E := HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot
  have hb_inl (m : ℕ) : b (Sum.inl m) = u m := by
    simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot, v]
  have hb_inr (j : κ) : b (Sum.inr j) = (c j : E) := by
    simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot, v]
  let Vn : Submodule 𝕜 E := Submodule.span 𝕜 ((Finset.range n).image u : Set E)
  let Sn : E →L[𝕜] E := Submodule.starProjection Vn
  have hSn_lt {m : ℕ} (hm : m < n) : (ContinuousLinearMap.id 𝕜 E - Sn) (u m) = 0 := by
    rw [sub_apply, id_apply]
    have hfix : Sn (u m) = u m := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u
        (Finset.mem_range.mpr hm))))
    rw [hfix, sub_self]
  have hSn_le {m : ℕ} (hm : n ≤ m) : (ContinuousLinearMap.id 𝕜 E - Sn) (u m) = u m := by
    rw [sub_apply, id_apply]
    have hzero : Sn (u m) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      have hle : Vn ≤ LinearMap.ker ((innerSL 𝕜 (u m)) : E →ₗ[𝕜] 𝕜) := by
        rw [Submodule.span_le]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        exact hu_orth.inner_eq_zero (by have := Finset.mem_range.mp hj; omega)
      intro z hz
      exact inner_eq_zero_symm.mpr (hle hz)
    rw [hzero, sub_zero]
  have hSn_inr (j : κ) : (ContinuousLinearMap.id 𝕜 E - Sn) (c j : E) = (c j : E) := by
    rw [sub_apply, id_apply]
    have hVn_le : Vn ≤ U := by
      rw [Submodule.span_le]
      intro y hy
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact Submodule.subset_span ⟨m, rfl⟩
    have hzero : Sn (c j : E) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff Vn).mpr (Submodule.orthogonal_le hVn_le (c j).2)
    rw [hzero, sub_zero]
  have hE_eq : (T.comp (ContinuousLinearMap.id 𝕜 E - Sn)).hilbertSchmidtEnergy b =
      ∑' k : ℕ, (T.singularValue (n + k) : ℝ≥0∞) ^ 2 := by
    rw [hilbertSchmidtEnergy_def,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    have hsum_inr : ∑' j : κ,
        ‖(T.comp (ContinuousLinearMap.id 𝕜 E - Sn)) (b (Sum.inr j))‖ₑ ^ 2 = 0 := by
      have hterm_zero (j : κ) :
          ‖(T.comp (ContinuousLinearMap.id 𝕜 E - Sn)) (b (Sum.inr j))‖ₑ ^ 2 = 0 := by
        rw [hb_inr, comp_apply, hSn_inr, hu_ker _ (c j).2, eNorm_zero, zero_pow two_ne_zero]
      simp_rw [hterm_zero, tsum_zero]
    rw [hsum_inr, add_zero]
    have hterm_inl (m : ℕ) :
        ‖(T.comp (ContinuousLinearMap.id 𝕜 E - Sn)) (b (Sum.inl m))‖ₑ ^ 2 =
          if m < n then 0 else (T.singularValue m : ℝ≥0∞) ^ 2 := by
      rw [hb_inl, comp_apply]
      split_ifs with hm
      · rw [hSn_lt hm, map_zero, eNorm_zero, zero_pow two_ne_zero]
      · rw [hSn_le (not_lt.mp hm), ← ofReal_norm, hu_norm m, ENNReal.ofReal_coe_nnreal]
    simp_rw [hterm_inl]
    exact tsum_ite_lt_eq_tsum_nat_add n (fun m ↦ (T.singularValue m : ℝ≥0∞) ^ 2)
  have hE_ne_top : (T.comp (ContinuousLinearMap.id 𝕜 E - Sn)).hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [hE_eq]
    have hle : ∑' k : ℕ, (T.singularValue (n + k) : ℝ≥0∞) ^ 2 ≤
        ∑' m : ℕ, (T.singularValue m : ℝ≥0∞) ^ 2 :=
      tsum_comp_le_tsum_of_injective (add_right_injective n)
        (fun m : ℕ ↦ (T.singularValue m : ℝ≥0∞) ^ 2)
    rw [tsum_singularValue_sq_eq_hilbertSchmidtEnergy T b₀] at hle
    exact ne_top_of_le_ne_top hHS hle
  have hSn_congr :
      (@Submodule.starProjection 𝕜 E _ _ _
        (Submodule.span 𝕜
          ((@Finset.image ℕ E (Classical.decEq E) u (Finset.range n)) : Set E)) _) = Sn :=
    starProjection_congr (by simp [Vn, Finset.coe_image])
  rw [hSn_congr, sq_hilbertSchmidtNorm _ b, hE_eq,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top ENNReal.coe_ne_top]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]

end CompactSingularVectorEquality

end ContinuousLinearMap

/-! ### 2. Antitone tail-to-pointwise polynomial decay extraction -/

namespace Real

/-- **Antitone tail-to-pointwise polynomial decay lemma**: if `s : ℕ → ℝ` is nonnegative and
antitone, `0 < ω`, and every tail sum $\sum_{k=0}^\infty s_{n+k}^2$ ($n \ge 1$) is bounded by
$K n^{-2\omega}$, then for every $i \in \mathbb{N}$,
$$s_i^2 \le \max\bigl(s_0^2,\ K \cdot 3^{1 + 2\omega}\bigr)\,(i + 1)^{-(1 + 2\omega)}.$$ -/
theorem sq_le_of_antitone_tsum_sq_le {s : ℕ → ℝ} (hs_anti : Antitone s)
    (hs_nonneg : ∀ i, 0 ≤ s i) {ω K : ℝ} (hω : 0 < ω)
    (htail : ∀ n ≥ 1,
      Summable (fun k ↦ s (n + k) ^ 2) ∧ ∑' k, s (n + k) ^ 2 ≤ K * (n : ℝ) ^ (-2 * ω))
    (i : ℕ) :
    s i ^ 2 ≤ max (s 0 ^ 2) (K * (3 : ℝ) ^ (1 + 2 * ω)) *
      ((i + 1 : ℕ) : ℝ) ^ (-(1 + 2 * ω)) := by
  have hK_nonneg : 0 ≤ K := by
    obtain ⟨hs1, hle1⟩ := htail 1 le_rfl
    have hsum_nonneg : 0 ≤ ∑' k, s (1 + k) ^ 2 := tsum_nonneg fun k ↦ sq_nonneg _
    simpa using hsum_nonneg.trans hle1
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one]
    exact le_max_left _ _
  · let n : ℕ := (i + 1) / 2
    have hn1 : 1 ≤ n := by omega
    have hni : n ≤ i := by omega
    have hn_low : i + 1 ≤ 3 * n := by omega
    have hn_rem : i + 1 ≤ 3 * (i - n + 1) := by omega
    obtain ⟨hs_sum, hs_le⟩ := htail n hn1
    let m : ℕ := i - n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hblock : (m : ℝ) * s i ^ 2 ≤ K * (n : ℝ) ^ (-2 * ω) := by
      have hterm : ∀ k ∈ Finset.range m, s i ^ 2 ≤ s (n + k) ^ 2 := fun k hk ↦ by
        have hkn : n + k ≤ i := by
          have := Finset.mem_range.mp hk
          omega
        exact pow_le_pow_left₀ (hs_nonneg i) (hs_anti hkn) 2
      calc (m : ℝ) * s i ^ 2
          = ∑ _k ∈ Finset.range m, s i ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range m, s (n + k) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑' k, s (n + k) ^ 2 := hs_sum.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _
        _ ≤ K * (n : ℝ) ^ (-2 * ω) := hs_le
    have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_rpow : (n : ℝ) ^ (-2 * ω) ≤
        (3 : ℝ) ^ (2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-2 * ω) := by
      have hdiv_le : ((i + 1 : ℕ) : ℝ) / 3 ≤ (n : ℝ) := by
        have : ((i + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hn_low
        linarith
      have hdiv_pos : 0 < ((i + 1 : ℕ) : ℝ) / 3 := by positivity
      calc (n : ℝ) ^ (-2 * ω)
          ≤ (((i + 1 : ℕ) : ℝ) / 3) ^ (-2 * ω) :=
            Real.rpow_le_rpow_of_nonpos hdiv_pos hdiv_le (by linarith)
        _ = (3 : ℝ) ^ (2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-2 * ω) := by
            have h3pow : ((3 : ℝ)⁻¹) ^ (-2 * ω) = (3 : ℝ) ^ (2 * ω) := by
              rw [← Real.rpow_neg_one (3 : ℝ),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (-1 : ℝ) (-2 * ω)]
              congr 1
              ring
            rw [div_eq_mul_inv, Real.mul_rpow hi1_pos.le (by positivity), h3pow, mul_comm]
    have hm_inv : (m : ℝ)⁻¹ ≤ 3 * ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
      have hm_le : ((i + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hn_rem
      rw [Real.rpow_neg_one]
      have h1 : (m : ℝ)⁻¹ ≤ 3 * ((i + 1 : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hm_pos]
        calc (1 : ℝ) = ((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ)⁻¹ :=
              (mul_inv_cancel₀ hi1_pos.ne').symm
          _ ≤ (3 * (m : ℝ)) * ((i + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = 3 * ((i + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) := by ring
      exact h1
    have hsi_sq : s i ^ 2 ≤
        K * (3 : ℝ) ^ (1 + 2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-(1 + 2 * ω)) := by
      calc s i ^ 2
          = (m : ℝ) * s i ^ 2 * (m : ℝ)⁻¹ := by
            rw [mul_comm ((m : ℝ) * s i ^ 2), ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        _ ≤ (K * (n : ℝ) ^ (-2 * ω)) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hblock (by positivity)
        _ ≤ (K * ((3 : ℝ) ^ (2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-2 * ω))) *
              (3 * ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow hK_nonneg) hm_inv
              (by positivity) (by positivity)
        _ = K * ((3 : ℝ) ^ (2 * ω) * (3 : ℝ) ^ (1 : ℝ)) *
              (((i + 1 : ℕ) : ℝ) ^ (-2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
        _ = K * (3 : ℝ) ^ (1 + 2 * ω) * ((i + 1 : ℕ) : ℝ) ^ (-(1 + 2 * ω)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add hi1_pos,
              add_comm (2 * ω) 1]
            congr 1
            congr 1
            ring
    exact hsi_sq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Variant of `Real.sq_le_of_antitone_tsum_sq_le` replacing $s_0^2$ by any upper bound $K_0$
on the total squared sum $\sum_{k=0}^\infty s_k^2$. -/
theorem sq_le_of_antitone_tsum_sq_le_of_total {s : ℕ → ℝ} (hs_anti : Antitone s)
    (hs_nonneg : ∀ i, 0 ≤ s i) {ω K K₀ : ℝ} (hω : 0 < ω)
    (htot : Summable (fun k ↦ s k ^ 2) ∧ ∑' k, s k ^ 2 ≤ K₀)
    (htail : ∀ n ≥ 1,
      Summable (fun k ↦ s (n + k) ^ 2) ∧ ∑' k, s (n + k) ^ 2 ≤ K * (n : ℝ) ^ (-2 * ω))
    (i : ℕ) :
    s i ^ 2 ≤ max K₀ (K * (3 : ℝ) ^ (1 + 2 * ω)) *
      ((i + 1 : ℕ) : ℝ) ^ (-(1 + 2 * ω)) := by
  have hs0 : s 0 ^ 2 ≤ K₀ :=
    (htot.1.le_tsum 0 fun _ _ ↦ sq_nonneg _).trans htot.2
  have hmax : max (s 0 ^ 2) (K * (3 : ℝ) ^ (1 + 2 * ω)) ≤
      max K₀ (K * (3 : ℝ) ^ (1 + 2 * ω)) :=
    max_le_max_right _ hs0
  exact (sq_le_of_antitone_tsum_sq_le hs_anti hs_nonneg hω htail i).trans
    (mul_le_mul_of_nonneg_right hmax (by positivity))

/-- One-based convenience form of `Real.sq_le_of_antitone_tsum_sq_le`: if $s_1 \ge s_2 \ge \dots
\ge 0$ satisfies $\sum_{k=0}^\infty s_{n+k}^2 \le K n^{-2\omega}$ for all $n \ge 1$, then
$s_i^2 \le K \cdot 3^{1 + 2\omega} \, i^{-(1 + 2\omega)}$ for every $i \ge 1$. -/
theorem sq_le_of_antitone_tsum_sq_le_oneBased {s : ℕ → ℝ}
    (hs_anti : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → s j ≤ s i)
    (hs_nonneg : ∀ i, 1 ≤ i → 0 ≤ s i) {ω K : ℝ} (hω : 0 < ω)
    (htail : ∀ n ≥ 1,
      Summable (fun k ↦ s (n + k) ^ 2) ∧ ∑' k, s (n + k) ^ 2 ≤ K * (n : ℝ) ^ (-2 * ω))
    {i : ℕ} (hi : 1 ≤ i) :
    s i ^ 2 ≤ K * (3 : ℝ) ^ (1 + 2 * ω) * (i : ℝ) ^ (-(1 + 2 * ω)) := by
  let s' : ℕ → ℝ := fun k ↦ s (k + 1)
  have hs'_anti : Antitone s' := fun a b hab ↦ hs_anti (by omega) (by omega)
  have hs'_nonneg : ∀ k, 0 ≤ s' k := fun k ↦ hs_nonneg (k + 1) (by omega)
  have hs'_tail : ∀ n ≥ 1,
      Summable (fun k ↦ s' (n + k) ^ 2) ∧ ∑' k, s' (n + k) ^ 2 ≤ K * (n : ℝ) ^ (-2 * ω) := by
    intro n hn
    obtain ⟨hsum, hle⟩ := htail (n + 1) (by omega)
    have hcong : (fun k ↦ s' (n + k) ^ 2) = fun k ↦ s ((n + 1) + k) ^ 2 := by
      ext k
      simp [s', add_assoc, add_comm 1 k]
    rw [hcong]
    refine ⟨hsum, hle.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ n)
        (by linarith)
    · obtain ⟨hs1, hle1⟩ := htail 1 le_rfl
      simpa using (tsum_nonneg fun k ↦ sq_nonneg (s (1 + k))).trans hle1
  have hbase := sq_le_of_antitone_tsum_sq_le hs'_anti hs'_nonneg hω hs'_tail (i - 1)
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  have hs'0 : s' 0 ^ 2 ≤ K * (3 : ℝ) ^ (1 + 2 * ω) := by
    obtain ⟨hs1, hle1⟩ := htail 1 le_rfl
    have h1 : s' 0 ^ 2 ≤ K := by
      have h0 := hs1.le_tsum 0 fun _ _ ↦ sq_nonneg _
      simpa [s'] using h0.trans hle1
    have hK0 : 0 ≤ K := (sq_nonneg (s' 0)).trans h1
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + 2 * ω) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    exact h1.trans (le_mul_of_one_le_right hK0 h3)
  rw [max_eq_right hs'0] at hbase
  simpa [s', hi_eq] using hbase

end Real

/-! ### 3. Interval and degree of ill-posedness, asymptotic bridges, and composition -/

namespace ContinuousLinearMap

section IllPosedness

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The logarithmic singular-value decay sequence
$$n \longmapsto \frac{-\log a_{n-1}(T)}{\log n} \in \overline{\mathbb{R}}$$
for $n \ge 2$ (returning $0$ for $n < 2$ and $\top$ when $a_{n-1}(T) = 0$). -/
noncomputable def illPosednessExponentSeq (T : E →L[𝕜] F) (n : ℕ) : EReal :=
  if n < 2 then 0
  else if (T.singularValue (n - 1) : ℝ) = 0 then ⊤
  else (((-Real.log (T.singularValue (n - 1)) / Real.log n : ℝ) : EReal))

/-- Definitional characterization of `ContinuousLinearMap.illPosednessExponentSeq`. -/
theorem illPosednessExponentSeq_def (T : E →L[𝕜] F) (n : ℕ) :
    T.illPosednessExponentSeq n =
      if n < 2 then 0
      else if (T.singularValue (n - 1) : ℝ) = 0 then ⊤
      else (((-Real.log (T.singularValue (n - 1)) / Real.log n : ℝ) : EReal)) := by
  rw [illPosednessExponentSeq]

/-- The lower ill-posedness index $\underline{\mu}(T) \coloneqq \liminf_{n \to \infty}
\frac{-\log a_{n-1}(T)}{\log n} \in \overline{\mathbb{R}}$. -/
noncomputable def lowerIllPosednessIndex (T : E →L[𝕜] F) : EReal :=
  Filter.liminf (illPosednessExponentSeq T) Filter.atTop

/-- Definitional characterization of `ContinuousLinearMap.lowerIllPosednessIndex`. -/
theorem lowerIllPosednessIndex_def (T : E →L[𝕜] F) :
    T.lowerIllPosednessIndex = Filter.liminf (illPosednessExponentSeq T) Filter.atTop := by
  rw [lowerIllPosednessIndex]

/-- The upper ill-posedness index $\overline{\mu}(T) \coloneqq \limsup_{n \to \infty}
\frac{-\log a_{n-1}(T)}{\log n} \in \overline{\mathbb{R}}$. -/
noncomputable def upperIllPosednessIndex (T : E →L[𝕜] F) : EReal :=
  Filter.limsup (illPosednessExponentSeq T) Filter.atTop

/-- Definitional characterization of `ContinuousLinearMap.upperIllPosednessIndex`. -/
theorem upperIllPosednessIndex_def (T : E →L[𝕜] F) :
    T.upperIllPosednessIndex = Filter.limsup (illPosednessExponentSeq T) Filter.atTop := by
  rw [upperIllPosednessIndex]

/-- The ill-posedness interval $[\underline{\mu}(T), \overline{\mu}(T)] \subseteq
\overline{\mathbb{R}}$. -/
noncomputable def illPosednessInterval (T : E →L[𝕜] F) : Set EReal :=
  Set.Icc T.lowerIllPosednessIndex T.upperIllPosednessIndex

/-- Definitional characterization of `ContinuousLinearMap.illPosednessInterval`. -/
theorem illPosednessInterval_def (T : E →L[𝕜] F) :
    T.illPosednessInterval = Set.Icc T.lowerIllPosednessIndex T.upperIllPosednessIndex := by
  rw [illPosednessInterval]

/-- A bounded linear operator `T` is *ill-posed of degree `μ`* (`μ > 0`) if its lower and upper
ill-posedness indices both equal `(μ : EReal)`. -/
def IsIllPosedOfDegree (T : E →L[𝕜] F) (μ : ℝ) : Prop :=
  0 < μ ∧ T.lowerIllPosednessIndex = (μ : EReal) ∧ T.upperIllPosednessIndex = (μ : EReal)

/-- Definitional characterization of `ContinuousLinearMap.IsIllPosedOfDegree`. -/
theorem isIllPosedOfDegree_def (T : E →L[𝕜] F) (μ : ℝ) :
    T.IsIllPosedOfDegree μ ↔
      0 < μ ∧ T.lowerIllPosednessIndex = (μ : EReal) ∧ T.upperIllPosednessIndex = (μ : EReal) :=
  Iff.rfl

/-- Equivalence characterizing `ContinuousLinearMap.IsIllPosedOfDegree`. -/
theorem isIllPosedOfDegree_iff (T : E →L[𝕜] F) (μ : ℝ) :
    T.IsIllPosedOfDegree μ ↔
      0 < μ ∧ T.lowerIllPosednessIndex = (μ : EReal) ∧ T.upperIllPosednessIndex = (μ : EReal) :=
  Iff.rfl

private theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_const_div_log_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.log n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_nat_atTop

private theorem tendsto_sub_div_log_nat_ereal (μ c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((μ - c / Real.log n : ℝ) : EReal)) atTop (𝓝 (μ : EReal)) := by
  refine EReal.tendsto_coe.mpr ?_
  simpa using tendsto_const_nhds.sub (tendsto_const_div_log_nat_zero c)

private theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n := by
  refine Real.log_pos ?_
  exact_mod_cast (by omega : 1 < n)

/-- Lower bound on `lowerIllPosednessIndex` from an asymptotic power-law upper bound on
singular values: if $C > 0$ and eventually $a_{n-1}(T) \le C n^{-\mu}$, then
$\mu \le \underline{\mu}(T)$. -/
theorem le_lowerIllPosednessIndex_of_eventually_le (T : E →L[𝕜] F) {C μ : ℝ}
    (hC : 0 < C)
    (hle : ∀ᶠ n : ℕ in Filter.atTop, (T.singularValue (n - 1) : ℝ) ≤ C * (n : ℝ) ^ (-μ)) :
    (μ : EReal) ≤ T.lowerIllPosednessIndex := by
  rw [lowerIllPosednessIndex_def, ← (tendsto_sub_div_log_nat_ereal μ (Real.log C)).liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [hle, eventually_ge_atTop 2] with n hn_le hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log n := log_nat_pos hn2
  rw [illPosednessExponentSeq_def]
  split_ifs with hlt hzero
  · omega
  · exact le_top
  · rw [EReal.coe_le_coe_iff]
    have hsv_pos : 0 < (T.singularValue (n - 1) : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hzero)
    have hlog_le : Real.log (T.singularValue (n - 1)) ≤ Real.log C + (-μ) * Real.log n := by
      calc Real.log (T.singularValue (n - 1))
          ≤ Real.log (C * (n : ℝ) ^ (-μ)) := Real.log_le_log hsv_pos hn_le
        _ = Real.log C + Real.log ((n : ℝ) ^ (-μ)) :=
            Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos (-μ)).ne'
        _ = Real.log C + (-μ) * Real.log n := by rw [Real.log_rpow hn_pos]
    rw [le_div_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith

/-- Upper bound on `upperIllPosednessIndex` from an asymptotic power-law lower bound on
singular values: if $c > 0$ and eventually $c n^{-\mu} \le a_{n-1}(T)$, then
$\overline{\mu}(T) \le \mu$. -/
theorem upperIllPosednessIndex_le_of_eventually_le (T : E →L[𝕜] F) {c μ : ℝ}
    (hc : 0 < c)
    (hle : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ (-μ) ≤ (T.singularValue (n - 1) : ℝ)) :
    T.upperIllPosednessIndex ≤ (μ : EReal) := by
  rw [upperIllPosednessIndex_def, ← (tendsto_sub_div_log_nat_ereal μ (Real.log c)).limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [hle, eventually_ge_atTop 2] with n hn_le hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log n := log_nat_pos hn2
  have hsv_pos : 0 < (T.singularValue (n - 1) : ℝ) :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hn_pos (-μ))) hn_le
  rw [illPosednessExponentSeq_def]
  split_ifs with hlt hzero
  · omega
  · exact absurd hzero hsv_pos.ne'
  · rw [EReal.coe_le_coe_iff]
    have hlog_le : Real.log c + (-μ) * Real.log n ≤ Real.log (T.singularValue (n - 1)) := by
      calc Real.log c + (-μ) * Real.log n
          = Real.log c + Real.log ((n : ℝ) ^ (-μ)) := by rw [Real.log_rpow hn_pos]
        _ = Real.log (c * (n : ℝ) ^ (-μ)) :=
            (Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn_pos (-μ)).ne').symm
        _ ≤ Real.log (T.singularValue (n - 1)) :=
            Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hn_pos (-μ))) hn_le
    rw [div_le_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith

/-- The lower ill-posedness index of every bounded linear operator is nonnegative. -/
theorem lowerIllPosednessIndex_nonneg (T : E →L[𝕜] F) :
    0 ≤ T.lowerIllPosednessIndex := by
  let C : ℝ := max ‖T‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (T.singularValue (n - 1) : ℝ) ≤ C * (n : ℝ) ^ (-(0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm (n - 1))).trans (le_max_left _ _)
  simpa using T.le_lowerIllPosednessIndex_of_eventually_le hC hle

/-- The lower ill-posedness index is always at most the upper ill-posedness index. -/
theorem lowerIllPosednessIndex_le_upperIllPosednessIndex (T : E →L[𝕜] F) :
    T.lowerIllPosednessIndex ≤ T.upperIllPosednessIndex :=
  Filter.liminf_le_limsup

/-- The ill-posedness interval of every bounded linear operator lies in `[0, ⊤]`. -/
theorem illPosednessInterval_subset_Icc_zero_top (T : E →L[𝕜] F) :
    T.illPosednessInterval ⊆ Set.Icc 0 ⊤ := by
  intro x hx
  rw [illPosednessInterval_def, Set.mem_Icc] at hx
  exact ⟨T.lowerIllPosednessIndex_nonneg.trans hx.1, le_top⟩

/-- Two-sided power-law asymptotics $c_1 n^{-\mu} \le a_{n-1}(T) \le c_2 n^{-\mu}$ ($n \ge 1$)
imply `T.IsIllPosedOfDegree μ`. -/
theorem isIllPosedOfDegree_of_asymp (T : E →L[𝕜] F) {μ c₁ c₂ : ℝ}
    (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hasymp : ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-μ) ≤ (T.singularValue (n - 1) : ℝ) ∧
        (T.singularValue (n - 1) : ℝ) ≤ c₂ * (n : ℝ) ^ (-μ)) :
    T.IsIllPosedOfDegree μ := by
  have hlo : (μ : EReal) ≤ T.lowerIllPosednessIndex :=
    T.le_lowerIllPosednessIndex_of_eventually_le hc₂
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hasymp n hn).2⟩)
  have hhi : T.upperIllPosednessIndex ≤ (μ : EReal) :=
    T.upperIllPosednessIndex_le_of_eventually_le hc₁
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hasymp n hn).1⟩)
  have hmid := T.lowerIllPosednessIndex_le_upperIllPosednessIndex
  exact ⟨hμ, le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- Both ill-posedness indices of the zero operator equal `⊤`. -/
@[simp]
theorem lowerIllPosednessIndex_zero :
    (0 : E →L[𝕜] F).lowerIllPosednessIndex = ⊤ := by
  have hle : (fun _ : ℕ ↦ (⊤ : EReal)) ≤ᶠ[Filter.atTop]
      (0 : E →L[𝕜] F).illPosednessExponentSeq := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    rw [illPosednessExponentSeq_def]
    split_ifs with hlt hzero
    · omega
    · exact le_rfl
    · simp at hzero
  rw [lowerIllPosednessIndex_def]
  exact le_antisymm le_top
    ((Filter.liminf_const (f := Filter.atTop) (⊤ : EReal)).symm.trans_le
      (Filter.liminf_le_liminf hle))

/-- The upper ill-posedness index of the zero operator equals `⊤`. -/
@[simp]
theorem upperIllPosednessIndex_zero :
    (0 : E →L[𝕜] F).upperIllPosednessIndex = ⊤ :=
  top_le_iff.mp (lowerIllPosednessIndex_zero.symm.trans_le
    (0 : E →L[𝕜] F).lowerIllPosednessIndex_le_upperIllPosednessIndex)

/-- The zero operator is not ill-posed of any real degree `μ`. -/
theorem not_isIllPosedOfDegree_zero (μ : ℝ) :
    ¬ (0 : E →L[𝕜] F).IsIllPosedOfDegree μ := by
  rintro ⟨_, hlo, _⟩
  rw [lowerIllPosednessIndex_zero] at hlo
  exact EReal.top_ne_coe μ hlo

/-- **Bounded-composition monotonicity**: postcomposing `K : E →L[𝕜] F` with a nonzero bounded
operator `N : F →L[𝕜] G` does not decrease either the lower or the upper ill-posedness index:
$\underline{\mu}(K) \le \underline{\mu}(N \circ K)$ and
$\overline{\mu}(K) \le \overline{\mu}(N \circ K)$. -/
theorem lowerIllPosednessIndex_le_comp {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (N : F →L[𝕜] G) (_hN : N ≠ 0) (K : E →L[𝕜] F) :
    K.lowerIllPosednessIndex ≤ (N.comp K).lowerIllPosednessIndex ∧
      K.upperIllPosednessIndex ≤ (N.comp K).upperIllPosednessIndex := by
  rcases eq_or_lt_of_le (norm_nonneg N) with hN0 | hNpos
  · have hNK_zero : ∀ m : ℕ, (N.comp K).singularValue m = 0 := fun m ↦ by
      rw [← NNReal.coe_eq_zero]
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      have hle : ((N.comp K).singularValue m : ℝ) ≤ ‖N‖ * (K.singularValue m : ℝ) := by
        exact_mod_cast N.singularValue_comp_le_left K m
      simpa [← hN0] using hle
    have hlow : (N.comp K).lowerIllPosednessIndex = ⊤ := by
      have hle : (fun _ : ℕ ↦ (⊤ : EReal)) ≤ᶠ[Filter.atTop]
          (N.comp K).illPosednessExponentSeq := by
        filter_upwards [eventually_ge_atTop 2] with n hn2
        rw [illPosednessExponentSeq_def]
        split_ifs with hlt hzero
        · omega
        · exact le_rfl
        · simp [hNK_zero (n - 1)] at hzero
      rw [lowerIllPosednessIndex_def]
      exact le_antisymm le_top
        ((Filter.liminf_const (f := Filter.atTop) (⊤ : EReal)).symm.trans_le
          (Filter.liminf_le_liminf hle))
    have hhigh : (N.comp K).upperIllPosednessIndex = ⊤ :=
      top_le_iff.mp (hlow.symm.trans_le (N.comp K).lowerIllPosednessIndex_le_upperIllPosednessIndex)
    exact ⟨hlow ▸ le_top, hhigh ▸ le_top⟩
  · have hpoint : ∀ᶠ n : ℕ in Filter.atTop,
        K.illPosednessExponentSeq n + ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal) ≤
          (N.comp K).illPosednessExponentSeq n := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < Real.log n := log_nat_pos hn2
      rw [illPosednessExponentSeq_def, illPosednessExponentSeq_def]
      split_ifs with hlt hK0 hNK0 hNK0'
      · omega
      · exact le_top
      · have hsv_le : ((N.comp K).singularValue (n - 1) : ℝ) ≤
            ‖N‖ * (K.singularValue (n - 1) : ℝ) := by
          exact_mod_cast N.singularValue_comp_le_left K (n - 1)
        rw [hK0, mul_zero] at hsv_le
        exact absurd (le_antisymm hsv_le (NNReal.coe_nonneg _)) hNK0
      · exact le_top
      · have hK_pos : 0 < (K.singularValue (n - 1) : ℝ) :=
          lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hK0)
        have hNK_pos : 0 < ((N.comp K).singularValue (n - 1) : ℝ) :=
          lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hNK0')
        have hsv_le : ((N.comp K).singularValue (n - 1) : ℝ) ≤
            ‖N‖ * (K.singularValue (n - 1) : ℝ) := by
          exact_mod_cast N.singularValue_comp_le_left K (n - 1)
        have hlog_le : Real.log ((N.comp K).singularValue (n - 1)) ≤
            Real.log ‖N‖ + Real.log (K.singularValue (n - 1)) := by
          calc Real.log ((N.comp K).singularValue (n - 1))
              ≤ Real.log (‖N‖ * (K.singularValue (n - 1) : ℝ)) :=
                Real.log_le_log hNK_pos hsv_le
            _ = Real.log ‖N‖ + Real.log (K.singularValue (n - 1)) :=
                Real.log_mul hNpos.ne' hK_pos.ne'
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, div_le_div_iff_of_pos_right hlog_pos]
        linarith
    have hlim_zero : Tendsto (fun n : ℕ ↦ ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) := by
      simpa using EReal.tendsto_coe.mpr (tendsto_const_div_log_nat_zero (-Real.log ‖N‖))
    have hliminf : K.lowerIllPosednessIndex ≤ (N.comp K).lowerIllPosednessIndex := by
      calc K.lowerIllPosednessIndex
          = K.lowerIllPosednessIndex + 0 := (add_zero _).symm
        _ = Filter.liminf K.illPosednessExponentSeq atTop +
              Filter.liminf (fun n : ℕ ↦ ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal)) atTop := by
            rw [lowerIllPosednessIndex_def, hlim_zero.liminf_eq]
        _ ≤ Filter.liminf (fun n : ℕ ↦
              K.illPosednessExponentSeq n + ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal)) atTop :=
            EReal.le_liminf_add
        _ ≤ (N.comp K).lowerIllPosednessIndex := Filter.liminf_le_liminf hpoint
    have hlimsup : K.upperIllPosednessIndex ≤ (N.comp K).upperIllPosednessIndex := by
      calc K.upperIllPosednessIndex
          = K.upperIllPosednessIndex + 0 := (add_zero _).symm
        _ = Filter.limsup K.illPosednessExponentSeq atTop +
              Filter.liminf (fun n : ℕ ↦ ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal)) atTop := by
            rw [upperIllPosednessIndex_def, hlim_zero.liminf_eq]
        _ ≤ Filter.limsup (fun n : ℕ ↦
              K.illPosednessExponentSeq n + ((-Real.log ‖N‖ / Real.log n : ℝ) : EReal)) atTop :=
            EReal.le_limsup_add
        _ ≤ (N.comp K).upperIllPosednessIndex := Filter.limsup_le_limsup hpoint
    exact ⟨hliminf, hlimsup⟩

/-- Upper-index projection of `ContinuousLinearMap.lowerIllPosednessIndex_le_comp`. -/
theorem upperIllPosednessIndex_le_comp {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (N : F →L[𝕜] G) (hN : N ≠ 0) (K : E →L[𝕜] F) :
    K.upperIllPosednessIndex ≤ (N.comp K).upperIllPosednessIndex :=
  (lowerIllPosednessIndex_le_comp N hN K).2

end IllPosedness

/-! ### 4. Concrete benchmark witnesses on `ℓ²(ℕ, ℝ)` -/

section BenchmarkWitness

private noncomputable def invSuccNNReal : ℕ → ℝ≥0 :=
  fun k ↦ ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity⟩

private theorem antitone_invSuccNNReal : Antitone invSuccNNReal := fun a b hab ↦ by
  change ((b + 1 : ℕ) : ℝ)⁻¹ ≤ ((a + 1 : ℕ) : ℝ)⁻¹
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)

/-- Benchmark diagonal operator on `lp (fun _ : ℕ ↦ ℝ) 2` with singular values
$a_{n-1}(T) = n^{-1}$ ($n \ge 1$). -/
noncomputable def harmonicDiagonalCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_invSuccNNReal)

/-- Exact singular values of `harmonicDiagonalCLM`: $a_k(T) = (k + 1)^{-1}$. -/
@[simp]
theorem singularValue_harmonicDiagonalCLM (k : ℕ) :
    (harmonicDiagonalCLM.singularValue k : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicDiagonalCLM, lp.singularValue_diagonalCLM_ofAntitone antitone_invSuccNNReal k]
  rfl

/-- `harmonicDiagonalCLM` is ill-posed of degree `1`
(`IsIllPosedOfDegree harmonicDiagonalCLM 1`). -/
theorem isIllPosedOfDegree_harmonicDiagonalCLM :
    harmonicDiagonalCLM.IsIllPosedOfDegree 1 := by
  refine harmonicDiagonalCLM.isIllPosedOfDegree_of_asymp zero_lt_one zero_lt_one zero_lt_one
    fun n hn ↦ ?_
  rw [one_mul, Real.rpow_neg_one, singularValue_harmonicDiagonalCLM, Nat.sub_add_cancel hn]
  exact ⟨le_rfl, le_rfl⟩

/-- Combined benchmark witness on `lp (fun _ : ℕ ↦ ℝ) 2`:
1. `T = harmonicDiagonalCLM` is nonzero and ill-posed of degree `1`
   (`lowerIllPosednessIndex = 1`, `upperIllPosednessIndex = 1`, `illPosednessInterval = {1}`), and
2. Composing on the left with `N = 0` collapses `N.comp T` to `0`, driving both ill-posedness
   indices to `⊤` and destroying finite degree (`¬ (N.comp T).IsIllPosedOfDegree 1`). -/
theorem exists_isIllPosedOfDegree_one_and_zero_comp_witness :
    ∃ T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      T ≠ 0 ∧ T.IsIllPosedOfDegree 1 ∧
      T.lowerIllPosednessIndex = 1 ∧ T.upperIllPosednessIndex = 1 ∧
      T.illPosednessInterval = {(1 : EReal)} ∧
      (let N : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := 0
       (N.comp T).lowerIllPosednessIndex = ⊤ ∧
       (N.comp T).upperIllPosednessIndex = ⊤ ∧
       ¬ (N.comp T).IsIllPosedOfDegree 1) := by
  refine ⟨harmonicDiagonalCLM, ?_, isIllPosedOfDegree_harmonicDiagonalCLM,
    isIllPosedOfDegree_harmonicDiagonalCLM.2.1, isIllPosedOfDegree_harmonicDiagonalCLM.2.2, ?_, ?_⟩
  · intro h0
    have hsv : (harmonicDiagonalCLM.singularValue 0 : ℝ) =
        ((0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).singularValue 0 : ℝ) := by
      rw [h0]
    rw [singularValue_harmonicDiagonalCLM, ContinuousLinearMap.singularValue_zero] at hsv
    norm_num at hsv
  · rw [illPosednessInterval_def, isIllPosedOfDegree_harmonicDiagonalCLM.2.1,
      isIllPosedOfDegree_harmonicDiagonalCLM.2.2, Set.Icc_self]
    rfl
  · dsimp only
    rw [zero_comp]
    exact ⟨lowerIllPosednessIndex_zero, upperIllPosednessIndex_zero, not_isIllPosedOfDegree_zero 1⟩

end BenchmarkWitness

end ContinuousLinearMap

end
