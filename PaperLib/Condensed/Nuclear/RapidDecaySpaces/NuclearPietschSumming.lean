/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.OperatorIdeal.DiagonalNuclear

/-!
# Rapidly Decreasing Sequence Spaces, Nuclear Diagonal Maps, and Absolutely $p$-Summing Operators

This module develops four interconnected foundational pillars for nuclear Fréchet sequence spaces
and Banach operator ideals over `[RCLike 𝕜]` under standard Lean axioms:

1. **Grothendieck–Schwartz rapidly decreasing sequences $s(\mathbb{N})$**: realized as the
   $\lambda_0$-Köthe sequence space `KotheSeqSpace 𝕜 rapidDecayWeight 0`, with Fréchet
   completeness and continuous linear isomorphism onto the $\ell^1$-Köthe space.
2. **Grothendieck–Pietsch summability and quantitative nuclear linking maps**: direct proof that
   $\sum_{n=0}^\infty (1 + n)^{-2} \le 2$ and nuclear gauge bound `≤ 2` for step-two local
   linking maps.
3. **Trace-class / nuclear diagonal operators and $\ell^\infty \to \ell^1$ factorization**:
   `IsNuclearDiagonalMap`, `diagInftyToOne : ℓ^∞(ι, 𝕜) →L[𝕜] ℓ^1(ι, 𝕜)`, contractive inclusions
   `lpInclusionOfLe`, universal factorization of `lp.diagonalCLM`, and Tong's equivalence for
   `1 ≤ p < ∞`.
4. **Absolutely $p$-summing operators and Hilbert–Schmidt comparison**: `IsAbsolutelyPSumming`,
   ideal closure, exponent monotonicity, exact `p = 2` Hilbert–Schmidt identity, and the
   finite-dimensional dimension-exponent comparison for `1 ≤ p ≤ 2`.

## Main definitions

* `PaperLib.Condensed.Nuclear.rapidDecayWeight`, `PaperLib.Condensed.Nuclear.RapidDecaySeq`,
  `PaperLib.Condensed.Nuclear.rapidDecaySeminorm`: the polynomial weight `(1 + n) ^ k`, the
  Grothendieck–Schwartz space $s(\mathbb{N}, \mathbb{K})$, and its generating seminorms.
* `PaperLib.Condensed.Nuclear.rapidDecaySeqEquivKoetheLpOne`: continuous linear isomorphism from
  `RapidDecaySeq 𝕜` onto `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix`.
* `PaperLib.Condensed.Nuclear.IsNuclearDiagonalMap`,
  `PaperLib.Condensed.Nuclear.diagInftyToOne`, `PaperLib.Condensed.Nuclear.lpInclusionOfLe`:
  nuclear diagonal weights, canonical `ℓ^∞ → ℓ^1` diagonal operator, and contractive `ℓ^p`
  inclusions.
* `PaperLib.Condensed.Nuclear.IsAbsolutelyPSumming`: absolutely `p`-summing bounded linear
  operators (`T ∈ TauCeti.absolutelySummingOperators 𝕜 p E F`).

## Main results

* `PaperLib.Condensed.Nuclear.mem_rapidDecaySeq_iff`,
  `PaperLib.Condensed.Nuclear.isNuclearSpace_rapidDecaySeq`: bounded-weight characterization and
  nuclear Fréchet property of `RapidDecaySeq 𝕜`.
* `PaperLib.Condensed.Nuclear.nuclearGauge_localLinking_rapidDecaySeminorm_le`,
  `PaperLib.Condensed.Nuclear.localLinking_rapidDecaySeminorm_mem_nuclearOperators`: step-two local
  linking maps on `RapidDecaySeq 𝕜` are nuclear with gauge at most `2`.
* `PaperLib.Condensed.Nuclear.lpDiagonal_factor_through_infty_one`,
  `PaperLib.Condensed.Nuclear.isNuclearDiagonalMap_iff_mem_nuclearOperators_lp`: universal
  factorization through `ℓ^∞ → ℓ^1` and characterization of nuclear diagonal operators on `ℓ^p`.
* `PaperLib.Condensed.Nuclear.summingENorm_two_eq_rpow_hilbertSchmidtEnergy`,
  `PaperLib.Condensed.Nuclear.summingENorm_le_finrank_mul_hilbertSchmidtNorm`: exact `p = 2`
  Hilbert–Schmidt identity and finite-dimensional `1 ≤ p ≤ 2` comparison.

## References

* P. Scholze, *Lectures on Condensed Mathematics* (2019), Appendix to Lecture 7.
* J. Diestel, H. Jarchow, and A. M. Tonge, *Absolutely Summing Operators* (1995), Cambridge
  University Press, DOI `10.1017/cbo9780511526138`, Chapter 3.
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces* (2002), Springer, DOI
  `10.1007/978-1-4471-3903-4`, Chapter 4.

## Tags

rapidly decreasing sequences, nuclear space, Grothendieck–Pietsch, nuclear diagonal operator,
absolutely summing operator, Hilbert–Schmidt norm
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace PaperLib.Condensed.Nuclear

/-! ### Section 1: Grothendieck–Schwartz rapidly decreasing sequences `s(ℕ)` -/

section RapidDecay

/-- The polynomial rapid-decay Köthe weight matrix `rapidDecayWeight n k = (1 + n) ^ k`. -/
@[expose]
def rapidDecayWeight (n k : ℕ) : ℝ :=
  ((1 : ℝ) + n) ^ k

/-- Definitional unfolding of `rapidDecayWeight`. -/
theorem rapidDecayWeight_def : rapidDecayWeight = fun n k : ℕ ↦ ((1 : ℝ) + n) ^ k :=
  (rfl)

/-- Evaluation formula for `rapidDecayWeight`. -/
@[simp]
theorem rapidDecayWeight_apply (n k : ℕ) : rapidDecayWeight n k = ((1 : ℝ) + n) ^ k :=
  (rfl)

/-- Every entry of `rapidDecayWeight` is strictly positive. -/
theorem rapidDecayWeight_pos (n k : ℕ) : 0 < rapidDecayWeight n k := by
  rw [rapidDecayWeight_apply]
  positivity

/-- Every entry of `rapidDecayWeight` is nonnegative. -/
theorem rapidDecayWeight_nonneg (n k : ℕ) : 0 ≤ rapidDecayWeight n k :=
  (rapidDecayWeight_pos n k).le

/-- The polynomial weight matrix `rapidDecayWeight` is a Köthe matrix on `ℕ`. -/
theorem isKotheMatrix_rapidDecayWeight : KotheSeqSpace.IsKotheMatrix rapidDecayWeight := by
  refine ⟨rapidDecayWeight_nonneg, fun n k m hkm ↦ ?_, fun n ↦ ⟨0, rapidDecayWeight_pos n 0⟩⟩
  rw [rapidDecayWeight_apply, rapidDecayWeight_apply]
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkm

/-- `ValidParams` instance enabling canonical Fréchet structure on `RapidDecaySeq 𝕜`. -/
instance instValidParamsRapidDecayZero : KotheSeqSpace.ValidParams rapidDecayWeight 0 :=
  KotheSeqSpace.validParams_of isKotheMatrix_rapidDecayWeight (Or.inl rfl)

/-- The Grothendieck–Schwartz space $s(\mathbb{N}, \mathbb{K})$ of rapidly decreasing scalar
sequences, realized as the $\lambda_0$-Köthe space for `rapidDecayWeight`. -/
abbrev RapidDecaySeq (𝕜 : Type*) [RCLike 𝕜] : Type _ :=
  KotheSeqSpace 𝕜 rapidDecayWeight 0

/-- The `k`-th generating seminorm on `RapidDecaySeq 𝕜`. -/
noncomputable def rapidDecaySeminorm (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    Seminorm 𝕜 (RapidDecaySeq 𝕜) :=
  KotheSeqSpace.seminorm 𝕜 rapidDecayWeight 0 k

/-- Definitional unfolding of `rapidDecaySeminorm`. -/
theorem rapidDecaySeminorm_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    rapidDecaySeminorm 𝕜 k = KotheSeqSpace.seminorm 𝕜 rapidDecayWeight 0 k :=
  (rfl)

/-- Supremum formula for the `k`-th rapid-decay seminorm. -/
theorem rapidDecaySeminorm_eq_iSup (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (x : RapidDecaySeq 𝕜) :
    rapidDecaySeminorm 𝕜 k x = ⨆ n : ℕ, ‖x n‖ * ((1 : ℝ) + n) ^ k := by
  rw [rapidDecaySeminorm_def, KotheSeqSpace.seminorm_eq_iSup]
  simp_rw [rapidDecayWeight_apply]

/-- The generating rapid-decay seminorm family is monotone in the weight index `k`. -/
theorem rapidDecaySeminorm_mono (𝕜 : Type*) [RCLike 𝕜] : Monotone (rapidDecaySeminorm 𝕜) :=
  KotheSeqSpace.monotone_seminorm

/-- Coordinate domination bound for `RapidDecaySeq 𝕜`. -/
theorem norm_mul_weight_le_rapidDecaySeminorm {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : RapidDecaySeq 𝕜) (n : ℕ) :
    ‖x n‖ * ((1 : ℝ) + n) ^ k ≤ rapidDecaySeminorm 𝕜 k x := by
  simpa only [rapidDecayWeight_apply, rapidDecaySeminorm_def] using
    KotheSeqSpace.norm_coord_mul_le_seminorm (A := rapidDecayWeight) (p := 0) k x n

/-- A sequence `x : ℕ → 𝕜` belongs to `RapidDecaySeq 𝕜` if and only if `n ↦ ‖x n‖ * (1 + n) ^ k`
is bounded above for every `k : ℕ`. -/
theorem mem_rapidDecaySeq_iff {𝕜 : Type*} [RCLike 𝕜] (x : ℕ → 𝕜) :
    KotheSeqSpace.IsKotheSeq 𝕜 rapidDecayWeight 0 x ↔
      ∀ k : ℕ, BddAbove (Set.range fun n : ℕ ↦ ‖x n‖ * ((1 : ℝ) + n) ^ k) := by
  rw [KotheSeqSpace.isKotheSeq_zero_iff]
  constructor
  · intro hx k
    have ht : Tendsto (fun n : ℕ ↦ ‖x n‖ * ((1 : ℝ) + n) ^ k) atTop (𝓝 0) := by
      simpa only [Nat.cofinite_eq_atTop, rapidDecayWeight_apply] using hx k
    exact ht.bddAbove_range
  · intro hbdd k
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨C, hC⟩ := hbdd (k + 1)
    have hzero : Tendsto (fun n : ℕ ↦ C / ((1 : ℝ) + n)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + n) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    refine squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (rapidDecayWeight_nonneg n k))
      (fun n ↦ ?_) hzero
    have hpos : (0 : ℝ) < (1 : ℝ) + n := by positivity
    rw [rapidDecayWeight_apply, le_div_iff₀ hpos]
    have hle : ‖x n‖ * ((1 : ℝ) + n) ^ (k + 1) ≤ C := hC ⟨n, rfl⟩
    simpa only [pow_succ, mul_assoc] using hle

/-- `RapidDecaySeq 𝕜` is complete. -/
theorem completeSpace_rapidDecaySeq (𝕜 : Type*) [RCLike 𝕜] :
    CompleteSpace (RapidDecaySeq 𝕜) :=
  inferInstance

/-- `RapidDecaySeq 𝕜` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace_rapidDecaySeq (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSpace 𝕜 (RapidDecaySeq 𝕜) :=
  inferInstance

/-- The topology of `RapidDecaySeq 𝕜` is generated by `rapidDecaySeminorm 𝕜`. -/
theorem withSeminorms_rapidDecaySeq (𝕜 : Type*) [RCLike 𝕜] :
    WithSeminorms (rapidDecaySeminorm 𝕜) :=
  KotheSeqSpace.withSeminorms 𝕜 rapidDecayWeight 0

end RapidDecay

/-! ### Section 2: Grothendieck–Pietsch summability and nuclear step-two linking maps -/

section GrothendieckPietschSummability

/-- Auxiliary telescoping bound: the shifted inverse-square tail sums to at most `1`. -/
private lemma tsum_shift_inv_sq_le_one :
    ∑' n : ℕ, ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤ 1 := by
  have hterm : ∀ n : ℕ,
      ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
        ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpow : ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) = (((n : ℝ) + 2) ^ 2)⁻¹ := by
      have hcast : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2.le,
        Real.rpow_natCast]
    rw [hpow]
    have hdiff : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hdiff]
    exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have htel : ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) =
      1 - ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_le : ∑ n ∈ Finset.range N, ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
      ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) :=
    Finset.sum_le_sum fun n _ ↦ hterm n
  have hpos : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- Grothendieck–Pietsch summability: the inverse-square weight `n ↦ (1 + n) ^ (-2)` is
summable over `ℕ`. -/
theorem summable_one_add_nat_rpow_neg_two :
    Summable (fun n : ℕ ↦ ((1 : ℝ) + n) ^ (-2 : ℝ)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun n ↦ ?_
  have hcast : ((n + 1 : ℕ) : ℝ) = (1 : ℝ) + n := by push_cast; ring
  have hpos : (0 : ℝ) ≤ (1 : ℝ) + n := by positivity
  rw [hcast, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos]

/-- Explicit upper bound `∑' n : ℕ, (1 + n) ^ (-2) ≤ 2`. -/
theorem tsum_one_add_nat_rpow_neg_two_le :
    ∑' n : ℕ, ((1 : ℝ) + n) ^ (-2 : ℝ) ≤ 2 := by
  rw [summable_one_add_nat_rpow_neg_two.tsum_eq_zero_add]
  have h0 : ((1 : ℝ) + ((0 : ℕ) : ℝ)) ^ (-2 : ℝ) = 1 := by norm_num
  rw [h0]
  linarith [tsum_shift_inv_sq_le_one]

/-- Step-two seminorm domination `rapidDecaySeminorm 𝕜 k ≤ rapidDecaySeminorm 𝕜 (k + 2)`. -/
theorem rapidDecaySeminorm_le_step_two (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    rapidDecaySeminorm 𝕜 k ≤ rapidDecaySeminorm 𝕜 (k + 2) :=
  rapidDecaySeminorm_mono 𝕜 (Nat.le_add_right k 2)

/-- Auxiliary norm identity `‖(a : 𝕜) * z‖ = ‖z‖ * a` for `0 ≤ a`. -/
private lemma norm_ofReal_mul_eq {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 ≤ a) (z : 𝕜) :
    ‖(a : 𝕜) * z‖ = ‖z‖ * a := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg ha, mul_comm]

/-- Quantitative nuclear gauge bound for the step-two local linking map between local Banach
completions of `RapidDecaySeq 𝕜`: its projective nuclear gauge is at most `2`. -/
theorem nuclearGauge_localLinking_rapidDecaySeminorm_le (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    TauCeti.nuclearGauge 𝕜
      (rapidDecaySeminorm 𝕜 (k + 2)).LocalCompletion
      (rapidDecaySeminorm 𝕜 k).LocalCompletion
      (Seminorm.localLinkingOfLe (rapidDecaySeminorm_le_step_two 𝕜 k)) ≤ 2 := by
  let p := rapidDecaySeminorm 𝕜 k
  let q := rapidDecaySeminorm 𝕜 (k + 2)
  let J : q.LocalCompletion →L[𝕜] p.LocalCompletion :=
    Seminorm.localLinkingOfLe (rapidDecaySeminorm_le_step_two 𝕜 k)
  let w : ℕ → ℝ := fun n ↦ ((1 : ℝ) + n) ^ (k + 2)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by dsimp only [w]; positivity
  let ψ : ℕ → RapidDecaySeq 𝕜 →ₗ[𝕜] 𝕜 := fun n ↦
    { toFun := fun x ↦ (w n : 𝕜) * x n
      map_add' := fun x y ↦ by simp only [KotheSeqSpace.coe_add, mul_add]
      map_smul' := fun c x ↦ by
        simp only [KotheSeqSpace.coe_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm] }
  have hψ_bound : ∀ n (x : RapidDecaySeq 𝕜), ‖ψ n x‖ ≤ 1 * q x := fun n x ↦ by
    rw [one_mul]
    change ‖(w n : 𝕜) * x n‖ ≤ rapidDecaySeminorm 𝕜 (k + 2) x
    rw [norm_ofReal_mul_eq (hw_pos n).le]
    exact norm_mul_weight_le_rapidDecaySeminorm (k + 2) x n
  let f : ℕ → StrongDual 𝕜 q.LocalCompletion := fun n ↦
    q.localCompletionLift (ψ n) 1 (hψ_bound n)
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := fun n ↦
    q.norm_localCompletionLift_le (ψ n) 1 zero_le_one (hψ_bound n)
  let y : ℕ → p.LocalCompletion := fun n ↦
    p.toLocalCompletion (KotheSeqSpace.single (A := rapidDecayWeight) (p := 0) n ((w n : 𝕜)⁻¹))
  have hy_norm : ∀ n, ‖y n‖ = ((1 : ℝ) + n) ^ (-2 : ℝ) := fun n ↦ by
    dsimp only [y, p]
    rw [Seminorm.norm_toLocalCompletion, rapidDecaySeminorm_def, KotheSeqSpace.seminorm_single,
      rapidDecayWeight_apply, norm_inv, RCLike.norm_ofReal, abs_of_pos (hw_pos n)]
    have hbase : (0 : ℝ) < (1 : ℝ) + n := by positivity
    dsimp only [w]
    rw [pow_add, mul_inv, mul_comm (((1 : ℝ) + n) ^ k)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_pos hbase k).ne', mul_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase.le, Real.rpow_natCast]
  have hfy_sum : Summable (fun n ↦ ‖f n‖ * ‖y n‖) :=
    summable_one_add_nat_rpow_neg_two.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      rw [hy_norm n]
      calc ‖f n‖ * ((1 : ℝ) + n) ^ (-2 : ℝ) ≤ 1 * ((1 : ℝ) + n) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (hf_norm n) (by positivity)
        _ = ((1 : ℝ) + n) ^ (-2 : ℝ) := one_mul _
  let op : ℕ → q.LocalCompletion →L[𝕜] p.LocalCompletion := fun n ↦ (f n).smulRight (y n)
  have hop_sum : Summable (fun n ↦ ‖op n‖) :=
    hfy_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      dsimp only [op]
      rw [ContinuousLinearMap.norm_smulRight_apply]
  have hp_cont : Continuous (p.toLocalCompletion : RapidDecaySeq 𝕜 → p.LocalCompletion) :=
    Seminorm.continuous_toLocalCompletion ((withSeminorms_rapidDecaySeq 𝕜).continuous_seminorm k)
  let toP : RapidDecaySeq 𝕜 →L[𝕜] p.LocalCompletion :=
    { __ := p.toLocalCompletion, cont := hp_cont }
  have hS_eq : ∑' n, op n = J := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (∑' n, op n).continuous J.continuous
    | ih x =>
      have h1 : HasSum (fun n ↦ f n (q.toLocalCompletion x) • y n)
          ((∑' n, op n) (q.toLocalCompletion x)) := by
        have h := (ContinuousLinearMap.apply 𝕜 p.LocalCompletion
          (q.toLocalCompletion x)).hasSum hop_sum.of_norm.hasSum
        simpa only [ContinuousLinearMap.apply_apply, op,
          ContinuousLinearMap.smulRight_apply] using h
      have h2 : HasSum (fun n ↦ f n (q.toLocalCompletion x) • y n) (J (q.toLocalCompletion x)) := by
        have hx := toP.hasSum (KotheSeqSpace.hasSum_single x)
        rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
        refine hx.congr_fun fun n ↦ ?_
        dsimp only [toP, f, y]
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
        change ((w n : 𝕜) * x n) • p.toLocalCompletion (KotheSeqSpace.single n ((w n : 𝕜)⁻¹)) =
          p.toLocalCompletion (KotheSeqSpace.single n (x n))
        rw [← LinearMap.map_smul, KotheSeqSpace.smul_single]
        congr 2
        have hw0 : (w n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw_pos n).ne'
        calc (w n : 𝕜) * x n * (w n : 𝕜)⁻¹
            = ((w n : 𝕜) * (w n : 𝕜)⁻¹) * x n := by ring
          _ = x n := by rw [mul_inv_cancel₀ hw0, one_mul]
      exact h1.unique h2
  have hhas : ∀ u : q.LocalCompletion, HasSum (fun n ↦ f n u • y n) (J u) := fun u ↦ by
    rw [← hS_eq]
    have h := (ContinuousLinearMap.apply 𝕜 p.LocalCompletion u).hasSum hop_sum.of_norm.hasSum
    simpa only [ContinuousLinearMap.apply_apply, op,
      ContinuousLinearMap.smulRight_apply] using h
  have hgauge := TauCeti.nuclearGauge_le_tsum_of_hasSum hhas
  refine hgauge.trans ?_
  calc ∑' n : ℕ, ‖f n‖ₑ * ‖y n‖ₑ
      ≤ ∑' n : ℕ, ENNReal.ofReal (((1 : ℝ) + n) ^ (-2 : ℝ)) := by
        refine _root_.tsum_le_tsum fun n ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, hy_norm n]
        calc ENNReal.ofReal ‖f n‖ * ENNReal.ofReal (((1 : ℝ) + n) ^ (-2 : ℝ))
            ≤ ENNReal.ofReal 1 * ENNReal.ofReal (((1 : ℝ) + n) ^ (-2 : ℝ)) := by
              gcongr
              exact hf_norm n
          _ = ENNReal.ofReal (((1 : ℝ) + n) ^ (-2 : ℝ)) := by rw [ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (∑' n : ℕ, ((1 : ℝ) + n) ^ (-2 : ℝ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          summable_one_add_nat_rpow_neg_two).symm
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal tsum_one_add_nat_rpow_neg_two_le
    _ = 2 := by norm_num

/-- Every step-two local linking map
`Seminorm.localLinkingOfLe (rapidDecaySeminorm_le_step_two 𝕜 k)` between local Banach completions
of `RapidDecaySeq 𝕜` is nuclear. -/
theorem localLinking_rapidDecaySeminorm_mem_nuclearOperators (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    Seminorm.localLinkingOfLe (rapidDecaySeminorm_le_step_two 𝕜 k) ∈
      TauCeti.nuclearOperators 𝕜
        (rapidDecaySeminorm 𝕜 (k + 2)).LocalCompletion
        (rapidDecaySeminorm 𝕜 k).LocalCompletion :=
  (TauCeti.nuclearGauge_lt_top_iff).mp <|
    lt_of_le_of_lt (nuclearGauge_localLinking_rapidDecaySeminorm_le 𝕜 k) (by norm_num)

end GrothendieckPietschSummability

/-! ### Section 1 (continued): Equivalence with `KoetheSpace` and nuclearity of `s(ℕ)` -/

section RapidDecayEquiv

/-- Auxiliary step-two coordinate domination bound:
`‖x n‖ * (1 + n) ^ k ≤ rapidDecaySeminorm 𝕜 (k + 2) x * (1 + n) ^ (-2 : ℝ)`. -/
private lemma norm_mul_weight_le_step_two {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : RapidDecaySeq 𝕜) (n : ℕ) :
    ‖x n‖ * ((1 : ℝ) + n) ^ k ≤
      rapidDecaySeminorm 𝕜 (k + 2) x * ((1 : ℝ) + n) ^ (-2 : ℝ) := by
  have hbase : (0 : ℝ) < (1 : ℝ) + n := by positivity
  have hsplit : ((1 : ℝ) + n) ^ k = ((1 : ℝ) + n) ^ (k + 2) * ((1 : ℝ) + n) ^ (-2 : ℝ) := by
    rw [pow_add, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase.le,
      Real.rpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_pos hbase 2).ne', mul_one]
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (norm_mul_weight_le_rapidDecaySeminorm (k + 2) x n) (by positivity)

/-- The canonical continuous linear isomorphism between `RapidDecaySeq 𝕜` (the $\lambda_0$-Köthe
space) and `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix` (the $\ell^1$-Köthe
space for the same polynomial weight matrix). -/
noncomputable def rapidDecaySeqEquivKoetheLpOne (𝕜 : Type*) [RCLike 𝕜] :
    RapidDecaySeq 𝕜 ≃L[𝕜]
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix := by
  have hweight : ∀ n k : ℕ, rapidlyDecreasingMatrix n k = ((1 : ℝ) + n) ^ k := fun n k ↦ by
    rw [rapidlyDecreasingMatrix_apply, add_comm]
  have hmem_fwd : ∀ (x : RapidDecaySeq 𝕜) (k : ℕ),
      Memℓp (fun n : ℕ ↦ (rapidlyDecreasingMatrix n k : 𝕜) * x n) 1 := fun x k ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine (summable_one_add_nat_rpow_neg_two.mul_left
      (rapidDecaySeminorm 𝕜 (k + 2) x)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hweight n k, norm_ofReal_mul_eq (by positivity)]
    exact norm_mul_weight_le_step_two k x n
  have hmem_bwd : ∀ (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix),
      KotheSeqSpace.IsKotheSeq 𝕜 rapidDecayWeight 0 (⇑y) := fun y ↦ by
    rw [KotheSeqSpace.isKotheSeq_zero_iff]
    intro k
    have hsum : Summable (fun n : ℕ ↦ ‖KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k y n‖) := by
      have h1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp
        (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y).2
      simpa only [ENNReal.toReal_one, Real.rpow_one] using h1
    refine hsum.tendsto_cofinite_zero.congr fun n ↦ ?_
    have hc : (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k y) n = (rapidlyDecreasingMatrix n k : 𝕜) * y n :=
      KoetheSpace.weightMap_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y n
    change ‖(KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k y) n‖ = _
    rw [hc, hweight n k, rapidDecayWeight_apply, norm_ofReal_mul_eq (by positivity)]
  let eLin : RapidDecaySeq 𝕜 ≃ₗ[𝕜]
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix :=
    { toFun := fun x ↦
        ⟨x, fun k ↦ ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : 𝕜) * x n, hmem_fwd x k⟩,
          fun _ ↦ rfl⟩⟩
      invFun := fun y ↦ ⟨y, hmem_bwd y⟩
      left_inv := fun x ↦ KotheSeqSpace.ext_of_forall fun _ ↦ rfl
      right_inv := fun y ↦ KoetheSpace.ext_of_forall fun _ ↦ rfl
      map_add' := fun _ _ ↦ KoetheSpace.ext_of_forall fun _ ↦ rfl
      map_smul' := fun _ _ ↦ KoetheSpace.ext_of_forall fun _ ↦ rfl }
  have hcont_fwd : Continuous eLin := by
    refine (withSeminorms_rapidDecaySeq 𝕜).continuous_of_isBounded
      (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
      eLin.toLinearMap fun k ↦ ⟨{k + 2}, 2, fun x ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
      NNReal.coe_ofNat]
    change KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k (eLin x) ≤
      2 * rapidDecaySeminorm 𝕜 (k + 2) x
    rw [← KoetheSpace.norm_weightMap_apply, lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hsum : Summable (fun n : ℕ ↦ ‖(KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k (eLin x) : ℕ → 𝕜) n‖) := by
      have h1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp
        (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k (eLin x)).2
      simpa only [ENNReal.toReal_one, Real.rpow_one] using h1
    have hle : ∑' n : ℕ, ‖(KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k (eLin x) : ℕ → 𝕜) n‖ ≤
        ∑' n : ℕ, rapidDecaySeminorm 𝕜 (k + 2) x * ((1 : ℝ) + n) ^ (-2 : ℝ) := by
      refine hsum.tsum_le_tsum (fun n ↦ ?_)
        (summable_one_add_nat_rpow_neg_two.mul_left (rapidDecaySeminorm 𝕜 (k + 2) x))
      have hc : (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
          rapidlyDecreasingMatrix k (eLin x) : ℕ → 𝕜) n =
          (rapidlyDecreasingMatrix n k : 𝕜) * x n :=
        KoetheSpace.weightMap_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
          rapidlyDecreasingMatrix k (eLin x) n
      rw [hc, hweight n k, norm_ofReal_mul_eq (by positivity)]
      exact norm_mul_weight_le_step_two k x n
    calc ∑' n : ℕ, ‖(KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
            rapidlyDecreasingMatrix k (eLin x) : ℕ → 𝕜) n‖
        ≤ ∑' n : ℕ, rapidDecaySeminorm 𝕜 (k + 2) x * ((1 : ℝ) + n) ^ (-2 : ℝ) := hle
      _ = rapidDecaySeminorm 𝕜 (k + 2) x * ∑' n : ℕ, ((1 : ℝ) + n) ^ (-2 : ℝ) := tsum_mul_left
      _ ≤ rapidDecaySeminorm 𝕜 (k + 2) x * 2 :=
          mul_le_mul_of_nonneg_left tsum_one_add_nat_rpow_neg_two_le (apply_nonneg _ _)
      _ = 2 * rapidDecaySeminorm 𝕜 (k + 2) x := mul_comm _ _
  have hcont_bwd : Continuous eLin.symm := by
    refine (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      rapidlyDecreasingMatrix).continuous_of_isBounded
      (withSeminorms_rapidDecaySeq 𝕜) eLin.symm.toLinearMap fun k ↦ ⟨{k}, 1, fun y ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
    change rapidDecaySeminorm 𝕜 k (eLin.symm y) ≤
      KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y
    rw [rapidDecaySeminorm_eq_iSup, ← KoetheSpace.norm_weightMap_apply]
    refine ciSup_le fun n ↦ ?_
    have hcoord := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
      (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y) n
    have hc : (KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k y : ℕ → 𝕜) n = (rapidlyDecreasingMatrix n k : 𝕜) * y n :=
      KoetheSpace.weightMap_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y n
    have hval : ‖(KoetheSpace.weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
        rapidlyDecreasingMatrix k y : ℕ → 𝕜) n‖ = ‖y n‖ * ((1 : ℝ) + n) ^ k := by
      rw [hc, hweight n k, norm_ofReal_mul_eq (by positivity)]
    exact hval ▸ hcoord
  exact ContinuousLinearEquiv.mk eLin hcont_fwd hcont_bwd

/-- Coordinatewise action of `rapidDecaySeqEquivKoetheLpOne`. -/
@[simp]
theorem rapidDecaySeqEquivKoetheLpOne_apply (𝕜 : Type*) [RCLike 𝕜] (x : RapidDecaySeq 𝕜) (n : ℕ) :
    rapidDecaySeqEquivKoetheLpOne 𝕜 x n = x n :=
  (rfl)

/-- Coordinatewise action of `(rapidDecaySeqEquivKoetheLpOne 𝕜).symm`. -/
@[simp]
theorem rapidDecaySeqEquivKoetheLpOne_symm_apply (𝕜 : Type*) [RCLike 𝕜]
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (n : ℕ) :
    (rapidDecaySeqEquivKoetheLpOne 𝕜).symm y n = y n :=
  (rfl)

/-- The rapidly decreasing sequence space `RapidDecaySeq 𝕜` is a nuclear Fréchet space over `𝕜`. -/
theorem isNuclearSpace_rapidDecaySeq (𝕜 : Type*) [RCLike 𝕜] :
    IsNuclearSpace 𝕜 (RapidDecaySeq 𝕜) := by
  have : IsNuclearSpace 𝕜 (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) :=
    (KoetheSpace.isNuclearSpace_rapidlyDecreasing (𝕜 := 𝕜) (L := lp (fun _ : ℕ ↦ 𝕜) 1)).2.1
  exact IsNuclearSpace.of_continuousLinearEquiv (rapidDecaySeqEquivKoetheLpOne 𝕜)

end RapidDecayEquiv

/-! ### Section 3: Trace-class / nuclear diagonal maps and `ℓ^∞ → ℓ¹` factorization -/

section NuclearDiagonal

/-- A diagonal weight family `d : ι → 𝕜` defines a nuclear (trace-class) diagonal operator when
`fun i ↦ ‖d i‖` is summable. -/
@[expose]
def IsNuclearDiagonalMap (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (d : ι → 𝕜) : Prop :=
  Summable (fun i ↦ ‖d i‖)

/-- Definitional unfolding of `IsNuclearDiagonalMap`. -/
theorem isNuclearDiagonalMap_def (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (d : ι → 𝕜) :
    IsNuclearDiagonalMap 𝕜 d = Summable (fun i ↦ ‖d i‖) :=
  (rfl)

/-- Characterization of `IsNuclearDiagonalMap 𝕜 d`. -/
@[simp, grind =]
theorem isNuclearDiagonalMap_iff {𝕜 ι : Type*} [RCLike 𝕜] {d : ι → 𝕜} :
    IsNuclearDiagonalMap 𝕜 d ↔ Summable (fun i ↦ ‖d i‖) :=
  Iff.rfl

/-- A nuclear diagonal weight is `Memℓp d 1`. -/
theorem IsNuclearDiagonalMap.mem_lp_one {𝕜 ι : Type*} [RCLike 𝕜] {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) : Memℓp d 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_one, Real.rpow_one] using isNuclearDiagonalMap_iff.mp hd

/-- A nuclear diagonal weight is bounded (`Memℓp d ∞`). -/
theorem IsNuclearDiagonalMap.mem_lp_top {𝕜 ι : Type*} [RCLike 𝕜] {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) : Memℓp d ∞ :=
  hd.mem_lp_one.of_exponent_ge le_top

/-- A nuclear diagonal weight defines a bounded diagonal operator `ℓ^∞(ι, 𝕜) →L[𝕜] ℓ^1(ι, 𝕜)`. -/
noncomputable def diagInftyToOne (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) :
    lp (fun _ : ι ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ι ↦ 𝕜) 1 :=
  PaperLib.lp.diagonalCLMOfLe ∞ 1 1 le_top (by simp) d hd.mem_lp_one

/-- Coordinatewise evaluation of `diagInftyToOne`. -/
@[simp]
theorem diagInftyToOne_apply (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) (x : lp (fun _ : ι ↦ 𝕜) ∞) (i : ι) :
    diagInftyToOne 𝕜 hd x i = d i * x i :=
  PaperLib.lp.diagonalCLMOfLe_apply ∞ 1 1 le_top (by simp) d hd.mem_lp_one x i

/-- Quantitative nuclear gauge upper bound for `diagInftyToOne 𝕜 hd`. -/
theorem nuclearGauge_diagInftyToOne_le (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) (lp (fun _ : ι ↦ 𝕜) 1)
      (diagInftyToOne 𝕜 hd) ≤ ∑' i, ‖d i‖ₑ := by
  have hmem : ∀ x : lp (fun _ : ι ↦ 𝕜) ∞, Memℓp (fun i ↦ d i * x i) 1 := fun x ↦ by
    have hfun : (fun i ↦ d i * x i) = ⇑(diagInftyToOne 𝕜 hd x) :=
      funext fun i ↦ (diagInftyToOne_apply 𝕜 hd x i).symm
    rw [hfun]
    exact (diagInftyToOne 𝕜 hd x).2
  have heq : diagInftyToOne 𝕜 hd = PaperLib.lp.diagonalMapCLM ∞ 1 d hmem := by
    ext x i
    rw [diagInftyToOne_apply, PaperLib.lp.diagonalMapCLM_apply]
  rw [heq]
  exact lp.nuclearGauge_diagonalMapCLM_le_tsum_enorm_of_le ∞ 1 (by norm_num) d hmem

/-- `diagInftyToOne 𝕜 hd` is a nuclear operator from `ℓ^∞(ι, 𝕜)` to `ℓ^1(ι, 𝕜)`. -/
theorem diagInftyToOne_mem_nuclearOperators (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) :
    diagInftyToOne 𝕜 hd ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) (lp (fun _ : ι ↦ 𝕜) 1) := by
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine lt_of_le_of_lt (nuclearGauge_diagInftyToOne_le 𝕜 hd) ?_
  have heq : ∑' i, ‖d i‖ₑ = ENNReal.ofReal (∑' i, ‖d i‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hd]
    simp_rw [ofReal_norm]
  rw [heq]
  exact ENNReal.ofReal_lt_top

/-- The canonical contractive inclusion `ℓ^p(ι, 𝕜) →L[𝕜] ℓ^q(ι, 𝕜)` for `1 ≤ p ≤ q ≤ ∞`. -/
noncomputable def lpInclusionOfLe (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q :=
  PaperLib.lp.diagonalCLMOfMemℓpTop p q hpq (fun _ ↦ (1 : 𝕜))
    (memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩)

/-- Coordinatewise evaluation of `lpInclusionOfLe`. -/
@[simp]
theorem lpInclusionOfLe_apply (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (x : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    lpInclusionOfLe 𝕜 ι hpq x i = x i := by
  rw [lpInclusionOfLe, PaperLib.lp.diagonalCLMOfMemℓpTop_apply, one_mul]

/-- The inclusion `lpInclusionOfLe 𝕜 ι hpq` is a contraction. -/
theorem norm_lpInclusionOfLe_le_one (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖lpInclusionOfLe 𝕜 ι hpq‖ ≤ 1 := by
  rw [lpInclusionOfLe, PaperLib.lp.norm_diagonalCLMOfMemℓpTop]
  exact lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp

/-- Universal factorization of the diagonal operator `lp.diagonalCLM (p := p)` on `ℓ^p(ι, 𝕜)`
through `ℓ^∞(ι, 𝕜) → ℓ^1(ι, 𝕜)` for every `1 ≤ p ≤ ∞`. -/
theorem lpDiagonal_factor_through_infty_one (𝕜 : Type*) [RCLike 𝕜] {ι : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ι → 𝕜} (hd : IsNuclearDiagonalMap 𝕜 d) :
    lp.diagonalCLM (p := p) ⟨d, hd.mem_lp_top⟩ =
      (lpInclusionOfLe 𝕜 ι (Fact.out : (1 : ℝ≥0∞) ≤ p)).comp
        ((diagInftyToOne 𝕜 hd).comp (lpInclusionOfLe 𝕜 ι (le_top : p ≤ ∞))) := by
  ext x i
  simp [lp.diagonalCLM_apply]

/-- Every nuclear diagonal weight induces a nuclear diagonal operator on `ℓ^p(ι, 𝕜)` for every
`1 ≤ p ≤ ∞`, by factorization through `ℓ^∞ → ℓ^1`. -/
theorem lpDiagonal_mem_nuclearOperators (𝕜 : Type*) [RCLike 𝕜] {ι : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ι → 𝕜} (hd : IsNuclearDiagonalMap 𝕜 d) :
    lp.diagonalCLM (p := p) ⟨d, hd.mem_lp_top⟩ ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) p) := by
  rw [lpDiagonal_factor_through_infty_one 𝕜 p hd]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_right_mem_nuclearOperators (diagInftyToOne_mem_nuclearOperators 𝕜 hd) _)

/-- Exact characterization of nuclear diagonal operators on `ℓ^p(ι, 𝕜)` for `1 ≤ p < ∞`. -/
theorem isNuclearDiagonalMap_iff_mem_nuclearOperators_lp (𝕜 : Type*) [RCLike 𝕜] {ι : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (d : lp (fun _ : ι ↦ 𝕜) ∞) :
    IsNuclearDiagonalMap 𝕜 (⇑d) ↔
      lp.diagonalCLM (p := p) d ∈
        TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) p) :=
  (lp.mem_nuclearOperators_diagonalCLM_iff p hp d).symm

/-- Every nuclear diagonal weight is square-summable (Hilbert–Schmidt on `ℓ²`) and unconditionally
summable (trace-class). -/
theorem isNuclearDiagonalMap_hilbertSchmidt_and_trace {𝕜 ι : Type*} [RCLike 𝕜] {d : ι → 𝕜}
    (hd : IsNuclearDiagonalMap 𝕜 d) :
    Summable (fun i ↦ ‖d i‖ ^ 2) ∧ Summable d := by
  refine ⟨?_, hd.of_norm⟩
  set M : ℝ := ∑' j, ‖d j‖
  refine (hd.mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
  have hle : ‖d i‖ ≤ M := hd.le_tsum i (fun _ _ ↦ norm_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end NuclearDiagonal

/-! ### Section 4: Absolutely `p`-summing operators and Hilbert–Schmidt comparison -/

section AbsolutelyPSumming

/-- An operator `T : E →L[𝕜] F` is **absolutely `p`-summing** when it belongs to the ideal
`TauCeti.absolutelySummingOperators 𝕜 p E F`. -/
@[expose]
def IsAbsolutelyPSumming {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) : Prop :=
  T ∈ TauCeti.absolutelySummingOperators 𝕜 p E F

/-- Definitional unfolding of `IsAbsolutelyPSumming`. -/
theorem isAbsolutelyPSumming_def {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T = (T ∈ TauCeti.absolutelySummingOperators 𝕜 p E F) :=
  (rfl)

/-- `IsAbsolutelyPSumming p T` holds if and only if the `p`-summing gauge is finite. -/
@[simp, grind =]
theorem isAbsolutelyPSumming_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔ T.summingENorm p < ∞ :=
  TauCeti.mem_absolutelySummingOperators

/-- Finite-family domination characterization of `IsAbsolutelyPSumming p T`. -/
theorem isAbsolutelyPSumming_iff_exists_bound {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        ‖WithLp.toLp p (fun i ↦ T (x i))‖ ≤ C * TauCeti.weakLpNorm (𝕜 := 𝕜) p x :=
  TauCeti.mem_absolutelySummingOperators_iff

/-- Unconditional-to-absolute summability characterization of absolutely `1`-summing operators. -/
theorem isAbsolutelyPSumming_one_iff_summable {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming 1 T ↔
      ∀ x : ℕ → E, Summable x → Summable fun n ↦ ‖T (x n)‖ :=
  TauCeti.mem_absolutelySummingOperators_one_iff

section IdealClosure

variable {𝕜 D E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup D] [NormedSpace 𝕜 D]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The zero operator is absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.zero : IsAbsolutelyPSumming p (0 : E →L[𝕜] F) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).zero_mem

/-- The sum of two absolutely `p`-summing operators is absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.add {S T : E →L[𝕜] F}
    (hS : IsAbsolutelyPSumming p S) (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming p (S + T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).add_mem hS hT

/-- The negation of an absolutely `p`-summing operator is absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.neg {T : E →L[𝕜] F} (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming p (-T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).neg_mem hT

/-- The difference of two absolutely `p`-summing operators is absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.sub {S T : E →L[𝕜] F}
    (hS : IsAbsolutelyPSumming p S) (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming p (S - T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).sub_mem hS hT

/-- Scalar multiples of absolutely `p`-summing operators are absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.smul (c : 𝕜) {T : E →L[𝕜] F} (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming p (c • T) :=
  (TauCeti.absolutelySummingOperators 𝕜 p E F).smul_mem c hT

/-- Left ideal closure of absolutely `p`-summing operators. -/
theorem IsAbsolutelyPSumming.comp_left (A : F →L[𝕜] G) {T : E →L[𝕜] F}
    (hT : IsAbsolutelyPSumming p T) : IsAbsolutelyPSumming p (A ∘L T) :=
  TauCeti.comp_left_mem_absolutelySummingOperators A hT

/-- Right ideal closure of absolutely `p`-summing operators. -/
theorem IsAbsolutelyPSumming.comp_right {T : E →L[𝕜] F}
    (hT : IsAbsolutelyPSumming p T) (B : D →L[𝕜] E) : IsAbsolutelyPSumming p (T ∘L B) :=
  TauCeti.comp_right_mem_absolutelySummingOperators hT B

/-- Every continuous rank-one operator is absolutely `p`-summing. -/
theorem IsAbsolutelyPSumming.smulRight (f : StrongDual 𝕜 E) (y : F) :
    IsAbsolutelyPSumming p (f.smulRight y) :=
  TauCeti.smulRight_mem_absolutelySummingOperators f y

end IdealClosure

/-- Monotonicity in the exponent: every absolutely `p`-summing operator is absolutely `q`-summing
for `p ≤ q`. -/
theorem IsAbsolutelyPSumming.mono_exponent {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {T : E →L[𝕜] F} (hT : IsAbsolutelyPSumming p T) :
    IsAbsolutelyPSumming q T :=
  TauCeti.absolutelySummingOperators_le_of_exponent_le hpq hT

/-- Every Banach-space nuclear operator is absolutely `p`-summing for every `1 ≤ p ≤ ∞`. -/
theorem IsAbsolutelyPSumming.of_mem_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : E →L[𝕜] F}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) :
    IsAbsolutelyPSumming p T :=
  TauCeti.mem_absolutelySummingOperators_of_mem_nuclear p hT

/-- Every continuous linear operator out of a finite-dimensional normed space is absolutely
`p`-summing for every `1 ≤ p ≤ ∞`. -/
theorem isAbsolutelyPSumming_of_finiteDimensional {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    IsAbsolutelyPSumming p T := by
  let b := Module.finBasis 𝕜 E
  have hT : T = ∑ i, (b.coord i).toContinuousLinearMap.smulRight (T (b i)) := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, b.coord_apply]
  rw [hT]
  exact Submodule.sum_mem (TauCeti.absolutelySummingOperators 𝕜 p E F) fun i _ ↦
    IsAbsolutelyPSumming.smulRight _ _

/-! #### Hilbert–Schmidt comparison for `p = 2` and finite-dimensional `1 ≤ p ≤ 2` -/

/-- Auxiliary binary subadditivity `(a + b) ^ r ≤ a ^ r + b ^ r` for `0 < r ≤ 1`. -/
private lemma rpow_add_le_add_rpow_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (a + b) ^ r ≤ a ^ r + b ^ r := by
  have h1 : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1
  have h := Real.add_rpow_le_rpow_add (Real.rpow_nonneg ha r) (Real.rpow_nonneg hb r) h1
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hr0.ne',
    Real.rpow_one, Real.rpow_one] at h
  have hpow := Real.rpow_le_rpow (add_nonneg ha hb) h hr0.le
  rwa [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha r) (Real.rpow_nonneg hb r)),
    one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow

/-- Auxiliary subadditivity of `t ↦ t ^ r` on finite sums for `0 < r ≤ 1`. -/
private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (rpow_add_le_add_rpow_of_le_one ha hs hr0 hr1).trans <| by
      gcongr
      exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Auxiliary finite sum / `tsum` swap in `ℝ≥0∞`. -/
private lemma ennreal_sum_tsum {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    ∑ a ∈ s, ∑' b, f a b = ∑' b, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, ih, ← _root_.tsum_add]
    exact tsum_congr fun b ↦ (Finset.sum_insert (f := fun x ↦ f x b) has).symm

/-- Auxiliary `weakLpNorm 2` bound for any finite subset of an orthonormal family in a Hilbert
space: Bessel's inequality gives `weakLpNorm 2 (fun i : s ↦ b i) ≤ 1`. -/
private lemma weakLpNorm_two_hilbertBasis_le_one {𝕜 H₁ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    (b : HilbertBasis ι 𝕜 H₁) (s : Finset ι) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : s ↦ b i) ≤ 1 := by
  rw [TauCeti.weakLpNorm_le_iff 2 _ zero_le_one]
  intro f
  rw [one_mul]
  let w : H₁ := (InnerProductSpace.toDual 𝕜 H₁).symm f
  have hw : ∀ x : H₁, f x = ⟪w, x⟫_𝕜 := fun x ↦ by
    have h := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual 𝕜 H₁) f
    exact congrFun (congrArg DFunLike.coe h.symm) x
  have hwnorm : ‖w‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f
  rw [PiLp.norm_eq_of_L2]
  have hbessel : ∑ i : s, ‖f (b i)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    simp_rw [hw]
    have hsum : ∑ i : s, ‖⟪w, b i⟫_𝕜‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, w⟫_𝕜‖ ^ 2 := by
      rw [← Finset.sum_attach s (fun i ↦ ‖⟪b i, w⟫_𝕜‖ ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    rw [hsum]
    exact b.orthonormal.sum_inner_products_le w
  calc √(∑ i : s, ‖f (b i)‖ ^ 2) ≤ √(‖w‖ ^ 2) := Real.sqrt_le_sqrt hbessel
    _ = ‖w‖ := Real.sqrt_sq (norm_nonneg w)
    _ = ‖f‖ := hwnorm

/-- Auxiliary identity rewriting `‖WithLp.toLp 2 v‖ₑ ^ 2` as `∑ i, ‖v i‖ₑ ^ 2` on finite types. -/
private lemma enorm_toLp_two_sq_eq_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (v : ι → E) :
    ‖WithLp.toLp 2 v‖ₑ ^ 2 = ∑ i : ι, ‖v i‖ₑ ^ 2 := by
  rw [← ofReal_norm, PiLp.norm_eq_of_L2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Exact Hilbert-space identity**: for any bounded linear operator `T : H₁ →L[𝕜] H₂` between
Hilbert spaces and any Hilbert basis `b` of `H₁`, the `2`-summing gauge equals the square root of
the Hilbert–Schmidt energy: `T.summingENorm 2 = T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)`. -/
theorem summingENorm_two_eq_rpow_hilbertSchmidtEnergy {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (T : H₁ →L[𝕜] H₂) (b : HilbertBasis ι 𝕜 H₁) :
    T.summingENorm 2 = T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
  apply le_antisymm
  · -- Upper bound: Parseval in `H₂` + adjoint energy identity.
    obtain ⟨κ, c, -⟩ := exists_hilbertBasis 𝕜 H₂
    have hkey : ∀ (n : ℕ) (x : Fin n → H₁),
        ‖WithLp.toLp 2 (fun i ↦ T (x i))‖ₑ ^ 2 ≤
          T.hilbertSchmidtEnergy b * ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x) ^ 2 := by
      intro n x
      rw [enorm_toLp_two_sq_eq_sum]
      have hparseval : ∀ i : Fin n,
          ‖T (x i)‖ₑ ^ 2 = ∑' j : κ, ‖⟪ContinuousLinearMap.adjoint T (c j), x i⟫_𝕜‖ₑ ^ 2 := by
        intro i
        rw [← c.tsum_enorm_sq_inner (T (x i))]
        refine tsum_congr fun j ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
      simp_rw [hparseval]
      rw [ennreal_sum_tsum]
      rw [← T.hilbertSchmidtEnergy_adjoint b c, ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ← ENNReal.tsum_mul_right]
      refine _root_.tsum_le_tsum fun j ↦ ?_
      let fj : StrongDual 𝕜 H₁ := innerSL 𝕜 (ContinuousLinearMap.adjoint T (c j))
      have hfj_norm : ‖fj‖ = ‖ContinuousLinearMap.adjoint T (c j)‖ := innerSL_apply_norm _ _
      have hweak := TauCeti.sum_norm_eval_rpow_le_weakLpNorm (𝕜 := 𝕜) (p := 2)
        (by norm_num) x fj
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hfj_norm] at hweak
      have hsum_enorm : ∑ i : Fin n, ‖⟪ContinuousLinearMap.adjoint T (c j), x i⟫_𝕜‖ₑ ^ 2 =
          ENNReal.ofReal (∑ i : Fin n, ‖fj (x i)‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rfl
      rw [hsum_enorm]
      calc ENNReal.ofReal (∑ i : Fin n, ‖fj (x i)‖ ^ 2)
          ≤ ENNReal.ofReal ((TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x *
              ‖ContinuousLinearMap.adjoint T (c j)‖) ^ 2) := ENNReal.ofReal_le_ofReal hweak
        _ = ‖ContinuousLinearMap.adjoint T (c j)‖ₑ ^ 2 *
              ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x) ^ 2 := by
          rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_pow (apply_nonneg _ _), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm, mul_comm]
    rcases eq_or_ne (T.hilbertSchmidtEnergy b) ∞ with hinf | hfin
    · rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)]
      exact le_top
    · have hroot_ne : T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
      rw [ContinuousLinearMap.summingENorm_le_iff hroot_ne]
      intro n x
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow]
      have hsq : (T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)) ^ 2 = T.hilbertSchmidtEnergy b := by
        rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
        exact ENNReal.rpow_inv_natCast_pow two_ne_zero _
      rw [hsq]
      exact hkey n x
  · -- Lower bound: test `T.summingENorm 2` on finite subfamilies of the Hilbert basis `b`.
    have hsq_le : T.hilbertSchmidtEnergy b ≤ T.summingENorm 2 ^ 2 := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have h1 := T.enorm_toLp_le_summingENorm_mul (p := 2) (fun i : s ↦ b i)
      have hw : ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : s ↦ b i)) ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (weakLpNorm_two_hilbertBasis_le_one b s)
      have h2 : ‖WithLp.toLp 2 (fun i : s ↦ T (b i))‖ₑ ≤ T.summingENorm 2 := by
        calc ‖WithLp.toLp 2 (fun i : s ↦ T (b i))‖ₑ
            ≤ T.summingENorm 2 *
                ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : s ↦ b i)) := h1
          _ ≤ T.summingENorm 2 * 1 := by gcongr
          _ = T.summingENorm 2 := mul_one _
      have hsq := pow_le_pow_left₀ zero_le h2 2
      have hsum : ∑ i ∈ s, ‖T (b i)‖ₑ ^ 2 = ‖WithLp.toLp 2 (fun i : s ↦ T (b i))‖ₑ ^ 2 := by
        rw [enorm_toLp_two_sq_eq_sum, Finset.sum_coe_sort s (fun i ↦ ‖T (b i)‖ₑ ^ 2)]
      rwa [hsum]
    have hpow := ENNReal.rpow_le_rpow hsq_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow

/-- The Hilbert–Schmidt norm is dominated by the `2`-summing norm (in fact equal to it on Hilbert
spaces). -/
theorem hilbertSchmidtNorm_le_summingENorm_two {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (T : H₁ →L[𝕜] H₂) :
    T.hilbertSchmidtNorm ≤ (T.summingENorm 2).toReal := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 H₁
  rw [T.hilbertSchmidtNorm_eq_toReal_rpow b, ← summingENorm_two_eq_rpow_hilbertSchmidtEnergy T b]

/-- On finite-dimensional Hilbert spaces, the `2`-summing gauge equals `ENNReal.ofReal` of the
Hilbert–Schmidt norm. -/
theorem summingENorm_two_eq_ofReal_hilbertSchmidtNorm {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (T : H₁ →L[𝕜] H₂) :
    T.summingENorm 2 = ENNReal.ofReal T.hilbertSchmidtNorm := by
  have _ : CompleteSpace H₂ := FiniteDimensional.completeSpace 𝕜 H₂
  let b := (stdOrthonormalBasis 𝕜 H₁).toHilbertBasis
  have hfin : T.hilbertSchmidtEnergy b ≠ ∞ := by
    rw [T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]
    exact ENNReal.ofReal_ne_top
  rw [summingENorm_two_eq_rpow_hilbertSchmidtEnergy T b, T.hilbertSchmidtNorm_eq_toReal_rpow b,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)]

/-- Real-valued equality `(T.summingENorm 2).toReal = T.hilbertSchmidtNorm` on finite-dimensional
Hilbert spaces. -/
theorem toReal_summingENorm_two_eq_hilbertSchmidtNorm {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (T : H₁ →L[𝕜] H₂) :
    (T.summingENorm 2).toReal = T.hilbertSchmidtNorm := by
  rw [summingENorm_two_eq_ofReal_hilbertSchmidtNorm T,
    ENNReal.toReal_ofReal T.hilbertSchmidtNorm_nonneg]

/-- Auxiliary singular-value expansion of `‖T x‖ ^ 2` along `rightSingularBasis`. -/
private lemma norm_apply_sq_eq_sum_singularValues {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (T : H₁ →L[𝕜] H₂) (x : H₁) :
    ‖T x‖ ^ 2 = ∑ j : Fin (Module.finrank 𝕜 H₁),
      T.toLinearMap.singularValues j ^ 2 * ‖⟪T.toLinearMap.rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
  let A : H₁ →ₗ[𝕜] H₂ := T.toLinearMap
  let e := A.rightSingularBasis
  have hinner : ⟪A x, A x⟫_𝕜 =
      ∑ j : Fin (Module.finrank 𝕜 H₁),
        ((A.singularValues j ^ 2 : ℝ) : 𝕜) *
          (starRingEnd 𝕜 ⟪e j, x⟫_𝕜 * ⟪e j, x⟫_𝕜) := by
    calc ⟪A x, A x⟫_𝕜
        = ⟪A (∑ j, ⟪e j, x⟫_𝕜 • e j), A x⟫_𝕜 := by rw [e.sum_repr' x]
      _ = ∑ j, ⟪A (⟪e j, x⟫_𝕜 • e j), A x⟫_𝕜 := by rw [map_sum, sum_inner]
      _ = ∑ j : Fin (Module.finrank 𝕜 H₁), ((A.singularValues j ^ 2 : ℝ) : 𝕜) *
            (starRingEnd 𝕜 ⟪e j, x⟫_𝕜 * ⟪e j, x⟫_𝕜) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, inner_smul_left, A.inner_apply_rightSingularBasis j x]
          ring
  have hre := congrArg RCLike.re hinner
  rw [inner_self_eq_norm_sq, map_sum] at hre
  refine hre.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hconj : starRingEnd 𝕜 ⟪e j, x⟫_𝕜 * ⟪e j, x⟫_𝕜 = ((‖⟪e j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hconj, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Auxiliary Hölder bound comparing the `ℓ^p` and `ℓ²` sums of singular values for `1 ≤ p ≤ 2`. -/
private lemma sum_singularValues_rpow_le {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (T : H₁ →L[𝕜] H₂) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ∑ j : Fin (Module.finrank 𝕜 H₁), T.toLinearMap.singularValues j ^ q ≤
      (Module.finrank 𝕜 H₁ : ℝ) ^ (1 - q / 2) *
        (∑ j : Fin (Module.finrank 𝕜 H₁), T.toLinearMap.singularValues j ^ 2) ^ (q / 2) := by
  have _ : CompleteSpace H₁ := FiniteDimensional.completeSpace 𝕜 H₁
  have hσ_nonneg : ∀ j : Fin (Module.finrank 𝕜 H₁), 0 ≤ T.toLinearMap.singularValues j := fun j ↦ by
    rw [← T.toLinearMap.norm_apply_rightSingularBasis j]
    exact norm_nonneg _
  rcases eq_or_lt_of_le hq2 with rfl | hq_lt
  · simp
  · have hq0 : 0 < q := by linarith
    let r₁ : ℝ := 2 / q
    let r₂ : ℝ := 2 / (2 - q)
    have hr₁_gt : 1 < r₁ := by
      dsimp only [r₁]
      rw [one_lt_div hq0]
      exact hq_lt
    have hconj : r₁.HolderConjugate r₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr₁_gt, ?_⟩
      dsimp only [r₁, r₂]
      field_simp
      ring
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun j : Fin (Module.finrank 𝕜 H₁) ↦ T.toLinearMap.singularValues j ^ q)
      (fun _ : Fin (Module.finrank 𝕜 H₁) ↦ (1 : ℝ)) hconj
    simp only [mul_one, abs_of_nonneg (Real.rpow_nonneg (hσ_nonneg _) _), abs_one,
      Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hholder
    have hterm : ∀ j : Fin (Module.finrank 𝕜 H₁),
        (T.toLinearMap.singularValues j ^ q) ^ r₁ = T.toLinearMap.singularValues j ^ 2 := fun j ↦ by
      rw [← Real.rpow_mul (hσ_nonneg j)]
      dsimp only [r₁]
      rw [mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
    simp_rw [hterm] at hholder
    have hinv1 : 1 / r₁ = q / 2 := by dsimp only [r₁]; field_simp
    have hinv2 : 1 / r₂ = 1 - q / 2 := by
      dsimp only [r₂]
      have hne : 2 - q ≠ 0 := by linarith
      field_simp
    rw [hinv1, hinv2, mul_comm] at hholder
    exact hholder

/-- **Finite-dimensional dimension-exponent comparison**: for any operator `T : H₁ →L[𝕜] H₂`
between finite-dimensional Hilbert spaces and any `1 ≤ p ≤ 2`,
`π_p(T) ≤ (dim H₁)^(1/p - 1/2) * ‖T‖_HS`. -/
theorem summingENorm_le_finrank_mul_hilbertSchmidtNorm {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : p ≤ 2) (T : H₁ →L[𝕜] H₂) :
    T.summingENorm p ≤
      ENNReal.ofReal
        ((Module.finrank 𝕜 H₁ : ℝ) ^ (1 / p.toReal - 1 / 2) * T.hilbertSchmidtNorm) := by
  have _ : CompleteSpace H₂ := FiniteDimensional.completeSpace 𝕜 H₂
  have hp_ne_top : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp1_real : (1 : ℝ) ≤ p.toReal := by
    have h : (1 : ℝ≥0∞) ≤ p := Fact.out
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_ne_top h
  have hp2_real : p.toReal ≤ 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num) hp2
  have hp_pos : 0 < p.toReal := by linarith
  set q : ℝ := p.toReal
  set d : ℝ := (Module.finrank 𝕜 H₁ : ℝ)
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  have hC_nonneg : 0 ≤ d ^ (1 / q - 1 / 2) * T.hilbertSchmidtNorm :=
    mul_nonneg (Real.rpow_nonneg hd_nonneg _) T.hilbertSchmidtNorm_nonneg
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff hC_nonneg]
  intro n x
  let e := T.toLinearMap.rightSingularBasis
  have hsum_sq : ∑ j : Fin (Module.finrank 𝕜 H₁), T.toLinearMap.singularValues j ^ 2 =
      T.hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      tsum_fintype]
    have hconv : (∑ j : Fin (Module.finrank 𝕜 H₁), ‖T (e.toHilbertBasis j)‖ₑ ^ 2).toReal =
        ∑ j : Fin (Module.finrank 𝕜 H₁), ‖T (e j)‖ ^ 2 := by
      rw [ENNReal.toReal_sum (fun j _ ↦ ENNReal.pow_ne_top eNorm_ne_top)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_pow, toReal_eNorm, e.coe_toHilbertBasis]
    rw [hconv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← T.toLinearMap.norm_apply_rightSingularBasis j]
    rfl
  have hσ_nonneg : ∀ j : Fin (Module.finrank 𝕜 H₁), 0 ≤ T.toLinearMap.singularValues j := fun j ↦ by
    rw [← T.toLinearMap.norm_apply_rightSingularBasis j]
    exact norm_nonneg _
  have hpoint : ∀ i : Fin n, ‖T (x i)‖ ^ q ≤
      ∑ j : Fin (Module.finrank 𝕜 H₁),
        T.toLinearMap.singularValues j ^ q * ‖⟪e j, x i⟫_𝕜‖ ^ q := fun i ↦ by
    have hq2 : q / 2 ≤ 1 := by linarith
    have hq2_pos : 0 < q / 2 := by positivity
    have hpow : ‖T (x i)‖ ^ q = (‖T (x i)‖ ^ 2) ^ (q / 2) := by
      rw [← Real.rpow_natCast ‖T (x i)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      norm_num
      ring
    rw [hpow, norm_apply_sq_eq_sum_singularValues T (x i)]
    refine (rpow_sum_le_sum_rpow Finset.univ (fun j _ ↦ by positivity) hq2_pos hq2).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      ← Real.rpow_natCast (T.toLinearMap.singularValues j) 2,
      ← Real.rpow_mul (hσ_nonneg j),
      ← Real.rpow_natCast ‖⟪e j, x i⟫_𝕜‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2 <;> norm_num <;> ring
  have hsum_i : ∑ i : Fin n, ‖T (x i)‖ ^ q ≤
      (∑ j : Fin (Module.finrank 𝕜 H₁), T.toLinearMap.singularValues j ^ q) *
        TauCeti.weakLpNorm (𝕜 := 𝕜) p x ^ q := by
    calc ∑ i : Fin n, ‖T (x i)‖ ^ q
        ≤ ∑ i : Fin n, ∑ j : Fin (Module.finrank 𝕜 H₁),
            T.toLinearMap.singularValues j ^ q * ‖⟪e j, x i⟫_𝕜‖ ^ q :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = ∑ j : Fin (Module.finrank 𝕜 H₁),
            T.toLinearMap.singularValues j ^ q * ∑ i : Fin n, ‖⟪e j, x i⟫_𝕜‖ ^ q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Fin (Module.finrank 𝕜 H₁),
            T.toLinearMap.singularValues j ^ q * TauCeti.weakLpNorm (𝕜 := 𝕜) p x ^ q := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hσ_nonneg j) _)
          have hweak := TauCeti.sum_norm_eval_rpow_le_weakLpNorm (𝕜 := 𝕜) p hp_ne_top x
            (innerSL 𝕜 (e j))
          have hnorm_ej : ‖innerSL 𝕜 (e j)‖ = 1 := by
            rw [innerSL_apply_norm, e.orthonormal.1 j]
          simpa only [hnorm_ej, mul_one, innerSL_apply_apply] using hweak
      _ = (∑ j : Fin (Module.finrank 𝕜 H₁), T.toLinearMap.singularValues j ^ q) *
            TauCeti.weakLpNorm (𝕜 := 𝕜) p x ^ q := (Finset.sum_mul _ _ _).symm
  have hholder := sum_singularValues_rpow_le T hp1_real hp2_real
  rw [hsum_sq, ← Real.rpow_natCast T.hilbertSchmidtNorm 2,
    ← Real.rpow_mul T.hilbertSchmidtNorm_nonneg,
    show ((2 : ℕ) : ℝ) * (q / 2) = q by norm_num; ring] at hholder
  have hcomb : ∑ i : Fin n, ‖T (x i)‖ ^ q ≤
      (d ^ (1 - q / 2) * T.hilbertSchmidtNorm ^ q) * TauCeti.weakLpNorm (𝕜 := 𝕜) p x ^ q :=
    hsum_i.trans (mul_le_mul_of_nonneg_right hholder (Real.rpow_nonneg (apply_nonneg _ _) _))
  rw [PiLp.norm_eq_sum hp_pos]
  have hroot := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hcomb (by positivity : (0 : ℝ) ≤ 1 / q)
  refine hroot.trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hd_nonneg _)
        (Real.rpow_nonneg T.hilbertSchmidtNorm_nonneg _))
      (Real.rpow_nonneg (apply_nonneg _ _) _),
    Real.mul_rpow (Real.rpow_nonneg hd_nonneg _) (Real.rpow_nonneg T.hilbertSchmidtNorm_nonneg _),
    ← Real.rpow_mul hd_nonneg,
    ← Real.rpow_mul T.hilbertSchmidtNorm_nonneg,
    ← Real.rpow_mul (apply_nonneg _ _),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one]
  congr 3
  field_simp

end AbsolutelyPSumming

/-! ### Section 5: Non-vacuity and separation examples -/

-- Combined non-vacuity and separation check: `RapidDecaySeq 𝕜` is a nontrivial nuclear Fréchet
-- space over `𝕜`, while `n ↦ (1 + n) ^ (-2)` is a nuclear diagonal weight whereas the harmonic
-- weight `n ↦ (1 + n) ^ (-1)` lies in `ℓ²` yet fails to be a nuclear diagonal weight.
example (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (RapidDecaySeq 𝕜) ∧
    IsNuclearSpace 𝕜 (RapidDecaySeq 𝕜) ∧
    IsFrechetSpace 𝕜 (RapidDecaySeq 𝕜) ∧
    IsNuclearDiagonalMap ℝ (fun n : ℕ ↦ ((1 : ℝ) + n) ^ (-2 : ℝ)) ∧
    Memℓp (fun n : ℕ ↦ ((1 : ℝ) + n) ^ (-1 : ℝ)) 2 ∧
    ¬ IsNuclearDiagonalMap ℝ (fun n : ℕ ↦ ((1 : ℝ) + n) ^ (-1 : ℝ)) := by
  refine ⟨?_, isNuclearSpace_rapidDecaySeq 𝕜, isFrechetSpace_rapidDecaySeq 𝕜, ?_, ?_, ?_⟩
  · refine ⟨KotheSeqSpace.single (A := rapidDecayWeight) (p := 0) (0 : ℕ) (1 : 𝕜), 0, ?_⟩
    intro h
    have h0 := congrArg (fun x : RapidDecaySeq 𝕜 ↦ x 0) h
    simp at h0
  · rw [isNuclearDiagonalMap_iff]
    refine summable_one_add_nat_rpow_neg_two.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  · rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_one_add_nat_rpow_neg_two.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  · rw [isNuclearDiagonalMap_iff]
    intro hsum
    have hharm : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine hsum.congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
      congr 1
      push_cast
      ring
    exact Real.not_summable_natCast_inv hharm

end PaperLib.Condensed.Nuclear
