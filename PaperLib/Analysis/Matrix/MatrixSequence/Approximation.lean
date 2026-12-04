/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixSequence.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Approximating Classes of Sequences and Spectral Approximation Theorem

Develops singular-value and Hermitian-eigenvalue rank-perturbation interlacing, uniform
piecewise-linear ramp decompositions for compactly supported continuous functions, integral
stability under convergence in measure, and the fundamental approximation theorem for `~_σ` and
Hermitian `~_λ`:

1. **Rank-perturbation interlacing**: `Matrix.singularValues_add_rank_le` (`σ_{i+r}(B+R+N) ≤
   σ_i(B) + ‖N‖` for `rank R ≤ r`) via `TauCeti`'s Eckart–Young approximation numbers, and the
   Hermitian eigenvalue analogue `Matrix.IsHermitian.eigenvalues₀_add_rank_le` via
   `TauCeti.Analysis.Matrix.Eigenvalues.Basic`.
2. **Piecewise-linear monotone ramp approximation**: uniform approximation of any `F : C_c(ℝ, ℝ)`
   on `ℝ` by finite linear combinations of Lipschitz monotone `[0, 1]` ramps, yielding quantitative
   test-average stability bounds `Matrix.abs_svMean_sub_le_of_rank_le` and
   `Matrix.abs_eigMean_sub_le_of_rank_le_of_isHermitian`.
3. **Convergence in measure and spectral approximation**: `Matrix.hasSingularValueDistrib_of_isACS`,
   `Matrix.hasEigenvalueDistrib_of_isHermitianACS`, and
   `Matrix.isZeroSingularValueDistrib_of_isACS`.

## Main declarations

- `Matrix.singularValues_add_rank_le`, `Matrix.IsHermitian.eigenvalues₀_add_rank_le`.
- `Matrix.abs_svMean_sub_le_of_monotone_lipschitz`,
  `Matrix.abs_eigMean_sub_le_of_monotone_lipschitz`,
  `Matrix.abs_svMean_sub_le_of_rank_le`, `Matrix.abs_eigMean_sub_le_of_rank_le_of_isHermitian`.
- `Matrix.hasSingularValueDistrib_of_isACS`,
  `Matrix.hasEigenvalueDistrib_of_isHermitianACS`,
  `Matrix.isZeroSingularValueDistrib_of_isACS`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators CompactlySupported ENNReal Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Singular-Value and Hermitian-Eigenvalue Rank Interlacing -/

section RankInterlacing

private lemma rank_toEuclideanCLM_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (R : Matrix (Fin n) (Fin n) 𝕜) :
    ((toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) R :
      EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)).rank) ≤ (R.rank : Cardinal) := by
  let E := WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
  have hlin : (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) R :
      EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      E.symm.toLinearMap ∘ₗ R.mulVecLin ∘ₗ E.toLinearMap := by
    apply LinearMap.ext; intro x
    apply PiLp.ext; intro i
    rfl
  change ((toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) R :
      EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)).rank) ≤ (R.rank : Cardinal)
  rw [hlin]
  have h1 : (E.symm.toLinearMap ∘ₗ (R.mulVecLin ∘ₗ E.toLinearMap)).rank ≤
      (R.mulVecLin ∘ₗ E.toLinearMap).rank := LinearMap.rank_comp_le_right _ _
  have h2 : (R.mulVecLin ∘ₗ E.toLinearMap).rank ≤ R.mulVecLin.rank :=
    LinearMap.rank_comp_le_left _ _
  refine (h1.trans h2).trans_eq ?_
  have hto : Matrix.toLin (Pi.basisFun 𝕜 (Fin n)) (Pi.basisFun 𝕜 (Fin n)) R = R.mulVecLin := by
    rw [Matrix.toLin_eq_toLin']
    ext v i
    rfl
  have hfin : R.rank = Module.finrank 𝕜 (LinearMap.range R.mulVecLin) := by
    rw [← hto]
    exact R.rank_eq_finrank_range_toLin (Pi.basisFun 𝕜 (Fin n)) (Pi.basisFun 𝕜 (Fin n))
  rw [hfin]
  exact (Submodule.finrank_eq_rank (R := 𝕜) (M := Fin n → 𝕜) (LinearMap.range R.mulVecLin)).symm

/-- **Singular-value rank-perturbation interlacing**: if `A = B + R + N_mat` with `R.rank ≤ r`
and `‖N_mat‖ ≤ ω`, then `σ_{i + r}(A) ≤ σ_i(B) + ω` for all `i, r : ℕ`. -/
theorem singularValues_add_rank_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜} {r : ℕ} {ω : ℝ}
    (hEq : A = B + R + N_mat) (hR : R.rank ≤ r) (hN : ‖N_mat‖ ≤ ω) (i : ℕ) :
    A.toEuclideanLin.singularValues (i + r) ≤ B.toEuclideanLin.singularValues i + ω := by
  let TA := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A
  let TB := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B
  let TR := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) R
  let TN := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) N_mat
  have hT_eq : TA = (TB + TN) + TR := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext; intro x
    simp only [TA, TB, TR, TN, ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply,
      coe_toEuclideanCLM_eq_toEuclideanLin]
    rw [hEq, add_assoc, add_comm R N_mat, ← add_assoc, map_add, map_add]
    rfl
  have ha_eq (M : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
      ((toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) M).singularValue k : ℝ) =
        M.toEuclideanLin.singularValues k := by
    rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    rfl
  rw [← ha_eq A (i + r), ← ha_eq B i]
  have hTR_rank : TR.rank ≤ (r : Cardinal) :=
    (rank_toEuclideanCLM_le R).trans (Nat.cast_le.mpr hR)
  have hTR_sv : TR.singularValue r = 0 :=
    ContinuousLinearMap.singularValue_eq_zero_of_rank_le hTR_rank
  have h1 : TA.singularValue (i + r) ≤ (TB + TN).singularValue i + TR.singularValue r := by
    rw [hT_eq]
    exact ContinuousLinearMap.singularValue_add_index_le (TB + TN) TR i r
  have h2 : (TB + TN).singularValue i ≤ TB.singularValue i + ‖TN‖₊ :=
    ContinuousLinearMap.singularValue_add_le TB TN i
  have h3 : (‖TN‖₊ : ℝ) ≤ ω := by
    simpa [TN, coe_nnNorm, l2_opNorm_toEuclideanCLM] using hN
  have hcoe : (TA.singularValue (i + r) : ℝ) ≤ (TB.singularValue i : ℝ) + (‖TN‖₊ : ℝ) := by
    exact_mod_cast (h1.trans (by rw [hTR_sv, add_zero]; exact h2))
  linarith

/-- **Hermitian eigenvalue rank-perturbation interlacing**: if `A, B, R, N_mat` are Hermitian
with `A = B + R + N_mat`, `R.rank ≤ r`, and `‖N_mat‖ ≤ ω`, then
`λ_{i + r}(A) ≤ λ_i(B) + ω` whenever `i + r < n`. -/
theorem IsHermitian.eigenvalues₀_add_rank_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hN_herm : N_mat.IsHermitian)
    {r : ℕ} {ω : ℝ} (hEq : A = B + R + N_mat) (hR : R.rank ≤ r) (hN : ‖N_mat‖ ≤ ω)
    {i k : Fin (Fintype.card (Fin n))} (hk : (i : ℕ) + r ≤ (k : ℕ)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ i + ω := by
  have hAN : (A - N_mat).IsHermitian := hA.sub hN_herm
  have hsub : (A - N_mat) - B = R := by
    rw [hEq]; abel
  have hrank : ((A - N_mat) - B).rank ≤ r := by rwa [hsub]
  have hinter := hAN.eigenvalues₀_le_of_rank_sub_le hB hrank hk
  have hweyl := hA.abs_eigenvalues₀_sub_le_norm hAN k
  have hnorm_sub : ‖A - (A - N_mat)‖ ≤ ω := by
    simpa [sub_sub_cancel] using hN
  have h1 : hA.eigenvalues₀ k ≤ hAN.eigenvalues₀ k + ω := by
    linarith [(abs_le.mp hweyl).2, hnorm_sub]
  linarith

end RankInterlacing

/-! ### 2. Piecewise-Linear Monotone Ramp Approximation -/

section RampApprox

/-- Monotone `1`-Lipschitz ramp interpolating linearly from `0` at `a` to `1` at `b`. -/
private def unitRamp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

private lemma unitRamp_def (a b x : ℝ) : unitRamp a b x = max 0 (min 1 ((x - a) / (b - a))) := rfl

private lemma unitRamp_nonneg (a b x : ℝ) : 0 ≤ unitRamp a b x := le_max_left _ _

private lemma unitRamp_le_one (a b x : ℝ) : unitRamp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma unitRamp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    unitRamp a b x = 0 := by
  rw [unitRamp_def, max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr hab).le)

private lemma unitRamp_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    unitRamp a b x = 1 := by
  rw [unitRamp_def]
  have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma unitRamp_monotone {a b : ℝ} (hab : a < b) : Monotone (unitRamp a b) := by
  intro x y hxy
  rw [unitRamp_def, unitRamp_def]
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_right hxy a) (sub_pos.mpr hab).le))

private lemma abs_unitRamp_sub_le {a b : ℝ} (hab : a < b) (x y : ℝ) :
    |unitRamp a b x - unitRamp a b y| ≤ |x - y| / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmin (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
    rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv
    · rw [min_eq_right hu, min_eq_right hv]
    · rw [min_eq_right hu, min_eq_left hv]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left hu, min_eq_right hv]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  have hmax (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hu, max_eq_right hv]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  rw [unitRamp_def, unitRamp_def]
  calc |max 0 (min 1 ((x - a) / (b - a))) - max 0 (min 1 ((y - a) / (b - a)))|
      ≤ |min 1 ((x - a) / (b - a)) - min 1 ((y - a) / (b - a))| := hmax _ _
    _ ≤ |(x - a) / (b - a) - (y - a) / (b - a)| := hmin _ _
    _ = |x - y| / (b - a) := by
        rw [← sub_div, show (x - a) - (y - a) = x - y by ring, abs_div, abs_of_pos hba]

private lemma abs_mean_sub_le_of_interlacing {n r : ℕ} (hn : 0 < n) {ω : ℝ} (hω : 0 ≤ ω)
    (α β : Fin n → ℝ)
    (hαβ : ∀ i k : Fin n, (i : ℕ) + r ≤ (k : ℕ) → α k ≤ β i + ω)
    (hβα : ∀ i k : Fin n, (i : ℕ) + r ≤ (k : ℕ) → β k ≤ α i + ω)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ 1)
    (hg_mono : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    |(∑ i : Fin n, g (α i)) / (n : ℝ) - (∑ i : Fin n, g (β i)) / (n : ℝ)| ≤
      (r : ℝ) / (n : ℝ) + L * ω := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hOneWay (u v : Fin n → ℝ)
      (huv : ∀ i k : Fin n, (i : ℕ) + r ≤ (k : ℕ) → u k ≤ v i + ω) :
      (∑ i : Fin n, g (u i)) / (n : ℝ) - (∑ i : Fin n, g (v i)) / (n : ℝ) ≤
        (r : ℝ) / (n : ℝ) + L * ω := by
    rw [← sub_div, div_le_iff₀ hn_pos]
    let sLt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r
    let sGe : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ (i : ℕ)
    have hsplit : ∑ i : Fin n, g (u i) =
        (∑ i ∈ sLt, g (u i)) + (∑ i ∈ sGe, g (u i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
      congr 1
      refine Finset.sum_congr (by ext i; simp [sGe, not_lt]) fun _ _ ↦ rfl
    have hhead : (∑ i ∈ sLt, g (u i)) ≤ (r : ℝ) := by
      calc ∑ i ∈ sLt, g (u i)
          ≤ ∑ _i ∈ sLt, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hg_le _
        _ = (sLt.card : ℝ) := by simp
        _ ≤ (r : ℝ) := by
            have hcard : sLt.card ≤ r := by
              let ι : sLt → Fin r := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
              have hinj : Function.Injective ι := fun ⟨⟨a, ha'⟩, ha⟩ ⟨⟨b, hb'⟩, hb⟩ h ↦
                Subtype.ext (Fin.ext (by
                  have hval : (ι ⟨⟨a, ha'⟩, ha⟩).1 = (ι ⟨⟨b, hb'⟩, hb⟩).1 :=
                    congrArg Fin.val h
                  exact hval))
              calc sLt.card = Fintype.card sLt := (Fintype.card_coe sLt).symm
                _ ≤ Fintype.card (Fin r) := Fintype.card_le_of_injective ι hinj
                _ = r := Fintype.card_fin r
            exact_mod_cast hcard
    have htail : (∑ i ∈ sGe, g (u i)) ≤ ∑ j : Fin n, (g (v j) + L * ω) := by
      let f : sGe → Fin n := fun i ↦ ⟨(i.1 : ℕ) - r, by omega⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨i, hin⟩, hi⟩ ⟨⟨j, hjn⟩, hj⟩ hij
        have hri : r ≤ i := (Finset.mem_filter.mp hi).2
        have hrj : r ≤ j := (Finset.mem_filter.mp hj).2
        have hval : i - r = j - r := congrArg Fin.val hij
        refine Subtype.ext (Fin.ext ?_)
        change i = j
        omega
      calc ∑ i ∈ sGe, g (u i)
          = ∑ i : sGe, g (u i.1) := (Finset.sum_coe_sort sGe fun i ↦ g (u i)).symm
        _ ≤ ∑ i : sGe, (g (v (f i)) + L * ω) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hri : r ≤ (i.1 : ℕ) := (Finset.mem_filter.mp i.2).2
            have hk : (f i : ℕ) + r ≤ (i.1 : ℕ) := by dsimp [f]; omega
            have hmono : g (u i.1) ≤ g (v (f i) + ω) := hg_mono (huv (f i) i.1 hk)
            have hdiff : g (v (f i) + ω) - g (v (f i)) ≤ L * ω := by
              have hlip := hg_lip (v (f i) + ω) (v (f i))
              rw [add_sub_cancel_left, abs_of_nonneg hω] at hlip
              exact (le_abs_self _).trans hlip
            linarith
        _ = ∑ j ∈ (Finset.univ : Finset sGe).image f, (g (v j) + L * ω) :=
            (Finset.sum_image (f := fun j ↦ g (v j) + L * ω)
              fun x _ y _ h ↦ hf_inj h).symm
        _ ≤ ∑ j : Fin n, (g (v j) + L * ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              add_nonneg (hg_nonneg _) (mul_nonneg hL hω)
    have hsum_add : ∑ i : Fin n, (g (v i) + L * ω) =
        (∑ i : Fin n, g (v i)) + (n : ℝ) * (L * ω) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hgoal : (∑ i : Fin n, g (u i)) - (∑ i : Fin n, g (v i)) ≤
        (r : ℝ) + (n : ℝ) * (L * ω) := by linarith
    have hrhs : ((r : ℝ) / (n : ℝ) + L * ω) * (n : ℝ) = (r : ℝ) + (n : ℝ) * (L * ω) := by
      field_simp [hn_pos.ne']
    rw [hrhs]
    exact hgoal
  exact abs_sub_le_iff.mpr ⟨hOneWay α β hαβ, hOneWay β α hβα⟩

/-- Quantitative variation bound for any monotone `[0, 1]`-valued `L`-Lipschitz function on
decreasing singular values under rank-`r` plus norm-`ω` perturbation. -/
theorem abs_svMean_sub_le_of_monotone_lipschitz {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n)
    {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜} {r : ℕ} {ω : ℝ}
    (hEq : A = B + R + N_mat) (hR : R.rank ≤ r) (hN : ‖N_mat‖ ≤ ω)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ 1)
    (hg_mono : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    |svMean g A - svMean g B| ≤ (r : ℝ) / (n : ℝ) + L * ω := by
  have hω : 0 ≤ ω := (norm_nonneg N_mat).trans hN
  have svMean_eq (M : Matrix (Fin n) (Fin n) 𝕜) :
      svMean g M = (∑ i : Fin n, g (M.toEuclideanLin.singularValues i)) / (n : ℝ) := by
    rw [svMean_def]
    congr 1
    · exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ by simp
    · rw [Fintype.card_fin]
  rw [svMean_eq A, svMean_eq B]
  have hEq' : B = A + (-R) + (-N_mat) := by rw [hEq]; abel
  have hR' : (-R).rank ≤ r := by simpa [Matrix.rank_neg] using hR
  have hN' : ‖-N_mat‖ ≤ ω := by simpa [norm_neg] using hN
  refine abs_mean_sub_le_of_interlacing hn hω
    (fun i : Fin n ↦ A.toEuclideanLin.singularValues i)
    (fun i : Fin n ↦ B.toEuclideanLin.singularValues i)
    (fun i k hk ↦ ?_) (fun i k hk ↦ ?_) hg_nonneg hg_le hg_mono hL hg_lip
  · let m := (k : ℕ) - r
    have hmk : (k : ℕ) = m + r := (Nat.sub_add_cancel (by omega)).symm
    have him : (i : ℕ) ≤ m := by dsimp [m]; omega
    rw [hmk]
    exact (singularValues_add_rank_le hEq hR hN m).trans
      (add_le_add (B.toEuclideanLin.singularValues_antitone him) le_rfl)
  · let m := (k : ℕ) - r
    have hmk : (k : ℕ) = m + r := (Nat.sub_add_cancel (by omega)).symm
    have him : (i : ℕ) ≤ m := by dsimp [m]; omega
    rw [hmk]
    exact (singularValues_add_rank_le hEq' hR' hN' m).trans
      (add_le_add (A.toEuclideanLin.singularValues_antitone him) le_rfl)

/-- Quantitative variation bound for any monotone `[0, 1]`-valued `L`-Lipschitz function on
Hermitian eigenvalues under rank-`r` plus norm-`ω` Hermitian perturbation. -/
theorem abs_eigMean_sub_le_of_monotone_lipschitz {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ} (hn : 0 < n)
    {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hN_herm : N_mat.IsHermitian)
    {r : ℕ} {ω : ℝ} (hEq : A = B + R + N_mat) (hR : R.rank ≤ r) (hN : ‖N_mat‖ ≤ ω)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ 1)
    (hg_mono : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    |eigMean (fun z : ℂ ↦ g z.re) A - eigMean (fun z : ℂ ↦ g z.re) B| ≤
      (r : ℝ) / (n : ℝ) + L * ω := by
  have hω : 0 ≤ ω := (norm_nonneg N_mat).trans hN
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have eigMean_eq (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) :
      eigMean (fun z : ℂ ↦ g z.re) M = (∑ i : Fin n, g (hM.eigenvalues₀ (e i))) / (n : ℝ) := by
    rw [eigMean_def, eigenvalueMultiset_isHermitian_eigenvalues₀ hM]
    congr 1
    · rw [Multiset.map_map, Function.comp_def]
      have huniv : Finset.univ.val = Finset.univ.val.map e := by
        rw [← Finset.image_val_of_injOn (fun _ _ _ _ h ↦ e.injective h),
          Finset.image_univ_of_surjective e.surjective]
      conv_lhs => rw [huniv, Multiset.map_map]
      simp [Finset.sum_eq_multiset_sum]
    · rw [Fintype.card_fin]
  rw [eigMean_eq A hA, eigMean_eq B hB]
  have hEq' : B = A + (-R) + (-N_mat) := by rw [hEq]; abel
  have hR' : (-R).rank ≤ r := by simpa [Matrix.rank_neg] using hR
  have hN' : ‖-N_mat‖ ≤ ω := by simpa [norm_neg] using hN
  refine abs_mean_sub_le_of_interlacing hn hω
    (fun i : Fin n ↦ hA.eigenvalues₀ (e i)) (fun i : Fin n ↦ hB.eigenvalues₀ (e i))
    (fun i k hk ↦ hA.eigenvalues₀_add_rank_le hB hN_herm hEq hR hN (by simpa [e] using hk))
    (fun i k hk ↦ hB.eigenvalues₀_add_rank_le hA hN_herm.neg hEq' hR' hN' (by simpa [e] using hk))
    hg_nonneg hg_le hg_mono hL hg_lip

private lemma sum_fin_sub_succ (f : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k : Fin m, (f (k.1 + 1) - f k.1) = f m - f 0
  | 0 => by simp
  | m + 1 => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_sub_succ f m
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith

/-- Every `F : C_c(ℝ, ℝ)` can be uniformly approximated on all of `ℝ` within `ε > 0` by a finite
linear combination of `unitRamp` functions. -/
private lemma exists_sum_unitRamp_approx (F : C_c(ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (a b : Fin m → ℝ),
      (∀ k, a k < b k) ∧
      ∀ x : ℝ, |F x - ∑ k : Fin m, c k * unitRamp (a k) (b k) x| ≤ ε := by
  obtain ⟨K, hK_comp, hK_supp⟩ := exists_compact_iff_hasCompactSupport.mpr F.hasCompactSupport
  obtain ⟨R, hR_pos, hK_sub⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ Set.Ioo (-R) R := by
    obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_ball 0
    refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
    have hx' := Metric.mem_ball.mp (hR₀ hx)
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hx'
    exact ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
  have hF_out {x : ℝ} (hx : x ∉ Set.Ioo (-R) R) : F x = 0 :=
    hK_supp x fun hmem ↦ hx (hK_sub hmem)
  have hF_negR : F (-R) = 0 := hF_out (by simp)
  have hF_posR : F R = 0 := hF_out (by simp)
  have hunif : UniformContinuousOn F (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous F.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * R / δ)
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
    rw [hm0', Nat.cast_zero] at hm
    have hpos : 0 < 2 * R / δ := by positivity
    linarith
  let step : ℝ := 2 * R / (m : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hm
    linarith
  let node : ℕ → ℝ := fun k ↦ -R + (k : ℝ) * step
  have hnode_lt (k : ℕ) : node k < node (k + 1) := by
    dsimp [node]; push_cast; linarith
  have hnode_last : node m = R := by
    dsimp [node, step]
    field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
    ring
  let coeff : Fin m → ℝ := fun k ↦ F (node (k.1 + 1)) - F (node k.1)
  let leftEnd : Fin m → ℝ := fun k ↦ node k.1
  let rightEnd : Fin m → ℝ := fun k ↦ node (k.1 + 1)
  refine ⟨m, coeff, leftEnd, rightEnd, fun k ↦ hnode_lt k.1, fun x ↦ ?_⟩
  let G := fun y ↦ ∑ k : Fin m, coeff k * unitRamp (leftEnd k) (rightEnd k) y
  change |F x - G x| ≤ ε
  by_cases hx_lo : x ≤ -R
  · have hFx : F x = 0 := hF_out (fun h ↦ by linarith [h.1])
    have hGx : G x = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hx_le : x ≤ leftEnd k := by
        dsimp [leftEnd, node]
        linarith [mul_nonneg (Nat.cast_nonneg k.1) hstep_pos.le]
      rw [unitRamp_eq_zero_of_le (hnode_lt k.1) hx_le, mul_zero]
    rw [hFx, hGx, sub_zero, abs_zero]; exact hε.le
  · by_cases hx_hi : R ≤ x
    · have hFx : F x = 0 := hF_out (fun h ↦ by linarith [h.2])
      have hGx : G x = 0 := by
        have huniv : G x = ∑ k : Fin m, coeff k := Finset.sum_congr rfl fun k _ ↦ by
          have hk_le : rightEnd k ≤ x := by
            dsimp [rightEnd, node]
            have hle : (k.1 + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast k.isLt
            calc -R + ((k.1 + 1 : ℕ) : ℝ) * step
                = -R + (k.1 + 1 : ℝ) * step := by push_cast; rfl
              _ ≤ -R + (m : ℝ) * step := by gcongr
              _ = node m := by rfl
              _ = R := hnode_last
              _ ≤ x := hx_hi
          rw [unitRamp_eq_one_of_ge (hnode_lt k.1) hk_le, mul_one]
        rw [huniv]
        have htele : ∑ k : Fin m, (F (node (k.1 + 1)) - F (node k.1)) = F (node m) - F (node 0) :=
          sum_fin_sub_succ (fun k ↦ F (node k)) m
        rw [show (∑ k : Fin m, coeff k) = ∑ k : Fin m, (F (node (k.1 + 1)) - F (node k.1)) from
          rfl, htele, hnode_last]
        have hn0 : node 0 = -R := by simp [node]
        rw [hn0, hF_posR, hF_negR, sub_self]
      rw [hFx, hGx, sub_zero, abs_zero]; exact hε.le
    · push Not at hx_lo hx_hi
      have hx_Icc : x ∈ Set.Icc (-R) R := ⟨hx_lo.le, hx_hi.le⟩
      have hex_j : ∃ j : Fin m, node j.1 ≤ x ∧ x ≤ node (j.1 + 1) := by
        let S : Finset (Fin m) := Finset.univ.filter fun j ↦ x ≤ node (j.1 + 1)
        have hS : S.Nonempty := ⟨⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change x ≤ node (m - 1 + 1)
            rw [Nat.sub_add_cancel hm_pos, hnode_last]; exact hx_hi.le⟩⟩
        obtain ⟨j, hj_mem, hj_min⟩ := S.exists_min_image Fin.val hS
        have hj_hi : x ≤ node (j.1 + 1) := (Finset.mem_filter.mp hj_mem).2
        have hj_lo : node j.1 ≤ x := by
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · simp only [node, hj0, Nat.cast_zero, zero_mul, add_zero]; exact hx_lo.le
          · let j' : Fin m := ⟨j.1 - 1, by omega⟩
            have hj'_lt : j'.1 < j.1 := by dsimp [j']; omega
            by_contra! hlt
            have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [show j'.1 + 1 = j.1 by dsimp [j']; omega]; exact hlt.le⟩
            have := hj_min j' hj'_mem
            omega
        exact ⟨j, hj_lo, hj_hi⟩
      obtain ⟨j, hj_lo, hj_hi⟩ := hex_j
      have hG_eq : G x = F (node j.1) + coeff j * unitRamp (leftEnd j) (rightEnd j) x := by
        let sLt : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.1 < j.1
        let sLe : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.1 ≤ j.1
        let sGt : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ j.1 < k.1
        have hsplit : ∑ k : Fin m, coeff k * unitRamp (leftEnd k) (rightEnd k) x =
            (∑ k ∈ sLt, coeff k * unitRamp (leftEnd k) (rightEnd k) x) +
            coeff j * unitRamp (leftEnd j) (rightEnd j) x +
            (∑ k ∈ sGt, coeff k * unitRamp (leftEnd k) (rightEnd k) x) := by
          have hpart1 : ∑ k : Fin m, coeff k * unitRamp (leftEnd k) (rightEnd k) x =
              (∑ k ∈ sLe, coeff k * unitRamp (leftEnd k) (rightEnd k) x) +
              (∑ k ∈ sGt, coeff k * unitRamp (leftEnd k) (rightEnd k) x) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.1 ≤ j.1)]
            congr 1; refine Finset.sum_congr (by ext k; simp [sGt, not_le]) fun _ _ ↦ rfl
          rw [hpart1]
          have hpart2 : (∑ k ∈ sLe, coeff k * unitRamp (leftEnd k) (rightEnd k) x) =
              (∑ k ∈ sLt, coeff k * unitRamp (leftEnd k) (rightEnd k) x) +
              coeff j * unitRamp (leftEnd j) (rightEnd j) x := by
            have hle_eq : sLe = insert j sLt := by
              ext k; simp only [sLe, sLt, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · intro h; rcases eq_or_lt_of_le h with h' | h'
                · left; exact Fin.ext h'
                · right; exact h'
              · rintro (rfl | h)
                · exact le_rfl
                · exact h.le
            rw [hle_eq, Finset.sum_insert (by simp [sLt]), add_comm]
          rw [hpart2]
        have hlt_sum : ∑ k ∈ sLt, coeff k * unitRamp (leftEnd k) (rightEnd k) x = F (node j.1) := by
          have hcongr : ∑ k ∈ sLt, coeff k * unitRamp (leftEnd k) (rightEnd k) x =
              ∑ k ∈ sLt, coeff k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hklt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
            have hr_le : rightEnd k ≤ x := by
              have hle : (k.1 + 1 : ℕ) ≤ j.1 := hklt
              have hn_le : node (k.1 + 1) ≤ node j.1 := by dsimp [node]; gcongr
              exact hn_le.trans hj_lo
            rw [unitRamp_eq_one_of_ge (hnode_lt k.1) hr_le, mul_one]
          let e : sLt ≃ Fin j.1 :=
            { toFun := fun k ↦ ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩
              invFun := fun k ↦ ⟨⟨k.1, k.isLt.trans j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
              left_inv := fun k ↦ Subtype.ext (Fin.ext rfl)
              right_inv := fun k ↦ Fin.ext rfl }
          have h1 : ∑ k ∈ sLt, coeff k = ∑ k : Fin j.1, coeff ⟨k.1, k.isLt.trans j.isLt⟩ := by
            rw [← Finset.sum_coe_sort sLt coeff]
            exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
          have h2 : ∑ k : Fin j.1, coeff ⟨k.1, k.isLt.trans j.isLt⟩ =
              F (node j.1) - F (node 0) :=
            sum_fin_sub_succ (fun k ↦ F (node k)) j.1
          have hn0 : F (node 0) = 0 := by simp [node, hF_negR]
          rw [hcongr, h1, h2, hn0, sub_zero]
        have hgt_sum : ∑ k ∈ sGt, coeff k * unitRamp (leftEnd k) (rightEnd k) x = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkgt : j.1 < k.1 := (Finset.mem_filter.mp hk).2
            have hl_ge : x ≤ leftEnd k := by
              have hle : j.1 + 1 ≤ k.1 := hkgt
              have hn_le : node (j.1 + 1) ≤ node k.1 := by dsimp [node]; gcongr
              exact hj_hi.trans hn_le
            rw [unitRamp_eq_zero_of_le (hnode_lt k.1) hl_ge, mul_zero]
        change ∑ k : Fin m, coeff k * unitRamp (leftEnd k) (rightEnd k) x = _
        rw [hsplit, hlt_sum, hgt_sum, add_zero]
      have hlam_nonneg : 0 ≤ unitRamp (leftEnd j) (rightEnd j) x := unitRamp_nonneg _ _ _
      have hlam_le_one : unitRamp (leftEnd j) (rightEnd j) x ≤ 1 := unitRamp_le_one _ _ _
      have hj_Icc : node j.1 ∈ Set.Icc (-R) R := by
        refine ⟨?_, ?_⟩
        · dsimp [node]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hstep_pos.le]
        · exact hj_lo.trans hx_hi.le
      have hj1_Icc : node (j.1 + 1) ∈ Set.Icc (-R) R := by
        refine ⟨hx_lo.le.trans hj_hi, ?_⟩
        dsimp [node]
        have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
        calc -R + ((j.1 + 1 : ℕ) : ℝ) * step
            ≤ -R + (m : ℝ) * step := by gcongr
          _ = R := hnode_last
      have hd1 : dist x (node j.1) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_lo)]
        have : node (j.1 + 1) - node j.1 = step := by dsimp [node]; push_cast; ring
        linarith
      have hd2 : dist x (node (j.1 + 1)) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hj_hi)]
        have : node (j.1 + 1) - node j.1 = step := by dsimp [node]; push_cast; ring
        linarith
      have hf1 : |F x - F (node j.1)| < ε := by
        simpa [Real.dist_eq] using hδ x hx_Icc (node j.1) hj_Icc hd1
      have hf2 : |F x - F (node (j.1 + 1))| < ε := by
        simpa [Real.dist_eq] using hδ x hx_Icc (node (j.1 + 1)) hj1_Icc hd2
      set lam := unitRamp (leftEnd j) (rightEnd j) x
      have hdiff_eq : F x - G x =
          (1 - lam) * (F x - F (node j.1)) + lam * (F x - F (node (j.1 + 1))) := by
        rw [hG_eq]; dsimp [coeff, lam]; ring
      rw [hdiff_eq]
      calc |(1 - lam) * (F x - F (node j.1)) + lam * (F x - F (node (j.1 + 1)))|
          ≤ |(1 - lam) * (F x - F (node j.1))| + |lam * (F x - F (node (j.1 + 1)))| :=
            abs_add_le _ _
        _ = (1 - lam) * |F x - F (node j.1)| + lam * |F x - F (node (j.1 + 1))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam_le_one),
              abs_of_nonneg hlam_nonneg]
        _ ≤ (1 - lam) * ε + lam * ε :=
            add_le_add (mul_le_mul_of_nonneg_left hf1.le (sub_nonneg.mpr hlam_le_one))
              (mul_le_mul_of_nonneg_left hf2.le hlam_nonneg)
        _ = ε := by ring

/-- Test-average stability for `svMean` under rank-`r` plus norm-`ω` perturbation:
for every `F : C_c(ℝ, ℝ)` and `ε > 0`, there exist `M_F, L_F ≥ 0` such that
`|svMean F A - svMean F B| ≤ ε + M_F * (r / n) + L_F * ω`. -/
theorem abs_svMean_sub_le_of_rank_le {𝕜 : Type*} [RCLike 𝕜] (F : C_c(ℝ, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M_F L_F : ℝ, 0 ≤ M_F ∧ 0 ≤ L_F ∧
      ∀ {n r : ℕ} {ω : ℝ} {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜},
        0 < n → A = B + R + N_mat → R.rank ≤ r → ‖N_mat‖ ≤ ω →
        |svMean F A - svMean F B| ≤ ε + M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
  obtain ⟨m, c, a, b, hab, happrox⟩ := exists_sum_unitRamp_approx F (half_pos hε)
  let M_F : ℝ := ∑ k : Fin m, |c k|
  let L_F : ℝ := ∑ k : Fin m, |c k| / (b k - a k)
  refine ⟨M_F, L_F, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (sub_pos.mpr (hab k)).le, ?_⟩
  intro n r ω A B R N_mat hn hEq hR hN
  let G : ℝ → ℝ := ∑ k : Fin m, fun x ↦ c k * unitRamp (a k) (b k) x
  have hAG : |svMean F A - svMean G A| ≤ ε / 2 :=
    abs_svMean_sub_le F G (half_pos hε).le (fun t _ ↦ by simpa [G] using happrox t) A
  have hBG : |svMean F B - svMean G B| ≤ ε / 2 :=
    abs_svMean_sub_le F G (half_pos hε).le (fun t _ ↦ by simpa [G] using happrox t) B
  have hsvG (M : Matrix (Fin n) (Fin n) 𝕜) :
      svMean G M = ∑ k : Fin m, c k * svMean (unitRamp (a k) (b k)) M := by
    simp only [G, svMean_def, Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  have hG_diff : |svMean G A - svMean G B| ≤ M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
    rw [hsvG A, hsvG B, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin m, (c k * svMean (unitRamp (a k) (b k)) A -
            c k * svMean (unitRamp (a k) (b k)) B)|
        ≤ ∑ k : Fin m, |c k * svMean (unitRamp (a k) (b k)) A -
            c k * svMean (unitRamp (a k) (b k)) B| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m, |c k| * |svMean (unitRamp (a k) (b k)) A -
            svMean (unitRamp (a k) (b k)) B| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_sub, abs_mul]
      _ ≤ ∑ k : Fin m, |c k| * ((r : ℝ) / (n : ℝ) + (b k - a k)⁻¹ * ω) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact abs_svMean_sub_le_of_monotone_lipschitz hn hEq hR hN
              (unitRamp_nonneg (a k) (b k)) (unitRamp_le_one (a k) (b k))
              (unitRamp_monotone (hab k)) (inv_nonneg.mpr (sub_pos.mpr (hab k)).le)
              fun x y ↦ by rw [inv_mul_eq_div]; exact abs_unitRamp_sub_le (hab k) x y
      _ = (∑ k : Fin m, |c k| * ((r : ℝ) / (n : ℝ))) +
            (∑ k : Fin m, (|c k| / (b k - a k)) * ω) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  calc |svMean F A - svMean F B|
      = |(svMean F A - svMean G A) + (svMean G A - svMean G B) - (svMean F B - svMean G B)| := by
          congr 1; ring
    _ ≤ |(svMean F A - svMean G A) + (svMean G A - svMean G B)| +
          |svMean F B - svMean G B| := abs_sub _ _
    _ ≤ (|svMean F A - svMean G A| + |svMean G A - svMean G B|) + |svMean F B - svMean G B| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 2 + (M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω) + ε / 2 := by linarith
    _ = ε + M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by ring

/-- Hermitian test-average stability for `eigMean` under Hermitian rank-`r` plus norm-`ω`
perturbation. -/
theorem abs_eigMean_sub_le_of_rank_le_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] (F : C_c(ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_F L_F : ℝ, 0 ≤ M_F ∧ 0 ≤ L_F ∧
      ∀ {n r : ℕ} {ω : ℝ} {A B R N_mat : Matrix (Fin n) (Fin n) 𝕜},
        0 < n → A.IsHermitian → B.IsHermitian → N_mat.IsHermitian →
        A = B + R + N_mat → R.rank ≤ r → ‖N_mat‖ ≤ ω →
        |eigMean F A - eigMean F B| ≤ ε + M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
  let F_real : C_c(ℝ, ℝ) :=
    ⟨⟨fun x : ℝ ↦ F (x : ℂ), F.continuous.comp Complex.continuous_ofReal⟩,
      F.hasCompactSupport.comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding⟩
  obtain ⟨m, c, a, b, hab, happrox⟩ := exists_sum_unitRamp_approx F_real (half_pos hε)
  let M_F : ℝ := ∑ k : Fin m, |c k|
  let L_F : ℝ := ∑ k : Fin m, |c k| / (b k - a k)
  refine ⟨M_F, L_F, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (sub_pos.mpr (hab k)).le, ?_⟩
  intro n r ω A B R N_mat hn hA hB hN_herm hEq hR hN
  let G : ℂ → ℝ := fun z ↦ ∑ k : Fin m, c k * unitRamp (a k) (b k) z.re
  have eigMean_of_real_bound (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) :
      |eigMean F M - eigMean G M| ≤ ε / 2 := by
    have h1 : eigMean F M = eigMean (fun z : ℂ ↦ F (z.re : ℂ)) M := by
      simp only [eigMean_def, eigenvalueMultiset_isHermitian hM, Multiset.map_map,
        Function.comp_apply, Complex.ofReal_re]
    have h2 : |eigMean (fun z : ℂ ↦ F (z.re : ℂ)) M - eigMean G M| ≤ ε / 2 :=
      abs_eigMean_sub_le _ G (half_pos hε).le (fun z ↦ by
        simpa [F_real, G] using happrox z.re) M
    rwa [← h1] at h2
  have hAG := eigMean_of_real_bound A hA
  have hBG := eigMean_of_real_bound B hB
  have heigG (M : Matrix (Fin n) (Fin n) 𝕜) :
      eigMean G M = ∑ k : Fin m, c k * eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) M := by
    simp only [G, eigMean_def]
    have hsum : ((eigenvalueMultiset M).map
        (fun z ↦ ∑ k : Fin m, c k * unitRamp (a k) (b k) z.re)).sum =
        ∑ k : Fin m, ((eigenvalueMultiset M).map
          (fun z ↦ c k * unitRamp (a k) (b k) z.re)).sum := by
      induction eigenvalueMultiset M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]
    rw [hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsmul : ((eigenvalueMultiset M).map
        (fun z ↦ c k * unitRamp (a k) (b k) z.re)).sum =
        c k * ((eigenvalueMultiset M).map (fun z ↦ unitRamp (a k) (b k) z.re)).sum := by
      induction eigenvalueMultiset M using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
    rw [hsmul, mul_div_assoc]
  have hG_diff : |eigMean G A - eigMean G B| ≤ M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
    rw [heigG A, heigG B, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin m, (c k * eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) A -
            c k * eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) B)|
        ≤ ∑ k : Fin m, |c k * eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) A -
            c k * eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) B| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m, |c k| * |eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) A -
            eigMean (fun z : ℂ ↦ unitRamp (a k) (b k) z.re) B| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_sub, abs_mul]
      _ ≤ ∑ k : Fin m, |c k| * ((r : ℝ) / (n : ℝ) + (b k - a k)⁻¹ * ω) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact abs_eigMean_sub_le_of_monotone_lipschitz hn hA hB hN_herm hEq hR hN
              (unitRamp_nonneg (a k) (b k)) (unitRamp_le_one (a k) (b k))
              (unitRamp_monotone (hab k)) (inv_nonneg.mpr (sub_pos.mpr (hab k)).le)
              fun x y ↦ by rw [inv_mul_eq_div]; exact abs_unitRamp_sub_le (hab k) x y
      _ = (∑ k : Fin m, |c k| * ((r : ℝ) / (n : ℝ))) +
            (∑ k : Fin m, (|c k| / (b k - a k)) * ω) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  calc |eigMean F A - eigMean F B|
      = |(eigMean F A - eigMean G A) + (eigMean G A - eigMean G B) -
          (eigMean F B - eigMean G B)| := by congr 1; ring
    _ ≤ |(eigMean F A - eigMean G A) + (eigMean G A - eigMean G B)| +
          |eigMean F B - eigMean G B| := abs_sub _ _
    _ ≤ (|eigMean F A - eigMean G A| + |eigMean G A - eigMean G B|) +
          |eigMean F B - eigMean G B| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 2 + (M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω) + ε / 2 := by linarith
    _ = ε + M_F * ((r : ℝ) / (n : ℝ)) + L_F * ω := by ring

end RampApprox

/-! ### 3. Integral Stability and the Spectral Approximation Theorem -/

section ApproxTheorem

/-- If `h_m → h₀` in measure on `K` (`μ K < ∞`) and `Φ : ℂ → ℝ` is bounded and continuous,
then `∫_K Φ(h_m x) ∂μ → ∫_K Φ(h₀ x) ∂μ`. -/
private lemma tendsto_integral_comp_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hKtop : μ K < ⊤)
    {h : ℕ → Ω → ℂ} {h₀ : Ω → ℂ}
    (hm : ∀ᶠ m in atTop, AEStronglyMeasurable (h m) (μ.restrict K))
    (htend : TendstoInMeasure (μ.restrict K) h atTop h₀)
    (Φ : ℂ → ℝ) (hΦ_cont : Continuous Φ) {C : ℝ} (hΦ_bd : ∀ z, |Φ z| ≤ C) :
    Tendsto (fun m ↦ ∫ x in K, Φ (h m x) ∂μ) atTop (𝓝 (∫ x in K, Φ (h₀ x) ∂μ)) := by
  have hfin : Fact (μ K < ⊤) := ⟨hKtop⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    TendstoInMeasure.exists_seq_tendsto_ae fun ε hε ↦ (htend ε hε).comp hns
  have hsub_tend : Tendsto (fun k ↦ ns (ms k)) atTop atTop :=
    hns.comp hms_mono.tendsto_atTop
  have hsub_meas : ∀ᶠ k in atTop,
      AEStronglyMeasurable (fun x ↦ Φ (h (ns (ms k)) x)) (μ.restrict K) :=
    (hm.filter_mono hsub_tend).mono fun _ hm' ↦ hΦ_cont.comp_aestronglyMeasurable hm'
  obtain ⟨k₀, hk₀⟩ := hsub_meas.exists_forall_of_atTop
  let ms' : ℕ → ℕ := fun k ↦ ms (k + k₀)
  refine ⟨ms', ?_⟩
  have hlim : Tendsto (fun k ↦ ∫ x in K, Φ (h (ns (ms' k)) x) ∂μ) atTop
      (𝓝 (∫ x in K, Φ (h₀ x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)) (integrable_const C)
      (fun k ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hΦ_bd (h (ns (ms' k)) x)) ?_
    filter_upwards [hms_ae] with x hx
    exact (hΦ_cont.continuousAt.tendsto.comp hx).comp (tendsto_add_atTop_nat k₀)
  exact hlim

/-- **Singular-value approximation theorem**:
if `{B_{N,m}}` is an a.c.s. for `{A_N}`, `{B_{N,m}} ~_σ (h_m, K)` for large `m`, and `h_m → h`
in measure on `K`, then `{A_N} ~_σ (h, K)`. -/
theorem hasSingularValueDistrib_of_isACS {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {h : ℕ → Ω → ℂ} {h₀ : Ω → ℂ}
    (hacs : IsACS d B A)
    (hdist : ∀ᶠ m in atTop, HasSingularValueDistrib μ K d (B m) (h m))
    (hm₀ : AEStronglyMeasurable h₀ (μ.restrict K))
    (htend : TendstoInMeasure (μ.restrict K) h atTop h₀) :
    HasSingularValueDistrib μ K d A h₀ := by
  obtain ⟨m_ev, hm_ev⟩ := hdist.exists
  have hK0 : 0 < μ K := hm_ev.1
  have hKtop : μ K < ⊤ := hm_ev.2.1
  refine ⟨hK0, hKtop, hm₀, fun F ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Φ : ℂ → ℝ := fun z ↦ F ‖z‖
  have hΦ_cont : Continuous Φ := F.continuous.comp continuous_norm
  let C_F : ℝ := ‖F.toBoundedContinuousFunction‖
  have hΦ_bd : ∀ z, |Φ z| ≤ C_F := fun z ↦ by
    simpa [Φ, Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm ‖z‖
  have hm_meas : ∀ᶠ m in atTop, AEStronglyMeasurable (h m) (μ.restrict K) :=
    hdist.mono fun _ hB ↦ hB.2.2.1
  have hint_conv := tendsto_integral_comp_of_tendstoInMeasure hKtop hm_meas htend Φ hΦ_cont hΦ_bd
  have hlim_conv : Tendsto (fun m ↦ (μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ) atTop
      (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F ‖h₀ x‖ ∂μ)) :=
    tendsto_const_nhds.mul hint_conv
  obtain ⟨M_F, L_F, hM_F, hL_F, hpert⟩ :=
    abs_svMean_sub_le_of_rank_le (𝕜 := 𝕜) F (by positivity : 0 < ε / 6)
  rcases hacs with ⟨c, ω, hc, hω, hB_ev⟩
  have hm_all : ∀ᶠ m in atTop,
      HasSingularValueDistrib μ K d (B m) (h m) ∧
      (∃ n_m, ∀ N > n_m, ∃ R N_mat, A N = B m N + R + N_mat ∧
        (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m) ∧
      M_F * c m < ε / 6 ∧ L_F * ω m < ε / 6 ∧
      dist ((μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ)
        ((μ.real K)⁻¹ * ∫ x in K, F ‖h₀ x‖ ∂μ) < ε / 6 := by
    have hc_ev : ∀ᶠ m in atTop, dist (M_F * c m) (0 : ℝ) < ε / 6 :=
      ((tendsto_const_nhds (x := M_F)).mul hc).eventually (by
        rw [mul_zero]; exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 6))
    have hω_ev : ∀ᶠ m in atTop, dist (L_F * ω m) (0 : ℝ) < ε / 6 :=
      ((tendsto_const_nhds (x := L_F)).mul hω).eventually (by
        rw [mul_zero]; exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 6))
    have hl_ev : ∀ᶠ m in atTop,
        dist ((μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ)
          ((μ.real K)⁻¹ * ∫ x in K, F ‖h₀ x‖ ∂μ) < ε / 6 :=
      hlim_conv.eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hdist, hB_ev, hc_ev, hω_ev, hl_ev] with m hm hmB hcm hωm hlm
    refine ⟨hm, hmB, ?_, ?_, hlm⟩
    · simp only [Real.dist_eq, sub_zero] at hcm
      exact (le_abs_self _).trans_lt hcm
    · simp only [Real.dist_eq, sub_zero] at hωm
      exact (le_abs_self _).trans_lt hωm
  obtain ⟨m, hm_dist, ⟨n_m, hN_split⟩, hm_c, hm_ω, hm_int⟩ := hm_all.exists
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hm_dist.2.2.2 F) (ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (hd.eventually_gt_atTop 0).exists_forall_of_atTop
  refine ⟨max (n_m + 1) (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_gt : n_m < N := by omega
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂' : 0 < d N := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hN_split N hN_gt
  have hsv_diff := hpert hN₂' hEq (le_refl R.rank) (le_refl ‖N_mat‖)
  have hM_term : M_F * ((R.rank : ℝ) / (d N : ℝ)) ≤ M_F * c m := by
    refine mul_le_mul_of_nonneg_left ?_ hM_F
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN₂')).mpr (by simpa [mul_comm] using hR)
  have hL_term : L_F * ‖N_mat‖ ≤ L_F * ω m := mul_le_mul_of_nonneg_left hN_op hL_F
  have hBm_diff := hN₁ N hN₁'
  rw [Real.dist_eq] at hBm_diff hm_int ⊢
  have htri : |svMean F (A N) - (μ.real K)⁻¹ * ∫ x in K, F ‖h₀ x‖ ∂μ| ≤
      |svMean F (A N) - svMean F (B m N)| +
        (|svMean F (B m N) - (μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ| +
          |(μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ -
            (μ.real K)⁻¹ * ∫ x in K, F ‖h₀ x‖ ∂μ|) :=
    (abs_sub_le _ (svMean F (B m N)) _).trans
      (add_le_add le_rfl (abs_sub_le _ ((μ.real K)⁻¹ * ∫ x in K, F ‖h m x‖ ∂μ) _))
  linarith

/-- **Hermitian eigenvalue approximation theorem**:
if `{B_{N,m}}` is a Hermitian a.c.s. for `{A_N}`, `{B_{N,m}} ~_λ (h_m, K)` for large `m`, and
`h_m → h` in measure on `K`, then `{A_N} ~_λ (h, K)`. -/
theorem hasEigenvalueDistrib_of_isHermitianACS {𝕜 Ω : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {h : ℕ → Ω → ℂ} {h₀ : Ω → ℂ}
    (hacs : IsHermitianACS d B A)
    (hdist : ∀ᶠ m in atTop, HasEigenvalueDistrib μ K d (B m) (h m))
    (hm₀ : AEStronglyMeasurable h₀ (μ.restrict K))
    (htend : TendstoInMeasure (μ.restrict K) h atTop h₀) :
    HasEigenvalueDistrib μ K d A h₀ := by
  obtain ⟨m_ev, hm_ev⟩ := hdist.exists
  have hK0 : 0 < μ K := hm_ev.1
  have hKtop : μ K < ⊤ := hm_ev.2.1
  refine ⟨hK0, hKtop, hm₀, fun F ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_F : ℝ := ‖F.toBoundedContinuousFunction‖
  have hF_bd : ∀ z, |F z| ≤ C_F := fun z ↦ by
    simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm z
  have hm_meas : ∀ᶠ m in atTop, AEStronglyMeasurable (h m) (μ.restrict K) :=
    hdist.mono fun _ hB ↦ hB.2.2.1
  have hint_conv :=
    tendsto_integral_comp_of_tendstoInMeasure hKtop hm_meas htend F F.continuous hF_bd
  have hlim_conv : Tendsto (fun m ↦ (μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ) atTop
      (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F (h₀ x) ∂μ)) :=
    tendsto_const_nhds.mul hint_conv
  obtain ⟨M_F, L_F, hM_F, hL_F, hpert⟩ :=
    abs_eigMean_sub_le_of_rank_le_of_isHermitian (𝕜 := 𝕜) F (by positivity : 0 < ε / 6)
  rcases hacs with ⟨c, ω, hc, hω, hB_ev⟩
  have hm_all : ∀ᶠ m in atTop,
      HasEigenvalueDistrib μ K d (B m) (h m) ∧
      (∃ n_m, ∀ N > n_m, ∃ R N_mat,
        (A N).IsHermitian ∧ (B m N).IsHermitian ∧ R.IsHermitian ∧ N_mat.IsHermitian ∧
        A N = B m N + R + N_mat ∧ (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m) ∧
      M_F * c m < ε / 6 ∧ L_F * ω m < ε / 6 ∧
      dist ((μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ)
        ((μ.real K)⁻¹ * ∫ x in K, F (h₀ x) ∂μ) < ε / 6 := by
    have hc_ev : ∀ᶠ m in atTop, dist (M_F * c m) (0 : ℝ) < ε / 6 :=
      ((tendsto_const_nhds (x := M_F)).mul hc).eventually (by
        rw [mul_zero]; exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 6))
    have hω_ev : ∀ᶠ m in atTop, dist (L_F * ω m) (0 : ℝ) < ε / 6 :=
      ((tendsto_const_nhds (x := L_F)).mul hω).eventually (by
        rw [mul_zero]; exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 6))
    have hl_ev : ∀ᶠ m in atTop,
        dist ((μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ)
          ((μ.real K)⁻¹ * ∫ x in K, F (h₀ x) ∂μ) < ε / 6 :=
      hlim_conv.eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hdist, hB_ev, hc_ev, hω_ev, hl_ev] with m hm hmB hcm hωm hlm
    refine ⟨hm, hmB, ?_, ?_, hlm⟩
    · simp only [Real.dist_eq, sub_zero] at hcm
      exact (le_abs_self _).trans_lt hcm
    · simp only [Real.dist_eq, sub_zero] at hωm
      exact (le_abs_self _).trans_lt hωm
  obtain ⟨m, hm_dist, ⟨n_m, hN_split⟩, hm_c, hm_ω, hm_int⟩ := hm_all.exists
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hm_dist.2.2.2 F) (ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (hd.eventually_gt_atTop 0).exists_forall_of_atTop
  refine ⟨max (n_m + 1) (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_gt : n_m < N := by omega
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂' : 0 < d N := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨R, N_mat, hAh, hBh, _, hNh, hEq, hR, hN_op⟩ := hN_split N hN_gt
  have heig_diff := hpert hN₂' hAh hBh hNh hEq (le_refl R.rank) (le_refl ‖N_mat‖)
  have hM_term : M_F * ((R.rank : ℝ) / (d N : ℝ)) ≤ M_F * c m := by
    refine mul_le_mul_of_nonneg_left ?_ hM_F
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN₂')).mpr (by simpa [mul_comm] using hR)
  have hL_term : L_F * ‖N_mat‖ ≤ L_F * ω m := mul_le_mul_of_nonneg_left hN_op hL_F
  have hBm_diff := hN₁ N hN₁'
  rw [Real.dist_eq] at hBm_diff hm_int ⊢
  have htri : |eigMean F (A N) - (μ.real K)⁻¹ * ∫ x in K, F (h₀ x) ∂μ| ≤
      |eigMean F (A N) - eigMean F (B m N)| +
        (|eigMean F (B m N) - (μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ| +
          |(μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ -
            (μ.real K)⁻¹ * ∫ x in K, F (h₀ x) ∂μ|) :=
    (abs_sub_le _ (eigMean F (B m N)) _).trans
      (add_le_add le_rfl (abs_sub_le _ ((μ.real K)⁻¹ * ∫ x in K, F (h m x) ∂μ) _))
  linarith

/-- Zero-distributed specialization of `hasSingularValueDistrib_of_isACS`: if `{B_{N,m}}` is an
a.c.s. for `{A_N}` and each `{B_{N,m}} ~_σ 0` (eventually in `m`), then `{A_N} ~_σ 0`. -/
theorem isZeroSingularValueDistrib_of_isACS {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hacs : IsACS d B A) (hzero : ∀ᶠ m in atTop, IsZeroSingularValueDistrib d (B m)) :
    IsZeroSingularValueDistrib d A :=
  hasSingularValueDistrib_of_isACS hd hacs hzero aestronglyMeasurable_const
    fun ε hε ↦ by
      have hset : {x : ℝ | ε ≤ edist (0 : ℂ) 0} = ∅ := by
        ext x; simp [edist_self, hε.ne']
      change Tendsto (fun _ : ℕ ↦
          volume.restrict (Set.Icc (0 : ℝ) 1) {x : ℝ | ε ≤ edist (0 : ℂ) 0}) atTop (𝓝 0)
      rw [hset, measure_empty]
      exact tendsto_const_nhds

end ApproxTheorem

end Matrix
