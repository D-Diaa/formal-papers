/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.BlockCoordinateDescent.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite-Block Witnesses and Powell-Type Sharpness Counterexample for Cyclic BCD

Concrete finite-block witnesses illustrating cyclic Gauss–Seidel block coordinate descent (`BCD`)
convergence and sharpness of the unique-block-minimizer hypothesis:

1. `Optimization.exists_fin2_coupled_quadratic_isCyclicBCDSeq_witness`: a non-stationary coupled
   strictly convex quadratic orbit on `Fin 2 → ℝ` converging to `(0, 0)` with blockwise optimality
   and Mordukhovich limiting stationarity.
2. `Optimization.exists_fin3_nonunique_isCyclicBCDSeq_not_isBlockwiseMinOn`: a three-block
   box-constrained (`[-1, 1]³`) Powell-type periodic counterexample demonstrating that unique
   block minimizers cannot be omitted with three or more blocks.

## Main declarations

- `Optimization.exists_fin2_coupled_quadratic_isCyclicBCDSeq_witness`.
- `Optimization.exists_fin3_nonunique_isCyclicBCDSeq_not_isBlockwiseMinOn`.
-/

open Filter Set Topology

namespace Optimization

section Witnesses

private lemma quad_slice_unique {φ : ℝ → ℝ} {c d : ℝ}
    (hφ : ∀ y, φ y = (y - c) ^ 2 + d) {y₁ y₂ : ℝ}
    (h1 : IsMinOn (fun y ↦ (φ y : EReal)) Set.univ y₁)
    (h2 : IsMinOn (fun y ↦ (φ y : EReal)) Set.univ y₂) : y₁ = y₂ := by
  rw [isMinOn_iff] at h1 h2
  have hc1 := EReal.coe_le_coe_iff.1 (h1 c (mem_univ _))
  have hc2 := EReal.coe_le_coe_iff.1 (h2 c (mem_univ _))
  rw [hφ, hφ, sub_self, zero_pow two_ne_zero, zero_add] at hc1 hc2
  have he1 : y₁ - c = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  have he2 : y₂ - c = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  linarith

private lemma witness_blockSlice_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : (∀ j, E j) → ℝ} {xStar : ∀ j, E j} (hf : ContDiff ℝ 1 f) (i : ι) :
    HasFDerivAt (fun y ↦ f (xStar + blockLiftCLM E i (y - xStar i)))
      ((fderiv ℝ f xStar).comp (blockLiftCLM E i)) (xStar i) := by
  let φ : E i → ∀ j, E j := fun y ↦ xStar + blockLiftCLM E i (y - xStar i)
  have hφ_at : φ (xStar i) = xStar := by simp [φ]
  have hφ_deriv := ((blockLiftCLM E i).hasFDerivAt.comp (xStar i)
    ((hasFDerivAt_id (xStar i)).sub_const (xStar i))).const_add xStar
  have hf_deriv : HasFDerivAt f (fderiv ℝ f xStar) (φ (xStar i)) := by
    rw [hφ_at]
    exact (hf.differentiable one_ne_zero xStar).hasFDerivAt
  exact hf_deriv.comp (xStar i) hφ_deriv

/-- Nontrivial coupled strictly convex quadratic witness on `Fin 2 → ℝ`: the cyclic BCD iterate
`x k i = (1 / 2) ^ (2 * k + i.1)` is non-stationary (`x 0 ≠ x 1`), satisfies `IsCyclicBCDSeq`
and `HasUniqueBlockMinimizerOn`, is bounded, converges to `0`, and witnesses `IsBlockwiseMinOn`
and `0 ∈ limitingSubdiff`. -/
public theorem exists_fin2_coupled_quadratic_isCyclicBCDSeq_witness :
    ∃ (X : Fin 2 → Set ℝ) (f : (Fin 2 → ℝ) → ℝ) (x : ℕ → Fin 2 → ℝ),
      (∀ i, IsClosed (X i)) ∧ ContDiff ℝ 1 f ∧ x 0 ≠ x 1 ∧
        IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x ∧
        HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal)) ∧
        Bornology.IsBounded (Set.range x) ∧
        Tendsto x atTop (𝓝 (0 : Fin 2 → ℝ)) ∧
        IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) (0 : Fin 2 → ℝ) ∧
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
          (fun z ↦ (f z : EReal) + VariationalAnalysis.charIndicator (Set.pi Set.univ X) z)
          (0 : Fin 2 → ℝ) := by
  let X : Fin 2 → Set ℝ := fun _ ↦ Set.univ
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 ^ 2 - z 0 * z 1 + z 1 ^ 2
  let x : ℕ → Fin 2 → ℝ := fun k i ↦ (1 / 2 : ℝ) ^ (2 * k + i.1)
  have hf_c1 : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    exact ((h0.pow 2).sub (h0.mul h1)).add (h1.pow 2)
  have hx_ne : x 0 ≠ x 1 := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [x, mul_zero, Fin.val_zero, pow_zero, mul_one, add_zero] at h0
    norm_num at h0
  have hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x := by
    refine ⟨by simp [X], fun _ ↦ by simp [X], fun k i ↦ ?_⟩
    rw [isMinOn_iff]
    intro y _
    rw [EReal.coe_le_coe_iff]
    dsimp only [f]
    have hstep0 : ∀ (k : ℕ) (y : ℝ),
        f (Function.update (bcdPrefix (x k) (x (k + 1)) 0) 0 (x (k + 1) 0)) ≤
          f (Function.update (bcdPrefix (x k) (x (k + 1)) 0) 0 y) := by
      intro k y
      have hx0 : x (k + 1) 0 = x k 1 / 2 := by simp [x, pow_succ, mul_add]; ring
      dsimp only [f]
      simp only [bcdPrefix_zero, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), hx0]
      nlinarith [sq_nonneg (y - x k 1 / 2)]
    have hstep1 : ∀ (k : ℕ) (y : ℝ),
        f (Function.update (bcdPrefix (x k) (x (k + 1)) 1) 1 (x (k + 1) 1)) ≤
          f (Function.update (bcdPrefix (x k) (x (k + 1)) 1) 1 y) := by
      intro k y
      have hx1 : x (k + 1) 1 = x (k + 1) 0 / 2 := by simp [x, pow_succ]; ring
      have hp0 : bcdPrefix (x k) (x (k + 1)) 1 0 = x (k + 1) 0 := by simp
      dsimp only [f]
      simp only [Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), hp0, hx1]
      nlinarith [sq_nonneg (y - x (k + 1) 0 / 2)]
    fin_cases i
    · exact hstep0 k y
    · exact hstep1 k y
  have huniq : HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal)) := by
    rw [hasUniqueBlockMinimizerOn_iff]
    intro z _ i y₁ _ y₂ _ hy₁ hy₂
    have hu0 : ∀ {y₁ y₂ : ℝ},
        IsMinOn (fun y ↦ (f (Function.update z 0 y) : EReal)) (X 0) y₁ →
        IsMinOn (fun y ↦ (f (Function.update z 0 y) : EReal)) (X 0) y₂ → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂
      refine quad_slice_unique (c := z 1 / 2) (d := 3 / 4 * z 1 ^ 2) (fun y ↦ ?_) hy₁ hy₂
      dsimp only [f]
      simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      ring
    have hu1 : ∀ {y₁ y₂ : ℝ},
        IsMinOn (fun y ↦ (f (Function.update z 1 y) : EReal)) (X 1) y₁ →
        IsMinOn (fun y ↦ (f (Function.update z 1 y) : EReal)) (X 1) y₂ → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂
      refine quad_slice_unique (c := z 0 / 2) (d := 3 / 4 * z 0 ^ 2) (fun y ↦ ?_) hy₁ hy₂
      dsimp only [f]
      simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      ring
    fin_cases i
    · exact hu0 hy₁ hy₂
    · exact hu1 hy₁ hy₂
  have hx_lim : Tendsto x atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    have hmul := (hpow.comp h2).mul_const ((1 / 2 : ℝ) ^ i.1)
    simpa only [Function.comp_def, zero_mul, ← pow_add, Pi.zero_apply] using hmul
  have hx_bdd : Bornology.IsBounded (Set.range x) := Metric.isBounded_range_of_tendsto x hx_lim
  have hclust : MapClusterPt (0 : Fin 2 → ℝ) atTop x := hx_lim.mapClusterPt
  let g0 : Fin 2 → ℝ → EReal := fun _ _ ↦ 0
  have hzero_g : (fun z : Fin 2 → ℝ ↦ (f z : EReal) + ∑ i, g0 i (z i)) =
      fun z ↦ (f z : EReal) := by ext z; simp [g0]
  have hx0_top_g : (f (x 0) : EReal) + ∑ i, g0 i (x 0 i) < ⊤ := by
    rw [show (f (x 0) : EReal) + ∑ i, g0 i (x 0 i) = (f (x 0) : EReal) from congrFun hzero_g (x 0)]
    exact EReal.coe_lt_top (f (x 0))
  have hres := isBlockwiseMinOn_of_clusterPt_isCyclicBCDSeq (X := X) (fun _ ↦ isClosed_univ)
    hf_c1.continuous (g := g0) (fun _ _ ↦ EReal.zero_ne_bot)
    (fun _ ↦ lowerSemicontinuous_const) (by rw [hzero_g]; exact hx_bcd)
    hx0_top_g hx_bdd (by rw [hzero_g]; exact huniq) hclust
  have hsub := zero_mem_limitingSubdiff_of_clusterPt_isCyclicBCDSeq (X := X) (fun _ ↦ isClosed_univ)
    hf_c1 (g := g0) (fun _ _ ↦ EReal.zero_ne_bot)
    (fun _ ↦ lowerSemicontinuous_const) (by rw [hzero_g]; exact hx_bcd)
    hx0_top_g hx_bdd (by rw [hzero_g]; exact huniq) hclust
  refine ⟨X, f, x, fun _ ↦ isClosed_univ, hf_c1, hx_ne, hx_bcd, huniq, hx_bdd, hx_lim, ?_, ?_⟩
  · simpa only [hzero_g] using hres.2.2.2
  · have hsub_eq : (fun z : Fin 2 → ℝ ↦ (f z : EReal) +
          VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) =
        fun z ↦ ((f z : EReal) + ∑ i, g0 i (z i)) +
          VariationalAnalysis.charIndicator (Set.pi Set.univ X) z := by
      ext z; simp [g0]
    rw [hsub_eq]
    exact hsub

/-- Sharpness counterexample for `Optimization.HasUniqueBlockMinimizerOn`: on `Fin 3 → ℝ` with
closed box constraints `[-1, 1]³` and smooth quadratic `f(z) = -(z₀ z₁ + z₁ z₂ + z₂ z₀)`, the
periodic cyclic BCD orbit alternating between `(1, -1, 1)` and `(-1, 1, -1)` is bounded and
satisfies every other hypothesis, yet its accumulation point `xStar = (1, -1, 1)` is neither
blockwise minimal nor limiting stationary. -/
public theorem exists_fin3_nonunique_isCyclicBCDSeq_not_isBlockwiseMinOn :
    ∃ (X : Fin 3 → Set ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : ℕ → Fin 3 → ℝ) (xStar : Fin 3 → ℝ),
      (∀ i, IsClosed (X i)) ∧ ContDiff ℝ 1 f ∧
        IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x ∧
        (f (x 0) : EReal) < ⊤ ∧
        Bornology.IsBounded (Set.range x) ∧
        ¬ HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal)) ∧
        MapClusterPt xStar atTop x ∧
        ¬ IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar ∧
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff
          (fun z ↦ (f z : EReal) + VariationalAnalysis.charIndicator (Set.pi Set.univ X) z)
          xStar := by
  let X : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
  let f : (Fin 3 → ℝ) → ℝ := fun z ↦ -(z 0 * z 1 + z 1 * z 2 + z 2 * z 0)
  let pPos : Fin 3 → ℝ := fun i ↦ if i = 1 then -1 else 1
  let pNeg : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else -1
  let x : ℕ → Fin 3 → ℝ := fun k ↦ if Even k then pPos else pNeg
  have hpPos_mem : pPos ∈ Set.pi Set.univ X := fun i _ ↦ by
    fin_cases i <;> simp [pPos, X]
  have hpNeg_mem : pNeg ∈ Set.pi Set.univ X := fun i _ ↦ by
    fin_cases i <;> simp [pNeg, X]
  have hf_c1 : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
    have h1 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
    have h2 : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
    exact (((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)).neg
  have hx_mem : ∀ k, x k ∈ Set.pi Set.univ X := fun k ↦ by
    by_cases hk : Even k
    · simpa only [x, hk, ↓reduceIte] using hpPos_mem
    · simpa only [x, hk, ↓reduceIte] using hpNeg_mem
  have hx_bcd : IsCyclicBCDSeq X (fun z ↦ (f z : EReal)) x := by
    refine ⟨hx_mem 0, fun k ↦ hx_mem (k + 1), fun k i ↦ ?_⟩
    rw [isMinOn_iff]
    intro y _
    rw [EReal.coe_le_coe_iff]
    dsimp only [f]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.2 hk.add_one
      fin_cases i <;> simp [x, hk, hk1, pPos, pNeg]
    · have hk1 : Even (k + 1) := (Nat.not_even_iff_odd.1 hk).add_one
      fin_cases i <;> simp [x, hk, hk1, pPos, pNeg]
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.2 ⟨1, by
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact hx_mem k i (mem_univ i)⟩
  have hnot_uniq : ¬ HasUniqueBlockMinimizerOn X (fun z ↦ (f z : EReal)) := by
    rw [hasUniqueBlockMinimizerOn_iff]
    intro huniq
    have hmin1 : IsMinOn (fun y ↦ (f (Function.update pPos 0 y) : EReal)) (X 0) 1 := by
      rw [isMinOn_iff]; intro y _
      have h1 : f (Function.update pPos 0 1) = 1 := by dsimp [f, pPos]; norm_num
      have h2 : f (Function.update pPos 0 y) = 1 := by dsimp [f, pPos]; simp
      rw [h1, h2]
    have hmin2 : IsMinOn (fun y ↦ (f (Function.update pPos 0 y) : EReal)) (X 0) (-1) := by
      rw [isMinOn_iff]; intro y _
      have h1 : f (Function.update pPos 0 (-1)) = 1 := by dsimp [f, pPos]; norm_num
      have h2 : f (Function.update pPos 0 y) = 1 := by dsimp [f, pPos]; simp
      rw [h1, h2]
    have heq : (1 : ℝ) = -1 := huniq pPos hpPos_mem (0 : Fin 3) (1 : ℝ)
      (by norm_num [X]) (-1 : ℝ) (by norm_num [X]) hmin1 hmin2
    norm_num at heq
  have hclust : MapClusterPt pPos atTop x := by
    have hsub : Tendsto (fun n : ℕ ↦ x (2 * n)) atTop (𝓝 pPos) :=
      tendsto_const_nhds.congr fun n ↦ by simp [x]
    exact ClusterPt.mono hsub.mapClusterPt
      (Filter.map_mono (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ by omega⟩))
  have hnot_blk : ¬ IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) pPos := by
    intro hmin
    have hle := (isBlockwiseMinOn_iff.1 hmin).2 1 1 (by norm_num [X])
    rw [EReal.coe_le_coe_iff] at hle
    have h1 : f pPos = 1 := by dsimp [f, pPos]; norm_num
    have h2 : f (Function.update pPos 1 1) = -3 := by dsimp [f, pPos]; norm_num
    linarith
  have hnot_sub : (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff
      (fun z ↦ (f z : EReal) + VariationalAnalysis.charIndicator (Set.pi Set.univ X) z)
      pPos := by
    intro hmem
    have hswap : (fun z : Fin 3 → ℝ ↦ (f z : EReal) +
          VariationalAnalysis.charIndicator (Set.pi Set.univ X) z) =
        fun z ↦ VariationalAnalysis.charIndicator (Set.pi Set.univ X) z + (f z : EReal) := by
      ext z; exact add_comm _ _
    rw [hswap, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      hf_c1.contDiffAt, zero_sub,
      VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hpPos_mem]
      at hmem
    have hpi_conv : Convex ℝ (Set.pi Set.univ X) :=
      convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1
    rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hpi_conv hpPos_mem,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hpi_conv hpPos_mem] at hmem
    have hy_mem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ Set.pi Set.univ X := fun _ _ ↦ by
      simp [X]
    have hineq := hmem (fun _ : Fin 3 ↦ (1 : ℝ)) hy_mem
    have hslice_deriv := witness_blockSlice_hasFDerivAt (xStar := pPos) hf_c1 1
    have hdiff_eq : (fun y : ℝ ↦ f (pPos + blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 (y - pPos 1))) =
        fun y ↦ -2 * y - 1 := by
      ext y; dsimp only [f]
      have hc0 : (pPos + blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 (y - pPos 1)) 0 = 1 := by simp [pPos]
      have hc1 : (pPos + blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 (y - pPos 1)) 1 = y := by simp [pPos]
      have hc2 : (pPos + blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 (y - pPos 1)) 2 = 1 := by simp [pPos]
      rw [hc0, hc1, hc2]; ring
    rw [hdiff_eq] at hslice_deriv
    have hline_deriv : HasDerivAt (fun y : ℝ ↦ -2 * y - 1) (-2) (pPos 1) := by
      simpa using ((hasDerivAt_id (pPos 1)).const_mul (-2)).sub_const 1
    have hfderiv_1 : fderiv ℝ f pPos (blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 1) = -2 := by
      simpa only [ContinuousLinearMap.comp_apply, one_smul] using
        hslice_deriv.hasDerivAt.deriv.symm.trans hline_deriv.deriv
    have hvec : (fun _ : Fin 3 ↦ (1 : ℝ)) - pPos =
        (2 : ℝ) • blockLiftCLM (fun _ : Fin 3 ↦ ℝ) 1 1 := by
      ext j; fin_cases j <;> simp [pPos]; norm_num
    rw [hvec, neg_apply, ContinuousLinearMap.map_smul, smul_eq_mul, hfderiv_1] at hineq
    linarith
  exact ⟨X, f, x, pPos, fun _ ↦ isClosed_Icc, hf_c1, hx_bcd, EReal.coe_lt_top _, hx_bdd,
    hnot_uniq, hclust, hnot_blk, hnot_sub⟩

end Witnesses

end Optimization
